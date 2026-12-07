module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v3 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.Focusing
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Data.List.Basic

/-!
# Substitution Order, Maximal Decomposition, Adjoint Triple, and Compositions

This module formalizes the first half of Section 2 of *A sequent calculus for a semi-associative
law*: the substitution order `ContextLE` on contexts (Definition 2.1), multi-cut (Proposition 2.2),
antisymmetry of `ContextLE`, maximal decompositions `IsMaxDecomp` and `Formula.maxDecomp` (`ψ[A]`)
(Definition 2.3 and Propositions 2.4–2.6), the adjoint triple `ψ ⊣ φ ⊣ i` between formulas and
non-empty contexts (Proposition 2.7), bottom elements `0_Ω = Ω` and `⊥_Ω = φ[Ω]`
(Propositions 2.10–2.11), and the refinement poset and pushouts of compositions of a list
(Propositions 2.12–2.13).

## Main declarations

* `ContextLE`, `ContextLE.refl`, `ContextLE.trans`,
  `ContextLE.multicut`, `ContextLE.antisymm`,
  `instPartialOrderNonemptyContext`:
  substitution order on contexts, multi-cut, and partial-order structure.
* `Context.IsMaxDecomp`, `Formula.maxDecomp`,
  `Context.IsMaxDecomp.derivable_cons_iff`, `Formula.isMaxDecomp_maxDecomp`,
  `Formula.toFormula_maxDecomp`, `Formula.maxDecomp_toFormula`:
  maximal decompositions and the inverse relationship between `ψ` and `φ` on irreducible contexts.
* `NonemptyContext`, `adjoint_toFormula_singleton`,
  `adjoint_maxDecomp_toFormula`, `galoisConnection_toFormula_singleton`,
  `galoisConnection_maxDecomp_toFormula`:
  the adjoint triple `ψ ⊣ φ ⊣ i` between `Formula α` and `NonemptyContext α`.
* `derivable_ofAtoms_frontier`, `contextLE_ofAtoms_frontier`:
  minimality of the atomic context `Ω` and left comb `φ[Ω]`.
* `ListComp`, `ListComp.comp`, `ListComp.Refines`,
  `ListComp.ofContext`, `ListComp.ofContext_mono`,
  `ListComp.exists_pushout`:
  compositions of a list (ordered partitions into non-empty blocks), composition of compositions,
  refinement partial order, monotonicity of `Γ ↦ (∂A₁; ...; ∂Aₖ)`, and pushouts of compositions.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v3`):
* Definition 2.1: `ContextLE`.
* Proposition 2.2: `ContextLE.multicut`.
* Definition 2.3: `Context.IsMaxDecomp`.
* Proposition 2.4: `Context.IsMaxDecomp.derivable_cons_iff`.
* Proposition 2.5: `Formula.maxDecomp`,
  `Formula.isMaxDecomp_maxDecomp`.
* Proposition 2.6: `Formula.toFormula_maxDecomp`,
  `Formula.maxDecomp_toFormula`.
* Proposition 2.7: `adjoint_toFormula_singleton`,
  `adjoint_maxDecomp_toFormula`, `galoisConnection_toFormula_singleton`,
  `galoisConnection_maxDecomp_toFormula`.
* Propositions 2.10 & 2.11:
  `derivable_ofAtoms_frontier`, `contextLE_ofAtoms_frontier`.
* Proposition 2.12 (Section 2): `ListComp.ofContext_mono`.
* Proposition 2.13: `ListComp.exists_pushout`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

/-! ### Substitution order on contexts and multi-cut (Definition 2.1, Proposition 2.2) -/

/-- The *substitution order* `Γ ≤ Θ` on contexts, defined as the least relation such that:
1. `Γ ⟶ A` implies `Γ ≤ [A]`;
2. `[] ≤ []`;
3. `Γ₁ ≤ Γ₂` and `Θ₁ ≤ Θ₂` implies `Γ₁ ++ Θ₁ ≤ Γ₂ ++ Θ₂`. -/
inductive ContextLE {α : Type*} : Context α → Context α → Prop
  | single {Γ : Context α} {A : Formula α} : Derivable Γ A → ContextLE Γ [A]
  | nil : ContextLE [] []
  | append {Γ₁ Γ₂ Θ₁ Θ₂ : Context α} :
      ContextLE Γ₁ Γ₂ → ContextLE Θ₁ Θ₂ → ContextLE (Γ₁ ++ Θ₁) (Γ₂ ++ Θ₂)

namespace ContextLE

variable {α : Type*}

/-- Reflexivity of the substitution order on contexts. -/
theorem refl (Γ : Context α) : ContextLE Γ Γ := by
  induction Γ with
  | nil => exact nil
  | cons A Γ ih =>
    simpa using append (single (Derivable.id A)) ih

/-- The substitution order preserves frontiers. -/
theorem frontier_eq {Γ Θ : Context α} (h : ContextLE Γ Θ) :
    Context.frontier Γ = Context.frontier Θ := by
  induction h with
  | single hd => simpa using hd.frontier_eq
  | nil => rfl
  | append _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Splitting a substitution inequality against a concatenated right-hand context `Θ₁ ++ Θ₂`. -/
theorem split_right {Γ Θ₁ Θ₂ : Context α} (h : ContextLE Γ (Θ₁ ++ Θ₂)) :
    ∃ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ ContextLE Γ₁ Θ₁ ∧ ContextLE Γ₂ Θ₂ := by
  generalize hΘ : Θ₁ ++ Θ₂ = Θ at h
  induction h generalizing Θ₁ Θ₂ with
  | @single Γ₀ A hd =>
    cases Θ₁ with
    | nil =>
      simp only [List.nil_append] at hΘ
      subst hΘ
      exact ⟨[], Γ₀, rfl, nil, single hd⟩
    | cons B Θ₁' =>
      simp only [List.cons_append, List.cons.injEq] at hΘ
      rcases hΘ with ⟨rfl, hnil⟩
      have h1 : Θ₁' = [] := (List.append_eq_nil_iff.mp hnil).1
      have h2 : Θ₂ = [] := (List.append_eq_nil_iff.mp hnil).2
      subst h1; subst h2
      exact ⟨Γ₀, [], (List.append_nil _).symm, single hd, nil⟩
  | nil =>
    have h1 : Θ₁ = [] := (List.append_eq_nil_iff.mp hΘ).1
    have h2 : Θ₂ = [] := (List.append_eq_nil_iff.mp hΘ).2
    subst h1; subst h2
    exact ⟨[], [], rfl, nil, nil⟩
  | @append X₁ Y₁ X₂ Y₂ hX hY ihX ihY =>
    rcases List.append_eq_append_iff.mp hΘ with ⟨M, hY₁, hΘ₂⟩ | ⟨M, hΘ₁, hY₂⟩
    · subst hY₁
      rcases ihX rfl with ⟨X₁a, X₁b, rfl, h1a, h1b⟩
      exact ⟨X₁a, X₁b ++ X₂, by simp [List.append_assoc], h1a,
        hΘ₂ ▸ append h1b hY⟩
    · subst hΘ₁
      rcases ihY hY₂.symm with ⟨X₂a, X₂b, rfl, h2a, h2b⟩
      exact ⟨X₁ ++ X₂a, X₂b, by simp [List.append_assoc], append hX h2a, h2b⟩

/-- Cons characterization of `ContextLE`: `Γ ≤ A :: Θ` iff `Γ = Γ₁ ++ Γ₂` with `Γ₁ ⟶ A` and
`Γ₂ ≤ Θ`. -/
theorem iff_cons_right {Γ Θ : Context α} {A : Formula α} :
    ContextLE Γ (A :: Θ) ↔ ∃ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ Derivable Γ₁ A ∧ ContextLE Γ₂ Θ := by
  constructor
  · intro h
    have h' : ContextLE Γ ([A] ++ Θ) := h
    rcases split_right h' with ⟨Γ₁, Γ₂, rfl, h₁, h₂⟩
    suffices hd : Derivable Γ₁ A from ⟨Γ₁, Γ₂, rfl, hd, h₂⟩
    clear h h' h₂ Γ₂ Θ
    generalize hA : [A] = S at h₁
    induction h₁ with
    | single hd =>
      simp only [List.cons.injEq, and_true] at hA
      subst hA
      exact hd
    | nil => simp at hA
    | @append L₁ R₁ L₂ R₂ hL hR ihL ihR =>
      cases R₁ with
      | nil =>
        have hL₁ : L₁ = [] := Context.frontier_eq_nil_iff.mp (by simpa using hL.frontier_eq)
        subst hL₁
        exact ihR (by simpa using hA)
      | cons B R₁' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        rcases hA with ⟨rfl, hnil⟩
        have h1 : R₁' = [] := (List.append_eq_nil_iff.mp hnil.symm).1
        have h2 : R₂ = [] := (List.append_eq_nil_iff.mp hnil.symm).2
        subst h1; subst h2
        have hL₂ : L₂ = [] := Context.frontier_eq_nil_iff.mp (by simpa using hR.frontier_eq)
        subst hL₂
        simpa using ihL rfl
  · rintro ⟨Γ₁, Γ₂, rfl, hd, h₂⟩
    exact append (single hd) h₂

/-- Singleton right-hand side characterization: `Γ ≤ [A]` iff `Γ ⟶ A`. -/
theorem iff_singleton_right {Γ : Context α} {A : Formula α} :
    ContextLE Γ [A] ↔ Derivable Γ A := by
  rw [iff_cons_right]
  constructor
  · rintro ⟨Γ₁, Γ₂, rfl, hd, h₂⟩
    have hΓ₂ : Γ₂ = [] := Context.frontier_eq_nil_iff.mp (by simpa using h₂.frontier_eq)
    subst hΓ₂
    simpa using hd
  · intro hd
    exact ⟨Γ, [], (List.append_nil _).symm, hd, nil⟩

/-- Nil right-hand side characterization: `Γ ≤ []` iff `Γ = []`. -/
theorem iff_nil_right {Γ : Context α} : ContextLE Γ [] ↔ Γ = [] := by
  constructor
  · intro h
    exact Context.frontier_eq_nil_iff.mp (by simpa using h.frontier_eq)
  · rintro rfl; exact nil

/-- Multi-cut admissibility: if `Γ₁ ≤ Γ₂` in the substitution order and `Γ₂ ⟶ A`, then
`Γ₁ ⟶ A`. -/
theorem multicut {Γ₁ Γ₂ : Context α} {A : Formula α}
    (hle : ContextLE Γ₁ Γ₂) (hd : Derivable Γ₂ A) : Derivable Γ₁ A := by
  induction Γ₂ generalizing Γ₁ A with
  | nil =>
    exact absurd rfl hd.context_ne_nil
  | cons B Θ ih =>
    rcases iff_cons_right.mp hle with ⟨X₁, X₂, rfl, hdB, hle₂⟩
    have hcut1 : Derivable (X₁ ++ Θ) A := by
      simpa using Derivable.cut (Γ := []) (Θ := X₁) (Δ := Θ) hdB hd
    clear hd hdB
    -- Cut the remaining tail `X₂ ≤ Θ` inductively across `Θ` inside `X₁ ++ Θ ⟶ A`.
    suffices htail : ∀ (L Θ₁ Θ₂ : Context α), ContextLE Θ₁ Θ₂ →
        Derivable (L ++ Θ₂) A → Derivable (L ++ Θ₁) A from
      htail X₁ X₂ Θ hle₂ hcut1
    intro L Θ₁ Θ₂ hleT
    induction Θ₂ generalizing L Θ₁ with
    | nil =>
      rw [iff_nil_right.mp hleT]
      exact id
    | cons C Θ₂' ihT =>
      intro hdL
      rcases iff_cons_right.mp hleT with ⟨Y₁, Y₂, rfl, hdC, hleY₂⟩
      have hcutC : Derivable ((L ++ Y₁) ++ Θ₂') A := by
        simpa [List.append_assoc] using Derivable.cut (Γ := L) (Θ := Y₁) (Δ := Θ₂') hdC hdL
      simpa [List.append_assoc] using ihT (L ++ Y₁) Y₂ hleY₂ hcutC

/-- Transitivity of the substitution order on contexts. -/
theorem trans {Γ₁ Γ₂ Γ₃ : Context α} (h₁ : ContextLE Γ₁ Γ₂) (h₂ : ContextLE Γ₂ Γ₃) :
    ContextLE Γ₁ Γ₃ := by
  induction Γ₃ generalizing Γ₁ Γ₂ with
  | nil =>
    have h2 : Γ₂ = [] := iff_nil_right.mp h₂
    subst h2
    exact h₁
  | cons A Θ ih =>
    rcases iff_cons_right.mp h₂ with ⟨M₁, M₂, rfl, hdA, hM₂⟩
    rcases split_right h₁ with ⟨X₁, X₂, rfl, hX₁, hX₂⟩
    exact iff_cons_right.mpr ⟨X₁, X₂, rfl, hX₁.multicut hdA, ih hX₂ hM₂⟩

/-- If `Γ ≤ Θ`, then `Θ.length ≤ Γ.length`. -/
theorem length_le {Γ Θ : Context α} (h : ContextLE Γ Θ) : Θ.length ≤ Γ.length := by
  induction h with
  | @single Γ₀ A hd =>
    have hne := hd.context_ne_nil
    cases Γ₀ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  | nil => simp
  | append _ _ ih₁ ih₂ => simp; omega

/-- If `Γ ≤ Θ` and `Γ.length = Θ.length`, then `Γ` and `Θ` are pointwise Tamari-related. -/
theorem forall₂_tamariLE_of_length_eq {Γ Θ : Context α}
    (h : ContextLE Γ Θ) (hlen : Γ.length = Θ.length) : List.Forall₂ TamariLE Γ Θ := by
  induction Θ generalizing Γ with
  | nil =>
    have hΓ := iff_nil_right.mp h
    subst hΓ
    exact List.Forall₂.nil
  | cons B Θ' ih =>
    rcases iff_cons_right.mp h with ⟨Γ₁, Γ₂, rfl, hdB, hΓ₂⟩
    have h1 : 1 ≤ Γ₁.length := by
      cases hΓ₁ : Γ₁ with
      | nil => exact absurd hΓ₁ hdB.context_ne_nil
      | cons _ _ => simp
    have h2 : Θ'.length ≤ Γ₂.length := hΓ₂.length_le
    simp only [List.length_append, List.length_cons] at hlen
    have hlen1 : Γ₁.length = 1 := by omega
    have hlen2 : Γ₂.length = Θ'.length := by omega
    cases Γ₁ with
    | nil => simp at hlen1
    | cons A rest =>
      cases rest with
      | cons _ _ => simp at hlen1
      | nil =>
        exact List.Forall₂.cons (derivable_singleton_iff_tamariLE.mp hdB) (ih hΓ₂ hlen2)

/-- Pointwise Tamari inequality implies substitution inequality on contexts. -/
theorem of_forall₂ {Γ Θ : Context α} (h : List.Forall₂ TamariLE Γ Θ) : ContextLE Γ Θ := by
  induction h with
  | nil => exact nil
  | cons hAB _ ih => exact append (single (completeness hAB)) ih

/-- Antisymmetry of the substitution order on contexts. -/
theorem antisymm {Γ Θ : Context α} (h₁ : ContextLE Γ Θ) (h₂ : ContextLE Θ Γ) : Γ = Θ := by
  have hlen : Γ.length = Θ.length := le_antisymm h₂.length_le h₁.length_le
  have hf₁ := forall₂_tamariLE_of_length_eq h₁ hlen
  have hf₂ := forall₂_tamariLE_of_length_eq h₂ hlen.symm
  clear h₁ h₂ hlen
  induction hf₁ with
  | nil => rfl
  | cons hAB _ ih =>
    cases hf₂ with
    | cons hBA hf₂' =>
      rw [TamariLE.antisymm hAB hBA, ih hf₂']

/-- Cons monotonicity on the left of `ContextLE`: if `A ≤ B` and `Γ ≤ Θ`, then
`A :: Γ ≤ B :: Θ`. -/
theorem cons {A B : Formula α} {Γ Θ : Context α} (hAB : TamariLE A B) (hΓΘ : ContextLE Γ Θ) :
    ContextLE (A :: Γ) (B :: Θ) :=
  append (single (completeness hAB)) hΓΘ

/-- Context relabelling preserves `ContextLE`. -/
theorem map {β : Type*} (σ : α → β) {Γ Θ : Context α} (h : ContextLE Γ Θ) :
    ContextLE (Context.map σ Γ) (Context.map σ Θ) := by
  induction h with
  | single hd => exact single (hd.map σ)
  | nil => exact nil
  | append _ _ ih₁ ih₂ =>
    rw [Context.map_append, Context.map_append]
    exact append ih₁ ih₂

/-- Frontier invariance for `ContextLE`: `Γ ≤ Θ` iff `∂Γ = ∂Θ` and `σ Γ ≤ σ Θ`. -/
theorem iff_frontier_eq_and_map {β : Type*} (σ : α → β) {Γ Θ : Context α} :
    ContextLE Γ Θ ↔ Context.frontier Γ = Context.frontier Θ ∧
      ContextLE (Context.map σ Γ) (Context.map σ Θ) := by
  constructor
  · intro h; exact ⟨h.frontier_eq, h.map σ⟩
  · rintro ⟨hf, hm⟩
    induction Θ generalizing Γ with
    | nil =>
      have hm' : Context.map σ Γ = [] := iff_nil_right.mp hm
      have hΓ : Γ = [] := by cases Γ <;> simp at hm' ⊢
      subst hΓ; exact nil
    | cons B Θ' ih =>
      simp only [Context.map_cons] at hm
      rcases iff_cons_right.mp hm with ⟨M₁, M₂, hM, hdM₁, hM₂⟩
      -- Split Γ according to M₁, M₂.
      have hsplit : ∃ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ Context.map σ Γ₁ = M₁ ∧ Context.map σ Γ₂ = M₂ := by
        refine ⟨Γ.take M₁.length, Γ.drop M₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
        · simp only [Context.map_def, List.map_take]
          rw [← Context.map_def, hM, List.take_left]
        · simp only [Context.map_def, List.map_drop]
          rw [← Context.map_def, hM, List.drop_left]
      rcases hsplit with ⟨Γ₁, Γ₂, rfl, hΓ₁, hΓ₂⟩
      have hlen1 : (Context.frontier Γ₁).length = B.frontier.length := by
        have hfr := hdM₁.frontier_eq
        rw [← hΓ₁, Context.frontier_map, Formula.frontier_map] at hfr
        have := congrArg List.length hfr
        simpa using this
      simp only [Context.frontier_append, Context.frontier_cons] at hf
      have hfrSplit := List.append_inj hf hlen1
      refine iff_cons_right.mpr ⟨Γ₁, Γ₂, rfl, ?_, ih hfrSplit.2 (hΓ₂ ▸ hM₂)⟩
      exact (derivable_iff_frontier_eq_and_map σ).mpr ⟨hfrSplit.1, hΓ₁ ▸ hdM₁⟩

end ContextLE

/-! ### Maximal decompositions and the adjoint triple `ψ ⊣ φ ⊣ i` (Propositions 2.4–2.7) -/

namespace Context

variable {α : Type*}

/-- An irreducible context `Γ` is a *maximal decomposition* of a formula `A` if `Γ ⟶ A`, and for
every irreducible context `Θ`, `Θ ⟶ A` implies `Θ ≤ Γ`. -/
def IsMaxDecomp (Γ : Context α) (A : Formula α) : Prop :=
  IsIrreducible Γ ∧ Derivable Γ A ∧ ∀ Θ, IsIrreducible Θ → Derivable Θ A → ContextLE Θ Γ

/-- Definitional unfolding of `Context.IsMaxDecomp`. -/
theorem isMaxDecomp_def (Γ : Context α) (A : Formula α) :
    IsMaxDecomp Γ A =
      (IsIrreducible Γ ∧ Derivable Γ A ∧ ∀ Θ, IsIrreducible Θ → Derivable Θ A → ContextLE Θ Γ) :=
  rfl

/-- Left-inversion property of maximal decompositions: if `Γ` is a maximal decomposition of `A`,
then `A, Δ ⟶ B` if and only if `Γ, Δ ⟶ B` for every context `Δ` and formula `B`. -/
theorem IsMaxDecomp.derivable_cons_iff {Γ : Context α} {A : Formula α} (h : IsMaxDecomp Γ A)
    (Δ : Context α) (B : Formula α) :
    Derivable (A :: Δ) B ↔ Derivable (Γ ++ Δ) B := by
  constructor
  · intro hA
    simpa using Derivable.cut (Γ := []) (Θ := Γ) (Δ := Δ) h.2.1 hA
  · intro hΓ
    apply FocDerivable.toDerivable
    apply FocDerivable.deduction
    intro Θ hΘ hΘA
    have hle : ContextLE Θ Γ := h.2.2 Θ hΘ hΘA.toDerivable
    have hleΔ : ContextLE (Θ ++ Δ) (Γ ++ Δ) := ContextLE.append hle (ContextLE.refl Δ)
    exact focusing_completeness (hleΔ.multicut hΓ)

end Context

namespace Formula

variable {α β : Type*}

/-- Canonical maximal decomposition `ψ[A]` of a formula `A`, defined inductively by
`ψ[p] = [p]` and `ψ[A • B] = ψ[A] ++ [B]`. -/
def maxDecomp : Formula α → Context α
  | atom p => [atom p]
  | mul A B => maxDecomp A ++ [B]

/-- Definitional unfolding of `Formula.maxDecomp`. -/
theorem maxDecomp_def (A : Formula α) :
    A.maxDecomp = match A with | atom p => [atom p] | mul A B => A.maxDecomp ++ [B] := by
  cases A <;> rfl

@[simp, grind =]
theorem maxDecomp_atom (p : α) : (atom p).maxDecomp = [atom p] := rfl

@[simp, grind =]
theorem maxDecomp_mul (A B : Formula α) :
    (mul A B).maxDecomp = A.maxDecomp ++ [B] := rfl

/-- `ψ[A]` is always non-empty. -/
theorem maxDecomp_ne_nil (A : Formula α) : A.maxDecomp ≠ [] := by
  induction A with
  | atom p => simp
  | mul A B ihA _ => exact List.append_ne_nil_of_left_ne_nil ihA [B]

/-- `ψ[A]` is always irreducible (starts with an atom). -/
@[simp]
theorem isIrreducible_maxDecomp (A : Formula α) : Context.IsIrreducible A.maxDecomp := by
  induction A with
  | atom p => simp
  | mul A B ihA _ =>
    exact Context.isIrreducible_append_of_ne_nil ihA A.maxDecomp_ne_nil [B]

@[simp, grind =]
theorem frontier_maxDecomp (A : Formula α) : Context.frontier A.maxDecomp = A.frontier := by
  induction A with
  | atom p => simp
  | mul A B ihA _ => simp [ihA]

@[simp, grind =]
theorem maxDecomp_map (σ : α → β) (A : Formula α) :
    (A.map σ).maxDecomp = Context.map σ A.maxDecomp := by
  induction A with
  | atom p => rfl
  | mul A B ihA _ => simp [ihA]

/-- `ψ[A] ⟶ A` is always derivable. -/
theorem derivable_maxDecomp (A : Formula α) : Derivable A.maxDecomp A := by
  induction A with
  | atom p => exact Derivable.id (atom p)
  | mul A B ihA _ => exact Derivable.mulR ihA (Derivable.id B)

private theorem contextLE_maxDecomp_of_focDeriv {Θ : Context α} {A : Formula α}
    (d : FocDeriv Θ A) (hΘ : Context.IsIrreducible Θ) :
    ContextLE Θ A.maxDecomp := by
  induction d with
  | @mulL C₁ C₂ _ Δ _ _ =>
    exact False.elim (Context.not_isIrreducible_mul C₁ C₂ Δ hΘ)
  | @mulRFoc Γ Δ A₁ A₂ hΓ d₁ d₂ ih₁ _ =>
    exact ContextLE.append (ih₁ hΓ) (ContextLE.single ⟨d₂.toDeriv⟩)
  | idAtm p =>
    exact ContextLE.refl [atom p]

/-- For every formula `A`, `ψ[A]` is a maximal decomposition of `A`. -/
theorem isMaxDecomp_maxDecomp (A : Formula α) : Context.IsMaxDecomp A.maxDecomp A := by
  refine ⟨isIrreducible_maxDecomp A, derivable_maxDecomp A, fun Θ hΘ hd ↦ ?_⟩
  rcases focusing_completeness hd with ⟨d⟩
  exact contextLE_maxDecomp_of_focDeriv d hΘ

/-- Uniqueness of maximal decompositions (immediate from antisymmetry of `ContextLE`). -/
theorem eq_maxDecomp_of_isMaxDecomp {Γ : Context α} {A : Formula α}
    (h : Context.IsMaxDecomp Γ A) : Γ = A.maxDecomp :=
  ContextLE.antisymm ((isMaxDecomp_maxDecomp A).2.2 Γ h.1 h.2.1)
    (h.2.2 A.maxDecomp (isIrreducible_maxDecomp A) (derivable_maxDecomp A))

/-- Left-associated product of the maximal decomposition recovers `A`: `φ[ψ[A]] = A`. -/
@[simp, grind =]
theorem toFormula_maxDecomp (A : Formula α) :
    Context.toFormula A.maxDecomp A.maxDecomp_ne_nil = A := by
  induction A with
  | atom p => rfl
  | mul A B ihA _ =>
    simp only [maxDecomp_mul]
    rw [Context.toFormula_concat A.maxDecomp A.maxDecomp_ne_nil B, ihA]

/-- Maximal decomposition of `φ[Θ]` recovers `Θ` for every non-empty irreducible context `Θ`. -/
theorem maxDecomp_toFormula {Θ : Context α} (hΘ : Context.IsIrreducible Θ) (hne : Θ ≠ []) :
    (Context.toFormula Θ hne).maxDecomp = Θ := by
  induction Θ using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton Θ' B ih =>
    by_cases hΘ' : Θ' = []
    · subst hΘ'
      cases B with
      | atom p => rfl
      | mul _ _ => exact False.elim (Context.not_isIrreducible_mul _ _ [] hΘ)
    · have hΘ'_irr : Context.IsIrreducible Θ' :=
        Context.isIrreducible_left_of_append hΘ hΘ'
      rw [Context.toFormula_concat Θ' hΘ' B, maxDecomp_mul, ih hΘ'_irr hΘ']

/-- `ψ` is monotone: if `A ≤ B` in the Tamari order, then `ψ[A] ≤ ψ[B]` in the substitution
order. -/
theorem maxDecomp_mono {A B : Formula α} (h : TamariLE A B) :
    ContextLE A.maxDecomp B.maxDecomp := by
  have hd : Derivable A.maxDecomp B := by
    have := (Context.IsMaxDecomp.derivable_cons_iff (isMaxDecomp_maxDecomp A) [] B).mp
      (completeness h)
    simpa using this
  exact (isMaxDecomp_maxDecomp B).2.2 A.maxDecomp (isIrreducible_maxDecomp A) hd

end Formula

/-- Non-empty contexts `F(Y)_+` equipped with the substitution partial order `ContextLE`. -/
@[ext]
structure NonemptyContext (α : Type*) : Type _ where
  /-- The underlying context. -/
  ctx : Context α
  /-- Non-emptiness proof. -/
  ne_nil : ctx ≠ []
  deriving DecidableEq

/-- Partial order on `NonemptyContext α` given by the substitution order `ContextLE`. -/
instance instPartialOrderNonemptyContext {α : Type*} : PartialOrder (NonemptyContext α) where
  le Γ Θ := ContextLE Γ.ctx Θ.ctx
  le_refl Γ := ContextLE.refl Γ.ctx
  le_trans _ _ _ := ContextLE.trans
  le_antisymm _ _ h₁ h₂ := NonemptyContext.ext (ContextLE.antisymm h₁ h₂)

/-- Unfolding `≤` on `NonemptyContext α` to `ContextLE`. -/
theorem nonemptyContext_le_iff {α : Type*} {Γ Θ : NonemptyContext α} :
    Γ ≤ Θ ↔ ContextLE Γ.ctx Θ.ctx := Iff.rfl

/-- The embedding `i : Y → F(Y)_+` sending a formula `A` to the singleton context `[A]`. -/
def embedSingleton {α : Type*} (A : Formula α) : NonemptyContext α :=
  ⟨[A], List.cons_ne_nil A []⟩

/-- The left-associated product `φ : F(Y)_+ → Y`. -/
def toFormulaNC {α : Type*} (Γ : NonemptyContext α) : Formula α :=
  Context.toFormula Γ.ctx Γ.ne_nil

@[simp]
theorem toFormulaNC_eq {α : Type*} (Γ : NonemptyContext α) :
    toFormulaNC Γ = Context.toFormula Γ.ctx Γ.ne_nil := rfl

/-- The maximal decomposition `ψ : Y → F(Y)_+`. -/
def maxDecompNC {α : Type*} (A : Formula α) : NonemptyContext α :=
  ⟨A.maxDecomp, A.maxDecomp_ne_nil⟩

@[simp]
theorem ctx_maxDecompNC {α : Type*} (A : Formula α) :
    (maxDecompNC A).ctx = A.maxDecomp := rfl

/-- Adjunction `φ ⊣ i`: for every non-empty context `Γ` and formula `A`,
`φ[Γ] ≤ A ↔ Γ ≤ [A]`. -/
theorem adjoint_toFormula_singleton {α : Type*} (Γ : NonemptyContext α) (A : Formula α) :
    toFormulaNC Γ ≤ A ↔ Γ ≤ embedSingleton A := by
  change TamariLE (Context.toFormula Γ.ctx Γ.ne_nil) A ↔ ContextLE Γ.ctx [A]
  rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le Γ.ne_nil]

/-- Adjunction `ψ ⊣ φ`: for every formula `A` and non-empty context `Θ`,
`ψ[A] ≤ Θ ↔ A ≤ φ[Θ]`. -/
theorem adjoint_maxDecomp_toFormula {α : Type*} (A : Formula α) (Θ : NonemptyContext α) :
    maxDecompNC A ≤ Θ ↔ A ≤ toFormulaNC Θ := by
  change ContextLE A.maxDecomp Θ.ctx ↔ TamariLE A (Context.toFormula Θ.ctx Θ.ne_nil)
  constructor
  · intro hle
    have hΘ : Derivable Θ.ctx (Context.toFormula Θ.ctx Θ.ne_nil) :=
      (derivable_iff_toFormula_le Θ.ne_nil).mpr (TamariLE.refl _)
    have hψ : Derivable A.maxDecomp (Context.toFormula Θ.ctx Θ.ne_nil) := hle.multicut hΘ
    have hA : Derivable [A] (Context.toFormula Θ.ctx Θ.ne_nil) := by
      have := (Formula.isMaxDecomp_maxDecomp A).derivable_cons_iff []
        (Context.toFormula Θ.ctx Θ.ne_nil)
      exact this.mpr (by simpa using hψ)
    exact derivable_singleton_iff_tamariLE.mp hA
  · intro hle
    have hA : Derivable [A] (Context.toFormula Θ.ctx Θ.ne_nil) := completeness hle
    have hψ : Derivable A.maxDecomp (Context.toFormula Θ.ctx Θ.ne_nil) := by
      have := (Formula.isMaxDecomp_maxDecomp A).derivable_cons_iff []
        (Context.toFormula Θ.ctx Θ.ne_nil)
      simpa using this.mp hA
    rcases Θ with ⟨Θ, hΘ⟩
    change ContextLE A.maxDecomp Θ
    change Derivable A.maxDecomp (Context.toFormula Θ hΘ) at hψ
    have hψ_irr : Context.IsIrreducible A.maxDecomp := Formula.isIrreducible_maxDecomp A
    suffices hgen : ∀ (Γ : Context α), Context.IsIrreducible Γ →
        Derivable Γ (Context.toFormula Θ hΘ) → ContextLE Γ Θ from
      hgen A.maxDecomp hψ_irr hψ
    clear hle hA hψ hψ_irr
    induction Θ using List.reverseRecOn with
    | nil => exact absurd rfl hΘ
    | append_singleton Θ' B ih =>
      intro Γ hΓ hd
      by_cases hΘ' : Θ' = []
      · subst hΘ'
        simp only [List.nil_append, Context.toFormula_singleton] at hd ⊢
        exact ContextLE.single hd
      · rw [Context.toFormula_concat Θ' hΘ' B] at hd
        rcases focusing_completeness hd with ⟨df⟩
        cases df with
        | mulL _ => exact False.elim (Context.not_isIrreducible_mul _ _ _ hΓ)
        | @mulRFoc Γ₁ Γ₂ _ _ hΓ₁ d₁ d₂ =>
          exact ContextLE.append (ih hΘ' Γ₁ hΓ₁ ⟨d₁.toDeriv⟩) (ContextLE.single ⟨d₂.toDeriv⟩)

/-- `GaloisConnection` between `φ : NonemptyContext α → Formula α` and `i : A ↦ [A]`. -/
theorem galoisConnection_toFormula_singleton {α : Type*} :
    GaloisConnection (toFormulaNC (α := α)) (embedSingleton (α := α)) :=
  adjoint_toFormula_singleton

/-- `GaloisConnection` between `ψ : Formula α → NonemptyContext α` and `φ`. -/
theorem galoisConnection_maxDecomp_toFormula {α : Type*} :
    GaloisConnection (maxDecompNC (α := α)) (toFormulaNC (α := α)) :=
  adjoint_maxDecomp_toFormula

/-- Monotonicity of `φ` on non-empty contexts (consequence of `φ ⊣ i`). -/
theorem toFormulaNC_mono {α : Type*} {Γ Θ : NonemptyContext α} (h : Γ ≤ Θ) :
    toFormulaNC Γ ≤ toFormulaNC Θ :=
  galoisConnection_toFormula_singleton.monotone_l h

/-! ### Bottom elements: `0_Ω = Ω` and `⊥_Ω = φ[Ω]` (Propositions 2.10–2.11) -/

/-- Minimality of the atomic frontier context for formulas: `∂A ⟶ A` is derivable (where `∂A` is
viewed as the atomic context `Context.ofAtoms A.frontier`). -/
theorem derivable_ofAtoms_frontier {α : Type*} (A : Formula α) :
    Derivable (Context.ofAtoms A.frontier) A := by
  induction A with
  | atom p => exact Derivable.id (Formula.atom p)
  | mul A B ihA ihB =>
    rw [Formula.frontier_mul, Context.ofAtoms_append]
    exact Derivable.mulR ihA ihB

/-- Minimality of the atomic frontier context in the substitution order:
`Context.ofAtoms (∂Θ) ≤ Θ` for every context `Θ`. -/
theorem contextLE_ofAtoms_frontier {α : Type*} (Θ : Context α) :
    ContextLE (Context.ofAtoms (Context.frontier Θ)) Θ := by
  induction Θ with
  | nil => exact ContextLE.nil
  | cons A Θ' ih =>
    rw [Context.frontier_cons, Context.ofAtoms_append]
    exact ContextLE.append (ContextLE.single (derivable_ofAtoms_frontier A)) ih

/-- The left comb `φ[Ω]` is the least formula with frontier `Ω` (equation (2.2)). -/
theorem leftComb_le_of_frontier_eq {α : Type*} {Ω : List α} (hΩ : Ω ≠ [])
    {A : Formula α} (hA : A.frontier = Ω) :
    TamariLE (Context.toFormula (Context.ofAtoms Ω) (by simpa [Context.ofAtoms] using hΩ)) A := by
  subst hA
  exact soundness (derivable_ofAtoms_frontier A)

/-! ### Compositions of a list, refinement order, and pushouts (Propositions 2.12–2.13) -/

/-- A *composition* of a list `Ω` is a list of non-empty blocks `α = [Ω₁, ..., Ωₖ]` whose
concatenation (`flatten`) equals `Ω`. -/
@[ext]
structure ListComp {α : Type*} (Ω : List α) : Type _ where
  /-- The ordered list of non-empty blocks. -/
  blocks : List (List α)
  /-- Every block is non-empty. -/
  blocks_ne_nil : ∀ b ∈ blocks, b ≠ []
  /-- The concatenation of all blocks recovers `Ω`. -/
  flatten_blocks : blocks.flatten = Ω
  deriving DecidableEq

namespace ListComp

variable {α : Type*}

/-- The number of blocks in a composition. -/
abbrev length {Ω : List α} (c : ListComp Ω) : ℕ := c.blocks.length

@[simp]
theorem length_eq {Ω : List α} (c : ListComp Ω) : c.length = c.blocks.length := rfl

/-- The corresponding `Mathlib` integer composition `Composition Ω.length` recording block
lengths. -/
def toComposition {Ω : List α} (c : ListComp Ω) : Composition Ω.length where
  blocks := c.blocks.map List.length
  blocks_pos := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨b, hb, rfl⟩
    exact List.length_pos_iff.mpr (c.blocks_ne_nil b hb)
  blocks_sum := by
    rw [← List.length_flatten, c.flatten_blocks]

/-- Reconstruct a `ListComp Ω` from a `Composition Ω.length` by splitting `Ω` according to the
block lengths (`List.splitWrtComposition`). -/
def ofComposition (Ω : List α) (c : Composition Ω.length) : ListComp Ω where
  blocks := Ω.splitWrtComposition c
  blocks_ne_nil := by
    intro b hb
    have hlen : 0 < b.length := by
      have hmem : b.length ∈ (Ω.splitWrtComposition c).map List.length :=
        List.mem_map_of_mem hb
      rw [List.map_length_splitWrtComposition] at hmem
      exact c.blocks_pos hmem
    exact List.length_pos_iff.mp hlen
  flatten_blocks := List.flatten_splitWrtComposition Ω c

@[simp]
theorem toComposition_ofComposition (Ω : List α) (c : Composition Ω.length) :
    (ofComposition Ω c).toComposition = c := by
  ext1
  change (Ω.splitWrtComposition c).map List.length = c.blocks
  exact List.map_length_splitWrtComposition Ω c

private theorem splitWrtComposition_of_flatten {Ω : List α} (bs : List (List α))
    (c : Composition Ω.length) (hfl : bs.flatten = Ω) (hbl : bs.map List.length = c.blocks) :
    Ω.splitWrtComposition c = bs := by
  subst hfl
  exact List.splitWrtComposition_flatten bs (c := c) hbl

@[simp]
theorem ofComposition_toComposition {Ω : List α} (c : ListComp Ω) :
    ofComposition Ω c.toComposition = c := by
  ext1
  exact splitWrtComposition_of_flatten c.blocks c.toComposition c.flatten_blocks rfl

/-- Canonical bijection between `ListComp Ω` and `Composition Ω.length`. -/
def equivComposition (Ω : List α) : ListComp Ω ≃ Composition Ω.length where
  toFun := toComposition
  invFun := ofComposition Ω
  left_inv := ofComposition_toComposition
  right_inv := toComposition_ofComposition Ω

/-- Finiteness of `ListComp Ω`, inherited from `Composition Ω.length`. -/
instance instFintype (Ω : List α) : Fintype (ListComp Ω) :=
  Fintype.ofEquiv (Composition Ω.length) (equivComposition Ω).symm

/-- The boundary set `boundaries c ⊆ Fin (Ω.length + 1)` of a composition `c : ListComp Ω`,
via `Mathlib`'s `Composition.toCompositionAsSet`. -/
def boundaries {Ω : List α} (c : ListComp Ω) : Finset (Fin (Ω.length + 1)) :=
  c.toComposition.toCompositionAsSet.boundaries

/-- Composition `β ∘ α` of a composition `α : ListComp Ω` with a composition `β : ListComp α.blocks`
merging consecutive blocks of `α`. -/
def comp {Ω : List α} (a : ListComp Ω) (b : ListComp a.blocks) : ListComp Ω where
  blocks := b.blocks.map List.flatten
  blocks_ne_nil := by
    intro blk hblk
    rcases List.mem_map.mp hblk with ⟨grp, hgrp, rfl⟩
    have hgrp_ne : grp ≠ [] := b.blocks_ne_nil grp hgrp
    cases grp with
    | nil => exact absurd rfl hgrp_ne
    | cons x xs =>
      have hx_mem : x ∈ a.blocks := by
        rw [← b.flatten_blocks]
        exact List.mem_flatten.mpr ⟨x :: xs, hgrp, List.mem_cons_self⟩
      exact List.append_ne_nil_of_left_ne_nil (a.blocks_ne_nil x hx_mem) xs.flatten
  flatten_blocks := by
    rw [← List.flatten_flatten, b.flatten_blocks, a.flatten_blocks]

/-- **Refinement order** on compositions of `Ω`: `a ≤ a'` (written `Refines a a'`) iff there exists
a composition `b : ListComp a.blocks` such that `a' = b ∘ a`. -/
def Refines {Ω : List α} (a a' : ListComp Ω) : Prop :=
  ∃ b : ListComp a.blocks, comp a b = a'

/-- The identity (all-singletons) composition of a list `l`. -/
def idComp (l : List α) : ListComp l where
  blocks := l.map (fun x ↦ [x])
  blocks_ne_nil := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    exact List.cons_ne_nil _ _
  flatten_blocks := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]

/-- The one-block composition `[Ω]` of a non-empty list `Ω`. -/
def oneBlock {Ω : List α} (hΩ : Ω ≠ []) : ListComp Ω where
  blocks := [Ω]
  blocks_ne_nil := by
    intro b hb
    simp only [List.mem_singleton] at hb
    exact hb ▸ hΩ
  flatten_blocks := by simp

@[simp]
theorem comp_idComp {Ω : List α} (a : ListComp Ω) : comp a (idComp a.blocks) = a := by
  ext1
  change (a.blocks.map (fun x ↦ [x])).map List.flatten = a.blocks
  induction a.blocks with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Transport a `Composition n` across an equality `n = m`. -/
def castComposition {n m : ℕ} (h : n = m) (c : Composition n) : Composition m :=
  ⟨c.blocks, c.blocks_pos, c.blocks_sum.trans h⟩

private theorem splitWrtComposition_cast {T : Type*} {n m : ℕ} (h : n = m)
    (l : List T) (c : Composition n) :
    l.splitWrtComposition (castComposition h c) = l.splitWrtComposition c := by
  subst h; rfl

/-- Associative composition of coarsenings: if `b : ListComp a.blocks` and
`c : ListComp (comp a b).blocks`, then `c ∘ b : ListComp a.blocks` is the unique composition
satisfying `(c ∘ b) ∘ a = c ∘ (b ∘ a)`. -/
def compCoarse {Ω : List α} (a : ListComp Ω) (b : ListComp a.blocks)
    (c : ListComp (comp a b).blocks) : ListComp a.blocks where
  blocks :=
    (b.blocks.splitWrtComposition
      (castComposition (show (comp a b).blocks.length = b.blocks.length by
        simp [comp]) c.toComposition)).map List.flatten
  blocks_ne_nil := by
    intro blk hblk
    rcases List.mem_map.mp hblk with ⟨grp, hgrp, rfl⟩
    let c' := castComposition (show (comp a b).blocks.length = b.blocks.length by
      simp [comp]) c.toComposition
    have hpos : 0 < grp.length := by
      have hmem : grp.length ∈ (b.blocks.splitWrtComposition c').map List.length :=
        List.mem_map_of_mem hgrp
      rw [List.map_length_splitWrtComposition] at hmem
      exact c'.blocks_pos hmem
    cases grp with
    | nil => simp at hpos
    | cons x xs =>
      have hx_mem : x ∈ b.blocks := by
        rw [← List.flatten_splitWrtComposition b.blocks c']
        exact List.mem_flatten.mpr ⟨x :: xs, hgrp, List.mem_cons_self⟩
      exact List.append_ne_nil_of_left_ne_nil (b.blocks_ne_nil x hx_mem) xs.flatten
  flatten_blocks := by
    rw [← List.flatten_flatten, List.flatten_splitWrtComposition, b.flatten_blocks]

/-- Associativity of composition: `comp a (compCoarse a b c) = comp (comp a b) c`. -/
theorem comp_compCoarse {Ω : List α} (a : ListComp Ω) (b : ListComp a.blocks)
    (c : ListComp (comp a b).blocks) :
    comp a (compCoarse a b c) = comp (comp a b) c := by
  ext1
  let hlen : (comp a b).blocks.length = b.blocks.length := by simp [comp]
  let c' := castComposition hlen c.toComposition
  change ((b.blocks.splitWrtComposition c').map List.flatten).map List.flatten =
    c.blocks.map List.flatten
  have h1 : ∀ (ls : List (List (List (List α)))),
      (ls.map List.flatten).map List.flatten =
        (ls.map (List.map List.flatten)).map List.flatten := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x xs ih => simp [List.flatten_flatten, ih]
  rw [h1]
  congr 1
  have hmap : (b.blocks.splitWrtComposition c').map (List.map List.flatten) =
      (b.blocks.map List.flatten).splitWrtComposition c' := by
    have hfl : ((b.blocks.splitWrtComposition c').map (List.map List.flatten)).flatten =
        b.blocks.map List.flatten := by
      rw [← List.map_flatten, List.flatten_splitWrtComposition]
    have hbl : ((b.blocks.splitWrtComposition c').map (List.map List.flatten)).map List.length =
        c'.blocks := by
      rw [List.map_map]
      simpa [Function.comp_def, List.length_map] using
        List.map_length_splitWrtComposition b.blocks c'
    have hfl_len : ((b.blocks.splitWrtComposition c').map (List.map List.flatten)).flatten.length =
        b.blocks.length := by rw [hfl, List.length_map]
    have hsplit := List.splitWrtComposition_flatten
      ((b.blocks.splitWrtComposition c').map (List.map List.flatten))
      (c := castComposition hfl_len.symm c') hbl
    rw [splitWrtComposition_cast] at hsplit
    rw [← hfl]
    exact hsplit.symm
  rw [hmap]
  change (comp a b).blocks.splitWrtComposition (castComposition hlen c.toComposition) = c.blocks
  rw [splitWrtComposition_cast]
  exact congrArg ListComp.blocks (ofComposition_toComposition c)

theorem mem_boundaries_iff_exists_prefix {Ω : List α} (a : ListComp Ω)
    (k : Fin (Ω.length + 1)) :
    k ∈ a.boundaries ↔ ∃ i ≤ a.blocks.length, (a.blocks.take i).flatten.length = k.1 := by
  change k ∈ a.toComposition.toCompositionAsSet.boundaries ↔ _
  rw [Composition.toCompositionAsSet_boundaries]
  change k ∈ Finset.univ.map a.toComposition.boundary.toEmbedding ↔ _
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  have hlen : a.toComposition.length = a.blocks.length := List.length_map _
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.1, by have := i.2; omega, ?_⟩
    have hval := congrArg Fin.val hi
    change a.toComposition.sizeUpTo i.1 = k.1 at hval
    rw [Composition.sizeUpTo] at hval
    change ((a.blocks.map List.length).take i.1).sum = k.1 at hval
    rw [List.length_flatten, List.map_take]
    exact hval
  · rintro ⟨i, hi, hk⟩
    refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
    change a.toComposition.sizeUpTo i = k.1
    rw [Composition.sizeUpTo]
    change ((a.blocks.map List.length).take i).sum = k.1
    rw [← List.map_take, ← List.length_flatten]
    exact hk

/-- Key characterization: `a` refines `a'` iff the boundary set of `a'` is a subset of the
boundary set of `a` (since merging consecutive blocks removes interior boundaries). -/
theorem refines_iff_boundaries_subset {Ω : List α} {a a' : ListComp Ω} :
    Refines a a' ↔ a'.boundaries ⊆ a.boundaries := by
  constructor
  · rintro ⟨b, rfl⟩ k hk
    rw [mem_boundaries_iff_exists_prefix] at hk ⊢
    rcases hk with ⟨j, hj, hkj⟩
    change j ≤ (b.blocks.map List.flatten).length at hj
    change ((b.blocks.map List.flatten).take j).flatten.length = k.1 at hkj
    let prefixBlocks : List (List α) := (b.blocks.take j).flatten
    have hpref : prefixBlocks = a.blocks.take prefixBlocks.length := by
      have hfull : a.blocks = prefixBlocks ++ (b.blocks.drop j).flatten := by
        rw [← List.flatten_append, List.take_append_drop, b.flatten_blocks]
      rw [hfull, List.take_left]
    refine ⟨prefixBlocks.length, ?_, ?_⟩
    · have hfull : a.blocks = prefixBlocks ++ (b.blocks.drop j).flatten := by
        rw [← List.flatten_append, List.take_append_drop, b.flatten_blocks]
      rw [hfull, List.length_append]; omega
    · rw [← hpref]
      have hfl : prefixBlocks.flatten = ((b.blocks.map List.flatten).take j).flatten := by
        rw [← List.map_take, List.flatten_flatten]
      rw [hfl, hkj]
  · intro hsub
    have hsplit : ∀ (as bs : List (List α)),
        (∀ x ∈ as, x ≠ []) → (∀ y ∈ bs, y ≠ []) →
        as.flatten = bs.flatten →
        (∀ j ≤ bs.length, ∃ i ≤ as.length,
          (as.take i).flatten.length = (bs.take j).flatten.length) →
        ∃ gs : List (List (List α)), (∀ g ∈ gs, g ≠ []) ∧ gs.flatten = as ∧
          gs.map List.flatten = bs := by
      intro as bs
      induction bs generalizing as with
      | nil =>
        intro has _ hfl _
        have has_nil : as = [] := by
          cases as with
          | nil => rfl
          | cons x xs =>
            simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hfl
            exact absurd hfl.1 (has x List.mem_cons_self)
        subst has_nil
        exact ⟨[], by simp, rfl, rfl⟩
      | cons y ys ih =>
        intro has hbs hfl hbd
        rcases hbd 1 (by simp) with ⟨i, hi, hlen⟩
        simp only [List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hlen
        have hfl_split : (as.take i).flatten ++ (as.drop i).flatten = y ++ ys.flatten := by
          rw [← List.flatten_append, List.take_append_drop, hfl, List.flatten_cons]
        have hpair := List.append_inj hfl_split hlen
        have htake_ne : as.take i ≠ [] := by
          intro hnil
          have hy : y = [] := by rw [← hpair.1, hnil]; rfl
          exact hbs y List.mem_cons_self hy
        have hbd' : ∀ j ≤ ys.length, ∃ k ≤ (as.drop i).length,
            ((as.drop i).take k).flatten.length = (ys.take j).flatten.length := by
          intro j hj
          rcases hbd (j + 1) (by simp; omega) with ⟨i', hi', hlen'⟩
          simp only [List.take_succ_cons, List.flatten_cons, List.length_append] at hlen'
          have hii' : i ≤ i' := by
            by_contra hlt
            push Not at hlt
            have hlt_len : (as.take i').flatten.length < (as.take i).flatten.length := by
              have hsplit_i : as.take i = as.take i' ++ (as.drop i').take (i - i') := by
                rw [← List.take_append_drop i' (as.take i)]
                congr 1
                · rw [List.take_take, Nat.min_eq_left (by omega)]
                · rw [List.drop_take]
              rw [hsplit_i, List.flatten_append, List.length_append]
              have hne_rem : ((as.drop i').take (i - i')).flatten ≠ [] := by
                have hpos : 0 < ((as.drop i').take (i - i')).length := by
                  rw [List.length_take, List.length_drop]; omega
                cases hrem : (as.drop i').take (i - i') with
                | nil => simp [hrem] at hpos
                | cons z zs =>
                  have hz : z ∈ as := by
                    have hz1 : z ∈ (as.drop i').take (i - i') := by
                      rw [hrem]; exact List.mem_cons_self
                    exact List.mem_of_mem_drop (List.mem_of_mem_take hz1)
                  exact List.append_ne_nil_of_left_ne_nil (has z hz) _
              have hpos_fl : 0 < ((as.drop i').take (i - i')).flatten.length :=
                List.length_pos_iff.mpr hne_rem
              omega
            omega
          refine ⟨i' - i, by rw [List.length_drop]; omega, ?_⟩
          have htake_eq : as.take i' = as.take i ++ (as.drop i).take (i' - i) := by
            rw [← List.take_append_drop i (as.take i')]
            congr 1
            · rw [List.take_take, Nat.min_eq_left hii']
            · rw [List.drop_take]
          rw [htake_eq, List.flatten_append, List.length_append, hlen] at hlen'
          omega
        rcases ih (as.drop i) (fun x hx ↦ has x (List.mem_of_mem_drop hx))
          (fun z hz ↦ hbs z (List.mem_cons_of_mem y hz)) hpair.2 hbd' with
          ⟨gs, hgs_ne, hgs_fl, hgs_map⟩
        refine ⟨as.take i :: gs, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact htake_ne
          · exact hgs_ne g hg'
        · simp [hgs_fl]
        · simp [hpair.1, hgs_map]
    have hbd_cond : ∀ j ≤ a'.blocks.length, ∃ i ≤ a.blocks.length,
        (a.blocks.take i).flatten.length = (a'.blocks.take j).flatten.length := by
      intro j hj
      have hle : (a'.blocks.take j).flatten.length ≤ Ω.length := by
        have hlen_fl : a'.blocks.flatten.length = Ω.length :=
          congrArg List.length a'.flatten_blocks
        have hdecomp : a'.blocks.flatten =
            (a'.blocks.take j).flatten ++ (a'.blocks.drop j).flatten := by
          rw [← List.flatten_append, List.take_append_drop]
        have hlen_add := congrArg List.length hdecomp
        rw [List.length_append, hlen_fl] at hlen_add
        omega
      let k : Fin (Ω.length + 1) := ⟨(a'.blocks.take j).flatten.length, by omega⟩
      have hk' : k ∈ a'.boundaries :=
        (mem_boundaries_iff_exists_prefix a' k).mpr ⟨j, hj, rfl⟩
      have hk : k ∈ a.boundaries := hsub hk'
      exact (mem_boundaries_iff_exists_prefix a k).mp hk
    rcases hsplit a.blocks a'.blocks a.blocks_ne_nil a'.blocks_ne_nil
      (a.flatten_blocks.trans a'.flatten_blocks.symm) hbd_cond with
      ⟨gs, hgs_ne, hgs_fl, hgs_map⟩
    exact ⟨⟨gs, hgs_ne, hgs_fl⟩, by ext1; exact hgs_map⟩

/-- Two compositions of `Ω` are equal iff their boundary sets are equal. -/
theorem eq_iff_boundaries_eq {Ω : List α} {a a' : ListComp Ω} :
    a = a' ↔ a.boundaries = a'.boundaries := by
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 : a.toComposition.toCompositionAsSet = a'.toComposition.toCompositionAsSet := by
      ext1; exact h
    have h2 : a.toComposition = a'.toComposition :=
      (compositionEquiv Ω.length).injective h1
    exact (equivComposition Ω).injective h2

/-- Unique factorization of `b ∘ a = a'`: the coarsening composition `b` is uniquely determined by
`a` and `a'`. -/
theorem comp_inj_right {Ω : List α} {a : ListComp Ω} {b₁ b₂ : ListComp a.blocks}
    (h : comp a b₁ = comp a b₂) : b₁ = b₂ := by
  have hblocks : b₁.blocks.map List.flatten = b₂.blocks.map List.flatten :=
    congrArg ListComp.blocks h
  ext1
  have hinj : ∀ (gs₁ gs₂ : List (List (List α))),
      (∀ g ∈ gs₁, g ≠ []) → (∀ g ∈ gs₂, g ≠ []) →
      (∀ x ∈ gs₁.flatten, x ≠ []) →
      gs₁.flatten = gs₂.flatten →
      gs₁.map List.flatten = gs₂.map List.flatten →
      gs₁ = gs₂ := by
    intro gs₁
    induction gs₁ with
    | nil =>
      intro gs₂ _ _ _ _ hm
      cases gs₂ with
      | nil => rfl
      | cons _ _ => simp at hm
    | cons g₁ gs₁' ih =>
      intro gs₂ hne₁ hne₂ hx hfl hm
      cases gs₂ with
      | nil => simp at hm
      | cons g₂ gs₂' =>
        simp only [List.map_cons, List.cons.injEq] at hm
        simp only [List.flatten_cons] at hfl
        have hpref : ∀ {xs₁ ys₁ xs₂ ys₂ : List (List α)},
            (∀ x ∈ xs₁, x ≠ []) → (∀ x ∈ xs₂, x ≠ []) →
            xs₁ ++ ys₁ = xs₂ ++ ys₂ → xs₁.flatten = xs₂.flatten →
            xs₁ = xs₂ ∧ ys₁ = ys₂ := by
          intro xs₁
          induction xs₁ with
          | nil =>
            intro ys₁ xs₂ ys₂ _ hne2 happ hfl'
            cases xs₂ with
            | nil => exact ⟨rfl, by simpa using happ⟩
            | cons z zs =>
              simp only [List.flatten_nil, List.flatten_cons] at hfl'
              exact absurd (List.append_eq_nil_iff.mp hfl'.symm).1 (hne2 z List.mem_cons_self)
          | cons u us ihu =>
            intro ys₁ xs₂ ys₂ hne1 hne2 happ hfl'
            cases xs₂ with
            | nil =>
              simp only [List.flatten_cons, List.flatten_nil] at hfl'
              exact absurd (List.append_eq_nil_iff.mp hfl').1 (hne1 u List.mem_cons_self)
            | cons v vs =>
              simp only [List.cons_append, List.cons.injEq] at happ
              rcases happ with ⟨rfl, happ'⟩
              simp only [List.flatten_cons, List.append_cancel_left_eq] at hfl'
              rcases ihu (fun x h ↦ hne1 x (List.mem_cons_of_mem _ h))
                (fun x h ↦ hne2 x (List.mem_cons_of_mem _ h)) happ' hfl' with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
        have hne_g1 : ∀ x ∈ g₁, x ≠ [] :=
          fun x hx' ↦ hx x (List.mem_flatten.mpr ⟨g₁, List.mem_cons_self, hx'⟩)
        have hne_g2 : ∀ x ∈ g₂, x ≠ [] := by
          intro x hx'
          have hmem : x ∈ (g₂ :: gs₂').flatten :=
            List.mem_flatten.mpr ⟨g₂, List.mem_cons_self, hx'⟩
          rw [List.flatten_cons, ← hfl] at hmem
          exact hx x (by simpa [List.flatten_cons] using hmem)
        rcases hpref hne_g1 hne_g2 hfl hm.1 with ⟨rfl, hfl'⟩
        congr 1
        exact ih gs₂' (fun g hg ↦ hne₁ g (List.mem_cons_of_mem _ hg))
          (fun g hg ↦ hne₂ g (List.mem_cons_of_mem _ hg))
          (fun x hx' ↦ hx x (by simp [List.flatten_cons, hx']))
          hfl' hm.2
  exact hinj b₁.blocks b₂.blocks b₁.blocks_ne_nil b₂.blocks_ne_nil
    (fun x hx ↦ a.blocks_ne_nil x (b₁.flatten_blocks ▸ hx))
    (b₁.flatten_blocks.trans b₂.flatten_blocks.symm) hblocks

/-- Partial order instance on `ListComp Ω` given by refinement (`a ≤ a'` iff `a' = b ∘ a`). -/
instance instPartialOrder (Ω : List α) : PartialOrder (ListComp Ω) where
  le := Refines
  le_refl a := refines_iff_boundaries_subset.mpr (Finset.Subset.refl _)
  le_trans _ _ _ h₁ h₂ :=
    refines_iff_boundaries_subset.mpr
      ((refines_iff_boundaries_subset.mp h₂).trans (refines_iff_boundaries_subset.mp h₁))
  le_antisymm _ _ h₁ h₂ :=
    eq_iff_boundaries_eq.mpr
      (Finset.Subset.antisymm (refines_iff_boundaries_subset.mp h₂)
        (refines_iff_boundaries_subset.mp h₁))

/-- Join of two compositions `a, a' : ListComp Ω`, obtained by intersecting their boundary sets. -/
def supComp {Ω : List α} (a a' : ListComp Ω) : ListComp Ω :=
  ofComposition Ω
    ((compositionEquiv Ω.length).symm
      { boundaries := a.boundaries ∩ a'.boundaries
        zero_mem := Finset.mem_inter.mpr
          ⟨a.toComposition.toCompositionAsSet.zero_mem,
            a'.toComposition.toCompositionAsSet.zero_mem⟩
        getLast_mem := Finset.mem_inter.mpr
          ⟨a.toComposition.toCompositionAsSet.getLast_mem,
            a'.toComposition.toCompositionAsSet.getLast_mem⟩ })

@[simp]
theorem boundaries_supComp {Ω : List α} (a a' : ListComp Ω) :
    (supComp a a').boundaries = a.boundaries ∩ a'.boundaries := by
  simp only [supComp, boundaries, toComposition_ofComposition]
  exact congrArg CompositionAsSet.boundaries ((compositionEquiv Ω.length).apply_symm_apply _)

/-- Meet of two compositions `a, a' : ListComp Ω`, obtained by taking the union of their
boundary sets. -/
def infComp {Ω : List α} (a a' : ListComp Ω) : ListComp Ω :=
  ofComposition Ω
    ((compositionEquiv Ω.length).symm
      { boundaries := a.boundaries ∪ a'.boundaries
        zero_mem := Finset.mem_union_left _ a.toComposition.toCompositionAsSet.zero_mem
        getLast_mem := Finset.mem_union_left _ a.toComposition.toCompositionAsSet.getLast_mem })

@[simp]
theorem boundaries_infComp {Ω : List α} (a a' : ListComp Ω) :
    (infComp a a').boundaries = a.boundaries ∪ a'.boundaries := by
  simp only [infComp, boundaries, toComposition_ofComposition]
  exact congrArg CompositionAsSet.boundaries ((compositionEquiv Ω.length).apply_symm_apply _)

/-- Lattice structure on `ListComp Ω` (isomorphic to the Boolean lattice `2^n` when `Ω` has length
`n + 1`). -/
instance instLattice (Ω : List α) : Lattice (ListComp Ω) where
  sup := supComp
  inf := infComp
  le_sup_left a b := refines_iff_boundaries_subset.mpr (by simp)
  le_sup_right a b := refines_iff_boundaries_subset.mpr (by simp)
  sup_le a b c hac hbc :=
    refines_iff_boundaries_subset.mpr (by
      rw [boundaries_supComp]
      exact Finset.subset_inter (refines_iff_boundaries_subset.mp hac)
        (refines_iff_boundaries_subset.mp hbc))
  inf_le_left a b := refines_iff_boundaries_subset.mpr (by simp)
  inf_le_right a b := refines_iff_boundaries_subset.mpr (by simp)
  le_inf a b c hab hac :=
    refines_iff_boundaries_subset.mpr (by
      rw [boundaries_infComp]
      exact Finset.union_subset (refines_iff_boundaries_subset.mp hab)
        (refines_iff_boundaries_subset.mp hac))

/-- **Pushout of compositions:** any pair of compositions `a, a' : ListComp Ω`
has a pushout `(b, b')` with `b ∘ a = b' ∘ a' = a ⊔ a'`, such that for any `(g, g')` with
`g ∘ a = g' ∘ a'`, there exists a unique `d : ListComp (a ⊔ a').blocks` with `g = d ∘ b` and
`g' = d ∘ b'` (via `compCoarse`). -/
theorem exists_pushout {Ω : List α} (a a' : ListComp Ω) :
    ∃ (b : ListComp a.blocks) (b' : ListComp a'.blocks)
      (hb : comp a b = a ⊔ a') (hb' : comp a' b' = a ⊔ a'),
      ∀ (g : ListComp a.blocks) (g' : ListComp a'.blocks),
        comp a g = comp a' g' →
        ∃! d : ListComp (a ⊔ a').blocks,
          compCoarse a b (hb.symm ▸ d) = g ∧ compCoarse a' b' (hb'.symm ▸ d) = g' := by
  rcases (le_sup_left : a ≤ a ⊔ a') with ⟨b, hb⟩
  rcases (le_sup_right : a' ≤ a ⊔ a') with ⟨b', hb'⟩
  refine ⟨b, b', hb, hb', fun g g' hgg' ↦ ?_⟩
  have hle : a ⊔ a' ≤ comp a g :=
    sup_le ⟨g, rfl⟩ ⟨g', hgg'.symm⟩
  rcases hle with ⟨d, hd⟩
  refine ⟨d, ⟨?_, ?_⟩, fun d' ⟨hd'1, _⟩ ↦ ?_⟩
  · apply comp_inj_right (a := a)
    rw [comp_compCoarse]
    have htransport : ∀ {c : ListComp Ω} (hc : c = a ⊔ a'),
        comp c (hc.symm ▸ d) = comp (a ⊔ a') d := by
      rintro _ rfl; rfl
    rw [htransport hb, hd]
  · apply comp_inj_right (a := a')
    rw [comp_compCoarse]
    have htransport : ∀ {c : ListComp Ω} (hc : c = a ⊔ a'),
        comp c (hc.symm ▸ d) = comp (a ⊔ a') d := by
      rintro _ rfl; rfl
    rw [htransport hb', hd, hgg']
  · apply comp_inj_right (a := a ⊔ a')
    have h1 : comp a (compCoarse a b (hb.symm ▸ d')) = comp a g := congrArg (comp a) hd'1
    rw [comp_compCoarse] at h1
    have htransport : ∀ {c : ListComp Ω} (hc : c = a ⊔ a'),
        comp c (hc.symm ▸ d') = comp (a ⊔ a') d' := by
      rintro _ rfl; rfl
    rw [htransport hb] at h1
    exact h1.trans hd.symm

/-- Underlying composition `α_Γ : ListComp (∂Γ)` of a context `Γ`, sending
`(A₁, ..., Aₖ) ↦ (∂A₁; ...; ∂Aₖ)`. -/
def ofContext (Γ : Context α) : ListComp (Context.frontier Γ) where
  blocks := List.map Formula.frontier Γ
  blocks_ne_nil := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨A, _, rfl⟩
    exact A.frontier_ne_nil
  flatten_blocks := rfl

/-- Transport a `ListComp Ω₁` across a list equality `Ω₁ = Ω₂`. -/
def cast {Ω₁ Ω₂ : List α} (h : Ω₁ = Ω₂) (c : ListComp Ω₁) : ListComp Ω₂ :=
  h ▸ c

@[simp]
theorem cast_rfl {Ω : List α} (c : ListComp Ω) : cast rfl c = c := rfl

@[simp, grind =]
theorem blocks_ofContext (Γ : Context α) :
    (ofContext Γ).blocks = List.map Formula.frontier Γ := rfl

theorem blocks_ofContext_cons (A : Formula α) (Γ : Context α) :
    (ofContext (A :: Γ)).blocks = A.frontier :: (ofContext Γ).blocks := rfl

/-- **Monotonicity of `α`:** the map `(A₁, ..., Aₖ) ↦ (∂A₁; ...; ∂Aₖ)` is
monotone from the substitution order on contexts to the refinement order on compositions. -/
theorem ofContext_mono {Γ Θ : Context α} (h : ContextLE Γ Θ) :
    Refines (ofContext Γ) (cast h.frontier_eq.symm (ofContext Θ)) := by
  rw [refines_iff_boundaries_subset]
  intro k hk
  have hcast : ∀ {Ω₁ Ω₂ : List α} (heq : Ω₁ = Ω₂) (c : ListComp Ω₁) (m : Fin (Ω₂.length + 1)),
      m ∈ (cast heq c).boundaries ↔
        ∃ j ≤ c.blocks.length, (c.blocks.take j).flatten.length = m.1 := by
    rintro _ _ rfl c m
    exact mem_boundaries_iff_exists_prefix c m
  rcases (hcast h.frontier_eq.symm (ofContext Θ) k).mp hk with ⟨j, hj, hkj⟩
  rw [mem_boundaries_iff_exists_prefix]
  have hsplit := ContextLE.split_right (Θ₁ := Θ.take j) (Θ₂ := Θ.drop j)
    (by simpa [List.take_append_drop] using h)
  rcases hsplit with ⟨Γ₁, Γ₂, hΓeq, hle₁, _⟩
  refine ⟨Γ₁.length, ?_, ?_⟩
  · change Γ₁.length ≤ (List.map Formula.frontier Γ).length
    rw [List.length_map, hΓeq, List.length_append]
    omega
  · have htake : (ofContext Γ).blocks.take Γ₁.length = List.map Formula.frontier Γ₁ := by
      change (List.map Formula.frontier Γ).take Γ₁.length = List.map Formula.frontier Γ₁
      rw [hΓeq, List.map_append, List.take_left' (by simp)]
    rw [htake]
    change (Context.frontier Γ₁).length = k.1
    rw [hle₁.frontier_eq]
    have htakeΘ : (ofContext Θ).blocks.take j = List.map Formula.frontier (Θ.take j) := by
      change (List.map Formula.frontier Θ).take j = List.map Formula.frontier (Θ.take j)
      rw [List.map_take]
    rw [htakeΘ] at hkj
    exact hkj

/-- **Relatively prime contexts** have `α_Γ ⊔ α_Θ = oneBlock` iff their common interior boundaries
are empty, i.e., `boundaries (ofContext Γ) ∩ boundaries (ofContext Θ) = {0, Fin.last n}`. -/
theorem sup_eq_oneBlock_iff {Ω : List α} (hΩ : Ω ≠ []) (a a' : ListComp Ω) :
    a ⊔ a' = oneBlock hΩ ↔
      ∀ k ∈ a.boundaries ∩ a'.boundaries, k = 0 ∨ k = Fin.last Ω.length := by
  rw [eq_iff_boundaries_eq, show (a ⊔ a').boundaries = a.boundaries ∩ a'.boundaries from
    boundaries_supComp a a']
  have hone : (oneBlock hΩ).boundaries = {0, Fin.last Ω.length} := by
    ext k
    rw [mem_boundaries_iff_exists_prefix]
    simp only [oneBlock, List.length_singleton, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, hki⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · left; exact Fin.ext (by simpa using hki.symm)
      · right; exact Fin.ext (by simpa using hki.symm)
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
  rw [hone]
  constructor
  · intro heq k hk
    rw [heq] at hk
    simpa using hk
  · intro hall
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hall k
    · rintro (rfl | rfl)
      · exact Finset.mem_inter.mpr
          ⟨a.toComposition.toCompositionAsSet.zero_mem,
            a'.toComposition.toCompositionAsSet.zero_mem⟩
      · exact Finset.mem_inter.mpr
          ⟨a.toComposition.toCompositionAsSet.getLast_mem,
            a'.toComposition.toCompositionAsSet.getLast_mem⟩

end ListComp

end Papers.arxiv_1803_10080
