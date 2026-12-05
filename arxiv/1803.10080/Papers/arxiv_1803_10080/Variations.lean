module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v2 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.ContextLattice

import Mathlib.Data.List.Basic

/-!
# Sequent Calculus Variations, Examples, and Lemma 2.15 Proof Counterexample

This module formalizes the concrete examples and calculus variations discussed in Sections 0.2,
1.6, and 2 of *A sequent calculus for a semi-associative law*:

1. **Dual Tamari order (`DualDeriv`):** right-restricted left rule `Γ, A ∘ B ⟶ C` from
   `Γ, A, B ⟶ C`, capturing the reverse semi-associative law `A ∘ (B ∘ C) ≤ (A ∘ B) ∘ C`.
2. **Failure of cut-elimination when naively combining `•` and `∘` (`BiFormula`, `BiDeriv`,
   `BiCutFreeDeriv`):** the sequent `p ∘ q, r ⟶ p • (q • r)` is derivable with `cut` but has no
   cut-free derivation.
3. **Failure of naive focused coherence with a left-biased unit `I` (`UnitFormula`,
   `UnitFocDeriv`):** Uustalu's example of two distinct focused derivations of
   `p, I, q ⟹ (p • I) • q`.
4. **Worked examples:** the Section 0.2 derivation `(p • (q • r)) • s ≤ p • (q • (r • s))` and
   Example 2.18's 5-round Tamari join computation.
5. **Proof-step counterexample (`erratum_lem_join_pair_proof_counterexample`):** refuting the
   intermediate splitting step in the paper's proof of Lemma 2.15.

## Main declarations

* `DualDeriv`, `dualDeriv_iff_tamariLE_rev`: dual calculus and exact correspondence
  with the reverse Tamari order.
* `BiFormula`, `BiDeriv`, `BiCutFreeDeriv`,
  `biDeriv_failure_cut_elimination`: failure of cut-elimination when naively combining `•`
  and `∘`.
* `UnitFormula`, `UnitFocDeriv`, `unit_naive_coherence_counterexample`:
  Uustalu's two distinct focused derivations of `p, I, q ⟹ (p • I) • q`.
* `example_section0_2`, `exampleJoin_eq`: worked examples from Section 0.2 and
  Example 2.18.
* `erratum_lem_join_pair_proof_counterexample`: counterexample to the intermediate splitting
  claim in the proof of Lemma 2.15.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v2`):
* Section 0.2 (Introduction worked derivation): `example_section0_2`.
* Section 1.6 (dual calculus, cut-elimination failure for `•` + `∘`,
  unit coherence failure): `DualDeriv`, `dualDeriv_iff_tamariLE_rev`,
  `biDeriv_failure_cut_elimination`, `unit_naive_coherence_counterexample`.
* Example 2.18 (Section 2): `exampleJoin_eq`.

## Formalization notes

* Proof of Lemma 2.15 (`tamari-lmcs.tex`, lines 1035–1037) claims that
  `ψ[A], Γ ≤ ψ[C]` and `ψ[B], Θ ≤ ψ[C]` imply `ψ[C] = (Δ, Δ')` with `ψ[A], ψ[B] ≤ Δ` and
  `Γ, Θ ≤ Δ'`. Formalized counterexample: `erratum_lem_join_pair_proof_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

/-! ### Dual Tamari sequent calculus (`\mulop L`, `\mulop R`, Section 1.6) -/

section DualCalculus

variable {α : Type*}

/-- Mirror reflection of a formula, swapping left and right subformulas. -/
def Formula.mirror : Formula α → Formula α
  | .atom p => .atom p
  | .mul A B => .mul B.mirror A.mirror

@[simp, grind =]
theorem Formula.mirror_atom (p : α) : (Formula.atom p).mirror = Formula.atom p := rfl

@[simp, grind =]
theorem Formula.mirror_mul (A B : Formula α) :
    (Formula.mul A B).mirror = Formula.mul B.mirror A.mirror := rfl

@[simp, grind =]
theorem Formula.mirror_mirror (A : Formula α) : A.mirror.mirror = A := by
  induction A with
  | atom _ => rfl
  | mul A B ihA ihB => simp [ihA, ihB]

/-- Mirror reflection of a context, reversing order and reflecting each formula. -/
def Context.mirror (Γ : Context α) : Context α :=
  (List.map Formula.mirror Γ).reverse

@[simp, grind =]
theorem Context.mirror_nil : Context.mirror ([] : Context α) = [] := rfl

@[simp, grind =]
theorem Context.mirror_singleton (A : Formula α) : Context.mirror [A] = [A.mirror] := rfl

@[simp, grind =]
theorem Context.mirror_append (Γ Δ : Context α) :
    Context.mirror (Γ ++ Δ) = Context.mirror Δ ++ Context.mirror Γ := by
  simp [Context.mirror]

@[simp, grind =]
theorem Context.mirror_mirror (Γ : Context α) : Context.mirror (Context.mirror Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    change Context.mirror (Context.mirror ([A] ++ Γ)) = A :: Γ
    rw [Context.mirror_append, Context.mirror_append, ih]
    simp

/-- Closed derivations in the dual sequent calculus (`∘L`, `∘R`, `id`, `cut`), where the left
product rule acts at the *rightmost* end of the context. -/
inductive DualDeriv : Context α → Formula α → Type _
  | mulOpL {Γ : Context α} {A B C : Formula α} :
      DualDeriv (Γ ++ [A, B]) C → DualDeriv (Γ ++ [Formula.mul A B]) C
  | mulOpR {Γ Δ : Context α} {A B : Formula α} :
      DualDeriv Γ A → DualDeriv Δ B → DualDeriv (Γ ++ Δ) (Formula.mul A B)
  | id (A : Formula α) : DualDeriv [A] A
  | cut {Γ Θ Δ : Context α} {A B : Formula α} :
      DualDeriv Θ A → DualDeriv (Γ ++ A :: Δ) B → DualDeriv (Γ ++ Θ ++ Δ) B

/-- Derivability predicate in the dual Tamari sequent calculus. -/
def DualDerivable (Γ : Context α) (A : Formula α) : Prop :=
  Nonempty (DualDeriv Γ A)

/-- Definitional unfolding of `DualDerivable`. -/
theorem dualDerivable_def (Γ : Context α) (A : Formula α) :
    DualDerivable Γ A = Nonempty (DualDeriv Γ A) := rfl

private theorem tamariLE_mirror_iff {A B : Formula α} :
    TamariLE A.mirror B.mirror ↔ TamariLE B A := by
  suffices h : ∀ {X Y : Formula α}, TamariLE X Y → TamariLE Y.mirror X.mirror by
    exact ⟨fun h1 ↦ by simpa using h h1, fun h2 ↦ h h2⟩
  intro X Y hXY
  induction hXY with
  | refl X => exact TamariLE.refl _
  | trans _ _ ih₁ ih₂ => exact TamariLE.trans ih₂ ih₁
  | assoc A B C =>
    simp only [Formula.mirror_mul]
    exact TamariLE.assoc C.mirror B.mirror A.mirror
  | mul _ _ ih₁ ih₂ => exact TamariLE.mul ih₂ ih₁

private theorem deriv_mirror_of_dualDeriv {Γ : Context α} {A : Formula α}
    (d : DualDeriv Γ A) : Derivable (Context.mirror Γ) A.mirror := by
  induction d with
  | @mulOpL Γ A B C _ ih =>
    have h1 : Context.mirror (Γ ++ [Formula.mul A B]) =
        Formula.mul B.mirror A.mirror :: Context.mirror Γ := by
      simp [Context.mirror]
    have h2 : Context.mirror (Γ ++ [A, B]) =
        B.mirror :: A.mirror :: Context.mirror Γ := by
      simp [Context.mirror]
    rw [h1]
    rw [h2] at ih
    exact Derivable.mulL ih
  | @mulOpR Γ Δ A B _ _ ih₁ ih₂ =>
    rw [Context.mirror_append, Formula.mirror_mul]
    exact Derivable.mulR ih₂ ih₁
  | id A => exact Derivable.id A.mirror
  | @cut Γ Θ Δ A B _ _ ih₁ ih₂ =>
    have h1 : Context.mirror (Γ ++ Θ ++ Δ) =
        Context.mirror Δ ++ Context.mirror Θ ++ Context.mirror Γ := by
      simp [Context.mirror_append, List.append_assoc]
    have h2 : Context.mirror (Γ ++ A :: Δ) =
        Context.mirror Δ ++ A.mirror :: Context.mirror Γ := by
      have : Γ ++ A :: Δ = Γ ++ [A] ++ Δ := by simp
      rw [this, Context.mirror_append, Context.mirror_append]
      simp
    rw [h1]
    rw [h2] at ih₂
    exact Derivable.cut ih₁ ih₂

private theorem dualDerivable_mirror_of_deriv {Γ : Context α} {A : Formula α}
    (d : Deriv Γ A) : DualDerivable (Context.mirror Γ) A.mirror := by
  induction d with
  | @mulL A B C Δ _ ih =>
    have h1 : Context.mirror (Formula.mul A B :: Δ) =
        Context.mirror Δ ++ [Formula.mul B.mirror A.mirror] := by
      simp [Context.mirror]
    have h2 : Context.mirror (A :: B :: Δ) =
        Context.mirror Δ ++ [B.mirror, A.mirror] := by
      simp [Context.mirror]
    rw [h1]
    rw [h2] at ih
    rcases ih with ⟨d'⟩
    exact ⟨DualDeriv.mulOpL d'⟩
  | @mulR Γ Δ A B _ _ ih₁ ih₂ =>
    rw [Context.mirror_append, Formula.mirror_mul]
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩
    exact ⟨DualDeriv.mulOpR d₂ d₁⟩
  | id A => exact ⟨DualDeriv.id A.mirror⟩
  | @cut Γ Θ Δ A B _ _ ih₁ ih₂ =>
    have h1 : Context.mirror (Γ ++ Θ ++ Δ) =
        Context.mirror Δ ++ Context.mirror Θ ++ Context.mirror Γ := by
      simp [Context.mirror_append, List.append_assoc]
    have h2 : Context.mirror (Γ ++ A :: Δ) =
        Context.mirror Δ ++ A.mirror :: Context.mirror Γ := by
      have : Γ ++ A :: Δ = Γ ++ [A] ++ Δ := by simp
      rw [this, Context.mirror_append, Context.mirror_append]
      simp
    rw [h1]
    rw [h2] at ih₂
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩
    exact ⟨DualDeriv.cut d₁ d₂⟩

/-- Soundness and completeness of the right-restricted dual calculus: `A ⟶ B` is derivable in
`DualDeriv` if and only if `B ≤ A` in the Tamari order. -/
theorem dualDeriv_iff_tamariLE_rev {A B : Formula α} :
    DualDerivable [A] B ↔ TamariLE B A := by
  constructor
  · rintro ⟨d⟩
    have h := deriv_mirror_of_dualDeriv d
    rw [Context.mirror_singleton, derivable_singleton_iff_tamariLE] at h
    exact tamariLE_mirror_iff.mp h
  · intro hBA
    have hm : TamariLE A.mirror B.mirror := tamariLE_mirror_iff.mpr hBA
    rcases completeness hm with ⟨d⟩
    have hd := dualDerivable_mirror_of_deriv d
    simpa [Context.mirror_singleton] using hd

end DualCalculus

/-! ### Failure of cut-elimination when naively combining `•` and `∘` (Section 1.6) -/

section CombinedProducts

/-- Formulas with both left-biased product `•` (`mul`) and right-biased product `∘` (`mulOp`). -/
inductive BiFormula (α : Type*) : Type _
  | atom (p : α) : BiFormula α
  | mul (A B : BiFormula α) : BiFormula α
  | mulOp (A B : BiFormula α) : BiFormula α
  deriving DecidableEq, Repr

/-- Sequent calculus naively combining the rules for `•` (`mulL`, `mulR`) and `∘`
(`mulOpL`, `mulOpR`) together with `id` and `cut`. -/
inductive BiDeriv {α : Type*} : List (BiFormula α) → BiFormula α → Type _
  | mulL {A B C : BiFormula α} {Δ : List (BiFormula α)} :
      BiDeriv (A :: B :: Δ) C → BiDeriv (BiFormula.mul A B :: Δ) C
  | mulR {Γ Δ : List (BiFormula α)} {A B : BiFormula α} :
      BiDeriv Γ A → BiDeriv Δ B → BiDeriv (Γ ++ Δ) (BiFormula.mul A B)
  | mulOpL {Γ : List (BiFormula α)} {A B C : BiFormula α} :
      BiDeriv (Γ ++ [A, B]) C → BiDeriv (Γ ++ [BiFormula.mulOp A B]) C
  | mulOpR {Γ Δ : List (BiFormula α)} {A B : BiFormula α} :
      BiDeriv Γ A → BiDeriv Δ B → BiDeriv (Γ ++ Δ) (BiFormula.mulOp A B)
  | id (A : BiFormula α) : BiDeriv [A] A
  | cut {Γ Θ Δ : List (BiFormula α)} {A B : BiFormula α} :
      BiDeriv Θ A → BiDeriv (Γ ++ A :: Δ) B → BiDeriv (Γ ++ Θ ++ Δ) B

/-- Cut-free derivations in the naive combined `•` + `∘` calculus. -/
inductive BiCutFreeDeriv {α : Type*} : List (BiFormula α) → BiFormula α → Type _
  | mulL {A B C : BiFormula α} {Δ : List (BiFormula α)} :
      BiCutFreeDeriv (A :: B :: Δ) C → BiCutFreeDeriv (BiFormula.mul A B :: Δ) C
  | mulR {Γ Δ : List (BiFormula α)} {A B : BiFormula α} :
      BiCutFreeDeriv Γ A → BiCutFreeDeriv Δ B → BiCutFreeDeriv (Γ ++ Δ) (BiFormula.mul A B)
  | mulOpL {Γ : List (BiFormula α)} {A B C : BiFormula α} :
      BiCutFreeDeriv (Γ ++ [A, B]) C → BiCutFreeDeriv (Γ ++ [BiFormula.mulOp A B]) C
  | mulOpR {Γ Δ : List (BiFormula α)} {A B : BiFormula α} :
      BiCutFreeDeriv Γ A → BiCutFreeDeriv Δ B → BiCutFreeDeriv (Γ ++ Δ) (BiFormula.mulOp A B)
  | id (A : BiFormula α) : BiCutFreeDeriv [A] A

/-- Frontier of a `BiFormula`. -/
def BiFormula.frontier {α : Type*} : BiFormula α → List α
  | .atom p => [p]
  | .mul A B => A.frontier ++ B.frontier
  | .mulOp A B => A.frontier ++ B.frontier

private theorem biCutFreeDeriv_frontier_eq {α : Type*} {Γ : List (BiFormula α)} {A : BiFormula α}
    (d : BiCutFreeDeriv Γ A) : (Γ.map BiFormula.frontier).flatten = A.frontier := by
  induction d with
  | mulL _ ih => simpa [BiFormula.frontier, List.append_assoc] using ih
  | mulR _ _ ih₁ ih₂ => simp [BiFormula.frontier, ih₁, ih₂]
  | mulOpL _ ih => simpa [BiFormula.frontier, List.append_assoc] using ih
  | mulOpR _ _ ih₁ ih₂ => simp [BiFormula.frontier, ih₁, ih₂]
  | id A => simp

/-- Failure of cut-elimination when naively combining `•` and `∘`: for any atoms `p, q, r`, the
sequent `p ∘ q, r ⟶ p • (q • r)` is derivable in `BiDeriv` (using `cut`), yet admits no cut-free
derivation in `BiCutFreeDeriv`. -/
theorem biDeriv_failure_cut_elimination {α : Type*} (p q r : α) :
    Nonempty (BiDeriv [BiFormula.mulOp (.atom p) (.atom q), .atom r]
        (.mul (.atom p) (.mul (.atom q) (.atom r)))) ∧
    IsEmpty (BiCutFreeDeriv [BiFormula.mulOp (.atom p) (.atom q), .atom r]
        (.mul (.atom p) (.mul (.atom q) (.atom r)))) := by
  constructor
  · refine ⟨BiDeriv.cut (Γ := []) (Θ := [BiFormula.mulOp (.atom p) (.atom q)])
      (Δ := [.atom r]) (A := .mul (.atom p) (.atom q)) ?_ ?_⟩
    · exact BiDeriv.mulOpL (Γ := [])
        (BiDeriv.mulR (Γ := [.atom p]) (Δ := [.atom q]) (.id (.atom p)) (.id (.atom q)))
    · exact BiDeriv.mulL
        (BiDeriv.mulR (Γ := [.atom p]) (Δ := [.atom q, .atom r]) (.id (.atom p))
          (BiDeriv.mulR (Γ := [.atom q]) (Δ := [.atom r]) (.id (.atom q)) (.id (.atom r))))
  · refine ⟨fun d ↦ ?_⟩
    generalize hΓ : [BiFormula.mulOp (.atom p) (.atom q), .atom r] = Γ at d
    generalize hA : BiFormula.mul (.atom p) (.mul (.atom q) (.atom r)) = A at d
    cases d with
    | mulL _ => simp at hΓ
    | @mulOpL Γ' X Y _ _ =>
      have hlast := congrArg List.getLast? hΓ
      simp at hlast
    | mulOpR _ _ => simp at hA
    | id _ => simp at hΓ
    | @mulR Γ₁ Γ₂ A₁ A₂ d₁ _ =>
      simp only [BiFormula.mul.injEq] at hA
      rcases hA with ⟨rfl, rfl⟩
      have hfr1 := biCutFreeDeriv_frontier_eq d₁
      have hlen1 := congrArg List.length hfr1
      simp only [BiFormula.frontier, List.length_singleton] at hlen1
      cases Γ₁ with
      | nil => simp at hlen1
      | cons X Γ₁' =>
        simp only [List.cons_append, List.cons.injEq] at hΓ
        rw [← hΓ.1] at hlen1
        simp [BiFormula.frontier] at hlen1

end CombinedProducts

/-! ### Failure of naive coherence with a left-biased unit `I` (Uustalu's example, Section 1.6) -/

section UnitCoherence

/-- Formulas extended with a left-biased unit constant `I`. -/
inductive UnitFormula (α : Type*) : Type _
  | atom (p : α) : UnitFormula α
  | unit : UnitFormula α
  | mul (A B : UnitFormula α) : UnitFormula α
  deriving DecidableEq, Repr

/-- Naive irreducibility predicate for contexts with unit `I`: leftmost formula is not a product
(or context is empty); note `I` may still appear after an atom or at the head before `IL`. -/
def UnitContext.IsIrreducible {α : Type*} : List (UnitFormula α) → Prop
  | .mul _ _ :: _ => False
  | _ => True

/-- Focused derivations in the naive extension of the Tamari calculus with left-biased unit
rules `IL` (`I, Δ ⟹ C` from `Δ ⟹ C`) and `IR` (`· ⟹ I`). -/
inductive UnitFocDeriv {α : Type*} : List (UnitFormula α) → UnitFormula α → Type _
  | mulL {A B C : UnitFormula α} {Δ : List (UnitFormula α)} :
      UnitFocDeriv (A :: B :: Δ) C → UnitFocDeriv (.mul A B :: Δ) C
  | mulRFoc {Γ Δ : List (UnitFormula α)} {A B : UnitFormula α} :
      UnitContext.IsIrreducible Γ → UnitFocDeriv Γ A → UnitFocDeriv Δ B →
      UnitFocDeriv (Γ ++ Δ) (.mul A B)
  | idAtm (p : α) : UnitFocDeriv [.atom p] (.atom p)
  | unitL {Δ : List (UnitFormula α)} {C : UnitFormula α} :
      UnitFocDeriv Δ C → UnitFocDeriv (.unit :: Δ) C
  | unitR : UnitFocDeriv [] .unit

/-- Left premise context length of a `UnitFocDeriv` (used to distinguish derivations). -/
def UnitFocDeriv.leftContextLen {α : Type*} :
    {Γ : List (UnitFormula α)} → {A : UnitFormula α} → UnitFocDeriv Γ A → ℕ
  | _, _, .mulRFoc (Γ := Γ) _ _ _ => Γ.length
  | _, _, _ => 0

/-- Uustalu's counterexample to naive focused coherence with unit `I`: for any atoms `p, q`, the
sequent `p, I, q ⟹ (p • I) • q` has at least two distinct focused derivations in `UnitFocDeriv`. -/
theorem unit_naive_coherence_counterexample {α : Type*} (p q : α) :
    ∃ d₁ d₂ : UnitFocDeriv [.atom p, .unit, .atom q]
        (.mul (.mul (.atom p) .unit) (.atom q)), d₁ ≠ d₂ := by
  let d₁ : UnitFocDeriv [.atom p, .unit, .atom q] (.mul (.mul (.atom p) .unit) (.atom q)) :=
    UnitFocDeriv.mulRFoc (Γ := [.atom p, .unit]) (Δ := [.atom q]) trivial
      (UnitFocDeriv.mulRFoc (Γ := [.atom p]) (Δ := [.unit]) trivial
        (.idAtm p) (.unitL .unitR))
      (.idAtm q)
  let d₂ : UnitFocDeriv [.atom p, .unit, .atom q] (.mul (.mul (.atom p) .unit) (.atom q)) :=
    UnitFocDeriv.mulRFoc (Γ := [.atom p]) (Δ := [.unit, .atom q]) trivial
      (UnitFocDeriv.mulRFoc (Γ := [.atom p]) (Δ := []) trivial
        (.idAtm p) .unitR)
      (.unitL (.idAtm q))
  refine ⟨d₁, d₂, fun h ↦ ?_⟩
  have hlen := congrArg UnitFocDeriv.leftContextLen h
  simp [d₁, d₂, UnitFocDeriv.leftContextLen] at hlen

end UnitCoherence

/-! ### Worked Examples (Section 0.2, Example 1.11, Example 2.18) and Lemma 2.15 Proof Erratum -/

section ExamplesAndErrata

open Formula

/-- Worked derivation of `(p • (q • r)) • s ≤ p • (q • (r • s))` in the Tamari order and in the
focused sequent calculus. -/
theorem example_section0_2 {α : Type*} (p q r s : α) :
    TamariLE (mul (mul (atom p) (mul (atom q) (atom r))) (atom s))
      (mul (atom p) (mul (atom q) (mul (atom r) (atom s)))) ∧
    Nonempty (FocDeriv [mul (mul (atom p) (mul (atom q) (atom r))) (atom s)]
      (mul (atom p) (mul (atom q) (mul (atom r) (atom s))))) := by
  have df : FocDeriv [mul (mul (atom p) (mul (atom q) (atom r))) (atom s)]
      (mul (atom p) (mul (atom q) (mul (atom r) (atom s)))) :=
    .mulL (.mulL (.mulRFoc (Γ := [atom p]) (Δ := [mul (atom q) (atom r), atom s])
      (Context.isIrreducible_atom p []) (.idAtm p)
      (.mulL (.mulRFoc (Γ := [atom q]) (Δ := [atom r, atom s])
        (Context.isIrreducible_atom q []) (.idAtm q)
        (.mulRFoc (Γ := [atom r]) (Δ := [atom s])
          (Context.isIrreducible_atom r []) (.idAtm r) (.idAtm s))))))
  exact ⟨derivable_singleton_iff_tamariLE.mp ⟨df.toDeriv⟩, ⟨df⟩⟩

/-- Closed derivations in Lambek's associative sequent calculus using the unrestricted left
product rule `•L^amb` (`Γ, A • B, Δ ⟶ C` from `Γ, A, B, Δ ⟶ C`), together with `•R`, `id`, and
`cut`. -/
inductive AmbDeriv {α : Type*} : Context α → Formula α → Type _
  | mulLAmb {Γ : Context α} {A B C : Formula α} {Δ : Context α} :
      AmbDeriv (Γ ++ A :: B :: Δ) C → AmbDeriv (Γ ++ Formula.mul A B :: Δ) C
  | mulR {Γ Δ : Context α} {A B : Formula α} :
      AmbDeriv Γ A → AmbDeriv Δ B → AmbDeriv (Γ ++ Δ) (Formula.mul A B)
  | id (A : Formula α) : AmbDeriv [A] A
  | cut {Γ Θ Δ : Context α} {A B : Formula α} :
      AmbDeriv Θ A → AmbDeriv (Γ ++ A :: Δ) B → AmbDeriv (Γ ++ Θ ++ Δ) B

/-- Embedding of the left-restricted Tamari calculus `Deriv` into Lambek's unrestricted
associative calculus `AmbDeriv`. -/
def Deriv.toAmbDeriv {α : Type*} : {Γ : Context α} → {A : Formula α} →
    Deriv Γ A → AmbDeriv Γ A
  | _, _, .mulL d => .mulLAmb (Γ := []) d.toAmbDeriv
  | _, _, .mulR d₁ d₂ => .mulR d₁.toAmbDeriv d₂.toAmbDeriv
  | _, _, .id A => .id A
  | _, _, .cut d₁ d₂ => .cut d₁.toAmbDeriv d₂.toAmbDeriv

/-- In Lambek's unrestricted calculus `AmbDeriv`, the converse entailment
`p • (q • (r • s)) ⟶ (p • (q • r)) • s` is derivable, whereas it fails in the left-restricted
Tamari calculus `Deriv` and in the Tamari order `TamariLE`. -/
theorem example_section0_2_converse {α : Type*} (p q r s : α) :
    Nonempty (AmbDeriv [mul (atom p) (mul (atom q) (mul (atom r) (atom s)))]
      (mul (mul (atom p) (mul (atom q) (atom r))) (atom s))) ∧
    ¬ Derivable [mul (atom p) (mul (atom q) (mul (atom r) (atom s)))]
      (mul (mul (atom p) (mul (atom q) (atom r))) (atom s)) ∧
    ¬ TamariLE (mul (atom p) (mul (atom q) (mul (atom r) (atom s))))
      (mul (mul (atom p) (mul (atom q) (atom r))) (atom s)) := by
  have hAmb : AmbDeriv [mul (atom p) (mul (atom q) (mul (atom r) (atom s)))]
      (mul (mul (atom p) (mul (atom q) (atom r))) (atom s)) := by
    refine AmbDeriv.mulLAmb (Γ := []) (Δ := []) ?_
    refine AmbDeriv.mulLAmb (Γ := [atom p]) (Δ := []) ?_
    refine AmbDeriv.mulLAmb (Γ := [atom p, atom q]) (Δ := []) ?_
    exact AmbDeriv.mulR (Γ := [atom p, atom q, atom r]) (Δ := [atom s])
      (AmbDeriv.mulR (Γ := [atom p]) (Δ := [atom q, atom r])
        (.id (atom p))
        (AmbDeriv.mulR (Γ := [atom q]) (Δ := [atom r]) (.id (atom q)) (.id (atom r))))
      (.id (atom s))
  have hNotTam : ¬ TamariLE (mul (atom p) (mul (atom q) (mul (atom r) (atom s))))
      (mul (mul (atom p) (mul (atom q) (atom r))) (atom s)) := by
    intro hle
    have h := (Formula.maxDecomp_mono hle).length_le
    simp [Formula.maxDecomp_mul, Formula.maxDecomp_atom] at h
  refine ⟨⟨hAmb⟩, fun hd ↦ hNotTam (derivable_singleton_iff_tamariLE.mp hd), hNotTam⟩

/-- Comparison between an unfocused derivation using `cut`, non-atomic `id`, and left-inverting
`•R` against a focused derivation of `((p • q) • r) • s ⟶ p • ((q • r) • s)`. -/
theorem example_cut_vs_focused {α : Type*} (p q r s : α) :
    ∃ (dUnfoc : Deriv [mul (mul (mul (atom p) (atom q)) (atom r)) (atom s)]
        (mul (atom p) (mul (mul (atom q) (atom r)) (atom s))))
      (dFoc : FocDeriv [mul (mul (mul (atom p) (atom q)) (atom r)) (atom s)]
        (mul (atom p) (mul (mul (atom q) (atom r)) (atom s)))),
      ¬ dUnfoc.IsFocused ∧ dFoc.toDeriv.IsFocused := by
  let sa : ∀ (A B C : Formula α), Deriv [mul (mul A B) C] (mul A (mul B C)) := fun A B C ↦
    .mulL (.mulL (.mulR (Γ := [A]) (Δ := [B, C]) (.id A)
      (.mulR (Γ := [B]) (Δ := [C]) (.id B) (.id C))))
  let dUnfoc : Deriv [mul (mul (mul (atom p) (atom q)) (atom r)) (atom s)]
      (mul (atom p) (mul (mul (atom q) (atom r)) (atom s))) :=
    .cut (Γ := []) (Δ := [])
      (.mulL (.mulR (Γ := [mul (mul (atom p) (atom q)) (atom r)]) (Δ := [atom s])
        (sa (atom p) (atom q) (atom r)) (.id (atom s))))
      (sa (atom p) (mul (atom q) (atom r)) (atom s))
  let dFoc : FocDeriv [mul (mul (mul (atom p) (atom q)) (atom r)) (atom s)]
      (mul (atom p) (mul (mul (atom q) (atom r)) (atom s))) :=
    .mulL (.mulL (.mulL (.mulRFoc (Γ := [atom p]) (Δ := [atom q, atom r, atom s])
      (Context.isIrreducible_atom p []) (.idAtm p)
      (.mulRFoc (Γ := [atom q, atom r]) (Δ := [atom s])
        (Context.isIrreducible_atom q [atom r])
        (.mulRFoc (Γ := [atom q]) (Δ := [atom r])
          (Context.isIrreducible_atom q []) (.idAtm q) (.idAtm r))
        (.idAtm s)))))
  exact ⟨dUnfoc, dFoc, Deriv.not_isFocused_cut _ _, dFoc.toDeriv_isFocused⟩

private theorem singleton_sup_contextFrontier {α : Type*} {Ω : List α} (hΩ : Ω ≠ [])
    (X : FormulaFrontier Ω) (Θ : ContextFrontier Ω) :
    let hΘ : Θ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Θ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    (⟨[X.1], by simp [X.2]⟩ : ContextFrontier Ω) ⊔ Θ =
      ⟨[(X ⊔ ⟨Context.toFormula Θ.ctx hΘ, by simp [Θ.frontier_eq]⟩).1],
        by simp [(X ⊔ _).2]⟩ := by
  intro hΘ
  let Y : FormulaFrontier Ω := ⟨Context.toFormula Θ.ctx hΘ, by simp [Θ.frontier_eq]⟩
  let M : FormulaFrontier Ω := X ⊔ Y
  apply (IsLUB.unique _ isLUB_pair).symm
  constructor
  · intro Z hZ
    rcases hZ with hZX | hZΘ
    · rw [hZX]
      change ContextLE [X.1] [M.1]
      rw [ContextLE.iff_singleton_right, derivable_singleton_iff_tamariLE]
      exact (le_sup_left : X ≤ M)
    · rw [Set.mem_singleton_iff] at hZΘ
      rw [hZΘ]
      change ContextLE Θ.ctx [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΘ]
      exact (le_sup_right : Y ≤ M)
  · intro Δ hΔ
    have hXΔ : ContextLE [X.1] Δ.ctx := hΔ (Set.mem_insert _ _)
    have hΘΔ : ContextLE Θ.ctx Δ.ctx := hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hlen_le : Δ.ctx.length ≤ 1 := by simpa using hXΔ.length_le
    have hΔ_ne : Δ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Δ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    have hlen1 : Δ.ctx.length = 1 := by
      have := List.length_pos_iff.mpr hΔ_ne; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨D, hDeq⟩
    have hDfr : D.frontier = Ω := by
      have hf := Δ.frontier_eq; rwa [hDeq, Context.frontier_singleton] at hf
    have hXD : X ≤ ⟨D, hDfr⟩ := by
      change TamariLE X.1 D
      rw [← derivable_singleton_iff_tamariLE, ← ContextLE.iff_singleton_right, ← hDeq]
      exact hXΔ
    have hYD : Y ≤ ⟨D, hDfr⟩ := by
      change TamariLE (Context.toFormula Θ.ctx hΘ) D
      rw [← derivable_iff_toFormula_le hΘ, ← ContextLE.iff_singleton_right, ← hDeq]
      exact hΘΔ
    change ContextLE [M.1] Δ.ctx
    rw [hDeq, ContextLE.iff_singleton_right, derivable_singleton_iff_tamariLE]
    exact sup_le hXD hYD

private theorem pair_sup_pair_of_frontier_len_ne {α : Type*} {Ω : List α} (hΩ : Ω ≠ [])
    (U₁ U₂ V₁ V₂ : Formula α)
    (hU : Context.frontier [U₁, U₂] = Ω) (hV : Context.frontier [V₁, V₂] = Ω)
    (hne : U₁.frontier.length ≠ V₁.frontier.length) :
    (⟨[U₁, U₂], hU⟩ : ContextFrontier Ω) ⊔ ⟨[V₁, V₂], hV⟩ =
      ⟨[(⟨mul U₁ U₂, by simpa using hU⟩ ⊔ ⟨mul V₁ V₂, by simpa using hV⟩ :
          FormulaFrontier Ω).1],
        by simp [((⟨mul U₁ U₂, by simpa using hU⟩ : FormulaFrontier Ω) ⊔ _).2]⟩ := by
  let X : FormulaFrontier Ω := ⟨mul U₁ U₂, by simpa using hU⟩
  let Y : FormulaFrontier Ω := ⟨mul V₁ V₂, by simpa using hV⟩
  let M : FormulaFrontier Ω := X ⊔ Y
  apply (IsLUB.unique _ isLUB_pair).symm
  constructor
  · intro Z hZ
    rcases hZ with hZU | hZV
    · rw [hZU]
      change ContextLE [U₁, U₂] [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le (List.cons_ne_nil _ _)]
      exact (le_sup_left : X ≤ M)
    · rw [Set.mem_singleton_iff] at hZV
      rw [hZV]
      change ContextLE [V₁, V₂] [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le (List.cons_ne_nil _ _)]
      exact (le_sup_right : Y ≤ M)
  · rintro ⟨L, hLfr⟩ hΔ
    have hUΔ : ContextLE [U₁, U₂] L := hΔ (Set.mem_insert _ _)
    have hVΔ : ContextLE [V₁, V₂] L := hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hlen_le : L.length ≤ 2 := by simpa using hUΔ.length_le
    have hΔ_ne : L ≠ [] := fun h ↦
      hΩ (by rw [h, Context.frontier_nil] at hLfr; exact hLfr.symm)
    have hlen_ne2 : L.length ≠ 2 := by
      intro h2
      have hfU := hUΔ.forall₂_tamariLE_of_length_eq h2.symm
      have hfV := hVΔ.forall₂_tamariLE_of_length_eq h2.symm
      cases hfU with
      | cons hUD₁ _ =>
        cases hfV with
        | cons hVD₁ _ =>
          exact hne (by rw [hUD₁.frontier_eq, hVD₁.frontier_eq])
    have hlen1 : L.length = 1 := by
      have := List.length_pos_iff.mpr hΔ_ne; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨D, hDeq⟩
    have hDfr : D.frontier = Ω := by rwa [hDeq, Context.frontier_singleton] at hLfr
    have hXD : X ≤ ⟨D, hDfr⟩ := by
      change TamariLE (Context.toFormula [U₁, U₂] (List.cons_ne_nil _ _)) D
      rw [← derivable_iff_toFormula_le (List.cons_ne_nil _ _),
        ← ContextLE.iff_singleton_right, ← hDeq]
      exact hUΔ
    have hYD : Y ≤ ⟨D, hDfr⟩ := by
      change TamariLE (Context.toFormula [V₁, V₂] (List.cons_ne_nil _ _)) D
      rw [← derivable_iff_toFormula_le (List.cons_ne_nil _ _),
        ← ContextLE.iff_singleton_right, ← hDeq]
      exact hVΔ
    change ContextLE [M.1] L
    rw [hDeq, ContextLE.iff_singleton_right, derivable_singleton_iff_tamariLE]
    exact sup_le hXD hYD

/-- Five-round join calculation: for any atoms `p, q, r, s, t, u, v`,
the join of `A = p • ((q • (r • ((s • t) • u))) • v)` and
`B = (p • (q • r)) • ((s • t) • (u • v))` in `FormulaFrontier [p, q, r, s, t, u, v]` equals
`p • (q • (r • ((s • t) • (u • v))))`. -/
theorem exampleJoin_eq {α : Type*} (p q r s t u v : α) :
    let Ω : List α := [p, q, r, s, t, u, v]
    let A : FormulaFrontier Ω :=
      ⟨mul (atom p) (mul (mul (atom q) (mul (atom r) (mul (mul (atom s) (atom t)) (atom u))))
        (atom v)), rfl⟩
    let B : FormulaFrontier Ω :=
      ⟨mul (mul (atom p) (mul (atom q) (atom r)))
        (mul (mul (atom s) (atom t)) (mul (atom u) (atom v))), rfl⟩
    let C : FormulaFrontier Ω :=
      ⟨mul (atom p) (mul (atom q) (mul (atom r)
        (mul (mul (atom s) (atom t)) (mul (atom u) (atom v))))), rfl⟩
    A ⊔ B = C := by
  intro Ω A B C
  -- Round 5 & Round 4: `A₄ = ((s • t) • u) • v`, `B₄ = (s • t) • (u • v)` on `[s, t, u, v]`.
  let A₄ : FormulaFrontier [s, t, u, v] :=
    ⟨mul (mul (mul (atom s) (atom t)) (atom u)) (atom v), rfl⟩
  let B₄ : FormulaFrontier [s, t, u, v] :=
    ⟨mul (mul (atom s) (atom t)) (mul (atom u) (atom v)), rfl⟩
  have hR5 : (⟨[atom u, atom v], rfl⟩ : ContextFrontier [u, v]) ⊔
      ⟨[mul (atom u) (atom v)], rfl⟩ = ⟨[mul (atom u) (atom v)], rfl⟩ :=
    sup_eq_right.mpr (botContextFrontier_le [u, v] ⟨[mul (atom u) (atom v)], rfl⟩)
  have hR4_tail : (⟨[atom t, atom u, atom v], rfl⟩ : ContextFrontier [t, u, v]) ⊔
      ⟨[atom t, mul (atom u) (atom v)], rfl⟩ =
      ⟨[atom t, mul (atom u) (atom v)], rfl⟩ := by
    have hc := cons_sup_cons (⟨atom t, rfl⟩ : FormulaFrontier [t]) ⟨atom t, rfl⟩
      (⟨[atom u, atom v], rfl⟩ : ContextFrontier [u, v]) ⟨[mul (atom u) (atom v)], rfl⟩
    simpa [sup_idem, hR5] using hc
  have hR4_ctx : maxDecompFrontier A₄ ⊔ maxDecompFrontier B₄ =
      ⟨[atom s, atom t, mul (atom u) (atom v)], rfl⟩ := by
    change (⟨[atom s, atom t, atom u, atom v], rfl⟩ : ContextFrontier [s, t, u, v]) ⊔
      ⟨[atom s, atom t, mul (atom u) (atom v)], rfl⟩ = _
    have hc := cons_sup_cons (⟨atom s, rfl⟩ : FormulaFrontier [s]) ⟨atom s, rfl⟩
      (⟨[atom t, atom u, atom v], rfl⟩ : ContextFrontier [t, u, v])
      ⟨[atom t, mul (atom u) (atom v)], rfl⟩
    simpa [sup_idem, hR4_tail] using hc
  have hR4 : A₄ ⊔ B₄ = B₄ := by
    rw [sup_formulaFrontier_eq_toFormula_maxDecomp_sup (by simp) A₄ B₄, hR4_ctx]
    rfl
  -- Round 3: `A₃ = (r • ((s • t) • u)) • v`, `B₃ = r • B₄` on `[r, s, t, u, v]`.
  let A₃ : FormulaFrontier [r, s, t, u, v] :=
    ⟨mul (mul (atom r) (mul (mul (atom s) (atom t)) (atom u))) (atom v), rfl⟩
  let B₃ : FormulaFrontier [r, s, t, u, v] := ⟨mul (atom r) B₄.1, rfl⟩
  have hR3_tail :
      ((⟨[mul (mul (atom s) (atom t)) (atom u), atom v], rfl⟩ :
          ContextFrontier [s, t, u, v]) ⊔ ⟨[B₄.1], rfl⟩) =
        ⟨[B₄.1], rfl⟩ := by
    rw [sup_comm, singleton_sup_contextFrontier (by simp) B₄
      ⟨[mul (mul (atom s) (atom t)) (atom u), atom v], rfl⟩]
    ext1
    change [(B₄ ⊔ A₄).1] = [B₄.1]
    rw [sup_comm, hR4]
  have hR3_ctx : maxDecompFrontier A₃ ⊔ maxDecompFrontier B₃ = ⟨[atom r, B₄.1], rfl⟩ := by
    change (⟨[atom r, mul (mul (atom s) (atom t)) (atom u), atom v], rfl⟩ :
        ContextFrontier [r, s, t, u, v]) ⊔ ⟨[atom r, B₄.1], rfl⟩ = _
    have hc := cons_sup_cons (⟨atom r, rfl⟩ : FormulaFrontier [r]) ⟨atom r, rfl⟩
      (⟨[mul (mul (atom s) (atom t)) (atom u), atom v], rfl⟩ : ContextFrontier [s, t, u, v])
      ⟨[B₄.1], rfl⟩
    simpa [sup_idem, hR3_tail] using hc
  have hR3 : A₃ ⊔ B₃ = B₃ := by
    rw [sup_formulaFrontier_eq_toFormula_maxDecomp_sup (by simp) A₃ B₃, hR3_ctx]
    rfl
  -- Round 2: `A₂ = (q • (r • ((s • t) • u))) • v`, `B₂ = (q • r) • B₄` on `[q, r, s, t, u, v]`.
  let A₂ : FormulaFrontier [q, r, s, t, u, v] :=
    ⟨mul (mul (atom q) (mul (atom r) (mul (mul (atom s) (atom t)) (atom u)))) (atom v), rfl⟩
  let B₂ : FormulaFrontier [q, r, s, t, u, v] := ⟨mul (mul (atom q) (atom r)) B₄.1, rfl⟩
  let C₂ : FormulaFrontier [q, r, s, t, u, v] := ⟨mul (atom q) B₃.1, rfl⟩
  have hR2_tail :
      ((⟨[mul (atom r) (mul (mul (atom s) (atom t)) (atom u)), atom v], rfl⟩ :
          ContextFrontier [r, s, t, u, v]) ⊔ ⟨[atom r, B₄.1], rfl⟩) =
        ⟨[B₃.1], rfl⟩ := by
    rw [pair_sup_pair_of_frontier_len_ne (Ω := [r, s, t, u, v]) (by simp)
      (mul (atom r) (mul (mul (atom s) (atom t)) (atom u))) (atom v) (atom r) B₄.1 rfl rfl
      (by simp)]
    ext1
    change [(A₃ ⊔ B₃).1] = [B₃.1]
    rw [hR3]
  have hR2_ctx : maxDecompFrontier A₂ ⊔ maxDecompFrontier B₂ = ⟨[atom q, B₃.1], rfl⟩ := by
    change (⟨[atom q, mul (atom r) (mul (mul (atom s) (atom t)) (atom u)), atom v], rfl⟩ :
        ContextFrontier [q, r, s, t, u, v]) ⊔ ⟨[atom q, atom r, B₄.1], rfl⟩ = _
    have hc := cons_sup_cons (⟨atom q, rfl⟩ : FormulaFrontier [q]) ⟨atom q, rfl⟩
      (⟨[mul (atom r) (mul (mul (atom s) (atom t)) (atom u)), atom v], rfl⟩ :
        ContextFrontier [r, s, t, u, v])
      ⟨[atom r, B₄.1], rfl⟩
    simpa [sup_idem, hR2_tail] using hc
  have hR2 : A₂ ⊔ B₂ = C₂ := by
    rw [sup_formulaFrontier_eq_toFormula_maxDecomp_sup (by simp) A₂ B₂, hR2_ctx]
    rfl
  -- Round 1: `A = p • A₂`, `B = (p • (q • r)) • B₄` on `[p, q, r, s, t, u, v]`.
  have hR1_tail :
      ((⟨[A₂.1], rfl⟩ : ContextFrontier [q, r, s, t, u, v]) ⊔
        ⟨[mul (atom q) (atom r), B₄.1], rfl⟩) = ⟨[C₂.1], rfl⟩ := by
    rw [singleton_sup_contextFrontier (by simp) A₂ ⟨[mul (atom q) (atom r), B₄.1], rfl⟩]
    ext1
    change [(A₂ ⊔ B₂).1] = [C₂.1]
    rw [hR2]
  have hR1_ctx : maxDecompFrontier A ⊔ maxDecompFrontier B = ⟨[atom p, C₂.1], rfl⟩ := by
    change (⟨[atom p, A₂.1], rfl⟩ : ContextFrontier Ω) ⊔
      ⟨[atom p, mul (atom q) (atom r), B₄.1], rfl⟩ = _
    have hc := cons_sup_cons (⟨atom p, rfl⟩ : FormulaFrontier [p]) ⟨atom p, rfl⟩
      (⟨[A₂.1], rfl⟩ : ContextFrontier [q, r, s, t, u, v])
      ⟨[mul (atom q) (atom r), B₄.1], rfl⟩
    simpa [sup_idem, hR1_tail] using hc
  rw [sup_formulaFrontier_eq_toFormula_maxDecomp_sup (by simp [Ω]) A B, hR1_ctx]
  rfl

/-- **Counterexample to the intermediate splitting step in the context-pair join proof:**
for `A = B = p • q`, `Γ = Θ = [r]`, `C = p • (q • r)`, the hypotheses `ψ[A], Γ ≤ ψ[C]` and
`ψ[B], Θ ≤ ψ[C]` hold, yet `ψ[C] = [p, q • r]` admits no split `Δ ++ Δ'` with `ψ[A], ψ[B] ≤ Δ`
and `Γ, Θ ≤ Δ'`. -/
theorem erratum_lem_join_pair_proof_counterexample {α : Type*} (p q r : α) :
    let A : Formula α := mul (atom p) (atom q)
    let B : Formula α := mul (atom p) (atom q)
    let Γ : Context α := [atom r]
    let Θ : Context α := [atom r]
    let C : Formula α := mul (atom p) (mul (atom q) (atom r))
    Derivable (A :: Γ) C ∧ Derivable (B :: Θ) C ∧
    ContextLE (A.maxDecomp ++ Γ) C.maxDecomp ∧ ContextLE (B.maxDecomp ++ Θ) C.maxDecomp ∧
    ¬ ∃ Δ Δ' : Context α, C.maxDecomp = Δ ++ Δ' ∧
        ContextLE A.maxDecomp Δ ∧ ContextLE B.maxDecomp Δ ∧
        ContextLE Γ Δ' ∧ ContextLE Θ Δ' := by
  intro A B Γ Θ C
  have hd : Derivable (A :: Γ) C :=
    Derivable.mulL (Derivable.mulR (Γ := [atom p]) (Δ := [atom q, atom r]) (Derivable.id (atom p))
      (Derivable.mulR (Γ := [atom q]) (Δ := [atom r])
        (Derivable.id (atom q)) (Derivable.id (atom r))))
  have hle : ContextLE (A.maxDecomp ++ Γ) C.maxDecomp := by
    change ContextLE ([atom p] ++ [atom q, atom r]) ([atom p] ++ [mul (atom q) (atom r)])
    exact ContextLE.append (ContextLE.refl [atom p])
      (ContextLE.single (Derivable.mulR (Γ := [atom q]) (Δ := [atom r])
        (Derivable.id (atom q)) (Derivable.id (atom r))))
  refine ⟨hd, hd, hle, hle, ?_⟩
  rintro ⟨Δ, Δ', hsplit, hAΔ, _, _, _⟩
  have hlenΔ : (Context.frontier Δ).length = 2 := by rw [← hAΔ.frontier_eq]; rfl
  change [atom p, mul (atom q) (atom r)] = Δ ++ Δ' at hsplit
  cases Δ with
  | nil => simp at hlenΔ
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
      rw [← hsplit.1] at hlenΔ; simp at hlenΔ
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        rw [← hsplit.1, ← hsplit.2.1] at hlenΔ; simp at hlenΔ
      | cons _ _ => have := congrArg List.length hsplit; simp at this

end ExamplesAndErrata

end Papers.arxiv_1803_10080
