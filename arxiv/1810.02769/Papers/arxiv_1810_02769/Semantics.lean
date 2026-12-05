module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustam Galimullin, Natasha Alechina,
   "Coalition and Group Announcement Logic", arXiv:1810.02769, https://arxiv.org/abs/1810.02769.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02769.Syntax
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# Epistemic Models, Updated Models, and Semantics of CoRGAL

This module formalizes epistemic frames, epistemic models, pointed models, model updates `M^φ`,
isomorphisms of epistemic models, satisfaction `(M, w) ⊨ φ`, and validity for Coalition and
Relativised Group Announcement Logic (`CoRGAL`) from Section 2.1 of Rustam Galimullin and
Natasha Alechina, "Coalition and Group Announcement Logic" (`arXiv:1810.02769`).

## Main definitions

- `EpistemicFrame`, `EpistemicModel`, `PointedModel`: epistemic frames `(W, ~)`, epistemic
  models `(W, ~, V)` with non-empty state sets and equivalence relations `~_a`, and pointed models
  `(M, w)` (Definition 2.3, `main.tex:115-125`).
- `EpistemicModel.submodel`, `EpistemicModel.update`: restricted submodels and announcement-updated
  models `M^φ` (`main.tex:123-125`).
- `EpistemicIso`: isomorphisms between epistemic models.
- `ELFormula.Satisfies`, `Formula.Satisfies`, `Formula.Valid`: satisfaction and validity for
  `L_EL` and `L_CoRGAL` (Definition 2.4, `def:corgalsemantics`, `main.tex:131-156`).

## Main results

- `Formula.satisfies_iff_of_iso`: satisfaction in `L_CoRGAL` is invariant under epistemic model
  isomorphisms.
- `Formula.satisfies_groupAnn_iff`, `Formula.satisfies_coalAnn_iff`,
  `Formula.satisfies_groupAnnDual_iff`, `Formula.satisfies_coalAnnDual_iff`,
  `Formula.satisfies_coalAnn_iff_groupAnnDual`, `Formula.satisfies_coalAnnDual_iff_groupAnn`:
  exact semantic characterizations of relativised group and coalition announcements and their duals
  (`main.tex:147-184`).
- `Formula.isPropTautology_valid`: every propositional tautology instance is valid.
- `trainModel_*`: verification of the Train Example (`main.tex:108-111`, Figure 1).
-/

public section

namespace Papers.arxiv_1810_02769

universe u v w w'

/-- An epistemic frame `(W, ~)` over agent type `A` consists of a non-empty state set `W` and an
equivalence relation `rel a` for each agent `a : A` (Definition 2.3, `main.tex:115-122`). -/
structure EpistemicFrame (A : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of the set of states `W`. -/
  nonempty : Nonempty W
  /-- Indistinguishability relation `~_a` for each agent `a : A`. -/
  rel : A → W → W → Prop
  /-- Each indistinguishability relation `~_a` is an equivalence relation. -/
  rel_equiv : ∀ a : A, Equivalence (rel a)

/-- An epistemic model `M = (W, ~, V)` extending an epistemic frame with a valuation `V : P → Set W`
(Definition 2.3, `main.tex:115-122`). -/
structure EpistemicModel (A : Type u) (P : Type v) (W : Type w) : Type (max u v w) extends
    EpistemicFrame A W where
  /-- Valuation assigning to each propositional variable the set of worlds where it holds. -/
  val : P → Set W

/-- A pointed epistemic model `(M, w)` consisting of an epistemic model `M` and an actual state
`w : W` (Definition 2.3, `main.tex:122`). -/
structure PointedModel (A : Type u) (P : Type v) (W : Type w) : Type (max u v w) where
  /-- Underlying epistemic model. -/
  model : EpistemicModel A P W
  /-- Distinguished actual world. -/
  world : W

namespace EpistemicModel

variable {A : Type u} {P : Type v} {W : Type w} {W' : Type w'}

/-- Restriction of an epistemic model `M` to a non-empty subset `{v : W // S v}` of states. -/
def submodel (M : EpistemicModel A P W) (S : W → Prop) (hS : ∃ v, S v) :
    EpistemicModel A P {v : W // S v} where
  nonempty := let ⟨v, hv⟩ := hS; ⟨⟨v, hv⟩⟩
  rel a x y := M.rel a x.1 y.1
  rel_equiv a :=
    { refl := fun x ↦ (M.rel_equiv a).refl x.1
      symm := fun h ↦ (M.rel_equiv a).symm h
      trans := fun h₁ h₂ ↦ (M.rel_equiv a).trans h₁ h₂ }
  val p := {x | x.1 ∈ M.val p}

@[simp]
theorem submodel_rel (M : EpistemicModel A P W) (S : W → Prop) (hS : ∃ v, S v)
    (a : A) (x y : {v : W // S v}) :
    (M.submodel S hS).rel a x y ↔ M.rel a x.1 y.1 := Iff.rfl

@[simp]
theorem mem_submodel_val (M : EpistemicModel A P W) (S : W → Prop) (hS : ∃ v, S v)
    (p : P) (x : {v : W // S v}) :
    x ∈ (M.submodel S hS).val p ↔ x.1 ∈ M.val p := Iff.rfl

end EpistemicModel

/-- An isomorphism between two epistemic models `M₁` and `M₂` over the same agents `A` and
propositional variables `P`. -/
structure EpistemicIso {A : Type u} {P : Type v} {W₁ : Type w} {W₂ : Type w'}
    (M₁ : EpistemicModel A P W₁) (M₂ : EpistemicModel A P W₂) : Type (max u v w w') where
  /-- Bijection between state sets. -/
  toEquiv : W₁ ≃ W₂
  /-- Preservation and reflection of agent indistinguishability relations. -/
  map_rel_iff : ∀ a w v, M₂.rel a (toEquiv w) (toEquiv v) ↔ M₁.rel a w v
  /-- Preservation and reflection of propositional valuations. -/
  map_val_iff : ∀ p w, toEquiv w ∈ M₂.val p ↔ w ∈ M₁.val p

namespace EpistemicIso

variable {A : Type u} {P : Type v} {W₁ : Type w} {W₂ : Type w'}

/-- Restrict an epistemic model isomorphism to corresponding non-empty submodels. -/
def submodel {M₁ : EpistemicModel A P W₁} {M₂ : EpistemicModel A P W₂}
    (e : EpistemicIso M₁ M₂) (S₁ : W₁ → Prop) (S₂ : W₂ → Prop)
    (hS : ∀ w, S₁ w ↔ S₂ (e.toEquiv w))
    (h₁ : ∃ w, S₁ w) (h₂ : ∃ w, S₂ w) :
    EpistemicIso (M₁.submodel S₁ h₁) (M₂.submodel S₂ h₂) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, (hS x.1).mp x.2⟩
      invFun := fun y ↦ ⟨e.toEquiv.symm y.1, (hS _).mpr (by simpa using y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.right_inv y.1) }
  map_rel_iff := fun a x y ↦ e.map_rel_iff a x.1 y.1
  map_val_iff := fun p x ↦ e.map_val_iff p x.1

/-- Submodels determined by equivalent state predicates are isomorphic. -/
def submodelCongr (M : EpistemicModel A P W₁) {S₁ S₂ : W₁ → Prop}
    (hS : ∀ w, S₁ w ↔ S₂ w) (h₁ : ∃ w, S₁ w) (h₂ : ∃ w, S₂ w) :
    EpistemicIso (M.submodel S₁ h₁) (M.submodel S₂ h₂) where
  toEquiv := Equiv.subtypeEquivRight hS
  map_rel_iff := fun _ _ _ ↦ Iff.rfl
  map_val_iff := fun _ _ ↦ Iff.rfl

/-- Iterated submodel restriction `(M.submodel S₁).submodel S₂` is isomorphic to a single
restriction `M.submodel (fun w ↦ ∃ h : S₁ w, S₂ ⟨w, h⟩)`. -/
def submodelSubmodel (M : EpistemicModel A P W₁)
    (S₁ : W₁ → Prop) (h₁ : ∃ w, S₁ w)
    (S₂ : {w : W₁ // S₁ w} → Prop) (h₂ : ∃ x, S₂ x)
    (h₁₂ : ∃ w, ∃ hw : S₁ w, S₂ ⟨w, hw⟩) :
    EpistemicIso ((M.submodel S₁ h₁).submodel S₂ h₂)
      (M.submodel (fun w ↦ ∃ hw : S₁ w, S₂ ⟨w, hw⟩) h₁₂) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff := fun _ _ _ ↦ Iff.rfl
  map_val_iff := fun _ _ ↦ Iff.rfl

@[simp]
theorem submodelSubmodel_apply (M : EpistemicModel A P W₁)
    (S₁ : W₁ → Prop) (h₁ : ∃ w, S₁ w)
    (S₂ : {w : W₁ // S₁ w} → Prop) (h₂ : ∃ x, S₂ x)
    (h₁₂ : ∃ w, ∃ hw : S₁ w, S₂ ⟨w, hw⟩)
    (x : {y : {w : W₁ // S₁ w} // S₂ y}) :
    (submodelSubmodel M S₁ h₁ S₂ h₂ h₁₂).toEquiv x = ⟨x.1.1, ⟨x.1.2, x.2⟩⟩ := by rfl

end EpistemicIso

namespace ELFormula

variable {A : Type u} {P : Type v} {W : Type w} {W' : Type w'}

/-- Satisfaction `(M, w) ⊨ φ` for purely epistemic formulas `φ : ELFormula A P`. -/
def Satisfies (M : EpistemicModel A P W) (w : W) : ELFormula A P → Prop
  | .atom p => w ∈ M.val p
  | .neg φ => ¬ Satisfies M w φ
  | .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .know a φ => ∀ v, M.rel a w v → Satisfies M v φ

@[simp]
theorem satisfies_atom (M : EpistemicModel A P W) (w : W) (p : P) :
    (ELFormula.atom p).Satisfies M w ↔ w ∈ M.val p := Iff.rfl

@[simp]
theorem satisfies_neg (M : EpistemicModel A P W) (w : W) (φ : ELFormula A P) :
    (ELFormula.neg φ).Satisfies M w ↔ ¬ φ.Satisfies M w := Iff.rfl

theorem satisfies_and (M : EpistemicModel A P W) (w : W) (φ ψ : ELFormula A P) :
    (ELFormula.and φ ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl

theorem satisfies_know (M : EpistemicModel A P W) (w : W) (a : A) (φ : ELFormula A P) :
    (ELFormula.know a φ).Satisfies M w ↔ ∀ v, M.rel a w v → φ.Satisfies M v := Iff.rfl

/-- Epistemic falsum `ELFormula.bot` is never satisfied. -/
theorem not_satisfies_bot [Nonempty P] (M : EpistemicModel A P W) (w : W) :
    ¬ (ELFormula.bot (A := A) (P := P)).Satisfies M w := by
  intro h
  exact h.2 h.1

/-- Epistemic verum `ELFormula.top` is always satisfied. -/
theorem satisfies_top [Nonempty P] (M : EpistemicModel A P W) (w : W) :
    (ELFormula.top (A := A) (P := P)).Satisfies M w :=
  not_satisfies_bot M w

/-- Every agent knows `ELFormula.top` at every world. -/
theorem satisfies_know_top [Nonempty P] (M : EpistemicModel A P W) (w : W) (a : A) :
    (ELFormula.know a (ELFormula.top (A := A) (P := P))).Satisfies M w :=
  fun v _ ↦ satisfies_top M v

/-- Satisfaction of purely epistemic formulas is invariant under epistemic model isomorphisms. -/
theorem satisfies_iff_of_iso {M₁ : EpistemicModel A P W} {M₂ : EpistemicModel A P W'}
    (e : EpistemicIso M₁ M₂) (φ : ELFormula A P) :
    ∀ w : W, φ.Satisfies M₁ w ↔ φ.Satisfies M₂ (e.toEquiv w) := by
  induction φ with
  | atom p =>
      intro w
      exact (e.map_val_iff p w).symm
  | neg φ ih =>
      intro w
      exact not_congr (ih w)
  | and φ ψ ih₁ ih₂ =>
      intro w
      exact and_congr (ih₁ w) (ih₂ w)
  | know a φ ih =>
      intro w
      constructor
      · intro h v' hrel
        have hrel' : M₁.rel a w (e.toEquiv.symm v') := by
          rw [← e.map_rel_iff]
          simpa using hrel
        have := (ih (e.toEquiv.symm v')).mp (h _ hrel')
        simpa using this
      · intro h v hrel
        exact (ih v).mpr (h (e.toEquiv v) ((e.map_rel_iff a w v).mpr hrel))

end ELFormula

namespace Formula

variable {A : Type u} {P : Type v} {W : Type w} {W' : Type w'}

/-- Satisfaction `(M, w) ⊨ φ` for `CoRGAL` formulas (Definition 2.4, `def:corgalsemantics`,
`main.tex:131-154`). -/
def Satisfies : Formula A P → ∀ {W : Type w}, EpistemicModel A P W → W → Prop
  | .atom p, _, M, w => w ∈ M.val p
  | .neg φ, _, M, w => ¬ φ.Satisfies M w
  | .and φ ψ, _, M, w => φ.Satisfies M w ∧ ψ.Satisfies M w
  | .know a φ, _, M, w => ∀ v, M.rel a w v → φ.Satisfies M v
  | .pubAnn φ ψ, _, M, w =>
      ∀ hw : φ.Satisfies M w,
        ψ.Satisfies (M.submodel (fun v ↦ φ.Satisfies M v) ⟨w, hw⟩) ⟨w, hw⟩
  | .groupAnn G χ φ, _, M, w =>
      χ.Satisfies M w ∧
        ∀ (α : A → ELFormula A P),
          ∀ hw : (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M w) ∧ χ.Satisfies M w,
            φ.Satisfies
              (M.submodel
                (fun v ↦ (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M v) ∧ χ.Satisfies M v)
                ⟨w, hw⟩)
              ⟨w, hw⟩
  | .coalAnn G φ, _, M, w =>
      ∀ (α : A → ELFormula A P),
        ∃ (β : A → ELFormula A P),
          (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M w) →
            ∃ hw :
                (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M w) ∧
                  (∀ a, a ∉ G → (ELFormula.know a (β a)).Satisfies M w),
              φ.Satisfies
                (M.submodel
                  (fun v ↦
                    (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M v) ∧
                      (∀ a, a ∉ G → (ELFormula.know a (β a)).Satisfies M v))
                  ⟨w, hw⟩)
                ⟨w, hw⟩

/-- Updated epistemic model `M^φ` restricted to states satisfying `φ`
(Definition 2.3, `main.tex:123-125`). -/
@[expose] def update (M : EpistemicModel A P W) (φ : Formula A P) (h : ∃ v, φ.Satisfies M v) :
    EpistemicModel A P {v : W // φ.Satisfies M v} :=
  M.submodel (fun v ↦ φ.Satisfies M v) h

@[simp]
theorem update_rel (M : EpistemicModel A P W) (φ : Formula A P) (h : ∃ v, φ.Satisfies M v)
    (a : A) (x y : {v : W // φ.Satisfies M v}) :
    (update M φ h).rel a x y ↔ M.rel a x.1 y.1 := Iff.rfl

@[simp]
theorem mem_update_val (M : EpistemicModel A P W) (φ : Formula A P) (h : ∃ v, φ.Satisfies M v)
    (p : P) (x : {v : W // φ.Satisfies M v}) :
    x ∈ (update M φ h).val p ↔ x.1 ∈ M.val p := Iff.rfl

/-- Validity of a `CoRGAL` formula across all pointed epistemic models in universe `w`
(`main.tex:156`). -/
@[expose] def Valid (φ : Formula A P) : Prop :=
  ∀ (W : Type w) (M : EpistemicModel A P W) (w : W), φ.Satisfies M w

/-- Coalition announcement necessitation: if `φ` is valid, then `[⟨G⟩] φ` is valid. -/
theorem valid_coalAnn_of_valid [Nonempty P] (G : Finset A) {φ : Formula A P}
    (hφ : Valid.{u, v, w} φ) :
    Valid.{u, v, w} (.coalAnn G φ) := by
  intro W M w α
  refine ⟨fun _ ↦ ELFormula.top (A := A) (P := P), fun hα ↦ ?_⟩
  have hβ : ∀ a, a ∉ G → (ELFormula.know a (ELFormula.top (A := A) (P := P))).Satisfies M w :=
    fun a _ ↦ ELFormula.satisfies_know_top M w a
  exact ⟨⟨hα, hβ⟩, hφ _ _ _⟩

@[simp]
theorem satisfies_atom (M : EpistemicModel A P W) (w : W) (p : P) :
    (Formula.atom p).Satisfies M w ↔ w ∈ M.val p := Iff.rfl

@[simp]
theorem satisfies_neg (M : EpistemicModel A P W) (w : W) (φ : Formula A P) :
    (Formula.neg φ).Satisfies M w ↔ ¬ φ.Satisfies M w := Iff.rfl

theorem satisfies_and (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (Formula.and φ ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl

theorem satisfies_know (M : EpistemicModel A P W) (w : W) (a : A) (φ : Formula A P) :
    (Formula.know a φ).Satisfies M w ↔ ∀ v, M.rel a w v → φ.Satisfies M v := Iff.rfl

theorem satisfies_pubAnn (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (Formula.pubAnn φ ψ).Satisfies M w ↔
      ∀ hw : φ.Satisfies M w, ψ.Satisfies (update M φ ⟨w, hw⟩) ⟨w, hw⟩ := Iff.rfl

/-- Satisfaction of an embedded `ELFormula` agrees with `ELFormula.Satisfies`. -/
theorem satisfies_elToFormula (M : EpistemicModel A P W) (α : ELFormula A P) :
    ∀ w : W, α.toFormula.Satisfies M w ↔ α.Satisfies M w := by
  induction α with
  | atom p =>
      intro w
      simp only [ELFormula.toFormula_atom, satisfies_atom, ELFormula.satisfies_atom]
  | neg φ ih =>
      intro w
      simp only [ELFormula.toFormula_neg, satisfies_neg, ELFormula.satisfies_neg]
      exact not_congr (ih w)
  | and φ ψ ih₁ ih₂ =>
      intro w
      simp only [ELFormula.toFormula_and, satisfies_and, ELFormula.satisfies_and]
      exact and_congr (ih₁ w) (ih₂ w)
  | know a φ ih =>
      intro w
      simp only [ELFormula.toFormula_know, satisfies_know, ELFormula.satisfies_know]
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v

/-- Satisfaction of falsum `⊥` is always false. -/
theorem not_satisfies_bot [Nonempty P] (M : EpistemicModel A P W) (w : W) :
    ¬ (bot (A := A) (P := P)).Satisfies M w := by
  intro h
  exact h.2 h.1

/-- Satisfaction of verum `⊤` is always true. -/
theorem satisfies_top [Nonempty P] (M : EpistemicModel A P W) (w : W) :
    (top (A := A) (P := P)).Satisfies M w :=
  not_satisfies_bot M w

/-- Semantic characterization of disjunction `φ ∨ ψ`. -/
theorem satisfies_or (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (or φ ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := by
  classical
  simp only [or_eq, satisfies_neg, satisfies_and]
  tauto

/-- Semantic characterization of material implication `φ → ψ`. -/
theorem satisfies_imp (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (imp φ ψ).Satisfies M w ↔ (φ.Satisfies M w → ψ.Satisfies M w) := by
  classical
  simp only [imp_eq, satisfies_neg, satisfies_and]
  tauto

/-- Semantic characterization of biconditional `φ ↔ ψ`. -/
theorem satisfies_iff (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (iff φ ψ).Satisfies M w ↔ (φ.Satisfies M w ↔ ψ.Satisfies M w) := by
  simp only [iff_eq, satisfies_and, satisfies_imp]
  exact iff_def.symm

/-- Semantic characterization of dual knowledge `K̂_a φ` (`main.tex:158`). -/
theorem satisfies_knowDual (M : EpistemicModel A P W) (w : W) (a : A) (φ : Formula A P) :
    (knowDual a φ).Satisfies M w ↔ ∃ v, M.rel a w v ∧ φ.Satisfies M v := by
  classical
  simp only [knowDual_eq, satisfies_neg, satisfies_know]
  push Not
  rfl

/-- Semantic characterization of dual public announcement `⟨φ⟩ ψ` (`main.tex:158`). -/
theorem satisfies_pubAnnDual (M : EpistemicModel A P W) (w : W) (φ ψ : Formula A P) :
    (pubAnnDual φ ψ).Satisfies M w ↔
      ∃ hw : φ.Satisfies M w, ψ.Satisfies (update M φ ⟨w, hw⟩) ⟨w, hw⟩ := by
  classical
  simp only [pubAnnDual_eq, satisfies_neg, satisfies_pubAnn]
  push Not
  rfl

/-- Satisfaction of a finite conjunction `conjList l` holds iff every formula in `l` holds. -/
theorem satisfies_conjList [Nonempty P] (M : EpistemicModel A P W) (w : W)
    (l : List (Formula A P)) :
    (conjList l).Satisfies M w ↔ ∀ φ ∈ l, φ.Satisfies M w := by
  match l with
  | [] =>
      simp only [conjList_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
      exact satisfies_top M w
  | [φ] =>
      simp only [conjList_singleton, List.mem_singleton, forall_eq]
  | φ :: ψ :: rest =>
      simp only [conjList_cons_cons, satisfies_and, satisfies_conjList M w (ψ :: rest),
        List.mem_cons, forall_eq_or_imp]

/-- Satisfaction in `L_CoRGAL` is invariant under epistemic model isomorphisms. -/
theorem satisfies_iff_of_iso (φ : Formula A P) :
    ∀ {W₁ : Type w} {W₂ : Type w'} {M₁ : EpistemicModel A P W₁} {M₂ : EpistemicModel A P W₂}
      (e : EpistemicIso M₁ M₂) (w : W₁),
      φ.Satisfies M₁ w ↔ φ.Satisfies M₂ (e.toEquiv w) := by
  induction φ with
  | atom p =>
      intro _ _ _ _ e w
      exact (e.map_val_iff p w).symm
  | neg φ ih =>
      intro _ _ _ _ e w
      exact not_congr (ih e w)
  | and φ ψ ih₁ ih₂ =>
      intro _ _ _ _ e w
      exact and_congr (ih₁ e w) (ih₂ e w)
  | know a φ ih =>
      intro _ _ M₁ _ e w
      constructor
      · intro h v' hrel
        have hrel' : M₁.rel a w (e.toEquiv.symm v') := by
          rw [← e.map_rel_iff]
          simpa using hrel
        have := (ih e (e.toEquiv.symm v')).mp (h _ hrel')
        simpa using this
      · intro h v hrel
        exact (ih e v).mpr (h (e.toEquiv v) ((e.map_rel_iff a w v).mpr hrel))
  | pubAnn φ ψ ih₁ ih₂ =>
      intro _ _ M₁ M₂ e w
      let S₁ : _ → Prop := fun v ↦ φ.Satisfies M₁ v
      let S₂ : _ → Prop := fun v ↦ φ.Satisfies M₂ v
      have hS : ∀ v, S₁ v ↔ S₂ (e.toEquiv v) := fun v ↦ ih₁ e v
      constructor
      · intro h hw₂
        have hw₁ : S₁ w := (hS w).mpr hw₂
        exact (ih₂ (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mp (h hw₁)
      · intro h hw₁
        have hw₂ : S₂ (e.toEquiv w) := (hS w).mp hw₁
        exact (ih₂ (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mpr (h hw₂)
  | groupAnn G χ φ ih₁ ih₂ =>
      intro _ _ M₁ M₂ e w
      refine and_congr (ih₁ e w) ?_
      refine forall_congr' fun α ↦ ?_
      let S₁ : _ → Prop := fun v ↦
        (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₁ v) ∧ χ.Satisfies M₁ v
      let S₂ : _ → Prop := fun v ↦
        (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₂ v) ∧ χ.Satisfies M₂ v
      have hS : ∀ v, S₁ v ↔ S₂ (e.toEquiv v) := fun v ↦
        and_congr
          (forall_congr' fun a ↦ imp_congr_right fun _ ↦
            ELFormula.satisfies_iff_of_iso e (.know a (α a)) v)
          (ih₁ e v)
      constructor
      · intro h hw₂
        have hw₁ : S₁ w := (hS w).mpr hw₂
        exact (ih₂ (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mp (h hw₁)
      · intro h hw₁
        have hw₂ : S₂ (e.toEquiv w) := (hS w).mp hw₁
        exact (ih₂ (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mpr (h hw₂)
  | coalAnn G φ ih =>
      intro _ _ M₁ M₂ e w
      refine forall_congr' fun α ↦ exists_congr fun β ↦ ?_
      have hG :
          (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₁ w) ↔
          (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₂ (e.toEquiv w)) :=
        forall_congr' fun a ↦ imp_congr_right fun _ ↦
          ELFormula.satisfies_iff_of_iso e (.know a (α a)) w
      let S₁ : _ → Prop := fun v ↦
        (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₁ v) ∧
          (∀ a, a ∉ G → (ELFormula.know a (β a)).Satisfies M₁ v)
      let S₂ : _ → Prop := fun v ↦
        (∀ a ∈ G, (ELFormula.know a (α a)).Satisfies M₂ v) ∧
          (∀ a, a ∉ G → (ELFormula.know a (β a)).Satisfies M₂ v)
      have hS : ∀ v, S₁ v ↔ S₂ (e.toEquiv v) := fun v ↦
        and_congr
          (forall_congr' fun a ↦ imp_congr_right fun _ ↦
            ELFormula.satisfies_iff_of_iso e (.know a (α a)) v)
          (forall_congr' fun a ↦ imp_congr_right fun _ ↦
            ELFormula.satisfies_iff_of_iso e (.know a (β a)) v)
      refine imp_congr hG ?_
      constructor
      · rintro ⟨hw₁, hφ⟩
        have hw₂ : S₂ (e.toEquiv w) := (hS w).mp hw₁
        exact ⟨hw₂, (ih (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mp hφ⟩
      · rintro ⟨hw₂, hφ⟩
        have hw₁ : S₁ w := (hS w).mpr hw₂
        exact ⟨hw₁, (ih (e.submodel S₁ S₂ hS ⟨w, hw₁⟩ ⟨e.toEquiv w, hw₂⟩) ⟨w, hw₁⟩).mpr hφ⟩

/-- Satisfaction in a submodel depends only on the extensional subset of worlds. -/
theorem satisfies_submodel_congr (M : EpistemicModel A P W) {S₁ S₂ : W → Prop}
    (hS : ∀ v, S₁ v ↔ S₂ v) (w : W) (hw₁ : S₁ w) (hw₂ : S₂ w) (φ : Formula A P) :
    φ.Satisfies (M.submodel S₁ ⟨w, hw₁⟩) ⟨w, hw₁⟩ ↔
      φ.Satisfies (M.submodel S₂ ⟨w, hw₂⟩) ⟨w, hw₂⟩ := by
  exact satisfies_iff_of_iso φ (EpistemicIso.submodelCongr M hS ⟨w, hw₁⟩ ⟨w, hw₂⟩) ⟨w, hw₁⟩

/-- Sequential model update `(M^φ)^ψ` agrees with the single update `M^{φ ∧ [φ]ψ}`. -/
theorem satisfies_update_update_iff (M : EpistemicModel A P W) (w : W) (φ ψ χ : Formula A P)
    (hwφ : φ.Satisfies M w) (hwψ : ψ.Satisfies (update M φ ⟨w, hwφ⟩) ⟨w, hwφ⟩)
    (hwφψ : (Formula.and φ (.pubAnn φ ψ)).Satisfies M w) :
    χ.Satisfies (update (update M φ ⟨w, hwφ⟩) ψ ⟨⟨w, hwφ⟩, hwψ⟩) ⟨⟨w, hwφ⟩, hwψ⟩ ↔
      χ.Satisfies (update M (.and φ (.pubAnn φ ψ)) ⟨w, hwφψ⟩) ⟨w, hwφψ⟩ := by
  have h1 :=
    satisfies_iff_of_iso χ
      (EpistemicIso.submodelSubmodel M
        (fun v ↦ φ.Satisfies M v) ⟨w, hwφ⟩
        (fun x ↦ ψ.Satisfies (update M φ ⟨w, hwφ⟩) x) ⟨⟨w, hwφ⟩, hwψ⟩
        ⟨w, hwφ, hwψ⟩)
      ⟨⟨w, hwφ⟩, hwψ⟩
  have hS : ∀ v, (∃ hv : φ.Satisfies M v, ψ.Satisfies (update M φ ⟨w, hwφ⟩) ⟨v, hv⟩) ↔
      (Formula.and φ (.pubAnn φ ψ)).Satisfies M v := by
    intro v
    constructor
    · rintro ⟨hv, hψv⟩
      exact ⟨hv, fun _ ↦ hψv⟩
    · rintro ⟨hv, hψv⟩
      exact ⟨hv, hψv hv⟩
  have h2 :=
    satisfies_submodel_congr M hS w ⟨hwφ, hwψ⟩ hwφψ χ
  exact h1.trans h2

/-- Semantic characterization of group announcement formulas `ψ_G ∈ L_EL^G`. -/
theorem satisfies_of_isGroupAnnouncement [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : IsGroupAnnouncement G ψ) :
    ∃ f : A → ELFormula A P,
      ∀ {W : Type w} (M : EpistemicModel A P W) (w : W),
        ψ.Satisfies M w ↔ ∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M w := by
  rcases hψ with ⟨l, f, _, hmem, rfl⟩
  refine ⟨f, fun M w ↦ ?_⟩
  rw [satisfies_conjList]
  constructor
  · intro h a ha
    have hal : a ∈ l := (hmem a).mpr ha
    have hfa := h (.know a (f a).toFormula) (List.mem_map.mpr ⟨a, hal, rfl⟩)
    rw [← ELFormula.toFormula_know] at hfa
    exact (satisfies_elToFormula M (.know a (f a)) w).mp hfa
  · intro h θ hθ
    rcases List.mem_map.mp hθ with ⟨a, hal, rfl⟩
    rw [← ELFormula.toFormula_know]
    exact (satisfies_elToFormula M (.know a (f a)) w).mpr (h a ((hmem a).mp hal))

/-- For every epistemic assignment `f : A → ELFormula A P` and coalition `G`, there exists a
group announcement formula `ψ ∈ L_EL^G` whose satisfaction matches `∀ a ∈ G, K_a (f a)`. -/
theorem exists_isGroupAnnouncement_satisfies_iff [Nonempty P]
    (G : Finset A) (f : A → ELFormula A P) :
    ∃ ψ : Formula A P,
      IsGroupAnnouncement G ψ ∧
        ∀ {W : Type w} (M : EpistemicModel A P W) (w : W),
          ψ.Satisfies M w ↔ ∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M w := by
  obtain ⟨l, _, hmem, hψ⟩ := exists_groupAnnouncement_of_fun G f
  refine ⟨_, hψ, fun M w ↦ ?_⟩
  rw [satisfies_conjList]
  constructor
  · intro h a ha
    have hfa := h (.know a (f a).toFormula) (List.mem_map.mpr ⟨a, (hmem a).mpr ha, rfl⟩)
    rw [← ELFormula.toFormula_know] at hfa
    exact (satisfies_elToFormula M (.know a (f a)) w).mp hfa
  · intro h θ hθ
    rcases List.mem_map.mp hθ with ⟨a, hal, rfl⟩
    rw [← ELFormula.toFormula_know]
    exact (satisfies_elToFormula M (.know a (f a)) w).mpr (h a ((hmem a).mp hal))

/-- Exact semantic clause for relativised group announcements `[G, χ] φ`
(Definition 2.4, `main.tex:147`). -/
theorem satisfies_groupAnn_iff [Nonempty P] (M : EpistemicModel A P W) (w : W)
    (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnn G χ φ).Satisfies M w ↔
      χ.Satisfies M w ∧
        ∀ ψ, IsGroupAnnouncement G ψ → (Formula.pubAnn (.and ψ χ) φ).Satisfies M w := by
  constructor
  · rintro ⟨hχ, h⟩
    refine ⟨hχ, fun ψ hψ hw ↦ ?_⟩
    obtain ⟨f, hf⟩ := satisfies_of_isGroupAnnouncement.{u, v, w} hψ
    have hS : ∀ v, (Formula.and ψ χ).Satisfies M v ↔
        ((∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M v) ∧ χ.Satisfies M v) :=
      fun v ↦ and_congr (hf M v) Iff.rfl
    have hw' := (hS w).mp hw
    exact (satisfies_submodel_congr M hS w hw hw' φ).mpr (h f hw')
  · rintro ⟨hχ, h⟩
    refine ⟨hχ, fun f hw ↦ ?_⟩
    obtain ⟨ψ, hψ, hf⟩ := exists_isGroupAnnouncement_satisfies_iff.{u, v, w} G f
    have hS : ∀ v, ((∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M v) ∧ χ.Satisfies M v) ↔
        (Formula.and ψ χ).Satisfies M v :=
      fun v ↦ and_congr (hf M v).symm Iff.rfl
    have hw' := (hS w).mp hw
    exact (satisfies_submodel_congr M hS w hw hw' φ).mpr (h ψ hψ hw')

/-- Exact semantic clause for coalition announcements `[⟨G⟩] φ`
(Definition 2.4, `main.tex:149`). -/
theorem satisfies_coalAnn_iff [Fintype A] [DecidableEq A] [Nonempty P]
    (M : EpistemicModel A P W) (w : W) (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).Satisfies M w ↔
      ∀ ψ, IsGroupAnnouncement G ψ →
        ∃ χ, IsGroupAnnouncement (Finset.univ \ G) χ ∧
          (imp ψ (pubAnnDual (.and ψ χ) φ)).Satisfies M w := by
  constructor
  · intro h ψ hψ
    obtain ⟨f, hf⟩ := satisfies_of_isGroupAnnouncement.{u, v, w} hψ
    obtain ⟨g, hg⟩ := h f
    obtain ⟨χ, hχ, hgf⟩ :=
      exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ G) g
    refine ⟨χ, hχ, ?_⟩
    rw [satisfies_imp, satisfies_pubAnnDual]
    intro hwψ
    obtain ⟨hw, hφ⟩ := hg ((hf M w).mp hwψ)
    have hS : ∀ v,
        ((∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M v) ∧
          (∀ a, a ∉ G → (ELFormula.know a (g a)).Satisfies M v)) ↔
        (Formula.and ψ χ).Satisfies M v := by
      intro v
      refine and_congr (hf M v).symm ?_
      rw [hgf M v]
      constructor
      · intro hv a ha
        exact hv a (Finset.mem_sdiff.mp ha).2
      · intro hv a ha
        exact hv a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
    have hw' := (hS w).mp hw
    exact ⟨hw', (satisfies_submodel_congr M hS w hw hw' φ).mp hφ⟩
  · intro h f
    obtain ⟨ψ, hψ, hf⟩ := exists_isGroupAnnouncement_satisfies_iff.{u, v, w} G f
    obtain ⟨χ, hχ, hφ⟩ := h ψ hψ
    obtain ⟨g, hgf⟩ := satisfies_of_isGroupAnnouncement.{u, v, w} hχ
    refine ⟨g, fun hwf ↦ ?_⟩
    rw [satisfies_imp, satisfies_pubAnnDual] at hφ
    obtain ⟨hw, hφ'⟩ := hφ ((hf M w).mpr hwf)
    have hS : ∀ v,
        (Formula.and ψ χ).Satisfies M v ↔
        ((∀ a ∈ G, (ELFormula.know a (f a)).Satisfies M v) ∧
          (∀ a, a ∉ G → (ELFormula.know a (g a)).Satisfies M v)) := by
      intro v
      refine and_congr (hf M v) ?_
      rw [hgf M v]
      constructor
      · intro hv a ha
        exact hv a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
      · intro hv a ha
        exact hv a (Finset.mem_sdiff.mp ha).2
    have hw' := (hS w).mp hw
    exact ⟨hw', (satisfies_submodel_congr M hS w hw hw' φ).mp hφ'⟩

/-- Semantic characterization of dual relativised group announcements `⟨G, χ⟩ φ`
(`main.tex:163`). -/
theorem satisfies_groupAnnDual_iff [Nonempty P] (M : EpistemicModel A P W) (w : W)
    (G : Finset A) (χ φ : Formula A P) :
    (groupAnnDual G χ φ).Satisfies M w ↔
      (χ.Satisfies M w →
        ∃ ψ, IsGroupAnnouncement G ψ ∧ (pubAnnDual (.and ψ χ) φ).Satisfies M w) := by
  classical
  simp only [groupAnnDual_eq, satisfies_neg, satisfies_groupAnn_iff, satisfies_pubAnnDual]
  push Not
  constructor
  · intro h hχ
    obtain ⟨ψ, hψ, hne⟩ := h hχ
    simp only [satisfies_pubAnn, satisfies_neg] at hne
    push Not at hne
    exact ⟨ψ, hψ, hne⟩
  · intro h hχ
    obtain ⟨ψ, hψ, hw, hφ⟩ := h hχ
    refine ⟨ψ, hψ, ?_⟩
    simp only [satisfies_pubAnn, satisfies_neg]
    push Not
    exact ⟨hw, hφ⟩

/-- Semantic characterization of dual coalition announcements `⟨[G]⟩ φ` (`main.tex:165`). -/
theorem satisfies_coalAnnDual_iff [Fintype A] [DecidableEq A] [Nonempty P]
    (M : EpistemicModel A P W) (w : W) (G : Finset A) (φ : Formula A P) :
    (coalAnnDual G φ).Satisfies M w ↔
      ∃ ψ, IsGroupAnnouncement G ψ ∧
        ∀ χ, IsGroupAnnouncement (Finset.univ \ G) χ →
          (Formula.and ψ (.pubAnn (.and ψ χ) φ)).Satisfies M w := by
  classical
  simp only [coalAnnDual_eq, satisfies_neg, satisfies_coalAnn_iff]
  push Not
  constructor
  · rintro ⟨ψ, hψ, h⟩
    refine ⟨ψ, hψ, fun χ hχ ↦ ?_⟩
    have h1 := h χ hχ
    rw [satisfies_imp, satisfies_pubAnnDual] at h1
    push Not at h1
    refine ⟨h1.1, fun hw ↦ ?_⟩
    have := h1.2 hw
    simp only [satisfies_neg, not_not] at this
    exact this
  · rintro ⟨ψ, hψ, h⟩
    refine ⟨ψ, hψ, fun χ hχ ↦ ?_⟩
    have h1 := h χ hχ
    rw [satisfies_imp, satisfies_pubAnnDual]
    push Not
    refine ⟨h1.1, fun hw ↦ ?_⟩
    simp only [satisfies_neg, not_not]
    exact h1.2 hw

/-- Alternative semantics of `[⟨G⟩] φ` via relativised group announcements (`main.tex:177`). -/
theorem satisfies_coalAnn_iff_groupAnnDual [Fintype A] [DecidableEq A] [Nonempty P]
    (M : EpistemicModel A P W) (w : W) (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).Satisfies M w ↔
      ∀ ψ, IsGroupAnnouncement G ψ →
        (groupAnnDual (Finset.univ \ G) ψ φ).Satisfies M w := by
  classical
  rw [satisfies_coalAnn_iff]
  refine forall_congr' fun ψ ↦ imp_congr_right fun _ ↦ ?_
  rw [satisfies_groupAnnDual_iff]
  constructor
  · rintro ⟨χ, hχ, h⟩ hwψ
    rw [satisfies_imp, satisfies_pubAnnDual] at h
    obtain ⟨hw, hφ⟩ := h hwψ
    refine ⟨χ, hχ, ?_⟩
    rw [satisfies_pubAnnDual]
    have hS : ∀ v, (Formula.and ψ χ).Satisfies M v ↔ (Formula.and χ ψ).Satisfies M v :=
      fun v ↦ and_comm
    have hw' := (hS w).mp hw
    exact ⟨hw', (satisfies_submodel_congr M hS w hw hw' φ).mp hφ⟩
  · intro h
    by_cases hwψ : ψ.Satisfies M w
    · obtain ⟨χ, hχ, hφ⟩ := h hwψ
      rw [satisfies_pubAnnDual] at hφ
      obtain ⟨hw, hφ'⟩ := hφ
      refine ⟨χ, hχ, ?_⟩
      rw [satisfies_imp, satisfies_pubAnnDual]
      intro _
      have hS : ∀ v, (Formula.and χ ψ).Satisfies M v ↔ (Formula.and ψ χ).Satisfies M v :=
        fun v ↦ and_comm
      have hw' := (hS w).mp hw
      exact ⟨hw', (satisfies_submodel_congr M hS w hw hw' φ).mp hφ'⟩
    · obtain ⟨χ, hχ⟩ := exists_groupAnnouncement (A := A) (P := P) (Finset.univ \ G)
      refine ⟨χ, hχ, ?_⟩
      rw [satisfies_imp]
      intro hcontra
      exact False.elim (hwψ hcontra)

/-- Alternative semantics of `⟨[G]⟩ φ` via relativised group announcements (`main.tex:179`). -/
theorem satisfies_coalAnnDual_iff_groupAnn [Fintype A] [DecidableEq A] [Nonempty P]
    (M : EpistemicModel A P W) (w : W) (G : Finset A) (φ : Formula A P) :
    (coalAnnDual G φ).Satisfies M w ↔
      ∃ ψ, IsGroupAnnouncement G ψ ∧
        (Formula.groupAnn (Finset.univ \ G) ψ φ).Satisfies M w := by
  classical
  simp only [coalAnnDual_eq, satisfies_neg, satisfies_coalAnn_iff_groupAnnDual]
  push Not
  refine exists_congr fun ψ ↦ and_congr_right fun _ ↦ ?_
  simp only [groupAnnDual_eq, satisfies_neg, not_not]
  constructor
  · intro h
    rw [satisfies_groupAnn_iff] at h ⊢
    refine ⟨h.1, fun χ hχ hw ↦ ?_⟩
    have := h.2 χ hχ hw
    simp only [satisfies_neg, not_not] at this
    exact this
  · intro h
    rw [satisfies_groupAnn_iff] at h ⊢
    refine ⟨h.1, fun χ hχ hw ↦ ?_⟩
    simp only [satisfies_neg, not_not]
    exact h.2 χ hχ hw

/-- Semantic characterization of classic group announcements `[G] φ := [G, ⊤] φ`
(`main.tex:184`). -/
theorem satisfies_classicGroupAnn_iff [Nonempty P] (M : EpistemicModel A P W) (w : W)
    (G : Finset A) (φ : Formula A P) :
    (classicGroupAnn G φ).Satisfies M w ↔
      ∀ ψ, IsGroupAnnouncement G ψ → (Formula.pubAnn ψ φ).Satisfies M w := by
  rw [classicGroupAnn_eq, satisfies_groupAnn_iff]
  refine ⟨fun h ψ hψ hw ↦ ?_, fun h ↦ ⟨satisfies_top M w, fun ψ hψ hw ↦ ?_⟩⟩
  · have hS : ∀ v, (Formula.and ψ top).Satisfies M v ↔ ψ.Satisfies M v := fun v ↦
      ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, satisfies_top M v⟩⟩
    exact (satisfies_submodel_congr M hS w ⟨hw, satisfies_top M w⟩ hw φ).mp
      (h.2 ψ hψ ⟨hw, satisfies_top M w⟩)
  · have hS : ∀ v, ψ.Satisfies M v ↔ (Formula.and ψ top).Satisfies M v := fun v ↦
      ⟨fun hv ↦ ⟨hv, satisfies_top M v⟩, fun hv ↦ hv.1⟩
    exact (satisfies_submodel_congr M hS w hw.1 hw φ).mp (h ψ hψ hw.1)

/-- Semantic characterization of dual classic group announcements `⟨G⟩ φ := ⟨G, ⊤⟩ φ`
(`main.tex:184`). -/
theorem satisfies_classicGroupAnnDual_iff [Nonempty P] (M : EpistemicModel A P W) (w : W)
    (G : Finset A) (φ : Formula A P) :
    (classicGroupAnnDual G φ).Satisfies M w ↔
      ∃ ψ, IsGroupAnnouncement G ψ ∧ (pubAnnDual ψ φ).Satisfies M w := by
  rw [classicGroupAnnDual_eq, satisfies_groupAnnDual_iff]
  constructor
  · intro h
    obtain ⟨ψ, hψ, hφ⟩ := h (satisfies_top M w)
    rw [satisfies_pubAnnDual] at hφ
    obtain ⟨hw, hφ'⟩ := hφ
    refine ⟨ψ, hψ, ?_⟩
    rw [satisfies_pubAnnDual]
    have hS : ∀ v, (Formula.and ψ top).Satisfies M v ↔ ψ.Satisfies M v := fun v ↦
      ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, satisfies_top M v⟩⟩
    exact ⟨hw.1, (satisfies_submodel_congr M hS w hw hw.1 φ).mp hφ'⟩
  · rintro ⟨ψ, hψ, hφ⟩ _
    rw [satisfies_pubAnnDual] at hφ
    obtain ⟨hw, hφ'⟩ := hφ
    refine ⟨ψ, hψ, ?_⟩
    rw [satisfies_pubAnnDual]
    have hS : ∀ v, ψ.Satisfies M v ↔ (Formula.and ψ top).Satisfies M v := fun v ↦
      ⟨fun hv ↦ ⟨hv, satisfies_top M v⟩, fun hv ↦ hv.1⟩
    exact ⟨⟨hw, satisfies_top M w⟩,
      (satisfies_submodel_congr M hS w hw ⟨hw, satisfies_top M w⟩ φ).mp hφ'⟩

/-- Pointwise soundness of `propEval`: evaluating the propositional skeleton under any Boolean
assignment agreeing with satisfaction at `(M, w)` matches satisfaction. -/
theorem propEval_eq_true_iff (M : EpistemicModel A P W) (w : W)
    (v : Formula A P → Bool) (hv : ∀ ψ, v ψ = true ↔ ψ.Satisfies M w) (φ : Formula A P) :
    propEval v φ = true ↔ φ.Satisfies M w := by
  induction φ with
  | atom p => simpa only [propEval_atom] using hv (.atom p)
  | neg φ ih =>
      rw [propEval_neg, Bool.not_eq_true', satisfies_neg, ← ih]
      cases propEval v φ <;> simp
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂, satisfies_and]
  | know a φ => simpa only [propEval_know] using hv (.know a φ)
  | pubAnn φ ψ => simpa only [propEval_pubAnn] using hv (.pubAnn φ ψ)
  | groupAnn G χ φ => simpa only [propEval_groupAnn] using hv (.groupAnn G χ φ)
  | coalAnn G φ => simpa only [propEval_coalAnn] using hv (.coalAnn G φ)

/-- Every propositional tautology instance (`A0`, `C0`) is valid in every universe `w`. -/
theorem isPropTautology_valid {φ : Formula A P} (h : IsPropTautology φ) : Valid.{u, v, w} φ := by
  classical
  intro W M w
  exact (propEval_eq_true_iff M w (fun ψ ↦ decide (ψ.Satisfies M w))
    (fun _ ↦ decide_eq_true_iff) φ).mp (h _)

/-- Universe-lifted copy of an epistemic model on `ULift.{w'} W`. -/
def uliftModel (M : EpistemicModel A P W) : EpistemicModel A P (ULift.{w'} W) where
  nonempty := let ⟨w⟩ := M.nonempty; ⟨ULift.up w⟩
  rel a x y := M.rel a x.down y.down
  rel_equiv a :=
    { refl := fun x ↦ (M.rel_equiv a).refl x.down
      symm := fun h ↦ (M.rel_equiv a).symm h
      trans := fun h₁ h₂ ↦ (M.rel_equiv a).trans h₁ h₂ }
  val p := {x | x.down ∈ M.val p}

/-- Satisfaction of a formula in an epistemic model is invariant under changing the world
universe via `ULift`. -/
def uliftIso (M : EpistemicModel A P W) : EpistemicIso M (uliftModel.{u, v, w, w'} M) where
  toEquiv := Equiv.ulift.symm
  map_rel_iff := fun _ _ _ ↦ Iff.rfl
  map_val_iff := fun _ _ ↦ Iff.rfl

/-- Validity at a higher universe implies validity at a lower universe. -/
theorem Valid.down {φ : Formula A P} (h : Valid.{u, v, max w w'} φ) : Valid.{u, v, w} φ := by
  intro W M w
  have he := uliftIso.{u, v, w, w'} M
  have hup := h (ULift.{w'} W) (uliftModel.{u, v, w, w'} M) (he.toEquiv w)
  exact (satisfies_iff_of_iso φ he w).mpr hup

end Formula

section TrainExample

/-- The three agents Ann (`0`), Bob (`1`), Cath (`2`) in the Train Example (`main.tex:108-111`,
Figure 1). -/
def trainModel : EpistemicModel (Fin 3) Unit Bool where
  nonempty := ⟨false⟩
  rel a x y := if a = 2 then True else x = y
  rel_equiv a := by
    by_cases h : a = 2
    · subst h
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
    · refine ⟨fun _ ↦ by simp [h], fun hxy ↦ ?_, fun hxy hyz ↦ ?_⟩
      · simp only [h, ↓reduceIte] at hxy ⊢; exact hxy.symm
      · simp only [h, ↓reduceIte] at hxy hyz ⊢; exact hxy.trans hyz
  val _ := {x | x = true}

/-- In the Train Example (`main.tex:110`), after public announcement `¬p`, Cath knows `¬p`:
`(M, w) ⊨ [¬p] K_c ¬p`. -/
theorem train_example_pubAnn :
    (Formula.pubAnn (.neg (.atom ())) (.know (2 : Fin 3) (.neg (.atom ())))).Satisfies
      trainModel false := by
  rw [Formula.satisfies_pubAnn]
  intro hw
  rw [Formula.satisfies_know]
  intro v _
  exact v.2

/-- In the Train Example (`main.tex:110`), coalition `{a, b}` can ensure Cath remains ignorant of
`p` regardless of what Cath announces: `(M, w) ⊨ ⟨[{a, b}]⟩ (¬K_c ¬p ∧ ¬K_c p)`. -/
theorem train_example_coalAnn_ab :
    (Formula.coalAnnDual ({(0 : Fin 3), 1} : Finset (Fin 3))
      (.and (.neg (.know (2 : Fin 3) (.neg (.atom ()))))
            (.neg (.know (2 : Fin 3) (.atom ()))))).Satisfies trainModel false := by
  rw [Formula.satisfies_coalAnnDual_iff]
  obtain ⟨ψ, hψ, hψ_iff⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{0, 0, 0}
      ({(0 : Fin 3), 1} : Finset (Fin 3)) (fun _ ↦ ELFormula.top (A := Fin 3) (P := Unit))
  refine ⟨ψ, hψ, fun χ hχ ↦ ?_⟩
  obtain ⟨g, hgf⟩ := Formula.satisfies_of_isGroupAnnouncement.{0, 0, 0} hχ
  have hψ_true : ∀ v : Bool, ψ.Satisfies trainModel v := fun v ↦
    (hψ_iff trainModel v).mpr fun _ _ _ _ ↦ ELFormula.satisfies_top trainModel _
  refine ⟨hψ_true false, fun hw ↦ ?_⟩
  have hχ_true : χ.Satisfies trainModel true := by
    rw [hgf trainModel true]
    have hχ_false : ∀ a ∈ Finset.univ \ ({(0 : Fin 3), 1} : Finset (Fin 3)),
        (ELFormula.know a (g a)).Satisfies trainModel false := (hgf trainModel false).mp hw.2
    intro a ha v _
    have h2 : a = 2 := by
      have ha' := (Finset.mem_sdiff.mp ha).2
      fin_cases a <;> simp at ha' ⊢
    subst h2
    exact hχ_false 2 ha v trivial
  have htrue_in : (Formula.and ψ χ).Satisfies trainModel true := ⟨hψ_true true, hχ_true⟩
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · exact hk ⟨true, htrue_in⟩ (by simp [EpistemicModel.submodel, trainModel]) rfl
  · exact Bool.noConfusion (hk ⟨false, hw⟩ (by simp [EpistemicModel.submodel, trainModel]))

end TrainExample

end Papers.arxiv_1810_02769
