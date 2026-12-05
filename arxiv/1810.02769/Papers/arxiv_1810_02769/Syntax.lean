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

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn

/-!
# Syntax, Sublanguages, Necessity Forms, and Complexity Measures for CoRGAL

This module formalizes the syntax of Coalition and Relativised Group Announcement Logic
(`CoRGAL`), its sublanguages (`EL`, `PAL`, `RGAL`), Goldblatt necessity forms, group announcement
formulas `L_EL^G`, propositional tautologies, and the complexity measures (`size`, `groupDepth`,
`coalDepth`, and `<^{Size}_{[,], [⟨⟩]}`) from Section 2 of Rustam Galimullin and Natasha Alechina,
"Coalition and Group Announcement Logic" (`arXiv:1810.02769`).

## Main definitions

- `ELFormula`, `PALFormula`, `Formula`: the languages `L_EL`, `L_PAL`, and `L_CoRGAL`
  (Definition 2.1, `main.tex:74-89`).
- `NecessityForm`, `NecessityForm.subst`: Goldblatt necessity forms and hole substitution
  (Definition 2.2, `main.tex:93-99`).
- `IsGroupAnnouncement`: the set `L_EL^G` of joint epistemic announcements `⋀_{i ∈ G} K_i φ_i`
  (`main.tex:127-128`).
- `propEval`, `IsPropTautology`: propositional tautology instances (`A0`, `C0`).
- `Formula.size`, `Formula.groupDepth`, `Formula.coalDepth`, `Formula.LT`: the paper's exact
  complexity measures and strict partial order (Definitions at `main.tex:500-527`).
- `Formula.altSize`: `max`-based auxiliary size measure used in well-founded induction for the
  Truth Lemma.
- `PALFormula.complexity`: multiplicative PAL translation complexity for `t : L_PAL → L_EL`.

## Main results

- `Formula.lt_wf`: well-foundedness of the paper's complexity order `Formula.LT`.
- `Formula.instCountable`, `NecessityForm.instCountable`: countability of formulas and necessity
  forms for finite agent sets and countable proposition sets.
-/

public section

namespace Papers.arxiv_1810_02769

universe u v

/-- Purely epistemic formulas (`L_EL`) over agent type `A` and propositional variables `P`
(Definition 2.1, `main.tex:87`). -/
inductive ELFormula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P) : ELFormula A P
  | neg (φ : ELFormula A P) : ELFormula A P
  | and (φ ψ : ELFormula A P) : ELFormula A P
  | know (a : A) (φ : ELFormula A P) : ELFormula A P

/-- Public Announcement Logic formulas (`L_PAL`) over agent type `A` and propositional
variables `P` (Definition 2.1, `main.tex:87`). -/
inductive PALFormula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P) : PALFormula A P
  | neg (φ : PALFormula A P) : PALFormula A P
  | and (φ ψ : PALFormula A P) : PALFormula A P
  | know (a : A) (φ : PALFormula A P) : PALFormula A P
  | pubAnn (φ ψ : PALFormula A P) : PALFormula A P

/-- Formulas of Coalition and Relativised Group Announcement Logic (`L_CoRGAL`) over agent type `A`
and propositional variables `P` (Definition 2.1, `main.tex:74-89`). -/
inductive Formula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P) : Formula A P
  | neg (φ : Formula A P) : Formula A P
  | and (φ ψ : Formula A P) : Formula A P
  | know (a : A) (φ : Formula A P) : Formula A P
  | pubAnn (φ ψ : Formula A P) : Formula A P
  | groupAnn (G : Finset A) (χ φ : Formula A P) : Formula A P
  | coalAnn (G : Finset A) (φ : Formula A P) : Formula A P

namespace ELFormula

variable {A : Type u} {P : Type v}

/-- Embed a purely epistemic formula into `L_PAL`. -/
def toPAL : ELFormula A P → PALFormula A P
  | .atom p => .atom p
  | .neg φ => .neg φ.toPAL
  | .and φ ψ => .and φ.toPAL ψ.toPAL
  | .know a φ => .know a φ.toPAL

/-- Embed a purely epistemic formula into `L_CoRGAL`. -/
def toFormula : ELFormula A P → Formula A P
  | .atom p => .atom p
  | .neg φ => .neg φ.toFormula
  | .and φ ψ => .and φ.toFormula ψ.toFormula
  | .know a φ => .know a φ.toFormula

/-- Propositional falsum `⊥` in `L_EL`, encoded as `p₀ ∧ ¬p₀` for a fixed atom `p₀ : P`. -/
@[expose] noncomputable def bot [Nonempty P] : ELFormula A P :=
  .and (.atom (Classical.arbitrary P)) (.neg (.atom (Classical.arbitrary P)))

/-- Propositional verum `⊤` in `L_EL`, encoded as `¬⊥`. -/
@[expose] noncomputable def top [Nonempty P] : ELFormula A P :=
  .neg bot

/-- Disjunction abbreviation `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `L_EL`. -/
@[expose] def or (φ ψ : ELFormula A P) : ELFormula A P :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Material implication abbreviation `φ → ψ := ¬(φ ∧ ¬ψ)` in `L_EL`. -/
@[expose] def imp (φ ψ : ELFormula A P) : ELFormula A P :=
  .neg (.and φ (.neg ψ))

@[simp]
theorem toPAL_atom (p : P) : (ELFormula.atom (A := A) p).toPAL = .atom p := by rfl

@[simp]
theorem toPAL_neg (φ : ELFormula A P) : (ELFormula.neg φ).toPAL = .neg φ.toPAL := by rfl

@[simp]
theorem toPAL_and (φ ψ : ELFormula A P) :
    (ELFormula.and φ ψ).toPAL = .and φ.toPAL ψ.toPAL := by rfl

@[simp]
theorem toPAL_know (a : A) (φ : ELFormula A P) :
    (ELFormula.know a φ).toPAL = .know a φ.toPAL := by rfl

@[simp]
theorem toFormula_atom (p : P) : (ELFormula.atom (A := A) p).toFormula = .atom p := by rfl

@[simp]
theorem toFormula_neg (φ : ELFormula A P) :
    (ELFormula.neg φ).toFormula = .neg φ.toFormula := by rfl

@[simp]
theorem toFormula_and (φ ψ : ELFormula A P) :
    (ELFormula.and φ ψ).toFormula = .and φ.toFormula ψ.toFormula := by rfl

@[simp]
theorem toFormula_know (a : A) (φ : ELFormula A P) :
    (ELFormula.know a φ).toFormula = .know a φ.toFormula := by rfl

end ELFormula

namespace PALFormula

variable {A : Type u} {P : Type v}

/-- Embed a `PAL` formula into `L_CoRGAL`. -/
def toFormula : PALFormula A P → Formula A P
  | .atom p => .atom p
  | .neg φ => .neg φ.toFormula
  | .and φ ψ => .and φ.toFormula ψ.toFormula
  | .know a φ => .know a φ.toFormula
  | .pubAnn φ ψ => .pubAnn φ.toFormula ψ.toFormula

/-- Material implication abbreviation `φ → ψ := ¬(φ ∧ ¬ψ)` in `L_PAL`. -/
@[expose] def imp (φ ψ : PALFormula A P) : PALFormula A P :=
  .neg (.and φ (.neg ψ))

/-- Standard multiplicative PAL complexity measure `c` for termination of `t : L_PAL → L_EL`. -/
def complexity : PALFormula A P → ℕ
  | .atom _ => 1
  | .neg φ => φ.complexity + 1
  | .and φ ψ => max φ.complexity ψ.complexity + 1
  | .know _ φ => φ.complexity + 1
  | .pubAnn φ ψ => (4 + φ.complexity) * ψ.complexity

@[simp]
theorem toFormula_atom (p : P) : (PALFormula.atom (A := A) p).toFormula = .atom p := by rfl

@[simp]
theorem toFormula_neg (φ : PALFormula A P) :
    (PALFormula.neg φ).toFormula = .neg φ.toFormula := by rfl

@[simp]
theorem toFormula_and (φ ψ : PALFormula A P) :
    (PALFormula.and φ ψ).toFormula = .and φ.toFormula ψ.toFormula := by rfl

@[simp]
theorem toFormula_know (a : A) (φ : PALFormula A P) :
    (PALFormula.know a φ).toFormula = .know a φ.toFormula := by rfl

@[simp]
theorem toFormula_pubAnn (φ ψ : PALFormula A P) :
    (PALFormula.pubAnn φ ψ).toFormula = .pubAnn φ.toFormula ψ.toFormula := by rfl

@[simp]
theorem toFormula_toPAL (φ : ELFormula A P) : φ.toPAL.toFormula = φ.toFormula := by
  induction φ with
  | atom p => simp
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | know a φ ih => simp [ih]

@[simp]
theorem complexity_atom (p : P) : (PALFormula.atom (A := A) p).complexity = 1 := by rfl

@[simp]
theorem complexity_neg (φ : PALFormula A P) :
    (PALFormula.neg φ).complexity = φ.complexity + 1 := by rfl

@[simp]
theorem complexity_and (φ ψ : PALFormula A P) :
    (PALFormula.and φ ψ).complexity = max φ.complexity ψ.complexity + 1 := by rfl

@[simp]
theorem complexity_know (a : A) (φ : PALFormula A P) :
    (PALFormula.know a φ).complexity = φ.complexity + 1 := by rfl

@[simp]
theorem complexity_pubAnn (φ ψ : PALFormula A P) :
    (PALFormula.pubAnn φ ψ).complexity = (4 + φ.complexity) * ψ.complexity := by rfl

/-- Complexity equation for `PALFormula.imp`. -/
@[simp]
theorem complexity_imp (φ ψ : PALFormula A P) :
    (PALFormula.imp φ ψ).complexity = max φ.complexity (ψ.complexity + 1) + 2 := by
  simp [imp]

/-- Every `PAL` formula has complexity at least `1`. -/
theorem one_le_complexity (φ : PALFormula A P) : 1 ≤ φ.complexity := by
  induction φ with
  | atom _ => simp
  | neg φ _ => simp
  | and φ ψ _ _ => simp
  | know a φ _ => simp
  | pubAnn φ ψ _ ih₂ =>
      simp only [complexity_pubAnn]
      exact Nat.mul_pos (by omega) ih₂

end PALFormula

namespace Formula

variable {A : Type u} {P : Type v}

/-- Propositional falsum `⊥ := p₀ ∧ ¬p₀` for a fixed propositional variable `p₀ : P`. -/
@[expose] noncomputable def bot [Nonempty P] : Formula A P :=
  .and (.atom (Classical.arbitrary P)) (.neg (.atom (Classical.arbitrary P)))

/-- Propositional verum `⊤ := ¬⊥`. -/
@[expose] noncomputable def top [Nonempty P] : Formula A P :=
  .neg bot

/-- Disjunction abbreviation `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` (Definition 2.1, `main.tex:79`). -/
@[expose] def or (φ ψ : Formula A P) : Formula A P :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Material implication abbreviation `φ → ψ := ¬(φ ∧ ¬ψ)` (Definition 2.1, `main.tex:79`). -/
@[expose] def imp (φ ψ : Formula A P) : Formula A P :=
  .neg (.and φ (.neg ψ))

/-- Biconditional abbreviation `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` (Definition 2.1, `main.tex:79`). -/
@[expose] def iff (φ ψ : Formula A P) : Formula A P :=
  .and (imp φ ψ) (imp ψ φ)

/-- Dual epistemic modality `K̂_a φ := ¬K_a ¬φ` (Definition 2.1, `main.tex:79`). -/
@[expose] def knowDual (a : A) (φ : Formula A P) : Formula A P :=
  .neg (.know a (.neg φ))

/-- Dual public announcement modality `⟨φ⟩ ψ := ¬[φ] ¬ψ` (Definition 2.1, `main.tex:79`). -/
@[expose] def pubAnnDual (φ ψ : Formula A P) : Formula A P :=
  .neg (.pubAnn φ (.neg ψ))

/-- Dual relativised group announcement modality `⟨G, χ⟩ φ := ¬[G, χ] ¬φ`
(Definition 2.1, `main.tex:79`). -/
@[expose] def groupAnnDual (G : Finset A) (χ φ : Formula A P) : Formula A P :=
  .neg (.groupAnn G χ (.neg φ))

/-- Dual coalition announcement modality `⟨[G]⟩ φ := ¬[⟨G⟩] ¬φ`
(Definition 2.1, `main.tex:79`). -/
@[expose] def coalAnnDual (G : Finset A) (φ : Formula A P) : Formula A P :=
  .neg (.coalAnn G (.neg φ))

/-- Classic group announcement modality `[G] φ := [G, ⊤] φ` (`main.tex:184`). -/
@[expose] noncomputable def classicGroupAnn [Nonempty P] (G : Finset A) (φ : Formula A P) :
    Formula A P :=
  .groupAnn G top φ

/-- Dual classic group announcement modality `⟨G⟩ φ := ⟨G, ⊤⟩ φ` (`main.tex:184`). -/
@[expose] noncomputable def classicGroupAnnDual [Nonempty P] (G : Finset A) (φ : Formula A P) :
    Formula A P :=
  groupAnnDual G top φ

/-- Syntactic expansion of disjunction `φ ∨ ψ = ¬(¬φ ∧ ¬ψ)`. -/
theorem or_eq (φ ψ : Formula A P) : or φ ψ = .neg (.and (.neg φ) (.neg ψ)) := by rfl

/-- Syntactic expansion of implication `φ → ψ = ¬(φ ∧ ¬ψ)`. -/
theorem imp_eq (φ ψ : Formula A P) : imp φ ψ = .neg (.and φ (.neg ψ)) := by rfl

/-- Syntactic expansion of biconditional `φ ↔ ψ = (φ → ψ) ∧ (ψ → φ)`. -/
theorem iff_eq (φ ψ : Formula A P) : iff φ ψ = .and (imp φ ψ) (imp ψ φ) := by rfl

/-- Syntactic expansion of dual knowledge `K̂_a φ = ¬K_a ¬φ`. -/
theorem knowDual_eq (a : A) (φ : Formula A P) : knowDual a φ = .neg (.know a (.neg φ)) := by rfl

/-- Syntactic expansion of dual public announcement `⟨φ⟩ ψ = ¬[φ] ¬ψ`. -/
theorem pubAnnDual_eq (φ ψ : Formula A P) :
    pubAnnDual φ ψ = .neg (.pubAnn φ (.neg ψ)) := by rfl

/-- Syntactic expansion of dual relativised group announcement `⟨G, χ⟩ φ = ¬[G, χ] ¬φ`. -/
theorem groupAnnDual_eq (G : Finset A) (χ φ : Formula A P) :
    groupAnnDual G χ φ = .neg (.groupAnn G χ (.neg φ)) := by rfl

/-- Syntactic expansion of dual coalition announcement `⟨[G]⟩ φ = ¬[⟨G⟩] ¬φ`. -/
theorem coalAnnDual_eq (G : Finset A) (φ : Formula A P) :
    coalAnnDual G φ = .neg (.coalAnn G (.neg φ)) := by rfl

/-- Syntactic expansion of classic group announcement `[G] φ = [G, ⊤] φ`. -/
theorem classicGroupAnn_eq [Nonempty P] (G : Finset A) (φ : Formula A P) :
    classicGroupAnn G φ = .groupAnn G top φ := by rfl

/-- Syntactic expansion of dual classic group announcement `⟨G⟩ φ = ⟨G, ⊤⟩ φ`. -/
theorem classicGroupAnnDual_eq [Nonempty P] (G : Finset A) (φ : Formula A P) :
    classicGroupAnnDual G φ = groupAnnDual G top φ := by rfl

@[simp]
theorem toFormula_bot [Nonempty P] :
    (ELFormula.bot (A := A) (P := P)).toFormula = bot := by rfl

@[simp]
theorem toFormula_top [Nonempty P] :
    (ELFormula.top (A := A) (P := P)).toFormula = top := by rfl

@[simp]
theorem toFormula_elImp (φ ψ : ELFormula A P) :
    (ELFormula.imp φ ψ).toFormula = imp φ.toFormula ψ.toFormula := by rfl

@[simp]
theorem toFormula_elOr (φ ψ : ELFormula A P) :
    (ELFormula.or φ ψ).toFormula = or φ.toFormula ψ.toFormula := by rfl

@[simp]
theorem toFormula_palImp (φ ψ : PALFormula A P) :
    (PALFormula.imp φ ψ).toFormula = imp φ.toFormula ψ.toFormula := by rfl

/-- Membership predicate for the purely epistemic sublanguage `L_EL`
(Definition 2.1, `main.tex:87`). -/
def IsEL : Formula A P → Prop
  | .atom _ => True
  | .neg φ => φ.IsEL
  | .and φ ψ => φ.IsEL ∧ ψ.IsEL
  | .know _ φ => φ.IsEL
  | .pubAnn _ _ => False
  | .groupAnn _ _ _ => False
  | .coalAnn _ _ => False

/-- Membership predicate for the `PAL` sublanguage `L_PAL` (Definition 2.1, `main.tex:87`). -/
def IsPAL : Formula A P → Prop
  | .atom _ => True
  | .neg φ => φ.IsPAL
  | .and φ ψ => φ.IsPAL ∧ ψ.IsPAL
  | .know _ φ => φ.IsPAL
  | .pubAnn φ ψ => φ.IsPAL ∧ ψ.IsPAL
  | .groupAnn _ _ _ => False
  | .coalAnn _ _ => False

/-- Membership predicate for the `RGAL` sublanguage `L_RGAL` (Definition 2.1, `main.tex:87`). -/
def IsRGAL : Formula A P → Prop
  | .atom _ => True
  | .neg φ => φ.IsRGAL
  | .and φ ψ => φ.IsRGAL ∧ ψ.IsRGAL
  | .know _ φ => φ.IsRGAL
  | .pubAnn φ ψ => φ.IsRGAL ∧ ψ.IsRGAL
  | .groupAnn _ χ φ => χ.IsRGAL ∧ φ.IsRGAL
  | .coalAnn _ _ => False

/-- Every embedded `ELFormula` belongs to `L_EL`. -/
theorem isEL_toFormula (φ : ELFormula A P) : φ.toFormula.IsEL := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | know _ _ ih => exact ih

/-- A formula is in `L_EL` iff it arises from an `ELFormula`. -/
theorem isEL_iff_exists_elFormula (φ : Formula A P) :
    φ.IsEL ↔ ∃ α : ELFormula A P, α.toFormula = φ := by
  constructor
  · intro h
    induction φ with
    | atom p => exact ⟨.atom p, rfl⟩
    | neg φ ih =>
        obtain ⟨α, rfl⟩ := ih h
        exact ⟨.neg α, rfl⟩
    | and φ ψ ih₁ ih₂ =>
        obtain ⟨α, rfl⟩ := ih₁ h.1
        obtain ⟨β, rfl⟩ := ih₂ h.2
        exact ⟨.and α β, rfl⟩
    | know a φ ih =>
        obtain ⟨α, rfl⟩ := ih h
        exact ⟨.know a α, rfl⟩
    | pubAnn _ _ => exact False.elim h
    | groupAnn _ _ _ => exact False.elim h
    | coalAnn _ _ => exact False.elim h
  · rintro ⟨α, rfl⟩
    exact isEL_toFormula α

/-- Every embedded `PALFormula` belongs to `L_PAL`. -/
theorem isPAL_toFormula (φ : PALFormula A P) : φ.toFormula.IsPAL := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | know _ _ ih => exact ih
  | pubAnn _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Every `L_EL` formula is in `L_PAL`. -/
theorem IsEL.isPAL {φ : Formula A P} (h : φ.IsEL) : φ.IsPAL := by
  induction φ with
  | atom _ => trivial
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | know _ φ ih => exact ih h
  | pubAnn _ _ => exact False.elim h
  | groupAnn _ _ _ => exact False.elim h
  | coalAnn _ _ => exact False.elim h

/-- Every `L_PAL` formula is in `L_RGAL`. -/
theorem IsPAL.isRGAL {φ : Formula A P} (h : φ.IsPAL) : φ.IsRGAL := by
  induction φ with
  | atom _ => trivial
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | know _ φ ih => exact ih h
  | pubAnn φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | groupAnn _ _ _ => exact False.elim h
  | coalAnn _ _ => exact False.elim h

/-- Right-associated finite conjunction of a list of formulas, returning `⊤` on `[]`. -/
noncomputable def conjList [Nonempty P] : List (Formula A P) → Formula A P
  | [] => top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (conjList (ψ :: rest))

@[simp]
theorem conjList_nil [Nonempty P] : conjList ([] : List (Formula A P)) = top := by rfl

@[simp]
theorem conjList_singleton [Nonempty P] (φ : Formula A P) : conjList [φ] = φ := by rfl

@[simp]
theorem conjList_cons_cons [Nonempty P] (φ ψ : Formula A P) (rest : List (Formula A P)) :
    conjList (φ :: ψ :: rest) = .and φ (conjList (ψ :: rest)) := by rfl

/-- Conjunctions of `L_EL` formulas remain in `L_EL`. -/
theorem isEL_conjList [Nonempty P] (l : List (Formula A P)) (hl : ∀ φ ∈ l, φ.IsEL) :
    (conjList l).IsEL := by
  match l with
  | [] =>
      simpa [conjList] using isEL_toFormula (A := A) (P := P) ELFormula.top
  | [φ] =>
      exact hl φ (List.mem_singleton_self φ)
  | φ :: ψ :: rest =>
      refine ⟨hl φ (by simp), isEL_conjList (ψ :: rest) ?_⟩
      intro θ hθ
      exact hl θ (List.mem_cons_of_mem φ hθ)

/-- A formula belongs to `L_EL^G` iff it has the form `⋀_{i ∈ G} K_i φ_i` with each `φ_i ∈ L_EL`
(`main.tex:127-128`). -/
@[expose] def IsGroupAnnouncement [Nonempty P] (G : Finset A) (ψ : Formula A P) : Prop :=
  ∃ (l : List A) (f : A → ELFormula A P),
    l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ G) ∧ ψ = conjList (l.map fun a ↦ .know a (f a).toFormula)

/-- Every group announcement formula `ψ_G ∈ L_EL^G` is purely epistemic (`L_EL`). -/
theorem IsGroupAnnouncement.isEL [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (h : IsGroupAnnouncement G ψ) : ψ.IsEL := by
  rcases h with ⟨l, f, _, _, rfl⟩
  apply isEL_conjList
  intro θ hθ
  rcases List.mem_map.mp hθ with ⟨a, _, rfl⟩
  exact isEL_toFormula (f a)

/-- For any coalition `G` and epistemic assignment `f : A → ELFormula A P`, there exists a group
announcement formula `ψ ∈ L_EL^G` realizing `⋀_{a ∈ G} K_a (f a)`. -/
theorem exists_groupAnnouncement_of_fun [Nonempty P] (G : Finset A) (f : A → ELFormula A P) :
    ∃ (l : List A),
      l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ G) ∧
      IsGroupAnnouncement G (conjList (l.map fun a ↦ .know a (f a).toFormula)) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep G.val
  have hnodup : l.Nodup := by
    have hnd := G.nodup
    rw [← hl] at hnd
    exact hnd
  have hmem : ∀ a, a ∈ l ↔ a ∈ G := by
    intro a
    change a ∈ l ↔ a ∈ G.val
    rw [← hl]
    rfl
  exact ⟨l, hnodup, hmem, l, f, hnodup, hmem, rfl⟩

/-- Every coalition `G` admits at least one group announcement formula
(namely `⋀_{a ∈ G} K_a ⊤`). -/
theorem exists_groupAnnouncement [Nonempty P] (G : Finset A) :
    ∃ ψ : Formula A P, IsGroupAnnouncement G ψ := by
  obtain ⟨l, _, _, hψ⟩ :=
    exists_groupAnnouncement_of_fun G (fun _ ↦ (ELFormula.top (A := A) (P := P)))
  exact ⟨_, hψ⟩

/-- Propositional skeleton evaluation of a `CoRGAL` formula under an arbitrary Boolean valuation
of non-Boolean subformulas. -/
def propEval (v : Formula A P → Bool) : Formula A P → Bool
  | .neg φ => !(propEval v φ)
  | .and φ ψ => propEval v φ && propEval v ψ
  | φ => v φ

@[simp]
theorem propEval_atom (v : Formula A P → Bool) (p : P) :
    propEval v (.atom p) = v (.atom p) := by rfl

@[simp]
theorem propEval_neg (v : Formula A P → Bool) (φ : Formula A P) :
    propEval v (.neg φ) = !(propEval v φ) := by rfl

@[simp]
theorem propEval_and (v : Formula A P → Bool) (φ ψ : Formula A P) :
    propEval v (.and φ ψ) = (propEval v φ && propEval v ψ) := by rfl

@[simp]
theorem propEval_know (v : Formula A P → Bool) (a : A) (φ : Formula A P) :
    propEval v (.know a φ) = v (.know a φ) := by rfl

@[simp]
theorem propEval_pubAnn (v : Formula A P → Bool) (φ ψ : Formula A P) :
    propEval v (.pubAnn φ ψ) = v (.pubAnn φ ψ) := by rfl

@[simp]
theorem propEval_groupAnn (v : Formula A P → Bool) (G : Finset A) (χ φ : Formula A P) :
    propEval v (.groupAnn G χ φ) = v (.groupAnn G χ φ) := by rfl

@[simp]
theorem propEval_coalAnn (v : Formula A P → Bool) (G : Finset A) (φ : Formula A P) :
    propEval v (.coalAnn G φ) = v (.coalAnn G φ) := by rfl

@[simp]
theorem propEval_or (v : Formula A P → Bool) (φ ψ : Formula A P) :
    propEval v (or φ ψ) = (propEval v φ || propEval v ψ) := by
  simp [or]

@[simp]
theorem propEval_imp (v : Formula A P → Bool) (φ ψ : Formula A P) :
    propEval v (imp φ ψ) = (!(propEval v φ) || propEval v ψ) := by
  simp [imp]

@[simp]
theorem propEval_iff (v : Formula A P → Bool) (φ ψ : Formula A P) :
    propEval v (iff φ ψ) = (propEval v φ == propEval v ψ) := by
  simp [iff]
  cases propEval v φ <;> cases propEval v ψ <;> rfl

@[simp]
theorem propEval_bot [Nonempty P] (v : Formula A P → Bool) :
    propEval v (bot (A := A) (P := P)) = false := by
  simp [bot]

@[simp]
theorem propEval_top [Nonempty P] (v : Formula A P → Bool) :
    propEval v (top (A := A) (P := P)) = true := by
  simp [top]

/-- A formula is a propositional tautology instance (`A0`, `C0`) iff every propositional skeleton
valuation evaluates it to `true`. -/
@[expose] def IsPropTautology (φ : Formula A P) : Prop :=
  ∀ v : Formula A P → Bool, propEval v φ = true

/-- The paper's exact formula size `Size(φ)` (Definition at `main.tex:500-507`). -/
def size : Formula A P → ℕ
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .know _ φ => φ.size + 1
  | .pubAnn ψ φ => ψ.size + 3 * φ.size
  | .groupAnn _ _ φ => φ.size + 1
  | .coalAnn _ φ => φ.size + 1

/-- The paper's `[,]`-depth `d_{[,]}(φ)` (Definition at `main.tex:509-516`). -/
def groupDepth : Formula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.groupDepth
  | .and φ ψ => max φ.groupDepth ψ.groupDepth
  | .know _ φ => φ.groupDepth
  | .pubAnn ψ φ => ψ.groupDepth + φ.groupDepth
  | .groupAnn _ χ φ => χ.groupDepth + φ.groupDepth + 1
  | .coalAnn _ φ => φ.groupDepth

/-- The paper's `[⟨⟩]`-depth `d_{[⟨⟩]}(φ)` (Definition at `main.tex:518-522`). -/
def coalDepth : Formula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.coalDepth
  | .and φ ψ => max φ.coalDepth ψ.coalDepth
  | .know _ φ => φ.coalDepth
  | .pubAnn ψ φ => ψ.coalDepth + φ.coalDepth
  | .groupAnn _ χ φ => χ.coalDepth + φ.coalDepth
  | .coalAnn _ φ => φ.coalDepth + 1

/-- The paper's exact strict complexity order `<^{Size}_{[,], [⟨⟩]}`
(Definition at `main.tex:525-527`). -/
@[expose] def LT (φ ψ : Formula A P) : Prop :=
  φ.coalDepth < ψ.coalDepth ∨
    (φ.coalDepth = ψ.coalDepth ∧
      (φ.groupDepth < ψ.groupDepth ∨
        (φ.groupDepth = ψ.groupDepth ∧ φ.size < ψ.size)))

/-- Auxiliary `max`-based size measure (`altSize (φ ∧ ψ) = max (altSize φ) (altSize ψ) + 1`),
which strictly decreases on every PAL reduction step including `[τ][ψ]χ ↦ [τ ∧ [τ]ψ]χ`. -/
def altSize : Formula A P → ℕ
  | .atom _ => 1
  | .neg φ => φ.altSize + 1
  | .and φ ψ => max φ.altSize ψ.altSize + 1
  | .know _ φ => φ.altSize + 1
  | .pubAnn ψ φ => ψ.altSize + 3 * φ.altSize
  | .groupAnn _ _ φ => φ.altSize + 1
  | .coalAnn _ φ => φ.altSize + 1

/-- Lexicographic complexity order using `altSize` in the third component for the Truth Lemma
induction. -/
@[expose] def AltLT (φ ψ : Formula A P) : Prop :=
  φ.coalDepth < ψ.coalDepth ∨
    (φ.coalDepth = ψ.coalDepth ∧
      (φ.groupDepth < ψ.groupDepth ∨
        (φ.groupDepth = ψ.groupDepth ∧ φ.altSize < ψ.altSize)))

@[simp] theorem size_atom (p : P) : (Formula.atom (A := A) p).size = 1 := by rfl
@[simp] theorem size_neg (φ : Formula A P) : (Formula.neg φ).size = φ.size + 1 := by rfl
@[simp] theorem size_and (φ ψ : Formula A P) :
    (Formula.and φ ψ).size = φ.size + ψ.size + 1 := by rfl
@[simp] theorem size_know (a : A) (φ : Formula A P) :
    (Formula.know a φ).size = φ.size + 1 := by rfl
@[simp] theorem size_pubAnn (ψ φ : Formula A P) :
    (Formula.pubAnn ψ φ).size = ψ.size + 3 * φ.size := by rfl
@[simp] theorem size_groupAnn (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnn G χ φ).size = φ.size + 1 := by rfl
@[simp] theorem size_coalAnn (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).size = φ.size + 1 := by rfl

@[simp] theorem groupDepth_atom (p : P) : (Formula.atom (A := A) p).groupDepth = 0 := by rfl
@[simp] theorem groupDepth_neg (φ : Formula A P) :
    (Formula.neg φ).groupDepth = φ.groupDepth := by rfl
@[simp] theorem groupDepth_and (φ ψ : Formula A P) :
    (Formula.and φ ψ).groupDepth = max φ.groupDepth ψ.groupDepth := by rfl
@[simp] theorem groupDepth_know (a : A) (φ : Formula A P) :
    (Formula.know a φ).groupDepth = φ.groupDepth := by rfl
@[simp] theorem groupDepth_pubAnn (ψ φ : Formula A P) :
    (Formula.pubAnn ψ φ).groupDepth = ψ.groupDepth + φ.groupDepth := by rfl
@[simp] theorem groupDepth_groupAnn (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnn G χ φ).groupDepth = χ.groupDepth + φ.groupDepth + 1 := by rfl
@[simp] theorem groupDepth_coalAnn (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).groupDepth = φ.groupDepth := by rfl
@[simp] theorem groupDepth_groupAnnDual (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnnDual G χ φ).groupDepth = χ.groupDepth + φ.groupDepth + 1 := by
  simp [groupAnnDual]

@[simp] theorem coalDepth_atom (p : P) : (Formula.atom (A := A) p).coalDepth = 0 := by rfl
@[simp] theorem coalDepth_neg (φ : Formula A P) :
    (Formula.neg φ).coalDepth = φ.coalDepth := by rfl
@[simp] theorem coalDepth_and (φ ψ : Formula A P) :
    (Formula.and φ ψ).coalDepth = max φ.coalDepth ψ.coalDepth := by rfl
@[simp] theorem coalDepth_know (a : A) (φ : Formula A P) :
    (Formula.know a φ).coalDepth = φ.coalDepth := by rfl
@[simp] theorem coalDepth_pubAnn (ψ φ : Formula A P) :
    (Formula.pubAnn ψ φ).coalDepth = ψ.coalDepth + φ.coalDepth := by rfl
@[simp] theorem coalDepth_groupAnn (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnn G χ φ).coalDepth = χ.coalDepth + φ.coalDepth := by rfl
@[simp] theorem coalDepth_coalAnn (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).coalDepth = φ.coalDepth + 1 := by rfl
@[simp] theorem coalDepth_groupAnnDual (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnnDual G χ φ).coalDepth = χ.coalDepth + φ.coalDepth := by
  simp [groupAnnDual]

@[simp] theorem altSize_atom (p : P) : (Formula.atom (A := A) p).altSize = 1 := by rfl
@[simp] theorem altSize_neg (φ : Formula A P) : (Formula.neg φ).altSize = φ.altSize + 1 := by rfl
@[simp] theorem altSize_and (φ ψ : Formula A P) :
    (Formula.and φ ψ).altSize = max φ.altSize ψ.altSize + 1 := by rfl
@[simp] theorem altSize_know (a : A) (φ : Formula A P) :
    (Formula.know a φ).altSize = φ.altSize + 1 := by rfl
@[simp] theorem altSize_pubAnn (ψ φ : Formula A P) :
    (Formula.pubAnn ψ φ).altSize = ψ.altSize + 3 * φ.altSize := by rfl
@[simp] theorem altSize_groupAnn (G : Finset A) (χ φ : Formula A P) :
    (Formula.groupAnn G χ φ).altSize = φ.altSize + 1 := by rfl
@[simp] theorem altSize_coalAnn (G : Finset A) (φ : Formula A P) :
    (Formula.coalAnn G φ).altSize = φ.altSize + 1 := by rfl

/-- Every formula has `altSize` at least `1`. -/
theorem one_le_altSize (φ : Formula A P) : 1 ≤ φ.altSize := by
  induction φ with
  | atom _ => simp
  | neg _ _ => simp
  | and _ _ _ _ => simp
  | know _ _ _ => simp
  | pubAnn _ _ _ ih₂ => simp only [altSize_pubAnn]; omega
  | groupAnn _ _ _ _ _ => simp
  | coalAnn _ _ _ => simp

/-- Every purely epistemic formula has `groupDepth = 0` (`main.tex:526`). -/
theorem IsEL.groupDepth_eq_zero {φ : Formula A P} (h : φ.IsEL) : φ.groupDepth = 0 := by
  induction φ with
  | atom _ => rfl
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
  | know _ φ ih => exact ih h
  | pubAnn _ _ => exact False.elim h
  | groupAnn _ _ _ => exact False.elim h
  | coalAnn _ _ => exact False.elim h

/-- Every purely epistemic formula has `coalDepth = 0` (`main.tex:526`). -/
theorem IsEL.coalDepth_eq_zero {φ : Formula A P} (h : φ.IsEL) : φ.coalDepth = 0 := by
  induction φ with
  | atom _ => rfl
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
  | know _ φ ih => exact ih h
  | pubAnn _ _ => exact False.elim h
  | groupAnn _ _ _ => exact False.elim h
  | coalAnn _ _ => exact False.elim h

private def natLex3 : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

private theorem natLex3_wf : WellFounded natLex3 :=
  WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

private theorem lt_imp_natLex3 {φ ψ : Formula A P} (h : φ.LT ψ) :
    natLex3 (φ.coalDepth, φ.groupDepth, φ.size) (ψ.coalDepth, ψ.groupDepth, ψ.size) := by
  rcases h with hlt | ⟨heq, hlt | ⟨heq', hlt'⟩⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  · rw [heq, heq']
    exact Prod.Lex.right _ (Prod.Lex.right _ hlt')

private theorem altLT_imp_natLex3 {φ ψ : Formula A P} (h : φ.AltLT ψ) :
    natLex3 (φ.coalDepth, φ.groupDepth, φ.altSize) (ψ.coalDepth, ψ.groupDepth, ψ.altSize) := by
  rcases h with hlt | ⟨heq, hlt | ⟨heq', hlt'⟩⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  · rw [heq, heq']
    exact Prod.Lex.right _ (Prod.Lex.right _ hlt')

/-- Lexicographic characterization of `<^{Size}_{[,], [⟨⟩]}`. -/
theorem lt_iff (φ ψ : Formula A P) :
    φ.LT ψ ↔
      φ.coalDepth < ψ.coalDepth ∨
        (φ.coalDepth = ψ.coalDepth ∧
          (φ.groupDepth < ψ.groupDepth ∨
            (φ.groupDepth = ψ.groupDepth ∧ φ.size < ψ.size))) := Iff.rfl

/-- The paper's complexity relation `<^{Size}_{[,], [⟨⟩]}` is well-founded
(Definition at `main.tex:525-527`). -/
theorem lt_wf : WellFounded (LT (A := A) (P := P)) := by
  have hsub : Subrelation (LT (A := A) (P := P))
      (InvImage natLex3 (fun φ : Formula A P ↦ (φ.coalDepth, φ.groupDepth, φ.size))) :=
    fun h ↦ lt_imp_natLex3 h
  exact hsub.wf (InvImage.wf _ natLex3_wf)

/-- The paper's complexity relation `<^{Size}_{[,], [⟨⟩]}` is irreflexive. -/
theorem lt_irrefl (φ : Formula A P) : ¬ φ.LT φ := by
  unfold LT
  omega

/-- The paper's complexity relation `<^{Size}_{[,], [⟨⟩]}` is transitive. -/
theorem lt_trans {φ ψ χ : Formula A P} (h₁ : φ.LT ψ) (h₂ : ψ.LT χ) : φ.LT χ := by
  unfold LT at h₁ h₂ ⊢
  omega

/-- The auxiliary complexity relation `AltLT` is well-founded. -/
theorem altLT_wf : WellFounded (AltLT (A := A) (P := P)) := by
  have hsub : Subrelation (AltLT (A := A) (P := P))
      (InvImage natLex3 (fun φ : Formula A P ↦ (φ.coalDepth, φ.groupDepth, φ.altSize))) :=
    fun h ↦ altLT_imp_natLex3 h
  exact hsub.wf (InvImage.wf _ natLex3_wf)

private def encode : Formula A P → List (P ⊕ A ⊕ Finset A ⊕ Fin 4)
  | .atom p => [.inl p]
  | .neg φ => .inr (.inr (.inr 0)) :: encode φ
  | .and φ ψ => .inr (.inr (.inr 1)) :: (encode φ ++ encode ψ)
  | .know a φ => .inr (.inl a) :: encode φ
  | .pubAnn φ ψ => .inr (.inr (.inr 2)) :: (encode φ ++ encode ψ)
  | .groupAnn G χ φ => .inr (.inr (.inl G)) :: (encode χ ++ encode φ)
  | .coalAnn G φ => .inr (.inr (.inr 3)) :: .inr (.inr (.inl G)) :: encode φ

private theorem encode_append_inj (φ₁ : Formula A P) :
    ∀ (φ₂ : Formula A P) (l₁ l₂ : List (P ⊕ A ⊕ Finset A ⊕ Fin 4)),
      encode φ₁ ++ l₁ = encode φ₂ ++ l₂ → φ₁ = φ₂ ∧ l₁ = l₂ := by
  induction φ₁ with
  | atom p =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | atom p' =>
          simp only [encode, List.singleton_append, List.cons.injEq, Sum.inl.injEq] at h
          exact ⟨congrArg Formula.atom h.1, h.2⟩
      | _ => simp [encode] at h
  | neg φ ih =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | neg φ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := ih φ' l₁ l₂ h
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h
  | and φ ψ ih₁ ih₂ =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | and φ' ψ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, hrest⟩ := ih₁ φ' (encode ψ ++ l₁) (encode ψ' ++ l₂) h
          obtain ⟨rfl, rfl⟩ := ih₂ ψ' l₁ l₂ hrest
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h
  | know a φ ih =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | know b ψ =>
          simp only [encode, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          obtain ⟨rfl, rfl⟩ := ih ψ l₁ l₂ hrest
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h
  | pubAnn φ ψ ih₁ ih₂ =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | pubAnn φ' ψ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, hrest⟩ := ih₁ φ' (encode ψ ++ l₁) (encode ψ' ++ l₂) h
          obtain ⟨rfl, rfl⟩ := ih₂ ψ' l₁ l₂ hrest
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h
  | groupAnn G χ φ ih₁ ih₂ =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | groupAnn G' χ' φ' =>
          simp only [encode, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq,
            List.append_assoc] at h
          obtain ⟨rfl, hrest⟩ := h
          obtain ⟨rfl, hrest₂⟩ := ih₁ χ' (encode φ ++ l₁) (encode φ' ++ l₂) hrest
          obtain ⟨rfl, rfl⟩ := ih₂ φ' l₁ l₂ hrest₂
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h
  | coalAnn G φ ih =>
      intro φ₂ l₁ l₂ h
      cases φ₂ with
      | coalAnn G' φ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and, Sum.inr.injEq,
            Sum.inl.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          obtain ⟨rfl, rfl⟩ := ih φ' l₁ l₂ hrest
          exact ⟨rfl, rfl⟩
      | _ => simp [encode] at h

private theorem encode_injective : Function.Injective (encode (A := A) (P := P)) := by
  intro φ₁ φ₂ h
  have h' : encode φ₁ ++ [] = encode φ₂ ++ [] := by simpa using h
  exact (encode_append_inj φ₁ φ₂ [] [] h').1

private theorem list_countable {α : Type*} [Countable α] : Countable (List α) :=
  List.equivSigmaTuple.injective.countable

/-- `Formula A P` is countable whenever `A` is finite and `P` is countable. -/
instance instCountable [Finite A] [Countable P] : Countable (Formula A P) := by
  let _ : Fintype A := Fintype.ofFinite A
  have : Countable (List (P ⊕ A ⊕ Finset A ⊕ Fin 4)) := list_countable
  exact encode_injective.countable

end Formula

/-- Goldblatt necessity forms `η ::= ♯ | φ → η(♯) | K_a η(♯) | [φ] η(♯)`
(Definition 2.2, `main.tex:93-99`). -/
inductive NecessityForm (A : Type u) (P : Type v) : Type (max u v)
  | hole : NecessityForm A P
  | imp (φ : Formula A P) (η : NecessityForm A P) : NecessityForm A P
  | know (a : A) (η : NecessityForm A P) : NecessityForm A P
  | pubAnn (φ : Formula A P) (η : NecessityForm A P) : NecessityForm A P

namespace NecessityForm

variable {A : Type u} {P : Type v}

/-- Substitution `η(ψ)` replacing the unique hole `♯` in `η` with `ψ`
(Definition 2.2, `main.tex:98`). -/
def subst : NecessityForm A P → Formula A P → Formula A P
  | .hole, ψ => ψ
  | .imp φ η, ψ => Formula.imp φ (η.subst ψ)
  | .know a η, ψ => .know a (η.subst ψ)
  | .pubAnn φ η, ψ => .pubAnn φ (η.subst ψ)

@[simp]
theorem subst_hole (ψ : Formula A P) :
    (NecessityForm.hole (A := A) (P := P)).subst ψ = ψ := by rfl

@[simp]
theorem subst_imp (φ : Formula A P) (η : NecessityForm A P) (ψ : Formula A P) :
    (NecessityForm.imp φ η).subst ψ = Formula.imp φ (η.subst ψ) := by rfl

@[simp]
theorem subst_know (a : A) (η : NecessityForm A P) (ψ : Formula A P) :
    (NecessityForm.know a η).subst ψ = .know a (η.subst ψ) := by rfl

@[simp]
theorem subst_pubAnn (φ : Formula A P) (η : NecessityForm A P) (ψ : Formula A P) :
    (NecessityForm.pubAnn φ η).subst ψ = .pubAnn φ (η.subst ψ) := by rfl

private def encode : NecessityForm A P → List (Formula A P ⊕ A ⊕ Formula A P)
  | .hole => []
  | .imp φ η => .inl φ :: encode η
  | .know a η => .inr (.inl a) :: encode η
  | .pubAnn φ η => .inr (.inr φ) :: encode η

private theorem encode_injective : Function.Injective (encode (A := A) (P := P)) := by
  intro η₁ η₂ h
  induction η₁ generalizing η₂ with
  | hole =>
      cases η₂ <;> simp [encode] at h ⊢
  | imp φ η ih =>
      cases η₂ with
      | imp φ' η' =>
          simp only [encode, List.cons.injEq, Sum.inl.injEq] at h
          rw [h.1, ih h.2]
      | _ => simp [encode] at h
  | know a η ih =>
      cases η₂ with
      | know a' η' =>
          simp only [encode, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
          rw [h.1, ih h.2]
      | _ => simp [encode] at h
  | pubAnn φ η ih =>
      cases η₂ with
      | pubAnn φ' η' =>
          simp only [encode, List.cons.injEq, Sum.inr.injEq] at h
          rw [h.1, ih h.2]
      | _ => simp [encode] at h

/-- `NecessityForm A P` is countable whenever `A` is finite and `P` is countable. -/
instance instCountable [Finite A] [Countable P] : Countable (NecessityForm A P) := by
  have : Countable (List (Formula A P ⊕ A ⊕ Formula A P)) :=
    List.equivSigmaTuple.injective.countable
  exact encode_injective.countable

end NecessityForm

end Papers.arxiv_1810_02769
