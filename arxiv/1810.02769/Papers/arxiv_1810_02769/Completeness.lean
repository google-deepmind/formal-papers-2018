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

public import Papers.arxiv_1810_02769.Axiomatics

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Theories, Lindenbaum Lemma, Canonical Model, Truth Lemma, and Completeness for CoRGAL

This module formalizes Section 2.3 (`main.tex:427-602`) and Appendix B (`main.tex:777-847`) of
Rustam Galimullin and Natasha Alechina, "Coalition and Group Announcement Logic"
(`arXiv:1810.02769`), culminating in completeness of `CoRGAL` with respect to epistemic models.

## Main definitions

- `IsTheory`, `IsConsistent`, `IsMaximal`, `IsMaximalConsistentTheory`: infinitary `CoRGAL`
  theories closed under `R0`, `R5`, and `R6` (Definition 2.16, `def:theory`, `main.tex:444-447`).
- `addFormula`, `knowTheory`, `pubAnnTheory`: theory constructors `x + φ`, `K_a x`, and `[φ] x`
  (Proposition 2.17, `prop::mct`, `main.tex:451-454`).
- `canonicalModel`: the canonical epistemic model `M^C = (W^C, ~^C, V^C)` on maximal consistent
  theories (Definition 2.22, `main.tex:548-556`).
- `TruthCond`, `TruthHyp`: Truth Lemma conditions `P(φ)` and `H(φ)` (Definition 2.23,
  `main.tex:558-562`).

## Main results

- `IsTheory.addFormula`, `IsTheory.knowTheory`, `IsTheory.pubAnnTheory`: closure of theories
  under `x + φ`, `K_a x`, and `[φ] x` (Proposition 2.17 / Proposition B.5, `prop::mct` /
  `prop::mctapp`, `main.tex:451-458`, `777-808`).
- `corgal_addFormula_consistent_iff`: consistency characterization of `CoRGAL + φ`
  (Proposition 2.18 / Proposition B.6, `prop::consistency` / `prop::consistencyapp`,
  `main.tex:460-467`, `810-820`).
- `lindenbaum`: every consistent theory extends to a maximal consistent theory (Lemma 2.19,
  `prop:lindenbaum`, `main.tex:471-496`).
- `measure_groupAnn`, `measure_pubAnn_groupAnn`, `measure_coalAnn`, `measure_pubAnn_coalAnn`:
  the four complexity inequalities for `<^{Size}_{[,], [⟨⟩]}` (Proposition 2.21 /
  Proposition B.7, `prop:measure` / `prop:measureapp`, `main.tex:530-546`, `822-847`).
- `altTruthHyp_imp_truthCond`, `truthHyp_imp_truthCond_groupAnn`,
  `truthHyp_imp_truthCond_pubAnn_groupAnn`, `truthHyp_imp_truthCond_coalAnn`,
  `truthHyp_imp_truthCond_pubAnn_coalAnn`: inductive step of the Truth Lemma
  (Proposition 2.24, `prop::ph`, `main.tex:564-583`), plus `not_lt_pubAnn_pubAnn_counterexample`.
- `truth_lemma`: `φ ∈ x ↔ (M^C, x) ⊨ φ` for all maximal consistent theories `x`
  (Proposition 2.25, `prop::truth`, `main.tex:587-590`).
- `completeness`, `isComplete_corgal`, `provable_iff_valid`: completeness and soundness-completeness
  characterization of `CoRGAL` (Proposition 2.26, `prop::completeness`, `main.tex:594-602`).
-/

public section

namespace Papers.arxiv_1810_02769

universe u v

section Theories

variable {A : Type u} {P : Type v} [Fintype A] [DecidableEq A] [Nonempty P]

/-- A set of formulas `x` is a `CoRGAL` theory iff it contains all theorems of `CoRGAL` and is
closed under modus ponens `(R0)` and the infinitary rules `(R5)` and `(R6)`
(Definition 2.16, `def:theory`, `main.tex:444-447`). -/
structure IsTheory (x : Set (Formula A P)) : Prop where
  /-- Contains all theorems of `CoRGAL`. -/
  contains_corgal : ∀ {φ : Formula A P}, Provable φ → φ ∈ x
  /-- Closed under modus ponens `(R0)`. -/
  closed_r0 : ∀ {φ ψ : Formula A P}, φ ∈ x → Formula.imp φ ψ ∈ x → ψ ∈ x
  /-- Closed under infinitary rule `(R5)`. -/
  closed_r5 : ∀ (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P),
    (∀ ψ, Formula.IsGroupAnnouncement G ψ →
      η.subst (.and χ (.pubAnn (.and ψ χ) φ)) ∈ x) →
    η.subst (.groupAnn G χ φ) ∈ x
  /-- Closed under infinitary rule `(R6)`. -/
  closed_r6 : ∀ (η : NecessityForm A P) (G : Finset A) (φ : Formula A P),
    (∀ ψ, Formula.IsGroupAnnouncement G ψ →
      η.subst (.groupAnnDual (Finset.univ \ G) ψ φ) ∈ x) →
    η.subst (.coalAnn G φ) ∈ x

/-- Consistency of a set of formulas: `⊥ ∉ x` (Definition 2.16, `main.tex:446`). -/
@[expose] def IsConsistent (x : Set (Formula A P)) : Prop :=
  Formula.bot ∉ x

/-- Maximality of a set of formulas: for every `φ`, either `φ ∈ x` or `¬φ ∈ x`
(Definition 2.16, `main.tex:446`). -/
@[expose] def IsMaximal (x : Set (Formula A P)) : Prop :=
  ∀ φ : Formula A P, φ ∈ x ∨ Formula.neg φ ∈ x

/-- A maximal consistent theory (Definition 2.16, `main.tex:444-447`). -/
@[expose] def IsMaximalConsistentTheory (x : Set (Formula A P)) : Prop :=
  IsTheory x ∧ IsConsistent x ∧ IsMaximal x

/-- The set of theorems of `CoRGAL` forms a theory. -/
theorem corgalTheory : IsTheory {φ : Formula A P | Provable φ} where
  contains_corgal h := h
  closed_r0 h₁ h₂ := Provable.r0 h₁ h₂
  closed_r5 η G χ φ h := Provable.r5 η G χ φ h
  closed_r6 η G φ h := Provable.r6 η G φ h

/-- The set of theorems of `CoRGAL` is consistent. -/
theorem corgalTheory_consistent : IsConsistent {φ : Formula A P | Provable φ} :=
  consistent_corgal

/-- Theory extension `x + φ := {ψ | φ → ψ ∈ x}` (Proposition 2.17, `prop::mct`,
`main.tex:453`). -/
@[expose] def addFormula (x : Set (Formula A P)) (φ : Formula A P) : Set (Formula A P) :=
  {ψ | Formula.imp φ ψ ∈ x}

/-- Epistemic projection `K_a x := {φ | K_a φ ∈ x}` (Proposition 2.17, `prop::mct`,
`main.tex:453`). -/
@[expose] def knowTheory (a : A) (x : Set (Formula A P)) : Set (Formula A P) :=
  {φ | Formula.know a φ ∈ x}

/-- Public announcement projection `[φ] x := {ψ | [φ] ψ ∈ x}` (Proposition 2.17, `prop::mct`,
`main.tex:453`). -/
@[expose] def pubAnnTheory (φ : Formula A P) (x : Set (Formula A P)) : Set (Formula A P) :=
  {ψ | Formula.pubAnn φ ψ ∈ x}

/-- If `x` is a theory, then `x + φ` is a theory (Proposition 2.17 / Proposition B.5,
`prop::mct` / `prop::mctapp`, `main.tex:451-458`, `785-792`). -/
theorem IsTheory.addFormula_isTheory {x : Set (Formula A P)} (hx : IsTheory x) (φ : Formula A P) :
    IsTheory (addFormula x φ) where
  contains_corgal hψ := hx.contains_corgal (provable_imp_of_provable φ hψ)
  closed_r0 {ψ χ} h₁ h₂ := by
    have htaut : Provable (.imp (.imp φ ψ) (.imp (.imp φ (.imp ψ χ)) (.imp φ χ))) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp]
        cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;>
          cases Formula.propEval v χ <;> rfl
    exact hx.closed_r0 h₂ (hx.closed_r0 h₁ (hx.contains_corgal htaut))
  closed_r5 η G χ τ h := by
    have h' := hx.closed_r5 (.imp φ η) G χ τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_imp]
      exact h ψ hψ
    rw [NecessityForm.subst_imp] at h'
    exact h'
  closed_r6 η G τ h := by
    have h' := hx.closed_r6 (.imp φ η) G τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_imp]
      exact h ψ hψ
    rw [NecessityForm.subst_imp] at h'
    exact h'

/-- If `x` is a theory, then `K_a x` is a theory (Proposition 2.17 / Proposition B.5,
`prop::mct` / `prop::mctapp`, `main.tex:451-458`, `793-800`). -/
theorem IsTheory.knowTheory_isTheory {x : Set (Formula A P)} (hx : IsTheory x) (a : A) :
    IsTheory (knowTheory a x) where
  contains_corgal hψ := hx.contains_corgal (Provable.r1 a hψ)
  closed_r0 {ψ χ} h₁ h₂ :=
    hx.closed_r0 h₁ (hx.closed_r0 h₂ (hx.contains_corgal (Provable.a1 a ψ χ)))
  closed_r5 η G χ τ h := by
    have h' := hx.closed_r5 (.know a η) G χ τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_know]
      exact h ψ hψ
    rw [NecessityForm.subst_know] at h'
    exact h'
  closed_r6 η G τ h := by
    have h' := hx.closed_r6 (.know a η) G τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_know]
      exact h ψ hψ
    rw [NecessityForm.subst_know] at h'
    exact h'

/-- If `x` is a theory, then `[φ] x` is a theory (Proposition 2.17 / Proposition B.5,
`prop::mct` / `prop::mctapp`, `main.tex:451-458`, `801-808`). -/
theorem IsTheory.pubAnnTheory_isTheory {x : Set (Formula A P)} (hx : IsTheory x)
    (φ : Formula A P) :
    IsTheory (pubAnnTheory φ x) where
  contains_corgal hψ := hx.contains_corgal (Provable.r2 φ hψ)
  closed_r0 {ψ χ} h₁ h₂ :=
    hx.closed_r0 h₁ (hx.closed_r0 h₂ (hx.contains_corgal (provable_pubAnn_k φ ψ χ)))
  closed_r5 η G χ τ h := by
    have h' := hx.closed_r5 (.pubAnn φ η) G χ τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_pubAnn]
      exact h ψ hψ
    rw [NecessityForm.subst_pubAnn] at h'
    exact h'
  closed_r6 η G τ h := by
    have h' := hx.closed_r6 (.pubAnn φ η) G τ fun ψ hψ ↦ by
      rw [NecessityForm.subst_pubAnn]
      exact h ψ hψ
    rw [NecessityForm.subst_pubAnn] at h'
    exact h'

/-- Every theory `x` is contained in `x + φ`. -/
theorem IsTheory.subset_addFormula {x : Set (Formula A P)} (hx : IsTheory x) (φ : Formula A P) :
    x ⊆ addFormula x φ := by
  intro ψ hψ
  have htaut : Provable (.imp ψ (.imp φ ψ)) :=
    Provable.a0 fun v ↦ by
      simp only [Formula.propEval_imp]
      cases Formula.propEval v ψ <;> cases Formula.propEval v φ <;> rfl
  exact hx.closed_r0 hψ (hx.contains_corgal htaut)

/-- `φ` always belongs to `x + φ` for any theory `x`. -/
theorem IsTheory.mem_addFormula_self {x : Set (Formula A P)} (hx : IsTheory x) (φ : Formula A P) :
    φ ∈ addFormula x φ :=
  hx.contains_corgal (provable_imp_refl φ)

/-- For any theory `x`, `x + φ` is consistent iff `¬φ ∉ x`. -/
theorem IsTheory.addFormula_consistent_iff {x : Set (Formula A P)} (hx : IsTheory x)
    (φ : Formula A P) :
    IsConsistent (addFormula x φ) ↔ Formula.neg φ ∉ x := by
  constructor
  · intro hcons hneg
    apply hcons
    have htaut : Provable (.imp (.neg φ) (.imp φ Formula.bot)) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
        cases Formula.propEval v φ <;> rfl
    exact hx.closed_r0 hneg (hx.contains_corgal htaut)
  · intro hnotneg hbot
    apply hnotneg
    have htaut : Provable (.imp (.imp φ Formula.bot) (.neg φ)) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
        cases Formula.propEval v φ <;> rfl
    exact hx.closed_r0 hbot (hx.contains_corgal htaut)

/-- For any theory `x`, if `φ ∉ x`, then `x + ¬φ` is consistent. -/
theorem IsTheory.addFormula_neg_consistent {x : Set (Formula A P)} (hx : IsTheory x)
    {φ : Formula A P} (hnotmem : φ ∉ x) :
    IsConsistent (addFormula x (.neg φ)) := by
  rw [hx.addFormula_consistent_iff]
  intro hnn
  apply hnotmem
  have htaut : Provable (.imp (.neg (.neg φ)) φ) :=
    Provable.a0 fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg]
      cases Formula.propEval v φ <;> rfl
  exact hx.closed_r0 hnn (hx.contains_corgal htaut)

/-- `CoRGAL + φ` is consistent iff `¬φ ∉ CoRGAL` (Proposition 2.18 / Proposition B.6,
`prop::consistency` / `prop::consistencyapp`, `main.tex:460-467`, `810-820`). -/
theorem corgal_addFormula_consistent_iff (φ : Formula A P) :
    IsConsistent (addFormula {ψ : Formula A P | Provable ψ} φ) ↔ ¬ Provable (.neg φ) :=
  corgalTheory.addFormula_consistent_iff φ

/-- In a maximal consistent theory `x`, `¬φ ∈ x ↔ φ ∉ x`. -/
theorem IsMaximalConsistentTheory.neg_mem_iff {x : Set (Formula A P)}
    (hx : IsMaximalConsistentTheory x) (φ : Formula A P) :
    Formula.neg φ ∈ x ↔ φ ∉ x := by
  constructor
  · intro hneg hpos
    apply hx.2.1
    have htaut : Provable (.imp φ (.imp (.neg φ) Formula.bot)) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
        cases Formula.propEval v φ <;> rfl
    exact hx.1.closed_r0 hneg (hx.1.closed_r0 hpos (hx.1.contains_corgal htaut))
  · intro hnotpos
    rcases hx.2.2 φ with hpos | hneg
    · exact False.elim (hnotpos hpos)
    · exact hneg

/-- In a maximal consistent theory `x`, `φ ∧ ψ ∈ x ↔ φ ∈ x ∧ ψ ∈ x`. -/
theorem IsMaximalConsistentTheory.and_mem_iff {x : Set (Formula A P)}
    (hx : IsMaximalConsistentTheory x) (φ ψ : Formula A P) :
    Formula.and φ ψ ∈ x ↔ φ ∈ x ∧ ψ ∈ x := by
  constructor
  · intro hand
    have hl : Provable (.imp (.and φ ψ) φ) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]
        cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl
    have hr : Provable (.imp (.and φ ψ) ψ) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]
        cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl
    exact ⟨hx.1.closed_r0 hand (hx.1.contains_corgal hl),
      hx.1.closed_r0 hand (hx.1.contains_corgal hr)⟩
  · rintro ⟨hφ, hψ⟩
    have hi : Provable (.imp φ (.imp ψ (.and φ ψ))) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]
        cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl
    exact hx.1.closed_r0 hψ (hx.1.closed_r0 hφ (hx.1.contains_corgal hi))

/-- In a maximal consistent theory `x`, `(φ → ψ) ∈ x ↔ (φ ∈ x → ψ ∈ x)`. -/
theorem IsMaximalConsistentTheory.imp_mem_iff {x : Set (Formula A P)}
    (hx : IsMaximalConsistentTheory x) (φ ψ : Formula A P) :
    Formula.imp φ ψ ∈ x ↔ (φ ∈ x → ψ ∈ x) := by
  constructor
  · intro himp hφ
    exact hx.1.closed_r0 hφ himp
  · intro h
    rcases hx.2.2 φ with hφ | hneg
    · exact hx.1.subset_addFormula φ (h hφ)
    · have htaut : Provable (.imp (.neg φ) (.imp φ ψ)) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg]
          cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl
      exact hx.1.closed_r0 hneg (hx.1.contains_corgal htaut)

/-- In a maximal consistent theory `x`, `(φ ↔ ψ) ∈ x ↔ (φ ∈ x ↔ ψ ∈ x)`. -/
theorem IsMaximalConsistentTheory.iff_mem_iff {x : Set (Formula A P)}
    (hx : IsMaximalConsistentTheory x) (φ ψ : Formula A P) :
    Formula.iff φ ψ ∈ x ↔ (φ ∈ x ↔ ψ ∈ x) := by
  rw [Formula.iff_eq, hx.and_mem_iff, hx.imp_mem_iff, hx.imp_mem_iff]
  exact iff_def.symm

end Theories

section Lindenbaum

variable {A : Type u} {P : Type v}

private inductive LindenbaumTask (A : Type u) (P : Type v) : Type (max u v)
  | decide (φ : Formula A P)
  | witnessR5 (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P)
  | witnessR6 (η : NecessityForm A P) (G : Finset A) (φ : Formula A P)

private def lindenbaumTaskEncode :
    LindenbaumTask A P →
      Formula A P ⊕
        (NecessityForm A P × Finset A × Formula A P × Formula A P) ⊕
        (NecessityForm A P × Finset A × Formula A P)
  | .decide φ => .inl φ
  | .witnessR5 η G χ φ => .inr (.inl (η, G, χ, φ))
  | .witnessR6 η G φ => .inr (.inr (η, G, φ))

private theorem lindenbaumTaskEncode_injective :
    Function.Injective (lindenbaumTaskEncode (A := A) (P := P)) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;>
    simp only [lindenbaumTaskEncode, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
  · exact congrArg LindenbaumTask.decide h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem countable_lindenbaumTask [Finite A] [Countable P] :
    Countable (LindenbaumTask A P) := by
  let _ : Fintype A := Fintype.ofFinite A
  exact lindenbaumTaskEncode_injective.countable

variable [Fintype A] [DecidableEq A] [Nonempty P]

private noncomputable def lindenbaumStep (t : LindenbaumTask A P)
    (s : {y : Set (Formula A P) // IsTheory y ∧ IsConsistent y}) :
    {y : Set (Formula A P) // IsTheory y ∧ IsConsistent y} := by
  classical
  match t with
  | .decide φ =>
      exact if h : IsConsistent (addFormula s.1 φ) then
        ⟨addFormula s.1 φ, s.2.1.addFormula_isTheory φ, h⟩
      else s
  | .witnessR5 η G χ φ =>
      exact if h : IsConsistent (addFormula s.1 (η.subst (.groupAnn G χ φ))) then
        ⟨addFormula s.1 (η.subst (.groupAnn G χ φ)), s.2.1.addFormula_isTheory _, h⟩
      else
        have hnotmem : η.subst (.groupAnn G χ φ) ∉ s.1 := by
          intro hmem
          have hneg : Formula.neg (η.subst (.groupAnn G χ φ)) ∈ s.1 := by
            by_contra hnn
            exact h ((s.2.1.addFormula_consistent_iff _).mpr hnn)
          apply s.2.2
          have htaut :
              Provable (.imp (η.subst (.groupAnn G χ φ))
                (.imp (.neg (η.subst (.groupAnn G χ φ))) Formula.bot)) :=
            Provable.a0 fun v ↦ by
              simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
              cases Formula.propEval v (η.subst (.groupAnn G χ φ)) <;> rfl
          exact s.2.1.closed_r0 hneg (s.2.1.closed_r0 hmem (s.2.1.contains_corgal htaut))
        have hex : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
            η.subst (.and χ (.pubAnn (.and ψ χ) φ)) ∉ s.1 := by
          by_contra hall
          push Not at hall
          exact hnotmem (s.2.1.closed_r5 η G χ φ hall)
        let ψ := Classical.choose hex
        have hψ := Classical.choose_spec hex
        ⟨addFormula s.1 (.neg (η.subst (.and χ (.pubAnn (.and ψ χ) φ)))),
          s.2.1.addFormula_isTheory _, s.2.1.addFormula_neg_consistent hψ.2⟩
  | .witnessR6 η G φ =>
      exact if h : IsConsistent (addFormula s.1 (η.subst (.coalAnn G φ))) then
        ⟨addFormula s.1 (η.subst (.coalAnn G φ)), s.2.1.addFormula_isTheory _, h⟩
      else
        have hnotmem : η.subst (.coalAnn G φ) ∉ s.1 := by
          intro hmem
          have hneg : Formula.neg (η.subst (.coalAnn G φ)) ∈ s.1 := by
            by_contra hnn
            exact h ((s.2.1.addFormula_consistent_iff _).mpr hnn)
          apply s.2.2
          have htaut :
              Provable (.imp (η.subst (.coalAnn G φ))
                (.imp (.neg (η.subst (.coalAnn G φ))) Formula.bot)) :=
            Provable.a0 fun v ↦ by
              simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
              cases Formula.propEval v (η.subst (.coalAnn G φ)) <;> rfl
          exact s.2.1.closed_r0 hneg (s.2.1.closed_r0 hmem (s.2.1.contains_corgal htaut))
        have hex : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
            η.subst (.groupAnnDual (Finset.univ \ G) ψ φ) ∉ s.1 := by
          by_contra hall
          push Not at hall
          exact hnotmem (s.2.1.closed_r6 η G φ hall)
        let ψ := Classical.choose hex
        have hψ := Classical.choose_spec hex
        ⟨addFormula s.1 (.neg (η.subst (.groupAnnDual (Finset.univ \ G) ψ φ))),
          s.2.1.addFormula_isTheory _, s.2.1.addFormula_neg_consistent hψ.2⟩

private theorem subset_lindenbaumStep (t : LindenbaumTask A P)
    (s : {y : Set (Formula A P) // IsTheory y ∧ IsConsistent y}) :
    s.1 ⊆ (lindenbaumStep t s).1 := by
  cases t with
  | decide φ =>
      simp only [lindenbaumStep]
      split_ifs
      · exact s.2.1.subset_addFormula φ
      · exact Set.Subset.rfl
  | witnessR5 η G χ φ =>
      simp only [lindenbaumStep]
      split_ifs
      · exact s.2.1.subset_addFormula _
      · exact s.2.1.subset_addFormula _
  | witnessR6 η G φ =>
      simp only [lindenbaumStep]
      split_ifs
      · exact s.2.1.subset_addFormula _
      · exact s.2.1.subset_addFormula _

/-- Lindenbaum Lemma: every consistent `CoRGAL` theory `x` extends to a maximal consistent
theory `y` (Lemma 2.19, `prop:lindenbaum`, `main.tex:471-496`). -/
theorem lindenbaum [Countable P] {x : Set (Formula A P)}
    (hx : IsTheory x) (hcons : IsConsistent x) :
    ∃ y : Set (Formula A P), x ⊆ y ∧ IsMaximalConsistentTheory y := by
  have : Countable (LindenbaumTask A P) := countable_lindenbaumTask
  have : Nonempty (LindenbaumTask A P) := ⟨.decide Formula.bot⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (LindenbaumTask A P)
  let chain : ℕ → {y : Set (Formula A P) // IsTheory y ∧ IsConsistent y} :=
    Nat.rec ⟨x, hx, hcons⟩ (fun n s ↦ lindenbaumStep (enum n) s)
  have hmono : ∀ {m n : ℕ}, m ≤ n → (chain m).1 ⊆ (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (subset_lindenbaumStep (enum k) (chain k))
  let y : Set (Formula A P) := ⋃ n, (chain n).1
  have hsub : x ⊆ y := fun φ hφ ↦ Set.mem_iUnion.mpr ⟨0, hφ⟩
  have hcons_y : IsConsistent y := by
    intro hbot
    rcases Set.mem_iUnion.mp hbot with ⟨n, hn⟩
    exact (chain n).2.2 hn
  have hclosed_r0 : ∀ {φ ψ : Formula A P}, φ ∈ y → Formula.imp φ ψ ∈ y → ψ ∈ y := by
    intro φ ψ hφ himp
    rcases Set.mem_iUnion.mp hφ with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp himp with ⟨n₂, hn₂⟩
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (chain (max n₁ n₂)).2.1.closed_r0
      (hmono (Nat.le_max_left n₁ n₂) hn₁)
      (hmono (Nat.le_max_right n₁ n₂) hn₂)
  have hcontra : ∀ {φ : Formula A P}, φ ∈ y → Formula.neg φ ∈ y → False := by
    intro φ hpos hneg
    apply hcons_y
    have htaut : Provable (.imp φ (.imp (.neg φ) Formula.bot)) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
        cases Formula.propEval v φ <;> rfl
    exact hclosed_r0 hneg (hclosed_r0 hpos (hsub (hx.contains_corgal htaut)))
  have hmax_y : IsMaximal y := by
    intro φ
    obtain ⟨n, hn⟩ := henum (.decide φ)
    have hstep : (chain (n + 1)).1 = (lindenbaumStep (.decide φ) (chain n)).1 := by
      change (lindenbaumStep (enum n) (chain n)).1 = _
      rw [hn]
    by_cases hc : IsConsistent (addFormula (chain n).1 φ)
    · left
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [hstep]
      simp only [lindenbaumStep, hc, ↓reduceDIte]
      exact (chain n).2.1.mem_addFormula_self φ
    · right
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      by_contra hnotneg
      exact hc (((chain n).2.1.addFormula_consistent_iff φ).mpr hnotneg)
  have hclosed_r5 : ∀ (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P),
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        η.subst (.and χ (.pubAnn (.and ψ χ) φ)) ∈ y) →
      η.subst (.groupAnn G χ φ) ∈ y := by
    intro η G χ φ hall
    obtain ⟨n, hn⟩ := henum (.witnessR5 η G χ φ)
    have hstep : (chain (n + 1)).1 = (lindenbaumStep (.witnessR5 η G χ φ) (chain n)).1 := by
      change (lindenbaumStep (enum n) (chain n)).1 = _
      rw [hn]
    by_cases hc : IsConsistent (addFormula (chain n).1 (η.subst (.groupAnn G χ φ)))
    · refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [hstep]
      simp only [lindenbaumStep, hc, ↓reduceDIte]
      exact (chain n).2.1.mem_addFormula_self _
    · exfalso
      have hmem : ∀ h : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
          η.subst (.and χ (.pubAnn (.and ψ χ) φ)) ∉ (chain n).1,
          Formula.neg (η.subst (.and χ (.pubAnn (.and (Classical.choose h) χ) φ))) ∈
            (chain (n + 1)).1 := by
        intro hex
        rw [hstep]
        simp only [lindenbaumStep, hc, ↓reduceDIte]
        exact (chain n).2.1.mem_addFormula_self _
      have hex : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
          η.subst (.and χ (.pubAnn (.and ψ χ) φ)) ∉ (chain n).1 := by
        by_contra hnone
        push Not at hnone
        have hmem_n : η.subst (.groupAnn G χ φ) ∈ (chain n).1 :=
          (chain n).2.1.closed_r5 η G χ φ hnone
        have hneg_n : Formula.neg (η.subst (.groupAnn G χ φ)) ∈ (chain n).1 := by
          by_contra hnn
          exact hc (((chain n).2.1.addFormula_consistent_iff _).mpr hnn)
        exact hcontra (Set.mem_iUnion.mpr ⟨n, hmem_n⟩) (Set.mem_iUnion.mpr ⟨n, hneg_n⟩)
      have hψ := Classical.choose_spec hex
      exact hcontra (hall _ hψ.1) (Set.mem_iUnion.mpr ⟨n + 1, hmem hex⟩)
  have hclosed_r6 : ∀ (η : NecessityForm A P) (G : Finset A) (φ : Formula A P),
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        η.subst (.groupAnnDual (Finset.univ \ G) ψ φ) ∈ y) →
      η.subst (.coalAnn G φ) ∈ y := by
    intro η G φ hall
    obtain ⟨n, hn⟩ := henum (.witnessR6 η G φ)
    have hstep : (chain (n + 1)).1 = (lindenbaumStep (.witnessR6 η G φ) (chain n)).1 := by
      change (lindenbaumStep (enum n) (chain n)).1 = _
      rw [hn]
    by_cases hc : IsConsistent (addFormula (chain n).1 (η.subst (.coalAnn G φ)))
    · refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [hstep]
      simp only [lindenbaumStep, hc, ↓reduceDIte]
      exact (chain n).2.1.mem_addFormula_self _
    · exfalso
      have hmem : ∀ h : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
          η.subst (.groupAnnDual (Finset.univ \ G) ψ φ) ∉ (chain n).1,
          Formula.neg (η.subst (.groupAnnDual (Finset.univ \ G) (Classical.choose h) φ)) ∈
            (chain (n + 1)).1 := by
        intro hex
        rw [hstep]
        simp only [lindenbaumStep, hc, ↓reduceDIte]
        exact (chain n).2.1.mem_addFormula_self _
      have hex : ∃ ψ, Formula.IsGroupAnnouncement G ψ ∧
          η.subst (.groupAnnDual (Finset.univ \ G) ψ φ) ∉ (chain n).1 := by
        by_contra hnone
        push Not at hnone
        have hmem_n : η.subst (.coalAnn G φ) ∈ (chain n).1 :=
          (chain n).2.1.closed_r6 η G φ hnone
        have hneg_n : Formula.neg (η.subst (.coalAnn G φ)) ∈ (chain n).1 := by
          by_contra hnn
          exact hc (((chain n).2.1.addFormula_consistent_iff _).mpr hnn)
        exact hcontra (Set.mem_iUnion.mpr ⟨n, hmem_n⟩) (Set.mem_iUnion.mpr ⟨n, hneg_n⟩)
      have hψ := Classical.choose_spec hex
      exact hcontra (hall _ hψ.1) (Set.mem_iUnion.mpr ⟨n + 1, hmem hex⟩)
  exact ⟨y, hsub,
    ⟨fun h ↦ hsub (hx.contains_corgal h), hclosed_r0, hclosed_r5, hclosed_r6⟩,
    hcons_y, hmax_y⟩

end Lindenbaum

section ComplexityMeasure

variable {A : Type u} {P : Type v}

/-- Proposition 2.21(1) / Proposition B.7(1) (`prop:measure` / `prop:measureapp`,
`main.tex:534`, `826`, `839`): `χ ∧ [ψ_G ∧ χ] φ <^{Size}_{[,], [⟨⟩]} [G, χ] φ`. -/
theorem measure_groupAnn [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (χ φ : Formula A P) :
    (Formula.and χ (.pubAnn (.and ψ χ) φ)).LT (.groupAnn G χ φ) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  have hψg : ψ.groupDepth = 0 := hψ.isEL.groupDepth_eq_zero
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · simp only [Formula.coalDepth_and, Formula.coalDepth_pubAnn, Formula.coalDepth_groupAnn, hψc]
    omega
  · simp only [Formula.groupDepth_and, Formula.groupDepth_pubAnn, Formula.groupDepth_groupAnn, hψg]
    omega

/-- Proposition 2.21(2) / Proposition B.7(2) (`prop:measure` / `prop:measureapp`,
`main.tex:536`, `828`, `841`): `[τ](χ ∧ [ψ_G ∧ χ] φ) <^{Size}_{[,], [⟨⟩]} [τ][G, χ] φ`. -/
theorem measure_pubAnn_groupAnn [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (τ χ φ : Formula A P) :
    (Formula.pubAnn τ (.and χ (.pubAnn (.and ψ χ) φ))).LT (.pubAnn τ (.groupAnn G χ φ)) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  have hψg : ψ.groupDepth = 0 := hψ.isEL.groupDepth_eq_zero
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · simp only [Formula.coalDepth_pubAnn, Formula.coalDepth_and, Formula.coalDepth_groupAnn, hψc]
    omega
  · simp only [Formula.groupDepth_pubAnn, Formula.groupDepth_and, Formula.groupDepth_groupAnn, hψg]
    omega

/-- Proposition 2.21(3) / Proposition B.7(3) (`prop:measure` / `prop:measureapp`,
`main.tex:538`, `830`, `843`): `⟨A \ G, ψ_G⟩ φ <^{Size}_{[,], [⟨⟩]} [⟨G⟩] φ`. -/
theorem measure_coalAnn [Fintype A] [DecidableEq A] [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (φ : Formula A P) :
    (Formula.groupAnnDual (Finset.univ \ G) ψ φ).LT (.coalAnn G φ) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  refine Or.inl ?_
  simp only [Formula.coalDepth_groupAnnDual, Formula.coalDepth_coalAnn, hψc]
  omega

/-- Proposition 2.21(4) / Proposition B.7(4) (`prop:measure` / `prop:measureapp`,
`main.tex:540`, `832`, `845`): `[τ]⟨A \ G, ψ_G⟩ φ <^{Size}_{[,], [⟨⟩]} [τ][⟨G⟩] φ`. -/
theorem measure_pubAnn_coalAnn [Fintype A] [DecidableEq A] [Nonempty P]
    {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (τ φ : Formula A P) :
    (Formula.pubAnn τ (.groupAnnDual (Finset.univ \ G) ψ φ)).LT (.pubAnn τ (.coalAnn G φ)) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  refine Or.inl ?_
  simp only [Formula.coalDepth_pubAnn, Formula.coalDepth_groupAnnDual, Formula.coalDepth_coalAnn,
    hψc]
  omega

private theorem altMeasure_groupAnn [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (χ φ : Formula A P) :
    (Formula.and χ (.pubAnn (.and ψ χ) φ)).AltLT (.groupAnn G χ φ) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  have hψg : ψ.groupDepth = 0 := hψ.isEL.groupDepth_eq_zero
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · simp only [Formula.coalDepth_and, Formula.coalDepth_pubAnn, Formula.coalDepth_groupAnn, hψc]
    omega
  · simp only [Formula.groupDepth_and, Formula.groupDepth_pubAnn, Formula.groupDepth_groupAnn, hψg]
    omega

private theorem altMeasure_pubAnn_groupAnn [Nonempty P] {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (τ χ φ : Formula A P) :
    (Formula.pubAnn τ (.and χ (.pubAnn (.and ψ χ) φ))).AltLT (.pubAnn τ (.groupAnn G χ φ)) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  have hψg : ψ.groupDepth = 0 := hψ.isEL.groupDepth_eq_zero
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · simp only [Formula.coalDepth_pubAnn, Formula.coalDepth_and, Formula.coalDepth_groupAnn, hψc]
    omega
  · simp only [Formula.groupDepth_pubAnn, Formula.groupDepth_and, Formula.groupDepth_groupAnn, hψg]
    omega

private theorem altMeasure_coalAnn [Fintype A] [DecidableEq A] [Nonempty P]
    {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (φ : Formula A P) :
    (Formula.groupAnnDual (Finset.univ \ G) ψ φ).AltLT (.coalAnn G φ) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  refine Or.inl ?_
  simp only [Formula.coalDepth_groupAnnDual, Formula.coalDepth_coalAnn, hψc]
  omega

private theorem altMeasure_pubAnn_coalAnn [Fintype A] [DecidableEq A] [Nonempty P]
    {G : Finset A} {ψ : Formula A P}
    (hψ : Formula.IsGroupAnnouncement G ψ) (τ φ : Formula A P) :
    (Formula.pubAnn τ (.groupAnnDual (Finset.univ \ G) ψ φ)).AltLT
      (.pubAnn τ (.coalAnn G φ)) := by
  have hψc : ψ.coalDepth = 0 := hψ.isEL.coalDepth_eq_zero
  refine Or.inl ?_
  simp only [Formula.coalDepth_pubAnn, Formula.coalDepth_groupAnnDual, Formula.coalDepth_coalAnn,
    hψc]
  omega

private theorem altLT_of_le_depths_lt_size {φ ψ : Formula A P}
    (hc : φ.coalDepth ≤ ψ.coalDepth) (hg : φ.coalDepth = ψ.coalDepth → φ.groupDepth ≤ ψ.groupDepth)
    (hs : φ.coalDepth = ψ.coalDepth → φ.groupDepth = ψ.groupDepth → φ.altSize < ψ.altSize) :
    φ.AltLT ψ := by
  by_cases h1 : φ.coalDepth < ψ.coalDepth
  · exact Or.inl h1
  · have heqc : φ.coalDepth = ψ.coalDepth := by omega
    by_cases h2 : φ.groupDepth < ψ.groupDepth
    · exact Or.inr ⟨heqc, Or.inl h2⟩
    · have hgle := hg heqc
      have heqg : φ.groupDepth = ψ.groupDepth := by omega
      exact Or.inr ⟨heqc, Or.inr ⟨heqg, hs heqc heqg⟩⟩

/-- Witness that the paper's additive `Size(φ ∧ ψ) = Size(φ) + Size(ψ) + 1` (`main.tex:505`)
fails to decrease on the PAL composition reduction `[τ][ψ]χ ↦ [τ ∧ [τ]ψ]χ` when
`Size(τ) ≥ 6 · Size(χ)`. -/
theorem not_lt_pubAnn_pubAnn_counterexample (p : P) :
    let τ : Formula A P := .and (.and (.atom p) (.atom p)) (.and (.atom p) (.atom p))
    ¬ (Formula.pubAnn (.and τ (.pubAnn τ (.atom p))) (.atom p)).LT
        (.pubAnn τ (.pubAnn (.atom p) (.atom p))) := by
  intro τ hlt
  rw [Formula.lt_iff] at hlt
  simp only [τ, Formula.coalDepth_pubAnn, Formula.coalDepth_and, Formula.coalDepth_atom,
    Formula.groupDepth_pubAnn, Formula.groupDepth_and, Formula.groupDepth_atom,
    Formula.size_pubAnn, Formula.size_and, Formula.size_atom] at hlt
  omega

end ComplexityMeasure

/-- State space `W^C` of the canonical model: all maximal consistent `CoRGAL` theories
(Definition 2.22, `main.tex:551`). -/
abbrev CanonicalWorld (A : Type u) (P : Type v) [Fintype A] [DecidableEq A] [Nonempty P] :
    Type (max u v) :=
  {x : Set (Formula A P) // IsMaximalConsistentTheory x}

section CanonicalModelAndCompleteness

variable {A : Type u} {P : Type v} [Fintype A] [DecidableEq A] [Nonempty P] [Countable P]

/-- The canonical epistemic model `M^C = (W^C, ~^C, V^C)` where `x ~^C_a y ↔ K_a x = K_a y` and
`x ∈ V^C(p) ↔ p ∈ x` (Definition 2.22, `main.tex:548-556`). -/
def canonicalModel : EpistemicModel A P (CanonicalWorld A P) where
  nonempty := by
    obtain ⟨y, _, hy⟩ := lindenbaum (A := A) (P := P) corgalTheory corgalTheory_consistent
    exact ⟨⟨y, hy⟩⟩
  rel a x y := knowTheory a x.1 = knowTheory a y.1
  rel_equiv _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  val p := {x | Formula.atom p ∈ x.1}

/-- Existence lemma for the canonical relation `~^C_a`: if `K_a φ ∉ x`, there is a maximal
consistent theory `y` with `x ~^C_a y` and `φ ∉ y`. -/
theorem exists_canonical_rel_not_mem (a : A) (φ : Formula A P) (x : CanonicalWorld A P)
    (hnot : Formula.know a φ ∉ x.1) :
    ∃ y : CanonicalWorld A P, canonicalModel.rel a x y ∧ φ ∉ y.1 := by
  have hth : IsTheory (knowTheory a x.1) := x.2.1.knowTheory_isTheory a
  have hcons : IsConsistent (addFormula (knowTheory a x.1) (.neg φ)) :=
    hth.addFormula_neg_consistent hnot
  obtain ⟨y, hsub, hymct⟩ := lindenbaum (hth.addFormula_isTheory (.neg φ)) hcons
  have hky : knowTheory a x.1 ⊆ y := (hth.subset_addFormula (.neg φ)).trans hsub
  have hrel : knowTheory a x.1 = knowTheory a y := by
    ext ψ
    constructor
    · intro hψ
      have hkψ : Formula.know a (.know a ψ) ∈ x.1 :=
        x.2.1.closed_r0 hψ (x.2.1.contains_corgal (Provable.a3 a ψ))
      exact hky hkψ
    · intro hψ
      by_contra hnotx
      have hneg : Formula.neg (.know a ψ) ∈ x.1 := (x.2.neg_mem_iff _).mpr hnotx
      have hkneg : Formula.know a (.neg (.know a ψ)) ∈ x.1 :=
        x.2.1.closed_r0 hneg (x.2.1.contains_corgal (Provable.a4 a ψ))
      have hnegy : Formula.neg (.know a ψ) ∈ y := hky hkneg
      exact (hymct.neg_mem_iff (.know a ψ)).mp hnegy hψ
  have hnoty : φ ∉ y :=
    (hymct.neg_mem_iff φ).mp (hsub (hth.mem_addFormula_self (.neg φ)))
  exact ⟨⟨y, hymct⟩, hrel, hnoty⟩

/-- Truth Lemma condition `P(φ)`: for all maximal consistent theories `x`,
`φ ∈ x ↔ (M^C, x) ⊨ φ` (Definition 2.23, `main.tex:560`). -/
@[expose] def TruthCond (φ : Formula A P) : Prop :=
  ∀ x : CanonicalWorld A P, φ ∈ x.1 ↔ φ.Satisfies canonicalModel x

/-- Truth Lemma induction hypothesis `H(φ)` under the paper's literal `<^{Size}_{[,], [⟨⟩]}`
(Definition 2.23, `main.tex:561`). -/
@[expose] def TruthHyp (φ : Formula A P) : Prop :=
  ∀ ψ : Formula A P, ψ.LT φ → TruthCond ψ

/-- Truth Lemma induction hypothesis `H'(φ)` under the `max`-size complexity order `AltLT`. -/
@[expose] def AltTruthHyp (φ : Formula A P) : Prop :=
  ∀ ψ : Formula A P, ψ.AltLT φ → TruthCond ψ

/-- Inductive step of the Truth Lemma for `[G, χ] ψ` directly from the paper's literal `H(φ)`
(Proposition 2.24, `prop::ph`, `main.tex:574-575`). -/
theorem truthHyp_imp_truthCond_groupAnn (G : Finset A) (χ ψ : Formula A P)
    (hH : TruthHyp (.groupAnn G χ ψ)) :
    TruthCond (.groupAnn G χ ψ) := by
  intro x
  rw [Formula.satisfies_groupAnn_iff]
  constructor
  · intro hmem
    obtain ⟨ψ₀, hψ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) G
    have hmem_all : ∀ θ, Formula.IsGroupAnnouncement G θ →
        (Formula.and χ (.pubAnn (.and θ χ) ψ)).Satisfies canonicalModel x := by
      intro θ hθ
      have ha10 := x.2.1.closed_r0 hmem (x.2.1.contains_corgal (Provable.a10 G χ ψ θ hθ))
      exact (hH _ (measure_groupAnn hθ χ ψ) x).mp ha10
    exact ⟨((Formula.satisfies_and canonicalModel x _ _).mp (hmem_all ψ₀ hψ₀)).1,
      fun θ hθ ↦ ((Formula.satisfies_and canonicalModel x _ _).mp (hmem_all θ hθ)).2⟩
  · rintro ⟨hχ, hall⟩
    have hmem : ∀ θ, Formula.IsGroupAnnouncement G θ →
        Formula.and χ (.pubAnn (.and θ χ) ψ) ∈ x.1 := fun θ hθ ↦
      (hH _ (measure_groupAnn hθ χ ψ) x).mpr
        ((Formula.satisfies_and canonicalModel x _ _).mpr ⟨hχ, hall θ hθ⟩)
    have hr5 := x.2.1.closed_r5 .hole G χ ψ fun θ hθ ↦ by
      rw [NecessityForm.subst_hole]
      exact hmem θ hθ
    simpa only [NecessityForm.subst_hole] using hr5

/-- Inductive step of the Truth Lemma for `[τ][G, χ] ψ` directly from the paper's literal `H(φ)`
(Proposition 2.24, `prop::ph`, `main.tex:577`). -/
theorem truthHyp_imp_truthCond_pubAnn_groupAnn (τ : Formula A P) (G : Finset A) (χ ψ : Formula A P)
    (hH : TruthHyp (.pubAnn τ (.groupAnn G χ ψ))) :
    TruthCond (.pubAnn τ (.groupAnn G χ ψ)) := by
  intro x
  rw [Formula.satisfies_pubAnn]
  constructor
  · intro hmem hτ
    rw [Formula.satisfies_groupAnn_iff]
    obtain ⟨ψ₀, hψ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) G
    have hall : ∀ θ, Formula.IsGroupAnnouncement G θ →
        (Formula.and χ (.pubAnn (.and θ χ) ψ)).Satisfies
          (Formula.update canonicalModel τ ⟨x, hτ⟩) ⟨x, hτ⟩ := by
      intro θ hθ
      have hmono := necessityForm_mono (.pubAnn τ .hole) (Provable.a10 G χ ψ θ hθ)
      simp only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] at hmono
      have hθmem := x.2.1.closed_r0 hmem (x.2.1.contains_corgal hmono)
      have hθsat := (hH _ (measure_pubAnn_groupAnn hθ τ χ ψ) x).mp hθmem
      exact (Formula.satisfies_pubAnn canonicalModel x τ _).mp hθsat hτ
    exact ⟨((Formula.satisfies_and _ _ _ _).mp (hall ψ₀ hψ₀)).1,
      fun θ hθ ↦ ((Formula.satisfies_and _ _ _ _).mp (hall θ hθ)).2⟩
  · intro hsat
    have hr5 := x.2.1.closed_r5 (.pubAnn τ .hole) G χ ψ fun θ hθ ↦ by
      rw [NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
      refine (hH _ (measure_pubAnn_groupAnn hθ τ χ ψ) x).mpr ?_
      rw [Formula.satisfies_pubAnn]
      intro hτ
      have hgr := (Formula.satisfies_groupAnn_iff _ _ G χ ψ).mp (hsat hτ)
      exact (Formula.satisfies_and _ _ _ _).mpr ⟨hgr.1, hgr.2 θ hθ⟩
    simpa only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] using hr5

/-- Inductive step of the Truth Lemma for `[⟨G⟩] ψ` directly from the paper's literal `H(φ)`
(Proposition 2.24, `prop::ph`, `main.tex:579-580`). -/
theorem truthHyp_imp_truthCond_coalAnn (G : Finset A) (ψ : Formula A P)
    (hH : TruthHyp (.coalAnn G ψ)) :
    TruthCond (.coalAnn G ψ) := by
  intro x
  rw [Formula.satisfies_coalAnn_iff_groupAnnDual]
  constructor
  · intro hmem θ hθ
    have ha11 := x.2.1.closed_r0 hmem (x.2.1.contains_corgal (Provable.a11 G ψ θ hθ))
    exact (hH _ (measure_coalAnn hθ ψ) x).mp ha11
  · intro hall
    have hr6 := x.2.1.closed_r6 .hole G ψ fun θ hθ ↦ by
      rw [NecessityForm.subst_hole]
      exact (hH _ (measure_coalAnn hθ ψ) x).mpr (hall θ hθ)
    simpa only [NecessityForm.subst_hole] using hr6

/-- Inductive step of the Truth Lemma for `[τ][⟨G⟩] ψ` directly from the paper's literal `H(φ)`
(Proposition 2.24, `prop::ph`, `main.tex:582`). -/
theorem truthHyp_imp_truthCond_pubAnn_coalAnn (τ : Formula A P) (G : Finset A) (ψ : Formula A P)
    (hH : TruthHyp (.pubAnn τ (.coalAnn G ψ))) :
    TruthCond (.pubAnn τ (.coalAnn G ψ)) := by
  intro x
  rw [Formula.satisfies_pubAnn]
  constructor
  · intro hmem hτ
    rw [Formula.satisfies_coalAnn_iff_groupAnnDual]
    intro θ hθ
    have hmono := necessityForm_mono (.pubAnn τ .hole) (Provable.a11 G ψ θ hθ)
    simp only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] at hmono
    have hθmem := x.2.1.closed_r0 hmem (x.2.1.contains_corgal hmono)
    have hθsat := (hH _ (measure_pubAnn_coalAnn hθ τ ψ) x).mp hθmem
    exact (Formula.satisfies_pubAnn canonicalModel x τ _).mp hθsat hτ
  · intro hsat
    have hr6 := x.2.1.closed_r6 (.pubAnn τ .hole) G ψ fun θ hθ ↦ by
      rw [NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
      refine (hH _ (measure_pubAnn_coalAnn hθ τ ψ) x).mpr ?_
      rw [Formula.satisfies_pubAnn]
      intro hτ
      exact (Formula.satisfies_coalAnn_iff_groupAnnDual _ _ G ψ).mp (hsat hτ) θ hθ
    simpa only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] using hr6

/-- Full inductive step of the Truth Lemma across all 13 formula shapes under `AltTruthHyp`
(repaired Proposition 2.24, `prop::ph`, `main.tex:564-583`). -/
theorem altTruthHyp_imp_truthCond (φ : Formula A P) (ih : AltTruthHyp φ) : TruthCond φ := by
  intro x
  match φ with
  | .atom p =>
      rw [Formula.satisfies_atom]
      rfl
  | .neg ψ =>
      have hlt : ψ.AltLT (.neg ψ) := altLT_of_le_depths_lt_size
        (by simp) (by simp) (by simp)
      rw [x.2.neg_mem_iff, Formula.satisfies_neg]
      exact not_congr (ih ψ hlt x)
  | .and ψ₁ ψ₂ =>
      have hlt₁ : ψ₁.AltLT (.and ψ₁ ψ₂) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp) (by intro _ _; simp only [Formula.altSize_and]; omega)
      have hlt₂ : ψ₂.AltLT (.and ψ₁ ψ₂) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp) (by intro _ _; simp only [Formula.altSize_and]; omega)
      rw [x.2.and_mem_iff, Formula.satisfies_and]
      exact and_congr (ih ψ₁ hlt₁ x) (ih ψ₂ hlt₂ x)
  | .know a ψ =>
      have hlt : ψ.AltLT (.know a ψ) := altLT_of_le_depths_lt_size
        (by simp) (by simp) (by simp)
      rw [Formula.satisfies_know]
      constructor
      · intro hk y hrel
        have hky : Formula.know a ψ ∈ y.1 := by
          have hmem : ψ ∈ knowTheory a x.1 := hk
          rw [hrel] at hmem
          exact hmem
        have hψy : ψ ∈ y.1 := y.2.1.closed_r0 hky (y.2.1.contains_corgal (Provable.a2 a ψ))
        exact (ih ψ hlt y).mp hψy
      · intro hsat
        by_contra hnot
        obtain ⟨y, hrel, hnoty⟩ := exists_canonical_rel_not_mem a ψ x hnot
        exact hnoty ((ih ψ hlt y).mpr (hsat y hrel))
  | .groupAnn G χ ψ =>
      rw [Formula.satisfies_groupAnn_iff]
      constructor
      · intro hmem
        obtain ⟨ψ₀, hψ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) G
        have hmem_all : ∀ θ, Formula.IsGroupAnnouncement G θ →
            (Formula.and χ (.pubAnn (.and θ χ) ψ)).Satisfies canonicalModel x := by
          intro θ hθ
          have ha10 := x.2.1.closed_r0 hmem (x.2.1.contains_corgal (Provable.a10 G χ ψ θ hθ))
          exact (ih _ (altMeasure_groupAnn hθ χ ψ) x).mp ha10
        exact ⟨((Formula.satisfies_and canonicalModel x _ _).mp (hmem_all ψ₀ hψ₀)).1,
          fun θ hθ ↦ ((Formula.satisfies_and canonicalModel x _ _).mp (hmem_all θ hθ)).2⟩
      · rintro ⟨hχ, hall⟩
        have hmem : ∀ θ, Formula.IsGroupAnnouncement G θ →
            Formula.and χ (.pubAnn (.and θ χ) ψ) ∈ x.1 := fun θ hθ ↦
          (ih _ (altMeasure_groupAnn hθ χ ψ) x).mpr
            ((Formula.satisfies_and canonicalModel x _ _).mpr ⟨hχ, hall θ hθ⟩)
        have hr5 := x.2.1.closed_r5 .hole G χ ψ fun θ hθ ↦ by
          rw [NecessityForm.subst_hole]
          exact hmem θ hθ
        simpa only [NecessityForm.subst_hole] using hr5
  | .coalAnn G ψ =>
      rw [Formula.satisfies_coalAnn_iff_groupAnnDual]
      constructor
      · intro hmem θ hθ
        have ha11 := x.2.1.closed_r0 hmem (x.2.1.contains_corgal (Provable.a11 G ψ θ hθ))
        exact (ih _ (altMeasure_coalAnn hθ ψ) x).mp ha11
      · intro hall
        have hr6 := x.2.1.closed_r6 .hole G ψ fun θ hθ ↦ by
          rw [NecessityForm.subst_hole]
          exact (ih _ (altMeasure_coalAnn hθ ψ) x).mpr (hall θ hθ)
        simpa only [NecessityForm.subst_hole] using hr6
  | .pubAnn τ (.atom p) =>
      have hltτ : τ.AltLT (.pubAnn τ (.atom p)) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp) (by intro _ _; simp)
      have hltp : (Formula.atom p).AltLT (.pubAnn τ (.atom p)) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp)
        (by
          intro _ _
          have h1 := Formula.one_le_altSize τ
          simp only [Formula.altSize_atom, Formula.altSize_pubAnn]
          omega)
      have ha5 := (x.2.iff_mem_iff _ _).mp (x.2.1.contains_corgal (Provable.a5 τ p))
      have hv5 := (Formula.satisfies_iff canonicalModel x _ _).mp
        (valid_a5 τ p _ canonicalModel x)
      rw [ha5, x.2.imp_mem_iff, hv5, Formula.satisfies_imp]
      exact imp_congr (ih τ hltτ x) (ih (.atom p) hltp x)
  | .pubAnn τ (.neg ψ) =>
      have hltτ : τ.AltLT (.pubAnn τ (.neg ψ)) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp)
        (by
          intro _ _
          have h1 := Formula.one_le_altSize ψ
          simp only [Formula.altSize_pubAnn, Formula.altSize_neg]
          omega)
      have hltψ : (Formula.pubAnn τ ψ).AltLT (.pubAnn τ (.neg ψ)) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp)
        (by
          intro _ _
          simp only [Formula.altSize_pubAnn, Formula.altSize_neg]
          omega)
      have ha6 := (x.2.iff_mem_iff _ _).mp (x.2.1.contains_corgal (Provable.a6 τ ψ))
      have hv6 := (Formula.satisfies_iff canonicalModel x _ _).mp
        (valid_a6 τ ψ _ canonicalModel x)
      rw [ha6, x.2.imp_mem_iff, x.2.neg_mem_iff, hv6, Formula.satisfies_imp, Formula.satisfies_neg]
      exact imp_congr (ih τ hltτ x) (not_congr (ih (.pubAnn τ ψ) hltψ x))
  | .pubAnn τ (.and ψ₁ ψ₂) =>
      have hlt₁ : (Formula.pubAnn τ ψ₁).AltLT (.pubAnn τ (.and ψ₁ ψ₂)) :=
        altLT_of_le_depths_lt_size
          (by simp) (by intro _; simp)
          (by
            intro _ _
            simp only [Formula.altSize_pubAnn, Formula.altSize_and]
            omega)
      have hlt₂ : (Formula.pubAnn τ ψ₂).AltLT (.pubAnn τ (.and ψ₁ ψ₂)) :=
        altLT_of_le_depths_lt_size
          (by simp) (by intro _; simp)
          (by
            intro _ _
            simp only [Formula.altSize_pubAnn, Formula.altSize_and]
            omega)
      have ha7 := (x.2.iff_mem_iff _ _).mp (x.2.1.contains_corgal (Provable.a7 τ ψ₁ ψ₂))
      have hv7 := (Formula.satisfies_iff canonicalModel x _ _).mp
        (valid_a7 τ ψ₁ ψ₂ _ canonicalModel x)
      rw [ha7, x.2.and_mem_iff, hv7, Formula.satisfies_and]
      exact and_congr (ih (.pubAnn τ ψ₁) hlt₁ x) (ih (.pubAnn τ ψ₂) hlt₂ x)
  | .pubAnn τ (.know a ψ) =>
      have hltτ : τ.AltLT (.pubAnn τ (.know a ψ)) := altLT_of_le_depths_lt_size
        (by simp) (by intro _; simp)
        (by
          intro _ _
          have h1 := Formula.one_le_altSize ψ
          simp only [Formula.altSize_pubAnn, Formula.altSize_know]
          omega)
      have hltk : (Formula.know a (.pubAnn τ ψ)).AltLT (.pubAnn τ (.know a ψ)) :=
        altLT_of_le_depths_lt_size
          (by simp) (by intro _; simp)
          (by
            intro _ _
            simp only [Formula.altSize_pubAnn, Formula.altSize_know]
            omega)
      have ha8 := (x.2.iff_mem_iff _ _).mp (x.2.1.contains_corgal (Provable.a8 τ a ψ))
      have hv8 := (Formula.satisfies_iff canonicalModel x _ _).mp
        (valid_a8 τ a ψ _ canonicalModel x)
      rw [ha8, x.2.imp_mem_iff, hv8, Formula.satisfies_imp]
      exact imp_congr (ih τ hltτ x) (ih (.know a (.pubAnn τ ψ)) hltk x)
  | .pubAnn τ (.pubAnn ψ χ) =>
      have hlt : (Formula.pubAnn (.and τ (.pubAnn τ ψ)) χ).AltLT (.pubAnn τ (.pubAnn ψ χ)) :=
        altLT_of_le_depths_lt_size
          (by simp only [Formula.coalDepth_pubAnn, Formula.coalDepth_and]; omega)
          (by intro _; simp only [Formula.groupDepth_pubAnn, Formula.groupDepth_and]; omega)
          (by
            intro _ _
            have hχ := Formula.one_le_altSize χ
            simp only [Formula.altSize_pubAnn, Formula.altSize_and]
            omega)
      have ha9 := (x.2.iff_mem_iff _ _).mp (x.2.1.contains_corgal (Provable.a9 τ ψ χ))
      have hv9 := (Formula.satisfies_iff canonicalModel x _ _).mp
        (valid_a9 τ ψ χ _ canonicalModel x)
      rw [ha9, hv9]
      exact ih (.pubAnn (.and τ (.pubAnn τ ψ)) χ) hlt x
  | .pubAnn τ (.groupAnn G χ ψ) =>
      rw [Formula.satisfies_pubAnn]
      constructor
      · intro hmem hτ
        rw [Formula.satisfies_groupAnn_iff]
        obtain ⟨ψ₀, hψ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) G
        have hall : ∀ θ, Formula.IsGroupAnnouncement G θ →
            (Formula.and χ (.pubAnn (.and θ χ) ψ)).Satisfies
              (Formula.update canonicalModel τ ⟨x, hτ⟩) ⟨x, hτ⟩ := by
          intro θ hθ
          have hmono := necessityForm_mono (.pubAnn τ .hole) (Provable.a10 G χ ψ θ hθ)
          simp only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] at hmono
          have hθmem := x.2.1.closed_r0 hmem (x.2.1.contains_corgal hmono)
          have hθsat := (ih _ (altMeasure_pubAnn_groupAnn hθ τ χ ψ) x).mp hθmem
          exact (Formula.satisfies_pubAnn canonicalModel x τ _).mp hθsat hτ
        exact ⟨((Formula.satisfies_and _ _ _ _).mp (hall ψ₀ hψ₀)).1,
          fun θ hθ ↦ ((Formula.satisfies_and _ _ _ _).mp (hall θ hθ)).2⟩
      · intro hsat
        have hr5 := x.2.1.closed_r5 (.pubAnn τ .hole) G χ ψ fun θ hθ ↦ by
          rw [NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
          refine (ih _ (altMeasure_pubAnn_groupAnn hθ τ χ ψ) x).mpr ?_
          rw [Formula.satisfies_pubAnn]
          intro hτ
          have hgr := (Formula.satisfies_groupAnn_iff _ _ G χ ψ).mp (hsat hτ)
          exact (Formula.satisfies_and _ _ _ _).mpr ⟨hgr.1, hgr.2 θ hθ⟩
        simpa only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] using hr5
  | .pubAnn τ (.coalAnn G ψ) =>
      rw [Formula.satisfies_pubAnn]
      constructor
      · intro hmem hτ
        rw [Formula.satisfies_coalAnn_iff_groupAnnDual]
        intro θ hθ
        have hmono := necessityForm_mono (.pubAnn τ .hole) (Provable.a11 G ψ θ hθ)
        simp only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] at hmono
        have hθmem := x.2.1.closed_r0 hmem (x.2.1.contains_corgal hmono)
        have hθsat := (ih _ (altMeasure_pubAnn_coalAnn hθ τ ψ) x).mp hθmem
        exact (Formula.satisfies_pubAnn canonicalModel x τ _).mp hθsat hτ
      · intro hsat
        have hr6 := x.2.1.closed_r6 (.pubAnn τ .hole) G ψ fun θ hθ ↦ by
          rw [NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
          refine (ih _ (altMeasure_pubAnn_coalAnn hθ τ ψ) x).mpr ?_
          rw [Formula.satisfies_pubAnn]
          intro hτ
          exact (Formula.satisfies_coalAnn_iff_groupAnnDual _ _ G ψ).mp (hsat hτ) θ hθ
        simpa only [NecessityForm.subst_pubAnn, NecessityForm.subst_hole] using hr6

/-- Truth Lemma: for every formula `φ ∈ L_CoRGAL` and every maximal consistent theory `x`,
`φ ∈ x ↔ (M^C, x) ⊨ φ` (Proposition 2.25, `prop::truth`, `main.tex:587-590`). -/
theorem truth_lemma (φ : Formula A P) : TruthCond φ :=
  WellFounded.induction (Formula.altLT_wf (A := A) (P := P)) φ altTruthHyp_imp_truthCond

/-- Completeness of `CoRGAL`: every valid formula is provable in `CoRGAL`
(Proposition 2.26, `prop::completeness`, `main.tex:594-602`). -/
theorem completeness {φ : Formula A P} (hval : Formula.Valid.{u, v, max u v} φ) :
    Provable φ := by
  by_contra hnot
  have hnotnn : ¬ Provable (.neg (.neg φ)) := by
    intro hnn
    have htaut : Provable (.imp (.neg (.neg φ)) φ) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg]
        cases Formula.propEval v φ <;> rfl
    exact hnot (Provable.r0 hnn htaut)
  have hcons : IsConsistent (addFormula {ψ : Formula A P | Provable ψ} (.neg φ)) :=
    (corgal_addFormula_consistent_iff (.neg φ)).mpr hnotnn
  obtain ⟨y, hsub, hymct⟩ := lindenbaum (corgalTheory.addFormula_isTheory (.neg φ)) hcons
  have hneg_mem : Formula.neg φ ∈ y := hsub (corgalTheory.mem_addFormula_self (.neg φ))
  have hnot_mem : φ ∉ y := (hymct.neg_mem_iff φ).mp hneg_mem
  have hsat : φ.Satisfies canonicalModel ⟨y, hymct⟩ :=
    hval (CanonicalWorld A P) canonicalModel ⟨y, hymct⟩
  exact hnot_mem ((truth_lemma φ ⟨y, hymct⟩).mpr hsat)

/-- `CoRGAL` satisfies the paper's `IsComplete` predicate. -/
theorem isComplete_corgal :
    IsComplete.{u, v, max u v} (Provable (A := A) (P := P)) :=
  fun _ h ↦ completeness h

/-- Full soundness and completeness equivalence for `CoRGAL`: a formula is provable iff it is
valid. -/
theorem provable_iff_valid (φ : Formula A P) :
    Provable φ ↔ Formula.Valid.{u, v, max u v} φ :=
  ⟨soundness, completeness⟩

end CanonicalModelAndCompleteness

end Papers.arxiv_1810_02769
