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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Translation of PAL into EL and Logical Properties of CAL and GAL

This module formalizes the standard translation `t : L_PAL → L_EL` and all logical interaction
properties of coalition and group announcements from Section 2.2 (`main.tex:278-425`) and
Appendix B (`main.tex:712-756`) of Rustam Galimullin and Natasha Alechina,
"Coalition and Group Announcement Logic" (`arXiv:1810.02769`).

## Main definitions

- `palTranslate`: translation function `t : L_PAL → L_EL` (Definition 2.9, `def:translation`,
  `main.tex:278-308`).
- `counterModel`: the 4-world epistemic model from Figure 2 (`fig:counter`, `main.tex:389-408`)
  parameterized by any three distinct agents and three distinct propositional variables.

## Main results

- `satisfies_palTranslate`: semantic equivalence of every `φ ∈ L_PAL` with `t(φ) ∈ L_EL`
  (Definition 2.9, `main.tex:307`).
- `valid_coalAnnDual_imp_groupAnn`: validity of `⟨[G]⟩ φ → ⟨G⟩[A \ G] φ` (Proposition 2.10,
  `prop:axiom`, `main.tex:310-332`).
- `valid_coalAnnDual_union`: validity of `⟨[G]⟩ φ → ⟨[G ∪ H]⟩ φ` (Proposition 2.11 /
  Proposition B.2, `prop:one` / `prop:oneapp`, `main.tex:338-345`, `712-726`).
- `valid_coalAnnDual_coalAnnDual_imp`: validity of `⟨[G]⟩⟨[G]⟩ φ → [⟨A \ G⟩] φ`
  (Proposition 2.12 / Proposition B.3, `prop:two` / `prop:twoapp`, `main.tex:349-356`, `728-756`).
- `valid_coalAnnDual_coalAnnDual_union_imp`: validity of `⟨[G]⟩⟨[H]⟩ φ → [⟨A \ (G ∪ H)⟩] φ`
  (Proposition 2.13, `prop::app2`, `main.tex:362-368`).
- `not_valid_coalAnnDual_union_imp_seq`: invalidity of `⟨[G ∪ H]⟩ φ → ⟨[G]⟩⟨[H]⟩ φ`
  (Proposition 2.14, `prop:calcounter`, `main.tex:383-418`).
- `not_valid_coalAnn_compl_union_imp_seq`: invalidity of `[⟨A \ (G ∪ H)⟩] φ → ⟨[G]⟩⟨[H]⟩ φ`
  (Corollary, `main.tex:423-425`).
-/

public section

namespace Papers.arxiv_1810_02769

universe u v w

section PALTranslation

variable {A : Type u} {P : Type v}

private theorem complexity_pubAnn_neg_lt (φ ψ : PALFormula A P) :
    (PALFormula.imp φ (.neg (.pubAnn φ ψ))).complexity <
      (PALFormula.pubAnn φ (.neg ψ)).complexity := by
  have hφ := PALFormula.one_le_complexity φ
  have hψ := PALFormula.one_le_complexity ψ
  simp only [PALFormula.complexity_imp, PALFormula.complexity_neg, PALFormula.complexity_pubAnn]
  have h1 : (4 + φ.complexity) * (ψ.complexity + 1) =
      (4 + φ.complexity) * ψ.complexity + (4 + φ.complexity) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : φ.complexity ≤ (4 + φ.complexity) * ψ.complexity := by
    calc φ.complexity ≤ 4 + φ.complexity := by omega
      _ = (4 + φ.complexity) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 + φ.complexity) * ψ.complexity := Nat.mul_le_mul_left _ hψ
  omega

private theorem complexity_pubAnn_and_lt (φ ψ χ : PALFormula A P) :
    (PALFormula.and (.pubAnn φ ψ) (.pubAnn φ χ)).complexity <
      (PALFormula.pubAnn φ (.and ψ χ)).complexity := by
  have hφ := PALFormula.one_le_complexity φ
  simp only [PALFormula.complexity_and, PALFormula.complexity_pubAnn]
  have h1 : (4 + φ.complexity) * (max ψ.complexity χ.complexity + 1) =
      (4 + φ.complexity) * max ψ.complexity χ.complexity + (4 + φ.complexity) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : max ((4 + φ.complexity) * ψ.complexity) ((4 + φ.complexity) * χ.complexity) =
      (4 + φ.complexity) * max ψ.complexity χ.complexity := by
    rcases le_total ψ.complexity χ.complexity with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left _ h)]
  omega

private theorem complexity_pubAnn_know_lt (φ : PALFormula A P) (a : A) (ψ : PALFormula A P) :
    (PALFormula.imp φ (.know a (.pubAnn φ ψ))).complexity <
      (PALFormula.pubAnn φ (.know a ψ)).complexity := by
  have hφ := PALFormula.one_le_complexity φ
  have hψ := PALFormula.one_le_complexity ψ
  simp only [PALFormula.complexity_imp, PALFormula.complexity_know, PALFormula.complexity_pubAnn]
  have h1 : (4 + φ.complexity) * (ψ.complexity + 1) =
      (4 + φ.complexity) * ψ.complexity + (4 + φ.complexity) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : φ.complexity ≤ (4 + φ.complexity) * ψ.complexity := by
    calc φ.complexity ≤ 4 + φ.complexity := by omega
      _ = (4 + φ.complexity) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 + φ.complexity) * ψ.complexity := Nat.mul_le_mul_left _ hψ
  omega

private theorem complexity_pubAnn_pubAnn_lt (φ ψ χ : PALFormula A P) :
    (PALFormula.pubAnn (.and φ (.pubAnn φ ψ)) χ).complexity <
      (PALFormula.pubAnn φ (.pubAnn ψ χ)).complexity := by
  have hφ := PALFormula.one_le_complexity φ
  have hψ := PALFormula.one_le_complexity ψ
  have hχ := PALFormula.one_le_complexity χ
  simp only [PALFormula.complexity_and, PALFormula.complexity_pubAnn]
  have hle : φ.complexity ≤ (4 + φ.complexity) * ψ.complexity := by
    calc φ.complexity ≤ 4 + φ.complexity := by omega
      _ = (4 + φ.complexity) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 + φ.complexity) * ψ.complexity := Nat.mul_le_mul_left _ hψ
  rw [max_eq_right hle, ← Nat.mul_assoc]
  have hlt : 4 + ((4 + φ.complexity) * ψ.complexity + 1) <
      (4 + φ.complexity) * (4 + ψ.complexity) := by
    have hexp : (4 + φ.complexity) * (4 + ψ.complexity) =
        (4 + φ.complexity) * 4 + (4 + φ.complexity) * ψ.complexity := Nat.mul_add _ 4 _
    omega
  exact Nat.mul_lt_mul_of_pos_right hlt hχ

/-- Standard translation function `t : L_PAL → L_EL` eliminating public announcement modalities
(Definition 2.9, `def:translation`, `main.tex:278-308`). -/
def palTranslate : PALFormula A P → ELFormula A P
  | .atom p => .atom p
  | .neg φ => .neg (palTranslate φ)
  | .and φ ψ => .and (palTranslate φ) (palTranslate ψ)
  | .know a φ => .know a (palTranslate φ)
  | .pubAnn φ (.atom p) => palTranslate (PALFormula.imp φ (.atom p))
  | .pubAnn φ (.neg ψ) => palTranslate (PALFormula.imp φ (.neg (.pubAnn φ ψ)))
  | .pubAnn φ (.and ψ χ) => palTranslate (.and (.pubAnn φ ψ) (.pubAnn φ χ))
  | .pubAnn φ (.know a ψ) => palTranslate (PALFormula.imp φ (.know a (.pubAnn φ ψ)))
  | .pubAnn φ (.pubAnn ψ χ) => palTranslate (.pubAnn (.and φ (.pubAnn φ ψ)) χ)
termination_by φ => φ.complexity
decreasing_by
  · simp only [PALFormula.complexity_neg]; omega
  · simp only [PALFormula.complexity_and]; omega
  · simp only [PALFormula.complexity_and]; omega
  · simp only [PALFormula.complexity_know]; omega
  · have hφ := PALFormula.one_le_complexity φ
    simp only [PALFormula.complexity_imp, PALFormula.complexity_atom, PALFormula.complexity_pubAnn]
    omega
  · exact complexity_pubAnn_neg_lt φ ψ
  · exact complexity_pubAnn_and_lt φ ψ χ
  · exact complexity_pubAnn_know_lt φ a ψ
  · exact complexity_pubAnn_pubAnn_lt φ ψ χ

/-- Every `PAL` formula `φ` is semantically equivalent to its epistemic translation `t(φ) ∈ L_EL`
(Definition 2.9, `main.tex:307`). -/
theorem satisfies_palTranslate (φ : PALFormula A P) :
    ∀ {W : Type w} (M : EpistemicModel A P W) (w : W),
      (palTranslate φ).toFormula.Satisfies M w ↔ φ.toFormula.Satisfies M w := by
  induction hn : φ.complexity using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    intro W M w
    match φ with
    | .atom p =>
        rw [palTranslate, ELFormula.toFormula_atom, PALFormula.toFormula_atom]
    | .neg ψ =>
        rw [palTranslate, ELFormula.toFormula_neg, PALFormula.toFormula_neg,
          Formula.satisfies_neg, Formula.satisfies_neg]
        have hlt : ψ.complexity < n := by
          rw [← hn, PALFormula.complexity_neg]; omega
        exact not_congr (ih ψ.complexity hlt ψ rfl M w)
    | .and ψ χ =>
        rw [palTranslate, ELFormula.toFormula_and, PALFormula.toFormula_and,
          Formula.satisfies_and, Formula.satisfies_and]
        have hlt₁ : ψ.complexity < n := by
          rw [← hn, PALFormula.complexity_and]; omega
        have hlt₂ : χ.complexity < n := by
          rw [← hn, PALFormula.complexity_and]; omega
        exact and_congr (ih ψ.complexity hlt₁ ψ rfl M w) (ih χ.complexity hlt₂ χ rfl M w)
    | .know a ψ =>
        rw [palTranslate, ELFormula.toFormula_know, PALFormula.toFormula_know,
          Formula.satisfies_know, Formula.satisfies_know]
        have hlt : ψ.complexity < n := by
          rw [← hn, PALFormula.complexity_know]; omega
        exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih ψ.complexity hlt ψ rfl M v
    | .pubAnn ψ (.atom p) =>
        have hlt : (PALFormula.imp ψ (.atom p)).complexity < n := by
          have hψ := PALFormula.one_le_complexity ψ
          rw [← hn, PALFormula.complexity_imp, PALFormula.complexity_pubAnn,
            PALFormula.complexity_atom]
          omega
        rw [palTranslate]
        refine (ih _ hlt _ rfl M w).trans ?_
        rw [Formula.toFormula_palImp, PALFormula.toFormula_pubAnn, PALFormula.toFormula_atom]
        exact (Formula.satisfies_iff M w _ _).mp (valid_a5 ψ.toFormula p W M w) |>.symm
    | .pubAnn ψ (.neg χ) =>
        have hlt : (PALFormula.imp ψ (.neg (.pubAnn ψ χ))).complexity < n :=
          hn ▸ complexity_pubAnn_neg_lt ψ χ
        rw [palTranslate]
        refine (ih _ hlt _ rfl M w).trans ?_
        rw [Formula.toFormula_palImp, PALFormula.toFormula_neg, PALFormula.toFormula_pubAnn,
          PALFormula.toFormula_pubAnn, PALFormula.toFormula_neg]
        exact (Formula.satisfies_iff M w _ _).mp (valid_a6 ψ.toFormula χ.toFormula W M w) |>.symm
    | .pubAnn ψ (.and χ₁ χ₂) =>
        have hlt : (PALFormula.and (.pubAnn ψ χ₁) (.pubAnn ψ χ₂)).complexity < n :=
          hn ▸ complexity_pubAnn_and_lt ψ χ₁ χ₂
        rw [palTranslate]
        refine (ih _ hlt _ rfl M w).trans ?_
        rw [PALFormula.toFormula_and, PALFormula.toFormula_pubAnn, PALFormula.toFormula_pubAnn,
          PALFormula.toFormula_pubAnn, PALFormula.toFormula_and]
        exact (Formula.satisfies_iff M w _ _).mp
          (valid_a7 ψ.toFormula χ₁.toFormula χ₂.toFormula W M w) |>.symm
    | .pubAnn ψ (.know a χ) =>
        have hlt : (PALFormula.imp ψ (.know a (.pubAnn ψ χ))).complexity < n :=
          hn ▸ complexity_pubAnn_know_lt ψ a χ
        rw [palTranslate]
        refine (ih _ hlt _ rfl M w).trans ?_
        rw [Formula.toFormula_palImp, PALFormula.toFormula_know, PALFormula.toFormula_pubAnn,
          PALFormula.toFormula_pubAnn, PALFormula.toFormula_know]
        exact (Formula.satisfies_iff M w _ _).mp
          (valid_a8 ψ.toFormula a χ.toFormula W M w) |>.symm
    | .pubAnn ψ (.pubAnn χ₁ χ₂) =>
        have hlt : (PALFormula.pubAnn (.and ψ (.pubAnn ψ χ₁)) χ₂).complexity < n :=
          hn ▸ complexity_pubAnn_pubAnn_lt ψ χ₁ χ₂
        rw [palTranslate]
        refine (ih _ hlt _ rfl M w).trans ?_
        rw [PALFormula.toFormula_pubAnn, PALFormula.toFormula_and, PALFormula.toFormula_pubAnn,
          PALFormula.toFormula_pubAnn, PALFormula.toFormula_pubAnn]
        exact (Formula.satisfies_iff M w _ _).mp
          (valid_a9 ψ.toFormula χ₁.toFormula χ₂.toFormula W M w) |>.symm

end PALTranslation

section LogicalProperties

variable {A : Type u} {P : Type v}

private theorem exists_elFormula_of_isGroupAnnouncement [Nonempty P]
    {G : Finset A} {ψ : Formula A P} (hψ : Formula.IsGroupAnnouncement G ψ) :
    ∃ α : ELFormula A P, α.toFormula = ψ :=
  (Formula.isEL_iff_exists_elFormula ψ).mp hψ.isEL

/-- Monotonicity of the dual coalition announcement operator: if `⊨ φ₁ → φ₂`, then
`⊨ ⟨[G]⟩ φ₁ → ⟨[G]⟩ φ₂`. -/
theorem valid_coalAnnDual_mono [Finite A] [Nonempty P]
    (G : Finset A) {φ₁ φ₂ : Formula A P}
    (himp : Formula.Valid.{u, v, w} (.imp φ₁ φ₂)) :
    Formula.Valid.{u, v, w} (.imp (.coalAnnDual G φ₁) (.coalAnnDual G φ₂)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnnDual_iff, Formula.satisfies_coalAnnDual_iff]
  rintro ⟨ψ, hψ, hall⟩
  refine ⟨ψ, hψ, fun χ hχ ↦ ?_⟩
  have h1 := (Formula.satisfies_and M w _ _).mp (hall χ hχ)
  rw [Formula.satisfies_and]
  refine ⟨h1.1, ?_⟩
  rw [Formula.satisfies_pubAnn] at h1 ⊢
  intro hw
  exact (Formula.satisfies_imp _ _ φ₁ φ₂).mp (himp _ _ _) (h1.2 hw)

/-- Coalition ability implies defense against the complementary coalition:
`⊨ ⟨[G]⟩ φ → [⟨A \ G⟩] φ` (`main.tex:421`). -/
theorem valid_coalAnnDual_imp_coalAnn_compl [Fintype A] [DecidableEq A] [Nonempty P]
    (G : Finset A) (φ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.coalAnnDual G φ) (.coalAnn (Finset.univ \ G) φ)) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnnDual_iff, Formula.satisfies_coalAnn_iff]
  rintro ⟨ψ, hψ, hall⟩ χ hχ
  have hcompl : Finset.univ \ (Finset.univ \ G) = G := by
    ext a
    simp
  rw [hcompl]
  refine ⟨ψ, hψ, ?_⟩
  rw [Formula.satisfies_imp, Formula.satisfies_pubAnnDual]
  intro hwχ
  have h1 := (Formula.satisfies_and M w _ _).mp (hall χ hχ)
  have hw₁ : (Formula.and ψ χ).Satisfies M w :=
    (Formula.satisfies_and M w ψ χ).mpr ⟨h1.1, hwχ⟩
  have hw₂ : (Formula.and χ ψ).Satisfies M w :=
    (Formula.satisfies_and M w χ ψ).mpr ⟨hwχ, h1.1⟩
  have hφ₁ := (Formula.satisfies_pubAnn M w (.and ψ χ) φ).mp h1.2 hw₁
  have hS : ∀ v, (Formula.and ψ χ).Satisfies M v ↔ (Formula.and χ ψ).Satisfies M v := fun v ↦ by
    rw [Formula.satisfies_and, Formula.satisfies_and]
    exact and_comm
  exact ⟨hw₂, (Formula.satisfies_submodel_congr M hS w hw₁ hw₂ φ).mp hφ₁⟩

/-- Interaction between coalition announcements and sequential group announcements:
`⊨ ⟨[G]⟩ φ → ⟨G⟩[A \ G] φ` (Proposition 2.10, `prop:axiom`, `main.tex:310-332`). -/
theorem valid_coalAnnDual_imp_groupAnn [Fintype A] [DecidableEq A] [Nonempty P]
    (G : Finset A) (φ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.imp (.coalAnnDual G φ)
        (.classicGroupAnnDual G (.classicGroupAnn (Finset.univ \ G) φ))) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnnDual_iff,
    Formula.satisfies_classicGroupAnnDual_iff]
  rintro ⟨ψ, hψ, hall⟩
  obtain ⟨ψ_el, hψ_el⟩ := exists_elFormula_of_isGroupAnnouncement hψ
  obtain ⟨χ₀, hχ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) (Finset.univ \ G)
  have hwψ : ψ.Satisfies M w := ((Formula.satisfies_and M w _ _).mp (hall χ₀ hχ₀)).1
  refine ⟨ψ, hψ, ?_⟩
  rw [Formula.satisfies_pubAnnDual]
  refine ⟨hwψ, ?_⟩
  rw [Formula.satisfies_classicGroupAnn_iff]
  intro χ' hχ'
  obtain ⟨g', hg'⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hχ'
  let g : A → ELFormula A P := fun a ↦ palTranslate (.pubAnn ψ_el.toPAL (g' a).toPAL)
  obtain ⟨χ, hχ, hgf⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ G) g
  have hS : ∀ v,
      (Formula.and ψ χ).Satisfies M v ↔
        (∃ hv : ψ.Satisfies M v, χ'.Satisfies (Formula.update M ψ ⟨w, hwψ⟩) ⟨v, hv⟩) := by
    intro v
    constructor
    · intro h
      have hv := (Formula.satisfies_and M v ψ χ).mp h
      refine ⟨hv.1, (hg' (Formula.update M ψ ⟨w, hwψ⟩) ⟨v, hv.1⟩).mpr fun a ha ↦ ?_⟩
      have hka := (hgf M v).mp hv.2 a ha
      rw [ELFormula.satisfies_know] at hka ⊢
      intro u hrel
      have htran := hka u.1 ((Formula.update_rel M ψ ⟨w, hwψ⟩ a ⟨v, hv.1⟩ u).mp hrel)
      rw [← Formula.satisfies_elToFormula M] at htran
      have hpub := (satisfies_palTranslate (.pubAnn ψ_el.toPAL (g' a).toPAL) M u.1).mp htran
      rw [PALFormula.toFormula_pubAnn, PALFormula.toFormula_toPAL, PALFormula.toFormula_toPAL,
        hψ_el, Formula.satisfies_pubAnn] at hpub
      exact (Formula.satisfies_elToFormula (Formula.update M ψ ⟨w, hwψ⟩) (g' a) u).mp (hpub u.2)
    · rintro ⟨hvψ, hvχ'⟩
      rw [Formula.satisfies_and]
      refine ⟨hvψ, (hgf M v).mpr fun a ha ↦ ?_⟩
      have hka := (hg' (Formula.update M ψ ⟨w, hwψ⟩) ⟨v, hvψ⟩).mp hvχ' a ha
      rw [ELFormula.satisfies_know] at hka ⊢
      intro u hrel
      rw [← Formula.satisfies_elToFormula M]
      refine (satisfies_palTranslate (.pubAnn ψ_el.toPAL (g' a).toPAL) M u).mpr ?_
      rw [PALFormula.toFormula_pubAnn, PALFormula.toFormula_toPAL, PALFormula.toFormula_toPAL,
        hψ_el, Formula.satisfies_pubAnn]
      intro huψ
      have hrel' : (Formula.update M ψ ⟨w, hwψ⟩).rel a ⟨v, hvψ⟩ ⟨u, huψ⟩ :=
        (Formula.update_rel M ψ ⟨w, hwψ⟩ a ⟨v, hvψ⟩ ⟨u, huψ⟩).mpr hrel
      exact (Formula.satisfies_elToFormula (Formula.update M ψ ⟨w, hwψ⟩) (g' a) ⟨u, huψ⟩).mpr
        (hka ⟨u, huψ⟩ hrel')
  rw [Formula.satisfies_pubAnn]
  intro hwχ'
  have hwψχ : (Formula.and ψ χ).Satisfies M w := (hS w).mpr ⟨hwψ, hwχ'⟩
  have hφ := (Formula.satisfies_pubAnn M w (.and ψ χ) φ).mp
    ((Formula.satisfies_and M w _ _).mp (hall χ hχ)).2 hwψχ
  have h1 := (Formula.satisfies_submodel_congr M hS w hwψχ ⟨hwψ, hwχ'⟩ φ).mp hφ
  have h2 := Formula.satisfies_iff_of_iso φ
    (EpistemicIso.submodelSubmodel M
      (fun v ↦ ψ.Satisfies M v) ⟨w, hwψ⟩
      (fun x ↦ χ'.Satisfies (Formula.update M ψ ⟨w, hwψ⟩) x) ⟨⟨w, hwψ⟩, hwχ'⟩
      ⟨w, hwψ, hwχ'⟩)
    ⟨⟨w, hwψ⟩, hwχ'⟩
  rw [EpistemicIso.submodelSubmodel_apply] at h2
  exact h2.mpr h1

/-- Coalition monotonicity: a larger coalition can force everything a subcoalition can force:
`⊨ ⟨[G]⟩ φ → ⟨[G ∪ H]⟩ φ` (Proposition 2.11 / Proposition B.2, `prop:one` / `prop:oneapp`,
`main.tex:338-345`, `712-726`). -/
theorem valid_coalAnnDual_union [Finite A] [DecidableEq A] [Nonempty P]
    (G H : Finset A) (φ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.coalAnnDual G φ) (.coalAnnDual (G ∪ H) φ)) := by
  let _ : Fintype A := Fintype.ofFinite A
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnnDual_iff, Formula.satisfies_coalAnnDual_iff]
  rintro ⟨ψ, hψ, hall⟩
  obtain ⟨f, hf⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hψ
  let f' : A → ELFormula A P := fun a ↦ if a ∈ G then f a else ELFormula.top (A := A) (P := P)
  obtain ⟨ψ', hψ', hf'⟩ := Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (G ∪ H) f'
  have hψ'_iff : ∀ v, ψ'.Satisfies M v ↔ ψ.Satisfies M v := fun v ↦ by
    rw [hf' M v, hf M v]
    constructor
    · intro h a ha
      have := h a (Finset.mem_union_left H ha)
      simpa only [f', ha, ↓reduceIte] using this
    · intro h a _
      by_cases haG : a ∈ G
      · simpa only [f', haG, ↓reduceIte] using h a haG
      · simpa only [f', haG, ↓reduceIte] using ELFormula.satisfies_know_top M v a
  refine ⟨ψ', hψ', fun χ' hχ' ↦ ?_⟩
  obtain ⟨g', hg'⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hχ'
  let g : A → ELFormula A P := fun a ↦
    if a ∈ Finset.univ \ (G ∪ H) then g' a else ELFormula.top (A := A) (P := P)
  obtain ⟨χ, hχ, hg⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ G) g
  have hχ_iff : ∀ v, χ.Satisfies M v ↔ χ'.Satisfies M v := fun v ↦ by
    rw [hg M v, hg' M v]
    constructor
    · intro h a ha
      have haG : a ∈ Finset.univ \ G := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at ha ⊢
        exact fun hG ↦ ha (Or.inl hG)
      have := h a haG
      simpa only [g, ha, ↓reduceIte] using this
    · intro h a _
      by_cases haGH : a ∈ Finset.univ \ (G ∪ H)
      · simpa only [g, haGH, ↓reduceIte] using h a haGH
      · simpa only [g, haGH, ↓reduceIte] using ELFormula.satisfies_know_top M v a
  have h1 := (Formula.satisfies_and M w _ _).mp (hall χ hχ)
  rw [Formula.satisfies_and]
  refine ⟨(hψ'_iff w).mpr h1.1, ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro hw'
  have hS : ∀ v, (Formula.and ψ χ).Satisfies M v ↔ (Formula.and ψ' χ').Satisfies M v := fun v ↦ by
    rw [Formula.satisfies_and, Formula.satisfies_and]
    exact and_congr (hψ'_iff v).symm (hχ_iff v)
  have hw : (Formula.and ψ χ).Satisfies M w := (hS w).mpr hw'
  have hφ := (Formula.satisfies_pubAnn M w (.and ψ χ) φ).mp h1.2 hw
  exact (Formula.satisfies_submodel_congr M hS w hw hw' φ).mp hφ

/-- Two consecutive coalition announcements by `G` prevent `A \ G` from precluding `φ`:
`⊨ ⟨[G]⟩⟨[G]⟩ φ → [⟨A \ G⟩] φ` (Proposition 2.12 / Proposition B.3,
`prop:two` / `prop:twoapp`, `main.tex:349-356`, `728-756`). -/
theorem valid_coalAnnDual_coalAnnDual_imp [Fintype A] [DecidableEq A] [Nonempty P]
    (G : Finset A) (φ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.imp (.coalAnnDual G (.coalAnnDual G φ)) (.coalAnn (Finset.univ \ G) φ)) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnnDual_iff, Formula.satisfies_coalAnn_iff]
  rintro ⟨ψ, hψ, hall⟩ χ hχ
  have hcompl : Finset.univ \ (Finset.univ \ G) = G := by
    ext a
    simp
  rw [hcompl]
  obtain ⟨f, hf⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hψ
  obtain ⟨ψ_el, hψ_el⟩ := exists_elFormula_of_isGroupAnnouncement hψ
  obtain ⟨χ_el, hχ_el⟩ := exists_elFormula_of_isGroupAnnouncement hχ
  by_cases hwχ : χ.Satisfies M w
  · have h1 := (Formula.satisfies_and M w _ _).mp (hall χ hχ)
    have hwψχ : (Formula.and ψ χ).Satisfies M w :=
      (Formula.satisfies_and M w ψ χ).mpr ⟨h1.1, hwχ⟩
    have hstep := (Formula.satisfies_pubAnn M w (.and ψ χ) (.coalAnnDual G φ)).mp h1.2 hwψχ
    rw [Formula.satisfies_coalAnnDual_iff] at hstep
    rcases hstep with ⟨ψ', hψ', hall'⟩
    obtain ⟨f', hf'⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hψ'
    obtain ⟨χtop, hχtop, hχtop_iff⟩ :=
      Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w}
        (Finset.univ \ G) (fun _ ↦ ELFormula.top (A := A) (P := P))
    have h2 := (Formula.satisfies_and _ _ _ _).mp (hall' χtop hχtop)
    have hχtop_true : ∀ v, χtop.Satisfies (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) v := fun v ↦
      (hχtop_iff _ v).mpr fun a _ ↦ ELFormula.satisfies_know_top _ v a
    have hw2 : (Formula.and ψ' χtop).Satisfies (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩)
        ⟨w, hwψχ⟩ :=
      (Formula.satisfies_and _ _ _ _).mpr ⟨h2.1, hχtop_true ⟨w, hwψχ⟩⟩
    have hφ2 := (Formula.satisfies_pubAnn _ _ _ _).mp h2.2 hw2
    let γ : A → ELFormula A P := fun a ↦
      .and (f a) (palTranslate (.pubAnn (.and ψ_el.toPAL χ_el.toPAL) (f' a).toPAL))
    obtain ⟨θ, hθ, hγ⟩ := Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} G γ
    have hS : ∀ v,
        (∃ hv : (Formula.and ψ χ).Satisfies M v,
          (Formula.and ψ' χtop).Satisfies (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) ⟨v, hv⟩) ↔
        (Formula.and χ θ).Satisfies M v := by
      intro v
      constructor
      · rintro ⟨hv, hv'⟩
        rw [Formula.satisfies_and]
        have hvψχ := (Formula.satisfies_and M v ψ χ).mp hv
        have hvψ' := ((Formula.satisfies_and _ _ _ _).mp hv').1
        refine ⟨hvψχ.2, (hγ M v).mpr fun a ha ↦ ?_⟩
        rw [ELFormula.satisfies_know]
        intro u hrel
        rw [ELFormula.satisfies_and]
        refine ⟨(ELFormula.satisfies_know M v a (f a)).mp ((hf M v).mp hvψχ.1 a ha) u hrel, ?_⟩
        rw [← Formula.satisfies_elToFormula M]
        refine (satisfies_palTranslate (.pubAnn (.and ψ_el.toPAL χ_el.toPAL) (f' a).toPAL) M u).mpr
          ?_
        rw [PALFormula.toFormula_pubAnn, PALFormula.toFormula_and, PALFormula.toFormula_toPAL,
          PALFormula.toFormula_toPAL, PALFormula.toFormula_toPAL, hψ_el, hχ_el,
          Formula.satisfies_pubAnn]
        intro hu
        have hka := (hf' (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) ⟨v, hv⟩).mp hvψ' a ha
        rw [ELFormula.satisfies_know] at hka
        have hrel' : (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩).rel a ⟨v, hv⟩ ⟨u, hu⟩ :=
          (Formula.update_rel M (.and ψ χ) ⟨w, hwψχ⟩ a ⟨v, hv⟩ ⟨u, hu⟩).mpr hrel
        exact (Formula.satisfies_elToFormula (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) (f' a)
          ⟨u, hu⟩).mpr (hka ⟨u, hu⟩ hrel')
      · intro hvχθ
        have hpair := (Formula.satisfies_and M v χ θ).mp hvχθ
        have hvψ : ψ.Satisfies M v := (hf M v).mpr fun a ha ↦ by
          rw [ELFormula.satisfies_know]
          intro u hrel
          have hka := (ELFormula.satisfies_know M v a (γ a)).mp ((hγ M v).mp hpair.2 a ha) u hrel
          exact ((ELFormula.satisfies_and M u _ _).mp hka).1
        have hv : (Formula.and ψ χ).Satisfies M v :=
          (Formula.satisfies_and M v ψ χ).mpr ⟨hvψ, hpair.1⟩
        refine ⟨hv, (Formula.satisfies_and _ _ _ _).mpr ⟨?_, hχtop_true ⟨v, hv⟩⟩⟩
        refine (hf' (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) ⟨v, hv⟩).mpr fun a ha ↦ ?_
        rw [ELFormula.satisfies_know]
        intro u hrel
        have hka := (ELFormula.satisfies_know M v a (γ a)).mp ((hγ M v).mp hpair.2 a ha) u.1
          ((Formula.update_rel M (.and ψ χ) ⟨w, hwψχ⟩ a ⟨v, hv⟩ u).mp hrel)
        have htr := ((ELFormula.satisfies_and M u.1 _ _).mp hka).2
        rw [← Formula.satisfies_elToFormula M] at htr
        have hpub := (satisfies_palTranslate (.pubAnn (.and ψ_el.toPAL χ_el.toPAL) (f' a).toPAL)
          M u.1).mp htr
        rw [PALFormula.toFormula_pubAnn, PALFormula.toFormula_and, PALFormula.toFormula_toPAL,
          PALFormula.toFormula_toPAL, PALFormula.toFormula_toPAL, hψ_el, hχ_el,
          Formula.satisfies_pubAnn] at hpub
        exact (Formula.satisfies_elToFormula _ (f' a) u).mp (hpub u.2)
    refine ⟨θ, hθ, ?_⟩
    rw [Formula.satisfies_imp, Formula.satisfies_pubAnnDual]
    intro _
    have hwχθ : (Formula.and χ θ).Satisfies M w := (hS w).mp ⟨hwψχ, hw2⟩
    have h3 := Formula.satisfies_iff_of_iso φ
      (EpistemicIso.submodelSubmodel M
        (fun v ↦ (Formula.and ψ χ).Satisfies M v) ⟨w, hwψχ⟩
        (fun x ↦ (Formula.and ψ' χtop).Satisfies (Formula.update M (.and ψ χ) ⟨w, hwψχ⟩) x)
        ⟨⟨w, hwψχ⟩, hw2⟩
        ⟨w, hwψχ, hw2⟩)
      ⟨⟨w, hwψχ⟩, hw2⟩
    rw [EpistemicIso.submodelSubmodel_apply] at h3
    exact ⟨hwχθ, (Formula.satisfies_submodel_congr M hS w ⟨hwψχ, hw2⟩ hwχθ φ).mp (h3.mp hφ2)⟩
  · refine ⟨ψ, hψ, ?_⟩
    rw [Formula.satisfies_imp]
    intro hcontra
    exact False.elim (hwχ hcontra)

/-- Consecutive coalition announcements by `G` then `H` prevent `A \ (G ∪ H)` from precluding `φ`:
`⊨ ⟨[G]⟩⟨[H]⟩ φ → [⟨A \ (G ∪ H)⟩] φ` (Proposition 2.13, `prop::app2`, `main.tex:362-368`). -/
theorem valid_coalAnnDual_coalAnnDual_union_imp [Fintype A] [DecidableEq A] [Nonempty P]
    (G H : Finset A) (φ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.imp (.coalAnnDual G (.coalAnnDual H φ)) (.coalAnn (Finset.univ \ (G ∪ H)) φ)) := by
  intro W M w
  rw [Formula.satisfies_imp]
  intro h
  have hmono : Formula.Valid.{u, v, w} (.imp (.coalAnnDual H φ) (.coalAnnDual (G ∪ H) φ)) := by
    have hcomm : H ∪ G = G ∪ H := Finset.union_comm H G
    rw [← hcomm]
    exact valid_coalAnnDual_union H G φ
  have h1 : (Formula.coalAnnDual G (.coalAnnDual (G ∪ H) φ)).Satisfies M w :=
    (Formula.satisfies_imp M w _ _).mp (valid_coalAnnDual_mono G hmono W M w) h
  have h2 : (Formula.coalAnnDual (G ∪ H) (.coalAnnDual (G ∪ H) φ)).Satisfies M w :=
    (Formula.satisfies_imp M w _ _).mp
      (valid_coalAnnDual_union G H (.coalAnnDual (G ∪ H) φ) W M w) h1
  exact (Formula.satisfies_imp M w _ _).mp
    (valid_coalAnnDual_coalAnnDual_imp (G ∪ H) φ W M w) h2

end LogicalProperties

section Counterexample

variable {A : Type u} {P : Type v}

private def counterRel [DecidableEq A] (a b c : A) (x : A) (i j : Fin 4) : Prop :=
  if x = a then
    i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  else if x = b then
    i = j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  else if x = c then
    (i ≠ 3 ∧ j ≠ 3) ∨ (i = 3 ∧ j = 3)
  else
    True

private theorem counterRel_equiv [DecidableEq A] (a b c : A) (x : A) :
    Equivalence (counterRel a b c x) := by
  unfold counterRel
  split_ifs
  · refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun {i j k} h₁ h₂ ↦ ?_⟩
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h₁ h₂ <;> decide
  · refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun {i j k} h₁ h₂ ↦ ?_⟩
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h₁ h₂ <;> decide
  · refine ⟨fun i ↦ if h : i = 3 then Or.inr ⟨h, h⟩ else Or.inl ⟨h, h⟩, ?_, ?_⟩
    · rintro i j (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact Or.inl ⟨h₂, h₁⟩
      · exact Or.inr ⟨h₂, h₁⟩
    · rintro i j k (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩)
      · exact Or.inl ⟨h₁, h₄⟩
      · exact False.elim (h₂ h₃)
      · exact False.elim (h₃ h₂)
      · exact Or.inr ⟨h₁, h₄⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The 4-world counterexample epistemic model from Figure 2 (`fig:counter`, `main.tex:389-408`),
lifted to an arbitrary world universe `w`. World `0` is `pqr`, `1` is `pq¬r`, `2` is `¬pqr`,
and `3` is `p¬qr`. -/
def counterModel [DecidableEq A] (a b c : A) (p q r : P) :
    EpistemicModel A P (ULift.{w} (Fin 4)) where
  nonempty := ⟨ULift.up 0⟩
  rel x u v := counterRel a b c x u.down v.down
  rel_equiv x :=
    { refl := fun u ↦ (counterRel_equiv a b c x).refl u.down
      symm := fun h ↦ (counterRel_equiv a b c x).symm h
      trans := fun h₁ h₂ ↦ (counterRel_equiv a b c x).trans h₁ h₂ }
  val s :=
    {u | (s = p ∧ u.down ≠ 2) ∨ (s ≠ p ∧ s = q ∧ u.down ≠ 3) ∨
      (s ≠ p ∧ s ≠ q ∧ s = r ∧ u.down ≠ 1)}

/-- The goal formula `φ := K_b(p ∧ q ∧ r) ∧ ¬K_a(p ∧ q ∧ r) ∧ ¬K_c(p ∧ q ∧ r)` used in
Proposition 2.14 (`prop:calcounter`, `main.tex:389`). -/
@[expose] def counterGoal (a b c : A) (p q r : P) : Formula A P :=
  let pqr : Formula A P := .and (.atom p) (.and (.atom q) (.atom r))
  .and (.know b pqr) (.and (.neg (.know a pqr)) (.neg (.know c pqr)))

private theorem counterModel_atom_p [DecidableEq A] {a b c : A} {p q r : P}
    (u : ULift.{w} (Fin 4)) :
    (Formula.atom p).Satisfies (counterModel.{u, v, w} a b c p q r) u ↔ u.down ≠ 2 := by
  rw [Formula.satisfies_atom]
  simp [counterModel]

private theorem counterModel_atom_q [DecidableEq A] {a b c : A} {p q r : P}
    (hpq : p ≠ q) (u : ULift.{w} (Fin 4)) :
    (Formula.atom q).Satisfies (counterModel.{u, v, w} a b c p q r) u ↔ u.down ≠ 3 := by
  rw [Formula.satisfies_atom]
  have hqp : q ≠ p := hpq.symm
  simp [counterModel, hqp]

private theorem counterModel_atom_r [DecidableEq A] {a b c : A} {p q r : P}
    (hpr : p ≠ r) (hqr : q ≠ r) (u : ULift.{w} (Fin 4)) :
    (Formula.atom r).Satisfies (counterModel.{u, v, w} a b c p q r) u ↔ u.down ≠ 1 := by
  rw [Formula.satisfies_atom]
  have hrp : r ≠ p := hpr.symm
  have hrq : r ≠ q := hqr.symm
  simp [counterModel, hrp, hrq]

private theorem counterModel_pqr_iff [DecidableEq A] {a b c : A} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (u : ULift.{w} (Fin 4)) :
    (Formula.and (.atom p) (.and (.atom q) (.atom r))).Satisfies
      (counterModel.{u, v, w} a b c p q r) u ↔ u.down = 0 := by
  rw [Formula.satisfies_and, Formula.satisfies_and, counterModel_atom_p,
    counterModel_atom_q hpq, counterModel_atom_r hpr hqr]
  rcases u with ⟨i⟩
  fin_cases i <;> decide

/-- First half of Proposition 2.14 (`main.tex:410-413`): in `counterModel` at state `pqr` (`0`),
the joint coalition `{a, b}` can enforce `counterGoal`:
`(M, pqr) ⊨ ⟨[{a, b}]⟩ φ`. -/
theorem counterModel_satisfies_union [Finite A] [DecidableEq A] [Nonempty P]
    {a b c : A} {p q r : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (Formula.coalAnnDual ({a} ∪ {b}) (counterGoal a b c p q r)).Satisfies
      (counterModel.{u, v, w} a b c p q r) (ULift.up 0) := by
  let _ : Fintype A := Fintype.ofFinite A
  let M := counterModel.{u, v, w} a b c p q r
  rw [Formula.satisfies_coalAnnDual_iff]
  let f : A → ELFormula A P := fun x ↦ if x = a then .atom q else ELFormula.top (A := A) (P := P)
  obtain ⟨ψ, hψ, hf⟩ := Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} ({a} ∪ {b}) f
  have hψ_iff : ∀ u : ULift.{w} (Fin 4), ψ.Satisfies M u ↔ u.down ≠ 3 := by
    intro u
    rw [hf M u]
    constructor
    · intro h
      have ha : (ELFormula.know a (.atom q)).Satisfies M u := by
        have := h a (by simp)
        simpa only [f, ↓reduceIte] using this
      rw [ELFormula.satisfies_know] at ha
      have hq : (ELFormula.atom q).Satisfies M u := ha u ((M.rel_equiv a).refl u)
      have hq' : (Formula.atom q).Satisfies M u := by
        rw [← ELFormula.toFormula_atom]
        exact (Formula.satisfies_elToFormula M (.atom q) u).mpr hq
      exact (counterModel_atom_q hpq u).mp hq'
    · intro hu3 x _
      by_cases hxa : x = a
      · subst hxa
        simp only [f, ↓reduceIte]
        rw [ELFormula.satisfies_know]
        intro v hrel
        have hrel' : u.down = v.down ∨ (u.down = 0 ∧ v.down = 2) ∨ (u.down = 2 ∧ v.down = 0) := by
          simpa [M, counterModel, counterRel] using hrel
        have hv3 : v.down ≠ 3 := by
          rcases hrel' with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact h ▸ hu3
          · rw [h]; decide
          · rw [h]; decide
        have hq' : (Formula.atom q).Satisfies M v := (counterModel_atom_q hpq v).mpr hv3
        rw [← ELFormula.toFormula_atom] at hq'
        exact (Formula.satisfies_elToFormula M (.atom q) v).mp hq'
      · simpa only [f, hxa, ↓reduceIte] using ELFormula.satisfies_know_top M u x
  refine ⟨ψ, hψ, fun χ hχ ↦ ?_⟩
  obtain ⟨g, hgf⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hχ
  have hψ0 : ψ.Satisfies M (ULift.up 0) := (hψ_iff (ULift.up 0)).mpr (by decide)
  rw [Formula.satisfies_and]
  refine ⟨hψ0, ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro hw0
  have hχ0 : χ.Satisfies M (ULift.up 0) := ((Formula.satisfies_and M _ ψ χ).mp hw0).2
  have hχ_keep : ∀ u : ULift.{w} (Fin 4), u.down ≠ 3 → χ.Satisfies M u := by
    intro u hu3
    rw [hgf M u]
    intro x hx
    have hxab : x ≠ a ∧ x ≠ b := by
      have hx' := (Finset.mem_sdiff.mp hx).2
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx'
      exact hx'
    have hrel0u : M.rel x (ULift.up 0) u := by
      simp only [M, counterModel, counterRel, hxab.1, hxab.2, ↓reduceIte]
      by_cases hxc : x = c
      · simp only [hxc, ↓reduceIte]
        exact Or.inl ⟨by decide, hu3⟩
      · simp only [hxc, ↓reduceIte]
    have hkx0 := (hgf M (ULift.up 0)).mp hχ0 x hx
    rw [ELFormula.satisfies_know] at hkx0 ⊢
    intro v hreluv
    exact hkx0 v ((M.rel_equiv x).trans hrel0u hreluv)
  have hkeep : ∀ u : ULift.{w} (Fin 4), u.down ≠ 3 → (Formula.and ψ χ).Satisfies M u := fun u hu3 ↦
    (Formula.satisfies_and M u ψ χ).mpr ⟨(hψ_iff u).mpr hu3, hχ_keep u hu3⟩
  have hba : b ≠ a := hab.symm
  have hca : c ≠ a := hac.symm
  have hcb : c ≠ b := hbc.symm
  rw [counterGoal, Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_know,
    Formula.satisfies_neg, Formula.satisfies_know, Formula.satisfies_neg, Formula.satisfies_know]
  refine ⟨?_, ?_, ?_⟩
  · intro v hrel
    have hrel' : ULift.up (0 : Fin 4) = v.1 ∨ v.1.down = 3 := by
      have hr := (Formula.update_rel M (.and ψ χ) ⟨ULift.up 0, hw0⟩ b _ v).mp hrel
      simpa [M, counterModel, counterRel, hba] using hr
    have hvψ : ψ.Satisfies M v.1 := ((Formula.satisfies_and M v.1 ψ χ).mp v.2).1
    have hv3 : v.1.down ≠ 3 := (hψ_iff v.1).mp hvψ
    have hv0 : v.1.down = 0 := by
      rcases hrel' with h | h
      · exact (congrArg ULift.down h).symm
      · exact False.elim (hv3 h)
    have hsat : (Formula.and (.atom p) (.and (.atom q) (.atom r))).Satisfies M v.1 :=
      (counterModel_pqr_iff hpq hpr hqr v.1).mpr hv0
    rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
      Formula.satisfies_atom, Formula.satisfies_atom] at hsat ⊢
    simpa [Formula.mem_update_val] using hsat
  · intro hk
    have h2in : (Formula.and ψ χ).Satisfies M (ULift.up 2) := hkeep (ULift.up 2) (by decide)
    have hrel02 : (Formula.update M (.and ψ χ) ⟨ULift.up 0, hw0⟩).rel a
        ⟨ULift.up 0, hw0⟩ ⟨ULift.up 2, h2in⟩ := by
      rw [Formula.update_rel]
      simp [M, counterModel, counterRel]
    have hsat := hk ⟨ULift.up 2, h2in⟩ hrel02
    rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
      Formula.satisfies_atom, Formula.satisfies_atom, Formula.mem_update_val,
      Formula.mem_update_val, Formula.mem_update_val] at hsat
    have hpqr : (Formula.and (.atom p) (.and (.atom q) (.atom r))).Satisfies M (ULift.up 2) := by
      rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
        Formula.satisfies_atom, Formula.satisfies_atom]
      exact hsat
    exact (by decide : (2 : Fin 4) ≠ 0) ((counterModel_pqr_iff hpq hpr hqr (ULift.up 2)).mp hpqr)
  · intro hk
    have h1in : (Formula.and ψ χ).Satisfies M (ULift.up 1) := hkeep (ULift.up 1) (by decide)
    have hrel01 : (Formula.update M (.and ψ χ) ⟨ULift.up 0, hw0⟩).rel c
        ⟨ULift.up 0, hw0⟩ ⟨ULift.up 1, h1in⟩ := by
      rw [Formula.update_rel]
      simp [M, counterModel, counterRel, hca, hcb]
    have hsat := hk ⟨ULift.up 1, h1in⟩ hrel01
    rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
      Formula.satisfies_atom, Formula.satisfies_atom, Formula.mem_update_val,
      Formula.mem_update_val, Formula.mem_update_val] at hsat
    have hpqr : (Formula.and (.atom p) (.and (.atom q) (.atom r))).Satisfies M (ULift.up 1) := by
      rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
        Formula.satisfies_atom, Formula.satisfies_atom]
      exact hsat
    exact (by decide : (1 : Fin 4) ≠ 0) ((counterModel_pqr_iff hpq hpr hqr (ULift.up 1)).mp hpqr)

/-- Second half of Proposition 2.14 (`main.tex:415-417`): in `counterModel` at state `pqr` (`0`),
sequential coalition announcements by `{a}` then `{b}` fail to enforce `counterGoal`:
`(M, pqr) ⊭ ⟨[{a}]⟩⟨[{b}]⟩ φ`. -/
theorem counterModel_not_satisfies_seq [Finite A] [DecidableEq A] [Nonempty P]
    {a b c : A} {p q r : P}
    (hab : a ≠ b) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (Formula.coalAnnDual {a} (.coalAnnDual {b} (counterGoal a b c p q r))).Satisfies
      (counterModel.{u, v, w} a b c p q r) (ULift.up 0) := by
  let _ : Fintype A := Fintype.ofFinite A
  let M := counterModel.{u, v, w} a b c p q r
  rw [Formula.satisfies_coalAnnDual_iff]
  rintro ⟨ψ, _, hall⟩
  let g : A → ELFormula A P := fun x ↦ if x = b then .atom p else ELFormula.top (A := A) (P := P)
  obtain ⟨χ, hχ, hgf⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ {a}) g
  have hba : b ≠ a := hab.symm
  have hbmem : b ∈ Finset.univ \ {a} := by
    simp [hba]
  have hχ0 : χ.Satisfies M (ULift.up 0) := by
    rw [hgf M (ULift.up 0)]
    intro x _
    by_cases hxb : x = b
    · subst hxb
      simp only [g, ↓reduceIte]
      rw [ELFormula.satisfies_know]
      intro v hrel
      have hrel' : ULift.up (0 : Fin 4) = v ∨ v.down = 3 := by
        simpa [M, counterModel, counterRel, hba] using hrel
      have hv2 : v.down ≠ 2 := by
        rcases hrel' with h | h
        · rw [← congrArg ULift.down h]; decide
        · rw [h]; decide
      have hpv : (Formula.atom p).Satisfies M v := (counterModel_atom_p v).mpr hv2
      rw [← ELFormula.toFormula_atom] at hpv
      exact (Formula.satisfies_elToFormula M (.atom p) v).mp hpv
    · simpa only [g, hxb, ↓reduceIte] using ELFormula.satisfies_know_top M (ULift.up 0) x
  have hχ_not2 : ¬ χ.Satisfies M (ULift.up 2) := by
    intro h2
    have hkb : (ELFormula.know b (.atom p)).Satisfies M (ULift.up 2) := by
      have := (hgf M (ULift.up 2)).mp h2 b hbmem
      simpa only [g, ↓reduceIte] using this
    rw [ELFormula.satisfies_know] at hkb
    have hp2 : (ELFormula.atom p).Satisfies M (ULift.up 2) :=
      hkb (ULift.up 2) ((M.rel_equiv b).refl (ULift.up 2))
    have hp2' : (Formula.atom p).Satisfies M (ULift.up 2) := by
      rw [← ELFormula.toFormula_atom]
      exact (Formula.satisfies_elToFormula M (.atom p) (ULift.up 2)).mpr hp2
    exact (counterModel_atom_p (ULift.up 2)).mp hp2' rfl
  have h1 := (Formula.satisfies_and M _ _ _).mp (hall χ hχ)
  have hw0 : (Formula.and ψ χ).Satisfies M (ULift.up 0) :=
    (Formula.satisfies_and M _ ψ χ).mpr ⟨h1.1, hχ0⟩
  have hstep := (Formula.satisfies_pubAnn M _ _ _).mp h1.2 hw0
  rw [Formula.satisfies_coalAnnDual_iff] at hstep
  rcases hstep with ⟨ψ', _, hall'⟩
  obtain ⟨χ', hχ', hχ'_iff⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w}
      (Finset.univ \ {b}) (fun _ ↦ ELFormula.top (A := A) (P := P))
  have h2 := (Formula.satisfies_and _ _ _ _).mp (hall' χ' hχ')
  have hχ'0 : χ'.Satisfies (Formula.update M (.and ψ χ) ⟨ULift.up 0, hw0⟩) ⟨ULift.up 0, hw0⟩ :=
    (hχ'_iff _ _).mpr fun x _ ↦ ELFormula.satisfies_know_top _ _ x
  have hw1 : (Formula.and ψ' χ').Satisfies (Formula.update M (.and ψ χ) ⟨ULift.up 0, hw0⟩)
      ⟨ULift.up 0, hw0⟩ :=
    (Formula.satisfies_and _ _ _ _).mpr ⟨h2.1, hχ'0⟩
  have hgoal := (Formula.satisfies_pubAnn _ _ _ _).mp h2.2 hw1
  rw [counterGoal, Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_neg] at hgoal
  apply hgoal.2.1
  rw [Formula.satisfies_know]
  intro v hrel
  have hrel1 : M.rel a (ULift.up 0) v.1.1 := by
    have hr1 := (Formula.update_rel _ _ _ a _ v).mp hrel
    exact (Formula.update_rel M _ _ a _ v.1).mp hr1
  have hrel' : ULift.up (0 : Fin 4) = v.1.1 ∨ v.1.1.down = 2 := by
    simpa [M, counterModel, counterRel] using hrel1
  have hvχ : χ.Satisfies M v.1.1 := ((Formula.satisfies_and M v.1.1 ψ χ).mp v.1.2).2
  have hv0 : v.1.1.down = 0 := by
    rcases hrel' with h | h
    · exact (congrArg ULift.down h).symm
    · have hv_eq : v.1.1 = ULift.up 2 := by
        cases v_w : v.1.1 with
        | up i =>
            rw [v_w] at h
            simp only at h
            rw [h]
      exact False.elim (hχ_not2 (hv_eq ▸ hvχ))
  have hsat : (Formula.and (.atom p) (.and (.atom q) (.atom r))).Satisfies M v.1.1 :=
    (counterModel_pqr_iff hpq hpr hqr v.1.1).mpr hv0
  rw [Formula.satisfies_and, Formula.satisfies_and, Formula.satisfies_atom,
    Formula.satisfies_atom, Formula.satisfies_atom] at hsat ⊢
  simpa [Formula.mem_update_val] using hsat

/-- Splitting a coalition announcement into consecutive sub-coalition announcements is not valid:
`⊭ ⟨[G ∪ H]⟩ φ → ⟨[G]⟩⟨[H]⟩ φ` (Proposition 2.14, `prop:calcounter`, `main.tex:383-418`). -/
theorem not_valid_coalAnnDual_union_imp_seq [Finite A] [DecidableEq A] [Nonempty P]
    {a b c : A} {p q r : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Formula.Valid.{u, v, w}
        (.imp (.coalAnnDual ({a} ∪ {b}) (counterGoal a b c p q r))
          (.coalAnnDual {a} (.coalAnnDual {b} (counterGoal a b c p q r)))) := by
  intro hval
  have hinst := hval (ULift.{w} (Fin 4)) (counterModel.{u, v, w} a b c p q r) (ULift.up 0)
  rw [Formula.satisfies_imp] at hinst
  exact counterModel_not_satisfies_seq hab hpq hpr hqr
    (hinst (counterModel_satisfies_union hab hac hbc hpq hpr hqr))

/-- The converse of Proposition 2.13 is not valid:
`⊭ [⟨A \ (G ∪ H)⟩] φ → ⟨[G]⟩⟨[H]⟩ φ` (Corollary, `main.tex:423-425`). -/
theorem not_valid_coalAnn_compl_union_imp_seq [Fintype A] [DecidableEq A] [Nonempty P]
    {a b c : A} {p q r : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Formula.Valid.{u, v, w}
        (.imp (.coalAnn (Finset.univ \ ({a} ∪ {b})) (counterGoal a b c p q r))
          (.coalAnnDual {a} (.coalAnnDual {b} (counterGoal a b c p q r)))) := by
  intro hval
  have hinst := hval (ULift.{w} (Fin 4)) (counterModel.{u, v, w} a b c p q r) (ULift.up 0)
  rw [Formula.satisfies_imp] at hinst
  have hunion := counterModel_satisfies_union.{u, v, w} hab hac hbc hpq hpr hqr
  have hcompl :
      (Formula.coalAnn (Finset.univ \ ({a} ∪ {b})) (counterGoal a b c p q r)).Satisfies
        (counterModel.{u, v, w} a b c p q r) (ULift.up 0) :=
    (Formula.satisfies_imp _ _ _ _).mp
      (valid_coalAnnDual_imp_coalAnn_compl ({a} ∪ {b}) (counterGoal a b c p q r) _ _ _) hunion
  exact counterModel_not_satisfies_seq hab hpq hpr hqr (hinst hcompl)

end Counterexample

end Papers.arxiv_1810_02769
