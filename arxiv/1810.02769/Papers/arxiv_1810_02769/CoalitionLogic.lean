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

public import Papers.arxiv_1810_02769.Completeness
public import Papers.arxiv_1810_02769.Properties
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Fintype.EquivFin

/-!
# Coalition Logic Subsumption (Appendix A) and Intended-Domain Non-Vacuity Witnesses

This module formalizes Appendix A (`main.tex:623-674`) of Rustam Galimullin and Natasha Alechina,
"Coalition and Group Announcement Logic" (`arXiv:1810.02769`), proving that `CoRGAL` subsumes
Pauly's Coalition Logic (`CL`), together with concrete intended-domain non-vacuity witnesses for
the main structures and theorems.

## Main definitions

- `CLProvable`: axiomatisation of Coalition Logic `CL` with axioms `C0`–`C5` and rules `R0`, `R1`
  (Definition A.1, `main.tex:625-649`).

## Main results

- `valid_c1`, `valid_c2`, `valid_c3`, `valid_c4`, `valid_c5`, `sound_cl_r1`: validity of all
  Coalition Logic axioms and validity preservation of its inference rules (`main.tex:657-674`).
- `cl_sound`: soundness of `CL` with respect to `CoRGAL` epistemic models.
- `corgal_contains_cl`: every theorem of `CL` is a theorem of `CoRGAL` (Proposition A.2,
  `main.tex:651-674`).
- `corgal_nonvacuity_witness`: concrete joint non-vacuity witness on a 3-agent, 3-proposition
  domain.
-/

public section

namespace Papers.arxiv_1810_02769

universe u v w

section CoalitionLogic

variable {A : Type u} {P : Type v}

/-- Derivability in Coalition Logic (`CL`) embedded into `L_CoRGAL` via `⟨[G]⟩`
(Definition A.1, `main.tex:625-649`). -/
inductive CLProvable [Fintype A] [DecidableEq A] [Nonempty P] : Formula A P → Prop
  | c0 {φ : Formula A P} : Formula.IsPropTautology φ → CLProvable φ
  | c1 (G : Finset A) : CLProvable (.neg (.coalAnnDual G Formula.bot))
  | c2 (G : Finset A) : CLProvable (.coalAnnDual G Formula.top)
  | c3 (φ : Formula A P) :
      CLProvable (.imp (.neg (.coalAnnDual (∅ : Finset A) (.neg φ))) (.coalAnnDual Finset.univ φ))
  | c4 (G : Finset A) (φ ψ : Formula A P) :
      CLProvable (.imp (.coalAnnDual G (.and φ ψ)) (.coalAnnDual G φ))
  | c5 (G H : Finset A) (φ ψ : Formula A P) :
      Disjoint G H →
      CLProvable (.imp (.and (.coalAnnDual G φ) (.coalAnnDual H ψ))
        (.coalAnnDual (G ∪ H) (.and φ ψ)))
  | r0 {φ ψ : Formula A P} : CLProvable φ → CLProvable (.imp φ ψ) → CLProvable ψ
  | r1 (G : Finset A) {φ ψ : Formula A P} :
      CLProvable (.iff φ ψ) → CLProvable (.iff (.coalAnnDual G φ) (.coalAnnDual G ψ))

/-- Validity of Coalition Logic axiom `(C1)`: `¬⟨[G]⟩ ⊥` (`main.tex:661`). -/
theorem valid_c1 [Finite A] [Nonempty P] (G : Finset A) :
    Formula.Valid.{u, v, w} (.neg (.coalAnnDual G (Formula.bot (A := A) (P := P)))) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro W M w
  rw [Formula.satisfies_neg, Formula.satisfies_coalAnnDual_iff]
  rintro ⟨ψ, _, hall⟩
  obtain ⟨χ, hχ, hχ_iff⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w}
      (Finset.univ \ G) (fun _ ↦ ELFormula.top (A := A) (P := P))
  have h1 := (Formula.satisfies_and M w _ _).mp (hall χ hχ)
  have hχw : χ.Satisfies M w :=
    (hχ_iff M w).mpr fun a _ ↦ ELFormula.satisfies_know_top M w a
  have hw : (Formula.and ψ χ).Satisfies M w := (Formula.satisfies_and M w ψ χ).mpr ⟨h1.1, hχw⟩
  exact Formula.not_satisfies_bot _ _ ((Formula.satisfies_pubAnn M w _ _).mp h1.2 hw)

/-- Validity of Coalition Logic axiom `(C2)`: `⟨[G]⟩ ⊤` (`main.tex:663`). -/
theorem valid_c2 [Finite A] [Nonempty P] (G : Finset A) :
    Formula.Valid.{u, v, w} (.coalAnnDual G (Formula.top (A := A) (P := P))) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro W M w
  rw [Formula.satisfies_coalAnnDual_iff]
  obtain ⟨ψ, hψ, hψ_iff⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w}
      G (fun _ ↦ ELFormula.top (A := A) (P := P))
  refine ⟨ψ, hψ, fun χ _ ↦ ?_⟩
  rw [Formula.satisfies_and]
  refine ⟨(hψ_iff M w).mpr fun a _ ↦ ELFormula.satisfies_know_top M w a, ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro _
  exact Formula.satisfies_top _ _

/-- Validity of Coalition Logic axiom `(C3)`: `¬⟨[∅]⟩ ¬φ → ⟨[A]⟩ φ` (`main.tex:665`). -/
theorem valid_c3 [Fintype A] [Nonempty P] (φ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.imp (.neg (.coalAnnDual (∅ : Finset A) (.neg φ))) (.coalAnnDual Finset.univ φ)) := by
  classical
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_neg, Formula.coalAnnDual_eq,
    Formula.satisfies_neg, not_not, Formula.satisfies_coalAnn_iff,
    Formula.satisfies_coalAnnDual_iff]
  intro h
  obtain ⟨ψ₀, hψ₀, hψ₀_iff⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w}
      (∅ : Finset A) (fun _ ↦ ELFormula.top (A := A) (P := P))
  obtain ⟨χ, hχ, hχsat⟩ := h ψ₀ hψ₀
  have hdiff : Finset.univ \ (∅ : Finset A) = Finset.univ := Finset.sdiff_empty
  rw [hdiff] at hχ
  have hψ₀_true : ∀ v, ψ₀.Satisfies M v := fun v ↦
    (hψ₀_iff M v).mpr fun a ha ↦ False.elim (Finset.notMem_empty a ha)
  rw [Formula.satisfies_imp, Formula.satisfies_pubAnnDual] at hχsat
  obtain ⟨hw₁, hnnφ⟩ := hχsat (hψ₀_true w)
  have hφ₁ : φ.Satisfies (Formula.update M (.and ψ₀ χ) ⟨w, hw₁⟩) ⟨w, hw₁⟩ := by
    rw [Formula.satisfies_neg, Formula.satisfies_neg, not_not] at hnnφ
    exact hnnφ
  have hχw : χ.Satisfies M w := ((Formula.satisfies_and M w ψ₀ χ).mp hw₁).2
  refine ⟨χ, hχ, fun θ hθ ↦ ?_⟩
  have hcompl : Finset.univ \ (Finset.univ : Finset A) = ∅ := Finset.sdiff_self Finset.univ
  rw [hcompl] at hθ
  obtain ⟨fθ, hfθ⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hθ
  have hθ_true : ∀ v, θ.Satisfies M v := fun v ↦
    (hfθ M v).mpr fun a ha ↦ False.elim (Finset.notMem_empty a ha)
  rw [Formula.satisfies_and]
  refine ⟨hχw, ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro hw₂
  have hS : ∀ v, (Formula.and ψ₀ χ).Satisfies M v ↔ (Formula.and χ θ).Satisfies M v := fun v ↦ by
    rw [Formula.satisfies_and, Formula.satisfies_and]
    exact ⟨fun hv ↦ ⟨hv.2, hθ_true v⟩, fun hv ↦ ⟨hψ₀_true v, hv.1⟩⟩
  exact (Formula.satisfies_submodel_congr M hS w hw₁ hw₂ φ).mp hφ₁

/-- Validity of Coalition Logic axiom `(C4)`: `⟨[G]⟩ (φ ∧ ψ) → ⟨[G]⟩ φ` (`main.tex:667`). -/
theorem valid_c4 [Finite A] [Nonempty P] (G : Finset A) (φ ψ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.coalAnnDual G (.and φ ψ)) (.coalAnnDual G φ)) := by
  apply valid_coalAnnDual_mono G
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_and]
  exact fun h ↦ h.1

/-- Validity of Coalition Logic axiom `(C5)`: if `G ∩ H = ∅`, then
`⟨[G]⟩ φ ∧ ⟨[H]⟩ ψ → ⟨[G ∪ H]⟩ (φ ∧ ψ)` (`main.tex:669-671`). -/
theorem valid_c5 [Finite A] [DecidableEq A] [Nonempty P] (G H : Finset A)
    (φ ψ : Formula A P) (hdisj : Disjoint G H) :
    Formula.Valid.{u, v, w}
      (.imp (.and (.coalAnnDual G φ) (.coalAnnDual H ψ))
        (.coalAnnDual (G ∪ H) (.and φ ψ))) := by
  let _ : Fintype A := Fintype.ofFinite A
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_and, Formula.satisfies_coalAnnDual_iff,
    Formula.satisfies_coalAnnDual_iff, Formula.satisfies_coalAnnDual_iff]
  rintro ⟨⟨α, hα, hall₁⟩, ⟨β, hβ, hall₂⟩⟩
  obtain ⟨fG, hfG⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hα
  obtain ⟨fH, hfH⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hβ
  let fGH : A → ELFormula A P := fun a ↦ if a ∈ G then fG a else fH a
  obtain ⟨γ, hγ, hfGH⟩ := Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (G ∪ H) fGH
  have hγ_iff : ∀ v, γ.Satisfies M v ↔ α.Satisfies M v ∧ β.Satisfies M v := fun v ↦ by
    rw [hfGH M v, hfG M v, hfH M v]
    constructor
    · intro h
      refine ⟨fun a haG ↦ ?_, fun a haH ↦ ?_⟩
      · have := h a (Finset.mem_union_left H haG)
        simpa only [fGH, haG, ↓reduceIte] using this
      · have haNotG : a ∉ G := Finset.disjoint_right.mp hdisj haH
        have := h a (Finset.mem_union_right G haH)
        simpa only [fGH, haNotG, ↓reduceIte] using this
    · rintro ⟨hG, hH⟩ a ha
      rcases Finset.mem_union.mp ha with haG | haH
      · simpa only [fGH, haG, ↓reduceIte] using hG a haG
      · have haNotG : a ∉ G := Finset.disjoint_right.mp hdisj haH
        simpa only [fGH, haNotG, ↓reduceIte] using hH a haH
  refine ⟨γ, hγ, fun δ hδ ↦ ?_⟩
  obtain ⟨gδ, hgδ⟩ := Formula.satisfies_of_isGroupAnnouncement.{u, v, w} hδ
  let g₁ : A → ELFormula A P := fun a ↦ if a ∈ H then fH a else gδ a
  let g₂ : A → ELFormula A P := fun a ↦ if a ∈ G then fG a else gδ a
  obtain ⟨χ₁, hχ₁, hg₁⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ G) g₁
  obtain ⟨χ₂, hχ₂, hg₂⟩ :=
    Formula.exists_isGroupAnnouncement_satisfies_iff.{u, v, w} (Finset.univ \ H) g₂
  have hS₁ : ∀ v, (Formula.and α χ₁).Satisfies M v ↔ (Formula.and γ δ).Satisfies M v := fun v ↦ by
    rw [Formula.satisfies_and, Formula.satisfies_and, hγ_iff v, hfG M v, hg₁ M v, hfH M v,
      hgδ M v]
    constructor
    · rintro ⟨hG, hrest⟩
      refine ⟨⟨hG, fun a haH ↦ ?_⟩, fun a haRest ↦ ?_⟩
      · have haNotG : a ∉ G := Finset.disjoint_right.mp hdisj haH
        have := hrest a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotG⟩)
        simpa only [g₁, haH, ↓reduceIte] using this
      · have haNotGH := (Finset.mem_sdiff.mp haRest).2
        simp only [Finset.mem_union, not_or] at haNotGH
        have := hrest a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotGH.1⟩)
        simpa only [g₁, haNotGH.2, ↓reduceIte] using this
    · rintro ⟨⟨hG, hH⟩, hRest⟩
      refine ⟨hG, fun a haNotG ↦ ?_⟩
      by_cases haH : a ∈ H
      · simpa only [g₁, haH, ↓reduceIte] using hH a haH
      · have haRest : a ∈ Finset.univ \ (G ∪ H) := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
          exact ⟨(Finset.mem_sdiff.mp haNotG).2, haH⟩
        simpa only [g₁, haH, ↓reduceIte] using hRest a haRest
  have hS₂ : ∀ v, (Formula.and β χ₂).Satisfies M v ↔ (Formula.and γ δ).Satisfies M v := fun v ↦ by
    rw [Formula.satisfies_and, Formula.satisfies_and, hγ_iff v, hfG M v, hg₂ M v, hfH M v,
      hgδ M v]
    constructor
    · rintro ⟨hH, hrest⟩
      refine ⟨⟨fun a haG ↦ ?_, hH⟩, fun a haRest ↦ ?_⟩
      · have haNotH : a ∉ H := Finset.disjoint_left.mp hdisj haG
        have := hrest a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotH⟩)
        simpa only [g₂, haG, ↓reduceIte] using this
      · have haNotGH := (Finset.mem_sdiff.mp haRest).2
        simp only [Finset.mem_union, not_or] at haNotGH
        have := hrest a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotGH.2⟩)
        simpa only [g₂, haNotGH.1, ↓reduceIte] using this
    · rintro ⟨⟨hG, hH⟩, hRest⟩
      refine ⟨hH, fun a haNotH ↦ ?_⟩
      by_cases haG : a ∈ G
      · simpa only [g₂, haG, ↓reduceIte] using hG a haG
      · have haRest : a ∈ Finset.univ \ (G ∪ H) := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
          exact ⟨haG, (Finset.mem_sdiff.mp haNotH).2⟩
        simpa only [g₂, haG, ↓reduceIte] using hRest a haRest
  have h1 := (Formula.satisfies_and M w _ _).mp (hall₁ χ₁ hχ₁)
  have h2 := (Formula.satisfies_and M w _ _).mp (hall₂ χ₂ hχ₂)
  rw [Formula.satisfies_and]
  refine ⟨(hγ_iff w).mpr ⟨h1.1, h2.1⟩, ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro hwγδ
  have hw₁ : (Formula.and α χ₁).Satisfies M w := (hS₁ w).mpr hwγδ
  have hw₂ : (Formula.and β χ₂).Satisfies M w := (hS₂ w).mpr hwγδ
  have hφ := (Formula.satisfies_pubAnn M w _ _).mp h1.2 hw₁
  have hψ := (Formula.satisfies_pubAnn M w _ _).mp h2.2 hw₂
  rw [Formula.satisfies_and]
  exact ⟨(Formula.satisfies_submodel_congr M hS₁ w hw₁ hwγδ φ).mp hφ,
    (Formula.satisfies_submodel_congr M hS₂ w hw₂ hwγδ ψ).mp hψ⟩

/-- Soundness of Coalition Logic equivalence rule `(R1)`: if `⊨ φ ↔ ψ`, then
`⊨ ⟨[G]⟩ φ ↔ ⟨[G]⟩ ψ` (`main.tex:673`). -/
theorem sound_cl_r1 [Finite A] [Nonempty P] (G : Finset A) {φ ψ : Formula A P}
    (hiff : Formula.Valid.{u, v, w} (.iff φ ψ)) :
    Formula.Valid.{u, v, w} (.iff (.coalAnnDual G φ) (.coalAnnDual G ψ)) := by
  have hmp : Formula.Valid.{u, v, w} (.imp φ ψ) := fun W M w ↦
    (Formula.satisfies_imp M w φ ψ).mpr ((Formula.satisfies_iff M w φ ψ).mp (hiff W M w)).mp
  have hmpr : Formula.Valid.{u, v, w} (.imp ψ φ) := fun W M w ↦
    (Formula.satisfies_imp M w ψ φ).mpr ((Formula.satisfies_iff M w φ ψ).mp (hiff W M w)).mpr
  intro W M w
  rw [Formula.satisfies_iff]
  exact ⟨(Formula.satisfies_imp M w _ _).mp (valid_coalAnnDual_mono G hmp W M w),
    (Formula.satisfies_imp M w _ _).mp (valid_coalAnnDual_mono G hmpr W M w)⟩

/-- Soundness of Coalition Logic `CL` in `CoRGAL` epistemic models across all universes `w`. -/
theorem cl_sound [Fintype A] [DecidableEq A] [Nonempty P] {φ : Formula A P}
    (h : CLProvable φ) : Formula.Valid.{u, v, w} φ := by
  induction h with
  | c0 h => exact Formula.isPropTautology_valid h
  | c1 G => exact valid_c1 G
  | c2 G => exact valid_c2 G
  | c3 φ => exact valid_c3 φ
  | c4 G φ ψ => exact valid_c4 G φ ψ
  | c5 G H φ ψ hdisj => exact valid_c5 G H φ ψ hdisj
  | r0 _ _ ih₁ ih₂ => exact sound_r0 ih₁ ih₂
  | r1 G _ ih => exact sound_cl_r1 G ih

/-- `CoRGAL` subsumes Coalition Logic `CL`: every theorem of `CL` is a theorem of `CoRGAL`
(Proposition A.2, `main.tex:651-674`). -/
theorem corgal_contains_cl [Fintype A] [DecidableEq A] [Nonempty P] [Countable P]
    {φ : Formula A P} (h : CLProvable φ) : Provable φ :=
  completeness (cl_sound h)

end CoalitionLogic

section NonVacuityWitnesses

/-- Concrete intended-domain joint non-vacuity witness on a 3-agent (`Fin 3`), 3-proposition
(`Fin 3`) domain: the canonical model is non-empty, `CoRGAL` is sound and complete and strictly
consistent, `CL` is contained in `CoRGAL`, and the Figure 2 counterexample separates joint and
sequential coalition announcements. -/
theorem corgal_nonvacuity_witness :
    Nonempty (CanonicalWorld (Fin 3) (Fin 3)) ∧
    ¬ Provable (Formula.bot (A := Fin 3) (P := Fin 3)) ∧
    Provable (Formula.coalAnnDual ({(0 : Fin 3)} : Finset (Fin 3))
      (Formula.top (A := Fin 3) (P := Fin 3))) ∧
    ¬ Formula.Valid.{0, 0, 0}
        (.imp (.coalAnnDual ({(0 : Fin 3)} ∪ {1}) (counterGoal (0 : Fin 3) 1 2 (0 : Fin 3) 1 2))
          (.coalAnnDual {0} (.coalAnnDual {1} (counterGoal (0 : Fin 3) 1 2 (0 : Fin 3) 1 2)))) :=
  ⟨canonicalModel.nonempty,
   consistent_corgal,
   corgal_contains_cl (CLProvable.c2 {(0 : Fin 3)}),
   not_valid_coalAnnDual_union_imp_seq (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_1810_02769
