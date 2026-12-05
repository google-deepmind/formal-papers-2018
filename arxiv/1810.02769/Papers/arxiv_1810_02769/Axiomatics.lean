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

public import Papers.arxiv_1810_02769.Semantics

/-!
# Axiomatisation, Soundness, and Necessity-Form Monotonicity for CoRGAL

This module formalizes the axiom system for Coalition and Relativised Group Announcement Logic
(`CoRGAL`), soundness of axioms `A0`–`A11` and rules `R0`–`R6`, a compiling counterexample and
sharp repair for the literal rule `(R3)` in `arXiv:1810.02769` (`main.tex:227`), consistency of
`CoRGAL`, the derivable PAL distribution axiom for `[τ]`, and necessity-form monotonicity
(Lemma 2.15 / Lemma B.4) from Section 2.2, Section 2.3, and Appendix B of Rustam Galimullin and
Natasha Alechina, "Coalition and Group Announcement Logic" (`arXiv:1810.02769`).

## Formalization note on rule `(R3)`

In `main.tex:227`, rule `(R3)` is stated as "If `⊢ φ`, then `⊢ [G, χ] φ`" for arbitrary `χ`,
while Definition 2.4 (`main.tex:147`) defines `(M, w) ⊨ [G, χ] φ` as
`(M, w) ⊨ χ ∧ ∀ ψ_G, (M, w) ⊨ [ψ_G ∧ χ] φ`. Consequently, literal `(R3)` fails to preserve
validity (`ruleR3_not_sound` with `φ = ⊤`, `χ = ⊥`) and makes the literal system `LiteralProvable`
inconsistent via `(A0)`, `(R3)`, `(A10)`, and `(R0)` (`literalProvable_bot`). The sharp repair
`(R3')`: "If `⊢ φ`, then `⊢ χ → [G, χ] φ`" is sound (`sound_r3_repaired`) and even derivable from
`(A0)`, `(R0)`, `(R2)`, and `(R5)` (`provable_r3_repaired_from_r2_r5`).

## Main definitions

- `Provable`: repaired `CoRGAL` derivability with sharp rule `(R3')` (Definition 2.5,
  `def::axiomatisation`, `main.tex:192-239`).
- `LiteralProvable`: literal `CoRGAL` derivability with the unguarded `(R3)` from `main.tex:227`.
- `IsSound`, `IsComplete`: soundness and completeness predicates (Definition 2.6,
  `main.tex:243-245`).

## Main results

- `valid_a10`, `valid_a11`: validity of axioms `A10` and `A11` (Proposition 2.7, `prop:validity`,
  `main.tex:249-258`).
- `sound_r3_repaired`, `sound_r4`, `sound_r5`, `sound_r6`: soundness of repaired `(R3')` and
  `(R4)`–`(R6)` (Proposition 2.8 / Proposition B.1, `prop::soundness` / `prop::app1`,
  `main.tex:260-266`, `678-710`).
- `ruleR3_not_sound`, `literalProvable_bot`, `literalProvable_not_sound`: disproof of soundness
  for literal `(R3)` and inconsistency of the literal system.
- `soundness`, `consistent_corgal`: full soundness and consistency of repaired `CoRGAL`.
- `provable_pubAnn_k`: derivability of `[τ](α → β) → ([τ]α → [τ]β)` in `CoRGAL`.
- `necessityForm_mono`: if `⊢ φ → ψ`, then `⊢ η(φ) → η(ψ)` (Lemma 2.15 / Lemma B.4,
  `lemma::2` / `lemma::2app`, `main.tex:433-440`, `758-775`).
-/

public section

namespace Papers.arxiv_1810_02769

universe u v w

section Definitions

variable {A : Type u} {P : Type v}

/-- Soundness of a proof system `S : Formula A P → Prop` with respect to validity in universe `w`
(Definition 2.6, `main.tex:243-245`). -/
@[expose] def IsSound (S : Formula A P → Prop) : Prop :=
  ∀ φ : Formula A P, S φ → Formula.Valid.{u, v, w} φ

/-- Completeness of a proof system `S : Formula A P → Prop` with respect to validity in universe
`w` (Definition 2.6, `main.tex:243-245`). -/
@[expose] def IsComplete (S : Formula A P → Prop) : Prop :=
  ∀ φ : Formula A P, Formula.Valid.{u, v, w} φ → S φ

variable [Fintype A] [DecidableEq A] [Nonempty P]

/-- Derivability in `CoRGAL` (Definition 2.5, `def::axiomatisation`, `main.tex:192-239`), using
the sharp sound repair `(R3')`: `⊢ φ ⇒ ⊢ χ → [G, χ] φ` in place of the unguarded literal `(R3)`.
All other axioms `A0`–`A11` and rules `R0`–`R2`, `R4`–`R6` match the paper verbatim. -/
inductive Provable : Formula A P → Prop
  | a0 {φ : Formula A P} : Formula.IsPropTautology φ → Provable φ
  | a1 (a : A) (φ ψ : Formula A P) :
      Provable (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ)))
  | a2 (a : A) (φ : Formula A P) :
      Provable (.imp (.know a φ) φ)
  | a3 (a : A) (φ : Formula A P) :
      Provable (.imp (.know a φ) (.know a (.know a φ)))
  | a4 (a : A) (φ : Formula A P) :
      Provable (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ))))
  | a5 (φ : Formula A P) (p : P) :
      Provable (.iff (.pubAnn φ (.atom p)) (.imp φ (.atom p)))
  | a6 (φ ψ : Formula A P) :
      Provable (.iff (.pubAnn φ (.neg ψ)) (.imp φ (.neg (.pubAnn φ ψ))))
  | a7 (φ ψ χ : Formula A P) :
      Provable (.iff (.pubAnn φ (.and ψ χ)) (.and (.pubAnn φ ψ) (.pubAnn φ χ)))
  | a8 (φ : Formula A P) (a : A) (ψ : Formula A P) :
      Provable (.iff (.pubAnn φ (.know a ψ)) (.imp φ (.know a (.pubAnn φ ψ))))
  | a9 (φ ψ χ : Formula A P) :
      Provable (.iff (.pubAnn φ (.pubAnn ψ χ)) (.pubAnn (.and φ (.pubAnn φ ψ)) χ))
  | a10 (G : Finset A) (χ φ ψ : Formula A P) :
      Formula.IsGroupAnnouncement G ψ →
      Provable (.imp (.groupAnn G χ φ) (.and χ (.pubAnn (.and ψ χ) φ)))
  | a11 (G : Finset A) (φ ψ : Formula A P) :
      Formula.IsGroupAnnouncement G ψ →
      Provable (.imp (.coalAnn G φ) (.groupAnnDual (Finset.univ \ G) ψ φ))
  | r0 {φ ψ : Formula A P} : Provable φ → Provable (.imp φ ψ) → Provable ψ
  | r1 (a : A) {φ : Formula A P} : Provable φ → Provable (.know a φ)
  | r2 (ψ : Formula A P) {φ : Formula A P} : Provable φ → Provable (.pubAnn ψ φ)
  | r3 (G : Finset A) (χ : Formula A P) {φ : Formula A P} :
      Provable φ → Provable (.imp χ (.groupAnn G χ φ))
  | r4 (G : Finset A) {φ : Formula A P} : Provable φ → Provable (.coalAnn G φ)
  | r5 (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P) :
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        Provable (η.subst (.and χ (.pubAnn (.and ψ χ) φ)))) →
      Provable (η.subst (.groupAnn G χ φ))
  | r6 (η : NecessityForm A P) (G : Finset A) (φ : Formula A P) :
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        Provable (η.subst (.groupAnnDual (Finset.univ \ G) ψ φ))) →
      Provable (η.subst (.coalAnn G φ))

/-- Literal axiom system from `main.tex:192-239`, including the unguarded rule `(R3)`:
`⊢ φ ⇒ ⊢ [G, χ] φ`. Used solely to state and prove the compiling disproof of literal `(R3)`. -/
inductive LiteralProvable : Formula A P → Prop
  | a0 {φ : Formula A P} : Formula.IsPropTautology φ → LiteralProvable φ
  | a1 (a : A) (φ ψ : Formula A P) :
      LiteralProvable (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ)))
  | a2 (a : A) (φ : Formula A P) :
      LiteralProvable (.imp (.know a φ) φ)
  | a3 (a : A) (φ : Formula A P) :
      LiteralProvable (.imp (.know a φ) (.know a (.know a φ)))
  | a4 (a : A) (φ : Formula A P) :
      LiteralProvable (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ))))
  | a5 (φ : Formula A P) (p : P) :
      LiteralProvable (.iff (.pubAnn φ (.atom p)) (.imp φ (.atom p)))
  | a6 (φ ψ : Formula A P) :
      LiteralProvable (.iff (.pubAnn φ (.neg ψ)) (.imp φ (.neg (.pubAnn φ ψ))))
  | a7 (φ ψ χ : Formula A P) :
      LiteralProvable (.iff (.pubAnn φ (.and ψ χ)) (.and (.pubAnn φ ψ) (.pubAnn φ χ)))
  | a8 (φ : Formula A P) (a : A) (ψ : Formula A P) :
      LiteralProvable (.iff (.pubAnn φ (.know a ψ)) (.imp φ (.know a (.pubAnn φ ψ))))
  | a9 (φ ψ χ : Formula A P) :
      LiteralProvable (.iff (.pubAnn φ (.pubAnn ψ χ)) (.pubAnn (.and φ (.pubAnn φ ψ)) χ))
  | a10 (G : Finset A) (χ φ ψ : Formula A P) :
      Formula.IsGroupAnnouncement G ψ →
      LiteralProvable (.imp (.groupAnn G χ φ) (.and χ (.pubAnn (.and ψ χ) φ)))
  | a11 (G : Finset A) (φ ψ : Formula A P) :
      Formula.IsGroupAnnouncement G ψ →
      LiteralProvable (.imp (.coalAnn G φ) (.groupAnnDual (Finset.univ \ G) ψ φ))
  | r0 {φ ψ : Formula A P} : LiteralProvable φ → LiteralProvable (.imp φ ψ) → LiteralProvable ψ
  | r1 (a : A) {φ : Formula A P} : LiteralProvable φ → LiteralProvable (.know a φ)
  | r2 (ψ : Formula A P) {φ : Formula A P} : LiteralProvable φ → LiteralProvable (.pubAnn ψ φ)
  | r3 (G : Finset A) (χ : Formula A P) {φ : Formula A P} :
      LiteralProvable φ → LiteralProvable (.groupAnn G χ φ)
  | r4 (G : Finset A) {φ : Formula A P} : LiteralProvable φ → LiteralProvable (.coalAnn G φ)
  | r5 (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P) :
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        LiteralProvable (η.subst (.and χ (.pubAnn (.and ψ χ) φ)))) →
      LiteralProvable (η.subst (.groupAnn G χ φ))
  | r6 (η : NecessityForm A P) (G : Finset A) (φ : Formula A P) :
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        LiteralProvable (η.subst (.groupAnnDual (Finset.univ \ G) ψ φ))) →
      LiteralProvable (η.subst (.coalAnn G φ))

end Definitions

section ValidityAndSoundness

variable {A : Type u} {P : Type v}

/-- Validity of axiom `A1` (`K_a(φ → ψ) → (K_a φ → K_a ψ)`). -/
theorem valid_a1 (a : A) (φ ψ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_imp, Formula.satisfies_know,
    Formula.satisfies_know, Formula.satisfies_know]
  intro h₁ h₂ v hrel
  exact (Formula.satisfies_imp M v φ ψ).mp (h₁ v hrel) (h₂ v hrel)

/-- Validity of axiom `A2` (`K_a φ → φ`). -/
theorem valid_a2 (a : A) (φ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.know a φ) φ) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_know]
  intro h
  exact h w ((M.rel_equiv a).refl w)

/-- Validity of axiom `A3` (`K_a φ → K_a K_a φ`). -/
theorem valid_a3 (a : A) (φ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.know a φ) (.know a (.know a φ))) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_know, Formula.satisfies_know]
  intro h v hrel₁
  rw [Formula.satisfies_know]
  intro u hrel₂
  exact h u ((M.rel_equiv a).trans hrel₁ hrel₂)

/-- Validity of axiom `A4` (`¬K_a φ → K_a ¬K_a φ`). -/
theorem valid_a4 (a : A) (φ : Formula A P) :
    Formula.Valid.{u, v, w} (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ)))) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_neg, Formula.satisfies_know, Formula.satisfies_know]
  intro h v hrel
  rw [Formula.satisfies_neg]
  intro hv
  apply h
  rw [Formula.satisfies_know] at hv
  intro u hwu
  exact hv u ((M.rel_equiv a).trans ((M.rel_equiv a).symm hrel) hwu)

/-- Validity of axiom `A5` (`[φ]p ↔ (φ → p)`). -/
theorem valid_a5 (φ : Formula A P) (p : P) :
    Formula.Valid.{u, v, w} (.iff (.pubAnn φ (.atom p)) (.imp φ (.atom p))) := by
  intro W M w
  rw [Formula.satisfies_iff, Formula.satisfies_pubAnn, Formula.satisfies_imp]
  constructor
  · intro h hw
    have h' := h hw
    rw [Formula.satisfies_atom, Formula.mem_update_val] at h'
    exact (Formula.satisfies_atom M w p).mpr h'
  · intro h hw
    rw [Formula.satisfies_atom, Formula.mem_update_val]
    exact (Formula.satisfies_atom M w p).mp (h hw)

/-- Validity of axiom `A6` (`[φ]¬ψ ↔ (φ → ¬[φ]ψ)`). -/
theorem valid_a6 (φ ψ : Formula A P) :
    Formula.Valid.{u, v, w} (.iff (.pubAnn φ (.neg ψ)) (.imp φ (.neg (.pubAnn φ ψ)))) := by
  intro W M w
  rw [Formula.satisfies_iff, Formula.satisfies_pubAnn, Formula.satisfies_imp,
    Formula.satisfies_neg, Formula.satisfies_pubAnn]
  constructor
  · intro h hw h'
    exact (Formula.satisfies_neg _ _ _).mp (h hw) (h' hw)
  · intro h hw
    rw [Formula.satisfies_neg]
    intro h'
    exact h hw (fun _ ↦ h')

/-- Validity of axiom `A7` (`[φ](ψ ∧ χ) ↔ ([φ]ψ ∧ [φ]χ)`). -/
theorem valid_a7 (φ ψ χ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.iff (.pubAnn φ (.and ψ χ)) (.and (.pubAnn φ ψ) (.pubAnn φ χ))) := by
  intro W M w
  rw [Formula.satisfies_iff, Formula.satisfies_pubAnn, Formula.satisfies_and,
    Formula.satisfies_pubAnn, Formula.satisfies_pubAnn]
  constructor
  · intro h
    exact ⟨fun hw ↦ ((Formula.satisfies_and _ _ _ _).mp (h hw)).1,
      fun hw ↦ ((Formula.satisfies_and _ _ _ _).mp (h hw)).2⟩
  · intro h hw
    rw [Formula.satisfies_and]
    exact ⟨h.1 hw, h.2 hw⟩

/-- Validity of axiom `A8` (`[φ]K_a ψ ↔ (φ → K_a [φ]ψ)`). -/
theorem valid_a8 (φ : Formula A P) (a : A) (ψ : Formula A P) :
    Formula.Valid.{u, v, w} (.iff (.pubAnn φ (.know a ψ)) (.imp φ (.know a (.pubAnn φ ψ)))) := by
  intro W M w
  rw [Formula.satisfies_iff, Formula.satisfies_pubAnn, Formula.satisfies_imp,
    Formula.satisfies_know]
  constructor
  · intro h hw v hrel
    rw [Formula.satisfies_pubAnn]
    intro hv
    exact (Formula.satisfies_know _ _ _ _).mp (h hw) ⟨v, hv⟩
      ((Formula.update_rel M φ ⟨w, hw⟩ a ⟨w, hw⟩ ⟨v, hv⟩).mpr hrel)
  · intro h hw
    rw [Formula.satisfies_know]
    intro v hrel
    exact (Formula.satisfies_pubAnn M v.1 φ ψ).mp
      (h hw v.1 ((Formula.update_rel M φ ⟨w, hw⟩ a ⟨w, hw⟩ v).mp hrel)) v.2

/-- Validity of axiom `A9` (`[φ][ψ]χ ↔ [φ ∧ [φ]ψ]χ`). -/
theorem valid_a9 (φ ψ χ : Formula A P) :
    Formula.Valid.{u, v, w}
      (.iff (.pubAnn φ (.pubAnn ψ χ)) (.pubAnn (.and φ (.pubAnn φ ψ)) χ)) := by
  intro W M w
  rw [Formula.satisfies_iff, Formula.satisfies_pubAnn, Formula.satisfies_pubAnn]
  constructor
  · intro h hw
    have hw' := (Formula.satisfies_and M w φ (.pubAnn φ ψ)).mp hw
    have hwφ : φ.Satisfies M w := hw'.1
    have hwψ : ψ.Satisfies (Formula.update M φ ⟨w, hwφ⟩) ⟨w, hwφ⟩ :=
      (Formula.satisfies_pubAnn M w φ ψ).mp hw'.2 hwφ
    exact (Formula.satisfies_update_update_iff M w φ ψ χ hwφ hwψ hw).mp
      ((Formula.satisfies_pubAnn _ _ _ _).mp (h hwφ) hwψ)
  · intro h hwφ
    rw [Formula.satisfies_pubAnn]
    intro hwψ
    have hw : (Formula.and φ (.pubAnn φ ψ)).Satisfies M w :=
      (Formula.satisfies_and M w φ (.pubAnn φ ψ)).mpr
        ⟨hwφ, (Formula.satisfies_pubAnn M w φ ψ).mpr fun _ ↦ hwψ⟩
    exact (Formula.satisfies_update_update_iff M w φ ψ χ hwφ hwψ hw).mpr (h hw)

/-- Validity of axiom `A10` (`[G, χ]φ → χ ∧ [ψ_G ∧ χ]φ`)
(Proposition 2.7, `prop:validity`, `main.tex:249-258`). -/
theorem valid_a10 [Nonempty P] (G : Finset A) (χ φ ψ : Formula A P)
    (hψ : Formula.IsGroupAnnouncement G ψ) :
    Formula.Valid.{u, v, w} (.imp (.groupAnn G χ φ) (.and χ (.pubAnn (.and ψ χ) φ))) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_groupAnn_iff, Formula.satisfies_and]
  rintro ⟨hχ, hall⟩
  exact ⟨hχ, hall ψ hψ⟩

/-- Validity of axiom `A11` (`[⟨G⟩]φ → ⟨A \ G, ψ_G⟩ φ`)
(Proposition 2.7, `prop:validity`, `main.tex:249-258`). -/
theorem valid_a11 [Fintype A] [DecidableEq A] [Nonempty P] (G : Finset A) (φ ψ : Formula A P)
    (hψ : Formula.IsGroupAnnouncement G ψ) :
    Formula.Valid.{u, v, w} (.imp (.coalAnn G φ) (.groupAnnDual (Finset.univ \ G) ψ φ)) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_coalAnn_iff_groupAnnDual]
  intro h
  exact h ψ hψ

/-- Soundness of modus ponens `(R0)`. -/
theorem sound_r0 {φ ψ : Formula A P}
    (hφ : Formula.Valid.{u, v, w} φ) (himp : Formula.Valid.{u, v, w} (.imp φ ψ)) :
    Formula.Valid.{u, v, w} ψ := by
  intro W M w
  exact (Formula.satisfies_imp M w φ ψ).mp (himp W M w) (hφ W M w)

/-- Soundness of epistemic necessitation `(R1)`. -/
theorem sound_r1 (a : A) {φ : Formula A P} (hφ : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v, w} (.know a φ) := by
  intro W M w
  rw [Formula.satisfies_know]
  intro v _
  exact hφ W M v

/-- Soundness of public announcement necessitation `(R2)`. -/
theorem sound_r2 (ψ : Formula A P) {φ : Formula A P} (hφ : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v, w} (.pubAnn ψ φ) := by
  intro W M w
  rw [Formula.satisfies_pubAnn]
  intro hw
  exact hφ _ (Formula.update M ψ ⟨w, hw⟩) ⟨w, hw⟩

/-- Soundness of the sharply repaired rule `(R3')`: `⊨ φ ⇒ ⊨ χ → [G, χ] φ`
(repairing Proposition 2.8 / Proposition B.1, `prop::soundness` / `prop::app1`,
`main.tex:260-266`, `678-710`). -/
theorem sound_r3_repaired [Nonempty P] (G : Finset A) (χ : Formula A P) {φ : Formula A P}
    (hφ : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v, w} (.imp χ (.groupAnn G χ φ)) := by
  intro W M w
  rw [Formula.satisfies_imp, Formula.satisfies_groupAnn_iff]
  intro hχ
  refine ⟨hχ, fun ψ _ ↦ ?_⟩
  rw [Formula.satisfies_pubAnn]
  intro hw
  exact hφ _ (Formula.update M (.and ψ χ) ⟨w, hw⟩) ⟨w, hw⟩

/-- Soundness of coalition announcement necessitation `(R4)`
(Proposition 2.8 / Proposition B.1, `prop::soundness` / `prop::app1`,
`main.tex:260-266`, `678-710`). -/
theorem sound_r4 [Nonempty P] (G : Finset A) {φ : Formula A P}
    (hφ : Formula.Valid.{u, v, w} φ) :
    Formula.Valid.{u, v, w} (.coalAnn G φ) :=
  Formula.valid_coalAnn_of_valid G hφ

/-- Pointwise truth preservation of rule `(R5)` for every necessity form `η` and pointed model
`(M, w)` (`main.tex:449`, `687-697`). -/
theorem sound_r5_pointwise [Nonempty P] (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P) :
    ∀ {W : Type w} (M : EpistemicModel A P W) (w : W),
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        (η.subst (.and χ (.pubAnn (.and ψ χ) φ))).Satisfies M w) →
      (η.subst (.groupAnn G χ φ)).Satisfies M w := by
  induction η with
  | hole =>
      intro W M w h
      rw [NecessityForm.subst_hole, Formula.satisfies_groupAnn_iff]
      obtain ⟨ψ₀, hψ₀⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) G
      have h0 := h ψ₀ hψ₀
      rw [NecessityForm.subst_hole, Formula.satisfies_and] at h0
      refine ⟨h0.1, fun ψ hψ ↦ ?_⟩
      have h' := h ψ hψ
      rw [NecessityForm.subst_hole, Formula.satisfies_and] at h'
      exact h'.2
  | imp τ η ih =>
      intro W M w h
      rw [NecessityForm.subst_imp, Formula.satisfies_imp]
      intro hτ
      refine ih M w fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_imp, Formula.satisfies_imp] at h'
      exact h' hτ
  | know a η ih =>
      intro W M w h
      rw [NecessityForm.subst_know, Formula.satisfies_know]
      intro v hrel
      refine ih M v fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_know, Formula.satisfies_know] at h'
      exact h' v hrel
  | pubAnn τ η ih =>
      intro W M w h
      rw [NecessityForm.subst_pubAnn, Formula.satisfies_pubAnn]
      intro hwτ
      refine ih (Formula.update M τ ⟨w, hwτ⟩) ⟨w, hwτ⟩ fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_pubAnn, Formula.satisfies_pubAnn] at h'
      exact h' hwτ

/-- Soundness (validity preservation) of infinitary rule `(R5)`
(Proposition 2.8 / Proposition B.1, `prop::soundness` / `prop::app1`,
`main.tex:260-266`, `687-697`). -/
theorem sound_r5 [Nonempty P] (η : NecessityForm A P) (G : Finset A) (χ φ : Formula A P)
    (h : ∀ ψ, Formula.IsGroupAnnouncement G ψ →
      Formula.Valid.{u, v, w} (η.subst (.and χ (.pubAnn (.and ψ χ) φ)))) :
    Formula.Valid.{u, v, w} (η.subst (.groupAnn G χ φ)) := by
  intro W M w
  exact sound_r5_pointwise η G χ φ M w fun ψ hψ ↦ h ψ hψ W M w

/-- Pointwise truth preservation of rule `(R6)` for every necessity form `η` and pointed model
`(M, w)` (`main.tex:449`, `699-709`). -/
theorem sound_r6_pointwise [Fintype A] [DecidableEq A] [Nonempty P]
    (η : NecessityForm A P) (G : Finset A) (φ : Formula A P) :
    ∀ {W : Type w} (M : EpistemicModel A P W) (w : W),
      (∀ ψ, Formula.IsGroupAnnouncement G ψ →
        (η.subst (.groupAnnDual (Finset.univ \ G) ψ φ)).Satisfies M w) →
      (η.subst (.coalAnn G φ)).Satisfies M w := by
  induction η with
  | hole =>
      intro W M w h
      rw [NecessityForm.subst_hole, Formula.satisfies_coalAnn_iff_groupAnnDual]
      intro ψ hψ
      have h' := h ψ hψ
      rw [NecessityForm.subst_hole] at h'
      exact h'
  | imp τ η ih =>
      intro W M w h
      rw [NecessityForm.subst_imp, Formula.satisfies_imp]
      intro hτ
      refine ih M w fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_imp, Formula.satisfies_imp] at h'
      exact h' hτ
  | know a η ih =>
      intro W M w h
      rw [NecessityForm.subst_know, Formula.satisfies_know]
      intro v hrel
      refine ih M v fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_know, Formula.satisfies_know] at h'
      exact h' v hrel
  | pubAnn τ η ih =>
      intro W M w h
      rw [NecessityForm.subst_pubAnn, Formula.satisfies_pubAnn]
      intro hwτ
      refine ih (Formula.update M τ ⟨w, hwτ⟩) ⟨w, hwτ⟩ fun ψ hψ ↦ ?_
      have h' := h ψ hψ
      rw [NecessityForm.subst_pubAnn, Formula.satisfies_pubAnn] at h'
      exact h' hwτ

/-- Soundness (validity preservation) of infinitary rule `(R6)`
(Proposition 2.8 / Proposition B.1, `prop::soundness` / `prop::app1`,
`main.tex:260-266`, `699-709`). -/
theorem sound_r6 [Fintype A] [DecidableEq A] [Nonempty P]
    (η : NecessityForm A P) (G : Finset A) (φ : Formula A P)
    (h : ∀ ψ, Formula.IsGroupAnnouncement G ψ →
      Formula.Valid.{u, v, w} (η.subst (.groupAnnDual (Finset.univ \ G) ψ φ))) :
    Formula.Valid.{u, v, w} (η.subst (.coalAnn G φ)) := by
  intro W M w
  exact sound_r6_pointwise η G φ M w fun ψ hψ ↦ h ψ hψ W M w

/-- Full soundness of repaired `CoRGAL`: every provable formula is valid across all pointed
epistemic models in every universe `w` (Definition 2.6, Propositions 2.7–2.8). -/
theorem soundness [Fintype A] [DecidableEq A] [Nonempty P] {φ : Formula A P}
    (h : Provable φ) : Formula.Valid.{u, v, w} φ := by
  induction h with
  | a0 h => exact Formula.isPropTautology_valid h
  | a1 a φ ψ => exact valid_a1 a φ ψ
  | a2 a φ => exact valid_a2 a φ
  | a3 a φ => exact valid_a3 a φ
  | a4 a φ => exact valid_a4 a φ
  | a5 φ p => exact valid_a5 φ p
  | a6 φ ψ => exact valid_a6 φ ψ
  | a7 φ ψ χ => exact valid_a7 φ ψ χ
  | a8 φ a ψ => exact valid_a8 φ a ψ
  | a9 φ ψ χ => exact valid_a9 φ ψ χ
  | a10 G χ φ ψ hψ => exact valid_a10 G χ φ ψ hψ
  | a11 G φ ψ hψ => exact valid_a11 G φ ψ hψ
  | r0 _ _ ih₁ ih₂ => exact sound_r0 ih₁ ih₂
  | r1 a _ ih => exact sound_r1 a ih
  | r2 ψ _ ih => exact sound_r2 ψ ih
  | r3 G χ _ ih => exact sound_r3_repaired G χ ih
  | r4 G _ ih => exact sound_r4 G ih
  | r5 η G χ φ _ ih => exact sound_r5 η G χ φ ih
  | r6 η G φ _ ih => exact sound_r6 η G φ ih

/-- Repaired `CoRGAL` satisfies the paper's `IsSound` predicate in every universe `w`. -/
theorem isSound_corgal [Fintype A] [DecidableEq A] [Nonempty P] :
    IsSound.{u, v, w} (Provable (A := A) (P := P)) :=
  fun _ h ↦ soundness h

/-- The one-world trivial epistemic model in universe `w`, witnessing that `⊥` is not valid. -/
def unitModel : EpistemicModel A P (ULift.{w} Unit) where
  nonempty := ⟨ULift.up ()⟩
  rel _ _ _ := True
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  val _ := ∅

/-- Falsum `⊥` is not valid in any universe `w`. -/
theorem not_valid_bot [Nonempty P] : ¬ Formula.Valid.{u, v, w} (Formula.bot (A := A) (P := P)) := by
  intro h
  exact Formula.not_satisfies_bot (unitModel (A := A) (P := P)) (ULift.up ())
    (h (ULift.{w} Unit) unitModel (ULift.up ()))

/-- Repaired `CoRGAL` is consistent: `⊥` is not provable. -/
theorem consistent_corgal [Fintype A] [DecidableEq A] [Nonempty P] :
    ¬ Provable (Formula.bot (A := A) (P := P)) :=
  fun h ↦ not_valid_bot.{u, v, 0} (soundness.{u, v, 0} h)

/-- Counterexample to soundness of the literal unguarded rule `(R3)` from `main.tex:227`
(`⊢ φ ⇒ ⊢ [G, χ] φ`): `⊤` is valid, yet `[G, ⊥] ⊤` fails in every pointed model. -/
theorem ruleR3_not_sound [Nonempty P] (G : Finset A) :
    Formula.Valid.{u, v, w} (Formula.top (A := A) (P := P)) ∧
      ¬ Formula.Valid.{u, v, w}
          (.groupAnn G (Formula.bot (A := A) (P := P)) (Formula.top (A := A) (P := P))) := by
  refine ⟨fun _ M w ↦ Formula.satisfies_top M w, fun h ↦ ?_⟩
  have hsat := h (ULift.{w} Unit) (unitModel (A := A) (P := P)) (ULift.up ())
  rw [Formula.satisfies_groupAnn_iff] at hsat
  exact Formula.not_satisfies_bot unitModel (ULift.up ()) hsat.1

/-- Inconsistency of the literal axiom system `LiteralProvable` (`main.tex:192-239`) due to
unguarded rule `(R3)`: from `⊢ ⊤`, `(R3)` yields `⊢ [∅, ⊥] ⊤`, and `(A10)` extracts `⊢ ⊥`. -/
theorem literalProvable_bot [Fintype A] [DecidableEq A] [Nonempty P] :
    LiteralProvable (Formula.bot (A := A) (P := P)) := by
  have htop : LiteralProvable (Formula.top (A := A) (P := P)) :=
    LiteralProvable.a0 (fun v ↦ Formula.propEval_top v)
  have hgr : LiteralProvable (.groupAnn (∅ : Finset A) Formula.bot Formula.top) :=
    LiteralProvable.r3 ∅ Formula.bot htop
  obtain ⟨ψ, hψ⟩ := Formula.exists_groupAnnouncement (A := A) (P := P) (∅ : Finset A)
  have ha10 := LiteralProvable.a10 (∅ : Finset A) Formula.bot Formula.top ψ hψ
  have hand := LiteralProvable.r0 hgr ha10
  have hproj :
      LiteralProvable (.imp (.and Formula.bot (.pubAnn (.and ψ Formula.bot) Formula.top))
        Formula.bot) :=
    LiteralProvable.a0 (fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_bot]
      simp)
  exact LiteralProvable.r0 hand hproj

/-- Disproof of soundness for the literal axiom system `LiteralProvable` (`main.tex:192-239`)
in every universe `w`. -/
theorem literalProvable_not_sound [Fintype A] [DecidableEq A] [Nonempty P] :
    ¬ IsSound.{u, v, w} (LiteralProvable (A := A) (P := P)) := by
  intro hsound
  exact not_valid_bot.{u, v, w} (hsound Formula.bot literalProvable_bot)

end ValidityAndSoundness

section SyntacticDerivations

variable {A : Type u} {P : Type v} [Fintype A] [DecidableEq A] [Nonempty P]

/-- Propositional modus ponens helper. -/
theorem provable_mp {φ ψ : Formula A P} (h₁ : Provable φ) (h₂ : Provable (.imp φ ψ)) :
    Provable ψ :=
  Provable.r0 h₁ h₂

/-- Propositional reflexivity `⊢ φ → φ`. -/
theorem provable_imp_refl (φ : Formula A P) : Provable (.imp φ φ) :=
  Provable.a0 fun v ↦ by simp

/-- Propositional weakening `⊢ φ → (ψ → φ)`. -/
theorem provable_imp_of_provable {φ : Formula A P} (ψ : Formula A P) (h : Provable φ) :
    Provable (.imp ψ φ) :=
  Provable.r0 h (Provable.a0 fun v ↦ by
    simp only [Formula.propEval_imp]
    cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl)

/-- Propositional transitivity of implication. -/
theorem provable_imp_trans {φ ψ χ : Formula A P}
    (h₁ : Provable (.imp φ ψ)) (h₂ : Provable (.imp ψ χ)) :
    Provable (.imp φ χ) := by
  have htaut : Provable (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
    Provable.a0 fun v ↦ by
      simp only [Formula.propEval_imp]
      cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;>
        cases Formula.propEval v χ <;> rfl
  exact Provable.r0 h₂ (Provable.r0 h₁ htaut)

/-- Conjunction introduction in `CoRGAL`. -/
theorem provable_and_intro {φ ψ : Formula A P} (h₁ : Provable φ) (h₂ : Provable ψ) :
    Provable (.and φ ψ) := by
  have htaut : Provable (.imp φ (.imp ψ (.and φ ψ))) :=
    Provable.a0 fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl
  exact Provable.r0 h₂ (Provable.r0 h₁ htaut)

/-- Left projection from biconditional `⊢ (φ ↔ ψ) → (φ → ψ)`. -/
theorem provable_iff_mp {φ ψ : Formula A P} (h : Provable (.iff φ ψ)) :
    Provable (.imp φ ψ) :=
  Provable.r0 h (Provable.a0 fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]
    cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl)

/-- Right projection from biconditional `⊢ (φ ↔ ψ) → (ψ → φ)`. -/
theorem provable_iff_mpr {φ ψ : Formula A P} (h : Provable (.iff φ ψ)) :
    Provable (.imp ψ φ) :=
  Provable.r0 h (Provable.a0 fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]
    cases Formula.propEval v φ <;> cases Formula.propEval v ψ <;> rfl)

/-- Repaired rule `(R3')` is derivable solely from `(A0)`, `(R0)`, `(R2)`, and `(R5)`. -/
theorem provable_r3_repaired_from_r2_r5 (G : Finset A) (χ : Formula A P) {φ : Formula A P}
    (hφ : Provable φ) : Provable (.imp χ (.groupAnn G χ φ)) := by
  have h := Provable.r5 (.imp χ .hole) G χ φ fun ψ _ ↦ by
    rw [NecessityForm.subst_imp, NecessityForm.subst_hole]
    have hpub : Provable (.pubAnn (.and ψ χ) φ) := Provable.r2 (.and ψ χ) hφ
    have htaut :
        Provable (.imp (.pubAnn (.and ψ χ) φ) (.imp χ (.and χ (.pubAnn (.and ψ χ) φ)))) :=
      Provable.a0 fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]
        cases Formula.propEval v χ <;> cases Formula.propEval v (.pubAnn (.and ψ χ) φ) <;> rfl
    exact Provable.r0 hpub htaut
  simpa only [NecessityForm.subst_imp, NecessityForm.subst_hole] using h

/-- In `CoRGAL`, a false announcement vacuously implies any postcondition: `⊢ ¬τ → [τ] β`. -/
theorem provable_neg_imp_pubAnn (β : Formula A P) :
    ∀ τ : Formula A P, Provable (.imp (.neg τ) (.pubAnn τ β)) := by
  induction β with
  | atom p =>
      intro τ
      have h1 := provable_iff_mpr (Provable.a5 τ p)
      have h2 : Provable (.imp (.neg τ) (.imp τ (.atom p))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg]
          cases Formula.propEval v τ <;> cases Formula.propEval v (.atom p) <;> rfl
      exact provable_imp_trans h2 h1
  | neg ψ _ =>
      intro τ
      have h1 := provable_iff_mpr (Provable.a6 τ ψ)
      have h2 : Provable (.imp (.neg τ) (.imp τ (.neg (.pubAnn τ ψ)))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg]
          cases Formula.propEval v τ <;> cases Formula.propEval v (.pubAnn τ ψ) <;> rfl
      exact provable_imp_trans h2 h1
  | and ψ χ ih₁ ih₂ =>
      intro τ
      have h1 := provable_iff_mpr (Provable.a7 τ ψ χ)
      have h2 :
          Provable (.imp (.imp (.neg τ) (.pubAnn τ ψ))
            (.imp (.imp (.neg τ) (.pubAnn τ χ))
              (.imp (.neg τ) (.and (.pubAnn τ ψ) (.pubAnn τ χ))))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
          cases Formula.propEval v τ <;> cases Formula.propEval v (.pubAnn τ ψ) <;>
            cases Formula.propEval v (.pubAnn τ χ) <;> rfl
      exact provable_imp_trans (Provable.r0 (ih₂ τ) (Provable.r0 (ih₁ τ) h2)) h1
  | know a ψ _ =>
      intro τ
      have h1 := provable_iff_mpr (Provable.a8 τ a ψ)
      have h2 : Provable (.imp (.neg τ) (.imp τ (.know a (.pubAnn τ ψ)))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg]
          cases Formula.propEval v τ <;> cases Formula.propEval v (.know a (.pubAnn τ ψ)) <;> rfl
      exact provable_imp_trans h2 h1
  | pubAnn ψ χ _ ih₂ =>
      intro τ
      have h1 := provable_iff_mpr (Provable.a9 τ ψ χ)
      have h2 : Provable (.imp (.neg τ) (.neg (.and τ (.pubAnn τ ψ)))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
          cases Formula.propEval v τ <;> cases Formula.propEval v (.pubAnn τ ψ) <;> rfl
      exact provable_imp_trans (provable_imp_trans h2 (ih₂ (.and τ (.pubAnn τ ψ)))) h1
  | groupAnn G χ φ ih₁ ih₂ =>
      intro τ
      have h := Provable.r5 (.imp (.neg τ) (.pubAnn τ .hole)) G χ φ fun ψ _ ↦ by
        rw [NecessityForm.subst_imp, NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
        have hχ := ih₁ τ
        have hpubψ : Provable (.imp (.neg τ) (.pubAnn τ (.pubAnn (.and ψ χ) φ))) := by
          have ha9 := provable_iff_mpr (Provable.a9 τ (.and ψ χ) φ)
          have hneg : Provable (.imp (.neg τ) (.neg (.and τ (.pubAnn τ (.and ψ χ))))) :=
            Provable.a0 fun v ↦ by
              simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
              cases Formula.propEval v τ <;>
                cases Formula.propEval v (.pubAnn τ (.and ψ χ)) <;> rfl
          exact provable_imp_trans (provable_imp_trans hneg (ih₂ _)) ha9
        have ha7 := provable_iff_mpr (Provable.a7 τ χ (.pubAnn (.and ψ χ) φ))
        have hcomb :
            Provable (.imp (.imp (.neg τ) (.pubAnn τ χ))
              (.imp (.imp (.neg τ) (.pubAnn τ (.pubAnn (.and ψ χ) φ)))
                (.imp (.neg τ) (.and (.pubAnn τ χ) (.pubAnn τ (.pubAnn (.and ψ χ) φ)))))) :=
          Provable.a0 fun v ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
            cases Formula.propEval v τ <;> cases Formula.propEval v (.pubAnn τ χ) <;>
              cases Formula.propEval v (.pubAnn τ (.pubAnn (.and ψ χ) φ)) <;> rfl
        exact provable_imp_trans (Provable.r0 hpubψ (Provable.r0 hχ hcomb)) ha7
      simpa only [NecessityForm.subst_imp, NecessityForm.subst_pubAnn,
        NecessityForm.subst_hole] using h
  | coalAnn G φ _ =>
      intro τ
      have h := Provable.r6 (.imp (.neg τ) (.pubAnn τ .hole)) G φ fun ψ _ ↦ by
        rw [NecessityForm.subst_imp, NecessityForm.subst_pubAnn, NecessityForm.subst_hole]
        have ha6 := provable_iff_mpr (Provable.a6 τ (.groupAnn (Finset.univ \ G) ψ (.neg φ)))
        have hneg :
            Provable (.imp (.neg τ)
              (.imp τ (.neg (.pubAnn τ (.groupAnn (Finset.univ \ G) ψ (.neg φ)))))) :=
          Provable.a0 fun v ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_neg]
            cases Formula.propEval v τ <;>
              cases Formula.propEval v (.pubAnn τ (.groupAnn (Finset.univ \ G) ψ (.neg φ))) <;> rfl
        exact provable_imp_trans hneg ha6
      simpa only [NecessityForm.subst_imp, NecessityForm.subst_pubAnn,
        NecessityForm.subst_hole] using h

/-- Derivable PAL K-axiom for public announcements:
`⊢ [τ](α → β) → ([τ]α → [τ]β)` (`main.tex:774`). -/
theorem provable_pubAnn_k (τ α β : Formula A P) :
    Provable (.imp (.pubAnn τ (.imp α β)) (.imp (.pubAnn τ α) (.pubAnn τ β))) := by
  have ha6₁ := provable_iff_mp (Provable.a6 τ (.and α (.neg β)))
  have ha7 := provable_iff_mpr (Provable.a7 τ α (.neg β))
  have ha6₂ := provable_iff_mpr (Provable.a6 τ β)
  have hneg := provable_neg_imp_pubAnn β τ
  have hcomb :
      Provable (.imp
        (.imp (.pubAnn τ (.imp α β)) (.imp τ (.neg (.pubAnn τ (.and α (.neg β))))))
        (.imp
          (.imp (.and (.pubAnn τ α) (.pubAnn τ (.neg β))) (.pubAnn τ (.and α (.neg β))))
          (.imp
            (.imp (.imp τ (.neg (.pubAnn τ β))) (.pubAnn τ (.neg β)))
            (.imp
              (.imp (.neg τ) (.pubAnn τ β))
              (.imp (.pubAnn τ (.imp α β)) (.imp (.pubAnn τ α) (.pubAnn τ β))))))) :=
    Provable.a0 fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
      cases Formula.propEval v τ <;>
        cases Formula.propEval v (.pubAnn τ (.imp α β)) <;>
        cases Formula.propEval v (.pubAnn τ (.and α (.neg β))) <;>
        cases Formula.propEval v (.pubAnn τ α) <;>
        cases Formula.propEval v (.pubAnn τ (.neg β)) <;>
        cases Formula.propEval v (.pubAnn τ β) <;> rfl
  exact Provable.r0 hneg (Provable.r0 ha6₂ (Provable.r0 ha7 (Provable.r0 ha6₁ hcomb)))

/-- Monotonicity of necessity forms: if `⊢ φ → ψ`, then `⊢ η(φ) → η(ψ)`
(Lemma 2.15 / Lemma B.4, `lemma::2` / `lemma::2app`, `main.tex:433-440`, `758-775`). -/
theorem necessityForm_mono (η : NecessityForm A P) {φ ψ : Formula A P}
    (h : Provable (.imp φ ψ)) :
    Provable (.imp (η.subst φ) (η.subst ψ)) := by
  induction η with
  | hole =>
      simpa only [NecessityForm.subst_hole] using h
  | imp τ η ih =>
      simp only [NecessityForm.subst_imp]
      have htaut :
          Provable (.imp (.imp (η.subst φ) (η.subst ψ))
            (.imp (.imp τ (η.subst φ)) (.imp τ (η.subst ψ)))) :=
        Provable.a0 fun v ↦ by
          simp only [Formula.propEval_imp]
          cases Formula.propEval v τ <;>
            cases Formula.propEval v (η.subst φ) <;>
            cases Formula.propEval v (η.subst ψ) <;> rfl
      exact Provable.r0 ih htaut
  | know a η ih =>
      simp only [NecessityForm.subst_know]
      exact Provable.r0 (Provable.r1 a ih) (Provable.a1 a (η.subst φ) (η.subst ψ))
  | pubAnn τ η ih =>
      simp only [NecessityForm.subst_pubAnn]
      exact Provable.r0 (Provable.r2 τ ih) (provable_pubAnn_k τ (η.subst φ) (η.subst ψ))

end SyntacticDerivations

end Papers.arxiv_1810_02769
