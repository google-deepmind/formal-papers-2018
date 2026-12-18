module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, Julia
   Plavnik, "Completion for braided enriched monoidal categories", arXiv:1809.09782v1,
   https://arxiv.org/abs/1809.09782v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_09782.CompletionVMonoidal
public import Papers.arxiv_1809_09782.ClosedVMonoidalEquiv
public import Papers.arxiv_1809_09782.TensoredVMonoidal
public import Papers.arxiv_1809_09782.Counterexamples

/-!
# Entry Point and Non-Degenerate Witnesses for `arXiv:1809.09782v1`

This module imports all headline results of Morrison–Penneys–Plavnik,
*"Completion for braided enriched monoidal categories"* (`arXiv:1809.09782v1`), together with
formal counterexamples for all three discovered source discrepancies (`Counterexamples.lean`), and
provides concrete, non-degenerate joint-hypothesis witnesses for every headline theorem with
custom predicates or structures.

## Witnesses
- **`Z2Mon` (self-enriched over `Z2Mon`)**: A concrete 2-object (`⟨false⟩ ≠ ⟨true⟩`) rigid
  symmetric monoidal closed category that is simultaneously a tensored, biclosed, rigid
  `Z2Mon`-monoidal category, witnessing joint non-vacuity of the hypotheses of Theorems 1.1, 1.2,
  1.4, 1.5, 1.6 (= 5.12), 6.9, 8.3, 8.5 (= Corollary 1.7), Corollaries 5.16, 5.17, 8.6, 8.7, and
  Proposition 8.10.

Because `Z2Mon` is rigid, every condition in the equivalences of Theorems 1.6 and 8.5 holds for it;
the counterexamples in `Counterexamples.lean` (over `InvSet` and `BoolPoset`) supply non-rigid
instances of the hypotheses of Theorem 4.5 and of Theorem 1.1 with one-sided closure.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

public section

/-! ### Non-Degenerate Joint-Hypothesis Witnesses on `Z2Mon` -/

section Z2MonWitness

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

/-- `Z2Mon` is non-degenerate: it has two distinct objects `⟨false⟩ ≠ ⟨true⟩`. -/
theorem z2Mon_nondegenerate : (⟨false⟩ : Z2Mon) ≠ ⟨true⟩ := by
  intro h
  cases h

/-- Self-enriched `Z2Mon` is a tensored `Z2Mon`-category (`IsTensored Z2Mon Z2Mon`). -/
theorem z2Mon_isTensored : IsTensored Z2Mon Z2Mon := fun a => by
  refine ⟨{
    obj := fun v => a ⊗ v
    map := fun u v => ⟨by
      cases a with | mk ba => cases u with | mk bu => cases v with | mk bv =>
      cases ba <;> cases bu <;> cases bv <;> rfl⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ _ => rfl }, ⟨{
    homIso := fun v b =>
      { hom := ⟨by
          cases a with | mk ba => cases v with | mk bv => cases b with | mk bb =>
          cases ba <;> cases bv <;> cases bb <;> rfl⟩
        inv := ⟨by
          cases a with | mk ba => cases v with | mk bv => cases b with | mk bb =>
          cases ba <;> cases bv <;> cases bb <;> rfl⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
    naturality_left := fun _ _ _ => rfl
    naturality_right := fun _ _ _ => rfl }⟩⟩

/-- Explicit left `Z2Mon`-adjoint `L₁ = id` to `R^{1}` on `Z2Mon`. -/
@[expose]
def z2MonUnitVAdj :
    VAdjunction (EnrichedFunctor.id Z2Mon Z2Mon)
      (vRepFunctor Z2Mon Z2Mon (VMonoidalCategory.vUnit Z2Mon)) where
  homIso v b :=
    { hom := ⟨by cases v with | mk bv => cases b with | mk bb => cases bv <;> cases bb <;> rfl⟩
      inv := ⟨by cases v with | mk bv => cases b with | mk bb => cases bv <;> cases bb <;> rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  naturality_left _ _ _ := rfl
  naturality_right _ _ _ := rfl

/-- Self-enriched `Z2Mon` is a biclosed `Z2Mon`-monoidal category. -/
theorem z2Mon_isBiclosedVMonoidal : IsBiclosedVMonoidal Z2Mon Z2Mon := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine ⟨{
      obj := fun b => a ⊗ b
      map := fun b c => ⟨by
        cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
        cases ba <;> cases bb <;> cases bc <;> rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }, ⟨{
      homIso := fun b c =>
        { hom := ⟨by
            cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
            cases ba <;> cases bb <;> cases bc <;> rfl⟩
          inv := ⟨by
            cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
            cases ba <;> cases bb <;> cases bc <;> rfl⟩
          hom_inv_id := rfl
          inv_hom_id := rfl }
      naturality_left := fun _ _ _ => rfl
      naturality_right := fun _ _ _ => rfl }⟩⟩
  · refine ⟨{
      obj := fun b => a ⊗ b
      map := fun b c => ⟨by
        cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
        cases ba <;> cases bb <;> cases bc <;> rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }, ⟨{
      homIso := fun b c =>
        { hom := ⟨by
            cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
            cases ba <;> cases bb <;> cases bc <;> rfl⟩
          inv := ⟨by
            cases a with | mk ba => cases b with | mk bb => cases c with | mk bc =>
            cases ba <;> cases bb <;> cases bc <;> rfl⟩
          hom_inv_id := rfl
          inv_hom_id := rfl }
      naturality_left := fun _ _ _ => rfl
      naturality_right := fun _ _ _ => rfl }⟩⟩

/-- Joint non-vacuity witness for **Theorems 1.4 & 1.5** (`oplaxVModCorrespondence` and
`strongVModCorrespondence`) on the 2-object rigid category `Z2Mon`. -/
example :
    (⟨false⟩ : Z2Mon) ≠ ⟨true⟩ ∧
      IsOplaxTensored Z2Mon Z2Mon ∧
      IsTensored Z2Mon Z2Mon :=
  ⟨z2Mon_nondegenerate, fun a => ⟨vhatLeftFunctor Z2Mon a, ⟨vhatLeftAdj Z2Mon a⟩⟩,
    z2Mon_isTensored⟩

/-- `Z2Mon` satisfies the hypothesis of the corrected Theorems 1.1 and 1.2. -/
theorem z2Mon_isCentralClosed : IsCentralClosedVMonoidal Z2Mon Z2Mon :=
  z2Mon_isBiclosedVMonoidal.isCentralClosed

/-- Joint non-vacuity witness for **Theorems 1.1 & 1.2** (`closedVMonoidalCorrespondence`,
`rigidVMonoidalCorrespondence`, `tensoredClosedVMonoidalCorrespondence`,
`tensoredRigidVMonoidalCorrespondence`) on `Z2Mon`. -/
example :
    (⟨false⟩ : Z2Mon) ≠ ⟨true⟩ ∧
      Nonempty (ClosedOplaxVMonoidalData.{0, 0, 0} Z2Mon) ∧
      Nonempty (TensoredClosedVMonoidalData.{0, 0, 0} Z2Mon) :=
  ⟨z2Mon_nondegenerate,
    ⟨⟨Z2Mon, inferInstance, inferInstance, z2Mon_isCentralClosed,
      ⟨vhatLeftFunctor Z2Mon (VMonoidalCategory.vUnit Z2Mon),
        ⟨vhatLeftAdj Z2Mon (VMonoidalCategory.vUnit Z2Mon)⟩⟩⟩⟩,
    ⟨⟨Z2Mon, inferInstance, inferInstance, z2Mon_isCentralClosed, z2Mon_isTensored⟩⟩⟩

/-- Joint non-vacuity witness for **Theorem 1.6 (= 5.12), Corollaries 5.16–5.17** and **Section 8**
(**Theorem 8.3**, **Theorem 8.5 / Corollary 1.7**, **Corollaries 8.6–8.7**, **Proposition 8.10**)
on the 2-object rigid `Z2Mon`-monoidal category `Z2Mon`. -/
example :
    (⟨false⟩ : Z2Mon) ≠ ⟨true⟩ ∧
      Nonempty (VEquivalence Z2Mon Z2Mon (Completion Z2Mon Z2Mon)) ∧
      Nonempty (VEquivalence Z2Mon (Completion Z2Mon Z2Mon)
        (Completion Z2Mon (Completion Z2Mon Z2Mon))) ∧
      IsBiclosedVMonoidal Z2Mon (Completion Z2Mon Z2Mon) ∧
      Nonempty (VMonoidalEquivalence Z2Mon Z2Mon (Completion Z2Mon Z2Mon)) ∧
      Nonempty (VMonoidalEquivalence Z2Mon (Completion Z2Mon Z2Mon)
        (Completion Z2Mon (Completion Z2Mon Z2Mon))) := by
  have h1 : Nonempty (VEquivalence Z2Mon Z2Mon (Completion Z2Mon Z2Mon)) := by
    obtain ⟨e, _, _⟩ := self_vEquivalence_completion_of_leftRigid (vTensorLeftVFun
      (EnrichedFunctor.id Z2Mon Z2Mon)) (vTensorLeftVAdj z2Mon_isCentralClosed z2MonUnitVAdj)
    exact ⟨e⟩
  have h2 : Nonempty (VEquivalence Z2Mon (Completion Z2Mon Z2Mon)
      (Completion Z2Mon (Completion Z2Mon Z2Mon))) := by
    obtain ⟨e, _, _⟩ := completion_completion_vEquivalence_of_leftRigid (V := Z2Mon) (C := Z2Mon)
    exact ⟨e⟩
  exact ⟨z2Mon_nondegenerate, h1, h2,
    completion_isBiclosedVMonoidal_of_rigid z2Mon_isBiclosedVMonoidal,
    self_vMonoidalEquiv_completion_of_rigid z2Mon_isCentralClosed z2Mon_isTensored,
    completion_completion_vMonoidalEquiv_of_rigid z2Mon_isBiclosedVMonoidal⟩

/-- Joint non-vacuity witness for **Theorem 8.3** (`universalPropertyForVMonoidal`) and
**Theorem 8.5 / Corollary 1.7** (`vMonoidalComplete_tfae`) on `Z2Mon`. -/
example :
    (∃ Fbar : VMonoidalFunctor Z2Mon (Completion Z2Mon Z2Mon) Z2Mon,
        Nonempty (VMonoidalNatIso (VMonoidalFunctor.id Z2Mon Z2Mon)
          ((inclusionVMonoidalFunctor Z2Mon Z2Mon).comp Fbar))) ∧
      (∀ x : Completion Z2Mon Z2Mon,
        IsIso (ForgetEnrichment.homOf Z2Mon
          ((tauVMonoidalNatTrans z2Mon_isCentralClosed z2MonUnitVAdj).toVNatTrans.app x))) := by
  obtain ⟨Fbar, _, hσ⟩ := universalPropertyForVMonoidal z2Mon_isCentralClosed z2MonUnitVAdj
    (VMonoidalFunctor.id Z2Mon Z2Mon)
  have htfae := vMonoidalComplete_tfae z2Mon_isCentralClosed z2MonUnitVAdj
  have h3 := (htfae.out 1 3).mp (vRepFunctor_isTensored_of_leftRigid
    (vTensorLeftVFun (EnrichedFunctor.id Z2Mon Z2Mon))
    (vTensorLeftVAdj z2Mon_isCentralClosed z2MonUnitVAdj))
  exact ⟨⟨Fbar, hσ⟩, h3⟩

end Z2MonWitness

end

end Papers.arxiv_1809_09782
