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

public import Papers.arxiv_1809_09782.Counterexamples
public import Papers.arxiv_1809_09782.CompletionVMonoidalUniversal

/-!
# Theorem 8.3 Fails for Closed but not Centrally Closed `D`

Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`) of Morrison–Penneys–Plavnik
(`arXiv:1809.09782v1`) is formalized as `universalPropertyForVMonoidal` under the hypothesis
`IsCentralClosedVMonoidal V D` (closedness together with invertibility of the canonical
half-braiding). This module shows that the hypothesis cannot be weakened to plain closedness
(even together with tensoredness).

We take `V = BoolPoset`, `C = D = Mono3` (from `Counterexamples.lean`), and `F = id`. `Mono3` is
closed and tensored (`mono3_isClosed_and_tensored`), with explicit tensoring
`mono3TensorLeftVFun a` (`false ↦ c0`, `true ↦ a`) and `mono3TensorLeftVAdj a`.
`mono3_universalProperty_fails` shows that no tensored strong `V`-monoidal functor
`F̄ : Completion BoolPoset Mono3 → Mono3` satisfies `id ≅ I ∘ F̄`.

The argument: `σ` forces `F̄(c1 ◀ true) = c1`; tensoredness of `F̄` forces
`F̄(c1 ◀ false) = F̄(c1 ◀ true) ◁ false = c0`; in the completion
`(c1 ◀ false) ⊗ (c1 ◀ true) = c1 ◀ false`, so strong monoidality gives an isomorphism
`c0 ≅ c0 ⊗ c1 = c1` in the poset `Mono3`, which is impossible.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory

section CompletionCounterexample

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- `Mono3` is closed and tensored over `BoolPoset` (but not centrally closed, see
`mono3_not_isCentralClosedVMonoidal`). -/
theorem mono3_isClosed_and_tensored :
    IsClosedVMonoidal BoolPoset Mono3 ∧ IsTensored BoolPoset Mono3 :=
  ⟨mono3_isClosedVMonoidal, mono3_isTensored⟩

/-- Explicit tensoring `a ◁ - : BoolPoset → Mono3` (`false ↦ c0`, `true ↦ a`). -/
@[expose]
def mono3TensorLeftVFun (a : Mono3) : EnrichedFunctor BoolPoset BoolPoset Mono3 where
  obj v := if v.val then a else .c0
  map u v := ⟨by
    cases u with | mk bu => cases v with | mk bv =>
    cases bu <;> cases bv <;> cases a <;> decide⟩
  map_id _ := boolPoset_hom_ext _ _
  map_comp _ _ _ := boolPoset_hom_ext _ _

/-- The `BoolPoset`-adjunction `a ◁ - ⊣_V Mono3(a → -)` exhibiting `Mono3` as tensored. -/
@[expose]
def mono3TensorLeftVAdj (a : Mono3) :
    VAdjunction (mono3TensorLeftVFun a) (vRepFunctor BoolPoset Mono3 a) where
  homIso v b :=
    { hom := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
      inv := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
      hom_inv_id := boolPoset_hom_ext _ _
      inv_hom_id := boolPoset_hom_ext _ _ }
  naturality_left _ _ _ := boolPoset_hom_ext _ _
  naturality_right _ _ _ := boolPoset_hom_ext _ _

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`) fails for closed `D`**: For `V = BoolPoset`,
`C = D = Mono3` (closed and tensored, `mono3_isClosed_and_tensored`, but not centrally closed)
and `F = id`, there is no `V`-monoidal functor `F̄ : Completion V Mono3 → Mono3` which is
tensored (with respect to the completion's tensoring and the tensoring `mono3TensorLeftVFun` of
`Mono3`) and admits a `V`-monoidal natural isomorphism `id ≅ I ∘ F̄`. Hence the hypothesis
`IsCentralClosedVMonoidal V D` of `universalPropertyForVMonoidal` cannot be weakened to
`IsClosedVMonoidal V D`. -/
theorem mono3_universalProperty_fails :
    let L_D := fun d : Mono3 =>
      (vhatForgetEquiv BoolPoset).inverse ⋙ (mono3TensorLeftVFun d).forget
    let adj_D := fun d : Mono3 => underlyingAdjOfVRepVAdj (mono3TensorLeftVAdj d)
    ¬ ∃ (Fbar : VMonoidalFunctor BoolPoset (Completion BoolPoset Mono3) Mono3),
      IsTensoredVFunctor completionLeftFunctor completionLeftAdj L_D adj_D Fbar.toVFunctor ∧
      Nonempty (VMonoidalNatIso (VMonoidalFunctor.id BoolPoset Mono3)
        ((inclusionVMonoidalFunctor BoolPoset Mono3).comp Fbar)) := by
  intro L_D adj_D
  rintro ⟨Fbar, hT, ⟨σ⟩⟩
  -- `y = c1 ◀ true = I(c1)` and `x = c1 ◀ false = L_y(false)`; note `x ⊗ y = x` definitionally.
  let y : Completion BoolPoset Mono3 := Completion.mk .c1 ⟨true⟩
  let x : Completion BoolPoset Mono3 := Completion.mk .c1 ⟨false⟩
  -- `σ_{c1} : c1 ⟶ F̄(y)`.
  have h1 : Mono3.leBool .c1 (Fbar.toVFunctor.obj y) = true :=
    (σ.toVNatIso.hom.app Mono3.c1).down rfl
  -- Inverse of the laxitor `μ^{F̄}_{y, false} : F̄(y) ◁ false = c0 ⟶ F̄(x)`.
  have h2 : Mono3.leBool (Fbar.toVFunctor.obj x) .c0 = true :=
    (ForgetEnrichment.homTo BoolPoset (@inv _ _ _ _ (enrichedLaxitor completionLeftFunctor
      completionLeftAdj L_D adj_D Fbar.toVFunctor (ForgetEnrichment.of BoolPoset y)
      ⟨false⟩) (hT _ _))).down rfl
  -- Inverse of the tensorator `ν_{x,y} : F̄(x ⊗ y) ≅ F̄(x) ⊗ F̄(y)`.
  have h3 : Mono3.leBool ((Fbar.toVFunctor.obj x).mul (Fbar.toVFunctor.obj y))
      (Fbar.toVFunctor.obj x) = true :=
    (ForgetEnrichment.homTo BoolPoset (Fbar.vTensorIso x y).inv).down rfl
  revert h1 h2 h3
  generalize Fbar.toVFunctor.obj x = b
  generalize Fbar.toVFunctor.obj y = a
  cases a <;> cases b <;> decide

end CompletionCounterexample

end Papers.arxiv_1809_09782
