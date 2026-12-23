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

public import Papers.arxiv_1809_09782.EnrichedOplaxEquiv
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Section 4 and Theorems 1.4–1.5: `V`-Adjunctions, Tensored `V`-Functors, and Strong `V`-Modules

This module formalizes Section 4 and Theorems 1.4 and 1.5 of Morrison–Penneys–Plavnik
(arXiv:1809.09782):

1. **Lemma 4.1 (`laxModuleFunctorOfEnriched`)** and **Theorem 1.4 (`oplaxVModCorrespondence`)**:
   Every `V`-functor `F : C → D` between oplax tensored `V`-categories induces a strongly unital
   lax `V`-module functor `F^V : C^V → D^V`; `V`-equivalences induce `V`-module equivalences;
   and the constructions of Section 3 yield a bijective correspondence (`Equiv` on equivalence
   classes) between oplax tensored `V`-categories and strongly unital oplax right `V`-modules
   with right adjoints.
2. **Section 4.1 (`IsTensoredVFunctor`, Lemmas 4.3–4.4, Theorem 4.5, Corollary 4.6)**:
   An underlying adjunction `L^V ⊣ R^V` between `V`-functors lifts to a `V`-adjunction
   `L ⊣_V R` if and only if `L` is tensored and the unit of `L^V ⊣ R^V` is `V`-natural
   (`vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural`; the paper omits the `V`-naturality
   hypothesis, see `README.md`). Corollary 4.6 specializes this to tensored `V`-categories
   under `[MonoidalClosed V]`.
3. **Section 4.2 (Lemma 4.7, Proposition 4.8)**:
   For `V` closed, the right `V`-module structure on `V̂^V ≃ V` is `u ◁ v = u ⊗ v`, and for a
   tensored `V`-category `C`, `α_{a,u,v} = (μ^{L^a}_{u,v})⁻¹`, so `C^V` is a strong `V`-module.
4. **Section 4.3 (Lemma 4.9, Proposition 4.10, Corollary 4.11)** and **Theorem 1.5
   (`strongVModCorrespondence`)**:
   For a strong right `V`-module `M` with right adjoints, each `L_a = a ◁ -` promotes to a
   tensored `V`-functor `L^a : V̂ → EnrichedOfOplax V M` with `μ^{L^a}_{u,v} = α_{a,u,v}⁻¹`,
   hence `L^a ⊣_V R^a`, restricting Theorem 1.4 to a bijective correspondence between tensored
   `V`-categories and strong right `V`-modules with right adjoints.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace Papers.arxiv_1809_09782

open OplaxRightModule

universe uV vV uC uD uE uM uN

public section

/-! ### Part 1: Lemma 4.1, `V`-equivalences to module equivalences, and Theorem 1.4 -/

section Lemma41AndThm14

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

/-- `V`-functoriality of `ePostComp`. -/
lemma map_ePostComp {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (a b c : C) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    F.map a b ≫ ePostComp (V := V) (F.obj a) (g ≫ F.map b c) =
      ePostComp (V := V) a g ≫ F.map a c := by
  simp only [ePostComp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← Category.id_comp (F.map a b),
    ← tensorHom_comp_tensorHom_assoc, ← F.map_comp, id_tensorHom]

/-- `V`-functoriality of `ePreComp`. -/
lemma map_ePreComp {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (a b c : C) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    F.map b c ≫ ePreComp (V := V) (f ≫ F.map a b) (F.obj c) =
      ePreComp (V := V) f c ≫ F.map a c := by
  simp only [ePreComp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, ← Category.id_comp (F.map b c),
    ← tensorHom_comp_tensorHom_assoc, ← F.map_comp, tensorHom_id]

/-- Typed laxitor `μ^F_{c,v} : (L_D (F c)).obj v ⟶ F^V((L_C c).obj v)` from Lemma 4.1. -/
@[expose]
noncomputable def enrichedLaxitor
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (F : EnrichedFunctor V C D) (c : ForgetEnrichment V C) (v : V) :
    (L_D (F.obj (ForgetEnrichment.to V c))).obj v ⟶
      F.forget.obj ((L_C (ForgetEnrichment.to V c)).obj v) :=
  adjMateSymm adj_D (a := F.obj (ForgetEnrichment.to V c))
    (b := F.forget.obj ((L_C (ForgetEnrichment.to V c)).obj v))
    (adjUnit adj_C (ForgetEnrichment.to V c) v ≫
      F.map (ForgetEnrichment.to V c)
        (ForgetEnrichment.to V ((L_C (ForgetEnrichment.to V c)).obj v)))

/-- Lemma 4.1 (`lem:UnderlyingModuleFunctor`): For oplax tensored `V`-categories `C, D` (with
chosen left adjoints `L_C, L_D`), every `V`-functor `F : C → D` canonically endows
`F.forget : C^V ⥤ D^V` with the structure of a lax `V`-module functor via
`μ^F_{c,v} = adjMateSymm adj_D (η^C_{c,v} ≫ F.map c (c ◁ v))`. -/
@[expose]
noncomputable def laxModuleFunctorOfEnriched
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (F : EnrichedFunctor V C D) :
    @LaxModuleFunctor V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D) := by
  letI instC := oplaxRightModuleOfAdj L_C adj_C
  letI instD := oplaxRightModuleOfAdj L_D adj_D
  refine
    { toFunctor := F.forget
      laxitor := fun c v => enrichedLaxitor L_C adj_C L_D adj_D F c v
      laxitor_natural_left := ?_
      laxitor_natural_right := ?_
      laxitor_assoc := ?_
      laxitor_unit := ?_ }
  · intro c₁ c₂ f v
    let c₁' := ForgetEnrichment.to V c₁
    let c₂' := ForgetEnrichment.to V c₂
    apply adjMate_injective adj_D (a := F.obj c₁')
    rw [adjMate_comp_right, adjMate_comp_right]
    change adjMate adj_D (b := (L_D (F.obj c₂')).obj v) -- unfold adjunction mate/unit
          (adjMateSymm adj_D (b := (L_D (F.obj c₂')).obj v)
            (adjUnit adj_D (F.obj c₂') v ≫
              ePreComp (V := V) (ForgetEnrichment.homTo V f ≫ F.map c₁' c₂') _)) ≫
        ePostComp (V := V) (F.obj c₁') (ForgetEnrichment.homTo V
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c₂').obj v))
            (adjUnit adj_C c₂' v ≫ F.map c₂' (ForgetEnrichment.to V ((L_C c₂').obj v))))) =
      adjMate adj_D (b := F.forget.obj ((L_C c₁').obj v))
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c₁').obj v))
            (adjUnit adj_C c₁' v ≫ F.map c₁' (ForgetEnrichment.to V ((L_C c₁').obj v)))) ≫
        ePostComp (V := V) (F.obj c₁') (ForgetEnrichment.homTo V (adjMateSymm adj_C
          (adjUnit adj_C c₂' v ≫ ePreComp (V := V) (ForgetEnrichment.homTo V f) _)) ≫
            F.map (ForgetEnrichment.to V ((L_C c₁').obj v))
              (ForgetEnrichment.to V ((L_C c₂').obj v)))
    rw [adjMate_adjMateSymm, adjMate_adjMateSymm, Category.assoc, ePreComp_ePostComp,
      reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_D _), Category.assoc, Category.assoc]
    -- Unfold enriched adjunction mate/unit definition.
    change adjUnit adj_C c₂' v ≫ F.map c₂' (ForgetEnrichment.to V ((L_C c₂').obj v)) ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V f ≫ F.map c₁' c₂')
          (F.obj (ForgetEnrichment.to V ((L_C c₂').obj v))) =
      adjUnit adj_C c₁' v ≫ F.map c₁' (ForgetEnrichment.to V ((L_C c₁').obj v)) ≫
        ePostComp (V := V) (F.obj c₁') (ForgetEnrichment.homTo V (adjMateSymm adj_C
          (adjUnit adj_C c₂' v ≫ ePreComp (V := V) (ForgetEnrichment.homTo V f) _)) ≫
          F.map (ForgetEnrichment.to V ((L_C c₁').obj v))
            (ForgetEnrichment.to V ((L_C c₂').obj v)))
    rw [map_ePreComp, map_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_C _),
      Category.assoc]
  · intro c v₁ v₂ g
    let c' := ForgetEnrichment.to V c
    apply adjMate_injective adj_D (a := F.obj c')
    -- Unfold `enrichedLaxitor` definition.
    change adjMate adj_D ((L_D (F.obj c')).map g ≫ enrichedLaxitor L_C adj_C L_D adj_D F c v₂) =
      adjMate adj_D (enrichedLaxitor L_C adj_C L_D adj_D F c v₁ ≫ F.forget.map ((L_C c').map g))
    rw [adjMate_comp_left, adjMate_comp_right]
    change g ≫ adjMate adj_D (b := F.forget.obj ((L_C c').obj v₂)) -- unfold adjunction mate/unit
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c').obj v₂))
            (adjUnit adj_C c' v₂ ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj v₂)))) =
      adjMate adj_D (b := F.forget.obj ((L_C c').obj v₁))
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c').obj v₁))
            (adjUnit adj_C c' v₁ ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj v₁)))) ≫
        ePostComp (V := V) (F.obj c')
          (ForgetEnrichment.homTo V ((L_C c').map g) ≫ F.map _ _)
    rw [adjMate_adjMateSymm, adjMate_adjMateSymm, Category.assoc]
    -- Unfold enriched adjunction mate/unit definition.
    change g ≫ adjUnit adj_C c' v₂ ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj v₂)) =
      adjUnit adj_C c' v₁ ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj v₁)) ≫
        ePostComp (V := V) (F.obj c') (ForgetEnrichment.homTo V ((L_C c').map g) ≫
          F.map (ForgetEnrichment.to V ((L_C c').obj v₁))
            (ForgetEnrichment.to V ((L_C c').obj v₂)))
    rw [map_ePostComp, reassoc_of% (adjUnit_naturality adj_C c' g)]
  · intro c u v
    let c' := ForgetEnrichment.to V c
    let cu := (L_C c').obj u
    let cuv := (L_C (ForgetEnrichment.to V cu)).obj v
    let Fcu := (L_D (F.obj c')).obj u
    apply adjMate_injective adj_D (a := F.obj c')
    rw [adjMate_comp_right, ← Category.assoc, adjMate_comp_right, adjMate_comp_right,
      Category.assoc]
    change adjMate adj_D (b := F.forget.obj ((L_C c').obj (u ⊗ v))) -- unfold adjunction mate/unit
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c').obj (u ⊗ v)))
            (adjUnit adj_C c' (u ⊗ v) ≫
              F.map c' (ForgetEnrichment.to V ((L_C c').obj (u ⊗ v))))) ≫
        ePostComp (V := V) (F.obj c') (ForgetEnrichment.homTo V (adjMateSymm adj_C
          ((adjUnit adj_C c' u ⊗ₘ adjUnit adj_C (ForgetEnrichment.to V cu) v) ≫
            eComp V c' (ForgetEnrichment.to V cu) (ForgetEnrichment.to V cuv))) ≫
          F.map _ (ForgetEnrichment.to V cuv)) =
      adjMate adj_D (adjMateSymm adj_D
          ((adjUnit adj_D (F.obj c') u ⊗ₘ adjUnit adj_D (ForgetEnrichment.to V Fcu) v) ≫
            eComp V (F.obj c') (ForgetEnrichment.to V Fcu) _)) ≫
        ePostComp (V := V) (F.obj c') (ForgetEnrichment.homTo V (adjMateSymm adj_D
          (adjUnit adj_D (F.obj (ForgetEnrichment.to V cu)) v ≫
            ePreComp (V := V) (ForgetEnrichment.homTo V
              (adjMateSymm adj_D (b := F.forget.obj cu)
                (adjUnit adj_C c' u ≫ F.map c' (ForgetEnrichment.to V cu)))) _))) ≫
        ePostComp (V := V) (F.obj c') (ForgetEnrichment.homTo V
          (adjMateSymm adj_D (b := F.forget.obj cuv)
            (adjUnit adj_C (ForgetEnrichment.to V cu) v ≫
              F.map (ForgetEnrichment.to V cu) (ForgetEnrichment.to V cuv))))
    rw [adjMate_adjMateSymm, adjMate_adjMateSymm]
    rw [Category.assoc, Category.assoc, eComp_ePostComp_assoc, eComp_ePostComp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_D _), Category.assoc, ePreComp_ePostComp]
    dsimp only [EnrichedFunctor.forget_obj, ForgetEnrichment.to_of]
    rw [reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_D _),
      tensorHom_ePreComp_eComp, adjUnit_ePostComp_adjMateSymm adj_D _]
    rw [map_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_C _),
      Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc]
  · intro c
    let c' := ForgetEnrichment.to V c
    apply adjMate_injective adj_D (a := F.obj c')
    rw [adjMate_comp_right]
    change adjMate adj_D (b := F.forget.obj ((L_C c').obj (𝟙_ V))) -- unfold adjunction mate/unit
          (adjMateSymm adj_D (b := F.forget.obj ((L_C c').obj (𝟙_ V)))
            (adjUnit adj_C c' (𝟙_ V) ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj (𝟙_ V))))) ≫
        ePostComp (V := V) (F.obj c')
          (ForgetEnrichment.homTo V (adjMateSymm adj_C (eId V c')) ≫ F.map _ c') =
      adjMate adj_D (b := F.forget.obj c)
        (adjMateSymm adj_D (b := F.forget.obj c) (eId V (F.obj c')))
    rw [adjMate_adjMateSymm, adjMate_adjMateSymm, Category.assoc]
    -- Unfold enriched adjunction mate/unit definition.
    change adjUnit adj_C c' (𝟙_ V) ≫ F.map c' (ForgetEnrichment.to V ((L_C c').obj (𝟙_ V))) ≫
        ePostComp (V := V) (F.obj c') (ForgetEnrichment.homTo V (adjMateSymm adj_C (eId V c')) ≫
          F.map (ForgetEnrichment.to V ((L_C c').obj (𝟙_ V))) c') = eId V (F.obj c')
    rw [map_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj_C _), F.map_id]

/-- Explicit mate characterization of the laxitor of `laxModuleFunctorOfEnriched`. -/
lemma adjMate_enrichedLaxitor
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (F : EnrichedFunctor V C D) (c : ForgetEnrichment V C) (v : V) :
    adjMate adj_D (a := F.obj (ForgetEnrichment.to V c))
      (b := F.forget.obj ((L_C (ForgetEnrichment.to V c)).obj v))
      (enrichedLaxitor L_C adj_C L_D adj_D F c v) =
    adjUnit adj_C (ForgetEnrichment.to V c) v ≫
      F.map (ForgetEnrichment.to V c)
        (ForgetEnrichment.to V ((L_C (ForgetEnrichment.to V c)).obj v)) :=
  adjMate_adjMateSymm adj_D _

/-- Identity functoriality of `laxModuleFunctorOfEnriched`: `μ^{id}_{c,v} = 𝟙`. -/
lemma enrichedLaxitor_id
    {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (c : ForgetEnrichment V C) (v : V) :
    enrichedLaxitor L_C adj_C L_C adj_C (EnrichedFunctor.id V C) c v =
      𝟙 ((L_C (ForgetEnrichment.to V c)).obj v) := by
  apply adjMate_injective adj_C (a := ForgetEnrichment.to V c)
  exact (adjMate_enrichedLaxitor L_C adj_C L_C adj_C (EnrichedFunctor.id V C) c v).trans
    ((Category.comp_id _).trans (adjMate_id adj_C _ _).symm)

/-- Composition functoriality of `laxModuleFunctorOfEnriched`:
`μ^{F ∘ G}_{c,v} = μ^G_{F c, v} ≫ G^V(μ^F_{c,v})`. -/
lemma enrichedLaxitor_comp
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    {E : Type uE} [EnrichedCategory V E]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (L_E : E → (V ⥤ ForgetEnrichment V E)) (adj_E : ∀ a : E, L_E a ⊣ repFunctor V E a)
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E)
    (c : ForgetEnrichment V C) (v : V) :
    enrichedLaxitor L_C adj_C L_E adj_E (F.comp V G) c v =
      enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v ≫
        G.forget.map (enrichedLaxitor L_C adj_C L_D adj_D F c v) := by
  let c' := ForgetEnrichment.to V c
  let cv' := ForgetEnrichment.to V ((L_C c').obj v)
  let Fcv' := ForgetEnrichment.to V ((L_D (F.obj c')).obj v)
  apply adjMate_injective adj_E (a := G.obj (F.obj c'))
  have h1 : adjMate adj_E (a := G.obj (F.obj c'))
      (enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v ≫
        G.forget.map (enrichedLaxitor L_C adj_C L_D adj_D F c v)) =
      adjMate adj_E (enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v) ≫
        ePostComp (V := V) (G.obj (F.obj c'))
          (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D F c v) ≫
            G.map Fcv' (F.obj cv')) :=
    adjMate_comp_right adj_E _ _
  have hL : adjMate adj_E (a := G.obj (F.obj c'))
      (enrichedLaxitor L_C adj_C L_E adj_E (F.comp V G) c v) =
      adjUnit adj_C c' v ≫ F.map c' cv' ≫ G.map (F.obj c') (F.obj cv') :=
    adjMate_enrichedLaxitor L_C adj_C L_E adj_E (F.comp V G) c v
  have hG : adjMate adj_E (a := G.obj (F.obj c'))
      (enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v) =
      adjUnit adj_D (F.obj c') v ≫ G.map (F.obj c') Fcv' :=
    adjMate_enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v
  have hF : adjUnit adj_D (F.obj c') v ≫
      ePostComp (V := V) (F.obj c')
        (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D F c v)) =
      adjUnit adj_C c' v ≫ F.map c' cv' :=
    adjMate_enrichedLaxitor L_C adj_C L_D adj_D F c v
  have hm := map_ePostComp G (F.obj c') Fcv' (F.obj cv')
    (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D F c v))
  have hstep : adjUnit adj_C c' v ≫ F.map c' cv' ≫ G.map (F.obj c') (F.obj cv') =
      adjMate adj_E (enrichedLaxitor L_D adj_D L_E adj_E G (F.forget.obj c) v) ≫
        ePostComp (V := V) (G.obj (F.obj c'))
          (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D F c v) ≫
            G.map Fcv' (F.obj cv')) := by
    rw [← Category.assoc, ← hF, Category.assoc, ← hm, hG, Category.assoc]
  exact hL.trans (hstep.trans h1.symm)

/-- Naturality of `enrichedLaxitor` with respect to `1_V`-graded `V`-natural transformations
`σ : F ⇒ G`: `(σ^V_c ◁ id_v) ≫ μ^G_{c,v} = μ^F_{c,v} ≫ σ^V_{c ◁ v}`. -/
lemma enrichedLaxitor_natTrans
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {F G : EnrichedFunctor V C D} (σ : VNatTrans F G) (c : ForgetEnrichment V C) (v : V) :
    @actWhiskerRight V _ _ (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D)
        (F.forget.obj c) (G.forget.obj c) (σ.forget.app c) v ≫
        enrichedLaxitor L_C adj_C L_D adj_D G c v =
      enrichedLaxitor L_C adj_C L_D adj_D F c v ≫
        σ.forget.app ((L_C (ForgetEnrichment.to V c)).obj v) := by
  let c' := ForgetEnrichment.to V c
  let cv := ForgetEnrichment.to V ((L_C c').obj v)
  apply adjMate_injective adj_D (a := F.obj c')
  rw [adjMate_comp_right, adjMate_comp_right]
  change adjMate adj_D (adjMateSymm adj_D -- unfold adjunction mate/unit
        (adjUnit adj_D (G.obj c') v ≫ ePreComp (V := V) (σ.app c') _)) ≫
      ePostComp (V := V) (F.obj c')
        (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D G c v)) =
    adjMate adj_D (enrichedLaxitor L_C adj_C L_D adj_D F c v) ≫
      ePostComp (V := V) (F.obj c') (σ.app cv)
  rw [adjMate_adjMateSymm, adjMate_enrichedLaxitor, Category.assoc, ePreComp_ePostComp]
  have hG : adjUnit adj_D (G.obj c') v ≫
      ePostComp (V := V) (G.obj c')
        (ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C L_D adj_D G c v)) =
      adjUnit adj_C c' v ≫ G.map c' cv :=
    adjMate_enrichedLaxitor L_C adj_C L_D adj_D G c v
  rw [reassoc_of% hG, Category.assoc]
  exact congrArg (adjUnit adj_C c' v ≫ ·) (σ.naturality c' cv).symm

/-- A `V`-equivalence `C ≃_V D` between oplax tensored `V`-categories induces a `V`-module
equivalence `C^V ≃_mod D^V`. -/
noncomputable def oplaxEquivOfVEquiv
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (e : VEquivalence (V := V) C D) :
    @OplaxModuleEquivalence V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D) := by
  letI instC := oplaxRightModuleOfAdj L_C adj_C
  letI instD := oplaxRightModuleOfAdj L_D adj_D
  let lF := laxModuleFunctorOfEnriched L_C adj_C L_D adj_D e.functor
  let lG := laxModuleFunctorOfEnriched L_D adj_D L_C adj_C e.inverse
  have hFG_iso : ∀ c v,
      IsIso (enrichedLaxitor L_D adj_D L_C adj_C e.inverse (e.functor.forget.obj c) v ≫
        e.inverse.forget.map (enrichedLaxitor L_C adj_C L_D adj_D e.functor c v)) := by
    intro c v
    have hnat := enrichedLaxitor_natTrans L_C adj_C L_C adj_C e.unitIso.hom c v
    rw [enrichedLaxitor_id, enrichedLaxitor_comp] at hnat
    have hnat' : actWhiskerRight (V := V) (e.unitIso.hom.forget.app c) v ≫
        enrichedLaxitor L_D adj_D L_C adj_C e.inverse (e.functor.forget.obj c) v ≫
        e.inverse.forget.map (enrichedLaxitor L_C adj_C L_D adj_D e.functor c v) =
        e.unitIso.hom.forget.app ((L_C (ForgetEnrichment.to V c)).obj v) :=
      hnat.trans (Category.id_comp _)
    have hη_iso : IsIso (e.unitIso.hom.forget.app c) :=
      show IsIso (e.unitIso.forget.hom.app c) from inferInstance
    have hη2_iso : IsIso (e.unitIso.hom.forget.app ((L_C (ForgetEnrichment.to V c)).obj v)) :=
      show IsIso (e.unitIso.forget.hom.app _) from inferInstance
    have hw_iso : IsIso (actWhiskerRight (V := V) (e.unitIso.hom.forget.app c) v) :=
      (actFunctorRight (V := V) v).map_isIso (e.unitIso.hom.forget.app c)
    have hprod : IsIso (actWhiskerRight (V := V) (e.unitIso.hom.forget.app c) v ≫
        enrichedLaxitor L_D adj_D L_C adj_C e.inverse (e.functor.forget.obj c) v ≫
        e.inverse.forget.map (enrichedLaxitor L_C adj_C L_D adj_D e.functor c v)) := by
      rw [hnat']; exact hη2_iso
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hw_iso hprod
  have hGF_iso : ∀ d v,
      IsIso (enrichedLaxitor L_C adj_C L_D adj_D e.functor (e.inverse.forget.obj d) v ≫
        e.functor.forget.map (enrichedLaxitor L_D adj_D L_C adj_C e.inverse d v)) := by
    intro d v
    have hnat := enrichedLaxitor_natTrans L_D adj_D L_D adj_D e.counitIso.hom d v
    rw [enrichedLaxitor_id, enrichedLaxitor_comp] at hnat
    have hnat' : actWhiskerRight (V := V) (e.counitIso.hom.forget.app d) v =
        (enrichedLaxitor L_C adj_C L_D adj_D e.functor (e.inverse.forget.obj d) v ≫
          e.functor.forget.map (enrichedLaxitor L_D adj_D L_C adj_C e.inverse d v)) ≫
        e.counitIso.hom.forget.app ((L_D (ForgetEnrichment.to V d)).obj v) :=
      (Category.comp_id _).symm.trans hnat
    have hε_iso : IsIso (e.counitIso.hom.forget.app d) :=
      show IsIso (e.counitIso.forget.hom.app d) from inferInstance
    have hε2_iso : IsIso (e.counitIso.hom.forget.app ((L_D (ForgetEnrichment.to V d)).obj v)) :=
      show IsIso (e.counitIso.forget.hom.app _) from inferInstance
    have hw_iso : IsIso (actWhiskerRight (V := V) (e.counitIso.hom.forget.app d) v) :=
      (actFunctorRight (V := V) v).map_isIso (e.counitIso.hom.forget.app d)
    have hprod_iso : IsIso ((enrichedLaxitor L_C adj_C L_D adj_D e.functor
          (e.inverse.forget.obj d) v ≫
        e.functor.forget.map (enrichedLaxitor L_D adj_D L_C adj_C e.inverse d v)) ≫
        e.counitIso.hom.forget.app ((L_D (ForgetEnrichment.to V d)).obj v)) := by
      rw [← hnat']; exact hw_iso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hε2_iso hprod_iso
  have hF_strong : ∀ c v, IsIso (lF.laxitor c v) := by
    intro c v
    have : e.inverse.forget.IsEquivalence := e.toForgetEquiv.isEquivalence_inverse
    have : e.functor.forget.IsEquivalence := e.toForgetEquiv.isEquivalence_functor
    let μF := enrichedLaxitor L_C adj_C L_D adj_D e.functor c v
    let μG := enrichedLaxitor L_D adj_D L_C adj_C e.inverse (e.functor.forget.obj c) v
    let μF2 := enrichedLaxitor L_C adj_C L_D adj_D e.functor
      (e.inverse.forget.obj (e.functor.forget.obj c)) v
    have h1 : IsIso (μG ≫ e.inverse.forget.map μF) := hFG_iso c v
    have h2 : IsIso (μF2 ≫ e.functor.forget.map μG) := hGF_iso (e.functor.forget.obj c) v
    let rG := e.inverse.forget.map μF ≫ inv (μG ≫ e.inverse.forget.map μF)
    have hrG : μG ≫ rG = 𝟙 _ := by
      dsimp only [rG]; rw [← Category.assoc, IsIso.hom_inv_id]
    let rFG := e.functor.forget.map rG
    have hrFG : e.functor.forget.map μG ≫ rFG = 𝟙 _ := by
      dsimp only [rFG]; rw [← CategoryTheory.Functor.map_comp, hrG, CategoryTheory.Functor.map_id]
    let sFG := inv (μF2 ≫ e.functor.forget.map μG) ≫ μF2
    have hsFG : sFG ≫ e.functor.forget.map μG = 𝟙 _ := by
      dsimp only [sFG]; rw [Category.assoc, IsIso.inv_hom_id]
    have hrs : sFG = rFG := by
      calc sFG = sFG ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = sFG ≫ (e.functor.forget.map μG ≫ rFG) := by rw [hrFG]; rfl
        _ = (sFG ≫ e.functor.forget.map μG) ≫ rFG := (Category.assoc _ _ _).symm
        _ = rFG := by rw [hsFG, Category.id_comp]
    have hF_iso : IsIso (e.functor.forget.map μG) :=
      ⟨⟨rFG, hrFG, by rw [← hrs, hsFG]⟩⟩
    have hG_iso : IsIso μG := isIso_of_reflects_iso _ e.functor.forget
    have hinvF_iso : IsIso (e.inverse.forget.map μF) := IsIso.of_isIso_comp_left μG _
    exact isIso_of_reflects_iso μF e.inverse.forget
  exact
    { functor := lF
      isStrong := hF_strong
      isEquiv := e.toForgetEquiv.isEquivalence_functor }

/-- Bundled oplax tensored `V`-category in universe `w`. -/
structure OplaxTensoredVCat.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] where
  /-- Carrier type of objects. -/
  carrier : Type w
  /-- `V`-enriched category structure. -/
  enriched : EnrichedCategory V carrier
  /-- Existence of left adjoints to all representable functors `R_a`. -/
  isOplaxTensored : @IsOplaxTensored V _ _ carrier enriched

attribute [instance] OplaxTensoredVCat.enriched

/-- Setoid of `V`-equivalence on oplax tensored `V`-categories. -/
def OplaxTensoredVCat.setoid.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] :
    Setoid (OplaxTensoredVCat.{w, u₁, v₁} V) where
  r X Y := Nonempty (VEquivalence (V := V) X.carrier Y.carrier)
  iseqv :=
    { refl := fun X => ⟨VEquivalence.refl (V := V) X.carrier⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Bundled strongly unital oplax right `V`-module (locally `v₁`-small) with right adjoints. -/
structure StronglyUnitalOplaxVMod.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V]
    [MonoidalCategory V] where
  /-- Underlying category carrier. -/
  carrier : Type w
  /-- Ordinary category structure. -/
  cat : Category.{v₁} carrier
  /-- Oplax right `V`-module structure. -/
  mod : OplaxRightModule V carrier
  /-- Strong unitality. -/
  isStronglyUnital : OplaxRightModule.IsStronglyUnital V carrier
  /-- Existence of right adjoints to all `a ◁ -`. -/
  hasRightAdjoints : HasRightAdjoints V carrier

attribute [instance] StronglyUnitalOplaxVMod.cat StronglyUnitalOplaxVMod.mod
  StronglyUnitalOplaxVMod.isStronglyUnital

/-- Setoid of `V`-module equivalence on strongly unital oplax right `V`-modules. -/
def StronglyUnitalOplaxVMod.setoid.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V]
    [MonoidalCategory V] : Setoid (StronglyUnitalOplaxVMod.{w, u₁, v₁} V) where
  r X Y := Nonempty (OplaxModuleEquivalence V X.carrier Y.carrier)
  iseqv :=
    { refl := fun X => ⟨OplaxModuleEquivalence.refl V X.carrier⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Chosen left adjoints from `IsOplaxTensored`. -/
noncomputable def chooseLeftAdj {C : Type uC} [EnrichedCategory V C] (h : IsOplaxTensored V C) :
    Σ' L : C → (V ⥤ ForgetEnrichment V C), ∀ a : C, L a ⊣ repFunctor V C a :=
  ⟨fun a => haveI := h a; (repFunctor V C a).leftAdjoint,
    fun a => haveI := h a; Adjunction.ofIsRightAdjoint (repFunctor V C a)⟩

/-- Chosen right adjoints from `HasRightAdjoints`. -/
noncomputable def chooseRightAdj {M : Type uM} [Category.{vV} M] [OplaxRightModule V M]
    (h : HasRightAdjoints V M) :
    Σ' R : M → (M ⥤ V), ∀ a : M, actFunctor (V := V) a ⊣ R a :=
  ⟨fun a => haveI := h a; (actFunctor (V := V) a).rightAdjoint,
    fun a => haveI := h a; Adjunction.ofIsLeftAdjoint (actFunctor (V := V) a)⟩

/-- Forward map on bundled structures for Theorem 1.4: `C ↦ C^V`. -/
@[expose]
noncomputable def oplaxTensoredToMod.{w, u₁, v₁} {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] (X : OplaxTensoredVCat.{w, u₁, v₁} V) :
    StronglyUnitalOplaxVMod.{w, u₁, v₁} V :=
  { carrier := ForgetEnrichment V X.carrier
    cat := inferInstance
    mod := oplaxRightModuleOfAdj (chooseLeftAdj X.isOplaxTensored).fst
      (chooseLeftAdj X.isOplaxTensored).snd
    isStronglyUnital := oplaxRightModuleOfAdj_isStronglyUnital
      (chooseLeftAdj X.isOplaxTensored).fst (chooseLeftAdj X.isOplaxTensored).snd
    hasRightAdjoints := oplaxRightModuleOfAdj_hasRightAdjoints
      (chooseLeftAdj X.isOplaxTensored).fst (chooseLeftAdj X.isOplaxTensored).snd }

/-- Inverse map on bundled structures for Theorem 1.4: `M ↦ EnrichedOfOplax V M`. -/
@[expose]
noncomputable def oplaxModToTensored.{w, u₁, v₁} {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] (Y : StronglyUnitalOplaxVMod.{w, u₁, v₁} V) :
    OplaxTensoredVCat.{w, u₁, v₁} V :=
  { carrier := EnrichedOfOplax V Y.carrier
    enriched := enrichedOfOplaxRightModule (chooseRightAdj Y.hasRightAdjoints).fst
      (chooseRightAdj Y.hasRightAdjoints).snd
    isOplaxTensored := enrichedOfOplax_isOplaxTensored
      (chooseRightAdj Y.hasRightAdjoints).fst (chooseRightAdj Y.hasRightAdjoints).snd }

/-- Theorem 1.4 (`thm:OplaxVMod`): For any monoidal category `V`, there is a bijective
correspondence between equivalence classes of oplax tensored `V`-categories and equivalence
classes of strongly unital oplax right `V`-modules whose action functors `m ◁ -` admit right
adjoint. -/
noncomputable def oplaxVModCorrespondence (V : Type uV) [Category.{vV} V]
    [MonoidalCategory V] :
    Quotient (OplaxTensoredVCat.setoid.{uC, uV, vV} V) ≃
      Quotient (StronglyUnitalOplaxVMod.setoid.{uC, uV, vV} V) where
  toFun := Quotient.lift (fun X => Quotient.mk _ (oplaxTensoredToMod X)) (fun X₁ X₂ ⟨e⟩ =>
    Quotient.sound ⟨oplaxEquivOfVEquiv
      (chooseLeftAdj X₁.isOplaxTensored).fst (chooseLeftAdj X₁.isOplaxTensored).snd
      (chooseLeftAdj X₂.isOplaxTensored).fst (chooseLeftAdj X₂.isOplaxTensored).snd e⟩)
  invFun := Quotient.lift (fun Y => Quotient.mk _ (oplaxModToTensored Y)) (fun Y₁ Y₂ ⟨e⟩ =>
    Quotient.sound ⟨vEquivOfOplaxEquiv
      (chooseRightAdj Y₁.hasRightAdjoints).fst (chooseRightAdj Y₁.hasRightAdjoints).snd
      (chooseRightAdj Y₂.hasRightAdjoints).fst (chooseRightAdj Y₂.hasRightAdjoints).snd e⟩)
  left_inv := by
    refine Quotient.ind (fun X => Quotient.sound ?_)
    let L := (chooseLeftAdj X.isOplaxTensored).fst
    let adj := (chooseLeftAdj X.isOplaxTensored).snd
    let R' := (chooseRightAdj (oplaxTensoredToMod X).hasRightAdjoints).fst
    let adj' := (chooseRightAdj (oplaxTensoredToMod X).hasRightAdjoints).snd
    exact ⟨@VEquivalence.symm V _ _ X.carrier X.enriched
      (EnrichedOfOplax V (ForgetEnrichment V X.carrier))
      (@enrichedOfOplaxRightModule V _ _ (ForgetEnrichment V X.carrier) _
        (oplaxRightModuleOfAdj L adj) R' adj')
      (roundTripEnriched L adj R' adj')⟩
  right_inv := by
    refine Quotient.ind (fun Y => Quotient.sound ?_)
    let R := (chooseRightAdj Y.hasRightAdjoints).fst
    let adj := (chooseRightAdj Y.hasRightAdjoints).snd
    let L' := (chooseLeftAdj (oplaxModToTensored Y).isOplaxTensored).fst
    let adj' := (chooseLeftAdj (oplaxModToTensored Y).isOplaxTensored).snd
    let hE := enrichedOfOplaxRightModule R adj
    exact ⟨@OplaxModuleEquivalence.symm V _ _ Y.carrier Y.cat Y.mod
      (ForgetEnrichment V (EnrichedOfOplax V Y.carrier))
      (@categoryForgetEnrichment _ V _ _ hE)
      (@oplaxRightModuleOfAdj V _ _ _ hE L' adj')
      (roundTripOplaxModule R adj L' adj')⟩

/-- `oplaxVModCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem oplaxVModCorrespondence_mk (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (X : OplaxTensoredVCat.{uC, uV, vV} V) :
    oplaxVModCorrespondence V (Quotient.mk _ X) = Quotient.mk _ (oplaxTensoredToMod X) := by
  rfl

/-- The inverse of `oplaxVModCorrespondence` on representatives is the reverse construction. -/
@[simp]
theorem oplaxVModCorrespondence_symm_mk (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (Y : StronglyUnitalOplaxVMod.{uC, uV, vV} V) :
    (oplaxVModCorrespondence V).symm (Quotient.mk _ Y) = Quotient.mk _ (oplaxModToTensored Y) := by
  rfl

end Lemma41AndThm14

/-! ### Part 2: Section 4.1 — Tensored `V`-functors and lifting adjunctions (Theorem 4.5) -/

section TensoredVFunctors

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

/-- Definition 4.2 (`defn:TensoredVFunctor`): A `V`-functor `F : C → D` between oplax tensored
`V`-categories is *tensored* if the canonical laxitor morphisms `μ^F_{c,v}` from Lemma 4.1 are
isomorphisms for all `c ∈ C^V` and `v ∈ V`. -/
@[expose]
def IsTensoredVFunctor
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (F : EnrichedFunctor V C D) : Prop :=
  ∀ (c : ForgetEnrichment V C) (v : V), IsIso (enrichedLaxitor L_C adj_C L_D adj_D F c v)

/-- Auxiliary identity (Eq. 4.1 / Eq. 4.3): `μ^F_{a, C(a → b)} ≫ F^V(ε^C_{a → b}) =
(id_{F a} ◁ F_{a → b}) ≫ ε^D_{F a → F b}`. -/
lemma laxitor_comp_map_counit
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    (F : EnrichedFunctor V C D) (a b : C) :
    enrichedLaxitor L_C adj_C L_D adj_D F (ForgetEnrichment.of V a) (a ⟶[V] b) ≫
      F.forget.map ((adj_C a).counit.app (ForgetEnrichment.of V b)) =
    (L_D (F.obj a)).map (F.map a b) ≫
      (adj_D (F.obj a)).counit.app (ForgetEnrichment.of V (F.obj b)) := by
  let couC : (L_C a).obj (a ⟶[V] b) ⟶ ForgetEnrichment.of V b :=
    (adj_C a).counit.app (ForgetEnrichment.of V b)
  let couD : (L_D (F.obj a)).obj (F.obj a ⟶[V] F.obj b) ⟶ ForgetEnrichment.of V (F.obj b) :=
    (adj_D (F.obj a)).counit.app (ForgetEnrichment.of V (F.obj b))
  apply adjMate_injective adj_D (a := F.obj a)
  change adjMate adj_D (enrichedLaxitor L_C adj_C L_D adj_D F -- unfold `enrichedLaxitor`
        (ForgetEnrichment.of V a) (a ⟶[V] b) ≫ F.forget.map couC) =
    adjMate adj_D ((L_D (F.obj a)).map (F.map a b) ≫ couD)
  rw [adjMate_comp_right, adjMate_comp_left]
  have htriD : adjMate adj_D couD = 𝟙 (F.obj a ⟶[V] F.obj b) :=
    (adj_D (F.obj a)).right_triangle_components (ForgetEnrichment.of V (F.obj b))
  have htriC : adjUnit adj_C a (a ⟶[V] b) ≫
      ePostComp (V := V) a (ForgetEnrichment.homTo V couC) = 𝟙 (a ⟶[V] b) :=
    (adj_C a).right_triangle_components (ForgetEnrichment.of V b)
  rw [htriD, Category.comp_id]
  have hF := adjMate_enrichedLaxitor L_C adj_C L_D adj_D F (ForgetEnrichment.of V a) (a ⟶[V] b)
  change adjMate adj_D (enrichedLaxitor L_C adj_C L_D adj_D F -- unfold `enrichedLaxitor`
      (ForgetEnrichment.of V a) (a ⟶[V] b)) ≫
      ePostComp (V := V) (F.obj a) (ForgetEnrichment.homTo V couC ≫
        F.map (ForgetEnrichment.to V ((L_C a).obj (a ⟶[V] b))) b) = F.map a b
  rw [hF, Category.assoc]
  dsimp only [ForgetEnrichment.to_of]
  have hm := map_ePostComp F a (ForgetEnrichment.to V ((L_C a).obj (a ⟶[V] b))) b
    (ForgetEnrichment.homTo V couC)
  rw [hm, reassoc_of% htriC]

/-- Lemma 4.3 (`lem:MateOfKappa`): Given `V`-functors `L : C → D`, `R : D → C` with an underlying
adjunction `uadj : L^V ⊣ R^V`, `κ_{a,d}` is the mate of
`μ^L_{a, C(a → R d)} ≫ L^V(ε^C_{a → R d}) ≫ ε^V_d`. -/
lemma mate_adjKappa
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget)
    (a : C) (d : D) :
    adjKappa uadj a d =
      adjMate adj_D (a := L.obj a) (b := ForgetEnrichment.of V d)
        (enrichedLaxitor L_C adj_C L_D adj_D L (ForgetEnrichment.of V a) (a ⟶[V] R.obj d) ≫
          L.forget.map ((adj_C a).counit.app (ForgetEnrichment.of V (R.obj d))) ≫
          uadj.counit.app (ForgetEnrichment.of V d)) := by
  let couC : (L_C a).obj (a ⟶[V] R.obj d) ⟶ ForgetEnrichment.of V (R.obj d) :=
    (adj_C a).counit.app (ForgetEnrichment.of V (R.obj d))
  let couD : (L_D (L.obj a)).obj (L.obj a ⟶[V] L.obj (R.obj d)) ⟶
      ForgetEnrichment.of V (L.obj (R.obj d)) :=
    (adj_D (L.obj a)).counit.app (ForgetEnrichment.of V (L.obj (R.obj d)))
  let couV : ForgetEnrichment.of V (L.obj (R.obj d)) ⟶ ForgetEnrichment.of V d :=
    uadj.counit.app (ForgetEnrichment.of V d)
  have hstep1 := laxitor_comp_map_counit L_C adj_C L_D adj_D L a (R.obj d)
  change adjKappa uadj a d = -- unfold `enrichedLaxitor`
    adjMate adj_D (enrichedLaxitor L_C adj_C L_D adj_D L
      (ForgetEnrichment.of V a) (a ⟶[V] R.obj d) ≫ L.forget.map couC ≫ couV)
  rw [← Category.assoc, hstep1]
  -- Unfold `adjTheta`/`adjKappa` mate definition.
  change adjKappa uadj a d = adjMate adj_D (((L_D (L.obj a)).map (L.map a (R.obj d)) ≫ couD) ≫ couV)
  rw [Category.assoc, adjMate_comp_left, adjMate_comp_right]
  have htriD : adjMate adj_D couD = 𝟙 (L.obj a ⟶[V] L.obj (R.obj d)) :=
    (adj_D (L.obj a)).right_triangle_components (ForgetEnrichment.of V (L.obj (R.obj d)))
  rw [htriD, Category.id_comp]
  rfl

/-- Any `V`-adjunction `L ⊣_V R` has a `V`-natural unit `η : id_C ⇒ L ∘ R`. -/
@[expose]
def VAdjunction.unitVNatTrans
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (vadj : VAdjunction L R) :
    VNatTrans (EnrichedFunctor.id V C) (L.comp V R) where
  app a := vadj.unitApp a
  naturality a b := by
    change 𝟙 (a ⟶[V] b) ≫ ePostComp (V := V) a (vadj.unitApp b) = -- unfold adjunction mate/unit
      (L.map a b ≫ R.map (L.obj a) (L.obj b)) ≫
        ePreComp (V := V) (vadj.unitApp a) (R.obj (L.obj b))
    rw [Category.id_comp, Category.assoc, ← vadj.homIso_hom_eq a (L.obj b)]
    rw [← Iso.comp_inv_eq]
    simp only [ePostComp, Category.assoc]
    rw [vadj.naturality_left a b (L.obj b)]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    have hinv : vadj.unitApp b ≫ (vadj.homIso b (L.obj b)).inv = eId V (L.obj b) := by
      simp [VAdjunction.unitApp]
    rw [hinv, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
      Category.comp_id]

/-- Auxiliary identity (Eq. 4.4): Under the sharp hypothesis that the unit `η^V` of `L^V ⊣ R^V`
is `V`-natural (`η : VNatTrans (id C) (L ∘ R)` with `η.app a = homTo (uadj.unit.app a)`),
we have `(η^V_a ◁ id_v) ≫ μ^R_{L a, v} ≫ R^V(μ^L_{a,v}) = η^V_{a ◁ v}`. -/
lemma unit_whiskerRight_laxitor_comp
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget)
    (η : VNatTrans (EnrichedFunctor.id V C) (L.comp V R))
    (hη : ∀ a : C, η.app a = ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a)))
    (a : C) (v : V) :
    @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a)))
        (uadj.unit.app (ForgetEnrichment.of V a)) v ≫
      enrichedLaxitor L_D adj_D L_C adj_C R (ForgetEnrichment.of V (L.obj a)) v ≫
      R.forget.map (enrichedLaxitor L_C adj_C L_D adj_D L (ForgetEnrichment.of V a) v) =
    uadj.unit.app ((L_C a).obj v) := by
  have hnat := enrichedLaxitor_natTrans L_C adj_C L_C adj_C η (ForgetEnrichment.of V a) v
  have hid := enrichedLaxitor_id L_C adj_C (ForgetEnrichment.of V a) v
  have hcomp := enrichedLaxitor_comp L_C adj_C L_D adj_D L_C adj_C L R
    (ForgetEnrichment.of V a) v
  have hη_app : ∀ x : ForgetEnrichment V C, η.forget.app x = uadj.unit.app x := fun x => by
    apply forgetEnrichment_hom_ext (V := V)
    exact hη (ForgetEnrichment.to V x)
  have h1 : @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
          (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a)))
          (uadj.unit.app (ForgetEnrichment.of V a)) v ≫
        enrichedLaxitor L_D adj_D L_C adj_C R (ForgetEnrichment.of V (L.obj a)) v ≫
        R.forget.map (enrichedLaxitor L_C adj_C L_D adj_D L (ForgetEnrichment.of V a) v) =
      @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
          (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a)))
          (η.forget.app (ForgetEnrichment.of V a)) v ≫
        enrichedLaxitor L_C adj_C L_C adj_C (L.comp V R) (ForgetEnrichment.of V a) v := by
    rw [hη_app (ForgetEnrichment.of V a), hcomp]; rfl
  have h2 : enrichedLaxitor L_C adj_C L_C adj_C (EnrichedFunctor.id V C)
        (ForgetEnrichment.of V a) v ≫ η.forget.app ((L_C a).obj v) =
      uadj.unit.app ((L_C a).obj v) := by
    have h2' : enrichedLaxitor L_C adj_C L_C adj_C (EnrichedFunctor.id V C)
          (ForgetEnrichment.of V a) v ≫ η.forget.app ((L_C a).obj v) =
        𝟙 ((L_C a).obj v) ≫ η.forget.app ((L_C a).obj v) :=
      congrArg (· ≫ η.forget.app ((L_C a).obj v)) hid
    exact h2'.trans ((Category.id_comp _).trans (hη_app ((L_C a).obj v)))
  exact h1.trans (hnat.trans h2)

/-- Lemma 4.4 (`lem:MateOfTheta`, sharpened with `V`-naturality of `η^V`): If `L` is tensored and
`uadj.unit` is `V`-natural, then `θ_{a,d}` is the mate of
`η^V_{a ◁ D(L a → d)} ≫ R^V((μ^L_{a, D(L a → d)})⁻¹) ≫ R^V(ε^D_{L a → d})`. -/
lemma mate_adjTheta
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget)
    (hL : IsTensoredVFunctor L_C adj_C L_D adj_D L)
    (η : VNatTrans (EnrichedFunctor.id V C) (L.comp V R))
    (hη : ∀ a : C, η.app a = ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a)))
    (a : C) (d : D) :
    haveI := hL (ForgetEnrichment.of V a) (L.obj a ⟶[V] d)
    adjTheta uadj a d =
      adjMate adj_C (a := a) (b := ForgetEnrichment.of V (R.obj d))
        (uadj.unit.app ((L_C a).obj (L.obj a ⟶[V] d)) ≫
          R.forget.map (inv (enrichedLaxitor L_C adj_C L_D adj_D L
            (ForgetEnrichment.of V a) (L.obj a ⟶[V] d))) ≫
          R.forget.map ((adj_D (L.obj a)).counit.app (ForgetEnrichment.of V d))) := by
  have := hL (ForgetEnrichment.of V a) (L.obj a ⟶[V] d)
  let v := L.obj a ⟶[V] d
  let couD : (L_D (L.obj a)).obj v ⟶ ForgetEnrichment.of V d :=
    (adj_D (L.obj a)).counit.app (ForgetEnrichment.of V d)
  let couC : (L_C (R.obj (L.obj a))).obj (R.obj (L.obj a) ⟶[V] R.obj d) ⟶
      ForgetEnrichment.of V (R.obj d) :=
    (adj_C (R.obj (L.obj a))).counit.app (ForgetEnrichment.of V (R.obj d))
  let ηa : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V (R.obj (L.obj a)) :=
    uadj.unit.app (ForgetEnrichment.of V a)
  let μL := enrichedLaxitor L_C adj_C L_D adj_D L (ForgetEnrichment.of V a) v
  let μR := enrichedLaxitor L_D adj_D L_C adj_C R (ForgetEnrichment.of V (L.obj a)) v
  have hstep1 := unit_whiskerRight_laxitor_comp L_C adj_C L_D adj_D uadj η hη a v
  have hstep2 := laxitor_comp_map_counit L_D adj_D L_C adj_C R (L.obj a) d
  have hcancel : uadj.unit.app ((L_C a).obj v) ≫ R.forget.map (inv μL) =
      @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a))) ηa v ≫ μR := by
    rw [← hstep1, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  change adjTheta uadj a d = -- unfold `adjTheta`/`adjKappa`
    adjMate adj_C (uadj.unit.app ((L_C a).obj v) ≫ R.forget.map (inv μL) ≫ R.forget.map couD)
  rw [← Category.assoc, hcancel, Category.assoc, hstep2]
  have hexch : @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a))) ηa v ≫
        (L_C (R.obj (L.obj a))).map (R.map (L.obj a) d) =
      (L_C a).map (R.map (L.obj a) d) ≫
        @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
          (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a))) ηa
          (R.obj (L.obj a) ⟶[V] R.obj d) :=
    @act_exchange V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a)))
      v (R.obj (L.obj a) ⟶[V] R.obj d) ηa (R.map (L.obj a) d)
  change adjTheta uadj a d = adjMate adj_C -- unfold `adjTheta`/`adjKappa`
    (@actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a))) ηa v ≫
      (L_C (R.obj (L.obj a))).map (R.map (L.obj a) d) ≫ couC)
  rw [← Category.assoc, hexch, Category.assoc]
  -- Unfold `adjTheta`/`adjKappa` mate definition.
  change adjTheta uadj a d = adjMate adj_C ((L_C a).map (R.map (L.obj a) d) ≫
    @actWhiskerRight V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L.obj a))) ηa
      (R.obj (L.obj a) ⟶[V] R.obj d) ≫ couC)
  rw [adjMate_comp_left, adjMate_comp_right]
  change adjTheta uadj a d = -- unfold `adjTheta`/`adjKappa`
    R.map (L.obj a) d ≫ adjMate adj_C (adjMateSymm adj_C
      (adjUnit adj_C (R.obj (L.obj a)) (R.obj (L.obj a) ⟶[V] R.obj d) ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V ηa) _)) ≫
      ePostComp (V := V) a (ForgetEnrichment.homTo V couC)
  have hcomm := ePreComp_ePostComp (V := V) (a := a) (b := R.obj (L.obj a))
    (c := ForgetEnrichment.to V ((L_C (R.obj (L.obj a))).obj (R.obj (L.obj a) ⟶[V] R.obj d)))
    (d := R.obj d) (ForgetEnrichment.homTo V ηa) (ForgetEnrichment.homTo V couC)
  rw [adjMate_adjMateSymm, Category.assoc, hcomm]
  have htri : adjUnit adj_C (R.obj (L.obj a)) (R.obj (L.obj a) ⟶[V] R.obj d) ≫
      ePostComp (V := V) (R.obj (L.obj a)) (ForgetEnrichment.homTo V couC) =
      𝟙 (R.obj (L.obj a) ⟶[V] R.obj d) :=
    (adj_C (R.obj (L.obj a))).right_triangle_components (ForgetEnrichment.of V (R.obj d))
  rw [reassoc_of% htri]
  rfl

/-- Theorem 4.5 (forward direction, unconditional): Any left `V`-adjoint `L : C → D` between
oplax tensored `V`-categories is a tensored `V`-functor. -/
lemma isTensoredVFunctor_of_vAdjunction
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (vadj : VAdjunction L R) :
    IsTensoredVFunctor L_C adj_C L_D adj_D L := by
  intro a v
  let a' := ForgetEnrichment.to V a
  let av := (L_C a').obj v
  let av' := ForgetEnrichment.to V av
  let μ := enrichedLaxitor L_C adj_C L_D adj_D L a v
  let eqv (d : ForgetEnrichment V D) :
      (L.forget.obj av ⟶ d) ≃ ((L_D (L.obj a')).obj v ⟶ d) :=
    ((vadj.toForgetAdjunction.homEquiv av d).trans
      ((adj_C a').homEquiv v (R.forget.obj d))).trans
      (({ toFun := fun g => g ≫ (vadj.homIso a' (ForgetEnrichment.to V d)).inv
          invFun := fun h => h ≫ (vadj.homIso a' (ForgetEnrichment.to V d)).hom
          left_inv := fun g => by simp
          right_inv := fun h => by simp } :
        (v ⟶ (a' ⟶[V] R.obj (ForgetEnrichment.to V d))) ≃
          (v ⟶ (L.obj a' ⟶[V] ForgetEnrichment.to V d))).trans
        ((adj_D (L.obj a')).homEquiv v d).symm)
  have hnat : ∀ {d₁ d₂ : ForgetEnrichment V D} (f : L.forget.obj av ⟶ d₁) (k : d₁ ⟶ d₂),
      eqv d₂ (f ≫ k) = eqv d₁ f ≫ k := by
    intro d₁ d₂ f k
    apply adjMate_injective adj_D (a := L.obj a')
    rw [adjMate_comp_right]
    have h1 : adjMate adj_D (eqv d₂ (f ≫ k)) =
        adjMate adj_C (vadj.toForgetAdjunction.homEquiv av d₂ (f ≫ k)) ≫
          (vadj.homIso a' (ForgetEnrichment.to V d₂)).inv :=
      adjMate_adjMateSymm adj_D _
    have h2 : adjMate adj_D (eqv d₁ f) =
        adjMate adj_C (vadj.toForgetAdjunction.homEquiv av d₁ f) ≫
          (vadj.homIso a' (ForgetEnrichment.to V d₁)).inv :=
      adjMate_adjMateSymm adj_D _
    rw [h1, h2, vadj.toForgetAdjunction.homEquiv_naturality_right, adjMate_comp_right,
      Category.assoc, Category.assoc]
    congr 1
    have hR : ePostComp (V := V) a' (ForgetEnrichment.homTo V (R.forget.map k)) ≫
        (vadj.homIso a' (ForgetEnrichment.to V d₂)).inv =
        (vadj.homIso a' (ForgetEnrichment.to V d₁)).inv ≫
          ePostComp (V := V) (L.obj a') (ForgetEnrichment.homTo V k) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      symm
      simp only [ePostComp, Category.assoc]
      rw [vadj.naturality_right a' (ForgetEnrichment.to V d₁) (ForgetEnrichment.to V d₂)]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
      rfl
    exact hR
  have hμ : eqv (L.forget.obj av) (𝟙 (L.forget.obj av)) = μ := by
    apply adjMate_injective adj_D (a := L.obj a')
    rw [adjMate_enrichedLaxitor]
    have h0 : vadj.toForgetAdjunction.homEquiv av (L.forget.obj av) (𝟙 (L.forget.obj av)) =
        vadj.toForgetAdjunction.unit.app av :=
      (@Adjunction.homEquiv_unit _ _ _ _ _ _ vadj.toForgetAdjunction av (L.forget.obj av)
        (𝟙 (L.forget.obj av))).trans
        ((congrArg (vadj.toForgetAdjunction.unit.app av ≫ ·)
          (R.forget.map_id (L.forget.obj av))).trans (Category.comp_id _))
    have h1 : adjMate adj_D (eqv (L.forget.obj av) (𝟙 (L.forget.obj av))) =
        adjMate adj_C (vadj.toForgetAdjunction.unit.app av) ≫
          (vadj.homIso a' (L.obj av')).inv :=
      (adjMate_adjMateSymm adj_D _).trans
        (congrArg (fun x => adjMate adj_C x ≫ (vadj.homIso a' (L.obj av')).inv) h0)
    rw [h1, adjMate_eq, VAdjunction.toForgetAdjunction_unit_app, Category.assoc]
    have hnat_u := vadj.unitVNatTrans.naturality a' av'
    -- Unfold enriched adjunction mate/unit definition.
    change 𝟙 (a' ⟶[V] av') ≫ ePostComp (V := V) a' (vadj.unitApp av') =
      (L.map a' av' ≫ R.map (L.obj a') (L.obj av')) ≫
        ePreComp (V := V) (vadj.unitApp a') (R.obj (L.obj av')) at hnat_u
    rw [Category.id_comp, Category.assoc, ← vadj.homIso_hom_eq a' (L.obj av')] at hnat_u
    rw [hnat_u, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let μinv : L.forget.obj av ⟶ (L_D (L.obj a')).obj v :=
    (eqv ((L_D (L.obj a')).obj v)).symm (𝟙 ((L_D (L.obj a')).obj v))
  refine ⟨⟨μinv, ?_, ?_⟩⟩
  · have h1 : μ ≫ μinv = eqv ((L_D (L.obj a')).obj v) (𝟙 (L.forget.obj av) ≫ μinv) :=
      (congrArg (· ≫ μinv) hμ.symm).trans (hnat (𝟙 _) μinv).symm
    exact h1.trans ((congrArg (eqv _) (Category.id_comp μinv)).trans
      ((eqv _).apply_symm_apply (𝟙 _)))
  · apply (eqv (L.forget.obj av)).injective
    exact (hnat μinv μ).trans
      ((congrArg (· ≫ μ) ((eqv _).apply_symm_apply (𝟙 _))).trans
        ((Category.id_comp μ).trans hμ.symm))

/-- Theorem 4.5 (backward direction, sharp form): Given `V`-functors `L : C → D`, `R : D → C`
between oplax tensored `V`-categories with an underlying adjunction `uadj : L^V ⊣ R^V` whose
unit `η^V` is `V`-natural, if `L` is tensored then `uadj` lifts to a `V`-adjunction `L ⊣_V R`. -/
noncomputable def vAdjunctionOfTensored
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget)
    (hL : IsTensoredVFunctor L_C adj_C L_D adj_D L)
    (η : VNatTrans (EnrichedFunctor.id V C) (L.comp V R))
    (hη : ∀ a : C, η.app a = ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a))) :
    VAdjunction L R := by
  have hinv : ∀ (a : C) (d : D),
      adjTheta uadj a d ≫ adjKappa uadj a d = 𝟙 _ ∧
        adjKappa uadj a d ≫ adjTheta uadj a d = 𝟙 _ := by
    intro a d
    let μ (v : V) := enrichedLaxitor L_C adj_C L_D adj_D L (ForgetEnrichment.of V a) v
    have hμ_iso : ∀ v : V, IsIso (μ v) := fun v => hL (ForgetEnrichment.of V a) v
    let eqv (v : V) : (v ⟶ (L.obj a ⟶[V] d)) ≃ (v ⟶ (a ⟶[V] R.obj d)) :=
      (((adj_D (L.obj a)).homEquiv v (ForgetEnrichment.of V d)).symm.trans
        { toFun := fun f => inv (μ v) ≫ f
          invFun := fun g => μ v ≫ g
          left_inv := fun f => by have := hμ_iso v; simp
          right_inv := fun g => by have := hμ_iso v; simp }).trans
        ((uadj.homEquiv ((L_C a).obj v) (ForgetEnrichment.of V d)).trans
          ((adj_C a).homEquiv v (ForgetEnrichment.of V (R.obj d))))
    have hnat : ∀ {v₁ v₂ : V} (g : v₁ ⟶ v₂) (f : v₂ ⟶ (L.obj a ⟶[V] d)),
        eqv v₁ (g ≫ f) = g ≫ eqv v₂ f := by
      intro v₁ v₂ g f
      have := hμ_iso v₁
      have := hμ_iso v₂
      -- Unfold enriched adjunction mate/unit definition.
      change adjMate adj_C (uadj.homEquiv ((L_C a).obj v₁) (ForgetEnrichment.of V d)
          (inv (μ v₁) ≫ adjMateSymm adj_D (g ≫ f))) =
        g ≫ adjMate adj_C (uadj.homEquiv ((L_C a).obj v₂) (ForgetEnrichment.of V d)
          (inv (μ v₂) ≫ adjMateSymm adj_D f))
      have h1 : adjMateSymm adj_D (a := L.obj a) (b := ForgetEnrichment.of V d) (g ≫ f) =
          (L_D (L.obj a)).map g ≫ adjMateSymm adj_D f :=
        (adj_D (L.obj a)).homEquiv_naturality_left_symm g f
      have hμnat : (L_D (L.obj a)).map g ≫ μ v₂ = μ v₁ ≫ L.forget.map ((L_C a).map g) :=
        @LaxModuleFunctor.laxitor_natural_right V _ _ (ForgetEnrichment V C) _
          (oplaxRightModuleOfAdj L_C adj_C) (ForgetEnrichment V D) _
          (oplaxRightModuleOfAdj L_D adj_D)
          (laxModuleFunctorOfEnriched L_C adj_C L_D adj_D L)
          (ForgetEnrichment.of V a) v₁ v₂ g
      have hμinv : inv (μ v₁) ≫ (L_D (L.obj a)).map g =
          L.forget.map ((L_C a).map g) ≫ inv (μ v₂) := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, ← hμnat, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
      rw [h1, reassoc_of% hμinv, uadj.homEquiv_naturality_left, adjMate_comp_left]
    have hnat_symm : ∀ {v₁ v₂ : V} (g : v₁ ⟶ v₂) (f : v₂ ⟶ (a ⟶[V] R.obj d)),
        (eqv v₁).symm (g ≫ f) = g ≫ (eqv v₂).symm f := by
      intro v₁ v₂ g f
      apply (eqv v₁).injective
      rw [(eqv v₁).apply_symm_apply, hnat, (eqv v₂).apply_symm_apply]
    have hθ : eqv (L.obj a ⟶[V] d) (𝟙 (L.obj a ⟶[V] d)) = adjTheta uadj a d := by
      have := hμ_iso (L.obj a ⟶[V] d)
      rw [mate_adjTheta L_C adj_C L_D adj_D uadj hL η hη a d]
      let couD : (L_D (L.obj a)).obj (L.obj a ⟶[V] d) ⟶ ForgetEnrichment.of V d :=
        (adj_D (L.obj a)).counit.app (ForgetEnrichment.of V d)
      have hc : adjMateSymm adj_D (a := L.obj a) (b := ForgetEnrichment.of V d)
          (𝟙 (L.obj a ⟶[V] d)) = couD := by
        apply adjMate_injective adj_D (a := L.obj a)
        rw [adjMate_adjMateSymm]
        exact ((adj_D (L.obj a)).right_triangle_components (ForgetEnrichment.of V d)).symm
      -- Unfold enriched adjunction mate/unit definition.
      change adjMate adj_C (uadj.unit.app ((L_C a).obj (L.obj a ⟶[V] d)) ≫
          R.forget.map (inv (μ (L.obj a ⟶[V] d)) ≫
            adjMateSymm adj_D (a := L.obj a) (b := ForgetEnrichment.of V d)
              (𝟙 (L.obj a ⟶[V] d)))) = _
      rw [hc, CategoryTheory.Functor.map_comp]
    have hκ : (eqv (a ⟶[V] R.obj d)).symm (𝟙 (a ⟶[V] R.obj d)) = adjKappa uadj a d := by
      rw [mate_adjKappa L_C adj_C L_D adj_D uadj a d]
      let couC : (L_C a).obj (a ⟶[V] R.obj d) ⟶ ForgetEnrichment.of V (R.obj d) :=
        (adj_C a).counit.app (ForgetEnrichment.of V (R.obj d))
      have hc : adjMateSymm adj_C (a := a) (b := ForgetEnrichment.of V (R.obj d))
          (𝟙 (a ⟶[V] R.obj d)) = couC := by
        apply adjMate_injective adj_C (a := a)
        rw [adjMate_adjMateSymm]
        exact ((adj_C a).right_triangle_components (ForgetEnrichment.of V (R.obj d))).symm
      change adjMate adj_D (μ (a ⟶[V] R.obj d) ≫ -- unfold adjunction mate/unit
          L.forget.map (adjMateSymm adj_C (a := a) (b := ForgetEnrichment.of V (R.obj d))
            (𝟙 (a ⟶[V] R.obj d))) ≫
          uadj.counit.app (ForgetEnrichment.of V d)) = _
      rw [hc]
    constructor
    · calc adjTheta uadj a d ≫ adjKappa uadj a d
          = adjTheta uadj a d ≫ (eqv _).symm (𝟙 _) := congrArg _ hκ.symm
        _ = (eqv _).symm (adjTheta uadj a d ≫ 𝟙 _) := (hnat_symm _ _).symm
        _ = (eqv _).symm (eqv _ (𝟙 _)) := by rw [Category.comp_id, hθ]
        _ = 𝟙 _ := (eqv _).symm_apply_apply (𝟙 _)
    · calc adjKappa uadj a d ≫ adjTheta uadj a d
          = adjKappa uadj a d ≫ eqv _ (𝟙 _) := congrArg _ hθ.symm
        _ = eqv _ (adjKappa uadj a d ≫ 𝟙 _) := (hnat _ _).symm
        _ = eqv _ ((eqv _).symm (𝟙 _)) := by rw [Category.comp_id, hκ]
        _ = 𝟙 _ := (eqv _).apply_symm_apply (𝟙 _)
  exact promoteToVAdjunction uadj (fun a d => (hinv a d).left) (fun a d => (hinv a d).right)

/-- Theorem 4.5 (`thm:LiftToVAdjunction`, sharp biconditional): Given `V`-functors `L : C → D`
and `R : D → C` between oplax tensored `V`-categories with an underlying adjunction
`uadj : L^V ⊣ R^V`, `uadj` lifts to a `V`-adjunction `L ⊣_V R` (i.e. `θ` and `κ` are mutually
inverse) if and only if `L` is tensored AND `uadj.unit` is `V`-natural. -/
theorem vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (L_C : C → (V ⥤ ForgetEnrichment V C)) (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a)
    (L_D : D → (V ⥤ ForgetEnrichment V D)) (adj_D : ∀ a : D, L_D a ⊣ repFunctor V D a)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget) :
    (∀ (a : C) (d : D),
        adjTheta uadj a d ≫ adjKappa uadj a d = 𝟙 _ ∧
          adjKappa uadj a d ≫ adjTheta uadj a d = 𝟙 _) ↔
      IsTensoredVFunctor L_C adj_C L_D adj_D L ∧
        ∃ η : VNatTrans (EnrichedFunctor.id V C) (L.comp V R),
          ∀ a : C, η.app a = ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a))
    := by
  constructor
  · intro h
    let vadj := promoteToVAdjunction uadj (fun a d => (h a d).left) (fun a d => (h a d).right)
    refine ⟨isTensoredVFunctor_of_vAdjunction L_C adj_C L_D adj_D vadj, vadj.unitVNatTrans, ?_⟩
    intro a
    let ηa : 𝟙_ V ⟶ (a ⟶[V] R.obj (L.obj a)) :=
      ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a))
    -- Unfold `vadj.unitVNatTrans.app` to `eId ≫ adjTheta`.
    change eId V (L.obj a) ≫ adjTheta uadj a (L.obj a) = ηa
    simp only [adjTheta, EnrichedFunctor.map_id_assoc, ePreComp]
    -- Unfold `ePreComp` and `L.comp V R` to compose `ηa` with `eId`.
    change eId V (R.obj (L.obj a)) ≫ (λ_ (R.obj (L.obj a) ⟶[V] R.obj (L.obj a))).inv ≫
        (ηa ▷ (R.obj (L.obj a) ⟶[V] R.obj (L.obj a))) ≫
        eComp V a (R.obj (L.obj a)) (R.obj (L.obj a)) = ηa
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    have hc : (a ⟶[V] R.obj (L.obj a)) ◁ eId V (R.obj (L.obj a)) ≫
        eComp V a (R.obj (L.obj a)) (R.obj (L.obj a)) = (ρ_ _).hom := by
      rw [← Category.comp_id (ρ_ _).hom, ← Iso.inv_comp_eq, e_comp_id]
    rw [hc, rightUnitor_naturality]
    have hlr : (λ_ (𝟙_ V)).inv ≫ (ρ_ (𝟙_ V)).hom = 𝟙 (𝟙_ V) := by monoidal
    rw [reassoc_of% hlr]
  · rintro ⟨hL, η, hη⟩
    let vadj := vAdjunctionOfTensored L_C adj_C L_D adj_D uadj hL η hη
    intro a d
    exact ⟨(vadj.homIso a d).hom_inv_id, (vadj.homIso a d).inv_hom_id⟩

/-- Corollary 4.6 (`cor:LiftToVAdjunction`, sharp form): Specializing Theorem 4.5 to tensored
`V`-categories `C, D` (under `[MonoidalClosed V]`). -/
theorem vAdjunction_iff_isTensoredVFunctor_of_tensored [MonoidalClosed V]
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (hC : IsTensored V C) (hD : IsTensored V D)
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (uadj : L.forget ⊣ R.forget) :
    (∀ (a : C) (d : D),
        adjTheta uadj a d ≫ adjKappa uadj a d = 𝟙 _ ∧
          adjKappa uadj a d ≫ adjTheta uadj a d = 𝟙 _) ↔
      IsTensoredVFunctor
        (chooseLeftAdj hC.isOplaxTensored).fst (chooseLeftAdj hC.isOplaxTensored).snd
        (chooseLeftAdj hD.isOplaxTensored).fst (chooseLeftAdj hD.isOplaxTensored).snd L ∧
        ∃ η : VNatTrans (EnrichedFunctor.id V C) (L.comp V R),
          ∀ a : C, η.app a = ForgetEnrichment.homTo V (uadj.unit.app (ForgetEnrichment.of V a)) :=
  vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural _ _ _ _ uadj

end TensoredVFunctors

end

end Papers.arxiv_1809_09782
