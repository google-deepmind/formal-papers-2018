module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meven Bertrand, Jurriaan Rot, "Coalgebraic
   Determinization of Alternating Automata", arXiv:1804.02546, https://arxiv.org/abs/1804.02546.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02546.Defs
public import Mathlib.Order.UpperLower.Closure

/-!
# Order Monads and the Distributive Law `Dn Up ⟹ Up Dn`

This module formalizes Section 4.2 (up to the monad structure on `Up Dn`) and Appendices A.1–A.3
of Bertrand and Rot, *Coalgebraic Determinization of Alternating Automata* (`arXiv:1804.02546`):

- Beck's composition of monads via a distributive law between monads (Proposition, Section 4.2).
- The preliminary order lemmas on closures, unions, direct images, and intersections
  (Appendix A.1, Lemmas `\label{closun}`).
- The upset monad `Up` (ordered by reverse inclusion) and downset monad `Dn` (ordered by
  inclusion) on `PartOrd` (Section 4.2, Appendix A.2).
- The isomorphism `Dn ∘ O ≅ P` for downwards closed sets of a discrete order (Proposition,
  Section 4.2).
- The distributive law `λ : Dn Up ⟹ Up Dn` between monads on `PartOrd` and the resulting
  composite monad `Up Dn` (Theorem and Corollary, Section 4.2, Appendix A.3).
-/

public section

namespace Papers.arxiv_1804_02546

open CategoryTheory

universe v u

section MonadComposition

/-- Proposition (Composition of monads, Section 4.2): given two monads `T₁` and `T₂` on `C` and a
distributive law `λ : T₁ T₂ ⟹ T₂ T₁` (`T₂ ⋙ T₁ ⟶ T₁ ⋙ T₂`), the composite functor `T₁ ⋙ T₂`
(written `T₂ ∘ T₁`) carries a monad structure with unit `η₁ ≫ η₂` and multiplication
`T₂ λ_{T₁} ≫ μ₂_{T₁²} ≫ T₂ μ₁`. -/
@[expose]
def MonadDistributiveLaw.compMonad {C : Type u} [Category.{v} C]
    {T₁ T₂ : Monad C} (d : MonadDistributiveLaw T₁ T₂) : Monad C where
  toFunctor := T₁.toFunctor ⋙ T₂.toFunctor
  η :=
    { app X := T₁.η.app X ≫ T₂.η.app (T₁.obj X)
      naturality X Y f := by
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
        have h1 : f ≫ T₁.η.app Y = T₁.η.app X ≫ T₁.map f := T₁.η.naturality f
        have h2 : T₁.map f ≫ T₂.η.app (T₁.obj Y) =
            T₂.η.app (T₁.obj X) ≫ T₂.map (T₁.map f) := T₂.η.naturality (T₁.map f)
        calc
          f ≫ T₁.η.app Y ≫ T₂.η.app (T₁.obj Y)
            = (f ≫ T₁.η.app Y) ≫ T₂.η.app (T₁.obj Y) := (Category.assoc _ _ _).symm
          _ = (T₁.η.app X ≫ T₁.map f) ≫ T₂.η.app (T₁.obj Y) := by rw [h1]
          _ = T₁.η.app X ≫ T₁.map f ≫ T₂.η.app (T₁.obj Y) := Category.assoc _ _ _
          _ = T₁.η.app X ≫ T₂.η.app (T₁.obj X) ≫ T₂.map (T₁.map f) := by rw [h2]
          _ = (T₁.η.app X ≫ T₂.η.app (T₁.obj X)) ≫ T₂.map (T₁.map f) :=
              (Category.assoc _ _ _).symm }
  μ :=
    { app X := T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
        T₂.map (T₁.μ.app X)
      naturality X Y f := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        have hnat_d : T₁.map (T₂.map (T₁.map f)) ≫ d.natTrans.app (T₁.obj Y) =
            d.natTrans.app (T₁.obj X) ≫ T₂.map (T₁.map (T₁.map f)) :=
          d.natTrans.naturality (T₁.map f)
        have hnat_μ₂ : T₂.map (T₂.map (T₁.map (T₁.map f))) ≫ T₂.μ.app (T₁.obj (T₁.obj Y)) =
            T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.map (T₁.map f)) :=
          T₂.μ.naturality (T₁.map (T₁.map f))
        have hnat_μ₁ : T₁.map (T₁.map f) ≫ T₁.μ.app Y = T₁.μ.app X ≫ T₁.map f :=
          T₁.μ.naturality f
        calc
          T₂.map (T₁.map (T₂.map (T₁.map f))) ≫ T₂.map (d.natTrans.app (T₁.obj Y)) ≫
              T₂.μ.app (T₁.obj (T₁.obj Y)) ≫ T₂.map (T₁.μ.app Y)
            = (T₂.map (T₁.map (T₂.map (T₁.map f))) ≫ T₂.map (d.natTrans.app (T₁.obj Y))) ≫
                T₂.μ.app (T₁.obj (T₁.obj Y)) ≫ T₂.map (T₁.μ.app Y) := by
              simp only [Category.assoc]
          _ = T₂.map (d.natTrans.app (T₁.obj X) ≫ T₂.map (T₁.map (T₁.map f))) ≫
                T₂.μ.app (T₁.obj (T₁.obj Y)) ≫ T₂.map (T₁.μ.app Y) := by
              rw [← T₂.map_comp, hnat_d]
          _ = T₂.map (d.natTrans.app (T₁.obj X)) ≫
                (T₂.map (T₂.map (T₁.map (T₁.map f))) ≫ T₂.μ.app (T₁.obj (T₁.obj Y))) ≫
                T₂.map (T₁.μ.app Y) := by
              rw [T₂.map_comp, Category.assoc, Category.assoc]
          _ = T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
                (T₂.map (T₁.map (T₁.map f)) ≫ T₂.map (T₁.μ.app Y)) := by
              rw [hnat_μ₂, Category.assoc]
          _ = T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
                T₂.map (T₁.μ.app X ≫ T₁.map f) := by
              rw [← T₂.map_comp, hnat_μ₁]
          _ = (T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
                T₂.map (T₁.μ.app X)) ≫ T₂.map (T₁.map f) := by
              rw [T₂.map_comp, Category.assoc, Category.assoc] }
  left_unit X := by
    dsimp only [Functor.comp_obj]
    have hnat_η₂ : d.natTrans.app (T₁.obj X) ≫ T₂.η.app (T₂.obj (T₁.obj (T₁.obj X))) =
        T₂.η.app (T₁.obj (T₂.obj (T₁.obj X))) ≫ T₂.map (d.natTrans.app (T₁.obj X)) :=
      T₂.η.naturality (d.natTrans.app (T₁.obj X))
    have hlu₁ : T₁.η.app (T₁.obj X) ≫ T₁.μ.app X = 𝟙 (T₁.obj X) := T₁.left_unit X
    have hlu₂ : T₂.η.app (T₂.obj (T₁.obj (T₁.obj X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) =
        𝟙 (T₂.obj (T₁.obj (T₁.obj X))) := T₂.left_unit (T₁.obj (T₁.obj X))
    calc
      (T₁.η.app (T₂.obj (T₁.obj X)) ≫ T₂.η.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
          T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
          T₂.map (T₁.μ.app X)
        = T₁.η.app (T₂.obj (T₁.obj X)) ≫
            (T₂.η.app (T₁.obj (T₂.obj (T₁.obj X))) ≫ T₂.map (d.natTrans.app (T₁.obj X))) ≫
            T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
          simp only [Category.assoc]
      _ = T₁.η.app (T₂.obj (T₁.obj X)) ≫ d.natTrans.app (T₁.obj X) ≫
            (T₂.η.app (T₂.obj (T₁.obj (T₁.obj X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X))) ≫
            T₂.map (T₁.μ.app X) := by
          rw [← hnat_η₂, Category.assoc, Category.assoc]
      _ = (T₁.η.app (T₂.obj (T₁.obj X)) ≫ d.natTrans.app (T₁.obj X)) ≫
            T₂.map (T₁.μ.app X) := by
          have hid : 𝟙 (T₂.obj (T₁.obj (T₁.obj X))) ≫ T₂.map (T₁.μ.app X) =
              T₂.map (T₁.μ.app X) := Category.id_comp _
          rw [hlu₂, hid, Category.assoc]
      _ = T₂.map (T₁.η.app (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
          rw [d.unit_left]
      _ = T₂.map (T₁.η.app (T₁.obj X) ≫ T₁.μ.app X) := (T₂.map_comp _ _).symm
      _ = 𝟙 (T₂.obj (T₁.obj X)) := by
          rw [hlu₁]
          exact T₂.map_id _
  right_unit X := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hru₁ : T₁.map (T₁.η.app X) ≫ T₁.μ.app X = 𝟙 (T₁.obj X) := T₁.right_unit X
    have hru₂ : T₂.map (T₂.η.app (T₁.obj (T₁.obj X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) =
        𝟙 (T₂.obj (T₁.obj (T₁.obj X))) := T₂.right_unit (T₁.obj (T₁.obj X))
    calc
      T₂.map (T₁.map (T₁.η.app X ≫ T₂.η.app (T₁.obj X))) ≫
          T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
          T₂.map (T₁.μ.app X)
        = T₂.map (T₁.map (T₁.η.app X) ≫ T₁.map (T₂.η.app (T₁.obj X)) ≫
            d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
            T₂.map (T₁.μ.app X) := by
          rw [← Category.assoc, ← T₂.map_comp, T₁.map_comp, Category.assoc]
      _ = T₂.map (T₁.map (T₁.η.app X) ≫ T₂.η.app (T₁.obj (T₁.obj X))) ≫
            T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
          rw [d.unit_right]
      _ = T₂.map (T₁.map (T₁.η.app X)) ≫
            (T₂.map (T₂.η.app (T₁.obj (T₁.obj X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X))) ≫
            T₂.map (T₁.μ.app X) := by
          rw [T₂.map_comp, Category.assoc, Category.assoc]
      _ = T₂.map (T₁.map (T₁.η.app X)) ≫ T₂.map (T₁.μ.app X) := by
          rw [hru₂, Category.id_comp]
      _ = T₂.map (T₁.map (T₁.η.app X) ≫ T₁.μ.app X) := (T₂.map_comp _ _).symm
      _ = 𝟙 (T₂.obj (T₁.obj X)) := by
          rw [hru₁]
          exact T₂.map_id _
  assoc X := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hnat_d1 : T₁.map (T₂.map (T₁.μ.app X)) ≫ d.natTrans.app (T₁.obj X) =
        d.natTrans.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.map (T₁.μ.app X)) :=
      d.natTrans.naturality (T₁.μ.app X)
    have hnat_d2 : T₁.map (T₂.map (d.natTrans.app (T₁.obj X))) ≫
          d.natTrans.app (T₂.obj (T₁.obj (T₁.obj X))) =
        d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X))) ≫
          T₂.map (T₁.map (d.natTrans.app (T₁.obj X))) :=
      d.natTrans.naturality (d.natTrans.app (T₁.obj X))
    have hnat_μ₂_a : T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₂.obj (T₁.obj (T₁.obj X)))) =
        T₂.μ.app (T₁.obj (T₁.obj (T₂.obj (T₁.obj X)))) ≫
          T₂.map (T₁.map (d.natTrans.app (T₁.obj X))) :=
      T₂.μ.naturality (T₁.map (d.natTrans.app (T₁.obj X)))
    have hnat_μ₂_b : T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₂.obj (T₁.obj (T₁.obj (T₁.obj X)))) =
        T₂.μ.app (T₁.obj (T₂.obj (T₁.obj (T₁.obj X)))) ≫
          T₂.map (d.natTrans.app (T₁.obj (T₁.obj X))) :=
      T₂.μ.naturality (d.natTrans.app (T₁.obj (T₁.obj X)))
    have hnat_μ₂_c : T₂.map (T₂.map (T₁.map (T₁.μ.app X))) ≫
          T₂.μ.app (T₁.obj (T₁.obj X)) =
        T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) ≫ T₂.map (T₁.map (T₁.μ.app X)) :=
      T₂.μ.naturality (T₁.map (T₁.μ.app X))
    have hnat_μ₂_d : T₂.map (T₂.map (T₁.μ.app (T₁.obj X))) ≫
          T₂.μ.app (T₁.obj (T₁.obj X)) =
        T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) ≫ T₂.map (T₁.μ.app (T₁.obj X)) :=
      T₂.μ.naturality (T₁.μ.app (T₁.obj X))
    have hLHS : T₂.map (T₁.map (T₂.map (d.natTrans.app (T₁.obj X)) ≫
          T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X))) ≫
        T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
        T₂.map (T₁.μ.app X) =
      T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
        T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
        T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
        (T₂.map (T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
        (T₂.map (T₁.map (T₁.μ.app X)) ≫ T₂.map (T₁.μ.app X)) := by
      have hmid : T₁.map (T₂.map (d.natTrans.app (T₁.obj X)) ≫
            T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X)) ≫
          d.natTrans.app (T₁.obj X) =
        d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X))) ≫
          T₂.map (T₁.map (d.natTrans.app (T₁.obj X))) ≫
          T₂.map (d.natTrans.app (T₁.obj (T₁.obj X))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) ≫
          T₂.map (T₁.map (T₁.μ.app X)) := by
        calc
          T₁.map (T₂.map (d.natTrans.app (T₁.obj X)) ≫
              T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X)) ≫
              d.natTrans.app (T₁.obj X)
            = T₁.map (T₂.map (d.natTrans.app (T₁.obj X))) ≫
                T₁.map (T₂.μ.app (T₁.obj (T₁.obj X))) ≫
                (T₁.map (T₂.map (T₁.μ.app X)) ≫ d.natTrans.app (T₁.obj X)) := by
              rw [T₁.map_comp, T₁.map_comp, Category.assoc, Category.assoc]
          _ = T₁.map (T₂.map (d.natTrans.app (T₁.obj X))) ≫
                (T₁.map (T₂.μ.app (T₁.obj (T₁.obj X))) ≫ d.natTrans.app (T₁.obj (T₁.obj X))) ≫
                T₂.map (T₁.map (T₁.μ.app X)) := by
              rw [hnat_d1, Category.assoc]
          _ = (T₁.map (T₂.map (d.natTrans.app (T₁.obj X))) ≫
                d.natTrans.app (T₂.obj (T₁.obj (T₁.obj X)))) ≫
                T₂.map (d.natTrans.app (T₁.obj (T₁.obj X))) ≫
                T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) ≫
                T₂.map (T₁.map (T₁.μ.app X)) := by
              rw [d.mul_right, Category.assoc, Category.assoc, Category.assoc]
          _ = d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X))) ≫
                T₂.map (T₁.map (d.natTrans.app (T₁.obj X))) ≫
                T₂.map (d.natTrans.app (T₁.obj (T₁.obj X))) ≫
                T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) ≫
                T₂.map (T₁.map (T₁.μ.app X)) := by
              rw [hnat_d2, Category.assoc]
      calc
        T₂.map (T₁.map (T₂.map (d.natTrans.app (T₁.obj X)) ≫
            T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X))) ≫
            T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
            T₂.map (T₁.μ.app X)
          = T₂.map (T₁.map (T₂.map (d.natTrans.app (T₁.obj X)) ≫
              T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X)) ≫
              d.natTrans.app (T₁.obj X)) ≫
              T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
            rw [← Category.assoc, ← T₂.map_comp]
        _ = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
              T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
              T₂.map (T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
              (T₂.map (T₂.map (T₁.map (T₁.μ.app X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X))) ≫
              T₂.map (T₁.μ.app X) := by
            rw [hmid, T₂.map_comp, T₂.map_comp, T₂.map_comp, T₂.map_comp]
            simp only [Category.assoc]
        _ = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
              T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
              (T₂.map (T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
                T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
              (T₂.map (T₁.map (T₁.μ.app X)) ≫ T₂.map (T₁.μ.app X)) := by
            rw [hnat_μ₂_c]
            simp only [Category.assoc]
    have hRHS : (T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₂.obj (T₁.obj X)))) ≫
          T₂.map (T₁.μ.app (T₂.obj (T₁.obj X)))) ≫
        T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
        T₂.map (T₁.μ.app X) =
      T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
        T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
        T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
        (T₂.μ.app (T₂.obj (T₁.obj (T₁.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
        (T₂.map (T₁.μ.app (T₁.obj X)) ≫ T₂.map (T₁.μ.app X)) := by
      calc
        (T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
            T₂.μ.app (T₁.obj (T₁.obj (T₂.obj (T₁.obj X)))) ≫
            T₂.map (T₁.μ.app (T₂.obj (T₁.obj X)))) ≫
            T₂.map (d.natTrans.app (T₁.obj X)) ≫ T₂.μ.app (T₁.obj (T₁.obj X)) ≫
            T₂.map (T₁.μ.app X)
          = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.μ.app (T₁.obj (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.map (T₁.μ.app (T₂.obj (T₁.obj X)) ≫ d.natTrans.app (T₁.obj X)) ≫
              T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
            simp only [Category.assoc, T₂.map_comp]
        _ = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              (T₂.μ.app (T₁.obj (T₁.obj (T₂.obj (T₁.obj X)))) ≫
                T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
              T₂.map (d.natTrans.app (T₁.obj (T₁.obj X))) ≫
              T₂.map (T₂.map (T₁.μ.app (T₁.obj X))) ≫
              T₂.μ.app (T₁.obj (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
            rw [d.mul_left, T₂.map_comp, T₂.map_comp]
            simp only [Category.assoc]
        _ = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
              (T₂.μ.app (T₁.obj (T₂.obj (T₁.obj (T₁.obj X)))) ≫
                T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
              (T₂.map (T₂.map (T₁.μ.app (T₁.obj X))) ≫ T₂.μ.app (T₁.obj (T₁.obj X))) ≫
              T₂.map (T₁.μ.app X) := by
            rw [← hnat_μ₂_a]
            simp only [Category.assoc]
        _ = T₂.map (d.natTrans.app (T₁.obj (T₂.obj (T₁.obj X)))) ≫
              T₂.map (T₂.map (T₁.map (d.natTrans.app (T₁.obj X)))) ≫
              T₂.map (T₂.map (d.natTrans.app (T₁.obj (T₁.obj X)))) ≫
              (T₂.μ.app (T₂.obj (T₁.obj (T₁.obj (T₁.obj X)))) ≫
                T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
              (T₂.map (T₁.μ.app (T₁.obj X)) ≫ T₂.map (T₁.μ.app X)) := by
            rw [← hnat_μ₂_b, hnat_μ₂_d]
            simp only [Category.assoc]
    have hT₂ : T₂.map (T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) =
        T₂.μ.app (T₂.obj (T₁.obj (T₁.obj (T₁.obj X)))) ≫
          T₂.μ.app (T₁.obj (T₁.obj (T₁.obj X))) :=
      T₂.assoc (T₁.obj (T₁.obj (T₁.obj X)))
    have hT₁ : T₂.map (T₁.map (T₁.μ.app X)) ≫ T₂.map (T₁.μ.app X) =
        T₂.map (T₁.μ.app (T₁.obj X)) ≫ T₂.map (T₁.μ.app X) := by
      rw [← T₂.map_comp, ← T₂.map_comp, T₁.assoc X]
    rw [hLHS, hRHS, hT₂, hT₁]

end MonadComposition

section PreliminaryOrderLemmas

/-- Lemma (Downwards closure and union, Appendix A.1): for any set of sets `S`,
`⋃₀ (lowerClosure S) = ⋃₀ S`. -/
theorem sUnion_lowerClosure_eq_sUnion {α : Type u} (S : Set (Set α)) :
    ⋃₀ (lowerClosure S : Set (Set α)) = ⋃₀ S := by
  ext x
  constructor
  · rintro ⟨t, ⟨s, hs, hts⟩, hxt⟩
    exact ⟨s, hs, hts hxt⟩
  · rintro ⟨s, hs, hxs⟩
    exact ⟨s, subset_lowerClosure hs, hxs⟩

/-- Lemma (Order closure and direct image, Appendix A.1, upward version): for a
monotone map `f : X →o Y` and `P ⊆ X`, `upperClosure (f '' upperClosure P) = upperClosure (f '' P)`.
-/
theorem upperClosure_image_upperClosure {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    (f : X →o Y) (P : Set X) :
    upperClosure (f '' (upperClosure P : Set X)) = upperClosure (f '' P) := by
  apply UpperSet.ext
  ext y
  simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, ⟨p, hp, hpx⟩, rfl⟩, hfxy⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, (f.monotone hpx).trans hfxy⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hfpy⟩
    exact ⟨f p, ⟨p, ⟨p, hp, le_rfl⟩, rfl⟩, hfpy⟩

/-- Lemma (Order closure and direct image, Appendix A.1, downward version): for a
monotone map `f : X →o Y` and `P ⊆ X`, `lowerClosure (f '' lowerClosure P) = lowerClosure (f '' P)`.
-/
theorem lowerClosure_image_lowerClosure {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    (f : X →o Y) (P : Set X) :
    lowerClosure (f '' (lowerClosure P : Set X)) = lowerClosure (f '' P) := by
  apply LowerSet.ext
  ext y
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, ⟨p, hp, hxp⟩, rfl⟩, hyfx⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, hyfx.trans (f.monotone hxp)⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hyfp⟩
    exact ⟨f p, ⟨p, ⟨p, hp, le_rfl⟩, rfl⟩, hyfp⟩

/-- Lemma (Upwards closure and intersection, Appendix A.1): for a set of sets
`S` and a set `t`, `∀ s ∈ upperClosure S, (t ∩ s).Nonempty` iff `∀ s ∈ S, (t ∩ s).Nonempty`. -/
theorem forall_mem_upperClosure_inter_nonempty_iff {α : Type u} (S : Set (Set α)) (t : Set α) :
    (∀ s ∈ (upperClosure S : Set (Set α)), (t ∩ s).Nonempty) ↔
      ∀ s ∈ S, (t ∩ s).Nonempty := by
  constructor
  · intro h s hs
    exact h s (subset_upperClosure hs)
  · rintro h s ⟨u, hu, hus⟩
    rcases h u hu with ⟨x, hxt, hxu⟩
    exact ⟨x, hxt, hus hxu⟩

end PreliminaryOrderLemmas

section UpsetAndDownsetMonads

/-- The upset endofunctor `Up : PartOrd.{u} ⥤ PartOrd.{u}` sending a poset `X` to `UpperSet X`
(ordered by reverse inclusion) and a monotone map `f` to `P ↦ upperClosure (f '' P)`
(Section 4.2, Appendix A.2). -/
@[expose]
def upsetFunctor : PartOrd.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of (UpperSet X)
  map f := PartOrd.ofHom
    ⟨fun P ↦ upperClosure (f '' (P : Set _)),
      fun _ _ hPQ ↦ upperClosure_anti (Set.image_mono (UpperSet.coe_subset_coe.mpr hPQ))⟩
  map_id _ := PartOrd.ext fun P ↦ by
    change upperClosure (id '' (P : Set _)) = P
    rw [Set.image_id, UpperSet.upperClosure]
  map_comp f g := PartOrd.ext fun P ↦ by
    change upperClosure ((g ∘ f) '' (P : Set _)) =
      upperClosure (g '' (upperClosure (f '' (P : Set _)) : Set _))
    rw [upperClosure_image_upperClosure g.hom (f '' (P : Set _)), Set.image_comp]

/-- Proposition (Upset monad, Section 4.2, Appendix A.2): `(Up, η^Up, μ^Up)` is a monad on
`PartOrd`, with unit `x ↦ UpperSet.Ici x` and multiplication `S ↦ sInf S` (union of upsets). -/
@[expose]
def upsetMonad : Monad PartOrd.{u} where
  toFunctor := upsetFunctor.{u}
  η :=
    { app X := PartOrd.ofHom ⟨UpperSet.Ici, (UpperSet.Ici_strictMono X).monotone⟩
      naturality X Y f := PartOrd.ext fun (x : X) ↦ by
        change UpperSet.Ici (f x) = upperClosure (f '' (UpperSet.Ici x : Set X))
        rw [← upperClosure_singleton x, upperClosure_image_upperClosure f.hom {x},
          Set.image_singleton, upperClosure_singleton] }
  μ :=
    { app X := PartOrd.ofHom
        ⟨fun (S : UpperSet (UpperSet X)) ↦ sInf (S : Set (UpperSet X)),
          fun _ _ hS ↦ sInf_le_sInf (UpperSet.coe_subset_coe.mpr hS)⟩
      naturality X Y f := PartOrd.ext fun (S : UpperSet (UpperSet X)) ↦ by
        change sInf (upperClosure ((fun s : UpperSet X ↦ upperClosure (f '' (s : Set X))) ''
            (S : Set (UpperSet X))) : Set (UpperSet Y)) =
          upperClosure (f '' (↑(sInf (S : Set (UpperSet X))) : Set X))
        apply UpperSet.ext
        ext y
        simp only [SetLike.mem_coe, UpperSet.mem_sInf_iff, mem_upperClosure, Set.mem_image]
        constructor
        · rintro ⟨t, ⟨_, ⟨s, hs, rfl⟩, hle⟩, hyt⟩
          have hsub : (t : Set Y) ⊆ (upperClosure (f '' (s : Set X)) : Set Y) :=
            UpperSet.coe_subset_coe.mpr hle
          rcases mem_upperClosure.mp (hsub hyt) with ⟨_, ⟨x, hxs, rfl⟩, hfxy⟩
          exact ⟨f x, ⟨x, ⟨s, hs, hxs⟩, rfl⟩, hfxy⟩
        · rintro ⟨_, ⟨x, ⟨s, hs, hxs⟩, rfl⟩, hfxy⟩
          refine ⟨upperClosure (f '' (s : Set X)), ?_,
            mem_upperClosure.mpr ⟨f x, ⟨x, hxs, rfl⟩, hfxy⟩⟩
          exact ⟨upperClosure (f '' (s : Set X)), ⟨s, hs, rfl⟩, le_rfl⟩ }
  left_unit X := PartOrd.ext fun (P : UpperSet X) ↦ by
    change sInf (UpperSet.Ici P : Set (UpperSet X)) = P
    apply UpperSet.ext
    ext x
    simp only [SetLike.mem_coe, UpperSet.mem_sInf_iff, UpperSet.mem_Ici_iff]
    constructor
    · rintro ⟨Q, hPQ, hxQ⟩
      exact (UpperSet.coe_subset_coe.mpr hPQ) hxQ
    · intro hxP
      exact ⟨P, le_rfl, hxP⟩
  right_unit X := PartOrd.ext fun (P : UpperSet X) ↦ by
    change sInf (upperClosure (UpperSet.Ici '' (P : Set X)) : Set (UpperSet X)) = P
    apply UpperSet.ext
    ext x
    simp only [SetLike.mem_coe, UpperSet.mem_sInf_iff, mem_upperClosure, Set.mem_image]
    constructor
    · rintro ⟨Q, ⟨_, ⟨p, hp, rfl⟩, hle⟩, hxQ⟩
      have hsub : (Q : Set X) ⊆ (UpperSet.Ici p : Set X) := UpperSet.coe_subset_coe.mpr hle
      exact P.upper (UpperSet.mem_Ici_iff.mp (hsub hxQ)) hp
    · intro hxP
      exact ⟨UpperSet.Ici x, ⟨UpperSet.Ici x, ⟨x, hxP, rfl⟩, le_rfl⟩,
        UpperSet.mem_Ici_iff.mpr le_rfl⟩
  assoc X := PartOrd.ext fun (S : UpperSet (UpperSet (UpperSet X))) ↦ by
    change sInf (upperClosure ((fun s : UpperSet (UpperSet X) ↦
        sInf (s : Set (UpperSet X))) '' (S : Set (UpperSet (UpperSet X)))) : Set (UpperSet X)) =
      sInf (↑(sInf (S : Set (UpperSet (UpperSet X)))) : Set (UpperSet X))
    apply UpperSet.ext
    ext x
    simp only [SetLike.mem_coe, UpperSet.mem_sInf_iff, mem_upperClosure, Set.mem_image]
    constructor
    · rintro ⟨Q, ⟨_, ⟨s, hs, rfl⟩, hle⟩, hxQ⟩
      have hsub : (Q : Set X) ⊆ (↑(sInf (s : Set (UpperSet X))) : Set X) :=
        UpperSet.coe_subset_coe.mpr hle
      rcases UpperSet.mem_sInf_iff.mp (hsub hxQ) with ⟨t, hts, hxt⟩
      exact ⟨t, ⟨s, hs, hts⟩, hxt⟩
    · rintro ⟨t, ⟨s, hs, hts⟩, hxt⟩
      exact ⟨sInf (s : Set (UpperSet X)),
        ⟨sInf (s : Set (UpperSet X)), ⟨s, hs, rfl⟩, le_rfl⟩,
        UpperSet.mem_sInf_iff.mpr ⟨t, hts, hxt⟩⟩

/-- The downset endofunctor `Dn : PartOrd.{u} ⥤ PartOrd.{u}` sending a poset `X` to `LowerSet X`
(ordered by inclusion) and a monotone map `f` to `P ↦ lowerClosure (f '' P)`
(Section 4.2, Appendix A.2). -/
@[expose]
def downsetFunctor : PartOrd.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of (LowerSet X)
  map f := PartOrd.ofHom
    ⟨fun P ↦ lowerClosure (f '' (P : Set _)),
      fun _ _ hPQ ↦ lowerClosure_mono (Set.image_mono (LowerSet.coe_subset_coe.mpr hPQ))⟩
  map_id _ := PartOrd.ext fun P ↦ by
    change lowerClosure (id '' (P : Set _)) = P
    rw [Set.image_id, LowerSet.lowerClosure]
  map_comp f g := PartOrd.ext fun P ↦ by
    change lowerClosure ((g ∘ f) '' (P : Set _)) =
      lowerClosure (g '' (lowerClosure (f '' (P : Set _)) : Set _))
    rw [lowerClosure_image_lowerClosure g.hom (f '' (P : Set _)), Set.image_comp]

/-- Proposition (Downset monad, Section 4.2, Appendix A.2): `(Dn, η^Dn, μ^Dn)` is a monad on
`PartOrd`, with unit `x ↦ LowerSet.Iic x` and multiplication `S ↦ sSup S` (union of downsets). -/
@[expose]
def downsetMonad : Monad PartOrd.{u} where
  toFunctor := downsetFunctor.{u}
  η :=
    { app X := PartOrd.ofHom ⟨LowerSet.Iic, (LowerSet.Iic_strictMono X).monotone⟩
      naturality X Y f := PartOrd.ext fun (x : X) ↦ by
        change LowerSet.Iic (f x) = lowerClosure (f '' (LowerSet.Iic x : Set X))
        rw [← lowerClosure_singleton x, lowerClosure_image_lowerClosure f.hom {x},
          Set.image_singleton, lowerClosure_singleton] }
  μ :=
    { app X := PartOrd.ofHom
        ⟨fun (S : LowerSet (LowerSet X)) ↦ sSup (S : Set (LowerSet X)),
          fun _ _ hS ↦ sSup_le_sSup (LowerSet.coe_subset_coe.mpr hS)⟩
      naturality X Y f := PartOrd.ext fun (S : LowerSet (LowerSet X)) ↦ by
        change sSup (lowerClosure ((fun s : LowerSet X ↦ lowerClosure (f '' (s : Set X))) ''
            (S : Set (LowerSet X))) : Set (LowerSet Y)) =
          lowerClosure (f '' (↑(sSup (S : Set (LowerSet X))) : Set X))
        apply LowerSet.ext
        ext y
        simp only [SetLike.mem_coe, LowerSet.mem_sSup_iff, mem_lowerClosure, Set.mem_image]
        constructor
        · rintro ⟨t, ⟨_, ⟨s, hs, rfl⟩, hle⟩, hyt⟩
          have hsub : (t : Set Y) ⊆ (lowerClosure (f '' (s : Set X)) : Set Y) :=
            LowerSet.coe_subset_coe.mpr hle
          rcases mem_lowerClosure.mp (hsub hyt) with ⟨_, ⟨x, hxs, rfl⟩, hyfx⟩
          exact ⟨f x, ⟨x, ⟨s, hs, hxs⟩, rfl⟩, hyfx⟩
        · rintro ⟨_, ⟨x, ⟨s, hs, hxs⟩, rfl⟩, hyfx⟩
          refine ⟨lowerClosure (f '' (s : Set X)), ?_,
            mem_lowerClosure.mpr ⟨f x, ⟨x, hxs, rfl⟩, hyfx⟩⟩
          exact ⟨lowerClosure (f '' (s : Set X)), ⟨s, hs, rfl⟩, le_rfl⟩ }
  left_unit X := PartOrd.ext fun (P : LowerSet X) ↦ by
    change sSup (LowerSet.Iic P : Set (LowerSet X)) = P
    apply LowerSet.ext
    ext x
    simp only [SetLike.mem_coe, LowerSet.mem_sSup_iff, LowerSet.mem_Iic_iff]
    constructor
    · rintro ⟨Q, hQP, hxQ⟩
      exact (LowerSet.coe_subset_coe.mpr hQP) hxQ
    · intro hxP
      exact ⟨P, le_rfl, hxP⟩
  right_unit X := PartOrd.ext fun (P : LowerSet X) ↦ by
    change sSup (lowerClosure (LowerSet.Iic '' (P : Set X)) : Set (LowerSet X)) = P
    apply LowerSet.ext
    ext x
    simp only [SetLike.mem_coe, LowerSet.mem_sSup_iff, mem_lowerClosure, Set.mem_image]
    constructor
    · rintro ⟨Q, ⟨_, ⟨p, hp, rfl⟩, hle⟩, hxQ⟩
      have hsub : (Q : Set X) ⊆ (LowerSet.Iic p : Set X) := LowerSet.coe_subset_coe.mpr hle
      exact P.lower (LowerSet.mem_Iic_iff.mp (hsub hxQ)) hp
    · intro hxP
      exact ⟨LowerSet.Iic x, ⟨LowerSet.Iic x, ⟨x, hxP, rfl⟩, le_rfl⟩,
        LowerSet.mem_Iic_iff.mpr le_rfl⟩
  assoc X := PartOrd.ext fun (S : LowerSet (LowerSet (LowerSet X))) ↦ by
    change sSup (lowerClosure ((fun s : LowerSet (LowerSet X) ↦
        sSup (s : Set (LowerSet X))) '' (S : Set (LowerSet (LowerSet X)))) : Set (LowerSet X)) =
      sSup (↑(sSup (S : Set (LowerSet (LowerSet X)))) : Set (LowerSet X))
    apply LowerSet.ext
    ext x
    simp only [SetLike.mem_coe, LowerSet.mem_sSup_iff, mem_lowerClosure, Set.mem_image]
    constructor
    · rintro ⟨Q, ⟨_, ⟨s, hs, rfl⟩, hle⟩, hxQ⟩
      have hsub : (Q : Set X) ⊆ (↑(sSup (s : Set (LowerSet X))) : Set X) :=
        LowerSet.coe_subset_coe.mpr hle
      rcases LowerSet.mem_sSup_iff.mp (hsub hxQ) with ⟨t, hts, hxt⟩
      exact ⟨t, ⟨s, hs, hts⟩, hxt⟩
    · rintro ⟨t, ⟨s, hs, hts⟩, hxt⟩
      exact ⟨sSup (s : Set (LowerSet X)),
        ⟨sSup (s : Set (LowerSet X)), ⟨s, hs, rfl⟩, le_rfl⟩,
        LowerSet.mem_sSup_iff.mpr ⟨t, hts, hxt⟩⟩

/-- Proposition (Downwards closed sets of a discrete order, Section 4.2, set-level): every subset
of a discrete poset `(X, =)` is downwards closed. -/
theorem isLowerSet_discreteOrder {X : Type u} (P : Set X) :
    @IsLowerSet X (discretePartialOrder X).toLE P := by
  intro x y hxy hx
  exact hxy ▸ hx

/-- The canonical order isomorphism `LowerSet (O X) ≃o Set X` for any set `X`. -/
@[expose]
def lowerSetDiscreteOrderIso (X : Type u) :
    LowerSet (discreteOrderFunctor.obj X) ≃o Set X where
  toFun P := P.carrier
  invFun P := ⟨P, isLowerSet_discreteOrder P⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Proposition (Downwards closed sets of a discrete order, Section 4.2, functor-level): the
composite functor `O ⋙ Dn` is canonically naturally isomorphic to the powerset functor
`powersetPosetFunctor`. -/
@[expose]
def discreteCompDownsetIsoPowerset :
    discreteOrderFunctor.{u} ⋙ downsetFunctor.{u} ≅ powersetPosetFunctor.{u} :=
  NatIso.ofComponents (fun X ↦ PartOrd.Iso.mk (lowerSetDiscreteOrderIso X)) fun {X Y} f ↦
    PartOrd.ext fun (P : LowerSet (discreteOrderFunctor.obj X)) ↦ by
      change (@lowerClosure Y (discretePartialOrder Y).toPreorder (f '' P.carrier) : Set Y) =
        f '' P.carrier
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, hyz⟩
        have heq : y = f x := hyz
        exact ⟨x, hx, heq.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

end UpsetAndDownsetMonads

section DnUpDistributiveLaw

/-- The component `λ_X : Dn (Up X) → Up (Dn X)` of the distributive law from Section 4.2 and
Appendix A.3, defined by `λ_X S = {T ∈ Dn X | ∀ s ∈ S, s ∩ T ≠ ∅}`. -/
@[expose]
def dnUpDistLawApp (X : PartOrd.{u}) :
    PartOrd.of (LowerSet (UpperSet X)) ⟶ PartOrd.of (UpperSet (LowerSet X)) :=
  PartOrd.ofHom
    ⟨fun (S : LowerSet (UpperSet X)) ↦
      ⟨{T : LowerSet X | ∀ s ∈ S, ((s : Set X) ∩ (T : Set X)).Nonempty},
        fun T₁ T₂ hT h₁ s hs ↦ by
          rcases h₁ s hs with ⟨x, hxs, hxT₁⟩
          exact ⟨x, hxs, (LowerSet.coe_subset_coe.mpr hT) hxT₁⟩⟩,
      fun S₁ S₂ hS ↦ by
        rw [← UpperSet.coe_subset_coe]
        intro T hT s hs
        exact hT s ((LowerSet.coe_subset_coe.mpr hS) hs)⟩

@[simp]
lemma mem_dnUpDistLawApp_iff {X : PartOrd.{u}} (S : LowerSet (UpperSet X)) (T : LowerSet X) :
    T ∈ dnUpDistLawApp X S ↔ ∀ s ∈ S, ((s : Set X) ∩ (T : Set X)).Nonempty :=
  Iff.rfl

/-- Theorem (Distributive law, Section 4.2 and Appendix A.3): the family
`λ_X S = {T ∈ Dn X | ∀ s ∈ S, s ∩ T ≠ ∅}` is a distributive law between the monads `Dn` and `Up`
on `PartOrd`. -/
@[expose]
def dnUpDistributiveLaw : MonadDistributiveLaw downsetMonad.{u} upsetMonad.{u} where
  natTrans :=
    { app := dnUpDistLawApp
      naturality X Y f := PartOrd.ext fun (S : LowerSet (UpperSet X)) ↦ by
        apply UpperSet.ext
        ext (d : LowerSet Y)
        change (∀ u ∈ lowerClosure ((fun s : UpperSet X ↦ upperClosure (f '' (s : Set X))) ''
            (S : Set (UpperSet X))), ((u : Set Y) ∩ (d : Set Y)).Nonempty) ↔
          d ∈ upperClosure ((fun t : LowerSet X ↦ lowerClosure (f '' (t : Set X))) ''
            (dnUpDistLawApp X S : Set (LowerSet X)))
        constructor
        · intro hd
          have hstep : ∀ s ∈ S, ∃ x ∈ s, f x ∈ d := by
            intro s hs
            have hu : upperClosure (f '' (s : Set X)) ∈
                lowerClosure ((fun u : UpperSet X ↦ upperClosure (f '' (u : Set X))) ''
                  (S : Set (UpperSet X))) :=
              subset_lowerClosure ⟨s, hs, rfl⟩
            rcases hd (upperClosure (f '' (s : Set X))) hu with ⟨y, hyu, hyd⟩
            rcases mem_upperClosure.mp hyu with ⟨_, ⟨x, hxs, rfl⟩, hfxy⟩
            exact ⟨x, hxs, d.lower hfxy hyd⟩
          let W : Set X := {x : X | f x ∈ d}
          let t : LowerSet X := lowerClosure W
          have ht_in : t ∈ dnUpDistLawApp X S := by
            intro s hs
            rcases hstep s hs with ⟨x, hxs, hfx⟩
            exact ⟨x, hxs, subset_lowerClosure hfx⟩
          have ht_le : lowerClosure (f '' (t : Set X)) ≤ d := by
            rw [lowerClosure_le]
            rintro _ ⟨x, hx, rfl⟩
            rcases mem_lowerClosure.mp hx with ⟨w, hw, hxw⟩
            exact d.lower (f.hom.monotone hxw) hw
          exact mem_upperClosure.mpr ⟨lowerClosure (f '' (t : Set X)), ⟨t, ht_in, rfl⟩, ht_le⟩
        · intro hd u hu
          rcases mem_upperClosure.mp hd with ⟨_, ⟨t, ht_in, rfl⟩, ht_le⟩
          rcases mem_lowerClosure.mp hu with ⟨_, ⟨s, hs, rfl⟩, hus⟩
          rcases ht_in s hs with ⟨x, hxs, hxt⟩
          have hfx_u : f x ∈ (u : Set Y) :=
            (UpperSet.coe_subset_coe.mpr hus) (subset_upperClosure ⟨x, hxs, rfl⟩)
          have hfx_d : f x ∈ (d : Set Y) :=
            (LowerSet.coe_subset_coe.mpr ht_le) (subset_lowerClosure ⟨x, hxt, rfl⟩)
          exact ⟨f x, hfx_u, hfx_d⟩ }
  unit_left X := PartOrd.ext fun (S : UpperSet X) ↦ by
    apply UpperSet.ext
    ext (T : LowerSet X)
    change (∀ s ∈ LowerSet.Iic S, ((s : Set X) ∩ (T : Set X)).Nonempty) ↔
      T ∈ upperClosure (LowerSet.Iic '' (S : Set X))
    constructor
    · intro h
      rcases h S (LowerSet.mem_Iic_iff.mpr le_rfl) with ⟨s, hsS, hsT⟩
      exact mem_upperClosure.mpr ⟨LowerSet.Iic s, ⟨s, hsS, rfl⟩,
        fun x hx ↦ T.lower hx hsT⟩
    · intro hT s hs
      rcases mem_upperClosure.mp hT with ⟨_, ⟨x, hxS, rfl⟩, hle⟩
      have hxT : x ∈ T := (LowerSet.coe_subset_coe.mpr hle) le_rfl
      have hxs : x ∈ s := (UpperSet.coe_subset_coe.mpr hs) hxS
      exact ⟨x, hxs, hxT⟩
  unit_right X := PartOrd.ext fun (S : LowerSet X) ↦ by
    apply UpperSet.ext
    ext (T : LowerSet X)
    change (∀ t ∈ lowerClosure (UpperSet.Ici '' (S : Set X)),
        ((t : Set X) ∩ (T : Set X)).Nonempty) ↔ T ∈ UpperSet.Ici S
    constructor
    · intro h
      change S ≤ T
      intro s hsS
      have hmem : UpperSet.Ici s ∈ lowerClosure (UpperSet.Ici '' (S : Set X)) :=
        subset_lowerClosure ⟨s, hsS, rfl⟩
      rcases h (UpperSet.Ici s) hmem with ⟨x, hxs, hxT⟩
      exact T.lower hxs hxT
    · intro hST t ht
      rcases mem_lowerClosure.mp ht with ⟨_, ⟨s, hsS, rfl⟩, hts⟩
      have hsT : s ∈ T := (LowerSet.coe_subset_coe.mpr hST) hsS
      have hst : s ∈ t := (UpperSet.coe_subset_coe.mpr hts) le_rfl
      exact ⟨s, hst, hsT⟩
  mul_left X := PartOrd.ext fun (S : LowerSet (LowerSet (UpperSet X))) ↦ by
    apply UpperSet.ext
    ext (T : LowerSet X)
    change (∀ s ∈ sSup (S : Set (LowerSet (UpperSet X))),
        ((s : Set X) ∩ (T : Set X)).Nonempty) ↔
      T ∈ upperClosure ((fun W : LowerSet (LowerSet X) ↦ sSup (W : Set (LowerSet X))) ''
        (↑(dnUpDistLawApp (PartOrd.of (LowerSet X))
          (lowerClosure ((dnUpDistLawApp X) '' (S : Set (LowerSet (UpperSet X)))))) :
          Set (LowerSet (LowerSet X))))
    constructor
    · intro hT
      refine mem_upperClosure.mpr ⟨sSup (LowerSet.Iic T : Set (LowerSet X)), ?_, ?_⟩
      · refine ⟨LowerSet.Iic T, ?_, rfl⟩
        intro U hU
        rcases mem_lowerClosure.mp hU with ⟨_, ⟨s, hsS, rfl⟩, hUs⟩
        refine ⟨T, ?_, LowerSet.mem_Iic_iff.mpr le_rfl⟩
        have hT_in : T ∈ dnUpDistLawApp X s := fun t hts ↦
          hT t (LowerSet.mem_sSup_iff.mpr ⟨s, hsS, hts⟩)
        exact (UpperSet.coe_subset_coe.mpr hUs) hT_in
      · intro x hx
        rcases LowerSet.mem_sSup_iff.mp hx with ⟨u, huT, hxu⟩
        exact (LowerSet.coe_subset_coe.mpr huT) hxu
    · intro hT t ht
      rcases LowerSet.mem_sSup_iff.mp ht with ⟨s, hsS, hts⟩
      rcases mem_upperClosure.mp hT with ⟨_, ⟨W, hW, rfl⟩, hWT⟩
      have hmem : dnUpDistLawApp X s ∈
          lowerClosure ((dnUpDistLawApp X) '' (S : Set (LowerSet (UpperSet X)))) :=
        subset_lowerClosure ⟨s, hsS, rfl⟩
      rcases hW (dnUpDistLawApp X s) hmem with ⟨u, hu_lam, huW⟩
      rcases hu_lam t hts with ⟨x, hxt, hxu⟩
      have hxW : x ∈ sSup (W : Set (LowerSet X)) := LowerSet.mem_sSup_iff.mpr ⟨u, huW, hxu⟩
      exact ⟨x, hxt, (LowerSet.coe_subset_coe.mpr hWT) hxW⟩
  mul_right X := PartOrd.ext fun (S : LowerSet (UpperSet (UpperSet X))) ↦ by
    apply UpperSet.ext
    ext (t : LowerSet X)
    change (∀ u ∈ lowerClosure ((fun s : UpperSet (UpperSet X) ↦ sInf (s : Set (UpperSet X))) ''
          (S : Set (UpperSet (UpperSet X)))), ((u : Set X) ∩ (t : Set X)).Nonempty) ↔
      t ∈ sInf (↑(upperClosure ((dnUpDistLawApp X) ''
        (↑(dnUpDistLawApp (PartOrd.of (UpperSet X)) S) : Set (LowerSet (UpperSet X))))) :
        Set (UpperSet (LowerSet X)))
    constructor
    · intro ht
      have hstep : ∀ s ∈ S, ∃ y ∈ s, ((y : Set X) ∩ (t : Set X)).Nonempty := by
        intro s hs
        have hmem : sInf (s : Set (UpperSet X)) ∈ lowerClosure
            ((fun u : UpperSet (UpperSet X) ↦ sInf (u : Set (UpperSet X))) ''
              (S : Set (UpperSet (UpperSet X)))) :=
          subset_lowerClosure ⟨s, hs, rfl⟩
        rcases ht (sInf (s : Set (UpperSet X))) hmem with ⟨x, hxs, hxt⟩
        rcases UpperSet.mem_sInf_iff.mp hxs with ⟨y, hys, hxy⟩
        exact ⟨y, hys, ⟨x, hxy, hxt⟩⟩
      let Y : Set (UpperSet X) := {y : UpperSet X | ((y : Set X) ∩ (t : Set X)).Nonempty}
      let T : LowerSet (UpperSet X) := lowerClosure Y
      have hT_lam : T ∈ dnUpDistLawApp (PartOrd.of (UpperSet X)) S := by
        intro s hs
        rcases hstep s hs with ⟨y, hys, hyt⟩
        exact ⟨y, hys, subset_lowerClosure hyt⟩
      have ht_lam : t ∈ dnUpDistLawApp X T := by
        intro y hy
        rcases mem_lowerClosure.mp hy with ⟨y₀, hy₀, hyy₀⟩
        rcases hy₀ with ⟨x, hxy₀, hxt⟩
        exact ⟨x, (UpperSet.coe_subset_coe.mpr hyy₀) hxy₀, hxt⟩
      exact UpperSet.mem_sInf_iff.mpr ⟨dnUpDistLawApp X T,
        subset_upperClosure ⟨T, hT_lam, rfl⟩, ht_lam⟩
    · intro ht u hu
      rcases UpperSet.mem_sInf_iff.mp ht with ⟨U, hU, htU⟩
      rcases mem_upperClosure.mp hU with ⟨_, ⟨T, hT, rfl⟩, hUT⟩
      have ht_T : t ∈ dnUpDistLawApp X T := (UpperSet.coe_subset_coe.mpr hUT) htU
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨s, hsS, rfl⟩, hus⟩
      rcases hT s hsS with ⟨y, hys, hyT⟩
      rcases ht_T y hyT with ⟨x, hxy, hxt⟩
      have hxs : x ∈ sInf (s : Set (UpperSet X)) := UpperSet.mem_sInf_iff.mpr ⟨y, hys, hxy⟩
      exact ⟨x, (UpperSet.coe_subset_coe.mpr hus) hxs, hxt⟩

/-- Corollary (Monad structure for `Up Dn`, Section 4.2): the composite functor `Dn ⋙ Up`
(written `Up Dn`) on `PartOrd` carries a monad structure induced by `dnUpDistributiveLaw`. -/
@[expose]
def upDnMonad : Monad PartOrd.{u} :=
  dnUpDistributiveLaw.{u}.compMonad

end DnUpDistributiveLaw

end Papers.arxiv_1804_02546
