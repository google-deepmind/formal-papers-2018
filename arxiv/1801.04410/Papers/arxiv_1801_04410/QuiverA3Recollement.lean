module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Zhang, "Reduction of wide
   subcategories and recollements", arXiv:1801.04410 (v3), https://arxiv.org/abs/1801.04410v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Papers.arxiv_1801_04410.QuiverA3Algebra
public import Papers.arxiv_1801_04410.WideRecollement
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

/-!
# The `A₃` Abelian Recollements (arXiv:1801.04410v3, Example 3.9)

This module constructs the three abelian recollements in Example 3.9 of Yingying Zhang's
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`).

## Main declarations

* `quiverA3Recollement`: `(Rep(Q₁), Rep(Q₃), Rep(Q₂))`.
* `recollementCongrEquiv`, `moduleA3Recollement`: `(Mod(Λ/ΛeΛ), Mod(Λ), Mod(eΛe))`.
* `fdQ3IStar`, `fdQ3ILowerStar`, `fdQ3IShriek`, `fdQ3JShriek`, `fdQ3JStar`, `fdQ3JLowerStar`,
  `fdQuiverA3Recollement`: `(mod(Q₁), mod(Q₃), mod(Q₂))` on pointwise finite-dimensional
  representations `(IsFinDim K _).FullSubcategory`.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`487-493`).
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe u t

/-! ### 1. Abelian Recollement `(Rep(Q₁), Rep(Q₃), Rep(Q₂))` -/

section QuiverRecollement

variable (K : Type u) [Field K]

/-- Left pullback `i^* : Rep(Q₃) ⥤ Rep(Q₁)` sending `X` to `cokernel (X.map α)`. -/
@[expose]
noncomputable def q3IStar :
    QuiverRep.{u, 0, 0, t} K Q3Vertex ⥤ QuiverRep.{u, 0, 0, t} K Q1Vertex where
  obj X := q1Rep (cokernel (X.map Q3Arrow.alphaPath))
  map {X Y} f := q1Hom (cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
    (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
    (f.naturality Q3Arrow.alphaPath))
  map_id X := by
    apply q1Rep_hom_ext
    refine (@q1Hom_app K _ (q1Rep (cokernel (X.map Q3Arrow.alphaPath)))
      (q1Rep (cokernel (X.map Q3Arrow.alphaPath)))
      (cokernel.map (X.map Q3Arrow.alphaPath) (X.map Q3Arrow.alphaPath)
        ((𝟙 X : X ⟶ X).app (Q3Vertex.v2 : Paths Q3Vertex))
        ((𝟙 X : X ⟶ X).app (Q3Vertex.v1 : Paths Q3Vertex))
        ((𝟙 X : X ⟶ X).naturality Q3Arrow.alphaPath))).trans
      (Eq.trans ?_ (NatTrans.id_app _ _).symm)
    apply Cofork.IsColimit.hom_ext (cokernelIsCokernel (X.map Q3Arrow.alphaPath))
    have hid : cokernel.π (X.map Q3Arrow.alphaPath) ≫
        cokernel.map (X.map Q3Arrow.alphaPath) (X.map Q3Arrow.alphaPath)
          ((𝟙 X : X ⟶ X).app (Q3Vertex.v2 : Paths Q3Vertex))
          ((𝟙 X : X ⟶ X).app (Q3Vertex.v1 : Paths Q3Vertex))
          ((𝟙 X : X ⟶ X).naturality Q3Arrow.alphaPath) =
        ((𝟙 X : X ⟶ X).app (Q3Vertex.v1 : Paths Q3Vertex)) ≫ cokernel.π (X.map Q3Arrow.alphaPath) :=
      cokernel.π_desc _ _ _
    have hid1 : (𝟙 X : X ⟶ X).app (Q3Vertex.v1 : Paths Q3Vertex) = 𝟙 _ := NatTrans.id_app X _
    exact hid.trans ((congrArg (· ≫ cokernel.π (X.map Q3Arrow.alphaPath)) hid1).trans
      ((id_comp _).trans (comp_id _).symm))
  map_comp {X Y Z} f g := by
    apply q1Rep_hom_ext
    have hl := @q1Hom_app K _
      (q1Rep (cokernel (X.map Q3Arrow.alphaPath)))
      (q1Rep (cokernel (Z.map Q3Arrow.alphaPath)))
      (cokernel.map (X.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
        ((f ≫ g).app (Q3Vertex.v2 : Paths Q3Vertex))
        ((f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex))
        ((f ≫ g).naturality Q3Arrow.alphaPath))
    have hf := @q1Hom_app K _
      (q1Rep (cokernel (X.map Q3Arrow.alphaPath)))
      (q1Rep (cokernel (Y.map Q3Arrow.alphaPath)))
      (cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
        (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
        (f.naturality Q3Arrow.alphaPath))
    have hg := @q1Hom_app K _
      (q1Rep (cokernel (Y.map Q3Arrow.alphaPath)))
      (q1Rep (cokernel (Z.map Q3Arrow.alphaPath)))
      (cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
        (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
        (g.naturality Q3Arrow.alphaPath))
    refine hl.trans (Eq.trans ?_ ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·) hf hg)).symm)
    apply Cofork.IsColimit.hom_ext (cokernelIsCokernel (X.map Q3Arrow.alphaPath))
    have hL : cokernel.π (X.map Q3Arrow.alphaPath) ≫
        cokernel.map (X.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
          ((f ≫ g).app (Q3Vertex.v2 : Paths Q3Vertex))
          ((f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex))
          ((f ≫ g).naturality Q3Arrow.alphaPath) =
        (f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Z.map Q3Arrow.alphaPath) :=
      cokernel.π_desc _ _ _
    have hF : cokernel.π (X.map Q3Arrow.alphaPath) ≫
        cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
          (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
          (f.naturality Q3Arrow.alphaPath) =
        f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Y.map Q3Arrow.alphaPath) :=
      cokernel.π_desc _ _ _
    have hG : cokernel.π (Y.map Q3Arrow.alphaPath) ≫
        cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
          (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
          (g.naturality Q3Arrow.alphaPath) =
        g.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Z.map Q3Arrow.alphaPath) :=
      cokernel.π_desc _ _ _
    have h1 : (f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Z.map Q3Arrow.alphaPath) =
        f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ g.app (Q3Vertex.v1 : Paths Q3Vertex) ≫
          cokernel.π (Z.map Q3Arrow.alphaPath) :=
      (congrArg (· ≫ cokernel.π (Z.map Q3Arrow.alphaPath)) (NatTrans.comp_app f g _)).trans
        (assoc _ _ _)
    have h2 : f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ g.app (Q3Vertex.v1 : Paths Q3Vertex) ≫
          cokernel.π (Z.map Q3Arrow.alphaPath) =
        f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Y.map Q3Arrow.alphaPath) ≫
          cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
            (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
            (g.naturality Q3Arrow.alphaPath) :=
      congrArg (f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ ·) hG.symm
    have h3 : f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Y.map Q3Arrow.alphaPath) ≫
          cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
            (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
            (g.naturality Q3Arrow.alphaPath) =
        (f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (Y.map Q3Arrow.alphaPath)) ≫
          cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
            (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
            (g.naturality Q3Arrow.alphaPath) :=
      (assoc _ _ _).symm
    have h4 := congrArg (· ≫ cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
      (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
      (g.naturality Q3Arrow.alphaPath)) hF.symm
    have h5 : (cokernel.π (X.map Q3Arrow.alphaPath) ≫
          cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
            (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
            (f.naturality Q3Arrow.alphaPath)) ≫
          cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
            (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
            (g.naturality Q3Arrow.alphaPath) =
        cokernel.π (X.map Q3Arrow.alphaPath) ≫
          cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
            (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
            (f.naturality Q3Arrow.alphaPath) ≫
          cokernel.map (Y.map Q3Arrow.alphaPath) (Z.map Q3Arrow.alphaPath)
            (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
            (g.naturality Q3Arrow.alphaPath) :=
      assoc _ _ _
    exact hL.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))

@[simp]
theorem q3IStar_obj_v1 (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) :
    ((q3IStar K).obj X).obj (Q1Vertex.v1 : Paths Q1Vertex) =
      cokernel (X.map Q3Arrow.alphaPath) := rfl

@[simp]
theorem q3IStar_map_v1 {X Y : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : X ⟶ Y) :
    ((q3IStar K).map f).app (Q1Vertex.v1 : Paths Q1Vertex) =
      cokernel.map (X.map Q3Arrow.alphaPath) (Y.map Q3Arrow.alphaPath)
        (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
        (f.naturality Q3Arrow.alphaPath) := q1Hom_app _

/-- Morphism action of `i_* : Rep(Q₁) ⥤ Rep(Q₃)` on `f : V ⟶ V'`. -/
@[expose]
noncomputable def q3ILowerStarMap {V V' : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (f : V ⟶ V') :
    q3Rep (V.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0 ⟶
      q3Rep (V'.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0 :=
  q3Hom (f.app (Q1Vertex.v1 : Paths Q1Vertex)) 0 0
    (by
      have hL := q3Rep_map_alpha (V.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0
      have hR := q3Rep_map_alpha (V'.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0
      exact (congrArg (· ≫ _) hL).trans (zero_comp.trans
        (comp_zero.symm.trans (congrArg (_ ≫ ·) hR.symm))))
    (by
      have hL := q3Rep_map_beta (V.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0
      have hR := q3Rep_map_beta (V'.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0
      exact (congrArg (· ≫ _) hL).trans (zero_comp.trans
        (comp_zero.symm.trans (congrArg (_ ≫ ·) hR.symm))))

@[simp]
theorem q3ILowerStarMap_app_v1 {V V' : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (f : V ⟶ V') :
    (q3ILowerStarMap K f).app (Q3Vertex.v1 : Paths Q3Vertex) =
      f.app (Q1Vertex.v1 : Paths Q1Vertex) := q3Hom_app_v1 _ _ _ _ _

/-- Pushforward `i_* : Rep(Q₁) ⥤ Rep(Q₃)` sending `V₁` to `(V₁ ←0 0 →0 0)`. -/
@[expose]
noncomputable def q3ILowerStar :
    QuiverRep.{u, 0, 0, t} K Q1Vertex ⥤ QuiverRep.{u, 0, 0, t} K Q3Vertex where
  obj V := q3Rep (V.obj (Q1Vertex.v1 : Paths Q1Vertex)) 0 0 0 0
  map f := q3ILowerStarMap K f
  map_id V := by
    apply q3Rep_hom_ext
    · exact (q3ILowerStarMap_app_v1 K _).trans (NatTrans.id_app _ _).symm
    · exact (isZero_zero _).eq_of_src _ _
    · exact (isZero_zero _).eq_of_src _ _
  map_comp f g := by
    apply q3Rep_hom_ext
    · refine (q3ILowerStarMap_app_v1 K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3ILowerStarMap_app_v1 K f) (q3ILowerStarMap_app_v1 K g))).symm
    · exact (isZero_zero _).eq_of_src _ _
    · exact (isZero_zero _).eq_of_src _ _

/-- Right pullback `i^! : Rep(Q₃) ⥤ Rep(Q₁)` sending `X` to `X₁`. -/
@[expose]
noncomputable def q3IShriek :
    QuiverRep.{u, 0, 0, t} K Q3Vertex ⥤ QuiverRep.{u, 0, 0, t} K Q1Vertex where
  obj X := q1Rep (X.obj (Q3Vertex.v1 : Paths Q3Vertex))
  map f := q1Hom (f.app (Q3Vertex.v1 : Paths Q3Vertex))
  map_id X := by
    apply q1Rep_hom_ext
    exact (q1Hom_app _).trans (NatTrans.id_app _ _).symm
  map_comp {X Y Z} f g := by
    apply q1Rep_hom_ext
    have hl := (@q1Hom_app K _ (q1Rep (X.obj (Q3Vertex.v1 : Paths Q3Vertex)))
      (q1Rep (Z.obj (Q3Vertex.v1 : Paths Q3Vertex)))
      ((f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex))).trans (NatTrans.comp_app f g _)
    have hf := @q1Hom_app K _ (q1Rep (X.obj (Q3Vertex.v1 : Paths Q3Vertex)))
      (q1Rep (Y.obj (Q3Vertex.v1 : Paths Q3Vertex))) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
    have hg := @q1Hom_app K _ (q1Rep (Y.obj (Q3Vertex.v1 : Paths Q3Vertex)))
      (q1Rep (Z.obj (Q3Vertex.v1 : Paths Q3Vertex))) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
    exact hl.trans ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·) hf hg)).symm

@[simp]
theorem q3IShriek_obj_v1 (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) :
    ((q3IShriek K).obj X).obj (Q1Vertex.v1 : Paths Q1Vertex) =
      X.obj (Q3Vertex.v1 : Paths Q3Vertex) := rfl

@[simp]
theorem q3IShriek_map_v1 {X Y : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : X ⟶ Y) :
    ((q3IShriek K).map f).app (Q1Vertex.v1 : Paths Q1Vertex) =
      f.app (Q3Vertex.v1 : Paths Q3Vertex) := q1Hom_app _

/-- Morphism action of `j_! : Rep(Q₂) ⥤ Rep(Q₃)` on `f : W ⟶ W'`. -/
@[expose]
noncomputable def q3JShriekMap {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    q3Rep (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
      (𝟙 _) (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) ⟶
    q3Rep (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
      (𝟙 _) (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) :=
  q3Hom (f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    (by
      have hL := q3Rep_map_alpha (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        (𝟙 _) (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      have hR := q3Rep_map_alpha (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        (𝟙 _) (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      exact (congrArg (· ≫ _) hL).trans ((id_comp _).trans
        ((comp_id _).symm.trans (congrArg (_ ≫ ·) hR.symm))))
    (by
      have hL := q3Rep_map_beta (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        (𝟙 _) (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      have hR := q3Rep_map_beta (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        (𝟙 _) (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      exact (congrArg (· ≫ _) hL).trans
        ((f.naturality (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).trans
          (congrArg (_ ≫ ·) hR.symm)))

@[simp]
theorem q3JShriekMap_app_v1 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    (q3JShriekMap K f).app (Q3Vertex.v1 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3Hom_app_v1 _ _ _ _ _

@[simp]
theorem q3JShriekMap_app_v2 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    (q3JShriekMap K f).app (Q3Vertex.v2 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3Hom_app_v2 _ _ _ _ _

@[simp]
theorem q3JShriekMap_app_v3 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    (q3JShriekMap K f).app (Q3Vertex.v3 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3Hom_app_v3 _ _ _ _ _

/-- Extension-by-zero `j_! : Rep(Q₂) ⥤ Rep(Q₃)` sending `W` to `(W₂ ←id W₂ →β W₃)`. -/
@[expose]
noncomputable def q3JShriek : QuiverRep.{u, 0, 0, t} K Q2 ⥤ QuiverRep.{u, 0, 0, t} K Q3Vertex where
  obj W := q3Rep (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    (𝟙 _) (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
  map f := q3JShriekMap K f
  map_id _ := by
    apply q3Rep_hom_ext
    · exact (q3JShriekMap_app_v1 K _).trans (NatTrans.id_app _ _).symm
    · exact (q3JShriekMap_app_v2 K _).trans (NatTrans.id_app _ _).symm
    · exact (q3JShriekMap_app_v3 K _).trans (NatTrans.id_app _ _).symm
  map_comp f g := by
    apply q3Rep_hom_ext
    · refine (q3JShriekMap_app_v1 K _).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3JShriekMap_app_v1 K f) (q3JShriekMap_app_v1 K g))).symm
    · refine (q3JShriekMap_app_v2 K _).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3JShriekMap_app_v2 K f) (q3JShriekMap_app_v2 K g))).symm
    · refine (q3JShriekMap_app_v3 K _).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3JShriekMap_app_v3 K f) (q3JShriekMap_app_v3 K g))).symm

/-- Restriction `j^* : Rep(Q₃) ⥤ Rep(Q₂)` sending `X` to `(X₂ →β X₃)`. -/
@[expose]
noncomputable def q3JStar : QuiverRep.{u, 0, 0, t} K Q3Vertex ⥤ QuiverRep.{u, 0, 0, t} K Q2 where
  obj X := kroneckerRep K (X.obj (Q3Vertex.v2 : Paths Q3Vertex))
    (X.obj (Q3Vertex.v3 : Paths Q3Vertex)) (fun _ ↦ X.map Q3Arrow.betaPath)
  map f := kroneckerRepHom (f.app (Q3Vertex.v2 : Paths Q3Vertex))
    (f.app (Q3Vertex.v3 : Paths Q3Vertex)) (fun _ ↦ f.naturality Q3Arrow.betaPath)
  map_id _ := by
    apply kroneckerRep_hom_ext
    · exact (kroneckerRepHom_app_src _ _ _).trans (NatTrans.id_app _ _).symm
    · exact (kroneckerRepHom_app_tgt _ _ _).trans (NatTrans.id_app _ _).symm
  map_comp {X Y Z} f g := by
    apply kroneckerRep_hom_ext
    · have hl := (@kroneckerRepHom_app_src K _ Unit
        (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Z.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Z.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ X.map Q3Arrow.betaPath) (fun _ ↦ Z.map Q3Arrow.betaPath)
        ((f ≫ g).app (Q3Vertex.v2 : Paths Q3Vertex))
        ((f ≫ g).app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ (f ≫ g).naturality Q3Arrow.betaPath)).trans (NatTrans.comp_app f g _)
      have hf := @kroneckerRepHom_app_src K _ Unit
        (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Y.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Y.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ X.map Q3Arrow.betaPath) (fun _ ↦ Y.map Q3Arrow.betaPath)
        (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ f.naturality Q3Arrow.betaPath)
      have hg := @kroneckerRepHom_app_src K _ Unit
        (Y.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Y.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Z.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Z.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ Y.map Q3Arrow.betaPath) (fun _ ↦ Z.map Q3Arrow.betaPath)
        (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ g.naturality Q3Arrow.betaPath)
      exact hl.trans ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·) hf hg)).symm
    · have hl := (@kroneckerRepHom_app_tgt K _ Unit
        (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Z.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Z.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ X.map Q3Arrow.betaPath) (fun _ ↦ Z.map Q3Arrow.betaPath)
        ((f ≫ g).app (Q3Vertex.v2 : Paths Q3Vertex))
        ((f ≫ g).app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ (f ≫ g).naturality Q3Arrow.betaPath)).trans (NatTrans.comp_app f g _)
      have hf := @kroneckerRepHom_app_tgt K _ Unit
        (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Y.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Y.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ X.map Q3Arrow.betaPath) (fun _ ↦ Y.map Q3Arrow.betaPath)
        (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ f.naturality Q3Arrow.betaPath)
      have hg := @kroneckerRepHom_app_tgt K _ Unit
        (Y.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Y.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (Z.obj (Q3Vertex.v2 : Paths Q3Vertex)) (Z.obj (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ Y.map Q3Arrow.betaPath) (fun _ ↦ Z.map Q3Arrow.betaPath)
        (g.app (Q3Vertex.v2 : Paths Q3Vertex)) (g.app (Q3Vertex.v3 : Paths Q3Vertex))
        (fun _ ↦ g.naturality Q3Arrow.betaPath)
      exact hl.trans ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·) hf hg)).symm

/-- Morphism action of `j_* : Rep(Q₂) ⥤ Rep(Q₃)` on `f : W ⟶ W'`. -/
@[expose]
noncomputable def q3JLowerStarMap {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    q3Rep 0 (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
      0 (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) ⟶
    q3Rep 0 (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
      (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
      0 (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) :=
  q3Hom 0 (f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    (by
      have hL := q3Rep_map_alpha (0 : ModuleCat.{t} K)
        (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        0 (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      have hR := q3Rep_map_alpha (0 : ModuleCat.{t} K)
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        0 (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      exact (congrArg (· ≫ _) hL).trans (zero_comp.trans
        (comp_zero.symm.trans (congrArg (_ ≫ ·) hR.symm))))
    (by
      have hL := q3Rep_map_beta (0 : ModuleCat.{t} K)
        (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        0 (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      have hR := q3Rep_map_beta (0 : ModuleCat.{t} K)
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
        (W'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
        0 (W'.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      exact (congrArg (· ≫ _) hL).trans
        ((f.naturality (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).trans
          (congrArg (_ ≫ ·) hR.symm)))

@[simp]
theorem q3JLowerStarMap_app_v2 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    (q3JLowerStarMap K f).app (Q3Vertex.v2 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3Hom_app_v2 _ _ _ _ _

@[simp]
theorem q3JLowerStarMap_app_v3 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    (q3JLowerStarMap K f).app (Q3Vertex.v3 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3Hom_app_v3 _ _ _ _ _

/-- Right pushforward `j_* : Rep(Q₂) ⥤ Rep(Q₃)` sending `W` to `(0 ←0 W₂ →β W₃)`. -/
@[expose]
noncomputable def q3JLowerStar :
    QuiverRep.{u, 0, 0, t} K Q2 ⥤ QuiverRep.{u, 0, 0, t} K Q3Vertex where
  obj W := q3Rep 0 (W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    0 (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
  map f := q3JLowerStarMap K f
  map_id _ := by
    apply q3Rep_hom_ext
    · exact (isZero_zero _).eq_of_src _ _
    · exact (q3JLowerStarMap_app_v2 K _).trans (NatTrans.id_app _ _).symm
    · exact (q3JLowerStarMap_app_v3 K _).trans (NatTrans.id_app _ _).symm
  map_comp f g := by
    apply q3Rep_hom_ext
    · exact (isZero_zero _).eq_of_src _ _
    · refine (q3JLowerStarMap_app_v2 K _).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3JLowerStarMap_app_v2 K f) (q3JLowerStarMap_app_v2 K g))).symm
    · refine (q3JLowerStarMap_app_v3 K _).trans ((NatTrans.comp_app f g _).trans ?_)
      exact ((NatTrans.comp_app _ _ _).trans
        (congrArg₂ (· ≫ ·) (q3JLowerStarMap_app_v3 K f) (q3JLowerStarMap_app_v3 K g))).symm

@[simp] theorem q3ILowerStar_obj_v1 (V : QuiverRep.{u, 0, 0, t} K Q1Vertex) :
    ((q3ILowerStar K).obj V).obj (Q3Vertex.v1 : Paths Q3Vertex) =
      V.obj (Q1Vertex.v1 : Paths Q1Vertex) := rfl
@[simp] theorem q3ILowerStar_obj_v2 (V : QuiverRep.{u, 0, 0, t} K Q1Vertex) :
    ((q3ILowerStar K).obj V).obj (Q3Vertex.v2 : Paths Q3Vertex) = 0 := rfl
@[simp] theorem q3ILowerStar_obj_v3 (V : QuiverRep.{u, 0, 0, t} K Q1Vertex) :
    ((q3ILowerStar K).obj V).obj (Q3Vertex.v3 : Paths Q3Vertex) = 0 := rfl
@[simp] theorem q3ILowerStar_map_alpha (V : QuiverRep.{u, 0, 0, t} K Q1Vertex) :
    ((q3ILowerStar K).obj V).map Q3Arrow.alphaPath = 0 := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3ILowerStar_map_beta (V : QuiverRep.{u, 0, 0, t} K Q1Vertex) :
    ((q3ILowerStar K).obj V).map Q3Arrow.betaPath = 0 := q3Rep_map_beta _ _ _ _ _
@[simp] theorem q3ILowerStar_map_v1 {V V' : QuiverRep.{u, 0, 0, t} K Q1Vertex} (f : V ⟶ V') :
    ((q3ILowerStar K).map f).app (Q3Vertex.v1 : Paths Q3Vertex) =
      f.app (Q1Vertex.v1 : Paths Q1Vertex) := q3ILowerStarMap_app_v1 K f

@[simp] theorem q3JStar_obj_src (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) :
    ((q3JStar K).obj X).obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) =
      X.obj (Q3Vertex.v2 : Paths Q3Vertex) := rfl
@[simp] theorem q3JStar_obj_tgt (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) :
    ((q3JStar K).obj X).obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) =
      X.obj (Q3Vertex.v3 : Paths Q3Vertex) := rfl
@[simp] theorem q3JStar_map_arrow (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) (a : Unit) :
    ((q3JStar K).obj X).map (_root_.TauCeti.Quiver.Kronecker.arrowPath a) =
      X.map Q3Arrow.betaPath := kroneckerRep_map_arrowPath _ _ _ a
@[simp] theorem q3JStar_map_src {X Y : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : X ⟶ Y) :
    ((q3JStar K).map f).app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) =
      f.app (Q3Vertex.v2 : Paths Q3Vertex) := kroneckerRepHom_app_src _ _ _
@[simp] theorem q3JStar_map_tgt {X Y : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : X ⟶ Y) :
    ((q3JStar K).map f).app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) =
      f.app (Q3Vertex.v3 : Paths Q3Vertex) := kroneckerRepHom_app_tgt _ _ _

@[simp] theorem q3JShriek_obj_v1 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JShriek K).obj W).obj (Q3Vertex.v1 : Paths Q3Vertex) =
      W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := rfl
@[simp] theorem q3JShriek_obj_v2 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JShriek K).obj W).obj (Q3Vertex.v2 : Paths Q3Vertex) =
      W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := rfl
@[simp] theorem q3JShriek_obj_v3 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JShriek K).obj W).obj (Q3Vertex.v3 : Paths Q3Vertex) =
      W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := rfl
@[simp] theorem q3JShriek_map_alpha (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JShriek K).obj W).map Q3Arrow.alphaPath = 𝟙 _ := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3JShriek_map_beta (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JShriek K).obj W).map Q3Arrow.betaPath =
      W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()) := q3Rep_map_beta _ _ _ _ _
@[simp] theorem q3JShriek_map_v1 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JShriek K).map f).app (Q3Vertex.v1 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3JShriekMap_app_v1 K f
@[simp] theorem q3JShriek_map_v2 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JShriek K).map f).app (Q3Vertex.v2 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3JShriekMap_app_v2 K f
@[simp] theorem q3JShriek_map_v3 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JShriek K).map f).app (Q3Vertex.v3 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3JShriekMap_app_v3 K f

@[simp] theorem q3JLowerStar_obj_v1 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JLowerStar K).obj W).obj (Q3Vertex.v1 : Paths Q3Vertex) = 0 := rfl
@[simp] theorem q3JLowerStar_obj_v2 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JLowerStar K).obj W).obj (Q3Vertex.v2 : Paths Q3Vertex) =
      W.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := rfl
@[simp] theorem q3JLowerStar_obj_v3 (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JLowerStar K).obj W).obj (Q3Vertex.v3 : Paths Q3Vertex) =
      W.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := rfl
@[simp] theorem q3JLowerStar_map_alpha (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JLowerStar K).obj W).map Q3Arrow.alphaPath = 0 := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3JLowerStar_map_beta (W : QuiverRep.{u, 0, 0, t} K Q2) :
    ((q3JLowerStar K).obj W).map Q3Arrow.betaPath =
      W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()) := q3Rep_map_beta _ _ _ _ _
@[simp] theorem q3JLowerStar_map_v1 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JLowerStar K).map f).app (Q3Vertex.v1 : Paths Q3Vertex) = 0 :=
  (isZero_zero _).eq_of_src _ _
@[simp] theorem q3JLowerStar_map_v2 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JLowerStar K).map f).app (Q3Vertex.v2 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3JLowerStarMap_app_v2 K f
@[simp] theorem q3JLowerStar_map_v3 {W W' : QuiverRep.{u, 0, 0, t} K Q2} (f : W ⟶ W') :
    ((q3JLowerStar K).map f).app (Q3Vertex.v3 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3JLowerStarMap_app_v3 K f

private noncomputable def q3HomEquivTo {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {V : QuiverRep.{u, 0, 0, t} K Q1Vertex} (f : (q3IStar K).obj X ⟶ V) :
    X ⟶ (q3ILowerStar K).obj V :=
  q3Hom (cokernel.π (X.map Q3Arrow.alphaPath) ≫
      (f.app (Q1Vertex.v1 : Paths Q1Vertex) :
        cokernel (X.map Q3Arrow.alphaPath) ⟶
          ((q3ILowerStar K).obj V).obj (Q3Vertex.v1 : Paths Q3Vertex)))
    0 0
    (by
      have hR := q3ILowerStar_map_alpha K V
      have hc : X.map Q3Arrow.alphaPath ≫ cokernel.π (X.map Q3Arrow.alphaPath) = 0 :=
        cokernel.condition (X.map Q3Arrow.alphaPath)
      have hL : X.map Q3Arrow.alphaPath ≫
          (cokernel.π (X.map Q3Arrow.alphaPath) ≫
            (f.app (Q1Vertex.v1 : Paths Q1Vertex) :
              cokernel (X.map Q3Arrow.alphaPath) ⟶
                ((q3ILowerStar K).obj V).obj (Q3Vertex.v1 : Paths Q3Vertex))) = 0 :=
        (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans zero_comp)
      exact hL.trans (comp_zero.symm.trans (congrArg (_ ≫ ·) hR.symm)))
    (by
      have hR := q3ILowerStar_map_beta K V
      exact comp_zero.trans (zero_comp.symm.trans (congrArg (_ ≫ ·) hR.symm)))

@[simp]
private theorem q3HomEquivTo_app_v1 {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {V : QuiverRep.{u, 0, 0, t} K Q1Vertex} (f : (q3IStar K).obj X ⟶ V) :
    (q3HomEquivTo K f).app (Q3Vertex.v1 : Paths Q3Vertex) =
      cokernel.π (X.map Q3Arrow.alphaPath) ≫
        (f.app (Q1Vertex.v1 : Paths Q1Vertex) :
          cokernel (X.map Q3Arrow.alphaPath) ⟶
            ((q3ILowerStar K).obj V).obj (Q3Vertex.v1 : Paths Q3Vertex)) :=
  q3Hom_app_v1 _ _ _ _ _

private theorem q3HomEquivInv_zero_cond {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {V : QuiverRep.{u, 0, 0, t} K Q1Vertex} (g : X ⟶ (q3ILowerStar K).obj V) :
    X.map Q3Arrow.alphaPath ≫ g.app (Q3Vertex.v1 : Paths Q3Vertex) = 0 :=
  (g.naturality Q3Arrow.alphaPath).trans
    ((congrArg (_ ≫ ·) (q3ILowerStar_map_alpha K V)).trans comp_zero)

private noncomputable def q3HomEquivInv {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {V : QuiverRep.{u, 0, 0, t} K Q1Vertex} (g : X ⟶ (q3ILowerStar K).obj V) :
    (q3IStar K).obj X ⟶ V :=
  q1Hom (cokernel.desc (X.map Q3Arrow.alphaPath) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
    (q3HomEquivInv_zero_cond K g))

@[simp]
private theorem q3HomEquivInv_app_v1 {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {V : QuiverRep.{u, 0, 0, t} K Q1Vertex} (g : X ⟶ (q3ILowerStar K).obj V) :
    ((q3HomEquivInv K g).app (Q1Vertex.v1 : Paths Q1Vertex) :
        cokernel (X.map Q3Arrow.alphaPath) ⟶ V.obj (Q1Vertex.v1 : Paths Q1Vertex)) =
      cokernel.desc (X.map Q3Arrow.alphaPath) (g.app (Q3Vertex.v1 : Paths Q3Vertex))
        (q3HomEquivInv_zero_cond K g) :=
  q1Hom_app _

/-- Adjunction `q3IStar ⊣ q3ILowerStar`. -/
noncomputable def q3AdjIStarILowerStar : q3IStar.{u, t} K ⊣ q3ILowerStar.{u, t} K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X V ↦
        { toFun := q3HomEquivTo K
          invFun := q3HomEquivInv K
          left_inv := fun f ↦ q1Rep_hom_ext (by
            refine (q3HomEquivInv_app_v1 K (q3HomEquivTo K f)).trans ?_
            apply Cofork.IsColimit.hom_ext (cokernelIsCokernel _)
            exact (cokernel.π_desc _ _ _).trans (q3HomEquivTo_app_v1 K f))
          right_inv := fun g ↦ q3Rep_hom_ext
            ((q3HomEquivTo_app_v1 K (q3HomEquivInv K g)).trans
              ((congrArg (cokernel.π (X.map Q3Arrow.alphaPath) ≫ ·)
                (q3HomEquivInv_app_v1 K g)).trans (cokernel.π_desc _ _ _)))
            ((isZero_zero _).eq_of_tgt _ _) ((isZero_zero _).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun {X' X V} f g ↦ q1Rep_hom_ext (by
        refine (q3HomEquivInv_app_v1 K (f ≫ g)).trans (Eq.trans ?_
          ((NatTrans.comp_app _ _ _).trans
            (congrArg₂ (· ≫ ·) (q3IStar_map_v1 K f) (q3HomEquivInv_app_v1 K g))).symm)
        apply Cofork.IsColimit.hom_ext (cokernelIsCokernel _)
        have hd1 := cokernel.π_desc (X'.map Q3Arrow.alphaPath)
          ((f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex)) (q3HomEquivInv_zero_cond K (f ≫ g))
        have hd2 := cokernel.π_desc (X'.map Q3Arrow.alphaPath)
          (f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (X.map Q3Arrow.alphaPath))
          (by rw [← Category.assoc, f.naturality Q3Arrow.alphaPath, Category.assoc,
            cokernel.condition, comp_zero])
        have hd3 := cokernel.π_desc (X.map Q3Arrow.alphaPath)
          (g.app (Q3Vertex.v1 : Paths Q3Vertex)) (q3HomEquivInv_zero_cond K g)
        calc cokernel.π (X'.map Q3Arrow.alphaPath) ≫
              cokernel.desc (X'.map Q3Arrow.alphaPath)
                ((f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex)) _
            = (f ≫ g).app (Q3Vertex.v1 : Paths Q3Vertex) := hd1
          _ = f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ g.app (Q3Vertex.v1 : Paths Q3Vertex) :=
              NatTrans.comp_app f g _
          _ = f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫
                (cokernel.π (X.map Q3Arrow.alphaPath) ≫
                  cokernel.desc (X.map Q3Arrow.alphaPath)
                    (g.app (Q3Vertex.v1 : Paths Q3Vertex)) _) :=
              congrArg (f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ ·) hd3.symm
          _ = (f.app (Q3Vertex.v1 : Paths Q3Vertex) ≫ cokernel.π (X.map Q3Arrow.alphaPath)) ≫
                cokernel.desc (X.map Q3Arrow.alphaPath)
                  (g.app (Q3Vertex.v1 : Paths Q3Vertex)) _ := (assoc _ _ _).symm
          _ = (cokernel.π (X'.map Q3Arrow.alphaPath) ≫
                cokernel.map (X'.map Q3Arrow.alphaPath) (X.map Q3Arrow.alphaPath)
                  (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
                  (f.naturality Q3Arrow.alphaPath)) ≫
                cokernel.desc (X.map Q3Arrow.alphaPath)
                  (g.app (Q3Vertex.v1 : Paths Q3Vertex)) _ := congrArg (· ≫ _) hd2.symm
          _ = cokernel.π (X'.map Q3Arrow.alphaPath) ≫
                cokernel.map (X'.map Q3Arrow.alphaPath) (X.map Q3Arrow.alphaPath)
                  (f.app (Q3Vertex.v2 : Paths Q3Vertex)) (f.app (Q3Vertex.v1 : Paths Q3Vertex))
                  (f.naturality Q3Arrow.alphaPath) ≫
                cokernel.desc (X.map Q3Arrow.alphaPath)
                  (g.app (Q3Vertex.v1 : Paths Q3Vertex)) _ := assoc _ _ _)
      homEquiv_naturality_right := fun {X V V'} f g ↦ q3Rep_hom_ext
        (by
          refine (q3HomEquivTo_app_v1 K (f ≫ g)).trans (Eq.trans ?_
            ((NatTrans.comp_app _ _ _).trans
              (congrArg₂ (· ≫ ·) (q3HomEquivTo_app_v1 K f) (q3ILowerStar_map_v1 K g))).symm)
          have hfg : ((f ≫ g).app (Q1Vertex.v1 : Paths Q1Vertex) :
                cokernel (X.map Q3Arrow.alphaPath) ⟶
                  ((q3ILowerStar K).obj V').obj (Q3Vertex.v1 : Paths Q3Vertex)) =
              (f.app (Q1Vertex.v1 : Paths Q1Vertex) :
                cokernel (X.map Q3Arrow.alphaPath) ⟶
                  ((q3ILowerStar K).obj V).obj (Q3Vertex.v1 : Paths Q3Vertex)) ≫
                g.app (Q1Vertex.v1 : Paths Q1Vertex) := NatTrans.comp_app f g _
          exact (congrArg (cokernel.π (X.map Q3Arrow.alphaPath) ≫ ·) hfg).trans (assoc _ _ _).symm)
        ((isZero_zero _).eq_of_tgt _ _) ((isZero_zero _).eq_of_tgt _ _) }

private noncomputable def q3AdjIShriekTo {V : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : (q3ILowerStar K).obj V ⟶ X) :
    V ⟶ (q3IShriek K).obj X :=
  q1Hom (f.app (Q3Vertex.v1 : Paths Q3Vertex))

@[simp]
private theorem q3AdjIShriekTo_app_v1 {V : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : (q3ILowerStar K).obj V ⟶ X) :
    (q3AdjIShriekTo K f).app (Q1Vertex.v1 : Paths Q1Vertex) =
      f.app (Q3Vertex.v1 : Paths Q3Vertex) := q1Hom_app _

private noncomputable def q3AdjIShriekInv {V : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : V ⟶ (q3IShriek K).obj X) :
    (q3ILowerStar K).obj V ⟶ X :=
  q3Hom (g.app (Q1Vertex.v1 : Paths Q1Vertex)) 0 0
    ((congrArg (· ≫ _) (q3ILowerStar_map_alpha K V)).trans
      (zero_comp.trans ((isZero_zero _).eq_of_src _ _)))
    ((congrArg (· ≫ _) (q3ILowerStar_map_beta K V)).trans
      (zero_comp.trans ((isZero_zero _).eq_of_src _ _)))

@[simp]
private theorem q3AdjIShriekInv_app_v1 {V : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : V ⟶ (q3IShriek K).obj X) :
    (q3AdjIShriekInv K g).app (Q3Vertex.v1 : Paths Q3Vertex) =
      g.app (Q1Vertex.v1 : Paths Q1Vertex) := q3Hom_app_v1 _ _ _ _ _

/-- Adjunction `q3ILowerStar ⊣ q3IShriek`. -/
noncomputable def q3AdjILowerStarIShriek : q3ILowerStar.{u, t} K ⊣ q3IShriek.{u, t} K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := q3AdjIShriekTo K
          invFun := q3AdjIShriekInv K
          left_inv := fun f ↦ q3Rep_hom_ext
            ((q3AdjIShriekInv_app_v1 K _).trans (q3AdjIShriekTo_app_v1 K f))
            ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_src _ _)
          right_inv := fun g ↦ q1Rep_hom_ext
            ((q3AdjIShriekTo_app_v1 K _).trans (q3AdjIShriekInv_app_v1 K g)) }
      homEquiv_naturality_left_symm := fun f g ↦ q3Rep_hom_ext
        ((q3AdjIShriekInv_app_v1 K (f ≫ g)).trans
          ((NatTrans.comp_app f g _).trans
            ((NatTrans.comp_app ((q3ILowerStar K).map f) _ _).trans
              (congrArg₂ (· ≫ ·) (q3ILowerStar_map_v1 K f)
                (q3AdjIShriekInv_app_v1 K g))).symm))
        ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_src _ _)
      homEquiv_naturality_right := fun f g ↦ q1Rep_hom_ext
        ((q3AdjIShriekTo_app_v1 K (f ≫ g)).trans
          ((NatTrans.comp_app f g _).trans
            ((NatTrans.comp_app _ ((q3IShriek K).map g) _).trans
              (congrArg₂ (· ≫ ·) (q3AdjIShriekTo_app_v1 K f)
                (q3IShriek_map_v1 K g))).symm)) }

private noncomputable def q3AdjJShriekTo {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : (q3JShriek K).obj W ⟶ X) :
    W ⟶ (q3JStar K).obj X :=
  kroneckerHom (f.app (Q3Vertex.v2 : Paths Q3Vertex))
    (f.app (Q3Vertex.v3 : Paths Q3Vertex)) fun _ ↦
      (congrArg (· ≫ _) (q3JShriek_map_beta K W).symm).trans
        ((f.naturality Q3Arrow.betaPath).trans (congrArg (_ ≫ ·) (q3JStar_map_arrow K X ()).symm))

@[simp]
private theorem q3AdjJShriekTo_app_src {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : (q3JShriek K).obj W ⟶ X) :
    (q3AdjJShriekTo K f).app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) =
      f.app (Q3Vertex.v2 : Paths Q3Vertex) := kroneckerHom_app_src _ _ _

@[simp]
private theorem q3AdjJShriekTo_app_tgt {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (f : (q3JShriek K).obj W ⟶ X) :
    (q3AdjJShriekTo K f).app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) =
      f.app (Q3Vertex.v3 : Paths Q3Vertex) := kroneckerHom_app_tgt _ _ _

private noncomputable def q3AdjJShriekInv {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : W ⟶ (q3JStar K).obj X) :
    (q3JShriek K).obj W ⟶ X :=
  q3Hom (g.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) ≫ X.map Q3Arrow.alphaPath)
    (g.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (g.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    ((congrArg (· ≫ _) (q3JShriek_map_alpha K W)).trans (id_comp _))
    ((congrArg (· ≫ _) (q3JShriek_map_beta K W)).trans
      ((g.naturality (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).trans
        (congrArg (_ ≫ ·) (q3JStar_map_arrow K X ()))))

@[simp]
private theorem q3AdjJShriekInv_app_v1 {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : W ⟶ (q3JStar K).obj X) :
    (q3AdjJShriekInv K g).app (Q3Vertex.v1 : Paths Q3Vertex) =
      g.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) ≫ X.map Q3Arrow.alphaPath :=
  q3Hom_app_v1 _ _ _ _ _

@[simp]
private theorem q3AdjJShriekInv_app_v2 {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : W ⟶ (q3JStar K).obj X) :
    (q3AdjJShriekInv K g).app (Q3Vertex.v2 : Paths Q3Vertex) =
      g.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3Hom_app_v2 _ _ _ _ _

@[simp]
private theorem q3AdjJShriekInv_app_v3 {W : QuiverRep.{u, 0, 0, t} K Q2}
    {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (g : W ⟶ (q3JStar K).obj X) :
    (q3AdjJShriekInv K g).app (Q3Vertex.v3 : Paths Q3Vertex) =
      g.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3Hom_app_v3 _ _ _ _ _

/-- Adjunction `q3JShriek ⊣ q3JStar`. -/
noncomputable def q3AdjJShriekJStar : q3JShriek.{u, t} K ⊣ q3JStar.{u, t} K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W X ↦
        { toFun := q3AdjJShriekTo K
          invFun := q3AdjJShriekInv K
          left_inv := fun f ↦ q3Rep_hom_ext
            (by
              refine (q3AdjJShriekInv_app_v1 K _).trans ?_
              refine (congrArg (· ≫ X.map Q3Arrow.alphaPath)
                (q3AdjJShriekTo_app_src K f)).trans ?_
              exact ((id_comp _).symm.trans
                ((congrArg (· ≫ _) (q3JShriek_map_alpha K W).symm).trans
                  (f.naturality Q3Arrow.alphaPath))).symm)
            ((q3AdjJShriekInv_app_v2 K _).trans (q3AdjJShriekTo_app_src K f))
            ((q3AdjJShriekInv_app_v3 K _).trans (q3AdjJShriekTo_app_tgt K f))
          right_inv := fun g ↦ kroneckerRep_hom_ext
            ((q3AdjJShriekTo_app_src K _).trans (q3AdjJShriekInv_app_v2 K g))
            ((q3AdjJShriekTo_app_tgt K _).trans (q3AdjJShriekInv_app_v3 K g)) }
      homEquiv_naturality_left_symm := fun {W' W X} f g ↦ q3Rep_hom_ext
        (by
          refine (q3AdjJShriekInv_app_v1 K (f ≫ g)).trans (Eq.trans ?_
            ((NatTrans.comp_app ((q3JShriek K).map f) _ _).trans
              (congrArg₂ (· ≫ ·) (q3JShriek_map_v1 K f)
                (q3AdjJShriekInv_app_v1 K g))).symm)
          exact (congrArg (· ≫ X.map Q3Arrow.alphaPath) (NatTrans.comp_app f g _)).trans
            (assoc _ _ _))
        ((q3AdjJShriekInv_app_v2 K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app ((q3JShriek K).map f) _ _).trans
            (congrArg₂ (· ≫ ·) (q3JShriek_map_v2 K f) (q3AdjJShriekInv_app_v2 K g))).symm))
        ((q3AdjJShriekInv_app_v3 K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app ((q3JShriek K).map f) _ _).trans
            (congrArg₂ (· ≫ ·) (q3JShriek_map_v3 K f) (q3AdjJShriekInv_app_v3 K g))).symm))
      homEquiv_naturality_right := fun f g ↦ kroneckerRep_hom_ext
        ((q3AdjJShriekTo_app_src K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app _ ((q3JStar K).map g) _).trans
            (congrArg₂ (· ≫ ·) (q3AdjJShriekTo_app_src K f) (q3JStar_map_src K g))).symm))
        ((q3AdjJShriekTo_app_tgt K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app _ ((q3JStar K).map g) _).trans
            (congrArg₂ (· ≫ ·) (q3AdjJShriekTo_app_tgt K f) (q3JStar_map_tgt K g))).symm)) }

private noncomputable def q3AdjJLowerTo {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (f : (q3JStar K).obj X ⟶ W) :
    X ⟶ (q3JLowerStar K).obj W :=
  q3Hom 0 (f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))
    (f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))
    (comp_zero.trans (zero_comp.symm.trans (congrArg (_ ≫ ·) (q3JLowerStar_map_alpha K W).symm)))
    ((congrArg (· ≫ _) (q3JStar_map_arrow K X ()).symm).trans
      ((f.naturality (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).trans
        (congrArg (_ ≫ ·) (q3JLowerStar_map_beta K W).symm)))

@[simp]
private theorem q3AdjJLowerTo_app_v2 {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (f : (q3JStar K).obj X ⟶ W) :
    (q3AdjJLowerTo K f).app (Q3Vertex.v2 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) := q3Hom_app_v2 _ _ _ _ _

@[simp]
private theorem q3AdjJLowerTo_app_v3 {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (f : (q3JStar K).obj X ⟶ W) :
    (q3AdjJLowerTo K f).app (Q3Vertex.v3 : Paths Q3Vertex) =
      f.app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) := q3Hom_app_v3 _ _ _ _ _

private noncomputable def q3AdjJLowerInv {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (g : X ⟶ (q3JLowerStar K).obj W) :
    (q3JStar K).obj X ⟶ W :=
  kroneckerHom (g.app (Q3Vertex.v2 : Paths Q3Vertex))
    (g.app (Q3Vertex.v3 : Paths Q3Vertex)) fun _ ↦
      (congrArg (· ≫ _) (q3JStar_map_arrow K X ())).trans
        ((g.naturality Q3Arrow.betaPath).trans (congrArg (_ ≫ ·) (q3JLowerStar_map_beta K W)))

@[simp]
private theorem q3AdjJLowerInv_app_src {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (g : X ⟶ (q3JLowerStar K).obj W) :
    (q3AdjJLowerInv K g).app (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2) =
      g.app (Q3Vertex.v2 : Paths Q3Vertex) := kroneckerHom_app_src _ _ _

@[simp]
private theorem q3AdjJLowerInv_app_tgt {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    {W : QuiverRep.{u, 0, 0, t} K Q2} (g : X ⟶ (q3JLowerStar K).obj W) :
    (q3AdjJLowerInv K g).app (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2) =
      g.app (Q3Vertex.v3 : Paths Q3Vertex) := kroneckerHom_app_tgt _ _ _

/-- Adjunction `q3JStar ⊣ q3JLowerStar`. -/
noncomputable def q3AdjJStarJLowerStar : q3JStar.{u, t} K ⊣ q3JLowerStar.{u, t} K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := q3AdjJLowerTo K
          invFun := q3AdjJLowerInv K
          left_inv := fun f ↦ kroneckerRep_hom_ext
            ((q3AdjJLowerInv_app_src K _).trans (q3AdjJLowerTo_app_v2 K f))
            ((q3AdjJLowerInv_app_tgt K _).trans (q3AdjJLowerTo_app_v3 K f))
          right_inv := fun g ↦ q3Rep_hom_ext ((isZero_zero _).eq_of_tgt _ _)
            ((q3AdjJLowerTo_app_v2 K _).trans (q3AdjJLowerInv_app_src K g))
            ((q3AdjJLowerTo_app_v3 K _).trans (q3AdjJLowerInv_app_tgt K g)) }
      homEquiv_naturality_left_symm := fun f g ↦ kroneckerRep_hom_ext
        ((q3AdjJLowerInv_app_src K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app ((q3JStar K).map f) _ _).trans
            (congrArg₂ (· ≫ ·) (q3JStar_map_src K f) (q3AdjJLowerInv_app_src K g))).symm))
        ((q3AdjJLowerInv_app_tgt K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app ((q3JStar K).map f) _ _).trans
            (congrArg₂ (· ≫ ·) (q3JStar_map_tgt K f) (q3AdjJLowerInv_app_tgt K g))).symm))
      homEquiv_naturality_right := fun f g ↦ q3Rep_hom_ext
        ((isZero_zero _).eq_of_tgt _ _)
        ((q3AdjJLowerTo_app_v2 K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app _ ((q3JLowerStar K).map g) _).trans
            (congrArg₂ (· ≫ ·) (q3AdjJLowerTo_app_v2 K f) (q3JLowerStar_map_v2 K g))).symm))
        ((q3AdjJLowerTo_app_v3 K (f ≫ g)).trans ((NatTrans.comp_app f g _).trans
          ((NatTrans.comp_app _ ((q3JLowerStar K).map g) _).trans
            (congrArg₂ (· ≫ ·) (q3AdjJLowerTo_app_v3 K f) (q3JLowerStar_map_v3 K g))).symm)) }

instance instFullQ3ILowerStar : (q3ILowerStar.{u, t} K).Full where
  map_surjective f := ⟨q1Hom (f.app (Q3Vertex.v1 : Paths Q3Vertex)), q3Rep_hom_ext
    ((q3ILowerStar_map_v1 K _).trans (q1Hom_app _))
    ((isZero_zero _).eq_of_src _ _)
    ((isZero_zero _).eq_of_src _ _)⟩

instance instFaithfulQ3ILowerStar : (q3ILowerStar.{u, t} K).Faithful where
  map_injective {V V' f g} h := q1Rep_hom_ext
    ((q3ILowerStar_map_v1 K f).symm.trans
      ((congrArg (fun k : (q3ILowerStar K).obj V ⟶ (q3ILowerStar K).obj V' ↦
        k.app (Q3Vertex.v1 : Paths Q3Vertex)) h).trans (q3ILowerStar_map_v1 K g)))

instance instFullQ3JShriek : (q3JShriek.{u, t} K).Full where
  map_surjective {W W'} f :=
    ⟨kroneckerHom (f.app (Q3Vertex.v2 : Paths Q3Vertex))
      (f.app (Q3Vertex.v3 : Paths Q3Vertex)) fun _ ↦ by
        have hL := q3JShriek_map_beta K W
        have hn := f.naturality Q3Arrow.betaPath
        have hR := q3JShriek_map_beta K W'
        exact (congrArg (· ≫ _) hL.symm).trans (hn.trans (congrArg (_ ≫ ·) hR)),
      q3Rep_hom_ext
        (by
          have hn := f.naturality Q3Arrow.alphaPath
          have hL := q3JShriek_map_alpha K W
          have hR := q3JShriek_map_alpha K W'
          have h12 : f.app (Q3Vertex.v1 : Paths Q3Vertex) = f.app (Q3Vertex.v2 : Paths Q3Vertex) :=
            (id_comp _).symm.trans ((congrArg (· ≫ _) hL.symm).trans
              (hn.trans ((congrArg (_ ≫ ·) hR).trans (comp_id _))))
          exact (q3JShriek_map_v1 K _).trans ((kroneckerHom_app_src _ _ _).trans h12.symm))
        ((q3JShriek_map_v2 K _).trans (kroneckerHom_app_src _ _ _))
        ((q3JShriek_map_v3 K _).trans (kroneckerHom_app_tgt _ _ _))⟩

instance instFaithfulQ3JShriek : (q3JShriek.{u, t} K).Faithful where
  map_injective {W W' f g} h := kroneckerRep_hom_ext
    ((q3JShriek_map_v2 K f).symm.trans
      ((congrArg (fun k : (q3JShriek K).obj W ⟶ (q3JShriek K).obj W' ↦
        k.app (Q3Vertex.v2 : Paths Q3Vertex)) h).trans (q3JShriek_map_v2 K g)))
    ((q3JShriek_map_v3 K f).symm.trans
      ((congrArg (fun k : (q3JShriek K).obj W ⟶ (q3JShriek K).obj W' ↦
        k.app (Q3Vertex.v3 : Paths Q3Vertex)) h).trans (q3JShriek_map_v3 K g)))

instance instFullQ3JLowerStar : (q3JLowerStar.{u, t} K).Full where
  map_surjective {W W'} f :=
    ⟨kroneckerHom (f.app (Q3Vertex.v2 : Paths Q3Vertex))
      (f.app (Q3Vertex.v3 : Paths Q3Vertex)) fun _ ↦ by
        have hL := q3JLowerStar_map_beta K W
        have hn := f.naturality Q3Arrow.betaPath
        have hR := q3JLowerStar_map_beta K W'
        exact (congrArg (· ≫ _) hL.symm).trans (hn.trans (congrArg (_ ≫ ·) hR)),
      q3Rep_hom_ext
        ((isZero_zero _).eq_of_tgt _ _)
        ((q3JLowerStar_map_v2 K _).trans (kroneckerHom_app_src _ _ _))
        ((q3JLowerStar_map_v3 K _).trans (kroneckerHom_app_tgt _ _ _))⟩

instance instFaithfulQ3JLowerStar : (q3JLowerStar.{u, t} K).Faithful where
  map_injective {W W' f g} h := kroneckerRep_hom_ext
    ((q3JLowerStar_map_v2 K f).symm.trans
      ((congrArg (fun k : (q3JLowerStar K).obj W ⟶ (q3JLowerStar K).obj W' ↦
        k.app (Q3Vertex.v2 : Paths Q3Vertex)) h).trans (q3JLowerStar_map_v2 K g)))
    ((q3JLowerStar_map_v3 K f).symm.trans
      ((congrArg (fun k : (q3JLowerStar K).obj W ⟶ (q3JLowerStar K).obj W' ↦
        k.app (Q3Vertex.v3 : Paths Q3Vertex)) h).trans (q3JLowerStar_map_v3 K g)))

theorem essImage_q3ILowerStar_iff_isZero_q3JStar (X : QuiverRep.{u, 0, 0, t} K Q3Vertex) :
    (q3ILowerStar K).essImage X ↔ IsZero ((q3JStar K).obj X) := by
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    have hv2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) :=
      (isZero_zero _).of_iso (e.app (Q3Vertex.v2 : Paths Q3Vertex)).symm
    have hv3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex)) :=
      (isZero_zero _).of_iso (e.app (Q3Vertex.v3 : Paths Q3Vertex)).symm
    exact Functor.isZero _ fun v ↦ by cases v <;> [exact hv2; exact hv3]
  · intro hZ
    have hv2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) :=
      hZ.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)
    have hv3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex)) :=
      hZ.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)
    refine ⟨q1Rep (X.obj (Q3Vertex.v1 : Paths Q3Vertex)), ⟨q3Iso (Iso.refl _)
      ((isZero_zero _).iso hv2) ((isZero_zero _).iso hv3) ?_ ?_⟩⟩
    · exact (isZero_zero _).eq_of_src _ _
    · exact (isZero_zero _).eq_of_src _ _

/-- The abelian recollement `(Rep(Q₁), Rep(Q₃), Rep(Q₂))` (`main.tex:489-493`). -/
@[expose]
noncomputable def quiverA3Recollement :
    CategoryTheory.Abelian.Recollement
      (QuiverRep.{u, 0, 0, t} K Q1Vertex)
      (QuiverRep.{u, 0, 0, t} K Q3Vertex)
      (QuiverRep.{u, 0, 0, t} K Q2) where
  iStar := q3IStar K
  iLowerStar := q3ILowerStar K
  iShriek := q3IShriek K
  jShriek := q3JShriek K
  jStar := q3JStar K
  jLowerStar := q3JLowerStar K
  adjIStarILowerStar := q3AdjIStarILowerStar K
  adjILowerStarIShriek := q3AdjILowerStarIShriek K
  adjJShriekJStar := q3AdjJShriekJStar K
  adjJStarJLowerStar := q3AdjJStarJLowerStar K
  essImage_iLowerStar_iff_isZero_jStar := essImage_q3ILowerStar_iff_isZero_q3JStar K

@[simp] theorem quiverA3Recollement_iStar : (quiverA3Recollement.{u, t} K).iStar = q3IStar K := rfl
@[simp] theorem quiverA3Recollement_iLowerStar :
    (quiverA3Recollement.{u, t} K).iLowerStar = q3ILowerStar K := rfl
@[simp] theorem quiverA3Recollement_iShriek :
    (quiverA3Recollement.{u, t} K).iShriek = q3IShriek K := rfl
@[simp] theorem quiverA3Recollement_jShriek :
    (quiverA3Recollement.{u, t} K).jShriek = q3JShriek K := rfl
@[simp] theorem quiverA3Recollement_jStar : (quiverA3Recollement.{u, t} K).jStar = q3JStar K := rfl
@[simp] theorem quiverA3Recollement_jLowerStar :
    (quiverA3Recollement.{u, t} K).jLowerStar = q3JLowerStar K := rfl

end QuiverRecollement

/-! ### 2. Transported Module-Category Recollement `(Mod(Λ/ΛeΛ), Mod(Λ), Mod(eΛe))` -/

section ModuleAndFiniteDimensional

variable (K : Type u) [Field K]

/-- Transport any abelian recollement along equivalences on the three categories. -/
noncomputable def recollementCongrEquiv {A B C A' B' C' : Type*}
    [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* C] [Abelian C]
    [Category* A'] [Abelian A'] [Category* B'] [Abelian B'] [Category* C'] [Abelian C']
    (R : CategoryTheory.Abelian.Recollement A B C)
    (eA : A ≌ A') (eB : B ≌ B') (eC : C ≌ C') :
    CategoryTheory.Abelian.Recollement A' B' C' where
  iStar := eB.inverse ⋙ R.iStar ⋙ eA.functor
  iLowerStar := eA.inverse ⋙ R.iLowerStar ⋙ eB.functor
  iShriek := eB.inverse ⋙ R.iShriek ⋙ eA.functor
  jShriek := eC.inverse ⋙ R.jShriek ⋙ eB.functor
  jStar := eB.inverse ⋙ R.jStar ⋙ eC.functor
  jLowerStar := eC.inverse ⋙ R.jLowerStar ⋙ eB.functor
  adjIStarILowerStar :=
    ((eB.symm.toAdjunction.comp R.adjIStarILowerStar).comp eA.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _)
  adjILowerStarIShriek :=
    ((eA.symm.toAdjunction.comp R.adjILowerStarIShriek).comp eB.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _)
  adjJShriekJStar :=
    ((eC.symm.toAdjunction.comp R.adjJShriekJStar).comp eB.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _)
  adjJStarJLowerStar :=
    ((eB.symm.toAdjunction.comp R.adjJStarJLowerStar).comp eC.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _)
  essImage_iLowerStar_iff_isZero_jStar X := by
    constructor
    · rintro ⟨A₀', ⟨iso⟩⟩
      have hEss : R.iLowerStar.essImage (eB.inverse.obj X) :=
        ⟨eA.inverse.obj A₀', ⟨(Functor.leftUnitor _).symm.app _ ≪≫
          R.iLowerStar.mapIso (Iso.refl _) ≪≫
          (eB.unitIso.app (R.iLowerStar.obj (eA.inverse.obj A₀'))) ≪≫
          eB.inverse.mapIso iso⟩⟩
      have hZ : IsZero (R.jStar.obj (eB.inverse.obj X)) :=
        (R.essImage_iLowerStar_iff_isZero_jStar (eB.inverse.obj X)).mp hEss
      exact eC.functor.map_isZero hZ
    · intro hZ
      have hZ' : IsZero (R.jStar.obj (eB.inverse.obj X)) := by
        have hZe : IsZero (eC.inverse.obj (eC.functor.obj (R.jStar.obj (eB.inverse.obj X)))) :=
          eC.inverse.map_isZero hZ
        exact hZe.of_iso (eC.unitIso.app _)
      obtain ⟨A₀, ⟨iso⟩⟩ := (R.essImage_iLowerStar_iff_isZero_jStar (eB.inverse.obj X)).mpr hZ'
      refine ⟨eA.functor.obj A₀, ⟨?_⟩⟩
      exact eB.functor.mapIso (R.iLowerStar.mapIso (eA.unitIso.app A₀).symm ≪≫ iso) ≪≫
        eB.counitIso.app X

/-- The transported abelian recollement `(Mod(Λ/ΛeΛ), Mod(Λ), Mod(eΛe))` (`main.tex:489-493`). -/
noncomputable def moduleA3Recollement :
    CategoryTheory.Abelian.Recollement
      (ModuleCat.{u} (a3PathAlgebra K ⧸ a3QuotientIdeal K))
      (ModuleCat.{u} (a3PathAlgebra K))
      (ModuleCat.{u} (isIdempotentElem_idempE K).Corner) :=
  recollementCongrEquiv (quiverA3Recollement.{u, u} K)
    ((quiverRepEquivalence.{u, 0, 0, u} K Q1Vertex).trans
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        ((a3QuotientAlgEquiv K).trans (q1PathAlgebraAlgEquiv K).symm).toRingEquiv))
    (quiverRepEquivalence.{u, 0, 0, u} K Q3Vertex)
    ((quiverRepEquivalence.{u, 0, 0, u} K Q2).trans
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (cornerAlgEquivQ2 K).symm.toRingEquiv.symm))

/-! ### 3. Finite-Dimensional Restriction `(mod(Q₁), mod(Q₃), mod(Q₂))` -/

private theorem finiteDimensional_zero_moduleCat :
    FiniteDimensional K (0 : ModuleCat.{t} K) := by
  have : Subsingleton (0 : ModuleCat.{t} K) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  infer_instance

theorem fdRep_q3IStar {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (hX : IsFinDim K Q3Vertex X) :
    IsFinDim K Q1Vertex ((q3IStar K).obj X) := by
  rw [isFinDim_iff] at hX ⊢
  intro v; cases v
  have h1 : FiniteDimensional K (X.obj (Q3Vertex.v1 : Paths Q3Vertex)) :=
    hX (Q3Vertex.v1 : Paths Q3Vertex)
  have hepi : Epi (cokernel.π (X.map Q3Arrow.alphaPath)) := inferInstance
  exact Module.Finite.of_surjective (cokernel.π (X.map Q3Arrow.alphaPath)).hom
    ((ModuleCat.epi_iff_surjective _).mp hepi)

theorem fdRep_q3ILowerStar {V : QuiverRep.{u, 0, 0, t} K Q1Vertex}
    (hV : IsFinDim K Q1Vertex V) :
    IsFinDim K Q3Vertex ((q3ILowerStar K).obj V) := by
  rw [isFinDim_iff] at hV ⊢
  intro v
  cases v
  · exact hV (Q1Vertex.v1 : Paths Q1Vertex)
  · exact finiteDimensional_zero_moduleCat K
  · exact finiteDimensional_zero_moduleCat K

theorem fdRep_q3IShriek {X : QuiverRep.{u, 0, 0, t} K Q3Vertex}
    (hX : IsFinDim K Q3Vertex X) :
    IsFinDim K Q1Vertex ((q3IShriek K).obj X) := by
  rw [isFinDim_iff] at hX ⊢
  intro v; cases v
  change FiniteDimensional K (X.obj (Q3Vertex.v1 : Paths Q3Vertex))
  exact hX (Q3Vertex.v1 : Paths Q3Vertex)

theorem fdRep_q3JShriek {W : QuiverRep.{u, 0, 0, t} K Q2} (hW : IsFinDim K Q2 W) :
    IsFinDim K Q3Vertex ((q3JShriek K).obj W) := by
  rw [isFinDim_iff] at hW ⊢
  intro v
  cases v
  · exact hW (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)
  · exact hW (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)
  · exact hW (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)

theorem fdRep_q3JStar {X : QuiverRep.{u, 0, 0, t} K Q3Vertex} (hX : IsFinDim K Q3Vertex X) :
    IsFinDim K Q2 ((q3JStar K).obj X) := by
  rw [isFinDim_iff] at hX ⊢
  intro v
  cases v
  · exact hX (Q3Vertex.v2 : Paths Q3Vertex)
  · exact hX (Q3Vertex.v3 : Paths Q3Vertex)

theorem fdRep_q3JLowerStar {W : QuiverRep.{u, 0, 0, t} K Q2} (hW : IsFinDim K Q2 W) :
    IsFinDim K Q3Vertex ((q3JLowerStar K).obj W) := by
  rw [isFinDim_iff] at hW ⊢
  intro v
  cases v
  · exact finiteDimensional_zero_moduleCat K
  · exact hW (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)
  · exact hW (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)

local instance instIsWeakSerreClassIsFinDim {Q : Type} [_root_.Quiver.{0} Q] :
    CategoryTheory.ObjectProperty.IsWeakSerreClass (IsFinDim.{u, 0, 0, t} K Q) where
  toIsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  toContainsZero := inferInstance
  toIsClosedUnderKernels := inferInstance
  toIsClosedUnderCokernels := inferInstance
  toIsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (IsFinDim.isExtensionClosed K Q)

/-- Left pullback `i^* : mod(Q₃) ⥤ mod(Q₁)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3IStar :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q1Vertex) :=
  ObjectProperty.lift (IsFinDim K Q1Vertex)
    (ObjectProperty.ι (IsFinDim K Q3Vertex) ⋙ q3IStar K)
    fun X ↦ fdRep_q3IStar K X.property

/-- Pushforward `i_* : mod(Q₁) ⥤ mod(Q₃)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3ILowerStar :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q1Vertex) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) :=
  ObjectProperty.lift (IsFinDim K Q3Vertex)
    (ObjectProperty.ι (IsFinDim K Q1Vertex) ⋙ q3ILowerStar K)
    fun V ↦ fdRep_q3ILowerStar K V.property

/-- Right pullback `i^! : mod(Q₃) ⥤ mod(Q₁)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3IShriek :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q1Vertex) :=
  ObjectProperty.lift (IsFinDim K Q1Vertex)
    (ObjectProperty.ι (IsFinDim K Q3Vertex) ⋙ q3IShriek K)
    fun X ↦ fdRep_q3IShriek K X.property

/-- Extension-by-zero `j_! : mod(Q₂) ⥤ mod(Q₃)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3JShriek :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q2) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) :=
  ObjectProperty.lift (IsFinDim K Q3Vertex)
    (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JShriek K)
    fun W ↦ fdRep_q3JShriek K W.property

/-- Restriction `j^* : mod(Q₃) ⥤ mod(Q₂)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3JStar :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q2) :=
  ObjectProperty.lift (IsFinDim K Q2)
    (ObjectProperty.ι (IsFinDim K Q3Vertex) ⋙ q3JStar K)
    fun X ↦ fdRep_q3JStar K X.property

/-- Right pushforward `j_* : mod(Q₂) ⥤ mod(Q₃)` on finite-dimensional representations. -/
@[expose] noncomputable def fdQ3JLowerStar :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q2) ⥤
      ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex) :=
  ObjectProperty.lift (IsFinDim K Q3Vertex)
    (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JLowerStar K)
    fun W ↦ fdRep_q3JLowerStar K W.property

/-- The abelian recollement of finite-dimensional quiver representations
`(mod(Q₁), mod(Q₃), mod(Q₂))` (`main.tex:489-493`). -/
@[expose]
noncomputable def fdQuiverA3Recollement :
    CategoryTheory.Abelian.Recollement
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q1Vertex))
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q3Vertex))
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, t} K Q2)) where
  iStar := fdQ3IStar K
  iLowerStar := fdQ3ILowerStar K
  iShriek := fdQ3IShriek K
  jShriek := fdQ3JShriek K
  jStar := fdQ3JStar K
  jLowerStar := fdQ3JLowerStar K
  adjIStarILowerStar := (q3AdjIStarILowerStar K).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q3Vertex))
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q1Vertex))
    (Iso.refl _) (Iso.refl _)
  adjILowerStarIShriek := (q3AdjILowerStarIShriek K).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q1Vertex))
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q3Vertex))
    (Iso.refl _) (Iso.refl _)
  adjJShriekJStar := (q3AdjJShriekJStar K).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q2))
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q3Vertex))
    (Iso.refl _) (Iso.refl _)
  adjJStarJLowerStar := (q3AdjJStarJLowerStar K).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q3Vertex))
    (ObjectProperty.fullyFaithfulι (IsFinDim K Q2))
    (Iso.refl _) (Iso.refl _)
  fullILowerStar := Functor.Full.of_comp_faithful_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q1Vertex) ⋙ q3ILowerStar K) _)
  faithfulILowerStar := Functor.Faithful.of_comp_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q1Vertex) ⋙ q3ILowerStar K) _)
  fullJShriek := Functor.Full.of_comp_faithful_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JShriek K) _)
  faithfulJShriek := Functor.Faithful.of_comp_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JShriek K) _)
  fullJLowerStar := Functor.Full.of_comp_faithful_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JLowerStar K) _)
  faithfulJLowerStar := Functor.Faithful.of_comp_iso
    (ObjectProperty.liftCompιIso (IsFinDim K Q3Vertex)
      (ObjectProperty.ι (IsFinDim K Q2) ⋙ q3JLowerStar K) _)
  essImage_iLowerStar_iff_isZero_jStar X := by
    constructor
    · rintro ⟨V, ⟨e⟩⟩
      have hZ : IsZero ((q3JStar K).obj X.obj) :=
        (essImage_q3ILowerStar_iff_isZero_q3JStar K X.obj).mp
          ⟨V.obj, ⟨(ObjectProperty.ι (IsFinDim K Q3Vertex)).mapIso e⟩⟩
      rw [IsZero.iff_id_eq_zero] at hZ ⊢
      exact ObjectProperty.hom_ext (IsFinDim K Q2) hZ
    · intro hZ
      have hZ' : IsZero ((q3JStar K).obj X.obj) := by
        rw [IsZero.iff_id_eq_zero] at hZ ⊢
        exact (ObjectProperty.ι (IsFinDim K Q2)).congr_map hZ
      obtain ⟨V₀, ⟨e⟩⟩ := (essImage_q3ILowerStar_iff_isZero_q3JStar K X.obj).mpr hZ'
      have hV₀ : IsFinDim K Q1Vertex V₀ := by
        rw [isFinDim_iff]
        intro v; cases v
        have hX1 : FiniteDimensional K (X.obj.obj (Q3Vertex.v1 : Paths Q3Vertex)) :=
          (isFinDim_iff.mp X.property) (Q3Vertex.v1 : Paths Q3Vertex)
        exact Module.Finite.equiv ((e.app (Q3Vertex.v1 : Paths Q3Vertex)).toLinearEquiv.symm)
      exact ⟨⟨V₀, hV₀⟩, ⟨ObjectProperty.isoMk (IsFinDim K Q3Vertex) e⟩⟩

@[simp] theorem fdQuiverA3Recollement_iStar :
    (fdQuiverA3Recollement.{u, t} K).iStar = fdQ3IStar K := rfl
@[simp] theorem fdQuiverA3Recollement_iLowerStar :
    (fdQuiverA3Recollement.{u, t} K).iLowerStar = fdQ3ILowerStar K := rfl
@[simp] theorem fdQuiverA3Recollement_iShriek :
    (fdQuiverA3Recollement.{u, t} K).iShriek = fdQ3IShriek K := rfl
@[simp] theorem fdQuiverA3Recollement_jShriek :
    (fdQuiverA3Recollement.{u, t} K).jShriek = fdQ3JShriek K := rfl
@[simp] theorem fdQuiverA3Recollement_jStar :
    (fdQuiverA3Recollement.{u, t} K).jStar = fdQ3JStar K := rfl
@[simp] theorem fdQuiverA3Recollement_jLowerStar :
    (fdQuiverA3Recollement.{u, t} K).jLowerStar = fdQ3JLowerStar K := rfl

end ModuleAndFiniteDimensional

end Papers.arxiv_1801_04410
