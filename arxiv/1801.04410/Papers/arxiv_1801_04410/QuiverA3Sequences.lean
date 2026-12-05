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

public import Papers.arxiv_1801_04410.QuiverA3Indecomposables
public import Papers.arxiv_1801_04410.QuiverA3Recollement

import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Canonical Short Exact Sequences of `Q₃` (`1 ← 2 → 3`) (arXiv:1801.04410v3, Example 3.9)

This module constructs the five canonical short exact sequences between the six indecomposable
representations of `Q₃` and characterizes the essential image of `fdQ3ILowerStar`.

## Main declarations

* `sesS1M21S2`, `sesS3M23S2`, `sesS1P2M23`, `sesS3P2M21`, `sesP2BiprodS2`: canonical short exact
  sequences between `S₁, S₃, P₂, M₂₃, M₂₁, S₂`.
* `shortExact_sesS1M21S2`, `shortExact_sesS3M23S2`, `shortExact_sesS1P2M23`,
  `shortExact_sesS3P2M21`, `shortExact_sesP2BiprodS2`: exactness proofs.
* `essImage_fdQ3ILowerStar_iff`: characterization of the essential image of `i_*`.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`487-499`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe u

/-! ### Canonical Short Exact Sequences Between the 6 Indecomposables & `i_*` Image -/

section CanonicalSequences

variable (K : Type u) [Field K]

private theorem q3ShortExact_of_app (S : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex))
    (hv1 : (ShortComplex.mk (S.f.app ((Paths.of Q3Vertex).obj .v1))
      (S.g.app ((Paths.of Q3Vertex).obj .v1)) (NatTrans.congr_app S.zero _)).ShortExact)
    (hv2 : (ShortComplex.mk (S.f.app ((Paths.of Q3Vertex).obj .v2))
      (S.g.app ((Paths.of Q3Vertex).obj .v2)) (NatTrans.congr_app S.zero _)).ShortExact)
    (hv3 : (ShortComplex.mk (S.f.app ((Paths.of Q3Vertex).obj .v3))
      (S.g.app ((Paths.of Q3Vertex).obj .v3)) (NatTrans.congr_app S.zero _)).ShortExact) :
    S.ShortExact where
  mono_f := by
    rw [NatTrans.mono_iff_mono_app]
    intro v; change Q3Vertex at v
    cases v
    · exact hv1.mono_f
    · exact hv2.mono_f
    · exact hv3.mono_f
  epi_g := by
    rw [NatTrans.epi_iff_epi_app]
    intro v; change Q3Vertex at v
    cases v
    · exact hv1.epi_g
    · exact hv2.epi_g
    · exact hv3.epi_g
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun v ↦ ?_
    refine IsZero.of_iso ?_ (ShortComplex.mapHomologyIso S ((evaluation _ _).obj v)).symm
    rw [← ShortComplex.exact_iff_isZero_homology]
    change Q3Vertex at v
    cases v
    · exact hv1.exact
    · exact hv2.exact
    · exact hv3.exact

private theorem moduleCat_shortExact_of_isIso_f {S : ShortComplex (ModuleCat.{u} K)}
    (hf : IsIso S.f) (h3 : IsZero S.X₃) : S.ShortExact := by
  refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
  · intro x
    refine ⟨fun _ ↦ ⟨inv S.f x, by change (inv S.f ≫ S.f) x = x; rw [IsIso.inv_hom_id]; rfl⟩, ?_⟩
    rintro ⟨a, rfl⟩
    change (S.f ≫ S.g) a = 0
    rw [S.zero]
    rfl
  · exact (ModuleCat.mono_iff_injective S.f).mp inferInstance
  · intro y
    exact ⟨0, (ModuleCat.subsingleton_of_isZero h3).elim _ _⟩

private theorem moduleCat_shortExact_of_isIso_g {S : ShortComplex (ModuleCat.{u} K)}
    (h1 : IsZero S.X₁) (hg : IsIso S.g) : S.ShortExact := by
  refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
  · intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hinv : inv S.g (S.g x) = x := by
        change (S.g ≫ inv S.g) x = x
        rw [IsIso.hom_inv_id]
        rfl
      have hx0 : x = 0 := by rw [← hinv, hx, map_zero]
      exact ⟨0, by simp [hx0]⟩
    · rintro ⟨a, rfl⟩
      change (S.f ≫ S.g) a = 0
      rw [S.zero]
      rfl
  · intro x y _
    exact (ModuleCat.subsingleton_of_isZero h1).elim x y
  · exact (ModuleCat.epi_iff_surjective S.g).mp inferInstance

private theorem moduleCat_shortExact_of_isZero {S : ShortComplex (ModuleCat.{u} K)}
    (h1 : IsZero S.X₁) (h2 : IsZero S.X₂) (h3 : IsZero S.X₃) : S.ShortExact := by
  refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
  · intro x
    exact ⟨fun _ ↦ ⟨0, (ModuleCat.subsingleton_of_isZero h2).elim _ _⟩,
      fun _ ↦ (ModuleCat.subsingleton_of_isZero h3).elim _ _⟩
  · intro x y _; exact (ModuleCat.subsingleton_of_isZero h1).elim x y
  · intro y; exact ⟨0, (ModuleCat.subsingleton_of_isZero h3).elim _ _⟩

private theorem q3Simple_isZero (i a : Q3Vertex) (h : a ≠ i) :
    IsZero ((simpleRep K Q3Vertex i).obj ((Paths.of Q3Vertex).obj a)) :=
  isZero_simpleRep_obj h

private theorem isIso_of_eq_eqToHom {C : Type*} [Category* C] {X Y : C} {f : X ⟶ Y}
    (hXY : X = Y) (hf : f = eqToHom hXY) : IsIso f := by
  subst hf
  exact ⟨⟨eqToHom hXY.symm, eqToHom_trans _ _, eqToHom_trans _ _⟩⟩

private theorem isIso_of_eq_id {C : Type*} [Category* C] {X : C} {f : X ⟶ X}
    (hf : f = 𝟙 X) : IsIso f := by
  subst hf
  infer_instance

private noncomputable def sesS1M21S2_f : q3S1 K ⟶ q3M21 K :=
  q3Hom (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v1)) 0 0
    (by
      have h0 : (q3S1 K).map Q3Arrow.alphaPath = 0 :=
        (q3Simple_isZero K .v1 .v2 (by decide)).eq_of_src _ _
      rw [h0, zero_comp, zero_comp])
    ((isZero_zero _).eq_of_tgt _ _)

private noncomputable def sesS1M21S2_g : q3M21 K ⟶ q3S2 K :=
  q3Hom 0 (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v2).symm) 0
    (by
      have h0 : (q3S2 K).map Q3Arrow.alphaPath = 0 :=
        (q3Simple_isZero K .v2 .v1 (by decide)).eq_of_tgt _ _
      rw [h0, comp_zero, comp_zero])
    ((q3Simple_isZero K .v2 .v3 (by decide)).eq_of_tgt _ _)

/-- Short exact sequence `0 ⟶ S₁ ⟶ M₂₁ ⟶ S₂ ⟶ 0`. -/
noncomputable def sesS1M21S2 : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex) :=
  ShortComplex.mk (sesS1M21S2_f K) (sesS1M21S2_g K)
    (q3Rep_hom_ext
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (_ ≫ ·) (q3Hom_app_v1 _ _ _ _ _)).trans
          (comp_zero.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v2 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v3 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm))))

@[simp]
theorem sesS1M21S2_X₁ : (sesS1M21S2 K).X₁ = q3S1 K := by
  dsimp only [sesS1M21S2]

@[simp]
theorem sesS1M21S2_X₂ : (sesS1M21S2 K).X₂ = q3M21 K := by
  dsimp only [sesS1M21S2]

@[simp]
theorem sesS1M21S2_X₃ : (sesS1M21S2 K).X₃ = q3S2 K := by
  dsimp only [sesS1M21S2]

/-- Exactness of `sesS1M21S2`: `0 ⟶ S₁ ⟶ M₂₁ ⟶ S₂ ⟶ 0` is short exact in `Rep(Q₃)`. -/
theorem shortExact_sesS1M21S2 : (sesS1M21S2 K).ShortExact := by
  dsimp only [sesS1M21S2]
  refine q3ShortExact_of_app K _ ?_ ?_ ?_
  · exact moduleCat_shortExact_of_isIso_f K
      (isIso_of_eq_eqToHom _ (q3Hom_app_v1 _ _ _ _ _)) (q3Simple_isZero K .v2 .v1 (by decide))
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v1 .v2 (by decide)) (isIso_of_eq_eqToHom _ (q3Hom_app_v2 _ _ _ _ _))
  · exact moduleCat_shortExact_of_isZero K (q3Simple_isZero K .v1 .v3 (by decide))
      (isZero_zero _) (q3Simple_isZero K .v2 .v3 (by decide))

private noncomputable def sesS3M23S2_f : q3S3 K ⟶ q3M23 K :=
  q3Hom 0 0 (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v3))
    ((isZero_zero _).eq_of_tgt _ _)
    (by
      have h0 : (q3S3 K).map Q3Arrow.betaPath = 0 :=
        (q3Simple_isZero K .v3 .v2 (by decide)).eq_of_src _ _
      rw [h0, zero_comp, zero_comp])

private noncomputable def sesS3M23S2_g : q3M23 K ⟶ q3S2 K :=
  q3Hom 0 (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v2).symm) 0
    ((q3Simple_isZero K .v2 .v1 (by decide)).eq_of_tgt _ _)
    (by
      have h0 : (q3S2 K).map Q3Arrow.betaPath = 0 :=
        (q3Simple_isZero K .v2 .v3 (by decide)).eq_of_tgt _ _
      rw [h0, comp_zero, comp_zero])

/-- Short exact sequence `0 ⟶ S₃ ⟶ M₂₃ ⟶ S₂ ⟶ 0`. -/
noncomputable def sesS3M23S2 : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex) :=
  ShortComplex.mk (sesS3M23S2_f K) (sesS3M23S2_g K)
    (q3Rep_hom_ext
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v1 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v2 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (_ ≫ ·) (q3Hom_app_v3 _ _ _ _ _)).trans
          (comp_zero.trans (NatTrans.app_zero _).symm))))

@[simp]
theorem sesS3M23S2_X₁ : (sesS3M23S2 K).X₁ = q3S3 K := by
  dsimp only [sesS3M23S2]

@[simp]
theorem sesS3M23S2_X₂ : (sesS3M23S2 K).X₂ = q3M23 K := by
  dsimp only [sesS3M23S2]

@[simp]
theorem sesS3M23S2_X₃ : (sesS3M23S2 K).X₃ = q3S2 K := by
  dsimp only [sesS3M23S2]

/-- Exactness of `sesS3M23S2`: `0 ⟶ S₃ ⟶ M₂₃ ⟶ S₂ ⟶ 0` is short exact in `Rep(Q₃)`. -/
theorem shortExact_sesS3M23S2 : (sesS3M23S2 K).ShortExact := by
  dsimp only [sesS3M23S2]
  refine q3ShortExact_of_app K _ ?_ ?_ ?_
  · exact moduleCat_shortExact_of_isZero K (q3Simple_isZero K .v3 .v1 (by decide))
      (isZero_zero _) (q3Simple_isZero K .v2 .v1 (by decide))
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v3 .v2 (by decide)) (isIso_of_eq_eqToHom _ (q3Hom_app_v2 _ _ _ _ _))
  · exact moduleCat_shortExact_of_isIso_f K
      (isIso_of_eq_eqToHom _ (q3Hom_app_v3 _ _ _ _ _)) (q3Simple_isZero K .v2 .v3 (by decide))

private noncomputable def sesS1P2M23_f : q3S1 K ⟶ q3P2 K :=
  q3Hom (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v1)) 0 0
    (by
      have h0 : (q3S1 K).map Q3Arrow.alphaPath = 0 :=
        (q3Simple_isZero K .v1 .v2 (by decide)).eq_of_src _ _
      rw [h0, zero_comp, zero_comp])
    ((q3Simple_isZero K .v1 .v2 (by decide)).eq_of_src _ _)

private noncomputable def sesS1P2M23_g : q3P2 K ⟶ q3M23 K :=
  q3Hom 0 (𝟙 (K0 K)) (𝟙 (K0 K))
    ((isZero_zero _).eq_of_tgt _ _)
    (by simp)

/-- Short exact sequence `0 ⟶ S₁ ⟶ P₂ ⟶ M₂₃ ⟶ 0`. -/
noncomputable def sesS1P2M23 : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex) :=
  ShortComplex.mk (sesS1P2M23_f K) (sesS1P2M23_g K)
    (q3Rep_hom_ext
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (_ ≫ ·) (q3Hom_app_v1 _ _ _ _ _)).trans
          (comp_zero.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v2 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v3 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm))))

@[simp]
theorem sesS1P2M23_X₁ : (sesS1P2M23 K).X₁ = q3S1 K := by
  dsimp only [sesS1P2M23]

@[simp]
theorem sesS1P2M23_X₂ : (sesS1P2M23 K).X₂ = q3P2 K := by
  dsimp only [sesS1P2M23]

@[simp]
theorem sesS1P2M23_X₃ : (sesS1P2M23 K).X₃ = q3M23 K := by
  dsimp only [sesS1P2M23]

/-- Exactness of `sesS1P2M23`: `0 ⟶ S₁ ⟶ P₂ ⟶ M₂₃ ⟶ 0` is short exact in `Rep(Q₃)`. -/
theorem shortExact_sesS1P2M23 : (sesS1P2M23 K).ShortExact := by
  dsimp only [sesS1P2M23]
  refine q3ShortExact_of_app K _ ?_ ?_ ?_
  · exact moduleCat_shortExact_of_isIso_f K
      (isIso_of_eq_eqToHom _ (q3Hom_app_v1 _ _ _ _ _)) (isZero_zero _)
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v1 .v2 (by decide)) (isIso_of_eq_id (q3Hom_app_v2 _ _ _ _ _))
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v1 .v3 (by decide)) (isIso_of_eq_id (q3Hom_app_v3 _ _ _ _ _))

private noncomputable def sesS3P2M21_f : q3S3 K ⟶ q3P2 K :=
  q3Hom 0 0 (eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v3))
    ((q3Simple_isZero K .v3 .v2 (by decide)).eq_of_src _ _)
    (by
      have h0 : (q3S3 K).map Q3Arrow.betaPath = 0 :=
        (q3Simple_isZero K .v3 .v2 (by decide)).eq_of_src _ _
      rw [h0, zero_comp, zero_comp])

private noncomputable def sesS3P2M21_g : q3P2 K ⟶ q3M21 K :=
  q3Hom (𝟙 (K0 K)) (𝟙 (K0 K)) 0
    (by simp)
    ((isZero_zero _).eq_of_tgt _ _)

/-- Short exact sequence `0 ⟶ S₃ ⟶ P₂ ⟶ M₂₁ ⟶ 0`. -/
noncomputable def sesS3P2M21 : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex) :=
  ShortComplex.mk (sesS3P2M21_f K) (sesS3P2M21_g K)
    (q3Rep_hom_ext
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v1 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (· ≫ _) (q3Hom_app_v2 _ _ _ _ _)).trans
          (zero_comp.trans (NatTrans.app_zero _).symm)))
      ((NatTrans.comp_app _ _ _).trans
        ((congrArg (_ ≫ ·) (q3Hom_app_v3 _ _ _ _ _)).trans
          (comp_zero.trans (NatTrans.app_zero _).symm))))

@[simp]
theorem sesS3P2M21_X₁ : (sesS3P2M21 K).X₁ = q3S3 K := by
  dsimp only [sesS3P2M21]

@[simp]
theorem sesS3P2M21_X₂ : (sesS3P2M21 K).X₂ = q3P2 K := by
  dsimp only [sesS3P2M21]

@[simp]
theorem sesS3P2M21_X₃ : (sesS3P2M21 K).X₃ = q3M21 K := by
  dsimp only [sesS3P2M21]

/-- Exactness of `sesS3P2M21`: `0 ⟶ S₃ ⟶ P₂ ⟶ M₂₁ ⟶ 0` is short exact in `Rep(Q₃)`. -/
theorem shortExact_sesS3P2M21 : (sesS3P2M21 K).ShortExact := by
  dsimp only [sesS3P2M21]
  refine q3ShortExact_of_app K _ ?_ ?_ ?_
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v3 .v1 (by decide)) (isIso_of_eq_id (q3Hom_app_v1 _ _ _ _ _))
  · exact moduleCat_shortExact_of_isIso_g K
      (q3Simple_isZero K .v3 .v2 (by decide)) (isIso_of_eq_id (q3Hom_app_v2 _ _ _ _ _))
  · exact moduleCat_shortExact_of_isIso_f K
      (isIso_of_eq_eqToHom _ (q3Hom_app_v3 _ _ _ _ _)) (isZero_zero _)

/-- Short exact sequence `0 ⟶ P₂ ⟶ M₂₃ ⊞ M₂₁ ⟶ S₂ ⟶ 0`. -/
noncomputable def sesP2BiprodS2 : ShortComplex (QuiverRep.{u, 0, 0, u} K Q3Vertex) :=
  ShortComplex.mk
    (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K))
    (biprod.desc (sesS3M23S2_g K) (-sesS1M21S2_g K))
    (by
      rw [biprod.lift_desc]
      refine q3Rep_hom_ext
        ((q3Simple_isZero K .v2 .v1 (by decide)).eq_of_tgt _ _)
        ?_
        ((q3Simple_isZero K .v2 .v3 (by decide)).eq_of_tgt _ _)
      let p2 : Paths Q3Vertex := (Paths.of Q3Vertex).obj .v2
      let e : K0 K ⟶ (q3S2 K).obj p2 :=
        eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v2).symm
      have hg1 : (sesS1P2M23_g K).app p2 = (𝟙 (K0 K) : K0 K ⟶ K0 K) := q3Hom_app_v2 _ _ _ _ _
      have hg2 : (sesS3M23S2_g K).app p2 = e := q3Hom_app_v2 _ _ _ _ _
      have hg3 : (sesS3P2M21_g K).app p2 = (𝟙 (K0 K) : K0 K ⟶ K0 K) := q3Hom_app_v2 _ _ _ _ _
      have hg4 : (sesS1M21S2_g K).app p2 = e := q3Hom_app_v2 _ _ _ _ _
      have hc1 : (sesS1P2M23_g K ≫ sesS3M23S2_g K).app p2 = e :=
        (NatTrans.comp_app _ _ p2).trans
          ((congrArg₂ (fun a b : K0 K ⟶ _ ↦ a ≫ b) hg1 hg2).trans (Category.id_comp e))
      have hc2 : (sesS3P2M21_g K ≫ (-sesS1M21S2_g K)).app p2 = -e :=
        (NatTrans.comp_app _ _ p2).trans
          ((congrArg₂ (fun a b : K0 K ⟶ _ ↦ a ≫ b) hg3
            ((NatTrans.app_neg _ _).trans (congrArg (-·) hg4))).trans (Category.id_comp (-e)))
      have h0 : (0 : K0 K ⟶ (q3S2 K).obj p2) = (0 : q3P2 K ⟶ q3S2 K).app p2 :=
        (NatTrans.app_zero p2 : (0 : q3P2 K ⟶ q3S2 K).app p2 = 0).symm
      have hzero : (sesS1P2M23_g K ≫ sesS3M23S2_g K +
          sesS3P2M21_g K ≫ (-sesS1M21S2_g K)).app p2 = (0 : q3P2 K ⟶ q3S2 K).app p2 :=
        (NatTrans.app_add _ _ _).trans
          ((congrArg₂ (· + ·) hc1 hc2).trans ((add_neg_cancel e).trans h0))
      exact hzero)

@[simp]
theorem sesP2BiprodS2_X₁ : (sesP2BiprodS2 K).X₁ = q3P2 K := by
  dsimp only [sesP2BiprodS2]

@[simp]
theorem sesP2BiprodS2_X₂ : (sesP2BiprodS2 K).X₂ = (q3M23 K ⊞ q3M21 K) := by
  dsimp only [sesP2BiprodS2]

@[simp]
theorem sesP2BiprodS2_X₃ : (sesP2BiprodS2 K).X₃ = q3S2 K := by
  dsimp only [sesP2BiprodS2]

/-- Exactness of `sesP2BiprodS2`: `0 ⟶ P₂ ⟶ M₂₃ ⊞ M₂₁ ⟶ S₂ ⟶ 0` is short exact in `Rep(Q₃)`. -/
theorem shortExact_sesP2BiprodS2 : (sesP2BiprodS2 K).ShortExact := by
  dsimp only [sesP2BiprodS2]
  refine q3ShortExact_of_app K _ ?_ ?_ ?_
  · refine moduleCat_shortExact_of_isIso_f K ?_ (q3Simple_isZero K .v2 .v1 (by decide))
    let f₁ := (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K)).app
      ((Paths.of Q3Vertex).obj .v1)
    let snd₁ := (biprod.snd : q3M23 K ⊞ q3M21 K ⟶ q3M21 K).app ((Paths.of Q3Vertex).obj .v1)
    let inr₁ := (biprod.inr : q3M21 K ⟶ q3M23 K ⊞ q3M21 K).app ((Paths.of Q3Vertex).obj .v1)
    have hfs : f₁ ≫ snd₁ = 𝟙 ((q3P2 K).obj ((Paths.of Q3Vertex).obj .v1)) :=
      ((NatTrans.comp_app _ _ _).symm.trans
        (congrArg (fun φ : q3P2 K ⟶ q3M21 K ↦ φ.app ((Paths.of Q3Vertex).obj .v1))
          (biprod.lift_snd (sesS1P2M23_g K) (sesS3P2M21_g K)))).trans
        (q3Hom_app_v1 _ _ _ _ _)
    have hsi : snd₁ ≫ inr₁ = 𝟙 _ := by
      have htot := congrArg (fun φ : q3M23 K ⊞ q3M21 K ⟶ q3M23 K ⊞ q3M21 K ↦
        φ.app ((Paths.of Q3Vertex).obj .v1))
        (biprod.total : (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K) ≫ biprod.inl +
          biprod.snd ≫ biprod.inr = 𝟙 _)
      have hfst0 : (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K).app
          ((Paths.of Q3Vertex).obj .v1) = 0 := (isZero_zero _).eq_of_tgt _ _
      calc snd₁ ≫ inr₁
          = 0 ≫ (biprod.inl : q3M23 K ⟶ q3M23 K ⊞ q3M21 K).app
              ((Paths.of Q3Vertex).obj .v1) + snd₁ ≫ inr₁ := by rw [zero_comp, zero_add]
        _ = ((biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K) ≫ biprod.inl +
              biprod.snd ≫ biprod.inr).app ((Paths.of Q3Vertex).obj .v1) := by
            rw [← hfst0]; rfl
        _ = 𝟙 _ := htot.trans (NatTrans.id_app _ _)
    have hfs' : (f₁ ≫ snd₁ : (q3M21 K).obj ((Paths.of Q3Vertex).obj .v1) ⟶
        (q3M21 K).obj ((Paths.of Q3Vertex).obj .v1)) =
        𝟙 ((q3M21 K).obj ((Paths.of Q3Vertex).obj .v1)) := hfs
    have hif : inr₁ = f₁ :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ inr₁) hfs'.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (f₁ ≫ ·) hsi).trans (Category.comp_id _))))
    exact ⟨⟨snd₁, hfs, (congrArg (snd₁ ≫ ·) hif.symm).trans hsi⟩⟩
  · refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro y
      let f₂ := (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K)).app
        ((Paths.of Q3Vertex).obj .v2)
      let g₂ := (biprod.desc (sesS3M23S2_g K) (-sesS1M21S2_g K)).app
        ((Paths.of Q3Vertex).obj .v2)
      let fst₂ := (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K).app ((Paths.of Q3Vertex).obj .v2)
      let snd₂ := (biprod.snd : q3M23 K ⊞ q3M21 K ⟶ q3M21 K).app ((Paths.of Q3Vertex).obj .v2)
      let inl₂ := (biprod.inl : q3M23 K ⟶ q3M23 K ⊞ q3M21 K).app ((Paths.of Q3Vertex).obj .v2)
      let inr₂ := (biprod.inr : q3M21 K ⟶ q3M23 K ⊞ q3M21 K).app ((Paths.of Q3Vertex).obj .v2)
      let e : K0 K ⟶ (q3S2 K).obj ((Paths.of Q3Vertex).obj .v2) :=
        eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v2).symm
      have hff : f₂ ≫ fst₂ = 𝟙 (K0 K) :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3P2 K ⟶ q3M23 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.lift_fst (sesS1P2M23_g K) (sesS3P2M21_g K)))).trans
          (q3Hom_app_v2 _ _ _ _ _)
      have hfs : f₂ ≫ snd₂ = 𝟙 (K0 K) :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3P2 K ⟶ q3M21 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.lift_snd (sesS1P2M23_g K) (sesS3P2M21_g K)))).trans
          (q3Hom_app_v2 _ _ _ _ _)
      have hig : inl₂ ≫ g₂ = e :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3M23 K ⟶ q3S2 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.inl_desc (sesS3M23S2_g K) (-sesS1M21S2_g K)))).trans
          (q3Hom_app_v2 _ _ _ _ _)
      have hrg : inr₂ ≫ g₂ = -e :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3M21 K ⟶ q3S2 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.inr_desc (sesS3M23S2_g K) (-sesS1M21S2_g K)))).trans
          ((NatTrans.app_neg _ _).trans (congrArg (-·) (q3Hom_app_v2 _ _ _ _ _)))
      have htot : ∀ z : (q3M23 K ⊞ q3M21 K).obj ((Paths.of Q3Vertex).obj .v2),
          inl₂ (fst₂ z) + inr₂ (snd₂ z) = z := fun z ↦ by
        have ht := congrArg (fun φ : q3M23 K ⊞ q3M21 K ⟶ q3M23 K ⊞ q3M21 K ↦
          (φ.app ((Paths.of Q3Vertex).obj .v2)) z)
          (biprod.total : (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K) ≫ biprod.inl +
            biprod.snd ≫ biprod.inr = 𝟙 _)
        have hid : NatTrans.app (𝟙 (q3M23 K ⊞ q3M21 K))
            ((Paths.of Q3Vertex).obj .v2) z = z :=
          congrArg (fun φ : (q3M23 K ⊞ q3M21 K).obj ((Paths.of Q3Vertex).obj .v2) ⟶
            (q3M23 K ⊞ q3M21 K).obj ((Paths.of Q3Vertex).obj .v2) ↦ φ z) (NatTrans.id_app _ _)
        exact ht.trans hid
      refine ⟨fun hy ↦ ?_, ?_⟩
      · have heq : e (fst₂ y) = e (snd₂ y) := by
          have hgy' : g₂ (inl₂ (fst₂ y) + inr₂ (snd₂ y)) = 0 := by
            rw [htot y]
            exact hy
          have hadd : g₂ (inl₂ (fst₂ y) + inr₂ (snd₂ y)) =
              g₂ (inl₂ (fst₂ y)) + g₂ (inr₂ (snd₂ y)) := map_add g₂.hom _ _
          have ha : g₂ (inl₂ (fst₂ y)) = e (fst₂ y) :=
            congrArg (fun φ : K0 K ⟶ (q3S2 K).obj ((Paths.of Q3Vertex).obj .v2) ↦ φ (fst₂ y))
              hig
          have hb : g₂ (inr₂ (snd₂ y)) = -e (snd₂ y) :=
            congrArg (fun φ : K0 K ⟶ (q3S2 K).obj ((Paths.of Q3Vertex).obj .v2) ↦ φ (snd₂ y))
              hrg
          rw [hadd, ha, hb] at hgy'
          exact add_neg_eq_zero.mp hgy'
        have hxy : fst₂ y = snd₂ y := by
          have heIso : IsIso e := isIso_of_eq_eqToHom _ rfl
          exact ((ModuleCat.mono_iff_injective e).mp inferInstance) heq
        refine ⟨fst₂ y, ?_⟩
        change f₂ (fst₂ y) = y
        have hf1 : fst₂ (f₂ (fst₂ y)) = fst₂ y :=
          congrArg (fun φ : K0 K ⟶ K0 K ↦ φ (fst₂ y)) hff
        have hf2 : snd₂ (f₂ (fst₂ y)) = fst₂ y :=
          congrArg (fun φ : K0 K ⟶ K0 K ↦ φ (fst₂ y)) hfs
        exact (htot (f₂ (fst₂ y))).symm.trans
          ((congrArg₂ (fun u v ↦ inl₂ u + inr₂ v) hf1 (hf2.trans hxy)).trans (htot y))
      · rintro ⟨a, rfl⟩
        have hzero : (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K) ≫
            biprod.desc (sesS3M23S2_g K) (-sesS1M21S2_g K)) = 0 :=
          (sesP2BiprodS2 K).zero
        have hz : f₂ ≫ g₂ = 0 := by
          change (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K)).app
              ((Paths.of Q3Vertex).obj .v2) ≫
              (biprod.desc (sesS3M23S2_g K) (-sesS1M21S2_g K)).app
                ((Paths.of Q3Vertex).obj .v2) = 0
          rw [← NatTrans.comp_app, hzero, NatTrans.app_zero]
        exact congrArg (fun φ : (q3P2 K).obj ((Paths.of Q3Vertex).obj .v2) ⟶
          (q3S2 K).obj ((Paths.of Q3Vertex).obj .v2) ↦ φ a) hz
    · intro x₁ x₂ hfx
      let f₂ := (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K)).app
        ((Paths.of Q3Vertex).obj .v2)
      let fst₂ := (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K).app ((Paths.of Q3Vertex).obj .v2)
      have hff : f₂ ≫ fst₂ = 𝟙 (K0 K) :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3P2 K ⟶ q3M23 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.lift_fst (sesS1P2M23_g K) (sesS3P2M21_g K)))).trans
          (q3Hom_app_v2 _ _ _ _ _)
      have h1 : fst₂ (f₂ x₁) = x₁ := congrArg (fun φ : K0 K ⟶ K0 K ↦ φ x₁) hff
      have h2 : fst₂ (f₂ x₂) = x₂ := congrArg (fun φ : K0 K ⟶ K0 K ↦ φ x₂) hff
      rw [← h1, ← h2]
      exact congrArg fst₂ hfx
    · intro z
      let g₂ := (biprod.desc (sesS3M23S2_g K) (-sesS1M21S2_g K)).app
        ((Paths.of Q3Vertex).obj .v2)
      let inl₂ := (biprod.inl : q3M23 K ⟶ q3M23 K ⊞ q3M21 K).app ((Paths.of Q3Vertex).obj .v2)
      let e := eqToHom (simpleRep_obj_self (k := K) (Q := Q3Vertex) .v2).symm
      have hig : inl₂ ≫ g₂ = e :=
        ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun φ : q3M23 K ⟶ q3S2 K ↦ φ.app ((Paths.of Q3Vertex).obj .v2))
            (biprod.inl_desc (sesS3M23S2_g K) (-sesS1M21S2_g K)))).trans
          (q3Hom_app_v2 _ _ _ _ _)
      have heIso : IsIso e := isIso_of_eq_eqToHom _ rfl
      refine ⟨inl₂ (inv e z), ?_⟩
      change g₂ (inl₂ (inv e z)) = z
      have hgz : g₂ (inl₂ (inv e z)) = e (inv e z) :=
        congrArg (fun φ : K0 K ⟶ (q3S2 K).obj ((Paths.of Q3Vertex).obj .v2) ↦ φ (inv e z)) hig
      rw [hgz]
      change (inv e ≫ e) z = z
      rw [IsIso.inv_hom_id]
      rfl
  · refine moduleCat_shortExact_of_isIso_f K ?_ (q3Simple_isZero K .v2 .v3 (by decide))
    let f₃ := (biprod.lift (sesS1P2M23_g K) (sesS3P2M21_g K)).app
      ((Paths.of Q3Vertex).obj .v3)
    let fst₃ := (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K).app ((Paths.of Q3Vertex).obj .v3)
    let inl₃ := (biprod.inl : q3M23 K ⟶ q3M23 K ⊞ q3M21 K).app ((Paths.of Q3Vertex).obj .v3)
    have hff : f₃ ≫ fst₃ = 𝟙 ((q3P2 K).obj ((Paths.of Q3Vertex).obj .v3)) :=
      ((NatTrans.comp_app _ _ _).symm.trans
        (congrArg (fun φ : q3P2 K ⟶ q3M23 K ↦ φ.app ((Paths.of Q3Vertex).obj .v3))
          (biprod.lift_fst (sesS1P2M23_g K) (sesS3P2M21_g K)))).trans
        (q3Hom_app_v3 _ _ _ _ _)
    have hfi : fst₃ ≫ inl₃ = 𝟙 _ := by
      have htot := congrArg (fun φ : q3M23 K ⊞ q3M21 K ⟶ q3M23 K ⊞ q3M21 K ↦
        φ.app ((Paths.of Q3Vertex).obj .v3))
        (biprod.total : (biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K) ≫ biprod.inl +
          biprod.snd ≫ biprod.inr = 𝟙 _)
      have hsnd0 : (biprod.snd : q3M23 K ⊞ q3M21 K ⟶ q3M21 K).app
          ((Paths.of Q3Vertex).obj .v3) = 0 := (isZero_zero _).eq_of_tgt _ _
      calc fst₃ ≫ inl₃
          = fst₃ ≫ inl₃ + 0 ≫ (biprod.inr : q3M21 K ⟶ q3M23 K ⊞ q3M21 K).app
              ((Paths.of Q3Vertex).obj .v3) := by rw [zero_comp, add_zero]
        _ = ((biprod.fst : q3M23 K ⊞ q3M21 K ⟶ q3M23 K) ≫ biprod.inl +
              biprod.snd ≫ biprod.inr).app ((Paths.of Q3Vertex).obj .v3) := by
            rw [← hsnd0]; rfl
        _ = 𝟙 _ := htot.trans (NatTrans.id_app _ _)
    have hff' : (f₃ ≫ fst₃ : (q3M23 K).obj ((Paths.of Q3Vertex).obj .v3) ⟶
        (q3M23 K).obj ((Paths.of Q3Vertex).obj .v3)) =
        𝟙 ((q3M23 K).obj ((Paths.of Q3Vertex).obj .v3)) := hff
    have hif : inl₃ = f₃ :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ inl₃) hff'.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (f₃ ≫ ·) hfi).trans (Category.comp_id _))))
    exact ⟨⟨fst₃, hff, (congrArg (fst₃ ≫ ·) hif.symm).trans hfi⟩⟩

/-- Characterization of the essential image of `(fdQuiverA3Recollement K).iLowerStar`:
`X` lies in `(fdQuiverA3Recollement.{u, u} K).iLowerStar.essImage` if and only if `X` vanishes
at vertices `v2` and `v3`. -/
theorem essImage_fdQ3ILowerStar_iff (X : ObjectProperty.FullSubcategory
    (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    (fdQuiverA3Recollement.{u, u} K).iLowerStar.essImage X ↔
      IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex)) ∧
        IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex)) := by
  rw [(fdQuiverA3Recollement.{u, u} K).essImage_iLowerStar_iff_isZero_jStar]
  constructor
  · intro hZ
    have hZ' : IsZero ((q3JStar K).obj X.obj) := by
      rw [IsZero.iff_id_eq_zero] at hZ ⊢
      exact (ObjectProperty.ι (IsFinDim K Q2)).congr_map hZ
    exact ⟨hZ'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2),
      hZ'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)⟩
  · rintro ⟨h2, h3⟩
    have hZ' : IsZero ((q3JStar K).obj X.obj) :=
      Functor.isZero _ fun v ↦ by cases v <;> [exact h2; exact h3]
    rw [IsZero.iff_id_eq_zero] at hZ' ⊢
    exact ObjectProperty.hom_ext (IsFinDim K Q2) hZ'

end CanonicalSequences

end Papers.arxiv_1801_04410
