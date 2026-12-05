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
public import Papers.arxiv_1801_04410.Preliminaries
public import Papers.arxiv_1801_04410.QuiverA3Indecomposables
public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple

import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Classification of Wide Subcategories of `mod(Q₂)` (arXiv:1801.04410v3, Example 3.9)

This module classifies the three indecomposable representations and all five wide subcategories of
`mod(Q₂)` (`2 → 3`), needed to verify completeness of Table 1 in Example 3.9 of Yingying Zhang's
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`).

## Main declarations

* `q2STgt`, `q2P23`, `q2SSrc`, `q2Indec`, `fdQ2STgt`, `fdQ2P23`, `fdQ2SSrc`, `fdQ2Indec`:
  the three finite-dimensional indecomposables of `Q₂` (`S₃`, `2/3`, `S₂`).
* `not_nonempty_q2Indec_iso`, `exists_q2Indec_iso_of_indecomposable`: pairwise non-isomorphism and
  exhaustive classification of indecomposables of `Q₂`.
* `fdQ2ARSequence`, `shortExact_fdQ2ARSequence`: canonical short exact sequence
  `0 ⟶ S₃ ⟶ P(2) ⟶ S₂ ⟶ 0` in `mod(Q₂)`.
* `fdQ2WideTop`, `fdQ2WideProj`, `fdQ2WideTgt`, `fdQ2WideSrc`, `fdQ2WideZero`,
  `fdQ2WideRow`, `q2WideEquivFin5`: the five wide subcategories of `mod(Q₂)` and bijection
  `WideSubcategory ((IsFinDim K Q2).FullSubcategory) ≃ Fin 5`.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`501-589`, Table 1
  right column).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe u

variable (K : Type u) [Field K]

local instance instIsWeakSerreClassIsFinDimQ2 {Q : Type} [_root_.Quiver.{0} Q] :
    ObjectProperty.IsWeakSerreClass (IsFinDim.{u, 0, 0, u} K Q) where
  toIsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  toContainsZero := inferInstance
  toIsClosedUnderKernels := inferInstance
  toIsClosedUnderCokernels := inferInstance
  toIsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (IsFinDim.isExtensionClosed K Q)

/-! ### 1. The Three Indecomposable Representations of `Q₂` (`2 → 3`) -/

section Q2Indecomposables

/-- Simple representation at target vertex `3` of `Q₂`: `(0 → K)`. -/
noncomputable abbrev q2STgt : QuiverRep.{u, 0, 0, u} K Q2 :=
  simpleRep K Q2 _root_.TauCeti.Quiver.Kronecker.tgt

/-- Projective indecomposable representation at source vertex `2` of `Q₂`: `(K →id K)`. -/
noncomputable abbrev q2P23 : QuiverRep.{u, 0, 0, u} K Q2 :=
  indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src

/-- Simple representation at source vertex `2` of `Q₂`: `(K → 0)`. -/
noncomputable abbrev q2SSrc : QuiverRep.{u, 0, 0, u} K Q2 :=
  simpleRep K Q2 _root_.TauCeti.Quiver.Kronecker.src

theorem isFinDim_q2STgt : IsFinDim K Q2 (q2STgt K) :=
  isFinDim_iff.mpr fun v ↦
    finiteDimensional_simpleRep_obj (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.tgt v

theorem isFinDim_q2P23 : IsFinDim K Q2 (q2P23 K) :=
  isFinDim_iff.mpr fun v ↦ by
    cases v
    · exact finiteDimensional_indecProjRep_obj (k := K) (Q := Q2)
        _root_.TauCeti.Quiver.Kronecker.src _root_.TauCeti.Quiver.Kronecker.src
    · exact finiteDimensional_indecProjRep_obj (k := K) (Q := Q2)
        _root_.TauCeti.Quiver.Kronecker.src _root_.TauCeti.Quiver.Kronecker.tgt

theorem isFinDim_q2SSrc : IsFinDim K Q2 (q2SSrc K) :=
  isFinDim_iff.mpr fun v ↦
    finiteDimensional_simpleRep_obj (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src v

/-- Finite-dimensional full-subcategory object for `q2STgt K`. -/
@[expose] noncomputable def fdQ2STgt :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) :=
  ⟨q2STgt K, isFinDim_q2STgt K⟩

/-- Finite-dimensional full-subcategory object for `q2P23 K`. -/
@[expose] noncomputable def fdQ2P23 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) :=
  ⟨q2P23 K, isFinDim_q2P23 K⟩

/-- Finite-dimensional full-subcategory object for `q2SSrc K`. -/
@[expose] noncomputable def fdQ2SSrc :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) :=
  ⟨q2SSrc K, isFinDim_q2SSrc K⟩

/-- Indexing the three indecomposable representations of `Q₂`:
`0 ↦ 3`, `1 ↦ 2/3`, `2 ↦ 2`. -/
@[expose]
noncomputable def q2Indec : Fin 3 → QuiverRep.{u, 0, 0, u} K Q2
  | 0 => q2STgt K
  | 1 => q2P23 K
  | 2 => q2SSrc K

/-- Indexing the three indecomposable representations inside `mod(Q₂)`. -/
@[expose]
noncomputable def fdQ2Indec : Fin 3 → ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)
  | 0 => fdQ2STgt K
  | 1 => fdQ2P23 K
  | 2 => fdQ2SSrc K

@[simp]
theorem fdQ2Indec_obj (i : Fin 3) : (fdQ2Indec K i).obj = q2Indec K i := by
  fin_cases i <;> rfl

theorem indecomposable_q2STgt : Indecomposable (q2STgt K) :=
  indecomposable_of_simple _

theorem indecomposable_q2SSrc : Indecomposable (q2SSrc K) :=
  indecomposable_of_simple _

theorem indecomposable_q2P23 : Indecomposable (q2P23 K) := by
  refine indecomposable_of_finrank_end_eq_one (k := K) ?_
  rw [finrank_hom_indecProjRep_indecProjRep]
  have _ : Unique (_root_.Quiver.Path (_root_.TauCeti.Quiver.Kronecker.src : Q2)
      _root_.TauCeti.Quiver.Kronecker.src) :=
    ⟨⟨.nil⟩, fun p ↦ Subsingleton.elim p .nil⟩
  exact Nat.card_unique

theorem indecomposable_q2Indec (i : Fin 3) : Indecomposable (q2Indec K i) := by
  fin_cases i
  · exact indecomposable_q2STgt K
  · exact indecomposable_q2P23 K
  · exact indecomposable_q2SSrc K

/-- The three indecomposables of `Q₂` are pairwise non-isomorphic. -/
theorem not_nonempty_q2Indec_iso {i j : Fin 3} (hij : i ≠ j) :
    ¬ Nonempty (q2Indec K i ≅ q2Indec K j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact fun ⟨e⟩ ↦ not_nonempty_simpleRep_indecProjRep_iso (k := K)
      _root_.TauCeti.Quiver.Kronecker.tgt ⟨e⟩
  · exact not_nonempty_simpleRep_iso (k := K) (by decide)
  · exact fun ⟨e⟩ ↦ not_nonempty_simpleRep_indecProjRep_iso (k := K)
      _root_.TauCeti.Quiver.Kronecker.tgt ⟨e.symm⟩
  · exact fun ⟨e⟩ ↦ not_nonempty_simpleRep_indecProjRep_iso (k := K)
      _root_.TauCeti.Quiver.Kronecker.src ⟨e.symm⟩
  · exact not_nonempty_simpleRep_iso (k := K) (by decide)
  · exact fun ⟨e⟩ ↦ not_nonempty_simpleRep_indecProjRep_iso (k := K)
      _root_.TauCeti.Quiver.Kronecker.src ⟨e⟩

/-- Exhaustive classification of indecomposable representations of `Q₂`. -/
theorem exists_q2Indec_iso_of_indecomposable (W : QuiverRep.{u, 0, 0, u} K Q2)
    (hind : Indecomposable W) : ∃ i : Fin 3, Nonempty (W ≅ q2Indec K i) := by
  rcases nonempty_iso_simpleRep_src_or_simpleRep_tgt_or_indecProjRep_of_indecomposable_kronecker
      W hind with h | h | h
  · exact ⟨2, h⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

end Q2Indecomposables

/-! ### 2. Canonical Short Exact Sequence and Two-Out-Of-Three Closure in `mod(Q₂)` -/

section ARSequence

/-- The Auslander-Reiten short exact sequence `0 ⟶ S₃ ⟶ P(2) ⟶ S₂ ⟶ 0` inside `mod(Q₂)`. -/
@[expose]
noncomputable def fdQ2ARSequence :
    ShortComplex (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  ShortComplex.mk
    (ObjectProperty.homMk (X := fdQ2STgt K) (Y := fdQ2P23 K)
      (eqToHom (kroneckerARSequence_X₁ (k := K) (A := Unit)).symm ≫
        (kroneckerARSequence K Unit).f ≫
        eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit))))
    (ObjectProperty.homMk (X := fdQ2P23 K) (Y := fdQ2SSrc K)
      (eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit)).symm ≫
        (kroneckerARSequence K Unit).g ≫
        eqToHom (kroneckerARSequence_X₃ (k := K) (A := Unit))))
    (by
      apply ObjectProperty.hom_ext
      dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
      have hzero : (kroneckerARSequence K Unit).f ≫ (kroneckerARSequence K Unit).g = 0 :=
        (kroneckerARSequence K Unit).zero
      calc (eqToHom (kroneckerARSequence_X₁ (k := K) (A := Unit)).symm ≫
              (kroneckerARSequence K Unit).f ≫
              eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit))) ≫
            (eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit)).symm ≫
              (kroneckerARSequence K Unit).g ≫
              eqToHom (kroneckerARSequence_X₃ (k := K) (A := Unit)))
          = eqToHom (kroneckerARSequence_X₁ (k := K) (A := Unit)).symm ≫
              (kroneckerARSequence K Unit).f ≫
              (eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit)) ≫
                eqToHom (kroneckerARSequence_X₂ (k := K) (A := Unit)).symm) ≫
              (kroneckerARSequence K Unit).g ≫
              eqToHom (kroneckerARSequence_X₃ (k := K) (A := Unit)) := by
            simp only [Category.assoc]
        _ = eqToHom (kroneckerARSequence_X₁ (k := K) (A := Unit)).symm ≫
              ((kroneckerARSequence K Unit).f ≫ (kroneckerARSequence K Unit).g) ≫
              eqToHom (kroneckerARSequence_X₃ (k := K) (A := Unit)) := by
            simp only [eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc]
        _ = 0 := by rw [hzero, zero_comp, comp_zero])

@[simp]
theorem fdQ2ARSequence_X₁ : (fdQ2ARSequence K).X₁ = fdQ2STgt K := rfl

@[simp]
theorem fdQ2ARSequence_X₂ : (fdQ2ARSequence K).X₂ = fdQ2P23 K := rfl

@[simp]
theorem fdQ2ARSequence_X₃ : (fdQ2ARSequence K).X₃ = fdQ2SSrc K := rfl

theorem shortExact_fdQ2ARSequence : (fdQ2ARSequence K).ShortExact := by
  rw [ObjectProperty.shortExact_iff (P := IsFinDim.{u, 0, 0, u} K Q2) (fdQ2ARSequence K)]
  let e₁ : ((fdQ2ARSequence K).map (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2))).X₁ ≅
      (kroneckerARSequence K Unit).X₁ :=
    eqToIso (kroneckerARSequence_X₁ (k := K) (A := Unit)).symm
  let e₂ : ((fdQ2ARSequence K).map (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2))).X₂ ≅
      (kroneckerARSequence K Unit).X₂ :=
    eqToIso (kroneckerARSequence_X₂ (k := K) (A := Unit)).symm
  let e₃ : ((fdQ2ARSequence K).map (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2))).X₃ ≅
      (kroneckerARSequence K Unit).X₃ :=
    eqToIso (kroneckerARSequence_X₃ (k := K) (A := Unit)).symm
  let eSC : (fdQ2ARSequence K).map (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2)) ≅
      kroneckerARSequence K Unit :=
    ShortComplex.isoMk e₁ e₂ e₃
      (by
        change e₁.hom ≫ (kroneckerARSequence K Unit).f =
          (e₁.hom ≫ (kroneckerARSequence K Unit).f ≫ e₂.inv) ≫ e₂.hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by
        change e₂.hom ≫ (kroneckerARSequence K Unit).g =
          (e₂.hom ≫ (kroneckerARSequence K Unit).g ≫ e₃.inv) ≫ e₃.hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact (ShortComplex.shortExact_iff_of_iso eSC).mpr (shortExact_kroneckerARSequence K Unit)

theorem fdQ2SSrc_mem_of_stgt_p23
    (𝒲 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)))
    [𝒲.IsWeakSerreClass] (h0 : 𝒲 (fdQ2STgt K)) (h1 : 𝒲 (fdQ2P23 K)) :
    𝒲 (fdQ2SSrc K) := by
  simpa only [fdQ2ARSequence_X₁, fdQ2ARSequence_X₂, fdQ2ARSequence_X₃] using
    𝒲.prop_X₃_of_shortExact_of_isWeakSerreClass (shortExact_fdQ2ARSequence K) h0 h1

theorem fdQ2STgt_mem_of_p23_ssrc
    (𝒲 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)))
    [𝒲.IsWeakSerreClass] (h1 : 𝒲 (fdQ2P23 K)) (h2 : 𝒲 (fdQ2SSrc K)) :
    𝒲 (fdQ2STgt K) := by
  simpa only [fdQ2ARSequence_X₁, fdQ2ARSequence_X₂, fdQ2ARSequence_X₃] using
    𝒲.prop_X₁_of_shortExact_of_isWeakSerreClass (shortExact_fdQ2ARSequence K) h1 h2

theorem fdQ2P23_mem_of_stgt_ssrc
    (𝒲 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)))
    [𝒲.IsWeakSerreClass] (h0 : 𝒲 (fdQ2STgt K)) (h2 : 𝒲 (fdQ2SSrc K)) :
    𝒲 (fdQ2P23 K) := by
  simpa only [fdQ2ARSequence_X₁, fdQ2ARSequence_X₂, fdQ2ARSequence_X₃] using
    𝒲.prop_X₂_of_shortExact (shortExact_fdQ2ARSequence K) h0 h2

end ARSequence

/-! ### 3. The Five Wide Subcategories of `mod(Q₂)` -/

section FiveWide

/-- Arrow map between indecomposable projectives `P(3) ⟶ P(2)` of `Q₂`, whose two-term
orthogonal `twoTermOrthProp` matches isomorphism along the arrow `2 → 3`. -/
@[expose]
noncomputable def q2ProjArrow :
    indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.tgt ⟶
      indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src :=
  (indecProjRepHomEquiv (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.tgt
    (indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src)).symm
    (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
      _root_.TauCeti.Quiver.Kronecker.tgt (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))

/-- Characterization of `twoTermOrthProp (q2ProjArrow K)` as invertibility of the arrow map. -/
theorem twoTermOrthProp_q2ProjArrow_iff (W : QuiverRep.{u, 0, 0, u} K Q2) :
    twoTermOrthProp (q2ProjArrow K) W ↔
      IsIso (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) := by
  rw [mem_twoTermOrthProp_iff]
  let e₁ := indecProjRepHomEquiv (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src W
  let e₂ := indecProjRepHomEquiv (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.tgt W
  have hcomm : ∀ φ : indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src ⟶ W,
      e₂ (q2ProjArrow K ≫ φ) =
        (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) (e₁ φ) := by
    intro φ
    dsimp only [e₁, e₂]
    rw [indecProjRepHomEquiv_apply, indecProjRepHomEquiv_apply]
    change (φ.app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.tgt))
        (((q2ProjArrow K).app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.tgt))
          (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.tgt
            _root_.TauCeti.Quiver.Kronecker.tgt _root_.Quiver.Path.nil)) =
      (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
        (φ.app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.src)
          (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
            _root_.TauCeti.Quiver.Kronecker.src _root_.Quiver.Path.nil))
    have hq : ((q2ProjArrow K).app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.tgt))
          (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.tgt
            _root_.TauCeti.Quiver.Kronecker.tgt _root_.Quiver.Path.nil) =
        indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
          _root_.TauCeti.Quiver.Kronecker.tgt (_root_.TauCeti.Quiver.Kronecker.arrowPath ()) := by
      have happ := (indecProjRepHomEquiv (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.tgt
        (indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src)).apply_symm_apply
          (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
            _root_.TauCeti.Quiver.Kronecker.tgt (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      rwa [indecProjRepHomEquiv_apply] at happ
    rw [hq]
    have hm := indecProjRep_map_basis (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src
      (_root_.TauCeti.Quiver.Kronecker.arrowPath ()) _root_.Quiver.Path.nil
    rw [_root_.Quiver.Path.nil_comp] at hm
    rw [← hm]
    have hnat : ((indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src).map
          (_root_.TauCeti.Quiver.Kronecker.arrowPath ()) ≫
        φ.app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.tgt))
        (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
          _root_.TauCeti.Quiver.Kronecker.src _root_.Quiver.Path.nil) =
      (φ.app ((Paths.of Q2).obj _root_.TauCeti.Quiver.Kronecker.src) ≫
          W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
        (indecProjRepBasis K _root_.TauCeti.Quiver.Kronecker.src
          _root_.TauCeti.Quiver.Kronecker.src _root_.Quiver.Path.nil) :=
      ConcreteCategory.congr_hom
        (φ.naturality (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) _
    exact hnat
  have hfun : (fun φ : indecProjRep K Q2 _root_.TauCeti.Quiver.Kronecker.src ⟶ W ↦
      q2ProjArrow K ≫ φ) =
      e₂.symm ∘ (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom ∘ e₁ := by
    funext φ
    exact e₂.eq_symm_apply.mpr (hcomm φ)
  rw [hfun]
  constructor
  · intro hbij
    have hEq : ⇑(W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom =
        e₂ ∘ (e₂.symm ∘ (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom ∘ e₁) ∘
          e₁.symm := by
      funext x
      have hx₁ : e₁ (e₁.symm x) = x := e₁.apply_symm_apply x
      have hx₂ : e₂ (e₂.symm ((W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom x)) =
          (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom x :=
        e₂.apply_symm_apply _
      change (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom x =
        e₂ (e₂.symm ((W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom (e₁ (e₁.symm x))))
      rw [hx₁, hx₂]
    have hbijW : Function.Bijective
        (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom := by
      rw [hEq]
      exact e₂.bijective.comp (hbij.comp e₁.symm.bijective)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbijW
  · intro hiso
    have hbijW : Function.Bijective
        (W.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())).hom :=
      (ConcreteCategory.isIso_iff_bijective _).mp hiso
    exact e₂.symm.bijective.comp (hbijW.comp e₁.bijective)

/-- Wide subcategory `⊤` of `mod(Q₂)` (Table 1, row 1: `{3, 2/3, 2}`). -/
@[expose]
def fdQ2WideTop : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  ⊤

/-- Wide subcategory `add(2/3)` of `mod(Q₂)` (Table 1, row 2): representations whose arrow `2 → 3`
is an isomorphism. -/
@[expose]
def fdQ2WideProj :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  fun W ↦ IsIso (W.obj.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))

/-- Wide subcategory `add(3)` of `mod(Q₂)` (Table 1, row 3): representations vanishing at `2`. -/
@[expose]
def fdQ2WideTgt : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  fun W ↦ IsZero (W.obj.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2))

/-- Wide subcategory `add(2)` of `mod(Q₂)` (Table 1, row 4): representations vanishing at `3`. -/
@[expose]
def fdQ2WideSrc : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  fun W ↦ IsZero (W.obj.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2))

/-- Wide subcategory `0` of `mod(Q₂)` (Table 1, row 5): zero representations. -/
@[expose]
def fdQ2WideZero : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :=
  IsZero

@[simp]
theorem mem_fdQ2WideTop_iff
    (W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :
    fdQ2WideTop K W ↔ True := Iff.rfl

@[simp]
theorem mem_fdQ2WideProj_iff
    (W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :
    fdQ2WideProj K W ↔ IsIso (W.obj.map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) := Iff.rfl

@[simp]
theorem mem_fdQ2WideTgt_iff
    (W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :
    fdQ2WideTgt K W ↔ IsZero (W.obj.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)) :=
  Iff.rfl

@[simp]
theorem mem_fdQ2WideSrc_iff
    (W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :
    fdQ2WideSrc K W ↔ IsZero (W.obj.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)) :=
  Iff.rfl

@[simp]
theorem mem_fdQ2WideZero_iff
    (W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) :
    fdQ2WideZero K W ↔ IsZero W := Iff.rfl

instance instIsWeakSerreClassFdQ2WideTop : (fdQ2WideTop.{u} K).IsWeakSerreClass :=
  inferInstanceAs (⊤ : ObjectProperty _).IsWeakSerreClass

instance instIsWeakSerreClassFdQ2WideProj : (fdQ2WideProj.{u} K).IsWeakSerreClass := by
  have heq : fdQ2WideProj K =
      (twoTermOrthProp (q2ProjArrow K)).inverseImage
        (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2)) := by
    ext W
    exact (twoTermOrthProp_q2ProjArrow_iff K W.obj).symm
  have _ : (twoTermOrthProp (q2ProjArrow K)).IsWeakSerreClass :=
    isWeakSerreClass_twoTermOrthProp (q2ProjArrow K)
  rw [heq]
  infer_instance

private lemma isWeakSerreClass_eval_isZero (v : Paths Q2) :
    ObjectProperty.IsWeakSerreClass
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) := by
  let ev : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ⥤ ModuleCat.{u} K :=
    ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2) ⋙ (evaluation (Paths Q2) (ModuleCat.{u} K)).obj v
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) :=
    ⟨fun e hX ↦ hX.of_iso (ev.mapIso e).symm⟩
  have hzero : ObjectProperty.ContainsZero
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) :=
    ⟨0, isZero_zero _, ev.map_isZero (isZero_zero _)⟩
  have hker : ObjectProperty.IsClosedUnderKernels
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) :=
    { kernels_le := by
        rintro _ ⟨f, k, hk, hX, _⟩
        have hm : Mono k.ι := Fork.IsLimit.mono hk
        have _ : Mono (ev.map k.ι) := inferInstance
        exact hX.of_mono (ev.map k.ι) }
  have hcoker : ObjectProperty.IsClosedUnderCokernels
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) :=
    { cokernels_le := by
        rintro _ ⟨f, k, hk, _, hY⟩
        have he : Epi k.π := Cofork.IsColimit.epi hk
        have _ : Epi (ev.map k.π) := inferInstance
        exact hY.of_epi (ev.map k.π) }
  have hext : ObjectProperty.IsClosedUnderExtensions
      (fun W : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) ↦
        IsZero (W.obj.obj v)) :=
    ⟨fun {S} hS h₁ h₃ ↦ by
      have hS' : ((S.map (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2))).map
          ((evaluation (Paths Q2) (ModuleCat.{u} K)).obj v)).ShortExact :=
        (hS.map_of_exact _).map_of_exact _
      exact ObjectProperty.prop_X₂_of_shortExact
        (IsZero (C := ModuleCat.{u} K) : ObjectProperty (ModuleCat.{u} K)) hS' h₁ h₃⟩
  exact
    { toIsClosedUnderIsomorphisms := hiso, toContainsZero := hzero,
      toIsClosedUnderKernels := hker, toIsClosedUnderCokernels := hcoker,
      toIsClosedUnderExtensions := hext }

instance instIsWeakSerreClassFdQ2WideTgt : (fdQ2WideTgt.{u} K).IsWeakSerreClass :=
  isWeakSerreClass_eval_isZero K _root_.TauCeti.Quiver.Kronecker.src

instance instIsWeakSerreClassFdQ2WideSrc : (fdQ2WideSrc.{u} K).IsWeakSerreClass :=
  isWeakSerreClass_eval_isZero K _root_.TauCeti.Quiver.Kronecker.tgt

instance instIsWeakSerreClassFdQ2WideZero : (fdQ2WideZero.{u} K).IsWeakSerreClass :=
  inferInstanceAs (ObjectProperty.IsWeakSerreClass
    (IsZero (C := ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2))))

theorem fdQ2WideProj_fdQ2P23 : fdQ2WideProj K (fdQ2P23 K) := by
  rw [mem_fdQ2WideProj_iff, ConcreteCategory.isIso_iff_bijective]
  exact ⟨indecProjRep_map_arrowPath_injective (), indecProjRep_map_arrowPath_surjective ()⟩

theorem not_fdQ2WideProj_fdQ2STgt : ¬ fdQ2WideProj K (fdQ2STgt K) := by
  intro (hiso : IsIso ((q2STgt K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())))
  have hz : IsZero ((q2STgt K).obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)) :=
    isZero_simpleRep_obj (by decide)
  have hzt : IsZero ((q2STgt K).obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)) :=
    hz.of_iso (@asIso _ _ _ _ ((q2STgt K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      hiso).symm
  exact (indecomposable_q2STgt K).1
    (Functor.isZero _ fun v ↦ by cases v <;> [exact hz; exact hzt])

theorem not_fdQ2WideProj_fdQ2SSrc : ¬ fdQ2WideProj K (fdQ2SSrc K) := by
  intro (hiso : IsIso ((q2SSrc K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())))
  have hz : IsZero ((q2SSrc K).obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)) :=
    isZero_simpleRep_obj (by decide)
  have hzs : IsZero ((q2SSrc K).obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2)) :=
    hz.of_iso (@asIso _ _ _ _ ((q2SSrc K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
      hiso)
  exact (indecomposable_q2SSrc K).1
    (Functor.isZero _ fun v ↦ by cases v <;> [exact hzs; exact hz])

theorem fdQ2WideTgt_fdQ2STgt : fdQ2WideTgt K (fdQ2STgt K) :=
  isZero_simpleRep_obj (by decide)

theorem not_fdQ2WideTgt_fdQ2P23 : ¬ fdQ2WideTgt K (fdQ2P23 K) := fun hz ↦ by
  have hiso : IsIso ((q2P23 K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) :=
    fdQ2WideProj_fdQ2P23 K
  exact (not_isZero_indecProjRep (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src)
    (Functor.isZero _ fun v ↦ by
      cases v
      · exact hz
      · exact hz.of_iso (@asIso _ _ _ _
          ((q2P23 K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) hiso).symm)

theorem not_fdQ2WideTgt_fdQ2SSrc : ¬ fdQ2WideTgt K (fdQ2SSrc K) := fun hz ↦
  (indecomposable_q2SSrc K).1
    (Functor.isZero _ fun v ↦ by
      cases v
      · exact hz
      · exact isZero_simpleRep_obj (by decide))

theorem not_fdQ2WideSrc_fdQ2STgt : ¬ fdQ2WideSrc K (fdQ2STgt K) := fun hz ↦
  (indecomposable_q2STgt K).1
    (Functor.isZero _ fun v ↦ by
      cases v
      · exact isZero_simpleRep_obj (by decide)
      · exact hz)

theorem not_fdQ2WideSrc_fdQ2P23 : ¬ fdQ2WideSrc K (fdQ2P23 K) := fun hz ↦ by
  have hiso : IsIso ((q2P23 K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) :=
    fdQ2WideProj_fdQ2P23 K
  exact (not_isZero_indecProjRep (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src)
    (Functor.isZero _ fun v ↦ by
      cases v
      · exact hz.of_iso (@asIso _ _ _ _
          ((q2P23 K).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ())) hiso)
      · exact hz)

theorem fdQ2WideSrc_fdQ2SSrc : fdQ2WideSrc K (fdQ2SSrc K) :=
  isZero_simpleRep_obj (by decide)

theorem not_fdQ2WideZero_fdQ2Indec (i : Fin 3) : ¬ fdQ2WideZero K (fdQ2Indec K i) := by
  intro hz
  rw [mem_fdQ2WideZero_iff] at hz
  have hz' : IsZero (q2Indec K i) := by
    rw [← fdQ2Indec_obj K i]
    exact (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} K Q2)).map_isZero hz
  exact (indecomposable_q2Indec K i).1 hz'

end FiveWide

/-! ### 4. Krull–Schmidt Classification of Wide Subcategories of `mod(Q₂)` -/

section Classification

/-- Two wide subcategories of `mod(Q₂)` agreeing on the three indecomposables are equal. -/
theorem eq_of_mem_q2Indec_eq
    {𝒲₁ 𝒲₂ : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2))}
    [𝒲₁.IsWeakSerreClass] [𝒲₂.IsWeakSerreClass]
    (h : ∀ i : Fin 3, 𝒲₁ (fdQ2Indec K i) ↔ 𝒲₂ (fdQ2Indec K i)) :
    𝒲₁ = 𝒲₂ := by
  ext W
  obtain ⟨n, P, hPind, hPfd, ⟨e⟩⟩ :=
    TauCeti.QuiverRep.exists_indecomposable_iso_biproduct W.obj W.property
  let P' : Fin n → ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2) :=
    fun j ↦ ⟨P j, hPfd j⟩
  have hmem :
      ∀ (𝒲 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)))
        [𝒲.IsWeakSerreClass], 𝒲 W ↔ ∀ j : Fin n, 𝒲 (P' j) := by
    intro 𝒲 _
    constructor
    · intro hW j
      exact mem_of_ambient_biproduct (IsFinDim K Q2) 𝒲 P' ⟨W, hW, ⟨e⟩⟩ j
    · intro hP'
      exact mem_ambient_biproduct (IsFinDim K Q2) 𝒲 P' hP' W e
  rw [hmem 𝒲₁, hmem 𝒲₂]
  refine forall_congr' fun j ↦ ?_
  obtain ⟨i, ⟨eji⟩⟩ := exists_q2Indec_iso_of_indecomposable K (P j) (hPind j)
  have e' : P' j ≅ fdQ2Indec K i :=
    ObjectProperty.isoMk (IsFinDim K Q2) (eji.trans (eqToIso (fdQ2Indec_obj K i).symm))
  exact ⟨fun hp ↦ 𝒲₂.prop_of_iso e'.symm ((h i).mp (𝒲₁.prop_of_iso e' hp)),
    fun hp ↦ 𝒲₁.prop_of_iso e'.symm ((h i).mpr (𝒲₂.prop_of_iso e' hp))⟩

/-- Enumeration of the five wide subcategories of `mod(Q₂)`, ordered to match rows 1–5 of
Table 1 (`0 ↦ ⊤`, `1 ↦ add(2/3)`, `2 ↦ add(3)`, `3 ↦ add(2)`, `4 ↦ 0`). -/
@[expose]
def fdQ2WideRow :
    Fin 5 → WideSubcategory (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2))
  | 0 => ⟨fdQ2WideTop K, instIsWeakSerreClassFdQ2WideTop K⟩
  | 1 => ⟨fdQ2WideProj K, instIsWeakSerreClassFdQ2WideProj K⟩
  | 2 => ⟨fdQ2WideTgt K, instIsWeakSerreClassFdQ2WideTgt K⟩
  | 3 => ⟨fdQ2WideSrc K, instIsWeakSerreClassFdQ2WideSrc K⟩
  | 4 => ⟨fdQ2WideZero K, instIsWeakSerreClassFdQ2WideZero K⟩

/-- Every wide subcategory of `mod(Q₂)` equals one of the five canonical wide subcategories
`fdQ2WideRow K r`. -/
theorem exists_fdQ2WideRow_eq
    (𝒲 : WideSubcategory (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2))) :
    ∃ r : Fin 5, 𝒲 = fdQ2WideRow K r := by
  let _ : 𝒲.1.IsWeakSerreClass := 𝒲.2
  by_cases h1 : 𝒲.1 (fdQ2P23 K)
  · by_cases h0 : 𝒲.1 (fdQ2STgt K)
    · have h2 : 𝒲.1 (fdQ2SSrc K) := fdQ2SSrc_mem_of_stgt_p23 K 𝒲.1 h0 h1
      refine ⟨0, Subtype.ext (@eq_of_mem_q2Indec_eq K _ 𝒲.1 (fdQ2WideRow K 0).1
        𝒲.2 (fdQ2WideRow K 0).2 fun i ↦ ?_)⟩
      dsimp only [fdQ2WideRow]
      fin_cases i
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h1⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h2⟩
    · have h2 : ¬ 𝒲.1 (fdQ2SSrc K) := fun h2 ↦ h0 (fdQ2STgt_mem_of_p23_ssrc K 𝒲.1 h1 h2)
      refine ⟨1, Subtype.ext (@eq_of_mem_q2Indec_eq K _ 𝒲.1 (fdQ2WideRow K 1).1
        𝒲.2 (fdQ2WideRow K 1).2 fun i ↦ ?_)⟩
      dsimp only [fdQ2WideRow]
      fin_cases i
      · exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h (not_fdQ2WideProj_fdQ2STgt K)⟩
      · exact ⟨fun _ ↦ fdQ2WideProj_fdQ2P23 K, fun _ ↦ h1⟩
      · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h (not_fdQ2WideProj_fdQ2SSrc K)⟩
  · by_cases h0 : 𝒲.1 (fdQ2STgt K)
    · have h2 : ¬ 𝒲.1 (fdQ2SSrc K) := fun h2 ↦ h1 (fdQ2P23_mem_of_stgt_ssrc K 𝒲.1 h0 h2)
      refine ⟨2, Subtype.ext (@eq_of_mem_q2Indec_eq K _ 𝒲.1 (fdQ2WideRow K 2).1
        𝒲.2 (fdQ2WideRow K 2).2 fun i ↦ ?_)⟩
      dsimp only [fdQ2WideRow]
      fin_cases i
      · exact ⟨fun _ ↦ fdQ2WideTgt_fdQ2STgt K, fun _ ↦ h0⟩
      · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (not_fdQ2WideTgt_fdQ2P23 K)⟩
      · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h (not_fdQ2WideTgt_fdQ2SSrc K)⟩
    · by_cases h2 : 𝒲.1 (fdQ2SSrc K)
      · refine ⟨3, Subtype.ext (@eq_of_mem_q2Indec_eq K _ 𝒲.1 (fdQ2WideRow K 3).1
          𝒲.2 (fdQ2WideRow K 3).2 fun i ↦ ?_)⟩
        dsimp only [fdQ2WideRow]
        fin_cases i
        · exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h (not_fdQ2WideSrc_fdQ2STgt K)⟩
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (not_fdQ2WideSrc_fdQ2P23 K)⟩
        · exact ⟨fun _ ↦ fdQ2WideSrc_fdQ2SSrc K, fun _ ↦ h2⟩
      · refine ⟨4, Subtype.ext (@eq_of_mem_q2Indec_eq K _ 𝒲.1 (fdQ2WideRow K 4).1
          𝒲.2 (fdQ2WideRow K 4).2 fun i ↦ ?_)⟩
        dsimp only [fdQ2WideRow]
        fin_cases i
        · exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h (not_fdQ2WideZero_fdQ2Indec K 0)⟩
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (not_fdQ2WideZero_fdQ2Indec K 1)⟩
        · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h (not_fdQ2WideZero_fdQ2Indec K 2)⟩

/-- Index classifier sending each wide subcategory of `mod(Q₂)` to its row index in `Fin 5`. -/
@[expose]
noncomputable def q2WideClassify
    (𝒲 : WideSubcategory (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2))) : Fin 5 :=
  by
    classical
    exact if 𝒲.1 (fdQ2P23 K) then (if 𝒲.1 (fdQ2STgt K) then 0 else 1)
      else (if 𝒲.1 (fdQ2STgt K) then 2 else if 𝒲.1 (fdQ2SSrc K) then 3 else 4)

/-- Evaluating `q2WideClassify` on the canonical five wide subcategories `fdQ2WideRow`. -/
theorem q2WideClassify_fdQ2WideRow (r : Fin 5) :
    q2WideClassify K (fdQ2WideRow K r) = r := by
  classical
  have h0 : ¬ fdQ2WideZero K (fdQ2STgt K) := not_fdQ2WideZero_fdQ2Indec K 0
  have h1 : ¬ fdQ2WideZero K (fdQ2P23 K) := not_fdQ2WideZero_fdQ2Indec K 1
  have h2 : ¬ fdQ2WideZero K (fdQ2SSrc K) := not_fdQ2WideZero_fdQ2Indec K 2
  fin_cases r <;> dsimp only [q2WideClassify, fdQ2WideRow]
  · split_ifs <;> first | rfl | exact absurd trivial ‹_›
  · split_ifs <;> first
      | rfl
      | exact absurd ‹_› (not_fdQ2WideProj_fdQ2STgt K)
      | exact absurd (fdQ2WideProj_fdQ2P23 K) ‹_›
  · split_ifs <;> first
      | rfl
      | exact absurd ‹_› (not_fdQ2WideTgt_fdQ2P23 K)
      | exact absurd (fdQ2WideTgt_fdQ2STgt K) ‹_›
  · split_ifs <;> first
      | rfl
      | exact absurd ‹_› (not_fdQ2WideSrc_fdQ2P23 K)
      | exact absurd ‹_› (not_fdQ2WideSrc_fdQ2STgt K)
      | exact absurd (fdQ2WideSrc_fdQ2SSrc K) ‹_›
  · split_ifs; rfl

/-- Classification equivalence: `mod(Q₂)` has exactly five wide subcategories. -/
@[expose]
noncomputable def q2WideEquivFin5 :
    WideSubcategory (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q2)) ≃ Fin 5 where
  toFun := q2WideClassify K
  invFun := fdQ2WideRow K
  left_inv 𝒲 := by
    obtain ⟨r, rfl⟩ := exists_fdQ2WideRow_eq K 𝒲
    exact congrArg (fdQ2WideRow K) (q2WideClassify_fdQ2WideRow K r)
  right_inv := q2WideClassify_fdQ2WideRow K

@[simp]
theorem q2WideEquivFin5_symm_apply (r : Fin 5) :
    (q2WideEquivFin5 K).symm r = fdQ2WideRow K r := rfl

end Classification

end Papers.arxiv_1801_04410
