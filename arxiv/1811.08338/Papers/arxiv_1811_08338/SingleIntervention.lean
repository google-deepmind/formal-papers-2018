module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v1),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.Surgery
public import Papers.arxiv_1811_08338.CombDisintegration

/-!
# General Single-Intervention Identifiability and Semi-Markovian Models (`arXiv:1811.08338v1`, §8)

Formalization of Section 8 of *Causal Inference by String Diagram Surgery* (`arXiv:1811.08338v1`),
establishing the general single-intervention comb-disintegration theorem (Theorem 8.1) and comparing
it with Tian–Pearl's confounding-path criterion on semi-Markovian models, under standard Lean
axioms.

## Main declarations

- `cduSynXCore`, `cduSynXDiagram`, `synXDiagram`, `synXCutDiagram`, `avoidsCoupon_synXDiagram`,
  `avoidsCoupon_synXCutDiagram`, `synCut_map_synXDiagram`: syntactic single-intervention form
  Eq. (15) (`figures/syn-x.tikz`) and its transformation under `synCut G X`.
- `semXComb`, `semXComb_val`, `isCombTwo_semXComb`, `cutCombAX`, `cutCombAX_val`,
  `isCombTwo_cutCombAX`, `cutCombAX_semXComb`, `cduSynXCore_eq_combComposeB`: semantic `2`-comb
  factorisation (`figures/sem-x.tikz`, `figures/sem-x-cut.tikz`).
- `fullSupport_assoc_inv`, `semXSurgicalState`, `cut_toCDUFunctor_map_synXDiagram`,
  `thm_single_intervention_bn`, `thm_single_intervention_identifiable`,
  `thm_single_intervention`: Theorem 8.1 (`causal-strings.tex:1259-1275`) for concrete Bayesian
  networks and general CDU functors in `BN G`.
- `posSharpDAG`, `thm_single_intervention_requires_positivity`: sharpness witness showing that
  dropping `FinStoch.FullSupport` breaks interventional identifiability on `X → B`.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 8, Theorem 8.1 and Eq. (15) (`lines 1251-1276`, `figures/syn-x.tikz`,
  `figures/sem-x.tikz`, `figures/sem-x-cut.tikz`); see `SemiMarkovian.lean` for `lines 1277-1307`.

## Formalization notes

The positivity hypothesis `FinStoch.FullSupport` used by `2`-comb disintegration (Theorem 6.3) is
made explicit in Theorem 8.1 and shown sharp by `thm_single_intervention_requires_positivity`; see
`README.md` (`## Formalization Notes`) and `SemiMarkovian.lean` for Section 8 notes.
-/

public section

universe u w u' v'

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. General Single-Intervention String Diagrams and Theorem 8.1 -/

section SyntacticForm

/-- Core single-intervention string diagram in an arbitrary copy-discard category `M` with target
regrouped as `(A ⊗ OX) ⊗ B ⊗ C`. -/
@[expose] def cduSynXCore {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] {A P D OX B C : M}
    (f₁ : 𝟙_ M ⟶ A ⊗ P ⊗ D) (x : P ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    𝟙_ M ⟶ (A ⊗ OX) ⊗ B ⊗ C :=
  f₁ ≫ (A ◁ (x ▷ D)) ≫ (α_ A OX D).inv ≫ (Δ[A ⊗ OX] ▷ D) ≫
    (α_ (A ⊗ OX) (A ⊗ OX) D).hom ≫
    ((A ⊗ OX) ◁ (((g ≫ Δ[B]) ▷ D) ≫ (α_ B B D).hom ≫ (B ◁ f₂)))

/-- General single-intervention string diagram Eq. (15) in any copy-discard category `M`,
parameterized by an arbitrary channel `x : P ⟶ OX` and outputting `A ⊗ OX ⊗ B ⊗ C`. -/
@[expose] def cduSynXDiagram {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] {A P D OX B C : M}
    (f₁ : 𝟙_ M ⟶ A ⊗ P ⊗ D) (x : P ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    𝟙_ M ⟶ A ⊗ OX ⊗ B ⊗ C :=
  cduSynXCore f₁ x g f₂ ≫ (α_ A OX (B ⊗ C)).hom

/-- Definitional unfolding of `cduSynXDiagram`. -/
theorem cduSynXDiagram_def {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] {A P D OX B C : M}
    (f₁ : 𝟙_ M ⟶ A ⊗ P ⊗ D) (x : P ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    cduSynXDiagram f₁ x g f₂ = cduSynXCore f₁ x g f₂ ≫ (α_ A OX (B ⊗ C)).hom := rfl

/-- Syntactic form Eq. (15) (`figures/syn-x.tikz`) for an intervention at vertex `X` of `G`,
inserting `couponEval G X` between `f₁`, `g`, and `f₂`. -/
@[expose] def synXDiagram {V : Type u} (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D)
    (g : A ⊗ synOf G X ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    𝟙_ (Syn G) ⟶ A ⊗ synOf G X ⊗ B ⊗ C :=
  cduSynXDiagram f₁ (couponEval G X) g f₂

/-- Unfolding formula for `synXDiagram`. -/
theorem synXDiagram_def {V : Type u} (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D)
    (g : A ⊗ synOf G X ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    synXDiagram G X f₁ g f₂ = cduSynXDiagram f₁ (couponEval G X) g f₂ := rfl

/-- Post-cut syntactic diagram corresponding to `(synCut G X).map (synXDiagram G X f₁ g f₂)`,
replacing `couponEval G X` by `ε[wordEval (synOf G) (G.parents X)] ≫ uniform (synOf G X)`. -/
@[expose] def synXCutDiagram {V : Type u} (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D)
    (g : A ⊗ synOf G X ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    𝟙_ (Syn G) ⟶ A ⊗ synOf G X ⊗ B ⊗ C :=
  cduSynXDiagram f₁
    (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) g f₂

/-- Unfolding formula for `synXCutDiagram`. -/
theorem synXCutDiagram_def {V : Type u} (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D)
    (g : A ⊗ synOf G X ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    synXCutDiagram G X f₁ g f₂ =
      cduSynXDiagram f₁
        (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) g f₂ := rfl

private lemma comul_tensor_eq_cdu {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] (X Y : M) :
    (@ComonObj.comul M _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y)) =
      @ComonObj.comul M _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) :=
  (Comon.tensorObj_comul X Y).trans (CopyDiscardCategory.copy_tensor X Y).symm

private lemma avoidsCoupon_comul_tensor {V : Type u} (G : OrderedDAG V)
    (P : (dagSig G).Coupon → Prop) (X Y : Syn G) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P Δ[X ⊗ Y] := by
  rw [comul_tensor_eq_cdu X Y]
  exact FreeCDU.avoidsCoupon_comul P (X ⊗ Y)

private def cduSynXTail {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] {A D OX B C : M} (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    A ⊗ OX ⊗ D ⟶ A ⊗ OX ⊗ B ⊗ C :=
  (α_ A OX D).inv ≫ (Δ[A ⊗ OX] ▷ D) ≫ (α_ (A ⊗ OX) (A ⊗ OX) D).hom ≫
    ((A ⊗ OX) ◁ (((g ≫ Δ[B]) ▷ D) ≫ (α_ B B D).hom ≫ (B ◁ f₂))) ≫
    (α_ A OX (B ⊗ C)).hom

private lemma cduSynXDiagram_eq_tail {M : Type u'} [Category.{v'} M] [MonoidalCategory.{v'} M]
    [CopyDiscardCategory.{v'} M] {A P D OX B C : M}
    (f₁ : 𝟙_ M ⟶ A ⊗ P ⊗ D) (x : P ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    cduSynXDiagram f₁ x g f₂ = f₁ ≫ (A ◁ (x ▷ D)) ≫ cduSynXTail g f₂ := by
  simp only [cduSynXDiagram, cduSynXCore, cduSynXTail, Category.assoc]

private lemma avoidsCoupon_cduSynXTail {V : Type u} (G : OrderedDAG V)
    (P : (dagSig G).Coupon → Prop) {A D OX B C : Syn G}
    {g : A ⊗ OX ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) P g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) P f₂) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P (cduSynXTail g f₂) := by
  dsimp only [cduSynXTail]
  exact FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_inv P A OX D)
    (FreeCDU.avoidsCoupon_comp
      (FreeCDU.avoidsCoupon_whiskerRight D (avoidsCoupon_comul_tensor G P A OX))
      (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_hom P (A ⊗ OX) (A ⊗ OX) D)
        (FreeCDU.avoidsCoupon_comp
          (FreeCDU.avoidsCoupon_whiskerLeft (A ⊗ OX)
            (FreeCDU.avoidsCoupon_comp
              (FreeCDU.avoidsCoupon_whiskerRight D
                (FreeCDU.avoidsCoupon_comp hg (FreeCDU.avoidsCoupon_comul P B)))
              (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_hom P B B D)
                (FreeCDU.avoidsCoupon_whiskerLeft B hf₂))))
          (FreeCDU.avoidsCoupon_α_hom P A OX (B ⊗ C)))))

private lemma avoidsCoupon_cduSynXCore {V : Type u} (G : OrderedDAG V)
    (P : (dagSig G).Coupon → Prop) {A Q D OX B C : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ Q ⊗ D} {x : Q ⟶ OX} {g : A ⊗ OX ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) P f₁)
    (hx : FreeCDU.AvoidsCoupon (S := dagSig G) P x)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) P g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) P f₂) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P (cduSynXCore f₁ x g f₂) := by
  dsimp only [cduSynXCore]
  exact FreeCDU.avoidsCoupon_comp hf₁
    (FreeCDU.avoidsCoupon_comp
      (FreeCDU.avoidsCoupon_whiskerLeft A (FreeCDU.avoidsCoupon_whiskerRight D hx))
      (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_inv P A OX D)
        (FreeCDU.avoidsCoupon_comp
          (FreeCDU.avoidsCoupon_whiskerRight D (avoidsCoupon_comul_tensor G P A OX))
          (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_hom P (A ⊗ OX) (A ⊗ OX) D)
            (FreeCDU.avoidsCoupon_whiskerLeft (A ⊗ OX)
              (FreeCDU.avoidsCoupon_comp
                (FreeCDU.avoidsCoupon_whiskerRight D
                  (FreeCDU.avoidsCoupon_comp hg (FreeCDU.avoidsCoupon_comul P B)))
                (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_hom P B B D)
                  (FreeCDU.avoidsCoupon_whiskerLeft B hf₂))))))))

/-- Coupon-avoidance preservation for `synXDiagram`: if `f₁, g, f₂` avoid coupons failing `P` and
`P X` holds, then `synXDiagram G X f₁ g f₂` avoids them too. -/
theorem avoidsCoupon_synXDiagram {V : Type u} (G : OrderedDAG V) (X : V)
    {P : V → Prop} {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) P f₁) (hX : P X)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) P g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) P f₂) :
    FreeCDU.AvoidsCoupon (S := dagSig G) P (synXDiagram G X f₁ g f₂) :=
  FreeCDU.avoidsCoupon_comp
    (avoidsCoupon_cduSynXCore G P hf₁ (avoidsCoupon_couponEval G hX) hg hf₂)
    (FreeCDU.avoidsCoupon_α_hom P A (synOf G X) (B ⊗ C))

/-- The cut diagram `synXCutDiagram G X f₁ g f₂` avoids coupon `X` whenever `f₁, g, f₂` do. -/
theorem avoidsCoupon_synXCutDiagram {V : Type u} (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂) :
    FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) (synXCutDiagram G X f₁ g f₂) :=
  FreeCDU.avoidsCoupon_comp
    (avoidsCoupon_cduSynXCore G (· ≠ X) hf₁
      (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_counit _ _)
        (FreeCDU.avoidsCoupon_uniform _ _)) hg hf₂)
    (FreeCDU.avoidsCoupon_α_hom (· ≠ X) A (synOf G X) (B ⊗ C))

private lemma cancel_eqToHom_sandwich {C : Type*} [Category C] [MonoidalCategory C]
    {I' I A' A P' P Q' Q D' D T' T : C}
    (hI : I' = I) (hA : A' = A) (hP : P' = P) (hQ : Q' = Q) (hD : D' = D) (hT : T' = T)
    (hAPD : A' ⊗ P' ⊗ D' = A ⊗ P ⊗ D) (hAQD : A' ⊗ Q' ⊗ D' = A ⊗ Q ⊗ D)
    {m₁ : I' ⟶ A' ⊗ P' ⊗ D'} {f₁ : I ⟶ A ⊗ P ⊗ D}
    {m₂ : A' ⊗ P' ⊗ D' ⟶ A' ⊗ Q' ⊗ D'} {x' : P ⟶ Q}
    {m₃ : A' ⊗ Q' ⊗ D' ⟶ T'} {tail : A ⊗ Q ⊗ D ⟶ T}
    (hm₁ : m₁ ≫ eqToHom hAPD = eqToHom hI ≫ f₁)
    (hm₂ : m₂ = A' ◁ ((eqToHom hP ≫ x' ≫ eqToHom hQ.symm) ▷ D'))
    (hm₃ : m₃ ≫ eqToHom hT = eqToHom hAQD ≫ tail) :
    (m₁ ≫ m₂ ≫ m₃) ≫ eqToHom hT = eqToHom hI ≫ (f₁ ≫ (A ◁ (x' ▷ D)) ≫ tail) := by
  subst hI hA hP hQ hD hT
  have hm₁' : m₁ = f₁ := by simpa using hm₁
  have hm₂' : m₂ = A' ◁ (x' ▷ D') := by simpa using hm₂
  have hm₃' : m₃ = tail := by simpa using hm₃
  subst hm₁' hm₂' hm₃'
  simp

/-- Action of `synCut G X` on `synXDiagram G X f₁ g f₂` when `f₁, g, f₂` avoid coupon `X`:
replaces `couponEval G X` with discarding `X`'s parents and preparing `uniform (synOf G X)`,
yielding `synXCutDiagram G X f₁ g f₂` up to boundary object-equality transport. -/
theorem synCut_map_synXDiagram {V : Type u} [DecidableEq V] (G : OrderedDAG V) (X : V)
    {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂) :
    (synCut G X).map (synXDiagram G X f₁ g f₂) ≫
        eqToHom (synCut_obj G X (A ⊗ synOf G X ⊗ B ⊗ C)) =
      synXCutDiagram G X f₁ g f₂ := by
  have hm₁ := synCut_map_eq_of_avoids G X hf₁
  have hm₂ : (synCut G X).map (A ◁ (couponEval G X ▷ D)) =
      (synCut G X).obj A ◁
        ((eqToHom (synCut_obj G X (wordEval (synOf G) (G.parents X))) ≫
          (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) ≫
          eqToHom (synCut_obj G X (synOf G X)).symm) ▷ (synCut G X).obj D) := by
    refine (synCut_map_whiskerLeft G X A _).trans ?_
    refine congrArg ((synCut G X).obj A ◁ ·) ((synCut_map_whiskerRight G X _ D).trans ?_)
    exact congrArg (· ▷ (synCut G X).obj D)
      ((synCut_map_couponEval_self G X).trans (by simp only [Category.assoc]))
  have hm₃ := synCut_map_eq_of_avoids G X (avoidsCoupon_cduSynXTail G (· ≠ X) hg hf₂)
  have hmap : (synCut G X).map (synXDiagram G X f₁ g f₂) =
      (synCut G X).map f₁ ≫ (synCut G X).map (A ◁ (couponEval G X ▷ D)) ≫
        (synCut G X).map (cduSynXTail g f₂) := by
    rw [synXDiagram_def, cduSynXDiagram_eq_tail, Functor.map_comp, Functor.map_comp]
  have hsand := cancel_eqToHom_sandwich
    (synCut_obj G X (𝟙_ (Syn G))) (synCut_obj G X A)
    (synCut_obj G X (wordEval (synOf G) (G.parents X)))
    (synCut_obj G X (synOf G X)) (synCut_obj G X D)
    (synCut_obj G X (A ⊗ synOf G X ⊗ B ⊗ C))
    (synCut_obj G X (A ⊗ wordEval (synOf G) (G.parents X) ⊗ D))
    (synCut_obj G X (A ⊗ synOf G X ⊗ D)) hm₁ hm₂ hm₃
  refine (congrArg (· ≫ _) hmap).trans (hsand.trans ?_)
  have hunit : eqToHom (synCut_obj G X (𝟙_ (Syn G))) = 𝟙 (𝟙_ (Syn G)) := eqToHom_refl _ _
  refine (congrArg (· ≫ _) hunit).trans ((Category.id_comp _).trans ?_)
  rw [synXCutDiagram_def, cduSynXDiagram_eq_tail]

end SyntacticForm

/-! ### 2. Semantic `2`-Combs and Single-Intervention Identifiability in `FinStoch` -/

section SemanticSingleIntervention

private lemma comp_tensor_val {W X Y Z : FinStoch.{w}}
    (f : W ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ Z) (z : Z) (w : W) :
    (f ≫ g).toMat.val z w = ∑ x : X, ∑ y : Y, g.toMat.val z (x, y) * f.toMat.val (x, y) w :=
  (FinStoch.comp_val f g z w).trans (Fintype.sum_prod_type _)

private lemma whiskerLeft_val_self {A X Y : FinStoch.{w}}
    (f : X ⟶ Y) (a₀ : A) (y : Y) (x : X) :
    (A ◁ f).toMat.val (a₀, y) (a₀, x) = f.toMat.val y x := by
  rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
  simp

private lemma leftUnitor_inv_comp_val {B Z : FinStoch.{w}}
    (m : 𝟙_ FinStoch.{w} ⊗ B ⟶ Z) (z : Z) (b₀ : B) :
    ((λ_ B).inv ≫ m).toMat.val z b₀ = m.toMat.val z (PUnit.unit, b₀) := by
  rw [comp_tensor_val, Fintype.sum_unique,
    Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit]
  have hlu : ∀ b' : B,
      ((λ_ B).inv).toMat.val (PUnit.unit, b') b₀ = if b₀ = b' then 1 else 0 := fun b' ↦ by
    change ((λ_ B.toMatNNRealObj).inv).val (PUnit.unit, b') b₀ = _
    rw [MatNNReal.leftUnitor_inv_val]
  simp_rw [hlu, mul_ite, mul_one, mul_zero]
  simp

/-- Semantic `2`-comb `FB ⟶ (FA ⊗ FOX) ⊗ FC` (`figures/sem-x.tikz`) formed by wiring the outer
boxes `sf₁`, `sx`, and `sf₂` around the middle `FB`-slot. -/
@[expose] noncomputable def semXComb {FA FP FD FOX FB FC : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX) (sf₂ : FB ⊗ FD ⟶ FC) :
    FB ⟶ (FA ⊗ FOX) ⊗ FC :=
  (λ_ FB).inv ≫ ((sf₁ ≫ (FA ◁ (sx ▷ FD)) ≫ (α_ FA FOX FD).inv) ⊗ₘ 𝟙 FB) ≫
    (α_ (FA ⊗ FOX) FD FB).hom ≫ ((FA ⊗ FOX) ◁ ((β_ FD FB).hom ≫ sf₂))

private lemma semXPre_val {FA FP FD FOX : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX)
    (a₀ : FA) (x₀ : FOX) (d₀ : FD) (u : ↥(𝟙_ FinStoch.{w})) :
    (sf₁ ≫ (FA ◁ (sx ▷ FD)) ≫ (α_ FA FOX FD).inv).toMat.val ((a₀, x₀), d₀) u =
      ∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) u * sx.toMat.val x₀ p₀ := by
  rw [← Category.assoc, finStoch_associator_inv_eq_ofEquiv, FinStoch.comp_toMat,
    FinStoch.ofEquiv_toMat, MatNNReal.comp_ofEquiv_val]
  change (sf₁ ≫ (FA ◁ (sx ▷ FD))).toMat.val (a₀, (x₀, d₀)) u = _
  rw [comp_tensor_val]
  have hinner : ∀ a₁ : FA,
      ∑ pd : ↥(FP ⊗ FD), (FA ◁ (sx ▷ FD)).toMat.val (a₀, (x₀, d₀)) (a₁, pd) *
          sf₁.toMat.val (a₁, pd) u =
        if a₁ = a₀ then ∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) u * sx.toMat.val x₀ p₀ else 0 :=
    fun a₁ ↦ by
      refine (Fintype.sum_prod_type _).trans ?_
      by_cases ha : a₁ = a₀
      · subst ha; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        have hd : ∀ d₁ : FD,
            (FA ◁ (sx ▷ FD)).toMat.val (a₁, (x₀, d₀)) (a₁, (p₀, d₁)) *
                sf₁.toMat.val (a₁, (p₀, d₁)) u =
              if d₁ = d₀ then sf₁.toMat.val (a₁, (p₀, d₀)) u * sx.toMat.val x₀ p₀ else 0 :=
          fun d₁ ↦ by
            rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val,
              FinStoch.whiskerRight_toMat, MatNNReal.whiskerRight_val]
            by_cases hd' : d₁ = d₀
            · subst hd'; simp [mul_comm]
            · simp [hd', Ne.symm hd']
        simp_rw [hd]; simp
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun p₀ _ ↦ Finset.sum_eq_zero fun d₁ _ ↦ ?_
        rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
        simp [Ne.symm ha]
  simp_rw [hinner]
  simp

/-- Entrywise formula for the semantic `2`-comb `semXComb sf₁ sx sf₂`. -/
@[simp] theorem semXComb_val {FA FP FD FOX FB FC : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX) (sf₂ : FB ⊗ FD ⟶ FC)
    (a₀ : FA) (x₀ : FOX) (c₀ : FC) (b₀ : FB) :
    (semXComb sf₁ sx sf₂).toMat.val ((a₀, x₀), c₀) b₀ =
      ∑ d₀ : FD,
        (∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) PUnit.unit * sx.toMat.val x₀ p₀) *
          sf₂.toMat.val c₀ (b₀, d₀) := by
  let q : 𝟙_ FinStoch.{w} ⟶ (FA ⊗ FOX) ⊗ FD := sf₁ ≫ (FA ◁ (sx ▷ FD)) ≫ (α_ FA FOX FD).inv
  let r : FD ⊗ FB ⟶ FC := (β_ FD FB).hom ≫ sf₂
  have hr : ∀ d₁ : FD, ∀ b₁ : FB, r.toMat.val c₀ (d₁, b₁) = sf₂.toMat.val c₀ (b₁, d₁) :=
    fun d₁ b₁ ↦ by
      dsimp only [r]
      rw [finStoch_braiding_hom_eq_ofEquiv, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat,
        MatNNReal.ofEquiv_comp_val]
      rfl
  change ((λ_ FB).inv ≫ (q ⊗ₘ 𝟙 FB) ≫ (α_ (FA ⊗ FOX) FD FB).hom ≫
      ((FA ⊗ FOX) ◁ r)).toMat.val ((a₀, x₀), c₀) b₀ = _
  rw [leftUnitor_inv_comp_val, ← Category.assoc (q ⊗ₘ 𝟙 FB), comp_tensor_val]
  have hinner : ∀ ax₁ : ↥(FA ⊗ FOX),
      ∑ db : ↥(FD ⊗ FB), ((FA ⊗ FOX) ◁ r).toMat.val ((a₀, x₀), c₀) (ax₁, db) *
          ((q ⊗ₘ 𝟙 FB) ≫ (α_ (FA ⊗ FOX) FD FB).hom).toMat.val (ax₁, db) (PUnit.unit, b₀) =
        if ax₁ = (a₀, x₀) then
          ∑ d₀ : FD, q.toMat.val ((a₀, x₀), d₀) PUnit.unit * sf₂.toMat.val c₀ (b₀, d₀)
        else 0 := fun ax₁ ↦ by
    refine (Fintype.sum_prod_type _).trans ?_
    by_cases hax : ax₁ = (a₀, x₀)
    · subst hax; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      have hb : ∀ b₁ : FB,
          ((FA ⊗ FOX) ◁ r).toMat.val ((a₀, x₀), c₀) ((a₀, x₀), (d₀, b₁)) *
              ((q ⊗ₘ 𝟙 FB) ≫ (α_ (FA ⊗ FOX) FD FB).hom).toMat.val
                ((a₀, x₀), (d₀, b₁)) (PUnit.unit, b₀) =
            if b₁ = b₀ then q.toMat.val ((a₀, x₀), d₀) PUnit.unit * sf₂.toMat.val c₀ (b₀, d₀)
            else 0 := fun b₁ ↦ by
        rw [whiskerLeft_val_self, hr, finStoch_associator_hom_eq_ofEquiv, FinStoch.comp_toMat,
          FinStoch.ofEquiv_toMat, MatNNReal.comp_ofEquiv_val]
        change sf₂.toMat.val c₀ (b₁, d₀) *
            (q ⊗ₘ 𝟙 FB).toMat.val (((a₀, x₀), d₀), b₁) (PUnit.unit, b₀) = _
        rw [FinStoch.tensorHom_toMat, MatNNReal.tensorHom_val, FinStoch.id_val]
        by_cases hb' : b₁ = b₀
        · subst hb'; simp [mul_comm]
        · simp [hb']
      simp_rw [hb]; simp
    · simp only [hax, ↓reduceIte]
      refine Finset.sum_eq_zero fun d₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
      rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
      simp [Ne.symm hax]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  rw [semXPre_val]

/-- Every `semXComb sf₁ sx sf₂` is a `2`-comb (`IsCombTwo`). -/
theorem isCombTwo_semXComb {FA FP FD FOX FB FC : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX) (sf₂ : FB ⊗ FD ⟶ FC) :
    IsCombTwo (semXComb sf₁ sx sf₂) := by
  let q : 𝟙_ FinStoch.{w} ⟶ (FA ⊗ FOX) ⊗ FD := sf₁ ≫ (FA ◁ (sx ▷ FD)) ≫ (α_ FA FOX FD).inv
  rw [isCombTwo_iff]
  refine ⟨FinStoch.marginalFst q, fun ⟨a₀, x₀⟩ b₀ ↦ ?_⟩
  simp_rw [semXComb_val]
  rw [Finset.sum_comm, FinStoch.marginalFst_val]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  rw [← Finset.mul_sum, sf₂.colSum_eq_one (b₀, d₀), mul_one, semXPre_val]

private lemma copy_route_val {AX FD FB FC : FinStoch.{w}}
    (sg : AX ⟶ FB) (sf₂ : FB ⊗ FD ⟶ FC)
    (b₀ : FB) (c₀ : FC) (ax₀ : AX) (d₀ : FD) :
    (((sg ≫ Δ[FB]) ▷ FD) ≫ (α_ FB FB FD).hom ≫ (FB ◁ sf₂)).toMat.val (b₀, c₀) (ax₀, d₀) =
      sg.toMat.val b₀ ax₀ * sf₂.toMat.val c₀ (b₀, d₀) := by
  let m : AX ⊗ FD ⟶ FB ⊗ FB ⊗ FD := ((sg ≫ Δ[FB]) ▷ FD) ≫ (α_ FB FB FD).hom
  have hm : ∀ (b₁ b₂ : FB) (d₁ : FD),
      m.toMat.val (b₁, (b₂, d₁)) (ax₀, d₀) =
        if d₁ = d₀ ∧ b₁ = b₂ then sg.toMat.val b₁ ax₀ else 0 := fun b₁ b₂ d₁ ↦ by
    dsimp only [m]
    rw [finStoch_associator_hom_eq_ofEquiv, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat,
      MatNNReal.comp_ofEquiv_val]
    change ((sg ≫ Δ[FB]) ▷ FD).toMat.val ((b₁, b₂), d₁) (ax₀, d₀) = _
    rw [FinStoch.whiskerRight_toMat, MatNNReal.whiskerRight_val, FinStoch.comp_val]
    have hcopy : ∀ b' : FB,
        (Δ[FB]).toMat.val (b₁, b₂) b' * sg.toMat.val b' ax₀ =
          if b' = b₁ ∧ b₁ = b₂ then sg.toMat.val b₁ ax₀ else 0 := fun b' ↦ by
      rw [FinStoch.comul_toMat, MatNNReal.comul_val]
      by_cases hb1 : b₁ = b' <;> by_cases hb2 : b₂ = b'
      · subst hb1 hb2; simp
      · subst hb1; simp [Ne.symm hb2]
      · simp [Ne.symm hb1]
      · simp [Ne.symm hb1]
    simp_rw [hcopy]
    by_cases hd : d₀ = d₁ <;> by_cases hb : b₁ = b₂
    · subst hd hb; simp
    · subst hd; simp [hb]
    · simp [Ne.symm hd]
    · simp [Ne.symm hd]
  have hassoc : (((sg ≫ Δ[FB]) ▷ FD) ≫ (α_ FB FB FD).hom ≫ (FB ◁ sf₂)) = m ≫ (FB ◁ sf₂) := by
    dsimp only [m]; rw [Category.assoc]
  rw [hassoc, comp_tensor_val]
  have hinner : ∀ b₁ : FB,
      ∑ bd : ↥(FB ⊗ FD), (FB ◁ sf₂).toMat.val (b₀, c₀) (b₁, bd) *
          m.toMat.val (b₁, bd) (ax₀, d₀) =
        if b₁ = b₀ then sg.toMat.val b₀ ax₀ * sf₂.toMat.val c₀ (b₀, d₀) else 0 := fun b₁ ↦ by
    refine (Fintype.sum_prod_type _).trans ?_
    by_cases hb1 : b₁ = b₀
    · subst hb1; simp only [↓reduceIte]
      have hterm : ∀ b₂ : FB,
          ∑ d₁ : FD, (FB ◁ sf₂).toMat.val (b₁, c₀) (b₁, (b₂, d₁)) *
              m.toMat.val (b₁, (b₂, d₁)) (ax₀, d₀) =
            if b₂ = b₁ then sg.toMat.val b₁ ax₀ * sf₂.toMat.val c₀ (b₁, d₀) else 0 := fun b₂ ↦ by
        by_cases hb2 : b₂ = b₁
        · subst hb2; simp only [↓reduceIte]
          have hd' : ∀ d₁ : FD,
              (FB ◁ sf₂).toMat.val (b₂, c₀) (b₂, (b₂, d₁)) *
                  m.toMat.val (b₂, (b₂, d₁)) (ax₀, d₀) =
                if d₁ = d₀ then sg.toMat.val b₂ ax₀ * sf₂.toMat.val c₀ (b₂, d₀) else 0 :=
            fun d₁ ↦ by
              rw [whiskerLeft_val_self, hm]
              by_cases hd1 : d₁ = d₀
              · subst hd1; simp [mul_comm]
              · simp [hd1]
          simp_rw [hd']; simp
        · simp only [hb2, ↓reduceIte]
          refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
          rw [hm]; simp [Ne.symm hb2]
      simp_rw [hterm]; simp
    · simp only [hb1, ↓reduceIte]
      refine Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun d₁ _ ↦ ?_
      rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
      simp [Ne.symm hb1]
  simp_rw [hinner]
  simp

/-- In `FinStoch`, `cduSynXCore sf₁ sx sg sf₂` equals the `2`-comb plugging
`combComposeB (semXComb sf₁ sx sf₂) _ sg` (`figures/sem-x.tikz`). -/
theorem cduSynXCore_eq_combComposeB {FA FP FD FOX FB FC : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX)
    (sg : FA ⊗ FOX ⟶ FB) (sf₂ : FB ⊗ FD ⟶ FC) :
    cduSynXCore sf₁ sx sg sf₂ =
      combComposeB (semXComb sf₁ sx sf₂) (isCombTwo_semXComb sf₁ sx sf₂) sg := by
  let AX : FinStoch.{w} := FA ⊗ FOX
  let q : 𝟙_ FinStoch.{w} ⟶ AX ⊗ FD := sf₁ ≫ (FA ◁ (sx ▷ FD)) ≫ (α_ FA FOX FD).inv
  let m₃ : AX ⊗ FD ⟶ FB ⊗ FC := ((sg ≫ Δ[FB]) ▷ FD) ≫ (α_ FB FB FD).hom ≫ (FB ◁ sf₂)
  let tail : AX ⊗ FD ⟶ AX ⊗ (FB ⊗ FC) :=
    ((𝟙 AX ≫ @ComonObj.comul _ _ _ AX (CopyDiscardCategory.comonObj AX)) ▷ FD) ≫
      (α_ AX AX FD).hom ≫ (AX ◁ m₃)
  have hcore : cduSynXCore sf₁ sx sg sf₂ = q ≫ tail := by
    dsimp only [cduSynXCore, AX, q, tail, m₃]
    rw [comul_tensor_eq_cdu FA FOX]
    simp only [Category.id_comp, Category.assoc]
  refine FinStoch.hom_ext fun ⟨⟨(a₀ : FA), (x₀ : FOX)⟩, ⟨(b₀ : FB), (c₀ : FC)⟩⟩ u ↦ ?_
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  rw [hcore, comp_tensor_val, combComposeB_val, semXComb_val, Finset.sum_mul]
  have hinner : ∀ ax₁ : AX,
      ∑ d₀ : FD, tail.toMat.val ((a₀, x₀), (b₀, c₀)) (ax₁, d₀) *
          q.toMat.val (ax₁, d₀) PUnit.unit =
        if ax₁ = (a₀, x₀) then
          ∑ d₀ : FD, (∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) PUnit.unit * sx.toMat.val x₀ p₀) *
            sf₂.toMat.val c₀ (b₀, d₀) * sg.toMat.val b₀ (a₀, x₀)
        else 0 := fun ax₁ ↦ by
    have htail : ∀ d₀ : FD,
        tail.toMat.val ((a₀, x₀), (b₀, c₀)) (ax₁, d₀) =
          (if (a₀, x₀) = ax₁ then 1 else 0) *
            (sg.toMat.val b₀ (a₀, x₀) * sf₂.toMat.val c₀ (b₀, d₀)) := fun d₀ ↦ by
      refine (copy_route_val (AX := AX) (FB := AX) (FC := FB ⊗ FC)
        (𝟙 AX) m₃ (a₀, x₀) (b₀, c₀) ax₁ d₀).trans ?_
      rw [FinStoch.id_val]
      exact congrArg (_ * ·) (copy_route_val sg sf₂ b₀ c₀ (a₀, x₀) d₀)
    simp_rw [htail]
    by_cases hax : ax₁ = (a₀, x₀)
    · subst hax
      simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      rw [semXPre_val]; ring
    · have hne : (a₀, x₀) ≠ ax₁ := Ne.symm hax
      simp only [hax, hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  simp_rw [hinner]
  simp

/-- Surgical intervention on the `FOX` wire of a `2`-comb `f : FB ⟶ (FA ⊗ FOX) ⊗ FC`
(`figures/sem-x-cut.tikz`), discarding `FOX` and preparing `CDUCategory.uniform FOX`. -/
@[expose] noncomputable def cutCombAX {FA FOX FB FC : FinStoch.{w}}
    (f : FB ⟶ (FA ⊗ FOX) ⊗ FC) : FB ⟶ (FA ⊗ FOX) ⊗ FC :=
  f ≫ ((FA ◁ (ε[FOX] ≫ CDUCategory.uniform FOX)) ▷ FC)

/-- Entrywise formula for `cutCombAX f`. -/
@[simp] theorem cutCombAX_val {FA FOX FB FC : FinStoch.{w}}
    (f : FB ⟶ (FA ⊗ FOX) ⊗ FC) (a₀ : FA) (x₀ : FOX) (c₀ : FC) (b₀ : FB) :
    (cutCombAX f).toMat.val ((a₀, x₀), c₀) b₀ =
      (Fintype.card FOX : ℝ≥0)⁻¹ * ∑ x' : FOX, f.toMat.val ((a₀, x'), c₀) b₀ := by
  let q : FOX ⟶ FOX := ε[FOX] ≫ CDUCategory.uniform FOX
  have hq : ∀ x' : FOX, q.toMat.val x₀ x' = (Fintype.card FOX : ℝ≥0)⁻¹ := fun x' ↦ by
    dsimp only [q]
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val,
      FinStoch.uniform_toMat, MatNNReal.uniform_val]
  change (f ≫ ((FA ◁ q) ▷ FC)).toMat.val ((a₀, x₀), c₀) b₀ = _
  rw [comp_tensor_val]
  have hinner : ∀ ax' : ↥(FA ⊗ FOX),
      ∑ c' : FC, ((FA ◁ q) ▷ FC).toMat.val ((a₀, x₀), c₀) (ax', c') * f.toMat.val (ax', c') b₀ =
        if ax'.1 = a₀ then (Fintype.card FOX : ℝ≥0)⁻¹ * f.toMat.val ((a₀, ax'.2), c₀) b₀
        else 0 := fun ⟨a', x'⟩ ↦ by
    have hc : ∀ c' : FC,
        ((FA ◁ q) ▷ FC).toMat.val ((a₀, x₀), c₀) ((a', x'), c') * f.toMat.val ((a', x'), c') b₀ =
          if c' = c₀ ∧ a' = a₀ then (Fintype.card FOX : ℝ≥0)⁻¹ * f.toMat.val ((a₀, x'), c₀) b₀
          else 0 := fun c' ↦ by
      rw [FinStoch.whiskerRight_toMat, MatNNReal.whiskerRight_val,
        FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val, hq]
      by_cases hc' : c' = c₀ <;> by_cases ha' : a' = a₀
      · subst hc' ha'; simp
      · subst hc'; simp [ha', Ne.symm ha']
      · simp [hc', Ne.symm hc']
      · simp [hc', Ne.symm hc']
    simp_rw [hc]
    by_cases ha' : a' = a₀
    · subst ha'; simp
    · simp [ha']
  simp_rw [hinner]
  refine (Fintype.sum_prod_type _).trans ?_
  simp [Finset.mul_sum]

/-- `cutCombAX` preserves the `2`-comb property (`IsCombTwo`). -/
theorem isCombTwo_cutCombAX {FA FOX FB FC : FinStoch.{w}} {f : FB ⟶ (FA ⊗ FOX) ⊗ FC}
    (hf : IsCombTwo f) : IsCombTwo (cutCombAX f) := by
  rw [isCombTwo_iff] at hf ⊢
  rcases hf with ⟨w, hw⟩
  refine ⟨w ≫ (FA ◁ (ε[FOX] ≫ CDUCategory.uniform FOX)), fun ⟨(a₀ : FA), (x₀ : FOX)⟩ b₀ ↦ ?_⟩
  simp_rw [cutCombAX_val]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hw]
  let q : FOX ⟶ FOX := ε[FOX] ≫ CDUCategory.uniform FOX
  have hq : ∀ x' : FOX, q.toMat.val x₀ x' = (Fintype.card FOX : ℝ≥0)⁻¹ := fun x' ↦ by
    dsimp only [q]
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val,
      FinStoch.uniform_toMat, MatNNReal.uniform_val]
  change (Fintype.card FOX : ℝ≥0)⁻¹ * ∑ x' : FOX, w.toMat.val (a₀, x') PUnit.unit =
    (w ≫ (FA ◁ q)).toMat.val (a₀, x₀) PUnit.unit
  rw [comp_tensor_val]
  have hinner : ∀ a' : FA,
      ∑ x' : FOX, (FA ◁ q).toMat.val (a₀, x₀) (a', x') * w.toMat.val (a', x') PUnit.unit =
        if a' = a₀ then (Fintype.card FOX : ℝ≥0)⁻¹ * ∑ x' : FOX, w.toMat.val (a₀, x') PUnit.unit
        else 0 := fun a' ↦ by
    by_cases ha' : a' = a₀
    · subst ha'; simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [whiskerLeft_val_self]
      exact congrArg (· * _) (hq x')
    · simp only [ha', ↓reduceIte]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val]
      simp [Ne.symm ha']
  simp_rw [hinner]
  simp

/-- Cutting the `FOX` wire of `semXComb sf₁ sx sf₂` coincides with replacing `sx` by
`ε[FP] ≫ uniform FOX`. -/
theorem cutCombAX_semXComb {FA FP FD FOX FB FC : FinStoch.{w}}
    (sf₁ : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FP ⊗ FD) (sx : FP ⟶ FOX) (sf₂ : FB ⊗ FD ⟶ FC) :
    cutCombAX (semXComb sf₁ sx sf₂) =
      semXComb sf₁ (ε[FP] ≫ CDUCategory.uniform FOX) sf₂ := by
  refine FinStoch.hom_ext fun ⟨⟨(a₀ : FA), (x₀ : FOX)⟩, (c₀ : FC)⟩ b₀ ↦ ?_
  have hunif : ∀ p₀ : FP,
      (ε[FP] ≫ CDUCategory.uniform FOX).toMat.val x₀ p₀ = (Fintype.card FOX : ℝ≥0)⁻¹ := fun p₀ ↦ by
    rw [FinStoch.comp_val, Fintype.sum_unique]
    simp [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{w})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val,
      FinStoch.uniform_toMat, MatNNReal.uniform_val]
  rw [cutCombAX_val, semXComb_val]
  simp_rw [semXComb_val, hunif]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  calc (Fintype.card FOX : ℝ≥0)⁻¹ *
        ∑ x' : FOX, (∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) PUnit.unit * sx.toMat.val x' p₀) *
          sf₂.toMat.val c₀ (b₀, d₀)
    _ = (Fintype.card FOX : ℝ≥0)⁻¹ *
          ((∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) PUnit.unit * ∑ x' : FOX, sx.toMat.val x' p₀) *
            sf₂.toMat.val c₀ (b₀, d₀)) := by
      congr 1
      rw [← Finset.sum_mul, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p₀ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ p₀ : FP, sf₁.toMat.val (a₀, (p₀, d₀)) PUnit.unit * (Fintype.card FOX : ℝ≥0)⁻¹) *
          sf₂.toMat.val c₀ (b₀, d₀) := by
      simp_rw [sx.colSum_eq_one, mul_one, ← Finset.sum_mul]
      ring

/-- Post-composing a full-support state with `(α_ FA FOX (FB ⊗ FC)).inv` preserves full support. -/
theorem fullSupport_assoc_inv {FA FOX FB FC : FinStoch.{w}}
    {ω : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FOX ⊗ FB ⊗ FC} (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (ω ≫ (α_ FA FOX (FB ⊗ FC)).inv) := by
  intro ⟨⟨a₀, x₀⟩, ⟨b₀, c₀⟩⟩ u
  rw [finStoch_associator_inv_eq_ofEquiv, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat,
    MatNNReal.comp_ofEquiv_val]
  exact hω (a₀, (x₀, (b₀, c₀))) u

/-- Semantic single-intervention surgical operator (`figures/sem-x-cut.tikz`,
`causal-strings.tex:1259-1275`): comb-disintegrates `ω ≫ (α_ FA FOX (FB ⊗ FC)).inv`, applies
`cutCombAX` to the outer `2`-comb, recomposes with the inner channel, and reassociates. -/
@[expose] noncomputable def semXSurgicalState {FA FOX FB FC : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ FA ⊗ FOX ⊗ FB ⊗ FC) (hω : FinStoch.FullSupport ω) :
    𝟙_ FinStoch.{w} ⟶ FA ⊗ FOX ⊗ FB ⊗ FC :=
  let ωCore := ω ≫ (α_ FA FOX (FB ⊗ FC)).inv
  let hCore := fullSupport_assoc_inv hω
  combComposeB (cutCombAX (combDisintFstB ωCore hCore))
    (isCombTwo_cutCombAX (combDisintFstB_isCombTwo ωCore hCore))
    (combDisintSndB ωCore hCore) ≫ (α_ FA FOX (FB ⊗ FC)).hom

private lemma toCDUFunctor_map_whiskerLeft {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (W : Syn G) {Y Z : Syn G} (f : Y ⟶ Z) :
    bn.toCDUFunctor.map (W ◁ f) = bn.toCDUFunctor.obj W ◁ bn.toCDUFunctor.map f := by
  have h : bn.toCDUFunctor.map (W ◁ f) =
      𝟙 (bn.toCDUFunctor.obj W ⊗ bn.toCDUFunctor.obj Y) ≫
        (bn.toCDUFunctor.obj W ◁ bn.toCDUFunctor.map f) ≫
        𝟙 (bn.toCDUFunctor.obj W ⊗ bn.toCDUFunctor.obj Z) := by
    have h' := Functor.Monoidal.map_whiskerLeft bn.toCDUFunctor W f
    rwa [bn.toCDUFunctor_δ, bn.toCDUFunctor_μ] at h'
  rwa [Category.id_comp, Category.comp_id] at h

private lemma toCDUFunctor_map_whiskerRight {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) {Y Z : Syn G} (f : Y ⟶ Z) (W : Syn G) :
    bn.toCDUFunctor.map (f ▷ W) = bn.toCDUFunctor.map f ▷ bn.toCDUFunctor.obj W := by
  have h : bn.toCDUFunctor.map (f ▷ W) =
      𝟙 (bn.toCDUFunctor.obj Y ⊗ bn.toCDUFunctor.obj W) ≫
        (bn.toCDUFunctor.map f ▷ bn.toCDUFunctor.obj W) ≫
        𝟙 (bn.toCDUFunctor.obj Z ⊗ bn.toCDUFunctor.obj W) := by
    have h' := Functor.Monoidal.map_whiskerRight bn.toCDUFunctor f W
    rwa [bn.toCDUFunctor_δ, bn.toCDUFunctor_μ] at h'
  rwa [Category.id_comp, Category.comp_id] at h

private lemma toCDUFunctor_map_uniform {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (W : Syn G) :
    bn.toCDUFunctor.map (CDUCategory.uniform W) =
      CDUCategory.uniform (bn.toCDUFunctor.obj W) := by
  have h : bn.toCDUFunctor.map (CDUCategory.uniform W) =
      𝟙 (𝟙_ FinStoch.{w}) ≫ CDUCategory.uniform (bn.toCDUFunctor.obj W) := by
    have h' := CDUFunctor.map_uniform (F := bn.toCDUFunctor) W
    rwa [bn.toCDUFunctor_η] at h'
  rwa [Category.id_comp] at h

private lemma toCDUFunctor_map_inv_of_hom {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) {W₁ W₂ : Syn G} (e : W₁ ≅ W₂)
    {e' : bn.toCDUFunctor.obj W₁ ≅ bn.toCDUFunctor.obj W₂}
    (hhom : bn.toCDUFunctor.map e.hom = e'.hom) :
    bn.toCDUFunctor.map e.inv = e'.inv := by
  rw [← Category.comp_id (bn.toCDUFunctor.map e.inv), ← e'.hom_inv_id, ← hhom,
    ← Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

private lemma toCDUFunctor_map_associator_inv {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (X₁ X₂ X₃ : Syn G) :
    bn.toCDUFunctor.map (α_ X₁ X₂ X₃).inv =
      (α_ (bn.toCDUFunctor.obj X₁) (bn.toCDUFunctor.obj X₂) (bn.toCDUFunctor.obj X₃)).inv :=
  toCDUFunctor_map_inv_of_hom bn (α_ X₁ X₂ X₃) (toCDUFunctor_map_associator bn X₁ X₂ X₃)

private lemma toCDUFunctor_map_comul_tensor {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (X Y : Syn G) :
    bn.toCDUFunctor.map Δ[X ⊗ Y] = Δ[bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Y] := by
  rw [comul_tensor_eq_cdu X Y, comul_tensor_eq_cdu (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y)]
  exact toCDUFunctor_map_comul bn (X ⊗ Y)

private lemma toCDUFunctor_map_cduSynXCore {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) {A Q D OX B C : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ Q ⊗ D) (x : Q ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    bn.toCDUFunctor.map (cduSynXCore f₁ x g f₂) =
      cduSynXCore (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map x)
        (bn.toCDUFunctor.map g) (bn.toCDUFunctor.map f₂) := by
  dsimp only [cduSynXCore]
  simp only [Functor.map_comp, toCDUFunctor_map_whiskerLeft, toCDUFunctor_map_whiskerRight,
    toCDUFunctor_map_associator, toCDUFunctor_map_associator_inv, toCDUFunctor_map_comul,
    toCDUFunctor_map_comul_tensor]
  rfl

private lemma toCDUFunctor_map_cduSynXDiagram {V : Type u} {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) {A Q D OX B C : Syn G}
    (f₁ : 𝟙_ (Syn G) ⟶ A ⊗ Q ⊗ D) (x : Q ⟶ OX) (g : A ⊗ OX ⟶ B) (f₂ : B ⊗ D ⟶ C) :
    bn.toCDUFunctor.map (cduSynXDiagram f₁ x g f₂) =
      cduSynXDiagram (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map x)
        (bn.toCDUFunctor.map g) (bn.toCDUFunctor.map f₂) :=
  (bn.toCDUFunctor.map_comp (cduSynXCore f₁ x g f₂) (α_ A OX (B ⊗ C)).hom).trans
    (congrArg₂ (· ≫ ·) (toCDUFunctor_map_cduSynXCore bn f₁ x g f₂)
      (toCDUFunctor_map_associator bn A OX (B ⊗ C)))

private lemma cut_toCDUFunctor_map_eq_of_avoids {V : Type u} [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (X : V) {W₁ W₂ : Syn G} {m : W₁ ⟶ W₂}
    (hm : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) m) :
    (bn.cut X).toCDUFunctor.map m = bn.toCDUFunctor.map m := by
  have hsub : ∀ (H₁ H₂ : Syn G ⥤ FinStoch.{w}) (_hH : H₁ = H₂)
      (h1 : H₁.obj W₁ = H₂.obj W₁) (h2 : H₂.obj W₂ = H₁.obj W₂),
      H₁.map m = eqToHom h1 ≫ (H₂.map m ≫ eqToHom h2) := by
    rintro H₁ H₂ rfl h1 h2; simp
  have hrel := hsub (bn.cut X).toCDUFunctor (synCut G X ⋙ bn.toCDUFunctor)
    (bn.cut_toCDUFunctor X) (congrArg bn.toCDUFunctor.obj (synCut_obj G X W₁)).symm
    (congrArg bn.toCDUFunctor.obj (synCut_obj G X W₂))
  have havoid := congrArg bn.toCDUFunctor.map (synCut_map_eq_of_avoids G X hm)
  rw [Functor.map_comp, Functor.map_comp, CategoryTheory.eqToHom_map,
    CategoryTheory.eqToHom_map] at havoid
  refine hrel.trans ((congrArg (_ ≫ ·) havoid).trans ?_)
  exact (eqToHom_trans_assoc _ _ _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))

/-- Evaluating `synXDiagram G X f₁ g f₂` in the intervened Bayesian network `bn.cut X` coincides
with evaluating `synXCutDiagram G X f₁ g f₂` in `bn`. -/
theorem cut_toCDUFunctor_map_synXDiagram {V : Type u} [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (X : V) {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂) :
    (bn.cut X).toCDUFunctor.map (synXDiagram G X f₁ g f₂) =
      bn.toCDUFunctor.map (synXCutDiagram G X f₁ g f₂) := by
  have hx : (bn.cut X).toCDUFunctor.map (couponEval G X) =
      bn.toCDUFunctor.map
        (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) := by
    have h1 := toCDUFunctor_map_couponEval (bn.cut X) X
    have h2 : (bn.cut X).cpt X =
        ε[wordEval bn.stateSpace (G.parents X)] ≫ CDUCategory.uniform (bn.stateSpace X) :=
      bn.cut_cpt_self X
    have h3 : eqToHom (bn.toCDUFunctor_obj_wordEval (G.parents X)) ≫
          ε[wordEval bn.stateSpace (G.parents X)] =
        ε[bn.toCDUFunctor.obj (wordEval (synOf G) (G.parents X))] :=
      eqToHom_counit_eq (bn.toCDUFunctor_obj_wordEval (G.parents X))
    refine h1.trans ((congrArg (_ ≫ ·) h2).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h3)).trans ?_
    rw [Functor.map_comp, toCDUFunctor_map_counit, toCDUFunctor_map_uniform]; rfl
  rw [synXDiagram_def, synXCutDiagram_def, toCDUFunctor_map_cduSynXDiagram,
    toCDUFunctor_map_cduSynXDiagram,
    cut_toCDUFunctor_map_eq_of_avoids bn X hf₁,
    cut_toCDUFunctor_map_eq_of_avoids bn X hg,
    cut_toCDUFunctor_map_eq_of_avoids bn X hf₂, hx]
  rfl

private lemma combComposeB_congr {A B C : FinStoch.{w}} {f₁ f₂ : B ⟶ A ⊗ C}
    {hf₁ : IsCombTwo f₁} {hf₂ : IsCombTwo f₂} {g₁ g₂ : A ⟶ B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    combComposeB f₁ hf₁ g₁ = combComposeB f₂ hf₂ g₂ := by
  subst hf hg; rfl

/-- **General Single-Intervention Theorem** (Theorem 8.1, `causal-strings.tex:1259-1275`) for
`FiniteBayesianNetwork`: if an observational diagram `d` factors as `synXDiagram G X f₁ g f₂` with
`f₁, g, f₂` avoiding coupon `X` and `bn.toCDUFunctor.map d` has full support, then comb
disintegration uniquely extracts the semantic `2`-comb `semXComb` and inner channel
`bn.toCDUFunctor.map g`, and the post-intervention distribution `(bn.cut X)` on `d` equals
`semXSurgicalState (bn.toCDUFunctor.map d) hω`. -/
theorem thm_single_intervention_bn {V : Type u} [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (X : V) {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂)
    (hω : FinStoch.FullSupport (bn.toCDUFunctor.map (synXDiagram G X f₁ g f₂))) :
    let ω := bn.toCDUFunctor.map (synXDiagram G X f₁ g f₂)
    let ωCore := ω ≫ (α_ (bn.toCDUFunctor.obj A) (bn.stateSpace X)
      (bn.toCDUFunctor.obj B ⊗ bn.toCDUFunctor.obj C)).inv
    let hCore := fullSupport_assoc_inv hω
    combDisintFstB ωCore hCore =
      semXComb (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map (couponEval G X))
        (bn.toCDUFunctor.map f₂) ∧
    combDisintSndB ωCore hCore = bn.toCDUFunctor.map g ∧
    (bn.cut X).toCDUFunctor.map (synXDiagram G X f₁ g f₂) = semXSurgicalState ω hω := by
  intro ω ωCore hCore
  have hωCore_eq : ωCore =
      combComposeB
        (semXComb (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map (couponEval G X))
          (bn.toCDUFunctor.map f₂))
        (isCombTwo_semXComb _ _ _) (bn.toCDUFunctor.map g) := by
    refine (congrArg (· ≫ _) (toCDUFunctor_map_cduSynXDiagram bn f₁ (couponEval G X) g f₂)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans ?_
    exact (Category.comp_id _).trans (cduSynXCore_eq_combComposeB _ _ _ _)
  obtain ⟨_, _, huniq⟩ := thm_comb_unique_extraction ωCore hCore
  have h1 := huniq
    (⟨semXComb (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map (couponEval G X))
        (bn.toCDUFunctor.map f₂), isCombTwo_semXComb _ _ _⟩,
      bn.toCDUFunctor.map g) hωCore_eq
  have h2 := huniq
    (⟨combDisintFstB ωCore hCore, combDisintFstB_isCombTwo ωCore hCore⟩,
      combDisintSndB ωCore hCore) (combComposeB_combDisint ωCore hCore).symm
  have heq := h2.trans h1.symm
  have hfst : combDisintFstB ωCore hCore =
      semXComb (bn.toCDUFunctor.map f₁) (bn.toCDUFunctor.map (couponEval G X))
        (bn.toCDUFunctor.map f₂) := congrArg (Subtype.val ∘ Prod.fst) heq
  have hsnd : combDisintSndB ωCore hCore = bn.toCDUFunctor.map g := congrArg Prod.snd heq
  refine ⟨hfst, hsnd, ?_⟩
  refine (cut_toCDUFunctor_map_synXDiagram bn X hf₁ hg hf₂).trans ?_
  refine (toCDUFunctor_map_cduSynXDiagram bn f₁
    (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) g f₂).trans ?_
  refine congrArg (· ≫ (α_ _ _ _).hom) ?_
  refine (cduSynXCore_eq_combComposeB _ _ _ _).trans ?_
  have hmap_x : bn.toCDUFunctor.map
      (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)) =
      ε[bn.toCDUFunctor.obj (wordEval (synOf G) (G.parents X))] ≫
        CDUCategory.uniform (bn.stateSpace X) :=
    (bn.toCDUFunctor.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (toCDUFunctor_map_counit bn _) (toCDUFunctor_map_uniform bn _))
  have hcut_comb :
      semXComb (bn.toCDUFunctor.map f₁)
        (bn.toCDUFunctor.map
          (ε[wordEval (synOf G) (G.parents X)] ≫ CDUCategory.uniform (synOf G X)))
        (bn.toCDUFunctor.map f₂) =
      cutCombAX (combDisintFstB ωCore hCore) :=
    (congrArg (fun x ↦ semXComb (bn.toCDUFunctor.map f₁) x (bn.toCDUFunctor.map f₂)) hmap_x).trans
      ((cutCombAX_semXComb (bn.toCDUFunctor.map f₁)
        (bn.toCDUFunctor.map (couponEval G X)) (bn.toCDUFunctor.map f₂)).symm.trans
        (congrArg cutCombAX hfst.symm))
  exact combComposeB_congr hcut_comb hsnd.symm

/-- Object equality for `toCDUFunctor` induced by equal `stateSpace` assignments. -/
theorem toCDUFunctor_obj_eq_of_stateSpace {V : Type u} {G : OrderedDAG V}
    {bn₁ bn₂ : FiniteBayesianNetwork.{u, w} G} (hss : bn₁.stateSpace = bn₂.stateSpace)
    (Z : Syn G) : bn₁.toCDUFunctor.obj Z = bn₂.toCDUFunctor.obj Z := by
  rcases bn₁ with ⟨s₁, c₁⟩
  rcases bn₂ with ⟨s₂, c₂⟩
  dsimp at hss
  subst hss
  rfl

/-- Single-intervention identifiability corollary: any two Bayesian networks on `G` with the same
state spaces and the same full-support observational distribution on `synXDiagram G X f₁ g f₂`
induce identical post-intervention distributions at `X`. -/
theorem thm_single_intervention_identifiable {V : Type u} [DecidableEq V] {G : OrderedDAG V}
    (bn₁ bn₂ : FiniteBayesianNetwork.{u, w} G) (X : V) {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂)
    (hss : bn₁.stateSpace = bn₂.stateSpace)
    (hobs : bn₁.toCDUFunctor.map (synXDiagram G X f₁ g f₂) ≫
        eqToHom (toCDUFunctor_obj_eq_of_stateSpace hss (A ⊗ synOf G X ⊗ B ⊗ C)) =
      bn₂.toCDUFunctor.map (synXDiagram G X f₁ g f₂))
    (hω : FinStoch.FullSupport (bn₂.toCDUFunctor.map (synXDiagram G X f₁ g f₂))) :
    (bn₁.cut X).toCDUFunctor.map (synXDiagram G X f₁ g f₂) ≫
        eqToHom (toCDUFunctor_obj_eq_of_stateSpace hss (A ⊗ synOf G X ⊗ B ⊗ C)) =
      (bn₂.cut X).toCDUFunctor.map (synXDiagram G X f₁ g f₂) := by
  rcases bn₁ with ⟨ss₁, cpt₁⟩
  rcases bn₂ with ⟨ss₂, cpt₂⟩
  dsimp at hss
  subst hss
  have hid : eqToHom (toCDUFunctor_obj_eq_of_stateSpace (bn₁ := ⟨ss₁, cpt₁⟩) (bn₂ := ⟨ss₁, cpt₂⟩)
      rfl (A ⊗ synOf G X ⊗ B ⊗ C)) =
      𝟙 ((FiniteBayesianNetwork.mk ss₁ cpt₁).toCDUFunctor.obj (A ⊗ synOf G X ⊗ B ⊗ C)) :=
    eqToHom_refl _ _
  have hobs' : (FiniteBayesianNetwork.mk ss₁ cpt₁).toCDUFunctor.map (synXDiagram G X f₁ g f₂) =
      (FiniteBayesianNetwork.mk ss₁ cpt₂).toCDUFunctor.map (synXDiagram G X f₁ g f₂) := by
    refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm)).trans hobs
  have hω₁ : FinStoch.FullSupport
      ((FiniteBayesianNetwork.mk ss₁ cpt₁).toCDUFunctor.map (synXDiagram G X f₁ g f₂)) := by
    rwa [hobs']
  have h₁ := (thm_single_intervention_bn ⟨ss₁, cpt₁⟩ X hf₁ hg hf₂ hω₁).2.2
  have h₂ := (thm_single_intervention_bn ⟨ss₁, cpt₂⟩ X hf₁ hg hf₂ hω).2.2
  refine (congrArg (_ ≫ ·) hid).trans ((Category.comp_id _).trans ?_)
  rw [h₁, h₂]
  congr 1

/-- Functorial single-intervention theorem (Theorem 8.1) for an arbitrary object `F : BN G`
(`Syn G ⥤ FinStoch` with `[CDUFunctor F]`): via the canonical representation `ofCDUFunctor F`, the
surgical state of `(cut G X).obj F` on `synXDiagram G X f₁ g f₂` is uniquely determined by its
full-support observational state via `semXSurgicalState`. -/
theorem thm_single_intervention {V : Type u} [DecidableEq V] {G : OrderedDAG V}
    (F : BN.{u, w} G) (X : V) {A B C D : Syn G}
    {f₁ : 𝟙_ (Syn G) ⟶ A ⊗ wordEval (synOf G) (G.parents X) ⊗ D}
    {g : A ⊗ synOf G X ⟶ B} {f₂ : B ⊗ D ⟶ C}
    (hf₁ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₁)
    (hg : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) g)
    (hf₂ : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ X) f₂)
    (hω : FinStoch.FullSupport
      ((ofCDUFunctor F).toCDUFunctor.map (synXDiagram G X f₁ g f₂))) :
    let e := toCDUFunctorCat_ofCDUFunctor_iso F
    let d := synXDiagram G X f₁ g f₂
    let ω := (ofCDUFunctor F).toCDUFunctor.map d
    let hobj : (ofCDUFunctor F).toCDUFunctor.obj (A ⊗ synOf G X ⊗ B ⊗ C) =
        ((cut G X).obj (ofCDUFunctor F).toCDUFunctorCat).obj (A ⊗ synOf G X ⊗ B ⊗ C) :=
      (congrArg (ofCDUFunctor F).toCDUFunctor.obj
        (synCut_obj G X (A ⊗ synOf G X ⊗ B ⊗ C))).symm
    (CDUFunctorCat.homNat e.hom).app (𝟙_ (Syn G)) ≫ F.map d =
      ω ≫ (CDUFunctorCat.homNat e.hom).app (A ⊗ synOf G X ⊗ B ⊗ C) ∧
    (CDUFunctorCat.homNat ((cut G X).map e.hom)).app (𝟙_ (Syn G)) ≫
        ((cut G X).obj F).map d =
      semXSurgicalState ω hω ≫ eqToHom hobj ≫
        (CDUFunctorCat.homNat ((cut G X).map e.hom)).app (A ⊗ synOf G X ⊗ B ⊗ C) := by
  intro e d ω hobj
  have hnat₁ := (CDUFunctorCat.homNat e.hom).naturality d
  have hnat₂ := (CDUFunctorCat.homNat ((cut G X).map e.hom)).naturality d
  have hcut_map : ((cut G X).obj (ofCDUFunctor F).toCDUFunctorCat).map d =
      ((ofCDUFunctor F).cut X).toCDUFunctor.map d ≫ eqToHom hobj := by
    have hfun := ((ofCDUFunctor F).cut_toCDUFunctor X).symm
    have hsub : ∀ (H₁ H₂ : Syn G ⥤ FinStoch.{w}) (_hH : H₁ = H₂)
        (h0 : H₁.obj (𝟙_ (Syn G)) = H₂.obj (𝟙_ (Syn G)))
        (h1 : H₂.obj (A ⊗ synOf G X ⊗ B ⊗ C) = H₁.obj (A ⊗ synOf G X ⊗ B ⊗ C)),
        H₁.map d = eqToHom h0 ≫ (H₂.map d ≫ eqToHom h1) := by
      rintro H₁ H₂ rfl h0 h1; simp
    have h := hsub ((cut G X).obj (ofCDUFunctor F).toCDUFunctorCat).toFunctor
      ((ofCDUFunctor F).cut X).toCDUFunctor hfun rfl hobj
    exact h.trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))
  refine ⟨hnat₁.symm, hnat₂.symm.trans ?_⟩
  refine (congrArg (· ≫ _) hcut_map).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (· ≫ _) ((thm_single_intervention_bn (ofCDUFunctor F) X hf₁ hg hf₂ hω).2.2)

end SemanticSingleIntervention

/-! ### 3. Sharpness of the Full-Support Hypothesis in Theorem 8.1 -/

section PositivitySharpness

/-- Acyclicity criterion for a directed graph admitting a strictly increasing `ℕ`-valued rank. -/
theorem isAcyclic_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ u v : V, D.Adj u v → r u < r v) : D.IsAcyclic := by
  intro v hvv
  have hlt : ∀ a b : V, Relation.TransGen D.Adj a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ hbc ih => exact Nat.lt_trans ih (hr _ _ hbc)
  exact Nat.lt_irrefl (r v) (hlt v v hvv)

/-- Vertices of the minimal 2-node DAG `X → B` testing full-support sharpness. -/
inductive PosSharpNode : Type
  | X : PosSharpNode
  | B : PosSharpNode
  deriving DecidableEq

/-- Topological rank on `PosSharpNode`. -/
def posSharpRank : PosSharpNode → ℕ
  | .X => 0
  | .B => 1

/-- Directed 2-node graph `X → B`. -/
@[expose, reducible] def posSharpDAG : OrderedDAG PosSharpNode where
  digraph := ⟨fun u v ↦ u = .X ∧ v = .B⟩
  acyclic := isAcyclic_of_rank posSharpRank fun u v huv ↦ by
    rcases huv with ⟨rfl, rfl⟩; decide
  parents
    | .X => []
    | .B => [.X]
  parents_nodup
    | .X => List.nodup_nil
    | .B => List.nodup_singleton _
  mem_parents_iff v w := by cases v <;> cases w <;> simp

private abbrev PBit : FinStoch.{0} := FinStoch.of (Fin 2)

private noncomputable def detZeroState : 𝟙_ FinStoch.{0} ⟶ PBit where
  toMat := ⟨Matrix.of fun (x : Fin 2) _ ↦ if x = 0 then 1 else 0⟩
  colSum_eq_one _ := by change (∑ x : Fin 2, _) = 1; rw [Fin.sum_univ_two]; norm_num

private noncomputable def chanConst (b : Fin 2) : PBit ⟶ PBit where
  toMat := ⟨Matrix.of fun (y x : Fin 2) ↦
    if x = 0 then (1 / 2 : ℝ≥0) else if y = b then 1 else 0⟩
  colSum_eq_one x := by
    change (∑ y : Fin 2, _) = 1
    fin_cases x <;> fin_cases b <;> rw [Fin.sum_univ_two] <;> norm_num

private abbrev posSharpSS : PosSharpNode → FinStoch.{0} := fun _ ↦ PBit

@[reducible] private noncomputable def posSharpBN (b : Fin 2) :
    FiniteBayesianNetwork.{0, 0} posSharpDAG where
  stateSpace := posSharpSS
  cpt
    | .X => detZeroState
    | .B => chanConst b

private lemma combComposeB_semXComb_unit_val {FOX FB : FinStoch.{0}}
    (sf₁ : 𝟙_ FinStoch.{0} ⟶ 𝟙_ FinStoch.{0} ⊗ 𝟙_ FinStoch.{0} ⊗ 𝟙_ FinStoch.{0})
    (sx : 𝟙_ FinStoch.{0} ⟶ FOX) (sg : 𝟙_ FinStoch.{0} ⊗ FOX ⟶ FB)
    (sf₂ : FB ⊗ 𝟙_ FinStoch.{0} ⟶ 𝟙_ FinStoch.{0})
    (u₀ : ↥(𝟙_ FinStoch.{0})) (x₀ : FOX) (b₀ : FB) (u₁ u₂ : ↥(𝟙_ FinStoch.{0})) :
    (combComposeB (semXComb sf₁ sx sf₂) (isCombTwo_semXComb sf₁ sx sf₂) sg).toMat.val
      ((u₀, x₀), (b₀, u₁)) u₂ =
      sx.toMat.val x₀ PUnit.unit * sg.toMat.val b₀ (PUnit.unit, x₀) := by
  obtain rfl : u₀ = PUnit.unit := Subsingleton.elim _ _
  obtain rfl : u₁ = PUnit.unit := Subsingleton.elim _ _
  obtain rfl : u₂ = PUnit.unit := Subsingleton.elim _ _
  rw [combComposeB_val, semXComb_val, Fintype.sum_unique, Fintype.sum_unique,
    Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
  have hf₁_one : sf₁.toMat.val (PUnit.unit, (PUnit.unit, PUnit.unit)) PUnit.unit = 1 := by
    have h1 : (∑ y : ↥(𝟙_ FinStoch.{0} ⊗ 𝟙_ FinStoch.{0} ⊗ 𝟙_ FinStoch.{0}),
        sf₁.toMat.val y PUnit.unit) =
        sf₁.toMat.val (PUnit.unit, (PUnit.unit, PUnit.unit)) PUnit.unit := by
      refine (Fintype.sum_prod_type _).trans ?_
      rw [Fintype.sum_unique, Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
      refine (Fintype.sum_prod_type _).trans ?_
      rw [Fintype.sum_unique, Fintype.sum_unique,
        Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit]
    exact h1.symm.trans (sf₁.colSum_eq_one PUnit.unit)
  have hf₂_one : sf₂.toMat.val PUnit.unit (b₀, PUnit.unit) = 1 := by
    have hcol := sf₂.colSum_eq_one (b₀, PUnit.unit)
    rw [Fintype.sum_unique] at hcol
    simpa [Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit] using hcol
  rw [hf₁_one, hf₂_one, one_mul, mul_one]

/-- Without `FinStoch.FullSupport`, two Bayesian networks on `posSharpDAG` (`X → B`) can agree
identically on the observational `synXDiagram` (because `P(X = 1) = 0`) while disagreeing after
cutting `X` (`do(X)` prepares `X = 1` with probability `1/2`). -/
theorem thm_single_intervention_requires_positivity :
    ∃ (bn₀ bn₁ : FiniteBayesianNetwork.{0, 0} posSharpDAG)
      (f₁ : 𝟙_ (Syn posSharpDAG) ⟶
        𝟙_ (Syn posSharpDAG) ⊗ wordEval (synOf posSharpDAG) (posSharpDAG.parents .X) ⊗
          𝟙_ (Syn posSharpDAG))
      (g : 𝟙_ (Syn posSharpDAG) ⊗ synOf posSharpDAG .X ⟶ synOf posSharpDAG .B)
      (f₂ : synOf posSharpDAG .B ⊗ 𝟙_ (Syn posSharpDAG) ⟶ 𝟙_ (Syn posSharpDAG))
      (hss : bn₀.stateSpace = bn₁.stateSpace),
      FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) f₁ ∧
      FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) g ∧
      FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) f₂ ∧
      bn₀.toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫
          eqToHom (toCDUFunctor_obj_eq_of_stateSpace hss _) =
        bn₁.toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ∧
      (bn₀.cut .X).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫
          eqToHom (toCDUFunctor_obj_eq_of_stateSpace hss _) ≠
        (bn₁.cut .X).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) := by
  let I := 𝟙_ (Syn posSharpDAG)
  let f₁ : 𝟙_ (Syn posSharpDAG) ⟶
      I ⊗ wordEval (synOf posSharpDAG) (posSharpDAG.parents .X) ⊗ I :=
    (λ_ I).inv ≫ (I ◁ (λ_ I).inv)
  let g : I ⊗ synOf posSharpDAG .X ⟶ synOf posSharpDAG .B :=
    (λ_ (synOf posSharpDAG .X)).hom ≫ couponEval posSharpDAG .B
  let f₂ : synOf posSharpDAG .B ⊗ I ⟶ I :=
    (ρ_ (synOf posSharpDAG .B)).hom ≫ ε[synOf posSharpDAG .B]
  have hf₁ : FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) f₁ :=
    FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_l_inv _ _)
      (FreeCDU.avoidsCoupon_whiskerLeft _ (FreeCDU.avoidsCoupon_l_inv _ _))
  have hg : FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) g :=
    FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_l_hom _ _)
      (avoidsCoupon_couponEval posSharpDAG (P := (· ≠ .X)) (by decide))
  have hf₂ : FreeCDU.AvoidsCoupon (S := dagSig posSharpDAG) (· ≠ .X) f₂ :=
    FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_ρ_hom _ _)
      (FreeCDU.avoidsCoupon_counit _ _)
  have hg_val : ∀ (b x₀ b₀ : Fin 2),
      ((posSharpBN b).toCDUFunctor.map g).toMat.val b₀ (PUnit.unit, x₀) =
        (chanConst b).toMat.val b₀ x₀ := fun b x₀ b₀ ↦ by
    have hg_map : (posSharpBN b).toCDUFunctor.map g = (λ_ PBit).hom ≫ chanConst b :=
      ((posSharpBN b).toCDUFunctor.map_comp
        (λ_ (synOf posSharpDAG .X)).hom (couponEval posSharpDAG .B)).trans
        (congrArg₂ (· ≫ ·) (toCDUFunctor_map_leftUnitor _ _)
          ((toCDUFunctor_map_couponEval (posSharpBN b) .B).trans
            ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))))
    refine (congrArg (fun (m : 𝟙_ FinStoch.{0} ⊗ PBit ⟶ PBit) ↦
      m.toMat.val b₀ (PUnit.unit, x₀)) hg_map).trans ?_
    rw [FinStoch.comp_val]
    have hlu : ∀ x' : PBit,
        ((λ_ PBit).hom).toMat.val x' (PUnit.unit, x₀) = if x₀ = x' then 1 else 0 := fun x' ↦ by
      change ((λ_ PBit.toMatNNRealObj).hom).val x' (PUnit.unit, x₀) = _
      rw [MatNNReal.leftUnitor_hom_val]
    simp_rw [hlu, mul_ite, mul_one, mul_zero]
    simp
  let assocInv := (α_ (𝟙_ FinStoch.{0}) PBit (PBit ⊗ 𝟙_ FinStoch.{0})).inv
  have hobs_core : ∀ b : Fin 2,
      (posSharpBN b).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫ assocInv =
        combComposeB
          (semXComb ((posSharpBN b).toCDUFunctor.map f₁)
            ((posSharpBN b).toCDUFunctor.map (couponEval posSharpDAG .X))
            ((posSharpBN b).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN b).toCDUFunctor.map g) := fun b ↦
    (congrArg (· ≫ assocInv)
      (toCDUFunctor_map_cduSynXDiagram (posSharpBN b) f₁
        (couponEval posSharpDAG .X) g f₂)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
          ((Category.comp_id _).trans (cduSynXCore_eq_combComposeB _ _ _ _))))
  have hcut_core : ∀ b : Fin 2,
      ((posSharpBN b).cut .X).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫ assocInv =
        combComposeB
          (semXComb ((posSharpBN b).toCDUFunctor.map f₁)
            ((posSharpBN b).toCDUFunctor.map
              (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
                CDUCategory.uniform (synOf posSharpDAG .X)))
            ((posSharpBN b).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN b).toCDUFunctor.map g) := fun b ↦
    (congrArg (· ≫ assocInv)
      ((cut_toCDUFunctor_map_synXDiagram (posSharpBN b) .X hf₁ hg hf₂).trans
        (toCDUFunctor_map_cduSynXDiagram (posSharpBN b) f₁
          (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
            CDUCategory.uniform (synOf posSharpDAG .X)) g f₂))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
          ((Category.comp_id _).trans (cduSynXCore_eq_combComposeB _ _ _ _))))
  let outW : Syn posSharpDAG := I ⊗ synOf posSharpDAG .X ⊗ synOf posSharpDAG .B ⊗ I
  have hid : eqToHom (toCDUFunctor_obj_eq_of_stateSpace
      (bn₁ := posSharpBN 0) (bn₂ := posSharpBN 1) rfl outW) =
      𝟙 ((posSharpBN 0).toCDUFunctor.obj outW) := eqToHom_refl _ _
  refine ⟨posSharpBN 0, posSharpBN 1, f₁, g, f₂, rfl, hf₁, hg, hf₂, ?_, ?_⟩
  · refine (congrArg (_ ≫ ·) hid).trans ((Category.comp_id _).trans ?_)
    have eval_obs : ∀ (b : Fin 2) (u₀ : ↥(𝟙_ FinStoch.{0})) (x₀ b₀ : PBit)
        (u₁ u₂ : ↥(𝟙_ FinStoch.{0})),
        (combComposeB
          (semXComb ((posSharpBN b).toCDUFunctor.map f₁)
            ((posSharpBN b).toCDUFunctor.map (couponEval posSharpDAG .X))
            ((posSharpBN b).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN b).toCDUFunctor.map g)).toMat.val
          ((u₀, x₀), (b₀, u₁)) u₂ =
          (if x₀ = 0 then (1 : ℝ≥0) else 0) * (1 / 2 : ℝ≥0) := fun b u₀ x₀ b₀ u₁ u₂ ↦ by
      have hx_val :
          ((posSharpBN b).toCDUFunctor.map (couponEval posSharpDAG .X)).toMat.val x₀ PUnit.unit =
            if x₀ = 0 then 1 else 0 := by
        have hmap_x : (posSharpBN b).toCDUFunctor.map (couponEval posSharpDAG .X) = detZeroState :=
          (toCDUFunctor_map_couponEval (posSharpBN b) .X).trans
            ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))
        exact congrArg (fun (m : 𝟙_ FinStoch.{0} ⟶ PBit) ↦ m.toMat.val x₀ PUnit.unit) hmap_x
      refine (combComposeB_semXComb_unit_val
        ((posSharpBN b).toCDUFunctor.map f₁)
        ((posSharpBN b).toCDUFunctor.map (couponEval posSharpDAG .X))
        ((posSharpBN b).toCDUFunctor.map g)
        ((posSharpBN b).toCDUFunctor.map f₂) u₀ x₀ b₀ u₁ u₂).trans ?_
      refine (congrArg₂ (· * ·) hx_val (hg_val b x₀ b₀)).trans ?_
      fin_cases x₀ <;> simp [chanConst]
    have hcore_eq :
        (posSharpBN 0).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫ assocInv =
          (posSharpBN 1).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) ≫ assocInv :=
      (hobs_core 0).trans
        ((FinStoch.hom_ext
          (X := 𝟙_ FinStoch.{0})
          (Y := (𝟙_ FinStoch.{0} ⊗ PBit) ⊗ PBit ⊗ 𝟙_ FinStoch.{0})
          fun ⟨⟨u₀, (x₀ : PBit)⟩, ⟨(b₀ : PBit), u₁⟩⟩ u₂ ↦
            (eval_obs 0 u₀ x₀ b₀ u₁ u₂).trans (eval_obs 1 u₀ x₀ b₀ u₁ u₂).symm).trans
          (hobs_core 1).symm)
    exact (cancel_mono assocInv).mp hcore_eq
  · intro hcut_eq
    have hcut_eq' : ((posSharpBN 0).cut .X).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) =
        ((posSharpBN 1).cut .X).toCDUFunctor.map (synXDiagram posSharpDAG .X f₁ g f₂) :=
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm)).trans hcut_eq
    have hinv :
        combComposeB
          (semXComb ((posSharpBN 0).toCDUFunctor.map f₁)
            ((posSharpBN 0).toCDUFunctor.map
              (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
                CDUCategory.uniform (synOf posSharpDAG .X)))
            ((posSharpBN 0).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN 0).toCDUFunctor.map g) =
        combComposeB
          (semXComb ((posSharpBN 1).toCDUFunctor.map f₁)
            ((posSharpBN 1).toCDUFunctor.map
              (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
                CDUCategory.uniform (synOf posSharpDAG .X)))
            ((posSharpBN 1).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN 1).toCDUFunctor.map g) :=
      (hcut_core 0).symm.trans ((congrArg (· ≫ assocInv) hcut_eq').trans (hcut_core 1))
    have eval_cut : ∀ b : Fin 2,
        (combComposeB
          (semXComb ((posSharpBN b).toCDUFunctor.map f₁)
            ((posSharpBN b).toCDUFunctor.map
              (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
                CDUCategory.uniform (synOf posSharpDAG .X)))
            ((posSharpBN b).toCDUFunctor.map f₂))
          (isCombTwo_semXComb _ _ _) ((posSharpBN b).toCDUFunctor.map g)).toMat.val
          ((PUnit.unit, (1 : Fin 2)), ((1 : Fin 2), PUnit.unit)) PUnit.unit =
          (1 / 2 : ℝ≥0) * (if (1 : Fin 2) = b then 1 else 0) := fun b ↦ by
      have hunif_val :
          ((posSharpBN b).toCDUFunctor.map
            (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
              CDUCategory.uniform (synOf posSharpDAG .X))).toMat.val (1 : Fin 2) PUnit.unit =
            1 / 2 := by
        have hmap_u : (posSharpBN b).toCDUFunctor.map
            (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
              CDUCategory.uniform (synOf posSharpDAG .X)) =
            ε[𝟙_ FinStoch.{0}] ≫ CDUCategory.uniform PBit :=
          ((posSharpBN b).toCDUFunctor.map_comp _ _).trans
            (congrArg₂ (· ≫ ·) (toCDUFunctor_map_counit (posSharpBN b) _)
              (toCDUFunctor_map_uniform (posSharpBN b) _))
        refine (congrArg (fun (m : 𝟙_ FinStoch.{0} ⟶ PBit) ↦
          m.toMat.val (1 : Fin 2) PUnit.unit) hmap_u).trans ?_
        rw [FinStoch.comp_val, Fintype.sum_unique]
        simp only [FinStoch.tensorUnit_toMat, FinStoch.uniform_toMat, Fin.isValue,
          MatNNReal.uniform_val, FinStoch.counit_toMat, MatNNReal.counit_val, mul_one,
          one_div, inv_inj]
        change ((Fintype.card (Fin 2) : ℕ) : ℝ≥0) = 2
        norm_num
      refine (combComposeB_semXComb_unit_val
        ((posSharpBN b).toCDUFunctor.map f₁)
        ((posSharpBN b).toCDUFunctor.map
          (ε[wordEval (synOf posSharpDAG) (posSharpDAG.parents .X)] ≫
            CDUCategory.uniform (synOf posSharpDAG .X)))
        ((posSharpBN b).toCDUFunctor.map g)
        ((posSharpBN b).toCDUFunctor.map f₂)
        PUnit.unit (1 : Fin 2) (1 : Fin 2) PUnit.unit PUnit.unit).trans ?_
      refine (congrArg₂ (· * ·) hunif_val (hg_val b 1 1)).trans ?_
      simp [chanConst]
    have hval := congrArg
      (fun m ↦ m.toMat.val ((PUnit.unit, (1 : Fin 2)), ((1 : Fin 2), PUnit.unit)) PUnit.unit) hinv
    have hval' := (eval_cut 0).symm.trans (hval.trans (eval_cut 1))
    norm_num at hval'

end PositivitySharpness

end Papers.arxiv_1811_08338
