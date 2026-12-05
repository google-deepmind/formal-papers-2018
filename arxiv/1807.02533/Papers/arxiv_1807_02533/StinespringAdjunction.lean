module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_02533.StinespringCounit

/-!
# The Stinespring Adjunction in Functor 2-Categories

Formalizes Steps (iii)–(viii) of Theorem 5.8 and Remark B.40 of Arthur J. Parzygnat,
*"Stinespring's construction as an adjunction"* (`arXiv:1807.02533v2`, *Compositionality* 1,
Issue 2 (2019)):

- `stineOplaxTrans`, `pStineOplaxTrans`: oplax-naturality coherence for identities and
  compositions (Theorem 5.8 steps (iii)–(iv)).
- `counitMod`, `pCounitMod`: counit modification $m : \mathbf{Stine} \circ \mathbf{rest}
  \Rrightarrow \mathrm{id}$ (Theorem 5.8 step (vi)).
- `stine_comp_rest_eq`, `pStine_comp_rest_eq`: strict unit identity
  $\mathbf{rest} \circ \mathbf{Stine} = \mathrm{id}$ (Theorem 5.8 step (vii)).
- `stinespringAdjunction`, `pStinespringAdjunction`: 2-categorical Stinespring adjunctions
  $\mathbf{Stine} \dashv \mathbf{rest}$ in $\mathbf{Fun}(\mathbf{C^*\text{-}Alg}^{\mathrm{op}},
  \mathcal{CAT})$ (Theorem 5.8 steps (vii)–(viii)).
- `stinespringOplaxSimplified`, `stinespringAdjunctionSimplified`, `stinespringOplaxIsoSimplified`,
  `pStinespringOplaxSimplified`, `pStinespringAdjunctionSimplified`,
  `pStinespringOplaxIsoSimplified`: simplified 2-categorical construction via
  `adjunctionFunctorCatOfPointwise` (Remark B.40).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory Bicategory CategoryTheory.Oplax
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
  CategoryTheory.Bicategory CategoryTheory.Oplax.OplaxTrans
  CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

section StinespringOplaxAdjunction

universe u v

private theorem oplaxTrans_ext {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : B ⥤ᵒᵖᴸ C} {η θ : F ⟶ G}
    (happ : ∀ x : B, η.app x = θ.app x)
    (hnat : ∀ {x y : B} (f : x ⟶ y),
      η.naturality f ≫ eqToHom (by rw [happ]) = eqToHom (by rw [happ]) ≫ θ.naturality f) :
    η = θ := by
  rcases η with ⟨app₁, nat₁, _⟩
  rcases θ with ⟨app₂, nat₂, _⟩
  have happ' : app₁ = app₂ := funext happ
  subst happ'
  congr 1
  funext x y f
  simpa using hnat f

private lemma oplaxTrans_eqToHom_app {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : B ⥤ᵒᵖᴸ C} {η θ : F ⟶ G} (h : η = θ) (x : B) :
    (eqToHom h : η ⟶ θ).as.app x = eqToHom (congrArg (fun t : F ⟶ G ↦ t.app x) h) := by
  subst h; rfl

private lemma anRep_eqToHom_baseHom_apply {A : CAlg.{u}} {R₁ R₂ : AnRep.{u, v} A}
    (h : R₁ = R₂) (v : R₁.base) (w : R₂.base) (hvw : HEq v w) :
    (eqToHom h).baseHom v = w := by
  subst h; cases hvw; rfl

private lemma anRep_eqToHom_hilbertHom' {A : CAlg.{u}} {R₁ R₂ : AnRep.{u, v} A} (h : R₁ = R₂)
    (w : R₁.hilbert) :
    (eqToHom h).hilbertHom w = cast (congrArg AnRep.hilbert h) w := by subst h; rfl

universe u_cast in
private lemma cast_defeq_eq {α β : Sort u_cast} (h : α = β) (a : α) (b : β) (hab : HEq a b) :
    cast h a = b := by
  subst h; cases hab; rfl

private lemma cast_stine_tmul {A : CAlg.{u}} {X₁ X₂ : OCP.{u, v} A}
    (h : (stineObj A X₁).hilbert = (stineObj A X₂).hilbert) (hX : X₁ = X₂)
    (a : A) (v : X₁.space) :
    cast h (X₁.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      X₂.map.toStinespringSpace (a ⊗ₜ[ℂ] cast (congrArg OCP.space hX) v) := by
  subst hX; rfl

private lemma stinePullbackComponent_tmul {A' A : CAlg.{u}} (f : A' ⟶ A)
    (X : OCP.{u, v} A) (a' : A') (v : X.space) :
    let f' : A' →⋆ₐ[ℂ] A := f
    (stinePullbackComponent f X).hilbertHom
        (((ocpMap f).obj X).map.toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
      X.map.toStinespringSpace (f' a' ⊗ₜ[ℂ] v) :=
  stinePullbackHilbert_toStinespringSpace_tmul _ X.map a' v

private lemma counitAnRepComponent_tmul {A : CAlg.{u}} (R : AnRep.{u, v} A)
    (a : A) (v : R.base) :
    (counitAnRepComponent R).hilbertHom
        (((restAnRep A).obj R).map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      R.rep a (R.anchor v) :=
  counitAnchorMap_toStinespringSpace_tmul R a v

private lemma stine_id_core (A : CAlg.{u}) (X₀ : OCP.{u, v} A)
    (hAobj : (anRepMap (𝟙 A)).obj ((stineFunctor.{u, v} A).obj X₀) =
      (stineFunctor.{u, v} A).obj X₀)
    (hOobj : (ocpMap (𝟙 A)).obj X₀ = X₀) :
    stinePullbackComponent (𝟙 A) X₀ ≫ eqToHom hAobj =
      eqToHom (congrArg (stineFunctor.{u, v} A).obj hOobj) := by
  refine AnRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_) ?_
  · have hb1 : (stinePullbackComponent (𝟙 A) X₀ ≫ eqToHom hAobj).baseHom v = (v : X₀.space) := by
      change (eqToHom hAobj).baseHom ((stinePullbackComponent (𝟙 A) X₀).baseHom v) = v
      exact anRep_eqToHom_baseHom_apply hAobj _ (v : X₀.space) HEq.rfl
    have hb2 : (eqToHom (congrArg (stineFunctor.{u, v} A).obj hOobj)).baseHom v =
        (v : X₀.space) :=
      anRep_eqToHom_baseHom_apply _ v (v : X₀.space) HEq.rfl
    exact hb1.trans hb2.symm
  · refine clm_ext_stinespring ((ocpMap (𝟙 A)).obj X₀).map _ _ fun a v ↦ ?_
    let v' : X₀.space := v
    have hpull : (stinePullbackComponent (𝟙 A) X₀).hilbertHom
        (((ocpMap (𝟙 A)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v')) =
        X₀.map.toStinespringSpace (a ⊗ₜ[ℂ] v') :=
      stinePullbackComponent_tmul (𝟙 A) X₀ a v'
    have hh1 : (stinePullbackComponent (𝟙 A) X₀ ≫ eqToHom hAobj).hilbertHom
          (((ocpMap (𝟙 A)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
        X₀.map.toStinespringSpace (a ⊗ₜ[ℂ] v') := by
      change (eqToHom hAobj).hilbertHom ((stinePullbackComponent (𝟙 A) X₀).hilbertHom
        (((ocpMap (𝟙 A)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v'))) = _
      exact (anRep_eqToHom_hilbertHom' hAobj _).trans
        ((congrArg (cast (congrArg AnRep.hilbert hAobj)) hpull).trans
          (cast_defeq_eq _ _ _ HEq.rfl))
    have hh2 : (eqToHom (congrArg (stineFunctor.{u, v} A).obj hOobj)).hilbertHom
          (((ocpMap (𝟙 A)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
        X₀.map.toStinespringSpace (a ⊗ₜ[ℂ] v') := by
      have h0 := (anRep_eqToHom_hilbertHom' (congrArg (stineFunctor.{u, v} A).obj hOobj)
        (((ocpMap (𝟙 A)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v'))).trans
        (cast_stine_tmul _ hOobj a v')
      have hv : cast (congrArg OCP.space hOobj) v' = v' := cast_defeq_eq _ _ _ HEq.rfl
      exact h0.trans (congrArg (fun u ↦ X₀.map.toStinespringSpace (a ⊗ₜ[ℂ] u)) hv)
    exact hh1.trans hh2.symm

private lemma stine_comp_core {A B C : CAlg.{u}} (f : C ⟶ B) (g : B ⟶ A)
    (X₀ : OCP.{u, v} A)
    (hAobj : (anRepMap (f ≫ g)).obj ((stineFunctor.{u, v} A).obj X₀) =
      (anRepMap f).obj ((anRepMap g).obj ((stineFunctor.{u, v} A).obj X₀)))
    (hOobj : (ocpMap (f ≫ g)).obj X₀ = (ocpMap f).obj ((ocpMap g).obj X₀)) :
    stinePullbackComponent (f ≫ g) X₀ ≫ eqToHom hAobj =
      eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj) ≫
        stinePullbackComponent f ((ocpMap g).obj X₀) ≫
        (anRepMap f).map (stinePullbackComponent g X₀) := by
  refine AnRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_) ?_
  · have hb1 : (stinePullbackComponent (f ≫ g) X₀ ≫ eqToHom hAobj).baseHom v =
        (v : X₀.space) := by
      change (eqToHom hAobj).baseHom ((stinePullbackComponent (f ≫ g) X₀).baseHom v) = v
      exact anRep_eqToHom_baseHom_apply hAobj _ (v : X₀.space) HEq.rfl
    have hb2 : (eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj) ≫
          stinePullbackComponent f ((ocpMap g).obj X₀) ≫
          (anRepMap f).map (stinePullbackComponent g X₀)).baseHom v = (v : X₀.space) := by
      change ((anRepMap f).map (stinePullbackComponent g X₀)).baseHom
        ((stinePullbackComponent f ((ocpMap g).obj X₀)).baseHom
          ((eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj)).baseHom v)) = v
      exact anRep_eqToHom_baseHom_apply (congrArg (stineFunctor.{u, v} C).obj hOobj)
        v (v : X₀.space) HEq.rfl
    exact hb1.trans hb2.symm
  · refine clm_ext_stinespring ((ocpMap (f ≫ g)).obj X₀).map _ _ fun a v ↦ ?_
    let v' : X₀.space := v
    let fg' : C →⋆ₐ[ℂ] A := f ≫ g
    let f' : C →⋆ₐ[ℂ] B := f
    let g' : B →⋆ₐ[ℂ] A := g
    have hpull : (stinePullbackComponent (f ≫ g) X₀).hilbertHom
        (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v')) =
        X₀.map.toStinespringSpace (fg' a ⊗ₜ[ℂ] v') :=
      stinePullbackComponent_tmul (f ≫ g) X₀ a v'
    have hh1 : (stinePullbackComponent (f ≫ g) X₀ ≫ eqToHom hAobj).hilbertHom
          (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
        X₀.map.toStinespringSpace (fg' a ⊗ₜ[ℂ] v') := by
      change (eqToHom hAobj).hilbertHom ((stinePullbackComponent (f ≫ g) X₀).hilbertHom
        (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v'))) = _
      exact (anRep_eqToHom_hilbertHom' hAobj _).trans
        ((congrArg (cast (congrArg AnRep.hilbert hAobj)) hpull).trans
          (cast_defeq_eq _ _ _ HEq.rfl))
    have hh2 : (eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj) ≫
          stinePullbackComponent f ((ocpMap g).obj X₀) ≫
          (anRepMap f).map (stinePullbackComponent g X₀)).hilbertHom
          (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
        X₀.map.toStinespringSpace (fg' a ⊗ₜ[ℂ] v') := by
      change ((anRepMap f).map (stinePullbackComponent g X₀)).hilbertHom
        ((stinePullbackComponent f ((ocpMap g).obj X₀)).hilbertHom
          ((eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj)).hilbertHom
            (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v')))) = _
      let v1 : ((ocpMap f).obj ((ocpMap g).obj X₀)).space :=
        cast (congrArg OCP.space hOobj) (v' : ((ocpMap (f ≫ g)).obj X₀).space)
      have h0 : (eqToHom (congrArg (stineFunctor.{u, v} C).obj hOobj)).hilbertHom
            (((ocpMap (f ≫ g)).obj X₀).map.toStinespringSpace (a ⊗ₜ[ℂ] v')) =
          ((ocpMap f).obj ((ocpMap g).obj X₀)).map.toStinespringSpace (a ⊗ₜ[ℂ] v1) :=
        (anRep_eqToHom_hilbertHom' _ _).trans (cast_stine_tmul _ hOobj a v')
      have h1 : (stinePullbackComponent f ((ocpMap g).obj X₀)).hilbertHom
            (((ocpMap f).obj ((ocpMap g).obj X₀)).map.toStinespringSpace (a ⊗ₜ[ℂ] v1)) =
          ((ocpMap g).obj X₀).map.toStinespringSpace (f' a ⊗ₜ[ℂ] v1) :=
        stinePullbackComponent_tmul f ((ocpMap g).obj X₀) a v1
      have h2 : ((anRepMap f).map (stinePullbackComponent g X₀)).hilbertHom
            (((ocpMap g).obj X₀).map.toStinespringSpace (f' a ⊗ₜ[ℂ] v1)) =
          X₀.map.toStinespringSpace (g' (f' a) ⊗ₜ[ℂ] v1) :=
        stinePullbackComponent_tmul g X₀ (f' a) v1
      have hv1 : v1 = v' := cast_defeq_eq _ _ v' HEq.rfl
      have h3 : X₀.map.toStinespringSpace (g' (f' a) ⊗ₜ[ℂ] v1) =
          X₀.map.toStinespringSpace (fg' a ⊗ₜ[ℂ] v') := by
        change X₀.map.toStinespringSpace (fg' a ⊗ₜ[ℂ] v1) = _
        rw [hv1]
      exact (congrArg (fun z ↦
          ((anRepMap f).map (stinePullbackComponent g X₀)).hilbertHom
            ((stinePullbackComponent f ((ocpMap g).obj X₀)).hilbertHom z)) h0).trans
        ((congrArg ((anRepMap f).map (stinePullbackComponent g X₀)).hilbertHom h1).trans
          (h2.trans h3))
    exact hh1.trans hh2.symm

private lemma counit_nat_core {A B : CAlg.{u}} (f : B ⟶ A) (R₀ : AnRep.{u, v} A)
    (hnatObj : (restAnRep.{u, v} B).obj ((anRepMap f).obj R₀) =
      (ocpMap f).obj ((restAnRep A).obj R₀)) :
    counitAnRepComponent ((anRepMap f).obj R₀) =
      eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj) ≫
        stinePullbackComponent f ((restAnRep A).obj R₀) ≫
        (anRepMap f).map (counitAnRepComponent R₀) := by
  refine AnRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_) ?_
  · have hb1 : (counitAnRepComponent ((anRepMap f).obj R₀)).baseHom v = (v : R₀.base) := rfl
    have hb2 : (eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj) ≫
          stinePullbackComponent f ((restAnRep A).obj R₀) ≫
          (anRepMap f).map (counitAnRepComponent R₀)).baseHom v = (v : R₀.base) := by
      change ((anRepMap f).map (counitAnRepComponent R₀)).baseHom
        ((stinePullbackComponent f ((restAnRep A).obj R₀)).baseHom
          ((eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj)).baseHom v)) = v
      exact anRep_eqToHom_baseHom_apply (congrArg (stineFunctor.{u, v} B).obj hnatObj)
        v (v : R₀.base) HEq.rfl
    exact hb1.trans hb2.symm
  · refine clm_ext_stinespring ((restAnRep B).obj ((anRepMap f).obj R₀)).map _ _ fun a' v ↦ ?_
    let v' : R₀.base := v
    let f' : B →⋆ₐ[ℂ] A := f
    have hh1 : (counitAnRepComponent ((anRepMap f).obj R₀)).hilbertHom
          (((restAnRep B).obj ((anRepMap f).obj R₀)).map.toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
        R₀.rep (f' a') (R₀.anchor v') :=
      counitAnRepComponent_tmul ((anRepMap f).obj R₀) a' v'
    have hh2 : (eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj) ≫
          stinePullbackComponent f ((restAnRep A).obj R₀) ≫
          (anRepMap f).map (counitAnRepComponent R₀)).hilbertHom
          (((restAnRep B).obj ((anRepMap f).obj R₀)).map.toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
        R₀.rep (f' a') (R₀.anchor v') := by
      change ((anRepMap f).map (counitAnRepComponent R₀)).hilbertHom
        ((stinePullbackComponent f ((restAnRep A).obj R₀)).hilbertHom
          ((eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj)).hilbertHom
            (((restAnRep B).obj ((anRepMap f).obj R₀)).map.toStinespringSpace
              (a' ⊗ₜ[ℂ] v')))) = _
      let v1 : ((ocpMap f).obj ((restAnRep A).obj R₀)).space :=
        cast (congrArg OCP.space hnatObj)
          (v' : ((restAnRep B).obj ((anRepMap f).obj R₀)).space)
      have h0 : (eqToHom (congrArg (stineFunctor.{u, v} B).obj hnatObj)).hilbertHom
            (((restAnRep B).obj ((anRepMap f).obj R₀)).map.toStinespringSpace (a' ⊗ₜ[ℂ] v')) =
          ((ocpMap f).obj ((restAnRep A).obj R₀)).map.toStinespringSpace (a' ⊗ₜ[ℂ] v1) :=
        (anRep_eqToHom_hilbertHom' _ _).trans (cast_stine_tmul _ hnatObj a' v')
      have h1 : (stinePullbackComponent f ((restAnRep A).obj R₀)).hilbertHom
            (((ocpMap f).obj ((restAnRep A).obj R₀)).map.toStinespringSpace (a' ⊗ₜ[ℂ] v1)) =
          ((restAnRep A).obj R₀).map.toStinespringSpace (f' a' ⊗ₜ[ℂ] v1) :=
        stinePullbackComponent_tmul f ((restAnRep A).obj R₀) a' v1
      have h2 : ((anRepMap f).map (counitAnRepComponent R₀)).hilbertHom
            (((restAnRep A).obj R₀).map.toStinespringSpace (f' a' ⊗ₜ[ℂ] v1)) =
          R₀.rep (f' a') (R₀.anchor v1) :=
        counitAnRepComponent_tmul R₀ (f' a') v1
      have hv1 : v1 = v' := cast_defeq_eq _ _ v' HEq.rfl
      have h3 : R₀.rep (f' a') (R₀.anchor v1) = R₀.rep (f' a') (R₀.anchor v') :=
        congrArg (fun u ↦ R₀.rep (f' a') (R₀.anchor u)) hv1
      exact (congrArg (fun z ↦
          ((anRepMap f).map (counitAnRepComponent R₀)).hilbertHom
            ((stinePullbackComponent f ((restAnRep A).obj R₀)).hilbertHom z)) h0).trans
        ((congrArg ((anRepMap f).map (counitAnRepComponent R₀)).hilbertHom h1).trans
          (h2.trans h3))
    exact hh1.trans hh2.symm

/-- Identity coherence for oplax naturality of $\mathbf{Stine}$ (Theorem 5.8 step (iv)). -/
theorem stine_naturality_id (A : LocallyDiscrete CAlg.{u}ᵒᵖ) :
    NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
        (stineFunctor.{u, v} A.as.unop).toCatHom ◁
          AnRepFunctor.{u, v}.toOplaxFunctor'.mapId A =
      OCPFunctor.{u, v}.toOplaxFunctor'.mapId A ▷
          (stineFunctor.{u, v} A.as.unop).toCatHom ≫
        (λ_ (stineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
        (ρ_ (stineFunctor.{u, v} A.as.unop).toCatHom).inv := by
  have hidA : (anRepMap.{u, v} (𝟙 A.as).unop).toCatHom =
      𝟙 (Cat.of (AnRep.{u, v} A.as.unop)) :=
    AnRepFunctor.{u, v}.map_id A.as
  have hidO : (ocpMap.{u, v} (𝟙 A.as).unop).toCatHom =
      𝟙 (Cat.of (OCP.{u, v} A.as.unop)) :=
    OCPFunctor.{u, v}.map_id A.as
  change NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
      (stineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hidA =
    eqToHom hidO ▷ (stineFunctor.{u, v} A.as.unop).toCatHom ≫
      (λ_ (stineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
      (ρ_ (stineFunctor.{u, v} A.as.unop).toCatHom).inv
  apply Cat.Hom₂.ext
  ext X
  let X₀ : OCP.{u, v} A.as.unop := X
  let hAobj : (anRepMap (𝟙 A.as).unop).obj ((stineFunctor A.as.unop).obj X₀) =
      (stineFunctor A.as.unop).obj X₀ :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hidA) ((stineFunctor A.as.unop).obj X₀)
  let hOobj : (ocpMap (𝟙 A.as).unop).obj X₀ = X₀ :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hidO) X₀
  let M₁ : (stineFunctor A.as.unop).obj ((ocpMap (𝟙 A.as).unop).obj X₀) ⟶
      (stineFunctor A.as.unop).obj X₀ :=
    stinePullbackComponent (𝟙 A.as).unop X₀ ≫ eqToHom hAobj
  let M₂ : (stineFunctor A.as.unop).obj ((ocpMap (𝟙 A.as).unop).obj X₀) ⟶
      (stineFunctor A.as.unop).obj X₀ :=
    eqToHom (congrArg (stineFunctor A.as.unop).obj hOobj)
  have hL : (NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
      (stineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hidA).toNatTrans.app X = M₁ := by
    change stinePullbackComponent (𝟙 A.as).unop X₀ ≫
      (eqToHom hidA).toNatTrans.app ((stineFunctor A.as.unop).obj X₀) = M₁
    rw [Cat.eqToHom_app]
  have hR : (eqToHom hidO ▷ (stineFunctor.{u, v} A.as.unop).toCatHom ≫
      (λ_ (stineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
      (ρ_ (stineFunctor.{u, v} A.as.unop).toCatHom).inv).toNatTrans.app X = M₂ := by
    change (stineFunctor A.as.unop).map ((eqToHom hidO).toNatTrans.app X₀) ≫
      (λ_ (stineFunctor A.as.unop).toCatHom).hom.toNatTrans.app X₀ ≫
      (ρ_ (stineFunctor A.as.unop).toCatHom).inv.toNatTrans.app X₀ = M₂
    rw [Cat.eqToHom_app, eqToHom_map, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    simp only [eqToHom_refl]
    exact Category.comp_id _
  exact hL.trans ((stine_id_core A.as.unop X₀ hAobj hOobj).trans hR.symm)

/-- Composition coherence for oplax naturality of $\mathbf{Stine}$
(Theorem 5.8 step (iv)). -/
theorem stine_naturality_comp {A B C : LocallyDiscrete CAlg.{u}ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (f ≫ g).as.unop) ≫
        (stineFunctor.{u, v} A.as.unop).toCatHom ◁
          AnRepFunctor.{u, v}.toOplaxFunctor'.mapComp f g =
      OCPFunctor.{u, v}.toOplaxFunctor'.mapComp f g ▷
          (stineFunctor.{u, v} C.as.unop).toCatHom ≫
        (α_ (OCPFunctor.{u, v}.toOplaxFunctor'.map f)
          (OCPFunctor.{u, v}.toOplaxFunctor'.map g)
          (stineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
        OCPFunctor.{u, v}.toOplaxFunctor'.map f ◁
          NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} g.as.unop) ≫
        (α_ (OCPFunctor.{u, v}.toOplaxFunctor'.map f)
          (stineFunctor.{u, v} B.as.unop).toCatHom
          (AnRepFunctor.{u, v}.toOplaxFunctor'.map g)).inv ≫
        NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.as.unop) ▷
          AnRepFunctor.{u, v}.toOplaxFunctor'.map g ≫
        (α_ (stineFunctor.{u, v} A.as.unop).toCatHom
          (AnRepFunctor.{u, v}.toOplaxFunctor'.map f)
          (AnRepFunctor.{u, v}.toOplaxFunctor'.map g)).hom := by
  have hcompA : (anRepMap.{u, v} (f.as ≫ g.as).unop).toCatHom =
      (anRepMap f.as.unop).toCatHom ≫ (anRepMap g.as.unop).toCatHom :=
    AnRepFunctor.{u, v}.map_comp f.as g.as
  have hcompO : (ocpMap.{u, v} (f.as ≫ g.as).unop).toCatHom =
      (ocpMap f.as.unop).toCatHom ≫ (ocpMap g.as.unop).toCatHom :=
    OCPFunctor.{u, v}.map_comp f.as g.as
  change NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (f.as ≫ g.as).unop) ≫
      (stineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hcompA =
    eqToHom hcompO ▷ (stineFunctor.{u, v} C.as.unop).toCatHom ≫
      (α_ (ocpMap f.as.unop).toCatHom (ocpMap g.as.unop).toCatHom
        (stineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
      (ocpMap f.as.unop).toCatHom ◁ NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} g.as.unop) ≫
      (α_ (ocpMap f.as.unop).toCatHom (stineFunctor.{u, v} B.as.unop).toCatHom
        (anRepMap g.as.unop).toCatHom).inv ≫
      NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.as.unop) ▷ (anRepMap g.as.unop).toCatHom ≫
      (α_ (stineFunctor.{u, v} A.as.unop).toCatHom (anRepMap f.as.unop).toCatHom
        (anRepMap g.as.unop).toCatHom).hom
  apply Cat.Hom₂.ext
  ext X
  let X₀ : OCP.{u, v} A.as.unop := X
  let hAobj : (anRepMap (f.as ≫ g.as).unop).obj ((stineFunctor A.as.unop).obj X₀) =
      (anRepMap g.as.unop).obj ((anRepMap f.as.unop).obj ((stineFunctor A.as.unop).obj X₀)) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompA) ((stineFunctor A.as.unop).obj X₀)
  let hOobj : (ocpMap (f.as ≫ g.as).unop).obj X₀ =
      (ocpMap g.as.unop).obj ((ocpMap f.as.unop).obj X₀) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompO) X₀
  let M₁ : (stineFunctor C.as.unop).obj ((ocpMap (f.as ≫ g.as).unop).obj X₀) ⟶
      (anRepMap g.as.unop).obj ((anRepMap f.as.unop).obj ((stineFunctor A.as.unop).obj X₀)) :=
    stinePullbackComponent (f.as ≫ g.as).unop X₀ ≫ eqToHom hAobj
  let M₂ : (stineFunctor C.as.unop).obj ((ocpMap (f.as ≫ g.as).unop).obj X₀) ⟶
      (anRepMap g.as.unop).obj ((anRepMap f.as.unop).obj ((stineFunctor A.as.unop).obj X₀)) :=
    eqToHom (congrArg (stineFunctor C.as.unop).obj hOobj) ≫
      stinePullbackComponent g.as.unop ((ocpMap f.as.unop).obj X₀) ≫
      (anRepMap g.as.unop).map (stinePullbackComponent f.as.unop X₀)
  have hL : (NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} (f.as ≫ g.as).unop) ≫
      (stineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hcompA).toNatTrans.app X = M₁ := by
    change stinePullbackComponent (f.as ≫ g.as).unop X₀ ≫
      (eqToHom hcompA).toNatTrans.app ((stineFunctor A.as.unop).obj X₀) = M₁
    rw [Cat.eqToHom_app]
  have hR : (eqToHom hcompO ▷ (stineFunctor.{u, v} C.as.unop).toCatHom ≫
      (α_ (ocpMap f.as.unop).toCatHom (ocpMap g.as.unop).toCatHom
        (stineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
      (ocpMap f.as.unop).toCatHom ◁ NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} g.as.unop) ≫
      (α_ (ocpMap f.as.unop).toCatHom (stineFunctor.{u, v} B.as.unop).toCatHom
        (anRepMap g.as.unop).toCatHom).inv ≫
      NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.as.unop) ▷ (anRepMap g.as.unop).toCatHom ≫
      (α_ (stineFunctor.{u, v} A.as.unop).toCatHom (anRepMap f.as.unop).toCatHom
        (anRepMap g.as.unop).toCatHom).hom).toNatTrans.app X = M₂ := by
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
      Cat.eqToHom_app, eqToHom_map, NatTrans.toCatHom₂_toNatTrans, stinePullbackTrans_app]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact hL.trans ((stine_comp_core g.as.unop f.as.unop X₀ hAobj hOobj).trans hR.symm)

/-- Explicit oplax-natural transformation $\mathbf{Stine} : \mathbf{OCP} \Rightarrow
\mathbf{AnRep}$ constructed directly from `stinePullbackTrans` (Theorem 5.8 steps
(iii)–(iv)). -/
noncomputable def stineOplaxTrans :
    OCPFunctor.{u, v}.toOplaxFunctor' ⟶ AnRepFunctor.{u, v}.toOplaxFunctor' where
  app A := (stineFunctor.{u, v} A.as.unop).toCatHom
  naturality f := NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.as.unop)
  naturality_naturality {A B} {f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    bicategory
  naturality_id := stine_naturality_id
  naturality_comp := stine_naturality_comp

private lemma stineOplaxTrans_app (A : LocallyDiscrete CAlg.{u}ᵒᵖ) :
    stineOplaxTrans.{u, v}.app A = (stineFunctor.{u, v} A.as.unop).toCatHom := rfl

private lemma restAnRepStrongTrans_app (A : LocallyDiscrete CAlg.{u}ᵒᵖ) :
    restAnRepStrongTrans.{u, v}.app A = (restAnRep A.as.unop).toCatHom := rfl

private lemma restPAnRepStrongTrans_app (A : LocallyDiscrete CAlg.{u}ᵒᵖ) :
    restPAnRepStrongTrans.{u, v}.app A = (restPAnRep A.as.unop).toCatHom := rfl

private lemma restAnRep_map_toCLM {A : CAlg.{u}} {R S : AnRep.{u, v} A} (T : R ⟶ S) :
    ((restAnRep A).map T).toCLM = T.baseHom := rfl

private lemma restPAnRep_map_toCLM {A : CAlg.{u}} {R S : PAnRep.{u, v} A} (T : R ⟶ S) :
    ((restPAnRep A).map T).toOCPHom.toCLM = T.toAnRepHom.baseHom := rfl

/-- Component natural transformation of `pStineOplaxTrans` for preserving anchored representations
(Theorem 5.8 step (iii)). -/
noncomputable def pStinePullbackTrans {A' A : CAlg.{u}} (f : A' ⟶ A) :
    opStMap.{u, v} f ⋙ pStineFunctor A' ⟶ pStineFunctor A ⋙ pAnRepMap f where
  app X := ⟨stinePullbackComponent f X.1, isometry_id, stinePullbackHilbert_isometry f X.1.map⟩
  naturality {_X _Y} T := PAnRepHom.ext ((stinePullbackTrans f).naturality T.toOCPHom)

@[simp] theorem pStinePullbackTrans_app_toAnRepHom {A' A : CAlg.{u}} (f : A' ⟶ A)
    (X : OpSt.{u, v} A) :
    ((pStinePullbackTrans.{u, v} f).app X).toAnRepHom = stinePullbackComponent f X.1 := rfl

private lemma pAnRepMap_map_toAnRepHom {A' A : CAlg.{u}} (f : A' ⟶ A)
    {R S : PAnRep.{u, v} A} (T : R ⟶ S) :
    ((pAnRepMap f).map T).toAnRepHom = (anRepMap f).map T.toAnRepHom := rfl

private lemma pStineFunctor_map_toAnRepHom {A : CAlg.{u}} {X Y : OpSt.{u, v} A} (T : X ⟶ Y) :
    ((pStineFunctor.{u, v} A).map T).toAnRepHom = (stineFunctor A).map T.toOCPHom := rfl

/-- Identity coherence for oplax naturality of `pStineOplaxTrans`
(Theorem 5.8 step (iv)). -/
theorem pStine_naturality_id (A : LocallyDiscrete CAlg.{u}ᵒᵖ) :
    NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
        (pStineFunctor.{u, v} A.as.unop).toCatHom ◁
          PAnRepFunctor.{u, v}.toOplaxFunctor'.mapId A =
      OpStFunctor.{u, v}.toOplaxFunctor'.mapId A ▷
          (pStineFunctor.{u, v} A.as.unop).toCatHom ≫
        (λ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
        (ρ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).inv := by
  have hidPA : (pAnRepMap.{u, v} (𝟙 A.as).unop).toCatHom =
      𝟙 (Cat.of (PAnRep.{u, v} A.as.unop)) :=
    PAnRepFunctor.{u, v}.map_id A.as
  have hidOp : (opStMap.{u, v} (𝟙 A.as).unop).toCatHom =
      𝟙 (Cat.of (OpSt.{u, v} A.as.unop)) :=
    OpStFunctor.{u, v}.map_id A.as
  change NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
      (pStineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hidPA =
    eqToHom hidOp ▷ (pStineFunctor.{u, v} A.as.unop).toCatHom ≫
      (λ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
      (ρ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).inv
  apply Cat.Hom₂.ext
  ext X
  let X₀ : OpSt.{u, v} A.as.unop := X
  let hPAobj : (pAnRepMap (𝟙 A.as).unop).obj ((pStineFunctor A.as.unop).obj X₀) =
      (pStineFunctor A.as.unop).obj X₀ :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hidPA) ((pStineFunctor A.as.unop).obj X₀)
  let hOpobj : (opStMap (𝟙 A.as).unop).obj X₀ = X₀ :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hidOp) X₀
  let M₁ : (pStineFunctor A.as.unop).obj ((opStMap (𝟙 A.as).unop).obj X₀) ⟶
      (pStineFunctor A.as.unop).obj X₀ :=
    (pStinePullbackTrans (𝟙 A.as).unop).app X₀ ≫ eqToHom hPAobj
  let M₂ : (pStineFunctor A.as.unop).obj ((opStMap (𝟙 A.as).unop).obj X₀) ⟶
      (pStineFunctor A.as.unop).obj X₀ :=
    eqToHom (congrArg (pStineFunctor A.as.unop).obj hOpobj)
  have hL : (NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (𝟙 A.as).unop) ≫
      (pStineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hidPA).toNatTrans.app X = M₁ := by
    change (pStinePullbackTrans (𝟙 A.as).unop).app X₀ ≫
      (eqToHom hidPA).toNatTrans.app ((pStineFunctor A.as.unop).obj X₀) = M₁
    rw [Cat.eqToHom_app]
  have hR : (eqToHom hidOp ▷ (pStineFunctor.{u, v} A.as.unop).toCatHom ≫
      (λ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).hom ≫
      (ρ_ (pStineFunctor.{u, v} A.as.unop).toCatHom).inv).toNatTrans.app X = M₂ := by
    change (pStineFunctor A.as.unop).map ((eqToHom hidOp).toNatTrans.app X₀) ≫
      (λ_ (pStineFunctor A.as.unop).toCatHom).hom.toNatTrans.app X₀ ≫
      (ρ_ (pStineFunctor A.as.unop).toCatHom).inv.toNatTrans.app X₀ = M₂
    rw [Cat.eqToHom_app, eqToHom_map, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    simp only [eqToHom_refl]
    exact Category.comp_id _
  suffices hM : M₁ = M₂ from hL.trans (hM.trans hR.symm)
  refine PAnRepHom.ext ?_
  let hPAobj' : (anRepMap (𝟙 A.as).unop).obj ((stineFunctor A.as.unop).obj X₀.1) =
      (stineFunctor A.as.unop).obj X₀.1 := congrArg Subtype.val hPAobj
  let hOpobj' : (ocpMap (𝟙 A.as).unop).obj X₀.1 = X₀.1 := congrArg Subtype.val hOpobj
  have hM1 : M₁.toAnRepHom = stinePullbackComponent (𝟙 A.as).unop X₀.1 ≫ eqToHom hPAobj' := by
    change ((pStinePullbackTrans (𝟙 A.as).unop).app X₀ ≫ eqToHom hPAobj).toAnRepHom = _
    rw [pAnRep_comp_toAnRepHom, pAnRep_eqToHom_toAnRepHom, pStinePullbackTrans_app_toAnRepHom]
    rfl
  have hM2 : M₂.toAnRepHom = eqToHom (congrArg (stineFunctor A.as.unop).obj hOpobj') := by
    change (eqToHom (congrArg (pStineFunctor A.as.unop).obj hOpobj)).toAnRepHom = _
    rw [pAnRep_eqToHom_toAnRepHom]
    rfl
  exact hM1.trans ((stine_id_core A.as.unop X₀.1 hPAobj' hOpobj').trans hM2.symm)

/-- Composition coherence for oplax naturality of `pStineOplaxTrans`
(Theorem 5.8 step (iv)). -/
theorem pStine_naturality_comp {A B C : LocallyDiscrete CAlg.{u}ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (f ≫ g).as.unop) ≫
        (pStineFunctor.{u, v} A.as.unop).toCatHom ◁
          PAnRepFunctor.{u, v}.toOplaxFunctor'.mapComp f g =
      OpStFunctor.{u, v}.toOplaxFunctor'.mapComp f g ▷
          (pStineFunctor.{u, v} C.as.unop).toCatHom ≫
        (α_ (OpStFunctor.{u, v}.toOplaxFunctor'.map f)
          (OpStFunctor.{u, v}.toOplaxFunctor'.map g)
          (pStineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
        OpStFunctor.{u, v}.toOplaxFunctor'.map f ◁
          NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} g.as.unop) ≫
        (α_ (OpStFunctor.{u, v}.toOplaxFunctor'.map f)
          (pStineFunctor.{u, v} B.as.unop).toCatHom
          (PAnRepFunctor.{u, v}.toOplaxFunctor'.map g)).inv ≫
        NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f.as.unop) ▷
          PAnRepFunctor.{u, v}.toOplaxFunctor'.map g ≫
        (α_ (pStineFunctor.{u, v} A.as.unop).toCatHom
          (PAnRepFunctor.{u, v}.toOplaxFunctor'.map f)
          (PAnRepFunctor.{u, v}.toOplaxFunctor'.map g)).hom := by
  have hcompPA : (pAnRepMap.{u, v} (f.as ≫ g.as).unop).toCatHom =
      (pAnRepMap f.as.unop).toCatHom ≫ (pAnRepMap g.as.unop).toCatHom :=
    PAnRepFunctor.{u, v}.map_comp f.as g.as
  have hcompOp : (opStMap.{u, v} (f.as ≫ g.as).unop).toCatHom =
      (opStMap f.as.unop).toCatHom ≫ (opStMap g.as.unop).toCatHom :=
    OpStFunctor.{u, v}.map_comp f.as g.as
  change NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (f.as ≫ g.as).unop) ≫
      (pStineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hcompPA =
    eqToHom hcompOp ▷ (pStineFunctor.{u, v} C.as.unop).toCatHom ≫
      (α_ (opStMap f.as.unop).toCatHom (opStMap g.as.unop).toCatHom
        (pStineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
      (opStMap f.as.unop).toCatHom ◁ NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} g.as.unop) ≫
      (α_ (opStMap f.as.unop).toCatHom (pStineFunctor.{u, v} B.as.unop).toCatHom
        (pAnRepMap g.as.unop).toCatHom).inv ≫
      NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f.as.unop) ▷ (pAnRepMap g.as.unop).toCatHom ≫
      (α_ (pStineFunctor.{u, v} A.as.unop).toCatHom (pAnRepMap f.as.unop).toCatHom
        (pAnRepMap g.as.unop).toCatHom).hom
  apply Cat.Hom₂.ext
  ext X
  let X₀ : OpSt.{u, v} A.as.unop := X
  let hPAobj : (pAnRepMap (f.as ≫ g.as).unop).obj ((pStineFunctor A.as.unop).obj X₀) =
      (pAnRepMap g.as.unop).obj ((pAnRepMap f.as.unop).obj ((pStineFunctor A.as.unop).obj X₀)) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompPA) ((pStineFunctor A.as.unop).obj X₀)
  let hOpobj : (opStMap (f.as ≫ g.as).unop).obj X₀ =
      (opStMap g.as.unop).obj ((opStMap f.as.unop).obj X₀) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompOp) X₀
  let M₁ : (pStineFunctor C.as.unop).obj ((opStMap (f.as ≫ g.as).unop).obj X₀) ⟶
      (pAnRepMap g.as.unop).obj
        ((pAnRepMap f.as.unop).obj ((pStineFunctor A.as.unop).obj X₀)) :=
    (pStinePullbackTrans (f.as ≫ g.as).unop).app X₀ ≫ eqToHom hPAobj
  let M₂ : (pStineFunctor C.as.unop).obj ((opStMap (f.as ≫ g.as).unop).obj X₀) ⟶
      (pAnRepMap g.as.unop).obj
        ((pAnRepMap f.as.unop).obj ((pStineFunctor A.as.unop).obj X₀)) :=
    eqToHom (congrArg (pStineFunctor C.as.unop).obj hOpobj) ≫
      (pStinePullbackTrans g.as.unop).app ((opStMap f.as.unop).obj X₀) ≫
      (pAnRepMap g.as.unop).map ((pStinePullbackTrans f.as.unop).app X₀)
  have hL : (NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} (f.as ≫ g.as).unop) ≫
      (pStineFunctor.{u, v} A.as.unop).toCatHom ◁ eqToHom hcompPA).toNatTrans.app X = M₁ := by
    change (pStinePullbackTrans (f.as ≫ g.as).unop).app X₀ ≫
      (eqToHom hcompPA).toNatTrans.app ((pStineFunctor A.as.unop).obj X₀) = M₁
    rw [Cat.eqToHom_app]
  have hR : (eqToHom hcompOp ▷ (pStineFunctor.{u, v} C.as.unop).toCatHom ≫
      (α_ (opStMap f.as.unop).toCatHom (opStMap g.as.unop).toCatHom
        (pStineFunctor.{u, v} C.as.unop).toCatHom).hom ≫
      (opStMap f.as.unop).toCatHom ◁ NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} g.as.unop) ≫
      (α_ (opStMap f.as.unop).toCatHom (pStineFunctor.{u, v} B.as.unop).toCatHom
        (pAnRepMap g.as.unop).toCatHom).inv ≫
      NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f.as.unop) ▷ (pAnRepMap g.as.unop).toCatHom ≫
      (α_ (pStineFunctor.{u, v} A.as.unop).toCatHom (pAnRepMap f.as.unop).toCatHom
        (pAnRepMap g.as.unop).toCatHom).hom).toNatTrans.app X = M₂ := by
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
      Cat.eqToHom_app, eqToHom_map, NatTrans.toCatHom₂_toNatTrans]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  suffices hM : M₁ = M₂ from hL.trans (hM.trans hR.symm)
  refine PAnRepHom.ext ?_
  let hPAobj' : (anRepMap (f.as ≫ g.as).unop).obj ((stineFunctor A.as.unop).obj X₀.1) =
      (anRepMap g.as.unop).obj ((anRepMap f.as.unop).obj ((stineFunctor A.as.unop).obj X₀.1)) :=
    congrArg Subtype.val hPAobj
  let hOpobj' : (ocpMap (f.as ≫ g.as).unop).obj X₀.1 =
      (ocpMap g.as.unop).obj ((ocpMap f.as.unop).obj X₀.1) :=
    congrArg Subtype.val hOpobj
  have hM1 : M₁.toAnRepHom =
      stinePullbackComponent (f.as ≫ g.as).unop X₀.1 ≫ eqToHom hPAobj' := by
    change ((pStinePullbackTrans (f.as ≫ g.as).unop).app X₀ ≫ eqToHom hPAobj).toAnRepHom = _
    rw [pAnRep_comp_toAnRepHom, pAnRep_eqToHom_toAnRepHom, pStinePullbackTrans_app_toAnRepHom]
    rfl
  have hM2 : M₂.toAnRepHom =
      eqToHom (congrArg (stineFunctor C.as.unop).obj hOpobj') ≫
        stinePullbackComponent g.as.unop ((ocpMap f.as.unop).obj X₀.1) ≫
        (anRepMap g.as.unop).map (stinePullbackComponent f.as.unop X₀.1) := by
    change (eqToHom (congrArg (pStineFunctor C.as.unop).obj hOpobj) ≫
        (pStinePullbackTrans g.as.unop).app ((opStMap f.as.unop).obj X₀) ≫
        (pAnRepMap g.as.unop).map ((pStinePullbackTrans f.as.unop).app X₀)).toAnRepHom = _
    rw [pAnRep_comp_toAnRepHom, pAnRep_comp_toAnRepHom, pAnRep_eqToHom_toAnRepHom,
      pAnRepMap_map_toAnRepHom, pStinePullbackTrans_app_toAnRepHom,
      pStinePullbackTrans_app_toAnRepHom]
    rfl
  exact hM1.trans ((stine_comp_core g.as.unop f.as.unop X₀.1 hPAobj' hOpobj').trans hM2.symm)

/-- Restricted oplax-natural transformation $\mathbf{Stine} : \mathbf{OpSt} \Rightarrow
\mathbf{PAnRep}$ (Theorem 5.8 steps (iii)–(iv)). -/
noncomputable def pStineOplaxTrans :
    OpStFunctor.{u, v}.toOplaxFunctor' ⟶ PAnRepFunctor.{u, v}.toOplaxFunctor' where
  app A := (pStineFunctor.{u, v} A.as.unop).toCatHom
  naturality f := NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f.as.unop)
  naturality_naturality {A B} {f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    bicategory
  naturality_id := pStine_naturality_id
  naturality_comp := pStine_naturality_comp

/-- Modification naturality for the counit $m : \mathbf{Stine} \circ \mathbf{rest} \Rrightarrow
\mathrm{id}_{\mathbf{AnRep}}$ (Equation (5.50), Theorem 5.8 step (vi)). -/
theorem counit_mod_naturality {A B : CAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    AnRepFunctor.{u, v}.toOplaxFunctor'.map ⟨f⟩ ◁
        (counitAnRep.{u, v} B.unop).toCatHom₂ ≫
      (OplaxTrans.id AnRepFunctor.{u, v}.toOplaxFunctor').naturality ⟨f⟩ =
    (restAnRepStrongTrans.{u, v}.toOplax ≫ stineOplaxTrans.{u, v}).naturality ⟨f⟩ ≫
      (counitAnRep.{u, v} A.unop).toCatHom₂ ▷
        AnRepFunctor.{u, v}.toOplaxFunctor'.map ⟨f⟩ := by
  have hnat : (anRepMap f.unop).toCatHom ≫ (restAnRep B.unop).toCatHom =
      (restAnRep A.unop).toCatHom ≫ (ocpMap f.unop).toCatHom := by
    apply Cat.ext
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    exact (restAnRep_natural.{u, v} f.unop).symm
  change (anRepMap f.unop).toCatHom ◁ (counitAnRep.{u, v} B.unop).toCatHom₂ ≫
      ((ρ_ (anRepMap f.unop).toCatHom).hom ≫ (λ_ (anRepMap f.unop).toCatHom).inv) =
    ((α_ (anRepMap f.unop).toCatHom (restAnRep B.unop).toCatHom
        (stineFunctor.{u, v} B.unop).toCatHom).inv ≫
      eqToHom hnat ▷ (stineFunctor.{u, v} B.unop).toCatHom ≫
      (α_ (restAnRep A.unop).toCatHom (ocpMap f.unop).toCatHom
        (stineFunctor.{u, v} B.unop).toCatHom).hom ≫
      (restAnRep A.unop).toCatHom ◁
        NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.unop) ≫
      (α_ (restAnRep A.unop).toCatHom (stineFunctor.{u, v} A.unop).toCatHom
        (anRepMap f.unop).toCatHom).inv) ≫
      (counitAnRep.{u, v} A.unop).toCatHom₂ ▷ (anRepMap f.unop).toCatHom
  apply Cat.Hom₂.ext
  ext R
  let R₀ : AnRep.{u, v} A.unop := R
  let hnatObj : (restAnRep B.unop).obj ((anRepMap f.unop).obj R₀) =
      (ocpMap f.unop).obj ((restAnRep A.unop).obj R₀) :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hnat) R₀
  let M₁ : (stineFunctor B.unop).obj ((restAnRep B.unop).obj ((anRepMap f.unop).obj R₀)) ⟶
      (anRepMap f.unop).obj R₀ :=
    counitAnRepComponent ((anRepMap f.unop).obj R₀)
  let M₂ : (stineFunctor B.unop).obj ((restAnRep B.unop).obj ((anRepMap f.unop).obj R₀)) ⟶
      (anRepMap f.unop).obj R₀ :=
    eqToHom (congrArg (stineFunctor B.unop).obj hnatObj) ≫
      stinePullbackComponent f.unop ((restAnRep A.unop).obj R₀) ≫
      (anRepMap f.unop).map (counitAnRepComponent R₀)
  have hL : ((anRepMap f.unop).toCatHom ◁ (counitAnRep.{u, v} B.unop).toCatHom₂ ≫
      ((ρ_ (anRepMap f.unop).toCatHom).hom ≫
        (λ_ (anRepMap f.unop).toCatHom).inv)).toNatTrans.app R = M₁ := by
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
      Cat.leftUnitor_inv_app, Functor.toCatHom_toFunctor, NatTrans.toCatHom₂_toNatTrans,
      counitAnRep_app]
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  have hR : (((α_ (anRepMap f.unop).toCatHom (restAnRep B.unop).toCatHom
        (stineFunctor.{u, v} B.unop).toCatHom).inv ≫
      eqToHom hnat ▷ (stineFunctor.{u, v} B.unop).toCatHom ≫
      (α_ (restAnRep A.unop).toCatHom (ocpMap f.unop).toCatHom
        (stineFunctor.{u, v} B.unop).toCatHom).hom ≫
      (restAnRep A.unop).toCatHom ◁
        NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f.unop) ≫
      (α_ (restAnRep A.unop).toCatHom (stineFunctor.{u, v} A.unop).toCatHom
        (anRepMap f.unop).toCatHom).inv) ≫
      (counitAnRep.{u, v} A.unop).toCatHom₂ ▷ (anRepMap f.unop).toCatHom).toNatTrans.app R =
      M₂ := by
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Functor.toCatHom_toFunctor, Cat.eqToHom_app, eqToHom_map,
      NatTrans.toCatHom₂_toNatTrans, counitAnRep_app, stinePullbackTrans_app]
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  exact hL.trans ((counit_nat_core f.unop R₀ hnatObj).trans hR.symm)

/-- Counit modification $m : \mathbf{Stine} \circ \mathbf{rest} \Rrightarrow
\mathrm{id}_{\mathbf{AnRep}}$ (Equation (5.50), Theorem 5.8 step (vi)). -/
noncomputable def counitMod :
    restAnRepStrongTrans.{u, v}.toOplax ≫ stineOplaxTrans.{u, v} ⟶
      𝟙 AnRepFunctor.{u, v}.toOplaxFunctor' where
  as := {
    app A := (counitAnRep.{u, v} A.as.unop).toCatHom₂
    naturality {A B} f := by
      obtain ⟨A⟩ := A; obtain ⟨B⟩ := B; obtain ⟨f⟩ := f
      exact counit_mod_naturality f }

/-- Restricted counit modification $m : \mathbf{Stine} \circ \mathbf{rest} \Rrightarrow
\mathrm{id}_{\mathbf{PAnRep}}$ (Theorem 5.8 step (vi)). -/
noncomputable def pCounitMod :
    restPAnRepStrongTrans.{u, v}.toOplax ≫ pStineOplaxTrans.{u, v} ⟶
      𝟙 PAnRepFunctor.{u, v}.toOplaxFunctor' where
  as := {
    app A := (counitPAnRep.{u, v} A.as.unop).toCatHom₂
    naturality {A B} f := by
      rcases A with ⟨A₀⟩; rcases B with ⟨B₀⟩; rcases f with ⟨f₀⟩
      have hnat : (pAnRepMap f₀.unop).toCatHom ≫ (restPAnRep B₀.unop).toCatHom =
          (restPAnRep A₀.unop).toCatHom ≫ (opStMap f₀.unop).toCatHom := by
        apply Cat.ext
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
        exact (restPAnRep_natural.{u, v} f₀.unop).symm
      change (pAnRepMap f₀.unop).toCatHom ◁ (counitPAnRep.{u, v} B₀.unop).toCatHom₂ ≫
          ((ρ_ (pAnRepMap f₀.unop).toCatHom).hom ≫ (λ_ (pAnRepMap f₀.unop).toCatHom).inv) =
        ((α_ (pAnRepMap f₀.unop).toCatHom (restPAnRep B₀.unop).toCatHom
            (pStineFunctor.{u, v} B₀.unop).toCatHom).inv ≫
          eqToHom hnat ▷ (pStineFunctor.{u, v} B₀.unop).toCatHom ≫
          (α_ (restPAnRep A₀.unop).toCatHom (opStMap f₀.unop).toCatHom
            (pStineFunctor.{u, v} B₀.unop).toCatHom).hom ≫
          (restPAnRep A₀.unop).toCatHom ◁
            NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f₀.unop) ≫
          (α_ (restPAnRep A₀.unop).toCatHom (pStineFunctor.{u, v} A₀.unop).toCatHom
            (pAnRepMap f₀.unop).toCatHom).inv) ≫
          (counitPAnRep.{u, v} A₀.unop).toCatHom₂ ▷ (pAnRepMap f₀.unop).toCatHom
      apply Cat.Hom₂.ext
      ext R
      let R₀ : PAnRep.{u, v} A₀.unop := R
      let hnatObj : (restPAnRep B₀.unop).obj ((pAnRepMap f₀.unop).obj R₀) =
          (opStMap f₀.unop).obj ((restPAnRep A₀.unop).obj R₀) :=
        Functor.congr_obj (congrArg Cat.Hom.toFunctor hnat) R₀
      let M₁ : (pStineFunctor B₀.unop).obj
            ((restPAnRep B₀.unop).obj ((pAnRepMap f₀.unop).obj R₀)) ⟶
          (pAnRepMap f₀.unop).obj R₀ :=
        (counitPAnRep B₀.unop).app ((pAnRepMap f₀.unop).obj R₀)
      let M₂ : (pStineFunctor B₀.unop).obj
            ((restPAnRep B₀.unop).obj ((pAnRepMap f₀.unop).obj R₀)) ⟶
          (pAnRepMap f₀.unop).obj R₀ :=
        eqToHom (congrArg (pStineFunctor B₀.unop).obj hnatObj) ≫
          (pStinePullbackTrans f₀.unop).app ((restPAnRep A₀.unop).obj R₀) ≫
          (pAnRepMap f₀.unop).map ((counitPAnRep A₀.unop).app R₀)
      have hL : ((pAnRepMap f₀.unop).toCatHom ◁ (counitPAnRep.{u, v} B₀.unop).toCatHom₂ ≫
          ((ρ_ (pAnRepMap f₀.unop).toCatHom).hom ≫
            (λ_ (pAnRepMap f₀.unop).toCatHom).inv)).toNatTrans.app R = M₁ := by
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
          Cat.leftUnitor_inv_app, Functor.toCatHom_toFunctor, NatTrans.toCatHom₂_toNatTrans]
        simp only [eqToHom_refl, Category.comp_id]
        rfl
      have hR : (((α_ (pAnRepMap f₀.unop).toCatHom (restPAnRep B₀.unop).toCatHom
            (pStineFunctor.{u, v} B₀.unop).toCatHom).inv ≫
          eqToHom hnat ▷ (pStineFunctor.{u, v} B₀.unop).toCatHom ≫
          (α_ (restPAnRep A₀.unop).toCatHom (opStMap f₀.unop).toCatHom
            (pStineFunctor.{u, v} B₀.unop).toCatHom).hom ≫
          (restPAnRep A₀.unop).toCatHom ◁
            NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f₀.unop) ≫
          (α_ (restPAnRep A₀.unop).toCatHom (pStineFunctor.{u, v} A₀.unop).toCatHom
            (pAnRepMap f₀.unop).toCatHom).inv) ≫
          (counitPAnRep.{u, v} A₀.unop).toCatHom₂ ▷ (pAnRepMap f₀.unop).toCatHom).toNatTrans.app
          R = M₂ := by
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app,
          Functor.toCatHom_toFunctor, Cat.eqToHom_app, eqToHom_map,
          NatTrans.toCatHom₂_toNatTrans]
        simp only [eqToHom_refl, Category.id_comp]
        rfl
      suffices hM : M₁ = M₂ from hL.trans (hM.trans hR.symm)
      refine PAnRepHom.ext ?_
      let hnatObj' : (restAnRep B₀.unop).obj ((anRepMap f₀.unop).obj R₀.1) =
          (ocpMap f₀.unop).obj ((restAnRep A₀.unop).obj R₀.1) :=
        congrArg Subtype.val hnatObj
      have hM1 : M₁.toAnRepHom = counitAnRepComponent ((anRepMap f₀.unop).obj R₀.1) := rfl
      have hM2 : M₂.toAnRepHom =
          eqToHom (congrArg (stineFunctor B₀.unop).obj hnatObj') ≫
            stinePullbackComponent f₀.unop ((restAnRep A₀.unop).obj R₀.1) ≫
            (anRepMap f₀.unop).map (counitAnRepComponent R₀.1) := by
        change (eqToHom (congrArg (pStineFunctor B₀.unop).obj hnatObj) ≫
            (pStinePullbackTrans f₀.unop).app ((restPAnRep A₀.unop).obj R₀) ≫
            (pAnRepMap f₀.unop).map ((counitPAnRep A₀.unop).app R₀)).toAnRepHom = _
        rw [pAnRep_comp_toAnRepHom, pAnRep_comp_toAnRepHom, pAnRep_eqToHom_toAnRepHom,
          pAnRepMap_map_toAnRepHom, pStinePullbackTrans_app_toAnRepHom, counitPAnRep_app_toAnRepHom]
        rfl
      exact hM1.trans ((counit_nat_core f₀.unop R₀.1 hnatObj').trans hM2.symm) }

/-- Step (vii) in the functor 2-category (Equation (5.53)):
$\mathbf{rest} \circ \mathbf{Stine} = \mathrm{id}_{\mathbf{OCP}}$. -/
theorem stine_comp_rest_eq :
    stineOplaxTrans.{u, v} ≫ restAnRepStrongTrans.{u, v}.toOplax =
      𝟙 OCPFunctor.{u, v}.toOplaxFunctor' := by
  refine oplaxTrans_ext (fun A ↦ ?_) (fun {A B} f ↦ ?_)
  · rcases A with ⟨A₀⟩
    apply Cat.ext
    rw [OplaxTrans.categoryStruct_comp_app, StrongTrans.toOplax_app,
      OplaxTrans.categoryStruct_id_app, stineOplaxTrans_app, restAnRepStrongTrans_app]
    change ((stineFunctor.{u, v} A₀.unop).toCatHom ≫ (restAnRep A₀.unop).toCatHom).toFunctor =
      (𝟭 (OCP.{u, v} A₀.unop)).toCatHom.toFunctor
    rw [Cat.Hom.comp_toFunctor]
    exact restAnRep_comp_stineFunctor.{u, v} A₀.unop
  · rcases A with ⟨A₀⟩; rcases B with ⟨B₀⟩; rcases f with ⟨f₀⟩
    have hcompA : (stineFunctor.{u, v} A₀.unop).toCatHom ≫ (restAnRep A₀.unop).toCatHom =
        𝟙 (Cat.of (OCP.{u, v} A₀.unop)) := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor]
      exact restAnRep_comp_stineFunctor.{u, v} A₀.unop
    have hcompB : (stineFunctor.{u, v} B₀.unop).toCatHom ≫ (restAnRep B₀.unop).toCatHom =
        𝟙 (Cat.of (OCP.{u, v} B₀.unop)) := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor]
      exact restAnRep_comp_stineFunctor.{u, v} B₀.unop
    have hR : (ocpMap f₀.unop).toCatHom ≫ ((stineFunctor.{u, v} B₀.unop).toCatHom ≫
        (restAnRep B₀.unop).toCatHom) =
        (ocpMap f₀.unop).toCatHom ≫ 𝟙 (Cat.of (OCP.{u, v} B₀.unop)) :=
      congrArg ((ocpMap f₀.unop).toCatHom ≫ ·) hcompB
    have hL : ((stineFunctor.{u, v} A₀.unop).toCatHom ≫ (restAnRep A₀.unop).toCatHom) ≫
        (ocpMap f₀.unop).toCatHom =
        𝟙 (Cat.of (OCP.{u, v} A₀.unop)) ≫ (ocpMap f₀.unop).toCatHom :=
      congrArg (· ≫ (ocpMap f₀.unop).toCatHom) hcompA
    have hnat : (anRepMap f₀.unop).toCatHom ≫ (restAnRep B₀.unop).toCatHom =
        (restAnRep A₀.unop).toCatHom ≫ (ocpMap f₀.unop).toCatHom := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restAnRep_natural.{u, v} f₀.unop).symm
    change ((α_ (ocpMap f₀.unop).toCatHom (stineFunctor.{u, v} B₀.unop).toCatHom
          (restAnRep B₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f₀.unop) ▷ (restAnRep B₀.unop).toCatHom ≫
        (α_ (stineFunctor.{u, v} A₀.unop).toCatHom (anRepMap f₀.unop).toCatHom
          (restAnRep B₀.unop).toCatHom).hom ≫
        (stineFunctor.{u, v} A₀.unop).toCatHom ◁ eqToHom hnat ≫
        (α_ (stineFunctor.{u, v} A₀.unop).toCatHom (restAnRep A₀.unop).toCatHom
          (ocpMap f₀.unop).toCatHom).inv) ≫ eqToHom hL =
      eqToHom hR ≫
        ((ρ_ (ocpMap f₀.unop).toCatHom).hom ≫ (λ_ (ocpMap f₀.unop).toCatHom).inv)
    apply Cat.Hom₂.ext
    ext X
    let X₀ : OCP.{u, v} A₀.unop := X
    let hM1cod : (restAnRep B₀.unop).obj ((anRepMap f₀.unop).obj ((stineFunctor A₀.unop).obj X₀)) =
        (ocpMap f₀.unop).obj ((Cat.Hom.toFunctor (𝟙 (Cat.of (OCP.{u, v} A₀.unop)))).obj X₀) :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor hnat) ((stineFunctor A₀.unop).obj X₀)).trans
        (congrArg (ocpMap f₀.unop).obj (Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompA) X₀))
    let M₁ : ((ocpMap f₀.unop).toCatHom ≫ ((stineFunctor B₀.unop).toCatHom ≫
          (restAnRep B₀.unop).toCatHom)).toFunctor.obj X ⟶
        (𝟙 (Cat.of (OCP.{u, v} A₀.unop)) ≫ (ocpMap f₀.unop).toCatHom).toFunctor.obj X :=
      (restAnRep B₀.unop).map (stinePullbackComponent f₀.unop X₀) ≫ eqToHom hM1cod
    let M₂ : ((ocpMap f₀.unop).toCatHom ≫ ((stineFunctor B₀.unop).toCatHom ≫
          (restAnRep B₀.unop).toCatHom)).toFunctor.obj X ⟶
        (𝟙 (Cat.of (OCP.{u, v} A₀.unop)) ≫ (ocpMap f₀.unop).toCatHom).toFunctor.obj X :=
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hR) X)
    have h1 : (((α_ (ocpMap f₀.unop).toCatHom (stineFunctor.{u, v} B₀.unop).toCatHom
          (restAnRep B₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (stinePullbackTrans.{u, v} f₀.unop) ▷ (restAnRep B₀.unop).toCatHom ≫
        (α_ (stineFunctor.{u, v} A₀.unop).toCatHom (anRepMap f₀.unop).toCatHom
          (restAnRep B₀.unop).toCatHom).hom ≫
        (stineFunctor.{u, v} A₀.unop).toCatHom ◁ eqToHom hnat ≫
        (α_ (stineFunctor.{u, v} A₀.unop).toCatHom (restAnRep A₀.unop).toCatHom
          (ocpMap f₀.unop).toCatHom).inv) ≫ eqToHom hL).toNatTrans.app X = M₁ := by
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        Functor.toCatHom_toFunctor, Cat.eqToHom_app,
        NatTrans.toCatHom₂_toNatTrans, stinePullbackTrans_app]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have h2 : (eqToHom hR ≫
        ((ρ_ (ocpMap f₀.unop).toCatHom).hom ≫ (λ_ (ocpMap f₀.unop).toCatHom).inv)).toNatTrans.app
        X = M₂ := by
      simp only [Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app,
        Functor.toCatHom_toFunctor, Cat.eqToHom_app]
      simp only [eqToHom_refl, Category.comp_id]
      rfl
    suffices hM : M₁ = M₂ from h1.trans (hM.trans h2.symm)
    refine OCPHom.ext (ContinuousLinearMap.ext fun v ↦ ?_)
    have hb1 : M₁.toCLM v = (v : X₀.space) := by
      change (eqToHom hM1cod).toCLM
        (((restAnRep B₀.unop).map (stinePullbackComponent f₀.unop X₀)).toCLM v) = _
      rw [ocp_eqToHom_toCLM]
      exact cast_defeq_eq _ _ (v : X₀.space) HEq.rfl
    have hb2 : M₂.toCLM v = (v : X₀.space) := by
      dsimp only [M₂]
      rw [ocp_eqToHom_toCLM]
      exact cast_defeq_eq _ _ (v : X₀.space) HEq.rfl
    exact hb1.trans hb2.symm

/-- Restricted Step (vii) in the functor 2-category (Equation (5.53)):
$\mathbf{rest} \circ \mathbf{Stine} = \mathrm{id}_{\mathbf{OpSt}}$. -/
theorem pStine_comp_rest_eq :
    pStineOplaxTrans.{u, v} ≫ restPAnRepStrongTrans.{u, v}.toOplax =
      𝟙 OpStFunctor.{u, v}.toOplaxFunctor' := by
  refine oplaxTrans_ext (fun A ↦ ?_) (fun {A B} f ↦ ?_)
  · rcases A with ⟨A₀⟩
    apply Cat.ext
    rw [OplaxTrans.categoryStruct_comp_app, StrongTrans.toOplax_app,
      OplaxTrans.categoryStruct_id_app]
    change ((pStineFunctor.{u, v} A₀.unop).toCatHom ≫ (restPAnRep A₀.unop).toCatHom).toFunctor =
      (𝟭 (OpSt.{u, v} A₀.unop)).toCatHom.toFunctor
    rw [Cat.Hom.comp_toFunctor]
    exact restPAnRep_comp_pStineFunctor.{u, v} A₀.unop
  · rcases A with ⟨A₀⟩; rcases B with ⟨B₀⟩; rcases f with ⟨f₀⟩
    have hcompA : (pStineFunctor.{u, v} A₀.unop).toCatHom ≫ (restPAnRep A₀.unop).toCatHom =
        𝟙 (Cat.of (OpSt.{u, v} A₀.unop)) := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor]
      exact restPAnRep_comp_pStineFunctor.{u, v} A₀.unop
    have hcompB : (pStineFunctor.{u, v} B₀.unop).toCatHom ≫ (restPAnRep B₀.unop).toCatHom =
        𝟙 (Cat.of (OpSt.{u, v} B₀.unop)) := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor]
      exact restPAnRep_comp_pStineFunctor.{u, v} B₀.unop
    have hR : (opStMap f₀.unop).toCatHom ≫ ((pStineFunctor.{u, v} B₀.unop).toCatHom ≫
        (restPAnRep B₀.unop).toCatHom) =
        (opStMap f₀.unop).toCatHom ≫ 𝟙 (Cat.of (OpSt.{u, v} B₀.unop)) :=
      congrArg ((opStMap f₀.unop).toCatHom ≫ ·) hcompB
    have hL : ((pStineFunctor.{u, v} A₀.unop).toCatHom ≫ (restPAnRep A₀.unop).toCatHom) ≫
        (opStMap f₀.unop).toCatHom =
        𝟙 (Cat.of (OpSt.{u, v} A₀.unop)) ≫ (opStMap f₀.unop).toCatHom :=
      congrArg (· ≫ (opStMap f₀.unop).toCatHom) hcompA
    have hnat : (pAnRepMap f₀.unop).toCatHom ≫ (restPAnRep B₀.unop).toCatHom =
        (restPAnRep A₀.unop).toCatHom ≫ (opStMap f₀.unop).toCatHom := by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restPAnRep_natural.{u, v} f₀.unop).symm
    change ((α_ (opStMap f₀.unop).toCatHom (pStineFunctor.{u, v} B₀.unop).toCatHom
          (restPAnRep B₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f₀.unop) ▷
          (restPAnRep B₀.unop).toCatHom ≫
        (α_ (pStineFunctor.{u, v} A₀.unop).toCatHom (pAnRepMap f₀.unop).toCatHom
          (restPAnRep B₀.unop).toCatHom).hom ≫
        (pStineFunctor.{u, v} A₀.unop).toCatHom ◁ eqToHom hnat ≫
        (α_ (pStineFunctor.{u, v} A₀.unop).toCatHom (restPAnRep A₀.unop).toCatHom
          (opStMap f₀.unop).toCatHom).inv) ≫ eqToHom hL =
      eqToHom hR ≫
        ((ρ_ (opStMap f₀.unop).toCatHom).hom ≫ (λ_ (opStMap f₀.unop).toCatHom).inv)
    apply Cat.Hom₂.ext
    ext X
    let X₀ : OpSt.{u, v} A₀.unop := X
    let hM1cod : (restPAnRep B₀.unop).obj
          ((pAnRepMap f₀.unop).obj ((pStineFunctor A₀.unop).obj X₀)) =
        (opStMap f₀.unop).obj
          ((Cat.Hom.toFunctor (𝟙 (Cat.of (OpSt.{u, v} A₀.unop)))).obj X₀) :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor hnat)
          ((pStineFunctor A₀.unop).obj X₀)).trans
        (congrArg (opStMap f₀.unop).obj (Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompA) X₀))
    let M₁ : ((opStMap f₀.unop).toCatHom ≫ ((pStineFunctor B₀.unop).toCatHom ≫
          (restPAnRep B₀.unop).toCatHom)).toFunctor.obj X ⟶
        (𝟙 (Cat.of (OpSt.{u, v} A₀.unop)) ≫ (opStMap f₀.unop).toCatHom).toFunctor.obj X :=
      (restPAnRep B₀.unop).map ((pStinePullbackTrans f₀.unop).app X₀) ≫ eqToHom hM1cod
    let M₂ : ((opStMap f₀.unop).toCatHom ≫ ((pStineFunctor B₀.unop).toCatHom ≫
          (restPAnRep B₀.unop).toCatHom)).toFunctor.obj X ⟶
        (𝟙 (Cat.of (OpSt.{u, v} A₀.unop)) ≫ (opStMap f₀.unop).toCatHom).toFunctor.obj X :=
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hR) X)
    have h1 : (((α_ (opStMap f₀.unop).toCatHom (pStineFunctor.{u, v} B₀.unop).toCatHom
          (restPAnRep B₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (pStinePullbackTrans.{u, v} f₀.unop) ▷
          (restPAnRep B₀.unop).toCatHom ≫
        (α_ (pStineFunctor.{u, v} A₀.unop).toCatHom (pAnRepMap f₀.unop).toCatHom
          (restPAnRep B₀.unop).toCatHom).hom ≫
        (pStineFunctor.{u, v} A₀.unop).toCatHom ◁ eqToHom hnat ≫
        (α_ (pStineFunctor.{u, v} A₀.unop).toCatHom (restPAnRep A₀.unop).toCatHom
          (opStMap f₀.unop).toCatHom).inv) ≫ eqToHom hL).toNatTrans.app X = M₁ := by
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        Functor.toCatHom_toFunctor, Cat.eqToHom_app,
        NatTrans.toCatHom₂_toNatTrans]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have h2 : (eqToHom hR ≫
        ((ρ_ (opStMap f₀.unop).toCatHom).hom ≫ (λ_ (opStMap f₀.unop).toCatHom).inv)).toNatTrans.app
        X = M₂ := by
      simp only [Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app,
        Functor.toCatHom_toFunctor, Cat.eqToHom_app]
      simp only [eqToHom_refl, Category.comp_id]
      rfl
    suffices hM : M₁ = M₂ from h1.trans (hM.trans h2.symm)
    refine OpStHom.ext (OCPHom.ext (ContinuousLinearMap.ext fun v ↦ ?_))
    have hb1 : M₁.toOCPHom.toCLM v = (v : X₀.1.space) := by
      change (eqToHom hM1cod).toOCPHom.toCLM
        (((restPAnRep B₀.unop).map ((pStinePullbackTrans f₀.unop).app X₀)).toOCPHom.toCLM v) = _
      rw [opSt_eqToHom_toCLM]
      exact cast_defeq_eq _ _ (v : X₀.1.space) HEq.rfl
    have hb2 : M₂.toOCPHom.toCLM v = (v : X₀.1.space) := by
      dsimp only [M₂]
      rw [opSt_eqToHom_toCLM]
      exact cast_defeq_eq _ _ (v : X₀.1.space) HEq.rfl
    exact hb1.trans hb2.symm

/-- Theorem 5.8: $\mathbf{Stine} \dashv \mathbf{rest}$ in the functor 2-category
$\mathbf{Fun}(\mathbf{C^*\text{-}Alg}^{\mathrm{op}}, \mathcal{CAT})$. -/
noncomputable def stinespringAdjunction :
    Bicategory.Adjunction
      (B := LocallyDiscrete CAlg.{u}ᵒᵖ ⥤ᵒᵖᴸ Cat.{max u v, max u v + 1})
      stineOplaxTrans.{u, v} restAnRepStrongTrans.{u, v}.toOplax where
  unit := eqToHom stine_comp_rest_eq.symm
  counit := counitMod.{u, v}
  left_triangle := by
    refine OplaxTrans.homCategory.ext fun A ↦ ?_
    have htri := (stineAdjunction.{u, v} A.as.unop).toCat.left_triangle
    have hunit : (eqToHom stine_comp_rest_eq.{u, v}.symm).as.app A =
        (stineAdjunction.{u, v} A.as.unop).toCat.unit := by
      rw [oplaxTrans_eqToHom_app]
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      rfl
    have hcounit : counitMod.{u, v}.as.app A = (stineAdjunction.{u, v} A.as.unop).toCat.counit :=
      rfl
    dsimp [Bicategory.leftZigzag, bicategoricalComp] at htri ⊢
    change (eqToHom stine_comp_rest_eq.{u, v}.symm).as.app A ▷
          (stineFunctor A.as.unop).toCatHom ≫
        ((α_ _ _ _).hom ≫ (Iso.refl _ ▷ᵢ _).hom) ≫
        (stineFunctor A.as.unop).toCatHom ◁ counitMod.{u, v}.as.app A =
      (λ_ (stineFunctor A.as.unop).toCatHom).hom ≫ (ρ_ (stineFunctor A.as.unop).toCatHom).inv
    rw [hunit, hcounit]
    exact htri
  right_triangle := by
    refine OplaxTrans.homCategory.ext fun A ↦ ?_
    have htri := (stineAdjunction.{u, v} A.as.unop).toCat.right_triangle
    have hunit : (eqToHom stine_comp_rest_eq.{u, v}.symm).as.app A =
        (stineAdjunction.{u, v} A.as.unop).toCat.unit := by
      rw [oplaxTrans_eqToHom_app]
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      rfl
    have hcounit : counitMod.{u, v}.as.app A = (stineAdjunction.{u, v} A.as.unop).toCat.counit :=
      rfl
    dsimp [Bicategory.rightZigzag, bicategoricalComp] at htri ⊢
    change (restAnRep A.as.unop).toCatHom ◁
          (eqToHom stine_comp_rest_eq.{u, v}.symm).as.app A ≫
        ((α_ _ _ _).inv ≫ (_ ◁ᵢ Iso.refl _).hom) ≫
        counitMod.{u, v}.as.app A ▷ (restAnRep A.as.unop).toCatHom =
      (ρ_ (restAnRep A.as.unop).toCatHom).hom ≫ (λ_ (restAnRep A.as.unop).toCatHom).inv
    rw [hunit, hcounit]
    exact htri

/-- Restricted Theorem 5.8: $\mathbf{Stine} \dashv \mathbf{rest}$ between
$\mathbf{OpSt}$ and $\mathbf{PAnRep}$. -/
noncomputable def pStinespringAdjunction :
    Bicategory.Adjunction
      (B := LocallyDiscrete CAlg.{u}ᵒᵖ ⥤ᵒᵖᴸ Cat.{max u v, max u v + 1})
      pStineOplaxTrans.{u, v} restPAnRepStrongTrans.{u, v}.toOplax where
  unit := eqToHom pStine_comp_rest_eq.symm
  counit := pCounitMod.{u, v}
  left_triangle := by
    refine OplaxTrans.homCategory.ext fun A ↦ ?_
    have htri := (pStineAdjunction.{u, v} A.as.unop).toCat.left_triangle
    have hunit : (eqToHom pStine_comp_rest_eq.{u, v}.symm).as.app A =
        (pStineAdjunction.{u, v} A.as.unop).toCat.unit := by
      rw [oplaxTrans_eqToHom_app]
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      rfl
    have hcounit : pCounitMod.{u, v}.as.app A =
        (pStineAdjunction.{u, v} A.as.unop).toCat.counit := rfl
    dsimp [Bicategory.leftZigzag, bicategoricalComp] at htri ⊢
    change (eqToHom pStine_comp_rest_eq.{u, v}.symm).as.app A ▷
          (pStineFunctor A.as.unop).toCatHom ≫
        ((α_ _ _ _).hom ≫ (Iso.refl _ ▷ᵢ _).hom) ≫
        (pStineFunctor A.as.unop).toCatHom ◁ pCounitMod.{u, v}.as.app A =
      (λ_ (pStineFunctor A.as.unop).toCatHom).hom ≫ (ρ_ (pStineFunctor A.as.unop).toCatHom).inv
    rw [hunit, hcounit]
    exact htri
  right_triangle := by
    refine OplaxTrans.homCategory.ext fun A ↦ ?_
    have htri := (pStineAdjunction.{u, v} A.as.unop).toCat.right_triangle
    have hunit : (eqToHom pStine_comp_rest_eq.{u, v}.symm).as.app A =
        (pStineAdjunction.{u, v} A.as.unop).toCat.unit := by
      rw [oplaxTrans_eqToHom_app]
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      rfl
    have hcounit : pCounitMod.{u, v}.as.app A =
        (pStineAdjunction.{u, v} A.as.unop).toCat.counit := rfl
    dsimp [Bicategory.rightZigzag, bicategoricalComp] at htri ⊢
    change (restPAnRep A.as.unop).toCatHom ◁
          (eqToHom pStine_comp_rest_eq.{u, v}.symm).as.app A ≫
        ((α_ _ _ _).inv ≫ (_ ◁ᵢ Iso.refl _).hom) ≫
        pCounitMod.{u, v}.as.app A ▷ (restPAnRep A.as.unop).toCatHom =
      (ρ_ (restPAnRep A.as.unop).toCatHom).hom ≫ (λ_ (restPAnRep A.as.unop).toCatHom).inv
    rw [hunit, hcounit]
    exact htri

/-- Simplified oplax-natural transformation $\mathbf{Stine} : \mathbf{OCP} \Rightarrow
\mathbf{AnRep}$ obtained automatically from the pointwise adjunctions `stineAdjunction` via
Proposition B.31 (Remark B.40). -/
noncomputable def stinespringOplaxSimplified :
    OCPFunctor.{u, v}.toOplaxFunctor' ⟶ AnRepFunctor.{u, v}.toOplaxFunctor' :=
  oplaxTransOfPointwiseAdjunction restAnRepStrongTrans.{u, v}
    (fun A ↦ (stineFunctor.{u, v} A.as.unop).toCatHom)
    (fun A ↦ (stineAdjunction.{u, v} A.as.unop).toCat)

/-- Simplified 2-categorical adjunction $\mathbf{Stine} \dashv \mathbf{rest}$ via
`adjunctionFunctorCatOfPointwise` (Remark B.40). -/
noncomputable def stinespringAdjunctionSimplified :
    Bicategory.Adjunction
      (B := LocallyDiscrete CAlg.{u}ᵒᵖ ⥤ᵒᵖᴸ Cat.{max u v, max u v + 1})
      stinespringOplaxSimplified.{u, v} restAnRepStrongTrans.{u, v}.toOplax :=
  adjunctionFunctorCatOfPointwise (F := OCPFunctor.{u, v}) (G := AnRepFunctor.{u, v})
    (fun A ↦ (restAnRep A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      change ((anRepMap f.unop).toCatHom ≫ (restAnRep B.unop).toCatHom).toFunctor =
        ((restAnRep A.unop).toCatHom ≫ (ocpMap f.unop).toCatHom).toFunctor
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restAnRep_natural.{u, v} f.unop).symm)
    (fun A ↦ (stineFunctor.{u, v} A.unop).toCatHom)
    (fun A ↦ (stineAdjunction.{u, v} A.unop).toCat)

/-- Canonical modification isomorphism `stineOplaxTrans ≅ stinespringOplaxSimplified` showing the
explicit and simplified Stinespring constructions agree up to canonical 2-isomorphism
(Remark B.40). -/
noncomputable def stinespringOplaxIsoSimplified :
    stineOplaxTrans.{u, v} ≅ stinespringOplaxSimplified.{u, v} :=
  leftAdjointIsoOfAdjunction stinespringAdjunction.{u, v} stinespringAdjunctionSimplified.{u, v}

/-- Simplified oplax-natural transformation $\mathbf{Stine} : \mathbf{OpSt} \Rightarrow
\mathbf{PAnRep}$ via Proposition B.31 (Remark B.40). -/
noncomputable def pStinespringOplaxSimplified :
    OpStFunctor.{u, v}.toOplaxFunctor' ⟶ PAnRepFunctor.{u, v}.toOplaxFunctor' :=
  oplaxTransOfPointwiseAdjunction restPAnRepStrongTrans.{u, v}
    (fun A ↦ (pStineFunctor.{u, v} A.as.unop).toCatHom)
    (fun A ↦ (pStineAdjunction.{u, v} A.as.unop).toCat)

/-- Simplified restricted 2-categorical adjunction $\mathbf{Stine} \dashv \mathbf{rest}$ via
`adjunctionFunctorCatOfPointwise` (Remark B.40). -/
noncomputable def pStinespringAdjunctionSimplified :
    Bicategory.Adjunction
      (B := LocallyDiscrete CAlg.{u}ᵒᵖ ⥤ᵒᵖᴸ Cat.{max u v, max u v + 1})
      pStinespringOplaxSimplified.{u, v} restPAnRepStrongTrans.{u, v}.toOplax :=
  adjunctionFunctorCatOfPointwise (F := OpStFunctor.{u, v}) (G := PAnRepFunctor.{u, v})
    (fun A ↦ (restPAnRep A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      change ((pAnRepMap f.unop).toCatHom ≫ (restPAnRep B.unop).toCatHom).toFunctor =
        ((restPAnRep A.unop).toCatHom ≫ (opStMap f.unop).toCatHom).toFunctor
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restPAnRep_natural.{u, v} f.unop).symm)
    (fun A ↦ (pStineFunctor.{u, v} A.unop).toCatHom)
    (fun A ↦ (pStineAdjunction.{u, v} A.unop).toCat)

/-- Canonical modification isomorphism `pStineOplaxTrans ≅ pStinespringOplaxSimplified`
(Remark B.40). -/
noncomputable def pStinespringOplaxIsoSimplified :
    pStineOplaxTrans.{u, v} ≅ pStinespringOplaxSimplified.{u, v} :=
  leftAdjointIsoOfAdjunction pStinespringAdjunction.{u, v} pStinespringAdjunctionSimplified.{u, v}

end StinespringOplaxAdjunction

end Papers.arxiv_1807_02533
