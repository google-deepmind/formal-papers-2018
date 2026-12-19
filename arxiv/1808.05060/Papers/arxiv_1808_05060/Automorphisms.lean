module

public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import Papers.arxiv_1808_05060.Cocycles

/-!
# Lemma 3.4: automorphisms of `G` act on the categories `Vec_G^ω`

Section 3 of arXiv:1808.05060v3 builds a database of modular data of `Z(Vec_G^ω)`. The number of
cocycles to consider is cut down by

**Lemma 3.4.** If `ω ∈ H³(G)` and `θ ∈ Aut(G)` then `Vec_G^ω ≅ Vec_G^{θ^*(ω)}` as monoidal
categories.

Here `θ^*(ω)(g, h, l) = ω(θ(g), θ(h), θ(l))` is the pullback (`pullbackThreeCocycle`). So only one
cocycle from each orbit of `Aut(G)` on `H³(G, ℂˣ)` is needed.

## Main declarations

* `pointedGradedVecAutFunctor ω θ : Vec_G^ω ⥤ Vec_G^{θ^*(ω)}`, relabelling the grading:
  `V ↦ (g ↦ V_{θ(g)})`.
* `pointedGradedVecAutEquiv ω θ`: this functor is an equivalence of categories, with inverse the
  relabelling along `θ⁻¹`.
* `pointedGradedVecAutCoreMonoidal ω θ` and `instMonoidalPointedGradedVecAutFunctor`: the functor
  is strong monoidal.

## The monoidal structure

Write `F` for the functor. The tensorator `μ_{X,Y} : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` is, in degree `g`,
the relabelling of summands

`⨁_a X_{θ(a)} ⊗ Y_{θ(a⁻¹g)} ≅ ⨁_h X_h ⊗ Y_{h⁻¹θ(g)}`, `h = θ(a)`,

which uses `θ(a⁻¹g) = θ(a)⁻¹θ(g)`. It carries no scalar. It is compatible with the associators
because the associator of `F(X), F(Y), F(Z)` in `Vec_G^{θ^*(ω)}` multiplies the summand indexed by
`(b, b⁻¹a, a⁻¹g)` by `θ^*(ω)(b, b⁻¹a, a⁻¹g) = ω(θ(b), θ(b)⁻¹θ(a), θ(a)⁻¹θ(g))`, which is the scalar
of the associator of `X, Y, Z` on the corresponding summand. The unit comparison
`ε : δ_e ≅ F(δ_e)` is the identity of `k` in degree `e`, using `θ(e) = e`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.PointedGradedVec TensorProduct

namespace Papers.arxiv_1808_05060

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]

/-! ### The functor and the equivalence of categories -/

/-- The functor `Vec_G^ω ⥤ Vec_G^{θ^*(ω)}` of Lemma 3.4 induced by `θ ∈ Aut(G)`: it relabels the
grading, sending `V` to the graded vector space `g ↦ V_{θ(g)}`. -/
abbrev pointedGradedVecAutFunctor (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    PointedGradedVec k G ω ⥤ PointedGradedVec k G (pullbackThreeCocycle θ.toMonoidHom ω) where
  obj V := ⟨fun g ↦ V.deg (θ g)⟩
  map f := ⟨fun g ↦ f.app (θ g)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The relabelling functor of Lemma 3.4 is additive. -/
instance instAdditivePointedGradedVecAutFunctor (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    (pointedGradedVecAutFunctor (k := k) ω θ).Additive where
  map_add := rfl

/-- The relabelling functor of Lemma 3.4 is `k`-linear. -/
instance instLinearPointedGradedVecAutFunctor (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    (pointedGradedVecAutFunctor (k := k) ω θ).Linear k where
  map_smul _ _ := rfl

/-- The inverse functor `Vec_G^{θ^*(ω)} ⥤ Vec_G^ω`, sending `W` to `g ↦ W_{θ⁻¹(g)}`. -/
private abbrev pointedGradedVecAutInvFunctor (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    PointedGradedVec k G (pullbackThreeCocycle θ.toMonoidHom ω) ⥤ PointedGradedVec k G ω where
  obj W := ⟨fun g ↦ W.deg (θ.symm g)⟩
  map f := ⟨fun g ↦ f.app (θ.symm g)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Fintype G] [DecidableEq G] in
/-- Relabelling the grading along a map `σ : G → G` that is pointwise the identity does not change
a graded vector space: `V ≅ (g ↦ V_{σ(g)})`. Applied to `σ = θ ∘ θ⁻¹` and `σ = θ⁻¹ ∘ θ` this
gives the unit and the counit of the equivalence of Lemma 3.4. -/
private def reindexIso {ω : NormalizedThreeCocycle G k} (V : PointedGradedVec k G ω) (σ : G → G)
    (hσ : ∀ g, g = σ g) : V ≅ ⟨fun g ↦ V.deg (σ g)⟩ where
  hom := ⟨fun g ↦ fgHom (degEquiv (V := V) (hσ g)).toLinearMap⟩
  inv := ⟨fun g ↦ fgHom (degEquiv (V := V) (hσ g)).symm.toLinearMap⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    (degEquiv (V := V) (hσ g)).symm_apply_apply v
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    (degEquiv (V := V) (hσ g)).apply_symm_apply v

omit [Fintype G] [DecidableEq G] in
/-- `reindexIso` is natural: a morphism `f` commutes with relabelling the grading. -/
private lemma reindexIso_hom_naturality {ω : NormalizedThreeCocycle G k}
    {V W : PointedGradedVec k G ω} (f : V ⟶ W) (σ : G → G) (hσ : ∀ g, g = σ g) :
    f ≫ (reindexIso W σ hσ).hom =
      (reindexIso V σ hσ).hom ≫ (⟨fun g ↦ f.app (σ g)⟩ : Hom ⟨fun g ↦ V.deg (σ g)⟩ _) :=
  hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    (degEquiv_naturality f (hσ g) v).symm

/-- **Lemma 3.4**: if `ω` is a 3-cocycle on `G` and `θ ∈ Aut(G)`, then `Vec_G^ω` and
`Vec_G^{θ^*(ω)}` are equivalent as monoidal categories, where `θ^*(ω)` is the pullback of `ω`
along `θ`.

This is the underlying equivalence of categories. Its functor `pointedGradedVecAutFunctor ω θ`
relabels the grading, `V ↦ (g ↦ V_{θ(g)})`, and its inverse relabels along `θ⁻¹`. The monoidal
structure on the functor is `instMonoidalPointedGradedVecAutFunctor`. -/
def pointedGradedVecAutEquiv (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    PointedGradedVec k G ω ≌ PointedGradedVec k G (pullbackThreeCocycle θ.toMonoidHom ω) where
  functor := pointedGradedVecAutFunctor ω θ
  inverse := pointedGradedVecAutInvFunctor ω θ
  unitIso := NatIso.ofComponents
    (fun V ↦ reindexIso V (fun g ↦ θ (θ.symm g)) fun g ↦ (θ.apply_symm_apply g).symm)
    (fun f ↦ reindexIso_hom_naturality f _ _)
  counitIso := (NatIso.ofComponents
    (fun W ↦ reindexIso W (fun g ↦ θ.symm (θ g)) fun g ↦ (θ.symm_apply_apply g).symm)
    (fun f ↦ reindexIso_hom_naturality f _ _)).symm
  functor_unitIso_comp V := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
    -- Unfold the triangle identity in degree `g`: two transports along `θ⁻¹(θ(g)) = g`.
    change (degEquiv (V := (pointedGradedVecAutFunctor ω θ).obj V)
      (θ.symm_apply_apply g).symm).symm (degEquiv (V := V) (θ.apply_symm_apply (θ g)).symm v) = v
    rw [degEquiv_symm]
    have hstep : ∀ (a : G) (ha : a = g) (e : θ g = θ a) (x : V.deg (θ g)),
        degEquiv (V := (pointedGradedVecAutFunctor ω θ).obj V) ha (degEquiv (V := V) e x) = x := by
      rintro _ rfl e x
      rw [degEquiv_rfl, LinearEquiv.refl_apply, degEquiv_rfl, LinearEquiv.refl_apply]
    exact hstep (θ.symm (θ g)) (θ.symm_apply_apply g) (θ.apply_symm_apply (θ g)).symm v

/-! ### The unit comparison `ε : δ_e ≅ F(δ_e)` -/

/-- The unit comparison `δ_e ⟶ F(δ_e)`: the identity of `k` in degree `e`, where
`F(δ_e)_e = (δ_e)_{θ(e)} = (δ_e)_e`, and zero in the other degrees. -/
private def autEpsHom (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    PointedGradedVec.tensorUnit (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) ⟶
      (pointedGradedVecAutFunctor (k := k) ω θ).obj
        (PointedGradedVec.tensorUnit (k := k) (ω := ω)) where
  app g := if hg : g = 1 then
      fgHom <|
        (degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω))
          (show 1 = θ g by rw [hg, map_one])).toLinearMap.comp <|
        ((simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap.comp
          (simpleObjDegSelfEquiv (k := k)
            (ω := pullbackThreeCocycle θ.toMonoidHom ω) 1).toLinearMap).comp
        (degEquiv (V := PointedGradedVec.tensorUnit (k := k)
          (ω := pullbackThreeCocycle θ.toMonoidHom ω)) hg).toLinearMap
    else 0

/-- The inverse `F(δ_e) ⟶ δ_e` of the unit comparison. -/
private def autEpsInv (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    (pointedGradedVecAutFunctor (k := k) ω θ).obj
      (PointedGradedVec.tensorUnit (k := k) (ω := ω)) ⟶
    PointedGradedVec.tensorUnit (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) where
  app g := if hg : g = 1 then
      fgHom <|
        (degEquiv (V := PointedGradedVec.tensorUnit (k := k)
          (ω := pullbackThreeCocycle θ.toMonoidHom ω)) hg.symm).toLinearMap.comp <|
        ((simpleObjDegSelfEquiv (k := k)
            (ω := pullbackThreeCocycle θ.toMonoidHom ω) 1).symm.toLinearMap.comp
          (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).toLinearMap).comp
        (degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω))
          (show θ g = 1 by rw [hg, map_one])).toLinearMap
    else 0

omit [Fintype G] in
/-- The unit comparison in degree `e`. -/
private lemma autEpsHom_app_one (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (u : (PointedGradedVec.tensorUnit (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω)).deg 1) :
    ((autEpsHom ω θ).app 1).hom.hom u =
      degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω)) (map_one θ).symm
        ((simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm
          (simpleObjDegSelfEquiv (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) 1 u)) := by
  simp [autEpsHom, fgHom_hom_hom, degEquiv_rfl]

omit [Fintype G] in
/-- The inverse of the unit comparison in degree `e`. -/
private lemma autEpsInv_app_one (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (u : ((pointedGradedVecAutFunctor (k := k) ω θ).obj
      (PointedGradedVec.tensorUnit (k := k) (ω := ω))).deg 1) :
    ((autEpsInv ω θ).app 1).hom.hom u =
      (simpleObjDegSelfEquiv (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) 1).symm
        (simpleObjDegSelfEquiv (k := k) (ω := ω) 1
          (degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω)) (map_one θ) u)) := by
  simp [autEpsInv, fgHom_hom_hom, degEquiv_rfl]

/-! ### The tensorator `μ : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` -/

/-- The tensorator in degree `g`: the map `⨁_a X_{θ(a)} ⊗ Y_{θ(a⁻¹g)} → ⨁_h X_h ⊗ Y_{h⁻¹θ(g)}`
taking the summand `a` to the summand `h = θ(a)`. -/
private def autMuHomLinear (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) (g : G) :
    ((h : G) → (X.deg (θ h) : Type (max u v)) ⊗[k] Y.deg (θ (h⁻¹ * g))) →ₗ[k]
      ((h : G) → (X.deg h : Type (max u v)) ⊗[k] Y.deg (h⁻¹ * θ g)) :=
  LinearMap.pi fun h ↦
    (TensorProduct.congr (LinearEquiv.refl k (X.deg h))
      (degEquiv (V := Y) (show θ ((θ.symm h)⁻¹ * g) = h⁻¹ * θ g by
        simp [map_mul, map_inv]))).toLinearMap.comp
    ((TensorProduct.congr
        (degEquiv (V := X) (θ.apply_symm_apply h))
        (LinearEquiv.refl k _)).toLinearMap.comp
      (LinearMap.proj (R := k)
        (φ := fun a ↦ (X.deg (θ a) : Type (max u v)) ⊗[k] Y.deg (θ (a⁻¹ * g))) (θ.symm h)))

/-- The inverse of the tensorator in degree `g`, taking the summand `h` to the summand
`a = θ⁻¹(h)`. -/
private def autMuInvLinear (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) (g : G) :
    ((h : G) → (X.deg h : Type (max u v)) ⊗[k] Y.deg (h⁻¹ * θ g)) →ₗ[k]
      ((h : G) → (X.deg (θ h) : Type (max u v)) ⊗[k] Y.deg (θ (h⁻¹ * g))) :=
  LinearMap.pi fun a ↦
    (TensorProduct.congr (LinearEquiv.refl k (X.deg (θ a)))
      (degEquiv (V := Y) (show (θ a)⁻¹ * θ g = θ (a⁻¹ * g) by
        simp [map_mul, map_inv]))).toLinearMap.comp
    (LinearMap.proj (R := k)
      (φ := fun h ↦ (X.deg h : Type (max u v)) ⊗[k] Y.deg (h⁻¹ * θ g)) (θ a))

omit [Fintype G] in
/-- The tensorator sends `δ_a x ⊗ y` to `δ_{θ(a)} x ⊗ y`. -/
private lemma autMuHomLinear_single (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) (g a : G)
    (x : X.deg (θ a)) (y : Y.deg (θ (a⁻¹ * g))) :
    autMuHomLinear ω θ X Y g (Pi.single a (x ⊗ₜ[k] y)) =
      Pi.single (M := fun h ↦ (X.deg h : Type (max u v)) ⊗[k] Y.deg (h⁻¹ * θ g)) (θ a)
        (x ⊗ₜ[k] degEquiv (V := Y) (show θ (a⁻¹ * g) = (θ a)⁻¹ * θ g by simp [map_mul, map_inv])
          y) := by
  funext h
  simp only [autMuHomLinear, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hh : h = θ a
  · subst hh
    rw [Pi.single_eq_same]
    have hstep : ∀ (u : G) (hu : u = a) (e₁ : θ u = θ a)
        (e₂ : θ (u⁻¹ * g) = (θ a)⁻¹ * θ g),
        (TensorProduct.congr (LinearEquiv.refl k (X.deg (θ a))) (degEquiv (V := Y) e₂))
          ((TensorProduct.congr (degEquiv (V := X) e₁)
              (LinearEquiv.refl k (Y.deg (θ (u⁻¹ * g)))))
            (Pi.single (M := fun i ↦ (X.deg (θ i) : Type (max u v)) ⊗[k] Y.deg (θ (i⁻¹ * g)))
              a (x ⊗ₜ[k] y) u)) =
        x ⊗ₜ[k] degEquiv (V := Y) (show θ (a⁻¹ * g) = (θ a)⁻¹ * θ g by simp [map_mul, map_inv])
          y := by
      rintro _ rfl e₁ e₂
      rw [Pi.single_eq_same, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
      simp [degEquiv_rfl]
    exact hstep (θ.symm (θ a)) (θ.symm_apply_apply a) _ _
  · rw [Pi.single_eq_of_ne hh]
    have hne : θ.symm h ≠ a := fun h' ↦ hh (by rw [← h', θ.apply_symm_apply])
    rw [Pi.single_eq_of_ne hne]; simp

omit [Fintype G] in
/-- The inverse of the tensorator sends `δ_h x ⊗ y` to `δ_{θ⁻¹(h)} x ⊗ y`. -/
private lemma autMuInvLinear_single (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) (g h : G)
    (x : X.deg h) (y : Y.deg (h⁻¹ * θ g)) :
    autMuInvLinear ω θ X Y g (Pi.single h (x ⊗ₜ[k] y)) =
      Pi.single (M := fun a ↦ (X.deg (θ a) : Type (max u v)) ⊗[k] Y.deg (θ (a⁻¹ * g))) (θ.symm h)
        (degEquiv (V := X) (θ.apply_symm_apply h).symm x ⊗ₜ[k]
          degEquiv (V := Y) (show h⁻¹ * θ g = θ ((θ.symm h)⁻¹ * g) by simp [map_mul, map_inv])
            y) := by
  funext a
  simp only [autMuInvLinear, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases ha : a = θ.symm h
  · subst ha
    rw [Pi.single_eq_same]
    have hstep : ∀ (u : G) (hu : u = h) (e₁ : u⁻¹ * θ g = θ ((θ.symm h)⁻¹ * g)),
        (TensorProduct.congr (LinearEquiv.refl k (X.deg u)) (degEquiv (V := Y) e₁))
          (Pi.single (M := fun i ↦ (X.deg i : Type (max u v)) ⊗[k] Y.deg (i⁻¹ * θ g))
            h (x ⊗ₜ[k] y) u) =
        degEquiv (V := X) hu.symm x ⊗ₜ[k]
          degEquiv (V := Y) (show h⁻¹ * θ g = θ ((θ.symm h)⁻¹ * g) by simp [map_mul, map_inv])
            y := by
      rintro _ rfl e₁
      rw [Pi.single_eq_same, TensorProduct.congr_tmul]
      simp [degEquiv_rfl]
    exact hstep (θ (θ.symm h)) (θ.apply_symm_apply h) _
  · rw [Pi.single_eq_of_ne ha]
    have hne : θ a ≠ h := fun h' ↦ ha (by rw [← h', θ.symm_apply_apply])
    rw [Pi.single_eq_of_ne hne]; simp

/-- The tensorator `μ_{X,Y} : F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)`. -/
private def autMuHom (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) :
    PointedGradedVec.tensorObj
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj X)
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj Y) ⟶
    (pointedGradedVecAutFunctor (k := k) ω θ).obj (PointedGradedVec.tensorObj X Y) :=
  ⟨fun g ↦ fgHom (autMuHomLinear ω θ X Y g)⟩

/-- `μ_{X,Y}` sends `δ_a x ⊗ y` to `δ_{θ(a)} x ⊗ y`. -/
private lemma autMuHom_app_single (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) (g a : G)
    (x : X.deg (θ a)) (y : Y.deg (θ (a⁻¹ * g))) :
    ((autMuHom ω θ X Y).app g).hom.hom (Pi.single a (x ⊗ₜ[k] y)) =
      Pi.single (M := fun h ↦ (X.deg h : Type (max u v)) ⊗[k] Y.deg (h⁻¹ * θ g)) (θ a)
        (x ⊗ₜ[k] degEquiv (V := Y) (show θ (a⁻¹ * g) = (θ a)⁻¹ * θ g by simp [map_mul, map_inv])
          y) := by
  simpa [autMuHom, fgHom_hom_hom] using autMuHomLinear_single ω θ X Y g a x y

/-! ### Compatibility with associators and unitors -/

/-- The tensorator is compatible with the associators. On `δ_a (δ_b u ⊗ v) ⊗ w` both sides are
`ω(θ(b), θ(b)⁻¹θ(a), θ(a)⁻¹θ(g)) · δ_{θ(b)} u ⊗ δ_{θ(b)⁻¹θ(a)} v ⊗ w`: on the left the scalar is
the associator of `Vec_G^ω`, on the right it is the value `θ^*(ω)(b, b⁻¹a, a⁻¹g)` of the associator
of `Vec_G^{θ^*(ω)}`. -/
private lemma autCoreMonoidal_associativity (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y Z : PointedGradedVec k G ω) :
    PointedGradedVec.whiskerRight (autMuHom ω θ X Y)
        ((pointedGradedVecAutFunctor (k := k) ω θ).obj Z) ≫
      autMuHom ω θ (PointedGradedVec.tensorObj X Y) Z ≫
      (pointedGradedVecAutFunctor (k := k) ω θ).map (PointedGradedVec.associator X Y Z).hom =
    (PointedGradedVec.associator
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj X)
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj Y)
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj Z)).hom ≫
      PointedGradedVec.whiskerLeft ((pointedGradedVecAutFunctor (k := k) ω θ).obj X)
        (autMuHom ω θ Y Z) ≫
      autMuHom ω θ X (PointedGradedVec.tensorObj Y Z) := by
  let F := pointedGradedVecAutFunctor (k := k) ω θ
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b u v w ↦ ?_
  -- Left side: tensorators first, then the associator of `Vec_G^ω` in degree `θ(g)`.
  have hLHS :
      ((PointedGradedVec.whiskerRight (autMuHom ω θ X Y) (F.obj Z) ≫
        autMuHom ω θ (PointedGradedVec.tensorObj X Y) Z ≫
        F.map (PointedGradedVec.associator X Y Z).hom).app g).hom.hom
        (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (ω.ω (θ b) ((θ b)⁻¹ * θ a) ((θ a)⁻¹ * θ g) : k) •
        Pi.single (θ b) (u ⊗ₜ[k]
          Pi.single (M := fun x ↦ (Y.deg x : Type (max u v)) ⊗[k] Z.deg (x⁻¹ * ((θ b)⁻¹ * θ g)))
            ((θ b)⁻¹ * θ a)
            (degEquiv (V := Y) (show θ (b⁻¹ * a) = (θ b)⁻¹ * θ a by simp [map_mul, map_inv]) v ⊗ₜ[k]
              degEquiv (V := Z) (show θ (a⁻¹ * g) = ((θ b)⁻¹ * θ a)⁻¹ * ((θ b)⁻¹ * θ g) by
                simp [map_mul, map_inv, mul_assoc]) w)) := by
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerRight_single, autMuHom_app_single, autMuHom_app_single]
    -- Unfold `(F.map α).app g` as `α.app (θ g)`.
    change (((PointedGradedVec.associator X Y Z).hom.app (θ g)).hom.hom _) = _
    rw [associator_hom_app, assocHomLinear_single]
    simp only [degEquiv_apply_degEquiv]
  -- Right side: the associator of `Vec_G^{θ^*(ω)}` in degree `g` first, then tensorators.
  have hRHS :
      (((PointedGradedVec.associator (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        PointedGradedVec.whiskerLeft (F.obj X) (autMuHom ω θ Y Z) ≫
        autMuHom ω θ X (PointedGradedVec.tensorObj Y Z)).app g).hom.hom
        (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (ω.ω (θ b) ((θ b)⁻¹ * θ a) ((θ a)⁻¹ * θ g) : k) •
        Pi.single (θ b) (u ⊗ₜ[k]
          Pi.single (M := fun x ↦ (Y.deg x : Type (max u v)) ⊗[k] Z.deg (x⁻¹ * ((θ b)⁻¹ * θ g)))
            (θ (b⁻¹ * a))
            (v ⊗ₜ[k] degEquiv (V := Z)
              (show θ (a⁻¹ * g) = (θ (b⁻¹ * a))⁻¹ * ((θ b)⁻¹ * θ g) by
                simp [map_mul, map_inv, mul_assoc]) w)) := by
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [associator_hom_app, assocHomLinear_single, map_smul, map_smul,
      PointedGradedVec.whiskerLeft_single, autMuHom_app_single, autMuHom_app_single,
      degEquiv_tensorObj_single (k := k) (Y := Y) (Z := Z)]
    simp only [pullbackThreeCocycle_ω, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
      degEquiv_apply_degEquiv]
    have hZ : ∀ (x y : G) (h : x = y) (w' : Z.deg (θ x))
        (e₂ : θ y = (θ (b⁻¹ * a))⁻¹ * ((θ b)⁻¹ * θ g))
        (e₃ : θ x = (θ (b⁻¹ * a))⁻¹ * ((θ b)⁻¹ * θ g)),
        degEquiv (V := Z) e₂ (degEquiv (V := F.obj Z) h w') = degEquiv (V := Z) e₃ w' := by
      rintro x _ rfl w' e₂ e₃; simp [degEquiv_rfl]
    rw [hZ (a⁻¹ * g) ((b⁻¹ * a)⁻¹ * (b⁻¹ * g)) _ w _ _]
  -- The two results differ only in the name `θ(b)⁻¹θ(a) = θ(b⁻¹a)` of the middle index.
  rw [hLHS, hRHS]
  congr 1; congr 1; congr 1
  have heq : (θ b)⁻¹ * θ a = θ (b⁻¹ * a) := by simp [map_mul, map_inv]
  have hcast := degEquiv_cast_right (V := Y) (W := Z) (g := θ g) (b := θ b) heq v
    (degEquiv (V := Z) (show θ (a⁻¹ * g) = (θ (b⁻¹ * a))⁻¹ * ((θ b)⁻¹ * θ g) by
      simp [map_mul, map_inv, mul_assoc]) w)
    (show θ (b⁻¹ * a) = (θ b)⁻¹ * θ a by simp [map_mul, map_inv])
    (show (θ (b⁻¹ * a))⁻¹ * ((θ b)⁻¹ * θ g) = ((θ b)⁻¹ * θ a)⁻¹ * ((θ b)⁻¹ * θ g) by
      rw [heq])
  rw [degEquiv_apply_degEquiv] at hcast
  exact hcast

/-- The tensorator and the unit comparison are compatible with the left unitors. -/
private lemma autCoreMonoidal_left_unitality (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X : PointedGradedVec k G ω) :
    (PointedGradedVec.leftUnitor ((pointedGradedVecAutFunctor ω θ).obj X)).hom =
      PointedGradedVec.whiskerRight (autEpsHom ω θ) ((pointedGradedVecAutFunctor ω θ).obj X) ≫
        autMuHom ω θ (PointedGradedVec.tensorUnit (k := k) (ω := ω)) X ≫
        (pointedGradedVecAutFunctor ω θ).map (PointedGradedVec.leftUnitor X).hom := by
  let F := pointedGradedVecAutFunctor (k := k) ω θ
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u x ↦ ?_
  by_cases ha : a = 1
  · subst ha
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerRight_single, autEpsHom_app_one, autMuHom_app_single,
      leftUnitor_hom_single]
    have hcast : ∀ (e : G) (he : e = 1)
        (y : (PointedGradedVec.tensorUnit (k := k) (ω := ω)).deg e)
        (z : X.deg (e⁻¹ * θ g)),
        ((PointedGradedVec.leftUnitor X).hom.app (θ g)).hom.hom (Pi.single e (y ⊗ₜ[k] z)) =
          simpleObjDegSelfEquiv (k := k) (ω := ω) 1
            (degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω)) he y) •
            degEquiv (V := X) (by rw [he, inv_one, one_mul]) z := by
      rintro _ rfl y z
      rw [leftUnitor_hom_single, degEquiv_rfl, LinearEquiv.refl_apply]
    -- Unfold `(F.map λ_X).app g` as `λ_X.app (θ g)`.
    change _ = ((PointedGradedVec.leftUnitor X).hom.app (θ g)).hom.hom _
    rw [hcast (θ 1) (map_one θ), degEquiv_apply_degEquiv, degEquiv_rfl,
      LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply, degEquiv_apply_degEquiv]
    congr 1
    have hdeg : ∀ (a b : G) (ha : a = b) (e₁ : θ a = θ b) (z : X.deg (θ a)),
        degEquiv (V := F.obj X) ha z = degEquiv (V := X) e₁ z := by
      rintro a _ rfl e₁ z; simp [degEquiv_rfl]
    exact hdeg (1⁻¹ * g) g (by simp) _ x
  · have := subsingleton_simpleObj_deg_ne (k := k)
      (ω := pullbackThreeCocycle θ.toMonoidHom ω) ha
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- The tensorator and the unit comparison are compatible with the right unitors. -/
private lemma autCoreMonoidal_right_unitality (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X : PointedGradedVec k G ω) :
    (PointedGradedVec.rightUnitor ((pointedGradedVecAutFunctor ω θ).obj X)).hom =
      PointedGradedVec.whiskerLeft ((pointedGradedVecAutFunctor ω θ).obj X) (autEpsHom ω θ) ≫
        autMuHom ω θ X (PointedGradedVec.tensorUnit (k := k) (ω := ω)) ≫
        (pointedGradedVecAutFunctor ω θ).map (PointedGradedVec.rightUnitor X).hom := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a x u ↦ ?_
  by_cases ha : a = g
  · subst ha
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerLeft_single, autMuHom_app_single, rightUnitor_hom_single]
    -- Unfold `(F.map ρ_X).app g` as `ρ_X.app (θ a)`.
    change _ = ((PointedGradedVec.rightUnitor X).hom.app (θ a)).hom.hom _
    rw [rightUnitor_hom_single]
    congr 1
    have hstep : ∀ (e : G) (he : e = 1)
        (y : (PointedGradedVec.tensorUnit (k := k)
          (ω := pullbackThreeCocycle θ.toMonoidHom ω)).deg e),
        simpleObjDegSelfEquiv (k := k) (ω := ω) 1
          (degEquiv (V := PointedGradedVec.tensorUnit (k := k) (ω := ω))
            (by rw [he, map_one]) (((autEpsHom ω θ).app e).hom.hom y)) =
        simpleObjDegSelfEquiv (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) 1
          (degEquiv (V := PointedGradedVec.tensorUnit (k := k)
            (ω := pullbackThreeCocycle θ.toMonoidHom ω)) he y) := by
      rintro _ rfl y
      rw [autEpsHom_app_one, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
        LinearEquiv.apply_symm_apply, degEquiv_rfl, LinearEquiv.refl_apply]
    rw [degEquiv_apply_degEquiv]
    exact (hstep (a⁻¹ * a) (inv_mul_cancel a) u).symm
  · have hne : a⁻¹ * g ≠ 1 := fun heq ↦ ha (by rw [← inv_mul_eq_one.mp heq])
    have := subsingleton_simpleObj_deg_ne (k := k)
      (ω := pullbackThreeCocycle θ.toMonoidHom ω) hne
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-! ### The strong monoidal structure -/

/-- The unit comparison `ε : δ_e ≅ F(δ_e)`. -/
private def autEpsIso (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    PointedGradedVec.tensorUnit (k := k) (ω := pullbackThreeCocycle θ.toMonoidHom ω) ≅
      (pointedGradedVecAutFunctor (k := k) ω θ).obj
        (PointedGradedVec.tensorUnit (k := k) (ω := ω)) where
  hom := autEpsHom ω θ
  inv := autEpsInv ω θ
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ by
    by_cases hg : g = 1
    · subst hg
      simp only [comp_app, id_app, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id,
        LinearMap.comp_apply, LinearMap.id_apply]
      rw [autEpsHom_app_one, autEpsInv_app_one, degEquiv_apply_degEquiv, degEquiv_rfl,
        LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    · have := subsingleton_simpleObj_deg_ne (k := k)
        (ω := pullbackThreeCocycle θ.toMonoidHom ω) hg
      exact Subsingleton.elim _ _
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ by
    by_cases hg : g = 1
    · subst hg
      simp only [comp_app, id_app, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id,
        LinearMap.comp_apply, LinearMap.id_apply]
      rw [autEpsInv_app_one, autEpsHom_app_one, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply, degEquiv_apply_degEquiv, degEquiv_rfl,
        LinearEquiv.refl_apply]
    · have hθ : θ g ≠ 1 := fun h ↦ hg (θ.injective (h.trans (map_one θ).symm))
      have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hθ
      exact Subsingleton.elim _ _

/-- The tensorator `μ_{X,Y} : F(X) ⊗ F(Y) ≅ F(X ⊗ Y)`. -/
private def autMuIso (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X Y : PointedGradedVec k G ω) :
    PointedGradedVec.tensorObj
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj X)
      ((pointedGradedVecAutFunctor (k := k) ω θ).obj Y) ≅
    (pointedGradedVecAutFunctor (k := k) ω θ).obj (PointedGradedVec.tensorObj X Y) where
  hom := autMuHom ω θ X Y
  inv := ⟨fun g ↦ fgHom (autMuInvLinear ω θ X Y g)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a x y ↦ by
    -- Unfold composition of `autMuHom` and `autMuInvLinear`.
    change autMuInvLinear ω θ X Y g (autMuHomLinear ω θ X Y g (Pi.single a (x ⊗ₜ[k] y))) =
      Pi.single a (x ⊗ₜ[k] y)
    rw [autMuHomLinear_single, autMuInvLinear_single]
    -- The summand `a` returns to the summand `θ⁻¹(θ(a)) = a`.
    have hcast : ∀ (b : G) (hb : b = a)
        (e₁ : θ a = θ b) (e₂ : θ (a⁻¹ * g) = θ (b⁻¹ * g)),
        Pi.single (M := fun i ↦ (X.deg (θ i) : Type (max u v)) ⊗[k] Y.deg (θ (i⁻¹ * g))) b
          (degEquiv (V := X) e₁ x ⊗ₜ[k] degEquiv (V := Y) e₂ y) =
        Pi.single (M := fun i ↦ (X.deg (θ i) : Type (max u v)) ⊗[k] Y.deg (θ (i⁻¹ * g))) a
          (x ⊗ₜ[k] y) := by
      rintro _ rfl e₁ e₂; simp [degEquiv_rfl]
    simpa [degEquiv_apply_degEquiv] using
      hcast (θ.symm (θ a)) (θ.symm_apply_apply a) _ _
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h x y ↦ by
    -- Unfold composition of `autMuInvLinear` and `autMuHom`.
    change autMuHomLinear ω θ X Y g (autMuInvLinear ω θ X Y g (Pi.single h (x ⊗ₜ[k] y))) =
      Pi.single h (x ⊗ₜ[k] y)
    rw [autMuInvLinear_single, autMuHomLinear_single]
    -- The summand `h` returns to the summand `θ(θ⁻¹(h)) = h`.
    have hcast : ∀ (b : G) (hb : b = h)
        (e₁ : h = b) (e₂ : h⁻¹ * θ g = b⁻¹ * θ g),
        Pi.single (M := fun i ↦ (X.deg i : Type (max u v)) ⊗[k] Y.deg (i⁻¹ * θ g)) b
          (degEquiv (V := X) e₁ x ⊗ₜ[k] degEquiv (V := Y) e₂ y) =
        Pi.single (M := fun i ↦ (X.deg i : Type (max u v)) ⊗[k] Y.deg (i⁻¹ * θ g)) h
          (x ⊗ₜ[k] y) := by
      rintro _ rfl e₁ e₂; simp [degEquiv_rfl]
    simpa [degEquiv_apply_degEquiv] using
      hcast (θ (θ.symm h)) (θ.apply_symm_apply h) _ _

omit [DecidableEq G] in
/-- The tensorator is natural in the first variable. -/
private lemma autMuHom_natural_left (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    {X X' : PointedGradedVec k G ω} (f : X ⟶ X') (Y : PointedGradedVec k G ω) :
    PointedGradedVec.whiskerRight ((pointedGradedVecAutFunctor ω θ).map f)
        ((pointedGradedVecAutFunctor ω θ).obj Y) ≫ autMuHom ω θ X' Y =
      autMuHom ω θ X Y ≫
        (pointedGradedVecAutFunctor ω θ).map (PointedGradedVec.whiskerRight f Y) := by
  classical
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a x y ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [PointedGradedVec.whiskerRight_single, autMuHom_app_single, autMuHom_app_single]
  -- Unfold `(F.map (f ▷ Y)).app g` as `(f ▷ Y).app (θ g)`.
  change _ = ((PointedGradedVec.whiskerRight f Y).app (θ g)).hom.hom (Pi.single (θ a) _)
  rw [PointedGradedVec.whiskerRight_single]

omit [DecidableEq G] in
/-- The tensorator is natural in the second variable. -/
private lemma autMuHom_natural_right (ω : NormalizedThreeCocycle G k) (θ : G ≃* G)
    (X : PointedGradedVec k G ω) {Y Y' : PointedGradedVec k G ω} (f : Y ⟶ Y') :
    PointedGradedVec.whiskerLeft ((pointedGradedVecAutFunctor ω θ).obj X)
        ((pointedGradedVecAutFunctor ω θ).map f) ≫ autMuHom ω θ X Y' =
      autMuHom ω θ X Y ≫
        (pointedGradedVecAutFunctor ω θ).map (PointedGradedVec.whiskerLeft X f) := by
  classical
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a x y ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [PointedGradedVec.whiskerLeft_single, autMuHom_app_single, autMuHom_app_single]
  -- Unfold `(F.map (X ◁ f)).app g` as `(X ◁ f).app (θ g)`.
  change _ = ((PointedGradedVec.whiskerLeft X f).app (θ g)).hom.hom (Pi.single (θ a) _)
  rw [PointedGradedVec.whiskerLeft_single, degEquiv_naturality]

/-- **Lemma 3.4**, monoidal structure: the relabelling functor `F : Vec_G^ω ⥤ Vec_G^{θ^*(ω)}` is
strong monoidal. The tensorator `F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` relabels the summands of the tensor
product along `θ` and the unit comparison `δ_e ≅ F(δ_e)` is the identity of `k`; the associators
agree because `θ^*(ω)(g, h, l) = ω(θ(g), θ(h), θ(l))`. -/
def pointedGradedVecAutCoreMonoidal (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    (pointedGradedVecAutFunctor (k := k) ω θ).CoreMonoidal where
  εIso := autEpsIso ω θ
  μIso X Y := autMuIso ω θ X Y
  μIso_hom_natural_left f Y := autMuHom_natural_left ω θ f Y
  μIso_hom_natural_right X f := autMuHom_natural_right ω θ X f
  associativity X Y Z := autCoreMonoidal_associativity ω θ X Y Z
  left_unitality X := autCoreMonoidal_left_unitality ω θ X
  right_unitality X := autCoreMonoidal_right_unitality ω θ X

/-- **Lemma 3.4**: the equivalence `Vec_G^ω ≌ Vec_G^{θ^*(ω)}` of `pointedGradedVecAutEquiv` is
monoidal, with the structure of `pointedGradedVecAutCoreMonoidal`. -/
instance instMonoidalPointedGradedVecAutFunctor (ω : NormalizedThreeCocycle G k) (θ : G ≃* G) :
    (pointedGradedVecAutFunctor (k := k) ω θ).Monoidal :=
  (pointedGradedVecAutCoreMonoidal ω θ).toMonoidal

end Papers.arxiv_1808_05060
