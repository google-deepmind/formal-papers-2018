module

public import Papers.arxiv_1808_05060.CenterEquivalence
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
import TauCeti.CategoryTheory.Monoidal.Center.Basic
import TauCeti.CategoryTheory.Monoidal.Center.Pivotal

/-!
# The ribbon equivalence `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` (Lemmas B.2 to B.4, Theorem 2.4)

Theorem 2.4 of arXiv:1808.05060v3 states that the ribbon fusion categories `Rep(D^ω G)` and
`Z(Vec_G^{ω⁻¹})` are equivalent. `CenterEquivalence.lean` constructs the functor
`Eq = repDoubleToCenter : Rep(D^ω G) ⥤ Z(Vec_G^{ω⁻¹})`, which sends a module `(V, ρ)` to the
graded vector space `V = ⨁_g V_g`, `V_g = im ρ(δ_g ē)`, with the half braiding
`β̄_U (u ⊗ v) = ρ(δ_{a b a⁻¹} ā) v ⊗ u` for `u ∈ U_a`, `v ∈ V_b` (Lemma B.5), and proves that it
is an equivalence of categories (Lemma B.1). This module follows the rest of Appendix B: `Eq` is
monoidal (Lemma B.2), braided (Lemma B.3) and pivotal (Lemma B.4), hence preserves the twist
(Theorem 2.4), traces and Hopf links (Corollary 2.5).

## Lemma B.2: `Eq` is monoidal

* The unit object of `Rep(D^ω G)` is `(ℂ, ε)`, on which `δ_g ē` acts by `δ_{g, e}`. So `Eq(ℂ, ε)`
  is `ℂ` in degree `e`, which is the unit object `W_e` of `Vec_G^{ω⁻¹}`, and both half braidings
  are trivial (`repDoubleToCenterEpsIso`).
* For modules `(V, ρ)` and `(W, ψ)`, the coproduct `Δ(δ_g ē) = ∑_h δ_h ē ⊗ δ_{h⁻¹ g} ē` shows
  that `(V ⊗ W)_g = ⨁_h V_h ⊗ W_{h⁻¹ g}`, which is the tensor product of graded vector spaces.
  The tensorator `μ : Eq V ⊗ Eq W ⟶ Eq (V ⊗ W)` is this identification
  (`repDoubleToCenterMuIso`). It is compatible with the half braidings: on
  `u ⊗ v ⊗ w ∈ U_a ⊗ V_h ⊗ W_k` the half braiding of `Eq V ⊗ Eq W` is
  `ρ(δ_{a h a⁻¹} ā) v ⊗ ψ(δ_{a k a⁻¹} ā) w ⊗ u` times
  `ω(a, h, k) ω(a h a⁻¹, a k a⁻¹, a) / ω(a h a⁻¹, a, k)`
  (three associators of `Vec_G^{ω⁻¹}`), while that of `Eq (V ⊗ W)` is given by
  `Δ(∑_l δ_l ā) = ∑ γ_a(l, m) δ_l ā ⊗ δ_m ā`, with scalar `γ_a(a h a⁻¹, a k a⁻¹)`. The two scalars
  agree by the definition of `γ` (`conjActionLinear_tensor_val`, `repDoubleToCenterMuF_comm_inv`).
* The associator of `Rep(D^ω G)` is the action of `Φ⁻¹ = ∑ ω(g, h, k)⁻¹ δ_g ē ⊗ δ_h ē ⊗ δ_k ē`,
  which multiplies `V_g ⊗ W_h ⊗ Z_k` by `ω⁻¹(g, h, k)`: this is the associator of `Vec_G^{ω⁻¹}`.
  The unitors are trivial on both sides. This gives `repDoubleToCenterCoreMonoidal`.

## Lemma B.3: `Eq` is braided

The braiding of `Rep(D^ω G)` is the flip composed with the action of
`R = ∑_{g, h} δ_g ē ⊗ δ_h ḡ`. On `v ⊗ w ∈ V_a ⊗ W_b` it is `v ⊗ w ↦ ψ(δ_{a b a⁻¹} ā) w ⊗ v`,
which is the half braiding `β̄_V` of `Eq W`, that is, the braiding of `Eq V` and `Eq W` in
`Z(Vec_G^{ω⁻¹})` (`instBraidedRepDoubleToCenter`).

## Lemma B.4 and Theorem 2.4: `Eq` is pivotal and preserves the twist

The pivotal structure of `Rep(D^ω G)` is `v ↦ ev_{β⁻¹ v}` with
`β⁻¹ = ∑_g ω(g, g⁻¹, g)⁻¹ δ_g ē`, so on `V_g` it is the canonical map to the double dual times
`ω⁻¹(g, g⁻¹, g)`. This is the pivotal structure of `Vec_G^{ω⁻¹}`, and that of its center
(`instIsPivotalRepDoubleToCenter`). The proof compares the two sides after pairing with the
evaluation `V^{**} ⊗ V^* → 1`, where both become the map
`v ⊗ φ ↦ ω⁻¹(g, g⁻¹, g) φ(v)` for `v ∈ V_g` (`pivotal_eval_pointwise`).

In both categories the twist is the one determined by the braiding and the pivotal structure.
A braided pivotal functor preserves it, which is `repDoubleToCenter_preserves_twist`
(Theorem 2.4). It also preserves traces, quantum dimensions and the Hopf links
`tr(β_{W, V} ∘ β_{V, W})`, the entries of the `S`-matrix (Corollary 2.5).

## Main declarations

* `repDoubleToCenterCoreMonoidal`: Lemma B.2.
* `instBraidedRepDoubleToCenter`: Lemma B.3.
* `instIsPivotalRepDoubleToCenter`: Lemma B.4.
* `repDoubleToCenter_preserves_twist`: Theorem 2.4.
* `repDoubleToCenter_preserves_trace`, `repDoubleToCenter_preserves_quantumDim`,
  `repDoubleToCenter_preserves_hopfLink`: Corollary 2.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  CategoryTheory.MonoidalCategory.PointedGradedVec
  TauCeti TensorProduct

namespace Papers.arxiv_1808_05060

open scoped Papers.arxiv_1808_05060

section MonoidalBraidedPivotal

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- The pointed fusion category `Vec_G^{ω⁻¹}`. -/
local notation "𝒞" => PointedGradedVec ℂ G (invThreeCocycle ω)

/-- The functor `Eq : Rep(D^ω G) ⥤ Z(Vec_G^{ω⁻¹})`. -/
local notation "𝐄" => repDoubleToCenter (G := G) (ω := ω)

/-! ### Lemma B.2: the unit isomorphism `W_e ≅ Eq(ℂ, ε)` -/

/-- The graded map `W_e ⟶ Eq(ℂ, ε)`: in degree `e` it is the identification of `(W_e)_e = ℂ`
with `im ε(δ_e ē) = ℂ`. -/
private def repDoubleToCenterEpsF : 𝟙_ 𝒞 ⟶ toGradedObj (𝟙_ (RepDouble G ω)) :=
  ⟨fun g ↦ if hg : g = 1 then
    (eqToIso (congrArg (𝟙_ 𝒞).deg hg)).hom ≫
      fgHom
        ({ toFun := fun u ↦
            ⟨(simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1 u : ℂ),
              ⟨(simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1 u : ℂ), by
                rw [RepDouble.proj_def]
                -- The unit object of `Rep(D^ω G)` is `RepDouble.tensorUnit`.
                change (RepDouble.tensorUnit (ω := ω)).action (TwistedDouble.basis 1 1) _ = _
                rw [← RepDouble.proj_def, RepDouble.tensorUnit_proj]
                simp⟩⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } :
          ((𝟙_ 𝒞).deg 1 : Type) →ₗ[ℂ] ((toGradedObj (𝟙_ (RepDouble G ω))).deg 1 : Type)) ≫
      (eqToIso (congrArg (toGradedObj (𝟙_ (RepDouble G ω))).deg hg.symm)).hom
    else 0⟩

/-- The value of `repDoubleToCenterEpsF` on a vector of degree `e`, as a complex number. -/
private lemma repDoubleToCenterEpsF_app_val {e : G} (he : e = 1)
    (w : (simpleObj (k := ℂ) (ω := invThreeCocycle ω) 1).deg e) :
    (((repDoubleToCenterEpsF (G := G) (ω := ω)).app e).hom.hom w).val =
      simpleObjDegSelfEquiv 1 (degEquiv (V := simpleObj 1) he w) := by
  subst he
  simp [repDoubleToCenterEpsF, fgHom_hom_hom, degEquiv_rfl]

/-- The half braiding of the unit object of `Z(Vec_G^{ω⁻¹})` is the composite of the unitors. -/
private lemma tensorUnit_halfBraiding_inv_single (U : 𝒞) (g : G) (u : U.deg g)
    (v : (𝟙_ 𝒞).deg (g⁻¹ * g)) :
    (((𝟙_ (Center 𝒞)).snd.β U).inv.app g).hom.hom (Pi.single g (u ⊗ₜ[ℂ] v)) =
      Pi.single (1 : G) (simpleObjUnit (k := ℂ) (ω := invThreeCocycle ω) 1 ⊗ₜ[ℂ]
        (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1
            (degEquiv (V := simpleObj (k := ℂ) (ω := invThreeCocycle ω) 1) (inv_mul_cancel g) v) •
          degEquiv (V := U) (show g = (1 : G)⁻¹ * g by rw [inv_one, one_mul]) u)) := by
  -- By definition this half braiding is `ρ_U ≫ λ_U⁻¹`.
  change ((PointedGradedVec.leftUnitor U).inv.app g).hom.hom
    (((PointedGradedVec.rightUnitor U).hom.app g).hom.hom (Pi.single g (u ⊗ₜ[ℂ] v))) = _
  rw [rightUnitor_hom_single, map_smul, leftUnitor_inv_apply, ← Pi.single_smul,
    ← TensorProduct.tmul_smul]
  rfl

/-- `repDoubleToCenterEpsF` is compatible with the half braidings, which are trivial on both
sides: `δ_e ā` acts on `(ℂ, ε)` as the identity. -/
private lemma repDoubleToCenterEpsF_comm_inv (U : 𝒞) :
    U ◁ repDoubleToCenterEpsF (G := G) (ω := ω) ≫
        ((halfBraidingOfRepDouble (𝟙_ (RepDouble G ω))).β U).inv =
      ((𝟙_ (Center 𝒞)).snd.β U).inv ≫ repDoubleToCenterEpsF (G := G) (ω := ω) ▷ U := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  by_cases hga : a⁻¹ * g = 1
  swap
  · -- The unit object vanishes in degrees other than `e`.
    have := subsingleton_simpleObj_deg_ne (k := ℂ) (ω := invThreeCocycle ω) hga
    obtain rfl : v = 0 := Subsingleton.elim v 0
    simp
  obtain rfl : g = a := by rw [← mul_inv_cancel_left a g, hga, mul_one]
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_app_single]
  rw [halfBraidingOfRepDouble_inv_single]
  refine Eq.trans ?_ ((congrArg _ (tensorUnit_halfBraiding_inv_single U g u v)).trans
    (PointedGradedVec.whiskerRight_single _ U g 1 _ _)).symm
  refine (degEquiv_tensorObj_single_left (Y := toGradedObj (𝟙_ (RepDouble G ω)))
    (Z := U) (mul_inv_cancel g) _ _).symm.trans ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (Subtype.ext ?_) (by rw [degEquiv_apply_degEquiv])
  rw [degEquiv_toGradedObj_val, degEquiv_toGradedObj_val, conjActionLinear_val]
  -- On the unit object `(ℂ, ε)` an element of `D^ω G` acts as multiplication by its counit.
  change TwistedDouble.counit (TwistedDouble.basis (g * (g⁻¹ * g) * g⁻¹) g) * _ = _
  rw [TwistedDouble.counit_basis, ite_eq_left (by group), one_mul,
    repDoubleToCenterEpsF_app_val hga v, Submodule.coe_smul_of_tower, smul_eq_mul,
    repDoubleToCenterEpsF_app_val rfl (simpleObjUnit 1), degEquiv_rfl, LinearEquiv.refl_apply,
    simpleObjDegSelfEquiv_unit, mul_one]

/-- The morphism `ε : 𝟙 ⟶ Eq(ℂ, ε)` of `Z(Vec_G^{ω⁻¹})`. -/
private def repDoubleToCenterEpsHom :
    𝟙_ (DrinfeldCenter G (invThreeCocycle ω)) ⟶ repDoubleToCenter.obj (𝟙_ (RepDouble G ω)) where
  f := repDoubleToCenterEpsF
  -- The half braidings are given through their inverses, so the square is inverted.
  comm U := (CommSq.vert_inv (g := ((𝟙_ (Center 𝒞)).snd.β U).symm)
    (h := ((halfBraidingOfRepDouble (𝟙_ (RepDouble G ω))).β U).symm)
    ⟨repDoubleToCenterEpsF_comm_inv U⟩).w

/-- `repDoubleToCenterEpsF` is an isomorphism: both sides are `ℂ` in degree `e` and zero in the
other degrees. -/
private theorem isIso_repDoubleToCenterEpsF :
    IsIso (repDoubleToCenterEpsHom (G := G) (ω := ω)).f := by
  let invF : toGradedObj (𝟙_ (RepDouble G ω)) ⟶
      𝟙_ (𝒞) :=
    ⟨fun g ↦ if hg : g = 1 then
      (eqToIso (congrArg (toGradedObj (𝟙_ (RepDouble G ω))).deg hg)).hom ≫
        fgHom ((simpleObjDegSelfEquiv 1).symm.toLinearMap.comp
          (LinearMap.range ((𝟙_ (RepDouble G ω)).proj 1)).subtype) ≫
        (eqToIso (congrArg (𝟙_ (𝒞)).deg hg.symm)).hom
      else 0⟩
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · refine hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ ?_
    by_cases hg : g = 1
    · subst hg
      -- Evaluate `invF ∘ repDoubleToCenterEpsF` on degree-1 vectors.
      change ((invF.app 1).hom.hom
        (((repDoubleToCenterEpsF (G := G) (ω := ω)).app 1).hom.hom u)) = u
      dsimp only [repDoubleToCenterEpsF, invF]
      rw [dite_eq_left rfl, dite_eq_left rfl]
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, fgHom_hom_hom,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearEquiv.symm_apply_apply _ u
    · have : Subsingleton ((𝟙_ (DrinfeldCenter G (invThreeCocycle ω))).unrev.fst.deg g) :=
        subsingleton_simpleObj_deg_ne (k := ℂ) (ω := invThreeCocycle ω) hg
      exact Subsingleton.elim _ _
  · refine hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    by_cases hg : g = 1
    · subst hg
      apply Subtype.ext
      -- Evaluate `repDoubleToCenterEpsF ∘ invF` on degree-1 vectors.
      change (((repDoubleToCenterEpsF (G := G) (ω := ω)).app 1).hom.hom
        ((invF.app 1).hom.hom v)).val = v.val
      dsimp only [repDoubleToCenterEpsF, invF]
      rw [dite_eq_left rfl, dite_eq_left rfl]
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, fgHom_hom_hom,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearEquiv.apply_symm_apply _ v.val
    · apply Subtype.ext
      -- Evaluate `repDoubleToCenterEpsF ∘ invF` on non-identity degrees (both sides zero).
      change (((repDoubleToCenterEpsF (G := G) (ω := ω)).app g).hom.hom
        ((invF.app g).hom.hom v)).val = v.val
      have hv : ((𝟙_ (RepDouble G ω)).proj g) v.val = v.val := toGradedObj_proj_eq v
      have h0 : ((𝟙_ (RepDouble G ω)).proj g) v.val = 0 := by
        let x : ℂ := v.val
        -- Unfold the unit object projection on `ℂ`.
        change (RepDouble.tensorUnit (ω := ω)).proj g x = 0
        rw [RepDouble.tensorUnit_proj]
        simp [hg]
      rw [← hv, h0]
      simp [repDoubleToCenterEpsF, invF, hg]

/-- The unit isomorphism `ε : 𝟙 ≅ Eq(ℂ, ε)` of Lemma B.2. -/
private def repDoubleToCenterEpsIso :
    𝟙_ (DrinfeldCenter G (invThreeCocycle ω)) ≅
      repDoubleToCenter.obj (𝟙_ (RepDouble G ω)) :=
  haveI : IsIso (repDoubleToCenterEpsHom (G := G) (ω := ω)).f := isIso_repDoubleToCenterEpsF
  let e := Center.isoMk
    (X := (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))).unrev)
    (Y := (repDoubleToCenter.obj (𝟙_ (RepDouble G ω))).unrev)
    (repDoubleToCenterEpsHom (G := G) (ω := ω))
  have he : e.hom = repDoubleToCenterEpsHom (G := G) (ω := ω) := by simp [e]
  ⟨repDoubleToCenterEpsHom (G := G) (ω := ω), e.inv, he ▸ e.hom_inv_id, he ▸ e.inv_hom_id⟩

/-! ### Lemma B.2: the tensorator `Eq V ⊗ Eq W ≅ Eq (V ⊗ W)` -/

/-- The inclusion `⨁_h V_h ⊗ W_{h⁻¹ g} → (V ⊗ W)_g`. It takes values in
`(V ⊗ W)_g = im (ρ ⊗ ψ)(Δ(δ_g ē))` because `Δ(δ_g ē) = ∑_h δ_h ē ⊗ δ_{h⁻¹ g} ē`. -/
private def repDoubleToCenterMuLinear (V W : RepDouble G ω) (g : G) :
    ((PointedGradedVec.tensorObj (toGradedObj V) (toGradedObj W)).deg g : Type) →ₗ[ℂ]
      ((toGradedObj (V ⊗ W)).deg g : Type) :=
  ∑ h : G,
    (LinearMap.codRestrict (LinearMap.range ((V ⊗ W).proj g))
      (TensorProduct.map (LinearMap.range (V.proj h)).subtype
        (LinearMap.range (W.proj (h⁻¹ * g))).subtype)
      fun t ↦ by
        refine ⟨TensorProduct.map (LinearMap.range (V.proj h)).subtype
            (LinearMap.range (W.proj (h⁻¹ * g))).subtype t, ?_⟩
        refine TensorProduct.inductionOn t (fun v w ↦ ?_) (fun _ _ h₁ h₂ ↦ by
          simp only [map_add, h₁, h₂])
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
        rw [← toGradedObj_proj_eq v, ← toGradedObj_proj_eq w]
        -- Unfold tensor object projection on homogeneous pure tensors.
        change (RepDouble.tensorObj V W).proj g (V.proj h v.val ⊗ₜ[ℂ] W.proj (h⁻¹ * g) w.val) =
          v.val ⊗ₜ[ℂ] w.val
        rw [RepDouble.tensorObj_proj_tmul, ite_eq_left (mul_inv_cancel_left h g).symm,
          toGradedObj_proj_eq v, toGradedObj_proj_eq w]).comp
      (LinearMap.proj (R := ℂ)
        (φ := fun h' ↦ ((toGradedObj V).deg h' : Type) ⊗[ℂ]
          (toGradedObj W).deg (h'⁻¹ * g)) h)

private lemma repDoubleToCenterMuLinear_single (V W : RepDouble G ω) (g h : G)
    (v : (toGradedObj V).deg h) (w : (toGradedObj W).deg (h⁻¹ * g)) :
    (repDoubleToCenterMuLinear V W g (Pi.single h (v ⊗ₜ[ℂ] w))).val = v.val ⊗ₜ[ℂ] w.val := by
  unfold repDoubleToCenterMuLinear
  rw [LinearMap.sum_apply, Finset.sum_eq_single h]
  · -- Evaluate the `h`-th summand of `repDoubleToCenterMuLinear` on `Pi.single h`.
    change (TensorProduct.map (LinearMap.range (V.proj h)).subtype
        (LinearMap.range (W.proj (h⁻¹ * g))).subtype)
      ((Pi.single (M := fun h' ↦ ((toGradedObj V).deg h' : Type) ⊗[ℂ]
        (toGradedObj W).deg (h'⁻¹ * g)) h (v ⊗ₜ[ℂ] w)) h) = v.val ⊗ₜ[ℂ] w.val
    rw [Pi.single_eq_same, TensorProduct.map_tmul]
    rfl
  · intro h' _ hh'; simp [Pi.single_eq_of_ne hh']
  · intro hm; exact absurd (Finset.mem_univ h) hm

/-- The graded map `Eq V ⊗ Eq W ⟶ Eq (V ⊗ W)` underlying the tensorator. -/
private def repDoubleToCenterMuF (V W : RepDouble G ω) :
    toGradedObj V ⊗ toGradedObj W ⟶ toGradedObj (V ⊗ W) :=
  ⟨fun g ↦ fgHom (repDoubleToCenterMuLinear V W g)⟩


private lemma repDoubleToCenterMuF_app_single (V W : RepDouble G ω) (g h : G)
    (v : (toGradedObj V).deg h) (w : (toGradedObj W).deg (h⁻¹ * g)) :
    (((repDoubleToCenterMuF V W).app g).hom.hom (Pi.single h (v ⊗ₜ[ℂ] w))).val =
      v.val ⊗ₜ[ℂ] w.val :=
  repDoubleToCenterMuLinear_single V W g h v w

private lemma centerTensorObj_halfBraiding_inv (V W : RepDouble G ω)
    (U : 𝒞) :
    ((Center.tensorObj (repDoubleToCenter.obj V).unrev
        (repDoubleToCenter.obj W).unrev).snd.β U).inv =
      (α_ U (toGradedObj V) (toGradedObj W)).inv ≫
        ((halfBraidingOfRepDouble V).β U).inv ▷ toGradedObj W ≫
        (α_ (toGradedObj V) U (toGradedObj W)).hom ≫
        toGradedObj V ◁ ((halfBraidingOfRepDouble W).β U).inv ≫
        (α_ (toGradedObj V) (toGradedObj W) U).inv := by
  let e : ((toGradedObj V ⊗ toGradedObj W) ⊗ U) ≅
      (U ⊗ (toGradedObj V ⊗ toGradedObj W)) :=
    α_ (toGradedObj V) (toGradedObj W) U ≪≫
      whiskerLeftIso (toGradedObj V) ((halfBraidingOfRepDouble W).β U) ≪≫
      (α_ (toGradedObj V) U (toGradedObj W)).symm ≪≫
      whiskerRightIso ((halfBraidingOfRepDouble V).β U) (toGradedObj W) ≪≫
      α_ U (toGradedObj V) (toGradedObj W)
  have hhom : ((Center.tensorObj (repDoubleToCenter.obj V).unrev
      (repDoubleToCenter.obj W).unrev).snd.β U).hom = e.hom := by
    simp only [Center.tensorObj, e, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
    rfl
  have hinvEq : ((Center.tensorObj (repDoubleToCenter.obj V).unrev
      (repDoubleToCenter.obj W).unrev).snd.β U).inv = e.inv :=
    (Iso.inv_eq_inv _ e).mpr hhom
  simpa [e, Category.assoc] using hinvEq


/-- The action of `∑_l δ_l ā` on a tensor product of modules, on homogeneous vectors
`v ∈ V_h` and `w ∈ W_k`: since `Δ(δ_l ā) = ∑_m γ_a(m, m⁻¹ l) δ_m ā ⊗ δ_{m⁻¹ l} ā`, it is
`γ_a(a h a⁻¹, a k a⁻¹) ρ(δ_{a h a⁻¹} ā) v ⊗ ψ(δ_{a k a⁻¹} ā) w`. -/
private lemma conjActionLinear_tensor_val (V W : RepDouble G ω) (a g h : G)
    (v : (toGradedObj V).deg h) (w : (toGradedObj W).deg (h⁻¹ * (a⁻¹ * g))) :
    (conjActionLinear (V ⊗ W) a (a⁻¹ * g)
        (((repDoubleToCenterMuF V W).app (a⁻¹ * g)).hom.hom (Pi.single h (v ⊗ₜ[ℂ] w)))).val =
      (gamma ω a (a * h * a⁻¹) (a * (h⁻¹ * (a⁻¹ * g)) * a⁻¹) : ℂ) •
        (V.action (TwistedDouble.basis (a * h * a⁻¹) a) v.val ⊗ₜ[ℂ]
          W.action (TwistedDouble.basis (a * (h⁻¹ * (a⁻¹ * g)) * a⁻¹) a) w.val) := by
  rw [conjActionLinear_val, repDoubleToCenterMuF_app_single,
    ← toGradedObj_proj_eq v, ← toGradedObj_proj_eq w]
  -- The tensor product of `Rep(D^ω G)` is `RepDouble.tensorObj`.
  change (RepDouble.tensorObj V W).action (TwistedDouble.basis (a * (a⁻¹ * g) * a⁻¹) a)
      (V.proj h v.val ⊗ₜ[ℂ] W.proj (h⁻¹ * (a⁻¹ * g)) w.val) = _
  rw [RepDouble.tensorObj_action_basis_proj, ite_eq_left (by group)]
  congr 2 <;> simp [RepDouble.action_basis_proj]

/-- The tensorator is compatible with the half braidings. On `u ⊗ v ⊗ w ∈ U_a ⊗ V_h ⊗ W_k`,
the half braiding of `Eq V ⊗ Eq W` moves `u` past `v` and then past `w`; the three associators
contribute `ω(a, h, k) ω(a h a⁻¹, a k a⁻¹, a) / ω(a h a⁻¹, a, k) = γ_a(a h a⁻¹, a k a⁻¹)`, which
is the scalar in the action of `Δ(∑_l δ_l ā)` on `V ⊗ W`. -/
private lemma repDoubleToCenterMuF_comm_inv (V W : RepDouble G ω) (U : 𝒞) :
    U ◁ repDoubleToCenterMuF V W ≫ ((halfBraidingOfRepDouble (V ⊗ W)).β U).inv =
      ((α_ U (toGradedObj V) (toGradedObj W)).inv ≫
        ((halfBraidingOfRepDouble V).β U).inv ▷ toGradedObj W ≫
        (α_ (toGradedObj V) U (toGradedObj W)).hom ≫
        toGradedObj V ◁ ((halfBraidingOfRepDouble W).β U).inv ≫
        (α_ (toGradedObj V) (toGradedObj W) U).inv) ≫ repDoubleToCenterMuF V W ▷ U := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_right_hom_ext fun a h u v w ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_app_single, associator_inv_app_single]
  rw [halfBraidingOfRepDouble_inv_single]
  simp only [map_smul]
  rw [whiskerRight_app_single]
  rw [halfBraidingOfRepDouble_inv_single]
  rw [associator_hom_app_single]
  simp only [map_smul]
  rw [whiskerLeft_app_single]
  rw [halfBraidingOfRepDouble_inv_single]
  rw [associator_inv_app_single]
  simp only [map_smul]
  rw [whiskerRight_app_single]
  rw [smul_smul, smul_smul, ← Pi.single_smul, TensorProduct.smul_tmul']
  have hdeg : (a * h * a⁻¹) * (((a * h * a⁻¹)⁻¹ * g) * ((a * h * a⁻¹)⁻¹ * (a * h))⁻¹) =
      g * a⁻¹ := by group
  refine (degEquiv_tensorObj_single_left (Y := toGradedObj (V ⊗ W)) (Z := U)
    hdeg.symm _ _).symm.trans ?_
  congr 1
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (Subtype.ext ?_) (by simp only [degEquiv_apply_degEquiv])
  rw [Submodule.coe_smul_of_tower, degEquiv_toGradedObj_val, degEquiv_toGradedObj_val,
    conjActionLinear_tensor_val, repDoubleToCenterMuF_app_single,
    degEquiv_toGradedObj_val, conjActionLinear_val, degEquiv_toGradedObj_val,
    degEquiv_toGradedObj_val, degEquiv_toGradedObj_val, conjActionLinear_val,
    degEquiv_toGradedObj_val, degEquiv_toGradedObj_val]
  have ha1 : a * (a⁻¹ * (a * h)) * a⁻¹ = a * h * a⁻¹ := by group
  have ha2 : ((a * h * a⁻¹)⁻¹ * (a * h)) *
      (((a * h * a⁻¹)⁻¹ * (a * h))⁻¹ * ((a * h * a⁻¹)⁻¹ * g)) *
      ((a * h * a⁻¹)⁻¹ * (a * h))⁻¹ = a * (h⁻¹ * (a⁻¹ * g)) * a⁻¹ := by group
  have ha3 : (a * h * a⁻¹)⁻¹ * (a * h) = a := by group
  rw [ha1, ha2, ha3]
  congr 1
  norm_cast
  -- Reduce the words in `G` to normal form, then apply the identity.
  simpa only [invThreeCocycle_ω, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
    mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one]
    using gamma_conj_eq ω a h (h⁻¹ * (a⁻¹ * g))

/-- The tensorator `μ : Eq V ⊗ Eq W ⟶ Eq (V ⊗ W)` as a morphism of `Z(Vec_G^{ω⁻¹})`. -/
private def repDoubleToCenterMuHom (V W : RepDouble G ω) :
    repDoubleToCenter.obj V ⊗ repDoubleToCenter.obj W ⟶
      repDoubleToCenter.obj (V ⊗ W) where
  f := repDoubleToCenterMuF V W
  -- The half braidings are given through their inverses, so the square is inverted.
  comm U := (CommSq.vert_inv
    (g := ((repDoubleToCenter.obj V ⊗ repDoubleToCenter.obj W).unrev.snd.β U).symm)
    (h := ((halfBraidingOfRepDouble (V ⊗ W)).β U).symm)
    ⟨(repDoubleToCenterMuF_comm_inv V W U).trans
      (congrArg (· ≫ repDoubleToCenterMuF V W ▷ U)
        (centerTensorObj_halfBraiding_inv V W U).symm)⟩).w

/-- The projection `ρ(δ_h ē)`, as a linear map from `X` onto `X_h`. -/
private def rangeProj (X : RepDouble G ω) (h : G) :
    X.carrier →ₗ[ℂ] ((toGradedObj X).deg h : Type) where
  toFun x := ⟨X.proj h x, ⟨x, rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- `(ρ ⊗ ψ)(Δ(δ_g ē)) = ∑_h ρ(δ_h ē) ⊗ ψ(δ_{h⁻¹ g} ē)`, the formula in the proof of Lemma B.2
showing that `(V ⊗ W)_g = ⨁_h V_h ⊗ W_{h⁻¹ g}`. -/
private lemma tensorObj_proj_eq_sum (V W : RepDouble G ω) (g : G) :
    (RepDouble.tensorObj V W).proj g =
      ∑ h : G, TensorProduct.map (V.proj h) (W.proj (h⁻¹ * g)) := by
  refine RepDouble.eq_of_proj₂ fun a b x y ↦ ?_
  rw [RepDouble.tensorObj_proj_tmul, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp only [TensorProduct.map_tmul, RepDouble.proj_proj_same]
    by_cases hab : a * b = g
    · rw [ite_eq_left hab.symm, (by rw [← hab]; group : a⁻¹ * g = b), RepDouble.proj_proj_same]
    · rw [ite_eq_right (Ne.symm hab), RepDouble.proj_proj_ne W
        (fun heq ↦ hab (by rw [← heq, mul_inv_cancel_left])), TensorProduct.tmul_zero]
  · intro h _ hha
    simp only [TensorProduct.map_tmul, RepDouble.proj_proj_ne V hha, TensorProduct.zero_tmul]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- The tensorator is an isomorphism of graded vector spaces. Its inverse has components
`ρ(δ_h ē) ⊗ ψ(δ_{h⁻¹ g} ē) : (V ⊗ W)_g → V_h ⊗ W_{h⁻¹ g}`. -/
private theorem isIso_repDoubleToCenterMuF (V W : RepDouble G ω) :
    IsIso (repDoubleToCenterMuHom V W).f := by
  let invF : toGradedObj (V ⊗ W) ⟶ toGradedObj V ⊗ toGradedObj W :=
    ⟨fun g ↦ fgHom <| LinearMap.pi fun h ↦
      (TensorProduct.map (rangeProj V h) (rangeProj W (h⁻¹ * g))).comp
        (LinearMap.range ((V ⊗ W).proj g)).subtype⟩
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h v w ↦ ?_
    funext k
    -- Evaluate `invF ∘ repDoubleToCenterMuF` at component `k`.
    change TensorProduct.map (rangeProj V k) (rangeProj W (k⁻¹ * g))
        (repDoubleToCenterMuLinear V W g (Pi.single h (v ⊗ₜ[ℂ] w))).val =
      (Pi.single (M := fun k' ↦ ((toGradedObj V).deg k' : Type) ⊗[ℂ]
        (toGradedObj W).deg (k'⁻¹ * g)) h (v ⊗ₜ[ℂ] w)) k
    erw [repDoubleToCenterMuLinear_single, TensorProduct.map_tmul]
    by_cases hkh : k = h
    · subst hkh
      rw [Pi.single_eq_same]
      refine congrArg₂ (· ⊗ₜ[ℂ] ·) (Subtype.ext (toGradedObj_proj_eq v))
        (Subtype.ext (toGradedObj_proj_eq w))
    · rw [Pi.single_eq_of_ne hkh]
      have hv0 : rangeProj V k v.val = 0 := Subtype.ext (toGradedObj_proj_ne v hkh)
      rw [hv0, TensorProduct.zero_tmul]
  · refine hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun z ↦ Subtype.ext ?_
    -- Evaluate `repDoubleToCenterMuF ∘ invF` on a degree-`g` vector `z`.
    change (repDoubleToCenterMuLinear V W g
        (fun h ↦ TensorProduct.map (rangeProj V h) (rangeProj W (h⁻¹ * g)) z.val)).val = z.val
    unfold repDoubleToCenterMuLinear
    rw [LinearMap.sum_apply]
    simp only [Submodule.coe_sum, LinearMap.comp_apply]
    have hterm : ∀ (h : G)
        (hf : ∀ t, TensorProduct.map (LinearMap.range (V.proj h)).subtype
          (LinearMap.range (W.proj (h⁻¹ * g))).subtype t ∈
            LinearMap.range ((V ⊗ W).proj g)),
        ((LinearMap.codRestrict (LinearMap.range ((V ⊗ W).proj g))
          (TensorProduct.map (LinearMap.range (V.proj h)).subtype
            (LinearMap.range (W.proj (h⁻¹ * g))).subtype) hf)
          (TensorProduct.map (rangeProj V h) (rangeProj W (h⁻¹ * g)) z.val)).val =
        TensorProduct.map (V.proj h) (W.proj (h⁻¹ * g)) z.val := fun h _ ↦
      LinearMap.congr_fun
        (show (TensorProduct.map (LinearMap.range (V.proj h)).subtype
            (LinearMap.range (W.proj (h⁻¹ * g))).subtype).comp
            (TensorProduct.map (rangeProj V h) (rangeProj W (h⁻¹ * g))) =
          TensorProduct.map (V.proj h) (W.proj (h⁻¹ * g)) from
          TensorProduct.ext' fun _ _ ↦ rfl) z.val
    refine (Finset.sum_congr rfl fun h _ ↦ hterm h _).trans ?_
    have hproj : ((V ⊗ W).proj g) z.val =
        ∑ h : G, TensorProduct.map (V.proj h) (W.proj (h⁻¹ * g)) z.val := by
      rw [← LinearMap.sum_apply]
      exact LinearMap.congr_fun (tensorObj_proj_eq_sum V W g) z.val
    rw [← hproj, toGradedObj_proj_eq z]

/-- The tensorator `μ : Eq V ⊗ Eq W ≅ Eq (V ⊗ W)` of Lemma B.2. -/
private def repDoubleToCenterMuIso (V W : RepDouble G ω) :
    repDoubleToCenter.obj V ⊗ repDoubleToCenter.obj W ≅
      repDoubleToCenter.obj (V ⊗ W) :=
  haveI : IsIso (repDoubleToCenterMuHom V W).f := isIso_repDoubleToCenterMuF V W
  let e := Center.isoMk
    (X := (repDoubleToCenter.obj V ⊗ repDoubleToCenter.obj W).unrev)
    (Y := (repDoubleToCenter.obj (V ⊗ W)).unrev)
    (repDoubleToCenterMuHom V W)
  have he : e.hom = repDoubleToCenterMuHom V W := by simp [e]
  ⟨repDoubleToCenterMuHom V W, e.inv, he ▸ e.hom_inv_id, he ▸ e.inv_hom_id⟩

/-! ### Lemma B.2: coherence of the monoidal structure -/

/-- Two linear maps agree on a vector which is zero. -/
private lemma apply_eq_apply_of_eq_zero {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (φ ψ : M →ₗ[ℂ] N) {x : M} (hx : x = 0) : φ x = ψ x := by
  rw [hx, map_zero, map_zero]

/-- The left unitors correspond: `λ_{Eq V}` and `Eq(λ_V) ∘ μ ∘ (ε ⊗ 1)` both send `1 ⊗ v` to
`v`. -/
private lemma repDoubleToCenterCoreMonoidal_left_unitality (V : RepDouble G ω) :
    (λ_ (repDoubleToCenter.obj V)).hom =
      repDoubleToCenterEpsIso.hom ▷ repDoubleToCenter.obj V ≫
        (repDoubleToCenterMuIso (𝟙_ (RepDouble G ω)) V).hom ≫
        repDoubleToCenter.map (λ_ V).hom := by
  apply Center.Hom.ext
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun h (u : (𝟙_ 𝒞).deg h) (v : (toGradedObj V).deg (h⁻¹ * g)) ↦ ?_
  by_cases hh : h = 1
  swap
  · -- The unit object vanishes in degrees other than `e`.
    have : Subsingleton ((𝟙_ 𝒞).deg h) :=
      subsingleton_simpleObj_deg_ne (k := ℂ) (ω := invThreeCocycle ω) hh
    have h0 : Pi.single (M := fun h' ↦ ((𝟙_ 𝒞).deg h' : Type) ⊗[ℂ]
        (toGradedObj V).deg (h'⁻¹ * g)) h (u ⊗ₜ[ℂ] v) = 0 := by
      rw [Subsingleton.elim u 0, TensorProduct.zero_tmul, Pi.single_zero]
    exact apply_eq_apply_of_eq_zero _ _ h0
  subst hh
  apply Subtype.ext
  -- Unfold both sides on a pure tensor `u ⊗ v` with `u` of degree `e`.
  change (((PointedGradedVec.leftUnitor (toGradedObj V)).hom.app g).hom.hom
      (Pi.single 1 (u ⊗ₜ[ℂ] v))).val =
    (((toGradedMap (λ_ V).hom).app g).hom.hom
      (repDoubleToCenterMuLinear (𝟙_ (RepDouble G ω)) V g
        (((PointedGradedVec.whiskerRight (repDoubleToCenterEpsF (G := G) (ω := ω))
            (toGradedObj V)).app g).hom.hom (Pi.single 1 (u ⊗ₜ[ℂ] v))))).val
  rw [toGradedMap_val, leftUnitor_hom_single, Submodule.coe_smul_of_tower,
    degEquiv_toGradedObj_val, PointedGradedVec.whiskerRight_single,
    repDoubleToCenterMuLinear_single, RepDouble.leftUnitor_hom_hom,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
  congr 1
  exact (repDoubleToCenterEpsF_app_val rfl u).symm

/-- The right unitors correspond: `ρ_{Eq V}` and `Eq(ρ_V) ∘ μ ∘ (1 ⊗ ε)` both send `v ⊗ 1` to
`v`. -/
private lemma repDoubleToCenterCoreMonoidal_right_unitality (V : RepDouble G ω) :
    (ρ_ (repDoubleToCenter.obj V)).hom =
      repDoubleToCenter.obj V ◁ repDoubleToCenterEpsIso.hom ≫
        (repDoubleToCenterMuIso V (𝟙_ (RepDouble G ω))).hom ≫
        repDoubleToCenter.map (ρ_ V).hom := by
  apply Center.Hom.ext
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun h (v : (toGradedObj V).deg h) (u : (𝟙_ 𝒞).deg (h⁻¹ * g)) ↦ ?_
  by_cases hh : h = g
  swap
  · -- The unit object vanishes in degrees other than `e`.
    have hne : h⁻¹ * g ≠ 1 := fun heq ↦ hh (inv_mul_eq_one.mp heq)
    have : Subsingleton ((𝟙_ 𝒞).deg (h⁻¹ * g)) :=
      subsingleton_simpleObj_deg_ne (k := ℂ) (ω := invThreeCocycle ω) hne
    have h0 : Pi.single (M := fun h' ↦ ((toGradedObj V).deg h' : Type) ⊗[ℂ]
        (𝟙_ 𝒞).deg (h'⁻¹ * g)) h (v ⊗ₜ[ℂ] u) = 0 := by
      rw [Subsingleton.elim u 0, TensorProduct.tmul_zero, Pi.single_zero]
    exact apply_eq_apply_of_eq_zero _ _ h0
  subst hh
  apply Subtype.ext
  -- Unfold both sides on a pure tensor `v ⊗ u` with `u` of degree `e`.
  change (((PointedGradedVec.rightUnitor (toGradedObj V)).hom.app h).hom.hom
      (Pi.single h (v ⊗ₜ[ℂ] u))).val =
    (((toGradedMap (ρ_ V).hom).app h).hom.hom
      (repDoubleToCenterMuLinear V (𝟙_ (RepDouble G ω)) h
        (((PointedGradedVec.whiskerLeft (toGradedObj V)
            (repDoubleToCenterEpsF (G := G) (ω := ω))).app h).hom.hom
          (Pi.single h (v ⊗ₜ[ℂ] u))))).val
  rw [toGradedMap_val, rightUnitor_hom_single, Submodule.coe_smul_of_tower,
    PointedGradedVec.whiskerLeft_single, repDoubleToCenterMuLinear_single,
    RepDouble.rightUnitor_hom_hom, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
  congr 1
  exact (repDoubleToCenterEpsF_app_val (inv_mul_cancel h) u).symm

/-- The tensorator is natural in the first variable: `Eq` is the identity on underlying linear
maps. -/
private lemma repDoubleToCenterMuIso_natural_left {X Y : RepDouble G ω} (f : X ⟶ Y)
    (W : RepDouble G ω) :
    repDoubleToCenter.map f ▷ repDoubleToCenter.obj W ≫ (repDoubleToCenterMuIso Y W).hom =
      (repDoubleToCenterMuIso X W).hom ≫ repDoubleToCenter.map (f ▷ W) := by
  apply Center.Hom.ext
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun h (v : (toGradedObj X).deg h) (w : (toGradedObj W).deg (h⁻¹ * g)) ↦
      Subtype.ext ?_
  -- Evaluate naturality on the left factor on a pure homogeneous tensor.
  change (repDoubleToCenterMuLinear _ W g
      (((PointedGradedVec.whiskerRight (toGradedMap f) (toGradedObj W)).app g).hom.hom
        (Pi.single h (v ⊗ₜ[ℂ] w)))).val =
    (((toGradedMap (f ▷ W)).app g).hom.hom
      (repDoubleToCenterMuLinear _ W g (Pi.single h (v ⊗ₜ[ℂ] w)))).val
  rw [PointedGradedVec.whiskerRight_single, repDoubleToCenterMuLinear_single, toGradedMap_val,
    toGradedMap_val, repDoubleToCenterMuLinear_single, RepDouble.whiskerRight_hom,
    LinearMap.rTensor_tmul]

/-- The tensorator is natural in the second variable. -/
private lemma repDoubleToCenterMuIso_natural_right {X Y : RepDouble G ω} (V : RepDouble G ω)
    (g' : X ⟶ Y) :
    repDoubleToCenter.obj V ◁ repDoubleToCenter.map g' ≫ (repDoubleToCenterMuIso V Y).hom =
      (repDoubleToCenterMuIso V X).hom ≫ repDoubleToCenter.map (V ◁ g') := by
  apply Center.Hom.ext
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun h (v : (toGradedObj V).deg h) (w : (toGradedObj _).deg (h⁻¹ * g)) ↦
      Subtype.ext ?_
  -- Evaluate naturality on the right factor on a pure homogeneous tensor.
  change (repDoubleToCenterMuLinear V _ g
      (((PointedGradedVec.whiskerLeft (toGradedObj V) (toGradedMap g')).app g).hom.hom
        (Pi.single h (v ⊗ₜ[ℂ] w)))).val =
    (((toGradedMap (V ◁ g')).app g).hom.hom
      (repDoubleToCenterMuLinear V _ g (Pi.single h (v ⊗ₜ[ℂ] w)))).val
  rw [PointedGradedVec.whiskerLeft_single, repDoubleToCenterMuLinear_single, toGradedMap_val,
    toGradedMap_val, repDoubleToCenterMuLinear_single, RepDouble.whiskerLeft_hom,
    LinearMap.lTensor_tmul]

/-- The associators correspond. The associator of `Rep(D^ω G)` is the action of
`Φ⁻¹ = ∑ ω(g, h, k)⁻¹ δ_g ē ⊗ δ_h ē ⊗ δ_k ē`, which multiplies `U_g ⊗ V_h ⊗ W_k` by
`ω⁻¹(g, h, k)`; so does the associator of `Vec_G^{ω⁻¹}`. -/
private lemma repDoubleToCenterMuIso_associativity (U V W : RepDouble G ω) :
    (repDoubleToCenterMuIso U V).hom ▷ repDoubleToCenter.obj W ≫
        (repDoubleToCenterMuIso (U ⊗ V) W).hom ≫ repDoubleToCenter.map (α_ U V W).hom =
      (α_ (repDoubleToCenter.obj U) (repDoubleToCenter.obj V) (repDoubleToCenter.obj W)).hom ≫
        repDoubleToCenter.obj U ◁ (repDoubleToCenterMuIso V W).hom ≫
        (repDoubleToCenterMuIso U (V ⊗ W)).hom := by
  apply Center.Hom.ext
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
    triple_left_hom_ext fun a b (u : (toGradedObj U).deg b)
        (v : (toGradedObj V).deg (b⁻¹ * a)) (w : (toGradedObj W).deg (a⁻¹ * g)) ↦ Subtype.ext ?_
  -- Evaluate monoidal associativity on a triple homogeneous pure tensor.
  change (((toGradedMap (α_ U V W).hom).app g).hom.hom
      (repDoubleToCenterMuLinear (U ⊗ V) W g
        (((PointedGradedVec.whiskerRight (repDoubleToCenterMuF U V)
            (toGradedObj W)).app g).hom.hom
          (Pi.single a (Pi.single b (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w))))).val =
    (repDoubleToCenterMuLinear U (V ⊗ W) g
      (((PointedGradedVec.whiskerLeft (toGradedObj U)
          (repDoubleToCenterMuF V W)).app g).hom.hom
        (((PointedGradedVec.associator (toGradedObj U) (toGradedObj V)
            (toGradedObj W)).hom.app g).hom.hom
          (Pi.single a (Pi.single b (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w))))).val
  rw [toGradedMap_val, associator_hom_app, PointedGradedVec.whiskerRight_single,
    repDoubleToCenterMuLinear_single]
  have hUV : (((repDoubleToCenterMuF U V).app a).hom.hom (Pi.single b (u ⊗ₜ[ℂ] v))).val =
      u.val ⊗ₜ[ℂ] v.val := by
    simp only [repDoubleToCenterMuF, fgHom_hom_hom]
    exact repDoubleToCenterMuLinear_single U V a b u v
  rw [hUV, assocHomLinear_single, map_smul, map_smul, Submodule.coe_smul_of_tower,
    PointedGradedVec.whiskerLeft_single, repDoubleToCenterMuLinear_single]
  have hVW : (((repDoubleToCenterMuF V W).app (b⁻¹ * g)).hom.hom
      (Pi.single (b⁻¹ * a) (v ⊗ₜ[ℂ] degEquiv (V := toGradedObj W)
        (show a⁻¹ * g = (b⁻¹ * a)⁻¹ * (b⁻¹ * g) by group) w))).val = v.val ⊗ₜ[ℂ] w.val := by
    simp only [repDoubleToCenterMuF, fgHom_hom_hom]
    rw [repDoubleToCenterMuLinear_single, degEquiv_toGradedObj_val]
  rw [hVW, RepDouble.associator_hom_hom, ← toGradedObj_proj_eq u, ← toGradedObj_proj_eq v,
    ← toGradedObj_proj_eq w, RepDouble.assocHomLinear_proj, toGradedObj_proj_eq u,
    toGradedObj_proj_eq v, toGradedObj_proj_eq w]
  simp [invThreeCocycle_ω]

/-- **Lemma B.2** (arXiv:1808.05060v3): the equivalence of categories between `Rep(D^ω G)` and
`Z(Vec_G^{ω⁻¹})` extends to a monoidal equivalence. The unit isomorphism `𝟙 ≅ Eq(ℂ, ε)` and the
tensorators `Eq V ⊗ Eq W ≅ Eq (V ⊗ W)` are the identifications of the underlying graded vector
spaces, and the associators and unitors of the two categories correspond. -/
def repDoubleToCenterCoreMonoidal :
    Functor.CoreMonoidal (repDoubleToCenter (G := G) (ω := ω)) where
  εIso := repDoubleToCenterEpsIso
  μIso := repDoubleToCenterMuIso
  μIso_hom_natural_left := repDoubleToCenterMuIso_natural_left
  μIso_hom_natural_right := repDoubleToCenterMuIso_natural_right
  associativity := repDoubleToCenterMuIso_associativity
  left_unitality := repDoubleToCenterCoreMonoidal_left_unitality
  right_unitality := repDoubleToCenterCoreMonoidal_right_unitality

/-! ### Lemma B.3: `Eq` is braided -/

/-- **Lemma B.3** (arXiv:1808.05060v3): the monoidal equivalence between `Rep(D^ω G)` and
`Z(Vec_G^{ω⁻¹})` is a braided equivalence. The braiding of `Rep(D^ω G)`, the flip composed with
the action of `R = ∑ δ_g ē ⊗ δ_h ḡ`, sends `v ⊗ w ∈ V_a ⊗ W_b` to `ψ(δ_{a b a⁻¹} ā) w ⊗ v`, which
is the half braiding of `Eq W` at `Eq V`, the braiding of `Z(Vec_G^{ω⁻¹})`.

The instance includes the monoidal structure of Lemma B.2 (`repDoubleToCenterCoreMonoidal`). -/
instance instBraidedRepDoubleToCenter :
    Functor.Braided (repDoubleToCenter (G := G) (ω := ω)) :=
  letI : Functor.Monoidal (repDoubleToCenter (G := G) (ω := ω)) :=
    (repDoubleToCenterCoreMonoidal (G := G) (ω := ω)).toMonoidal
  { braided V W := by
      apply Center.Hom.ext
      refine hom_ext fun g ↦ FGModuleCat.hom_ext <|
        pi_tensor_hom_ext fun a (v : (toGradedObj V).deg a) (w : (toGradedObj W).deg (a⁻¹ * g)) ↦
          Subtype.ext ?_
      have hμV : (Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) V W).f =
          repDoubleToCenterMuF V W := rfl
      have hμW : (Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) W V).f =
          repDoubleToCenterMuF W V := rfl
      have hL : (((Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) V W ≫
          repDoubleToCenter.map (β_ V W).hom).f.app g).hom.hom (Pi.single a (v ⊗ₜ[ℂ] w))).val =
          (((toGradedMap (β_ V W).hom).app g).hom.hom
            (repDoubleToCenterMuLinear V W g (Pi.single a (v ⊗ₜ[ℂ] w)))).val := by
        have h1 : (Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) V W ≫
            repDoubleToCenter.map (β_ V W).hom).f =
            (repDoubleToCenterMuF V W) ≫ toGradedMap (β_ V W).hom := by
          -- Unfold composition in `DrinfeldCenter` on underlying graded maps.
          change (Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) V W).f ≫
              toGradedMap (β_ V W).hom = _
          rw [hμV]; rfl
        rw [h1]; rfl
      have hR : ((((β_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj W)).hom ≫
          Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) W V).f.app g).hom.hom
            (Pi.single a (v ⊗ₜ[ℂ] w))).val =
          (repDoubleToCenterMuLinear W V g
            ((((halfBraidingOfRepDouble W).β (toGradedObj V)).inv.app g).hom.hom
              (Pi.single a (v ⊗ₜ[ℂ] w)))).val := by
        have hβ : (β_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj W)).hom.f =
            ((halfBraidingOfRepDouble W).β (toGradedObj V)).inv := by
          -- Unfold braiding in `BraidedRev (Center _)` as the inverse center braiding.
          change (β_ (repDoubleToCenter.obj W).unrev (repDoubleToCenter.obj V).unrev).inv.f = _
          exact Center.braiding_inv_f' _ _
        have h2 : ((β_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj W)).hom ≫
            Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) W V).f =
            ((halfBraidingOfRepDouble W).β (toGradedObj V)).inv ≫ repDoubleToCenterMuF W V := by
          -- Unfold composition in `DrinfeldCenter` on underlying graded maps.
          change (β_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj W)).hom.f ≫
              (Functor.LaxMonoidal.μ (repDoubleToCenter (G := G) (ω := ω)) W V).f = _
          rw [hβ, hμW]; rfl
        rw [h2]; rfl
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [toGradedMap_val, repDoubleToCenterMuLinear_single, halfBraidingOfRepDouble_inv_single,
        repDoubleToCenterMuLinear_single, degEquiv_toGradedObj_val, degEquiv_toGradedObj_val,
        conjActionLinear_val, RepDouble.braiding_hom_hom, ← toGradedObj_proj_eq v,
        ← toGradedObj_proj_eq w, RepDouble.braidingHomLinear_proj, toGradedObj_proj_eq v,
        toGradedObj_proj_eq w] }

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit morphism `ε` of the monoidal functor `Eq` is `repDoubleToCenterEpsF`. -/
private lemma lax_eps_f :
    (ε 𝐄).f =
      (repDoubleToCenterEpsF (G := G) (ω := ω)) := by
  -- Unfold `LaxMonoidal.ε` to `repDoubleToCenterEpsIso.hom.f`.
  change (repDoubleToCenterEpsIso (G := G) (ω := ω)).hom.f = _
  rfl

/-- The tensorator `μ` of the monoidal functor `Eq` is `repDoubleToCenterMuF`. -/
private lemma lax_mu_f (V W : RepDouble G ω) :
    (μ 𝐄 V W).f =
      repDoubleToCenterMuF V W := by
  -- Unfold `LaxMonoidal.μ` to `(repDoubleToCenterMuIso V W).hom.f`.
  change (repDoubleToCenterMuIso V W).hom.f = _
  rfl

/-! ### Lemma B.4: `Eq` is pivotal

A monoidal functor carries right duals to right duals (`Functor.mapRightDualIso`), so only the
pivotal isomorphisms have to be compared. Both are the canonical map to the double dual rescaled
on the degree `g` component: by `β⁻¹ = ∑ ω(g, g⁻¹, g)⁻¹ δ_g ē` in `Rep(D^ω G)`, and by
`ω⁻¹(g, g⁻¹, g)` in `Vec_G^{ω⁻¹}`. The comparison is made after pairing with the evaluation, where
it reduces to a statement in degree `1` about pure tensors. -/

/-- The pairing form of Lemma B.4 on graded spaces. Let `f : Eq(V*) ⟶ Eq(V)*` and
`η : Eq(𝟙) ⟶ 𝟙` be graded maps such that `η` is the identity of `ℂ` in degree `1` and `f` turns
the evaluation of `Eq V` into the evaluation `φ ⊗ v ↦ φ v` of `V`. Then the evaluation of `V*`
precomposed with the pivotal isomorphism of `Rep(D^ω G)` agrees with the evaluation of `Eq(V)*`
precomposed with the pivotal isomorphism of `Vec_G^{ω⁻¹}`: on `v ⊗ φ` with `v ∈ V_g` both give
`ω(g, g⁻¹, g)⁻¹ φ v`. -/
private lemma pivotal_eval_pointwise (V : RepDouble G ω)
    (f : toGradedObj Vᘁ ⟶ (toGradedObj V)ᘁ)
    (η : toGradedObj (𝟙_ (RepDouble G ω)) ⟶ 𝟙_ (𝒞))
    (hη : ∀ (w : (toGradedObj (𝟙_ (RepDouble G ω))).deg 1),
      ((η.app 1).hom.hom w) =
        (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val)
    (hB : ∀ (g : G) (φ : (toGradedObj Vᘁ).deg g) (v : (toGradedObj V).deg (g⁻¹ * 1)),
      ((f ▷ toGradedObj V ≫ ε_ (toGradedObj V) (toGradedObj V)ᘁ).app 1).hom.hom
          (Pi.single g (φ ⊗ₜ[ℂ] v)) =
        (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm
          ((RepDouble.dualCarrierEquiv V φ.val)
            (degEquiv (V := toGradedObj V) (mul_one g⁻¹) v).val)) :
    repDoubleToCenterMuF V Vᘁ ≫
        toGradedMap ((pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)) ≫ η =
      toGradedObj V ◁ f ≫ (pointedPivotalIsoApp (toGradedObj V)).hom ▷ (toGradedObj V)ᘁ ≫
        ε_ (toGradedObj V)ᘁ ((toGradedObj V)ᘁ)ᘁ := by
  refine hom_ext fun d ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun g (v : (toGradedObj V).deg g) (φ : (toGradedObj Vᘁ).deg (g⁻¹ * d)) ↦ ?_
  by_cases hd : d = 1
  · subst hd
    -- Evaluate both sides of the pivotal evaluation identity at degree 1.
    change (η.app 1).hom.hom
        (((toGradedMap ((pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ))).app 1).hom.hom
          (repDoubleToCenterMuLinear V Vᘁ 1 (Pi.single g (v ⊗ₜ[ℂ] φ)))) =
      ((toGradedObj V ◁ f ≫ (pointedPivotalIsoApp (toGradedObj V)).hom ▷ (toGradedObj V)ᘁ ≫
        ε_ (toGradedObj V)ᘁ ((toGradedObj V)ᘁ)ᘁ).app 1).hom.hom (Pi.single g (v ⊗ₜ[ℂ] φ))
    rw [pointedPivotalIsoApp_eval_of_pairing (toGradedObj V) (toGradedObj Vᘁ) f
      (fun h (u : (toGradedObj Vᘁ).deg h) (w : (toGradedObj V).deg h⁻¹) ↦
        (RepDouble.dualCarrierEquiv V u.val) w.val)
      hB g v φ, hη]
    congr 1
    rw [toGradedMap_val, repDoubleToCenterMuLinear_single, degEquiv_toGradedObj_val,
      RepDouble.pivotal_eval_hom_apply]
    -- Unfold `invThreeCocycle` scalar action on the homogeneous degree-`g` vector `v`.
    change (RepDouble.dualCarrierEquiv V φ.val) (V.action TwistedDouble.betaElemInv v.val) =
      ((invThreeCocycle ω).ω g g⁻¹ g : ℂ) * (RepDouble.dualCarrierEquiv V φ.val) v.val
    rw [TwistedDouble.betaElemInv_def, map_sum, LinearMap.sum_apply, Finset.sum_eq_single g]
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, invThreeCocycle_ω]
      rw [← RepDouble.proj_def, toGradedObj_proj_eq v]
    · intro h _ hhg
      simp only [map_smul, LinearMap.smul_apply]
      rw [← RepDouble.proj_def, toGradedObj_proj_ne v hhg, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ g) hm
  · have : Subsingleton ((𝟙_ (𝒞)).deg d) :=
      subsingleton_simpleObj_deg_ne (k := ℂ) (ω := invThreeCocycle ω) hd
    exact Subsingleton.elim _ _

/-- The left side of the pivotal comparison, paired with the evaluation of `Eq(V*)`, is `Eq`
applied to the evaluation of `V*` precomposed with the pivotal isomorphism of `V`, conjugated by
the tensorator and the unit comparison. -/
private theorem pivotal_hL_mor (V : RepDouble G ω) :
    ((repDoubleToCenter.map (pivotalIsoApp V).hom ≫
        (repDoubleToCenter.mapRightDualIso Vᘁ).hom).f) ▷
        (repDoubleToCenter.obj Vᘁ).unrev.fst ≫
      ε_ (repDoubleToCenter.obj Vᘁ).unrev.fst ((repDoubleToCenter.obj Vᘁ).unrev.fst)ᘁ =
    (μ 𝐄 V Vᘁ).f ≫
      (repDoubleToCenter.map ((pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ))).f ≫
      (η 𝐄).f := by
  have hdual : (repDoubleToCenter.mapRightDualIso Vᘁ).hom ▷ repDoubleToCenter.obj Vᘁ ≫
      ε_ (repDoubleToCenter.obj Vᘁ) (repDoubleToCenter.obj Vᘁ)ᘁ =
      μ 𝐄 ((Vᘁ : RepDouble G ω)ᘁ) Vᘁ ≫
        repDoubleToCenter.map (ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)) ≫
        η 𝐄 :=
    𝐄.mapRightDualIso_hom_whiskerRight_evaluation Vᘁ
  have hcomp : (repDoubleToCenter.map (pivotalIsoApp V).hom ≫
      (repDoubleToCenter.mapRightDualIso Vᘁ).hom) ▷ repDoubleToCenter.obj Vᘁ ≫
      ε_ (repDoubleToCenter.obj Vᘁ) (repDoubleToCenter.obj Vᘁ)ᘁ =
      μ 𝐄 V Vᘁ ≫
        repDoubleToCenter.map ((pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)) ≫
        η 𝐄 := by
    rw [MonoidalCategory.comp_whiskerRight (C := DrinfeldCenter G (invThreeCocycle ω)),
      Category.assoc, hdual,
      Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp, Category.assoc]
  have hcomp' := congrArg Center.Hom.f hcomp
  have hev : (ε_ (repDoubleToCenter.obj Vᘁ) (repDoubleToCenter.obj Vᘁ)ᘁ).f =
      ε_ (repDoubleToCenter.obj Vᘁ).unrev.fst ((repDoubleToCenter.obj Vᘁ).unrev.fst)ᘁ :=
    Center.evaluation_f (X := (repDoubleToCenter.obj Vᘁ).unrev)
  exact (congrArg _ hev.symm).trans (hcomp'.trans rfl)

/-- In the reversed center of a pivotal category, pairing `φ_X ≫ g*` with the evaluation is
computed on underlying objects, where the pivotal isomorphism is that of the base category. -/
private theorem braidedRev_center_pivotal_eval
    {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    {X Y : BraidedRev (Center C)} (g : Y ⟶ Xᘁ) :
    (((pivotalIsoApp X).hom ≫ gᘁ).f) ▷ Y.unrev.fst ≫ ε_ Y.unrev.fst (Y.unrev.fst)ᘁ =
    X.unrev.fst ◁ g.f ≫ (pivotalIsoApp X.unrev.fst).hom ▷ X.unrev.fstᘁ ≫
      ε_ X.unrev.fstᘁ (X.unrev.fstᘁ)ᘁ := by
  have hcomp : ((pivotalIsoApp X).hom ≫ gᘁ) ▷ Y ≫ ε_ Y Yᘁ =
      X ◁ g ≫ (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
    rw [MonoidalCategory.comp_whiskerRight (C := BraidedRev (Center C)),
      Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]
  have hcomp' := congrArg Center.Hom.f hcomp
  have hev1 : (ε_ Y Yᘁ).f = ε_ Y.unrev.fst (Y.unrev.fst)ᘁ :=
    Center.evaluation_f (X := Y.unrev)
  have hev2 : (ε_ Xᘁ (Xᘁ)ᘁ).f = ε_ X.unrev.fstᘁ (X.unrev.fstᘁ)ᘁ :=
    Center.evaluation_f (X := (X.unrev)ᘁ)
  have hpiv : (pivotalIsoApp X).hom.f = (pivotalIsoApp X.unrev.fst).hom := by
    rw [← TauCeti.pivotalIso_hom_app (C := BraidedRev (Center C))]
    exact Center.pivotalIsoApp_hom_f X.unrev
  have hL1 : ((pivotalIsoApp X).hom ≫ gᘁ).f ▷ Y.unrev.fst ≫ ε_ Y.unrev.fst (Y.unrev.fst)ᘁ =
      (((pivotalIsoApp X).hom ≫ gᘁ) ▷ Y ≫ ε_ Y Yᘁ).f := by
    rw [← hev1]; rfl
  have hR1 : (X ◁ g ≫ (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ).f =
      X.unrev.fst ◁ g.f ≫ (pivotalIsoApp X.unrev.fst).hom ▷ X.unrev.fstᘁ ≫
        ε_ X.unrev.fstᘁ (X.unrev.fstᘁ)ᘁ := by
    -- Unfold underlying morphisms in `Center C` for the composition on the right-hand side.
    change X.unrev.fst ◁ g.f ≫ (pivotalIsoApp X).hom.f ▷ X.unrev.fstᘁ ≫ (ε_ Xᘁ (Xᘁ)ᘁ).f = _
    rw [hpiv, hev2]; rfl
  exact hL1.trans (hcomp'.trans hR1)

/-- The unit comparison `η : Eq(𝟙) ⟶ 𝟙` is the identity of `ℂ` in degree `1`. -/
private theorem pivotal_eta (w : (toGradedObj (𝟙_ (RepDouble G ω))).deg 1) :
    (((η 𝐄).f.app 1).hom.hom w) =
      (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val := by
  have hεη : (ε 𝐄).f ≫
      (η 𝐄).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.ε_η 𝐄)
  have h1 := congrArg (fun m : 𝟙_ (𝒞) ⟶
        𝟙_ (𝒞) ↦
      (m.app 1).hom.hom ((simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val))
    hεη
  -- Unfold composition of graded morphisms at degree 1.
  change ((η 𝐄).f.app 1).hom.hom
      (((ε 𝐄).f.app 1).hom.hom
        ((simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val)) =
    (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val at h1
  have hε_eq : (((ε 𝐄).f.app 1).hom.hom
      ((simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val)) = w := by
    have hεF : (ε 𝐄).f =
        repDoubleToCenterEpsF (G := G) (ω := ω) := lax_eps_f
    rw [hεF]
    apply Subtype.ext
    -- Evaluate `repDoubleToCenterEpsF` at degree 1 on `w.val`.
    change (((repDoubleToCenterEpsF (G := G) (ω := ω)).app 1).hom.hom
      ((simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm w.val)).val = w.val
    dsimp only [repDoubleToCenterEpsF]
    rw [dite_eq_left rfl]
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, fgHom_hom_hom]
    simp
  rw [hε_eq] at h1
  exact h1

/-- The comparison `Eq(V*) ≅ Eq(V)*` turns the evaluation of `Eq V` into function application
`φ ⊗ v ↦ φ v`, the evaluation of `V` in `Rep(D^ω G)` (where `α = 1`). -/
private theorem pivotal_hB (V : RepDouble G ω) (g : G) (φ : (toGradedObj Vᘁ).deg g)
    (v : (toGradedObj V).deg (g⁻¹ * 1)) :
    (((repDoubleToCenter.mapRightDualIso V).hom.f ▷ toGradedObj V ≫
        ε_ (toGradedObj V) (toGradedObj V)ᘁ).app 1).hom.hom (Pi.single g (φ ⊗ₜ[ℂ] v)) =
      (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) 1).symm
        ((RepDouble.dualCarrierEquiv V φ.val)
          (degEquiv (V := toGradedObj V) (mul_one g⁻¹) v).val) := by
  have hdualV : (repDoubleToCenter.mapRightDualIso V).hom.f ▷ toGradedObj V ≫
      ε_ (toGradedObj V) (toGradedObj V)ᘁ =
      (μ 𝐄 Vᘁ V).f ≫
        (repDoubleToCenter.map (ε_ V Vᘁ)).f ≫
        (η 𝐄).f := by
    have hevV : (ε_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj V)ᘁ).f =
        ε_ (toGradedObj V) (toGradedObj V)ᘁ :=
      Center.evaluation_f (X := (repDoubleToCenter.obj V).unrev)
    have h0 : ((repDoubleToCenter.mapRightDualIso V).hom ▷ repDoubleToCenter.obj V ≫
          ε_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj V)ᘁ).f =
        (μ 𝐄 Vᘁ V ≫
          repDoubleToCenter.map (ε_ V Vᘁ) ≫
          η 𝐄).f :=
      congrArg Center.Hom.f
        (𝐄.mapRightDualIso_hom_whiskerRight_evaluation V)
    have hL0 : (repDoubleToCenter.mapRightDualIso V).hom.f ▷ toGradedObj V ≫
          ε_ (toGradedObj V) (toGradedObj V)ᘁ =
        ((repDoubleToCenter.mapRightDualIso V).hom ▷ repDoubleToCenter.obj V ≫
          ε_ (repDoubleToCenter.obj V) (repDoubleToCenter.obj V)ᘁ).f := by
      rw [← hevV]; rfl
    exact hL0.trans h0
  rw [hdualV]
  -- Evaluate the composite `η ∘ toGradedMap (ε_ V Vᘁ) ∘ μ` at degree 1.
  change ((η 𝐄).f.app 1).hom.hom
      (((toGradedMap (ε_ V Vᘁ)).app 1).hom.hom
        (((μ 𝐄 Vᘁ V).f.app 1).hom.hom
          (Pi.single g (φ ⊗ₜ[ℂ] v)))) = _
  have hμV : (μ 𝐄 Vᘁ V).f =
      repDoubleToCenterMuF Vᘁ V := lax_mu_f Vᘁ V
  rw [pivotal_eta, hμV]
  congr 1
  exact (toGradedMap_val (ε_ V Vᘁ) 1 _).trans (by
    -- Evaluate `ε_ V Vᘁ` on the pure tensor output of `repDoubleToCenterMuLinear`.
    change (ε_ V Vᘁ).hom (repDoubleToCenterMuLinear Vᘁ V 1 (Pi.single g (φ ⊗ₜ[ℂ] v))).val = _
    rw [repDoubleToCenterMuLinear_single, degEquiv_toGradedObj_val, RepDouble.eval_hom_apply])

/-- **Lemma B.4** (arXiv:1808.05060v3): the monoidal equivalence between `Rep(D^ω G)` and
`Z(Vec_G^{ω⁻¹})` is a pivotal equivalence. The pivotal structure of `Rep(D^ω G)` is the canonical
map `V ⟶ V**` composed with the action of `β⁻¹ = ∑ ω(g, g⁻¹, g)⁻¹ δ_g ē`, which multiplies the
component in `V_g` by `ω⁻¹(g, g⁻¹, g)`; this is the pivotal structure of `Z(Vec_G^{ω⁻¹})`. -/
instance instIsPivotalRepDoubleToCenter :
    (repDoubleToCenter (G := G) (ω := ω)).IsPivotal := by
  refine Functor.IsPivotal.mk' fun V ↦ ?_
  apply Center.Hom.ext
  apply rightHom_ext (X := (repDoubleToCenter.obj Vᘁ).unrev.fst)
    (Y := ((repDoubleToCenter.obj Vᘁ).unrev.fst)ᘁ)
  have hmid : (μ 𝐄 V Vᘁ).f ≫
        (repDoubleToCenter.map ((pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ))).f ≫
        (η 𝐄).f =
      (repDoubleToCenter.obj V).unrev.fst ◁ (repDoubleToCenter.mapRightDualIso V).hom.f ≫
        (pointedPivotalIsoApp (toGradedObj V)).hom ▷ (toGradedObj V)ᘁ ≫
        ε_ (toGradedObj V)ᘁ ((toGradedObj V)ᘁ)ᘁ := by
    have hμV : (μ 𝐄 V Vᘁ).f =
        repDoubleToCenterMuF V Vᘁ := lax_mu_f V Vᘁ
    rw [hμV]
    exact pivotal_eval_pointwise V (repDoubleToCenter.mapRightDualIso V).hom.f
      (η 𝐄).f
      pivotal_eta (pivotal_hB V)
  have hR := (braidedRev_center_pivotal_eval (repDoubleToCenter.mapRightDualIso V).hom).trans
    (by
      -- Unfold underlying `toGradedObj V` in the pivotal isomorphism comparison.
      change (repDoubleToCenter.obj V).unrev.fst ◁ (repDoubleToCenter.mapRightDualIso V).hom.f ≫
          (pivotalIsoApp (toGradedObj V)).hom ▷ (toGradedObj V)ᘁ ≫
          ε_ (toGradedObj V)ᘁ ((toGradedObj V)ᘁ)ᘁ = _
      rw [pivotalIsoApp_hom_eq_pointedPivotalIsoApp (toGradedObj V)])
  exact (pivotal_hL_mor V).trans (hmid.trans hR.symm)

/-! ### Theorem 2.4 and Corollary 2.5

A braided pivotal functor preserves the twist built from the braiding and the pivotal structure,
and a pivotal monoidal functor preserves traces. With Lemmas B.2, B.3 and B.4 this gives the
ribbon equivalence and the invariance of the modular data. -/

/-- **Theorem 2.4** (arXiv:1808.05060v3): `Z(Vec_G^{ω⁻¹})` and `Rep(D^ω G)` are equivalent as
ribbon fusion categories. The braided pivotal equivalence `Eq` of Lemmas B.1 to B.4 sends the
ribbon twist `θ_V` of `Rep(D^ω G)` to the twist of `Eq V` in `Z(Vec_G^{ω⁻¹})` determined by its
braiding and pivotal structure. -/
theorem repDoubleToCenter_preserves_twist (V : RepDouble G ω) :
    repDoubleToCenter.map ((TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app V) =
      ((TauCeti.balancedOfBraidedPivotal (DrinfeldCenter G (invThreeCocycle ω))).twist.hom.app
        (repDoubleToCenter.obj V)) := by
  rw [RepDouble.twist_repDouble_eq_balancedOfBraidedPivotal V]
  exact (Functor.map_balancedOfBraidedPivotal_twist_iff
      (repDoubleToCenter (G := G) (ω := ω)) V).mpr
    (Functor.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom
      (repDoubleToCenter (G := G) (ω := ω)) V)

/-- **Corollary 2.5** (arXiv:1808.05060v3), traces: for `f : V ⟶ V` in `Rep(D^ω G)`, the trace
of `Eq f` is the trace of `f`, transported along the unit comparison `𝟙 ≅ Eq(𝟙)`. -/
theorem repDoubleToCenter_preserves_trace {V : RepDouble G ω} (f : V ⟶ V) :
    TauCeti.trace (repDoubleToCenter.map f) =
      Functor.LaxMonoidal.ε (repDoubleToCenter (G := G) (ω := ω)) ≫
        repDoubleToCenter.map (TauCeti.trace f) ≫
        Functor.OplaxMonoidal.η (repDoubleToCenter (G := G) (ω := ω)) :=
  Functor.trace_map (repDoubleToCenter (G := G) (ω := ω)) f

/-- **Corollary 2.5** (arXiv:1808.05060v3), quantum dimensions: the quantum dimension of `Eq V`
is the quantum dimension of `V`, transported along the unit comparison `𝟙 ≅ Eq(𝟙)`. -/
theorem repDoubleToCenter_preserves_quantumDim (V : RepDouble G ω) :
    TauCeti.quantumDim (repDoubleToCenter.obj V) =
      Functor.LaxMonoidal.ε (repDoubleToCenter (G := G) (ω := ω)) ≫
        repDoubleToCenter.map (TauCeti.quantumDim V) ≫
        Functor.OplaxMonoidal.η (repDoubleToCenter (G := G) (ω := ω)) :=
  Functor.quantumDim_map (repDoubleToCenter (G := G) (ω := ω)) V

/-- **Corollary 2.5** (arXiv:1808.05060v3), Hopf links: the Hopf link
`tr(β_{W,V} ∘ β_{V,W})` of `Eq V` and `Eq W` is that of `V` and `W`, transported along the unit
comparison `𝟙 ≅ Eq(𝟙)`. These are the entries of the `S` matrix, so the modular data of
`Z(Vec_G^{ω⁻¹})` may be computed in `Rep(D^ω G)`. -/
theorem repDoubleToCenter_preserves_hopfLink (V W : RepDouble G ω) :
    hopfLink (repDoubleToCenter.obj V) (repDoubleToCenter.obj W) =
      Functor.LaxMonoidal.ε (repDoubleToCenter (G := G) (ω := ω)) ≫
        repDoubleToCenter.map (hopfLink V W) ≫
        Functor.OplaxMonoidal.η (repDoubleToCenter (G := G) (ω := ω)) := by
  let F := repDoubleToCenter (G := G) (ω := ω)
  rw [hopfLink_def, hopfLink_def]
  have h1 : μ F V W ≫ F.map (β_ V W).hom =
      (β_ (F.obj V) (F.obj W)).hom ≫ μ F W V :=
    Functor.Braided.braided (F := F) V W
  have h2 : μ F W V ≫ F.map (β_ W V).hom =
      (β_ (F.obj W) (F.obj V)).hom ≫ μ F V W :=
    Functor.Braided.braided (F := F) W V
  have hbraid : (β_ (F.obj V) (F.obj W)).hom ≫ (β_ (F.obj W) (F.obj V)).hom =
      μ F V W ≫
        F.map ((β_ V W).hom ≫ (β_ W V).hom) ≫ δ F V W := by
    calc (β_ (F.obj V) (F.obj W)).hom ≫ (β_ (F.obj W) (F.obj V)).hom
        = ((β_ (F.obj V) (F.obj W)).hom ≫ (β_ (F.obj W) (F.obj V)).hom ≫
            μ F V W) ≫ δ F V W := by
            simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      _ = ((β_ (F.obj V) (F.obj W)).hom ≫ μ F W V ≫
            F.map (β_ W V).hom) ≫ δ F V W := by rw [h2]
      _ = ((μ F V W ≫ F.map (β_ V W).hom) ≫
            F.map (β_ W V).hom) ≫ δ F V W := by
            rw [← Category.assoc, h1]
      _ = μ F V W ≫
            F.map ((β_ V W).hom ≫ (β_ W V).hom) ≫ δ F V W := by
            simp only [Functor.map_comp, Category.assoc]
  rw [hbraid]
  have hconj : TauCeti.trace (μ F V W ≫
      F.map ((β_ V W).hom ≫ (β_ W V).hom) ≫ δ F V W) =
      TauCeti.trace (F.map ((β_ V W).hom ≫ (β_ W V).hom)) := by
    rw [TauCeti.trace_comm, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [hconj]
  exact Functor.trace_map F ((β_ V W).hom ≫ (β_ W V).hom)

end MonoidalBraidedPivotal

end Papers.arxiv_1808_05060

