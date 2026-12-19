module

public import Papers.arxiv_1808_05060.PointedSpherical
public import Papers.arxiv_1808_05060.RepTwistedDoubleRibbon
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# The equivalence of categories `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` (Lemmas B.5 and B.1)

Theorem 2.4 of arXiv:1808.05060v3 states that `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` are equivalent
ribbon fusion categories. Appendix B proves it in five steps: a functor
`Eq : Rep(D^ω G) ⥤ Z(Vec_G^{ω⁻¹})` is defined on objects by Lemma B.5 and is shown to be an
equivalence of categories (Lemma B.1) which is monoidal (Lemma B.2), braided (Lemma B.3) and
pivotal (Lemma B.4). This module constructs `Eq` and proves Lemma B.1. The other three lemmas,
Theorem 2.4 and Corollary 2.5 are in `CenterEquivalenceMonoidal.lean`.

## The functor `Eq` (Lemma B.5)

Let `(V, ρ)` be a `D^ω G`-module. The elements `δ_g ē` are orthogonal idempotents with sum `1`,
so `V = ⨁_g V_g` with `V_g = im ρ(δ_g ē)`. This `G`-graded vector space is `toGradedObj V`.
The operator `ρ(δ_{a b a⁻¹} ā)` maps `V_b` isomorphically onto `V_{a b a⁻¹}`
(`conjActionLinear V a b`), with inverse `θ_{a b a⁻¹}(a, a⁻¹)⁻¹ ρ(δ_b \overline{a⁻¹})`.

For a graded vector space `U`, the paper's half braiding `β̄_U : U ⊗ V → V ⊗ U` is the flip
followed by the action of `β_a = ρ(∑_k δ_k ā)` on `V`, for each degree `a` of `U`:
`u ⊗ v ↦ ρ(δ_{a b a⁻¹} ā) v ⊗ u` for `u ∈ U_a` and `v ∈ V_b`
(`halfBraidingOfRepDouble_inv_single`). In Mathlib's convention a half braiding is the family of
isomorphisms `V ⊗ U ≅ U ⊗ V`, so `β̄_U` is the *inverse* of `(halfBraidingOfRepDouble V).β U`, and
`Z(Vec_G^{ω⁻¹})` is modelled by `DrinfeldCenter G (invThreeCocycle ω)`, the center with the
reversed braiding.

The hexagon axiom for `β̄` is where `ω⁻¹` enters. On `u₁ ⊗ u₂ ⊗ v` with `u₁`, `u₂`, `v` of degrees
`g`, `h`, `k`, the three associators of `Vec_G^{ω'}` in the hexagon contribute
`ω'(g, h, k) ω'(g h k (g h)⁻¹, g, h) / ω'(g, h k h⁻¹, h)`, while the multiplication of `D^ω G`
gives `β_g β_h = θ_{g h k (g h)⁻¹}(g, h) β_{g h}` on `V_k`. By Equation (2.1) the two scalars
cancel exactly when `ω' = ω⁻¹` (`hbIso_inv_monoidal`).

On morphisms `Eq` is the identity: a `D^ω G`-linear map commutes with every `ρ(δ_g ē)`, hence is
graded (`toGradedMap`), and commutes with every `ρ(δ_g x̄)`, hence with the half braidings.

## The inverse functor (Lemma B.1)

Let `(V, β̄)` be an object of `Z(Vec_G^{ω⁻¹})`, and write `W_x` for the one-dimensional graded
vector space in degree `x`, with basis vector `1_x`. The paper recovers the action as
`ρ(δ_g x̄) = β̄_{W_x} ∘ P(x⁻¹ g x)`, with `P(h)` the projection onto `V_h`. Precisely,
`ρ(δ_g x̄)` (`centerBasisOp`) is the composite
`V → V_{x⁻¹ g x} ≅ W_x ⊗ V_{x⁻¹ g x} → V_g ⊗ W_x ≅ V_g → V`, whose middle arrow is `β̄_{W_x}`.
The relations of `D^ω G` hold for these operators:

* `∑_g ρ(δ_g ē) = 1` because `β̄` at the unit object `W_e` is trivial (`centerBasisOp_sum_one`);
* `ρ(δ_g x̄) ρ(δ_h ȳ) = δ_{g, x h x⁻¹} θ_g(x, y) ρ(δ_g \overline{xy})` (`centerBasisOp_mul`)
  follows from the hexagon axiom for `β̄` at `W_x ⊗ W_y` and naturality of `β̄` along the
  isomorphism `W_x ⊗ W_y ≅ W_{xy}`, the scalar being the same product of three values of `ω⁻¹`
  as above.

This defines `centerToRepDouble`. The unit and counit of the equivalence are the decomposition
`V ≅ ⨁_g V_g` and the identification of `im ρ(δ_g ē)` inside `⨁_h V_h` with `V_g`.

## Main declarations

* `toGradedObj`, `toGradedMap`: the underlying `G`-graded vector space of a `D^ω G`-module and
  the graded map underlying a module map.
* `halfBraidingOfRepDouble`: the half braiding of Lemma B.5.
* `repDoubleToCenter`: the functor `Eq`, with its additivity and `ℂ`-linearity.
* `centerToRepDouble`: the inverse functor.
* `repDoubleEquivCenter`: the equivalence of categories of Lemma B.1.
* `instAbelianRepDouble`: `Rep(D^ω G)` is abelian, by transfer along the equivalence.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  CategoryTheory.MonoidalCategory.PointedGradedVec
  TauCeti TensorProduct

namespace Papers.arxiv_1808_05060

open scoped Papers.arxiv_1808_05060

section CenterEquivalence

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- The pointed fusion category `Vec_G^{ω⁻¹}`. -/
local notation "𝒞" => PointedGradedVec ℂ G (invThreeCocycle ω)

/-- The simple object `W_x` of `Vec_G^{ω⁻¹}`: the line `ℂ` in degree `x`. -/
local notation "𝒲" => simpleObj (k := ℂ) (ω := invThreeCocycle ω)

/-! ### Transport along equalities of degrees -/

omit [Fintype G] in
/-- In `(Y ⊗ Z)_g = ⨁_x Y_x ⊗ Z_{x⁻¹ g}`, a pure tensor in the summand `b` whose factors were
transported from the summand `a` along `h : a = b` is the original pure tensor in the
summand `a`. -/
theorem degEquiv_tensorObj_single_left
    {Y Z : PointedGradedVec ℂ G (invThreeCocycle ω)} {g a b : G} (h : a = b)
    (y : Y.deg a) (z : Z.deg (a⁻¹ * g)) :
    Pi.single (M := fun x ↦ (Y.deg x : Type) ⊗[ℂ] Z.deg (x⁻¹ * g)) b
      (degEquiv (V := Y) h y ⊗ₜ[ℂ] degEquiv (V := Z) (by rw [h]) z) =
      Pi.single a (y ⊗ₜ[ℂ] z) := by
  subst h; simp [degEquiv_rfl]

omit [Fintype G] [DecidableEq G] in
/-- Transporting the component `v a` of a family `v = (v_h)_h` along `a = b` gives `v b`. -/
private lemma degEquiv_apply_family {V : 𝒞} (v : ∀ h : G, (V.deg h : Type)) {a b : G}
    (e : a = b) : degEquiv (V := V) e (v a) = v b := by
  subst e; rfl

/-- A square whose vertical sides are isomorphisms commutes as soon as the square of the inverse
isomorphisms does. The half braidings below are specified through their inverses, so the
compatibility of a map with half braidings is checked in this form. -/
private lemma comm_of_inv_comm {C : Type*} [Category* C] {X X' Y Y' : C} (e : X ≅ Y)
    (e' : X' ≅ Y') {p : X ⟶ X'} {q : Y ⟶ Y'} (h : q ≫ e'.inv = e.inv ≫ p) :
    p ≫ e'.hom = e.hom ≫ q := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### The `G`-graded vector space underlying a `D^ω G`-module -/

/-- The `G`-graded vector space underlying a `D^ω G`-module `(V, ρ)`: its component in degree
`g` is `V_g = im ρ(δ_g ē)`. It is regarded as an object of `Vec_G^{ω⁻¹}`. -/
abbrev toGradedObj (V : RepDouble G ω) : PointedGradedVec ℂ G (invThreeCocycle ω) :=
  ⟨fun g ↦ FGModuleCat.of ℂ (LinearMap.range (V.proj g))⟩

/-- `ρ(δ_g ē)` is the identity on `V_g`. -/
theorem toGradedObj_proj_eq {V : RepDouble G ω} {g : G} (v : (toGradedObj V).deg g) :
    V.proj g v.val = v.val := by
  rcases v.property with ⟨w, hw⟩
  rw [← hw, RepDouble.proj_proj, ite_eq_left rfl]

/-- `ρ(δ_h ē)` vanishes on `V_g` for `h ≠ g`. -/
theorem toGradedObj_proj_ne {V : RepDouble G ω} {g h : G} (v : (toGradedObj V).deg g)
    (hne : h ≠ g) :
    V.proj h v.val = 0 := by
  rcases v.property with ⟨w, hw⟩
  rw [← hw, RepDouble.proj_proj, ite_eq_right hne]

/-- Transport along an equality of degrees `a = b` does not change a vector of `V_a ⊆ V`. -/
theorem degEquiv_toGradedObj_val {V : RepDouble G ω} {a b : G} (e : a = b)
    (v : (toGradedObj V).deg a) :
    (degEquiv (V := toGradedObj V) e v).val = v.val := by
  subst e; simp [degEquiv_rfl]

/-- The projection `ρ(δ_g ē)`, as a linear map from `V` onto `V_g`. -/
private def toGradedProj (V : RepDouble G ω) (g : G) :
    V.carrier →ₗ[ℂ] ((toGradedObj V).deg g : Type) :=
  (V.proj g).rangeRestrict

/-- The graded map underlying a morphism `f` of `D^ω G`-modules: since `f` commutes with
`ρ(δ_g ē)`, it maps `V_g` to `W_g`. -/
def toGradedMap {V W : RepDouble G ω} (f : V ⟶ W) : toGradedObj V ⟶ toGradedObj W where
  app g := fgHom
    { toFun := fun v ↦ ⟨f.hom v.val, by
        rcases v.property with ⟨x, hx⟩
        exact ⟨f.hom x, by rw [← hx, RepDouble.hom_comm_proj f g]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

/-- `toGradedMap f` acts on `V_g ⊆ V` as `f`. -/
theorem toGradedMap_val {V W : RepDouble G ω} (f : V ⟶ W) (g : G)
    (v : (toGradedObj V).deg g) :
    (((toGradedMap f).app g).hom.hom v).val = f.hom v.val := by rfl

/-! ### The conjugation action `ρ(δ_{a b a⁻¹} ā) : V_b ≃ V_{a b a⁻¹}` -/

/-- The linear map `V_b → V_{a b a⁻¹}`, `v ↦ ρ(δ_{a b a⁻¹} ā) v`. Summed over `b` it is the
operator `β_a = ρ(∑_k δ_k ā)` of Appendix B. -/
def conjActionLinear (V : RepDouble G ω) (a b : G) :
    ((toGradedObj V).deg b : Type) →ₗ[ℂ] ((toGradedObj V).deg (a * b * a⁻¹) : Type) where
  toFun v := ⟨V.action (TwistedDouble.basis (a * b * a⁻¹) a) v.val,
    _, RepDouble.proj_action_basis_same V (a * b * a⁻¹) a v.val⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- `conjActionLinear V a b v` is the vector `ρ(δ_{a b a⁻¹} ā) v` of `V`. -/
@[simp]
theorem conjActionLinear_val (V : RepDouble G ω) (a b : G) (v : (toGradedObj V).deg b) :
    (conjActionLinear V a b v).val = V.action (TwistedDouble.basis (a * b * a⁻¹) a) v.val := by rfl

/-- The inverse of `conjActionLinear V a b`, namely
`w ↦ θ_{a b a⁻¹}(a, a⁻¹)⁻¹ ρ(δ_b \overline{a⁻¹}) w`. -/
private def conjActionInvLinear (V : RepDouble G ω) (a b : G) :
    ((toGradedObj V).deg (a * b * a⁻¹) : Type) →ₗ[ℂ] ((toGradedObj V).deg b : Type) :=
  ((theta ω (a * b * a⁻¹) a a⁻¹)⁻¹ : ℂ) •
    (V.action (TwistedDouble.basis b a⁻¹)).codRestrict (LinearMap.range (V.proj b))
        (fun w ↦ ⟨_, RepDouble.proj_action_basis_same V b a⁻¹ w⟩) ∘ₗ
      (LinearMap.range (V.proj (a * b * a⁻¹))).subtype

private lemma conjActionInvLinear_val (V : RepDouble G ω) (a b : G)
    (w : (toGradedObj V).deg (a * b * a⁻¹)) :
    (conjActionInvLinear V a b w).val =
      ((theta ω (a * b * a⁻¹) a a⁻¹)⁻¹ : ℂ) • V.action (TwistedDouble.basis b a⁻¹) w.val := by
  rfl

/-- `δ_b \overline{a⁻¹} · δ_{a b a⁻¹} ā = θ_{a b a⁻¹}(a, a⁻¹) δ_b ē`, so `conjActionInvLinear`
is a left inverse of `conjActionLinear`. Here `θ_b(a⁻¹, a) = θ_{a b a⁻¹}(a, a⁻¹)` is an instance
of Equation (2.7). -/
private lemma conjActionInv_comp (V : RepDouble G ω) (a b : G) (v : (toGradedObj V).deg b) :
    conjActionInvLinear V a b (conjActionLinear V a b v) = v := by
  have hθ : theta ω b a⁻¹ a = theta ω (a * b * a⁻¹) a a⁻¹ := theta_inv_self_eq_theta_conj ω a b
  apply Subtype.ext
  rw [conjActionInvLinear_val, conjActionLinear_val, ← mul_apply_eq_comp, ← map_mul,
    TwistedDouble.basis_mul_basis, ite_eq_left (by group), map_smul, LinearMap.smul_apply,
    smul_smul, inv_mul_cancel, hθ, inv_mul_cancel₀ (Units.ne_zero _), one_smul,
    ← RepDouble.proj_def]
  exact toGradedObj_proj_eq v

/-- `δ_{a b a⁻¹} ā · δ_b \overline{a⁻¹} = θ_{a b a⁻¹}(a, a⁻¹) δ_{a b a⁻¹} ē`, so
`conjActionInvLinear` is a right inverse of `conjActionLinear`. -/
private lemma conjAction_comp_inv (V : RepDouble G ω) (a b : G)
    (w : (toGradedObj V).deg (a * b * a⁻¹)) :
    conjActionLinear V a b (conjActionInvLinear V a b w) = w := by
  apply Subtype.ext
  rw [conjActionLinear_val, conjActionInvLinear_val, map_smul, ← mul_apply_eq_comp, ← map_mul,
    TwistedDouble.basis_mul_basis, ite_eq_left (by group), map_smul, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel, inv_mul_cancel₀ (Units.ne_zero _), one_smul,
    ← RepDouble.proj_def]
  exact toGradedObj_proj_eq w

/-! ### Evaluating the monoidal structure of `Vec_G^{ω⁻¹}` on pure tensors

The homogeneous component `(U ⊗ V)_g` is `⨁_h U_h ⊗ V_{h⁻¹ g}`, so a morphism out of a tensor
product is determined by its values on the pure tensors `Pi.single h (u ⊗ₜ v)`. The following
lemmas restate the PaperLib formulas for whiskerings and associators in terms of the monoidal
category notation `▷`, `◁`, `α_`, so that they can be used for rewriting. -/

/-- A right whiskering `f ▷ W` in `Vec_G^{ω⁻¹}` sends `v ⊗ w` to `f v ⊗ w`. -/
lemma whiskerRight_app_single {V₁ V₂ : 𝒞} (f : V₁ ⟶ V₂) (W : 𝒞) (g h : G)
    (v : V₁.deg h) (w : W.deg (h⁻¹ * g)) :
    ((f ▷ W).app g).hom.hom (Pi.single h (v ⊗ₜ[ℂ] w)) =
      Pi.single h ((f.app h).hom.hom v ⊗ₜ[ℂ] w) :=
  PointedGradedVec.whiskerRight_single f W g h v w

/-- A left whiskering `V ◁ f` in `Vec_G^{ω⁻¹}` sends `v ⊗ w` to `v ⊗ f w`. -/
lemma whiskerLeft_app_single (V : 𝒞) {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) (g h : G)
    (v : V.deg h) (w : W₁.deg (h⁻¹ * g)) :
    ((V ◁ f).app g).hom.hom (Pi.single h (v ⊗ₜ[ℂ] w)) =
      Pi.single h (v ⊗ₜ[ℂ] (f.app (h⁻¹ * g)).hom.hom w) :=
  PointedGradedVec.whiskerLeft_single V f g h v w

/-- The associator of `Vec_G^{ω⁻¹}` multiplies `(u ⊗ v) ⊗ w`, of degrees `b`, `b⁻¹ a`, `a⁻¹ g`,
by `ω⁻¹(b, b⁻¹ a, a⁻¹ g)`. -/
lemma associator_hom_app_single (U V W : 𝒞) (g a b : G)
    (u : U.deg b) (v : V.deg (b⁻¹ * a)) (w : W.deg (a⁻¹ * g)) :
    ((α_ U V W).hom.app g).hom.hom (Pi.single a (Pi.single b (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)) =
      ((invThreeCocycle ω).ω b (b⁻¹ * a) (a⁻¹ * g) : ℂ) •
        Pi.single b (u ⊗ₜ[ℂ] Pi.single (b⁻¹ * a)
          (v ⊗ₜ[ℂ] degEquiv (V := W) (inv_mul_cancel_step a b g).symm w)) :=
  (LinearMap.congr_fun (associator_hom_app U V W g) _).trans
    (assocHomLinear_single U V W g a b u v w)

/-- The inverse associator of `Vec_G^{ω⁻¹}` multiplies `u ⊗ (v ⊗ w)`, of degrees `b`, `c`,
`c⁻¹ b⁻¹ g`, by `ω⁻¹(b, c, c⁻¹ b⁻¹ g)⁻¹`. -/
lemma associator_inv_app_single (U V W : 𝒞) (g b c : G)
    (u : U.deg b) (v : V.deg c) (w : W.deg (c⁻¹ * (b⁻¹ * g))) :
    ((α_ U V W).inv.app g).hom.hom (Pi.single b (u ⊗ₜ[ℂ] Pi.single c (v ⊗ₜ[ℂ] w))) =
      (((invThreeCocycle ω).ω b c (c⁻¹ * (b⁻¹ * g)))⁻¹ : ℂ) •
        Pi.single (b * c) (Pi.single b (u ⊗ₜ[ℂ] degEquiv (V := V) (inv_mul_cancel_left b c).symm v)
          ⊗ₜ[ℂ] degEquiv (V := W) (mul_inv_step b c g).symm w) :=
  (LinearMap.congr_fun (associator_inv_app U V W g) _).trans
    (assocInvLinear_single U V W g b c u v w)

/-! ### Lemma B.5: the half braiding of a `D^ω G`-module -/

/-- The paper's half braiding `β̄_U : U ⊗ V → V ⊗ U` in degree `g`: on the summand
`U_a ⊗ V_{a⁻¹ g}` it is `u ⊗ v ↦ ρ(δ_{g a⁻¹} ā) v ⊗ u`, with values in the summand
`V_{g a⁻¹} ⊗ U_a`. -/
private def hbInvLinear (V : RepDouble G ω) (U : 𝒞) (g : G) :
    ((PointedGradedVec.tensorObj U (toGradedObj V)).deg g : Type) →ₗ[ℂ]
      ((PointedGradedVec.tensorObj (toGradedObj V) U).deg g : Type) :=
  ∑ a : G,
    (LinearMap.single ℂ
      (fun b ↦ ((toGradedObj V).deg b : Type) ⊗[ℂ] U.deg (b⁻¹ * g)) (g * a⁻¹)).comp
      ((TensorProduct.comm ℂ (U.deg ((g * a⁻¹)⁻¹ * g))
          ((toGradedObj V).deg (g * a⁻¹))).toLinearMap.comp
        ((TensorProduct.map
            (degEquiv (V := U) (show a = (g * a⁻¹)⁻¹ * g by group)).toLinearMap
            ((degEquiv (V := toGradedObj V)
                (show a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹ by group)).toLinearMap.comp
              (conjActionLinear V a (a⁻¹ * g)))).comp
          (LinearMap.proj (R := ℂ)
            (φ := fun a' ↦ (U.deg a' : Type) ⊗[ℂ] (toGradedObj V).deg (a'⁻¹ * g)) a)))

private lemma hbInvLinear_single (V : RepDouble G ω) (U : 𝒞) (g a : G)
    (u : U.deg a) (v : (toGradedObj V).deg (a⁻¹ * g)) :
    hbInvLinear V U g (Pi.single a (u ⊗ₜ[ℂ] v)) =
      Pi.single (g * a⁻¹)
        (degEquiv (V := toGradedObj V) (show a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹ by group)
            (conjActionLinear V a (a⁻¹ * g) v) ⊗ₜ[ℂ]
          degEquiv (V := U) (show a = (g * a⁻¹)⁻¹ * g by group) u) := by
  unfold hbInvLinear
  rw [LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp [Pi.single_eq_same]
  · intro a' _ ha'; simp [Pi.single_eq_of_ne ha']
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The inverse of `hbInvLinear`: on the summand `V_b ⊗ U_{b⁻¹ g}` it is
`v ⊗ u ↦ u ⊗ ρ(δ_{a b a⁻¹} ā)⁻¹ v` with `a = b⁻¹ g` the degree of `u`. -/
private def hbHomLinear (V : RepDouble G ω) (U : 𝒞) (g : G) :
    ((PointedGradedVec.tensorObj (toGradedObj V) U).deg g : Type) →ₗ[ℂ]
      ((PointedGradedVec.tensorObj U (toGradedObj V)).deg g : Type) :=
  ∑ b : G,
    (LinearMap.single ℂ
      (fun a ↦ (U.deg a : Type) ⊗[ℂ] (toGradedObj V).deg (a⁻¹ * g)) (b⁻¹ * g)).comp
      ((TensorProduct.comm ℂ ((toGradedObj V).deg ((b⁻¹ * g)⁻¹ * g))
          (U.deg (b⁻¹ * g))).toLinearMap.comp
        ((TensorProduct.map
            ((conjActionInvLinear V (b⁻¹ * g) ((b⁻¹ * g)⁻¹ * g)).comp
              (degEquiv (V := toGradedObj V)
                (show b = (b⁻¹ * g) * ((b⁻¹ * g)⁻¹ * g) * (b⁻¹ * g)⁻¹ by group)).toLinearMap)
            LinearMap.id).comp
          (LinearMap.proj (R := ℂ)
            (φ := fun b' ↦ ((toGradedObj V).deg b' : Type) ⊗[ℂ] U.deg (b'⁻¹ * g)) b)))

private lemma hbHomLinear_single (V : RepDouble G ω) (U : 𝒞) (g b : G)
    (v : (toGradedObj V).deg b) (u : U.deg (b⁻¹ * g)) :
    hbHomLinear V U g (Pi.single b (v ⊗ₜ[ℂ] u)) =
      Pi.single (b⁻¹ * g)
        (u ⊗ₜ[ℂ] conjActionInvLinear V (b⁻¹ * g) ((b⁻¹ * g)⁻¹ * g)
          (degEquiv (V := toGradedObj V)
            (show b = (b⁻¹ * g) * ((b⁻¹ * g)⁻¹ * g) * (b⁻¹ * g)⁻¹ by group) v)) := by
  unfold hbHomLinear
  rw [LinearMap.sum_apply, Finset.sum_eq_single b]
  · simp [Pi.single_eq_same]
  · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `conjActionInv_comp` when the group elements indexing the two maps agree only
propositionally. -/
private lemma conjActionInv_comp_cast (V : RepDouble G ω) {a a' b b' : G} (ha : a = a')
    (hb : b = b') (e : a * b * a⁻¹ = a' * b' * a'⁻¹) (v : (toGradedObj V).deg b) :
    conjActionInvLinear V a' b' (degEquiv (V := toGradedObj V) e (conjActionLinear V a b v)) =
      degEquiv (V := toGradedObj V) hb v := by
  subst ha hb
  simpa only [degEquiv_rfl, LinearEquiv.refl_apply] using conjActionInv_comp V a b v

/-- The isomorphism `V ⊗ U ≅ U ⊗ V` in `Vec_G^{ω⁻¹}` whose inverse is the paper's half braiding
`β̄_U`. -/
private def hbIso (V : RepDouble G ω) (U : 𝒞) : toGradedObj V ⊗ U ≅ U ⊗ toGradedObj V where
  hom := ⟨fun g ↦ fgHom (hbHomLinear V U g)⟩
  inv := ⟨fun g ↦ fgHom (hbInvLinear V U g)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun b v u ↦ by
    simp only [comp_app, FGModuleCat.hom_hom_comp, fgHom_hom_hom, id_app, FGModuleCat.hom_hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    rw [hbHomLinear_single, hbInvLinear_single]
    have hgb : g * (b⁻¹ * g)⁻¹ = b := by group
    refine (degEquiv_tensorObj_single_left (Y := toGradedObj V) (Z := U) hgb _ _).symm.trans ?_
    rw [conjAction_comp_inv, degEquiv_apply_degEquiv, degEquiv_apply_degEquiv, degEquiv_rfl,
      LinearEquiv.refl_apply, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply]
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ by
    simp only [comp_app, FGModuleCat.hom_hom_comp, fgHom_hom_hom, id_app, FGModuleCat.hom_hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    rw [hbInvLinear_single, hbHomLinear_single]
    have hga : (g * a⁻¹)⁻¹ * g = a := by group
    refine (degEquiv_tensorObj_single_left (Y := U) (Z := toGradedObj V) hga _ _).symm.trans ?_
    rw [degEquiv_apply_degEquiv, degEquiv_apply_degEquiv,
      conjActionInv_comp_cast V hga.symm (by rw [hga]), degEquiv_apply_degEquiv, degEquiv_rfl,
      degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply]

private lemma hbIso_inv_app_single (V : RepDouble G ω) (U : 𝒞) (g a : G)
    (u : U.deg a) (v : (toGradedObj V).deg (a⁻¹ * g)) :
    ((hbIso V U).inv.app g).hom.hom (Pi.single a (u ⊗ₜ[ℂ] v)) =
      Pi.single (g * a⁻¹)
        (degEquiv (V := toGradedObj V) (show a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹ by group)
            (conjActionLinear V a (a⁻¹ * g) v) ⊗ₜ[ℂ]
          degEquiv (V := U) (show a = (g * a⁻¹)⁻¹ * g by group) u) :=
  hbInvLinear_single V U g a u v

/-- The hexagon axiom for the half braiding `β̄`, in the form
`β̄_{U ⊗ U'} = α ∘ (β̄_U ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ β̄_{U'}) ∘ α`.

On `u₁ ⊗ u₂ ⊗ v` of degrees `b`, `b⁻¹ a`, `a⁻¹ g` the right-hand side is the product of three
values of `ω⁻¹` times `ρ(δ_{g a⁻¹} b̄) ρ(δ_{..} \overline{b⁻¹ a}) v ⊗ u₁ ⊗ u₂`, and
`δ_{g a⁻¹} b̄ · δ_{..} \overline{b⁻¹ a} = θ_{g a⁻¹}(b, b⁻¹ a) δ_{g a⁻¹} ā`. The four scalars
cancel by the definition of `θ`, Equation (2.1): this is the reason for the cocycle `ω⁻¹`. -/
private lemma hbIso_inv_monoidal (V : RepDouble G ω) (U U' : 𝒞) :
    (hbIso V (U ⊗ U')).inv =
      (α_ U U' (toGradedObj V)).hom ≫ U ◁ (hbIso V U').inv ≫ (α_ U (toGradedObj V) U').inv ≫
        (hbIso V U).inv ▷ U' ≫ (α_ (toGradedObj V) U U').hom := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b u₁ u₂ v ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [hbIso_inv_app_single, associator_hom_app_single, map_smul, map_smul, map_smul, map_smul,
    whiskerLeft_app_single, hbIso_inv_app_single, associator_inv_app_single, map_smul, map_smul,
    whiskerRight_app_single, hbIso_inv_app_single, associator_hom_app_single, smul_smul,
    smul_smul, ← Pi.single_smul, TensorProduct.smul_tmul']
  have hdeg : b * (b⁻¹ * g * (b⁻¹ * a)⁻¹) * b⁻¹ = g * a⁻¹ := by group
  refine (degEquiv_tensorObj_single_left (Y := toGradedObj V) (Z := U ⊗ U')
    hdeg.symm _ _).symm.trans ?_
  congr 1
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) (Subtype.ext ?_) ?_
  · -- The component in `V`: compose the two actions and cancel the scalars.
    rw [Submodule.coe_smul_of_tower, degEquiv_toGradedObj_val, degEquiv_toGradedObj_val,
      degEquiv_toGradedObj_val, conjActionLinear_val, conjActionLinear_val,
      degEquiv_toGradedObj_val, degEquiv_toGradedObj_val, conjActionLinear_val,
      degEquiv_toGradedObj_val, ← mul_apply_eq_comp, ← map_mul, TwistedDouble.basis_mul_basis,
      ite_eq_left (by group), map_smul, LinearMap.smul_apply, smul_smul]
    have ha1 : b * (b⁻¹ * a) = a := by group
    have ha2 : b * (b⁻¹ * (b * (b⁻¹ * g * (b⁻¹ * a)⁻¹))) * b⁻¹ = g * a⁻¹ := by group
    have ha3 : a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹ := by group
    rw [ha1, ha2, ha3]
    -- It remains to see that the scalars cancel:
    -- `ω⁻¹(b, b⁻¹ a, a⁻¹ g) ω⁻¹(g a⁻¹, b, b⁻¹ a) θ_{g a⁻¹}(b, b⁻¹ a) = ω⁻¹(b, b⁻¹ g a⁻¹ b, b⁻¹ a)`.
    refine (one_smul ℂ _).symm.trans ?_
    congr 1
    norm_cast
    rw [eq_comm, Units.val_eq_one]
    -- Reduce the words in `G` to normal form, then apply the identity.
    simpa only [invThreeCocycle_ω, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
      mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one]
      using halfBraiding_tensor_scalar ω g a b
  · -- The component in `U ⊗ U'`: only transports along equalities of degrees.
    rw [degEquiv_tensorObj_single (Y := U) (Z := U'), degEquiv_tensorObj_single (Y := U) (Z := U')]
    have hb : b = (b * (b⁻¹ * g * (b⁻¹ * a)⁻¹) * b⁻¹)⁻¹ * (b * (b⁻¹ * g * (b⁻¹ * a)⁻¹)) := by
      group
    refine (degEquiv_tensorObj_single_left (Y := U) (Z := U') hb _ _).symm.trans ?_
    simp only [degEquiv_apply_degEquiv]

/-- Naturality of the half braiding `β̄_U` in `U`. -/
private lemma hbIso_inv_naturality (V : RepDouble G ω) {U U' : 𝒞} (f : U ⟶ U') :
    f ▷ toGradedObj V ≫ (hbIso V U').inv = (hbIso V U).inv ≫ toGradedObj V ◁ f := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_app_single, hbIso_inv_app_single, hbIso_inv_app_single,
    whiskerLeft_app_single, degEquiv_naturality]

/-- **Lemma B.5** (arXiv:1808.05060v3): for a `D^ω G`-module `(V, ρ)`, the maps
`β̄_U : U ⊗ V → V ⊗ U`, `u ⊗ v ↦ ρ(∑_k δ_k ā) v ⊗ u` for `u` of degree `a`, define a half braiding
on the underlying `G`-graded vector space of `V` in `Vec_G^{ω⁻¹}`.

The component `(halfBraidingOfRepDouble V).β U : V ⊗ U ≅ U ⊗ V` is the inverse of `β̄_U`; see
`halfBraidingOfRepDouble_inv_single`. -/
def halfBraidingOfRepDouble (V : RepDouble G ω) : HalfBraiding (toGradedObj V) where
  β U := hbIso V U
  monoidal U U' := by
    rw [← cancel_epi (hbIso V (U ⊗ U')).inv, Iso.inv_hom_id, hbIso_inv_monoidal]
    simp
  naturality {U U'} f :=
    comm_of_inv_comm (hbIso V U) (hbIso V U') (hbIso_inv_naturality V f)

/-- The half braiding `β̄_U : U ⊗ V → V ⊗ U` of Lemma B.5 on pure tensors: for `u ∈ U_a` and
`v ∈ V_{a⁻¹ g}`, `β̄_U (u ⊗ v) = ρ(δ_{g a⁻¹} ā) v ⊗ u` in `V_{g a⁻¹} ⊗ U_a`. -/
theorem halfBraidingOfRepDouble_inv_single (V : RepDouble G ω)
    (U : PointedGradedVec ℂ G (invThreeCocycle ω)) (g a : G)
    (u : U.deg a) (v : (toGradedObj V).deg (a⁻¹ * g)) :
    (((halfBraidingOfRepDouble V).β U).inv.app g).hom.hom (Pi.single a (u ⊗ₜ[ℂ] v)) =
      Pi.single (g * a⁻¹)
        (degEquiv (V := toGradedObj V) (show a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹ by group)
            (conjActionLinear V a (a⁻¹ * g) v) ⊗ₜ[ℂ]
          degEquiv (V := U) (show a = (g * a⁻¹)⁻¹ * g by group) u) :=
  hbInvLinear_single V U g a u v

/-- A morphism `f` of `D^ω G`-modules commutes with the half braidings `β̄_U`, because it commutes
with the action of every `δ_g ā`. -/
private lemma toGradedMap_comm_hbIso_inv {V W : RepDouble G ω} (f : V ⟶ W) (U : 𝒞) :
    U ◁ toGradedMap f ≫ (hbIso W U).inv = (hbIso V U).inv ≫ toGradedMap f ▷ U := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_app_single, hbIso_inv_app_single, hbIso_inv_app_single,
    whiskerRight_app_single]
  congr 2
  apply Subtype.ext
  rw [degEquiv_toGradedObj_val, conjActionLinear_val, toGradedMap_val, toGradedMap_val,
    degEquiv_toGradedObj_val, conjActionLinear_val]
  exact (RepDouble.hom_comm_apply f _ v.val).symm

/-- The functor `Eq : Rep(D^ω G) ⥤ Z(Vec_G^{ω⁻¹})` of Appendix B. It sends a `D^ω G`-module
`(V, ρ)` to its underlying `G`-graded vector space with the half braiding of Lemma B.5, and is
the identity on the underlying linear maps of morphisms. -/
@[expose]
def repDoubleToCenter : RepDouble G ω ⥤ DrinfeldCenter G (invThreeCocycle ω) where
  obj V := BraidedRev.of ⟨toGradedObj V, halfBraidingOfRepDouble V⟩
  map {V W} f :=
    { f := toGradedMap f
      comm := fun U ↦ by
        exact comm_of_inv_comm (hbIso V U) (hbIso W U) (toGradedMap_comm_hbIso_inv f U) }
  map_id V := Center.Hom.ext <| hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    Subtype.ext <| toGradedMap_val (𝟙 V) g v
  map_comp f g := Center.Hom.ext <| hom_ext fun k ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    Subtype.ext <|
      (toGradedMap_val (f ≫ g) k v).trans
        ((congrArg g.hom (toGradedMap_val f k v).symm).trans (toGradedMap_val g k _).symm)

/-- The functor `Eq` is additive. -/
instance instAdditiveRepDoubleToCenter :
    (repDoubleToCenter (G := G) (ω := ω)).Additive where
  map_add {_ _ f g} :=
    Center.Hom.ext <| hom_ext fun k ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <|
      (toGradedMap_val (f + g) k v).trans
        (congrArg₂ (· + ·) (toGradedMap_val f k v).symm (toGradedMap_val g k v).symm)

/-- The functor `Eq` is `ℂ`-linear. -/
instance instLinearRepDoubleToCenter :
    (repDoubleToCenter (G := G) (ω := ω)).Linear ℂ where
  map_smul {_ _} f c :=
    Center.Hom.ext <| hom_ext fun k ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <|
      (toGradedMap_val (c • f) k v).trans (congrArg (c • ·) (toGradedMap_val f k v).symm)

/-! ### Morphisms out of the simple objects `W_x` of `Vec_G^{ω⁻¹}`

The inverse functor probes a half braiding with the simple objects `W_x`. Two families of
morphisms are needed: the morphism `W_a ⟶ U` picking out a vector `u ∈ U_a`, and the
isomorphism `W_x ⊗ W_y ⟶ W_{xy}`. -/

/-- The morphism `W_a ⟶ U` sending the basis vector `1_a` to `u ∈ U_a`. -/
private def simpleObjMap {U : 𝒞} (a : G) (u : U.deg a) : 𝒲 a ⟶ U where
  app g := if hg : g = a then
      (eqToIso (congrArg (𝒲 a).deg hg)).hom ≫
        fgHom ((LinearMap.toSpanSingleton ℂ (U.deg a) u).comp
          (simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) a).toLinearMap) ≫
        (eqToIso (congrArg U.deg hg.symm)).hom
    else 0

omit [Fintype G] in
private lemma simpleObjMap_app_self {U : 𝒞} (a : G) (u : U.deg a) :
    ((simpleObjMap a u).app a).hom.hom (simpleObjUnit a) = u := by
  simp only [simpleObjMap, ↓reduceDIte, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id, fgHom_hom_hom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toSpanSingleton_apply]
  rw [simpleObjDegSelfEquiv_unit, one_smul]

omit [Fintype G] in
private lemma simpleObjMap_app_degEquiv {U : 𝒞} (a : G) (u : U.deg a) {b : G} (e : a = b) :
    ((simpleObjMap a u).app b).hom.hom (degEquiv (V := 𝒲 a) e (simpleObjUnit a)) =
      degEquiv (V := U) e u := by
  subst e
  simpa only [degEquiv_rfl, LinearEquiv.refl_apply] using simpleObjMap_app_self a u

/-- The morphism `W_x ⊗ W_y ⟶ W_{xy}` sending `1_x ⊗ 1_y` to `1_{xy}`. -/
private def simpleObjMulHom (x y : G) : 𝒲 x ⊗ 𝒲 y ⟶ 𝒲 (x * y) where
  app g := if hg : g = x * y then
      (eqToIso (congrArg (PointedGradedVec.tensorObj (𝒲 x) (𝒲 y)).deg hg)).hom ≫
        fgHom (((simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω)
            (x * y)).symm.toLinearMap.comp
          ((TensorProduct.lid ℂ ℂ).toLinearMap.comp
            (TensorProduct.congr (simpleObjDegSelfEquiv x)
              ((degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y)).trans
                (simpleObjDegSelfEquiv y))).toLinearMap)).comp
          (LinearMap.proj (R := ℂ)
            (φ := fun z ↦ ((𝒲 x).deg z : Type) ⊗[ℂ] (𝒲 y).deg (z⁻¹ * (x * y))) x)) ≫
        (eqToIso (congrArg (𝒲 (x * y)).deg hg.symm)).hom
    else 0

private lemma simpleObjMulHom_app_self (x y : G) :
    ((simpleObjMulHom (ω := ω) x y).app (x * y)).hom.hom
      (Pi.single x (simpleObjUnit x ⊗ₜ[ℂ]
        degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y).symm (simpleObjUnit y))) =
      simpleObjUnit (x * y) := by
  -- Unfold `simpleObjMulHom` in degree `x * y`, where the `dite` takes its first branch.
  change ((if hg : x * y = x * y then
      (eqToIso (congrArg (𝒲 x ⊗ 𝒲 y).deg hg)).hom ≫
      fgHom
        (((simpleObjDegSelfEquiv (x * y)).symm.toLinearMap.comp
          ((TensorProduct.lid ℂ ℂ).toLinearMap.comp
            (TensorProduct.congr (simpleObjDegSelfEquiv x)
              ((degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y)).trans
                (simpleObjDegSelfEquiv y))).toLinearMap)).comp
          (LinearMap.proj (R := ℂ)
            (φ := fun z ↦ ((𝒲 x).deg z : Type) ⊗[ℂ] (𝒲 y).deg (z⁻¹ * (x * y))) x)) ≫
      (eqToIso (congrArg (𝒲 (x * y)).deg hg.symm)).hom
    else 0).hom.hom _) = _
  rw [dite_eq_left rfl, eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_hom, Category.id_comp,
    Category.comp_id, fgHom_hom_hom]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, simpleObjUnit_def]
  congr 1
  have hproj : (LinearMap.proj (R := ℂ)
      (φ := fun z ↦ ((𝒲 x).deg z : Type) ⊗[ℂ] (𝒲 y).deg (z⁻¹ * (x * y))) x)
      (Pi.single x ((simpleObjDegSelfEquiv x).symm 1 ⊗ₜ[ℂ]
        degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y).symm ((simpleObjDegSelfEquiv y).symm 1))) =
      (simpleObjDegSelfEquiv x).symm 1 ⊗ₜ[ℂ]
        degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y).symm ((simpleObjDegSelfEquiv y).symm 1) :=
    Pi.single_eq_same x _
  rw [hproj, TensorProduct.congr_tmul, LinearEquiv.trans_apply, degEquiv_apply_degEquiv,
    degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]

/-- `simpleObjMulHom_app_self` with the degrees given up to propositional equality. -/
private lemma simpleObjMulHom_app_single (x y : G) {d x' : G} (hd : d = x * y) (e₁ : x = x')
    (e₂ : y = x'⁻¹ * d) :
    ((simpleObjMulHom (ω := ω) x y).app d).hom.hom
      (Pi.single x' (degEquiv (V := 𝒲 x) e₁ (simpleObjUnit x) ⊗ₜ[ℂ]
        degEquiv (V := 𝒲 y) e₂ (simpleObjUnit y))) =
      degEquiv (V := 𝒲 (x * y)) hd.symm (simpleObjUnit (x * y)) := by
  subst hd e₁
  simpa only [degEquiv_rfl, LinearEquiv.refl_apply] using simpleObjMulHom_app_self (ω := ω) x y

omit [Fintype G] in
private lemma simpleObjDegSelfEquiv_degEquiv {x a : G} (e₁ : x = a) (e₂ : a = x) :
    simpleObjDegSelfEquiv (k := ℂ) (ω := invThreeCocycle ω) x
      (degEquiv (V := 𝒲 x) e₂ (degEquiv (V := 𝒲 x) e₁ (simpleObjUnit x))) = 1 := by
  subst e₁
  rw [degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply]
  exact simpleObjDegSelfEquiv_unit x

omit [Fintype G] in
/-- In `(Y ⊗ W_x)_d`, the vector `a` can be recovered from `a ⊗ 1_x`. -/
private lemma single_tmul_simpleObjUnit_cancel {Y : 𝒞} {g x d : G} (e : x = g⁻¹ * d)
    {a b : Y.deg g}
    (h : Pi.single (M := fun k ↦ (Y.deg k : Type) ⊗[ℂ] (𝒲 x).deg (k⁻¹ * d)) g
        (a ⊗ₜ[ℂ] degEquiv (V := 𝒲 x) e (simpleObjUnit x)) =
      Pi.single g (b ⊗ₜ[ℂ] degEquiv (V := 𝒲 x) e (simpleObjUnit x))) : a = b := by
  have h' := congrArg (fun f ↦ (TensorProduct.rid ℂ (Y.deg g))
    (TensorProduct.congr (LinearEquiv.refl ℂ (Y.deg g))
      ((degEquiv (V := 𝒲 x) e.symm).trans (simpleObjDegSelfEquiv x)) (f g))) h
  simp only [Pi.single_eq_same, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.trans_apply, TensorProduct.rid_tmul] at h'
  rwa [simpleObjDegSelfEquiv_degEquiv, one_smul, one_smul] at h'

/-! ### Lemma B.1: the `D^ω G`-action on an object of `Z(Vec_G^{ω⁻¹})` -/

/-- The operator `ρ(δ_g x̄)` on `⨁_h Y_h`, for an object `(Y, β̄)` of `Z(Vec_G^{ω⁻¹})`. It is
the composite
`⨁_h Y_h → Y_{x⁻¹ g x} ≅ (W_x ⊗ Y)_{g x} → (Y ⊗ W_x)_{g x} → Y_g ⊗ (W_x)_x ≅ Y_g → ⨁_h Y_h`
whose middle arrow is the half braiding `β̄_{W_x}`. This is the formula
`ρ(δ_g x̄) = β̄_x ∘ P(x⁻¹ g x)` in the proof of Lemma B.1. -/
private def centerBasisOp (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x : G) :
    (∀ h : G, (Y.unrev.fst.deg h : Type)) →ₗ[ℂ] (∀ h : G, (Y.unrev.fst.deg h : Type)) :=
  (LinearMap.single ℂ (fun h : G ↦ (Y.unrev.fst.deg h : Type)) g).comp <|
    ((TensorProduct.rid ℂ (Y.unrev.fst.deg g)).toLinearMap.comp <|
      (TensorProduct.congr (LinearEquiv.refl ℂ (Y.unrev.fst.deg g))
        ((degEquiv (V := 𝒲 x) (inv_mul_cancel_left g x)).trans
          (simpleObjDegSelfEquiv x))).toLinearMap.comp <|
      (LinearMap.proj (R := ℂ)
        (φ := fun h ↦ (Y.unrev.fst.deg h : Type) ⊗[ℂ] (𝒲 x).deg (h⁻¹ * (g * x))) g).comp <|
      (((Y.unrev.snd.β (𝒲 x)).inv.app (g * x)).hom.hom.comp <|
        (LinearMap.single ℂ
          (fun h ↦ ((𝒲 x).deg h : Type) ⊗[ℂ] Y.unrev.fst.deg (h⁻¹ * (g * x))) x).comp <|
        ((TensorProduct.mk ℂ ((𝒲 x).deg x) (Y.unrev.fst.deg (x⁻¹ * (g * x))))
          (simpleObjUnit x)).comp <|
        (degEquiv (V := Y.unrev.fst) (show x⁻¹ * g * x = x⁻¹ * (g * x) by group)).toLinearMap.comp
          (LinearMap.proj (R := ℂ) (φ := fun h : G ↦ (Y.unrev.fst.deg h : Type)) (x⁻¹ * g * x))))

private lemma centerBasisOp_apply_eval (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x : G)
    (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) :
    centerBasisOp Y g x v =
      Pi.single g ((TensorProduct.rid ℂ (Y.unrev.fst.deg g))
        (TensorProduct.congr (LinearEquiv.refl ℂ (Y.unrev.fst.deg g))
          ((degEquiv (V := 𝒲 x) (inv_mul_cancel_left g x)).trans (simpleObjDegSelfEquiv x))
          ((((Y.unrev.snd.β (𝒲 x)).inv.app (g * x)).hom.hom
            (Pi.single x (simpleObjUnit x ⊗ₜ[ℂ]
              degEquiv (V := Y.unrev.fst) (show x⁻¹ * g * x = x⁻¹ * (g * x) by group)
                (v (x⁻¹ * g * x))))) g))) := rfl

/-- `ρ(δ_g x̄) v` is concentrated in degree `g`. -/
private lemma centerBasisOp_apply_of_ne (Y : DrinfeldCenter G (invThreeCocycle ω)) {g k : G}
    (x : G) (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) (hk : k ≠ g) :
    centerBasisOp Y g x v k = 0 := by
  rw [centerBasisOp_apply_eval, Pi.single_eq_of_ne hk]

/-- `ρ(δ_g x̄) v` only depends on the component of `v` in degree `x⁻¹ g x`. -/
private lemma centerBasisOp_eq_zero (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x : G)
    (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) (hv : v (x⁻¹ * g * x) = 0) :
    centerBasisOp Y g x v = 0 := by
  rw [centerBasisOp_apply_eval, hv, map_zero, TensorProduct.tmul_zero, Pi.single_zero, map_zero,
    Pi.zero_apply, map_zero, map_zero, Pi.single_zero]

/-- The half braiding at a simple object in terms of the action:
`β̄_{W_x} (1_x ⊗ v) = ρ(δ_g x̄) v ⊗ 1_x` for `v ∈ Y_{x⁻¹ g x}`. -/
private lemma hbInv_simpleObj_eq_single (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x : G)
    (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) :
    (((Y.unrev.snd.β (𝒲 x)).inv.app (g * x)).hom.hom
      (Pi.single x (simpleObjUnit x ⊗ₜ[ℂ]
        degEquiv (V := Y.unrev.fst) (show x⁻¹ * g * x = x⁻¹ * (g * x) by group)
          (v (x⁻¹ * g * x))))) =
      Pi.single g (centerBasisOp Y g x v g ⊗ₜ[ℂ]
        degEquiv (V := 𝒲 x) (inv_mul_cancel_left g x).symm (simpleObjUnit x)) := by
  funext h
  by_cases hh : h = g
  · -- In degree `g`, every vector of `Y_g ⊗ (W_x)_x` has the form `a ⊗ 1_x`.
    subst hh
    rw [Pi.single_eq_same, centerBasisOp_apply_eval, Pi.single_eq_same]
    generalize ((Y.unrev.snd.β (𝒲 x)).inv.app (h * x)).hom.hom _ h = t
    refine TensorProduct.inductionOn t (fun y u ↦ ?_) (fun a b ha hb ↦ ?_)
    · simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
        TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      rw [← map_smul, ← simpleObjDegSelfEquiv_symm_apply, LinearEquiv.symm_apply_apply,
        degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply]
    · simp only [map_add, TensorProduct.add_tmul]
      rw [← ha, ← hb]
  · -- The other components `Y_h ⊗ (W_x)_{h⁻¹ g x}` vanish.
    rw [Pi.single_eq_of_ne hh]
    have hne : h⁻¹ * (g * x) ≠ x := fun heq ↦ hh (by
      have := congrArg (fun u ↦ h * u * x⁻¹) heq
      simpa [mul_assoc] using this.symm)
    have : Subsingleton ((𝒲 x).deg (h⁻¹ * (g * x))) := subsingleton_simpleObj_deg_ne hne
    generalize ((Y.unrev.snd.β (𝒲 x)).inv.app (g * x)).hom.hom _ h = t
    exact TensorProduct.inductionOn (motive := fun t ↦ t = 0) t
      (fun _ u ↦ by rw [Subsingleton.elim u 0, TensorProduct.tmul_zero])
      (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])

/-- `hbInv_simpleObj_eq_single` with all degrees given up to propositional equality: this is
the form in which the half braiding at `W_x` occurs inside composites of morphisms. -/
private lemma hbInv_simpleObj_single (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x : G)
    (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) {d x' a : G} (hd : d = g * x) (e₁ : x = x')
    (u : (𝒲 x).deg x') (hu : u = degEquiv (V := 𝒲 x) e₁ (simpleObjUnit x))
    (e₂ : a = x'⁻¹ * d) (w : Y.unrev.fst.deg (x'⁻¹ * d))
    (hw : w = degEquiv (V := Y.unrev.fst) e₂ (v a)) (e₃ : x = g⁻¹ * d) :
    ((Y.unrev.snd.β (𝒲 x)).inv.app d).hom.hom (Pi.single x' (u ⊗ₜ[ℂ] w)) =
      Pi.single g (centerBasisOp Y g x v g ⊗ₜ[ℂ] degEquiv (V := 𝒲 x) e₃ (simpleObjUnit x)) := by
  subst hd e₁ e₂ hu hw
  simpa only [degEquiv_rfl, LinearEquiv.refl_apply, degEquiv_apply_family] using
    hbInv_simpleObj_eq_single Y g x v

/-- The half braiding of an object of the center is determined by the action: for `u ∈ U_a` and
`v ∈ Y_{a⁻¹ g}`, `β̄_U (u ⊗ v) = ρ(δ_{g a⁻¹} ā) v ⊗ u`. This follows from the case `U = W_a` by
naturality along the morphism `W_a ⟶ U`, `1_a ↦ u`. -/
private lemma center_hbInv_single (Y : DrinfeldCenter G (invThreeCocycle ω)) (U : 𝒞) (g a : G)
    (u : U.deg a) (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) :
    ((Y.unrev.snd.β U).inv.app g).hom.hom (Pi.single a (u ⊗ₜ[ℂ] v (a⁻¹ * g))) =
      Pi.single (g * a⁻¹) (centerBasisOp Y (g * a⁻¹) a v (g * a⁻¹) ⊗ₜ[ℂ]
        degEquiv (V := U) (show a = (g * a⁻¹)⁻¹ * g by group) u) := by
  have hnat := congrArg (fun m : 𝒲 a ⊗ Y.unrev.fst ⟶ Y.unrev.fst ⊗ U ↦
      (m.app g).hom.hom (Pi.single a (simpleObjUnit a ⊗ₜ[ℂ] v (a⁻¹ * g))))
    (Y.unrev.snd.naturality_inv (simpleObjMap a u))
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at hnat
  rwa [whiskerRight_app_single, simpleObjMap_app_self,
    hbInv_simpleObj_single Y (g * a⁻¹) a v (by group) rfl (simpleObjUnit a) rfl
      (a := a⁻¹ * g) rfl (v (a⁻¹ * g)) rfl (by group),
    whiskerLeft_app_single, simpleObjMap_app_degEquiv] at hnat

/-- `ρ(δ_g ē)` is the projection onto `Y_g`, because the half braiding `β̄` at the unit object
`W_e` is the composite of the unitors. -/
private lemma centerBasisOp_one (Y : DrinfeldCenter G (invThreeCocycle ω)) (g : G)
    (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) :
    centerBasisOp Y g 1 v = Pi.single g (v g) := by
  funext k
  by_cases hk : k = g
  swap
  · rw [centerBasisOp_apply_of_ne Y 1 v hk, Pi.single_eq_of_ne hk]
  subst hk
  rw [Pi.single_eq_same]
  have hunit : (Y.unrev.snd.β (𝒲 1)).inv = (λ_ Y.unrev.fst).hom ≫ (ρ_ Y.unrev.fst).inv := by
    have h : (Y.unrev.snd.β (𝟙_ 𝒞)).hom = (ρ_ Y.unrev.fst ≪≫ (λ_ Y.unrev.fst).symm).hom :=
      Y.unrev.snd.β_tensorUnit_hom
    exact (Iso.inv_eq_inv _ _).mpr h
  have h := hbInv_simpleObj_eq_single Y k 1 v
  rw [hunit] at h
  -- Unfold the unitors of the monoidal structure to those of `PointedGradedVec`.
  change ((PointedGradedVec.rightUnitor Y.unrev.fst).inv.app (k * 1)).hom.hom
    (((PointedGradedVec.leftUnitor Y.unrev.fst).hom.app (k * 1)).hom.hom _) = _ at h
  rw [leftUnitor_hom_single, simpleObjDegSelfEquiv_unit, one_smul, rightUnitor_inv_apply,
    ← degEquiv_tensorObj_single_left (Y := Y.unrev.fst) (Z := 𝒲 1) (mul_one k),
    degEquiv_apply_degEquiv, degEquiv_apply_degEquiv, degEquiv_apply_degEquiv,
    degEquiv_apply_family] at h
  exact (single_tmul_simpleObjUnit_cancel _ h).symm

/-- The relation `∑_g δ_g ē = 1` of `D^ω G`. -/
private lemma centerBasisOp_sum_one (Y : DrinfeldCenter G (invThreeCocycle ω)) :
    ∑ g : G, centerBasisOp Y g 1 = 1 := by
  refine LinearMap.ext fun v ↦ funext fun h ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [centerBasisOp_one]
  rw [Finset.sum_eq_single h]
  · simp [Pi.single_eq_same]
  · intro g _ hg; exact Pi.single_eq_of_ne (Ne.symm hg) _
  · intro hm; exact absurd (Finset.mem_univ h) hm

/-- The relation `δ_g x̄ · δ_{x⁻¹ g x} ȳ = θ_g(x, y) δ_g \overline{xy}` of `D^ω G`, in degree `g`.

Evaluate the hexagon axiom for `β̄` at `W_x ⊗ W_y`, composed with the morphism
`m : W_x ⊗ W_y ⟶ W_{xy}`, on `(1_x ⊗ 1_y) ⊗ v`. By naturality of `β̄` along `m` one side is
`ρ(δ_g \overline{xy}) v ⊗ 1_{xy}`. On the other side the three associators contribute
`ω⁻¹(x, y, y⁻¹ x⁻¹ g x y) ω⁻¹(g, x, y) / ω⁻¹(x, x⁻¹ g x, y) = θ_g(x, y)⁻¹`, and the two half
braidings give `ρ(δ_g x̄) ρ(δ_{x⁻¹ g x} ȳ) v ⊗ 1_{xy}`. -/
private lemma centerBasisOp_mul_apply_same (Y : DrinfeldCenter G (invThreeCocycle ω))
    (g x y : G) (v : ∀ h : G, (Y.unrev.fst.deg h : Type)) :
    centerBasisOp Y g x (centerBasisOp Y (x⁻¹ * g * x) y v) g =
      (theta ω g x y : ℂ) • centerBasisOp Y g (x * y) v g := by
  let b := Y.unrev.snd
  have hhex : simpleObjMulHom (ω := ω) x y ▷ Y.unrev.fst ≫ (b.β (𝒲 (x * y))).inv =
      (α_ (𝒲 x) (𝒲 y) Y.unrev.fst).hom ≫ 𝒲 x ◁ (b.β (𝒲 y)).inv ≫
        (α_ (𝒲 x) Y.unrev.fst (𝒲 y)).inv ≫ (b.β (𝒲 x)).inv ▷ 𝒲 y ≫
        (α_ Y.unrev.fst (𝒲 x) (𝒲 y)).hom ≫ Y.unrev.fst ◁ simpleObjMulHom (ω := ω) x y := by
    rw [b.naturality_inv, b.monoidal_inv]
    simp only [Category.assoc]
  have happ := congrArg (fun m : (𝒲 x ⊗ 𝒲 y) ⊗ Y.unrev.fst ⟶ Y.unrev.fst ⊗ 𝒲 (x * y) ↦
    (m.app (g * (x * y))).hom.hom
      (Pi.single (x * y) (Pi.single x (simpleObjUnit x ⊗ₜ[ℂ]
          degEquiv (V := 𝒲 y) (inv_mul_cancel_left x y).symm (simpleObjUnit y)) ⊗ₜ[ℂ]
        degEquiv (V := Y.unrev.fst)
          (show (x * y)⁻¹ * g * (x * y) = (x * y)⁻¹ * (g * (x * y)) by group)
          (v ((x * y)⁻¹ * g * (x * y)))))) hhex
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
  -- The left-hand side: `m`, then the half braiding at `W_{xy}`.
  rw [whiskerRight_app_single, simpleObjMulHom_app_self,
    hbInv_simpleObj_eq_single Y g (x * y) v] at happ
  -- The right-hand side: associator, the half braiding at `W_y`, ...
  rw [associator_hom_app_single] at happ
  simp only [map_smul] at happ
  rw [whiskerLeft_app_single, degEquiv_apply_degEquiv,
    hbInv_simpleObj_single Y (x⁻¹ * g * x) y v (by group) (inv_mul_cancel_left x y).symm _ rfl
      _ _ rfl (by group)] at happ
  -- ... inverse associator, the half braiding at `W_x`, ...
  rw [associator_inv_app_single] at happ
  simp only [map_smul] at happ
  rw [whiskerRight_app_single, degEquiv_apply_degEquiv,
    hbInv_simpleObj_single Y g x (centerBasisOp Y (x⁻¹ * g * x) y v) (by group) rfl
      (simpleObjUnit x) rfl _ _ rfl (by group)] at happ
  -- ... associator, and `m`.
  rw [associator_hom_app_single] at happ
  simp only [map_smul] at happ
  rw [whiskerLeft_app_single, degEquiv_apply_degEquiv,
    simpleObjMulHom_app_single x y (by group) (by group), smul_smul, smul_smul,
    ← Pi.single_smul, TensorProduct.smul_tmul'] at happ
  -- Compare the two sides; the scalars cancel by the definition of `θ`, Equation (2.1).
  rw [single_tmul_simpleObjUnit_cancel _ happ, smul_smul]
  refine (one_smul ℂ _).symm.trans ?_
  congr 1
  norm_cast
  rw [eq_comm, Units.val_eq_one]
  -- Reduce the words in `G` to normal form, then apply the identity.
  simpa only [invThreeCocycle_ω, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
    mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one]
    using theta_mul_inv_eq_one ω g x y

/-- The multiplication rule
`δ_g x̄ · δ_h ȳ = δ_{g, x h x⁻¹} θ_g(x, y) δ_g \overline{xy}` of `D^ω G` holds for the operators
`centerBasisOp`. -/
private lemma centerBasisOp_mul (Y : DrinfeldCenter G (invThreeCocycle ω)) (g x h y : G) :
    centerBasisOp Y g x * centerBasisOp Y h y =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • centerBasisOp Y g (x * y) else 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp]
  by_cases hgh : g = x * h * x⁻¹
  · obtain rfl : h = x⁻¹ * g * x := by rw [hgh]; group
    rw [ite_eq_left hgh]
    funext k
    by_cases hkg : k = g
    · subst hkg
      exact centerBasisOp_mul_apply_same Y k x y v
    · rw [centerBasisOp_apply_of_ne Y x _ hkg, LinearMap.smul_apply, Pi.smul_apply,
        centerBasisOp_apply_of_ne Y (x * y) v hkg, smul_zero]
  · rw [ite_eq_right hgh, LinearMap.zero_apply]
    refine centerBasisOp_eq_zero Y g x _ (centerBasisOp_apply_of_ne Y y v fun heq ↦ hgh ?_)
    rw [← heq]; group

/-! ### Lemma B.1: the inverse functor -/

/-- The linear map `⨁_g X_g → ⨁_g Y_g` underlying a morphism `f` of `Z(Vec_G^{ω⁻¹})`. -/
private def centerMapLinear {X Y : DrinfeldCenter G (invThreeCocycle ω)} (f : X ⟶ Y) :
    (∀ g : G, (X.unrev.fst.deg g : Type)) →ₗ[ℂ] (∀ g : G, (Y.unrev.fst.deg g : Type)) :=
  LinearMap.pi fun g ↦ (f.f.app g).hom.hom.comp
    (LinearMap.proj (R := ℂ) (φ := fun h : G ↦ (X.unrev.fst.deg h : Type)) g)

/-- A morphism of `Z(Vec_G^{ω⁻¹})` commutes with the half braidings at `W_x`, hence with the
operators `ρ(δ_g x̄)`. -/
private lemma centerMapLinear_centerBasisOp {X Y : DrinfeldCenter G (invThreeCocycle ω)}
    (f : X ⟶ Y) (g x : G) (v : ∀ h : G, (X.unrev.fst.deg h : Type)) :
    centerMapLinear f (centerBasisOp X g x v) = centerBasisOp Y g x (centerMapLinear f v) := by
  funext k
  by_cases hkg : k = g
  swap
  · rw [centerBasisOp_apply_of_ne Y x _ hkg]
    exact (congrArg (f.f.app k).hom.hom (centerBasisOp_apply_of_ne X x v hkg)).trans (map_zero _)
  subst hkg
  have hcomm : 𝒲 x ◁ f.f ≫ (Y.unrev.snd.β (𝒲 x)).inv =
      (X.unrev.snd.β (𝒲 x)).inv ≫ f.f ▷ 𝒲 x := by
    rw [Iso.comp_inv_eq, Category.assoc, f.comm (𝒲 x), Iso.inv_hom_id_assoc]
  have happ := congrArg (fun m : 𝒲 x ⊗ X.unrev.fst ⟶ Y.unrev.fst ⊗ 𝒲 x ↦
    (m.app (k * x)).hom.hom (Pi.single x (simpleObjUnit x ⊗ₜ[ℂ]
      degEquiv (V := X.unrev.fst) (show x⁻¹ * k * x = x⁻¹ * (k * x) by group)
        (v (x⁻¹ * k * x))))) hcomm
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at happ
  rw [whiskerLeft_app_single, degEquiv_naturality, hbInv_simpleObj_eq_single X k x v,
    whiskerRight_app_single] at happ
  exact (single_tmul_simpleObjUnit_cancel _
    ((hbInv_simpleObj_eq_single Y k x (centerMapLinear f v)).symm.trans happ)).symm

/-- The inverse functor `Z(Vec_G^{ω⁻¹}) ⥤ Rep(D^ω G)` of Lemma B.1. It sends `(Y, β̄)` to the
vector space `⨁_g Y_g` with the action `ρ(δ_g x̄) = β̄_{W_x} ∘ P(x⁻¹ g x)`, where `P(h)` is the
projection onto `Y_h`, and it sends a morphism to its underlying linear map. -/
def centerToRepDouble : DrinfeldCenter G (invThreeCocycle ω) ⥤ RepDouble G ω where
  obj Y :=
    { carrier := ∀ g : G, (Y.unrev.fst.deg g : Type)
      action := TwistedDouble.algHomOfBasis (centerBasisOp Y)
        (centerBasisOp_sum_one Y) (centerBasisOp_mul Y) }
  map {X Y} f := RepDouble.homOfBasis (centerMapLinear f) fun g x v ↦ by
    simp only [TwistedDouble.algHomOfBasis_basis]
    exact centerMapLinear_centerBasisOp f g x v
  map_id X := RepDouble.hom_ext <| LinearMap.ext fun v ↦ funext fun g ↦ by
    simp only [RepDouble.homOfBasis_hom, RepDouble.id_hom, centerMapLinear, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply]
    -- The component of the identity of the center in degree `g` is the identity of `X_g`.
    change ((𝟙 (X.unrev.fst.deg g) : X.unrev.fst.deg g ⟶ X.unrev.fst.deg g).hom.hom (v g)) = v g
    simp
  map_comp {X Y Z} f g := RepDouble.hom_ext <| LinearMap.ext fun v ↦ funext fun k ↦ by
    simp only [RepDouble.comp_hom, RepDouble.homOfBasis_hom, centerMapLinear, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    -- The component of a composite in degree `k` is the composite of the components.
    change ((f.f.app k ≫ g.f.app k : X.unrev.fst.deg k ⟶ Z.unrev.fst.deg k).hom.hom (v k)) = _
    simp

/-- The carrier of `centerToRepDouble.obj Y` is `⨁_g Y_g`. This identity map records the
identification, so that vectors of the module can be evaluated at a degree. -/
private def centerObjEquiv (Y : DrinfeldCenter G (invThreeCocycle ω)) :
    (centerToRepDouble.obj Y).carrier ≃ₗ[ℂ] (∀ g : G, (Y.unrev.fst.deg g : Type)) :=
  LinearEquiv.refl ℂ (∀ g : G, (Y.unrev.fst.deg g : Type))

private lemma centerToRepDouble_map_hom {X Y : DrinfeldCenter G (invThreeCocycle ω)} (f : X ⟶ Y)
    (v : (centerToRepDouble.obj X).carrier) (g : G) :
    centerObjEquiv Y ((centerToRepDouble.map f).hom v) g =
      (f.f.app g).hom.hom (centerObjEquiv X v g) := by
  unfold centerToRepDouble centerObjEquiv
  simp only [RepDouble.homOfBasis_hom, LinearEquiv.refl_apply]
  rfl

private lemma centerToRepDouble_action_basis (Y : DrinfeldCenter G (invThreeCocycle ω))
    (g x : G) (v : (centerToRepDouble.obj Y).carrier) :
    centerObjEquiv Y ((centerToRepDouble.obj Y).action (TwistedDouble.basis g x) v) =
      centerBasisOp Y g x (centerObjEquiv Y v) := by
  unfold centerToRepDouble centerObjEquiv
  simp only [TwistedDouble.algHomOfBasis_basis, LinearEquiv.refl_apply]
  rfl

/-- In `centerToRepDouble.obj Y`, the projection `ρ(δ_g ē)` is the projection onto `Y_g`. -/
private lemma centerToRepDouble_proj (Y : DrinfeldCenter G (invThreeCocycle ω)) (g : G)
    (v : (centerToRepDouble.obj Y).carrier) :
    centerObjEquiv Y ((centerToRepDouble.obj Y).proj g v) =
      Pi.single g (centerObjEquiv Y v g) := by
  rw [RepDouble.proj_def, centerToRepDouble_action_basis, centerBasisOp_one]

/-! ### Lemma B.1: the unit `V ≅ ⨁_g V_g` -/

/-- Applying `Eq` and then the inverse functor recovers the action: the operator `ρ(δ_g x̄)` on
`⨁_h V_h` reconstructed from the half braiding of Lemma B.5 is the original `ρ(δ_g x̄)`. -/
private lemma centerBasisOp_repDoubleToCenter_val (V : RepDouble G ω) (g x : G)
    (w : ∀ h : G, ((toGradedObj V).deg h : Type)) :
    (centerBasisOp (repDoubleToCenter.obj V) g x w g).val =
      V.action (TwistedDouble.basis g x) (w (x⁻¹ * g * x)).val := by
  have h := (hbInv_simpleObj_eq_single (repDoubleToCenter.obj V) g x w).symm.trans
    ((hbIso_inv_app_single V (𝒲 x) (g * x) x _ _).trans
      (degEquiv_tensorObj_single_left (Y := toGradedObj V) (Z := 𝒲 x)
        (show g * x * x⁻¹ = g by group) _ _).symm)
  rw [degEquiv_apply_degEquiv, degEquiv_apply_degEquiv] at h
  have hc : centerBasisOp (repDoubleToCenter.obj V) g x w g =
      degEquiv (V := toGradedObj V) (show x * (x⁻¹ * (g * x)) * x⁻¹ = g by group)
        (conjActionLinear V x (x⁻¹ * (g * x))
          (degEquiv (V := toGradedObj V) (show x⁻¹ * g * x = x⁻¹ * (g * x) by group)
            (w (x⁻¹ * g * x)))) :=
    single_tmul_simpleObjUnit_cancel _ h
  rw [hc, degEquiv_toGradedObj_val, conjActionLinear_val, degEquiv_toGradedObj_val,
    (by group : x * (x⁻¹ * (g * x)) * x⁻¹ = g)]

/-- The decomposition `V → ⨁_g V_g`, `v ↦ (ρ(δ_g ē) v)_g`. -/
private def repDoubleUnitHomLinear (V : RepDouble G ω) :
    V.carrier →ₗ[ℂ] (centerToRepDouble.obj (repDoubleToCenter.obj V)).carrier :=
  (centerObjEquiv (repDoubleToCenter.obj V)).symm.toLinearMap ∘ₗ LinearMap.pi (toGradedProj V)

private lemma repDoubleUnitHomLinear_apply (V : RepDouble G ω) (v : V.carrier) (g : G) :
    (centerObjEquiv (repDoubleToCenter.obj V) (repDoubleUnitHomLinear V v) g).val =
      V.proj g v := rfl

/-- The sum map `⨁_g V_g → V`. -/
private def repDoubleUnitInvLinear (V : RepDouble G ω) :
    (centerToRepDouble.obj (repDoubleToCenter.obj V)).carrier →ₗ[ℂ] V.carrier :=
  (∑ g : G, (LinearMap.range (V.proj g)).subtype ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun h : G ↦ ((toGradedObj V).deg h : Type)) g) ∘ₗ
    (centerObjEquiv (repDoubleToCenter.obj V)).toLinearMap

private lemma repDoubleUnitInvLinear_apply (V : RepDouble G ω)
    (w : (centerToRepDouble.obj (repDoubleToCenter.obj V)).carrier) :
    repDoubleUnitInvLinear V w =
      ∑ g : G, (centerObjEquiv (repDoubleToCenter.obj V) w g).val := by
  unfold repDoubleUnitInvLinear
  exact LinearMap.sum_apply _ _ _

/-- The unit of the equivalence at `V`: the isomorphism of `D^ω G`-modules `V ≅ ⨁_g V_g`. -/
private def repDoubleUnitApp (V : RepDouble G ω) :
    V ≅ centerToRepDouble.obj (repDoubleToCenter.obj V) :=
  RepDouble.isoOfLinearInverse
    (RepDouble.homOfBasis (repDoubleUnitHomLinear V) fun g x v ↦ by
      apply (centerObjEquiv (repDoubleToCenter.obj V)).injective
      rw [centerToRepDouble_action_basis]
      funext k
      by_cases hkg : k = g
      · -- In degree `g`: `ρ(δ_g ē) ρ(δ_g x̄) v = ρ(δ_g x̄) ρ(δ_{x⁻¹ g x} ē) v`.
        subst hkg
        have h : V.action (TwistedDouble.basis k x) (V.proj (x⁻¹ * k * x) v) =
            V.proj k (V.action (TwistedDouble.basis k x) v) := by
          rw [RepDouble.action_basis_proj, ite_eq_left (by group),
            RepDouble.proj_action_basis_same]
        exact Subtype.ext (h.symm.trans (centerBasisOp_repDoubleToCenter_val V k x
          (centerObjEquiv _ (repDoubleUnitHomLinear V v))).symm)
      · -- In degree `k ≠ g` both sides vanish.
        have h : V.proj k (V.action (TwistedDouble.basis g x) v) = 0 := by
          rw [RepDouble.proj_action_basis, ite_eq_right hkg]
        exact (Subtype.ext h : _ = (0 : ((toGradedObj V).deg k : Type))).trans
          (centerBasisOp_apply_of_ne (repDoubleToCenter.obj V) x
            (centerObjEquiv _ (repDoubleUnitHomLinear V v)) hkg).symm)
    (repDoubleUnitInvLinear V)
    (LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, RepDouble.homOfBasis_hom, repDoubleUnitInvLinear_apply]
      simp only [repDoubleUnitHomLinear_apply]
      exact RepDouble.sum_proj V v)
    (LinearMap.ext fun w ↦ (centerObjEquiv (repDoubleToCenter.obj V)).injective <|
      funext fun g ↦ Subtype.ext <| by
        rw [LinearMap.comp_apply, RepDouble.homOfBasis_hom, repDoubleUnitHomLinear_apply,
          repDoubleUnitInvLinear_apply, map_sum, Finset.sum_eq_single g]
        · exact toGradedObj_proj_eq _
        · exact fun h _ hne ↦ toGradedObj_proj_ne _ (Ne.symm hne)
        · exact fun hm ↦ absurd (Finset.mem_univ g) hm)

private lemma repDoubleUnitApp_hom_apply (V : RepDouble G ω) (v : V.carrier) (g : G) :
    (centerObjEquiv (repDoubleToCenter.obj V) ((repDoubleUnitApp V).hom.hom v) g).val =
      V.proj g v := by
  rw [repDoubleUnitApp, RepDouble.isoOfLinearInverse_hom, RepDouble.homOfBasis_hom,
    repDoubleUnitHomLinear_apply]

/-! ### Lemma B.1: the counit `im ρ(δ_g ē) ≅ Y_g` -/

/-- For an object `(Y, β̄)` of the center, the degree `g` component `im ρ(δ_g ē)` of the module
`⨁_h Y_h` is the summand `Y_g`. -/
private def repDoubleCounitEvalDeg (Y : DrinfeldCenter G (invThreeCocycle ω)) (g : G) :
    ((toGradedObj (centerToRepDouble.obj Y)).deg g : Type) ≃ₗ[ℂ] (Y.unrev.fst.deg g : Type) where
  toFun v := centerObjEquiv Y v.val g
  invFun y := ⟨(centerObjEquiv Y).symm (Pi.single g y), (centerObjEquiv Y).symm (Pi.single g y),
    (centerObjEquiv Y).injective <| by
      rw [centerToRepDouble_proj, LinearEquiv.apply_symm_apply, Pi.single_eq_same]⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv v := Subtype.ext <| (centerObjEquiv Y).injective <| by
    have hv := congrArg (centerObjEquiv Y) (toGradedObj_proj_eq v)
    rw [centerToRepDouble_proj] at hv
    exact (LinearEquiv.apply_symm_apply _ _).trans hv
  right_inv y := by
    -- Unfold the two maps: the goal is the component in degree `g` of `Pi.single g y`.
    change centerObjEquiv Y ((centerObjEquiv Y).symm (Pi.single g y)) g = y
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]

/-- The graded isomorphism underlying the counit. -/
private def repDoubleCounitHom (Y : DrinfeldCenter G (invThreeCocycle ω)) :
    toGradedObj (centerToRepDouble.obj Y) ⟶ Y.unrev.fst :=
  ⟨fun g ↦ fgHom (repDoubleCounitEvalDeg Y g).toLinearMap⟩

private lemma repDoubleCounitHom_app (Y : DrinfeldCenter G (invThreeCocycle ω)) (g : G)
    (v : (toGradedObj (centerToRepDouble.obj Y)).deg g) :
    ((repDoubleCounitHom Y).app g).hom.hom v = centerObjEquiv Y v.val g := rfl

/-- The counit is compatible with the half braidings: the half braiding of Lemma B.5 for the
module `⨁_h Y_h` is the original half braiding of `Y`, since both are given by
`u ⊗ v ↦ ρ(δ_{g a⁻¹} ā) v ⊗ u` (`center_hbInv_single`). -/
private lemma repDoubleCounitHom_comm_inv (Y : DrinfeldCenter G (invThreeCocycle ω)) (U : 𝒞) :
    U ◁ repDoubleCounitHom Y ≫ (Y.unrev.snd.β U).inv =
      (hbIso (centerToRepDouble.obj Y) U).inv ≫ repDoubleCounitHom Y ▷ U := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a u v ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_app_single, hbIso_inv_app_single, whiskerRight_app_single]
  refine (center_hbInv_single Y U g a u (centerObjEquiv Y v.val)).trans ?_
  congr 2
  rw [repDoubleCounitHom_app, degEquiv_toGradedObj_val, conjActionLinear_val,
    centerToRepDouble_action_basis, (by group : a * (a⁻¹ * g) * a⁻¹ = g * a⁻¹)]

/-- The counit of the equivalence at `Y`. -/
private def repDoubleCounitApp (Y : DrinfeldCenter G (invThreeCocycle ω)) :
    repDoubleToCenter.obj (centerToRepDouble.obj Y) ≅ Y :=
  have hIso : IsIso (repDoubleCounitHom Y) :=
    ⟨⟨⟨fun g ↦ fgHom (repDoubleCounitEvalDeg Y g).symm.toLinearMap⟩,
      hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
        (repDoubleCounitEvalDeg Y g).symm_apply_apply v,
      hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun y ↦
        (repDoubleCounitEvalDeg Y g).apply_symm_apply y⟩⟩
  let cHom : (repDoubleToCenter.obj (centerToRepDouble.obj Y)).unrev ⟶ Y.unrev :=
    { f := repDoubleCounitHom Y
      comm := fun U ↦ comm_of_inv_comm (hbIso (centerToRepDouble.obj Y) U) (Y.unrev.snd.β U)
        (repDoubleCounitHom_comm_inv Y U) }
  let e := @Center.isoMk _ _ _ _ _ cHom hIso
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

private lemma repDoubleCounitApp_hom_app (Y : DrinfeldCenter G (invThreeCocycle ω)) (g : G)
    (w : (toGradedObj (centerToRepDouble.obj Y)).deg g) :
    ((repDoubleCounitApp Y).hom.f.app g).hom.hom w = centerObjEquiv Y w.val g := rfl

/-! ### Lemma B.1: the equivalence -/

/-- **Lemma B.1** (arXiv:1808.05060v3): there is an equivalence of categories between
`Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})`. Its functor is `repDoubleToCenter` and its inverse is
`centerToRepDouble`. -/
def repDoubleEquivCenter : RepDouble G ω ≌ DrinfeldCenter G (invThreeCocycle ω) where
  functor := repDoubleToCenter
  inverse := centerToRepDouble
  unitIso := NatIso.ofComponents repDoubleUnitApp fun {V W} f ↦
    RepDouble.hom_ext <| LinearMap.ext fun v ↦
      (centerObjEquiv (repDoubleToCenter.obj W)).injective <| funext fun g ↦ Subtype.ext <| by
        simp only [RepDouble.comp_hom, LinearMap.comp_apply, Functor.id_map, Functor.comp_map]
        -- Both sides are `ρ(δ_g ē) f(v) = f(ρ(δ_g ē) v)`.
        exact (repDoubleUnitApp_hom_apply W (f.hom v) g).trans <|
          (RepDouble.hom_comm_proj f g v).symm.trans <|
            (congrArg f.hom (repDoubleUnitApp_hom_apply V v g).symm).trans
              (congrArg Subtype.val
                (centerToRepDouble_map_hom (repDoubleToCenter.map f) _ g)).symm
  counitIso := NatIso.ofComponents repDoubleCounitApp fun {X Y} f ↦
    Center.Hom.ext <| hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
      -- Unfold the two composites on a vector `v` of degree `g`.
      change (((repDoubleCounitApp Y).hom.f.app g).hom.hom
          (((repDoubleToCenter.map (centerToRepDouble.map f)).f.app g).hom.hom v)) =
        (f.f.app g).hom.hom (((repDoubleCounitApp X).hom.f.app g).hom.hom v)
      -- Both sides are `f` applied to the component of `v` in degree `g`.
      exact (repDoubleCounitApp_hom_app Y g _).trans <|
        (centerToRepDouble_map_hom f v.val g).trans <|
          congrArg _ (repDoubleCounitApp_hom_app X g v).symm
  functor_unitIso_comp V :=
    Center.Hom.ext <| hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
      -- Unfold the composite of the unit and the counit on a vector `v ∈ V_g ⊆ V`.
      change (((repDoubleCounitApp (repDoubleToCenter.obj V)).hom.f.app g).hom.hom
          (((repDoubleToCenter.map (repDoubleUnitApp V).hom).f.app g).hom.hom v)).val = v.val
      -- It sends `v` to `ρ(δ_g ē) v = v`.
      exact (congrArg Subtype.val (repDoubleCounitApp_hom_app _ g _)).trans <|
        (repDoubleUnitApp_hom_apply V v.val g).trans (toGradedObj_proj_eq v)

/-- The functor of the equivalence `repDoubleEquivCenter` is `repDoubleToCenter`. -/
theorem repDoubleEquivCenter_functor :
    (repDoubleEquivCenter (G := G) (ω := ω)).functor = repDoubleToCenter := by rfl

/-- The functor of `repDoubleEquivCenter` is isomorphic (in fact equal) to `repDoubleToCenter`;
this form is convenient for transporting statements between the two. -/
def repDoubleEquivCenterFunctorIso :
    (repDoubleEquivCenter (G := G) (ω := ω)).functor ≅ repDoubleToCenter :=
  eqToIso repDoubleEquivCenter_functor

instance : (repDoubleToCenter (G := G) (ω := ω)).IsEquivalence := by
  simpa [repDoubleEquivCenter] using (repDoubleEquivCenter (G := G) (ω := ω)).isEquivalence_functor

/-- `Rep(D^ω G)` is an abelian category: the structure is transferred along the equivalence of
Lemma B.1 from `Z(Vec_G^{ω⁻¹})`. -/
instance instAbelianRepDouble : Abelian (RepDouble G ω) :=
  abelianOfEquivalence (repDoubleToCenter (G := G) (ω := ω))

end CenterEquivalence

end Papers.arxiv_1808_05060
