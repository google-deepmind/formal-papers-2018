module

public import Mathlib.LinearAlgebra.Trace
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Rigid
public import Papers.arxiv_1808_05060.Cocycles
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction

/-!
# The pivotal structure on `Vec_G^ω`

Section 2.1 of arXiv:1808.05060v3 describes the category `Vec_G^ω` of `G`-graded vector spaces
with associator `ω`, and remarks that "the rigid and pivotal structures on `Vec_G^ω` follow
naturally". This module makes the pivotal structure explicit on
`PointedGradedVec k G ω`: the isomorphism `φ_V : V ≅ V**` acts on the degree `g` component as

`φ_V(v) = ω(g, g⁻¹, g) · ev_v`,

where `ev_v` is evaluation at `v` and `(V*)_g = (V_{g⁻¹})*`.

## Main declarations

* `canonCoev V`, `canonEval V`: the coevaluation `1 ⟶ V ⊗ V*` and the evaluation `V* ⊗ V ⟶ 1`.
  On `δ_g ⊗ δ_{g⁻¹}` the coevaluation carries the scalar `ω(g, g⁻¹, g)⁻¹` and the evaluation
  carries no scalar.
* `canonPivotalIso V : V ≅ V**`, the explicit formula above for the model `dualObj (dualObj V)` of
  the double dual.
* `dualCmp V`, `doubleDualCmp V`: the comparisons between the duals `Vᘁ`, `Vᘁᘁ` chosen by the
  rigid structure and the explicit models `dualObj V`, `dualObj (dualObj V)`.
* `pointedPivotalIsoApp V : V ≅ Vᘁᘁ` and the natural isomorphism `pointedPivotalIso`.
* `pivotal_cocycle_mul`: the 3-cocycle identity equivalent to `φ_{X ⊗ Y} = φ_X ⊗ φ_Y`.
* `pointedGradedVecPivotalCategory`: the resulting `TauCeti.PivotalCategory` instance.

## Strategy

The rigid structure of `PaperLib` chooses the dual `Vᘁ` through an exact pairing whose evaluation
and coevaluation are not exposed. We therefore build an exact pairing `(V, dualObj V)` with known
formulas (`canonCoev`, `canonEval`), and compare: `dualCmp V : Vᘁ ≅ dualObj V` is the unique
isomorphism compatible with the two evaluations. Every statement about `Vᘁ` or `Vᘁᘁ` is then
reduced, by pairing against the evaluation (`rightHom_ext`), to a statement about the explicit
maps, which is checked on homogeneous pure tensors `δ_a x ⊗ δ_b y`.

Monoidality of `φ` has two parts. Compatibility with the unit is immediate because `ω` is
normalized. Compatibility with the tensor product compares, on `X_a ⊗ Y_b`, the scalar
`ω(ab, (ab)⁻¹, ab)` of `φ_{X ⊗ Y}` with the scalars `ω(a, a⁻¹, a) ω(b, b⁻¹, b)` of `φ_X ⊗ φ_Y`,
corrected by the associators hidden in the identifications `(X ⊗ Y)* ≅ Y* ⊗ X*` and
`(Y* ⊗ X*)* ≅ X** ⊗ Y**` (`canonTensorDualInv_apply_eq`). The resulting identity between seven
values of `ω` is `pivotal_cocycle_mul`, a consequence of four instances of the pentagon equation.

The spherical structure, the trace formula and the Drinfeld center are in
`Papers.arxiv_1808_05060.PointedSpherical`.

The pivotal instance on the upstream type `PointedGradedVec k G ω` is a `scoped instance` of the
namespace `Papers.arxiv_1808_05060`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  CategoryTheory.MonoidalCategory.PointedGradedVec
  TauCeti TensorProduct

namespace Papers.arxiv_1808_05060

universe u v

/-! ### Notation and transport along equalities of degrees -/

section PivotalSpherical

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

/-- The tensor product `V ⊗ W` of `Vec_G^ω`, with `(V ⊗ W)_g = ⨁_h V_h ⊗ W_{h⁻¹g}`, written
without reference to the `MonoidalCategory` instance. -/
abbrev pTensor (V W : PointedGradedVec k G ω) : PointedGradedVec k G ω :=
  PointedGradedVec.tensorObj V W

/-- The unit object `δ_e` of `Vec_G^ω`, written without reference to the `MonoidalCategory`
instance. -/
abbrev pUnit : PointedGradedVec k G ω :=
  PointedGradedVec.tensorUnit (k := k) (ω := ω)

/-- `(f ⊗ f')(δ_h v ⊗ w) = δ_h f(v) ⊗ f'(w)` on a homogeneous pure tensor. -/
private lemma tensorHom_single' {V₁ V₂ W₁ W₂ : PointedGradedVec k G ω}
    (f : V₁ ⟶ V₂) (f' : W₁ ⟶ W₂) (g h : G) (v : V₁.deg h) (w : W₁.deg (h⁻¹ * g)) :
    ((PointedGradedVec.whiskerRight f W₁ ≫ PointedGradedVec.whiskerLeft V₂ f').app g).hom.hom
        (Pi.single h (v ⊗ₜ[k] w)) =
      Pi.single h ((f.app h).hom.hom v ⊗ₜ[k] (f'.app (h⁻¹ * g)).hom.hom w) := by
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [PointedGradedVec.whiskerRight_single, PointedGradedVec.whiskerLeft_single]

omit [Fintype G] [DecidableEq G] in
/-- Transport `(V_g)* ≃ (V_h)*` along an equality of degrees `g = h`. -/
def dualDegEquiv {V : PointedGradedVec k G ω} {g h : G} (e : g = h) :
    Module.Dual k (V.deg g) ≃ₗ[k] Module.Dual k (V.deg h) :=
  e ▸ LinearEquiv.refl k (Module.Dual k (V.deg g))

omit [Fintype G] [DecidableEq G] in
/-- Transport along `rfl` is the identity. -/
lemma dualDegEquiv_rfl {V : PointedGradedVec k G ω} {g : G} (f : Module.Dual k (V.deg g)) :
    dualDegEquiv (V := V) (rfl : g = g) f = f := by
  unfold dualDegEquiv; rfl

omit [Fintype G] [DecidableEq G] in
/-- The transported functional is the original one precomposed with the transport `V_h ≃ V_g`. -/
lemma dualDegEquiv_apply {V : PointedGradedVec k G ω} {g h : G} (e : g = h)
    (f : Module.Dual k (V.deg g)) (v : V.deg h) :
    dualDegEquiv e f v = f (degEquiv e.symm v) := by
  subst e; rfl

omit [Fintype G] [DecidableEq G] in
/-- Transport in the dual object: for `f ∈ (V*)_g = (V_{g⁻¹})*` and `g = h`, the transported
functional in `(V*)_h` is `f` precomposed with the transport `V_{h⁻¹} ≃ V_{g⁻¹}`. -/
private lemma dualObj_degEquiv_apply {V : PointedGradedVec k G ω} {g h : G} (e : g = h)
    (f : (dualObj V).deg g) (v : V.deg h⁻¹) :
    (degEquiv (V := dualObj V) e f : Module.Dual k (V.deg h⁻¹)) v =
      (show Module.Dual k (V.deg g⁻¹) from f) (degEquiv (V := V) (congrArg Inv.inv e.symm) v) := by
  subst e; rfl

omit [Field k] [Group G] [Fintype G] in
/-- `δ_g (∑ᵢ fᵢ) = ∑ᵢ δ_g fᵢ`. -/
lemma pi_single_sum {ι : Type*} {M : G → Type (max u v)} [∀ g, AddCommMonoid (M g)]
    (s : Finset ι) (g : G) (f : ι → M g) :
    Pi.single g (∑ i ∈ s, f i) = ∑ i ∈ s, Pi.single (M := M) g (f i) := by
  funext h; rw [Finset.sum_apply]
  by_cases hh : h = g
  · subst hh; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hh]

/-- A functional `f` on a finite-dimensional space is `∑ᵢ f(eᵢ) eᵢ*` for a basis `eᵢ` with dual
basis `eᵢ*`. -/
private lemma dual_basis_sum {W : Type (max u v)} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (f : Module.Dual k W) :
    ∑ i : Module.Basis.ofVectorSpaceIndex k W,
      f (Module.Basis.ofVectorSpace k W i) • (Module.Basis.ofVectorSpace k W).coord i = f := by
  let b := Module.Basis.ofVectorSpace k W
  ext w
  rw [LinearMap.sum_apply]
  have hw := (b.sum_repr w).symm
  conv_rhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b, smul_eq_mul, mul_comm]

/-! ### The explicit exact pairing `(V, dualObj V)` -/

/-- The morphism `X ⟶ Y` which is a given linear map `X_e → Y_e` in degree `e` and zero in every
other degree. Morphisms to or from the unit `δ_e` are of this form. -/
private def degOneHom {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v))) : X ⟶ Y where
  app g := if hg : g = 1 then
      (eqToIso (congrArg X.deg hg)).hom ≫ fgHom L ≫ (eqToIso (congrArg Y.deg hg.symm)).hom
    else 0

omit [Fintype G] in
/-- `degOneHom L` in a degree equal to `e`. -/
private lemma degOneHom_app_eq_one {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v)))
    {e : G} (he : e = 1) (x : X.deg e) :
    ((degOneHom L).app e).hom.hom x = degEquiv (V := Y) he.symm (L (degEquiv (V := X) he x)) := by
  subst he; simp [degOneHom, fgHom_hom_hom, degEquiv_rfl]

omit [Fintype G] in
/-- `degOneHom L` vanishes away from degree `e`. -/
private lemma degOneHom_app_ne {X Y : PointedGradedVec k G ω}
    (L : (X.deg 1 : Type (max u v)) →ₗ[k] (Y.deg 1 : Type (max u v)))
    {g : G} (hg : g ≠ 1) : (degOneHom L).app g = 0 := by
  simp [degOneHom, hg]

omit [Fintype G] [DecidableEq G] in
/-- `ω(g⁻¹, g, g⁻¹)⁻¹ c ω(g, g⁻¹, g)⁻¹ = c`, since `ω(g⁻¹, g, g⁻¹) = ω(g, g⁻¹, g)⁻¹`. -/
private lemma omega_inv_mul_inv (g : G) (c : k) :
    (((ω.ω g⁻¹ (g⁻¹)⁻¹ g⁻¹)⁻¹ : kˣ) : k) * c * ((ω.ω g g⁻¹ g : k)⁻¹) = c := by
  have h := ω.inv_self_eq_inv g
  rw [inv_inv, h, inv_inv]
  rw [mul_right_comm, mul_inv_cancel₀ (ω.ω g g⁻¹ g).ne_zero, one_mul]

omit [Fintype G] [DecidableEq G] in
/-- `ω(g, g⁻¹, g)⁻¹ c ω(g, g⁻¹, g) = c`. -/
lemma omega_inv_mul_self (g : G) (c : k) :
    (((ω.ω g g⁻¹ g)⁻¹ : kˣ) : k) * c * (ω.ω g g⁻¹ g : k) = c := by
  rw [Units.val_inv_eq_inv_val, mul_right_comm, inv_mul_cancel₀ (ω.ω g g⁻¹ g).ne_zero, one_mul]

/-- The coevaluation in degree `e`: the map `k → ⨁_h V_h ⊗ (V_h)*` whose `h` component is
`ω(h, h⁻¹, h)⁻¹` times the coevaluation of the vector space `V_h`. -/
def canonCoevLinear (V : PointedGradedVec k G ω) :
    ((pUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) →ₗ[k]
      ((pTensor V (dualObj V)).deg 1 : Type (max u v)) :=
  LinearMap.pi fun h ↦ ((ω.ω h h⁻¹ h)⁻¹ : k) •
    (TensorProduct.congr (LinearEquiv.refl k (V.deg h))
      (dualDegEquiv (V := V) (show h = (h⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv]))).toLinearMap.comp
      ((coevaluation k (V.deg h)).comp (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).toLinearMap)

/-- The evaluation in degree `e`: the map `⨁_h (V_{h⁻¹})* ⊗ V_{h⁻¹} → k` which contracts each
summand. -/
def canonEvalLinear (V : PointedGradedVec k G ω) :
    ((pTensor (dualObj V) V).deg 1 : Type (max u v)) →ₗ[k]
      ((pUnit (k := k) (ω := ω)).deg 1 : Type (max u v)) :=
  ∑ h : G, (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap.comp
    ((contractLeft k (V.deg h⁻¹)).comp
      ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (V.deg h⁻¹)))
          (degEquiv (V := V) (mul_one h⁻¹))).toLinearMap.comp
        (LinearMap.proj (R := k)
          (φ := fun h' ↦ ((dualObj V).deg h' : Type (max u v)) ⊗[k] V.deg (h'⁻¹ * 1)) h)))

/-- The coevaluation `δ_e ⟶ V ⊗ V*`: on the summand `V_h ⊗ (V_h)*` it is `ω(h, h⁻¹, h)⁻¹` times
the coevaluation of `V_h`. -/
def canonCoev (V : PointedGradedVec k G ω) :
    pUnit (k := k) (ω := ω) ⟶ pTensor V (dualObj V) :=
  degOneHom (canonCoevLinear V)

/-- The evaluation `V* ⊗ V ⟶ δ_e`: on the summand `(V_{h⁻¹})* ⊗ V_{h⁻¹}` it is the contraction
`f ⊗ v ↦ f(v)`. -/
def canonEval (V : PointedGradedVec k G ω) :
    pTensor (dualObj V) V ⟶ pUnit (k := k) (ω := ω) :=
  degOneHom (canonEvalLinear V)

/-- In a degree equal to `e`, `canonEval V` is `canonEvalLinear V`. -/
lemma canonEval_app_eq_one (V : PointedGradedVec k G ω) {e : G} (he : e = 1)
    (x : (pTensor (dualObj V) V).deg e) :
    ((canonEval V).app e).hom.hom x =
      degEquiv (V := pUnit) he.symm
        (canonEvalLinear V (degEquiv (V := pTensor (dualObj V) V) he x)) :=
  degOneHom_app_eq_one (canonEvalLinear V) he x

/-- `canonEval V` vanishes away from degree `e`. -/
private lemma canonEval_app_ne (V : PointedGradedVec k G ω) {g : G} (hg : g ≠ 1) :
    (canonEval V).app g = 0 :=
  degOneHom_app_ne (canonEvalLinear V) hg

/-- In a degree equal to `e`, `canonCoev V` is `canonCoevLinear V`. -/
lemma canonCoev_app_eq_one (V : PointedGradedVec k G ω) {e : G} (he : e = 1)
    (u : (pUnit (k := k) (ω := ω)).deg e) :
    ((canonCoev V).app e).hom.hom u =
      degEquiv (V := pTensor V (dualObj V)) he.symm
        (canonCoevLinear V (degEquiv (V := pUnit) he u)) :=
  degOneHom_app_eq_one (canonCoevLinear V) he u

/-- The evaluation of `δ_h f ⊗ v` is `f(v)`. -/
lemma canonEvalLinear_single (V : PointedGradedVec k G ω) (h : G)
    (f : (dualObj V).deg h) (v : V.deg (h⁻¹ * 1)) :
    canonEvalLinear V (Pi.single h (f ⊗ₜ[k] v)) =
      (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm (f (degEquiv (V := V) (mul_one h⁻¹) v)) := by
  unfold canonEvalLinear
  rw [LinearMap.sum_apply, Finset.sum_eq_single h]
  · simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, contractLeft_apply]
  · intro h' _ hh'; simp [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hh']
  · intro hm; exact absurd (Finset.mem_univ h) hm

/-- The coevaluation in a basis: `u ↦ ∑_c ω(c, c⁻¹, c)⁻¹ u · ∑ᵢ δ_c eᵢ ⊗ eᵢ*`, where `eᵢ` runs
over a basis of `V_c` and `eᵢ*` over the dual basis. -/
lemma canonCoevLinear_apply (V : PointedGradedVec k G ω)
    (u : (pUnit (k := k) (ω := ω)).deg 1) :
    canonCoevLinear V u = ∑ c : G, Pi.single
      (M := fun h ↦ (V.deg h : Type (max u v)) ⊗[k] (dualObj V).deg (h⁻¹ * 1)) c
      (((ω.ω c c⁻¹ c)⁻¹ * simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) •
        ∑ i : Module.Basis.ofVectorSpaceIndex k (V.deg c),
          Module.Basis.ofVectorSpace k (V.deg c) i ⊗ₜ[k]
            dualDegEquiv (V := V) (show c = (c⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
              ((Module.Basis.ofVectorSpace k (V.deg c)).coord i)) := by
  funext h; rw [Finset.sum_apply, Finset.sum_eq_single h, Pi.single_eq_same]
  · unfold canonCoevLinear
    have hcoev : coevaluation k (V.deg h) (simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u) =
        simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u • coevaluation k (V.deg h) 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hcoev,
      map_smul, smul_smul, coevaluation_apply_one, map_sum]; simp [TensorProduct.congr_tmul]
  · intro c _ hc; exact Pi.single_eq_of_ne hc.symm _
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

/-- One basis term of the first zigzag identity: applying the associator and then `V ◁ ev` to
`(δ_g eᵢ ⊗ eᵢ*) ⊗ v` gives `ω(g, g⁻¹, g) eᵢ*(v) · δ_g eᵢ ⊗ 1`. -/
private lemma canon_eval_coev_term (V : PointedGradedVec k G ω) (g : G) (v : V.deg (1⁻¹ * g))
    (i : Module.Basis.ofVectorSpaceIndex k (V.deg g)) :
    ((PointedGradedVec.whiskerLeft V (canonEval V)).app g).hom.hom
      (assocHomLinear V (dualObj V) V g (Pi.single 1
        (Pi.single g (Module.Basis.ofVectorSpace k (V.deg g) i ⊗ₜ[k]
          dualDegEquiv (V := V) (show g = (g⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
            ((Module.Basis.ofVectorSpace k (V.deg g)).coord i)) ⊗ₜ[k] v))) =
    (ω.ω g g⁻¹ g : k) • Pi.single g
      (((Module.Basis.ofVectorSpace k (V.deg g)).coord i
          (degEquiv (V := V) (by rw [inv_one, one_mul]) v) •
          Module.Basis.ofVectorSpace k (V.deg g) i) ⊗ₜ[k]
        degEquiv (V := pUnit) (inv_mul_cancel g).symm (simpleObjUnit 1)) := by
  have hω : (ω.ω g (g⁻¹ * 1) ((1 : G)⁻¹ * g) : k) = (ω.ω g g⁻¹ g : k) := by
    rw [mul_one, inv_one, one_mul]
  rw [assocHomLinear_single, map_smul, PointedGradedVec.whiskerLeft_single,
    canonEval_app_eq_one V (inv_mul_cancel g),
    degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), canonEvalLinear_single,
    dualDegEquiv_apply, degEquiv_apply_degEquiv, degEquiv_apply_degEquiv,
    degEquiv_apply_degEquiv, simpleObjDegSelfEquiv_symm_apply, map_smul, hω,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The first zigzag identity for `canonCoev` and `canonEval`:
`(coev ⊗ V) ≫ α ≫ (V ⊗ ev) = λ ≫ ρ⁻¹`. On `1 ⊗ v` with `v ∈ V_g`, only the summand `c = g` of the
coevaluation survives the evaluation, and its scalar `ω(g, g⁻¹, g)⁻¹` cancels the value
`ω(g, g⁻¹, g)` of the associator. -/
private lemma canon_eval_coev (V : PointedGradedVec k G ω) :
    PointedGradedVec.whiskerRight (canonCoev V) V ≫
        (PointedGradedVec.associator V (dualObj V) V).hom ≫
        PointedGradedVec.whiskerLeft V (canonEval V) =
      (PointedGradedVec.leftUnitor V).hom ≫ (PointedGradedVec.rightUnitor V).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u v ↦ ?_
  by_cases hh : h = 1
  · subst hh
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerRight_single, associator_hom_app, canonCoev_app_eq_one V rfl,
      degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      canonCoevLinear_apply, TensorProduct.sum_tmul]
    -- Rewrite `Pi.single 1` as `LinearMap.single k _ 1` to distribute over the finite sum.
    change ((PointedGradedVec.whiskerLeft V (canonEval V)).app g).hom.hom
        (assocHomLinear V (dualObj V) V g (LinearMap.single k _ 1 (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g]
    · -- The summand `c = g`.
      simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      simp_rw [canon_eval_coev_term V g v]
      have hsum : ∑ i : Module.Basis.ofVectorSpaceIndex k (V.deg g),
          (Module.Basis.ofVectorSpace k (V.deg g)).coord i
            (degEquiv (V := V) (by rw [inv_one, one_mul]) v) •
            Module.Basis.ofVectorSpace k (V.deg g) i =
          degEquiv (V := V) (by rw [inv_one, one_mul]) v :=
        (Module.Basis.ofVectorSpace k (V.deg g)).sum_repr _
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.sum_tmul, smul_smul, hsum,
        omega_inv_mul_self, leftUnitor_hom_single, map_smul, rightUnitor_inv_apply]
    · -- The summands `c ≠ g` are killed by the evaluation, which vanishes in degree `c⁻¹ g ≠ e`.
      intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
        pi_single_sum, TensorProduct.sum_tmul, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [assocHomLinear_single, map_smul, PointedGradedVec.whiskerLeft_single,
        canonEval_app_ne V (fun h ↦ hc (eq_of_inv_mul_eq_one (by simpa using h)))]
      simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · -- The unit `δ_e` is zero away from degree `e`.
    have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- One basis term of the second zigzag identity: applying the inverse associator and then
`ev ⊗ V*` to `f ⊗ (δ_{g⁻¹} eᵢ ⊗ eᵢ*)` gives `ω(g, g⁻¹, g)⁻¹ f(eᵢ) · 1 ⊗ eᵢ*`. -/
private lemma canon_coev_eval_term (V : PointedGradedVec k G ω) (g : G) (f : (dualObj V).deg g)
    (i : Module.Basis.ofVectorSpaceIndex k (V.deg g⁻¹)) :
    ((PointedGradedVec.whiskerRight (canonEval V) (dualObj V)).app g).hom.hom
      (assocInvLinear (dualObj V) V (dualObj V) g
        (Pi.single g (f ⊗ₜ[k] degEquiv (V := pTensor V (dualObj V))
          (inv_mul_cancel g).symm
          (Pi.single g⁻¹ (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i ⊗ₜ[k]
            dualDegEquiv (V := V)
              (show g⁻¹ = ((g⁻¹)⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
              ((Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i)))))) =
    ((ω.ω g g⁻¹ g : k)⁻¹) • Pi.single (g * g⁻¹)
      (degEquiv (V := pUnit) (mul_inv_cancel g).symm (simpleObjUnit 1) ⊗ₜ[k]
        (f (Module.Basis.ofVectorSpace k (V.deg g⁻¹) i) •
          degEquiv (V := dualObj V) (by rw [mul_inv_cancel, inv_one, one_mul])
            ((Module.Basis.ofVectorSpace k (V.deg g⁻¹)).coord i))) := by
  have hω : ((ω.ω g g⁻¹ ((g⁻¹)⁻¹ * (g⁻¹ * g)) : k)⁻¹) = ((ω.ω g g⁻¹ g : k)⁻¹) := by
    rw [inv_mul_cancel, mul_one, inv_inv]
  rw [degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), assocInvLinear_single,
    map_smul, PointedGradedVec.whiskerRight_single,
    canonEval_app_eq_one V (mul_inv_cancel g),
    degEquiv_tensorObj_single (k := k) (Y := dualObj V) (Z := V), canonEvalLinear_single,
    degEquiv_apply_degEquiv, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
    simpleObjDegSelfEquiv_symm_apply, map_smul, hω,
    TensorProduct.smul_tmul, degEquiv_apply_degEquiv]
  have hgen : ∀ (a b c : G) (e₁ : a⁻¹ = b⁻¹) (e₂ : b = c) (e₃ : a = c)
      (φ : (dualObj V).deg a),
      degEquiv (V := dualObj V) e₂ (dualDegEquiv (V := V) e₁ φ) =
        degEquiv (V := dualObj V) e₃ φ := by
    rintro a b _ e₁ rfl _ φ; have hab := inv_injective e₁; subst hab; rfl
  rw [hgen g ((g⁻¹)⁻¹ * 1) ((g * g⁻¹)⁻¹ * g) _ _ _ _]

/-- The second zigzag identity for `canonCoev` and `canonEval`:
`(V* ⊗ coev) ≫ α⁻¹ ≫ (ev ⊗ V*) = ρ ≫ λ⁻¹`. On `f ⊗ 1` with `f ∈ (V*)_g`, only the summand
`c = g⁻¹` of the coevaluation survives, and its scalar `ω(g⁻¹, g, g⁻¹)⁻¹` cancels the value
`ω(g, g⁻¹, g)⁻¹` of the inverse associator. -/
private lemma canon_coev_eval (V : PointedGradedVec k G ω) :
    PointedGradedVec.whiskerLeft (dualObj V) (canonCoev V) ≫
        (PointedGradedVec.associator (dualObj V) V (dualObj V)).inv ≫
        PointedGradedVec.whiskerRight (canonEval V) (dualObj V) =
      (PointedGradedVec.rightUnitor (dualObj V)).hom ≫
        (PointedGradedVec.leftUnitor (dualObj V)).inv := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h f u ↦ ?_
  by_cases hh : h = g
  · subst h
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerLeft_single, associator_inv_app,
      canonCoev_app_eq_one V (inv_mul_cancel g),
      canonCoevLinear_apply, map_sum, TensorProduct.tmul_sum]
    -- Rewrite `Pi.single g` as `LinearMap.single k _ g` to distribute over the finite sum.
    change ((PointedGradedVec.whiskerRight (canonEval V) (dualObj V)).app g).hom.hom
        (assocInvLinear (dualObj V) V (dualObj V) g (LinearMap.single k _ g (∑ c : G, _))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single g⁻¹]
    · -- The summand `c = g⁻¹`.
      simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      simp_rw [canon_coev_eval_term V g f]
      rw [← Finset.smul_sum, ← pi_single_sum, ← TensorProduct.tmul_sum, smul_smul]
      simp_rw [← map_smul]
      rw [← map_sum, dual_basis_sum, omega_inv_mul_inv, rightUnitor_hom_single, map_smul,
        leftUnitor_inv_apply]
      congr 1
      have hfin : ∀ (e : G) (he : e = 1),
          Pi.single (M := fun h ↦ ((pUnit (k := k) (ω := ω)).deg h : Type (max u v)) ⊗[k]
            (dualObj V).deg (h⁻¹ * g)) e
            (degEquiv (V := pUnit) he.symm (simpleObjUnit 1) ⊗ₜ[k]
              degEquiv (V := dualObj V) (by rw [he, inv_one, one_mul]) f) =
          Pi.single (M := fun h ↦ ((pUnit (k := k) (ω := ω)).deg h : Type (max u v)) ⊗[k]
            (dualObj V).deg (h⁻¹ * g)) 1
            (simpleObjUnit 1 ⊗ₜ[k]
              degEquiv (V := dualObj V) (by rw [inv_one, one_mul]) f) := by
        rintro _ rfl; simp [degEquiv_rfl]
      exact hfin (g * g⁻¹) (mul_inv_cancel g)
    · -- The summands `c ≠ g⁻¹` are killed by the evaluation, which vanishes in degree `g c ≠ e`.
      intro c _ hc; simp only [LinearMap.single_apply]
      rw [Pi.single_smul, map_smul, TensorProduct.tmul_smul, Pi.single_smul, map_smul, map_smul,
        pi_single_sum, map_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      have hne : g * c ≠ 1 := fun h ↦ hc (eq_inv_of_mul_eq_one_right h)
      rw [degEquiv_tensorObj_single (k := k) (Y := V) (Z := dualObj V), assocInvLinear_single,
        map_smul, PointedGradedVec.whiskerRight_single, canonEval_app_ne V hne]
      simp
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
      (show h⁻¹ * g ≠ 1 from fun heq ↦ hh (by rw [← inv_mul_eq_one.mp heq]))
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

/-- The exact pairing `(V, dualObj V)` with coevaluation `canonCoev V` and evaluation
`canonEval V`. -/
@[instance_reducible]
private def canonPairing (V : PointedGradedVec k G ω) : ExactPairing V (dualObj V) where
  coevaluation' := canonCoev V
  evaluation' := canonEval V
  coevaluation_evaluation' := canon_coev_eval V
  evaluation_coevaluation' := canon_eval_coev V

/-! ### The explicit pivotal isomorphism `V ≅ V**` -/

omit [Fintype G] [DecidableEq G] in
/-- The isomorphism `V ≅ V**` onto the explicit double dual `dualObj (dualObj V)`: in degree `g`
it is `v ↦ ω(g, g⁻¹, g) · ev_v`, where `ev_v ∈ (V_g)**` is evaluation at `v`. -/
def canonPivotalIso (V : PointedGradedVec k G ω) : V ≅ dualObj (dualObj V) where
  hom := ⟨fun g ↦ fgHom <| (ω.ω g g⁻¹ g : k) •
    ((Module.evalEquiv k (V.deg g⁻¹⁻¹)).toLinearMap.comp
      (degEquiv (V := V) (inv_inv g).symm).toLinearMap)⟩
  inv := ⟨fun g ↦ fgHom <| ((ω.ω g g⁻¹ g)⁻¹ : k) •
    ((degEquiv (V := V) (inv_inv g)).toLinearMap.comp
      (Module.evalEquiv k (V.deg g⁻¹⁻¹)).symm.toLinearMap)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
    -- Unfold composition of the degree-`g` linear maps of `canonPivotalIso`.
    change (((ω.ω g g⁻¹ g)⁻¹ : k) •
      ((degEquiv (V := V) (inv_inv g)).toLinearMap.comp
        (Module.evalEquiv k (V.deg g⁻¹⁻¹)).symm.toLinearMap))
      (((ω.ω g g⁻¹ g : k) •
        ((Module.evalEquiv k (V.deg g⁻¹⁻¹)).toLinearMap.comp
          (degEquiv (V := V) (inv_inv g).symm).toLinearMap)) v) = v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
      smul_smul, mul_inv_cancel₀ (ω.ω g g⁻¹ g).ne_zero, one_smul,
      LinearEquiv.symm_apply_apply, degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply]
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun φ ↦ by
    -- Unfold composition of the degree-`g` linear maps of `canonPivotalIso`.
    change ((ω.ω g g⁻¹ g : k) •
      ((Module.evalEquiv k (V.deg g⁻¹⁻¹)).toLinearMap.comp
        (degEquiv (V := V) (inv_inv g).symm).toLinearMap))
      ((((ω.ω g g⁻¹ g)⁻¹ : k) •
        ((degEquiv (V := V) (inv_inv g)).toLinearMap.comp
          (Module.evalEquiv k (V.deg g⁻¹⁻¹)).symm.toLinearMap)) φ) = φ
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
      smul_smul, inv_mul_cancel₀ (ω.ω g g⁻¹ g).ne_zero, one_smul,
      degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]

omit [Fintype G] [DecidableEq G] in
/-- `canonPivotalIso V` sends `v ∈ V_g` to the functional `φ ↦ ω(g, g⁻¹, g) φ(v)` on
`(V_g)*`. -/
lemma canonPivotalIso_hom_apply (V : PointedGradedVec k G ω) (g : G) (v : V.deg g)
    (φ : Module.Dual k (V.deg g⁻¹⁻¹)) :
    (show Module.Dual k ((dualObj V).deg g⁻¹) from
      ((canonPivotalIso V).hom.app g).hom.hom v) φ =
      (ω.ω g g⁻¹ g : k) * φ (degEquiv (V := V) (inv_inv g).symm v) := by
  simp [canonPivotalIso, fgHom_hom_hom]

omit [Fintype G] [DecidableEq G] in
/-- The inverse of `canonPivotalIso V` sends `Φ ∈ (V_g)**` to `ω(g, g⁻¹, g)⁻¹` times the vector
representing `Φ`. -/
lemma canonPivotalIso_inv_apply (V : PointedGradedVec k G ω) (g : G)
    (Φ : (dualObj (dualObj V)).deg g) :
    ((canonPivotalIso V).inv.app g).hom.hom Φ =
      ((ω.ω g g⁻¹ g)⁻¹ : k) •
        degEquiv (V := V) (inv_inv g) ((Module.evalEquiv k (V.deg g⁻¹⁻¹)).symm Φ) := by
  simp [canonPivotalIso, fgHom_hom_hom]

/-! ### Comparison with the duals chosen by the rigid structure -/

/-- The comparison `Vᘁ ≅ dualObj V` between the right dual chosen by the rigid structure and the
explicit dual `(V*)_g = (V_{g⁻¹})*`: the unique isomorphism intertwining `ε_ V Vᘁ` with
`canonEval V`. -/
def dualCmp (V : PointedGradedVec k G ω) : Vᘁ ≅ dualObj V :=
  rightDualIso HasRightDual.exact (canonPairing V)

/-- `dualCmp V` intertwines the evaluation `ε_ V Vᘁ` with `canonEval V`. -/
lemma dualCmp_hom_eval (V : PointedGradedVec k G ω) :
    (dualCmp V).hom ▷ V ≫ canonEval V = ε_ V Vᘁ :=
  rightDualIso_hom_whiskerRight_evaluation HasRightDual.exact (canonPairing V)

/-- The inverse of `dualCmp V` intertwines `canonEval V` with the evaluation `ε_ V Vᘁ`. -/
lemma dualCmp_inv_eval (V : PointedGradedVec k G ω) :
    (dualCmp V).inv ▷ V ≫ ε_ V Vᘁ = canonEval V :=
  rightDualIso_inv_whiskerRight_evaluation HasRightDual.exact (canonPairing V)

/-- `dualCmp V` intertwines the coevaluation `η_ V Vᘁ` with `canonCoev V`. -/
lemma dualCmp_hom_coev (V : PointedGradedVec k G ω) :
    η_ V Vᘁ ≫ V ◁ (dualCmp V).hom = canonCoev V := by
  have h := coevaluation_comp_rightMate (canonPairing V) HasRightDual.exact (𝟙 V)
  rw [← rightDualIso_hom] at h
  exact h.trans (by simp only [id_whiskerRight, Category.comp_id]; rfl)

/-- The comparison `Vᘁᘁ ≅ dualObj (dualObj V)` between the double dual chosen by the rigid
structure and the explicit double dual `(V**)_g = (V_g)**`. It is defined by the exact pairing
`(Vᘁ, dualObj (dualObj V))` obtained from that of `dualObj V` by transport along `dualCmp V`. -/
def doubleDualCmp (V : PointedGradedVec k G ω) :
    ((Vᘁ : PointedGradedVec k G ω)ᘁ : PointedGradedVec k G ω) ≅ dualObj (dualObj V) :=
  @rightDualIso _ _ _ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ : PointedGradedVec k G ω)
    (dualObj (dualObj V)) HasRightDual.exact
    (@exactPairingCongrLeft _ _ _ Vᘁ (dualObj V) (dualObj (dualObj V))
      (canonPairing (dualObj V)) (dualCmp V))

/-- The inverse of `doubleDualCmp V` intertwines the evaluation `ε_ Vᘁ Vᘁᘁ` with
`canonEval (dualObj V)`, up to `dualCmp V` on the other tensor factor. -/
lemma doubleDualCmp_inv_eval (V : PointedGradedVec k G ω) :
    (doubleDualCmp V).inv ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) =
      dualObj (dualObj V) ◁ (dualCmp V).hom ≫ canonEval (dualObj V) :=
  rightDualIso_inv_whiskerRight_evaluation (HasRightDual.exact (X := Vᘁ))
    (@exactPairingCongrLeft _ _ _ Vᘁ (dualObj V) (dualObj (dualObj V))
      (canonPairing (dualObj V)) (dualCmp V))

/-- `doubleDualCmp V` intertwines the coevaluation `η_ Vᘁ Vᘁᘁ` with `canonCoev (dualObj V)`, up
to `dualCmp V` on the other tensor factor. -/
lemma doubleDualCmp_hom_coev (V : PointedGradedVec k G ω) :
    η_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) ≫ Vᘁ ◁ (doubleDualCmp V).hom =
      canonCoev (dualObj V) ≫ (dualCmp V).inv ▷ dualObj (dualObj V) := by
  let p2 := @exactPairingCongrLeft _ _ _ Vᘁ (dualObj V) (dualObj (dualObj V))
    (canonPairing (dualObj V)) (dualCmp V)
  have h := coevaluation_comp_rightMate p2 (HasRightDual.exact (X := Vᘁ)) (𝟙 Vᘁ)
  rw [← rightDualIso_hom] at h
  exact h.trans (by
    simp only [p2, exactPairingCongrLeft_coevaluation, id_whiskerRight, Category.comp_id]; rfl)

/-! ### Naturality -/

omit [Fintype G] [DecidableEq G] in
/-- The transpose `f* : W* ⟶ V*` of `f : V ⟶ W` on explicit duals: in degree `g` it is the
transpose of `f_{g⁻¹}`. -/
private def canonDualMap {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    dualObj W ⟶ dualObj V where
  app g := fgHom ((f.app g⁻¹).hom.hom.dualMap)

/-- `ev_V ∘ (f* ⊗ V) = ev_W ∘ (W* ⊗ f)`: the transpose is the mate of `f` for the explicit
pairings. -/
private lemma canonDualMap_eval {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    canonDualMap f ▷ V ≫ canonEval V = dualObj W ◁ f ≫ canonEval W := by
  -- Unfold `MonoidalCategory` whiskerings to `PointedGradedVec` whiskerings.
  change PointedGradedVec.whiskerRight (canonDualMap f) V ≫ canonEval V =
    PointedGradedVec.whiskerLeft (dualObj W) f ≫ canonEval W
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h φ v ↦ ?_
  by_cases hg : g = 1
  · subst hg
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerRight_single, PointedGradedVec.whiskerLeft_single,
      canonEval_app_eq_one V rfl, canonEval_app_eq_one W rfl,
      degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      canonEvalLinear_single, canonEvalLinear_single]
    congr 1
    -- Unfold `canonDualMap` as `LinearMap.dualMap`.
    change φ ((f.app h⁻¹).hom.hom (degEquiv (V := V) (mul_one h⁻¹) v)) =
      φ (degEquiv (V := W) (mul_one h⁻¹) ((f.app (h⁻¹ * 1)).hom.hom v))
    exact congrArg φ (degEquiv_naturality f (mul_one h⁻¹) v)
  · simp [canonEval, degOneHom_app_ne _ hg]

/-- Under the comparisons `dualCmp`, the right adjoint mate `fᘁ` is the transpose `f*`. -/
private lemma dualCmp_naturality {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    fᘁ ≫ (dualCmp V).hom = (dualCmp W).hom ≫ canonDualMap f := by
  apply @rightHom_ext _ _ _ V (dualObj V) _ (canonPairing V)
  -- Unfold `canonPairing V` evaluation to `canonEval V`.
  change (fᘁ ≫ (dualCmp V).hom) ▷ V ≫ canonEval V =
    ((dualCmp W).hom ≫ canonDualMap f) ▷ V ≫ canonEval V
  calc (fᘁ ≫ (dualCmp V).hom) ▷ V ≫ canonEval V
      = fᘁ ▷ V ≫ (dualCmp V).hom ▷ V ≫ canonEval V := by rw [comp_whiskerRight, Category.assoc]
    _ = fᘁ ▷ V ≫ ε_ V Vᘁ := by rw [dualCmp_hom_eval]
    _ = Wᘁ ◁ f ≫ ε_ W Wᘁ := rightAdjointMate_comp_evaluation f
    _ = Wᘁ ◁ f ≫ (dualCmp W).hom ▷ W ≫ canonEval W := by rw [dualCmp_hom_eval]
    _ = (dualCmp W).hom ▷ V ≫ dualObj W ◁ f ≫ canonEval W := by rw [whisker_exchange_assoc]
    _ = (dualCmp W).hom ▷ V ≫ canonDualMap f ▷ V ≫ canonEval V := by rw [← canonDualMap_eval]
    _ = ((dualCmp W).hom ≫ canonDualMap f) ▷ V ≫ canonEval V := by
          rw [comp_whiskerRight, Category.assoc]

omit [Fintype G] [DecidableEq G] in
/-- `canonPivotalIso` is natural with respect to the double transpose `f**`. -/
private lemma canonPivotalIso_naturality {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    f ≫ (canonPivotalIso W).hom = (canonPivotalIso V).hom ≫ canonDualMap (canonDualMap f) := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ LinearMap.ext fun φ ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [canonPivotalIso_hom_apply]
  -- Unfold `canonDualMap (canonDualMap f)` on the right-hand side.
  change (ω.ω g g⁻¹ g : k) * φ (degEquiv (V := W) (inv_inv g).symm ((f.app g).hom.hom v)) =
    ((canonPivotalIso V).hom.app g).hom.hom v (φ.comp ((f.app g⁻¹⁻¹).hom.hom))
  rw [canonPivotalIso_hom_apply, LinearMap.comp_apply]
  rw [degEquiv_naturality]

/-! ### The pivotal isomorphism `φ_V : V ≅ Vᘁᘁ` -/

/-- The component `φ_V : V ≅ Vᘁᘁ` of the pivotal structure of `Vec_G^ω`: the explicit
isomorphism `v ↦ ω(g, g⁻¹, g) · ev_v` of `canonPivotalIso V`, followed by the comparison with the
double dual chosen by the rigid structure. -/
def pointedPivotalIsoApp (V : PointedGradedVec k G ω) :
    V ≅ ((Vᘁ : PointedGradedVec k G ω)ᘁ : PointedGradedVec k G ω) :=
  canonPivotalIso V ≪≫ (doubleDualCmp V).symm

/-- `φ_V` is `canonPivotalIso V` followed by the inverse of the comparison `doubleDualCmp V`. -/
theorem pointedPivotalIsoApp_hom (V : PointedGradedVec k G ω) :
    (pointedPivotalIsoApp V).hom = (canonPivotalIso V).hom ≫ (doubleDualCmp V).inv := by
  unfold pointedPivotalIsoApp; rfl

/-- `φ_V⁻¹` is the comparison `doubleDualCmp V` followed by the inverse of `canonPivotalIso V`. -/
theorem pointedPivotalIsoApp_inv (V : PointedGradedVec k G ω) :
    (pointedPivotalIsoApp V).inv = (doubleDualCmp V).hom ≫ (canonPivotalIso V).inv := by
  unfold pointedPivotalIsoApp; rfl

/-- The pairing of `φ_V` against `Vᘁ` in terms of the explicit maps. A morphism into `Vᘁᘁ` is
determined by this pairing (`rightHom_ext`), so this is how every identity about `φ_V` is
reduced to one about `canonPivotalIso V`. -/
private lemma pointedPivotalIsoApp_hom_eval (V : PointedGradedVec k G ω) :
    (pointedPivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) =
      (canonPivotalIso V).hom ▷ Vᘁ ≫ dualObj (dualObj V) ◁ (dualCmp V).hom ≫
        canonEval (dualObj V) := by
  simp only [pointedPivotalIsoApp_hom, comp_whiskerRight, Category.assoc, doubleDualCmp_inv_eval]

/-- Naturality of `φ`: `f ≫ φ_W = φ_V ≫ fᘁᘁ`. After pairing against `Wᘁ`, both sides are
computed with the explicit maps, and the statement becomes `canonPivotalIso_naturality`. -/
private lemma pointedPivotalIsoApp_naturality {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    f ≫ (pointedPivotalIsoApp W).hom = (pointedPivotalIsoApp V).hom ≫ fᘁᘁ := by
  apply rightHom_ext (X := Wᘁ) (Y := ((Wᘁ : PointedGradedVec k G ω)ᘁ))
  calc (f ≫ (pointedPivotalIsoApp W).hom) ▷ Wᘁ ≫ ε_ Wᘁ ((Wᘁ : PointedGradedVec k G ω)ᘁ)
      = (f ≫ (canonPivotalIso W).hom) ▷ Wᘁ ≫ dualObj (dualObj W) ◁ (dualCmp W).hom ≫
          canonEval (dualObj W) := by
          rw [comp_whiskerRight, Category.assoc, pointedPivotalIsoApp_hom_eval,
            ← comp_whiskerRight_assoc]
    _ = ((canonPivotalIso V).hom ≫ canonDualMap (canonDualMap f)) ▷ Wᘁ ≫
          dualObj (dualObj W) ◁ (dualCmp W).hom ≫ canonEval (dualObj W) := by
          rw [canonPivotalIso_naturality]
    _ = (canonPivotalIso V).hom ▷ Wᘁ ≫ dualObj (dualObj V) ◁ (dualCmp W).hom ≫
          (canonDualMap (canonDualMap f) ▷ dualObj W ≫ canonEval (dualObj W)) := by
          rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    _ = (canonPivotalIso V).hom ▷ Wᘁ ≫ dualObj (dualObj V) ◁ (dualCmp W).hom ≫
          (dualObj (dualObj V) ◁ canonDualMap f ≫ canonEval (dualObj V)) := by
          rw [canonDualMap_eval]
    _ = (canonPivotalIso V).hom ▷ Wᘁ ≫ dualObj (dualObj V) ◁ (fᘁ ≫ (dualCmp V).hom) ≫
          canonEval (dualObj V) := by
          rw [dualCmp_naturality, whiskerLeft_comp, Category.assoc]
    _ = V ◁ fᘁ ≫ (canonPivotalIso V).hom ▷ Vᘁ ≫ dualObj (dualObj V) ◁ (dualCmp V).hom ≫
          canonEval (dualObj V) := by
          rw [whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]
    _ = V ◁ fᘁ ≫ (pointedPivotalIsoApp V).hom ▷ Vᘁ ≫
          ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) := by rw [pointedPivotalIsoApp_hom_eval]
    _ = (pointedPivotalIsoApp V).hom ▷ Wᘁ ≫ ((Vᘁ : PointedGradedVec k G ω)ᘁ) ◁ fᘁ ≫
          ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) := by rw [whisker_exchange_assoc]
    _ = ((pointedPivotalIsoApp V).hom ≫ fᘁᘁ) ▷ Wᘁ ≫ ε_ Wᘁ ((Wᘁ : PointedGradedVec k G ω)ᘁ) := by
          rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]

/-- The pivotal structure `φ : 𝟭 ≅ (-)ᘁᘁ` of `Vec_G^ω`, with components
`pointedPivotalIsoApp V`. -/
def pointedPivotalIso :
    𝟭 (PointedGradedVec k G ω) ≅ doubleRightDualFunctor (PointedGradedVec k G ω) :=
  NatIso.ofComponents pointedPivotalIsoApp fun f ↦ pointedPivotalIsoApp_naturality f

/-! ### Monoidality: the unit -/

/-- The identification `(δ_e)* ≅ δ_e` determined by the explicit pairing of the unit with its
dual: it sends a functional `φ` on `(δ_e)_e = k` to `φ(1)`. -/
private lemma rightDualIso_canonPairing_unit_hom :
    (rightDualIso (canonPairing (𝟙_ (PointedGradedVec k G ω))) exactPairingUnit).hom =
      degOneHom ((simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.toLinearMap.comp
        (LinearMap.applyₗ (degEquiv (V := pUnit) inv_one.symm
          (simpleObjUnit (k := k) (ω := ω) 1)))) := by
  let I : PointedGradedVec k G ω := 𝟙_ (PointedGradedVec k G ω)
  apply @rightHom_ext _ _ _ I I _ exactPairingUnit
  rw [rightDualIso_hom_whiskerRight_evaluation (canonPairing I) exactPairingUnit]
  symm
  -- Unfold `MonoidalCategory` whiskering and right unitor on `pUnit`.
  change PointedGradedVec.whiskerRight _ pUnit ≫ (PointedGradedVec.rightUnitor pUnit).hom =
    canonEval pUnit
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h φ u ↦ ?_
  by_cases hg : g = 1
  · subst hg
    by_cases hh : h = 1
    · subst hh
      simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [PointedGradedVec.whiskerRight_single, rightUnitor_hom_single,
        degOneHom_app_eq_one _ rfl, degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply,
        LinearEquiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.applyₗ_apply_apply,
        canonEval_app_eq_one pUnit rfl, degEquiv_rfl, degEquiv_rfl,
        LinearEquiv.refl_apply, LinearEquiv.refl_apply, canonEvalLinear_single]
      have hu : degEquiv (V := pUnit) (mul_one (1 : G)⁻¹) u =
          simpleObjDegSelfEquiv (k := k) (ω := ω) 1
            (degEquiv (V := pUnit) (show (1 : G)⁻¹ * 1 = 1 by simp) u) •
            degEquiv (V := pUnit) inv_one.symm (simpleObjUnit (k := k) (ω := ω) 1) := by
        apply (degEquiv (V := pUnit) inv_one).injective
        apply (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).injective
        rw [map_smul, map_smul, degEquiv_apply_degEquiv, degEquiv_apply_degEquiv, degEquiv_rfl,
          LinearEquiv.refl_apply, simpleObjDegSelfEquiv_unit, smul_eq_mul]
        exact (_root_.mul_one _).symm
      rw [hu, map_smul, map_smul, simpleObjDegSelfEquiv_symm_apply, smul_smul, mul_comm,
        ← smul_smul]
    · have hne : h⁻¹ * 1 ≠ 1 := fun h1 ↦ hh (by simpa using h1)
      have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hne
      have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hg
    exact Subsingleton.elim _ _

/-- Unit compatibility for the explicit pivotal isomorphism: pairing `φ_{δ_e}` against `(δ_e)*`
is the identification `(δ_e)* ≅ δ_e` followed by the unitor. On `u ⊗ φ` both sides are `u φ(1)`,
because `ω(e, e, e) = 1`. -/
private lemma canonPivotalIso_unit_eval :
    PointedGradedVec.whiskerRight (canonPivotalIso (pUnit (k := k) (ω := ω))).hom
        (dualObj pUnit) ≫ canonEval (dualObj pUnit) =
      PointedGradedVec.whiskerLeft pUnit
        (rightDualIso (canonPairing (𝟙_ (PointedGradedVec k G ω))) exactPairingUnit).hom ≫
        (PointedGradedVec.rightUnitor pUnit).hom := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u φ ↦ ?_
  by_cases hg : g = 1
  · subst hg
    by_cases hh : h = 1
    · subst hh
      simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      have hω1 : (ω.ω 1 1⁻¹ 1 : k) = 1 := by rw [inv_one, ω.one_mid, Units.val_one]
      rw [PointedGradedVec.whiskerRight_single, PointedGradedVec.whiskerLeft_single,
        rightDualIso_canonPairing_unit_hom, rightUnitor_hom_single,
        canonEval_app_eq_one (dualObj pUnit) rfl, degEquiv_rfl, degEquiv_rfl,
        LinearEquiv.refl_apply, LinearEquiv.refl_apply, canonEvalLinear_single,
        degOneHom_app_eq_one _ (show (1 : G)⁻¹ * 1 = 1 by simp),
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.applyₗ_apply_apply,
        degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
        LinearEquiv.apply_symm_apply, canonPivotalIso_hom_apply, hω1,
        one_mul, simpleObjDegSelfEquiv_symm_apply]
      -- Both sides are `u φ(1)`: write `u` as a multiple of the unit vector.
      have hu : u = simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u •
          simpleObjUnit (k := k) (ω := ω) 1 := by
        rw [← simpleObjDegSelfEquiv_symm_apply, LinearEquiv.symm_apply_apply]
      rw [dualObj_degEquiv_apply, dualObj_degEquiv_apply, degEquiv_apply_degEquiv,
        degEquiv_apply_degEquiv]
      conv_lhs => rw [hu]
      rw [map_smul, map_smul, smul_eq_mul, mul_comm, mul_smul, ← hu]
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
      have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hg
    exact Subsingleton.elim _ _

/-- Unit compatibility of the pivotal structure: `φ_{δ_e}` is the unit comparison `ε` of the
double dual functor. Both sides are paired against `(δ_e)ᘁ`, and the comparison of `(δ_e)ᘁ` with
`δ_e` is factored through the explicit dual `dualObj pUnit`. -/
private lemma pointedPivotalIso_unit :
    (pointedPivotalIso (k := k) (G := G) (ω := ω)).hom.app (𝟙_ (PointedGradedVec k G ω)) =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor (PointedGradedVec k G ω)) := by
  let I : PointedGradedVec k G ω := 𝟙_ (PointedGradedVec k G ω)
  have : HasRightDual I := RightRigidCategory.rightDual I
  apply rightHom_ext (X := (RightRigidCategory.rightDual I).rightDual)
    (Y := ((RightRigidCategory.rightDual I).rightDual)ᘁ)
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate]
  -- The pairing of `ε` against `Iᘁ` is the comparison `Iᘁ ≅ I` followed by the unitor.
  have hR : ((rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit).inv ≫
      @rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual I)
        (rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit).hom) ▷
        (RightRigidCategory.rightDual I).rightDual ≫
      ε_ (RightRigidCategory.rightDual I).rightDual _ =
      (I ◁ (rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit).hom) ≫
        (ρ_ I).hom := by
    rw [comp_whiskerRight, Category.assoc]
    have hmate := @rightAdjointMate_comp_evaluation _ _ _ _ _
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual I)
      (rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit).hom
    rw [hmate, ← whisker_exchange_assoc]
    have hev := rightDualIso_inv_whiskerRight_evaluation
      (RightRigidCategory.rightDual I).exact exactPairingUnit
    rw [hev]
    rfl
  -- The comparison `Iᘁ ≅ I` factors through the explicit dual of the unit.
  have hcmp : (rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit).hom =
      (dualCmp I).hom ≫ (rightDualIso (canonPairing I) exactPairingUnit).hom := by
    apply @rightHom_ext _ _ _ I I _ exactPairingUnit
    rw [comp_whiskerRight, Category.assoc,
      rightDualIso_hom_whiskerRight_evaluation (canonPairing I) exactPairingUnit,
      rightDualIso_hom_whiskerRight_evaluation (RightRigidCategory.rightDual I).exact
        exactPairingUnit]
    exact (dualCmp_hom_eval I).symm
  -- Unfold `(pointedPivotalIso).hom.app I` to `(pointedPivotalIsoApp I).hom`.
  change (pointedPivotalIsoApp I).hom ▷ _ ≫ _ = _
  rw [hR, pointedPivotalIsoApp_hom_eval, hcmp, whiskerLeft_comp, Category.assoc,
    ← whisker_exchange_assoc]
  exact congrArg _ canonPivotalIso_unit_eval

/-! ### Monoidality: tensor products -/

/-- The evaluation of the tensor product of two exact pairings, with the associators explicit:
contract the inner pair `(X₁, Y₁)` first, then the outer pair `(X₂, Y₂)`. -/
private lemma eval_tensor_eq_assoc {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫
        Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]; monoidal

/-- If `f` is the mate of `h₁` and `g` is the mate of `h₂`, then `g ⊗ f` is the mate of `h₁ ⊗ h₂`
for the tensor product pairings. -/
private lemma eval_tensor_congr_abstract {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' C₁ C₁' D D' : C}
    [pA : ExactPairing A A'] [pB : ExactPairing B B']
    [pC : ExactPairing C₁ C₁'] [pD : ExactPairing D D']
    (f : C₁' ⟶ A') (g : D' ⟶ B') (h₁ : A ⟶ C₁) (h₂ : B ⟶ D)
    (hf : f ▷ A ≫ ε_ A A' = C₁' ◁ h₁ ≫ ε_ C₁ C₁')
    (hg : g ▷ B ≫ ε_ B B' = D' ◁ h₂ ≫ ε_ D D') :
    (g ⊗ₘ f) ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) (B' ⊗ A') =
      (D' ⊗ C₁') ◁ (h₁ ⊗ₘ h₂) ≫ ε_ (C₁ ⊗ D) (D' ⊗ C₁') := by
  calc (g ⊗ₘ f) ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) (B' ⊗ A')
      = 𝟙 _ ⊗≫ (g ▷ ((C₁' ⊗ A) ⊗ B) ≫ B' ◁ ((f ▷ A ≫ ε_ A A') ▷ B)) ⊗≫ ε_ B B' := by
          rw [tensorHom_def, ExactPairing.tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ ((C₁' ⊗ A) ⊗ B) ≫ B' ◁ ((C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ B)) ⊗≫ ε_ B B' := by
          rw [hf]
    _ = 𝟙 _ ⊗≫ (D' ◁ ((C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ B) ≫ g ▷ (𝟙_ _ ⊗ B)) ⊗≫ ε_ B B' := by
          rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ D' ◁ ((C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ B) ⊗≫ (g ▷ B ≫ ε_ B B') := by
          monoidal
    _ = 𝟙 _ ⊗≫ D' ◁ ((C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ B) ⊗≫ (D' ◁ h₂ ≫ ε_ D D') := by
          rw [hg]
    _ = 𝟙 _ ⊗≫ D' ◁ ((C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ B ≫ (𝟙_ _) ◁ h₂) ⊗≫ ε_ D D' := by
          monoidal
    _ = 𝟙 _ ⊗≫ D' ◁ ((C₁' ⊗ A) ◁ h₂ ≫ (C₁' ◁ h₁ ≫ ε_ C₁ C₁') ▷ D) ⊗≫ ε_ D D' := by
          rw [whisker_exchange]
    _ = (D' ⊗ C₁') ◁ (h₁ ⊗ₘ h₂) ≫ ε_ (C₁ ⊗ D) (D' ⊗ C₁') := by
          rw [tensorHom_def', ExactPairing.tensor_evaluation]; monoidal

/-- The identification `Y* ⊗ X* ⟶ (X ⊗ Y)*` of explicit duals: the unique morphism
intertwining the tensor product of the pairings of `X` and `Y` with the pairing of `X ⊗ Y`. -/
private def canonTensorDualInv (X Y : PointedGradedVec k G ω) :
    pTensor (dualObj Y) (dualObj X) ⟶ dualObj (pTensor X Y) :=
  (rightDualIso (@ExactPairing.tensor _ _ _ X Y (dualObj X) (dualObj Y)
    (canonPairing X) (canonPairing Y)) (canonPairing (pTensor X Y))).hom

/-- `canonTensorDualInv X Y` intertwines `canonEval (X ⊗ Y)` with the evaluation of the tensor
product pairing. -/
private lemma canonTensorDualInv_eval (X Y : PointedGradedVec k G ω) :
    canonTensorDualInv X Y ▷ (X ⊗ Y) ≫ canonEval (X ⊗ Y) =
      @ExactPairing.evaluation _ _ _ (X ⊗ Y) (dualObj Y ⊗ dualObj X)
        (@ExactPairing.tensor _ _ _ X Y (dualObj X) (dualObj Y)
          (canonPairing X) (canonPairing Y)) :=
  rightDualIso_hom_whiskerRight_evaluation _ _

/-- The pairing of `canonTensorDualInv X Y (δ_c ψ ⊗ φ)` with `δ_a x ⊗ y`: evaluate `φ` against `x`
with `canonEval X`, remove the resulting unit with `λ_Y`, and evaluate `ψ` on the result. The two
values of `ω` come from the associators `α_{Y*, X*, X ⊗ Y}` and `α_{X*, X, Y}⁻¹` in the evaluation
of the tensor product pairing. -/
private lemma canonTensorDualInv_apply (X Y : PointedGradedVec k G ω)
    (g c a : G) (ψ : (dualObj Y).deg c) (φ : (dualObj X).deg (c⁻¹ * g))
    (x : X.deg a) (y : Y.deg (a⁻¹ * g⁻¹)) :
    ((canonTensorDualInv X Y).app g).hom.hom (Pi.single c (ψ ⊗ₜ[k] φ))
      (Pi.single a (x ⊗ₜ[k] y)) =
      (ω.ω c (c⁻¹ * g) g⁻¹ : k) * ((ω.ω (c⁻¹ * g) a (a⁻¹ * g⁻¹) : k)⁻¹ *
        ψ (degEquiv (V := Y) (mul_one c⁻¹)
          (((PointedGradedVec.leftUnitor Y).hom.app (c⁻¹ * 1)).hom.hom
            (Pi.single (c⁻¹ * g * a)
              (((canonEval X).app (c⁻¹ * g * a)).hom.hom
                  (Pi.single (c⁻¹ * g) (φ ⊗ₜ[k] degEquiv (V := X) (by group) x)) ⊗ₜ[k]
                degEquiv (V := Y) (by group) y))))) := by
  have hev : PointedGradedVec.whiskerRight (canonTensorDualInv X Y) (pTensor X Y) ≫
      canonEval (pTensor X Y) =
      (PointedGradedVec.associator (dualObj Y) (dualObj X) (pTensor X Y)).hom ≫
        PointedGradedVec.whiskerLeft (dualObj Y)
          (PointedGradedVec.associator (dualObj X) X Y).inv ≫
        PointedGradedVec.whiskerLeft (dualObj Y) (PointedGradedVec.whiskerRight (canonEval X) Y) ≫
        PointedGradedVec.whiskerLeft (dualObj Y) (PointedGradedVec.leftUnitor Y).hom ≫
        canonEval Y :=
    (canonTensorDualInv_eval X Y).trans (@eval_tensor_eq_assoc _ _ _ X Y (dualObj X) (dualObj Y)
      (canonPairing X) (canonPairing Y))
  -- Evaluate both sides of `hev` on `δ_g (δ_c (ψ ⊗ φ) ⊗ δ_a (x ⊗ y))`. On the left this is the
  -- pairing to be computed.
  have hev' := congrArg (fun m : pTensor (pTensor (dualObj Y) (dualObj X)) (pTensor X Y) ⟶ pUnit ↦
    simpleObjDegSelfEquiv (k := k) (ω := ω) 1
      ((m.app 1).hom.hom (Pi.single g
        (Pi.single c (ψ ⊗ₜ[k] φ) ⊗ₜ[k]
          degEquiv (V := pTensor X Y) (show g⁻¹ = g⁻¹ * 1 by rw [mul_one])
            (Pi.single a (x ⊗ₜ[k] y)))))) hev
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at hev'
  rw [PointedGradedVec.whiskerRight_single, canonEval_app_eq_one (pTensor X Y) rfl,
    degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
    canonEvalLinear_single, LinearEquiv.apply_symm_apply, degEquiv_apply_degEquiv,
    degEquiv_rfl, LinearEquiv.refl_apply] at hev'
  rw [hev']
  have hω₁ : (ω.ω c (c⁻¹ * g) (g⁻¹ * 1) : k) = ω.ω c (c⁻¹ * g) g⁻¹ := by rw [mul_one]
  have hω₂ : (ω.ω (c⁻¹ * g) a (a⁻¹ * ((c⁻¹ * g)⁻¹ * (c⁻¹ * 1))) : k) =
      ω.ω (c⁻¹ * g) a (a⁻¹ * g⁻¹) := by
    congr 2; group
  rw [associator_hom_app, assocHomLinear_single, map_smul, map_smul, map_smul,
    map_smul, map_smul, PointedGradedVec.whiskerLeft_single, associator_inv_app,
    degEquiv_tensorObj_single (k := k) (Y := X) (Z := Y),
    degEquiv_tensorObj_single (k := k) (Y := X) (Z := Y),
    assocInvLinear_single, TensorProduct.tmul_smul, Pi.single_smul,
    map_smul, map_smul, map_smul, map_smul, PointedGradedVec.whiskerLeft_single,
    PointedGradedVec.whiskerRight_single, PointedGradedVec.whiskerLeft_single,
    canonEval_app_eq_one Y rfl, degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply,
    LinearEquiv.refl_apply, canonEvalLinear_single, LinearEquiv.apply_symm_apply, hω₁, hω₂,
    smul_eq_mul, smul_eq_mul]
  simp only [degEquiv_apply_degEquiv]

/-- The pairing of `canonTensorDualInv X Y (δ_c ψ ⊗ φ)` with `δ_a x ⊗ y` when the degrees match
(`c⁻¹ g a = e`, so that `φ` and `x`, and then `ψ` and `y`, can be paired):
`ω(c, c⁻¹g, g⁻¹) ω(c⁻¹g, a, a⁻¹g⁻¹)⁻¹ ψ(y) φ(x)`. -/
private lemma canonTensorDualInv_apply_eq (X Y : PointedGradedVec k G ω)
    (g c a : G) (ψ : (dualObj Y).deg c) (φ : (dualObj X).deg (c⁻¹ * g))
    (h : c⁻¹ * g * a = 1) (x : X.deg a) (y : Y.deg (a⁻¹ * g⁻¹)) :
    ((canonTensorDualInv X Y).app g).hom.hom (Pi.single c (ψ ⊗ₜ[k] φ))
      (Pi.single a (x ⊗ₜ[k] y)) =
      (ω.ω c (c⁻¹ * g) g⁻¹ : k) * (ω.ω (c⁻¹ * g) a (a⁻¹ * g⁻¹) : k)⁻¹ *
        ψ (degEquiv (V := Y) (by rw [eq_inv_of_mul_eq_one_right h]; group) y) *
        φ (degEquiv (V := X) (eq_inv_of_mul_eq_one_right h) x) := by
  -- `λ_Y (δ_e 1 ⊗ z) = z` for a degree `e` equal to the identity.
  have hlu : ∀ (e : G) (he : e = 1) (z : Y.deg (e⁻¹ * (c⁻¹ * 1))),
      ((PointedGradedVec.leftUnitor Y).hom.app (c⁻¹ * 1)).hom.hom
        (Pi.single (M := fun h ↦ ((pUnit (k := k) (ω := ω)).deg h : Type (max u v)) ⊗[k]
          Y.deg (h⁻¹ * (c⁻¹ * 1))) e
          (degEquiv (V := pUnit) he.symm (simpleObjUnit 1) ⊗ₜ[k] z)) =
      degEquiv (V := Y) (by rw [he, inv_one, one_mul]) z := by
    rintro _ rfl z
    rw [leftUnitor_hom_single, degEquiv_rfl, LinearEquiv.refl_apply, simpleObjDegSelfEquiv_unit,
      one_smul]
  rw [canonTensorDualInv_apply, canonEval_app_eq_one X h,
    degEquiv_tensorObj_single (k := k) (Y := dualObj X) (Z := X),
    canonEvalLinear_single, simpleObjDegSelfEquiv_symm_apply, map_smul,
    ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul, map_smul, hlu _ h,
    smul_eq_mul]
  simp only [degEquiv_apply_degEquiv]
  ring

/-- The pairing of `canonTensorDualInv X Y (δ_c ψ ⊗ φ)` with `δ_a x ⊗ y` vanishes when the degrees
do not match. -/
private lemma canonTensorDualInv_apply_ne (X Y : PointedGradedVec k G ω)
    (g c a : G) (ψ : (dualObj Y).deg c) (φ : (dualObj X).deg (c⁻¹ * g))
    (hne : c⁻¹ * g * a ≠ 1) (x : X.deg a) (y : Y.deg (a⁻¹ * g⁻¹)) :
    ((canonTensorDualInv X Y).app g).hom.hom (Pi.single c (ψ ⊗ₜ[k] φ))
      (Pi.single a (x ⊗ₜ[k] y)) = 0 := by
  rw [canonTensorDualInv_apply, canonEval_app_ne X hne]
  simp

/-- The comparison `dualCmp (X ⊗ Y)` factors as the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`,
then `dualCmp Y ⊗ dualCmp X`, then `canonTensorDualInv X Y`. -/
private lemma dualCmp_tensor_eq (X Y : PointedGradedVec k G ω) :
    (dualCmp (X ⊗ Y)).hom =
      (rightDualTensorIso X Y).hom ≫ ((dualCmp Y).hom ⊗ₘ (dualCmp X).hom) ≫
        canonTensorDualInv X Y := by
  apply @rightHom_ext _ _ _ (X ⊗ Y) (dualObj (X ⊗ Y)) _ (canonPairing (X ⊗ Y))
  -- Unfold `canonPairing (X ⊗ Y)` evaluation to `canonEval (X ⊗ Y)`.
  change (dualCmp (X ⊗ Y)).hom ▷ (X ⊗ Y) ≫ canonEval (X ⊗ Y) =
    ((rightDualTensorIso X Y).hom ≫ ((dualCmp Y).hom ⊗ₘ (dualCmp X).hom) ≫
      canonTensorDualInv X Y) ▷ (X ⊗ Y) ≫ canonEval (X ⊗ Y)
  rw [dualCmp_hom_eval, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    canonTensorDualInv_eval]
  have hE := @eval_tensor_congr_abstract _ _ _ X (dualObj X) Y (dualObj Y) X Xᘁ Y Yᘁ
    (canonPairing X) (canonPairing Y)
    (HasRightDual.exact (X := X)) (HasRightDual.exact (X := Y))
    (dualCmp X).hom (dualCmp Y).hom (𝟙 X) (𝟙 Y)
    (by rw [whiskerLeft_id, Category.id_comp]; exact dualCmp_hom_eval X)
    (by rw [whiskerLeft_id, Category.id_comp]; exact dualCmp_hom_eval Y)
  rw [id_tensorHom_id, whiskerLeft_id, Category.id_comp] at hE
  rw [hE, rightDualTensorIso_hom_whiskerRight_evaluation]

/-- Monoidality of the explicit pivotal isomorphism: under the identifications
`(X ⊗ Y)* ≅ Y* ⊗ X*` and `(Y* ⊗ X*)* ≅ X** ⊗ Y**` given by `canonTensorDualInv`, the isomorphism
`φ_{X ⊗ Y}` is `φ_X ⊗ φ_Y`. Pairing both sides on `δ_a x ⊗ y` against `δ_c ψ ⊗ φ`, with `y` in
degree `b = a⁻¹g`, gives zero unless `c = b⁻¹`, and then the two sides are `ψ(y) φ(x)` times

`ω(g, g⁻¹, g) ω(b⁻¹, a⁻¹, g) ω(a⁻¹, a, b)⁻¹` and
`ω(a, b, g⁻¹) ω(b, b⁻¹, a⁻¹)⁻¹ ω(a, a⁻¹, a) ω(b, b⁻¹, b)`,

which agree by `pivotal_cocycle_mul`. -/
private lemma canonPivotalIso_tensor_compat (X Y : PointedGradedVec k G ω) :
    (canonPivotalIso (pTensor X Y)).hom ≫ canonDualMap (canonTensorDualInv X Y) =
      (PointedGradedVec.whiskerRight (canonPivotalIso X).hom Y ≫
        PointedGradedVec.whiskerLeft (dualObj (dualObj X)) (canonPivotalIso Y).hom) ≫
      canonTensorDualInv (dualObj Y) (dualObj X) := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun a x y ↦ ?_
  refine LinearMap.ext fun z ↦ ULift.up.inj (LinearMap.congr_fun
    (pi_tensor_hom_ext (T := ULift.{v} k)
      (φ := ULift.moduleEquiv.symm.toLinearMap.comp _)
      (ψ := ULift.moduleEquiv.symm.toLinearMap.comp _)
      fun c ψ φ ↦ congrArg ULift.up ?_) z)
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  -- Unfold `canonDualMap` as the transpose: the left side pairs `φ_{X ⊗ Y} (δ_a x ⊗ y)` with
  -- `canonTensorDualInv X Y (δ_c ψ ⊗ φ)`.
  change ((canonPivotalIso (pTensor X Y)).hom.app g).hom.hom (Pi.single a (x ⊗ₜ[k] y))
      (((canonTensorDualInv X Y).app g⁻¹).hom.hom (Pi.single c (ψ ⊗ₜ[k] φ))) =
    ((canonTensorDualInv (dualObj Y) (dualObj X)).app g).hom.hom
      (((PointedGradedVec.whiskerRight (canonPivotalIso X).hom Y ≫
        PointedGradedVec.whiskerLeft (dualObj (dualObj X)) (canonPivotalIso Y).hom).app g).hom.hom
        (Pi.single a (x ⊗ₜ[k] y))) (Pi.single c (ψ ⊗ₜ[k] φ))
  rw [canonPivotalIso_hom_apply, degEquiv_tensorObj_single (k := k) (Y := X) (Z := Y),
    tensorHom_single']
  by_cases hc : a⁻¹ * g * c = 1
  · -- The pairing is nonzero only for `c = (a⁻¹ g)⁻¹`, where both sides are a product of values
    -- of `ω` times `ψ(y) φ(x)`.
    obtain rfl : c = g⁻¹ * a := by rw [eq_inv_of_mul_eq_one_right hc]; group
    rw [canonTensorDualInv_apply_eq X Y g⁻¹ (g⁻¹ * a) a ψ φ (by group),
      canonTensorDualInv_apply_eq (dualObj Y) (dualObj X) g a (g⁻¹ * a) _ _ hc,
      canonPivotalIso_hom_apply, canonPivotalIso_hom_apply, dualObj_degEquiv_apply,
      dualObj_degEquiv_apply]
    simp only [degEquiv_apply_degEquiv]
    -- The identity `pivotal_cocycle_mul` at `(a, b)` with `b = a⁻¹ g`.
    have hω : ω.ω g g⁻¹ g * (ω.ω (g⁻¹ * a) ((g⁻¹ * a)⁻¹ * g⁻¹) g⁻¹⁻¹ *
          (ω.ω ((g⁻¹ * a)⁻¹ * g⁻¹) a (a⁻¹ * g⁻¹⁻¹))⁻¹) =
        ω.ω a (a⁻¹ * g) g⁻¹ * (ω.ω (a⁻¹ * g) (g⁻¹ * a) ((g⁻¹ * a)⁻¹ * g⁻¹))⁻¹ *
          ω.ω a a⁻¹ a * ω.ω (a⁻¹ * g) (a⁻¹ * g)⁻¹ (a⁻¹ * g) := by
      -- Reduce the words in `G` to normal form, then apply the identity.
      simpa only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
        mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one, inv_one]
        using pivotal_cocycle_mul_dual ω g a
    have hω' := congrArg Units.val hω
    simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hω'
    have key : ∀ s t : k, (ω.ω g g⁻¹ g : k) * ((ω.ω (g⁻¹ * a) ((g⁻¹ * a)⁻¹ * g⁻¹) g⁻¹⁻¹ : k) *
          (ω.ω ((g⁻¹ * a)⁻¹ * g⁻¹) a (a⁻¹ * g⁻¹⁻¹) : k)⁻¹ * s * t) =
        (ω.ω a (a⁻¹ * g) g⁻¹ : k) * (ω.ω (a⁻¹ * g) (g⁻¹ * a) ((g⁻¹ * a)⁻¹ * g⁻¹) : k)⁻¹ *
          ((ω.ω a a⁻¹ a : k) * t) * ((ω.ω (a⁻¹ * g) (a⁻¹ * g)⁻¹ (a⁻¹ * g) : k) * s) :=
      fun s t ↦ by linear_combination (s * t) * hω'
    exact key _ _
  · -- Otherwise both pairings vanish.
    have hc' : c⁻¹ * g⁻¹ * a ≠ 1 := fun h ↦ hc (by
      rw [eq_inv_of_mul_eq_one_right h]; group)
    rw [canonTensorDualInv_apply_ne X Y g⁻¹ c a ψ φ hc', mul_zero,
      canonTensorDualInv_apply_ne (dualObj Y) (dualObj X) g a c _ _ hc]

/-- The pairing of `(φ_X ⊗ φ_Y) ≫ μ` against `(X ⊗ Y)ᘁ`, where `μ` is the tensor comparison of the
double dual functor, in terms of the explicit maps: `φ_X ⊗ φ_Y` becomes
`canonPivotalIso X ⊗ canonPivotalIso Y`, and `μ` becomes
`canonTensorDualInv (dualObj Y) (dualObj X)`, up to the comparisons `dualCmp` on the other tensor
factor. -/
private lemma pointedPivotalIsoApp_tensorHom_eval (X Y : PointedGradedVec k G ω) :
    (((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ) ▷ (X ⊗ Y)ᘁ ≫
      ε_ (X ⊗ Y)ᘁ (((X ⊗ Y)ᘁ : PointedGradedVec k G ω)ᘁ) =
      (((canonPivotalIso X).hom ⊗ₘ (canonPivotalIso Y).hom) ≫
        canonTensorDualInv (dualObj Y) (dualObj X)) ▷ (X ⊗ Y)ᘁ ≫
        dualObj (dualObj Y ⊗ dualObj X) ◁
          ((rightDualTensorIso X Y).hom ≫ ((dualCmp Y).hom ⊗ₘ (dualCmp X).hom)) ≫
        canonEval (dualObj Y ⊗ dualObj X) := by
  calc (((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ) ▷ (X ⊗ Y)ᘁ ≫
        ε_ (X ⊗ Y)ᘁ (((X ⊗ Y)ᘁ : PointedGradedVec k G ω)ᘁ)
      = (((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ (X ⊗ Y)ᘁ ≫
        ((rightDualTensorIso X Y).hom)ᘁ ▷ (X ⊗ Y)ᘁ ≫
        ε_ (X ⊗ Y)ᘁ (((X ⊗ Y)ᘁ : PointedGradedVec k G ω)ᘁ) := by
          simp only [comp_whiskerRight, Category.assoc]
    _ = (((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ (X ⊗ Y)ᘁ ≫
        (Yᘁ ⊗ Xᘁ)ᘁ ◁ (rightDualTensorIso X Y).hom ≫ ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ := by
          rw [rightAdjointMate_comp_evaluation]
    _ = (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        ((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ▷ (Yᘁ ⊗ Xᘁ) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv ▷ (Yᘁ ⊗ Xᘁ) ≫ ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ := by
          rw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
    _ = (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        ((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ▷ (Yᘁ ⊗ Xᘁ) ≫
        @ExactPairing.evaluation _ _ _ (Yᘁ ⊗ Xᘁ)
          (((Xᘁ : PointedGradedVec k G ω)ᘁ) ⊗ ((Yᘁ : PointedGradedVec k G ω)ᘁ))
          (@ExactPairing.tensor _ _ _ Yᘁ Xᘁ
            ((Yᘁ : PointedGradedVec k G ω)ᘁ) ((Xᘁ : PointedGradedVec k G ω)ᘁ)
            (HasRightDual.exact (X := Yᘁ)) (HasRightDual.exact (X := Xᘁ))) := by
          rw [rightDualTensorIso_inv_whiskerRight_evaluation]
    _ = (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        ((canonPivotalIso X).hom ⊗ₘ (canonPivotalIso Y).hom) ▷ (Yᘁ ⊗ Xᘁ) ≫
        (dualObj (dualObj X) ⊗ dualObj (dualObj Y)) ◁ ((dualCmp Y).hom ⊗ₘ (dualCmp X).hom) ≫
        @ExactPairing.evaluation _ _ _ (dualObj Y ⊗ dualObj X)
          (dualObj (dualObj X) ⊗ dualObj (dualObj Y))
          (@ExactPairing.tensor _ _ _ (dualObj Y) (dualObj X)
            (dualObj (dualObj Y)) (dualObj (dualObj X))
            (canonPairing (dualObj Y)) (canonPairing (dualObj X))) := by
          congr 1
          have hstep := @eval_tensor_congr_abstract _ _ _ Yᘁ
            ((Yᘁ : PointedGradedVec k G ω)ᘁ) Xᘁ ((Xᘁ : PointedGradedVec k G ω)ᘁ)
            (dualObj Y) (dualObj (dualObj Y)) (dualObj X) (dualObj (dualObj X))
            (HasRightDual.exact (X := Yᘁ)) (HasRightDual.exact (X := Xᘁ))
            (canonPairing (dualObj Y)) (canonPairing (dualObj X))
            (doubleDualCmp Y).inv (doubleDualCmp X).inv (dualCmp Y).hom (dualCmp X).hom
            (doubleDualCmp_inv_eval Y) (doubleDualCmp_inv_eval X)
          have hcomp : (pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom =
              ((canonPivotalIso X).hom ⊗ₘ (canonPivotalIso Y).hom) ≫
                ((doubleDualCmp X).inv ⊗ₘ (doubleDualCmp Y).inv) := by
            rw [tensorHom_comp_tensorHom]; rfl
          rw [hcomp, comp_whiskerRight, Category.assoc, hstep]
    _ = _ := by
          rw [← canonTensorDualInv_eval (dualObj Y) (dualObj X),
            whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
            whiskerLeft_comp, Category.assoc, comp_whiskerRight, Category.assoc]
          rfl

/-- Tensor compatibility of the pivotal structure: `φ_{X ⊗ Y} = (φ_X ⊗ φ_Y) ≫ μ_{X,Y}`. Pairing
both sides against `(X ⊗ Y)ᘁ` reduces the statement to `canonPivotalIso_tensor_compat`. -/
private lemma pointedPivotalIso_tensor (X Y : PointedGradedVec k G ω) :
    (pointedPivotalIso (k := k) (G := G) (ω := ω)).hom.app (X ⊗ Y) =
      ((pointedPivotalIso.hom.app X) ⊗ₘ (pointedPivotalIso.hom.app Y)) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (PointedGradedVec k G ω)) X Y := by
  apply rightHom_ext (X := (X ⊗ Y)ᘁ) (Y := (((X ⊗ Y)ᘁ : PointedGradedVec k G ω)ᘁ))
  rw [doubleRightDualFunctor_μ]
  -- Unfold `pointedPivotalIso.hom.app` to `pointedPivotalIsoApp.hom`.
  change (pointedPivotalIsoApp (X ⊗ Y)).hom ▷ (X ⊗ Y)ᘁ ≫ _ =
    (((pointedPivotalIsoApp X).hom ⊗ₘ (pointedPivotalIsoApp Y).hom) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ) ▷ (X ⊗ Y)ᘁ ≫ _
  rw [pointedPivotalIsoApp_hom_eval, pointedPivotalIsoApp_tensorHom_eval, dualCmp_tensor_eq X Y,
    whiskerLeft_comp, Category.assoc, whiskerLeft_comp, Category.assoc]
  -- Move `canonTensorDualInv X Y` across the evaluation, where it becomes its transpose.
  have hcdm : dualObj (dualObj (X ⊗ Y)) ◁ canonTensorDualInv X Y ≫ canonEval (dualObj (X ⊗ Y)) =
      canonDualMap (canonTensorDualInv X Y) ▷ (dualObj Y ⊗ dualObj X) ≫
        canonEval (dualObj Y ⊗ dualObj X) := (canonDualMap_eval (canonTensorDualInv X Y)).symm
  rw [hcdm, ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc]
  -- The explicit statement, which is the cocycle identity.
  rw [show (canonPivotalIso (X ⊗ Y)).hom ≫ canonDualMap (canonTensorDualInv X Y) =
      ((canonPivotalIso X).hom ⊗ₘ (canonPivotalIso Y).hom) ≫
        canonTensorDualInv (dualObj Y) (dualObj X) from canonPivotalIso_tensor_compat X Y,
    whisker_exchange_assoc]
  rfl

/-! ### The pivotal category `Vec_G^ω` -/

/-- The pivotal structure `φ` of `Vec_G^ω` is a monoidal natural transformation:
`φ_{δ_e}` is the unit comparison and `φ_{X ⊗ Y} = φ_X ⊗ φ_Y` up to the tensor comparison of the
double dual functor. The second statement is the cocycle identity `pivotal_cocycle_mul`. -/
instance pointedPivotalIso_isMonoidal :
    NatTrans.IsMonoidal (pointedPivotalIso (k := k) (G := G) (ω := ω)).hom where
  unit := by simpa using pointedPivotalIso_unit (k := k) (G := G) (ω := ω)
  tensor X Y := by simpa using pointedPivotalIso_tensor (k := k) (G := G) (ω := ω) X Y

/-- **The pivotal structure on `Vec_G^ω`** (Section 2.1): `φ_V : V ≅ V**` is
`v ↦ ω(g, g⁻¹, g) · ev_v` on the degree `g` component. Scoped to `Papers.arxiv_1808_05060`, since
it is an instance on a type defined upstream. -/
scoped instance pointedGradedVecPivotalCategory :
    TauCeti.PivotalCategory (PointedGradedVec k G ω) where
  pivotalIso := pointedPivotalIso
  pivotalIso_isMonoidal := pointedPivotalIso_isMonoidal

/-- The component `TauCeti.pivotalIsoApp V` of the pivotal structure is `pointedPivotalIsoApp V`. -/
theorem pivotalIsoApp_hom_eq_pointedPivotalIsoApp (V : PointedGradedVec k G ω) :
    (TauCeti.pivotalIsoApp V).hom = (pointedPivotalIsoApp V).hom := by
  rw [← TauCeti.pivotalIso_hom_app V]; rfl

/-- The inverse of `TauCeti.pivotalIsoApp V` is the inverse of `pointedPivotalIsoApp V`. -/
theorem pivotalIsoApp_inv_eq_pointedPivotalIsoApp (V : PointedGradedVec k G ω) :
    (TauCeti.pivotalIsoApp V).inv = (pointedPivotalIsoApp V).inv := by
  rw [← TauCeti.pivotalIso_inv_app V]; rfl

end PivotalSpherical

end Papers.arxiv_1808_05060
