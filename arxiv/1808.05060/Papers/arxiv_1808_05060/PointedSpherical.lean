module

public import Papers.arxiv_1808_05060.PointedPivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The spherical structure on `Vec_G^ω` and the Drinfeld center

This module continues `Papers.arxiv_1808_05060.PointedPivotal`. It shows that the pivotal structure
on `Vec_G^ω` (Section 2.1 of arXiv:1808.05060v3) is spherical, and fixes the model of the Drinfeld
center `Z(Vec_G^ω)` used in the rest of the formalization.

## Main declarations

* `leftTrace_pointedGradedVec_eq_smul`, `rightTrace_pointedGradedVec_eq_smul`: for an endomorphism
  `f` of `V = ⨁_g V_g`, the left and the right categorical trace are both `∑_g tr(f_g)`, the
  ordinary trace of `f` as a linear map.
* `pointedGradedVecSphericalCategory`: hence `Vec_G^ω` is spherical.
* `trace_pointedGradedVec_eq_smul`, `quantumDim_pointedGradedVec_eq_smul`: the categorical trace
  is the linear trace and the quantum dimension of `V` is `∑_g dim V_g`.
* `pointedPivotalIsoApp_eval_of_pairing`: a formula for pairing `φ_V` against a morphism into
  `Vᘁ`, used to compare the pivotal structures of `Z(Vec_G^{ω⁻¹})` and `Rep(D^ω G)` in the proof of
  Theorem 2.4.
* `DrinfeldCenter G ω`: the Drinfeld center `Z(Vec_G^ω)` with the braiding convention of
  Section 2.1.

## The trace computation

With the explicit pairing of `PointedPivotal`, a categorical trace is a loop
`δ_e ⟶ W ⊗ W* ⟶ δ_e` that starts with the coevaluation `∑_c ω(c, c⁻¹, c)⁻¹ ∑ᵢ δ_c eᵢ ⊗ eᵢ*`. The
lemma `canonCoev_comp_eq_smul` evaluates every such loop: if the second map sends
`δ_c eᵢ ⊗ eᵢ*` to `ω(c, c⁻¹, c) τ(c, i)`, the loop is the scalar `∑_c ∑ᵢ τ(c, i)`. For the right
trace `W = V` and `τ(c, i) = eᵢ*(f eᵢ)`, where the factor `ω(c, c⁻¹, c)` is the scalar of the
pivotal isomorphism. For the left trace `W = V*` and `τ(c, i)` is the corresponding matrix entry
of the transpose of `f_{c⁻¹}`, where the factor is
`ω(c⁻¹, c, c⁻¹)⁻¹ = ω(c, c⁻¹, c)` from the inverse of the pivotal isomorphism. In both cases the
values of `ω` cancel, which is why the two traces agree.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  CategoryTheory.MonoidalCategory.PointedGradedVec
  TauCeti TensorProduct

namespace Papers.arxiv_1808_05060

universe u v

/-! ### Loops through the coevaluation -/

section Spherical

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

/-- The trace of a linear map `L` is `∑ᵢ eᵢ*(L eᵢ)` for a basis `eᵢ` with dual basis `eᵢ*`. -/
private lemma linearTrace_eq_basis_sum {W : Type (max u v)} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (L : W →ₗ[k] W) :
    LinearMap.trace k W L =
      ∑ i : Module.Basis.ofVectorSpaceIndex k W,
        (Module.Basis.ofVectorSpace k W).coord i (L (Module.Basis.ofVectorSpace k W i)) := by
  classical
  let b := Module.Basis.ofVectorSpace k W
  rw [LinearMap.trace_eq_matrix_trace k b L, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b]

/-- Evaluation of a loop `δ_e ⟶ V ⊗ V* ⟶ δ_e` through the coevaluation. If `m` sends the basis
tensor `δ_c eᵢ ⊗ eᵢ*` to `ω(c, c⁻¹, c) τ(c, i)`, then `coev ≫ m` is the scalar `∑_c ∑ᵢ τ(c, i)`:
the coevaluation is `∑_c ω(c, c⁻¹, c)⁻¹ ∑ᵢ δ_c eᵢ ⊗ eᵢ*`, and the values of `ω` cancel. -/
private lemma canonCoev_comp_eq_smul (V : PointedGradedVec k G ω)
    (m : pTensor V (dualObj V) ⟶ pUnit (k := k) (ω := ω))
    (τ : ∀ c : G, Module.Basis.ofVectorSpaceIndex k (V.deg c) → k)
    (hm : ∀ (c : G) (i : Module.Basis.ofVectorSpaceIndex k (V.deg c)),
      (m.app 1).hom.hom (Pi.single c (Module.Basis.ofVectorSpace k (V.deg c) i ⊗ₜ[k]
        dualDegEquiv (V := V) (show c = (c⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv])
          ((Module.Basis.ofVectorSpace k (V.deg c)).coord i))) =
        ((ω.ω c c⁻¹ c : k) * τ c i) • simpleObjUnit (k := k) (ω := ω) 1) :
    canonCoev V ≫ m = (∑ c : G, ∑ i, τ c i) • 𝟙 (pUnit (k := k) (ω := ω)) := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ ?_
  by_cases hg : g = 1
  · subst hg
    have hu : simpleObjDegSelfEquiv (k := k) (ω := ω) 1 u • simpleObjUnit (k := k) (ω := ω) 1 =
        u := by
      rw [← simpleObjDegSelfEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    -- Unfold the composition and the scalar action in degree `e`.
    change (m.app 1).hom.hom (((canonCoev V).app 1).hom.hom u) = (∑ c : G, ∑ i, τ c i) • u
    rw [canonCoev_app_eq_one V rfl, degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply,
      LinearEquiv.refl_apply, canonCoevLinear_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Pi.single_smul, map_smul, pi_single_sum, map_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm, smul_smul, ← mul_assoc, omega_inv_mul_self, mul_comm, mul_smul, hu]
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hg
    exact Subsingleton.elim _ _

/-! ### The categorical traces are the linear trace -/

/-- The right trace of an endomorphism `f` of `V` in `Vec_G^ω` is `∑_g tr(f_g)`, the trace of `f`
as a linear map on `⨁_g V_g`. -/
theorem rightTrace_pointedGradedVec_eq_smul {V : PointedGradedVec k G ω} (f : V ⟶ V) :
    TauCeti.rightTrace f =
      (∑ g : G, LinearMap.trace k (V.deg g) ((f.app g).hom.hom)) •
        𝟙 (𝟙_ (PointedGradedVec k G ω)) := by
  -- The right trace as a loop through the explicit coevaluation and evaluation.
  have hloop : TauCeti.rightTrace f =
      canonCoev V ≫ PointedGradedVec.whiskerRight (f ≫ (canonPivotalIso V).hom) (dualObj V) ≫
        canonEval (dualObj V) := by
    rw [rightTrace_def, pivotalExactPairing_evaluation, pivotalIsoApp_hom_eq_pointedPivotalIsoApp,
      pointedPivotalIsoApp_hom, comp_whiskerRight, Category.assoc, doubleDualCmp_inv_eval,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← Category.assoc (η_ V Vᘁ),
      dualCmp_hom_coev, ← comp_whiskerRight_assoc]
    rfl
  rw [hloop]
  -- On `δ_c eᵢ ⊗ eᵢ*` the loop gives `ω(c, c⁻¹, c) eᵢ*(f eᵢ)`.
  refine (canonCoev_comp_eq_smul V _ (fun c i ↦ (Module.Basis.ofVectorSpace k (V.deg c)).coord i
    ((f.app c).hom.hom (Module.Basis.ofVectorSpace k (V.deg c) i))) fun c i ↦ ?_).trans ?_
  · simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerRight_single, canonEval_app_eq_one (dualObj V) rfl,
      degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      canonEvalLinear_single, comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      canonPivotalIso_hom_apply, simpleObjDegSelfEquiv_symm_apply]
    -- It remains to see that the transported functional `eᵢ*` is evaluated on `f(eᵢ)`.
    have hdual : ∀ (b : G) (e₁ : c = b⁻¹) (e₂ : b = c⁻¹) (φ : Module.Dual k (V.deg c))
        (x : V.deg c),
        (degEquiv (V := dualObj V) e₂ (dualDegEquiv (V := V) e₁ φ))
          (degEquiv (V := V) (inv_inv c).symm x) = φ x := by
      rintro _ e₁ rfl φ x
      rw [degEquiv_rfl, LinearEquiv.refl_apply, dualDegEquiv_apply, degEquiv_apply_degEquiv,
        degEquiv_rfl, LinearEquiv.refl_apply]
    rw [hdual (c⁻¹ * 1) _ (mul_one c⁻¹)]
  · exact congrArg (· • 𝟙 (𝟙_ (PointedGradedVec k G ω)))
      (Finset.sum_congr rfl fun c _ ↦ (linearTrace_eq_basis_sum _).symm)

/-- The left trace of an endomorphism `f` of `V` in `Vec_G^ω` is `∑_g tr(f_g)`, the trace of `f`
as a linear map on `⨁_g V_g`. -/
theorem leftTrace_pointedGradedVec_eq_smul {V : PointedGradedVec k G ω} (f : V ⟶ V) :
    TauCeti.leftTrace f =
      (∑ g : G, LinearMap.trace k (V.deg g) ((f.app g).hom.hom)) •
        𝟙 (𝟙_ (PointedGradedVec k G ω)) := by
  -- The left trace as a loop through the explicit coevaluation and evaluation.
  have hloop : TauCeti.leftTrace f =
      canonCoev (dualObj V) ≫
        PointedGradedVec.whiskerLeft (dualObj V) ((canonPivotalIso V).inv ≫ f) ≫ canonEval V := by
    rw [leftTrace_def, pivotalExactPairing_coevaluation, Category.assoc,
      pivotalIsoApp_inv_eq_pointedPivotalIsoApp, pointedPivotalIsoApp_inv,
      whiskerLeft_comp, Category.assoc, ← Category.assoc (η_ Vᘁ _), doubleDualCmp_hom_coev,
      Category.assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, dualCmp_inv_eval]
    rfl
  rw [hloop]
  -- On `δ_c ξᵢ ⊗ ξᵢ*`, for a basis `ξᵢ` of `(V*)_c = (V_{c⁻¹})*`, the loop gives
  -- `ω(c, c⁻¹, c) ξᵢ*(fᵀ ξᵢ)`, where `fᵀ` is the transpose of `f_{c⁻¹}`.
  refine (canonCoev_comp_eq_smul (dualObj V) _
    (fun c i ↦ (Module.Basis.ofVectorSpace k ((dualObj V).deg c)).coord i
      ((f.app c⁻¹).hom.hom.dualMap (Module.Basis.ofVectorSpace k ((dualObj V).deg c) i)))
    fun c i ↦ ?_).trans ?_
  · simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    rw [PointedGradedVec.whiskerLeft_single, canonEval_app_eq_one V rfl,
      degEquiv_rfl, degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
      canonEvalLinear_single, comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      canonPivotalIso_inv_apply, map_smul, map_smul, map_smul, map_smul,
      simpleObjDegSelfEquiv_symm_apply, smul_smul]
    have hω : (ω.ω (c⁻¹ * 1) (c⁻¹ * 1)⁻¹ (c⁻¹ * 1) : k)⁻¹ = ω.ω c c⁻¹ c := by
      rw [mul_one, inv_inv, ω.inv_self_eq_inv, Units.val_inv_eq_inv_val, inv_inv]
    -- It remains to see that `ξ(f(v)) = Φ(fᵀ ξ)` when `Φ ∈ V**` is evaluation at `v`.
    have hval : ∀ (a d : G) (ea : a = c⁻¹) (e₁ : c = d) (e₂ : d⁻¹ = a)
        (Φ : Module.Dual k ((dualObj V).deg c)) (ξ : Module.Dual k (V.deg c⁻¹)),
        ξ (degEquiv (V := V) ea ((f.app a).hom.hom (degEquiv (V := V) e₂
          ((Module.evalEquiv k (V.deg d⁻¹)).symm (dualDegEquiv (V := dualObj V) e₁ Φ))))) =
          Φ ((f.app c⁻¹).hom.hom.dualMap ξ) := by
      rintro _ _ rfl rfl e₂ Φ ξ
      rw [degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply, dualDegEquiv_rfl]
      exact congrArg (fun F : Module.Dual k (Module.Dual k (V.deg c⁻¹)) ↦
        F ((f.app c⁻¹).hom.hom.dualMap ξ)) ((Module.evalEquiv k (V.deg c⁻¹)).apply_symm_apply Φ)
    rw [hω, hval (c⁻¹ * 1) (c⁻¹ * 1)⁻¹ (mul_one c⁻¹)]
  · -- The trace of the transpose is the trace, and `c ↦ c⁻¹` permutes the summands.
    refine congrArg (· • 𝟙 (𝟙_ (PointedGradedVec k G ω))) ?_
    calc ∑ c : G, ∑ i, (Module.Basis.ofVectorSpace k ((dualObj V).deg c)).coord i
            ((f.app c⁻¹).hom.hom.dualMap (Module.Basis.ofVectorSpace k ((dualObj V).deg c) i))
        = ∑ c : G, LinearMap.trace k (V.deg c⁻¹) (f.app c⁻¹).hom.hom :=
          Finset.sum_congr rfl fun c _ ↦ by
            rw [← linearTrace_eq_basis_sum]
            exact LinearMap.trace_transpose' (R := k) (f.app c⁻¹).hom.hom
      _ = ∑ c : G, LinearMap.trace k (V.deg c) (f.app c).hom.hom :=
          Equiv.sum_comp (Equiv.inv G) fun c ↦ LinearMap.trace k (V.deg c) (f.app c).hom.hom

/-- **`Vec_G^ω` is spherical** (Section 2.1): the left and right traces of every endomorphism
agree, both being the linear trace. Scoped to `Papers.arxiv_1808_05060`, since it is an instance on
a type defined upstream. -/
scoped instance pointedGradedVecSphericalCategory :
    TauCeti.SphericalCategory (PointedGradedVec k G ω) where
  leftTrace_eq_rightTrace f := by
    rw [leftTrace_pointedGradedVec_eq_smul, rightTrace_pointedGradedVec_eq_smul]

/-- The categorical trace of an endomorphism `f` of `V` in `Vec_G^ω` is `∑_g tr(f_g)`. -/
theorem trace_pointedGradedVec_eq_smul {V : PointedGradedVec k G ω} (f : V ⟶ V) :
    TauCeti.trace f =
      (∑ g : G, LinearMap.trace k (V.deg g) ((f.app g).hom.hom)) •
        𝟙 (𝟙_ (PointedGradedVec k G ω)) := by
  rw [TauCeti.trace_eq_leftTrace]
  exact leftTrace_pointedGradedVec_eq_smul f

/-- The quantum dimension of `V` in `Vec_G^ω` is its dimension `∑_g dim V_g` as a vector space.
In particular every simple object `δ_g` has dimension `1`. -/
theorem quantumDim_pointedGradedVec_eq_smul (V : PointedGradedVec k G ω) :
    TauCeti.quantumDim V =
      (∑ g : G, (Module.finrank k (V.deg g) : k)) • 𝟙 (𝟙_ (PointedGradedVec k G ω)) := by
  rw [← TauCeti.trace_id, trace_pointedGradedVec_eq_smul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ by simp [LinearMap.trace_id]

/-! ### Pairing the pivotal isomorphism against a morphism into the dual -/

/-- Pairing the pivotal isomorphism `φ_V : V ≅ Vᘁᘁ` against a morphism `f : U ⟶ Vᘁ`. Suppose the
pairing `U ⊗ V ⟶ δ_e` induced by `f` is `δ_g u ⊗ v ↦ B_g(u, v)` for bilinear forms
`B_g : U_g × V_{g⁻¹} → k`. Then the pairing `V ⊗ U ⟶ δ_e` induced by `φ_V` and `f` is
`δ_g v ⊗ u ↦ ω(g, g⁻¹, g) B_{g⁻¹}(u, v)`: the same forms with the arguments exchanged, up to the
scalar of the pivotal structure. -/
theorem pointedPivotalIsoApp_eval_of_pairing
    (V U : PointedGradedVec k G ω) (f : U ⟶ Vᘁ)
    (B : ∀ g : G, U.deg g → V.deg g⁻¹ → k)
    (hB : ∀ (g : G) (u : U.deg g) (v : V.deg (g⁻¹ * 1)),
      ((f ▷ V ≫ ε_ V Vᘁ).app 1).hom.hom (Pi.single g (u ⊗ₜ[k] v)) =
        (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm
          (B g u (degEquiv (V := V) (mul_one g⁻¹) v)))
    (g : G) (v : V.deg g) (u : U.deg (g⁻¹ * 1)) :
    ((V ◁ f ≫ (pointedPivotalIsoApp V).hom ▷ Vᘁ ≫
        ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ)).app 1).hom.hom (Pi.single g (v ⊗ₜ[k] u)) =
      (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm
        ((ω.ω g g⁻¹ g : k) *
          B (g⁻¹ * 1) u (degEquiv (V := V) (show g = (g⁻¹ * 1)⁻¹ by rw [mul_one, inv_inv]) v)) := by
  -- In terms of the explicit dual, `f` sends `u' ∈ U_h` to the functional `B_h(u', -)`.
  have hcmp : ∀ (h : G) (u' : U.deg h) (v' : V.deg h⁻¹),
      (((f ≫ (dualCmp V).hom).app h).hom.hom u' : Module.Dual k (V.deg h⁻¹)) v' = B h u' v' := by
    intro h u' v'
    have h1 := hB h u' (degEquiv (V := V) (mul_one h⁻¹).symm v')
    rw [← dualCmp_hom_eval V, ← Category.assoc, ← comp_whiskerRight] at h1
    -- Unfold `MonoidalCategory.whiskerRight` to `PointedGradedVec.whiskerRight`.
    change ((PointedGradedVec.whiskerRight (f ≫ (dualCmp V).hom) V ≫ canonEval V).app 1).hom.hom
      (Pi.single h (u' ⊗ₜ[k] degEquiv (V := V) (mul_one h⁻¹).symm v')) = _ at h1
    simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at h1
    rw [PointedGradedVec.whiskerRight_single, canonEval_app_eq_one V rfl, degEquiv_rfl,
      degEquiv_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply, canonEvalLinear_single,
      degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply] at h1
    exact (simpleObjDegSelfEquiv (k := k) (ω := ω) 1).symm.injective h1
  -- Express the pairing through `canonPivotalIso V` and the explicit evaluation.
  have hmor : V ◁ f ≫ (pointedPivotalIsoApp V).hom ▷ Vᘁ ≫
      ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ) =
      (canonPivotalIso V).hom ▷ U ≫
        dualObj (dualObj V) ◁ (f ≫ (dualCmp V).hom) ≫ canonEval (dualObj V) := by
    calc V ◁ f ≫ (pointedPivotalIsoApp V).hom ▷ Vᘁ ≫
            ε_ Vᘁ ((Vᘁ : PointedGradedVec k G ω)ᘁ)
        = V ◁ f ≫ (canonPivotalIso V).hom ▷ Vᘁ ≫ dualObj (dualObj V) ◁ (dualCmp V).hom ≫
            canonEval (dualObj V) := by
              simp only [pointedPivotalIsoApp_hom, comp_whiskerRight, Category.assoc,
                doubleDualCmp_inv_eval]
      _ = (canonPivotalIso V).hom ▷ U ≫ dualObj (dualObj V) ◁ (f ≫ (dualCmp V).hom) ≫
            canonEval (dualObj V) := by
              rw [whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]
  rw [hmor]
  -- Unfold `MonoidalCategory` whiskerings to `PointedGradedVec` whiskerings.
  change ((PointedGradedVec.whiskerRight (canonPivotalIso V).hom U ≫
    PointedGradedVec.whiskerLeft (dualObj (dualObj V)) (f ≫ (dualCmp V).hom) ≫
      canonEval (dualObj V)).app 1).hom.hom (Pi.single g (v ⊗ₜ[k] u)) = _
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [PointedGradedVec.whiskerRight_single, PointedGradedVec.whiskerLeft_single,
    canonEval_app_eq_one (dualObj V) rfl, degEquiv_rfl, degEquiv_rfl,
    LinearEquiv.refl_apply, LinearEquiv.refl_apply, canonEvalLinear_single,
    canonPivotalIso_hom_apply]
  congr 2
  have hcast : ∀ (a b : G) (e : a = b) (x : U.deg a) (y : V.deg b⁻¹),
      (degEquiv (V := dualObj V) e (((f ≫ (dualCmp V).hom).app a).hom.hom x) :
        Module.Dual k (V.deg b⁻¹)) y =
        B a x (degEquiv (V := V) (congrArg Inv.inv e.symm) y) := by
    rintro a _ rfl x y
    simpa [degEquiv_rfl] using hcmp a x y
  rw [hcast (g⁻¹ * 1) g⁻¹ (mul_one g⁻¹) u (degEquiv (V := V) (inv_inv g).symm v),
    degEquiv_apply_degEquiv]

end Spherical

/-! ### The Drinfeld center -/

/-- The Drinfeld center `Z(Vec_G^ω)` with the conventions of Section 2.1: an object is a pair
`(X, α)` with half braiding `α_Y : Y ⊗ X ⟶ X ⊗ Y`, and the braiding is
`σ_{(X, α), (Y, β)} = β_X`. Mathlib's `Center` uses half braidings `X ⊗ Y ≅ Y ⊗ X` and the braiding
given by the half braiding of the first object, so the paper's center is Mathlib's center with the
reversed braiding (`BraidedRev`): the paper's `α_Y` is the inverse of Mathlib's half braiding, and
the braiding of `X` and `Y` is the inverse of Mathlib's half braiding of `Y` at `X`. -/
abbrev DrinfeldCenter (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ω : NormalizedThreeCocycle G ℂ) :=
  CategoryTheory.BraidedRev (CategoryTheory.Center (PointedGradedVec ℂ G ω))

end Papers.arxiv_1808_05060
