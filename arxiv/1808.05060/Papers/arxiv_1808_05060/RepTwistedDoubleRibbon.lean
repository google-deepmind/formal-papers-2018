module

public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_1808_05060.PointedSpherical
public import Papers.arxiv_1808_05060.RepTwistedDouble
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Duals, pivotal structure and twist of `Rep(D^ω G)`

Section 2.2 of arXiv:1808.05060v3 asserts that `D^ω G` is a ribbon quasi-Hopf algebra, so that
`Rep(D^ω G)` is a ribbon category, and the proof of Lemma B.4 in Appendix B describes its rigid
and pivotal structures. This module constructs these structures on `RepDouble G ω` and computes
them. Throughout, `ρ` is the action of `D^ω G` on a module `V`, `bᵢ` is a basis of `V` with dual
basis `bⁱ`, and

* `S` is the antipode, `S(δ_h ḡ) = θ_{h⁻¹}(g, g⁻¹)⁻¹ γ_g(h, h⁻¹)⁻¹ δ_{g⁻¹h⁻¹g} ḡ⁻¹`;
* `α = 1` and `β = ∑_g ω(g, g⁻¹, g) δ_g ē` are the distinguished elements of the quasi-Hopf
  structure;
* `v⁻¹ = ∑_g δ_g ḡ` is the inverse of the ribbon element.

## Main declarations

* `dualObj V`: the dual module `V^*`, with `(a · f)(w) = f(S(a) · w)`.
* `repEval V : V^* ⊗ V ⟶ 𝟙` and `repCoev V : 𝟙 ⟶ V ⊗ V^*`: evaluation `f ⊗ w ↦ f(w)` and
  coevaluation `1 ↦ ∑ᵢ β bᵢ ⊗ bⁱ`. They are morphisms of modules by the antipode axioms
  `∑ S(a₍₁₎) α a₍₂₎ = ε(a) α` and `∑ a₍₁₎ β S(a₍₂₎) = ε(a) β`, which are checked on the basis
  `δ_g x̄` in `sum_antipode_mul_coproduct` and `sum_mul_betaElem_mul_antipode`.
* `repExactPairing V`: the zig-zag identities. The associator of `Rep(D^ω G)` acts on
  `V_b ⊗ V^*_{b⁻¹} ⊗ V_b` by `ω(b, b⁻¹, b)⁻¹`, which cancels the scalar by which `β` acts on
  `V_b`. This gives `instRightRigidCategory`.
* `repPivotalIso : 𝟭 ≅ (-)^{**}`: the pivotal structure `v ↦ (f ↦ f(β⁻¹ v))` from the proof of
  Lemma B.4. It is a morphism of modules because `S²(a) = β⁻¹ a β` (`antipode_comp_antipode`),
  and it is monoidal (`repPivotalIso_isMonoidal`) by the cocycle identity `pivotal_cocycle_mul`.
  This gives `instRigidCategory` and `instPivotalCategory`.
* `rightTrace_repDouble_eq_smul`, `leftTrace_repDouble_eq_smul`, `trace_repDouble_eq_smul`: the
  categorical traces of `f : V ⟶ V` are the trace of the underlying linear map. Hence
  `Rep(D^ω G)` is spherical (`instSphericalCategory`), and quantum dimensions are dimensions of
  vector spaces (`quantumDim_repDouble_eq_smul`).
* `twist_repDouble_eq_ribbonInv`: the twist of the braided pivotal category `Rep(D^ω G)` is the
  action of `v⁻¹`.
* `instRibbonCategory`: `Rep(D^ω G)` is a ribbon category, because `S(v⁻¹) = v⁻¹`.

## Method

Every module is graded by `G` through the idempotents `δ_g ē` (`RepDouble.proj`), and `V^*` has
the inverse grading. Identities between linear maps are checked on homogeneous vectors
(`eq_of_proj`, `eq_of_proj₂`), on which the associator and `β` act by values of `ω`; identities in
`D^ω G` are checked on the basis `δ_g x̄`, where they reduce to the scalar identities of
`Cocycles.lean`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  TauCeti TensorProduct
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

namespace RepDouble

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-! ### Dual bases -/

/-- For a basis `bᵢ` of `W` with dual basis `bⁱ` and endomorphisms `L`, `M` of `W`,
`∑ᵢ L bᵢ ⊗ M^* bⁱ = ∑ᵢ L (M bᵢ) ⊗ bⁱ`: an endomorphism may be moved across the canonical element
`∑ᵢ bᵢ ⊗ bⁱ` of `W ⊗ W^*`. -/
private lemma sum_tmul_dualMap_coord {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (L M : Module.End ℂ W) :
    ∑ i, L (b i) ⊗ₜ[ℂ] M.dualMap (b.coord i) = ∑ i, L (M (b i)) ⊗ₜ[ℂ] b.coord i := by
  have hM (i) : M.dualMap (b.coord i) = ∑ j, b.coord i (M (b j)) • b.coord j :=
    (b.sum_dual_apply_smul_coord (M.dualMap (b.coord i))).symm
  have hL (j) : L (M (b j)) = ∑ i, b.coord i (M (b j)) • L (b i) := by
    conv_lhs => rw [← b.sum_repr (M (b j)), map_sum]
    simp only [map_smul, Module.Basis.coord_apply]
  simp_rw [hM, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hL, TensorProduct.sum_tmul]
  simp only [TensorProduct.smul_tmul']

/-- The trace of an endomorphism `L` in terms of a basis `bᵢ` with dual basis `bⁱ`:
`tr L = ∑ᵢ bⁱ(L bᵢ)`. -/
private lemma trace_eq_sum_coord {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (L : Module.End ℂ W) :
    LinearMap.trace ℂ W L = ∑ i, b.coord i (L (b i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b L, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-! ### The antipode axioms of `D^ω G` -/

/-- Right multiplication by `β` rescales basis elements:
`δ_h x̄ β = ω(k, k⁻¹, k) δ_h x̄` with `k = x⁻¹hx`. -/
private lemma basis_mul_betaElem (h x : G) :
    basis (ω := ω) h x * betaElem =
      (ω.ω (x⁻¹ * h * x) (x⁻¹ * h * x)⁻¹ (x⁻¹ * h * x) : ℂ) • basis h x := by
  rw [betaElem_def, Finset.mul_sum, Fintype.sum_eq_single (x⁻¹ * h * x)]
  · rw [mul_smul_comm, basis_mul_basis_conj, theta_one_right, Units.val_one, one_smul, mul_one]
  · intro k hk
    rw [mul_smul_comm, basis_mul_basis, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (by group)

/-- The first antipode axiom of a quasi-Hopf algebra, `∑ S(a₍₁₎) α a₍₂₎ = ε(a) α`, for
`a = δ_g x̄` and `α = 1`:
`∑_h γ_x(h, h⁻¹g) S(δ_h x̄) δ_{h⁻¹g} x̄ = δ_{g,1} 1`.
It says that evaluation `V^* ⊗ V → ℂ` is a morphism of `D^ω G`-modules. -/
private lemma sum_antipode_mul_coproduct (g x : G) :
    ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
        (antipode (basis (ω := ω) h x) * basis (h⁻¹ * g) x) =
      if g = 1 then 1 else 0 := by
  have hterm (h : G) : (gamma ω x h (h⁻¹ * g) : ℂ) •
        (antipode (basis (ω := ω) h x) * basis (h⁻¹ * g) x) =
      if g = 1 then basis (x⁻¹ * h⁻¹ * x) 1 else 0 := by
    rw [antipode_basis, smul_mul_assoc, basis_mul_basis]
    by_cases hg : g = 1
    · subst hg
      have hsc : gamma ω x h (h⁻¹ * 1) * (theta ω h⁻¹ x x⁻¹ * gamma ω x h h⁻¹)⁻¹ *
          theta ω (x⁻¹ * h⁻¹ * x) x⁻¹ x = 1 := by
        simpa only [mul_one] using antipode_mul_coproduct_scalar ω x h
      rw [ite_eq_left (by group), ite_eq_left rfl, smul_smul, smul_smul, inv_mul_cancel]
      rw [← Units.val_mul, ← Units.val_mul, hsc, Units.val_one, one_smul]
    · rw [ite_eq_right, ite_eq_right hg, smul_zero, smul_zero]
      intro heq
      have := congrArg (fun u ↦ h * (x * u * x⁻¹)) heq
      exact hg (by simpa [mul_assoc] using this.symm)
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h]
  split_ifs
  · rw [one_eq_sum_basis]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (MulAut.conj x⁻¹).toEquiv) _ _ fun h ↦ by simp
  · exact Finset.sum_const_zero

/-- The second antipode axiom of a quasi-Hopf algebra, `∑ a₍₁₎ β S(a₍₂₎) = ε(a) β`, for
`a = δ_g x̄`:
`∑_h γ_x(h, h⁻¹g) δ_h x̄ β S(δ_{h⁻¹g} x̄) = δ_{g,1} β`.
It says that coevaluation `ℂ → V ⊗ V^*` is a morphism of `D^ω G`-modules. -/
private lemma sum_mul_betaElem_mul_antipode (g x : G) :
    ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
        (basis (ω := ω) h x * betaElem * antipode (basis (h⁻¹ * g) x)) =
      if g = 1 then betaElem else 0 := by
  have hterm (h : G) : (gamma ω x h (h⁻¹ * g) : ℂ) •
        (basis (ω := ω) h x * betaElem * antipode (basis (h⁻¹ * g) x)) =
      if g = 1 then (ω.ω h h⁻¹ h : ℂ) • basis h 1 else 0 := by
    rw [basis_mul_betaElem, antipode_basis, smul_mul_assoc, mul_smul_comm, basis_mul_basis]
    by_cases hg : g = 1
    · subst hg
      have hsc : gamma ω x h (h⁻¹ * 1) * ω.ω (x⁻¹ * h * x) (x⁻¹ * h * x)⁻¹ (x⁻¹ * h * x) *
          (theta ω (h⁻¹ * 1)⁻¹ x x⁻¹ * gamma ω x (h⁻¹ * 1) (h⁻¹ * 1)⁻¹)⁻¹ * theta ω h x x⁻¹ =
          ω.ω h h⁻¹ h := by
        simpa only [mul_one, inv_inv] using betaElem_antipode_scalar ω x h
      rw [ite_eq_left (by group), ite_eq_left rfl, smul_smul, smul_smul, smul_smul, mul_inv_cancel]
      congr 1
      exact_mod_cast hsc
    · rw [ite_eq_right, ite_eq_right hg, smul_zero, smul_zero, smul_zero]
      intro heq
      have := congrArg (fun u ↦ u * h⁻¹) heq
      exact hg (by simpa [mul_assoc] using this)
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h]
  split_ifs
  · rw [betaElem_def]
  · exact Finset.sum_const_zero

/-! ### The dual module -/

/-- The dual `D^ω G`-module `V^*`, on which `a` acts by the transpose of `ρ(S(a))`:
`(a · φ)(v) = φ(S(a) · v)`. It is a module because `S` is an algebra anti-homomorphism. -/
abbrev dualObj (V : RepDouble G ω) : RepDouble G ω where
  carrier := Module.Dual ℂ V.carrier
  action :=
    { toFun := fun a ↦ (V.action (antipode a)).dualMap
      map_one' := by ext φ v; simp [antipode_one]
      map_mul' := fun a b ↦ by
        ext φ v
        simp only [antipode_mul, map_mul, LinearMap.dualMap_apply, mul_apply_eq_comp]
      map_zero' := by ext φ v; simp
      map_add' := fun a b ↦ by ext φ v; simp
      commutes' := fun c ↦ by
        ext φ v
        -- Unfold the transposed action and the scalar `algebraMap ℂ (End V^*) c = c • 1`.
        change φ (V.action (antipode (algebraMap ℂ _ c)) v) = (c • (1 : Module.End ℂ _)) φ v
        rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, map_smul, map_one]
        simp }

/-- The action on the dual module: `(a · φ)(v) = φ(S(a) · v)`. -/
theorem dualObj_action_apply (V : RepDouble G ω) (a : TwistedDouble G ω)
    (φ : (dualObj V).carrier) (v : V.carrier) :
    (dualObj V).action a φ v = φ (V.action (antipode a) v) := rfl

/-- The grading of the dual module is the inverse one, `(V^*)_g = (V_{g⁻¹})^*`: the degree `g`
projection of `V^*` is the transpose of the degree `g⁻¹` projection of `V`, because
`S(δ_g ē) = δ_{g⁻¹} ē`. -/
theorem dualObj_proj_apply (V : RepDouble G ω) (g : G) (φ : (dualObj V).carrier) (v : V.carrier) :
    (dualObj V).proj g φ v = φ (V.proj g⁻¹ v) := by
  rw [proj_def, dualObj_action_apply, antipode_basis]
  simp [proj_def]

/-- A functional of degree `c` vanishes on vectors of degree `b ≠ c⁻¹`. -/
private lemma dualObj_proj_apply_proj_of_ne (V : RepDouble G ω) {c b : G} (h : c ≠ b⁻¹)
    (φ : (dualObj V).carrier) (v : V.carrier) :
    (dualObj V).proj c φ (V.proj b v) = 0 := by
  rw [dualObj_proj_apply, proj_proj_ne V (fun hcb ↦ h (by rw [← hcb, inv_inv])), map_zero]

/-- `β = ∑_g ω(g, g⁻¹, g) δ_g ē` acts on the degree `g` part of a module by `ω(g, g⁻¹, g)`. -/
private lemma action_betaElem_apply (V : RepDouble G ω) (v : V.carrier) :
    V.action betaElem v = ∑ a : G, (ω.ω a a⁻¹ a : ℂ) • V.proj a v := by
  simp only [betaElem_def, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, proj_def]

/-- `β⁻¹` acts on a vector of degree `a` by the scalar `ω(a, a⁻¹, a)⁻¹`. -/
private lemma action_betaElemInv_proj (V : RepDouble G ω) (a : G) (v : V.carrier) :
    V.action betaElemInv (V.proj a v) = (((ω.ω a a⁻¹ a)⁻¹ : ℂˣ) : ℂ) • V.proj a v := by
  rw [betaElemInv_def, map_sum, LinearMap.sum_apply, Fintype.sum_eq_single a]
  · rw [map_smul, LinearMap.smul_apply, ← proj_def, proj_proj_same]
  · intro g hg
    rw [map_smul, LinearMap.smul_apply, ← proj_def, proj_proj_ne V hg, smul_zero]

/-- `ρ(β⁻¹) ρ(β) = 1`. -/
private lemma action_betaElemInv_betaElem (V : RepDouble G ω) (v : V.carrier) :
    V.action betaElemInv (V.action betaElem v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, betaElemInv_mul, map_one, one_apply_eq_self]

/-- `ρ(β) ρ(β⁻¹) = 1`. -/
private lemma action_betaElem_betaElemInv (V : RepDouble G ω) (v : V.carrier) :
    V.action betaElem (V.action betaElemInv v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, betaElem_mul_inv, map_one, one_apply_eq_self]

/-! ### Evaluation and coevaluation -/

/-- The evaluation `ev_V : V^* ⊗ V → ℂ`, `φ ⊗ v ↦ φ(v)`. Since `α = 1`, it is the evaluation of
vector spaces; it is a morphism of modules by the antipode axiom
`∑ S(a₍₁₎) a₍₂₎ = ε(a) 1`. -/
def repEval (V : RepDouble G ω) : tensorObj (dualObj V) V ⟶ tensorUnit :=
  homOfBasis (contractLeft ℂ V.carrier) fun g x z ↦ by
    induction z using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul φ v =>
      have hsum : φ (V.action (∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
            (antipode (basis h x) * basis (h⁻¹ * g) x)) v) =
          ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) *
            φ (V.action (antipode (basis h x)) (V.action (basis (h⁻¹ * g) x) v)) := by
        simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
          mul_apply_eq_comp, smul_eq_mul]
      calc contractLeft ℂ V.carrier ((tensorObj (dualObj V) V).action (basis g x) (φ ⊗ₜ[ℂ] v))
        _ = φ (V.action (∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
              (antipode (basis h x) * basis (h⁻¹ * g) x)) v) := by
            rw [hsum, tensorObj_action_basis, map_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [map_smul, contractLeft_apply, dualObj_action_apply, smul_eq_mul]
        _ = (tensorUnit (ω := ω)).action (basis g x) (contractLeft ℂ V.carrier (φ ⊗ₜ[ℂ] v)) := by
            rw [sum_antipode_mul_coproduct, tensorUnit_action_apply, counit_basis,
              contractLeft_apply]
            split_ifs <;> simp

/-- The canonical element `∑ᵢ β bᵢ ⊗ bⁱ` of `V ⊗ V^*` is invariant: `δ_g x̄` acts on it by
`ε(δ_g x̄) = δ_{g,1}`. This is the antipode axiom `∑ a₍₁₎ β S(a₍₂₎) = ε(a) β`. -/
private lemma action_basis_sum_betaElem_tmul_coord (V : RepDouble G ω) (g x : G)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V.carrier) :
    (tensorObj V (dualObj V)).action (basis g x)
        (∑ i, V.action betaElem (b i) ⊗ₜ[ℂ] b.coord i) =
      (if g = 1 then (1 : ℂ) else 0) • ∑ i, V.action betaElem (b i) ⊗ₜ[ℂ] b.coord i := by
  have hshift (h : G) :
      ∑ i, V.action (basis h x) (V.action betaElem (b i)) ⊗ₜ[ℂ]
          (dualObj V).action (basis (h⁻¹ * g) x) (b.coord i) =
        ∑ i, V.action (basis h x * betaElem * antipode (basis (h⁻¹ * g) x)) (b i) ⊗ₜ[ℂ]
          b.coord i := by
    have h' := sum_tmul_dualMap_coord b (V.action (basis h x) * V.action betaElem)
      (V.action (antipode (basis (h⁻¹ * g) x)))
    simp only [map_mul, mul_apply_eq_comp] at h' ⊢
    exact h'
  calc (tensorObj V (dualObj V)).action (basis g x)
        (∑ i, V.action betaElem (b i) ⊗ₜ[ℂ] b.coord i)
    _ = ∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
          ∑ i, V.action (basis h x) (V.action betaElem (b i)) ⊗ₜ[ℂ]
            (dualObj V).action (basis (h⁻¹ * g) x) (b.coord i) := by
        rw [map_sum, Finset.sum_congr rfl fun i _ ↦ tensorObj_action_basis V (dualObj V) g x _ _,
          Finset.sum_comm]
        simp only [Finset.smul_sum]
    _ = ∑ i, V.action (∑ h : G, (gamma ω x h (h⁻¹ * g) : ℂ) •
          (basis h x * betaElem * antipode (basis (h⁻¹ * g) x))) (b i) ⊗ₜ[ℂ] b.coord i := by
        simp only [hshift, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          TensorProduct.sum_tmul, TensorProduct.smul_tmul', Finset.smul_sum]
        exact Finset.sum_comm
    _ = (if g = 1 then (1 : ℂ) else 0) • ∑ i, V.action betaElem (b i) ⊗ₜ[ℂ] b.coord i := by
        rw [sum_mul_betaElem_mul_antipode]
        split_ifs <;> simp

/-- Basis of the underlying vector space of a module, used to write the coevaluation. -/
local notation "𝔟[" V "]" => Module.Basis.ofVectorSpace ℂ (RepDouble.carrier V)

/-- The linear map underlying the coevaluation sends `c` to `c • ∑ᵢ β bᵢ ⊗ bⁱ`. -/
private lemma rTensor_betaElem_coevaluation_apply (V : RepDouble G ω) (c : ℂ) :
    ((V.action betaElem).rTensor (dualObj V).carrier) (coevaluation ℂ V.carrier c) =
      c • ∑ i, V.action betaElem (𝔟[V] i) ⊗ₜ[ℂ] 𝔟[V].coord i := by
  calc ((V.action betaElem).rTensor (dualObj V).carrier) (coevaluation ℂ V.carrier c)
    _ = c • ((V.action betaElem).rTensor (dualObj V).carrier) (coevaluation ℂ V.carrier 1) := by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    _ = c • ∑ i, V.action betaElem (𝔟[V] i) ⊗ₜ[ℂ] 𝔟[V].coord i := by
        rw [coevaluation_apply_one, map_sum]
        simp only [LinearMap.rTensor_tmul]

/-- The coevaluation `coev_V : ℂ → V ⊗ V^*`, `1 ↦ ∑ᵢ β bᵢ ⊗ bⁱ`: the coevaluation of vector
spaces followed by the action of `β = ∑_g ω(g, g⁻¹, g) δ_g ē` on `V`. It is a morphism of modules
by the antipode axiom `∑ a₍₁₎ β S(a₍₂₎) = ε(a) β`. -/
def repCoev (V : RepDouble G ω) : tensorUnit ⟶ tensorObj V (dualObj V) :=
  homOfBasis (((V.action betaElem).rTensor (dualObj V).carrier).comp (coevaluation ℂ V.carrier))
    fun g x c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_betaElem_coevaluation_apply,
        rTensor_betaElem_coevaluation_apply, map_smul, action_basis_sum_betaElem_tmul_coord,
        tensorUnit_action_apply, counit_basis, smul_smul, mul_comm]

/-- `coev_V(1) = ∑ᵢ β bᵢ ⊗ bⁱ`. -/
private lemma repCoev_apply_one (V : RepDouble G ω) :
    (repCoev V).hom (1 : ℂ) = ∑ i, V.action betaElem (𝔟[V] i) ⊗ₜ[ℂ] 𝔟[V].coord i := by
  rw [repCoev, homOfBasis_hom, LinearMap.comp_apply, rTensor_betaElem_coevaluation_apply, one_smul]

/-- The coevaluation in homogeneous components:
`coev_V(1) = ∑_a ω(a, a⁻¹, a) ∑ᵢ P_a bᵢ ⊗ P_{a⁻¹} bⁱ`, where `P_a` is the projection to degree
`a` (of `V`, respectively of `V^*`). -/
private lemma repCoev_apply_one_proj (V : RepDouble G ω) :
    (repCoev V).hom (1 : ℂ) =
      ∑ a : G, (ω.ω a a⁻¹ a : ℂ) •
        ∑ i, V.proj a (𝔟[V] i) ⊗ₜ[ℂ] (dualObj V).proj a⁻¹ (𝔟[V].coord i) := by
  have hproj (a : G) : (dualObj V).proj a⁻¹ = (V.proj a).dualMap := by
    ext φ v
    rw [dualObj_proj_apply, inv_inv, LinearMap.dualMap_apply]
  have hshift (a : G) : ∑ i, V.proj a (𝔟[V] i) ⊗ₜ[ℂ] (dualObj V).proj a⁻¹ (𝔟[V].coord i) =
      ∑ i, V.proj a (𝔟[V] i) ⊗ₜ[ℂ] 𝔟[V].coord i := by
    rw [hproj, sum_tmul_dualMap_coord 𝔟[V] (V.proj a) (V.proj a)]
    simp only [proj_proj_same]
  rw [repCoev_apply_one]
  simp only [hshift]
  simp only [action_betaElem_apply, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul', Finset.smul_sum]
  exact Finset.sum_comm

/-- First zig-zag computation: `(1 ⊗ ev_V) ∘ a_{V, V^*, V}` sends `coev_V(1) ⊗ v` to `v ⊗ 1`. The
associator contributes `ω(b, b⁻¹, b)⁻¹` on a vector `v` of degree `b`, which cancels the scalar by
which `β` acts. -/
private lemma lTensor_eval_assoc_coev_tmul (V : RepDouble G ω) (b : G) (v : V.carrier) :
    ((contractLeft ℂ V.carrier).lTensor V.carrier)
        (assocHomLinear V (dualObj V) V ((repCoev V).hom 1 ⊗ₜ[ℂ] V.proj b v)) =
      V.proj b v ⊗ₜ[ℂ] (1 : ℂ) := by
  -- The summand of `coev_V(1)` of degree `(a, a⁻¹)` only contributes for `a = b`.
  have hterm (a : G) (i) :
      ((contractLeft ℂ V.carrier).lTensor V.carrier)
        (assocHomLinear V (dualObj V) V
          ((V.proj a (𝔟[V] i) ⊗ₜ[ℂ] (dualObj V).proj a⁻¹ (𝔟[V].coord i)) ⊗ₜ[ℂ] V.proj b v)) =
      if a = b then (((ω.ω b b⁻¹ b)⁻¹ : ℂˣ) : ℂ) •
        ((𝔟[V].coord i (V.proj b v) • V.proj b (𝔟[V] i)) ⊗ₜ[ℂ] (1 : ℂ)) else 0 := by
    rw [assocHomLinear_proj, map_smul, LinearMap.lTensor_tmul, contractLeft_apply,
      dualObj_proj_apply, inv_inv, proj_proj]
    split_ifs with hab
    · subst hab
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    · rw [map_zero, TensorProduct.tmul_zero, smul_zero]
  have hrepr : V.proj b v = ∑ i, 𝔟[V].coord i (V.proj b v) • V.proj b (𝔟[V] i) := by
    calc V.proj b v = V.proj b (∑ i, 𝔟[V].repr (V.proj b v) i • 𝔟[V] i) := by
          rw [𝔟[V].sum_repr, proj_proj_same]
      _ = _ := by simp only [map_sum, map_smul, Module.Basis.coord_apply]
  rw [repCoev_apply_one_proj, TensorProduct.sum_tmul, map_sum, map_sum, Fintype.sum_eq_single b]
  · rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.sum_tmul, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ hterm b i]
    simp only [↓reduceIte, ← Finset.smul_sum, ← TensorProduct.sum_tmul]
    rw [← hrepr, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  · intro a hab
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.sum_tmul, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ hterm a i]
    simp [hab]

/-- Second zig-zag computation: `(ev_V ⊗ 1) ∘ a⁻¹_{V^*, V, V^*}` sends `φ ⊗ coev_V(1)` to
`1 ⊗ φ`. For `φ` of degree `g` the associator contributes `ω(g, g⁻¹, g)`, which cancels
`ω(g⁻¹, g, g⁻¹) = ω(g, g⁻¹, g)⁻¹` from the action of `β` in degree `g⁻¹`. -/
private lemma rTensor_eval_assocInv_tmul_coev (V : RepDouble G ω) (g : G)
    (φ : (dualObj V).carrier) :
    ((contractLeft ℂ V.carrier).rTensor (dualObj V).carrier)
        (assocInvLinear (dualObj V) V (dualObj V)
          ((dualObj V).proj g φ ⊗ₜ[ℂ] (repCoev V).hom 1)) =
      (1 : ℂ) ⊗ₜ[ℂ] (dualObj V).proj g φ := by
  -- The summand of `coev_V(1)` of degree `(a, a⁻¹)` only contributes for `a = g⁻¹`.
  have hterm (a : G) (i) :
      ((contractLeft ℂ V.carrier).rTensor (dualObj V).carrier)
        (assocInvLinear (dualObj V) V (dualObj V)
          ((dualObj V).proj g φ ⊗ₜ[ℂ]
            (V.proj a (𝔟[V] i) ⊗ₜ[ℂ] (dualObj V).proj a⁻¹ (𝔟[V].coord i)))) =
      if g⁻¹ = a then (ω.ω g g⁻¹ g : ℂ) •
        ((1 : ℂ) ⊗ₜ[ℂ] ((dualObj V).proj g φ (𝔟[V] i) • (dualObj V).proj g (𝔟[V].coord i)))
      else 0 := by
    rw [assocInvLinear_proj, map_smul, LinearMap.rTensor_tmul, contractLeft_apply,
      dualObj_proj_apply, proj_proj]
    split_ifs with hag
    · subst hag
      have hmove (c : ℂ) (ψ : (dualObj V).carrier) : c ⊗ₜ[ℂ] ψ = (1 : ℂ) ⊗ₜ[ℂ] (c • ψ) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [inv_inv, ← dualObj_proj_apply, hmove]
    · rw [map_zero, TensorProduct.zero_tmul, smul_zero]
  have hrepr : (dualObj V).proj g φ =
      ∑ i, (dualObj V).proj g φ (𝔟[V] i) • (dualObj V).proj g (𝔟[V].coord i) := by
    calc (dualObj V).proj g φ
        = (dualObj V).proj g (∑ i, (dualObj V).proj g φ (𝔟[V] i) • 𝔟[V].coord i) := by
          rw [𝔟[V].sum_dual_apply_smul_coord, proj_proj_same]
      _ = _ := by simp only [map_sum, map_smul]
  rw [repCoev_apply_one_proj, TensorProduct.tmul_sum, map_sum, map_sum,
    Fintype.sum_eq_single g⁻¹]
  · rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_sum, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ hterm g⁻¹ i]
    simp only [↓reduceIte, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
    rw [← hrepr, smul_smul, inv_inv, ω.inv_self_eq_inv g, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  · intro a hag
    rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_sum, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ hterm a i]
    simp [hag.symm]

/-- `V^*` is a right dual of `V` in `Rep(D^ω G)`. -/
@[instance_reducible]
def repExactPairing (V : RepDouble G ω) : ExactPairing V (dualObj V) where
  coevaluation' := repCoev V
  evaluation' := repEval V
  evaluation_coevaluation' := by
    -- It suffices to compare both sides on `1 ⊗ v` with `v` homogeneous.
    refine hom_ext <| TensorProduct.ext <| LinearMap.ext_ring <|
      eq_of_proj (V := V) fun b v ↦ ?_
    simp only [LinearMap.compr₂ₛₗ_apply, comp_hom, LinearMap.comp_apply, whiskerLeft_hom,
      whiskerRight_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_inv_hom, repEval,
      homOfBasis_hom, LinearEquiv.coe_toLinearMap, TensorProduct.rid_symm_apply]
    -- `TensorProduct.mk` is `⊗ₜ`, and the carrier of the unit object is `ℂ`.
    change ((contractLeft ℂ V.carrier).lTensor V.carrier) (assocHomLinear V (dualObj V) V
        (((repCoev V).hom.rTensor V.carrier) ((1 : ℂ) ⊗ₜ[ℂ] V.proj b v))) =
      TensorProduct.lid ℂ V.carrier ((1 : ℂ) ⊗ₜ[ℂ] V.proj b v) ⊗ₜ[ℂ] (1 : ℂ)
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul]
    exact lTensor_eval_assoc_coev_tmul V b v
  coevaluation_evaluation' := by
    -- It suffices to compare both sides on `φ ⊗ 1` with `φ` homogeneous.
    refine hom_ext <| TensorProduct.ext <| eq_of_proj (V := dualObj V) fun g φ ↦
      LinearMap.ext_ring ?_
    simp only [LinearMap.compr₂ₛₗ_apply, comp_hom, LinearMap.comp_apply, whiskerLeft_hom,
      whiskerRight_hom, associator_inv_hom, leftUnitor_inv_hom, rightUnitor_hom_hom, repEval,
      homOfBasis_hom, LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply]
    -- `TensorProduct.mk` is `⊗ₜ`, and the carrier of the unit object is `ℂ`.
    change ((contractLeft ℂ V.carrier).rTensor (dualObj V).carrier)
        (assocInvLinear (dualObj V) V (dualObj V)
          (((repCoev V).hom.lTensor (dualObj V).carrier) ((dualObj V).proj g φ ⊗ₜ[ℂ] (1 : ℂ)))) =
      (1 : ℂ) ⊗ₜ[ℂ] TensorProduct.rid ℂ (dualObj V).carrier ((dualObj V).proj g φ ⊗ₜ[ℂ] (1 : ℂ))
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul]
    exact rTensor_eval_assocInv_tmul_coev V g φ

/-- The right dual of `V` in `Rep(D^ω G)` is the dual module `V^*`. -/
@[instance_reducible]
instance instHasRightDual (V : RepDouble G ω) : HasRightDual V where
  rightDual := dualObj V
  exact := repExactPairing V

/-- `Rep(D^ω G)` is right rigid. -/
@[instance_reducible]
instance instRightRigidCategory : RightRigidCategory (RepDouble G ω) where

/-- The evaluation `ε_ V Vᘁ` of the rigid structure is the contraction `f ⊗ w ↦ f(w)`. -/
@[simp]
private lemma eval_hom (V : RepDouble G ω) :
    (ε_ V Vᘁ).hom = contractLeft ℂ V.carrier := by
  rw [show (ε_ V Vᘁ) = repEval V from rfl, repEval, homOfBasis_hom]

/-- The coevaluation `η_ V Vᘁ` of the rigid structure is `repCoev V`. -/
@[simp]
private lemma coev_hom (V : RepDouble G ω) :
    (η_ V Vᘁ).hom = (repCoev V).hom := by rfl

/-- Reads an element of the carrier of `Vᘁ` as a linear functional on `V`. -/
private abbrev asDual {V : RepDouble G ω} (φ : Vᘁ.carrier) : Module.Dual ℂ V.carrier := φ

/-- The dual `fᘁ` of a morphism is the transpose of its underlying linear map. -/
private lemma rightAdjointMate_hom {V W : RepDouble G ω} (f : V ⟶ W) :
    (fᘁ).hom = f.hom.dualMap := by
  have hev := congrArg Hom.hom (rightAdjointMate_comp_evaluation f)
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
  have h := LinearMap.congr_fun hev (φ ⊗ₜ[ℂ] v)
  simp only [comp_hom, LinearMap.comp_apply, whiskerLeft_hom, whiskerRight_hom, eval_hom] at h
  exact h

/-- Linear equivalence identifying the carrier of `Vᘁ` with `Module.Dual ℂ V.carrier`. -/
def dualCarrierEquiv (V : RepDouble G ω) : Vᘁ.carrier ≃ₗ[ℂ] Module.Dual ℂ V.carrier :=
  LinearEquiv.refl ℂ (Module.Dual ℂ V.carrier)

/-- Under `dualCarrierEquiv`, the action of `a` on `Vᘁ` is the transpose of the action of
`S(a)` on `V`. -/
theorem dualCarrierEquiv_action (V : RepDouble G ω) (a : TwistedDouble G ω)
    (φ : Vᘁ.carrier) (v : V.carrier) :
    dualCarrierEquiv V (Vᘁ.action a φ) v = dualCarrierEquiv V φ (V.action (antipode a) v) := by
  rfl

/-- The evaluation `ε_ V Vᘁ` is `φ ⊗ v ↦ φ(v)`. -/
theorem eval_hom_apply (V : RepDouble G ω) (φ : Vᘁ.carrier) (v : V.carrier) :
    (ε_ V Vᘁ).hom (φ ⊗ₜ[ℂ] v) = (dualCarrierEquiv V φ) v := by
  rw [eval_hom, contractLeft_apply]; rfl

/-! ### The pivotal structure -/

/-- The pivotal isomorphism `φ_V : V ≅ V^{**}`, `v ↦ (f ↦ f(β⁻¹ v))`: the double dual embedding
of vector spaces after the action of `β⁻¹`. It is a morphism of modules because
`S²(a) = β⁻¹ a β`. -/
def repPivotalIsoApp (V : RepDouble G ω) : V ≅ ((Vᘁ : RepDouble G ω)ᘁ : RepDouble G ω) :=
  isoOfLinearInverse
    ⟨(Module.evalEquiv ℂ V.carrier).toLinearMap.comp (V.action betaElemInv), fun a ↦ by
      apply LinearMap.ext; intro v; apply LinearMap.ext; intro φ
      let φ' : Module.Dual ℂ V.carrier := φ
      -- Unfold the double dual embedding and the action of `a` on `V^{**}` through `S²(a)`.
      change φ' ((V.action betaElemInv * V.action a) v) =
        φ' ((V.action (antipode (antipode a)) * V.action betaElemInv) v)
      rw [← map_mul, ← map_mul, antipode_comp_antipode, mul_assoc, betaElem_mul_inv, mul_one]⟩
    ((V.action betaElem).comp (Module.evalEquiv ℂ V.carrier).symm.toLinearMap)
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, action_betaElem_betaElemInv])
    (LinearMap.ext fun Φ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        action_betaElemInv_betaElem, LinearEquiv.apply_symm_apply])

/-- `φ_V(v)(f) = f(β⁻¹ v)`. -/
private lemma repPivotalIsoApp_hom_apply (V : RepDouble G ω) (v : V.carrier)
    (φ : Module.Dual ℂ V.carrier) :
    asDual ((repPivotalIsoApp V).hom.hom v) φ = φ (V.action betaElemInv v) := by
  unfold repPivotalIsoApp
  rw [isoOfLinearInverse_hom]
  rfl

/-- On a vector `v` of degree `a`, `φ_V(v)(f) = ω(a, a⁻¹, a)⁻¹ f(v)`. -/
private lemma repPivotalIsoApp_hom_proj (V : RepDouble G ω) (a : G) (v : V.carrier)
    (φ : Module.Dual ℂ V.carrier) :
    asDual ((repPivotalIsoApp V).hom.hom (V.proj a v)) φ =
      (((ω.ω a a⁻¹ a)⁻¹ : ℂˣ) : ℂ) * φ (V.proj a v) := by
  rw [repPivotalIsoApp_hom_apply, action_betaElemInv_proj, map_smul, smul_eq_mul]

/-- `φ_V⁻¹(Φ) = β · ev⁻¹(Φ)`, where `ev : V ≃ V^{**}` is the double dual embedding. -/
private lemma repPivotalIsoApp_inv_apply (V : RepDouble G ω)
    (Φ : Module.Dual ℂ (Module.Dual ℂ V.carrier)) :
    (repPivotalIsoApp V).inv.hom Φ =
      V.action betaElem ((Module.evalEquiv ℂ V.carrier).symm Φ) := by
  unfold repPivotalIsoApp
  rw [isoOfLinearInverse_inv_hom]
  rfl

/-- The pivotal structure `φ : 𝟭 ≅ (-)^{**}` of `Rep(D^ω G)` (Appendix B, proof of Lemma B.4):
`φ_V` is the double dual embedding of vector spaces after the action of `β⁻¹`. -/
def repPivotalIso : 𝟭 (RepDouble G ω) ≅ doubleRightDualFunctor (RepDouble G ω) :=
  NatIso.ofComponents repPivotalIsoApp fun {V W} f ↦ hom_ext <| LinearMap.ext fun v ↦
    LinearMap.ext fun (φ : Module.Dual ℂ W.carrier) ↦ by
      -- Unfold the identity functor, the double dual functor, and the composition of morphisms.
      change asDual ((repPivotalIsoApp W).hom.hom (f.hom v)) φ =
        asDual (((fᘁ)ᘁ).hom ((repPivotalIsoApp V).hom.hom v)) φ
      rw [rightAdjointMate_hom, rightAdjointMate_hom]
      -- Unfold the double transpose: `f^{**}(Φ)(φ) = Φ(φ ∘ f)`.
      change asDual ((repPivotalIsoApp W).hom.hom (f.hom v)) φ =
        asDual ((repPivotalIsoApp V).hom.hom v) (f.hom.dualMap φ)
      rw [repPivotalIsoApp_hom_apply, repPivotalIsoApp_hom_apply, LinearMap.dualMap_apply,
        hom_comm_apply f]

/-- Pairing `φ_V(v)` with a functional: the composite `V ⊗ Vᘁ ⟶ Vᘁᘁ ⊗ Vᘁ ⟶ 𝟙_` sends `v ⊗ f`
to `f(β⁻¹ v)`. -/
private lemma repPivotalIsoApp_eval_apply (V : RepDouble G ω) (v : V.carrier) (φ : Vᘁ.carrier) :
    ((repPivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)).hom (v ⊗ₜ[ℂ] φ) =
      (dualCarrierEquiv V φ) (V.action betaElemInv v) := by
  rw [comp_hom, whiskerRight_hom, LinearMap.comp_apply, LinearMap.rTensor_tmul, eval_hom,
    contractLeft_apply]
  exact repPivotalIsoApp_hom_apply V v (dualCarrierEquiv V φ)

/-! #### The pivotal structure is monoidal: the unit -/

/-- The comparison `(𝟙_)ᘁ ≅ 𝟙_` between the two right duals of the unit object evaluates a
functional on `ℂ` at `1`. -/
private lemma rightDualIso_unit_hom_apply (φ : (𝟙_ (RepDouble G ω))ᘁ.carrier) :
    (rightDualIso (X := 𝟙_ (RepDouble G ω)) HasRightDual.exact exactPairingUnit).hom.hom φ =
      dualCarrierEquiv (𝟙_ (RepDouble G ω)) φ (1 : ℂ) := by
  have h := LinearMap.congr_fun (congrArg Hom.hom (rightDualIso_hom_whiskerRight_evaluation
    (X := 𝟙_ (RepDouble G ω)) HasRightDual.exact exactPairingUnit))
    (φ ⊗ₜ[ℂ] ((1 : ℂ) : (𝟙_ (RepDouble G ω)).carrier))
  rw [TauCeti.ExactPairing.unit_evaluation, comp_hom, LinearMap.comp_apply, whiskerRight_hom,
    LinearMap.rTensor_tmul, rightUnitor_hom_hom, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, eval_hom_apply] at h
  exact (one_smul ℂ _).symm.trans h

/-- `β⁻¹` acts trivially on the unit object, because `ε(β⁻¹) = 1`. -/
private lemma tensorUnit_action_betaElemInv (c : ℂ) :
    (tensorUnit (ω := ω)).action betaElemInv c = c := by
  rw [tensorUnit_action_apply, betaElemInv_def, map_sum, Fintype.sum_eq_single 1]
  · simp
  · intro g hg; simp [hg]

/-- The pivotal isomorphism of the unit object is the unit comparison of the double dual
functor. -/
private lemma repPivotalIso_unit :
    repPivotalIso.hom.app (𝟙_ (RepDouble G ω)) =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor (RepDouble G ω)) := by
  rw [doubleRightDualFunctor_ε]
  -- The component of `repPivotalIso` at the unit object is `repPivotalIsoApp (𝟙_ _)`.
  change (repPivotalIsoApp (𝟙_ (RepDouble G ω))).hom = _
  -- Compare the two morphisms `𝟙_ ⟶ (𝟙_)ᘁᘁ` after pairing with `(𝟙_)ᘁ`.
  refine rightHom_ext (X := (𝟙_ (RepDouble G ω))ᘁ) (Y := ((𝟙_ (RepDouble G ω))ᘁ)ᘁ) ?_
  rw [comp_whiskerRight, Category.assoc, ExactPairing.rightMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualIso_inv_whiskerRight_evaluation,
    TauCeti.ExactPairing.unit_evaluation]
  refine hom_ext <| TensorProduct.ext' fun c φ ↦ ?_
  rw [repPivotalIsoApp_eval_apply, comp_hom, LinearMap.comp_apply, whiskerLeft_hom,
    LinearMap.lTensor_tmul, rightUnitor_hom_hom, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, rightDualIso_unit_hom_apply]
  -- The unit object is `tensorUnit`, with carrier `ℂ`.
  change dualCarrierEquiv (𝟙_ (RepDouble G ω)) φ ((tensorUnit (ω := ω)).action betaElemInv c) =
    dualCarrierEquiv (𝟙_ (RepDouble G ω)) φ (1 : ℂ) • (c : ℂ)
  rw [tensorUnit_action_betaElemInv, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
    smul_eq_mul, mul_one]

/-! #### The pivotal structure is monoidal: tensor products -/

/-- A tensor of vectors of degrees `a` and `b` has degree `a * b`. -/
private lemma tensor_proj_tmul_proj (X Y : RepDouble G ω) (a b : G) (x : X.carrier)
    (y : Y.carrier) :
    (X ⊗ Y).proj (a * b) (X.proj a x ⊗ₜ[ℂ] Y.proj b y) = X.proj a x ⊗ₜ[ℂ] Y.proj b y := by
  -- The tensor product of the monoidal structure is `tensorObj`.
  change (tensorObj X Y).proj (a * b) _ = _
  rw [tensorObj_proj_tmul, ite_eq_left rfl]

/-- Through the comparison `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ`, the evaluation of `(X ⊗ Y)ᘁ` contracts `Xᘁ`
with `X` and then `Yᘁ` with `Y`, after reassociating. -/
private lemma rightDualTensorIso_inv_evaluation (X Y : RepDouble G ω) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ =
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ≫
        Yᘁ ◁ (λ_ Y).hom ≫ ε_ Y Yᘁ := by
  rw [rightDualTensorIso_inv_whiskerRight_evaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The comparison `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ` on homogeneous elements: for `ψ ∈ Y^*` of degree `c`,
`φ ∈ X^*` of degree `d`, and `x`, `y` of degrees `a`, `b`, the functional `ψ ⊗ φ` sends `x ⊗ y`
to `ω(b⁻¹, a⁻¹, ab)⁻¹ ω(a⁻¹, a, b) ψ(y) φ(x)` if `c = b⁻¹` and `d = a⁻¹`, and to `0` otherwise.
The two scalars come from the two associators in `rightDualTensorIso_inv_evaluation`. -/
private lemma repRightDualTensorIso_inv_apply (X Y : RepDouble G ω) (a b c d : G)
    (ψ : (dualObj Y).carrier) (φ : (dualObj X).carrier) (x : X.carrier) (y : Y.carrier) :
    asDual ((rightDualTensorIso X Y).inv.hom ((dualObj Y).proj c ψ ⊗ₜ[ℂ] (dualObj X).proj d φ))
      (X.proj a x ⊗ₜ[ℂ] Y.proj b y) =
      if c = b⁻¹ ∧ d = a⁻¹ then
        (((ω.ω b⁻¹ a⁻¹ (a * b))⁻¹ : ℂˣ) : ℂ) * (ω.ω a⁻¹ a b : ℂ) *
          ((dualObj Y).proj b⁻¹ ψ (Y.proj b y)) * ((dualObj X).proj a⁻¹ φ (X.proj a x))
      else 0 := by
  have hxy := tensor_proj_tmul_proj X Y a b x y
  have hpt := LinearMap.congr_fun (congrArg Hom.hom (rightDualTensorIso_inv_evaluation X Y))
    (((dualObj Y).proj c ψ ⊗ₜ[ℂ] (dualObj X).proj d φ) ⊗ₜ[ℂ] (X.proj a x ⊗ₜ[ℂ] Y.proj b y))
  have hLHS : (((rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom)
      (((dualObj Y).proj c ψ ⊗ₜ[ℂ] (dualObj X).proj d φ) ⊗ₜ[ℂ] (X.proj a x ⊗ₜ[ℂ] Y.proj b y)) =
      asDual ((rightDualTensorIso X Y).inv.hom ((dualObj Y).proj c ψ ⊗ₜ[ℂ] (dualObj X).proj d φ))
        (X.proj a x ⊗ₜ[ℂ] Y.proj b y) := by
    simp only [comp_hom, LinearMap.comp_apply, whiskerRight_hom, eval_hom]
    rfl
  rw [← hLHS, hpt]
  simp only [comp_hom, LinearMap.comp_apply, associator_hom_hom, associator_inv_hom,
    leftUnitor_hom_hom, whiskerLeft_hom, whiskerRight_hom, eval_hom]
  -- The carriers of `Xᘁ`, `Yᘁ` are the dual spaces, so that the lemmas on homogeneous tensors
  -- apply.
  change (contractLeft ℂ Y.carrier)
    ((LinearMap.lTensor Yᘁ.carrier ↑(TensorProduct.lid ℂ Y.carrier))
      ((LinearMap.lTensor Yᘁ.carrier (LinearMap.rTensor Y.carrier (contractLeft ℂ X.carrier)))
        ((LinearMap.lTensor Yᘁ.carrier (Xᘁ.assocInvLinear X Y))
          ((Yᘁ.assocHomLinear Xᘁ (X ⊗ Y))
            ((Yᘁ.proj c) ψ ⊗ₜ[ℂ] (Xᘁ.proj d) φ ⊗ₜ[ℂ] (X.proj a x ⊗ₜ[ℂ] Y.proj b y)))))) = _
  -- The first associator gives `ω(c, d, ab)⁻¹`, the second `ω(d, a, b)`; then contract with `x`.
  rw [← hxy, assocHomLinear_proj, map_smul, map_smul, map_smul, map_smul,
    LinearMap.lTensor_tmul, hxy, assocInvLinear_proj, TensorProduct.tmul_smul, map_smul,
    map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, contractLeft_apply,
    show asDual (Xᘁ.proj d φ) (X.proj a x) = (dualObj X).proj d φ (X.proj a x) from rfl]
  by_cases hd : d = a⁻¹
  · subst hd
    -- Contract with `y`.
    rw [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
      TensorProduct.tmul_smul, map_smul, contractLeft_apply,
      show asDual (Yᘁ.proj c ψ) (Y.proj b y) = (dualObj Y).proj c ψ (Y.proj b y) from rfl]
    by_cases hc : c = b⁻¹
    · subst hc
      rw [ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · rw [ite_eq_right (fun h ↦ hc h.left), dualObj_proj_apply_proj_of_ne Y hc, smul_zero,
        smul_zero, smul_zero]
  · rw [ite_eq_right (fun h ↦ hd h.right), dualObj_proj_apply_proj_of_ne X hd,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero,
      smul_zero]

/-- The pivotal isomorphisms are compatible with the comparisons `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ` and
`Xᘁᘁ ⊗ Yᘁᘁ ≅ (Yᘁ ⊗ Xᘁ)ᘁ`. On vectors of degrees `a` and `b` this is the identity
`pivotal_cocycle_mul` between `ω(ab, (ab)⁻¹, ab)` and `ω(a, a⁻¹, a) ω(b, b⁻¹, b)`. -/
private lemma repPivotalIsoApp_tensor_comp (X Y : RepDouble G ω) :
    (repPivotalIsoApp (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ =
      ((repPivotalIsoApp X).hom ⊗ₘ (repPivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv := by
  -- Evaluate both sides on `x ⊗ y`, and the resulting functionals on `ψ ⊗ φ`, all homogeneous.
  refine hom_ext <| eq_of_proj₂ fun a b x y ↦ LinearMap.ext fun z ↦
    LinearMap.congr_fun (eq_of_proj₂ (V := dualObj Y) (W := dualObj X)
      (f₁ := (((repPivotalIsoApp (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ).hom)
        (X.proj a x ⊗ₜ[ℂ] Y.proj b y))
      (f₂ := ((((repPivotalIsoApp X).hom ⊗ₘ (repPivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv).hom) (X.proj a x ⊗ₜ[ℂ] Y.proj b y))
      fun c d ψ φ ↦ ?_) z
  have hxy := tensor_proj_tmul_proj X Y a b x y
  -- `φ_X(x)` and `φ_Y(y)` are again homogeneous of degrees `a` and `b`.
  have hpx : ((Xᘁ : RepDouble G ω)ᘁ : RepDouble G ω).proj a
        ((repPivotalIsoApp X).hom.hom (X.proj a x)) =
      (repPivotalIsoApp X).hom.hom (X.proj a x) := by
    rw [← hom_comm_proj (repPivotalIsoApp X).hom, proj_proj_same]
  have hpy : ((Yᘁ : RepDouble G ω)ᘁ : RepDouble G ω).proj b
        ((repPivotalIsoApp Y).hom.hom (Y.proj b y)) =
      (repPivotalIsoApp Y).hom.hom (Y.proj b y) := by
    rw [← hom_comm_proj (repPivotalIsoApp Y).hom, proj_proj_same]
  simp only [comp_hom, LinearMap.comp_apply, rightAdjointMate_hom, tensorHom_hom]
  rw [LinearMap.dualMap_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, ← hxy,
    repPivotalIsoApp_hom_proj (X ⊗ Y), hxy,
    repRightDualTensorIso_inv_apply X Y a b c d ψ φ x y]
  rw [← hpx, ← hpy]
  have hR' := repRightDualTensorIso_inv_apply (dualObj Y) (dualObj X) c d a b
    ((repPivotalIsoApp X).hom.hom (X.proj a x)) ((repPivotalIsoApp Y).hom.hom (Y.proj b y)) ψ φ
  -- The carriers of `Xᘁ`, `Yᘁ` and of their duals are dual spaces.
  change _ = asDual ((rightDualTensorIso (dualObj Y) (dualObj X)).inv.hom
      ((dualObj (dualObj X)).proj a ((repPivotalIsoApp X).hom.hom (X.proj a x)) ⊗ₜ[ℂ]
        (dualObj (dualObj Y)).proj b ((repPivotalIsoApp Y).hom.hom (Y.proj b y))))
      ((dualObj Y).proj c ψ ⊗ₜ[ℂ] (dualObj X).proj d φ)
  rw [hR']
  by_cases hcd : c = b⁻¹ ∧ d = a⁻¹
  · rcases hcd with ⟨rfl, rfl⟩
    have hcond : a = a⁻¹⁻¹ ∧ b = b⁻¹⁻¹ := ⟨(inv_inv a).symm, (inv_inv b).symm⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hcond]
    have hx' : (dualObj (dualObj X)).proj a⁻¹⁻¹ ((repPivotalIsoApp X).hom.hom (X.proj a x)) =
        (repPivotalIsoApp X).hom.hom (X.proj a x) := by rw [inv_inv]; exact hpx
    have hy' : (dualObj (dualObj Y)).proj b⁻¹⁻¹ ((repPivotalIsoApp Y).hom.hom (Y.proj b y)) =
        (repPivotalIsoApp Y).hom.hom (Y.proj b y) := by rw [inv_inv]; exact hpy
    rw [hx', hy']
    -- Read the values of `φ_X(x)` and `φ_Y(y)` on functionals through `asDual`.
    change (((ω.ω (a * b) (a * b)⁻¹ (a * b))⁻¹ : ℂˣ) : ℂ) * _ =
      (((ω.ω a⁻¹⁻¹ b⁻¹⁻¹ (b⁻¹ * a⁻¹))⁻¹ : ℂˣ) : ℂ) * (ω.ω b⁻¹⁻¹ b⁻¹ a⁻¹ : ℂ) *
        asDual ((repPivotalIsoApp X).hom.hom (X.proj a x)) ((dualObj X).proj a⁻¹ φ) *
        asDual ((repPivotalIsoApp Y).hom.hom (Y.proj b y)) ((dualObj Y).proj b⁻¹ ψ)
    rw [inv_inv, inv_inv, repPivotalIsoApp_hom_proj, repPivotalIsoApp_hom_proj]
    have hsc : (ω.ω (a * b) (a * b)⁻¹ (a * b))⁻¹ * ((ω.ω b⁻¹ a⁻¹ (a * b))⁻¹ * ω.ω a⁻¹ a b) =
        (ω.ω a b (b⁻¹ * a⁻¹))⁻¹ * ω.ω b b⁻¹ a⁻¹ * (ω.ω a a⁻¹ a)⁻¹ * (ω.ω b b⁻¹ b)⁻¹ :=
      pivotal_cocycle_mul_inv ω a b
    have hscC := congrArg Units.val hsc
    simp only [Units.val_mul] at hscC
    linear_combination
      ((dualObj Y).proj b⁻¹ ψ (Y.proj b y)) * ((dualObj X).proj a⁻¹ φ (X.proj a x)) * hscC
  · have hcond : ¬ (a = d⁻¹ ∧ b = c⁻¹) := fun ⟨ha, hb⟩ ↦
      hcd ⟨by rw [hb, inv_inv], by rw [ha, inv_inv]⟩
    rw [ite_eq_right hcd, ite_eq_right hcond, mul_zero]

/-- The pivotal isomorphism of a tensor product is the tensor product of the pivotal
isomorphisms, followed by the tensor comparison of the double dual functor. -/
private lemma repPivotalIso_tensor (X Y : RepDouble G ω) :
    repPivotalIso.hom.app (X ⊗ Y) =
      ((repPivotalIso.hom.app X) ⊗ₘ (repPivotalIso.hom.app Y)) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (RepDouble G ω)) X Y := by
  rw [doubleRightDualFunctor_μ]
  -- The components of `repPivotalIso` are the isomorphisms `repPivotalIsoApp`.
  change (repPivotalIsoApp (X ⊗ Y)).hom =
    ((repPivotalIsoApp X).hom ⊗ₘ (repPivotalIsoApp Y).hom) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ
  calc (repPivotalIsoApp (X ⊗ Y)).hom
    _ = (repPivotalIsoApp (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ ≫
          ((rightDualTensorIso X Y).hom)ᘁ := by
        rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, repPivotalIsoApp_tensor_comp, Category.assoc]

/-- The pivotal structure of `Rep(D^ω G)` is a monoidal natural transformation. -/
instance repPivotalIso_isMonoidal : NatTrans.IsMonoidal (repPivotalIso (G := G) (ω := ω)).hom where
  unit := by simpa using repPivotalIso_unit (G := G) (ω := ω)
  tensor X Y := by simpa using repPivotalIso_tensor (G := G) (ω := ω) X Y

/-- `Rep(D^ω G)` is rigid: the left dual of `V` is again `V^*`, through `V ≅ V^{**}`. -/
instance instRigidCategory : RigidCategory (RepDouble G ω) :=
  TauCeti.rigidCategoryOfIsoDoubleRightDual (repPivotalIso (G := G) (ω := ω)).app

/-- `Rep(D^ω G)` is a pivotal category, with pivotal structure `repPivotalIso`. -/
instance instPivotalCategory : TauCeti.PivotalCategory (RepDouble G ω) where
  pivotalIso := repPivotalIso (G := G) (ω := ω)
  pivotalIso_isMonoidal := repPivotalIso_isMonoidal (G := G) (ω := ω)

/-- The components of the pivotal structure are the isomorphisms `repPivotalIsoApp`. -/
private lemma pivotalIsoApp_hom_eq (V : RepDouble G ω) :
    (TauCeti.pivotalIsoApp V).hom = (repPivotalIsoApp V).hom := by
  rw [← TauCeti.pivotalIso_hom_app V]; rfl

/-- The inverse components of the pivotal structure are those of `repPivotalIsoApp`. -/
private lemma pivotalIsoApp_inv_eq (V : RepDouble G ω) :
    (TauCeti.pivotalIsoApp V).inv = (repPivotalIsoApp V).inv := by
  rw [← TauCeti.pivotalIso_inv_app V]; rfl

/-- Pairing the pivotal isomorphism with a functional: the composite
`V ⊗ Vᘁ ⟶ Vᘁᘁ ⊗ Vᘁ ⟶ 𝟙_` sends `v ⊗ f` to `f(β⁻¹ v)`. -/
theorem pivotal_eval_hom_apply (V : RepDouble G ω) (v : V.carrier) (φ : Vᘁ.carrier) :
    ((TauCeti.pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)).hom (v ⊗ₜ[ℂ] φ) =
      (dualCarrierEquiv V φ) (V.action betaElemInv v) := by
  rw [pivotalIsoApp_hom_eq, repPivotalIsoApp_eval_apply]

/-! ### Traces and dimensions -/

/-- In `Rep(D^ω G)` the right categorical trace is the trace of the underlying linear map:
`tr(f) = ∑ᵢ bⁱ(β⁻¹ f(β bᵢ)) = ∑ᵢ bⁱ(f bᵢ)`, since `f` commutes with the action of `β`. -/
theorem rightTrace_repDouble_eq_smul {V : RepDouble G ω} (f : V ⟶ V) :
    TauCeti.rightTrace f = (LinearMap.trace ℂ V.carrier f.hom) • 𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [rightTrace_def, pivotalExactPairing_evaluation, pivotalIsoApp_hom_eq]
  refine hom_ext <| LinearMap.ext_ring ?_
  calc (η_ V Vᘁ ≫ f ▷ Vᘁ ≫ (repPivotalIsoApp V).hom ▷ Vᘁ ≫
        ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)).hom (1 : ℂ)
    _ = ∑ i, ((repPivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)).hom
          (f.hom (V.action betaElem (𝔟[V] i)) ⊗ₜ[ℂ] 𝔟[V].coord i) := by
        rw [comp_hom, comp_hom, LinearMap.comp_apply, LinearMap.comp_apply, coev_hom,
          repCoev_apply_one, whiskerRight_hom, map_sum, map_sum]
        rfl
    _ = ∑ i, 𝔟[V].coord i (f.hom (𝔟[V] i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [repPivotalIsoApp_eval_apply, hom_comm_apply f, action_betaElemInv_betaElem]
        rfl
    _ = ((LinearMap.trace ℂ V.carrier f.hom) • 𝟙 (𝟙_ (RepDouble G ω))).hom (1 : ℂ) := by
        rw [smul_hom, id_hom, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
          trace_eq_sum_coord 𝔟[V]]

/-- One summand of the left trace: for `φ ∈ V^*` and `Φ ∈ V^{**}`,
`(β · φ)(f(φ_V⁻¹ Φ)) = Φ(φ ∘ f)`, because `S(β) = β⁻¹` and `f` commutes with the action of
`β`. -/
private lemma action_betaElem_apply_pivotalInv (V : RepDouble G ω) (f : V ⟶ V)
    (φ : Module.Dual ℂ V.carrier) (Φ : Module.Dual ℂ (Module.Dual ℂ V.carrier)) :
    ((dualObj V).action betaElem φ) (f.hom ((repPivotalIsoApp V).inv.hom Φ)) =
      Φ (f.hom.dualMap φ) := by
  rw [dualObj_action_apply, antipode_betaElem, repPivotalIsoApp_inv_apply, hom_comm_apply f,
    action_betaElemInv_betaElem, ← LinearMap.dualMap_apply, Module.apply_evalEquiv_symm_apply]

/-- In `Rep(D^ω G)` the left categorical trace is the trace of the underlying linear map. It is
computed as the trace of the transpose of `f` on `V^*`. -/
theorem leftTrace_repDouble_eq_smul {V : RepDouble G ω} (f : V ⟶ V) :
    TauCeti.leftTrace f = (LinearMap.trace ℂ V.carrier f.hom) • 𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [leftTrace_def, pivotalExactPairing_coevaluation, pivotalIsoApp_inv_eq, Category.assoc]
  refine hom_ext <| LinearMap.ext_ring ?_
  calc (η_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ) ≫ Vᘁ ◁ (repPivotalIsoApp V).inv ≫ Vᘁ ◁ f ≫
        ε_ V Vᘁ).hom (1 : ℂ)
    _ = ∑ i, ((dualObj V).action betaElem (𝔟[dualObj V] i))
          (f.hom ((repPivotalIsoApp V).inv.hom (𝔟[dualObj V].coord i))) := by
        rw [comp_hom, comp_hom, comp_hom, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, coev_hom, whiskerLeft_hom, whiskerLeft_hom, eval_hom]
        rw [repCoev_apply_one Vᘁ, map_sum, map_sum, map_sum]
        rfl
    _ = ∑ i, 𝔟[dualObj V].coord i (f.hom.dualMap (𝔟[dualObj V] i)) :=
        Finset.sum_congr rfl fun i _ ↦ action_betaElem_apply_pivotalInv V f _ _
    _ = LinearMap.trace ℂ (Module.Dual ℂ V.carrier) f.hom.dualMap :=
        (trace_eq_sum_coord 𝔟[dualObj V] f.hom.dualMap).symm
    _ = LinearMap.trace ℂ V.carrier f.hom := LinearMap.trace_transpose' f.hom
    _ = ((LinearMap.trace ℂ V.carrier f.hom) • 𝟙 (𝟙_ (RepDouble G ω))).hom (1 : ℂ) := by
        rw [smul_hom, id_hom, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

/-- `Rep(D^ω G)` is spherical: both categorical traces are the trace of linear maps. -/
instance instSphericalCategory : TauCeti.SphericalCategory (RepDouble G ω) where
  leftTrace_eq_rightTrace f := by
    rw [leftTrace_repDouble_eq_smul, rightTrace_repDouble_eq_smul]

/-- The categorical trace of an endomorphism `f` of `V ∈ Rep(D^ω G)` is the trace of the
underlying linear map (as a multiple of the identity of the unit object). -/
theorem trace_repDouble_eq_smul {V : RepDouble G ω} (f : V ⟶ V) :
    TauCeti.trace f = (LinearMap.trace ℂ V.carrier f.hom) • 𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [TauCeti.trace_eq_leftTrace]
  exact leftTrace_repDouble_eq_smul f

/-- The quantum dimension of `V ∈ Rep(D^ω G)` is its dimension as a vector space. -/
theorem quantumDim_repDouble_eq_smul (V : RepDouble G ω) :
    TauCeti.quantumDim V = (Module.finrank ℂ V.carrier : ℂ) • 𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [← TauCeti.trace_id, trace_repDouble_eq_smul]
  simp [LinearMap.trace_id]

/-! ### The twist and the ribbon structure -/

/-- The balanced structure on `Rep(D^ω G)` induced by its braiding and pivotal structure. -/
instance instBalancedCategory : TauCeti.BalancedCategory (RepDouble G ω) :=
  TauCeti.balancedOfBraidedPivotal (RepDouble G ω)

/-- The twist of `Rep(D^ω G)` is, by definition, the one of the braided pivotal structure:
the pivotal isomorphism followed by the inverse of the Drinfeld isomorphism. -/
theorem twist_repDouble_eq_balancedOfBraidedPivotal (V : RepDouble G ω) :
    (TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app V =
      (TauCeti.balancedOfBraidedPivotal (RepDouble G ω)).twist.hom.app V := by rfl

/-- The action of the central element `v⁻¹ = ∑_g δ_g ḡ` on `V`, as an endomorphism of `V` in
`Rep(D^ω G)`. -/
def ribbonInvHom (V : RepDouble G ω) : V ⟶ V where
  hom := V.action ribbonInv
  comm a := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
      ribbonInv_mul_comm]

/-- The linear map underlying `ribbonInvHom V` is the action of `v⁻¹`. -/
@[simp]
theorem ribbonInvHom_hom (V : RepDouble G ω) :
    (ribbonInvHom V).hom = V.action ribbonInv := by
  rfl

/-- `v⁻¹ = ∑_g δ_g ḡ` acts on a vector of degree `a` as `δ_a ā`. -/
private lemma action_ribbonInv_proj (V : RepDouble G ω) (a : G) (v : V.carrier) :
    V.action ribbonInv (V.proj a v) = V.action (basis a a) v := by
  rw [ribbonInv_def, map_sum, LinearMap.sum_apply, Fintype.sum_eq_single a]
  · rw [action_basis_proj, ite_eq_left (by group)]
  · intro g hga
    rw [action_basis_proj, ite_eq_right]
    intro h
    have h₂ : g * g = g * a * g⁻¹ * g := by rw [← h]
    exact hga (mul_left_cancel (h₂.trans (by group)))

/-- The product computing the Drinfeld isomorphism on a vector of degree `a`:
`S(δ_{aba⁻¹} ā) δ_a ā = ω(a, a⁻¹, a)⁻¹ δ_a ē` if `b = a⁻¹`, and `0` otherwise. -/
private lemma antipode_basis_mul_basis_self (a b : G) :
    antipode (basis (ω := ω) (a * b * a⁻¹) a) * basis a a =
      if b = a⁻¹ then (((ω.ω a a⁻¹ a)⁻¹ : ℂˣ) : ℂ) • basis a 1 else 0 := by
  split_ifs with hb
  · have h₁ : a * b * a⁻¹ = a⁻¹ := by rw [hb]; group
    rw [h₁, antipode_basis, smul_mul_assoc, basis_mul_basis, ite_eq_left (by group), inv_inv,
      smul_smul, inv_mul_cancel, one_mul, ← Units.val_mul, twist_drinfeld_scalar]
  · rw [antipode_basis, smul_mul_assoc, basis_mul_basis, ite_eq_right, smul_zero]
    intro h
    have h' : b⁻¹ = a := by simpa [mul_assoc] using h
    exact hb (by rw [← h', inv_inv])

/-- The twist of `Rep(D^ω G)` is the action of the inverse ribbon element:
`θ_V = ρ(v⁻¹)` with `v⁻¹ = ∑_g δ_g ḡ`.

Equivalently `φ_V = u_V ∘ ρ(v⁻¹)`, where `u_V : V ≅ V^{**}` is the Drinfeld isomorphism. Pairing
with `f ∈ V^*` and using the `R`-matrix, this says `f(β⁻¹ v) = f(S(δ_{aba⁻¹} ā) δ_a ā v)` for `v`
of degree `a` and `f` of degree `b`. -/
theorem twist_repDouble_eq_ribbonInv (V : RepDouble G ω) :
    TauCeti.BalancedCategory.twist.hom.app V = ribbonInvHom V := by
  rw [show TauCeti.BalancedCategory.twist.hom.app V =
    (TauCeti.pivotalIsoApp V).hom ≫ (TauCeti.drinfeldIso V).inv from
      TauCeti.balancedOfBraidedPivotal_twist_hom_app V]
  rw [Iso.comp_inv_eq]
  apply rightHom_ext (X := Vᘁ)
  rw [comp_whiskerRight, Category.assoc, TauCeti.drinfeldIso_hom_comp_evaluation]
  refine hom_ext <| eq_of_proj₂ (V := V) (W := dualObj V) fun a b v φ ↦ ?_
  have hR : ((ribbonInvHom V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ).hom)
        (V.proj a v ⊗ₜ[ℂ] (dualObj V).proj b φ) =
      φ (V.action (antipode (basis (a * b * a⁻¹) a) * basis a a) v) := by
    simp only [comp_hom, LinearMap.comp_apply, whiskerRight_hom, eval_hom, braiding_hom_hom,
      ribbonInvHom_hom]
    rw [LinearMap.rTensor_tmul, action_ribbonInv_proj, ← proj_action_basis_same V a a v]
    -- The carrier of `Vᘁ` is the dual space, so that `braidingHomLinear_proj` applies.
    change (contractLeft ℂ V.carrier) ((V.braidingHomLinear (dualObj V))
      (V.proj a (V.action (basis a a) v) ⊗ₜ[ℂ] (dualObj V).proj b φ)) = _
    rw [braidingHomLinear_proj, proj_action_basis_same V, contractLeft_apply,
      dualObj_action_apply, map_mul, mul_apply_eq_comp]
  calc (((TauCeti.pivotalIsoApp V).hom ▷ Vᘁ ≫ ε_ Vᘁ ((Vᘁ : RepDouble G ω)ᘁ)).hom)
        (V.proj a v ⊗ₜ[ℂ] (dualObj V).proj b φ)
    _ = (dualObj V).proj b φ (V.action betaElemInv (V.proj a v)) :=
        pivotal_eval_hom_apply V _ _
    _ = φ (V.action (antipode (basis (a * b * a⁻¹) a) * basis a a) v) := by
        rw [action_betaElemInv_proj, map_smul, antipode_basis_mul_basis_self]
        split_ifs with hb
        · rw [hb, dualObj_proj_apply, inv_inv, proj_proj_same, map_smul, LinearMap.smul_apply,
            map_smul, proj_def]
        · rw [dualObj_proj_apply_proj_of_ne V hb, smul_zero, map_zero, LinearMap.zero_apply,
            map_zero]
    _ = _ := hR.symm

/-- **`Rep(D^ω G)` is a ribbon category** (Section 2.2): the twist `θ_V = ρ(v⁻¹)` satisfies
`θ_{V^*} = (θ_V)^*`, because `S(v⁻¹) = v⁻¹`. -/
instance instRibbonCategory : TauCeti.RibbonCategory (RepDouble G ω) where
  twist_rightDual V := by
    rw [twist_repDouble_eq_ribbonInv, twist_repDouble_eq_ribbonInv]
    refine hom_ext ?_
    rw [rightAdjointMate_hom]
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    -- The action of `v⁻¹` on `Vᘁ` is the action on the dual module `dualObj V`.
    change ((dualObj V).action ribbonInv φ) v = (V.action ribbonInv).dualMap φ v
    rw [dualObj_action_apply, LinearMap.dualMap_apply, antipode_ribbonInv]

end RepDouble

end Papers.arxiv_1808_05060
