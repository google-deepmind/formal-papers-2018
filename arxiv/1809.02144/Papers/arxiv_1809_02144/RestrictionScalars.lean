module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilaria Castellano, "Topological entropy for
   locally linearly compact vector spaces and field extensions", arXiv:1809.02144 (v1),
   https://arxiv.org/abs/1809.02144v1, DOI: https://doi.org/10.1515/taa-2020-0005. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_02144.LinearlyCompactDuality

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Restriction of Scalars on Linearly Compact and Locally Linearly Compact Vector Spaces

This module formalizes restriction of scalars $\mathrm{Res}_F^K$ along a field extension
$F \leq K$ on linearly compact and locally linearly compact vector spaces in Lean with standard
Lean axioms, together with the necessity of finite extension degree $[K : F] < \infty$ in the
discrete linearly compact setting.

## Main declarations

* `Papers.arxiv_1809_02144.Res`: restricted `F`-vector space wrapper with induced topology.
* `Papers.arxiv_1809_02144.Res.comapSubmodule`,
  `Papers.arxiv_1809_02144.Res.quotientLinearEquiv`,
  `Papers.arxiv_1809_02144.Res.quotientEquiv`, `Papers.arxiv_1809_02144.Res.finrank_quotient`:
  restricted submodules, quotients, and $\dim_F(V/U) = [K : F] \cdot \dim_K(V/U)$.
* `Papers.arxiv_1809_02144.Res.map`, `Papers.arxiv_1809_02144.Res.equivOfEquiv`,
  `Papers.arxiv_1809_02144.Res.prodEquiv`, `Papers.arxiv_1809_02144.Res.piEquiv`,
  `Papers.arxiv_1809_02144.Res.fieldEquivPi`: functoriality and product preservation.
* `Papers.arxiv_1809_02144.Res.isLinearlyCompact`, `Papers.arxiv_1809_02144.Res.openLCSubspace`,
  `Papers.arxiv_1809_02144.Res.hasBasis_openLCSubspace`,
  `Papers.arxiv_1809_02144.Res.isLocallyLinearlyCompact`,
  `Papers.arxiv_1809_02144.Res.addGroupFilterBasis`,
  `Papers.arxiv_1809_02144.Res.topology_eq_filterBasis`: preservation of LC/LLC and filter-basis
  topology equivalence.
* `Papers.arxiv_1809_02144.isLinearlyCompact_res_self_iff_finiteDimensional`,
  `Papers.arxiv_1809_02144.isLinearlyCompact_discrete_extension_iff`: necessity/sufficiency of
  finite extension degree for discrete linearly compact extensions.

## Source correspondence

* `arXiv:1809.02144v1`, §3.1 (`eq:resLC`): `Res`, `Res.isLinearlyCompact`,
  `isLinearlyCompact_res_self_iff_finiteDimensional`.
* `arXiv:1809.02144v1`, §3.2: `isLinearlyCompact_discrete_extension_iff`.
* `arXiv:1809.02144v1`, §3.3 (`eq:resLLC`): `Res.map`, `Res.equivOfEquiv`,
  `Res.openLCSubspace`, `Res.hasBasis_openLCSubspace`, `Res.isLocallyLinearlyCompact`,
  `Res.addGroupFilterBasis`, `Res.topology_eq_filterBasis`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Pointwise

namespace Papers.arxiv_1809_02144

universe u v w

/-- Wrapper type representing the restriction of scalars of a `K`-vector space `V` to a subfield
`F` (via `[Algebra F K]`), endowed with the restricted `F`-module structure and induced topology. -/
structure Res (F : Type v) (K : Type w) (V : Type u) where of ::
  /-- The underlying element of `V`. -/
  val : V

namespace Res

section BasicInstances

variable {F : Type v} {K : Type w} {V : Type u}

@[ext] theorem ext {x y : Res F K V} (h : x.val = y.val) : x = y := by cases x; cases y; congr
@[simp] theorem of_val (x : Res F K V) : Res.of x.val = x := rfl
@[simp] theorem val_of (v : V) : (Res.of v : Res F K V).val = v := rfl
theorem val_injective : Function.Injective (Res.val : Res F K V → V) := fun _ _ h ↦ ext h
theorem val_surjective : Function.Surjective (Res.val : Res F K V → V) := fun v ↦ ⟨Res.of v, rfl⟩
theorem val_bijective : Function.Bijective (Res.val : Res F K V → V) :=
  ⟨val_injective, val_surjective⟩

instance instAddCommGroup [AddCommGroup V] : AddCommGroup (Res F K V) where
  add x y := of (x.val + y.val)
  zero := of 0
  neg x := of (-x.val)
  sub x y := of (x.val - y.val)
  nsmul n x := of (n • x.val)
  zsmul z x := of (z • x.val)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)

@[simp] theorem val_zero [AddCommGroup V] : (0 : Res F K V).val = 0 := rfl
@[simp] theorem val_add [AddCommGroup V] (x y : Res F K V) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg [AddCommGroup V] (x : Res F K V) : (-x).val = -x.val := rfl
@[simp] theorem val_sub [AddCommGroup V] (x y : Res F K V) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_nsmul [AddCommGroup V] (n : ℕ) (x : Res F K V) :
    (n • x).val = n • x.val := rfl
@[simp] theorem val_zsmul [AddCommGroup V] (z : ℤ) (x : Res F K V) :
    (z • x).val = z • x.val := rfl

instance instModule [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V] :
    Module F (Res F K V) where
  smul c x := of ((algebraMap F K c) • x.val)
  one_smul x := ext (by change (algebraMap F K 1) • x.val = x.val; simp)
  mul_smul c₁ c₂ x := ext (by
    change (algebraMap F K (c₁ * c₂)) • x.val =
      (algebraMap F K c₁) • ((algebraMap F K c₂) • x.val)
    simp [mul_smul])
  smul_zero c := ext (by change (algebraMap F K c) • (0 : V) = 0; simp)
  smul_add c x y := ext (by
    change (algebraMap F K c) • (x.val + y.val) =
      (algebraMap F K c) • x.val + (algebraMap F K c) • y.val
    simp)
  add_smul c₁ c₂ x := ext (by
    change (algebraMap F K (c₁ + c₂)) • x.val =
      (algebraMap F K c₁) • x.val + (algebraMap F K c₂) • x.val
    simp [add_smul])
  zero_smul x := ext (by change (algebraMap F K 0) • x.val = 0; simp)

@[simp]
theorem val_smul [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V]
    (c : F) (x : Res F K V) : (c • x).val = (algebraMap F K c) • x.val := rfl

instance instTopologicalSpace [TopologicalSpace V] : TopologicalSpace (Res F K V) :=
  TopologicalSpace.induced Res.val inferInstance

theorem isInducing_val [TopologicalSpace V] :
    Topology.IsInducing (Res.val : Res F K V → V) := ⟨rfl⟩

/-- Canonical homeomorphism `Res F K V ≃ₜ V` identifying `Res F K V` with `V`. -/
def homeomorph [TopologicalSpace V] : Res F K V ≃ₜ V where
  toFun := Res.val
  invFun := Res.of
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_val.continuous
  continuous_invFun := isInducing_val.continuous_iff.mpr continuous_id

@[simp] theorem homeomorph_apply [TopologicalSpace V] (x : Res F K V) :
    (homeomorph : Res F K V → V) x = x.val := by rfl
@[simp] theorem homeomorph_symm_apply [TopologicalSpace V] (v : V) :
    (homeomorph.symm : V → Res F K V) v = Res.of v := by rfl

/-- Canonical additive equivalence `Res F K V ≃+ V`. -/
def addEquiv [AddCommGroup V] : Res F K V ≃+ V where
  toFun := Res.val
  invFun := Res.of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply [AddCommGroup V] (x : Res F K V) :
    (addEquiv : Res F K V → V) x = x.val := by rfl
@[simp] theorem addEquiv_symm_apply [AddCommGroup V] (v : V) :
    (addEquiv.symm : V → Res F K V) v = Res.of v := by rfl

/-- Canonical topological additive group equivalence `Res F K V ≃ₜ+ V`. -/
def continuousAddEquiv [AddCommGroup V] [TopologicalSpace V] : Res F K V ≃ₜ+ V where
  toAddEquiv := addEquiv
  continuous_toFun := homeomorph.continuous
  continuous_invFun := homeomorph.symm.continuous

@[simp] theorem continuousAddEquiv_apply [AddCommGroup V] [TopologicalSpace V] (x : Res F K V) :
    (continuousAddEquiv : Res F K V → V) x = x.val := by rfl
@[simp] theorem continuousAddEquiv_symm_apply [AddCommGroup V] [TopologicalSpace V] (v : V) :
    (continuousAddEquiv.symm : V → Res F K V) v = Res.of v := by rfl

instance [TopologicalSpace V] [T2Space V] : T2Space (Res F K V) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_val, val_injective⟩

instance [TopologicalSpace V] [DiscreteTopology V] : DiscreteTopology (Res F K V) :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have heq : ({x} : Set (Res F K V)) = Res.val ⁻¹' {x.val} := by ext y; simp [Res.ext_iff]
    rw [heq]; exact (isOpen_discrete {x.val}).preimage isInducing_val.continuous

instance [AddCommGroup V] [TopologicalSpace V] [ContinuousAdd V] :
    ContinuousAdd (Res F K V) where
  continuous_add := isInducing_val.continuous_iff.mpr
    ((isInducing_val.continuous.comp continuous_fst).add
      (isInducing_val.continuous.comp continuous_snd))

instance [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] :
    IsTopologicalAddGroup (Res F K V) :=
  Topology.IsInducing.isTopologicalAddGroup addEquiv.toAddMonoidHom isInducing_val

instance [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [ContinuousConstSMul K V] :
    ContinuousConstSMul F (Res F K V) where
  continuous_const_smul c := isInducing_val.continuous_iff.mpr
    ((continuous_const_smul (algebraMap F K c)).comp isInducing_val.continuous)

end BasicInstances

/-! ### Submodules, Quotients, and Dimension Formula -/

section SubmodulesAndQuotients

/-- Pullback of a `K`-submodule `U ≤ V` along `Res.val` as an `F`-submodule of `Res F K V`. -/
def comapSubmodule (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] (U : Submodule K V) : Submodule F (Res F K V) where
  carrier := (Res.val (F := F) (K := K)) ⁻¹' (U : Set V)
  zero_mem' := U.zero_mem
  add_mem' hx hy := U.add_mem hx hy
  smul_mem' c _ hx := U.smul_mem (algebraMap F K c) hx

section ComapLemmas

variable {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module K V]

@[simp] theorem mem_comapSubmodule {U : Submodule K V} {x : Res F K V} :
    x ∈ comapSubmodule F U ↔ x.val ∈ U := by rfl

@[simp] theorem coe_comapSubmodule (U : Submodule K V) :
    (comapSubmodule F U : Set (Res F K V)) = (Res.val (F := F) (K := K)) ⁻¹' (U : Set V) := by
  rfl

theorem comapSubmodule_inf (U₁ U₂ : Submodule K V) :
    comapSubmodule F (U₁ ⊓ U₂) = comapSubmodule F U₁ ⊓ comapSubmodule F U₂ := by ext; simp

theorem comapSubmodule_iInf {ι : Sort*} (U : ι → Submodule K V) :
    comapSubmodule F (⨅ i, U i) = ⨅ i, comapSubmodule F (U i) := by ext; simp

theorem isOpen_comapSubmodule_iff [TopologicalSpace V] (U : Submodule K V) :
    IsOpen (comapSubmodule F U : Set (Res F K V)) ↔ IsOpen (U : Set V) := by
  rw [coe_comapSubmodule]
  exact (homeomorph (F := F) (K := K) (V := V)).isOpen_preimage

theorem isClosed_comapSubmodule_iff [TopologicalSpace V] (U : Submodule K V) :
    IsClosed (comapSubmodule F U : Set (Res F K V)) ↔ IsClosed (U : Set V) := by
  rw [coe_comapSubmodule]
  exact (homeomorph (F := F) (K := K) (V := V)).isClosed_preimage

instance instIsLinearTopology [TopologicalSpace V] [IsLinearTopology K V] :
    IsLinearTopology F (Res F K V) := by
  have h0 : 𝓝 (0 : Res F K V) = Filter.comap Res.val (𝓝 (0 : V)) :=
    isInducing_val.nhds_eq_comap 0
  refine IsLinearTopology.mk_of_hasBasis' F
    (ι := Submodule K V) (S := Submodule F (Res F K V))
    (p := fun U ↦ (U : Set V) ∈ 𝓝 (0 : V))
    (s := fun U ↦ comapSubmodule F U) ?_ (fun S r _ hm ↦ S.smul_mem r hm)
  rw [h0]
  exact (IsLinearTopology.hasBasis_submodule K).comap Res.val

end ComapLemmas

/-- Algebraic `F`-linear isomorphism between `(Res F K V) ⧸ (comapSubmodule F U)` and
`Res F K (V ⧸ U)`. -/
noncomputable def quotientLinearEquiv (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [AddCommGroup V] [Module K V] (U : Submodule K V) :
    (Res F K V ⧸ comapSubmodule F U) ≃ₗ[F] Res F K (V ⧸ U) := by
  let π : Res F K V →ₗ[F] Res F K (V ⧸ U) :=
    { toFun := fun x ↦ (Res.of (U.mkQ x.val) : Res F K (V ⧸ U))
      map_add' := fun x y ↦ ext (U.mkQ.map_add x.val y.val)
      map_smul' := fun c x ↦ ext (U.mkQ.map_smul (algebraMap F K c) x.val) }
  have hker : comapSubmodule F U ≤ LinearMap.ker π := fun _ hx ↦
    ext ((Submodule.Quotient.mk_eq_zero U).mpr hx)
  let f := (comapSubmodule F U).liftQ π hker
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases (comapSubmodule F U).mkQ_surjective q with ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (comapSubmodule F U)).mpr
      ((Submodule.Quotient.mk_eq_zero U).mp (congrArg Res.val hq))
  have hsurj : Function.Surjective f := by
    rintro ⟨q⟩
    rcases U.mkQ_surjective q with ⟨v, rfl⟩
    exact ⟨(comapSubmodule F U).mkQ (Res.of v), rfl⟩
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

section QuotientLemmas

variable {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module K V]

@[simp] theorem quotientLinearEquiv_mk (U : Submodule K V) (x : Res F K V) :
    quotientLinearEquiv F U (Submodule.Quotient.mk x) =
      (Res.of (Submodule.Quotient.mk x.val) : Res F K (V ⧸ U)) := by rfl

@[simp] theorem quotientLinearEquiv_symm_of (U : Submodule K V) (v : V) :
    (quotientLinearEquiv F U).symm (Res.of (Submodule.Quotient.mk v) : Res F K (V ⧸ U)) =
      Submodule.Quotient.mk (Res.of v) :=
  (quotientLinearEquiv F U).symm_apply_eq.mpr rfl

end QuotientLemmas

/-- Topological `F`-linear isomorphism between `(Res F K V) ⧸ (comapSubmodule F U)` and
`Res F K (V ⧸ U)`. -/
noncomputable def quotientEquiv (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [AddCommGroup V] [Module K V] [TopologicalSpace V] (U : Submodule K V) :
    (Res F K V ⧸ comapSubmodule F U) ≃L[F] Res F K (V ⧸ U) where
  toLinearEquiv := quotientLinearEquiv F U
  continuous_toFun := by
    rw [(comapSubmodule F U).isQuotientMap_mkQ.continuous_iff]
    have hcomp : (fun x : Res F K V ↦ quotientLinearEquiv F U ((comapSubmodule F U).mkQ x)) =
        fun x ↦ (Res.of (U.mkQ x.val) : Res F K (V ⧸ U)) := by ext x; simp
    change Continuous (fun x : Res F K V ↦ quotientLinearEquiv F U ((comapSubmodule F U).mkQ x))
    rw [hcomp]
    exact homeomorph.symm.continuous.comp (U.continuous_mkQ.comp homeomorph.continuous)
  continuous_invFun := by
    have hg : Continuous (fun q : V ⧸ U ↦ (quotientLinearEquiv F U).symm (Res.of q)) := by
      rw [U.isQuotientMap_mkQ.continuous_iff]
      have hcomp : (fun q : V ⧸ U ↦ (quotientLinearEquiv F U).symm (Res.of q)) ∘ U.mkQ =
          fun v : V ↦ (comapSubmodule F U).mkQ (Res.of v) := by ext v; simp
      rw [hcomp]
      exact (comapSubmodule F U).continuous_mkQ.comp homeomorph.symm.continuous
    exact hg.comp homeomorph.continuous

section QuotientEquivLemmas

variable {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

@[simp] theorem quotientEquiv_mk (U : Submodule K V) (x : Res F K V) :
    quotientEquiv F U (Submodule.Quotient.mk x) =
      (Res.of (Submodule.Quotient.mk x.val) : Res F K (V ⧸ U)) := by rfl

@[simp] theorem quotientEquiv_symm_of (U : Submodule K V) (v : V) :
    (quotientEquiv F U).symm (Res.of (Submodule.Quotient.mk v) : Res F K (V ⧸ U)) =
      Submodule.Quotient.mk (Res.of v) :=
  quotientLinearEquiv_symm_of U v

end QuotientEquivLemmas

@[instance_reducible]
private def moduleK (F : Type v) {K : Type w} (W : Type u) [Field K] [AddCommGroup W]
    [Module K W] : Module K (Res F K W) where
  smul k x := Res.of (k • x.val)
  one_smul x := ext (one_smul K x.val)
  mul_smul k₁ k₂ x := ext (mul_smul k₁ k₂ x.val)
  smul_zero _ := ext (smul_zero _)
  smul_add k x y := ext (smul_add k x.val y.val)
  add_smul k₁ k₂ x := ext (add_smul k₁ k₂ x.val)
  zero_smul x := ext (zero_smul K x.val)

private theorem isScalarTowerK (F : Type v) (K : Type w) (W : Type u) [Field F] [Field K]
    [Algebra F K] [AddCommGroup W] [Module K W] :
    @IsScalarTower F K (Res F K W) Algebra.toSMul (moduleK F W).toSMul inferInstance :=
  let _ : Module K (Res F K W) := moduleK F W
  { smul_assoc := fun c k x ↦ ext (by
      change (c • k) • x.val = (algebraMap F K c) • (k • x.val)
      rw [Algebra.smul_def, mul_smul]) }

/-- Dimension multiplication formula for `Res F K W`. -/
theorem finrank_eq (F : Type v) {K : Type w} (W : Type u) [Field F] [Field K] [Algebra F K]
    [AddCommGroup W] [Module K W] :
    Module.finrank F (Res F K W) = Module.finrank F K * Module.finrank K W := by
  let _ : Module K (Res F K W) := moduleK F W
  let _ : IsScalarTower F K (Res F K W) := isScalarTowerK F K W
  let eK : Res F K W ≃ₗ[K] W :=
    { toFun := Res.val, invFun := Res.of, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← LinearEquiv.finrank_eq eK]
  exact (Module.finrank_mul_finrank F K (Res F K W)).symm

/-- `Res F K W` is finite-dimensional over `F` whenever `[K : F] < ∞` and `W` is
finite-dimensional over `K`. -/
theorem finiteDimensional (F : Type v) {K : Type w} (W : Type u) [Field F] [Field K]
    [Algebra F K] [AddCommGroup W] [Module K W] [FiniteDimensional F K]
    [FiniteDimensional K W] : FiniteDimensional F (Res F K W) := by
  let _ : Module K (Res F K W) := moduleK F W
  let _ : IsScalarTower F K (Res F K W) := isScalarTowerK F K W
  let eK : Res F K W ≃ₗ[K] W :=
    { toFun := Res.val, invFun := Res.of, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional K (Res F K W) := Module.Finite.equiv eK.symm
  exact Module.Finite.trans K (Res F K W)

/-- Finite-dimensionality of `Res F K V ⧸ comapSubmodule F U` over `F` when `[K : F] < ∞` and
`V ⧸ U` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [AddCommGroup V] [Module K V] (U : Submodule K V) [FiniteDimensional F K]
    [FiniteDimensional K (V ⧸ U)] :
    FiniteDimensional F (Res F K V ⧸ comapSubmodule F U) :=
  have _ : FiniteDimensional F (Res F K (V ⧸ U)) := finiteDimensional F (V ⧸ U)
  Module.Finite.equiv (quotientLinearEquiv F U).symm

/-- Dimension multiplication formula on quotients:
`Module.finrank F (Res F K V ⧸ comapSubmodule F U) =
Module.finrank F K * Module.finrank K (V ⧸ U)`. -/
theorem finrank_quotient (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] (U : Submodule K V) :
    Module.finrank F (Res F K V ⧸ comapSubmodule F U) =
      Module.finrank F K * Module.finrank K (V ⧸ U) := by
  rw [LinearEquiv.finrank_eq (quotientLinearEquiv F U), finrank_eq F (V ⧸ U)]

end SubmodulesAndQuotients

/-! ### Functoriality and Product Preservation -/

section Functoriality

section MapSection

/-- Functorial action of restriction of scalars on continuous `K`-linear maps. -/
def map (F : Type v) {K : Type w} {V W : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (φ : V →L[K] W) : Res F K V →L[F] Res F K W where
  toFun x := Res.of (φ x.val)
  map_add' x y := ext (φ.map_add x.val y.val)
  map_smul' c x := ext (φ.map_smul (algebraMap F K c) x.val)
  cont := homeomorph.symm.continuous.comp (φ.continuous.comp homeomorph.continuous)

/-- Functorial action of restriction of scalars on topological `K`-linear isomorphisms. -/
def equivOfEquiv (F : Type v) {K : Type w} {V W : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (e : V ≃L[K] W) : Res F K V ≃L[F] Res F K W where
  toLinearEquiv :=
    { toFun := fun x ↦ Res.of (e x.val)
      invFun := fun y ↦ Res.of (e.symm y.val)
      left_inv := fun x ↦ ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ ext (e.map_add x.val y.val)
      map_smul' := fun c x ↦ ext (e.map_smul (algebraMap F K c) x.val) }
  continuous_toFun := homeomorph.symm.continuous.comp (e.continuous.comp homeomorph.continuous)
  continuous_invFun :=
    homeomorph.symm.continuous.comp (e.symm.continuous.comp homeomorph.continuous)

variable {F : Type v} {K : Type w} [Field F] [Field K] [Algebra F K]

@[simp] theorem map_id (V : Type*) [AddCommGroup V] [Module K V] [TopologicalSpace V] :
    map F (ContinuousLinearMap.id K V) = ContinuousLinearMap.id F (Res F K V) := by ext x; rfl

@[simp] theorem map_comp {V W Z : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] (ψ : W →L[K] Z) (φ : V →L[K] W) :
    map F (ψ.comp φ) = (map F ψ).comp (map F φ) := by ext x; rfl

@[simp] theorem map_pow {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V) (n : ℕ) : map F (φ ^ n) = (map F φ) ^ n := by
  induction n with
  | zero => exact map_id V
  | succ n ih => rw [pow_succ, pow_succ]; exact (map_comp (φ ^ n) φ).trans (by rw [ih]; rfl)

section VW

variable {V W : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

@[simp] theorem map_val (φ : V →L[K] W) (x : Res F K V) : (map F φ x).val = φ x.val := by rfl
@[simp] theorem map_add [ContinuousAdd W] (φ ψ : V →L[K] W) :
    map F (φ + ψ) = map F φ + map F ψ := by ext x; simp
@[simp] theorem map_zero : map F (0 : V →L[K] W) = 0 := by ext x; simp
@[simp] theorem map_smul [ContinuousConstSMul K W] (c : F) (φ : V →L[K] W) :
    map F ((algebraMap F K c) • φ) = c • map F φ := by ext x; simp
theorem comapSubmodule_comap (φ : V →L[K] W) (U : Submodule K W) :
    (comapSubmodule F U).comap (map F φ).toLinearMap =
      comapSubmodule F (U.comap φ.toLinearMap) := by ext x; simp
@[simp] theorem equivOfEquiv_val (e : V ≃L[K] W) (x : Res F K V) :
    (equivOfEquiv F e x).val = e x.val := by rfl
@[simp] theorem equivOfEquiv_symm (e : V ≃L[K] W) :
    (equivOfEquiv F e).symm = equivOfEquiv F e.symm := by rfl

end VW

end MapSection

/-- Restriction of scalars commutes with binary products as a topological `F`-linear
isomorphism. -/
def prodEquiv (F : Type v) (K : Type w) (V W : Type*) [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] :
    Res F K (V × W) ≃L[F] (Res F K V × Res F K W) where
  toLinearEquiv :=
    { toFun := fun x ↦ (Res.of x.val.1, Res.of x.val.2)
      invFun := fun p ↦ Res.of (p.1.val, p.2.val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun :=
    (homeomorph.symm.continuous.comp (continuous_fst.comp homeomorph.continuous)).prodMk
      (homeomorph.symm.continuous.comp (continuous_snd.comp homeomorph.continuous))
  continuous_invFun := homeomorph.symm.continuous.comp
    ((homeomorph.continuous.comp continuous_fst).prodMk
      (homeomorph.continuous.comp continuous_snd))

section ProdEquivLemmas

variable {F : Type v} {K : Type w} {V W : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [AddCommGroup W] [Module K W]
  [TopologicalSpace W]

@[simp] theorem prodEquiv_apply (x : Res F K (V × W)) :
    prodEquiv F K V W x =
      ((Res.of x.val.1 : Res F K V), (Res.of x.val.2 : Res F K W)) := by rfl

@[simp] theorem prodEquiv_symm_apply (p : Res F K V × Res F K W) :
    (prodEquiv F K V W).symm p = (Res.of (p.1.val, p.2.val) : Res F K (V × W)) := by rfl

end ProdEquivLemmas

/-- Restriction of scalars commutes with arbitrary direct products as a topological `F`-linear
isomorphism. -/
def piEquiv (F : Type v) (K : Type w) {ι : Type*} (V : ι → Type*) [Field F] [Field K]
    [Algebra F K] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, TopologicalSpace (V i)] :
    Res F K (∀ i, V i) ≃L[F] (∀ i, Res F K (V i)) where
  toLinearEquiv :=
    { toFun := fun x i ↦ Res.of (x.val i)
      invFun := fun f ↦ Res.of (fun i ↦ (f i).val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := continuous_pi fun i ↦
    homeomorph.symm.continuous.comp ((continuous_apply i).comp homeomorph.continuous)
  continuous_invFun := homeomorph.symm.continuous.comp
    (continuous_pi fun i ↦ homeomorph.continuous.comp (continuous_apply i))

section PiEquivLemmas

variable {F : Type v} {K : Type w} {ι : Type*} (V : ι → Type*) [Field F] [Field K]
  [Algebra F K] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, TopologicalSpace (V i)]

@[simp] theorem piEquiv_apply (x : Res F K (∀ i, V i)) (i : ι) :
    piEquiv F K V x i = (Res.of (x.val i) : Res F K (V i)) := by rfl

@[simp] theorem piEquiv_symm_apply (f : ∀ i, Res F K (V i)) :
    (piEquiv F K V).symm f = (Res.of (fun i ↦ (f i).val) : Res F K (∀ i, V i)) := by rfl

end PiEquivLemmas

section FieldEquivPi

variable {F : Type v} {K : Type w} {ι : Type*} [Field F] [Field K] [Algebra F K]
  [TopologicalSpace F] [DiscreteTopology F] [TopologicalSpace K] [DiscreteTopology K]
  [Fintype ι] (b : Module.Basis ι F K)

/-- For a finite-dimensional field extension `F ≤ K` with finite basis `b : Module.Basis ι F K`
and discrete topologies on `F` and `K`, `Res F K K` is topologically `F`-linearly isomorphic to
`ι → F`. -/
noncomputable def fieldEquivPi : Res F K K ≃L[F] (ι → F) where
  toFun x := b.repr x.val
  invFun f := Res.of (∑ i, f i • b i)
  left_inv x := by ext; simp [b.sum_repr]
  right_inv f := by
    have h : b.equivFun (b.equivFun.symm f) = f := b.equivFun.apply_symm_apply f
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_apply] at h
    exact h
  map_add' x y := by ext i; simp
  map_smul' c x := by
    ext i
    rw [val_smul, smul_eq_mul, ← Algebra.smul_def, b.repr.map_smul]
    rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp] theorem fieldEquivPi_apply (x : Res F K K) (i : ι) :
    fieldEquivPi b x i = b.repr x.val i := by rfl

@[simp] theorem fieldEquivPi_symm_apply (f : ι → F) :
    (fieldEquivPi b).symm f = (Res.of (∑ i, f i • b i) : Res F K K) := by
  have h : b.equivFun (b.equivFun.symm f) = f := b.equivFun.apply_symm_apply f
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_apply] at h
  exact (fieldEquivPi b).symm_apply_eq.mpr (by ext i; exact (congrFun h i).symm)

end FieldEquivPi

end Functoriality

/-! ### Linear Compactness and Local Linear Compactness under Restriction -/

section LinearlyCompactAndLLC

/-- Restriction of scalars along a finite field extension `[K : F] < ∞` preserves linear
compactness. -/
instance isLinearlyCompact {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLinearlyCompact K V] : IsLinearlyCompact F (Res F K V) := by
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  rcases IsLinearlyCompact.exists_continuousLinearEquiv_pi (K := K) V with ⟨ι, e, -⟩
  let b := Module.finBasis F K
  have _ : IsLinearlyCompact F (Fin (Module.finrank F K) → F) := IsLinearlyCompact.pi_field
  have _ : IsLinearlyCompact F (Res F K K) :=
    IsLinearlyCompact.of_continuousLinearEquiv (fieldEquivPi b).symm
  have _ : IsLinearlyCompact F (ι → Res F K K) := IsLinearlyCompact.pi
  let e_all : (ι → Res F K K) ≃L[F] Res F K V :=
    (piEquiv F K (fun _ : ι ↦ K)).symm.trans (equivOfEquiv F e).symm
  exact IsLinearlyCompact.of_continuousLinearEquiv e_all

section ExplicitF

variable (F : Type v) {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- Restriction of an open linearly compact `K`-subspace `U` of `V` along `F ≤ K` (with
`[K : F] < ∞`) gives an open linearly compact `F`-subspace of `Res F K V`. -/
def openLCSubspace [FiniteDimensional F K] (U : OpenLCSubspace K V) :
    OpenLCSubspace F (Res F K V) :=
  ⟨comapSubmodule F U.1, (isOpen_comapSubmodule_iff U.1).mpr U.2.1, by
    have _ : IsLinearlyCompact K U.1 := U.2.2
    have _ : IsLinearlyCompact F (Res F K U.1) := Res.isLinearlyCompact
    let e : Res F K U.1 ≃L[F] comapSubmodule F U.1 :=
      { toLinearEquiv :=
          { toFun := fun x ↦ ⟨Res.of x.val.1, x.val.2⟩
            invFun := fun y ↦ Res.of ⟨y.1.val, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        continuous_toFun := Continuous.subtype_mk
          (homeomorph.symm.continuous.comp (continuous_subtype_val.comp homeomorph.continuous)) _
        continuous_invFun := homeomorph.symm.continuous.comp
          (Continuous.subtype_mk (homeomorph.continuous.comp continuous_subtype_val) _) }
    exact IsLinearlyCompact.of_continuousLinearEquiv e⟩

@[simp] theorem coe_openLCSubspace [FiniteDimensional F K] (U : OpenLCSubspace K V) :
    (openLCSubspace F U).1 = comapSubmodule F U.1 := by rfl

/-- When `V` is locally linearly compact over `K`, the restricted open linearly compact subspaces
`comapSubmodule F U.1` (`U : OpenLCSubspace K V`) form a neighborhood basis at `0` in
`Res F K V`. -/
theorem hasBasis_openLCSubspace [hV : IsLocallyLinearlyCompact K V] :
    (𝓝 (0 : Res F K V)).HasBasis
      (fun _ : OpenLCSubspace K V ↦ True)
      (fun U ↦ (comapSubmodule F U.1 : Set (Res F K V))) := by
  have hbV : (𝓝 (0 : V)).HasBasis
      (fun _ : OpenLCSubspace K V ↦ True) (fun U ↦ (U.1 : Set V)) :=
    hV.hasBasis_open_isLinearlyCompact.to_hasBasis
      (fun U hU ↦ ⟨⟨U, hU⟩, trivial, Subset.rfl⟩) (fun U _ ↦ ⟨U.1, U.2, Subset.rfl⟩)
  rw [isInducing_val.nhds_eq_comap 0]
  exact hbV.comap Res.val

/-- The `AddGroupFilterBasis` at `0` on `Res F K V` generated by `{ comapSubmodule F U.1 | U }`
as `U` ranges over `OpenLCSubspace K V`. -/
@[instance_reducible]
def addGroupFilterBasis [IsLocallyLinearlyCompact K V] : AddGroupFilterBasis (Res F K V) :=
  addGroupFilterBasisOfComm
    { s | ∃ U : OpenLCSubspace K V, (comapSubmodule F U.1 : Set (Res F K V)) = s }
    (let ⟨U⟩ := (inferInstance : Nonempty (OpenLCSubspace K V)); ⟨_, U, rfl⟩)
    (by rintro _ _ ⟨U₁, rfl⟩ ⟨U₂, rfl⟩; exact ⟨_, ⟨U₁.inf U₂, rfl⟩, fun _ hx ↦ hx⟩)
    (by rintro _ ⟨U, rfl⟩; exact (comapSubmodule F U.1).zero_mem)
    (by rintro _ ⟨U, rfl⟩; exact ⟨_, ⟨U, rfl⟩, fun _ ⟨_, hx, _, hy, h⟩ ↦
          h ▸ (comapSubmodule F U.1).add_mem hx hy⟩)
    (by rintro _ ⟨U, rfl⟩; exact ⟨_, ⟨U, rfl⟩, fun _ hx ↦ (comapSubmodule F U.1).neg_mem hx⟩)

@[simp] theorem mem_addGroupFilterBasis_iff [IsLocallyLinearlyCompact K V]
    {s : Set (Res F K V)} :
    s ∈ addGroupFilterBasis F (K := K) (V := V) ↔
      ∃ U : OpenLCSubspace K V, (comapSubmodule F U.1 : Set (Res F K V)) = s := by rfl

/-- The induced topology on `Res F K V` coincides with the `AddGroupFilterBasis` topology
generated by `{ comapSubmodule F U.1 | U : OpenLCSubspace K V }`. -/
theorem topology_eq_filterBasis [IsLocallyLinearlyCompact K V] :
    (inferInstance : TopologicalSpace (Res F K V)) = (addGroupFilterBasis F).topology := by
  let B := addGroupFilterBasis F (K := K) (V := V)
  have h0 : @nhds (Res F K V) inferInstance 0 = @nhds (Res F K V) B.topology 0 := by
    rw [B.nhds_zero_eq]; ext s
    rw [(hasBasis_openLCSubspace F (K := K) (V := V)).mem_iff, B.toFilterBasis.mem_filter_iff]
    exact ⟨fun ⟨U, _, h⟩ ↦ ⟨_, ⟨U, rfl⟩, h⟩, fun ⟨_, ⟨U, rfl⟩, h⟩ ↦ ⟨U, trivial, h⟩⟩
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  have hx1 : @nhds (Res F K V) inferInstance x =
      Filter.map (x + ·) (@nhds (Res F K V) inferInstance 0) := by simp
  have hx2 : @nhds (Res F K V) B.topology x =
      Filter.map (x + ·) (@nhds (Res F K V) B.topology 0) := by
    rw [B.nhds_eq, B.nhds_zero_eq]; rfl
  rw [hx1, hx2, h0]

end ExplicitF

/-- Restriction of scalars along a finite field extension `[K : F] < ∞` preserves local linear
compactness. -/
instance isLocallyLinearlyCompact {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLocallyLinearlyCompact K V] : IsLocallyLinearlyCompact F (Res F K V) := by
  obtain ⟨U⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  exact isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr
    ⟨(openLCSubspace F U).1, (openLCSubspace F U).2⟩

end LinearlyCompactAndLLC

end Res

/-! ### Necessity of Finite Degree in the Discrete Case -/

section FiniteExtensionNecessity

/-- For a discrete field `K` extending `F`, `Res F K K` is linearly compact over `F` if and only
if `[K : F] < ∞`. -/
theorem isLinearlyCompact_res_self_iff_finiteDimensional {F : Type v} {K : Type w} [Field F]
    [Field K] [Algebra F K] [TopologicalSpace K] [DiscreteTopology K] :
    IsLinearlyCompact F (Res F K K) ↔ FiniteDimensional F K := by
  rw [isLinearlyCompact_iff_finiteDimensional_of_discrete]
  let e : Res F K K ≃ₗ[F] K :=
    { toFun := Res.val, invFun := Res.of, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun c x ↦ (Algebra.smul_def c x.val).symm }
  exact ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- More generally, if `V` is any nontrivial discrete `K`-vector space such that `Res F K V` is
linearly compact over `F`, then `[K : F] < ∞`. -/
theorem finiteDimensional_of_isLinearlyCompact_res_of_discrete {F : Type v} {K : Type w}
    {V : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [DiscreteTopology V] [Nontrivial V]
    (hLC : IsLinearlyCompact F (Res F K V)) : FiniteDimensional F K := by
  have _ : FiniteDimensional F (Res F K V) :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mp hLC
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let f : K →ₗ[F] Res F K V :=
    { toFun := fun k ↦ Res.of (k • v₀)
      map_add' := fun k₁ k₂ ↦ Res.ext (add_smul k₁ k₂ v₀)
      map_smul' := fun c k ↦ Res.ext (by
        change (c • k) • v₀ = algebraMap F K c • (k • v₀)
        rw [Algebra.smul_def, mul_smul]) }
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have h12 : k₁ • v₀ = k₂ • v₀ := congrArg Res.val hk
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h12
    exact sub_eq_zero.mp (h12.resolve_right hv₀)
  exact Module.Finite.of_injective f hf_inj

/-- A discrete field extension `L` of `K` is linearly compact over `K` if and only if
`[L : K] < ∞`. -/
theorem isLinearlyCompact_discrete_extension_iff {K : Type v} {L : Type w} [Field K] [Field L]
    [Algebra K L] [TopologicalSpace L] [DiscreteTopology L] :
    IsLinearlyCompact K L ↔ FiniteDimensional K L :=
  isLinearlyCompact_iff_finiteDimensional_of_discrete

end FiniteExtensionNecessity

end Papers.arxiv_1809_02144
