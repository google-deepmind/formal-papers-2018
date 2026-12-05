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

public import Papers.arxiv_1809_02144.RestrictionScalars
public import Papers.arxiv_1809_02144.ExtensionScalarsLC

/-!
# Extension of Scalars on Locally Linearly Compact Vector Spaces

Formalization of Section 3.3 of `arXiv:1809.02144v1` under standard Lean axioms:
$\mathrm{Ind}_K^L(V)$ over locally linearly compact `K`-vector spaces as $L \otimes_K V$ locally
generated at `0` by $\{\mathrm{Ind}_K^L(U) \mid U \in \mathcal{B}(V)\}$, coincidence with `IndLC`
on linearly compact spaces, preservation of local linear compactness, functoriality, product
preservation, and the `Ind` / `Res` adjunction (`eq:3.10`). (`main.tex:307` has a harmless prose
subscript typo $L \otimes_F V$ for $L \otimes_K V$.)

## Main declarations

* `Papers.arxiv_1809_02144.Ind`, `Ind.submodule`, `Ind.filterBasis`,
  `Ind.hasBasis_openSubmodule`
* `Papers.arxiv_1809_02144.Ind.basisPiEquiv`, `Ind.hasBasis_openLCSubspace`,
  `Ind.submoduleEquivIndLC`, `Ind.isLocallyLinearlyCompact`, `Ind.openLCSubspace`, `Ind.lcEquiv`
* `Papers.arxiv_1809_02144.Ind.map`, `Ind.equivOfEquiv`, `Ind.prodEquiv`, `Ind.lift`,
  `Ind.homEquiv`, `IndLC.homEquiv`

## Source correspondence (`arXiv:1809.02144v1`, Section 3.3)

* Definition & local basis (`eq:idnLLC`): `Ind`, `Ind.submodule`, `Ind.filterBasis`,
  `Ind.hasBasis_openLCSubspace`, `Ind.isLocallyLinearlyCompact`.
* Coincidence with `IndLC` (`main.tex:301`): `Ind.lcEquiv`.
* Functoriality, products, adjunction (`eq:3.10`): `Ind.map`, `Ind.equivOfEquiv`, `Ind.prodEquiv`,
  `Ind.lift`, `Ind.homEquiv`, `IndLC.homEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1809_02144

open Filter Set Topology Pointwise TensorProduct
open OrderDual (ofDual toDual)

universe u v w

/-! ### Definition, Algebraic Structure, and Filter-Basis Topology of `Ind` -/

/-- Extension of scalars `Ind K L V` as the algebraic tensor product `L ⊗[K] V`, endowed with the
linear topology locally generated at `0` by `Ind.submodule U.1` for open `K`-subspaces `U ≤ V`. -/
structure Ind (K : Type v) (L : Type w) (V : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] where
  /-- Construct an element of `Ind K L V` from `L ⊗[K] V`. -/
  of ::
  /-- The underlying element of the algebraic tensor product `L ⊗[K] V`. -/
  toTensorProduct : L ⊗[K] V

namespace Ind
section Algebraic
variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

@[ext] theorem ext {x y : Ind K L V} (h : x.toTensorProduct = y.toTensorProduct) : x = y := by
  cases x; cases y; exact congrArg of h
@[simp] theorem of_toTensorProduct (x : Ind K L V) : of x.toTensorProduct = x := rfl
@[simp] theorem toTensorProduct_of (x : L ⊗[K] V) : (of x : Ind K L V).toTensorProduct = x := rfl
theorem toTensorProduct_injective :
    Function.Injective (toTensorProduct : Ind K L V → L ⊗[K] V) := fun _ _ h ↦ ext h
theorem toTensorProduct_surjective :
    Function.Surjective (toTensorProduct : Ind K L V → L ⊗[K] V) := fun x ↦ ⟨of x, rfl⟩

noncomputable instance instAddCommGroup : AddCommGroup (Ind K L V) where
  add x y := of (x.toTensorProduct + y.toTensorProduct); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := of 0; zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  neg x := of (-x.toTensorProduct); sub x y := of (x.toTensorProduct - y.toTensorProduct)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); nsmul n x := of (n • x.toTensorProduct)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul n x := of (n • x.toTensorProduct); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toTensorProduct)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toTensorProduct)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)

noncomputable instance instModuleL : Module L (Ind K L V) where
  smul l x := of (l • x.toTensorProduct); one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul L _)

noncomputable instance instModuleK : Module K (Ind K L V) where
  smul c x := of (c • x.toTensorProduct); one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul K _)

instance instIsScalarTowerKL : IsScalarTower K L (Ind K L V) :=
  ⟨fun c l x ↦ ext (smul_assoc c l x.toTensorProduct)⟩
instance instSMulCommClassKL : SMulCommClass K L (Ind K L V) :=
  ⟨fun c l x ↦ ext (smul_comm c l x.toTensorProduct)⟩

@[simp] theorem toTensorProduct_zero : (0 : Ind K L V).toTensorProduct = 0 := rfl
@[simp] theorem toTensorProduct_add (x y : Ind K L V) :
    (x + y).toTensorProduct = x.toTensorProduct + y.toTensorProduct := rfl
@[simp] theorem toTensorProduct_neg (x : Ind K L V) :
    (-x).toTensorProduct = -x.toTensorProduct := rfl
@[simp] theorem toTensorProduct_sub (x y : Ind K L V) :
    (x - y).toTensorProduct = x.toTensorProduct - y.toTensorProduct := rfl
@[simp] theorem toTensorProduct_smul (l : L) (x : Ind K L V) :
    (l • x).toTensorProduct = l • x.toTensorProduct := rfl
@[simp] theorem toTensorProduct_smulK (c : K) (x : Ind K L V) :
    (c • x).toTensorProduct = c • x.toTensorProduct := rfl

/-- Canonical `L`-linear equivalence `Ind K L V ≃ₗ[L] (L ⊗[K] V)`. -/
noncomputable def linearEquivL : Ind K L V ≃ₗ[L] (L ⊗[K] V) :=
  ⟨⟨⟨toTensorProduct, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical `K`-linear equivalence `Ind K L V ≃ₗ[K] (L ⊗[K] V)`. -/
noncomputable def linearEquivK : Ind K L V ≃ₗ[K] (L ⊗[K] V) :=
  ⟨⟨⟨toTensorProduct, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem linearEquivL_apply (x : Ind K L V) : linearEquivL x = x.toTensorProduct := by rfl
@[simp] theorem linearEquivL_symm_apply (x : L ⊗[K] V) :
    (linearEquivL (K := K) (L := L) (V := V)).symm x = of x := by rfl
@[simp] theorem linearEquivK_apply (x : Ind K L V) : linearEquivK x = x.toTensorProduct := by rfl
@[simp] theorem linearEquivK_symm_apply (x : L ⊗[K] V) :
    (linearEquivK (K := K) (L := L) (V := V)).symm x = of x := by rfl

/-- The canonical pure tensor `l ⊗ₜ v` inside `Ind K L V`. -/
noncomputable def tmk (l : L) (v : V) : Ind K L V := of (l ⊗ₜ[K] v)

@[simp] theorem toTensorProduct_tmk (l : L) (v : V) :
    (tmk l v : Ind K L V).toTensorProduct = l ⊗ₜ[K] v := by rfl
@[simp] theorem smul_tmk (l l' : L) (v : V) :
    l • (tmk l' v : Ind K L V) = tmk (l * l') v := ext (TensorProduct.smul_tmul' l l' v)
theorem tmk_add_left (l₁ l₂ : L) (v : V) :
    (tmk (l₁ + l₂) v : Ind K L V) = tmk l₁ v + tmk l₂ v := ext (TensorProduct.add_tmul l₁ l₂ v)
theorem tmk_add_right (l : L) (v₁ v₂ : V) :
    (tmk l (v₁ + v₂) : Ind K L V) = tmk l v₁ + tmk l v₂ := ext (TensorProduct.tmul_add l v₁ v₂)
theorem tmk_smul (c : K) (l : L) (v : V) :
    (tmk l (c • v) : Ind K L V) = c • tmk l v := ext (TensorProduct.tmul_smul c l v)
@[simp] theorem tmk_zero_left (v : V) : (tmk (0 : L) v : Ind K L V) = 0 :=
  ext (TensorProduct.zero_tmul (R := K) L v)
@[simp] theorem tmk_zero_right (l : L) : (tmk l (0 : V) : Ind K L V) = 0 :=
  ext (TensorProduct.tmul_zero (R := K) V l)

@[elab_as_elim] private theorem inductionOn {motive : Ind K L V → Prop} (x : Ind K L V)
    (ht : ∀ l v, motive (tmk l v)) (ha : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  rcases x with ⟨t⟩; induction t using TensorProduct.inductionOn with
  | tmul l v => exact ht l v | add x y hx hy => exact ha (of x) (of y) hx hy

end Algebraic

private noncomputable abbrev lmap {K : Type v} {L : Type w} {V W : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (φ : V →ₗ[K] W) :
    (L ⊗[K] V) →ₗ[L] (L ⊗[K] W) := TensorProduct.AlgebraTensorModule.map .id φ

/-! ### Submodules `Ind K L U` and Filter-Basis Topology -/

section CoordProj
variable {K : Type v} {L : Type w} {V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {ι : Type*}
  (b : Module.Basis ι K L)

private noncomputable def coordProj (i : ι) : (L ⊗[K] V) →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map (b.coord i) .id)
private theorem coordProj_tmul (i : ι) (l : L) (v : V) :
    coordProj (V := V) b i (l ⊗ₜ[K] v) = b.coord i l • v := by simp [coordProj]
private theorem coordProj_lmap (i : ι) (φ : V →ₗ[K] W) (z : L ⊗[K] V) :
    coordProj (V := W) b i (lmap φ z) = φ (coordProj (V := V) b i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [coordProj_tmul] | add _ _ ha hc => simp only [_root_.map_add, ha, hc]

private theorem exists_finset_eq_sum_tmul (x : L ⊗[K] V) :
    ∃ s : Finset ι, (∀ i ∉ s, coordProj (V := V) b i x = 0) ∧
      x = ∑ i ∈ s, b i ⊗ₜ[K] coordProj (V := V) b i x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    refine ⟨(b.repr l).support, fun i hi ↦ by
      rw [coordProj_tmul, b.coord_apply, Finsupp.notMem_support_iff.mp hi, zero_smul], ?_⟩
    simp_rw [coordProj_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.coord_apply]
    exact congrArg (· ⊗ₜ[K] v) (by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.linearCombination_repr l).symm)
  | add x y hx hy =>
    obtain ⟨s₁, h₁, hx⟩ := hx; obtain ⟨s₂, h₂, hy⟩ := hy
    refine ⟨s₁ ∪ s₂, fun i hi ↦ by
      rw [_root_.map_add, h₁ i (mt (Finset.mem_union_left s₂) hi),
        h₂ i (mt (Finset.mem_union_right s₁) hi), add_zero], ?_⟩
    simp_rw [_root_.map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by simp [h₁ i hi],
      ← Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by simp [h₂ i hi], ← hx, ← hy]

private theorem eq_zero_of_coordProj_eq_zero {x : L ⊗[K] V} (hx : ∀ i, coordProj b i x = 0) :
    x = 0 :=
  (exists_finset_eq_sum_tmul (V := V) b x).choose_spec.2.trans <|
    Finset.sum_eq_zero fun i _ ↦ by rw [hx i, TensorProduct.tmul_zero]

private theorem coordProj_mem_of_map_mkQ_eq_zero (U : Submodule K V) (x : L ⊗[K] V)
    (hx : TensorProduct.map (⊥ : Submodule K L).mkQ U.mkQ x = 0) (i : ι) :
    coordProj (V := V) b i x ∈ U := by
  let ψ : ((L ⧸ (⊥ : Submodule K L)) ⊗[K] (V ⧸ U)) →ₗ[K] (V ⧸ U) :=
    (TensorProduct.lid K _).toLinearMap.comp (TensorProduct.map
      ((b.coord i).comp (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap) .id)
  have hψ : ψ.comp (TensorProduct.map (⊥ : Submodule K L).mkQ U.mkQ) =
      U.mkQ.comp (coordProj b i) := TensorProduct.ext' fun _ _ ↦ by simp [ψ, coordProj_tmul]
  exact (Submodule.Quotient.mk_eq_zero U).mp
    ((LinearMap.congr_fun hψ x).symm.trans (by rw [LinearMap.comp_apply, hx, _root_.map_zero]))
end CoordProj

private theorem map_subtype_injective {K : Type v} {L : Type w} {V : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup V] [Module K V] (U : Submodule K V) :
    Function.Injective (lmap (K := K) (L := L) U.subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  let b := Module.Basis.ofVectorSpace K L
  exact eq_zero_of_coordProj_eq_zero b fun i ↦ Subtype.ext <| by
    simpa [coordProj_lmap, LinearMap.mem_ker.mp hz] using (coordProj_lmap b i U.subtype z).symm

section SubmoduleAPI
variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

private noncomputable def submoduleMap (U : Submodule K V) : (L ⊗[K] U) →ₗ[L] Ind K L V :=
  linearEquivL.symm.toLinearMap.comp (lmap U.subtype)
private theorem submoduleMap_injective (U : Submodule K V) :
    Function.Injective (submoduleMap (K := K) (L := L) U) :=
  linearEquivL.symm.injective.comp (map_subtype_injective U)

/-- The `L`-submodule `Ind.submodule U` of `Ind K L V` corresponding to a `K`-submodule `U ≤ V`,
defined as the image of `L ⊗[K] U →ₗ[L] Ind K L V`. -/
noncomputable def submodule (U : Submodule K V) : Submodule L (Ind K L V) :=
  LinearMap.range (submoduleMap U)

theorem mem_submodule_iff {U : Submodule K V} {x : Ind K L V} :
    x ∈ submodule (K := K) (L := L) U ↔ x.toTensorProduct ∈ LinearMap.range
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L) U.subtype) := by
  simp only [submodule, submoduleMap, LinearMap.mem_range, LinearMap.comp_apply,
    LinearEquiv.coe_coe, linearEquivL_symm_apply]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg toTensorProduct hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, ext hz⟩⟩

private theorem mem_submodule_coord_iff {ι : Type*} (b : Module.Basis ι K L)
    (U : Submodule K V) (x : Ind K L V) :
    x ∈ submodule (K := K) (L := L) U ↔ ∀ i, coordProj b i x.toTensorProduct ∈ U := by
  rw [mem_submodule_iff]; refine ⟨fun ⟨z, hz⟩ i ↦ hz ▸ ?_, fun h ↦ ?_⟩
  · rw [coordProj_lmap]; exact (coordProj b i z).2
  · obtain ⟨s, -, hx⟩ := exists_finset_eq_sum_tmul (V := V) b x.toTensorProduct
    exact ⟨∑ i ∈ s, b i ⊗ₜ[K] (⟨coordProj b i x.toTensorProduct, h i⟩ : U),
      by rw [map_sum]; exact hx.symm⟩

theorem tmk_mem_submodule {U : Submodule K V} (l : L) {v : V} (hv : v ∈ U) :
    tmk l v ∈ submodule (K := K) (L := L) U := ⟨l ⊗ₜ[K] ⟨v, hv⟩, rfl⟩
theorem submodule_mono {U₁ U₂ : Submodule K V} (h : U₁ ≤ U₂) :
    submodule (K := K) (L := L) U₁ ≤ submodule (K := K) (L := L) U₂ := fun _ hx ↦ by
  let b := Module.Basis.ofVectorSpace K L
  rw [mem_submodule_coord_iff b] at hx ⊢; exact fun i ↦ h (hx i)
theorem submodule_inf (U₁ U₂ : Submodule K V) :
    submodule (K := K) (L := L) (U₁ ⊓ U₂) =
      submodule (K := K) (L := L) U₁ ⊓ submodule (K := K) (L := L) U₂ := by
  let b := Module.Basis.ofVectorSpace K L; ext x
  simp only [Submodule.mem_inf, mem_submodule_coord_iff b, forall_and]
theorem submodule_bot : submodule (K := K) (L := L) (⊥ : Submodule K V) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ ext <| let b := Module.Basis.ofVectorSpace K L
    eq_zero_of_coordProj_eq_zero b fun i ↦
      (Submodule.mem_bot K).mp ((mem_submodule_coord_iff b ⊥ _).mp hx i)

/-- The `AddGroupFilterBasis` on `Ind K L V` generated by `{ Ind.submodule U.1 | U }` as `U`
ranges over `OpenSubmodule K V`. -/
@[instance_reducible] noncomputable def filterBasis : AddGroupFilterBasis (Ind K L V) :=
  addGroupFilterBasisOfComm
    { s | ∃ U : OpenSubmodule K V, (submodule (K := K) (L := L) U.1 : Set (Ind K L V)) = s }
    ⟨_, ⟨⊤, isOpen_univ⟩, rfl⟩
    (by rintro _ _ ⟨U₁, rfl⟩ ⟨U₂, rfl⟩; exact ⟨_, ⟨⟨U₁.1 ⊓ U₂.1, U₁.2.inter U₂.2⟩, rfl⟩,
      SetLike.coe_subset_coe.mpr (submodule_inf U₁.1 U₂.1).le⟩)
    (by rintro _ ⟨U, rfl⟩; exact (submodule U.1).zero_mem)
    (by rintro _ ⟨U, rfl⟩; exact ⟨_, ⟨U, rfl⟩, fun _ ⟨_, hx, _, hy, h⟩ ↦
      h ▸ (submodule U.1).add_mem hx hy⟩)
    (by rintro _ ⟨U, rfl⟩; exact ⟨_, ⟨U, rfl⟩, fun _ hx ↦ (submodule U.1).neg_mem hx⟩)

@[simp] theorem mem_filterBasis_iff {s : Set (Ind K L V)} :
    s ∈ filterBasis (K := K) (L := L) (V := V) ↔
      ∃ U : OpenSubmodule K V, (submodule (K := K) (L := L) U.1 : Set (Ind K L V)) = s := by rfl

noncomputable instance instTopologicalSpace : TopologicalSpace (Ind K L V) :=
  (filterBasis (K := K) (L := L) (V := V)).topology
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Ind K L V) :=
  (filterBasis (K := K) (L := L) (V := V)).isTopologicalAddGroup
theorem topology_eq_filterBasis : (inferInstance : TopologicalSpace (Ind K L V)) =
    (filterBasis (K := K) (L := L) (V := V)).topology := by rfl

/-- The submodules `Ind.submodule U.1` (`U : OpenSubmodule K V`) form a neighborhood basis at
`0` in `Ind K L V`. -/
theorem hasBasis_openSubmodule : (𝓝 (0 : Ind K L V)).HasBasis (fun _ : OpenSubmodule K V ↦ True)
    (fun U ↦ (submodule (K := K) (L := L) U.1 : Set (Ind K L V))) := by
  rw [filterBasis.nhds_zero_eq]; exact filterBasis.toFilterBasis.hasBasis.to_hasBasis
    (fun _ ⟨U, h⟩ ↦ ⟨U, trivial, h ▸ Subset.rfl⟩) (fun U _ ↦ ⟨_, ⟨U, rfl⟩, Subset.rfl⟩)

/-- Every open `K`-submodule `U ≤ V` induces an open `L`-submodule `Ind.submodule U` of
`Ind K L V`. -/
theorem isOpen_submodule {U : Submodule K V} (hU : IsOpen (U : Set V)) :
    IsOpen (submodule (K := K) (L := L) U : Set (Ind K L V)) :=
  (submodule (K := K) (L := L) U).toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
    hasBasis_openSubmodule.mem_iff.mpr ⟨⟨U, hU⟩, trivial, Subset.rfl⟩

instance instIsLinearTopologyL : IsLinearTopology L (Ind K L V) :=
  IsLinearTopology.mk_of_hasBasis' L hasBasis_openSubmodule fun U l _ hm ↦ U.smul_mem l hm
instance instContinuousConstSMulL : ContinuousConstSMul L (Ind K L V) :=
  continuousConstSMul_of_isLinearTopology
instance instContinuousSMulL [TopologicalSpace L] [DiscreteTopology L] :
    ContinuousSMul L (Ind K L V) := continuousSMul_of_isLinearTopology

instance instDiscreteTopology [DiscreteTopology V] : DiscreteTopology (Ind K L V) := by
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  have h0 : IsOpen ({(0 : Ind K L V)} : Set _) := by
    simpa [submodule_bot] using
      isOpen_submodule (K := K) (L := L) (isOpen_discrete ((⊥ : Submodule K V) : Set V))
  simpa using (Homeomorph.addLeft x).isOpenMap _ h0

end SubmoduleAPI

/-! ### Basis Product Realization, Local Linear Compactness, and Coincidence with `IndLC` -/

private theorem mem_nhds_zero_invLim {K : Type v} {I : Type*} [Field K] [Preorder I]
    (S : ProjectiveSystem K I) [∀ i, DiscreteTopology (S.obj i)] {s : Set S.InvLim}
    (hs : s ∈ 𝓝 0) :
    ∃ J : Set I, J.Finite ∧ ∀ x : S.InvLim, (∀ i ∈ J, S.proj i x = 0) → x ∈ s := by
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap,
    show ((0 : S.InvLim) : ∀ i, S.obj i) = 0 from rfl, nhds_pi] at hs
  simp_rw [@nhds_discrete _ _ inferInstance] at hs
  obtain ⟨t, ht, hsub⟩ := hs; obtain ⟨J, hJf, hJ⟩ := Filter.mem_pi_pure.mp ht
  exact ⟨J, hJf, fun x hx ↦ hsub (hJ _ hx)⟩

section BasisAndLC
variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- Given a finite `K`-basis `b` of `L` and a linearly topologized `K`-group `V`,
`Ind K L V` is topologically `K`-linearly isomorphic to `ι → V`. -/
noncomputable def basisPiEquiv [IsTopologicalAddGroup V] [IsLinearTopology K V] {ι : Type*}
    (b : Module.Basis ι K L) [Fintype ι] : Ind K L V ≃L[K] (ι → V) := by
  let toLin : Ind K L V →ₗ[K] (ι → V) :=
    LinearMap.pi fun i ↦ (coordProj b i).comp linearEquivK.toLinearMap
  let invLin : (ι → V) →ₗ[K] Ind K L V :=
    ⟨⟨fun w ↦ ∑ i, tmk (b i) (w i), fun _ _ ↦ by simp [tmk_add_right, Finset.sum_add_distrib]⟩,
     fun _ _ ↦ by simp [tmk_smul, Finset.smul_sum]⟩
  have hleft (x) : invLin (toLin x) = x := inductionOn x (fun l v ↦ ext <| by
    change linearEquivK (∑ i, tmk (b i) (coordProj b i (l ⊗ₜ[K] v))) = l ⊗ₜ[K] v
    simp_rw [_root_.map_sum, linearEquivK_apply, toTensorProduct_tmk, coordProj_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.coord_apply, b.sum_repr l])
    fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]
  have hright (w) : toLin (invLin w) = w := funext fun j ↦ by
    change coordProj b j (linearEquivK (∑ i, tmk (b i) (w i))) = w j
    simp [coordProj_tmul, b.coord_apply, b.repr_self]
  exact ⟨⟨toLin, invLin, hleft, hright⟩, continuous_pi fun i ↦ continuous_of_continuousAt_zero
    (coordProj b i |>.comp linearEquivK.toLinearMap).toAddMonoidHom <| by
      rw [ContinuousAt, _root_.map_zero,
        hasBasis_openSubmodule.tendsto_iff (IsLinearTopology.hasBasis_open_submodule K)]
      exact fun U hU ↦ ⟨⟨U, hU⟩, trivial, fun x hx ↦ (mem_submodule_coord_iff b U x).mp hx i⟩,
    continuous_of_continuousAt_zero invLin.toAddMonoidHom <| by
      rw [ContinuousAt, _root_.map_zero, hasBasis_openSubmodule.tendsto_right_iff]; rintro U -
      exact Filter.mem_of_superset ((isOpen_set_pi Set.finite_univ fun _ _ ↦ U.2).mem_nhds
        fun _ _ ↦ U.1.zero_mem) fun w hw ↦ (submodule U.1).sum_mem fun i _ ↦
          tmk_mem_submodule (b i) (hw i (Set.mem_univ i))⟩

@[simp] theorem basisPiEquiv_tmk [IsTopologicalAddGroup V] [IsLinearTopology K V] {ι : Type*}
    (b : Module.Basis ι K L) [Fintype ι] (l : L) (v : V) :
    basisPiEquiv b (tmk l v) = fun i ↦ b.coord i l • v := by ext i; exact coordProj_tmul b i l v
@[simp] theorem basisPiEquiv_symm_apply [IsTopologicalAddGroup V] [IsLinearTopology K V]
    {ι : Type*} (b : Module.Basis ι K L) [Fintype ι] (w : ι → V) :
    (basisPiEquiv b).symm w = ∑ i : ι, tmk (b i) (w i) := by rfl

instance instT2Space [T2Space V] [IsTopologicalAddGroup V] [IsLinearTopology K V] :
    T2Space (Ind K L V) := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  let b := Module.Basis.ofVectorSpace K L
  have ⟨i, hi⟩ : ∃ i, coordProj b i x.toTensorProduct ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (ext (eq_zero_of_coordProj_eq_zero b hall))
  obtain ⟨V₀, _, hV₀, _, h0V₀, hxV₁, hdisj⟩ := t2_separation (Ne.symm hi)
  obtain ⟨U, hU, hU_sub⟩ := (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)).mem_iff.mp
    (hV₀.mem_nhds h0V₀)
  exact ⟨_, (isOpen_submodule hU).mem_nhds (submodule (K := K) (L := L) U).zero_mem,
    fun hm ↦ Set.disjoint_left.mp hdisj (hU_sub ((mem_submodule_coord_iff b U x).mp hm i)) hxV₁⟩

/-- When `V` is locally linearly compact, the open submodules `Ind.submodule U.1` for
`U : OpenLCSubspace K V` form a neighborhood basis at `0` in `Ind K L V`. -/
theorem hasBasis_openLCSubspace [hV : IsLocallyLinearlyCompact K V] :
    (𝓝 (0 : Ind K L V)).HasBasis (fun _ : OpenLCSubspace K V ↦ True)
      (fun U ↦ (submodule (K := K) (L := L) U.1 : Set (Ind K L V))) :=
  hasBasis_openSubmodule.to_hasBasis (fun W _ ↦
    let ⟨U, ⟨hUo, hUl⟩, hUW⟩ :=
      hV.hasBasis_open_isLinearlyCompact.mem_iff.mp (W.2.mem_nhds W.1.zero_mem)
    ⟨⟨U, hUo, hUl⟩, trivial, submodule_mono hUW⟩) fun U _ ↦ ⟨⟨U.1, U.2.1⟩, trivial, Subset.rfl⟩

private noncomputable def submoduleEquivTensor (U : Submodule K V) :
    (L ⊗[K] U) ≃ₗ[L] submodule (K := K) (L := L) U :=
  LinearEquiv.ofInjective (submoduleMap U) (submoduleMap_injective U)

/-- For an open linearly compact `K`-submodule `U ≤ V` and finite `K ≤ L`, the subspace
`Ind.submodule U` is topologically `L`-linearly isomorphic to `IndLC K L U`. -/
noncomputable def submoduleEquivIndLC [TopologicalSpace L] [DiscreteTopology L]
    [FiniteDimensional K L] (U : Submodule K V) (hU : IsOpen (U : Set V))
    [IsLinearlyCompact K U] : submodule (K := K) (L := L) U ≃L[L] IndLC K L U := by
  let eAlg : submodule (K := K) (L := L) U ≃ₗ[L] IndLC K L U :=
    (submoduleEquivTensor U).symm.trans (IndLC.fromTensorEquiv (K := K) (L := L) (V := U))
  have heAlg (z : L ⊗[K] U) : eAlg (submoduleEquivTensor U z) = IndLC.fromTensorEquiv z :=
    congrArg IndLC.fromTensorEquiv ((submoduleEquivTensor U).symm_apply_apply z)
  let b := Module.Basis.ofVectorSpace K L
  have hcont_to : Continuous eAlg := continuous_of_continuousAt_zero eAlg.toAddMonoidHom <| by
    rw [ContinuousAt, _root_.map_zero, Filter.tendsto_iff_forall_eventually_mem]; rintro t ht
    rw [IndLC.homeomorph.isInducing.nhds_eq_comap 0, IndLC.homeomorph_apply,
      IndLC.toCompleteTensorProduct_zero, Filter.mem_comap] at ht; obtain ⟨s, hs, hst⟩ := ht
    let _ : ∀ p, DiscreteTopology ((tensorProjectiveSystem K L U).obj p) := fun _ ↦ ⟨rfl⟩
    obtain ⟨I, hIf, hI⟩ := mem_nhds_zero_invLim (tensorProjectiveSystem K L U) hs; classical
    let W_U : OpenSubmodule K U := ⟨⨅ p ∈ hIf.toFinset, (ofDual p.2).1, by
      simpa only [Submodule.coe_iInf] using isOpen_biInter_finset fun p _ ↦ (ofDual p.2).2⟩
    let W_V : OpenSubmodule K V := ⟨W_U.1.map U.subtype, hU.isOpenMap_subtype_val _ W_U.2⟩
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hasBasis_openSubmodule.mem_iff.mpr ⟨W_V, trivial, Subset.rfl⟩)) fun x hx ↦
        hst (hI _ fun ⟨p₁, p₂⟩ hp ↦ ?_)
    obtain ⟨z, rfl⟩ := (submoduleEquivTensor U).surjective x; rw [IndLC.homeomorph_apply]
    change CompleteTensorProduct.proj (ofDual p₁) (ofDual p₂)
      (eAlg (submoduleEquivTensor U z)).toCompleteTensorProduct = 0
    rw [heAlg, IndLC.fromTensorEquiv_apply, IndLC.toCompleteTensorProduct_fromTensorL,
      CompleteTensorProduct.proj_fromTensorProduct]
    obtain ⟨s', -, hz⟩ := exists_finset_eq_sum_tmul b z; rw [hz, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hz' := (mem_submodule_coord_iff b W_V.1 _).mp hx i
      change coordProj b i (lmap U.subtype z) ∈ W_U.1.map U.subtype at hz'
      rw [coordProj_lmap] at hz'; obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp hz'
      change (ofDual p₁).1.mkQ (b i) ⊗ₜ[K] Submodule.Quotient.mk (coordProj b i z) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext heq ▸ (Submodule.mem_iInf _).mp
        ((Submodule.mem_iInf _).mp hu (p₁, p₂)) (hIf.mem_toFinset.mpr hp)), TensorProduct.tmul_zero]
  exact ⟨eAlg, hcont_to, Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    continuous_of_continuousAt_zero
      ((submodule (K := K) (L := L) U).subtype.toAddMonoidHom.comp eAlg.symm.toAddMonoidHom) <| by
    rw [ContinuousAt, _root_.map_zero, hasBasis_openSubmodule.tendsto_right_iff]; rintro W_V -
    let W' : OpenSubmodule K U := ⟨W_V.1.comap U.subtype, W_V.2.preimage continuous_subtype_val⟩
    let Ubot : OpenSubmodule K L := ⟨⊥, isOpen_discrete _⟩
    let _ : DiscreteTopology ((tensorProjectiveSystem K L U).obj (toDual Ubot, toDual W')) := ⟨rfl⟩
    refine Filter.mem_of_superset (((isOpen_discrete ({0} : Set _)).preimage
      (IndLC.proj Ubot W').continuous).mem_nhds
      (Set.mem_singleton_iff.mpr (_root_.map_zero (IndLC.proj Ubot W')))) fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := IndLC.fromTensorEquiv.surjective y
    have h0 : IndLC.proj Ubot W' (IndLC.fromTensorEquiv z) = 0 := Set.mem_singleton_iff.mp hy
    rw [IndLC.proj_apply, IndLC.fromTensorEquiv_apply, IndLC.toCompleteTensorProduct_fromTensorL,
      CompleteTensorProduct.proj_fromTensorProduct] at h0
    change (eAlg.symm (IndLC.fromTensorEquiv z)).1 ∈ submodule (K := K) (L := L) W_V.1
    rw [eAlg.symm_apply_eq.mpr (heAlg z).symm]
    exact (mem_submodule_coord_iff b W_V.1 _).mpr fun i ↦
      show coordProj b i (lmap U.subtype z) ∈ _ from
        coordProj_lmap b i U.subtype z ▸ coordProj_mem_of_map_mkQ_eq_zero b W'.1 z h0 i⟩

@[simp] theorem submoduleEquivIndLC_tmk [TopologicalSpace L] [DiscreteTopology L]
    [FiniteDimensional K L] (U : Submodule K V) (hU : IsOpen (U : Set V))
    [IsLinearlyCompact K U] (l : L) (u : U) :
    submoduleEquivIndLC U hU ⟨tmk l u.1, tmk_mem_submodule l u.2⟩ = IndLC.tmk l u := by
  change IndLC.fromTensorEquiv ((submoduleEquivTensor U).symm
    (submoduleEquivTensor U (l ⊗ₜ[K] u))) = _
  rw [(submoduleEquivTensor U).symm_apply_apply]; exact IndLC.fromTensorEquiv_tmul l u

/-- Every open linearly compact `K`-subspace `U` of `V` induces an open linearly compact
`L`-subspace `Ind.submodule U.1` of `Ind K L V` (for finite `K ≤ L`). -/
noncomputable def openLCSubspace [FiniteDimensional K L]
    (U : OpenLCSubspace K V) : OpenLCSubspace L (Ind K L V) :=
  ⟨submodule U.1, isOpen_submodule U.2.1, by
    let _ : TopologicalSpace L := ⊥; have _ : DiscreteTopology L := ⟨rfl⟩
    have _ := U.2.2; have _ := IndLC.isLinearlyCompact (K := K) (L := L) (V := U.1)
    exact IsLinearlyCompact.of_continuousLinearEquiv (submoduleEquivIndLC U.1 U.2.1).symm⟩

@[simp] theorem coe_openLCSubspace [FiniteDimensional K L]
    (U : OpenLCSubspace K V) : (openLCSubspace (K := K) (L := L) U).1 = submodule U.1 := by rfl

instance isLocallyLinearlyCompact [FiniteDimensional K L] [IsLocallyLinearlyCompact K V] :
    IsLocallyLinearlyCompact L (Ind K L V) :=
  let ⟨U⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr ⟨_, (openLCSubspace U).2⟩

private noncomputable def topEquiv : (⊤ : Submodule K V) ≃L[K] V :=
  ⟨Submodule.topEquiv, continuous_subtype_val, continuous_id.subtype_mk fun _ ↦ trivial⟩

/-- Coincidence with `IndLC`: for a linearly compact `K`-space `V` and finite extension `K ≤ L`,
`Ind K L V` is topologically `L`-linearly isomorphic to `IndLC K L V`. -/
noncomputable def lcEquiv [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [IsLinearlyCompact K V] : Ind K L V ≃L[L] IndLC K L V := by
  have _ : IsLinearlyCompact K (⊤ : Submodule K V) :=
    IsLinearlyCompact.submodule_of_isOpen isOpen_univ
  have htop (x : Ind K L V) : x ∈ submodule (K := K) (L := L) (⊤ : Submodule K V) :=
    (mem_submodule_coord_iff (Module.Basis.ofVectorSpace K L) ⊤ x).mpr fun _ ↦ Submodule.mem_top
  let eTop : Ind K L V ≃L[L] submodule (K := K) (L := L) (⊤ : Submodule K V) :=
    ⟨(LinearEquiv.ofTop _ (eq_top_iff.mpr fun x _ ↦ htop x)).symm,
      continuous_id.subtype_mk htop, continuous_subtype_val⟩
  exact (eTop.trans (submoduleEquivIndLC (⊤ : Submodule K V) isOpen_univ)).trans
    (IndLC.equivOfEquiv L topEquiv)

@[simp] theorem lcEquiv_tmk [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [IsLinearlyCompact K V] (l : L) (v : V) : lcEquiv (tmk l v : Ind K L V) = IndLC.tmk l v := by
  have _ : IsLinearlyCompact K (⊤ : Submodule K V) :=
    IsLinearlyCompact.submodule_of_isOpen isOpen_univ
  change IndLC.equivOfEquiv L topEquiv (submoduleEquivIndLC (⊤ : Submodule K V) isOpen_univ
    ⟨tmk l (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule K V)).1, tmk_mem_submodule l trivial⟩) = _
  rw [submoduleEquivIndLC_tmk]; exact IndLC.equivOfEquiv_tmk topEquiv l ⟨v, Submodule.mem_top⟩
@[simp] theorem lcEquiv_symm_tmk [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [IsLinearlyCompact K V] (l : L) (v : V) :
    (lcEquiv (K := K) (L := L) (V := V)).symm (IndLC.tmk l v) = tmk l v :=
  lcEquiv.symm_apply_eq.mpr (lcEquiv_tmk l v).symm

end BasisAndLC

/-! ### Functoriality, Product Preservation, and `Ind` / `Res` Adjunction -/

section MapAndEquiv
variable {K : Type v} [Field K]

private theorem clm_ext {L : Type w} [Field L] [Algebra K L] {V W : Type*} [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [AddCommGroup W] [TopologicalSpace W] [Module L W]
    {f g : Ind K L V →L[L] W} (h : ∀ v : V, f (tmk 1 v) = g (tmk 1 v)) : f = g :=
  ContinuousLinearMap.ext fun x ↦ inductionOn x
    (fun l v ↦ by rw [← mul_one l, ← smul_tmk, f.map_smul, g.map_smul, h v])
    (fun _ _ hx hy ↦ by rw [f.map_add, g.map_add, hx, hy])

/-- Functoriality of `Ind`: a continuous `K`-linear map `φ : V →L[K] W` induces a continuous
`L`-linear map `Ind.map L φ : Ind K L V →L[L] Ind K L W`. -/
noncomputable def map (L : Type w) {V W : Type*} [Field L] [Algebra K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (φ : V →L[K] W) : Ind K L V →L[L] Ind K L W := by
  let fL : Ind K L V →ₗ[L] Ind K L W :=
    linearEquivL.symm.toLinearMap.comp ((lmap φ.toLinearMap).comp linearEquivL.toLinearMap)
  refine ⟨fL, continuous_of_continuousAt_zero fL.toAddMonoidHom ?_⟩
  rw [ContinuousAt, _root_.map_zero, hasBasis_openSubmodule.tendsto_iff hasBasis_openSubmodule]
  refine fun W' _ ↦ ⟨⟨W'.1.comap φ.toLinearMap, W'.2.preimage φ.continuous⟩, trivial, fun x hx ↦ ?_⟩
  let b := Module.Basis.ofVectorSpace K L
  exact (mem_submodule_coord_iff b W'.1 _).mpr fun i ↦ by
    change coordProj b i (lmap φ.toLinearMap x.toTensorProduct) ∈ W'.1
    rw [coordProj_lmap]; exact (mem_submodule_coord_iff b _ x).mp hx i

/-- Functoriality of `Ind` on topological `K`-linear isomorphisms. -/
noncomputable def equivOfEquiv (L : Type w) {V W : Type*} [Field L] [Algebra K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (e : V ≃L[K] W) : Ind K L V ≃L[L] Ind K L W :=
  ContinuousLinearEquiv.equivOfInverse (Ind.map L e.toContinuousLinearMap)
    (Ind.map L e.symm.toContinuousLinearMap)
    (fun x ↦ inductionOn x (fun _ _ ↦ ext <| by simp [Ind.map, lmap])
      (fun _ _ hx hy ↦ by rw [_root_.map_add, _root_.map_add, hx, hy]))
    (fun x ↦ inductionOn x (fun _ _ ↦ ext <| by simp [Ind.map, lmap])
      (fun _ _ hx hy ↦ by rw [_root_.map_add, _root_.map_add, hx, hy]))

section MapAndEquivLemmas
variable {L : Type w} [Field L] [Algebra K L] {V W : Type*} [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
@[simp] theorem map_tmk (φ : V →L[K] W) (l : L) (v : V) :
    Ind.map L φ (tmk l v) = tmk l (φ v) := by rfl
@[simp] theorem map_id : Ind.map L (ContinuousLinearMap.id K V) = .id L (Ind K L V) :=
  clm_ext fun _ ↦ by rfl
@[simp] theorem map_comp {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    (ψ : W →L[K] Z) (φ : V →L[K] W) :
    Ind.map L (ψ.comp φ) = (Ind.map L ψ).comp (Ind.map L φ) := clm_ext fun _ ↦ by rfl
@[simp] theorem map_zero : Ind.map L (0 : V →L[K] W) = 0 := clm_ext fun _ ↦ by simp
@[simp] theorem map_add [ContinuousAdd W] (φ ψ : V →L[K] W) :
    Ind.map L (φ + ψ) = Ind.map L φ + Ind.map L ψ := clm_ext fun _ ↦ by simp [tmk_add_right]
@[simp] theorem map_smul [ContinuousConstSMul K W] (c : K) (φ : V →L[K] W) :
    Ind.map L (c • φ) = algebraMap K L c • Ind.map L φ :=
  clm_ext fun _ ↦ by simp [tmk_smul, algebraMap_smul]
@[simp] theorem map_pow (φ : V →L[K] V) (n : ℕ) : Ind.map L (φ ^ n) = (Ind.map L φ) ^ n := by
  induction n with | zero => exact map_id | succ _ ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, map_comp, ih]; rfl
@[simp] theorem equivOfEquiv_tmk (e : V ≃L[K] W) (l : L) (v : V) :
    equivOfEquiv L e (tmk l v) = tmk l (e v) := by rfl
@[simp] theorem equivOfEquiv_symm (e : V ≃L[K] W) :
    (equivOfEquiv L e).symm = equivOfEquiv L e.symm := by rfl
end MapAndEquivLemmas
end MapAndEquiv

/-- Additivity / product preservation: `Ind K L (V × W) ≃L[L] (Ind K L V × Ind K L W)`. -/
noncomputable def prodEquiv (K : Type v) (L : Type w) (V W : Type*) [Field K] [Field L]
    [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V] [AddCommGroup W]
    [Module K W] [TopologicalSpace W] : Ind K L (V × W) ≃L[L] (Ind K L V × Ind K L W) :=
  let toFun := (Ind.map L (.fst K V W)).prod (Ind.map L (.snd K V W))
  let invFun := (Ind.map L (.inl K V W)).comp (.fst L _ _) +
    (Ind.map L (.inr K V W)).comp (.snd L _ _)
  ContinuousLinearEquiv.equivOfInverse toFun invFun
    (DFunLike.congr_fun <| clm_ext (f := invFun.comp toFun) (g := .id L _)
      fun _ ↦ by simp [toFun, invFun, ← tmk_add_right])
    fun ⟨_, _⟩ ↦ by
      refine Prod.ext ?_ ?_ <;> { dsimp [toFun, invFun]; simp only [add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', _root_.map_add]; rw [← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_apply, ← map_comp, ← map_comp]; simp }

/-- The canonical adjunction unit `V →L[K] Res K L (Ind K L V)` sending `v` to `1 ⊗ₜ v`. -/
noncomputable def tmkOne (K : Type v) (L : Type w) (V : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V] :
    V →L[K] Res K L (Ind K L V) :=
  ⟨{ toFun := fun v ↦ Res.of (tmk (1 : L) v), map_add' := fun _ _ ↦ Res.ext (tmk_add_right 1 _ _)
     map_smul' := fun _ _ ↦ Res.ext (by simp [tmk_smul, algebraMap_smul]) },
   Res.isInducing_val.continuous_iff.mpr <| continuous_of_continuousAt_zero
     (⟨⟨fun v ↦ tmk (1 : L) v, tmk_zero_right 1⟩, tmk_add_right 1⟩ : V →+ Ind K L V) <| by
     rw [ContinuousAt, _root_.map_zero, hasBasis_openSubmodule.tendsto_right_iff]
     exact fun U _ ↦ Filter.mem_of_superset (U.2.mem_nhds U.1.zero_mem) fun _ hv ↦
       tmk_mem_submodule 1 hv⟩

variable {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L]

@[simp] theorem prodEquiv_tmk {V W : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] (l : L) (v : V) (w : W) :
    prodEquiv K L V W (tmk l (v, w)) = (tmk l v, tmk l w) :=
  Prod.ext (map_tmk (.fst K V W) l (v, w)) (map_tmk (.snd K V W) l (v, w))
@[simp] theorem prodEquiv_symm_tmk {V W : Type*} [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (l l' : L) (v : V) (w : W) :
    (prodEquiv K L V W).symm (tmk l v, tmk l' w) = tmk l (v, 0) + tmk l' (0, w) :=
  congrArg₂ (· + ·) (map_tmk (.inl K V W) l v) (map_tmk (.inr K V W) l' w)
@[simp] theorem tmkOne_apply {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (v : V) : tmkOne K L V v = Res.of (tmk (1 : L) v) := by rfl

variable {V W : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V] [AddCommGroup W]
  [Module L W] [TopologicalSpace W] [IsTopologicalAddGroup W] [IsLinearTopology L W]

private noncomputable def liftLinearPack (f : V →L[K] Res K L W) :
    { g : Ind K L V →ₗ[L] W // ∀ l v, g (tmk l v) = l • (f v).val } :=
  let _ : Module K W := Module.compHom W (algebraMap K L)
  let _ : IsScalarTower K L W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let bilin : L →ₗ[L] V →ₗ[K] W :=
    ⟨⟨fun l ↦ ⟨⟨fun v ↦ l • (f v).val, fun _ _ ↦ by rw [f.map_add, Res.val_add, smul_add]⟩,
      fun c v ↦ by
        change l • (f (c • v)).val = algebraMap K L c • (l • (f v).val)
        rw [f.map_smul, Res.val_smul, ← mul_smul, mul_comm, mul_smul]⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _⟩,
     fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _⟩
  ⟨(TensorProduct.AlgebraTensorModule.lift bilin).comp linearEquivL.toLinearMap,
   fun l v ↦ TensorProduct.AlgebraTensorModule.lift_tmul bilin l v⟩

/-- Universal property of `Ind`: every continuous `K`-linear map `f : V →L[K] Res K L W` into a
linearly topologized topological `L`-group `W` factors uniquely through `tmk 1` via
`Ind.lift f : Ind K L V →L[L] W`. -/
noncomputable def lift (f : V →L[K] Res K L W) : Ind K L V →L[L] W := by
  refine ⟨(liftLinearPack f).1,
    continuous_of_continuousAt_zero (liftLinearPack f).1.toAddMonoidHom ?_⟩
  rw [ContinuousAt, _root_.map_zero,
    hasBasis_openSubmodule.tendsto_iff (IsLinearTopology.hasBasis_open_submodule L)]
  rintro U_W hU_W
  let U_V : OpenSubmodule K V := ⟨(Res.comapSubmodule K U_W).comap f.toLinearMap,
    ((Res.isOpen_comapSubmodule_iff U_W).mpr hU_W).preimage f.continuous⟩
  refine ⟨U_V, trivial, fun x hx ↦ ?_⟩; obtain ⟨z, hz⟩ := mem_submodule_iff.mp hx
  suffices h : ∀ z, (liftLinearPack f).1 (linearEquivL.symm (lmap U_V.1.subtype z)) ∈ U_W from
    ext hz.symm ▸ h z
  intro z; induction z using TensorProduct.inductionOn with
  | tmul l u =>
    rw [show (liftLinearPack f).1 (linearEquivL.symm (lmap U_V.1.subtype (l ⊗ₜ[K] u))) =
      (liftLinearPack f).1 (tmk l u.1) from rfl, (liftLinearPack f).2]
    exact U_W.smul_mem l (Res.mem_comapSubmodule.mp u.2)
  | add _ _ h₁ h₂ => simp only [_root_.map_add]; exact U_W.add_mem h₁ h₂

@[simp] theorem lift_tmk (f : V →L[K] Res K L W) (l : L) (v : V) :
    lift f (tmk l v) = l • (f v).val := (liftLinearPack f).2 l v
theorem lift_tmk_one (f : V →L[K] Res K L W) (v : V) :
    lift f (tmk (1 : L) v) = (f v).val := by simp
theorem lift_unique (f : V →L[K] Res K L W) (g : Ind K L V →L[L] W)
    (hg : ∀ v : V, g (tmk (1 : L) v) = (f v).val) : g = lift f :=
  clm_ext fun v ↦ (hg v).trans (lift_tmk_one f v).symm

/-- Additive adjunction equivalence `(Ind K L V →L[L] W) ≃+ (V →L[K] Res K L W)` without
requiring a separate `Module K W` instance. -/
noncomputable def homAddEquiv [IsTopologicalAddGroup V] :
    (Ind K L V →L[L] W) ≃+ (V →L[K] Res K L W) where
  toFun g := (Res.map K g).comp (tmkOne K L V); invFun f := lift f
  left_inv g := (lift_unique _ g fun _ ↦ by simp).symm
  right_inv _ := ContinuousLinearMap.ext fun _ ↦ Res.ext (by simp)
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ Res.ext (by simp)

@[simp] theorem homAddEquiv_apply [IsTopologicalAddGroup V] (g : Ind K L V →L[L] W) (v : V) :
    homAddEquiv g v = Res.of (g (tmk (1 : L) v)) := by ext; simp [homAddEquiv]
@[simp] theorem homAddEquiv_symm_apply [IsTopologicalAddGroup V] (f : V →L[K] Res K L W) :
    (homAddEquiv (K := K) (L := L) (V := V) (W := W)).symm f = lift f := by rfl

section HomEquiv
variable [IsTopologicalAddGroup V] [Module K W] [IsScalarTower K L W]
  [ContinuousConstSMul L W] [ContinuousConstSMul K W]
/-- The `Ind` / `Res` adjunction (`eq:3.10`):
`CHom_L(Ind^L_K(V), W) ≃_K CHom_K(V, Res^L_K(W))` for linearly topologized `L`-spaces `W`. -/
noncomputable def homEquiv : (Ind K L V →L[L] W) ≃ₗ[K] (V →L[K] Res K L W) where
  toAddEquiv := homAddEquiv
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ Res.ext (by
    simp [homAddEquiv_apply, algebraMap_smul])
@[simp] theorem homEquiv_apply (g : Ind K L V →L[L] W) (v : V) :
    homEquiv g v = Res.of (g (tmk (1 : L) v)) := homAddEquiv_apply g v
@[simp] theorem homEquiv_symm_apply (f : V →L[K] Res K L W) :
    (homEquiv (K := K) (L := L) (V := V) (W := W)).symm f = lift f := by rfl
end HomEquiv
end Ind

namespace IndLC
variable {K : Type v} {L : Type w} {V W : Type*} [Field K] [Field L] [Algebra K L]
  [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [IsLinearlyCompact K V] [AddCommGroup W] [Module L W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [IsLinearTopology L W]

/-- Additive `IndLC` / `Res` adjunction equivalence
`(IndLC K L V →L[L] W) ≃+ (V →L[K] Res K L W)`. -/
noncomputable def homAddEquiv : (IndLC K L V →L[L] W) ≃+ (V →L[K] Res K L W) where
  toFun g := Ind.homAddEquiv (g.comp Ind.lcEquiv.toContinuousLinearMap)
  invFun f := (Ind.lift f).comp Ind.lcEquiv.symm.toContinuousLinearMap
  left_inv g := by
    dsimp only; rw [← Ind.homAddEquiv_symm_apply, Ind.homAddEquiv.symm_apply_apply]; ext _; simp
  right_inv f := (congrArg Ind.homAddEquiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)).trans (Ind.homAddEquiv.apply_symm_apply f)
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ Res.ext (by simp)

@[simp] theorem homAddEquiv_apply (g : IndLC K L V →L[L] W) (v : V) :
    homAddEquiv g v = Res.of (g (IndLC.tmk (1 : L) v)) := by
  change Ind.homAddEquiv (g.comp Ind.lcEquiv.toContinuousLinearMap) v = _
  simp [Ind.homAddEquiv_apply]
@[simp] theorem homAddEquiv_symm_apply (f : V →L[K] Res K L W) :
    (homAddEquiv (K := K) (L := L) (V := V) (W := W)).symm f =
      (Ind.lift f).comp Ind.lcEquiv.symm.toContinuousLinearMap := by rfl

section HomEquiv
variable [Module K W] [IsScalarTower K L W] [ContinuousConstSMul L W] [ContinuousConstSMul K W]
/-- The `IndLC` / `Res` adjunction (`eq:3.10`):
`CHom_L(IndLC^L_K(V), W) ≃_K CHom_K(V, Res^L_K(W))`. -/
noncomputable def homEquiv : (IndLC K L V →L[L] W) ≃ₗ[K] (V →L[K] Res K L W) where
  toAddEquiv := homAddEquiv
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ Res.ext (by
    simp [homAddEquiv_apply, algebraMap_smul])
@[simp] theorem homEquiv_apply (g : IndLC K L V →L[L] W) (v : V) :
    homEquiv g v = Res.of (g (IndLC.tmk (1 : L) v)) := homAddEquiv_apply g v
@[simp] theorem homEquiv_symm_apply (f : V →L[K] Res K L W) :
    (homEquiv (K := K) (L := L) (V := V) (W := W)).symm f =
      (Ind.lift f).comp Ind.lcEquiv.symm.toContinuousLinearMap := by rfl
end HomEquiv
end IndLC

end Papers.arxiv_1809_02144
