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

public import Papers.arxiv_1809_02144.CompleteTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Extension of Scalars for Linearly Compact Vector Spaces

Formalization of Section 3.2 of `arXiv:1809.02144v1` under standard Lean axioms, developing
$\mathrm{Ind}_K^L(V) = L \widehat{\otimes}_K V$ over linearly compact `K`-vector spaces for a
finite extension `K ≤ L`, its topological `L`-module structure, Proposition 3.1(1)–(2), linear
compactness over `L`, functoriality, product preservation, and universal property.

## Source correspondence (`arXiv:1809.02144v1`, Section 3.2)
- Construction & `L`-action (`main.tex:262`): `IndLC`, `IndLC.smul_tmk`.
- Prop. 3.1(1)–(2) & compactness (`eq:idnLC`): `tensorProjTopology`, `IndLC.projSystemEquiv`,
  `IndLC.canonicalTensorEquiv`, `IndLC.piEquivOfPi`, `IndLC.piEquiv`, `IndLC.isLinearlyCompact`.
- Functoriality, products, universal property: `IndLC.map`, `IndLC.equivOfEquiv`,
  `IndLC.prodEquiv`, `IndLC.lift`, `IndLC.lift_unique`.
- Source discrepancies: None.
-/

public section

open Filter Set Topology Pointwise TensorProduct
open OrderDual (ofDual toDual)

namespace Papers.arxiv_1809_02144

universe u v w z

/-! ### Definition and Basic `K`-Space Structure of `IndLC` -/

/-- The extension-of-scalars space $\mathrm{Ind}_K^L(V) = L \widehat{\otimes}_K V$ for a field
extension `K ≤ L` and a topological `K`-vector space `V`. -/
structure IndLC (K : Type v) (L : Type w) (V : Type u)
    [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] where
  /-- Construct an element of `IndLC K L V` from `CompleteTensorProduct K L V`. -/
  of ::
  /-- The underlying element of the complete tensor product `CompleteTensorProduct K L V`. -/
  toCompleteTensorProduct : CompleteTensorProduct K L V

namespace IndLC

section Basic

variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [TopologicalSpace L] [AddCommGroup V] [Module K V] [TopologicalSpace V]

@[ext] theorem ext {x y : IndLC K L V}
    (h : x.toCompleteTensorProduct = y.toCompleteTensorProduct) : x = y := by
  cases x; cases y; exact congrArg of h
@[simp] theorem of_toCompleteTensorProduct (x : IndLC K L V) : of x.toCompleteTensorProduct = x :=
  rfl
@[simp] theorem toCompleteTensorProduct_of (x : CompleteTensorProduct K L V) :
    (of x : IndLC K L V).toCompleteTensorProduct = x := rfl

noncomputable instance instAddCommGroup : AddCommGroup (IndLC K L V) where
  add x y := of (x.toCompleteTensorProduct + y.toCompleteTensorProduct)
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero := of 0; zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg x := of (-x.toCompleteTensorProduct)
  sub x y := of (x.toCompleteTensorProduct - y.toCompleteTensorProduct)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); nsmul n x := of (n • x.toCompleteTensorProduct)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul n x := of (n • x.toCompleteTensorProduct); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toCompleteTensorProduct)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toCompleteTensorProduct)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)

noncomputable instance instModuleK : Module K (IndLC K L V) where
  smul c x := of (c • x.toCompleteTensorProduct); one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); zero_smul _ := ext (zero_smul K _)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.toCompleteTensorProduct)

noncomputable instance instTopologicalSpace : TopologicalSpace (IndLC K L V) :=
  TopologicalSpace.induced toCompleteTensorProduct inferInstance

@[simp] theorem toCompleteTensorProduct_zero : (0 : IndLC K L V).toCompleteTensorProduct = 0 := rfl
@[simp] theorem toCompleteTensorProduct_add (x y : IndLC K L V) :
    (x + y).toCompleteTensorProduct = x.toCompleteTensorProduct + y.toCompleteTensorProduct := rfl
@[simp] theorem toCompleteTensorProduct_neg (x : IndLC K L V) :
    (-x).toCompleteTensorProduct = -x.toCompleteTensorProduct := rfl
@[simp] theorem toCompleteTensorProduct_sub (x y : IndLC K L V) :
    (x - y).toCompleteTensorProduct = x.toCompleteTensorProduct - y.toCompleteTensorProduct := rfl
@[simp] theorem toCompleteTensorProduct_smulK (c : K) (x : IndLC K L V) :
    (c • x).toCompleteTensorProduct = c • x.toCompleteTensorProduct := rfl

/-- Canonical topological `K`-linear equivalence `IndLC K L V ≃L[K] CompleteTensorProduct K L V`. -/
noncomputable def continuousLinearEquivK : IndLC K L V ≃L[K] CompleteTensorProduct K L V :=
  ⟨{ toFun := toCompleteTensorProduct, invFun := of, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
   continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩
/-- Canonical homeomorphism `IndLC K L V ≃ₜ CompleteTensorProduct K L V`. -/
noncomputable def homeomorph : IndLC K L V ≃ₜ CompleteTensorProduct K L V :=
  continuousLinearEquivK.toHomeomorph
/-- Canonical additive equivalence `IndLC K L V ≃+ CompleteTensorProduct K L V`. -/
noncomputable def addEquiv : IndLC K L V ≃+ CompleteTensorProduct K L V :=
  continuousLinearEquivK.toAddEquiv
/-- Canonical `K`-linear equivalence `IndLC K L V ≃ₗ[K] CompleteTensorProduct K L V`. -/
noncomputable def linearEquivK : IndLC K L V ≃ₗ[K] CompleteTensorProduct K L V :=
  continuousLinearEquivK.toLinearEquiv

@[simp] theorem continuousLinearEquivK_apply (x : IndLC K L V) :
    continuousLinearEquivK x = x.toCompleteTensorProduct := by rfl
@[simp] theorem continuousLinearEquivK_symm_apply (x : CompleteTensorProduct K L V) :
    (continuousLinearEquivK (K := K) (L := L) (V := V)).symm x = of x := by rfl
@[simp] theorem homeomorph_apply (x : IndLC K L V) :
    homeomorph x = x.toCompleteTensorProduct := by rfl
@[simp] theorem homeomorph_symm_apply (x : CompleteTensorProduct K L V) :
    (homeomorph (K := K) (L := L) (V := V)).symm x = of x := by rfl
@[simp] theorem addEquiv_apply (x : IndLC K L V) : addEquiv x = x.toCompleteTensorProduct := by rfl
@[simp] theorem addEquiv_symm_apply (x : CompleteTensorProduct K L V) :
    (addEquiv (K := K) (L := L) (V := V)).symm x = of x := by rfl
@[simp] theorem linearEquivK_apply (x : IndLC K L V) :
    linearEquivK x = x.toCompleteTensorProduct := by rfl
@[simp] theorem linearEquivK_symm_apply (x : CompleteTensorProduct K L V) :
    (linearEquivK (K := K) (L := L) (V := V)).symm x = of x := by rfl

instance instT2Space : T2Space (IndLC K L V) :=
  (homeomorph (K := K) (L := L) (V := V)).symm.t2Space
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (IndLC K L V) :=
  Topology.IsInducing.isTopologicalAddGroup (addEquiv (K := K) (L := L) (V := V)).toAddMonoidHom
    ⟨rfl⟩
instance instIsLinearTopologyK : IsLinearTopology K (IndLC K L V) :=
  IsLinearTopology.mk_of_hasBasis K (s := fun N : Submodule K _ ↦ N.comap linearEquivK.toLinearMap)
    (by rw [nhds_induced, toCompleteTensorProduct_zero]
        exact (IsLinearTopology.hasBasis_open_submodule K
          (M := CompleteTensorProduct K L V)).comap linearEquivK.toLinearMap)
instance instContinuousConstSMulK : ContinuousConstSMul K (IndLC K L V) :=
  continuousConstSMul_of_isLinearTopology

/-- The canonical pure complete tensor `l widehat⊗ v` inside `IndLC K L V`. -/
@[expose] noncomputable def tmk [IsTopologicalAddGroup L] [IsTopologicalAddGroup V]
    (l : L) (v : V) : IndLC K L V := ⟨CompleteTensorProduct.tmk l v⟩
@[simp] theorem toCompleteTensorProduct_tmk [IsTopologicalAddGroup L] [IsTopologicalAddGroup V]
    (l : L) (v : V) :
    (tmk l v : IndLC K L V).toCompleteTensorProduct = CompleteTensorProduct.tmk l v := rfl

/-- Canonical continuous `K`-linear projection `IndLC K L V →L[K] (L ⧸ U) ⊗[K] (V ⧸ U')`. -/
noncomputable def proj (U : OpenSubmodule K L) (U' : OpenSubmodule K V) : IndLC K L V →L[K]
    ((tensorProjectiveSystem K L V).obj (toDual U, toDual U')) :=
  (CompleteTensorProduct.proj U U').comp continuousLinearEquivK.toContinuousLinearMap
@[simp] theorem proj_apply (U : OpenSubmodule K L) (U' : OpenSubmodule K V) (x : IndLC K L V) :
    proj U U' x = CompleteTensorProduct.proj U U' x.toCompleteTensorProduct := by rfl
theorem proj_tmk [IsTopologicalAddGroup L] [IsTopologicalAddGroup V]
    (U : OpenSubmodule K L) (U' : OpenSubmodule K V) (l : L) (v : V) :
    proj U U' (tmk l v) = U.1.mkQ l ⊗ₜ[K] U'.1.mkQ v := by rfl
end Basic
end IndLC

/-! ### `L`-Vector Space Structure and Basis Realization -/

/-- Continuous `K`-linear left multiplication by `l : L` on a discrete field extension `K ≤ L`. -/
noncomputable def mulLeftL (K : Type v) (L : Type w) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] (l : L) : L →L[K] L :=
  ⟨Algebra.lmul K L l, continuous_of_discreteTopology⟩
@[simp] theorem mulLeftL_apply {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] (l l' : L) : mulLeftL K L l l' = l * l' := by rfl

namespace IndLC

private def openBotL (K : Type v) (L : Type w) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] : OpenSubmodule K L := ⟨⊥, isOpen_discrete _⟩

private lemma mem_nhds_zero_invLim {K : Type v} {I : Type*} [Field K] [Preorder I]
    (S : ProjectiveSystem K I) [∀ i, DiscreteTopology (S.obj i)] {s : Set S.InvLim}
    (hs : s ∈ 𝓝 0) :
    ∃ J : Set I, J.Finite ∧ ∀ x : S.InvLim, (∀ i ∈ J, S.proj i x = 0) → x ∈ s := by
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap,
    show ((0 : S.InvLim) : ∀ i, S.obj i) = 0 from rfl, nhds_pi,
    show Filter.pi (fun i ↦ 𝓝 ((0 : ∀ j, S.obj j) i)) = Filter.pi fun _ ↦ pure 0 from
      congrArg Filter.pi <| funext fun _ ↦ congrFun (@nhds_discrete _ _ inferInstance) 0] at hs
  rcases hs with ⟨t, ht, hsub⟩; rcases Filter.mem_pi_pure.mp ht with ⟨J, hJf, hJ⟩
  exact ⟨J, hJf, fun x hx ↦ hsub (hJ _ hx)⟩

section ModuleL
variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [TopologicalSpace L] [DiscreteTopology L] [AddCommGroup V] [Module K V] [TopologicalSpace V]

private noncomputable def mulMapL (l : L) (U : OpenSubmodule K L) :
    (L ⧸ (openBotL K L).1) →ₗ[K] (L ⧸ U.1) :=
  (⊥ : Submodule K L).liftQ (U.1.mkQ.comp (Algebra.lmul K L l)) bot_le
private noncomputable def mulT (l : L) (U : OpenSubmodule K L) (U' : OpenSubmodule K V) :
    (L ⧸ (openBotL K L).1) ⊗[K] (V ⧸ U'.1) →ₗ[K] (L ⧸ U.1) ⊗[K] (V ⧸ U'.1) :=
  TensorProduct.map (mulMapL l U) LinearMap.id
private lemma tensor_mkQ_apply {U' : OpenSubmodule K V} {W : Type*} [AddCommGroup W] [Module K W]
    (f g : (L ⧸ (openBotL K L).1) ⊗[K] (V ⧸ U'.1) →ₗ[K] W) (x)
    (h : ∀ l' v, f ((openBotL K L).1.mkQ l' ⊗ₜ[K] U'.1.mkQ v) =
      g ((openBotL K L).1.mkQ l' ⊗ₜ[K] U'.1.mkQ v)) : f x = g x :=
  LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ by
    obtain ⟨_, rfl⟩ := (openBotL K L).1.mkQ_surjective a
    obtain ⟨_, rfl⟩ := U'.1.mkQ_surjective b; exact h _ _) x

private lemma smul_compat (l : L) (x : IndLC K L V)
    {p q : (OpenSubmodule K L)ᵒᵈ × (OpenSubmodule K V)ᵒᵈ} (h : p ≤ q) :
    ((tensorProjectiveSystem K L V).map h) (mulT l (ofDual q.1) (ofDual q.2)
      (CompleteTensorProduct.proj (openBotL K L) (ofDual q.2) x.toCompleteTensorProduct)) =
    mulT l (ofDual p.1) (ofDual p.2) (CompleteTensorProduct.proj (openBotL K L) (ofDual p.2)
      x.toCompleteTensorProduct) := by
  rw [← CompleteTensorProduct.proj_map (U₁ := openBotL K L) (U₂ := openBotL K L)
    (U'₁ := ofDual p.2) (U'₂ := ofDual q.2) le_rfl h.2]
  exact tensor_mkQ_apply
    (((tensorProjectiveSystem K L V).map h).toLinearMap.comp (mulT l (ofDual q.1) (ofDual q.2)))
    ((mulT l (ofDual p.1) (ofDual p.2)).comp ((tensorProjectiveSystem K L V).map
      (i := (toDual (openBotL K L), p.2)) (j := (toDual (openBotL K L), q.2))
      ⟨le_rfl, h.2⟩).toLinearMap) _ fun _ _ ↦ rfl

noncomputable instance instModuleL : Module L (IndLC K L V) where
  smul l x := of ⟨fun p ↦ TensorProduct.map ((⊥ : Submodule K L).liftQ
      ((ofDual p.1).1.mkQ.comp (Algebra.lmul K L l)) bot_le) LinearMap.id
      (CompleteTensorProduct.proj ⟨⊥, isOpen_discrete _⟩ (ofDual p.2) x.toCompleteTensorProduct),
    fun _ _ h ↦ by exact smul_compat l x h⟩
  one_smul x := by
    refine ext <| CompleteTensorProduct.ext fun U U' ↦ (tensor_mkQ_apply (mulT 1 U U')
      ((tensorProjectiveSystem K L V).map (i := (_, toDual U'))
        (j := (toDual (openBotL K L), toDual U'))
        ⟨show (⊥ : Submodule K L) ≤ U.1 from bot_le, le_rfl⟩).toLinearMap _
      fun l' v ↦ congrArg (· ⊗ₜ[K] U'.1.mkQ v) (congrArg U.1.mkQ (one_mul l'))).trans
      (CompleteTensorProduct.proj_map bot_le le_rfl x.toCompleteTensorProduct)
  mul_smul l₁ l₂ x := by
    refine ext <| CompleteTensorProduct.ext fun U U' ↦ tensor_mkQ_apply (mulT (l₁ * l₂) U U')
      ((mulT l₁ U U').comp (mulT l₂ (openBotL K L) U')) _ fun l' v ↦
        congrArg (· ⊗ₜ[K] U'.1.mkQ v) (congrArg U.1.mkQ (mul_assoc l₁ l₂ l'))
  smul_zero _ := ext <| CompleteTensorProduct.ext fun _ _ ↦ map_zero _
  smul_add l _ _ := by
    exact ext <| CompleteTensorProduct.ext fun U U' ↦ _root_.map_add (mulT l U U') _ _
  add_smul l₁ l₂ x := by
    refine ext <| CompleteTensorProduct.ext fun U U' ↦ tensor_mkQ_apply (mulT (l₁ + l₂) U U')
      (mulT l₁ U U' + mulT l₂ U U') _ fun l' v ↦ by
        change U.1.mkQ ((l₁ + l₂) * l') ⊗ₜ[K] U'.1.mkQ v = _
        rw [add_mul, map_add, TensorProduct.add_tmul]; rfl
  zero_smul x := by
    refine ext <| CompleteTensorProduct.ext fun U U' ↦ (tensor_mkQ_apply (mulT 0 U U') 0 _
      fun l' v ↦ by change U.1.mkQ (0 * l') ⊗ₜ[K] U'.1.mkQ v = 0; simp).trans (map_zero _).symm

private lemma proj_smul (U : OpenSubmodule K L) (U' : OpenSubmodule K V) (l : L) (x : IndLC K L V) :
    proj U U' (l • x) = mulT l U U' (proj (openBotL K L) U' x) := by rfl
instance instIsScalarTowerKL : IsScalarTower K L (IndLC K L V) where
  smul_assoc c l x := by
    refine ext <| CompleteTensorProduct.ext fun U U' ↦ ?_
    change proj U U' ((c • l) • x) = c • proj U U' (l • x); rw [proj_smul, proj_smul]
    have hsm : mulMapL (K := K) (c • l) U = c • mulMapL (K := K) l U := LinearMap.ext fun a ↦ by
      rcases (openBotL K L).1.mkQ_surjective a with ⟨w, rfl⟩
      change U.1.mkQ ((c • l) * w) = c • U.1.mkQ (l * w); rw [Algebra.smul_mul_assoc, map_smul]
    exact LinearMap.congr_fun (hsm ▸ TensorProduct.map_smul_left c (mulMapL (K := K) l U)
      (LinearMap.id : (V ⧸ U'.1) →ₗ[K] _)) _
instance instSMulCommClassKL : SMulCommClass K L (IndLC K L V) where
  smul_comm c l x := by rw [← smul_one_smul L c (l • x), ← smul_assoc, smul_eq_mul, mul_comm,
    ← smul_eq_mul, smul_assoc, smul_one_smul]
@[simp] theorem smul_tmk [IsTopologicalAddGroup V] (l l' : L) (v : V) :
    l • (tmk l' v : IndLC K L V) = tmk (l * l') v := ext <| CompleteTensorProduct.ext fun U U' ↦ by
  change proj U U' (l • tmk l' v) = proj U U' (tmk (l * l') v)
  rw [proj_smul, proj_tmk, proj_tmk]; exact TensorProduct.map_tmul (mulMapL l U) LinearMap.id _ _

private noncomputable def kerProjL (U_V : OpenSubmodule K V) : Submodule L (IndLC K L V) where
  toAddSubmonoid := (LinearMap.ker (proj (openBotL K L) U_V).toLinearMap).toAddSubmonoid
  smul_mem' l x hx := (proj_smul (openBotL K L) U_V l x).trans
    (by rw [show proj (openBotL K L) U_V x = 0 from hx]; exact map_zero _)
private theorem hasBasis_nhds_zero_kerProjL :
    (𝓝 (0 : IndLC K L V)).HasBasis (fun _ : OpenSubmodule K V ↦ True)
      (fun U_V ↦ (kerProjL (K := K) (L := L) U_V : Set (IndLC K L V))) := by
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨U_V, _, hsub⟩ ↦ ?_⟩⟩
  · rw [nhds_induced, toCompleteTensorProduct_zero, Filter.mem_comap] at ht
    rcases ht with ⟨s, hs, hst⟩
    let _ : ∀ p, DiscreteTopology ((tensorProjectiveSystem K L V).obj p) := fun _ ↦ ⟨rfl⟩
    rcases mem_nhds_zero_invLim (tensorProjectiveSystem K L V) hs with ⟨I, hIf, hI⟩; classical
    let U_V : OpenSubmodule K V := ⟨⨅ p ∈ hIf.toFinset, (ofDual p.2).1, by
      simpa only [Submodule.coe_iInf] using isOpen_biInter_finset fun p _ ↦ (ofDual p.2).2⟩
    refine ⟨U_V, trivial, fun x hx ↦ hst (hI x.toCompleteTensorProduct fun p hp ↦ ?_)⟩
    have hmap := CompleteTensorProduct.proj_map (U₁ := ofDual p.1) (U'₁ := ofDual p.2)
      (U₂ := openBotL K L) (U'₂ := U_V) bot_le (iInf₂_le p (hIf.mem_toFinset.mpr hp))
      x.toCompleteTensorProduct
    rwa [show CompleteTensorProduct.proj (openBotL K L) U_V x.toCompleteTensorProduct = 0 from hx,
      map_zero, eq_comm] at hmap
  · let _ : DiscreteTopology ((tensorProjectiveSystem K L V).obj
      (toDual (openBotL K L), toDual U_V)) := ⟨rfl⟩
    exact Filter.mem_of_superset (((isOpen_discrete _).preimage
      (proj (openBotL K L) U_V).continuous).mem_nhds (kerProjL U_V).zero_mem) hsub
instance instIsLinearTopologyL : IsLinearTopology L (IndLC K L V) := by
  exact IsLinearTopology.mk_of_hasBasis' L hasBasis_nhds_zero_kerProjL fun U r _ ↦ U.smul_mem r
instance instContinuousSMulL : ContinuousSMul L (IndLC K L V) := continuousSMul_of_isLinearTopology

private theorem eq_of_agree_on_tmk [IsTopologicalAddGroup V] {W : Type*} [AddCommGroup W]
    [TopologicalSpace W] [T2Space W] {f g : IndLC K L V →+ W} (hf : Continuous f)
    (hg : Continuous g) (htmk : ∀ (l : L) (v : V), f (tmk l v) = g (tmk l v))
    (x : IndLC K L V) : f x = g x := congrFun (Continuous.ext_on
  CompleteTensorProduct.denseRange_fromTensorProduct (hf.comp homeomorph.symm.continuous)
  (hg.comp homeomorph.symm.continuous) <| by
    rintro _ ⟨y, rfl⟩; induction y using TensorProduct.inductionOn with
    | tmul l v => exact htmk l v
    | add _ _ ha hb =>
        have hadd (a b : _) : of (a + b) = (of a + of b : IndLC K L V) := rfl
        simp only [Function.comp_apply, _root_.map_add, homeomorph_symm_apply] at ha hb ⊢
        rw [hadd, _root_.map_add, _root_.map_add, ha, hb]) x.toCompleteTensorProduct
private theorem continuous_smul_of_tmk [IsTopologicalAddGroup V] {W : Type*} [AddCommGroup W]
    [Module L W] [TopologicalSpace W] [T2Space W] [ContinuousConstSMul L W]
    (f : IndLC K L V →+ W) (hf : Continuous f)
    (htmk : ∀ (l l' : L) (v : V), f (tmk (l * l') v) = l • f (tmk l' v))
    (l : L) (x : IndLC K L V) : f (l • x) = l • f x :=
  eq_of_agree_on_tmk (f := ⟨⟨fun y ↦ f (l • y), by simp⟩, fun _ _ ↦ by simp [smul_add]⟩)
    (g := ⟨⟨fun y ↦ l • f y, by simp⟩, fun _ _ ↦ by simp [smul_add]⟩)
    (hf.comp (continuous_const_smul l)) ((continuous_const_smul l).comp hf)
    (fun l' v ↦ by dsimp; rw [smul_tmk]; exact htmk l l' v) x
private theorem clm_ext_tmk [IsTopologicalAddGroup V] {W : Type*} [AddCommGroup W] [Module L W]
    [TopologicalSpace W] [T2Space W] {f g : IndLC K L V →L[L] W}
    (htmk : ∀ (l : L) (v : V), f (tmk l v) = g (tmk l v)) : f = g :=
  ContinuousLinearMap.ext fun x ↦ eq_of_agree_on_tmk (f := f.toLinearMap.toAddMonoidHom)
    (g := g.toLinearMap.toAddMonoidHom) f.continuous g.continuous htmk x

/-- Scalar multiplication on `IndLC K L V` agrees with `CompleteTensorProduct.map (mulLeftL K L l)
id`. -/
theorem smul_eq_map [FiniteDimensional K L] [IsLinearlyCompact K V] (l : L) (x : IndLC K L V) :
    l • x = have : IsLinearlyCompact K L :=
        isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
      of (CompleteTensorProduct.map (mulLeftL K L l) (ContinuousLinearMap.id K V)
        x.toCompleteTensorProduct) := by
  have : IsLinearlyCompact K L := isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr ‹_›
  let φ := CompleteTensorProduct.map (mulLeftL K L l) (ContinuousLinearMap.id K V)
  exact eq_of_agree_on_tmk (f := ⟨⟨(l • ·), smul_zero _⟩, fun _ _ ↦ smul_add _ _ _⟩)
    (g := addEquiv.symm.toAddMonoidHom.comp (φ.toAddMonoidHom.comp addEquiv.toAddMonoidHom))
    (continuous_const_smul l)
    (homeomorph.symm.continuous.comp (φ.continuous.comp homeomorph.continuous))
    (fun l' v ↦ by simp [smul_tmk, φ]; rfl) x

/-- Given a finite `K`-basis `b` of `L`, `CompleteTensorProduct K L V ≃L[K] (ι → V)`. -/
noncomputable def basisPiEquiv [IsLinearlyCompact K V] {ι : Type*} (b : Module.Basis ι K L)
    [Fintype ι] : CompleteTensorProduct K L V ≃L[K] (ι → V) := by
  let _tK : TopologicalSpace K := ⊥; let _dK : DiscreteTopology K := ⟨rfl⟩
  have : IsLinearlyCompact K L :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr (Module.Finite.of_basis b)
  have : IsLinearlyCompact K (ι → V) := IsLinearlyCompact.pi
  have : ContinuousSMul K V := continuousSMul_of_isLinearTopology
  let β : ContinuousBilinearMap K L V (ι → V) :=
    ⟨{ toFun := fun l ↦ ⟨⟨fun v i ↦ b.coord i l • v, fun _ _ ↦ funext fun _ ↦ smul_add _ _ _⟩,
         fun _ _ ↦ funext fun _ ↦ smul_comm _ _ _⟩,
       map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [add_smul],
       map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_smul] },
     continuous_pi fun _ ↦ (continuous_of_discreteTopology.comp continuous_fst).smul continuous_snd⟩
  let toFun := CompleteTensorProduct.lift β
  let invFun : (ι → V) →L[K] CompleteTensorProduct K L V :=
    ⟨{ toFun := fun w ↦ ∑ i, CompleteTensorProduct.tmk (b i) (w i), map_add' := fun _ _ ↦ by
         simp_rw [Pi.add_apply, CompleteTensorProduct.tmk.map_add_right, Finset.sum_add_distrib],
       map_smul' := fun _ _ ↦ by dsimp only [RingHom.id_apply]; simp_rw [Pi.smul_apply,
         CompleteTensorProduct.tmk.map_smul_right, Finset.smul_sum] },
     continuous_finsetSum Finset.univ fun i _ ↦
       CompleteTensorProduct.tmk.cont.comp (continuous_const.prodMk (continuous_apply i))⟩
  have hleft : ∀ x, invFun (toFun x) = x := DFunLike.congr_fun <|
    (CompleteTensorProduct.lift_unique CompleteTensorProduct.tmk (invFun.comp toFun) <|
      ContinuousBilinearMap.ext fun l v ↦ by
        dsimp [toFun, invFun, β]; rw [CompleteTensorProduct.lift_tmk]
        let φ := (CompleteTensorProduct.tmk (K := K) (V := L) (W := V)).toLinearMap.flip v
        change ∑ i, CompleteTensorProduct.tmk (b i) (b.coord i l • v) = φ l
        simp_rw [CompleteTensorProduct.tmk.map_smul_right,
          ← CompleteTensorProduct.tmk.map_smul_left]
        change ∑ i, φ (b.coord i l • b i) = φ l
        rw [← map_sum]; simp_rw [b.coord_apply]; rw [b.sum_repr l]).trans
      (CompleteTensorProduct.lift_unique CompleteTensorProduct.tmk
        (ContinuousLinearMap.id K _) (ContinuousBilinearMap.ext fun _ _ ↦ rfl)).symm
  have hright : ∀ w, toFun (invFun w) = w := fun w ↦ by
    ext j; dsimp [toFun, invFun, β]; rw [map_sum]
    simp [CompleteTensorProduct.lift_tmk, b.coord_apply, b.repr_self]
  exact ⟨⟨toFun.toLinearMap, invFun, hleft, hright⟩, toFun.continuous, invFun.continuous⟩
@[simp] theorem basisPiEquiv_tmk [IsLinearlyCompact K V] {ι : Type*} (b : Module.Basis ι K L)
    [Fintype ι] (l : L) (v : V) :
    basisPiEquiv b (CompleteTensorProduct.tmk l v) = fun i ↦ b.coord i l • v := by
  let _tK : TopologicalSpace K := ⊥; let _dK : DiscreteTopology K := ⟨rfl⟩
  have : IsLinearlyCompact K L :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr (Module.Finite.of_basis b)
  have : IsLinearlyCompact K (ι → V) := IsLinearlyCompact.pi
  exact CompleteTensorProduct.lift_tmk _ l v
@[simp] theorem basisPiEquiv_symm_apply [IsLinearlyCompact K V] {ι : Type*}
    (b : Module.Basis ι K L) [Fintype ι] (w : ι → V) :
    (basisPiEquiv b).symm w = ∑ i : ι, CompleteTensorProduct.tmk (b i) (w i) := by rfl

/-- Canonical `L`-linear map from the algebraic tensor product `L ⊗[K] V` to `IndLC K L V`. -/
noncomputable def fromTensorL [IsTopologicalAddGroup V] : (L ⊗[K] V) →ₗ[L] IndLC K L V where
  toFun x := of (CompleteTensorProduct.fromTensorProduct x)
  map_add' x y := ext (_root_.map_add CompleteTensorProduct.fromTensorProduct x y)
  map_smul' l x := by
    induction x using TensorProduct.inductionOn with
    | tmul l' v => dsimp; rw [TensorProduct.smul_tmul', smul_eq_mul]; exact (smul_tmk l l' v).symm
    | add _ _ ha hb =>
        have hadd (a b : _) : of (a + b) = (of a + of b : IndLC K L V) := rfl
        dsimp at ha hb ⊢; rw [smul_add, _root_.map_add CompleteTensorProduct.fromTensorProduct,
          _root_.map_add CompleteTensorProduct.fromTensorProduct, hadd, hadd, ha, hb, smul_add]
@[simp] theorem fromTensorL_tmul [IsTopologicalAddGroup V] (l : L) (v : V) :
    fromTensorL (l ⊗ₜ[K] v) = (tmk l v : IndLC K L V) := by rfl
@[simp] theorem toCompleteTensorProduct_fromTensorL [IsTopologicalAddGroup V] (x : L ⊗[K] V) :
    (fromTensorL x : IndLC K L V).toCompleteTensorProduct =
      CompleteTensorProduct.fromTensorProduct x := by rfl

/-- Algebraic `L`-linear isomorphism `(L ⊗[K] V) ≃ₗ[L] IndLC K L V`. -/
noncomputable def fromTensorEquiv [FiniteDimensional K L] [IsLinearlyCompact K V] :
    (L ⊗[K] V) ≃ₗ[L] IndLC K L V := by
  let b := Module.finBasis K L
  let g (x : IndLC K L V) : L ⊗[K] V := ∑ i, b i ⊗ₜ[K] basisPiEquiv b x.toCompleteTensorProduct i
  refine LinearEquiv.ofBijective fromTensorL ⟨Function.LeftInverse.injective (g := g) ?_,
    Function.RightInverse.surjective (g := g) ?_⟩
  · intro x; induction x using TensorProduct.inductionOn with
    | tmul l v =>
        simp only [g, fromTensorL_tmul, toCompleteTensorProduct_tmk, basisPiEquiv_tmk]
        simp_rw [← TensorProduct.smul_tmul (R := K), ← TensorProduct.sum_tmul, b.coord_apply,
          b.sum_repr l]
    | add _ _ ha hb =>
        simp only [g, _root_.map_add, toCompleteTensorProduct_add, Pi.add_apply,
          TensorProduct.tmul_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  · intro y; apply ext; change CompleteTensorProduct.fromTensorProduct (∑ i, b i ⊗ₜ[K] _) = _
    rw [map_sum]; simp_rw [CompleteTensorProduct.fromTensorProduct_tmul, ← basisPiEquiv_symm_apply]
    exact (basisPiEquiv b).symm_apply_apply y.toCompleteTensorProduct
@[simp] theorem fromTensorEquiv_apply [FiniteDimensional K L] [IsLinearlyCompact K V]
    (x : L ⊗[K] V) : fromTensorEquiv x = (fromTensorL x : IndLC K L V) := by rfl
theorem fromTensorEquiv_tmul [FiniteDimensional K L] [IsLinearlyCompact K V]
    (l : L) (v : V) : fromTensorEquiv (l ⊗ₜ[K] v) = (tmk l v : IndLC K L V) := by rfl
@[simp] theorem fromTensorEquiv_symm_tmk [FiniteDimensional K L] [IsLinearlyCompact K V]
    (l : L) (v : V) : (fromTensorEquiv (K := K) (L := L) (V := V)).symm (tmk l v) = l ⊗ₜ[K] v :=
  fromTensorEquiv.symm_apply_apply (l ⊗ₜ[K] v)
end ModuleL
end IndLC

/-! ### Proposition 3.1(1): Projective Kernel Topology on `L ⊗[K] V` -/

private noncomputable def tensorProjMap {K : Type v} (L : Type w) {V : Type u} {I : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [Preorder I] (S : ProjectiveSystem K I) (e : V ≃L[K] S.InvLim) (i : I) :
    (L ⊗[K] V) →ₗ[L] (L ⊗[K] S.obj i) :=
  AlgebraTensorModule.map (R := K) (A := L) (LinearMap.id : L →ₗ[L] L)
    ((S.proj i).toLinearMap.comp e.toLinearMap)

@[instance_reducible]
private noncomputable def tensorProjFilterBasis {K : Type v} {L : Type w} {V : Type u} {I : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [Preorder I] [Nonempty I] (S : ProjectiveSystem K I)
    (hdir : ∀ i₁ i₂ : I, ∃ i₃ : I, i₁ ≤ i₃ ∧ i₂ ≤ i₃) (e : V ≃L[K] S.InvLim) :
    AddGroupFilterBasis (L ⊗[K] V) :=
  have hmono {i j : I} (h : i ≤ j) : LinearMap.ker (tensorProjMap L S e j) ≤
      LinearMap.ker (tensorProjMap L S e i) := fun x hx ↦ by
    have hcomp : tensorProjMap L S e i = (AlgebraTensorModule.map (R := K) (A := L)
        (LinearMap.id : L →ₗ[L] L) (S.map h).toLinearMap).comp (tensorProjMap L S e j) :=
      AlgebraTensorModule.ext fun _ v ↦ by simp [tensorProjMap, S.map_proj h (e v)]
    rw [LinearMap.mem_ker] at hx ⊢; rw [hcomp, LinearMap.comp_apply, hx, map_zero]
  addGroupFilterBasisOfComm
    { s | ∃ i : I, (LinearMap.ker (tensorProjMap L S e i) : Set (L ⊗[K] V)) = s }
    ⟨_, Classical.arbitrary I, rfl⟩ (fun _ _ ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ ↦ let ⟨i₃, hi₁, hi₂⟩ := hdir i₁ i₂
      ⟨_, ⟨i₃, rfl⟩, h₁ ▸ h₂ ▸ Set.subset_inter (hmono hi₁) (hmono hi₂)⟩)
    (fun _ ⟨_, h⟩ ↦ h ▸ Submodule.zero_mem _) (fun _ ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, h ▸ fun _ ⟨_, ha, _,
      hb, heq⟩ ↦ heq ▸ Submodule.add_mem _ ha hb⟩)
    (fun _ ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, h ▸ fun _ hx ↦ Submodule.neg_mem _ hx⟩)

/-- The projective kernel topology on `L ⊗[K] V` associated to a directed projective system
`S : ProjectiveSystem K I` and isomorphism `e : V ≃L[K] S.InvLim` (Proposition 3.1(1)). -/
@[instance_reducible]
noncomputable def tensorProjTopology {K : Type v} {L : Type w} {V : Type u} {I : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [Preorder I] [Nonempty I] (S : ProjectiveSystem K I)
    (hdir : ∀ i₁ i₂ : I, ∃ i₃ : I, i₁ ≤ i₃ ∧ i₂ ≤ i₃) (e : V ≃L[K] S.InvLim) :
    TopologicalSpace (L ⊗[K] V) := (tensorProjFilterBasis S hdir e).topology

namespace IndLC

/-- Proposition 3.1(1): for a directed projective system `S` of discrete `K`-spaces with
`e : V ≃L[K] S.InvLim`, `L ⊗[K] V` with `tensorProjTopology S hdir e` is topologically `L`-linearly
isomorphic to `IndLC K L V`. -/
noncomputable def projSystemEquiv {K : Type v} {L : Type w} {V : Type u} {I : Type*}
    [Field K] [Field L] [Algebra K L] [TopologicalSpace L] [DiscreteTopology L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLinearlyCompact K V] [Preorder I] [Nonempty I] (S : ProjectiveSystem K I)
    (hdir : ∀ i₁ i₂ : I, ∃ i₃ : I, i₁ ≤ i₃ ∧ i₂ ≤ i₃) [∀ i, DiscreteTopology (S.obj i)]
    (e : V ≃L[K] S.InvLim) :
    @ContinuousLinearEquiv L L _ _ (RingHom.id L) (RingHom.id L) _ _
      (L ⊗[K] V) (tensorProjTopology S hdir e) _ (IndLC K L V) inferInstance _ _ _ := by
  let B := tensorProjFilterBasis (L := L) S hdir e
  let _tT := B.topology; let _grpT := B.isTopologicalAddGroup
  let eF := fromTensorEquiv (K := K) (L := L) (V := V)
  have hcont_to : Continuous eF := continuous_of_continuousAt_zero eF.toAddMonoidHom <| by
    rw [ContinuousAt, map_zero, B.nhds_zero_hasBasis.tendsto_iff hasBasis_nhds_zero_kerProjL]
    intro U_V _
    rcases mem_nhds_zero_invLim S ((e.toHomeomorph.isOpenMap _ U_V.2).mem_nhds
      ⟨0, U_V.1.zero_mem, map_zero e⟩) with ⟨J, hJfin, hJ⟩; classical
    have : IsDirectedOrder I := ⟨hdir⟩; rcases hJfin.toFinset.exists_le with ⟨i₀, hi₀⟩
    let f : V →ₗ[K] S.obj i₀ := (S.proj i₀).toLinearMap.comp e.toLinearMap
    have hker : LinearMap.ker f ≤ U_V.1 := fun v hv ↦ by
      rcases hJ (e v) fun j hj ↦ by rw [← S.map_proj (hi₀ j (hJfin.mem_toFinset.mpr hj)) (e v),
        show S.proj i₀ (e v) = 0 from hv, map_zero] with ⟨u, hu, heu⟩
      exact e.injective heu ▸ hu
    rcases Submodule.exists_isCompl (LinearMap.range f) with ⟨C, hC⟩
    let q : S.obj i₀ →ₗ[K] (V ⧸ U_V.1) := (((LinearMap.ker f).liftQ U_V.1.mkQ (by
      rw [Submodule.ker_mkQ]; exact hker)).comp f.quotKerEquivRange.symm.toLinearMap).comp
        ((LinearMap.range f).projectionOnto C hC)
    have hqf : q.comp f = U_V.1.mkQ := LinearMap.ext fun v ↦ by
      dsimp [q]; rw [Submodule.projectionOnto_apply_of_mem_left hC (LinearMap.mem_range_self f v)]
      exact congrArg _ (f.quotKerEquivRange.symm_apply_apply ((LinearMap.ker f).mkQ v))
    refine ⟨(LinearMap.ker (tensorProjMap L S e i₀) : Set (L ⊗[K] V)), ⟨i₀, rfl⟩, fun x hx ↦ ?_⟩
    change proj (openBotL K L) U_V (eF x) = 0
    rw [proj_apply, show eF x = fromTensorL x from rfl, toCompleteTensorProduct_fromTensorL,
      CompleteTensorProduct.proj_fromTensorProduct, show TensorProduct.map (openBotL K L).1.mkQ
        U_V.1.mkQ = (TensorProduct.map (openBotL K L).1.mkQ q).comp ((tensorProjMap L S e
          i₀).restrictScalars K) from TensorProduct.ext' fun _ v ↦ by
            change _ ⊗ₜ[K] U_V.1.mkQ v = _ ⊗ₜ[K] q (f v); rw [← hqf]; rfl,
      LinearMap.comp_apply, show (tensorProjMap L S e i₀).restrictScalars K x = 0 from hx,
      map_zero]; rfl
  have hcont_inv : Continuous eF.symm := continuous_of_continuousAt_zero _ <| by
    rw [ContinuousAt, map_zero, hasBasis_nhds_zero_kerProjL.tendsto_iff B.nhds_zero_hasBasis]
    rintro _ ⟨i, rfl⟩; let f : V →ₗ[K] S.obj i := (S.proj i).toLinearMap.comp e.toLinearMap
    let U_V : OpenSubmodule K V := ⟨LinearMap.ker f,
      (isOpen_discrete _).preimage ((S.proj i).comp e.toContinuousLinearMap).continuous⟩
    refine ⟨U_V, trivial, fun y hy ↦ ?_⟩
    have hpx : TensorProduct.map (openBotL K L).1.mkQ U_V.1.mkQ (eF.symm y) = 0 := by
      rw [← CompleteTensorProduct.proj_fromTensorProduct (openBotL K L) U_V]
      change proj (openBotL K L) U_V (eF (eF.symm y)) = 0; rw [eF.apply_symm_apply]; exact hy
    change ((tensorProjMap L S e i).restrictScalars K) (eF.symm y) = 0
    rw [show (tensorProjMap L S e i).restrictScalars K = (TensorProduct.map
        (Submodule.quotEquivOfEqBot _ rfl).toLinearMap ((LinearMap.range f).subtype.comp
          f.quotKerEquivRange.toLinearMap)).comp (TensorProduct.map (openBotL K L).1.mkQ
            U_V.1.mkQ) from TensorProduct.ext' fun _ _ ↦ rfl,
      LinearMap.comp_apply, hpx, map_zero]
  exact ⟨eF, hcont_to, hcont_inv⟩

/-- Instantiation of `IndLC.projSystemEquiv` for `canonicalSystem K V` (Proposition 3.1(1)). -/
noncomputable def canonicalTensorEquiv (K : Type v) (L : Type w) (V : Type u) [Field K] [Field L]
    [Algebra K L] [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] :
    @ContinuousLinearEquiv L L _ _ (RingHom.id L) (RingHom.id L) _ _ (L ⊗[K] V)
      (let _ : Nonempty (OpenSubmodule K V)ᵒᵈ := ⟨toDual ⟨⊤, isOpen_univ⟩⟩;
        tensorProjTopology (canonicalSystem K V) (fun U₁ U₂ ↦ ⟨toDual ⟨(ofDual U₁).1 ⊓
          (ofDual U₂).1, (ofDual U₁).2.inter (ofDual U₂).2⟩, show _ ≤ (ofDual U₁).1 from
            inf_le_left, show _ ≤ (ofDual U₂).1 from inf_le_right⟩) (canonicalSystemEquiv K V))
      _ (IndLC K L V) inferInstance _ _ _ :=
  let _ : Nonempty (OpenSubmodule K V)ᵒᵈ := ⟨toDual ⟨⊤, isOpen_univ⟩⟩
  let _ : ∀ U : (OpenSubmodule K V)ᵒᵈ, DiscreteTopology ((canonicalSystem K V).obj U) :=
    fun U ↦ discreteTopology_quotient_of_isOpen (ofDual U).2
  projSystemEquiv (canonicalSystem K V) _ (canonicalSystemEquiv K V)

/-! ### Proposition 3.1(2): Product Realization and Linear Compactness over `L` -/
section Prop31Part2
variable {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
  [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
private noncomputable def piEquivOfPiK [TopologicalSpace K] [DiscreteTopology K] {J : Type*}
    (e : V ≃L[K] (J → K)) : IndLC K L V ≃L[K] (J → L) :=
  let b := Module.finBasis K L
  let e₃ : (Fin (Module.finrank K L) → J → K) ≃L[K] (J → Fin (Module.finrank K L) → K) :=
    ⟨{ toFun := fun f j i ↦ f i j, invFun := fun g i j ↦ g j i, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
     continuous_pi fun j ↦ continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i),
     continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)⟩
  (((continuousLinearEquivK.trans (basisPiEquiv b)).trans (.piCongrRight fun _ ↦ e)).trans
    e₃).trans (.piCongrRight fun _ ↦
      ⟨b.equivFun.symm, continuous_of_discreteTopology, continuous_of_discreteTopology⟩)
private lemma piEquivOfPiK_tmk [TopologicalSpace K] [DiscreteTopology K] {J : Type*}
    (e : V ≃L[K] (J → K)) (l : L) (v : V) : piEquivOfPiK e (tmk l v) = fun j ↦ e v j • l := by
  let b := Module.finBasis K L; ext j
  change b.equivFun.symm (fun i ↦ e (basisPiEquiv b (tmk l v).toCompleteTensorProduct i) j) = _
  rw [toCompleteTensorProduct_tmk, basisPiEquiv_tmk, b.equivFun_symm_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm _ (e v j), mul_smul,
    ← Finset.smul_sum, b.coord_apply, b.sum_repr l]

/-- Proposition 3.1(2) for an explicit product representation `e : V ≃L[K] (J → K)`:
`IndLC K L V` is topologically `L`-linearly isomorphic to `J → L`. -/
noncomputable def piEquivOfPi [TopologicalSpace K] [DiscreteTopology K] {J : Type*}
    (e : V ≃L[K] (J → K)) : IndLC K L V ≃L[L] (J → L) :=
  let eK := piEquivOfPiK e
  ⟨{ toFun := eK, invFun := eK.symm, left_inv := eK.symm_apply_apply,
     right_inv := eK.apply_symm_apply, map_add' := eK.map_add,
     map_smul' := continuous_smul_of_tmk eK.toLinearMap.toAddMonoidHom eK.continuous
       fun _ _ _ ↦ by
         change piEquivOfPiK e (tmk _ _) = _ • piEquivOfPiK e (tmk _ _)
         rw [piEquivOfPiK_tmk, piEquivOfPiK_tmk]; ext _; simp [Algebra.smul_def, mul_left_comm] },
   eK.continuous, eK.symm.continuous⟩
@[simp] theorem piEquivOfPi_tmk [TopologicalSpace K] [DiscreteTopology K] {J : Type*}
    (e : V ≃L[K] (J → K)) (l : L) (v : V) :
    piEquivOfPi e (tmk l v) = fun j ↦ e v j • l := piEquivOfPiK_tmk e l v
end Prop31Part2

/-- Proposition 3.1(2): `IndLC K L V` is topologically `L`-linearly isomorphic to `J → L` for
some index type `J`. -/
theorem piEquiv (K : Type v) (L : Type w) (V : Type u) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] :
    ∃ J : Type (max u v), Nonempty (IndLC K L V ≃L[L] (J → L)) := by
  let _tK : TopologicalSpace K := ⊥; let _dK : DiscreteTopology K := ⟨rfl⟩
  rcases IsLinearlyCompact.exists_continuousLinearEquiv_pi (K := K) V with ⟨J, e, -⟩
  exact ⟨J, ⟨piEquivOfPi e⟩⟩

/-- For linearly compact `V` and finite `K ≤ L`, `IndLC K L V` is linearly compact over `L`
(Proposition 3.1). -/
instance isLinearlyCompact {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] :
    IsLinearlyCompact L (IndLC K L V) := by
  rcases piEquiv K L V with ⟨J, ⟨e⟩⟩; exact @IsLinearlyCompact.of_continuousLinearEquiv
    L (J → L) _ _ _ _ (IndLC K L V) _ _ _ IsLinearlyCompact.pi_field e.symm

/-! ### Functoriality, Product Preservation, and Universal Property -/
section MapAndEquiv
variable {K : Type v} [Field K]

/-- Functoriality of `IndLC`: `φ : V →L[K] W` induces `IndLC K L V →L[L] IndLC K L W`. -/
noncomputable def map (L : Type w) {V W : Type*} [Field L] [Algebra K L] [TopologicalSpace L]
    [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLinearlyCompact K V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [IsLinearlyCompact K W] (φ : V →L[K] W) : IndLC K L V →L[L] IndLC K L W :=
  have : IsLinearlyCompact K L := isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr ‹_›
  let fK : IndLC K L V →L[K] IndLC K L W :=
    (continuousLinearEquivK.symm.toContinuousLinearMap.comp
      (CompleteTensorProduct.map (.id K L) φ)).comp continuousLinearEquivK.toContinuousLinearMap
  ⟨{ toFun := fK, map_add' := fK.map_add, map_smul' := continuous_smul_of_tmk
      fK.toLinearMap.toAddMonoidHom fK.continuous fun _ _ _ ↦ by simp [fK]; rfl }, fK.continuous⟩

section MapLemmas
variable {L : Type w} [Field L] [Algebra K L] [TopologicalSpace L] [DiscreteTopology L]
  [FiniteDimensional K L] {V W Z : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [IsLinearlyCompact K V] [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
  [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] [IsLinearlyCompact K Z]
@[simp] theorem map_tmk (φ : V →L[K] W) (l : L) (v : V) :
    IndLC.map L φ (tmk l v) = tmk l (φ v) := ext <| by
  have : IsLinearlyCompact K L := isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr ‹_›
  change CompleteTensorProduct.map (.id K L) φ (CompleteTensorProduct.tmk l v) = _; simp
@[simp] theorem map_zero : IndLC.map L (0 : V →L[K] W) = 0 :=
  clm_ext_tmk fun l _ ↦ ext <| by simp [CompleteTensorProduct.tmk.map_zero_right l]
@[simp] theorem map_add (φ ψ : V →L[K] W) : IndLC.map L (φ + ψ) = IndLC.map L φ + IndLC.map L ψ :=
  clm_ext_tmk fun l _ ↦ ext <| by simp [CompleteTensorProduct.tmk.map_add_right l]
@[simp] theorem map_smul [ContinuousConstSMul K W] (c : K) (φ : V →L[K] W) :
    IndLC.map L (c • φ) = algebraMap K L c • IndLC.map L φ := clm_ext_tmk fun l v ↦ ext <| by
  simp [algebraMap_smul, CompleteTensorProduct.tmk.map_smul_right c l (φ v)]
@[simp] theorem map_id : IndLC.map L (ContinuousLinearMap.id K V) = .id L (IndLC K L V) :=
  clm_ext_tmk fun _ _ ↦ by simp
@[simp] theorem map_comp (ψ : W →L[K] Z) (φ : V →L[K] W) :
    IndLC.map L (ψ.comp φ) = (IndLC.map L ψ).comp (IndLC.map L φ) := clm_ext_tmk fun _ _ ↦ by simp
@[simp] theorem map_pow (φ : V →L[K] V) (n : ℕ) : IndLC.map L (φ ^ n) = (IndLC.map L φ) ^ n := by
  induction n with | zero => exact map_id | succ n ih =>
    rw [pow_succ, pow_succ]; exact (map_comp _ _).trans (by rw [ih]; rfl)
end MapLemmas

/-- Functoriality on topological `K`-linear equivalences: `e : V ≃L[K] W` induces
`IndLC K L V ≃L[L] IndLC K L W`. -/
noncomputable def equivOfEquiv (L : Type w) {V W : Type*} [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsLinearlyCompact K V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [IsLinearlyCompact K W] (e : V ≃L[K] W) : IndLC K L V ≃L[L] IndLC K L W :=
  ContinuousLinearEquiv.equivOfInverse (IndLC.map L e.toContinuousLinearMap)
    (IndLC.map L e.symm.toContinuousLinearMap)
    (fun x ↦ by rw [← ContinuousLinearMap.comp_apply, ← map_comp]; simp)
    (fun x ↦ by rw [← ContinuousLinearMap.comp_apply, ← map_comp]; simp)
section EquivLemmas
variable {L : Type w} [Field L] [Algebra K L] [TopologicalSpace L] [DiscreteTopology L]
  [FiniteDimensional K L] {V W : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [IsLinearlyCompact K V] [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
@[simp] theorem equivOfEquiv_tmk (e : V ≃L[K] W) (l : L) (v : V) :
    equivOfEquiv L e (tmk l v) = tmk l (e v) := map_tmk e.toContinuousLinearMap l v
@[simp] theorem equivOfEquiv_symm (e : V ≃L[K] W) :
    (equivOfEquiv L e).symm = equivOfEquiv L e.symm := by rfl
end EquivLemmas
end MapAndEquiv

/-- Preservation of binary products: `IndLC K L (V × W) ≃L[L] (IndLC K L V × IndLC K L W)`. -/
noncomputable def prodEquiv (K : Type v) (L : Type w) (V W : Type*) [Field K] [Field L]
    [Algebra K L] [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W] :
    IndLC K L (V × W) ≃L[L] (IndLC K L V × IndLC K L W) := by
  have : IsLinearlyCompact K (V × W) := IsLinearlyCompact.prod
  let toFun := (IndLC.map L (.fst K V W)).prod (IndLC.map L (.snd K V W))
  let invFun := (IndLC.map L (.inl K V W)).comp (.fst L _ _) +
    (IndLC.map L (.inr K V W)).comp (.snd L _ _)
  have hleft : ∀ x, invFun (toFun x) = x := eq_of_agree_on_tmk
    (f := (invFun.comp toFun).toLinearMap.toAddMonoidHom) (g := AddMonoidHom.id _)
    (invFun.continuous.comp toFun.continuous) continuous_id fun l p ↦ ext <| by
      simp [toFun, invFun, ← CompleteTensorProduct.tmk.map_add_right]
  have hright : ∀ p, toFun (invFun p) = p := fun ⟨x, y⟩ ↦ by refine Prod.ext ?_ ?_ <;> (
    dsimp [toFun, invFun]; simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.map_add]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← map_comp, ← map_comp]; simp)
  exact ContinuousLinearEquiv.equivOfInverse toFun invFun hleft hright

section ProdAndUniversal
variable {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
  [DiscreteTopology L] [FiniteDimensional K L] {V W : Type*} [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [IsLinearlyCompact K V]
section ProdLemmas
variable [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
@[simp] theorem prodEquiv_tmk (l : L) (v : V) (w : W) :
    prodEquiv K L V W (tmk l (v, w)) = (tmk l v, tmk l w) := by
  have : IsLinearlyCompact K (V × W) := IsLinearlyCompact.prod
  exact Prod.ext (map_tmk (.fst K V W) l (v, w)) (map_tmk (.snd K V W) l (v, w))
@[simp] theorem prodEquiv_symm_tmk (l l' : L) (v : V) (w : W) :
    (prodEquiv K L V W).symm (tmk l v, tmk l' w) = tmk l (v, 0) + tmk l' (0, w) := by
  have : IsLinearlyCompact K (V × W) := IsLinearlyCompact.prod
  exact congrArg₂ (· + ·) (map_tmk (.inl K V W) l v) (map_tmk (.inr K V W) l' w)
end ProdLemmas

section Lift
variable [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W] [TopologicalSpace W]
  [IsLinearlyCompact L W]
private noncomputable def liftK (f : V →L[K] W) : IndLC K L V →L[K] W :=
  have : ContinuousConstSMul L W := continuousConstSMul_of_isLinearTopology
  let b := Module.finBasis K L
  let sumL : (Fin (Module.finrank K L) → V) →L[K] W :=
    ⟨{ toFun := fun w ↦ ∑ i, b i • f (w i), map_add' := fun _ _ ↦ by
         simp_rw [Pi.add_apply, _root_.map_add, smul_add, Finset.sum_add_distrib],
       map_smul' := fun c w ↦ by
         rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
           rw [Pi.smul_apply, f.map_smul, ← algebraMap_smul L c (f (w i)), smul_smul,
             mul_comm (b i), ← smul_smul, algebraMap_smul] },
     continuous_finsetSum Finset.univ fun i _ ↦
       (continuous_const_smul (b i)).comp (f.continuous.comp (continuous_apply i))⟩
  sumL.comp ((basisPiEquiv b).toContinuousLinearMap.comp
    continuousLinearEquivK.toContinuousLinearMap)
private theorem liftK_tmk (f : V →L[K] W) (l : L) (v : V) : liftK f (tmk l v) = l • f v := by
  let b := Module.finBasis K L
  change ∑ i, b i • f (basisPiEquiv b (tmk l v).toCompleteTensorProduct i) = l • f v
  rw [toCompleteTensorProduct_tmk, basisPiEquiv_tmk]; simp_rw [f.map_smul,
    ← algebraMap_smul L (b.coord _ l), smul_smul, mul_comm, ← smul_smul, algebraMap_smul,
    ← smul_assoc, ← Finset.sum_smul, b.coord_apply, b.sum_repr]

/-- Universal property of `IndLC`: every `f : V →L[K] W` into a linearly compact `L`-space `W`
factors through `tmk 1 : V →L[K] IndLC K L V` via `IndLC.lift f : IndLC K L V →L[L] W`. -/
noncomputable def lift (f : V →L[K] W) : IndLC K L V →L[L] W :=
  have : ContinuousConstSMul L W := continuousConstSMul_of_isLinearTopology
  ⟨{ toFun := liftK f, map_add' := (liftK f).map_add, map_smul' := continuous_smul_of_tmk
      (liftK f).toLinearMap.toAddMonoidHom (liftK f).continuous
      fun _ _ _ ↦ by dsimp; rw [liftK_tmk, liftK_tmk, smul_smul] }, (liftK f).continuous⟩
@[simp] theorem lift_tmk (f : V →L[K] W) (l : L) (v : V) : IndLC.lift f (tmk l v) = l • f v :=
  liftK_tmk f l v
theorem lift_tmk_one (f : V →L[K] W) (v : V) : IndLC.lift f (tmk (1 : L) v) = f v := by simp
theorem lift_unique (f : V →L[K] W) (g : IndLC K L V →L[L] W)
    (hg : ∀ v : V, g (tmk (1 : L) v) = f v) : g = IndLC.lift f := clm_ext_tmk fun l v ↦ by
  rw [← mul_one l, ← smul_tmk, g.map_smul, hg v, ← lift_tmk, smul_tmk, mul_one]
end Lift
end ProdAndUniversal
end IndLC
end Papers.arxiv_1809_02144
