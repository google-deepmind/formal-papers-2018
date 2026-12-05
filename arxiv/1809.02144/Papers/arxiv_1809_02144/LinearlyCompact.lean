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

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import Mathlib.Order.Zorn
import Mathlib.Topology.ClusterPt

/-!
# Linearly Compact and Locally Linearly Compact Vector Spaces

This module formalizes linearly compact and locally linearly compact vector spaces over a
(discrete) field `K` in Lean with standard axioms, developing the basic topological and algebraic
infrastructure together with properties `(P1)`–`(P6)`. Properties `(P7)`–`(P11)` and the
open-subspace direct-sum splitting are proved in `Papers.arxiv-1809.02144.LinearlyCompactDuality`.

## Main declarations

* `Papers.arxiv_1809_02144.continuousConstSMul_of_isLinearTopology`,
  `Papers.arxiv_1809_02144.continuousSMul_of_isLinearTopology`: continuity of scalar
  multiplication on linearly topologized topological additive groups over a discrete field.
* `Papers.arxiv_1809_02144.IsLinearlyCompact`: linearly compact `K`-vector spaces, extending
  `T2Space V`, `IsTopologicalAddGroup V`, and `IsLinearTopology K V` with the nonempty
  intersection property for proper filter bases of closed affine subspaces.
* `Papers.arxiv_1809_02144.isLinearlyCompact_iff`,
  `Papers.arxiv_1809_02144.isLinearlyCompact_iff_coset`: characterizations of linear
  compactness via filter bases of closed affine subspaces and closed submodule cosets.
* `Papers.arxiv_1809_02144.IsLocallyLinearlyCompact`: locally linearly compact `K`-vector
  spaces, admitting a neighborhood basis at `0` of open linearly compact `K`-subspaces.
* `Papers.arxiv_1809_02144.OpenLCSubspace`: the type $\mathcal{B}(V)$ of open linearly compact
  `K`-subspaces of `V`, closed under binary intersection (`OpenLCSubspace.inf`).
* `Papers.arxiv_1809_02144.IsLinearlyCompact.isClosed_submodule`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.submodule_of_isClosed`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.range_continuousLinearMap`,
  `Papers.arxiv_1809_02144.isLinearlyCompact_iff_finiteDimensional_of_discrete`,
  `Papers.arxiv_1809_02144.isLinearlyCompact_iff_submodule_and_quotient_of_isClosed`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.pi`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.prod`,
  `Papers.arxiv_1809_02144.discreteTopology_quotient_of_isOpen`: properties `(P1)`–`(P6)` and
  discreteness of quotients by open subspaces.

## Source correspondence

* `arXiv:1809.02144v1`, Section 1, `(LC1)`–`(LC2)`: `IsLinearlyCompact`,
  `IsLocallyLinearlyCompact`, `isLinearlyCompact_iff`, `isLinearlyCompact_iff_coset`.
* `arXiv:1809.02144v1`, Section 2.1, linear topology & `(P1)`–`(P6)`:
  - `(P1)` `IsLinearlyCompact.isClosed_submodule`
  - `(P2)` `IsLinearlyCompact.submodule_of_isClosed`, `IsLinearlyCompact.submodule_of_isOpen`
  - `(P3)` `IsLinearlyCompact.range_continuousLinearMap`, `IsLinearlyCompact.of_surjective`,
    `IsLinearlyCompact.of_continuousLinearEquiv`
  - `(P4)` `isLinearlyCompact_iff_finiteDimensional_of_discrete`,
    `IsLinearlyCompact.finiteDimensional_quotient_of_isOpen`
  - `(P5)` `isLinearlyCompact_iff_submodule_and_quotient_of_isClosed`
  - `(P6)` `IsLinearlyCompact.pi`, `IsLinearlyCompact.prod`, `IsLinearlyCompact.pi_field`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Pointwise

namespace Papers.arxiv_1809_02144

universe u v w

/-! ### Linear topologies on vector spaces over discrete fields -/

section LinearTopology

variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- Every linearly topologized topological additive group over a field has continuous scalar
multiplication by constants, without requiring a topology on the scalar field. -/
theorem continuousConstSMul_of_isLinearTopology [IsTopologicalAddGroup V] [IsLinearTopology K V] :
    ContinuousConstSMul K V where
  continuous_const_smul c := by
    let f : V →+ V :=
      { toFun := fun v ↦ c • v
        map_zero' := smul_zero c
        map_add' := smul_add c }
    change Continuous f
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_open_submodule K).tendsto_right_iff]
    intro U hU
    exact Filter.mem_of_superset (hU.mem_nhds U.zero_mem) fun v hv ↦ U.smul_mem c hv

/-- Every linearly topologized topological additive group over a discrete field is a topological
vector space (`ContinuousSMul K V`). -/
theorem continuousSMul_of_isLinearTopology [TopologicalSpace K] [DiscreteTopology K]
    [IsTopologicalAddGroup V] [IsLinearTopology K V] : ContinuousSMul K V := by
  refine ContinuousSMul.of_basis_zero (IsLinearTopology.hasBasis_open_submodule K) ?_ ?_ ?_
  · intro U hU
    refine ⟨Set.univ, Filter.univ_mem, U, hU, ?_⟩
    rintro _ ⟨c, -, v, hv, rfl⟩
    exact U.smul_mem c hv
  · intro c U hU
    exact ⟨U, hU, fun v hv ↦ U.smul_mem c hv⟩
  · intro v U _
    rw [nhds_discrete, Filter.eventually_pure, zero_smul]
    exact U.zero_mem

/-- The subspace topology on a `K`-submodule of a linearly topologized `K`-module is `K`-linear. -/
theorem isLinearTopology_submodule [IsLinearTopology K V] (W : Submodule K V) :
    IsLinearTopology K W := by
  have h0 : 𝓝 (0 : W) = Filter.comap W.subtype (𝓝 (0 : V)) :=
    Topology.IsInducing.subtypeVal.nhds_eq_comap (0 : W)
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Submodule K V) (S := Submodule K W)
    (p := fun U ↦ (U : Set V) ∈ 𝓝 (0 : V))
    (s := fun U ↦ U.comap W.subtype) ?_ (fun S r _ hm ↦ S.smul_mem r hm)
  rw [h0]
  exact (IsLinearTopology.hasBasis_submodule K).comap W.subtype

/-- The quotient topology on `V ⧸ W` of a linearly topologized topological additive group `V` is
`K`-linear. -/
theorem isLinearTopology_quotient [IsTopologicalAddGroup V] [IsLinearTopology K V]
    (W : Submodule K V) : IsLinearTopology K (V ⧸ W) := by
  have h0 : 𝓝 (0 : V ⧸ W) = Filter.map W.mkQ (𝓝 (0 : V)) := by
    simpa using (W.isOpenQuotientMap_mkQ.map_nhds_eq (0 : V)).symm
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Submodule K V) (S := Submodule K (V ⧸ W))
    (p := fun U ↦ IsOpen (U : Set V))
    (s := fun U ↦ U.map W.mkQ) ?_ (fun S r _ hm ↦ S.smul_mem r hm)
  rw [h0]
  exact (IsLinearTopology.hasBasis_open_submodule K).map W.mkQ

/-- A binary product of linearly topologized topological additive groups is `K`-linearly
topologized. -/
theorem isLinearTopology_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [TopologicalSpace V₁] [IsTopologicalAddGroup V₁] [IsLinearTopology K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂]
    [IsLinearTopology K V₂] : IsLinearTopology K (V₁ × V₂) := by
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Submodule K V₁ × Submodule K V₂) (S := Submodule K (V₁ × V₂))
    (p := fun p ↦ IsOpen (p.1 : Set V₁) ∧ IsOpen (p.2 : Set V₂))
    (s := fun p ↦ p.1.prod p.2) ?_ (fun S r _ hm ↦ S.smul_mem r hm)
  rw [nhds_prod_eq]
  exact (IsLinearTopology.hasBasis_open_submodule K).prod
    (IsLinearTopology.hasBasis_open_submodule K)

/-- An arbitrary product of linearly topologized topological additive groups is `K`-linearly
topologized. -/
theorem isLinearTopology_pi {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, IsTopologicalAddGroup (V i)]
    [∀ i, IsLinearTopology K (V i)] : IsLinearTopology K (∀ i, V i) := by
  have hb := Filter.hasBasis_pi fun i ↦ IsLinearTopology.hasBasis_open_submodule (R := K) (M := V i)
  rw [← nhds_pi] at hb
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Set ι × ∀ i, Submodule K (V i)) (S := Submodule K (∀ i, V i))
    (p := fun p ↦ p.1.Finite ∧ ∀ i ∈ p.1, IsOpen (p.2 i : Set (V i)))
    (s := fun p ↦ Submodule.pi p.1 p.2) hb (fun S r _ hm ↦ S.smul_mem r hm)

/-- In a linearly topologized topological additive group, the closure of an affine subspace is
again an affine subspace (and is empty if the original affine subspace is empty). -/
private lemma exists_affineSubspace_closure [IsTopologicalAddGroup V] [IsLinearTopology K V]
    (A : AffineSubspace K V) : ∃ B : AffineSubspace K V, (B : Set V) = closure (A : Set V) := by
  have hsmul : ContinuousConstSMul K V := continuousConstSMul_of_isLinearTopology
  rcases A.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨⊥, by simp⟩
  · have hA : (A : Set V) = (p + ·) '' (A.direction : Set V) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hx
        refine ⟨x - p, A.vsub_mem_direction hx hp, ?_⟩
        abel
      · rintro ⟨w, hw, rfl⟩
        simpa [add_comm] using A.vadd_mem_of_mem_direction hw hp
    have hcl : closure (A : Set V) = (p + ·) '' (A.direction.topologicalClosure : Set V) := by
      rw [hA, Submodule.topologicalClosure_coe]
      exact ((Homeomorph.addLeft p).image_closure (A.direction : Set V)).symm
    refine ⟨AffineSubspace.mk' p A.direction.topologicalClosure, ?_⟩
    rw [hcl]
    ext x
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x - p, hx, by abel⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw

/-- A nonempty affine subspace of `V` is closed if and only if its direction is closed, and its
underlying set is a coset `(x + ·) '' W` of a closed submodule `W`. -/
private lemma isClosed_affineSubspace_iff_coset [IsTopologicalAddGroup V] {s : Set V} :
    (s.Nonempty ∧ IsClosed s ∧ ∃ A : AffineSubspace K V, (A : Set V) = s) ↔
      ∃ (x : V) (W : Submodule K V), IsClosed (W : Set V) ∧ s = (x + ·) '' (W : Set V) := by
  constructor
  · rintro ⟨⟨x, hx⟩, hs_closed, A, rfl⟩
    refine ⟨x, A.direction, ?_, ?_⟩
    · have hdir : (A.direction : Set V) = (fun v ↦ x + v) ⁻¹' (A : Set V) := by
        ext v
        simp only [SetLike.mem_coe, Set.mem_preimage]
        simpa [add_comm] using (A.vadd_mem_iff_mem_direction v hx).symm
      rw [hdir]
      exact hs_closed.preimage (continuous_const.add continuous_id)
    · ext y
      simp only [SetLike.mem_coe, Set.mem_image]
      constructor
      · intro hy
        exact ⟨y - x, A.vsub_mem_direction hy hx, by abel⟩
      · rintro ⟨w, hw, rfl⟩
        simpa [add_comm] using A.vadd_mem_of_mem_direction hw hx
  · rintro ⟨x, W, hW, rfl⟩
    refine ⟨⟨x, 0, W.zero_mem, add_zero x⟩, ?_, AffineSubspace.mk' x W, ?_⟩
    ·exact (Homeomorph.addLeft x).isClosedMap _ hW
    · ext y
      simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_image]
      constructor
      · intro hy
        exact ⟨y - x, hy, by abel⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw

end LinearTopology

/-! ### Linearly compact and locally linearly compact vector spaces -/

/-- A topological vector space `V` over a (discrete) field `K` is *linearly compact* if it is a
Hausdorff topological additive group with a `K`-linear topology such that every proper filter basis
of closed affine subspaces (closed linear varieties) in `V` has nonempty intersection. -/
class IsLinearlyCompact (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] : Prop extends
    T2Space V, IsTopologicalAddGroup V, IsLinearTopology K V where
  /-- Any proper filter basis of closed affine subspaces of `V` has nonempty intersection. -/
  nonempty_sInter_of_filterBasis :
    ∀ B : FilterBasis V, B.filter.NeBot →
      (∀ s ∈ B, IsClosed s ∧ ∃ A : AffineSubspace K V, (A : Set V) = s) →
      (⋂₀ B.sets).Nonempty

/-- Explicit characterization of `IsLinearlyCompact K V`. -/
theorem isLinearlyCompact_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] :
    IsLinearlyCompact K V ↔
      T2Space V ∧ IsTopologicalAddGroup V ∧ IsLinearTopology K V ∧
        ∀ B : FilterBasis V, B.filter.NeBot →
          (∀ s ∈ B, IsClosed s ∧ ∃ A : AffineSubspace K V, (A : Set V) = s) →
          (⋂₀ B.sets).Nonempty :=
  ⟨fun h ↦ ⟨h.toT2Space, h.toIsTopologicalAddGroup, h.toIsLinearTopology,
    h.nonempty_sInter_of_filterBasis⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    { toT2Space := h₁
      toIsTopologicalAddGroup := h₂
      toIsLinearTopology := h₃
      nonempty_sInter_of_filterBasis := h₄ }⟩

/-- Coset characterization of linear compactness: a Hausdorff linearly topologized `K`-space `V`
is linearly compact if and only if every proper filter basis of cosets `x + W` of closed
`K`-submodules `W ≤ V` has nonempty intersection. -/
theorem isLinearlyCompact_iff_coset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [IsLinearTopology K V] :
    IsLinearlyCompact K V ↔
      ∀ B : FilterBasis V, B.filter.NeBot →
        (∀ s ∈ B, ∃ (x : V) (W : Submodule K V),
          IsClosed (W : Set V) ∧ s = (x + ·) '' (W : Set V)) →
        (⋂₀ B.sets).Nonempty := by
  rw [isLinearlyCompact_iff]
  refine ⟨fun ⟨_, _, _, H⟩ B hB hcoset ↦ H B hB fun s hs ↦ ?_,
    fun H ↦ ⟨inferInstance, inferInstance, inferInstance, fun B hB haff ↦ H B hB fun s hs ↦ ?_⟩⟩
  · have h := (isClosed_affineSubspace_iff_coset (K := K)).mpr (hcoset s hs)
    exact ⟨h.2.1, h.2.2⟩
  · have hne : s.Nonempty := hB.nonempty_of_mem (B.mem_filter_of_mem hs)
    exact (isClosed_affineSubspace_iff_coset (K := K)).mp ⟨hne, haff s hs⟩

/-- A topological vector space `V` over a (discrete) field `K` is *locally linearly compact* if it
is a topological additive group admitting a neighborhood basis at `0` consisting of open linearly
compact `K`-subspaces. -/
class IsLocallyLinearlyCompact (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] : Prop extends IsTopologicalAddGroup V where
  /-- The neighborhoods of `0` have a basis of open linearly compact `K`-subspaces. -/
  hasBasis_open_isLinearlyCompact :
    (𝓝 (0 : V)).HasBasis
      (fun U : Submodule K V ↦ IsOpen (U : Set V) ∧ IsLinearlyCompact K U)
      (fun U ↦ (U : Set V))

/-- Explicit characterization of `IsLocallyLinearlyCompact K V`. -/
theorem isLocallyLinearlyCompact_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] :
    IsLocallyLinearlyCompact K V ↔
      IsTopologicalAddGroup V ∧
        (𝓝 (0 : V)).HasBasis
          (fun U : Submodule K V ↦ IsOpen (U : Set V) ∧ IsLinearlyCompact K U)
          (fun U ↦ (U : Set V)) :=
  ⟨fun h ↦ ⟨h.toIsTopologicalAddGroup, h.hasBasis_open_isLinearlyCompact⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsTopologicalAddGroup := h₁, hasBasis_open_isLinearlyCompact := h₂ }⟩

/-- Every locally linearly compact `K`-vector space is linearly topologized. -/
theorem IsLocallyLinearlyCompact.isLinearTopology {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [h : IsLocallyLinearlyCompact K V] :
    IsLinearTopology K V :=
  IsLinearTopology.mk_of_hasBasis' K h.hasBasis_open_isLinearlyCompact
    (fun U r _ hm ↦ U.smul_mem r hm)

/-- Every locally linearly compact `K`-vector space is Hausdorff (`T2Space`). -/
theorem IsLocallyLinearlyCompact.t2Space {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [h : IsLocallyLinearlyCompact K V] : T2Space V := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  obtain ⟨U, ⟨hU_open, hU_lc⟩⟩ := h.hasBasis_open_isLinearlyCompact.ex_mem
  by_cases hxU : x ∈ U
  · have hT2U : T2Space U := hU_lc.toT2Space
    have hx0 : (⟨x, hxU⟩ : U) ≠ 0 := fun h0 ↦ hx (congrArg Subtype.val h0)
    obtain ⟨U₀, V₀, _, hV₀_open, hxU₀, h0V₀, hdisj⟩ := t2_separation hx0
    have hV₀_nhds : (Subtype.val '' V₀ : Set V) ∈ 𝓝 (0 : V) := by
      have hsub_open : IsOpen (Subtype.val '' V₀ : Set V) :=
        hU_open.isOpenMap_subtype_val V₀ hV₀_open
      exact hsub_open.mem_nhds ⟨0, h0V₀, rfl⟩
    refine ⟨Subtype.val '' V₀, hV₀_nhds, ?_⟩
    rintro ⟨⟨y, hyU⟩, hyV₀, rfl⟩
    exact Set.disjoint_left.mp hdisj hxU₀ hyV₀
  · exact ⟨(U : Set V), hU_open.mem_nhds U.zero_mem, hxU⟩

/-- The type $\mathcal{B}(V)$ of open linearly compact `K`-subspaces of `V`. -/
abbrev OpenLCSubspace (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] :=
  { U : Submodule K V // IsOpen (U : Set V) ∧ IsLinearlyCompact K U }

instance {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [h : IsLocallyLinearlyCompact K V] : Nonempty (OpenLCSubspace K V) :=
  let ⟨U, hU⟩ := h.hasBasis_open_isLinearlyCompact.ex_mem
  ⟨⟨U, hU⟩⟩

/-! ### Properties `(P1)`–`(P3)`: Closedness, Closed Subspaces, Continuous Images -/

section P1toP3

variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- If a `K`-subspace `W ≤ V` of a Hausdorff linearly topologized topological additive group is
linearly compact, then `W` is closed in `V`. -/
theorem IsLinearlyCompact.isClosed_submodule [T2Space V] [IsTopologicalAddGroup V]
    [IsLinearTopology K V] {W : Submodule K V} (hW : IsLinearlyCompact K W) :
    IsClosed (W : Set V) := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  have hbasis_V := (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V))
  let p : Submodule K V → Prop := fun U ↦ IsOpen (U : Set V)
  let s : Submodule K V → Set W := fun U ↦ Subtype.val ⁻¹' ((x + ·) '' (U : Set V))
  have hs_nonempty : ∀ U, p U → (s U).Nonempty := by
    intro U hU
    have hxU : (x + ·) '' (U : Set V) ∈ 𝓝 x := by
      have hopen : IsOpen ((x + ·) '' (U : Set V)) := (Homeomorph.addLeft x).isOpenMap _ hU
      exact hopen.mem_nhds ⟨0, U.zero_mem, by simp⟩
    rcases (clusterPt_iff_nonempty.mp hx) hxU (Filter.mem_principal_self (W : Set V)) with
      ⟨y, ⟨hyU, hyW⟩⟩
    exact ⟨⟨y, hyW⟩, hyU⟩
  have hisBasis : Filter.IsBasis p s :=
    { nonempty := ⟨⊤, isOpen_univ⟩
      inter := fun {U₁ U₂} h₁ h₂ ↦ ⟨U₁ ⊓ U₂, h₁.inter h₂, fun w hw ↦ by
        rcases hw with ⟨u, ⟨hu₁, hu₂⟩, hwu⟩
        exact ⟨⟨u, hu₁, hwu⟩, ⟨u, hu₂, hwu⟩⟩⟩ }
  let B := hisBasis.filterBasis
  have hB_neBot : B.filter.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set W) ∈ hisBasis.filter := by
      change ∅ ∈ B.filter
      rw [hbot]
      exact Filter.mem_bot
    rcases hisBasis.mem_filter_iff.mp hempty with ⟨U, hU, hsub⟩
    exact Set.not_nonempty_empty ((hs_nonempty U hU).mono hsub)
  have hB_closed_aff : ∀ t ∈ B, IsClosed t ∧ ∃ A : AffineSubspace K W, (A : Set W) = t := by
    rintro t ⟨U, hU, rfl⟩
    refine ⟨?_, ?_⟩
    · have hclU : IsClosed (U : Set V) := U.toAddSubgroup.isClosed_of_isOpen hU
      have hcl_coset : IsClosed ((x + ·) '' (U : Set V)) :=
        (Homeomorph.addLeft x).isClosedMap _ hclU
      exact hcl_coset.preimage continuous_subtype_val
    · rcases hs_nonempty U hU with ⟨w₀, u₀, hu₀, hw₀⟩
      refine ⟨AffineSubspace.mk' w₀ (U.comap W.subtype), ?_⟩
      ext w
      have hw₀' : (w₀ : V) = x + u₀ := hw₀.symm
      constructor
      · intro hsub
        have hsub' : (w : V) - w₀ ∈ U := hsub
        refine ⟨(w : V) - x, ?_, add_sub_cancel x (w : V)⟩
        have h1 : (w : V) - x = ((w : V) - w₀) + u₀ := by
          rw [hw₀']
          abel
        rw [h1]
        exact U.add_mem hsub' hu₀
      · rintro ⟨u, hu, hwu⟩
        have hwu' : (w : V) = x + u := hwu.symm
        change (w : V) - w₀ ∈ U
        have hdiff : (w : V) - w₀ = u - u₀ := by
          rw [hwu', hw₀']
          abel
        rw [hdiff]
        exact U.sub_mem hu hu₀
  rcases hW.nonempty_sInter_of_filterBasis B hB_neBot hB_closed_aff with ⟨w, hw⟩
  suffices x = (w : V) by
    rw [this]
    exact w.2
  by_contra hne
  obtain ⟨V₀, _, hV₀_open, _, hwV₀, hxV₁, hdisj⟩ := t2_separation (Ne.symm hne)
  have hnotmem : x ∉ V₀ := fun hxV₀ ↦ Set.disjoint_left.mp hdisj hxV₀ hxV₁
  have hnhds0 : (fun v ↦ (w : V) - v) ⁻¹' V₀ ∈ 𝓝 (0 : V) := by
    refine (hV₀_open.preimage (continuous_const.sub continuous_id)).mem_nhds ?_
    simpa using hwV₀
  rcases hbasis_V.mem_iff.mp hnhds0 with ⟨U, hU_open, hU_sub⟩
  have hw_in : w ∈ s U := hw (s U) ⟨U, hU_open, rfl⟩
  rcases hw_in with ⟨u, huU, hxu⟩
  have hmemV₀ : x ∈ V₀ := by
    have hxu' : (w : V) = x + u := hxu.symm
    have hu' : (w : V) - u = x := by
      rw [hxu']
      abel
    rw [← hu']
    exact hU_sub huU
  exact hnotmem hmemV₀

/-- Every closed `K`-subspace `W` of a linearly compact `K`-vector space `V` is linearly compact. -/
theorem IsLinearlyCompact.submodule_of_isClosed [hV : IsLinearlyCompact K V] {W : Submodule K V}
    (hW : IsClosed (W : Set V)) : IsLinearlyCompact K W := by
  have hlinW : IsLinearTopology K W := isLinearTopology_submodule W
  refine
    { toT2Space := inferInstance
      toIsTopologicalAddGroup := inferInstance
      toIsLinearTopology := hlinW
      nonempty_sInter_of_filterBasis := fun B hB haff ↦ ?_ }
  let hisBasis : Filter.IsBasis (fun s ↦ s ∈ B) (fun s ↦ Subtype.val '' s) :=
    { nonempty := B.nonempty
      inter := fun {s₁ s₂} hs₁ hs₂ ↦ by
        rcases B.inter_sets hs₁ hs₂ with ⟨s₃, hs₃, hsub⟩
        exact ⟨s₃, hs₃,
          (Set.image_mono hsub).trans (Set.image_inter Subtype.val_injective).subset⟩ }
  let B' := hisBasis.filterBasis
  have hB'_eq : B'.filter = Filter.map Subtype.val B.filter := by
    ext t
    simp only [FilterBasis.mem_filter_iff, Filter.mem_map]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hsub⟩
      exact ⟨s, hs, Set.image_subset_iff.mp hsub⟩
    · rintro ⟨s, hs, hsub⟩
      exact ⟨Subtype.val '' s, ⟨s, hs, rfl⟩, Set.image_subset_iff.mpr hsub⟩
  have hB'_neBot : B'.filter.NeBot := by
    rw [hB'_eq]
    exact hB.map _
  have hB'_closed_aff : ∀ t ∈ B', IsClosed t ∧ ∃ A : AffineSubspace K V, (A : Set V) = t := by
    rintro _ ⟨s, hs, rfl⟩
    rcases haff s hs with ⟨hs_closed, A, rfl⟩
    exact ⟨(W.isClosedEmbedding_subtype hW).isClosedMap _ hs_closed,
      A.map W.subtype.toAffineMap, rfl⟩
  rcases hV.nonempty_sInter_of_filterBasis B' hB'_neBot hB'_closed_aff with ⟨v, hv⟩
  obtain ⟨s₀, hs₀⟩ := B.nonempty
  have hv₀ : v ∈ Subtype.val '' s₀ := hv _ ⟨s₀, hs₀, rfl⟩
  rcases hv₀ with ⟨w, -, rfl⟩
  refine ⟨w, fun s hs ↦ ?_⟩
  have hmem : (w : V) ∈ Subtype.val '' s := hv _ ⟨s, hs, rfl⟩
  exact (Subtype.val_injective.mem_set_image).mp hmem

/-- Every open `K`-subspace `W` of a linearly compact `K`-vector space `V` is linearly compact. -/
theorem IsLinearlyCompact.submodule_of_isOpen [IsLinearlyCompact K V] {W : Submodule K V}
    (hW : IsOpen (W : Set V)) : IsLinearlyCompact K W :=
  IsLinearlyCompact.submodule_of_isClosed (W.toAddSubgroup.isClosed_of_isOpen hW)

/-- Every linearly compact `K`-vector space is locally linearly compact. -/
theorem IsLinearlyCompact.isLocallyLinearlyCompact [IsLinearlyCompact K V] :
    IsLocallyLinearlyCompact K V where
  hasBasis_open_isLinearlyCompact :=
    (IsLinearTopology.hasBasis_open_submodule K).congr
      (fun _ ↦ ⟨fun hU ↦ ⟨hU, IsLinearlyCompact.submodule_of_isOpen hU⟩, And.left⟩)
      (fun _ _ ↦ rfl)

/-- Linear compactness is preserved by topological `K`-linear isomorphisms. -/
theorem IsLinearlyCompact.of_continuousLinearEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    [TopologicalSpace V'] [hV : IsLinearlyCompact K V] (e : V ≃L[K] V') :
    IsLinearlyCompact K V' := by
  have hT2 : T2Space V' := e.toHomeomorph.t2Space
  have hgrp : IsTopologicalAddGroup V' :=
    { continuous_add := by
        have hfun : (fun p : V' × V' ↦ p.1 + p.2) =
            fun p ↦ e (e.symm p.1 + e.symm p.2) := by
          ext p; simp [map_add]
        rw [hfun]
        exact e.continuous.comp
          ((e.symm.continuous.comp continuous_fst).add (e.symm.continuous.comp continuous_snd))
      continuous_neg := by
        have hfun : (fun x : V' ↦ -x) = fun x ↦ e (-e.symm x) := by
          ext x; simp
        rw [hfun]
        exact e.continuous.comp (continuous_neg.comp e.symm.continuous) }
  have hlin : IsLinearTopology K V' :=
    IsLinearTopology.mk_of_hasBasis' K
      (ι := Submodule K V) (S := Submodule K V')
      (p := fun N ↦ IsOpen (N : Set V))
      (s := fun N ↦ N.map (e : V →ₗ[K] V'))
      (by
        have h0 : 𝓝 (0 : V') = Filter.map e (𝓝 (0 : V)) := by
          simpa using (e.toHomeomorph.map_nhds_eq 0).symm
        rw [h0]
        exact (IsLinearTopology.hasBasis_open_submodule K).map e)
      (fun S r _ hm ↦ S.smul_mem r hm)
  refine
    { toT2Space := hT2
      toIsTopologicalAddGroup := hgrp
      toIsLinearTopology := hlin
      nonempty_sInter_of_filterBasis := fun B hB haff ↦ ?_ }
  let hisB : Filter.IsBasis (fun s ↦ s ∈ B) (fun s ↦ e.symm '' s) :=
    { nonempty := B.nonempty
      inter := fun {s₁ s₂} hs₁ hs₂ ↦ by
        rcases B.inter_sets hs₁ hs₂ with ⟨s₃, hs₃, hsub⟩
        exact ⟨s₃, hs₃, (Set.image_mono hsub).trans (Set.image_inter e.symm.injective).subset⟩ }
  let B₀ := hisB.filterBasis
  have hB₀_eq : B₀.filter = Filter.map e.symm B.filter := by
    ext u
    simp only [FilterBasis.mem_filter_iff, Filter.mem_map]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hsub⟩ ↦ ⟨s, hs, Set.image_subset_iff.mp hsub⟩,
      fun ⟨s, hs, hsub⟩ ↦ ⟨e.symm '' s, ⟨s, hs, rfl⟩, Set.image_subset_iff.mpr hsub⟩⟩
  have hB₀_ne : B₀.filter.NeBot := by rw [hB₀_eq]; exact hB.map _
  have hB₀_aff : ∀ u ∈ B₀, IsClosed u ∧ ∃ A : AffineSubspace K V, (A : Set V) = u := by
    rintro _ ⟨s, hs, rfl⟩
    rcases haff s hs with ⟨hsc, A, rfl⟩
    exact ⟨e.toHomeomorph.symm.isClosedMap _ hsc,
      A.map (e.symm : V' →ₗ[K] V).toAffineMap, rfl⟩
  rcases hV.nonempty_sInter_of_filterBasis B₀ hB₀_ne hB₀_aff with ⟨z, hz⟩
  refine ⟨e z, fun s hs ↦ ?_⟩
  rcases hz (e.symm '' s) ⟨s, hs, rfl⟩ with ⟨y, hy, hyz⟩
  simpa [← hyz] using hy

/-- A topological additive group `V` over `K` is locally linearly compact if and only if it admits
at least one open linearly compact `K`-subspace. -/
theorem isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact [IsTopologicalAddGroup V] :
    IsLocallyLinearlyCompact K V ↔
      ∃ U : Submodule K V, IsOpen (U : Set V) ∧ IsLinearlyCompact K U := by
  constructor
  · intro h
    exact h.hasBasis_open_isLinearlyCompact.ex_mem
  · rintro ⟨U₀, hU₀_open, hU₀_lc⟩
    refine { hasBasis_open_isLinearlyCompact := Filter.hasBasis_iff.mpr fun t ↦ ⟨?_, ?_⟩ }
    · intro ht
      have htU₀ : (Subtype.val ⁻¹' t : Set U₀) ∈ 𝓝 (0 : U₀) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds ht
      rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := U₀)).mem_iff.mp htU₀ with
        ⟨W, hW_open, hW_sub⟩
      let W' : Submodule K V := W.map U₀.subtype
      have hW'_open : IsOpen (W' : Set V) := hU₀_open.isOpenMap_subtype_val _ hW_open
      have hW_lc : IsLinearlyCompact K W :=
        @IsLinearlyCompact.submodule_of_isOpen K U₀ _ _ _ _ hU₀_lc W hW_open
      have hyU₀ : ∀ y : W', y.1 ∈ U₀ := by
        rintro ⟨_, u, -, rfl⟩
        exact u.2
      have hyW : ∀ y : W', (⟨y.1, hyU₀ y⟩ : U₀) ∈ W := by
        rintro ⟨_, u, hu, rfl⟩
        exact hu
      let elin : W ≃ₗ[K] W' :=
        { toFun := fun x ↦ ⟨(x : U₀), x.1, x.2, rfl⟩
          invFun := fun y ↦ ⟨⟨y.1, hyU₀ y⟩, hyW y⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let e : W ≃L[K] W' :=
        { toLinearEquiv := elin
          continuous_toFun :=
            Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
          continuous_invFun :=
            Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
      refine ⟨W', ⟨hW'_open, @IsLinearlyCompact.of_continuousLinearEquiv K W _ _ _ _ W' _ _ _
        hW_lc e⟩, ?_⟩
      rintro _ ⟨u, huW, rfl⟩
      exact hW_sub huW
    · rintro ⟨W, ⟨hW_open, -⟩, hW_sub⟩
      exact Filter.mem_of_superset (hW_open.mem_nhds W.zero_mem) hW_sub

/-- Binary intersection on `OpenLCSubspace K V`: the intersection of two open linearly compact
`K`-subspaces is again open and linearly compact. -/
def OpenLCSubspace.inf (U₁ U₂ : OpenLCSubspace K V) : OpenLCSubspace K V :=
  ⟨U₁.1 ⊓ U₂.1, U₁.2.1.inter U₂.2.1, by
    let S : Submodule K U₁.1 := (U₁.1 ⊓ U₂.1).comap U₁.1.subtype
    have hS_eq : (S : Set U₁.1) = Subtype.val ⁻¹' (U₂.1 : Set V) := by
      ext x
      simp [S]
    have hS_open : IsOpen (S : Set U₁.1) := by
      rw [hS_eq]
      exact U₂.2.1.preimage continuous_subtype_val
    have hS_lc : IsLinearlyCompact K S :=
      @IsLinearlyCompact.submodule_of_isOpen K U₁.1 _ _ _ _ U₁.2.2 S hS_open
    let elin : S ≃ₗ[K] ↥(U₁.1 ⊓ U₂.1) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : S ≃L[K] ↥(U₁.1 ⊓ U₂.1) :=
      { toLinearEquiv := elin
        continuous_toFun :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact @IsLinearlyCompact.of_continuousLinearEquiv K S _ _ _ _ _ _ _ _ hS_lc e⟩

@[simp]
theorem OpenLCSubspace.coe_inf (U₁ U₂ : OpenLCSubspace K V) :
    (U₁.inf U₂).1 = U₁.1 ⊓ U₂.1 := rfl

instance : SemilatticeInf (OpenLCSubspace K V) where
  le U₁ U₂ := U₁.1 ≤ U₂.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  inf := OpenLCSubspace.inf
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- A surjective continuous `K`-linear map from a linearly compact `K`-space onto a Hausdorff
linearly topologized topological additive group preserves linear compactness. -/
theorem IsLinearlyCompact.of_surjective {V' : Type*} [AddCommGroup V'] [Module K V']
    [TopologicalSpace V'] [T2Space V'] [IsTopologicalAddGroup V'] [IsLinearTopology K V']
    [hV : IsLinearlyCompact K V] (f : V →L[K] V') (hf : Function.Surjective f) :
    IsLinearlyCompact K V' where
  nonempty_sInter_of_filterBasis B hB haff := by
    let hisB : Filter.IsBasis (fun s ↦ s ∈ B) (fun s ↦ f ⁻¹' s) :=
      { nonempty := B.nonempty
        inter := fun {s₁ s₂} hs₁ hs₂ ↦ by
          rcases B.inter_sets hs₁ hs₂ with ⟨s₃, hs₃, hsub⟩
          exact ⟨s₃, hs₃, Set.preimage_mono hsub⟩ }
    let B₀ := hisB.filterBasis
    have hB₀_ne : B₀.filter.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set V) ∈ B₀.filter := by rw [hbot]; exact Filter.mem_bot
      rcases B₀.mem_filter_iff.mp hempty with ⟨_, ⟨s, hs, rfl⟩, hsub⟩
      rcases hB.nonempty_of_mem (B.mem_filter_of_mem hs) with ⟨y, hy⟩
      rcases hf y with ⟨x, rfl⟩
      exact hsub hy
    have hB₀_aff : ∀ u ∈ B₀, IsClosed u ∧ ∃ A : AffineSubspace K V, (A : Set V) = u := by
      rintro _ ⟨s, hs, rfl⟩
      rcases haff s hs with ⟨hsc, A, rfl⟩
      exact ⟨hsc.preimage f.continuous, A.comap (f : V →ₗ[K] V').toAffineMap, rfl⟩
    rcases hV.nonempty_sInter_of_filterBasis B₀ hB₀_ne hB₀_aff with ⟨x, hx⟩
    exact ⟨f x, fun s hs ↦ hx (f ⁻¹' s) ⟨s, hs, rfl⟩⟩

/-- Continuous `K`-linear maps preserve linear compactness: the range of `f : V →L[K] V'` from a
linearly compact `K`-space `V` into a Hausdorff linearly topologized topological additive group `V'`
is linearly compact. -/
theorem IsLinearlyCompact.range_continuousLinearMap {V' : Type*} [AddCommGroup V'] [Module K V']
    [TopologicalSpace V'] [T2Space V'] [IsTopologicalAddGroup V'] [IsLinearTopology K V']
    [IsLinearlyCompact K V] (f : V →L[K] V') :
    IsLinearlyCompact K (LinearMap.range (f : V →ₗ[K] V')) := by
  have hlin : IsLinearTopology K (LinearMap.range (f : V →ₗ[K] V')) :=
    isLinearTopology_submodule _
  exact IsLinearlyCompact.of_surjective f.rangeRestrict f.surjective_rangeRestrict

end P1toP3

/-! ### Properties `(P4)`–`(P6)`: Discrete Spaces, Extensions, and Products -/

section P4toP6

variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- A discrete `K`-vector space is linearly compact if and only if it is finite-dimensional. -/
theorem isLinearlyCompact_iff_finiteDimensional_of_discrete [DiscreteTopology V] :
    IsLinearlyCompact K V ↔ FiniteDimensional K V := by
  constructor
  · intro hLC
    classical
    let b := Module.Basis.ofVectorSpace K V
    rcases finite_or_infinite (Module.Basis.ofVectorSpaceIndex K V) with hfin | hinf
    · exact Module.Finite.of_basis b
    · exfalso
      let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex K V)
      let xseq : ℕ → V := fun n ↦ ∑ k ∈ Finset.range n, b (emb k)
      let Wseq : ℕ → Submodule K V := fun n ↦
        ⨅ k ∈ Finset.range n, LinearMap.ker (b.coord (emb k))
      let Aseq : ℕ → AffineSubspace K V := fun n ↦ AffineSubspace.mk' (xseq n) (Wseq n)
      have hcoord_xseq : ∀ {n k : ℕ}, k < n → b.coord (emb k) (xseq n) = 1 := by
        intro n k hkn
        simp only [xseq, map_sum, Module.Basis.coord_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          have hemb : emb j ≠ emb k := emb.injective.ne hjk
          simp [b.repr_self, Finsupp.single_eq_of_ne hemb.symm]
        · intro hk
          exact (hk (Finset.mem_range.mpr hkn)).elim
      have hmem_Aseq : ∀ {v : V} {n : ℕ},
          v ∈ Aseq n ↔ ∀ k < n, b.coord (emb k) v = 1 := by
        intro v n
        simp only [Aseq, AffineSubspace.mem_mk', vsub_eq_sub, Wseq, Submodule.mem_iInf,
          Finset.mem_range, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact ⟨fun h k hk ↦ (h k hk).trans (hcoord_xseq hk),
          fun h k hk ↦ (h k hk).trans (hcoord_xseq hk).symm⟩
      have hanti : Antitone Aseq := by
        intro m n hmn v hv
        exact hmem_Aseq.mpr fun k hkn ↦ hmem_Aseq.mp hv k (lt_of_lt_of_le hkn hmn)
      let hisB : Filter.IsBasis (fun _ : ℕ ↦ True) (fun n ↦ (Aseq n : Set V)) :=
        { nonempty := ⟨0, trivial⟩
          inter := fun {m n} _ _ ↦ ⟨max m n, trivial,
            Set.subset_inter (hanti (le_max_left m n)) (hanti (le_max_right m n))⟩ }
      let B := hisB.filterBasis
      have hB_ne : B.filter.NeBot := by
        rw [Filter.neBot_iff]
        intro hbot
        have hempty : (∅ : Set V) ∈ B.filter := by rw [hbot]; exact Filter.mem_bot
        rcases B.mem_filter_iff.mp hempty with ⟨_, ⟨n, -, rfl⟩, hsub⟩
        exact hsub (AffineSubspace.self_mem_mk' (xseq n) (Wseq n))
      have hB_aff : ∀ s ∈ B, IsClosed s ∧ ∃ A : AffineSubspace K V, (A : Set V) = s := by
        rintro _ ⟨n, -, rfl⟩
        exact ⟨isClosed_discrete _, Aseq n, rfl⟩
      rcases hLC.nonempty_sInter_of_filterBasis B hB_ne hB_aff with ⟨v, hv⟩
      have hv_all : ∀ k : ℕ, emb k ∈ (b.repr v).support := by
        intro k
        have hvk : v ∈ Aseq (k + 1) := hv (Aseq (k + 1) : Set V) ⟨k + 1, trivial, rfl⟩
        have h1 : b.coord (emb k) v = 1 := hmem_Aseq.mp hvk k (Nat.lt_succ_self k)
        rw [Finsupp.mem_support_iff]
        change b.coord (emb k) v ≠ 0
        rw [h1]
        exact one_ne_zero
      have hfin_nat : (Set.univ : Set ℕ).Finite :=
        Set.Finite.of_finite_image
          ((b.repr v).support.finite_toSet.subset
            (Set.image_subset_iff.mpr fun k _ ↦ hv_all k))
          emb.injective.injOn
      exact Set.infinite_univ hfin_nat
  · intro hFD
    have hart : IsArtinian K V := inferInstance
    refine
      { toT2Space := inferInstance
        toIsTopologicalAddGroup := inferInstance
        toIsLinearTopology := inferInstance
        nonempty_sInter_of_filterBasis := fun B hB haff ↦ ?_ }
    let dirs : Set (Submodule K V) :=
      { W | ∃ s ∈ B, ∃ x : V, s = (x + ·) '' (W : Set V) }
    have hdirs_ne : dirs.Nonempty := by
      rcases B.nonempty with ⟨s₀, hs₀⟩
      have hs₀_ne : s₀.Nonempty := hB.nonempty_of_mem (B.mem_filter_of_mem hs₀)
      rcases (isClosed_affineSubspace_iff_coset (K := K)).mp ⟨hs₀_ne, haff s₀ hs₀⟩ with
        ⟨x₀, W₀, -, hs₀_eq⟩
      exact ⟨W₀, s₀, hs₀, x₀, hs₀_eq⟩
    rcases IsArtinian.set_has_minimal dirs hdirs_ne with ⟨W₀, ⟨s₀, hs₀, x₀, hs₀_eq⟩, hmin⟩
    refine ⟨x₀, fun s hs ↦ ?_⟩
    rcases B.inter_sets hs₀ hs with ⟨t, ht, htsub⟩
    have ht_ne : t.Nonempty := hB.nonempty_of_mem (B.mem_filter_of_mem ht)
    rcases (isClosed_affineSubspace_iff_coset (K := K)).mp ⟨ht_ne, haff t ht⟩ with
      ⟨x₁, W₁, -, ht_eq⟩
    have hW₁_dirs : W₁ ∈ dirs := ⟨t, ht, x₁, ht_eq⟩
    have hsub₀ : (x₁ + ·) '' (W₁ : Set V) ⊆ (x₀ + ·) '' (W₀ : Set V) := by
      rw [← ht_eq, ← hs₀_eq]
      exact htsub.trans Set.inter_subset_left
    have hW₁_le : W₁ ≤ W₀ := by
      intro w hw
      have hx₁_mem : x₁ ∈ (x₀ + ·) '' (W₀ : Set V) := hsub₀ ⟨0, W₁.zero_mem, add_zero x₁⟩
      have hx₁w_mem : x₁ + w ∈ (x₀ + ·) '' (W₀ : Set V) := hsub₀ ⟨w, hw, rfl⟩
      rcases hx₁_mem with ⟨u₀, hu₀, hu₀_eq⟩
      rcases hx₁w_mem with ⟨u₁, hu₁, hu₁_eq⟩
      have hu₀' : x₀ + u₀ = x₁ := hu₀_eq
      have hu₁' : x₀ + u₁ = x₁ + w := hu₁_eq
      have hw_eq : w = u₁ - u₀ := by
        calc
          w = (x₁ + w) - x₁ := by abel
          _ = (x₀ + u₁) - (x₀ + u₀) := by rw [hu₁', hu₀']
          _ = u₁ - u₀ := by abel
      rw [hw_eq]
      exact W₀.sub_mem hu₁ hu₀
    have hW₁_eq : W₁ = W₀ := eq_of_le_of_not_lt hW₁_le (hmin W₁ hW₁_dirs)
    have hx₀_in_t : x₀ ∈ t := by
      rcases ht_ne with ⟨z, hz⟩
      have hz₀ : z ∈ s₀ := (htsub hz).1
      rw [hs₀_eq] at hz₀
      rcases hz₀ with ⟨w₀, hw₀, rfl⟩
      rw [ht_eq] at hz ⊢
      rcases hz with ⟨w₁, hw₁, hzw⟩
      refine ⟨w₁ - w₀, W₁.sub_mem hw₁ (hW₁_eq.symm ▸ hw₀), ?_⟩
      have h1 : x₁ + w₁ = x₀ + w₀ := hzw
      calc
        x₁ + (w₁ - w₀) = (x₁ + w₁) - w₀ := by abel
        _ = (x₀ + w₀) - w₀ := by rw [h1]
        _ = x₀ := by abel
    exact (htsub hx₀_in_t).2

/-- Every discrete `K`-vector space is locally linearly compact, since `{0}` is an open
zero-dimensional (hence linearly compact) `K`-subspace. -/
theorem isLocallyLinearlyCompact_of_discreteTopology [DiscreteTopology V] :
    IsLocallyLinearlyCompact K V := by
  refine isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr ⟨⊥, isOpen_discrete _, ?_⟩
  exact isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance

/-- If `U` is an open `K`-submodule of a topological additive group `V`, then the quotient `V ⧸ U`
carries the discrete topology. -/
theorem discreteTopology_quotient_of_isOpen [IsTopologicalAddGroup V] {U : Submodule K V}
    (hU : IsOpen (U : Set V)) : DiscreteTopology (V ⧸ U) :=
  QuotientAddGroup.discreteTopology (G := V) (N := U.toAddSubgroup) hU

/-- If `U` is an open `K`-subspace of a linearly compact `K`-space `V`, then `V ⧸ U` is
finite-dimensional over `K`. -/
theorem IsLinearlyCompact.finiteDimensional_quotient_of_isOpen [IsLinearlyCompact K V]
    {U : Submodule K V} (hU : IsOpen (U : Set V)) : FiniteDimensional K (V ⧸ U) := by
  have hdisc : DiscreteTopology (V ⧸ U) := discreteTopology_quotient_of_isOpen hU
  have hlc : IsLinearlyCompact K (V ⧸ U) :=
    IsLinearlyCompact.of_surjective U.mkQL U.mkQ_surjective
  exact (@isLinearlyCompact_iff_finiteDimensional_of_discrete K (V ⧸ U) _ _ _ _ hdisc).mp hlc

/-- For a closed `K`-subspace `W` of a Hausdorff linearly topologized topological additive group
`V`, the space `V` is linearly compact if and only if both `W` and `V ⧸ W` are linearly compact. -/
theorem isLinearlyCompact_iff_submodule_and_quotient_of_isClosed [T2Space V]
    [IsTopologicalAddGroup V] [IsLinearTopology K V] {W : Submodule K V}
    (hW : IsClosed (W : Set V)) :
    IsLinearlyCompact K V ↔ IsLinearlyCompact K W ∧ IsLinearlyCompact K (V ⧸ W) := by
  have hT2Q : T2Space (V ⧸ W) := by
    have : IsClosed (W : Set V) := hW
    infer_instance
  have hlinQ : IsLinearTopology K (V ⧸ W) := isLinearTopology_quotient W
  constructor
  · intro hV
    exact ⟨IsLinearlyCompact.submodule_of_isClosed hW,
      IsLinearlyCompact.of_surjective W.mkQL W.mkQ_surjective⟩
  · rintro ⟨hW_lc, hQ_lc⟩
    rw [isLinearlyCompact_iff_coset]
    intro B hB hcoset
    have hclosed_image : ∀ (x : V) (L : Submodule K V), IsClosed (L : Set V) →
        IsClosed (W.mkQ '' ((x + ·) '' (L : Set V))) := by
      intro x L hL
      have hT2L : T2Space (V ⧸ L) := by
        have : IsClosed (L : Set V) := hL
        infer_instance
      have hlinL : IsLinearTopology K (V ⧸ L) := isLinearTopology_quotient L
      let fWL : W →L[K] (V ⧸ L) := L.mkQL.comp W.subtypeL
      have hrange_lc : IsLinearlyCompact K (LinearMap.range (fWL : W →ₗ[K] (V ⧸ L))) :=
        @IsLinearlyCompact.range_continuousLinearMap K W _ _ _ _ (V ⧸ L) _ _ _
          hT2L inferInstance hlinL hW_lc fWL
      have hrange_cl : IsClosed (LinearMap.range (fWL : W →ₗ[K] (V ⧸ L)) : Set (V ⧸ L)) :=
        IsLinearlyCompact.isClosed_submodule hrange_lc
      have hpre : IsClosed (L.mkQ ⁻¹' (LinearMap.range (fWL : W →ₗ[K] (V ⧸ L)) : Set (V ⧸ L))) :=
        hrange_cl.preimage L.continuous_mkQ
      have hWL_eq : L.mkQ ⁻¹' (LinearMap.range (fWL : W →ₗ[K] (V ⧸ L)) : Set (V ⧸ L)) =
          ((W ⊔ L : Submodule K V) : Set V) := by
        ext v
        simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range, Submodule.mem_sup]
        constructor
        · rintro ⟨⟨w, hw⟩, hwv⟩
          have hsub : v - w ∈ L := by
            rw [← Submodule.Quotient.eq]
            exact hwv.symm
          exact ⟨w, hw, v - w, hsub, by abel⟩
        · rintro ⟨w, hw, l, hl, rfl⟩
          refine ⟨⟨w, hw⟩, ?_⟩
          change Submodule.Quotient.mk w = Submodule.Quotient.mk (w + l)
          rw [Submodule.Quotient.eq]
          have hdiff : w - (w + l) = -l := by abel
          rw [hdiff]
          exact L.neg_mem hl
      rw [hWL_eq] at hpre
      rw [← W.isQuotientMap_mkQ.isClosed_preimage]
      have hsat : W.mkQ ⁻¹' (W.mkQ '' ((x + ·) '' (L : Set V))) =
          (x + ·) '' ((W ⊔ L : Submodule K V) : Set V) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Submodule.mem_sup]
        constructor
        · rintro ⟨_, ⟨l, hl, rfl⟩, hv⟩
          have hsub : v - (x + l) ∈ W := (Submodule.Quotient.eq W).mp hv.symm
          refine ⟨v - x, ⟨v - (x + l), hsub, l, hl, by abel⟩, by abel⟩
        · rintro ⟨_, ⟨w, hw, l, hl, rfl⟩, rfl⟩
          refine ⟨x + l, ⟨l, hl, rfl⟩, ?_⟩
          change Submodule.Quotient.mk (x + l) = Submodule.Quotient.mk (x + (w + l))
          rw [Submodule.Quotient.eq]
          have hdiff : (x + l) - (x + (w + l)) = -w := by abel
          rw [hdiff]
          exact W.neg_mem hw
      rw [hsat]
      exact (Homeomorph.addLeft x).isClosedMap _ hpre
    let hisBQ : Filter.IsBasis (fun s ↦ s ∈ B) (fun s ↦ W.mkQ '' s) :=
      { nonempty := B.nonempty
        inter := fun {s₁ s₂} hs₁ hs₂ ↦ by
          rcases B.inter_sets hs₁ hs₂ with ⟨s₃, hs₃, hsub⟩
          exact ⟨s₃, hs₃, (Set.image_mono hsub).trans (Set.image_inter_subset _ _ _)⟩ }
    let BQ := hisBQ.filterBasis
    have hBQ_eq : BQ.filter = Filter.map W.mkQ B.filter := by
      ext u
      simp only [FilterBasis.mem_filter_iff, Filter.mem_map]
      exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hsub⟩ ↦ ⟨s, hs, Set.image_subset_iff.mp hsub⟩,
        fun ⟨s, hs, hsub⟩ ↦ ⟨W.mkQ '' s, ⟨s, hs, rfl⟩, Set.image_subset_iff.mpr hsub⟩⟩
    have hBQ_ne : BQ.filter.NeBot := by rw [hBQ_eq]; exact hB.map _
    have hBQ_aff :
        ∀ u ∈ BQ, IsClosed u ∧ ∃ A : AffineSubspace K (V ⧸ W), (A : Set (V ⧸ W)) = u := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hcoset s hs with ⟨x, L, hL, rfl⟩
      refine ⟨hclosed_image x L hL,
        (AffineSubspace.mk' x L).map W.mkQ.toAffineMap, ?_⟩
      ext q
      simp only [AffineSubspace.coe_map, LinearMap.coe_toAffineMap, Set.mem_image,
        SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, ⟨y - x, hy, by abel⟩, rfl⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨x + l, by simpa using hl, rfl⟩
    rcases hQ_lc.nonempty_sInter_of_filterBasis BQ hBQ_ne hBQ_aff with ⟨q, hq⟩
    rcases W.mkQ_surjective q with ⟨x₀, rfl⟩
    let tW : Set V → Set W := fun s ↦ (fun w : W ↦ x₀ + (w : V)) ⁻¹' s
    have htW_ne : ∀ s ∈ B, (tW s).Nonempty := by
      intro s hs
      have hmem : W.mkQ x₀ ∈ W.mkQ '' s := hq (W.mkQ '' s) ⟨s, hs, rfl⟩
      rcases hmem with ⟨y, hys, hyx⟩
      have hdiff : y - x₀ ∈ W := (Submodule.Quotient.eq W).mp hyx
      refine ⟨⟨y - x₀, hdiff⟩, ?_⟩
      simpa [tW] using hys
    let hisBW : Filter.IsBasis (fun s ↦ s ∈ B) tW :=
      { nonempty := B.nonempty
        inter := fun {s₁ s₂} hs₁ hs₂ ↦ by
          rcases B.inter_sets hs₁ hs₂ with ⟨s₃, hs₃, hsub⟩
          exact ⟨s₃, hs₃, Set.preimage_mono hsub⟩ }
    let BW := hisBW.filterBasis
    have hBW_ne : BW.filter.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set W) ∈ BW.filter := by rw [hbot]; exact Filter.mem_bot
      rcases BW.mem_filter_iff.mp hempty with ⟨_, ⟨s, hs, rfl⟩, hsub⟩
      exact Set.not_nonempty_empty ((htW_ne s hs).mono hsub)
    have hBW_aff : ∀ u ∈ BW, IsClosed u ∧ ∃ A : AffineSubspace K W, (A : Set W) = u := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hcoset s hs with ⟨x, L, hL, rfl⟩
      have hsc : IsClosed ((x + ·) '' (L : Set V)) := (Homeomorph.addLeft x).isClosedMap _ hL
      have hcont : Continuous (fun w : W ↦ x₀ + (w : V)) :=
        continuous_const.add continuous_subtype_val
      rcases htW_ne ((x + ·) '' (L : Set V)) hs with ⟨w₀, hw₀⟩
      refine ⟨hsc.preimage hcont, AffineSubspace.mk' w₀ (L.comap W.subtype), ?_⟩
      ext w
      rcases hw₀ with ⟨l₀, hl₀, hl₀_eq⟩
      have hw₀_eq : x₀ + (w₀ : V) = x + l₀ := hl₀_eq.symm
      constructor
      · intro hw
        have hw' : (w : V) - w₀ ∈ L := hw
        refine ⟨((w : V) - w₀) + l₀, L.add_mem hw' hl₀, ?_⟩
        calc
          x + (((w : V) - w₀) + l₀) = (x + l₀) + ((w : V) - w₀) := by abel
          _ = (x₀ + (w₀ : V)) + ((w : V) - w₀) := by rw [hw₀_eq]
          _ = x₀ + (w : V) := by abel
      · rintro ⟨l, hl, hlw⟩
        have hlw' : x₀ + (w : V) = x + l := hlw.symm
        change (w : V) - w₀ ∈ L
        have hdiff : (w : V) - w₀ = l - l₀ := by
          calc
            (w : V) - w₀ = (x₀ + (w : V)) - (x₀ + (w₀ : V)) := by abel
            _ = (x + l) - (x + l₀) := by rw [hlw', hw₀_eq]
            _ = l - l₀ := by abel
        rw [hdiff]
        exact L.sub_mem hl hl₀
    rcases hW_lc.nonempty_sInter_of_filterBasis BW hBW_ne hBW_aff with ⟨w, hw⟩
    exact ⟨x₀ + (w : V), fun s hs ↦ hw (tW s) ⟨s, hs, rfl⟩⟩

/-- Tychonoff theorem for linearly compact vector spaces: an arbitrary direct product of linearly
compact `K`-spaces is linearly compact. -/
theorem IsLinearlyCompact.pi {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, TopologicalSpace (V i)] [hV : ∀ i, IsLinearlyCompact K (V i)] :
    IsLinearlyCompact K (∀ i, V i) := by
  have hlin : IsLinearTopology K (∀ i, V i) := isLinearTopology_pi
  refine
    { toT2Space := inferInstance
      toIsTopologicalAddGroup := inferInstance
      toIsLinearTopology := hlin
      nonempty_sInter_of_filterBasis := fun B hB haff ↦ ?_ }
  let baseFam : Set (AffineSubspace K (∀ i, V i)) :=
    { A | (A : Set (∀ i, V i)) ∈ B }
  have hbase_ne : ∀ A ∈ baseFam, (A : Set (∀ i, V i)).Nonempty := by
    intro A hA
    exact hB.nonempty_of_mem (B.mem_filter_of_mem hA)
  let good : Set (Set (AffineSubspace K (∀ i, V i))) :=
    { M | baseFam ⊆ M ∧ (∀ A ∈ M, (A : Set (∀ i, V i)).Nonempty) ∧
        ∀ A₁ ∈ M, ∀ A₂ ∈ M, ∃ A₃ ∈ M, A₃ ≤ A₁ ⊓ A₂ }
  have hbase_good : baseFam ∈ good := by
    refine ⟨Set.Subset.rfl, hbase_ne, fun A₁ hA₁ A₂ hA₂ ↦ ?_⟩
    rcases B.inter_sets hA₁ hA₂ with ⟨s₃, hs₃, hsub⟩
    rcases (haff s₃ hs₃).2 with ⟨A₃, rfl⟩
    exact ⟨A₃, hs₃, hsub⟩
  have hzorn : ∃ M, baseFam ⊆ M ∧ Maximal (· ∈ good) M := by
    refine zorn_subset_nonempty good ?_ baseFam hbase_good
    intro C hC hchain ⟨M₀, hM₀⟩
    refine ⟨⋃₀ C, ⟨fun A hA ↦ Set.mem_sUnion_of_mem ((hC hM₀).1 hA) hM₀, ?_, ?_⟩,
      fun M hM ↦ Set.subset_sUnion_of_mem hM⟩
    · rintro A ⟨M, hMC, hAM⟩
      exact (hC hMC).2.1 A hAM
    · rintro A₁ ⟨M₁, hM₁C, hA₁⟩ A₂ ⟨M₂, hM₂C, hA₂⟩
      rcases hchain.total hM₁C hM₂C with h12 | h21
      · rcases (hC hM₂C).2.2 A₁ (h12 hA₁) A₂ hA₂ with ⟨A₃, hA₃, hle⟩
        exact ⟨A₃, Set.mem_sUnion_of_mem hA₃ hM₂C, hle⟩
      · rcases (hC hM₁C).2.2 A₁ hA₁ A₂ (h21 hA₂) with ⟨A₃, hA₃, hle⟩
        exact ⟨A₃, Set.mem_sUnion_of_mem hA₃ hM₁C, hle⟩
  rcases hzorn with ⟨M, hbaseM, hM_max⟩
  have hM_good : M ∈ good := hM_max.prop
  have hM_nonempty : M.Nonempty := by
    rcases B.nonempty with ⟨s₀, hs₀⟩
    rcases (haff s₀ hs₀).2 with ⟨A₀, rfl⟩
    exact ⟨A₀, hbaseM hs₀⟩
  have hM_up : ∀ {A A' : AffineSubspace K (∀ i, V i)}, A ∈ M → A ≤ A' → A' ∈ M := by
    intro A A' hAM hle
    let M' : Set (AffineSubspace K (∀ i, V i)) := { X | ∃ Y ∈ M, Y ≤ X }
    have hMM' : M ⊆ M' := fun Y hY ↦ ⟨Y, hY, le_rfl⟩
    have hM'_good : M' ∈ good := by
      refine ⟨hbaseM.trans hMM', ?_, ?_⟩
      · rintro X ⟨Y, hYM, hYX⟩
        exact (hM_good.2.1 Y hYM).mono hYX
      · rintro X₁ ⟨Y₁, hY₁, hle₁⟩ X₂ ⟨Y₂, hY₂, hle₂⟩
        rcases hM_good.2.2 Y₁ hY₁ Y₂ hY₂ with ⟨Y₃, hY₃, hle₃⟩
        exact ⟨Y₃, hMM' hY₃, hle₃.trans (inf_le_inf hle₁ hle₂)⟩
    have heq : M = M' := hM_max.eq_of_subset hM'_good hMM'
    rw [heq]
    exact ⟨A, hAM, hle⟩
  have hM_inf : ∀ {A₁ A₂ : AffineSubspace K (∀ i, V i)}, A₁ ∈ M → A₂ ∈ M → A₁ ⊓ A₂ ∈ M := by
    intro A₁ A₂ h₁ h₂
    rcases hM_good.2.2 A₁ h₁ A₂ h₂ with ⟨A₃, h₃, hle⟩
    exact hM_up h₃ hle
  let proj : ∀ i, (∀ j, V j) →ₗ[K] V i := fun i ↦ LinearMap.proj i
  have hcoord : ∀ i, ∃ xi : V i, ∀ A ∈ M, xi ∈ closure (proj i '' (A : Set (∀ j, V j))) := by
    intro i
    let s_i : AffineSubspace K (∀ j, V j) → Set (V i) :=
      fun A ↦ closure (proj i '' (A : Set (∀ j, V j)))
    have hisBi : Filter.IsBasis (fun A ↦ A ∈ M) s_i :=
      { nonempty := hM_nonempty
        inter := fun {A₁ A₂} h₁ h₂ ↦ ⟨A₁ ⊓ A₂, hM_inf h₁ h₂,
          Set.subset_inter
            (closure_mono (Set.image_mono (inf_le_left : A₁ ⊓ A₂ ≤ A₁)))
            (closure_mono (Set.image_mono (inf_le_right : A₁ ⊓ A₂ ≤ A₂)))⟩ }
    let Bi := hisBi.filterBasis
    have hBi_ne : Bi.filter.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set (V i)) ∈ Bi.filter := by rw [hbot]; exact Filter.mem_bot
      rcases Bi.mem_filter_iff.mp hempty with ⟨_, ⟨A, hAM, rfl⟩, hsub⟩
      rcases hM_good.2.1 A hAM with ⟨y, hy⟩
      exact hsub (subset_closure ⟨y, hy, rfl⟩)
    have hBi_aff : ∀ u ∈ Bi, IsClosed u ∧ ∃ C : AffineSubspace K (V i), (C : Set (V i)) = u := by
      rintro _ ⟨A, -, rfl⟩
      refine ⟨isClosed_closure, ?_⟩
      change ∃ C : AffineSubspace K (V i),
        (C : Set (V i)) = closure ((A.map (proj i).toAffineMap) : Set (V i))
      exact exists_affineSubspace_closure (A.map (proj i).toAffineMap)
    rcases (hV i).nonempty_sInter_of_filterBasis Bi hBi_ne hBi_aff with ⟨xi, hxi⟩
    exact ⟨xi, fun A hAM ↦ hxi (s_i A) ⟨A, hAM, rfl⟩⟩
  choose x hx using hcoord
  have hcyl_mem : ∀ (i : ι) (U : Submodule K (V i)), IsOpen (U : Set (V i)) →
      (AffineSubspace.mk' (x i) U).comap (proj i).toAffineMap ∈ M := by
    intro i U hU
    set C : AffineSubspace K (∀ j, V j) :=
      (AffineSubspace.mk' (x i) U).comap (proj i).toAffineMap
    have hmeet : ∀ A ∈ M, ((C ⊓ A : AffineSubspace K (∀ j, V j)) : Set (∀ j, V j)).Nonempty := by
      intro A hAM
      have hxi_cl : x i ∈ closure (proj i '' (A : Set (∀ j, V j))) := hx i A hAM
      have hopen_coset : IsOpen ((x i + ·) '' (U : Set (V i))) :=
        (Homeomorph.addLeft (x i)).isOpenMap _ hU
      have hxi_coset : x i ∈ (x i + ·) '' (U : Set (V i)) := ⟨0, U.zero_mem, add_zero (x i)⟩
      rcases mem_closure_iff.mp hxi_cl _ hopen_coset hxi_coset with
        ⟨_, ⟨u, hu, rfl⟩, ⟨y, hyA, hyu⟩⟩
      refine ⟨y, ?_, hyA⟩
      change proj i y - x i ∈ U
      have hyi : proj i y = x i + u := hyu
      have hsub : proj i y - x i = u := by rw [hyi]; abel
      rw [hsub]
      exact hu
    let M' : Set (AffineSubspace K (∀ j, V j)) :=
      { X | ∃ A ∈ M, C ⊓ A ≤ X }
    have hMM' : M ⊆ M' := fun A hAM ↦ ⟨A, hAM, inf_le_right⟩
    have hM'_good : M' ∈ good := by
      refine ⟨hbaseM.trans hMM', ?_, ?_⟩
      · rintro X ⟨A, hAM, hle⟩
        exact (hmeet A hAM).mono hle
      · rintro X₁ ⟨A₁, hA₁, hle₁⟩ X₂ ⟨A₂, hA₂, hle₂⟩
        refine ⟨C ⊓ (A₁ ⊓ A₂), ⟨A₁ ⊓ A₂, hM_inf hA₁ hA₂, le_rfl⟩, ?_⟩
        intro y hy
        exact ⟨hle₁ ⟨hy.1, hy.2.1⟩, hle₂ ⟨hy.1, hy.2.2⟩⟩
    have heq : M = M' := hM_max.eq_of_subset hM'_good hMM'
    rw [heq]
    rcases hM_nonempty with ⟨A₀, hA₀⟩
    exact ⟨A₀, hA₀, inf_le_left⟩
  refine ⟨x, fun s hs ↦ ?_⟩
  rcases haff s hs with ⟨hs_closed, A, rfl⟩
  have hAM : A ∈ M := hbaseM hs
  rw [← hs_closed.closure_eq, mem_closure_iff_nhds]
  intro t ht
  have ht0 : (fun v ↦ x + v) ⁻¹' t ∈ 𝓝 (0 : ∀ i, V i) := by
    have hcont : Continuous (fun v : ∀ i, V i ↦ x + v) := continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using ht)
  have hb := Filter.hasBasis_pi fun i ↦ IsLinearTopology.hasBasis_open_submodule (R := K) (M := V i)
  rw [← nhds_pi] at hb
  rcases hb.mem_iff.mp ht0 with ⟨⟨I, U⟩, ⟨hIfin, hUopen⟩, hsub⟩
  classical
  let Ifin : Finset ι := hIfin.toFinset
  have hmem_fin : ∀ S : Finset ι, (∀ i ∈ S, IsOpen (U i : Set (V i))) →
      ∃ C ∈ M, ∀ y ∈ C, ∀ i ∈ S, y i - x i ∈ U i := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      exact ⟨⊤, hM_up hAM le_top, fun _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    · intro i S _ ih hopenS
      have hi_open : IsOpen (U i : Set (V i)) := hopenS i (Finset.mem_insert_self i S)
      rcases ih (fun j hj ↦ hopenS j (Finset.mem_insert_of_mem hj)) with ⟨CS, hCS, hCS_prop⟩
      let Ci := (AffineSubspace.mk' (x i) (U i)).comap (proj i).toAffineMap
      have hCi : Ci ∈ M := hcyl_mem i (U i) hi_open
      refine ⟨Ci ⊓ CS, hM_inf hCi hCS, fun y hy j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hy.1
      · exact hCS_prop y hy.2 j hjS
  rcases hmem_fin Ifin (fun i hi ↦ hUopen i (hIfin.mem_toFinset.mp hi)) with ⟨C, hCM, hCprop⟩
  rcases hM_good.2.1 (C ⊓ A) (hM_inf hCM hAM) with ⟨y, hyC, hyA⟩
  refine ⟨y, ?_, hyA⟩
  have hyx_mem : y - x ∈ Set.pi I (fun i ↦ (U i : Set (V i))) := by
    intro i hiI
    exact hCprop y hyC i (hIfin.mem_toFinset.mpr hiI)
  have hxt : x + (y - x) ∈ t := hsub hyx_mem
  simpa using hxt

/-- A binary product of linearly compact `K`-spaces is linearly compact. -/
theorem IsLinearlyCompact.prod {V₁ : Type u} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [TopologicalSpace V₁] [IsLinearlyCompact K V₁] [AddCommGroup V₂] [Module K V₂]
    [TopologicalSpace V₂] [IsLinearlyCompact K V₂] : IsLinearlyCompact K (V₁ × V₂) := by
  have hT2 : T2Space (V₁ × V₂) := inferInstance
  have hlin : IsLinearTopology K (V₁ × V₂) := isLinearTopology_prod
  let W : Submodule K (V₁ × V₂) := LinearMap.range (LinearMap.inl K V₁ V₂)
  have hW_closed : IsClosed (W : Set (V₁ × V₂)) := by
    have hW_eq : (W : Set (V₁ × V₂)) = Prod.snd ⁻¹' ({0} : Set V₂) := by
      ext ⟨p₁, p₂⟩
      exact ⟨fun ⟨y, hy⟩ ↦ (Prod.mk.inj hy).2.symm, fun hp₂ ↦ ⟨p₁, Prod.ext rfl hp₂.symm⟩⟩
    rw [hW_eq]
    exact isClosed_singleton.preimage continuous_snd
  have hW_lc : IsLinearlyCompact K W := by
    let inlW : V₁ →L[K] W := (ContinuousLinearMap.inl K V₁ V₂).rangeRestrict
    let elin : V₁ ≃ₗ[K] W :=
      { toLinearMap := inlW.toLinearMap
        invFun := fun w ↦ w.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨v₁, v₂⟩, hw⟩ ↦ by
          rcases hw with ⟨u, hu⟩
          cases hu
          rfl }
    let e : V₁ ≃L[K] W :=
      { toLinearEquiv := elin
        continuous_toFun := inlW.continuous
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    exact IsLinearlyCompact.of_continuousLinearEquiv e
  have hQ_lc : IsLinearlyCompact K ((V₁ × V₂) ⧸ W) := by
    let sndQ : (V₁ × V₂) ⧸ W →L[K] V₂ :=
      W.liftQL (ContinuousLinearMap.snd K V₁ V₂) (by
        rintro _ ⟨v₁, rfl⟩
        rfl)
    let inrQ : V₂ →L[K] (V₁ × V₂) ⧸ W :=
      W.mkQL.comp (ContinuousLinearMap.inr K V₁ V₂)
    let elin : V₂ ≃ₗ[K] (V₁ × V₂) ⧸ W :=
      { toLinearMap := inrQ.toLinearMap
        invFun := sndQ
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ by
          rcases W.mkQ_surjective q with ⟨⟨v₁, v₂⟩, rfl⟩
          change Submodule.Quotient.mk (0, v₂) = Submodule.Quotient.mk (v₁, v₂)
          rw [Submodule.Quotient.eq]
          exact ⟨-v₁, by ext <;> simp⟩ }
    let e : V₂ ≃L[K] (V₁ × V₂) ⧸ W :=
      { toLinearEquiv := elin
        continuous_toFun := inrQ.continuous
        continuous_invFun := sndQ.continuous }
    exact IsLinearlyCompact.of_continuousLinearEquiv e
  exact (isLinearlyCompact_iff_submodule_and_quotient_of_isClosed hW_closed).mpr ⟨hW_lc, hQ_lc⟩

/-- An arbitrary product `ι → K` of copies of a discrete field `K` is linearly compact. -/
theorem IsLinearlyCompact.pi_field {ι : Type*} [TopologicalSpace K] [DiscreteTopology K] :
    IsLinearlyCompact K (ι → K) := by
  have hK : IsLinearlyCompact K K :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  exact IsLinearlyCompact.pi

end P4toP6

end Papers.arxiv_1809_02144
