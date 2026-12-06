module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Topology.Defs.Basic

import Mathlib.Topology.Basic
import Mathlib.Topology.Closure

/-!
# Fixed-Point, Closure/Kernel, and Corule Lattice Theory

This module formalizes the complete-lattice fixed-point theory from Francesco Dagnino's paper
*Coaxioms: flexible coinductive definitions by inference systems* (`arXiv:1808.02943v4`),
covering §3 (*Fixed point semantics for coaxioms*, `fixed-point.tex`) and the lattice-theoretic
portion of §7 (*From coaxioms to corules*, `corules.tex`).

## Main declarations

- **Pre-fixed and post-fixed points**: `preFixedPoints`, `postFixedPoints`, and order-dual
  characterizations alongside `Function.fixedPoints`.
- **Closure and kernel collections**: `IsClosureCollection`, `IsKernelCollection`, duality via
  `OrderDual` and set complements (`isClosureCollection_compl_image_iff`), closure and kernel
  collection properties of pre-fixed and post-fixed points (`isClosureCollection_preFixedPoints`,
  `isKernelCollection_postFixedPoints`), and concrete examples (`Subgroup`, open subsets, closed
  subsets).
- **Closure and kernel operators**: `KernelOperator`, `KernelOperator.toDualEquiv`, bridges to
  `Order.IsIdempotentPosetMonad` and `Order.IsIdempotentPosetComonad`, canonical constructions
  `closureOfCollection` and `kernelOfCollection`, uniqueness theorems
  `closureOfCollection_fixedPoints` and `kernelOfCollection_fixedPoints`, and instantiations to
  subgroup generation, topological interior, and topological closure.
- **Closure/kernel of a monotone map and bounded fixed point**: `closureOfFun`, `kernelOfFun`,
  `le_interiorFixedPoint_postFixed`, generalized induction/coinduction principles `indPrinciple`
  and `coindPrinciple`, `isFixedPt_interiorFixedPoint_of_preFixed`,
  `isFixedPt_closureFixedPoint_of_postFixed`,
  `extendOp`, `restrictOp`, `closureFixedPoint_eq_lfp_extendOp`,
  `interiorFixedPoint_eq_gfp_restrictOp`, and `boundedFixedPoint` with monotonicity, range, and
  extremal-generator specializations (`boundedFixedPoint_top_eq_gfp`,
  `boundedFixedPoint_bot_eq_lfp`).
- **Continuity and iterative characterizations**: `IsChainSeq`, `IsAscendingSeq`, `IsDescendingSeq`,
  `IsUpwardContinuous`, `IsDownwardContinuous`, equivalences with `ωScottContinuous`
  (`isUpwardContinuous_iff_ωScottContinuous`, `isDownwardContinuous_iff_ωScottContinuous_dual`),
  iterate invariance (`interiorFixedPoint_iterate_eq`, `interiorFixedPoint_iInf_iterate_eq`),
  Kleene-style chain formulas (`interiorFixedPoint_eq_iInf_iterate`,
  `closureFixedPoint_eq_iSup_iterate`), and `boundedFixedPoint_eq_iInf_iterate`.
- **Corules bounded fixed point**: `boundedFixedPointFun`, `isFixedPt_boundedFixedPointFun`,
  `boundedFixedPointFun_const`, `boundedFixedPointFun_eq_boundedFixedPoint`, and
  `boundedFixedPointFun_eq_boundedFixedPoint_self`.

## Source correspondence

- `fixed-point.tex` (`arXiv:1808.02943v4`, §3):
  - Preliminaries (`fixed-point.tex:18-28`): `preFixedPoints`, `postFixedPoints`.
  - Definition 3.1: `IsClosureCollection`, `IsKernelCollection`,
    `IsClosureCollection.top_mem`, `IsKernelCollection.bot_mem`.
  - Examples (`fixed-point.tex:46-54`): `isClosureCollection_subgroups`,
    `isKernelCollection_isOpen`, `isClosureCollection_isClosed`,
    `isClosureCollection_compl_image_iff`, `isKernelCollection_compl_image_iff`.
  - Proposition 3.2: `isClosureCollection_preFixedPoints`, `isKernelCollection_postFixedPoints`.
  - Definition 3.3: `ClosureOperator` (Mathlib), `KernelOperator`, `preFixedPoints_closureOperator`,
    `postFixedPoints_closureOperator`, `postFixedPoints_kernelOperator`,
    `preFixedPoints_kernelOperator`.
  - Theorem 3.4: `closureOfCollection`, `fixedPoints_closureOfCollection`,
    `kernelOfCollection`, `fixedPoints_kernelOfCollection`.
  - Theorem 3.5: `closureOfCollection_fixedPoints`, `kernelOfCollection_fixedPoints`,
    `closureOfCollection_subgroups_apply`, `kernelOfCollection_isOpen_apply`,
    `closureOfCollection_isClosed_apply`.
  - Closure/kernel of `F` and `(Ind)`/`(CoInd)` (`fixed-point.tex:153-173`): `closureOfFun`,
    `kernelOfFun`, `indPrinciple`, `coindPrinciple`, `closureFixedPoint_bot_eq_lfp`,
    `interiorFixedPoint_top_eq_gfp`.
  - Proposition 3.6: `isFixedPt_interiorFixedPoint_of_preFixed`,
    `isGreatest_interiorFixedPoint_of_preFixed`, `isFixedPt_closureFixedPoint_of_postFixed`,
    `isLeast_closureFixedPoint_of_postFixed`.
  - Definition 3.7: `boundedFixedPoint`, `isFixedPt_boundedFixedPoint`,
    `isGreatest_boundedFixedPoint`.
  - Proposition 3.8: `boundedFixedPoint_eq_self_of_isFixedPt`, `boundedFixedPoint_mono_gen`,
    `range_boundedFixedPoint`.
  - Proposition 3.9: `boundedFixedPoint_top_eq_gfp`, `boundedFixedPoint_bot_eq_lfp`.
  - Continuity and iterations (`fixed-point.tex:251-256`): `IsChainSeq`, `IsAscendingSeq`,
    `IsDescendingSeq`, `IsUpwardContinuous`, `IsDownwardContinuous`,
    `isUpwardContinuous_iff_ωScottContinuous`, `isDownwardContinuous_iff_ωScottContinuous_dual`,
    `iterate_antitone_of_preFixed`, `iterate_monotone_of_postFixed`.
  - Proposition 3.10: `interiorFixedPoint_iterate_eq`, `interiorFixedPoint_iInf_iterate_eq`.
  - Proposition 3.11: `interiorFixedPoint_eq_iInf_iterate`, `closureFixedPoint_eq_iSup_iterate`.
  - Corollary 3.12: `boundedFixedPoint_eq_iInf_iterate`.
  - Proposition 3.13: `extendOp`, `restrictOp`, `closureFixedPoint_eq_lfp_extendOp`,
    `interiorFixedPoint_eq_gfp_restrictOp`.
- `corules.tex` (`arXiv:1808.02943v4`, §7):
  - Corules lattice theory (`corules.tex:32-58`): `boundedFixedPointFun`,
    `isFixedPt_boundedFixedPointFun`, `boundedFixedPointFun_const`,
    `boundedFixedPointFun_eq_boundedFixedPoint`, `boundedFixedPointFun_eq_boundedFixedPoint_self`.
-/

public section

namespace Papers.arxiv_1808_02943

section PrePostFixedPoints

variable {L : Type*}

/-- The set of pre-fixed points of `F : L → L`, namely `{x | F x ≤ x}`. -/
@[expose] def preFixedPoints [LE L] (F : L → L) : Set L := {x | F x ≤ x}

/-- The set of post-fixed points of `F : L → L`, namely `{x | x ≤ F x}`. -/
@[expose] def postFixedPoints [LE L] (F : L → L) : Set L := {x | x ≤ F x}

/-- Definitional formula for `preFixedPoints`. -/
theorem preFixedPoints_def [LE L] (F : L → L) : preFixedPoints F = {x | F x ≤ x} := by rfl

/-- Definitional formula for `postFixedPoints`. -/
theorem postFixedPoints_def [LE L] (F : L → L) : postFixedPoints F = {x | x ≤ F x} := by rfl

@[simp, grind =]
lemma mem_preFixedPoints_iff [LE L] {F : L → L} {x : L} :
    x ∈ preFixedPoints F ↔ F x ≤ x := Iff.rfl

@[simp, grind =]
lemma mem_postFixedPoints_iff [LE L] {F : L → L} {x : L} :
    x ∈ postFixedPoints F ↔ x ≤ F x := Iff.rfl

/-- An element is a fixed point of `F` iff it is both a pre-fixed point and a post-fixed
point. -/
theorem fixedPoints_eq_pre_inter_post [PartialOrder L] (F : L → L) :
    Function.fixedPoints F = preFixedPoints F ∩ postFixedPoints F := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_inter_iff,
    mem_preFixedPoints_iff, mem_postFixedPoints_iff, le_antisymm_iff]

/-- Pre-fixed points of the dualized map on `Lᵒᵈ` correspond to post-fixed points on `L`. -/
theorem preFixedPoints_toDual [LE L] (F : L → L) :
    preFixedPoints (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) =
      OrderDual.ofDual ⁻¹' postFixedPoints F := by
  ext x
  simp only [mem_preFixedPoints_iff, Function.comp_apply, Set.mem_preimage,
    mem_postFixedPoints_iff]
  rfl

/-- Post-fixed points of the dualized map on `Lᵒᵈ` correspond to pre-fixed points on `L`. -/
theorem postFixedPoints_toDual [LE L] (F : L → L) :
    postFixedPoints (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) =
      OrderDual.ofDual ⁻¹' preFixedPoints F := by
  ext x
  simp only [mem_postFixedPoints_iff, Function.comp_apply, Set.mem_preimage,
    mem_preFixedPoints_iff]
  rfl

end PrePostFixedPoints

section CompleteLatticeFixedPoints

variable {L : Type*} [CompleteLattice L]

/-- Least pre-fixed point `sInf {t | F t ≤ t}` of `F : L → L`. -/
noncomputable def lfp (F : L → L) : L := sInf {t | F t ≤ t}

/-- Greatest post-fixed point `sSup {t | t ≤ F t}` of `F : L → L`. -/
noncomputable def gfp (F : L → L) : L := sSup {t | t ≤ F t}

/-- Definitional formula for `lfp`. -/
theorem lfp_def (F : L → L) : lfp F = sInf {t | F t ≤ t} := by rfl

/-- Definitional formula for `gfp`. -/
theorem gfp_def (F : L → L) : gfp F = sSup {t | t ≤ F t} := by rfl

lemma lfp_le {F : L → L} {x : L} (hx : F x ≤ x) : lfp F ≤ x :=
  sInf_le hx

lemma le_gfp {F : L → L} {x : L} (hx : x ≤ F x) : x ≤ gfp F :=
  le_sSup hx

lemma lfp_mono {F₁ F₂ : L → L} (h : ∀ x, F₁ x ≤ F₂ x) : lfp F₁ ≤ lfp F₂ :=
  sInf_le_sInf fun t ht ↦ (h t).trans ht

lemma gfp_mono {F₁ F₂ : L → L} (h : ∀ x, F₁ x ≤ F₂ x) : gfp F₁ ≤ gfp F₂ :=
  sSup_le_sSup fun t ht ↦ ht.trans (h t)

lemma lfp_eq_orderHom_lfp {F : L → L} (hF : Monotone F) :
    lfp F = (⟨F, hF⟩ : L →o L).lfp :=
  le_antisymm (sInf_le (⟨F, hF⟩ : L →o L).isFixedPt_lfp.le)
    (le_sInf fun _ ht ↦ OrderHom.lfp_le _ ht)

lemma gfp_eq_orderHom_gfp {F : L → L} (hF : Monotone F) :
    gfp F = (⟨F, hF⟩ : L →o L).gfp :=
  le_antisymm (sSup_le fun _ ht ↦ OrderHom.le_gfp _ ht)
    (le_sSup (⟨F, hF⟩ : L →o L).isFixedPt_gfp.ge)

lemma apply_lfp {F : L → L} (hF : Monotone F) : F (lfp F) = lfp F := by
  rw [lfp_eq_orderHom_lfp hF]
  exact (⟨F, hF⟩ : L →o L).isFixedPt_lfp

lemma apply_gfp {F : L → L} (hF : Monotone F) : F (gfp F) = gfp F := by
  rw [gfp_eq_orderHom_gfp hF]
  exact (⟨F, hF⟩ : L →o L).isFixedPt_gfp

end CompleteLatticeFixedPoints

section Collections

variable {L : Type*} [CompleteLattice L]

/-- **Definition 3.1** (`fixed-point.tex:34-40`): a subset `C ⊆ L` of a complete lattice is a
*closure collection* (closure system) if it is closed under arbitrary infima:
`X ⊆ C → sInf X ∈ C`. -/
@[expose] def IsClosureCollection (C : Set L) : Prop :=
  ∀ ⦃X : Set L⦄, X ⊆ C → sInf X ∈ C

/-- Definitional characterization of `IsClosureCollection`. -/
theorem isClosureCollection_def (C : Set L) :
    IsClosureCollection C ↔ ∀ ⦃X : Set L⦄, X ⊆ C → sInf X ∈ C := Iff.rfl

@[simp, grind =]
lemma isClosureCollection_iff (C : Set L) :
    IsClosureCollection C ↔ ∀ ⦃X : Set L⦄, X ⊆ C → sInf X ∈ C := Iff.rfl

/-- A closure collection contains the infimum of any of its subsets. -/
lemma IsClosureCollection.sInf_mem {C : Set L} (hC : IsClosureCollection C) {X : Set L}
    (hX : X ⊆ C) : sInf X ∈ C :=
  hC hX

/-- Every closure collection contains the top element `⊤ = sInf ∅`. -/
theorem IsClosureCollection.top_mem {C : Set L} (hC : IsClosureCollection C) : ⊤ ∈ C := by
  simpa only [sInf_empty] using hC (Set.empty_subset C)

/-- A closure collection is closed under arbitrary indexed infima. -/
lemma IsClosureCollection.iInf_mem {C : Set L} (hC : IsClosureCollection C) {ι : Sort*}
    {f : ι → L} (hf : ∀ i, f i ∈ C) : (⨅ i, f i) ∈ C :=
  hC (Set.range_subset_iff.mpr hf)

/-- A closure collection is closed under binary meets. -/
lemma IsClosureCollection.inf_mem {C : Set L} (hC : IsClosureCollection C) {a b : L}
    (ha : a ∈ C) (hb : b ∈ C) : a ⊓ b ∈ C := by
  simpa only [sInf_pair] using hC (Set.pair_subset ha hb)

/-- **Definition 3.1** (`fixed-point.tex:34-40`): a subset `K ⊆ L` of a complete lattice is a
*kernel collection* (kernel system) if it is closed under arbitrary suprema:
`X ⊆ K → sSup X ∈ K`. -/
@[expose] def IsKernelCollection (K : Set L) : Prop :=
  ∀ ⦃X : Set L⦄, X ⊆ K → sSup X ∈ K

/-- Definitional characterization of `IsKernelCollection`. -/
theorem isKernelCollection_def (K : Set L) :
    IsKernelCollection K ↔ ∀ ⦃X : Set L⦄, X ⊆ K → sSup X ∈ K := Iff.rfl

@[simp, grind =]
lemma isKernelCollection_iff (K : Set L) :
    IsKernelCollection K ↔ ∀ ⦃X : Set L⦄, X ⊆ K → sSup X ∈ K := Iff.rfl

/-- A kernel collection contains the supremum of any of its subsets. -/
lemma IsKernelCollection.sSup_mem {K : Set L} (hK : IsKernelCollection K) {X : Set L}
    (hX : X ⊆ K) : sSup X ∈ K :=
  hK hX

/-- Every kernel collection contains the bottom element `⊥ = sSup ∅`. -/
theorem IsKernelCollection.bot_mem {K : Set L} (hK : IsKernelCollection K) : ⊥ ∈ K := by
  simpa only [sSup_empty] using hK (Set.empty_subset K)

/-- A kernel collection is closed under arbitrary indexed suprema. -/
lemma IsKernelCollection.iSup_mem {K : Set L} (hK : IsKernelCollection K) {ι : Sort*}
    {f : ι → L} (hf : ∀ i, f i ∈ K) : (⨆ i, f i) ∈ K :=
  hK (Set.range_subset_iff.mpr hf)

/-- A kernel collection is closed under binary joins. -/
lemma IsKernelCollection.sup_mem {K : Set L} (hK : IsKernelCollection K) {a b : L}
    (ha : a ∈ K) (hb : b ∈ K) : a ⊔ b ∈ K := by
  simpa only [sSup_pair] using hK (Set.pair_subset ha hb)

/-- A subset of `Lᵒᵈ` is a closure collection iff its preimage in `L` is a kernel collection. -/
theorem isClosureCollection_toDual_iff (C : Set Lᵒᵈ) :
    IsClosureCollection C ↔ IsKernelCollection (OrderDual.toDual ⁻¹' C) := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · have hsub : OrderDual.ofDual ⁻¹' X ⊆ C := fun _ hx ↦ hX hx
    have hs : sInf (OrderDual.ofDual ⁻¹' X) ∈ C := h hsub
    simpa only [Set.mem_preimage, toDual_sSup] using hs
  · have hsub : OrderDual.toDual ⁻¹' X ⊆ OrderDual.toDual ⁻¹' C := fun _ hx ↦ hX hx
    exact h hsub

/-- A subset of `Lᵒᵈ` is a kernel collection iff its preimage in `L` is a closure collection. -/
theorem isKernelCollection_toDual_iff (K : Set Lᵒᵈ) :
    IsKernelCollection K ↔ IsClosureCollection (OrderDual.toDual ⁻¹' K) := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · have hsub : OrderDual.ofDual ⁻¹' X ⊆ K := fun _ hx ↦ hX hx
    have hs : sSup (OrderDual.ofDual ⁻¹' X) ∈ K := h hsub
    simpa only [Set.mem_preimage, toDual_sInf] using hs
  · have hsub : OrderDual.toDual ⁻¹' X ⊆ OrderDual.toDual ⁻¹' K := fun _ hx ↦ hX hx
    have hs : sInf (OrderDual.toDual ⁻¹' X) ∈ OrderDual.toDual ⁻¹' K := h hsub
    exact hs

/-- **Proposition 3.2 (1)** (`fixed-point.tex:57-64`): for a monotone map `F : L → L`, the set of
pre-fixed points `preFixedPoints F` is a closure collection. -/
theorem isClosureCollection_preFixedPoints {F : L → L} (hF : Monotone F) :
    IsClosureCollection (preFixedPoints F) := by
  intro X hX
  rw [mem_preFixedPoints_iff, le_sInf_iff]
  intro x hx
  exact (hF (sInf_le hx)).trans (hX hx)

/-- **Proposition 3.2 (2)** (`fixed-point.tex:57-64`): for a monotone map `F : L → L`, the set of
post-fixed points `postFixedPoints F` is a kernel collection. -/
theorem isKernelCollection_postFixedPoints {F : L → L} (hF : Monotone F) :
    IsKernelCollection (postFixedPoints F) := by
  have hdual : Monotone (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) :=
    fun _ _ h ↦ OrderDual.toDual_le_toDual.mpr (hF (OrderDual.ofDual_le_ofDual.mpr h))
  have hc := isClosureCollection_preFixedPoints hdual
  have heq : OrderDual.toDual ⁻¹' preFixedPoints (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) =
      postFixedPoints F := by
    ext x
    rfl
  rw [isClosureCollection_toDual_iff, heq] at hc
  exact hc

end Collections

section CollectionExamples

/-- The family of underlying sets of subgroups of a group `G` forms a closure collection in the
power-set lattice `Set G`. -/
theorem isClosureCollection_subgroups (G : Type*) [Group G] :
    IsClosureCollection (Set.range ((↑) : Subgroup G → Set G)) := by
  intro X hX
  let S : Set (Subgroup G) := {H : Subgroup G | (H : Set G) ∈ X}
  refine ⟨sInf S, ?_⟩
  rw [Subgroup.coe_sInf]
  ext g
  simp only [Set.mem_iInter, SetLike.mem_coe, S, Set.mem_ofPred_eq]
  refine ⟨fun hg s hs ↦ ?_, fun hg H hH ↦ hg _ hH⟩
  obtain ⟨H, rfl⟩ := hX hs
  exact hg H hs

/-- The family of open sets of a topological space `X` forms a kernel collection in `Set X`. -/
theorem isKernelCollection_isOpen (X : Type*) [TopologicalSpace X] :
    IsKernelCollection {U : Set X | IsOpen U} := fun _ hX ↦
  isOpen_sUnion fun _ ht ↦ hX ht

/-- The family of closed sets of a topological space `X` forms a closure collection in `Set X`. -/
theorem isClosureCollection_isClosed (X : Type*) [TopologicalSpace X] :
    IsClosureCollection {F : Set X | IsClosed F} := fun _ hX ↦
  isClosed_sInter fun _ ht ↦ hX ht

/-- Taking complements in `Set α` turns kernel collections into closure collections. -/
theorem isClosureCollection_compl_image_iff {α : Type*} (K : Set (Set α)) :
    IsClosureCollection (Set.compl '' K) ↔ IsKernelCollection K := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · have hsub : Set.compl '' X ⊆ Set.compl '' K := Set.image_mono hX
    obtain ⟨U, hU, hUeq⟩ := h hsub
    have hs : sInf (Set.compl '' X) = (sSup X)ᶜ := by
      ext a
      simp only [Set.sInf_eq_sInter, Set.mem_sInter, Set.mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, Set.mem_compl_iff, Set.sSup_eq_sUnion,
        Set.mem_sUnion, not_exists, not_and]
      rfl
    have hUeq' : Uᶜ = (sSup X)ᶜ := by
      change Set.compl U = sInf (Set.compl '' X) at hUeq
      exact hUeq.trans hs
    rw [compl_inj_iff] at hUeq'
    exact hUeq' ▸ hU
  · have hmem : (sInf X)ᶜ ∈ K := by
      have hX' : Set.compl '' X ⊆ K := by
        rintro s ⟨t, ht, hts⟩
        obtain ⟨u, hu, hut⟩ := hX ht
        have htu : tᶜ = u := by
          have hut' : uᶜ = t := hut
          rw [← hut', compl_compl]
        change tᶜ = s at hts
        rw [← hts, htu]
        exact hu
      have hs : (sInf X)ᶜ = sSup (Set.compl '' X) := by
        ext a
        simp only [Set.mem_compl_iff, Set.sInf_eq_sInter, Set.mem_sInter, not_forall,
          Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, exists_prop]
        refine ⟨fun ⟨s, hs, has⟩ ↦ ⟨sᶜ, ⟨s, hs, rfl⟩, has⟩,
          fun ⟨s, ⟨t, ht, hts⟩, has⟩ ↦ ⟨t, ht, ?_⟩⟩
        have hmem : a ∈ t.compl := hts ▸ has
        exact hmem
      rw [hs]
      exact h hX'
    exact ⟨(sInf X)ᶜ, hmem, compl_compl (sInf X)⟩

/-- Taking complements in `Set α` turns closure collections into kernel collections. -/
theorem isKernelCollection_compl_image_iff {α : Type*} (C : Set (Set α)) :
    IsKernelCollection (Set.compl '' C) ↔ IsClosureCollection C := by
  have himg : Set.compl '' (Set.compl '' C) = C := by
    ext s
    simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨t, ht, hts⟩, hs⟩ ↦ ?_, fun hs ↦ ⟨sᶜ, ⟨s, hs, rfl⟩, compl_compl s⟩⟩
    change tᶜ = _ at hts
    change _ᶜ = s at hs
    rw [← hs, ← hts, compl_compl]
    exact ht
  rw [← isClosureCollection_compl_image_iff (Set.compl '' C), himg]

end CollectionExamples

section Operators

/-- **Definition 3.3 (2)** (`fixed-point.tex:76-90`): a *kernel operator* (interior operator) on a
preorder `L` is a monotone, deflationary (`k x ≤ x`), and idempotent (`k (k x) = k x`) self-map;
the dual **Definition 3.3 (1)** closure operator is Mathlib's `ClosureOperator L`. -/
structure KernelOperator (L : Type*) [Preorder L] extends L →o L where
  /-- Every element bounds its kernel from above. -/
  kernel_le' : ∀ x, toFun x ≤ x
  /-- Kernels are idempotent. -/
  idempotent' : ∀ x, toFun (toFun x) = toFun x

namespace KernelOperator

section Preorder

variable {L : Type*} [Preorder L]

@[macro_inline]
instance : FunLike (KernelOperator L) L L where
  coe k := k.1
  coe_injective := by
    rintro ⟨⟨f, hf⟩, _, _⟩ ⟨⟨g, hg⟩, _, _⟩ h
    congr

instance : OrderHomClass (KernelOperator L) L L where
  map_rel k _ _ h := k.monotone' h

@[ext]
theorem ext : ∀ k₁ k₂ : KernelOperator L, (∀ x, k₁ x = k₂ x) → k₁ = k₂ :=
  DFunLike.ext

@[gcongr, mono]
theorem monotone (k : KernelOperator L) : Monotone k :=
  k.monotone'

/-- Every element bounds its kernel from above. -/
theorem kernel_le (k : KernelOperator L) (x : L) : k x ≤ x :=
  k.kernel_le' x

@[simp, grind =]
theorem idempotent (k : KernelOperator L) (x : L) : k (k x) = k x :=
  k.idempotent' x

/-- Every `KernelOperator L` satisfies `Order.IsIdempotentPosetComonad`. -/
theorem isIdempotentPosetComonad (k : KernelOperator L) :
    Order.IsIdempotentPosetComonad k :=
  ⟨k.monotone, k.kernel_le, k.idempotent⟩

/-- Build a `KernelOperator L` from an `Order.IsIdempotentPosetComonad` predicate. -/
def ofIdempotentPosetComonad {K : L → L} (hK : Order.IsIdempotentPosetComonad K) :
    KernelOperator L where
  toFun := K
  monotone' := hK.1
  kernel_le' := hK.2.1
  idempotent' := hK.2.2

@[simp, grind =]
lemma ofIdempotentPosetComonad_apply {K : L → L} (hK : Order.IsIdempotentPosetComonad K)
    (x : L) : ofIdempotentPosetComonad hK x = K x := by rfl

/-- Package a `KernelOperator L` as a `ClosureOperator Lᵒᵈ` on the order dual. -/
def toDualClosure (k : KernelOperator L) : ClosureOperator Lᵒᵈ where
  toFun x := OrderDual.toDual (k (OrderDual.ofDual x))
  monotone' _ _ h := OrderDual.toDual_le_toDual.mpr (k.monotone (OrderDual.ofDual_le_ofDual.mpr h))
  le_closure' x := (k.kernel_le (OrderDual.ofDual x) : OrderDual.toDual (OrderDual.ofDual x) ≤ _)
  idempotent' x := congrArg OrderDual.toDual (k.idempotent (OrderDual.ofDual x))

@[simp, grind =]
lemma toDualClosure_apply (k : KernelOperator L) (x : Lᵒᵈ) :
    k.toDualClosure x = OrderDual.toDual (k (OrderDual.ofDual x)) := by rfl

/-- Package a `ClosureOperator Lᵒᵈ` as a `KernelOperator L`. -/
def ofDualClosure (c : ClosureOperator Lᵒᵈ) : KernelOperator L where
  toFun x := OrderDual.ofDual (c (OrderDual.toDual x))
  monotone' _ _ h := OrderDual.ofDual_le_ofDual.mpr (c.monotone (OrderDual.toDual_le_toDual.mpr h))
  kernel_le' x := c.le_closure (OrderDual.toDual x)
  idempotent' x := congrArg OrderDual.ofDual (c.idempotent (OrderDual.toDual x))

@[simp, grind =]
lemma ofDualClosure_apply (c : ClosureOperator Lᵒᵈ) (x : L) :
    ofDualClosure c x = OrderDual.ofDual (c (OrderDual.toDual x)) := by rfl

end Preorder

/-- The identity function as a kernel operator. -/
@[expose, simps!]
def id (L : Type*) [Preorder L] : KernelOperator L where
  toOrderHom := OrderHom.id
  kernel_le' _ := le_rfl
  idempotent' _ := rfl

instance (L : Type*) [Preorder L] : Inhabited (KernelOperator L) := ⟨id L⟩

/-- Equivalence between kernel operators on `L` and closure operators on `Lᵒᵈ`. -/
def toDualEquiv (L : Type*) [Preorder L] : KernelOperator L ≃ ClosureOperator Lᵒᵈ where
  toFun := toDualClosure
  invFun := ofDualClosure
  left_inv _ := ext _ _ fun _ ↦ rfl
  right_inv _ := ClosureOperator.ext _ _ fun _ ↦ rfl

@[simp, grind =]
lemma toDualEquiv_apply {L : Type*} [Preorder L] (k : KernelOperator L) :
    toDualEquiv L k = k.toDualClosure := by rfl

@[simp, grind =]
lemma toDualEquiv_symm_apply {L : Type*} [Preorder L] (c : ClosureOperator Lᵒᵈ) :
    (toDualEquiv L).symm c = ofDualClosure c := by rfl

end KernelOperator

end Operators

section OperatorProperties

variable {L : Type*}

/-- Packaging a `ClosureOperator L` via `Order.IsIdempotentPosetMonad` recovers the original
closure operator. -/
private lemma toClosureOperator_isIdempotentPosetMonad [Preorder L] (c : ClosureOperator L) :
    c.isIdempotentPosetMonad.toClosureOperator = c :=
  ClosureOperator.ext _ _ fun _ ↦ rfl

/-- Packaging a `KernelOperator L` via `Order.IsIdempotentPosetComonad` recovers the original
kernel operator. -/
theorem ofIdempotentPosetComonad_isIdempotentPosetComonad [Preorder L] (k : KernelOperator L) :
    KernelOperator.ofIdempotentPosetComonad k.isIdempotentPosetComonad = k :=
  KernelOperator.ext _ k fun _ ↦ rfl

/-- For a closure operator `c`, its pre-fixed points coincide with its fixed points. -/
theorem preFixedPoints_closureOperator [PartialOrder L] (c : ClosureOperator L) :
    preFixedPoints c = Function.fixedPoints c := by
  ext x
  simp only [mem_preFixedPoints_iff, Function.mem_fixedPoints_iff]
  exact ⟨fun h ↦ le_antisymm h (c.le_closure x), fun h ↦ h.le⟩

/-- For a closure operator `c`, every element is a post-fixed point. -/
theorem postFixedPoints_closureOperator [Preorder L] (c : ClosureOperator L) :
    postFixedPoints c = Set.univ := by
  ext x
  simp only [mem_postFixedPoints_iff, Set.mem_univ, iff_true]
  exact c.le_closure x

/-- For a kernel operator `k`, its post-fixed points coincide with its fixed points. -/
theorem postFixedPoints_kernelOperator [PartialOrder L] (k : KernelOperator L) :
    postFixedPoints k = Function.fixedPoints k := by
  ext x
  simp only [mem_postFixedPoints_iff, Function.mem_fixedPoints_iff]
  exact ⟨fun h ↦ le_antisymm (k.kernel_le x) h, fun h ↦ h.ge⟩

/-- For a kernel operator `k`, every element is a pre-fixed point. -/
theorem preFixedPoints_kernelOperator [Preorder L] (k : KernelOperator L) :
    preFixedPoints k = Set.univ := by
  ext x
  simp only [mem_preFixedPoints_iff, Set.mem_univ, iff_true]
  exact k.kernel_le x

end OperatorProperties

section CanonicalOperators

variable {L : Type*} [CompleteLattice L]

/-- **Theorem 3.4 (1)** (`fixed-point.tex:100-114`): the canonical closure operator induced by a
closure collection `C ⊆ L`, given by `closureOfCollection C hC x = sInf {y ∈ C | x ≤ y}`. -/
def closureOfCollection (C : Set L) (hC : IsClosureCollection C) : ClosureOperator L :=
  ClosureOperator.ofCompletePred (· ∈ C) fun _ hs ↦ hC hs

/-- Evaluation formula `closureOfCollection C hC x = sInf {y ∈ C | x ≤ y}`. -/
theorem closureOfCollection_apply (C : Set L) (hC : IsClosureCollection C) (x : L) :
    closureOfCollection C hC x = sInf {y ∈ C | x ≤ y} := by
  change ⨅ b : {b // x ≤ b ∧ b ∈ C}, (b : L) = sInf {y ∈ C | x ≤ y}
  rw [sInf_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun b ↦ biInf_le (fun y ↦ y) ⟨b.2.2, b.2.1⟩)
  refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
  exact iInf_le (fun b : {b // x ≤ b ∧ b ∈ C} ↦ (b : L)) ⟨y, hy.2, hy.1⟩

/-- **Theorem 3.4 (1)** (`fixed-point.tex:100-114`): the fixed points of
`closureOfCollection C hC` are exactly `C`. -/
theorem fixedPoints_closureOfCollection (C : Set L) (hC : IsClosureCollection C) :
    Function.fixedPoints (closureOfCollection C hC) = C := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  exact ((closureOfCollection C hC).isClosed_iff).symm

/-- **Theorem 3.4 (2)** (`fixed-point.tex:100-114`): the canonical kernel operator induced by a
kernel collection `K ⊆ L`, given by `kernelOfCollection K hK x = sSup {y ∈ K | y ≤ x}`. -/
noncomputable def kernelOfCollection (K : Set L) (hK : IsKernelCollection K) :
    KernelOperator L where
  toFun x := sSup {y ∈ K | y ≤ x}
  monotone' _ _ h := sSup_le_sSup fun _ ⟨hyK, hyx⟩ ↦ ⟨hyK, hyx.trans h⟩
  kernel_le' _ := sSup_le fun _ ⟨_, hyx⟩ ↦ hyx
  idempotent' x := by
    apply le_antisymm
    · exact sSup_le fun _ ⟨_, hy⟩ ↦ hy
    · exact le_sSup (⟨hK fun _ ⟨hyK, _⟩ ↦ hyK, le_rfl⟩ :
        sSup {y ∈ K | y ≤ x} ∈ {y ∈ K | y ≤ sSup {y ∈ K | y ≤ x}})

/-- Evaluation formula `kernelOfCollection K hK x = sSup {y ∈ K | y ≤ x}`. -/
@[simp, grind =]
theorem kernelOfCollection_apply (K : Set L) (hK : IsKernelCollection K) (x : L) :
    kernelOfCollection K hK x = sSup {y ∈ K | y ≤ x} := by rfl

/-- **Theorem 3.4 (2)** (`fixed-point.tex:100-114`): the fixed points of
`kernelOfCollection K hK` are exactly `K`. -/
theorem fixedPoints_kernelOfCollection (K : Set L) (hK : IsKernelCollection K) :
    Function.fixedPoints (kernelOfCollection K hK) = K := by
  ext x
  rw [Function.mem_fixedPoints_iff, kernelOfCollection_apply]
  refine ⟨fun hx ↦ hx ▸ hK fun _ ⟨hyK, _⟩ ↦ hyK, fun hx ↦ ?_⟩
  exact le_antisymm (sSup_le fun _ ⟨_, hyx⟩ ↦ hyx) (le_sSup ⟨hx, le_rfl⟩)

/-- The fixed points of a closure operator `c` form a closure collection. -/
theorem isClosureCollection_fixedPoints_closureOperator (c : ClosureOperator L) :
    IsClosureCollection (Function.fixedPoints c) := by
  rw [← preFixedPoints_closureOperator c]
  exact isClosureCollection_preFixedPoints c.monotone

/-- **Theorem 3.5 (1)** (`fixed-point.tex:132-138`): every closure operator `c` is uniquely
determined by its fixed points: `closureOfCollection (Function.fixedPoints c) ... = c`. -/
theorem closureOfCollection_fixedPoints (c : ClosureOperator L) :
    closureOfCollection (Function.fixedPoints c)
      (isClosureCollection_fixedPoints_closureOperator c) = c := by
  refine ClosureOperator.ext_isClosed _ _ fun x ↦ ?_
  change x ∈ Function.fixedPoints c ↔ c.IsClosed x
  rw [Function.mem_fixedPoints_iff]
  exact c.isClosed_iff.symm

/-- The fixed points of a kernel operator `k` form a kernel collection. -/
theorem isKernelCollection_fixedPoints_kernelOperator (k : KernelOperator L) :
    IsKernelCollection (Function.fixedPoints k) := by
  rw [← postFixedPoints_kernelOperator k]
  exact isKernelCollection_postFixedPoints k.monotone

/-- **Theorem 3.5 (2)** (`fixed-point.tex:132-138`): every kernel operator `k` is uniquely
determined by its fixed points: `kernelOfCollection (Function.fixedPoints k) ... = k`. -/
theorem kernelOfCollection_fixedPoints (k : KernelOperator L) :
    kernelOfCollection (Function.fixedPoints k)
      (isKernelCollection_fixedPoints_kernelOperator k) = k := by
  refine KernelOperator.ext _ _ fun x ↦ ?_
  rw [kernelOfCollection_apply]
  refine le_antisymm (sSup_le fun y ⟨hyk, hyx⟩ ↦ ?_) (le_sSup ⟨k.idempotent x, k.kernel_le x⟩)
  rw [Function.mem_fixedPoints_iff] at hyk
  exact hyk ▸ k.monotone hyx

/-- On `Set G`, the closure operator induced by `Subgroup G` computes `Subgroup.closure`. -/
theorem closureOfCollection_subgroups_apply (G : Type*) [Group G] (X : Set G) :
    closureOfCollection _ (isClosureCollection_subgroups G) X = (Subgroup.closure X : Set G) := by
  rw [closureOfCollection_apply]
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le ⟨⟨Subgroup.closure X, rfl⟩, Subgroup.subset_closure⟩
  · rintro S ⟨⟨H, rfl⟩, hXH⟩
    exact (Subgroup.closure_le H).mpr hXH

/-- On `Set X`, the kernel operator induced by open sets computes `interior`. -/
theorem kernelOfCollection_isOpen_apply (X : Type*) [TopologicalSpace X] (A : Set X) :
    kernelOfCollection _ (isKernelCollection_isOpen X) A = interior A := by
  rw [kernelOfCollection_apply]
  refine le_antisymm (sSup_le fun U ⟨hU, hUA⟩ ↦ interior_maximal hUA hU) ?_
  exact le_sSup ⟨isOpen_interior, interior_subset⟩

/-- On `Set X`, the closure operator induced by closed sets computes `closure`. -/
theorem closureOfCollection_isClosed_apply (X : Type*) [TopologicalSpace X] (A : Set X) :
    closureOfCollection _ (isClosureCollection_isClosed X) A = closure A := by
  rw [closureOfCollection_apply]
  refine le_antisymm (sInf_le ⟨isClosed_closure, subset_closure⟩) (le_sInf ?_)
  rintro F ⟨hF, hAF⟩
  exact closure_minimal hAF hF

end CanonicalOperators

section MonotoneClosureKernel

variable {L : Type*} [CompleteLattice L]

/-- For a monotone map `F : L → L`, `Order.closureFixedPoint F γ` is a pre-fixed point of `F`. -/
private lemma closureFixedPoint_preFixed {F : L → L} (hF : Monotone F) (γ : L) :
    F (Order.closureFixedPoint F γ) ≤ Order.closureFixedPoint F γ :=
  Order.le_closureFixedPoint_iff.mpr fun _ hγt ht ↦
    (hF (Order.closureFixedPoint_le hγt ht)).trans ht

/-- For a monotone map `F : L → L`, `Order.closureFixedPoint F` is idempotent. -/
@[simp, grind =]
theorem closureFixedPoint_idem {F : L → L} (hF : Monotone F) (γ : L) :
    Order.closureFixedPoint F (Order.closureFixedPoint F γ) = Order.closureFixedPoint F γ :=
  le_antisymm
    (Order.closureFixedPoint_le le_rfl (closureFixedPoint_preFixed hF γ))
    (Order.le_closureFixedPoint F _)

/-- The closure operator associated with a monotone map `F : L → L`, with underlying function
`Order.closureFixedPoint F`. -/
def closureOfFun (F : L → L) (hF : Monotone F) : ClosureOperator L where
  toFun := Order.closureFixedPoint F
  monotone' := Order.closureFixedPoint_mono F
  le_closure' := Order.le_closureFixedPoint F
  idempotent' := closureFixedPoint_idem hF

@[simp, grind =]
lemma closureOfFun_apply (F : L → L) (hF : Monotone F) (x : L) :
    closureOfFun F hF x = Order.closureFixedPoint F x := by rfl

/-- `closureOfFun F hF` coincides with `closureOfCollection` on `preFixedPoints F`. -/
theorem closureOfFun_eq_closureOfCollection (F : L → L) (hF : Monotone F) :
    closureOfFun F hF =
      closureOfCollection (preFixedPoints F) (isClosureCollection_preFixedPoints hF) := by
  refine ClosureOperator.ext _ _ fun x ↦ ?_
  rw [closureOfFun_apply, closureOfCollection_apply, Order.closureFixedPoint_def]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, mem_preFixedPoints_iff, and_comm]

/-- For a monotone map `F : L → L`, `Order.interiorFixedPoint F β` is a post-fixed point of `F`. -/
theorem le_interiorFixedPoint_postFixed {F : L → L} (hF : Monotone F) (β : L) :
    Order.interiorFixedPoint F β ≤ F (Order.interiorFixedPoint F β) :=
  Order.interiorFixedPoint_le_iff.mpr fun _ htβ ht ↦
    ht.trans (hF (Order.le_interiorFixedPoint htβ ht))

/-- For a monotone map `F : L → L`, `Order.interiorFixedPoint F` is idempotent. -/
@[simp, grind =]
theorem interiorFixedPoint_idem {F : L → L} (hF : Monotone F) (β : L) :
    Order.interiorFixedPoint F (Order.interiorFixedPoint F β) = Order.interiorFixedPoint F β :=
  le_antisymm
    (Order.interiorFixedPoint_le F _)
    (Order.le_interiorFixedPoint le_rfl (le_interiorFixedPoint_postFixed hF β))

/-- The kernel operator associated with a monotone map `F : L → L`, with underlying function
`Order.interiorFixedPoint F`. -/
def kernelOfFun (F : L → L) (hF : Monotone F) : KernelOperator L where
  toFun := Order.interiorFixedPoint F
  monotone' := Order.interiorFixedPoint_mono F
  kernel_le' := Order.interiorFixedPoint_le F
  idempotent' := interiorFixedPoint_idem hF

@[simp, grind =]
lemma kernelOfFun_apply (F : L → L) (hF : Monotone F) (x : L) :
    kernelOfFun F hF x = Order.interiorFixedPoint F x := by rfl

/-- `kernelOfFun F hF` coincides with `kernelOfCollection` on `postFixedPoints F`. -/
theorem kernelOfFun_eq_kernelOfCollection (F : L → L) (hF : Monotone F) :
    kernelOfFun F hF =
      kernelOfCollection (postFixedPoints F) (isKernelCollection_postFixedPoints hF) := by
  refine KernelOperator.ext _ _ fun x ↦ ?_
  rw [kernelOfFun_apply, kernelOfCollection_apply, Order.interiorFixedPoint_def]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, mem_postFixedPoints_iff, and_comm]

/-- Generalized induction principle `(Ind)`: if `x` is a pre-fixed point of `F` above `γ`, then
`Order.closureFixedPoint F γ ≤ x`. -/
theorem indPrinciple {F : L → L} {γ x : L} (hx : F x ≤ x) (hγ : γ ≤ x) :
    Order.closureFixedPoint F γ ≤ x :=
  Order.closureFixedPoint_le hγ hx

/-- Generalized coinduction principle `(CoInd)`: if `x` is a post-fixed point of `F` below `β`,
then `x ≤ Order.interiorFixedPoint F β`. -/
theorem coindPrinciple {F : L → L} {β x : L} (hx : x ≤ F x) (hβ : x ≤ β) :
    x ≤ Order.interiorFixedPoint F β :=
  Order.le_interiorFixedPoint hβ hx

/-- Specialization of `Order.closureFixedPoint` at `⊥` equals `lfp F`. -/
theorem closureFixedPoint_bot_eq_lfp (F : L → L) :
    Order.closureFixedPoint F ⊥ = lfp F := by
  rw [Order.closureFixedPoint_def, lfp_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, bot_le, true_and]

/-- Specialization of `Order.closureFixedPoint` at `⊥` equals `OrderHom.lfp` for monotone `F`. -/
theorem closureFixedPoint_bot_eq_orderHom_lfp {F : L → L} (hF : Monotone F) :
    Order.closureFixedPoint F ⊥ = (⟨F, hF⟩ : L →o L).lfp :=
  (closureFixedPoint_bot_eq_lfp F).trans (lfp_eq_orderHom_lfp hF)

/-- Specialization of `Order.interiorFixedPoint` at `⊤` equals `gfp F`. -/
theorem interiorFixedPoint_top_eq_gfp (F : L → L) :
    Order.interiorFixedPoint F ⊤ = gfp F := by
  rw [Order.interiorFixedPoint_def, gfp_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, le_top, true_and]

/-- Specialization of `Order.interiorFixedPoint` at `⊤` equals `OrderHom.gfp` for monotone `F`. -/
theorem interiorFixedPoint_top_eq_orderHom_gfp {F : L → L} (hF : Monotone F) :
    Order.interiorFixedPoint F ⊤ = (⟨F, hF⟩ : L →o L).gfp :=
  (interiorFixedPoint_top_eq_gfp F).trans (gfp_eq_orderHom_gfp hF)

/-- **Proposition 3.6 (1)** (`fixed-point.tex:177-183`): if `β` is a pre-fixed point of a monotone
map `F`, then `Order.interiorFixedPoint F β` is a fixed point of `F`. -/
theorem isFixedPt_interiorFixedPoint_of_preFixed {F : L → L} (hF : Monotone F) {β : L}
    (hβ : F β ≤ β) : Function.IsFixedPt F (Order.interiorFixedPoint F β) := by
  have hpost : Order.interiorFixedPoint F β ≤ F (Order.interiorFixedPoint F β) :=
    le_interiorFixedPoint_postFixed hF β
  have hle : F (Order.interiorFixedPoint F β) ≤ β :=
    (hF (Order.interiorFixedPoint_le F β)).trans hβ
  have hpost' : F (Order.interiorFixedPoint F β) ≤ F (F (Order.interiorFixedPoint F β)) :=
    hF hpost
  exact le_antisymm (coindPrinciple hpost' hle) hpost

/-- **Proposition 3.6 (1)** (`fixed-point.tex:177-183`): if `β` is a pre-fixed point of a monotone
map `F`, then `Order.interiorFixedPoint F β` is the greatest fixed point of `F` below `β`. -/
theorem isGreatest_interiorFixedPoint_of_preFixed {F : L → L} (hF : Monotone F) {β : L}
    (hβ : F β ≤ β) :
    IsGreatest {x ∈ Function.fixedPoints F | x ≤ β} (Order.interiorFixedPoint F β) :=
  ⟨⟨isFixedPt_interiorFixedPoint_of_preFixed hF hβ, Order.interiorFixedPoint_le F β⟩,
    fun _ ⟨hxf, hxβ⟩ ↦ coindPrinciple hxf.symm.le hxβ⟩

/-- For a monotone map `F` and pre-fixed point `β`, `Order.interiorFixedPoint F β` coincides with
`OrderHom.prevFixed`. -/
theorem interiorFixedPoint_eq_prevFixed {F : L → L} (hF : Monotone F) {β : L} (hβ : F β ≤ β) :
    Order.interiorFixedPoint F β = ((⟨F, hF⟩ : L →o L).prevFixed β hβ : L) := by
  refine le_antisymm ?_ ?_
  · exact Subtype.coe_le_coe.mpr <| OrderHom.le_prevFixed _ hβ
      (y := ⟨_, isFixedPt_interiorFixedPoint_of_preFixed hF hβ⟩) (Order.interiorFixedPoint_le F β)
  · exact coindPrinciple ((⟨F, hF⟩ : L →o L).prevFixed β hβ).2.symm.le
      (OrderHom.prevFixed_le _ hβ)

/-- **Proposition 3.6 (2)** (`fixed-point.tex:177-183`): if `γ` is a post-fixed point of a monotone
map `F`, then `Order.closureFixedPoint F γ` is a fixed point of `F`. -/
theorem isFixedPt_closureFixedPoint_of_postFixed {F : L → L} (hF : Monotone F) {γ : L}
    (hγ : γ ≤ F γ) : Function.IsFixedPt F (Order.closureFixedPoint F γ) := by
  have hpre : F (Order.closureFixedPoint F γ) ≤ Order.closureFixedPoint F γ :=
    closureFixedPoint_preFixed hF γ
  have hge : γ ≤ F (Order.closureFixedPoint F γ) :=
    hγ.trans (hF (Order.le_closureFixedPoint F γ))
  have hpre' : F (F (Order.closureFixedPoint F γ)) ≤ F (Order.closureFixedPoint F γ) :=
    hF hpre
  exact le_antisymm hpre (indPrinciple hpre' hge)

/-- **Proposition 3.6 (2)** (`fixed-point.tex:177-183`): if `γ` is a post-fixed point of a monotone
map `F`, then `Order.closureFixedPoint F γ` is the least fixed point of `F` above `γ`. -/
theorem isLeast_closureFixedPoint_of_postFixed {F : L → L} (hF : Monotone F) {γ : L}
    (hγ : γ ≤ F γ) :
    IsLeast {x ∈ Function.fixedPoints F | γ ≤ x} (Order.closureFixedPoint F γ) :=
  ⟨⟨isFixedPt_closureFixedPoint_of_postFixed hF hγ, Order.le_closureFixedPoint F γ⟩,
    fun _ ⟨hxf, hγx⟩ ↦ indPrinciple hxf.le hγx⟩

/-- For a monotone map `F` and post-fixed point `γ`, `Order.closureFixedPoint F γ` coincides with
`OrderHom.nextFixed`. -/
theorem closureFixedPoint_eq_nextFixed {F : L → L} (hF : Monotone F) {γ : L} (hγ : γ ≤ F γ) :
    Order.closureFixedPoint F γ = ((⟨F, hF⟩ : L →o L).nextFixed γ hγ : L) := by
  refine le_antisymm ?_ ?_
  · exact indPrinciple ((⟨F, hF⟩ : L →o L).nextFixed γ hγ).2.le (OrderHom.le_nextFixed _ hγ)
  · exact Subtype.coe_le_coe.mpr <| OrderHom.nextFixed_le _ hγ
      (y := ⟨_, isFixedPt_closureFixedPoint_of_postFixed hF hγ⟩) (Order.le_closureFixedPoint F γ)

/-- **Proposition 3.13 (1)** (`fixed-point.tex:339-347`): the extended operator
`extendOp F γ x := F x ⊔ γ`. -/
noncomputable def extendOp (F : L → L) (γ x : L) : L := F x ⊔ γ

/-- Definitional formula for `extendOp`. -/
theorem extendOp_def (F : L → L) (γ x : L) : extendOp F γ x = F x ⊔ γ := by rfl

@[simp, grind =]
lemma extendOp_apply (F : L → L) (γ x : L) : extendOp F γ x = F x ⊔ γ := by rfl

/-- If `F` is monotone, then `extendOp F γ` is monotone. -/
lemma monotone_extendOp {F : L → L} (hF : Monotone F) (γ : L) : Monotone (extendOp F γ) :=
  fun _ _ h ↦ sup_le_sup_right (hF h) γ

/-- **Proposition 3.13 (2)** (`fixed-point.tex:339-347`): the restricted operator
`restrictOp F β x := F x ⊓ β`. -/
noncomputable def restrictOp (F : L → L) (β x : L) : L := F x ⊓ β

/-- Definitional formula for `restrictOp`. -/
theorem restrictOp_def (F : L → L) (β x : L) : restrictOp F β x = F x ⊓ β := by rfl

@[simp, grind =]
lemma restrictOp_apply (F : L → L) (β x : L) : restrictOp F β x = F x ⊓ β := by rfl

/-- If `F` is monotone, then `restrictOp F β` is monotone. -/
lemma monotone_restrictOp {F : L → L} (hF : Monotone F) (β : L) : Monotone (restrictOp F β) :=
  fun _ _ h ↦ inf_le_inf_right β (hF h)

/-- **Proposition 3.13 (1)** (`fixed-point.tex:339-347`): `Order.closureFixedPoint F γ` equals the
least fixed point `lfp (extendOp F γ)`. -/
theorem closureFixedPoint_eq_lfp_extendOp (F : L → L) (γ : L) :
    Order.closureFixedPoint F γ = lfp (extendOp F γ) := by
  rw [Order.closureFixedPoint_def, lfp_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, extendOp_apply, sup_le_iff, and_comm]

/-- **Proposition 3.13 (2)** (`fixed-point.tex:339-347`): `Order.interiorFixedPoint F β` equals
the greatest fixed point `gfp (restrictOp F β)`. -/
theorem interiorFixedPoint_eq_gfp_restrictOp (F : L → L) (β : L) :
    Order.interiorFixedPoint F β = gfp (restrictOp F β) := by
  rw [Order.interiorFixedPoint_def, gfp_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, restrictOp_apply, le_inf_iff, and_comm]

end MonotoneClosureKernel

section BoundedFixedPoint

variable {L : Type*} [CompleteLattice L]

/-- **Definition 3.7** (`fixed-point.tex:194-197`): the *bounded fixed point* of `F : L → L`
generated by `γ : L`,
`boundedFixedPoint F γ = Order.interiorFixedPoint F (Order.closureFixedPoint F γ)`. -/
def boundedFixedPoint (F : L → L) (γ : L) : L :=
  Order.interiorFixedPoint F (Order.closureFixedPoint F γ)

/-- Definitional formula for `boundedFixedPoint`. -/
theorem boundedFixedPoint_def (F : L → L) (γ : L) :
    boundedFixedPoint F γ = Order.interiorFixedPoint F (Order.closureFixedPoint F γ) := by rfl

/-- Every bounded fixed point `boundedFixedPoint F γ` lies below `Order.closureFixedPoint F γ`. -/
theorem boundedFixedPoint_le_closureFixedPoint (F : L → L) (γ : L) :
    boundedFixedPoint F γ ≤ Order.closureFixedPoint F γ :=
  Order.interiorFixedPoint_le F _

/-- For a monotone map `F : L → L`, `boundedFixedPoint F γ` is a fixed point of `F`. -/
theorem isFixedPt_boundedFixedPoint {F : L → L} (hF : Monotone F) (γ : L) :
    Function.IsFixedPt F (boundedFixedPoint F γ) :=
  isFixedPt_interiorFixedPoint_of_preFixed hF (closureFixedPoint_preFixed hF γ)

/-- For a monotone map `F : L → L`, `boundedFixedPoint F γ` is the greatest fixed point of `F`
below `Order.closureFixedPoint F γ`. -/
theorem isGreatest_boundedFixedPoint {F : L → L} (hF : Monotone F) (γ : L) :
    IsGreatest {x ∈ Function.fixedPoints F | x ≤ Order.closureFixedPoint F γ}
      (boundedFixedPoint F γ) :=
  isGreatest_interiorFixedPoint_of_preFixed hF (closureFixedPoint_preFixed hF γ)

/-- Bounded coinduction principle: if `x ≤ F x` and `x ≤ Order.closureFixedPoint F γ`, then
`x ≤ boundedFixedPoint F γ`. -/
theorem boundedCoinduction {F : L → L} {γ x : L} (hx_post : x ≤ F x)
    (hx_le : x ≤ Order.closureFixedPoint F γ) : x ≤ boundedFixedPoint F γ :=
  coindPrinciple hx_post hx_le

/-- **Proposition 3.8 (1)** (`fixed-point.tex:209-214`): every fixed point of `F` is its own
bounded fixed point. -/
theorem boundedFixedPoint_eq_self_of_isFixedPt {F : L → L} {z : L}
    (hz : Function.IsFixedPt F z) : boundedFixedPoint F z = z := by
  have hcl : Order.closureFixedPoint F z = z :=
    le_antisymm (indPrinciple hz.le le_rfl) (Order.le_closureFixedPoint F z)
  rw [boundedFixedPoint_def, hcl]
  exact le_antisymm (Order.interiorFixedPoint_le F z) (coindPrinciple hz.symm.le le_rfl)

/-- **Proposition 3.8 (2)** (`fixed-point.tex:209-214`): the map `γ ↦ boundedFixedPoint F γ` is
monotone in the generator `γ`. -/
@[mono]
theorem boundedFixedPoint_mono_gen (F : L → L) : Monotone (boundedFixedPoint F) :=
  (Order.interiorFixedPoint_mono F).comp (Order.closureFixedPoint_mono F)

/-- **Proposition 3.8** (`fixed-point.tex:209-214, 224-226`): for a monotone map `F : L → L`, the
range of `boundedFixedPoint F` is `Function.fixedPoints F`. -/
theorem range_boundedFixedPoint {F : L → L} (hF : Monotone F) :
    Set.range (boundedFixedPoint F) = Function.fixedPoints F := by
  ext z
  exact ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ isFixedPt_boundedFixedPoint hF γ,
    fun hz ↦ ⟨z, boundedFixedPoint_eq_self_of_isFixedPt hz⟩⟩

/-- **Proposition 3.9 (1)** (`fixed-point.tex:231-236`): `boundedFixedPoint F ⊤` equals the
greatest fixed point `gfp F`. -/
theorem boundedFixedPoint_top_eq_gfp (F : L → L) :
    boundedFixedPoint F ⊤ = gfp F := by
  rw [boundedFixedPoint_def, Order.closureFixedPoint_top, interiorFixedPoint_top_eq_gfp]

/-- **Proposition 3.9 (2)** (`fixed-point.tex:231-236`): for a monotone map `F : L → L`,
`boundedFixedPoint F ⊥` equals the least fixed point `lfp F`. -/
theorem boundedFixedPoint_bot_eq_lfp {F : L → L} (hF : Monotone F) :
    boundedFixedPoint F ⊥ = lfp F := by
  have hlfp_fix : Function.IsFixedPt F (lfp F) :=
    (lfp_eq_orderHom_lfp hF).symm ▸ (⟨F, hF⟩ : L →o L).isFixedPt_lfp
  rw [boundedFixedPoint_def, closureFixedPoint_bot_eq_lfp]
  exact le_antisymm (Order.interiorFixedPoint_le F _)
    (coindPrinciple hlfp_fix.symm.le le_rfl)

end BoundedFixedPoint

section ChainsAndContinuity

variable {L : Type*}

/-- A sequence `c : ℕ → L` is a *chain* (`IsChainSeq`) if any two terms are comparable. -/
@[expose] def IsChainSeq [LE L] (c : ℕ → L) : Prop :=
  ∀ i j : ℕ, c i ≤ c j ∨ c j ≤ c i

/-- Definitional characterization of `IsChainSeq`. -/
theorem isChainSeq_def [LE L] (c : ℕ → L) :
    IsChainSeq c ↔ ∀ i j : ℕ, c i ≤ c j ∨ c j ≤ c i := Iff.rfl

@[simp, grind =]
lemma isChainSeq_iff [LE L] (c : ℕ → L) :
    IsChainSeq c ↔ ∀ i j : ℕ, c i ≤ c j ∨ c j ≤ c i := Iff.rfl

/-- `IsChainSeq c` is equivalent to `Set.range c` being a chain for `(· ≤ ·)`. -/
theorem isChainSeq_iff_isChain_range [Preorder L] (c : ℕ → L) :
    IsChainSeq c ↔ IsChain (· ≤ ·) (Set.range c) := by
  refine ⟨fun hc x hx y hy _ ↦ ?_, fun hc i j ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hc i j
  · by_cases h : c i = c j
    · exact Or.inl h.le
    · exact hc ⟨i, rfl⟩ ⟨j, rfl⟩ h

/-- A sequence `c : ℕ → L` is *ascending* if `c i ≤ c (i + 1)` for all `i : ℕ`. -/
@[expose] def IsAscendingSeq [LE L] (c : ℕ → L) : Prop :=
  ∀ i : ℕ, c i ≤ c (i + 1)

/-- Definitional characterization of `IsAscendingSeq`. -/
theorem isAscendingSeq_def [LE L] (c : ℕ → L) :
    IsAscendingSeq c ↔ ∀ i : ℕ, c i ≤ c (i + 1) := Iff.rfl

@[simp, grind =]
lemma isAscendingSeq_iff [LE L] (c : ℕ → L) :
    IsAscendingSeq c ↔ ∀ i : ℕ, c i ≤ c (i + 1) := Iff.rfl

/-- In a preorder, `IsAscendingSeq c` is equivalent to `Monotone c`. -/
theorem isAscendingSeq_iff_monotone [Preorder L] (c : ℕ → L) :
    IsAscendingSeq c ↔ Monotone c :=
  ⟨fun h ↦ monotone_nat_of_le_succ h, fun h i ↦ h (Nat.le_succ i)⟩

/-- Every ascending sequence in a preorder is a chain. -/
theorem IsAscendingSeq.isChainSeq [Preorder L] {c : ℕ → L} (hc : IsAscendingSeq c) :
    IsChainSeq c := fun i j ↦ by
  have hm := (isAscendingSeq_iff_monotone c).mp hc
  exact (le_total i j).imp (fun h ↦ hm h) (fun h ↦ hm h)

/-- A sequence `c : ℕ → L` is *descending* if `c (i + 1) ≤ c i` for all `i : ℕ`. -/
@[expose] def IsDescendingSeq [LE L] (c : ℕ → L) : Prop :=
  ∀ i : ℕ, c (i + 1) ≤ c i

/-- Definitional characterization of `IsDescendingSeq`. -/
theorem isDescendingSeq_def [LE L] (c : ℕ → L) :
    IsDescendingSeq c ↔ ∀ i : ℕ, c (i + 1) ≤ c i := Iff.rfl

@[simp, grind =]
lemma isDescendingSeq_iff [LE L] (c : ℕ → L) :
    IsDescendingSeq c ↔ ∀ i : ℕ, c (i + 1) ≤ c i := Iff.rfl

/-- In a preorder, `IsDescendingSeq c` is equivalent to `Antitone c`. -/
theorem isDescendingSeq_iff_antitone [Preorder L] (c : ℕ → L) :
    IsDescendingSeq c ↔ Antitone c :=
  ⟨fun h ↦ antitone_nat_of_succ_le h, fun h i ↦ h (Nat.le_succ i)⟩

/-- Every descending sequence in a preorder is a chain. -/
theorem IsDescendingSeq.isChainSeq [Preorder L] {c : ℕ → L} (hc : IsDescendingSeq c) :
    IsChainSeq c := fun i j ↦ by
  have ha := (isDescendingSeq_iff_antitone c).mp hc
  rcases le_total i j with hij | hji
  · exact Or.inr (ha hij)
  · exact Or.inl (ha hji)

/-- A map `F : L → L` on a complete lattice is *upward continuous* if it preserves suprema of all
countable chains `c : ℕ → L`. -/
@[expose] def IsUpwardContinuous [CompleteLattice L] (F : L → L) : Prop :=
  ∀ c : ℕ → L, IsChainSeq c → F (⨆ i, c i) = ⨆ i, F (c i)

/-- Definitional characterization of `IsUpwardContinuous`. -/
theorem isUpwardContinuous_def [CompleteLattice L] (F : L → L) :
    IsUpwardContinuous F ↔ ∀ c : ℕ → L, IsChainSeq c → F (⨆ i, c i) = ⨆ i, F (c i) := Iff.rfl

@[simp, grind =]
lemma isUpwardContinuous_iff [CompleteLattice L] (F : L → L) :
    IsUpwardContinuous F ↔ ∀ c : ℕ → L, IsChainSeq c → F (⨆ i, c i) = ⨆ i, F (c i) := Iff.rfl

/-- A map `F : L → L` on a complete lattice is *downward continuous* if it preserves infima of all
countable chains `c : ℕ → L`. -/
@[expose] def IsDownwardContinuous [CompleteLattice L] (F : L → L) : Prop :=
  ∀ c : ℕ → L, IsChainSeq c → F (⨅ i, c i) = ⨅ i, F (c i)

/-- Definitional characterization of `IsDownwardContinuous`. -/
theorem isDownwardContinuous_def [CompleteLattice L] (F : L → L) :
    IsDownwardContinuous F ↔ ∀ c : ℕ → L, IsChainSeq c → F (⨅ i, c i) = ⨅ i, F (c i) := Iff.rfl

@[simp, grind =]
lemma isDownwardContinuous_iff [CompleteLattice L] (F : L → L) :
    IsDownwardContinuous F ↔ ∀ c : ℕ → L, IsChainSeq c → F (⨅ i, c i) = ⨅ i, F (c i) := Iff.rfl

/-- `F` is downward continuous iff its dualization on `Lᵒᵈ` is upward continuous. -/
theorem isDownwardContinuous_iff_isUpwardContinuous_toDual [CompleteLattice L] (F : L → L) :
    IsDownwardContinuous F ↔ IsUpwardContinuous (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) := by
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc' : IsChainSeq (OrderDual.ofDual ∘ c) :=
      fun i j ↦ (hc i j).symm.imp
        (fun hij ↦ OrderDual.ofDual_le_ofDual.mpr hij)
        (fun hij ↦ OrderDual.ofDual_le_ofDual.mpr hij)
    have hF := h (OrderDual.ofDual ∘ c) hc'
    have h1 : OrderDual.ofDual (⨆ i, c i) = ⨅ i, OrderDual.ofDual (c i) := rfl
    have h2 : (⨆ i, (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) (c i)) =
        OrderDual.toDual (⨅ i, F (OrderDual.ofDual (c i))) := rfl
    change OrderDual.toDual (F (OrderDual.ofDual (⨆ i, c i))) =
      ⨆ i, (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) (c i)
    rw [h1, h2]
    exact congrArg OrderDual.toDual hF
  · have hc' : IsChainSeq (OrderDual.toDual ∘ c) :=
      fun i j ↦ (hc i j).symm.imp
        (fun hij ↦ OrderDual.toDual_le_toDual.mpr hij)
        (fun hij ↦ OrderDual.toDual_le_toDual.mpr hij)
    have hF := h (OrderDual.toDual ∘ c) hc'
    have h1 : OrderDual.toDual (⨅ i, c i) = ⨆ i, OrderDual.toDual (c i) := rfl
    have h2 : (⨆ i, (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) ((OrderDual.toDual ∘ c) i)) =
        OrderDual.toDual (⨅ i, F (c i)) := rfl
    have hF' := congrArg OrderDual.ofDual hF
    change OrderDual.ofDual
        (OrderDual.toDual (F (OrderDual.ofDual (⨆ i, OrderDual.toDual (c i))))) =
      OrderDual.ofDual (⨆ i, (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) ((OrderDual.toDual ∘ c) i))
      at hF'
    rw [h2, OrderDual.ofDual_toDual, ← h1] at hF'
    simpa only [OrderDual.ofDual_toDual] using hF'

/-- Every upward continuous map on a complete lattice is monotone. -/
theorem IsUpwardContinuous.monotone [CompleteLattice L] {F : L → L}
    (hF : IsUpwardContinuous F) : Monotone F := by
  intro x y hxy
  let c : ℕ → L := fun n ↦ if n = 0 then x else y
  have hc : IsChainSeq c := fun i j ↦ by
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp [c, hxy]
  have hsup : (⨆ i, c i) = y := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le 1 (by simp [c]))
    rcases i with _ | _ <;> simp [c, hxy]
  have hFsup : (⨆ i, F (c i)) = F x ⊔ F y := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup_of_le 0 (by simp [c]))
      (le_iSup_of_le 1 (by simp [c])))
    rcases i with _ | _ <;> simp [c]
  have heq := hF c hc
  rw [hsup, hFsup] at heq
  exact le_sup_left.trans heq.symm.le

/-- Every downward continuous map on a complete lattice is monotone. -/
theorem IsDownwardContinuous.monotone [CompleteLattice L] {F : L → L}
    (hF : IsDownwardContinuous F) : Monotone F := by
  have hdual := (isDownwardContinuous_iff_isUpwardContinuous_toDual F).mp hF
  have hm := hdual.monotone
  intro x y hxy
  exact OrderDual.toDual_le_toDual.mp (hm (OrderDual.toDual_le_toDual.mpr hxy))

private lemma ωSup_eq_iSup_of_completeLattice [CompleteLattice L]
    (c : OmegaCompletePartialOrder.Chain L) :
    OmegaCompletePartialOrder.ωSup c = ⨆ i, c i := by
  refine le_antisymm (OmegaCompletePartialOrder.ωSup_le c _ (le_iSup c))
    (iSup_le fun i ↦ OmegaCompletePartialOrder.le_ωSup c i)

/-- On a complete lattice, upward continuity (`IsUpwardContinuous F`) is equivalent to
`OmegaCompletePartialOrder.ωScottContinuous F`. -/
theorem isUpwardContinuous_iff_ωScottContinuous [CompleteLattice L] (F : L → L) :
    IsUpwardContinuous F ↔ OmegaCompletePartialOrder.ωScottContinuous F := by
  refine ⟨fun hF ↦ ?_, fun hF c hc ↦ ?_⟩
  · have hmono : Monotone F := hF.monotone
    refine OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c ↦ ?_⟩
    have hc_seq : IsChainSeq c := fun i j ↦
      (le_total i j).imp (fun h ↦ c.monotone h) (fun h ↦ c.monotone h)
    rw [ωSup_eq_iSup_of_completeLattice, ωSup_eq_iSup_of_completeLattice]
    exact hF c hc_seq
  · let b : ℕ → L := Nat.rec (c 0) fun n acc ↦ acc ⊔ c (n + 1)
    have hb_succ : ∀ n, b n ≤ b (n + 1) := fun _ ↦ le_sup_left
    have hb_mono : Monotone b := monotone_nat_of_le_succ hb_succ
    have hc_le_b : ∀ n, c n ≤ b n := by
      intro n
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_sup_right
    have hb_mem : ∀ n, ∃ k : ℕ, b n = c k := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        have hstep : b (n + 1) = c k ⊔ c (n + 1) := by
          change b n ⊔ c (n + 1) = c k ⊔ c (n + 1)
          rw [hk]
        rw [hstep]
        rcases hc k (n + 1) with hle | hle
        · exact ⟨n + 1, sup_eq_right.mpr hle⟩
        · exact ⟨k, sup_eq_left.mpr hle⟩
    have hsup_eq : (⨆ n, b n) = ⨆ i, c i := by
      refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_mono hc_le_b)
      obtain ⟨k, hk⟩ := hb_mem n
      exact hk ▸ le_iSup c k
    have hFsup_eq : (⨆ n, F (b n)) = ⨆ i, F (c i) := by
      refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_mono fun n ↦ hF.monotone (hc_le_b n))
      obtain ⟨k, hk⟩ := hb_mem n
      exact hk ▸ le_iSup (fun i ↦ F (c i)) k
    let ch : OmegaCompletePartialOrder.Chain L := ⟨⟨b, hb_mono⟩⟩
    have hmap := hF.map_ωSup ch
    rw [ωSup_eq_iSup_of_completeLattice, ωSup_eq_iSup_of_completeLattice] at hmap
    have hch : (⨆ i, ch i) = ⨆ n, b n := rfl
    have hchF : (⨆ i, (ch.map ⟨F, hF.monotone⟩) i) = ⨆ n, F (b n) := rfl
    rw [hch, hchF, hsup_eq, hFsup_eq] at hmap
    exact hmap

/-- On a complete lattice, downward continuity (`IsDownwardContinuous F`) is equivalent to
`OmegaCompletePartialOrder.ωScottContinuous` of the dualized map on `Lᵒᵈ`. -/
theorem isDownwardContinuous_iff_ωScottContinuous_dual [CompleteLattice L] (F : L → L) :
    IsDownwardContinuous F ↔
      OmegaCompletePartialOrder.ωScottContinuous (OrderDual.toDual ∘ F ∘ OrderDual.ofDual) :=
  (isDownwardContinuous_iff_isUpwardContinuous_toDual F).trans
    (isUpwardContinuous_iff_ωScottContinuous _)

/-- For a monotone map `F` and a pre-fixed point `β`, `n ↦ F^[n] β` is antitone. -/
theorem iterate_antitone_of_preFixed [CompleteLattice L] {F : L → L} (hF : Monotone F) {β : L}
    (hβ : F β ≤ β) : Antitone (fun n : ℕ ↦ F^[n] β) :=
  hF.antitone_iterate_of_map_le hβ

/-- For a monotone map `F` and a pre-fixed point `β`, `n ↦ F^[n] β` is a descending chain. -/
theorem iterate_isDescendingSeq_of_preFixed [CompleteLattice L] {F : L → L} (hF : Monotone F)
    {β : L} (hβ : F β ≤ β) : IsDescendingSeq (fun n : ℕ ↦ F^[n] β) :=
  (isDescendingSeq_iff_antitone _).mpr (iterate_antitone_of_preFixed hF hβ)

/-- For a monotone map `F` and a pre-fixed point `β`, `n ↦ F^[n] β` is a chain sequence. -/
theorem iterate_isChainSeq_of_preFixed [CompleteLattice L] {F : L → L} (hF : Monotone F) {β : L}
    (hβ : F β ≤ β) : IsChainSeq (fun n : ℕ ↦ F^[n] β) :=
  (iterate_isDescendingSeq_of_preFixed hF hβ).isChainSeq

/-- For a monotone map `F` and a post-fixed point `γ`, `n ↦ F^[n] γ` is monotone. -/
theorem iterate_monotone_of_postFixed [CompleteLattice L] {F : L → L} (hF : Monotone F) {γ : L}
    (hγ : γ ≤ F γ) : Monotone (fun n : ℕ ↦ F^[n] γ) :=
  hF.monotone_iterate_of_le_map hγ

/-- For a monotone map `F` and a post-fixed point `γ`, `n ↦ F^[n] γ` is an ascending chain. -/
theorem iterate_isAscendingSeq_of_postFixed [CompleteLattice L] {F : L → L} (hF : Monotone F)
    {γ : L} (hγ : γ ≤ F γ) : IsAscendingSeq (fun n : ℕ ↦ F^[n] γ) :=
  (isAscendingSeq_iff_monotone _).mpr (iterate_monotone_of_postFixed hF hγ)

/-- For a monotone map `F` and a post-fixed point `γ`, `n ↦ F^[n] γ` is a chain sequence. -/
theorem iterate_isChainSeq_of_postFixed [CompleteLattice L] {F : L → L} (hF : Monotone F) {γ : L}
    (hγ : γ ≤ F γ) : IsChainSeq (fun n : ℕ ↦ F^[n] γ) :=
  (iterate_isAscendingSeq_of_postFixed hF hγ).isChainSeq

end ChainsAndContinuity

section IterativeCharacterizations

variable {L : Type*} [CompleteLattice L]

/-- **Proposition 3.10 (1)** (`fixed-point.tex:258-264`): for a monotone map `F` and a pre-fixed
point `β`, `Order.interiorFixedPoint F (F^[n] β)` is constant in `n` and equals
`Order.interiorFixedPoint F β`. -/
theorem interiorFixedPoint_iterate_eq {F : L → L} (hF : Monotone F) {β : L} (hβ : F β ≤ β)
    (n : ℕ) :
    Order.interiorFixedPoint F (F^[n] β) = Order.interiorFixedPoint F β := by
  have hanti := iterate_antitone_of_preFixed hF hβ
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle_step : F^[n + 1] β ≤ F^[n] β := hanti (Nat.le_succ n)
    have hle_ker : Order.interiorFixedPoint F (F^[n] β) ≤ F^[n + 1] β := by
      have hpost := le_interiorFixedPoint_postFixed hF (F^[n] β)
      have hmono := hF (Order.interiorFixedPoint_le F (F^[n] β))
      rw [Function.iterate_succ_apply']
      exact hpost.trans hmono
    have h1 : Order.interiorFixedPoint F (F^[n] β) ≤ Order.interiorFixedPoint F (F^[n + 1] β) :=
      coindPrinciple (le_interiorFixedPoint_postFixed hF (F^[n] β)) hle_ker
    have h2 : Order.interiorFixedPoint F (F^[n + 1] β) ≤ Order.interiorFixedPoint F (F^[n] β) :=
      Order.interiorFixedPoint_mono F hle_step
    exact (le_antisymm h1 h2).symm.trans ih

/-- **Proposition 3.10 (2)** (`fixed-point.tex:258-264`): for a monotone map `F` and a pre-fixed
point `β`, `Order.interiorFixedPoint F (⨅ n : ℕ, F^[n] β) = Order.interiorFixedPoint F β`. -/
theorem interiorFixedPoint_iInf_iterate_eq {F : L → L} (hF : Monotone F) {β : L}
    (hβ : F β ≤ β) :
    Order.interiorFixedPoint F (⨅ n : ℕ, F^[n] β) = Order.interiorFixedPoint F β := by
  have hle_all : Order.interiorFixedPoint F β ≤ ⨅ n : ℕ, F^[n] β := by
    refine le_iInf fun n ↦ ?_
    rw [← interiorFixedPoint_iterate_eq hF hβ n]
    exact Order.interiorFixedPoint_le F (F^[n] β)
  have h1 : Order.interiorFixedPoint F β ≤ Order.interiorFixedPoint F (⨅ n : ℕ, F^[n] β) :=
    coindPrinciple (le_interiorFixedPoint_postFixed hF β) hle_all
  have h2 : Order.interiorFixedPoint F (⨅ n : ℕ, F^[n] β) ≤ Order.interiorFixedPoint F β :=
    Order.interiorFixedPoint_mono F (iInf_le_of_le 0 le_rfl)
  exact le_antisymm h2 h1

/-- **Proposition 3.11 (2)** (`fixed-point.tex:291-297`): Kleene-style iterative formula for
`Order.closureFixedPoint`: if `F` is monotone and upward continuous and `γ ≤ F γ`, then
`Order.closureFixedPoint F γ = ⨆ n : ℕ, F^[n] γ`. -/
theorem closureFixedPoint_eq_iSup_iterate {F : L → L} (hF : Monotone F) {γ : L} (hγ : γ ≤ F γ)
    (hcont : IsUpwardContinuous F) :
    Order.closureFixedPoint F γ = ⨆ n : ℕ, F^[n] γ := by
  have hchain : IsChainSeq (fun n : ℕ ↦ F^[n] γ) := iterate_isChainSeq_of_postFixed hF hγ
  have hF_sup : F (⨆ n : ℕ, F^[n] γ) ≤ ⨆ n : ℕ, F^[n] γ := by
    rw [hcont _ hchain]
    refine iSup_le fun n ↦ ?_
    rw [← Function.iterate_succ_apply' F n γ]
    exact le_iSup (fun m : ℕ ↦ F^[m] γ) (n + 1)
  have hγ_le_sup : γ ≤ ⨆ n : ℕ, F^[n] γ := le_iSup_of_le 0 le_rfl
  refine le_antisymm (indPrinciple hF_sup hγ_le_sup) (iSup_le fun n ↦ ?_)
  induction n with
  | zero => exact Order.le_closureFixedPoint F γ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hF ih).trans (closureFixedPoint_preFixed hF γ)

/-- **Proposition 3.11 (1)** (`fixed-point.tex:291-297`): Kleene-style iterative formula for
`Order.interiorFixedPoint`: if `F` is monotone and downward continuous and `F β ≤ β`, then
`Order.interiorFixedPoint F β = ⨅ n : ℕ, F^[n] β`. -/
theorem interiorFixedPoint_eq_iInf_iterate {F : L → L} (hF : Monotone F) {β : L} (hβ : F β ≤ β)
    (hcont : IsDownwardContinuous F) :
    Order.interiorFixedPoint F β = ⨅ n : ℕ, F^[n] β := by
  have hchain : IsChainSeq (fun n : ℕ ↦ F^[n] β) := iterate_isChainSeq_of_preFixed hF hβ
  have h_le_Finf : (⨅ n : ℕ, F^[n] β) ≤ F (⨅ n : ℕ, F^[n] β) := by
    rw [hcont _ hchain]
    refine le_iInf fun n ↦ ?_
    rw [← Function.iterate_succ_apply' F n β]
    exact iInf_le (fun m : ℕ ↦ F^[m] β) (n + 1)
  have hinf_le_β : (⨅ n : ℕ, F^[n] β) ≤ β := iInf_le_of_le 0 le_rfl
  refine le_antisymm (le_iInf fun n ↦ ?_) (coindPrinciple h_le_Finf hinf_le_β)
  induction n with
  | zero => exact Order.interiorFixedPoint_le F β
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (le_interiorFixedPoint_postFixed hF β).trans (hF ih)

/-- Bridge to Mathlib's `fixedPoints.lfp_eq_sSup_iterate`: for an upward continuous `F : L → L`,
`lfp F = ⨆ n : ℕ, F^[n] ⊥`. -/
theorem lfp_eq_iSup_iterate {F : L → L} (hcont : IsUpwardContinuous F) :
    lfp F = ⨆ n : ℕ, F^[n] ⊥ := by
  have hω := (isUpwardContinuous_iff_ωScottContinuous F).mp hcont
  rw [lfp_eq_orderHom_lfp hcont.monotone]
  exact fixedPoints.lfp_eq_sSup_iterate ⟨F, hcont.monotone⟩ hω

/-- Bridge to Mathlib's `fixedPoints.gfp_eq_sInf_iterate`: for a downward continuous `F : L → L`,
`gfp F = ⨅ n : ℕ, F^[n] ⊤`. -/
theorem gfp_eq_iInf_iterate {F : L → L} (hcont : IsDownwardContinuous F) :
    gfp F = ⨅ n : ℕ, F^[n] ⊤ := by
  have hω := (isDownwardContinuous_iff_ωScottContinuous_dual F).mp hcont
  rw [gfp_eq_orderHom_gfp hcont.monotone]
  exact fixedPoints.gfp_eq_sInf_iterate ⟨F, hcont.monotone⟩ hω

/-- **Corollary 3.12** (`fixed-point.tex:309-312`): iterative characterization of the bounded
fixed point: if `F` is monotone and downward continuous, then
`boundedFixedPoint F γ = ⨅ n : ℕ, F^[n] (Order.closureFixedPoint F γ)`. -/
theorem boundedFixedPoint_eq_iInf_iterate {F : L → L} (hF : Monotone F)
    (hcont : IsDownwardContinuous F) (γ : L) :
    boundedFixedPoint F γ = ⨅ n : ℕ, F^[n] (Order.closureFixedPoint F γ) :=
  interiorFixedPoint_eq_iInf_iterate hF (closureFixedPoint_preFixed hF γ) hcont

end IterativeCharacterizations

section Corules

variable {L : Type*} [CompleteLattice L]

/-- Lattice-level *bounded fixed point of `F` generated by a monotone map `G`* from **§7**
(`corules.tex:32-58`, distinct from Definition 7.1 `InferenceSystem.genCorules`):
`boundedFixedPointFun F G = Order.interiorFixedPoint F (lfp (F ⊔ G))`. -/
noncomputable def boundedFixedPointFun (F G : L → L) : L :=
  Order.interiorFixedPoint F (lfp (F ⊔ G))

/-- Definitional formula for `boundedFixedPointFun`. -/
theorem boundedFixedPointFun_def (F G : L → L) :
    boundedFixedPointFun F G = Order.interiorFixedPoint F (lfp (F ⊔ G)) := by rfl

/-- For monotone maps `F, G : L → L`, `boundedFixedPointFun F G` is a fixed point of `F`
(`corules.tex:32-40`). -/
theorem isFixedPt_boundedFixedPointFun {F G : L → L} (hF : Monotone F) (hG : Monotone G) :
    Function.IsFixedPt F (boundedFixedPointFun F G) := by
  have hlfp : (F ⊔ G) (lfp (F ⊔ G)) = lfp (F ⊔ G) :=
    apply_lfp (hF.sup hG)
  have hpre : F (lfp (F ⊔ G)) ≤ lfp (F ⊔ G) :=
    le_sup_left.trans hlfp.le
  exact isFixedPt_interiorFixedPoint_of_preFixed hF hpre

/-- For monotone maps `F, G : L → L`, `boundedFixedPointFun F G` is the greatest fixed point of
`F` below `lfp (F ⊔ G)`. -/
theorem isGreatest_boundedFixedPointFun {F G : L → L} (hF : Monotone F) (hG : Monotone G) :
    IsGreatest {x ∈ Function.fixedPoints F | x ≤ lfp (F ⊔ G)}
      (boundedFixedPointFun F G) := by
  have hpre : F (lfp (F ⊔ G)) ≤ lfp (F ⊔ G) :=
    le_sup_left.trans (apply_lfp (hF.sup hG)).le
  exact isGreatest_interiorFixedPoint_of_preFixed hF hpre

/-- Lattice-level bounded coinduction principle for monotone maps `(F, G)` (`corules.tex:45-52`,
distinct from Definition 7.1 `InferenceSystem.genCorules`): if `x ≤ F x` and `x ≤ lfp (F ⊔ G)`,
then `x ≤ boundedFixedPointFun F G`. -/
theorem boundedCoinductionFun {F G : L → L} {x : L} (hx_post : x ≤ F x)
    (hx_le : x ≤ lfp (F ⊔ G)) : x ≤ boundedFixedPointFun F G :=
  coindPrinciple hx_post hx_le

/-- When `G` is the constant function `fun _ ↦ γ`, `boundedFixedPointFun F (fun _ ↦ γ)` equals
`boundedFixedPoint F γ`. -/
theorem boundedFixedPointFun_const (F : L → L) (γ : L) :
    boundedFixedPointFun F (fun _ ↦ γ) = boundedFixedPoint F γ := by
  have hfun : (F ⊔ fun _ ↦ γ) = extendOp F γ := rfl
  rw [boundedFixedPointFun_def, boundedFixedPoint_def, hfun, closureFixedPoint_eq_lfp_extendOp]

/-- `boundedFixedPointFun F G` equals `boundedFixedPoint F (lfp (F ⊔ G))`. -/
theorem boundedFixedPointFun_eq_boundedFixedPoint {F G : L → L} (hF : Monotone F)
    (hG : Monotone G) :
    boundedFixedPointFun F G = boundedFixedPoint F (lfp (F ⊔ G)) := by
  have hpre : F (lfp (F ⊔ G)) ≤ lfp (F ⊔ G) :=
    le_sup_left.trans (apply_lfp (hF.sup hG)).le
  have hcl : Order.closureFixedPoint F (lfp (F ⊔ G)) = lfp (F ⊔ G) :=
    le_antisymm (indPrinciple hpre le_rfl) (Order.le_closureFixedPoint F _)
  rw [boundedFixedPointFun_def, boundedFixedPoint_def, hcl]

/-- Every corule bounded fixed point is also generated by itself as a single-element coaxiom
generator: `boundedFixedPointFun F G = boundedFixedPoint F (boundedFixedPointFun F G)`. -/
theorem boundedFixedPointFun_eq_boundedFixedPoint_self {F G : L → L} (hF : Monotone F)
    (hG : Monotone G) :
    boundedFixedPointFun F G = boundedFixedPoint F (boundedFixedPointFun F G) :=
  (boundedFixedPoint_eq_self_of_isFixedPt (isFixedPt_boundedFixedPointFun hF hG)).symm

end Corules

end Papers.arxiv_1808_02943
