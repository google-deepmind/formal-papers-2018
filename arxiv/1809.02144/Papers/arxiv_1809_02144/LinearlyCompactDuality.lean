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

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Papers.arxiv_1809_02144.LinearlyCompact

import Mathlib.Data.Finset.Basic

/-!
# Linearly Compact Spaces: Projective Limits, Open Mapping, and Lefschetz Duality

This module continues the development of linearly compact `K`-vector spaces in Lean with
standard axioms, formalizing properties `(P7)`–`(P11)` and the direct-sum splitting of locally
linearly compact vector spaces over open linearly compact subspaces.

## Main declarations

* `Papers.arxiv_1809_02144.ProjectiveSystem`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.InvLim`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.isLinearlyCompact_invLim`,
  `Papers.arxiv_1809_02144.canonicalSystemEquiv`: projective limits of linearly compact
  `K`-spaces and inverse-limit representation by finite-dimensional discrete quotients (`(P7)`).
* `Papers.arxiv_1809_02144.IsLinearlyCompact.completeSpace`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.completeSpace_of_isUniformAddGroup`: completeness
  of linearly compact `K`-spaces (`(P8)`).
* `Papers.arxiv_1809_02144.IsLinearlyCompact.isOpenMap_range`,
  `Papers.arxiv_1809_02144.ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact`: open mapping
  theorem onto the range (`(P9)`).
* `Papers.arxiv_1809_02144.DiscreteDual`, `Papers.arxiv_1809_02144.lefschetzEval`,
  `Papers.arxiv_1809_02144.lefschetzEvalEquiv`,
  `Papers.arxiv_1809_02144.lefschetzDiscreteEquiv`,
  `Papers.arxiv_1809_02144.lefschetzDiscreteContinuousEquiv`: Lefschetz duality between linearly
  compact and discrete `K`-vector spaces (`(P10)`).
* `Papers.arxiv_1809_02144.IsLinearlyCompact.exists_continuousLinearEquiv_pi`,
  `Papers.arxiv_1809_02144.IsLinearlyCompact.exists_continuousLinearEquiv_pi'`: product
  representation `V ≃L[K] (ι → K)` (`(P11)`).
* `Papers.arxiv_1809_02144.openSubmoduleProdQuotientEquiv`,
  `Papers.arxiv_1809_02144.IsLocallyLinearlyCompact.exists_prod_equiv`: topological direct-sum
  splitting `V ≃L[K] U × (V ⧸ U)` for an open linearly compact subspace.

## Source correspondence

* `arXiv:1809.02144v1`, Section 2.1, `(P7)`–`(P11)`:
  - `(P7)` `ProjectiveSystem`, `ProjectiveSystem.InvLim`,
    `ProjectiveSystem.isLinearlyCompact_invLim`, `canonicalSystem`, `canonicalSystemEquiv`
  - `(P8)` `IsLinearlyCompact.completeSpace`,
    `IsLinearlyCompact.completeSpace_of_isUniformAddGroup`
  - `(P9)` `IsLinearlyCompact.isOpenMap_range`,
    `ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact`
  - `(P10)` `DiscreteDual`, `DiscreteDual.isLinearlyCompact`, `lefschetzEval`,
    `lefschetzEvalEquiv`, `lefschetzDiscreteEquiv`, `lefschetzDiscreteContinuousEquiv`
  - `(P11)` `IsLinearlyCompact.exists_continuousLinearEquiv_pi`,
    `IsLinearlyCompact.exists_continuousLinearEquiv_pi'`
* `arXiv:1809.02144v1`, Section 4.2, open subspace splitting:
  `openSubmoduleProdQuotientEquiv`, `IsLocallyLinearlyCompact.exists_prod_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Pointwise

namespace Papers.arxiv_1809_02144

universe u v w

/-! ### Properties `(P7)`–`(P9)`: Projective Limits, Completeness, and Open Mapping -/

/-- A projective (inverse) system of topological `K`-vector spaces over a preordered index set `I`,
with continuous `K`-linear transition maps `map hij : obj j →L[K] obj i` for `i ≤ j`. -/
structure ProjectiveSystem (K : Type v) (I : Type w) [Field K] [Preorder I] where
  /-- The indexed family of carrier types. -/
  obj : I → Type u
  /-- Additive group structure on each object. -/
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  /-- `K`-vector space structure on each object. -/
  [module : ∀ i, Module K (obj i)]
  /-- Topology on each object. -/
  [topologicalSpace : ∀ i, TopologicalSpace (obj i)]
  /-- Continuous `K`-linear transition map for `i ≤ j`. -/
  map : ∀ ⦃i j : I⦄, i ≤ j → (obj j →L[K] obj i)
  /-- Identity law for transition maps. -/
  map_refl : ∀ (i : I) (x : obj i), map (le_refl i) x = x
  /-- Composition law for transition maps. -/
  map_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : obj k),
    map hij (map hjk x) = map (le_trans hij hjk) x

instance ProjectiveSystem.instAddCommGroupObj {K : Type v} {I : Type w} [Field K] [Preorder I]
    (S : ProjectiveSystem.{u, v, w} K I) (i : I) : AddCommGroup (S.obj i) :=
  S.addCommGroup i

instance ProjectiveSystem.instModuleObj {K : Type v} {I : Type w} [Field K] [Preorder I]
    (S : ProjectiveSystem.{u, v, w} K I) (i : I) : Module K (S.obj i) :=
  S.module i

instance ProjectiveSystem.instTopologicalSpaceObj {K : Type v} {I : Type w} [Field K] [Preorder I]
    (S : ProjectiveSystem.{u, v, w} K I) (i : I) : TopologicalSpace (S.obj i) :=
  S.topologicalSpace i

namespace ProjectiveSystem

variable {K : Type v} {I : Type w} [Field K] [Preorder I] (S : ProjectiveSystem.{u, v, w} K I)

/-- The inverse limit $\varprojlim_{i \in I} S_i$ as a `K`-submodule of $\prod_{i \in I} S_i$,
endowed with the subspace topology. -/
def InvLim : Submodule K (∀ i, S.obj i) where
  carrier := { x | ∀ ⦃i j : I⦄ (h : i ≤ j), S.map h (x j) = x i }
  zero_mem' _ _ h := by simp
  add_mem' hx hy i j h := by simp [hx h, hy h]
  smul_mem' c x hx i j h := by simp [hx h]

@[simp]
theorem mem_invLim {x : ∀ i, S.obj i} :
    x ∈ S.InvLim ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), S.map h (x j) = x i := Iff.rfl

/-- Canonical continuous `K`-linear projection $\varprojlim S_j \to S_i$. -/
def proj (i : I) : S.InvLim →L[K] S.obj i :=
  (ContinuousLinearMap.proj i).comp S.InvLim.subtypeL

theorem proj_apply (i : I) (x : S.InvLim) : S.proj i x = (x : ∀ j, S.obj j) i := rfl

@[simp]
theorem map_proj {i j : I} (h : i ≤ j) (x : S.InvLim) : S.map h (S.proj j x) = S.proj i x :=
  x.2 h

/-- Universal cone lifting into `S.InvLim`. -/
def lift {W : Type*} [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (f : ∀ i, W →L[K] S.obj i) (hf : ∀ ⦃i j : I⦄ (h : i ≤ j) (w : W), S.map h (f j w) = f i w) :
    W →L[K] S.InvLim :=
  (ContinuousLinearMap.pi f).codRestrict S.InvLim fun w _ _ h ↦ hf h w

@[simp]
theorem proj_lift_apply {W : Type*} [AddCommGroup W] [Module K W] [TopologicalSpace W]
    (f : ∀ i, W →L[K] S.obj i) (hf : ∀ ⦃i j : I⦄ (h : i ≤ j) (w : W), S.map h (f j w) = f i w)
    (i : I) (w : W) : S.proj i (S.lift f hf w) = f i w := rfl

/-- If each object `S.obj i` is Hausdorff, the inverse limit `S.InvLim` is closed in
$\prod_i S_i$. -/
theorem isClosed_invLim [∀ i, T2Space (S.obj i)] : IsClosed (S.InvLim : Set (∀ i, S.obj i)) := by
  have heq : (S.InvLim : Set (∀ i, S.obj i)) =
      ⋂ (i : I) (j : I) (h : i ≤ j), { x | S.map h (x j) = x i } := by
    ext x; simp [mem_invLim]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((S.map h).continuous.comp (continuous_apply j)) (continuous_apply i)

/-- An inverse limit of linearly compact `K`-spaces is linearly compact. -/
theorem isLinearlyCompact_invLim [∀ i, IsLinearlyCompact K (S.obj i)] :
    IsLinearlyCompact K S.InvLim := by
  have hpi : IsLinearlyCompact K (∀ i, S.obj i) := IsLinearlyCompact.pi
  exact @IsLinearlyCompact.submodule_of_isClosed K (∀ i, S.obj i) _ _ _ _ hpi S.InvLim
    S.isClosed_invLim

end ProjectiveSystem

section P7toP9

/-- The type of open `K`-submodules of `V`, ordered by inclusion (used in `(OpenSubmodule K V)ᵒᵈ`
for reverse inclusion). -/
abbrev OpenSubmodule (K : Type v) (V : Type u) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] :=
  { U : Submodule K V // IsOpen (U : Set V) }

/-- Canonical projective system of discrete quotients `V ⧸ U` indexed by `(OpenSubmodule K V)ᵒᵈ`
(reverse inclusion: `U₁ ≤ U₂` in `(OpenSubmodule K V)ᵒᵈ` means `U₂.1 ≤ U₁.1`). -/
def canonicalSystem (K : Type v) (V : Type u) [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] :
    ProjectiveSystem.{u, v, u} K (OpenSubmodule K V)ᵒᵈ where
  obj U := V ⧸ (OrderDual.ofDual U).1
  map {U₁ U₂} h :=
    (OrderDual.ofDual U₂).1.liftQL (OrderDual.ofDual U₁).1.mkQL
      ((Submodule.ker_mkQ (OrderDual.ofDual U₁).1).symm ▸ h)
  map_refl U q := by
    rcases (OrderDual.ofDual U).1.mkQ_surjective q with ⟨v, rfl⟩
    rfl
  map_comp {_ _ U₃} _ _ q := by
    rcases (OrderDual.ofDual U₃).1.mkQ_surjective q with ⟨v, rfl⟩
    rfl

/-- Every linearly compact `K`-space `V` is topologically `K`-linearly isomorphic to the inverse
limit of its finite-dimensional discrete quotients `V ⧸ U` over open `K`-submodules `U ≤ V`. -/
noncomputable def canonicalSystemEquiv (K : Type v) (V : Type u) [Field K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [hV : IsLinearlyCompact K V] :
    V ≃L[K] (canonicalSystem K V).InvLim := by
  let S := canonicalSystem K V
  let f : V →L[K] S.InvLim :=
    S.lift (fun U ↦ (OrderDual.ofDual U).1.mkQL) (fun _ _ _ _ ↦ rfl)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ h12
    rw [← sub_eq_zero]
    by_contra hv0
    have hv : f (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
    obtain ⟨V₀, _, hV₀_open, _, h0V₀, hvV₁, hdisj⟩ := t2_separation (Ne.symm hv0)
    rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)).mem_iff.mp
      (hV₀_open.mem_nhds h0V₀) with ⟨U, hU_open, hU_sub⟩
    let Uidx : (OpenSubmodule K V)ᵒᵈ := OrderDual.toDual ⟨U, hU_open⟩
    have hq0 : U.mkQ (v₁ - v₂) = 0 := congrArg (S.proj Uidx) hv
    have hvU : v₁ - v₂ ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hq0
    exact Set.disjoint_left.mp hdisj (hU_sub hvU) hvV₁
  have hf_surj : Function.Surjective f := by
    intro y
    let cosetU : OpenSubmodule K V → Set V := fun U ↦ U.1.mkQ ⁻¹' {(S.proj (OrderDual.toDual U) y)}
    have hcoset_eq : ∀ U : OpenSubmodule K V,
        ∃ x : V, cosetU U = (x + ·) '' (U.1 : Set V) := by
      intro U
      rcases U.1.mkQ_surjective (S.proj (OrderDual.toDual U) y) with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      ext v
      simp only [cosetU, Set.mem_preimage, ← hx, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hv
        have hsub : v - x ∈ U.1 := (Submodule.Quotient.eq U.1).mp hv
        exact ⟨v - x, hsub, by abel⟩
      · rintro ⟨u, hu, rfl⟩
        change Submodule.Quotient.mk (x + u) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        simpa using hu
    let hisB : Filter.IsBasis (fun _ : OpenSubmodule K V ↦ True) cosetU :=
      { nonempty := ⟨⟨⊤, isOpen_univ⟩, trivial⟩
        inter := fun {U₁ U₂} _ _ ↦ by
          let U₃ : OpenSubmodule K V := ⟨U₁.1 ⊓ U₂.1, U₁.2.inter U₂.2⟩
          refine ⟨U₃, trivial, fun v hv ↦ ⟨?_, ?_⟩⟩
          · have h1 : (OrderDual.toDual U₁ : (OpenSubmodule K V)ᵒᵈ) ≤ OrderDual.toDual U₃ :=
              show U₃.1 ≤ U₁.1 from inf_le_left
            have hproj := S.map_proj h1 y
            change U₁.1.mkQ v = S.proj (OrderDual.toDual U₁) y
            rw [← hproj]
            have hv3 : U₃.1.mkQ v = S.proj (OrderDual.toDual U₃) y := hv
            rw [← hv3]
            rfl
          · have h2 : (OrderDual.toDual U₂ : (OpenSubmodule K V)ᵒᵈ) ≤ OrderDual.toDual U₃ :=
              show U₃.1 ≤ U₂.1 from inf_le_right
            have hproj := S.map_proj h2 y
            change U₂.1.mkQ v = S.proj (OrderDual.toDual U₂) y
            rw [← hproj]
            have hv3 : U₃.1.mkQ v = S.proj (OrderDual.toDual U₃) y := hv
            rw [← hv3]
            rfl }
    let B := hisB.filterBasis
    have hB_ne : B.filter.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set V) ∈ B.filter := by rw [hbot]; exact Filter.mem_bot
      rcases B.mem_filter_iff.mp hempty with ⟨_, ⟨U, -, rfl⟩, hsub⟩
      rcases hcoset_eq U with ⟨x, hx⟩
      have hx_in : x ∈ cosetU U := by rw [hx]; exact ⟨0, U.1.zero_mem, add_zero x⟩
      exact hsub hx_in
    have hB_coset : ∀ s ∈ B, ∃ (x : V) (W : Submodule K V),
        IsClosed (W : Set V) ∧ s = (x + ·) '' (W : Set V) := by
      rintro _ ⟨U, -, rfl⟩
      rcases hcoset_eq U with ⟨x, hx⟩
      exact ⟨x, U.1, U.1.toAddSubgroup.isClosed_of_isOpen U.2, hx⟩
    rcases (isLinearlyCompact_iff_coset.mp hV) B hB_ne hB_coset with ⟨v, hv⟩
    refine ⟨v, Subtype.ext (funext fun U ↦ ?_)⟩
    exact hv (cosetU (OrderDual.ofDual U)) ⟨OrderDual.ofDual U, trivial, rfl⟩
  let elin : V ≃ₗ[K] S.InvLim := LinearEquiv.ofBijective f.toLinearMap ⟨hf_inj, hf_surj⟩
  have hinv_cont : Continuous elin.symm := by
    have hcont_add : Continuous (fun p : S.InvLim × S.InvLim ↦ p.1 + p.2) := by
      rw [Topology.IsInducing.subtypeVal.continuous_iff]
      refine continuous_pi fun i ↦ ?_
      have hi : DiscreteTopology (S.obj i) :=
        discreteTopology_quotient_of_isOpen (OrderDual.ofDual i).2
      let hgrp_i : IsTopologicalAddGroup (S.obj i) := inferInstance
      exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    have hcont_neg : Continuous (fun x : S.InvLim ↦ -x) := by
      rw [Topology.IsInducing.subtypeVal.continuous_iff]
      refine continuous_pi fun i ↦ ?_
      have hi : DiscreteTopology (S.obj i) :=
        discreteTopology_quotient_of_isOpen (OrderDual.ofDual i).2
      let hgrp_i : IsTopologicalAddGroup (S.obj i) := inferInstance
      exact continuous_neg.comp ((continuous_apply i).comp continuous_subtype_val)
    have hgrp : IsTopologicalAddGroup S.InvLim :=
      { continuous_add := hcont_add
        continuous_neg := hcont_neg }
    let g : S.InvLim →+ V := elin.symm.toLinearMap.toAddMonoidHom
    change Continuous g
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_open_submodule K).tendsto_right_iff]
    intro U hU
    let Uidx : (OpenSubmodule K V)ᵒᵈ := OrderDual.toDual ⟨U, hU⟩
    have hopenQ : IsOpen ({0} : Set (S.obj Uidx)) :=
      @isOpen_discrete _ _ (discreteTopology_quotient_of_isOpen hU) _
    have hpre_open : IsOpen (S.proj Uidx ⁻¹' ({0} : Set (S.obj Uidx))) :=
      hopenQ.preimage (S.proj Uidx).continuous
    refine Filter.mem_of_superset (hpre_open.mem_nhds (map_zero (S.proj Uidx))) ?_
    intro y hy
    have hfy : f (elin.symm y) = y := elin.apply_symm_apply y
    have hq : U.mkQ (elin.symm y) = 0 := by
      have h1 : S.proj Uidx (f (elin.symm y)) = S.proj Uidx y := congrArg (S.proj Uidx) hfy
      exact h1.trans hy
    exact (Submodule.Quotient.mk_eq_zero U).mp hq
  exact
    { toLinearEquiv := elin
      continuous_toFun := f.continuous
      continuous_invFun := hinv_cont }

@[simp]
theorem canonicalSystem_proj_equiv (K : Type v) (V : Type u) [Field K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    (U : OpenSubmodule K V) (v : V) :
    (canonicalSystem K V).proj (OrderDual.toDual U) (canonicalSystemEquiv K V v) = U.1.mkQ v :=
  rfl

section WithVars

variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- Every linearly compact `K`-space is complete with respect to its canonical additive group
uniformity (`IsTopologicalAddGroup.rightUniformSpace V`). -/
theorem IsLinearlyCompact.completeSpace [hV : IsLinearlyCompact K V] :
    @CompleteSpace V (IsTopologicalAddGroup.rightUniformSpace V) := by
  let uV : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have hugrp : @IsUniformAddGroup V uV _ := @isUniformAddGroup_of_addCommGroup V _ _ _
  refine @CompleteSpace.mk V uV fun {F} hF ↦ ?_
  have hF_ne : F.NeBot := hF.1
  have hbasis := IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)
  have hex_coset : ∀ U : Submodule K V, IsOpen (U : Set V) →
      ∃ x : V, (x + ·) '' (U : Set V) ∈ F := by
    intro U hU
    have htend : Filter.Tendsto (fun p : V × V ↦ p.2 - p.1) (F ×ˢ F) (𝓝 0) :=
      (@IsUniformAddGroup.cauchy_iff_tendsto_swapped V _ uV hugrp F).mp hF |>.2
    rcases Filter.mem_prod_self_iff.mp (htend (hU.mem_nhds U.zero_mem)) with ⟨t, htF, htsub⟩
    rcases hF_ne.nonempty_of_mem htF with ⟨x, hx⟩
    refine ⟨x, Filter.mem_of_superset htF fun y hy ↦ ?_⟩
    have hyx : y - x ∈ U := htsub (Set.mk_mem_prod hx hy)
    exact ⟨y - x, hyx, add_sub_cancel x y⟩
  let S : Set (Set V) :=
    { s | s ∈ F ∧ ∃ (x : V) (U : Submodule K V), IsOpen (U : Set V) ∧ s = (x + ·) '' (U : Set V) }
  rcases hex_coset ⊤ isOpen_univ with ⟨x_top, hx_top⟩
  let B : FilterBasis V :=
    { sets := S
      nonempty := ⟨(x_top + ·) '' (⊤ : Submodule K V), hx_top, x_top, ⊤, isOpen_univ, rfl⟩
      inter_sets := fun {s₁ s₂} hs₁ hs₂ ↦ by
        rcases hs₁ with ⟨hs₁F, x₁, U₁, hU₁, rfl⟩
        rcases hs₂ with ⟨hs₂F, x₂, U₂, hU₂, rfl⟩
        rcases hex_coset (U₁ ⊓ U₂) (hU₁.inter hU₂) with ⟨x₃, hx₃F⟩
        have hne3 : (((x₃ + ·) '' ((U₁ ⊓ U₂ : Submodule K V) : Set V)) ∩
            (((x₁ + ·) '' (U₁ : Set V)) ∩ ((x₂ + ·) '' (U₂ : Set V)))).Nonempty :=
          hF_ne.nonempty_of_mem (Filter.inter_mem hx₃F (Filter.inter_mem hs₁F hs₂F))
        rcases hne3 with ⟨z, ⟨u₃, hu₃, hzu₃⟩, ⟨u₁, hu₁, hzu₁⟩, ⟨u₂, hu₂, hzu₂⟩⟩
        refine ⟨(x₃ + ·) '' ((U₁ ⊓ U₂ : Submodule K V) : Set V),
          ⟨hx₃F, x₃, U₁ ⊓ U₂, hU₁.inter hU₂, rfl⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
        · rcases hy with ⟨u, hu, rfl⟩
          refine ⟨u₁ + (u - u₃), U₁.add_mem hu₁ (U₁.sub_mem hu.1 hu₃.1), ?_⟩
          have hz1 : x₁ + u₁ = x₃ + u₃ := hzu₁.trans hzu₃.symm
          calc
            x₁ + (u₁ + (u - u₃)) = (x₁ + u₁) + (u - u₃) := by abel
            _ = (x₃ + u₃) + (u - u₃) := by rw [hz1]
            _ = x₃ + u := by abel
        · rcases hy with ⟨u, hu, rfl⟩
          refine ⟨u₂ + (u - u₃), U₂.add_mem hu₂ (U₂.sub_mem hu.2 hu₃.2), ?_⟩
          have hz2 : x₂ + u₂ = x₃ + u₃ := hzu₂.trans hzu₃.symm
          calc
            x₂ + (u₂ + (u - u₃)) = (x₂ + u₂) + (u - u₃) := by abel
            _ = (x₃ + u₃) + (u - u₃) := by rw [hz2]
            _ = x₃ + u := by abel }
  have hBF : B.filter ≥ F := fun t ht ↦ by
    rcases ht with ⟨s, hsB, hst⟩
    exact Filter.mem_of_superset hsB.1 hst
  have hB_ne : B.filter.NeBot := hF_ne.mono hBF
  have hB_coset : ∀ s ∈ B, ∃ (x : V) (W : Submodule K V),
      IsClosed (W : Set V) ∧ s = (x + ·) '' (W : Set V) := by
    rintro s ⟨-, x, U, hU, rfl⟩
    exact ⟨x, U, U.toAddSubgroup.isClosed_of_isOpen hU, rfl⟩
  rcases (isLinearlyCompact_iff_coset.mp hV) B hB_ne hB_coset with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  have hnhds_v : 𝓝 v = Filter.map (v + ·) (𝓝 0) := by
    simp
  rw [hnhds_v, (hbasis.map (v + ·)).ge_iff]
  intro U hU
  rcases hex_coset U hU with ⟨x, hxF⟩
  have hv_mem : v ∈ (x + ·) '' (U : Set V) :=
    hv ((x + ·) '' (U : Set V)) ⟨hxF, x, U, hU, rfl⟩
  rcases hv_mem with ⟨u₀, hu₀, rfl⟩
  refine Filter.mem_of_superset hxF ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u - u₀, U.sub_mem hu hu₀, ?_⟩
  change (x + u₀) + (u - u₀) = x + u
  abel

/-- Every linearly compact `K`-space endowed with a compatible `IsUniformAddGroup` structure is
complete. -/
theorem IsLinearlyCompact.completeSpace_of_isUniformAddGroup {W : Type*} [AddCommGroup W]
    [Module K W] [uW : UniformSpace W] [IsUniformAddGroup W] [IsLinearlyCompact K W] :
    CompleteSpace W := by
  have heq : IsTopologicalAddGroup.rightUniformSpace W = uW :=
    IsUniformAddGroup.rightUniformSpace_eq
  exact heq ▸ IsLinearlyCompact.completeSpace (K := K) (V := W)

/-- Open mapping theorem for linearly compact `K`-spaces: every continuous `K`-linear map
`f : V →L[K] V'` from a linearly compact `K`-space into a Hausdorff linearly topologized
topological additive group is an open map onto its range. -/
theorem IsLinearlyCompact.isOpenMap_range {V' : Type*} [AddCommGroup V'] [Module K V']
    [TopologicalSpace V'] [T2Space V'] [IsTopologicalAddGroup V'] [IsLinearTopology K V']
    [hV : IsLinearlyCompact K V] (f : V →L[K] V') :
    IsOpenMap f.rangeRestrict := by
  have hzero_basis : ∀ U : Submodule K V, IsOpen (U : Set V) →
      ∃ U' : Submodule K V', IsOpen (U' : Set V') ∧
        Subtype.val ⁻¹' (U' : Set V') ⊆ f.rangeRestrict '' (U : Set V) := by
    intro U hU
    let H : Submodule K V := U ⊔ LinearMap.ker (f : V →ₗ[K] V')
    have hH_open : IsOpen (H : Set V) := by
      have hH_eq : (H : Set V) =
          ⋃ k ∈ LinearMap.ker (f : V →ₗ[K] V'), (k + ·) '' (U : Set V) := by
        ext v
        simp only [SetLike.mem_coe, H, Submodule.mem_sup, Set.mem_iUnion, Set.mem_image]
        exact ⟨fun ⟨u, hu, k, hk, hku⟩ ↦ ⟨k, hk, u, hu, by rw [← hku, add_comm]⟩,
          fun ⟨k, hk, u, hu, hku⟩ ↦ ⟨u, hu, k, hk, by rw [← hku, add_comm]⟩⟩
      rw [hH_eq]
      exact isOpen_biUnion fun k _ ↦ (Homeomorph.addLeft k).isOpenMap _ hU
    have hFD_QH : FiniteDimensional K (V ⧸ H) :=
      IsLinearlyCompact.finiteDimensional_quotient_of_isOpen hH_open
    have hart : IsArtinian K (V ⧸ H) := inferInstance
    let subQH : Submodule K V' → Submodule K (V ⧸ H) :=
      fun U' ↦ Submodule.map H.mkQ (U'.comap (f : V →ₗ[K] V'))
    let fam : Set (Submodule K (V ⧸ H)) :=
      { M | ∃ U' : Submodule K V', IsOpen (U' : Set V') ∧ M = subQH U' }
    have hfam_ne : fam.Nonempty := ⟨subQH ⊤, ⊤, isOpen_univ, rfl⟩
    rcases IsArtinian.set_has_minimal fam hfam_ne with ⟨M₀, ⟨U'₀, hU'₀_open, rfl⟩, hmin⟩
    have hM₀_bot : subQH U'₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro q hq
      by_contra hq0
      let preQ : Submodule K V' → Set V :=
        fun U' ↦ (H.mkQ ⁻¹' {q}) ∩ (f ⁻¹' ((U'₀ ⊓ U' : Submodule K V') : Set V'))
      have hpreQ_ne : ∀ U' : Submodule K V', IsOpen (U' : Set V') → (preQ U').Nonempty := by
        intro U' hU'
        have hle : subQH (U'₀ ⊓ U') ≤ subQH U'₀ :=
          Submodule.map_mono (Submodule.comap_mono inf_le_left)
        have heq : subQH (U'₀ ⊓ U') = subQH U'₀ :=
          eq_of_le_of_not_lt hle (hmin _ ⟨U'₀ ⊓ U', hU'₀_open.inter hU', rfl⟩)
        have hq' : q ∈ subQH (U'₀ ⊓ U') := heq.symm ▸ hq
        rcases hq' with ⟨v, hv_comap, hv_mk⟩
        exact ⟨v, hv_mk, hv_comap⟩
      have hpreQ_coset : ∀ U' : Submodule K V', IsOpen (U' : Set V') →
          ∃ (x : V) (W : Submodule K V),
            IsClosed (W : Set V) ∧ preQ U' = (x + ·) '' (W : Set V) := by
        intro U' hU'
        rcases hpreQ_ne U' hU' with ⟨x, hx_mk, hx_f⟩
        let W : Submodule K V := H ⊓ (U'₀ ⊓ U').comap (f : V →ₗ[K] V')
        have hW_open : IsOpen (W : Set V) :=
          hH_open.inter ((hU'₀_open.inter hU').preimage f.continuous)
        refine ⟨x, W, W.toAddSubgroup.isClosed_of_isOpen hW_open, ?_⟩
        ext v
        simp only [preQ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          SetLike.mem_coe, Submodule.mem_inf, Set.mem_image, W, Submodule.mem_comap]
        constructor
        · rintro ⟨hv_mk, hv0, hv'⟩
          have hvh : v - x ∈ H := (Submodule.Quotient.eq H).mp (hv_mk.trans hx_mk.symm)
          refine ⟨v - x, ⟨hvh, ?_, ?_⟩, by abel⟩
          · change f (v - x) ∈ U'₀
            rw [map_sub]
            exact U'₀.sub_mem hv0 hx_f.1
          · change f (v - x) ∈ U'
            rw [map_sub]
            exact U'.sub_mem hv' hx_f.2
        · rintro ⟨w, ⟨hwH, hw0, hw'⟩, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [← hx_mk]
            change Submodule.Quotient.mk (x + w) = Submodule.Quotient.mk x
            rw [Submodule.Quotient.eq]
            simpa using hwH
          · rw [map_add]
            exact U'₀.add_mem hx_f.1 hw0
          · rw [map_add]
            exact U'.add_mem hx_f.2 hw'
      let hisB : Filter.IsBasis (fun U' : Submodule K V' ↦ IsOpen (U' : Set V')) preQ :=
        { nonempty := ⟨⊤, isOpen_univ⟩
          inter := fun {U'₁ U'₂} h₁ h₂ ↦ ⟨U'₁ ⊓ U'₂, h₁.inter h₂, fun v hv ↦
            ⟨⟨hv.1, hv.2.1, hv.2.2.1⟩, ⟨hv.1, hv.2.1, hv.2.2.2⟩⟩⟩ }
      let B := hisB.filterBasis
      have hB_ne : B.filter.NeBot := by
        rw [Filter.neBot_iff]
        intro hbot
        have hempty : (∅ : Set V) ∈ B.filter := by rw [hbot]; exact Filter.mem_bot
        rcases B.mem_filter_iff.mp hempty with ⟨_, ⟨U', hU', rfl⟩, hsub⟩
        exact Set.not_nonempty_empty ((hpreQ_ne U' hU').mono hsub)
      have hB_coset : ∀ s ∈ B, ∃ (x : V) (W : Submodule K V),
          IsClosed (W : Set V) ∧ s = (x + ·) '' (W : Set V) := by
        rintro _ ⟨U', hU', rfl⟩
        exact hpreQ_coset U' hU'
      rcases (isLinearlyCompact_iff_coset.mp hV) B hB_ne hB_coset with ⟨v₀, hv₀⟩
      have hfv₀_zero : f v₀ = 0 := by
        by_contra hfv
        obtain ⟨W₀, _, hW₀_open, _, h0W₀, hfvW₁, hdisj⟩ := t2_separation (Ne.symm hfv)
        rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V')).mem_iff.mp
          (hW₀_open.mem_nhds h0W₀) with ⟨U', hU'_open, hU'_sub⟩
        have hv₀_mem : v₀ ∈ preQ U' := hv₀ (preQ U') ⟨U', hU'_open, rfl⟩
        exact Set.disjoint_left.mp hdisj (hU'_sub hv₀_mem.2.2) hfvW₁
      have hv₀_ker : v₀ ∈ H := Submodule.mem_sup_right hfv₀_zero
      have hv₀_q : H.mkQ v₀ = q := (hv₀ (preQ ⊤) ⟨⊤, isOpen_univ, rfl⟩).1
      exact hq0 (hv₀_q.symm.trans ((Submodule.Quotient.mk_eq_zero H).mpr hv₀_ker))
    refine ⟨U'₀, hU'₀_open, ?_⟩
    rintro ⟨_, v, rfl⟩ hv_mem
    have hq_mem : H.mkQ v ∈ subQH U'₀ := ⟨v, hv_mem, rfl⟩
    rw [hM₀_bot, Submodule.mem_bot] at hq_mem
    have hvH : v ∈ H := (Submodule.Quotient.mk_eq_zero H).mp hq_mem
    rcases Submodule.mem_sup.mp hvH with ⟨u, huU, k, hk_ker, rfl⟩
    refine ⟨u, huU, Subtype.ext ?_⟩
    change f u = f (u + k)
    have hfk : f k = 0 := hk_ker
    rw [map_add, hfk, add_zero]
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have h0s : (fun v ↦ x + v) ⁻¹' s ∈ 𝓝 (0 : V) :=
    (hs.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx)
  rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)).mem_iff.mp h0s with
    ⟨U, hU_open, hU_sub⟩
  rcases hzero_basis U hU_open with ⟨U', hU'_open, hU'_sub⟩
  let V_open : Set (LinearMap.range (f : V →ₗ[K] V')) :=
    (fun y ↦ y - f.rangeRestrict x) ⁻¹' (Subtype.val ⁻¹' (U' : Set V'))
  have hV_open : IsOpen V_open :=
    (hU'_open.preimage continuous_subtype_val).preimage (continuous_id.sub continuous_const)
  have hxV : f.rangeRestrict x ∈ V_open := by
    change ((f.rangeRestrict x - f.rangeRestrict x : LinearMap.range (f : V →ₗ[K] V')) : V') ∈ U'
    rw [sub_self]
    exact U'.zero_mem
  refine Filter.mem_of_superset (hV_open.mem_nhds hxV) ?_
  intro y hy
  rcases hU'_sub hy with ⟨u, huU, hfu⟩
  refine ⟨x + u, hU_sub huU, ?_⟩
  rw [map_add, hfu]
  change f.rangeRestrict x + (y - f.rangeRestrict x) = y
  abel

/-- Every bijective continuous `K`-linear map from a linearly compact `K`-space onto a Hausdorff
linearly topologized topological additive group is a topological `K`-linear isomorphism. -/
noncomputable def ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact {V' : Type*}
    [AddCommGroup V'] [Module K V'] [TopologicalSpace V'] [T2Space V']
    [IsTopologicalAddGroup V'] [IsLinearTopology K V'] [IsLinearlyCompact K V]
    (f : V →L[K] V') (hf : Function.Bijective f) : V ≃L[K] V' := by
  have hopen_range : IsOpenMap f.rangeRestrict := IsLinearlyCompact.isOpenMap_range f
  have hopen : IsOpenMap f := by
    intro s hs
    have hsub_open : IsOpen (f.rangeRestrict '' s) := hopen_range s hs
    rcases isOpen_induced_iff.mp hsub_open with ⟨t, ht_open, ht_eq⟩
    have hfeq : f '' s = t := by
      ext y
      rcases hf.2 y with ⟨v, rfl⟩
      have hmem : (⟨f v, v, rfl⟩ : LinearMap.range (f : V →ₗ[K] V')) ∈ Subtype.val ⁻¹' t ↔
          (⟨f v, v, rfl⟩ : LinearMap.range (f : V →ₗ[K] V')) ∈ f.rangeRestrict '' s :=
        Set.ext_iff.mp ht_eq ⟨f v, v, rfl⟩
      constructor
      · rintro ⟨x, hx, hxv⟩
        exact hmem.mpr ⟨x, hx, Subtype.ext hxv⟩
      · intro hy
        rcases hmem.mp hy with ⟨x, hx, hxv⟩
        exact ⟨x, hx, congrArg Subtype.val hxv⟩
    exact hfeq ▸ ht_open
  let elin : V ≃ₗ[K] V' := LinearEquiv.ofBijective f.toLinearMap hf
  exact
    { toLinearEquiv := elin
      continuous_toFun := f.continuous
      continuous_invFun := by
        rw [continuous_def]
        intro s hs
        have himg : (elin.symm : V' → V) ⁻¹' s = f '' s := by
          ext y
          constructor
          · intro hy
            exact ⟨elin.symm y, hy, elin.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change elin.symm (elin x) ∈ s
            rw [elin.symm_apply_apply]
            exact hx
        change IsOpen ((elin.symm : V' → V) ⁻¹' s)
        rw [himg]
        exact hopen s hs }

@[simp]
theorem ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact_apply {V' : Type*}
    [AddCommGroup V'] [Module K V'] [TopologicalSpace V'] [T2Space V']
    [IsTopologicalAddGroup V'] [IsLinearTopology K V'] [IsLinearlyCompact K V]
    (f : V →L[K] V') (hf : Function.Bijective f) (v : V) :
    ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact f hf v = f v := by
  rfl

end WithVars

end P7toP9

/-! ### Properties `(P10)`–`(P11)`: Lefschetz Duality and Product Representation -/

/-- The algebraic dual `E →ₗ[K] K` of a `K`-vector space `E`, endowed with the topology of
pointwise convergence (finite topology) over a discrete field `K`. -/
def DiscreteDual (K : Type v) (E : Type u) [Field K] [AddCommGroup E] [Module K E] :
    Type (max u v) :=
  E →ₗ[K] K

namespace DiscreteDual

section Algebraic

variable {K : Type v} {E : Type u} [Field K] [AddCommGroup E] [Module K E]

instance : AddCommGroup (DiscreteDual K E) :=
  inferInstanceAs (AddCommGroup (E →ₗ[K] K))

instance : Module K (DiscreteDual K E) :=
  inferInstanceAs (Module K (E →ₗ[K] K))

instance : FunLike (DiscreteDual K E) E K :=
  inferInstanceAs (FunLike (E →ₗ[K] K) E K)

instance : LinearMapClass (DiscreteDual K E) K E K :=
  inferInstanceAs (LinearMapClass (E →ₗ[K] K) K E K)

/-- Coercion to the underlying linear map `E →ₗ[K] K`. -/
def toLinearMap (φ : DiscreteDual K E) : E →ₗ[K] K := φ

/-- Construct an element of `DiscreteDual K E` from `E →ₗ[K] K`. -/
def ofLinearMap (φ : E →ₗ[K] K) : DiscreteDual K E := φ

@[simp]
theorem coe_ofLinearMap (φ : E →ₗ[K] K) (e : E) : ofLinearMap φ e = φ e := rfl

@[ext]
theorem ext {φ ψ : DiscreteDual K E} (h : ∀ e, φ e = ψ e) : φ = ψ :=
  LinearMap.ext h

end Algebraic

section Topology

variable {K : Type v} {E : Type u} [Field K] [TopologicalSpace K]
  [AddCommGroup E] [Module K E]

instance : TopologicalSpace (DiscreteDual K E) :=
  TopologicalSpace.induced (fun φ : DiscreteDual K E ↦ (φ : E → K)) Pi.topologicalSpace

theorem isInducing_coeFn :
    Topology.IsInducing (fun φ : DiscreteDual K E ↦ (φ : E → K)) := ⟨rfl⟩

theorem continuous_eval (e : E) : Continuous (fun φ : DiscreteDual K E ↦ φ e) :=
  (continuous_apply e).comp isInducing_coeFn.continuous

end Topology

section Basic

variable {K : Type v} {E : Type u} [Field K] [TopologicalSpace K] [DiscreteTopology K]
  [AddCommGroup E] [Module K E]

instance : T2Space (DiscreteDual K E) :=
  Topology.IsEmbedding.t2Space
    { toIsInducing := isInducing_coeFn
      injective := DFunLike.coe_injective }

instance : IsTopologicalAddGroup (DiscreteDual K E) :=
  let evalAdd : DiscreteDual K E →+ (E → K) :=
    { toFun := fun φ ↦ (φ : E → K)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  Topology.IsInducing.isTopologicalAddGroup evalAdd isInducing_coeFn

/-- Given any basis `b : Module.Basis ι K E`, `DiscreteDual K E` is topologically `K`-linearly
isomorphic to `ι → K` with the product topology. -/
noncomputable def basisEquivPi {ι : Type w} (b : Module.Basis ι K E) :
    DiscreteDual K E ≃L[K] (ι → K) := by
  let elin : DiscreteDual K E ≃ₗ[K] (ι → K) := (b.constr K).symm
  have hcont : Continuous elin :=
    continuous_pi fun i ↦ continuous_eval (b i)
  have hsymm : Continuous elin.symm := by
    rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]
    intro e
    have hfun : (fun f : ι → K ↦ ((fun φ : DiscreteDual K E ↦ (φ : E → K)) ∘ elin.symm) f e) =
        fun f : ι → K ↦ ∑ i ∈ (b.repr e).support, (b.repr e i) • f i := by
      ext f
      change b.constr K f e = _
      rw [Module.Basis.constr_apply, Finsupp.sum]
    rw [hfun]
    have hsum : ∀ s : Finset ι, Continuous fun f : ι → K ↦ ∑ i ∈ s, (b.repr e i) • f i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s' _ ih =>
          simp only [Finset.sum_cons]
          have hsmul : ContinuousSMul K K := inferInstance
          exact ((continuous_const (y := b.repr e a)).smul (continuous_apply a)).add ih
    exact hsum (b.repr e).support
  exact
    { toLinearEquiv := elin
      continuous_toFun := hcont
      continuous_invFun := hsymm }

@[simp]
theorem basisEquivPi_apply {ι : Type w} (b : Module.Basis ι K E)
    (φ : DiscreteDual K E) (i : ι) :
    basisEquivPi b φ i = φ (b i) :=
  b.constr_symm_apply K φ i

instance : IsLinearTopology K (DiscreteDual K E) := by
  let e := basisEquivPi (Module.Basis.ofVectorSpace K E)
  have hpi : IsLinearTopology K (Module.Basis.ofVectorSpaceIndex K E → K) := isLinearTopology_pi
  have h0 : 𝓝 (0 : DiscreteDual K E) =
      Filter.map e.symm (𝓝 (0 : Module.Basis.ofVectorSpaceIndex K E → K)) := by
    simpa using (e.symm.toHomeomorph.map_nhds_eq 0).symm
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Submodule K (Module.Basis.ofVectorSpaceIndex K E → K))
    (S := Submodule K (DiscreteDual K E))
    (p := fun U ↦ IsOpen (U : Set (Module.Basis.ofVectorSpaceIndex K E → K)))
    (s := fun U ↦ U.map e.symm.toLinearMap) ?_ (fun S r _ hm ↦ S.smul_mem r hm)
  rw [h0]
  exact (IsLinearTopology.hasBasis_open_submodule K).map e.symm

/-- For any `K`-vector space `E`, `DiscreteDual K E` is linearly compact. -/
instance isLinearlyCompact : IsLinearlyCompact K (DiscreteDual K E) := by
  let e := basisEquivPi (Module.Basis.ofVectorSpace K E)
  have hpi : IsLinearlyCompact K (Module.Basis.ofVectorSpaceIndex K E → K) :=
    IsLinearlyCompact.pi_field
  exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hpi e.symm

end Basic

end DiscreteDual

section LefschetzAndP11

/-- Canonical evaluation map $V \to (V^*)^*$ into the discrete dual of continuous linear forms
$V \to_L K$. -/
def lefschetzEval {K : Type v} {V : Type u} [Field K] [TopologicalSpace K] [DiscreteTopology K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] :
    V →L[K] DiscreteDual K (V →L[K] K) where
  toFun v := DiscreteDual.ofLinearMap
    { toFun := fun φ ↦ φ v
      map_add' := fun φ ψ ↦ rfl
      map_smul' := fun c φ ↦ rfl }
  map_add' _ _ := DiscreteDual.ext fun φ ↦ map_add φ _ _
  map_smul' _ _ := DiscreteDual.ext fun φ ↦ map_smul φ _ _
  cont := by
    rw [DiscreteDual.isInducing_coeFn.continuous_iff, continuous_pi_iff]
    intro φ
    exact φ.continuous

@[simp]
theorem lefschetzEval_apply {K : Type v} {V : Type u} [Field K] [TopologicalSpace K]
    [DiscreteTopology K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (v : V) (φ : V →L[K] K) :
    lefschetzEval v φ = φ v := rfl

/-- Open-subspace direct-sum splitting: if `U` is an open `K`-submodule of a topological additive
group `V` over `K`, then `U × (V ⧸ U)` is topologically `K`-linearly isomorphic to `V` via a
splitting whose first inclusion `u ↦ (u, 0)` is `U.subtype`. -/
noncomputable def openSubmoduleProdQuotientEquiv {F : Type*} {W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    {U : Submodule F W} (hU : IsOpen (U : Set W)) :
    (U × (W ⧸ U)) ≃L[F] W := by
  have hdiscQ : DiscreteTopology (W ⧸ U) := discreteTopology_quotient_of_isOpen hU
  let C : Submodule F W := Classical.choose (Submodule.exists_isCompl U)
  have hUC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  have htop : U.IsTopCompl C := by
    rw [Submodule.isTopCompl_comm]
    refine ⟨hUC.symm, ?_⟩
    let pC : W →+ W := (C.projection U hUC.symm).toAddMonoidHom
    change Continuous pC
    refine continuous_of_continuousAt_zero pC ?_
    rw [ContinuousAt, map_zero]
    exact tendsto_nhds_of_eventually_eq
      (Filter.mem_of_superset (hU.mem_nhds U.zero_mem) fun u hu ↦
        Submodule.projection_apply_right hUC.symm ⟨u, hu⟩)
  let eUC : (U × C) ≃L[F] W := U.prodEquivOfIsTopCompl C htop
  let eQC : (W ⧸ U) ≃L[F] C := U.quotientEquivOfIsTopCompl C htop
  exact ((ContinuousLinearEquiv.refl F U).prodCongr eQC).trans eUC

@[simp]
theorem openSubmoduleProdQuotientEquiv_inl {F : Type*} {W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    {U : Submodule F W} (hU : IsOpen (U : Set W)) (u : U) :
    openSubmoduleProdQuotientEquiv hU (u, 0) = (u : W) := by
  simp [openSubmoduleProdQuotientEquiv, Submodule.prodEquivOfIsTopCompl_apply]

/-- Lefschetz duality (reflexivity of linearly compact `K`-spaces): for every linearly compact
`K`-space `V`, the canonical evaluation map `lefschetzEval : V →L[K] DiscreteDual K (V →L[K] K)`
is a topological `K`-linear isomorphism. -/
noncomputable def lefschetzEvalEquiv (K : Type v) (V : Type u) [Field K] [TopologicalSpace K]
    [DiscreteTopology K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLinearlyCompact K V] :
    V ≃L[K] DiscreteDual K (V →L[K] K) := by
  have hinj : Function.Injective (lefschetzEval (K := K) (V := V)) := by
    intro v₁ v₂ h12
    rw [← sub_eq_zero]
    by_contra hv0
    have hv : lefschetzEval (K := K) (V := V) (v₁ - v₂) = 0 := by
      rw [map_sub, h12, sub_self]
    obtain ⟨V₀, _, hV₀_open, _, h0V₀, hvV₁, hdisj⟩ := t2_separation (Ne.symm hv0)
    rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)).mem_iff.mp
      (hV₀_open.mem_nhds h0V₀) with ⟨U, hU_open, hU_sub⟩
    have hvU : v₁ - v₂ ∉ U := fun h ↦ Set.disjoint_left.mp hdisj (hU_sub h) hvV₁
    have hqv0 : U.mkQ (v₁ - v₂) ≠ 0 := fun h0 ↦ hvU ((Submodule.Quotient.mk_eq_zero U).mp h0)
    let bQ := Module.Basis.ofVectorSpace K (V ⧸ U)
    have hsupp : (bQ.repr (U.mkQ (v₁ - v₂))).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (bQ.repr.map_ne_zero_iff.mpr hqv0)
    rcases hsupp with ⟨i, hi⟩
    have hdiscQ : DiscreteTopology (V ⧸ U) := discreteTopology_quotient_of_isOpen hU_open
    let ψQ : (V ⧸ U) →L[K] K :=
      { toLinearMap := bQ.coord i
        cont := continuous_of_discreteTopology }
    let φ : V →L[K] K := ψQ.comp U.mkQL
    have hφv : φ (v₁ - v₂) = 0 := DFunLike.congr_fun hv φ
    exact (Finsupp.mem_support_iff.mp hi) hφv
  have hsurj : Function.Surjective (lefschetzEval (K := K) (V := V)) := by
    intro Ψ
    have hrange_lc :
        @IsLinearlyCompact K (LinearMap.range (lefschetzEval (K := K) (V := V) :
          V →ₗ[K] DiscreteDual K (V →L[K] K))) _ _ _ _ :=
      IsLinearlyCompact.range_continuousLinearMap (lefschetzEval (K := K) (V := V))
    have hrange_cl :
        IsClosed (LinearMap.range (lefschetzEval (K := K) (V := V) :
          V →ₗ[K] DiscreteDual K (V →L[K] K)) : Set (DiscreteDual K (V →L[K] K))) :=
      IsLinearlyCompact.isClosed_submodule hrange_lc
    suffices Ψ ∈ closure (LinearMap.range (lefschetzEval (K := K) (V := V) :
        V →ₗ[K] DiscreteDual K (V →L[K] K)) : Set (DiscreteDual K (V →L[K] K))) by
      rw [hrange_cl.closure_eq] at this
      exact this
    rw [mem_closure_iff_nhds]
    intro t ht
    rw [DiscreteDual.isInducing_coeFn.nhds_eq_comap] at ht
    rcases ht with ⟨t_pi, ht_pi, ht_sub⟩
    rw [nhds_pi] at ht_pi
    rcases (Filter.hasBasis_pi fun φ : V →L[K] K ↦
      (nhds_discrete K ▸ Filter.hasBasis_pure (Ψ φ) :
        (𝓝 (Ψ φ)).HasBasis (fun _ : Unit ↦ True) (fun _ ↦ {Ψ φ}))).mem_iff.mp ht_pi with
      ⟨⟨I, _⟩, ⟨hIfin, -⟩, hpi_sub⟩
    classical
    let Ifin : Finset (V →L[K] K) := hIfin.toFinset
    let U : Submodule K V := ⨅ φ ∈ Ifin, LinearMap.ker (φ : V →ₗ[K] K)
    have hU_open : IsOpen (U : Set V) := by
      have hU_eq : (U : Set V) = ⋂ φ ∈ Ifin, (φ : V → K) ⁻¹' ({0} : Set K) := by
        ext v
        simp [U]
      rw [hU_eq]
      exact isOpen_biInter_finset fun φ _ ↦ (isOpen_discrete _).preimage φ.continuous
    have hFD : FiniteDimensional K (V ⧸ U) :=
      IsLinearlyCompact.finiteDimensional_quotient_of_isOpen hU_open
    have hdiscQ : DiscreteTopology (V ⧸ U) := discreteTopology_quotient_of_isOpen hU_open
    let liftQ : Module.Dual K (V ⧸ U) →ₗ[K] (V →L[K] K) :=
      { toFun := fun ψ ↦
          { toLinearMap := ψ.comp U.mkQ
            cont := (continuous_of_discreteTopology (α := V ⧸ U)).comp U.continuous_mkQ }
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    let ΨQ : Module.Dual K (Module.Dual K (V ⧸ U)) :=
      (DiscreteDual.toLinearMap Ψ).comp liftQ
    let q : V ⧸ U := (Module.evalEquiv K (V ⧸ U)).symm ΨQ
    rcases U.mkQ_surjective q with ⟨v, hvq⟩
    refine ⟨lefschetzEval v, ?_, v, rfl⟩
    apply ht_sub
    apply hpi_sub
    intro φ hφI
    simp only [Set.mem_singleton_iff]
    have hker : U ≤ LinearMap.ker (φ : V →ₗ[K] K) :=
      iInf₂_le φ (hIfin.mem_toFinset.mpr hφI)
    let ψφ : Module.Dual K (V ⧸ U) := U.liftQ (φ : V →ₗ[K] K) hker
    have hlift_eq : liftQ ψφ = φ := by
      ext x
      exact U.liftQ_apply (φ : V →ₗ[K] K) (h := hker) x
    calc
      lefschetzEval v φ = φ v := rfl
      _ = ψφ (U.mkQ v) := (U.liftQ_apply (φ : V →ₗ[K] K) (h := hker) v).symm
      _ = ψφ q := by rw [hvq]
      _ = Module.evalEquiv K (V ⧸ U) q ψφ := rfl
      _ = ΨQ ψφ := by rw [(Module.evalEquiv K (V ⧸ U)).apply_symm_apply]
      _ = Ψ (liftQ ψφ) := rfl
      _ = Ψ φ := by rw [hlift_eq]
  exact ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact lefschetzEval ⟨hinj, hsurj⟩

@[simp]
theorem lefschetzEvalEquiv_apply {K : Type v} {V : Type u} [Field K] [TopologicalSpace K]
    [DiscreteTopology K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsLinearlyCompact K V] (v : V) (φ : V →L[K] K) :
    lefschetzEvalEquiv K V v φ = φ v := by
  rfl

/-- Dual Lefschetz isomorphism for abstract `K`-vector spaces: for every `K`-vector space `E`,
the evaluation map `e ↦ (φ ↦ φ e)` is a `K`-linear isomorphism from `E` onto the continuous
`K`-linear dual `DiscreteDual K E →L[K] K`. -/
noncomputable def lefschetzDiscreteEquiv (K : Type v) (E : Type u) [Field K]
    [TopologicalSpace K] [DiscreteTopology K] [AddCommGroup E] [Module K E] :
    E ≃ₗ[K] (DiscreteDual K E →L[K] K) := by
  let ev : E →ₗ[K] (DiscreteDual K E →L[K] K) :=
    { toFun := fun e ↦
        { toFun := fun φ ↦ φ e
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := DiscreteDual.continuous_eval e }
      map_add' := fun _ _ ↦ by
        ext φ
        exact map_add φ _ _
      map_smul' := fun _ _ ↦ by
        ext φ
        exact map_smul φ _ _ }
  have hinj : Function.Injective ev := by
    intro e₁ e₂ h12
    rw [← sub_eq_zero]
    by_contra he0
    have he : ev (e₁ - e₂) = 0 := by
      rw [map_sub, h12, sub_self]
    let b := Module.Basis.ofVectorSpace K E
    rcases Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr he0) with ⟨i, hi⟩
    have h0 : DiscreteDual.ofLinearMap (b.coord i) (e₁ - e₂) = 0 :=
      DFunLike.congr_fun he (DiscreteDual.ofLinearMap (b.coord i))
    exact (Finsupp.mem_support_iff.mp hi) h0
  have hsurj : Function.Surjective ev := by
    intro Φ
    let b := Module.Basis.ofVectorSpace K E
    let eB := DiscreteDual.basisEquivPi b
    let Ψ : (Module.Basis.ofVectorSpaceIndex K E → K) →L[K] K :=
      Φ.comp eB.symm.toContinuousLinearMap
    have h0 : Ψ ⁻¹' ({0} : Set K) ∈ 𝓝 (0 : Module.Basis.ofVectorSpaceIndex K E → K) :=
      ((isOpen_discrete _).preimage Ψ.continuous).mem_nhds (map_zero Ψ)
    rw [nhds_pi] at h0
    rcases (Filter.hasBasis_pi fun _ : Module.Basis.ofVectorSpaceIndex K E ↦
      (nhds_discrete K ▸ Filter.hasBasis_pure (0 : K) :
        (𝓝 (0 : K)).HasBasis (fun _ : Unit ↦ True) (fun _ ↦ {(0 : K)}))).mem_iff.mp h0 with
      ⟨⟨I, _⟩, ⟨hIfin, -⟩, hpi_sub⟩
    classical
    let Ifin := hIfin.toFinset
    let e : E := ∑ i ∈ Ifin, Ψ (Pi.single i 1) • b i
    refine ⟨e, ?_⟩
    ext φ
    let g : Module.Basis.ofVectorSpaceIndex K E → K := eB φ
    let g_fin : Module.Basis.ofVectorSpaceIndex K E → K :=
      ∑ i ∈ Ifin, g i • Pi.single i (1 : K)
    have hdiff_zero : Ψ (g - g_fin) = 0 := by
      apply hpi_sub
      intro i hiI
      simp only [Set.mem_singleton_iff, Pi.sub_apply]
      have hi_fin : i ∈ Ifin := hIfin.mem_toFinset.mpr hiI
      have hgfin_i : g_fin i = g i := by
        simp only [g_fin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji.symm]
        · intro hi
          exact (hi hi_fin).elim
      rw [hgfin_i, sub_self]
    have hΨg : Ψ g = Ψ g_fin := sub_eq_zero.mp (by rw [← map_sub]; exact hdiff_zero)
    have hΦφ : Φ φ = Ψ g := by
      change Φ φ = Φ (eB.symm (eB φ))
      rw [eB.symm_apply_apply]
    calc
      ev e φ = φ e := rfl
      _ = ∑ i ∈ Ifin, Ψ (Pi.single i 1) * φ (b i) := by
            simp only [e, map_sum, map_smul, smul_eq_mul]
      _ = ∑ i ∈ Ifin, g i * Ψ (Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change _ = eB φ i * _
            rw [DiscreteDual.basisEquivPi_apply, mul_comm]
      _ = Ψ g_fin := by
            simp only [g_fin, map_sum, map_smul, smul_eq_mul]
      _ = Φ φ := by rw [← hΨg, hΦφ]
  exact LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩

@[simp]
theorem lefschetzDiscreteEquiv_apply {K : Type v} {E : Type u} [Field K] [TopologicalSpace K]
    [DiscreteTopology K] [AddCommGroup E] [Module K E] (e : E) (φ : DiscreteDual K E) :
    lefschetzDiscreteEquiv K E e φ = φ e := rfl

/-- Topological version of `lefschetzDiscreteEquiv`: when `E` and `DiscreteDual K E →L[K] K` both
carry the discrete topology, the evaluation map is a topological `K`-linear isomorphism. -/
noncomputable def lefschetzDiscreteContinuousEquiv (K : Type v) (E : Type u) [Field K]
    [TopologicalSpace K] [DiscreteTopology K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] [DiscreteTopology E]
    [tD : TopologicalSpace (DiscreteDual K E →L[K] K)]
    [@DiscreteTopology (DiscreteDual K E →L[K] K) tD] :
    E ≃L[K] (DiscreteDual K E →L[K] K) where
  toLinearEquiv := lefschetzDiscreteEquiv K E
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Structure theorem for linearly compact vector spaces: every linearly compact `K`-space `V` is
topologically `K`-linearly isomorphic to a direct product `ι → K` of one-dimensional discrete
`K`-spaces (specifically with index type `ι = Module.Basis.ofVectorSpaceIndex K (V →L[K] K)`). -/
theorem IsLinearlyCompact.exists_continuousLinearEquiv_pi {K : Type v} [Field K]
    [TopologicalSpace K] [DiscreteTopology K] (V : Type u) [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] :
    ∃ (ι : Type (max u v)) (_ : V ≃L[K] (ι → K)),
      Nonempty (Module.Basis ι K (V →L[K] K)) := by
  let b := Module.Basis.ofVectorSpace K (V →L[K] K)
  refine ⟨Module.Basis.ofVectorSpaceIndex K (V →L[K] K),
    (lefschetzEvalEquiv K V).trans (DiscreteDual.basisEquivPi b), ⟨b⟩⟩

/-- Universe-simplified product representation when `K : Type u` and `V : Type u` live in the same
universe: `V` is topologically `K`-linearly isomorphic to `ι → K` for some `ι : Type u`. -/
theorem IsLinearlyCompact.exists_continuousLinearEquiv_pi' {K' V' : Type u} [Field K']
    [TopologicalSpace K'] [DiscreteTopology K'] [AddCommGroup V'] [Module K' V']
    [TopologicalSpace V'] [IsLinearlyCompact K' V'] :
    ∃ ι : Type u, Nonempty (V' ≃L[K'] (ι → K')) := by
  rcases IsLinearlyCompact.exists_continuousLinearEquiv_pi (K := K') V' with ⟨ι, e, -⟩
  exact ⟨ι, ⟨e⟩⟩

/-- Direct-sum decomposition of a locally linearly compact `K`-vector space: for every open
linearly compact `K`-subspace `U : OpenLCSubspace K V`, `V` is topologically `K`-linearly
isomorphic to `U.1 × (V ⧸ U.1)`, where `U.1` is linearly compact and `V ⧸ U.1` is discrete. -/
theorem IsLocallyLinearlyCompact.exists_prod_equiv {F : Type*} {W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [TopologicalSpace W] [IsLocallyLinearlyCompact F W]
    (U : OpenLCSubspace F W) :
    DiscreteTopology (W ⧸ U.1) ∧ IsLinearlyCompact F U.1 ∧
      ∃ e : (U.1 × (W ⧸ U.1)) ≃L[F] W, ∀ u : U.1, e (u, 0) = (u : W) :=
  ⟨discreteTopology_quotient_of_isOpen U.2.1, U.2.2,
    openSubmoduleProdQuotientEquiv U.2.1, openSubmoduleProdQuotientEquiv_inl U.2.1⟩

end LefschetzAndP11

end Papers.arxiv_1809_02144
