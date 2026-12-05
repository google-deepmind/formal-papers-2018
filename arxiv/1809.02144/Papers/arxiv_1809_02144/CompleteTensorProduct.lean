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

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.UniformSpace.Completion
public import Papers.arxiv_1809_02144.LinearlyCompactDuality

import Mathlib.Data.Finset.Basic

/-!
# Complete Tensor Product of Linearly Compact Vector Spaces

This module formalizes the complete tensor product $V \widehat{\otimes}_K W$ of linearly compact
vector spaces over a discrete field $K$ in Lean with standard axioms, proving its existence,
universal property for continuous $K$-bilinear maps, realization as both the projective limit
of discrete finite-dimensional tensor products and the completion of the algebraic tensor
product, functoriality, and natural isomorphisms $V \widehat{\otimes}_K K \cong_{\mathrm{top}} V$
and $K \widehat{\otimes}_K W \cong_{\mathrm{top}} W$.

## Main declarations

* `Papers.arxiv_1809_02144.ContinuousBilinearMap`: jointly continuous `K`-bilinear maps
  `V × W → Z` between topological `K`-vector spaces.
* `Papers.arxiv_1809_02144.IsCompleteTensorProduct`: universal property characterizing
  complete tensor products of linearly compact `K`-spaces at any target universe `z`, together with
  uniqueness up to canonical topological `K`-linear isomorphism
  (`IsCompleteTensorProduct.uniqueEquiv`).
* `Papers.arxiv_1809_02144.CompleteTensorProduct`: explicit construction of `V widehat⊗[K] W`
  as the inverse limit $\varprojlim_{(U, U')} (V ⧸ U) \otimes_K (W ⧸ U')$ over open
  `K`-subspaces `U ≤ V` and `U' ≤ W`.
* `Papers.arxiv_1809_02144.CompleteTensorProduct.isLinearlyCompact`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.isCompleteTensorProduct`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.lift`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.lift_unique`: proof that
  `CompleteTensorProduct K V W` is linearly compact and satisfies the universal property for
  continuous bilinear maps into any linearly compact `K`-space.
* `Papers.arxiv_1809_02144.CompleteTensorProduct.denseRange_fromTensorProduct`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.completionEquiv`: density of the algebraic
  tensor product `V ⊗[K] W` inside `CompleteTensorProduct K V W` and topological isomorphism
  with the uniform completion of `V ⊗[K] W` under the projective kernel topology.
* `Papers.arxiv_1809_02144.CompleteTensorProduct.map`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.congr`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.rid`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.lid`: functoriality and natural
  isomorphisms $V \widehat{\otimes}_K K \cong_{\mathrm{top}} V$ and
  $K \widehat{\otimes}_K W \cong_{\mathrm{top}} W$.

## Source correspondence

* `arXiv:1809.02144v1`, Section 2.2:
  - Universal property and uniqueness: `ContinuousBilinearMap`, `IsCompleteTensorProduct`,
    `IsCompleteTensorProduct.uniqueEquiv`.
  - Proposition `prop:ctp`: `CompleteTensorProduct`,
    `CompleteTensorProduct.isLinearlyCompact`, `CompleteTensorProduct.isCompleteTensorProduct`,
    `CompleteTensorProduct.denseRange_fromTensorProduct`,
    `CompleteTensorProduct.completionEquiv`.
  - Functoriality and Equation `eq:ctp`: `CompleteTensorProduct.map`,
    `CompleteTensorProduct.congr`, `CompleteTensorProduct.rid`, `CompleteTensorProduct.lid`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Pointwise TensorProduct

namespace Papers.arxiv_1809_02144

universe u v w z

/-! ### Continuous Bilinear Maps and Universal Property -/

/-- A jointly continuous `K`-bilinear map `V × W → Z` between topological `K`-vector spaces. -/
structure ContinuousBilinearMap (K : Type v) (V : Type u) (W : Type w) (Z : Type z)
    [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W]
    [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] where
  /-- The underlying algebraic `K`-bilinear map. -/
  toLinearMap : V →ₗ[K] W →ₗ[K] Z
  /-- Joint continuity on `V × W`. -/
  cont : Continuous (fun p : V × W ↦ toLinearMap p.1 p.2)

namespace ContinuousBilinearMap

section Basic

variable {K : Type v} {V : Type u} {W : Type w} {Z : Type z}
  [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]
  [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]

instance : CoeFun (ContinuousBilinearMap K V W Z) (fun _ ↦ V → W → Z) where
  coe f := fun v w ↦ f.toLinearMap v w

@[ext]
theorem ext {f g : ContinuousBilinearMap K V W Z} (h : ∀ v w, f v w = g v w) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  congr 1
  exact LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ h v w

@[simp]
theorem coe_mk (f : V →ₗ[K] W →ₗ[K] Z) (hf : Continuous fun p : V × W ↦ f p.1 p.2) (v : V) (w : W) :
    (⟨f, hf⟩ : ContinuousBilinearMap K V W Z) v w = f v w := rfl

theorem map_add_left (f : ContinuousBilinearMap K V W Z) (v₁ v₂ : V) (w : W) :
    f (v₁ + v₂) w = f v₁ w + f v₂ w := by
  change f.toLinearMap (v₁ + v₂) w = f.toLinearMap v₁ w + f.toLinearMap v₂ w
  rw [map_add, LinearMap.add_apply]

@[simp]
theorem map_add_right (f : ContinuousBilinearMap K V W Z) (v : V) (w₁ w₂ : W) :
    f v (w₁ + w₂) = f v w₁ + f v w₂ :=
  map_add (f.toLinearMap v) w₁ w₂

theorem map_smul_left (f : ContinuousBilinearMap K V W Z) (c : K) (v : V) (w : W) :
    f (c • v) w = c • f v w := by
  change f.toLinearMap (c • v) w = c • f.toLinearMap v w
  rw [map_smul, LinearMap.smul_apply]

theorem map_smul_right (f : ContinuousBilinearMap K V W Z) (c : K) (v : V) (w : W) :
    f v (c • w) = c • f v w :=
  map_smul (f.toLinearMap v) c w

theorem map_zero_left (f : ContinuousBilinearMap K V W Z) (w : W) : f 0 w = 0 := by
  change f.toLinearMap 0 w = 0
  rw [map_zero, LinearMap.zero_apply]

@[simp]
theorem map_zero_right (f : ContinuousBilinearMap K V W Z) (v : V) : f v 0 = 0 :=
  map_zero (f.toLinearMap v)

theorem continuous (f : ContinuousBilinearMap K V W Z) : Continuous fun p : V × W ↦ f p.1 p.2 :=
  f.cont

/-- Post-composition of a continuous `K`-bilinear map with a continuous `K`-linear map. -/
def compLeft {Z' : Type*} [AddCommGroup Z'] [Module K Z'] [TopologicalSpace Z']
    (g : Z →L[K] Z') (f : ContinuousBilinearMap K V W Z) : ContinuousBilinearMap K V W Z' where
  toLinearMap :=
    { toFun := fun v ↦ g.toLinearMap.comp (f.toLinearMap v)
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
        change g (f.toLinearMap (v₁ + v₂) w) = g (f.toLinearMap v₁ w) + g (f.toLinearMap v₂ w)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
        change g (f.toLinearMap (c • v) w) = c • g (f.toLinearMap v w)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
  cont := g.continuous.comp f.cont

@[simp]
theorem compLeft_apply {Z' : Type*} [AddCommGroup Z'] [Module K Z'] [TopologicalSpace Z']
    (g : Z →L[K] Z') (f : ContinuousBilinearMap K V W Z) (v : V) (w : W) :
    compLeft g f v w = g (f v w) := rfl

/-- Pre-composition of a continuous `K`-bilinear map with continuous `K`-linear maps. -/
def compRight {V' W' : Type*} [AddCommGroup V'] [Module K V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module K W'] [TopologicalSpace W']
    (f : ContinuousBilinearMap K V W Z) (g₁ : V' →L[K] V) (g₂ : W' →L[K] W) :
    ContinuousBilinearMap K V' W' Z where
  toLinearMap := f.toLinearMap.compl₁₂ g₁.toLinearMap g₂.toLinearMap
  cont := f.cont.comp (g₁.continuous.prodMap g₂.continuous)

@[simp]
theorem compRight_apply {V' W' : Type*} [AddCommGroup V'] [Module K V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module K W'] [TopologicalSpace W']
    (f : ContinuousBilinearMap K V W Z) (g₁ : V' →L[K] V) (g₂ : W' →L[K] W) (v' : V') (w' : W') :
    compRight f g₁ g₂ v' w' = f (g₁ v') (g₂ w') := rfl

end Basic

end ContinuousBilinearMap

/-- Universal property of a complete tensor product `(T, b)` of two linearly compact `K`-spaces
`V` and `W` relative to linearly compact targets in universe `z`: `T` is linearly compact,
`b : V × W → T` is a continuous `K`-bilinear map, and every continuous `K`-bilinear map
`β : V × W → Z` into a linearly compact `K`-space `Z : Type z` factors uniquely through `b` via a
continuous `K`-linear map `T →L[K] Z`. -/
structure IsCompleteTensorProduct (K : Type v) (V : Type u) (W : Type w) (T : Type*)
    [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup T] [Module K T] [TopologicalSpace T]
    (b : ContinuousBilinearMap K V W T) : Prop where
  /-- `T` is linearly compact. -/
  isLinearlyCompact : IsLinearlyCompact K T
  /-- Every continuous `K`-bilinear map into a linearly compact `K`-space `Z : Type z` factors
  uniquely through `b`. -/
  universal : ∀ (Z : Type z) [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z),
    ∃! (f : T →L[K] Z), ContinuousBilinearMap.compLeft f b = β

/-- Uniqueness up to topological `K`-linear isomorphism of any two models of the complete tensor
product `T₁, T₂` of `V` and `W` (when both lie in the target universe `z`). -/
noncomputable def IsCompleteTensorProduct.uniqueEquiv {K : Type v} {V : Type u} {W : Type w}
    {T₁ : Type z} {T₂ : Type z} [Field K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup T₁] [Module K T₁] [TopologicalSpace T₁]
    [AddCommGroup T₂] [Module K T₂] [TopologicalSpace T₂]
    {b₁ : ContinuousBilinearMap K V W T₁} {b₂ : ContinuousBilinearMap K V W T₂}
    (h₁ : IsCompleteTensorProduct.{u, v, w, z} K V W T₁ b₁)
    (h₂ : IsCompleteTensorProduct.{u, v, w, z} K V W T₂ b₂) :
    T₁ ≃L[K] T₂ := by
  classical
  have hlc1 : IsLinearlyCompact K T₁ := h₁.isLinearlyCompact
  have hlc2 : IsLinearlyCompact K T₂ := h₂.isLinearlyCompact
  have h12 := h₁.universal T₂ b₂
  have h21 := h₂.universal T₁ b₁
  let f12 : T₁ →L[K] T₂ := Classical.choose h12
  have hf12 : ContinuousBilinearMap.compLeft f12 b₁ = b₂ ∧
      ∀ g : T₁ →L[K] T₂, ContinuousBilinearMap.compLeft g b₁ = b₂ → g = f12 :=
    Classical.choose_spec h12
  let f21 : T₂ →L[K] T₁ := Classical.choose h21
  have hf21 : ContinuousBilinearMap.compLeft f21 b₂ = b₁ ∧
      ∀ g : T₂ →L[K] T₁, ContinuousBilinearMap.compLeft g b₂ = b₁ → g = f21 :=
    Classical.choose_spec h21
  have h11 := h₁.universal T₁ b₁
  have hcomp1 : ContinuousBilinearMap.compLeft (f21.comp f12) b₁ = b₁ := by
    ext v w
    change f21 (f12 (b₁ v w)) = b₁ v w
    have hv1 : f12 (b₁ v w) = b₂ v w :=
      congrArg (fun φ : ContinuousBilinearMap K V W T₂ ↦ φ v w) hf12.1
    rw [hv1]
    exact congrArg (fun φ : ContinuousBilinearMap K V W T₁ ↦ φ v w) hf21.1
  have hid1 : ContinuousBilinearMap.compLeft (ContinuousLinearMap.id K T₁) b₁ = b₁ := by
    ext v w; rfl
  have h22 := h₂.universal T₂ b₂
  have hcomp2 : ContinuousBilinearMap.compLeft (f12.comp f21) b₂ = b₂ := by
    ext v w
    change f12 (f21 (b₂ v w)) = b₂ v w
    have hv2 : f21 (b₂ v w) = b₁ v w :=
      congrArg (fun φ : ContinuousBilinearMap K V W T₁ ↦ φ v w) hf21.1
    rw [hv2]
    exact congrArg (fun φ : ContinuousBilinearMap K V W T₂ ↦ φ v w) hf12.1
  have hid2 : ContinuousBilinearMap.compLeft (ContinuousLinearMap.id K T₂) b₂ = b₂ := by
    ext v w; rfl
  have hleft : f21.comp f12 = ContinuousLinearMap.id K T₁ := by
    rcases h11 with ⟨g, -, hg_uniq⟩
    exact (hg_uniq _ hcomp1).trans (hg_uniq _ hid1).symm
  have hright : f12.comp f21 = ContinuousLinearMap.id K T₂ := by
    rcases h22 with ⟨g, -, hg_uniq⟩
    exact (hg_uniq _ hcomp2).trans (hg_uniq _ hid2).symm
  have hbij : Function.Bijective f12 :=
    ⟨fun x y hxy ↦ by
      have h := congrArg (fun z ↦ f21 z) hxy
      simpa [ContinuousLinearMap.comp_apply] using
        (DFunLike.congr_fun hleft x).symm.trans (h.trans (DFunLike.congr_fun hleft y)),
     fun y ↦ ⟨f21 y, DFunLike.congr_fun hright y⟩⟩
  let _ : IsLinearlyCompact K T₁ := hlc1
  let _ : IsLinearlyCompact K T₂ := hlc2
  exact ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact f12 hbij

@[simp]
theorem IsCompleteTensorProduct.uniqueEquiv_apply {K : Type v} {V : Type u} {W : Type w}
    {T₁ : Type z} {T₂ : Type z} [Field K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup T₁] [Module K T₁] [TopologicalSpace T₁]
    [AddCommGroup T₂] [Module K T₂] [TopologicalSpace T₂]
    {b₁ : ContinuousBilinearMap K V W T₁} {b₂ : ContinuousBilinearMap K V W T₂}
    (h₁ : IsCompleteTensorProduct.{u, v, w, z} K V W T₁ b₁)
    (h₂ : IsCompleteTensorProduct.{u, v, w, z} K V W T₂ b₂)
    (v : V) (w : W) :
    IsCompleteTensorProduct.uniqueEquiv h₁ h₂ (b₁ v w) = b₂ v w := by
  classical
  let _ : IsLinearlyCompact K T₁ := h₁.isLinearlyCompact
  let _ : IsLinearlyCompact K T₂ := h₂.isLinearlyCompact
  have h := (Classical.choose_spec (h₁.universal T₂ b₂)).1
  exact congrArg (fun φ : ContinuousBilinearMap K V W T₂ ↦ φ v w) h

/-! ### Construction of `CompleteTensorProduct K V W` -/

section TensorProjectiveSystem

variable (K : Type v) (V : Type u) (W : Type w) [Field K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

/-- The projective system $(V \mathbin{/} U) \otimes_K (W \mathbin{/} U')$ indexed by pairs
`(U, U') : (OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ`, where each tensor product carries the
discrete topology. -/
noncomputable def tensorProjectiveSystem :
    ProjectiveSystem.{max u w, v, max u w} K ((OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ) where
  obj p := (V ⧸ (OrderDual.ofDual p.1).1) ⊗[K] (W ⧸ (OrderDual.ofDual p.2).1)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  topologicalSpace _ := ⊥
  map {p₁ p₂} h :=
    let _t₁ : TopologicalSpace
        ((V ⧸ (OrderDual.ofDual p₁.1).1) ⊗[K] (W ⧸ (OrderDual.ofDual p₁.2).1)) := ⊥
    let _t₂ : TopologicalSpace
        ((V ⧸ (OrderDual.ofDual p₂.1).1) ⊗[K] (W ⧸ (OrderDual.ofDual p₂.2).1)) := ⊥
    let q₁ : (V ⧸ (OrderDual.ofDual p₂.1).1) →ₗ[K] (V ⧸ (OrderDual.ofDual p₁.1).1) :=
      (OrderDual.ofDual p₂.1).1.liftQ (OrderDual.ofDual p₁.1).1.mkQ
        ((Submodule.ker_mkQ (OrderDual.ofDual p₁.1).1).symm ▸ h.1)
    let q₂ : (W ⧸ (OrderDual.ofDual p₂.2).1) →ₗ[K] (W ⧸ (OrderDual.ofDual p₁.2).1) :=
      (OrderDual.ofDual p₂.2).1.liftQ (OrderDual.ofDual p₁.2).1.mkQ
        ((Submodule.ker_mkQ (OrderDual.ofDual p₁.2).1).symm ▸ h.2)
    { toLinearMap := TensorProduct.map q₁ q₂
      cont := by
        let _ : TopologicalSpace
            ((V ⧸ (OrderDual.ofDual p₁.1).1) ⊗[K] (W ⧸ (OrderDual.ofDual p₁.2).1)) := ⊥
        let _ : DiscreteTopology
            ((V ⧸ (OrderDual.ofDual p₂.1).1) ⊗[K] (W ⧸ (OrderDual.ofDual p₂.2).1)) := ⟨rfl⟩
        exact continuous_of_discreteTopology }
  map_refl p x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        rcases (OrderDual.ofDual p.1).1.mkQ_surjective a with ⟨v, rfl⟩
        rcases (OrderDual.ofDual p.2).1.mkQ_surjective b with ⟨w, rfl⟩
        rfl
    | add x y hx hy =>
        rw [map_add, hx, hy]
  map_comp {p₁ p₂ p₃} _ _ x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        rcases (OrderDual.ofDual p₃.1).1.mkQ_surjective a with ⟨v, rfl⟩
        rcases (OrderDual.ofDual p₃.2).1.mkQ_surjective b with ⟨w, rfl⟩
        rfl
    | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy]

end TensorProjectiveSystem

/-- The complete tensor product $V \widehat{\otimes}_K W$ of two topological `K`-vector spaces `V`
and `W`, constructed as the projective limit of `(V ⧸ U) ⊗[K] (W ⧸ U')` over open `K`-subspaces
`U ≤ V` and `U' ≤ W`. -/
def CompleteTensorProduct (K : Type v) (V : Type u) (W : Type w) [Field K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] : Type (max u w) :=
  (tensorProjectiveSystem K V W).InvLim

namespace CompleteTensorProduct

section Instances

variable {K : Type v} {V : Type u} {W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

noncomputable instance : AddCommGroup (CompleteTensorProduct K V W) :=
  inferInstanceAs (AddCommGroup (tensorProjectiveSystem K V W).InvLim)

noncomputable instance : Module K (CompleteTensorProduct K V W) :=
  inferInstanceAs (Module K (tensorProjectiveSystem K V W).InvLim)

noncomputable instance : TopologicalSpace (CompleteTensorProduct K V W) :=
  inferInstanceAs (TopologicalSpace (tensorProjectiveSystem K V W).InvLim)

/-- Canonical projection
$\mathrm{proj}_{U, U'} : V \widehat{\otimes}_K W \to_L (V / U) \otimes_K (W / U')$. -/
noncomputable def proj (U : OpenSubmodule K V) (U' : OpenSubmodule K W) :
    CompleteTensorProduct K V W →L[K]
      ((tensorProjectiveSystem K V W).obj (OrderDual.toDual U, OrderDual.toDual U')) :=
  (tensorProjectiveSystem K V W).proj (OrderDual.toDual U, OrderDual.toDual U')

@[simp]
theorem proj_map {U₁ U₂ : OpenSubmodule K V} {U'₁ U'₂ : OpenSubmodule K W}
    (h₁ : U₂.1 ≤ U₁.1) (h₂ : U'₂.1 ≤ U'₁.1) (x : CompleteTensorProduct K V W) :
    (tensorProjectiveSystem K V W).map
      (i := (OrderDual.toDual U₁, OrderDual.toDual U'₁))
      (j := (OrderDual.toDual U₂, OrderDual.toDual U'₂)) ⟨h₁, h₂⟩
      (proj U₂ U'₂ x) = proj U₁ U'₁ x :=
  (tensorProjectiveSystem K V W).map_proj ⟨h₁, h₂⟩ x

@[ext]
theorem ext {x y : CompleteTensorProduct K V W}
    (h : ∀ (U : OpenSubmodule K V) (U' : OpenSubmodule K W), proj U U' x = proj U U' y) :
    x = y := by
  refine Subtype.ext (funext fun p ↦ ?_)
  exact h (OrderDual.ofDual p.1) (OrderDual.ofDual p.2)

instance : T2Space (CompleteTensorProduct K V W) := by
  let _ : ∀ p, T2Space ((tensorProjectiveSystem K V W).obj p) := fun p ↦
    @DiscreteTopology.toT2Space _ ((tensorProjectiveSystem K V W).topologicalSpace p) ⟨rfl⟩
  exact inferInstanceAs (T2Space (tensorProjectiveSystem K V W).InvLim)

instance : IsTopologicalAddGroup (CompleteTensorProduct K V W) := by
  let S := tensorProjectiveSystem K V W
  have hcont_add : Continuous (fun p : S.InvLim × S.InvLim ↦ p.1 + p.2) := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hi : DiscreteTopology (S.obj i) := ⟨rfl⟩
    let _ : ContinuousAdd (S.obj i) := ⟨continuous_of_discreteTopology⟩
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  have hcont_neg : Continuous (fun x : S.InvLim ↦ -x) := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hi : DiscreteTopology (S.obj i) := ⟨rfl⟩
    let _ : ContinuousNeg (S.obj i) := ⟨continuous_of_discreteTopology⟩
    exact continuous_neg.comp ((continuous_apply i).comp continuous_subtype_val)
  exact @IsTopologicalAddGroup.mk S.InvLim _ _
    ⟨hcont_add⟩ ⟨hcont_neg⟩

instance : IsLinearTopology K (CompleteTensorProduct K V W) := by
  let S := tensorProjectiveSystem K V W
  have hp_open : ∀ p : (OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ,
      IsOpen ((LinearMap.ker ((S.proj p : S.InvLim →L[K] S.obj p) :
        S.InvLim →ₗ[K] S.obj p) :
        Submodule K S.InvLim) : Set S.InvLim) := by
    intro p
    have hpre : ((LinearMap.ker ((S.proj p : S.InvLim →L[K] S.obj p) :
        S.InvLim →ₗ[K] S.obj p) : Submodule K S.InvLim) : Set S.InvLim) =
        S.proj p ⁻¹' ({0} : Set (S.obj p)) := rfl
    rw [hpre]
    have hdisc : DiscreteTopology (S.obj p) := ⟨rfl⟩
    exact (isOpen_discrete _).preimage (S.proj p).continuous
  let subOfFin : Finset ((OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ) →
      Submodule K S.InvLim :=
    fun F ↦ ⨅ p ∈ F, LinearMap.ker ((S.proj p : S.InvLim →L[K] S.obj p) :
      S.InvLim →ₗ[K] S.obj p)
  have hsub_open : ∀ F, IsOpen (subOfFin F : Set S.InvLim) := by
    intro F
    have heq : (subOfFin F : Set S.InvLim) =
        ⋂ p ∈ F, ((LinearMap.ker ((S.proj p : S.InvLim →L[K] S.obj p) :
          S.InvLim →ₗ[K] S.obj p) : Submodule K S.InvLim) : Set S.InvLim) := by
      ext x
      simp only [subOfFin, SetLike.mem_coe, Submodule.mem_iInf, Set.mem_iInter]
    rw [heq]
    exact isOpen_biInter_finset fun p _ ↦ hp_open p
  change IsLinearTopology K S.InvLim
  refine IsLinearTopology.mk_of_hasBasis' K
    (ι := Finset ((OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ))
    (S := Submodule K S.InvLim)
    (p := fun _ ↦ True) (s := subOfFin) ?_ (fun U r _ hm ↦ U.smul_mem r hm)
  refine ⟨fun t ↦ ?_⟩
  have hnhds : 𝓝 (0 : S.InvLim) =
      Filter.comap (fun x : S.InvLim ↦ (x : ∀ p, S.obj p)) (𝓝 (0 : ∀ p, S.obj p)) :=
    Topology.IsInducing.subtypeVal.nhds_eq_comap (0 : S.InvLim)
  rw [hnhds, Filter.mem_comap]
  have h0_val : ((0 : S.InvLim) : ∀ p, S.obj p) = 0 := rfl
  change (∃ t_1 ∈ 𝓝 ((0 : S.InvLim) : ∀ p, S.obj p),
    (fun x : S.InvLim ↦ (x : ∀ p, S.obj p)) ⁻¹' t_1 ⊆ t) ↔ _
  rw [h0_val, nhds_pi]
  have hpi_pure : ∀ (x : ∀ p, S.obj p),
      Filter.pi (fun p ↦ 𝓝 (x p)) = Filter.pi (fun p ↦ pure (x p)) := fun x ↦ by
    congr 1; funext p
    have hd : DiscreteTopology (S.obj p) := ⟨rfl⟩
    exact congrFun (@nhds_discrete (S.obj p) _ hd) (x p)
  rw [hpi_pure]
  constructor
  · rintro ⟨t_pi, ht_pi, ht_sub⟩
    rcases Filter.mem_pi_pure.mp ht_pi with ⟨I, hIfin, hI_sub⟩
    classical
    refine ⟨hIfin.toFinset, trivial, fun x hx ↦ ht_sub (hI_sub _ fun p hp ↦ ?_)⟩
    have hker := (Submodule.mem_iInf _).mp hx p
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hker (hIfin.mem_toFinset.mpr hp))
  · rintro ⟨F, -, hF_sub⟩
    refine ⟨(F : Set _).pi fun _ ↦ {(0 : _)},
      Filter.mem_pi_pure.mpr ⟨F, F.finite_toSet, fun g hg p hpF ↦ hg p hpF⟩, ?_⟩
    intro x hx
    apply hF_sub
    change x ∈ ⨅ p ∈ F, LinearMap.ker ((S.proj p : S.InvLim →L[K] S.obj p) :
      S.InvLim →ₗ[K] S.obj p)
    rw [Submodule.mem_iInf]
    intro p
    rw [Submodule.mem_iInf]
    intro hpF
    exact LinearMap.mem_ker.mpr (hx p hpF)

/-- If `V` and `W` are linearly compact `K`-spaces, then `CompleteTensorProduct K V W` is
linearly compact (`Proposition 2.1`). -/
instance isLinearlyCompact [IsLinearlyCompact K V] [IsLinearlyCompact K W] :
    IsLinearlyCompact K (CompleteTensorProduct K V W) := by
  let S := tensorProjectiveSystem K V W
  have hobj_lc : ∀ p : (OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ,
      IsLinearlyCompact K (S.obj p) := by
    intro p
    have hV_fd : FiniteDimensional K (V ⧸ (OrderDual.ofDual p.1).1) :=
      IsLinearlyCompact.finiteDimensional_quotient_of_isOpen (OrderDual.ofDual p.1).2
    have hW_fd : FiniteDimensional K (W ⧸ (OrderDual.ofDual p.2).1) :=
      IsLinearlyCompact.finiteDimensional_quotient_of_isOpen (OrderDual.ofDual p.2).2
    let bV := Module.Basis.ofVectorSpace K (V ⧸ (OrderDual.ofDual p.1).1)
    let bW := Module.Basis.ofVectorSpace K (W ⧸ (OrderDual.ofDual p.2).1)
    have hfinV : Finite (Module.Basis.ofVectorSpaceIndex K (V ⧸ (OrderDual.ofDual p.1).1)) :=
      Module.Finite.finite_basis bV
    have hfinW : Finite (Module.Basis.ofVectorSpaceIndex K (W ⧸ (OrderDual.ofDual p.2).1)) :=
      Module.Finite.finite_basis bW
    let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (V ⧸ (OrderDual.ofDual p.1).1) ×
        Module.Basis.ofVectorSpaceIndex K (W ⧸ (OrderDual.ofDual p.2).1)) := Fintype.ofFinite _
    have hT_fd : FiniteDimensional K (S.obj p) :=
      Module.Finite.of_basis (bV.tensorProduct bW)
    have hdisc : DiscreteTopology (S.obj p) := ⟨rfl⟩
    exact isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr hT_fd
  exact ProjectiveSystem.isLinearlyCompact_invLim (S := S)

end Instances

section BilinearAndUniversal

variable {K : Type v} {V : Type u} {W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsTopologicalAddGroup W]

/-- The canonical continuous `K`-bilinear map `tmk : V × W → CompleteTensorProduct K V W` sending
`(v, w)` to `v widehat⊗ w`. -/
noncomputable def tmk : ContinuousBilinearMap K V W (CompleteTensorProduct K V W) where
  toLinearMap :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            ⟨fun p ↦ (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w,
              fun _ _ _ ↦ rfl⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext (funext fun p ↦ by
            change (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K]
                (OrderDual.ofDual p.2).1.mkQ (w₁ + w₂) =
              (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w₁ +
                (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w₂
            rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun c w ↦ Subtype.ext (funext fun p ↦ by
            change (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K]
                (OrderDual.ofDual p.2).1.mkQ (c • w) =
              c • ((OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w)
            rw [map_smul]
            exact TensorProduct.tmul_smul c
              ((OrderDual.ofDual p.1).1.mkQ v) ((OrderDual.ofDual p.2).1.mkQ w)) }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change (OrderDual.ofDual p.1).1.mkQ (v₁ + v₂) ⊗ₜ[K]
            (OrderDual.ofDual p.2).1.mkQ w =
          (OrderDual.ofDual p.1).1.mkQ v₁ ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w +
            (OrderDual.ofDual p.1).1.mkQ v₂ ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w
        rw [map_add, TensorProduct.add_tmul])
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change (OrderDual.ofDual p.1).1.mkQ (c • v) ⊗ₜ[K]
            (OrderDual.ofDual p.2).1.mkQ w =
          c • ((OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w)
        rw [map_smul]
        rfl) }
  cont := by
    let S := tensorProjectiveSystem K V W
    let g : V × W → S.InvLim := fun q ↦
      ⟨fun p ↦ (OrderDual.ofDual p.1).1.mkQ q.1 ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ q.2,
        fun _ _ _ ↦ rfl⟩
    change Continuous g
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_pi fun p ↦ ?_
    let U := OrderDual.ofDual p.1
    let U' := OrderDual.ofDual p.2
    have hdisc1 : DiscreteTopology (V ⧸ U.1) := discreteTopology_quotient_of_isOpen U.2
    have hdisc2 : DiscreteTopology (W ⧸ U'.1) := discreteTopology_quotient_of_isOpen U'.2
    have hcont1 : Continuous (fun q : V × W ↦ U.1.mkQ q.1) :=
      U.1.continuous_mkQ.comp continuous_fst
    have hcont2 : Continuous (fun q : V × W ↦ U'.1.mkQ q.2) :=
      U'.1.continuous_mkQ.comp continuous_snd
    have hpair : Continuous (fun q : V × W ↦ (U.1.mkQ q.1, U'.1.mkQ q.2)) := hcont1.prodMk hcont2
    have hdisc_prod : DiscreteTopology ((V ⧸ U.1) × (W ⧸ U'.1)) := inferInstance
    let tmap : (V ⧸ U.1) × (W ⧸ U'.1) → S.obj p := fun ab ↦ ab.1 ⊗ₜ[K] ab.2
    have htmap : Continuous[instTopologicalSpaceProd, S.topologicalSpace p] tmap :=
      @continuous_of_discreteTopology _ _ hdisc_prod _ (S.topologicalSpace p) tmap
    exact htmap.comp hpair

@[simp]
theorem proj_tmk (U : OpenSubmodule K V) (U' : OpenSubmodule K W) (v : V) (w : W) :
    proj U U' (tmk v w) = U.1.mkQ v ⊗ₜ[K] U'.1.mkQ w := by
  change (tmk v w : (tensorProjectiveSystem K V W).InvLim).1
    (OrderDual.toDual U, OrderDual.toDual U') = _
  rfl

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
/-- The canonical `K`-linear map from the algebraic tensor product `V ⊗[K] W` into
`CompleteTensorProduct K V W`, induced by `tmk`. -/
noncomputable def fromTensorProduct : (V ⊗[K] W) →ₗ[K] CompleteTensorProduct K V W :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun w ↦
            ⟨fun p ↦ (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w,
              fun _ _ _ ↦ rfl⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext (funext fun p ↦ by
            change (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K]
                (OrderDual.ofDual p.2).1.mkQ (w₁ + w₂) =
              (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w₁ +
                (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w₂
            rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun c w ↦ Subtype.ext (funext fun p ↦ by
            change (OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K]
                (OrderDual.ofDual p.2).1.mkQ (c • w) =
              c • ((OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w)
            rw [map_smul]
            exact TensorProduct.tmul_smul c
              ((OrderDual.ofDual p.1).1.mkQ v) ((OrderDual.ofDual p.2).1.mkQ w)) }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change (OrderDual.ofDual p.1).1.mkQ (v₁ + v₂) ⊗ₜ[K]
            (OrderDual.ofDual p.2).1.mkQ w =
          (OrderDual.ofDual p.1).1.mkQ v₁ ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w +
            (OrderDual.ofDual p.1).1.mkQ v₂ ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w
        rw [map_add, TensorProduct.add_tmul])
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change (OrderDual.ofDual p.1).1.mkQ (c • v) ⊗ₜ[K]
            (OrderDual.ofDual p.2).1.mkQ w =
          c • ((OrderDual.ofDual p.1).1.mkQ v ⊗ₜ[K] (OrderDual.ofDual p.2).1.mkQ w)
        rw [map_smul]
        rfl) }

@[simp]
theorem fromTensorProduct_tmul (v : V) (w : W) :
    fromTensorProduct (v ⊗ₜ[K] w) = tmk v w :=
  Subtype.ext rfl

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
@[simp]
theorem proj_fromTensorProduct (U : OpenSubmodule K V) (U' : OpenSubmodule K W) (x : V ⊗[K] W) :
    proj U U' (fromTensorProduct x) = TensorProduct.map U.1.mkQ U'.1.mkQ x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rfl
  | add a b ha hb =>
      have h1 : fromTensorProduct (a + b) = fromTensorProduct a + fromTensorProduct b :=
        map_add fromTensorProduct a b
      rw [h1, map_add, map_add, ha, hb]
      rfl

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
/-- The subspace topology on `V ⊗[K] W` pulled back from `CompleteTensorProduct K V W` makes
every kernel `LinearMap.ker (TensorProduct.map U.1.mkQ U'.1.mkQ)` open (`Proposition 2.1`). -/
theorem isOpen_ker_tensorProduct_induced
    (U : OpenSubmodule K V) (U' : OpenSubmodule K W) :
    @IsOpen (V ⊗[K] W) (TopologicalSpace.induced (fromTensorProduct (K := K) (V := V) (W := W))
      inferInstance) (LinearMap.ker (TensorProduct.map U.1.mkQ U'.1.mkQ)) := by
  let tA : TopologicalSpace (V ⊗[K] W) :=
    TopologicalSpace.induced (fromTensorProduct (K := K) (V := V) (W := W)) inferInstance
  have hpre : (LinearMap.ker (TensorProduct.map U.1.mkQ U'.1.mkQ) : Set (V ⊗[K] W)) =
      (fun x : V ⊗[K] W ↦ proj U U' (fromTensorProduct x)) ⁻¹' ({0} : Set _) := by
    ext x
    change TensorProduct.map U.1.mkQ U'.1.mkQ x = 0 ↔ _
    rw [← proj_fromTensorProduct U U' x]
    rfl
  rw [hpre]
  have hcont : @Continuous (V ⊗[K] W) _ tA _
      (fun x : V ⊗[K] W ↦ proj U U' (fromTensorProduct x)) :=
    (proj U U').continuous.comp continuous_induced_dom
  have hdisc : DiscreteTopology ((tensorProjectiveSystem K V W).obj
      (OrderDual.toDual U, OrderDual.toDual U')) := ⟨rfl⟩
  exact (isOpen_discrete _).preimage hcont

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
/-- Every element of `CompleteTensorProduct K V W` lies in the closure of the image of
`fromTensorProduct : V ⊗[K] W → CompleteTensorProduct K V W` (`Proposition 2.1`). -/
theorem denseRange_fromTensorProduct :
    DenseRange (fromTensorProduct (K := K) (V := V) (W := W)) := by
  intro x
  let S := tensorProjectiveSystem K V W
  change x ∈ closure (Set.range (fromTensorProduct (K := K) (V := V) (W := W)))
  rw [mem_closure_iff_nhds]
  intro t ht
  have hnhds : 𝓝 (x : S.InvLim) =
      Filter.comap (fun z : S.InvLim ↦ z.1) (𝓝 (x : S.InvLim).1) :=
    Topology.IsInducing.subtypeVal.nhds_eq_comap (x : S.InvLim)
  have ht' : t ∈ Filter.comap (fun z : S.InvLim ↦ z.1) (𝓝 (x : S.InvLim).1) := by
    rw [← hnhds]
    exact ht
  obtain ⟨t_pi, ht_pi, ht_sub⟩ := Filter.mem_comap.mp ht'
  rw [nhds_pi] at ht_pi
  have hpi_pure : Filter.pi (fun p ↦ 𝓝 ((x : S.InvLim).1 p)) =
      Filter.pi (fun p ↦ pure ((x : S.InvLim).1 p)) := by
    congr 1; funext p
    have hd : DiscreteTopology (S.obj p) := ⟨rfl⟩
    exact congrFun (@nhds_discrete (S.obj p) _ hd) _
  rw [hpi_pure] at ht_pi
  rcases Filter.mem_pi_pure.mp ht_pi with ⟨I, hIfin, hpi_sub⟩
  classical
  let Ifin := hIfin.toFinset
  let U : OpenSubmodule K V :=
    ⟨⨅ p ∈ Ifin, (OrderDual.ofDual p.1).1, by
      have heq : ((⨅ p ∈ Ifin, (OrderDual.ofDual p.1).1 : Submodule K V) : Set V) =
          ⋂ p ∈ Ifin, ((OrderDual.ofDual p.1).1 : Set V) := by
        ext v; simp
      rw [heq]
      exact isOpen_biInter_finset fun p _ ↦ (OrderDual.ofDual p.1).2⟩
  let U' : OpenSubmodule K W :=
    ⟨⨅ p ∈ Ifin, (OrderDual.ofDual p.2).1, by
      have heq : ((⨅ p ∈ Ifin, (OrderDual.ofDual p.2).1 : Submodule K W) : Set W) =
          ⋂ p ∈ Ifin, ((OrderDual.ofDual p.2).1 : Set W) := by
        ext w; simp
      rw [heq]
      exact isOpen_biInter_finset fun p _ ↦ (OrderDual.ofDual p.2).2⟩
  have hsurj : Function.Surjective (TensorProduct.map U.1.mkQ U'.1.mkQ) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        rcases U.1.mkQ_surjective a with ⟨v, rfl⟩
        rcases U'.1.mkQ_surjective b with ⟨w, rfl⟩
        exact ⟨v ⊗ₜ[K] w, rfl⟩
    | add a b ha hb =>
        rcases ha with ⟨xa, hxa⟩
        rcases hb with ⟨xb, hxb⟩
        exact ⟨xa + xb, by rw [map_add, hxa, hxb]⟩
  rcases hsurj (proj U U' x) with ⟨y, hy⟩
  refine ⟨fromTensorProduct y, ht_sub (hpi_sub _ fun p hpI ↦ ?_), ⟨y, rfl⟩⟩
  have hpfin : p ∈ Ifin := hIfin.mem_toFinset.mpr hpI
  have h1 : U.1 ≤ (OrderDual.ofDual p.1).1 := iInf₂_le p hpfin
  have h2 : U'.1 ≤ (OrderDual.ofDual p.2).1 := iInf₂_le p hpfin
  have hp_eq := proj_map (U₁ := OrderDual.ofDual p.1) (U'₁ := OrderDual.ofDual p.2)
    (U₂ := U) (U'₂ := U') h1 h2 x
  have hy_eq := proj_map (U₁ := OrderDual.ofDual p.1) (U'₁ := OrderDual.ofDual p.2)
    (U₂ := U) (U'₂ := U') h1 h2 (fromTensorProduct y)
  have hproj_y : proj U U' (fromTensorProduct y) = proj U U' x := by
    rw [proj_fromTensorProduct, hy]
  rw [hproj_y, hp_eq] at hy_eq
  exact hy_eq.symm

end BilinearAndUniversal

section UniversalProperty

variable {K : Type v} {V : Type u} {W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]

/-- For every continuous `K`-bilinear map `β : V × W → F` from linearly compact `K`-spaces `V`
and `W` into a discrete `K`-vector space `F`, `β` factors through `(V ⧸ U) × (W ⧸ U')` for
some open `K`-subspaces `U ≤ V` and `U' ≤ W`. -/
theorem continuousBilinearMap_factors_through_open
    {F : Type*} [AddCommGroup F] [Module K F] [TopologicalSpace F] [DiscreteTopology F]
    (β : ContinuousBilinearMap K V W F) :
    ∃ (U : OpenSubmodule K V) (U' : OpenSubmodule K W)
      (β₀ : (V ⧸ U.1) →ₗ[K] (W ⧸ U'.1) →ₗ[K] F),
      ∀ v w, β v w = β₀ (U.1.mkQ v) (U'.1.mkQ w) := by
  have hker_mem : (fun p : V × W ↦ β p.1 p.2) ⁻¹' ({0} : Set F) ∈ 𝓝 ((0 : V), (0 : W)) :=
    ((isOpen_discrete ({0} : Set F)).preimage β.cont).mem_nhds (by simp)
  rw [nhds_prod_eq] at hker_mem
  rcases Filter.mem_prod_iff.mp hker_mem with ⟨s, hs, t, ht, hst⟩
  rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := V)).mem_iff.mp hs with
    ⟨U, hU_open, hU_sub⟩
  rcases (IsLinearTopology.hasBasis_open_submodule (R := K) (M := W)).mem_iff.mp ht with
    ⟨U', hU'_open, hU'_sub⟩
  have hUU' : ∀ u ∈ U, ∀ u' ∈ U', β u u' = 0 := by
    intro u hu u' hu'
    have hmem : (u, u') ∈ (fun p : V × W ↦ β p.1 p.2) ⁻¹' ({0} : Set F) :=
      hst (Set.mk_mem_prod (hU_sub hu) (hU'_sub hu'))
    simpa using hmem
  have hFD_V : FiniteDimensional K (V ⧸ U) :=
    IsLinearlyCompact.finiteDimensional_quotient_of_isOpen hU_open
  have hFD_W : FiniteDimensional K (W ⧸ U') :=
    IsLinearlyCompact.finiteDimensional_quotient_of_isOpen hU'_open
  let bV := Module.Basis.ofVectorSpace K (V ⧸ U)
  let bW := Module.Basis.ofVectorSpace K (W ⧸ U')
  have hfinV : Finite (Module.Basis.ofVectorSpaceIndex K (V ⧸ U)) :=
    Module.Finite.finite_basis bV
  have hfinW : Finite (Module.Basis.ofVectorSpaceIndex K (W ⧸ U')) :=
    Module.Finite.finite_basis bW
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (V ⧸ U)) := Fintype.ofFinite _
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (W ⧸ U')) := Fintype.ofFinite _
  let vRep : Module.Basis.ofVectorSpaceIndex K (V ⧸ U) → V :=
    fun i ↦ Classical.choose (U.mkQ_surjective (bV i))
  have hvRep : ∀ i, U.mkQ (vRep i) = bV i :=
    fun i ↦ Classical.choose_spec (U.mkQ_surjective (bV i))
  let wRep : Module.Basis.ofVectorSpaceIndex K (W ⧸ U') → W :=
    fun j ↦ Classical.choose (U'.mkQ_surjective (bW j))
  have hwRep : ∀ j, U'.mkQ (wRep j) = bW j :=
    fun j ↦ Classical.choose_spec (U'.mkQ_surjective (bW j))
  let U₀ : Submodule K V := U ⊓ ⨅ j, LinearMap.ker (β.toLinearMap.flip (wRep j))
  have hU₀_open : IsOpen (U₀ : Set V) := by
    have heq : (U₀ : Set V) = (U : Set V) ∩ ⋂ j, (fun v ↦ β v (wRep j)) ⁻¹' ({0} : Set F) := by
      ext v
      simp [U₀]
    rw [heq]
    refine hU_open.inter (isOpen_iInter_of_finite fun j ↦ ?_)
    have hcont : Continuous (fun v : V ↦ β v (wRep j)) :=
      β.cont.comp (continuous_id.prodMk continuous_const)
    exact (isOpen_discrete _).preimage hcont
  let U'₀ : Submodule K W := U' ⊓ ⨅ i, LinearMap.ker (β.toLinearMap (vRep i))
  have hU'₀_open : IsOpen (U'₀ : Set W) := by
    have heq : (U'₀ : Set W) =
        (U' : Set W) ∩ ⋂ i, (fun w ↦ β (vRep i) w) ⁻¹' ({0} : Set F) := by
      ext w
      simp [U'₀]
    rw [heq]
    refine hU'_open.inter (isOpen_iInter_of_finite fun i ↦ ?_)
    have hcont : Continuous (fun w : W ↦ β (vRep i) w) :=
      β.cont.comp (continuous_const.prodMk continuous_id)
    exact (isOpen_discrete _).preimage hcont
  have hvanish_left : ∀ u₀ ∈ U₀, ∀ w : W, β u₀ w = 0 := by
    intro u₀ hu₀ w
    have hu₀U : u₀ ∈ U := hu₀.1
    let c := bW.repr (U'.mkQ w)
    have hdiff : w - ∑ j, c j • wRep j ∈ U' := by
      rw [← Submodule.Quotient.mk_eq_zero U']
      change U'.mkQ (w - ∑ j, c j • wRep j) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hwRep]
      have hsum : ∑ j, c j • bW j = U'.mkQ w := bW.sum_repr (U'.mkQ w)
      rw [hsum, sub_self]
    have hw_eq : w = (∑ j, c j • wRep j) + (w - ∑ j, c j • wRep j) := by abel
    rw [hw_eq, β.map_add_right]
    have h1 : β u₀ (∑ j, c j • wRep j) = 0 := by
      change β.toLinearMap u₀ (∑ j, c j • wRep j) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul]
      have hj0 : β u₀ (wRep j) = 0 := by
        have hker : u₀ ∈ LinearMap.ker (β.toLinearMap.flip (wRep j)) :=
          (Submodule.mem_iInf _).mp hu₀.2 j
        exact LinearMap.mem_ker.mp hker
      change c j • β u₀ (wRep j) = 0
      rw [hj0, smul_zero]
    have h2 : β u₀ (w - ∑ j, c j • wRep j) = 0 := hUU' u₀ hu₀U _ hdiff
    rw [h1, h2, add_zero]
  have hvanish_right : ∀ v : V, ∀ u'₀ ∈ U'₀, β v u'₀ = 0 := by
    intro v u'₀ hu'₀
    have hu'₀U : u'₀ ∈ U' := hu'₀.1
    let d := bV.repr (U.mkQ v)
    have hdiff : v - ∑ i, d i • vRep i ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U]
      change U.mkQ (v - ∑ i, d i • vRep i) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hvRep]
      have hsum : ∑ i, d i • bV i = U.mkQ v := bV.sum_repr (U.mkQ v)
      rw [hsum, sub_self]
    have hv_eq : v = (∑ i, d i • vRep i) + (v - ∑ i, d i • vRep i) := by abel
    rw [hv_eq, β.map_add_left]
    have h1 : β (∑ i, d i • vRep i) u'₀ = 0 := by
      change β.toLinearMap (∑ i, d i • vRep i) u'₀ = 0
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsm : β.toLinearMap (d i • vRep i) u'₀ = d i • β.toLinearMap (vRep i) u'₀ := by
        rw [map_smul, LinearMap.smul_apply]
      rw [hsm]
      have hi0 : β.toLinearMap (vRep i) u'₀ = 0 := by
        have hker : u'₀ ∈ LinearMap.ker (β.toLinearMap (vRep i)) :=
          (Submodule.mem_iInf _).mp hu'₀.2 i
        exact LinearMap.mem_ker.mp hker
      rw [hi0, smul_zero]
    have h2 : β (v - ∑ i, d i • vRep i) u'₀ = 0 := hUU' _ hdiff u'₀ hu'₀U
    rw [h1, h2, add_zero]
  let β₁ : (V ⧸ U₀) →ₗ[K] W →ₗ[K] F :=
    U₀.liftQ β.toLinearMap fun v hv ↦ LinearMap.ext fun w ↦ hvanish_left v hv w
  let β₀ : (V ⧸ U₀) →ₗ[K] (W ⧸ U'₀) →ₗ[K] F :=
    { toFun := fun q ↦ U'₀.liftQ (β₁ q) fun w hw ↦ by
        rcases U₀.mkQ_surjective q with ⟨v, rfl⟩
        exact hvanish_right v w hw
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun q' ↦ by
        rcases U'₀.mkQ_surjective q' with ⟨w, rfl⟩
        change β₁ (q₁ + q₂) w = β₁ q₁ w + β₁ q₂ w
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c q ↦ LinearMap.ext fun q' ↦ by
        rcases U'₀.mkQ_surjective q' with ⟨w, rfl⟩
        change β₁ (c • q) w = c • β₁ q w
        rw [map_smul, LinearMap.smul_apply] }
  refine ⟨⟨U₀, hU₀_open⟩, ⟨U'₀, hU'₀_open⟩, β₀, fun v w ↦ ?_⟩
  change β.toLinearMap v w = β₀ (U₀.mkQ v) (U'₀.mkQ w)
  have h1 : β₀ (U₀.mkQ v) (U'₀.mkQ w) = β₁ (U₀.mkQ v) w := by
    change U'₀.liftQ (β₁ (U₀.mkQ v)) _ (U'₀.mkQ w) = _
    rfl
  have h2 : β₁ (U₀.mkQ v) w = β.toLinearMap v w := by
    change (U₀.liftQ β.toLinearMap _ (U₀.mkQ v)) w = _
    rfl
  exact (h1.trans h2).symm

/-- Auxiliary continuous linear map factoring `β` through `V ⧸ U` and `W ⧸ U'` into a discrete
`K`-space `F`. -/
noncomputable def liftToDiscrete
    {F : Type*} [AddCommGroup F] [Module K F] [TopologicalSpace F] [DiscreteTopology F]
    (β : ContinuousBilinearMap K V W F) :
    CompleteTensorProduct K V W →L[K] F :=
  let hfact := continuousBilinearMap_factors_through_open β
  let U := Classical.choose hfact
  let U' := Classical.choose (Classical.choose_spec hfact)
  let β₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hfact))
  let ψ : ((tensorProjectiveSystem K V W).obj (OrderDual.toDual U, OrderDual.toDual U')) →L[K] F :=
    { toLinearMap := TensorProduct.lift β₀
      cont := by
        let _ : DiscreteTopology
            ((tensorProjectiveSystem K V W).obj (OrderDual.toDual U, OrderDual.toDual U')) :=
          ⟨rfl⟩
        exact continuous_of_discreteTopology }
  ψ.comp (proj U U')

theorem liftToDiscrete_tmk
    {F : Type*} [AddCommGroup F] [Module K F] [TopologicalSpace F] [DiscreteTopology F]
    (β : ContinuousBilinearMap K V W F) (v : V) (w : W) :
    liftToDiscrete β (tmk v w) = β v w := by
  let hfact := continuousBilinearMap_factors_through_open β
  let U := Classical.choose hfact
  let U' := Classical.choose (Classical.choose_spec hfact)
  let β₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hfact))
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hfact))
  change TensorProduct.lift β₀ (proj U U' (tmk v w)) = β v w
  rw [proj_tmk, TensorProduct.lift.tmul]
  exact (hspec v w).symm

/-- Component map factoring a continuous `K`-bilinear map `β : V × W → Z` through the `U_Z`-th
canonical discrete quotient of `Z`. -/
noncomputable def liftFactor {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z)
    (U_Z : (OpenSubmodule K Z)ᵒᵈ) :
    CompleteTensorProduct K V W →L[K] (canonicalSystem K Z).obj U_Z :=
  @liftToDiscrete K V W _ _ _ _ _ _ _ _ _
    ((canonicalSystem K Z).obj U_Z)
    ((canonicalSystem K Z).addCommGroup U_Z)
    ((canonicalSystem K Z).module U_Z)
    ((canonicalSystem K Z).topologicalSpace U_Z)
    (discreteTopology_quotient_of_isOpen (OrderDual.ofDual U_Z).2)
    (β.compLeft (OrderDual.ofDual U_Z).1.mkQL)

theorem liftFactor_tmk {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z)
    (U_Z : (OpenSubmodule K Z)ᵒᵈ) (v : V) (w : W) :
    liftFactor β U_Z (tmk v w) = (OrderDual.ofDual U_Z).1.mkQ (β v w) :=
  @liftToDiscrete_tmk K V W _ _ _ _ _ _ _ _ _
    ((canonicalSystem K Z).obj U_Z)
    ((canonicalSystem K Z).addCommGroup U_Z)
    ((canonicalSystem K Z).module U_Z)
    ((canonicalSystem K Z).topologicalSpace U_Z)
    (discreteTopology_quotient_of_isOpen (OrderDual.ofDual U_Z).2)
    (β.compLeft (OrderDual.ofDual U_Z).1.mkQL) v w

theorem liftFactor_compat {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z) :
    ∀ ⦃i j : (OpenSubmodule K Z)ᵒᵈ⦄ (h : i ≤ j) (x : CompleteTensorProduct K V W),
      (canonicalSystem K Z).map h (liftFactor β j x) = liftFactor β i x := by
  intro i j h x
  let S := canonicalSystem K Z
  have hdense : DenseRange (fromTensorProduct (K := K) (V := V) (W := W)) :=
    denseRange_fromTensorProduct
  have hdisc : DiscreteTopology (S.obj i) :=
    discreteTopology_quotient_of_isOpen (OrderDual.ofDual i).2
  have hT2 : T2Space (S.obj i) := inferInstance
  have heq_on_dense : ∀ y : V ⊗[K] W,
      (S.map h).comp (liftFactor β j) (fromTensorProduct y) =
        liftFactor β i (fromTensorProduct y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
        rw [fromTensorProduct_tmul]
        change S.map h (liftFactor β j (tmk v w)) = liftFactor β i (tmk v w)
        rw [liftFactor_tmk β j v w, liftFactor_tmk β i v w]
        rfl
    | add a b ha hb =>
        have hadd : fromTensorProduct (a + b) = fromTensorProduct a + fromTensorProduct b :=
          map_add fromTensorProduct a b
        rw [hadd, map_add, map_add, ha, hb]
  have hfun : ((S.map h).comp (liftFactor β j) : CompleteTensorProduct K V W → S.obj i) =
      liftFactor β i :=
    Continuous.ext_on hdense (((S.map h).comp (liftFactor β j)).continuous)
      (liftFactor β i).continuous (by rintro _ ⟨y, rfl⟩; exact heq_on_dense y)
  exact congrFun hfun x

/-- Universal lift of a continuous `K`-bilinear map `β : V × W → Z` into a linearly compact
`K`-space `Z`, constructed using the canonical projective system representation of `Z`
(`Proposition 2.1`). -/
noncomputable def lift {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z) :
    CompleteTensorProduct K V W →L[K] Z :=
  (canonicalSystemEquiv K Z).symm.toContinuousLinearMap.comp
    ((canonicalSystem K Z).lift (liftFactor β) (liftFactor_compat β))

@[simp]
theorem lift_tmk {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z) (v : V) (w : W) :
    CompleteTensorProduct.lift β (tmk v w) = β v w := by
  let S := canonicalSystem K Z
  let eZ := canonicalSystemEquiv K Z
  apply eZ.injective
  change eZ (eZ.symm (S.lift (liftFactor β) (liftFactor_compat β) (tmk v w))) = eZ (β v w)
  rw [eZ.apply_symm_apply]
  refine Subtype.ext (funext fun U_Z ↦ ?_)
  change S.proj U_Z (S.lift (liftFactor β) (liftFactor_compat β) (tmk v w)) =
    (OrderDual.ofDual U_Z).1.mkQ (β v w)
  rw [S.proj_lift_apply]
  exact liftFactor_tmk β U_Z v w

theorem lift_unique {Z : Type*} [AddCommGroup Z] [Module K Z] [TopologicalSpace Z]
    [IsLinearlyCompact K Z] (β : ContinuousBilinearMap K V W Z)
    (g : CompleteTensorProduct K V W →L[K] Z) (hg : ContinuousBilinearMap.compLeft g tmk = β) :
    g = CompleteTensorProduct.lift β := by
  have hT2 : T2Space Z := inferInstance
  have heq_on_dense : ∀ y : V ⊗[K] W,
      g (fromTensorProduct y) = CompleteTensorProduct.lift β (fromTensorProduct y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
        rw [fromTensorProduct_tmul, CompleteTensorProduct.lift_tmk]
        exact congrArg (fun φ : ContinuousBilinearMap K V W Z ↦ φ v w) hg
    | add a b ha hb =>
        have hadd : fromTensorProduct (a + b) = fromTensorProduct a + fromTensorProduct b :=
          map_add fromTensorProduct a b
        rw [hadd, map_add, map_add, ha, hb]
  ext x
  exact Continuous.ext_on denseRange_fromTensorProduct g.continuous
    (CompleteTensorProduct.lift β).continuous
    (by rintro _ ⟨y, rfl⟩; exact heq_on_dense y) |> fun h ↦ congrFun h x

/-- `CompleteTensorProduct K V W` satisfies the universal property `IsCompleteTensorProduct`
(`Proposition 2.1`). -/
theorem isCompleteTensorProduct :
    IsCompleteTensorProduct.{u, v, w, z} K V W (CompleteTensorProduct K V W) tmk where
  isLinearlyCompact := isLinearlyCompact
  universal _ _ _ _ _ β :=
    ⟨CompleteTensorProduct.lift β,
     ContinuousBilinearMap.ext fun v w ↦ CompleteTensorProduct.lift_tmk β v w,
     fun g hg ↦ CompleteTensorProduct.lift_unique β g hg⟩

end UniversalProperty

/-- The `UniformSpace` on `V ⊗[K] W` induced by `fromTensorProduct : V ⊗[K] W →
CompleteTensorProduct K V W`, where `CompleteTensorProduct K V W` carries its canonical additive
group uniformity. -/
@[instance_reducible]
noncomputable def algebraicTensorUniformSpace (K : Type v) (V : Type u) (W : Type w) [Field K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] :
    UniformSpace (V ⊗[K] W) :=
  let _uC : UniformSpace (CompleteTensorProduct K V W) := IsTopologicalAddGroup.rightUniformSpace _
  UniformSpace.comap (fromTensorProduct (K := K) (V := V) (W := W)) inferInstance

section CompletionRealization

variable {K : Type v} {V : Type u} {W : Type w} [Field K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]

/-- Realization of `CompleteTensorProduct K V W` as the uniform completion of the algebraic tensor
product `V ⊗[K] W` endowed with the projective kernel uniformity (`Proposition 2.1`). -/
noncomputable def completionEquiv :
    @UniformSpace.Completion (V ⊗[K] W) (algebraicTensorUniformSpace K V W) ≃ₜ
      CompleteTensorProduct K V W := by
  let _uC : UniformSpace (CompleteTensorProduct K V W) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have hugrp : @IsUniformAddGroup (CompleteTensorProduct K V W) _uC _ :=
    @isUniformAddGroup_of_addCommGroup _ _ _ _
  have hcompC : CompleteSpace (CompleteTensorProduct K V W) :=
    IsLinearlyCompact.completeSpace (K := K) (V := CompleteTensorProduct K V W)
  let _uA : UniformSpace (V ⊗[K] W) := algebraicTensorUniformSpace K V W
  have hdense : DenseRange (fromTensorProduct (K := K) (V := V) (W := W)) :=
    denseRange_fromTensorProduct
  have huind : IsUniformInducing (fromTensorProduct (K := K) (V := V) (W := W)) :=
    ⟨rfl⟩
  let e : UniformSpace.Completion (V ⊗[K] W) → CompleteTensorProduct K V W :=
    UniformSpace.Completion.extension (fromTensorProduct (K := K) (V := V) (W := W))
  have hue_ind : IsUniformInducing e :=
    UniformSpace.Completion.isUniformInducing_extension huind
  have he_inj : Function.Injective e := hue_ind.injective
  have he_surj : Function.Surjective e := by
    have hcl : IsClosed (Set.range e) :=
      (hue_ind.isComplete_range).isClosed
    have hdense_e : DenseRange e := by
      refine hdense.mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : UniformSpace.Completion (V ⊗[K] W)),
        UniformSpace.Completion.extension_coe huind.uniformContinuous x⟩
    rw [← Set.range_eq_univ, ← hdense_e.closure_range, hcl.closure_eq]
  exact (Equiv.ofBijective e ⟨he_inj, he_surj⟩).toHomeomorphOfIsInducing hue_ind.isInducing

end CompletionRealization

section FunctorialityAndUnit

variable {K : Type v} [Field K]

/-- Functoriality of `CompleteTensorProduct`: continuous `K`-linear maps `f : V₁ →L[K] V₂` and
`g : W₁ →L[K] W₂` between linearly compact `K`-spaces induce a continuous `K`-linear map
`V₁ widehat⊗[K] W₁ →L[K] V₂ widehat⊗[K] W₂`. -/
noncomputable def map {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    (f : V₁ →L[K] V₂) (g : W₁ →L[K] W₂) :
    CompleteTensorProduct K V₁ W₁ →L[K] CompleteTensorProduct K V₂ W₂ :=
  CompleteTensorProduct.lift ((tmk (K := K) (V := V₂) (W := W₂)).compRight f g)

@[simp]
theorem map_tmk {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    (f : V₁ →L[K] V₂) (g : W₁ →L[K] W₂) (v : V₁) (w : W₁) :
    map f g (tmk v w) = tmk (f v) (g w) :=
  CompleteTensorProduct.lift_tmk _ v w

@[simp]
theorem map_id {V W : Type*}
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W] :
    map (ContinuousLinearMap.id K V) (ContinuousLinearMap.id K W) =
      ContinuousLinearMap.id K (CompleteTensorProduct K V W) := by
  symm
  refine CompleteTensorProduct.lift_unique _
    (ContinuousLinearMap.id K (CompleteTensorProduct K V W)) ?_
  exact ContinuousBilinearMap.ext fun v w ↦ rfl

theorem map_comp {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
    [AddCommGroup V₃] [Module K V₃] [TopologicalSpace V₃] [IsLinearlyCompact K V₃]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    [AddCommGroup W₃] [Module K W₃] [TopologicalSpace W₃] [IsLinearlyCompact K W₃]
    (f₂ : V₂ →L[K] V₃) (f₁ : V₁ →L[K] V₂) (g₂ : W₂ →L[K] W₃) (g₁ : W₁ →L[K] W₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) := by
  symm
  refine CompleteTensorProduct.lift_unique
    ((tmk (K := K) (V := V₃) (W := W₃)).compRight (f₂.comp f₁) (g₂.comp g₁))
    ((map f₂ g₂).comp (map f₁ g₁)) ?_
  refine ContinuousBilinearMap.ext fun v w ↦ ?_
  change map f₂ g₂ (map f₁ g₁ (tmk v w)) = tmk (f₂ (f₁ v)) (g₂ (g₁ w))
  rw [map_tmk, map_tmk]

/-- Topological `K`-linear equivalence
`CompleteTensorProduct K V₁ W₁ ≃L[K] CompleteTensorProduct K V₂ W₂` induced by equivalences
`V₁ ≃L[K] V₂` and `W₁ ≃L[K] W₂`. -/
noncomputable def congr {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    (e₁ : V₁ ≃L[K] V₂) (e₂ : W₁ ≃L[K] W₂) :
    CompleteTensorProduct K V₁ W₁ ≃L[K] CompleteTensorProduct K V₂ W₂ :=
  ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact
    (map e₁.toContinuousLinearMap e₂.toContinuousLinearMap)
    ⟨fun x y hxy ↦ by
      have hcomp := map_comp e₁.symm.toContinuousLinearMap e₁.toContinuousLinearMap
        e₂.symm.toContinuousLinearMap e₂.toContinuousLinearMap
      have hid1 : e₁.symm.toContinuousLinearMap.comp e₁.toContinuousLinearMap =
          ContinuousLinearMap.id K V₁ := by ext v; simp
      have hid2 : e₂.symm.toContinuousLinearMap.comp e₂.toContinuousLinearMap =
          ContinuousLinearMap.id K W₁ := by ext w; simp
      rw [hid1, hid2, map_id] at hcomp
      have hx := DFunLike.congr_fun hcomp x
      have hy := DFunLike.congr_fun hcomp y
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hx hy
      rw [hx, hy, hxy],
     fun z ↦ ⟨map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap z, by
      have hcomp := map_comp e₁.toContinuousLinearMap e₁.symm.toContinuousLinearMap
        e₂.toContinuousLinearMap e₂.symm.toContinuousLinearMap
      have hid1 : e₁.toContinuousLinearMap.comp e₁.symm.toContinuousLinearMap =
          ContinuousLinearMap.id K V₂ := by ext v; simp
      have hid2 : e₂.toContinuousLinearMap.comp e₂.symm.toContinuousLinearMap =
          ContinuousLinearMap.id K W₂ := by ext w; simp
      rw [hid1, hid2, map_id] at hcomp
      exact (DFunLike.congr_fun hcomp z).symm⟩⟩

@[simp]
theorem congr_tmk {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
    [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    (e₁ : V₁ ≃L[K] V₂) (e₂ : W₁ ≃L[K] W₂) (v : V₁) (w : W₁) :
    congr e₁ e₂ (tmk v w) = tmk (e₁ v) (e₂ w) :=
  map_tmk e₁.toContinuousLinearMap e₂.toContinuousLinearMap v w

/-- Natural topological `K`-linear isomorphism `CompleteTensorProduct K V K ≃L[K] V` for any
linearly compact `K`-space `V` over discrete `K` (`eq:ctp`). -/
noncomputable def rid [TopologicalSpace K] [DiscreteTopology K] (V : Type u)
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] :
    CompleteTensorProduct K V K ≃L[K] V := by
  have hK : IsLinearlyCompact K K :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  let b_smul : ContinuousBilinearMap K V K V :=
    { toLinearMap := (LinearMap.lsmul K V).flip
      cont := by
        have hsmul : ContinuousSMul K V := continuousSMul_of_isLinearTopology
        exact continuous_smul.comp (continuous_snd.prodMk continuous_fst) }
  let f : CompleteTensorProduct K V K →L[K] V := CompleteTensorProduct.lift b_smul
  let g : V →L[K] CompleteTensorProduct K V K :=
    { toLinearMap :=
        { toFun := fun v ↦ tmk v (1 : K)
          map_add' := fun v₁ v₂ ↦ tmk.map_add_left v₁ v₂ 1
          map_smul' := fun c v ↦ tmk.map_smul_left c v 1 }
      cont := tmk.cont.comp (continuous_id.prodMk continuous_const) }
  have hfg : ∀ v : V, f (g v) = v := fun v ↦ by
    change CompleteTensorProduct.lift b_smul (tmk v 1) = v
    rw [CompleteTensorProduct.lift_tmk]
    change (1 : K) • v = v
    rw [one_smul]
  have hgf : g.comp f = ContinuousLinearMap.id K (CompleteTensorProduct K V K) := by
    refine (CompleteTensorProduct.lift_unique (tmk (K := K) (V := V) (W := K)) (g.comp f) ?_).trans
      (CompleteTensorProduct.lift_unique (tmk (K := K) (V := V) (W := K))
        (ContinuousLinearMap.id K _) ?_).symm
    · refine ContinuousBilinearMap.ext fun v c ↦ ?_
      change g (CompleteTensorProduct.lift b_smul (tmk v c)) = tmk v c
      rw [CompleteTensorProduct.lift_tmk]
      change tmk (c • v) (1 : K) = tmk v c
      rw [tmk.map_smul_left, ← tmk.map_smul_right, smul_eq_mul, mul_one]
    · exact ContinuousBilinearMap.ext fun v c ↦ rfl
  exact ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact f
    ⟨fun x y hxy ↦ by
      have hx : g (f x) = x := DFunLike.congr_fun hgf x
      have hy : g (f y) = y := DFunLike.congr_fun hgf y
      rw [← hx, ← hy, hxy],
     fun v ↦ ⟨g v, hfg v⟩⟩

@[simp]
theorem rid_tmk [TopologicalSpace K] [DiscreteTopology K] (V : Type u)
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    (v : V) (c : K) :
    rid V (tmk v c) = c • v := by
  have hK : IsLinearlyCompact K K :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  let b_smul : ContinuousBilinearMap K V K V :=
    { toLinearMap := (LinearMap.lsmul K V).flip
      cont := by
        have hsmul : ContinuousSMul K V := continuousSMul_of_isLinearTopology
        exact continuous_smul.comp (continuous_snd.prodMk continuous_fst) }
  change CompleteTensorProduct.lift b_smul (tmk v c) = c • v
  rw [CompleteTensorProduct.lift_tmk]
  rfl

/-- Natural topological `K`-linear isomorphism `CompleteTensorProduct K K W ≃L[K] W` for any
linearly compact `K`-space `W` over discrete `K` (`eq:ctp`). -/
noncomputable def lid [TopologicalSpace K] [DiscreteTopology K] (W : Type w)
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W] :
    CompleteTensorProduct K K W ≃L[K] W := by
  have hK : IsLinearlyCompact K K :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  let b_smul : ContinuousBilinearMap K K W W :=
    { toLinearMap := LinearMap.lsmul K W
      cont := by
        have hsmul : ContinuousSMul K W := continuousSMul_of_isLinearTopology
        exact continuous_smul }
  let f : CompleteTensorProduct K K W →L[K] W := CompleteTensorProduct.lift b_smul
  let g : W →L[K] CompleteTensorProduct K K W :=
    { toLinearMap :=
        { toFun := fun w ↦ tmk (1 : K) w
          map_add' := fun w₁ w₂ ↦ tmk.map_add_right 1 w₁ w₂
          map_smul' := fun c w ↦ tmk.map_smul_right c 1 w }
      cont := tmk.cont.comp (continuous_const.prodMk continuous_id) }
  have hfg : ∀ w : W, f (g w) = w := fun w ↦ by
    change CompleteTensorProduct.lift b_smul (tmk 1 w) = w
    rw [CompleteTensorProduct.lift_tmk]
    change (1 : K) • w = w
    rw [one_smul]
  have hgf : g.comp f = ContinuousLinearMap.id K (CompleteTensorProduct K K W) := by
    refine (CompleteTensorProduct.lift_unique (tmk (K := K) (V := K) (W := W)) (g.comp f) ?_).trans
      (CompleteTensorProduct.lift_unique (tmk (K := K) (V := K) (W := W))
        (ContinuousLinearMap.id K _) ?_).symm
    · refine ContinuousBilinearMap.ext fun c w ↦ ?_
      change g (CompleteTensorProduct.lift b_smul (tmk c w)) = tmk c w
      rw [CompleteTensorProduct.lift_tmk]
      change tmk (1 : K) (c • w) = tmk c w
      rw [tmk.map_smul_right, ← tmk.map_smul_left, smul_eq_mul, mul_one]
    · exact ContinuousBilinearMap.ext fun c w ↦ rfl
  exact ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact f
    ⟨fun x y hxy ↦ by
      have hx : g (f x) = x := DFunLike.congr_fun hgf x
      have hy : g (f y) = y := DFunLike.congr_fun hgf y
      rw [← hx, ← hy, hxy],
     fun w ↦ ⟨g w, hfg w⟩⟩

@[simp]
theorem lid_tmk [TopologicalSpace K] [DiscreteTopology K] (W : Type w)
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    (c : K) (w : W) :
    lid W (tmk c w) = c • w := by
  have hK : IsLinearlyCompact K K :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  let b_smul : ContinuousBilinearMap K K W W :=
    { toLinearMap := LinearMap.lsmul K W
      cont := by
        have hsmul : ContinuousSMul K W := continuousSMul_of_isLinearTopology
        exact continuous_smul }
  change CompleteTensorProduct.lift b_smul (tmk c w) = c • w
  rw [CompleteTensorProduct.lift_tmk]
  rfl

/-- Right-exactness of `CompleteTensorProduct`: for any continuous `K`-linear surjection
`g : W₁ →L[K] W₂` between linearly compact `K`-spaces, `map (id K V) g` is surjective. -/
theorem map_surjective_right {V W₁ W₂ : Type*}
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
    [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]
    (g : W₁ →L[K] W₂) (hg : Function.Surjective g) :
    Function.Surjective (map (ContinuousLinearMap.id K V) g) := by
  have himg_lc : IsLinearlyCompact K
      (LinearMap.range (map (ContinuousLinearMap.id K V) g :
        CompleteTensorProduct K V W₁ →ₗ[K] CompleteTensorProduct K V W₂)) :=
    IsLinearlyCompact.range_continuousLinearMap (map (ContinuousLinearMap.id K V) g)
  have himg_cl : IsClosed
      (LinearMap.range (map (ContinuousLinearMap.id K V) g :
        CompleteTensorProduct K V W₁ →ₗ[K] CompleteTensorProduct K V W₂) :
        Set (CompleteTensorProduct K V W₂)) :=
    IsLinearlyCompact.isClosed_submodule himg_lc
  have himg_dense : Dense
      (LinearMap.range (map (ContinuousLinearMap.id K V) g :
        CompleteTensorProduct K V W₁ →ₗ[K] CompleteTensorProduct K V W₂) :
        Set (CompleteTensorProduct K V W₂)) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    have hmem : z ∈ closure (Set.range (fromTensorProduct (K := K) (V := V) (W := W₂))) :=
      denseRange_fromTensorProduct z
    refine closure_mono ?_ hmem
    rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul v w₂ =>
        rcases hg w₂ with ⟨w₁, rfl⟩
        exact ⟨tmk v w₁, map_tmk _ _ v w₁⟩
    | add a b ha hb =>
        rw [map_add]
        exact Submodule.add_mem _ ha hb
  intro z
  have hz_cl : z ∈ closure
      (LinearMap.range (map (ContinuousLinearMap.id K V) g :
        CompleteTensorProduct K V W₁ →ₗ[K] CompleteTensorProduct K V W₂) :
        Set (CompleteTensorProduct K V W₂)) :=
    (dense_iff_closure_eq.mp himg_dense) ▸ Set.mem_univ z
  rw [himg_cl.closure_eq] at hz_cl
  exact hz_cl

end FunctorialityAndUnit

end CompleteTensorProduct

end Papers.arxiv_1809_02144
