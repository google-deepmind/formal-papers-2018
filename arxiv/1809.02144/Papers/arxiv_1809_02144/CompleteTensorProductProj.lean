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

public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Papers.arxiv_1809_02144.CompleteTensorProduct

import Mathlib.RingTheory.Artinian.Module

/-!
# Complete Tensor Product via Arbitrary Projective Systems and Kernel Topology

This module complements `Papers.arxiv-1809.02144.CompleteTensorProduct` in Lean with standard
Lean axioms, proving Mittag-Leffler stabilization for directed projective systems of discrete
finite-dimensional `K`-vector spaces, the realization $V \widehat{\otimes}_K W \cong_{\mathrm{top}}
\varprojlim_{(i, j)} (V_i \otimes_K W_j)$ for arbitrary inverse-limit representations of `V` and
`W`, independence of the representation, the explicit kernel-neighborhood topology and uniform
completion on $V \otimes_K W$, additivity of the complete tensor product bifunctor, and naturality
of the right and left unit isomorphisms.

## Main declarations

* `Papers.arxiv_1809_02144.ProjectiveSystem.stableImage`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.exists_stableImage_eq_range`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.map_stableImage_surjective`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.range_proj_eq_stableImage`,
  `Papers.arxiv_1809_02144.ProjectiveSystem.nhds_zero_hasBasis_ker_proj`: Mittag-Leffler
  stabilization and zero-neighborhood basis for directed discrete finite-dimensional systems.
* `Papers.arxiv_1809_02144.ProjectiveSystem.tensor`,
  `Papers.arxiv_1809_02144.projSystemBilin`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.projSystemEquiv`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.isCompleteTensorProduct_projSystem`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.projSystem_independent`: inverse-limit
  realization of the complete tensor product and independence of representation.
* `Papers.arxiv_1809_02144.projSystemTensorMap`,
  `Papers.arxiv_1809_02144.projSystemFromTensor`,
  `Papers.arxiv_1809_02144.tensorKernelFilterBasis`,
  `Papers.arxiv_1809_02144.tensorKernelTopology`,
  `Papers.arxiv_1809_02144.tensorKernelUniformSpace`,
  `Papers.arxiv_1809_02144.nhds_zero_hasBasis_tensorKernel`,
  `Papers.arxiv_1809_02144.tensorKernelUniformSpace_eq_comap`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.nhds_zero_hasBasis_algebraicTensor`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.completionEquiv_projSystem`: explicit
  kernel-neighborhood topology on $V \otimes_K W$ and uniform completion isomorphism.
* `Papers.arxiv_1809_02144.CompleteTensorProduct.map_zero_left`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.map_zero_right`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.map_add_left`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.map_add_right`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.map_smul_left`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.map_smul_right`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.rid_natural`,
  `Papers.arxiv_1809_02144.CompleteTensorProduct.lid_natural`: additivity of
  `CompleteTensorProduct.map` and naturality of `rid` and `lid`.

## Source correspondence

* `arXiv:1809.02144v1`, Section 2.2:
  - Proposition 2.1 (`prop:ctp`, arbitrary finite-dimensional projective systems):
    `ProjectiveSystem.stableImage`, `ProjectiveSystem.exists_stableImage_eq_range`,
    `ProjectiveSystem.map_stableImage_surjective`, `ProjectiveSystem.range_proj_eq_stableImage`,
    `ProjectiveSystem.tensor`, `projSystemBilin`, `CompleteTensorProduct.projSystemEquiv`,
    `CompleteTensorProduct.isCompleteTensorProduct_projSystem`.
  - Proposition 2.1 ("In particular" kernel-neighborhood topology and completion):
    `projSystemTensorMap`, `projSystemFromTensor`, `tensorKernelFilterBasis`,
    `tensorKernelTopology`, `tensorKernelUniformSpace`, `nhds_zero_hasBasis_tensorKernel`,
    `tensorKernelUniformSpace_eq_comap`,
    `CompleteTensorProduct.nhds_zero_hasBasis_algebraicTensor`,
    `CompleteTensorProduct.completionEquiv_projSystem`.
  - Additivity and naturality of `(2.6)` (`eq:ctp`): `CompleteTensorProduct.map_zero_left`,
    `CompleteTensorProduct.map_zero_right`, `CompleteTensorProduct.map_add_left`,
    `CompleteTensorProduct.map_add_right`, `CompleteTensorProduct.map_smul_left`,
    `CompleteTensorProduct.map_smul_right`, `CompleteTensorProduct.rid_natural`,
    `CompleteTensorProduct.lid_natural`.
  - Remark 2.2 (independence of inverse-limit representation):
    `CompleteTensorProduct.projSystem_independent`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Pointwise TensorProduct

namespace Papers.arxiv_1809_02144

universe u u₁ u₂ v w w₁ w₂ z

private lemma isDirected_prod {I J : Type*} [Preorder I] [Preorder J]
    [IsDirected I (· ≤ ·)] [IsDirected J (· ≤ ·)] : IsDirected (I × J) (· ≤ ·) :=
  ⟨fun p q ↦ by
    rcases directed_of (· ≤ ·) p.1 q.1 with ⟨i, hi₁, hi₂⟩
    rcases directed_of (· ≤ ·) p.2 q.2 with ⟨j, hj₁, hj₂⟩
    exact ⟨(i, j), ⟨hi₁, hj₁⟩, ⟨hi₂, hj₂⟩⟩⟩

/-! ### Mittag-Leffler Stabilization for Finite-Dimensional Projective Systems -/

namespace ProjectiveSystem

section Stabilization

variable {K : Type v} {I : Type w} [Field K] [Preorder I] (S : ProjectiveSystem.{u, v, w} K I)

/-- The stable image of a projective system `S` at index `i`, defined as the intersection of the
ranges of all transition maps `S.map h : S.obj j → S.obj i` for `i ≤ j`. -/
def stableImage (i : I) : Submodule K (S.obj i) :=
  ⨅ j : { j : I // i ≤ j }, LinearMap.range (S.map j.2 : S.obj j.1 →ₗ[K] S.obj i)

@[simp]
theorem mem_stableImage {i : I} {x : S.obj i} :
    x ∈ S.stableImage i ↔
      ∀ ⦃j : I⦄ (h : i ≤ j), x ∈ LinearMap.range (S.map h : S.obj j →ₗ[K] S.obj i) := by
  simp only [stableImage, Submodule.mem_iInf, Subtype.forall]

/-- In a directed projective system, `S.map h` carries `S.stableImage i₂` into
`S.stableImage i₁`. -/
theorem map_stableImage_mem [IsDirected I (· ≤ ·)] {i₁ i₂ : I} (h : i₁ ≤ i₂)
    {y : S.obj i₂} (hy : y ∈ S.stableImage i₂) : S.map h y ∈ S.stableImage i₁ := by
  rw [mem_stableImage] at hy ⊢
  intro k hik
  rcases directed_of (· ≤ ·) i₂ k with ⟨m, hi₂m, hkm⟩
  rcases hy hi₂m with ⟨z, rfl⟩
  refine ⟨S.map hkm z, ?_⟩
  change S.map hik (S.map hkm z) = S.map h (S.map hi₂m z)
  rw [S.map_comp, S.map_comp]

/-- Mittag-Leffler stabilization: in a directed projective system with finite-dimensional
`S.obj i`, there exists `j₀ ≥ i` such that `S.stableImage i = LinearMap.range (S.map (i ≤ k))`
for every `k ≥ j₀`. -/
theorem exists_stableImage_eq_range [IsDirected I (· ≤ ·)] (i : I)
    [FiniteDimensional K (S.obj i)] :
    ∃ (j₀ : I) (h₀ : i ≤ j₀),
      ∀ ⦃k : I⦄ (hk : j₀ ≤ k),
        S.stableImage i = LinearMap.range (S.map (h₀.trans hk) : S.obj k →ₗ[K] S.obj i) := by
  have hArt : IsArtinian K (S.obj i) := inferInstance
  let fam : Set (Submodule K (S.obj i)) :=
    { M | ∃ (j : I) (h : i ≤ j), M = LinearMap.range (S.map h : S.obj j →ₗ[K] S.obj i) }
  rcases IsArtinian.set_has_minimal fam ⟨_, i, le_refl i, rfl⟩ with ⟨_, ⟨j₀, h₀, rfl⟩, hmin⟩
  have hrange_le : ∀ ⦃a b : I⦄ (ha : i ≤ a) (hab : a ≤ b),
      LinearMap.range (S.map (ha.trans hab) : S.obj b →ₗ[K] S.obj i) ≤
        LinearMap.range (S.map ha : S.obj a →ₗ[K] S.obj i) := by
    rintro a b ha hab _ ⟨z, rfl⟩
    exact ⟨S.map hab z, S.map_comp ha hab z⟩
  have hstab_eq : S.stableImage i = LinearMap.range (S.map h₀ : S.obj j₀ →ₗ[K] S.obj i) := by
    refine le_antisymm (fun x hx ↦ (S.mem_stableImage.mp hx) h₀) fun x hx ↦ ?_
    rw [S.mem_stableImage]
    intro j hij
    rcases directed_of (· ≤ ·) j₀ j with ⟨m, hj₀m, hjm⟩
    have heq : LinearMap.range (S.map (h₀.trans hj₀m) : S.obj m →ₗ[K] S.obj i) =
        LinearMap.range (S.map h₀ : S.obj j₀ →ₗ[K] S.obj i) :=
      eq_of_le_of_not_lt (hrange_le h₀ hj₀m) (hmin _ ⟨m, h₀.trans hj₀m, rfl⟩)
    exact hrange_le hij hjm (heq.symm ▸ hx)
  refine ⟨j₀, h₀, fun k hk ↦ le_antisymm (fun x hx ↦ (S.mem_stableImage.mp hx) (h₀.trans hk)) ?_⟩
  rw [hstab_eq]
  exact hrange_le h₀ hk

/-- For `h : i₁ ≤ i₂` in a directed projective system with finite-dimensional `S.obj i₂`,
`S.map h` maps `S.stableImage i₂` surjectively onto `S.stableImage i₁`. -/
theorem map_stableImage_surjective [IsDirected I (· ≤ ·)] {i₁ i₂ : I} (h : i₁ ≤ i₂)
    [FiniteDimensional K (S.obj i₂)] :
    ∀ x ∈ S.stableImage i₁, ∃ y ∈ S.stableImage i₂, S.map h y = x := by
  intro x hx
  rcases S.exists_stableImage_eq_range i₂ with ⟨j₂, hj₂, hstab₂⟩
  rcases (S.mem_stableImage.mp hx) (h.trans hj₂) with ⟨z, hz⟩
  exact ⟨S.map hj₂ z, (hstab₂ (le_refl j₂)).symm ▸ ⟨z, rfl⟩, (S.map_comp h hj₂ z).trans hz⟩

private lemma finset_exists_upper_bound [IsDirected I (· ≤ ·)] (F : Finset I) (i : I) :
    ∃ m : I, i ≤ m ∧ ∀ k ∈ F, k ≤ m := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨i, le_refl i, by simp⟩
  | @insert a s _ ih =>
      rcases ih with ⟨m, him, hsm⟩
      rcases directed_of (· ≤ ·) m a with ⟨m', hmm', ham'⟩
      refine ⟨m', him.trans hmm', fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact ham'
      · exact (hsm k hks).trans hmm'

/-- For a directed projective system of discrete finite-dimensional `K`-vector spaces, the range
of the canonical projection `S.proj i : S.InvLim → S.obj i` equals `S.stableImage i`. -/
theorem range_proj_eq_stableImage [IsDirected I (· ≤ ·)]
    [∀ k, FiniteDimensional K (S.obj k)] [∀ k, DiscreteTopology (S.obj k)] (i : I) :
    LinearMap.range (S.proj i : S.InvLim →ₗ[K] S.obj i) = S.stableImage i := by
  refine le_antisymm (by rintro _ ⟨z, rfl⟩; exact S.mem_stableImage.mpr fun j hij ↦
    ⟨S.proj j z, S.map_proj hij z⟩) fun x₀ hx₀ ↦ ?_
  let P := ∀ k : I, S.stableImage k
  have hlcStab : ∀ k : I, IsLinearlyCompact K (S.stableImage k) := fun k ↦
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  have hlcP : IsLinearlyCompact K P := IsLinearlyCompact.pi
  let C : Finset I → Set P := fun F ↦
    { x : P | (x i : S.obj i) = x₀ ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ (h : a ≤ b), S.map h (x b : S.obj b) = (x a : S.obj a) }
  have hC_ne : ∀ F : Finset I, (C F).Nonempty := fun F ↦ by
    classical
    rcases finset_exists_upper_bound F i with ⟨m, him, hFm⟩
    rcases S.map_stableImage_surjective him x₀ hx₀ with ⟨ym, hym_stab, hym_eq⟩
    let x : P := fun k ↦
      if hk : k ≤ m then ⟨S.map hk ym, S.map_stableImage_mem hk hym_stab⟩ else 0
    refine ⟨x, ?_, fun a ha b hb hab ↦ ?_⟩
    · simp only [x, him, ↓reduceDIte, hym_eq]
    · simp only [x, hFm a ha, hFm b hb, ↓reduceDIte]
      exact S.map_comp hab (hFm b hb) ym
  let hisB : Filter.IsBasis (fun _ : Finset I ↦ True) C :=
    { nonempty := ⟨∅, trivial⟩
      inter := fun {F₁ F₂} _ _ ↦ by
        classical
        exact ⟨F₁ ∪ F₂, trivial, fun x hx ↦
          ⟨⟨hx.1, fun a ha b hb h ↦
              hx.2 a (Finset.mem_union_left F₂ ha) b (Finset.mem_union_left F₂ hb) h⟩,
           ⟨hx.1, fun a ha b hb h ↦
              hx.2 a (Finset.mem_union_right F₁ ha) b (Finset.mem_union_right F₁ hb) h⟩⟩⟩ }
  let B := hisB.filterBasis
  have hB_ne : B.filter.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set P) ∈ B.filter := by rw [hbot]; exact Filter.mem_bot
    rcases B.mem_filter_iff.mp hempty with ⟨_, ⟨F, -, rfl⟩, hsub⟩
    exact Set.not_nonempty_empty ((hC_ne F).mono hsub)
  have hB_coset : ∀ s ∈ B, ∃ (x : P) (W : Submodule K P),
      IsClosed (W : Set P) ∧ s = (x + ·) '' (W : Set P) := by
    rintro _ ⟨F, -, rfl⟩
    rcases hC_ne F with ⟨xF, hxF⟩
    let W : Submodule K P :=
      { carrier := { d : P | (d i : S.obj i) = 0 ∧
          ∀ a ∈ F, ∀ b ∈ F, ∀ (h : a ≤ b), S.map h (d b : S.obj b) = (d a : S.obj a) }
        zero_mem' := ⟨rfl, fun _ _ _ _ _ ↦ map_zero _⟩
        add_mem' := fun {d₁ d₂} h₁ h₂ ↦
          ⟨by change (d₁ i : S.obj i) + (d₂ i : S.obj i) = 0; rw [h₁.1, h₂.1, add_zero],
           fun a ha b hb h ↦ by
            change S.map h ((d₁ b : S.obj b) + (d₂ b : S.obj b)) =
              (d₁ a : S.obj a) + (d₂ a : S.obj a)
            rw [map_add, h₁.2 a ha b hb h, h₂.2 a ha b hb h]⟩
        smul_mem' := fun c d hd ↦
          ⟨by change c • (d i : S.obj i) = 0; rw [hd.1, smul_zero],
           fun a ha b hb h ↦ by
            change S.map h (c • (d b : S.obj b)) = c • (d a : S.obj a)
            rw [map_smul, hd.2 a ha b hb h]⟩ }
    have hW_closed : IsClosed (W : Set P) := by
      have heq : (W : Set P) =
          { d : P | (d i : S.obj i) = 0 } ∩
            ⋂ a ∈ F, ⋂ b ∈ F, ⋂ (h : a ≤ b),
              { d : P | S.map h (d b : S.obj b) = (d a : S.obj a) } := by ext d; simp [W]
      rw [heq]
      refine (isClosed_eq (continuous_subtype_val.comp (continuous_apply i))
        continuous_const).inter (isClosed_biInter fun a _ ↦ isClosed_biInter fun b _ ↦
        isClosed_iInter fun h ↦ isClosed_eq
          ((S.map h).continuous.comp (continuous_subtype_val.comp (continuous_apply b)))
          (continuous_subtype_val.comp (continuous_apply a)))
    refine ⟨xF, W, hW_closed, ?_⟩
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hx ↦ ⟨x - xF, ⟨?_, fun a ha b hb h ↦ ?_⟩, add_sub_cancel xF x⟩,
      fun ⟨d, hd, hdx⟩ ↦ hdx ▸ ⟨?_, fun a ha b hb h ↦ ?_⟩⟩
    · change (x i : S.obj i) - (xF i : S.obj i) = 0; rw [hx.1, hxF.1, sub_self]
    · change S.map h ((x b : S.obj b) - (xF b : S.obj b)) = (x a : S.obj a) - (xF a : S.obj a)
      rw [map_sub, hx.2 a ha b hb h, hxF.2 a ha b hb h]
    · change (xF i : S.obj i) + (d i : S.obj i) = x₀; rw [hxF.1, hd.1, add_zero]
    · change S.map h ((xF b : S.obj b) + (d b : S.obj b)) = (xF a : S.obj a) + (d a : S.obj a)
      rw [map_add, hxF.2 a ha b hb h, hd.2 a ha b hb h]
  rcases (isLinearlyCompact_iff_coset.mp hlcP) B hB_ne hB_coset with ⟨x, hx⟩
  have hx_lim : (fun k ↦ (x k : S.obj k)) ∈ S.InvLim := fun a b hab ↦ by
    classical
    exact (hx (C {a, b}) ⟨{a, b}, trivial, rfl⟩).2 a (by simp) b (by simp) hab
  exact ⟨⟨fun k ↦ (x k : S.obj k), hx_lim⟩, (hx (C ∅) ⟨∅, trivial, rfl⟩).1⟩

/-- In a directed nonempty projective system of discrete spaces, the kernels
`LinearMap.ker (S.proj i)` form a neighborhood basis of `0` in `S.InvLim`. -/
theorem nhds_zero_hasBasis_ker_proj [IsDirected I (· ≤ ·)] [Nonempty I]
    [∀ i, DiscreteTopology (S.obj i)] :
    (𝓝 (0 : S.InvLim)).HasBasis (fun _ : I ↦ True)
      (fun i ↦ (LinearMap.ker (S.proj i : S.InvLim →ₗ[K] S.obj i) : Set S.InvLim)) := by
  refine Filter.hasBasis_iff.mpr fun t ↦ ?_
  have hnhds : 𝓝 (0 : S.InvLim) =
      Filter.comap (fun x : S.InvLim ↦ (x : ∀ i, S.obj i)) (𝓝 (0 : ∀ i, S.obj i)) :=
    Topology.IsInducing.subtypeVal.nhds_eq_comap (0 : S.InvLim)
  rw [hnhds, Filter.mem_comap]
  have h0_val : ((0 : S.InvLim) : ∀ i, S.obj i) = 0 := rfl
  change (∃ t_pi ∈ 𝓝 ((0 : S.InvLim) : ∀ i, S.obj i),
    (fun x : S.InvLim ↦ (x : ∀ i, S.obj i)) ⁻¹' t_pi ⊆ t) ↔ _
  rw [h0_val, nhds_pi]
  have hpi_pure : Filter.pi (fun i ↦ 𝓝 ((0 : ∀ j, S.obj j) i)) =
      Filter.pi (fun i ↦ pure ((0 : ∀ j, S.obj j) i)) := by
    congr 1; funext i; exact congrFun (@nhds_discrete (S.obj i) _ _) _
  rw [hpi_pure]
  constructor
  · rintro ⟨t_pi, ht_pi, ht_sub⟩
    rcases Filter.mem_pi_pure.mp ht_pi with ⟨F, hFfin, hF_sub⟩
    classical
    obtain ⟨i₀⟩ := ‹Nonempty I›
    rcases finset_exists_upper_bound hFfin.toFinset i₀ with ⟨m, -, hm⟩
    refine ⟨m, trivial, fun x hx ↦ ht_sub (hF_sub _ fun k hkF ↦ ?_)⟩
    change S.proj k x = 0
    have hxm : S.proj m x = 0 := LinearMap.mem_ker.mp hx
    rw [← S.map_proj (hm k (hFfin.mem_toFinset.mpr hkF)) x, hxm, map_zero]
  · rintro ⟨i, -, hi_sub⟩
    exact ⟨({i} : Set I).pi fun _ ↦ {(0 : _)},
      Filter.mem_pi_pure.mpr ⟨{i}, Set.finite_singleton i, fun _ hg k hk ↦ hg k hk⟩,
      fun x hx ↦ hi_sub (LinearMap.mem_ker.mpr (hx i (Set.mem_singleton i)))⟩

end Stabilization

/-! ### Tensor Product of Projective Systems -/

section TensorSystem

variable {K : Type v} {I : Type w₁} {J : Type w₂} [Field K] [Preorder I] [Preorder J]

/-- The tensor product of two projective systems `S₁` over `I` and `S₂` over `J`, indexed by
`I × J` with discrete objects `S₁.obj i ⊗[K] S₂.obj j` and transition maps
`TensorProduct.map (S₁.map h₁) (S₂.map h₂)`. -/
@[expose] noncomputable def tensor (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J) :
    ProjectiveSystem.{max u₁ u₂, v, max w₁ w₂} K (I × J) where
  obj p := S₁.obj p.1 ⊗[K] S₂.obj p.2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  topologicalSpace _ := ⊥
  map {p₁ p₂} h :=
    let _ : TopologicalSpace (S₁.obj p₁.1 ⊗[K] S₂.obj p₁.2) := ⊥
    let _ : TopologicalSpace (S₁.obj p₂.1 ⊗[K] S₂.obj p₂.2) := ⊥
    { toLinearMap := TensorProduct.map (S₁.map h.1).toLinearMap (S₂.map h.2).toLinearMap
      cont := by
        let _ : TopologicalSpace (S₁.obj p₁.1 ⊗[K] S₂.obj p₁.2) := ⊥
        let _ : DiscreteTopology (S₁.obj p₂.1 ⊗[K] S₂.obj p₂.2) := ⟨rfl⟩
        exact continuous_of_discreteTopology }
  map_refl p x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        change (S₁.map (le_refl p.1) a) ⊗ₜ[K] (S₂.map (le_refl p.2) b) = a ⊗ₜ[K] b
        rw [S₁.map_refl, S₂.map_refl]
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp {p₁ p₂ p₃} h₁₂ h₂₃ x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        change S₁.map h₁₂.1 (S₁.map h₂₃.1 a) ⊗ₜ[K] S₂.map h₁₂.2 (S₂.map h₂₃.2 b) =
          S₁.map (le_trans h₁₂.1 h₂₃.1) a ⊗ₜ[K] S₂.map (le_trans h₁₂.2 h₂₃.2) b
        rw [S₁.map_comp, S₂.map_comp]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

@[simp]
theorem tensor_map_tmul (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J) {p₁ p₂ : I × J} (h : p₁ ≤ p₂)
    (a : S₁.obj p₂.1) (b : S₂.obj p₂.2) :
    (S₁.tensor S₂).map h (a ⊗ₜ[K] b) = S₁.map h.1 a ⊗ₜ[K] S₂.map h.2 b := by
  rfl

/-- Every object of `S₁.tensor S₂` carries the discrete topology. -/
theorem discreteTopology_tensor_obj (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J) (p : I × J) :
    DiscreteTopology ((S₁.tensor S₂).obj p) :=
  ⟨rfl⟩

/-- If every object of `S₁` and `S₂` is finite-dimensional over `K`, then every object of
`S₁.tensor S₂` is finite-dimensional over `K`. -/
theorem finiteDimensional_tensor_obj (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, FiniteDimensional K (S₁.obj i)] [∀ j, FiniteDimensional K (S₂.obj j)] (p : I × J) :
    FiniteDimensional K ((S₁.tensor S₂).obj p) := by
  let b₁ := Module.Basis.ofVectorSpace K (S₁.obj p.1)
  let b₂ := Module.Basis.ofVectorSpace K (S₂.obj p.2)
  have hfin₁ : Finite (Module.Basis.ofVectorSpaceIndex K (S₁.obj p.1)) :=
    Module.Finite.finite_basis b₁
  have hfin₂ : Finite (Module.Basis.ofVectorSpaceIndex K (S₂.obj p.2)) :=
    Module.Finite.finite_basis b₂
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (S₁.obj p.1) ×
      Module.Basis.ofVectorSpaceIndex K (S₂.obj p.2)) := Fintype.ofFinite _
  exact Module.Finite.of_basis (b₁.tensorProduct b₂)

/-- The inverse limit `(S₁.tensor S₂).InvLim` of a tensor projective system of finite-dimensional
spaces is linearly compact. -/
theorem isLinearlyCompact_tensor_invLim (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, FiniteDimensional K (S₁.obj i)] [∀ j, FiniteDimensional K (S₂.obj j)] :
    IsLinearlyCompact K (S₁.tensor S₂).InvLim := by
  have hlcObj : ∀ p : I × J, IsLinearlyCompact K ((S₁.tensor S₂).obj p) := fun p ↦ by
    have hdisc : DiscreteTopology ((S₁.tensor S₂).obj p) := discreteTopology_tensor_obj S₁ S₂ p
    have hfd : FiniteDimensional K ((S₁.tensor S₂).obj p) := finiteDimensional_tensor_obj S₁ S₂ p
    exact isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  exact ProjectiveSystem.isLinearlyCompact_invLim (S := S₁.tensor S₂)

end TensorSystem

end ProjectiveSystem

/-! ### Complete Tensor Product via Arbitrary Projective Systems -/

section ProjSystemRealization

variable {K : Type v} {I : Type w₁} {J : Type w₂} {V : Type u} {W : Type w}
  [Field K] [Preorder I] [Preorder J]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

/-- The canonical continuous `K`-bilinear map `V × W → (S₁.tensor S₂).InvLim` induced by
isomorphisms `e₁ : V ≃L[K] S₁.InvLim` and `e₂ : W ≃L[K] S₂.InvLim` into discrete projective
systems. -/
noncomputable def projSystemBilin (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, DiscreteTopology (S₁.obj i)] [∀ j, DiscreteTopology (S₂.obj j)]
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) :
    ContinuousBilinearMap K V W (S₁.tensor S₂).InvLim where
  toLinearMap :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            ⟨fun p ↦ S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w), fun _ _ h ↦ by
              change S₁.map h.1 (S₁.proj _ (e₁ v)) ⊗ₜ[K] S₂.map h.2 (S₂.proj _ (e₂ w)) = _
              rw [S₁.map_proj, S₂.map_proj]⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext (funext fun p ↦ by
            change S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ (w₁ + w₂)) =
              S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w₁) +
                S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w₂)
            rw [map_add, map_add, TensorProduct.tmul_add])
          map_smul' := fun c w ↦ Subtype.ext (funext fun p ↦ by
            change S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ (c • w)) =
              c • (S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w))
            rw [map_smul, map_smul, TensorProduct.tmul_smul]) }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change S₁.proj p.1 (e₁ (v₁ + v₂)) ⊗ₜ[K] S₂.proj p.2 (e₂ w) =
          S₁.proj p.1 (e₁ v₁) ⊗ₜ[K] S₂.proj p.2 (e₂ w) +
            S₁.proj p.1 (e₁ v₂) ⊗ₜ[K] S₂.proj p.2 (e₂ w)
        rw [map_add, map_add, TensorProduct.add_tmul])
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ Subtype.ext (funext fun p ↦ by
        change S₁.proj p.1 (e₁ (c • v)) ⊗ₜ[K] S₂.proj p.2 (e₂ w) =
          c • (S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w))
        rw [map_smul, map_smul, ← TensorProduct.smul_tmul']) }
  cont := by
    let g : V × W → (S₁.tensor S₂).InvLim := fun q ↦
      ⟨fun p ↦ S₁.proj p.1 (e₁ q.1) ⊗ₜ[K] S₂.proj p.2 (e₂ q.2), fun _ _ h ↦ by
        change S₁.map h.1 (S₁.proj _ (e₁ q.1)) ⊗ₜ[K] S₂.map h.2 (S₂.proj _ (e₂ q.2)) = _
        rw [S₁.map_proj, S₂.map_proj]⟩
    change Continuous g
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_pi fun p ↦ ?_
    have hpair : Continuous (fun q : V × W ↦ (S₁.proj p.1 (e₁ q.1), S₂.proj p.2 (e₂ q.2))) :=
      (((S₁.proj p.1).continuous.comp e₁.continuous).comp continuous_fst).prodMk
        (((S₂.proj p.2).continuous.comp e₂.continuous).comp continuous_snd)
    have hdisc_prod : DiscreteTopology (S₁.obj p.1 × S₂.obj p.2) := inferInstance
    let tmap : S₁.obj p.1 × S₂.obj p.2 → (S₁.tensor S₂).obj p := fun ab ↦ ab.1 ⊗ₜ[K] ab.2
    have htmap : Continuous[instTopologicalSpaceProd, (S₁.tensor S₂).topologicalSpace p] tmap :=
      @continuous_of_discreteTopology _ _ hdisc_prod _ ((S₁.tensor S₂).topologicalSpace p) tmap
    exact htmap.comp hpair

@[simp]
theorem proj_projSystemBilin (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, DiscreteTopology (S₁.obj i)] [∀ j, DiscreteTopology (S₂.obj j)]
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) (p : I × J) (v : V) (w : W) :
    (S₁.tensor S₂).proj p (projSystemBilin S₁ S₂ e₁ e₂ v w) =
      S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w) := by
  rfl

/-- Natural `K`-linear map `V ⊗[K] W → S₁.obj p.1 ⊗[K] S₂.obj p.2` at index `p = (i, j)`. -/
noncomputable def projSystemTensorMap (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) (p : I × J) :
    (V ⊗[K] W) →ₗ[K] (S₁.obj p.1 ⊗[K] S₂.obj p.2) :=
  TensorProduct.map ((S₁.proj p.1).toLinearMap.comp e₁.toLinearMap)
    ((S₂.proj p.2).toLinearMap.comp e₂.toLinearMap)

@[simp]
theorem projSystemTensorMap_tmul (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) (p : I × J) (v : V) (w : W) :
    projSystemTensorMap S₁ S₂ e₁ e₂ p (v ⊗ₜ[K] w) =
      S₁.proj p.1 (e₁ v) ⊗ₜ[K] S₂.proj p.2 (e₂ w) := by
  rfl

/-- Canonical `K`-linear map from the algebraic tensor product `V ⊗[K] W` into
`(S₁.tensor S₂).InvLim`. -/
noncomputable def projSystemFromTensor (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, DiscreteTopology (S₁.obj i)] [∀ j, DiscreteTopology (S₂.obj j)]
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) :
    (V ⊗[K] W) →ₗ[K] (S₁.tensor S₂).InvLim :=
  TensorProduct.lift (projSystemBilin S₁ S₂ e₁ e₂).toLinearMap

@[simp]
theorem projSystemFromTensor_tmul (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, DiscreteTopology (S₁.obj i)] [∀ j, DiscreteTopology (S₂.obj j)]
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) (v : V) (w : W) :
    projSystemFromTensor S₁ S₂ e₁ e₂ (v ⊗ₜ[K] w) = projSystemBilin S₁ S₂ e₁ e₂ v w := by
  rfl

@[simp]
theorem proj_projSystemFromTensor (S₁ : ProjectiveSystem.{u₁, v, w₁} K I)
    (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
    [∀ i, DiscreteTopology (S₁.obj i)] [∀ j, DiscreteTopology (S₂.obj j)]
    (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim) (p : I × J) (x : V ⊗[K] W) :
    (S₁.tensor S₂).proj p (projSystemFromTensor S₁ S₂ e₁ e₂ x) =
      projSystemTensorMap S₁ S₂ e₁ e₂ p x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
      rw [projSystemFromTensor_tmul, proj_projSystemBilin, projSystemTensorMap_tmul]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]; rfl

private lemma tensorProduct_map_injective_of_field {A₁ A₂ B₁ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    {f : A₁ →ₗ[K] A₂} {g : B₁ →ₗ[K] B₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  rcases LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf) with ⟨f', hf'⟩
  rcases LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg) with ⟨g', hg'⟩
  have hcomp : (TensorProduct.map f' g').comp (TensorProduct.map f g) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hf', hg', TensorProduct.map_id]
  exact Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hcomp x)

namespace CompleteTensorProduct

section ProjEquiv

variable [IsDirected I (· ≤ ·)] [Nonempty I] [IsDirected J (· ≤ ·)] [Nonempty J]
  [IsLinearlyCompact K V] [IsLinearlyCompact K W]
  (S₁ : ProjectiveSystem.{u₁, v, w₁} K I) (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
  [∀ i, FiniteDimensional K (S₁.obj i)] [∀ i, DiscreteTopology (S₁.obj i)]
  [∀ j, FiniteDimensional K (S₂.obj j)] [∀ j, DiscreteTopology (S₂.obj j)]
  (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim)

/-- Topological `K`-linear isomorphism between `CompleteTensorProduct K V W` and the inverse limit
`(S₁.tensor S₂).InvLim` for arbitrary directed finite-dimensional discrete projective system
representations of `V` and `W`. -/
noncomputable def projSystemEquiv : CompleteTensorProduct K V W ≃L[K] (S₁.tensor S₂).InvLim := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  let Φ : CompleteTensorProduct K V W →L[K] (S₁.tensor S₂).InvLim :=
    CompleteTensorProduct.lift (projSystemBilin S₁ S₂ e₁ e₂)
  have hΦ_inj : Function.Injective Φ := by
    intro z₁ z₂ h12
    rw [← sub_eq_zero]
    have hΦ0 : Φ (z₁ - z₂) = 0 := by rw [map_sub, h12, sub_self]
    refine CompleteTensorProduct.ext fun U U' ↦ ?_
    rw [map_zero]
    rcases S₁.nhds_zero_hasBasis_ker_proj.mem_iff.mp
      ((U.2.preimage e₁.symm.continuous).mem_nhds (by simp)) with ⟨i, -, hi_sub⟩
    rcases S₂.nhds_zero_hasBasis_ker_proj.mem_iff.mp
      ((U'.2.preimage e₂.symm.continuous).mem_nhds (by simp)) with ⟨j, -, hj_sub⟩
    let l₁ : V →ₗ[K] S₁.obj i := (S₁.proj i).toLinearMap.comp e₁.toLinearMap
    let l₂ : W →ₗ[K] S₂.obj j := (S₂.proj j).toLinearMap.comp e₂.toLinearMap
    let Uᵢ : OpenSubmodule K V :=
      ⟨LinearMap.ker l₁, (isOpen_discrete _).preimage ((S₁.proj i).continuous.comp e₁.continuous)⟩
    let U'ⱼ : OpenSubmodule K W :=
      ⟨LinearMap.ker l₂, (isOpen_discrete _).preimage ((S₂.proj j).continuous.comp e₂.continuous)⟩
    have hle₁ : Uᵢ.1 ≤ U.1 := fun v hv ↦ by simpa using hi_sub hv
    have hle₂ : U'ⱼ.1 ≤ U'.1 := fun w hw ↦ by simpa using hj_sub hw
    let fᵢ : (V ⧸ Uᵢ.1) →ₗ[K] S₁.obj i := Uᵢ.1.liftQ l₁ le_rfl
    let gⱼ : (W ⧸ U'ⱼ.1) →ₗ[K] S₂.obj j := U'ⱼ.1.liftQ l₂ le_rfl
    have hfg_inj : Function.Injective (TensorProduct.map fᵢ gⱼ) :=
      tensorProduct_map_injective_of_field
        (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot Uᵢ.1 l₁ le_rfl le_rfl))
        (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot U'ⱼ.1 l₂ le_rfl le_rfl))
    let ψ : ((tensorProjectiveSystem K V W).obj
        (OrderDual.toDual Uᵢ, OrderDual.toDual U'ⱼ)) →L[K] (S₁.tensor S₂).obj (i, j) :=
      { toLinearMap := TensorProduct.map fᵢ gⱼ
        cont := by
          let _ : DiscreteTopology ((tensorProjectiveSystem K V W).obj
              (OrderDual.toDual Uᵢ, OrderDual.toDual U'ⱼ)) := ⟨rfl⟩
          exact continuous_of_discreteTopology }
    have ht2Obj : T2Space ((S₁.tensor S₂).obj (i, j)) := by
      have hdiscObj : DiscreteTopology ((S₁.tensor S₂).obj (i, j)) :=
        ProjectiveSystem.discreteTopology_tensor_obj S₁ S₂ (i, j)
      infer_instance
    have hcomm : (((S₁.tensor S₂).proj (i, j)).comp Φ : CompleteTensorProduct K V W → _) =
        (ψ.comp (CompleteTensorProduct.proj Uᵢ U'ⱼ) : CompleteTensorProduct K V W → _) := by
      refine Continuous.ext_on denseRange_fromTensorProduct
        (((S₁.tensor S₂).proj (i, j)).comp Φ).continuous
        (ψ.comp (CompleteTensorProduct.proj Uᵢ U'ⱼ)).continuous ?_
      rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.inductionOn with
      | tmul v w =>
          rw [fromTensorProduct_tmul]
          change (S₁.tensor S₂).proj (i, j) (Φ (tmk v w)) =
            TensorProduct.map fᵢ gⱼ (proj Uᵢ U'ⱼ (tmk v w))
          rw [CompleteTensorProduct.lift_tmk, proj_projSystemBilin, proj_tmk]; rfl
      | add _ _ ha hb =>
          simp only [ContinuousLinearMap.comp_apply, map_add]
          exact congrArg₂ (· + ·) ha hb
    have hproj_zero : proj Uᵢ U'ⱼ (z₁ - z₂) = 0 := by
      have hψ_inj : Function.Injective ψ := hfg_inj
      apply hψ_inj
      have hz := congrFun hcomm (z₁ - z₂)
      simpa [hΦ0] using hz.symm
    rw [← proj_map hle₁ hle₂ (z₁ - z₂), hproj_zero, map_zero]
  have hΦ_surj : Function.Surjective Φ := by
    have himg_cl : IsClosed
        (LinearMap.range (Φ : CompleteTensorProduct K V W →ₗ[K] (S₁.tensor S₂).InvLim) :
          Set (S₁.tensor S₂).InvLim) :=
      IsLinearlyCompact.isClosed_submodule (IsLinearlyCompact.range_continuousLinearMap Φ)
    intro y
    suffices hy : y ∈ closure
        (LinearMap.range (Φ : CompleteTensorProduct K V W →ₗ[K] (S₁.tensor S₂).InvLim) :
          Set (S₁.tensor S₂).InvLim) by
      rw [himg_cl.closure_eq] at hy; exact hy
    rw [mem_closure_iff_nhds]
    intro t ht
    have hshift : (fun z : (S₁.tensor S₂).InvLim ↦ y + z) ⁻¹' t ∈ 𝓝 (0 : (S₁.tensor S₂).InvLim) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using ht)
    have hdirProd : IsDirected (I × J) (· ≤ ·) := isDirected_prod
    have hdiscProd : ∀ p : I × J, DiscreteTopology ((S₁.tensor S₂).obj p) :=
      ProjectiveSystem.discreteTopology_tensor_obj S₁ S₂
    rcases (S₁.tensor S₂).nhds_zero_hasBasis_ker_proj.mem_iff.mp hshift with ⟨⟨i, j⟩, -, hij_sub⟩
    rcases S₁.exists_stableImage_eq_range i with ⟨i', hi, hstab₁⟩
    rcases S₂.exists_stableImage_eq_range j with ⟨j', hj, hstab₂⟩
    have hlift : ∀ u : S₁.obj i' ⊗[K] S₂.obj j', ∃ x : V ⊗[K] W,
        (S₁.tensor S₂).proj (i, j) (Φ (fromTensorProduct x)) =
          (S₁.tensor S₂).map (i := (i, j)) (j := (i', j')) ⟨hi, hj⟩ u := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
          have ha : S₁.map hi a ∈ LinearMap.range (S₁.proj i).toLinearMap := by
            rw [S₁.range_proj_eq_stableImage i, hstab₁ (le_refl i')]; exact ⟨a, rfl⟩
          have hb : S₂.map hj b ∈ LinearMap.range (S₂.proj j).toLinearMap := by
            rw [S₂.range_proj_eq_stableImage j, hstab₂ (le_refl j')]; exact ⟨b, rfl⟩
          rcases ha with ⟨z₁, hz₁⟩; rcases hb with ⟨z₂, hz₂⟩
          have hz₁' : S₁.proj i z₁ = S₁.map hi a := hz₁
          have hz₂' : S₂.proj j z₂ = S₂.map hj b := hz₂
          refine ⟨e₁.symm z₁ ⊗ₜ[K] e₂.symm z₂, ?_⟩
          rw [fromTensorProduct_tmul]
          change (S₁.tensor S₂).proj (i, j) (Φ (tmk (e₁.symm z₁) (e₂.symm z₂))) =
            (S₁.tensor S₂).map (i := (i, j)) (j := (i', j')) ⟨hi, hj⟩ (a ⊗ₜ[K] b)
          rw [CompleteTensorProduct.lift_tmk, proj_projSystemBilin, e₁.apply_symm_apply,
            e₂.apply_symm_apply]
          change S₁.proj i z₁ ⊗ₜ[K] S₂.proj j z₂ = S₁.map hi a ⊗ₜ[K] S₂.map hj b
          rw [hz₁', hz₂']
      | add a b hu₁ hu₂ =>
          rcases hu₁ with ⟨x₁, hx₁⟩; rcases hu₂ with ⟨x₂, hx₂⟩
          let a' : (S₁.tensor S₂).obj (i', j') := a
          let b' : (S₁.tensor S₂).obj (i', j') := b
          refine ⟨x₁ + x₂, ?_⟩
          rw [map_add, map_add, map_add, hx₁, hx₂]
          exact (map_add ((S₁.tensor S₂).map (i := (i, j)) (j := (i', j')) ⟨hi, hj⟩) a' b').symm
    rcases hlift ((S₁.tensor S₂).proj (i', j') y) with ⟨x, hx⟩
    have hdiff_ker : Φ (fromTensorProduct x) - y ∈
        LinearMap.ker (((S₁.tensor S₂).proj (i, j)).toLinearMap) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hx,
        (S₁.tensor S₂).map_proj (i := (i, j)) (j := (i', j')) ⟨hi, hj⟩ y, sub_self]
    exact ⟨Φ (fromTensorProduct x), by simpa [add_sub_cancel] using hij_sub hdiff_ker,
      fromTensorProduct x, rfl⟩
  exact ContinuousLinearEquiv.ofBijective_of_isLinearlyCompact Φ ⟨hΦ_inj, hΦ_surj⟩

@[simp]
theorem projSystemEquiv_tmk (v : V) (w : W) :
    projSystemEquiv S₁ S₂ e₁ e₂ (tmk v w) = projSystemBilin S₁ S₂ e₁ e₂ v w := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  exact CompleteTensorProduct.lift_tmk (projSystemBilin S₁ S₂ e₁ e₂) v w

theorem projSystemEquiv_fromTensorProduct (x : V ⊗[K] W) :
    projSystemEquiv S₁ S₂ e₁ e₂ (fromTensorProduct x) = projSystemFromTensor S₁ S₂ e₁ e₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [fromTensorProduct_tmul, projSystemEquiv_tmk, projSystemFromTensor_tmul]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The inverse limit `(S₁.tensor S₂).InvLim` together with `projSystemBilin S₁ S₂ e₁ e₂` satisfies
the universal property `IsCompleteTensorProduct` for linearly compact targets in any universe `z`.
-/
theorem isCompleteTensorProduct_projSystem :
    IsCompleteTensorProduct.{u, v, w, z} K V W (S₁.tensor S₂).InvLim
      (projSystemBilin S₁ S₂ e₁ e₂) where
  isLinearlyCompact := ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  universal Z _ _ _ _ β := by
    let e := projSystemEquiv S₁ S₂ e₁ e₂
    refine ⟨(CompleteTensorProduct.lift β).comp e.symm.toContinuousLinearMap,
      ContinuousBilinearMap.ext fun v w ↦ ?_, fun g hg ↦ ?_⟩
    · change CompleteTensorProduct.lift β (e.symm (projSystemBilin S₁ S₂ e₁ e₂ v w)) = β v w
      rw [← projSystemEquiv_tmk S₁ S₂ e₁ e₂ v w, e.symm_apply_apply,
        CompleteTensorProduct.lift_tmk]
    · have hge : g.comp e.toContinuousLinearMap = CompleteTensorProduct.lift β := by
        refine CompleteTensorProduct.lift_unique β _ (ContinuousBilinearMap.ext fun v w ↦ ?_)
        change g (e (tmk v w)) = β v w
        rw [projSystemEquiv_tmk]
        exact congrArg (fun φ : ContinuousBilinearMap K V W Z ↦ φ v w) hg
      ext y
      change g y = CompleteTensorProduct.lift β (e.symm y)
      rw [← hge]; simp

/-- Independence of inverse-limit representation: two pairs of directed finite-dimensional discrete
projective systems representing `V` and `W` yield canonically topologically isomorphic tensor
inverse limits. -/
noncomputable def projSystem_independent {I' J' : Type*} [Preorder I'] [IsDirected I' (· ≤ ·)]
    [Nonempty I'] [Preorder J'] [IsDirected J' (· ≤ ·)] [Nonempty J']
    (T₁ : ProjectiveSystem K I') (T₂ : ProjectiveSystem K J')
    [∀ i, FiniteDimensional K (T₁.obj i)] [∀ i, DiscreteTopology (T₁.obj i)]
    [∀ j, FiniteDimensional K (T₂.obj j)] [∀ j, DiscreteTopology (T₂.obj j)]
    (f₁ : V ≃L[K] T₁.InvLim) (f₂ : W ≃L[K] T₂.InvLim) :
    (S₁.tensor S₂).InvLim ≃L[K] (T₁.tensor T₂).InvLim :=
  (projSystemEquiv S₁ S₂ e₁ e₂).symm.trans (projSystemEquiv T₁ T₂ f₁ f₂)

@[simp]
theorem projSystem_independent_bilin {I' J' : Type*} [Preorder I'] [IsDirected I' (· ≤ ·)]
    [Nonempty I'] [Preorder J'] [IsDirected J' (· ≤ ·)] [Nonempty J']
    (T₁ : ProjectiveSystem K I') (T₂ : ProjectiveSystem K J')
    [∀ i, FiniteDimensional K (T₁.obj i)] [∀ i, DiscreteTopology (T₁.obj i)]
    [∀ j, FiniteDimensional K (T₂.obj j)] [∀ j, DiscreteTopology (T₂.obj j)]
    (f₁ : V ≃L[K] T₁.InvLim) (f₂ : W ≃L[K] T₂.InvLim) (v : V) (w : W) :
    projSystem_independent S₁ S₂ e₁ e₂ T₁ T₂ f₁ f₂ (projSystemBilin S₁ S₂ e₁ e₂ v w) =
      projSystemBilin T₁ T₂ f₁ f₂ v w := by
  change projSystemEquiv T₁ T₂ f₁ f₂ ((projSystemEquiv S₁ S₂ e₁ e₂).symm
    (projSystemBilin S₁ S₂ e₁ e₂ v w)) = _
  rw [← projSystemEquiv_tmk S₁ S₂ e₁ e₂ v w, ContinuousLinearEquiv.symm_apply_apply,
    projSystemEquiv_tmk]

end ProjEquiv

end CompleteTensorProduct

/-! ### Explicit Kernel-Neighborhood Topology and Uniform Completion -/

section KernelTopology

variable [IsDirected I (· ≤ ·)] [Nonempty I] [IsDirected J (· ≤ ·)] [Nonempty J]
  (S₁ : ProjectiveSystem.{u₁, v, w₁} K I) (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
  (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim)

/-- The additive group filter basis on `V ⊗[K] W` consisting of the kernels of the natural maps
`projSystemTensorMap S₁ S₂ e₁ e₂ p : V ⊗[K] W → S₁.obj p.1 ⊗[K] S₂.obj p.2`. -/
@[instance_reducible]
noncomputable def tensorKernelFilterBasis : AddGroupFilterBasis (V ⊗[K] W) :=
  addGroupFilterBasisOfComm
    (sets := { s | ∃ p : I × J,
      s = (LinearMap.ker (projSystemTensorMap S₁ S₂ e₁ e₂ p) : Set (V ⊗[K] W)) })
    (nonempty := by
      obtain ⟨i₀⟩ := ‹Nonempty I›; obtain ⟨j₀⟩ := ‹Nonempty J›
      exact ⟨_, (i₀, j₀), rfl⟩)
    (inter_sets := by
      rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
      rcases directed_of (· ≤ ·) p₁.1 p₂.1 with ⟨i, hi₁, hi₂⟩
      rcases directed_of (· ≤ ·) p₁.2 p₂.2 with ⟨j, hj₁, hj₂⟩
      refine ⟨(LinearMap.ker (projSystemTensorMap S₁ S₂ e₁ e₂ (i, j)) : Set (V ⊗[K] W)),
        ⟨(i, j), rfl⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
      · have hfac : projSystemTensorMap S₁ S₂ e₁ e₂ p₁ =
            (TensorProduct.map (S₁.map hi₁).toLinearMap (S₂.map hj₁).toLinearMap).comp
              (projSystemTensorMap S₁ S₂ e₁ e₂ (i, j)) := by
          ext v w
          change S₁.proj p₁.1 (e₁ v) ⊗ₜ[K] S₂.proj p₁.2 (e₂ w) =
            S₁.map hi₁ (S₁.proj i (e₁ v)) ⊗ₜ[K] S₂.map hj₁ (S₂.proj j (e₂ w))
          rw [S₁.map_proj, S₂.map_proj]
        rw [SetLike.mem_coe, LinearMap.mem_ker, hfac, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hx, map_zero]
      · have hfac : projSystemTensorMap S₁ S₂ e₁ e₂ p₂ =
            (TensorProduct.map (S₁.map hi₂).toLinearMap (S₂.map hj₂).toLinearMap).comp
              (projSystemTensorMap S₁ S₂ e₁ e₂ (i, j)) := by
          ext v w
          change S₁.proj p₂.1 (e₁ v) ⊗ₜ[K] S₂.proj p₂.2 (e₂ w) =
            S₁.map hi₂ (S₁.proj i (e₁ v)) ⊗ₜ[K] S₂.map hj₂ (S₂.proj j (e₂ w))
          rw [S₁.map_proj, S₂.map_proj]
        rw [SetLike.mem_coe, LinearMap.mem_ker, hfac, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hx, map_zero])
    (zero := by rintro _ ⟨p, rfl⟩; exact (LinearMap.ker _).zero_mem)
    (add := by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact (LinearMap.ker _).add_mem hx hy⟩)
    (neg := by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, fun _ hx ↦ (LinearMap.ker _).neg_mem hx⟩)

/-- The explicit kernel-neighborhood topology on `V ⊗[K] W` generated by
`tensorKernelFilterBasis`. -/
@[instance_reducible]
noncomputable def tensorKernelTopology : TopologicalSpace (V ⊗[K] W) :=
  (tensorKernelFilterBasis S₁ S₂ e₁ e₂).topology

/-- The explicit additive-group uniformity on `V ⊗[K] W` generated by
`tensorKernelFilterBasis`. -/
@[instance_reducible]
noncomputable def tensorKernelUniformSpace : UniformSpace (V ⊗[K] W) :=
  (tensorKernelFilterBasis S₁ S₂ e₁ e₂).uniformSpace

theorem tensorKernelUniformSpace_toTopologicalSpace :
    (tensorKernelUniformSpace S₁ S₂ e₁ e₂).toTopologicalSpace =
      tensorKernelTopology S₁ S₂ e₁ e₂ := by
  rfl

/-- Under `tensorKernelTopology S₁ S₂ e₁ e₂`, the kernels `LinearMap.ker (projSystemTensorMap p)`
form a fundamental system of neighborhoods of `0` in `V ⊗[K] W`. -/
theorem nhds_zero_hasBasis_tensorKernel :
    (@nhds (V ⊗[K] W) (tensorKernelTopology S₁ S₂ e₁ e₂) 0).HasBasis
      (fun _ : I × J ↦ True)
      (fun p ↦ (LinearMap.ker (projSystemTensorMap S₁ S₂ e₁ e₂ p) : Set (V ⊗[K] W))) := by
  have hb := (tensorKernelFilterBasis S₁ S₂ e₁ e₂).nhds_zero_hasBasis
  refine Filter.hasBasis_iff.mpr fun t ↦ ?_
  change t ∈ @nhds (V ⊗[K] W) (tensorKernelFilterBasis S₁ S₂ e₁ e₂).topology 0 ↔ _
  rw [hb.mem_iff]
  exact ⟨fun ⟨_, ⟨p, rfl⟩, hsub⟩ ↦ ⟨p, trivial, hsub⟩, fun ⟨p, _, hsub⟩ ↦ ⟨_, ⟨p, rfl⟩, hsub⟩⟩

private lemma isUniformAddGroup_comap_addHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [uB : UniformSpace B] [IsUniformAddGroup B] (f : A →+ B) :
    @IsUniformAddGroup A (UniformSpace.comap f uB) _ := by
  let _ : UniformSpace A := UniformSpace.comap f uB
  refine ⟨uniformContinuous_comap' ?_⟩
  have hfun : (f ∘ fun p : A × A ↦ p.1 - p.2) = fun p ↦ f p.1 - f p.2 := by
    ext p; exact map_sub f p.1 p.2
  rw [hfun]
  exact uniformContinuous_sub.comp ((uniformContinuous_comap.comp uniformContinuous_fst).prodMk
    (uniformContinuous_comap.comp uniformContinuous_snd))

/-- The explicit kernel uniformity `tensorKernelUniformSpace S₁ S₂ e₁ e₂` on `V ⊗[K] W` equals the
pullback of the canonical additive-group uniformity on `(S₁.tensor S₂).InvLim` along
`projSystemFromTensor S₁ S₂ e₁ e₂`. -/
theorem tensorKernelUniformSpace_eq_comap_projSystem
    [∀ i, FiniteDimensional K (S₁.obj i)] [∀ i, DiscreteTopology (S₁.obj i)]
    [∀ j, FiniteDimensional K (S₂.obj j)] [∀ j, DiscreteTopology (S₂.obj j)] :
    tensorKernelUniformSpace S₁ S₂ e₁ e₂ =
      UniformSpace.comap (projSystemFromTensor S₁ S₂ e₁ e₂)
        (@IsTopologicalAddGroup.rightUniformSpace (S₁.tensor S₂).InvLim _ _
          (ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂).toIsTopologicalAddGroup) := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  let uL : UniformSpace (S₁.tensor S₂).InvLim := IsTopologicalAddGroup.rightUniformSpace _
  have huL : @IsUniformAddGroup (S₁.tensor S₂).InvLim uL _ :=
    @isUniformAddGroup_of_addCommGroup _ _ _ _
  have hu₁ : @IsUniformAddGroup (V ⊗[K] W) (tensorKernelUniformSpace S₁ S₂ e₁ e₂) _ :=
    (tensorKernelFilterBasis S₁ S₂ e₁ e₂).isUniformAddGroup
  have hu₂ : @IsUniformAddGroup (V ⊗[K] W)
      (UniformSpace.comap (projSystemFromTensor S₁ S₂ e₁ e₂) uL) _ :=
    @isUniformAddGroup_comap_addHom _ _ _ _ uL huL (projSystemFromTensor S₁ S₂ e₁ e₂).toAddMonoidHom
  refine IsUniformAddGroup.ext hu₁ hu₂ ?_
  have hdirProd : IsDirected (I × J) (· ≤ ·) := isDirected_prod
  have hdiscProd : ∀ p : I × J, DiscreteTopology ((S₁.tensor S₂).obj p) :=
    ProjectiveSystem.discreteTopology_tensor_obj S₁ S₂
  have hb₁ := nhds_zero_hasBasis_tensorKernel S₁ S₂ e₁ e₂
  have hb₂ : (@nhds (V ⊗[K] W)
        (UniformSpace.comap (projSystemFromTensor S₁ S₂ e₁ e₂) uL).toTopologicalSpace 0).HasBasis
      (fun _ : I × J ↦ True)
      (fun p ↦ (LinearMap.ker (projSystemTensorMap S₁ S₂ e₁ e₂ p) : Set (V ⊗[K] W))) := by
    rw [UniformSpace.toTopologicalSpace_comap, nhds_induced, map_zero]
    refine ((S₁.tensor S₂).nhds_zero_hasBasis_ker_proj.comap
      (projSystemFromTensor S₁ S₂ e₁ e₂)).congr (fun _ ↦ Iff.rfl) fun p _ ↦ ?_
    ext x
    change (S₁.tensor S₂).proj p (projSystemFromTensor S₁ S₂ e₁ e₂ x) = 0 ↔
      projSystemTensorMap S₁ S₂ e₁ e₂ p x = 0
    rw [proj_projSystemFromTensor]
    rfl
  exact hb₁.eq_of_same_basis hb₂

/-- The explicit kernel uniformity `tensorKernelUniformSpace S₁ S₂ e₁ e₂` equals
`CompleteTensorProduct.algebraicTensorUniformSpace K V W`. -/
theorem tensorKernelUniformSpace_eq_comap [IsLinearlyCompact K V] [IsLinearlyCompact K W]
    [∀ i, FiniteDimensional K (S₁.obj i)] [∀ i, DiscreteTopology (S₁.obj i)]
    [∀ j, FiniteDimensional K (S₂.obj j)] [∀ j, DiscreteTopology (S₂.obj j)] :
    tensorKernelUniformSpace S₁ S₂ e₁ e₂ =
      CompleteTensorProduct.algebraicTensorUniformSpace K V W := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  rw [tensorKernelUniformSpace_eq_comap_projSystem S₁ S₂ e₁ e₂]
  let e := CompleteTensorProduct.projSystemEquiv S₁ S₂ e₁ e₂
  let uC : UniformSpace (CompleteTensorProduct K V W) := IsTopologicalAddGroup.rightUniformSpace _
  let uL : UniformSpace (S₁.tensor S₂).InvLim := IsTopologicalAddGroup.rightUniformSpace _
  have huC : @IsUniformAddGroup (CompleteTensorProduct K V W) uC _ :=
    @isUniformAddGroup_of_addCommGroup _ _ _ _
  have huL : @IsUniformAddGroup (S₁.tensor S₂).InvLim uL _ :=
    @isUniformAddGroup_of_addCommGroup _ _ _ _
  have hu_comap : @IsUniformAddGroup (CompleteTensorProduct K V W) (UniformSpace.comap e uL) _ :=
    @isUniformAddGroup_comap_addHom _ _ _ _ uL huL e.toLinearMap.toAddMonoidHom
  have he_comap : UniformSpace.comap e uL = uC := by
    refine IsUniformAddGroup.ext hu_comap huC ?_
    rw [UniformSpace.toTopologicalSpace_comap, nhds_induced, map_zero]
    have h0 : e.toHomeomorph 0 = 0 := map_zero e
    have hind := e.toHomeomorph.isInducing.nhds_eq_comap (0 : CompleteTensorProduct K V W)
    rw [h0] at hind
    exact hind.symm
  have hfun : (projSystemFromTensor S₁ S₂ e₁ e₂ : V ⊗[K] W → (S₁.tensor S₂).InvLim) =
      (e : CompleteTensorProduct K V W → (S₁.tensor S₂).InvLim) ∘
        CompleteTensorProduct.fromTensorProduct :=
    funext fun x ↦ (CompleteTensorProduct.projSystemEquiv_fromTensorProduct S₁ S₂ e₁ e₂ x).symm
  rw [hfun, UniformSpace.comap_comap, he_comap]
  rfl

end KernelTopology

end ProjSystemRealization

namespace CompleteTensorProduct

section Completion

variable {K : Type v} {V : Type u} {W : Type w}
  [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [AddCommGroup W] [Module K W] [TopologicalSpace W]

/-- Under `(CompleteTensorProduct.algebraicTensorUniformSpace K V W).toTopologicalSpace`, the
kernels `LinearMap.ker (TensorProduct.map U.1.mkQ U'.1.mkQ)` over open submodules `(U, U')` form
a neighborhood basis of `0` in `V ⊗[K] W`. -/
theorem nhds_zero_hasBasis_algebraicTensor :
    (@nhds (V ⊗[K] W) (algebraicTensorUniformSpace K V W).toTopologicalSpace 0).HasBasis
      (fun _ : OpenSubmodule K V × OpenSubmodule K W ↦ True)
      (fun p ↦ (LinearMap.ker (TensorProduct.map p.1.1.mkQ p.2.1.mkQ) : Set (V ⊗[K] W))) := by
  let S := tensorProjectiveSystem K V W
  have hdirV : IsDirected (OpenSubmodule K V)ᵒᵈ (· ≤ ·) :=
    ⟨fun U₁ U₂ ↦ ⟨OrderDual.toDual ⟨(OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1,
      (OrderDual.ofDual U₁).2.inter (OrderDual.ofDual U₂).2⟩,
      show (OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1 ≤ (OrderDual.ofDual U₁).1 from
        inf_le_left,
      show (OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1 ≤ (OrderDual.ofDual U₂).1 from
        inf_le_right⟩⟩
  have hdirW : IsDirected (OpenSubmodule K W)ᵒᵈ (· ≤ ·) :=
    ⟨fun U₁ U₂ ↦ ⟨OrderDual.toDual ⟨(OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1,
      (OrderDual.ofDual U₁).2.inter (OrderDual.ofDual U₂).2⟩,
      show (OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1 ≤ (OrderDual.ofDual U₁).1 from
        inf_le_left,
      show (OrderDual.ofDual U₁).1 ⊓ (OrderDual.ofDual U₂).1 ≤ (OrderDual.ofDual U₂).1 from
        inf_le_right⟩⟩
  have hdirVW : IsDirected ((OpenSubmodule K V)ᵒᵈ × (OpenSubmodule K W)ᵒᵈ) (· ≤ ·) :=
    isDirected_prod
  have hneV : Nonempty (OpenSubmodule K V)ᵒᵈ := ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
  have hneW : Nonempty (OpenSubmodule K W)ᵒᵈ := ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
  have hdiscS : ∀ p, DiscreteTopology (S.obj p) := fun _ ↦ ⟨rfl⟩
  have hS : (𝓝 (0 : CompleteTensorProduct K V W)).HasBasis
      (fun _ : OpenSubmodule K V × OpenSubmodule K W ↦ True)
      (fun p ↦ { z : CompleteTensorProduct K V W | proj p.1 p.2 z = 0 }) := by
    change (@nhds S.InvLim _ 0).HasBasis _ _
    exact S.nhds_zero_hasBasis_ker_proj.to_hasBasis
      (fun p _ ↦ ⟨(OrderDual.ofDual p.1, OrderDual.ofDual p.2), trivial, fun x hx ↦ hx⟩)
      (fun p _ ↦ ⟨(OrderDual.toDual p.1, OrderDual.toDual p.2), trivial, fun x hx ↦ hx⟩)
  have hnhds : @nhds (V ⊗[K] W) (algebraicTensorUniformSpace K V W).toTopologicalSpace 0 =
      Filter.comap (fromTensorProduct (K := K) (V := V) (W := W))
        (𝓝 (0 : CompleteTensorProduct K V W)) := by
    change @nhds (V ⊗[K] W)
      (UniformSpace.comap (fromTensorProduct (K := K) (V := V) (W := W)) _).toTopologicalSpace 0 = _
    rw [UniformSpace.toTopologicalSpace_comap, nhds_induced, map_zero]
  rw [hnhds]
  refine (hS.comap (fromTensorProduct (K := K) (V := V) (W := W))).congr (fun _ ↦ Iff.rfl)
    fun p _ ↦ Set.ext fun x ↦ ?_
  change proj p.1 p.2 (fromTensorProduct x) = 0 ↔
    TensorProduct.map p.1.1.mkQ p.2.1.mkQ x = 0
  rw [proj_fromTensorProduct]
  rfl

section CompletionEquiv

variable {I : Type w₁} {J : Type w₂} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
  [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
  [IsLinearlyCompact K V] [IsLinearlyCompact K W]
  (S₁ : ProjectiveSystem.{u₁, v, w₁} K I) (S₂ : ProjectiveSystem.{u₂, v, w₂} K J)
  [∀ i, FiniteDimensional K (S₁.obj i)] [∀ i, DiscreteTopology (S₁.obj i)]
  [∀ j, FiniteDimensional K (S₂.obj j)] [∀ j, DiscreteTopology (S₂.obj j)]
  (e₁ : V ≃L[K] S₁.InvLim) (e₂ : W ≃L[K] S₂.InvLim)

omit [IsLinearlyCompact K V] [IsLinearlyCompact K W] in
private lemma isUniformInducing_projSystemFromTensor :
    @IsUniformInducing (V ⊗[K] W) (S₁.tensor S₂).InvLim (tensorKernelUniformSpace S₁ S₂ e₁ e₂)
      (@IsTopologicalAddGroup.rightUniformSpace (S₁.tensor S₂).InvLim _ _
        (ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂).toIsTopologicalAddGroup)
      (projSystemFromTensor S₁ S₂ e₁ e₂) :=
  let _ : UniformSpace (V ⊗[K] W) := tensorKernelUniformSpace S₁ S₂ e₁ e₂
  let _ : UniformSpace (S₁.tensor S₂).InvLim :=
    @IsTopologicalAddGroup.rightUniformSpace (S₁.tensor S₂).InvLim _ _
      (ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂).toIsTopologicalAddGroup
  ⟨congrArg (fun u : UniformSpace (V ⊗[K] W) ↦ u.uniformity)
    (tensorKernelUniformSpace_eq_comap_projSystem S₁ S₂ e₁ e₂).symm⟩

/-- Equipping `V ⊗[K] W` with `tensorKernelUniformSpace S₁ S₂ e₁ e₂`, its uniform completion is
uniformly equivalent to `(S₁.tensor S₂).InvLim` via the continuous extension of
`projSystemFromTensor S₁ S₂ e₁ e₂`. -/
noncomputable def completionEquiv_projSystem :
    @UniformEquiv (@UniformSpace.Completion (V ⊗[K] W) (tensorKernelUniformSpace S₁ S₂ e₁ e₂))
      (S₁.tensor S₂).InvLim inferInstance
      (@IsTopologicalAddGroup.rightUniformSpace (S₁.tensor S₂).InvLim _ _
        (ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂).toIsTopologicalAddGroup) := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  let uL : UniformSpace (S₁.tensor S₂).InvLim := IsTopologicalAddGroup.rightUniformSpace _
  have hcompL : @CompleteSpace (S₁.tensor S₂).InvLim uL :=
    IsLinearlyCompact.completeSpace (K := K) (V := (S₁.tensor S₂).InvLim)
  let _ : UniformSpace (V ⊗[K] W) := tensorKernelUniformSpace S₁ S₂ e₁ e₂
  have huind := isUniformInducing_projSystemFromTensor S₁ S₂ e₁ e₂
  let extf : UniformSpace.Completion (V ⊗[K] W) → (S₁.tensor S₂).InvLim :=
    UniformSpace.Completion.extension (projSystemFromTensor S₁ S₂ e₁ e₂)
  have hext_ind : IsUniformInducing extf :=
    UniformSpace.Completion.isUniformInducing_extension huind
  have hdense_from : DenseRange (projSystemFromTensor S₁ S₂ e₁ e₂) := by
    have hfun : (projSystemFromTensor S₁ S₂ e₁ e₂ : V ⊗[K] W → (S₁.tensor S₂).InvLim) =
        (projSystemEquiv S₁ S₂ e₁ e₂ : CompleteTensorProduct K V W → (S₁.tensor S₂).InvLim) ∘
          fromTensorProduct :=
      funext fun x ↦ (projSystemEquiv_fromTensorProduct S₁ S₂ e₁ e₂ x).symm
    rw [hfun]
    exact (projSystemEquiv S₁ S₂ e₁ e₂).surjective.denseRange.comp denseRange_fromTensorProduct
      (projSystemEquiv S₁ S₂ e₁ e₂).continuous
  have hext_surj : Function.Surjective extf := by
    have hdense : DenseRange extf := hdense_from.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : UniformSpace.Completion (V ⊗[K] W)),
        UniformSpace.Completion.extension_coe huind.uniformContinuous x⟩)
    rw [← Set.range_eq_univ, ← hdense.closure_range, hext_ind.isComplete_range.isClosed.closure_eq]
  let eqv := Equiv.ofBijective extf ⟨hext_ind.injective, hext_surj⟩
  refine
    { toEquiv := eqv
      uniformContinuous_toFun := hext_ind.uniformContinuous
      uniformContinuous_invFun := ?_ }
  rw [hext_ind.uniformContinuous_iff,
    show extf ∘ eqv.invFun = id from funext eqv.apply_symm_apply]
  exact uniformContinuous_id

@[simp]
theorem completionEquiv_projSystem_coe (x : V ⊗[K] W) :
    completionEquiv_projSystem S₁ S₂ e₁ e₂
        (@UniformSpace.Completion.coe' (V ⊗[K] W) (tensorKernelUniformSpace S₁ S₂ e₁ e₂) x) =
      projSystemFromTensor S₁ S₂ e₁ e₂ x := by
  have hlcT : IsLinearlyCompact K (S₁.tensor S₂).InvLim :=
    ProjectiveSystem.isLinearlyCompact_tensor_invLim S₁ S₂
  let uL : UniformSpace (S₁.tensor S₂).InvLim := IsTopologicalAddGroup.rightUniformSpace _
  have hcompL : @CompleteSpace (S₁.tensor S₂).InvLim uL :=
    IsLinearlyCompact.completeSpace (K := K) (V := (S₁.tensor S₂).InvLim)
  let _ : UniformSpace (V ⊗[K] W) := tensorKernelUniformSpace S₁ S₂ e₁ e₂
  exact UniformSpace.Completion.extension_coe
    (isUniformInducing_projSystemFromTensor S₁ S₂ e₁ e₂).uniformContinuous x

end CompletionEquiv

end Completion

end CompleteTensorProduct

/-! ### Additivity of `CompleteTensorProduct.map` and Naturality of `rid` / `lid` -/

namespace CompleteTensorProduct

section Additivity

variable {K : Type v} {V₁ V₂ W₁ W₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [TopologicalSpace V₁] [IsLinearlyCompact K V₁]
  [AddCommGroup V₂] [Module K V₂] [TopologicalSpace V₂] [IsLinearlyCompact K V₂]
  [AddCommGroup W₁] [Module K W₁] [TopologicalSpace W₁] [IsLinearlyCompact K W₁]
  [AddCommGroup W₂] [Module K W₂] [TopologicalSpace W₂] [IsLinearlyCompact K W₂]

private lemma ext_tmk {V W Z : Type*}
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] [IsLinearlyCompact K Z]
    {f g : CompleteTensorProduct K V W →L[K] Z}
    (h : ∀ v w, f (tmk v w) = g (tmk v w)) : f = g :=
  (lift_unique (tmk.compLeft f) f rfl).trans
    (lift_unique (tmk.compLeft f) g (ContinuousBilinearMap.ext fun v w ↦ (h v w).symm)).symm

@[simp]
theorem map_zero_left (g : W₁ →L[K] W₂) : map (0 : V₁ →L[K] V₂) g = 0 :=
  ext_tmk fun v w ↦ by rw [map_tmk, zero_apply, zero_apply, tmk.map_zero_left]

@[simp]
theorem map_zero_right (f : V₁ →L[K] V₂) : map f (0 : W₁ →L[K] W₂) = 0 :=
  ext_tmk fun v w ↦ by rw [map_tmk, zero_apply, zero_apply, tmk.map_zero_right]

theorem map_add_left (f₁ f₂ : V₁ →L[K] V₂) (g : W₁ →L[K] W₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  ext_tmk fun v w ↦ by rw [map_tmk, add_apply, add_apply, tmk.map_add_left, map_tmk, map_tmk]

theorem map_add_right (f : V₁ →L[K] V₂) (g₁ g₂ : W₁ →L[K] W₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  ext_tmk fun v w ↦ by rw [map_tmk, add_apply, add_apply, tmk.map_add_right, map_tmk, map_tmk]

theorem map_smul_left [ContinuousConstSMul K V₂]
    [ContinuousConstSMul K (CompleteTensorProduct K V₂ W₂)]
    (c : K) (f : V₁ →L[K] V₂) (g : W₁ →L[K] W₂) :
    map (c • f) g = c • map f g :=
  ext_tmk fun v w ↦ by rw [map_tmk, smul_apply, smul_apply, tmk.map_smul_left, map_tmk]

theorem map_smul_right [ContinuousConstSMul K W₂]
    [ContinuousConstSMul K (CompleteTensorProduct K V₂ W₂)]
    (c : K) (f : V₁ →L[K] V₂) (g : W₁ →L[K] W₂) :
    map f (c • g) = c • map f g :=
  ext_tmk fun v w ↦ by rw [map_tmk, smul_apply, smul_apply, tmk.map_smul_right, map_tmk]

end Additivity

section Naturality

variable {K : Type v} [Field K] [TopologicalSpace K] [DiscreteTopology K]

local instance instIsLinearlyCompactSelf : IsLinearlyCompact K K :=
  isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance

/-- Naturality of the right unit isomorphism `CompleteTensorProduct.rid`. -/
theorem rid_natural {V V' : Type*}
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup V'] [Module K V'] [TopologicalSpace V'] [IsLinearlyCompact K V']
    (f : V →L[K] V') :
    (rid V').toContinuousLinearMap.comp (map f (ContinuousLinearMap.id K K)) =
      f.comp (rid V).toContinuousLinearMap :=
  ext_tmk fun v c ↦ by
    change rid V' (map f (ContinuousLinearMap.id K K) (tmk v c)) = f (rid V (tmk v c))
    rw [map_tmk, ContinuousLinearMap.id_apply, rid_tmk, rid_tmk, map_smul]

theorem rid_natural_apply {V V' : Type*}
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    [AddCommGroup V'] [Module K V'] [TopologicalSpace V'] [IsLinearlyCompact K V']
    (f : V →L[K] V') (x : CompleteTensorProduct K V K) :
    rid V' (map f (ContinuousLinearMap.id K K) x) = f (rid V x) :=
  DFunLike.congr_fun (rid_natural f) x

/-- Naturality of the left unit isomorphism `CompleteTensorProduct.lid`. -/
theorem lid_natural {W W' : Type*}
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup W'] [Module K W'] [TopologicalSpace W'] [IsLinearlyCompact K W']
    (g : W →L[K] W') :
    (lid W').toContinuousLinearMap.comp (map (ContinuousLinearMap.id K K) g) =
      g.comp (lid W).toContinuousLinearMap :=
  ext_tmk fun c w ↦ by
    change lid W' (map (ContinuousLinearMap.id K K) g (tmk c w)) = g (lid W (tmk c w))
    rw [map_tmk, ContinuousLinearMap.id_apply, lid_tmk, lid_tmk, map_smul]

theorem lid_natural_apply {W W' : Type*}
    [AddCommGroup W] [Module K W] [TopologicalSpace W] [IsLinearlyCompact K W]
    [AddCommGroup W'] [Module K W'] [TopologicalSpace W'] [IsLinearlyCompact K W']
    (g : W →L[K] W') (x : CompleteTensorProduct K K W) :
    lid W' (map (ContinuousLinearMap.id K K) g x) = g (lid W x) :=
  DFunLike.congr_fun (lid_natural g) x

end Naturality

end CompleteTensorProduct

end Papers.arxiv_1809_02144
