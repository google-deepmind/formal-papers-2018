module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Amir Yehudayoff, "An
   isoperimetric inequality for Hamming balls and local expansion in hypercubes",
   arXiv:1807.00626 (v3), https://arxiv.org/abs/1807.00626 (DOI: https://doi.org/10.37236/9860).
   Original paper copyright (c) 2018-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SetFamily.Shadow

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Hypercubes, Hamming Ball Graphs, Shadows, and Normalized Matching

Foundational definitions and preliminary lemmas for our formalization of Zilin Jiang and Amir
Yehudayoff, *An isoperimetric inequality for Hamming balls and local expansion in hypercubes*
(`arXiv:1807.00626v3`, `iso_ball.tex`).

This module builds the subset hypercube graph $Q_n$ on `Finset (Fin n)`, the induced Hamming ball
graph $B_n(r)$ on `Finset.powersetCardLe r Finset.univ`, the lower and upper shadows
$\partial^-_n \mathcal{A}$ and $\partial^+_n \mathcal{A}$ in $Q_n$ for arbitrary families
$\mathcal{A} \subseteq \mathcal{P}([n])$, their agreement with `Finset.shadow` and
`Finset.upShadow` on uniform families $\mathcal{A} \subseteq \mathcal{S}_n(r)$, boundary
decomposition bridges for $B_n(R)$ and $Q_n$, and the normalized matching property of hypercubes.

## Main declarations

* `Papers.arxiv_1807_00626.subsetHypercubeGraph`: the $n$-dimensional hypercube graph $Q_n$ on
  `Finset (Fin n)` with symmetric-difference adjacency `#(X ∆ Y) = 1`, together with
  `subsetHypercubeGraph_def`, `subsetHypercubeGraph_adj`, `subsetHypercubeGraph_adj_iff`,
  `subsetHypercubeGraphIsoHypercubeGraph`, `complIsoSubsetHypercubeGraph`,
  `permIsoSubsetHypercubeGraph`, and `ncard_extBoundarySet_subsetHypercubeGraph_compls`.
* `Papers.arxiv_1807_00626.hammingBallGraph`: the $n$-dimensional Hamming ball graph $B_n(r)$ of
  radius `r`, induced on `Finset.powersetCardLe r Finset.univ`, together with
  `hammingBallGraph_def`, `hammingBallGraph_adj`, `hammingBallGraphTopIsoSubsetHypercubeGraph`,
  `val_image_extBoundarySet_hammingBallGraph`, `ncard_extBoundarySet_hammingBallGraph_eq`,
  `ncard_extBoundarySet_hammingBallGraph_eq_sum`, `extBoundarySet_hammingBallGraph_sdiff_subset`,
  `ncard_extBoundarySet_hammingBallGraph_sdiff_le`, and `card_eq_of_sdiff_filter_boundary`.
* `Papers.arxiv_1807_00626.cubeLowerShadow`, `Papers.arxiv_1807_00626.cubeUpperShadow`: lower and
  upper shadows in $Q_n$, with `cubeLowerShadow_def`, `cubeUpperShadow_def`,
  `mem_cubeLowerShadow_iff`, `mem_cubeUpperShadow_iff`, `mem_cubeLowerShadow`,
  `mem_cubeUpperShadow`, `cubeLowerShadow_zero`, `cubeLowerShadow_eq_inter_powersetCard`,
  `cubeUpperShadow_eq_inter_powersetCard`, `cubeLowerShadow_eq_shadow`,
  `cubeUpperShadow_eq_upShadow`, `disjoint_cubeLowerShadow_cubeUpperShadow`,
  `extBoundarySet_subsetHypercubeGraph_eq_union_shadows`,
  `ncard_extBoundarySet_subsetHypercubeGraph_eq_add`,
  `card_cubeLowerShadow_sdiff_le_ncard_extBoundarySet_inter`,
  `card_cubeUpperShadow_sdiff_le_ncard_extBoundarySet_inter`,
  `card_cubeLowerShadow_sub_le_ncard_extBoundarySet_inter`, and
  `card_cubeUpperShadow_sub_le_ncard_extBoundarySet_inter`.
* `Papers.arxiv_1807_00626.card_cubeLowerShadow_mul_ge`,
  `Papers.arxiv_1807_00626.card_cubeUpperShadow_mul_ge`,
  `Papers.arxiv_1807_00626.normalized_matching_hypercube`: multiplicative and real-normalized
  matching inequalities for uniform families in $Q_n$ (for all `r, s : ℕ`, covering the `r = 0`
  and `s = 0` boundary cases used in Section 2).

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Section 1 (Hamming balls $B_n(r)$ and hypercube $Q_n = B_n(n)$):
  `subsetHypercubeGraph`, `subsetHypercubeGraphIsoHypercubeGraph`,
  `complIsoSubsetHypercubeGraph`, `permIsoSubsetHypercubeGraph`,
  `ncard_extBoundarySet_subsetHypercubeGraph_compls`, `hammingBallGraph`,
  `hammingBallGraphTopIsoSubsetHypercubeGraph`, `val_image_extBoundarySet_hammingBallGraph`,
  `ncard_extBoundarySet_hammingBallGraph_eq`, `ncard_extBoundarySet_hammingBallGraph_eq_sum`,
  `extBoundarySet_hammingBallGraph_sdiff_subset`, `ncard_extBoundarySet_hammingBallGraph_sdiff_le`,
  `card_eq_of_sdiff_filter_boundary`.
- Section 1 (Lower and upper shadows $\partial^-_n \mathcal{A}$ and $\partial^+_n \mathcal{A}$):
  `cubeLowerShadow`, `cubeUpperShadow`, `cubeLowerShadow_eq_shadow`, `cubeUpperShadow_eq_upShadow`,
  `extBoundarySet_subsetHypercubeGraph_eq_union_shadows`,
  `ncard_extBoundarySet_subsetHypercubeGraph_eq_add`,
  `card_cubeLowerShadow_sdiff_le_ncard_extBoundarySet_inter`,
  `card_cubeUpperShadow_sdiff_le_ncard_extBoundarySet_inter`,
  `card_cubeLowerShadow_sub_le_ncard_extBoundarySet_inter`,
  `card_cubeUpperShadow_sub_le_ncard_extBoundarySet_inter`.
- Proposition 3 (Normalized matching property, lines 132–141, generalized to all `r, s : ℕ`
  without unused positivity assumptions): `card_cubeLowerShadow_mul_ge`,
  `card_cubeUpperShadow_mul_ge`, `normalized_matching_hypercube`.
-/

public section

namespace Papers.arxiv_1807_00626

open Finset SimpleGraph
open scoped FinsetFamily symmDiff

/-! ### 1. Subset hypercube graph and symmetries -/

section SubsetHypercube

/-- The $n$-dimensional hypercube graph $Q_n$ on subsets of `Fin n`, where two subsets are
adjacent if and only if their symmetric difference has cardinality `1`. -/
@[expose] def subsetHypercubeGraph (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj X Y := #(X ∆ Y) = 1
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional expansion of `subsetHypercubeGraph`. -/
theorem subsetHypercubeGraph_def (n : ℕ) :
    subsetHypercubeGraph n =
      { Adj := fun X Y ↦ #(X ∆ Y) = 1
        symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

/-- Adjacency characterization of `subsetHypercubeGraph`. -/
@[simp, grind =]
theorem subsetHypercubeGraph_adj {n : ℕ} {X Y : Finset (Fin n)} :
    (subsetHypercubeGraph n).Adj X Y ↔ #(X ∆ Y) = 1 := Iff.rfl

/-- Two subsets of `Fin n` are adjacent in `subsetHypercubeGraph n` if and only if one is
obtained from the other by inserting one missing element or erasing one present element. -/
theorem subsetHypercubeGraph_adj_iff {n : ℕ} {X Y : Finset (Fin n)} :
    (subsetHypercubeGraph n).Adj X Y ↔
      (∃ x ∉ X, insert x X = Y) ∨ (∃ x ∈ X, X.erase x = Y) := by
  rw [subsetHypercubeGraph_adj, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hxmem : x ∈ X ∆ Y := hx ▸ Finset.mem_singleton_self x
    rw [Finset.mem_symmDiff] at hxmem
    rcases hxmem with ⟨hxX, hxY⟩ | ⟨hxY, hxX⟩
    · refine Or.inr ⟨x, hxX, Finset.ext fun z ↦ ?_⟩
      have hz : z ∈ X ∆ Y ↔ z = x := by rw [hx, Finset.mem_singleton]
      rw [Finset.mem_symmDiff] at hz
      rw [Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxY]
      · simp only [hzx, iff_false] at hz
        simp only [ne_eq, hzx, not_false_eq_true, true_and]
        tauto
    · refine Or.inl ⟨x, hxX, Finset.ext fun z ↦ ?_⟩
      have hz : z ∈ X ∆ Y ↔ z = x := by rw [hx, Finset.mem_singleton]
      rw [Finset.mem_symmDiff] at hz
      rw [Finset.mem_insert]
      by_cases hzx : z = x
      · subst hzx; simp [hxY]
      · simp only [hzx, iff_false] at hz
        simp only [hzx, false_or]
        tauto
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨x, Finset.ext fun z ↦ ?_⟩
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hx]
      · simp [hzx]
    · refine ⟨x, Finset.ext fun z ↦ ?_⟩
      simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hx]
      · simp [hzx]

/-- Canonical graph isomorphism `subsetHypercubeGraph n ≃g hypercubeGraph n` sending each
subset `X : Finset (Fin n)` to its indicator bitstring. -/
@[expose] def subsetHypercubeGraphIsoHypercubeGraph (n : ℕ) :
    subsetHypercubeGraph n ≃g hypercubeGraph n where
  toFun X i := decide (i ∈ X)
  invFun v := Finset.univ.filter fun i ↦ v i = true
  left_inv X := by ext i; simp
  right_inv v := by funext i; simp
  map_rel_iff' {X Y} := by
    rw [hypercubeGraph_adj_iff_existsUnique, subsetHypercubeGraph_adj, Finset.card_eq_one]
    have hiff : ∀ i : Fin n, decide (i ∈ X) ≠ decide (i ∈ Y) ↔ i ∈ X ∆ Y := fun i ↦ by
      simp only [ne_eq, decide_eq_decide, Finset.mem_symmDiff]
      tauto
    constructor
    · rintro ⟨i, hi, huniq⟩
      refine ⟨i, Finset.ext fun j ↦ ?_⟩
      rw [Finset.mem_singleton]
      exact ⟨fun hj ↦ huniq j ((hiff j).mpr hj), fun hj ↦ hj ▸ (hiff i).mp hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, (hiff i).mpr (hi ▸ Finset.mem_singleton_self i), fun j hj ↦ ?_⟩
      have hj' : j ∈ ({i} : Finset (Fin n)) := hi ▸ (hiff j).mp hj
      exact Finset.mem_singleton.mp hj'

/-- Forward evaluation of `subsetHypercubeGraphIsoHypercubeGraph`. -/
@[simp, grind =]
theorem subsetHypercubeGraphIsoHypercubeGraph_apply (n : ℕ) (X : Finset (Fin n)) :
    subsetHypercubeGraphIsoHypercubeGraph n X = fun i ↦ decide (i ∈ X) := rfl

/-- Inverse evaluation of `subsetHypercubeGraphIsoHypercubeGraph`. -/
@[simp, grind =]
theorem subsetHypercubeGraphIsoHypercubeGraph_symm_apply (n : ℕ) (v : Fin n → Bool) :
    (subsetHypercubeGraphIsoHypercubeGraph n).symm v = Finset.univ.filter fun i ↦ v i = true := rfl

/-- Set-complement automorphism `X ↦ Xᶜ` of `subsetHypercubeGraph n`. -/
@[expose] def complIsoSubsetHypercubeGraph (n : ℕ) :
    subsetHypercubeGraph n ≃g subsetHypercubeGraph n where
  toFun X := Xᶜ
  invFun X := Xᶜ
  left_inv := compl_compl
  right_inv := compl_compl
  map_rel_iff' {X Y} := by
    change #(Xᶜ ∆ Yᶜ) = 1 ↔ #(X ∆ Y) = 1
    have hcompl : Xᶜ ∆ Yᶜ = X ∆ Y := by
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_compl]
      tauto
    rw [hcompl]

/-- Forward evaluation of `complIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem complIsoSubsetHypercubeGraph_apply (n : ℕ) (X : Finset (Fin n)) :
    complIsoSubsetHypercubeGraph n X = Xᶜ := rfl

/-- Inverse evaluation of `complIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem complIsoSubsetHypercubeGraph_symm_apply (n : ℕ) (X : Finset (Fin n)) :
    (complIsoSubsetHypercubeGraph n).symm X = Xᶜ := rfl

/-- Coordinate-permutation automorphism `X ↦ X.map σ.toEmbedding` of
`subsetHypercubeGraph n`. -/
@[expose] def permIsoSubsetHypercubeGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    subsetHypercubeGraph n ≃g subsetHypercubeGraph n where
  toFun X := X.map σ.toEmbedding
  invFun X := X.map σ.symm.toEmbedding
  left_inv X := by ext i; simp
  right_inv X := by ext i; simp
  map_rel_iff' {X Y} := by
    change #((X.map σ.toEmbedding) ∆ (Y.map σ.toEmbedding)) = 1 ↔ #(X ∆ Y) = 1
    rw [Finset.map_eq_image, Finset.map_eq_image, Equiv.coe_toEmbedding,
      ← Finset.image_symmDiff _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]

/-- Forward evaluation of `permIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem permIsoSubsetHypercubeGraph_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Finset (Fin n)) :
    permIsoSubsetHypercubeGraph σ X = X.map σ.toEmbedding := rfl

/-- Inverse evaluation of `permIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem permIsoSubsetHypercubeGraph_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Finset (Fin n)) :
    (permIsoSubsetHypercubeGraph σ).symm X = X.map σ.symm.toEmbedding := rfl

/-- Elementwise complementation preserves the cardinality of the vertex boundary in
`subsetHypercubeGraph n`. -/
theorem ncard_extBoundarySet_subsetHypercubeGraph_compls {n : ℕ}
    (𝒜 : Finset (Finset (Fin n))) :
    ((subsetHypercubeGraph n).extBoundarySet (𝒜ᶜˢ : Set (Finset (Fin n)))).ncard =
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard := by
  have himg : (complIsoSubsetHypercubeGraph n) '' (𝒜 : Set (Finset (Fin n))) =
      (𝒜ᶜˢ : Set (Finset (Fin n))) := by
    ext X
    simp
  rw [← himg, Iso.extBoundarySet_image,
    Set.ncard_image_of_injective _ (complIsoSubsetHypercubeGraph n).injective]

end SubsetHypercube

/-! ### 2. Hamming ball graph and vertex-boundary bridges -/

section HammingBall

/-- The $n$-dimensional Hamming ball graph $B_n(r)$ of radius `r`, defined as the subgraph of
`subsetHypercubeGraph n` induced on `Finset.powersetCardLe r Finset.univ`. -/
@[expose] def hammingBallGraph (n r : ℕ) :
    SimpleGraph {X : Finset (Fin n) // X ∈ Finset.powersetCardLe r Finset.univ} :=
  (subsetHypercubeGraph n).induce
    (Finset.powersetCardLe r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))

/-- Definitional expansion of `hammingBallGraph`. -/
theorem hammingBallGraph_def (n r : ℕ) :
    hammingBallGraph n r =
      (subsetHypercubeGraph n).induce
        (Finset.powersetCardLe r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := rfl

/-- Adjacency characterization of `hammingBallGraph`. -/
@[simp, grind =]
theorem hammingBallGraph_adj {n r : ℕ}
    {X Y : {X : Finset (Fin n) // X ∈ Finset.powersetCardLe r Finset.univ}} :
    (hammingBallGraph n r).Adj X Y ↔ #(X.1 ∆ Y.1) = 1 := Iff.rfl

/-- Canonical isomorphism `hammingBallGraph n n ≃g subsetHypercubeGraph n` identifying the
full-radius Hamming ball $B_n(n)$ with the hypercube $Q_n$. -/
@[expose] def hammingBallGraphTopIsoSubsetHypercubeGraph (n : ℕ) :
    hammingBallGraph n n ≃g subsetHypercubeGraph n where
  toFun X := X.1
  invFun X := ⟨X, Finset.mem_powersetCardLe.mpr
    ⟨Finset.subset_univ X, by simpa using X.card_le_univ⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := by intro X Y; rfl

/-- Forward evaluation of `hammingBallGraphTopIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem hammingBallGraphTopIsoSubsetHypercubeGraph_apply (n : ℕ)
    (X : {X : Finset (Fin n) // X ∈ Finset.powersetCardLe n Finset.univ}) :
    hammingBallGraphTopIsoSubsetHypercubeGraph n X = X.1 := rfl

/-- Inverse evaluation of `hammingBallGraphTopIsoSubsetHypercubeGraph`. -/
@[simp, grind =]
theorem hammingBallGraphTopIsoSubsetHypercubeGraph_symm_apply (n : ℕ) (X : Finset (Fin n)) :
    ((hammingBallGraphTopIsoSubsetHypercubeGraph n).symm X).1 = X := rfl

/-- For `𝒜 ⊆ powersetCardLe R univ`, the vertex boundary of `𝒜` in `hammingBallGraph n R`
projects onto `(subsetHypercubeGraph n).extBoundarySet ↑𝒜 ∩ ↑(powersetCardLe R univ)`. -/
theorem val_image_extBoundarySet_hammingBallGraph {n R : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    Subtype.val '' (hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n)))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (Finset.powersetCardLe R (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
  ext Y
  simp only [Set.mem_image, mem_extBoundarySet_iff, Set.mem_preimage, Finset.mem_coe,
    hammingBallGraph_adj, Set.mem_inter_iff, subsetHypercubeGraph_adj, Subtype.exists]
  constructor
  · rintro ⟨Z, hZ, ⟨⟨W, hW, hWA, hWZ⟩, hZnot⟩, rfl⟩
    exact ⟨⟨⟨W, hWA, hWZ⟩, hZnot⟩, hZ⟩
  · rintro ⟨⟨⟨W, hWA, hWY⟩, hYnot⟩, hY⟩
    exact ⟨Y, hY, ⟨⟨W, h𝒜 hWA, hWA, hWY⟩, hYnot⟩, rfl⟩

/-- For `𝒜 ⊆ powersetCardLe R univ`, the vertex boundary cardinality in `hammingBallGraph n R`
equals the cardinality of `(subsetHypercubeGraph n).extBoundarySet ↑𝒜 ∩ ↑(powersetCardLe R univ)`.
-/
theorem ncard_extBoundarySet_hammingBallGraph_eq {n R : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard =
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (Finset.powersetCardLe R (Finset.univ : Finset (Fin n)) :
          Set (Finset (Fin n)))).ncard := by
  rw [← val_image_extBoundarySet_hammingBallGraph h𝒜,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Layer-by-layer decomposition of the vertex boundary cardinality in `hammingBallGraph n R` for
`𝒜 ⊆ powersetCardLe R univ`. -/
theorem ncard_extBoundarySet_hammingBallGraph_eq_sum {n R : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard =
      ∑ r ∈ Finset.range (R + 1),
        ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
            Set (Finset (Fin n)))).ncard := by
  classical
  rw [ncard_extBoundarySet_hammingBallGraph_eq h𝒜]
  let B : ℕ → Finset (Finset (Fin n)) := fun r ↦
    (Finset.powersetCard r Finset.univ).filter fun Y ↦
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))
  have hB_eq : ∀ r, (B r : Set (Finset (Fin n))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (Finset.powersetCard r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := fun r ↦ by
    ext Y
    simp only [B, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
    exact and_comm
  have hle_eq : ((Finset.range (R + 1)).biUnion B : Set (Finset (Fin n))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (Finset.powersetCardLe R (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
    ext Y
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range, Set.mem_iUnion,
      exists_prop, hB_eq, Set.mem_inter_iff, Finset.powersetCardLe_eq_biUnion]
    exact ⟨fun ⟨r, hr, hYv, hYr⟩ ↦ ⟨hYv, r, hr, hYr⟩, fun ⟨hYv, r, hr, hYr⟩ ↦ ⟨r, hr, hYv, hYr⟩⟩
  have hdisj : (Finset.range (R + 1) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun Y hi hj ↦ ?_
    simp only [B, Finset.mem_filter, Finset.mem_powersetCard] at hi hj
    exact hij (hi.1.2.symm.trans hj.1.2)
  rw [← hle_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Set.ncard_coe_finset, hB_eq r]

/-- Complement-interior boundary inclusion in `hammingBallGraph n R`: if `𝒜'` consists of the
elements of `powersetCardLe R univ \ 𝒜` outside the $Q_n$-boundary of `𝒜`, then the
$B_n(R)$-boundary of `𝒜'` is contained in the $B_n(R)$-boundary of `𝒜`. -/
theorem extBoundarySet_hammingBallGraph_sdiff_subset {n R : ℕ} {𝒜 𝒜' : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (h𝒜' : ∀ X, X ∈ 𝒜' ↔ X ∈ Finset.powersetCardLe R Finset.univ ∧ X ∉ 𝒜 ∧
      X ∉ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))) :
    (hammingBallGraph n R).extBoundarySet (Subtype.val ⁻¹' (𝒜' : Set (Finset (Fin n)))) ⊆
      (hammingBallGraph n R).extBoundarySet (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n)))) := by
  intro v hv
  rw [mem_extBoundarySet_iff] at hv ⊢
  rcases hv with ⟨⟨u, hu, huv⟩, hv_not⟩
  simp only [Set.mem_preimage, Finset.mem_coe] at hu hv_not ⊢
  have hu' := (h𝒜' u.1).mp hu
  have hv_notA : v.1 ∉ 𝒜 := by
    intro hvA
    apply hu'.2.2
    rw [mem_extBoundarySet_iff]
    exact ⟨⟨v.1, hvA, huv.symm⟩, hu'.2.1⟩
  have hv_bd : v.1 ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) := by
    by_contra hv_not_bd
    exact hv_not ((h𝒜' v.1).mpr ⟨v.2, hv_notA, hv_not_bd⟩)
  rw [mem_extBoundarySet_iff] at hv_bd
  rcases hv_bd with ⟨⟨W, hWA, hWv⟩, _⟩
  exact ⟨⟨⟨W, h𝒜 hWA⟩, hWA, hammingBallGraph_adj.mpr (subsetHypercubeGraph_adj.mp hWv)⟩, hv_notA⟩

/-- Cardinality inequality corresponding to `extBoundarySet_hammingBallGraph_sdiff_subset`. -/
theorem ncard_extBoundarySet_hammingBallGraph_sdiff_le {n R : ℕ}
    {𝒜 𝒜' : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (h𝒜' : ∀ X, X ∈ 𝒜' ↔ X ∈ Finset.powersetCardLe R Finset.univ ∧ X ∉ 𝒜 ∧
      X ∉ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))) :
    ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜' : Set (Finset (Fin n))))).ncard ≤
      ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard :=
  Set.ncard_le_ncard (extBoundarySet_hammingBallGraph_sdiff_subset h𝒜 h𝒜') (Set.toFinite _)

/-- Exact cardinality of the complement interior `𝒜'` obtained by removing `𝒜` and its
vertex boundary from `powersetCardLe R univ`. -/
theorem card_eq_of_sdiff_filter_boundary {n R : ℕ} {𝒜 𝒜' : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (h𝒜' : ∀ X, X ∈ 𝒜' ↔ X ∈ Finset.powersetCardLe R Finset.univ ∧ X ∉ 𝒜 ∧
      X ∉ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))) :
    #𝒜' = #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) - #𝒜 -
      ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard := by
  classical
  let B : Finset (Finset (Fin n)) :=
    (Finset.powersetCardLe R Finset.univ).filter fun X ↦
      X ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))
  have hB_eq : (B : Set (Finset (Fin n))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (Finset.powersetCardLe R (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
    ext X
    simp only [B, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff]
    exact and_comm
  have hB_ncard : #B = ((hammingBallGraph n R).extBoundarySet
      (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard := by
    rw [ncard_extBoundarySet_hammingBallGraph_eq h𝒜, ← hB_eq, Set.ncard_coe_finset]
  have hpart : 𝒜' ∪ 𝒜 ∪ B = Finset.powersetCardLe R Finset.univ := by
    ext X
    simp only [Finset.mem_union, h𝒜', B, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h)
      · exact h.1
      · exact h𝒜 h
      · exact h.1
    · intro hX
      by_cases hXA : X ∈ 𝒜
      · exact Or.inl (Or.inr hXA)
      · by_cases hXB : X ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))
        · exact Or.inr ⟨hX, hXB⟩
        · exact Or.inl (Or.inl ⟨hX, hXA, hXB⟩)
  have hd1 : Disjoint 𝒜' 𝒜 :=
    Finset.disjoint_left.mpr fun X hX1 hX2 ↦ ((h𝒜' X).mp hX1).2.1 hX2
  have hd2 : Disjoint (𝒜' ∪ 𝒜) B := Finset.disjoint_left.mpr fun X hX1 hX2 ↦ by
    simp only [Finset.mem_union, h𝒜', B, Finset.mem_filter] at hX1 hX2
    rcases hX1 with h | h
    · exact h.2.2 hX2.2
    · exact hX2.2.2 h
  have hcard : #𝒜' + #𝒜 + #B = #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart]
  omega

end HammingBall

/-! ### 3. Lower and upper shadows in the hypercube -/

section CubeShadows

/-- The lower shadow $\partial^-_n \mathcal{A}$ of a family `𝒜` at level `r` in
`subsetHypercubeGraph n`, consisting of all `Y` in the vertex boundary of `𝒜`
with `#Y + 1 = r`. -/
noncomputable def cubeLowerShadow (n r : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun Y ↦
    Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
      #Y + 1 = r

/-- The upper shadow $\partial^+_n \mathcal{A}$ of a family `𝒜` at level `r` in
`subsetHypercubeGraph n`, consisting of all `Y` in the vertex boundary of `𝒜`
with `#Y = r + 1`. -/
noncomputable def cubeUpperShadow (n r : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun Y ↦
    Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
      #Y = r + 1

/-- Definitional expansion of `cubeLowerShadow`. -/
theorem cubeLowerShadow_def (n r : ℕ) (𝒜 : Finset (Finset (Fin n)))
    [DecidablePred fun Y : Finset (Fin n) ↦
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y + 1 = r] :
    cubeLowerShadow n r 𝒜 = Finset.univ.filter fun Y ↦
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y + 1 = r := by
  classical
  ext Y
  simp [cubeLowerShadow]

/-- Definitional expansion of `cubeUpperShadow`. -/
theorem cubeUpperShadow_def (n r : ℕ) (𝒜 : Finset (Finset (Fin n)))
    [DecidablePred fun Y : Finset (Fin n) ↦
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y = r + 1] :
    cubeUpperShadow n r 𝒜 = Finset.univ.filter fun Y ↦
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y = r + 1 := by
  classical
  ext Y
  simp [cubeUpperShadow]

/-- Vertex-boundary membership characterization for `cubeLowerShadow`. -/
theorem mem_cubeLowerShadow_iff {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} {Y : Finset (Fin n)} :
    Y ∈ cubeLowerShadow n r 𝒜 ↔
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y + 1 = r := by
  classical
  simp [cubeLowerShadow]

/-- Vertex-boundary membership characterization for `cubeUpperShadow`. -/
theorem mem_cubeUpperShadow_iff {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} {Y : Finset (Fin n)} :
    Y ∈ cubeUpperShadow n r 𝒜 ↔
      Y ∈ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∧
        #Y = r + 1 := by
  classical
  simp [cubeUpperShadow]

/-- Simp-normal membership characterization for `cubeLowerShadow`. -/
@[simp, grind =]
theorem mem_cubeLowerShadow {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} {Y : Finset (Fin n)} :
    Y ∈ cubeLowerShadow n r 𝒜 ↔ (∃ X ∈ 𝒜, #(X ∆ Y) = 1) ∧ Y ∉ 𝒜 ∧ #Y + 1 = r := by
  simp [mem_cubeLowerShadow_iff, and_assoc]

/-- Simp-normal membership characterization for `cubeUpperShadow`. -/
@[simp, grind =]
theorem mem_cubeUpperShadow {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} {Y : Finset (Fin n)} :
    Y ∈ cubeUpperShadow n r 𝒜 ↔ (∃ X ∈ 𝒜, #(X ∆ Y) = 1) ∧ Y ∉ 𝒜 ∧ #Y = r + 1 := by
  simp [mem_cubeUpperShadow_iff, and_assoc]

/-- At level `r = 0`, `cubeLowerShadow n 0 𝒜` is empty. -/
@[simp]
theorem cubeLowerShadow_zero (n : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    cubeLowerShadow n 0 𝒜 = ∅ := by
  ext Y
  simp

/-- For `1 ≤ r`, `cubeLowerShadow n r 𝒜` coincides with the intersection of the $Q_n$-boundary
of `𝒜` and the `(r - 1)`-layer `powersetCard (r - 1) univ`. -/
theorem cubeLowerShadow_eq_inter_powersetCard {n r : ℕ} (hr : 1 ≤ r)
    (𝒜 : Finset (Finset (Fin n))) :
    (cubeLowerShadow n r 𝒜 : Set (Finset (Fin n))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard (r - 1) (univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
  ext Y
  simp only [mem_coe, mem_cubeLowerShadow_iff, Set.mem_inter_iff, mem_powersetCard_univ]
  exact and_congr_right fun _ ↦ by omega

/-- `cubeUpperShadow n r 𝒜` coincides with the intersection of the $Q_n$-boundary of `𝒜` and
the `(r + 1)`-layer `powersetCard (r + 1) univ`. -/
theorem cubeUpperShadow_eq_inter_powersetCard (n r : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    (cubeUpperShadow n r 𝒜 : Set (Finset (Fin n))) =
      (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard (r + 1) (univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
  ext Y
  simp only [mem_coe, mem_cubeUpperShadow_iff, Set.mem_inter_iff, mem_powersetCard_univ]

/-- For an $r$-uniform family `𝒜 ⊆ powersetCard r univ`, `cubeLowerShadow n r 𝒜` equals the
Mathlib downward shadow `∂ 𝒜`. -/
theorem cubeLowerShadow_eq_shadow {n r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    cubeLowerShadow n r 𝒜 = ∂ 𝒜 := by
  ext Y
  simp only [mem_cubeLowerShadow_iff, SimpleGraph.mem_extBoundarySet_iff, mem_coe,
    subsetHypercubeGraph_adj_iff, mem_shadow_iff]
  constructor
  · rintro ⟨⟨⟨X, hXA, hXY⟩, _⟩, hYr⟩
    have hXr : #X = r := (mem_powersetCard_univ.mp (h𝒜 hXA))
    rcases hXY with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [card_insert_of_notMem hx, hXr] at hYr; omega
    · exact ⟨X, hXA, x, hx, rfl⟩
  · rintro ⟨X, hXA, x, hx, rfl⟩
    have hXr : #X = r := (mem_powersetCard_univ.mp (h𝒜 hXA))
    have hcard : #(X.erase x) + 1 = r := by rw [card_erase_add_one hx, hXr]
    refine ⟨⟨⟨X, hXA, Or.inr ⟨x, hx, rfl⟩⟩, fun hmem ↦ ?_⟩, hcard⟩
    have hmemr : #(X.erase x) = r := mem_powersetCard_univ.mp (h𝒜 hmem)
    omega

/-- For an $r$-uniform family `𝒜 ⊆ powersetCard r univ`, `cubeUpperShadow n r 𝒜` equals the
Mathlib upward shadow `∂⁺ 𝒜`. -/
theorem cubeUpperShadow_eq_upShadow {n r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    cubeUpperShadow n r 𝒜 = ∂⁺ 𝒜 := by
  ext Y
  simp only [mem_cubeUpperShadow_iff, SimpleGraph.mem_extBoundarySet_iff, mem_coe,
    subsetHypercubeGraph_adj_iff, mem_upShadow_iff]
  constructor
  · rintro ⟨⟨⟨X, hXA, hXY⟩, _⟩, hYr⟩
    have hXr : #X = r := (mem_powersetCard_univ.mp (h𝒜 hXA))
    rcases hXY with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨X, hXA, x, hx, rfl⟩
    · have hcard : #(X.erase x) + 1 = r := by rw [card_erase_add_one hx, hXr]
      omega
  · rintro ⟨X, hXA, x, hx, rfl⟩
    have hXr : #X = r := (mem_powersetCard_univ.mp (h𝒜 hXA))
    have hcard : #(insert x X) = r + 1 := by rw [card_insert_of_notMem hx, hXr]
    refine ⟨⟨⟨X, hXA, Or.inl ⟨x, hx, rfl⟩⟩, fun hmem ↦ ?_⟩, hcard⟩
    have hmemr : #(insert x X) = r := mem_powersetCard_univ.mp (h𝒜 hmem)
    omega

/-- The lower and upper shadows of any family at level `r` are disjoint. -/
theorem disjoint_cubeLowerShadow_cubeUpperShadow (n r : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    Disjoint (cubeLowerShadow n r 𝒜) (cubeUpperShadow n r 𝒜) := by
  rw [Finset.disjoint_left]
  intro Y h1 h2
  rw [mem_cubeLowerShadow] at h1
  rw [mem_cubeUpperShadow] at h2
  omega

/-- For an $r$-uniform family `𝒜 ⊆ powersetCard r univ`, its vertex boundary in
`subsetHypercubeGraph n` is the union of `cubeLowerShadow n r 𝒜` and `cubeUpperShadow n r 𝒜`. -/
theorem extBoundarySet_subsetHypercubeGraph_eq_union_shadows {n r : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) =
      (cubeLowerShadow n r 𝒜 : Set (Finset (Fin n))) ∪
        (cubeUpperShadow n r 𝒜 : Set (Finset (Fin n))) := by
  ext Y
  simp only [Set.mem_union, mem_coe, mem_cubeLowerShadow_iff, mem_cubeUpperShadow_iff]
  constructor
  · intro hY
    have hY' := hY
    rw [SimpleGraph.mem_extBoundarySet_iff] at hY'
    rcases hY' with ⟨⟨X, hXA, hXY⟩, _⟩
    have hXr : #X = r := mem_powersetCard_univ.mp (h𝒜 (mem_coe.mp hXA))
    rw [subsetHypercubeGraph_adj_iff] at hXY
    rcases hXY with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inr ⟨hY, by rw [card_insert_of_notMem hx, hXr]⟩
    · exact Or.inl ⟨hY, by rw [card_erase_add_one hx, hXr]⟩
  · rintro (⟨hY, _⟩ | ⟨hY, _⟩) <;> exact hY

/-- For an $r$-uniform family `𝒜 ⊆ powersetCard r univ`, the cardinality of its vertex boundary
in `subsetHypercubeGraph n` equals `#(cubeLowerShadow n r 𝒜) + #(cubeUpperShadow n r 𝒜)`. -/
theorem ncard_extBoundarySet_subsetHypercubeGraph_eq_add {n r : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard =
      #(cubeLowerShadow n r 𝒜) + #(cubeUpperShadow n r 𝒜) := by
  rw [extBoundarySet_subsetHypercubeGraph_eq_union_shadows h𝒜, ← coe_union, Set.ncard_coe_finset,
    card_union_of_disjoint (disjoint_cubeLowerShadow_cubeUpperShadow n r 𝒜)]

/-- Lower-shadow slice bound: for `ℬ ⊆ 𝒜`, removing the `r`-layer of `𝒜` from
`cubeLowerShadow n (r + 1) ℬ` lands inside the `r`-layer of the $Q_n$-boundary of `𝒜`. -/
theorem card_cubeLowerShadow_sdiff_le_ncard_extBoundarySet_inter {n : ℕ} (r : ℕ)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hℬ : ℬ ⊆ 𝒜) :
    #(cubeLowerShadow n (r + 1) ℬ \ (𝒜 ∩ powersetCard r univ)) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard r (univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun Y hY ↦ ?_) (Set.toFinite _)
  simp only [mem_coe, mem_sdiff, mem_cubeLowerShadow_iff, mem_inter, mem_powersetCard_univ] at hY
  rcases hY with ⟨⟨hYbd, hYr⟩, hYnot⟩
  have hYr' : #Y = r := by omega
  rw [SimpleGraph.mem_extBoundarySet_iff] at hYbd
  rcases hYbd with ⟨⟨X, hXB, hXY⟩, _⟩
  have hYnotA : Y ∉ 𝒜 := fun hYA ↦ hYnot ⟨hYA, hYr'⟩
  refine ⟨?_, mem_coe.mpr (mem_powersetCard_univ.mpr hYr')⟩
  rw [SimpleGraph.mem_extBoundarySet_iff]
  exact ⟨⟨X, mem_coe.mpr (hℬ (mem_coe.mp hXB)), hXY⟩, hYnotA⟩

/-- Upper-shadow slice bound: for `ℬ ⊆ 𝒜`, removing the `(r + 1)`-layer of `𝒜` from
`cubeUpperShadow n r ℬ` lands inside the `(r + 1)`-layer of the $Q_n$-boundary of `𝒜`. -/
theorem card_cubeUpperShadow_sdiff_le_ncard_extBoundarySet_inter {n : ℕ} (r : ℕ)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hℬ : ℬ ⊆ 𝒜) :
    #(cubeUpperShadow n r ℬ \ (𝒜 ∩ powersetCard (r + 1) univ)) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard (r + 1) (univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun Y hY ↦ ?_) (Set.toFinite _)
  simp only [mem_coe, mem_sdiff, mem_cubeUpperShadow_iff, mem_inter, mem_powersetCard_univ] at hY
  rcases hY with ⟨⟨hYbd, hYr⟩, hYnot⟩
  rw [SimpleGraph.mem_extBoundarySet_iff] at hYbd
  rcases hYbd with ⟨⟨X, hXB, hXY⟩, _⟩
  have hYnotA : Y ∉ 𝒜 := fun hYA ↦ hYnot ⟨hYA, hYr⟩
  refine ⟨?_, mem_coe.mpr (mem_powersetCard_univ.mpr hYr)⟩
  rw [SimpleGraph.mem_extBoundarySet_iff]
  exact ⟨⟨X, mem_coe.mpr (hℬ (mem_coe.mp hXB)), hXY⟩, hYnotA⟩

/-- Truncated-subtraction lower-shadow slice bound for `ℬ ⊆ 𝒜`:
`#(cubeLowerShadow n (r + 1) ℬ) - #(𝒜 ∩ powersetCard r univ)` is at most the size of the
`r`-layer of the $Q_n$-boundary of `𝒜`. -/
theorem card_cubeLowerShadow_sub_le_ncard_extBoundarySet_inter {n : ℕ} (r : ℕ)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hℬ : ℬ ⊆ 𝒜) :
    #(cubeLowerShadow n (r + 1) ℬ) - #(𝒜 ∩ powersetCard r univ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard r (univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard :=
  (Nat.sub_le_of_le_add card_le_card_sdiff_add_card).trans
    (card_cubeLowerShadow_sdiff_le_ncard_extBoundarySet_inter r hℬ)

/-- Truncated-subtraction upper-shadow slice bound for `ℬ ⊆ 𝒜`:
`#(cubeUpperShadow n r ℬ) - #(𝒜 ∩ powersetCard (r + 1) univ)` is at most the size of the
`(r + 1)`-layer of the $Q_n$-boundary of `𝒜`. -/
theorem card_cubeUpperShadow_sub_le_ncard_extBoundarySet_inter {n : ℕ} (r : ℕ)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hℬ : ℬ ⊆ 𝒜) :
    #(cubeUpperShadow n r ℬ) - #(𝒜 ∩ powersetCard (r + 1) univ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
        (powersetCard (r + 1) (univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard :=
  (Nat.sub_le_of_le_add card_le_card_sdiff_add_card).trans
    (card_cubeUpperShadow_sdiff_le_ncard_extBoundarySet_inter r hℬ)

end CubeShadows

/-! ### 4. Normalized matching property of hypercubes -/

section NormalizedMatching

/-- Multiplicative lower-shadow normalized matching inequality in $Q_n$: if `n = r + s` and
`𝒜 ⊆ powersetCard r univ`, then `#𝒜 * r ≤ #(cubeLowerShadow n r 𝒜) * (s + 1)`. Valid for all
`r, s : ℕ`, including `r = 0` and `s = 0`. -/
theorem card_cubeLowerShadow_mul_ge {n r s : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hn : n = r + s) (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    #𝒜 * r ≤ #(cubeLowerShadow n r 𝒜) * (s + 1) := by
  have hsized : (𝒜 : Set (Finset (Fin n))).Sized r := fun X hX ↦
    mem_powersetCard_univ.mp (h𝒜 (mem_coe.mp hX))
  have hlym := local_lubell_yamamoto_meshalkin_inequality_mul hsized
  have hsub : Fintype.card (Fin n) - r + 1 = s + 1 := by simp [hn]
  rw [hsub] at hlym
  rwa [cubeLowerShadow_eq_shadow h𝒜]

/-- Multiplicative upper-shadow normalized matching inequality in $Q_n$: if `n = r + s` and
`𝒜 ⊆ powersetCard r univ`, then `#𝒜 * s ≤ #(cubeUpperShadow n r 𝒜) * (r + 1)`. Valid for all
`r, s : ℕ`, including `r = 0` and `s = 0`. -/
theorem card_cubeUpperShadow_mul_ge {n r s : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hn : n = r + s) (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    #𝒜 * s ≤ #(cubeUpperShadow n r 𝒜) * (r + 1) := by
  have hsized : (𝒜 : Set (Finset (Fin n))).Sized r := fun X hX ↦
    mem_powersetCard_univ.mp (h𝒜 (mem_coe.mp hX))
  have hlym := local_lubell_yamamoto_meshalkin_upShadow_mul hsized
  have hsub : Fintype.card (Fin n) - r = s := by simp [hn]
  rw [hsub] at hlym
  rwa [cubeUpperShadow_eq_upShadow h𝒜]

/-- Normalized matching property of hypercubes: if `n = r + s` and `𝒜 ⊆ powersetCard r univ`,
then `((r : ℝ) / (s + 1)) * #𝒜 ≤ #(cubeLowerShadow n r 𝒜)` and
`((s : ℝ) / (r + 1)) * #𝒜 ≤ #(cubeUpperShadow n r 𝒜)`. Generalized to all `r, s : ℕ`, covering
`r = 0` and `s = 0` boundary cases. -/
theorem normalized_matching_hypercube {n r s : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hn : n = r + s) (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    ((r : ℝ) / (s + 1)) * (#𝒜 : ℝ) ≤ #(cubeLowerShadow n r 𝒜) ∧
      ((s : ℝ) / (r + 1)) * (#𝒜 : ℝ) ≤ #(cubeUpperShadow n r 𝒜) := by
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hmul := card_cubeLowerShadow_mul_ge hn h𝒜
    rw [mul_comm (#𝒜) r] at hmul
    exact_mod_cast hmul
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hmul := card_cubeUpperShadow_mul_ge hn h𝒜
    rw [mul_comm (#𝒜) s] at hmul
    exact_mod_cast hmul

end NormalizedMatching

end Papers.arxiv_1807_00626
