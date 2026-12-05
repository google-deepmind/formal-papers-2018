module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, "Tangles are Decided by Weighted
Vertex Sets", arXiv:1811.06821 (v4), https://arxiv.org/abs/1811.06821 (Advances in Combinatorics
2020:9, DOI: 10.19086/aic.13691). Original paper copyright (c) 2018-2020 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_1811_06821.WeightedDeciders

/-!
# Edge-Tangles and Pairwise Weightings

Under standard Lean axioms, this module formalizes the positive results of Section 3
("Edge-tangles") of Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, *"Tangles are
Decided by Weighted Vertex Sets"*, `arXiv:1811.06821v4` (*Advances in Combinatorics* 2020:9,
`weighted-deciders-journal.tex`).

## Main declarations

* `Papers.arxiv_1811_06821.IsBipartition`, `Papers.arxiv_1811_06821.IsPairwiseWeighting`,
  `Papers.arxiv_1811_06821.pairwiseCutOrder`, `Papers.arxiv_1811_06821.pairwiseCutOrder_submodular`,
  `Papers.arxiv_1811_06821.IsPairwiseProfile`: bipartitions, symmetric nonnegative pairwise
  weightings `(V, e)`, submodular cut orders, and `r`-profiles.
* `Papers.arxiv_1811_06821.pairwise_cross_counting_lt`: Lemma 8 (cross-counting inequality for
  distinct maximal elements of an `r`-profile in a pairwise weighting).
* `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isPairwiseProfile`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isPairwiseProfile`: Theorem 7
  (weighted vertex deciders for `r`-profiles in finite pairwise weightings).
* `Papers.arxiv_1811_06821.IsGraphEdgeCut`, `Papers.arxiv_1811_06821.graphCutEdgeSet`,
  `Papers.arxiv_1811_06821.graphIncidentEdgeSet`, `Papers.arxiv_1811_06821.IsGraphEdgeTangle`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_graph_isEdgeTangle`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_simpleGraph_isEdgeTangle`: Theorem 6
  (weighted vertex deciders for `k`-edge-tangles in finite multigraphs and simple graphs).
* `Papers.arxiv_1811_06821.doubledK4Graph`, `Papers.arxiv_1811_06821.doubledK4EdgeTangle`,
  `Papers.arxiv_1811_06821.halfIntWeighting`, `Papers.arxiv_1811_06821.halfIntProfile`:
  non-degenerate Section 3 witnesses with parallel edges, a loop, and non-integer real weights.
-/

public section

open scoped Matrix
open PaperLib.SetSeparation

namespace Papers.arxiv_1811_06821

/-! ### 1. Bipartitions, pairwise weightings, submodularity, and `r`-profiles -/

section PairwiseWeightings

variable {V : Type*}

/-- A bipartition `(A, B)` of a ground type `V` is a pair of disjoint subsets covering `V`. -/
@[expose] def IsBipartition (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ

lemma IsBipartition.symm {A B : Set V} (h : IsBipartition A B) : IsBipartition B A :=
  ⟨h.1.symm, by rw [Set.union_comm, h.2]⟩

lemma IsBipartition.univ_empty : IsBipartition (Set.univ : Set V) ∅ :=
  ⟨Set.disjoint_empty _, Set.union_empty _⟩

lemma IsBipartition.empty_univ : IsBipartition (∅ : Set V) Set.univ :=
  IsBipartition.univ_empty.symm

lemma IsBipartition.mem_right_iff {A B : Set V} (h : IsBipartition A B) {x : V} :
    x ∈ B ↔ x ∉ A := by
  constructor
  · exact fun hxB hxA ↦ Set.disjoint_left.mp h.1 hxA hxB
  · intro hxA
    have hxU : x ∈ A ∪ B := by rw [h.2]; trivial
    exact hxU.resolve_left hxA

lemma IsBipartition.mem_left_iff {A B : Set V} (h : IsBipartition A B) {x : V} :
    x ∈ A ↔ x ∉ B :=
  h.symm.mem_right_iff

lemma IsBipartition.union_inter {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    IsBipartition (A ∪ C) (B ∩ D) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (hxA | hxC) ⟨hxB, hxD⟩
    · exact Set.disjoint_left.mp hAB.1 hxA hxB
    · exact Set.disjoint_left.mp hCD.1 hxC hxD
  · ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true,
      hAB.mem_right_iff, hCD.mem_right_iff]
    tauto

lemma IsBipartition.inter_union {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    IsBipartition (A ∩ C) (B ∪ D) :=
  (hAB.symm.union_inter hCD.symm).symm

lemma IsBipartition.tSepLe_iff_fst_subset {p q : Set V × Set V}
    (hp : IsBipartition p.1 p.2) (hq : IsBipartition q.1 q.2) :
    _root_.SimpleGraph.TSepLe p q ↔ p.1 ⊆ q.1 := by
  refine ⟨fun h ↦ h.1, fun hsub ↦ ⟨hsub, fun x hx ↦ ?_⟩⟩
  rw [hp.mem_right_iff]
  exact fun hx1 ↦ (hq.mem_right_iff.mp hx) (hsub hx1)

lemma IsBipartition.right_nonempty_of_ne_univ_empty {A B : Set V}
    (h : IsBipartition A B) (hne : (A, B) ≠ (Set.univ, ∅)) : B.Nonempty := by
  by_contra hB
  rw [Set.not_nonempty_iff_eq_empty] at hB
  have hA : A = Set.univ := by simpa [hB] using h.2
  exact hne (Prod.ext hA hB)

/-- A symmetric nonnegative real weighting `e : V → V → ℝ` on pairs of elements of `V`. -/
@[expose] def IsPairwiseWeighting (e : V → V → ℝ) : Prop :=
  (∀ u v, e u v = e v u) ∧ ∀ u v, 0 ≤ e u v

/-- The order `|(A, B)| = ∑_{(u, v) ∈ A × B} e(u, v)` of a pair of subsets in `(V, e)`. -/
@[expose] noncomputable def pairwiseCutOrder (e : V → V → ℝ) (A B : Set V) : ℝ :=
  ∑ᶠ u ∈ A, ∑ᶠ v ∈ B, e u v

/-- Sum of `e(u, v)` over an arbitrary subset `S ⊆ V × V`. -/
@[expose] noncomputable def pairwiseSetSum (e : V → V → ℝ) (S : Set (V × V)) : ℝ :=
  ∑ᶠ p ∈ S, e p.1 p.2

theorem pairwiseCutOrder_def (e : V → V → ℝ) (A B : Set V) :
    pairwiseCutOrder e A B = ∑ᶠ u ∈ A, ∑ᶠ v ∈ B, e u v := rfl

theorem pairwiseSetSum_def (e : V → V → ℝ) (S : Set (V × V)) :
    pairwiseSetSum e S = ∑ᶠ p ∈ S, e p.1 p.2 := rfl

theorem pairwiseCutOrder_eq_sum [Finite V] (e : V → V → ℝ) (A B : Set V) :
    pairwiseCutOrder e A B =
      ∑ u ∈ (Set.toFinite A).toFinset, ∑ v ∈ (Set.toFinite B).toFinset, e u v := by
  rw [pairwiseCutOrder_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite A)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite B)]

theorem pairwiseSetSum_prod_eq_pairwiseCutOrder [Finite V] (e : V → V → ℝ) (A B : Set V) :
    pairwiseSetSum e (A ×ˢ B) = pairwiseCutOrder e A B := by
  rw [pairwiseSetSum_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (A ×ˢ B)),
    pairwiseCutOrder_eq_sum]
  have hprod : (Set.toFinite (A ×ˢ B)).toFinset =
      (Set.toFinite A).toFinset ×ˢ (Set.toFinite B).toFinset := by
    ext ⟨u, v⟩
    simp
  rw [hprod, Finset.sum_product]

theorem pairwiseSetSum_sq_inter_prod [Finite V] (e : V → V → ℝ) (X Y Z : Set V) :
    pairwiseSetSum e ((X ×ˢ X) ∩ (Y ×ˢ Z)) = pairwiseCutOrder e (X ∩ Y) (X ∩ Z) := by
  rw [Set.prod_inter_prod, pairwiseSetSum_prod_eq_pairwiseCutOrder]

theorem pairwiseCutOrder_nonneg {e : V → V → ℝ} (he : ∀ u v, 0 ≤ e u v) (A B : Set V) :
    0 ≤ pairwiseCutOrder e A B :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ he _ _

theorem pairwiseCutOrder_empty_left (e : V → V → ℝ) (B : Set V) :
    pairwiseCutOrder e ∅ B = 0 := by
  simp [pairwiseCutOrder_def]

theorem pairwiseCutOrder_empty_right (e : V → V → ℝ) (A : Set V) :
    pairwiseCutOrder e A ∅ = 0 := by
  simp [pairwiseCutOrder_def]

theorem pairwiseCutOrder_symm [Finite V] {e : V → V → ℝ} (hsym : ∀ u v, e u v = e v u)
    (A B : Set V) : pairwiseCutOrder e A B = pairwiseCutOrder e B A := by
  rw [pairwiseCutOrder_eq_sum, pairwiseCutOrder_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hsym u v

theorem pairwiseCutOrder_union_left [Finite V] (e : V → V → ℝ) {A₁ A₂ : Set V}
    (hdisj : Disjoint A₁ A₂) (B : Set V) :
    pairwiseCutOrder e (A₁ ∪ A₂) B = pairwiseCutOrder e A₁ B + pairwiseCutOrder e A₂ B := by
  classical
  rw [pairwiseCutOrder_eq_sum, pairwiseCutOrder_eq_sum, pairwiseCutOrder_eq_sum]
  have hunion : (Set.toFinite (A₁ ∪ A₂)).toFinset =
      (Set.toFinite A₁).toFinset ∪ (Set.toFinite A₂).toFinset := by
    ext x; simp
  have hd : Disjoint (Set.toFinite A₁).toFinset (Set.toFinite A₂).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hx1)
      ((Set.Finite.mem_toFinset _).mp hx2)
  rw [hunion, Finset.sum_union hd]

theorem pairwiseCutOrder_union_right [Finite V] (e : V → V → ℝ) (A : Set V) {B₁ B₂ : Set V}
    (hdisj : Disjoint B₁ B₂) :
    pairwiseCutOrder e A (B₁ ∪ B₂) = pairwiseCutOrder e A B₁ + pairwiseCutOrder e A B₂ := by
  classical
  rw [pairwiseCutOrder_eq_sum, pairwiseCutOrder_eq_sum, pairwiseCutOrder_eq_sum]
  have hunion : (Set.toFinite (B₁ ∪ B₂)).toFinset =
      (Set.toFinite B₁).toFinset ∪ (Set.toFinite B₂).toFinset := by
    ext x; simp
  have hd : Disjoint (Set.toFinite B₁).toFinset (Set.toFinite B₂).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hx1)
      ((Set.Finite.mem_toFinset _).mp hx2)
  rw [hunion]
  simp_rw [Finset.sum_union hd]
  rw [Finset.sum_add_distrib]

private lemma union_eq_three_regions {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    A ∪ C = (A ∩ C) ∪ ((A ∩ D) ∪ (B ∩ C)) := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, hAB.mem_right_iff, hCD.mem_right_iff]
  tauto

private lemma left_eq_inter_union {A C D : Set V} (hCD : IsBipartition C D) :
    A = (A ∩ C) ∪ (A ∩ D) := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, hCD.mem_right_iff]
  tauto

private lemma pairwiseCutOrder_union_inter_eq [Finite V] (e : V → V → ℝ) {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    pairwiseCutOrder e (A ∪ C) (B ∩ D) =
      pairwiseCutOrder e (A ∩ C) (B ∩ D) +
      pairwiseCutOrder e (A ∩ D) (B ∩ D) +
      pairwiseCutOrder e (B ∩ C) (B ∩ D) := by
  rw [union_eq_three_regions hAB hCD]
  have hd1 : Disjoint (A ∩ C) ((A ∩ D) ∪ (B ∩ C)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, hxC⟩ (⟨_, hxD⟩ | ⟨hxB, _⟩)
    · exact Set.disjoint_left.mp hCD.1 hxC hxD
    · exact Set.disjoint_left.mp hAB.1 hxA hxB
  have hd2 : Disjoint (A ∩ D) (B ∩ C) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, _⟩ ⟨hxB, _⟩
    exact Set.disjoint_left.mp hAB.1 hxA hxB
  rw [pairwiseCutOrder_union_left e hd1, pairwiseCutOrder_union_left e hd2, add_assoc]

private lemma pairwiseCutOrder_inter_union_eq [Finite V] (e : V → V → ℝ) {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    pairwiseCutOrder e (A ∩ C) (B ∪ D) =
      pairwiseCutOrder e (A ∩ C) (B ∩ D) +
      pairwiseCutOrder e (A ∩ C) (B ∩ C) +
      pairwiseCutOrder e (A ∩ C) (A ∩ D) := by
  have hBD : B ∪ D = (B ∩ D) ∪ ((B ∩ C) ∪ (A ∩ D)) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, hAB.mem_right_iff, hCD.mem_right_iff]
    tauto
  rw [hBD]
  have hd1 : Disjoint (B ∩ D) ((B ∩ C) ∪ (A ∩ D)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxB, hxD⟩ (⟨_, hxC⟩ | ⟨hxA, _⟩)
    · exact Set.disjoint_left.mp hCD.1 hxC hxD
    · exact Set.disjoint_left.mp hAB.1 hxA hxB
  have hd2 : Disjoint (B ∩ C) (A ∩ D) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxB, _⟩ ⟨hxA, _⟩
    exact Set.disjoint_left.mp hAB.1 hxA hxB
  rw [pairwiseCutOrder_union_right e _ hd1, pairwiseCutOrder_union_right e _ hd2, add_assoc]

/-- Exact submodularity of the cut order in a pairwise weighting `(V, e)`. -/
theorem pairwiseCutOrder_submodular [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {A B C D : Set V}
    (hAB : IsBipartition A B) (hCD : IsBipartition C D) :
    pairwiseCutOrder e (A ∪ C) (B ∩ D) + pairwiseCutOrder e (A ∩ C) (B ∪ D) ≤
      pairwiseCutOrder e A B + pairwiseCutOrder e C D := by
  have hdAC_AD : Disjoint (A ∩ C) (A ∩ D) :=
    Set.disjoint_left.mpr fun _ ⟨_, hxC⟩ ⟨_, hxD⟩ ↦ Set.disjoint_left.mp hCD.1 hxC hxD
  have hdBC_BD : Disjoint (B ∩ C) (B ∩ D) :=
    Set.disjoint_left.mpr fun _ ⟨_, hxC⟩ ⟨_, hxD⟩ ↦ Set.disjoint_left.mp hCD.1 hxC hxD
  have hdAC_BC : Disjoint (A ∩ C) (B ∩ C) :=
    Set.disjoint_left.mpr fun _ ⟨hxA, _⟩ ⟨hxB, _⟩ ↦ Set.disjoint_left.mp hAB.1 hxA hxB
  have hdAD_BD : Disjoint (A ∩ D) (B ∩ D) :=
    Set.disjoint_left.mpr fun _ ⟨hxA, _⟩ ⟨hxB, _⟩ ↦ Set.disjoint_left.mp hAB.1 hxA hxB
  have h1 : pairwiseCutOrder e A B =
      pairwiseCutOrder e (A ∩ C) (B ∩ C) + pairwiseCutOrder e (A ∩ C) (B ∩ D) +
      pairwiseCutOrder e (A ∩ D) (B ∩ C) + pairwiseCutOrder e (A ∩ D) (B ∩ D) := by
    conv_lhs => rw [left_eq_inter_union (A := A) hCD, left_eq_inter_union (A := B) hCD]
    rw [pairwiseCutOrder_union_left e hdAC_AD, pairwiseCutOrder_union_right e _ hdBC_BD,
      pairwiseCutOrder_union_right e _ hdBC_BD]
    ring
  have h2 : pairwiseCutOrder e C D =
      pairwiseCutOrder e (A ∩ C) (A ∩ D) + pairwiseCutOrder e (A ∩ C) (B ∩ D) +
      pairwiseCutOrder e (B ∩ C) (A ∩ D) + pairwiseCutOrder e (B ∩ C) (B ∩ D) := by
    have hC : C = (A ∩ C) ∪ (B ∩ C) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, hAB.mem_right_iff]; tauto
    have hD : D = (A ∩ D) ∪ (B ∩ D) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, hAB.mem_right_iff]; tauto
    conv_lhs => rw [hC, hD]
    rw [pairwiseCutOrder_union_left e hdAC_BC, pairwiseCutOrder_union_right e _ hdAD_BD,
      pairwiseCutOrder_union_right e _ hdAD_BD]
    ring
  rw [pairwiseCutOrder_union_inter_eq e hAB hCD, pairwiseCutOrder_inter_union_eq e hAB hCD, h1, h2]
  have hnn1 : 0 ≤ pairwiseCutOrder e (A ∩ D) (B ∩ C) := pairwiseCutOrder_nonneg he.2 _ _
  have hnn2 : 0 ≤ pairwiseCutOrder e (B ∩ C) (A ∩ D) := pairwiseCutOrder_nonneg he.2 _ _
  linarith

/-- An *`r`-profile* in a pairwise weighting `(V, e)` is a set `τ` containing one orientation of
every bipartition of order `< r`, excluding `(Set.univ, ∅)` and excluding `(B ∩ D, A ∪ C)` for all
`(A, B), (C, D) ∈ τ` (which in particular implies `τ` contains at most one of `(A, B)` and
`(B, A)`). -/
@[expose] def IsPairwiseProfile (e : V → V → ℝ) (r : ℝ)
    (τ : Set (Set V × Set V)) : Prop :=
  (∀ ⦃p : Set V × Set V⦄, p ∈ τ → IsBipartition p.1 p.2 ∧ pairwiseCutOrder e p.1 p.2 < r) ∧
  (∀ A B : Set V, IsBipartition A B → pairwiseCutOrder e A B < r →
    (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
  ((Set.univ, (∅ : Set V)) ∉ τ) ∧
  (∀ ⦃p q : Set V × Set V⦄, p ∈ τ → q ∈ τ → (p.2 ∩ q.2, p.1 ∪ q.1) ∉ τ)

lemma IsPairwiseProfile.isBipartition {e : V → V → ℝ} {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) {p : Set V × Set V} (hp : p ∈ τ) :
    IsBipartition p.1 p.2 :=
  (hτ.1 hp).1

lemma IsPairwiseProfile.order_lt {e : V → V → ℝ} {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) {p : Set V × Set V} (hp : p ∈ τ) :
    pairwiseCutOrder e p.1 p.2 < r :=
  (hτ.1 hp).2

lemma IsPairwiseProfile.not_swap_mem {e : V → V → ℝ} {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) {p : Set V × Set V} (hp : p ∈ τ) : p.swap ∉ τ := by
  have h := hτ.2.2.2 hp hp
  simpa only [Prod.swap, Set.inter_self, Set.union_self] using h

lemma IsPairwiseProfile.right_nonempty {e : V → V → ℝ} {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) {p : Set V × Set V} (hp : p ∈ τ) : p.2.Nonempty :=
  (hτ.isBipartition hp).right_nonempty_of_ne_univ_empty fun heq ↦ hτ.2.2.1 (heq ▸ hp)

end PairwiseWeightings

/-! ### 2. Lemma 8 (cross-counting for pairwise weightings) and Theorem 7 -/

section PairwiseDeciders

variable {V : Type*}

/-- **Lemma 8** (`weighted-deciders-journal.tex`, cross-counting for pairwise weightings):
for every `r`-profile `τ` in a pairwise weighting `(V, e)` and any distinct `TSepLe`-maximal
elements `(A, B)` and `(C, D)` of `τ`,
`∑_{(u,v) ∈ B² ∩ (C×D)} e(u,v) + ∑_{(u,v) ∈ D² ∩ (A×B)} e(u,v) >
 ∑_{(u,v) ∈ A² ∩ (C×D)} e(u,v) + ∑_{(u,v) ∈ C² ∩ (A×B)} e(u,v)`. -/
theorem pairwise_cross_counting_lt [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) {A B C D : Set V}
    (hAB : IsMaximalSep τ (A, B)) (hCD : IsMaximalSep τ (C, D)) (hne : (A, B) ≠ (C, D)) :
    pairwiseSetSum e ((A ×ˢ A) ∩ (C ×ˢ D)) + pairwiseSetSum e ((C ×ˢ C) ∩ (A ×ˢ B)) <
      pairwiseSetSum e ((B ×ˢ B) ∩ (C ×ˢ D)) + pairwiseSetSum e ((D ×ˢ D) ∩ (A ×ˢ B)) := by
  have hbipAB : IsBipartition A B := hτ.isBipartition hAB.mem
  have hbipCD : IsBipartition C D := hτ.isBipartition hCD.mem
  have hAB_le : _root_.SimpleGraph.TSepLe (A, B) (A ∪ C, B ∩ D) :=
    ⟨Set.subset_union_left, Set.inter_subset_left⟩
  have hCD_le : _root_.SimpleGraph.TSepLe (C, D) (A ∪ C, B ∩ D) :=
    ⟨Set.subset_union_right, Set.inter_subset_right⟩
  have hsup_notMem : (A ∪ C, B ∩ D) ∉ τ := by
    intro hmem
    have h1 : (A, B) = (A ∪ C, B ∩ D) := hAB.eq_of_tsepLe hmem hAB_le
    have h2 : (C, D) = (A ∪ C, B ∩ D) := hCD.eq_of_tsepLe hmem hCD_le
    exact hne (h1.trans h2.symm)
  have hsup_swap_notMem : (B ∩ D, A ∪ C) ∉ τ := hτ.2.2.2 hAB.mem hCD.mem
  have hsup_ge : r ≤ pairwiseCutOrder e (A ∪ C) (B ∩ D) := by
    by_contra hlt
    push Not at hlt
    rcases hτ.2.1 (A ∪ C) (B ∩ D) (hbipAB.union_inter hbipCD) hlt with h1 | h2
    · exact hsup_notMem h1
    · exact hsup_swap_notMem h2
  have hsub := pairwiseCutOrder_submodular he hbipAB hbipCD
  have hordAB : pairwiseCutOrder e A B < r := hτ.order_lt hAB.mem
  have hordCD : pairwiseCutOrder e C D < r := hτ.order_lt hCD.mem
  have hinf_lt : pairwiseCutOrder e (A ∩ C) (B ∪ D) < r := by linarith
  have hstrict : pairwiseCutOrder e (A ∩ C) (B ∪ D) < pairwiseCutOrder e (A ∪ C) (B ∩ D) :=
    lt_of_lt_of_le hinf_lt hsup_ge
  rw [pairwiseCutOrder_inter_union_eq e hbipAB hbipCD,
    pairwiseCutOrder_union_inter_eq e hbipAB hbipCD] at hstrict
  rw [pairwiseSetSum_sq_inter_prod, pairwiseSetSum_sq_inter_prod,
    pairwiseSetSum_sq_inter_prod, pairwiseSetSum_sq_inter_prod]
  have hsym1 : pairwiseCutOrder e (C ∩ A) (C ∩ B) = pairwiseCutOrder e (A ∩ C) (B ∩ C) := by
    rw [Set.inter_comm C A, Set.inter_comm C B]
  have hsym2 : pairwiseCutOrder e (D ∩ A) (D ∩ B) = pairwiseCutOrder e (A ∩ D) (B ∩ D) := by
    rw [Set.inter_comm D A, Set.inter_comm D B]
  rw [hsym1, hsym2]
  linarith

/-- Cross-difference matrix `M` indexed by the `TSepLe`-maximal elements of `τ`, with entry
`m_{ij} = ∑_{(u,v) ∈ B_i² ∩ (A_j × B_j)} e(u,v) - ∑_{(u,v) ∈ A_i² ∩ (A_j × B_j)} e(u,v)`. -/
@[expose] noncomputable def maximalPairwiseMatrix (e : V → V → ℝ) (τ : Set (Set V × Set V)) :
    Matrix {s : Set V × Set V // IsMaximalSep τ s}
      {s : Set V × Set V // IsMaximalSep τ s} ℝ :=
  Matrix.of fun i j ↦
    pairwiseSetSum e ((i.1.2 ×ˢ i.1.2) ∩ (j.1.1 ×ˢ j.1.2)) -
      pairwiseSetSum e ((i.1.1 ×ˢ i.1.1) ∩ (j.1.1 ×ˢ j.1.2))

lemma maximalPairwiseMatrix_apply (e : V → V → ℝ) (τ : Set (Set V × Set V))
    (i j : {s : Set V × Set V // IsMaximalSep τ s}) :
    maximalPairwiseMatrix e τ i j =
      pairwiseSetSum e ((i.1.2 ×ˢ i.1.2) ∩ (j.1.1 ×ˢ j.1.2)) -
        pairwiseSetSum e ((i.1.1 ×ˢ i.1.1) ∩ (j.1.1 ×ˢ j.1.2)) := rfl

lemma maximalPairwiseMatrix_diag [Finite V] {e : V → V → ℝ} {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) (i : {s : Set V × Set V // IsMaximalSep τ s}) :
    maximalPairwiseMatrix e τ i i = 0 := by
  rw [maximalPairwiseMatrix_apply, pairwiseSetSum_sq_inter_prod, pairwiseSetSum_sq_inter_prod]
  have hdisj : Disjoint i.1.1 i.1.2 := (hτ.isBipartition i.2.mem).1
  have h1 : i.1.2 ∩ i.1.1 = ∅ := hdisj.symm.inter_eq
  have h2 : i.1.1 ∩ i.1.2 = ∅ := hdisj.inter_eq
  rw [h1, h2, pairwiseCutOrder_empty_left, pairwiseCutOrder_empty_right, sub_self]

lemma maximalPairwiseMatrix_add_transpose_pos_of_ne [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ)
    {i j : {s : Set V × Set V // IsMaximalSep τ s}} (hne : i ≠ j) :
    0 < maximalPairwiseMatrix e τ i j + maximalPairwiseMatrix e τ j i := by
  have hlt := pairwise_cross_counting_lt he hτ i.2 j.2 (Subtype.coe_ne_coe.mpr hne)
  rw [maximalPairwiseMatrix_apply, maximalPairwiseMatrix_apply]
  linarith

/-- The auxiliary symmetric pair weight `w̄(u, v)` constructed from coordinates `x` on the
maximal elements of `τ` in the proof of Theorem 7. -/
@[expose] noncomputable def pairWeight (e : V → V → ℝ) (τ : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ) (u v : V) : ℝ :=
  e u v * ((∑ᶠ j ∈ {j : {s : Set V × Set V // IsMaximalSep τ s} | u ∈ j.1.1 ∧ v ∈ j.1.2}, x j) +
    (∑ᶠ j ∈ {j : {s : Set V × Set V // IsMaximalSep τ s} | u ∈ j.1.2 ∧ v ∈ j.1.1}, x j))

/-- The vertex weight `w(v) = ∑_{u ∈ V} w̄(u, v)` obtained from `pairWeight`. -/
@[expose] noncomputable def pairVertexWeight (e : V → V → ℝ) (τ : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ) (v : V) : ℝ :=
  ∑ᶠ u : V, pairWeight e τ x u v

private lemma pairWeight_symm {e : V → V → ℝ} (hsym : ∀ u v, e u v = e v u)
    (τ : Set (Set V × Set V)) (x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ) (u v : V) :
    pairWeight e τ x u v = pairWeight e τ x v u := by
  unfold pairWeight
  rw [hsym u v, add_comm]
  have h1 :
      {j : {s : Set V × Set V // IsMaximalSep τ s} | u ∈ j.1.1 ∧ v ∈ j.1.2} =
      {j : {s : Set V × Set V // IsMaximalSep τ s} | v ∈ j.1.2 ∧ u ∈ j.1.1} := by
    ext j; exact and_comm
  have h2 :
      {j : {s : Set V × Set V // IsMaximalSep τ s} | u ∈ j.1.2 ∧ v ∈ j.1.1} =
      {j : {s : Set V × Set V // IsMaximalSep τ s} | v ∈ j.1.1 ∧ u ∈ j.1.2} := by
    ext j; exact and_comm
  rw [h1, h2]

private lemma pairWeight_nonneg {e : V → V → ℝ} (he : ∀ u v, 0 ≤ e u v)
    (τ : Set (Set V × Set V)) {x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ}
    (hx : ∀ j, 0 ≤ x j) (u v : V) : 0 ≤ pairWeight e τ x u v := by
  unfold pairWeight
  exact mul_nonneg (he u v) (add_nonneg
    (finsum_nonneg fun j ↦ finsum_nonneg fun _ ↦ hx j)
    (finsum_nonneg fun j ↦ finsum_nonneg fun _ ↦ hx j))

private lemma pairVertexWeight_nonneg {e : V → V → ℝ} (he : ∀ u v, 0 ≤ e u v)
    (τ : Set (Set V × Set V)) {x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ}
    (hx : ∀ j, 0 ≤ x j) (v : V) : 0 ≤ pairVertexWeight e τ x v :=
  finsum_nonneg fun u ↦ pairWeight_nonneg he τ hx u v

private lemma finsum_pairWeight_sq_eq [Finite V] {e : V → V → ℝ}
    (hsym : ∀ u v, e u v = e v u) (τ : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ) (S : Set V) :
    ∑ᶠ u ∈ S, ∑ᶠ v ∈ S, pairWeight e τ x u v =
      2 * ∑ᶠ j : {s : Set V × Set V // IsMaximalSep τ s},
        pairwiseSetSum e ((S ×ˢ S) ∩ (j.1.1 ×ˢ j.1.2)) * x j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let I := {s : Set V × Set V // IsMaximalSep τ s}
  have : Fintype I := Fintype.ofFinite I
  have hL : ∑ᶠ u ∈ S, ∑ᶠ v ∈ S, pairWeight e τ x u v =
      ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset,
        (∑ j : I, (if u ∈ j.1.1 ∧ v ∈ j.1.2 then e u v * x j else 0) +
         ∑ j : I, (if u ∈ j.1.2 ∧ v ∈ j.1.1 then e u v * x j else 0)) := by
    rw [finsum_mem_eq_toFinset_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [finsum_mem_eq_toFinset_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold pairWeight
    rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp
  rw [hL]
  simp_rw [Finset.sum_add_distrib]
  have hswap1 :
      ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset, ∑ j : I,
        (if u ∈ j.1.1 ∧ v ∈ j.1.2 then e u v * x j else 0) =
      ∑ j : I, pairwiseCutOrder e (S ∩ j.1.1) (S ∩ j.1.2) * x j := by
    calc ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset, ∑ j : I,
            (if u ∈ j.1.1 ∧ v ∈ j.1.2 then e u v * x j else 0)
        = ∑ u ∈ S.toFinset, ∑ j : I, ∑ v ∈ S.toFinset,
            (if u ∈ j.1.1 ∧ v ∈ j.1.2 then e u v * x j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : I, ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset,
            (if u ∈ j.1.1 ∧ v ∈ j.1.2 then e u v * x j else 0) := Finset.sum_comm
      _ = ∑ j : I, pairwiseCutOrder e (S ∩ j.1.1) (S ∩ j.1.2) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pairwiseCutOrder_eq_sum, Finset.sum_mul]
          have h1 : (Set.toFinite (S ∩ j.1.1)).toFinset = S.toFinset.filter (· ∈ j.1.1) := by
            ext u; simp
          have h2 : (Set.toFinite (S ∩ j.1.2)).toFinset = S.toFinset.filter (· ∈ j.1.2) := by
            ext v; simp
          rw [h1, h2]
          simp_rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u ∈ j.1.1
          · simp [hu]
          · simp [hu]
  have hswap2 :
      ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset, ∑ j : I,
        (if u ∈ j.1.2 ∧ v ∈ j.1.1 then e u v * x j else 0) =
      ∑ j : I, pairwiseCutOrder e (S ∩ j.1.2) (S ∩ j.1.1) * x j := by
    calc ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset, ∑ j : I,
            (if u ∈ j.1.2 ∧ v ∈ j.1.1 then e u v * x j else 0)
        = ∑ u ∈ S.toFinset, ∑ j : I, ∑ v ∈ S.toFinset,
            (if u ∈ j.1.2 ∧ v ∈ j.1.1 then e u v * x j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : I, ∑ u ∈ S.toFinset, ∑ v ∈ S.toFinset,
            (if u ∈ j.1.2 ∧ v ∈ j.1.1 then e u v * x j else 0) := Finset.sum_comm
      _ = ∑ j : I, pairwiseCutOrder e (S ∩ j.1.2) (S ∩ j.1.1) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pairwiseCutOrder_eq_sum, Finset.sum_mul]
          have h1 : (Set.toFinite (S ∩ j.1.2)).toFinset = S.toFinset.filter (· ∈ j.1.2) := by
            ext u; simp
          have h2 : (Set.toFinite (S ∩ j.1.1)).toFinset = S.toFinset.filter (· ∈ j.1.1) := by
            ext v; simp
          rw [h1, h2]
          simp_rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u ∈ j.1.2
          · simp [hu]
          · simp [hu]
  rw [hswap1, hswap2, finsum_eq_sum_of_fintype, two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairwiseSetSum_sq_inter_prod]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairwiseSetSum_sq_inter_prod, pairwiseCutOrder_symm hsym]

/-- Core double-counting identity in the proof of Theorem 7: for every maximal bipartition `i`
of `τ`, `w(B_i) - w(A_i) = 2 * (M *ᵥ x)_i`. -/
theorem finsum_pairVertexWeight_sub_eq_two_mul_mulVec [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    [Fintype {s : Set V × Set V // IsMaximalSep τ s}]
    (hτ : IsPairwiseProfile e r τ)
    (x : {s : Set V × Set V // IsMaximalSep τ s} → ℝ)
    (i : {s : Set V × Set V // IsMaximalSep τ s}) :
    (∑ᶠ v ∈ i.1.2, pairVertexWeight e τ x v) - (∑ᶠ v ∈ i.1.1, pairVertexWeight e τ x v) =
      2 * ((maximalPairwiseMatrix e τ) *ᵥ x) i := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hbip : IsBipartition i.1.1 i.1.2 := hτ.isBipartition i.2.mem
  have hpart : ∀ S : Set V,
      ∑ᶠ v ∈ S, pairVertexWeight e τ x v =
        (∑ᶠ u ∈ i.1.1, ∑ᶠ v ∈ S, pairWeight e τ x u v) +
        (∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ S, pairWeight e τ x u v) := fun S ↦ by
    have h1 : ∑ᶠ v ∈ S, pairVertexWeight e τ x v =
        ∑ v ∈ S.toFinset, ∑ u : V, pairWeight e τ x u v := by
      rw [finsum_mem_eq_toFinset_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [pairVertexWeight, finsum_eq_sum_of_fintype]
    rw [h1, Finset.sum_comm]
    have huniv : (Finset.univ : Finset V) = i.1.1.toFinset ∪ i.1.2.toFinset := by
      ext u
      have hx : u ∈ i.1.1 ∪ i.1.2 := by rw [hbip.2]; trivial
      simpa using hx
    have hdisj : Disjoint i.1.1.toFinset i.1.2.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact Set.disjoint_left.mp hbip.1 (Set.mem_toFinset.mp hu1) (Set.mem_toFinset.mp hu2)
    rw [huniv, Finset.sum_union hdisj, finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ (finsum_mem_eq_toFinset_sum _ _).symm
  have hcross :
      ∑ᶠ u ∈ i.1.1, ∑ᶠ v ∈ i.1.2, pairWeight e τ x u v =
      ∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ i.1.1, pairWeight e τ x u v := by
    rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
    simp_rw [finsum_mem_eq_toFinset_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    exact pairWeight_symm he.1 τ x u v
  rw [hpart i.1.2, hpart i.1.1, hcross]
  have hsub :
      (∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ i.1.1, pairWeight e τ x u v) +
        (∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ i.1.2, pairWeight e τ x u v) -
      ((∑ᶠ u ∈ i.1.1, ∑ᶠ v ∈ i.1.1, pairWeight e τ x u v) +
        (∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ i.1.1, pairWeight e τ x u v)) =
      (∑ᶠ u ∈ i.1.2, ∑ᶠ v ∈ i.1.2, pairWeight e τ x u v) -
        (∑ᶠ u ∈ i.1.1, ∑ᶠ v ∈ i.1.1, pairWeight e τ x u v) := by ring
  rw [hsub, finsum_pairWeight_sq_eq he.1, finsum_pairWeight_sq_eq he.1]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [maximalPairwiseMatrix_apply, sub_mul]

private lemma exists_nonneg_mulVec_pos_or_single_support {I : Type*} [Fintype I] [Nonempty I]
    (M : Matrix I I ℝ)
    (hdiag : ∀ i : I, Matrix.transposeSymmPart M i i = 0)
    (hpos : ∀ i j : I, i ≠ j → 0 < Matrix.transposeSymmPart M i j) :
    ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ((∀ i, 0 < (M *ᵥ x) i) ∨
        ∃ i₀ : I, (∀ j, j ≠ i₀ → x j = 0) ∧ ∀ j, j ≠ i₀ → 0 < (M *ᵥ x) j) := by
  classical
  let K' : Matrix I I ℝ := Matrix.transposeSymmPart M
  let K : Matrix I I ℝ := Matrix.transposeSkewPart M
  obtain ⟨x, hKx, hx, hxpos⟩ :=
    Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg
      (M := K) (Matrix.transpose_transposeSkewPart M)
  have hex_pos : ∃ i₀ : I, 0 < x i₀ := by
    by_contra! hall
    have hx0 : x = 0 := funext fun i ↦ le_antisymm (hall i) (hx i)
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hi₀ := hxpos i₀
    simp [hx0] at hi₀
  obtain ⟨i₀, hxi₀⟩ := hex_pos
  have hM_decomp : ∀ j : I, (M *ᵥ x) j = (K *ᵥ x) j + (K' *ᵥ x) j := fun j ↦ by
    have hadd : K + K' = M := Matrix.transposeSkewPart_add_transposeSymmPart M
    rw [← hadd, Matrix.add_mulVec, Pi.add_apply]
  refine ⟨x, hx, ?_⟩
  by_cases htwo : ∃ i₁ : I, i₁ ≠ i₀ ∧ 0 < x i₁
  · obtain ⟨i₁, hi₁_ne, hxi₁⟩ := htwo
    left
    intro j
    have hK'_nonneg : ∀ l : I, 0 ≤ K' j l * x l := fun l ↦ by
      by_cases hjl : j = l
      · subst hjl
        rw [show K' j j = Matrix.transposeSymmPart M j j from rfl, hdiag j, zero_mul]
      · exact mul_nonneg (hpos j l hjl).le (hx l)
    have hK'_pos : 0 < (K' *ᵥ x) j := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_pos' (fun l _ ↦ hK'_nonneg l) ?_
      by_cases hji₀ : j = i₀
      · subst hji₀
        exact ⟨i₁, Finset.mem_univ i₁, mul_pos (hpos j i₁ hi₁_ne.symm) hxi₁⟩
      · exact ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos j i₀ hji₀) hxi₀⟩
    rw [hM_decomp j]
    exact add_pos_of_nonneg_of_pos (hKx j) hK'_pos
  · push Not at htwo
    have hx_zero : ∀ l : I, l ≠ i₀ → x l = 0 := fun l hl ↦ le_antisymm (htwo l hl) (hx l)
    right
    refine ⟨i₀, hx_zero, fun j hj ↦ ?_⟩
    have hK'j : (K' *ᵥ x) j = K' j i₀ * x i₀ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_single i₀ (fun l _ hl ↦ by rw [hx_zero l hl, mul_zero])
        (fun habs ↦ (habs (Finset.mem_univ i₀)).elim)
    have hK'_pos : 0 < (K' *ᵥ x) j := by
      rw [hK'j]
      exact mul_pos (hpos j i₀ hj) hxi₀
    rw [hM_decomp j]
    exact add_pos_of_nonneg_of_pos (hKx j) hK'_pos

/-- Existence of a nonnegative real weight function deciding all maximal elements of an
`r`-profile in a finite pairwise weighting `(V, e)`. -/
theorem exists_real_weight_decider_of_isPairwiseProfile [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) :
    ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧
      ∀ s : Set V × Set V, IsMaximalSep τ s → ∑ᶠ u ∈ s.1, w u < ∑ᶠ u ∈ s.2, w u := by
  classical
  let I := {s : Set V × Set V // IsMaximalSep τ s}
  have : Fintype I := Fintype.ofFinite I
  by_cases hneI : Nonempty I
  · have hdiag : ∀ i : I, Matrix.transposeSymmPart (maximalPairwiseMatrix e τ) i i = 0 :=
      fun i ↦ by
        rw [Matrix.transposeSymmPart_apply, maximalPairwiseMatrix_diag hτ, add_zero,
          mul_zero]
    have hpos : ∀ i j : I, i ≠ j →
        0 < Matrix.transposeSymmPart (maximalPairwiseMatrix e τ) i j := fun i j hne ↦ by
      rw [Matrix.transposeSymmPart_apply]
      exact mul_pos (by norm_num) (maximalPairwiseMatrix_add_transpose_pos_of_ne he hτ hne)
    obtain ⟨x, hx_nonneg, hcase⟩ :=
      exists_nonneg_mulVec_pos_or_single_support (maximalPairwiseMatrix e τ) hdiag hpos
    let w₀ : V → ℝ := pairVertexWeight e τ x
    have hw₀_nonneg : ∀ v : V, 0 ≤ w₀ v := pairVertexWeight_nonneg he.2 τ hx_nonneg
    rcases hcase with hall | ⟨i₀, hx_zero, hpos_ne⟩
    · refine ⟨w₀, hw₀_nonneg, fun s hs ↦ ?_⟩
      let i : I := ⟨s, hs⟩
      have hmul : 0 < ((maximalPairwiseMatrix e τ) *ᵥ x) i := hall i
      have hdiff := finsum_pairVertexWeight_sub_eq_two_mul_mulVec he hτ x i
      change ∑ᶠ u ∈ i.1.1, w₀ u < ∑ᶠ u ∈ i.1.2, w₀ u
      linarith
    · have hw₀_pos_ne : ∀ j : I, j ≠ i₀ →
          0 < ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u := fun j hj ↦ by
        have hdiff := finsum_pairVertexWeight_sub_eq_two_mul_mulVec he hτ x j
        have hmul : 0 < ((maximalPairwiseMatrix e τ) *ᵥ x) j := hpos_ne j hj
        change 0 < ∑ᶠ u ∈ j.1.2, pairVertexWeight e τ x u - ∑ᶠ u ∈ j.1.1, pairVertexWeight e τ x u
        linarith
      have hw₀_eq_i₀ : ∑ᶠ u ∈ i₀.1.2, w₀ u - ∑ᶠ u ∈ i₀.1.1, w₀ u = 0 := by
        have hdiff := finsum_pairVertexWeight_sub_eq_two_mul_mulVec he hτ x i₀
        have hmul0 : ((maximalPairwiseMatrix e τ) *ᵥ x) i₀ = 0 := by
          rw [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single i₀ (fun l _ hl ↦ by rw [hx_zero l hl, mul_zero])
            (fun habs ↦ (habs (Finset.mem_univ i₀)).elim)]
          change maximalPairwiseMatrix e τ i₀ i₀ * x i₀ = 0
          rw [maximalPairwiseMatrix_diag hτ, zero_mul]
        change ∑ᶠ u ∈ i₀.1.2, pairVertexWeight e τ x u - ∑ᶠ u ∈ i₀.1.1, pairVertexWeight e τ x u = 0
        rw [hdiff, hmul0, mul_zero]
      obtain ⟨v₀, hv₀B⟩ := hτ.right_nonempty i₀.2.mem
      have hv₀A : v₀ ∉ i₀.1.1 := (hτ.isBipartition i₀.2.mem).mem_right_iff.mp hv₀B
      let J : Finset I := Finset.univ.erase i₀
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧
          ∀ j : I, j ≠ i₀ → ε < ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u := by
        by_cases hJ : J.Nonempty
        · let m : ℝ := J.inf' hJ fun j ↦ ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u
          have hm_pos : 0 < m :=
            (Finset.lt_inf'_iff hJ).mpr fun j hj ↦ hw₀_pos_ne j (Finset.ne_of_mem_erase hj)
          refine ⟨m / 2, half_pos hm_pos, fun j hj ↦ ?_⟩
          have hm_le : m ≤ ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u :=
            Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          linarith
        · exact ⟨1, zero_lt_one, fun j hj ↦
            (hJ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).elim⟩
      obtain ⟨ε, hε_pos, hε_lt⟩ := hex_eps
      let w : V → ℝ := fun v ↦ w₀ v + if v = v₀ then ε else 0
      have hw_nonneg : ∀ v : V, 0 ≤ w v := fun v ↦ by
        refine add_nonneg (hw₀_nonneg v) ?_
        split_ifs
        · exact hε_pos.le
        · exact le_rfl
      have hw_sum : ∀ S : Set V,
          ∑ᶠ u ∈ S, w u = (∑ᶠ u ∈ S, w₀ u) + if v₀ ∈ S then ε else 0 := fun S ↦ by
        rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S),
          finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S)]
        change ∑ u ∈ (Set.toFinite S).toFinset, (w₀ u + if u = v₀ then ε else 0) = _
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq']
        simp
      refine ⟨w, hw_nonneg, fun s hs ↦ ?_⟩
      let j : I := ⟨s, hs⟩
      change ∑ᶠ u ∈ j.1.1, w u < ∑ᶠ u ∈ j.1.2, w u
      rw [hw_sum j.1.1, hw_sum j.1.2]
      by_cases hj : j = i₀
      · rw [hj]
        have hA : (if v₀ ∈ i₀.1.1 then ε else 0) = 0 := by simp [hv₀A]
        have hB : (if v₀ ∈ i₀.1.2 then ε else 0) = ε := by simp [hv₀B]
        rw [hA, hB, add_zero]
        linarith
      · have hlt_j := hε_lt j hj
        have h1 : (if v₀ ∈ j.1.1 then ε else 0) ≤ ε := by
          split_ifs
          · exact le_rfl
          · exact hε_pos.le
        have h2 : 0 ≤ (if v₀ ∈ j.1.2 then ε else 0) := by
          split_ifs
          · exact hε_pos.le
          · exact le_rfl
        linarith
  · exact ⟨0, fun _ ↦ le_rfl, fun s hs ↦ (hneI ⟨⟨s, hs⟩⟩).elim⟩

/-- **Theorem 7** (`weighted-deciders-journal.tex`, weighted deciders for pairwise weightings):
for every `r`-profile `τ` in a finite pairwise weighting `(V, e)`, there exists `w : V → ℕ` such
that a bipartition `(A, B)` of `V` of order `< r` lies in `τ` if and only if `w(A) < w(B)`. -/
theorem exists_nat_weight_decider_of_isPairwiseProfile [Finite V] {e : V → V → ℝ}
    (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, IsBipartition A B → pairwiseCutOrder e A B < r →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  classical
  obtain ⟨wReal, hwReal_nonneg, hwReal_max⟩ :=
    exists_real_weight_decider_of_isPairwiseProfile he hτ
  have hwReal_mem : ∀ ⦃p : Set V × Set V⦄, p ∈ τ →
      ∑ᶠ u ∈ p.1, wReal u < ∑ᶠ u ∈ p.2, wReal u := by
    intro p hp
    obtain ⟨m, hm_max, hle⟩ := exists_isMaximalSep_tsepLe hp
    have h1 : ∑ᶠ u ∈ p.1, wReal u ≤ ∑ᶠ u ∈ m.1, wReal u := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite p.1),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite m.1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (hle.1 ((Set.Finite.mem_toFinset _).mp hx)))
        fun _ _ _ ↦ hwReal_nonneg _
    have h2 : ∑ᶠ u ∈ m.2, wReal u ≤ ∑ᶠ u ∈ p.2, wReal u := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite m.2),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite p.2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (hle.2 ((Set.Finite.mem_toFinset _).mp hx)))
        fun _ _ _ ↦ hwReal_nonneg _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hwReal_max m hm_max) h2)
  obtain ⟨wNat, hwNat_mem⟩ :=
    exists_nat_weight_of_real_nonneg_strict_ineq hwReal_nonneg hwReal_mem
  refine ⟨wNat, fun A B hbip hord ↦ ⟨fun hAB ↦ hwNat_mem hAB, fun hlt ↦ ?_⟩⟩
  rcases hτ.2.1 A B hbip hord with hAB | hBA
  · exact hAB
  · exact (lt_asymm hlt (hwNat_mem hBA)).elim

/-- `Finset`-sum formulation of Theorem 7 for `[Fintype V]`. -/
theorem exists_nat_weight_decider_finset_of_isPairwiseProfile [Fintype V] [DecidableEq V]
    {e : V → V → ℝ} (he : IsPairwiseWeighting e) {r : ℝ} {τ : Set (Set V × Set V)}
    (hτ : IsPairwiseProfile e r τ) :
    ∃ w : V → ℕ, ∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ →
      pairwiseCutOrder e (A : Set V) (B : Set V) < r →
      (((A : Set V), (B : Set V)) ∈ τ ↔ ∑ u ∈ A, w u < ∑ u ∈ B, w u) := by
  obtain ⟨w, hw⟩ := exists_nat_weight_decider_of_isPairwiseProfile he hτ
  refine ⟨w, fun A B hdisj hunion hord ↦ ?_⟩
  have hbip : IsBipartition (A : Set V) (B : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, ?_⟩
    rw [← Finset.coe_union, hunion, Finset.coe_univ]
  simpa only [finsum_mem_coe_finset] using hw (A : Set V) (B : Set V) hbip hord

end PairwiseDeciders

/-! ### 3. Finite multigraph edge-tangles and Theorem 6 -/

section GraphEdgeTangles

variable {V E : Type*}

/-- An *(edge) cut* of a multigraph `G : Graph V E` is a bipartition `(A, B)` of `G.vertexSet`. -/
@[expose] def IsGraphEdgeCut (G : Graph V E) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = G.vertexSet

/-- The set of edges of `G` incident with vertices in both `A` and `B`. -/
@[expose] def graphCutEdgeSet (G : Graph V E) (A B : Set V) : Set E :=
  {f ∈ G.edgeSet | (∃ u ∈ A, G.Inc f u) ∧ (∃ v ∈ B, G.Inc f v)}

/-- The set of edges of `G` incident with at least one vertex in `B`. -/
@[expose] def graphIncidentEdgeSet (G : Graph V E) (B : Set V) : Set E :=
  {f ∈ G.edgeSet | ∃ v ∈ B, G.Inc f v}

/-- A *`k`-edge-tangle* of a multigraph `G : Graph V E` is a set `τ` orienting every edge cut of
order `< k` (uniquely, by the triple-intersection axiom), having no triple with empty intersection
of their right sides `B₁ ∩ B₂ ∩ B₃`, and containing no cut `(A, B)` whose right side `B` is
incident with fewer than `k` edges of `G`. -/
@[expose] def IsGraphEdgeTangle (G : Graph V E) (k : ℕ)
    (τ : Set (Set V × Set V)) : Prop :=
  (∀ ⦃p : Set V × Set V⦄, p ∈ τ →
    IsGraphEdgeCut G p.1 p.2 ∧ (graphCutEdgeSet G p.1 p.2).encard < k) ∧
  (∀ A B : Set V, IsGraphEdgeCut G A B → (graphCutEdgeSet G A B).encard < k →
    (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
  (∀ ⦃p₁ p₂ p₃ : Set V × Set V⦄, p₁ ∈ τ → p₂ ∈ τ → p₃ ∈ τ →
    (p₁.2 ∩ p₂.2 ∩ p₃.2).Nonempty) ∧
  (∀ ⦃p : Set V × Set V⦄, p ∈ τ → (k : ℕ∞) ≤ (graphIncidentEdgeSet G p.2).encard)

lemma IsGraphEdgeTangle.not_swap_mem {G : Graph V E} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsGraphEdgeTangle G k τ) {p : Set V × Set V} (hp : p ∈ τ) : p.swap ∉ τ := by
  intro hswap
  obtain ⟨x, ⟨hxB, hxA⟩, _⟩ := hτ.2.2.1 hp hswap hp
  exact Set.disjoint_left.mp (hτ.1 hp).1.1 hxA hxB

/-- Edge multiplicity between two vertices of `G.vertexSet`, viewed as a pairwise weighting. -/
@[expose] noncomputable def graphEdgeMultiplicity (G : Graph V E) (u v : G.vertexSet) : ℝ :=
  ({f ∈ G.edgeSet | G.IsLink f u.1 v.1}.ncard : ℝ)

lemma isPairwiseWeighting_graphEdgeMultiplicity (G : Graph V E) :
    IsPairwiseWeighting (graphEdgeMultiplicity G) := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ Nat.cast_nonneg _⟩
  unfold graphEdgeMultiplicity
  congr 2
  ext f
  simp [Graph.isLink_comm]

private lemma graphCutEdgeSet_eq_biUnion_isLink {G : Graph V E} {A B : Set G.vertexSet}
    (hdisj : Disjoint A B) :
    graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B) =
      ⋃ p ∈ A ×ˢ B, {f ∈ G.edgeSet | G.IsLink f p.1.1 p.2.1} := by
  ext f
  simp only [graphCutEdgeSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
    Set.mem_image, exists_prop]
  constructor
  · rintro ⟨hfE, ⟨u, ⟨u', hu', rfl⟩, hincu⟩, ⟨v, ⟨v', hv', rfl⟩, hincv⟩⟩
    have hne : u'.1 ≠ v'.1 := fun heq ↦
      Set.disjoint_left.mp hdisj hu' (Subtype.ext heq ▸ hv')
    obtain ⟨w, hlink⟩ := hincu
    have hvw : v'.1 = w := hincv.eq_of_isLink_of_ne_left hlink hne.symm
    exact ⟨(u', v'), ⟨hu', hv'⟩, hfE, hvw ▸ hlink⟩
  · rintro ⟨⟨u', v'⟩, ⟨hu', hv'⟩, hfE, hlink⟩
    exact ⟨hfE, ⟨u'.1, ⟨u', hu', rfl⟩, hlink.inc_left⟩, ⟨v'.1, ⟨v', hv', rfl⟩, hlink.inc_right⟩⟩

private lemma pairwiseCutOrder_graphEdgeMultiplicity_eq {G : Graph V E}
    (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    {A B : Set G.vertexSet} (hdisj : Disjoint A B) :
    pairwiseCutOrder (graphEdgeMultiplicity G) A B =
      ((graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B)).ncard : ℝ) := by
  classical
  have : Finite G.vertexSet := hV.to_subtype
  have hfinA : A.Finite := Set.toFinite A
  have hfinB : B.Finite := Set.toFinite B
  let sA : Finset G.vertexSet := hfinA.toFinset
  let sB : Finset G.vertexSet := hfinB.toFinset
  let S : G.vertexSet × G.vertexSet → Finset E := fun p ↦
    (hE.subset (fun _ hf ↦ hf.1) : {f ∈ G.edgeSet | G.IsLink f p.1.1 p.2.1}.Finite).toFinset
  have hS_disj : Set.PairwiseDisjoint (↑(sA ×ˢ sB) : Set (G.vertexSet × G.vertexSet)) S := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (S p₁) (S p₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hlink₁ : G.IsLink f p₁.1.1 p₁.2.1 := ((Set.Finite.mem_toFinset _).mp hf₁).2
    have hlink₂ : G.IsLink f p₂.1.1 p₂.2.1 := ((Set.Finite.mem_toFinset _).mp hf₂).2
    have hp₁A : p₁.1 ∈ A := (Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp₁).1
    have hp₁B : p₁.2 ∈ B := (Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp₁).2
    have hp₂A : p₂.1 ∈ A := (Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp₂).1
    have hp₂B : p₂.2 ∈ B := (Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp₂).2
    rcases hlink₁.eq_and_eq_or_eq_and_eq hlink₂ with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · exact Set.disjoint_left.mp hdisj hp₁A (Subtype.ext h1 ▸ hp₂B)
  have hcut_fin : (graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B)).Finite :=
    hE.subset fun _ hf ↦ hf.1
  have hcut_eq : hcut_fin.toFinset = (sA ×ˢ sB).biUnion S := by
    ext f
    rw [Set.Finite.mem_toFinset, graphCutEdgeSet_eq_biUnion_isLink hdisj,
      Finset.mem_biUnion, Set.mem_iUnion₂]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, hf⟩
      exact ⟨p, Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hpA,
        (Set.Finite.mem_toFinset _).mpr hpB⟩, (Set.Finite.mem_toFinset _).mpr hf⟩
    · rintro ⟨p, hp, hf⟩
      exact ⟨p, ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp).1,
        (Set.Finite.mem_toFinset _).mp (Finset.mem_product.mp hp).2⟩,
        (Set.Finite.mem_toFinset _).mp hf⟩
  have hcard : (graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B)).ncard =
      ∑ p ∈ sA ×ˢ sB, (S p).card := by
    rw [Set.ncard_eq_toFinset_card _ hcut_fin, hcut_eq, Finset.card_biUnion hS_disj]
  rw [pairwiseCutOrder_eq_sum, hcard, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold graphEdgeMultiplicity
  have hfin_uv : {f ∈ G.edgeSet | G.IsLink f u.1 v.1}.Finite := hE.subset fun _ hf ↦ hf.1
  rw [Set.ncard_eq_toFinset_card _ hfin_uv]

/-- Every `k`-edge-tangle of a finite multigraph `G` induces a `k`-profile in the pairwise
weighting `(G.vertexSet, graphEdgeMultiplicity G)`. -/
theorem isPairwiseProfile_of_isGraphEdgeTangle {G : Graph V E}
    (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite) {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : IsGraphEdgeTangle G k τ) :
    IsPairwiseProfile (graphEdgeMultiplicity G) (k : ℝ)
      {p : Set G.vertexSet × Set G.vertexSet | (Subtype.val '' p.1, Subtype.val '' p.2) ∈ τ} := by
  have hbip_iff : ∀ A B : Set G.vertexSet,
      IsBipartition A B ↔ IsGraphEdgeCut G (Subtype.val '' A) (Subtype.val '' B) := by
    intro A B
    constructor
    · rintro ⟨hd, hu⟩
      refine ⟨Set.disjoint_image_of_injective Subtype.val_injective hd, ?_⟩
      rw [← Set.image_union, hu, Set.image_univ, Subtype.range_coe]
    · rintro ⟨hd, hu⟩
      refine ⟨?_, ?_⟩
      · exact Set.disjoint_left.mpr fun x hxA hxB ↦
          Set.disjoint_left.mp hd ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
      · ext x
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        have hx : x.1 ∈ Subtype.val '' A ∪ Subtype.val '' B := by rw [hu]; exact x.2
        rcases hx with ⟨y, hy, heq⟩ | ⟨y, hy, heq⟩
        · exact .inl (Subtype.ext heq ▸ hy)
        · exact .inr (Subtype.ext heq ▸ hy)
  have hord_iff : ∀ A B : Set G.vertexSet, Disjoint A B →
      (pairwiseCutOrder (graphEdgeMultiplicity G) A B < (k : ℝ) ↔
        (graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B)).encard < (k : ℕ∞)) := by
    intro A B hd
    rw [pairwiseCutOrder_graphEdgeMultiplicity_eq hV hE hd, Nat.cast_lt]
    have hfin : (graphCutEdgeSet G (Subtype.val '' A) (Subtype.val '' B)).Finite :=
      hE.subset fun _ hf ↦ hf.1
    rw [← hfin.cast_ncard_eq, Nat.cast_lt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hcut := (hτ.1 hp).1
    have hbip : IsBipartition p.1 p.2 := (hbip_iff p.1 p.2).mpr hcut
    exact ⟨hbip, (hord_iff p.1 p.2 hbip.1).mpr (hτ.1 hp).2⟩
  · intro A B hbip hord
    exact hτ.2.1 (Subtype.val '' A) (Subtype.val '' B) ((hbip_iff A B).mp hbip)
      ((hord_iff A B hbip.1).mp hord)
  · intro huniv
    have hinc : graphIncidentEdgeSet G (Subtype.val '' (∅ : Set G.vertexSet)) = ∅ := by
      ext f; simp [graphIncidentEdgeSet]
    have hge := hτ.2.2.2 huniv
    rw [hinc, Set.encard_empty] at hge
    have hk0 : k = 0 := by simpa using hge
    have hlt := (hτ.1 huniv).2
    rw [hk0] at hlt
    exact not_lt_zero hlt
  · intro p q hp hq hpq
    obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := hτ.2.2.1 hp hq hpq
    rcases hv1 with ⟨x1, hx1, rfl⟩
    rcases hv2 with ⟨x2, hx2, hx2eq⟩
    rcases hv3 with ⟨x3, hx3A | hx3C, hx3eq⟩
    · have h13 : x1 = x3 := Subtype.ext hx3eq.symm
      exact Set.disjoint_left.mp (hτ.1 hp).1.1 ⟨x3, hx3A, rfl⟩ ⟨x1, hx1, h13 ▸ rfl⟩
    · have h23 : x2 = x3 := Subtype.ext (hx2eq.trans hx3eq.symm)
      exact Set.disjoint_left.mp (hτ.1 hq).1.1 ⟨x3, hx3C, rfl⟩ ⟨x2, hx2, h23 ▸ rfl⟩

/-- **Theorem 6** (`weighted-deciders-journal.tex`, weighted deciders for multigraph edge-tangles):
for every `k`-edge-tangle `τ` of a finite multigraph `G = (V, E)`, there exists `w : V → ℕ` such
that an edge cut `(A, B)` of `G` of order `< k` lies in `τ` if and only if `w(A) < w(B)`. -/
theorem exists_nat_weight_decider_of_graph_isEdgeTangle {G : Graph V E}
    (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite) {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : IsGraphEdgeTangle G k τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, IsGraphEdgeCut G A B →
      (graphCutEdgeSet G A B).encard < k →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  classical
  have : Finite G.vertexSet := hV.to_subtype
  have hprof := isPairwiseProfile_of_isGraphEdgeTangle hV hE hτ
  obtain ⟨wSub, hwSub⟩ := exists_nat_weight_decider_of_isPairwiseProfile
    (isPairwiseWeighting_graphEdgeMultiplicity G) hprof
  let w : V → ℕ := fun v ↦ if hv : v ∈ G.vertexSet then wSub ⟨v, hv⟩ else 0
  have hsum_img : ∀ S : Set G.vertexSet, ∑ᶠ u ∈ Subtype.val '' S, w u = ∑ᶠ u ∈ S, wSub u := by
    intro S
    rw [finsum_mem_eq_finite_toFinset_sum _ ((Set.toFinite S).image Subtype.val),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S)]
    have himg : ((Set.toFinite S).image Subtype.val).toFinset =
        (Set.toFinite S).toFinset.image Subtype.val := by
      ext x; simp
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [w, u.2]
  refine ⟨w, fun A B hcut hord ↦ ?_⟩
  let A' : Set G.vertexSet := Subtype.val ⁻¹' A
  let B' : Set G.vertexSet := Subtype.val ⁻¹' B
  have hA_sub : A ⊆ G.vertexSet := by rw [← hcut.2]; exact Set.subset_union_left
  have hB_sub : B ⊆ G.vertexSet := by rw [← hcut.2]; exact Set.subset_union_right
  have hA_img : Subtype.val '' A' = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hA_sub hx⟩, hx, rfl⟩
  have hB_img : Subtype.val '' B' = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hB_sub hx⟩, hx, rfl⟩
  have hbip : IsBipartition A' B' := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hcut.1 hxA hxB, ?_⟩
    ext x
    have hx : x.1 ∈ A ∪ B := by rw [hcut.2]; exact x.2
    simpa [A', B'] using hx
  have hord' : pairwiseCutOrder (graphEdgeMultiplicity G) A' B' < (k : ℝ) := by
    rw [pairwiseCutOrder_graphEdgeMultiplicity_eq hV hE hbip.1, hA_img, hB_img, Nat.cast_lt]
    have hfin : (graphCutEdgeSet G A B).Finite := hE.subset fun _ hf ↦ hf.1
    rw [← hfin.cast_ncard_eq, Nat.cast_lt] at hord
    exact hord
  have hiff := hwSub A' B' hbip hord'
  rw [← hA_img, ← hB_img, hsum_img A', hsum_img B']
  exact hiff

/-- Specialization of Theorem 6 to finite simple graphs via `Graph.ofSimpleGraph`. -/
theorem exists_nat_weight_decider_of_simpleGraph_isEdgeTangle [Finite V]
    {G : _root_.SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsGraphEdgeTangle (Graph.ofSimpleGraph G) k τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, IsGraphEdgeCut (Graph.ofSimpleGraph G) A B →
      (graphCutEdgeSet (Graph.ofSimpleGraph G) A B).encard < k →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) :=
  exists_nat_weight_decider_of_graph_isEdgeTangle
    (Set.toFinite _) (Set.toFinite _) hτ

end GraphEdgeTangles

/-! ### 4. Non-degenerate Section 3 witnesses -/

section Section3Witnesses

/-- A 4-vertex finite multigraph with doubled `K₄` edges plus a loop at vertex `0` (13 edges total):
edges `0..11` are two parallel copies of each pair in `K₄`, and edge `12` is a loop at `0`. -/
@[expose] def doubledK4Endpoints : Fin 13 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 1)
  | 2 => (0, 2) | 3 => (0, 2)
  | 4 => (0, 3) | 5 => (0, 3)
  | 6 => (1, 2) | 7 => (1, 2)
  | 8 => (1, 3) | 9 => (1, 3)
  | 10 => (2, 3) | 11 => (2, 3)
  | 12 => (0, 0)

/-- The concrete finite multigraph `doubledK4Graph : Graph (Fin 4) (Fin 13)` with both parallel
edges and a loop. -/
@[expose] def doubledK4Graph : Graph (Fin 4) (Fin 13) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = (doubledK4Endpoints e).1 ∧ v = (doubledK4Endpoints e).2) ∨
    (u = (doubledK4Endpoints e).2 ∧ v = (doubledK4Endpoints e).1)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(doubledK4Endpoints e).1, (doubledK4Endpoints e).2, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The `7`-edge-tangle on `doubledK4Graph` orienting all cuts of size `(0, 4)` and `(1, 3)` toward
the larger side. -/
@[expose] def doubledK4EdgeTangle : Set (Set (Fin 4) × Set (Fin 4)) :=
  {p | IsGraphEdgeCut doubledK4Graph p.1 p.2 ∧ p.1.ncard ≤ 1}

private lemma doubledK4_cut_card (sA : Finset (Fin 4)) :
    (Finset.univ.filter (fun e : Fin 13 ↦
      ((doubledK4Endpoints e).1 ∈ sA ∧ (doubledK4Endpoints e).2 ∈ Finset.univ \ sA) ∨
      ((doubledK4Endpoints e).2 ∈ sA ∧ (doubledK4Endpoints e).1 ∈ Finset.univ \ sA))).card =
    2 * sA.card * (Finset.univ \ sA).card := by
  revert sA
  decide

private lemma doubledK4_inc_card (sA : Finset (Fin 4)) (h : sA.card ≤ 1) :
    7 ≤ (Finset.univ.filter (fun e : Fin 13 ↦
      (doubledK4Endpoints e).1 ∈ Finset.univ \ sA ∨
      (doubledK4Endpoints e).2 ∈ Finset.univ \ sA)).card := by
  revert h
  revert sA
  decide

private lemma doubledK4Graph_cut_order_eq (A B : Set (Fin 4))
    (hcut : IsGraphEdgeCut doubledK4Graph A B) :
    (graphCutEdgeSet doubledK4Graph A B).ncard = 2 * A.ncard * B.ncard := by
  classical
  have hbip : IsBipartition A B := ⟨hcut.1, hcut.2⟩
  let sA : Finset (Fin 4) := A.toFinset
  let sB : Finset (Fin 4) := B.toFinset
  have hsB : sB = Finset.univ \ sA := by
    ext x
    simp only [sA, sB, Set.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      hbip.mem_right_iff]
  have hcut_fin : (graphCutEdgeSet doubledK4Graph A B).toFinset =
      Finset.univ.filter (fun e : Fin 13 ↦
        ((doubledK4Endpoints e).1 ∈ sA ∧ (doubledK4Endpoints e).2 ∈ sB) ∨
        ((doubledK4Endpoints e).2 ∈ sA ∧ (doubledK4Endpoints e).1 ∈ sB)) := by
    ext e
    rw [Set.mem_toFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, sA, sB, Set.mem_toFinset]
    constructor
    · rintro ⟨-, ⟨u, huA, ⟨u', hu'⟩⟩, ⟨v, hvB, ⟨v', hv'⟩⟩⟩
      rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Set.disjoint_left.mp hcut.1 huA (h1 ▸ hvB)).elim
      · exact .inl ⟨huA, h1 ▸ hvB⟩
      · exact .inr ⟨huA, h1 ▸ hvB⟩
      · exact (Set.disjoint_left.mp hcut.1 huA (h1 ▸ hvB)).elim
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨trivial, ⟨_, h1, _, .inl ⟨rfl, rfl⟩⟩, ⟨_, h2, _, .inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨trivial, ⟨_, h1, _, .inr ⟨rfl, rfl⟩⟩, ⟨_, h2, _, .inl ⟨rfl, rfl⟩⟩⟩
  rw [Set.ncard_eq_toFinset_card', hcut_fin, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card']
  change (Finset.univ.filter (fun e : Fin 13 ↦
      ((doubledK4Endpoints e).1 ∈ sA ∧ (doubledK4Endpoints e).2 ∈ sB) ∨
      ((doubledK4Endpoints e).2 ∈ sA ∧ (doubledK4Endpoints e).1 ∈ sB))).card =
    2 * sA.card * sB.card
  rw [hsB]
  exact doubledK4_cut_card sA

private lemma doubledK4Graph_incident_ge_seven (A B : Set (Fin 4))
    (hcut : IsGraphEdgeCut doubledK4Graph A B) (hA : A.ncard ≤ 1) :
    7 ≤ (graphIncidentEdgeSet doubledK4Graph B).ncard := by
  classical
  have hbip : IsBipartition A B := ⟨hcut.1, hcut.2⟩
  let sA : Finset (Fin 4) := A.toFinset
  let sB : Finset (Fin 4) := B.toFinset
  have hsB : sB = Finset.univ \ sA := by
    ext x
    simp only [sA, sB, Set.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      hbip.mem_right_iff]
  have hsA_le : sA.card ≤ 1 := by simpa [sA, Set.ncard_eq_toFinset_card'] using hA
  have hinc_fin : (graphIncidentEdgeSet doubledK4Graph B).toFinset =
      Finset.univ.filter (fun e : Fin 13 ↦
        (doubledK4Endpoints e).1 ∈ sB ∨ (doubledK4Endpoints e).2 ∈ sB) := by
    ext e
    rw [Set.mem_toFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, sB, Set.mem_toFinset]
    constructor
    · rintro ⟨-, v, hvB, w, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact .inl hvB
      · exact .inr hvB
    · rintro (h1 | h2)
      · exact ⟨trivial, _, h1, _, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨trivial, _, h2, _, .inr ⟨rfl, rfl⟩⟩
  rw [Set.ncard_eq_toFinset_card', hinc_fin]
  change 7 ≤ (Finset.univ.filter (fun e : Fin 13 ↦
    (doubledK4Endpoints e).1 ∈ sB ∨ (doubledK4Endpoints e).2 ∈ sB)).card
  rw [hsB]
  exact doubledK4_inc_card sA hsA_le

/-- `doubledK4EdgeTangle` is a genuine `7`-edge-tangle of the finite multigraph `doubledK4Graph`
(which has both parallel edges and a loop). -/
theorem isGraphEdgeTangle_doubledK4EdgeTangle :
    IsGraphEdgeTangle doubledK4Graph 7 doubledK4EdgeTangle := by
  have hfin_cut : ∀ A B : Set (Fin 4), (graphCutEdgeSet doubledK4Graph A B).Finite :=
    fun _ _ ↦ Set.toFinite _
  have hfin_inc : ∀ B : Set (Fin 4), (graphIncidentEdgeSet doubledK4Graph B).Finite :=
    fun _ ↦ Set.toFinite _
  have hsum4 : ∀ A B : Set (Fin 4), IsGraphEdgeCut doubledK4Graph A B →
      A.ncard + B.ncard = 4 := fun A B hcut ↦ by
    rw [← Set.ncard_union_eq hcut.1 (Set.toFinite A) (Set.toFinite B), hcut.2]
    change (Set.univ : Set (Fin 4)).ncard = 4
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [← (hfin_cut p.1 p.2).cast_ncard_eq, Nat.cast_lt, doubledK4Graph_cut_order_eq p.1 p.2 hp.1]
    have h4 := hsum4 p.1 p.2 hp.1
    have hle := hp.2
    nlinarith
  · intro A B hcut hord
    rw [← (hfin_cut A B).cast_ncard_eq, Nat.cast_lt, doubledK4Graph_cut_order_eq A B hcut] at hord
    have h4 := hsum4 A B hcut
    by_cases hA : A.ncard ≤ 1
    · exact .inl ⟨hcut, hA⟩
    · have hB : B.ncard ≤ 1 := by nlinarith
      exact .inr ⟨⟨hcut.1.symm, by rw [Set.union_comm, hcut.2]⟩, hB⟩
  · intro p₁ p₂ p₃ h₁ h₂ h₃
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hunion : p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      have hb1 : x ∈ p₁.2 :=
        (IsBipartition.mem_right_iff (A := p₁.1) (B := p₁.2) ⟨h₁.1.1, h₁.1.2⟩).mpr hnot.1.1
      have hb2 : x ∈ p₂.2 :=
        (IsBipartition.mem_right_iff (A := p₂.1) (B := p₂.2) ⟨h₂.1.1, h₂.1.2⟩).mpr hnot.1.2
      have hb3 : x ∈ p₃.2 :=
        (IsBipartition.mem_right_iff (A := p₃.1) (B := p₃.2) ⟨h₃.1.1, h₃.1.2⟩).mpr hnot.2
      have hx : x ∈ p₁.2 ∩ p₂.2 ∩ p₃.2 := ⟨⟨hb1, hb2⟩, hb3⟩
      rw [hemp] at hx
      exact hx
    have hle1 : (p₁.1 ∪ p₂.1 ∪ p₃.1).ncard ≤ (p₁.1 ∪ p₂.1).ncard + p₃.1.ncard :=
      Set.ncard_union_le _ _
    have hle2 : (p₁.1 ∪ p₂.1).ncard ≤ p₁.1.ncard + p₂.1.ncard :=
      Set.ncard_union_le _ _
    have h4 : (p₁.1 ∪ p₂.1 ∪ p₃.1).ncard = 4 := by
      rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := h₁.2
    have := h₂.2
    have := h₃.2
    omega
  · intro p hp
    rw [← (hfin_inc p.2).cast_ncard_eq, Nat.cast_le]
    exact doubledK4Graph_incident_ge_seven p.1 p.2 hp.1 hp.2

/-- Non-integer real pairwise weighting on `Fin 4`: `e(u, v) = 3/2` for `u ≠ v` and `0` on the
diagonal. -/
@[expose] noncomputable def halfIntWeighting (u v : Fin 4) : ℝ :=
  if u = v then 0 else (3 / 2 : ℝ)

lemma isPairwiseWeighting_halfIntWeighting : IsPairwiseWeighting halfIntWeighting := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
  · unfold halfIntWeighting
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  · unfold halfIntWeighting
    split_ifs <;> norm_num

/-- The `5`-profile on `(Fin 4, halfIntWeighting)`: cuts with `|A| ≤ 1` (order `0` or `9/2 < 5`,
whereas balanced `(2, 2)` cuts have order `6 ≥ 5`). -/
@[expose] def halfIntProfile : Set (Set (Fin 4) × Set (Fin 4)) :=
  {p | IsBipartition p.1 p.2 ∧ p.1.ncard ≤ 1}

lemma pairwiseCutOrder_halfIntWeighting_eq {A B : Set (Fin 4)} (h : IsBipartition A B) :
    pairwiseCutOrder halfIntWeighting A B = (3 / 2 : ℝ) * (A.ncard : ℝ) * (B.ncard : ℝ) := by
  rw [pairwiseCutOrder_eq_sum]
  have hdisj : ∀ u ∈ (Set.toFinite A).toFinset, ∀ v ∈ (Set.toFinite B).toFinset, u ≠ v := by
    intro u hu v hv heq
    exact Set.disjoint_left.mp h.1 ((Set.Finite.mem_toFinset _).mp hu)
      (heq ▸ (Set.Finite.mem_toFinset _).mp hv)
  have hsum :
      ∑ u ∈ (Set.toFinite A).toFinset, ∑ v ∈ (Set.toFinite B).toFinset, halfIntWeighting u v =
      ∑ u ∈ (Set.toFinite A).toFinset, ∑ v ∈ (Set.toFinite B).toFinset, (3 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp [halfIntWeighting, hdisj u hu v hv]
  rw [hsum]
  simp only [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  ring

/-- `halfIntProfile` is a genuine `5`-profile in the non-integer real pairwise weighting
`(Fin 4, halfIntWeighting)`. -/
theorem isPairwiseProfile_halfIntProfile :
    IsPairwiseProfile halfIntWeighting 5 halfIntProfile := by
  have hsum4 : ∀ A B : Set (Fin 4), IsBipartition A B → A.ncard + B.ncard = 4 := fun A B h ↦ by
    rw [← Set.ncard_union_eq h.1 (Set.toFinite A) (Set.toFinite B), h.2,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [pairwiseCutOrder_halfIntWeighting_eq hp.1]
    have h4 : (p.1.ncard : ℝ) + (p.2.ncard : ℝ) = 4 := by exact_mod_cast hsum4 p.1 p.2 hp.1
    have hle : (p.1.ncard : ℝ) ≤ 1 := by exact_mod_cast hp.2
    have hnn : (0 : ℝ) ≤ (p.1.ncard : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro A B hbip hord
    rw [pairwiseCutOrder_halfIntWeighting_eq hbip] at hord
    have h4 := hsum4 A B hbip
    by_cases hA : A.ncard ≤ 1
    · exact .inl ⟨hbip, hA⟩
    · have hB : B.ncard ≤ 1 := by
        by_contra hB
        have hA2 : (2 : ℝ) ≤ (A.ncard : ℝ) := by exact_mod_cast (show 2 ≤ A.ncard by omega)
        have hB2 : (2 : ℝ) ≤ (B.ncard : ℝ) := by exact_mod_cast (show 2 ≤ B.ncard by omega)
        nlinarith
      exact .inr ⟨hbip.symm, hB⟩
  · intro huniv
    have hle : (Set.univ : Set (Fin 4)).ncard ≤ 1 := huniv.2
    have h4 : (Set.univ : Set (Fin 4)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · intro p q hp hq hpq
    have hcard_le : (p.2 ∩ q.2).ncard ≤ 1 := hpq.2
    have hcompl : (p.2 ∩ q.2) ∪ (p.1 ∪ q.1) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true,
        hp.1.mem_right_iff, hq.1.mem_right_iff]
      tauto
    have hle1 : (Set.univ : Set (Fin 4)).ncard ≤ (p.2 ∩ q.2).ncard + (p.1 ∪ q.1).ncard := by
      rw [← hcompl]; exact Set.ncard_union_le _ _
    have hle2 : (p.1 ∪ q.1).ncard ≤ p.1.ncard + q.1.ncard := Set.ncard_union_le _ _
    have h4 : (Set.univ : Set (Fin 4)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := hp.2
    have := hq.2
    omega

/-- Two distinct `TSepLe`-maximal elements of `halfIntProfile` witnessing Lemma 8 directly. -/
theorem isMaximalSep_halfIntProfile_singleton (u : Fin 4) :
    IsMaximalSep halfIntProfile ({u}, ({u} : Set (Fin 4))ᶜ) := by
  have hbip : IsBipartition ({u} : Set (Fin 4)) ({u}ᶜ) :=
    ⟨disjoint_compl_right, Set.union_compl_self _⟩
  rw [isMaximalSep_iff]
  refine ⟨⟨hbip, by simp⟩, fun q hq hle ↦ ?_⟩
  have hsub : {u} ⊆ q.1 := hle.1
  have h1 : ({u} : Set (Fin 4)).ncard = 1 := Set.ncard_singleton u
  have hq1 : q.1.ncard ≤ 1 := hq.2
  have hge : 1 ≤ q.1.ncard := h1 ▸ Set.ncard_le_ncard hsub (Set.toFinite q.1)
  have heq1 : q.1 = {u} :=
    (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite q.1)).symm
  have heq2 : q.2 = ({u} : Set (Fin 4))ᶜ := by
    ext x
    rw [hq.1.mem_right_iff, heq1, Set.mem_compl_iff]
  exact Prod.ext heq1.symm heq2.symm

end Section3Witnesses

end Papers.arxiv_1811_06821
