module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Robert Johnson, Trevor Pinto, "The
   $Q_2$-Free Process in the Hypercube", arXiv:1804.09029v2, https://arxiv.org/abs/1804.09029,
   DOI: https://doi.org/10.37236/8864. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.Combinatorics.FreeProcess.Basic

/-!
# Squares, Copy Neighborhoods, and Incident-Pair Block Decompositions in the Hypercube

This module develops the combinatorial geometry of $2$-dimensional subcubes ($Q_2$) inside
`SimpleGraph.hypercubeGraph d` ($Q_d$) supporting the analysis of the $(Q_d, Q_2)$-free process in
Johnson and Pinto, *The $Q_2$-free process in the hypercube* (`arXiv:1804.09029v2`):
1. **Coordinate flips and incident edges**: `Papers.arxiv_1804_09029.hypercubeFlip`,
   `Papers.arxiv_1804_09029.hypercubeIncidentEdge`,
   `(hypercubeGraph d).edgeSet.ncard = d * 2 ^ (d - 1)`, and `d ≤ 1` Dirac collapse of
   `(hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)`.
2. **Classification of copies of $Q_2$ in $Q_d$**:
   `Papers.arxiv_1804_09029.hypercubeSquareOtherEdges`,
   `Papers.arxiv_1804_09029.hypercubeSquareEdges`,
   `Papers.arxiv_1804_09029.hypercubeSquareCopy`, and
   `Papers.arxiv_1804_09029.exists_hypercubeSquareEdges_of_copy`.
3. **Disjointness, overlap bound, and incident-pair $5$-edge block decomposition**:
   `Papers.arxiv_1804_09029.hypercubeSquareOtherMap`,
   `Papers.arxiv_1804_09029.hypercubeSquareNeighborhood` (`≤ 9 * d ^ 2` overlaps),
   `Papers.arxiv_1804_09029.IsHypercubeGoodEdge`, and
   `Papers.arxiv_1804_09029.hypercubeIncidentPairBlockMap`.

## Main declarations
* `Papers.arxiv_1804_09029.hypercubeFlip`, `Papers.arxiv_1804_09029.hypercubeIncidentEdge`,
  `Papers.arxiv_1804_09029.hypercubeIncidentEdge_eq_iff`,
  `Papers.arxiv_1804_09029.mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique`,
  `Papers.arxiv_1804_09029.ncard_edgeSet_hypercubeGraph`,
  `Papers.arxiv_1804_09029.free_hypercubeGraph_two_bot`,
  `Papers.arxiv_1804_09029.free_hypercubeGraph_two_of_le_one`,
  `Papers.arxiv_1804_09029.freeProcessLaw_hypercubeGraph_two_of_le_one`.
* `Papers.arxiv_1804_09029.hypercubeSquareOtherEdges`,
  `Papers.arxiv_1804_09029.hypercubeSquareEdges`,
  `Papers.arxiv_1804_09029.hypercubeSquareCopy`,
  `Papers.arxiv_1804_09029.exists_hypercubeSquareEdges_of_copy`,
  `Papers.arxiv_1804_09029.free_hypercubeGraph_two_iff`,
  `Papers.arxiv_1804_09029.hypercubeIncidentEdge_mem_hypercubeSquareEdges_iff`,
  `Papers.arxiv_1804_09029.hypercubeIncidentEdge_mem_image_copy_iff`.
* `Papers.arxiv_1804_09029.pairwiseDisjoint_hypercubeSquareOtherEdges`,
  `Papers.arxiv_1804_09029.hypercubeSquareOtherMap`,
  `Papers.arxiv_1804_09029.hypercubeSquareOtherMap_injective`,
  `Papers.arxiv_1804_09029.IsHypercubeGoodEdge`,
  `Papers.arxiv_1804_09029.isHypercubeGoodEdge_incidentEdge_iff`,
  `Papers.arxiv_1804_09029.hypercubeSquareNeighborhood`,
  `Papers.arxiv_1804_09029.card_hypercubeSquareNeighborhood`,
  `Papers.arxiv_1804_09029.card_filter_not_disjoint_hypercubeSquareNeighborhood_le`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairBlockMap`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairBlockMap_injective`,
  `Papers.arxiv_1804_09029.isHypercubeGoodEdge_incidentPair_iff`.

## Source correspondence
* `main.tex`:
  * Section 1 & Theorem 2: `ncard_edgeSet_hypercubeGraph`,
    `exists_hypercubeSquareEdges_of_copy`, `hypercubeIncidentEdge_mem_image_copy_iff`,
    `pairwiseDisjoint_hypercubeSquareOtherEdges`, `hypercubeSquareOtherMap`,
    `hypercubeSquareOtherMap_injective`, `IsHypercubeGoodEdge`,
    `isHypercubeGoodEdge_incidentEdge_iff`, `hypercubeSquareNeighborhood`,
    `isHypercubeGoodEdge_congr_hypercubeSquareNeighborhood`,
    `card_filter_not_disjoint_hypercubeSquareNeighborhood_le`.
  * Theorem 3: `hypercubeIncidentPairBlockMap`, `hypercubeIncidentPairBlockMap_injective`,
    `isHypercubeGoodEdge_incidentPair_iff`.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped Sym2

namespace Papers.arxiv_1804_09029

open SimpleGraph

/-! ### 1. Coordinate flips, incident edges, and basic $Q_2$ / $Q_d$ properties -/

section FlipsAndIncidentEdges
/-- Flipping coordinate `i : Fin d` of a Boolean bitstring `x : Fin d → Bool` via `!x i`. -/
def hypercubeFlip {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)
theorem hypercubeFlip_def {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeFlip x i = Function.update x i (!x i) := rfl
@[simp, grind =] theorem hypercubeFlip_apply_self {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeFlip x i i = !x i := by simp [hypercubeFlip]
@[simp] theorem hypercubeFlip_apply_of_ne {d : ℕ} (x : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    hypercubeFlip x i j = x j := by simp [hypercubeFlip, h]
theorem hypercubeFlip_apply {d : ℕ} (x : Fin d → Bool) (i j : Fin d) :
    hypercubeFlip x i j = if j = i then !x i else x j := by by_cases h : j = i <;> simp [h]
@[simp, grind =] theorem hypercubeFlip_involutive {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeFlip (hypercubeFlip x i) i = x := by ext j; by_cases h : j = i <;> simp [h]
theorem involutive_hypercubeFlip {d : ℕ} (i : Fin d) :
    Function.Involutive (fun x : Fin d → Bool ↦ hypercubeFlip x i) :=
  fun x ↦ hypercubeFlip_involutive x i
/-- Flipping distinct coordinates `i ≠ k` commutes. -/
theorem hypercubeFlip_comm {d : ℕ} (x : Fin d → Bool) {i k : Fin d} (hik : i ≠ k) :
    hypercubeFlip (hypercubeFlip x i) k = hypercubeFlip (hypercubeFlip x k) i := by
  ext j; by_cases hji : j = i
  · subst hji; simp [hik]
  · by_cases hjk : j = k
    · subst hjk; simp [hik.symm]
    · simp [hji, hjk]
theorem hypercubeFlip_ne_self {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeFlip x i ≠ x := fun h ↦ by simpa using congrFun h i
@[simp] theorem hypercubeFlip_eq_self {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeFlip x i = x ↔ False := iff_false_intro (hypercubeFlip_ne_self x i)
/-- Every vertex `x` in `hypercubeGraph d` is adjacent to `hypercubeFlip x i`. -/
theorem adj_hypercubeGraph_hypercubeFlip {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (hypercubeGraph d).Adj x (hypercubeFlip x i) :=
  adj_hypercubeGraph_update x i (Bool.not_ne_self (x i))
theorem hypercubeGraph_adj_iff_exists_hypercubeFlip {d : ℕ} {x y : Fin d → Bool} :
    (hypercubeGraph d).Adj x y ↔ ∃ i : Fin d, y = hypercubeFlip x i :=
  hypercubeGraph_adj_iff_exists_update_not
/-- For fixed `x : Fin d → Bool`, `hypercubeFlip x : Fin d → (Fin d → Bool)` is injective. -/
theorem hypercubeFlip_injective {d : ℕ} (x : Fin d → Bool) :
    Function.Injective (hypercubeFlip x) := fun i j hij ↦ by
  by_contra hne; simpa [hne] using congrFun hij i
@[simp] theorem hypercubeFlip_inj {d : ℕ} {x : Fin d → Bool} {i j : Fin d} :
    hypercubeFlip x i = hypercubeFlip x j ↔ i = j := (hypercubeFlip_injective x).eq_iff

/-- The edge of `hypercubeGraph d` incident to `x` in coordinate direction `i : Fin d`. -/
def hypercubeIncidentEdge {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Sym2 (Fin d → Bool) :=
  s(x, hypercubeFlip x i)
theorem hypercubeIncidentEdge_def {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeIncidentEdge x i = s(x, hypercubeFlip x i) := rfl
@[simp] theorem hypercubeIncidentEdge_hypercubeFlip {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeIncidentEdge (hypercubeFlip x i) i = hypercubeIncidentEdge x i := by
  simp [hypercubeIncidentEdge, Sym2.eq_swap]
@[simp] theorem hypercubeIncidentEdge_mem_edgeSet {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeIncidentEdge x i ∈ (hypercubeGraph d).edgeSet := by
  rw [hypercubeIncidentEdge_def, mem_edgeSet]; exact adj_hypercubeGraph_hypercubeFlip x i
@[simp] theorem mem_hypercubeIncidentEdge {d : ℕ} {x y : Fin d → Bool} {i : Fin d} :
    y ∈ hypercubeIncidentEdge x i ↔ y = x ∨ y = hypercubeFlip x i := by
  simp [hypercubeIncidentEdge]
theorem not_isDiag_hypercubeIncidentEdge {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    ¬ (hypercubeIncidentEdge x i).IsDiag :=
  (hypercubeGraph d).not_isDiag_of_mem_edgeSet (hypercubeIncidentEdge_mem_edgeSet x i)
/-- Equality characterization for `hypercubeIncidentEdge`: two incident-edge representations
coincide iff they share the same coordinate direction and base either endpoint of the edge. -/
theorem hypercubeIncidentEdge_eq_iff {d : ℕ} {x y : Fin d → Bool} {i j : Fin d} :
    hypercubeIncidentEdge x i = hypercubeIncidentEdge y j ↔
      i = j ∧ (y = x ∨ y = hypercubeFlip x i) := by
  rw [hypercubeIncidentEdge_def, hypercubeIncidentEdge_def, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, hflip⟩ | ⟨hx, hy⟩)
    · exact ⟨hypercubeFlip_inj.mp hflip, Or.inl rfl⟩
    · have hy' : y = hypercubeFlip x j := by
        simpa using congrArg (fun z ↦ hypercubeFlip z j) hx.symm
      exact ⟨hypercubeFlip_inj.mp (hy.trans hy'), Or.inr hy.symm⟩
  · rintro ⟨rfl, rfl | rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨(hypercubeFlip_involutive x i).symm, rfl⟩]
/-- For fixed `x : Fin d → Bool`, `hypercubeIncidentEdge x` is injective in `i : Fin d`. -/
theorem hypercubeIncidentEdge_injective {d : ℕ} (x : Fin d → Bool) :
    Function.Injective (hypercubeIncidentEdge x) :=
  fun _ _ h ↦ (hypercubeIncidentEdge_eq_iff.mp h).1
@[simp] theorem hypercubeIncidentEdge_inj {d : ℕ} {x : Fin d → Bool} {i j : Fin d} :
    hypercubeIncidentEdge x i = hypercubeIncidentEdge x j ↔ i = j :=
  (hypercubeIncidentEdge_injective x).eq_iff
/-- A pair `e : Sym2 (Fin d → Bool)` is an edge of `hypercubeGraph d` incident to `x` if and only
if `e = hypercubeIncidentEdge x i` for a unique coordinate `i : Fin d`. -/
theorem mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique {d : ℕ} {x : Fin d → Bool}
    {e : Sym2 (Fin d → Bool)} :
    e ∈ (hypercubeGraph d).edgeSet ∧ x ∈ e ↔ ∃! i : Fin d, e = hypercubeIncidentEdge x i := by
  constructor
  · rintro ⟨he, hx⟩; obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx; rw [mem_edgeSet] at he
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp he
    exact ⟨i, rfl, fun j hj ↦ (hypercubeIncidentEdge_inj.mp hj).symm⟩
  · rintro ⟨i, rfl, -⟩
    exact ⟨hypercubeIncidentEdge_mem_edgeSet x i, mem_hypercubeIncidentEdge.mpr (Or.inl rfl)⟩
theorem mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge {d : ℕ}
    {e : Sym2 (Fin d → Bool)} : e ∈ (hypercubeGraph d).edgeSet ↔
      ∃ (x : Fin d → Bool) (i : Fin d), e = hypercubeIncidentEdge x i := by
  refine ⟨fun he ↦ ?_, fun ⟨z, i, he⟩ ↦ he ▸ hypercubeIncidentEdge_mem_edgeSet z i⟩
  induction e using Sym2.ind with | _ x y =>
  rw [mem_edgeSet, hypercubeGraph_adj_iff_exists_hypercubeFlip] at he
  obtain ⟨i, rfl⟩ := he; exact ⟨x, i, rfl⟩
/-- The edge set of `hypercubeGraph d` has cardinality `d * 2 ^ (d - 1)`. -/
@[simp] theorem ncard_edgeSet_hypercubeGraph (d : ℕ) :
    (hypercubeGraph d).edgeSet.ncard = d * 2 ^ (d - 1) := by
  rw [← coe_edgeFinset (hypercubeGraph d), Set.ncard_coe_finset, card_edgeFinset_hypercubeGraph]
/-- The edgeless graph `⊥` on `Fin d → Bool` is `(hypercubeGraph 2)`-free for every `d : ℕ`. -/
@[simp] theorem free_hypercubeGraph_two_bot (d : ℕ) :
    (hypercubeGraph 2).Free (⊥ : SimpleGraph (Fin d → Bool)) :=
  fun ⟨c⟩ ↦ c.toHom.map_adj (adj_hypercubeGraph_hypercubeFlip (fun _ ↦ false) 0)
/-- For `d ≤ 1`, the host hypercube `hypercubeGraph d` contains no copy of `hypercubeGraph 2`. -/
theorem free_hypercubeGraph_two_of_le_one {d : ℕ} (hd : d ≤ 1) :
    (hypercubeGraph 2).Free (hypercubeGraph d) := by
  rintro ⟨c⟩; have hcard := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  interval_cases d <;> omega
/-- For `d ≤ 1`, the terminal law of the `(hypercubeGraph d, hypercubeGraph 2)`-free process is the
Dirac mass at the full host graph `hypercubeGraph d`. -/
theorem freeProcessLaw_hypercubeGraph_two_of_le_one {d : ℕ} (hd : d ≤ 1) :
    (hypercubeGraph d).freeProcessLaw (hypercubeGraph 2) = Measure.dirac (hypercubeGraph d) :=
  freeProcessLaw_of_free_host (free_hypercubeGraph_two_of_le_one hd)
end FlipsAndIncidentEdges

/-! ### 2. Exact classification of copies of $Q_2$ in $Q_d$ -/

section SquareClassification
private lemma hypercubeIncidentEdge_flip_ne_base {d : ℕ} (x : Fin d → Bool) {j i : Fin d}
    (hji : j ≠ i) : hypercubeIncidentEdge (hypercubeFlip x j) i ≠ hypercubeIncidentEdge x i := by
  rw [ne_eq, hypercubeIncidentEdge_eq_iff]; rintro ⟨-, h | h⟩
  · exact hypercubeFlip_ne_self x j h.symm
  · have hflip : hypercubeFlip x i = hypercubeFlip x j := by
      simpa using congrArg (fun z ↦ hypercubeFlip z i) h
    exact hji (hypercubeFlip_inj.mp hflip).symm
private lemma hypercubeIncidentEdge_flip_inj {d : ℕ} (x : Fin d → Bool) {j₁ j₂ i : Fin d}
    (hj₂ : j₂ ≠ i) (heq : hypercubeIncidentEdge (hypercubeFlip x j₁) i =
      hypercubeIncidentEdge (hypercubeFlip x j₂) i) : j₁ = j₂ := by
  rcases (hypercubeIncidentEdge_eq_iff.mp heq).2 with h | h
  · exact (hypercubeFlip_inj.mp h).symm
  · by_contra hne; simpa [hj₂, Ne.symm hne] using congrFun h j₂

/-- The three edges other than `hypercubeIncidentEdge x i` in the $2$-dimensional subcube spanned
by vertex `x : Fin d → Bool` and coordinates `i, k : Fin d`. -/
def hypercubeSquareOtherEdges {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    Finset (Sym2 (Fin d → Bool)) :=
  {s(x, hypercubeFlip x k), s(hypercubeFlip x i, hypercubeFlip (hypercubeFlip x i) k),
   s(hypercubeFlip x k, hypercubeFlip (hypercubeFlip x k) i)}
theorem hypercubeSquareOtherEdges_def {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareOtherEdges x i k =
      {s(x, hypercubeFlip x k), s(hypercubeFlip x i, hypercubeFlip (hypercubeFlip x i) k),
       s(hypercubeFlip x k, hypercubeFlip (hypercubeFlip x k) i)} := rfl
theorem hypercubeSquareOtherEdges_eq_incidentEdges {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareOtherEdges x i k =
      {hypercubeIncidentEdge x k, hypercubeIncidentEdge (hypercubeFlip x i) k,
       hypercubeIncidentEdge (hypercubeFlip x k) i} := rfl
theorem mem_hypercubeSquareOtherEdges {d : ℕ} {x : Fin d → Bool} {i k : Fin d}
    {e : Sym2 (Fin d → Bool)} : e ∈ hypercubeSquareOtherEdges x i k ↔
      e = hypercubeIncidentEdge x k ∨ e = hypercubeIncidentEdge (hypercubeFlip x i) k ∨
      e = hypercubeIncidentEdge (hypercubeFlip x k) i := by
  simp [hypercubeSquareOtherEdges_eq_incidentEdges]
@[simp] theorem hypercubeSquareOtherEdges_hypercubeFlip {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareOtherEdges (hypercubeFlip x i) i k = hypercubeSquareOtherEdges x i k := by
  by_cases hik : i = k
  · subst hik; ext e; simp [mem_hypercubeSquareOtherEdges]
  · ext e; simp only [mem_hypercubeSquareOtherEdges, hypercubeFlip_involutive]
    rw [hypercubeFlip_comm x hik, hypercubeIncidentEdge_hypercubeFlip]; tauto
theorem hypercubeSquareOtherEdges_subset_edgeSet {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    (hypercubeSquareOtherEdges x i k : Set (Sym2 (Fin d → Bool))) ⊆
      (hypercubeGraph d).edgeSet := fun e he ↦ by
  rcases mem_hypercubeSquareOtherEdges.mp (Finset.mem_coe.mp he) with rfl | rfl | rfl <;>
    exact hypercubeIncidentEdge_mem_edgeSet _ _
theorem notMem_hypercubeSquareOtherEdges_incidentEdge {d : ℕ} (x : Fin d → Bool) {i k : Fin d}
    (hik : i ≠ k) : hypercubeIncidentEdge x i ∉ hypercubeSquareOtherEdges x i k := by
  rw [mem_hypercubeSquareOtherEdges]; rintro (h | h | h)
  exacts [hik (hypercubeIncidentEdge_eq_iff.mp h).1, hik (hypercubeIncidentEdge_eq_iff.mp h).1,
    hypercubeIncidentEdge_flip_ne_base x hik.symm h.symm]
/-- For `i ≠ k`, `hypercubeSquareOtherEdges x i k` has cardinality `3`. -/
theorem card_hypercubeSquareOtherEdges {d : ℕ} (x : Fin d → Bool) {i k : Fin d} (hik : i ≠ k) :
    #(hypercubeSquareOtherEdges x i k) = 3 := by
  rw [hypercubeSquareOtherEdges_eq_incidentEdges]
  have h12 := (hypercubeIncidentEdge_flip_ne_base x hik).symm
  have h13 : hypercubeIncidentEdge x k ≠ hypercubeIncidentEdge (hypercubeFlip x k) i :=
    fun h ↦ hik.symm (hypercubeIncidentEdge_eq_iff.mp h).1
  have h23 : hypercubeIncidentEdge (hypercubeFlip x i) k ≠
      hypercubeIncidentEdge (hypercubeFlip x k) i :=
    fun h ↦ hik.symm (hypercubeIncidentEdge_eq_iff.mp h).1
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
/-- All four edges of the $2$-dimensional subcube spanned by `x : Fin d → Bool` and coordinates
`i, k : Fin d`. -/
def hypercubeSquareEdges {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    Finset (Sym2 (Fin d → Bool)) :=
  insert (hypercubeIncidentEdge x i) (hypercubeSquareOtherEdges x i k)
theorem hypercubeSquareEdges_def {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareEdges x i k =
      insert (hypercubeIncidentEdge x i) (hypercubeSquareOtherEdges x i k) := rfl
theorem mem_hypercubeSquareEdges {d : ℕ} {x : Fin d → Bool} {i k : Fin d}
    {e : Sym2 (Fin d → Bool)} : e ∈ hypercubeSquareEdges x i k ↔
      e = hypercubeIncidentEdge x i ∨ e ∈ hypercubeSquareOtherEdges x i k := Finset.mem_insert
@[simp] theorem incidentEdge_mem_hypercubeSquareEdges {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeIncidentEdge x i ∈ hypercubeSquareEdges x i k := Finset.mem_insert_self _ _
@[simp] theorem hypercubeSquareEdges_hypercubeFlip {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareEdges (hypercubeFlip x i) i k = hypercubeSquareEdges x i k := by
  simp [hypercubeSquareEdges]
/-- Symmetry of `hypercubeSquareEdges` in the two coordinate directions `i` and `k`. -/
theorem hypercubeSquareEdges_comm {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    hypercubeSquareEdges x i k = hypercubeSquareEdges x k i := by
  ext e; simp only [mem_hypercubeSquareEdges, mem_hypercubeSquareOtherEdges]; tauto
theorem hypercubeSquareEdges_subset_edgeSet {d : ℕ} (x : Fin d → Bool) (i k : Fin d) :
    (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) ⊆ (hypercubeGraph d).edgeSet := by
  intro e he; rcases mem_hypercubeSquareEdges.mp (Finset.mem_coe.mp he) with rfl | hmem
  exacts [hypercubeIncidentEdge_mem_edgeSet x i,
    hypercubeSquareOtherEdges_subset_edgeSet x i k hmem]
/-- For `i ≠ k`, `hypercubeSquareEdges x i k` has cardinality `4`. -/
theorem card_hypercubeSquareEdges {d : ℕ} (x : Fin d → Bool) {i k : Fin d} (hik : i ≠ k) :
    #(hypercubeSquareEdges x i k) = 4 := by
  rw [hypercubeSquareEdges_def,
    Finset.card_insert_of_notMem (notMem_hypercubeSquareOtherEdges_incidentEdge x hik),
    card_hypercubeSquareOtherEdges x hik]
/-- Explicit copy of `hypercubeGraph 2` ($Q_2$) inside `hypercubeGraph d` ($Q_d$) spanned by base
vertex `x : Fin d → Bool` and distinct coordinates `i ≠ k`. -/
def hypercubeSquareCopy {d : ℕ} (x : Fin d → Bool) {i k : Fin d} (hik : i ≠ k) :
    (hypercubeGraph 2).Copy (hypercubeGraph d) :=
  SimpleGraph.Copy.mk
    { toFun := fun u ↦ if u 1 then hypercubeFlip (if u 0 then hypercubeFlip x i else x) k
        else if u 0 then hypercubeFlip x i else x
      map_rel' := by
        intro u v huv; obtain ⟨r, rfl⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp huv
        fin_cases r <;> cases hu0 : u 0 <;> cases hu1 : u 1
        · simpa [hu0, hu1] using adj_hypercubeGraph_hypercubeFlip x i
        · simpa [hu0, hu1, hypercubeFlip_comm x hik] using
            adj_hypercubeGraph_hypercubeFlip (hypercubeFlip x k) i
        · simpa [hu0, hu1] using (adj_hypercubeGraph_hypercubeFlip x i).symm
        · simpa [hu0, hu1, hypercubeFlip_comm x hik] using
            (adj_hypercubeGraph_hypercubeFlip (hypercubeFlip x k) i).symm
        · simpa [hu0, hu1] using adj_hypercubeGraph_hypercubeFlip x k
        · simpa [hu0, hu1] using (adj_hypercubeGraph_hypercubeFlip x k).symm
        · simpa [hu0, hu1] using adj_hypercubeGraph_hypercubeFlip (hypercubeFlip x i) k
        · simpa [hu0, hu1] using (adj_hypercubeGraph_hypercubeFlip (hypercubeFlip x i) k).symm }
    (by
      intro u v huv
      have hleft : ∀ w : Fin 2 → Bool,
          (if w 1 then hypercubeFlip (if w 0 then hypercubeFlip x i else x) k
           else if w 0 then hypercubeFlip x i else x) i =
            if w 0 then !x i else x i := fun w ↦ by cases w 0 <;> cases w 1 <;> simp [hik]
      have hright : ∀ w : Fin 2 → Bool,
          (if w 1 then hypercubeFlip (if w 0 then hypercubeFlip x i else x) k
           else if w 0 then hypercubeFlip x i else x) k =
            if w 1 then !x k else x k := fun w ↦ by cases w 0 <;> cases w 1 <;> simp [hik.symm]
      have hi := (hleft u).symm.trans ((congrFun huv i).trans (hleft v))
      have hk := (hright u).symm.trans ((congrFun huv k).trans (hright v))
      ext r; fin_cases r
      · cases hu : u 0 <;> cases hv : v 0 <;> simp_all
      · cases hu : u 1 <;> cases hv : v 1 <;> simp_all)
theorem hypercubeSquareCopy_apply {d : ℕ} (x : Fin d → Bool) {i k : Fin d} (hik : i ≠ k)
    (u : Fin 2 → Bool) : hypercubeSquareCopy x hik u =
      (if u 1 then hypercubeFlip (if u 0 then hypercubeFlip x i else x) k
       else if u 0 then hypercubeFlip x i else x) := rfl
@[simp] theorem image_edgeSet_hypercubeSquareCopy {d : ℕ} (x : Fin d → Bool) {i k : Fin d}
    (hik : i ≠ k) : Sym2.map (hypercubeSquareCopy x hik) '' (hypercubeGraph 2).edgeSet =
      (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) := by
  ext e; constructor
  · rintro ⟨f, hf, rfl⟩; induction f using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at hf; obtain ⟨r, rfl⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp hf
    change s(hypercubeSquareCopy x hik u, hypercubeSquareCopy x hik (hypercubeFlip u r)) ∈
      (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool)))
    simp only [Finset.mem_coe, mem_hypercubeSquareEdges, mem_hypercubeSquareOtherEdges,
      hypercubeIncidentEdge_def, hypercubeSquareCopy_apply]
    fin_cases r <;> cases hu0 : u 0 <;> cases hu1 : u 1 <;>
      simp [hu0, hu1, hypercubeFlip_comm x hik, Sym2.eq_swap]
  · intro he; let u00 : Fin 2 → Bool := fun _ ↦ false
    let u10 := hypercubeFlip u00 0; let u01 := hypercubeFlip u00 1; let u11 := hypercubeFlip u10 1
    rcases mem_hypercubeSquareEdges.mp (Finset.mem_coe.mp he) with rfl | hmem
    · exact ⟨s(u00, u10), hypercubeIncidentEdge_mem_edgeSet u00 0,
        by simp [u00, u10, hypercubeSquareCopy_apply, hypercubeIncidentEdge_def]⟩
    · rcases mem_hypercubeSquareOtherEdges.mp hmem with rfl | rfl | rfl
      · exact ⟨s(u00, u01), hypercubeIncidentEdge_mem_edgeSet u00 1,
          by simp [u00, u01, hypercubeSquareCopy_apply, hypercubeIncidentEdge_def]⟩
      · have h1 : u10 0 = true ∧ u10 1 = false ∧ u11 0 = true ∧ u11 1 = true := by decide
        exact ⟨s(u10, u11), hypercubeIncidentEdge_mem_edgeSet u10 1,
          by simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hypercubeSquareCopy_apply,
            hypercubeIncidentEdge_def]⟩
      · have h1 : u01 0 = false ∧ u01 1 = true ∧ u11 0 = true ∧ u11 1 = true := by decide
        exact ⟨s(u01, u11), (by decide : u11 = hypercubeFlip u01 0) ▸
          hypercubeIncidentEdge_mem_edgeSet u01 0,
          by simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hypercubeSquareCopy_apply,
            hypercubeIncidentEdge_def, hypercubeFlip_comm x hik]⟩

/-- **Classification of copies of $Q_2$ in $Q_d$**: every copy `c : (hypercubeGraph 2).Copy
(hypercubeGraph d)` has image edge set `hypercubeSquareEdges x i k` for some vertex
`x : Fin d → Bool` and distinct coordinates `i ≠ k`. -/
theorem exists_hypercubeSquareEdges_of_copy {d : ℕ}
    (c : (hypercubeGraph 2).Copy (hypercubeGraph d)) :
    ∃ (x : Fin d → Bool) (i k : Fin d), i ≠ k ∧ Sym2.map c '' (hypercubeGraph 2).edgeSet =
      (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) := by
  let u00 : Fin 2 → Bool := fun _ ↦ false
  let u10 := hypercubeFlip u00 0; let u01 := hypercubeFlip u00 1; let u11 := hypercubeFlip u10 1
  have hadj00_10 : (hypercubeGraph d).Adj (c u00) (c u10) :=
    c.toHom.map_adj (adj_hypercubeGraph_hypercubeFlip u00 0)
  have hadj00_01 : (hypercubeGraph d).Adj (c u00) (c u01) :=
    c.toHom.map_adj (adj_hypercubeGraph_hypercubeFlip u00 1)
  have hadj10_11 : (hypercubeGraph d).Adj (c u10) (c u11) :=
    c.toHom.map_adj (adj_hypercubeGraph_hypercubeFlip u10 1)
  have hadj01_11 : (hypercubeGraph d).Adj (c u01) (c u11) := c.toHom.map_adj
    ((by decide : u11 = hypercubeFlip u01 0) ▸ adj_hypercubeGraph_hypercubeFlip u01 0)
  obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp hadj00_10
  obtain ⟨k, hk⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp hadj00_01
  have hik : i ≠ k := fun h ↦ (by decide : u10 ≠ u01) (c.injective (hi.trans ((h ▸ hk).symm)))
  obtain ⟨a, ha⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp hadj10_11
  obtain ⟨b, hb⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp hadj01_11
  have hai : a ≠ i := fun h ↦ by
    subst h; exact (by decide : u11 ≠ u00)
      (c.injective (by rw [ha, hi, hypercubeFlip_involutive] : c u11 = c u00))
  have hak : a = k := by
    by_contra hne_ak
    have h11 : hypercubeFlip (hypercubeFlip (c u00) i) a =
        hypercubeFlip (hypercubeFlip (c u00) k) b := by rw [← hi, ← ha, ← hk, ← hb]
    have hbi : b = i := by
      by_contra hbi; simpa [Ne.symm hai, hik, Ne.symm hbi] using congrFun h11 i
    subst hbi; simpa [hai, hne_ak] using congrFun h11 a
  subst a; have hc11 : c u11 = hypercubeFlip (hypercubeFlip (c u00) i) k := by rw [ha, hi]
  have hc_eq : ∀ u : Fin 2 → Bool, c u = hypercubeSquareCopy (c u00) hik u := fun u ↦ by
    rcases (by revert u; decide : u = u00 ∨ u = u10 ∨ u = u01 ∨ u = u11) with
      rfl | rfl | rfl | rfl
    · simp [u00, hypercubeSquareCopy_apply]
    · have h : u10 0 = true ∧ u10 1 = false := by decide
      simp only [hypercubeSquareCopy_apply, h.1, h.2, Bool.false_eq_true, ↓reduceIte, hi]
    · have h : u01 0 = false ∧ u01 1 = true := by decide
      simp only [hypercubeSquareCopy_apply, h.1, h.2, Bool.false_eq_true, ↓reduceIte, hk]
    · have h : u11 0 = true ∧ u11 1 = true := by decide
      simp only [hypercubeSquareCopy_apply, h.1, h.2, ↓reduceIte, hc11]
  exact ⟨c u00, i, k, hik,
    (congrArg (fun f ↦ Sym2.map f '' (hypercubeGraph 2).edgeSet) (funext hc_eq)).trans
      (image_edgeSet_hypercubeSquareCopy (c u00) hik)⟩
/-- For any subgraph `G ≤ hypercubeGraph d`, `G` is `(hypercubeGraph 2)`-free iff `G.edgeSet`
contains none of the $4$-edge square sets `hypercubeSquareEdges x i k` (`i ≠ k`). -/
theorem free_hypercubeGraph_two_iff {d : ℕ} {G : SimpleGraph (Fin d → Bool)}
    (hGH : G ≤ hypercubeGraph d) : (hypercubeGraph 2).Free G ↔
      ∀ (x : Fin d → Bool) (i k : Fin d), i ≠ k →
        ¬ ((hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) ⊆ G.edgeSet) := by
  constructor
  · intro hFree x i k hik hsub; let c₀ := hypercubeSquareCopy x hik
    let hhom : hypercubeGraph 2 →g G :=
      { toFun := c₀, map_rel' := fun {u v} huv ↦ by
          rw [← mem_edgeSet]; apply hsub; rw [← image_edgeSet_hypercubeSquareCopy x hik]
          exact ⟨s(u, v), by rwa [mem_edgeSet], rfl⟩ }
    exact hFree ⟨hhom.toCopy c₀.injective⟩
  · intro hno ⟨c⟩
    let c' : (hypercubeGraph 2).Copy (hypercubeGraph d) :=
      SimpleGraph.Copy.mk { toFun := c, map_rel' := fun h ↦ hGH (c.toHom.map_adj h) } c.injective
    obtain ⟨x, i, k, hik, hEq⟩ := exists_hypercubeSquareEdges_of_copy c'
    refine hno x i k hik ?_; rw [← hEq]; rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he; change s(c u, c v) ∈ G.edgeSet
    rw [mem_edgeSet]; exact c.toHom.map_adj he

/-- An edge `hypercubeIncidentEdge x i` belongs to a square `hypercubeSquareEdges y a b` (`a ≠ b`)
iff `hypercubeSquareEdges y a b = hypercubeSquareEdges x i k` for some `k ≠ i`. -/
theorem hypercubeIncidentEdge_mem_hypercubeSquareEdges_iff {d : ℕ}
    {x y : Fin d → Bool} {i a b : Fin d} (hab : a ≠ b) :
    hypercubeIncidentEdge x i ∈ hypercubeSquareEdges y a b ↔
      ∃ k : Fin d, k ≠ i ∧ hypercubeSquareEdges y a b = hypercubeSquareEdges x i k := by
  constructor
  · intro hmem
    have hfour : ∃ (z : Fin d → Bool) (c l : Fin d), c ≠ l ∧
        hypercubeSquareEdges y a b = hypercubeSquareEdges z c l ∧
        hypercubeIncidentEdge x i = hypercubeIncidentEdge z c := by
      rcases mem_hypercubeSquareEdges.mp hmem with h0 | hother
      · exact ⟨y, a, b, hab, rfl, h0⟩
      · rcases mem_hypercubeSquareOtherEdges.mp hother with h1 | h2 | h3
        · exact ⟨y, b, a, hab.symm, hypercubeSquareEdges_comm y a b, h1⟩
        · refine ⟨hypercubeFlip y a, b, a, hab.symm, ?_, h2⟩
          rw [hypercubeSquareEdges_comm (hypercubeFlip y a) b a, hypercubeSquareEdges_hypercubeFlip]
        · refine ⟨hypercubeFlip y b, a, b, hab, ?_, h3⟩
          rw [hypercubeSquareEdges_comm y a b, ← hypercubeSquareEdges_hypercubeFlip y b a,
            hypercubeSquareEdges_comm]
    obtain ⟨z, c, l, hcl, hsq, hedge⟩ := hfour
    obtain ⟨rfl, rfl | rfl⟩ := hypercubeIncidentEdge_eq_iff.mp hedge
    exacts [⟨l, hcl.symm, hsq⟩, ⟨l, hcl.symm, hsq.trans (hypercubeSquareEdges_hypercubeFlip x i l)⟩]
  · rintro ⟨k, -, hEq⟩; exact hEq ▸ incidentEdge_mem_hypercubeSquareEdges x i k

/-- An edge `hypercubeIncidentEdge x i` belongs to `Sym2.map c '' (hypercubeGraph 2).edgeSet` iff
that image edge set equals `hypercubeSquareEdges x i k` for some `k ≠ i`. -/
theorem hypercubeIncidentEdge_mem_image_copy_iff {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (c : (hypercubeGraph 2).Copy (hypercubeGraph d)) :
    hypercubeIncidentEdge x i ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ↔
      ∃ k : Fin d, k ≠ i ∧ Sym2.map c '' (hypercubeGraph 2).edgeSet =
        (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) := by
  obtain ⟨y, a, b, hab, hEq⟩ := exists_hypercubeSquareEdges_of_copy c
  rw [hEq, Finset.mem_coe, hypercubeIncidentEdge_mem_hypercubeSquareEdges_iff hab]
  simp only [Finset.coe_inj]
end SquareClassification

/-! ### 3. Disjointness, copy neighborhoods, and incident-pair $5$-edge block structure -/

section NeighborhoodAndIncidentPair
/-- For fixed `x : Fin d → Bool` and `i : Fin d`, the $3$-element square-completion sets
`hypercubeSquareOtherEdges x i k` are pairwise disjoint across `k ∈ Finset.univ.erase i`. -/
theorem pairwiseDisjoint_hypercubeSquareOtherEdges {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (Finset.univ.erase i : Set (Fin d)).PairwiseDisjoint (hypercubeSquareOtherEdges x i) := by
  intro k₁ hk₁ k₂ hk₂ hk
  have hk₁i : k₁ ≠ i := (Finset.mem_erase.mp hk₁).1
  have hk₂i : k₂ ≠ i := (Finset.mem_erase.mp hk₂).1
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  rcases mem_hypercubeSquareOtherEdges.mp he₁ with rfl | rfl | rfl <;>
    rcases mem_hypercubeSquareOtherEdges.mp he₂ with h | h | h
  exacts [hk (hypercubeIncidentEdge_eq_iff.mp h).1, hk (hypercubeIncidentEdge_eq_iff.mp h).1,
    hk₁i (hypercubeIncidentEdge_eq_iff.mp h).1, hk (hypercubeIncidentEdge_eq_iff.mp h).1,
    hk (hypercubeIncidentEdge_eq_iff.mp h).1, hk₁i (hypercubeIncidentEdge_eq_iff.mp h).1,
    hk₂i (hypercubeIncidentEdge_eq_iff.mp h).1.symm,
    hk₂i (hypercubeIncidentEdge_eq_iff.mp h).1.symm, hk (hypercubeIncidentEdge_flip_inj x hk₂i h)]
theorem disjoint_singleton_incidentEdge_hypercubeSquareOtherEdges {d : ℕ} (x : Fin d → Bool)
    {i k : Fin d} (hik : i ≠ k) :
    Disjoint ({hypercubeIncidentEdge x i} : Finset (Sym2 (Fin d → Bool)))
      (hypercubeSquareOtherEdges x i k) :=
  Finset.disjoint_singleton_left.mpr (notMem_hypercubeSquareOtherEdges_incidentEdge x hik)

/-- Explicit enumeration of the $3(d - 1)$ edges completing `hypercubeIncidentEdge x i` to copies
of $Q_2$ in `hypercubeGraph d`, indexed by `↥(Finset.univ.erase i) × Fin 3`. -/
def hypercubeSquareOtherMap {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    ↥(Finset.univ.erase i) × Fin 3 → (hypercubeGraph d).edgeSet
  | (k, ⟨0, _⟩) => ⟨hypercubeIncidentEdge x k.1, hypercubeIncidentEdge_mem_edgeSet x k.1⟩
  | (k, ⟨1, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip x i) k.1,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip x i) k.1⟩
  | (k, ⟨2, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip x k.1) i,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip x k.1) i⟩
@[simp] theorem val_hypercubeSquareOtherMap_zero {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (k : ↥(Finset.univ.erase i)) :
    (hypercubeSquareOtherMap x i (k, 0) : Sym2 (Fin d → Bool)) = s(x, hypercubeFlip x k.1) := rfl
@[simp] theorem val_hypercubeSquareOtherMap_one {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (k : ↥(Finset.univ.erase i)) : (hypercubeSquareOtherMap x i (k, 1) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip x i, hypercubeFlip (hypercubeFlip x i) k.1) := rfl
@[simp] theorem val_hypercubeSquareOtherMap_two {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (k : ↥(Finset.univ.erase i)) : (hypercubeSquareOtherMap x i (k, 2) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip x k.1, hypercubeFlip (hypercubeFlip x k.1) i) := rfl
theorem image_val_hypercubeSquareOtherMap {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (k : ↥(Finset.univ.erase i)) :
    Finset.univ.image (fun r : Fin 3 ↦ (hypercubeSquareOtherMap x i (k, r) : Sym2 (Fin d → Bool))) =
      hypercubeSquareOtherEdges x i k.1 := by
  ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_hypercubeSquareOtherEdges]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hr; fin_cases r <;> simp [hypercubeIncidentEdge_def]
  · rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
theorem val_hypercubeSquareOtherMap_mem {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (p : ↥(Finset.univ.erase i) × Fin 3) :
    (hypercubeSquareOtherMap x i p : Sym2 (Fin d → Bool)) ∈
      hypercubeSquareOtherEdges x i p.1.1 := by
  rw [← image_val_hypercubeSquareOtherMap]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p.2)
theorem hypercubeSquareOtherMap_ne_incidentEdge {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (p : ↥(Finset.univ.erase i) × Fin 3) : hypercubeSquareOtherMap x i p ≠
      ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ := by
  intro h
  have hval : (hypercubeSquareOtherMap x i p : Sym2 (Fin d → Bool)) = hypercubeIncidentEdge x i :=
    congrArg Subtype.val h
  exact notMem_hypercubeSquareOtherEdges_incidentEdge x (Finset.mem_erase.mp p.1.2).1.symm
    (hval ▸ val_hypercubeSquareOtherMap_mem x i p)
/-- `hypercubeSquareOtherMap x i` is injective on `↥(Finset.univ.erase i) × Fin 3`. -/
theorem hypercubeSquareOtherMap_injective {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    Function.Injective (hypercubeSquareOtherMap x i) := by
  rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
  have hval : (hypercubeSquareOtherMap x i (k₁, r₁) : Sym2 (Fin d → Bool)) =
      hypercubeSquareOtherMap x i (k₂, r₂) := congrArg Subtype.val h
  have hk_eq : k₁.1 = k₂.1 := by_contra fun hne ↦
    Finset.disjoint_left.mp (pairwiseDisjoint_hypercubeSquareOtherEdges x i k₁.2 k₂.2 hne)
      (val_hypercubeSquareOtherMap_mem x i (k₁, r₁))
      (hval ▸ val_hypercubeSquareOtherMap_mem x i (k₂, r₂))
  cases Subtype.ext hk_eq
  have hik : i ≠ k₁.1 := (Finset.mem_erase.mp k₁.2).1.symm
  fin_cases r₁ <;> fin_cases r₂
  exacts [rfl, (hypercubeIncidentEdge_flip_ne_base x hik hval.symm).elim,
    (hik.symm (hypercubeIncidentEdge_eq_iff.mp hval).1).elim,
    (hypercubeIncidentEdge_flip_ne_base x hik hval).elim, rfl,
    (hik.symm (hypercubeIncidentEdge_eq_iff.mp hval).1).elim,
    (hik.symm (hypercubeIncidentEdge_eq_iff.mp hval).1.symm).elim,
    (hik.symm (hypercubeIncidentEdge_eq_iff.mp hval).1.symm).elim, rfl]

/-- Local non-last-arrival ("good edge") predicate for `e : (hypercubeGraph d).edgeSet` under
arrival times `ω : (hypercubeGraph d).edgeSet → ℝ`: in every copy of `hypercubeGraph 2` in
`hypercubeGraph d` containing `e`, some other edge `f ≠ e` arrives strictly after `e`. -/
def IsHypercubeGoodEdge {d : ℕ} (ω : (hypercubeGraph d).edgeSet → ℝ)
    (e : (hypercubeGraph d).edgeSet) : Prop :=
  ∀ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
    (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet →
    ∃ f : (hypercubeGraph d).edgeSet,
      (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧ f ≠ e ∧ ω e < ω f
theorem isHypercubeGoodEdge_def {d : ℕ} (ω : (hypercubeGraph d).edgeSet → ℝ)
    (e : (hypercubeGraph d).edgeSet) : IsHypercubeGoodEdge ω e =
      (∀ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
        (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet →
        ∃ f : (hypercubeGraph d).edgeSet,
          (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
          f ≠ e ∧ ω e < ω f) := rfl
@[simp, grind =] theorem isHypercubeGoodEdge_iff {d : ℕ} {ω : (hypercubeGraph d).edgeSet → ℝ}
    {e : (hypercubeGraph d).edgeSet} : IsHypercubeGoodEdge ω e ↔
      ∀ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
        (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet →
        ∃ f : (hypercubeGraph d).edgeSet,
          (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
          f ≠ e ∧ ω e < ω f := Iff.rfl
/-- Characterization of `IsHypercubeGoodEdge` for `e = ⟨hypercubeIncidentEdge x i, _⟩` in terms of
the $d - 1$ disjoint triples `hypercubeSquareOtherMap x i (k, ·)`. -/
theorem isHypercubeGoodEdge_incidentEdge_iff {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    IsHypercubeGoodEdge ω ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ ↔
      ∀ k : ↥(Finset.univ.erase i),
        ω ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ <
          max (ω (hypercubeSquareOtherMap x i (k, 0)))
            (max (ω (hypercubeSquareOtherMap x i (k, 1)))
              (ω (hypercubeSquareOtherMap x i (k, 2)))) := by
  let e₀ : (hypercubeGraph d).edgeSet :=
    ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩
  constructor
  · intro hgood k; let c := hypercubeSquareCopy x (Finset.mem_erase.mp k.2).1.symm
    have he_mem : (e₀ : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet := by
      rw [image_edgeSet_hypercubeSquareCopy]; exact incidentEdge_mem_hypercubeSquareEdges x i k.1
    obtain ⟨f, hf_mem, hfe, hlt⟩ := hgood c he_mem; rw [image_edgeSet_hypercubeSquareCopy] at hf_mem
    have hf_other : (f : Sym2 (Fin d → Bool)) ∈ hypercubeSquareOtherEdges x i k.1 :=
      (mem_hypercubeSquareEdges.mp hf_mem).resolve_left fun hEq ↦ hfe (Subtype.ext hEq)
    rw [← image_val_hypercubeSquareOtherMap] at hf_other
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hf_other
    rw [← Subtype.ext hr] at hlt; fin_cases r <;> simp only [lt_max_iff]
    exacts [Or.inl hlt, Or.inr (Or.inl hlt), Or.inr (Or.inr hlt)]
  · intro hmax c he_mem
    obtain ⟨k, hki, hEq⟩ := (hypercubeIncidentEdge_mem_image_copy_iff x i c).mp he_mem
    let k' : ↥(Finset.univ.erase i) := ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    have hlt := hmax k'; simp only [lt_max_iff] at hlt
    have ⟨r, hr⟩ : ∃ r : Fin 3, ω e₀ < ω (hypercubeSquareOtherMap x i (k', r)) := by
      rcases hlt with h0 | h1 | h2; exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
    refine ⟨hypercubeSquareOtherMap x i (k', r), ?_,
      hypercubeSquareOtherMap_ne_incidentEdge x i (k', r), hr⟩
    rw [hEq]; exact Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (val_hypercubeSquareOtherMap_mem x i (k', r)))
/-- The $Q_2$-copy neighborhood of `e : (hypercubeGraph d).edgeSet`, consisting of `e` together
with all edges sharing a copy of `hypercubeGraph 2` in `hypercubeGraph d` with `e`. -/
noncomputable def hypercubeSquareNeighborhood {d : ℕ}
    (e : (hypercubeGraph d).edgeSet) : Finset (hypercubeGraph d).edgeSet :=
  @Finset.filter (hypercubeGraph d).edgeSet
    (fun f ↦ f = e ∨ ∃ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
      (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
      (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
theorem hypercubeSquareNeighborhood_def {d : ℕ} (e : (hypercubeGraph d).edgeSet) :
    hypercubeSquareNeighborhood e = @Finset.filter (hypercubeGraph d).edgeSet
      (fun f ↦ f = e ∨ ∃ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
        (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
        (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl
@[simp, grind =] theorem mem_hypercubeSquareNeighborhood {d : ℕ}
    {e f : (hypercubeGraph d).edgeSet} : f ∈ hypercubeSquareNeighborhood e ↔
      f = e ∨ ∃ c : (hypercubeGraph 2).Copy (hypercubeGraph d),
        (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
        (f : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet := by
  rw [hypercubeSquareNeighborhood_def]
  exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ f).trans
    (and_iff_right (Finset.mem_univ f))
theorem self_mem_hypercubeSquareNeighborhood {d : ℕ} (e : (hypercubeGraph d).edgeSet) :
    e ∈ hypercubeSquareNeighborhood e := mem_hypercubeSquareNeighborhood.mpr (Or.inl rfl)
theorem mem_hypercubeSquareNeighborhood_comm {d : ℕ} {e f : (hypercubeGraph d).edgeSet} :
    f ∈ hypercubeSquareNeighborhood e ↔ e ∈ hypercubeSquareNeighborhood f := by
  simp only [mem_hypercubeSquareNeighborhood, eq_comm, and_comm]
/-- Whether `e` is good under `ω` depends only on `ω` restricted to
`hypercubeSquareNeighborhood e`. -/
theorem isHypercubeGoodEdge_congr_hypercubeSquareNeighborhood {d : ℕ}
    {ω₁ ω₂ : (hypercubeGraph d).edgeSet → ℝ} {e : (hypercubeGraph d).edgeSet}
    (h : ∀ f ∈ hypercubeSquareNeighborhood e, ω₁ f = ω₂ f) :
    IsHypercubeGoodEdge ω₁ e ↔ IsHypercubeGoodEdge ω₂ e := by
  have he : ω₁ e = ω₂ e := h e (self_mem_hypercubeSquareNeighborhood e)
  constructor <;> intro hgood c hc <;> obtain ⟨f, hf, hfe, hlt⟩ := hgood c hc
  · exact ⟨f, hf, hfe, he ▸ h f (mem_hypercubeSquareNeighborhood.mpr (Or.inr ⟨c, hc, hf⟩)) ▸ hlt⟩
  · exact ⟨f, hf, hfe,
      he.symm ▸ (h f (mem_hypercubeSquareNeighborhood.mpr (Or.inr ⟨c, hc, hf⟩))).symm ▸ hlt⟩
theorem hypercubeSquareNeighborhood_incidentEdge {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    hypercubeSquareNeighborhood
        ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ =
      insert ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩
        (Finset.univ.image (hypercubeSquareOtherMap x i)) := by
  ext f; simp only [mem_hypercubeSquareNeighborhood, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]; constructor
  · rintro (rfl | ⟨c, hc_e, hc_f⟩)
    · exact Or.inl rfl
    · obtain ⟨k, hki, hEq⟩ := (hypercubeIncidentEdge_mem_image_copy_iff x i c).mp hc_e
      rw [hEq] at hc_f
      rcases mem_hypercubeSquareEdges.mp (Finset.mem_coe.mp hc_f) with h0 | hother
      · exact Or.inl (Subtype.ext h0)
      · let k' : ↥(Finset.univ.erase i) := ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        rw [← image_val_hypercubeSquareOtherMap x i k'] at hother
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hother; exact Or.inr ⟨(k', r), Subtype.ext hr⟩
  · rintro (rfl | ⟨⟨k, r⟩, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hypercubeSquareCopy x (Finset.mem_erase.mp k.2).1.symm, ?_, ?_⟩
      · rw [image_edgeSet_hypercubeSquareCopy]; exact incidentEdge_mem_hypercubeSquareEdges x i k.1
      · rw [image_edgeSet_hypercubeSquareCopy]; exact Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (val_hypercubeSquareOtherMap_mem x i (k, r)))
/-- Every edge `e : (hypercubeGraph d).edgeSet` has
`#(hypercubeSquareNeighborhood e) = 3 * d - 2`. -/
@[simp] theorem card_hypercubeSquareNeighborhood {d : ℕ} (e : (hypercubeGraph d).edgeSet) :
    #(hypercubeSquareNeighborhood e) = 3 * d - 2 := by
  obtain ⟨x, i, he⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp e.2
  have he_sub : e = ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ :=
    Subtype.ext he
  have hi := i.isLt
  rw [he_sub, hypercubeSquareNeighborhood_incidentEdge,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hypercubeSquareOtherMap_ne_incidentEdge x i),
    Finset.card_image_of_injective _ (hypercubeSquareOtherMap_injective x i),
    Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]; omega
theorem card_hypercubeSquareNeighborhood_le {d : ℕ} (e : (hypercubeGraph d).edgeSet) :
    #(hypercubeSquareNeighborhood e) ≤ 3 * d := by rw [card_hypercubeSquareNeighborhood]; omega
/-- **Dependency overlap bound**: for every `d : ℕ` and every `e : (hypercubeGraph d).edgeSet`, at
most `9 * d ^ 2` other edges `f ≠ e` have `hypercubeSquareNeighborhood f` intersecting
`hypercubeSquareNeighborhood e`. -/
theorem card_filter_not_disjoint_hypercubeSquareNeighborhood_le {d : ℕ}
    (e : (hypercubeGraph d).edgeSet) :
    #(Finset.univ.filter fun f : (hypercubeGraph d).edgeSet ↦
        f ≠ e ∧ ¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f)) ≤
      9 * d ^ 2 := by
  have hsub : (Finset.univ.filter fun f : (hypercubeGraph d).edgeSet ↦
        f ≠ e ∧ ¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f)) ⊆
      (hypercubeSquareNeighborhood e).biUnion hypercubeSquareNeighborhood := fun f hf ↦ by
    obtain ⟨g, hge, hgf⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2.2
    exact Finset.mem_biUnion.mpr ⟨g, hge, mem_hypercubeSquareNeighborhood_comm.mp hgf⟩
  calc _ ≤ #((hypercubeSquareNeighborhood e).biUnion hypercubeSquareNeighborhood) :=
        Finset.card_le_card hsub
    _ ≤ ∑ g ∈ hypercubeSquareNeighborhood e, #(hypercubeSquareNeighborhood g) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ hypercubeSquareNeighborhood e, (3 * d) :=
        Finset.sum_le_sum fun g _ ↦ card_hypercubeSquareNeighborhood_le g
    _ = #(hypercubeSquareNeighborhood e) * (3 * d) := by simp
    _ ≤ (3 * d) * (3 * d) := Nat.mul_le_mul_right (3 * d) (card_hypercubeSquareNeighborhood_le e)
    _ = 9 * d ^ 2 := by ring

/-- Explicit $5$-edge block enumeration for two incident edges `e₁ = hypercubeIncidentEdge v i₁`
and `e₂ = hypercubeIncidentEdge v i₂`: `Sum.inl (0..3)` enumerates `(e₁, e₂, f₁, f₂)` from the
common square, and `Sum.inr (k, 0..4)` enumerates `(e_k, u₁_k, u₁'_k, u₂_k, u₂'_k)` for
`k ∈ (Finset.univ.erase i₁).erase i₂`. -/
def hypercubeIncidentPairBlockMap {d : ℕ} (v : Fin d → Bool) (i₁ i₂ : Fin d) :
    Fin 4 ⊕ (↥((Finset.univ.erase i₁).erase i₂) × Fin 5) → (hypercubeGraph d).edgeSet
  | .inl ⟨0, _⟩ => ⟨hypercubeIncidentEdge v i₁, hypercubeIncidentEdge_mem_edgeSet v i₁⟩
  | .inl ⟨1, _⟩ => ⟨hypercubeIncidentEdge v i₂, hypercubeIncidentEdge_mem_edgeSet v i₂⟩
  | .inl ⟨2, _⟩ => ⟨hypercubeIncidentEdge (hypercubeFlip v i₁) i₂,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v i₁) i₂⟩
  | .inl ⟨3, _⟩ => ⟨hypercubeIncidentEdge (hypercubeFlip v i₂) i₁,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v i₂) i₁⟩
  | .inr (k, ⟨0, _⟩) => ⟨hypercubeIncidentEdge v k.1, hypercubeIncidentEdge_mem_edgeSet v k.1⟩
  | .inr (k, ⟨1, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip v i₁) k.1,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v i₁) k.1⟩
  | .inr (k, ⟨2, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip v k.1) i₁,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v k.1) i₁⟩
  | .inr (k, ⟨3, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip v i₂) k.1,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v i₂) k.1⟩
  | .inr (k, ⟨4, _⟩) => ⟨hypercubeIncidentEdge (hypercubeFlip v k.1) i₂,
      hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip v k.1) i₂⟩
@[simp] theorem val_hypercubeIncidentPairBlockMap_inl_zero {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) : (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 0) : Sym2 (Fin d → Bool)) =
      hypercubeIncidentEdge v i₁ := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inl_one {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) : (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 1) : Sym2 (Fin d → Bool)) =
      hypercubeIncidentEdge v i₂ := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inl_two {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) : (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 2) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v i₁, hypercubeFlip (hypercubeFlip v i₁) i₂) := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inl_three {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) : (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 3) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v i₂, hypercubeFlip (hypercubeFlip v i₂) i₁) := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inr_zero {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) (k : ↥((Finset.univ.erase i₁).erase i₂)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 0)) : Sym2 (Fin d → Bool)) =
      hypercubeIncidentEdge v k.1 := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inr_one {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) (k : ↥((Finset.univ.erase i₁).erase i₂)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 1)) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v i₁, hypercubeFlip (hypercubeFlip v i₁) k.1) := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inr_two {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) (k : ↥((Finset.univ.erase i₁).erase i₂)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 2)) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v k.1, hypercubeFlip (hypercubeFlip v k.1) i₁) := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inr_three {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) (k : ↥((Finset.univ.erase i₁).erase i₂)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 3)) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v i₂, hypercubeFlip (hypercubeFlip v i₂) k.1) := rfl
@[simp] theorem val_hypercubeIncidentPairBlockMap_inr_four {d : ℕ} (v : Fin d → Bool)
    (i₁ i₂ : Fin d) (k : ↥((Finset.univ.erase i₁).erase i₂)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 4)) : Sym2 (Fin d → Bool)) =
      s(hypercubeFlip v k.1, hypercubeFlip (hypercubeFlip v k.1) i₂) := rfl
@[simp] theorem card_erase_erase_univ_fin {d : ℕ} {i₁ i₂ : Fin d} (hik : i₁ ≠ i₂) :
    #((Finset.univ.erase i₁).erase i₂) = d - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]; omega

private def incidentPairBlockTag {d : ℕ} (i₁ i₂ : Fin d) :
    Fin 4 ⊕ (↥((Finset.univ.erase i₁).erase i₂) × Fin 5) → Fin d × Option (Fin d)
  | .inl ⟨0, _⟩ => (i₁, none)
  | .inl ⟨1, _⟩ => (i₂, none)
  | .inl ⟨2, _⟩ => (i₂, some i₁)
  | .inl ⟨3, _⟩ => (i₁, some i₂)
  | .inr (k, ⟨0, _⟩) => (k.1, none)
  | .inr (k, ⟨1, _⟩) => (k.1, some i₁)
  | .inr (k, ⟨2, _⟩) => (i₁, some k.1)
  | .inr (k, ⟨3, _⟩) => (k.1, some i₂)
  | .inr (k, ⟨4, _⟩) => (i₂, some k.1)
private lemma val_hypercubeIncidentPairBlockMap_eq_tag {d : ℕ} (v : Fin d → Bool) (i₁ i₂ : Fin d)
    (s : Fin 4 ⊕ (↥((Finset.univ.erase i₁).erase i₂) × Fin 5)) :
    (hypercubeIncidentPairBlockMap v i₁ i₂ s : Sym2 (Fin d → Bool)) =
      hypercubeIncidentEdge
        (match (incidentPairBlockTag i₁ i₂ s).2 with | none => v | some j => hypercubeFlip v j)
        (incidentPairBlockTag i₁ i₂ s).1 := by rcases s with r | ⟨k, r⟩ <;> fin_cases r <;> rfl
private lemma incidentPairBlockTag_ne_dir {d : ℕ} {i₁ i₂ : Fin d} (hik : i₁ ≠ i₂)
    (s : Fin 4 ⊕ (↥((Finset.univ.erase i₁).erase i₂) × Fin 5)) {j : Fin d}
    (hj : (incidentPairBlockTag i₁ i₂ s).2 = some j) : j ≠ (incidentPairBlockTag i₁ i₂ s).1 := by
  rcases s with r | ⟨k, r⟩
  · fin_cases r <;> simp only [incidentPairBlockTag, reduceCtorEq, Option.some.injEq] at hj ⊢
    exacts [hj ▸ hik, hj ▸ hik.symm]
  · have hk₂ : k.1 ≠ i₂ := (Finset.mem_erase.mp k.2).1
    have hk₁ : k.1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
    fin_cases r <;> simp only [incidentPairBlockTag, reduceCtorEq, Option.some.injEq] at hj ⊢
    exacts [hj ▸ hk₁.symm, hj ▸ hk₁, hj ▸ hk₂.symm, hj ▸ hk₂]
private def extractIncidentPairCoord {d : ℕ} (i₁ i₂ : Fin d) (p : Fin d × Option (Fin d)) :
    Option (Fin d) := if p.1 = i₁ ∨ p.1 = i₂ then p.2 else some p.1
private lemma extractIncidentPairCoord_inr {d : ℕ} (i₁ i₂ : Fin d)
    (k : ↥((Finset.univ.erase i₁).erase i₂)) (r : Fin 5) :
    extractIncidentPairCoord i₁ i₂ (incidentPairBlockTag i₁ i₂ (.inr (k, r))) = some k.1 := by
  have hk₂ : k.1 ≠ i₂ := (Finset.mem_erase.mp k.2).1
  have hk₁ : k.1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
  fin_cases r <;> simp [extractIncidentPairCoord, incidentPairBlockTag, hk₁, hk₂]
private lemma extractIncidentPairCoord_inl_ne {d : ℕ} (i₁ i₂ : Fin d)
    (k : ↥((Finset.univ.erase i₁).erase i₂)) (r : Fin 4) :
    extractIncidentPairCoord i₁ i₂ (incidentPairBlockTag i₁ i₂ (.inl r)) ≠ some k.1 := by
  have hk₂ : k.1 ≠ i₂ := (Finset.mem_erase.mp k.2).1
  have hk₁ : k.1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
  fin_cases r <;> simp [extractIncidentPairCoord, incidentPairBlockTag, hk₁.symm, hk₂.symm]

/-- For distinct coordinates `i₁ ≠ i₂`, `hypercubeIncidentPairBlockMap v i₁ i₂` is injective,
enumerating $4 + 5(d - 2)$ pairwise distinct edges of `hypercubeGraph d`. -/
theorem hypercubeIncidentPairBlockMap_injective {d : ℕ} (v : Fin d → Bool) {i₁ i₂ : Fin d}
    (hik : i₁ ≠ i₂) : Function.Injective (hypercubeIncidentPairBlockMap v i₁ i₂) := by
  intro s₁ s₂ hEq
  have hval : (hypercubeIncidentPairBlockMap v i₁ i₂ s₁ : Sym2 (Fin d → Bool)) =
      hypercubeIncidentPairBlockMap v i₁ i₂ s₂ := congrArg Subtype.val hEq
  rw [val_hypercubeIncidentPairBlockMap_eq_tag, val_hypercubeIncidentPairBlockMap_eq_tag] at hval
  have hdir : (incidentPairBlockTag i₁ i₂ s₁).1 = (incidentPairBlockTag i₁ i₂ s₂).1 :=
    (hypercubeIncidentEdge_eq_iff.mp hval).1
  have hopt : (incidentPairBlockTag i₁ i₂ s₁).2 = (incidentPairBlockTag i₁ i₂ s₂).2 := by
    cases ho₁ : (incidentPairBlockTag i₁ i₂ s₁).2 <;> cases ho₂ : (incidentPairBlockTag i₁ i₂ s₂).2
    · rfl
    · rw [ho₁, ho₂, ← hdir] at hval
      exact (hypercubeIncidentEdge_flip_ne_base v
        (hdir ▸ incidentPairBlockTag_ne_dir hik s₂ ho₂) hval.symm).elim
    · rw [ho₁, ho₂, hdir] at hval
      exact (hypercubeIncidentEdge_flip_ne_base v
        (hdir ▸ incidentPairBlockTag_ne_dir hik s₁ ho₁) hval).elim
    · rw [ho₁, ho₂, ← hdir] at hval
      exact congrArg some (hypercubeIncidentEdge_flip_inj v
        (hdir ▸ incidentPairBlockTag_ne_dir hik s₂ ho₂) hval)
  have htag : incidentPairBlockTag i₁ i₂ s₁ = incidentPairBlockTag i₁ i₂ s₂ := Prod.ext hdir hopt
  have hext := congrArg (extractIncidentPairCoord i₁ i₂) htag; have hik' := hik.symm
  clear hEq hval hdir hopt
  rcases s₁ with r₁ | ⟨k₁, r₁⟩ <;> rcases s₂ with r₂ | ⟨k₂, r₂⟩
  · fin_cases r₁ <;> fin_cases r₂ <;>
      simp only [incidentPairBlockTag, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at htag <;>
      first | rfl | (exfalso; tauto)
  · rw [extractIncidentPairCoord_inr] at hext
    exact (extractIncidentPairCoord_inl_ne i₁ i₂ k₂ r₁ hext).elim
  · rw [extractIncidentPairCoord_inr] at hext
    exact (extractIncidentPairCoord_inl_ne i₁ i₂ k₁ r₂ hext.symm).elim
  · rw [extractIncidentPairCoord_inr, extractIncidentPairCoord_inr, Option.some.injEq] at hext
    cases Subtype.ext hext
    have hk₁ : k₁.1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp k₁.2).2).1
    have hk₂ : k₁.1 ≠ i₂ := (Finset.mem_erase.mp k₁.2).1
    have hk₁' := hk₁.symm; have hk₂' := hk₂.symm
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp only [incidentPairBlockTag, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at htag <;>
      first | rfl | (exfalso; tauto)
private lemma lt_max_and_lt_max_iff {α : Type*} [LinearOrder α] (x y m : α) :
    x < max y m ∧ y < max x m ↔ max x y < m := by
  simp only [lt_max_iff, max_lt_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨Or.inr hx, Or.inr hy⟩⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  exacts [(lt_asymm hx hy).elim, ⟨hx.trans hy, hy⟩, ⟨hx, hy.trans hx⟩, ⟨hx, hy⟩]
/-- **Joint good-edge decomposition for two incident edges**: for `v : Fin d → Bool`, `i₁ ≠ i₂`,
and `ω : (hypercubeGraph d).edgeSet → ℝ`, let `b = hypercubeIncidentPairBlockMap v i₁ i₂`. Both
`b (.inl 0)` and `b (.inl 1)` satisfy `IsHypercubeGoodEdge ω` iff
`max (ω (b (.inl 0))) (ω (b (.inl 1))) < max (ω (b (.inl 2))) (ω (b (.inl 3)))` together with the
per-coordinate $5$-edge inequalities across `k : ↥((Finset.univ.erase i₁).erase i₂)`. -/
theorem isHypercubeGoodEdge_incidentPair_iff {d : ℕ} (v : Fin d → Bool) {i₁ i₂ : Fin d}
    (hik : i₁ ≠ i₂) (ω : (hypercubeGraph d).edgeSet → ℝ) :
    IsHypercubeGoodEdge ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 0)) ∧
      IsHypercubeGoodEdge ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 1)) ↔
    max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 0)))
        (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 1))) <
      max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 2)))
        (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 3))) ∧
    ∀ k : ↥((Finset.univ.erase i₁).erase i₂),
      ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 0)) <
        max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 0))))
          (max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 1))))
            (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 2))))) ∧
      ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inl 1)) <
        max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 0))))
          (max (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 3))))
            (ω (hypercubeIncidentPairBlockMap v i₁ i₂ (.inr (k, 4))))) := by
  let b := hypercubeIncidentPairBlockMap v i₁ i₂
  change IsHypercubeGoodEdge ω (b (.inl 0)) ∧ IsHypercubeGoodEdge ω (b (.inl 1)) ↔ _
  have hb0 : b (.inl 0) = ⟨hypercubeIncidentEdge v i₁, hypercubeIncidentEdge_mem_edgeSet v i₁⟩ :=
    rfl
  have hb1 : b (.inl 1) = ⟨hypercubeIncidentEdge v i₂, hypercubeIncidentEdge_mem_edgeSet v i₂⟩ :=
    rfl
  rw [hb0, hb1, isHypercubeGoodEdge_incidentEdge_iff, isHypercubeGoodEdge_incidentEdge_iff,
    ← hb0, ← hb1, ← lt_max_and_lt_max_iff]
  let i₂_in_1 : ↥(Finset.univ.erase i₁) :=
    ⟨i₂, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
  let i₁_in_2 : ↥(Finset.univ.erase i₂) := ⟨i₁, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩
  have hcommon₁ : hypercubeSquareOtherMap v i₁ (i₂_in_1, 0) = b (.inl 1) ∧
      hypercubeSquareOtherMap v i₁ (i₂_in_1, 1) = b (.inl 2) ∧
      hypercubeSquareOtherMap v i₁ (i₂_in_1, 2) = b (.inl 3) := ⟨rfl, rfl, rfl⟩
  have hcommon₂ : hypercubeSquareOtherMap v i₂ (i₁_in_2, 0) = b (.inl 0) ∧
      hypercubeSquareOtherMap v i₂ (i₁_in_2, 1) = b (.inl 3) ∧
      hypercubeSquareOtherMap v i₂ (i₁_in_2, 2) = b (.inl 2) := ⟨rfl, rfl, rfl⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_, ?_⟩, fun k ↦ ⟨h₁ ⟨k.1, (Finset.mem_erase.mp k.2).2⟩,
      h₂ ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp k.2).1, Finset.mem_univ k.1⟩⟩⟩⟩
    · have hc := h₁ i₂_in_1; rwa [hcommon₁.1, hcommon₁.2.1, hcommon₁.2.2] at hc
    · have hc := h₂ i₁_in_2
      rw [hcommon₂.1, hcommon₂.2.1, hcommon₂.2.2,
        max_comm (ω (b (.inl 3))) (ω (b (.inl 2)))] at hc; exact hc
  · rintro ⟨⟨hc₁, hc₂⟩, hall⟩; refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk₂ : k.1 = i₂
      · have hkeq : k = i₂_in_1 := Subtype.ext hk₂; subst hkeq
        rwa [hcommon₁.1, hcommon₁.2.1, hcommon₁.2.2]
      · exact (hall ⟨k.1, Finset.mem_erase.mpr ⟨hk₂, k.2⟩⟩).1
    · by_cases hk₁ : k.1 = i₁
      · have hkeq : k = i₁_in_2 := Subtype.ext hk₁; subst hkeq
        rw [hcommon₂.1, hcommon₂.2.1, hcommon₂.2.2, max_comm (ω (b (.inl 3))) (ω (b (.inl 2)))]
        exact hc₂
      · exact (hall ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp k.2).1,
          Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k.1⟩⟩⟩).2
end NeighborhoodAndIncidentPair

end Papers.arxiv_1804_09029
