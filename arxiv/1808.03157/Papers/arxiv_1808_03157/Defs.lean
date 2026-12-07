module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v3 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Definitions for the Ramsey Number of Books

Core graph-theoretic, regularity, equipartition, clique-counting, and blow-up definitions for
David Conlon's paper *"The Ramsey number of books"* (`arXiv:1808.03157v3`, *Advances in
Combinatorics* 2019:3), formalized under standard Lean axioms.

## Main declarations

- **Book Ramsey numbers and common-neighbor extensions** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.bookRamsey`: the diagonal two-color Ramsey number $r(B_n^{(k)})$ of the
    generalized book graph $B_n^{(k)} = K_k \vee I_n$ (`SimpleGraph.genBookGraph k n`).
  - `Papers.arxiv_1808_03157.multicolorBookRamsey`: the $q$-color Ramsey number $r(B_n^{(k)}; q)$.
  - `Papers.arxiv_1808_03157.cliqueExtFinset`: the finset of common neighbors in $G$ of all vertices
    in $S$,
    characterizing book containment via
    `Papers.arxiv_1808_03157.genBookGraph_isContained_iff_exists_isNClique`.
  - `Papers.arxiv_1808_03157.isEdgeRamsey₂_top_iff_forall_compl`,
    `Papers.arxiv_1808_03157.isEdgeRamsey₂_top_genBookGraph_iff`,
    `Papers.arxiv_1808_03157.bookRamsey_le_iff_forall_compl`: graph-versus-complement
    characterizations of
    two-color Ramsey arrows on complete graphs.
- **Non-strict $\varepsilon$-regular pairs and vertex subsets** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.IsEpsRegular`: non-strict $\varepsilon$-regularity of a pair $(U, W)$
    of vertex
    subsets (`|d(U', W') - d(U, W)| ≤ ε` whenever `|U'| ≥ ε |U|` and `|W'| ≥ ε |W|`), bridged to
    strict `SimpleGraph.IsUniform` via `Papers.arxiv_1808_03157.IsUniform.isEpsRegular` and
    `Papers.arxiv_1808_03157.IsEpsRegular.isUniform_of_lt`.
  - `Papers.arxiv_1808_03157.IsEpsRegularSet`: $\varepsilon$-regularity of a single vertex subset
    $U$, defined
    as $\varepsilon$-regularity of $(U, U)$.
  - `Papers.arxiv_1808_03157.card_interedges_add_compl_add_inter`,
    `Papers.arxiv_1808_03157.edgeDensity_add_compl_self`,
    `Papers.arxiv_1808_03157.edgeDensity_add_compl_of_disjoint`,
    `Papers.arxiv_1808_03157.IsEpsRegular.compl`,
    `Papers.arxiv_1808_03157.IsEpsRegularSet.compl_of_card_ge`: edge-density identities and
    regularity transfer
    to the complement graph $G^c$.
- **Indexed equitable partitions** (`Finset`, `Finpartition`):
  - `Papers.arxiv_1808_03157.IsIndexedEquipartition`: an $m$-tuple of nonempty pairwise disjoint
    finsets covering
    `Finset.univ` whose cardinalities differ by at most $1$.
  - `Papers.arxiv_1808_03157.IsEquipartition.exists_isIndexedEquipartition`: bridge from a Mathlib
    equitable
    `Finpartition` of `Finset.univ` to an indexed equitable partition.
- **Partite cliques, $K_{k+1}$ extensions, and monochromatic-part blue blow-ups** (`SimpleGraph`):
  - `Papers.arxiv_1808_03157.partiteCliques`: labeled $k$-cliques `(x : Fin k → V)` with `x i ∈ U
    i`.
  - `Papers.arxiv_1808_03157.cliqueExtensionsIn`: vertices in $S$ adjacent to every vertex of a
    tuple
    `x : Fin k → V`, with disjoint-union additivity and `Fin.snoc` fiberwise counting.
  - `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts`: a family of $k$ pairwise disjoint vertex parts
    of size $t$
    that is complete in `G_blue` between distinct parts and monochromatic (`G_red` or `G_blue`
    clique) within each part.

## Source correspondence

Source file: `Books.tex`:
- Section 1 (lines 109–123): $B_n^{(k)}$ (`SimpleGraph.genBookGraph k n`), $r(B_n^{(k)})$
  (`Papers.arxiv_1808_03157.bookRamsey`), common-neighbor characterization of book copies
  (`Papers.arxiv_1808_03157.cliqueExtFinset`,
  `Papers.arxiv_1808_03157.genBookGraph_isContained_iff_exists_isNClique`),
  and two-color complete-graph complement reformulation
  (`Papers.arxiv_1808_03157.isEdgeRamsey₂_top_genBookGraph_iff`).
- Section 2.1 (lines 140–190): $\varepsilon$-regular pairs (`Papers.arxiv_1808_03157.IsEpsRegular`),
  $\varepsilon$-regular vertex subsets (`Papers.arxiv_1808_03157.IsEpsRegularSet`), complement
  density and
  regularity transfer (`Papers.arxiv_1808_03157.card_interedges_add_compl_add_inter`,
  `Papers.arxiv_1808_03157.edgeDensity_add_compl_self`,
  `Papers.arxiv_1808_03157.edgeDensity_add_compl_of_disjoint`,
  `Papers.arxiv_1808_03157.IsEpsRegularSet.compl_of_card_ge`), equitable vertex partitions
  (`Papers.arxiv_1808_03157.IsIndexedEquipartition`,
  `Papers.arxiv_1808_03157.IsEquipartition.exists_isIndexedEquipartition`),
  labeled partite $k$-cliques (`Papers.arxiv_1808_03157.partiteCliques`), and $K_{k+1}$ extensions
  (`Papers.arxiv_1808_03157.cliqueExtensionsIn`).
- Section 2.2 (lines 194–208): blue blow-ups of $K_k$ with monochromatic clique parts of order $t$
  (`Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts`).
- Section 4 (lines 298–299): multicolor book Ramsey numbers $r(B_n^{(k)}; q)$
  (`Papers.arxiv_1808_03157.multicolorBookRamsey`).

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

/-! ### 1. Book Ramsey Numbers and Book Containment -/

section BookRamsey

/-- The diagonal two-color book Ramsey number $r(B_n^{(k)})$, defined as the least
$N \in \mathbb{N}$ such that every two-coloring of the edges of $K_N$ contains a monochromatic copy
of $B_n^{(k)} = K_k \vee I_n$ (`SimpleGraph.genBookGraph k n`). -/
@[expose] noncomputable def bookRamsey (k n : ℕ) : ℕ :=
  edgeRamseyNumber₂ (genBookGraph k n) (genBookGraph k n)

/-- Definitional unfolding of `Papers.arxiv_1808_03157.bookRamsey`. -/
theorem bookRamsey_def (k n : ℕ) :
    bookRamsey k n = edgeRamseyNumber₂ (genBookGraph k n) (genBookGraph k n) := rfl

/-- Attainment of `Papers.arxiv_1808_03157.bookRamsey`: the complete graph on `bookRamsey k n`
vertices is
two-color edge-Ramsey for `genBookGraph k n`. -/
theorem isEdgeRamsey₂_top_bookRamsey (k n : ℕ) :
    (⊤ : SimpleGraph (Fin (bookRamsey k n))).IsEdgeRamsey₂
      (genBookGraph k n) (genBookGraph k n) := by
  rw [bookRamsey_def]
  exact isEdgeRamsey₂_top_edgeRamseyNumber₂ _ _

/-- Threshold characterization of `Papers.arxiv_1808_03157.bookRamsey`: `bookRamsey k n ≤ N` if and
only if
`⊤ : SimpleGraph (Fin N)` is two-color edge-Ramsey for `genBookGraph k n`. -/
@[simp, grind =]
theorem bookRamsey_le_iff {k n N : ℕ} :
    bookRamsey k n ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ (genBookGraph k n) (genBookGraph k n) := by
  rw [bookRamsey_def, edgeRamseyNumber₂_le_iff]

/-- Strict lower-bound characterization of `Papers.arxiv_1808_03157.bookRamsey`: `N < bookRamsey k
n` if and
only if `⊤ : SimpleGraph (Fin N)` is not two-color edge-Ramsey for `genBookGraph k n`. -/
theorem lt_bookRamsey_iff {k n N : ℕ} :
    N < bookRamsey k n ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ (genBookGraph k n) (genBookGraph k n) := by
  rw [← not_le, bookRamsey_le_iff]

/-- Vertex-count lower bound on `Papers.arxiv_1808_03157.bookRamsey`: $r(B_n^{(k)}) \ge k + n$. -/
theorem add_le_bookRamsey (k n : ℕ) : k + n ≤ bookRamsey k n := by
  have h := isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_bookRamsey k n) (fun _ ↦ 0)
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- Containment monotonicity of `SimpleGraph.genBookGraph` in both spine size and page count. -/
theorem genBookGraph_mono {k₁ k₂ n₁ n₂ : ℕ} (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    genBookGraph k₁ n₁ ⊑ genBookGraph k₂ n₂ := by
  let g : Fin k₁ ⊕ Fin n₁ → Fin k₂ ⊕ Fin n₂ :=
    Sum.map (Fin.castLEEmb hk) (Fin.castLEEmb hn)
  have hinj : Function.Injective g :=
    (Fin.castLEEmb hk).injective.sumMap (Fin.castLEEmb hn).injective
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  rintro (u₁ | v₁) (u₂ | v₂) hadj
  · exact genBookGraph_adj_inl.mpr fun h ↦
      (genBookGraph_adj_inl.mp hadj) ((Fin.castLEEmb hk).injective h)
  · exact genBookGraph_adj_inl_inr _ _
  · exact genBookGraph_adj_inr_inl _ _
  · exact False.elim (genBookGraph_adj_inr.mp hadj)

/-- Monotonicity of `Papers.arxiv_1808_03157.bookRamsey` in both spine size and page count. -/
theorem bookRamsey_mono {k₁ k₂ n₁ n₂ : ℕ} (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    bookRamsey k₁ n₁ ≤ bookRamsey k₂ n₂ :=
  bookRamsey_le_iff.mpr <|
    (isEdgeRamsey₂_top_bookRamsey k₂ n₂).mono_target
      (genBookGraph_mono hk hn) (genBookGraph_mono hk hn)

/-- The multicolor book Ramsey number $r(B_n^{(k)}; q)$, defined as the least $N \in \mathbb{N}$
such that every $q$-coloring of the edges of $K_N$ contains a monochromatic copy of
$B_n^{(k)} = K_k \vee I_n$ (`SimpleGraph.genBookGraph k n`). -/
@[expose] noncomputable def multicolorBookRamsey (q k n : ℕ) : ℕ :=
  edgeRamseyNumber (fun _ : Fin q ↦ genBookGraph k n)

/-- Definitional unfolding of `Papers.arxiv_1808_03157.multicolorBookRamsey`. -/
theorem multicolorBookRamsey_def (q k n : ℕ) :
    multicolorBookRamsey q k n = edgeRamseyNumber (fun _ : Fin q ↦ genBookGraph k n) := rfl

/-- Attainment of `Papers.arxiv_1808_03157.multicolorBookRamsey`: the complete graph on
`multicolorBookRamsey q k n` vertices is $q$-color edge-Ramsey for `genBookGraph k n`. -/
theorem isEdgeRamsey_top_multicolorBookRamsey (q k n : ℕ) :
    (⊤ : SimpleGraph (Fin (multicolorBookRamsey q k n))).IsEdgeRamsey
      (fun _ : Fin q ↦ genBookGraph k n) := by
  rw [multicolorBookRamsey_def]
  exact isEdgeRamsey_top_edgeRamseyNumber _

/-- Threshold characterization of `Papers.arxiv_1808_03157.multicolorBookRamsey`:
`multicolorBookRamsey q k n ≤ N` if and only if `⊤ : SimpleGraph (Fin N)` is $q$-color edge-Ramsey
for `genBookGraph k n`. -/
@[simp, grind =]
theorem multicolorBookRamsey_le_iff {q k n N : ℕ} :
    multicolorBookRamsey q k n ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin q ↦ genBookGraph k n) := by
  rw [multicolorBookRamsey_def, edgeRamseyNumber_le_iff]

/-- Strict lower-bound characterization of `Papers.arxiv_1808_03157.multicolorBookRamsey`. -/
theorem lt_multicolorBookRamsey_iff {q k n N : ℕ} :
    N < multicolorBookRamsey q k n ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin q ↦ genBookGraph k n) := by
  rw [← not_le, multicolorBookRamsey_le_iff]

/-- For two colors, `Papers.arxiv_1808_03157.multicolorBookRamsey` coincides with
`Papers.arxiv_1808_03157.bookRamsey`. -/
@[simp]
theorem multicolorBookRamsey_two_eq_bookRamsey (k n : ℕ) :
    multicolorBookRamsey 2 k n = bookRamsey k n := by
  apply le_antisymm
  · rw [multicolorBookRamsey_le_iff, isEdgeRamsey_iff]
    intro C
    rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_bookRamsey k n) C with h₀ | h₁
    exacts [⟨0, h₀⟩, ⟨1, h₁⟩]
  · rw [bookRamsey_le_iff, isEdgeRamsey₂_iff]
    intro C
    obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorBookRamsey 2 k n) C
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- Graph-versus-complement characterization of `SimpleGraph.IsEdgeRamsey₂` on a complete graph:
`(⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁` holds if and only if every graph `G` on `V` (equipped
with decidable adjacency) contains `H₀` or its complement `Gᶜ` contains `H₁`. -/
theorem isEdgeRamsey₂_top_iff_forall_compl {V W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], H₀ ⊑ G ∨ H₁ ⊑ Gᶜ := by
  rw [isEdgeRamsey₂_iff]
  refine ⟨fun h G _ ↦ ?_, fun h C ↦ ?_⟩
  · let C : TopEdgeLabeling V (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1)
        (fun u v _ ↦ by simp only [G.adj_comm])
    have h0 : C.labelGraph 0 = G := by
      ext u v
      rw [TopEdgeLabeling.labelGraph_adj]
      change (∃ hne : u ≠ v, (if G.Adj u v then (0 : Fin 2) else 1) = 0) ↔ G.Adj u v
      exact ⟨fun ⟨_, hif⟩ ↦ by
          split_ifs at hif with hadj
          · exact hadj
          · exact absurd hif (by decide),
        fun hadj ↦ ⟨G.ne_of_adj hadj, ite_eq_left hadj⟩⟩
    have h1 : C.labelGraph 1 = Gᶜ := by
      rw [TopEdgeLabeling.labelGraph_one_eq_compl, h0]
    simpa only [h0, h1] using h C
  · classical
    rcases h (C.labelGraph 0) with h₀ | h₁
    · exact Or.inl h₀
    · rw [← TopEdgeLabeling.labelGraph_one_eq_compl] at h₁
      exact Or.inr h₁

/-- Graph-versus-complement characterization of two-color Ramsey arrows on `⊤ : SimpleGraph (Fin N)`
for generalized books `genBookGraph k n`. -/
theorem isEdgeRamsey₂_top_genBookGraph_iff {k n N : ℕ} :
    (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ (genBookGraph k n) (genBookGraph k n) ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        genBookGraph k n ⊑ G ∨ genBookGraph k n ⊑ Gᶜ :=
  isEdgeRamsey₂_top_iff_forall_compl

/-- Graph-versus-complement characterization of `bookRamsey k n ≤ N`. -/
theorem bookRamsey_le_iff_forall_compl {k n N : ℕ} :
    bookRamsey k n ≤ N ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        genBookGraph k n ⊑ G ∨ genBookGraph k n ⊑ Gᶜ :=
  bookRamsey_le_iff.trans isEdgeRamsey₂_top_genBookGraph_iff

end BookRamsey

section CliqueExtFinset

variable {V : Type*} [Fintype V]

/-- The finset of common neighbors in `G` of all vertices in `S`, i.e., those `v : V` adjacent to
every `u ∈ S`. When `S` is a $k$-clique, these are precisely the vertices extending `S` to a
$(k + 1)$-clique. -/
@[expose] def cliqueExtFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v

/-- Definitional unfolding of `Papers.arxiv_1808_03157.cliqueExtFinset`. -/
theorem cliqueExtFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cliqueExtFinset G S = Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v := rfl

/-- Congruence of `Papers.arxiv_1808_03157.cliqueExtFinset` across equal graphs with possibly
distinct
`DecidableRel` instances. -/
theorem cliqueExtFinset_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) (S : Finset V) :
    cliqueExtFinset G₁ S = cliqueExtFinset G₂ S := by
  subst hG; convert rfl

@[simp, grind =]
theorem mem_cliqueExtFinset {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ cliqueExtFinset G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [cliqueExtFinset_def]

@[simp]
theorem cliqueExtFinset_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueExtFinset G ∅ = Finset.univ := by
  ext v; simp

@[simp]
theorem cliqueExtFinset_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    cliqueExtFinset G {u} = G.neighborFinset u := by
  ext v; simp [mem_neighborFinset]

/-- Antitonicity of `Papers.arxiv_1808_03157.cliqueExtFinset` with respect to set inclusion. -/
theorem cliqueExtFinset_anti {G : SimpleGraph V} [DecidableRel G.Adj] {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) : cliqueExtFinset G S₂ ⊆ cliqueExtFinset G S₁ := fun _ hv ↦
  mem_cliqueExtFinset.mpr fun u hu ↦ (mem_cliqueExtFinset.mp hv) u (hS hu)

/-- A vertex set `S` is disjoint from its common-neighbor finset `G.cliqueExtFinset S` since `G` is
loopless. -/
theorem disjoint_cliqueExtFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Disjoint S (cliqueExtFinset G S) :=
  Finset.disjoint_left.mpr fun v hvS hvExt ↦
    G.loopless.irrefl v ((mem_cliqueExtFinset.mp hvExt) v hvS)

/-- The cardinality of `S` plus the number of its common neighbors in `G` is at most `|V|`. -/
theorem card_add_card_cliqueExtFinset_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #S + #(cliqueExtFinset G S) ≤ Fintype.card V := by
  classical
  calc #S + #(cliqueExtFinset G S)
      = #(S ∪ cliqueExtFinset G S) :=
        (Finset.card_union_of_disjoint (disjoint_cliqueExtFinset G S)).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- `SimpleGraph.genBookSize` expressed as the supremum of `#(G.cliqueExtFinset S)` over $k$-cliques
`S`. -/
theorem genBookSize_eq_sup_cliqueExtFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    genBookSize k G = (G.cliqueFinset k).sup fun S ↦ #(cliqueExtFinset G S) := by
  rw [genBookSize_def]
  refine Finset.sup_congr rfl fun S _ ↦ ?_
  congr 1; ext v; simp

/-- A finite graph `G` contains a copy of the generalized book $B_n^{(k)} = K_k \vee I_n$
(`genBookGraph k n`) if and only if `G` contains a $k$-clique `S` with at least $n$ common
neighbors. -/
theorem genBookGraph_isContained_iff_exists_isNClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {k n : ℕ} :
    genBookGraph k n ⊑ G ↔ ∃ S : Finset V, G.IsNClique k S ∧ n ≤ #(cliqueExtFinset G S) := by
  classical
  constructor
  · rintro ⟨f⟩
    let S : Finset V := Finset.univ.image fun i : Fin k ↦ f (.inl i)
    have hScl : G.IsNClique k S := by
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · simp only [S, coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at hx hy
        obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
        exact f.toHom.map_rel (genBookGraph_adj_inl.mpr fun h ↦ hxy (by rw [h]))
      · have hinj : Function.Injective (fun i : Fin k ↦ f (.inl i)) :=
          fun _ _ h ↦ Sum.inl.inj (f.injective h)
        rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    let T : Finset V := Finset.univ.image fun j : Fin n ↦ f (.inr j)
    have hTsub : T ⊆ cliqueExtFinset G S := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hw
      refine mem_cliqueExtFinset.mpr fun u hu ↦ ?_
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      exact f.toHom.map_rel (genBookGraph_adj_inl_inr i j)
    have hTcard : #T = n := by
      have hinj : Function.Injective (fun j : Fin n ↦ f (.inr j)) :=
        fun _ _ h ↦ Sum.inr.inj (f.injective h)
      rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    exact ⟨S, hScl, hTcard ▸ card_le_card hTsub⟩
  · rintro ⟨S, hScl, hn⟩
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hn
    have hdisj : Disjoint S T := (disjoint_cliqueExtFinset G S).mono_right hTsub
    let eS : Fin k ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (by simp [hScl.card_eq])).symm
    let eT : Fin n ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let f : Fin k ⊕ Fin n → V
      | .inl i => (eS i).1
      | .inr j => (eT j).1
    refine ⟨Copy.mk { toFun := f, map_rel' := ?_ } ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) hadj
      · exact hScl.isClique (eS i₁).2 (eS i₂).2 fun h ↦ hadj (eS.injective (Subtype.ext h))
      · exact (mem_cliqueExtFinset.mp (hTsub (eT j₂).2)) (eS i₁).1 (eS i₁).2
      · exact ((mem_cliqueExtFinset.mp (hTsub (eT j₁).2)) (eS i₂).1 (eS i₂).2).symm
      · exact False.elim hadj
    · rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (eS.injective (Subtype.ext h))
      · have heq : (eS i₁).1 = (eT j₂).1 := h
        exact False.elim (Finset.disjoint_left.mp hdisj (eS i₁).2 (heq ▸ (eT j₂).2))
      · have heq : (eT j₁).1 = (eS i₂).1 := h
        exact False.elim (Finset.disjoint_left.mp hdisj (eS i₂).2 (heq ▸ (eT j₁).2))
      · exact congrArg Sum.inr (eT.injective (Subtype.ext h))

end CliqueExtFinset

/-! ### 2. Non-Strict `ε`-Regularity, `ε`-Regular Subsets, and Complements -/

section EpsRegular

variable {V : Type*}

/-- Non-strict $\varepsilon$-regularity of a pair of vertex subsets $(U, W)$ in $G$: for all
$U' \subseteq U$ and $W' \subseteq W$ with $|U'| \ge \varepsilon |U|$ and
$|W'| \ge \varepsilon |W|$, the edge density satisfies $|d(U', W') - d(U, W)| \le \varepsilon$. -/
@[expose]
def IsEpsRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (U W : Finset V) : Prop :=
  ∀ ⦃U' : Finset V⦄, U' ⊆ U → ∀ ⦃W' : Finset V⦄, W' ⊆ W →
    ε * (#U : ℝ) ≤ (#U' : ℝ) → ε * (#W : ℝ) ≤ (#W' : ℝ) →
    |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsEpsRegular`. -/
theorem isEpsRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (U W : Finset V) :
    IsEpsRegular G ε U W =
      (∀ ⦃U' : Finset V⦄, U' ⊆ U → ∀ ⦃W' : Finset V⦄, W' ⊆ W →
        ε * (#U : ℝ) ≤ (#U' : ℝ) → ε * (#W : ℝ) ≤ (#W' : ℝ) →
        |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε) := rfl

@[simp, grind =]
theorem isEpsRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U W : Finset V} :
    IsEpsRegular G ε U W ↔
      ∀ ⦃U' : Finset V⦄, U' ⊆ U → ∀ ⦃W' : Finset V⦄, W' ⊆ W →
        ε * (#U : ℝ) ≤ (#U' : ℝ) → ε * (#W : ℝ) ≤ (#W' : ℝ) →
        |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε := Iff.rfl

/-- Congruence of `SimpleGraph.edgeDensity` across equal graphs with possibly distinct
`DecidableRel` instances. -/
theorem edgeDensity_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) (U W : Finset V) :
    G₁.edgeDensity U W = G₂.edgeDensity U W := by
  subst hG; convert rfl

/-- Congruence of `Papers.arxiv_1808_03157.IsEpsRegular` across equal graphs with possibly distinct
`DecidableRel` instances. -/
theorem isEpsRegular_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) {ε : ℝ} {U W : Finset V} :
    IsEpsRegular G₁ ε U W ↔ IsEpsRegular G₂ ε U W := by
  simp only [isEpsRegular_iff, edgeDensity_congr hG]

/-- Every $\varepsilon$-regular pair has $\varepsilon \ge 0$. -/
theorem IsEpsRegular.nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U W : Finset V}
    (h : IsEpsRegular G ε U W) : 0 ≤ ε := by
  by_contra! hlt
  have hU : ε * (#U : ℝ) ≤ (#(∅ : Finset V) : ℝ) := by
    simpa using mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
  have hW : ε * (#W : ℝ) ≤ (#(∅ : Finset V) : ℝ) := by
    simpa using mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
  exact (abs_nonneg _).not_gt ((h (empty_subset U) (empty_subset W) hU hW).trans_lt hlt)

/-- Symmetry of `Papers.arxiv_1808_03157.IsEpsRegular`. -/
theorem IsEpsRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U W : Finset V}
    (h : IsEpsRegular G ε U W) : IsEpsRegular G ε W U := fun W' hW' U' hU' hW hU ↦ by
  rw [G.edgeDensity_comm W' U', G.edgeDensity_comm W U]
  exact h hU' hW' hU hW

/-- Symmetry equivalence for `Papers.arxiv_1808_03157.IsEpsRegular`. -/
theorem isEpsRegular_comm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U W : Finset V} :
    IsEpsRegular G ε U W ↔ IsEpsRegular G ε W U :=
  ⟨IsEpsRegular.symm, IsEpsRegular.symm⟩

/-- Monotonicity of `Papers.arxiv_1808_03157.IsEpsRegular` in the regularity parameter
$\varepsilon$. -/
theorem IsEpsRegular.mono {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' : ℝ} {U W : Finset V}
    (h : ε ≤ ε') (hreg : IsEpsRegular G ε U W) : IsEpsRegular G ε' U W :=
  fun U' hU' W' hW' hU hW ↦
    (hreg (U' := U') (W' := W') hU' hW'
      ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hU)
      ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hW)).trans h

/-- Strict uniformity `SimpleGraph.IsUniform` implies non-strict
`Papers.arxiv_1808_03157.IsEpsRegular` at the
same parameter $\varepsilon$. -/
theorem IsUniform.isEpsRegular {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U W : Finset V}
    (h : G.IsUniform ε U W) : IsEpsRegular G ε U W :=
  fun U' hU' W' hW' hU hW ↦
    (h hU' hW' (by linarith) (by linarith)).le

/-- Non-strict `Papers.arxiv_1808_03157.IsEpsRegular` at $\varepsilon$ implies strict
`SimpleGraph.IsUniform` at
every strictly larger parameter $\varepsilon' > \varepsilon$. -/
theorem IsEpsRegular.isUniform_of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' : ℝ}
    {U W : Finset V} (hlt : ε < ε') (hreg : IsEpsRegular G ε U W) : G.IsUniform ε' U W :=
  fun U' hU' W' hW' hU hW ↦
    (hreg hU' hW'
      ((mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)).trans (by linarith))
      ((mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)).trans (by linarith))).trans_lt hlt

/-- For $\varepsilon \ge 1$, every pair of vertex subsets is $\varepsilon$-regular. -/
theorem isEpsRegular_of_one_le (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 1 ≤ ε)
    (U W : Finset V) : IsEpsRegular G ε U W := by
  intro U' _ W' _ _ _
  have h01 : 0 ≤ (G.edgeDensity U' W' : ℝ) := by exact_mod_cast G.edgeDensity_nonneg U' W'
  have h11 : (G.edgeDensity U' W' : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one U' W'
  have h02 : 0 ≤ (G.edgeDensity U W : ℝ) := by exact_mod_cast G.edgeDensity_nonneg U W
  have h12 : (G.edgeDensity U W : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one U W
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hε

/-- The empty finset on the left is $\varepsilon$-regular with any `W` whenever
$\varepsilon \ge 0$. -/
theorem isEpsRegular_empty_left (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε)
    (W : Finset V) : IsEpsRegular G ε ∅ W := by
  intro U' hU' W' _ _ _
  obtain rfl : U' = ∅ := subset_empty.mp hU'
  simpa using hε

/-- The empty finset on the right is $\varepsilon$-regular with any `U` whenever
$\varepsilon \ge 0$. -/
theorem isEpsRegular_empty_right (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε)
    (U : Finset V) : IsEpsRegular G ε U ∅ :=
  (isEpsRegular_empty_left G hε U).symm

/-- Singleton vertex subsets `{u}` and `{w}` form an $\varepsilon$-regular pair for every
$\varepsilon > 0$. -/
theorem isEpsRegular_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (u w : V) : IsEpsRegular G ε {u} {w} :=
  IsUniform.isEpsRegular (isUniform_singleton.mpr hε)

/-- Slicing inheritance for `Papers.arxiv_1808_03157.IsEpsRegular`: if $(U, W)$ is
$\varepsilon$-regular and
$U_0 \subseteq U$, $W_0 \subseteq W$ satisfy $|U_0| \ge \alpha |U|$, $|W_0| \ge \alpha |W|$ with
$\varepsilon \le \alpha \eta$ and $2 \varepsilon \le \eta$, then $(U_0, W_0)$ is $\eta$-regular and
$|d(U_0, W_0) - d(U, W)| \le \varepsilon$ (provided $\alpha \ge \varepsilon$). -/
theorem IsEpsRegular.subset {G : SimpleGraph V} [DecidableRel G.Adj] {ε α η : ℝ}
    {U W U₀ W₀ : Finset V} (hreg : IsEpsRegular G ε U W)
    (hU₀ : U₀ ⊆ U) (hW₀ : W₀ ⊆ W)
    (hcardU₀ : α * (#U : ℝ) ≤ (#U₀ : ℝ)) (hcardW₀ : α * (#W : ℝ) ≤ (#W₀ : ℝ))
    (hεα : ε ≤ α) (hεαη : ε ≤ α * η) (h2ε : 2 * ε ≤ η) :
    IsEpsRegular G η U₀ W₀ ∧ |(G.edgeDensity U₀ W₀ : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε := by
  have hε0 : 0 ≤ ε := hreg.nonneg
  have hη0 : 0 ≤ η := by linarith
  have hd₀ : |(G.edgeDensity U₀ W₀ : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε :=
    hreg hU₀ hW₀
      ((mul_le_mul_of_nonneg_right hεα (Nat.cast_nonneg _)).trans hcardU₀)
      ((mul_le_mul_of_nonneg_right hεα (Nat.cast_nonneg _)).trans hcardW₀)
  refine ⟨fun U' hU' W' hW' hU'card hW'card ↦ ?_, hd₀⟩
  have hU'_big : ε * (#U : ℝ) ≤ (#U' : ℝ) :=
    calc ε * (#U : ℝ) ≤ (α * η) * (#U : ℝ) :=
          mul_le_mul_of_nonneg_right hεαη (Nat.cast_nonneg _)
      _ = η * (α * (#U : ℝ)) := by ring
      _ ≤ η * (#U₀ : ℝ) := mul_le_mul_of_nonneg_left hcardU₀ hη0
      _ ≤ (#U' : ℝ) := hU'card
  have hW'_big : ε * (#W : ℝ) ≤ (#W' : ℝ) :=
    calc ε * (#W : ℝ) ≤ (α * η) * (#W : ℝ) :=
          mul_le_mul_of_nonneg_right hεαη (Nat.cast_nonneg _)
      _ = η * (α * (#W : ℝ)) := by ring
      _ ≤ η * (#W₀ : ℝ) := mul_le_mul_of_nonneg_left hcardW₀ hη0
      _ ≤ (#W' : ℝ) := hW'card
  have hd' : |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| ≤ ε :=
    hreg (hU'.trans hU₀) (hW'.trans hW₀) hU'_big hW'_big
  calc |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U₀ W₀ : ℝ)|
      = |((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) -
          ((G.edgeDensity U₀ W₀ : ℝ) - (G.edgeDensity U W : ℝ))| := by ring_nf
    _ ≤ |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| +
          |(G.edgeDensity U₀ W₀ : ℝ) - (G.edgeDensity U W : ℝ)| := abs_sub _ _
    _ ≤ ε + ε := add_le_add hd' hd₀
    _ ≤ η := by linarith

/-- Every ordered pair in `U ×ˢ W` is an edge of `G`, an edge of `Gᶜ`, or a diagonal pair `(x, x)`
for `x ∈ U ∩ W`. -/
theorem card_interedges_add_compl_add_inter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U W : Finset V) :
    #(G.interedges U W) + #(Gᶜ.interedges U W) + #(U ∩ W) = #U * #W := by
  let diag : Finset (V × V) := (U ×ˢ W).filter fun e ↦ e.1 = e.2
  have hdiag_card : #diag = #(U ∩ W) := by
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by
        obtain ⟨hUW, heq⟩ := mem_filter.mp he
        obtain ⟨hU, hW⟩ := mem_product.mp hUW
        exact mem_inter.mpr ⟨hU, heq ▸ hW⟩)
      (fun e₁ he₁ e₂ he₂ h ↦ Prod.ext h ((mem_filter.mp he₁).2.symm.trans
        (h.trans (mem_filter.mp he₂).2)))
      (fun x hx ↦ ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr (mem_inter.mp hx), rfl⟩, rfl⟩)
  have hdisj₁ : Disjoint (G.interedges U W) (Gᶜ.interedges U W) :=
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦
      (compl_adj G e.1 e.2 |>.mp (Gᶜ.mem_interedges_iff.mp he₂).2.2).2
        (G.mem_interedges_iff.mp he₁).2.2
  have hdisj₂ : Disjoint (G.interedges U W ∪ Gᶜ.interedges U W) diag := by
    refine Finset.disjoint_left.mpr fun e he hdiag ↦ ?_
    have heq : e.1 = e.2 := (mem_filter.mp hdiag).2
    rcases mem_union.mp he with he₁ | he₂
    · exact G.loopless.irrefl e.1 (heq ▸ (G.mem_interedges_iff.mp he₁).2.2)
    · exact (compl_adj G e.1 e.2 |>.mp (Gᶜ.mem_interedges_iff.mp he₂).2.2).1 heq
  have hunion : (G.interedges U W ∪ Gᶜ.interedges U W) ∪ diag = U ×ˢ W := by
    ext ⟨x, y⟩
    simp only [diag, mem_union, G.mem_interedges_iff, Gᶜ.mem_interedges_iff, compl_adj,
      mem_filter, mem_product]
    constructor
    · rintro ((⟨hU, hW, _⟩ | ⟨hU, hW, _⟩) | ⟨hUW, _⟩)
      · exact ⟨hU, hW⟩
      · exact ⟨hU, hW⟩
      · exact hUW
    · rintro ⟨hU, hW⟩
      by_cases hxy : x = y
      · exact Or.inr ⟨⟨hU, hW⟩, hxy⟩
      · by_cases hadj : G.Adj x y
        · exact Or.inl (Or.inl ⟨hU, hW, hadj⟩)
        · exact Or.inl (Or.inr ⟨hU, hW, hxy, hadj⟩)
  rw [← hdiag_card, ← card_union_of_disjoint hdisj₁, ← card_union_of_disjoint hdisj₂,
    hunion, card_product]

/-- On a nonempty vertex subset `U`, the self-densities of `G` and `Gᶜ` sum to `1 - 1 / |U|`. -/
theorem edgeDensity_add_compl_self [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) :
    (G.edgeDensity U U : ℝ) + (Gᶜ.edgeDensity U U : ℝ) = 1 - 1 / (#U : ℝ) := by
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hcard : (#(G.interedges U U) : ℝ) + (#(Gᶜ.interedges U U) : ℝ) + (#U : ℝ) =
      (#U : ℝ) * (#U : ℝ) := by
    have h := card_interedges_add_compl_add_inter G U U
    rw [inter_self] at h
    exact_mod_cast h
  rw [edgeDensity_def, edgeDensity_def]
  push_cast
  field_simp
  linarith

/-- Between two nonempty disjoint vertex subsets `U` and `W`, the edge densities of `G` and `Gᶜ`
sum to `1`. -/
theorem edgeDensity_add_compl_of_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty) (hUW : Disjoint U W) :
    (G.edgeDensity U W : ℝ) + (Gᶜ.edgeDensity U W : ℝ) = 1 := by
  exact_mod_cast G.edgeDensity_add_edgeDensity_compl hU hW hUW

/-- For $\varepsilon > 0$ and disjoint vertex subsets `U` and `W`, $\varepsilon$-regularity in `G`
transfers to the complement graph `Gᶜ`. -/
theorem IsEpsRegular.compl [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {U W : Finset V} (h : IsEpsRegular G ε U W) (hε : 0 < ε) (hUW : Disjoint U W) :
    IsEpsRegular Gᶜ ε U W := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact isEpsRegular_empty_left Gᶜ hε.le W
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · exact isEpsRegular_empty_right Gᶜ hε.le U
  intro U' hU' W' hW' hU hW
  have hU'ne : U'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <|
    (mul_pos hε ((Nat.cast_pos (α := ℝ)).mpr hUne.card_pos)).trans_le hU
  have hW'ne : W'.Nonempty := card_pos.mp <| (Nat.cast_pos (α := ℝ)).mp <|
    (mul_pos hε ((Nat.cast_pos (α := ℝ)).mpr hWne.card_pos)).trans_le hW
  have hc : (Gᶜ.edgeDensity U W : ℝ) = 1 - (G.edgeDensity U W : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G hUne hWne hUW]
  have hc' : (Gᶜ.edgeDensity U' W' : ℝ) = 1 - (G.edgeDensity U' W' : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G hU'ne hW'ne (hUW.mono hU' hW')]
  rw [hc, hc', sub_sub_sub_cancel_left, abs_sub_comm]
  exact h hU' hW' hU hW

/-- For $\varepsilon > 0$ and disjoint vertex subsets `U` and `W`, $\varepsilon$-regularity in `Gᶜ`
and in `G` are equivalent. -/
theorem isEpsRegular_compl_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {U W : Finset V} (hε : 0 < ε) (hUW : Disjoint U W) :
    IsEpsRegular Gᶜ ε U W ↔ IsEpsRegular G ε U W :=
  ⟨fun h ↦ (isEpsRegular_congr (compl_compl G)).mp (h.compl hε hUW),
   fun h ↦ h.compl hε hUW⟩

/-- A vertex subset `U` of `G` is $\varepsilon$-regular if the pair `(U, U)` is
$\varepsilon$-regular in `G`. -/
@[expose]
def IsEpsRegularSet (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (U : Finset V) : Prop :=
  IsEpsRegular G ε U U

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsEpsRegularSet`. -/
theorem isEpsRegularSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (U : Finset V) :
    IsEpsRegularSet G ε U = IsEpsRegular G ε U U := rfl

@[simp, grind =]
theorem isEpsRegularSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U : Finset V} :
    IsEpsRegularSet G ε U ↔ IsEpsRegular G ε U U := Iff.rfl

/-- Congruence of `Papers.arxiv_1808_03157.IsEpsRegularSet` across equal graphs with possibly
distinct
`DecidableRel` instances. -/
theorem isEpsRegularSet_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) {ε : ℝ} {U : Finset V} :
    IsEpsRegularSet G₁ ε U ↔ IsEpsRegularSet G₂ ε U := by
  simp only [isEpsRegularSet_iff, isEpsRegular_congr hG]

/-- Every $\varepsilon$-regular vertex subset satisfies $\varepsilon \ge 0$. -/
theorem IsEpsRegularSet.nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U : Finset V}
    (h : IsEpsRegularSet G ε U) : 0 ≤ ε :=
  IsEpsRegular.nonneg h

/-- Monotonicity of `Papers.arxiv_1808_03157.IsEpsRegularSet` in $\varepsilon$. -/
theorem IsEpsRegularSet.mono {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' : ℝ} {U : Finset V}
    (h : ε ≤ ε') (hreg : IsEpsRegularSet G ε U) : IsEpsRegularSet G ε' U :=
  IsEpsRegular.mono h hreg

/-- For $\varepsilon \ge 1$, every vertex subset is $\varepsilon$-regular. -/
theorem isEpsRegularSet_of_one_le (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 1 ≤ ε)
    (U : Finset V) : IsEpsRegularSet G ε U :=
  isEpsRegular_of_one_le G hε U U

/-- The empty vertex subset is $\varepsilon$-regular whenever $\varepsilon \ge 0$. -/
theorem isEpsRegularSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsRegularSet G ε ∅ :=
  isEpsRegular_empty_left G hε ∅

/-- Every singleton vertex subset `{u}` is $\varepsilon$-regular whenever $\varepsilon \ge 0$, since
`G` has no self-loops. -/
theorem isEpsRegularSet_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε)
    (u : V) : IsEpsRegularSet G ε {u} := by
  have hd_zero : ∀ A B : Finset V, A ⊆ {u} → B ⊆ {u} → G.edgeDensity A B = 0 := by
    intro A B hA hB
    have hempty : G.interedges A B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy, hadj⟩ := G.mem_interedges_iff.mp hxy
      rw [mem_singleton.mp (hA hx), mem_singleton.mp (hB hy)] at hadj
      exact G.loopless.irrefl u hadj
    simp [edgeDensity_def, hempty]
  intro U' hU' W' hW' _ _
  rw [hd_zero U' W' hU' hW', hd_zero {u} {u} Subset.rfl Subset.rfl]
  simpa using hε

/-- Strict self-uniformity `G.IsUniform ε U U` implies `G.IsEpsRegularSet ε U`. -/
theorem IsUniform.isEpsRegularSet {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {U : Finset V}
    (h : G.IsUniform ε U U) : IsEpsRegularSet G ε U :=
  IsUniform.isEpsRegular h

/-- Complement transfer for $\varepsilon$-regular subsets: if $\eta > 0$, `U` is
$(\eta / 2)$-regular in `G`, and $|U| \ge 2 / \eta^2$, then `U` is $\eta$-regular in `Gᶜ`
(absorbing the diagonal correction $1 / |U|$ vs. $|U' \cap W'| / (|U'| |W'|)$). -/
theorem IsEpsRegularSet.compl_of_card_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {η : ℝ} {U : Finset V} (hη : 0 < η) (hreg : IsEpsRegularSet G (η / 2) U)
    (hcard : 2 / η ^ 2 ≤ (#U : ℝ)) :
    IsEpsRegularSet Gᶜ η U := by
  rcases le_or_gt 1 η with h1 | hη1
  · exact isEpsRegularSet_of_one_le Gᶜ h1 U
  have hU_pos : (0 : ℝ) < (#U : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have hUne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp hU_pos)
  intro U' hU' W' hW' hU'card hW'card
  have hU'_pos : (0 : ℝ) < (#U' : ℝ) := lt_of_lt_of_le (mul_pos hη hU_pos) hU'card
  have hW'_pos : (0 : ℝ) < (#W' : ℝ) := lt_of_lt_of_le (mul_pos hη hU_pos) hW'card
  have hreg_sub : |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U U : ℝ)| ≤ η / 2 :=
    hreg hU' hW'
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hU_pos.le) hU'card)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hU_pos.le) hW'card)
  have hcU : (Gᶜ.edgeDensity U U : ℝ) = 1 - 1 / (#U : ℝ) - (G.edgeDensity U U : ℝ) := by
    linarith [edgeDensity_add_compl_self G hUne]
  have hc' : (Gᶜ.edgeDensity U' W' : ℝ) =
      1 - (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) - (G.edgeDensity U' W' : ℝ) := by
    have hcnt : (#(G.interedges U' W') : ℝ) + (#(Gᶜ.interedges U' W') : ℝ) + (#(U' ∩ W') : ℝ) =
        (#U' : ℝ) * (#W' : ℝ) := by
      exact_mod_cast card_interedges_add_compl_add_inter G U' W'
    rw [edgeDensity_def, edgeDensity_def]
    push_cast
    field_simp
    linarith
  have hx_nonneg : 0 ≤ 1 / (#U : ℝ) := by positivity
  have hx_le : 1 / (#U : ℝ) ≤ η / 2 := by
    have h1 : 1 / (#U : ℝ) ≤ 1 / (2 / η ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hcard
    have h2 : 1 / (2 / η ^ 2) = η ^ 2 / 2 := by field_simp
    have h3 : η ^ 2 ≤ η := by nlinarith
    linarith
  have hy_nonneg : 0 ≤ (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) := by positivity
  have hy_le : (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) ≤ η / 2 := by
    have hinter_le : (#(U' ∩ W') : ℝ) ≤ (#U' : ℝ) := by
      exact_mod_cast card_le_card inter_subset_left
    have h1 : (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) ≤ 1 / (#W' : ℝ) := by
      calc (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ))
          ≤ (#U' : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) := by gcongr
        _ = 1 / (#W' : ℝ) := by field_simp
    have hW'_ge : 2 / η ≤ (#W' : ℝ) := by
      calc 2 / η = η * (2 / η ^ 2) := by field_simp
        _ ≤ η * (#U : ℝ) := mul_le_mul_of_nonneg_left hcard hη.le
        _ ≤ (#W' : ℝ) := hW'card
    have h2 : 1 / (#W' : ℝ) ≤ 1 / (2 / η) :=
      one_div_le_one_div_of_le (by positivity) hW'_ge
    have h3 : 1 / (2 / η) = η / 2 := by field_simp
    linarith
  have hdiag_diff : |1 / (#U : ℝ) - (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ))| ≤ η / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hc', hcU]
  calc |(1 - (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ)) - (G.edgeDensity U' W' : ℝ)) -
        (1 - 1 / (#U : ℝ) - (G.edgeDensity U U : ℝ))|
      = |(1 / (#U : ℝ) - (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ))) -
          ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U U : ℝ))| := by ring_nf
    _ ≤ |1 / (#U : ℝ) - (#(U' ∩ W') : ℝ) / ((#U' : ℝ) * (#W' : ℝ))| +
          |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U U : ℝ)| := abs_sub _ _
    _ ≤ η / 2 + η / 2 := add_le_add hdiag_diff hreg_sub
    _ = η := add_halves η

end EpsRegular

/-! ### 3. Indexed Equitable Partitions -/

section IndexedEquipartition

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- An `m`-indexed equitable partition of `V`: a family `P : Fin m → Finset V` of nonempty pairwise
disjoint finsets whose union is `Finset.univ` and whose part sizes differ by at most `1`. -/
@[expose] def IsIndexedEquipartition (P : Fin m → Finset V) : Prop :=
  (∀ i, (P i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    Finset.univ.biUnion P = Finset.univ ∧
    ∀ i j : Fin m, ((#(P i) : ℤ) - (#(P j) : ℤ)).natAbs ≤ 1

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsIndexedEquipartition`. -/
theorem isIndexedEquipartition_def (P : Fin m → Finset V) :
    IsIndexedEquipartition P =
      ((∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = Finset.univ ∧
        ∀ i j : Fin m, ((#(P i) : ℤ) - (#(P j) : ℤ)).natAbs ≤ 1) := rfl

@[simp, grind =]
theorem isIndexedEquipartition_iff {P : Fin m → Finset V} :
    IsIndexedEquipartition P ↔
      (∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = Finset.univ ∧
        ∀ i j : Fin m, ((#(P i) : ℤ) - (#(P j) : ℤ)).natAbs ≤ 1 := Iff.rfl

/-- Every part of an indexed equitable partition is nonempty. -/
theorem IsIndexedEquipartition.nonempty {P : Fin m → Finset V} (hP : IsIndexedEquipartition P)
    (i : Fin m) : (P i).Nonempty :=
  hP.1 i

/-- Distinct parts of an indexed equitable partition are pairwise disjoint. -/
theorem IsIndexedEquipartition.pairwise_disjoint {P : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) : Pairwise (fun i j ↦ Disjoint (P i) (P j)) :=
  hP.2.1

/-- Two parts at distinct indices in an indexed equitable partition are disjoint. -/
theorem IsIndexedEquipartition.disjoint {P : Fin m → Finset V} (hP : IsIndexedEquipartition P)
    {i j : Fin m} (hij : i ≠ j) : Disjoint (P i) (P j) :=
  hP.2.1 hij

/-- The parts of an indexed equitable partition cover `Finset.univ`. -/
theorem IsIndexedEquipartition.biUnion_eq_univ {P : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) : Finset.univ.biUnion P = Finset.univ :=
  hP.2.2.1

/-- Any two part sizes in an indexed equitable partition differ by at most `1` in absolute value. -/
theorem IsIndexedEquipartition.natAbs_card_sub_le_one {P : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) (i j : Fin m) :
    ((#(P i) : ℤ) - (#(P j) : ℤ)).natAbs ≤ 1 :=
  hP.2.2.2 i j

/-- Any part size in an indexed equitable partition is at most any other part size plus `1`. -/
theorem IsIndexedEquipartition.card_le_card_add_one {P : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) (i j : Fin m) : #(P i) ≤ #(P j) + 1 := by
  have h := hP.natAbs_card_sub_le_one i j
  omega

/-- An indexed equitable partition is injective as a map `Fin m → Finset V` since its parts are
nonempty and pairwise disjoint. -/
theorem IsIndexedEquipartition.injective {P : Fin m → Finset V} (hP : IsIndexedEquipartition P) :
    Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := hP.nonempty i
  exact Finset.disjoint_left.mp (hP.disjoint hne) hx (hij ▸ hx)

/-- The sum of the part sizes of an indexed equitable partition equals `Fintype.card V`. -/
theorem IsIndexedEquipartition.sum_card_eq {P : Fin m → Finset V} (hP : IsIndexedEquipartition P) :
    ∑ i : Fin m, #(P i) = Fintype.card V := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hP.disjoint hij), hP.biUnion_eq_univ,
    Finset.card_univ]

/-- Every part of an `m`-part indexed equitable partition has size at least `Fintype.card V / m`. -/
theorem IsIndexedEquipartition.div_le_card {P : Fin m → Finset V} (hP : IsIndexedEquipartition P)
    (i : Fin m) : Fintype.card V / m ≤ #(P i) := by
  by_contra! hlt
  have hsum_lt : ∑ j : Fin m, #(P j) < ∑ _ : Fin m, (#(P i) + 1) :=
    Finset.sum_lt_sum (fun j _ ↦ hP.card_le_card_add_one j i) ⟨i, mem_univ i, Nat.lt_succ_self _⟩
  rw [hP.sum_card_eq, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
  have hmul : m * (#(P i) + 1) ≤ Fintype.card V :=
    (Nat.mul_le_mul_left m hlt).trans (Nat.mul_div_le (Fintype.card V) m)
  omega

/-- Every part of an `m`-part indexed equitable partition has size at most
`Fintype.card V / m + 1`. -/
theorem IsIndexedEquipartition.card_le_div_add_one {P : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) (i : Fin m) : #(P i) ≤ Fintype.card V / m + 1 := by
  by_contra! hgt
  have hle_all : ∀ j : Fin m, Fintype.card V / m + 1 ≤ #(P j) := fun j ↦ by
    have := hP.card_le_card_add_one i j; omega
  have hsum_ge : ∑ _ : Fin m, (Fintype.card V / m + 1) ≤ ∑ j : Fin m, #(P j) :=
    Finset.sum_le_sum fun j _ ↦ hle_all j
  rw [hP.sum_card_eq, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
  have hlt := Nat.lt_mul_div_succ (Fintype.card V) i.pos
  omega

end IndexedEquipartition

section FinpartitionBridge

open Finpartition

section IndexedEquipartitionBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Enumerating the parts of an equitable `Finpartition` of `Finset.univ` along any equivalence
`e : Fin #Q.parts ≃ Q.parts` yields a `Papers.arxiv_1808_03157.IsIndexedEquipartition`. -/
theorem IsEquipartition.isIndexedEquipartition_of_equiv
    {Q : Finpartition (Finset.univ : Finset V)} (hQ : Q.IsEquipartition)
    (e : Fin #Q.parts ≃ Q.parts) :
    IsIndexedEquipartition (fun i ↦ (e i).1) := by
  refine ⟨fun i ↦ Q.nonempty_of_mem_parts (e i).2,
    fun i j hij ↦ Q.disjoint (e i).2 (e j).2 (Subtype.coe_injective.ne (e.injective.ne hij)),
    ?_, fun i j ↦ ?_⟩
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨A, hA, hvA⟩ := Q.exists_mem (mem_univ v)
    exact ⟨e.symm ⟨A, hA⟩, by simpa using hvA⟩
  · dsimp only
    rcases hQ.card_parts_eq_average (e i).2 with hi | hi <;>
      rcases hQ.card_parts_eq_average (e j).2 with hj | hj <;> omega

/-- Every equitable `Finpartition` `Q` of `Finset.univ` admits an indexed equitable partition
`P : Fin #Q.parts → Finset V` whose parts belong to `Q.parts`. -/
theorem IsEquipartition.exists_isIndexedEquipartition
    {Q : Finpartition (Finset.univ : Finset V)} (hQ : Q.IsEquipartition) :
    ∃ P : Fin #Q.parts → Finset V,
      IsIndexedEquipartition P ∧ ∀ i : Fin #Q.parts, P i ∈ Q.parts := by
  let e : Fin #Q.parts ≃ Q.parts := Q.parts.equivFin.symm
  exact ⟨fun i ↦ (e i).1, IsEquipartition.isIndexedEquipartition_of_equiv hQ e, fun i ↦ (e i).2⟩

/-- Canonical equivalence `Fin #Q.parts ≃ Q.parts` induced by an indexed equitable partition `P`
whose parts lie in `Q.parts`. -/
@[expose] noncomputable def equivPartsOfIndexed (Q : Finpartition (Finset.univ : Finset V))
    {P : Fin #Q.parts → Finset V} (hP : IsIndexedEquipartition P)
    (hmem : ∀ i, P i ∈ Q.parts) : Fin #Q.parts ≃ Q.parts :=
  Equiv.ofBijective (fun i ↦ ⟨P i, hmem i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hP.injective (congrArg Subtype.val h), by simp⟩

@[simp]
theorem equivPartsOfIndexed_apply_coe (Q : Finpartition (Finset.univ : Finset V))
    {P : Fin #Q.parts → Finset V} (hP : IsIndexedEquipartition P)
    (hmem : ∀ i, P i ∈ Q.parts) (i : Fin #Q.parts) :
    ((equivPartsOfIndexed Q hP hmem i) : Finset V) = P i := rfl

end IndexedEquipartitionBridge

end FinpartitionBridge

/-! ### 4. Partite Cliques, `K_{k+1}` Extensions, Coloured Blow-Ups, and Witnesses -/

section PartiteCliquesAndExtensions

variable {V : Type*}

/-- The finset of labeled $k$-cliques `(x : Fin k → V)` of `G` with `x i ∈ U i` for each `i : Fin k`
and `G.Adj (x i) (x j)` whenever `i ≠ j` (where the vertex sets `U i` need not be distinct or
disjoint). -/
@[expose] def partiteCliques (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (U : Fin k → Finset V) : Finset (Fin k → V) :=
  (Fintype.piFinset U).filter fun x ↦ ∀ i j : Fin k, i ≠ j → G.Adj (x i) (x j)

/-- Definitional unfolding of `Papers.arxiv_1808_03157.partiteCliques`. -/
theorem partiteCliques_def (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (U : Fin k → Finset V) :
    partiteCliques G U =
      (Fintype.piFinset U).filter fun x ↦ ∀ i j : Fin k, i ≠ j → G.Adj (x i) (x j) := rfl

/-- Congruence of `Papers.arxiv_1808_03157.partiteCliques` across equal graphs with possibly
distinct
`DecidableRel` instances. -/
theorem partiteCliques_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) {k : ℕ} (U : Fin k → Finset V) :
    partiteCliques G₁ U = partiteCliques G₂ U := by
  subst hG; convert rfl

@[simp, grind =]
theorem mem_partiteCliques {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {U : Fin k → Finset V} {x : Fin k → V} :
    x ∈ partiteCliques G U ↔
      (∀ i : Fin k, x i ∈ U i) ∧ ∀ i j : Fin k, i ≠ j → G.Adj (x i) (x j) := by
  simp [partiteCliques_def]

/-- Characterization of `Papers.arxiv_1808_03157.partiteCliques` requiring adjacency only for `i <
j`. -/
theorem mem_partiteCliques_iff_lt {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {U : Fin k → Finset V} {x : Fin k → V} :
    x ∈ partiteCliques G U ↔
      (∀ i : Fin k, x i ∈ U i) ∧ ∀ i j : Fin k, i < j → G.Adj (x i) (x j) := by
  rw [mem_partiteCliques]
  refine and_congr_right' ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · exact (h j i hgt).symm

/-- Every tuple in `G.partiteCliques U` is injective since `G` is loopless. -/
theorem injective_of_mem_partiteCliques {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {U : Fin k → Finset V} {x : Fin k → V} (hx : x ∈ partiteCliques G U) :
    Function.Injective x := by
  intro i j hxy
  by_contra hij
  exact G.loopless.irrefl (x i) (hxy ▸ (mem_partiteCliques.mp hx).2 i j hij)

/-- The image of any tuple `x ∈ G.partiteCliques U` is a $k$-clique of `G`. -/
theorem isNClique_image_of_mem_partiteCliques [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {U : Fin k → Finset V} {x : Fin k → V}
    (hx : x ∈ partiteCliques G U) :
    G.IsNClique k (Finset.univ.image x) := by
  refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · simp only [coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact (mem_partiteCliques.mp hx).2 i j fun h ↦ hab (congrArg x h)
  · rw [Finset.card_image_of_injective _ (injective_of_mem_partiteCliques hx),
      card_univ, Fintype.card_fin]

/-- For `k = 0`, `G.partiteCliques U` has cardinality `1` (the unique empty tuple). -/
@[simp]
theorem card_partiteCliques_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Fin 0 → Finset V) : #(partiteCliques G U) = 1 := by
  have heq : partiteCliques G U = Fintype.piFinset U :=
    Finset.filter_true_of_mem fun _ _ i ↦ Fin.elim0 i
  rw [heq, Fintype.piFinset_of_isEmpty, card_univ, Fintype.card_unique]

/-- The finset of vertices `v ∈ S` extending a tuple `x : Fin k → V` by adjacency to `x i` for every
`i : Fin k`. When `x ∈ G.partiteCliques U`, these are the vertices in `S` completing `x` to a
$(k + 1)$-clique. -/
@[expose] def cliqueExtensionsIn (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (x : Fin k → V) (S : Finset V) : Finset V :=
  S.filter fun v ↦ ∀ i : Fin k, G.Adj (x i) v

/-- Definitional unfolding of `Papers.arxiv_1808_03157.cliqueExtensionsIn`. -/
theorem cliqueExtensionsIn_def (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (x : Fin k → V) (S : Finset V) :
    cliqueExtensionsIn G x S = S.filter fun v ↦ ∀ i : Fin k, G.Adj (x i) v := rfl

/-- Congruence of `Papers.arxiv_1808_03157.cliqueExtensionsIn` across equal graphs with possibly
distinct
`DecidableRel` instances. -/
theorem cliqueExtensionsIn_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ = G₂) {k : ℕ} (x : Fin k → V) (S : Finset V) :
    cliqueExtensionsIn G₁ x S = cliqueExtensionsIn G₂ x S := by
  subst hG; convert rfl

@[simp, grind =]
theorem mem_cliqueExtensionsIn {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {x : Fin k → V} {S : Finset V} {v : V} :
    v ∈ cliqueExtensionsIn G x S ↔ v ∈ S ∧ ∀ i : Fin k, G.Adj (x i) v := by
  simp [cliqueExtensionsIn_def]

@[simp]
theorem cliqueExtensionsIn_empty (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (x : Fin k → V) : cliqueExtensionsIn G x ∅ = ∅ := by
  simp [cliqueExtensionsIn_def]

/-- Monotonicity of `Papers.arxiv_1808_03157.cliqueExtensionsIn` in the target vertex subset `S`. -/
theorem cliqueExtensionsIn_mono {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {x : Fin k → V} {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    cliqueExtensionsIn G x S₁ ⊆ cliqueExtensionsIn G x S₂ :=
  Finset.filter_subset_filter _ hS

/-- Every extension of `x` in `S` belongs to `G.cliqueExtFinset (Finset.univ.image x)`. -/
theorem cliqueExtensionsIn_subset_cliqueExtFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (x : Fin k → V) (S : Finset V) :
    cliqueExtensionsIn G x S ⊆ cliqueExtFinset G (Finset.univ.image x) := fun _ hv ↦ by
  refine mem_cliqueExtFinset.mpr fun u hu ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_image.mp hu
  exact (mem_cliqueExtensionsIn.mp hv).2 i

/-- If `x ∈ G.partiteCliques U` admits at least `n` extensions in `S`, then `G` contains a copy of
`genBookGraph k n`. -/
theorem genBookGraph_isContained_of_mem_partiteCliques {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {U : Fin k → Finset V} {x : Fin k → V} {S : Finset V}
    (hx : x ∈ partiteCliques G U) (hn : n ≤ #(cliqueExtensionsIn G x S)) :
    genBookGraph k n ⊑ G := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hn
  let eT : Fin n ≃ {v // v ∈ T} := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let f : Fin k ⊕ Fin n → V
    | .inl i => x i
    | .inr j => (eT j).1
  refine ⟨Copy.mk { toFun := f, map_rel' := ?_ } ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · exact (mem_partiteCliques.mp hx).2 i₁ i₂ hadj
    · exact (mem_cliqueExtensionsIn.mp (hTsub (eT j₂).2)).2 i₁
    · exact ((mem_cliqueExtensionsIn.mp (hTsub (eT j₁).2)).2 i₂).symm
    · exact False.elim hadj
  · rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (injective_of_mem_partiteCliques hx h)
    · have heq : x i₁ = (eT j₂).1 := h
      exact False.elim (G.loopless.irrefl (x i₁)
        (heq ▸ (mem_cliqueExtensionsIn.mp (hTsub (eT j₂).2)).2 i₁))
    · have heq : (eT j₁).1 = x i₂ := h
      exact False.elim (G.loopless.irrefl (x i₂)
        (heq.symm ▸ (mem_cliqueExtensionsIn.mp (hTsub (eT j₁).2)).2 i₂))
    · exact congrArg Sum.inr (eT.injective (Subtype.ext h))

/-- `Papers.arxiv_1808_03157.cliqueExtensionsIn` distributes over `Finset.biUnion`. -/
theorem cliqueExtensionsIn_biUnion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ι : Type*} (x : Fin k → V) (s : Finset ι) (W : ι → Finset V) :
    cliqueExtensionsIn G x (s.biUnion W) = s.biUnion fun j ↦ cliqueExtensionsIn G x (W j) :=
  Finset.filter_biUnion s W _

/-- Over a pairwise disjoint family `W : ι → Finset V`, the number of clique extensions in
`Finset.univ.biUnion W` equals the sum of the extension counts in each `W j`. -/
theorem card_cliqueExtensionsIn_biUnion_of_pairwiseDisjoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin k → V) {W : ι → Finset V}
    (hW : Pairwise fun j₁ j₂ : ι ↦ Disjoint (W j₁) (W j₂)) :
    #(cliqueExtensionsIn G x (Finset.univ.biUnion W)) =
      ∑ j : ι, #(cliqueExtensionsIn G x (W j)) := by
  rw [cliqueExtensionsIn_biUnion G, Finset.card_biUnion]
  exact fun j₁ _ j₂ _ hj ↦ (hW hj).mono (filter_subset _ _) (filter_subset _ _)

/-- Fiberwise counting of `(k + 1)`-partite cliques along `Fin.snoc`: the number of labeled
`(k + 1)`-cliques across `Fin.snoc U W` equals the sum over `x ∈ G.partiteCliques U` of
`#(G.cliqueExtensionsIn x W)`. -/
theorem card_partiteCliques_snoc (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (U : Fin k → Finset V) (W : Finset V) :
    #(partiteCliques G (Fin.snoc U W)) =
      ∑ x ∈ partiteCliques G U, #(cliqueExtensionsIn G x W) := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun y _ ↦ ⟨Fin.init y, y (Fin.last k)⟩) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hmem, hadj⟩ := mem_partiteCliques.mp hy
    refine mem_sigma.mpr ⟨mem_partiteCliques.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      mem_cliqueExtensionsIn.mpr ⟨?_, fun i ↦ ?_⟩⟩
    · simpa [Fin.init] using hmem i.castSucc
    · exact hadj i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)
    · simpa using hmem (Fin.last k)
    · exact hadj i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
  · intro y₁ _ y₂ _ heq
    obtain ⟨hinit, hlast⟩ := Sigma.mk.inj_iff.mp heq
    rw [heq_eq_eq] at hlast
    funext j
    exact Fin.lastCases hlast (fun i ↦ congrFun hinit i) j
  · rintro ⟨x, v⟩ hxv
    obtain ⟨hx, hv⟩ := mem_sigma.mp hxv
    obtain ⟨hxU, hxAdj⟩ := mem_partiteCliques.mp hx
    obtain ⟨hvW, hvAdj⟩ := mem_cliqueExtensionsIn.mp hv
    refine ⟨Fin.snoc x v, mem_partiteCliques.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Fin.lastCases (by simpa using hvW) (fun i ↦ by simpa using hxU i)
    · refine Fin.lastCases ?_ (fun i ↦ ?_)
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_)
        simpa using (hvAdj j).symm
      · refine Fin.lastCases (fun _ ↦ by simpa using hvAdj i) (fun j hij ↦ ?_)
        simpa using hxAdj i j fun h ↦ hij (congrArg Fin.castSucc h)
    · simp only [Fin.init_snoc, Fin.snoc_last]

end PartiteCliquesAndExtensions

section BlueBlowUp

/-- A family `P : Fin k → Finset V` of `k` vertex subsets of `V` forms a blue blow-up of $K_k$ with
monochromatic parts of order `t` (with respect to red graph `G_red` and blue graph `G_blue`) if:
1. each part `P i` has cardinality `t`,
2. distinct parts `P i` and `P j` are disjoint,
3. every pair of vertices in distinct parts is adjacent in `G_blue`, and
4. each part `P i` is either a clique in `G_red` or a clique in `G_blue`. -/
@[expose] def IsBlueBlowUpMonoParts {V : Type*} (G_red G_blue : SimpleGraph V) (k t : ℕ)
    (P : Fin k → Finset V) : Prop :=
  (∀ i, #(P i) = t) ∧
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G_blue.Adj u v) ∧
    ∀ i, G_red.IsClique (P i : Set V) ∨ G_blue.IsClique (P i : Set V)

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts`. -/
theorem isBlueBlowUpMonoParts_def {V : Type*} (G_red G_blue : SimpleGraph V) (k t : ℕ)
    (P : Fin k → Finset V) :
    IsBlueBlowUpMonoParts G_red G_blue k t P =
      ((∀ i, #(P i) = t) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G_blue.Adj u v) ∧
        ∀ i, G_red.IsClique (P i : Set V) ∨ G_blue.IsClique (P i : Set V)) := rfl

@[simp, grind =]
theorem isBlueBlowUpMonoParts_iff {V : Type*} {G_red G_blue : SimpleGraph V} {k t : ℕ}
    {P : Fin k → Finset V} :
    IsBlueBlowUpMonoParts G_red G_blue k t P ↔
      (∀ i, #(P i) = t) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G_blue.Adj u v) ∧
        ∀ i, G_red.IsClique (P i : Set V) ∨ G_blue.IsClique (P i : Set V) := Iff.rfl

/-- Upward monotonicity of `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts` in both color graphs. -/
theorem IsBlueBlowUpMonoParts.mono {V : Type*} {G_red G_red' G_blue G_blue' : SimpleGraph V}
    {k t : ℕ} {P : Fin k → Finset V} (hred : G_red ≤ G_red') (hblue : G_blue ≤ G_blue')
    (h : IsBlueBlowUpMonoParts G_red G_blue k t P) :
    IsBlueBlowUpMonoParts G_red' G_blue' k t P :=
  ⟨h.1, h.2.1, fun i j hij u hu v hv ↦ hblue (h.2.2.1 i j hij u hu v hv),
    fun i ↦ (h.2.2.2 i).imp (·.mono hred) (·.mono hblue)⟩

/-- Each part of `IsBlueBlowUpMonoParts G_red G_blue k t P` is a $t$-clique in `G_red` or a
$t$-clique in `G_blue`. -/
theorem IsBlueBlowUpMonoParts.isNClique_part {V : Type*} {G_red G_blue : SimpleGraph V}
    {k t : ℕ} {P : Fin k → Finset V} (h : IsBlueBlowUpMonoParts G_red G_blue k t P) (i : Fin k) :
    G_red.IsNClique t (P i) ∨ G_blue.IsNClique t (P i) :=
  (h.2.2.2 i).imp (fun hcl ↦ ⟨hcl, h.1 i⟩) (fun hcl ↦ ⟨hcl, h.1 i⟩)

end BlueBlowUp

/-! ### 5. Concrete Sanity and Separation Witnesses -/

section Witnesses

/-- Exact small-parameter evaluation: $r(B_2^{(1)}) = 3$, since $B_2^{(1)} = K_1 \vee I_2 \cong P_3$
has $3$ vertices and every two-coloring of $K_3$ contains a monochromatic $P_3$. -/
theorem bookRamsey_one_two : bookRamsey 1 2 = 3 := by
  apply le_antisymm
  · rw [bookRamsey_le_iff]
    let e : genBookGraph 1 2 ≃g pathGraph 3 :=
      { toFun := fun
          | .inl _ => 1
          | .inr 0 => 0
          | .inr 1 => 2
        invFun := fun
          | 0 => .inr 0
          | 1 => .inl 0
          | 2 => .inr 1
        left_inv := by
          rintro (u | v)
          · fin_cases u; rfl
          · fin_cases v
            · rfl
            · rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl
        map_rel_iff' := by
          rintro (u₁ | v₁) (u₂ | v₂)
          · fin_cases u₁; fin_cases u₂; decide
          · fin_cases u₁; fin_cases v₂ <;> decide
          · fin_cases v₁ <;> fin_cases u₂ <;> decide
          · fin_cases v₁ <;> fin_cases v₂ <;> decide }
    exact (isEdgeRamsey₂_iff_of_target_iso e e).mpr isEdgeRamsey₂_top_fin_three_pathGraph_three
  · exact add_le_bookRamsey 1 2

/-- Separation witness at $\varepsilon = 0$ on `Fin 2`: `⊥` is $0$-regular between `{0}` and `{1}`,
whereas strict `IsUniform 0` fails and the complement `⊤ = ⊥ᶜ` is not $0$-regular between `{0}` and
`{1}` (confirming sharpness of `0 < ε` in `Papers.arxiv_1808_03157.IsEpsRegular.compl`). -/
theorem isEpsRegular_zero_separation_fin_two :
    IsEpsRegular (⊥ : SimpleGraph (Fin 2)) 0 {0} {1} ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsUniform (0 : ℝ) {0} {1} ∧
      ¬ IsEpsRegular (⊤ : SimpleGraph (Fin 2)) 0 {0} {1} := by
  refine ⟨?_, not_isUniform_zero, ?_⟩
  · intro U' _ W' _ _ _
    have h0 : ∀ A B : Finset (Fin 2), (⊥ : SimpleGraph (Fin 2)).edgeDensity A B = 0 := by
      intro A B; simp [edgeDensity_def, interedges_def]
    rw [h0 U' W', h0 {0} {1}]
    simp
  · intro h
    have hle := h (empty_subset {0}) (empty_subset {1}) (by simp) (by simp)
    have hinter : (⊤ : SimpleGraph (Fin 2)).interedges {0} {1} = {(0, 1)} := by decide
    have hd1 : (⊤ : SimpleGraph (Fin 2)).edgeDensity {0} {1} = 1 := by
      simp [edgeDensity_def, hinter]
    rw [edgeDensity_empty_left, hd1] at hle
    norm_num at hle

/-- Nontrivial positive and negative witnesses for `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts`
on `Fin 4`
with `k = 2` parts of size `t = 2`: taking `G_red` to be the disjoint union of two edges `{0, 1}`
and `{2, 3}` and `G_blue = G_redᶜ` ($K_{2, 2}$), the partition `0 ↦ {0, 1}`, `1 ↦ {2, 3}` satisfies
`IsBlueBlowUpMonoParts`, whereas `0 ↦ {0, 2}`, `1 ↦ {1, 3}` fails cross-part blue completeness. -/
theorem isBlueBlowUpMonoParts_fin_four_witness :
    let G_red : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v ↦ u.1 / 2 = v.1 / 2
    IsBlueBlowUpMonoParts G_red G_redᶜ 2 2 (fun i ↦ if i = 0 then {0, 1} else {2, 3}) ∧
      ¬ IsBlueBlowUpMonoParts G_red G_redᶜ 2 2 (fun i ↦ if i = 0 then {0, 2} else {1, 3}) := by
  intro G_red
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · dsimp only
      intro u hu v hv
      fin_cases u <;> fin_cases v <;> simp_all [G_red, compl_adj]
    · dsimp only
      intro u hu v hv
      fin_cases u <;> fin_cases v <;> simp_all [G_red, compl_adj]
    · exact (hij rfl).elim
  · intro i
    left
    fin_cases i <;>
      · dsimp only
        intro u hu v hv huv
        fin_cases u <;> fin_cases v <;> simp_all [G_red]
  · intro h
    have hadj := h.2.2.1 0 1 (by decide) 0 (by simp) 1 (by simp)
    simp [G_red, compl_adj] at hadj

end Witnesses

end Papers.arxiv_1808_03157
