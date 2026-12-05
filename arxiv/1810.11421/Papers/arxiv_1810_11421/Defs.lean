module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421v1,
   https://arxiv.org/abs/1810.11421v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CommonNeighborhood
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddCycleTransversal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Maximal Induced Biclique Enumeration and OCT Decompositions

This module defines the graph-theoretic notions from Section 2.2 of Kloster, Sullivan, and
van der Poel (`arXiv:1810.11421v1`): independent-from sets `I(S)`, completely-connected sets `C(S)`,
maximal independent sets in induced subgraphs, induced and maximal induced bicliques (MIBs),
crossing and maximal crossing bicliques (MCBs), and odd cycle transversal (OCT) decompositions
`G[L, R, O]`. It also establishes the Moon–Moser bound `I_O ≤ 3^(n_O / 3)` on the number of
maximal independent sets and the star-forest arboricity bound `≤ n_O` for induced subgraphs
composed of an independent set and at most `n_O` additional vertices.

## Main definitions

- `Papers.arxiv_1810_11421.indepFrom`, `Papers.arxiv_1810_11421.commonNeigh`: the sets
  `I(S)` and `C(S)` of vertices non-adjacent or completely adjacent to `S`.
- `Papers.arxiv_1810_11421.IsMaximalIndepIn`: maximal independent set within a vertex subset `U`.
- `Papers.arxiv_1810_11421.IsInducedBiclique`,
  `Papers.arxiv_1810_11421.IsMaximalInducedBiclique`: induced and maximal induced bicliques
  (MIBs), together with the unordered finset `mibSet` and count `mibCount`.
- `Papers.arxiv_1810_11421.IsCrossingBiclique`,
  `Papers.arxiv_1810_11421.IsMaximalCrossingBiclique`: crossing and maximal crossing bicliques
  (MCBs), together with `mcbFinset` and `mcbCount`.
- `Papers.arxiv_1810_11421.OctDecomposition`: partition `V = L ⊔ R ⊔ O` with `L` and `R`
  independent, bridged to `SimpleGraph.IsOddCycleTransversal`.

## Main results

- `Papers.arxiv_1810_11421.OctDecomposition.isOddCycleTransversal`: `O` is an odd cycle
  transversal of `G`.
- `Papers.arxiv_1810_11421.card_maximalIndepFinsetsIn_pow_three_le` and
  `Papers.arxiv_1810_11421.card_maximalIndepFinsetsIn_le_rpow`: the Moon–Moser theorem
  `|MIS(G[U])| ≤ 3^(|U| / 3)`.
- `Papers.arxiv_1810_11421.exists_starForest_cover_of_indep_union`: every subgraph on `R' ∪ O'`
  with `R'` independent has its edges covered by `|O'|` acyclic (star) subgraphs.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph

section Neighborhoods

variable {V : Type*} [Fintype V]

/-- `indepFrom G S` is the set `I(S)` of vertices in `V` non-adjacent to every vertex in `S`. -/
@[expose] def indepFrom (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ S, ¬ G.Adj v u

/-- `commonNeigh G S` is the set `C(S)` of vertices in `V` adjacent to every vertex in `S`. -/
@[expose] def commonNeigh (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj v u

@[simp]
theorem mem_indepFrom {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ indepFrom G S ↔ ∀ u ∈ S, ¬ G.Adj v u := by
  simp [indepFrom]

@[simp]
theorem mem_commonNeigh {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ commonNeigh G S ↔ ∀ u ∈ S, G.Adj v u := by
  simp [commonNeigh]

@[simp]
theorem indepFrom_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepFrom G ∅ = Finset.univ := by
  ext v; simp

@[simp]
theorem commonNeigh_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    commonNeigh G ∅ = Finset.univ := by
  ext v; simp

/-- `commonNeigh` coincides with `CslibFrontier`'s `SimpleGraph.commonNeighborhood`. -/
theorem commonNeigh_eq_commonNeighborhood [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} : commonNeigh G S = G.commonNeighborhood S := by
  ext v
  simp only [mem_commonNeigh, SimpleGraph.mem_commonNeighborhood]
  constructor
  · intro h
    refine ⟨fun hv ↦ G.loopless.irrefl v (h v hv), fun t ht ↦ (h t ht).symm⟩
  · intro ⟨_, h⟩ u hu
    exact (h u hu).symm

/-- `C({v})` is the neighbor finset `N(v)`. -/
theorem commonNeigh_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    commonNeigh G {v} = G.neighborFinset v := by
  ext u
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

/-- `I({v})` is the complement of the neighbor finset `N(v)`. -/
theorem indepFrom_singleton [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    indepFrom G {v} = Finset.univ \ G.neighborFinset v := by
  ext u
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

/-- `indepFrom` is antitone in its argument. -/
theorem indepFrom_anti {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} (h : S ⊆ T) :
    indepFrom G T ⊆ indepFrom G S :=
  fun _ hv ↦ mem_indepFrom.mpr fun u hu ↦ mem_indepFrom.mp hv u (h hu)

/-- `commonNeigh` is antitone in its argument. -/
theorem commonNeigh_anti {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} (h : S ⊆ T) :
    commonNeigh G T ⊆ commonNeigh G S :=
  fun _ hv ↦ mem_commonNeigh.mpr fun u hu ↦ mem_commonNeigh.mp hv u (h hu)

/-- `I(S ∪ T) = I(S) ∩ I(T)`. -/
theorem indepFrom_union [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : indepFrom G (S ∪ T) = indepFrom G S ∩ indepFrom G T := by
  ext v
  simp only [mem_indepFrom, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inl hu), fun u hu ↦ h u (Or.inr hu)⟩,
    fun ⟨hS, hT⟩ u hu ↦ hu.elim (hS u) (hT u)⟩

/-- `C(S ∪ T) = C(S) ∩ C(T)`. -/
theorem commonNeigh_union [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : commonNeigh G (S ∪ T) = commonNeigh G S ∩ commonNeigh G T := by
  ext v
  simp only [mem_commonNeigh, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inl hu), fun u hu ↦ h u (Or.inr hu)⟩,
    fun ⟨hS, hT⟩ u hu ↦ hu.elim (hS u) (hT u)⟩

/-- Because `G` is loopless, `S` is disjoint from `C(S)`. -/
theorem disjoint_commonNeigh_self {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    Disjoint S (commonNeigh G S) := by
  rw [Finset.disjoint_left]
  intro v hvS hvC
  exact G.loopless.irrefl v (mem_commonNeigh.mp hvC v hvS)

/-- For nonempty `S`, `I(S)` and `C(S)` are disjoint. -/
theorem disjoint_indepFrom_commonNeigh {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : S.Nonempty) : Disjoint (indepFrom G S) (commonNeigh G S) := by
  rw [Finset.disjoint_left]
  obtain ⟨u, hu⟩ := hS
  intro v hvI hvC
  exact mem_indepFrom.mp hvI u hu (mem_commonNeigh.mp hvC u hu)

end Neighborhoods

section MaximalIndep

variable {V : Type*}

/-- `IsMaximalIndepIn G U I` asserts that `I ⊆ U` is an inclusion-maximal independent set in the
induced subgraph `G[U]`. -/
structure IsMaximalIndepIn (G : SimpleGraph V) (U I : Finset V) : Prop where
  /-- `I` is contained in `U`. -/
  subset : I ⊆ U
  /-- `I` is an independent set in `G`. -/
  isIndep : G.IsIndepSet (I : Set V)
  /-- Every vertex of `U \ I` has a neighbor in `I`. -/
  exists_adj : ∀ v ∈ U, v ∉ I → ∃ u ∈ I, G.Adj v u

/-- Equivalent inclusion-maximality characterization of `IsMaximalIndepIn`. -/
theorem isMaximalIndepIn_iff {G : SimpleGraph V} {U I : Finset V} :
    IsMaximalIndepIn G U I ↔
      I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧
        ∀ J : Finset V, J ⊆ U → G.IsIndepSet (J : Set V) → I ⊆ J → J = I := by
  classical
  constructor
  · intro h
    refine ⟨h.subset, h.isIndep, fun J hJU hJind hIJ ↦ Finset.Subset.antisymm (fun v hvJ ↦ ?_) hIJ⟩
    by_contra hvI
    obtain ⟨u, huI, hadj⟩ := h.exists_adj v (hJU hvJ) hvI
    exact hJind hvJ (hIJ huI) (G.ne_of_adj hadj) hadj
  · rintro ⟨hIU, hIind, hmax⟩
    refine ⟨hIU, hIind, fun v hvU hvI ↦ ?_⟩
    by_contra! hno
    have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact hno y hy hadj
      · exact hno x hx hadj.symm
      · exact hIind hx hy hxy hadj
    have heq := hmax (insert v I) (Finset.insert_subset_iff.mpr ⟨hvU, hIU⟩) hind
      (Finset.subset_insert v I)
    exact hvI (heq ▸ Finset.mem_insert_self v I)

/-- Explicit domination characterization of `IsMaximalIndepIn`. -/
theorem isMaximalIndepIn_iff_exists_adj {G : SimpleGraph V} {U I : Finset V} :
    IsMaximalIndepIn G U I ↔
      I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ ∀ v ∈ U, v ∉ I → ∃ u ∈ I, G.Adj v u :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

instance instDecidableIsMaximalIndepIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U I : Finset V) : Decidable (IsMaximalIndepIn G U I) :=
  decidable_of_iff
    (I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ ∀ v ∈ U, v ∉ I → ∃ u ∈ I, G.Adj v u)
    isMaximalIndepIn_iff_exists_adj.symm

/-- Every independent subset of `U` extends to a maximal independent set of `G[U]`. -/
theorem exists_isMaximalIndepIn_superset (G : SimpleGraph V) {U I : Finset V}
    (hIU : I ⊆ U) (hIind : G.IsIndepSet (I : Set V)) :
    ∃ J : Finset V, I ⊆ J ∧ IsMaximalIndepIn G U J := by
  classical
  have haux : ∀ k : ℕ, ∀ I : Finset V, I ⊆ U → G.IsIndepSet (I : Set V) →
      (U \ I).card ≤ k → ∃ J : Finset V, I ⊆ J ∧ IsMaximalIndepIn G U J := by
    intro k
    induction k with
    | zero =>
      intro I hIU hIind hcard
      have hU : U \ I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨I, Finset.Subset.rfl, hIU, hIind, fun v hvU hvI ↦ ?_⟩
      exact absurd (Finset.mem_sdiff.mpr ⟨hvU, hvI⟩) (hU ▸ Finset.notMem_empty v)
    | succ k ih =>
      intro I hIU hIind hcard
      by_cases hmax : ∀ v ∈ U, v ∉ I → ∃ u ∈ I, G.Adj v u
      · exact ⟨I, Finset.Subset.rfl, hIU, hIind, hmax⟩
      · push Not at hmax
        obtain ⟨v, hvU, hvI, hno⟩ := hmax
        have hind' : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact hno y hy hadj
          · exact hno x hx hadj.symm
          · exact hIind hx hy hxy hadj
        have hsub' : insert v I ⊆ U := Finset.insert_subset_iff.mpr ⟨hvU, hIU⟩
        have hcard' : (U \ insert v I).card ≤ k := by
          have hlt : (U \ insert v I).card < (U \ I).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v I),
               fun heq ↦ by
                 have hvmem : v ∈ U \ I := Finset.mem_sdiff.mpr ⟨hvU, hvI⟩
                 rw [← heq] at hvmem
                 exact (Finset.mem_sdiff.mp hvmem).2 (Finset.mem_insert_self v I)⟩)
          omega
        obtain ⟨J, hIJ, hJmax⟩ := ih (insert v I) hsub' hind' hcard'
        exact ⟨J, (Finset.subset_insert v I).trans hIJ, hJmax⟩
  exact haux (U \ I).card I hIU hIind le_rfl

/-- If `J` is an independent set containing a maximal independent set `I` of `G[U']`, then
`J ∩ U' = I`. -/
theorem inter_eq_of_isMaximalIndepIn [DecidableEq V] {G : SimpleGraph V} {U' I J : Finset V}
    (hI : IsMaximalIndepIn G U' I) (hJ : G.IsIndepSet (J : Set V)) (hIJ : I ⊆ J) :
    J ∩ U' = I := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨hvJ, hvU'⟩ := Finset.mem_inter.mp hv
    by_contra hvI
    obtain ⟨u, huI, hadj⟩ := hI.exists_adj v hvU' hvI
    exact hJ hvJ (hIJ huI) (G.ne_of_adj hadj) hadj
  · exact Finset.subset_inter hIJ hI.subset

/-- The finset of all maximal independent sets of `G[U]`. -/
def maximalIndepFinsetsIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun I ↦ IsMaximalIndepIn G U I

@[simp]
theorem mem_maximalIndepFinsetsIn [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U I : Finset V} : I ∈ maximalIndepFinsetsIn G U ↔ IsMaximalIndepIn G U I := by
  simp only [maximalIndepFinsetsIn, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.subset

/-- Every vertex subset `U` has at least one maximal independent set in `G[U]`. -/
theorem maximalIndepFinsetsIn_nonempty [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : (maximalIndepFinsetsIn G U).Nonempty := by
  obtain ⟨J, _, hJ⟩ := exists_isMaximalIndepIn_superset G (Finset.empty_subset U) (by simp)
  exact ⟨J, mem_maximalIndepFinsetsIn.mpr hJ⟩

/-- Every maximal independent set of a nonempty subset `U` is nonempty. -/
theorem isMaximalIndepIn_nonempty_of_nonempty {G : SimpleGraph V} {U I : Finset V}
    (hU : U.Nonempty) (hI : IsMaximalIndepIn G U I) : I.Nonempty := by
  obtain ⟨v, hv⟩ := hU
  by_contra hIe
  rw [Finset.not_nonempty_iff_eq_empty] at hIe
  subst hIe
  obtain ⟨u, hu, _⟩ := hI.exists_adj v hv (Finset.notMem_empty v)
  exact Finset.notMem_empty u hu

end MaximalIndep

section Bicliques

variable {V : Type*}

/-- `IsInducedBiclique G A B` means `A` and `B` are nonempty independent sets in `G` with every
vertex of `A` adjacent to every vertex of `B` (which implies `Disjoint A B` since `G` is
loopless). -/
structure IsInducedBiclique (G : SimpleGraph V) (A B : Finset V) : Prop where
  /-- Left side is nonempty. -/
  left_nonempty : A.Nonempty
  /-- Right side is nonempty. -/
  right_nonempty : B.Nonempty
  /-- Left side is an independent set. -/
  left_indep : G.IsIndepSet (A : Set V)
  /-- Right side is an independent set. -/
  right_indep : G.IsIndepSet (B : Set V)
  /-- Every vertex in `A` is adjacent to every vertex in `B`. -/
  complete : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- The two sides of an induced biclique are disjoint. -/
theorem IsInducedBiclique.disjoint {G : SimpleGraph V} {A B : Finset V}
    (h : IsInducedBiclique G A B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  exact G.loopless.irrefl v (h.complete v hvA v hvB)

/-- Swapping the two sides of an induced biclique yields an induced biclique. -/
theorem IsInducedBiclique.symm {G : SimpleGraph V} {A B : Finset V}
    (h : IsInducedBiclique G A B) : IsInducedBiclique G B A where
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  left_indep := h.right_indep
  right_indep := h.left_indep
  complete := fun b hb a ha ↦ (h.complete a ha b hb).symm

instance instDecidableIsInducedBiclique [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Decidable (IsInducedBiclique G A B) :=
  decidable_of_iff
    (A.Nonempty ∧ B.Nonempty ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
     fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- For nonempty induced bicliques, vertex-set inclusion `A ∪ B ⊆ A' ∪ B'` forces the bipartition
to respect containment up to swapping the two sides. -/
theorem IsInducedBiclique.subset_union_iff [DecidableEq V] {G : SimpleGraph V}
    {A B A' B' : Finset V} (h : IsInducedBiclique G A B) (h' : IsInducedBiclique G A' B') :
    A ∪ B ⊆ A' ∪ B' ↔ (A ⊆ A' ∧ B ⊆ B') ∨ (A ⊆ B' ∧ B ⊆ A') := by
  constructor
  · intro hsub
    obtain ⟨a₀, ha₀⟩ := h.left_nonempty
    obtain ⟨b₀, hb₀⟩ := h.right_nonempty
    have ha₀' : a₀ ∈ A' ∪ B' := hsub (Finset.mem_union_left B ha₀)
    rcases Finset.mem_union.mp ha₀' with ha₀A' | ha₀B'
    · left
      have hBB' : B ⊆ B' := by
        intro b hb
        rcases Finset.mem_union.mp (hsub (Finset.mem_union_right A hb)) with hbA' | hbB'
        · exfalso
          exact h'.left_indep ha₀A' hbA' (G.ne_of_adj (h.complete a₀ ha₀ b hb))
            (h.complete a₀ ha₀ b hb)
        · exact hbB'
      have hAA' : A ⊆ A' := by
        intro a ha
        rcases Finset.mem_union.mp (hsub (Finset.mem_union_left B ha)) with haA' | haB'
        · exact haA'
        · exfalso
          exact h'.right_indep haB' (hBB' hb₀) (G.ne_of_adj (h.complete a ha b₀ hb₀))
            (h.complete a ha b₀ hb₀)
      exact ⟨hAA', hBB'⟩
    · right
      have hBA' : B ⊆ A' := by
        intro b hb
        rcases Finset.mem_union.mp (hsub (Finset.mem_union_right A hb)) with hbA' | hbB'
        · exact hbA'
        · exfalso
          exact h'.right_indep ha₀B' hbB' (G.ne_of_adj (h.complete a₀ ha₀ b hb))
            (h.complete a₀ ha₀ b hb)
      have hAB' : A ⊆ B' := by
        intro a ha
        rcases Finset.mem_union.mp (hsub (Finset.mem_union_left B ha)) with haA' | haB'
        · exfalso
          exact h'.left_indep haA' (hBA' hb₀) (G.ne_of_adj (h.complete a ha b₀ hb₀))
            (h.complete a ha b₀ hb₀)
        · exact haB'
      exact ⟨hAB', hBA'⟩
  · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
    · exact Finset.union_subset_union hA hB
    · rw [Finset.union_comm A' B']
      exact Finset.union_subset_union hA hB

/-- Two induced bicliques with the same vertex set have the same unordered bipartition. -/
theorem IsInducedBiclique.sym2_eq_of_union_eq [DecidableEq V] {G : SimpleGraph V}
    {A B A' B' : Finset V} (h : IsInducedBiclique G A B) (h' : IsInducedBiclique G A' B')
    (heq : A ∪ B = A' ∪ B') : s(A, B) = s(A', B') := by
  have h1 := (h.subset_union_iff h').mp heq.subset
  have h2 := (h'.subset_union_iff h).mp heq.symm.subset
  rcases h1 with ⟨hAA', hBB'⟩ | ⟨hAB', hBA'⟩
  · rcases h2 with ⟨hA'A, hB'B⟩ | ⟨hA'B, hB'A⟩
    · rw [Finset.Subset.antisymm hAA' hA'A, Finset.Subset.antisymm hBB' hB'B]
    · exfalso
      obtain ⟨a, ha⟩ := h.left_nonempty
      exact Finset.disjoint_left.mp h.disjoint ha (hA'B (hAA' ha))
  · rcases h2 with ⟨hA'A, hB'B⟩ | ⟨hA'B, hB'A⟩
    · exfalso
      obtain ⟨a, ha⟩ := h.left_nonempty
      exact Finset.disjoint_left.mp h.disjoint ha (hB'B (hAB' ha))
    · rw [Finset.Subset.antisymm hAB' hB'A, Finset.Subset.antisymm hBA' hA'B, Sym2.eq_swap]

/-- `IsMaximalInducedBiclique G A B` (MIB) means `A × B` is an induced biclique not properly
contained in any induced biclique of `G`. -/
structure IsMaximalInducedBiclique [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) : Prop
    where
  /-- `A × B` is an induced biclique. -/
  biclique : IsInducedBiclique G A B
  /-- No induced biclique strictly contains `A ∪ B`. -/
  maximal : ∀ A' B' : Finset V, IsInducedBiclique G A' B' →
    A ∪ B ⊆ A' ∪ B' → A' ∪ B' = A ∪ B

/-- Swapping the two sides of a maximal induced biclique yields a maximal induced biclique. -/
theorem IsMaximalInducedBiclique.symm [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsMaximalInducedBiclique G A B) : IsMaximalInducedBiclique G B A where
  biclique := h.biclique.symm
  maximal := fun A' B' h' hsub ↦ by
    rw [Finset.union_comm B A] at hsub ⊢
    exact h.maximal A' B' h' hsub

/-- Local vertex-addition characterization of maximal induced bicliques: an induced biclique
`A × B` is maximal iff no vertex outside `A` can be added to `A` and no vertex outside `B` can
be added to `B`. -/
theorem isMaximalInducedBiclique_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} :
    IsMaximalInducedBiclique G A B ↔
      IsInducedBiclique G A B ∧
        (∀ v : V, v ∉ A → v ∈ indepFrom G A → v ∈ commonNeigh G B → False) ∧
        (∀ v : V, v ∉ B → v ∈ indepFrom G B → v ∈ commonNeigh G A → False) := by
  constructor
  · intro h
    refine ⟨h.biclique, ?_, ?_⟩
    · intro v hvA hvIA hvCB
      have hvB : v ∉ B := fun hvB ↦
        let ⟨a, ha⟩ := h.biclique.left_nonempty
        mem_indepFrom.mp hvIA a ha (h.biclique.complete a ha v hvB).symm
      have hbic' : IsInducedBiclique G (insert v A) B := {
        left_nonempty := Finset.insert_nonempty v A
        right_nonempty := h.biclique.right_nonempty
        left_indep := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact mem_indepFrom.mp hvIA y hy hadj
          · exact mem_indepFrom.mp hvIA x hx hadj.symm
          · exact h.biclique.left_indep hx hy hxy hadj
        right_indep := h.biclique.right_indep
        complete := fun a ha b hb ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact mem_commonNeigh.mp hvCB b hb
          · exact h.biclique.complete a ha b hb }
      have heq := h.maximal (insert v A) B hbic'
        (Finset.union_subset_union (Finset.subset_insert v A) Finset.Subset.rfl)
      have hvU : v ∈ A ∪ B := heq ▸ Finset.mem_union_left B (Finset.mem_insert_self v A)
      rcases Finset.mem_union.mp hvU with h1 | h2
      · exact hvA h1
      · exact hvB h2
    · intro v hvB hvIB hvCA
      have hvA : v ∉ A := fun hvA ↦
        let ⟨b, hb⟩ := h.biclique.right_nonempty
        mem_indepFrom.mp hvIB b hb (h.biclique.complete v hvA b hb)
      have hbic' : IsInducedBiclique G A (insert v B) := {
        left_nonempty := h.biclique.left_nonempty
        right_nonempty := Finset.insert_nonempty v B
        left_indep := h.biclique.left_indep
        right_indep := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact mem_indepFrom.mp hvIB y hy hadj
          · exact mem_indepFrom.mp hvIB x hx hadj.symm
          · exact h.biclique.right_indep hx hy hxy hadj
        complete := fun a ha b hb ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (mem_commonNeigh.mp hvCA a ha).symm
          · exact h.biclique.complete a ha b hb }
      have heq := h.maximal A (insert v B) hbic'
        (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert v B))
      have hvU : v ∈ A ∪ B := heq ▸ Finset.mem_union_right A (Finset.mem_insert_self v B)
      rcases Finset.mem_union.mp hvU with h1 | h2
      · exact hvA h1
      · exact hvB h2
  · rintro ⟨hbic, hnoA, hnoB⟩
    refine ⟨hbic, fun A' B' hbic' hsub ↦ Finset.Subset.antisymm (fun v hv ↦ ?_) hsub⟩
    rcases (hbic.subset_union_iff hbic').mp hsub with ⟨hAA', hBB'⟩ | ⟨hAB', hBA'⟩
    · rcases Finset.mem_union.mp hv with hvA' | hvB'
      · by_cases hvA : v ∈ A
        · exact Finset.mem_union_left B hvA
        · exfalso
          refine hnoA v hvA (mem_indepFrom.mpr fun a ha hadj ↦ ?_)
            (mem_commonNeigh.mpr fun b hb ↦ hbic'.complete v hvA' b (hBB' hb))
          exact hbic'.left_indep hvA' (hAA' ha) (G.ne_of_adj hadj) hadj
      · by_cases hvB : v ∈ B
        · exact Finset.mem_union_right A hvB
        · exfalso
          refine hnoB v hvB (mem_indepFrom.mpr fun b hb hadj ↦ ?_)
            (mem_commonNeigh.mpr fun a ha ↦ (hbic'.complete a (hAA' ha) v hvB').symm)
          exact hbic'.right_indep hvB' (hBB' hb) (G.ne_of_adj hadj) hadj
    · rcases Finset.mem_union.mp hv with hvA' | hvB'
      · by_cases hvB : v ∈ B
        · exact Finset.mem_union_right A hvB
        · exfalso
          refine hnoB v hvB (mem_indepFrom.mpr fun b hb hadj ↦ ?_)
            (mem_commonNeigh.mpr fun a ha ↦ hbic'.complete v hvA' a (hAB' ha))
          exact hbic'.left_indep hvA' (hBA' hb) (G.ne_of_adj hadj) hadj
      · by_cases hvA : v ∈ A
        · exact Finset.mem_union_left B hvA
        · exfalso
          refine hnoA v hvA (mem_indepFrom.mpr fun a ha hadj ↦ ?_)
            (mem_commonNeigh.mpr fun b hb ↦ (hbic'.complete b (hBA' hb) v hvB').symm)
          exact hbic'.right_indep hvB' (hAB' ha) (G.ne_of_adj hadj) hadj

instance instDecidableIsMaximalInducedBiclique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    Decidable (IsMaximalInducedBiclique G A B) :=
  decidable_of_iff _ isMaximalInducedBiclique_iff.symm

/-- Every induced biclique in a finite graph extends to a maximal induced biclique preserving
side orientation. -/
theorem exists_isMaximalInducedBiclique_superset [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (h : IsInducedBiclique G A B) :
    ∃ A' B' : Finset V, A ⊆ A' ∧ B ⊆ B' ∧ IsMaximalInducedBiclique G A' B' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have haux : ∀ k : ℕ, ∀ A B : Finset V, IsInducedBiclique G A B →
      (Finset.univ \ (A ∪ B)).card ≤ k →
      ∃ A' B' : Finset V, A ⊆ A' ∧ B ⊆ B' ∧ IsMaximalInducedBiclique G A' B' := by
    intro k
    induction k with
    | zero =>
      intro A B hbic hcard
      have hemp : Finset.univ \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨A, B, Finset.Subset.rfl, Finset.Subset.rfl, isMaximalInducedBiclique_iff.mpr
        ⟨hbic, ?_, ?_⟩⟩
      · intro v hvA hvIA hvCB
        have hvB : v ∉ B := fun hvB ↦
          let ⟨a, ha⟩ := hbic.left_nonempty
          mem_indepFrom.mp hvIA a ha (hbic.complete a ha v hvB).symm
        have hvmem : v ∈ Finset.univ \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvA, hvB]⟩
        exact Finset.notMem_empty v (hemp ▸ hvmem)
      · intro v hvB hvIB hvCA
        have hvA : v ∉ A := fun hvA ↦
          let ⟨b, hb⟩ := hbic.right_nonempty
          mem_indepFrom.mp hvIB b hb (hbic.complete v hvA b hb)
        have hvmem : v ∈ Finset.univ \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvA, hvB]⟩
        exact Finset.notMem_empty v (hemp ▸ hvmem)
    | succ k ih =>
      intro A B hbic hcard
      by_cases hmax : IsMaximalInducedBiclique G A B
      · exact ⟨A, B, Finset.Subset.rfl, Finset.Subset.rfl, hmax⟩
      · by_cases haddA : ∃ v : V, v ∉ A ∧ v ∈ indepFrom G A ∧ v ∈ commonNeigh G B
        · obtain ⟨v, hvA, hvIA, hvCB⟩ := haddA
          have hvB : v ∉ B := fun hvB ↦
            let ⟨a, ha⟩ := hbic.left_nonempty
            mem_indepFrom.mp hvIA a ha (hbic.complete a ha v hvB).symm
          have hbic' : IsInducedBiclique G (insert v A) B := {
            left_nonempty := Finset.insert_nonempty v A
            right_nonempty := hbic.right_nonempty
            left_indep := by
              intro x hx y hy hxy hadj
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact hxy rfl
              · exact mem_indepFrom.mp hvIA y hy hadj
              · exact mem_indepFrom.mp hvIA x hx hadj.symm
              · exact hbic.left_indep hx hy hxy hadj
            right_indep := hbic.right_indep
            complete := fun a ha b hb ↦ by
              rcases Finset.mem_insert.mp ha with rfl | ha
              · exact mem_commonNeigh.mp hvCB b hb
              · exact hbic.complete a ha b hb }
          have hlt : (Finset.univ \ (insert v A ∪ B)).card < (Finset.univ \ (A ∪ B)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl
                 (Finset.union_subset_union (Finset.subset_insert v A) Finset.Subset.rfl),
               fun heq ↦ by
                 have hvmem : v ∈ Finset.univ \ (A ∪ B) :=
                   Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvA, hvB]⟩
                 rw [← heq] at hvmem
                 exact (Finset.mem_sdiff.mp hvmem).2
                   (Finset.mem_union_left B (Finset.mem_insert_self v A))⟩)
          obtain ⟨A', B', hA', hB', hM⟩ := ih (insert v A) B hbic' (by omega)
          exact ⟨A', B', (Finset.subset_insert v A).trans hA', hB', hM⟩
        · have haddB : ∃ v : V, v ∉ B ∧ v ∈ indepFrom G B ∧ v ∈ commonNeigh G A := by
            by_contra hnoB
            apply hmax
            rw [isMaximalInducedBiclique_iff]
            exact ⟨hbic, fun v h1 h2 h3 ↦ haddA ⟨v, h1, h2, h3⟩,
              fun v h1 h2 h3 ↦ hnoB ⟨v, h1, h2, h3⟩⟩
          obtain ⟨v, hvB, hvIB, hvCA⟩ := haddB
          have hvA : v ∉ A := fun hvA ↦
            let ⟨b, hb⟩ := hbic.right_nonempty
            mem_indepFrom.mp hvIB b hb (hbic.complete v hvA b hb)
          have hbic' : IsInducedBiclique G A (insert v B) := {
            left_nonempty := hbic.left_nonempty
            right_nonempty := Finset.insert_nonempty v B
            left_indep := hbic.left_indep
            right_indep := by
              intro x hx y hy hxy hadj
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact hxy rfl
              · exact mem_indepFrom.mp hvIB y hy hadj
              · exact mem_indepFrom.mp hvIB x hx hadj.symm
              · exact hbic.right_indep hx hy hxy hadj
            complete := fun a ha b hb ↦ by
              rcases Finset.mem_insert.mp hb with rfl | hb
              · exact (mem_commonNeigh.mp hvCA a ha).symm
              · exact hbic.complete a ha b hb }
          have hlt : (Finset.univ \ (A ∪ insert v B)).card < (Finset.univ \ (A ∪ B)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl
                 (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert v B)),
               fun heq ↦ by
                 have hvmem : v ∈ Finset.univ \ (A ∪ B) :=
                   Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvA, hvB]⟩
                 rw [← heq] at hvmem
                 exact (Finset.mem_sdiff.mp hvmem).2
                   (Finset.mem_union_right A (Finset.mem_insert_self v B))⟩)
          obtain ⟨A', B', hA', hB', hM⟩ := ih A (insert v B) hbic' (by omega)
          exact ⟨A', B', hA', (Finset.subset_insert v B).trans hB', hM⟩
  exact haux (Finset.univ \ (A ∪ B)).card A B h le_rfl

/-- Unordered finset of all maximal induced bicliques `{A, B}` of `G`. -/
def mibSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Sym2 (Finset V)) :=
  (Finset.univ.filter fun p : Finset V × Finset V ↦
    IsMaximalInducedBiclique G p.1 p.2).image fun p ↦ s(p.1, p.2)

/-- Number `M` of maximal induced bicliques of `G`. -/
def mibCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (mibSet G).card

/-- `mibCount G` equals the cardinality of `mibSet G`. -/
theorem mibCount_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mibCount G = (mibSet G).card := by rfl

/-- Ordered finset of oriented maximal induced bicliques `(A, B)` of `G`. -/
def orientedMibFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V × Finset V) :=
  Finset.univ.filter fun p ↦ IsMaximalInducedBiclique G p.1 p.2

/-- Membership in `mibSet G` is equivalent to `IsMaximalInducedBiclique G A B`. -/
theorem mem_mibSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} : s(A, B) ∈ mibSet G ↔ IsMaximalInducedBiclique G A B := by
  simp only [mibSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨A', B', hM, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hM
    · exact hM.symm
  · intro hM
    exact ⟨A, B, hM, rfl⟩

/-- Membership in `orientedMibFinset G`. -/
theorem mem_orientedMibFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : Finset V × Finset V} :
    p ∈ orientedMibFinset G ↔ IsMaximalInducedBiclique G p.1 p.2 := by
  simp [orientedMibFinset]

/-- There are exactly twice as many oriented MIBs as unordered MIBs. -/
theorem card_orientedMibFinset_eq_two_mul_mibCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (orientedMibFinset G).card = 2 * mibCount G := by
  rw [mibCount, mibSet, Nat.mul_comm]
  have hfiber : ∀ e ∈ (orientedMibFinset G).image (fun p ↦ s(p.1, p.2)),
      ((orientedMibFinset G).filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp he
    have hM : IsMaximalInducedBiclique G A B := mem_orientedMibFinset.mp hAB
    have hne : A ≠ B := fun h ↦ by
      obtain ⟨a, ha⟩ := hM.biclique.left_nonempty
      exact Finset.disjoint_left.mp hM.biclique.disjoint ha (h ▸ ha)
    have hset : (orientedMibFinset G).filter (fun p ↦ s(p.1, p.2) = s(A, B)) =
        {(A, B), (B, A)} := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_filter, mem_orientedMibFinset, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hM, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hM.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    intro h
    exact hne (Prod.mk.inj h).1
  have hcard :=
    (Finset.card_eq_sum_card_image (fun p : Finset V × Finset V ↦ s(p.1, p.2))
      (orientedMibFinset G)).trans
      (by rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul])
  simpa only [orientedMibFinset] using hcard

/-- `IsCrossingBiclique G X Y A B` means `A × B` is an induced biclique with `A ⊆ X` and `B ⊆ Y`
(for a partition `V = X ⊔ Y` with `X` independent). -/
structure IsCrossingBiclique (G : SimpleGraph V) (X Y A B : Finset V) : Prop where
  /-- `A × B` is an induced biclique. -/
  biclique : IsInducedBiclique G A B
  /-- `A ⊆ X`. -/
  left_subset : A ⊆ X
  /-- `B ⊆ Y`. -/
  right_subset : B ⊆ Y

/-- `IsMaximalCrossingBiclique G X Y A B` (MCB) means `A × B` is maximal among crossing bicliques
with respect to `(X, Y)`. -/
structure IsMaximalCrossingBiclique (G : SimpleGraph V) (X Y A B : Finset V) : Prop where
  /-- `A × B` is a crossing biclique. -/
  crossing : IsCrossingBiclique G X Y A B
  /-- No crossing biclique strictly contains `(A, B)`. -/
  maximal : ∀ A' B' : Finset V, IsCrossingBiclique G X Y A' B' →
    A ⊆ A' → B ⊆ B' → A' = A ∧ B' = B

/-- Characterization of maximal crossing bicliques: `A = X ∩ C(B)` and `B` is a maximal
independent set in `Y ∩ C(A)`. -/
theorem isMaximalCrossingBiclique_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y A B : Finset V} (hXind : G.IsIndepSet (X : Set V)) :
    IsMaximalCrossingBiclique G X Y A B ↔
      A.Nonempty ∧ B.Nonempty ∧ A = X ∩ commonNeigh G B ∧
        IsMaximalIndepIn G (Y ∩ commonNeigh G A) B := by
  constructor
  · intro h
    refine ⟨h.crossing.biclique.left_nonempty, h.crossing.biclique.right_nonempty, ?_, ?_⟩
    · apply Finset.Subset.antisymm
      · intro a ha
        exact Finset.mem_inter.mpr ⟨h.crossing.left_subset ha,
          mem_commonNeigh.mpr fun b hb ↦ h.crossing.biclique.complete a ha b hb⟩
      · intro x hx
        obtain ⟨hxX, hxCB⟩ := Finset.mem_inter.mp hx
        have hc' : IsCrossingBiclique G X Y (insert x A) B := {
          biclique := {
            left_nonempty := Finset.insert_nonempty x A
            right_nonempty := h.crossing.biclique.right_nonempty
            left_indep := hXind.mono (Finset.coe_subset.mpr
              (Finset.insert_subset_iff.mpr ⟨hxX, h.crossing.left_subset⟩))
            right_indep := h.crossing.biclique.right_indep
            complete := fun a ha b hb ↦ by
              rcases Finset.mem_insert.mp ha with rfl | ha
              · exact mem_commonNeigh.mp hxCB b hb
              · exact h.crossing.biclique.complete a ha b hb }
          left_subset := Finset.insert_subset_iff.mpr ⟨hxX, h.crossing.left_subset⟩
          right_subset := h.crossing.right_subset }
        have heq := (h.maximal (insert x A) B hc' (Finset.subset_insert x A) Finset.Subset.rfl).1
        exact heq ▸ Finset.mem_insert_self x A
    · refine ⟨fun b hb ↦ Finset.mem_inter.mpr ⟨h.crossing.right_subset hb,
          mem_commonNeigh.mpr fun a ha ↦ (h.crossing.biclique.complete a ha b hb).symm⟩,
        h.crossing.biclique.right_indep, fun y hy hyB ↦ ?_⟩
      obtain ⟨hyY, hyCA⟩ := Finset.mem_inter.mp hy
      by_contra! hno
      have hc' : IsCrossingBiclique G X Y A (insert y B) := {
        biclique := {
          left_nonempty := h.crossing.biclique.left_nonempty
          right_nonempty := Finset.insert_nonempty y B
          left_indep := h.crossing.biclique.left_indep
          right_indep := by
            intro u hu w hw huw hadj
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hw
            rcases hu with rfl | hu <;> rcases hw with rfl | hw
            · exact huw rfl
            · exact hno w hw hadj
            · exact hno u hu hadj.symm
            · exact h.crossing.biclique.right_indep hu hw huw hadj
          complete := fun a ha b hb ↦ by
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact (mem_commonNeigh.mp hyCA a ha).symm
            · exact h.crossing.biclique.complete a ha b hb }
        left_subset := h.crossing.left_subset
        right_subset := Finset.insert_subset_iff.mpr ⟨hyY, h.crossing.right_subset⟩ }
      have heq := (h.maximal A (insert y B) hc' Finset.Subset.rfl (Finset.subset_insert y B)).2
      exact hyB (heq ▸ Finset.mem_insert_self y B)
  · rintro ⟨hAne, hBne, hAeq, hBmax⟩
    have hAX : A ⊆ X := hAeq ▸ Finset.inter_subset_left
    have hBY : B ⊆ Y := hBmax.subset.trans Finset.inter_subset_left
    have hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦
      mem_commonNeigh.mp (Finset.mem_inter.mp (hAeq ▸ ha)).2 b hb
    have hcr : IsCrossingBiclique G X Y A B := {
      biclique := ⟨hAne, hBne, hXind.mono (Finset.coe_subset.mpr hAX), hBmax.isIndep, hcomp⟩
      left_subset := hAX
      right_subset := hBY }
    refine ⟨hcr, fun A' B' hcr' hAA' hBB' ↦ ?_⟩
    have hA'eq : A' = A := Finset.Subset.antisymm (fun a ha ↦ by
      rw [hAeq]
      exact Finset.mem_inter.mpr ⟨hcr'.left_subset ha,
        mem_commonNeigh.mpr fun b hb ↦ hcr'.biclique.complete a ha b (hBB' hb)⟩) hAA'
    have hB'eq : B' = B := Finset.Subset.antisymm (fun b hb ↦ by
      by_contra hbB
      have hbmem : b ∈ Y ∩ commonNeigh G A := Finset.mem_inter.mpr ⟨hcr'.right_subset hb,
        mem_commonNeigh.mpr fun a ha ↦ (hcr'.biclique.complete a (hAA' ha) b hb).symm⟩
      obtain ⟨u, huB, hadj⟩ := hBmax.exists_adj b hbmem hbB
      exact hcr'.biclique.right_indep hb (hBB' huB) (G.ne_of_adj hadj) hadj) hBB'
    exact ⟨hA'eq, hB'eq⟩

/-- Every crossing biclique extends to a maximal crossing biclique. -/
theorem exists_isMaximalCrossingBiclique_superset [Finite V] (G : SimpleGraph V)
    {X Y A B : Finset V} (hXind : G.IsIndepSet (X : Set V))
    (hc : IsCrossingBiclique G X Y A B) :
    ∃ A' B' : Finset V, A ⊆ A' ∧ B ⊆ B' ∧ IsMaximalCrossingBiclique G X Y A' B' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hBsub : B ⊆ Y ∩ commonNeigh G A := fun b hb ↦ Finset.mem_inter.mpr
    ⟨hc.right_subset hb, mem_commonNeigh.mpr fun a ha ↦ (hc.biclique.complete a ha b hb).symm⟩
  obtain ⟨B', hBB', hB'max⟩ := exists_isMaximalIndepIn_superset G hBsub hc.biclique.right_indep
  let A' := X ∩ commonNeigh G B'
  have hAA' : A ⊆ A' := fun a ha ↦ Finset.mem_inter.mpr
    ⟨hc.left_subset ha, mem_commonNeigh.mpr fun b hb ↦
      (mem_commonNeigh.mp (Finset.mem_inter.mp (hB'max.subset hb)).2 a ha).symm⟩
  have hB'sub : B' ⊆ Y ∩ commonNeigh G A' := fun b hb ↦ Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (hB'max.subset hb)).1,
     mem_commonNeigh.mpr fun a ha ↦ (mem_commonNeigh.mp (Finset.mem_inter.mp ha).2 b hb).symm⟩
  have hB'max' : IsMaximalIndepIn G (Y ∩ commonNeigh G A') B' :=
    ⟨hB'sub, hB'max.isIndep, fun y hy hyB' ↦ hB'max.exists_adj y
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        commonNeigh_anti hAA' (Finset.mem_inter.mp hy).2⟩) hyB'⟩
  exact ⟨A', B', hAA', hBB', (isMaximalCrossingBiclique_iff hXind).mpr
    ⟨hc.biclique.left_nonempty.mono hAA', hc.biclique.right_nonempty.mono hBB', rfl, hB'max'⟩⟩

/-- Finset of all maximal crossing bicliques for `(G, X, Y)`. -/
def mcbFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset (Finset V × Finset V) :=
  (X.powerset ×ˢ Y.powerset).filter fun p ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 = X ∩ commonNeigh G p.2 ∧
      IsMaximalIndepIn G (Y ∩ commonNeigh G p.1) p.2

/-- Number of maximal crossing bicliques for `(G, X, Y)`. -/
def mcbCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : ℕ :=
  (mcbFinset G X Y).card

/-- `mcbCount G X Y` equals the cardinality of `mcbFinset G X Y`. -/
theorem mcbCount_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : mcbCount G X Y = (mcbFinset G X Y).card := by rfl

/-- Membership in `mcbFinset G X Y` is equivalent to `IsMaximalCrossingBiclique G X Y`. -/
theorem mem_mcbFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hXind : G.IsIndepSet (X : Set V)) {p : Finset V × Finset V} :
    p ∈ mcbFinset G X Y ↔ IsMaximalCrossingBiclique G X Y p.1 p.2 := by
  rw [isMaximalCrossingBiclique_iff hXind]
  simp only [mcbFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · rw [h.2.2.1]; exact Finset.inter_subset_left
    · exact h.2.2.2.subset.trans Finset.inter_subset_left

end Bicliques

section OctAndIsolates

variable {V : Type*}

/-- An odd cycle transversal (OCT) decomposition `G[L, R, O]` partitions `V` into disjoint sets
`L, R, O` such that `L` and `R` are independent sets in `G`. -/
@[ext]
structure OctDecomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Left bipartite side `L`. -/
  L : Finset V
  /-- Right bipartite side `R`. -/
  R : Finset V
  /-- Odd cycle transversal `O`. -/
  O : Finset V
  /-- `L` and `R` are disjoint. -/
  disjoint_LR : Disjoint L R
  /-- `L` and `O` are disjoint. -/
  disjoint_LO : Disjoint L O
  /-- `R` and `O` are disjoint. -/
  disjoint_RO : Disjoint R O
  /-- `L ∪ R ∪ O` covers all vertices. -/
  union_eq_univ : L ∪ R ∪ O = Finset.univ
  /-- `L` is an independent set in `G`. -/
  indep_L : G.IsIndepSet (L : Set V)
  /-- `R` is an independent set in `G`. -/
  indep_R : G.IsIndepSet (R : Set V)

/-- Every vertex belongs to one of `L`, `R`, or `O`. -/
theorem OctDecomposition.mem_L_or_R_or_O [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : OctDecomposition G) (v : V) : v ∈ D.L ∨ v ∈ D.R ∨ v ∈ D.O := by
  have hv : v ∈ D.L ∪ D.R ∪ D.O := D.union_eq_univ ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv with hLR | hO
  · rcases Finset.mem_union.mp hLR with hL | hR
    · exact Or.inl hL
    · exact Or.inr (Or.inl hR)
  · exact Or.inr (Or.inr hO)

/-- The OCT set `D.O` of an `OctDecomposition` is a `SimpleGraph.IsOddCycleTransversal` in the
canonical `CslibFrontier` sense. -/
theorem OctDecomposition.isOddCycleTransversal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : OctDecomposition G) : G.IsOddCycleTransversal (D.O : Set V) := by
  rw [SimpleGraph.isOddCycleTransversal_iff_exists_bool]
  refine ⟨fun v ↦ decide (v ∈ D.L), fun u v huv huO hvO ↦ ?_⟩
  simp only [Finset.mem_coe] at huO hvO
  rcases D.mem_L_or_R_or_O u with huL | huR | huO'
  · rcases D.mem_L_or_R_or_O v with hvL | hvR | hvO'
    · exact absurd huv (D.indep_L huL hvL (G.ne_of_adj huv))
    · have hvNotL : v ∉ D.L := Finset.disjoint_right.mp D.disjoint_LR hvR
      simp [huL, hvNotL]
    · exact absurd hvO' hvO
  · rcases D.mem_L_or_R_or_O v with hvL | hvR | hvO'
    · have huNotL : u ∉ D.L := Finset.disjoint_right.mp D.disjoint_LR huR
      simp [huNotL, hvL]
    · exact absurd huv (D.indep_R huR hvR (G.ne_of_adj huv))
    · exact absurd hvO' hvO
  · exact absurd huO' huO

/-- The induced bipartite part `G[L ∪ R]` is bipartite with parts `L` and `R`. -/
theorem OctDecomposition.isBipartiteWith_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : OctDecomposition G) :
    (G.induce ((D.L ∪ D.R : Finset V) : Set V)).IsBipartiteWith
      {x | (x : V) ∈ D.L} {x | (x : V) ∈ D.R} where
  disjoint := Set.disjoint_left.mpr fun x hxL hxR ↦
    Finset.disjoint_left.mp D.disjoint_LR hxL hxR
  mem_of_adj := fun u v huv ↦ by
    have hu : (u : V) ∈ D.L ∪ D.R := u.2
    have hv : (v : V) ∈ D.L ∪ D.R := v.2
    rcases Finset.mem_union.mp hu with huL | huR <;>
      rcases Finset.mem_union.mp hv with hvL | hvR
    · exact absurd huv (D.indep_L huL hvL (G.ne_of_adj huv))
    · exact Or.inl ⟨huL, hvR⟩
    · exact Or.inr ⟨huR, hvL⟩
    · exact absurd huv (D.indep_R huR hvR (G.ne_of_adj huv))

/-- A graph has no isolated vertices if every vertex has at least one neighbor. -/
def HasNoIsolates (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

/-- Defining equivalence for `HasNoIsolates`. -/
theorem hasNoIsolates_iff {G : SimpleGraph V} :
    HasNoIsolates G ↔ ∀ v : V, ∃ w : V, G.Adj v w := by rfl

/-- In a graph without isolated vertices, `|V| ≤ 2 * |E|`. -/
theorem HasNoIsolates.card_le_two_mul_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : HasNoIsolates G) : Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hsum : Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ by
          obtain ⟨w, hw⟩ := h v
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  rwa [G.sum_degrees_eq_twice_card_edges] at hsum

/-- A nonempty graph without isolated vertices has at least one edge. -/
theorem HasNoIsolates.card_edgeFinset_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] (h : HasNoIsolates G) : 0 < G.edgeFinset.card := by
  have hle := h.card_le_two_mul_card_edgeFinset
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- A nonempty graph without isolated vertices has at least one maximal induced biclique. -/
theorem HasNoIsolates.mibCount_pos [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (h : HasNoIsolates G) : 0 < mibCount G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := h v
  have hbic : IsInducedBiclique G {v} {w} := {
    left_nonempty := Finset.singleton_nonempty v
    right_nonempty := Finset.singleton_nonempty w
    left_indep := by simp
    right_indep := by simp
    complete := fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hw }
  obtain ⟨A', B', _, _, hM⟩ := exists_isMaximalInducedBiclique_superset G hbic
  exact Finset.card_pos.mpr ⟨s(A', B'), mem_mibSet.mpr hM⟩

end OctAndIsolates

section MoonMoser

private lemma succ_pow_three_le_three_pow_succ (d : ℕ) : (d + 1) ^ 3 ≤ 3 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    match d with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | d + 3 =>
      have h1 : (d + 5) ^ 3 ≤ 3 * (d + 4) ^ 3 := by
        have hdiff : (d + 5) ^ 3 + (2 * d ^ 3 + 21 * d ^ 2 + 69 * d + 67) =
            3 * (d + 4) ^ 3 := by ring
        omega
      calc (d + 5) ^ 3 ≤ 3 * (d + 4) ^ 3 := h1
        _ ≤ 3 * 3 ^ (d + 4) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (d + 5) := by ring

/-- Moon–Moser theorem (integer cubic form): for any finite graph `G` and vertex subset `U`,
the number of maximal independent sets in `G[U]` satisfies `|MIS(G[U])|^3 ≤ 3^|U|`. -/
theorem card_maximalIndepFinsetsIn_pow_three_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (maximalIndepFinsetsIn G U).card ^ 3 ≤ 3 ^ U.card := by
  have hmain : ∀ k : ℕ, ∀ U : Finset V, U.card ≤ k →
      (maximalIndepFinsetsIn G U).card ^ 3 ≤ 3 ^ U.card := by
    intro k
    induction k with
    | zero =>
      intro U hU
      have hUe : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
      subst hUe
      have hset : maximalIndepFinsetsIn G ∅ = {∅} := by
        ext I
        simp only [mem_maximalIndepFinsetsIn, isMaximalIndepIn_iff_exists_adj, Finset.subset_empty,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
      rw [hset]
      simp
    | succ k ih =>
      intro U hU
      by_cases hUe : U = ∅
      · subst hUe
        have hset : maximalIndepFinsetsIn G ∅ = {∅} := by
          ext I
          simp only [mem_maximalIndepFinsetsIn, isMaximalIndepIn_iff_exists_adj,
            Finset.subset_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
        rw [hset]; simp
      · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUe
        let degU : V → ℕ := fun v ↦ (U.filter fun w ↦ G.Adj v w).card
        obtain ⟨v₀, hv₀U, hv₀min⟩ := U.exists_min_image degU hUne
        let closedN : Finset V := insert v₀ (U.filter fun w ↦ G.Adj v₀ w)
        have hclosedN_sub : closedN ⊆ U := Finset.insert_subset_iff.mpr
          ⟨hv₀U, Finset.filter_subset _ U⟩
        have hclosedN_card : closedN.card = degU v₀ + 1 := by
          rw [Finset.card_insert_of_notMem]
          intro hmem
          exact G.loopless.irrefl v₀ (Finset.mem_filter.mp hmem).2
        have hcover : maximalIndepFinsetsIn G U ⊆
            closedN.biUnion fun u ↦
              (maximalIndepFinsetsIn G (U \ insert u (U.filter fun w ↦ G.Adj u w))).image
                (insert u) := by
          intro I hI
          have hImax : IsMaximalIndepIn G U I := mem_maximalIndepFinsetsIn.mp hI
          have hex : ∃ u ∈ closedN, u ∈ I := by
            by_cases hv₀I : v₀ ∈ I
            · exact ⟨v₀, Finset.mem_insert_self v₀ _, hv₀I⟩
            · obtain ⟨u, huI, hadj⟩ := hImax.exists_adj v₀ hv₀U hv₀I
              exact ⟨u, Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hImax.subset huI, hadj⟩), huI⟩
          obtain ⟨u, huCN, huI⟩ := hex
          rw [Finset.mem_biUnion]
          refine ⟨u, huCN, Finset.mem_image.mpr ⟨I.erase u, ?_, Finset.insert_erase huI⟩⟩
          rw [mem_maximalIndepFinsetsIn]
          refine ⟨fun x hx ↦ ?_,
            hImax.isIndep.mono (Finset.coe_subset.mpr (Finset.erase_subset u I)), ?_⟩
          · obtain ⟨hne, hxI⟩ := Finset.mem_erase.mp hx
            refine Finset.mem_sdiff.mpr ⟨hImax.subset hxI, fun hbad ↦ ?_⟩
            rcases Finset.mem_insert.mp hbad with rfl | hbad
            · exact hne rfl
            · exact hImax.isIndep huI hxI (Ne.symm hne) (Finset.mem_filter.mp hbad).2
          · intro w hw hwEr
            obtain ⟨hwU, hwNot⟩ := Finset.mem_sdiff.mp hw
            have hwu : w ≠ u := fun h ↦ by
              subst h
              exact hwNot (Finset.mem_insert_self w _)
            have hwNotAdj : ¬ G.Adj u w := fun hadj ↦
              hwNot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hadj⟩))
            have hwI : w ∉ I := fun hwI ↦ hwEr (Finset.mem_erase.mpr ⟨hwu, hwI⟩)
            obtain ⟨x, hxI, hadj⟩ := hImax.exists_adj w hwU hwI
            have hxu : x ≠ u := fun h ↦ hwNotAdj (h ▸ hadj.symm)
            exact ⟨x, Finset.mem_erase.mpr ⟨hxu, hxI⟩, hadj⟩
        have hsum_le : (maximalIndepFinsetsIn G U).card ≤
            ∑ u ∈ closedN,
              (maximalIndepFinsetsIn G (U \ insert u (U.filter fun w ↦ G.Adj u w))).card := by
          calc (maximalIndepFinsetsIn G U).card
              ≤ (closedN.biUnion fun u ↦
                  (maximalIndepFinsetsIn G
                    (U \ insert u (U.filter fun w ↦ G.Adj u w))).image (insert u)).card :=
                Finset.card_le_card hcover
            _ ≤ ∑ u ∈ closedN,
                  ((maximalIndepFinsetsIn G
                    (U \ insert u (U.filter fun w ↦ G.Adj u w))).image (insert u)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ u ∈ closedN,
                  (maximalIndepFinsetsIn G
                    (U \ insert u (U.filter fun w ↦ G.Adj u w))).card :=
                Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
        have hterm : ∀ u ∈ closedN,
            (maximalIndepFinsetsIn G
              (U \ insert u (U.filter fun w ↦ G.Adj u w))).card ^ 3 ≤
              3 ^ (U.card - (degU v₀ + 1)) := by
          intro u huCN
          have huU : u ∈ U := hclosedN_sub huCN
          let Ncl := insert u (U.filter fun w ↦ G.Adj u w)
          have hNcl_sub : Ncl ⊆ U := Finset.insert_subset_iff.mpr
            ⟨huU, Finset.filter_subset _ U⟩
          have hNcl_card : Ncl.card = degU u + 1 := by
            rw [Finset.card_insert_of_notMem]
            intro hmem
            exact G.loopless.irrefl u (Finset.mem_filter.mp hmem).2
          have hdiff_card : (U \ Ncl).card = U.card - (degU u + 1) := by
            rw [Finset.card_sdiff_of_subset hNcl_sub, hNcl_card]
          have hdeg_le : degU v₀ ≤ degU u := hv₀min u huU
          have hlt_k : (U \ Ncl).card ≤ k := by omega
          calc (maximalIndepFinsetsIn G (U \ Ncl)).card ^ 3
              ≤ 3 ^ (U \ Ncl).card := ih (U \ Ncl) hlt_k
            _ ≤ 3 ^ (U.card - (degU v₀ + 1)) :=
                Nat.pow_le_pow_right (by omega) (by omega)
        have hCNne : closedN.Nonempty := ⟨v₀, Finset.mem_insert_self v₀ _⟩
        let f : V → ℕ := fun u ↦
          (maximalIndepFinsetsIn G (U \ insert u (U.filter fun w ↦ G.Adj u w))).card
        obtain ⟨umax, humax, hle_max⟩ := closedN.exists_max_image f hCNne
        have hsum_le2 : (maximalIndepFinsetsIn G U).card ≤ closedN.card * f umax := by
          calc (maximalIndepFinsetsIn G U).card
              ≤ ∑ u ∈ closedN, f u := hsum_le
            _ ≤ ∑ _u ∈ closedN, f umax := Finset.sum_le_sum fun u hu ↦ hle_max u hu
            _ = closedN.card * f umax := by simp
        have hUge : degU v₀ + 1 ≤ U.card := by
          rw [← hclosedN_card]
          exact Finset.card_le_card hclosedN_sub
        calc (maximalIndepFinsetsIn G U).card ^ 3
            ≤ (closedN.card * f umax) ^ 3 := Nat.pow_le_pow_left hsum_le2 3
          _ = closedN.card ^ 3 * f umax ^ 3 := Nat.mul_pow _ _ 3
          _ ≤ 3 ^ (degU v₀ + 1) * 3 ^ (U.card - (degU v₀ + 1)) := by
              rw [hclosedN_card]
              exact Nat.mul_le_mul (succ_pow_three_le_three_pow_succ (degU v₀))
                (hterm umax humax)
          _ = 3 ^ ((degU v₀ + 1) + (U.card - (degU v₀ + 1))) := (Nat.pow_add _ _ _).symm
          _ = 3 ^ U.card := by rw [Nat.add_sub_of_le hUge]
  exact hmain U.card U le_rfl

/-- Moon–Moser theorem (real form as in Theorem 5.2 of `arXiv:1810.11421v1`):
`I_O ≤ 3^(n_O / 3)`. -/
theorem card_maximalIndepFinsetsIn_le_rpow {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ((maximalIndepFinsetsIn G U).card : ℝ) ≤ (3 : ℝ) ^ ((U.card : ℝ) / 3) := by
  have hnat := card_maximalIndepFinsetsIn_pow_three_le G U
  have hreal : ((maximalIndepFinsetsIn G U).card : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ U.card := by
    exact_mod_cast hnat
  have h3pos : (0 : ℝ) ≤ 3 := by norm_num
  have h1 : (((3 : ℝ) ^ ((U.card : ℝ) / 3)) ^ (3 : ℕ)) = (3 : ℝ) ^ U.card := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((U.card : ℝ) / 3)) 3,
      ← Real.rpow_mul h3pos]
    have hmul : (U.card : ℝ) / 3 * ((3 : ℕ) : ℝ) = (U.card : ℝ) := by
      push_cast
      exact div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)
    rw [hmul, Real.rpow_natCast]
  rw [← h1] at hreal
  have hnonneg : 0 ≤ (3 : ℝ) ^ ((U.card : ℝ) / 3) := Real.rpow_nonneg h3pos _
  by_contra hlt
  push Not at hlt
  have hpow : ((3 : ℝ) ^ ((U.card : ℝ) / 3)) ^ (3 : ℕ) <
      ((maximalIndepFinsetsIn G U).card : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hnonneg (by decide)
  linarith

/-- Asymptotic crossover remark from Section 1 (`main.tex:187, 208`):
whenever `n_O ≤ 3 * log_3(n)` (with `n ≥ 1`), we have `3^(n_O / 3) ≤ n`. -/
theorem three_rpow_div_three_le_of_le_three_log {k n : ℝ} (hn : 1 ≤ n)
    (hk : k ≤ 3 * (Real.log n / Real.log 3)) :
    (3 : ℝ) ^ (k / 3) ≤ n := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : k / 3 ≤ Real.log n / Real.log 3 := by linarith
  calc (3 : ℝ) ^ (k / 3)
      ≤ (3 : ℝ) ^ (Real.log n / Real.log 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = Real.exp (Real.log 3 * (Real.log n / Real.log 3)) :=
        Real.rpow_def_of_pos (by norm_num) _
    _ = Real.exp (Real.log n) := by rw [mul_div_cancel₀ _ (ne_of_gt hlog3)]
    _ = n := Real.exp_log (by linarith)

end MoonMoser

section Arboricity

/-- Star subgraph centered at `o` inside `G`: contains all edges of `G` incident to `o`. -/
private def starAt {V : Type*} (G : SimpleGraph V) (o : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u = o ∨ v = o)
  symm := ⟨fun _ _ ⟨h, hor⟩ ↦ ⟨h.symm, hor.symm⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩

/-- Every star graph is acyclic (a forest). -/
private theorem isAcyclic_starAt {V : Type*} (G : SimpleGraph V) (o : V) :
    (starAt G o).IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hvw p' =>
    cases p' with
    | nil => exact G.loopless.irrefl v hvw.1
    | @cons _ x _ hwx p'' =>
      cases p'' with
      | nil =>
        have hlen := hp.three_le_length
        simp at hlen
      | @cons _ y _ hxy p''' =>
        have hnodup := hp.support_nodup
        simp only [Walk.support_cons, List.tail_cons] at hnodup
        rcases hvw.2 with rfl | rfl
        · have hwo : w ≠ v := G.ne_of_adj hvw.1.symm
          have hxo : x = v := hwx.2.resolve_left hwo
          subst hxo
          have htail : (x :: (Walk.cons hxy p''').support.tail).Nodup :=
            (List.nodup_cons.mp hnodup).2
          have hmem2 : x ∈ (Walk.cons hxy p''').support.tail := by
            simp only [Walk.support_cons, List.tail_cons]
            exact Walk.end_mem_support p'''
          exact (List.nodup_cons.mp htail).1 hmem2
        · have hxo : x ≠ w := G.ne_of_adj hwx.1.symm
          have hyo : y = w := hxy.2.resolve_left hxo
          have hw_mem : w ∈ x :: (Walk.cons hxy p''').support.tail := by
            simp only [Walk.support_cons, List.tail_cons, ← hyo]
            exact List.mem_cons_of_mem x (Walk.start_mem_support p''')
          exact (List.nodup_cons.mp hnodup).1 hw_mem

/-- Arboricity bound from Appendix B.2 (`main.tex:953`): if `Y ⊆ R ∪ O` where `R` is an
independent set in `G`, then the induced subgraph `G[Y]` has its edges covered by at most
`|(Y ∩ O)| ≤ |O|` acyclic subgraphs (stars centered at the vertices of `Y ∩ O`). -/
theorem exists_starForest_cover_of_indep_union {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {R O Y : Finset V} (hRind : G.IsIndepSet (R : Set V))
    (hY : Y ⊆ R ∪ O) :
    ∃ F : {o : Y // (o : V) ∈ O} → SimpleGraph Y,
      (∀ o, (F o).IsAcyclic) ∧
      (∀ o, F o ≤ G.induce (Y : Set V)) ∧
      (∀ u v : Y, (G.induce (Y : Set V)).Adj u v → ∃ o, (F o).Adj u v) := by
  refine ⟨fun o ↦ starAt (G.induce (Y : Set V)) o.1,
    fun o ↦ isAcyclic_starAt _ o.1,
    fun o _ _ h ↦ h.1,
    fun u v huv ↦ ?_⟩
  rcases Finset.mem_union.mp (hY u.2) with huR | huO
  · rcases Finset.mem_union.mp (hY v.2) with hvR | hvO
    · exact absurd huv (hRind huR hvR (G.ne_of_adj huv))
    · exact ⟨⟨v, hvO⟩, huv, Or.inr rfl⟩
  · exact ⟨⟨u, huO⟩, huv, Or.inl rfl⟩

end Arboricity

end Papers.arxiv_1810_11421
