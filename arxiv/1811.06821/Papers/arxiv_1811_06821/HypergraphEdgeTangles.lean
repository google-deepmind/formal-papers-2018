module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, "Tangles are Decided by Weighted
Vertex Sets", arXiv:1811.06821 (v4), https://arxiv.org/abs/1811.06821 (Advances in Combinatorics
2020:9, DOI: 10.19086/aic.13691). Original paper copyright (c) 2018-2020 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_1811_06821.EdgeTangles

/-!
# Hypergraph Edge-Tangles and Counterexamples without Weighted Deciders

Under standard Lean axioms, this module formalizes the second half of Section 3 ("Edge-tangles")
of Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, *"Tangles are Decided by Weighted
Vertex Sets"*, `arXiv:1811.06821v4` (*Advances in Combinatorics* 2020:9,
`weighted-deciders-journal.tex`), proving that Theorem 6 (weighted vertex deciders for graph
edge-tangles) does not extend to hypergraphs.

## Main declarations

* `Papers.arxiv_1811_06821.IsHypergraphEdgeCut`, `Papers.arxiv_1811_06821.hypergraphCutEdgeSet`,
  `Papers.arxiv_1811_06821.hypergraphIncidentEdgeSet`,
  `Papers.arxiv_1811_06821.IsHypergraphEdgeTangle`: hypergraph edge cuts and `k`-edge-tangles.
* `Papers.arxiv_1811_06821.ExampleVertex`, `Papers.arxiv_1811_06821.exampleHyperedge`,
  `Papers.arxiv_1811_06821.exampleHypergraph`,
  `Papers.arxiv_1811_06821.exampleHypergraph_edgeSet_ncard`,
  `Papers.arxiv_1811_06821.exampleHyperedge_ncard`,
  `Papers.arxiv_1811_06821.exampleHypergraph_regular`: Example 9 (uniform `l`-regular hypergraph
  on the `l`-element subsets of `Fin k`).
* `Papers.arxiv_1811_06821.exampleEdgeTangle`,
  `Papers.arxiv_1811_06821.isHypergraphEdgeTangle_exampleEdgeTangle`,
  `Papers.arxiv_1811_06821.not_exists_nonneg_real_weight_decider_exampleEdgeTangle`,
  `Papers.arxiv_1811_06821.not_exists_nat_weight_decider_exampleEdgeTangle`,
  `Papers.arxiv_1811_06821.exists_isHypergraphEdgeTangle_not_exists_nat_weight_decider`:
  Theorem 10 (hypergraph `k`-edge-tangle admitting no `ℕ`-valued weighted decider).
* `Papers.arxiv_1811_06821.not_exists_real_weight_decider_exampleEdgeTangle`: closing remark of
  Section 3 (for `k = 2 * l`, `3 ≤ l`, no arbitrary possibly-negative `ℝ`-valued decider exists).
-/

public section

namespace Papers.arxiv_1811_06821

section HypergraphEdgeTangles

variable {V : Type*}

/-- An *(edge) cut* of a hypergraph `H : Hypergraph V` is a bipartition `(A, B)` of `H.vertexSet`.
-/
@[expose] def IsHypergraphEdgeCut (H : _root_.Hypergraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = H.vertexSet

/-- The set of hyperedges of `H` meeting both `A` and `B`. -/
@[expose] def hypergraphCutEdgeSet (H : _root_.Hypergraph V) (A B : Set V) : Set (Set V) :=
  {e ∈ H.edgeSet | (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty}

/-- The set of hyperedges of `H` incident with at least one vertex in `B`. -/
@[expose] def hypergraphIncidentEdgeSet (H : _root_.Hypergraph V) (B : Set V) : Set (Set V) :=
  {e ∈ H.edgeSet | (e ∩ B).Nonempty}

/-- A *`k`-edge-tangle* of a hypergraph `H : Hypergraph V`. -/
@[expose] def IsHypergraphEdgeTangle (H : _root_.Hypergraph V) (k : ℕ)
    (τ : Set (Set V × Set V)) : Prop :=
  (∀ ⦃p : Set V × Set V⦄, p ∈ τ →
    IsHypergraphEdgeCut H p.1 p.2 ∧ (hypergraphCutEdgeSet H p.1 p.2).encard < k) ∧
  (∀ A B : Set V, IsHypergraphEdgeCut H A B → (hypergraphCutEdgeSet H A B).encard < k →
    (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
  (∀ ⦃p₁ p₂ p₃ : Set V × Set V⦄, p₁ ∈ τ → p₂ ∈ τ → p₃ ∈ τ →
    (p₁.2 ∩ p₂.2 ∩ p₃.2).Nonempty) ∧
  (∀ ⦃p : Set V × Set V⦄, p ∈ τ → (k : ℕ∞) ≤ (hypergraphIncidentEdgeSet H p.2).encard)

lemma IsHypergraphEdgeTangle.not_swap_mem {H : _root_.Hypergraph V} {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : IsHypergraphEdgeTangle H k τ)
    {p : Set V × Set V} (hp : p ∈ τ) : p.swap ∉ τ := by
  intro hswap
  obtain ⟨x, ⟨hxB, hxA⟩, _⟩ := hτ.2.2.1 hp hswap hp
  exact Set.disjoint_left.mp (hτ.1 hp).1.1 hxA hxB

/-- **Example 9** vertex type: `l`-element subsets of `Fin k`. -/
abbrev ExampleVertex (k l : ℕ) : Type :=
  {s : Finset (Fin k) // s.card = l}

/-- The `i`-th hyperedge of Example 9: all `l`-element subsets of `Fin k` containing `i`. -/
@[expose] def exampleHyperedge (k l : ℕ) (i : Fin k) : Set (ExampleVertex k l) :=
  {v | i ∈ v.1}

/-- **Example 9** (`weighted-deciders-journal.tex`): the uniform `l`-regular hypergraph on the
`l`-element subsets of `Fin k` whose `k` hyperedges are `exampleHyperedge k l i` for `i : Fin k`.
-/
@[expose] def exampleHypergraph (k l : ℕ) : _root_.Hypergraph (ExampleVertex k l) where
  vertexSet := Set.univ
  edgeSet := Set.range (exampleHyperedge k l)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- For `1 ≤ l < k`, the `k` hyperedges of `exampleHypergraph k l` are pairwise distinct. -/
theorem exampleHyperedge_injective {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) :
    Function.Injective (exampleHyperedge k l) := by
  intro i j hij
  by_contra hne
  have hcard : (((Finset.univ : Finset (Fin k)).erase i).erase j).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have hle : l - 1 ≤ (((Finset.univ : Finset (Fin k)).erase i).erase j).card := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
  have hi_not : i ∉ t := fun hi ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub hi)).2).1 rfl
  have hj_not : j ∉ t := fun hj ↦ (Finset.mem_erase.mp (ht_sub hj)).1 rfl
  let v : ExampleVertex k l :=
    ⟨insert i t, by rw [Finset.card_insert_of_notMem hi_not, ht_card]; omega⟩
  have hv_i : v ∈ exampleHyperedge k l i := Finset.mem_insert_self i t
  have hv_j : v ∈ exampleHyperedge k l j := hij ▸ hv_i
  rcases Finset.mem_insert.mp hv_j with hji | hjt
  · exact hne hji.symm
  · exact hj_not hjt

/-- `exampleHypergraph k l` has exactly `k` hyperedges (for `1 ≤ l < k`). -/
theorem exampleHypergraph_edgeSet_ncard {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) :
    (exampleHypergraph k l).edgeSet.ncard = k := by
  change (Set.range (exampleHyperedge k l)).ncard = k
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (exampleHyperedge_injective hl1 hlk),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Each hyperedge of `exampleHypergraph k l` has cardinality `Nat.choose (k - 1) (l - 1)`
(uniformity in Example 9). -/
theorem exampleHyperedge_ncard {k l : ℕ} (hl1 : 1 ≤ l) (i : Fin k) :
    (exampleHyperedge k l i).ncard = Nat.choose (k - 1) (l - 1) := by
  classical
  have hcard : (exampleHyperedge k l i).toFinset.card =
      (((Finset.univ : Finset (Fin k)).erase i).powersetCard (l - 1)).card := by
    refine Finset.card_bij (fun v _ ↦ v.1.erase i) ?_ ?_ ?_
    · intro v hv
      have hvi : i ∈ v.1 := Set.mem_toFinset (s := exampleHyperedge k l i).mp hv
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hvi, v.2]
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : i ∈ v₁.1 := Set.mem_toFinset (s := exampleHyperedge k l i).mp hv₁
      have h2 : i ∈ v₂.1 := Set.mem_toFinset (s := exampleHyperedge k l i).mp hv₂
      apply Subtype.ext
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hi_not : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨⟨insert i t, by rw [Finset.card_insert_of_notMem hi_not, ht.2]; omega⟩, ?_, ?_⟩
      · exact Set.mem_toFinset.mpr (Finset.mem_insert_self i t)
      · exact Finset.erase_insert hi_not
  rw [Set.ncard_eq_toFinset_card', hcard, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Every vertex of `exampleHypergraph k l` is incident with exactly `l` hyperedges
(`l`-regularity in Example 9). -/
theorem exampleHypergraph_regular {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (v : ExampleVertex k l) :
    {e ∈ (exampleHypergraph k l).edgeSet | v ∈ e}.ncard = l := by
  have heq : {e ∈ (exampleHypergraph k l).edgeSet | v ∈ e} =
      exampleHyperedge k l '' (v.1 : Set (Fin k)) := by
    ext e
    constructor
    · rintro ⟨⟨i, rfl⟩, hve⟩
      exact ⟨i, hve, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [heq, Set.ncard_image_of_injective _ (exampleHyperedge_injective hl1 hlk),
    Set.ncard_coe_finset, v.2]

/-- The ground union `⋃_{v ∈ A} v ⊆ Fin k` of a set `A` of vertices of `exampleHypergraph k l`. -/
@[expose] def vertexUnion {k l : ℕ} (A : Set (ExampleVertex k l)) : Set (Fin k) :=
  ⋃ v ∈ A, (v.1 : Set (Fin k))

/-- The `k`-edge-tangle `τ = {(A, B) ∈ S_k | ⋃ A ⊊ Fin k}` in the proof of Theorem 10. -/
@[expose] def exampleEdgeTangle (k l : ℕ) :
    Set (Set (ExampleVertex k l) × Set (ExampleVertex k l)) :=
  {p | IsHypergraphEdgeCut (exampleHypergraph k l) p.1 p.2 ∧
    (hypergraphCutEdgeSet (exampleHypergraph k l) p.1 p.2).encard < k ∧
    vertexUnion p.1 ≠ Set.univ}

private lemma exists_superset_finset_card_eq {k l : ℕ} {s : Finset (Fin k)}
    (hs : s.card ≤ l) (hlk : l ≤ k) :
    ∃ t : Finset (Fin k), s ⊆ t ∧ t.card = l := by
  have hcomp : l - s.card ≤ ((Finset.univ : Finset (Fin k)) \ s).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint s u := by
    rw [Finset.disjoint_left]
    intro x hxs hxu
    exact (Finset.mem_sdiff.mp (hu_sub hxu)).2 hxs
  refine ⟨s ∪ u, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hu_card]
  omega

private lemma not_both_vertexUnion_ne_univ {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    {A B : Set (ExampleVertex k l)} (hcut : IsHypergraphEdgeCut (exampleHypergraph k l) A B) :
    ¬ (vertexUnion A ≠ Set.univ ∧ vertexUnion B ≠ Set.univ) := by
  rintro ⟨hA, hB⟩
  have hexA : ∃ i : Fin k, i ∉ vertexUnion A := by
    by_contra h
    push Not at h
    exact hA (Set.eq_univ_of_forall h)
  have hexB : ∃ j : Fin k, j ∉ vertexUnion B := by
    by_contra h
    push Not at h
    exact hB (Set.eq_univ_of_forall h)
  obtain ⟨i, hi⟩ := hexA
  obtain ⟨j, hj⟩ := hexB
  have hpair_le : ({i, j} : Finset (Fin k)).card ≤ l :=
    le_trans Finset.card_le_two hl2
  obtain ⟨s, hs_sub, hs_card⟩ := exists_superset_finset_card_eq hpair_le hlk
  let v : ExampleVertex k l := ⟨s, hs_card⟩
  have hvU : v ∈ A ∪ B := by rw [hcut.2]; trivial
  rcases hvU with hvA | hvB
  · exact hi (Set.mem_iUnion₂.mpr ⟨v, hvA, hs_sub (Finset.mem_insert_self i {j})⟩)
  · exact hj (Set.mem_iUnion₂.mpr ⟨v, hvB, hs_sub (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self j))⟩)

private lemma hypergraphCutEdgeSet_exampleHypergraph_lt_iff {k l : ℕ}
    (hl1 : 1 ≤ l) (hlk : l < k) {A B : Set (ExampleVertex k l)} :
    (hypergraphCutEdgeSet (exampleHypergraph k l) A B).encard < k ↔
      vertexUnion A ≠ Set.univ ∨ vertexUnion B ≠ Set.univ := by
  have hfinE : (exampleHypergraph k l).edgeSet.Finite := Set.toFinite _
  have hsubE : hypergraphCutEdgeSet (exampleHypergraph k l) A B ⊆
      (exampleHypergraph k l).edgeSet := fun _ he ↦ he.1
  have hfinCut : (hypergraphCutEdgeSet (exampleHypergraph k l) A B).Finite := hfinE.subset hsubE
  have hE_ncard : (exampleHypergraph k l).edgeSet.ncard = k :=
    exampleHypergraph_edgeSet_ncard hl1 hlk
  have hlt_iff_ssub :
      (hypergraphCutEdgeSet (exampleHypergraph k l) A B).encard < k ↔
        hypergraphCutEdgeSet (exampleHypergraph k l) A B ≠ (exampleHypergraph k l).edgeSet := by
    rw [← hfinCut.cast_ncard_eq, Nat.cast_lt]
    constructor
    · intro hlt heq
      rw [heq, hE_ncard] at hlt
      exact lt_irrefl _ hlt
    · intro hne
      have hlt := Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hsubE, hne⟩) hfinE
      rwa [hE_ncard] at hlt
  rw [hlt_iff_ssub]
  have hmem_iff : ∀ i : Fin k,
      exampleHyperedge k l i ∈ hypergraphCutEdgeSet (exampleHypergraph k l) A B ↔
        i ∈ vertexUnion A ∧ i ∈ vertexUnion B := by
    intro i
    simp only [hypergraphCutEdgeSet, Set.mem_ofPred_eq, exampleHypergraph, Set.mem_range,
      exists_apply_eq_apply, true_and, Set.Nonempty, Set.mem_inter_iff, exampleHyperedge,
      vertexUnion, Set.mem_iUnion, exists_prop, Finset.mem_coe]
    constructor
    · rintro ⟨⟨v, hvi, hvA⟩, ⟨w, hwi, hwB⟩⟩
      exact ⟨⟨v, hvA, hvi⟩, ⟨w, hwB, hwi⟩⟩
    · rintro ⟨⟨v, hvA, hvi⟩, ⟨w, hwB, hwi⟩⟩
      exact ⟨⟨v, hvi, hvA⟩, ⟨w, hwi, hwB⟩⟩
  constructor
  · intro hne
    by_contra hboth
    push Not at hboth
    apply hne
    refine Set.Subset.antisymm hsubE ?_
    rintro _ ⟨i, rfl⟩
    rw [hmem_iff]
    exact ⟨hboth.1.symm ▸ Set.mem_univ i, hboth.2.symm ▸ Set.mem_univ i⟩
  · rintro (hA | hB) heq
    · apply hA
      refine Set.eq_univ_of_forall fun i ↦ ?_
      have hmem : exampleHyperedge k l i ∈ hypergraphCutEdgeSet (exampleHypergraph k l) A B := by
        rw [heq]; exact ⟨i, rfl⟩
      exact ((hmem_iff i).mp hmem).1
    · apply hB
      refine Set.eq_univ_of_forall fun i ↦ ?_
      have hmem : exampleHyperedge k l i ∈ hypergraphCutEdgeSet (exampleHypergraph k l) A B := by
        rw [heq]; exact ⟨i, rfl⟩
      exact ((hmem_iff i).mp hmem).2

/-- Part 1 of **Theorem 10**: for `3 ≤ l` and `2 * l ≤ k` (hence `6 ≤ k`),
`exampleEdgeTangle k l` is a `k`-edge-tangle of `exampleHypergraph k l`. -/
theorem isHypergraphEdgeTangle_exampleEdgeTangle {k l : ℕ}
    (hl3 : 3 ≤ l) (h2l : 2 * l ≤ k) :
    IsHypergraphEdgeTangle (exampleHypergraph k l) k (exampleEdgeTangle k l) := by
  have hl1 : 1 ≤ l := by omega
  have hl2 : 2 ≤ l := by omega
  have hlk : l < k := by omega
  refine ⟨fun p hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hcut hord ↦ ?_, fun p₁ p₂ p₃ h₁ h₂ h₃ ↦ ?_,
    fun p hp ↦ ?_⟩
  · rcases (hypergraphCutEdgeSet_exampleHypergraph_lt_iff hl1 hlk).mp hord with hA | hB
    · exact .inl ⟨hcut, hord, hA⟩
    · have hcut' : IsHypergraphEdgeCut (exampleHypergraph k l) B A :=
        ⟨hcut.1.symm, by rw [Set.union_comm, hcut.2]⟩
      have hord' : (hypergraphCutEdgeSet (exampleHypergraph k l) B A).encard < k := by
        have heq : hypergraphCutEdgeSet (exampleHypergraph k l) B A =
            hypergraphCutEdgeSet (exampleHypergraph k l) A B := by
          ext e; simp [hypergraphCutEdgeSet, and_comm]
        rw [heq]
        exact hord
      exact .inr ⟨hcut', hord', hB⟩
  · have hex : ∀ p ∈ exampleEdgeTangle k l, ∃ i : Fin k, i ∉ vertexUnion p.1 := fun p hp ↦ by
      by_contra h
      push Not at h
      exact hp.2.2 (Set.eq_univ_of_forall h)
    obtain ⟨i₁, hi₁⟩ := hex p₁ h₁
    obtain ⟨i₂, hi₂⟩ := hex p₂ h₂
    obtain ⟨i₃, hi₃⟩ := hex p₃ h₃
    have hcard_le : ({i₁, i₂, i₃} : Finset (Fin k)).card ≤ l := by
      have h3 : ({i₁, i₂, i₃} : Finset (Fin k)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      omega
    obtain ⟨s, hs_sub, hs_card⟩ := exists_superset_finset_card_eq hcard_le hlk.le
    let v : ExampleVertex k l := ⟨s, hs_card⟩
    have hv_mem : ∀ (p : Set (ExampleVertex k l) × Set (ExampleVertex k l)) (i : Fin k),
        IsHypergraphEdgeCut (exampleHypergraph k l) p.1 p.2 →
        i ∉ vertexUnion p.1 → i ∈ s → v ∈ p.2 := fun p i hcut hi his ↦ by
      have hvU : v ∈ p.1 ∪ p.2 := by rw [hcut.2]; trivial
      refine hvU.resolve_left fun hv1 ↦ hi (Set.mem_iUnion₂.mpr ⟨v, hv1, his⟩)
    refine ⟨v, ⟨hv_mem p₁ i₁ h₁.1 hi₁ (hs_sub (by simp)),
      hv_mem p₂ i₂ h₂.1 hi₂ (hs_sub (by simp))⟩,
      hv_mem p₃ i₃ h₃.1 hi₃ (hs_sub (by simp))⟩
  · have hB_univ : vertexUnion p.2 = Set.univ := by
      by_contra hB
      exact not_both_vertexUnion_ne_univ hl2 hlk.le hp.1 ⟨hp.2.2, hB⟩
    have hinc_eq : hypergraphIncidentEdgeSet (exampleHypergraph k l) p.2 =
        (exampleHypergraph k l).edgeSet := by
      refine Set.Subset.antisymm (fun _ he ↦ he.1) ?_
      rintro _ ⟨i, rfl⟩
      have hi : i ∈ vertexUnion p.2 := hB_univ ▸ Set.mem_univ i
      obtain ⟨v, hvB, hvi⟩ := Set.mem_iUnion₂.mp hi
      exact ⟨⟨i, rfl⟩, ⟨v, hvi, hvB⟩⟩
    rw [hinc_eq]
    have hfinE : (exampleHypergraph k l).edgeSet.Finite := Set.toFinite _
    rw [← hfinE.cast_ncard_eq, exampleHypergraph_edgeSet_ncard hl1 hlk]

/-- Double-counting identity over `ℝ` for the `k` principal cuts `(A_i, B_i)` of
`exampleHypergraph k l` used in the proofs of Theorem 10 and the real-weight remark. -/
theorem sum_exampleCut_sub_eq {k l : ℕ} (w : ExampleVertex k l → ℝ) :
    ∑ i : Fin k, ((∑ᶠ v ∈ {v : ExampleVertex k l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex k l | i ∉ v.1}, w v)) =
      ∑ v : ExampleVertex k l, w v * (2 * (l : ℝ) - (k : ℝ)) := by
  classical
  have hterm : ∀ i : Fin k,
      (∑ᶠ v ∈ {v : ExampleVertex k l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex k l | i ∉ v.1}, w v) =
      ∑ v : ExampleVertex k l, if i ∈ v.1 then w v else -w v := fun i ↦ by
    rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
    have h1 : {v : ExampleVertex k l | i ∈ v.1}.toFinset =
        Finset.univ.filter (fun v : ExampleVertex k l ↦ i ∈ v.1) := by ext v; simp
    have h2 : {v : ExampleVertex k l | i ∉ v.1}.toFinset =
        Finset.univ.filter (fun v : ExampleVertex k l ↦ i ∉ v.1) := by ext v; simp
    rw [h1, h2, Finset.sum_ite, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hpos : (Finset.univ.filter (fun i : Fin k ↦ i ∈ v.1)).card = l := by
    have heq : Finset.univ.filter (fun i : Fin k ↦ i ∈ v.1) = v.1 := by ext i; simp
    rw [heq, v.2]
  have hneg : (Finset.univ.filter (fun i : Fin k ↦ i ∉ v.1)).card = k - l := by
    have heq : Finset.univ.filter (fun i : Fin k ↦ i ∉ v.1) = Finset.univ \ v.1 := by
      ext i; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, v.2]
  have hlk : l ≤ k := by
    have := Finset.card_le_univ v.1
    rw [Fintype.card_fin, v.2] at this
    exact this
  rw [hpos, hneg, Nat.cast_sub hlk]
  ring

private lemma principalCut_mem_exampleEdgeTangle {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (i : Fin k) :
    ({v : ExampleVertex k l | i ∉ v.1}, {v : ExampleVertex k l | i ∈ v.1}) ∈
      exampleEdgeTangle k l := by
  have hcut : IsHypergraphEdgeCut (exampleHypergraph k l)
      {v : ExampleVertex k l | i ∉ v.1} {v : ExampleVertex k l | i ∈ v.1} := by
    refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ hv1 hv2, ?_⟩
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, exampleHypergraph, Set.mem_univ, iff_true]
    exact em' (i ∈ v.1)
  have hnot_univ : vertexUnion {v : ExampleVertex k l | i ∉ v.1} ≠ Set.univ := by
    intro huniv
    have hi : i ∈ vertexUnion {v : ExampleVertex k l | i ∉ v.1} := huniv ▸ Set.mem_univ i
    obtain ⟨v, hv_not, hvi⟩ := Set.mem_iUnion₂.mp hi
    exact hv_not hvi
  have hord : (hypergraphCutEdgeSet (exampleHypergraph k l)
      {v : ExampleVertex k l | i ∉ v.1} {v : ExampleVertex k l | i ∈ v.1}).encard < k :=
    (hypergraphCutEdgeSet_exampleHypergraph_lt_iff hl1 hlk).mpr (.inl hnot_univ)
  exact ⟨hcut, hord, hnot_univ⟩

/-- No nonnegative real vertex weighting decides `exampleEdgeTangle k l` when
`3 ≤ l` and `2 * l ≤ k` (hence `6 ≤ k`). -/
theorem not_exists_nonneg_real_weight_decider_exampleEdgeTangle {k l : ℕ}
    (hl3 : 3 ≤ l) (h2l : 2 * l ≤ k) :
    ¬ ∃ w : ExampleVertex k l → ℝ, (∀ v, 0 ≤ w v) ∧
      ∀ A B : Set (ExampleVertex k l),
        IsHypergraphEdgeCut (exampleHypergraph k l) A B →
        (hypergraphCutEdgeSet (exampleHypergraph k l) A B).encard < k →
        ((A, B) ∈ exampleEdgeTangle k l ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  rintro ⟨w, hw_nonneg, hdec⟩
  have hl1 : 1 ≤ l := by omega
  have hlk : l < k := by omega
  have hterm_pos : ∀ i : Fin k,
      0 < (∑ᶠ v ∈ {v : ExampleVertex k l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex k l | i ∉ v.1}, w v) := fun i ↦ by
    have hmem := principalCut_mem_exampleEdgeTangle hl1 hlk i
    have hlt := (hdec _ _ hmem.1 hmem.2.1).mp hmem
    linarith
  have hpos_sum : 0 < ∑ i : Fin k,
      ((∑ᶠ v ∈ {v : ExampleVertex k l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex k l | i ∉ v.1}, w v)) :=
    Finset.sum_pos (fun i _ ↦ hterm_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcoeff_nonpos : (2 * (l : ℝ) - (k : ℝ)) ≤ 0 := by
    have h2lr : (2 * l : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2l
    linarith
  have hnonpos_sum : ∑ v : ExampleVertex k l, w v * (2 * (l : ℝ) - (k : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg v) hcoeff_nonpos
  rw [sum_exampleCut_sub_eq w] at hpos_sum
  linarith

/-- **Theorem 10** (`weighted-deciders-journal.tex`): for `3 ≤ l` and `2 * l ≤ k` (hence `6 ≤ k`),
`exampleEdgeTangle k l` has no `ℕ`-valued weighted vertex decider. -/
theorem not_exists_nat_weight_decider_exampleEdgeTangle {k l : ℕ}
    (hl3 : 3 ≤ l) (h2l : 2 * l ≤ k) :
    ¬ ∃ w : ExampleVertex k l → ℕ,
      ∀ A B : Set (ExampleVertex k l),
        IsHypergraphEdgeCut (exampleHypergraph k l) A B →
        (hypergraphCutEdgeSet (exampleHypergraph k l) A B).encard < k →
        ((A, B) ∈ exampleEdgeTangle k l ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  rintro ⟨w, hdec⟩
  apply not_exists_nonneg_real_weight_decider_exampleEdgeTangle hl3 h2l
  refine ⟨fun v ↦ (w v : ℝ), fun v ↦ Nat.cast_nonneg _, fun A B hcut hord ↦ ?_⟩
  rw [hdec A B hcut hord]
  have hcast : ∀ S : Set (ExampleVertex k l),
      ∑ᶠ u ∈ S, (w u : ℝ) = ((∑ᶠ u ∈ S, w u : ℕ) : ℝ) := fun S ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S), Nat.cast_sum]
  rw [hcast A, hcast B, Nat.cast_lt]

/-- Existential statement of **Theorem 10**: for `3 ≤ l` and `2 * l ≤ k` (hence `6 ≤ k`),
`exampleHypergraph k l` admits a `k`-edge-tangle with no `ℕ`-valued weighted decider. -/
theorem exists_isHypergraphEdgeTangle_not_exists_nat_weight_decider {k l : ℕ}
    (hl3 : 3 ≤ l) (h2l : 2 * l ≤ k) :
    ∃ τ : Set (Set (ExampleVertex k l) × Set (ExampleVertex k l)),
      IsHypergraphEdgeTangle (exampleHypergraph k l) k τ ∧
      ¬ ∃ w : ExampleVertex k l → ℕ,
        ∀ A B : Set (ExampleVertex k l),
          IsHypergraphEdgeCut (exampleHypergraph k l) A B →
          (hypergraphCutEdgeSet (exampleHypergraph k l) A B).encard < k →
          ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) :=
  ⟨exampleEdgeTangle k l,
    isHypergraphEdgeTangle_exampleEdgeTangle hl3 h2l,
    not_exists_nat_weight_decider_exampleEdgeTangle hl3 h2l⟩

/-- **Closing remark of Section 3** (`weighted-deciders-journal.tex`): when `k = 2 * l` and
`3 ≤ l`, `exampleEdgeTangle (2 * l) l` has no weighted decider even with arbitrary (possibly
negative) real-valued vertex weights `w : V → ℝ`. -/
theorem not_exists_real_weight_decider_exampleEdgeTangle {l : ℕ} (hl3 : 3 ≤ l) :
    ¬ ∃ w : ExampleVertex (2 * l) l → ℝ,
      ∀ A B : Set (ExampleVertex (2 * l) l),
        IsHypergraphEdgeCut (exampleHypergraph (2 * l) l) A B →
        (hypergraphCutEdgeSet (exampleHypergraph (2 * l) l) A B).encard < 2 * l →
        ((A, B) ∈ exampleEdgeTangle (2 * l) l ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  rintro ⟨w, hdec⟩
  have hl1 : 1 ≤ l := by omega
  have hlk : l < 2 * l := by omega
  have hterm_pos : ∀ i : Fin (2 * l),
      0 < (∑ᶠ v ∈ {v : ExampleVertex (2 * l) l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex (2 * l) l | i ∉ v.1}, w v) := fun i ↦ by
    have hmem := principalCut_mem_exampleEdgeTangle hl1 hlk i
    have hlt := (hdec _ _ hmem.1 hmem.2.1).mp hmem
    linarith
  have hpos_sum : 0 < ∑ i : Fin (2 * l),
      ((∑ᶠ v ∈ {v : ExampleVertex (2 * l) l | i ∈ v.1}, w v) -
        (∑ᶠ v ∈ {v : ExampleVertex (2 * l) l | i ∉ v.1}, w v)) :=
    Finset.sum_pos (fun i _ ↦ hterm_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [sum_exampleCut_sub_eq w] at hpos_sum
  have hzero : ∑ v : ExampleVertex (2 * l) l, w v * (2 * (l : ℝ) - ((2 * l : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    push_cast
    ring
  linarith

end HypergraphEdgeTangles

end Papers.arxiv_1811_06821
