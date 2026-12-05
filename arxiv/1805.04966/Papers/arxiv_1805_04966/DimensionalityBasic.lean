module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Estrada-Moreno, "On the
   $k$-partition dimension of graphs", arXiv:1805.04966, https://arxiv.org/abs/1805.04966.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_04966.Defs
public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Basic Dimensionality Equivalences, $O(n^3)$ BFS, Exterior Major Vertices, and Fan Graphs

This module proves the basic dimensionality characterizations of Section 3 of `arXiv:1805.04966v1`
(Theorems 3, 5, 6, Remark 4, and Proposition 7), verifies the $O(n^3)$ all-pairs BFS computation
of $\mathfrak{d}(G)$ and $\mathfrak{d}^*(G)$, and defines exterior major vertices, terminal
degrees, local/global $\varsigma$-parameters, and fan graphs $F_{1,n}$.

## Main declarations

* `Papers.arxiv_1805_04966.isKPartitionDimensional_iff_eq_minDistinguishingCard`
* `Papers.arxiv_1805_04966.minDistinguishingCard_bounds`,
  `minDistinguishingCard_eq_card_iff_iso_completeGraph_two`
* `Papers.arxiv_1805_04966.isKMetricDimensional_iff_eq_minDistinguishingCard`
* `Papers.arxiv_1805_04966.isKPartitionDimensional_iff_isKMetricDimensional`
* `Papers.arxiv_1805_04966.minDistinguishingCard_eq_two_iff_exists_isTwin`
* `Papers.arxiv_1805_04966.tableDistinguishCount`, `computableMinDistinguishingCard`,
  `computableMaxDistinguishingCard`, `computableDistinguishingSteps`
* `Papers.arxiv_1805_04966.IsMajorVertex`, `IsTerminalOf`, `terminalVertices`,
  `terminalDegree`, `IsExteriorMajorVertex`, `exteriorMajorSet`, `terminalPairDist`,
  `minTerminalDist`, `localVarsigma`, `globalVarsigma`, `fanGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v1`):
* Section 3: Theorem 3 (`main.tex:119-121`), $O(n^3)$ complexity of $\mathfrak{d}(G)$, Remark 4
  (`main.tex:136-138`), Theorem 5 (`main.tex:142-144`), Theorem 6 (`main.tex:148-150`),
  Proposition 7 (`main.tex:154-156`), major and exterior major vertices, terminal degrees, and
  $\varsigma$-parameters.
* Section 4: $O(n^3)$ computation of $\mathfrak{d}^*(G)$ and fan graphs $F_{1,n} = K_1 + P_n$.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Section 3 Dimensionality Equivalences & Twin Characterization -/

section DimensionalityChar

variable {V : Type*}

/-- A finite nontrivial graph `G` is `k`-partition dimensional if and only if
`k = minDistinguishingCard G`. -/
theorem isKPartitionDimensional_iff_eq_minDistinguishingCard [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {k : ℕ} :
    IsKPartitionDimensional G k ↔ k = minDistinguishingCard G := by
  refine ⟨fun ⟨hk_mem, hk_max⟩ ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨P, _, hgen, _⟩ := hk_mem
    exact le_antisymm hgen.le_minDistinguishingCard (hk_max (exists_isKPartitionBasis le_rfl))
  · subst hk
    exact ⟨exists_isKPartitionBasis le_rfl, fun r ⟨P, hP⟩ ↦ hP.2.1.le_minDistinguishingCard⟩

theorem isKPartitionDimensional_minDistinguishingCard [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : IsKPartitionDimensional G (minDistinguishingCard G) :=
  isKPartitionDimensional_iff_eq_minDistinguishingCard.mpr rfl

/-- A finite nontrivial graph `G` is `k`-metric dimensional if and only if
`k = minDistinguishingCard G`. -/
theorem isKMetricDimensional_iff_eq_minDistinguishingCard [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {k : ℕ} :
    IsKMetricDimensional G k ↔ k = minDistinguishingCard G := by
  refine ⟨fun ⟨hk_mem, hk_max⟩ ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨S, _, hgen, _⟩ := hk_mem
    exact le_antisymm hgen.le_minDistinguishingCard (hk_max (exists_isKMetricBasis le_rfl))
  · subst hk
    exact ⟨exists_isKMetricBasis le_rfl, fun r ⟨S, hS⟩ ↦ hS.2.1.le_minDistinguishingCard⟩

theorem isKMetricDimensional_minDistinguishingCard [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : IsKMetricDimensional G (minDistinguishingCard G) :=
  isKMetricDimensional_iff_eq_minDistinguishingCard.mpr rfl

/-- A finite nontrivial graph `G` is `k`-partition dimensional if and only if it is `k`-metric
dimensional. -/
theorem isKPartitionDimensional_iff_isKMetricDimensional [Finite V] [Nontrivial V]
    (G : SimpleGraph V) (k : ℕ) :
    IsKPartitionDimensional G k ↔ IsKMetricDimensional G k :=
  isKPartitionDimensional_iff_eq_minDistinguishingCard.trans
    isKMetricDimensional_iff_eq_minDistinguishingCard.symm

private lemma exists_two_le_degree_of_connected [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) : ∃ v : V, 2 ≤ G.degree v := by
  classical
  obtain ⟨v₀, v₁, v₂, h01, h02, h12⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  have hdeg_of_path : ∀ {a b : V} (p : G.Path a b), 2 ≤ p.val.length →
      2 ≤ G.degree (p.val.getVert 1) := by
    intro a b p hp2
    have h0_adj : G.Adj (p.val.getVert 1) (p.val.getVert 0) :=
      (p.val.adj_getVert_succ (by omega : 0 < p.val.length)).symm
    have h2_adj : G.Adj (p.val.getVert 1) (p.val.getVert 2) :=
      p.val.adj_getVert_succ (by omega : 1 < p.val.length)
    have h02_ne : p.val.getVert 0 ≠ p.val.getVert 2 := fun heq ↦ by
      have hinj := p.property.getVert_injOn (by omega : 0 ≤ p.val.length) hp2 heq
      omega
    have hsub : ({p.val.getVert 0, p.val.getVert 2} : Finset V) ⊆
        G.neighborFinset (p.val.getVert 1) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact (mem_neighborFinset _ _ _).mpr h0_adj
      · rw [Finset.mem_singleton.mp hw2]; exact (mem_neighborFinset _ _ _).mpr h2_adj
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pair h02_ne).symm.trans_le (Finset.card_le_card hsub)
  have hadj_of_lt2 : ∀ {a b : V} (w : G.Walk a b), a ≠ b → ¬ 2 ≤ w.length → G.Adj a b := by
    intro a b w hab hw
    cases w with
    | nil => exact (hab rfl).elim
    | cons hadj tail =>
      cases tail with
      | nil => exact hadj
      | cons _ _ => simp at hw
  let p := (hG v₀ v₁).some.toPath
  let q := (hG v₀ v₂).some.toPath
  by_cases hp2 : 2 ≤ p.val.length
  · exact ⟨p.val.getVert 1, hdeg_of_path p hp2⟩
  · by_cases hq2 : 2 ≤ q.val.length
    · exact ⟨q.val.getVert 1, hdeg_of_path q hq2⟩
    · have hadj1 : G.Adj v₀ v₁ := hadj_of_lt2 p.val h01 hp2
      have hadj2 : G.Adj v₀ v₂ := hadj_of_lt2 q.val h02 hq2
      have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset v₀ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact (mem_neighborFinset _ _ _).mpr hadj1
        · rw [Finset.mem_singleton.mp hw2]; exact (mem_neighborFinset _ _ _).mpr hadj2
      exact ⟨v₀, by rw [← card_neighborFinset_eq_degree]; exact
        (Finset.card_pair h12).symm.trans_le (Finset.card_le_card hsub)⟩

/-- For any connected graph `G` of order `n ≥ 3`, `2 ≤ minDistinguishingCard G ≤ n - 1`. -/
theorem minDistinguishingCard_bounds [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    2 ≤ minDistinguishingCard G ∧ minDistinguishingCard G ≤ Fintype.card V - 1 := by
  classical
  have instLF : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨two_le_minDistinguishingCard G, ?_⟩
  obtain ⟨v, hv⟩ := exists_two_le_degree_of_connected hG hcard
  have h1lt : 1 < (G.neighborFinset v).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  rw [mem_neighborFinset] at ha hb
  have hv_not : v ∉ distinguishingSet G a b := by
    rw [mem_distinguishingSet_iff, edist_eq_one_iff_adj.mpr ha, edist_eq_one_iff_adj.mpr hb]
    exact not_not.mpr rfl
  have hsub : distinguishingSet G a b ⊆ ({v}ᶜ : Set V) := fun z hz hzv ↦ hv_not (hzv ▸ hz)
  have hle : (distinguishingSet G a b).ncard ≤ Fintype.card V - 1 := by
    calc (distinguishingSet G a b).ncard
        ≤ ({v}ᶜ : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card V - ({v} : Set V).ncard := Set.ncard_compl _
      _ = Fintype.card V - 1 := by rw [Nat.card_eq_fintype_card, Set.ncard_singleton]
  exact (minDistinguishingCard_le_ncard hab).trans hle

/-- For a connected graph `G` of order `n ≥ 2`, `minDistinguishingCard G = n` if and only if
`G ≃g completeGraph (Fin 2)`. -/
theorem minDistinguishingCard_eq_card_iff_iso_completeGraph_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    minDistinguishingCard G = Fintype.card V ↔ Nonempty (G ≃g completeGraph (Fin 2)) := by
  classical
  constructor
  · intro heq
    have hle2 : Fintype.card V ≤ 2 := by
      by_contra h3
      have h3' : 3 ≤ Fintype.card V := by omega
      have hbd := (minDistinguishingCard_bounds hG h3').2
      omega
    have hcard2 : Fintype.card V = 2 := by omega
    let e := Fintype.equivFinOfCardEq hcard2
    have hadj_all : ∀ x y : V, x ≠ y → G.Adj x y := fun x y hxy ↦ by
      obtain ⟨p, hp⟩ := (hG x y).exists_path_of_dist
      have hplen : p.length ≤ 1 := by
        have hlen := List.Nodup.length_le_card hp.1.support_nodup
        rw [Walk.length_support] at hlen
        omega
      have hpos : 0 < G.dist x y := hG.pos_dist_of_ne hxy
      rw [← hp.2] at hpos
      have hp1 : p.length = 1 := by omega
      exact dist_eq_one_iff_adj.mp (hp.2.symm.trans hp1)
    exact ⟨⟨e, fun {x y} ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hadj_all x y hxy, e.injective.ne hxy]⟩⟩
  · rintro ⟨f⟩
    have hcardV : Fintype.card V = 2 :=
      (Fintype.card_congr f.toEquiv).trans (Fintype.card_fin 2)
    rw [minDistinguishingCard_eq_of_iso f, hcardV]
    refine le_antisymm ?_ ?_
    · exact (minDistinguishingCard_le_card (completeGraph (Fin 2))).trans_eq (Fintype.card_fin 2)
    · obtain ⟨x, y, hxy, hx⟩ := exists_ne_ncard_distinguishingSet_eq_min (completeGraph (Fin 2))
      have hxy01 : ({x, y} : Set (Fin 2)) = Set.univ := by
        ext z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      have hsub := pair_subset_distinguishingSet (G := completeGraph (Fin 2)) hxy
      rw [hxy01, Set.univ_subset_iff] at hsub
      rw [← hx, hsub, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For a finite nontrivial graph `G`, `minDistinguishingCard G = 2` if and only if `G` contains a
pair of twin vertices. -/
theorem minDistinguishingCard_eq_two_iff_exists_isTwin [Finite V] [Nontrivial V]
    (G : SimpleGraph V) :
    minDistinguishingCard G = 2 ↔ ∃ x y : V, G.IsTwin x y := by
  constructor
  · intro heq
    obtain ⟨x, y, hxy, hcard⟩ := exists_ne_ncard_distinguishingSet_eq_min G
    rw [heq] at hcard
    have hpair : distinguishingSet G x y = {x, y} :=
      (Set.eq_of_subset_of_ncard_le (pair_subset_distinguishingSet hxy)
        (by rw [hcard, Set.ncard_pair hxy]) (Set.toFinite _)).symm
    exact ⟨x, y, (isTwin_iff_distinguishingSet_eq_pair hxy).mpr hpair⟩
  · rintro ⟨x, y, htw⟩
    have hpair := (isTwin_iff_distinguishingSet_eq_pair htw.ne).mp htw
    refine le_antisymm ?_ (two_le_minDistinguishingCard G)
    calc minDistinguishingCard G ≤ (distinguishingSet G x y).ncard :=
          minDistinguishingCard_le_ncard htw.ne
      _ = 2 := by rw [hpair, Set.ncard_pair htw.ne]

end DimensionalityChar

/-! ### 2. Verified $O(n^3)$ All-Pairs BFS Computation of $\mathfrak{d}(G)$ & $\mathfrak{d}^*(G)$ -/

section Complexity

/-- Pair-distinguishing count `|{z : d z x ≠ d z y}|` computed from an all-pairs BFS table `d`.
-/
def tableDistinguishCount {n : ℕ} (d : Fin n → Fin n → Option ℕ) (x y : Fin n) : ℕ :=
  (Finset.univ.filter fun z : Fin n ↦ d z x ≠ d z y).card

/-- Definitional expansion of `tableDistinguishCount`. -/
theorem tableDistinguishCount_def {n : ℕ} (d : Fin n → Fin n → Option ℕ) (x y : Fin n) :
    tableDistinguishCount d x y = (Finset.univ.filter fun z : Fin n ↦ d z x ≠ d z y).card := rfl

/-- Computable all-pairs BFS algorithm computing $\mathfrak{d}(G)$ on `Fin n` (`2 ≤ n`). -/
def computableMinDistinguishingCard {n : ℕ} (hn : 2 ≤ n) (A : AdjListGraph n) : ℕ :=
  let d : Fin n → Fin n → Option ℕ := fun u v ↦ (adjListBfs A u).1 v
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have hne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  pairs.inf' hne fun p ↦ tableDistinguishCount d p.1 p.2

/-- Definitional expansion of `computableMinDistinguishingCard`. -/
theorem computableMinDistinguishingCard_def {n : ℕ} (hn : 2 ≤ n) (A : AdjListGraph n) :
    computableMinDistinguishingCard hn A =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        fun p ↦ tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2 := rfl

/-- Computable all-pairs BFS algorithm computing $\mathfrak{d}^*(G)$ on `Fin n` (`2 ≤ n`). -/
def computableMaxDistinguishingCard {n : ℕ} (hn : 2 ≤ n) (A : AdjListGraph n) : ℕ :=
  let d : Fin n → Fin n → Option ℕ := fun u v ↦ (adjListBfs A u).1 v
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have hne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  pairs.sup' hne fun p ↦ tableDistinguishCount d p.1 p.2

/-- Definitional expansion of `computableMaxDistinguishingCard`. -/
theorem computableMaxDistinguishingCard_def {n : ℕ} (hn : 2 ≤ n) (A : AdjListGraph n) :
    computableMaxDistinguishingCard hn A =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).sup'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        fun p ↦ tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2 := rfl

/-- Total BFS neighbor inspections plus distance-table comparisons performed by
`computableMinDistinguishingCard` and `computableMaxDistinguishingCard`. -/
def computableDistinguishingSteps {n : ℕ} (A : AdjListGraph n) : ℕ :=
  (∑ u : Fin n, (adjListBfs A u).2.2) +
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card * n

/-- Definitional expansion of `computableDistinguishingSteps`. -/
theorem computableDistinguishingSteps_def {n : ℕ} (A : AdjListGraph n) :
    computableDistinguishingSteps A =
      (∑ u : Fin n, (adjListBfs A u).2.2) +
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card * n := rfl

private lemma tableDistinguishCount_eq_ncard {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) (x y : Fin n) :
    tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) x y =
      (distinguishingSet G x y).ncard := by
  classical
  have hset : (Finset.univ.filter fun z : Fin n ↦ (adjListBfs A z).1 x ≠ (adjListBfs A z).1 y) =
      (Set.toFinite (distinguishingSet G x y)).toFinset := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      mem_distinguishingSet_iff_dist hG, adjListBfs_dist_eq hA hG]
    exact ⟨fun h heq ↦ h (congrArg some heq), fun h heq ↦ h (Option.some.inj heq)⟩
  rw [tableDistinguishCount_def, hset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Exactness of `computableMinDistinguishingCard`: on any connected graph represented by `A` on
`Fin n` (`2 ≤ n`), `computableMinDistinguishingCard hn A = minDistinguishingCard G`. -/
theorem computableMinDistinguishingCard_eq {n : ℕ} (hn : 2 ≤ n) {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) :
    computableMinDistinguishingCard hn A = minDistinguishingCard G := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have hne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy, hmin⟩ := exists_ne_ncard_distinguishingSet_eq_min G
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hmem : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := Finset.inf'_le (f := fun p : Fin n × Fin n ↦
        tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2) hmem
      rwa [tableDistinguishCount_eq_ncard hA hG, hmin] at hle
    · have hmem : (y, x) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle := Finset.inf'_le (f := fun p : Fin n × Fin n ↦
        tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2) hmem
      rwa [tableDistinguishCount_eq_ncard hA hG, distinguishingSet_comm, hmin] at hle
  · refine Finset.le_inf' hne _ fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [tableDistinguishCount_eq_ncard hA hG]
    exact minDistinguishingCard_le_ncard hlt.ne

/-- Exactness of `computableMaxDistinguishingCard`: on any connected graph represented by `A` on
`Fin n` (`2 ≤ n`), `computableMaxDistinguishingCard hn A = maxDistinguishingCard G`. -/
theorem computableMaxDistinguishingCard_eq {n : ℕ} (hn : 2 ≤ n) {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (hG : G.Connected) :
    computableMaxDistinguishingCard hn A = maxDistinguishingCard G := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have hne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [tableDistinguishCount_eq_ncard hA hG]
    exact ncard_le_maxDistinguishingCard hlt.ne
  · obtain ⟨x, y, hxy, hmax⟩ := exists_ne_ncard_distinguishingSet_eq_max G
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hmem : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := Finset.le_sup' (f := fun p : Fin n × Fin n ↦
        tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2) hmem
      rwa [tableDistinguishCount_eq_ncard hA hG, hmax] at hle
    · have hmem : (y, x) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle := Finset.le_sup' (f := fun p : Fin n × Fin n ↦
        tableDistinguishCount (fun u v ↦ (adjListBfs A u).1 v) p.1 p.2) hmem
      rwa [tableDistinguishCount_eq_ncard hA hG, distinguishingSet_comm, hmax] at hle

/-- Cubic `O(n^3)` work bound for `computableMinDistinguishingCard` and
`computableMaxDistinguishingCard`: `computableDistinguishingSteps A ≤ 2 * n ^ 3`. -/
theorem computableDistinguishingSteps_le {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) :
    computableDistinguishingSteps A ≤ 2 * n ^ 3 := by
  have hlen : ∀ v : Fin n, (A.adj v).length ≤ n := fun v ↦ by
    have hsub : (A.adj v).toFinset ⊆ Finset.univ := Finset.subset_univ _
    rw [← List.toFinset_card_of_nodup (hA.nodup v)]
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  have hsum_adj : ∑ v : Fin n, (A.adj v).length ≤ n * n := by
    calc ∑ v : Fin n, (A.adj v).length
        ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ ↦ hlen v
      _ = n * n := by simp
  have hbfs : ∑ u : Fin n, (adjListBfs A u).2.2 ≤ n ^ 3 := by
    calc ∑ u : Fin n, (adjListBfs A u).2.2
        ≤ ∑ _u : Fin n, ∑ v : Fin n, (A.adj v).length :=
          Finset.sum_le_sum fun u _ ↦ adjListBfs_steps_le hA u
      _ ≤ ∑ _u : Fin n, n * n := Finset.sum_le_sum fun _ _ ↦ hsum_adj
      _ = n ^ 3 := by simp [pow_succ, mul_assoc]
  have hpairs :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card ≤ n * n := by
    calc ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card
        ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = n * n := by simp
  have hcmp :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card * n ≤ n ^ 3 :=
    (Nat.mul_le_mul_right n hpairs).trans_eq (by simp [pow_succ, mul_assoc])
  rw [computableDistinguishingSteps_def]
  omega

end Complexity

/-! ### 3. Exterior Major Vertices and Fan Graphs -/

section ExteriorMajor

variable {V W : Type*}

/-- A vertex `v` is a *major vertex* of `G` if `3 ≤ G.degree v`. -/
def IsMajorVertex (G : SimpleGraph V) [G.LocallyFinite] (v : V) : Prop :=
  3 ≤ G.degree v

theorem isMajorVertex_def (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    IsMajorVertex G v ↔ 3 ≤ G.degree v := Iff.rfl

/-- An end vertex `u` (`G.degree u = 1`) is a *terminal vertex* of a major vertex `w` if `u` is
reachable from `w` and strictly closer to `w` than to every other major vertex `w' ≠ w`. -/
def IsTerminalOf (G : SimpleGraph V) [G.LocallyFinite] (u w : V) : Prop :=
  G.degree u = 1 ∧ IsMajorVertex G w ∧ G.Reachable u w ∧
    ∀ w' : V, IsMajorVertex G w' → w' ≠ w → G.edist u w < G.edist u w'

theorem isTerminalOf_def (G : SimpleGraph V) [G.LocallyFinite] (u w : V) :
    IsTerminalOf G u w ↔ G.degree u = 1 ∧ IsMajorVertex G w ∧ G.Reachable u w ∧
      ∀ w' : V, IsMajorVertex G w' → w' ≠ w → G.edist u w < G.edist u w' := Iff.rfl

theorem isTerminalOf_iff_dist_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {u w : V} :
    IsTerminalOf G u w ↔ G.degree u = 1 ∧ IsMajorVertex G w ∧
      ∀ w' : V, IsMajorVertex G w' → w' ≠ w → G.dist u w < G.dist u w' := by
  simp only [isTerminalOf_def, hG u w, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun w' _ _ ↦ ?_
  rw [← (hG u w).coe_dist_eq_edist, ← (hG u w').coe_dist_eq_edist, Nat.cast_lt]

theorem IsTerminalOf.unique_major {G : SimpleGraph V} [G.LocallyFinite] {u w₁ w₂ : V}
    (h₁ : IsTerminalOf G u w₁) (h₂ : IsTerminalOf G u w₂) : w₁ = w₂ := by
  by_contra hne
  have hlt1 := h₁.2.2.2 w₂ h₂.2.1 (Ne.symm hne)
  have hlt2 := h₂.2.2.2 w₁ h₁.2.1 hne
  exact absurd (hlt1.trans hlt2) (lt_irrefl _)

/-- The set `terminalVertices G w` (`U(w)`) of terminal vertices of `w`. -/
def terminalVertices (G : SimpleGraph V) [G.LocallyFinite] (w : V) : Set V :=
  {u : V | IsTerminalOf G u w}

theorem terminalVertices_def (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    terminalVertices G w = {u : V | IsTerminalOf G u w} := rfl

@[simp, grind =]
theorem mem_terminalVertices_iff {G : SimpleGraph V} [G.LocallyFinite] {w u : V} :
    u ∈ terminalVertices G w ↔ IsTerminalOf G u w := Iff.rfl

/-- The *terminal degree* `terminalDegree G w` ($\mathrm{ter}(w)$) of a vertex `w`. -/
noncomputable def terminalDegree (G : SimpleGraph V) [G.LocallyFinite] (w : V) : ℕ :=
  (terminalVertices G w).ncard

theorem terminalDegree_def (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    terminalDegree G w = (terminalVertices G w).ncard := rfl

/-- A vertex `w` is an *exterior major vertex* if it is a major vertex with positive terminal
degree. -/
def IsExteriorMajorVertex (G : SimpleGraph V) [G.LocallyFinite] (w : V) : Prop :=
  IsMajorVertex G w ∧ 1 ≤ terminalDegree G w

theorem isExteriorMajorVertex_def (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    IsExteriorMajorVertex G w ↔ IsMajorVertex G w ∧ 1 ≤ terminalDegree G w := Iff.rfl

/-- The set `exteriorMajorSet G` ($\mathcal{M}(G)$) of exterior major vertices of `G` with
terminal degree at least `2`. -/
def exteriorMajorSet (G : SimpleGraph V) [G.LocallyFinite] : Set V :=
  {w : V | IsMajorVertex G w ∧ 2 ≤ terminalDegree G w}

theorem exteriorMajorSet_def (G : SimpleGraph V) [G.LocallyFinite] :
    exteriorMajorSet G = {w : V | IsMajorVertex G w ∧ 2 ≤ terminalDegree G w} := rfl

@[simp, grind =]
theorem mem_exteriorMajorSet_iff {G : SimpleGraph V} [G.LocallyFinite] {w : V} :
    w ∈ exteriorMajorSet G ↔ IsMajorVertex G w ∧ 2 ≤ terminalDegree G w := Iff.rfl

/-- Distance `G.dist u w + G.dist w v` ($\varsigma(u, w, v)$) along `u - w - v`. -/
noncomputable def terminalPairDist (G : SimpleGraph V) (u w v : V) : ℕ :=
  G.dist u w + G.dist w v

theorem terminalPairDist_def (G : SimpleGraph V) (u w v : V) :
    terminalPairDist G u w v = G.dist u w + G.dist w v := rfl

/-- The minimum distance `l(w)` from a vertex `w` to its terminal vertices. -/
noncomputable def minTerminalDist (G : SimpleGraph V) [G.LocallyFinite] (w : V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ terminalVertices G w, G.dist u w = d}

theorem minTerminalDist_def (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    minTerminalDist G w = sInf {d : ℕ | ∃ u ∈ terminalVertices G w, G.dist u w = d} := rfl

/-- The local parameter $\varsigma(w) = \min_{u \ne v \in U(w)} (d(u, w) + d(w, v))$. -/
noncomputable def localVarsigma (G : SimpleGraph V) [G.LocallyFinite] (w : V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ terminalVertices G w, ∃ v ∈ terminalVertices G w,
    u ≠ v ∧ G.dist u w + G.dist w v = d}

theorem localVarsigma_def (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    localVarsigma G w = sInf {d : ℕ | ∃ u ∈ terminalVertices G w, ∃ v ∈ terminalVertices G w,
      u ≠ v ∧ G.dist u w + G.dist w v = d} := rfl

/-- The global parameter $\varsigma(G) = \min_{w \in \mathcal{M}(G)} \varsigma(w)$. -/
noncomputable def globalVarsigma (G : SimpleGraph V) [G.LocallyFinite] : ℕ :=
  sInf {d : ℕ | ∃ w ∈ exteriorMajorSet G, localVarsigma G w = d}

theorem globalVarsigma_def (G : SimpleGraph V) [G.LocallyFinite] :
    globalVarsigma G = sInf {d : ℕ | ∃ w ∈ exteriorMajorSet G, localVarsigma G w = d} := rfl

theorem exists_mem_terminalVertices_dist_eq_minTerminalDist {G : SimpleGraph V}
    [G.LocallyFinite] {w : V} (hw : 1 ≤ terminalDegree G w) :
    ∃ u ∈ terminalVertices G w, G.dist u w = minTerminalDist G w := by
  have hne : (terminalVertices G w).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← terminalDegree_def]; omega)
  obtain ⟨u, hu⟩ := hne
  rw [minTerminalDist_def]
  exact Nat.sInf_mem (s := {d : ℕ | ∃ u ∈ terminalVertices G w, G.dist u w = d})
    ⟨G.dist u w, u, hu, rfl⟩

theorem minTerminalDist_le_dist {G : SimpleGraph V} [G.LocallyFinite] {w u : V}
    (hu : u ∈ terminalVertices G w) : minTerminalDist G w ≤ G.dist u w :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem exists_mem_terminalVertices_localVarsigma [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {w : V} (hw : w ∈ exteriorMajorSet G) :
    ∃ u ∈ terminalVertices G w, ∃ v ∈ terminalVertices G w,
      u ≠ v ∧ G.dist u w + G.dist w v = localVarsigma G w := by
  have h2 : 1 < (terminalVertices G w).ncard := hw.2
  obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
  rw [localVarsigma_def]
  exact Nat.sInf_mem (s := {d : ℕ | ∃ u ∈ terminalVertices G w, ∃ v ∈ terminalVertices G w,
    u ≠ v ∧ G.dist u w + G.dist w v = d}) ⟨G.dist u w + G.dist w v, u, hu, v, hv, huv, rfl⟩

theorem localVarsigma_le_add_dist {G : SimpleGraph V} [G.LocallyFinite] {w u v : V}
    (hu : u ∈ terminalVertices G w) (hv : v ∈ terminalVertices G w) (huv : u ≠ v) :
    localVarsigma G w ≤ G.dist u w + G.dist w v :=
  Nat.sInf_le ⟨u, hu, v, hv, huv, rfl⟩

theorem exists_mem_exteriorMajorSet_globalVarsigma {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) :
    ∃ w ∈ exteriorMajorSet G, localVarsigma G w = globalVarsigma G :=
  let ⟨w, hw⟩ := hM
  by
    rw [globalVarsigma_def]
    exact Nat.sInf_mem (s := {d : ℕ | ∃ w ∈ exteriorMajorSet G, localVarsigma G w = d})
      ⟨localVarsigma G w, w, hw, rfl⟩

theorem globalVarsigma_le_localVarsigma {G : SimpleGraph V} [G.LocallyFinite] {w : V}
    (hw : w ∈ exteriorMajorSet G) : globalVarsigma G ≤ localVarsigma G w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

theorem isMajorVertex_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (v : V) :
    IsMajorVertex H (f v) ↔ IsMajorVertex G v := by
  simp [isMajorVertex_def, f.degree_eq]

theorem isTerminalOf_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (u w : V) :
    IsTerminalOf H (f u) (f w) ↔ IsTerminalOf G u w := by
  have hreach : H.Reachable (f u) (f w) ↔ G.Reachable u w := by
    rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, f.edist_eq]
  simp only [isTerminalOf_def, f.degree_eq, isMajorVertex_iso f, hreach]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h w' hw' hne ↦ ?_, fun h w' hw' hne ↦ ?_⟩))
  · simpa [f.edist_eq] using h (f w') ((isMajorVertex_iso f w').mpr hw') (f.injective.ne hne)
  · rw [← f.apply_symm_apply w', isMajorVertex_iso f] at hw'
    have hne' : f.symm w' ≠ w := fun heq ↦ hne (by rw [← f.apply_symm_apply w', heq])
    have hd := h (f.symm w') hw' hne'
    rwa [← f.edist_eq u w, ← f.edist_eq u (f.symm w'), f.apply_symm_apply] at hd

theorem image_terminalVertices_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (w : V) :
    f '' terminalVertices G w = terminalVertices H (f w) := by
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact (isTerminalOf_iso f u w).mpr hu
  · refine ⟨f.symm z, (isTerminalOf_iso f (f.symm z) w).mp ?_, f.apply_symm_apply z⟩
    simpa [f.apply_symm_apply] using hz

theorem terminalDegree_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (w : V) :
    terminalDegree H (f w) = terminalDegree G w := by
  rw [terminalDegree_def, terminalDegree_def, ← image_terminalVertices_iso f w,
    Set.ncard_image_of_injective _ f.injective]

theorem isExteriorMajorVertex_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (w : V) :
    IsExteriorMajorVertex H (f w) ↔ IsExteriorMajorVertex G w := by
  simp [isExteriorMajorVertex_def, isMajorVertex_iso f, terminalDegree_iso f]

theorem image_exteriorMajorSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) :
    f '' exteriorMajorSet G = exteriorMajorSet H := by
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(isMajorVertex_iso f w).mpr hw.1, by simpa [terminalDegree_iso f] using hw.2⟩
  · refine ⟨f.symm z, ⟨(isMajorVertex_iso f.symm z).mpr hz.1, ?_⟩, f.apply_symm_apply z⟩
    rw [← terminalDegree_iso f (f.symm z), f.apply_symm_apply]; exact hz.2

theorem minTerminalDist_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (w : V) :
    minTerminalDist H (f w) = minTerminalDist G w := by
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨u, hu, rfl⟩
    refine ⟨f.symm u, (isTerminalOf_iso f (f.symm u) w).mp (by simpa [f.apply_symm_apply] using hu),
      ?_⟩
    rw [← f.dist_eq (f.symm u) w, f.apply_symm_apply]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨f u, (isTerminalOf_iso f u w).mpr hu, f.dist_eq u w⟩

theorem localVarsigma_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (w : V) :
    localVarsigma H (f w) = localVarsigma G w := by
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨f.symm u,
      (isTerminalOf_iso f (f.symm u) w).mp (by simpa [f.apply_symm_apply] using hu),
      f.symm v,
      (isTerminalOf_iso f (f.symm v) w).mp (by simpa [f.apply_symm_apply] using hv),
      f.symm.injective.ne huv, ?_⟩
    rw [← f.dist_eq (f.symm u) w, ← f.dist_eq w (f.symm v),
      f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨f u, (isTerminalOf_iso f u w).mpr hu, f v, (isTerminalOf_iso f v w).mpr hv,
      f.injective.ne huv, by rw [f.dist_eq, f.dist_eq]⟩

theorem globalVarsigma_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) :
    globalVarsigma H = globalVarsigma G := by
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨f.symm w, ⟨(isMajorVertex_iso f.symm w).mpr hw.1, ?_⟩, ?_⟩
    · rw [← terminalDegree_iso f (f.symm w), f.apply_symm_apply]; exact hw.2
    · rw [← localVarsigma_iso f (f.symm w), f.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f w, ⟨(isMajorVertex_iso f w).mpr hw.1, by simpa [terminalDegree_iso f] using hw.2⟩,
      localVarsigma_iso f w⟩

/-- The fan graph `F_{1, n} = K_1 + P_n` on `Fin 1 ⊕ Fin n`. -/
def fanGraph (n : ℕ) : SimpleGraph (Fin 1 ⊕ Fin n) :=
  SimpleGraph.join (completeGraph (Fin 1)) (pathGraph n)

theorem fanGraph_def (n : ℕ) :
    fanGraph n = SimpleGraph.join (completeGraph (Fin 1)) (pathGraph n) := rfl

@[simp]
theorem fanGraph_adj_inl_inr (n : ℕ) (a : Fin 1) (b : Fin n) :
    (fanGraph n).Adj (.inl a) (.inr b) := trivial

@[simp]
theorem fanGraph_adj_inr_inl (n : ℕ) (a : Fin n) (b : Fin 1) :
    (fanGraph n).Adj (.inr a) (.inl b) := trivial

@[simp, grind =]
theorem fanGraph_adj_inr_inr (n : ℕ) (a b : Fin n) :
    (fanGraph n).Adj (.inr a) (.inr b) ↔ (pathGraph n).Adj a b := Iff.rfl

@[simp]
theorem not_fanGraph_adj_inl_inl (n : ℕ) (a b : Fin 1) :
    ¬ (fanGraph n).Adj (.inl a) (.inl b) := by
  rw [Subsingleton.elim a b]; exact (fanGraph n).loopless.irrefl _

instance instDecidableRelFanGraphAdj (n : ℕ) : DecidableRel (fanGraph n).Adj :=
  SimpleGraph.instDecidableRelJoinAdj (completeGraph (Fin 1)) (pathGraph n)

theorem connected_fanGraph (n : ℕ) : (fanGraph n).Connected := by
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨.inl 0⟩⟩
  cases x with
  | inl a =>
    obtain rfl := Subsingleton.elim a 0
    cases y with
    | inl b => obtain rfl := Subsingleton.elim b 0; exact Reachable.refl _
    | inr b => exact Adj.reachable (fanGraph_adj_inl_inr n 0 b)
  | inr a =>
    cases y with
    | inl b => exact Adj.reachable (fanGraph_adj_inr_inl n a b)
    | inr b =>
      exact (Adj.reachable (fanGraph_adj_inr_inl n a 0)).trans
        (Adj.reachable (fanGraph_adj_inl_inr n 0 b))

end ExteriorMajor

end Papers.arxiv_1805_04966
