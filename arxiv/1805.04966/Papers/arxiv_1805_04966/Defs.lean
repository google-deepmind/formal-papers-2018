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

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import Mathlib.Order.Setoid.Partition

/-!
# Core Definitions for the $k$-Partition Dimension of Graphs

This module defines the core notions from Sections 2 and 3 of `arXiv:1805.04966v1`:
distinguishing sets $\mathcal{D}_G(x, y)$ with extrema $\mathfrak{d}(G)$ and
$\mathfrak{d}^*(G)$, $k$-metric generators, bases, dimension, and dimensionality, set distances
$d_G(a, S)$, $k$-partition generators, bases, dimension, and dimensionality, together with
Section 2 remarks, Proposition 1, and Corollary 2.

## Main declarations

* `Papers.arxiv_1805_04966.distinguishingSet`, `minDistinguishingCard`,
  `maxDistinguishingCard`, `isTwin_iff_distinguishingSet_eq_pair`
* `Papers.arxiv_1805_04966.IsKMetricGenerator`, `kMetricDim`, `IsKMetricBasis`,
  `IsKMetricDimensional`
* `Papers.arxiv_1805_04966.setEDist`, `setDist`, `singletonsPartition`, `IsKPartitionGenerator`,
  `kPartitionDim`, `IsKPartitionBasis`, `IsKPartitionDimensional`
* `Papers.arxiv_1805_04966.exists_mem_distinguishingSet_of_setEDist_ne`
* `Papers.arxiv_1805_04966.distinguishingSet_inter_nonempty_of_setEDist_ne`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v1`):
* Section 2: $k$-metric and $k$-partition generators, bases, dimensions,
  and same-part / cross-part distinguishing characterizations (Equation (1)).
* Section 3: distinguishing sets $\mathcal{D}_G(x,y)$,
  twin equivalence characterization, `exists_mem_distinguishingSet_of_setEDist_ne`
  (`main.tex:105-107`, Proposition 1), `distinguishingSet_inter_nonempty_of_setEDist_ne`
  (`main.tex:113-115`, Corollary 2), and $\mathfrak{d}(G)$.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Distinguishing Sets and Parameter Extrema $\mathfrak{d}(G)$, $\mathfrak{d}^*(G)$ -/

section Distinguishing

variable {V W : Type*}

/-- The set `distinguishingSet G x y` of vertices in `G` whose extended distance to `x` differs
from their extended distance to `y`. -/
def distinguishingSet (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | G.edist z x ≠ G.edist z y}

/-- Definitional expansion of `distinguishingSet`. -/
theorem distinguishingSet_def (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y = {z : V | G.edist z x ≠ G.edist z y} := rfl

@[simp, grind =]
theorem mem_distinguishingSet_iff {G : SimpleGraph V} {x y z : V} :
    z ∈ distinguishingSet G x y ↔ G.edist z x ≠ G.edist z y := Iff.rfl

/-- On a connected graph, membership in `distinguishingSet G x y` reduces to `G.dist`. -/
theorem mem_distinguishingSet_iff_dist {G : SimpleGraph V} (hG : G.Connected) {x y z : V} :
    z ∈ distinguishingSet G x y ↔ G.dist z x ≠ G.dist z y := by
  rw [mem_distinguishingSet_iff, ← (hG z x).coe_dist_eq_edist, ← (hG z y).coe_dist_eq_edist,
    Nat.cast_injective.ne_iff]

@[simp]
theorem distinguishingSet_self (G : SimpleGraph V) (x : V) :
    distinguishingSet G x x = ∅ := by
  ext z; simp

theorem distinguishingSet_comm (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y = distinguishingSet G y x := by
  ext z; simp [ne_comm]

theorem left_mem_distinguishingSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    x ∈ distinguishingSet G x y := by
  simp only [mem_distinguishingSet_iff, edist_self]
  exact (edist_pos_of_ne hxy).ne

theorem right_mem_distinguishingSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    y ∈ distinguishingSet G x y := by
  rw [distinguishingSet_comm]; exact left_mem_distinguishingSet hxy.symm

theorem pair_subset_distinguishingSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    ({x, y} : Set V) ⊆ distinguishingSet G x y := by
  rintro z (rfl | rfl)
  · exact left_mem_distinguishingSet hxy
  · exact right_mem_distinguishingSet hxy

theorem two_le_ncard_distinguishingSet [Finite V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    2 ≤ (distinguishingSet G x y).ncard := by
  have hsub := Set.ncard_le_ncard (pair_subset_distinguishingSet (G := G) hxy) (Set.toFinite _)
  rwa [Set.ncard_pair hxy] at hsub

theorem image_distinguishingSet_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (x y : V) : f '' distinguishingSet G x y = distinguishingSet H (f x) (f y) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [mem_distinguishingSet_iff, f.edist_eq] using hz
  · refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    rw [mem_distinguishingSet_iff, ← f.edist_eq (f.symm w) x, ← f.edist_eq (f.symm w) y,
      f.apply_symm_apply]
    exact hw

theorem ncard_distinguishingSet_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (x y : V) : (distinguishingSet G x y).ncard = (distinguishingSet H (f x) (f y)).ncard := by
  rw [← image_distinguishingSet_iso f x y, Set.ncard_image_of_injective _ f.injective]

/-- Two distinct vertices `x` and `y` belong to the same twin equivalence class (`G.IsTwin x y`)
if and only if their distinguishing set equals `{x, y}`. -/
theorem isTwin_iff_distinguishingSet_eq_pair {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    G.IsTwin x y ↔ distinguishingSet G x y = {x, y} := by
  classical
  rw [isTwin_iff_forall_adj_of_ne]
  constructor
  · rintro ⟨-, hall⟩
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (pair_subset_distinguishingSet hxy)
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    let ψ : G ≃g G := twinSwapIso (Or.inr ((isTwin_iff_forall_adj_of_ne G x y).mpr ⟨hxy, hall⟩))
    have hzx : G.edist (ψ z) (ψ x) = G.edist z x := ψ.edist_eq z x
    have hzy : ψ z = z := by
      change Equiv.swap x y z = z
      exact Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    have hxy_swap : ψ x = y := by change Equiv.swap x y x = y; simp
    rw [hzy, hxy_swap] at hzx
    exact hz hzx.symm
  · intro heq
    refine ⟨hxy, fun z hzx hzy ↦ ?_⟩
    have hz_not : z ∉ distinguishingSet G x y := by rw [heq]; simp [hzx, hzy]
    have hdist : G.edist z x = G.edist z y := by
      simpa [mem_distinguishingSet_iff] using hz_not
    rw [SimpleGraph.edist_comm (u := z) (v := x), SimpleGraph.edist_comm (u := z) (v := y)] at hdist
    rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hdist]

/-- The minimum cardinality `minDistinguishingCard G` ($\mathfrak{d}(G)$) of distinguishing sets
`distinguishingSet G x y` over all pairs of distinct vertices `x ≠ y`. -/
noncomputable def minDistinguishingCard (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m}

/-- Definitional expansion of `minDistinguishingCard`. -/
theorem minDistinguishingCard_def (G : SimpleGraph V) :
    minDistinguishingCard G =
      sInf {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m} := rfl

/-- The maximum cardinality `maxDistinguishingCard G` ($\mathfrak{d}^*(G)$) of distinguishing sets
`distinguishingSet G x y` over all pairs of distinct vertices `x ≠ y`. -/
noncomputable def maxDistinguishingCard (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m}

/-- Definitional expansion of `maxDistinguishingCard`. -/
theorem maxDistinguishingCard_def (G : SimpleGraph V) :
    maxDistinguishingCard G =
      sSup {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m} := rfl

private lemma distinguishingCardSet_nonempty [Nontrivial V] (G : SimpleGraph V) :
    {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m}.Nonempty :=
  let ⟨x, y, hxy⟩ := exists_pair_ne V
  ⟨(distinguishingSet G x y).ncard, x, y, hxy, rfl⟩

private lemma distinguishingCardSet_bddAbove (G : SimpleGraph V) [Finite V] :
    BddAbove {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m} := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨x, y, _, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

theorem exists_ne_ncard_distinguishingSet_eq_min [Nontrivial V] (G : SimpleGraph V) :
    ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = minDistinguishingCard G :=
  Nat.sInf_mem (distinguishingCardSet_nonempty G)

theorem minDistinguishingCard_le_ncard {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    minDistinguishingCard G ≤ (distinguishingSet G x y).ncard :=
  Nat.sInf_le ⟨x, y, hxy, rfl⟩

theorem exists_ne_ncard_distinguishingSet_eq_max [Finite V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = maxDistinguishingCard G :=
  Nat.sSup_mem (distinguishingCardSet_nonempty G) (distinguishingCardSet_bddAbove G)

theorem ncard_le_maxDistinguishingCard [Finite V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    (distinguishingSet G x y).ncard ≤ maxDistinguishingCard G :=
  le_csSup (distinguishingCardSet_bddAbove G) ⟨x, y, hxy, rfl⟩

theorem two_le_minDistinguishingCard [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ minDistinguishingCard G := by
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min G
  exact heq ▸ two_le_ncard_distinguishingSet hxy

theorem minDistinguishingCard_le_maxDistinguishingCard [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : minDistinguishingCard G ≤ maxDistinguishingCard G := by
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min G
  exact heq ▸ ncard_le_maxDistinguishingCard hxy

theorem minDistinguishingCard_le_card [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    minDistinguishingCard G ≤ Fintype.card V := by
  obtain ⟨x, y, _, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min G
  rw [← heq]
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

theorem maxDistinguishingCard_le_card [Fintype V] (G : SimpleGraph V) :
    maxDistinguishingCard G ≤ Fintype.card V := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hemp : {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x y hxy
      exact (hxy (Subsingleton.elim x y)).elim
    rw [maxDistinguishingCard_def, hemp, csSup_empty]; simp
  · obtain ⟨x, y, _, heq⟩ := exists_ne_ncard_distinguishingSet_eq_max G
    rw [← heq]
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

theorem minDistinguishingCard_eq_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) :
    minDistinguishingCard G = minDistinguishingCard H := by
  refine congrArg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨f x, f y, f.injective.ne hxy, (ncard_distinguishingSet_iso f x y).symm⟩
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨f.symm x, f.symm y, f.symm.injective.ne hxy, ?_⟩
    rw [ncard_distinguishingSet_iso f (f.symm x) (f.symm y), f.apply_symm_apply,
      f.apply_symm_apply]

theorem maxDistinguishingCard_eq_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) :
    maxDistinguishingCard G = maxDistinguishingCard H := by
  refine congrArg sSup (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨f x, f y, f.injective.ne hxy, (ncard_distinguishingSet_iso f x y).symm⟩
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨f.symm x, f.symm y, f.symm.injective.ne hxy, ?_⟩
    rw [ncard_distinguishingSet_iso f (f.symm x) (f.symm y), f.apply_symm_apply,
      f.apply_symm_apply]

end Distinguishing

/-! ### 2. $k$-Metric Generators, Bases, Dimension, and Dimensionality -/

section KMetric

variable {V W : Type*}

/-- A subset `S : Set V` is a *$k$-metric generator* of `G` if every pair of distinct vertices
`x ≠ y` is distinguished by at least `k` vertices in `S`. -/
def IsKMetricGenerator (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧
    ∀ v ∈ T, G.edist v x ≠ G.edist v y

/-- Definitional expansion of `IsKMetricGenerator`. -/
theorem isKMetricGenerator_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧
        ∀ v ∈ T, G.edist v x ≠ G.edist v y := Iff.rfl

/-- Characterization of `IsKMetricGenerator` using `k ≤ T.card`. -/
theorem isKMetricGenerator_iff_le (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ T : Finset V, (T : Set V) ⊆ S ∧ k ≤ T.card ∧
        ∀ v ∈ T, G.edist v x ≠ G.edist v y := by
  refine ⟨fun h x y hxy ↦ let ⟨T, hTS, hcard, hdist⟩ := h hxy; ⟨T, hTS, hcard.ge, hdist⟩,
    fun h x y hxy ↦ ?_⟩
  obtain ⟨T, hTS, hcard, hdist⟩ := h hxy
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨T', (Finset.coe_subset.mpr hT'T).trans hTS, hT'card, fun v hv ↦ hdist v (hT'T hv)⟩

/-- On a connected graph, `IsKMetricGenerator` reduces to checking `G.dist`. -/
theorem isKMetricGenerator_iff_dist_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧
        ∀ v ∈ T, G.dist v x ≠ G.dist v y := by
  refine forall₃_congr fun x y _ ↦ exists_congr fun T ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← (hG v x).coe_dist_eq_edist, ← (hG v y).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

@[simp]
theorem isKMetricGenerator_zero (G : SimpleGraph V) (S : Set V) : IsKMetricGenerator G 0 S :=
  fun _ _ _ ↦ ⟨∅, by simp, rfl, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩

/-- `1`-metric generators coincide with metric generators (`SimpleGraph.IsMetricGenerator`). -/
@[simp]
theorem isKMetricGenerator_one_iff (G : SimpleGraph V) (S : Set V) :
    IsKMetricGenerator G 1 S ↔ G.IsMetricGenerator S := by
  constructor
  · intro h x y hxy
    obtain ⟨T, hTS, hcard, hdist⟩ := h hxy
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨v, hTS (Finset.mem_singleton_self v), hdist v (Finset.mem_singleton_self v)⟩
  · intro h x y hxy
    obtain ⟨v, hvS, hv⟩ := h hxy
    exact ⟨{v}, by simpa using hvS, Finset.card_singleton v, fun w hw ↦ by
      simpa [Finset.mem_singleton.mp hw] using hv⟩

/-- `2`-metric generators coincide with fault-tolerant metric generators
(`SimpleGraph.IsFaultTolerantMetricGenerator`). -/
@[simp]
theorem isKMetricGenerator_two_iff (G : SimpleGraph V) (S : Set V) :
    IsKMetricGenerator G 2 S ↔ G.IsFaultTolerantMetricGenerator S := by
  classical
  rw [isFaultTolerantMetricGenerator_iff_exists_two]
  constructor
  · intro h x y hxy
    obtain ⟨T, hTS, hcard, hdist⟩ := h hxy
    obtain ⟨u, v, huv, hT⟩ := Finset.card_eq_two.mp hcard
    subst hT
    exact ⟨u, hTS (by simp), v, hTS (by simp), huv, hdist u (by simp), hdist v (by simp)⟩
  · intro h x y hxy
    obtain ⟨u, huS, v, hvS, huv, hu, hv⟩ := h hxy
    refine ⟨{u, v}, by simp [Set.insert_subset_iff, huS, hvS], Finset.card_pair huv, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hwv
    · exact hu
    · rw [Finset.mem_singleton.mp hwv]; exact hv

theorem IsKMetricGenerator.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V} (hST : S ⊆ T)
    (hS : IsKMetricGenerator G k S) : IsKMetricGenerator G k T := fun _ _ hxy ↦
  let ⟨F, hFS, hcard, hdist⟩ := hS hxy
  ⟨F, hFS.trans hST, hcard, hdist⟩

theorem IsKMetricGenerator.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V} (hk : k₁ ≤ k₂)
    (hS : IsKMetricGenerator G k₂ S) : IsKMetricGenerator G k₁ S := by
  rw [isKMetricGenerator_iff_le]
  intro x y hxy
  obtain ⟨T, hTS, hcard, hdist⟩ := hS hxy
  exact ⟨T, hTS, hk.trans hcard.ge, hdist⟩

theorem isKMetricGenerator_univ_of_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) : IsKMetricGenerator G k (Set.univ : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro x y hxy
  have hle : k ≤ (distinguishingSet G x y).ncard := hk.trans (minDistinguishingCard_le_ncard hxy)
  let D : Finset V := (Set.toFinite (distinguishingSet G x y)).toFinset
  have hDcard : k ≤ D.card := by
    rwa [← Set.ncard_coe_finset D, Set.Finite.coe_toFinset]
  obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq hDcard
  refine ⟨T, Set.subset_univ _, hTcard, fun v hv ↦ ?_⟩
  have hvD : v ∈ D := hTD hv
  rw [Set.Finite.mem_toFinset] at hvD
  exact hvD

theorem isKMetricGenerator_iff_forall_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : Set V} :
    IsKMetricGenerator G k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → k ≤ (S ∩ distinguishingSet G x y).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro h x y hxy
    obtain ⟨T, hTS, rfl, hdist⟩ := h hxy
    have hsub : (T : Set V) ⊆ S ∩ distinguishingSet G x y := fun v hv ↦ ⟨hTS hv, hdist v hv⟩
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
  · intro h x y hxy
    let D : Finset V := (Set.toFinite (S ∩ distinguishingSet G x y)).toFinset
    have hDcard : k ≤ D.card := by
      rw [← Set.ncard_coe_finset D, Set.Finite.coe_toFinset]; exact h hxy
    obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq hDcard
    refine ⟨T, fun v hv ↦ ?_, hTcard, fun v hv ↦ ?_⟩
    · have hvD := hTD hv; rw [Set.Finite.mem_toFinset] at hvD; exact hvD.1
    · have hvD := hTD hv; rw [Set.Finite.mem_toFinset] at hvD; exact hvD.2

theorem IsKMetricGenerator.le_minDistinguishingCard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : Set V} (hS : IsKMetricGenerator G k S) [Nontrivial V] :
    k ≤ minDistinguishingCard G := by
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min G
  have h := (isKMetricGenerator_iff_forall_le_ncard.mp hS) hxy
  have hle := Set.ncard_le_ncard (Set.inter_subset_right (s := S))
    (Set.toFinite (distinguishingSet G x y))
  omega

theorem isKMetricGenerator_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (S : Set V) :
    IsKMetricGenerator H k (f '' S) ↔ IsKMetricGenerator G k S := by
  classical
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨T, hTf, hcard, hdist⟩ := h (f.injective.ne hxy)
    refine ⟨T.image f.symm, fun v hv ↦ ?_, ?_, fun v hv ↦ ?_⟩
    · obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u, huS, huw⟩ := hTf hwT
      rwa [← huw, f.symm_apply_apply]
    · rw [Finset.card_image_of_injective T f.symm.injective, hcard]
    · obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hv
      have hd := hdist w hwT
      rw [← f.apply_symm_apply w, f.edist_eq, f.edist_eq] at hd
      exact hd
  · obtain ⟨T, hTS, hcard, hdist⟩ := h (f.symm.injective.ne hxy)
    refine ⟨T.image f, fun w hw ↦ ?_, ?_, fun w hw ↦ ?_⟩
    · obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hw
      exact Set.mem_image_of_mem f (hTS hvT)
    · rw [Finset.card_image_of_injective T f.injective, hcard]
    · obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hw
      rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.edist_eq, f.edist_eq]
      exact hdist v hvT

/-- The *$k$-metric dimension* `kMetricDim G k` ($\dim_k(G)$) of `G`, defined as the minimum
cardinality of a finite $k$-metric generator of `G`. -/
noncomputable def kMetricDim (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsKMetricGenerator G k (S : Set V)}

theorem kMetricDim_def (G : SimpleGraph V) (k : ℕ) :
    kMetricDim G k =
      sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsKMetricGenerator G k (S : Set V)} := rfl

@[simp]
theorem kMetricDim_one_eq (G : SimpleGraph V) : kMetricDim G 1 = G.metricDim := by
  simp [kMetricDim_def, metricDim_def]

@[simp]
theorem kMetricDim_two_eq (G : SimpleGraph V) : kMetricDim G 2 = G.faultTolerantMetricDim := by
  simp [kMetricDim_def, faultTolerantMetricDim_def]

theorem kMetricDim_le_of_isKMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : IsKMetricGenerator G k (S : Set V)) : kMetricDim G k ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

theorem kMetricDim_le_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : IsKMetricGenerator G k S) : kMetricDim G k ≤ S.ncard := by
  have hfin := Set.toFinite S
  have hcoe : ((hfin.toFinset : Finset V) : Set V) = S := hfin.coe_toFinset
  rw [← hcoe, Set.ncard_coe_finset]
  exact kMetricDim_le_of_isKMetricGenerator (hcoe.symm ▸ hS)

theorem exists_finset_card_eq_kMetricDim [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) :
    ∃ S : Finset V, S.card = kMetricDim G k ∧ IsKMetricGenerator G k (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsKMetricGenerator G k (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      simpa using isKMetricGenerator_univ_of_le hk⟩

theorem kMetricDim_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) : kMetricDim G k ≤ Fintype.card V :=
  (kMetricDim_le_of_isKMetricGenerator (S := Finset.univ)
    (by simpa using isKMetricGenerator_univ_of_le hk)).trans_eq Finset.card_univ

theorem kMetricDim_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    kMetricDim G k = kMetricDim H k := by
  classical
  refine congrArg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact (isKMetricGenerator_image_iso f k S).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective, ?_⟩
    rw [Finset.coe_image, ← isKMetricGenerator_image_iso f k]
    have himg : (⇑f '' (⇑f.symm '' (T : Set W))) = (T : Set W) := by
      ext w
      simp [f.apply_symm_apply]
    rwa [himg]

/-- A subset `S : Set V` is a *$k$-metric basis* of `G` if `S` is finite, is a $k$-metric
generator of `G`, and satisfies `S.ncard = kMetricDim G k`. -/
def IsKMetricBasis (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  S.Finite ∧ IsKMetricGenerator G k S ∧ S.ncard = kMetricDim G k

theorem isKMetricBasis_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricBasis G k S ↔ S.Finite ∧ IsKMetricGenerator G k S ∧ S.ncard = kMetricDim G k := Iff.rfl

theorem exists_isKMetricBasis [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) : ∃ S : Set V, IsKMetricBasis G k S := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_kMetricDim hk
  exact ⟨S, S.finite_toSet, hS, by simpa [Set.ncard_coe_finset] using hcard⟩

theorem isKMetricBasis_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ)
    (S : Set V) : IsKMetricBasis H k (f '' S) ↔ IsKMetricBasis G k S := by
  simp only [isKMetricBasis_def, Set.finite_image_iff f.injective.injOn,
    isKMetricGenerator_image_iso f k, Set.ncard_image_of_injective S f.injective,
    kMetricDim_eq_of_iso f k]

/-- A graph `G` is *$k$-metric dimensional* if `k` is the largest integer such that `G` admits a
$k$-metric basis. -/
def IsKMetricDimensional (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsGreatest {r : ℕ | ∃ S : Set V, IsKMetricBasis G r S} k

theorem isKMetricDimensional_def (G : SimpleGraph V) (k : ℕ) :
    IsKMetricDimensional G k ↔ IsGreatest {r : ℕ | ∃ S : Set V, IsKMetricBasis G r S} k :=
  Iff.rfl

theorem isKMetricDimensional_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) : IsKMetricDimensional H k ↔ IsKMetricDimensional G k := by
  simp only [isKMetricDimensional_def]
  have hset : {r : ℕ | ∃ T : Set W, IsKMetricBasis H r T} =
      {r : ℕ | ∃ S : Set V, IsKMetricBasis G r S} := by
    ext r
    refine ⟨fun ⟨T, hT⟩ ↦ ⟨f.symm '' T, (isKMetricBasis_image_iso f.symm r T).mpr hT⟩,
      fun ⟨S, hS⟩ ↦ ⟨f '' S, (isKMetricBasis_image_iso f r S).mpr hS⟩⟩
  rw [hset]

end KMetric

/-! ### 3. Set Distances, $k$-Partition Generators, Bases, Dimension, and Dimensionality -/

section SetDistances

variable {V W : Type*}

/-- Extended distance `setEDist G a S` from a vertex `a` to a vertex subset `S : Set V`. -/
noncomputable def setEDist (G : SimpleGraph V) (a : V) (S : Set V) : ℕ∞ :=
  ⨅ v ∈ S, G.edist a v

theorem setEDist_def (G : SimpleGraph V) (a : V) (S : Set V) :
    setEDist G a S = ⨅ v ∈ S, G.edist a v := rfl

/-- Natural-number distance `setDist G a S` from a vertex `a` to a vertex subset `S : Set V`. -/
noncomputable def setDist (G : SimpleGraph V) (a : V) (S : Set V) : ℕ :=
  (setEDist G a S).toNat

theorem setDist_def (G : SimpleGraph V) (a : V) (S : Set V) :
    setDist G a S = (setEDist G a S).toNat := rfl

@[simp]
theorem setEDist_singleton (G : SimpleGraph V) (a v : V) :
    setEDist G a {v} = G.edist a v := by
  simp [setEDist_def]

@[simp]
theorem setDist_singleton (G : SimpleGraph V) (a v : V) :
    setDist G a {v} = G.dist a v := by
  rw [setDist_def, setEDist_singleton]; rfl

theorem setEDist_le_edist {G : SimpleGraph V} {a v : V} {S : Set V} (hv : v ∈ S) :
    setEDist G a S ≤ G.edist a v :=
  iInf₂_le v hv

theorem setEDist_eq_zero_of_mem {G : SimpleGraph V} {a : V} {S : Set V} (ha : a ∈ S) :
    setEDist G a S = 0 :=
  le_antisymm ((setEDist_le_edist ha).trans_eq (by simp)) bot_le

@[simp]
theorem setEDist_eq_zero_iff {G : SimpleGraph V} {a : V} {S : Set V} :
    setEDist G a S = 0 ↔ a ∈ S := by
  refine ⟨fun h0 ↦ ?_, setEDist_eq_zero_of_mem⟩
  by_contra ha
  have h1 : (1 : ℕ∞) ≤ setEDist G a S := le_iInf₂ fun v hv ↦ by
    exact Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun hav ↦ ha (hav ▸ hv)))
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- On any nonempty vertex subset `S`, `setEDist G a S` is attained by some `v ∈ S`. -/
theorem exists_mem_setEDist_eq {G : SimpleGraph V} (a : V) {S : Set V} (hS : S.Nonempty) :
    ∃ v ∈ S, setEDist G a S = G.edist a v := by
  classical
  by_cases hfin : ∃ n : ℕ, ∃ v ∈ S, G.edist a v = n
  · obtain ⟨v₀, hv₀, hvn₀⟩ := Nat.find_spec hfin
    refine ⟨v₀, hv₀, le_antisymm (setEDist_le_edist hv₀) ?_⟩
    rw [hvn₀]
    refine le_iInf₂ fun v hv ↦ ?_
    cases hd : G.edist a v with
    | top => exact le_top
    | coe m =>
      rw [Nat.cast_le]
      exact Nat.find_min' hfin ⟨v, hv, hd⟩
  · push Not at hfin
    obtain ⟨v₀, hv₀⟩ := hS
    have htop : ∀ v ∈ S, G.edist a v = ⊤ := fun v hv ↦ by
      cases hd : G.edist a v with
      | top => rfl
      | coe m => exact False.elim (hfin m v hv hd)
    refine ⟨v₀, hv₀, le_antisymm (setEDist_le_edist hv₀) ?_⟩
    exact le_iInf₂ fun v hv ↦ by rw [htop v₀ hv₀, htop v hv]

/-- If `S` is nonempty and `G` is connected, `setEDist G a S` is finite and equals `setDist G a S`.
-/
theorem coe_setDist_eq_setEDist_of_connected {G : SimpleGraph V} (hG : G.Connected) (a : V)
    {S : Set V} (hS : S.Nonempty) : (setDist G a S : ℕ∞) = setEDist G a S := by
  obtain ⟨v, _, hv⟩ := exists_mem_setEDist_eq a hS
  rw [setDist_def, hv, ← (hG a v).coe_dist_eq_edist, ENat.toNat_natCast]

theorem exists_mem_setDist_eq {G : SimpleGraph V} (a : V) {S : Set V} (hS : S.Nonempty) :
    ∃ v ∈ S, setDist G a S = G.dist a v := by
  obtain ⟨v, hvS, hv⟩ := exists_mem_setEDist_eq a hS
  exact ⟨v, hvS, by rw [setDist_def, hv]; rfl⟩

theorem setDist_le_dist_of_connected {G : SimpleGraph V} (hG : G.Connected) {a v : V}
    {S : Set V} (hv : v ∈ S) : setDist G a S ≤ G.dist a v := by
  rw [← Nat.cast_le (α := ℕ∞), coe_setDist_eq_setEDist_of_connected hG a ⟨v, hv⟩,
    (hG a v).coe_dist_eq_edist]
  exact setEDist_le_edist hv

theorem le_setDist_iff_of_connected {G : SimpleGraph V} (hG : G.Connected) {a : V} {S : Set V}
    (hS : S.Nonempty) {m : ℕ} : m ≤ setDist G a S ↔ ∀ v ∈ S, m ≤ G.dist a v := by
  constructor
  · intro hm v hv
    exact hm.trans (setDist_le_dist_of_connected hG hv)
  · intro hall
    obtain ⟨v, hvS, hveq⟩ := exists_mem_setDist_eq a hS
    exact hveq ▸ hall v hvS

theorem setDist_eq_zero_iff_of_connected {G : SimpleGraph V} (hG : G.Connected) {a : V}
    {S : Set V} (hS : S.Nonempty) : setDist G a S = 0 ↔ a ∈ S := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, coe_setDist_eq_setEDist_of_connected hG a hS,
    setEDist_eq_zero_iff]

theorem setEDist_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (a : V)
    (S : Set V) : setEDist H (f a) (f '' S) = setEDist G a S := by
  simp only [setEDist_def, iInf_image, f.edist_eq]

theorem setDist_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (a : V)
    (S : Set V) : setDist H (f a) (f '' S) = setDist G a S := by
  simp only [setDist_def, setEDist_image_iso f]

/-- If a nonempty vertex subset `S` distinguishes `x` and `y` via `setEDist`, then some vertex
`z ∈ S` distinguishes `x` and `y`. -/
theorem exists_mem_distinguishingSet_of_setEDist_ne {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) {x y : V} (hne : setEDist G x S ≠ setEDist G y S) :
    ∃ z ∈ S, z ∈ distinguishingSet G x y := by
  obtain ⟨x', hx'S, hx'⟩ := exists_mem_setEDist_eq x hS
  obtain ⟨y', hy'S, hy'⟩ := exists_mem_setEDist_eq y hS
  by_cases hdx : G.edist x' x ≠ G.edist x' y
  · exact ⟨x', hx'S, hdx⟩
  · push Not at hdx
    by_cases hdy : G.edist y' x ≠ G.edist y' y
    · exact ⟨y', hy'S, hdy⟩
    · push Not at hdy
      exfalso
      have h1 : setEDist G y S ≤ setEDist G x S := by
        calc setEDist G y S ≤ G.edist y x' := setEDist_le_edist hx'S
          _ = G.edist x' y := SimpleGraph.edist_comm
          _ = G.edist x' x := hdx.symm
          _ = G.edist x x' := SimpleGraph.edist_comm
          _ = setEDist G x S := hx'.symm
      have h2 : setEDist G x S ≤ setEDist G y S := by
        calc setEDist G x S ≤ G.edist x y' := setEDist_le_edist hy'S
          _ = G.edist y' x := SimpleGraph.edist_comm
          _ = G.edist y' y := hdy
          _ = G.edist y y' := SimpleGraph.edist_comm
          _ = setEDist G y S := hy'.symm
      exact hne (le_antisymm h2 h1)

end SetDistances

section KPartition

variable {V W : Type*}

/-- The partition of `V` into singletons `{{v} : v ∈ V}`. -/
def singletonsPartition (V : Type*) : Set (Set V) :=
  Set.range fun v : V ↦ ({v} : Set V)

theorem mem_singletonsPartition_iff {S : Set V} :
    S ∈ singletonsPartition V ↔ ∃ v : V, S = {v} := by
  simp [singletonsPartition, eq_comm]

theorem isPartition_singletonsPartition (V : Type*) :
    Setoid.IsPartition (singletonsPartition V) := by
  refine ⟨?_, fun a ↦ ⟨{a}, ⟨⟨a, rfl⟩, Set.mem_singleton a⟩, fun S ⟨hS, haS⟩ ↦ ?_⟩⟩
  · rintro ⟨v, hv⟩
    exact Set.singleton_ne_empty v hv
  · obtain ⟨v, rfl⟩ := hS
    rw [Set.mem_singleton_iff.mp haS]

theorem ncard_singletonsPartition [Fintype V] :
    (singletonsPartition V).ncard = Fintype.card V := by
  rw [singletonsPartition, Set.ncard_range_of_injective Set.singleton_injective,
    Nat.card_eq_fintype_card]

theorem isPartition_finite [Finite V] {P : Set (Set V)} (hP : Setoid.IsPartition P) :
    P.Finite := by
  classical
  let pick : P → V := fun S ↦ Classical.choose (Setoid.nonempty_of_mem_partition hP S.2)
  have hpick_mem : ∀ S : P, pick S ∈ S.1 :=
    fun S ↦ Classical.choose_spec (Setoid.nonempty_of_mem_partition hP S.2)
  have hinj : Function.Injective pick := fun S₁ S₂ heq ↦ by
    have h1 := hpick_mem S₁
    have h2 : pick S₁ ∈ S₂.1 := heq ▸ hpick_mem S₂
    exact Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 S₁.2 h1 S₂.2 h2)
  exact Set.finite_coe_iff.mp (Finite.of_injective pick hinj)

theorem isPartition_ncard_le_card [Fintype V] {P : Set (Set V)} (hP : Setoid.IsPartition P) :
    P.ncard ≤ Fintype.card V := by
  classical
  let pick : P → V := fun S ↦ Classical.choose (Setoid.nonempty_of_mem_partition hP S.2)
  have hpick_mem : ∀ S : P, pick S ∈ S.1 :=
    fun S ↦ Classical.choose_spec (Setoid.nonempty_of_mem_partition hP S.2)
  have hinj : Function.Injective pick := fun S₁ S₂ heq ↦
    Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 S₁.2 (hpick_mem S₁) S₂.2 (heq ▸ hpick_mem S₂))
  rw [← Nat.card_coe_set_eq P, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective pick hinj

theorem one_le_ncard_of_isPartition [Nonempty V] [Finite V] {P : Set (Set V)}
    (hP : Setoid.IsPartition P) : 1 ≤ P.ncard := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨S, ⟨hS, -⟩, -⟩ := hP.2 v
  exact (Set.ncard_pos (isPartition_finite hP)).mpr ⟨S, hS⟩

/-- A family `P : Set (Set V)` is a *$k$-partition generator* of `G` if `P` is a partition of `V`
and every pair of distinct vertices `x ≠ y` is distinguished by at least `k` parts `S ∈ P`. -/
def IsKPartitionGenerator (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) : Prop :=
  Setoid.IsPartition P ∧
    ∀ ⦃x y : V⦄, x ≠ y → ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ F.card = k ∧
      ∀ S ∈ F, setEDist G x S ≠ setEDist G y S

theorem isKPartitionGenerator_def (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) :
    IsKPartitionGenerator G k P ↔
      Setoid.IsPartition P ∧
        ∀ ⦃x y : V⦄, x ≠ y → ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ F.card = k ∧
          ∀ S ∈ F, setEDist G x S ≠ setEDist G y S := Iff.rfl

theorem IsKPartitionGenerator.isPartition {G : SimpleGraph V} {k : ℕ} {P : Set (Set V)}
    (hP : IsKPartitionGenerator G k P) : Setoid.IsPartition P := hP.1

@[simp]
theorem isKPartitionGenerator_zero_iff (G : SimpleGraph V) (P : Set (Set V)) :
    IsKPartitionGenerator G 0 P ↔ Setoid.IsPartition P :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ↦ ⟨∅, by simp, rfl, fun _ hS ↦ by simp at hS⟩⟩⟩

/-- Characterization of `IsKPartitionGenerator` using `k ≤ F.card`. -/
theorem isKPartitionGenerator_iff_le (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) :
    IsKPartitionGenerator G k P ↔
      Setoid.IsPartition P ∧
        ∀ ⦃x y : V⦄, x ≠ y → ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ k ≤ F.card ∧
          ∀ S ∈ F, setEDist G x S ≠ setEDist G y S := by
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y hxy ↦ let ⟨F, hFP, hcard, hdist⟩ := h hxy; ⟨F, hFP, hcard.ge, hdist⟩,
    fun h x y hxy ↦ ?_⟩
  obtain ⟨F, hFP, hcard, hdist⟩ := h hxy
  obtain ⟨F', hF'F, hF'card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨F', (Finset.coe_subset.mpr hF'F).trans hFP, hF'card, fun S hS ↦ hdist S (hF'F hS)⟩

/-- On a connected graph, `IsKPartitionGenerator` reduces to checking `setDist`. -/
theorem isKPartitionGenerator_iff_setDist_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (P : Set (Set V)) :
    IsKPartitionGenerator G k P ↔
      Setoid.IsPartition P ∧
        ∀ ⦃x y : V⦄, x ≠ y → ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ F.card = k ∧
          ∀ S ∈ F, setDist G x S ≠ setDist G y S := by
  refine and_congr_right fun hP ↦ forall₃_congr fun x y _ ↦
    exists_congr fun F ↦ and_congr_right fun hFP ↦ and_congr_right fun _ ↦
      forall₂_congr fun S hS ↦ ?_
  have hS_ne := Setoid.nonempty_of_mem_partition hP (hFP hS)
  rw [← coe_setDist_eq_setEDist_of_connected hG x hS_ne,
    ← coe_setDist_eq_setEDist_of_connected hG y hS_ne, Nat.cast_injective.ne_iff]

theorem IsKPartitionGenerator.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {P : Set (Set V)}
    (hk : k₁ ≤ k₂) (hP : IsKPartitionGenerator G k₂ P) : IsKPartitionGenerator G k₁ P := by
  rw [isKPartitionGenerator_iff_le]
  refine ⟨hP.1, fun x y hxy ↦ ?_⟩
  obtain ⟨F, hFP, hcard, hdist⟩ := hP.2 hxy
  exact ⟨F, hFP, hk.trans hcard.ge, hdist⟩

/-- Distinct vertices belonging to different parts `S₁ ≠ S₂` of a partition `P` are always
distinguished by both `S₁` and `S₂`. -/
theorem setEDist_ne_of_mem_part_ne {G : SimpleGraph V} {P : Set (Set V)}
    (hP : Setoid.IsPartition P) {x y : V} {S₁ S₂ : Set V} (hS₁ : S₁ ∈ P) (hS₂ : S₂ ∈ P)
    (hne : S₁ ≠ S₂) (hx : x ∈ S₁) (hy : y ∈ S₂) :
    setEDist G x S₁ ≠ setEDist G y S₁ ∧ setEDist G x S₂ ≠ setEDist G y S₂ := by
  have hdisj := hP.pairwiseDisjoint hS₁ hS₂ hne
  have hy1 : y ∉ S₁ := Set.disjoint_right.mp hdisj hy
  have hx2 : x ∉ S₂ := Set.disjoint_left.mp hdisj hx
  refine ⟨?_, ?_⟩
  · rw [setEDist_eq_zero_of_mem hx]; exact ne_comm.mpr (mt setEDist_eq_zero_iff.mp hy1)
  · rw [setEDist_eq_zero_of_mem hy]; exact mt setEDist_eq_zero_iff.mp hx2

/-- For `k ≤ 2`, a partition `P` is a `k`-partition generator if and only if every pair of
distinct vertices belonging to the same part of `P` is distinguished by at least `k` parts of
`P`. -/
theorem isKPartitionGenerator_iff_same_part_of_le_two (G : SimpleGraph V) {k : ℕ} (hk : k ≤ 2)
    (P : Set (Set V)) :
    IsKPartitionGenerator G k P ↔
      Setoid.IsPartition P ∧
        ∀ ⦃S : Set V⦄, S ∈ P → ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y →
          ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ F.card = k ∧
            ∀ T ∈ F, setEDist G x T ≠ setEDist G y T := by
  classical
  refine ⟨fun ⟨hP, hgen⟩ ↦ ⟨hP, fun _ _ _ _ _ _ hxy ↦ hgen hxy⟩, fun ⟨hP, hsame⟩ ↦ ⟨hP, ?_⟩⟩
  intro x y hxy
  obtain ⟨S₁, ⟨hS₁, hx₁⟩, -⟩ := hP.2 x
  obtain ⟨S₂, ⟨hS₂, hy₂⟩, -⟩ := hP.2 y
  by_cases heq : S₁ = S₂
  · subst heq; exact hsame hS₁ hx₁ hy₂ hxy
  · obtain ⟨hd1, hd2⟩ := setEDist_ne_of_mem_part_ne hP hS₁ hS₂ heq hx₁ hy₂
    have h2 : ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P ∧ 2 ≤ F.card ∧
        ∀ T ∈ F, setEDist G x T ≠ setEDist G y T := by
      refine ⟨{S₁, S₂}, by simp [Set.insert_subset_iff, hS₁, hS₂], ?_, fun T hT ↦ ?_⟩
      · rw [Finset.card_pair heq]
      · rcases Finset.mem_insert.mp hT with rfl | hT2
        · exact hd1
        · rw [Finset.mem_singleton.mp hT2]; exact hd2
    obtain ⟨F, hFP, hcard2, hdist⟩ := h2
    obtain ⟨F', hF'F, hF'card⟩ := Finset.exists_subset_card_eq (hk.trans hcard2)
    exact ⟨F', (Finset.coe_subset.mpr hF'F).trans hFP, hF'card, fun T hT ↦ hdist T (hF'F hT)⟩

/-- General same-part and distinct-part characterization of `IsKPartitionGenerator G k P`. -/
theorem isKPartitionGenerator_iff_part_cases (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) :
    IsKPartitionGenerator G k P ↔
      Setoid.IsPartition P ∧
        (∀ ⦃S : Set V⦄, S ∈ P → ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y →
          ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P \ {S} ∧ F.card = k ∧
            ∀ T ∈ F, setEDist G x T ≠ setEDist G y T) ∧
        (∀ ⦃S₁ S₂ : Set V⦄, S₁ ∈ P → S₂ ∈ P → S₁ ≠ S₂ → ∀ ⦃x y : V⦄, x ∈ S₁ → y ∈ S₂ →
          ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ P \ {S₁, S₂} ∧ F.card = k - 2 ∧
            ∀ T ∈ F, setEDist G x T ≠ setEDist G y T) := by
  classical
  constructor
  · rintro ⟨hP, hgen⟩
    refine ⟨hP, fun S _ x y hx hy hxy ↦ ?_, fun S₁ S₂ hS₁ hS₂ hne x y hx hy ↦ ?_⟩
    · obtain ⟨F, hFP, hcard, hdist⟩ := hgen hxy
      have hnot : S ∉ F := fun hSF ↦ hdist S hSF (by simp [setEDist_eq_zero_of_mem, hx, hy])
      refine ⟨F, fun T hT ↦ ⟨hFP hT, fun hTS ↦ hnot (hTS ▸ hT)⟩, hcard, hdist⟩
    · obtain ⟨F, hFP, hcard, hdist⟩ := hgen (show x ≠ y from fun hxy ↦
        (Set.disjoint_left.mp (hP.pairwiseDisjoint hS₁ hS₂ hne)) hx (hxy ▸ hy))
      let F' := (F.erase S₁).erase S₂
      have hcard' : k - 2 ≤ F'.card := by
        have h1 := Finset.pred_card_le_card_erase (s := F) (a := S₁)
        have h2 := Finset.pred_card_le_card_erase (s := F.erase S₁) (a := S₂)
        dsimp only [F']
        omega
      obtain ⟨F₀, hF₀F', hF₀card⟩ := Finset.exists_subset_card_eq hcard'
      refine ⟨F₀, fun T hT ↦ ?_, hF₀card, fun T hT ↦ hdist T ?_⟩
      · have hmem := hF₀F' hT
        have hT2 : T ≠ S₂ := (Finset.mem_erase.mp hmem).1
        have hT1 : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
        have hTF := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
        exact ⟨hFP hTF, by simp [hT1, hT2]⟩
      · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hF₀F' hT))
  · rintro ⟨hP, hsame, hdiff⟩
    refine ⟨hP, fun x y hxy ↦ ?_⟩
    obtain ⟨S₁, ⟨hS₁, hx₁⟩, -⟩ := hP.2 x
    obtain ⟨S₂, ⟨hS₂, hy₂⟩, -⟩ := hP.2 y
    by_cases heq : S₁ = S₂
    · subst heq
      obtain ⟨F, hFsub, hcard, hdist⟩ := hsame hS₁ hx₁ hy₂ hxy
      exact ⟨F, hFsub.trans Set.sdiff_subset, hcard, hdist⟩
    · obtain ⟨hd1, hd2⟩ := setEDist_ne_of_mem_part_ne hP hS₁ hS₂ heq hx₁ hy₂
      obtain ⟨F, hFsub, hcard, hdist⟩ := hdiff hS₁ hS₂ heq hx₁ hy₂
      have hS₁F : S₁ ∉ F := fun h ↦ (hFsub h).2 (by simp)
      have hS₂F : S₂ ∉ F := fun h ↦ (hFsub h).2 (by simp)
      let Gset : Finset (Set V) := insert S₁ (insert S₂ F)
      have hGcard : k ≤ Gset.card := by
        rw [Finset.card_insert_of_notMem (by simp [heq, hS₁F]),
          Finset.card_insert_of_notMem hS₂F]
        omega
      obtain ⟨F', hF'G, hF'card⟩ := Finset.exists_subset_card_eq hGcard
      refine ⟨F', fun T hT ↦ ?_, hF'card, fun T hT ↦ ?_⟩
      · have hTG := hF'G hT
        simp only [Gset, Finset.mem_insert] at hTG
        rcases hTG with rfl | rfl | hTF
        · exact hS₁
        · exact hS₂
        · exact (hFsub hTF).1
      · have hTG := hF'G hT
        simp only [Gset, Finset.mem_insert] at hTG
        rcases hTG with rfl | rfl | hTF
        · exact hd1
        · exact hd2
        · exact hdist T hTF

/-- For any `k`-partition generator `P` and any part `S ∈ P` distinguishing `x` and `y`, `S`
intersects `distinguishingSet G x y`. -/
theorem distinguishingSet_inter_nonempty_of_setEDist_ne {G : SimpleGraph V} {k : ℕ}
    {P : Set (Set V)} (hP : IsKPartitionGenerator G k P) {S : Set V} (hS : S ∈ P) {x y : V}
    (hne : setEDist G x S ≠ setEDist G y S) : (distinguishingSet G x y ∩ S).Nonempty := by
  obtain ⟨z, hzS, hzD⟩ := exists_mem_distinguishingSet_of_setEDist_ne
    (Setoid.nonempty_of_mem_partition hP.1 hS) hne
  exact ⟨z, hzD, hzS⟩

theorem card_distinguishingParts_ge {G : SimpleGraph V} {k : ℕ} {P : Finset (Set V)}
    (hP : IsKPartitionGenerator G k (P : Set (Set V))) {x y : V} (hxy : x ≠ y) :
    k ≤ (P.filter fun S ↦ setEDist G x S ≠ setEDist G y S).card := by
  classical
  obtain ⟨F, hFP, rfl, hdist⟩ := hP.2 hxy
  refine Finset.card_le_card fun S hS ↦ ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hFP hS), hdist S hS⟩

theorem isKPartitionGenerator_singletonsPartition [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) :
    IsKPartitionGenerator G k (singletonsPartition V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨isPartition_singletonsPartition V, fun x y hxy ↦ ?_⟩
  obtain ⟨T, -, hTcard, hTdist⟩ := isKMetricGenerator_univ_of_le hk hxy
  refine ⟨T.image (fun v ↦ ({v} : Set V)), ?_, ?_, fun S hS ↦ ?_⟩
  · intro S hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    exact mem_singletonsPartition_iff.mpr ⟨v, rfl⟩
  · rw [Finset.card_image_of_injective T Set.singleton_injective, hTcard]
  · obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hS
    simpa [setEDist_singleton, SimpleGraph.edist_comm] using hTdist v hvT

theorem IsKPartitionGenerator.le_minDistinguishingCard [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {k : ℕ} {P : Set (Set V)} (hP : IsKPartitionGenerator G k P) :
    k ≤ minDistinguishingCard G := by
  classical
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min G
  obtain ⟨F, hFP, rfl, hdist⟩ := hP.2 hxy
  have hpick : ∀ S : F, ∃ z : V, z ∈ distinguishingSet G x y ∩ S.1 := fun S ↦
    distinguishingSet_inter_nonempty_of_setEDist_ne hP (hFP S.2) (hdist S.1 S.2)
  choose f hf using hpick
  have hinj : Function.Injective f := fun S₁ S₂ hfeq ↦ by
    have h1 : f S₁ ∈ S₁.1 := (hf S₁).2
    have h2 : f S₁ ∈ S₂.1 := hfeq ▸ (hf S₂).2
    exact Subtype.ext (Setoid.eq_of_mem_eqv_class hP.1.2 (hFP S₁.2) h1 (hFP S₂.2) h2)
  have hsub : Set.range f ⊆ distinguishingSet G x y := by
    rintro z ⟨S, rfl⟩; exact (hf S).1
  have hle : F.card ≤ (distinguishingSet G x y).ncard := by
    have h1 : F.card = (Set.range f).ncard := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [h1]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

theorem isKPartitionGenerator_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (P : Set (Set V)) :
    IsKPartitionGenerator H k ((fun S : Set V ↦ f '' S) '' P) ↔ IsKPartitionGenerator G k P := by
  classical
  have himg_part : Setoid.IsPartition ((fun S : Set V ↦ f '' S) '' P) ↔ Setoid.IsPartition P := by
    constructor
    · rintro ⟨hempty, huniq⟩
      refine ⟨fun h0 ↦ hempty ⟨∅, h0, Set.image_empty f⟩, fun a ↦ ?_⟩
      obtain ⟨T, ⟨hT_mem, haT⟩, hTuniq⟩ := huniq (f a)
      obtain ⟨S, hSP, rfl⟩ := hT_mem
      refine ⟨S, ⟨hSP, (f.injective.mem_set_image.mp haT)⟩, fun S' ⟨hS'P, haS'⟩ ↦ ?_⟩
      have heq := hTuniq (f '' S') ⟨⟨S', hS'P, rfl⟩, Set.mem_image_of_mem f haS'⟩
      exact Set.image_injective.mpr f.injective heq
    · rintro ⟨hempty, huniq⟩
      refine ⟨?_, fun b ↦ ?_⟩
      · rintro ⟨S, hSP, h0⟩
        exact hempty ((Set.image_eq_empty.mp h0) ▸ hSP)
      · obtain ⟨S, ⟨hSP, haS⟩, hSuniq⟩ := huniq (f.symm b)
        refine ⟨f '' S, ⟨⟨S, hSP, rfl⟩, ⟨f.symm b, haS, f.apply_symm_apply b⟩⟩, ?_⟩
        rintro T ⟨⟨S', hS'P, rfl⟩, hbS'⟩
        have haS' : f.symm b ∈ S' := by
          obtain ⟨a', ha'S', ha'b⟩ := hbS'
          rwa [← ha'b, f.symm_apply_apply]
        exact congrArg (Set.image f) (hSuniq S' ⟨hS'P, haS'⟩)
  refine and_congr himg_part ?_
  constructor
  · intro h x y hxy
    obtain ⟨F, hFP, hcard, hdist⟩ := h (f.injective.ne hxy)
    let toV : Set W → Set V := fun S ↦ f.symm '' S
    have htoV_inj : Set.InjOn toV (F : Set (Set W)) := fun _ _ _ _ h ↦
      Set.image_injective.mpr f.symm.injective h
    refine ⟨F.image toV, fun T hT ↦ ?_, ?_, fun T hT ↦ ?_⟩
    · obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
      obtain ⟨T₀, hT₀P, rfl⟩ := hFP hSF
      have himg' : toV (f '' T₀) = T₀ := by
        ext v
        simp [toV, f.symm_apply_apply]
      rwa [himg']
    · rw [Finset.card_image_of_injOn htoV_inj, hcard]
    · obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hT
      have hneq := hdist S hSF
      have himg : f '' toV S = S := by ext w; simp [toV, f.apply_symm_apply]
      have hd := hneq
      rw [← himg, setEDist_image_iso f x, setEDist_image_iso f y] at hd
      exact hd
  · intro h x y hxy
    obtain ⟨F, hFP, hcard, hdist⟩ := h (f.symm.injective.ne hxy)
    have hinj : Function.Injective (fun S : Set V ↦ f '' S) := Set.image_injective.mpr f.injective
    refine ⟨F.image (fun S ↦ f '' S), fun T hT ↦ ?_, ?_, fun T hT ↦ ?_⟩
    · obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
      exact ⟨S, hFP hSF, rfl⟩
    · rw [Finset.card_image_of_injective F hinj, hcard]
    · obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hT
      rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, setEDist_image_iso f,
        setEDist_image_iso f]
      exact hdist S hSF

/-- The *$k$-partition dimension* `kPartitionDim G k` ($\mathrm{pd}_k(G)$) of `G`, defined as the
minimum cardinality of a finite $k$-partition generator of `G`. -/
noncomputable def kPartitionDim (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset (Set V), IsKPartitionGenerator G k (P : Set (Set V)) ∧ P.card = m}

theorem kPartitionDim_def (G : SimpleGraph V) (k : ℕ) :
    kPartitionDim G k =
      sInf {m : ℕ | ∃ P : Finset (Set V),
        IsKPartitionGenerator G k (P : Set (Set V)) ∧ P.card = m} := rfl

theorem kPartitionDim_le_of_isKPartitionGenerator {G : SimpleGraph V} {k : ℕ}
    {P : Finset (Set V)} (hP : IsKPartitionGenerator G k (P : Set (Set V))) :
    kPartitionDim G k ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem kPartitionDim_le_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ}
    {P : Set (Set V)} (hP : IsKPartitionGenerator G k P) :
    kPartitionDim G k ≤ P.ncard := by
  have hfin := isPartition_finite hP.1
  have hcoe : ((hfin.toFinset : Finset (Set V)) : Set (Set V)) = P := hfin.coe_toFinset
  rw [← hcoe, Set.ncard_coe_finset]
  exact kPartitionDim_le_of_isKPartitionGenerator (hcoe.symm ▸ hP)

theorem exists_finset_card_eq_kPartitionDim [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) :
    ∃ P : Finset (Set V), IsKPartitionGenerator G k (P : Set (Set V)) ∧
      P.card = kPartitionDim G k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P₀ : Finset (Set V) := (Set.toFinite (singletonsPartition V)).toFinset
  have hcoe : (P₀ : Set (Set V)) = singletonsPartition V := Set.Finite.coe_toFinset _
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ P : Finset (Set V),
      IsKPartitionGenerator G k (P : Set (Set V)) ∧ P.card = m})
    ⟨P₀.card, P₀, hcoe.symm ▸ isKPartitionGenerator_singletonsPartition hk, rfl⟩

theorem kPartitionDim_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) : kPartitionDim G k ≤ Fintype.card V :=
  (kPartitionDim_le_of_finite (isKPartitionGenerator_singletonsPartition hk)).trans_eq
    ncard_singletonsPartition

theorem kPartitionDim_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : ℕ) : kPartitionDim G k = kPartitionDim H k := by
  classical
  have hinj : Function.Injective (fun S : Set V ↦ f '' S) := Set.image_injective.mpr f.injective
  have hinj' : Function.Injective (fun S : Set W ↦ f.symm '' S) :=
    Set.image_injective.mpr f.symm.injective
  refine congrArg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P.image (fun S ↦ f '' S), ?_, Finset.card_image_of_injective P hinj⟩
    rw [Finset.coe_image]
    exact (isKPartitionGenerator_image_iso f k P).mpr hP
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P.image (fun S ↦ f.symm '' S), ?_, Finset.card_image_of_injective P hinj'⟩
    rw [Finset.coe_image]
    exact (isKPartitionGenerator_image_iso f.symm k P).mpr hP

/-- A partition `P` is a *$k$-partition basis* of `G` if `P` is finite, is a $k$-partition
generator of `G`, and satisfies `P.ncard = kPartitionDim G k`. -/
def IsKPartitionBasis (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) : Prop :=
  P.Finite ∧ IsKPartitionGenerator G k P ∧ P.ncard = kPartitionDim G k

theorem isKPartitionBasis_def (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) :
    IsKPartitionBasis G k P ↔
      P.Finite ∧ IsKPartitionGenerator G k P ∧ P.ncard = kPartitionDim G k := Iff.rfl

theorem exists_isKPartitionBasis [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ minDistinguishingCard G) : ∃ P : Set (Set V), IsKPartitionBasis G k P := by
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim hk
  exact ⟨P, P.finite_toSet, hP, by simpa [Set.ncard_coe_finset] using hcard⟩

theorem isKPartitionBasis_image_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : ℕ) (P : Set (Set V)) :
    IsKPartitionBasis H k ((fun S : Set V ↦ f '' S) '' P) ↔ IsKPartitionBasis G k P := by
  have hinj : Function.Injective (fun S : Set V ↦ f '' S) := Set.image_injective.mpr f.injective
  simp only [isKPartitionBasis_def, Set.finite_image_iff hinj.injOn,
    isKPartitionGenerator_image_iso f k P, Set.ncard_image_of_injective P hinj,
    kPartitionDim_eq_of_iso f k]

/-- A graph `G` is *$k$-partition dimensional* if `k` is the largest integer such that `G` admits
a $k$-partition basis. -/
def IsKPartitionDimensional (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsGreatest {r : ℕ | ∃ P : Set (Set V), IsKPartitionBasis G r P} k

theorem isKPartitionDimensional_def (G : SimpleGraph V) (k : ℕ) :
    IsKPartitionDimensional G k ↔
      IsGreatest {r : ℕ | ∃ P : Set (Set V), IsKPartitionBasis G r P} k := Iff.rfl

theorem isKPartitionDimensional_iff_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    IsKPartitionDimensional H k ↔ IsKPartitionDimensional G k := by
  simp only [isKPartitionDimensional_def]
  have hset : {r : ℕ | ∃ P' : Set (Set W), IsKPartitionBasis H r P'} =
      {r : ℕ | ∃ P : Set (Set V), IsKPartitionBasis G r P} := by
    ext r
    refine ⟨fun ⟨P', hP'⟩ ↦ ⟨(fun S : Set W ↦ f.symm '' S) '' P',
        (isKPartitionBasis_image_iso f.symm r P').mpr hP'⟩,
      fun ⟨P, hP⟩ ↦ ⟨(fun S : Set V ↦ f '' S) '' P,
        (isKPartitionBasis_image_iso f r P).mpr hP⟩⟩
  rw [hset]

end KPartition

end Papers.arxiv_1805_04966
