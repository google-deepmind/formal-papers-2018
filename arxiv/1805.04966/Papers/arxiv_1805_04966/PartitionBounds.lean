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

public import Papers.arxiv_1805_04966.Dimensionality
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# General Bounds and Extremal Characterizations for the $k$-Partition Dimension

This module formalizes the general bounds, relations with the $k$-metric dimension, and extremal
characterizations of Section 4 of `arXiv:1805.04966v2`, together with all six concrete
graph-family examples attaining `kPartitionDim G k = n`.

## Main declarations

* `Papers.arxiv_1805_04966.two_le_kPartitionDim_one`, `le_kPartitionDim_of_le`,
  `kPartitionDim_mono`, `trivialInequality`
* `Papers.arxiv_1805_04966.kPartitionDim_eq_self_iff`
* `Papers.arxiv_1805_04966.kMetricDim_le_card_sub_minDistinguishingCard_add`
* `Papers.arxiv_1805_04966.kPartitionDim_le_kMetricDim_add_one`,
  `kPartitionDim_le_kMetricDim_of_eq`, `kPartitionDim_one_le_kMetricDim_one_add_one`
* `Papers.arxiv_1805_04966.kPartitionDim_le_card_sub_minDistinguishingCard_add_one`,
  `eq_sub_one_or_eq_of_kPartitionDim_eq_card`
* `Papers.arxiv_1805_04966.kPartitionDim_eq_card_of_maxDistinguishingCard_le`,
  `kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two`,
  `kPartitionDim_eq_card_of_min_eq_max`
* `Papers.arxiv_1805_04966.maxDistinguishingCard_eq_two_iff`,
  `kPartitionDim_one_eq_card_iff`, `kPartitionDim_two_eq_card_iff`
* Exact parameter and `kPartitionDim = n` evaluations for `completeGraph (Fin n)`,
  `cycleGraph (2 * k + 1)`, `wheelGraph 5`, `(completeGraph (Fin n)).deleteEdges {s(0, 1)}`,
  `pathGraph n`, and `fanGraph 4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`), Section 4:
* Theorem 14 (`main.tex:285-287`): `two_le_kPartitionDim_one`, `le_kPartitionDim_of_le`,
  `kPartitionDim_mono`, `trivialInequality`.
* Theorem 15 (`main.tex:291-293`): `kPartitionDim_eq_self_iff`.
* Theorem 16 (`main.tex:303-305`): `kPartitionDim_one_le_kMetricDim_one_add_one`.
* Theorem 17 (`main.tex:309-315`): `kPartitionDim_le_kMetricDim_add_one`,
  `kPartitionDim_le_kMetricDim_of_eq`.
* Theorem 18 (`main.tex:322-324`): `kMetricDim_le_card_sub_minDistinguishingCard_add`.
* Proposition 19 (`main.tex:329-333`):
  `kPartitionDim_le_card_sub_minDistinguishingCard_add_one`,
  `eq_sub_one_or_eq_of_kPartitionDim_eq_card`.
* Theorem 20 (`main.tex:337-340`): `kPartitionDim_eq_card_of_maxDistinguishingCard_le`,
  `kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two`.
* Corollary 21 (`main.tex:347-349`): `kPartitionDim_eq_card_of_min_eq_max`.
* Examples (`main.tex:351`) for $K_n$, $C_{2k+1}$, $W_{1,5}$, $K_n - e$, $P_n$, and $F_{1,4}$.
* Proposition 22 (`main.tex:355-357`) and Proposition 23 (`main.tex:359-362`):
  `maxDistinguishingCard_eq_two_iff`, `kPartitionDim_one_eq_card_iff`,
  `kPartitionDim_two_eq_card_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Private Structural Helpers -/

section Helpers

variable {V : Type*}

private lemma nontrivial_of_one_le_minDistinguishingCard {G : SimpleGraph V}
    (h : 1 ≤ minDistinguishingCard G) : Nontrivial V := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hemp : {m : ℕ | ∃ x y : V, x ≠ y ∧ (distinguishingSet G x y).ncard = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x y hxy
    exact (hxy (Subsingleton.elim x y)).elim
  rw [minDistinguishingCard_def, hemp, Nat.sInf_empty] at h
  omega

private lemma eq_singletonsPartition_of_forall_subsingleton {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (hsub : ∀ S ∈ P, ∀ x ∈ S, ∀ y ∈ S, x = y) :
    P = singletonsPartition V := by
  ext S
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition hP hS
    refine mem_singletonsPartition_iff.mpr ⟨v, ?_⟩
    ext w
    exact ⟨fun hw ↦ hsub S hS w hw v hv, fun hw ↦ hw ▸ hv⟩
  · intro hS
    obtain ⟨v, rfl⟩ := mem_singletonsPartition_iff.mp hS
    obtain ⟨S', ⟨hS'P, hvS'⟩, -⟩ := hP.2 v
    have heq : S' = {v} := by
      ext w
      exact ⟨fun hw ↦ hsub S' hS'P w hw v hvS', fun hw ↦ hw ▸ hvS'⟩
    exact heq ▸ hS'P

private lemma exists_split_walk {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) (i : ℕ), i ≤ w.length →
      ∃ (w₁ : G.Walk x (w.getVert i)) (w₂ : G.Walk (w.getVert i) y),
        w₁.length = i ∧ w₂.length = w.length - i
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons hadj w', 0, _ => ⟨.nil, .cons hadj w', rfl, rfl⟩
  | _, _, .cons hadj w', i + 1, hi => by
    obtain ⟨w₁', w₂, hw₁', hw₂⟩ := exists_split_walk w' i (by simp at hi; omega)
    exact ⟨.cons hadj w₁', w₂, by simp [hw₁'], by simp [hw₂]⟩

private lemma exists_walk_getVert_to_getVert {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) {i j : ℕ}, i ≤ j → j ≤ w.length →
      ∃ q : G.Walk (w.getVert i) (w.getVert j), q.length = j - i
  | _, _, .nil, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .nil, _ + 1, _, _, hj => by simp at hj; omega
  | _, _, .nil, 0, _ + 1, _, hj => by simp at hj
  | _, _, .cons _ _, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj w', 0, j + 1, _, hj => by
    obtain ⟨q', hq'⟩ := exists_walk_getVert_to_getVert w' (Nat.zero_le j) (by simp at hj; omega)
    let q := (Walk.cons hadj (q'.copy (Walk.getVert_zero w') rfl)).copy
      (Walk.getVert_zero (Walk.cons hadj w')).symm rfl
    exact ⟨q, by simp [q, hq']⟩
  | _, _, .cons _ w', i + 1, j + 1, hij, hj => by
    obtain ⟨q, hq⟩ :=
      exists_walk_getVert_to_getVert w' (Nat.succ_le_succ_iff.mp hij) (by simp at hj; omega)
    exact ⟨q, by simp [hq]⟩

private lemma dist_getVert_eq_sub_of_length_eq_dist {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (hw : w.length = G.dist x y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    G.dist (w.getVert i) (w.getVert j) = j - i := by
  obtain ⟨w₁, -, hw₁, -⟩ := exists_split_walk w i (hij.trans hj)
  obtain ⟨-, w₃, -, hw₃⟩ := exists_split_walk w j hj
  obtain ⟨w₂, hw₂⟩ := exists_walk_getVert_to_getVert w hij hj
  refine le_antisymm ((dist_le w₂).trans_eq hw₂) ?_
  by_contra! hlt
  obtain ⟨s, hs⟩ := w₂.reachable.exists_walk_length_eq_dist
  have hle := dist_le (w₁.append (s.append w₃))
  simp only [Walk.length_append, hw₁, hw₃, hs] at hle
  omega

private lemma add_one_le_maxDistinguishingCard_of_dist [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {x y : V} (hpos : 1 ≤ G.dist x y) :
    G.dist x y + 1 ≤ maxDistinguishingCard G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x y
  have hwpos : 1 ≤ w.length := hw ▸ hpos
  let f : Fin (w.length + 1) → V := fun k ↦ w.getVert k.val
  have hdist : ∀ i j : ℕ, i ≤ j → j ≤ w.length →
      G.dist (w.getVert i) (w.getVert j) = j - i :=
    fun i j hij hj ↦ dist_getVert_eq_sub_of_length_eq_dist w hw hij hj
  have hinj : Function.Injective f := fun i j heq ↦ by
    rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
    · have hd := hdist i.val j.val hlt.le (by omega)
      change G.dist (f i) (f j) = j.val - i.val at hd
      rw [heq, dist_self] at hd
      omega
    · exact Fin.ext heqv
    · have hd := hdist j.val i.val hgt.le (by omega)
      change G.dist (f j) (f i) = i.val - j.val at hd
      rw [heq, dist_self] at hd
      omega
  have h01 : w.getVert 0 ≠ w.getVert 1 :=
    hinj.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin (w.length + 1)) ≠ ⟨1, by omega⟩)
  have hsub : Set.range f ⊆ distinguishingSet G (w.getVert 0) (w.getVert 1) := by
    rintro z ⟨k, rfl⟩
    rw [mem_distinguishingSet_iff_dist hG]
    by_cases hk0 : k.val = 0
    · have hd0 : G.dist (f k) (w.getVert 0) = 0 := by simp [f, hk0]
      have hd1 : G.dist (f k) (w.getVert 1) = 1 := by
        simpa [f, hk0] using hdist 0 1 (by omega) hwpos
      omega
    · have hd0 : G.dist (f k) (w.getVert 0) = k.val := by
        rw [SimpleGraph.dist_comm]; exact hdist 0 k.val (Nat.zero_le _) (by omega)
      have hd1 : G.dist (f k) (w.getVert 1) = k.val - 1 := by
        rw [SimpleGraph.dist_comm]; exact hdist 1 k.val (by omega) (by omega)
      omega
  have hcard : w.length + 1 ≤ (distinguishingSet G (w.getVert 0) (w.getVert 1)).ncard := by
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hnc
  exact (hw ▸ hcard).trans (ncard_le_maxDistinguishingCard h01)

private lemma ncard_four_eq_of_pairwise {V : Type*} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd]

end Helpers

/-! ### 2. Trivial Bounds, Monotonicity, and Characterization of $\mathrm{pd}_k(G) = k$ -/

section TrivialAndEqSelf

variable {V : Type*}

/-- Every finite nontrivial graph satisfies `2 ≤ kPartitionDim G 1`. -/
theorem two_le_kPartitionDim_one [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ kPartitionDim G 1 := by
  have h1 : 1 ≤ minDistinguishingCard G := (two_le_minDistinguishingCard G).trans' (by decide)
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim h1
  rw [← hcard]
  by_contra! hlt
  have hle1 : P.card ≤ 1 := by omega
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 hxy
  obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp hFcard
  have hTP : T ∈ P := Finset.mem_coe.mp (hFP (Finset.mem_singleton_self T))
  obtain ⟨Sx, ⟨hSxP, hxSx⟩, -⟩ := hP.1.2 x
  obtain ⟨Sy, ⟨hSyP, hySy⟩, -⟩ := hP.1.2 y
  have hxT : x ∈ T := (Finset.card_le_one.mp hle1 _ hSxP _ hTP) ▸ hxSx
  have hyT : y ∈ T := (Finset.card_le_one.mp hle1 _ hSyP _ hTP) ▸ hySy
  exact hFdist T (Finset.mem_singleton_self T)
    (by rw [setEDist_eq_zero_of_mem hxT, setEDist_eq_zero_of_mem hyT])

/-- For `2 ≤ k ≤ minDistinguishingCard G`, every `k`-partition generator uses at least `k` parts.
-/
theorem le_kPartitionDim_of_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk2 : 2 ≤ k) (hk : k ≤ minDistinguishingCard G) : k ≤ kPartitionDim G k := by
  have : Nontrivial V := nontrivial_of_one_le_minDistinguishingCard
    ((by decide : 1 ≤ 2).trans (hk2.trans hk))
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim hk
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hge := card_distinguishingParts_ge hP hxy
  have hle : (P.filter fun S ↦ setEDist G x S ≠ setEDist G y S).card ≤ P.card :=
    Finset.card_filter_le _ _
  omega

/-- The $k$-partition dimension is monotone in `k` up to `minDistinguishingCard G`. -/
theorem kPartitionDim_mono [Finite V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ minDistinguishingCard G) :
    kPartitionDim G k₁ ≤ kPartitionDim G k₂ := by
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim hk2
  exact hcard ▸ kPartitionDim_le_of_isKPartitionGenerator (hP.mono_k h12)

/-- Trivial bounds and monotonicity for `kPartitionDim`: for
`1 < k₁ < k₂ ≤ minDistinguishingCard G`,
`k₁ ≤ kPartitionDim G k₁ ≤ kPartitionDim G k₂ ≤ Fintype.card V` and
`2 ≤ kPartitionDim G 1 ≤ Fintype.card V`. -/
theorem trivialInequality [Fintype V] [Nontrivial V] (G : SimpleGraph V) {k₁ k₂ : ℕ}
    (hk1 : 1 < k₁) (h12 : k₁ < k₂) (hk2 : k₂ ≤ minDistinguishingCard G) :
    (k₁ ≤ kPartitionDim G k₁ ∧ kPartitionDim G k₁ ≤ kPartitionDim G k₂ ∧
        kPartitionDim G k₂ ≤ Fintype.card V) ∧
      (2 ≤ kPartitionDim G 1 ∧ kPartitionDim G 1 ≤ Fintype.card V) := by
  have h1 : 1 ≤ minDistinguishingCard G := (two_le_minDistinguishingCard G).trans' (by decide)
  refine ⟨⟨le_kPartitionDim_of_le hk1 (h12.le.trans hk2), kPartitionDim_mono h12.le hk2,
      kPartitionDim_le_card hk2⟩,
    ⟨two_le_kPartitionDim_one G, kPartitionDim_le_card h1⟩⟩

/-- For a finite nontrivial connected graph `G`, `kPartitionDim G k = k` holds if and only if
`k = 2` and `G` is isomorphic to `completeGraph (Fin 2)`. -/
theorem kPartitionDim_eq_self_iff [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} :
    kPartitionDim G k = k ↔ k = 2 ∧ Nonempty (G ≃g completeGraph (Fin 2)) := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro heq
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hkgt
      · have hk0' : k = 0 := by omega
        subst hk0'
        obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim (G := G) (Nat.zero_le _)
        have hpos : 1 ≤ (P : Set (Set V)).ncard := one_le_ncard_of_isPartition hP.1
        rw [Set.ncard_coe_finset, hcard, heq] at hpos
        omega
      · have h2 := two_le_kPartitionDim_one G
        omega
      · exact hkgt
    have hnonempty :
        {m : ℕ | ∃ P : Finset (Set V),
          IsKPartitionGenerator G k (P : Set (Set V)) ∧ P.card = m}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [kPartitionDim_def, hemp, Nat.sInf_empty] at heq
      omega
    obtain ⟨P, hP, hcard⟩ := Nat.sInf_mem hnonempty
    rw [← kPartitionDim_def] at hcard
    have hk_le_min : k ≤ minDistinguishingCard G := hP.le_minDistinguishingCard
    have hsub : ∀ S ∈ (P : Set (Set V)), ∀ x ∈ S, ∀ y ∈ S, x = y := by
      intro S hSP x hx y hy
      by_contra hxy
      obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 hxy
      have hS_not_mem : S ∉ F := fun hSF ↦
        hFdist S hSF (by rw [setEDist_eq_zero_of_mem hx, setEDist_eq_zero_of_mem hy])
      have hsub_erase : F ⊆ P.erase S := fun T hT ↦
        Finset.mem_erase.mpr ⟨fun hTS ↦ hS_not_mem (hTS ▸ hT), Finset.mem_coe.mp (hFP hT)⟩
      have hle := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem (Finset.mem_coe.mp hSP), hFcard, hcard, heq] at hle
      omega
    have hPeps : (P : Set (Set V)) = singletonsPartition V :=
      eq_singletonsPartition_of_forall_subsingleton hP.1 hsub
    have hk_card : k = Fintype.card V := by
      rw [← heq, ← hcard, ← Set.ncard_coe_finset P, hPeps, ncard_singletonsPartition]
    have hmin_eq : minDistinguishingCard G = Fintype.card V :=
      le_antisymm (minDistinguishingCard_le_card G) (hk_card ▸ hk_le_min)
    have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    obtain ⟨f⟩ := (minDistinguishingCard_eq_card_iff_iso_completeGraph_two hG hcard2).mp hmin_eq
    have hV2 : Fintype.card V = 2 := (Fintype.card_congr f.toEquiv).trans (Fintype.card_fin 2)
    exact ⟨hk_card.trans hV2, ⟨f⟩⟩
  · rintro ⟨rfl, ⟨f⟩⟩
    rw [kPartitionDim_eq_of_iso f 2]
    have h2 : 2 ≤ minDistinguishingCard (completeGraph (Fin 2)) :=
      two_le_minDistinguishingCard (completeGraph (Fin 2))
    exact le_antisymm ((kPartitionDim_le_card h2).trans_eq (Fintype.card_fin 2))
      (le_kPartitionDim_of_le le_rfl h2)

end TrivialAndEqSelf

/-! ### 3. Upper Bounds via $k$-Metric Dimension and $\mathfrak{d}(G)$ -/

section MetricRelations

variable {V : Type*}

/-- Trivial upper bound on the $k$-metric dimension: for `1 ≤ k ≤ minDistinguishingCard G`,
`kMetricDim G k ≤ Fintype.card V - minDistinguishingCard G + k`. -/
theorem kMetricDim_le_card_sub_minDistinguishingCard_add [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ minDistinguishingCard G) :
    kMetricDim G k ≤ Fintype.card V - minDistinguishingCard G + k := by
  classical
  have : Nontrivial V := nontrivial_of_one_le_minDistinguishingCard (hk1.trans hk2)
  have hd_le : minDistinguishingCard G ≤ Fintype.card V := minDistinguishingCard_le_card G
  have hm_le : Fintype.card V - minDistinguishingCard G + k ≤ Fintype.card V := by omega
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (hm_le.trans_eq Finset.card_univ.symm)
  refine (kMetricDim_le_of_isKMetricGenerator (S := S) ?_).trans_eq hScard
  rw [isKMetricGenerator_iff_forall_le_ncard]
  intro x y hxy
  let D : Finset V := (Set.toFinite (distinguishingSet G x y)).toFinset
  have hD_coe : (D : Set V) = distinguishingSet G x y := Set.Finite.coe_toFinset _
  have hD_card : minDistinguishingCard G ≤ D.card := by
    rw [← Set.ncard_coe_finset D, hD_coe]
    exact minDistinguishingCard_le_ncard hxy
  have hSD_eq : (S : Set V) ∩ distinguishingSet G x y = ((S ∩ D : Finset V) : Set V) := by
    rw [Finset.coe_inter, hD_coe]
  rw [hSD_eq, Set.ncard_coe_finset]
  have hinc := Finset.card_inter_add_card_union S D
  have hunion : (S ∪ D).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Relation between $k$-partition dimension and $k$-metric dimension: whenever `1 ≤ k` and either
`k < minDistinguishingCard G` or `kMetricDim G k < Fintype.card V`,
`kPartitionDim G k ≤ kMetricDim G k + 1`. -/
theorem kPartitionDim_le_kMetricDim_add_one [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ minDistinguishingCard G)
    (hlt : k < minDistinguishingCard G ∨ kMetricDim G k < Fintype.card V) :
    kPartitionDim G k ≤ kMetricDim G k + 1 := by
  classical
  have : Nontrivial V := nontrivial_of_one_le_minDistinguishingCard (hk1.trans hk2)
  have hdim_lt : kMetricDim G k < Fintype.card V := by
    rcases hlt with hk_lt | hlt'
    · have hbd := kMetricDim_le_card_sub_minDistinguishingCard_add hk1 hk2
      have hd_le := minDistinguishingCard_le_card G
      omega
    · exact hlt'
  obtain ⟨W, hWcard, hWgen⟩ := exists_finset_card_eq_kMetricDim hk2
  let R : Set V := ((Finset.univ \ W : Finset V) : Set V)
  let P : Finset (Set V) := insert R (W.image fun v ↦ ({v} : Set V))
  have hR_ne : (Finset.univ \ W).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  have hP_part : Setoid.IsPartition (P : Set (Set V)) := by
    refine ⟨?_, fun a ↦ ?_⟩
    · intro h0
      simp only [Finset.mem_coe, P, Finset.mem_insert, Finset.mem_image] at h0
      rcases h0 with hR0 | ⟨v, -, hv0⟩
      · obtain ⟨u, hu⟩ := hR_ne
        exact (hR0 ▸ (Finset.mem_coe.mpr hu) : u ∈ (∅ : Set V))
      · exact Set.singleton_ne_empty v hv0
    · by_cases haW : a ∈ W
      · refine ⟨{a}, ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ haW)), Set.mem_singleton a⟩, fun S ⟨hSP, haS⟩ ↦ ?_⟩
        simp only [Finset.mem_coe, P, Finset.mem_insert, Finset.mem_image] at hSP
        rcases hSP with rfl | ⟨v, -, rfl⟩
        · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, R] at haS
          exact (haS haW).elim
        · rw [Set.mem_singleton_iff.mp haS]
      · refine ⟨R, ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haW⟩)⟩,
          fun S ⟨hSP, haS⟩ ↦ ?_⟩
        simp only [Finset.mem_coe, P, Finset.mem_insert, Finset.mem_image] at hSP
        rcases hSP with rfl | ⟨v, hvW, rfl⟩
        · rfl
        · have hav : a = v := Set.mem_singleton_iff.mp haS
          subst hav
          exact (haW hvW).elim
  have hP_gen : IsKPartitionGenerator G k (P : Set (Set V)) := by
    refine ⟨hP_part, fun x y hxy ↦ ?_⟩
    obtain ⟨T, hTW, hTcard, hTdist⟩ := hWgen hxy
    refine ⟨T.image (fun v ↦ ({v} : Set V)), ?_, ?_, fun S hS ↦ ?_⟩
    · intro S hS
      obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hTW hvT)))
    · rw [Finset.card_image_of_injective T Set.singleton_injective, hTcard]
    · obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hS
      simpa [setEDist_singleton, SimpleGraph.edist_comm] using hTdist v hvT
  have hPcard : P.card ≤ kMetricDim G k + 1 := by
    calc P.card ≤ (W.image fun v ↦ ({v} : Set V)).card + 1 := Finset.card_insert_le _ _
      _ ≤ W.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = kMetricDim G k + 1 := by rw [hWcard]
  exact (kPartitionDim_le_of_isKPartitionGenerator hP_gen).trans hPcard

/-- When `kMetricDim G (minDistinguishingCard G) = Fintype.card V`,
`kPartitionDim G (minDistinguishingCard G) ≤ kMetricDim G (minDistinguishingCard G)`. -/
theorem kPartitionDim_le_kMetricDim_of_eq [Fintype V] {G : SimpleGraph V}
    (heq : kMetricDim G (minDistinguishingCard G) = Fintype.card V) :
    kPartitionDim G (minDistinguishingCard G) ≤ kMetricDim G (minDistinguishingCard G) := by
  rw [heq]
  exact kPartitionDim_le_card le_rfl

/-- Chartrand--Salehi--Zhang bound for `k = 1`: `kPartitionDim G 1 ≤ kMetricDim G 1 + 1`. -/
theorem kPartitionDim_one_le_kMetricDim_one_add_one [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : kPartitionDim G 1 ≤ kMetricDim G 1 + 1 := by
  have : Fintype V := Fintype.ofFinite V
  have h2 := two_le_minDistinguishingCard G
  exact kPartitionDim_le_kMetricDim_add_one le_rfl (by omega) (Or.inl (by omega))

/-- For `1 ≤ k < minDistinguishingCard G`,
`kPartitionDim G k ≤ Fintype.card V - minDistinguishingCard G + k + 1`. -/
theorem kPartitionDim_le_card_sub_minDistinguishingCard_add_one [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < minDistinguishingCard G) :
    kPartitionDim G k ≤ Fintype.card V - minDistinguishingCard G + k + 1 := by
  have h1 := kPartitionDim_le_kMetricDim_add_one hk1 hk_lt.le (Or.inl hk_lt)
  have h2 := kMetricDim_le_card_sub_minDistinguishingCard_add hk1 hk_lt.le
  omega

/-- If `kPartitionDim G k = Fintype.card V` for `1 ≤ k ≤ minDistinguishingCard G`, then either
`k = minDistinguishingCard G - 1` or `k = minDistinguishingCard G`. -/
theorem eq_sub_one_or_eq_of_kPartitionDim_eq_card [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ minDistinguishingCard G)
    (hpd : kPartitionDim G k = Fintype.card V) :
    k = minDistinguishingCard G - 1 ∨ k = minDistinguishingCard G := by
  by_cases hkeq : k = minDistinguishingCard G
  · exact .inr hkeq
  · have hlt : k < minDistinguishingCard G := lt_of_le_of_ne hk2 hkeq
    have hbd := kPartitionDim_le_card_sub_minDistinguishingCard_add_one hk1 hlt
    have hd_le := minDistinguishingCard_le_card G
    rw [hpd] at hbd
    exact .inl (by omega)

end MetricRelations

/-! ### 4. Conditions Guaranteeing $\mathrm{pd}_k(G) = n$ and Extremal Characterizations -/

section ExtremalMax

variable {V : Type*}

/-- If `1 ≤ k ≤ minDistinguishingCard G` and `maxDistinguishingCard G ≤ k + 1`, then
`kPartitionDim G k = Fintype.card V`. -/
theorem kPartitionDim_eq_card_of_maxDistinguishingCard_le [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ minDistinguishingCard G)
    (hmax : maxDistinguishingCard G ≤ k + 1) :
    kPartitionDim G k = Fintype.card V := by
  classical
  have : Nontrivial V := nontrivial_of_one_le_minDistinguishingCard (hk1.trans hk2)
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim hk2
  have hsub : ∀ S ∈ (P : Set (Set V)), ∀ x ∈ S, ∀ y ∈ S, x = y := by
    intro S hSP x hx y hy
    by_contra hxy
    obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 hxy
    have hS_not_mem : S ∉ F := fun hSF ↦
      hFdist S hSF (by rw [setEDist_eq_zero_of_mem hx, setEDist_eq_zero_of_mem hy])
    have hpick : ∀ T : F, ∃ z : V, z ∈ distinguishingSet G x y ∩ T.1 := fun T ↦
      distinguishingSet_inter_nonempty_of_setEDist_ne hP (hFP T.2) (hFdist T.1 T.2)
    let g : Bool ⊕ F → V := fun s ↦
      match s with
      | .inl true => x
      | .inl false => y
      | .inr T => Classical.choose (hpick T)
    have hg_mem : ∀ T : F, g (.inr T) ∈ distinguishingSet G x y ∩ T.1 := fun T ↦
      Classical.choose_spec (hpick T)
    have hinj : Function.Injective g := by
      rintro (b₁ | T₁) (b₂ | T₂) heq
      · cases b₁ <;> cases b₂ <;> simp_all [g]
      · have hmem : g (.inl b₁) ∈ S := by cases b₁ <;> assumption
        have hmemT : g (.inl b₁) ∈ T₂.1 := heq ▸ (hg_mem T₂).2
        have hne : S ≠ T₂.1 := fun h ↦ hS_not_mem (h ▸ T₂.2)
        exact ((Set.disjoint_left.mp (hP.1.pairwiseDisjoint hSP (hFP T₂.2) hne)) hmem hmemT).elim
      · have hmem : g (.inl b₂) ∈ S := by cases b₂ <;> assumption
        have hmemT : g (.inl b₂) ∈ T₁.1 := heq.symm ▸ (hg_mem T₁).2
        have hne : S ≠ T₁.1 := fun h ↦ hS_not_mem (h ▸ T₁.2)
        exact ((Set.disjoint_left.mp (hP.1.pairwiseDisjoint hSP (hFP T₁.2) hne)) hmem hmemT).elim
      · have h1 := (hg_mem T₁).2
        have h2 : g (.inr T₁) ∈ T₂.1 := heq ▸ (hg_mem T₂).2
        exact congrArg Sum.inr
          (Subtype.ext (Setoid.eq_of_mem_eqv_class hP.1.2 (hFP T₁.2) h1 (hFP T₂.2) h2))
    have hrange : Set.range g ⊆ distinguishingSet G x y := by
      rintro z ⟨b | T, rfl⟩
      · cases b
        · exact right_mem_distinguishingSet hxy
        · exact left_mem_distinguishingSet hxy
      · exact (hg_mem T).1
    have hle : Fintype.card (Bool ⊕ F) ≤ (distinguishingSet G x y).ncard := by
      have hnc := Set.ncard_le_ncard hrange (Set.toFinite _)
      rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at hnc
    have hcard_dom : Fintype.card (Bool ⊕ F) = k + 2 := by
      simp [Fintype.card_sum, hFcard, add_comm]
    have hnc_max := ncard_le_maxDistinguishingCard (G := G) hxy
    omega
  have hPeps : (P : Set (Set V)) = singletonsPartition V :=
    eq_singletonsPartition_of_forall_subsingleton hP.1 hsub
  rw [← hcard, ← Set.ncard_coe_finset P, hPeps, ncard_singletonsPartition]

/-- For `k ∈ {1, 2}`, `kPartitionDim G k = Fintype.card V` if and only if
`maxDistinguishingCard G ≤ k + 1`. -/
theorem kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    kPartitionDim G k = Fintype.card V ↔ maxDistinguishingCard G ≤ k + 1 := by
  classical
  constructor
  · intro hpd
    by_contra! hgt
    obtain ⟨x, y, hxy, hmax⟩ := exists_ne_ncard_distinguishingSet_eq_max G
    let P' : Finset (Set V) :=
      insert ({x, y} : Set V) ((Finset.univ \ {x, y}).image fun v ↦ ({v} : Set V))
    have hP'_part : Setoid.IsPartition (P' : Set (Set V)) := by
      refine ⟨?_, fun a ↦ ?_⟩
      · intro h0
        simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_image] at h0
        rcases h0 with h0 | ⟨v, -, hv0⟩
        · exact (h0 ▸ (by simp : x ∈ ({x, y} : Set V)) : x ∈ (∅ : Set V))
        · exact Set.singleton_ne_empty v hv0
      · by_cases hax : a = x ∨ a = y
        · refine ⟨{x, y}, ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by
              rcases hax with rfl | rfl <;> simp⟩, fun S ⟨hSP, haS⟩ ↦ ?_⟩
          simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_image] at hSP
          rcases hSP with rfl | ⟨v, hv, rfl⟩
          · rfl
          · have hav : a = v := Set.mem_singleton_iff.mp haS
            subst hav
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hv
            rcases hax with rfl | rfl
            · exact (hv.1 rfl).elim
            · exact (hv.2 rfl).elim
        · push Not at hax
          have ha_mem : a ∈ Finset.univ \ {x, y} := by simp [hax.1, hax.2]
          refine ⟨{a}, ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ ha_mem)), Set.mem_singleton a⟩, fun S ⟨hSP, haS⟩ ↦ ?_⟩
          simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_image] at hSP
          rcases hSP with rfl | ⟨v, -, rfl⟩
          · simp [hax.1, hax.2] at haS
          · rw [Set.mem_singleton_iff.mp haS]
    have hP'_gen : IsKPartitionGenerator G k (P' : Set (Set V)) := by
      rw [isKPartitionGenerator_iff_same_part_of_le_two G hk2]
      refine ⟨hP'_part, fun S hSP u v hu hv huv ↦ ?_⟩
      simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_image] at hSP
      have hS_pair : S = {x, y} := by
        rcases hSP with rfl | ⟨w, -, rfl⟩
        · rfl
        · exact (huv ((Set.mem_singleton_iff.mp hu).trans
            (Set.mem_singleton_iff.mp hv).symm)).elim
      subst hS_pair
      have huv_eq : distinguishingSet G u v = distinguishingSet G x y := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · rfl
        · exact distinguishingSet_comm G _ _
        · exact (huv rfl).elim
      let D₀ : Finset V := ((Set.toFinite (distinguishingSet G x y)).toFinset.erase x).erase y
      have hD_card_ge : k ≤ D₀.card := by
        have h1 := Finset.pred_card_le_card_erase
          (s := (Set.toFinite (distinguishingSet G x y)).toFinset) (a := x)
        have h2 := Finset.pred_card_le_card_erase
          (s := (Set.toFinite (distinguishingSet G x y)).toFinset.erase x) (a := y)
        have hfull : (Set.toFinite (distinguishingSet G x y)).toFinset.card =
            (distinguishingSet G x y).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        dsimp only [D₀]
        omega
      obtain ⟨T, hTD₀, hTcard⟩ := Finset.exists_subset_card_eq hD_card_ge
      refine ⟨T.image fun z ↦ ({z} : Set V), ?_, ?_, fun A hA ↦ ?_⟩
      · intro A hA
        obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        have hzD₀ := hTD₀ hzT
        have hzy : z ≠ y := (Finset.mem_erase.mp hzD₀).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzD₀).2).1
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (by simp [hzx, hzy])))
      · rw [Finset.card_image_of_injective T Set.singleton_injective, hTcard]
      · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hA
        have hzD : z ∈ (Set.toFinite (distinguishingSet G x y)).toFinset :=
          Finset.erase_subset _ _ (Finset.erase_subset _ _ (hTD₀ hzT))
        rw [Set.Finite.mem_toFinset, ← huv_eq, mem_distinguishingSet_iff] at hzD
        simpa [setEDist_singleton, SimpleGraph.edist_comm] using hzD
    have hP'card : P'.card < Fintype.card V := by
      have hsdiff : (Finset.univ \ {x, y} : Finset V).card = Fintype.card V - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hxy]
      have h2card : 2 ≤ Fintype.card V := Fintype.one_lt_card
      calc P'.card ≤ ((Finset.univ \ {x, y}).image fun v ↦ ({v} : Set V)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ \ {x, y} : Finset V).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = Fintype.card V - 2 + 1 := by rw [hsdiff]
        _ < Fintype.card V := by omega
    have hle := kPartitionDim_le_of_isKPartitionGenerator hP'_gen
    omega
  · intro hmax
    exact kPartitionDim_eq_card_of_maxDistinguishingCard_le hk1
      (hk2.trans (two_le_minDistinguishingCard G)) hmax

/-- If `minDistinguishingCard G = maxDistinguishingCard G`, then
`kPartitionDim G k = Fintype.card V` for
`k ∈ {minDistinguishingCard G - 1, minDistinguishingCard G}`. -/
theorem kPartitionDim_eq_card_of_min_eq_max [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (heq : minDistinguishingCard G = maxDistinguishingCard G) {k : ℕ}
    (hk : k = minDistinguishingCard G - 1 ∨ k = minDistinguishingCard G) :
    kPartitionDim G k = Fintype.card V := by
  have h2 := two_le_minDistinguishingCard G
  refine kPartitionDim_eq_card_of_maxDistinguishingCard_le ?_ ?_ ?_ <;> omega

/-- A finite nontrivial connected graph `G` satisfies `maxDistinguishingCard G = 2` if and only if
`G = ⊤`. -/
theorem maxDistinguishingCard_eq_two_iff [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : maxDistinguishingCard G = 2 ↔ G = ⊤ := by
  constructor
  · intro hmax
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ne_eq, not_false_eq_true, top_adj, iff_true]
      by_contra hnadj
      have h1lt : 1 < G.dist x y := hG.one_lt_dist_of_ne_of_not_adj hxy hnadj
      have h3 := add_one_le_maxDistinguishingCard_of_dist hG (by omega : 1 ≤ G.dist x y)
      omega
  · rintro rfl
    have hpair : ∀ ⦃x y : V⦄, x ≠ y → (distinguishingSet (⊤ : SimpleGraph V) x y).ncard = 2 := by
      intro x y hxy
      have hset : distinguishingSet (⊤ : SimpleGraph V) x y = {x, y} := by
        refine Set.Subset.antisymm (fun z hz ↦ ?_) (pair_subset_distinguishingSet hxy)
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        rw [mem_distinguishingSet_iff, edist_top_of_ne hnot.1, edist_top_of_ne hnot.2] at hz
        exact hz rfl
      rw [hset, Set.ncard_pair hxy]
    obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_max (⊤ : SimpleGraph V)
    rw [← heq, hpair hxy]

/-- A finite nontrivial connected graph `G` satisfies `kPartitionDim G 1 = Fintype.card V` if and
only if `G = ⊤`. -/
theorem kPartitionDim_one_eq_card_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : kPartitionDim G 1 = Fintype.card V ↔ G = ⊤ := by
  rw [kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two G le_rfl (by decide),
    ← maxDistinguishingCard_eq_two_iff hG]
  have h2 :=
    (two_le_minDistinguishingCard G).trans (minDistinguishingCard_le_maxDistinguishingCard G)
  omega

end ExtremalMax

/-! ### 5. Exact Parameter and $\mathrm{pd}_k = n$ Evaluations for Benchmark Graph Families -/

section Examples

private lemma deleteEdges_completeGraph_adj {n : ℕ} {e : Sym2 (Fin n)} {u v : Fin n} :
    ((completeGraph (Fin n)).deleteEdges {e}).Adj u v ↔ u ≠ v ∧ s(u, v) ≠ e := by
  simp [deleteEdges_adj, completeGraph]

private lemma deleteEdges_adj_of_notMem {n : ℕ} {a b u v : Fin n} (huv : u ≠ v) (hua : u ≠ a)
    (hub : u ≠ b) : ((completeGraph (Fin n)).deleteEdges {s(a, b)}).Adj u v := by
  rw [deleteEdges_completeGraph_adj]
  refine ⟨huv, fun heq ↦ ?_⟩
  have hmem : u ∈ s(u, v) := Sym2.mem_mk_left u v
  rw [heq, Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl <;> contradiction

private lemma connected_completeGraph_deleteEdge {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ((completeGraph (Fin n)).deleteEdges {s(a, b)}).Connected := by
  have hlt : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have := Finset.card_le_two (a := a) (b := b)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact Connected.of_isUniversal (v := w) fun v hvw ↦
    deleteEdges_adj_of_notMem hvw hw.1 hw.2

private lemma distinguishingSet_completeGraph_deleteEdge_subset {n : ℕ} (hn : 3 ≤ n)
    {a b x y : Fin n} :
    distinguishingSet ((completeGraph (Fin n)).deleteEdges {s(a, b)}) x y ⊆ {x, y, a, b} := by
  let H := (completeGraph (Fin n)).deleteEdges {s(a, b)}
  have hH : H.Connected := connected_completeGraph_deleteEdge hn a b
  intro z hz
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  have hadjx : H.Adj z x := deleteEdges_adj_of_notMem hnot.1 hnot.2.2.1 hnot.2.2.2
  have hadjy : H.Adj z y := deleteEdges_adj_of_notMem hnot.2.1 hnot.2.2.1 hnot.2.2.2
  rw [mem_distinguishingSet_iff_dist hH, dist_eq_one_iff_adj.mpr hadjx,
    dist_eq_one_iff_adj.mpr hadjy] at hz
  exact hz rfl

/-- Exact minimum distinguishing cardinality for `completeGraph (Fin n)` (`2 ≤ n`). -/
theorem minDistinguishingCard_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    minDistinguishingCard (completeGraph (Fin n)) = 2 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  refine le_antisymm ?_ (two_le_minDistinguishingCard _)
  have hmax : maxDistinguishingCard (completeGraph (Fin n)) = 2 :=
    (maxDistinguishingCard_eq_two_iff connected_top).mpr (completeGraph_eq_top (Fin n))
  exact (minDistinguishingCard_le_maxDistinguishingCard _).trans_eq hmax

/-- Exact maximum distinguishing cardinality for `completeGraph (Fin n)` (`2 ≤ n`). -/
theorem maxDistinguishingCard_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    maxDistinguishingCard (completeGraph (Fin n)) = 2 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (maxDistinguishingCard_eq_two_iff connected_top).mpr (completeGraph_eq_top (Fin n))

/-- For `2 ≤ n`, `kPartitionDim (completeGraph (Fin n)) 1 = n`. -/
theorem kPartitionDim_completeGraph_one {n : ℕ} (hn : 2 ≤ n) :
    kPartitionDim (completeGraph (Fin n)) 1 = n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact ((kPartitionDim_one_eq_card_iff connected_top).mpr (completeGraph_eq_top (Fin n))).trans
    (Fintype.card_fin n)

/-- For `2 ≤ n`, `kPartitionDim (completeGraph (Fin n)) 2 = n`. -/
theorem kPartitionDim_completeGraph_two {n : ℕ} (hn : 2 ≤ n) :
    kPartitionDim (completeGraph (Fin n)) 2 = n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hmin := minDistinguishingCard_completeGraph hn
  have hmax := maxDistinguishingCard_completeGraph hn
  exact (kPartitionDim_eq_card_of_min_eq_max (hmin.trans hmax.symm)
    (.inr hmin.symm)).trans (Fintype.card_fin n)

/-- Exact minimum distinguishing cardinality `2` for
`(completeGraph (Fin n)).deleteEdges {s(0, 1)}` (`3 ≤ n`). -/
theorem minDistinguishingCard_completeGraph_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    minDistinguishingCard
      ((completeGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)}) = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let H := (completeGraph (Fin n)).deleteEdges {s(a, b)}
  have : Nontrivial (Fin n) := ⟨⟨a, b, by simp [a, b, Fin.ext_iff]⟩⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine le_antisymm ?_ (two_le_minDistinguishingCard H)
  have hsub : distinguishingSet H a b ⊆ {a, b} := by
    have h4 := distinguishingSet_completeGraph_deleteEdge_subset hn (a := a) (b := b) (x := a)
      (y := b)
    intro z hz
    have hz4 := h4 hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz4 ⊢
    rcases hz4 with rfl | rfl | rfl | rfl <;> simp
  calc minDistinguishingCard H ≤ (distinguishingSet H a b).ncard :=
        minDistinguishingCard_le_ncard hab
    _ ≤ ({a, b} : Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 2 := Set.ncard_pair hab

/-- Exact maximum distinguishing cardinality `3` for
`(completeGraph (Fin n)).deleteEdges {s(0, 1)}` (`3 ≤ n`). -/
theorem maxDistinguishingCard_completeGraph_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    maxDistinguishingCard
      ((completeGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)}) = 3 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let H := (completeGraph (Fin n)).deleteEdges {s(a, b)}
  have : Nontrivial (Fin n) := ⟨⟨a, b, by simp [a, b, Fin.ext_iff]⟩⟩
  have hH : H.Connected := connected_completeGraph_deleteEdge hn a b
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_max H
    rw [← heq]
    have h4 := distinguishingSet_completeGraph_deleteEdge_subset hn (a := a) (b := b) (x := x)
      (y := y)
    have hle3 : ∀ p : Fin n, ({x, y, a, b} : Set (Fin n)) ⊆ {p, a, b} →
        (distinguishingSet H x y).ncard ≤ 3 := fun p hsub ↦ by
      have hcard3 : ({p, a, b} : Set (Fin n)).ncard ≤ 3 :=
        (Set.ncard_insert_le p {a, b}).trans (Nat.succ_le_succ (Set.ncard_pair hab).le)
      exact (Set.ncard_le_ncard (h4.trans hsub) (Set.toFinite _)).trans hcard3
    by_cases hxa : x = a
    · exact hle3 y fun z hz ↦ by
        simp only [hxa, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
    · by_cases hxb : x = b
      · exact hle3 y fun z hz ↦ by
          simp only [hxb, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      · by_cases hya : y = a
        · exact hle3 x fun z hz ↦ by
            simp only [hya, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
        · by_cases hyb : y = b
          · exact hle3 x fun z hz ↦ by
              simp only [hyb, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
          · have ha_not : a ∉ distinguishingSet H x y := by
              rw [mem_distinguishingSet_iff_dist hH,
                dist_eq_one_iff_adj.mpr (deleteEdges_adj_of_notMem hxa hxa hxb).symm,
                dist_eq_one_iff_adj.mpr (deleteEdges_adj_of_notMem hya hya hyb).symm]
              exact not_not.mpr rfl
            have hb_not : b ∉ distinguishingSet H x y := by
              rw [mem_distinguishingSet_iff_dist hH,
                dist_eq_one_iff_adj.mpr (deleteEdges_adj_of_notMem hxb hxa hxb).symm,
                dist_eq_one_iff_adj.mpr (deleteEdges_adj_of_notMem hyb hya hyb).symm]
              exact not_not.mpr rfl
            have hsub2 : distinguishingSet H x y ⊆ {x, y} := fun z hz ↦ by
              have hz4 := h4 hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz4 ⊢
              rcases hz4 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (ha_not hz).elim
              · exact (hb_not hz).elim
            exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans
              (by rw [Set.ncard_pair hxy]; decide)
  · have hba : b ∈ distinguishingSet H a c := by
      rw [mem_distinguishingSet_iff_dist hH]
      have hdbc : H.Adj b c := (deleteEdges_adj_of_notMem hbc.symm hac.symm hbc.symm).symm
      have hnadj_ba : ¬ H.Adj b a := by
        rw [deleteEdges_completeGraph_adj]
        intro ⟨_, hne⟩
        exact hne Sym2.eq_swap
      have hpos : 0 < H.dist b a := hH.pos_dist_of_ne hab.symm
      have hne1 : H.dist b a ≠ 1 := fun h ↦ hnadj_ba (dist_eq_one_iff_adj.mp h)
      have hdbc1 : H.dist b c = 1 := dist_eq_one_iff_adj.mpr hdbc
      omega
    have hsub : ({a, c, b} : Set (Fin n)) ⊆ distinguishingSet H a c := by
      rintro z (rfl | rfl | rfl)
      · exact left_mem_distinguishingSet hac
      · exact right_mem_distinguishingSet hac
      · exact hba
    have hcard3 : ({a, c, b} : Set (Fin n)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hac, hab]), Set.ncard_pair hbc.symm]
    exact hcard3 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_le_maxDistinguishingCard hac)

/-- For `3 ≤ n`, `kPartitionDim ((completeGraph (Fin n)).deleteEdges {s(0, 1)}) 2 = n`. -/
theorem kPartitionDim_completeGraph_deleteEdge_two {n : ℕ} (hn : 3 ≤ n) :
    kPartitionDim
      ((completeGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)}) 2 = n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hmin := minDistinguishingCard_completeGraph_deleteEdge hn
  have hmax := maxDistinguishingCard_completeGraph_deleteEdge hn
  exact (kPartitionDim_eq_card_of_maxDistinguishingCard_le (by decide) (by omega)
    (by omega)).trans (Fintype.card_fin n)

end Examples

/-! ### 6. Proposition 23: Characterization of $\mathrm{pd}_2(G) = n$ -/

section Prop23

variable {V : Type*}

private lemma dist_eq_two_of_ne_of_not_adj {G : SimpleGraph V} (hG : G.Connected)
    (hdiam2 : ∀ u v : V, G.dist u v ≤ 2) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.dist u v = 2 := by
  have h1 := hG.one_lt_dist_of_ne_of_not_adj huv hnadj
  have h2 := hdiam2 u v
  omega

/-- Characterization of graphs with `kPartitionDim G 2 = Fintype.card V`: a finite connected graph
of order `n ≥ 2` satisfies `kPartitionDim G 2 = n` if and only if `G = ⊤` or `G` is isomorphic to
`K_n - e`. -/
theorem kPartitionDim_two_eq_card_iff [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    kPartitionDim G 2 = Fintype.card V ↔
      G = ⊤ ∨
        Nonempty (G ≃g (completeGraph (Fin (Fintype.card V))).deleteEdges
          {s(⟨0, by omega⟩, ⟨1, by omega⟩)}) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hpd
    by_cases htop : G = ⊤
    · exact .inl htop
    · refine .inr ?_
      have hmax : maxDistinguishingCard G ≤ 3 :=
        (kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two G (by decide) le_rfl).mp hpd
      have hdiam2 : ∀ u v : V, G.dist u v ≤ 2 := fun u v ↦ by
        by_contra! h3
        have h4 := add_one_le_maxDistinguishingCard_of_dist hG (by omega : 1 ≤ G.dist u v)
        omega
      have hex_nonadj : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra hall
        push Not at hall
        apply htop
        ext u v
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, hall u v huv]
      obtain ⟨x, y, hxy, hnadj_xy⟩ := hex_nonadj
      have hdist_xy : G.dist x y = 2 := dist_eq_two_of_ne_of_not_adj hG hdiam2 hxy hnadj_xy
      have huniq_pair : ∀ u v : V, u ≠ v → ¬ G.Adj u v → s(u, v) = s(x, y) := by
        have hno_share : ∀ {a b c : V}, a ≠ b → ¬ G.Adj a b → a ≠ c → ¬ G.Adj a c → b = c := by
          intro a b c hab hnadj_ab hac hnadj_ac
          by_contra hbc
          have hd_ab := dist_eq_two_of_ne_of_not_adj hG hdiam2 hab hnadj_ab
          have hd_ac := dist_eq_two_of_ne_of_not_adj hG hdiam2 hac hnadj_ac
          have hed_ab : G.edist a b = 2 := by rw [← (hG a b).coe_dist_eq_edist, hd_ab]; rfl
          have hed_ac : G.edist a c = 2 := by rw [← (hG a c).coe_dist_eq_edist, hd_ac]; rfl
          obtain ⟨z, hz⟩ := (edist_eq_two_iff.mp hed_ab).2.2
          rw [mem_commonNeighbors] at hz
          have hza : z ≠ a := hz.1.ne.symm
          have hzb : z ≠ b := hz.2.ne.symm
          have hzc : z ≠ c := fun h ↦ hnadj_ac (h ▸ hz.1)
          have h_not_zc : ¬ G.Adj z c := fun hzc_adj ↦ by
            have hsub : ({a, z, b, c} : Set V) ⊆ distinguishingSet G a z := by
              rintro w (hw | hw | hw | hw)
              · rw [hw]; exact left_mem_distinguishingSet hza.symm
              · rw [hw]; exact right_mem_distinguishingSet hza.symm
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  SimpleGraph.dist_comm (u := b) (v := a), hd_ab,
                  dist_eq_one_iff_adj.mpr hz.2]; decide
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  SimpleGraph.dist_comm (u := c) (v := a), hd_ac,
                  dist_eq_one_iff_adj.mpr hzc_adj.symm]; decide
            have h4 := ncard_four_eq_of_pairwise hza.symm hab hac hzb hzc hbc
            have hle := h4 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (ncard_le_maxDistinguishingCard hza.symm)
            omega
          obtain ⟨z', hz'⟩ := (edist_eq_two_iff.mp hed_ac).2.2
          rw [mem_commonNeighbors] at hz'
          have hz'a : z' ≠ a := hz'.1.ne.symm
          have hz'c : z' ≠ c := hz'.2.ne.symm
          have hz'b : z' ≠ b := fun h ↦ hnadj_ab (h ▸ hz'.1)
          have h_not_z'b : ¬ G.Adj z' b := fun hz'b_adj ↦ by
            have hsub : ({a, z', c, b} : Set V) ⊆ distinguishingSet G a z' := by
              rintro w (hw | hw | hw | hw)
              · rw [hw]; exact left_mem_distinguishingSet hz'a.symm
              · rw [hw]; exact right_mem_distinguishingSet hz'a.symm
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  SimpleGraph.dist_comm (u := c) (v := a), hd_ac,
                  dist_eq_one_iff_adj.mpr hz'.2]; decide
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  SimpleGraph.dist_comm (u := b) (v := a), hd_ab,
                  dist_eq_one_iff_adj.mpr hz'b_adj.symm]; decide
            have h4 := ncard_four_eq_of_pairwise hz'a.symm hac hab hz'c hz'b (Ne.symm hbc)
            have hle := h4 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (ncard_le_maxDistinguishingCard hz'a.symm)
            omega
          have hzz' : z ≠ z' := fun h ↦ h_not_z'b (h ▸ hz.2.symm)
          have h_not_bc : ¬ G.Adj b c := fun hbc_adj ↦ by
            have hdzc := dist_eq_two_of_ne_of_not_adj hG hdiam2 hzc h_not_zc
            have hsub : ({a, z, b, c} : Set V) ⊆ distinguishingSet G z b := by
              rintro w (hw | hw | hw | hw)
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  dist_eq_one_iff_adj.mpr hz.1, hd_ab]; decide
              · rw [hw]; exact left_mem_distinguishingSet hzb
              · rw [hw]; exact right_mem_distinguishingSet hzb
              · rw [hw, mem_distinguishingSet_iff_dist hG,
                  SimpleGraph.dist_comm (u := c) (v := z), hdzc,
                  dist_eq_one_iff_adj.mpr hbc_adj.symm]; decide
            have h4 := ncard_four_eq_of_pairwise hza.symm hab hac hzb hzc hbc
            have hle := h4 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (ncard_le_maxDistinguishingCard hzb)
            omega
          have hdzc := dist_eq_two_of_ne_of_not_adj hG hdiam2 hzc h_not_zc
          have hdz'b := dist_eq_two_of_ne_of_not_adj hG hdiam2 hz'b h_not_z'b
          have hsub : ({b, c, z, z'} : Set V) ⊆ distinguishingSet G b c := by
            rintro w (hw | hw | hw | hw)
            · rw [hw]; exact left_mem_distinguishingSet hbc
            · rw [hw]; exact right_mem_distinguishingSet hbc
            · rw [hw, mem_distinguishingSet_iff_dist hG, dist_eq_one_iff_adj.mpr hz.2.symm, hdzc]
              decide
            · rw [hw, mem_distinguishingSet_iff_dist hG, hdz'b, dist_eq_one_iff_adj.mpr hz'.2.symm]
              decide
          have h4 := ncard_four_eq_of_pairwise hbc hzb.symm hz'b.symm hzc.symm hz'c.symm hzz'
          have hle := h4 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (ncard_le_maxDistinguishingCard hbc)
          omega
        intro u v huv hnadj_uv
        by_cases hux : u = x
        · subst hux; rw [hno_share hxy hnadj_xy huv hnadj_uv]
        · by_cases huy : u = y
          · subst huy
            rw [← hno_share hxy.symm (fun h ↦ hnadj_xy h.symm) huv hnadj_uv, Sym2.eq_swap]
          · by_cases hvx : v = x
            · subst hvx
              rw [← hno_share hxy hnadj_xy huv.symm (fun h ↦ hnadj_uv h.symm), Sym2.eq_swap]
            · by_cases hvy : v = y
              · subst hvy
                rw [hno_share hxy.symm (fun h ↦ hnadj_xy h.symm) huv.symm
                  (fun h ↦ hnadj_uv h.symm)]
              · exfalso
                have hadj_xv : G.Adj x v := by
                  by_contra hn
                  exact hvy (hno_share hxy hnadj_xy (Ne.symm hvx) hn).symm
                have hadj_yu : G.Adj y u := by
                  by_contra hn
                  exact hux (hno_share hxy.symm (fun h ↦ hnadj_xy h.symm) (Ne.symm huy) hn).symm
                have hduv := dist_eq_two_of_ne_of_not_adj hG hdiam2 huv hnadj_uv
                have hsub : ({x, u, y, v} : Set V) ⊆ distinguishingSet G x u := by
                  rintro w (hw | hw | hw | hw)
                  · rw [hw]; exact left_mem_distinguishingSet (Ne.symm hux)
                  · rw [hw]; exact right_mem_distinguishingSet (Ne.symm hux)
                  · rw [hw, mem_distinguishingSet_iff_dist hG,
                      SimpleGraph.dist_comm (u := y) (v := x), hdist_xy,
                      dist_eq_one_iff_adj.mpr hadj_yu]; decide
                  · rw [hw, mem_distinguishingSet_iff_dist hG,
                      SimpleGraph.dist_comm (u := v) (v := x), dist_eq_one_iff_adj.mpr hadj_xv,
                      SimpleGraph.dist_comm (u := v) (v := u), hduv]; decide
                have h4 := ncard_four_eq_of_pairwise (Ne.symm hux) hxy (Ne.symm hvx) huy huv
                  (Ne.symm hvy)
                have hle := h4 ▸ (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
                  (ncard_le_maxDistinguishingCard (Ne.symm hux))
                omega
      let n := Fintype.card V
      let a0 : Fin n := ⟨0, by omega⟩
      let a1 : Fin n := ⟨1, by omega⟩
      let e₀ := Fintype.equivFin V
      let e₁ := e₀.trans (Equiv.swap (e₀ x) a0)
      let e := e₁.trans (Equiv.swap (e₁ y) a1)
      have hex0 : e x = a0 := by
        have he1x : e₁ x = a0 := by simp [e₁]
        have he1y : e₁ y ≠ a0 := fun h ↦ hxy (e₁.injective (he1x.trans h.symm))
        have h01 : a1 ≠ a0 := by simp [a0, a1, Fin.ext_iff]
        dsimp [e]
        rw [he1x, Equiv.swap_apply_of_ne_of_ne he1y.symm h01.symm]
      have hey1 : e y = a1 := by simp [e]
      refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
      rw [deleteEdges_completeGraph_adj]
      constructor
      · rintro ⟨hne, hne_edge⟩
        have huv : u ≠ v := e.injective.ne_iff.mp hne
        by_contra hnadj
        apply hne_edge
        change s(e u, e v) = s(a0, a1)
        rw [← hex0, ← hey1]
        exact congrArg (Sym2.map e) (huniq_pair u v huv hnadj)
      · intro hadj
        refine ⟨e.injective.ne hadj.ne, fun heq ↦ ?_⟩
        have heq' : s(e u, e v) = s(e x, e y) := by
          rw [hex0, hey1]
          exact heq
        have hmem : s(u, v) = s(x, y) := by
          simpa [Sym2.map_map] using congrArg (Sym2.map e.symm) heq'
        rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj_xy hadj
        · exact hnadj_xy hadj.symm
  · rintro (rfl | hf)
    · have hmax : maxDistinguishingCard (⊤ : SimpleGraph V) = 2 :=
        (maxDistinguishingCard_eq_two_iff connected_top).mpr rfl
      exact (kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two ⊤ (by decide) le_rfl).mpr
        (by omega)
    · obtain ⟨f⟩ := hf
      have hn3 : 3 ≤ Fintype.card V := by
        by_contra! hlt
        have hc2 : Fintype.card V = 2 := by omega
        let a0 : Fin (Fintype.card V) := ⟨0, by omega⟩
        let a1 : Fin (Fintype.card V) := ⟨1, by omega⟩
        have hconn := f.connected_iff.mp hG
        obtain ⟨w⟩ := hconn a0 a1
        have hwpos : 0 < w.length := by
          by_contra! h0
          have hlen0 : w.length = 0 := by omega
          have haeq := Walk.eq_of_length_eq_zero hlen0
          exact absurd (congrArg Fin.val haeq) (by simp [a0, a1])
        have hadj := w.adj_getVert_succ hwpos
        rw [Walk.getVert_zero, deleteEdges_completeGraph_adj] at hadj
        have hz : (w.getVert 1).val = 0 ∨ (w.getVert 1).val = 1 := by omega
        rcases hz with hz0 | hz1
        · exact hadj.1 (Fin.ext hz0).symm
        · have hza1 : w.getVert 1 = a1 := Fin.ext hz1
          rw [hza1] at hadj
          exact hadj.2 rfl
      rw [kPartitionDim_eq_of_iso f 2]
      exact kPartitionDim_completeGraph_deleteEdge_two hn3

end Prop23

/-! ### 7. Remaining Examples: $C_{2k+1}$, $W_{1,5}$, $P_n$, and $F_{1,4}$ -/

section MoreExamples

/-- For `1 ≤ k`, `kPartitionDim (cycleGraph (2 * k + 1)) (2 * k - 1) = 2 * k + 1`. -/
theorem kPartitionDim_cycleGraph_odd_sub_one {k : ℕ} (hk : 1 ≤ k) :
    kPartitionDim (cycleGraph (2 * k + 1)) (2 * k - 1) = 2 * k + 1 := by
  have : Nontrivial (Fin (2 * k + 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
  have hmin := minDistinguishingCard_cycleGraph_of_odd (by omega) hodd
  have hmax := maxDistinguishingCard_cycleGraph_of_odd (by omega) hodd
  exact (kPartitionDim_eq_card_of_min_eq_max (hmin.trans hmax.symm)
    (.inl (by omega))).trans (Fintype.card_fin (2 * k + 1))

/-- For `1 ≤ k`, `kPartitionDim (cycleGraph (2 * k + 1)) (2 * k) = 2 * k + 1`. -/
theorem kPartitionDim_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    kPartitionDim (cycleGraph (2 * k + 1)) (2 * k) = 2 * k + 1 := by
  have : Nontrivial (Fin (2 * k + 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
  have hmin := minDistinguishingCard_cycleGraph_of_odd (by omega) hodd
  have hmax := maxDistinguishingCard_cycleGraph_of_odd (by omega) hodd
  exact (kPartitionDim_eq_card_of_min_eq_max (hmin.trans hmax.symm)
    (.inr hmin.symm)).trans (Fintype.card_fin (2 * k + 1))

private def wheel5Equiv : Option (Fin 5) ≃ Fin 6 where
  toFun
    | none => 0
    | some i => i.succ
  invFun i := if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
  left_inv := by
    rintro (_ | i)
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def wheel5Fin6 : SimpleGraph (Fin 6) :=
  (wheelGraph 5).comap wheel5Equiv.symm

private instance : DecidableRel wheel5Fin6.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable ((wheelGraph 5).Adj (wheel5Equiv.symm u) (wheel5Equiv.symm v)))

private def wheel5Iso : wheelGraph 5 ≃g wheel5Fin6 where
  toEquiv := wheel5Equiv
  map_rel_iff' := by simp [wheel5Fin6]

private def wheel5AdjList : AdjListGraph 6 where
  adj
    | 0 => [1, 2, 3, 4, 5]
    | 1 => [0, 2, 5]
    | 2 => [0, 1, 3]
    | 3 => [0, 2, 4]
    | 4 => [0, 3, 5]
    | 5 => [0, 1, 4]

private lemma wheel5AdjList_represents : wheel5AdjList.Represents wheel5Fin6 := by
  rw [AdjListGraph.represents_iff]
  decide

private lemma wheel5Fin6_connected : wheel5Fin6.Connected :=
  wheel5Iso.connected_iff.mp (connected_wheelGraph 5)

/-- Exact minimum distinguishing cardinality `4` for `wheelGraph 5`. -/
theorem minDistinguishingCard_wheelGraph_five :
    minDistinguishingCard (wheelGraph 5) = 4 := by
  rw [minDistinguishingCard_eq_of_iso wheel5Iso,
    ← computableMinDistinguishingCard_eq (by decide : 2 ≤ 6) wheel5AdjList_represents
      wheel5Fin6_connected]
  decide

/-- Exact maximum distinguishing cardinality `4` for `wheelGraph 5`. -/
theorem maxDistinguishingCard_wheelGraph_five :
    maxDistinguishingCard (wheelGraph 5) = 4 := by
  rw [maxDistinguishingCard_eq_of_iso wheel5Iso,
    ← computableMaxDistinguishingCard_eq (by decide : 2 ≤ 6) wheel5AdjList_represents
      wheel5Fin6_connected]
  decide

/-- `kPartitionDim (wheelGraph 5) 3 = 6`. -/
theorem kPartitionDim_wheelGraph_five_three : kPartitionDim (wheelGraph 5) 3 = 6 := by
  have heq := minDistinguishingCard_wheelGraph_five.trans maxDistinguishingCard_wheelGraph_five.symm
  have hcard : Fintype.card (Option (Fin 5)) = 6 := by simp
  exact (kPartitionDim_eq_card_of_min_eq_max heq
    (.inl (by rw [minDistinguishingCard_wheelGraph_five]))).trans hcard

/-- `kPartitionDim (wheelGraph 5) 4 = 6`. -/
theorem kPartitionDim_wheelGraph_five_four : kPartitionDim (wheelGraph 5) 4 = 6 := by
  have heq := minDistinguishingCard_wheelGraph_five.trans maxDistinguishingCard_wheelGraph_five.symm
  have hcard : Fintype.card (Option (Fin 5)) = 6 := by simp
  exact (kPartitionDim_eq_card_of_min_eq_max heq
    (.inr minDistinguishingCard_wheelGraph_five.symm)).trans hcard

/-- For `3 ≤ n`, `kPartitionDim (pathGraph n) (n - 1) = n`. -/
theorem kPartitionDim_pathGraph_sub_one {n : ℕ} (hn : 3 ≤ n) :
    kPartitionDim (pathGraph n) (n - 1) = n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hmin := minDistinguishingCard_pathGraph hn
  have hmax := maxDistinguishingCard_pathGraph hn
  exact (kPartitionDim_eq_card_of_maxDistinguishingCard_le (by omega) (by omega)
    (by omega)).trans (Fintype.card_fin n)

private def fan4Equiv : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun
    | .inl _ => 0
    | .inr i => i.succ
  invFun i := if h : i.val = 0 then .inl 0 else .inr ⟨i.val - 1, by omega⟩
  left_inv := by
    rintro (a | i)
    · obtain rfl := Subsingleton.elim a 0; rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def fan4Fin5 : SimpleGraph (Fin 5) :=
  (fanGraph 4).comap fan4Equiv.symm

private instance : DecidableRel fan4Fin5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((fanGraph 4).Adj (fan4Equiv.symm u) (fan4Equiv.symm v)))

private def fan4Iso : fanGraph 4 ≃g fan4Fin5 where
  toEquiv := fan4Equiv
  map_rel_iff' := by simp [fan4Fin5]

private def fan4AdjList : AdjListGraph 5 where
  adj
    | 0 => [1, 2, 3, 4]
    | 1 => [0, 2]
    | 2 => [0, 1, 3]
    | 3 => [0, 2, 4]
    | 4 => [0, 3]

private lemma fan4AdjList_represents : fan4AdjList.Represents fan4Fin5 := by
  rw [AdjListGraph.represents_iff]
  decide

private lemma fan4Fin5_connected : fan4Fin5.Connected :=
  fan4Iso.connected_iff.mp (connected_fanGraph 4)

/-- Exact minimum distinguishing cardinality `3` for `fanGraph 4`. -/
theorem minDistinguishingCard_fanGraph_four :
    minDistinguishingCard (fanGraph 4) = 3 := by
  rw [minDistinguishingCard_eq_of_iso fan4Iso,
    ← computableMinDistinguishingCard_eq (by decide : 2 ≤ 5) fan4AdjList_represents
      fan4Fin5_connected]
  decide

/-- Exact maximum distinguishing cardinality `4` for `fanGraph 4`. -/
theorem maxDistinguishingCard_fanGraph_four :
    maxDistinguishingCard (fanGraph 4) = 4 := by
  rw [maxDistinguishingCard_eq_of_iso fan4Iso,
    ← computableMaxDistinguishingCard_eq (by decide : 2 ≤ 5) fan4AdjList_represents
      fan4Fin5_connected]
  decide

/-- `kPartitionDim (fanGraph 4) 3 = 5`. -/
theorem kPartitionDim_fanGraph_four_three : kPartitionDim (fanGraph 4) 3 = 5 := by
  have hmin := minDistinguishingCard_fanGraph_four
  have hmax := maxDistinguishingCard_fanGraph_four
  have hcard : Fintype.card (Fin 1 ⊕ Fin 4) = 5 := by simp
  exact (kPartitionDim_eq_card_of_maxDistinguishingCard_le (by decide) (by omega)
    (by omega)).trans hcard

end MoreExamples

end Papers.arxiv_1805_04966
