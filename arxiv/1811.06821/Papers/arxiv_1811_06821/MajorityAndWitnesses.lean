module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, "Tangles are Decided by Weighted
Vertex Sets", arXiv:1811.06821 (v4), https://arxiv.org/abs/1811.06821 (Advances in Combinatorics
2020:9, DOI: 10.19086/aic.13691). Original paper copyright (c) 2018-2020 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SetFamily.SetSeparation.Profile

/-!
# Majority-Vote Equivalences and Non-Degenerate Graph and Hypergraph Tangle Witnesses

Under standard Lean axioms, this module formalizes the Introduction results of Christian Elbracht,
Jay Lilian Kneip, and Maximilian Teegen, *"Tangles are Decided by Weighted Vertex Sets"*,
`arXiv:1811.06821v4` (*Advances in Combinatorics* 2020:9, `weighted-deciders-journal.tex`),
relating Diestel's majority-vote tangle deciders (Problem 1) to `{0, 1}`-valued vertex weight
deciders, proves unconditional solvability of Diestel's question for `k`-vertex-connected finite
graphs and for tangles of order `k ≤ 1`, and constructs non-degenerate intended-domain graph and
`3`-uniform hypergraph tangle witnesses for Theorem 2, Lemma 3, and Theorem 5.

## Main declarations

* `Papers.arxiv_1811_06821.exists_decidesByMajority_iff_exists_zero_one_weight`: equivalence
  between majority-vote decider subsets `X ⊆ V` and `{0, 1}`-valued vertex weight functions
  (Introduction, following Problem 1).
* `Papers.arxiv_1811_06821.decidesByMajority_univ_of_isVertexConnected`,
  `Papers.arxiv_1811_06821.exists_decidesByMajority_of_le_one`: unconditional majority-vote
  solvability for `k`-vertex-connected finite graphs and tangles of order `k ≤ 1`.
* `Papers.arxiv_1811_06821.pendantCoreGraph`, `Papers.arxiv_1811_06821.pendantCoreTangle`,
  `Papers.arxiv_1811_06821.pendantMaxSep₁`, `Papers.arxiv_1811_06821.pendantMaxSep₂`,
  `Papers.arxiv_1811_06821.ncard_inter_sep_lt_pendantMaxSep`,
  `Papers.arxiv_1811_06821.pendantCoreWeight`: non-2-connected 9-vertex graph, its `3`-tangle, two
  distinct maximal order-`2` separations, and an explicit vertex weight decider.
* `Papers.arxiv_1811_06821.cliquePendantHypergraph`, `Papers.arxiv_1811_06821.cliquePendantTangle`,
  `Papers.arxiv_1811_06821.cliquePendantCut`, `Papers.arxiv_1811_06821.cliquePendantWeight`:
  spanning `3`-uniform hypergraph on `Fin 7`, its `2`-tangle, a genuine cut, and an explicit
  vertex weight decider.
-/

public section

namespace Papers.arxiv_1811_06821

private lemma finsum_eq_ncard_inter_of_le_one {V : Type*} [Finite V] {w : V → ℕ}
    (hw : ∀ v : V, w v ≤ 1) (S : Set V) :
    ∑ᶠ u ∈ S, w u = (S ∩ {v : V | w v = 1}).ncard := by
  have hsupp : Function.support w = {v : V | w v = 1} := by
    ext v
    simp only [Function.mem_support, Set.mem_ofPred_eq]
    have hv := hw v
    omega
  rw [← finsum_mem_inter_support w S, hsupp]
  have hfin : (S ∩ {v : V | w v = 1}).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum w hfin, Set.ncard_eq_toFinset_card _ hfin]
  have hsum_one : ∑ u ∈ hfin.toFinset, w u = hfin.toFinset.card • (1 : ℕ) :=
    Finset.sum_eq_card_nsmul fun u hu ↦ ((Set.Finite.mem_toFinset hfin).mp hu).2
  rw [hsum_one, smul_eq_mul, mul_one]

private lemma sdiff_eq_empty_or_sdiff_eq_empty_of_isVertexConnected
    {V : Type*} {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected k)
    {A B : Set V} (hsep : G.IsSeparation A B) (hord : (A ∩ B).encard < k) :
    A \ B = ∅ ∨ B \ A = ∅ := by
  by_contra! hboth
  obtain ⟨u, huA, huB⟩ := hboth.1
  obtain ⟨v, hvB, hvA⟩ := hboth.2
  have hu_not : u ∉ A ∩ B := fun h ↦ huB h.2
  have hv_not : v ∉ A ∩ B := fun h ↦ hvA h.1
  obtain ⟨p, hp⟩ :=
    SimpleGraph.isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable u v) hord hu_not
      hv_not
  obtain ⟨z, hz_supp, hz_inter⟩ := hsep.exists_mem_inter_of_walk huA hvB p
  exact hp z hz_supp hz_inter

section MajorityAndSpecialCases

variable {V : Type*} [Finite V]

/-- On a finite vertex type `V`, a family `τ` of oriented separations of `G` is decided by majority
vote by some vertex subset `X ⊆ V` if and only if it is decided by a `{0, 1}`-valued weight
function `w : V → ℕ`. -/
theorem exists_decidesByMajority_iff_exists_zero_one_weight
    (G : SimpleGraph V) (k : ℕ) (τ : Set (Set V × Set V)) :
    (∃ X : Set V, PaperLib.SimpleGraph.DecidesByMajority G k τ X) ↔
      ∃ w : V → ℕ, (∀ v : V, w v ≤ 1) ∧
        ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k →
          ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  constructor
  · rintro ⟨X, hX⟩
    classical
    let w : V → ℕ := fun v ↦ if v ∈ X then 1 else 0
    have hw_le : ∀ v : V, w v ≤ 1 := fun v ↦ by
      dsimp only [w]
      split_ifs <;> omega
    have hw_set : {v : V | w v = 1} = X := by
      ext v
      dsimp only [w]
      simp
    refine ⟨w, hw_le, fun A B hsep hord ↦ ?_⟩
    rw [finsum_eq_ncard_inter_of_le_one hw_le A, finsum_eq_ncard_inter_of_le_one hw_le B, hw_set]
    exact (PaperLib.SimpleGraph.decidesByMajority_iff.mp hX).2 A B hsep hord
  · rintro ⟨w, hw_le, hw_dec⟩
    refine ⟨{v : V | w v = 1},
      PaperLib.SimpleGraph.decidesByMajority_iff.mpr ⟨Set.toFinite _, fun A B hsep hord ↦ ?_⟩⟩
    rw [← finsum_eq_ncard_inter_of_le_one hw_le A, ← finsum_eq_ncard_inter_of_le_one hw_le B]
    exact hw_dec A B hsep hord

/-- In a `k`-vertex-connected finite simple graph `G`, the full vertex set `Set.univ` decides every
`k`-tangle `τ` of `G` by majority vote. -/
theorem decidesByMajority_univ_of_isVertexConnected
    {G : SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hconn : G.IsVertexConnected k) (hτ : G.IsTangle k τ) :
    PaperLib.SimpleGraph.DecidesByMajority G k τ Set.univ := by
  rw [PaperLib.SimpleGraph.decidesByMajority_iff]
  refine ⟨Set.toFinite Set.univ, fun A B hsep hord ↦ ?_⟩
  simp only [Set.inter_univ]
  have hlt_of_mem : ∀ {C D : Set V}, G.IsSeparation C D → (C ∩ D).encard < k →
      (C, D) ∈ τ → C.ncard < D.ncard := by
    intro C D hsepCD hordCD hCD
    have hDC_ne : (D \ C).Nonempty := hτ.right_nonempty hCD
    have hCD_empty : C \ D = ∅ :=
      (sdiff_eq_empty_or_sdiff_eq_empty_of_isVertexConnected hconn hsepCD hordCD).resolve_right
        hDC_ne.ne_empty
    have hsub : C ⊆ D := Set.sdiff_eq_empty.mp hCD_empty
    obtain ⟨x, hxD, hxC⟩ := hDC_ne
    have hssub : C ⊂ D := Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hxC (heq ▸ hxD)⟩
    exact Set.ncard_lt_ncard hssub (Set.toFinite D)
  refine ⟨hlt_of_mem hsep hord, fun hlt ↦ ?_⟩
  refine ((SimpleGraph.isTangle_iff.mp hτ).2.1 A B hsep hord).resolve_right fun hBA ↦ ?_
  have hordBA : (B ∩ A).encard < k := by rwa [Set.inter_comm]
  have hlt' := hlt_of_mem hsep.symm hordBA hBA
  omega

/-- Every `k`-tangle `τ` of order `k ≤ 1` in a finite simple graph `G` is decided by majority vote
by some vertex subset `X ⊆ V`. -/
theorem exists_decidesByMajority_of_le_one
    {G : SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hk : k ≤ 1) (hτ : G.IsTangle k τ) :
    ∃ X : Set V, PaperLib.SimpleGraph.DecidesByMajority G k τ X := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨∅, PaperLib.SimpleGraph.decidesByMajority_iff.mpr
      ⟨Set.finite_empty, fun _ _ _ hord ↦ (not_lt_zero hord).elim⟩⟩
  · have hsep0 : G.IsSeparation ∅ Set.univ :=
      SimpleGraph.isSeparation_iff.mpr
        ⟨Set.empty_union _, fun _ hu _ _ _ ↦ (Set.notMem_empty _ hu.1).elim⟩
    have hempty_mem : ((∅ : Set V), Set.univ) ∈ τ :=
      hτ.mem_of_sdiff_eq_empty hsep0 (by simp) (by simp)
    obtain ⟨⟨A₀, B₀⟩, hm, -⟩ := PaperLib.SetSeparation.exists_isMaximalSep_tsepLe hempty_mem
    obtain ⟨v₀, hv₀B₀, _⟩ := hτ.right_nonempty hm.mem
    have hdisj_of_ord : ∀ {C D : Set V}, (C ∩ D).encard < ((1 : ℕ) : ℕ∞) → C ∩ D = ∅ := by
      intro C D hord
      rw [← (Set.toFinite (C ∩ D)).cast_ncard_eq] at hord
      have hnc : (C ∩ D).ncard < 1 := Nat.cast_lt.mp hord
      exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hA₀B₀_disj : A₀ ∩ B₀ = ∅ := hdisj_of_ord (hτ.encard_lt hm.mem)
    have hv₀_mem_snd : ∀ {C D : Set V}, (C, D) ∈ τ → v₀ ∈ D ∧ v₀ ∉ C := by
      intro C D hCD
      have hsepA₀B₀ : G.IsSeparation A₀ B₀ := ((SimpleGraph.isTangle_iff.mp hτ).1 _ hm.mem).1
      have hsepCD : G.IsSeparation C D := ((SimpleGraph.isTangle_iff.mp hτ).1 _ hCD).1
      have hCD_disj : C ∩ D = ∅ := hdisj_of_ord (hτ.encard_lt hCD)
      let q := SimpleGraph.sepSup (A₀, B₀) (C, D)
      have hq_sep : G.IsSeparation q.1 q.2 := hsepA₀B₀.sepSup hsepCD
      have hq_inter : q.1 ∩ q.2 = ∅ := by
        ext x
        simp only [q, SimpleGraph.sepSup_fst, SimpleGraph.sepSup_snd, Set.mem_inter_iff,
          Set.mem_union, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxA₀ | hxC, hxB₀, hxD⟩
        · exact Set.notMem_empty x (hA₀B₀_disj ▸ ⟨hxA₀, hxB₀⟩)
        · exact Set.notMem_empty x (hCD_disj ▸ ⟨hxC, hxD⟩)
      have hq_ord : (q.1 ∩ q.2).encard < ((1 : ℕ) : ℕ∞) := by simp [hq_inter]
      have hq_not_swap : q.swap ∉ τ :=
        (PaperLib.SimpleGraph.IsTangle.isRegularProfile hτ).isProfile.sepSup_swap_notMem hm.mem hCD
      have hq_mem : q ∈ τ :=
        ((SimpleGraph.isTangle_iff.mp hτ).2.1 q.1 q.2 hq_sep hq_ord).resolve_right hq_not_swap
      have heq : (A₀, B₀) = q :=
        hm.eq_of_tsepLe hq_mem (SimpleGraph.le_sepSup_left (A₀, B₀) (C, D))
      have hB₀_eq : B₀ = B₀ ∩ D := congrArg Prod.snd heq
      have hv₀D : v₀ ∈ D := (hB₀_eq ▸ hv₀B₀).2
      exact ⟨hv₀D, fun hv₀C ↦ Set.notMem_empty v₀ (hCD_disj ▸ ⟨hv₀C, hv₀D⟩)⟩
    refine ⟨{v₀}, PaperLib.SimpleGraph.decidesByMajority_iff.mpr
      ⟨Set.finite_singleton v₀, fun A B hsep hord ↦ ?_⟩⟩
    refine ⟨fun hAB ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨hv₀B, hv₀A⟩ := hv₀_mem_snd hAB
      have hA_inter : A ∩ {v₀} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxA, rfl⟩
        exact hv₀A hxA
      have hB_inter : B ∩ {v₀} = {v₀} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl
        exact hv₀B
      rw [hA_inter, hB_inter, Set.ncard_empty, Set.ncard_singleton]
      exact Nat.zero_lt_one
    · refine ((SimpleGraph.isTangle_iff.mp hτ).2.1 A B hsep hord).resolve_right fun hBA ↦ ?_
      obtain ⟨_, hv₀B⟩ := hv₀_mem_snd hBA
      have hB_inter : B ∩ {v₀} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxB, rfl⟩
        exact hv₀B hxB
      rw [hB_inter, Set.ncard_empty] at hlt
      exact Nat.not_lt_zero _ hlt

end MajorityAndSpecialCases

section PendantCoreWitness

private lemma ncard_fin_val_lt {m n : ℕ} (hmn : m ≤ n) :
    ({v : Fin n | v.val < m} : Set (Fin n)).ncard = m := by
  let f : Fin m → Fin n := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
  have hrange : Set.image f Set.univ = {v : Fin n | v.val < m} := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
  rw [← hrange, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma ncard_lt_of_encard_lt_fin {n k : ℕ} {S : Set (Fin n)} (h : S.encard < k) :
    S.ncard < k := by
  rw [← (Set.toFinite S).cast_ncard_eq] at h
  exact Nat.cast_lt.mp h

private lemma encard_pair_eq_two {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α).encard = 2 := by
  rw [Set.encard_insert_of_notMem (by simpa using hab), Set.encard_singleton]
  rfl

private lemma encard_triple_eq_three {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).encard = 3 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]), encard_pair_eq_two hbc]
  rfl

/-- Nine-vertex graph consisting of a `7`-clique core `{0, 1, 2, 3, 4, 5, 6}` together with two
pendant vertices `7` (adjacent only to `0`) and `8` (adjacent only to `1`). -/
@[expose] def pendantCoreGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (u ≠ v ∧ u.val < 7 ∧ v.val < 7) ∨
    (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
    (u = 1 ∧ v = 8) ∨ (u = 8 ∧ v = 1)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨hne, -, -⟩ | ⟨h0, h7⟩ | ⟨h7, h0⟩ | ⟨h1, h8⟩ | ⟨h8, h1⟩
    · exact hne rfl
    · exact absurd (h0.symm.trans h7) (by decide)
    · exact absurd (h7.symm.trans h0) (by decide)
    · exact absurd (h1.symm.trans h8) (by decide)
    · exact absurd (h8.symm.trans h1) (by decide)⟩

/-- Definitional unfolding of `pendantCoreGraph`. -/
lemma pendantCoreGraph_def :
    pendantCoreGraph =
      { Adj := fun u v ↦
          (u ≠ v ∧ u.val < 7 ∧ v.val < 7) ∨
          (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
          (u = 1 ∧ v = 8) ∨ (u = 8 ∧ v = 1)
        symm := pendantCoreGraph.symm
        loopless := pendantCoreGraph.loopless } := rfl

@[simp, grind =]
lemma pendantCoreGraph_adj {u v : Fin 9} :
    pendantCoreGraph.Adj u v ↔
      (u ≠ v ∧ u.val < 7 ∧ v.val < 7) ∨
      (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
      (u = 1 ∧ v = 8) ∨ (u = 8 ∧ v = 1) := Iff.rfl

/-- `pendantCoreGraph` is not `2`-vertex-connected because vertex `0` separates the pendant vertex
`7` from the remaining vertices of the core. -/
theorem not_isVertexConnected_two_pendantCoreGraph :
    ¬ pendantCoreGraph.IsVertexConnected 2 := by
  intro hconn
  have hord : ({0} : Set (Fin 9)).encard < 2 := by
    rw [Set.encard_singleton]
    norm_num
  obtain ⟨p, hp⟩ :=
    SimpleGraph.isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable 7 2) hord
      (by simp) (by simp)
  cases p with
  | @cons _ y _ h7y q =>
    have hy0 : y = 0 := by
      rcases pendantCoreGraph_adj.mp h7y with ⟨_, hlt, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd hlt (by decide)
      · exact absurd h (by decide)
      · rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    subst hy0
    exact hp 0 (List.mem_cons_of_mem 7 q.start_mem_support) (Set.mem_singleton 0)

/-- The `3`-tangle on `pendantCoreGraph` orienting every separation of order `< 3` toward the
`7`-clique core `{v : Fin 9 | v.val < 7}`. -/
@[expose] def pendantCoreTangle : Set (Set (Fin 9) × Set (Fin 9)) :=
  {p | pendantCoreGraph.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < 3 ∧
    {v : Fin 9 | v.val < 7} ⊆ p.2}

/-- Definitional unfolding of `pendantCoreTangle`. -/
lemma pendantCoreTangle_def :
    pendantCoreTangle =
      {p : Set (Fin 9) × Set (Fin 9) |
        pendantCoreGraph.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < 3 ∧
          {v : Fin 9 | v.val < 7} ⊆ p.2} := rfl

@[simp, grind =]
lemma mem_pendantCoreTangle_iff {p : Set (Fin 9) × Set (Fin 9)} :
    p ∈ pendantCoreTangle ↔
      pendantCoreGraph.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < 3 ∧
        {v : Fin 9 | v.val < 7} ⊆ p.2 := Iff.rfl

private lemma core_subset_left_or_right_of_isSeparation {A B : Set (Fin 9)}
    (hsep : pendantCoreGraph.IsSeparation A B) :
    {v : Fin 9 | v.val < 7} ⊆ A ∨ {v : Fin 9 | v.val < 7} ⊆ B := by
  by_contra! hnot
  obtain ⟨u, hu7, huA⟩ := Set.not_subset.mp hnot.1
  obtain ⟨v, hv7, hvB⟩ := Set.not_subset.mp hnot.2
  have huB : u ∈ B := (hsep.mem_left_or_right u).resolve_left huA
  have hvA : v ∈ A := (hsep.mem_left_or_right v).resolve_right hvB
  have hvu : v ≠ u := fun heq ↦ huA (heq ▸ hvA)
  have hadj : pendantCoreGraph.Adj v u := pendantCoreGraph_adj.mpr (Or.inl ⟨hvu, hv7, hu7⟩)
  exact (SimpleGraph.isSeparation_iff.mp hsep).2 ⟨hvA, hvB⟩ ⟨huB, huA⟩ hadj

/-- `pendantCoreTangle` is a `3`-tangle of `pendantCoreGraph`. -/
theorem isTangle_pendantCoreTangle :
    pendantCoreGraph.IsTangle 3 pendantCoreTangle := by
  rw [SimpleGraph.isTangle_iff]
  refine ⟨fun p hp ↦ ?_, fun A B hsep hord ↦ ?_, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, _⟩ ↦ ?_⟩
  · obtain ⟨hsep, hord, _⟩ := mem_pendantCoreTangle_iff.mp hp
    exact ⟨hsep, by simpa only [Nat.cast_ofNat] using hord⟩
  · have hord3 : (A ∩ B).encard < 3 := by simpa only [Nat.cast_ofNat] using hord
    rcases core_subset_left_or_right_of_isSeparation hsep with hA | hB
    · exact Or.inr (mem_pendantCoreTangle_iff.mpr
        ⟨hsep.symm, Set.inter_comm A B ▸ hord3, hA⟩)
    · exact Or.inl (mem_pendantCoreTangle_iff.mpr ⟨hsep, hord3, hB⟩)
  · let C₇ : Set (Fin 9) := {v : Fin 9 | v.val < 7}
    have hcard7 : C₇.ncard = 7 := ncard_fin_val_lt (by omega)
    have hbound : ∀ {p : Set (Fin 9) × Set (Fin 9)},
        p ∈ pendantCoreTangle → (p.1 ∩ C₇).ncard ≤ 2 := by
      intro p hp
      obtain ⟨_, hord, hsub⟩ := mem_pendantCoreTangle_iff.mp hp
      have hlt : (p.1 ∩ p.2).ncard < 3 :=
        ncard_lt_of_encard_lt_fin (by simpa only [Nat.cast_ofNat] using hord)
      have hle : (p.1 ∩ C₇).ncard ≤ (p.1 ∩ p.2).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _)
      omega
    have hcov : (p₁.1 ∩ C₇) ∪ (p₂.1 ∩ C₇) ∪ (p₃.1 ∩ C₇) = C₇ := by
      rw [← Set.union_inter_distrib_right, ← Set.union_inter_distrib_right, huniv, Set.univ_inter]
    have hle123 : C₇.ncard ≤
        (p₁.1 ∩ C₇).ncard + (p₂.1 ∩ C₇).ncard + (p₃.1 ∩ C₇).ncard :=
      calc C₇.ncard
        _ = ((p₁.1 ∩ C₇) ∪ (p₂.1 ∩ C₇) ∪ (p₃.1 ∩ C₇)).ncard := by rw [hcov]
        _ ≤ ((p₁.1 ∩ C₇) ∪ (p₂.1 ∩ C₇)).ncard + (p₃.1 ∩ C₇).ncard := Set.ncard_union_le _ _
        _ ≤ (p₁.1 ∩ C₇).ncard + (p₂.1 ∩ C₇).ncard + (p₃.1 ∩ C₇).ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
    have h1 := hbound hp₁
    have h2 := hbound hp₂
    have h3 := hbound hp₃
    omega

/-- First non-trivial `TSepLe`-maximal order-`2` separation in `pendantCoreTangle`, separating
both pendant vertices `{7, 8}` via their attachment separator `{0, 1}` from `{2, 3, 4, 5, 6}`. -/
@[expose] def pendantMaxSep₁ : Set (Fin 9) × Set (Fin 9) :=
  ({0, 1, 7, 8}, {0, 1, 2, 3, 4, 5, 6})

private lemma pendantMaxSep₁_def :
    pendantMaxSep₁ = (({0, 1, 7, 8}, {0, 1, 2, 3, 4, 5, 6}) : Set (Fin 9) × Set (Fin 9)) := rfl

@[simp, grind =]
lemma pendantMaxSep₁_fst :
    pendantMaxSep₁.1 = ({0, 1, 7, 8} : Set (Fin 9)) := rfl

@[simp, grind =]
lemma pendantMaxSep₁_snd :
    pendantMaxSep₁.2 = ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 9)) := rfl

/-- Second non-trivial `TSepLe`-maximal order-`2` separation in `pendantCoreTangle`, separating
pendant vertex `7` via `{0, 2}` while keeping `{1, 8}` on the core side. -/
@[expose] def pendantMaxSep₂ : Set (Fin 9) × Set (Fin 9) :=
  ({0, 2, 7}, {0, 1, 2, 3, 4, 5, 6, 8})

private lemma pendantMaxSep₂_def :
    pendantMaxSep₂ = (({0, 2, 7}, {0, 1, 2, 3, 4, 5, 6, 8}) : Set (Fin 9) × Set (Fin 9)) := rfl

@[simp, grind =]
lemma pendantMaxSep₂_fst :
    pendantMaxSep₂.1 = ({0, 2, 7} : Set (Fin 9)) := rfl

@[simp, grind =]
lemma pendantMaxSep₂_snd :
    pendantMaxSep₂.2 = ({0, 1, 2, 3, 4, 5, 6, 8} : Set (Fin 9)) := rfl

private lemma mem_core7_set_iff {v : Fin 9} :
    v ∈ ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 9)) ↔ v.val < 7 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

private lemma mem_snd_pendantMaxSep₂_iff {v : Fin 9} :
    v ∈ ({0, 1, 2, 3, 4, 5, 6, 8} : Set (Fin 9)) ↔ v ≠ 7 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

private lemma mem_fst_pendantMaxSep₁_iff {v : Fin 9} :
    v ∈ ({0, 1, 7, 8} : Set (Fin 9)) ↔ v = 0 ∨ v = 1 ∨ v = 7 ∨ v = 8 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mem_fst_pendantMaxSep₂_iff {v : Fin 9} :
    v ∈ ({0, 2, 7} : Set (Fin 9)) ↔ v = 0 ∨ v = 2 ∨ v = 7 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma core7_eq_finset_set :
    ({v : Fin 9 | v.val < 7} : Set (Fin 9)) = {0, 1, 2, 3, 4, 5, 6} := by
  ext v
  exact mem_core7_set_iff.symm

/-- `pendantMaxSep₁` is `TSepLe`-maximal in `pendantCoreTangle`. -/
theorem isMaximalSep_pendantMaxSep₁ :
    PaperLib.SetSeparation.IsMaximalSep pendantCoreTangle pendantMaxSep₁ := by
  rw [PaperLib.SetSeparation.isMaximalSep_iff]
  have hmem : pendantMaxSep₁ ∈ pendantCoreTangle := by
    rw [mem_pendantCoreTangle_iff, SimpleGraph.isSeparation_iff, pendantMaxSep₁_fst,
      pendantMaxSep₁_snd]
    refine ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, ?_, ?_⟩
    · ext v
      simp only [Set.mem_union, mem_fst_pendantMaxSep₁_iff, mem_core7_set_iff, Set.mem_univ,
        iff_true]
      fin_cases v <;> decide
    · have hu_iff : u = 7 ∨ u = 8 := by
        obtain ⟨hu1, hu2⟩ := hu
        rw [mem_fst_pendantMaxSep₁_iff] at hu1
        rw [mem_core7_set_iff] at hu2
        rcases hu1 with rfl | rfl | rfl | rfl
        · exact absurd (by decide : (0 : Fin 9).val < 7) hu2
        · exact absurd (by decide : (1 : Fin 9).val < 7) hu2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hv0 : v ≠ 0 := fun h0 ↦ hv.2 (mem_fst_pendantMaxSep₁_iff.mpr (Or.inl h0))
      have hv1 : v ≠ 1 := fun h1 ↦ hv.2 (mem_fst_pendantMaxSep₁_iff.mpr (Or.inr (Or.inl h1)))
      rcases pendantCoreGraph_adj.mp hadj with
        ⟨_, hlt, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rcases hu_iff with rfl | rfl <;> exact absurd hlt (by decide)
      · rcases hu_iff with rfl | rfl <;> exact absurd h (by decide)
      · exact hv0 h
      · rcases hu_iff with rfl | rfl <;> exact absurd h (by decide)
      · exact hv1 h
    · have hinter :
          ({0, 1, 7, 8} : Set (Fin 9)) ∩ {0, 1, 2, 3, 4, 5, 6} = {0, 1} := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases v <;> decide
      rw [hinter, encard_pair_eq_two (by decide)]
      norm_num
    · rw [core7_eq_finset_set]
  refine ⟨hmem, fun t ht hle ↦ ?_⟩
  obtain ⟨_, hord, hcore⟩ := mem_pendantCoreTangle_iff.mp ht
  obtain ⟨hAC, hDB⟩ := SimpleGraph.tsepLe_iff.mp hle
  rw [pendantMaxSep₁_fst] at hAC
  rw [pendantMaxSep₁_snd] at hDB
  have hD : ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 9)) = t.2 :=
    Set.Subset.antisymm (core7_eq_finset_set ▸ hcore) hDB
  have hC : ({0, 1, 7, 8} : Set (Fin 9)) = t.1 := by
    refine Set.Subset.antisymm hAC fun x hx ↦ ?_
    by_contra hx_not
    rw [mem_fst_pendantMaxSep₁_iff] at hx_not
    have hx_core : x.val < 7 := by
      fin_cases x <;> first | decide | exfalso; exact hx_not (by decide)
    have hx0 : x ≠ 0 := fun h ↦ hx_not (Or.inl h)
    have hx1 : x ≠ 1 := fun h ↦ hx_not (Or.inr (Or.inl h))
    have hsub3 : ({0, 1, x} : Set (Fin 9)) ⊆ t.1 ∩ t.2 := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨hAC (mem_fst_pendantMaxSep₁_iff.mpr (Or.inl rfl)), hcore (by decide)⟩
      · exact ⟨hAC (mem_fst_pendantMaxSep₁_iff.mpr (Or.inr (Or.inl rfl))), hcore (by decide)⟩
      · exact ⟨hx, hcore hx_core⟩
    have hle3 : (3 : ℕ∞) ≤ (t.1 ∩ t.2).encard := by
      rw [← encard_triple_eq_three (by decide) hx0.symm hx1.symm]
      exact Set.encard_le_encard hsub3
    exact not_lt_of_ge hle3 hord
  exact Prod.ext (pendantMaxSep₁_fst.trans hC) (pendantMaxSep₁_snd.trans hD)

/-- `pendantMaxSep₂` is `TSepLe`-maximal in `pendantCoreTangle`. -/
theorem isMaximalSep_pendantMaxSep₂ :
    PaperLib.SetSeparation.IsMaximalSep pendantCoreTangle pendantMaxSep₂ := by
  rw [PaperLib.SetSeparation.isMaximalSep_iff]
  have hmem : pendantMaxSep₂ ∈ pendantCoreTangle := by
    rw [mem_pendantCoreTangle_iff, SimpleGraph.isSeparation_iff, pendantMaxSep₂_fst,
      pendantMaxSep₂_snd]
    refine ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, ?_, ?_⟩
    · ext v
      simp only [Set.mem_union, mem_fst_pendantMaxSep₂_iff, mem_snd_pendantMaxSep₂_iff,
        Set.mem_univ, iff_true]
      exact (eq_or_ne v 7).imp (fun h ↦ Or.inr (Or.inr h)) id
    · obtain ⟨hu1, hu2⟩ := hu
      rw [mem_snd_pendantMaxSep₂_iff, not_not] at hu2
      subst hu2
      have hv0 : v ≠ 0 := fun h0 ↦ hv.2 (mem_fst_pendantMaxSep₂_iff.mpr (Or.inl h0))
      rcases pendantCoreGraph_adj.mp hadj with
        ⟨_, hlt, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd hlt (by decide)
      · exact absurd h (by decide)
      · exact hv0 h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · have hinter :
          ({0, 2, 7} : Set (Fin 9)) ∩ {0, 1, 2, 3, 4, 5, 6, 8} = {0, 2} := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases v <;> decide
      rw [hinter, encard_pair_eq_two (by decide)]
      norm_num
    · intro v hv
      rw [mem_snd_pendantMaxSep₂_iff]
      intro hv7
      subst hv7
      exact absurd hv (by decide)
  refine ⟨hmem, fun t ht hle ↦ ?_⟩
  obtain ⟨hsep, hord, hcore⟩ := mem_pendantCoreTangle_iff.mp ht
  obtain ⟨hAC, hDB⟩ := SimpleGraph.tsepLe_iff.mp hle
  rw [pendantMaxSep₂_fst] at hAC
  rw [pendantMaxSep₂_snd] at hDB
  have h02_only : ∀ {x : Fin 9}, x ∈ t.1 ∩ t.2 → x = 0 ∨ x = 2 := by
    intro x hx
    by_contra! hne
    have hsub3 : ({0, 2, x} : Set (Fin 9)) ⊆ t.1 ∩ t.2 := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨hAC (mem_fst_pendantMaxSep₂_iff.mpr (Or.inl rfl)), hcore (by decide)⟩
      · exact ⟨hAC (mem_fst_pendantMaxSep₂_iff.mpr (Or.inr (Or.inl rfl))), hcore (by decide)⟩
      · exact hx
    have hle3 : (3 : ℕ∞) ≤ (t.1 ∩ t.2).encard := by
      rw [← encard_triple_eq_three (by decide) hne.1.symm hne.2.symm]
      exact Set.encard_le_encard hsub3
    exact not_lt_of_ge hle3 hord
  have h1D : (1 : Fin 9) ∈ t.2 := hcore (by decide)
  have h1_notC : (1 : Fin 9) ∉ t.1 := fun h1C ↦ by
    rcases h02_only ⟨h1C, h1D⟩ with h | h <;> exact absurd h (by decide)
  have h8D : (8 : Fin 9) ∈ t.2 := by
    by_contra h8_notD
    have h8C : (8 : Fin 9) ∈ t.1 := (hsep.mem_left_or_right 8).resolve_right h8_notD
    have hadj81 : pendantCoreGraph.Adj 8 1 :=
      pendantCoreGraph_adj.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    exact (SimpleGraph.isSeparation_iff.mp hsep).2 ⟨h8C, h8_notD⟩ ⟨h1D, h1_notC⟩ hadj81
  have hD : ({0, 1, 2, 3, 4, 5, 6, 8} : Set (Fin 9)) = t.2 := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hDB
    rw [mem_snd_pendantMaxSep₂_iff] at hx
    have hx_cases : x.val < 7 ∨ x = 8 := by
      fin_cases x <;> first | exact Or.inl (by decide) | exact Or.inr rfl | exact absurd rfl hx
    exact hx_cases.elim (fun h7 ↦ hcore h7) (fun h8 ↦ h8 ▸ h8D)
  have hC : ({0, 2, 7} : Set (Fin 9)) = t.1 := by
    refine Set.Subset.antisymm hAC fun x hx ↦ ?_
    by_cases hx7 : x = 7
    · exact mem_fst_pendantMaxSep₂_iff.mpr (Or.inr (Or.inr hx7))
    · have hxB₂ : x ∈ ({0, 1, 2, 3, 4, 5, 6, 8} : Set (Fin 9)) :=
        mem_snd_pendantMaxSep₂_iff.mpr hx7
      rcases h02_only ⟨hx, hD ▸ hxB₂⟩ with rfl | rfl
      · exact mem_fst_pendantMaxSep₂_iff.mpr (Or.inl rfl)
      · exact mem_fst_pendantMaxSep₂_iff.mpr (Or.inr (Or.inl rfl))
  exact Prod.ext (pendantMaxSep₂_fst.trans hC) (pendantMaxSep₂_snd.trans hD)

/-- `pendantMaxSep₁` and `pendantMaxSep₂` are distinct maximal elements of `pendantCoreTangle`. -/
theorem pendantMaxSep₁_ne_pendantMaxSep₂ :
    pendantMaxSep₁ ≠ pendantMaxSep₂ := by
  intro heq
  have h1 : (1 : Fin 9) ∈ pendantMaxSep₁.1 := by
    rw [pendantMaxSep₁_fst, mem_fst_pendantMaxSep₁_iff]
    exact Or.inr (Or.inl rfl)
  rw [heq, pendantMaxSep₂_fst, mem_fst_pendantMaxSep₂_iff] at h1
  rcases h1 with h | h | h <;> exact absurd h (by decide)

/-- Nonemptiness of the strict left side of `pendantMaxSep₁`. -/
theorem pendantMaxSep₁_left_sdiff_nonempty :
    (pendantMaxSep₁.1 \ pendantMaxSep₁.2).Nonempty := by
  refine ⟨7, ?_⟩
  rw [Set.mem_sdiff, pendantMaxSep₁_fst, pendantMaxSep₁_snd, mem_fst_pendantMaxSep₁_iff,
    mem_core7_set_iff]
  decide

/-- Nonemptiness of the strict right side of `pendantMaxSep₁`. -/
theorem pendantMaxSep₁_right_sdiff_nonempty :
    (pendantMaxSep₁.2 \ pendantMaxSep₁.1).Nonempty := by
  refine ⟨2, ?_⟩
  rw [Set.mem_sdiff, pendantMaxSep₁_snd, pendantMaxSep₁_fst, mem_core7_set_iff,
    mem_fst_pendantMaxSep₁_iff]
  decide

/-- Nonemptiness of the strict left side of `pendantMaxSep₂`. -/
theorem pendantMaxSep₂_left_sdiff_nonempty :
    (pendantMaxSep₂.1 \ pendantMaxSep₂.2).Nonempty := by
  refine ⟨7, ?_⟩
  rw [Set.mem_sdiff, pendantMaxSep₂_fst, pendantMaxSep₂_snd, mem_fst_pendantMaxSep₂_iff,
    mem_snd_pendantMaxSep₂_iff]
  decide

/-- Nonemptiness of the strict right side of `pendantMaxSep₂`. -/
theorem pendantMaxSep₂_right_sdiff_nonempty :
    (pendantMaxSep₂.2 \ pendantMaxSep₂.1).Nonempty := by
  refine ⟨1, ?_⟩
  rw [Set.mem_sdiff, pendantMaxSep₂_snd, pendantMaxSep₂_fst, mem_snd_pendantMaxSep₂_iff,
    mem_fst_pendantMaxSep₂_iff]
  decide

/-- Concrete instantiation of Lemma 3 on the distinct maximal separations `pendantMaxSep₁` and
`pendantMaxSep₂` of `pendantCoreTangle`. -/
theorem ncard_inter_sep_lt_pendantMaxSep :
    (pendantMaxSep₁.1 ∩ (pendantMaxSep₂.1 ∩ pendantMaxSep₂.2)).ncard +
      (pendantMaxSep₂.1 ∩ (pendantMaxSep₁.1 ∩ pendantMaxSep₁.2)).ncard <
    (pendantMaxSep₁.2 ∩ (pendantMaxSep₂.1 ∩ pendantMaxSep₂.2)).ncard +
      (pendantMaxSep₂.2 ∩ (pendantMaxSep₁.1 ∩ pendantMaxSep₁.2)).ncard :=
  PaperLib.SimpleGraph.IsTangle.ncard_inter_sep_lt isTangle_pendantCoreTangle
    isMaximalSep_pendantMaxSep₁ isMaximalSep_pendantMaxSep₂ pendantMaxSep₁_ne_pendantMaxSep₂

/-- Indicator weight function assigning `1` to the `7`-clique core `{0, ..., 6}` and `0` to the
pendant vertices `{7, 8}` of `pendantCoreGraph`. -/
@[expose] def pendantCoreWeight : Fin 9 → ℕ :=
  fun v ↦ if v.val < 7 then 1 else 0

/-- Definitional unfolding of `pendantCoreWeight`. -/
lemma pendantCoreWeight_def :
    pendantCoreWeight = fun v : Fin 9 ↦ if v.val < 7 then 1 else 0 := rfl

@[simp, grind =]
lemma pendantCoreWeight_apply (v : Fin 9) :
    pendantCoreWeight v = if v.val < 7 then 1 else 0 := rfl

/-- `pendantCoreWeight` decides `pendantCoreTangle` on all separations of `pendantCoreGraph` of
order `< 3`. -/
theorem mem_pendantCoreTangle_iff_finsum_pendantCoreWeight_lt
    (A B : Set (Fin 9)) (hsep : pendantCoreGraph.IsSeparation A B)
    (hord : (A ∩ B).encard < 3) :
    (A, B) ∈ pendantCoreTangle ↔
      ∑ᶠ u ∈ A, pendantCoreWeight u < ∑ᶠ u ∈ B, pendantCoreWeight u := by
  have hw_le : ∀ v : Fin 9, pendantCoreWeight v ≤ 1 := fun v ↦ by
    rw [pendantCoreWeight_apply]
    split_ifs <;> omega
  have hw_set : {v : Fin 9 | pendantCoreWeight v = 1} = {v : Fin 9 | v.val < 7} := by
    ext v
    simp
  rw [finsum_eq_ncard_inter_of_le_one hw_le A, finsum_eq_ncard_inter_of_le_one hw_le B, hw_set]
  have hcard7 : ({v : Fin 9 | v.val < 7} : Set (Fin 9)).ncard = 7 := ncard_fin_val_lt (by omega)
  have hlt_of_mem : ∀ {X Y : Set (Fin 9)},
      (X, Y) ∈ pendantCoreTangle →
        (X ∩ {v : Fin 9 | v.val < 7}).ncard < (Y ∩ {v : Fin 9 | v.val < 7}).ncard := by
    intro X Y hXY
    obtain ⟨_, hordXY, hsubY⟩ := mem_pendantCoreTangle_iff.mp hXY
    have hY_eq : Y ∩ {v : Fin 9 | v.val < 7} = {v : Fin 9 | v.val < 7} :=
      Set.inter_eq_self_of_subset_right hsubY
    have hX_le : (X ∩ {v : Fin 9 | v.val < 7}).ncard ≤ (X ∩ Y).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsubY) (Set.toFinite _)
    have hXY_lt : (X ∩ Y).ncard < 3 :=
      ncard_lt_of_encard_lt_fin (by simpa only [Nat.cast_ofNat] using hordXY)
    rw [hY_eq]
    omega
  refine ⟨hlt_of_mem, fun hlt ↦ ?_⟩
  have hord_nat : (A ∩ B).encard < (3 : ℕ) := by simpa only [Nat.cast_ofNat] using hord
  refine ((SimpleGraph.isTangle_iff.mp isTangle_pendantCoreTangle).2.1 A B hsep
    hord_nat).resolve_right fun hBA ↦ ?_
  have hlt' := hlt_of_mem hBA
  omega

end PendantCoreWitness

section CliquePendantHypergraphWitness

private lemma ncard_fin7_core :
    ({v : Fin 7 | v.val < 5} : Set (Fin 7)).ncard = 5 := by
  let f : Fin 5 → Fin 7 := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hij)
  have hrange : Set.image f Set.univ = {v : Fin 7 | v.val < 5} := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
  rw [← hrange, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma ncard_triple_fin7 {a b c : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 7)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simpa using hbc), Set.ncard_singleton]

private lemma mem_core5_set_iff {v : Fin 7} :
    v ∈ ({0, 1, 2, 3, 4} : Set (Fin 7)) ↔ v.val < 5 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

private lemma mem_fst_cliquePendantCut_iff {v : Fin 7} :
    v ∈ ({0, 5, 6} : Set (Fin 7)) ↔ v = 0 ∨ v = 5 ∨ v = 6 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Spanning `3`-uniform hypergraph on `Fin 7` consisting of all `3`-element subsets of the
`5`-vertex core `{0, 1, 2, 3, 4}` together with the pendant `3`-edge `{0, 5, 6}`. -/
@[expose] def cliquePendantHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 7) | e.ncard = 3 ∧ e ⊆ {v : Fin 7 | v.val < 5}} ∪ {{0, 5, 6}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `cliquePendantHypergraph`. -/
lemma cliquePendantHypergraph_def :
    cliquePendantHypergraph =
      { vertexSet := Set.univ
        edgeSet := {e : Set (Fin 7) | e.ncard = 3 ∧ e ⊆ {v : Fin 7 | v.val < 5}} ∪ {{0, 5, 6}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp, grind =]
lemma cliquePendantHypergraph_vertexSet :
    cliquePendantHypergraph.vertexSet = Set.univ := rfl

@[simp, grind =]
lemma mem_edgeSet_cliquePendantHypergraph_iff {e : Set (Fin 7)} :
    e ∈ cliquePendantHypergraph.edgeSet ↔
      (e.ncard = 3 ∧ e ⊆ {v : Fin 7 | v.val < 5}) ∨ e = {0, 5, 6} := by
  change e ∈ {s : Set (Fin 7) | s.ncard = 3 ∧ s ⊆ {v : Fin 7 | v.val < 5}} ∪ {{0, 5, 6}} ↔ _
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- Every hyperedge of `cliquePendantHypergraph` has cardinality `3` (`3`-uniformity). -/
theorem ncard_eq_three_of_mem_edgeSet_cliquePendantHypergraph {e : Set (Fin 7)}
    (he : e ∈ cliquePendantHypergraph.edgeSet) : e.ncard = 3 := by
  rcases mem_edgeSet_cliquePendantHypergraph_iff.mp he with ⟨hcard, _⟩ | rfl
  · exact hcard
  · exact ncard_triple_fin7 (by decide) (by decide) (by decide)

/-- The `2`-tangle on `cliquePendantHypergraph` orienting every separation of order `< 2` toward
the `5`-vertex core `{v : Fin 7 | v.val < 5}`. -/
@[expose] def cliquePendantTangle : Set (Set (Fin 7) × Set (Fin 7)) :=
  {p | PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph p.1 p.2 ∧
    (p.1 ∩ p.2).encard < 2 ∧ {v : Fin 7 | v.val < 5} ⊆ p.2}

/-- Definitional unfolding of `cliquePendantTangle`. -/
lemma cliquePendantTangle_def :
    cliquePendantTangle =
      {p : Set (Fin 7) × Set (Fin 7) |
        PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph p.1 p.2 ∧
          (p.1 ∩ p.2).encard < 2 ∧ {v : Fin 7 | v.val < 5} ⊆ p.2} := rfl

@[simp, grind =]
lemma mem_cliquePendantTangle_iff {p : Set (Fin 7) × Set (Fin 7)} :
    p ∈ cliquePendantTangle ↔
      PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph p.1 p.2 ∧
        (p.1 ∩ p.2).encard < 2 ∧ {v : Fin 7 | v.val < 5} ⊆ p.2 := Iff.rfl

private lemma not_isSeparation_of_two_sdiff {X Y : Set (Fin 7)}
    (hsep : PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph X Y)
    (h2 : 1 < ({v : Fin 7 | v.val < 5} \ Y).ncard)
    (h1 : ({v : Fin 7 | v.val < 5} \ X).Nonempty) : False := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h2
  obtain ⟨w, hw5, hwX⟩ := h1
  have huniv : X ∪ Y = Set.univ :=
    (PaperLib.Hypergraph.isSeparation_iff.mp hsep).2.2.1.trans cliquePendantHypergraph_vertexSet
  have hwY : w ∈ Y := (Set.mem_union _ _ _ |>.mp (huniv.symm ▸ Set.mem_univ w)).resolve_left hwX
  have hu₁w : u₁ ≠ w := fun heq ↦ hu₁.2 (heq ▸ hwY)
  have hu₂w : u₂ ≠ w := fun heq ↦ hu₂.2 (heq ▸ hwY)
  have he_mem : ({u₁, u₂, w} : Set (Fin 7)) ∈ cliquePendantHypergraph.edgeSet := by
    refine mem_edgeSet_cliquePendantHypergraph_iff.mpr
      (Or.inl ⟨ncard_triple_fin7 hu₁₂ hu₁w hu₂w, ?_⟩)
    rintro z (rfl | rfl | rfl)
    · exact hu₁.1
    · exact hu₂.1
    · exact hw5
  rcases (PaperLib.Hypergraph.isSeparation_iff.mp hsep).2.2.2 he_mem with hsubX | hsubY
  · exact hwX (hsubX (by simp))
  · exact hu₁.2 (hsubY (by simp))

private lemma core5_subset_left_or_right {A B : Set (Fin 7)}
    (hsep : PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph A B)
    (hord : (A ∩ B).encard < 2) :
    {v : Fin 7 | v.val < 5} ⊆ A ∨ {v : Fin 7 | v.val < 5} ⊆ B := by
  let C₅ : Set (Fin 7) := {v : Fin 7 | v.val < 5}
  by_contra! hnot
  have hCB_ne : (C₅ \ B).Nonempty := Set.nonempty_of_not_subset hnot.2
  have hCA_ne : (C₅ \ A).Nonempty := Set.nonempty_of_not_subset hnot.1
  have hcov : C₅ ⊆ (C₅ \ B) ∪ (C₅ \ A) ∪ (A ∩ B ∩ C₅) := by
    intro x hx5
    by_cases hxB : x ∈ B
    · by_cases hxA : x ∈ A
      · exact Or.inr ⟨⟨hxA, hxB⟩, hx5⟩
      · exact Or.inl (Or.inr ⟨hx5, hxA⟩)
    · exact Or.inl (Or.inl ⟨hx5, hxB⟩)
  have hord_nc : (A ∩ B).ncard < 2 := by
    rw [← (Set.toFinite (A ∩ B)).cast_ncard_eq] at hord
    exact Nat.cast_lt.mp (by simpa only [Nat.cast_ofNat] using hord)
  have hinter_le : (A ∩ B ∩ C₅).ncard ≤ 1 := by
    have hle := Set.ncard_le_ncard (Set.inter_subset_left : A ∩ B ∩ C₅ ⊆ A ∩ B) (Set.toFinite _)
    omega
  have hcard_le : C₅.ncard ≤ (C₅ \ B).ncard + (C₅ \ A).ncard + (A ∩ B ∩ C₅).ncard :=
    (Set.ncard_le_ncard hcov (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have h5 : C₅.ncard = 5 := ncard_fin7_core
  have h2_or : 1 < (C₅ \ B).ncard ∨ 1 < (C₅ \ A).ncard := by omega
  rcases h2_or with h2B | h2A
  · exact not_isSeparation_of_two_sdiff hsep h2B hCA_ne
  · exact not_isSeparation_of_two_sdiff hsep.symm h2A hCB_ne

/-- `cliquePendantTangle` is a `2`-tangle of `cliquePendantHypergraph`. -/
theorem isTangle_cliquePendantTangle :
    PaperLib.Hypergraph.IsTangle cliquePendantHypergraph 2 cliquePendantTangle := by
  rw [PaperLib.Hypergraph.isTangle_iff]
  refine ⟨fun p hp ↦ ?_, fun A B hsep hord ↦ ?_, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, _⟩ ↦ ?_⟩
  · obtain ⟨hsep, hord, _⟩ := mem_cliquePendantTangle_iff.mp hp
    exact ⟨hsep, by simpa only [Nat.cast_ofNat] using hord⟩
  · have hord2 : (A ∩ B).encard < 2 := by simpa only [Nat.cast_ofNat] using hord
    rcases core5_subset_left_or_right hsep hord2 with hA | hB
    · exact Or.inr (mem_cliquePendantTangle_iff.mpr ⟨hsep.symm, Set.inter_comm A B ▸ hord2, hA⟩)
    · exact Or.inl (mem_cliquePendantTangle_iff.mpr ⟨hsep, hord2, hB⟩)
  · let C₅ : Set (Fin 7) := {v : Fin 7 | v.val < 5}
    have h5 : C₅.ncard = 5 := ncard_fin7_core
    have hbound : ∀ {p : Set (Fin 7) × Set (Fin 7)},
        p ∈ cliquePendantTangle → (p.1 ∩ C₅).ncard ≤ 1 := by
      intro p hp
      obtain ⟨_, hord, hsub⟩ := mem_cliquePendantTangle_iff.mp hp
      rw [← (Set.toFinite (p.1 ∩ p.2)).cast_ncard_eq] at hord
      have hlt : (p.1 ∩ p.2).ncard < 2 := Nat.cast_lt.mp (by simpa only [Nat.cast_ofNat] using hord)
      have hle : (p.1 ∩ C₅).ncard ≤ (p.1 ∩ p.2).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _)
      omega
    have huniv' : p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ :=
      huniv.trans cliquePendantHypergraph_vertexSet
    have hcov : (p₁.1 ∩ C₅) ∪ (p₂.1 ∩ C₅) ∪ (p₃.1 ∩ C₅) = C₅ := by
      rw [← Set.union_inter_distrib_right, ← Set.union_inter_distrib_right, huniv', Set.univ_inter]
    have hle123 : C₅.ncard ≤
        (p₁.1 ∩ C₅).ncard + (p₂.1 ∩ C₅).ncard + (p₃.1 ∩ C₅).ncard :=
      calc C₅.ncard
        _ = ((p₁.1 ∩ C₅) ∪ (p₂.1 ∩ C₅) ∪ (p₃.1 ∩ C₅)).ncard := by rw [hcov]
        _ ≤ ((p₁.1 ∩ C₅) ∪ (p₂.1 ∩ C₅)).ncard + (p₃.1 ∩ C₅).ncard := Set.ncard_union_le _ _
        _ ≤ (p₁.1 ∩ C₅).ncard + (p₂.1 ∩ C₅).ncard + (p₃.1 ∩ C₅).ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
    have h1 := hbound hp₁
    have h2 := hbound hp₂
    have h3 := hbound hp₃
    omega

/-- Genuine non-small, non-co-small order-`1` cut in `cliquePendantTangle` separating the pendant
`3`-edge `{0, 5, 6}` from the `5`-vertex core `{0, 1, 2, 3, 4}` along `{0}`. -/
@[expose] def cliquePendantCut : Set (Fin 7) × Set (Fin 7) :=
  ({0, 5, 6}, {0, 1, 2, 3, 4})

/-- Definitional unfolding of `cliquePendantCut`. -/
lemma cliquePendantCut_def :
    cliquePendantCut = (({0, 5, 6}, {0, 1, 2, 3, 4}) : Set (Fin 7) × Set (Fin 7)) := rfl

@[simp, grind =]
lemma cliquePendantCut_fst :
    cliquePendantCut.1 = ({0, 5, 6} : Set (Fin 7)) := rfl

@[simp, grind =]
lemma cliquePendantCut_snd :
    cliquePendantCut.2 = ({0, 1, 2, 3, 4} : Set (Fin 7)) := rfl

/-- `cliquePendantCut` belongs to `cliquePendantTangle`. -/
theorem cliquePendantCut_mem_cliquePendantTangle :
    cliquePendantCut ∈ cliquePendantTangle := by
  rw [mem_cliquePendantTangle_iff, PaperLib.Hypergraph.isSeparation_iff, cliquePendantCut_fst,
    cliquePendantCut_snd, cliquePendantHypergraph_vertexSet]
  refine ⟨⟨Set.subset_univ _, Set.subset_univ _, ?_, fun e he ↦ ?_⟩, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, mem_fst_cliquePendantCut_iff, mem_core5_set_iff, Set.mem_univ,
      iff_true]
    fin_cases v <;> decide
  · rcases mem_edgeSet_cliquePendantHypergraph_iff.mp he with ⟨_, hsub⟩ | rfl
    · exact Or.inr (hsub.trans fun v hv ↦ mem_core5_set_iff.mpr hv)
    · exact Or.inl Set.Subset.rfl
  · have hinter : ({0, 5, 6} : Set (Fin 7)) ∩ {0, 1, 2, 3, 4} = {0} := by
      ext v
      simp only [Set.mem_inter_iff, mem_fst_cliquePendantCut_iff, mem_core5_set_iff,
        Set.mem_singleton_iff]
      fin_cases v <;> decide
    rw [hinter, Set.encard_singleton]
    norm_num
  · exact fun v hv ↦ mem_core5_set_iff.mpr hv

/-- Nonemptiness of the strict left side of `cliquePendantCut`. -/
theorem cliquePendantCut_left_sdiff_nonempty :
    (cliquePendantCut.1 \ cliquePendantCut.2).Nonempty := by
  refine ⟨5, ?_⟩
  rw [Set.mem_sdiff, cliquePendantCut_fst, cliquePendantCut_snd, mem_fst_cliquePendantCut_iff,
    mem_core5_set_iff]
  decide

/-- Nonemptiness of the strict right side of `cliquePendantCut`. -/
theorem cliquePendantCut_right_sdiff_nonempty :
    (cliquePendantCut.2 \ cliquePendantCut.1).Nonempty := by
  refine ⟨1, ?_⟩
  rw [Set.mem_sdiff, cliquePendantCut_snd, cliquePendantCut_fst, mem_core5_set_iff,
    mem_fst_cliquePendantCut_iff]
  decide

/-- Indicator vertex weight on `Fin 7` assigning `1` to the `5`-vertex core `{0, 1, 2, 3, 4}` and
`0` to `{5, 6}`. -/
@[expose] def cliquePendantWeight : Fin 7 → ℕ :=
  fun v ↦ if v.val < 5 then 1 else 0

/-- Definitional unfolding of `cliquePendantWeight`. -/
lemma cliquePendantWeight_def :
    cliquePendantWeight = fun v : Fin 7 ↦ if v.val < 5 then 1 else 0 := rfl

@[simp, grind =]
lemma cliquePendantWeight_apply (v : Fin 7) :
    cliquePendantWeight v = if v.val < 5 then 1 else 0 := rfl

/-- `cliquePendantWeight` decides `cliquePendantTangle` on all separations of
`cliquePendantHypergraph` of order `< 2`. -/
theorem mem_cliquePendantTangle_iff_finsum_cliquePendantWeight_lt
    (A B : Set (Fin 7)) (hsep : PaperLib.Hypergraph.IsSeparation cliquePendantHypergraph A B)
    (hord : (A ∩ B).encard < 2) :
    (A, B) ∈ cliquePendantTangle ↔
      ∑ᶠ u ∈ A, cliquePendantWeight u < ∑ᶠ u ∈ B, cliquePendantWeight u := by
  have hw_le : ∀ v : Fin 7, cliquePendantWeight v ≤ 1 := fun v ↦ by
    rw [cliquePendantWeight_apply]
    split_ifs <;> omega
  have hw_set : {v : Fin 7 | cliquePendantWeight v = 1} = {v : Fin 7 | v.val < 5} := by
    ext v
    simp
  rw [finsum_eq_ncard_inter_of_le_one hw_le A, finsum_eq_ncard_inter_of_le_one hw_le B, hw_set]
  have h5 : ({v : Fin 7 | v.val < 5} : Set (Fin 7)).ncard = 5 := ncard_fin7_core
  have hlt_of_mem : ∀ {X Y : Set (Fin 7)},
      (X, Y) ∈ cliquePendantTangle →
        (X ∩ {v : Fin 7 | v.val < 5}).ncard < (Y ∩ {v : Fin 7 | v.val < 5}).ncard := by
    intro X Y hXY
    obtain ⟨_, hordXY, hsubY⟩ := mem_cliquePendantTangle_iff.mp hXY
    have hY_eq : Y ∩ {v : Fin 7 | v.val < 5} = {v : Fin 7 | v.val < 5} :=
      Set.inter_eq_self_of_subset_right hsubY
    have hX_le : (X ∩ {v : Fin 7 | v.val < 5}).ncard ≤ (X ∩ Y).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsubY) (Set.toFinite _)
    rw [← (Set.toFinite (X ∩ Y)).cast_ncard_eq] at hordXY
    have hXY_lt : (X ∩ Y).ncard < 2 := Nat.cast_lt.mp (by simpa only [Nat.cast_ofNat] using hordXY)
    rw [hY_eq]
    omega
  refine ⟨hlt_of_mem, fun hlt ↦ ?_⟩
  have hord_nat : (A ∩ B).encard < (2 : ℕ) := by simpa only [Nat.cast_ofNat] using hord
  refine ((PaperLib.Hypergraph.isTangle_iff.mp isTangle_cliquePendantTangle).2.1 A B hsep
    hord_nat).resolve_right fun hBA ↦ ?_
  have hlt' := hlt_of_mem hBA
  omega

end CliquePendantHypergraphWitness

end Papers.arxiv_1811_06821
