module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1812_00004.DiagnosisModels
public import Papers.arxiv_1812_00004.HCNGraph
import Papers.arxiv_1812_00004.RgConnectivity
import Papers.arxiv_1812_00004.SubcubeNeighborhood

/-!
# $g$-Good-Neighbor Diagnosability of $\mathrm{HCN}_n$ under the $\mathrm{MM}^*$ Model

This module formalizes Section 4 of Shu-Li Zhao and Rong-Xia Hao, *"The $g$-good neighbour
diagnosability of hierarchical cubic networks"* (`arXiv:1812.00004v1`), together with the verified
boundary analysis at $n = 2, g = 1$, under standard Lean axioms:

1. **General upper bound for all $2 \le n$ and $1 \le g \le n - 1$**:
   `not_isGoodNeighborDiagnosableMM_hcnGraph` and `goodNeighborDiagnosabilityMM_hcnGraph_le`
   establishing $t_g(\mathrm{HCN}_n) \le 2^g(n + 2 - g) - 1$ under the $\mathrm{MM}^*$ model via
   the canonical cluster $g$-subcube pair $(N_{\mathrm{HCN}_n}(X), N_{\mathrm{HCN}_n}[X])$.
2. **Boundary counterexample and exact sharp value at $n = 2, g = 1$**:
   explicit $5$-vertex $1$-good-neighbor faulty subsets `hcnTwoCounterexampleFinset₁` and
   `hcnTwoCounterexampleFinset₂` in `hcnGraph 2` that are $\mathrm{MM}^*$-indistinguishable
   (`hcnTwoCounterexample_properties`), disproving $t_1(\mathrm{HCN}_2) = 5$
   (`not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five` and
   `goodNeighborDiagnosabilityMM_hcnGraph_two_one_ne_five`), together with a conceptual
   $R^1$-vertex-cut and degree-counting proof of `IsGoodNeighborDiagnosableMM (hcnGraph 2) 1 4`
   (`isGoodNeighborDiagnosableMM_hcnGraph_two_one_four`) yielding the exact value
   $t_1(\mathrm{HCN}_2) = 4$ (`goodNeighborDiagnosabilityMM_hcnGraph_two_one`).
3. **Sharp lower bound and exact formula for $3 \le n$ and $1 \le g \le n - 1$, plus unified
   characterization for all $2 \le n$**:
   `isGoodNeighborDiagnosableMM_hcnGraph`, `le_goodNeighborDiagnosabilityMM_hcnGraph`,
   `isGreatest_isGoodNeighborDiagnosableMM_hcnGraph`, `goodNeighborDiagnosabilityMM_hcnGraph`,
   the complete formula `goodNeighborDiagnosabilityMM_hcnGraph_all` covering every $n \ge 2$ and
   $1 \le g \le n - 1$, and concrete evaluations on $\mathrm{HCN}_2$, $\mathrm{HCN}_3$, and
   $\mathrm{HCN}_4$.

## Main declarations

* `Papers.arxiv_1812_00004.not_isGoodNeighborDiagnosableMM_hcnGraph`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_le`.
* `Papers.arxiv_1812_00004.hcnTwoCounterexampleFinset₁`,
  `Papers.arxiv_1812_00004.hcnTwoCounterexampleFinset₁_def`,
  `Papers.arxiv_1812_00004.hcnTwoCounterexampleFinset₂`,
  `Papers.arxiv_1812_00004.hcnTwoCounterexampleFinset₂_def`,
  `Papers.arxiv_1812_00004.hcnTwoCounterexample_properties`,
  `Papers.arxiv_1812_00004.not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_two_one_ne_five`,
  `Papers.arxiv_1812_00004.isGoodNeighborDiagnosableMM_hcnGraph_two_one_four`,
  `Papers.arxiv_1812_00004.isGreatest_isGoodNeighborDiagnosableMM_hcnGraph_two_one`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_two_one`.
* `Papers.arxiv_1812_00004.isGoodNeighborDiagnosableMM_hcnGraph`,
  `Papers.arxiv_1812_00004.le_goodNeighborDiagnosabilityMM_hcnGraph`,
  `Papers.arxiv_1812_00004.isGreatest_isGoodNeighborDiagnosableMM_hcnGraph`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_all`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_witness`.

## Source correspondence

* `diagnosability.tex`:
  * Section 4, Theorem 4 (, lines 315–332):
    `not_isGoodNeighborDiagnosableMM_hcnGraph`, `goodNeighborDiagnosabilityMM_hcnGraph_le`.
  * Section 4, Theorem 5 (, lines 334–491):
    `isGoodNeighborDiagnosableMM_hcnGraph`, `le_goodNeighborDiagnosabilityMM_hcnGraph` (for
    $3 \le n$), and `isGoodNeighborDiagnosableMM_hcnGraph_two_one_four` (for $n = 2, g = 1$).
  * Section 4, Theorem 6 (, lines 495–497):
    `isGreatest_isGoodNeighborDiagnosableMM_hcnGraph`, `goodNeighborDiagnosabilityMM_hcnGraph`,
    `goodNeighborDiagnosabilityMM_hcnGraph_two_one`, `goodNeighborDiagnosabilityMM_hcnGraph_all`.

## Formalization Notes

* In `arXiv:1812.00004v1`, Section 4, Theorem 5 (, line 334) and Theorem 6
  (, line 495) state $n \ge 2$, whereas the proof of Theorem 5 explicitly invokes
  $n \ge 3$ at lines 406 ($2^{2n} > 3n + 3 + 2n(n+1)/(n-1)$) and 468 ($3n - 1 > 2n + 1$). At the
  boundary parameter $n = 2, g = 1$, the formula $2^g(n + 2 - g) - 1$ evaluates to $5$, but
  `hcnTwoCounterexample_properties` exhibits two distinct $1$-good-neighbor faulty sets of size $5$
  in $\mathrm{HCN}_2$ that are $\mathrm{MM}^*$-indistinguishable, while
  `goodNeighborDiagnosabilityMM_hcnGraph_two_one` proves the sharp value
  $t_1(\mathrm{HCN}_2) = 4$. For all $n \ge 3$ and $1 \le g \le n - 1$, the formula
  $t_g(\mathrm{HCN}_n) = 2^g(n + 2 - g) - 1$ holds as stated; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1812_00004

open scoped BigOperators Finset

/-! ### 1. General upper bound for all $2 \le n$ and $1 \le g \le n - 1$ -/

/-- For every `2 ≤ n` and `1 ≤ g ≤ n - 1`, the hierarchical cubic network `hcnGraph n` is not
`g`-good-neighbor `(2 ^ g * (n + 2 - g))`-diagnosable under the `MM*` comparison model. -/
theorem not_isGoodNeighborDiagnosableMM_hcnGraph {n g : ℕ} (hn : 2 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    ¬ IsGoodNeighborDiagnosableMM (hcnGraph n) g (2 ^ g * (n + 2 - g)) := by
  have hgn : g + 1 ≤ n := (Nat.le_sub_iff_add_le (Nat.one_le_of_lt hn)).mp hg₂
  obtain ⟨F₁, F₂, hne, hgood₁, hgood₂, hc₁, hc₂, hind⟩ :=
    exists_indistinguishable_goodNeighborFaultSets_hcnGraph hg₁ (Nat.le_sub_of_add_le hgn)
  exact not_isGoodNeighborDiagnosableMM_of_indistinguishable hne F₁.toFinite F₂.toFinite
    hgood₁ hgood₂ hc₁ hc₂ hind.isIndistinguishableMM

/-- Upper bound on the `g`-good-neighbor diagnosability of `hcnGraph n` under the `MM*` model:
for `2 ≤ n` and `1 ≤ g ≤ n - 1`, `t_g(HCN_n) ≤ 2 ^ g * (n + 2 - g) - 1`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_le {n g : ℕ} (hn : 2 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    goodNeighborDiagnosabilityMM (hcnGraph n) g ≤ 2 ^ g * (n + 2 - g) - 1 := by
  have hnot := not_isGoodNeighborDiagnosableMM_hcnGraph hn hg₁ hg₂
  have hpos : 1 ≤ 2 ^ g * (n + 2 - g) :=
    Nat.mul_pos (Nat.two_pow_pos g) (by omega)
  rw [← Nat.sub_add_cancel hpos] at hnot
  exact goodNeighborDiagnosabilityMM_le_of_not hnot

/-! ### 2. Shared set-cardinality, degree, and isolated-vertex lemmas for $\mathrm{MM}^*$ -/

private lemma ncard_union_add_ncard_inter_eq {V : Type*} [Finite V] (A B : Set V) :
    (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' (A ∪ B), Set.ncard_eq_toFinset_card' (A ∩ B),
    Set.ncard_eq_toFinset_card' A, Set.ncard_eq_toFinset_card' B,
    Set.toFinset_union, Set.toFinset_inter]
  exact Finset.card_union_add_card_inter A.toFinset B.toFinset

private lemma ncard_inter_add_ncard_sdiff_eq {V : Type*} [Finite V] (A B : Set V) :
    (A ∩ B).ncard + (B \ A).ncard = B.ncard := by
  have hdisj : Disjoint (A ∩ B) (B \ A) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.1
  have hunion : (A ∩ B) ∪ (B \ A) = B := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [← Set.ncard_union_eq hdisj, hunion]

private lemma ncard_add_ncard_compl_hcnVertex (n : ℕ)
    (A : Set ((Fin n → Bool) × (Fin n → Bool))) :
    A.ncard + Aᶜ.ncard = 2 ^ (2 * n) := by
  have hdisj : Disjoint A Aᶜ := disjoint_compl_right
  rw [← Set.ncard_union_eq hdisj, Set.union_compl_self, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, two_mul, pow_add]

private lemma not_adj_of_adj_of_adj_hcnGraph {n : ℕ}
    {a b c : (Fin n → Bool) × (Fin n → Bool)}
    (hab : (hcnGraph n).Adj a b) (hac : (hcnGraph n).Adj a c) :
    ¬ (hcnGraph n).Adj b c := by
  intro hbc
  classical
  exact cliqueFree_three_hcnGraph n {a, b, c}
    (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)

private lemma disjoint_neighborSet_inter_of_adj_hcnGraph {n : ℕ}
    {a b : (Fin n → Bool) × (Fin n → Bool)} (hab : (hcnGraph n).Adj a b)
    (S : Set ((Fin n → Bool) × (Fin n → Bool))) :
    Disjoint ((hcnGraph n).neighborSet a ∩ S) ((hcnGraph n).neighborSet b ∩ S) := by
  refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
  exact not_adj_of_adj_of_adj_hcnGraph hab hza.1 hzb.1

private lemma ncard_neighborSet_hcnGraph {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    ((hcnGraph n).neighborSet u).ncard = n + 1 := by
  rw [SimpleGraph.ncard_neighborSet, degree_hcnGraph hn u]

/-- Double-counting edges between vertex subsets `A` and `B` of `hcnGraph n`: if every vertex in `A`
has at least `k` neighbors in `B`, then `A.ncard * k ≤ B.ncard * (n + 1)`. -/
private lemma mul_le_mul_degree_of_neighbor_bound_hcnGraph {n k : ℕ} (hn : 1 ≤ n)
    {A B : Set ((Fin n → Bool) × (Fin n → Bool))}
    (hdeg : ∀ w ∈ A, k ≤ ((hcnGraph n).neighborSet w ∩ B).ncard) :
    A.ncard * k ≤ B.ncard * (n + 1) := by
  classical
  let AF := A.toFinset
  let BF := B.toFinset
  let E := (AF ×ˢ BF).filter fun p ↦ (hcnGraph n).Adj p.1 p.2
  have hE_left :
      E = AF.biUnion fun w ↦
        (BF.filter fun x ↦ (hcnGraph n).Adj w x).image fun x ↦ (w, x) := by
    ext ⟨w, x⟩
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨hw, hx⟩, hadj⟩
      exact ⟨w, hw, x, ⟨hx, hadj⟩, rfl⟩
    · rintro ⟨w', hw', x', ⟨hx', hadj⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨⟨hw', hx'⟩, hadj⟩
  have hdisj_left :
      (AF : Set _).PairwiseDisjoint fun w ↦
        (BF.filter fun x ↦ (hcnGraph n).Adj w x).image fun x ↦ (w, x) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, -, hEq⟩ := Finset.mem_image.mp hp₂
    exact hne (Prod.mk.inj hEq).1.symm
  have hlow : AF.card * k ≤ E.card := by
    rw [hE_left, Finset.card_biUnion hdisj_left]
    calc
      AF.card * k = ∑ _w ∈ AF, k := by simp
      _ ≤ ∑ w ∈ AF, ((BF.filter fun x ↦ (hcnGraph n).Adj w x).image fun x ↦ (w, x)).card := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hinj : Function.Injective fun x : (Fin n → Bool) × (Fin n → Bool) ↦ (w, x) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        rw [Finset.card_image_of_injective _ hinj]
        have hcoe : ((BF.filter fun x ↦ (hcnGraph n).Adj w x : Finset _) : Set _) =
            (hcnGraph n).neighborSet w ∩ B := by
          ext x
          simp only [BF, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
            SimpleGraph.mem_neighborSet]
          exact and_comm
        rw [← Set.ncard_coe_finset, hcoe]
        exact hdeg w (Set.mem_toFinset.mp hw)
  have hE_sub :
      E ⊆ BF.biUnion fun x ↦ ((hcnGraph n).neighborFinset x).image fun w ↦ (w, x) := by
    rintro ⟨w, x⟩ hp
    simp only [E, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_biUnion.mpr ⟨x, hp.1.2, Finset.mem_image.mpr
      ⟨w, (SimpleGraph.mem_neighborFinset (hcnGraph n) x w).mpr hp.2.symm, rfl⟩⟩
  have hhigh : E.card ≤ BF.card * (n + 1) := by
    calc
      E.card ≤ (BF.biUnion fun x ↦
          ((hcnGraph n).neighborFinset x).image fun w ↦ (w, x)).card :=
        Finset.card_le_card hE_sub
      _ ≤ ∑ x ∈ BF, (((hcnGraph n).neighborFinset x).image fun w ↦ (w, x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ BF, (n + 1) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact Finset.card_image_le.trans_eq
          (((hcnGraph n).card_neighborFinset_eq_degree x).trans (degree_hcnGraph hn x))
      _ = BF.card * (n + 1) := by simp
  have hAcard : A.ncard = AF.card := Set.ncard_eq_toFinset_card' A
  have hBcard : B.ncard = BF.card := Set.ncard_eq_toFinset_card' B
  rw [hAcard, hBcard]
  exact hlow.trans hhigh

/-- Set of isolated vertices in the mutually fault-free induced subgraph `(F₁ ∪ F₂)ᶜ`. -/
private def mmIsolatedSet {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) : Set V :=
  {w ∈ (F₁ ∪ F₂)ᶜ | ∀ z ∈ (F₁ ∪ F₂)ᶜ, ¬ G.Adj w z}

/-- If `F₁` and `F₂` are `1`-good-neighbor faulty sets and `mmIsolatedSet G F₁ F₂` is nonempty, then
`F₁ \ F₂` is nonempty (because `F₁ ⊆ F₂` would give any vertex of `mmIsolatedSet G F₁ F₂` a neighbor
in `F₂ᶜ = (F₁ ∪ F₂)ᶜ`). -/
private lemma sdiff_left_nonempty_of_isolated_nonempty {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} (hgood₂ : IsGoodNeighborFaultSet G 1 F₂)
    (hW : (mmIsolatedSet G F₁ F₂).Nonempty) :
    (F₁ \ F₂).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  obtain ⟨w, hwU, hw_iso⟩ := hW
  have hunion : F₁ ∪ F₂ = F₂ := Set.union_eq_self_of_subset_left hemp
  have hw₂ : w ∉ F₂ := fun h ↦ hwU (Set.mem_union_right F₁ h)
  have hpos : 1 ≤ (G.neighborSet w \ F₂).ncard := isGoodNeighborFaultSet_iff.mp hgood₂ w hw₂
  have hne : (G.neighborSet w \ F₂).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0, Set.ncard_empty] at hpos
    omega
  obtain ⟨z, hadj, hz₂⟩ := hne
  have hzU : z ∈ (F₁ ∪ F₂)ᶜ := by
    rw [hunion]
    exact hz₂
  exact hw_iso z hzU hadj

/-- Under `¬ IsDistinguishableMM (hcnGraph n) F₁ F₂` for `1`-good-neighbor faulty sets `F₁` and
`F₂`, every isolated vertex `w ∈ mmIsolatedSet (hcnGraph n) F₁ F₂` has `1` neighbor in `F₁ \ F₂`,
`1` neighbor in `F₂ \ F₁`, and `n - 1` neighbors in `F₁ ∩ F₂`. -/
private lemma neighbor_counts_of_mem_mmIsolatedSet_hcnGraph {n : ℕ} (hn : 1 ≤ n)
    {F₁ F₂ : Set ((Fin n → Bool) × (Fin n → Bool))}
    (hgood₁ : IsGoodNeighborFaultSet (hcnGraph n) 1 F₁)
    (hgood₂ : IsGoodNeighborFaultSet (hcnGraph n) 1 F₂)
    (hind : ¬ IsDistinguishableMM (hcnGraph n) F₁ F₂)
    {w : (Fin n → Bool) × (Fin n → Bool)} (hw : w ∈ mmIsolatedSet (hcnGraph n) F₁ F₂) :
    ((hcnGraph n).neighborSet w ∩ (F₁ \ F₂)).ncard = 1 ∧
      ((hcnGraph n).neighborSet w ∩ (F₂ \ F₁)).ncard = 1 ∧
      ((hcnGraph n).neighborSet w ∩ (F₁ ∩ F₂)).ncard = n - 1 := by
  obtain ⟨hwU, hw_iso⟩ := hw
  have hw₁ : w ∉ F₁ := fun h ↦ hwU (Set.mem_union_left F₂ h)
  have hw₂ : w ∉ F₂ := fun h ↦ hwU (Set.mem_union_right F₁ h)
  have hN₁_eq : (hcnGraph n).neighborSet w ∩ (F₁ \ F₂) = (hcnGraph n).neighborSet w \ F₂ := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_sdiff]
    refine ⟨fun ⟨hadj, _, hz₂⟩ ↦ ⟨hadj, hz₂⟩, fun ⟨hadj, hz₂⟩ ↦ ⟨hadj, ?_, hz₂⟩⟩
    by_contra hz₁
    exact hw_iso z (by simp [hz₁, hz₂]) hadj
  have hN₂_eq : (hcnGraph n).neighborSet w ∩ (F₂ \ F₁) = (hcnGraph n).neighborSet w \ F₁ := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_sdiff]
    refine ⟨fun ⟨hadj, _, hz₁⟩ ↦ ⟨hadj, hz₁⟩, fun ⟨hadj, hz₁⟩ ↦ ⟨hadj, ?_, hz₁⟩⟩
    by_contra hz₂
    exact hw_iso z (by simp [hz₁, hz₂]) hadj
  have hc₁_ge : 1 ≤ ((hcnGraph n).neighborSet w ∩ (F₁ \ F₂)).ncard := by
    rw [hN₁_eq]
    exact isGoodNeighborFaultSet_iff.mp hgood₂ w hw₂
  have hc₁_le : ((hcnGraph n).neighborSet w ∩ (F₁ \ F₂)).ncard ≤ 1 := by
    by_contra hlt
    exact hind (isDistinguishableMM_of_two_le_ncard_sdiff_left hwU (by omega))
  have hc₁ : ((hcnGraph n).neighborSet w ∩ (F₁ \ F₂)).ncard = 1 := by omega
  have hc₂_ge : 1 ≤ ((hcnGraph n).neighborSet w ∩ (F₂ \ F₁)).ncard := by
    rw [hN₂_eq]
    exact isGoodNeighborFaultSet_iff.mp hgood₁ w hw₁
  have hc₂_le : ((hcnGraph n).neighborSet w ∩ (F₂ \ F₁)).ncard ≤ 1 := by
    by_contra hlt
    exact hind (isDistinguishableMM_of_two_le_ncard_sdiff_right hwU (by omega))
  have hc₂ : ((hcnGraph n).neighborSet w ∩ (F₂ \ F₁)).ncard = 1 := by omega
  let A₁ := (hcnGraph n).neighborSet w ∩ (F₁ \ F₂)
  let A₂ := (hcnGraph n).neighborSet w ∩ (F₂ \ F₁)
  let A₁₂ := (hcnGraph n).neighborSet w ∩ (F₁ ∩ F₂)
  have hpart : (hcnGraph n).neighborSet w = (A₁ ∪ A₂) ∪ A₁₂ := by
    ext z
    simp only [A₁, A₂, A₁₂, Set.mem_union, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
      Set.mem_sdiff]
    constructor
    · intro hadj
      by_cases hz₁ : z ∈ F₁ <;> by_cases hz₂ : z ∈ F₂
      · exact Or.inr ⟨hadj, hz₁, hz₂⟩
      · exact Or.inl (Or.inl ⟨hadj, hz₁, hz₂⟩)
      · exact Or.inl (Or.inr ⟨hadj, hz₂, hz₁⟩)
      · exact (hw_iso z (by simp [hz₁, hz₂]) hadj).elim
    · rintro ((⟨hadj, _⟩ | ⟨hadj, _⟩) | ⟨hadj, _⟩) <;> exact hadj
  have hd₁₂ : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.2 hx₂.2.1
  have hd_all : Disjoint (A₁ ∪ A₂) A₁₂ := by
    refine Set.disjoint_left.mpr fun _ hx h₁₂ ↦ ?_
    rcases hx with hx₁ | hx₂
    · exact hx₁.2.2 h₁₂.2.2
    · exact hx₂.2.2 h₁₂.2.1
  have hdeg := ncard_neighborSet_hcnGraph hn w
  rw [hpart, Set.ncard_union_eq hd_all, Set.ncard_union_eq hd₁₂] at hdeg
  dsimp only [A₁, A₂, A₁₂] at hdeg
  rw [hc₁, hc₂] at hdeg
  exact ⟨hc₁, hc₂, by omega⟩

/-- If `F₁ ≠ F₂` are `g`-good-neighbor faulty sets that are not `MM*`-distinguishable and the
non-isolated fault-free vertex set `(F₁ ∪ F₂)ᶜ \ mmIsolatedSet G F₁ F₂` is nonempty, then no edge
joins `(F₁ ∪ F₂)ᶜ \ mmIsolatedSet G F₁ F₂` to `mmIsolatedSet G F₁ F₂ ∪ symmDiff F₁ F₂`, and
`F₁ ∩ F₂` is an `R^g`-vertex-cut of `G`. -/
private lemma no_edge_and_isRgVertexCut_inter_of_nonisolated_nonempty {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} {F₁ F₂ : Set V} (hne : F₁ ≠ F₂)
    (hgood₁ : IsGoodNeighborFaultSet G g F₁) (hgood₂ : IsGoodNeighborFaultSet G g F₂)
    (hind : ¬ IsDistinguishableMM G F₁ F₂)
    (hH : ((F₁ ∪ F₂)ᶜ \ mmIsolatedSet G F₁ F₂).Nonempty) :
    (∀ b ∈ (F₁ ∪ F₂)ᶜ \ mmIsolatedSet G F₁ F₂, ∀ v ∈ symmDiff F₁ F₂, ¬ G.Adj b v) ∧
      IsRgVertexCut G g (F₁ ∩ F₂) := by
  let U := (F₁ ∪ F₂)ᶜ
  let W := mmIsolatedSet G F₁ F₂
  let H := U \ W
  have hno_sd : ∀ b ∈ H, ∀ v ∈ symmDiff F₁ F₂, ¬ G.Adj b v := by
    intro b₁ hb₁ v hv hadj_bv
    obtain ⟨hb₁U, hb₁W⟩ := hb₁
    have hex_b₂ : ∃ b₂ ∈ U, G.Adj b₁ b₂ := by
      by_contra hno
      push Not at hno
      exact hb₁W ⟨hb₁U, hno⟩
    obtain ⟨b₂, hb₂U, hadj_b₁₂⟩ := hex_b₂
    exact hind (IsDistinguishableMM.of_adj_compl_symmDiff hb₂U hb₁U hv hadj_b₁₂.symm hadj_bv.symm)
  have hsd_ne : (symmDiff F₁ F₂).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  have hB_ne : (W ∪ symmDiff F₁ F₂).Nonempty := hsd_ne.mono Set.subset_union_right
  have hdisj : Disjoint H (W ∪ symmDiff F₁ F₂) := by
    refine Set.disjoint_left.mpr fun x hxH hxB ↦ ?_
    rcases hxB with hxW | hxsd
    · exact hxH.2 hxW
    · exact hxH.1 (Set.symmDiff_subset_union hxsd)
  have hunion : H ∪ (W ∪ symmDiff F₁ F₂) = (F₁ ∩ F₂)ᶜ := by
    have hWU : W ⊆ U := fun _ hw ↦ hw.1
    have hHW : H ∪ W = U := Set.sdiff_union_of_subset hWU
    rw [← Set.union_assoc, hHW]
    ext x
    simp only [U, Set.mem_union, Set.mem_compl_iff, Set.mem_symmDiff, Set.mem_inter_iff]
    tauto
  have hno_all : ∀ a ∈ H, ∀ b ∈ W ∪ symmDiff F₁ F₂, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases hb with hbW | hbsd
    · exact hbW.2 a ha.1 hadj.symm
    · exact hno_sd a ha b hbsd hadj
  exact ⟨hno_sd, isRgVertexCut_of_partition hH hB_ne hdisj hunion hno_all (hgood₁.inter hgood₂)⟩

/-! ### 3. Counterexample and exact sharp value at $n = 2, g = 1$ -/

private abbrev b00 : Fin 2 → Bool := ![false, false]
private abbrev b01 : Fin 2 → Bool := ![false, true]
private abbrev b10 : Fin 2 → Bool := ![true, false]
private abbrev b11 : Fin 2 → Bool := ![true, true]

/-- First explicit `5`-vertex `1`-good-neighbor faulty subset in `hcnGraph 2` witnessing failure of
`5`-diagnosability under the `MM*` model at `n = 2, g = 1`. -/
def hcnTwoCounterexampleFinset₁ : Finset ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  {(b00, b00), (b00, b01), (b01, b00), (b10, b00), (b11, b00)}

/-- Definitional expansion of `hcnTwoCounterexampleFinset₁`. -/
theorem hcnTwoCounterexampleFinset₁_def :
    hcnTwoCounterexampleFinset₁ =
      { (![false, false], ![false, false]),
        (![false, false], ![false, true]),
        (![false, true], ![false, false]),
        (![true, false], ![false, false]),
        (![true, true], ![false, false]) } := by
  rfl

/-- Second explicit `5`-vertex `1`-good-neighbor faulty subset in `hcnGraph 2` witnessing failure of
`5`-diagnosability under the `MM*` model at `n = 2, g = 1`. -/
def hcnTwoCounterexampleFinset₂ : Finset ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  {(b00, b00), (b00, b10), (b01, b00), (b10, b00), (b11, b00)}

/-- Definitional expansion of `hcnTwoCounterexampleFinset₂`. -/
theorem hcnTwoCounterexampleFinset₂_def :
    hcnTwoCounterexampleFinset₂ =
      { (![false, false], ![false, false]),
        (![false, false], ![true, false]),
        (![false, true], ![false, false]),
        (![true, false], ![false, false]),
        (![true, true], ![false, false]) } := by
  rfl

private lemma isGoodNeighborFaultSet_one_coe_finset_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : Finset V} :
    IsGoodNeighborFaultSet G 1 (F : Set V) ↔ ∀ v, v ∉ F → ∃ u, G.Adj v u ∧ u ∉ F := by
  rw [isGoodNeighborFaultSet_iff]
  refine forall_congr' fun v ↦ imp_congr Finset.mem_coe.not ?_
  rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero (Set.toFinite _),
    ← ne_eq, ← Set.nonempty_iff_ne_empty]
  simp [Set.Nonempty, SimpleGraph.mem_neighborSet]

/-- Verification on genuine `hcnGraph 2` (`16` vertices) that `hcnTwoCounterexampleFinset₁` and
`hcnTwoCounterexampleFinset₂` are distinct `5`-element `1`-good-neighbor faulty subsets that are
indistinguishable under the `MM*` comparison model. -/
theorem hcnTwoCounterexample_properties :
    (hcnTwoCounterexampleFinset₁ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) ≠
      (hcnTwoCounterexampleFinset₂ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) ∧
    (hcnTwoCounterexampleFinset₁ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))).ncard = 5 ∧
    (hcnTwoCounterexampleFinset₂ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))).ncard = 5 ∧
    IsGoodNeighborFaultSet (hcnGraph 2) 1
      (hcnTwoCounterexampleFinset₁ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) ∧
    IsGoodNeighborFaultSet (hcnGraph 2) 1
      (hcnTwoCounterexampleFinset₂ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) ∧
    IsIndistinguishableMM (hcnGraph 2)
      (hcnTwoCounterexampleFinset₁ : Set ((Fin 2 → Bool) × (Fin 2 → Bool)))
      (hcnTwoCounterexampleFinset₂ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have hmem : (b00, b01) ∈
        (hcnTwoCounterexampleFinset₁ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) := by
      simp [hcnTwoCounterexampleFinset₁]
    rw [hEq, Finset.mem_coe] at hmem
    revert hmem
    decide
  · rw [Set.ncard_coe_finset]
    decide
  · rw [Set.ncard_coe_finset]
    decide
  · rw [isGoodNeighborFaultSet_one_coe_finset_iff]
    decide
  · rw [isGoodNeighborFaultSet_one_coe_finset_iff]
    decide
  · rw [← not_isDistinguishableMM_iff_isIndistinguishableMM, isDistinguishableMM_iff]
    have hsd₁ : ∀ x : (Fin 2 → Bool) × (Fin 2 → Bool),
        x ∈ hcnTwoCounterexampleFinset₁ → x ∉ hcnTwoCounterexampleFinset₂ → x = (b00, b01) := by
      decide
    have hsd₂ : ∀ x : (Fin 2 → Bool) × (Fin 2 → Bool),
        x ∈ hcnTwoCounterexampleFinset₂ → x ∉ hcnTwoCounterexampleFinset₁ → x = (b00, b10) := by
      decide
    have hw_eq : ∀ w : (Fin 2 → Bool) × (Fin 2 → Bool),
        w ∉ hcnTwoCounterexampleFinset₁ → w ∉ hcnTwoCounterexampleFinset₂ →
        ((hcnGraph 2).Adj (b00, b01) w ∨ (hcnGraph 2).Adj (b00, b10) w) → w = (b00, b11) := by
      decide
    have hu_no : ∀ u : (Fin 2 → Bool) × (Fin 2 → Bool),
        u ∉ hcnTwoCounterexampleFinset₁ → u ∉ hcnTwoCounterexampleFinset₂ →
        ¬ (hcnGraph 2).Adj u (b00, b11) := by
      decide
    rintro (⟨u, hu, w, hw, v, hv, huw, hvw⟩ |
      ⟨u, hu, v, hv, huv, _⟩ | ⟨u, hu, v, hv, huv, _⟩)
    · simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe] at hu hw
      push Not at hu hw
      have hv_or : (hcnGraph 2).Adj (b00, b01) w ∨ (hcnGraph 2).Adj (b00, b10) w := by
        rcases Set.mem_symmDiff.mp hv with ⟨hv₁, hv₂⟩ | ⟨hv₂, hv₁⟩
        · exact Or.inl (hsd₁ v hv₁ hv₂ ▸ hvw)
        · exact Or.inr (hsd₂ v hv₂ hv₁ ▸ hvw)
      rw [hw_eq w hw.1 hw.2 hv_or] at huw
      exact hu_no u hu.1 hu.2 huw
    · exact huv ((hsd₁ u hu.1 hu.2).trans (hsd₁ v hv.1 hv.2).symm)
    · exact huv ((hsd₂ u hu.1 hu.2).trans (hsd₂ v hv.1 hv.2).symm)

/-- Explicit disproof of `1`-good-neighbor `5`-diagnosability of `hcnGraph 2` under the `MM*` model
(`2 ^ 1 * (2 + 2 - 1) - 1 = 5`). -/
theorem not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five :
    ¬ IsGoodNeighborDiagnosableMM (hcnGraph 2) 1 (2 ^ 1 * (2 + 2 - 1) - 1) := by
  obtain ⟨hne, hc₁, hc₂, hg₁, hg₂, hind⟩ := hcnTwoCounterexample_properties
  exact not_isGoodNeighborDiagnosableMM_of_indistinguishable hne
    (Set.toFinite _) (Set.toFinite _) hg₁ hg₂
    (by omega) (by omega) hind

private lemma goodNeighborDiagnosabilityMM_hcnGraph_two_one_le_four :
    goodNeighborDiagnosabilityMM (hcnGraph 2) 1 ≤ 4 :=
  goodNeighborDiagnosabilityMM_le_of_not not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five

/-- At the boundary parameters `n = 2, g = 1`, the `1`-good-neighbor diagnosability of `hcnGraph 2`
under the `MM*` model is strictly less than `2 ^ 1 * (2 + 2 - 1) - 1 = 5`, hence unequal to `5`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_two_one_ne_five :
    goodNeighborDiagnosabilityMM (hcnGraph 2) 1 ≠ 2 ^ 1 * (2 + 2 - 1) - 1 := by
  have hle := goodNeighborDiagnosabilityMM_hcnGraph_two_one_le_four
  omega

/-- Conceptual graph-theoretic proof that `hcnGraph 2` is `1`-good-neighbor `4`-diagnosable under
the `MM*` model, via bipartite edge double-counting on isolated fault-free vertices and the
`R^1`-vertex-cut lower bound `4 ≤ (F₁ ∩ F₂).ncard`. -/
theorem isGoodNeighborDiagnosableMM_hcnGraph_two_one_four :
    IsGoodNeighborDiagnosableMM (hcnGraph 2) 1 4 := by
  rw [isGoodNeighborDiagnosableMM_iff_of_finite]
  suffices h_asym : ∀ ⦃F₁ F₂ : Set ((Fin 2 → Bool) × (Fin 2 → Bool))⦄, F₁ ≠ F₂ →
      IsGoodNeighborFaultSet (hcnGraph 2) 1 F₁ →
      IsGoodNeighborFaultSet (hcnGraph 2) 1 F₂ →
      F₁.ncard ≤ 4 → F₂.ncard ≤ 4 →
      (F₂ \ F₁).Nonempty → IsDistinguishableMM (hcnGraph 2) F₁ F₂ by
    intro F₁ F₂ hne hg₁ hg₂ hc₁ hc₂
    by_cases hs₂ : (F₂ \ F₁).Nonempty
    · exact h_asym hne hg₁ hg₂ hc₁ hc₂ hs₂
    · have hs₁ : (F₁ \ F₂).Nonempty := by
        by_contra hs₁
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hs₁ hs₂
        exact hne (Set.Subset.antisymm hs₁ hs₂)
      exact (h_asym hne.symm hg₂ hg₁ hc₂ hc₁ hs₁).symm
  intro F₁ F₂ hne hgood₁ hgood₂ hc₁ hc₂ hsdiff₂
  by_contra hind
  let U := (F₁ ∪ F₂)ᶜ
  let W := mmIsolatedSet (hcnGraph 2) F₁ F₂
  let H := U \ W
  have hpos₂ : 1 ≤ (F₂ \ F₁).ncard := by
    obtain ⟨v, hv⟩ := hsdiff₂
    exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hv)
  have hF₂_split := ncard_inter_add_ncard_sdiff_eq F₁ F₂
  have hinter_le_three : (F₁ ∩ F₂).ncard ≤ 3 := by omega
  have hH_ne : H.Nonempty := by
    by_cases hW : W.Nonempty
    · have hW_deg : ∀ w ∈ W, 1 ≤ ((hcnGraph 2).neighborSet w ∩ (F₁ ∩ F₂)).ncard := by
        intro w hw
        have hc := (neighbor_counts_of_mem_mmIsolatedSet_hcnGraph (by decide)
          hgood₁ hgood₂ hind hw).2.2
        omega
      have hW_le : W.ncard ≤ (F₁ ∩ F₂).ncard * 3 := by
        simpa using mul_le_mul_degree_of_neighbor_bound_hcnGraph (n := 2) (k := 1)
          (by decide) hW_deg
      by_contra hH_emp
      have hUW : U ⊆ W := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hH_emp)
      have hU_eq_W : U = W := Set.Subset.antisymm hUW fun _ hw ↦ hw.1
      have huniv := ncard_add_ncard_compl_hcnVertex 2 (F₁ ∪ F₂)
      change (F₁ ∪ F₂).ncard + U.ncard = 2 ^ (2 * 2) at huniv
      rw [hU_eq_W] at huniv
      have hunion_inter := ncard_union_add_ncard_inter_eq F₁ F₂
      omega
    · have hW_emp : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
      have huniv := ncard_add_ncard_compl_hcnVertex 2 (F₁ ∪ F₂)
      have hunion_le : (F₁ ∪ F₂).ncard ≤ F₁.ncard + F₂.ncard := Set.ncard_union_le F₁ F₂
      have hU_pos : 1 ≤ U.ncard := by
        change 1 ≤ (F₁ ∪ F₂)ᶜ.ncard
        omega
      have hU_ne : U.Nonempty := by
        by_contra hU_emp
        rw [Set.not_nonempty_iff_eq_empty.mp hU_emp, Set.ncard_empty] at hU_pos
        omega
      simpa [H, hW_emp] using hU_ne
  have hcut : IsRgVertexCut (hcnGraph 2) 1 (F₁ ∩ F₂) :=
    (no_edge_and_isRgVertexCut_inter_of_nonisolated_nonempty hne hgood₁ hgood₂ hind hH_ne).2
  have hinter_ge_four : 4 ≤ (F₁ ∩ F₂).ncard := by
    simpa using two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph (n := 2) (g := 1)
      (by decide) (by decide) hcut
  omega

/-- At `n = 2, g = 1`, `4` is the greatest `t : ℕ` for which `hcnGraph 2` is `1`-good-neighbor
`t`-diagnosable under the `MM*` model. -/
theorem isGreatest_isGoodNeighborDiagnosableMM_hcnGraph_two_one :
    IsGreatest {t : ℕ | IsGoodNeighborDiagnosableMM (hcnGraph 2) 1 t} 4 :=
  (isGreatest_isGoodNeighborDiagnosableMM
    isGoodNeighborDiagnosableMM_hcnGraph_two_one_four
    not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five).1

/-- Exact `1`-good-neighbor diagnosability of `hcnGraph 2` under the `MM*` comparison model:
`t_1(HCN_2) = 4`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_two_one :
    goodNeighborDiagnosabilityMM (hcnGraph 2) 1 = 4 :=
  (isGreatest_isGoodNeighborDiagnosableMM
    isGoodNeighborDiagnosableMM_hcnGraph_two_one_four
    not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five).2

/-! ### 4. Sharp lower bound and exact diagnosability for $3 \le n$ and $1 \le g \le n - 1$ -/

private lemma linear_le_two_pow_two_mul {n : ℕ} (hn : 3 ≤ n) :
    5 * n + 12 ≤ 2 ^ (2 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (2 * (m + 1 + 3)) = 4 * 2 ^ (2 * (m + 3)) := by
      have hexp : 2 * (m + 1 + 3) = 2 + 2 * (m + 3) := by omega
      rw [hexp, pow_add]
      rfl
    rw [hpow]
    omega

private lemma degree_sum_bound_lt_two_pow_two_mul {n : ℕ} (hn : 3 ≤ n) :
    (3 * n + 3) * (n - 1) + 2 * n * (n + 1) < 2 ^ (2 * n) * (n - 1) := by
  have hexp := linear_le_two_pow_two_mul hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub]
  have hmul : (5 * (k + 3) + 12) * (k + 2) ≤ 2 ^ (2 * (k + 3)) * (k + 2) :=
    Nat.mul_le_mul_right (k + 2) hexp
  have hpoly :
      (3 * (k + 3) + 3) * (k + 2) + 2 * (k + 3) * (k + 3 + 1) <
        (5 * (k + 3) + 12) * (k + 2) := by
    nlinarith
  exact hpoly.trans_le hmul

/-- Elimination of isolated fault-free vertices for `3 ≤ n` and `1 ≤ g ≤ n - 1`: if `F₁ ≠ F₂` are
`g`-good-neighbor faulty subsets of `hcnGraph n` of cardinality at most `2 ^ g * (n + 2 - g) - 1`
with `(F₂ \ F₁).Nonempty` that are not `MM*`-distinguishable, then
`mmIsolatedSet (hcnGraph n) F₁ F₂` is empty. -/
private lemma mmIsolatedSet_eq_empty_hcnGraph {n g : ℕ} (hn : 3 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) {F₁ F₂ : Set ((Fin n → Bool) × (Fin n → Bool))} (hne : F₁ ≠ F₂)
    (hgood₁ : IsGoodNeighborFaultSet (hcnGraph n) g F₁)
    (hgood₂ : IsGoodNeighborFaultSet (hcnGraph n) g F₂)
    (hc₁ : F₁.ncard ≤ 2 ^ g * (n + 2 - g) - 1)
    (hc₂ : F₂.ncard ≤ 2 ^ g * (n + 2 - g) - 1)
    (hsdiff₂ : (F₂ \ F₁).Nonempty)
    (hind : ¬ IsDistinguishableMM (hcnGraph n) F₁ F₂) :
    mmIsolatedSet (hcnGraph n) F₁ F₂ = ∅ := by
  let U := (F₁ ∪ F₂)ᶜ
  let W := mmIsolatedSet (hcnGraph n) F₁ F₂
  by_contra hW_ne_emp
  have hW : W.Nonempty := Set.nonempty_iff_ne_empty.mpr hW_ne_emp
  rcases lt_or_eq_of_le hg₁ with hg2 | rfl
  · obtain ⟨w, hwU, hw_iso⟩ := hW
    have hw₁ : w ∉ F₁ := fun h ↦ hwU (Set.mem_union_left F₂ h)
    have hsub : (hcnGraph n).neighborSet w \ F₁ ⊆ (hcnGraph n).neighborSet w ∩ (F₂ \ F₁) := by
      rintro z ⟨hadj, hz₁⟩
      refine ⟨hadj, ?_, hz₁⟩
      by_contra hz₂
      exact hw_iso z (by simp [hz₁, hz₂]) hadj
    have hge : 2 ≤ ((hcnGraph n).neighborSet w ∩ (F₂ \ F₁)).ncard := by
      have hg_deg := isGoodNeighborFaultSet_iff.mp hgood₁ w hw₁
      have hle := Set.ncard_le_ncard hsub
      omega
    exact hind (isDistinguishableMM_of_two_le_ncard_sdiff_right hwU hge)
  · have hn₁ : 1 ≤ n := by omega
    have hn₂ : 2 ≤ n := by omega
    have hbound_val : 2 ^ 1 * (n + 2 - 1) - 1 = 2 * n + 1 := by omega
    have hc₁' : F₁.ncard ≤ 2 * n + 1 := hbound_val ▸ hc₁
    have hc₂' : F₂.ncard ≤ 2 * n + 1 := hbound_val ▸ hc₂
    have hsdiff₁ : (F₁ \ F₂).Nonempty := sdiff_left_nonempty_of_isolated_nonempty hgood₂ hW
    have hpos₁ : 1 ≤ (F₁ \ F₂).ncard := by
      obtain ⟨x, hx⟩ := hsdiff₁
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx)
    have hpos₂ : 1 ≤ (F₂ \ F₁).ncard := by
      obtain ⟨x, hx⟩ := hsdiff₂
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx)
    have hF₁_split := ncard_inter_add_ncard_sdiff_eq F₂ F₁
    rw [Set.inter_comm] at hF₁_split
    have hF₂_split := ncard_inter_add_ncard_sdiff_eq F₁ F₂
    have hinter_le_2n : (F₁ ∩ F₂).ncard ≤ 2 * n := by omega
    obtain ⟨w₀, hw₀⟩ := hW
    have hw₀_counts :=
      neighbor_counts_of_mem_mmIsolatedSet_hcnGraph hn₁ hgood₁ hgood₂ hind hw₀
    have hinter_ge_nm1 : n - 1 ≤ (F₁ ∩ F₂).ncard := by
      rw [← hw₀_counts.2.2]
      exact Set.ncard_le_ncard Set.inter_subset_right
    have hW_deg : ∀ w ∈ W, n - 1 ≤ ((hcnGraph n).neighborSet w ∩ (F₁ ∩ F₂)).ncard := fun w hw ↦
      ((neighbor_counts_of_mem_mmIsolatedSet_hcnGraph hn₁ hgood₁ hgood₂ hind hw).2.2).symm.le
    have hW_mul : W.ncard * (n - 1) ≤ 2 * n * (n + 1) :=
      (mul_le_mul_degree_of_neighbor_bound_hcnGraph hn₁ hW_deg).trans
        (Nat.mul_le_mul_right (n + 1) hinter_le_2n)
    let H := U \ W
    have hH_ne : H.Nonempty := by
      by_contra hH_emp
      have hUW : U ⊆ W := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hH_emp)
      have hU_eq_W : U = W := Set.Subset.antisymm hUW fun _ hw ↦ hw.1
      have huniv := ncard_add_ncard_compl_hcnVertex n (F₁ ∪ F₂)
      change (F₁ ∪ F₂).ncard + U.ncard = 2 ^ (2 * n) at huniv
      rw [hU_eq_W] at huniv
      have hunion_inter := ncard_union_add_ncard_inter_eq F₁ F₂
      have hunion_le : (F₁ ∪ F₂).ncard ≤ 3 * n + 3 := by omega
      have hlhs : 2 ^ (2 * n) * (n - 1) ≤ (3 * n + 3) * (n - 1) + 2 * n * (n + 1) := by
        rw [← huniv, Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right (n - 1) hunion_le) hW_mul
      exact (Nat.not_lt.mpr hlhs) (degree_sum_bound_lt_two_pow_two_mul hn)
    obtain ⟨hno_H_sd, hcut⟩ :=
      no_edge_and_isRgVertexCut_inter_of_nonisolated_nonempty hne hgood₁ hgood₂ hind hH_ne
    have hinter_ge_2n : 2 * n ≤ (F₁ ∩ F₂).ncard := by
      have hc := two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph hn₁ hg₂ hcut
      have h2n : 2 ^ 1 * (n + 1 - 1) = 2 * n := by omega
      rwa [h2n] at hc
    have hinter_eq : (F₁ ∩ F₂).ncard = 2 * n := by omega
    have hsdiff₁_one : (F₁ \ F₂).ncard = 1 := by omega
    have hsdiff₂_one : (F₂ \ F₁).ncard = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hsdiff₁_one
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hsdiff₂_one
    have hu_mem : u ∈ F₁ \ F₂ := hu_eq ▸ Set.mem_singleton u
    have hv_mem : v ∈ F₂ \ F₁ := hv_eq ▸ Set.mem_singleton v
    have huv_ne : u ≠ v := fun hEq ↦ hv_mem.2 (hEq ▸ hu_mem.1)
    have hW_adj : ∀ w ∈ W, (hcnGraph n).Adj u w ∧ (hcnGraph n).Adj v w := by
      intro w hw
      obtain ⟨hc_u, hc_v, -⟩ :=
        neighbor_counts_of_mem_mmIsolatedSet_hcnGraph hn₁ hgood₁ hgood₂ hind hw
      rw [hu_eq] at hc_u
      rw [hv_eq] at hc_v
      have hu_in : ((hcnGraph n).neighborSet w ∩ {u}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hc_u
        omega
      have hv_in : ((hcnGraph n).neighborSet w ∩ {v}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hc_v
        omega
      obtain ⟨_, ⟨hadj_wu, rfl⟩⟩ := hu_in
      obtain ⟨_, ⟨hadj_wv, rfl⟩⟩ := hv_in
      exact ⟨hadj_wu.symm, hadj_wv.symm⟩
    have hW_sub_cn : W ⊆ (hcnGraph n).commonNeighbors u v := fun w hw ↦ hW_adj w hw
    have hcn_uv_le : ((hcnGraph n).commonNeighbors u v).ncard ≤ 2 :=
      ncard_commonNeighbors_hcnGraph_le_two hn₂ huv_ne
    have hW_le_two : W.ncard ≤ 2 := (Set.ncard_le_ncard hW_sub_cn).trans hcn_uv_le
    have hW_pos : 1 ≤ W.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hw₀)
    have hnot_adj_uv : ¬ (hcnGraph n).Adj u v := by
      obtain ⟨hadj_uw₀, hadj_vw₀⟩ := hW_adj w₀ hw₀
      exact fun hadj_uv ↦ not_adj_of_adj_of_adj_hcnGraph hadj_uv hadj_uw₀ hadj_vw₀
    let Nu := (hcnGraph n).neighborSet u ∩ (F₁ ∩ F₂)
    let Nv := (hcnGraph n).neighborSet v ∩ (F₁ ∩ F₂)
    have hNu_card : Nu.ncard + W.ncard = n + 1 := by
      have hpart : (hcnGraph n).neighborSet u = Nu ∪ W := by
        ext z
        simp only [Nu, Set.mem_union, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
        refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
        · by_cases hz₁ : z ∈ F₁ <;> by_cases hz₂ : z ∈ F₂
          · exact Or.inl ⟨hadj, hz₁, hz₂⟩
          · have hzu : z = u := Set.mem_singleton_iff.mp (hu_eq ▸ ⟨hz₁, hz₂⟩)
            exact (hadj.ne hzu.symm).elim
          · have hzv : z = v := Set.mem_singleton_iff.mp (hv_eq ▸ ⟨hz₂, hz₁⟩)
            exact (hnot_adj_uv (hzv ▸ hadj)).elim
          · have hzU : z ∈ U := by simp [U, hz₁, hz₂]
            by_cases hzW : z ∈ W
            · exact Or.inr hzW
            · exact (hno_H_sd z ⟨hzU, hzW⟩ u
                (Set.mem_symmDiff.mpr (Or.inl hu_mem)) hadj.symm).elim
        · rcases h with ⟨hadj, _⟩ | hzW
          · exact hadj
          · exact (hW_adj z hzW).1
      have hdisj_NuW : Disjoint Nu W :=
        Set.disjoint_left.mpr fun _ hx hw ↦ hw.1 (Set.mem_union_left F₂ hx.2.1)
      have hdeg := ncard_neighborSet_hcnGraph hn₁ u
      rwa [hpart, Set.ncard_union_eq hdisj_NuW] at hdeg
    have hNv_card : Nv.ncard + W.ncard = n + 1 := by
      have hpart : (hcnGraph n).neighborSet v = Nv ∪ W := by
        ext z
        simp only [Nv, Set.mem_union, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
        refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
        · by_cases hz₁ : z ∈ F₁ <;> by_cases hz₂ : z ∈ F₂
          · exact Or.inl ⟨hadj, hz₁, hz₂⟩
          · have hzu : z = u := Set.mem_singleton_iff.mp (hu_eq ▸ ⟨hz₁, hz₂⟩)
            exact (hnot_adj_uv (hzu ▸ hadj.symm)).elim
          · have hzv : z = v := Set.mem_singleton_iff.mp (hv_eq ▸ ⟨hz₂, hz₁⟩)
            exact (hadj.ne hzv.symm).elim
          · have hzU : z ∈ U := by simp [U, hz₁, hz₂]
            by_cases hzW : z ∈ W
            · exact Or.inr hzW
            · exact (hno_H_sd z ⟨hzU, hzW⟩ v
                (Set.mem_symmDiff.mpr (Or.inr hv_mem)) hadj.symm).elim
        · rcases h with ⟨hadj, _⟩ | hzW
          · exact hadj
          · exact (hW_adj z hzW).2
      have hdisj_NvW : Disjoint Nv W :=
        Set.disjoint_left.mpr fun _ hx hw ↦ hw.1 (Set.mem_union_left F₂ hx.2.1)
      have hdeg := ncard_neighborSet_hcnGraph hn₁ v
      rwa [hpart, Set.ncard_union_eq hdisj_NvW] at hdeg
    have hNuNv_inter_W : (Nu ∩ Nv).ncard + W.ncard ≤ 2 := by
      have hsub : (Nu ∩ Nv) ∪ W ⊆ (hcnGraph n).commonNeighbors u v := by
        rintro z (⟨⟨hadj_u, _⟩, ⟨hadj_v, _⟩⟩ | hzW)
        · exact ⟨hadj_u, hadj_v⟩
        · exact hW_sub_cn hzW
      have hdisj : Disjoint (Nu ∩ Nv) W :=
        Set.disjoint_left.mpr fun _ hx hw ↦ hw.1 (Set.mem_union_left F₂ hx.1.2.1)
      rw [← Set.ncard_union_eq hdisj]
      exact (Set.ncard_le_ncard hsub).trans hcn_uv_le
    have hNuNv_union_inter := ncard_union_add_ncard_inter_eq Nu Nv
    have hW_cases : W.ncard = 1 ∨ W.ncard = 2 := by omega
    rcases hW_cases with hW1 | hW2
    · let Nw₀ := (hcnGraph n).neighborSet w₀ ∩ (F₁ ∩ F₂)
      have hNw₀_card : Nw₀.ncard = n - 1 := hw₀_counts.2.2
      obtain ⟨hadj_uw₀, hadj_vw₀⟩ := hW_adj w₀ hw₀
      have hdisj_u : Disjoint Nu Nw₀ :=
        disjoint_neighborSet_inter_of_adj_hcnGraph hadj_uw₀ (F₁ ∩ F₂)
      have hdisj_v : Disjoint Nv Nw₀ :=
        disjoint_neighborSet_inter_of_adj_hcnGraph hadj_vw₀ (F₁ ∩ F₂)
      have hdisj_uv_w₀ : Disjoint (Nu ∪ Nv) Nw₀ := hdisj_u.union_left hdisj_v
      have hsub : (Nu ∪ Nv) ∪ Nw₀ ⊆ F₁ ∩ F₂ :=
        Set.union_subset (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
          Set.inter_subset_right
      have htotal_le : ((Nu ∪ Nv) ∪ Nw₀).ncard ≤ (F₁ ∩ F₂).ncard := Set.ncard_le_ncard hsub
      rw [Set.ncard_union_eq hdisj_uv_w₀] at htotal_le
      omega
    · obtain ⟨w₁, w₂, hw₁₂_ne, hW_pair⟩ := Set.ncard_eq_two.mp hW2
      have hw₁W : w₁ ∈ W := hW_pair ▸ Set.mem_insert w₁ {w₂}
      have hw₂W : w₂ ∈ W := hW_pair ▸ Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
      let Nw₁ := (hcnGraph n).neighborSet w₁ ∩ (F₁ ∩ F₂)
      let Nw₂ := (hcnGraph n).neighborSet w₂ ∩ (F₁ ∩ F₂)
      have hNw₁_card : Nw₁.ncard = n - 1 :=
        (neighbor_counts_of_mem_mmIsolatedSet_hcnGraph hn₁ hgood₁ hgood₂ hind hw₁W).2.2
      have hNw₂_card : Nw₂.ncard = n - 1 :=
        (neighbor_counts_of_mem_mmIsolatedSet_hcnGraph hn₁ hgood₁ hgood₂ hind hw₂W).2.2
      obtain ⟨hadj_uw₁, hadj_vw₁⟩ := hW_adj w₁ hw₁W
      obtain ⟨hadj_uw₂, hadj_vw₂⟩ := hW_adj w₂ hw₂W
      have hdisj_uv_w₁ : Disjoint (Nu ∪ Nv) Nw₁ :=
        (disjoint_neighborSet_inter_of_adj_hcnGraph hadj_uw₁ (F₁ ∩ F₂)).union_left
          (disjoint_neighborSet_inter_of_adj_hcnGraph hadj_vw₁ (F₁ ∩ F₂))
      have hdisj_uv_w₂ : Disjoint (Nu ∪ Nv) Nw₂ :=
        (disjoint_neighborSet_inter_of_adj_hcnGraph hadj_uw₂ (F₁ ∩ F₂)).union_left
          (disjoint_neighborSet_inter_of_adj_hcnGraph hadj_vw₂ (F₁ ∩ F₂))
      have hdisj_w₁₂ : Disjoint Nw₁ Nw₂ := by
        have hcn_w₁₂_le : ((hcnGraph n).commonNeighbors w₁ w₂).ncard ≤ 2 :=
          ncard_commonNeighbors_hcnGraph_le_two hn₂ hw₁₂_ne
        have hsub_cn : (Nw₁ ∩ Nw₂) ∪ {u, v} ⊆ (hcnGraph n).commonNeighbors w₁ w₂ := by
          rintro z (⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ | hpair)
          · exact ⟨h₁, h₂⟩
          · rcases Set.mem_insert_iff.mp hpair with rfl | hzv
            · exact ⟨hadj_uw₁.symm, hadj_uw₂.symm⟩
            · rw [Set.mem_singleton_iff.mp hzv]
              exact ⟨hadj_vw₁.symm, hadj_vw₂.symm⟩
        have hdisj_pair : Disjoint (Nw₁ ∩ Nw₂) {u, v} := by
          refine Set.disjoint_left.mpr fun z hz hpair ↦ ?_
          rcases Set.mem_insert_iff.mp hpair with rfl | hzv
          · exact hu_mem.2 hz.1.2.2
          · rw [Set.mem_singleton_iff.mp hzv] at hz
            exact hv_mem.2 hz.1.2.1
        have hle2 : ((Nw₁ ∩ Nw₂) ∪ {u, v}).ncard ≤ 2 :=
          (Set.ncard_le_ncard hsub_cn).trans hcn_w₁₂_le
        rw [Set.ncard_union_eq hdisj_pair, Set.ncard_pair huv_ne] at hle2
        have h0 : (Nw₁ ∩ Nw₂).ncard = 0 := by omega
        exact Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
      have hdisj_all : Disjoint ((Nu ∪ Nv) ∪ Nw₁) Nw₂ :=
        hdisj_uv_w₂.union_left hdisj_w₁₂
      have hsub : ((Nu ∪ Nv) ∪ Nw₁) ∪ Nw₂ ⊆ F₁ ∩ F₂ :=
        Set.union_subset
          (Set.union_subset
            (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
            Set.inter_subset_right)
          Set.inter_subset_right
      have htotal_le : (((Nu ∪ Nv) ∪ Nw₁) ∪ Nw₂).ncard ≤ (F₁ ∩ F₂).ncard :=
        Set.ncard_le_ncard hsub
      rw [Set.ncard_union_eq hdisj_all, Set.ncard_union_eq hdisj_uv_w₁] at htotal_le
      omega

/-- For every `3 ≤ n` and `1 ≤ g ≤ n - 1`, the hierarchical cubic network `hcnGraph n` is
`g`-good-neighbor `(2 ^ g * (n + 2 - g) - 1)`-diagnosable under the `MM*` comparison model. -/
theorem isGoodNeighborDiagnosableMM_hcnGraph {n g : ℕ} (hn : 3 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    IsGoodNeighborDiagnosableMM (hcnGraph n) g (2 ^ g * (n + 2 - g) - 1) := by
  rw [isGoodNeighborDiagnosableMM_iff_of_finite]
  suffices h_asym : ∀ ⦃F₁ F₂ : Set ((Fin n → Bool) × (Fin n → Bool))⦄, F₁ ≠ F₂ →
      IsGoodNeighborFaultSet (hcnGraph n) g F₁ →
      IsGoodNeighborFaultSet (hcnGraph n) g F₂ →
      F₁.ncard ≤ 2 ^ g * (n + 2 - g) - 1 →
      F₂.ncard ≤ 2 ^ g * (n + 2 - g) - 1 →
      (F₂ \ F₁).Nonempty → IsDistinguishableMM (hcnGraph n) F₁ F₂ by
    intro F₁ F₂ hne hgood₁ hgood₂ hc₁ hc₂
    by_cases hs₂ : (F₂ \ F₁).Nonempty
    · exact h_asym hne hgood₁ hgood₂ hc₁ hc₂ hs₂
    · have hs₁ : (F₁ \ F₂).Nonempty := by
        by_contra hs₁
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hs₁ hs₂
        exact hne (Set.Subset.antisymm hs₁ hs₂)
      exact (h_asym hne.symm hgood₂ hgood₁ hc₂ hc₁ hs₁).symm
  intro F₁ F₂ hne hgood₁ hgood₂ hc₁ hc₂ hsdiff₂
  by_contra hind
  have hU : (F₁ ∪ F₂)ᶜ.Nonempty :=
    compl_union_nonempty_of_ncard_le_hcnGraph hg₁ hg₂ hc₁ hc₂
  have hW_emp : mmIsolatedSet (hcnGraph n) F₁ F₂ = ∅ :=
    mmIsolatedSet_eq_empty_hcnGraph hn hg₁ hg₂ hne hgood₁ hgood₂ hc₁ hc₂ hsdiff₂ hind
  have hH_ne : ((F₁ ∪ F₂)ᶜ \ mmIsolatedSet (hcnGraph n) F₁ F₂).Nonempty := by
    simpa [hW_emp] using hU
  obtain ⟨hno_raw, hcut⟩ :=
    no_edge_and_isRgVertexCut_inter_of_nonisolated_nonempty hne hgood₁ hgood₂ hind hH_ne
  have hno : ∀ u ∈ (F₁ ∪ F₂)ᶜ, ∀ v ∈ symmDiff F₁ F₂, ¬ (hcnGraph n).Adj u v := by
    intro u hu v hv
    exact hno_raw u (by simpa [hW_emp] using hu) v hv
  have hinter_ge : 2 ^ g * (n + 1 - g) ≤ (F₁ ∩ F₂).ncard :=
    two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph (by omega) hg₂ hcut
  have hsdiff_ge : 2 ^ g ≤ (F₂ \ F₁).ncard := by
    refine two_pow_le_ncard_of_degree_hcnGraph hg₁ hsdiff₂ fun w hw ↦ ?_
    have hsub : (hcnGraph n).neighborSet w \ F₁ ⊆ (hcnGraph n).neighborSet w ∩ (F₂ \ F₁) := by
      rintro z ⟨hadj, hz₁⟩
      refine ⟨hadj, ?_, hz₁⟩
      by_contra hz₂
      exact hno z (by simp [hz₁, hz₂]) w (Set.mem_symmDiff.mpr (Or.inr hw)) hadj.symm
    exact (isGoodNeighborFaultSet_iff.mp hgood₁ w hw.2).trans (Set.ncard_le_ncard hsub)
  have hF₂_split := ncard_inter_add_ncard_sdiff_eq F₁ F₂
  have hpow_pos : 1 ≤ 2 ^ g := Nat.two_pow_pos g
  have hsum_target : 2 ^ g * (n + 1 - g) + 2 ^ g = 2 ^ g * (n + 2 - g) := by
    have hsub : (n + 1 - g) + 1 = n + 2 - g := by omega
    calc
      2 ^ g * (n + 1 - g) + 2 ^ g = 2 ^ g * ((n + 1 - g) + 1) := by ring
      _ = 2 ^ g * (n + 2 - g) := by rw [hsub]
  omega

/-- Lower bound on the `g`-good-neighbor diagnosability of `hcnGraph n` under the `MM*` model:
for `3 ≤ n` and `1 ≤ g ≤ n - 1`, `2 ^ g * (n + 2 - g) - 1 ≤ t_g(HCN_n)`. -/
theorem le_goodNeighborDiagnosabilityMM_hcnGraph {n g : ℕ} (hn : 3 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    2 ^ g * (n + 2 - g) - 1 ≤ goodNeighborDiagnosabilityMM (hcnGraph n) g := by
  have hnot := not_isGoodNeighborDiagnosableMM_hcnGraph (by omega) hg₁ hg₂
  have hpos : 1 ≤ 2 ^ g * (n + 2 - g) :=
    Nat.mul_pos (Nat.two_pow_pos g) (by omega)
  rw [← Nat.sub_add_cancel hpos] at hnot
  exact le_goodNeighborDiagnosabilityMM_of_not
    (isGoodNeighborDiagnosableMM_hcnGraph hn hg₁ hg₂) hnot

/-- For `3 ≤ n` and `1 ≤ g ≤ n - 1`, `2 ^ g * (n + 2 - g) - 1` is the greatest `t : ℕ` for which
`hcnGraph n` is `g`-good-neighbor `t`-diagnosable under the `MM*` comparison model. -/
theorem isGreatest_isGoodNeighborDiagnosableMM_hcnGraph {n g : ℕ} (hn : 3 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    IsGreatest {t : ℕ | IsGoodNeighborDiagnosableMM (hcnGraph n) g t}
      (2 ^ g * (n + 2 - g) - 1) := by
  have hnot := not_isGoodNeighborDiagnosableMM_hcnGraph (by omega) hg₁ hg₂
  have hpos : 1 ≤ 2 ^ g * (n + 2 - g) :=
    Nat.mul_pos (Nat.two_pow_pos g) (by omega)
  rw [← Nat.sub_add_cancel hpos] at hnot
  exact (isGreatest_isGoodNeighborDiagnosableMM
    (isGoodNeighborDiagnosableMM_hcnGraph hn hg₁ hg₂) hnot).1

/-- Exact `g`-good-neighbor diagnosability of the hierarchical cubic network `hcnGraph n` under the
`MM*` comparison model for `3 ≤ n` and `1 ≤ g ≤ n - 1`:
`t_g(HCN_n) = 2 ^ g * (n + 2 - g) - 1`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph {n g : ℕ} (hn : 3 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    goodNeighborDiagnosabilityMM (hcnGraph n) g = 2 ^ g * (n + 2 - g) - 1 :=
  le_antisymm
    (goodNeighborDiagnosabilityMM_hcnGraph_le (by omega) hg₁ hg₂)
    (le_goodNeighborDiagnosabilityMM_hcnGraph hn hg₁ hg₂)

/-- Complete characterization of the `g`-good-neighbor diagnosability of `hcnGraph n` under the
`MM*` comparison model across all dimensions `2 ≤ n` and `1 ≤ g ≤ n - 1`: equal to `4` when
`n = 2` (forcing `g = 1`), and `2 ^ g * (n + 2 - g) - 1` for all `3 ≤ n`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_all {n g : ℕ} (hn : 2 ≤ n) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ n - 1) :
    goodNeighborDiagnosabilityMM (hcnGraph n) g =
      if n = 2 then 4 else 2 ^ g * (n + 2 - g) - 1 := by
  split_ifs with hn2
  · subst hn2
    obtain rfl : g = 1 := by omega
    exact goodNeighborDiagnosabilityMM_hcnGraph_two_one
  · exact goodNeighborDiagnosabilityMM_hcnGraph (by omega) hg₁ hg₂

/-! ### 5. Concrete evaluations on $\mathrm{HCN}_2$, $\mathrm{HCN}_3$, and $\mathrm{HCN}_4$ -/

/-- Exact `1`-good-neighbor diagnosability of `hcnGraph 3` under the `MM*` model: `t_1(HCN_3) = 7`.
-/
theorem goodNeighborDiagnosabilityMM_hcnGraph_three_one :
    goodNeighborDiagnosabilityMM (hcnGraph 3) 1 = 7 := by
  simpa using goodNeighborDiagnosabilityMM_hcnGraph (n := 3) (g := 1)
    (by decide) (by decide) (by decide)

/-- Exact `2`-good-neighbor diagnosability of `hcnGraph 3` under the `MM*` model:
`t_2(HCN_3) = 11`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_three_two :
    goodNeighborDiagnosabilityMM (hcnGraph 3) 2 = 11 := by
  simpa using goodNeighborDiagnosabilityMM_hcnGraph (n := 3) (g := 2)
    (by decide) (by decide) (by decide)

/-- Exact `3`-good-neighbor diagnosability of `hcnGraph 4` under the `MM*` model:
`t_3(HCN_4) = 23`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_four_three :
    goodNeighborDiagnosabilityMM (hcnGraph 4) 3 = 23 := by
  simpa using goodNeighborDiagnosabilityMM_hcnGraph (n := 4) (g := 3)
    (by decide) (by decide) (by decide)

/-- Combined intended-domain witness verifying the `MM*` `g`-good-neighbor diagnosability values
`t_1(HCN_2) = 4`, `t_1(HCN_3) = 7`, `t_2(HCN_3) = 11`, and `t_3(HCN_4) = 23`. -/
theorem goodNeighborDiagnosabilityMM_hcnGraph_witness :
    goodNeighborDiagnosabilityMM (hcnGraph 2) 1 = 4 ∧
      goodNeighborDiagnosabilityMM (hcnGraph 3) 1 = 7 ∧
      goodNeighborDiagnosabilityMM (hcnGraph 3) 2 = 11 ∧
      goodNeighborDiagnosabilityMM (hcnGraph 4) 3 = 23 :=
  ⟨goodNeighborDiagnosabilityMM_hcnGraph_two_one,
    goodNeighborDiagnosabilityMM_hcnGraph_three_one,
    goodNeighborDiagnosabilityMM_hcnGraph_three_two,
    goodNeighborDiagnosabilityMM_hcnGraph_four_three⟩

end Papers.arxiv_1812_00004

end
