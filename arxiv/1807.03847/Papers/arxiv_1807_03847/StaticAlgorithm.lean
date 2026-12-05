module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Elisabetta
   Bergamini, Oded Green, David A. Bader, Henning Meyerhenke, "Scalable Katz Ranking Computation
   in Large Static and Dynamic Graphs", arXiv:1807.03847, https://arxiv.org/abs/1807.03847.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03847.Bounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort

/-!
# Static Top-k Katz Ranking Algorithm (Algorithm 1)

Formalization of Section 3.2 and Algorithm 1 of *Scalable Katz Ranking
Computation in Large Static and Dynamic Graphs* (`arXiv:1807.03847`).

## Main definitions

* `sortByDesc`, `IsPartialSortDesc`, `kthThreshold`: decreasing ordering of active nodes by lower
  bound `ℓ_r`, general partial-sort specification, and the `k`-th highest lower bound `ℓ_r(M[k])`.
* `deactivateStep`, `adjacentEpsSeparated`, `convergedCheck`: active-set deactivation and top-`k`
  convergence test (`converged()` in Algorithm 1).
* `StaticState`, `staticInit`, `staticComputeStep`, `staticStep`, `staticIter`, `staticIterFrom`:
  iterative state and transition of Algorithm 1 (supporting both directed and undirected lower
  bounds, and continuation from an arbitrary round/active set for Algorithm 2).

## Main results

* `le_kthThreshold_of_exists_subset`, `kthThreshold_eq_of_isPartialSortDesc`: pigeonhole
  characterization and partial-sort invariance of `kthThreshold`.
* `isEpsSeparated_of_adjacentEpsSeparated`: checking adjacent pairs in decreasing `ℓ_r` order
  implies all-pairs `ε`-separation among the top-`k` active nodes.
* `staticIterFrom_walk_eq`, `staticIterFrom_partialScore_eq`, `staticIterFrom_lower_eq`,
  `staticIterFrom_upper_eq`: exact correspondence between the iterative loop and `walkCount`,
  `partialKatz`, `lowerBound`/`undirectedLowerBound`, and `upperBound`.
* `staticIterFrom_deactivated_invariant`, `staticIter_deactivated_invariant`: persistence of
  deactivated nodes across iterations via Lemma 2.
* `staticIterFrom_converged_sound`, `staticIter_converged_sound`: top-`k` Katz ranking soundness
  upon convergence of Algorithm 1.
* `staticIterFrom_terminates`, `staticIter_terminates`: guaranteed finite termination of
  Algorithm 1 for every `ε > 0`, `0 ≤ α`, and `α · deg_max < 1`.
* `staticComputeStep_edgeWork`: per-iteration edge relaxation count equals `|E| = arcCount G`.
-/

public section

namespace Papers.arxiv_1807_03847

section SortingAndDeactivation

variable {V : Type*}

/-- Sort the elements of a finite set `M` in non-increasing order of `ℓ : V → ℝ`. -/
noncomputable def sortByDesc (ℓ : V → ℝ) (M : Finset V) : List V :=
  let _ := Classical.decRel (fun a b : V ↦ ℓ b ≤ ℓ a)
  M.toList.mergeSort (fun a b ↦ decide (ℓ b ≤ ℓ a))

/-- `sortByDesc ℓ M` is a permutation of `M.toList`. -/
theorem sortByDesc_perm (ℓ : V → ℝ) (M : Finset V) :
    (sortByDesc ℓ M).Perm M.toList := by
  unfold sortByDesc
  dsimp only
  exact List.mergeSort_perm M.toList _

/-- `sortByDesc ℓ M` contains no duplicates. -/
theorem sortByDesc_nodup (ℓ : V → ℝ) (M : Finset V) : (sortByDesc ℓ M).Nodup :=
  (sortByDesc_perm ℓ M).nodup_iff.mpr M.nodup_toList

/-- The length of `sortByDesc ℓ M` equals `M.card`. -/
@[simp]
theorem sortByDesc_length (ℓ : V → ℝ) (M : Finset V) : (sortByDesc ℓ M).length = M.card := by
  rw [(sortByDesc_perm ℓ M).length_eq, Finset.length_toList]

/-- Membership in `sortByDesc ℓ M` coincides with membership in `M`. -/
@[simp]
theorem mem_sortByDesc {ℓ : V → ℝ} {M : Finset V} {v : V} :
    v ∈ sortByDesc ℓ M ↔ v ∈ M := by
  rw [(sortByDesc_perm ℓ M).mem_iff, Finset.mem_toList]

/-- `sortByDesc ℓ M` is pairwise non-increasing with respect to `ℓ`. -/
theorem sortByDesc_pairwise (ℓ : V → ℝ) (M : Finset V) :
    (sortByDesc ℓ M).Pairwise (fun a b ↦ ℓ b ≤ ℓ a) := by
  unfold sortByDesc
  dsimp only
  have hle : ∀ a b : V, decide (ℓ b ≤ ℓ a) = true ↔ ℓ b ≤ ℓ a := fun a b ↦ by
    simp
  have htrans : ∀ a b c : V,
      decide (ℓ b ≤ ℓ a) = true → decide (ℓ c ≤ ℓ b) = true → decide (ℓ c ≤ ℓ a) = true := by
    intro a b c hab hbc
    rw [hle] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ a b : V,
      (decide (ℓ b ≤ ℓ a) || decide (ℓ a ≤ ℓ b)) = true := by
    intro a b
    rw [Bool.or_eq_true, hle, hle]
    exact le_total (ℓ b) (ℓ a)
  have hp := List.pairwise_mergeSort (le := fun a b : V ↦ decide (ℓ b ≤ ℓ a))
    htrans htotal M.toList
  exact hp.imp fun h ↦ (hle _ _).mp h

/-- Indexing monotonicity of `sortByDesc ℓ M`: if `i ≤ j`, then `ℓ L[j] ≤ ℓ L[i]`. -/
theorem sortByDesc_antitone_getElem (ℓ : V → ℝ) (M : Finset V) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (sortByDesc ℓ M).length) :
    ℓ ((sortByDesc ℓ M)[j]) ≤ ℓ ((sortByDesc ℓ M)[i]'(lt_of_le_of_lt hij hj)) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (sortByDesc_pairwise ℓ M) i j
      (lt_of_lt_of_le hlt hj.le) hj hlt

/-- General specification of `partialSort(M, k, ℓ, decreasing)` in Algorithm 1: `L` is a
duplicate-free list of the elements of `M` whose first `min k |M|` elements are ordered by
decreasing `ℓ` and dominate all later elements of `L`. -/
def IsPartialSortDesc (ℓ : V → ℝ) (M : Finset V) (k : ℕ) (L : List V) : Prop :=
  L.Nodup ∧ (∀ v : V, v ∈ L ↔ v ∈ M) ∧
    ∀ ⦃i j : ℕ⦄ (hi : i < min k L.length) (hj : j < L.length), i ≤ j →
      ℓ (L[j]) ≤ ℓ (L[i]'(lt_of_lt_of_le hi (min_le_right _ _)))

/-- `sortByDesc ℓ M` satisfies `IsPartialSortDesc ℓ M k` for every `k : ℕ`. -/
theorem isPartialSortDesc_sortByDesc (ℓ : V → ℝ) (M : Finset V) (k : ℕ) :
    IsPartialSortDesc ℓ M k (sortByDesc ℓ M) := by
  refine ⟨sortByDesc_nodup ℓ M, fun _ ↦ mem_sortByDesc, fun i j hi hj hij ↦ ?_⟩
  exact sortByDesc_antitone_getElem ℓ M hij hj

/-- The `k`-th highest value `ℓ(M[k])` (1-indexed) among active nodes `M` when `1 ≤ k ≤ |M|`
(and `0` outside that range). -/
noncomputable def kthThreshold (ℓ : V → ℝ) (M : Finset V) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ (sortByDesc ℓ M).length then
    ℓ ((sortByDesc ℓ M)[k - 1]'(by omega))
  else
    0

/-- Formula for `kthThreshold` in range `1 ≤ k ≤ M.card`. -/
theorem kthThreshold_eq_getElem (ℓ : V → ℝ) (M : Finset V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ M.card) :
    kthThreshold ℓ M k =
      ℓ ((sortByDesc ℓ M)[k - 1]'(by rw [sortByDesc_length]; omega)) := by
  unfold kthThreshold
  simp [hk1, hk2]

/-- **Pigeonhole characterization of the `k`-th threshold**: for any list `L` satisfying
`IsPartialSortDesc ℓ M k L` with `1 ≤ k ≤ M.card`, if `M` contains a `k`-element subset `T` on
which `c ≤ ℓ`, then `c ≤ ℓ(L[k - 1])`. -/
theorem le_getElem_of_isPartialSortDesc_of_exists_subset {ℓ : V → ℝ} {M T : Finset V}
    {k : ℕ} {c : ℝ} {L : List V} (hL : IsPartialSortDesc ℓ M k L) (hk1 : 1 ≤ k)
    (hTM : T ⊆ M) (hTcard : T.card = k) (hc : ∀ y ∈ T, c ≤ ℓ y) :
    c ≤ ℓ (L[k - 1]'(by
      have hlen : L.length = M.card := by
        classical
        have h1 : L.toFinset = M := by ext v; simp [hL.2.1]
        rw [← h1, List.toFinset_card_of_nodup hL.1]
      have hkm : k ≤ M.card := hTcard ▸ Finset.card_le_card hTM
      omega)) := by
  classical
  have hlen : L.length = M.card := by
    have h1 : L.toFinset = M := by ext v; simp [hL.2.1]
    rw [← h1, List.toFinset_card_of_nodup hL.1]
  have hkm : k ≤ M.card := hTcard ▸ Finset.card_le_card hTM
  have hkL : k - 1 < L.length := by omega
  by_contra hlt
  push Not at hlt
  have hsub : T ⊆ (L.take (k - 1)).toFinset := by
    intro y hy
    have hyL : y ∈ L := (hL.2.1 y).mpr (hTM hy)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
    have hjlt : j < k - 1 := by
      by_contra hge
      have hle : ℓ (L[j]) ≤ ℓ (L[k - 1]'hkL) :=
        hL.2.2 (by omega) hj (by omega)
      linarith [hc L[j] hy]
    rw [List.mem_toFinset]
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
  have hcard_le : T.card ≤ (L.take (k - 1)).toFinset.card := Finset.card_le_card hsub
  have htake_le : (L.take (k - 1)).toFinset.card ≤ k - 1 := by
    calc (L.take (k - 1)).toFinset.card
        ≤ (L.take (k - 1)).length := List.toFinset_card_le _
      _ ≤ k - 1 := List.length_take_le _ _
  omega

/-- **Pigeonhole lower bound for `kthThreshold`**: if `M` contains a `k`-element subset `T`
(`k ≥ 1`) with `∀ y ∈ T, c ≤ ℓ y`, then `c ≤ kthThreshold ℓ M k`. -/
theorem le_kthThreshold_of_exists_subset {ℓ : V → ℝ} {M T : Finset V} {k : ℕ} {c : ℝ}
    (hk1 : 1 ≤ k) (hTM : T ⊆ M) (hTcard : T.card = k) (hc : ∀ y ∈ T, c ≤ ℓ y) :
    c ≤ kthThreshold ℓ M k := by
  have hk2 : k ≤ M.card := hTcard ▸ Finset.card_le_card hTM
  rw [kthThreshold_eq_getElem ℓ M hk1 hk2]
  exact le_getElem_of_isPartialSortDesc_of_exists_subset
    (isPartialSortDesc_sortByDesc ℓ M k) hk1 hTM hTcard hc

/-- Every partial sort `L` of `M` yields the exact same `k`-th threshold `kthThreshold ℓ M k`. -/
theorem kthThreshold_eq_of_isPartialSortDesc {ℓ : V → ℝ} {M : Finset V} {k : ℕ} {L : List V}
    (hL : IsPartialSortDesc ℓ M k L) (hk1 : 1 ≤ k) (hk2 : k ≤ M.card) :
    ℓ (L[k - 1]'(by
      classical
      have h1 : L.toFinset = M := by ext v; simp [hL.2.1]
      have hlen : L.length = M.card := by rw [← h1, List.toFinset_card_of_nodup hL.1]
      omega)) = kthThreshold ℓ M k := by
  classical
  have h1 : L.toFinset = M := by ext v; simp [hL.2.1]
  have hlen : L.length = M.card := by rw [← h1, List.toFinset_card_of_nodup hL.1]
  have hkL : k - 1 < L.length := by omega
  apply le_antisymm
  · let T : Finset V := (L.take k).toFinset
    have hTM : T ⊆ M := fun v hv ↦ (hL.2.1 v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hTcard : T.card = k := by
      rw [List.toFinset_card_of_nodup (hL.1.sublist (List.take_sublist k L)), List.length_take,
        min_eq_left (by omega)]
    have hTc : ∀ y ∈ T, ℓ (L[k - 1]'hkL) ≤ ℓ y := fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
      have hj' : j < k := by rw [List.length_take] at hj; omega
      have hget : (L.take k)[j]'hj = L[j]'(by omega) := List.getElem_take
      rw [hget]
      exact hL.2.2 (by omega) hkL (by omega)
    exact le_kthThreshold_of_exists_subset hk1 hTM hTcard hTc
  · let L₀ := sortByDesc ℓ M
    let T₀ : Finset V := (L₀.take k).toFinset
    have hT₀M : T₀ ⊆ M := fun v hv ↦
      mem_sortByDesc.mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hT₀card : T₀.card = k := by
      rw [List.toFinset_card_of_nodup ((sortByDesc_nodup ℓ M).sublist (List.take_sublist k L₀)),
        List.length_take, sortByDesc_length, min_eq_left hk2]
    have hT₀c : ∀ y ∈ T₀, kthThreshold ℓ M k ≤ ℓ y := fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
      have hj' : j < k := by rw [List.length_take, sortByDesc_length] at hj; omega
      have hget : (L₀.take k)[j]'hj = L₀[j]'(by rw [sortByDesc_length]; omega) := List.getElem_take
      rw [hget, kthThreshold_eq_getElem ℓ M hk1 hk2]
      exact sortByDesc_antitone_getElem ℓ M (by omega) (by rw [sortByDesc_length]; omega)
    exact le_getElem_of_isPartialSortDesc_of_exists_subset hL hk1 hT₀M hT₀card hT₀c

/-- Active-set deactivation step in Algorithm 1 (, lines 512–517):
keeps the top-`k` nodes of `M` (sorted by decreasing `ℓ`) and deactivates every node `v` beyond
position `k` satisfying `u(v) - ε < ℓ(M[k])`. -/
noncomputable def deactivateStep (ℓ u : V → ℝ) (ε : ℝ) (k : ℕ) (M : Finset V) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun v : V ↦ ¬ (u v - ε < kthThreshold ℓ M k))
  if k = 0 then
    ∅
  else if k ≤ M.card then
    ((sortByDesc ℓ M).take k).toFinset ∪
      ((sortByDesc ℓ M).drop k).toFinset.filter (fun v ↦ ¬ (u v - ε < kthThreshold ℓ M k))
  else
    M

/-- Membership characterization of `deactivateStep` in the active regime `1 ≤ k ≤ M.card`. -/
theorem mem_deactivateStep_iff {ℓ u : V → ℝ} {ε : ℝ} {k : ℕ} {M : Finset V}
    (hk1 : 1 ≤ k) (hkm : k ≤ M.card) {v : V} :
    v ∈ deactivateStep ℓ u ε k M ↔
      v ∈ (sortByDesc ℓ M).take k ∨
        (v ∈ (sortByDesc ℓ M).drop k ∧ ¬ (u v - ε < kthThreshold ℓ M k)) := by
  unfold deactivateStep
  dsimp only
  have hk0 : k ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim)]
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter]

/-- `deactivateStep` always returns a subset of the previous active set `M`. -/
theorem deactivateStep_subset (ℓ u : V → ℝ) (ε : ℝ) (k : ℕ) (M : Finset V) :
    deactivateStep ℓ u ε k M ⊆ M := by
  by_cases hk0 : k = 0
  · subst hk0
    unfold deactivateStep
    simp
  · by_cases hkm : k ≤ M.card
    · intro v hv
      rcases (mem_deactivateStep_iff (Nat.pos_of_ne_zero hk0) hkm).mp hv with hv1 | ⟨hv2, _⟩
      · exact mem_sortByDesc.mp (List.mem_of_mem_take hv1)
      · exact mem_sortByDesc.mp (List.mem_of_mem_drop hv2)
    · unfold deactivateStep
      simp only [hk0, hkm, ↓reduceIte]
      exact Finset.Subset.rfl

/-- The top-`k` nodes of `sortByDesc ℓ M` always survive `deactivateStep`. -/
theorem take_toFinset_subset_deactivateStep [DecidableEq V] (ℓ u : V → ℝ) (ε : ℝ) {k : ℕ}
    {M : Finset V} (hk1 : 1 ≤ k) (hkm : k ≤ M.card) :
    ((sortByDesc ℓ M).take k).toFinset ⊆ deactivateStep ℓ u ε k M := fun _ hv ↦
  (mem_deactivateStep_iff hk1 hkm).mpr (Or.inl (List.mem_toFinset.mp hv))

/-- Whenever `k ≤ M.card`, `deactivateStep` retains at least `k` active nodes. -/
theorem le_card_deactivateStep (ℓ u : V → ℝ) (ε : ℝ) {k : ℕ} {M : Finset V}
    (hkm : k ≤ M.card) : k ≤ (deactivateStep ℓ u ε k M).card := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact Nat.zero_le _
  · have hsub := take_toFinset_subset_deactivateStep ℓ u ε hk1 hkm
    have hcard : ((sortByDesc ℓ M).take k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup ((sortByDesc_nodup ℓ M).sublist (List.take_sublist k _)),
        List.length_take, sortByDesc_length, min_eq_left hkm]
    calc k = ((sortByDesc ℓ M).take k).toFinset.card := hcard.symm
      _ ≤ (deactivateStep ℓ u ε k M).card := Finset.card_le_card hsub

/-- Any node removed from `M` by `deactivateStep` (for `1 ≤ k ≤ M.card`) satisfies
`u(v) - ε < kthThreshold ℓ M k`. -/
theorem upper_sub_eps_lt_of_not_mem_deactivateStep {ℓ u : V → ℝ} {ε : ℝ} {k : ℕ} {M : Finset V}
    (hk1 : 1 ≤ k) (hkm : k ≤ M.card) {v : V} (hvM : v ∈ M)
    (hvNot : v ∉ deactivateStep ℓ u ε k M) :
    u v - ε < kthThreshold ℓ M k := by
  have hvL : v ∈ sortByDesc ℓ M := mem_sortByDesc.mpr hvM
  rw [← List.take_append_drop k (sortByDesc ℓ M), List.mem_append] at hvL
  rcases hvL with htake | hdrop
  · exact (hvNot ((mem_deactivateStep_iff hk1 hkm).mpr (Or.inl htake))).elim
  · by_contra hge
    exact hvNot ((mem_deactivateStep_iff hk1 hkm).mpr (Or.inr ⟨hdrop, hge⟩))

/-- If `ScoreCriterion ℓ u ε` holds, then `deactivateStep` leaves at most `k` active nodes. -/
theorem card_deactivateStep_le_of_scoreCriterion {ℓ u : V → ℝ} {ε : ℝ} (k : ℕ) (M : Finset V)
    (hsc : ScoreCriterion ℓ u ε) : (deactivateStep ℓ u ε k M).card ≤ k := by
  classical
  have hsc' := scoreCriterion_iff.mp hsc
  by_cases hk0 : k = 0
  · subst hk0
    unfold deactivateStep
    simp
  · by_cases hkm : k ≤ M.card
    · have hsub : deactivateStep ℓ u ε k M ⊆ ((sortByDesc ℓ M).take k).toFinset := by
        intro v hv
        rcases (mem_deactivateStep_iff (Nat.pos_of_ne_zero hk0) hkm).mp hv with htake | ⟨hdrop, hge⟩
        · exact List.mem_toFinset.mpr htake
        · exfalso
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hdrop
          have hlen : k + j < (sortByDesc ℓ M).length := by
            rw [List.length_drop] at hj; omega
          have hget : ((sortByDesc ℓ M).drop k)[j]'hj = (sortByDesc ℓ M)[k + j]'hlen :=
            List.getElem_drop
          rw [hget, kthThreshold_eq_getElem ℓ M (Nat.pos_of_ne_zero hk0) hkm] at hge
          have hle := sortByDesc_antitone_getElem ℓ M (i := k - 1) (j := k + j) (by omega) hlen
          have hgap := hsc' ((sortByDesc ℓ M)[k + j]'hlen)
          exact hge (by linarith)
      calc (deactivateStep ℓ u ε k M).card
          ≤ ((sortByDesc ℓ M).take k).toFinset.card := Finset.card_le_card hsub
        _ ≤ ((sortByDesc ℓ M).take k).length := List.toFinset_card_le _
        _ ≤ k := List.length_take_le _ _
    · unfold deactivateStep
      simp only [hk0, hkm, ↓reduceIte]
      omega

/-- Adjacent-pair `ε`-separation check from Algorithm 1 (lines 521–525):
for every `i` with `i + 1 < min L.length k`, `u(L[i + 1]) - ε < ℓ(L[i])`. -/
def adjacentEpsSeparated (ℓ u : V → ℝ) (ε : ℝ) (L : List V) (k : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < min L.length k),
    IsEpsSeparated ℓ u ε (L[i]'(by omega)) (L[i + 1]'(by omega))

/-- **Adjacent-to-all-pairs lemma**: in a list sorted by decreasing `ℓ`, checking adjacent pairs
(lines 521–525 of Algorithm 1) implies `ε`-separation for ALL ordered pairs `i < j < min |L| k`. -/
theorem isEpsSeparated_of_adjacentEpsSeparated {ℓ u : V → ℝ} {ε : ℝ} {M : Finset V} {k : ℕ}
    (hadj : adjacentEpsSeparated ℓ u ε (sortByDesc ℓ M) k)
    {i j : ℕ} (hij : i < j) (hj : j < min (sortByDesc ℓ M).length k) :
    IsEpsSeparated ℓ u ε
      ((sortByDesc ℓ M)[i]'(by omega)) ((sortByDesc ℓ M)[j]'(by omega)) := by
  have hj1 : j - 1 + 1 < min (sortByDesc ℓ M).length k := by omega
  have hstep : IsEpsSeparated ℓ u ε
      ((sortByDesc ℓ M)[j - 1]'(by omega)) ((sortByDesc ℓ M)[j - 1 + 1]'(by omega)) :=
    hadj (j - 1) hj1
  have hle : ℓ ((sortByDesc ℓ M)[j - 1]'(by omega)) ≤ ℓ ((sortByDesc ℓ M)[i]'(by omega)) :=
    sortByDesc_antitone_getElem ℓ M (by omega) (by omega)
  have heq : (sortByDesc ℓ M)[j - 1 + 1]'(by omega) = (sortByDesc ℓ M)[j]'(by omega) := by
    congr 1; omega
  rw [heq] at hstep
  rw [isEpsSeparated_iff] at hstep ⊢
  linarith

/-- The `converged()` predicate of Algorithm 1 (, lines 511–527):
after deactivating nodes from `M`, at most `k` nodes remain active and the sorted active list is
adjacently `ε`-separated. -/
def convergedCheck (ℓ u : V → ℝ) (ε : ℝ) (k : ℕ) (M : Finset V) : Prop :=
  let M' := deactivateStep ℓ u ε k M
  M'.card ≤ k ∧ adjacentEpsSeparated ℓ u ε (sortByDesc ℓ M') k

/-- `ScoreCriterion ℓ u ε` guarantees `convergedCheck ℓ u ε k M` for any active set `M`. -/
theorem convergedCheck_of_scoreCriterion {ℓ u : V → ℝ} {ε : ℝ} {k : ℕ} {M : Finset V}
    (hsc : ScoreCriterion ℓ u ε) : convergedCheck ℓ u ε k M := by
  have hsc' := scoreCriterion_iff.mp hsc
  refine ⟨card_deactivateStep_le_of_scoreCriterion k M hsc, fun i hi ↦ ?_⟩
  rw [isEpsSeparated_iff]
  have hle := sortByDesc_antitone_getElem ℓ (deactivateStep ℓ u ε k M)
    (i := i) (j := i + 1) (Nat.le_succ i) (by omega)
  have hgap := hsc' ((sortByDesc ℓ (deactivateStep ℓ u ε k M))[i + 1]'(by omega))
  linarith

end SortingAndDeactivation

section StaticAlgorithm

variable {V : Type*} [Fintype V]

/-- State of Algorithm 1 after `round` iterations: current walk counts `ω_r`,
partial Katz sums `c_r`, per-node lower/upper bounds `(ℓ_r, u_r)`, and active vertex set `M`. -/
@[ext]
structure StaticState (V : Type*) where
  /-- Current iteration counter `r`. -/
  round : ℕ
  /-- Current walk counts `ω_r(v)`. -/
  walk : V → ℕ
  /-- Current partial Katz sums `c_r(v)`. -/
  partialScore : V → ℝ
  /-- Current per-node lower bounds `ℓ_r(v)`. -/
  lower : V → ℝ
  /-- Current per-node upper bounds `u_r(v)`. -/
  upper : V → ℝ
  /-- Current set `M` of active nodes. -/
  active : Finset V

/-- Initial state of Algorithm 1 (lines 488–490): `r = 0`, `ω_0 ≡ 1`, `c_0 ≡ 0`, `M = V`. -/
def staticInit : StaticState V where
  round := 0
  walk := fun _ ↦ 1
  partialScore := fun _ ↦ 0
  lower := fun _ ↦ 0
  upper := fun _ ↦ 0
  active := Finset.univ

/-- Lower-bound formula selected by Algorithm 1 (lines 498–502): improved undirected bound when
`undirected = true`, directed partial sum when `undirected = false`. -/
noncomputable def selectLowerBound (G : Digraph V) (α : ℝ) (undirected : Bool) (r : ℕ) (v : V) :
    ℝ :=
  if undirected then undirectedLowerBound G α r v else lowerBound G α r v

/-- Evaluation of `selectLowerBound` for directed graphs (`undirected = false`). -/
@[simp]
theorem selectLowerBound_false (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    selectLowerBound G α false r v = lowerBound G α r v := by rfl

/-- Evaluation of `selectLowerBound` for undirected graphs (`undirected = true`). -/
@[simp]
theorem selectLowerBound_true (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    selectLowerBound G α true r v = undirectedLowerBound G α r v := by rfl

/-- Validity of `selectLowerBound G α undirected r v ≤ katzCentrality G α v` for `r ≥ 1`. -/
theorem selectLowerBound_le_katzCentrality (G : Digraph V) {α : ℝ} (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) {r : ℕ} (hr : 1 ≤ r) (v : V) :
    selectLowerBound G α undirected r v ≤ katzCentrality G α v := by
  unfold selectLowerBound
  cases undirected with
  | false => exact lowerBound_le_katzCentrality G hα0 hα r v
  | true => exact undirectedLowerBound_le_katzCentrality (hSymm rfl) hα0 hα hr v

/-- Monotonicity of `selectLowerBound` for `1 ≤ i ≤ j`. -/
theorem selectLowerBound_mono (G : Digraph V) {α : ℝ} (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (v : V) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    selectLowerBound G α undirected i v ≤ selectLowerBound G α undirected j v := by
  unfold selectLowerBound
  cases undirected with
  | false => exact lowerBound_mono G hα0 v hij
  | true => exact undirectedLowerBound_mono (hSymm rfl) hα0 v hi hij

/-- `lowerBound G α r v ≤ selectLowerBound G α undirected r v` whenever `0 ≤ α`. -/
theorem lowerBound_le_selectLowerBound (G : Digraph V) {α : ℝ} (undirected : Bool)
    (hα0 : 0 ≤ α) (r : ℕ) (v : V) :
    lowerBound G α r v ≤ selectLowerBound G α undirected r v := by
  unfold selectLowerBound
  cases undirected with
  | false => exact le_rfl
  | true => exact lowerBound_le_undirectedLowerBound G hα0 r v

/-- One arithmetic pass of the `while` loop body in Algorithm 1 (lines 492–504): increments `r`,
updates `ω_r(v) = ∑_{v → u ∈ E} ω_{r-1}(u)`, `c_r(v) = c_{r-1}(v) + α^r ω_r(v)`, `ℓ_r(v)`, and
`u_r(v)`. -/
noncomputable def staticComputeStep (G : Digraph V) (α : ℝ) (undirected : Bool)
    (st : StaticState V) : StaticState V :=
  let _ := Classical.decRel G.Adj
  let r' := st.round + 1
  let ω' : V → ℕ := fun v ↦ ∑ u ∈ outNeighbors G v, st.walk u
  let c' : V → ℝ := fun v ↦ st.partialScore v + α ^ r' * (ω' v : ℝ)
  let ℓ' : V → ℝ := fun v ↦ if undirected then c' v + α ^ (r' + 1) * (ω' v : ℝ) else c' v
  let u' : V → ℝ := fun v ↦ c' v + α ^ (r' + 1) * (ω' v : ℝ) * gamma G α
  { round := r'
    walk := ω'
    partialScore := c'
    lower := ℓ'
    upper := u'
    active := st.active }

/-- One full iteration of Algorithm 1: compute updated bounds for round `r + 1` and apply the
active-set deactivation step from `converged()`. -/
noncomputable def staticStep (G : Digraph V) (α ε : ℝ) (k : ℕ) (undirected : Bool)
    (st : StaticState V) : StaticState V :=
  let st' := staticComputeStep G α undirected st
  { st' with active := deactivateStep st'.lower st'.upper ε k st'.active }

/-- State of Algorithm 1 initialized at round `r₀` with exact walk counts/scores and active set
`M₀` (used both from `r₀ = 0, M₀ = V` in Algorithm 1 and after reactivation in Algorithm 2). -/
noncomputable def staticStateAt (G : Digraph V) (α : ℝ) (undirected : Bool)
    (r₀ : ℕ) (M₀ : Finset V) : StaticState V where
  round := r₀
  walk := walkCount G r₀
  partialScore := partialKatz G α r₀
  lower := selectLowerBound G α undirected r₀
  upper := upperBound G α r₀
  active := M₀

/-- Run `t` iterations of Algorithm 1 starting from `(r₀, M₀)`. -/
noncomputable def staticIterFrom (G : Digraph V) (α ε : ℝ) (k : ℕ) (undirected : Bool)
    (r₀ : ℕ) (M₀ : Finset V) : ℕ → StaticState V
  | 0 => staticStateAt G α undirected r₀ M₀
  | t + 1 => staticStep G α ε k undirected (staticIterFrom G α ε k undirected r₀ M₀ t)

/-- Run `t` iterations of Algorithm 1 from the standard initial state (`r₀ = 0`, `M₀ = V`). -/
noncomputable def staticIter (G : Digraph V) (α ε : ℝ) (k : ℕ) (undirected : Bool) (t : ℕ) :
    StaticState V :=
  staticIterFrom G α ε k undirected 0 Finset.univ t

/-- `staticIterFrom` preserves exact round, walk counts, partial sums, lower bounds, and upper
bounds at every step `t : ℕ`. -/
theorem staticIterFrom_bounds_eq (G : Digraph V) (α ε : ℝ) (k : ℕ) (undirected : Bool)
    (r₀ : ℕ) (M₀ : Finset V) :
    ∀ t : ℕ,
      let st := staticIterFrom G α ε k undirected r₀ M₀ t
      st.round = r₀ + t ∧
      st.walk = walkCount G (r₀ + t) ∧
      st.partialScore = partialKatz G α (r₀ + t) ∧
      st.lower = selectLowerBound G α undirected (r₀ + t) ∧
      st.upper = upperBound G α (r₀ + t)
  | 0 => by
    simp [staticIterFrom, staticStateAt]
  | t + 1 => by
    obtain ⟨hr, hw, hc, _, _⟩ := staticIterFrom_bounds_eq G α ε k undirected r₀ M₀ t
    classical
    simp only [staticIterFrom, staticStep, staticComputeStep, hr, hw, hc]
    have hround : r₀ + t + 1 = r₀ + (t + 1) := by omega
    have hwalk : (fun v ↦ ∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u) =
        walkCount G (r₀ + (t + 1)) := by
      funext v
      rw [← hround, walkCount_succ_eq_sum_outNeighbors]
    have hpart : (fun v ↦ partialKatz G α (r₀ + t) v +
        α ^ (r₀ + t + 1) * ((∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u : ℕ) : ℝ)) =
        partialKatz G α (r₀ + (t + 1)) := by
      funext v
      have hv : (∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u) = walkCount G (r₀ + (t + 1)) v :=
        congrFun hwalk v
      rw [hv, ← hround, partialKatz_succ]
    refine ⟨hround, hwalk, hpart, ?_, ?_⟩
    · funext v
      have hv : (∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u) = walkCount G (r₀ + (t + 1)) v :=
        congrFun hwalk v
      have hcv : partialKatz G α (r₀ + t) v +
          α ^ (r₀ + t + 1) * ((∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u : ℕ) : ℝ) =
          partialKatz G α (r₀ + (t + 1)) v := congrFun hpart v
      rw [hcv, hv, hround]
      unfold selectLowerBound
      cases undirected with
      | false => simp [lowerBound_eq_partialKatz]
      | true => simp [undirectedLowerBound_eq]
    · funext v
      have hv : (∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u) = walkCount G (r₀ + (t + 1)) v :=
        congrFun hwalk v
      have hcv : partialKatz G α (r₀ + t) v +
          α ^ (r₀ + t + 1) * ((∑ u ∈ outNeighbors G v, walkCount G (r₀ + t) u : ℕ) : ℝ) =
          partialKatz G α (r₀ + (t + 1)) v := congrFun hpart v
      rw [hcv, hv, hround, upperBound_eq_upperBoundWith, upperBoundWith_eq, gamma_eq]

/-- **Deactivation persistence invariant (Section 3.2, Algorithm 1)**:
assuming `1 ≤ k ≤ M₀.card`, every node initially outside `M₀` is `ε`-separated below
`kthThreshold ℓ_{r₀} M₀ k`, and bounds are monotone (from `r₀` onward), then at every subsequent
step `t : ℕ`, `k ≤ |M_t|` and every inactive node `x ∉ M_t` remains `ε`-separated below
`kthThreshold ℓ_{r₀+t} M_t k`. -/
theorem staticIterFrom_deactivated_invariant (G : Digraph V) {α ε : ℝ} {k : ℕ}
    (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1)
    {r₀ : ℕ} {M₀ : Finset V} (hk1 : 1 ≤ k) (hM₀ : k ≤ M₀.card)
    (hr₀ : r₀ = 0 → M₀ = Finset.univ)
    (hinit : ∀ x : V, x ∉ M₀ →
      upperBound G α r₀ x - ε < kthThreshold (selectLowerBound G α undirected r₀) M₀ k) :
    ∀ t : ℕ,
      let st := staticIterFrom G α ε k undirected r₀ M₀ t
      k ≤ st.active.card ∧
      ∀ x : V, x ∉ st.active →
        st.upper x - ε < kthThreshold st.lower st.active k
  | 0 => by
    simpa [staticIterFrom, staticStateAt] using And.intro hM₀ hinit
  | t + 1 => by
    classical
    obtain ⟨hcard_prev, hinv_prev⟩ :=
      staticIterFrom_deactivated_invariant G undirected hSymm hα0 hα hk1 hM₀ hr₀ hinit t
    obtain ⟨_, _, _, hℓ_prev, hu_prev⟩ :=
      staticIterFrom_bounds_eq G α ε k undirected r₀ M₀ t
    obtain ⟨_, _, _, hℓ_cur, hu_cur⟩ :=
      staticIterFrom_bounds_eq G α ε k undirected r₀ M₀ (t + 1)
    set stPrev := staticIterFrom G α ε k undirected r₀ M₀ t
    set stCur := staticIterFrom G α ε k undirected r₀ M₀ (t + 1)
    have hact_eq : stCur.active = deactivateStep stCur.lower stCur.upper ε k stPrev.active := by
      change (staticStep G α ε k undirected stPrev).active = _
      rfl
    have hcard_cur : k ≤ stCur.active.card := by
      rw [hact_eq]
      exact le_card_deactivateStep stCur.lower stCur.upper ε hcard_prev
    refine ⟨hcard_cur, fun x hx ↦ ?_⟩
    have hthresh_le : kthThreshold stCur.lower stPrev.active k ≤
        kthThreshold stCur.lower stCur.active k := by
      let T : Finset V := ((sortByDesc stCur.lower stPrev.active).take k).toFinset
      have hTsub : T ⊆ stCur.active := by
        rw [hact_eq]
        exact take_toFinset_subset_deactivateStep stCur.lower stCur.upper ε hk1 hcard_prev
      have hTcard : T.card = k := by
        rw [List.toFinset_card_of_nodup
            ((sortByDesc_nodup stCur.lower stPrev.active).sublist (List.take_sublist k _)),
          List.length_take, sortByDesc_length, min_eq_left hcard_prev]
      have hTc : ∀ y ∈ T, kthThreshold stCur.lower stPrev.active k ≤ stCur.lower y := fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
        have hj' : j < k := by rw [List.length_take, sortByDesc_length] at hj; omega
        have hget : ((sortByDesc stCur.lower stPrev.active).take k)[j]'hj =
            (sortByDesc stCur.lower stPrev.active)[j]'(by rw [sortByDesc_length]; omega) :=
          List.getElem_take
        rw [hget, kthThreshold_eq_getElem stCur.lower stPrev.active hk1 hcard_prev]
        exact sortByDesc_antitone_getElem stCur.lower stPrev.active (by omega)
          (by rw [sortByDesc_length]; omega)
      exact le_kthThreshold_of_exists_subset hk1 hTsub hTcard hTc
    by_cases hxPrev : x ∈ stPrev.active
    · rw [hact_eq] at hx
      have hlt := upper_sub_eps_lt_of_not_mem_deactivateStep hk1 hcard_prev hxPrev hx
      exact hlt.trans_le hthresh_le
    · have hrpos : 1 ≤ r₀ + t := by
        by_contra h0
        have hr0 : r₀ = 0 := by omega
        have ht0 : t = 0 := by omega
        subst ht0
        have hM : stPrev.active = Finset.univ := by
          change M₀ = Finset.univ
          exact hr₀ hr0
        exact hxPrev (hM ▸ Finset.mem_univ x)
      have hprev_lt : stPrev.upper x - ε < kthThreshold stPrev.lower stPrev.active k :=
        hinv_prev x hxPrev
      have hu_le : stCur.upper x ≤ stPrev.upper x := by
        rw [hu_cur, hu_prev]
        exact upperBound_anti G hα0 hα x (by omega)
      have hthresh_mono : kthThreshold stPrev.lower stPrev.active k ≤
          kthThreshold stCur.lower stPrev.active k := by
        let T₀ : Finset V := ((sortByDesc stPrev.lower stPrev.active).take k).toFinset
        have hT₀sub : T₀ ⊆ stPrev.active := fun y hy ↦
          mem_sortByDesc.mp (List.mem_of_mem_take (List.mem_toFinset.mp hy))
        have hT₀card : T₀.card = k := by
          rw [List.toFinset_card_of_nodup
              ((sortByDesc_nodup stPrev.lower stPrev.active).sublist (List.take_sublist k _)),
            List.length_take, sortByDesc_length, min_eq_left hcard_prev]
        have hT₀c : ∀ y ∈ T₀, kthThreshold stPrev.lower stPrev.active k ≤ stCur.lower y := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
          have hj' : j < k := by rw [List.length_take, sortByDesc_length] at hj; omega
          have hget : ((sortByDesc stPrev.lower stPrev.active).take k)[j]'hj =
              (sortByDesc stPrev.lower stPrev.active)[j]'(by rw [sortByDesc_length]; omega) :=
            List.getElem_take
          let y' : V := (sortByDesc stPrev.lower stPrev.active)[j]'(by
            rw [sortByDesc_length]; omega)
          have hle1 : kthThreshold stPrev.lower stPrev.active k ≤ stPrev.lower y' := by
            rw [kthThreshold_eq_getElem stPrev.lower stPrev.active hk1 hcard_prev]
            exact sortByDesc_antitone_getElem stPrev.lower stPrev.active (by omega)
              (by rw [sortByDesc_length]; omega)
          rw [hget]
          have hle2 : stPrev.lower y' ≤ stCur.lower y' := by
            rw [hℓ_prev, hℓ_cur]
            exact selectLowerBound_mono G undirected hSymm hα0 y' hrpos (by omega)
          exact hle1.trans hle2
        exact le_kthThreshold_of_exists_subset hk1 hT₀sub hT₀card hT₀c
      linarith

/-- Specialization of `staticIterFrom_deactivated_invariant` to the standard Algorithm 1 start
(`r₀ = 0`, `M₀ = V`). -/
theorem staticIter_deactivated_invariant (G : Digraph V) {α ε : ℝ} {k : ℕ}
    (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1)
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) (t : ℕ) :
    let st := staticIter G α ε k undirected t
    k ≤ st.active.card ∧
    ∀ x : V, x ∉ st.active →
      st.upper x - ε < kthThreshold st.lower st.active k :=
  staticIterFrom_deactivated_invariant G undirected hSymm hα0 hα hk1
    (by simpa using hkV) (fun _ ↦ rfl) (fun x hx ↦ (hx (Finset.mem_univ x)).elim) t

/-- **Soundness of Algorithm 1 upon convergence** (Section 3.2, ):
whenever `convergedCheck` holds at step `t` (with `r₀ + t ≥ 1` and `1 ≤ k ≤ M₀.card`), the
sorted active list `L = sortByDesc st.lower (deactivateStep ...)` has length `k`, every ordered
pair in `L` is `ε`-separated, every element of `L` is `ε`-separated ahead of every vertex outside
`L`, and hence `L` is a valid `ε`-approximate top-`k` Katz ranking of `G`. -/
theorem staticIterFrom_converged_sound (G : Digraph V) {α ε : ℝ} {k : ℕ}
    (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1)
    {r₀ : ℕ} {M₀ : Finset V} (hk1 : 1 ≤ k) (hM₀ : k ≤ M₀.card)
    (hr₀ : r₀ = 0 → M₀ = Finset.univ)
    (hinit : ∀ x : V, x ∉ M₀ →
      upperBound G α r₀ x - ε < kthThreshold (selectLowerBound G α undirected r₀) M₀ k)
    {t : ℕ} (hrt : 1 ≤ r₀ + t)
    (hconv : convergedCheck (staticIterFrom G α ε k undirected r₀ M₀ t).lower
      (staticIterFrom G α ε k undirected r₀ M₀ t).upper ε k
      (staticIterFrom G α ε k undirected r₀ M₀ t).active) :
    let st := staticIterFrom G α ε k undirected r₀ M₀ t
    let M' := deactivateStep st.lower st.upper ε k st.active
    let L := sortByDesc st.lower M'
    L.Nodup ∧ L.length = k ∧
    (∀ ⦃i j : ℕ⦄ (hij : i < j) (hj : j < L.length),
      IsEpsSeparated st.lower st.upper ε (L[i]'(lt_trans hij hj)) (L[j]'hj) ∧
      katzCentrality G α (L[j]'hj) < katzCentrality G α (L[i]'(lt_trans hij hj)) + ε) ∧
    (∀ ⦃i : ℕ⦄ (hi : i < L.length) ⦃x : V⦄, x ∉ L →
      IsEpsSeparated st.lower st.upper ε (L[i]'hi) x ∧
      katzCentrality G α x < katzCentrality G α (L[i]'hi) + ε) := by
  classical
  obtain ⟨_, _, _, hℓ, hu⟩ := staticIterFrom_bounds_eq G α ε k undirected r₀ M₀ t
  obtain ⟨hcard_ge, hinv⟩ :=
    staticIterFrom_deactivated_invariant G undirected hSymm hα0 hα hk1 hM₀ hr₀ hinit t
  set st := staticIterFrom G α ε k undirected r₀ M₀ t
  set M' := deactivateStep st.lower st.upper ε k st.active
  set L := sortByDesc st.lower M'
  have hM'ge : k ≤ M'.card := le_card_deactivateStep st.lower st.upper ε hcard_ge
  have hM'eq : M'.card = k := le_antisymm hconv.1 hM'ge
  have hLlen : L.length = k := by rw [sortByDesc_length, hM'eq]
  have hℓ_valid : ∀ v : V, st.lower v ≤ katzCentrality G α v := fun v ↦ by
    rw [hℓ]
    exact selectLowerBound_le_katzCentrality G undirected hSymm hα0 hα hrt v
  have hu_valid : ∀ v : V, katzCentrality G α v ≤ st.upper v := fun v ↦ by
    rw [hu]
    exact katzCentrality_le_upperBound G hα0 hα (r₀ + t) v
  refine ⟨sortByDesc_nodup st.lower M', hLlen, ?_, ?_⟩
  · intro i j hij hj
    have hjmin : j < min L.length k := by
      rw [hLlen, min_self]
      exact hLlen ▸ hj
    have hsep : IsEpsSeparated st.lower st.upper ε (L[i]'(lt_trans hij hj)) (L[j]'hj) :=
      isEpsSeparated_of_adjacentEpsSeparated hconv.2 hij hjmin
    have hkatz := score_sub_lt_of_isEpsSeparated (hℓ_valid _) (hu_valid _) hsep
    exact ⟨hsep, by linarith⟩
  · intro i hi x hxL
    have hxM' : x ∉ M' := fun h ↦ hxL (mem_sortByDesc.mpr h)
    have hthresh_le : kthThreshold st.lower st.active k ≤ kthThreshold st.lower M' k := by
      let T : Finset V := ((sortByDesc st.lower st.active).take k).toFinset
      have hTsub : T ⊆ M' :=
        take_toFinset_subset_deactivateStep st.lower st.upper ε hk1 hcard_ge
      have hTcard : T.card = k := by
        rw [List.toFinset_card_of_nodup
            ((sortByDesc_nodup st.lower st.active).sublist (List.take_sublist k _)),
          List.length_take, sortByDesc_length, min_eq_left hcard_ge]
      have hTc : ∀ y ∈ T, kthThreshold st.lower st.active k ≤ st.lower y := fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
        have hj' : j < k := by rw [List.length_take, sortByDesc_length] at hj; omega
        have hget : ((sortByDesc st.lower st.active).take k)[j]'hj =
            (sortByDesc st.lower st.active)[j]'(by rw [sortByDesc_length]; omega) :=
          List.getElem_take
        rw [hget, kthThreshold_eq_getElem st.lower st.active hk1 hcard_ge]
        exact sortByDesc_antitone_getElem st.lower st.active (by omega)
          (by rw [sortByDesc_length]; omega)
      exact le_kthThreshold_of_exists_subset hk1 hTsub hTcard hTc
    have hx_lt : st.upper x - ε < kthThreshold st.lower st.active k := by
      by_cases hxA : x ∈ st.active
      · exact upper_sub_eps_lt_of_not_mem_deactivateStep hk1 hcard_ge hxA hxM'
      · exact hinv x hxA
    have hik : i < k := hLlen ▸ hi
    have hLi_ge : kthThreshold st.lower M' k ≤ st.lower (L[i]'hi) := by
      rw [kthThreshold_eq_getElem st.lower M' hk1 hM'ge]
      exact sortByDesc_antitone_getElem st.lower M' (by omega)
        (by rw [sortByDesc_length]; omega)
    have hsep : IsEpsSeparated st.lower st.upper ε (L[i]'hi) x := by
      rw [isEpsSeparated_iff]
      linarith
    have hkatz := score_sub_lt_of_isEpsSeparated (hℓ_valid _) (hu_valid _) hsep
    exact ⟨hsep, by linarith⟩

/-- **Soundness of static Algorithm 1** starting from `r₀ = 0, M₀ = V`. -/
theorem staticIter_converged_sound (G : Digraph V) {α ε : ℝ} {k : ℕ}
    (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1)
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) {t : ℕ} (ht : 1 ≤ t)
    (hconv : convergedCheck (staticIter G α ε k undirected t).lower
      (staticIter G α ε k undirected t).upper ε k
      (staticIter G α ε k undirected t).active) :
    let st := staticIter G α ε k undirected t
    let M' := deactivateStep st.lower st.upper ε k st.active
    let L := sortByDesc st.lower M'
    L.Nodup ∧ L.length = k ∧
    (∀ ⦃i j : ℕ⦄ (hij : i < j) (hj : j < L.length),
      IsEpsSeparated st.lower st.upper ε (L[i]'(lt_trans hij hj)) (L[j]'hj) ∧
      katzCentrality G α (L[j]'hj) < katzCentrality G α (L[i]'(lt_trans hij hj)) + ε) ∧
    (∀ ⦃i : ℕ⦄ (hi : i < L.length) ⦃x : V⦄, x ∉ L →
      IsEpsSeparated st.lower st.upper ε (L[i]'hi) x ∧
      katzCentrality G α x < katzCentrality G α (L[i]'hi) + ε) :=
  staticIterFrom_converged_sound G undirected hSymm hα0 hα hk1 (by simpa using hkV)
    (fun _ ↦ rfl) (fun x hx ↦ (hx (Finset.mem_univ x)).elim) (by omega) hconv

/-- **Guaranteed finite termination of Algorithm 1** from any starting state `(r₀, M₀)`:
for every `ε > 0`, `0 ≤ α`, and `α · deg_max < 1`, there exists `t : ℕ` (with `1 ≤ r₀ + t`)
at which `convergedCheck` holds. -/
theorem staticIterFrom_terminates (G : Digraph V) {α ε : ℝ} (k : ℕ) (undirected : Bool)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) (hε : 0 < ε)
    (r₀ : ℕ) (M₀ : Finset V) :
    ∃ t : ℕ, 1 ≤ r₀ + t ∧
      convergedCheck (staticIterFrom G α ε k undirected r₀ M₀ t).lower
        (staticIterFrom G α ε k undirected r₀ M₀ t).upper ε k
        (staticIterFrom G α ε k undirected r₀ M₀ t).active := by
  obtain ⟨R, hR⟩ := eventually_scoreCriterion G hα0 hα hε
  refine ⟨max R 1, by omega, ?_⟩
  obtain ⟨_, _, _, hℓ, hu⟩ := staticIterFrom_bounds_eq G α ε k undirected r₀ M₀ (max R 1)
  rw [hℓ, hu]
  refine convergedCheck_of_scoreCriterion (scoreCriterion_iff.mpr fun v ↦ ?_)
  have hgap := scoreCriterion_iff.mp (hR (r₀ + max R 1) (by omega)) v
  have hle := lowerBound_le_selectLowerBound G undirected hα0 (r₀ + max R 1) v
  linarith

/-- **Guaranteed finite termination of static Algorithm 1** starting from `r₀ = 0, M₀ = V`. -/
theorem staticIter_terminates (G : Digraph V) {α ε : ℝ} (k : ℕ) (undirected : Bool)
    (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) (hε : 0 < ε) :
    ∃ t : ℕ, 1 ≤ t ∧
      convergedCheck (staticIter G α ε k undirected t).lower
        (staticIter G α ε k undirected t).upper ε k
        (staticIter G α ε k undirected t).active := by
  simpa [staticIter] using staticIterFrom_terminates G k undirected hα0 hα hε 0 Finset.univ

/-- **Per-iteration edge relaxation work (Section 3.2 complexity analysis)**:
the inner `for v ∈ V, for v → u ∈ E` loop of Algorithm 1 performs `∑_{v ∈ V} deg(v) = |E|`
edge relaxations per round, so `r` rounds perform `r · |E|` relaxations. -/
theorem staticComputeStep_edgeWork (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :
    r * (∑ v : V, (outNeighbors G v).card) = r * arcCount G := by
  congr 1
  simp_rw [← outDegree_eq_card_outNeighbors]
  rw [arcCount_eq_sum_outDegree]

end StaticAlgorithm

end Papers.arxiv_1807_03847

end
