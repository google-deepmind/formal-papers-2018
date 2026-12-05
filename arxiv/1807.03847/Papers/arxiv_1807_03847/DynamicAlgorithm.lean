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

public import Papers.arxiv_1807_03847.StaticAlgorithm

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Dynamic Batch-Update Katz Ranking Algorithm (Algorithm 2)

Formalization of Section 4 and Algorithm 2 of *Scalable Katz Ranking
Computation in Large Static and Dynamic Graphs* (`arXiv:1807.03847`).

## Main definitions

* `retainedGraph`, `updatedGraph`: the intermediate graph `E \ D` and updated graph `(E \ D) ∪ I`
  for a batch of edge insertions `I` (`Disjoint I G`) and deletions `D` (`D ≤ G`).
* `affectedSources`, `affectedTargets`, `revBfsStep`, `revBfsSet`: initial source/target sets
  `S_0`, `T` and reverse-BFS frontiers `S_i` along `E \ D` (Algorithm 2).
* `DynamicLevelState`, `dynamicInit`, `dynamicUpdateLevel`, `dynamicRunLevels`: level-by-level
  dynamic walk-count and partial-score update procedure (`updateLevel(i)` in Algorithm 2).
* `dynamicRecomputeLower`, `dynamicRecomputeUpperLocal`, `dynamicRecomputeUpperAll`: recomputation
  of per-node bounds `(ℓ_r, u_r)` after `updateLevel` (either locally on `S_r` or globally on `V`).
* `reactivate`: active-set reactivation rule `u_r(w) ≥ min_{x ∈ M} ℓ_r(x) - ε` (Algorithm 2).

## Main results

* `mem_revBfsSet_iff_exists_arrowWalk`: reverse-BFS characterization via `TauCeti.ArrowWalk`s of
  length `≤ k`.
* `walkCount_updatedGraph_eq_of_not_mem_revBfsSet`,
  `exists_arrowWalk_to_affectedSources_of_walkCount_ne`: locality theorem (Section 4) — `ω_i(x)`
  can only change if some `u ∈ S_0` is reachable from `x` in at most `i - 1` steps.
* `dynamicRunLevels_walk_eq`, `dynamicRunLevels_partialScore_eq`: exact equivalence of Algorithm 2's
  `ω'_i(x)` and `c'_r(x)` with the static algorithm on `updatedGraph G I D`.
* `dynamicRecomputeLower_eq`, `dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq`,
  `katzCentrality_le_dynamicRecomputeUpperLocal_of_maxOutDegree_le`,
  `dynamicRecomputeUpperAll_eq`: exact and valid bound recovery (including the degree-growth
  clarification paired with the counterexample in `Witnesses.lean`).
* `reactivate_restores_deactivated_invariant`, `dynamic_continue_sound_and_terminates`: end-to-end
  correctness and guaranteed termination of Algorithm 2's reactivation + static continuation loop.
-/

public section

namespace Papers.arxiv_1807_03847

open TauCeti

section GraphUpdatesAndBfs

variable {V : Type*}

/-- Intermediate digraph `E \ D` obtained after removing deleted edges `D` (Algorithm 2). -/
@[expose]
def retainedGraph (G D : Digraph V) : Digraph V :=
  G \ D

/-- Decidable adjacency for `retainedGraph G D`. -/
instance instDecidableRelRetainedGraph (G D : Digraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] :
    DecidableRel (retainedGraph G D).Adj :=
  inferInstanceAs (DecidableRel (G \ D).Adj)

/-- Updated digraph `(E \ D) ∪ I` after deleting `D` and inserting `I` (Algorithm 2). -/
@[expose]
def updatedGraph (G I D : Digraph V) : Digraph V :=
  (G \ D) ⊔ I

/-- Decidable adjacency for `updatedGraph G I D`. -/
instance instDecidableRelUpdatedGraph (G I D : Digraph V)
    [DecidableRel G.Adj] [DecidableRel I.Adj] [DecidableRel D.Adj] :
    DecidableRel (updatedGraph G I D).Adj :=
  inferInstanceAs (DecidableRel ((G \ D) ⊔ I).Adj)

/-- Adjacency in `retainedGraph G D`. -/
@[simp]
theorem retainedGraph_adj (G D : Digraph V) (w v : V) :
    (retainedGraph G D).Adj w v ↔ G.Adj w v ∧ ¬ D.Adj w v := Iff.rfl

/-- Adjacency in `updatedGraph G I D`. -/
@[simp]
theorem updatedGraph_adj (G I D : Digraph V) (w v : V) :
    (updatedGraph G I D).Adj w v ↔ (G.Adj w v ∧ ¬ D.Adj w v) ∨ I.Adj w v := Iff.rfl

/-- `retainedGraph G D` is a subdigraph of both `G` and `updatedGraph G I D`. -/
theorem retainedGraph_le_left (G D : Digraph V) : retainedGraph G D ≤ G :=
  fun _ _ h ↦ h.1

/-- `retainedGraph G D` is a subdigraph of `updatedGraph G I D`. -/
theorem retainedGraph_le_updatedGraph (G I D : Digraph V) :
    retainedGraph G D ≤ updatedGraph G I D :=
  fun _ _ h ↦ Or.inl h

/-- Out-neighbor sum decomposition for `G` into `G \ D` and `D` when `D ≤ G`. -/
theorem sum_outNeighbors_eq_retained_add_deleted [Fintype V] {G D : Digraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] (hD : D ≤ G) (w : V) (f : V → ℤ) :
    ∑ v ∈ outNeighbors G w, f v =
      ∑ v ∈ outNeighbors (retainedGraph G D) w, f v + ∑ v ∈ outNeighbors D w, f v := by
  classical
  have hdisj : Disjoint (outNeighbors (retainedGraph G D) w) (outNeighbors D w) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_outNeighbors.mp hv1).2 (mem_outNeighbors.mp hv2)
  have hunion : outNeighbors (retainedGraph G D) w ∪ outNeighbors D w = outNeighbors G w := by
    ext v
    simp only [Finset.mem_union, mem_outNeighbors, retainedGraph_adj]
    constructor
    · rintro (⟨hg, _⟩ | hd)
      · exact hg
      · exact hD hd
    · intro hg
      by_cases hd : D.Adj w v
      · exact Or.inr hd
      · exact Or.inl ⟨hg, hd⟩
  rw [← Finset.sum_union hdisj, hunion]

/-- Out-neighbor sum decomposition for `updatedGraph G I D` into `G \ D` and `I` when
`Disjoint I G`. -/
theorem sum_outNeighbors_updatedGraph [Fintype V] {G I D : Digraph V}
    [DecidableRel G.Adj] [DecidableRel I.Adj] [DecidableRel D.Adj] (hI : Disjoint I G) (w : V)
    (f : V → ℤ) :
    ∑ v ∈ outNeighbors (updatedGraph G I D) w, f v =
      ∑ v ∈ outNeighbors (retainedGraph G D) w, f v + ∑ v ∈ outNeighbors I w, f v := by
  classical
  have hdisj : Disjoint (outNeighbors (retainedGraph G D) w) (outNeighbors I w) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hinf : (I ⊓ G).Adj w v := ⟨mem_outNeighbors.mp hv2, (mem_outNeighbors.mp hv1).1⟩
    rw [hI.eq_bot] at hinf
    exact hinf
  have hunion : outNeighbors (retainedGraph G D) w ∪ outNeighbors I w =
      outNeighbors (updatedGraph G I D) w := by
    ext v
    simp only [Finset.mem_union, mem_outNeighbors, retainedGraph_adj, updatedGraph_adj]
  rw [← Finset.sum_union hdisj, hunion]

/-- Exact delta identity expressing one step of the walk-count recurrence on `updatedGraph G I D`
relative to `G`, `G \ D`, `I`, and `D`. -/
theorem sum_outNeighbors_updatedGraph_delta [Fintype V] {G I D : Digraph V}
    [DecidableRel G.Adj] [DecidableRel I.Adj] [DecidableRel D.Adj]
    (hI : Disjoint I G) (hD : D ≤ G) (w : V) (ω ω' : V → ℤ) :
    ∑ v ∈ outNeighbors (updatedGraph G I D) w, ω' v =
      (∑ v ∈ outNeighbors G w, ω v) +
        (∑ v ∈ outNeighbors (retainedGraph G D) w, (ω' v - ω v)) +
        (∑ v ∈ outNeighbors I w, ω' v) -
        (∑ v ∈ outNeighbors D w, ω v) := by
  rw [sum_outNeighbors_updatedGraph hI w ω', sum_outNeighbors_eq_retained_add_deleted hD w ω,
    Finset.sum_sub_distrib]
  ring

/-- Source vertices `S_0 = {w | ∃ v, (w → v) ∈ I ∪ D}` initialized in Algorithm 2 (lines
621–624). -/
noncomputable def affectedSources [Fintype V] (I D : Digraph V) : Finset V :=
  let _ := Classical.decPred (fun w : V ↦ ∃ v : V, I.Adj w v ∨ D.Adj w v)
  Finset.univ.filter (fun w : V ↦ ∃ v : V, I.Adj w v ∨ D.Adj w v)

/-- Membership in `affectedSources I D`. -/
@[simp]
theorem mem_affectedSources [Fintype V] {I D : Digraph V} {w : V} :
    w ∈ affectedSources I D ↔ ∃ v : V, I.Adj w v ∨ D.Adj w v := by
  unfold affectedSources
  simp

/-- Target vertices `T = {v | ∃ w, (w → v) ∈ I ∪ D}` initialized in Algorithm 2 (lines 621–624). -/
noncomputable def affectedTargets [Fintype V] (I D : Digraph V) : Finset V :=
  let _ := Classical.decPred (fun v : V ↦ ∃ w : V, I.Adj w v ∨ D.Adj w v)
  Finset.univ.filter (fun v : V ↦ ∃ w : V, I.Adj w v ∨ D.Adj w v)

/-- Membership in `affectedTargets I D`. -/
@[simp]
theorem mem_affectedTargets [Fintype V] {I D : Digraph V} {v : V} :
    v ∈ affectedTargets I D ↔ ∃ w : V, I.Adj w v ∨ D.Adj w v := by
  unfold affectedTargets
  simp

/-- One step of reverse BFS on `E`: adds all vertices `w` with an outgoing arc `w → v ∈ E` to
some `v ∈ S` (Algorithm 2 lines 649–655). -/
noncomputable def revBfsStep [Fintype V] (E : Digraph V) (S : Finset V) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun w : V ↦ ∃ v ∈ S, E.Adj w v)
  S ∪ Finset.univ.filter (fun w : V ↦ ∃ v ∈ S, E.Adj w v)

/-- Membership in `revBfsStep E S`. -/
@[simp]
theorem mem_revBfsStep [Fintype V] {E : Digraph V} {S : Finset V} {w : V} :
    w ∈ revBfsStep E S ↔ w ∈ S ∨ ∃ v ∈ S, E.Adj w v := by
  unfold revBfsStep
  simp

/-- `k`-step reverse-BFS affected set `S_k` starting from `S_0`. -/
noncomputable def revBfsSet [Fintype V] (E : Digraph V) (S₀ : Finset V) : ℕ → Finset V
  | 0 => S₀
  | k + 1 => revBfsStep E (revBfsSet E S₀ k)

/-- `revBfsSet E S₀ 0 = S₀`. -/
@[simp]
theorem revBfsSet_zero [Fintype V] (E : Digraph V) (S₀ : Finset V) :
    revBfsSet E S₀ 0 = S₀ := by rfl

/-- `revBfsSet E S₀ (k + 1) = revBfsStep E (revBfsSet E S₀ k)`. -/
@[simp]
theorem revBfsSet_succ [Fintype V] (E : Digraph V) (S₀ : Finset V) (k : ℕ) :
    revBfsSet E S₀ (k + 1) = revBfsStep E (revBfsSet E S₀ k) := by rfl

/-- `revBfsSet E S₀` is monotone in the number of reverse-BFS steps. -/
theorem revBfsSet_mono [Fintype V] (E : Digraph V) (S₀ : Finset V) :
    Monotone (revBfsSet E S₀) :=
  monotone_nat_of_le_succ fun _ _ hx ↦ mem_revBfsStep.mpr (Or.inl hx)

/-- Decompose any positive-length `ArrowWalk` at its first directed edge. -/
private lemma exists_first_step_of_length_pos {E : Digraph V} {x u : V}
    (p : ArrowWalk E.AdjHom x u) (hp : 0 < p.length) :
    ∃ v : V, E.Adj x v ∧ ∃ q : ArrowWalk E.AdjHom v u, q.length + 1 = p.length := by
  induction p with
  | nil => cases hp
  | @cons y z p' e ih =>
    rcases Nat.eq_zero_or_pos (ArrowWalk.length p') with h0 | hpos
    · cases p' with
      | nil =>
        exact ⟨z, e.down, ArrowWalk.nil z, rfl⟩
      | cons _ _ => cases h0
    · obtain ⟨v, hxv, q', hq'⟩ := ih hpos
      refine ⟨v, hxv, ArrowWalk.cons q' e, ?_⟩
      change ArrowWalk.length q' + 1 + 1 = ArrowWalk.length p' + 1
      omega

/-- Prepending a single arc `x → v` increases `ArrowWalk` length by `1`. -/
private lemma length_cons_comp_eq {E : Digraph V} {x v u : V}
    (hxv : E.Adj x v) (q : ArrowWalk E.AdjHom v u) :
    (((ArrowWalk.nil x).cons (PLift.up hxv)).comp q).length = q.length + 1 := by
  rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
    ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.length_singleton,
    ArrowWalk.length_arrows, Nat.add_comm]

/-- Pushing an `ArrowWalk` along a subdigraph inclusion `E₁ ≤ E₂` preserves its length. -/
private def mapArrowWalkOfLe {E₁ E₂ : Digraph V} (hle : E₁ ≤ E₂) {x : V} :
    ∀ {u : V}, ArrowWalk E₁.AdjHom x u → ArrowWalk E₂.AdjHom x u
  | _, @Quiver.Path.nil V ⟨E₁.AdjHom⟩ _ => ArrowWalk.nil x
  | _, @Quiver.Path.cons V ⟨E₁.AdjHom⟩ _ _ _ p e =>
    (mapArrowWalkOfLe hle p).cons (PLift.up (hle e.down))

private lemma mapArrowWalkOfLe_length {E₁ E₂ : Digraph V} (hle : E₁ ≤ E₂) {x : V} :
    ∀ {u : V} (p : ArrowWalk E₁.AdjHom x u), (mapArrowWalkOfLe hle p).length = p.length
  | _, @Quiver.Path.nil V ⟨E₁.AdjHom⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨E₁.AdjHom⟩ _ _ _ p e => by
    change (mapArrowWalkOfLe hle p).length + 1 = ArrowWalk.length p + 1
    rw [mapArrowWalkOfLe_length hle p]

/-- **Reverse-BFS walk characterization**: `x ∈ revBfsSet E S₀ k` iff some `u ∈ S₀` is reachable
from `x` along a directed walk in `E` of length at most `k`. -/
theorem mem_revBfsSet_iff_exists_arrowWalk [Fintype V] (E : Digraph V) (S₀ : Finset V) :
    ∀ (k : ℕ) (x : V),
      x ∈ revBfsSet E S₀ k ↔
        ∃ u ∈ S₀, ∃ p : ArrowWalk E.AdjHom x u, p.length ≤ k
  | 0, x => by
    constructor
    · intro hx
      exact ⟨x, hx, ArrowWalk.nil x, le_rfl⟩
    · rintro ⟨u, hu, p, hp⟩
      cases p with
      | nil => exact hu
      | cons _ _ => cases hp
  | k + 1, x => by
    rw [revBfsSet_succ, mem_revBfsStep, mem_revBfsSet_iff_exists_arrowWalk E S₀ k x]
    constructor
    · rintro (⟨u, hu, p, hp⟩ | ⟨v, hv, hxv⟩)
      · exact ⟨u, hu, p, Nat.le_succ_of_le hp⟩
      · obtain ⟨u, hu, q, hq⟩ := (mem_revBfsSet_iff_exists_arrowWalk E S₀ k v).mp hv
        refine ⟨u, hu, ((ArrowWalk.nil x).cons (PLift.up hxv)).comp q, ?_⟩
        rw [length_cons_comp_eq hxv q]
        omega
    · rintro ⟨u, hu, p, hp⟩
      rcases Nat.eq_zero_or_pos p.length with h0 | hpos
      · cases p with
        | nil => exact Or.inl ⟨x, hu, ArrowWalk.nil x, Nat.zero_le k⟩
        | cons _ _ => cases h0
      · obtain ⟨v, hxv, q, hq⟩ := exists_first_step_of_length_pos p hpos
        have hv : v ∈ revBfsSet E S₀ k :=
          (mem_revBfsSet_iff_exists_arrowWalk E S₀ k v).mpr ⟨u, hu, q, by omega⟩
        exact Or.inr ⟨v, hv, hxv⟩

/-- **Locality theorem (Section 4)**: for any `i ≥ 1`, if
`x ∉ revBfsSet (G \ D) (affectedSources I D) (i - 1)`, then `ω_i(x)` is unchanged by applying edge
batch `(I, D)`. -/
theorem walkCount_updatedGraph_eq_of_not_mem_revBfsSet [Fintype V] {G I D : Digraph V}
    (hI : Disjoint I G) (hD : D ≤ G) :
    ∀ (i : ℕ) (_hi : 1 ≤ i) (x : V),
      x ∉ revBfsSet (retainedGraph G D) (affectedSources I D) (i - 1) →
      walkCount (updatedGraph G I D) i x = walkCount G i x
  | 0, hi, _, _ => (Nat.not_succ_le_zero 0 hi).elim
  | 1, _, x, hx => by
    classical
    have hxS : x ∉ affectedSources I D := by simpa using hx
    have hnoI : ∀ v : V, ¬ I.Adj x v := fun v hv ↦ hxS (mem_affectedSources.mpr ⟨v, Or.inl hv⟩)
    have hnoD : ∀ v : V, ¬ D.Adj x v := fun v hv ↦ hxS (mem_affectedSources.mpr ⟨v, Or.inr hv⟩)
    have hcast : (walkCount (updatedGraph G I D) 1 x : ℤ) = (walkCount G 1 x : ℤ) := by
      rw [walkCount_succ_eq_sum_outNeighbors, walkCount_succ_eq_sum_outNeighbors]
      simp_rw [walkCount_zero, Nat.cast_sum, Nat.cast_one]
      have hdelta := sum_outNeighbors_updatedGraph_delta hI hD x (fun _ ↦ 1) (fun _ ↦ 1)
      have hI0 : outNeighbors I x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hnoI v (mem_outNeighbors.mp hv)
      have hD0 : outNeighbors D x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hnoD v (mem_outNeighbors.mp hv)
      simpa [hI0, hD0] using hdelta
    exact Int.ofNat.inj hcast
  | i + 2, _, x, hx => by
    classical
    have hxS : x ∉ affectedSources I D := fun h ↦
      hx (revBfsSet_mono (retainedGraph G D) (affectedSources I D) (Nat.zero_le _) h)
    have hnoI : ∀ v : V, ¬ I.Adj x v := fun v hv ↦ hxS (mem_affectedSources.mpr ⟨v, Or.inl hv⟩)
    have hnoD : ∀ v : V, ¬ D.Adj x v := fun v hv ↦ hxS (mem_affectedSources.mpr ⟨v, Or.inr hv⟩)
    have hcast : (walkCount (updatedGraph G I D) (i + 2) x : ℤ) = (walkCount G (i + 2) x : ℤ) := by
      rw [walkCount_succ_eq_sum_outNeighbors, walkCount_succ_eq_sum_outNeighbors,
        Nat.cast_sum, Nat.cast_sum]
      have hdelta := sum_outNeighbors_updatedGraph_delta hI hD x
        (fun v ↦ (walkCount G (i + 1) v : ℤ))
        (fun v ↦ (walkCount (updatedGraph G I D) (i + 1) v : ℤ))
      have hI0 : outNeighbors I x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hnoI v (mem_outNeighbors.mp hv)
      have hD0 : outNeighbors D x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hnoD v (mem_outNeighbors.mp hv)
      have hret0 : ∑ v ∈ outNeighbors (retainedGraph G D) x,
          ((walkCount (updatedGraph G I D) (i + 1) v : ℤ) - (walkCount G (i + 1) v : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvNot : v ∉ revBfsSet (retainedGraph G D) (affectedSources I D) i := by
          intro hvIn
          apply hx
          change x ∈ revBfsSet (retainedGraph G D) (affectedSources I D) (i + 1)
          rw [revBfsSet_succ, mem_revBfsStep]
          exact Or.inr ⟨v, hvIn, mem_outNeighbors.mp hv⟩
        have heq := walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD (i + 1)
          (Nat.succ_pos i) v (by simpa using hvNot)
        rw [heq, sub_self]
      rw [hdelta, hI0, hD0, hret0]
      simp
    exact Int.ofNat.inj hcast

/-- **Contrapositive locality theorem (Section 4, lines 602–603)**:
if `ω_i(x)` changes after applying edge batch `(I, D)`, then some source endpoint `u ∈ S_0` of an
inserted or deleted edge is reachable from `x` in at most `i - 1` steps (in `G \ D`, hence in both
`G` and `updatedGraph G I D`). -/
theorem exists_arrowWalk_to_affectedSources_of_walkCount_ne [Fintype V] {G I D : Digraph V}
    (hI : Disjoint I G) (hD : D ≤ G) {i : ℕ} (hi : 1 ≤ i) {x : V}
    (hne : walkCount (updatedGraph G I D) i x ≠ walkCount G i x) :
    ∃ u ∈ affectedSources I D,
      (∃ p : ArrowWalk (retainedGraph G D).AdjHom x u, p.length ≤ i - 1) ∧
      (∃ p : ArrowWalk G.AdjHom x u, p.length ≤ i - 1) ∧
      (∃ p : ArrowWalk (updatedGraph G I D).AdjHom x u, p.length ≤ i - 1) := by
  have hx : x ∈ revBfsSet (retainedGraph G D) (affectedSources I D) (i - 1) := by
    by_contra hnot
    exact hne (walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD i hi x hnot)
  obtain ⟨u, hu, p, hp⟩ :=
    (mem_revBfsSet_iff_exists_arrowWalk (retainedGraph G D) (affectedSources I D) (i - 1) x).mp hx
  refine ⟨u, hu, ⟨p, hp⟩, ?_, ?_⟩
  · exact ⟨mapArrowWalkOfLe (retainedGraph_le_left G D) p,
      by rw [mapArrowWalkOfLe_length]; exact hp⟩
  · exact ⟨mapArrowWalkOfLe (retainedGraph_le_updatedGraph G I D) p,
      by rw [mapArrowWalkOfLe_length]; exact hp⟩

end GraphUpdatesAndBfs

section DynamicUpdateAlgorithm

variable {V : Type*} [Fintype V]

/-- State maintained across levels `i = 0, 1, ..., r` of Algorithm 2's `updateLevel` loop
(, lines 620–666). -/
@[ext]
structure DynamicLevelState (V : Type*) where
  /-- Current completed walk-length level `i`. -/
  level : ℕ
  /-- Current reverse-BFS affected set `S`. -/
  affected : Finset V
  /-- Updated walk counts `ω'_i(v)` (tracked in `ℤ` to prevent `ℕ` truncation). -/
  walk : V → ℤ
  /-- Running updated partial Katz score `c_r(v)` after applying deltas for levels `1 .. i`. -/
  partialScore : V → ℝ

/-- Initial state before running `updateLevel(1), ..., updateLevel(r)` in Algorithm 2. -/
noncomputable def dynamicInit (G I D : Digraph V) (α : ℝ) (r : ℕ) : DynamicLevelState V where
  level := 0
  affected := affectedSources I D
  walk := fun _ ↦ 1
  partialScore := partialKatz G α r

/-- One level update `updateLevel(i)` of Algorithm 2 (, lines 645–666):
expands `S` along incoming edges in `E = G \ D`, updates `ω'_i` via incoming arcs from `S`,
insertions `I`, and deletions `D`, and updates `c_r(w)` only for `w ∈ S`. -/
noncomputable def dynamicUpdateLevel (G I D : Digraph V) (α : ℝ) (st : DynamicLevelState V) :
    DynamicLevelState V :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel I.Adj
  let _ := Classical.decRel D.Adj
  let i := st.level + 1
  let E := retainedGraph G D
  let S_prev := st.affected
  let S_new := revBfsStep E S_prev
  let ω_new : V → ℤ := fun w ↦
    (walkCount G i w : ℤ) +
      (∑ v ∈ S_prev.filter (fun v ↦ E.Adj w v), (st.walk v - (walkCount G st.level v : ℤ))) +
      (∑ v ∈ outNeighbors I w, st.walk v) -
      (∑ v ∈ outNeighbors D w, (walkCount G st.level v : ℤ))
  let c_new : V → ℝ := fun w ↦
    if w ∈ S_new then
      st.partialScore w - α ^ i * (walkCount G i w : ℝ) + α ^ i * (ω_new w : ℝ)
    else
      st.partialScore w
  { level := i
    affected := S_new
    walk := ω_new
    partialScore := c_new }

/-- Run `k` levels (`updateLevel(1), ..., updateLevel(k)`) of Algorithm 2 on a static state that
had reached round `r`. -/
noncomputable def dynamicRunLevels (G I D : Digraph V) (α : ℝ) (r : ℕ) :
    ℕ → DynamicLevelState V
  | 0 => dynamicInit G I D α r
  | k + 1 => dynamicUpdateLevel G I D α (dynamicRunLevels G I D α r k)

/-- **Inductive invariant of Algorithm 2's `updateLevel` loop**:
after `k` levels, `S = revBfsSet (G \ D) S_0 k`, `ω'_k(w) = ω_k^{G'}(w)` for all `w ∈ V`, and
`c_r(w)` has accumulated the exact differences `α^j · (ω_j^{G'}(w) - ω_j^G(w))` for `1 ≤ j ≤ k`. -/
theorem dynamicRunLevels_spec {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G)
    (α : ℝ) (r : ℕ) :
    ∀ k : ℕ,
      let st := dynamicRunLevels G I D α r k
      st.level = k ∧
      st.affected = revBfsSet (retainedGraph G D) (affectedSources I D) k ∧
      (∀ w : V, st.walk w = (walkCount (updatedGraph G I D) k w : ℤ)) ∧
      (∀ w : V, st.partialScore w = partialKatz G α r w +
        ∑ j ∈ Finset.range k, α ^ (j + 1) *
          ((walkCount (updatedGraph G I D) (j + 1) w : ℝ) - (walkCount G (j + 1) w : ℝ)))
  | 0 => by
    refine ⟨rfl, rfl, fun w ↦ ?_, fun w ↦ ?_⟩
    · simp [dynamicRunLevels, dynamicInit]
    · simp [dynamicRunLevels, dynamicInit]
  | k + 1 => by
    classical
    obtain ⟨hlvl, haff, hwalk_prev, hscore_prev⟩ := dynamicRunLevels_spec hI hD α r k
    set stPrev := dynamicRunLevels G I D α r k
    have hSprev : stPrev.affected = revBfsSet (retainedGraph G D) (affectedSources I D) k := haff
    have hwalk_new : ∀ w : V,
        (dynamicUpdateLevel G I D α stPrev).walk w =
          (walkCount (updatedGraph G I D) (k + 1) w : ℤ) := by
      intro w
      unfold dynamicUpdateLevel
      dsimp only
      rw [hlvl]
      have hfilt :
          ∑ v ∈ stPrev.affected.filter (fun v ↦ (retainedGraph G D).Adj w v),
              (stPrev.walk v - (walkCount G k v : ℤ)) =
            ∑ v ∈ outNeighbors (retainedGraph G D) w,
              ((walkCount (updatedGraph G I D) k v : ℤ) - (walkCount G k v : ℤ)) := by
        have hsub : stPrev.affected.filter (fun v ↦ (retainedGraph G D).Adj w v) ⊆
            outNeighbors (retainedGraph G D) w := fun v hv ↦
          mem_outNeighbors.mpr (Finset.mem_filter.mp hv).2
        have hcongr :
            ∑ v ∈ stPrev.affected.filter (fun v ↦ (retainedGraph G D).Adj w v),
                (stPrev.walk v - (walkCount G k v : ℤ)) =
              ∑ v ∈ stPrev.affected.filter (fun v ↦ (retainedGraph G D).Adj w v),
                ((walkCount (updatedGraph G I D) k v : ℤ) - (walkCount G k v : ℤ)) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hwalk_prev v]
        rw [hcongr]
        refine Finset.sum_subset hsub fun v hv hvNot ↦ ?_
        have hvNotAff : v ∉ stPrev.affected := fun hIn ↦
          hvNot (Finset.mem_filter.mpr ⟨hIn, mem_outNeighbors.mp hv⟩)
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · have hvNotBfs : v ∉ revBfsSet (retainedGraph G D) (affectedSources I D) (k - 1) :=
            fun hIn ↦ hvNotAff (hSprev ▸ revBfsSet_mono _ _ (Nat.sub_le k 1) hIn)
          rw [walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD k hkpos v hvNotBfs, sub_self]
      rw [hfilt]
      have hIeq : ∑ v ∈ outNeighbors I w, stPrev.walk v =
          ∑ v ∈ outNeighbors I w, (walkCount (updatedGraph G I D) k v : ℤ) :=
        Finset.sum_congr rfl fun v _ ↦ hwalk_prev v
      rw [hIeq]
      have hG1 : (walkCount G (k + 1) w : ℤ) =
          ∑ v ∈ outNeighbors G w, (walkCount G k v : ℤ) := by
        rw [walkCount_succ_eq_sum_outNeighbors, Nat.cast_sum]
      have hG2 : (walkCount (updatedGraph G I D) (k + 1) w : ℤ) =
          ∑ v ∈ outNeighbors (updatedGraph G I D) w, (walkCount (updatedGraph G I D) k v : ℤ) := by
        rw [walkCount_succ_eq_sum_outNeighbors, Nat.cast_sum]
      rw [hG1, hG2]
      exact (sum_outNeighbors_updatedGraph_delta hI hD w
        (fun v ↦ (walkCount G k v : ℤ))
        (fun v ↦ (walkCount (updatedGraph G I D) k v : ℤ))).symm
    refine ⟨?_, ?_, hwalk_new, fun w ↦ ?_⟩
    · change stPrev.level + 1 = k + 1
      rw [hlvl]
    · change revBfsStep (retainedGraph G D) stPrev.affected =
        revBfsSet (retainedGraph G D) (affectedSources I D) (k + 1)
      rw [hSprev, revBfsSet_succ]
    · change (dynamicUpdateLevel G I D α stPrev).partialScore w = _
      have hwEq : ((dynamicUpdateLevel G I D α stPrev).walk w : ℝ) =
          (walkCount (updatedGraph G I D) (k + 1) w : ℝ) := by
        exact_mod_cast hwalk_new w
      have hScase : (dynamicUpdateLevel G I D α stPrev).partialScore w =
          if w ∈ revBfsStep (retainedGraph G D) stPrev.affected then
            stPrev.partialScore w -
              α ^ (stPrev.level + 1) * (walkCount G (stPrev.level + 1) w : ℝ) +
              α ^ (stPrev.level + 1) * ((dynamicUpdateLevel G I D α stPrev).walk w : ℝ)
          else stPrev.partialScore w := rfl
      rw [hScase, hlvl, hwEq, hscore_prev w, Finset.sum_range_succ]
      split_ifs with hwS
      · ring
      · have hwNot : w ∉ revBfsSet (retainedGraph G D) (affectedSources I D) k := fun h ↦
          hwS (mem_revBfsStep.mpr (Or.inl (hSprev ▸ h)))
        have hEq := walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD (k + 1) (Nat.succ_pos k)
          w (by simpa using hwNot)
        rw [hEq, sub_self, mul_zero, add_zero]

/-- **Exact walk-count equivalence of Algorithm 2 (Section 4, lines 673–674)**:
after running levels `1 .. r`, `ω'_r(x)` equals `walkCount (updatedGraph G I D) r x` for every
`x ∈ V`. -/
theorem dynamicRunLevels_walk_eq {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G)
    (α : ℝ) (r : ℕ) (x : V) :
    (dynamicRunLevels G I D α r r).walk x = (walkCount (updatedGraph G I D) r x : ℤ) :=
  (dynamicRunLevels_spec hI hD α r r).2.2.1 x

/-- **Exact partial-score equivalence of Algorithm 2 (Section 4, lines 675–676)**:
after running levels `1 .. r`, `c'_r(x)` equals `partialKatz (updatedGraph G I D) α r x` for every
`x ∈ V`. -/
theorem dynamicRunLevels_partialScore_eq {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G)
    (α : ℝ) (r : ℕ) (x : V) :
    (dynamicRunLevels G I D α r r).partialScore x = partialKatz (updatedGraph G I D) α r x := by
  rw [(dynamicRunLevels_spec hI hD α r r).2.2.2 x, partialKatz_eq_sum, partialKatz_eq_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Local lower-bound recomputation (Algorithm 2 lines 628–630): recomputes `ℓ_r(w)` from
`(c'_r(w), ω'_r(w))` ONLY for `w ∈ S_r`, retaining the old `ℓ_r(w)` for `w ∉ S_r`. -/
noncomputable def dynamicRecomputeLower (G I D : Digraph V) (α : ℝ) (undirected : Bool)
    (r : ℕ) (w : V) : ℝ :=
  let _ := Classical.decEq V
  let st := dynamicRunLevels G I D α r r
  if w ∈ st.affected then
    if undirected then
      st.partialScore w + α ^ (r + 1) * (st.walk w : ℝ)
    else
      st.partialScore w
  else
    selectLowerBound G α undirected r w

private lemma partialKatz_and_walkCount_unchanged_of_not_mem_affected
    {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G) (α : ℝ) (r : ℕ) {w : V}
    (hwS : w ∉ (dynamicRunLevels G I D α r r).affected) :
    partialKatz (updatedGraph G I D) α r w = partialKatz G α r w ∧
      walkCount (updatedGraph G I D) r w = walkCount G r w := by
  have haff := (dynamicRunLevels_spec hI hD α r r).2.1
  constructor
  · rw [partialKatz_eq_sum, partialKatz_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    have hwNot : w ∉ revBfsSet (retainedGraph G D) (affectedSources I D) j := fun hIn ↦
      hwS (haff ▸ revBfsSet_mono _ _ (Nat.le_of_lt hjr) hIn)
    rw [walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD (j + 1) (Nat.succ_pos j) w
      (by simpa using hwNot)]
  · rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have hwNot : w ∉ revBfsSet (retainedGraph G D) (affectedSources I D) (r - 1) := fun hIn ↦
        hwS (haff ▸ revBfsSet_mono _ _ (Nat.sub_le r 1) hIn)
      exact walkCount_updatedGraph_eq_of_not_mem_revBfsSet hI hD r hrpos w hwNot

/-- **Exact lower-bound recovery**: recomputing `ℓ_r(w)` only for `w ∈ S_r` reproduces
`selectLowerBound (updatedGraph G I D) α undirected r w` for ALL `w ∈ V` unconditionally. -/
theorem dynamicRecomputeLower_eq {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G)
    (α : ℝ) (undirected : Bool) (r : ℕ) (w : V) :
    dynamicRecomputeLower G I D α undirected r w =
      selectLowerBound (updatedGraph G I D) α undirected r w := by
  unfold dynamicRecomputeLower
  dsimp only
  have hwalk : ((dynamicRunLevels G I D α r r).walk w : ℝ) =
      (walkCount (updatedGraph G I D) r w : ℝ) := by
    exact_mod_cast dynamicRunLevels_walk_eq hI hD α r w
  have hpart := dynamicRunLevels_partialScore_eq hI hD α r w
  split_ifs with hwS hundir
  · rw [hpart, hwalk, hundir, selectLowerBound_true, undirectedLowerBound_eq]
  · have hfalse : undirected = false := by cases undirected <;> simp_all
    rw [hpart, hfalse, selectLowerBound_false, lowerBound_eq_partialKatz]
  · obtain ⟨hpart_eq, hwalk_eq⟩ :=
      partialKatz_and_walkCount_unchanged_of_not_mem_affected hI hD α r hwS
    cases undirected with
    | false =>
      rw [selectLowerBound_false, selectLowerBound_false,
        lowerBound_eq_partialKatz, lowerBound_eq_partialKatz, hpart_eq]
    | true =>
      rw [selectLowerBound_true, selectLowerBound_true,
        undirectedLowerBound_eq, undirectedLowerBound_eq, hpart_eq, hwalk_eq]

/-- Local upper-bound recomputation (Algorithm 2 lines 628–630): recomputes `u_r(w)` using the
updated `γ(G')` ONLY for `w ∈ S_r`, retaining the old `upperBound G α r w` for `w ∉ S_r`. -/
noncomputable def dynamicRecomputeUpperLocal (G I D : Digraph V) (α : ℝ) (r : ℕ) (w : V) : ℝ :=
  let _ := Classical.decEq V
  let st := dynamicRunLevels G I D α r r
  if w ∈ st.affected then
    st.partialScore w + α ^ (r + 1) * (st.walk w : ℝ) * gamma (updatedGraph G I D) α
  else
    upperBound G α r w

/-- For vertices outside the reverse-BFS set `S_r`, `dynamicRecomputeUpperLocal` retains the old
upper bound `upperBound G α r w`. -/
theorem dynamicRecomputeUpperLocal_of_not_mem (G I D : Digraph V) (α : ℝ) (r : ℕ) {w : V}
    (hw : w ∉ (dynamicRunLevels G I D α r r).affected) :
    dynamicRecomputeUpperLocal G I D α r w = upperBound G α r w := by
  unfold dynamicRecomputeUpperLocal
  simp [hw]

/-- Global upper-bound recomputation (Section 4 prose lines 671–676): recomputes `u_r(w)` for all
`w ∈ V` from the updated `(c'_r, ω'_r)` and updated `γ(G')`. -/
noncomputable def dynamicRecomputeUpperAll (G I D : Digraph V) (α : ℝ) (r : ℕ) (w : V) : ℝ :=
  let st := dynamicRunLevels G I D α r r
  st.partialScore w + α ^ (r + 1) * (st.walk w : ℝ) * gamma (updatedGraph G I D) α

/-- **Exact global upper-bound recovery**: recomputing `u_r(w)` from `(c'_r, ω'_r)` with `γ(G')`
reproduces `upperBound (updatedGraph G I D) α r w` for all `w ∈ V` unconditionally. -/
theorem dynamicRecomputeUpperAll_eq {G I D : Digraph V} (hI : Disjoint I G) (hD : D ≤ G)
    (α : ℝ) (r : ℕ) (w : V) :
    dynamicRecomputeUpperAll G I D α r w = upperBound (updatedGraph G I D) α r w := by
  unfold dynamicRecomputeUpperAll
  dsimp only
  have hwalk : ((dynamicRunLevels G I D α r r).walk w : ℝ) =
      (walkCount (updatedGraph G I D) r w : ℝ) := by
    exact_mod_cast dynamicRunLevels_walk_eq hI hD α r w
  rw [dynamicRunLevels_partialScore_eq hI hD α r w, hwalk,
    upperBound_eq_upperBoundWith, upperBoundWith_eq, gamma_eq]

/-- **Sharp local upper-bound recovery (equal `deg_max`)**: when
`maxOutDegree (updatedGraph G I D) = maxOutDegree G`, recomputing `u_r(w)` only for `w ∈ S_r`
reproduces `upperBound (updatedGraph G I D) α r w` for every `w ∈ V`. -/
theorem dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq {G I D : Digraph V}
    (hI : Disjoint I G) (hD : D ≤ G)
    (hdeg : maxOutDegree (updatedGraph G I D) = maxOutDegree G)
    (α : ℝ) (r : ℕ) (w : V) :
    dynamicRecomputeUpperLocal G I D α r w = upperBound (updatedGraph G I D) α r w := by
  unfold dynamicRecomputeUpperLocal
  dsimp only
  have hwalk : ((dynamicRunLevels G I D α r r).walk w : ℝ) =
      (walkCount (updatedGraph G I D) r w : ℝ) := by
    exact_mod_cast dynamicRunLevels_walk_eq hI hD α r w
  split_ifs with hwS
  · rw [dynamicRunLevels_partialScore_eq hI hD α r w, hwalk,
      upperBound_eq_upperBoundWith, upperBoundWith_eq, gamma_eq]
  · obtain ⟨hpart_eq, hwalk_eq⟩ :=
      partialKatz_and_walkCount_unchanged_of_not_mem_affected hI hD α r hwS
    rw [upperBound_eq_upperBoundWith, upperBound_eq_upperBoundWith, upperBoundWith_eq,
      upperBoundWith_eq, hpart_eq, hwalk_eq, hdeg]

/-- **Valid local upper bound under non-increasing `deg_max`** (including all pure edge-deletion
batches `I = ⊥`): when `maxOutDegree (updatedGraph G I D) ≤ maxOutDegree G`, recomputing `u_r(w)`
only for `w ∈ S_r` still yields a valid upper bound on `katzCentrality (updatedGraph G I D) α w`
for all `w ∈ V`. -/
theorem katzCentrality_le_dynamicRecomputeUpperLocal_of_maxOutDegree_le {G I D : Digraph V}
    (hI : Disjoint I G) (hD : D ≤ G)
    (hdeg : maxOutDegree (updatedGraph G I D) ≤ maxOutDegree G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) (r : ℕ) (w : V) :
    katzCentrality (updatedGraph G I D) α w ≤ dynamicRecomputeUpperLocal G I D α r w := by
  have hα' : α * (maxOutDegree (updatedGraph G I D) : ℝ) < 1 := by
    have hd' : (maxOutDegree (updatedGraph G I D) : ℝ) ≤ (maxOutDegree G : ℝ) := by
      exact_mod_cast hdeg
    nlinarith
  unfold dynamicRecomputeUpperLocal
  dsimp only
  have hwalk : ((dynamicRunLevels G I D α r r).walk w : ℝ) =
      (walkCount (updatedGraph G I D) r w : ℝ) := by
    exact_mod_cast dynamicRunLevels_walk_eq hI hD α r w
  split_ifs with hwS
  · rw [dynamicRunLevels_partialScore_eq hI hD α r w, hwalk, gamma_eq,
      ← upperBoundWith_eq, ← upperBound_eq_upperBoundWith]
    exact katzCentrality_le_upperBound (updatedGraph G I D) hα0 hα' r w
  · obtain ⟨hpart_eq, hwalk_eq⟩ :=
      partialKatz_and_walkCount_unchanged_of_not_mem_affected hI hD α r hwS
    have heq : upperBound G α r w = upperBoundWith (maxOutDegree G) (updatedGraph G I D) α r w := by
      rw [upperBound_eq_upperBoundWith, upperBoundWith_eq, upperBoundWith_eq, hpart_eq, hwalk_eq]
    rw [heq]
    exact katzCentrality_le_upperBoundWith (updatedGraph G I D) hdeg hα0 hα r w

/-- Pure edge deletions (`I = ⊥`) never increase `maxOutDegree`. -/
theorem maxOutDegree_updatedGraph_bot_le (G D : Digraph V) :
    maxOutDegree (updatedGraph G ⊥ D) ≤ maxOutDegree G := by
  classical
  rw [maxOutDegree_le_iff]
  intro v
  calc outDegree (updatedGraph G ⊥ D) v
      ≤ outDegree G v := by
        rw [outDegree_eq_card_outNeighbors, outDegree_eq_card_outNeighbors]
        refine Finset.card_le_card fun u hu ↦ ?_
        have h := mem_outNeighbors.mp hu
        rw [updatedGraph_adj, Digraph.bot_adj, or_false] at h
        exact mem_outNeighbors.mpr h.1
    _ ≤ maxOutDegree G := outDegree_le_maxOutDegree G v

end DynamicUpdateAlgorithm

section ReactivationAndContinuation

variable {V : Type*} [Fintype V]

/-- Active-set reactivation step of Algorithm 2 (, lines 631–635):
adds every node `w ∈ V` with `u_r(w) ≥ min_{x ∈ M} ℓ_r(x) - ε` back into `M`. -/
noncomputable def reactivate (ℓ u : V → ℝ) (ε : ℝ) (M : Finset V) (hM : M.Nonempty) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun w : V ↦ M.inf' hM ℓ - ε ≤ u w)
  M ∪ Finset.univ.filter (fun w : V ↦ M.inf' hM ℓ - ε ≤ u w)

/-- Membership characterization of `reactivate`. -/
theorem mem_reactivate_iff {ℓ u : V → ℝ} {ε : ℝ} {M : Finset V} (hM : M.Nonempty) {w : V} :
    w ∈ reactivate ℓ u ε M hM ↔ w ∈ M ∨ M.inf' hM ℓ - ε ≤ u w := by
  unfold reactivate
  simp

/-- `M` is a subset of `reactivate ℓ u ε M hM`. -/
theorem subset_reactivate (ℓ u : V → ℝ) (ε : ℝ) (M : Finset V) (hM : M.Nonempty) :
    M ⊆ reactivate ℓ u ε M hM := fun _ hw ↦
  (mem_reactivate_iff hM).mpr (Or.inl hw)

/-- **Reactivation invariant restoration (Section 4, Algorithm 2)**:
whenever `0 < ε`, `1 ≤ k`, and `k ≤ M.card`, letting `M' = reactivate ℓ u ε M hM`, we have
`k ≤ M'.card` and every vertex `w ∉ M'` satisfies `u(w) - ε < kthThreshold ℓ M' k` (in fact even
`u(w) + ε < kthThreshold ℓ M' k`). -/
theorem reactivate_restores_deactivated_invariant {ℓ u : V → ℝ} {ε : ℝ} {k : ℕ}
    {M : Finset V} (hε : 0 < ε) (hk1 : 1 ≤ k) (hMcard : k ≤ M.card)
    (hM : M.Nonempty) :
    let M' := reactivate ℓ u ε M hM
    k ≤ M'.card ∧ ∀ w : V, w ∉ M' → u w - ε < kthThreshold ℓ M' k := by
  set M' := reactivate ℓ u ε M hM
  have hsub : M ⊆ M' := subset_reactivate ℓ u ε M hM
  have hcard' : k ≤ M'.card := hMcard.trans (Finset.card_le_card hsub)
  refine ⟨hcard', fun w hw ↦ ?_⟩
  obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hMcard
  have hTM' : T ⊆ M' := hTM.trans hsub
  have hTge : ∀ y ∈ T, M.inf' hM ℓ ≤ ℓ y := fun y hy ↦ Finset.inf'_le ℓ (hTM hy)
  have hthresh : M.inf' hM ℓ ≤ kthThreshold ℓ M' k :=
    le_kthThreshold_of_exists_subset hk1 hTM' hTcard hTge
  have hnot : ¬ (M.inf' hM ℓ - ε ≤ u w) := fun hge ↦
    hw ((mem_reactivate_iff hM).mpr (Or.inr hge))
  push Not at hnot
  linarith

/-- **End-to-end correctness and termination of Algorithm 2**:
starting from an active set `M` with `1 ≤ k ≤ |M|` after a dynamic batch update `(I, D)` at round
`r ≥ 1`, updating `(ω', c', ℓ', u')` via `dynamicRunLevels` (and `dynamicRecomputeUpperAll`),
reactivating nodes via `reactivate`, and running Algorithm 1's continuation loop
`staticIterFrom` on `G' = updatedGraph G I D`:
1. Always terminates in finitely many additional iterations `t : ℕ`;
2. At any converged step `t`, yields a valid `ε`-separated top-`k` Katz ranking of `G'`. -/
theorem dynamic_continue_sound_and_terminates {G I D : Digraph V}
    (hI : Disjoint I G) (hD : D ≤ G)
    {α ε : ℝ} {k r : ℕ} (undirected : Bool)
    (hSymm : undirected = true → ∀ ⦃x y : V⦄, (updatedGraph G I D).Adj x y →
      (updatedGraph G I D).Adj y x)
    (hα0 : 0 ≤ α) (hα' : α * (maxOutDegree (updatedGraph G I D) : ℝ) < 1) (hε : 0 < ε)
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) {M : Finset V} (hMcard : k ≤ M.card)
    (hM : M.Nonempty) :
    let G' := updatedGraph G I D
    let ℓ' := dynamicRecomputeLower G I D α undirected r
    let u' := dynamicRecomputeUpperAll G I D α r
    let M' := reactivate ℓ' u' ε M hM
    (∃ t : ℕ, convergedCheck (staticIterFrom G' α ε k undirected r M' t).lower
      (staticIterFrom G' α ε k undirected r M' t).upper ε k
      (staticIterFrom G' α ε k undirected r M' t).active) ∧
    (∀ t : ℕ,
      convergedCheck (staticIterFrom G' α ε k undirected r M' t).lower
        (staticIterFrom G' α ε k undirected r M' t).upper ε k
        (staticIterFrom G' α ε k undirected r M' t).active →
      let st := staticIterFrom G' α ε k undirected r M' t
      let Mfin := deactivateStep st.lower st.upper ε k st.active
      let L := sortByDesc st.lower Mfin
      L.Nodup ∧ L.length = k ∧
      (∀ ⦃i j : ℕ⦄ (hij : i < j) (hj : j < L.length),
        IsEpsSeparated st.lower st.upper ε (L[i]'(lt_trans hij hj)) (L[j]'hj) ∧
        katzCentrality G' α (L[j]'hj) < katzCentrality G' α (L[i]'(lt_trans hij hj)) + ε) ∧
      (∀ ⦃i : ℕ⦄ (hi : i < L.length) ⦃x : V⦄, x ∉ L →
        IsEpsSeparated st.lower st.upper ε (L[i]'hi) x ∧
        katzCentrality G' α x < katzCentrality G' α (L[i]'hi) + ε)) := by
  set G' := updatedGraph G I D
  set ℓ' := dynamicRecomputeLower G I D α undirected r
  set u' := dynamicRecomputeUpperAll G I D α r
  have hℓ'_eq : ℓ' = selectLowerBound G' α undirected r := by
    funext w; exact dynamicRecomputeLower_eq hI hD α undirected r w
  have hu'_eq : u' = upperBound G' α r := by
    funext w; exact dynamicRecomputeUpperAll_eq hI hD α r w
  set M' := reactivate ℓ' u' ε M hM
  obtain ⟨hM'card, hM'inv⟩ := reactivate_restores_deactivated_invariant
    (ℓ := ℓ') (u := u') hε hk1 hMcard hM
  have hinit : ∀ x : V, x ∉ M' →
      upperBound G' α r x - ε < kthThreshold (selectLowerBound G' α undirected r) M' k := by
    intro x hx
    rw [← hℓ'_eq, ← hu'_eq]
    exact hM'inv x hx
  constructor
  · obtain ⟨t, _, hconv⟩ := staticIterFrom_terminates G' k undirected hα0 hα' hε r M'
    exact ⟨t, hconv⟩
  · intro t hconv
    exact staticIterFrom_converged_sound G' undirected hSymm hα0 hα' hk1 hM'card
      (fun h0 ↦ (by omega : False).elim) hinit (by omega) hconv

end ReactivationAndContinuation

end Papers.arxiv_1807_03847

end
