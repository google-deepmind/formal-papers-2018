module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.BellBounds
public import Papers.arxiv_1804_02160.FBS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Forbidden-Component ZDD `Z_𝒮` and Repaired Lemma 1 (`arXiv:1804.02160`, Section 3.2)

This module constructs the frontier-based ZDD `forbiddenZDD` (`Z_𝒮`, `main.tex:305-324`)
representing the family `𝒮` (`forbiddenComponents G p L`) of all nonempty connected subgraphs of
`G` with total vertex weight strictly below `L`, and proves:

- `forbiddenZDD_mem_family_iff`: exact soundness and completeness
  `A ∈ (forbiddenZDD edgeOrder p L).family ↔ edgeSetOf edgeOrder A ∈ forbiddenComponents G p L`.
- `forbiddenZDD_width_le` (repaired Lemma 1, `main.tex:322-324`): for positive vertex weights
  `∀ v, 1 ≤ p v` and `1 ≤ L`, the width of `Z_𝒮` satisfies
  `(forbiddenZDD edgeOrder p L).width ≤ Nat.bell (maxFrontierWidth edgeOrder + 1) * L`.
  (The paper's literal statement `O(B_f L)` omits the empty/untouched frontier-vertex state;
  `ForbiddenZDDLowerBound.lean` proves that `O(B_f L)` fails asymptotically for every ZDD
  representing `𝒮`.)
- Leveledness lemmas `forbiddenZDD_root_label` and `forbiddenZDD_child_label` for subsetting.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

/-! ### Edge Endpoint Sets and Connectivity Helpers -/

section GraphHelpersDecEq

variable {V : Type*} [DecidableEq V]

/-- The finite set `{u, v}` of endpoints of an undirected edge `e = s(u, v)`. -/
def edgeVerts (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ Finset.pair_comm u v⟩ e

@[simp]
theorem mem_edgeVerts {v : V} {e : Sym2 V} : v ∈ edgeVerts e ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ x y => simp [edgeVerts]

theorem edgeVerts_nonempty (e : Sym2 V) : (edgeVerts e).Nonempty := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, by simp [edgeVerts]⟩

theorem card_edgeVerts_of_not_isDiag {e : Sym2 V} (h : ¬ e.IsDiag) : (edgeVerts e).card = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mk_isDiag_iff] at h
    simp [edgeVerts, Finset.card_pair h]

/-- Inserting a single non-diagonal edge `e` merges connectivity along `edgeVerts e`: two vertices
are reachable in `partitionGraph (insert e E)` iff they are already reachable in `partitionGraph E`
or both can reach `edgeVerts e` in `partitionGraph E`. -/
theorem reachable_partitionGraph_insert {e : Sym2 V} (hnd : ¬ e.IsDiag) (E : Finset (Sym2 V))
    (x y : V) :
    (partitionGraph (insert e E)).Reachable x y ↔
      (partitionGraph E).Reachable x y ∨
      ((∃ a ∈ edgeVerts e, (partitionGraph E).Reachable x a) ∧
       (∃ b ∈ edgeVerts e, (partitionGraph E).Reachable b y)) := by
  have hsub : partitionGraph E ≤ partitionGraph (insert e E) :=
    partitionGraph_mono (Finset.subset_insert e E)
  have he_conn : ∀ a ∈ edgeVerts e, ∀ b ∈ edgeVerts e,
      (partitionGraph (insert e E)).Reachable a b := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · apply SimpleGraph.Adj.reachable
      rw [partitionGraph_adj]
      refine ⟨?_, hab⟩
      have hEq : s(a, b) = e := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeVerts, Sym2.mem_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
      rw [hEq]
      exact Finset.mem_insert_self e E
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u z v hadj _ ih =>
      rw [partitionGraph_adj, Finset.mem_insert] at hadj
      rcases hadj with ⟨rfl | hE, hne⟩
      · have hu_ev : u ∈ edgeVerts s(u, z) := mem_edgeVerts.mpr (Sym2.mem_mk_left u z)
        have hz_ev : z ∈ edgeVerts s(u, z) := mem_edgeVerts.mpr (Sym2.mem_mk_right u z)
        rcases ih with hzv | ⟨_, ⟨b, hb, hbv⟩⟩
        · exact Or.inr ⟨⟨u, hu_ev, SimpleGraph.Reachable.refl u⟩, ⟨z, hz_ev, hzv⟩⟩
        · exact Or.inr ⟨⟨u, hu_ev, SimpleGraph.Reachable.refl u⟩, ⟨b, hb, hbv⟩⟩
      · have huz : (partitionGraph E).Reachable u z :=
          SimpleGraph.Adj.reachable (partitionGraph_adj.mpr ⟨hE, hne⟩)
        rcases ih with hzv | ⟨⟨a, ha, hza⟩, ⟨b, hb, hbv⟩⟩
        · exact Or.inl (huz.trans hzv)
        · exact Or.inr ⟨⟨a, ha, huz.trans hza⟩, ⟨b, hb, hbv⟩⟩
  · rintro (h | ⟨⟨a, ha, hxa⟩, ⟨b, hb, hby⟩⟩)
    · exact h.mono hsub
    · exact ((hxa.mono hsub).trans (he_conn a ha b hb)).trans (hby.mono hsub)

/-- Splitting an indexed edge set `edgeSetOf edgeOrder A` at level `k` into prefix `< k` and
suffix `≥ k`. -/
theorem edgeSetOf_eq_prefix_union_suffix {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) (A : Finset (Fin m)) (k : ℕ) :
    edgeSetOf edgeOrder A =
      edgeSetOf edgeOrder (A.filter (·.1 < k)) ∪ edgeSetOf edgeOrder (A.filter (k ≤ ·.1)) := by
  ext e
  simp only [mem_edgeSetOf_iff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨i, hiA, rfl⟩
    by_cases hik : i.1 < k
    · exact Or.inl ⟨i, ⟨hiA, hik⟩, rfl⟩
    · exact Or.inr ⟨i, ⟨hiA, Nat.le_of_not_lt hik⟩, rfl⟩
  · rintro (⟨i, ⟨hiA, _⟩, rfl⟩ | ⟨i, ⟨hiA, _⟩, rfl⟩)
    · exact ⟨i, hiA, rfl⟩
    · exact ⟨i, hiA, rfl⟩

omit [DecidableEq V] in
theorem edgeSetOf_filter_lt_subset_edgesBefore {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) (A : Finset (Fin m)) (k : ℕ) :
    edgeSetOf edgeOrder (A.filter (·.1 < k)) ⊆ edgesBefore edgeOrder k := by
  intro e he
  rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
  exact (mem_edgesBefore_iff edgeOrder).mpr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

omit [DecidableEq V] in
theorem edgeSetOf_filter_ge_subset_edgesFrom {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) (A : Finset (Fin m)) (k : ℕ) :
    edgeSetOf edgeOrder (A.filter (k ≤ ·.1)) ⊆ edgesFrom edgeOrder k := by
  intro e he
  rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
  exact (mem_edgesFrom_iff edgeOrder).mpr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

theorem edgeSetOf_filter_lt_succ {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) (A : Finset (Fin m)) {k : ℕ} (hk : k < m) :
    edgeSetOf edgeOrder (A.filter (·.1 < k + 1)) =
      if (⟨k, hk⟩ : Fin m) ∈ A then
        insert (edgeAt edgeOrder ⟨k, hk⟩) (edgeSetOf edgeOrder (A.filter (·.1 < k)))
      else
        edgeSetOf edgeOrder (A.filter (·.1 < k)) := by
  split_ifs with hmem
  · ext e
    simp only [mem_edgeSetOf_iff, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hjA, hjlt⟩, rfl⟩
      by_cases hjk : j.1 = k
      · left; congr 1; exact Fin.ext hjk
      · right; exact ⟨j, ⟨hjA, by omega⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hjA, hjlt⟩, rfl⟩)
      · exact ⟨⟨k, hk⟩, ⟨hmem, Nat.lt_succ_self k⟩, rfl⟩
      · exact ⟨j, ⟨hjA, Nat.lt_succ_of_lt hjlt⟩, rfl⟩
  · ext e
    simp only [mem_edgeSetOf_iff, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hjA, hjlt⟩, rfl⟩
      refine ⟨j, ⟨hjA, ?_⟩, rfl⟩
      by_contra hge
      have hjk : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      exact hmem (hjk ▸ hjA)
    · rintro ⟨j, ⟨hjA, hjlt⟩, rfl⟩
      exact ⟨j, ⟨hjA, Nat.lt_succ_of_lt hjlt⟩, rfl⟩

end GraphHelpersDecEq

theorem bell_mono : Monotone Nat.bell := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Nat.bell_succ]
  have hmem : (0 : ℕ) ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
  calc
    Nat.bell n = n.choose 0 * (n - 0).bell := by simp
    _ ≤ ∑ i ∈ Finset.Iic n, n.choose i * (n - i).bell :=
      Finset.single_le_sum (f := fun i ↦ n.choose i * (n - i).bell) (fun _ _ ↦ Nat.zero_le _) hmem

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeDom_singleton_eq_edgeVerts (e : Sym2 V) : edgeDom {e} = edgeVerts e := by
  ext v; simp

theorem edgeDom_insert_eq (e : Sym2 V) (E : Finset (Sym2 V)) :
    edgeDom (insert e E) = edgeVerts e ∪ edgeDom E := by
  rw [edgeDom_insert, edgeDom_singleton_eq_edgeVerts]

theorem edgeDomWeight_insert (p : V → ℕ) (e : Sym2 V) (E : Finset (Sym2 V)) :
    edgeDomWeight p (insert e E) = edgeDomWeight p E + ∑ x ∈ edgeVerts e \ edgeDom E, p x := by
  rw [edgeDomWeight_eq_sum, edgeDomWeight_eq_sum, edgeDom_insert_eq]
  have hEq : edgeVerts e ∪ edgeDom E = edgeDom E ∪ (edgeVerts e \ edgeDom E) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hEq, Finset.sum_union Finset.disjoint_sdiff]

theorem edgeDomWeight_mono {p : V → ℕ} {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeDomWeight p E₁ ≤ edgeDomWeight p E₂ := by
  rw [edgeDomWeight_eq_sum, edgeDomWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset (edgeDom_mono h)

theorem two_le_edgeDomWeight_of_nonempty {G : SimpleGraph V} {p : V → ℕ} (hp : ∀ v, 1 ≤ p v)
    {E : Finset (Sym2 V)} (hEG : E ⊆ graphEdges G) (hE : E.Nonempty) :
    2 ≤ edgeDomWeight p E := by
  obtain ⟨e, he⟩ := hE
  have heG : e ∈ G.edgeSet := mem_graphEdges.mp (hEG he)
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
  have hsub : edgeVerts e ⊆ edgeDom E := by
    intro v hv
    exact mem_edgeDom.mpr ⟨e, he, mem_edgeVerts.mp hv⟩
  rw [edgeDomWeight_eq_sum]
  calc
    2 = (edgeVerts e).card := (card_edgeVerts_of_not_isDiag hnd).symm
    _ = ∑ _v ∈ edgeVerts e, 1 := by simp
    _ ≤ ∑ v ∈ edgeVerts e, p v := Finset.sum_le_sum fun v _ ↦ hp v
    _ ≤ ∑ v ∈ edgeDom E, p v := Finset.sum_le_sum_of_subset hsub

/-- A component of `E_pre ⊆ edgesBefore k` that is completely disjoint from `frontier k` cannot
gain any new reachable vertices when edges from `edgesFrom k` are added. -/
theorem reachable_of_union_disjoint_frontier {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ} {E_pre E_post : Finset (Sym2 V)}
    (hpre : E_pre ⊆ edgesBefore edgeOrder k) (hpost : E_post ⊆ edgesFrom edgeOrder k)
    {u v : V} (hu : u ∈ edgeDom E_pre)
    (hdisj : ∀ z, (partitionGraph E_pre).Reachable u z → z ∉ frontier edgeOrder k)
    (hreach : (partitionGraph (E_pre ∪ E_post)).Reachable u v) :
    (partitionGraph E_pre).Reachable u v := by
  rcases hreach with ⟨w⟩
  have hwalk : ∀ {x y : V} (p : (partitionGraph (E_pre ∪ E_post)).Walk x y),
      (partitionGraph E_pre).Reachable u x → (partitionGraph E_pre).Reachable u y := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hadj _ ih =>
      intro hux
      apply ih
      rw [partitionGraph_adj, Finset.mem_union] at hadj
      rcases hadj with ⟨hEpre | hEpost, hne⟩
      · exact hux.trans (SimpleGraph.Adj.reachable (partitionGraph_adj.mpr ⟨hEpre, hne⟩))
      · exfalso
        have hx_post : x ∈ edgeDom (edgesFrom edgeOrder k) :=
          edgeDom_mono hpost (mem_edgeDom.mpr ⟨s(x, z), hEpost, Sym2.mem_mk_left x z⟩)
        have hx_pre : x ∈ edgeDom (edgesBefore edgeOrder k) := by
          by_cases hxu : x = u
          · exact edgeDom_mono hpre (hxu ▸ hu)
          · rcases hux with ⟨q⟩
            cases q with
            | nil => exact absurd rfl hxu
            | @cons _ w' _ hadj' q' =>
              have hlast : x ∈ edgeDom E_pre := by
                have hrev := q'.reverse
                cases hrev with
                | nil =>
                  rw [partitionGraph_adj] at hadj'
                  exact mem_edgeDom.mpr ⟨s(u, x), hadj'.1, Sym2.mem_mk_right u x⟩
                | @cons _ w'' _ hadj'' _ =>
                  rw [partitionGraph_adj] at hadj''
                  exact mem_edgeDom.mpr ⟨s(x, w''), hadj''.1, Sym2.mem_mk_left x w''⟩
              exact edgeDom_mono hpre hlast
        exact hdisj x hux ((mem_frontier_inter_iff edgeOrder).mpr ⟨hx_pre, hx_post⟩)
  exact hwalk w (SimpleGraph.Reachable.refl u)

/-- Frontier monotonicity helper: any vertex in `edgeDom (insert e E_k) ∩ frontier (k + 1)`
lies in `frontier k ∪ edgeVerts e`. -/
theorem mem_frontier_succ_subset {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) {i : Fin m} {E_k : Finset (Sym2 V)}
    (hEk : E_k ⊆ edgesBefore edgeOrder i.1) {v : V}
    (hv_dom : v ∈ edgeDom (insert (edgeAt edgeOrder i) E_k))
    (hv_f : v ∈ frontier edgeOrder (i.1 + 1)) :
    v ∈ frontier edgeOrder i.1 ∨ v ∈ edgeVerts (edgeAt edgeOrder i) := by
  rw [edgeDom_insert_eq, Finset.mem_union] at hv_dom
  rcases hv_dom with hv_e | hv_Ek
  · exact Or.inr hv_e
  · left
    rw [mem_frontier_inter_iff] at hv_f ⊢
    exact ⟨edgeDom_mono hEk hv_Ek, edgeDom_mono (edgesFrom_succ_subset edgeOrder i.1) hv_f.2⟩

/-- Any vertex in `edgeDom E_k ∩ frontier (k + 1)` already lies in `frontier k`. -/
theorem mem_frontier_of_mem_edgeDom_and_succ {G : SimpleGraph V} {m : ℕ}
    (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ} {E_k : Finset (Sym2 V)}
    (hEk : E_k ⊆ edgesBefore edgeOrder k) {v : V}
    (hv_dom : v ∈ edgeDom E_k) (hv_f : v ∈ frontier edgeOrder (k + 1)) :
    v ∈ frontier edgeOrder k := by
  rw [mem_frontier_inter_iff] at hv_f ⊢
  exact ⟨edgeDom_mono hEk hv_dom, edgeDom_mono (edgesFrom_succ_subset edgeOrder k) hv_f.2⟩

end GraphHelpers

/-! ### Frontier-Based Construction of `Z_𝒮` (`Sec. 3.2`, `main.tex:305-324`) -/

/-- Frontier-based search state for constructing `Z_𝒮` (`Sec. 3.2`):
- `empty`: no edge selected yet.
- `finished`: a single nonempty connected component of weight `< L` has already left the frontier.
- `active blocks w`: a nonempty prefix of weight `w < L` whose active connected components
  intersect the current frontier in the pairwise-disjoint nonempty sets `blocks`. -/
inductive ForbiddenState (V : Type*) where
  | empty : ForbiddenState V
  | finished : ForbiddenState V
  | active (blocks : Finset (Finset V)) (w : ℕ) : ForbiddenState V
  deriving DecidableEq

section ForbiddenZDDConstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- Transition step of `forbiddenZDD` at edge `i : Fin m` on Boolean choice `b`. -/
def forbiddenStep {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (i : Fin m) (st : ForbiddenState V) (b : Bool) : Option (ForbiddenState V) :=
  let F_next := frontier edgeOrder (i.1 + 1)
  let e := edgeAt edgeOrder i
  let ev := edgeVerts e
  match st, b with
  | .empty, false =>
    if i.1 + 1 < m then some .empty else none
  | .finished, false =>
    some .finished
  | .finished, true =>
    none
  | .empty, true =>
    let w' := ∑ x ∈ ev, p x
    if w' < L then
      let B' := ev ∩ F_next
      if B'.Nonempty then some (.active {B'} w') else some .finished
    else none
  | .active blocks w, false =>
    if ∀ B ∈ blocks, (B ∩ F_next).Nonempty then
      some (.active (blocks.image (· ∩ F_next)) w)
    else if blocks.card = 1 then
      some .finished
    else none
  | .active blocks w, true =>
    let w' := w + ∑ x ∈ ev \ blocks.biUnion id, p x
    if w' < L then
      let touched := blocks.filter fun B ↦ ¬ Disjoint B ev
      let untouched := blocks.filter fun B ↦ Disjoint B ev
      let merged := ev ∪ touched.biUnion id
      let blocks1 := insert merged untouched
      if ∀ B ∈ blocks1, (B ∩ F_next).Nonempty then
        some (.active (blocks1.image (· ∩ F_next)) w')
      else if blocks1.card = 1 then
        some .finished
      else none
    else none

/-- The frontier-based ZDD `Z_𝒮` (`Sec. 3.2`, `main.tex:305-324`) representing the family
`forbiddenComponents G p L` of nonempty connected subgraphs of `G` with total weight `< L`. -/
def forbiddenZDD {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ) :
    ZDD m :=
  fbsBuildZDD .empty (forbiddenStep edgeOrder p L) false

/-- Prefix invariant characterizing the state `st : ForbiddenState V` reached after scanning
the prefix `E_k ⊆ edgesBefore edgeOrder k`. -/
private def ForbiddenPrefixInv {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (k : ℕ) (E_k : Finset (Sym2 V)) : ForbiddenState V → Prop
  | .empty => E_k = ∅
  | .finished =>
    E_k.Nonempty ∧ IsConnectedEdgeSet G E_k ∧ edgeDomWeight p E_k < L ∧
      Disjoint (edgeDom E_k) (frontier edgeOrder k)
  | .active blocks w =>
    E_k.Nonempty ∧
    edgeDomWeight p E_k = w ∧
    w < L ∧
    blocks.Nonempty ∧
    (∀ B ∈ blocks, B.Nonempty ∧ B ⊆ edgeDom E_k ∩ frontier edgeOrder k) ∧
    blocks.biUnion id = edgeDom E_k ∩ frontier edgeOrder k ∧
    (blocks : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ u ∈ edgeDom E_k, ∃ B ∈ blocks, ∃ v ∈ B, (partitionGraph E_k).Reachable u v) ∧
    (∀ u ∈ edgeDom E_k ∩ frontier edgeOrder k, ∀ v ∈ edgeDom E_k ∩ frontier edgeOrder k,
      (partitionGraph E_k).Reachable u v ↔ ∃ B ∈ blocks, u ∈ B ∧ v ∈ B)

private theorem no_extension_of_finished {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {E_pre E_post : Finset (Sym2 V)}
    (hpre : E_pre ⊆ edgesBefore edgeOrder k) (hpost : E_post ⊆ edgesFrom edgeOrder k)
    (hpre_ne : E_pre.Nonempty) (hdisj : Disjoint (edgeDom E_pre) (frontier edgeOrder k))
    (hpost_ne : E_post.Nonempty) :
    ¬ IsConnectedEdgeSet G (E_pre ∪ E_post) := by
  intro hconn
  obtain ⟨e1, he1⟩ := hpre_ne
  obtain ⟨e2, he2⟩ := hpost_ne
  obtain ⟨u, hu1⟩ := edgeVerts_nonempty e1
  obtain ⟨v, hv2⟩ := edgeVerts_nonempty e2
  have hu_pre : u ∈ edgeDom E_pre := mem_edgeDom.mpr ⟨e1, he1, mem_edgeVerts.mp hu1⟩
  have hu_u : u ∈ edgeDom (E_pre ∪ E_post) := edgeDom_mono Finset.subset_union_left hu_pre
  have hv_post : v ∈ edgeDom E_post := mem_edgeDom.mpr ⟨e2, he2, mem_edgeVerts.mp hv2⟩
  have hv_u : v ∈ edgeDom (E_pre ∪ E_post) := edgeDom_mono Finset.subset_union_right hv_post
  have hreach_uv : (partitionGraph (E_pre ∪ E_post)).Reachable u v :=
    (isConnectedEdgeSet_iff.mp hconn).2 u hu_u v hv_u
  have hno_front : ∀ z, (partitionGraph E_pre).Reachable u z → z ∉ frontier edgeOrder k := by
    intro z hrz
    have hz_pre : z ∈ edgeDom E_pre := by
      by_cases hzu : z = u
      · exact hzu ▸ hu_pre
      · rcases hrz with ⟨w⟩
        cases w with
        | nil => exact absurd rfl hzu
        | @cons _ _ _ hadj q =>
          have hrev := q.reverse
          cases hrev with
          | nil =>
            rw [partitionGraph_adj] at hadj
            exact mem_edgeDom.mpr ⟨s(u, z), hadj.1, Sym2.mem_mk_right u z⟩
          | @cons _ _ _ hadj' _ =>
            rw [partitionGraph_adj] at hadj'
            exact mem_edgeDom.mpr ⟨s(z, _), hadj'.1, Sym2.mem_mk_left z _⟩
    exact Finset.disjoint_left.mp hdisj hz_pre
  have hreach_pre : (partitionGraph E_pre).Reachable u v :=
    reachable_of_union_disjoint_frontier edgeOrder hpre hpost hu_pre hno_front hreach_uv
  have hv_pre : v ∈ edgeDom E_pre := by
    by_cases hvu : v = u
    · exact hvu ▸ hu_pre
    · rcases hreach_pre with ⟨w⟩
      cases w with
      | nil => exact absurd rfl hvu
      | @cons _ _ _ hadj q =>
        have hrev := q.reverse
        cases hrev with
        | nil =>
          rw [partitionGraph_adj] at hadj
          exact mem_edgeDom.mpr ⟨s(u, v), hadj.1, Sym2.mem_mk_right u v⟩
        | @cons _ _ _ hadj' _ =>
          rw [partitionGraph_adj] at hadj'
          exact mem_edgeDom.mpr ⟨s(v, _), hadj'.1, Sym2.mem_mk_left v _⟩
  have hv_front : v ∈ frontier edgeOrder k :=
    (mem_frontier_inter_iff edgeOrder).mpr ⟨edgeDom_mono hpre hv_pre, edgeDom_mono hpost hv_post⟩
  exact Finset.disjoint_left.mp hdisj hv_pre hv_front

/-- Helper for restricting a partition `blocks1` of `edgeDom E' ∩ (F_k ∪ ev)` to `F_next`:
handles both `b = false` and `b = true` uniformly. -/
private theorem restrict_blocks_step {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) {i : Fin m} {E' : Finset (Sym2 V)}
    (hE'sub : E' ⊆ edgesBefore edgeOrder (i.1 + 1)) (hE'ne : E'.Nonempty)
    (hw : edgeDomWeight p E' < L)
    {blocks1 : Finset (Finset V)} (hb1_ne : blocks1.Nonempty)
    (hb1_mem : ∀ B ∈ blocks1, B.Nonempty ∧ B ⊆ edgeDom E')
    (hb1_cov : edgeDom E' ∩ frontier edgeOrder (i.1 + 1) ⊆ blocks1.biUnion id)
    (hb1_disj : (blocks1 : Set (Finset V)).PairwiseDisjoint id)
    (hb1_reach : ∀ u ∈ edgeDom E', ∃ B ∈ blocks1, ∃ v ∈ B, (partitionGraph E').Reachable u v)
    (hb1_iff : ∀ u ∈ blocks1.biUnion id, ∀ v ∈ blocks1.biUnion id,
      (partitionGraph E').Reachable u v ↔ ∃ B ∈ blocks1, u ∈ B ∧ v ∈ B) :
    let F_next := frontier edgeOrder (i.1 + 1)
    let res : Option (ForbiddenState V) :=
      if ∀ B ∈ blocks1, (B ∩ F_next).Nonempty then
        some (.active (blocks1.image (· ∩ F_next)) (edgeDomWeight p E'))
      else if blocks1.card = 1 then
        some .finished
      else none
    (∀ st', res = some st' → ForbiddenPrefixInv edgeOrder p L (i.1 + 1) E' st') ∧
    (res = none → ∀ E_post ⊆ edgesFrom edgeOrder (i.1 + 1),
      ¬ IsConnectedEdgeSet G (E' ∪ E_post)) := by
  intro F_next res
  constructor
  · intro st' hres
    dsimp only [res] at hres
    split_ifs at hres with hall hcard1
    · injection hres with hst
      subst hst
      refine ⟨hE'ne, rfl, hw, hb1_ne.image _, ?_, ?_, ?_, ?_, ?_⟩
      · intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        refine ⟨hall B hB, ?_⟩
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxF⟩
        exact Finset.mem_inter.mpr ⟨(hb1_mem B hB).2 hxB, hxF⟩
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_inter]
        constructor
        · rintro ⟨_, ⟨B, hB, rfl⟩, hxBF⟩
          rcases Finset.mem_inter.mp hxBF with ⟨hxB, hxF⟩
          exact ⟨(hb1_mem B hB).2 hxB, hxF⟩
        · rintro ⟨hxE, hxF⟩
          have hx_bi := hb1_cov (Finset.mem_inter.mpr ⟨hxE, hxF⟩)
          rcases Finset.mem_biUnion.mp hx_bi with ⟨B, hB, hxB⟩
          exact ⟨B ∩ F_next, ⟨B, hB, rfl⟩, Finset.mem_inter.mpr ⟨hxB, hxF⟩⟩
      · intro B₁ hB₁ B₂ hB₂ hne
        rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
        have hAne : A₁ ≠ A₂ := fun h ↦ hne (by rw [h])
        have hd : Disjoint A₁ A₂ := hb1_disj hA₁ hA₂ hAne
        change Disjoint (A₁ ∩ F_next) (A₂ ∩ F_next)
        exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
      · intro u hu
        rcases hb1_reach u hu with ⟨B, hB, v, hvB, huv⟩
        obtain ⟨w, hwBF⟩ := hall B hB
        have hv_bi : v ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩
        have hw_bi : w ∈ blocks1.biUnion id :=
          Finset.mem_biUnion.mpr ⟨B, hB, (Finset.mem_inter.mp hwBF).1⟩
        have hvw : (partitionGraph E').Reachable v w :=
          (hb1_iff v hv_bi w hw_bi).mpr ⟨B, hB, hvB, (Finset.mem_inter.mp hwBF).1⟩
        exact ⟨B ∩ F_next, Finset.mem_image_of_mem _ hB, w, hwBF, huv.trans hvw⟩
      · intro u hu v hv
        have hu_bi := hb1_cov hu
        have hv_bi := hb1_cov hv
        rw [hb1_iff u hu_bi v hv_bi]
        constructor
        · rintro ⟨B, hB, huB, hvB⟩
          exact ⟨B ∩ F_next, Finset.mem_image_of_mem _ hB,
            Finset.mem_inter.mpr ⟨huB, (Finset.mem_inter.mp hu).2⟩,
            Finset.mem_inter.mpr ⟨hvB, (Finset.mem_inter.mp hv).2⟩⟩
        · rintro ⟨_, hB', huB', hvB'⟩
          rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
          exact ⟨B, hB, (Finset.mem_inter.mp huB').1, (Finset.mem_inter.mp hvB').1⟩
    · injection hres with hst
      subst hst
      obtain ⟨B₀, hB₀eq⟩ := Finset.card_eq_one.mp hcard1
      have hB₀_mem : B₀ ∈ blocks1 := hB₀eq ▸ Finset.mem_singleton_self B₀
      have hB₀_empty : ¬ (B₀ ∩ F_next).Nonempty := by
        push Not at hall
        rcases hall with ⟨B, hB, hemp⟩
        rw [hB₀eq, Finset.mem_singleton] at hB
        subst hB
        exact fun hne ↦ by
          obtain ⟨x, hx⟩ := hne
          rw [hemp] at hx
          exact Finset.notMem_empty x hx
      refine ⟨hE'ne, isConnectedEdgeSet_iff.mpr
        ⟨hE'sub.trans (edgesBefore_subset_graphEdges edgeOrder _), ?_⟩, hw, ?_⟩
      · intro u hu v hv
        rcases hb1_reach u hu with ⟨B₁, hB₁, a, ha, hua⟩
        rcases hb1_reach v hv with ⟨B₂, hB₂, b, hb, hvb⟩
        rw [hB₀eq, Finset.mem_singleton] at hB₁ hB₂
        rw [hB₁] at ha
        rw [hB₂] at hb
        have ha_bi : a ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B₀, hB₀_mem, ha⟩
        have hb_bi : b ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B₀, hB₀_mem, hb⟩
        have hab : (partitionGraph E').Reachable a b :=
          (hb1_iff a ha_bi b hb_bi).mpr ⟨B₀, hB₀_mem, ha, hb⟩
        exact (hua.trans hab).trans hvb.symm
      · rw [Finset.disjoint_left]
        intro x hxE hxF
        have hx_bi := hb1_cov (Finset.mem_inter.mpr ⟨hxE, hxF⟩)
        rcases Finset.mem_biUnion.mp hx_bi with ⟨B, hB, hxB⟩
        rw [hB₀eq, Finset.mem_singleton] at hB
        subst hB
        exact hB₀_empty ⟨x, Finset.mem_inter.mpr ⟨hxB, hxF⟩⟩
  · intro hnone E_post hpost hconn
    dsimp only [res] at hnone
    split_ifs at hnone with hall hcard1
    push Not at hall
    rcases hall with ⟨B₁, hB₁, hB₁_empty⟩
    have hcard_ge2 : 2 ≤ blocks1.card := by
      have hpos : 0 < blocks1.card := Finset.Nonempty.card_pos hb1_ne
      omega
    obtain ⟨B₂, hB₂, hB₁₂⟩ : ∃ B₂ ∈ blocks1, B₂ ≠ B₁ := by
      by_contra h
      push Not at h
      have hsub : blocks1 ⊆ {B₁} := fun B hB ↦ Finset.mem_singleton.mpr (h B hB)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨u, hu⟩ := (hb1_mem B₁ hB₁).1
    obtain ⟨v, hv⟩ := (hb1_mem B₂ hB₂).1
    have hu_E' : u ∈ edgeDom E' := (hb1_mem B₁ hB₁).2 hu
    have hv_E' : v ∈ edgeDom E' := (hb1_mem B₂ hB₂).2 hv
    have hreach_uv : (partitionGraph (E' ∪ E_post)).Reachable u v :=
      (isConnectedEdgeSet_iff.mp hconn).2 u (edgeDom_mono Finset.subset_union_left hu_E')
        v (edgeDom_mono Finset.subset_union_left hv_E')
    have hno_front : ∀ z, (partitionGraph E').Reachable u z → z ∉ F_next := by
      intro z huz hzF
      have hz_E' : z ∈ edgeDom E' := by
        by_cases hzu : z = u
        · exact hzu ▸ hu_E'
        · rcases huz with ⟨w⟩
          cases w with
          | nil => exact absurd rfl hzu
          | @cons _ _ _ hadj q =>
            have hrev := q.reverse
            cases hrev with
            | nil =>
              rw [partitionGraph_adj] at hadj
              exact mem_edgeDom.mpr ⟨s(u, z), hadj.1, Sym2.mem_mk_right u z⟩
            | @cons _ _ _ hadj' _ =>
              rw [partitionGraph_adj] at hadj'
              exact mem_edgeDom.mpr ⟨s(z, _), hadj'.1, Sym2.mem_mk_left z _⟩
      have hz_bi := hb1_cov (Finset.mem_inter.mpr ⟨hz_E', hzF⟩)
      have hu_bi : u ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B₁, hB₁, hu⟩
      rcases (hb1_iff u hu_bi z hz_bi).mp huz with ⟨B, hB, huB, hzB⟩
      have hBeq : B = B₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hb1_disj hB hB₁ hne) huB hu
      subst hBeq
      have : z ∈ B ∩ F_next := Finset.mem_inter.mpr ⟨hzB, hzF⟩
      rw [hB₁_empty] at this
      exact Finset.notMem_empty z this
    have hreach_E' : (partitionGraph E').Reachable u v :=
      reachable_of_union_disjoint_frontier edgeOrder hE'sub hpost hu_E' hno_front hreach_uv
    have hu_bi : u ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B₁, hB₁, hu⟩
    have hv_bi : v ∈ blocks1.biUnion id := Finset.mem_biUnion.mpr ⟨B₂, hB₂, hv⟩
    rcases (hb1_iff u hu_bi v hv_bi).mp hreach_E' with ⟨B, hB, huB, hvB⟩
    have h1 : B = B₁ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hb1_disj hB hB₁ hne) huB hu
    have h2 : B = B₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hb1_disj hB hB₂ hne) hvB hv
    exact hB₁₂ (h2.symm.trans h1)

/-- Single-step soundness and completeness of `forbiddenStep` against `ForbiddenPrefixInv`. -/
private theorem forbiddenStep_spec {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (i : Fin m) (E_k : Finset (Sym2 V))
    (hEk : E_k ⊆ edgesBefore edgeOrder i.1) (st : ForbiddenState V)
    (hinv : ForbiddenPrefixInv edgeOrder p L i.1 E_k st) (b : Bool) :
    let E' := if b then insert (edgeAt edgeOrder i) E_k else E_k
    (∀ st', forbiddenStep edgeOrder p L i st b = some st' →
      ForbiddenPrefixInv edgeOrder p L (i.1 + 1) E' st') ∧
    (forbiddenStep edgeOrder p L i st b = none →
      ∀ E_post ⊆ edgesFrom edgeOrder (i.1 + 1),
        (E' ∪ E_post) ∉ forbiddenComponents G p L) := by
  intro E'
  have hE'sub : E' ⊆ edgesBefore edgeOrder (i.1 + 1) := by
    intro e he
    dsimp only [E'] at he
    split_ifs at he
    · rcases Finset.mem_insert.mp he with rfl | hek
      · exact (mem_edgesBefore_iff edgeOrder).mpr ⟨i, Nat.lt_succ_self i.1, rfl⟩
      · exact edgesBefore_subset_succ edgeOrder i.1 (hEk hek)
    · exact edgesBefore_subset_succ edgeOrder i.1 (hEk he)
  have hnd : ¬ (edgeAt edgeOrder i).IsDiag := G.not_isDiag_of_mem_edgeSet (edgeAt_mem_edgeSet _ i)
  cases st with
  | empty =>
    have hEk_empty : E_k = ∅ := hinv
    subst hEk_empty
    cases b with
    | false =>
      have hE'_eq : E' = ∅ := rfl
      constructor
      · intro st' hstep
        simp only [forbiddenStep] at hstep
        split_ifs at hstep with hlt
        injection hstep with hst; subst hst; exact hE'_eq
      · intro hnone E_post hpost hmem
        simp only [forbiddenStep] at hnone
        split_ifs at hnone with hlt
        have hpost_empty : E_post = ∅ := by
          ext e
          simp only [Finset.notMem_empty, iff_false]
          intro he
          rcases (mem_edgesFrom_iff edgeOrder).mp (hpost he) with ⟨j, hj, _⟩
          have := j.2; omega
        rw [hE'_eq, hpost_empty, Finset.empty_union, mem_forbiddenComponents_iff] at hmem
        exact hmem.1.ne_empty rfl
    | true =>
      have hE'_eq : E' = {edgeAt edgeOrder i} := rfl
      have hdom_eq : edgeDom E' = edgeVerts (edgeAt edgeOrder i) := by
        rw [hE'_eq, edgeDom_singleton_eq_edgeVerts]
      have hw_eq : edgeDomWeight p E' = ∑ x ∈ edgeVerts (edgeAt edgeOrder i), p x := by
        rw [edgeDomWeight_eq_sum, hdom_eq]
      have hconn_single :
          ∀ u ∈ edgeVerts (edgeAt edgeOrder i), ∀ v ∈ edgeVerts (edgeAt edgeOrder i),
            (partitionGraph E').Reachable u v := by
        intro u hu v hv
        have hsing : E' = insert (edgeAt edgeOrder i) ∅ := rfl
        rw [hsing]
        exact (reachable_partitionGraph_insert hnd ∅ u v).mpr
          (Or.inr ⟨⟨u, hu, SimpleGraph.Reachable.refl u⟩, ⟨v, hv, SimpleGraph.Reachable.refl v⟩⟩)
      constructor
      · intro st' hstep
        simp only [forbiddenStep] at hstep
        split_ifs at hstep with hw hBne
        · injection hstep with hst; subst hst
          refine ⟨by rw [hE'_eq]; exact Finset.singleton_nonempty _, hw_eq, hw,
            Finset.singleton_nonempty _, ?_, ?_, ?_, ?_, ?_⟩
          · intro B hB
            rw [Finset.mem_singleton.mp hB]
            exact ⟨hBne, by rw [hdom_eq]⟩
          · simp [hdom_eq]
          · simp
          · intro u hu
            rw [hdom_eq] at hu
            obtain ⟨v, hv⟩ := hBne
            exact ⟨edgeVerts (edgeAt edgeOrder i) ∩ frontier edgeOrder (i.1 + 1),
              Finset.mem_singleton_self _, v, hv,
              hconn_single u hu v (Finset.mem_inter.mp hv).1⟩
          · intro u hu v hv
            rw [hdom_eq] at hu hv
            simp only [Finset.mem_singleton, exists_eq_left]
            exact ⟨fun _ ↦ ⟨hu, hv⟩, fun _ ↦
              hconn_single u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1⟩
        · injection hstep with hst; subst hst
          refine ⟨by rw [hE'_eq]; exact Finset.singleton_nonempty _,
            isConnectedEdgeSet_iff.mpr
              ⟨hE'sub.trans (edgesBefore_subset_graphEdges edgeOrder _),
                fun u hu v hv ↦ hconn_single u (hdom_eq ▸ hu) v (hdom_eq ▸ hv)⟩,
            hw_eq ▸ hw, ?_⟩
          rw [hdom_eq, Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.mp hBne
      · intro hnone E_post _ hmem
        simp only [forbiddenStep] at hnone
        split_ifs at hnone with hw hBne
        rw [mem_forbiddenComponents_iff] at hmem
        have hle := edgeDomWeight_mono (p := p) (Finset.subset_union_left (s₁ := E') (s₂ := E_post))
        rw [hw_eq] at hle
        omega
  | finished =>
    rcases hinv with ⟨hEk_ne, hconn, hw, hdisj⟩
    cases b with
    | false =>
      have hE'_eq : E' = E_k := rfl
      constructor
      · intro st' hstep
        simp only [forbiddenStep, Option.some.injEq] at hstep
        subst hstep
        refine ⟨hEk_ne, hconn, hw, ?_⟩
        rw [Finset.disjoint_left]
        intro v hvE hvF
        exact Finset.disjoint_left.mp hdisj hvE
          (mem_frontier_of_mem_edgeDom_and_succ edgeOrder hEk hvE hvF)
      · intro hnone; simp [forbiddenStep] at hnone
    | true =>
      have hE'_eq : E' = insert (edgeAt edgeOrder i) E_k := rfl
      constructor
      · intro st' hstep; simp [forbiddenStep] at hstep
      · intro _ E_post hpost hmem
        rw [mem_forbiddenComponents_iff] at hmem
        have hEq : E' ∪ E_post = E_k ∪ insert (edgeAt edgeOrder i) E_post := by
          rw [hE'_eq]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hpost' : insert (edgeAt edgeOrder i) E_post ⊆ edgesFrom edgeOrder i.1 := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact (mem_edgesFrom_iff edgeOrder).mpr ⟨i, le_rfl, rfl⟩
          · exact edgesFrom_succ_subset edgeOrder i.1 (hpost he')
        exact no_extension_of_finished edgeOrder hEk hpost' hEk_ne
          hdisj (Finset.insert_nonempty _ _) (hEq ▸ hmem.2.1)
  | active blocks w =>
    rcases hinv with ⟨hEk_ne, hw_eq, hw_lt, hbl_ne, hbl_mem, hbl_bi, hbl_disj, hbl_reach, hbl_iff⟩
    cases b with
    | false =>
      have hE'_eq : E' = E_k := rfl
      have hcov : edgeDom E' ∩ frontier edgeOrder (i.1 + 1) ⊆ blocks.biUnion id := by
        intro v hv
        rw [hbl_bi, Finset.mem_inter]
        rcases Finset.mem_inter.mp hv with ⟨hvE, hvF⟩
        exact ⟨hvE, mem_frontier_of_mem_edgeDom_and_succ edgeOrder hEk hvE hvF⟩
      have hspec := restrict_blocks_step edgeOrder p L hE'sub hEk_ne (hw_eq ▸ hw_lt)
        hbl_ne (fun B hB ↦ ⟨(hbl_mem B hB).1, (hbl_mem B hB).2.trans Finset.inter_subset_left⟩)
        hcov hbl_disj hbl_reach (by rwa [hbl_bi])
      dsimp only at hspec
      rw [hE'_eq, hw_eq] at hspec
      constructor
      · intro st' hstep
        exact hspec.1 st' hstep
      · intro hnone E_post hpost hmem
        exact hspec.2 hnone E_post hpost (mem_forbiddenComponents_iff.mp hmem).2.1
    | true =>
      have hE'_eq : E' = insert (edgeAt edgeOrder i) E_k := rfl
      let e := edgeAt edgeOrder i
      let ev := edgeVerts e
      have hdom_inter : ev \ blocks.biUnion id = ev \ edgeDom E_k := by
        ext x
        simp only [Finset.mem_sdiff, hbl_bi, Finset.mem_inter]
        constructor
        · rintro ⟨hxev, hnot⟩
          refine ⟨hxev, fun hxE ↦ hnot ⟨hxE, ?_⟩⟩
          exact (mem_frontier_inter_iff edgeOrder).mpr
            ⟨edgeDom_mono hEk hxE,
              mem_edgeDom.mpr ⟨e, (mem_edgesFrom_iff edgeOrder).mpr ⟨i, le_rfl, rfl⟩,
                mem_edgeVerts.mp hxev⟩⟩
        · rintro ⟨hxev, hxnotE⟩
          exact ⟨hxev, fun h ↦ hxnotE h.1⟩
      have hw'_eq : w + ∑ x ∈ ev \ blocks.biUnion id, p x = edgeDomWeight p E' := by
        rw [← hw_eq, hdom_inter, hE'_eq, edgeDomWeight_insert]
      by_cases hw' : w + ∑ x ∈ ev \ blocks.biUnion id, p x < L
      · let touched := blocks.filter fun B ↦ ¬ Disjoint B ev
        let untouched := blocks.filter fun B ↦ Disjoint B ev
        let merged := ev ∪ touched.biUnion id
        let blocks1 := insert merged untouched
        have hbl1_ne : blocks1.Nonempty := Finset.insert_nonempty merged untouched
        have hbl1_mem : ∀ B ∈ blocks1, B.Nonempty ∧ B ⊆ edgeDom E' := by
          intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hBu
          · refine ⟨(edgeVerts_nonempty e).mono Finset.subset_union_left, ?_⟩
            intro x hx
            rw [hE'_eq, edgeDom_insert_eq, Finset.mem_union]
            rcases Finset.mem_union.mp hx with hxev | hxbi
            · exact Or.inl hxev
            · rcases Finset.mem_biUnion.mp hxbi with ⟨C, hCt, hxC⟩
              have hC := (Finset.mem_filter.mp hCt).1
              exact Or.inr (Finset.inter_subset_left ((hbl_mem C hC).2 hxC))
          · have hBbl := (Finset.mem_filter.mp hBu).1
            exact ⟨(hbl_mem B hBbl).1,
              (hbl_mem B hBbl).2.trans (Finset.inter_subset_left.trans
                (edgeDom_mono (Finset.subset_insert _ _)))⟩
        have hbl1_bi : blocks1.biUnion id = ev ∪ (edgeDom E_k ∩ frontier edgeOrder i.1) := by
          ext x
          simp only [blocks1, merged, touched, untouched, Finset.biUnion_insert, id_eq,
            Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, ← hbl_bi]
          constructor
          · rintro ((hxev | ⟨B, ⟨hB, _⟩, hxB⟩) | ⟨B, ⟨hB, _⟩, hxB⟩)
            · exact Or.inl hxev
            · exact Or.inr ⟨B, hB, hxB⟩
            · exact Or.inr ⟨B, hB, hxB⟩
          · rintro (hxev | ⟨B, hB, hxB⟩)
            · exact Or.inl (Or.inl hxev)
            · by_cases hd : Disjoint B ev
              · exact Or.inr ⟨B, ⟨hB, hd⟩, hxB⟩
              · exact Or.inl (Or.inr ⟨B, ⟨hB, hd⟩, hxB⟩)
        have hcov : edgeDom E' ∩ frontier edgeOrder (i.1 + 1) ⊆ blocks1.biUnion id := by
          intro x hx
          rw [hbl1_bi, Finset.mem_union]
          rcases Finset.mem_inter.mp hx with ⟨hxE', hxF⟩
          rcases mem_frontier_succ_subset edgeOrder hEk hxE' hxF with hxFk | hxev
          · by_cases hxev' : x ∈ ev
            · exact Or.inl hxev'
            · rw [hE'_eq, edgeDom_insert_eq, Finset.mem_union] at hxE'
              rcases hxE' with h | hxEk
              · exact absurd h hxev'
              · exact Or.inr (Finset.mem_inter.mpr ⟨hxEk, hxFk⟩)
          · exact Or.inl hxev
        have hbl1_disj : (blocks1 : Set (Finset V)).PairwiseDisjoint id := by
          intro B₁ hB₁ B₂ hB₂ hne
          change Disjoint B₁ B₂
          rcases Finset.mem_insert.mp hB₁ with rfl | hB₁u <;>
          rcases Finset.mem_insert.mp hB₂ with rfl | hB₂u
          · exact absurd rfl hne
          · rcases Finset.mem_filter.mp hB₂u with ⟨hB₂bl, hdisj₂⟩
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_union.mp hx1 with hxev | hxbi
            · exact Finset.disjoint_left.mp hdisj₂ hx2 hxev
            · rcases Finset.mem_biUnion.mp hxbi with ⟨C, hCt, hxC⟩
              rcases Finset.mem_filter.mp hCt with ⟨hCbl, hndisjC⟩
              have hCne : C ≠ B₂ := fun h ↦ hndisjC (h ▸ hdisj₂)
              exact Finset.disjoint_left.mp (hbl_disj hCbl hB₂bl hCne) hxC hx2
          · rcases Finset.mem_filter.mp hB₁u with ⟨hB₁bl, hdisj₁⟩
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_union.mp hx2 with hxev | hxbi
            · exact Finset.disjoint_left.mp hdisj₁ hx1 hxev
            · rcases Finset.mem_biUnion.mp hxbi with ⟨C, hCt, hxC⟩
              rcases Finset.mem_filter.mp hCt with ⟨hCbl, hndisjC⟩
              have hCne : C ≠ B₁ := fun h ↦ hndisjC (h ▸ hdisj₁)
              exact Finset.disjoint_left.mp (hbl_disj hB₁bl hCbl hCne.symm) hx1 hxC
          · exact hbl_disj (Finset.mem_filter.mp hB₁u).1 (Finset.mem_filter.mp hB₂u).1 hne
        have hreach_ev_iff : ∀ u ∈ blocks1.biUnion id,
            (∃ a ∈ ev, (partitionGraph E_k).Reachable u a) ↔ u ∈ merged := by
          intro u hu
          rw [hbl1_bi, Finset.mem_union] at hu
          constructor
          · rintro ⟨a, haev, hua⟩
            rcases hu with huev | huEkF
            · exact Finset.mem_union_left _ huev
            · by_cases hua_eq : u = a
              · exact Finset.mem_union_left _ (hua_eq ▸ haev)
              · have haEk : a ∈ edgeDom E_k := by
                  rcases hua with ⟨w⟩
                  cases w with
                  | nil => exact absurd rfl hua_eq
                  | @cons _ _ _ hadj q =>
                    have hrev := q.reverse
                    cases hrev with
                    | nil =>
                      rw [partitionGraph_adj] at hadj
                      exact mem_edgeDom.mpr ⟨s(u, a), hadj.1, Sym2.mem_mk_right u a⟩
                    | @cons _ _ _ hadj' _ =>
                      rw [partitionGraph_adj] at hadj'
                      exact mem_edgeDom.mpr ⟨s(a, _), hadj'.1, Sym2.mem_mk_left a _⟩
                have haFk : a ∈ frontier edgeOrder i.1 := (mem_frontier_inter_iff edgeOrder).mpr
                  ⟨edgeDom_mono hEk haEk,
                    mem_edgeDom.mpr ⟨e, (mem_edgesFrom_iff edgeOrder).mpr ⟨i, le_rfl, rfl⟩,
                      mem_edgeVerts.mp haev⟩⟩
                rcases (hbl_iff u huEkF a (Finset.mem_inter.mpr ⟨haEk, haFk⟩)).mp hua with
                  ⟨B, hB, huB, haB⟩
                apply Finset.mem_union_right
                refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩, huB⟩
                exact fun hd ↦ Finset.disjoint_left.mp hd haB haev
          · intro hum
            rcases Finset.mem_union.mp hum with huev | hubi
            · exact ⟨u, huev, SimpleGraph.Reachable.refl u⟩
            · rcases Finset.mem_biUnion.mp hubi with ⟨B, hBt, huB⟩
              rcases Finset.mem_filter.mp hBt with ⟨hB, hndisj⟩
              obtain ⟨a, haB, haev⟩ := Finset.not_disjoint_iff.mp hndisj
              have hua := (hbl_iff u ((hbl_mem B hB).2 huB) a ((hbl_mem B hB).2 haB)).mpr
                ⟨B, hB, huB, haB⟩
              exact ⟨a, haev, hua⟩
        have hbl1_reach : ∀ u ∈ edgeDom E', ∃ B ∈ blocks1, ∃ v ∈ B,
            (partitionGraph E').Reachable u v := by
          intro u hu
          rw [hE'_eq, edgeDom_insert_eq, Finset.mem_union] at hu
          rcases hu with huev | huEk
          · exact ⟨merged, Finset.mem_insert_self _ _, u, Finset.mem_union_left _ huev,
              SimpleGraph.Reachable.refl u⟩
          · rcases hbl_reach u huEk with ⟨B, hB, v, hvB, huv⟩
            have huv' : (partitionGraph E').Reachable u v :=
              huv.mono (partitionGraph_mono (Finset.subset_insert _ _))
            by_cases hd : Disjoint B ev
            · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hB, hd⟩), v, hvB, huv'⟩
            · exact ⟨merged, Finset.mem_insert_self _ _, v,
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B,
                  Finset.mem_filter.mpr ⟨hB, hd⟩, hvB⟩), huv'⟩
        have hbl1_iff : ∀ u ∈ blocks1.biUnion id, ∀ v ∈ blocks1.biUnion id,
            (partitionGraph E').Reachable u v ↔ ∃ B ∈ blocks1, u ∈ B ∧ v ∈ B := by
          intro u hu v hv
          rw [hE'_eq, reachable_partitionGraph_insert hnd E_k u v]
          constructor
          · rintro (hEk_uv | ⟨hreach_u, ⟨b, hb, hbv⟩⟩)
            · rcases Finset.mem_union.mp (hbl1_bi ▸ hu) with huev | huEkF
              · have hum : u ∈ merged := Finset.mem_union_left _ huev
                have hvm : v ∈ merged :=
                  (hreach_ev_iff v hv).mp ⟨u, huev, hEk_uv.symm⟩
                exact ⟨merged, Finset.mem_insert_self _ _, hum, hvm⟩
              · rcases Finset.mem_union.mp (hbl1_bi ▸ hv) with hvev | hvEkF
                · have hvm : v ∈ merged := Finset.mem_union_left _ hvev
                  have hum : u ∈ merged := (hreach_ev_iff u hu).mp ⟨v, hvev, hEk_uv⟩
                  exact ⟨merged, Finset.mem_insert_self _ _, hum, hvm⟩
                · rcases (hbl_iff u huEkF v hvEkF).mp hEk_uv with ⟨B, hB, huB, hvB⟩
                  by_cases hd : Disjoint B ev
                  · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hB, hd⟩), huB, hvB⟩
                  · exact ⟨merged, Finset.mem_insert_self _ _,
                      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                        ⟨B, Finset.mem_filter.mpr ⟨hB, hd⟩, huB⟩),
                      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                        ⟨B, Finset.mem_filter.mpr ⟨hB, hd⟩, hvB⟩)⟩
            · exact ⟨merged, Finset.mem_insert_self _ _,
                (hreach_ev_iff u hu).mp hreach_u,
                (hreach_ev_iff v hv).mp ⟨b, hb, hbv.symm⟩⟩
          · rintro ⟨B, hB, huB, hvB⟩
            rcases Finset.mem_insert.mp hB with rfl | hBu
            · obtain ⟨a, haev, hua⟩ := (hreach_ev_iff u hu).mpr huB
              obtain ⟨b, hbev, hvb⟩ := (hreach_ev_iff v hv).mpr hvB
              exact Or.inr ⟨⟨a, haev, hua⟩, ⟨b, hbev, hvb.symm⟩⟩
            · have hBbl := (Finset.mem_filter.mp hBu).1
              exact Or.inl ((hbl_iff u ((hbl_mem B hBbl).2 huB) v ((hbl_mem B hBbl).2 hvB)).mpr
                ⟨B, hBbl, huB, hvB⟩)
        have hspec := restrict_blocks_step edgeOrder p L hE'sub (Finset.insert_nonempty _ _)
          (hw'_eq ▸ hw') hbl1_ne hbl1_mem hcov hbl1_disj hbl1_reach hbl1_iff
        dsimp only at hspec
        rw [← hw'_eq] at hspec
        have hw'' : w + ∑ x ∈ edgeVerts (edgeAt edgeOrder i) \ blocks.biUnion id, p x < L := hw'
        constructor
        · intro st' hstep
          unfold forbiddenStep at hstep
          dsimp only at hstep
          simp only [hw'', ↓reduceIte] at hstep
          exact hspec.1 st' hstep
        · intro hnone E_post hpost hmem
          unfold forbiddenStep at hnone
          dsimp only at hnone
          simp only [hw'', ↓reduceIte] at hnone
          exact hspec.2 hnone E_post hpost (mem_forbiddenComponents_iff.mp hmem).2.1
      · constructor
        · intro st' hstep
          unfold forbiddenStep at hstep
          dsimp only at hstep
          have hw'' :
              ¬ w + ∑ x ∈ edgeVerts (edgeAt edgeOrder i) \ blocks.biUnion id, p x < L := hw'
          simp only [hw'', ↓reduceIte] at hstep
          cases hstep
        · intro _ E_post _ hmem
          rw [mem_forbiddenComponents_iff] at hmem
          have hle :=
            edgeDomWeight_mono (p := p) (Finset.subset_union_left (s₁ := E') (s₂ := E_post))
          rw [← hw'_eq] at hle
          omega

private theorem forbiddenStep_ne_empty_at_end {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ) {i : Fin m}
    (hend : ¬ i.1 + 1 < m) (st : ForbiddenState V) (b : Bool) :
    forbiddenStep edgeOrder p L i st b ≠ some .empty := by
  cases st <;> cases b <;> simp only [forbiddenStep]
  · simp [hend]
  · split_ifs <;> simp
  · simp
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem fbsRunZDDFrom_forbidden_iff {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ) (A : Finset (Fin m)) :
    ∀ (r k : ℕ), m - k = r → k ≤ m → ∀ st : ForbiddenState V,
      (k < m ∨ st ≠ .empty) →
      ForbiddenPrefixInv edgeOrder p L k (edgeSetOf edgeOrder (A.filter (·.1 < k))) st →
      ((fbsRunZDDFrom (forbiddenStep edgeOrder p L) k st A).isSome ↔
        edgeSetOf edgeOrder A ∈ forbiddenComponents G p L) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr hkm st hne hinv
    by_cases hlt : k < m
    · rw [fbsRunZDDFrom_of_lt _ hlt]
      have hspec := forbiddenStep_spec edgeOrder p L ⟨k, hlt⟩
        (edgeSetOf edgeOrder (A.filter (·.1 < k)))
        (edgeSetOf_filter_lt_subset_edgesBefore edgeOrder A k) st hinv (decide (⟨k, hlt⟩ ∈ A))
      have hE'_eq :
          (if decide (⟨k, hlt⟩ ∈ A) = true then
            insert (edgeAt edgeOrder ⟨k, hlt⟩) (edgeSetOf edgeOrder (A.filter (·.1 < k)))
          else edgeSetOf edgeOrder (A.filter (·.1 < k))) =
          edgeSetOf edgeOrder (A.filter (·.1 < k + 1)) := by
        rw [edgeSetOf_filter_lt_succ edgeOrder A hlt]
        simp only [decide_eq_true_eq]
      cases hstep : forbiddenStep edgeOrder p L ⟨k, hlt⟩ st (decide (⟨k, hlt⟩ ∈ A)) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        have hsplit := edgeSetOf_eq_prefix_union_suffix edgeOrder A (k + 1)
        rw [hsplit, ← hE'_eq]
        exact hspec.2 hstep (edgeSetOf edgeOrder (A.filter (k + 1 ≤ ·.1)))
          (edgeSetOf_filter_ge_subset_edgesFrom edgeOrder A (k + 1))
      | some st' =>
        have hinv' := hspec.1 st' hstep
        rw [hE'_eq] at hinv'
        have hne' : k + 1 < m ∨ st' ≠ .empty := by
          by_cases hnext : k + 1 < m
          · exact Or.inl hnext
          · right
            intro hst'
            subst hst'
            exact forbiddenStep_ne_empty_at_end edgeOrder p L hnext st _ hstep
        exact ih (m - (k + 1)) (by omega) (k + 1) rfl (by omega) st' hne' hinv'
    · have hkm_eq : k = m := by omega
      rw [hkm_eq] at hinv hne hlt
      rw [fbsRunZDDFrom_of_ge _ (by omega : ¬ k < m)]
      simp only [Option.isSome_some, true_iff]
      have hfilt : A.filter (·.1 < m) = A := Finset.filter_true_of_mem fun i _ ↦ i.2
      rw [hfilt] at hinv
      cases st with
      | empty =>
        rcases hne with hlt' | hne'
        · exact absurd hlt' hlt
        · exact absurd rfl hne'
      | finished =>
        exact mem_forbiddenComponents_iff.mpr ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
      | active blocks w =>
        exfalso
        obtain ⟨B, hB⟩ := hinv.2.2.2.1
        obtain ⟨v, hv⟩ := (hinv.2.2.2.2.1 B hB).1
        have hvF := (Finset.mem_inter.mp ((hinv.2.2.2.2.1 B hB).2 hv)).2
        rw [frontier_end edgeOrder] at hvF
        exact Finset.notMem_empty v hvF

/-- Exact family characterization of `forbiddenZDD` (`Sec. 3.2`, `main.tex:305-324`):
`A ∈ (forbiddenZDD edgeOrder p L).family ↔ edgeSetOf edgeOrder A ∈ forbiddenComponents G p L`. -/
theorem forbiddenZDD_mem_family_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (A : Finset (Fin m)) :
    A ∈ (forbiddenZDD edgeOrder p L).family ↔
      edgeSetOf edgeOrder A ∈ forbiddenComponents G p L := by
  unfold forbiddenZDD
  rw [fbsBuildZDD_mem_family_iff]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    have hinit : ForbiddenPrefixInv edgeOrder p L 0 (edgeSetOf edgeOrder (A.filter (·.1 < 0)))
        .empty := by
      ext e
      simp [mem_edgeSetOf_iff]
    exact fbsRunZDDFrom_forbidden_iff edgeOrder p L A m 0 rfl (Nat.zero_le m) .empty
      (Or.inl hm) hinit
  · simp only [hm, ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true, false_iff,
      mem_forbiddenComponents_iff]
    intro h
    obtain ⟨e, he⟩ := h.1
    rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, _, _⟩
    exact absurd i.2 (by omega)

/-! ### Repaired Lemma 1: Width Bound `W ≤ B_{f+1} * L` (`main.tex:322-324`) -/

/-- Reachability invariant for `fbsLevelZDD .empty (forbiddenStep edgeOrder p L) k`:
every reachable `.active blocks w` has `2 ≤ w < L`, `blocks` is a partition of a nonempty subset
`U ⊆ frontier edgeOrder k`, and when `L ≤ 2` no `.finished` or `.active` state is reachable. -/
private def ForbiddenWidthInv {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (L : ℕ) (k : ℕ) : ForbiddenState V → Prop
  | .empty => True
  | .finished => 3 ≤ L
  | .active blocks w =>
    2 ≤ w ∧ w < L ∧
    blocks.Nonempty ∧
    (∀ B ∈ blocks, B.Nonempty ∧ B ⊆ frontier edgeOrder k) ∧
    (blocks : Set (Finset V)).PairwiseDisjoint id

private theorem forbiddenLevel_width_inv {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (hp : ∀ v, 1 ≤ p v) (L : ℕ) :
    ∀ k ≤ m, ∀ st, st ∈ fbsLevelZDD .empty (forbiddenStep edgeOrder p L) k →
      ForbiddenWidthInv edgeOrder L k st := by
  have hEx : ∀ k ≤ m, ∀ st, st ∈ fbsLevelZDD .empty (forbiddenStep edgeOrder p L) k →
      ∃ E_k : Finset (Sym2 V),
        E_k ⊆ edgesBefore edgeOrder k ∧ ForbiddenPrefixInv edgeOrder p L k E_k st := by
    intro k
    induction k with
    | zero =>
      intro _ st hst
      rw [fbsLevelZDD_zero, Finset.mem_singleton] at hst
      subst hst
      exact ⟨∅, Finset.empty_subset _, rfl⟩
    | succ k ih =>
      intro hkm st hst
      have hk : k < m := by omega
      rcases (mem_fbsLevelZDD_succ_iff hk).mp hst with ⟨st₀, hst₀, b, hstep⟩
      rcases ih (by omega) st₀ hst₀ with ⟨E_k, hEk, hinv⟩
      have hspec := forbiddenStep_spec edgeOrder p L ⟨k, hk⟩ E_k hEk st₀ hinv b
      refine ⟨if b then insert (edgeAt edgeOrder ⟨k, hk⟩) E_k else E_k, ?_, hspec.1 st hstep⟩
      intro e he
      split_ifs at he
      · rcases Finset.mem_insert.mp he with rfl | hek
        · exact (mem_edgesBefore_iff edgeOrder).mpr ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        · exact edgesBefore_subset_succ edgeOrder k (hEk hek)
      · exact edgesBefore_subset_succ edgeOrder k (hEk he)
  intro k hkm st hst
  rcases hEx k hkm st hst with ⟨E_k, hEk, hinv⟩
  have hEkG : E_k ⊆ graphEdges G := hEk.trans (edgesBefore_subset_graphEdges edgeOrder k)
  cases st with
  | empty => trivial
  | finished =>
    have h2 : 2 ≤ edgeDomWeight p E_k :=
      two_le_edgeDomWeight_of_nonempty hp hEkG hinv.1
    have hlt := hinv.2.2.1
    change 3 ≤ L
    omega
  | active blocks w =>
    rcases hinv with ⟨hEk_ne, hw_eq, hw_lt, hbl_ne, hbl_mem, _, hbl_disj, _, _⟩
    have h2 : 2 ≤ w := hw_eq ▸ two_le_edgeDomWeight_of_nonempty hp hEkG hEk_ne
    refine ⟨h2, hw_lt, hbl_ne, fun B hB ↦ ⟨(hbl_mem B hB).1,
      (hbl_mem B hB).2.trans Finset.inter_subset_right⟩, hbl_disj⟩

/-- **Repaired Lemma 1** (`arXiv:1804.02160`, Section 3.2, `main.tex:322-324`):
For every graph `G`, edge ordering `edgeOrder`, positive vertex weights `p` (`∀ v, 1 ≤ p v`),
and lower bound `1 ≤ L`, the width of `Z_𝒮 = forbiddenZDD edgeOrder p L` is bounded by
`Nat.bell (maxFrontierWidth edgeOrder + 1) * L`. -/
theorem forbiddenZDD_width_le {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (hp : ∀ v, 1 ≤ p v) (L : ℕ) (hL : 1 ≤ L) :
    (forbiddenZDD edgeOrder p L).width ≤ Nat.bell (maxFrontierWidth edgeOrder + 1) * L := by
  unfold forbiddenZDD
  apply fbsBuildZDD_width_le
  intro i
  let F := frontier edgeOrder i.1
  let S := fbsLevelZDD .empty (forbiddenStep edgeOrder p L) i.1
  have hi_le : i.1 ≤ m := le_of_lt i.2
  have hBell_le : Nat.bell (F.card + 1) ≤ Nat.bell (maxFrontierWidth edgeOrder + 1) :=
    bell_mono (Nat.add_le_add_right (card_frontier_le_maxFrontierWidth edgeOrder hi_le) 1)
  have hBell_pos : 1 ≤ Nat.bell (F.card + 1) := by
    have h0 := bell_mono (Nat.zero_le (F.card + 1))
    rwa [Nat.bell_zero] at h0
  by_cases hL3 : 3 ≤ L
  · let ActiveDom :=
      (Σ U : (F.powerset.erase ∅ : Finset (Finset V)), Finpartition U.1) × Fin (L - 2)
    let φ : {st // st ∈ S} → Option (Option ActiveDom) := fun ⟨st, hst⟩ ↦
      match st with
      | .empty => none
      | .finished => some none
      | .active blocks w =>
        let hinv := forbiddenLevel_width_inv edgeOrder p hp L i.1 hi_le (.active blocks w) hst
        let U := blocks.biUnion id
        have hU_sub : U ⊆ F := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨B, hB, hvB⟩
          exact (hinv.2.2.2.1 B hB).2 hvB
        have hU_ne : U ≠ ∅ := by
          obtain ⟨B, hB⟩ := hinv.2.2.1
          obtain ⟨v, hv⟩ := (hinv.2.2.2.1 B hB).1
          exact Finset.ne_empty_of_mem (Finset.mem_biUnion.mpr ⟨B, hB, hv⟩)
        have hU_mem : U ∈ F.powerset.erase ∅ :=
          Finset.mem_erase.mpr ⟨hU_ne, Finset.mem_powerset.mpr hU_sub⟩
        let P : Finpartition U :=
          Finpartition.ofExistsUnique blocks
            (fun B hB v hv ↦ Finset.mem_biUnion.mpr ⟨B, hB, hv⟩)
            (fun v hv ↦ by
              rcases Finset.mem_biUnion.mp hv with ⟨B, hB, hvB⟩
              refine ⟨B, ⟨hB, hvB⟩, ?_⟩
              rintro C ⟨hC, hvC⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hinv.2.2.2.2 hC hB hne) hvC hvB)
            (fun h ↦ (hinv.2.2.2.1 ∅ h).1.ne_empty rfl)
        some (some (⟨⟨U, hU_mem⟩, P⟩, ⟨w - 2, by have := hinv.1; have := hinv.2.1; omega⟩))
    have hinj : Function.Injective φ := by
      rintro ⟨st₁, hst₁⟩ ⟨st₂, hst₂⟩ hEq
      apply Subtype.ext
      cases st₁ with
      | empty =>
        cases st₂ with
        | empty => rfl
        | finished => simp [φ] at hEq
        | active _ _ => simp [φ] at hEq
      | finished =>
        cases st₂ with
        | empty => simp [φ] at hEq
        | finished => rfl
        | active _ _ => simp [φ] at hEq
      | active b₁ w₁ =>
        cases st₂ with
        | empty => simp [φ] at hEq
        | finished => simp [φ] at hEq
        | active b₂ w₂ =>
          have h1 := forbiddenLevel_width_inv edgeOrder p hp L i.1 hi_le (.active b₁ w₁) hst₁
          have h2 := forbiddenLevel_width_inv edgeOrder p hp L i.1 hi_le (.active b₂ w₂) hst₂
          simp only [φ, Option.some.injEq] at hEq
          have hSig := congrArg Prod.fst hEq
          have hFin := congrArg Prod.snd hEq
          have hw_eq : w₁ = w₂ := by
            have := congrArg Fin.val hFin
            dsimp only at this
            have := h1.1; have := h2.1; omega
          have hparts : ∀ (x y : Σ U : (F.powerset.erase ∅ : Finset (Finset V)), Finpartition U.1),
              x = y → x.2.parts = y.2.parts := by
            rintro x _ rfl; rfl
          have hb_eq : b₁ = b₂ := hparts _ _ hSig
          dsimp only
          rw [hb_eq, hw_eq]
    have hcard_le : S.card ≤ (Nat.bell (F.card + 1) - 1) * (L - 2) + 2 := by
      calc
        S.card = Fintype.card {st // st ∈ S} := (Fintype.card_coe S).symm
        _ ≤ Fintype.card (Option (Option ActiveDom)) := Fintype.card_le_of_injective φ hinj
        _ = Fintype.card ActiveDom + 2 := by
          rw [Fintype.card_option, Fintype.card_option]
        _ = (Nat.bell (F.card + 1) - 1) * (L - 2) + 2 := by
          rw [Fintype.card_prod, card_nonempty_subset_finpartition_eq F, Fintype.card_fin]
    have harith : (Nat.bell (F.card + 1) - 1) * (L - 2) + 2 ≤ Nat.bell (F.card + 1) * L := by
      set B := Nat.bell (F.card + 1)
      rcases Nat.eq_or_lt_of_le hBell_pos with hB1 | hB2
      · rw [← hB1]; simp; omega
      · have h1 : (B - 1) * (L - 2) + 2 + (2 * B + L - 4) = B * L := by
          zify [hBell_pos, (by omega : 2 ≤ L), (by omega : 4 ≤ 2 * B + L)]
          ring
        omega
    exact hcard_le.trans (harith.trans (Nat.mul_le_mul_right L hBell_le))
  · have hsub : S ⊆ {.empty} := by
      intro st hst
      have hinv := forbiddenLevel_width_inv edgeOrder p hp L i.1 hi_le st hst
      cases st with
      | empty => exact Finset.mem_singleton_self _
      | finished => exact absurd hinv hL3
      | active _ _ => exact absurd (by have := hinv.1; have := hinv.2.1; omega) hL3
    have hcard1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hprod : 1 ≤ Nat.bell (maxFrontierWidth edgeOrder + 1) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact hcard1.trans hprod

/-- Root-label leveledness of `forbiddenZDD` for `tddSubsetByZDD_width_le_of_leveled`. -/
theorem forbiddenZDD_root_label {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (h : 0 < m) (α : (forbiddenZDD edgeOrder p L).Node)
    (hroot : (forbiddenZDD edgeOrder p L).root = .nonTerm α) :
    (forbiddenZDD edgeOrder p L).label α = ⟨0, h⟩ := by
  unfold forbiddenZDD at *
  exact fbsBuildZDD_root_label .empty (forbiddenStep edgeOrder p L) false h α hroot

/-- Child-label leveledness of `forbiddenZDD` for `tddSubsetByZDD_width_le_of_leveled`. -/
theorem forbiddenZDD_child_label {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (α β : (forbiddenZDD edgeOrder p L).Node)
    (hch : (forbiddenZDD edgeOrder p L).lo α = .nonTerm β ∨
           (forbiddenZDD edgeOrder p L).hi α = .nonTerm β) :
    ((forbiddenZDD edgeOrder p L).label β).1 = ((forbiddenZDD edgeOrder p L).label α).1 + 1 := by
  unfold forbiddenZDD at *
  exact fbsBuildZDD_child_label .empty (forbiddenStep edgeOrder p L) false α β hch

end ForbiddenZDDConstruction

end Papers.arxiv_1804_02160
