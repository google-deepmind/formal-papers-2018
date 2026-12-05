module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DFSTree
public import Papers.arxiv_1810_01726.AncestorQuery

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Generalized Shallow Path Decomposition and Parent-Map DFS Helpers

This module defines the generalized shallow path decomposition `ShallowPathDecomp` used by both
standard shallow-tree rerooting (Section 4, `main.tex:156-352`) and fault-tolerant split shallow
trees (Section 5, `main.tex:365-393`), together with parent-map DFS tree transport helpers and the
canonical heavy-light instance `ShallowPathDecomp.ofHLD`.

## Main definitions

- `Papers.arxiv_1810_01726.ParentAnc`: reflexive-transitive ancestor relation of a partial parent
  map.
- `Papers.arxiv_1810_01726.ShallowPathDecomp`: partition of an active vertex set into contiguous
  solid sub-path intervals with shallow-tree ancestor lists and height bound `d ≥ 1`.
- `Papers.arxiv_1810_01726.ShallowPathDecomp.ofHLD`: canonical shallow path decomposition of the
  unmodified heavy-light decomposition (`height = Nat.log 2 n + 1`).

## Main results

- `Papers.arxiv_1810_01726.parentMapGraph_of_option_spec`: ranked partial parent maps induce
  spanning trees whose ancestor relation extends `ParentAnc`.
- `Papers.arxiv_1810_01726.isDFSTreeAt_of_equiv`: transport of `SimpleGraph.IsDFSTreeAt` along
  graph equivalences.
- `Papers.arxiv_1810_01726.mem_visited_of_path`: connected-path absorption lemma for DFS
  correctness.

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Sections 3–5.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Parent-Map Ancestor Closure, Graph Transport, and Connected-Path Lemma -/

section ParentAncHelpers

variable {α β : Type*}

/-- Reflexive-transitive ancestor closure induced by a partial parent map `parent : α → Option α`:
`ParentAnc parent x y` means `x` is reachable from `y` by following `parent` pointers zero or more
times. -/
inductive ParentAnc (parent : α → Option α) : α → α → Prop
  | refl (x : α) : ParentAnc parent x x
  | step {x y z : α} : parent y = some z → ParentAnc parent x z → ParentAnc parent x y

theorem parentAnc_trans {parent : α → Option α} {x y z : α}
    (hxy : ParentAnc parent x y) (hyz : ParentAnc parent y z) :
    ParentAnc parent x z := by
  induction hyz with
  | refl => exact hxy
  | step hp _ ih => exact ParentAnc.step hp ih

theorem parentAnc_mono {p₁ p₂ : α → Option α} {x y : α}
    (hagree : ∀ a b, p₁ a = some b → p₂ a = some b)
    (h : ParentAnc p₁ x y) : ParentAnc p₂ x y := by
  induction h with
  | refl => exact ParentAnc.refl _
  | step hp _ ih => exact ParentAnc.step (hagree _ _ hp) ih

/-- If `parent` is acyclic via `depth` with unique root `r'` and all parent edges lie in `G'`, then
`parentMapGraph r' (fun w ↦ (parent w).getD r')` is a spanning tree of `G'` whose ancestor relation
extends `ParentAnc parent`. -/
theorem parentMapGraph_of_option_spec {G' : SimpleGraph α} {r' : α}
    {parent : α → Option α} {depth : α → ℕ}
    (hroot : parent r' = none)
    (hparent_some : ∀ w, w ≠ r' → ∃ p, parent w = some p)
    (hparent_adj : ∀ w p, parent w = some p → G'.Adj p w)
    (hparent_depth : ∀ w p, parent w = some p → depth w = depth p + 1) :
    let parFn : α → α := fun w ↦ (parent w).getD r'
    let T' : SimpleGraph α := parentMapGraph r' parFn
    ∃ hT' : T'.IsTree, T' ≤ G' ∧ ∀ u v, ParentAnc parent u v → hT'.IsAncestor r' u v := by
  intro parFn T'
  have hrank : ∀ w, w ≠ r' → depth (parFn w) < depth w := by
    intro w hw
    obtain ⟨p, hp⟩ := hparent_some w hw
    have hpar : parFn w = p := by simp [parFn, hp]
    rw [hpar]
    have hd := hparent_depth w p hp
    omega
  have hT' : T'.IsTree := isTree_parentMapGraph r' parFn depth hrank
  refine ⟨hT', ?_, ?_⟩
  · intro u v huv
    rcases huv.2 with ⟨hv, hp⟩ | ⟨hu, hp⟩
    · obtain ⟨p, hpeq⟩ := hparent_some v hv
      have hpu : p = u := by simpa [parFn, hpeq] using hp
      subst hpu
      exact hparent_adj v p hpeq
    · obtain ⟨p, hpeq⟩ := hparent_some u hu
      have hpv : p = v := by simpa [parFn, hpeq] using hp
      subst hpv
      exact (hparent_adj u p hpeq).symm
  · intro u v huv
    induction huv with
    | refl => exact hT'.isAncestor_refl r' _
    | step hpy _ ih =>
      rename_i y z _
      have hy_ne : y ≠ r' := by
        intro hEq; subst hEq; rw [hroot] at hpy; exact nomatch hpy
      have hchild := parentMapGraph_isChild_parent r' parFn depth hrank hy_ne
      have hpar_y : parFn y = z := by simp [parFn, hpy]
      rw [hpar_y] at hchild
      exact hT'.isAncestor_trans ih hchild.isAncestor

/-- Transport `SimpleGraph.IsDFSTreeAt` along a bijection `e : α ≃ β` whose pullback agrees with
`G₂`. -/
theorem isDFSTreeAt_of_equiv [Finite α] {G₁ T₁ : SimpleGraph α} {G₂ : SimpleGraph β} {r₁ : α}
    (e : α ≃ β) (hAdj : ∀ x y, G₁.Adj x y ↔ G₂.Adj (e x) (e y))
    (hDFS : G₁.IsDFSTreeAt T₁ r₁) :
    G₂.IsDFSTreeAt (T₁.map e.toEmbedding) (e r₁) := by
  have : Finite β := Finite.of_equiv α e
  let T₂ : SimpleGraph β := T₁.map e.toEmbedding
  have hT2_adj : ∀ x y, T₂.Adj (e x) (e y) ↔ T₁.Adj x y := by
    intro x y
    simp only [T₂, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, hax, hby⟩
      have hx : a = x := e.injective hax
      have hy : b = y := e.injective hby
      subst hx; subst hy; exact hab
    · intro h; exact ⟨x, y, h, rfl, rfl⟩
  let isoT : T₁ ≃g T₂ := { toEquiv := e, map_rel_iff' := fun {_ _} ↦ hT2_adj _ _ }
  have hneβ : Nonempty β := ⟨e r₁⟩
  have hT2_tree : T₂.IsTree := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun u v ↦ ?_⟩
      obtain ⟨w⟩ := hDFS.isTree.connected (e.symm u) (e.symm v)
      exact ⟨(w.map isoT.toHom).copy (by simp [isoT]) (by simp [isoT])⟩
    · intro u c hc
      let c' := c.map isoT.symm.toHom
      have hc' : c'.IsCycle := hc.map isoT.symm.injective
      exact hDFS.isTree.isAcyclic c' hc'
  rw [isDFSTreeAt_iff_no_cross_edges] at hDFS ⊢
  refine ⟨hT2_tree, ?_, ?_⟩
  · intro u v huv
    simp only [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    exact (hAdj a b).mp (hDFS.2.1 hab)
  · intro u v huv
    have huv₁ : G₁.Adj (e.symm u) (e.symm v) := (hAdj _ _).mpr (by simpa using huv)
    have hanc_map : ∀ a b, hDFS.1.IsAncestor r₁ a b → hT2_tree.IsAncestor (e r₁) (e a) (e b) := by
      intro a b hab
      have hup_map : (hDFS.1.uniquePath r₁ b).map isoT.toHom =
          hT2_tree.uniquePath (e r₁) (e b) := by
        apply hT2_tree.uniquePath_eq_of_isPath
        exact (hDFS.1.uniquePath_isPath r₁ b).map isoT.injective
      rw [IsTree.isAncestor_def, ← hup_map, Walk.support_map]
      exact List.mem_map_of_mem hab
    rcases hDFS.2.2 (e.symm u) (e.symm v) huv₁ with h1 | h2
    · left; simpa using hanc_map _ _ h1
    · right; simpa using hanc_map _ _ h2

/-- **Connected-path absorption lemma**: if `P` is a path in `G'` completely outside `S_old`,
`S_new \ S_old` has no `G'`-edge escaping `S_new`, and at least one vertex of `P` enters `S_new`,
then *every* vertex of `P` enters `S_new`. -/
theorem mem_visited_of_path {G' : SimpleGraph α} {S_old S_new : Finset α}
    (P : List α)
    (hpath : ∀ i (hi : i + 1 < P.length), G'.Adj P[i] P[i + 1])
    (hunvis : ∀ w ∈ P, w ∉ S_old)
    (hclosed : ∀ a ∈ S_new, a ∉ S_old → ∀ b, G'.Adj a b → b ∈ S_new)
    {v₀ : α} (hv₀P : v₀ ∈ P) (hv₀new : v₀ ∈ S_new) :
    ∀ w ∈ P, w ∈ S_new := by
  obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hv₀P
  have hfwd : ∀ j, k ≤ j → (hj : j < P.length) → P[j] ∈ S_new := by
    intro j hkj
    induction j with
    | zero =>
      intro hj
      have hk0 : k = 0 := by omega
      subst hk0; simpa [hk_eq] using hv₀new
    | succ j ih =>
      intro hj
      by_cases hkj' : k ≤ j
      · have hprev := ih hkj' (by omega)
        have hnotold := hunvis P[j] (List.getElem_mem (by omega))
        exact hclosed P[j] hprev hnotold P[j + 1] (hpath j hj)
      · have hEq : k = j + 1 := by omega
        subst hEq; simpa [hk_eq] using hv₀new
  have hbwd : ∀ d, d ≤ k → P[k - d]'(by omega) ∈ S_new := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa [hk_eq] using hv₀new
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnotold := hunvis P[k - d] (List.getElem_mem (by omega))
      have hadj : G'.Adj P[k - d] P[k - (d + 1)] := by
        have h := hpath (k - (d + 1)) (by omega)
        have hget : P[(k - (d + 1)) + 1]'(by omega) = P[k - d]'(by omega) := by
          congr 1; omega
        rw [hget] at h
        exact h.symm
      exact hclosed P[k - d] hprev hnotold P[k - (d + 1)] hadj
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  by_cases hkj : k ≤ j
  · exact hfwd j hkj hj
  · have hEq : k - (k - j) = j := by omega
    have h := hbwd (k - j) (by omega)
    simpa only [hEq] using h

end ParentAncHelpers

/-! ### Generalized Shallow Path Decomposition -/

section ShallowDecomp

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

/-- A **shallow path decomposition** `S'` of an active subset `active ⊆ V` into pairwise-disjoint
contiguous `dfn`-intervals along solid paths of `hld`, with shallow-tree ancestor lists `ancNodes`
and height bound `height ≥ 1` (`main.tex:156-187`, `322-325`, `370-383`).

Each node is canonically identified by `ν : ℕ`, the smallest `dfn` of a vertex in that path
fragment, spanning `[ν, hiDfn ν]`. -/
structure ShallowPathDecomp (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (active : Finset V)
    (isAllowed : ℕ → ℕ → Bool) where
  /-- Set of shallow-tree node identifiers (each = smallest `dfn` in the fragment). -/
  nodes : Finset ℕ
  /-- Largest `dfn` in fragment `ν` (for `ν ∈ nodes`). -/
  hiDfn : ℕ → ℕ
  /-- Fragment node containing active vertex `v ∈ active`. -/
  nodeOf : V → ℕ
  /-- Strict ancestor nodes of `ν` in `S'` (ordered without duplicates). -/
  ancNodes : ℕ → List ℕ
  /-- Upper bound `d ≥ 1` on the number of nodes along any root-to-leaf path in `S'`. -/
  height : ℕ
  height_pos : 1 ≤ height
  nodes_lt : ∀ ν ∈ nodes, ν < Fintype.card V
  hi_ge : ∀ ν ∈ nodes, ν ≤ hiDfn ν
  hi_lt : ∀ ν ∈ nodes, hiDfn ν < Fintype.card V
  same_pathTop : ∀ ν ∈ nodes, (hν : ν < Fintype.card V) → (hhi : hiDfn ν < Fintype.card V) →
    hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩) = hld.pathTop (hld.vertexOfDfn ⟨hiDfn ν, hhi⟩)
  mem_active_of_in_node : ∀ ν ∈ nodes, ∀ d, ν ≤ d → d ≤ hiDfn ν →
    (hd : d < Fintype.card V) → hld.vertexOfDfn ⟨d, hd⟩ ∈ active
  nodeOf_of_in_node : ∀ ν ∈ nodes, ∀ d, ν ≤ d → d ≤ hiDfn ν →
    (hd : d < Fintype.card V) → nodeOf (hld.vertexOfDfn ⟨d, hd⟩) = ν
  path_edge_allowed : ∀ ν ∈ nodes, ∀ d, ν ≤ d → d < hiDfn ν →
    isAllowed d (d + 1) = true ∧ isAllowed (d + 1) d = true
  nodeOf_mem : ∀ v ∈ active, nodeOf v ∈ nodes
  dfn_in_node : ∀ v ∈ active, nodeOf v ≤ hld.dfnVal v ∧ hld.dfnVal v ≤ hiDfn (nodeOf v)
  ancNodes_nodup : ∀ ν ∈ nodes, (ancNodes ν).Nodup
  ancNodes_mem_nodes : ∀ ν ∈ nodes, ∀ μ ∈ ancNodes ν, μ ∈ nodes
  ancNodes_isAnc : ∀ ν ∈ nodes, ∀ μ ∈ ancNodes ν,
    (hμ : μ < Fintype.card V) → (hν : ν < Fintype.card V) →
    hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨μ, hμ⟩) (hld.vertexOfDfn ⟨ν, hν⟩) ∧
    hiDfn μ < ν
  anc_des_prop : ∀ u ∈ active, ∀ v ∈ active,
    hDFS.isTree.IsAncestor r u v →
    nodeOf u = nodeOf v ∨ nodeOf u ∈ ancNodes (nodeOf v)
  ancestors_card_le : ∀ (w : V) (S : Finset ℕ),
    (∀ ν ∈ S, ν ∈ nodes ∧ ∃ hν : ν < Fintype.card V,
      hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨ν, hν⟩) w) →
    S.card ≤ height

namespace ShallowPathDecomp

variable {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
  {active : Finset V} {isAllowed : ℕ → ℕ → Bool}

/-- Every node `ν ∈ spd.nodes` has at most `spd.height - 1` strict ancestors in `spd.ancNodes ν`. -/
theorem ancNodes_length_add_one_le (spd : ShallowPathDecomp hDFS hld active isAllowed)
    {ν : ℕ} (hν : ν ∈ spd.nodes) : (spd.ancNodes ν).length + 1 ≤ spd.height := by
  have hν_lt := spd.nodes_lt ν hν
  let S : Finset ℕ := insert ν (spd.ancNodes ν).toFinset
  have hν_not : ν ∉ (spd.ancNodes ν).toFinset := by
    rw [List.mem_toFinset]
    intro hmem
    have hμ_nd := spd.ancNodes_mem_nodes ν hν ν hmem
    have hhi := (spd.ancNodes_isAnc ν hν ν hmem hν_lt hν_lt).2
    have hge := spd.hi_ge ν hμ_nd
    omega
  have hcard : S.card = (spd.ancNodes ν).length + 1 := by
    rw [Finset.card_insert_of_notMem hν_not, List.toFinset_card_of_nodup (spd.ancNodes_nodup ν hν)]
  rw [← hcard]
  apply spd.ancestors_card_le (hld.vertexOfDfn ⟨ν, hν_lt⟩) S
  intro μ hμ
  rw [Finset.mem_insert, List.mem_toFinset] at hμ
  rcases hμ with rfl | hmem
  · exact ⟨hν, hν_lt, hDFS.isTree.isAncestor_refl r _⟩
  · have hμ_nd := spd.ancNodes_mem_nodes ν hν μ hmem
    have hμ_lt := spd.nodes_lt μ hμ_nd
    exact ⟨hμ_nd, hμ_lt, (spd.ancNodes_isAnc ν hν μ hmem hμ_lt hν_lt).1⟩

/-- Distinct nodes of `spd` have pairwise disjoint `dfn`-intervals. -/
theorem interval_disjoint (spd : ShallowPathDecomp hDFS hld active isAllowed)
    {ν₁ ν₂ : ℕ} (h1 : ν₁ ∈ spd.nodes) (h2 : ν₂ ∈ spd.nodes) (hne : ν₁ ≠ ν₂)
    {d : ℕ} (hd1 : ν₁ ≤ d ∧ d ≤ spd.hiDfn ν₁) (hd2 : ν₂ ≤ d ∧ d ≤ spd.hiDfn ν₂) : False := by
  have hd_lt : d < Fintype.card V := lt_of_le_of_lt hd1.2 (spd.hi_lt ν₁ h1)
  have e1 := spd.nodeOf_of_in_node ν₁ h1 d hd1.1 hd1.2 hd_lt
  have e2 := spd.nodeOf_of_in_node ν₂ h2 d hd2.1 hd2.2 hd_lt
  exact hne (e1.symm.trans e2)

/-- Within any node `ν ∈ spd.nodes`, every vertex `v(d)` (`ν ≤ d ≤ hiDfn ν`) shares `pathTop` with
`v(ν)` and satisfies `IsAncestor r v(a) v(b)` for `ν ≤ a ≤ b ≤ hiDfn ν`. -/
theorem isAncestor_of_le_in_node (spd : ShallowPathDecomp hDFS hld active isAllowed)
    {ν a b : ℕ} (hν : ν ∈ spd.nodes) (ha : ν ≤ a) (hab : a ≤ b) (hb : b ≤ spd.hiDfn ν) :
    hDFS.isTree.IsAncestor r
      (hld.vertexOfDfn ⟨a, lt_of_le_of_lt (le_trans hab hb) (spd.hi_lt ν hν)⟩)
      (hld.vertexOfDfn ⟨b, lt_of_le_of_lt hb (spd.hi_lt ν hν)⟩) ∧
    hld.pathTop (hld.vertexOfDfn ⟨a, lt_of_le_of_lt (le_trans hab hb) (spd.hi_lt ν hν)⟩) =
      hld.pathTop (hld.vertexOfDfn ⟨b, lt_of_le_of_lt hb (spd.hi_lt ν hν)⟩) := by
  have hν_lt := spd.nodes_lt ν hν
  have hhi_lt := spd.hi_lt ν hν
  have ha_lt : a < Fintype.card V := lt_of_le_of_lt (le_trans hab hb) hhi_lt
  have hb_lt : b < Fintype.card V := lt_of_le_of_lt hb hhi_lt
  set vν := hld.vertexOfDfn ⟨ν, hν_lt⟩
  set vhi := hld.vertexOfDfn ⟨spd.hiDfn ν, hhi_lt⟩
  set va := hld.vertexOfDfn ⟨a, ha_lt⟩
  set vb := hld.vertexOfDfn ⟨b, hb_lt⟩
  have hsame := spd.same_pathTop ν hν hν_lt hhi_lt
  have hν_hi : hDFS.isTree.IsAncestor r vν vhi := by
    rcases hld.same_pathTop_comparable hsame with h | h
    · exact h
    · by_cases hEq : vν = vhi
      · rw [hEq]; exact hDFS.isTree.isAncestor_refl r _
      · have hlt := hld.dfnVal_lt_of_isAncestor_ne h (Ne.symm hEq)
        simp only [hld.dfnVal_vertexOfDfn] at hlt
        have := spd.hi_ge ν hν; omega
  have hpath_mem : ∀ (d : ℕ) (hd_lo : ν ≤ d) (hd_hi : d ≤ spd.hiDfn ν),
      hld.vertexOfDfn ⟨d, lt_of_le_of_lt hd_hi hhi_lt⟩ ∈
        (hDFS.isTree.uniquePath vν vhi).support := by
    intro d hd_lo hd_hi
    rw [hld.dfn_solidPath_iff hν_hi hsame]
    simp [vν, vhi, hld.dfnVal_vertexOfDfn, hd_lo, hd_hi]
  have hsame_v : ∀ (d : ℕ) (hd_lo : ν ≤ d) (hd_hi : d ≤ spd.hiDfn ν),
      hld.pathTop (hld.vertexOfDfn ⟨d, lt_of_le_of_lt hd_hi hhi_lt⟩) = hld.pathTop vν := by
    intro d hd_lo hd_hi
    have hd_lt := lt_of_le_of_lt hd_hi hhi_lt
    set vd := hld.vertexOfDfn ⟨d, hd_lt⟩
    have hm : vd ∈ (hDFS.isTree.uniquePath vν vhi).support := hpath_mem d hd_lo hd_hi
    have hcat := hDFS.isTree.uniquePath_append_of_mem_support hν_hi
    have hd_anc_hi : hDFS.isTree.IsAncestor r vd vhi := by
      rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hm
    have hν_anc_d : hDFS.isTree.IsAncestor r vν vd := by
      have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hν_hi
      have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hd_anc_hi
      have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hm
      exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have htop_d : hDFS.isTree.IsAncestor r (hld.pathTop vhi).val vd := by
      rw [← hsame]; exact hDFS.isTree.isAncestor_trans (hld.pathTop_isAncestor_self vν) hν_anc_d
    rw [hsame]
    exact hld.pathTop_eq_of_isAncestor_of_pathTop_eq hd_anc_hi htop_d
  have hsame_ab : hld.pathTop va = hld.pathTop vb :=
    (hsame_v a ha (le_trans hab hb)).trans (hsame_v b (le_trans ha hab) hb).symm
  refine ⟨?_, hsame_ab⟩
  rcases hld.same_pathTop_comparable hsame_ab with h | h
  · exact h
  · by_cases hEq : va = vb
    · rw [hEq]; exact hDFS.isTree.isAncestor_refl r _
    · have hlt := hld.dfnVal_lt_of_isAncestor_ne h (Ne.symm hEq)
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at hlt
      dsimp only at hlt
      omega

/-- Consecutive `dfn` indices inside a node `ν ∈ spd.nodes` are adjacent in `T` (hence in `G`). -/
theorem adj_T_succ_in_node (spd : ShallowPathDecomp hDFS hld active isAllowed)
    {ν d : ℕ} (hν : ν ∈ spd.nodes) (hd_lo : ν ≤ d) (hd_hi : d < spd.hiDfn ν) :
    T.Adj (hld.vertexOfDfn ⟨d, lt_of_lt_of_le hd_hi (le_of_lt (spd.hi_lt ν hν))⟩)
      (hld.vertexOfDfn ⟨d + 1, lt_of_le_of_lt hd_hi (spd.hi_lt ν hν)⟩) := by
  obtain ⟨hanc, hsame⟩ := spd.isAncestor_of_le_in_node hν hd_lo (Nat.le_succ d) hd_hi
  have hdist := hld.dfnVal_eq_add_dist_of_same_pathTop hanc hsame
  rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at hdist
  dsimp only at hdist
  have hd1 : T.dist (hld.vertexOfDfn ⟨d, lt_of_lt_of_le hd_hi (le_of_lt (spd.hi_lt ν hν))⟩)
      (hld.vertexOfDfn ⟨d + 1, lt_of_le_of_lt hd_hi (spd.hi_lt ν hν)⟩) = 1 := by
    have hdist' : d + 1 = d + T.dist
        (hld.vertexOfDfn ⟨d, lt_of_lt_of_le hd_hi (le_of_lt (spd.hi_lt ν hν))⟩)
        (hld.vertexOfDfn ⟨d + 1, lt_of_le_of_lt hd_hi (spd.hi_lt ν hν)⟩) := hdist
    omega
  exact SimpleGraph.dist_eq_one_iff_adj.mp hd1

private noncomputable def hldAncChain {hT : T.IsTree} (hld : HeavyLightDecomp hT r) :
    ℕ → hld.ShallowNode → List ℕ
  | 0, _ => []
  | f + 1, μ => by
    classical
    exact if μ = hld.shallowRoot then []
    else
      let p := hld.shallowParent μ
      hld.dfnVal p.val :: hldAncChain hld f p

/-- Canonical shallow path decomposition induced by the unmodified Heavy-Light Decomposition `hld`
(`active = Finset.univ`, `isAllowed = true`, `height = Nat.log 2 n + 1`). -/
noncomputable def ofHLD (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r) :
    ShallowPathDecomp hDFS hld Finset.univ (fun _ _ ↦ true) := by
  classical
  let nodes : Finset ℕ := Finset.univ.image (fun p : hld.ShallowNode ↦ hld.dfnVal p.val)
  let hiDfn : ℕ → ℕ := fun ν ↦
    if hν : ν < Fintype.card V then
      ((Finset.univ.filter (fun w : V ↦
        hld.pathTop w = hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩))).image hld.dfnVal).max'
        (by
          refine ⟨hld.dfnVal (hld.vertexOfDfn ⟨ν, hν⟩), Finset.mem_image.mpr ?_⟩
          exact ⟨hld.vertexOfDfn ⟨ν, hν⟩, by simp, rfl⟩)
    else ν
  let ancNodes : ℕ → List ℕ := fun ν ↦
    if hν : ν < Fintype.card V then
      hldAncChain hld (Fintype.card V) (hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩))
    else []
  have hancChain_spec : ∀ (fuel : ℕ) (μ : hld.ShallowNode),
      hld.shallowTree.dist hld.shallowRoot μ ≤ fuel →
      (hldAncChain hld fuel μ).Nodup ∧
      (∀ x ∈ hldAncChain hld fuel μ,
        ∃ (q : hld.ShallowNode), x = hld.dfnVal q.val ∧
          hld.shallowTree_isTree.IsAncestor hld.shallowRoot q μ ∧ q ≠ μ) ∧
      (∀ (q : hld.ShallowNode),
        hld.shallowTree_isTree.IsAncestor hld.shallowRoot q μ → q ≠ μ →
        hld.dfnVal q.val ∈ hldAncChain hld fuel μ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro μ hdist
      have hμr : μ = hld.shallowRoot :=
        (hld.shallowTree_isTree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hdist)).symm
      refine ⟨by simp [hldAncChain], by simp [hldAncChain], fun q hq hne ↦ ?_⟩
      subst hμr
      exact (hne (hld.shallowTree_isTree.isAncestor_root_iff.mp hq)).elim
    | succ f ih =>
      intro μ hdist
      by_cases hμr : μ = hld.shallowRoot
      · refine ⟨by simp [hldAncChain, hμr], by simp [hldAncChain, hμr], fun q hq hne ↦ ?_⟩
        subst hμr
        exact (hne (hld.shallowTree_isTree.isAncestor_root_iff.mp hq)).elim
      · have hdist_p := hld.shallowTree_dist_eq_parent_add_one μ hμr
        obtain ⟨hnodup, hmem, hcomplete⟩ := ih (hld.shallowParent μ) (by omega)
        have hchild : hld.shallowTree_isTree.IsChild hld.shallowRoot (hld.shallowParent μ) μ :=
          hld.shallowTree_isChild_parent μ hμr
        have hpar_eq : hld.shallowTree_isTree.treeParent hld.shallowRoot μ = hld.shallowParent μ :=
          hld.shallowTree_isTree.isAncestor_treeParent_of_isChild hchild
        have hnotmem : hld.dfnVal (hld.shallowParent μ).val ∉
            hldAncChain hld f (hld.shallowParent μ) := by
          intro hm
          obtain ⟨q, hqEq, _, hqne⟩ := hmem _ hm
          exact hqne (Subtype.ext (hld.dfnVal_injective hqEq.symm))
        refine ⟨?_, ?_, ?_⟩
        · simp only [hldAncChain, hμr, ↓reduceIte, List.nodup_cons]
          exact ⟨hnotmem, hnodup⟩
        · intro x hx
          simp only [hldAncChain, hμr, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨hld.shallowParent μ, rfl, hchild.isAncestor, hchild.ne⟩
          · obtain ⟨q, rfl, hqa, hqne⟩ := hmem x hx'
            refine ⟨q, rfl, hld.shallowTree_isTree.isAncestor_trans hqa hchild.isAncestor, ?_⟩
            intro hEq; subst hEq
            have h1 := hld.shallowTree_isTree.isAncestor_antisymm hqa hchild.isAncestor
            exact hqne h1
        · intro q hq hne
          simp only [hldAncChain, hμr, ↓reduceIte, List.mem_cons]
          rcases (hld.shallowTree_isTree.isAncestor_iff_eq_or_isAncestor_treeParent hμr).mp hq with
            rfl | hqp
          · exact (hne rfl).elim
          · rw [hpar_eq] at hqp
            by_cases hEq : q = hld.shallowParent μ
            · exact Or.inl (by rw [hEq])
            · exact Or.inr (hcomplete q hqp hEq)
  have hlog_le_card : ∀ (μ : hld.ShallowNode),
      hld.shallowTree.dist hld.shallowRoot μ ≤ Fintype.card V := fun μ ↦
    le_trans (hld.shallowTree_dist_le_log μ)
      (le_of_lt (Nat.log_lt_self 2 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨r⟩))))
  have hhi_spec : ∀ (ν : ℕ) (hν : ν ∈ nodes),
      ∃ (p : hld.ShallowNode) (w_max : V),
        ν = hld.dfnVal p.val ∧
        hld.pathTop w_max = p ∧
        hiDfn ν = hld.dfnVal w_max ∧
        (∀ w : V, hld.pathTop w = p → hld.dfnVal p.val ≤ hld.dfnVal w ∧
          hld.dfnVal w ≤ hiDfn ν) := by
    intro ν hν
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hν
    have hp_lt : hld.dfnVal p.val < Fintype.card V := hld.dfnVal_lt_card p.val
    have hpt : hld.pathTop (hld.vertexOfDfn ⟨hld.dfnVal p.val, hp_lt⟩) = p := by
      rw [hld.vertexOfDfn_dfnVal]; exact hld.pathTop_of_isPathTop p.property
    have hmem_max : hiDfn (hld.dfnVal p.val) ∈
        (Finset.univ.filter (fun w : V ↦
          hld.pathTop w = hld.pathTop (hld.vertexOfDfn ⟨hld.dfnVal p.val, hp_lt⟩))).image
            hld.dfnVal := by
      simp only [hiDfn, hp_lt, ↓reduceDIte]
      exact Finset.max'_mem _ _
    obtain ⟨w_max, hw_filt, hw_eq⟩ := Finset.mem_image.mp hmem_max
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpt] at hw_filt
    refine ⟨p, w_max, rfl, hw_filt, hw_eq.symm, fun w hw ↦ ?_⟩
    refine ⟨((hld.dfn_subtree_iff p.val w).mp (hw ▸ hld.pathTop_isAncestor_self w)).1, ?_⟩
    simp only [hiDfn, hp_lt, ↓reduceDIte]
    apply Finset.le_max'
    refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw, hpt]
  have hanc_T_of_S : ∀ {q μ : hld.ShallowNode},
      hld.shallowTree_isTree.IsAncestor hld.shallowRoot q μ →
      hDFS.isTree.IsAncestor r q.val μ.val := by
    intro q μ hq
    induction hd : hld.shallowTree.dist hld.shallowRoot μ using Nat.strong_induction_on
        generalizing μ with
    | ind k ih =>
      by_cases hEq : q = μ
      · rw [hEq]; exact hDFS.isTree.isAncestor_refl r _
      · have hμr : μ ≠ hld.shallowRoot := by
          intro h; subst h; exact hEq (hld.shallowTree_isTree.isAncestor_root_iff.mp hq)
        have hchild : hld.shallowTree_isTree.IsChild hld.shallowRoot (hld.shallowParent μ) μ :=
          hld.shallowTree_isChild_parent μ hμr
        have hpar_eq := hld.shallowTree_isTree.isAncestor_treeParent_of_isChild hchild
        rcases (hld.shallowTree_isTree.isAncestor_iff_eq_or_isAncestor_treeParent hμr).mp hq with
          rfl | hqp
        · exact (hEq rfl).elim
        · rw [hpar_eq] at hqp
          have hd_p := hld.shallowTree_dist_eq_parent_add_one μ hμr
          have hrec := ih (hld.shallowTree.dist hld.shallowRoot (hld.shallowParent μ))
            (by omega) hqp rfl
          have hμ_ne_r : μ.val ≠ r := fun h ↦ hμr (Subtype.ext h)
          have hsp_eq := hld.shallowParent_eq_of_ne μ hμ_ne_r
          have hanc_step : hDFS.isTree.IsAncestor r (hld.shallowParent μ).val μ.val := by
            rw [hsp_eq]
            exact hDFS.isTree.isAncestor_trans
              (hld.pathTop_isAncestor_self (hDFS.isTree.treeParent r μ.val))
              (hDFS.isTree.treeParent_isAncestor hμ_ne_r)
          exact hDFS.isTree.isAncestor_trans hrec hanc_step
  refine
    { nodes := nodes
      hiDfn := hiDfn
      nodeOf := fun v ↦ hld.dfnVal (hld.pathTop v).val
      ancNodes := ancNodes
      height := Nat.log 2 (Fintype.card V) + 1
      height_pos := by omega
      nodes_lt := by
        intro ν hν; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hν; exact hld.dfnVal_lt_card p.val
      hi_ge := by
        intro ν hν
        obtain ⟨p, _, rfl, _, _, hall⟩ := hhi_spec ν hν
        exact (hall p.val (hld.pathTop_of_isPathTop p.property)).2
      hi_lt := by
        intro ν hν
        obtain ⟨_, w_max, _, _, hhi, _⟩ := hhi_spec ν hν
        rw [hhi]; exact hld.dfnVal_lt_card w_max
      same_pathTop := by
        intro ν hν hν_lt hhi_lt
        obtain ⟨p, w_max, rfl, hpt_w, hhi, _⟩ := hhi_spec ν hν
        rw [hld.vertexOfDfn_dfnVal, hld.pathTop_of_isPathTop p.property]
        have hEq : hld.vertexOfDfn ⟨hiDfn (hld.dfnVal p.val), hhi_lt⟩ = w_max := by
          apply hld.dfnVal_injective
          rw [hld.dfnVal_vertexOfDfn]; exact hhi
        rw [hEq, hpt_w]
      mem_active_of_in_node := fun _ _ _ _ _ _ ↦ Finset.mem_univ _
      nodeOf_of_in_node := by
        intro ν hν d hlo hhi hd_lt
        obtain ⟨p, w_max, rfl, hpt_w, hhi_eq, _⟩ := hhi_spec ν hν
        have hp_anc_w : hDFS.isTree.IsAncestor r p.val w_max :=
          hpt_w ▸ hld.pathTop_isAncestor_self w_max
        have hsame : hld.pathTop p.val = hld.pathTop w_max := by
          rw [hld.pathTop_of_isPathTop p.property, hpt_w]
        have hmem : hld.vertexOfDfn ⟨d, hd_lt⟩ ∈ (hDFS.isTree.uniquePath p.val w_max).support := by
          rw [hld.dfn_solidPath_iff hp_anc_w hsame, hld.dfnVal_vertexOfDfn]
          exact ⟨hlo, hhi_eq ▸ hhi⟩
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support hp_anc_w
        have hd_anc_w : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨d, hd_lt⟩) w_max := by
          rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hmem
        have hp_anc_d : hDFS.isTree.IsAncestor r p.val (hld.vertexOfDfn ⟨d, hd_lt⟩) := by
          have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hp_anc_w
          have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hd_anc_w
          have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hmem
          exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        have hpt_d : hld.pathTop (hld.vertexOfDfn ⟨d, hd_lt⟩) = p := by
          rw [← hpt_w]
          exact hld.pathTop_eq_of_isAncestor_of_pathTop_eq hd_anc_w (by rw [hpt_w]; exact hp_anc_d)
        rw [hpt_d]
      path_edge_allowed := fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩
      nodeOf_mem := fun v _ ↦ Finset.mem_image.mpr ⟨hld.pathTop v, Finset.mem_univ _, rfl⟩
      dfn_in_node := by
        intro v _
        have hmem : hld.dfnVal (hld.pathTop v).val ∈ nodes :=
          Finset.mem_image.mpr ⟨hld.pathTop v, Finset.mem_univ _, rfl⟩
        obtain ⟨p, _, hpEq, _, _, hall⟩ := hhi_spec _ hmem
        have hp_eq : p = hld.pathTop v := Subtype.ext (hld.dfnVal_injective hpEq.symm)
        subst hp_eq
        exact hall v rfl
      ancNodes_nodup := by
        intro ν hν
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hν
        have hlt := hld.dfnVal_lt_card p.val
        simp only [ancNodes, hlt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
          hld.pathTop_of_isPathTop p.property]
        exact (hancChain_spec _ p (hlog_le_card p)).1
      ancNodes_mem_nodes := by
        intro ν hν μ hμ
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hν
        have hlt := hld.dfnVal_lt_card p.val
        simp only [ancNodes, hlt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
          hld.pathTop_of_isPathTop p.property] at hμ
        obtain ⟨q, rfl, _, _⟩ := (hancChain_spec _ p (hlog_le_card p)).2.1 μ hμ
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
      ancNodes_isAnc := by
        intro ν hν μ hμ hμ_lt hν_lt
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hν
        simp only [ancNodes, hν_lt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
          hld.pathTop_of_isPathTop p.property] at hμ
        obtain ⟨q, rfl, hqp, hqne⟩ := (hancChain_spec _ p (hlog_le_card p)).2.1 μ hμ
        rw [hld.vertexOfDfn_dfnVal, hld.vertexOfDfn_dfnVal]
        refine ⟨hanc_T_of_S hqp, ?_⟩
        obtain ⟨q', w_max, hq'Eq, hpt_w, hhi_eq, _⟩ := hhi_spec _
          (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
        have hqq' : q' = q := Subtype.ext (hld.dfnVal_injective hq'Eq.symm)
        rcases hqq' with rfl
        rw [hhi_eq]
        by_contra hge
        have hle : hld.dfnVal p.val ≤ hld.dfnVal w_max := by omega
        have hp_ne_w : p.val ≠ w_max := fun hEq ↦
          hqne (by rw [← hpt_w, ← hEq, hld.pathTop_of_isPathTop p.property])
        have hqp_T := hanc_T_of_S hqp
        have hp_w : hDFS.isTree.IsAncestor r p.val w_max := by
          have hp_lt_w : hld.dfnVal p.val < hld.dfnVal w_max := by
            have hne_dfn : hld.dfnVal p.val ≠ hld.dfnVal w_max := fun h ↦
              hp_ne_w (hld.dfnVal_injective h)
            omega
          by_contra hnot
          have hsolid_lt : ∀ (x y : V),
              hld.pathTop x = q' → hDFS.isTree.IsAncestor r q'.val y → hld.pathTop y ≠ q' →
              hld.dfnVal x < hld.dfnVal y := by
            intro x y hpx hqy hpy
            by_cases hx_y : hDFS.isTree.IsAncestor r x y
            · have hne : x ≠ y := fun h ↦ hpy (h ▸ hpx)
              exact hld.dfnVal_lt_of_isAncestor_ne hx_y hne
            · set a := hld.lca x y
              have hax : hDFS.isTree.IsAncestor r a x :=
                ((hld.isAncestor_lca_iff x y a).mp (hDFS.isTree.isAncestor_refl r a)).1
              have hay : hDFS.isTree.IsAncestor r a y :=
                ((hld.isAncestor_lca_iff x y a).mp (hDFS.isTree.isAncestor_refl r a)).2
              have hax_ne : a ≠ x := fun hEq ↦ hx_y (hEq ▸ hay)
              have hay_ne : a ≠ y := by
                intro hEq
                have hqa : hDFS.isTree.IsAncestor r q'.val a :=
                  (hld.isAncestor_lca_iff x y q'.val).mpr
                    ⟨hpx ▸ hld.pathTop_isAncestor_self x, hqy⟩
                have hpt_a :=
                  hld.pathTop_eq_of_isAncestor_of_pathTop_eq hax (by rw [hpx]; exact hqa)
                exact hpy (by rw [← hEq, hpt_a, hpx])
              obtain ⟨cx, ⟨hcx_c, hcx_x⟩, _⟩ :=
                (hDFS.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hax, hax_ne.symm⟩
              obtain ⟨cy, ⟨hcy_c, hcy_y⟩, _⟩ :=
                (hDFS.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hay, hay_ne.symm⟩
              have hcx_ne_cy : cx ≠ cy := by
                intro hEq; subst hEq
                have hca : hDFS.isTree.IsAncestor r cx a :=
                  (hld.isAncestor_lca_iff x y cx).mpr ⟨hcx_x, hcy_y⟩
                exact hcx_c.ne (hDFS.isTree.isAncestor_antisymm hcx_c.isAncestor hca)
              have hcx_solid : hld.isSolidChild a cx := by
                by_contra hns
                have hpar_cx : hDFS.isTree.treeParent r cx = a :=
                  hDFS.isTree.isAncestor_treeParent_of_isChild hcx_c
                have hcx_top : hld.isPathTop cx :=
                  Or.inr ⟨hpar_cx ▸ hcx_c, by rw [hpar_cx]; exact hns⟩
                have hpt_cx := hld.pathTop_of_isPathTop hcx_top
                have hqa : hDFS.isTree.IsAncestor r q'.val a :=
                  (hld.isAncestor_lca_iff x y q'.val).mpr
                    ⟨hpx ▸ hld.pathTop_isAncestor_self x, hqy⟩
                have hpt_x : hld.pathTop cx = hld.pathTop x :=
                  hld.pathTop_eq_of_isAncestor_of_pathTop_eq hcx_x
                    (by rw [hpx]; exact hDFS.isTree.isAncestor_trans hqa hcx_c.isAncestor)
                have hq_eq_cx : q'.val = cx := by
                  have h1 : (⟨cx, hcx_top⟩ : hld.ShallowNode) = q' :=
                    hpt_cx.symm.trans (hpt_x.trans hpx)
                  exact (congrArg Subtype.val h1).symm
                exact hcx_c.ne (hDFS.isTree.isAncestor_antisymm hcx_c.isAncestor (hq_eq_cx ▸ hqa))
              have h1 := hld.dfnVal_solid_child hcx_solid
              have h2 := ((hld.dfn_subtree_iff cx x).mp hcx_x).2
              have h3 := ((hld.dfn_subtree_iff cy y).mp hcy_y).1
              have hcy_gt : hld.lastDfn cx < hld.dfnVal cy := by
                by_contra hle'
                have hge' : hld.dfnVal cy ≤ hld.lastDfn cx := by omega
                have hcy_gt_a : hld.dfnVal a < hld.dfnVal cy :=
                  hld.dfnVal_lt_of_isAncestor_ne hcy_c.isAncestor hcy_c.ne
                have hcx_anc_cy : hDFS.isTree.IsAncestor r cx cy :=
                  (hld.dfn_subtree_iff cx cy).mpr ⟨by omega, hge'⟩
                have hdisj := hDFS.isTree.disjoint_sector_of_isChild_ne hcx_c hcy_c hcx_ne_cy
                exact Set.disjoint_left.mp hdisj hcx_anc_cy (hDFS.isTree.isAncestor_refl r cy)
              omega
          have hlt := hsolid_lt w_max p.val hpt_w hqp_T
            (by rw [hld.pathTop_of_isPathTop p.property]; exact hqne.symm)
          omega
        exact hqne (by
          have h1 := hld.pathTop_eq_of_isAncestor_of_pathTop_eq hp_w
            (by rw [hpt_w]; exact hqp_T)
          rw [hld.pathTop_of_isPathTop p.property, hpt_w] at h1
          exact h1.symm)
      anc_des_prop := by
        intro u _ v _ huv
        have hs := hld.pathTop_isAncestor huv
        by_cases hEq : hld.pathTop u = hld.pathTop v
        · left; rw [hEq]
        · right
          have hv_lt := hld.dfnVal_lt_card (hld.pathTop v).val
          simp only [ancNodes, hv_lt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
            hld.pathTop_of_isPathTop (hld.pathTop v).property]
          exact (hancChain_spec _ (hld.pathTop v) (hlog_le_card _)).2.2 (hld.pathTop u) hs hEq
      ancestors_card_le := by
        intro w S hS
        have hsub : S ⊆ insert (hld.dfnVal (hld.pathTop w).val)
            (ancNodes (hld.dfnVal (hld.pathTop w).val)).toFinset := by
          intro ν hν
          obtain ⟨hν_nd, hν_lt, hanc_w⟩ := hS ν hν
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hν_nd
          rw [hld.vertexOfDfn_dfnVal] at hanc_w
          have hqw_S := hld.pathTop_isAncestor hanc_w
          rw [hld.pathTop_of_isPathTop q.property] at hqw_S
          rw [Finset.mem_insert, List.mem_toFinset]
          by_cases hEq : q = hld.pathTop w
          · left; rw [hEq]
          · right
            have hw_lt := hld.dfnVal_lt_card (hld.pathTop w).val
            simp only [ancNodes, hw_lt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
              hld.pathTop_of_isPathTop (hld.pathTop w).property]
            exact (hancChain_spec _ (hld.pathTop w) (hlog_le_card _)).2.2 q hqw_S hEq
        have hlen_anc : (ancNodes (hld.dfnVal (hld.pathTop w).val)).length =
            hld.shallowTree.dist hld.shallowRoot (hld.pathTop w) := by
          have hw_lt := hld.dfnVal_lt_card (hld.pathTop w).val
          simp only [ancNodes, hw_lt, ↓reduceDIte, hld.vertexOfDfn_dfnVal,
            hld.pathTop_of_isPathTop (hld.pathTop w).property]
          have hlen_go : ∀ (fuel : ℕ) (μ : hld.ShallowNode),
              hld.shallowTree.dist hld.shallowRoot μ ≤ fuel →
              (hldAncChain hld fuel μ).length = hld.shallowTree.dist hld.shallowRoot μ := by
            intro fuel
            induction fuel with
            | zero =>
              intro μ hd
              simp only [hldAncChain, List.length_nil]
              omega
            | succ f ih =>
              intro μ hd
              by_cases hμr : μ = hld.shallowRoot
              · simp [hldAncChain, hμr]
              · have hd_p := hld.shallowTree_dist_eq_parent_add_one μ hμr
                simp only [hldAncChain, hμr, ↓reduceIte, List.length_cons]
                rw [ih (hld.shallowParent μ) (by omega)]
                omega
          exact hlen_go (Fintype.card V) (hld.pathTop w) (hlog_le_card _)
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_insert_le (hld.dfnVal (hld.pathTop w).val)
          (ancNodes (hld.dfnVal (hld.pathTop w).val)).toFinset
        have hc3 := List.toFinset_card_le (ancNodes (hld.dfnVal (hld.pathTop w).val))
        have hlog := hld.shallowTree_dist_le_log (hld.pathTop w)
        omega }

theorem ofHLD_height (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r) :
    (ShallowPathDecomp.ofHLD hDFS hld).height = Nat.log 2 (Fintype.card V) + 1 := by
  rfl

end ShallowPathDecomp

end ShallowDecomp

end Papers.arxiv_1810_01726
