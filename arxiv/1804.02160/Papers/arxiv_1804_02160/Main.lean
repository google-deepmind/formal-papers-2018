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

public import Papers.arxiv_1804_02160.CutsetCounterexamples
public import Papers.arxiv_1804_02160.DDOperations
public import Papers.arxiv_1804_02160.ForbiddenZDDLowerBound
public import Papers.arxiv_1804_02160.Observations

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# End-to-End 4-Step Proposed Algorithm and Appendix A Worked Example (`arXiv:1804.02160`)

This module assembles the complete four-step algorithm of Section 3 (`main.tex:296-303, 375-398`)
and verifies the full Appendix A worked example on `C_4` (`main.tex:764-780`):

- `zddULift`: universe-lifting adapter preserving exact family and size.
- `tddSignedForbidden` (`T_{𝒮^±}`, Step 2, `main.tex:375-378`): subsetting `cutsetTDD` by
  `forbiddenZDD`, with exact correctness `tddSignedForbidden_mem_family_iff` and combined width
  bound `tddSignedForbidden_width_le` (`≤ (B_{f+1} * L + 1) * (6^f + 1)`).
- `zddForbiddenSuperset` (`Z_{𝒮^↑}`, Step 3, `main.tex:381-397`): superset ZDD from `T_{𝒮^±}`
  unioned with the linear-size single-vertex ZDDs `Z_v` (`p(v) < L`), with exact characterization
  `zddForbiddenSuperset_mem_family_iff`.
- `lowerBoundPartitionZDD` (`Z_ℬ = Z_𝒜 \ Z_{𝒮^↑}`, Step 4, `main.tex:301`): end-to-end exact
  correctness theorem `lowerBoundPartitionZDD_mem_family_iff` and set-level reformulation
  `lowerBoundPartitionZDD_edgeSet_family`.
- `appendixA_c4_worked_example`: full verification of the Appendix A `C_4` example
  (`|𝒜| = 6`, `𝒮 = {{e_0}}`, `𝒮^± = {{+e_0, -e_1, -e_2}}`, `|𝒮^↑| = 8`,
  `ℬ = {{e_0, e_1}, {e_0, e_2}, {e_1, e_2}}`), serving also as an unconditional joint non-vacuity
  witness on a non-degenerate graph.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

/-! ### Universe-Polymorphic ZDD Lift -/

section ZDDLift

variable {m : ℕ}

private def liftDDNode.{v, u} {α : Type u} : DDNode α → DDNode (ULift.{v, u} α)
  | .bot => .bot
  | .top => .top
  | .nonTerm a => .nonTerm (ULift.up a)

private theorem fullLabel_liftDDNode.{v, u} {α : Type u} (lab : α → Fin m) (u : DDNode α) :
    fullLabel (fun x : ULift.{v, u} α ↦ lab x.down) (liftDDNode.{v, u} u) = fullLabel lab u := by
  cases u <;> simp [liftDDNode]

/-- Universe-lifting adapter `ZDD.{u} m → ZDD.{max u v} m` preserving exact represented family
and diagram size. -/
def zddULift.{v, u} (Z : ZDD.{u} m) : ZDD.{max u v} m where
  Node := ULift.{v, u} Z.Node
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label x := Z.label x.down
  lo x := liftDDNode.{v, u} (Z.lo x.down)
  hi x := liftDDNode.{v, u} (Z.hi x.down)
  root := liftDDNode.{v, u} Z.root
  lo_lt x := by
    rw [fullLabel_liftDDNode]
    exact Z.lo_lt x.down
  hi_lt x := by
    rw [fullLabel_liftDDNode]
    exact Z.hi_lt x.down

private theorem zddULift_acceptPath_mp.{v, u} (Z : ZDD.{u} m) :
    ∀ {u' : DDNode (zddULift.{v, u} Z).Node} {A : Finset (Fin m)},
      (zddULift.{v, u} Z).AcceptPath u' A →
      ∀ u₀ : DDNode Z.Node, liftDDNode.{v, u} u₀ = u' → Z.AcceptPath u₀ A := by
  intro u' A h'
  induction h' with
  | top =>
    intro u₀ hu
    cases u₀ <;> simp [liftDDNode] at hu
    exact .top
  | lo α S _ ih =>
    intro u₀ hu
    cases u₀ with
    | bot | top => simp [liftDDNode] at hu
    | nonTerm a =>
      dsimp only [liftDDNode] at hu
      injection hu with hα
      have hlo : liftDDNode.{v, u} (Z.lo a) = (zddULift.{v, u} Z).lo α := by
        rw [← hα]; rfl
      exact .lo a S (ih (Z.lo a) hlo)
  | hi α S _ ih =>
    intro u₀ hu
    cases u₀ with
    | bot | top => simp [liftDDNode] at hu
    | nonTerm a =>
      dsimp only [liftDDNode] at hu
      injection hu with hα
      have hhi : liftDDNode.{v, u} (Z.hi a) = (zddULift.{v, u} Z).hi α := by
        rw [← hα]; rfl
      have hlab : (zddULift.{v, u} Z).label α = Z.label a := by
        rw [← hα]; rfl
      rw [hlab]
      exact .hi a S (ih (Z.hi a) hhi)

private theorem zddULift_acceptPath_iff.{v, u} (Z : ZDD.{u} m) (u : DDNode Z.Node)
    (A : Finset (Fin m)) :
    (zddULift.{v, u} Z).AcceptPath (liftDDNode.{v, u} u) A ↔ Z.AcceptPath u A := by
  constructor
  · intro h
    exact zddULift_acceptPath_mp.{v, u} Z h u rfl
  · intro h
    induction h with
    | top => exact .top
    | lo a S _ ih => exact ZDD.AcceptPath.lo (Z := zddULift.{v, u} Z) (ULift.up a) S ih
    | hi a S _ ih => exact ZDD.AcceptPath.hi (Z := zddULift.{v, u} Z) (ULift.up a) S ih

/-- `zddULift` preserves the represented set family identically. -/
@[simp]
theorem zddULift_mem_family_iff.{v, u} (Z : ZDD.{u} m) (A : Finset (Fin m)) :
    A ∈ (zddULift.{v, u} Z).family ↔ A ∈ Z.family := by
  rw [ZDD.mem_family_iff, ZDD.mem_family_iff]
  exact zddULift_acceptPath_iff.{v, u} Z Z.root A

/-- `zddULift` preserves ZDD size identically. -/
@[simp]
theorem zddULift_size.{v, u} (Z : ZDD.{u} m) : (zddULift.{v, u} Z).size = Z.size := by
  rw [ZDD.size_eq_card, ZDD.size_eq_card]
  exact Fintype.card_ulift Z.Node

end ZDDLift

/-! ### Four-Step Algorithm (`Sec. 3.1–3.4`) -/

section Pipeline

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- **Step 2 (`T_{𝒮^±}`, `Sec. 3.3`, `main.tex:375-378`)**: TDD representing all signed forbidden
components with minimal cutset, built by subsetting `cutsetTDD` with `forbiddenZDD`. -/
def tddSignedForbidden (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ) : TDD.{u} m :=
  tddSubsetByZDD (forbiddenZDD edgeOrder p L) (cutsetTDD edgeOrder)

/-- Exact soundness and completeness of Step 2 (`T_{𝒮^±}`, `Sec. 3.3`, `main.tex:375-378`):
a signed index set `X` belongs to `(tddSignedForbidden edgeOrder p L).family` iff its mapped
signed subgraph equals `S^±` for some forbidden connected component `S ∈ 𝒮`. -/
theorem tddSignedForbidden_mem_family_iff (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (X : SignedSet (Fin m)) :
    X ∈ (tddSignedForbidden edgeOrder p L).family ↔
      ∃ S ∈ forbiddenComponents G p L,
        signedEdgeSetOf edgeOrder X = signedSubgraphWithMinCut G S := by
  rw [tddSignedForbidden, tddSubsetByZDD_mem_family_iff, cutsetTDD_mem_family_iff,
    forbiddenZDD_mem_family_iff]
  constructor
  · rintro ⟨hobs, hforb⟩
    rcases observation2_minimal_cutset_iff.mp hobs with ⟨S, hSsub, hXeq⟩
    have hpos_eq : edgeSetOf edgeOrder X.pos = S := by
      rw [← pos_signedEdgeSetOf, hXeq, pos_signedSubgraphWithMinCut hSsub]
    exact ⟨S, hpos_eq ▸ hforb, hXeq⟩
  · rintro ⟨S, hforb, hXeq⟩
    have hSsub : S ⊆ graphEdges G :=
      (isConnectedEdgeSet_iff.mp (mem_forbiddenComponents_iff.mp hforb).2.1).1
    have hpos_eq : edgeSetOf edgeOrder X.pos = S := by
      rw [← pos_signedEdgeSetOf, hXeq, pos_signedSubgraphWithMinCut hSsub]
    exact ⟨observation2_minimal_cutset_iff.mpr ⟨S, hSsub, hXeq⟩, hpos_eq ▸ hforb⟩

/-- Combined width bound for `T_{𝒮^±}` (`Sec. 3.2–3.3`, Repaired Lemma 1 + Lemma 2 + subsetting):
for positive vertex weights `∀ v, 1 ≤ p v` and `1 ≤ L`, the width of `T_{𝒮^±}` is at most
`(B_{f+1} * L + 1) * (6^f + 1)`. -/
theorem tddSignedForbidden_width_le (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ)
    (hp : ∀ v : V, 1 ≤ p v) {L : ℕ} (hL : 1 ≤ L) :
    (tddSignedForbidden edgeOrder p L).width ≤
      (Nat.bell (maxFrontierWidth edgeOrder + 1) * L + 1) *
        (6 ^ maxFrontierWidth edgeOrder + 1) := by
  have hsub := tddSubsetByZDD_width_le_of_leveled
    (forbiddenZDD edgeOrder p L) (cutsetTDD edgeOrder)
    (forbiddenZDD_root_label edgeOrder p L) (forbiddenZDD_child_label edgeOrder p L)
    (cutsetTDD_root_label edgeOrder) (cutsetTDD_child_label edgeOrder)
  have hZ := forbiddenZDD_width_le edgeOrder p hp L hL
  have hT := cutsetTDD_width_le edgeOrder
  exact hsub.trans (Nat.mul_le_mul (Nat.add_le_add_right hZ 1) (Nat.add_le_add_right hT 1))

/-- **Step 3 (`Z_{𝒮^↑}`, `Sec. 3.4`, `main.tex:381-397`)**: ZDD representing all graph partitions
containing either an edge-bearing forbidden component (`tddToSupersetZDD T_{𝒮^±}`) or an isolated
vertex of weight `< L` (`zddSingleVertexForbidden edgeOrder v`). -/
noncomputable def zddForbiddenSuperset (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ) :
    ZDD.{u} m :=
  zddUnionList
    (tddToSupersetZDD (tddSignedForbidden edgeOrder p L))
    ((Finset.univ.filter fun v : V ↦ p v < L).toList.map fun v ↦
      zddULift.{u, 0} (zddSingleVertexForbidden edgeOrder v))

omit [Fintype V] in
private theorem matchesSignedSet_map_iff (edgeOrder : Fin m ≃ G.edgeSet)
    (A : Finset (Fin m)) (X : SignedSet (Fin m)) :
    MatchesSignedSet (edgeSetOf edgeOrder A) (signedEdgeSetOf edgeOrder X) ↔
      MatchesSignedSet A X := by
  rw [matchesSignedSet_iff, matchesSignedSet_iff, pos_signedEdgeSetOf, neg_signedEdgeSetOf]
  constructor
  · rintro ⟨hsub, hdisj⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (edgeAt_mem_edgeSetOf_iff edgeOrder).mp
        (hsub ((edgeAt_mem_edgeSetOf_iff edgeOrder).mpr hi))
    · rw [Finset.disjoint_left] at hdisj ⊢
      intro i hi hiA
      exact hdisj ((edgeAt_mem_edgeSetOf_iff edgeOrder).mpr hi)
        ((edgeAt_mem_edgeSetOf_iff edgeOrder).mpr hiA)
  · rintro ⟨hsub, hdisj⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
      exact (edgeAt_mem_edgeSetOf_iff edgeOrder).mpr (hsub hi)
    · rw [Finset.disjoint_left] at hdisj ⊢
      intro e he heA
      rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
      exact hdisj hi ((edgeAt_mem_edgeSetOf_iff edgeOrder).mp heA)

/-- Exact soundness and completeness of Step 3 (`Z_{𝒮^↑}`, `Sec. 3.4`, `main.tex:381-397`):
`A ∈ (zddForbiddenSuperset edgeOrder p L).family` iff `edgeSetOf edgeOrder A` lies in
`forbiddenSupersetFull G p L`, equivalently iff `edgeSetOf edgeOrder A` violates the component
weight lower bound `L`. -/
theorem zddForbiddenSuperset_mem_family_iff (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (A : Finset (Fin m)) :
    A ∈ (zddForbiddenSuperset edgeOrder p L).family ↔
      edgeSetOf edgeOrder A ∈ forbiddenSupersetFull G p L := by
  rw [zddForbiddenSuperset, zddUnionList_mem_family_iff, tddToSupersetZDD_mem_family_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_exists_and_eq_and, zddULift_mem_family_iff, zddSingleVertexForbidden_mem_family_iff]
  rw [mem_forbiddenSupersetFull_def]
  simp only [edgeSetOf_subset_graphEdges edgeOrder A, true_and]
  apply or_congr
  · constructor
    · rintro ⟨X, hX, hmatch⟩
      rcases (tddSignedForbidden_mem_family_iff edgeOrder p L X).mp hX with ⟨S, hS, hXeq⟩
      refine ⟨S, hS, ?_⟩
      rw [← hXeq]
      exact (matchesSignedSet_map_iff edgeOrder A X).mpr hmatch
    · rintro ⟨S, hS, hmatch⟩
      have hSsub : S ⊆ graphEdges G :=
        (isConnectedEdgeSet_iff.mp (mem_forbiddenComponents_iff.mp hS).2.1).1
      let T0 := signedSubgraphWithMinCut G S
      let X : SignedSet (Fin m) :=
        { pos := indexSetOf edgeOrder T0.pos
          neg := indexSetOf edgeOrder T0.neg
          disjoint_pos_neg := by
            rw [Finset.disjoint_left]
            intro i hp hn
            rw [mem_indexSetOf] at hp hn
            exact Finset.disjoint_left.mp T0.disjoint_pos_neg hp hn }
      have hXmap : signedEdgeSetOf edgeOrder X = T0 := by
        ext e
        · rw [pos_signedEdgeSetOf]
          have hpos_sub : T0.pos ⊆ graphEdges G := by
            rw [pos_signedSubgraphWithMinCut hSsub]; exact hSsub
          rw [edgeSetOf_indexSetOf edgeOrder hpos_sub]
        · rw [neg_signedEdgeSetOf]
          have hneg_sub : T0.neg ⊆ graphEdges G := by
            intro e' he'
            exact (Finset.mem_sdiff.mp ((mem_neg_signedSubgraphWithMinCut).mp he').1).1
          rw [edgeSetOf_indexSetOf edgeOrder hneg_sub]
      refine ⟨X, (tddSignedForbidden_mem_family_iff edgeOrder p L X).mpr ⟨S, hS, hXmap⟩, ?_⟩
      rw [← matchesSignedSet_map_iff edgeOrder A X, hXmap]
      exact hmatch
  · constructor
    · rintro ⟨v, hvlt, hno⟩
      refine ⟨v, hvlt, ?_⟩
      intro e he
      rcases (mem_edgeSetOf_iff edgeOrder).mp he with ⟨i, hiA, rfl⟩
      exact hno i hiA
    · rintro ⟨v, hvlt, hno⟩
      refine ⟨v, hvlt, ?_⟩
      intro i hiA
      exact hno (edgeAt edgeOrder i) ((edgeAt_mem_edgeSetOf_iff edgeOrder).mpr hiA)

/-- Equivalent negation form of Step 3 (`main.tex:396-397`): `Z_{𝒮^↑}` accepts `A` iff the
partition `edgeSetOf edgeOrder A` fails `SatisfiesLowerBound p L`. -/
theorem zddForbiddenSuperset_mem_family_iff_not_lowerBound (edgeOrder : Fin m ≃ G.edgeSet)
    (p : V → ℕ) (L : ℕ) (A : Finset (Fin m)) :
    A ∈ (zddForbiddenSuperset edgeOrder p L).family ↔
      ¬ SatisfiesLowerBound p L (edgeSetOf edgeOrder A) := by
  rw [zddForbiddenSuperset_mem_family_iff,
    mem_forbiddenSupersetFull_iff (edgeSetOf_subset_graphEdges edgeOrder A)]

/-- **Step 4 (`Z_ℬ = Z_𝒜 \ Z_{𝒮^↑}`, `Sec. 3.1`, `main.tex:301`)**: the complete proposed
algorithm taking an input ZDD `Z_A` of graph partitions of `G` and returning a ZDD representing
all partitions in `Z_A` whose every connected component has weight at least `L`. -/
noncomputable def lowerBoundPartitionZDD (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (Z_A : ZDD.{v} m) : ZDD.{max u v} m :=
  zddDiff (zddULift.{u, v} Z_A) (zddULift.{v, u} (zddForbiddenSuperset edgeOrder p L))

/-- **Main End-to-End Correctness Theorem (`Sec. 3.1–3.4`, `main.tex:296-303, 381-398`)**:
for any finite graph `G`, edge order `edgeOrder`, vertex weight function `p`, lower bound `L`,
and input partition ZDD `Z_A`, the output ZDD `lowerBoundPartitionZDD edgeOrder p L Z_A`
represents *exact* membership: `A` is accepted iff `A ∈ Z_A.family` and every connected component
of the partition `(V, edgeSetOf edgeOrder A)` has total vertex weight at least `L`. -/
theorem lowerBoundPartitionZDD_mem_family_iff (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (Z_A : ZDD.{v} m) (A : Finset (Fin m)) :
    A ∈ (lowerBoundPartitionZDD edgeOrder p L Z_A).family ↔
      A ∈ Z_A.family ∧ SatisfiesLowerBound p L (edgeSetOf edgeOrder A) := by
  rw [lowerBoundPartitionZDD, zddDiff_mem_family_iff, zddULift_mem_family_iff,
    zddULift_mem_family_iff, zddForbiddenSuperset_mem_family_iff_not_lowerBound, not_not]

/-- Set-level image reformulation of end-to-end correctness (`main.tex:301`): the edge-set family
represented by `lowerBoundPartitionZDD` equals `{E' ∈ 𝒜 | SatisfiesLowerBound p L E'}`. -/
theorem lowerBoundPartitionZDD_edgeSet_family (edgeOrder : Fin m ≃ G.edgeSet) (p : V → ℕ) (L : ℕ)
    (Z_A : ZDD.{v} m) :
    edgeSetOf edgeOrder '' (lowerBoundPartitionZDD edgeOrder p L Z_A).family =
      {E' ∈ edgeSetOf edgeOrder '' Z_A.family | SatisfiesLowerBound p L E'} := by
  ext E'
  simp only [Set.mem_image, Set.mem_ofPred_eq, lowerBoundPartitionZDD_mem_family_iff]
  constructor
  · rintro ⟨A, ⟨hA, hsat⟩, rfl⟩
    exact ⟨⟨A, hA, rfl⟩, hsat⟩
  · rintro ⟨⟨A, hA, rfl⟩, hsat⟩
    exact ⟨A, ⟨hA, hsat⟩, rfl⟩

end Pipeline

/-! ### Appendix A Worked Example (`C_4`, `main.tex:764-780`) and Joint Non-Vacuity Witness -/

section AppendixA

/-- The 4-cycle `C_4` of Appendix A (`main.tex:766-780`, Fig. 3): edges
`e_0 = {0, 1}`, `e_1 = {1, 2}`, `e_2 = {0, 3}`, `e_3 = {2, 3}`. -/
def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(1, 2), s(0, 3), s(2, 3)}

private theorem c4_mem_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ c4Graph.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 3) ∨ e = s(2, 3) := by
  simp only [c4Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h; exact h.1
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [Sym2.diagSet]⟩

/-- Edge enumeration of `C_4` matching Appendix A (`main.tex:766-780`):
`e_0 = {0, 1}`, `e_1 = {1, 2}`, `e_2 = {0, 3}`, `e_3 = {2, 3}`. -/
def c4EdgeOrder : Fin 4 ≃ c4Graph.edgeSet where
  toFun
    | ⟨0, _⟩ => ⟨s(0, 1), (c4_mem_edgeSet_iff _).mpr (Or.inl rfl)⟩
    | ⟨1, _⟩ => ⟨s(1, 2), (c4_mem_edgeSet_iff _).mpr (Or.inr (Or.inl rfl))⟩
    | ⟨2, _⟩ => ⟨s(0, 3), (c4_mem_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | ⟨3, _⟩ => ⟨s(2, 3), (c4_mem_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  invFun e :=
    if e.1 = s(0, 1) then (0 : Fin 4)
    else if e.1 = s(1, 2) then 1
    else if e.1 = s(0, 3) then 2
    else 3
  left_inv := by
    intro i; fin_cases i <;> dsimp only
    · rfl
    · have h : s((1 : Fin 4), 2) ≠ s(0, 1) := by decide
      simp [h]
    · have h1 : s((0 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((0 : Fin 4), 3) ≠ s(1, 2) := by decide
      simp [h1, h2]
    · have h1 : s((2 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 4), 3) ≠ s(1, 2) := by decide
      have h3 : s((2 : Fin 4), 3) ≠ s(0, 3) := by decide
      simp [h1, h2, h3]
  right_inv := by
    rintro ⟨e, he⟩
    rcases (c4_mem_edgeSet_iff e).mp he with rfl | rfl | rfl | rfl
    · rfl
    · apply Subtype.ext
      have h : s((1 : Fin 4), 2) ≠ s(0, 1) := by decide
      dsimp only; simp [h]
    · apply Subtype.ext
      have h1 : s((0 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((0 : Fin 4), 3) ≠ s(1, 2) := by decide
      dsimp only; simp [h1, h2]
    · apply Subtype.ext
      have h1 : s((2 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 4), 3) ≠ s(1, 2) := by decide
      have h3 : s((2 : Fin 4), 3) ≠ s(0, 3) := by decide
      dsimp only; simp [h1, h2, h3]

/-- Vertex weights `p = (1, 1, 3, 3)` for the Appendix A `C_4` example (`main.tex:766-780`). -/
def c4Weight : Fin 4 → ℕ := ![1, 1, 3, 3]

private def cardTwoStep (i : Fin 4) (cnt : Fin 3) (b : Bool) : Option (Fin 3) :=
  let next := cnt.1 + if b then 1 else 0
  if h : next ≤ 2 then
    if i.1 < 3 then some ⟨next, by omega⟩
    else if next = 2 then some ⟨next, by omega⟩ else none
  else none

/-- Input ZDD `Z_𝒜` for Appendix A (`main.tex:768-769`): represents the 6 two-component
partitions of `C_4` (all 2-edge subsets of `Fin 4`). -/
def c4InputZDD : ZDD.{0} 4 :=
  fbsBuildZDD (0 : Fin 3) cardTwoStep false

private theorem c4InputZDD_mem_family_iff (A : Finset (Fin 4)) :
    A ∈ c4InputZDD.family ↔ A.card = 2 := by
  rw [c4InputZDD, fbsBuildZDD_mem_family_iff]
  simp only [show 0 < 4 by omega, ↓reduceIte]
  have hrun : ∀ k < 4, ∀ (cnt : Fin 3),
      (fbsRunZDDFrom cardTwoStep k cnt A).isSome = true ↔
        cnt.1 + (A.filter fun j : Fin 4 ↦ k ≤ j.1).card = 2 := by
    intro k
    induction hrem : 4 - k using Nat.strong_induction_on generalizing k with
    | ind d ihd =>
      intro hkm cnt
      rw [fbsRunZDDFrom_of_lt _ hkm]
      set i : Fin 4 := ⟨k, hkm⟩
      have hi_val : i.1 = k := rfl
      have hfilt : (A.filter fun j : Fin 4 ↦ k ≤ j.1) =
          (if i ∈ A then {i} else ∅) ∪ (A.filter fun j : Fin 4 ↦ k + 1 ≤ j.1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hiA : i ∈ A
        · simp only [hiA, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨hjA, hkj⟩
            by_cases hji : j = i
            · exact Or.inl hji
            · have hne : j.1 ≠ k := fun h ↦ hji (Fin.ext h)
              exact Or.inr ⟨hjA, by omega⟩
          · rintro (rfl | ⟨hjA, hkj⟩)
            · exact ⟨hiA, le_rfl⟩
            · exact ⟨hjA, by omega⟩
        · simp only [hiA, ↓reduceIte, Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨hjA, hkj⟩
            have hne : j.1 ≠ k := fun h ↦ hiA ((Fin.ext h : j = i) ▸ hjA)
            exact ⟨hjA, by omega⟩
          · rintro ⟨hjA, hkj⟩
            exact ⟨hjA, by omega⟩
      have hdisj : Disjoint (if i ∈ A then ({i} : Finset (Fin 4)) else ∅)
          (A.filter fun j : Fin 4 ↦ k + 1 ≤ j.1) := by
        split_ifs
        · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          rintro ⟨_, hle⟩; omega
        · exact Finset.disjoint_empty_left _
      have hcard_eq : (A.filter fun j : Fin 4 ↦ k ≤ j.1).card =
          (if decide (i ∈ A) then 1 else 0) + (A.filter fun j : Fin 4 ↦ k + 1 ≤ j.1).card := by
        rw [hfilt, Finset.card_union_of_disjoint hdisj]
        by_cases hiA : i ∈ A <;> simp [hiA]
      dsimp only [cardTwoStep]
      by_cases hle2 : cnt.1 + (if decide (i ∈ A) then 1 else 0) ≤ 2
      · simp only [hle2, ↓reduceDIte]
        by_cases hlt3 : k < 3
        · simp only [hi_val, hlt3, ↓reduceIte]
          rw [ihd (4 - (k + 1)) (by omega) (k + 1) rfl (by omega) ⟨_, by omega⟩]
          dsimp only
          rw [hcard_eq]
          omega
        · have hk3 : k = 3 := by omega
          have hrem0 : (A.filter fun j : Fin 4 ↦ k + 1 ≤ j.1) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _; omega
          simp only [hi_val, hlt3, ↓reduceIte]
          by_cases heq2 : cnt.1 + (if decide (i ∈ A) then 1 else 0) = 2
          · simp only [heq2, ↓reduceIte]
            rw [fbsRunZDDFrom_of_ge _ (by omega), hcard_eq, hrem0, Finset.card_empty, Nat.add_zero]
            exact ⟨fun _ ↦ heq2, fun _ ↦ rfl⟩
          · simp only [heq2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
            rw [hcard_eq, hrem0, Finset.card_empty, Nat.add_zero]
            exact heq2
      · simp only [hle2, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff]
        rw [hcard_eq]
        omega
  rw [hrun 0 (by omega) 0]
  simp

private theorem c4_forbiddenComponents_iff (A : Finset (Fin 4)) :
    edgeSetOf c4EdgeOrder A ∈ forbiddenComponents c4Graph c4Weight 3 ↔ A = {0} := by
  have h0 : edgeAt c4EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
  have h1 : edgeAt c4EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
  have h2 : edgeAt c4EdgeOrder 2 = s(0, 3) := by rw [edgeAt_eq_val]; rfl
  have h3 : edgeAt c4EdgeOrder 3 = s(2, 3) := by rw [edgeAt_eq_val]; rfl
  rw [mem_forbiddenComponents_iff]
  constructor
  · rintro ⟨hne, _, hwt⟩
    have hnot1 : (1 : Fin 4) ∉ A := by
      intro h1A
      have h2dom : (2 : Fin 4) ∈ edgeDom (edgeSetOf c4EdgeOrder A) :=
        mem_edgeDom.mpr ⟨edgeAt c4EdgeOrder 1,
          (edgeAt_mem_edgeSetOf_iff c4EdgeOrder).mpr h1A, by rw [h1]; decide⟩
      have hge : 3 ≤ edgeDomWeight c4Weight (edgeSetOf c4EdgeOrder A) := by
        rw [edgeDomWeight_eq_sum]
        calc (3 : ℕ) = c4Weight 2 := rfl
          _ ≤ ∑ v ∈ edgeDom (edgeSetOf c4EdgeOrder A), c4Weight v :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2dom
      omega
    have hnot2 : (2 : Fin 4) ∉ A := by
      intro h2A
      have h3dom : (3 : Fin 4) ∈ edgeDom (edgeSetOf c4EdgeOrder A) :=
        mem_edgeDom.mpr ⟨edgeAt c4EdgeOrder 2,
          (edgeAt_mem_edgeSetOf_iff c4EdgeOrder).mpr h2A, by rw [h2]; decide⟩
      have hge : 3 ≤ edgeDomWeight c4Weight (edgeSetOf c4EdgeOrder A) := by
        rw [edgeDomWeight_eq_sum]
        calc (3 : ℕ) = c4Weight 3 := rfl
          _ ≤ ∑ v ∈ edgeDom (edgeSetOf c4EdgeOrder A), c4Weight v :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h3dom
      omega
    have hnot3 : (3 : Fin 4) ∉ A := by
      intro h3A
      have h2dom : (2 : Fin 4) ∈ edgeDom (edgeSetOf c4EdgeOrder A) :=
        mem_edgeDom.mpr ⟨edgeAt c4EdgeOrder 3,
          (edgeAt_mem_edgeSetOf_iff c4EdgeOrder).mpr h3A, by rw [h3]; decide⟩
      have hge : 3 ≤ edgeDomWeight c4Weight (edgeSetOf c4EdgeOrder A) := by
        rw [edgeDomWeight_eq_sum]
        calc (3 : ℕ) = c4Weight 2 := rfl
          _ ≤ ∑ v ∈ edgeDom (edgeSetOf c4EdgeOrder A), c4Weight v :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2dom
      omega
    rcases hne with ⟨e, he⟩
    rcases (mem_edgeSetOf_iff c4EdgeOrder).mp he with ⟨j, hjA, _⟩
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hjA hnot1
      · exact absurd hjA hnot2
      · exact absurd hjA hnot3
    subst hj0
    ext i
    fin_cases i <;> simp [hjA, hnot1, hnot2, hnot3]
  · rintro rfl
    have heset : edgeSetOf c4EdgeOrder {0} = {s((0 : Fin 4), 1)} := by
      ext e
      rw [mem_edgeSetOf_iff]
      simp [h0, eq_comm]
    have hdom : edgeDom ({s((0 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) = {0, 1} := by
      ext v; simp [mem_edgeDom]
    rw [heset]
    refine ⟨Finset.singleton_nonempty _, isConnectedEdgeSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rw [Finset.mem_singleton.mp he, mem_graphEdges]
      exact (c4_mem_edgeSet_iff _).mpr (Or.inl rfl)
    · rw [hdom]
      intro u hu v hv
      have hadj : (partitionGraph ({s((0 : Fin 4), 1)} : Finset (Sym2 (Fin 4)))).Adj 0 1 :=
        partitionGraph_adj.mpr ⟨Finset.mem_singleton_self _, by decide⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj.reachable
      · exact hadj.reachable.symm
      · exact SimpleGraph.Reachable.refl 1
    · rw [edgeDomWeight_eq_sum, hdom]
      decide

private theorem c4_signedMinCut_zero :
    signedSubgraphWithMinCut c4Graph (edgeSetOf c4EdgeOrder {0}) =
      signedEdgeSetOf c4EdgeOrder
        ({ pos := {0}, neg := {1, 2}, disjoint_pos_neg := by decide } : SignedSet (Fin 4)) := by
  have h0 : edgeAt c4EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
  have h1 : edgeAt c4EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
  have h2 : edgeAt c4EdgeOrder 2 = s(0, 3) := by rw [edgeAt_eq_val]; rfl
  have h3 : edgeAt c4EdgeOrder 3 = s(2, 3) := by rw [edgeAt_eq_val]; rfl
  have heset : edgeSetOf c4EdgeOrder {0} = {s((0 : Fin 4), 1)} := by
    ext e; rw [mem_edgeSetOf_iff]; simp [h0, eq_comm]
  have hdom : edgeDom ({s((0 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) = {0, 1} := by
    ext v; simp [mem_edgeDom]
  ext e
  · rw [pos_signedSubgraphWithMinCut (edgeSetOf_subset_graphEdges c4EdgeOrder {0}),
      pos_signedEdgeSetOf]
  · rw [mem_neg_signedSubgraphWithMinCut, neg_signedEdgeSetOf, mem_edgeSetOf_iff, heset, hdom,
      Finset.mem_sdiff, mem_graphEdges, c4_mem_edgeSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl | rfl, hne⟩, v, hv, hv01⟩
      · exact absurd rfl hne
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv01
        rcases hv01 with rfl | rfl <;> revert hv <;> decide
    · rintro ⟨j, hj, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [h1]
        exact ⟨⟨Or.inr (Or.inl rfl), by decide⟩, 1, by decide, by decide⟩
      · rw [h2]
        exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩, 0, by decide, by decide⟩

private theorem c4_forbiddenSuperset_iff (A : Finset (Fin 4)) :
    A ∈ (zddForbiddenSuperset c4EdgeOrder c4Weight 3).family ↔
      ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) ∨
      ((0 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) ∨
      ((0 : Fin 4) ∉ A ∧ (1 : Fin 4) ∉ A) := by
  have h0 : edgeAt c4EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
  have h1 : edgeAt c4EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
  have h2 : edgeAt c4EdgeOrder 2 = s(0, 3) := by rw [edgeAt_eq_val]; rfl
  have h3 : edgeAt c4EdgeOrder 3 = s(2, 3) := by rw [edgeAt_eq_val]; rfl
  rw [zddForbiddenSuperset, zddUnionList_mem_family_iff, tddToSupersetZDD_mem_family_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_exists_and_eq_and, zddULift_mem_family_iff, zddSingleVertexForbidden_mem_family_iff]
  have hstep2 : ∀ X : SignedSet (Fin 4),
      X ∈ (tddSignedForbidden c4EdgeOrder c4Weight 3).family ↔ X.pos = {0} ∧ X.neg = {1, 2} := by
    intro X
    rw [tddSignedForbidden_mem_family_iff]
    constructor
    · rintro ⟨S, hS, hXeq⟩
      have hSsub := (isConnectedEdgeSet_iff.mp (mem_forbiddenComponents_iff.mp hS).2.1).1
      have hS_idx : edgeSetOf c4EdgeOrder (indexSetOf c4EdgeOrder S) = S :=
        edgeSetOf_indexSetOf c4EdgeOrder hSsub
      have hidx0 : indexSetOf c4EdgeOrder S = {0} :=
        (c4_forbiddenComponents_iff _).mp (hS_idx.symm ▸ hS)
      rw [← hS_idx, hidx0, c4_signedMinCut_zero] at hXeq
      have hpos : X.pos = {0} := by
        have h := congrArg SignedSet.pos hXeq
        rw [pos_signedEdgeSetOf, pos_signedEdgeSetOf] at h
        exact edgeSetOf_injective c4EdgeOrder h
      have hneg : X.neg = {1, 2} := by
        have h := congrArg SignedSet.neg hXeq
        rw [neg_signedEdgeSetOf, neg_signedEdgeSetOf] at h
        exact edgeSetOf_injective c4EdgeOrder h
      exact ⟨hpos, hneg⟩
    · rintro ⟨hp, hn⟩
      refine ⟨edgeSetOf c4EdgeOrder {0}, (c4_forbiddenComponents_iff {0}).mpr rfl, ?_⟩
      rw [c4_signedMinCut_zero]
      have hX : X = { pos := {0}, neg := {1, 2}, disjoint_pos_neg := by decide } :=
        SignedSet.ext hp hn
      rw [hX]
  have hleft : (∃ X ∈ (tddSignedForbidden c4EdgeOrder c4Weight 3).family, MatchesSignedSet A X) ↔
      ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) := by
    constructor
    · rintro ⟨X, hX, hmatch⟩
      rcases (hstep2 X).mp hX with ⟨hp, hn⟩
      rcases matchesSignedSet_iff.mp hmatch with ⟨hsub, hdisj⟩
      rw [hp] at hsub; rw [hn] at hdisj
      exact ⟨hsub (Finset.mem_singleton_self _),
        Finset.disjoint_left.mp hdisj (by decide),
        Finset.disjoint_left.mp hdisj (by decide)⟩
    · rintro ⟨h0A, h1A, h2A⟩
      let X0 : SignedSet (Fin 4) := { pos := {0}, neg := {1, 2}, disjoint_pos_neg := by decide }
      refine ⟨X0, (hstep2 X0).mpr ⟨rfl, rfl⟩, matchesSignedSet_iff.mpr ⟨?_, ?_⟩⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact h0A
      · rw [Finset.disjoint_left]
        intro i hi
        simp only [X0, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
  have hright : (∃ v : Fin 4, c4Weight v < 3 ∧ ∀ i ∈ A, v ∉ edgeAt c4EdgeOrder i) ↔
      ((0 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) ∨ ((0 : Fin 4) ∉ A ∧ (1 : Fin 4) ∉ A) := by
    constructor
    · rintro ⟨v, hvlt, hno⟩
      fin_cases v
      · left
        exact ⟨fun h ↦ hno 0 h (by rw [h0]; decide), fun h ↦ hno 2 h (by rw [h2]; decide)⟩
      · right
        exact ⟨fun h ↦ hno 0 h (by rw [h0]; decide), fun h ↦ hno 1 h (by rw [h1]; decide)⟩
      · exfalso; revert hvlt; decide
      · exfalso; revert hvlt; decide
    · rintro (⟨h0n, h2n⟩ | ⟨h0n, h1n⟩)
      · refine ⟨0, by decide, ?_⟩
        intro i hiA
        fin_cases i
        · exact absurd hiA h0n
        · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1]; decide
        · exact absurd hiA h2n
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3]; decide
      · refine ⟨1, by decide, ?_⟩
        intro i hiA
        fin_cases i
        · exact absurd hiA h0n
        · exact absurd hiA h1n
        · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2]; decide
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3]; decide
  rw [hleft, hright]

/-- **Appendix A Worked Example (`main.tex:764-780`, Figs. 3–4)** and **unconditional joint
non-vacuity witness** for the complete 4-step pipeline on `C_4` with weights `(1, 1, 3, 3)` and
threshold `L = 3`:
1. Positive weights & threshold (`∀ v, 1 ≤ c4Weight v` and `1 ≤ 3`).
2. `|𝒜| = 6` (the six 2-component partitions of `C_4`).
3. Step 1: `Z_𝒮` accepts `{0}` (`{e_1}` in 1-indexed notation) uniquely.
4. Step 2: `T_{𝒮^±}` accepts `{+0, -1, -2}` (`{+e_1, -e_2, -e_3}`) uniquely.
5. Step 3: `|𝒮^↑| = 8`.
6. Step 4: `Z_ℬ = Z_𝒜 \ Z_{𝒮^↑}` accepts exactly `{0, 1}`, `{0, 2}`, and `{1, 2}`
   (`{e_1, e_2}`, `{e_1, e_3}`, and `{e_2, e_3}`). -/
theorem appendixA_c4_worked_example :
    (∀ v : Fin 4, 1 ≤ c4Weight v) ∧
    c4InputZDD.family.ncard = 6 ∧
    (∀ A : Finset (Fin 4), A ∈ (forbiddenZDD c4EdgeOrder c4Weight 3).family ↔ A = {0}) ∧
    (∀ X : SignedSet (Fin 4),
      X ∈ (tddSignedForbidden c4EdgeOrder c4Weight 3).family ↔
        X.pos = {0} ∧ X.neg = {1, 2}) ∧
    (zddForbiddenSuperset c4EdgeOrder c4Weight 3).family.ncard = 8 ∧
    (∀ A : Finset (Fin 4),
      A ∈ (lowerBoundPartitionZDD c4EdgeOrder c4Weight 3 c4InputZDD).family ↔
        A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2}) := by
  have hpos : ∀ v : Fin 4, 1 ≤ c4Weight v := by
    intro v; fin_cases v <;> decide
  have hAcard : c4InputZDD.family.ncard = 6 := by
    have heq : c4InputZDD.family =
        ↑(Finset.univ.filter fun A : Finset (Fin 4) ↦ A.card = 2) := by
      ext A; simp [c4InputZDD_mem_family_iff]
    rw [heq, Set.ncard_coe_finset]
    decide
  have hS : ∀ A : Finset (Fin 4),
      A ∈ (forbiddenZDD c4EdgeOrder c4Weight 3).family ↔ A = {0} := by
    intro A
    rw [forbiddenZDD_mem_family_iff, c4_forbiddenComponents_iff]
  have hSpm : ∀ X : SignedSet (Fin 4),
      X ∈ (tddSignedForbidden c4EdgeOrder c4Weight 3).family ↔ X.pos = {0} ∧ X.neg = {1, 2} := by
    intro X
    rw [tddSignedForbidden_mem_family_iff]
    constructor
    · rintro ⟨S, hS', hXeq⟩
      have hSsub := (isConnectedEdgeSet_iff.mp (mem_forbiddenComponents_iff.mp hS').2.1).1
      have hS_idx := edgeSetOf_indexSetOf c4EdgeOrder hSsub
      have hidx0 : indexSetOf c4EdgeOrder S = {0} :=
        (c4_forbiddenComponents_iff _).mp (hS_idx.symm ▸ hS')
      rw [← hS_idx, hidx0, c4_signedMinCut_zero] at hXeq
      have hp : X.pos = {0} := by
        have h := congrArg SignedSet.pos hXeq
        rw [pos_signedEdgeSetOf, pos_signedEdgeSetOf] at h
        exact edgeSetOf_injective c4EdgeOrder h
      have hn : X.neg = {1, 2} := by
        have h := congrArg SignedSet.neg hXeq
        rw [neg_signedEdgeSetOf, neg_signedEdgeSetOf] at h
        exact edgeSetOf_injective c4EdgeOrder h
      exact ⟨hp, hn⟩
    · rintro ⟨hp, hn⟩
      refine ⟨edgeSetOf c4EdgeOrder {0}, (c4_forbiddenComponents_iff {0}).mpr rfl, ?_⟩
      rw [c4_signedMinCut_zero]
      have hX : X = { pos := {0}, neg := {1, 2}, disjoint_pos_neg := by decide } :=
        SignedSet.ext hp hn
      rw [hX]
  have hSupCard : (zddForbiddenSuperset c4EdgeOrder c4Weight 3).family.ncard = 8 := by
    have heq : (zddForbiddenSuperset c4EdgeOrder c4Weight 3).family =
        ↑(Finset.univ.filter fun A : Finset (Fin 4) ↦
          ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) ∨
          ((0 : Fin 4) ∉ A ∧ (2 : Fin 4) ∉ A) ∨
          ((0 : Fin 4) ∉ A ∧ (1 : Fin 4) ∉ A)) := by
      ext A; simp [c4_forbiddenSuperset_iff]
    rw [heq, Set.ncard_coe_finset]
    decide
  have hB : ∀ A : Finset (Fin 4),
      A ∈ (lowerBoundPartitionZDD c4EdgeOrder c4Weight 3 c4InputZDD).family ↔
        A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
    intro A
    rw [lowerBoundPartitionZDD, zddDiff_mem_family_iff, zddULift_mem_family_iff,
      zddULift_mem_family_iff, c4InputZDD_mem_family_iff, c4_forbiddenSuperset_iff]
    have hdec : ∀ B : Finset (Fin 4),
        (B.card = 2 ∧ ¬ (((0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∉ B ∧ (2 : Fin 4) ∉ B) ∨
          ((0 : Fin 4) ∉ B ∧ (2 : Fin 4) ∉ B) ∨
          ((0 : Fin 4) ∉ B ∧ (1 : Fin 4) ∉ B))) ↔
        (B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2}) := by decide
    exact hdec A
  exact ⟨hpos, hAcard, hS, hSpm, hSupCard, hB⟩

end AppendixA

end Papers.arxiv_1804_02160

end
