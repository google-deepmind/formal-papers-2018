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

public import Papers.arxiv_1804_02160.ForbiddenZDD

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Cutset TDD Construction and Lemma 2 (`arXiv:1804.02160`, Section 3.3 & Appendix B)

This module formalizes the frontier-based TDD construction for the family of all signed subgraphs
satisfying Observation 2 (`SatisfiesObs2 G`), corresponding to Algorithms 1 and 2
(`main.tex:800-878`) and Lemma 2 (`main.tex:360-373`):

- `CutsetState V`: per-node frontier arrays `colors : V → Finset EdgeSign` and
  `reserved : V → Bool`.
- `cutsetReserve`: exact formalization of Algorithm 2 (`Reserve(n', X)`, `main.tex:860-878`).
- `makeNewNodeRepaired`: order-independent sharp repair of Algorithm 1 (`MakeNewNode`,
  `main.tex:800-858`) that runs leaving-vertex reservations on `N(E^{\le i}, x) ∩ (F_{i-1} ∪ e_i)`
  before checking and clearing leaving vertices. (Counterexamples to the literal pseudocode in
  `main.tex:800-858` and the frontier-indexing typo in `main.tex:218` are proved in
  `CutsetCounterexamples.lean`.)
- `cutsetTDD`: the resulting TDD `fbsBuildTDD cutsetInitState (makeNewNodeRepaired edgeOrder) true`.
- `cutsetTDD_mem_family_iff`: exact soundness and completeness
  `X ∈ (cutsetTDD edgeOrder).family ↔ SatisfiesObs2 G (signedEdgeSetOf edgeOrder X)`.
- `cutsetTDD_width_le` (Lemma 2, `main.tex:360-373`):
  `(cutsetTDD edgeOrder).width ≤ 6 ^ maxFrontierWidth edgeOrder`.
- Leveledness lemmas `cutsetTDD_root_label` and `cutsetTDD_child_label` for subsetting.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

/-! ### Cutset State, Neighbors, and Algorithm 2 (`Reserve`) -/

/-- Node configuration for frontier-based cutset TDD construction (`Sec. 3.3`,
`main.tex:345-357`): for each vertex `v`, `colors v` records the set of incident edge signs and
`reserved v` records whether a positive edge must still be incident to `v`. -/
@[ext]
structure CutsetState (V : Type*) where
  /-- Incident edge signs recorded at each vertex. -/
  colors : V → Finset EdgeSign
  /-- Reservation flag indicating that a positive edge must still be incident to the vertex. -/
  reserved : V → Bool

/-- Decidable equality on `CutsetState V` when `V` is finite. -/
instance instDecidableEqCutsetState {V : Type*} [Fintype V] :
    DecidableEq (CutsetState V) := fun a b ↦
  if h : a.colors = b.colors ∧ a.reserved = b.reserved then
    isTrue (CutsetState.ext h.1 h.2)
  else
    isFalse (fun heq ↦ h (by subst heq; exact ⟨rfl, rfl⟩))

/-- Finite enumeration of `CutsetState V` on a finite vertex type `V`. -/
instance instFintypeCutsetState {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype (CutsetState V) :=
  Fintype.ofEquiv ((V → Finset EdgeSign) × (V → Bool))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun s ↦ (s.colors, s.reserved)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Initial empty cutset configuration before processing edge `0`. -/
def cutsetInitState {V : Type*} : CutsetState V where
  colors := fun _ ↦ ∅
  reserved := fun _ ↦ false

@[simp]
theorem cutsetInitState_colors {V : Type*} (v : V) :
    (cutsetInitState (V := V)).colors v = ∅ := by rfl

@[simp]
theorem cutsetInitState_reserved {V : Type*} (v : V) :
    (cutsetInitState (V := V)).reserved v = false := by rfl

section CutsetReserve

variable {V : Type*} [DecidableEq V]

/-- Algorithm 2 (`Reserve(n', X)`, `main.tex:860-878`): rejects (`none`) if any `x ∈ X` already
has a zero edge incident to it; otherwise marks `reserved[x] = true` for every `x ∈ X` lacking an
incident positive edge. -/
def cutsetReserve (st : CutsetState V) (X : Finset V) : Option (CutsetState V) :=
  if ∃ x ∈ X, EdgeSign.zero ∈ st.colors x then
    none
  else
    some
      { colors := st.colors
        reserved := fun v ↦
          if v ∈ X ∧ EdgeSign.pos ∉ st.colors v then true else st.reserved v }

theorem cutsetReserve_eq_none_iff {st : CutsetState V} {X : Finset V} :
    cutsetReserve st X = none ↔ ∃ x ∈ X, EdgeSign.zero ∈ st.colors x := by
  unfold cutsetReserve
  split_ifs with h
  · simp [h]
  · simp [h]

theorem cutsetReserve_eq_some_iff {st st' : CutsetState V} {X : Finset V} :
    cutsetReserve st X = some st' ↔
      (∀ x ∈ X, EdgeSign.zero ∉ st.colors x) ∧
      st'.colors = st.colors ∧
      st'.reserved = fun v ↦
        if v ∈ X ∧ EdgeSign.pos ∉ st.colors v then true else st.reserved v := by
  unfold cutsetReserve
  split_ifs with h
  · simp only [false_iff, not_and]
    intro hall
    rcases h with ⟨x, hx, hz⟩
    exact absurd hz (hall x hx)
  · push Not at h
    simp only [Option.some.injEq]
    constructor
    · intro heq
      subst heq
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨_, hc, hr⟩
      exact CutsetState.ext hc.symm hr.symm

end CutsetReserve

section CutsetDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors `N(S, x)` of `x` in the subgraph spanned by edge set `S`. -/
def edgeNeighbors (S : Finset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter fun w ↦ w ≠ x ∧ s(x, w) ∈ S

@[simp]
theorem mem_edgeNeighbors {S : Finset (Sym2 V)} {x w : V} :
    w ∈ edgeNeighbors S x ↔ w ≠ x ∧ s(x, w) ∈ S := by
  simp [edgeNeighbors]

/-! ### Repaired Algorithm 1 (`MakeNewNode`) and `cutsetTDD` -/

variable {G : SimpleGraph V} {m : ℕ}

/-- Repaired `MakeNewNode` transition (`Sec. 3.3`, Algorithms 1–2, `main.tex:800-878`).

Compared with the literal pseudocode in `main.tex:800-858`, this order-independent transition:
1. Executes all Phase-1 checks and reservations symmetrically on the endpoints `edgeVerts e_i`,
   reserving `N(E^{<i}, x) ∩ F_i` when `s = 0` and `colors[x] = {-}`, and reserving the other
   endpoint of `e_i` when `s = -` and `0 ∈ colors[x]`.
2. Executes leaving-vertex reservations on `N(E^{\le i}, x) ∩ (F_i ∪ edgeVerts e_i)` for every
   `x ∈ edgeVerts e_i \ F_{i+1}` with `colors[x] = {-}` *before* checking reservations and clearing
   leaving vertices.
3. Checks `reserved[x] = true ∧ + ∉ colors[x]` on all `x ∈ edgeVerts e_i \ F_{i+1}`, then clears
   `colors[x]` and `reserved[x]`. -/
def makeNewNodeRepaired (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (st : CutsetState V) (s : EdgeSign) : Option (CutsetState V) :=
  let E_i := edgeVerts (edgeAt edgeOrder i)
  let F_prev := frontier edgeOrder i.1
  let F_next := frontier edgeOrder (i.1 + 1)
  if ∃ x ∈ E_i,
      (EdgeSign.zero ∈ st.colors x ∧ s = .pos) ∨
      (EdgeSign.pos ∈ st.colors x ∧ s = .zero) ∨
      (st.reserved x = true ∧ s = .zero) then
    none
  else
    let R₁ : Finset V :=
      match s with
      | .zero =>
        Finset.univ.filter fun w ↦
          w ∈ F_prev ∧
            ∃ x ∈ E_i, st.colors x = {.neg} ∧
              w ∈ edgeNeighbors (edgesBefore edgeOrder i.1) x
      | .neg =>
        Finset.univ.filter fun y ↦
          y ∈ E_i ∧ ∃ x ∈ E_i, x ≠ y ∧ EdgeSign.zero ∈ st.colors x
      | .pos => ∅
    (cutsetReserve st R₁).bind fun st₁ ↦
      let st₂ : CutsetState V :=
        { colors := fun w ↦ if w ∈ E_i then insert s (st₁.colors w) else st₁.colors w
          reserved := fun w ↦ if w ∈ E_i ∧ s = .pos then false else st₁.reserved w }
      let R₂ : Finset V :=
        Finset.univ.filter fun w ↦
          w ∈ F_prev ∪ E_i ∧
            ∃ x ∈ E_i, x ∉ F_next ∧ st₂.colors x = {.neg} ∧
              w ∈ edgeNeighbors (edgesBefore edgeOrder (i.1 + 1)) x
      (cutsetReserve st₂ R₂).bind fun st₃ ↦
        if ∃ x ∈ E_i, x ∉ F_next ∧ st₃.reserved x = true ∧ EdgeSign.pos ∉ st₃.colors x then
          none
        else
          some
            { colors := fun w ↦ if w ∈ E_i ∧ w ∉ F_next then ∅ else st₃.colors w
              reserved := fun w ↦ if w ∈ E_i ∧ w ∉ F_next then false else st₃.reserved w }

/-- The frontier-based TDD representing all signed subgraphs of `G` satisfying Observation 2
(`Sec. 3.3`, `main.tex:342-373`). -/
def cutsetTDD (edgeOrder : Fin m ≃ G.edgeSet) : TDD m :=
  fbsBuildTDD (cutsetInitState (V := V)) (makeNewNodeRepaired edgeOrder) true

/-! ### Prefix Invariant and Soundness/Completeness Proof -/

omit [Fintype V] [DecidableEq V] in
private theorem sym2_eq_of_mem_of_ne {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : s(u, v) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

omit [Fintype V] [DecidableEq V] in
private theorem exists_other_endpoint {e : Sym2 V} (hnd : ¬ e.IsDiag) {u : V} (hu : u ∈ e) :
    ∃ v ∈ e, v ≠ u ∧ s(u, v) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mk_isDiag_iff] at hnd
    rw [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨b, Sym2.mem_mk_right u b, Ne.symm hnd, rfl⟩
    · exact ⟨a, Sym2.mem_mk_left a u, hnd, Sym2.eq_swap⟩

omit [Fintype V] [DecidableEq V] in
private theorem edgeAt_not_isDiag (edgeOrder : Fin m ≃ G.edgeSet) (j : Fin m) :
    ¬ (edgeAt edgeOrder j).IsDiag :=
  G.not_isDiag_of_mem_edgeSet (edgeAt_mem_edgeSet edgeOrder j)

private theorem frontier_mem_iff_of_not_mem_edge (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    {w : V} (hw : w ∉ edgeAt edgeOrder i) :
    w ∈ frontier edgeOrder (i.1 + 1) ↔ w ∈ frontier edgeOrder i.1 := by
  simp only [mem_frontier_iff]
  constructor
  · rintro ⟨⟨j, hj, hwj⟩, ⟨k, hk, hwk⟩⟩
    refine ⟨⟨j, ?_, hwj⟩, ⟨k, by omega, hwk⟩⟩
    have hne : j.1 ≠ i.1 := fun heq ↦ hw ((Fin.ext heq : j = i) ▸ hwj)
    omega
  · rintro ⟨⟨j, hj, hwj⟩, ⟨k, hk, hwk⟩⟩
    refine ⟨⟨j, by omega, hwj⟩, ⟨k, ?_, hwk⟩⟩
    have hne : k.1 ≠ i.1 := fun heq ↦ hw ((Fin.ext heq : k = i) ▸ hwk)
    omega

private theorem frontier_union_edgeVerts_eq (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m) :
    frontier edgeOrder i.1 ∪ edgeVerts (edgeAt edgeOrder i) =
      frontier edgeOrder (i.1 + 1) ∪ edgeVerts (edgeAt edgeOrder i) := by
  ext w
  simp only [Finset.mem_union, mem_edgeVerts]
  by_cases hw : w ∈ edgeAt edgeOrder i
  · simp [hw]
  · simp [hw, frontier_mem_iff_of_not_mem_edge edgeOrder i hw]

/-- The set of signs of processed edges (`j < k`) incident to vertex `v`. -/
private def incColors (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ)
    (X : SignedSet (Fin m)) (v : V) : Finset EdgeSign :=
  Finset.univ.filter fun s ↦ ∃ j : Fin m, j.1 < k ∧ v ∈ edgeAt edgeOrder j ∧ X.signOf j = s

omit [Fintype V] in
private theorem mem_incColors {edgeOrder : Fin m ≃ G.edgeSet} {k : ℕ}
    {X : SignedSet (Fin m)} {v : V} {s : EdgeSign} :
    s ∈ incColors edgeOrder k X v ↔
      ∃ j : Fin m, j.1 < k ∧ v ∈ edgeAt edgeOrder j ∧ X.signOf j = s := by
  simp [incColors]

omit [Fintype V] in
private theorem incColors_zero (edgeOrder : Fin m ≃ G.edgeSet) (X : SignedSet (Fin m)) (v : V) :
    incColors edgeOrder 0 X v = ∅ := by
  ext s; simp [mem_incColors]

omit [Fintype V] in
private theorem incColors_succ (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) (v : V) :
    incColors edgeOrder (i.1 + 1) X v =
      if v ∈ edgeAt edgeOrder i then
        insert (X.signOf i) (incColors edgeOrder i.1 X v)
      else
        incColors edgeOrder i.1 X v := by
  ext s
  split_ifs with hv
  · simp only [mem_incColors, Finset.mem_insert]
    constructor
    · rintro ⟨j, hj, hvj, hsg⟩
      by_cases hji : j.1 = i.1
      · left; exact ((Fin.ext hji : j = i) ▸ hsg).symm
      · right; exact ⟨j, by omega, hvj, hsg⟩
    · rintro (rfl | ⟨j, hj, hvj, hsg⟩)
      · exact ⟨i, Nat.lt_succ_self i.1, hv, rfl⟩
      · exact ⟨j, by omega, hvj, hsg⟩
  · simp only [mem_incColors]
    constructor
    · rintro ⟨j, hj, hvj, hsg⟩
      have hne : j.1 ≠ i.1 := fun heq ↦ hv ((Fin.ext heq : j = i) ▸ hvj)
      exact ⟨j, by omega, hvj, hsg⟩
    · rintro ⟨j, hj, hvj, hsg⟩
      exact ⟨j, by omega, hvj, hsg⟩

omit [Fintype V] in
private theorem mem_incColors_succ_iff_of_mem {edgeOrder : Fin m ≃ G.edgeSet} {i : Fin m}
    {X : SignedSet (Fin m)} {v : V} {sg : EdgeSign} (hv : v ∈ edgeAt edgeOrder i) :
    sg ∈ incColors edgeOrder (i.1 + 1) X v ↔
      sg = X.signOf i ∨ sg ∈ incColors edgeOrder i.1 X v := by
  rw [incColors_succ]; simp only [hv, ↓reduceIte, Finset.mem_insert]

omit [Fintype V] in
private theorem mem_incColors_succ_iff_of_not_mem {edgeOrder : Fin m ≃ G.edgeSet} {i : Fin m}
    {X : SignedSet (Fin m)} {v : V} {sg : EdgeSign} (hv : v ∉ edgeAt edgeOrder i) :
    sg ∈ incColors edgeOrder (i.1 + 1) X v ↔ sg ∈ incColors edgeOrder i.1 X v := by
  rw [incColors_succ]; simp only [hv, ↓reduceIte]

private theorem incColors_eq_empty_of_not_frontier (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) {v : V} (hv : v ∈ edgeAt edgeOrder i)
    (hnf : v ∉ frontier edgeOrder i.1) :
    incColors edgeOrder i.1 X v = ∅ := by
  ext s
  simp only [mem_incColors, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j hj hvj _
  exact hnf ((mem_frontier_iff edgeOrder).mpr ⟨⟨j, hj, hvj⟩, ⟨i, le_rfl, hv⟩⟩)

/-- A vertex `v` can no longer receive an incident positive edge after step `k` (without violating
Observation 2 Condition 1) iff it has no positive edge in `< k` and either is not in `F_k` or
already has an incident zero edge in `< k`. -/
private def CannotGetPos (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ)
    (X : SignedSet (Fin m)) (v : V) : Prop :=
  EdgeSign.pos ∉ incColors edgeOrder k X v ∧
    (v ∉ frontier edgeOrder k ∨ EdgeSign.zero ∈ incColors edgeOrder k X v)

/-- Prefix validity of `X` after processing the first `k` edges (`j < k`). -/
private def PrefixObs2Valid (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ)
    (X : SignedSet (Fin m)) : Prop :=
  (∀ v : V, ¬ (EdgeSign.zero ∈ incColors edgeOrder k X v ∧
               EdgeSign.pos ∈ incColors edgeOrder k X v)) ∧
  (∀ j : Fin m, j.1 < k → X.signOf j = .neg →
    ¬ ∀ v ∈ edgeAt edgeOrder j, CannotGetPos edgeOrder k X v)

private theorem prefixObs2Valid_zero (edgeOrder : Fin m ≃ G.edgeSet) (X : SignedSet (Fin m)) :
    PrefixObs2Valid edgeOrder 0 X := by
  constructor
  · intro v h; simp [incColors_zero] at h
  · intro j hj; omega

/-- Exact canonical frontier state determined by the first `k` edge signs of `X`. -/
private noncomputable def expectedCutsetState (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ)
    (X : SignedSet (Fin m)) : CutsetState V where
  colors v := if v ∈ frontier edgeOrder k then incColors edgeOrder k X v else ∅
  reserved v :=
    @decide
      (v ∈ frontier edgeOrder k ∧
        EdgeSign.pos ∉ incColors edgeOrder k X v ∧
        ∃ j : Fin m, j.1 < k ∧ X.signOf j = .neg ∧ v ∈ edgeAt edgeOrder j ∧
          ∃ u ∈ edgeAt edgeOrder j, u ≠ v ∧ CannotGetPos edgeOrder k X u)
      (Classical.propDecidable _)

private theorem expectedCutsetState_colors_of_mem (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    (X : SignedSet (Fin m)) {v : V} (hv : v ∈ frontier edgeOrder k) :
    (expectedCutsetState edgeOrder k X).colors v = incColors edgeOrder k X v := by
  simp [expectedCutsetState, hv]

private theorem expectedCutsetState_colors_of_not_mem (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    (X : SignedSet (Fin m)) {v : V} (hv : v ∉ frontier edgeOrder k) :
    (expectedCutsetState edgeOrder k X).colors v = ∅ := by
  simp [expectedCutsetState, hv]

private theorem expectedCutsetState_reserved_eq_true (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    (X : SignedSet (Fin m)) {v : V} :
    (expectedCutsetState edgeOrder k X).reserved v = true ↔
      v ∈ frontier edgeOrder k ∧
      EdgeSign.pos ∉ incColors edgeOrder k X v ∧
      ∃ j : Fin m, j.1 < k ∧ X.signOf j = .neg ∧ v ∈ edgeAt edgeOrder j ∧
        ∃ u ∈ edgeAt edgeOrder j, u ≠ v ∧ CannotGetPos edgeOrder k X u := by
  simp [expectedCutsetState]

private theorem expectedCutsetState_reserved_of_not_mem (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    (X : SignedSet (Fin m)) {v : V} (hv : v ∉ frontier edgeOrder k) :
    (expectedCutsetState edgeOrder k X).reserved v = false := by
  simp [expectedCutsetState, hv]

private theorem expectedCutsetState_zero (edgeOrder : Fin m ≃ G.edgeSet)
    (X : SignedSet (Fin m)) :
    expectedCutsetState edgeOrder 0 X = cutsetInitState := by
  apply CutsetState.ext <;> funext v <;> simp [expectedCutsetState]

private theorem expectedCutsetState_colors_of_mem_edge (edgeOrder : Fin m ≃ G.edgeSet)
    (i : Fin m) (X : SignedSet (Fin m)) {v : V} (hv : v ∈ edgeAt edgeOrder i) :
    (expectedCutsetState edgeOrder i.1 X).colors v = incColors edgeOrder i.1 X v := by
  by_cases hf : v ∈ frontier edgeOrder i.1
  · exact expectedCutsetState_colors_of_mem edgeOrder X hf
  · rw [expectedCutsetState_colors_of_not_mem edgeOrder X hf]
    exact (incColors_eq_empty_of_not_frontier edgeOrder i X hv hf).symm

private theorem cannotGetPos_iff_of_not_mem_edge (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) {w : V} (hw : w ∉ edgeAt edgeOrder i) :
    CannotGetPos edgeOrder (i.1 + 1) X w ↔ CannotGetPos edgeOrder i.1 X w := by
  unfold CannotGetPos
  rw [mem_incColors_succ_iff_of_not_mem hw, mem_incColors_succ_iff_of_not_mem hw,
    frontier_mem_iff_of_not_mem_edge edgeOrder i hw]

private theorem cannotGetPos_mono_of_mem_before (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) (hvalid : PrefixObs2Valid edgeOrder (i.1 + 1) X)
    {u : V} (hu_bef : ∃ j : Fin m, j.1 < i.1 ∧ u ∈ edgeAt edgeOrder j)
    (hcgp : CannotGetPos edgeOrder i.1 X u) :
    CannotGetPos edgeOrder (i.1 + 1) X u := by
  by_cases hu : u ∈ edgeAt edgeOrder i
  · have huf : u ∈ frontier edgeOrder i.1 :=
      (mem_frontier_iff edgeOrder).mpr ⟨hu_bef, ⟨i, le_rfl, hu⟩⟩
    have hz : EdgeSign.zero ∈ incColors edgeOrder i.1 X u :=
      hcgp.2.resolve_left (not_not.mpr huf)
    have hz' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X u :=
      (mem_incColors_succ_iff_of_mem hu).mpr (Or.inr hz)
    exact ⟨fun hp ↦ hvalid.1 u ⟨hz', hp⟩, Or.inr hz'⟩
  · exact (cannotGetPos_iff_of_not_mem_edge edgeOrder i X hu).mpr hcgp

omit [Fintype V] [DecidableEq V] in
private theorem other_not_mem_edge_of_lt (edgeOrder : Fin m ≃ G.edgeSet) {i j : Fin m}
    (hji : j.1 < i.1) {x u : V} (hx_i : x ∈ edgeAt edgeOrder i)
    (hx_j : x ∈ edgeAt edgeOrder j) (hu_j : u ∈ edgeAt edgeOrder j) (hux : u ≠ x) :
    u ∉ edgeAt edgeOrder i := by
  intro hu_i
  have heq : edgeAt edgeOrder j = edgeAt edgeOrder i := by
    rw [← sym2_eq_of_mem_of_ne hu_j hx_j hux, sym2_eq_of_mem_of_ne hu_i hx_i hux]
  have hji_eq : j = i := edgeAt_injective edgeOrder heq
  omega

private theorem edgeNeighbors_before_iff (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ} {x w : V} :
    w ∈ edgeNeighbors (edgesBefore edgeOrder k) x ↔
      ∃ j : Fin m, j.1 < k ∧ w ≠ x ∧ edgeAt edgeOrder j = s(x, w) := by
  rw [mem_edgeNeighbors, mem_edgesBefore_iff]
  constructor
  · rintro ⟨hne, j, hj, heq⟩; exact ⟨j, hj, hne, heq⟩
  · rintro ⟨j, hj, hne, heq⟩; exact ⟨hne, j, hj, heq⟩

omit [Fintype V] in
private theorem signOf_eq_neg_of_incColors_eq_singleton (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {X : SignedSet (Fin m)} {x : V}
    (hc : incColors edgeOrder k X x = {.neg}) {j : Fin m} (hj : j.1 < k)
    (hx : x ∈ edgeAt edgeOrder j) : X.signOf j = .neg := by
  have hmem : X.signOf j ∈ incColors edgeOrder k X x := mem_incColors.mpr ⟨j, hj, hx, rfl⟩
  rw [hc, Finset.mem_singleton] at hmem
  exact hmem

private theorem cond2_viol_of_endpoints (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X : SignedSet (Fin m)} {j : Fin m} (hj : j.1 < k) (hneg : X.signOf j = .neg)
    {a b : V} (heq : edgeAt edgeOrder j = s(a, b))
    (ha : CannotGetPos edgeOrder k X a) (hb : CannotGetPos edgeOrder k X b)
    (hvalid : PrefixObs2Valid edgeOrder k X) : False := by
  apply hvalid.2 j hj hneg
  intro v hv
  rw [heq, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

/-- Single-step soundness/exactness when the next prefix is valid (`PrefixObs2Valid (i+1) X`). -/
private theorem makeNewNodeRepaired_step_some (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) (hvalid : PrefixObs2Valid edgeOrder i.1 X)
    (hval' : PrefixObs2Valid edgeOrder (i.1 + 1) X) :
    makeNewNodeRepaired edgeOrder i (expectedCutsetState edgeOrder i.1 X) (X.signOf i) =
      some (expectedCutsetState edgeOrder (i.1 + 1) X) := by
  set st := expectedCutsetState edgeOrder i.1 X
  set E_i := edgeVerts (edgeAt edgeOrder i)
  have hcol_Ei : ∀ x ∈ E_i, st.colors x = incColors edgeOrder i.1 X x := fun x hx ↦
    expectedCutsetState_colors_of_mem_edge edgeOrder i X (mem_edgeVerts.mp hx)
  set R₁ : Finset V :=
    match X.signOf i with
    | .zero =>
      Finset.univ.filter fun w ↦
        w ∈ frontier edgeOrder i.1 ∧
          ∃ x ∈ E_i, st.colors x = {.neg} ∧
            w ∈ edgeNeighbors (edgesBefore edgeOrder i.1) x
    | .neg =>
      Finset.univ.filter fun y ↦
        y ∈ E_i ∧ ∃ x ∈ E_i, x ≠ y ∧ EdgeSign.zero ∈ st.colors x
    | .pos => ∅
  have hR₁_sub : ∀ w ∈ R₁, w ∈ frontier edgeOrder i.1 ∪ E_i := by
    intro w hw
    cases hs : X.signOf i <;> simp only [R₁, hs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty] at hw
    · exact Finset.mem_union_left E_i hw.1
    · exact Finset.mem_union_right _ hw.1
  have hcond1 : ¬ ∃ x ∈ E_i,
      (EdgeSign.zero ∈ st.colors x ∧ X.signOf i = .pos) ∨
      (EdgeSign.pos ∈ st.colors x ∧ X.signOf i = .zero) ∨
      (st.reserved x = true ∧ X.signOf i = .zero) := by
    rintro ⟨x, hxE, (⟨hz, hs⟩ | ⟨hp, hs⟩ | ⟨hr, hs⟩)⟩
    · have hxi := mem_edgeVerts.mp hxE
      exact hval'.1 x ⟨(mem_incColors_succ_iff_of_mem hxi).mpr (Or.inr (hcol_Ei x hxE ▸ hz)),
        (mem_incColors_succ_iff_of_mem hxi).mpr (Or.inl hs.symm)⟩
    · have hxi := mem_edgeVerts.mp hxE
      exact hval'.1 x ⟨(mem_incColors_succ_iff_of_mem hxi).mpr (Or.inl hs.symm),
        (mem_incColors_succ_iff_of_mem hxi).mpr (Or.inr (hcol_Ei x hxE ▸ hp))⟩
    · rcases (expectedCutsetState_reserved_eq_true edgeOrder X).mp hr with
        ⟨_, _, j, hj, hneg, hxj, u, huj, hux, hcgpu⟩
      have hxi := mem_edgeVerts.mp hxE
      have hu_ni := other_not_mem_edge_of_lt edgeOrder hj hxi hxj huj hux
      have hcgpu' := (cannotGetPos_iff_of_not_mem_edge edgeOrder i X hu_ni).mpr hcgpu
      have hz' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X x :=
        (mem_incColors_succ_iff_of_mem hxi).mpr (Or.inl hs.symm)
      exact cond2_viol_of_endpoints edgeOrder (by omega) hneg
        (sym2_eq_of_mem_of_ne huj hxj hux).symm hcgpu'
        ⟨fun hp ↦ hval'.1 x ⟨hz', hp⟩, Or.inr hz'⟩ hval'
  have hR₁_no_zero : ∀ w ∈ R₁, EdgeSign.zero ∉ st.colors w := by
    intro w hw hzw
    cases hs : X.signOf i
    · simp only [R₁, hs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hwF, x, hxE, hcolx, hwn⟩
      rcases (edgeNeighbors_before_iff edgeOrder).mp hwn with ⟨j, hj, hwx, hej⟩
      have hcolx' : incColors edgeOrder i.1 X x = {.neg} := (hcol_Ei x hxE).symm.trans hcolx
      have hneg := signOf_eq_neg_of_incColors_eq_singleton edgeOrder hcolx' hj
        (hej ▸ Sym2.mem_mk_left x w)
      have hzw_inc : EdgeSign.zero ∈ incColors edgeOrder i.1 X w :=
        (expectedCutsetState_colors_of_mem edgeOrder X hwF) ▸ hzw
      have hw_ni := other_not_mem_edge_of_lt edgeOrder hj (mem_edgeVerts.mp hxE)
        (hej ▸ Sym2.mem_mk_left x w) (hej ▸ Sym2.mem_mk_right x w) hwx
      have hcgpw' := (cannotGetPos_iff_of_not_mem_edge edgeOrder i X hw_ni).mpr
        ⟨fun hp ↦ hvalid.1 w ⟨hzw_inc, hp⟩, Or.inr hzw_inc⟩
      have hzx' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X x :=
        (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hxE)).mpr (Or.inl hs.symm)
      exact cond2_viol_of_endpoints edgeOrder (by omega) hneg hej
        ⟨fun hp ↦ hval'.1 x ⟨hzx', hp⟩, Or.inr hzx'⟩ hcgpw' hval'
    · simp [R₁, hs] at hw
    · simp only [R₁, hs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hwE, x, hxE, hxw, hzx⟩
      have hzx' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X x :=
        (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hxE)).mpr (Or.inr (hcol_Ei x hxE ▸ hzx))
      have hzw' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X w :=
        (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hwE)).mpr (Or.inr (hcol_Ei w hwE ▸ hzw))
      exact cond2_viol_of_endpoints edgeOrder (Nat.lt_succ_self i.1) hs
        (sym2_eq_of_mem_of_ne (mem_edgeVerts.mp hxE) (mem_edgeVerts.mp hwE) hxw).symm
        ⟨fun hp ↦ hval'.1 x ⟨hzx', hp⟩, Or.inr hzx'⟩
        ⟨fun hp ↦ hval'.1 w ⟨hzw', hp⟩, Or.inr hzw'⟩ hval'
  set st₁ : CutsetState V :=
    { colors := st.colors
      reserved := fun v ↦
        if v ∈ R₁ ∧ EdgeSign.pos ∉ st.colors v then true else st.reserved v }
  have hres₁ : cutsetReserve st R₁ = some st₁ :=
    cutsetReserve_eq_some_iff.mpr ⟨hR₁_no_zero, rfl, rfl⟩
  set st₂ : CutsetState V :=
    { colors := fun w ↦ if w ∈ E_i then insert (X.signOf i) (st₁.colors w) else st₁.colors w
      reserved := fun w ↦ if w ∈ E_i ∧ X.signOf i = .pos then false else st₁.reserved w }
  have hst₂_colors_eq : ∀ w ∈ frontier edgeOrder i.1 ∪ E_i,
      st₂.colors w = incColors edgeOrder (i.1 + 1) X w := by
    intro w hw
    by_cases hwE : w ∈ E_i
    · simp only [st₂, st₁, hwE, ↓reduceIte, hcol_Ei w hwE]
      rw [incColors_succ]; simp only [mem_edgeVerts.mp hwE, ↓reduceIte]
    · have hwF : w ∈ frontier edgeOrder i.1 := (Finset.mem_union.mp hw).resolve_right hwE
      simp only [st₂, st₁, st, hwE, ↓reduceIte, expectedCutsetState_colors_of_mem edgeOrder X hwF]
      rw [incColors_succ]; simp only [show w ∉ edgeAt edgeOrder i from
        fun h ↦ hwE (mem_edgeVerts.mpr h), ↓reduceIte]
  set R₂ : Finset V :=
    Finset.univ.filter fun w ↦
      w ∈ frontier edgeOrder i.1 ∪ E_i ∧
        ∃ x ∈ E_i, x ∉ frontier edgeOrder (i.1 + 1) ∧ st₂.colors x = {.neg} ∧
          w ∈ edgeNeighbors (edgesBefore edgeOrder (i.1 + 1)) x
  have hR₂_no_zero : ∀ w ∈ R₂, EdgeSign.zero ∉ st₂.colors w := by
    intro w hw hzw
    simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hwFE, x, hxE, hx_nf, hcolx, hwn⟩
    rcases (edgeNeighbors_before_iff edgeOrder).mp hwn with ⟨j, hj, hwx, hej⟩
    have hcolx' : incColors edgeOrder (i.1 + 1) X x = {.neg} :=
      (hst₂_colors_eq x (Finset.mem_union_right _ hxE)).symm.trans hcolx
    have hneg := signOf_eq_neg_of_incColors_eq_singleton edgeOrder hcolx' hj
      (hej ▸ Sym2.mem_mk_left x w)
    have hzw' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X w :=
      hst₂_colors_eq w hwFE ▸ hzw
    exact cond2_viol_of_endpoints edgeOrder hj hneg hej
      ⟨by simp [hcolx'], Or.inl hx_nf⟩ ⟨fun hp ↦ hval'.1 w ⟨hzw', hp⟩, Or.inr hzw'⟩ hval'
  set st₃ : CutsetState V :=
    { colors := st₂.colors
      reserved := fun v ↦
        if v ∈ R₂ ∧ EdgeSign.pos ∉ st₂.colors v then true else st₂.reserved v }
  have hres₂ : cutsetReserve st₂ R₂ = some st₃ :=
    cutsetReserve_eq_some_iff.mpr ⟨hR₂_no_zero, rfl, rfl⟩
  have hst₃_res_implies : ∀ w ∈ frontier edgeOrder i.1 ∪ E_i, st₃.reserved w = true →
      EdgeSign.pos ∉ incColors edgeOrder (i.1 + 1) X w ∧
      ∃ j : Fin m, j.1 < i.1 + 1 ∧ X.signOf j = .neg ∧ w ∈ edgeAt edgeOrder j ∧
        ∃ u ∈ edgeAt edgeOrder j, u ≠ w ∧ CannotGetPos edgeOrder (i.1 + 1) X u := by
    intro w hwFE hres
    have hcolw := hst₂_colors_eq w hwFE
    by_cases hR₂w : w ∈ R₂ ∧ EdgeSign.pos ∉ st₂.colors w
    · have hnpw : EdgeSign.pos ∉ incColors edgeOrder (i.1 + 1) X w := hcolw ▸ hR₂w.2
      have hwR₂ := hR₂w.1
      simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and] at hwR₂
      rcases hwR₂.2 with ⟨x, hxE, hx_nf, hcolx, hwn⟩
      rcases (edgeNeighbors_before_iff edgeOrder).mp hwn with ⟨j, hj, hwx, hej⟩
      have hcolx' : incColors edgeOrder (i.1 + 1) X x = {.neg} :=
        (hst₂_colors_eq x (Finset.mem_union_right _ hxE)).symm.trans hcolx
      have hneg := signOf_eq_neg_of_incColors_eq_singleton edgeOrder hcolx' hj
        (hej ▸ Sym2.mem_mk_left x w)
      exact ⟨hnpw, j, hj, hneg, hej ▸ Sym2.mem_mk_right x w,
        x, hej ▸ Sym2.mem_mk_left x w, hwx.symm, ⟨by simp [hcolx'], Or.inl hx_nf⟩⟩
    · simp only [st₃, hR₂w, ↓reduceIte] at hres
      have hnot_pos_Ei : ¬ (w ∈ E_i ∧ X.signOf i = .pos) := fun h ↦ by simp [st₂, h] at hres
      simp only [st₂, hnot_pos_Ei, ↓reduceIte] at hres
      by_cases hR₁w : w ∈ R₁ ∧ EdgeSign.pos ∉ st.colors w
      · have hnpw : EdgeSign.pos ∉ incColors edgeOrder (i.1 + 1) X w := by
          by_cases hwE : w ∈ E_i
          · rw [mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hwE)]
            rintro (hsp | hpw)
            · exact hnot_pos_Ei ⟨hwE, hsp.symm⟩
            · exact hR₁w.2 (hcol_Ei w hwE ▸ hpw)
          · have hwF : w ∈ frontier edgeOrder i.1 := (Finset.mem_union.mp hwFE).resolve_right hwE
            rw [mem_incColors_succ_iff_of_not_mem (fun h ↦ hwE (mem_edgeVerts.mpr h))]
            exact (expectedCutsetState_colors_of_mem edgeOrder X hwF) ▸ hR₁w.2
        have hwR₁ := hR₁w.1
        cases hs : X.signOf i
        · simp only [R₁, hs, Finset.mem_filter, Finset.mem_univ, true_and] at hwR₁
          rcases hwR₁.2 with ⟨x, hxE, hcolx, hwn⟩
          rcases (edgeNeighbors_before_iff edgeOrder).mp hwn with ⟨j, hj, hwx, hej⟩
          have hcolx' : incColors edgeOrder i.1 X x = {.neg} := (hcol_Ei x hxE).symm.trans hcolx
          have hneg := signOf_eq_neg_of_incColors_eq_singleton edgeOrder hcolx' hj
            (hej ▸ Sym2.mem_mk_left x w)
          have hzx' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X x :=
            (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hxE)).mpr (Or.inl hs.symm)
          exact ⟨hnpw, j, by omega, hneg, hej ▸ Sym2.mem_mk_right x w,
            x, hej ▸ Sym2.mem_mk_left x w, hwx.symm, ⟨fun hp ↦ hval'.1 x ⟨hzx', hp⟩, Or.inr hzx'⟩⟩
        · simp [R₁, hs] at hwR₁
        · simp only [R₁, hs, Finset.mem_filter, Finset.mem_univ, true_and] at hwR₁
          rcases hwR₁ with ⟨hwE, x, hxE, hxw, hzx⟩
          have hzx' : EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X x :=
            (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hxE)).mpr
              (Or.inr (hcol_Ei x hxE ▸ hzx))
          exact ⟨hnpw, i, Nat.lt_succ_self i.1, hs, mem_edgeVerts.mp hwE,
            x, mem_edgeVerts.mp hxE, hxw, ⟨fun hp ↦ hval'.1 x ⟨hzx', hp⟩, Or.inr hzx'⟩⟩
      · simp only [st₁, hR₁w, ↓reduceIte] at hres
        rcases (expectedCutsetState_reserved_eq_true edgeOrder X).mp hres with
          ⟨_, hnpw_i, j, hj, hneg, hwj, u, huj, huw, hcgpu⟩
        have hnpw : EdgeSign.pos ∉ incColors edgeOrder (i.1 + 1) X w := by
          by_cases hwE : w ∈ E_i
          · rw [mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hwE)]
            rintro (hsp | hpw)
            · exact hnot_pos_Ei ⟨hwE, hsp.symm⟩
            · exact hnpw_i hpw
          · rw [mem_incColors_succ_iff_of_not_mem (fun h ↦ hwE (mem_edgeVerts.mpr h))]
            exact hnpw_i
        exact ⟨hnpw, j, by omega, hneg, hwj, u, huj, huw,
          cannotGetPos_mono_of_mem_before edgeOrder i X hval' ⟨j, hj, huj⟩ hcgpu⟩
  have hcond2b : ¬ ∃ x ∈ E_i, x ∉ frontier edgeOrder (i.1 + 1) ∧ st₃.reserved x = true ∧
      EdgeSign.pos ∉ st₃.colors x := by
    rintro ⟨x, hxE, hx_nf, hres, _⟩
    rcases hst₃_res_implies x (Finset.mem_union_right _ hxE) hres with
      ⟨hnpx, j, hj, hneg, hxj, u, huj, hux, hcgpu'⟩
    exact cond2_viol_of_endpoints edgeOrder hj hneg
      (sym2_eq_of_mem_of_ne huj hxj hux).symm hcgpu' ⟨hnpx, Or.inl hx_nf⟩ hval'
  have hstep_val : makeNewNodeRepaired edgeOrder i st (X.signOf i) =
      some
        { colors := fun w ↦ if w ∈ E_i ∧ w ∉ frontier edgeOrder (i.1 + 1) then ∅ else st₃.colors w
          reserved := fun w ↦
            if w ∈ E_i ∧ w ∉ frontier edgeOrder (i.1 + 1) then false else st₃.reserved w } := by
    unfold makeNewNodeRepaired
    dsimp only
    split_ifs with h
    · exact absurd h hcond1
    · change (cutsetReserve st R₁).bind _ = _
      rw [hres₁, Option.bind_some]
      change (cutsetReserve st₂ R₂).bind _ = _
      rw [hres₂, Option.bind_some]
      split_ifs with h2
      · exact absurd h2 hcond2b
      · rfl
  rw [hstep_val, Option.some.injEq]
  apply CutsetState.ext
  · funext w
    by_cases hw_next : w ∈ frontier edgeOrder (i.1 + 1)
    · have hw_nleave : ¬ (w ∈ E_i ∧ w ∉ frontier edgeOrder (i.1 + 1)) := fun h ↦ h.2 hw_next
      simp only [hw_nleave, ↓reduceIte, expectedCutsetState_colors_of_mem edgeOrder X hw_next]
      have hwFE : w ∈ frontier edgeOrder i.1 ∪ E_i := by
        rw [frontier_union_edgeVerts_eq edgeOrder i]
        exact Finset.mem_union_left E_i hw_next
      exact hst₂_colors_eq w hwFE
    · rw [expectedCutsetState_colors_of_not_mem edgeOrder X hw_next]
      by_cases hwE : w ∈ E_i
      · simp [hwE, hw_next]
      · have hw_prev : w ∉ frontier edgeOrder i.1 := fun h ↦
          hw_next ((frontier_mem_iff_of_not_mem_edge edgeOrder i
            (fun hm ↦ hwE (mem_edgeVerts.mpr hm))).mpr h)
        simp only [st₃, st₂, st₁, st, hwE, false_and, ↓reduceIte,
          expectedCutsetState_colors_of_not_mem edgeOrder X hw_prev]
  · funext w
    by_cases hw_next : w ∈ frontier edgeOrder (i.1 + 1)
    · have hw_nleave : ¬ (w ∈ E_i ∧ w ∉ frontier edgeOrder (i.1 + 1)) := fun h ↦ h.2 hw_next
      simp only [hw_nleave, ↓reduceIte]
      have hwFE : w ∈ frontier edgeOrder i.1 ∪ E_i := by
        rw [frontier_union_edgeVerts_eq edgeOrder i]
        exact Finset.mem_union_left E_i hw_next
      apply Bool.eq_iff_iff.mpr
      rw [expectedCutsetState_reserved_eq_true]
      constructor
      · intro hres; exact ⟨hw_next, hst₃_res_implies w hwFE hres⟩
      · rintro ⟨_, hnpw, j, hj, hneg, hwj, u, huj, huw, hcgpu'⟩
        have hnp_st₂ : EdgeSign.pos ∉ st₂.colors w := (hst₂_colors_eq w hwFE).symm ▸ hnpw
        have hnot_pos_Ei : ¬ (w ∈ E_i ∧ X.signOf i = .pos) := by
          rintro ⟨hwE, hs⟩
          exact hnpw ((mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hwE)).mpr (Or.inl hs.symm))
        by_cases hji : j.1 = i.1
        · have hjeq : j = i := Fin.ext hji
          subst hjeq
          have hwE : w ∈ E_i := mem_edgeVerts.mpr hwj
          have huE : u ∈ E_i := mem_edgeVerts.mpr huj
          have hnp_st : EdgeSign.pos ∉ st.colors w := fun hp ↦
            hnpw ((mem_incColors_succ_iff_of_mem hwj).mpr (Or.inr (hcol_Ei w hwE ▸ hp)))
          by_cases hzu : EdgeSign.zero ∈ incColors edgeOrder j.1 X u
          · have hwR₁ : w ∈ R₁ := by
              simp only [R₁, hneg, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hwE, u, huE, huw, (hcol_Ei u huE).symm ▸ hzu⟩
            have hst₁_w : st₁.reserved w = true := by simp [st₁, hwR₁, hnp_st]
            have hst₂_w : st₂.reserved w = true := by simp [st₂, hnot_pos_Ei, hst₁_w]
            simp only [st₃]; split_ifs <;> first | rfl | exact hst₂_w
          · have hzu' : EdgeSign.zero ∉ incColors edgeOrder (j.1 + 1) X u := by
              rw [mem_incColors_succ_iff_of_mem huj, hneg]
              rintro (h | h)
              · cases h
              · exact hzu h
            have hu_nf : u ∉ frontier edgeOrder (j.1 + 1) := hcgpu'.2.resolve_right hzu'
            have hcolu' : st₂.colors u = {.neg} := by
              rw [hst₂_colors_eq u (Finset.mem_union_right _ huE)]
              ext sg; rw [Finset.mem_singleton]
              constructor
              · intro hsg; cases sg
                · exact absurd hsg hzu'
                · exact absurd hsg hcgpu'.1
                · rfl
              · rintro rfl; exact mem_incColors.mpr ⟨j, Nat.lt_succ_self j.1, huj, hneg⟩
            have hwR₂ : w ∈ R₂ := by
              simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hwFE, u, huE, hu_nf, hcolu', (edgeNeighbors_before_iff edgeOrder).mpr
                ⟨j, Nat.lt_succ_self j.1, huw.symm, (sym2_eq_of_mem_of_ne huj hwj huw).symm⟩⟩
            simp [st₃, hwR₂, hnp_st₂]
        · have hjlt : j.1 < i.1 := by omega
          have hwF : w ∈ frontier edgeOrder i.1 := by
            have hwk := (mem_frontier_iff edgeOrder).mp hw_next
            exact (mem_frontier_iff edgeOrder).mpr
              ⟨⟨j, hjlt, hwj⟩, let ⟨k, hk, hwk'⟩ := hwk.2; ⟨k, by omega, hwk'⟩⟩
          have hnp_st : EdgeSign.pos ∉ st.colors w := by
            rw [expectedCutsetState_colors_of_mem edgeOrder X hwF]
            intro hp; apply hnpw
            by_cases hwE : w ∈ E_i
            · exact (mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hwE)).mpr (Or.inr hp)
            · exact (mem_incColors_succ_iff_of_not_mem (fun h ↦ hwE (mem_edgeVerts.mpr h))).mpr hp
          by_cases hcgpu : CannotGetPos edgeOrder i.1 X u
          · have hst_w : st.reserved w = true :=
              (expectedCutsetState_reserved_eq_true edgeOrder X).mpr
                ⟨hwF, expectedCutsetState_colors_of_mem edgeOrder X hwF ▸ hnp_st,
                  j, hjlt, hneg, hwj, u, huj, huw, hcgpu⟩
            have hst₁_w : st₁.reserved w = true := by
              simp only [st₁]; split_ifs <;> first | rfl | exact hst_w
            have hst₂_w : st₂.reserved w = true := by simp [st₂, hnot_pos_Ei, hst₁_w]
            simp only [st₃]; split_ifs <;> first | rfl | exact hst₂_w
          · have huE : u ∈ E_i := by
              by_contra hu_nE
              exact hcgpu ((cannotGetPos_iff_of_not_mem_edge edgeOrder i X
                (fun h ↦ hu_nE (mem_edgeVerts.mpr h))).mp hcgpu')
            have hu_i : u ∈ edgeAt edgeOrder i := mem_edgeVerts.mp huE
            have hnpu_i : EdgeSign.pos ∉ incColors edgeOrder i.1 X u := fun hp ↦
              hcgpu'.1 ((mem_incColors_succ_iff_of_mem hu_i).mpr (Or.inr hp))
            have hzu_i : EdgeSign.zero ∉ incColors edgeOrder i.1 X u := fun hz ↦
              hcgpu ⟨hnpu_i, Or.inr hz⟩
            have hcolu_i : st.colors u = {.neg} := by
              rw [hcol_Ei u huE]
              ext sg; rw [Finset.mem_singleton]
              constructor
              · intro hsg; cases sg
                · exact absurd hsg hzu_i
                · exact absurd hsg hnpu_i
                · rfl
              · rintro rfl; exact mem_incColors.mpr ⟨j, hjlt, huj, hneg⟩
            by_cases hs0 : X.signOf i = .zero
            · have hwR₁ : w ∈ R₁ := by
                simp only [R₁, hs0, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hwF, u, huE, hcolu_i, (edgeNeighbors_before_iff edgeOrder).mpr
                  ⟨j, hjlt, huw.symm, (sym2_eq_of_mem_of_ne huj hwj huw).symm⟩⟩
              have hst₁_w : st₁.reserved w = true := by simp [st₁, hwR₁, hnp_st]
              have hst₂_w : st₂.reserved w = true := by simp [st₂, hnot_pos_Ei, hst₁_w]
              simp only [st₃]; split_ifs <;> first | rfl | exact hst₂_w
            · have hzu' : EdgeSign.zero ∉ incColors edgeOrder (i.1 + 1) X u := by
                rw [mem_incColors_succ_iff_of_mem hu_i]
                rintro (h | h)
                · exact hs0 h.symm
                · exact hzu_i h
              have hu_nf : u ∉ frontier edgeOrder (i.1 + 1) := hcgpu'.2.resolve_right hzu'
              have hcolu' : st₂.colors u = {.neg} := by
                rw [hst₂_colors_eq u (Finset.mem_union_right _ huE)]
                ext sg; rw [Finset.mem_singleton]
                constructor
                · intro hsg; cases sg
                  · exact absurd hsg hzu'
                  · exact absurd hsg hcgpu'.1
                  · rfl
                · rintro rfl; exact mem_incColors.mpr ⟨j, by omega, huj, hneg⟩
              have hwR₂ : w ∈ R₂ := by
                simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hwFE, u, huE, hu_nf, hcolu', (edgeNeighbors_before_iff edgeOrder).mpr
                  ⟨j, by omega, huw.symm, (sym2_eq_of_mem_of_ne huj hwj huw).symm⟩⟩
              simp [st₃, hwR₂, hnp_st₂]
    · rw [expectedCutsetState_reserved_of_not_mem edgeOrder X hw_next]
      by_cases hwE : w ∈ E_i
      · simp [hwE, hw_next]
      · have hw_prev : w ∉ frontier edgeOrder i.1 := fun h ↦
          hw_next ((frontier_mem_iff_of_not_mem_edge edgeOrder i
            (fun hm ↦ hwE (mem_edgeVerts.mpr hm))).mpr h)
        have hw_nFE : w ∉ frontier edgeOrder i.1 ∪ E_i := by simp [hw_prev, hwE]
        have hw_nR₁ : w ∉ R₁ := fun h ↦ hw_nFE (hR₁_sub w h)
        have hw_nR₂ : w ∉ R₂ := fun h ↦
          hw_nFE (by simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h.1)
        simp only [st₃, st₂, st₁, st, hw_nR₂, hwE, hw_nR₁, false_and, ↓reduceIte,
          expectedCutsetState_reserved_of_not_mem edgeOrder X hw_prev]

/-- Single-step rejection when the next prefix violates Observation 2 prefix validity. -/
private theorem makeNewNodeRepaired_step_none (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (X : SignedSet (Fin m)) (hvalid : PrefixObs2Valid edgeOrder i.1 X)
    (hval' : ¬ PrefixObs2Valid edgeOrder (i.1 + 1) X) :
    makeNewNodeRepaired edgeOrder i (expectedCutsetState edgeOrder i.1 X) (X.signOf i) = none := by
  set st := expectedCutsetState edgeOrder i.1 X
  set E_i := edgeVerts (edgeAt edgeOrder i)
  have hcol_Ei : ∀ x ∈ E_i, st.colors x = incColors edgeOrder i.1 X x := fun x hx ↦
    expectedCutsetState_colors_of_mem_edge edgeOrder i X (mem_edgeVerts.mp hx)
  set R₁ : Finset V :=
    match X.signOf i with
    | .zero =>
      Finset.univ.filter fun w ↦
        w ∈ frontier edgeOrder i.1 ∧
          ∃ x ∈ E_i, st.colors x = {.neg} ∧
            w ∈ edgeNeighbors (edgesBefore edgeOrder i.1) x
    | .neg =>
      Finset.univ.filter fun y ↦
        y ∈ E_i ∧ ∃ x ∈ E_i, x ≠ y ∧ EdgeSign.zero ∈ st.colors x
    | .pos => ∅
  unfold makeNewNodeRepaired
  dsimp only
  split_ifs with hcond1
  · rfl
  · change (cutsetReserve st R₁).bind _ = none
    cases hres₁ : cutsetReserve st R₁ with
    | none => rfl
    | some st₁ =>
      rw [Option.bind_some]
      rcases cutsetReserve_eq_some_iff.mp hres₁ with ⟨hR₁_nz, hst₁_col, hst₁_res⟩
      set st₂ : CutsetState V :=
        { colors := fun w ↦ if w ∈ E_i then insert (X.signOf i) (st₁.colors w) else st₁.colors w
          reserved := fun w ↦ if w ∈ E_i ∧ X.signOf i = .pos then false else st₁.reserved w }
      set R₂ : Finset V :=
        Finset.univ.filter fun w ↦
          w ∈ frontier edgeOrder i.1 ∪ E_i ∧
            ∃ x ∈ E_i, x ∉ frontier edgeOrder (i.1 + 1) ∧ st₂.colors x = {.neg} ∧
              w ∈ edgeNeighbors (edgesBefore edgeOrder (i.1 + 1)) x
      change (cutsetReserve st₂ R₂).bind _ = none
      cases hres₂ : cutsetReserve st₂ R₂ with
      | none => rfl
      | some st₃ =>
        rw [Option.bind_some]
        rcases cutsetReserve_eq_some_iff.mp hres₂ with ⟨_, hst₃_col, hst₃_res⟩
        have hc1' : ∀ v : V, ¬ (EdgeSign.zero ∈ incColors edgeOrder (i.1 + 1) X v ∧
            EdgeSign.pos ∈ incColors edgeOrder (i.1 + 1) X v) := by
          intro v ⟨hz', hp'⟩
          by_cases hv : v ∈ edgeAt edgeOrder i
          · have hvE : v ∈ E_i := mem_edgeVerts.mpr hv
            rw [mem_incColors_succ_iff_of_mem hv] at hz' hp'
            rcases hz' with hz0 | hzi <;> rcases hp' with hp0 | hpi
            · rw [← hz0] at hp0; cases hp0
            · exact hcond1 ⟨v, hvE, Or.inr (Or.inl ⟨hcol_Ei v hvE ▸ hpi, hz0.symm⟩)⟩
            · exact hcond1 ⟨v, hvE, Or.inl ⟨hcol_Ei v hvE ▸ hzi, hp0.symm⟩⟩
            · exact hvalid.1 v ⟨hzi, hpi⟩
          · rw [mem_incColors_succ_iff_of_not_mem hv] at hz' hp'
            exact hvalid.1 v ⟨hz', hp'⟩
        have hnot_c2 : ¬ ∀ j : Fin m, j.1 < i.1 + 1 → X.signOf j = .neg →
            ¬ ∀ v ∈ edgeAt edgeOrder j, CannotGetPos edgeOrder (i.1 + 1) X v :=
          fun hc2 ↦ hval' ⟨hc1', hc2⟩
        push Not at hnot_c2
        rcases hnot_c2 with ⟨j, hj, hneg, hall_cgp⟩
        suffices hcond2b : ∃ x ∈ E_i, x ∉ frontier edgeOrder (i.1 + 1) ∧ st₃.reserved x = true ∧
            EdgeSign.pos ∉ st₃.colors x by
          split_ifs with h2
          · rfl
          · exact absurd hcond2b h2
        have hst₂_col_Ei : ∀ x ∈ E_i, st₂.colors x = incColors edgeOrder (i.1 + 1) X x := by
          intro x hxE
          simp only [st₂, hst₁_col, hxE, ↓reduceIte, hcol_Ei x hxE]
          rw [incColors_succ]; simp only [mem_edgeVerts.mp hxE, ↓reduceIte]
        by_cases hji : j.1 = i.1
        · have hjeq : j = i := Fin.ext hji
          subst hjeq
          rcases edgeVerts_nonempty (edgeAt edgeOrder j) with ⟨u, huE⟩
          rcases exists_other_endpoint (edgeAt_not_isDiag edgeOrder j) (mem_edgeVerts.mp huE) with
            ⟨v, hvj, hvu, huv_eq⟩
          have hvE : v ∈ E_i := mem_edgeVerts.mpr hvj
          have hcgpu := hall_cgp u (mem_edgeVerts.mp huE)
          have hcgpv := hall_cgp v hvj
          have hnp_st : ∀ x ∈ E_i, EdgeSign.pos ∉ st.colors x := fun x hxE hp ↦
            (hall_cgp x (mem_edgeVerts.mp hxE)).1
              ((mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp hxE)).mpr
                (Or.inr (hcol_Ei x hxE ▸ hp)))
          have hnp_st₂ : ∀ x ∈ E_i, EdgeSign.pos ∉ st₂.colors x := fun x hxE hp ↦
            (hall_cgp x (mem_edgeVerts.mp hxE)).1 (hst₂_col_Ei x hxE ▸ hp)
          by_cases hzu : EdgeSign.zero ∈ st.colors u
          · have hvR₁ : v ∈ R₁ := by
              simp only [R₁, hneg, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hvE, u, huE, hvu.symm, hzu⟩
            have hzv' : EdgeSign.zero ∉ incColors edgeOrder (j.1 + 1) X v := by
              rw [mem_incColors_succ_iff_of_mem hvj, hneg]
              rintro (h | h)
              · cases h
              · exact hR₁_nz v hvR₁ (hcol_Ei v hvE ▸ h)
            have hv_nf : v ∉ frontier edgeOrder (j.1 + 1) := hcgpv.2.resolve_right hzv'
            have hst₁_v : st₁.reserved v = true := by
              rw [congrFun hst₁_res v]; simp [hvR₁, hnp_st v hvE]
            have hst₂_v : st₂.reserved v = true := by simp [st₂, hneg, hst₁_v]
            have hst₃_v : st₃.reserved v = true := by
              rw [congrFun hst₃_res v]; split_ifs <;> first | rfl | exact hst₂_v
            exact ⟨v, hvE, hv_nf, hst₃_v, hst₃_col ▸ hnp_st₂ v hvE⟩
          · by_cases hzv : EdgeSign.zero ∈ st.colors v
            · have huR₁ : u ∈ R₁ := by
                simp only [R₁, hneg, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨huE, v, hvE, hvu, hzv⟩
              have hzu' : EdgeSign.zero ∉ incColors edgeOrder (j.1 + 1) X u := by
                rw [mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp huE), hneg]
                rintro (h | h)
                · cases h
                · exact hzu (hcol_Ei u huE ▸ h)
              have hu_nf : u ∉ frontier edgeOrder (j.1 + 1) := hcgpu.2.resolve_right hzu'
              have hst₁_u : st₁.reserved u = true := by
                rw [congrFun hst₁_res u]; simp [huR₁, hnp_st u huE]
              have hst₂_u : st₂.reserved u = true := by simp [st₂, hneg, hst₁_u]
              have hst₃_u : st₃.reserved u = true := by
                rw [congrFun hst₃_res u]; split_ifs <;> first | rfl | exact hst₂_u
              exact ⟨u, huE, hu_nf, hst₃_u, hst₃_col ▸ hnp_st₂ u huE⟩
            · have hzu' : EdgeSign.zero ∉ incColors edgeOrder (j.1 + 1) X u := by
                rw [mem_incColors_succ_iff_of_mem (mem_edgeVerts.mp huE), hneg]
                rintro (h | h)
                · cases h
                · exact hzu (hcol_Ei u huE ▸ h)
              have hzv' : EdgeSign.zero ∉ incColors edgeOrder (j.1 + 1) X v := by
                rw [mem_incColors_succ_iff_of_mem hvj, hneg]
                rintro (h | h)
                · cases h
                · exact hzv (hcol_Ei v hvE ▸ h)
              have hu_nf : u ∉ frontier edgeOrder (j.1 + 1) := hcgpu.2.resolve_right hzu'
              have hv_nf : v ∉ frontier edgeOrder (j.1 + 1) := hcgpv.2.resolve_right hzv'
              have hcolu' : st₂.colors u = {.neg} := by
                rw [hst₂_col_Ei u huE]
                ext sg; rw [Finset.mem_singleton]
                constructor
                · intro hsg; cases sg
                  · exact absurd hsg hzu'
                  · exact absurd hsg hcgpu.1
                  · rfl
                · rintro rfl
                  exact mem_incColors.mpr ⟨j, Nat.lt_succ_self j.1, mem_edgeVerts.mp huE, hneg⟩
              have hvR₂ : v ∈ R₂ := by
                simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.mem_union_right _ hvE, u, huE, hu_nf, hcolu',
                  (edgeNeighbors_before_iff edgeOrder).mpr
                    ⟨j, Nat.lt_succ_self j.1, hvu, huv_eq.symm⟩⟩
              have hst₃_v : st₃.reserved v = true := by
                rw [congrFun hst₃_res v]; simp [hvR₂, hnp_st₂ v hvE]
              exact ⟨v, hvE, hv_nf, hst₃_v, hst₃_col ▸ hnp_st₂ v hvE⟩
        · have hjlt : j.1 < i.1 := by omega
          have hex : ∃ a ∈ edgeAt edgeOrder j, ¬ CannotGetPos edgeOrder i.1 X a := by
            have h := hvalid.2 j hjlt hneg
            push Not at h
            exact h
          rcases hex with ⟨a, haj, hna⟩
          rcases exists_other_endpoint (edgeAt_not_isDiag edgeOrder j) haj with ⟨b, hbj, hba, _⟩
          have ha_i : a ∈ edgeAt edgeOrder i := by
            by_contra ha_ni
            exact hna ((cannotGetPos_iff_of_not_mem_edge edgeOrder i X ha_ni).mp (hall_cgp a haj))
          have haE : a ∈ E_i := mem_edgeVerts.mpr ha_i
          have hb_ni := other_not_mem_edge_of_lt edgeOrder hjlt ha_i haj hbj hba
          have hcgpb_i := (cannotGetPos_iff_of_not_mem_edge edgeOrder i X hb_ni).mp (hall_cgp b hbj)
          have hcgpa' := hall_cgp a haj
          have haf : a ∈ frontier edgeOrder i.1 :=
            (mem_frontier_iff edgeOrder).mpr ⟨⟨j, hjlt, haj⟩, ⟨i, le_rfl, ha_i⟩⟩
          have hnpa_i : EdgeSign.pos ∉ incColors edgeOrder i.1 X a := fun hp ↦
            hcgpa'.1 ((mem_incColors_succ_iff_of_mem ha_i).mpr (Or.inr hp))
          have hza_i : EdgeSign.zero ∉ incColors edgeOrder i.1 X a := fun hz ↦
            hna ⟨hnpa_i, Or.inr hz⟩
          have hst_res_a : st.reserved a = true :=
            (expectedCutsetState_reserved_eq_true edgeOrder X).mpr
              ⟨haf, hnpa_i, j, hjlt, hneg, haj, b, hbj, hba, hcgpb_i⟩
          have hs_nz : X.signOf i ≠ .zero := fun hs ↦
            hcond1 ⟨a, haE, Or.inr (Or.inr ⟨hst_res_a, hs⟩)⟩
          have hs_np : X.signOf i ≠ .pos := fun hs ↦
            hcgpa'.1 ((mem_incColors_succ_iff_of_mem ha_i).mpr (Or.inl hs.symm))
          have hza' : EdgeSign.zero ∉ incColors edgeOrder (i.1 + 1) X a := by
            rw [mem_incColors_succ_iff_of_mem ha_i]
            rintro (h | h)
            · exact hs_nz h.symm
            · exact hza_i h
          have ha_nf : a ∉ frontier edgeOrder (i.1 + 1) := hcgpa'.2.resolve_right hza'
          have hst₁_a : st₁.reserved a = true := by
            rw [congrFun hst₁_res a]; split_ifs <;> first | rfl | exact hst_res_a
          have hst₂_a : st₂.reserved a = true := by simp [st₂, hs_np, hst₁_a]
          have hst₃_a : st₃.reserved a = true := by
            rw [congrFun hst₃_res a]; split_ifs <;> first | rfl | exact hst₂_a
          exact ⟨a, haE, ha_nf, hst₃_a, hst₃_col ▸ (hst₂_col_Ei a haE).symm ▸ hcgpa'.1⟩

private theorem fbsRunTDDFrom_cutset_iff (edgeOrder : Fin m ≃ G.edgeSet)
    (X : SignedSet (Fin m)) :
    ∀ k ≤ m, PrefixObs2Valid edgeOrder k X →
      ((fbsRunTDDFrom (makeNewNodeRepaired edgeOrder) k
        (expectedCutsetState edgeOrder k X) X).isSome ↔
        PrefixObs2Valid edgeOrder m X) := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ihd =>
    intro hk hval
    by_cases hkm : k < m
    · rw [fbsRunTDDFrom_of_lt _ hkm]
      by_cases hval' : PrefixObs2Valid edgeOrder (k + 1) X
      · rw [makeNewNodeRepaired_step_some edgeOrder ⟨k, hkm⟩ X hval hval']
        exact ihd (m - (k + 1)) (by omega) (k + 1) rfl (by omega) hval'
      · rw [makeNewNodeRepaired_step_none edgeOrder ⟨k, hkm⟩ X hval hval']
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hvalm
        apply hval'
        constructor
        · intro v ⟨hz, hp⟩
          rcases mem_incColors.mp hz with ⟨j₁, hj₁, hv₁, hs₁⟩
          rcases mem_incColors.mp hp with ⟨j₂, hj₂, hv₂, hs₂⟩
          exact hvalm.1 v ⟨mem_incColors.mpr ⟨j₁, j₁.2, hv₁, hs₁⟩,
            mem_incColors.mpr ⟨j₂, j₂.2, hv₂, hs₂⟩⟩
        · intro j hj hneg hall
          apply hvalm.2 j j.2 hneg
          intro v hv
          have hcgp := hall v hv
          have hnf_m : v ∉ frontier edgeOrder m := by simp
          refine ⟨?_, Or.inl hnf_m⟩
          intro hpm
          rcases mem_incColors.mp hpm with ⟨j', _, hv', hsp'⟩
          by_cases hj'k : j'.1 < k + 1
          · exact hcgp.1 (mem_incColors.mpr ⟨j', hj'k, hv', hsp'⟩)
          · rcases hcgp.2 with hnf | hz
            · exact hnf ((mem_frontier_iff edgeOrder).mpr
                ⟨⟨j, hj, hv⟩, ⟨j', by omega, hv'⟩⟩)
            · rcases mem_incColors.mp hz with ⟨jz, _, hvz, hsz⟩
              exact hvalm.1 v ⟨mem_incColors.mpr ⟨jz, jz.2, hvz, hsz⟩,
                mem_incColors.mpr ⟨j', j'.2, hv', hsp'⟩⟩
    · have hkeq : k = m := by omega
      subst hkeq
      rw [fbsRunTDDFrom_of_ge _ (Nat.lt_irrefl _)]
      simp [hval]

private theorem prefixObs2Valid_m_iff (edgeOrder : Fin m ≃ G.edgeSet) (X : SignedSet (Fin m)) :
    PrefixObs2Valid edgeOrder m X ↔ SatisfiesObs2 G (signedEdgeSetOf edgeOrder X) := by
  rw [satisfiesObs2_iff]
  have hpos_sub : (signedEdgeSetOf edgeOrder X).pos ⊆ graphEdges G := by
    rw [pos_signedEdgeSetOf]
    exact edgeSetOf_subset_graphEdges edgeOrder X.pos
  have hneg_sub : (signedEdgeSetOf edgeOrder X).neg ⊆ graphEdges G := by
    rw [neg_signedEdgeSetOf]
    exact edgeSetOf_subset_graphEdges edgeOrder X.neg
  have hzero_iff : ∀ v : V,
      (EdgeSign.zero ∈ incColors edgeOrder m X v) ↔
        ∃ e ∈ graphEdges G \ (signedEdgeSetOf edgeOrder X).abs, v ∈ e := by
    intro v
    rw [mem_incColors]
    constructor
    · rintro ⟨j, _, hvj, hsz⟩
      refine ⟨edgeAt edgeOrder j, Finset.mem_sdiff.mpr ⟨edgeAt_mem_graphEdges edgeOrder j, ?_⟩,
        hvj⟩
      rw [SignedSet.mem_abs, pos_signedEdgeSetOf, neg_signedEdgeSetOf,
        edgeAt_mem_edgeSetOf_iff, edgeAt_mem_edgeSetOf_iff]
      have hna := SignedSet.signOf_eq_zero.mp hsz
      simpa [SignedSet.mem_abs] using hna
    · rintro ⟨e, he, hve⟩
      rcases Finset.mem_sdiff.mp he with ⟨heG, he_nabs⟩
      have heg : e ∈ G.edgeSet := mem_graphEdges.mp heG
      let j : Fin m := edgeOrder.symm ⟨e, heg⟩
      have hje : edgeAt edgeOrder j = e := by
        rw [edgeAt_eq_val]
        simp [j]
      refine ⟨j, j.2, hje ▸ hve, SignedSet.signOf_eq_zero.mpr ?_⟩
      intro hjabs
      apply he_nabs
      rw [← hje, SignedSet.mem_abs, pos_signedEdgeSetOf, neg_signedEdgeSetOf,
        edgeAt_mem_edgeSetOf_iff, edgeAt_mem_edgeSetOf_iff]
      exact SignedSet.mem_abs.mp hjabs
  have hpos_iff : ∀ v : V,
      (EdgeSign.pos ∈ incColors edgeOrder m X v) ↔
        ∃ e ∈ (signedEdgeSetOf edgeOrder X).pos, v ∈ e := by
    intro v
    rw [mem_incColors]
    constructor
    · rintro ⟨j, _, hvj, hsp⟩
      exact ⟨edgeAt edgeOrder j, by
        rw [pos_signedEdgeSetOf, edgeAt_mem_edgeSetOf_iff]
        exact SignedSet.signOf_eq_pos.mp hsp, hvj⟩
    · rintro ⟨e, he, hve⟩
      rw [pos_signedEdgeSetOf, mem_edgeSetOf_iff] at he
      rcases he with ⟨j, hj, rfl⟩
      exact ⟨j, j.2, hve, SignedSet.signOf_eq_pos.mpr hj⟩
  have hcgp_m : ∀ v : V, CannotGetPos edgeOrder m X v ↔
      EdgeSign.pos ∉ incColors edgeOrder m X v := fun v ↦ by simp [CannotGetPos]
  simp only [PrefixObs2Valid, hpos_sub, hneg_sub, true_and, hzero_iff, hpos_iff, hcgp_m]
  constructor
  · rintro ⟨hc1, hc2⟩
    refine ⟨hc1, ?_⟩
    intro e he
    rw [neg_signedEdgeSetOf, mem_edgeSetOf_iff] at he
    rcases he with ⟨j, hj, rfl⟩
    have hnotall := hc2 j j.2 (SignedSet.signOf_eq_neg.mpr hj)
    push Not at hnotall
    rcases hnotall with ⟨v, hv, hp⟩
    exact ⟨v, hv, hp⟩
  · rintro ⟨hc1, hc2⟩
    refine ⟨hc1, ?_⟩
    intro j _ hneg hall
    have he : edgeAt edgeOrder j ∈ (signedEdgeSetOf edgeOrder X).neg := by
      rw [neg_signedEdgeSetOf, edgeAt_mem_edgeSetOf_iff]
      exact SignedSet.signOf_eq_neg.mp hneg
    rcases hc2 (edgeAt edgeOrder j) he with ⟨v, hv, e', he', hve'⟩
    exact hall v hv ⟨e', he', hve'⟩

/-- Exact soundness and completeness of `cutsetTDD` (`Sec. 3.3`, Observation 2,
`main.tex:333-358`): a signed index set `X` is accepted by `cutsetTDD edgeOrder` iff its mapped
signed subgraph satisfies Observation 2. -/
theorem cutsetTDD_mem_family_iff (edgeOrder : Fin m ≃ G.edgeSet) (X : SignedSet (Fin m)) :
    X ∈ (cutsetTDD edgeOrder).family ↔ SatisfiesObs2 G (signedEdgeSetOf edgeOrder X) := by
  rw [cutsetTDD, fbsBuildTDD_mem_family_iff]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    rw [← expectedCutsetState_zero edgeOrder X,
      fbsRunTDDFrom_cutset_iff edgeOrder X 0 (Nat.zero_le m) (prefixObs2Valid_zero edgeOrder X),
      prefixObs2Valid_m_iff]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [← prefixObs2Valid_m_iff edgeOrder X]
    exact ⟨fun _ ↦ prefixObs2Valid_zero edgeOrder X, fun _ ↦ rfl⟩

/-! ### Lemma 2: Width Upper Bound `W_T ≤ 6 ^ f` -/

omit [Fintype V] in
private theorem incColors_eq_of_agree_lt (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X Y : SignedSet (Fin m)} (hagree : ∀ j : Fin m, j.1 < k → X.signOf j = Y.signOf j) (v : V) :
    incColors edgeOrder k X v = incColors edgeOrder k Y v := by
  ext s
  simp only [mem_incColors]
  constructor
  · rintro ⟨j, hj, hv, hs⟩; exact ⟨j, hj, hv, (hagree j hj).symm.trans hs⟩
  · rintro ⟨j, hj, hv, hs⟩; exact ⟨j, hj, hv, (hagree j hj).trans hs⟩

private theorem cannotGetPos_iff_of_agree_lt (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X Y : SignedSet (Fin m)} (hagree : ∀ j : Fin m, j.1 < k → X.signOf j = Y.signOf j) (v : V) :
    CannotGetPos edgeOrder k X v ↔ CannotGetPos edgeOrder k Y v := by
  unfold CannotGetPos
  rw [incColors_eq_of_agree_lt edgeOrder hagree v]

private theorem prefixObs2Valid_iff_of_agree_lt (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X Y : SignedSet (Fin m)} (hagree : ∀ j : Fin m, j.1 < k → X.signOf j = Y.signOf j) :
    PrefixObs2Valid edgeOrder k X ↔ PrefixObs2Valid edgeOrder k Y := by
  unfold PrefixObs2Valid
  constructor
  · rintro ⟨hc1, hc2⟩
    refine ⟨fun v ↦ ?_, fun j hj hneg hall ↦ ?_⟩
    · rw [← incColors_eq_of_agree_lt edgeOrder hagree v]; exact hc1 v
    · apply hc2 j hj ((hagree j hj).trans hneg)
      intro v hv; exact (cannotGetPos_iff_of_agree_lt edgeOrder hagree v).mpr (hall v hv)
  · rintro ⟨hc1, hc2⟩
    refine ⟨fun v ↦ ?_, fun j hj hneg hall ↦ ?_⟩
    · rw [incColors_eq_of_agree_lt edgeOrder hagree v]; exact hc1 v
    · apply hc2 j hj ((hagree j hj).symm.trans hneg)
      intro v hv; exact (cannotGetPos_iff_of_agree_lt edgeOrder hagree v).mp (hall v hv)

private theorem expectedCutsetState_eq_of_agree_lt (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X Y : SignedSet (Fin m)} (hagree : ∀ j : Fin m, j.1 < k → X.signOf j = Y.signOf j) :
    expectedCutsetState edgeOrder k X = expectedCutsetState edgeOrder k Y := by
  apply CutsetState.ext
  · funext v
    simp only [expectedCutsetState, incColors_eq_of_agree_lt edgeOrder hagree v]
  · funext v
    apply Bool.eq_iff_iff.mpr
    rw [expectedCutsetState_reserved_eq_true, expectedCutsetState_reserved_eq_true,
      incColors_eq_of_agree_lt edgeOrder hagree v]
    constructor
    · rintro ⟨hf, hnp, j, hj, hneg, hvj, u, huj, huv, hcgp⟩
      exact ⟨hf, hnp, j, hj, (hagree j hj).symm.trans hneg, hvj, u, huj, huv,
        (cannotGetPos_iff_of_agree_lt edgeOrder hagree u).mp hcgp⟩
    · rintro ⟨hf, hnp, j, hj, hneg, hvj, u, huj, huv, hcgp⟩
      exact ⟨hf, hnp, j, hj, (hagree j hj).trans hneg, hvj, u, huj, huv,
        (cannotGetPos_iff_of_agree_lt edgeOrder hagree u).mpr hcgp⟩

private theorem cutset_level_reachable_canonical (edgeOrder : Fin m ≃ G.edgeSet) :
    ∀ (k : ℕ) (st : CutsetState V),
      st ∈ fbsLevelTDD (cutsetInitState (V := V)) (makeNewNodeRepaired edgeOrder) k →
      ∃ X : SignedSet (Fin m),
        PrefixObs2Valid edgeOrder k X ∧ st = expectedCutsetState edgeOrder k X := by
  refine fbsLevelTDD_invariant
    (fun k st ↦ ∃ X : SignedSet (Fin m),
      PrefixObs2Valid edgeOrder k X ∧ st = expectedCutsetState edgeOrder k X) ?_ ?_
  · exact ⟨∅, prefixObs2Valid_zero edgeOrder ∅, (expectedCutsetState_zero edgeOrder ∅).symm⟩
  · intro i st s st' hinv hstep
    rcases hinv with ⟨X, hval, rfl⟩
    let Y : SignedSet (Fin m) := SignedSet.ofFun (Function.update X.signOf i s)
    have hY_sign : ∀ j : Fin m, Y.signOf j = Function.update X.signOf i s j := by
      intro j
      cases hf : Function.update X.signOf i s j
      · exact SignedSet.signOf_eq_zero.mpr (by simp [Y, SignedSet.mem_abs, hf])
      · exact SignedSet.signOf_eq_pos.mpr (by simp [Y, hf])
      · exact SignedSet.signOf_eq_neg.mpr (by simp [Y, hf])
    have hagree : ∀ j : Fin m, j.1 < i.1 → X.signOf j = Y.signOf j := by
      intro j hj
      rw [hY_sign j]
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [hne]
    have hYi : Y.signOf i = s := by rw [hY_sign i]; simp
    have hvalY := (prefixObs2Valid_iff_of_agree_lt edgeOrder hagree).mp hval
    have hexpY := expectedCutsetState_eq_of_agree_lt edgeOrder hagree
    rw [hexpY, ← hYi] at hstep
    by_cases hvalY' : PrefixObs2Valid edgeOrder (i.1 + 1) Y
    · rw [makeNewNodeRepaired_step_some edgeOrder i Y hvalY hvalY'] at hstep
      injection hstep with hst'
      exact ⟨Y, hvalY', hst'.symm⟩
    · rw [makeNewNodeRepaired_step_none edgeOrder i Y hvalY hvalY'] at hstep
      cases hstep

/-- Encoding of the 6 valid `(colors v, reserved v)` pairs for a frontier vertex `v ∈ F_k`
(`main.tex:365-372`): `({0}, false)`, `({-}, false)`, `({-}, true)`, `({+}, false)`,
`({0, -}, false)`, and `({-, +}, false)`. -/
private def encodeVertexCutsetState (c : Finset EdgeSign) (r : Bool) : Fin 6 :=
  if c = {.zero} then 0
  else if c = {.neg} then if r then 2 else 1
  else if c = {.pos} then 3
  else if c = {.zero, .neg} then 4
  else 5

private theorem vertex_cutset_six_states (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {X : SignedSet (Fin m)} (hval : PrefixObs2Valid edgeOrder k X)
    {v : V} (hv : v ∈ frontier edgeOrder k) :
    let st := expectedCutsetState edgeOrder k X
    (st.colors v = {.zero} ∧ st.reserved v = false) ∨
    (st.colors v = {.neg} ∧ st.reserved v = false) ∨
    (st.colors v = {.neg} ∧ st.reserved v = true) ∨
    (st.colors v = {.pos} ∧ st.reserved v = false) ∨
    (st.colors v = {.zero, .neg} ∧ st.reserved v = false) ∨
    (st.colors v = {.neg, .pos} ∧ st.reserved v = false) := by
  dsimp only
  set st := expectedCutsetState edgeOrder k X
  have hcol_eq : st.colors v = incColors edgeOrder k X v :=
    expectedCutsetState_colors_of_mem edgeOrder X hv
  have hne : (incColors edgeOrder k X v).Nonempty := by
    rcases ((mem_frontier_iff edgeOrder).mp hv).1 with ⟨j, hj, hvj⟩
    exact ⟨X.signOf j, mem_incColors.mpr ⟨j, hj, hvj, rfl⟩⟩
  have hnot0p := hval.1 v
  have hres_imp : st.reserved v = true → incColors edgeOrder k X v = {.neg} := by
    intro hr
    rcases (expectedCutsetState_reserved_eq_true edgeOrder X).mp hr with
      ⟨_, hnp, j, hj, hneg, hvj, u, huj, huv, hcgpu⟩
    have hnz : EdgeSign.zero ∉ incColors edgeOrder k X v := fun hz ↦
      cond2_viol_of_endpoints edgeOrder hj hneg
        (sym2_eq_of_mem_of_ne huj hvj huv).symm hcgpu ⟨hnp, Or.inr hz⟩ hval
    ext sg; rw [Finset.mem_singleton]
    constructor
    · intro hsg; cases sg
      · exact absurd hsg hnz
      · exact absurd hsg hnp
      · rfl
    · rintro rfl; exact mem_incColors.mpr ⟨j, hj, hvj, hneg⟩
  have hcol_cases : incColors edgeOrder k X v = {.zero} ∨
      incColors edgeOrder k X v = {.neg} ∨
      incColors edgeOrder k X v = {.pos} ∨
      incColors edgeOrder k X v = {.zero, .neg} ∨
      incColors edgeOrder k X v = {.neg, .pos} := by
    by_cases h0 : EdgeSign.zero ∈ incColors edgeOrder k X v <;>
    by_cases hp : EdgeSign.pos ∈ incColors edgeOrder k X v <;>
    by_cases hn : EdgeSign.neg ∈ incColors edgeOrder k X v
    · exact absurd ⟨h0, hp⟩ hnot0p
    · exact absurd ⟨h0, hp⟩ hnot0p
    · right; right; right; left; ext sg; cases sg <;> simp [h0, hp, hn]
    · left; ext sg; cases sg <;> simp [h0, hp, hn]
    · right; right; right; right; ext sg; cases sg <;> simp [h0, hp, hn]
    · right; right; left; ext sg; cases sg <;> simp [h0, hp, hn]
    · right; left; ext sg; cases sg <;> simp [h0, hp, hn]
    · exfalso; rcases hne with ⟨sg, hsg⟩
      cases sg
      · exact h0 hsg
      · exact hp hsg
      · exact hn hsg
  rw [hcol_eq]
  rcases hcol_cases with hc | hc | hc | hc | hc
  · left; refine ⟨hc, ?_⟩
    cases hr : st.reserved v
    · rfl
    · exfalso; have h := hres_imp hr; rw [hc] at h
      have : EdgeSign.zero ∈ ({EdgeSign.neg} : Finset EdgeSign) :=
        h ▸ Finset.mem_singleton_self _
      simp at this
  · cases hr : st.reserved v
    · exact Or.inr (Or.inl ⟨hc, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
  · right; right; right; left; refine ⟨hc, ?_⟩
    cases hr : st.reserved v
    · rfl
    · exfalso; have h := hres_imp hr; rw [hc] at h
      have : EdgeSign.pos ∈ ({EdgeSign.neg} : Finset EdgeSign) :=
        h ▸ Finset.mem_singleton_self _
      simp at this
  · right; right; right; right; left; refine ⟨hc, ?_⟩
    cases hr : st.reserved v
    · rfl
    · exfalso; have h := hres_imp hr; rw [hc] at h
      have : EdgeSign.zero ∈ ({EdgeSign.neg} : Finset EdgeSign) :=
        h ▸ Finset.mem_insert_self _ _
      simp at this
  · right; right; right; right; right; refine ⟨hc, ?_⟩
    cases hr : st.reserved v
    · rfl
    · exfalso; have h := hres_imp hr; rw [hc] at h
      have : EdgeSign.pos ∈ ({EdgeSign.neg} : Finset EdgeSign) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp at this

private theorem encodeVertexCutsetState_inj {c₁ c₂ : Finset EdgeSign} {r₁ r₂ : Bool}
    (h₁ : (c₁ = {.zero} ∧ r₁ = false) ∨ (c₁ = {.neg} ∧ r₁ = false) ∨
          (c₁ = {.neg} ∧ r₁ = true) ∨ (c₁ = {.pos} ∧ r₁ = false) ∨
          (c₁ = {.zero, .neg} ∧ r₁ = false) ∨ (c₁ = {.neg, .pos} ∧ r₁ = false))
    (h₂ : (c₂ = {.zero} ∧ r₂ = false) ∨ (c₂ = {.neg} ∧ r₂ = false) ∨
          (c₂ = {.neg} ∧ r₂ = true) ∨ (c₂ = {.pos} ∧ r₂ = false) ∨
          (c₂ = {.zero, .neg} ∧ r₂ = false) ∨ (c₂ = {.neg, .pos} ∧ r₂ = false))
    (heq : encodeVertexCutsetState c₁ r₁ = encodeVertexCutsetState c₂ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | exact ⟨rfl, rfl⟩ | (exfalso; revert heq; decide)

/-- **Lemma 2 (`main.tex:360-373`)**: the width of the frontier-based cutset TDD `cutsetTDD` is at
most `6 ^ f`, where `f = maxFrontierWidth edgeOrder` is the maximum frontier size. -/
theorem cutsetTDD_width_le (edgeOrder : Fin m ≃ G.edgeSet) :
    (cutsetTDD edgeOrder).width ≤ 6 ^ maxFrontierWidth edgeOrder := by
  rw [cutsetTDD]
  refine fbsBuildTDD_width_le _ _ _ fun i ↦ ?_
  let enc : {st : CutsetState V //
      st ∈ fbsLevelTDD (cutsetInitState (V := V)) (makeNewNodeRepaired edgeOrder) i.1} →
      (v : frontier edgeOrder i.1) → Fin 6 :=
    fun st v ↦ encodeVertexCutsetState (st.1.colors v.1) (st.1.reserved v.1)
  have hinj : Function.Injective enc := by
    intro st₁ st₂ heq
    rcases cutset_level_reachable_canonical edgeOrder i.1 st₁.1 st₁.2 with ⟨X₁, hval₁, hst₁⟩
    rcases cutset_level_reachable_canonical edgeOrder i.1 st₂.1 st₂.2 with ⟨X₂, hval₂, hst₂⟩
    apply Subtype.ext
    apply CutsetState.ext
    · funext v
      by_cases hv : v ∈ frontier edgeOrder i.1
      · have h1 := vertex_cutset_six_states edgeOrder hval₁ hv
        have h2 := vertex_cutset_six_states edgeOrder hval₂ hv
        rw [← hst₁] at h1
        rw [← hst₂] at h2
        exact (encodeVertexCutsetState_inj h1 h2 (congrFun heq ⟨v, hv⟩)).1
      · rw [hst₁, hst₂, expectedCutsetState_colors_of_not_mem edgeOrder X₁ hv,
          expectedCutsetState_colors_of_not_mem edgeOrder X₂ hv]
    · funext v
      by_cases hv : v ∈ frontier edgeOrder i.1
      · have h1 := vertex_cutset_six_states edgeOrder hval₁ hv
        have h2 := vertex_cutset_six_states edgeOrder hval₂ hv
        rw [← hst₁] at h1
        rw [← hst₂] at h2
        exact (encodeVertexCutsetState_inj h1 h2 (congrFun heq ⟨v, hv⟩)).2
      · rw [hst₁, hst₂, expectedCutsetState_reserved_of_not_mem edgeOrder X₁ hv,
          expectedCutsetState_reserved_of_not_mem edgeOrder X₂ hv]
  have hcard : (fbsLevelTDD (cutsetInitState (V := V)) (makeNewNodeRepaired edgeOrder) i.1).card ≤
      Fintype.card ((v : frontier edgeOrder i.1) → Fin 6) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num)
    (card_frontier_le_maxFrontierWidth edgeOrder (Nat.le_of_lt i.2)))

/-- Every reachable frontier state of `cutsetTDD` stores no color or reservation information
outside the active frontier `frontier edgeOrder k` (zero leakage). -/
theorem cutsetTDD_state_outside_frontier (edgeOrder : Fin m ≃ G.edgeSet) {k : ℕ}
    {st : CutsetState V}
    (hst : st ∈ fbsLevelTDD (cutsetInitState (V := V)) (makeNewNodeRepaired edgeOrder) k)
    {v : V} (hv : v ∉ frontier edgeOrder k) :
    st.colors v = ∅ ∧ st.reserved v = false := by
  rcases cutset_level_reachable_canonical edgeOrder k st hst with ⟨X, _, rfl⟩
  exact ⟨expectedCutsetState_colors_of_not_mem edgeOrder X hv,
    expectedCutsetState_reserved_of_not_mem edgeOrder X hv⟩

/-- Leveled root property of `cutsetTDD` for subsetting width bounds. -/
theorem cutsetTDD_root_label (edgeOrder : Fin m ≃ G.edgeSet) (h : 0 < m)
    (α : (cutsetTDD edgeOrder).Node)
    (hroot : (cutsetTDD edgeOrder).root = .nonTerm α) :
    (cutsetTDD edgeOrder).label α = ⟨0, h⟩ :=
  fbsBuildTDD_root_label _ _ _ h α hroot

/-- Leveled child property of `cutsetTDD` for subsetting width bounds. -/
theorem cutsetTDD_child_label (edgeOrder : Fin m ≃ G.edgeSet)
    (α β : (cutsetTDD edgeOrder).Node)
    (hch : (cutsetTDD edgeOrder).zeroChild α = .nonTerm β ∨
           (cutsetTDD edgeOrder).posChild α = .nonTerm β ∨
           (cutsetTDD edgeOrder).negChild α = .nonTerm β) :
    ((cutsetTDD edgeOrder).label β).1 = ((cutsetTDD edgeOrder).label α).1 + 1 :=
  fbsBuildTDD_child_label _ _ _ α β hch

end CutsetDefs

end Papers.arxiv_1804_02160

end
