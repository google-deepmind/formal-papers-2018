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

public import Papers.arxiv_1810_01726.ShallowDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Reduced Adjacency List Construction (`ReducedAL`, Algorithm 2)

This module formalizes Algorithm 2 (`ReducedAL`, Section 4.1.1, `main.tex:249-260`, `305-316`,
`386`) together with the active-graph / state types used by `Reroot`:
- `RerootGraph`, `SegRecord`, `RerootState`, `initRerootState`, `attachChain`;
- `processAncestors` (querying ancestor path intervals and untraversed upper sub-paths);
- `processDescendants` (direct binary search for `lem:reroot`, or fractionally cascaded batch query
  for `lem:reroot2`, `thm:k-fault`, and Section 6);
- `computeReducedAL` together with exact edge-soundness, coverage, list-length, and step-count
  bounds.

## Main definitions

- `Papers.arxiv_1810_01726.RerootGraph`: active graph on `{v : V // v ∈ active} ⊕ E`.
- `Papers.arxiv_1810_01726.SegRecord`: logged traversal record for amortized step analysis.
- `Papers.arxiv_1810_01726.RerootState`: traversal state threaded through `Reroot`.
- `Papers.arxiv_1810_01726.computeReducedAL`: Algorithm 2 (`ReducedAL`).

## Main results

- `Papers.arxiv_1810_01726.attachChain_spec`: chain-attachment tree & `ParentAnc` invariants.
- `Papers.arxiv_1810_01726.processAncestors_spec`, `processAncestors_steps_le`: correctness and
  step bound of Processing Ancestors.
- `Papers.arxiv_1810_01726.processDescendants_spec`, `processDescendants_steps_le`: correctness
  and step bound of Processing Descendants (both direct and fractionally cascaded modes).

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Sections 4.1.1 & 5.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

section ReducedALDefs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G T : SimpleGraph V} {r : V}

/-- Active graph `G'` on `{v : V // v ∈ active} ⊕ E` whose edges consist of surviving original
edges of `G` (`isAllowed = true`) plus explicitly listed extra edges (`extraAdj`). -/
structure RerootGraph (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    (active : Finset V) (isAllowed : ℕ → ℕ → Bool) (E : Type*) where
  /-- Target simple graph on active original vertices plus extra vertices `E`. -/
  G' : SimpleGraph ({v : V // v ∈ active} ⊕ E)
  /-- Explicit extra adjacency lists (inserted edges, edges of inserted vertices, or super-root
  edges). -/
  extraAdj : ({v : V // v ∈ active} ⊕ E) → List ({v : V // v ∈ active} ⊕ E)
  isAllowed_symm : ∀ a b, isAllowed a b = isAllowed b a
  extraAdj_adj : ∀ u v, v ∈ extraAdj u → G'.Adj u v
  orig_adj_of_allowed : ∀ (u v : {v : V // v ∈ active}),
    G.Adj u.1 v.1 → isAllowed (hld.dfnVal u.1) (hld.dfnVal v.1) = true →
    G'.Adj (Sum.inl u) (Sum.inl v)
  adj_cases_orig : ∀ (u v : {v : V // v ∈ active}),
    G'.Adj (Sum.inl u) (Sum.inl v) →
    (G.Adj u.1 v.1 ∧ isAllowed (hld.dfnVal u.1) (hld.dfnVal v.1) = true) ∨
    Sum.inl v ∈ extraAdj (Sum.inl u)
  adj_extra_left : ∀ (e : E) (w : {v : V // v ∈ active} ⊕ E),
    G'.Adj (Sum.inr e) w → w ∈ extraAdj (Sum.inr e)
  adj_extra_right : ∀ (u : {v : V // v ∈ active}) (e : E),
    G'.Adj (Sum.inl u) (Sum.inr e) → Sum.inr e ∈ extraAdj (Sum.inl u)

/-- A logged solid-path traversal record for clean post-hoc amortized step analysis. -/
structure SegRecord where
  /-- Shallow-tree node `ν ∈ spd.nodes`. -/
  node : ℕ
  /-- Lower `dfn` endpoint of traversed segment `path(x, y)`. -/
  lo : ℕ
  /-- Upper `dfn` endpoint of traversed segment `path(x, y)`. -/
  hi : ℕ
  /-- Direction flag (`true` if traversed from `lo` down to `hi`). -/
  movingDown : Bool
  /-- Nonempty ancestor `dfn`-intervals queried during Processing Ancestors. -/
  ancIntervals : List (ℕ × ℕ)
  /-- Exact query & scan steps charged during this `ReducedAL` invocation. -/
  querySteps : ℕ
  /-- Exact path-attachment steps charged during Step 1. -/
  pathSteps : ℕ

/-- Execution state threaded through `rerootGo`. -/
structure RerootState (W : Type*) where
  /-- Set of vertices visited so far. -/
  visited : Finset W
  /-- Remaining unvisited `dfn` interval `PathEndpoints[ν]` (`none` once completely traversed). -/
  pathRem : ℕ → Option (ℕ × ℕ)
  /-- Parent pointer in constructed DFS tree `T*`. -/
  parent : W → Option W
  /-- Depth from root `r'` in `T*` (certifies acyclicity of `parent`). -/
  depth : W → ℕ
  /-- Number of times each shallow-tree node `ν` has been entered. -/
  nodeVisits : ℕ → ℕ
  /-- Cumulative step count across the entire `Reroot` execution. -/
  steps : ℕ
  /-- Log of every solid-path segment traversed by `Reroot`. -/
  segLog : List SegRecord

/-- Initial `RerootState` before calling `rerootGo` at `r'`. -/
@[expose] def initRerootState {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*) :
    RerootState ({v : V // v ∈ active} ⊕ E) where
  visited := ∅
  pathRem := fun ν ↦ if ν ∈ spd.nodes then some (ν, spd.hiDfn ν) else none
  parent := fun _ ↦ none
  depth := fun _ ↦ 0
  nodeVisits := fun _ ↦ 0
  steps := 0
  segLog := []

/-- Ordered `dfn` sequence along `[lo, hi]` from `x` to `y` (`lo..hi` if `movingDown`, else
`hi..lo`). -/
@[expose] def segDfns (lo hi : ℕ) (movingDown : Bool) : List ℕ :=
  let up := (List.range (hi - lo + 1)).map (fun i ↦ lo + i)
  if movingDown then up else up.reverse

/-- Convert a `dfn` inside an active node `ν` to the corresponding active vertex in `W`. -/
@[expose] noncomputable def activeOfDfn {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (_spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (d : ℕ) : Option ({v : V // v ∈ active} ⊕ E) :=
  if hd : d < Fintype.card V then
    let v := hld.vertexOfDfn ⟨d, hd⟩
    if hv : v ∈ active then some (Sum.inl ⟨v, hv⟩) else none
  else none

/-- Attach a chain of vertices `xs` starting with parent `par` and depth `dep`, marking each visited
and counting 1 step per attached vertex. -/
def attachChain {W : Type*} [DecidableEq W] :
    List W → Option W → ℕ → RerootState W → RerootState W
  | [], _, _, st => st
  | w :: rest, par, dep, st =>
    let st' : RerootState W :=
      { st with
        visited := insert w st.visited
        parent := Function.update st.parent w par
        depth := Function.update st.depth w dep
        steps := st.steps + 1 }
    attachChain rest (some w) (dep + 1) st'

/-- Query all ancestor intervals `ancIntervals` for a single vertex `d ∈ [lo, hi]` (`main.tex:254`),
returning `(discoveredAncNeighbors, querySteps)`. -/
noncomputable def queryAncForDfn {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (d : ℕ) : List (ℕ × ℕ) → List ({v : V // v ∈ active} ⊕ E) × ℕ
  | [] => ([], 0)
  | (a, b) :: rest =>
    let (tailList, tailSteps) := queryAncForDfn spd E d rest
    if hd : d < Fintype.card V then
      let q := queryRangeOnD (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) a b true
      match q.1.bind (activeOfDfn spd E) with
      | some w => (w :: tailList, q.2 + tailSteps)
      | none => (tailList, q.2 + tailSteps)
    else (tailList, 1 + tailSteps)

/-- Processing Ancestors across all `d ∈ [lo, hi]` (`main.tex:253-254`, `258-260`). -/
noncomputable def processAncestors {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (ancIntervals : List (ℕ × ℕ)) :
    List ℕ → (ℕ → List ({v : V // v ∈ active} ⊕ E)) × ℕ
  | [] => (fun _ ↦ [], 0)
  | d :: rest =>
    let (Ltail, stTail) := processAncestors spd E ancIntervals rest
    let (ancs, stD) := queryAncForDfn spd E d ancIntervals
    (Function.update Ltail d (ancs ++ Ltail d), stD + stTail)

/-- Processing Descendants without fractional cascading (`useFC = false`, `main.tex:255-256`):
queries `queryRangeOnD` individually for each `u` in `dfn` range `[descLo, descLo + len)`. -/
noncomputable def processDescendantsDirect {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (isActiveDfn : ℕ → Bool) (lo hi : ℕ) (movingDown : Bool) (descLo : ℕ) :
    ℕ → (ℕ → List ({v : V // v ∈ active} ⊕ E)) × ℕ
  | 0 => (fun _ ↦ [], 0)
  | len + 1 =>
    let (Ltail, stTail) :=
      processDescendantsDirect spd E isActiveDfn lo hi movingDown (descLo + 1) len
    if !isActiveDfn descLo then
      (Ltail, 1 + stTail)
    else if hd : descLo < Fintype.card V then
      let q := queryRangeOnD (dfnIndexedD hDFS hld ⟨descLo, hd⟩) (isAllowed descLo)
        lo hi movingDown
      match q.1, activeOfDfn spd E descLo with
      | some wDfn, some u =>
        (Function.update Ltail wDfn (u :: Ltail wDfn), q.2 + stTail)
      | _, _ => (Ltail, q.2 + stTail)
    else (Ltail, 1 + stTail)

/-- Scatter the answers returned by `queryDescendantBatch` into per-`dfn` reduced adjacency buckets
`L : ℕ → List W` (`main.tex:256`, `313`). -/
noncomputable def scatterDescBatch {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (startIdx : ℕ) :
    ℕ → List (Option ℕ) → (ℕ → List ({v : V // v ∈ active} ⊕ E))
  | _, [] => fun _ ↦ []
  | j, ans :: rest =>
    let Ltail := scatterDescBatch spd E startIdx (j + 1) rest
    match ans, activeOfDfn spd E (startIdx + j) with
    | some wDfn, some u => Function.update Ltail wDfn (u :: Ltail wDfn)
    | _, _ => Ltail

/-- Processing Descendants over `[hi + 1, lastDfn (v(lo))]` (`main.tex:255-256`, `309-316`):
uses fractionally cascaded `D` when `useFC = true`, or direct binary search when `useFC = false`. -/
noncomputable def processDescendants {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (E : Type*)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (isActiveDfn : ℕ → Bool) (lo hi : ℕ) (movingDown : Bool) :
    (ℕ → List ({v : V // v ∈ active} ⊕ E)) × ℕ :=
  if hlo : lo < Fintype.card V then
    let descLo := hi + 1
    let descHi := hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo⟩)
    if hne : descLo ≤ descHi then
      let k := descHi - descLo
      have hik : descLo + k < Fintype.card V := by
        have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨lo, hlo⟩)
        omega
      if useFC then
        let batch := queryDescendantBatch hDFS hld fc isActiveDfn isAllowed lo hi movingDown
          descLo k hik
        (scatterDescBatch spd E descLo 0 batch.1, batch.2)
      else
        processDescendantsDirect spd E isActiveDfn lo hi movingDown descLo (k + 1)
    else (fun _ ↦ [], 0)
  else (fun _ ↦ [], 0)

/-- Full **Algorithm 2 (`ReducedAL`, `main.tex:249-260`, `309-316`)**: populates the reduced
adjacency lists for every `d ∈ [lo, hi]` using Processing Ancestors (including the untraversed
upper part of `ν` when moving down, Remark `main.tex:258-260`) and Processing Descendants, plus
`rg.extraAdj`. -/
@[expose] noncomputable def computeReducedAL {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (ancIntervals : List (ℕ × ℕ)) (lo hi : ℕ) (movingDown : Bool) :
    (ℕ → List ({v : V // v ∈ active} ⊕ E)) × ℕ :=
  let isActiveDfn : ℕ → Bool := fun d ↦
    if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
  let seg := segDfns lo hi movingDown
  let (Lanc, stAnc) := processAncestors spd E ancIntervals seg
  let (Ldesc, stDesc) := processDescendants spd E useFC fc isActiveDfn lo hi movingDown
  (fun d ↦
    let extra := match activeOfDfn spd E d with | some w => rg.extraAdj w | none => []
    Lanc d ++ Ldesc d ++ extra,
   stAnc + stDesc)

end ReducedALDefs

/-! ### Helper Specifications for `activeOfDfn`, `segDfns`, `attachChain`, and `ReducedAL` -/

section ReducedALSpecs

variable {V E : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

@[simp] theorem initRerootState_visited {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) :
    (initRerootState spd E).visited = ∅ := rfl

@[simp] theorem initRerootState_pathRem {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (ν : ℕ) :
    (initRerootState spd E).pathRem ν =
      if ν ∈ spd.nodes then some (ν, spd.hiDfn ν) else none := rfl

@[simp] theorem initRerootState_parent {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (w : {v : V // v ∈ active} ⊕ E) :
    (initRerootState spd E).parent w = none := rfl

@[simp] theorem initRerootState_depth {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (w : {v : V // v ∈ active} ⊕ E) :
    (initRerootState spd E).depth w = 0 := rfl

@[simp] theorem initRerootState_nodeVisits {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (ν : ℕ) :
    (initRerootState spd E).nodeVisits ν = 0 := rfl

@[simp] theorem initRerootState_steps {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) :
    (initRerootState spd E).steps = 0 := rfl

@[simp] theorem initRerootState_segLog {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) :
    (initRerootState spd E).segLog = [] := rfl

theorem activeOfDfn_eq_some_of_mem [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) {d : ℕ}
    (hd : d < Fintype.card V) (hv : hld.vertexOfDfn ⟨d, hd⟩ ∈ active) :
    activeOfDfn spd E d = some (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hv⟩) := by
  unfold activeOfDfn
  simp [hd, hv]

theorem computeReducedAL_list_eq [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (ancIntervals : List (ℕ × ℕ)) (lo hi : ℕ) (movingDown : Bool) (d : ℕ) :
    (computeReducedAL spd rg useFC fc ancIntervals lo hi movingDown).1 d =
      (processAncestors spd E ancIntervals (segDfns lo hi movingDown)).1 d ++
      (processDescendants spd E useFC fc
        (fun d' ↦ if hd : d' < Fintype.card V then
          decide (hld.vertexOfDfn ⟨d', hd⟩ ∈ active) else false)
        lo hi movingDown).1 d ++
      match activeOfDfn spd E d with | some w => rg.extraAdj w | none => [] :=
  rfl

theorem activeOfDfn_eq_some [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) {ν d : ℕ}
    (hν : ν ∈ spd.nodes) (hlo : ν ≤ d) (hhi : d ≤ spd.hiDfn ν) :
    let hd : d < Fintype.card V := lt_of_le_of_lt hhi (spd.hi_lt ν hν)
    activeOfDfn spd E d =
      some (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, spd.mem_active_of_in_node ν hν d hlo hhi hd⟩) := by
  intro hd
  unfold activeOfDfn
  simp [hd, spd.mem_active_of_in_node ν hν d hlo hhi hd]

theorem activeOfDfn_eq_some_of_active [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) (u : {v : V // v ∈ active}) :
    activeOfDfn spd E (hld.dfnVal u.1) = some (Sum.inl u) := by
  unfold activeOfDfn
  have hlt := hld.dfnVal_lt_card u.1
  simp [hlt, hld.vertexOfDfn_dfnVal, u.2]

theorem activeOfDfn_some_inv [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed) {d : ℕ}
    {w : {v : V // v ∈ active} ⊕ E} (h : activeOfDfn spd E d = some w) :
    ∃ (hd : d < Fintype.card V) (hv : hld.vertexOfDfn ⟨d, hd⟩ ∈ active),
      w = Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hv⟩ := by
  unfold activeOfDfn at h
  by_cases hd : d < Fintype.card V
  · simp only [hd, ↓reduceDIte] at h
    by_cases hv : hld.vertexOfDfn ⟨d, hd⟩ ∈ active
    · simp only [hv, ↓reduceDIte, Option.some.injEq] at h
      exact ⟨hd, hv, h.symm⟩
    · simp only [hv, ↓reduceDIte] at h
      exact nomatch h
  · simp only [hd, ↓reduceDIte] at h
    exact nomatch h

theorem mem_segDfns_iff {lo hi d : ℕ} (hle : lo ≤ hi) (movingDown : Bool) :
    d ∈ segDfns lo hi movingDown ↔ lo ≤ d ∧ d ≤ hi := by
  have hup : d ∈ (List.range (hi - lo + 1)).map (fun i ↦ lo + i) ↔ lo ≤ d ∧ d ≤ hi := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi', rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨d - lo, by omega, by omega⟩
  unfold segDfns
  cases movingDown
  · simpa using hup
  · exact hup

theorem nodup_segDfns (lo hi : ℕ) (movingDown : Bool) :
    (segDfns lo hi movingDown).Nodup := by
  unfold segDfns
  have hup : ((List.range (hi - lo + 1)).map (fun i ↦ lo + i)).Nodup :=
    List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range
  cases movingDown
  · simpa using List.nodup_reverse.mpr hup
  · simpa using hup

theorem length_segDfns (lo hi : ℕ) (movingDown : Bool) :
    (segDfns lo hi movingDown).length = hi - lo + 1 := by
  unfold segDfns
  cases movingDown <;> simp

theorem getElem_segDfns {lo hi : ℕ} (hle : lo ≤ hi) (movingDown : Bool)
    (i : ℕ) (hi_lt : i < (segDfns lo hi movingDown).length) :
    (segDfns lo hi movingDown)[i] = if movingDown then lo + i else hi - i := by
  have hi' : i < hi - lo + 1 := by rwa [length_segDfns] at hi_lt
  unfold segDfns
  cases movingDown with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_reverse, List.length_map,
      List.length_range, List.getElem_map, List.getElem_range]
    omega

/-- Exactness and edge-soundness of `queryAncForDfn`. -/
theorem queryAncForDfn_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    {ν d : ℕ} (hν : ν ∈ spd.nodes) (hd_lo : ν ≤ d) (hd_hi : d ≤ spd.hiDfn ν)
    (ivs : List (ℕ × ℕ))
    (hivs : ∀ iv ∈ ivs,
      ∃ μ ∈ spd.nodes, μ ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ spd.hiDfn μ ∧ iv.2 < d) :
    let hd : d < Fintype.card V := lt_of_le_of_lt hd_hi (spd.hi_lt ν hν)
    let wd : {v : V // v ∈ active} ⊕ E :=
      Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, spd.mem_active_of_in_node ν hν d hd_lo hd_hi hd⟩
    let res := queryAncForDfn spd E d ivs
    (res.1.length ≤ ivs.length) ∧
    (∀ u ∈ res.1, rg.G'.Adj wd u) ∧
    (∀ iv ∈ ivs, ∀ aDfn, iv.1 ≤ aDfn → aDfn ≤ iv.2 →
      (ha : aDfn < Fintype.card V) →
      G.Adj (hld.vertexOfDfn ⟨d, hd⟩) (hld.vertexOfDfn ⟨aDfn, ha⟩) →
      isAllowed d aDfn = true →
      ∃ zDfn, iv.1 ≤ zDfn ∧ zDfn ≤ iv.2 ∧
        ∃ (hz : zDfn < Fintype.card V) (hza : hld.vertexOfDfn ⟨zDfn, hz⟩ ∈ active),
          Sum.inl ⟨hld.vertexOfDfn ⟨zDfn, hz⟩, hza⟩ ∈ res.1) := by
  intro hd wd
  induction ivs with
  | nil =>
    simp [queryAncForDfn]
  | cons iv rest ih =>
    rcases iv with ⟨a, b⟩
    obtain ⟨μ, hμ, hμa, hab, hbμ, hbd⟩ := hivs (a, b) (by simp)
    have hrest := ih (fun x hx ↦ hivs x (List.mem_cons_of_mem _ hx))
    set Du := dfnIndexedD hDFS hld ⟨d, hd⟩
    have hDu_eq : Du = ancestorDfnArray G hDFS hld (hld.vertexOfDfn ⟨d, hd⟩) :=
      dfnIndexedD_eq hDFS hld ⟨d, hd⟩
    have hDu_sort : IsSortedArray Du := dfnIndexedD_sorted hDFS hld ⟨d, hd⟩
    have hq := queryRangeOnD_spec hDu_sort (isAllowed d) a b true
    set q := queryRangeOnD Du (isAllowed d) a b true
    have hres_eq : queryAncForDfn spd E d ((a, b) :: rest) =
        match q.1.bind (activeOfDfn spd E) with
        | some w =>
            (w :: (queryAncForDfn spd E d rest).1, q.2 + (queryAncForDfn spd E d rest).2)
        | none =>
            ((queryAncForDfn spd E d rest).1, q.2 + (queryAncForDfn spd E d rest).2) := by
      simp only [queryAncForDfn, hd, ↓reduceDIte]
      cases (queryRangeOnD Du (isAllowed d) a b true).1.bind (activeOfDfn spd E) <;> rfl
    rw [hres_eq]
    have hq1_spec : ∀ zDfn, q.1 = some zDfn →
        ∃ (hza : a ≤ zDfn) (hzb : zDfn ≤ b) (hz : zDfn < Fintype.card V),
          rg.G'.Adj wd
            (Sum.inl ⟨hld.vertexOfDfn ⟨zDfn, hz⟩,
              spd.mem_active_of_in_node μ hμ zDfn (le_trans hμa hza) (le_trans hzb hbμ) hz⟩) := by
      intro zDfn hqz
      have hspec := hq.1
      rw [hqz] at hspec
      obtain ⟨⟨k, hk, hdk⟩, hza, hzb, hall, _⟩ := hspec
      have hz_lt : zDfn < Fintype.card V := lt_of_le_of_lt (le_trans hzb hbμ) (spd.hi_lt μ hμ)
      have hmem_d : zDfn ∈ (ancestorDfnArray G hDFS hld (hld.vertexOfDfn ⟨d, hd⟩)).toList := by
        rw [← hDu_eq, ← hdk, ← Array.getElem_toList]
        exact List.getElem_mem (by simpa using hk)
      obtain ⟨_, hadj, _⟩ := (mem_ancestorDfnArray_iff hDFS hld _ zDfn).mp hmem_d
      refine ⟨hza, hzb, hz_lt, rg.orig_adj_of_allowed _ _ hadj ?_⟩
      simpa [hld.dfnVal_vertexOfDfn] using hall
    refine ⟨?_, ?_, ?_⟩
    · cases hm : q.1.bind (activeOfDfn spd E) with
      | none => dsimp only; have := hrest.1; simp; omega
      | some w => dsimp only; have := hrest.1; simp; omega
    · intro u hu
      cases hq1 : q.1 with
      | none =>
        simp only [hq1, Option.bind_none] at hu
        exact hrest.2.1 u hu
      | some zDfn =>
        obtain ⟨hza, hzb, hz_lt, hadj⟩ := hq1_spec zDfn hq1
        have hact := activeOfDfn_eq_some (E := E) spd hμ (le_trans hμa hza) (le_trans hzb hbμ)
        simp only [hq1, Option.bind_some, hact, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact hadj
        · exact hrest.2.1 u hu'
    · intro iv' hiv' aDfn ha1 ha2 ha_lt hadj hall
      rcases List.mem_cons.mp hiv' with rfl | hiv_rest
      · have ha_anc : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨aDfn, ha_lt⟩)
            (hld.vertexOfDfn ⟨d, hd⟩) := by
          rcases (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2 _ _ hadj with h1 | h2
          · exfalso
            have hle := ((hld.dfn_subtree_iff _ _).mp h1).1
            rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at hle
            dsimp only at hle; omega
          · exact h2
        have hmem_a : aDfn ∈ Du.toList := by
          rw [hDu_eq, mem_ancestorDfnArray_iff]
          exact ⟨ha_lt, hadj, ha_anc⟩
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_a
        have hk' : k < Du.size := by simpa using hk
        have hget' : Du[k]'hk' = aDfn := by simpa using hget
        cases hq1 : q.1 with
        | none =>
          have hspec := hq.1
          rw [hq1] at hspec
          have hf := hspec k hk' (by rw [hget']; exact ha1) (by rw [hget']; exact ha2)
          rw [hget', hall] at hf
          exact Bool.noConfusion hf
        | some zDfn =>
          obtain ⟨hza, hzb, hz_lt, _⟩ := hq1_spec zDfn hq1
          have hact := activeOfDfn_eq_some (E := E) spd hμ (le_trans hμa hza) (le_trans hzb hbμ)
          refine ⟨zDfn, hza, hzb, hz_lt,
            spd.mem_active_of_in_node μ hμ zDfn (by omega) (by omega) hz_lt, ?_⟩
          simp only [Option.bind_some, hact, List.mem_cons, true_or]
      · obtain ⟨zDfn, hz1, hz2, hz_lt, hza, hmem⟩ :=
          hrest.2.2 iv' hiv_rest aDfn ha1 ha2 ha_lt hadj hall
        refine ⟨zDfn, hz1, hz2, hz_lt, hza, ?_⟩
        cases hm : q.1.bind (activeOfDfn spd E) with
        | none => exact hmem
        | some w => exact List.mem_cons_of_mem w hmem

theorem processAncestors_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    {ν lo hi : ℕ} (hν : ν ∈ spd.nodes) (hlo : ν ≤ lo) (hhi : hi ≤ spd.hiDfn ν)
    (ancIntervals : List (ℕ × ℕ))
    (hanc : ∀ iv ∈ ancIntervals,
      ∃ μ ∈ spd.nodes, μ ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ spd.hiDfn μ ∧ iv.2 < lo)
    (ds : List ℕ) (hds_in : ∀ d ∈ ds, lo ≤ d ∧ d ≤ hi) (hds_nodup : ds.Nodup) :
    let res := processAncestors spd E ancIntervals ds
    (∀ d, (res.1 d).length ≤ if d ∈ ds then ancIntervals.length else 0) ∧
    (∀ d (hd : d < Fintype.card V) (hda : hld.vertexOfDfn ⟨d, hd⟩ ∈ active),
      ∀ u ∈ res.1 d, rg.G'.Adj (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hda⟩) u) ∧
    (∀ d ∈ ds, ∀ (hd : d < Fintype.card V), ∀ iv ∈ ancIntervals,
      ∀ aDfn, iv.1 ≤ aDfn → aDfn ≤ iv.2 → (ha : aDfn < Fintype.card V) →
      G.Adj (hld.vertexOfDfn ⟨d, hd⟩) (hld.vertexOfDfn ⟨aDfn, ha⟩) →
      isAllowed d aDfn = true →
      ∃ zDfn, iv.1 ≤ zDfn ∧ zDfn ≤ iv.2 ∧
        ∃ (hz : zDfn < Fintype.card V) (hza : hld.vertexOfDfn ⟨zDfn, hz⟩ ∈ active),
          Sum.inl ⟨hld.vertexOfDfn ⟨zDfn, hz⟩, hza⟩ ∈ res.1 d) := by
  induction ds with
  | nil =>
    simp [processAncestors]
  | cons d rest ih =>
    rw [List.nodup_cons] at hds_nodup
    obtain ⟨hd_lo, hd_hi⟩ := hds_in d (by simp)
    have hrest := ih (fun x hx ↦ hds_in x (List.mem_cons_of_mem _ hx)) hds_nodup.2
    have hq := queryAncForDfn_spec (E := E) spd rg hν (le_trans hlo hd_lo) (le_trans hd_hi hhi)
      ancIntervals (fun iv hiv ↦ by
        obtain ⟨μ, h1, h2, h3, h4, h5⟩ := hanc iv hiv
        exact ⟨μ, h1, h2, h3, h4, by omega⟩)
    have hres_empty : (processAncestors spd E ancIntervals rest).1 d = [] := by
      have hlen := hrest.1 d
      simp only [hds_nodup.1, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact hlen
    dsimp only [processAncestors]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hxd : x = d
      · subst hxd
        simp only [Function.update_self, hres_empty, List.append_nil, List.mem_cons, true_or,
          ↓reduceIte]
        exact hq.1
      · simp only [Function.update_of_ne hxd, List.mem_cons, hxd, false_or]
        exact hrest.1 x
    · intro x hx hxa u hu
      by_cases hxd : x = d
      · subst hxd
        simp only [Function.update_self, hres_empty, List.append_nil] at hu
        exact hq.2.1 u hu
      · simp only [Function.update_of_ne hxd] at hu
        exact hrest.2.1 x hx hxa u hu
    · intro x hx hx_lt iv hiv aDfn ha1 ha2 ha_lt hadj hall
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [Function.update_self, hres_empty, List.append_nil]
        exact hq.2.2 iv hiv aDfn ha1 ha2 ha_lt hadj hall
      · have hxd : x ≠ d := fun hEq ↦ hds_nodup.1 (hEq ▸ hx')
        simp only [Function.update_of_ne hxd]
        exact hrest.2.2 x hx' hx_lt iv hiv aDfn ha1 ha2 ha_lt hadj hall

theorem scatterDescBatch_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (startIdx : ℕ) (off : ℕ) (ansList : List (Option ℕ)) :
    let L := scatterDescBatch spd E startIdx off ansList
    (∀ wDfn u, u ∈ L wDfn ↔
      ∃ (j : ℕ) (hj : j < ansList.length),
        ansList[j] = some wDfn ∧ activeOfDfn spd E (startIdx + (off + j)) = some u) ∧
    (∑ wDfn ∈ Finset.range (Fintype.card V), (L wDfn).length ≤ ansList.length) := by
  induction ansList generalizing off with
  | nil =>
    simp [scatterDescBatch]
  | cons a rest ih =>
    obtain ⟨hmem_tail, hsum_tail⟩ := ih (off + 1)
    dsimp only [scatterDescBatch]
    cases ha : a with
    | none =>
      refine ⟨fun wDfn u ↦ ?_, by simpa using Nat.le_succ_of_le hsum_tail⟩
      rw [hmem_tail wDfn u]
      constructor
      · rintro ⟨j, hj, hj_eq, hact⟩
        refine ⟨j + 1, by simp; omega, by simpa using hj_eq, ?_⟩
        have hEq : off + (j + 1) = off + 1 + j := by omega
        simpa [hEq] using hact
      · rintro ⟨j, hj, hj_eq, hact⟩
        cases j with
        | zero => simp at hj_eq
        | succ j' =>
          have hEq : off + (j' + 1) = off + 1 + j' := by omega
          exact ⟨j', by simp at hj; omega, by simpa using hj_eq, by simpa [hEq] using hact⟩
    | some wd =>
      cases hact0 : activeOfDfn spd E (startIdx + off) with
      | none =>
        refine ⟨fun wDfn u ↦ ?_, by simpa using Nat.le_succ_of_le hsum_tail⟩
        rw [hmem_tail wDfn u]
        constructor
        · rintro ⟨j, hj, hj_eq, hact⟩
          refine ⟨j + 1, by simp; omega, by simpa using hj_eq, ?_⟩
          have hEq : off + (j + 1) = off + 1 + j := by omega
          simpa [hEq] using hact
        · rintro ⟨j, hj, hj_eq, hact⟩
          cases j with
          | zero =>
            simp only [add_zero, hact0] at hact
            exact nomatch hact
          | succ j' =>
            have hEq : off + (j' + 1) = off + 1 + j' := by omega
            exact ⟨j', by simp at hj; omega, by simpa using hj_eq, by simpa [hEq] using hact⟩
      | some u0 =>
        refine ⟨fun wDfn u ↦ ?_, ?_⟩
        · by_cases hw : wDfn = wd
          · subst hw
            simp only [Function.update_self, List.mem_cons, hmem_tail]
            constructor
            · rintro (rfl | ⟨j, hj, hj_eq, hact⟩)
              · exact ⟨0, by simp, rfl, by simpa using hact0⟩
              · refine ⟨j + 1, by simp; omega, by simpa using hj_eq, ?_⟩
                have hEq : off + (j + 1) = off + 1 + j := by omega
                simpa [hEq] using hact
            · rintro ⟨j, hj, hj_eq, hact⟩
              cases j with
              | zero =>
                simp only [add_zero, hact0, Option.some.injEq] at hact
                exact Or.inl hact.symm
              | succ j' =>
                have hEq : off + (j' + 1) = off + 1 + j' := by omega
                exact Or.inr ⟨j', by simp at hj; omega, by simpa using hj_eq,
                  by simpa [hEq] using hact⟩
          · simp only [Function.update_of_ne hw, hmem_tail]
            constructor
            · rintro ⟨j, hj, hj_eq, hact⟩
              refine ⟨j + 1, by simp; omega, by simpa using hj_eq, ?_⟩
              have hEq : off + (j + 1) = off + 1 + j := by omega
              simpa [hEq] using hact
            · rintro ⟨j, hj, hj_eq, hact⟩
              cases j with
              | zero =>
                simp only [List.getElem_cons_zero, Option.some.injEq] at hj_eq
                exact (hw hj_eq.symm).elim
              | succ j' =>
                have hEq : off + (j' + 1) = off + 1 + j' := by omega
                exact ⟨j', by simp at hj; omega, by simpa using hj_eq, by simpa [hEq] using hact⟩
        · by_cases hwd_lt : wd < Fintype.card V
          · have hmem : wd ∈ Finset.range (Fintype.card V) := Finset.mem_range.mpr hwd_lt
            have hsum_upd :
                (∑ wDfn ∈ Finset.range (Fintype.card V),
                  (Function.update (scatterDescBatch spd E startIdx (off + 1) rest) wd
                    (u0 :: scatterDescBatch spd E startIdx (off + 1) rest wd) wDfn).length) =
                (∑ wDfn ∈ Finset.range (Fintype.card V),
                  (scatterDescBatch spd E startIdx (off + 1) rest wDfn).length) + 1 := by
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              simp only [Function.update_self, List.length_cons]
              have heq :
                  (∑ x ∈ (Finset.range (Fintype.card V)).erase wd,
                    (Function.update (scatterDescBatch spd E startIdx (off + 1) rest) wd
                      (u0 :: scatterDescBatch spd E startIdx (off + 1) rest wd) x).length) =
                  (∑ x ∈ (Finset.range (Fintype.card V)).erase wd,
                    (scatterDescBatch spd E startIdx (off + 1) rest x).length) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
              rw [heq]; omega
            rw [hsum_upd, List.length_cons]; omega
          · have heq :
                (∑ wDfn ∈ Finset.range (Fintype.card V),
                  (Function.update (scatterDescBatch spd E startIdx (off + 1) rest) wd
                    (u0 :: scatterDescBatch spd E startIdx (off + 1) rest wd) wDfn).length) =
                (∑ wDfn ∈ Finset.range (Fintype.card V),
                  (scatterDescBatch spd E startIdx (off + 1) rest wDfn).length) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hne : x ≠ wd := by rw [Finset.mem_range] at hx; omega
              rw [Function.update_of_ne hne]
            rw [heq, List.length_cons]; omega

theorem processDescendantsDirect_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    {ν lo hi : ℕ} (hν : ν ∈ spd.nodes) (hhi : hi ≤ spd.hiDfn ν)
    (movingDown : Bool) (descLo len : ℕ) (hlen : descLo + len ≤ Fintype.card V) :
    let isActiveDfn : ℕ → Bool := fun d ↦
      if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
    let res := processDescendantsDirect spd E isActiveDfn lo hi movingDown descLo len
    (∀ d (hd : d < Fintype.card V) (hda : hld.vertexOfDfn ⟨d, hd⟩ ∈ active),
      ∀ u ∈ res.1 d, rg.G'.Adj (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hda⟩) u) ∧
    (∑ d ∈ Finset.range (Fintype.card V), (res.1 d).length ≤ len) ∧
    (∀ uDfn, descLo ≤ uDfn → uDfn < descLo + len →
      (hu : uDfn < Fintype.card V) → (hua : hld.vertexOfDfn ⟨uDfn, hu⟩ ∈ active) →
      ∀ wDfn, lo ≤ wDfn → wDfn ≤ hi → (hw : wDfn < Fintype.card V) →
      G.Adj (hld.vertexOfDfn ⟨uDfn, hu⟩) (hld.vertexOfDfn ⟨wDfn, hw⟩) →
      hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨wDfn, hw⟩) (hld.vertexOfDfn ⟨uDfn, hu⟩) →
      isAllowed uDfn wDfn = true →
      ∃ wBest, lo ≤ wBest ∧ wBest ≤ hi ∧
        (if movingDown then wDfn ≤ wBest else wBest ≤ wDfn) ∧
        Sum.inl ⟨hld.vertexOfDfn ⟨uDfn, hu⟩, hua⟩ ∈ res.1 wBest) := by
  intro isActiveDfn
  induction len generalizing descLo with
  | zero =>
    simp only [processDescendantsDirect, List.length_nil, Finset.sum_const_zero, le_rfl,
      add_zero, true_and]
    exact ⟨fun _ _ _ _ h ↦ (List.not_mem_nil h).elim, fun _ h1 h2 ↦ by omega⟩
  | succ len ih =>
    have hd_lt : descLo < Fintype.card V := by omega
    obtain ⟨hadj_t, hsum_t, hcov_t⟩ := ih (descLo + 1) (by omega)
    set Du := dfnIndexedD hDFS hld ⟨descLo, hd_lt⟩
    have hDu_eq : Du = ancestorDfnArray G hDFS hld (hld.vertexOfDfn ⟨descLo, hd_lt⟩) :=
      dfnIndexedD_eq hDFS hld ⟨descLo, hd_lt⟩
    have hq := queryRangeOnD_spec (dfnIndexedD_sorted hDFS hld ⟨descLo, hd_lt⟩)
      (isAllowed descLo) lo hi movingDown
    dsimp only [processDescendantsDirect]
    cases hact_b : isActiveDfn descLo with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨hadj_t, Nat.le_succ_of_le hsum_t,
        fun uDfn hu1 hu2 hu hua wDfn hw1 hw2 hw hadj hanc hall ↦ ?_⟩
      by_cases hEq : uDfn = descLo
      · subst hEq
        simp only [isActiveDfn, hd_lt, ↓reduceDIte, decide_eq_false_iff_not] at hact_b
        exact (hact_b hua).elim
      · exact hcov_t uDfn (by omega) (by omega) hu hua wDfn hw1 hw2 hw hadj hanc hall
    | true =>
      have hv_act : hld.vertexOfDfn ⟨descLo, hd_lt⟩ ∈ active := by
        simpa [isActiveDfn, hd_lt] using hact_b
      have hact_some : activeOfDfn spd E descLo =
          some (Sum.inl ⟨hld.vertexOfDfn ⟨descLo, hd_lt⟩, hv_act⟩) := by
        simp [activeOfDfn, hd_lt, hv_act]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd_lt, ↓reduceDIte, hact_some]
      cases hq1 : (queryRangeOnD Du (isAllowed descLo) lo hi movingDown).1 with
      | none =>
        refine ⟨hadj_t, Nat.le_succ_of_le hsum_t,
          fun uDfn hu1 hu2 hu hua wDfn hw1 hw2 hw hadj hanc hall ↦ ?_⟩
        by_cases hEq : uDfn = descLo
        · subst hEq
          have hmem : wDfn ∈ Du.toList := by
            rw [hDu_eq, mem_ancestorDfnArray_iff]
            exact ⟨hw, hadj, hanc⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
          have hk' : k < Du.size := by simpa using hk
          have hget' : Du[k]'hk' = wDfn := by simpa using hget
          have hspec := hq.1; rw [hq1] at hspec
          have hf := hspec k hk' (by rw [hget']; exact hw1) (by rw [hget']; exact hw2)
          rw [hget', hall] at hf
          exact Bool.noConfusion hf
        · exact hcov_t uDfn (by omega) (by omega) hu hua wDfn hw1 hw2 hw hadj hanc hall
      | some wBest =>
        have hspec := hq.1; rw [hq1] at hspec
        obtain ⟨⟨k0, hk0, hdk0⟩, hwB_lo, hwB_hi, hallB, hextB⟩ := hspec
        have hwB_lt : wBest < Fintype.card V :=
          lt_of_le_of_lt (le_trans hwB_hi hhi) (spd.hi_lt ν hν)
        have hmemB : wBest ∈
            (ancestorDfnArray G hDFS hld (hld.vertexOfDfn ⟨descLo, hd_lt⟩)).toList := by
          rw [← hDu_eq, ← hdk0, ← Array.getElem_toList]
          exact List.getElem_mem (by simpa using hk0)
        obtain ⟨_, hadjB, _⟩ := (mem_ancestorDfnArray_iff hDFS hld _ wBest).mp hmemB
        have hadj_G' : ∀ hwa,
            rg.G'.Adj (Sum.inl ⟨hld.vertexOfDfn ⟨wBest, hwB_lt⟩, hwa⟩)
              (Sum.inl ⟨hld.vertexOfDfn ⟨descLo, hd_lt⟩, hv_act⟩) := by
          intro hwa
          exact (rg.orig_adj_of_allowed _ _ hadjB
            (by simpa [hld.dfnVal_vertexOfDfn] using hallB)).symm
        refine ⟨?_, ?_, ?_⟩
        · intro d hd hda u hu
          by_cases hdw : d = wBest
          · subst hdw
            simp only [Function.update_self, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact hadj_G' hda
            · exact hadj_t d hd hda u hu'
          · simp only [Function.update_of_ne hdw] at hu
            exact hadj_t d hd hda u hu
        · have hmem : wBest ∈ Finset.range (Fintype.card V) := Finset.mem_range.mpr hwB_lt
          set Ltail :=
            (processDescendantsDirect spd E isActiveDfn lo hi movingDown (descLo + 1) len).1
          have hsum_upd :
              (∑ d ∈ Finset.range (Fintype.card V),
                (Function.update Ltail wBest
                  (Sum.inl ⟨hld.vertexOfDfn ⟨descLo, hd_lt⟩, hv_act⟩ :: Ltail wBest) d).length) =
              (∑ d ∈ Finset.range (Fintype.card V), (Ltail d).length) + 1 := by
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
            simp only [Function.update_self, List.length_cons]
            have heq :
                (∑ x ∈ (Finset.range (Fintype.card V)).erase wBest,
                  (Function.update Ltail wBest
                    (Sum.inl ⟨hld.vertexOfDfn ⟨descLo, hd_lt⟩, hv_act⟩ ::
                      Ltail wBest) x).length) =
                (∑ x ∈ (Finset.range (Fintype.card V)).erase wBest, (Ltail x).length) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
            rw [heq]; omega
          rw [hsum_upd]; omega
        · intro uDfn hu1 hu2 hu hua wDfn hw1 hw2 hw hadj hanc hall
          by_cases hEq : uDfn = descLo
          · subst hEq
            have hmem : wDfn ∈ Du.toList := by
              rw [hDu_eq, mem_ancestorDfnArray_iff]
              exact ⟨hw, hadj, hanc⟩
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
            have hk' : k < Du.size := by simpa using hk
            have hget' : Du[k]'hk' = wDfn := by simpa using hget
            have hcmp := hextB k hk' (by rw [hget']; exact hw1) (by rw [hget']; exact hw2)
              (by rw [hget']; exact hall)
            rw [hget'] at hcmp
            exact ⟨wBest, hwB_lo, hwB_hi, hcmp, by simp⟩
          · obtain ⟨wB, h1, h2, h3, h4⟩ :=
              hcov_t uDfn (by omega) (by omega) hu hua wDfn hw1 hw2 hw hadj hanc hall
            refine ⟨wB, h1, h2, h3, ?_⟩
            by_cases hdw : wB = wBest
            · subst hdw; simp [h4]
            · simp [Function.update_of_ne hdw, h4]

theorem processDescendants_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool)
    {ν lo hi : ℕ} (hν : ν ∈ spd.nodes) (hle : lo ≤ hi) (hhi : hi ≤ spd.hiDfn ν)
    (movingDown : Bool) :
    let isActiveDfn : ℕ → Bool := fun d ↦
      if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
    let fc := (buildCascadedD hDFS hld).1
    let res := processDescendants spd E useFC fc isActiveDfn lo hi movingDown
    let hlo_lt : lo < Fintype.card V := lt_of_le_of_lt (le_trans hle hhi) (spd.hi_lt ν hν)
    (∀ d (hd : d < Fintype.card V) (hda : hld.vertexOfDfn ⟨d, hd⟩ ∈ active),
      ∀ u ∈ res.1 d, rg.G'.Adj (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hda⟩) u) ∧
    (∑ d ∈ Finset.range (Fintype.card V), (res.1 d).length ≤
      hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo_lt⟩) + 1 - (hi + 1)) ∧
    (∀ uDfn, hi + 1 ≤ uDfn → uDfn ≤ hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo_lt⟩) →
      (hu : uDfn < Fintype.card V) → (hua : hld.vertexOfDfn ⟨uDfn, hu⟩ ∈ active) →
      ∀ wDfn, lo ≤ wDfn → wDfn ≤ hi → (hw : wDfn < Fintype.card V) →
      G.Adj (hld.vertexOfDfn ⟨uDfn, hu⟩) (hld.vertexOfDfn ⟨wDfn, hw⟩) →
      hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨wDfn, hw⟩) (hld.vertexOfDfn ⟨uDfn, hu⟩) →
      isAllowed uDfn wDfn = true →
      ∃ wBest, lo ≤ wBest ∧ wBest ≤ hi ∧
        (if movingDown then wDfn ≤ wBest else wBest ≤ wDfn) ∧
        Sum.inl ⟨hld.vertexOfDfn ⟨uDfn, hu⟩, hua⟩ ∈ res.1 wBest) := by
  intro isActiveDfn fc
  have hlo_lt : lo < Fintype.card V := lt_of_le_of_lt (le_trans hle hhi) (spd.hi_lt ν hν)
  set descLo := hi + 1
  set descHi := hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo_lt⟩)
  unfold processDescendants
  simp only [hlo_lt, ↓reduceDIte]
  by_cases hne : descLo ≤ descHi
  · simp only [descLo, descHi] at hne
    simp only [hne, ↓reduceDIte]
    cases useFC with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlen_le : hi + 1 + (descHi - (hi + 1) + 1) ≤ Fintype.card V := by
        have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨lo, hlo_lt⟩)
        omega
      obtain ⟨h1, h2, h3⟩ := processDescendantsDirect_spec spd rg hν hhi movingDown
        (hi + 1) (descHi - (hi + 1) + 1) hlen_le
      refine ⟨h1, by convert h2 using 1; omega,
        fun uDfn hu1 hu2 hu hua wDfn hw1 hw2 hw hadj hanc hall ↦ ?_⟩
      exact h3 uDfn hu1 (by omega) hu hua wDfn hw1 hw2 hw hadj hanc hall
    | true =>
      classical
      simp only [↓reduceIte]
      set k := descHi - (hi + 1)
      have hik : hi + 1 + k < Fintype.card V := by
        have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨lo, hlo_lt⟩)
        omega
      obtain ⟨hblen, hbspec, _⟩ := queryDescendantBatch_spec hDFS hld isActiveDfn isAllowed
        lo hi movingDown (hi + 1) k hik
      set batch := queryDescendantBatch hDFS hld fc isActiveDfn isAllowed lo hi movingDown
        (hi + 1) k hik
      obtain ⟨hscat_mem, hscat_sum⟩ := scatterDescBatch_spec (E := E) spd (hi + 1) 0 batch.1
      refine ⟨?_, ?_, ?_⟩
      · intro d hd hda u hu
        obtain ⟨j, hj, hj_eq, hact⟩ := (hscat_mem d u).mp hu
        have hjk : j ≤ k := by omega
        have hj_spec := hbspec j hjk hj
        obtain ⟨hu_lt, hva, rfl⟩ := activeOfDfn_some_inv spd hact
        have hact_t : isActiveDfn (hi + 1 + j) = true := by
          have hEq : hi + 1 + (0 + j) = hi + 1 + j := by omega
          simp only [isActiveDfn, show hi + 1 + j < Fintype.card V by omega, ↓reduceDIte,
            decide_eq_true_eq]
          simpa [hEq] using hva
        simp only [hact_t, ↓reduceIte, hj_eq] at hj_spec
        obtain ⟨⟨t0, ht0, hdt0⟩, _, _, hall, _⟩ := hj_spec
        have hmem_d : d ∈
            (ancestorDfnArray G hDFS hld (hld.vertexOfDfn ⟨hi + 1 + j, by omega⟩)).toList := by
          rw [← dfnIndexedD_eq, ← hdt0, ← Array.getElem_toList]
          exact List.getElem_mem (by simpa using ht0)
        obtain ⟨_, hadj, _⟩ := (mem_ancestorDfnArray_iff hDFS hld _ d).mp hmem_d
        have hEq0 : hi + 1 + (0 + j) = hi + 1 + j := by omega
        have hveq : hld.vertexOfDfn ⟨hi + 1 + (0 + j), hu_lt⟩ =
            hld.vertexOfDfn ⟨hi + 1 + j, by omega⟩ := by
          congr 1; exact Fin.ext hEq0
        have hadj' : rg.G'.Adj (Sum.inl ⟨hld.vertexOfDfn ⟨hi + 1 + (0 + j), hu_lt⟩, hva⟩)
            (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, hda⟩) := by
          apply rg.orig_adj_of_allowed
          · change G.Adj (hld.vertexOfDfn ⟨hi + 1 + (0 + j), hu_lt⟩) _
            rw [hveq]; exact hadj
          · rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]; simpa [hEq0] using hall
        exact hadj'.symm
      · calc ∑ d ∈ Finset.range (Fintype.card V),
              (scatterDescBatch spd E (hi + 1) 0 batch.1 d).length
            ≤ batch.1.length := hscat_sum
          _ = k + 1 := hblen
          _ = descHi + 1 - (hi + 1) := by omega
      · intro uDfn hu1 hu2 hu hua wDfn hw1 hw2 hw hadj hanc hall
        set j := uDfn - (hi + 1)
        have hjk : j ≤ k := by omega
        have hj_lt : j < batch.1.length := by omega
        have hEq_u : hi + 1 + j = uDfn := by omega
        have hact_t : isActiveDfn (hi + 1 + j) = true := by
          simp only [isActiveDfn, show hi + 1 + j < Fintype.card V by omega, ↓reduceDIte,
            decide_eq_true_eq]
          simpa [hEq_u] using hua
        have hj_spec := hbspec j hjk hj_lt
        simp only [hact_t, ↓reduceIte] at hj_spec
        set Du := dfnIndexedD hDFS hld ⟨hi + 1 + j, by omega⟩
        have hmem_w : wDfn ∈ Du.toList := by
          dsimp only [Du]
          rw [dfnIndexedD_eq, mem_ancestorDfnArray_iff]
          have hveq : hld.vertexOfDfn ⟨hi + 1 + j, by omega⟩ = hld.vertexOfDfn ⟨uDfn, hu⟩ := by
            congr 1; exact Fin.ext hEq_u
          exact ⟨hw, hveq ▸ hadj, hveq ▸ hanc⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_w
        have hidx' : idx < Du.size := by simpa using hidx
        have hget' : Du[idx]'hidx' = wDfn := by simpa using hget
        cases hbj : batch.1[j] with
        | none =>
          rw [hbj] at hj_spec
          have hf := hj_spec idx hidx' (by omega) (by omega)
          rw [hget', hEq_u, hall] at hf
          exact Bool.noConfusion hf
        | some wBest =>
          rw [hbj] at hj_spec
          obtain ⟨_, hwB_lo, hwB_hi, _, hext⟩ := hj_spec
          have hcmp := hext idx hidx' (by omega) (by omega) (by rw [hget', hEq_u]; exact hall)
          rw [hget'] at hcmp
          refine ⟨wBest, hwB_lo, hwB_hi, hcmp, (hscat_mem wBest _).mpr ⟨j, hj_lt, hbj, ?_⟩⟩
          have hEq0 : hi + 1 + (0 + j) = uDfn := by omega
          rw [hEq0]
          simp [activeOfDfn, hu, hua]
  · simp only [descLo, descHi] at hne
    simp only [hne, ↓reduceDIte, List.length_nil, Finset.sum_const_zero, Nat.zero_le, true_and]
    exact ⟨fun _ _ _ _ h ↦ (List.not_mem_nil h).elim, fun _ h1 h2 ↦ by omega⟩

theorem attachChain_spec {W : Type*} [DecidableEq W] {G' : SimpleGraph W}
    (xs : List W) (hnd : xs.Nodup) (par : Option W) (dep : ℕ) (st : RerootState W)
    (hdisj : ∀ w ∈ xs, w ∉ st.visited)
    (hpar_adj : ∀ p, par = some p → ∀ hne : xs ≠ [],
      G'.Adj p (xs.head hne) ∧ p ∈ st.visited ∧ dep = st.depth p + 1)
    (hchain_adj : ∀ i (hi : i + 1 < xs.length), G'.Adj xs[i] xs[i + 1])
    (hpar_old : ∀ w p, st.parent w = some p →
      G'.Adj p w ∧ w ∈ st.visited ∧ p ∈ st.visited ∧ st.depth w = st.depth p + 1)
    (hunvis_old : ∀ w, w ∉ st.visited → st.parent w = none) :
    let st' := attachChain xs par dep st
    st'.visited = st.visited ∪ xs.toFinset ∧
    st'.pathRem = st.pathRem ∧
    st'.nodeVisits = st.nodeVisits ∧
    st'.segLog = st.segLog ∧
    st'.steps = st.steps + xs.length ∧
    (∀ w ∈ st.visited, st'.parent w = st.parent w ∧ st'.depth w = st.depth w) ∧
    (∀ w, w ∉ st'.visited → st'.parent w = none) ∧
    (∀ w p, st'.parent w = some p →
      G'.Adj p w ∧ w ∈ st'.visited ∧ p ∈ st'.visited ∧ st'.depth w = st'.depth p + 1) ∧
    (∀ (hne : xs ≠ []), st'.parent (xs.head hne) = par) ∧
    (∀ i (hi : i + 1 < xs.length), st'.parent xs[i + 1] = some xs[i]) ∧
    (∀ i (hi : i < xs.length), ∀ j (hj : j < xs.length), i ≤ j →
      ParentAnc st'.parent xs[i] xs[j]) := by
  induction xs generalizing par dep st with
  | nil =>
    refine ⟨by simp [attachChain], rfl, rfl, rfl, by simp [attachChain],
      fun _ _ ↦ ⟨rfl, rfl⟩, hunvis_old, hpar_old,
      fun h ↦ (h rfl).elim, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx_not : x ∉ st.visited := hdisj x (by simp)
    let st1 : RerootState W :=
      { st with
        visited := insert x st.visited
        parent := Function.update st.parent x par
        depth := Function.update st.depth x dep
        steps := st.steps + 1 }
    have hpar_old1 : ∀ w p, st1.parent w = some p →
        G'.Adj p w ∧ w ∈ st1.visited ∧ p ∈ st1.visited ∧ st1.depth w = st1.depth p + 1 := by
      intro w p hwp
      by_cases hwx : w = x
      · subst hwx
        simp only [st1, Function.update_self] at hwp
        obtain ⟨hadj, hp_vis, hdep⟩ := hpar_adj p hwp (List.cons_ne_nil w rest)
        have hpw : p ≠ w := fun hEq ↦ hx_not (hEq ▸ hp_vis)
        refine ⟨hadj, Finset.mem_insert_self w _, Finset.mem_insert_of_mem hp_vis, ?_⟩
        simp [st1, Function.update_of_ne hpw, hdep]
      · simp only [st1, Function.update_of_ne hwx] at hwp
        obtain ⟨hadj, hw_vis, hp_vis, hdep⟩ := hpar_old w p hwp
        have hpx : p ≠ x := fun hEq ↦ hx_not (hEq ▸ hp_vis)
        refine ⟨hadj, Finset.mem_insert_of_mem hw_vis, Finset.mem_insert_of_mem hp_vis, ?_⟩
        simp [st1, Function.update_of_ne hwx, Function.update_of_ne hpx, hdep]
    have hrec := ih hnd.2 (some x) (dep + 1) st1
      (fun w hw ↦ by
        simp only [st1, Finset.mem_insert, not_or]
        exact ⟨fun hEq ↦ hnd.1 (hEq ▸ hw), hdisj w (List.mem_cons_of_mem x hw)⟩)
      (fun p hp hne ↦ by
        have hpx : p = x := (Option.some.inj hp).symm
        subst hpx
        refine ⟨?_, Finset.mem_insert_self p _, by simp [st1]⟩
        have h0 := hchain_adj 0
          (by cases rest with | nil => exact (hne rfl).elim | cons _ _ => simp)
        cases rest with
        | nil => exact (hne rfl).elim
        | cons y ys => simpa using h0)
      (fun i hi ↦ hchain_adj (i + 1) (by simpa using hi))
      hpar_old1
      (fun w hw ↦ by
        simp only [st1, Finset.mem_insert, not_or] at hw
        simp [st1, Function.update_of_ne hw.1, hunvis_old w hw.2])
    obtain ⟨hvis, hpr, hnv, hlog, hst, hagr, hunv, hpar', hhead', hstep', hanc'⟩ := hrec
    dsimp only [attachChain]
    refine ⟨?_, hpr, hnv, hlog, by rw [hst]; simp [st1]; omega, ?_, hunv, hpar', ?_, ?_, ?_⟩
    · rw [hvis]; ext w; simp only [st1, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        List.mem_cons]; tauto
    · intro w hw
      have hwx : w ≠ x := fun hEq ↦ hx_not (hEq ▸ hw)
      have ⟨h1, h2⟩ := hagr w (Finset.mem_insert_of_mem hw)
      exact ⟨by simpa [st1, Function.update_of_ne hwx] using h1,
        by simpa [st1, Function.update_of_ne hwx] using h2⟩
    · intro _
      have ⟨h1, _⟩ := hagr x (Finset.mem_insert_self x _)
      simpa [st1] using h1
    · intro i hi
      cases i with
      | zero =>
        cases rest with
        | nil => simp at hi
        | cons y ys => simpa using hhead' (List.cons_ne_nil y ys)
      | succ i' =>
        simpa using hstep' i' (by simpa using hi)
    · intro i hi j hj hij
      cases i with
      | zero =>
        cases j with
        | zero => exact ParentAnc.refl x
        | succ j' =>
          cases rest with
          | nil => simp at hj
          | cons y ys =>
            have hxy : (attachChain (y :: ys) (some x) (dep + 1) st1).parent y = some x :=
              hhead' (List.cons_ne_nil y ys)
            have hyj : ParentAnc (attachChain (y :: ys) (some x) (dep + 1) st1).parent y
                ((y :: ys)[j']'(by simpa using hj)) :=
              hanc' 0 (by simp) j' (by simpa using hj) (Nat.zero_le _)
            exact parentAnc_trans (ParentAnc.step hxy (ParentAnc.refl x)) hyj
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact hanc' i' (by simpa using hi) j' (by simpa using hj) (by omega)

/-- Step bound for `queryAncForDfn` in terms of `Nat.log 2 n + 2` and skipped disallowed entries. -/
theorem queryAncForDfn_steps_le [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (d : ℕ) (hd : d < Fintype.card V) (ivs : List (ℕ × ℕ)) :
    (queryAncForDfn spd E d ivs).2 ≤
      ivs.length * (Nat.log 2 (Fintype.card V) + 2) +
      (ivs.map (fun iv ↦
        disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum := by
  induction ivs with
  | nil => simp [queryAncForDfn]
  | cons iv rest ih =>
    rcases iv with ⟨a, b⟩
    have hDu_sz : (dfnIndexedD hDFS hld ⟨d, hd⟩).size ≤ Fintype.card V :=
      dfnIndexedD_size_le hDFS hld ⟨d, hd⟩
    have hlog : Nat.log 2 (dfnIndexedD hDFS hld ⟨d, hd⟩).size ≤ Nat.log 2 (Fintype.card V) :=
      Nat.log_mono_right hDu_sz
    have hq := (queryRangeOnD_spec (dfnIndexedD_sorted hDFS hld ⟨d, hd⟩) (isAllowed d) a b true).2
    have hstep_eq : (queryAncForDfn spd E d ((a, b) :: rest)).2 =
        (queryRangeOnD (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) a b true).2 +
          (queryAncForDfn spd E d rest).2 := by
      simp only [queryAncForDfn, hd, ↓reduceDIte]
      cases (queryRangeOnD (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) a b true).1.bind
        (activeOfDfn spd E) <;> rfl
    rw [hstep_eq, List.length_cons, List.map_cons, List.sum_cons]
    dsimp only
    have hmul : (rest.length + 1) * (Nat.log 2 (Fintype.card V) + 2) =
        rest.length * (Nat.log 2 (Fintype.card V) + 2) + (Nat.log 2 (Fintype.card V) + 2) := by
      ring
    omega

/-- Step bound for `processAncestors` across a list of `dfn`s `ds`. -/
theorem processAncestors_steps_le [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (ancIntervals : List (ℕ × ℕ)) (ds : List ℕ) (hds : ∀ d ∈ ds, d < Fintype.card V) :
    (processAncestors spd E ancIntervals ds).2 ≤
      ds.length * ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) +
      (ds.map (fun d ↦
        if hd : d < Fintype.card V then
          (ancIntervals.map (fun iv ↦
            disallowedInRange (dfnIndexedD hDFS hld ⟨d, hd⟩) (isAllowed d) iv.1 iv.2)).sum
        else 0)).sum := by
  induction ds with
  | nil => simp [processAncestors]
  | cons d rest ih =>
    have hd : d < Fintype.card V := hds d (by simp)
    have hrest := ih (fun x hx ↦ hds x (List.mem_cons_of_mem d hx))
    have hq := queryAncForDfn_steps_le (E := E) spd d hd ancIntervals
    dsimp only [processAncestors]
    rw [List.length_cons, List.map_cons, List.sum_cons]
    simp only [hd, ↓reduceDIte]
    have hmul : (rest.length + 1) * ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) =
        rest.length * ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) +
        ancIntervals.length * (Nat.log 2 (Fintype.card V) + 2) := by ring
    omega

/-- Step bound for `processDescendantsDirect` (`useFC = false`). -/
theorem processDescendantsDirect_steps_le [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (isActiveDfn : ℕ → Bool) (lo hi : ℕ) (movingDown : Bool)
    (descLo len : ℕ) (hlen : descLo + len ≤ Fintype.card V) :
    (processDescendantsDirect spd E isActiveDfn lo hi movingDown descLo len).2 ≤
      len * (Nat.log 2 (Fintype.card V) + 2) +
      ∑ j : Fin len,
        if isActiveDfn (descLo + j.val) then
          disallowedInRange (dfnIndexedD hDFS hld ⟨descLo + j.val, by have := j.isLt; omega⟩)
            (isAllowed (descLo + j.val)) lo hi
        else 0 := by
  induction len generalizing descLo with
  | zero => simp [processDescendantsDirect]
  | succ len ih =>
    have hd : descLo < Fintype.card V := by omega
    have hrest := ih (descLo + 1) (by omega)
    have hsum_split :
        (∑ j : Fin (len + 1),
          if isActiveDfn (descLo + j.val) then
            disallowedInRange (dfnIndexedD hDFS hld ⟨descLo + j.val, by have := j.isLt; omega⟩)
              (isAllowed (descLo + j.val)) lo hi
          else 0) =
        (if isActiveDfn descLo then
          disallowedInRange (dfnIndexedD hDFS hld ⟨descLo, hd⟩) (isAllowed descLo) lo hi
        else 0) +
        ∑ j : Fin len,
          if isActiveDfn (descLo + 1 + j.val) then
            disallowedInRange
              (dfnIndexedD hDFS hld ⟨descLo + 1 + j.val, by have := j.isLt; omega⟩)
              (isAllowed (descLo + 1 + j.val)) lo hi
          else 0 := by
      rw [Fin.sum_univ_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hEq : descLo + j.succ.val = descLo + 1 + j.val := by simp; omega
      simp only [hEq]
    have hmul : (len + 1) * (Nat.log 2 (Fintype.card V) + 2) =
        len * (Nat.log 2 (Fintype.card V) + 2) + (Nat.log 2 (Fintype.card V) + 2) := by ring
    dsimp only [processDescendantsDirect]
    cases hact : isActiveDfn descLo with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [hsum_split]
      simp only [hact, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    | true =>
      have hDu_sz : (dfnIndexedD hDFS hld ⟨descLo, hd⟩).size ≤ Fintype.card V :=
        dfnIndexedD_size_le hDFS hld ⟨descLo, hd⟩
      have hlog : Nat.log 2 (dfnIndexedD hDFS hld ⟨descLo, hd⟩).size ≤
          Nat.log 2 (Fintype.card V) := Nat.log_mono_right hDu_sz
      have hq := (queryRangeOnD_spec (dfnIndexedD_sorted hDFS hld ⟨descLo, hd⟩)
        (isAllowed descLo) lo hi movingDown).2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, ↓reduceDIte]
      rw [hsum_split]
      simp only [hact, ↓reduceIte]
      cases (queryRangeOnD (dfnIndexedD hDFS hld ⟨descLo, hd⟩) (isAllowed descLo) lo hi
        movingDown).1 <;> cases activeOfDfn spd E descLo <;> dsimp only <;> omega

/-- Unified step bound for `processDescendants` (both `useFC = false` and `useFC = true`). -/
theorem processDescendants_steps_le [DecidableEq V] [DecidableRel G.Adj] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (useFC : Bool) (isActiveDfn : ℕ → Bool)
    {lo hi : ℕ} (hlo : lo < Fintype.card V) (movingDown : Bool) :
    let fc := (buildCascadedD hDFS hld).1
    let descHi := hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo⟩)
    let descLen := descHi + 1 - (hi + 1)
    (processDescendants spd E useFC fc isActiveDfn lo hi movingDown).2 ≤
      (if useFC then
        (if descLen = 0 then 0 else Nat.log 2 (2 * G.edgeFinset.card) + 4 * descLen + 3)
      else
        descLen * (Nat.log 2 (Fintype.card V) + 2)) +
      ∑ j : Fin descLen,
        if isActiveDfn (hi + 1 + j.val) then
          disallowedInRange
            (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by
              have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨lo, hlo⟩)
              have := j.isLt; omega⟩)
            (isAllowed (hi + 1 + j.val)) lo hi
        else 0 := by
  intro fc descHi descLen
  unfold processDescendants
  simp only [hlo, ↓reduceDIte]
  by_cases hne : hi + 1 ≤ descHi
  · simp only [descHi] at hne
    simp only [hne, ↓reduceDIte]
    have hlen_eq : descLen = descHi - (hi + 1) + 1 := by omega
    have hlt := hld.lastDfn_lt_card (hld.vertexOfDfn ⟨lo, hlo⟩)
    cases useFC with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdir := processDescendantsDirect_steps_le (E := E) spd isActiveDfn lo hi movingDown
        (hi + 1) (descHi - (hi + 1) + 1) (by omega)
      have hsum_eq :
          (∑ j : Fin (descHi - (hi + 1) + 1),
            if isActiveDfn (hi + 1 + j.val) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by have := j.isLt; omega⟩)
                (isAllowed (hi + 1 + j.val)) lo hi
            else 0) =
          (∑ j : Fin descLen,
            if isActiveDfn (hi + 1 + j.val) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by have := j.isLt; omega⟩)
                (isAllowed (hi + 1 + j.val)) lo hi
            else 0) := by
        refine Finset.sum_equiv (finCongr hlen_eq.symm) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
      have hmul_eq : (descHi - (hi + 1) + 1) * (Nat.log 2 (Fintype.card V) + 2) =
          descLen * (Nat.log 2 (Fintype.card V) + 2) := by rw [← hlen_eq]
      rw [hsum_eq, hmul_eq] at hdir
      exact hdir
    | true =>
      have hpos : descLen ≠ 0 := by omega
      simp only [↓reduceIte, hpos]
      have hik : hi + 1 + (descHi - (hi + 1)) < Fintype.card V := by omega
      have hfc := (queryDescendantBatch_spec hDFS hld isActiveDfn isAllowed lo hi movingDown
        (hi + 1) (descHi - (hi + 1)) hik).2.2
      have hsum_eq :
          (∑ j : Fin (descHi - (hi + 1) + 1),
            if isActiveDfn (hi + 1 + j.val) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by have := j.isLt; omega⟩)
                (isAllowed (hi + 1 + j.val)) lo hi
            else 0) =
          (∑ j : Fin descLen,
            if isActiveDfn (hi + 1 + j.val) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by have := j.isLt; omega⟩)
                (isAllowed (hi + 1 + j.val)) lo hi
            else 0) := by
        refine Finset.sum_equiv (finCongr hlen_eq.symm) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
      rw [hsum_eq] at hfc
      have hfc' : (queryDescendantBatch hDFS hld fc isActiveDfn isAllowed lo hi movingDown (hi + 1)
          (hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo⟩) - (hi + 1)) hik).2 ≤
          Nat.log 2 (2 * G.edgeFinset.card) +
          4 * (hld.lastDfn (hld.vertexOfDfn ⟨lo, hlo⟩) - (hi + 1)) + 3 +
          ∑ j : Fin descLen,
            if isActiveDfn (hi + 1 + j.val) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨hi + 1 + j.val, by have := j.isLt; omega⟩)
                (isAllowed (hi + 1 + j.val)) lo hi
            else 0 := hfc
      omega
  · simp only [descHi] at hne
    simp only [hne, ↓reduceDIte]
    exact Nat.zero_le _

end ReducedALSpecs

end Papers.arxiv_1810_01726
