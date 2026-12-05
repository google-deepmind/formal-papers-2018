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

public import Papers.arxiv_1810_01726.ReducedAL

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Reroot Algorithm Definitions, Invariants, and Path Helpers

This module defines Algorithm 1 (`rerootGo`, `rerootExec`, `rerootTree`, `main.tex:220-235`),
the structural and step-budget invariants (`RerootInv`, `segBudget`, `stateBudget`), and the core
combinatorial helpers (`initRerootState_inv`, `path_halving_step`, `segVerts_spec`,
`ancIntervals_spec`, `root_mem_visited_of_nonempty`) used to prove DFS correctness in `Reroot`.

## Main definitions

- `Papers.arxiv_1810_01726.rerootGo`: fuel-bounded structural recursion implementing `Reroot`.
- `Papers.arxiv_1810_01726.rerootExec`: top-level execution from target root `r'`.
- `Papers.arxiv_1810_01726.rerootTree`: DFS tree `T*` extracted from `rerootExec`.
- `Papers.arxiv_1810_01726.RerootInv`, `segBudget`, `stateBudget`: state invariants and
  step-accounting potential.

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Section 4.1.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

section RerootDefs

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G T : SimpleGraph V} {r : V}

/-- **Algorithm 1 (`Reroot`, `main.tex:220-235`)**: fuel-bounded structural recursion implementing
shallow-tree guided DFS rerooting with path halving, `ReducedAL`, and reverse-order recursion. -/
noncomputable def rerootGo {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V)) :
    ℕ → ({v : V // v ∈ active} ⊕ E) → Option ({v : V // v ∈ active} ⊕ E) → ℕ →
      RerootState ({v : V // v ∈ active} ⊕ E) → RerootState ({v : V // v ∈ active} ⊕ E)
  | 0, _, _, _, st => st
  | fuel + 1, x, par, dep, st =>
    if x ∈ st.visited then st
    else
      match x with
      | Sum.inr e =>
        let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
          { st with
            visited := insert (Sum.inr e) st.visited
            parent := Function.update st.parent (Sum.inr e) par
            depth := Function.update st.depth (Sum.inr e) dep
            steps := st.steps + 1 }
        (rg.extraAdj (Sum.inr e)).foldl (fun acc u ↦
          let acc' := { acc with steps := acc.steps + 1 }
          if u ∈ acc'.visited then acc'
          else rerootGo spd rg useFC fc fuel u (some (Sum.inr e))
            (acc'.depth (Sum.inr e) + 1) acc') st1
      | Sum.inl ⟨v, _⟩ =>
        let ν := spd.nodeOf v
        let xDfn := hld.dfnVal v
        match st.pathRem ν with
        | none => st
        | some (curLo, curHi) =>
          let movingDown := decide (xDfn - curLo ≤ curHi - xDfn)
          let loSeg := if movingDown then xDfn else curLo
          let hiSeg := if movingDown then curHi else xDfn
          let newRem : Option (ℕ × ℕ) :=
            if movingDown then
              if curLo < xDfn then some (curLo, xDfn - 1) else none
            else
              if xDfn < curHi then some (xDfn + 1, curHi) else none
          let dfns := segDfns loSeg hiSeg movingDown
          let segVerts : List ({v : V // v ∈ active} ⊕ E) :=
            dfns.filterMap (activeOfDfn spd E)
          let stPath := attachChain segVerts par dep st
          let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
            { stPath with
              pathRem := Function.update stPath.pathRem ν newRem
              nodeVisits := Function.update stPath.nodeVisits ν (stPath.nodeVisits ν + 1) }
          let baseAncs := (spd.ancNodes ν).filterMap (fun μ ↦ st1.pathRem μ)
          let ancIntervals :=
            if movingDown then
              match newRem with
              | some iv => iv :: baseAncs
              | none => baseAncs
            else baseAncs
          let (L, qSteps) :=
            computeReducedAL spd rg useFC fc ancIntervals loSeg hiSeg movingDown
          let recLog : SegRecord :=
            { node := ν, lo := loSeg, hi := hiSeg, movingDown := movingDown
              ancIntervals := ancIntervals, querySteps := qSteps, pathSteps := segVerts.length }
          let st2 : RerootState ({v : V // v ∈ active} ⊕ E) :=
            { st1 with
              steps := st1.steps + qSteps
              segLog := recLog :: st1.segLog }
          dfns.reverse.foldl (fun acc d ↦
            match activeOfDfn spd E d with
            | none => acc
            | some w =>
              (L d).foldl (fun acc' u ↦
                let acc'' := { acc' with steps := acc'.steps + 1 }
                if u ∈ acc''.visited then acc''
                else rerootGo spd rg useFC fc fuel u (some w) (acc''.depth w + 1) acc'') acc) st2

/-- Top-level `Reroot` execution starting from `r'` with sufficient fuel `Fintype.card W`. -/
@[expose] noncomputable def rerootExec [Fintype E] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (r' : {v : V // v ∈ active} ⊕ E) : RerootState ({v : V // v ∈ active} ⊕ E) :=
  rerootGo spd rg useFC fc (Fintype.card ({v : V // v ∈ active} ⊕ E))
    r' none 0 (initRerootState spd E)

theorem rerootExec_eq_rerootGo [Fintype E] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (r' : {v : V // v ∈ active} ⊕ E) :
    rerootExec spd rg useFC fc r' =
      rerootGo spd rg useFC fc (Fintype.card ({v : V // v ∈ active} ⊕ E))
        r' none 0 (initRerootState spd E) :=
  rfl

/-- The DFS tree `T*` extracted from `rerootExec`. -/
@[expose] noncomputable def rerootTree [Fintype E] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (r' : {v : V // v ∈ active} ⊕ E) : SimpleGraph ({v : V // v ∈ active} ⊕ E) :=
  let st := rerootExec spd rg useFC fc r'
  parentMapGraph r' (fun w ↦ (st.parent w).getD r')

theorem rerootGo_zero {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (x : {v : V // v ∈ active} ⊕ E) (par : Option ({v : V // v ∈ active} ⊕ E)) (dep : ℕ)
    (st : RerootState ({v : V // v ∈ active} ⊕ E)) :
    rerootGo spd rg useFC fc 0 x par dep st = st := by
  rfl

theorem rerootGo_succ_of_mem {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (fuel : ℕ) {x : {v : V // v ∈ active} ⊕ E} (par : Option ({v : V // v ∈ active} ⊕ E))
    (dep : ℕ) {st : RerootState ({v : V // v ∈ active} ⊕ E)} (hx : x ∈ st.visited) :
    rerootGo spd rg useFC fc (fuel + 1) x par dep st = st := by
  simp [rerootGo, hx]

theorem rerootGo_succ_inr {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (fuel : ℕ) (e : E) (par : Option ({v : V // v ∈ active} ⊕ E)) (dep : ℕ)
    {st : RerootState ({v : V // v ∈ active} ⊕ E)} (hx : Sum.inr e ∉ st.visited) :
    rerootGo spd rg useFC fc (fuel + 1) (Sum.inr e) par dep st =
      let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
        { st with
          visited := insert (Sum.inr e) st.visited
          parent := Function.update st.parent (Sum.inr e) par
          depth := Function.update st.depth (Sum.inr e) dep
          steps := st.steps + 1 }
      (rg.extraAdj (Sum.inr e)).foldl (fun acc u ↦
        let acc' := { acc with steps := acc.steps + 1 }
        if u ∈ acc'.visited then acc'
        else rerootGo spd rg useFC fc fuel u (some (Sum.inr e))
          (acc'.depth (Sum.inr e) + 1) acc') st1 := by
  simp [rerootGo, hx]

theorem rerootGo_succ_inl {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (fuel : ℕ) (v : V) (hv : v ∈ active) (par : Option ({v : V // v ∈ active} ⊕ E)) (dep : ℕ)
    {st : RerootState ({v : V // v ∈ active} ⊕ E)}
    (hx : Sum.inl ⟨v, hv⟩ ∉ st.visited) {curLo curHi : ℕ}
    (hrem : st.pathRem (spd.nodeOf v) = some (curLo, curHi)) :
    rerootGo spd rg useFC fc (fuel + 1) (Sum.inl ⟨v, hv⟩) par dep st =
      let ν := spd.nodeOf v
      let xDfn := hld.dfnVal v
      let movingDown := decide (xDfn - curLo ≤ curHi - xDfn)
      let loSeg := if movingDown then xDfn else curLo
      let hiSeg := if movingDown then curHi else xDfn
      let newRem : Option (ℕ × ℕ) :=
        if movingDown then
          if curLo < xDfn then some (curLo, xDfn - 1) else none
        else
          if xDfn < curHi then some (xDfn + 1, curHi) else none
      let dfns := segDfns loSeg hiSeg movingDown
      let segVerts : List ({v : V // v ∈ active} ⊕ E) :=
        dfns.filterMap (activeOfDfn spd E)
      let stPath := attachChain segVerts par dep st
      let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
        { stPath with
          pathRem := Function.update stPath.pathRem ν newRem
          nodeVisits := Function.update stPath.nodeVisits ν (stPath.nodeVisits ν + 1) }
      let baseAncs := (spd.ancNodes ν).filterMap (fun μ ↦ st1.pathRem μ)
      let ancIntervals :=
        if movingDown then
          match newRem with
          | some iv => iv :: baseAncs
          | none => baseAncs
        else baseAncs
      let (L, qSteps) :=
        computeReducedAL spd rg useFC fc ancIntervals loSeg hiSeg movingDown
      let recLog : SegRecord :=
        { node := ν, lo := loSeg, hi := hiSeg, movingDown := movingDown
          ancIntervals := ancIntervals, querySteps := qSteps, pathSteps := segVerts.length }
      let st2 : RerootState ({v : V // v ∈ active} ⊕ E) :=
        { st1 with
          steps := st1.steps + qSteps
          segLog := recLog :: st1.segLog }
      dfns.reverse.foldl (fun acc d ↦
        match activeOfDfn spd E d with
        | none => acc
        | some w =>
          (L d).foldl (fun acc' u ↦
            let acc'' := { acc' with steps := acc'.steps + 1 }
            if u ∈ acc''.visited then acc''
            else rerootGo spd rg useFC fc fuel u (some w) (acc''.depth w + 1) acc'') acc) st2 := by
  rw [rerootGo]
  simp only [hx, ↓reduceIte, hrem]
  rfl

end RerootDefs

section RerootInvariants

variable {V E : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

/-- Per-segment step budget used in the amortized step-accounting invariant. -/
@[expose] noncomputable def segBudget {hT : T.IsTree}
    (hld : HeavyLightDecomp hT r) (rec : SegRecord) : ℕ :=
  rec.querySteps + rec.pathSteps * rec.ancIntervals.length +
  if hlo : rec.lo < Fintype.card V then
    hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
  else 0

theorem segBudget_eq {hT : T.IsTree} (hld : HeavyLightDecomp hT r) (rec : SegRecord) :
    segBudget hld rec =
      rec.querySteps + rec.pathSteps * rec.ancIntervals.length +
      if hlo : rec.lo < Fintype.card V then
        hld.lastDfn (hld.vertexOfDfn ⟨rec.lo, hlo⟩) + 1 - (rec.hi + 1)
      else 0 :=
  rfl

/-- State-level potential bounding cumulative steps executed so far. -/
@[expose] noncomputable def stateBudget
    {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (rg : RerootGraph hDFS hld active isAllowed E)
    (st : RerootState ({v : V // v ∈ active} ⊕ E)) : ℕ :=
  (st.segLog.map (segBudget hld)).sum + st.visited.card +
  ∑ w ∈ st.visited, (rg.extraAdj w).length

theorem stateBudget_eq {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (rg : RerootGraph hDFS hld active isAllowed E)
    (st : RerootState ({v : V // v ∈ active} ⊕ E)) :
    stateBudget rg st =
      (st.segLog.map (segBudget hld)).sum + st.visited.card +
      ∑ w ∈ st.visited, (rg.extraAdj w).length :=
  rfl

/-- Structural invariant maintained across `RerootState` throughout `rerootGo`. -/
@[expose] def RerootInv [DecidableEq V]
    {hDFS : G.IsDFSTreeAt T r} {hld : HeavyLightDecomp hDFS.isTree r}
    {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (r' : {v : V // v ∈ active} ⊕ E)
    (st : RerootState ({v : V // v ∈ active} ⊕ E)) : Prop :=
  (∀ w p, st.parent w = some p →
    rg.G'.Adj p w ∧ w ∈ st.visited ∧ p ∈ st.visited ∧ st.depth w = st.depth p + 1) ∧
  (∀ w, w ∉ st.visited → st.parent w = none) ∧
  (∀ w ∈ st.visited, st.parent w = none ↔ w = r') ∧
  (∀ (ν : ℕ) (hν : ν ∈ spd.nodes),
    match st.pathRem ν with
    | none =>
        ∀ (d : ℕ) (hd1 : ν ≤ d) (hd2 : d ≤ spd.hiDfn ν) (hd : d < Fintype.card V),
          Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, spd.mem_active_of_in_node ν hν d hd1 hd2 hd⟩ ∈
            st.visited
    | some (a, b) =>
        ν ≤ a ∧ a ≤ b ∧ b ≤ spd.hiDfn ν ∧
        ∀ (d : ℕ) (hd1 : ν ≤ d) (hd2 : d ≤ spd.hiDfn ν) (hd : d < Fintype.card V),
          (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩, spd.mem_active_of_in_node ν hν d hd1 hd2 hd⟩ ∉
            st.visited ↔ a ≤ d ∧ d ≤ b)) ∧
  (∀ ν ∈ spd.nodes,
    let remLen := match st.pathRem ν with | none => 0 | some (a, b) => b - a + 1
    let initLen := spd.hiDfn ν - ν + 1
    2 ^ (st.nodeVisits ν) * remLen ≤ initLen ∧
    (st.nodeVisits ν = 0 → st.pathRem ν = some (ν, spd.hiDfn ν)) ∧
    (remLen = 0 → st.nodeVisits ν ≤ Nat.log 2 initLen + 1) ∧
    (0 < remLen → st.nodeVisits ν ≤ Nat.log 2 initLen)) ∧
  (∀ rec ∈ st.segLog,
    ∃ (hnd : rec.node ∈ spd.nodes) (hlo_nd : rec.node ≤ rec.lo)
      (hhi_nd : rec.hi ≤ spd.hiDfn rec.node),
      rec.lo ≤ rec.hi ∧
      rec.pathSteps = rec.hi - rec.lo + 1 ∧
      rec.querySteps =
        (computeReducedAL spd rg useFC fc rec.ancIntervals rec.lo rec.hi rec.movingDown).2 ∧
      (∀ (d : ℕ) (hd1 : rec.lo ≤ d) (hd2 : d ≤ rec.hi) (hd : d < Fintype.card V),
        Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩,
          spd.mem_active_of_in_node rec.node hnd d (le_trans hlo_nd hd1)
            (le_trans hd2 hhi_nd) hd⟩ ∈ st.visited) ∧
      rec.ancIntervals.length ≤ spd.height ∧
      (∀ iv ∈ rec.ancIntervals, iv.1 ≤ iv.2 ∧ iv.2 < rec.lo) ∧
      rec.ancIntervals.Pairwise (fun iv1 iv2 ↦ iv1.2 < iv2.1 ∨ iv2.2 < iv1.1)) ∧
  (st.segLog.Pairwise (fun r1 r2 ↦ r1.hi < r2.lo ∨ r2.hi < r1.lo)) ∧
  (∀ ν ∈ spd.nodes, (st.segLog.filter (fun rec ↦ decide (rec.node = ν))).length =
    st.nodeVisits ν)

end RerootInvariants

section RerootHelpers

variable {V E : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

theorem initRerootState_inv [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (fc : FractionalCascading ℕ (Fintype.card V))
    (r' : {v : V // v ∈ active} ⊕ E) :
    RerootInv spd rg useFC fc r' (initRerootState spd E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; exact nomatch h
  · intro _ _; rfl
  · intro _ h; exact (Finset.notMem_empty _ h).elim
  · intro ν hν
    simp only [initRerootState_pathRem, initRerootState_visited, hν, ↓reduceIte,
      Finset.notMem_empty, not_false_eq_true, true_iff]
    exact ⟨le_rfl, spd.hi_ge ν hν, le_rfl, fun d h1 h2 _ ↦ ⟨h1, h2⟩⟩
  · intro ν hν
    simp only [initRerootState_pathRem, initRerootState_nodeVisits, hν, ↓reduceIte, pow_zero,
      one_mul]
    exact ⟨le_rfl, fun _ ↦ trivial, fun h ↦ by omega, fun _ ↦ Nat.zero_le _⟩
  · intro _ h; exact (List.not_mem_nil h).elim
  · exact List.Pairwise.nil
  · intro ν _; simp

theorem root_mem_visited_of_nonempty {W : Type*} {G' : SimpleGraph W} {r' : W}
    {st : RerootState W}
    (h1 : ∀ w p, st.parent w = some p →
      G'.Adj p w ∧ w ∈ st.visited ∧ p ∈ st.visited ∧ st.depth w = st.depth p + 1)
    (h3 : ∀ w ∈ st.visited, st.parent w = none ↔ w = r')
    {p : W} (hp : p ∈ st.visited) : r' ∈ st.visited := by
  obtain ⟨z, hz_vis, hz_min⟩ := Finset.exists_min_image st.visited st.depth ⟨p, hp⟩
  have hz_none : st.parent z = none := by
    cases hzp : st.parent z with
    | none => rfl
    | some pz =>
      have hstep := h1 z pz hzp
      have hle := hz_min pz hstep.2.2.1
      omega
  exact ((h3 z hz_vis).mp hz_none) ▸ hz_vis

theorem path_halving_step {a b x k initLen : ℕ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hpow : 2 ^ k * (b - a + 1) ≤ initLen)
    (hlog : k ≤ Nat.log 2 initLen) :
    let remLen := if x - a ≤ b - x then x - a else b - x
    2 ^ (k + 1) * remLen ≤ initLen ∧
    (remLen = 0 → k + 1 ≤ Nat.log 2 initLen + 1) ∧
    (0 < remLen → k + 1 ≤ Nat.log 2 initLen) := by
  intro remLen
  have h2rem : 2 * remLen ≤ b - a + 1 := by
    dsimp only [remLen]; split_ifs <;> omega
  have hpow' : 2 ^ (k + 1) * remLen ≤ initLen := by
    calc 2 ^ (k + 1) * remLen = 2 ^ k * (2 * remLen) := by ring
      _ ≤ 2 ^ k * (b - a + 1) := Nat.mul_le_mul_left _ h2rem
      _ ≤ initLen := hpow
  refine ⟨hpow', fun _ ↦ by omega, fun hpos ↦ ?_⟩
  have h2pow : 2 ^ (k + 1) ≤ initLen := by
    calc 2 ^ (k + 1) = 2 ^ (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (k + 1) * remLen := Nat.mul_le_mul_left _ hpos
      _ ≤ initLen := hpow'
  exact Nat.le_log_of_pow_le (by omega) h2pow

/-- Any contiguous `dfn` interval `[a, b]` inside a node `μ ∈ spd.nodes` maps via `activeOfDfn` to
a nodup `G'`-path whose vertices are precisely `{Sum.inl ⟨v(d), _⟩ | a ≤ d ≤ b}`. -/
theorem segVerts_spec [DecidableEq V] {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    {μ a b : ℕ} (hμ : μ ∈ spd.nodes) (ha : μ ≤ a) (hab : a ≤ b) (hb : b ≤ spd.hiDfn μ)
    (movingDown : Bool) :
    let dfns := segDfns a b movingDown
    let verts := dfns.filterMap (activeOfDfn spd E)
    verts.length = b - a + 1 ∧
    verts.Nodup ∧
    (∀ i (hi_d : i < dfns.length) (hi_v : i < verts.length),
      ∃ (hd : dfns[i] < Fintype.card V) (hv : hld.vertexOfDfn ⟨dfns[i], hd⟩ ∈ active),
        verts[i] = Sum.inl ⟨hld.vertexOfDfn ⟨dfns[i], hd⟩, hv⟩) ∧
    (∀ w, w ∈ verts ↔ ∃ d, a ≤ d ∧ d ≤ b ∧ activeOfDfn spd E d = some w) ∧
    (∀ i (hi : i + 1 < verts.length), rg.G'.Adj verts[i] verts[i + 1]) := by
  intro dfns verts
  have hmem_some : ∀ d ∈ dfns, ∃ w, activeOfDfn spd E d = some w := by
    intro d hd
    have ⟨h1, h2⟩ := (mem_segDfns_iff hab movingDown).mp hd
    exact ⟨_, activeOfDfn_eq_some spd hμ (le_trans ha h1) (le_trans h2 hb)⟩
  have hmap : ∀ (l : List ℕ), (∀ d ∈ l, ∃ w, activeOfDfn spd E d = some w) →
      (l.filterMap (activeOfDfn spd E)).length = l.length ∧
      (∀ i (hi : i < l.length) (hi' : i < (l.filterMap (activeOfDfn spd E)).length),
        activeOfDfn spd E l[i] = some (l.filterMap (activeOfDfn spd E))[i]) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons d rest ih =>
      intro hall
      obtain ⟨w, hw⟩ := hall d (by simp)
      obtain ⟨hlen, hget⟩ := ih (fun x hx ↦ hall x (List.mem_cons_of_mem d hx))
      simp only [List.filterMap_cons, hw, List.length_cons]
      refine ⟨by omega, fun i hi hi' ↦ ?_⟩
      cases i with
      | zero => simpa using hw
      | succ i' => exact hget i' (by omega) (by omega)
  obtain ⟨hlen_fm, hget_fm⟩ := hmap dfns hmem_some
  have hlen : verts.length = b - a + 1 := by
    rw [hlen_fm, length_segDfns]
  have hget_v : ∀ i (hi_d : i < dfns.length) (hi_v : i < verts.length),
      ∃ (hd : dfns[i] < Fintype.card V) (hv : hld.vertexOfDfn ⟨dfns[i], hd⟩ ∈ active),
        verts[i] = Sum.inl ⟨hld.vertexOfDfn ⟨dfns[i], hd⟩, hv⟩ := by
    intro i hi_d hi_v
    have hact := hget_fm i hi_d hi_v
    obtain ⟨hd, hv, heq⟩ := activeOfDfn_some_inv spd hact
    exact ⟨hd, hv, heq⟩
  have hnd : verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    dsimp only at hij ⊢
    have hi_d : i < dfns.length := by rw [length_segDfns]; omega
    have hj_d : j < dfns.length := by rw [length_segDfns]; omega
    obtain ⟨hdi, _, heqi⟩ := hget_v i hi_d hi
    obtain ⟨hdj, _, heqj⟩ := hget_v j hj_d hj
    rw [heqi, heqj] at hij
    have hv_eq : hld.vertexOfDfn ⟨dfns[i], hdi⟩ = hld.vertexOfDfn ⟨dfns[j], hdj⟩ :=
      congrArg Subtype.val (Sum.inl.inj hij)
    have hdf_eq : dfns[i] = dfns[j] := by
      have h1 := congrArg hld.dfnVal hv_eq
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h1
      exact h1
    have hnd_d := (List.nodup_iff_injective_getElem.mp (nodup_segDfns a b movingDown))
      (a₁ := ⟨i, hi_d⟩) (a₂ := ⟨j, hj_d⟩) hdf_eq
    exact congrArg Fin.val hnd_d
  have hmem_v : ∀ w, w ∈ verts ↔ ∃ d, a ≤ d ∧ d ≤ b ∧ activeOfDfn spd E d = some w := by
    intro w
    simp only [verts, List.mem_filterMap]
    constructor
    · rintro ⟨d, hd, h3⟩
      have ⟨h1, h2⟩ := (mem_segDfns_iff hab movingDown).mp hd
      exact ⟨d, h1, h2, h3⟩
    · rintro ⟨d, h1, h2, h3⟩
      exact ⟨d, (mem_segDfns_iff hab movingDown).mpr ⟨h1, h2⟩, h3⟩
  have hadj_v : ∀ i (hi : i + 1 < verts.length), rg.G'.Adj verts[i] verts[i + 1] := by
    intro i hi
    have hi_d : i < dfns.length := by rw [length_segDfns]; omega
    have hi1_d : i + 1 < dfns.length := by rw [length_segDfns]; omega
    obtain ⟨hdi, _, heqi⟩ := hget_v i hi_d (by omega)
    obtain ⟨hdj, _, heqj⟩ := hget_v (i + 1) hi1_d hi
    rw [heqi, heqj]
    have hgi := getElem_segDfns hab movingDown i hi_d
    have hgj := getElem_segDfns hab movingDown (i + 1) hi1_d
    by_cases hmd : movingDown = true
    · have hgi' : dfns[i] = a + i := hgi.trans (by simp [hmd])
      have hgj' : dfns[i + 1] = a + (i + 1) := hgj.trans (by simp [hmd])
      have hd_lo : μ ≤ a + i := by omega
      have hd_hi : a + i < spd.hiDfn μ := by omega
      have hT_adj := spd.adj_T_succ_in_node hμ hd_lo hd_hi
      have hG_adj : G.Adj (hld.vertexOfDfn ⟨dfns[i], hdi⟩)
          (hld.vertexOfDfn ⟨dfns[i + 1], hdj⟩) := by
        have e1 : (⟨dfns[i], hdi⟩ : Fin (Fintype.card V)) =
            ⟨a + i, lt_of_lt_of_le hd_hi (le_of_lt (spd.hi_lt μ hμ))⟩ := Fin.ext hgi'
        have e2 : (⟨dfns[i + 1], hdj⟩ : Fin (Fintype.card V)) =
            ⟨a + i + 1, lt_of_le_of_lt hd_hi (spd.hi_lt μ hμ)⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [e1, e2]; exact hDFS.le hT_adj
      apply rg.orig_adj_of_allowed _ _ hG_adj
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
      dsimp only
      rw [hgi', hgj']
      exact (spd.path_edge_allowed μ hμ (a + i) hd_lo hd_hi).1
    · have hgi' : dfns[i] = b - i := hgi.trans (by simp [hmd])
      have hgj' : dfns[i + 1] = b - (i + 1) := hgj.trans (by simp [hmd])
      have hd_lo : μ ≤ b - (i + 1) := by omega
      have hd_hi : b - (i + 1) < spd.hiDfn μ := by omega
      have hT_adj := spd.adj_T_succ_in_node hμ hd_lo hd_hi
      have hG_adj : G.Adj (hld.vertexOfDfn ⟨dfns[i], hdi⟩)
          (hld.vertexOfDfn ⟨dfns[i + 1], hdj⟩) := by
        have e1 : (⟨dfns[i], hdi⟩ : Fin (Fintype.card V)) =
            ⟨b - (i + 1) + 1, lt_of_le_of_lt hd_hi (spd.hi_lt μ hμ)⟩ :=
          Fin.ext (by dsimp only; omega)
        have e2 : (⟨dfns[i + 1], hdj⟩ : Fin (Fintype.card V)) =
            ⟨b - (i + 1), lt_of_lt_of_le hd_hi (le_of_lt (spd.hi_lt μ hμ))⟩ := Fin.ext hgj'
        rw [e1, e2]; exact (hDFS.le hT_adj).symm
      apply rg.orig_adj_of_allowed _ _ hG_adj
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
      dsimp only
      have hbi : b - i = b - (i + 1) + 1 := by omega
      rw [hgi', hgj', hbi]
      exact (spd.path_edge_allowed μ hμ (b - (i + 1)) hd_lo hd_hi).2
  exact ⟨hlen, hnd, hget_v, hmem_v, hadj_v⟩

/-- Pairwise disjointness and bounds of `ancIntervals` built in Step 2 of `rerootGo`. -/
theorem ancIntervals_spec {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (pathRem : ℕ → Option (ℕ × ℕ))
    (hpr : ∀ μ ∈ spd.nodes, match pathRem μ with
      | none => True
      | some (a, b) => μ ≤ a ∧ a ≤ b ∧ b ≤ spd.hiDfn μ)
    {ν loSeg : ℕ} (hν : ν ∈ spd.nodes) (hν_lo : ν ≤ loSeg)
    (extraUpper : Option (ℕ × ℕ))
    (hextra : match extraUpper with
      | none => True
      | some (a, b) => ν ≤ a ∧ a ≤ b ∧ b < loSeg ∧ b ≤ spd.hiDfn ν) :
    let baseAncs := (spd.ancNodes ν).filterMap (fun μ ↦ pathRem μ)
    let ancIvs := match extraUpper with | some iv => iv :: baseAncs | none => baseAncs
    ancIvs.length ≤ spd.height ∧
    (∀ iv ∈ ancIvs,
      ∃ μ ∈ spd.nodes, μ ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ spd.hiDfn μ ∧ iv.2 < loSeg) ∧
    ancIvs.Pairwise (fun iv1 iv2 ↦ iv1.2 < iv2.1 ∨ iv2.2 < iv1.1) := by
  intro baseAncs ancIvs
  have hbase_len : baseAncs.length ≤ (spd.ancNodes ν).length := List.length_filterMap_le _ _
  have hanc_len := spd.ancNodes_length_add_one_le hν
  have hbase_mem : ∀ iv ∈ baseAncs,
      ∃ μ ∈ spd.nodes, μ ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ spd.hiDfn μ ∧ iv.2 < ν := by
    intro iv hiv
    obtain ⟨μ, hμ_anc, hμ_rem⟩ := List.mem_filterMap.mp hiv
    have hμ := spd.ancNodes_mem_nodes ν hν μ hμ_anc
    have hμ_spec := hpr μ hμ
    rw [hμ_rem] at hμ_spec
    have hμ_hi := (spd.ancNodes_isAnc ν hν μ hμ_anc (spd.nodes_lt μ hμ) (spd.nodes_lt ν hν)).2
    exact ⟨μ, hμ, hμ_spec.1, hμ_spec.2.1, hμ_spec.2.2, by omega⟩
  have hbase_pw : baseAncs.Pairwise (fun iv1 iv2 ↦ iv1.2 < iv2.1 ∨ iv2.2 < iv1.1) := by
    have hgo : ∀ (l : List ℕ), l.Nodup → (∀ μ ∈ l, μ ∈ spd.nodes) →
        (l.filterMap (fun μ ↦ pathRem μ)).Pairwise
          (fun iv1 iv2 ↦ iv1.2 < iv2.1 ∨ iv2.2 < iv1.1) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons μ rest ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        have hμ := hmem μ (by simp)
        have hrest_pw := ih hnd.2 (fun x hx ↦ hmem x (List.mem_cons_of_mem μ hx))
        simp only [List.filterMap_cons]
        cases hrm : pathRem μ with
        | none => exact hrest_pw
        | some iv =>
          rw [List.pairwise_cons]
          refine ⟨fun iv2 hiv2 ↦ ?_, hrest_pw⟩
          obtain ⟨μ2, hμ2_rest, hμ2_rm⟩ := List.mem_filterMap.mp hiv2
          have hμ2 := hmem μ2 (List.mem_cons_of_mem μ hμ2_rest)
          have hne : μ ≠ μ2 := fun hEq ↦ hnd.1 (hEq ▸ hμ2_rest)
          have hs1 := hpr μ hμ; rw [hrm] at hs1
          have hs2 := hpr μ2 hμ2; rw [hμ2_rm] at hs2
          by_contra hnot
          have h1 : iv2.1 ≤ iv.2 := by omega
          have h2 : iv.1 ≤ iv2.2 := by omega
          exact spd.interval_disjoint hμ hμ2 hne (d := max iv.1 iv2.1)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    exact hgo (spd.ancNodes ν) (spd.ancNodes_nodup ν hν) (spd.ancNodes_mem_nodes ν hν)
  cases hex : extraUpper with
  | none =>
    simp only [ancIvs, hex]
    refine ⟨by omega, fun iv hiv ↦ ?_, hbase_pw⟩
    obtain ⟨μ, h1, h2, h3, h4, h5⟩ := hbase_mem iv hiv
    exact ⟨μ, h1, h2, h3, h4, by omega⟩
  | some iv0 =>
    rcases iv0 with ⟨a0, b0⟩
    simp only [hex] at hextra
    simp only [ancIvs, hex, List.length_cons, List.pairwise_cons]
    refine ⟨by omega, fun iv hiv ↦ ?_, fun iv2 hiv2 ↦ ?_, hbase_pw⟩
    · rcases List.mem_cons.mp hiv with rfl | hiv'
      · exact ⟨ν, hν, hextra.1, hextra.2.1, hextra.2.2.2, hextra.2.2.1⟩
      · obtain ⟨μ, h1, h2, h3, h4, h5⟩ := hbase_mem iv hiv'
        exact ⟨μ, h1, h2, h3, h4, by omega⟩
    · obtain ⟨_, _, _, _, _, h5⟩ := hbase_mem iv2 hiv2
      right; omega

end RerootHelpers

end Papers.arxiv_1810_01726
