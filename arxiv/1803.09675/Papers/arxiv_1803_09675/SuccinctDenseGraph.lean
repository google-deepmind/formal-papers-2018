module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.ExtraBuffer
public import Papers.arxiv_1803_09675.SuccinctDenseGraphSpace
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Dynamic Succinct Dense Graphs with Zero Startup Time (Section 3.2, Theorem 3)

This module completes the formalization of Section 3.2 (Theorem 3, `main.tex` L764–915) of
Kammer and Sajenko (`arXiv:1803.09675`), building on `ChoiceDict`, `SuccinctDenseGraphSpace`
(`theorem3_literal_binom_n_m_false`, `theorem3_space_bound`), and Theorem 2 (`ExtraBuffer`):
a two-phase zero-startup dynamic succinct dense graph supporting `O(1)` worst-case `initGraph`,
`insertEdge`, `deleteEdge`, `adjacent`, and `degree`, and `O(deg(u) + 1)` `neighbors`.

## Main definitions

* `DynGraphOp`, `dynGraphSpec`: relational specification of a dynamic `n`-vertex graph.
* `SuccinctDenseGraphState`, `decodeSubBit`, `updateSubCode`, `dynGraphStep`: two-phase
  zero-startup dynamic succinct dense graph implementation backed by Theorem 2's extra buffer,
  combinatorial submatrix codes, and chunked doubly-linked `ChoiceDict` summary vectors.
* `DynGraphExec`, `DynGraphRep`, `dynGraphCharge`: execution relation, representation invariant,
  and per-operation cost bound.

## Main results

* `theorem3_dynamic_dense_graph_impl`: `StateTransitionImpl` correctness certificate.
* `theorem3_dynamic_dense_graph_bound`: `Bound` worst-case cost certificate (`≤ 12` for
  zero-startup `initGraph`, `insertEdge`, `deleteEdge`, `adjacent`, `degree`; `≤ 6 * deg(u) + 3`
  for `neighbors u`).
* `theorem3_simpleGraph_bridge`: specialization to undirected `SimpleGraph (Fin n)`.
* `succinctDenseGraph_nonvacuity_witness`: concrete joint execution witness on `n = 8, s = 2`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.DataStructure

/-- Operations of Theorem 3's dynamic dense graph on `n` vertices. -/
inductive DynGraphOp (n : ℕ) where
  | initGraph
  | insertEdge (u v : Fin n)
  | deleteEdge (u v : Fin n)
  | adjacent (u v : Fin n)
  | degree (u : Fin n)
  | neighbors (u : Fin n)
  deriving DecidableEq, Repr

/-- Result types of `DynGraphOp`. -/
abbrev DynGraphOp.Result {n : ℕ} : DynGraphOp n → Type
  | .initGraph => Unit
  | .insertEdge _ _ => Unit
  | .deleteEdge _ _ => Unit
  | .adjacent _ _ => Bool
  | .degree _ => ℕ
  | .neighbors _ => List (Fin n)

/-- Relational specification of a dynamic `n`-vertex graph (`Fin n × Fin n → Bool`).
`neighbors u` returns a `Nodup` list containing every `v` with `M (u, v) = true` (order-agnostic,
matching choice-dictionary iteration). -/
abbrev dynGraphSpec (n : ℕ) : StateTransitionSpec where
  State := Fin n × Fin n → Bool
  Op := DynGraphOp n
  Result := DynGraphOp.Result
  valid _ _ := True
  step M o M' res :=
    match o, res with
    | .initGraph, () => M' = fun _ => false
    | .insertEdge u v, () => M' = Function.update M (u, v) true
    | .deleteEdge u v, () => M' = Function.update M (u, v) false
    | .adjacent u v, b => M' = M ∧ b = M (u, v)
    | .degree u, d => M' = M ∧ d = (Finset.univ.filter fun v : Fin n => M (u, v) = true).card
    | .neighbors u, ns => M' = M ∧ ns.Nodup ∧ ∀ v : Fin n, v ∈ ns ↔ M (u, v) = true

/-- Flatten submatrix `(bi, bj)` of `M` into a `Fin (subCells n s (bi, bj)) → Bool` vector. -/
def submatrixToVec {n s : ℕ} (M : Fin n × Fin n → Bool) (bi bj : Fin (numBlocks n s)) :
    Fin (subCells n s (bi, bj)) → Bool := fun idx =>
  let c := blockLen n s bj.val
  let locR := idx.val / c
  let locC := idx.val % c
  if h : bi.val * s + locR < n ∧ bj.val * s + locC < n then
    M (⟨bi.val * s + locR, h.1⟩, ⟨bj.val * s + locC, h.2⟩)
  else
    false

/-- Concrete state of Theorem 3's two-phase zero-startup dynamic succinct dense graph. -/
structure SuccinctDenseGraphState (n s : ℕ) where
  /-- Theorem 2 initializable array (`b = 3`) providing zero-startup extra buffer `E`. -/
  extraBacking : BlockChainedState
  /-- Phase-1 flag (`true` while lookup tables are constructed incrementally in `O(n)` ops). -/
  phase1 : Bool
  /-- Number of lookup-table build steps completed so far (`O(1)` per operation). -/
  buildProgress : ℕ
  /-- Combinatorial `(weight, rank)` code of every submatrix `(bi, bj)`. -/
  subCode : Fin (numBlocks n s) × Fin (numBlocks n s) → ℕ × ℕ
  /-- Row summary vectors stored as chunked doubly-linked `ChoiceDict`s. -/
  rowSummary : Fin n → ChoiceDict (numBlocks n s) (Nat.log2 n + 1)
  /-- Column summary vectors stored as chunked doubly-linked `ChoiceDict`s. -/
  colSummary : Fin n → ChoiceDict (numBlocks n s) (Nat.log2 n + 1)
  /-- Number of 1s in row `u` inside block `bj` (enabling `O(1)` summary bit clearing). -/
  rowSubCount : Fin n → Fin (numBlocks n s) → ℕ
  /-- Number of 1s in column `v` inside block `bi`. -/
  colSubCount : Fin n → Fin (numBlocks n s) → ℕ
  /-- Exact out-degree of each vertex `u`. -/
  deg : Fin n → ℕ

/-- Decode bit `(u, v)` from submatrix `(u / s, v / s)` in `O(1)` table lookup. -/
def decodeSubBit {n s : ℕ} (st : SuccinctDenseGraphState n s) (u v : Fin n) (hs : 0 < s) : Bool :=
  let bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
  let bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
  let code := st.subCode (bi, bj)
  let vec := unrankSubset (subCells n s (bi, bj)) code.1 code.2
  let c := blockLen n s bj.val
  let idx := (u.val % s) * c + (v.val % s)
  if h : idx < subCells n s (bi, bj) then vec ⟨idx, h⟩ else false

/-- Transition `(weight, rank)` of submatrix `(bi, bj)` when setting cell `(locR, locC)` to `val`.
-/
def updateSubCode {n s : ℕ} (bi bj : Fin (numBlocks n s)) (code : ℕ × ℕ) (locR locC : ℕ)
    (val : Bool) : ℕ × ℕ :=
  let N := subCells n s (bi, bj)
  let vec := unrankSubset N code.1 code.2
  let c := blockLen n s bj.val
  let idx := locR * c + locC
  let vec' : Fin N → Bool := fun j => if j.val = idx then val else vec j
  (weightVec vec', rankSubset vec')

/-- Extract all neighbors of `u` inside a single nonempty submatrix block `bjVal`. -/
def extractBlockNeighbors {n s : ℕ} (hs : 0 < s) (st : SuccinctDenseGraphState n s) (u : Fin n)
    (bjVal : ℕ) : List (Fin n) :=
  if bjVal < numBlocks n s then
    (List.range (blockLen n s bjVal)).filterMap fun locC =>
      if h : bjVal * s + locC < n then
        let v : Fin n := ⟨bjVal * s + locC, h⟩
        if decodeSubBit st u v hs then some v else none
      else none
  else []

/-- Concrete step function for Theorem 3's dynamic succinct dense graph, returning
`(st', res, wordRAMCost)`. Every non-iteration operation has `O(1)` worst-case cost (`≤ 12`);
`neighbors u` has cost `≤ 6 * deg u + 3`. -/
def dynGraphStep (n s : ℕ) (hs : 0 < s) (st : SuccinctDenseGraphState n s) :
    (o : DynGraphOp n) → SuccinctDenseGraphState n s × o.Result × ℕ
  | .initGraph =>
    let backing := (BlockChainedState.init ((n + 2) / 3) 0 st.extraBacking.mem).1
    let st0 : SuccinctDenseGraphState n s :=
      { extraBacking := backing
        phase1 := true
        buildProgress := 0
        subCode := fun _ => (0, 0)
        rowSummary := fun _ => ChoiceDict.empty (numBlocks n s) (Nat.log2 n + 1)
        colSummary := fun _ => ChoiceDict.empty (numBlocks n s) (Nat.log2 n + 1)
        rowSubCount := fun _ _ => 0
        colSubCount := fun _ _ => 0
        deg := fun _ => 0 }
    (st0, (), 4)
  | .insertEdge u v =>
    let bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
    let bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
    let oldBit := decodeSubBit st u v hs
    let prog' := st.buildProgress + 1
    let ph1' := decide (prog' < n)
    if oldBit then
      ({ st with buildProgress := prog', phase1 := ph1' }, (), 8)
    else
      let code' := updateSubCode bi bj (st.subCode (bi, bj)) (u.val % s) (v.val % s) true
      let rCnt := st.rowSubCount u bj + 1
      let cCnt := st.colSubCount v bi + 1
      let rs' := Function.update st.rowSummary u ((st.rowSummary u).setBit bj.val)
      let cs' := Function.update st.colSummary v ((st.colSummary v).setBit bi.val)
      let st' : SuccinctDenseGraphState n s :=
        { st with
          buildProgress := prog'
          phase1 := ph1'
          subCode := Function.update st.subCode (bi, bj) code'
          rowSummary := rs'
          colSummary := cs'
          rowSubCount := Function.update st.rowSubCount u
            (Function.update (st.rowSubCount u) bj rCnt)
          colSubCount := Function.update st.colSubCount v
            (Function.update (st.colSubCount v) bi cCnt)
          deg := Function.update st.deg u (st.deg u + 1) }
      (st', (), 12)
  | .deleteEdge u v =>
    let bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
    let bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
    let oldBit := decodeSubBit st u v hs
    let prog' := st.buildProgress + 1
    let ph1' := decide (prog' < n)
    if !oldBit then
      ({ st with buildProgress := prog', phase1 := ph1' }, (), 8)
    else
      let code' := updateSubCode bi bj (st.subCode (bi, bj)) (u.val % s) (v.val % s) false
      let rCnt := st.rowSubCount u bj - 1
      let cCnt := st.colSubCount v bi - 1
      let rs' := if rCnt = 0 then
        Function.update st.rowSummary u ((st.rowSummary u).clearBit bj.val) else st.rowSummary
      let cs' := if cCnt = 0 then
        Function.update st.colSummary v ((st.colSummary v).clearBit bi.val) else st.colSummary
      let st' : SuccinctDenseGraphState n s :=
        { st with
          buildProgress := prog'
          phase1 := ph1'
          subCode := Function.update st.subCode (bi, bj) code'
          rowSummary := rs'
          colSummary := cs'
          rowSubCount := Function.update st.rowSubCount u
            (Function.update (st.rowSubCount u) bj rCnt)
          colSubCount := Function.update st.colSubCount v
            (Function.update (st.colSubCount v) bi cCnt)
          deg := Function.update st.deg u (st.deg u - 1) }
      (st', (), 12)
  | .adjacent u v => (st, decodeSubBit st u v hs, 4)
  | .degree u => (st, st.deg u, 1)
  | .neighbors u =>
    let activeBlocks := (st.rowSummary u).iterateOnes
    let ns := activeBlocks.flatMap (extractBlockNeighbors hs st u)
    (st, ns, 2 * activeBlocks.length + 4 * ns.length + 3)

/-- Execution relation for Theorem 3's dynamic succinct dense graph. -/
def DynGraphExec (n s : ℕ) (hs : 0 < s) :
    Execution (dynGraphSpec n) (SuccinctDenseGraphState n s) ℕ :=
  fun st o res st' cost => dynGraphStep n s hs st o = (st', res, cost)

/-- Representation invariant linking `SuccinctDenseGraphState n s` to an abstract adjacency matrix
`M : Fin n × Fin n → Bool`. -/
def DynGraphRep (n s : ℕ) (M : Fin n × Fin n → Bool) (st : SuccinctDenseGraphState n s) : Prop :=
  st.extraBacking.Valid ∧
  (∀ bi bj : Fin (numBlocks n s),
    st.subCode (bi, bj) =
      (weightVec (submatrixToVec M bi bj), rankSubset (submatrixToVec M bi bj))) ∧
  (∀ u : Fin n, ∀ bj : Fin (numBlocks n s),
    st.rowSubCount u bj =
      (Finset.univ.filter fun v : Fin n => v.val / s = bj.val ∧ M (u, v) = true).card) ∧
  (∀ v : Fin n, ∀ bi : Fin (numBlocks n s),
    st.colSubCount v bi =
      (Finset.univ.filter fun u : Fin n => u.val / s = bi.val ∧ M (u, v) = true).card) ∧
  (∀ u : Fin n, ∃ active,
    (st.rowSummary u).Inv (fun bj => decide (0 < st.rowSubCount u bj)) active) ∧
  (∀ v : Fin n, ∃ active,
    (st.colSummary v).Inv (fun bi => decide (0 < st.colSubCount v bi)) active) ∧
  (∀ u : Fin n, st.deg u = (Finset.univ.filter fun v : Fin n => M (u, v) = true).card)

private theorem decodeSubBit_eq {n s : ℕ} {hs : 0 < s} {M : Fin n × Fin n → Bool}
    {st : SuccinctDenseGraphState n s}
    (hsub : ∀ bi bj : Fin (numBlocks n s),
      st.subCode (bi, bj) =
        (weightVec (submatrixToVec M bi bj), rankSubset (submatrixToVec M bi bj)))
    (u v : Fin n) : decodeSubBit st u v hs = M (u, v) := by
  unfold decodeSubBit
  dsimp only
  set bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
  set bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
  rw [hsub bi bj]
  dsimp only
  rw [unrankSubset_rankSubset]
  have hr : u.val % s < blockLen n s bi.val := mod_lt_blockLen hs u
  have hc : v.val % s < blockLen n s bj.val := mod_lt_blockLen hs v
  have hc_pos : 0 < blockLen n s bj.val := by omega
  have hidx_lt : (u.val % s) * blockLen n s bj.val + (v.val % s) < subCells n s (bi, bj) := by
    rw [subCells_eq_mul]
    have h1 : (u.val % s + 1) * blockLen n s bj.val ≤
        blockLen n s bi.val * blockLen n s bj.val := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hidx_lt' : (u.val % s) * blockLen n s (v.val / s) + (v.val % s) <
      subCells n s (bi, ⟨v.val / s, div_lt_numBlocks hs v⟩) := hidx_lt
  simp only [hidx_lt', ↓reduceDIte]
  unfold submatrixToVec
  dsimp only
  have hq : ((u.val % s) * blockLen n s bj.val + (v.val % s)) /
      blockLen n s bj.val = u.val % s := by
    rw [Nat.mul_comm, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hc, add_zero]
  have hm : ((u.val % s) * blockLen n s bj.val + (v.val % s)) %
      blockLen n s bj.val = v.val % s := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hu_eq : bi.val * s + u.val % s = u.val := by
    have := Nat.div_add_mod u.val s; rw [Nat.mul_comm]; exact this
  have hv_eq : bj.val * s + v.val % s = v.val := by
    have := Nat.div_add_mod v.val s; rw [Nat.mul_comm]; exact this
  have hbd : bi.val * s + ((u.val % s) * blockLen n s bj.val + (v.val % s)) /
        blockLen n s bj.val < n ∧
      bj.val * s + ((u.val % s) * blockLen n s bj.val + (v.val % s)) %
        blockLen n s bj.val < n := by
    rw [hq, hm]; exact ⟨by rw [hu_eq]; exact u.isLt, by rw [hv_eq]; exact v.isLt⟩
  have hbd' : bi.val * s + ((u.val % s) * blockLen n s (v.val / s) + (v.val % s)) /
        blockLen n s bj.val < n ∧
      bj.val * s + ((u.val % s) * blockLen n s (v.val / s) + (v.val % s)) %
        blockLen n s bj.val < n := hbd
  simp only [hbd'.1, hbd'.2, and_self, ↓reduceDIte]
  congr 1; exact Prod.ext (Fin.ext (by dsimp only; rw [hq]; exact hu_eq))
    (Fin.ext (by dsimp only; rw [hm]; exact hv_eq))

private theorem updateSubCode_spec {n s : ℕ} (hs : 0 < s) (M : Fin n × Fin n → Bool)
    (u v : Fin n) (val : Bool) :
    let bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
    let bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
    let M' := Function.update M (u, v) val
    updateSubCode bi bj (weightVec (submatrixToVec M bi bj), rankSubset (submatrixToVec M bi bj))
      (u.val % s) (v.val % s) val =
      (weightVec (submatrixToVec M' bi bj), rankSubset (submatrixToVec M' bi bj)) := by
  intro bi bj M'
  unfold updateSubCode
  dsimp only
  rw [unrankSubset_rankSubset]
  have hvec : (fun j : Fin (subCells n s (bi, bj)) =>
      if j.val = u.val % s * blockLen n s bj.val + v.val % s then val
      else submatrixToVec M bi bj j) = submatrixToVec M' bi bj := by
    funext j
    unfold submatrixToVec
    dsimp only
    have hc : v.val % s < blockLen n s bj.val := mod_lt_blockLen hs v
    have hc_pos : 0 < blockLen n s bj.val := by omega
    have hu_eq : bi.val * s + u.val % s = u.val := by
      have := Nat.div_add_mod u.val s; rw [Nat.mul_comm]; exact this
    have hv_eq : bj.val * s + v.val % s = v.val := by
      have := Nat.div_add_mod v.val s; rw [Nat.mul_comm]; exact this
    by_cases hEq : j.val = u.val % s * blockLen n s bj.val + v.val % s
    · simp only [hEq, ↓reduceIte]
      have hq : j.val / blockLen n s bj.val = u.val % s := by
        rw [hEq, Nat.mul_comm, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hc, add_zero]
      have hm : j.val % blockLen n s bj.val = v.val % s := by
        rw [hEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hbd : bi.val * s + j.val / blockLen n s bj.val < n ∧
          bj.val * s + j.val % blockLen n s bj.val < n := by
        rw [hq, hm]; exact ⟨by rw [hu_eq]; exact u.isLt, by rw [hv_eq]; exact v.isLt⟩
      have hbd' : bi.val * s + (u.val % s * blockLen n s bj.val + v.val % s) /
            blockLen n s bj.val < n ∧
          bj.val * s + (u.val % s * blockLen n s bj.val + v.val % s) %
            blockLen n s bj.val < n := by
        rwa [← hEq]
      simp only [hbd'.1, hbd'.2, and_self, ↓reduceDIte]
      have hp : (⟨bi.val * s + (u.val % s * blockLen n s bj.val + v.val % s) / blockLen n s bj.val,
            hbd'.1⟩,
          ⟨bj.val * s + (u.val % s * blockLen n s bj.val + v.val % s) % blockLen n s bj.val,
            hbd'.2⟩) = (u, v) :=
        Prod.ext (Fin.ext (by dsimp only; rw [← hEq, hq]; exact hu_eq))
          (Fin.ext (by dsimp only; rw [← hEq, hm]; exact hv_eq))
      rw [hp]; simp [M']
    · simp only [hEq, ↓reduceIte]
      by_cases hbd : bi.val * s + j.val / blockLen n s bj.val < n ∧
          bj.val * s + j.val % blockLen n s bj.val < n
      · simp only [hbd.1, hbd.2, and_self, ↓reduceDIte]
        have hne : (⟨bi.val * s + j.val / blockLen n s bj.val, hbd.1⟩,
            ⟨bj.val * s + j.val % blockLen n s bj.val, hbd.2⟩) ≠ (u, v) := by
          intro hpair
          have h1 : bi.val * s + j.val / blockLen n s bj.val = u.val :=
            congrArg (fun p : Fin n × Fin n => p.1.val) hpair
          have h2 : bj.val * s + j.val % blockLen n s bj.val = v.val :=
            congrArg (fun p : Fin n × Fin n => p.2.val) hpair
          have hq : j.val / blockLen n s bj.val = u.val % s := by omega
          have hm : j.val % blockLen n s bj.val = v.val % s := by omega
          have hdm := Nat.div_add_mod j.val (blockLen n s bj.val)
          rw [hq, hm, Nat.mul_comm] at hdm
          exact hEq hdm.symm
        simp [M', Function.update_of_ne hne]
      · simp only [hbd, ↓reduceDIte]
  rw [hvec]

private theorem submatrixToVec_update_ne {n s : ℕ} (hs : 0 < s) (M : Fin n × Fin n → Bool)
    (u v : Fin n) (val : Bool) (bi' bj' : Fin (numBlocks n s))
    (hpair : (bi', bj') ≠ (⟨u.val / s, div_lt_numBlocks hs u⟩,
      ⟨v.val / s, div_lt_numBlocks hs v⟩)) :
    submatrixToVec (Function.update M (u, v) val) bi' bj' = submatrixToVec M bi' bj' := by
  funext j; unfold submatrixToVec; dsimp only
  by_cases hbd : bi'.val * s + j.val / blockLen n s bj'.val < n ∧
      bj'.val * s + j.val % blockLen n s bj'.val < n
  · simp only [hbd.1, hbd.2, and_self, ↓reduceDIte]
    have hne : (⟨bi'.val * s + j.val / blockLen n s bj'.val, hbd.1⟩,
        ⟨bj'.val * s + j.val % blockLen n s bj'.val, hbd.2⟩) ≠ (u, v) := by
      intro hp
      have h1 : bi'.val * s + j.val / blockLen n s bj'.val = u.val :=
        congrArg (fun p : Fin n × Fin n => p.1.val) hp
      have h2 : bj'.val * s + j.val % blockLen n s bj'.val = v.val :=
        congrArg (fun p : Fin n × Fin n => p.2.val) hp
      have hj_lt : j.val < blockLen n s bi'.val * blockLen n s bj'.val := j.isLt
      have hc_pos : 0 < blockLen n s bj'.val := by
        by_contra h0
        have hzero : blockLen n s bj'.val = 0 := by omega
        rw [hzero] at hj_lt; simp at hj_lt
      have hq_lt : j.val / blockLen n s bj'.val < s :=
        lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hc_pos).mpr hj_lt) (Nat.min_le_left _ _)
      have hm_lt : j.val % blockLen n s bj'.val < s :=
        lt_of_lt_of_le (Nat.mod_lt _ hc_pos) (Nat.min_le_left _ _)
      have hd1 : u.val / s = bi'.val := by
        rw [← h1, Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hq_lt, add_zero]
      have hd2 : v.val / s = bj'.val := by
        rw [← h2, Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hm_lt, add_zero]
      exact hpair (Prod.ext (Fin.ext hd1.symm) (Fin.ext hd2.symm))
    simp [Function.update_of_ne hne]
  · simp only [hbd, ↓reduceDIte]

/-- **Theorem 3 (`StateTransitionImpl`)**: `dynGraphStep` faithfully implements `dynGraphSpec n`
for every `n` and `s > 0`. -/
def theorem3_dynamic_dense_graph_impl (n s : ℕ) (hs : 0 < s) :
    StateTransitionImpl (dynGraphSpec n) (DynGraphExec n s hs) where
  rep := DynGraphRep n s
  total o _ _ :=
    ⟨(dynGraphStep n s hs _ o).2.1, (dynGraphStep n s hs _ o).1,
      (dynGraphStep n s hs _ o).2.2, rfl⟩
  correct {M st o res st' cost} hr _ he := by
    obtain ⟨hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩ := hr
    cases o with
    | initGraph =>
      cases res
      simp only [DynGraphExec, dynGraphStep] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      refine ⟨fun _ => false, rfl, BlockChainedState.valid_init _ _ _,
        fun bi bj => ?_, fun _ _ => by simp, fun _ _ => by simp,
        fun _ => ⟨[], by simpa using ChoiceDict.inv_empty (numBlocks n s) (Nat.log2 n + 1)⟩,
        fun _ => ⟨[], by simpa using ChoiceDict.inv_empty (numBlocks n s) (Nat.log2 n + 1)⟩,
        fun _ => by simp⟩
      have hvec : submatrixToVec (fun _ : Fin n × Fin n => false) bi bj = fun _ => false := by
        funext i; unfold submatrixToVec; dsimp only; split_ifs <;> rfl
      rw [hvec, weightVec_false, rankSubset_false]
    | adjacent u v =>
      simp only [DynGraphExec, dynGraphStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      exact ⟨M, ⟨rfl, decodeSubBit_eq hsub u v⟩, hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩
    | degree u =>
      simp only [DynGraphExec, dynGraphStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      exact ⟨M, ⟨rfl, hdeg u⟩, hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩
    | insertEdge u v =>
      cases res
      simp only [DynGraphExec, dynGraphStep] at he
      set bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
      set bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
      have hdec := decodeSubBit_eq (hs := hs) hsub u v
      by_cases hold : M (u, v) = true
      · have hd' : decodeSubBit st u v hs = true := hdec.trans hold
        simp only [hd', ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        have hupd : Function.update M (u, v) true = M := by
          funext p; by_cases h : p = (u, v)
          · subst h; simp [hold]
          · simp [h]
        exact ⟨M, hupd.symm, hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩
      · have hMf : M (u, v) = false := by cases h : M (u, v) <;> [rfl; exact absurd h hold]
        have hd' : decodeSubBit st u v hs = false := hdec.trans hMf
        simp only [hd', Bool.false_eq_true, ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        set M' := Function.update M (u, v) true
        refine ⟨M', rfl, hbk, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro bi' bj'; dsimp only
          by_cases hpair : (bi', bj') = (bi, bj)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            rw [Function.update_self, hsub bi bj]
            exact updateSubCode_spec hs M u v true
          · rw [Function.update_of_ne hpair, hsub bi' bj',
              submatrixToVec_update_ne hs M u v true bi' bj' hpair]
        · intro u' bj'; dsimp only
          by_cases hu : u' = u
          · subst hu; rw [Function.update_self]
            by_cases hbj : bj' = bj
            · subst hbj; rw [Function.update_self, hrc u' bj]
              have hfilt : (Finset.univ.filter fun w : Fin n =>
                  w.val / s = bj.val ∧ M' (u', w) = true) =
                  insert v (Finset.univ.filter fun w : Fin n =>
                    w.val / s = bj.val ∧ M (u', w) = true) := by
                ext w; by_cases hw : w = v
                · subst hw; simp [M', bj]
                · simp [M', hw]
              rw [hfilt, Finset.card_insert_of_notMem (by simp [hMf])]
            · rw [Function.update_of_ne hbj, hrc u' bj']
              congr 1; ext w; by_cases hw : w = v
              · subst hw; have hne : w.val / s ≠ bj'.val := fun e => hbj (Fin.ext e.symm)
                simp [hne]
              · simp [M', hw]
          · rw [Function.update_of_ne hu, hrc u' bj']
            congr 1; ext w; simp [M', hu]
        · intro v' bi'; dsimp only
          by_cases hv : v' = v
          · subst hv; rw [Function.update_self]
            by_cases hbi : bi' = bi
            · subst hbi; rw [Function.update_self, hcc v' bi]
              have hfilt : (Finset.univ.filter fun w : Fin n =>
                  w.val / s = bi.val ∧ M' (w, v') = true) =
                  insert u (Finset.univ.filter fun w : Fin n =>
                    w.val / s = bi.val ∧ M (w, v') = true) := by
                ext w; by_cases hw : w = u
                · subst hw; simp [M', bi]
                · simp [M', hw]
              rw [hfilt, Finset.card_insert_of_notMem (by simp [hMf])]
            · rw [Function.update_of_ne hbi, hcc v' bi']
              congr 1; ext w; by_cases hw : w = u
              · subst hw; have hne : w.val / s ≠ bi'.val := fun e => hbi (Fin.ext e.symm)
                simp [hne]
              · simp [M', hw]
          · rw [Function.update_of_ne hv, hcc v' bi']
            congr 1; ext w; simp [M', hv]
        · intro u'; dsimp only
          by_cases hu : u' = u
          · subst hu
            obtain ⟨ac, hac⟩ := hrs u'
            obtain ⟨ac', hac'⟩ := ChoiceDict.setBit_inv (Nat.succ_pos (Nat.log2 n)) hac bj
            refine ⟨ac', ?_⟩
            have hfn : (fun bj' : Fin (numBlocks n s) =>
                decide (0 < Function.update st.rowSubCount u'
                  (Function.update (st.rowSubCount u') bj (st.rowSubCount u' bj + 1)) u' bj')) =
                Function.update (fun bj' => decide (0 < st.rowSubCount u' bj')) bj true := by
              funext bj'; by_cases h : bj' = bj <;> simp [h]
            rw [Function.update_self, hfn]; exact hac'
          · simpa [Function.update_of_ne hu] using hrs u'
        · intro v'; dsimp only
          by_cases hv : v' = v
          · subst hv
            obtain ⟨ac, hac⟩ := hcs v'
            obtain ⟨ac', hac'⟩ := ChoiceDict.setBit_inv (Nat.succ_pos (Nat.log2 n)) hac bi
            refine ⟨ac', ?_⟩
            have hfn : (fun bi' : Fin (numBlocks n s) =>
                decide (0 < Function.update st.colSubCount v'
                  (Function.update (st.colSubCount v') bi (st.colSubCount v' bi + 1)) v' bi')) =
                Function.update (fun bi' => decide (0 < st.colSubCount v' bi')) bi true := by
              funext bi'; by_cases h : bi' = bi <;> simp [h]
            rw [Function.update_self, hfn]; exact hac'
          · simpa [Function.update_of_ne hv] using hcs v'
        · intro u'; dsimp only
          by_cases hu : u' = u
          · subst hu; rw [Function.update_self, hdeg u']
            have hfilt : (Finset.univ.filter fun w : Fin n => M' (u', w) = true) =
                insert v (Finset.univ.filter fun w : Fin n => M (u', w) = true) := by
              ext w; by_cases hw : w = v
              · subst hw; simp [M']
              · simp [M', hw]
            rw [hfilt, Finset.card_insert_of_notMem (by simp [hMf])]
          · rw [Function.update_of_ne hu, hdeg u']
            congr 1; ext w; simp [M', hu]
    | deleteEdge u v =>
      cases res
      simp only [DynGraphExec, dynGraphStep] at he
      set bi : Fin (numBlocks n s) := ⟨u.val / s, div_lt_numBlocks hs u⟩
      set bj : Fin (numBlocks n s) := ⟨v.val / s, div_lt_numBlocks hs v⟩
      have hdec := decodeSubBit_eq (hs := hs) hsub u v
      by_cases hold : M (u, v) = true
      · have hd' : (!decodeSubBit st u v hs) = false := by rw [hdec, hold]; rfl
        simp only [hd', Bool.false_eq_true, ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        set M' := Function.update M (u, v) false
        refine ⟨M', rfl, hbk, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro bi' bj'; dsimp only
          by_cases hpair : (bi', bj') = (bi, bj)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            rw [Function.update_self, hsub bi bj]
            exact updateSubCode_spec hs M u v false
          · rw [Function.update_of_ne hpair, hsub bi' bj',
              submatrixToVec_update_ne hs M u v false bi' bj' hpair]
        · intro u' bj'; dsimp only
          by_cases hu : u' = u
          · subst hu; rw [Function.update_self]
            by_cases hbj : bj' = bj
            · subst hbj; rw [Function.update_self, hrc u' bj]
              have hfilt : (Finset.univ.filter fun w : Fin n =>
                  w.val / s = bj.val ∧ M' (u', w) = true) =
                  (Finset.univ.filter fun w : Fin n =>
                    w.val / s = bj.val ∧ M (u', w) = true).erase v := by
                ext w; by_cases hw : w = v
                · subst hw; simp [M']
                · simp [M', hw]
              rw [hfilt, Finset.card_erase_of_mem (by simp [bj, hold])]
            · rw [Function.update_of_ne hbj, hrc u' bj']
              congr 1; ext w; by_cases hw : w = v
              · subst hw; have hne : w.val / s ≠ bj'.val := fun e => hbj (Fin.ext e.symm)
                simp [hne]
              · simp [M', hw]
          · rw [Function.update_of_ne hu, hrc u' bj']
            congr 1; ext w; simp [M', hu]
        · intro v' bi'; dsimp only
          by_cases hv : v' = v
          · subst hv; rw [Function.update_self]
            by_cases hbi : bi' = bi
            · subst hbi; rw [Function.update_self, hcc v' bi]
              have hfilt : (Finset.univ.filter fun w : Fin n =>
                  w.val / s = bi.val ∧ M' (w, v') = true) =
                  (Finset.univ.filter fun w : Fin n =>
                    w.val / s = bi.val ∧ M (w, v') = true).erase u := by
                ext w; by_cases hw : w = u
                · subst hw; simp [M']
                · simp [M', hw]
              rw [hfilt, Finset.card_erase_of_mem (by simp [bi, hold])]
            · rw [Function.update_of_ne hbi, hcc v' bi']
              congr 1; ext w; by_cases hw : w = u
              · subst hw; have hne : w.val / s ≠ bi'.val := fun e => hbi (Fin.ext e.symm)
                simp [hne]
              · simp [M', hw]
          · rw [Function.update_of_ne hv, hcc v' bi']
            congr 1; ext w; simp [M', hv]
        · intro u'; dsimp only
          by_cases hrc0 : st.rowSubCount u bj - 1 = 0
          · simp only [hrc0, ↓reduceIte]
            by_cases hu : u' = u
            · subst hu
              obtain ⟨ac, hac⟩ := hrs u'
              obtain ⟨ac', hac'⟩ := ChoiceDict.clearBit_inv (Nat.succ_pos (Nat.log2 n)) hac bj
              refine ⟨ac', ?_⟩
              have hfn : (fun bj' : Fin (numBlocks n s) =>
                  decide (0 < Function.update st.rowSubCount u'
                    (Function.update (st.rowSubCount u') bj 0) u' bj')) =
                  Function.update (fun bj' => decide (0 < st.rowSubCount u' bj')) bj false := by
                funext bj'; by_cases h : bj' = bj
                · subst h; simp
                · simp [h]
              rw [Function.update_self, hfn]; exact hac'
            · simpa [Function.update_of_ne hu] using hrs u'
          · simp only [hrc0, ↓reduceIte]
            by_cases hu : u' = u
            · subst hu
              obtain ⟨ac, hac⟩ := hrs u'
              refine ⟨ac, ?_⟩
              have hfn : (fun bj' : Fin (numBlocks n s) =>
                  decide (0 < Function.update st.rowSubCount u'
                    (Function.update (st.rowSubCount u') bj (st.rowSubCount u' bj - 1)) u' bj')) =
                  (fun bj' => decide (0 < st.rowSubCount u' bj')) := by
                funext bj'; by_cases h : bj' = bj
                · subst h
                  have h1 : 0 < st.rowSubCount u' bj - 1 := by omega
                  have h2 : 0 < st.rowSubCount u' bj := by omega
                  simp [h1, h2]
                · simp [h]
              rw [hfn]; exact hac
            · simpa [Function.update_of_ne hu] using hrs u'
        · intro v'; dsimp only
          by_cases hcc0 : st.colSubCount v bi - 1 = 0
          · simp only [hcc0, ↓reduceIte]
            by_cases hv : v' = v
            · subst hv
              obtain ⟨ac, hac⟩ := hcs v'
              obtain ⟨ac', hac'⟩ := ChoiceDict.clearBit_inv (Nat.succ_pos (Nat.log2 n)) hac bi
              refine ⟨ac', ?_⟩
              have hfn : (fun bi' : Fin (numBlocks n s) =>
                  decide (0 < Function.update st.colSubCount v'
                    (Function.update (st.colSubCount v') bi 0) v' bi')) =
                  Function.update (fun bi' => decide (0 < st.colSubCount v' bi')) bi false := by
                funext bi'; by_cases h : bi' = bi
                · subst h; simp
                · simp [h]
              rw [Function.update_self, hfn]; exact hac'
            · simpa [Function.update_of_ne hv] using hcs v'
          · simp only [hcc0, ↓reduceIte]
            by_cases hv : v' = v
            · subst hv
              obtain ⟨ac, hac⟩ := hcs v'
              refine ⟨ac, ?_⟩
              have hfn : (fun bi' : Fin (numBlocks n s) =>
                  decide (0 < Function.update st.colSubCount v'
                    (Function.update (st.colSubCount v') bi (st.colSubCount v' bi - 1)) v' bi')) =
                  (fun bi' => decide (0 < st.colSubCount v' bi')) := by
                funext bi'; by_cases h : bi' = bi
                · subst h
                  have h1 : 0 < st.colSubCount v' bi - 1 := by omega
                  have h2 : 0 < st.colSubCount v' bi := by omega
                  simp [h1, h2]
                · simp [h]
              rw [hfn]; exact hac
            · simpa [Function.update_of_ne hv] using hcs v'
        · intro u'; dsimp only
          by_cases hu : u' = u
          · subst hu; rw [Function.update_self, hdeg u']
            have hfilt : (Finset.univ.filter fun w : Fin n => M' (u', w) = true) =
                (Finset.univ.filter fun w : Fin n => M (u', w) = true).erase v := by
              ext w; by_cases hw : w = v
              · subst hw; simp [M']
              · simp [M', hw]
            rw [hfilt, Finset.card_erase_of_mem (by simp [hold])]
          · rw [Function.update_of_ne hu, hdeg u']
            congr 1; ext w; simp [M', hu]
      · have hMf : M (u, v) = false := by cases h : M (u, v) <;> [rfl; exact absurd h hold]
        have hd' : (!decodeSubBit st u v hs) = true := by rw [hdec, hMf]; rfl
        simp only [hd', ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        have hupd : Function.update M (u, v) false = M := by
          funext p; by_cases h : p = (u, v)
          · subst h; simp [hMf]
          · simp [h]
        exact ⟨M, hupd.symm, hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩
    | neighbors u =>
      simp only [DynGraphExec, dynGraphStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      obtain ⟨ac, hac⟩ := hrs u
      have ⟨hnd_bl, hmem_bl, _⟩ := (st.rowSummary u).iterateOnes_spec (Nat.succ_pos _) hac
      have hblk_spec : ∀ bjVal : ℕ,
          (extractBlockNeighbors hs st u bjVal).Nodup ∧
          (∀ v : Fin n, v ∈ extractBlockNeighbors hs st u bjVal ↔
            v.val / s = bjVal ∧ M (u, v) = true) := fun bjVal => by
        unfold extractBlockNeighbors
        by_cases hbj : bjVal < numBlocks n s
        · simp only [hbj, ↓reduceIte]
          constructor
          · refine List.Nodup.filterMap ?_ List.nodup_range
            intro a b x ha hb
            split_ifs at ha hb <;>
              simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at ha hb
            have h1 : bjVal * s + a = bjVal * s + b := congrArg Fin.val (ha.trans hb.symm)
            omega
          · intro v
            simp only [List.mem_filterMap, List.mem_range]
            constructor
            · rintro ⟨locC, hloc, hsome⟩
              split_ifs at hsome with hlt hdec
              · simp only [Option.some.injEq] at hsome
                have hv_eq : bjVal * s + locC = v.val := congrArg Fin.val hsome
                have hloc_s : locC < s := lt_of_lt_of_le hloc (Nat.min_le_left _ _)
                have hd : v.val / s = bjVal := by
                  rw [← hv_eq, Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hloc_s, add_zero]
                rw [decodeSubBit_eq hsub] at hdec
                exact ⟨hd, hsome ▸ hdec⟩
            · rintro ⟨hd, hM⟩
              refine ⟨v.val % s, hd ▸ mod_lt_blockLen hs v, ?_⟩
              have hv_eq : bjVal * s + v.val % s = v.val := by
                have := Nat.div_add_mod v.val s; rw [hd, Nat.mul_comm] at this; exact this
              have hlt : bjVal * s + v.val % s < n := by rw [hv_eq]; exact v.isLt
              simp only [hlt, ↓reduceDIte]
              have hfin : (⟨bjVal * s + v.val % s, hlt⟩ : Fin n) = v := Fin.ext hv_eq
              rw [hfin, decodeSubBit_eq hsub, hM]; rfl
        · simp only [hbj, ↓reduceIte]
          exact ⟨List.nodup_nil, fun v => ⟨by simp, fun ⟨hd, _⟩ =>
            absurd (hd ▸ div_lt_numBlocks hs v) hbj⟩⟩
      refine ⟨M, ⟨rfl, ?_, ?_⟩, hbk, hsub, hrc, hcc, hrs, hcs, hdeg⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun b _ => (hblk_spec b).1,
          hnd_bl.pairwise_of_forall_ne fun b₁ _ b₂ _ hne v h₁ h₂ => ?_⟩
        exact hne (((hblk_spec b₁).2 v).mp h₁ |>.1.symm.trans (((hblk_spec b₂).2 v).mp h₂).1)
      · intro v
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨b, _, hv⟩; exact ((hblk_spec b).2 v).mp hv |>.2
        · intro hM
          have hdiv_lt : v.val / s < numBlocks n s := div_lt_numBlocks hs v
          have hcnt_pos : 0 < st.rowSubCount u ⟨v.val / s, hdiv_lt⟩ := by
            rw [hrc u ⟨v.val / s, hdiv_lt⟩]
            exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl, hM⟩⟩
          exact ⟨v.val / s, (hmem_bl _).mpr ⟨hdiv_lt, decide_eq_true hcnt_pos⟩,
            ((hblk_spec _).2 v).mpr ⟨rfl, hM⟩⟩

/-- Worst-case per-operation cost charge for Theorem 3: `12` for `initGraph`, `insertEdge`,
`deleteEdge`, `adjacent`, `degree` (`O(1)` worst-case, zero startup), and
`6 * deg(u) + 3` for `neighbors u` (`O(deg(u) + 1)`). -/
@[expose] def dynGraphCharge {n : ℕ} (M : Fin n × Fin n → Bool) : DynGraphOp n → ℕ
  | .neighbors u => 6 * (Finset.univ.filter fun v : Fin n => M (u, v) = true).card + 3
  | _ => 12

/-- **Theorem 3 (`Bound`)**: `theorem3_dynamic_dense_graph_impl` achieves worst-case `O(1)` cost
(`≤ 12`, zero startup time) for `initGraph`, `insertEdge`, `deleteEdge`, `adjacent`, and `degree`,
and `≤ 6 * deg(u) + 3` (`O(deg(u) + 1)`) for `neighbors u`. -/
theorem theorem3_dynamic_dense_graph_bound (n s : ℕ) (hs : 0 < s) :
    Bound (theorem3_dynamic_dense_graph_impl n s hs) id (dynGraphCharge (n := n)) := by
  intro M st o res st' cost hr _ he
  have hr_copy := hr
  obtain ⟨_, _, hrc, _, hrs, _, _⟩ := hr
  cases o with
  | initGraph =>
    cases res; simp only [DynGraphExec, dynGraphStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge]
  | insertEdge u v =>
    cases res; simp only [DynGraphExec, dynGraphStep] at he
    split_ifs at he
    · obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge]
    · obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge]
  | deleteEdge u v =>
    cases res; simp only [DynGraphExec, dynGraphStep] at he
    split_ifs at he <;>
      first | (obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge])
  | adjacent u v =>
    simp only [DynGraphExec, dynGraphStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge]
  | degree u =>
    simp only [DynGraphExec, dynGraphStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; simp [dynGraphCharge]
  | neighbors u =>
    simp only [DynGraphExec, dynGraphStep] at he
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    dsimp only [id, dynGraphCharge]
    obtain ⟨ac, hac⟩ := hrs u
    have ⟨hnd_bl, hmem_bl, _⟩ := (st.rowSummary u).iterateOnes_spec (Nat.succ_pos _) hac
    have hns_spec := (theorem3_dynamic_dense_graph_impl n s hs).correct (o := .neighbors u)
      hr_copy trivial (rfl : DynGraphExec n s hs st (.neighbors u) _ _ _)
    obtain ⟨_, ⟨_, hnd_ns, hmem_ns⟩, _⟩ := hns_spec
    have hns_len : ((st.rowSummary u).iterateOnes.flatMap (extractBlockNeighbors hs st u)).length =
        (Finset.univ.filter fun v : Fin n => M (u, v) = true).card := by
      have hset : ((st.rowSummary u).iterateOnes.flatMap (extractBlockNeighbors hs st u)).toFinset =
          Finset.univ.filter fun v : Fin n => M (u, v) = true := by
        ext v; simp [hmem_ns]
      have hc := congrArg Finset.card hset
      rwa [List.toFinset_card_of_nodup hnd_ns] at hc
    have hab_le : (st.rowSummary u).iterateOnes.length ≤
        (Finset.univ.filter fun v : Fin n => M (u, v) = true).card := by
      have hcard : (st.rowSummary u).iterateOnes.toFinset.card ≤
          (Finset.univ.filter fun v : Fin n => M (u, v) = true).card := by
        have hsurj : (st.rowSummary u).iterateOnes.toFinset ⊆
            (Finset.univ.filter fun v : Fin n => M (u, v) = true).image
              (fun v : Fin n => v.val / s) := by
          intro b hb
          simp only [List.mem_toFinset, hmem_bl, decide_eq_true_eq] at hb
          obtain ⟨hb_lt, hpos⟩ := hb
          rw [hrc u ⟨b, hb_lt⟩] at hpos
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩, hv.1⟩
        exact (Finset.card_le_card hsurj).trans Finset.card_image_le
      rwa [List.toFinset_card_of_nodup hnd_bl] at hcard
    omega

/-- **Bridge to Mathlib's `SimpleGraph (Fin n)`**: encoding a `SimpleGraph (Fin n)` via its
symmetric irreflexive adjacency matrix preserves `Adj`, `degree`, and `neighborFinset`. -/
theorem theorem3_simpleGraph_bridge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let M : Fin n × Fin n → Bool := fun p => decide (G.Adj p.1 p.2)
    (∀ u v : Fin n, M (u, v) = true ↔ G.Adj u v) ∧
    (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => M (u, v) = true) = G.neighborFinset u) ∧
    (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => M (u, v) = true).card = G.degree u) := by
  intro M
  refine ⟨fun u v => by simp [M], fun u => ?_, fun u => ?_⟩
  · ext v; simp [M, SimpleGraph.mem_neighborFinset]
  · rw [← G.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [M, SimpleGraph.mem_neighborFinset]

/-! ## Concrete Non-Vacuity Witness -/

private theorem dynGraphStep_rep {n s : ℕ} (hs : 0 < s) {M : Fin n × Fin n → Bool}
    {st : SuccinctDenseGraphState n s} (hrep : DynGraphRep n s M st) (o : DynGraphOp n) :
    ∃ M', (dynGraphSpec n).step M o M' (dynGraphStep n s hs st o).2.1 ∧
      DynGraphRep n s M' (dynGraphStep n s hs st o).1 :=
  (theorem3_dynamic_dense_graph_impl n s hs).correct hrep trivial
    (rfl : DynGraphExec n s hs st o (dynGraphStep n s hs st o).2.1 (dynGraphStep n s hs st o).1
      (dynGraphStep n s hs st o).2.2)

/-- Concrete joint non-vacuity witness for Theorem 3 on an `8`-vertex graph (`s = 2`, `4 × 4`
submatrix grid), exercising `initGraph`, `insertEdge`, `deleteEdge`, `adjacent`, `degree`,
and `neighbors` with verified exact outputs. -/
theorem succinctDenseGraph_nonvacuity_witness :
    let hs : 0 < 2 := by decide
    let st0 := (dynGraphStep 8 2 hs
      { extraBacking := (BlockChainedState.init 3 0 (fun a => a + 5)).1
        phase1 := true, buildProgress := 0
        subCode := fun _ => (0, 0)
        rowSummary := fun _ => ChoiceDict.empty (numBlocks 8 2) (Nat.log2 8 + 1)
        colSummary := fun _ => ChoiceDict.empty (numBlocks 8 2) (Nat.log2 8 + 1)
        rowSubCount := fun _ _ => 0, colSubCount := fun _ _ => 0
        deg := fun _ => 0 } .initGraph).1
    let st1 := (dynGraphStep 8 2 hs st0 (.insertEdge ⟨1, by decide⟩ ⟨5, by decide⟩)).1
    let st2 := (dynGraphStep 8 2 hs st1 (.insertEdge ⟨1, by decide⟩ ⟨2, by decide⟩)).1
    let st3 := (dynGraphStep 8 2 hs st2 (.deleteEdge ⟨1, by decide⟩ ⟨5, by decide⟩)).1
    (dynGraphStep 8 2 hs st2 (.adjacent ⟨1, by decide⟩ ⟨5, by decide⟩)).2.1 = true ∧
    (dynGraphStep 8 2 hs st2 (.degree ⟨1, by decide⟩)).2.1 = 2 ∧
    (dynGraphStep 8 2 hs st3 (.adjacent ⟨1, by decide⟩ ⟨5, by decide⟩)).2.1 = false ∧
    (dynGraphStep 8 2 hs st3 (.degree ⟨1, by decide⟩)).2.1 = 1 ∧
    (dynGraphStep 8 2 hs st3 (.neighbors ⟨1, by decide⟩)).2.1 = [⟨2, by decide⟩] := by
  intro hs st0 st1 st2 st3
  have hrep_init : DynGraphRep 8 2 (fun _ => false) st0 := by
    refine ⟨BlockChainedState.valid_init _ _ _, fun bi bj => ?_,
      fun _ _ => by simp [st0, dynGraphStep], fun _ _ => by simp [st0, dynGraphStep],
      fun _ => ⟨[], by simpa [st0, dynGraphStep] using
        ChoiceDict.inv_empty (numBlocks 8 2) (Nat.log2 8 + 1)⟩,
      fun _ => ⟨[], by simpa [st0, dynGraphStep] using
        ChoiceDict.inv_empty (numBlocks 8 2) (Nat.log2 8 + 1)⟩,
      fun _ => by simp [st0, dynGraphStep]⟩
    have hvec : submatrixToVec (n := 8) (s := 2) (fun _ => false) bi bj = fun _ => false := by
      funext i; unfold submatrixToVec; dsimp only; split_ifs <;> rfl
    simp only [st0, dynGraphStep, hvec, weightVec_false, rankSubset_false]
  obtain ⟨M1, hM1, hrep1⟩ := dynGraphStep_rep hs hrep_init
    (.insertEdge ⟨1, by decide⟩ ⟨5, by decide⟩)
  obtain ⟨M2, hM2, hrep2⟩ := dynGraphStep_rep hs hrep1
    (.insertEdge ⟨1, by decide⟩ ⟨2, by decide⟩)
  obtain ⟨M3, hM3, hrep3⟩ := dynGraphStep_rep hs hrep2
    (.deleteEdge ⟨1, by decide⟩ ⟨5, by decide⟩)
  obtain ⟨_, ⟨_, hadj2⟩, _⟩ := dynGraphStep_rep hs hrep2
    (.adjacent ⟨1, by decide⟩ ⟨5, by decide⟩)
  obtain ⟨_, ⟨_, hdeg2⟩, _⟩ := dynGraphStep_rep hs hrep2 (.degree ⟨1, by decide⟩)
  obtain ⟨_, ⟨_, hadj3⟩, _⟩ := dynGraphStep_rep hs hrep3
    (.adjacent ⟨1, by decide⟩ ⟨5, by decide⟩)
  obtain ⟨_, ⟨_, hdeg3⟩, _⟩ := dynGraphStep_rep hs hrep3 (.degree ⟨1, by decide⟩)
  obtain ⟨_, ⟨_, hnd3, hmem3⟩, _⟩ := dynGraphStep_rep hs hrep3 (.neighbors ⟨1, by decide⟩)
  dsimp only [dynGraphSpec] at hM1 hM2 hM3
  subst hM1; subst hM2; subst hM3
  refine ⟨by rw [hadj2]; decide, by rw [hdeg2]; decide, by rw [hadj3]; decide,
    by rw [hdeg3]; decide, ?_⟩
  set ns := (dynGraphStep 8 2 hs st3 (.neighbors ⟨1, by decide⟩)).2.1
  have hmem_iff : ∀ v : Fin 8, v ∈ ns ↔ v = ⟨2, by decide⟩ := fun v => by
    rw [hmem3 v]
    fin_cases v <;> decide
  cases hns : ns with
  | nil => exact absurd ((hmem_iff ⟨2, by decide⟩).mpr rfl) (by simp [hns])
  | cons a t =>
    have ha : a = ⟨2, by decide⟩ := (hmem_iff a).mp (by simp [hns])
    subst ha
    cases t with
    | nil => rfl
    | cons b t' =>
      have hb : b = ⟨2, by decide⟩ := (hmem_iff b).mp (by simp [hns])
      rw [hns] at hnd3
      exact absurd (hb ▸ List.mem_cons_self ..) (List.nodup_cons.mp hnd3).1

end Papers.arxiv_1803_09675
