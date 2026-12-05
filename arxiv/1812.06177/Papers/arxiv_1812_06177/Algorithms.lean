module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cliff Liu, Robert E. Tarjan, "Simple
   Concurrent Labeling Algorithms for Connected Components", arXiv:1812.06177,
   https://arxiv.org/abs/1812.06177. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06177.Framework

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concurrent Labeling Algorithms, Correctness, Equivalences, and Basic Invariants

This module formalizes Section 3 and the opening preliminaries of
Section 5 of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent
Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

## Main definitions

* `AlgState`, `initState`, `Algo`: the state and enumeration of all seven algorithms
  `P`, `E`, `A`, `R`, `RA`, `S`, and `SA`.
* `connectMsgs`, `parentConnectMsgs`, `extendedConnectMsgs`, `updateParents`,
  `rootUpdateParents`, `alterEdges`, `alterEdgesKeepLoops`: the exact message-passing, update,
  and edge-alteration operations of Section 3 and Section 5.
* `connectStep`, `shortcutStep`, `alterStep`, `roundStep`, `runRounds`, `stableRound`,
  `totalRounds`: round-by-round execution and termination time.
* `isGreenAltering`, `isGreenNonAltering`, `isGreen`: the vertex colorings of Section 5.

## Main results

* `runRounds_keepLoops_equiv`: retaining self-loops in `alter` leaves all parent updates
  unchanged in every round of `A`, `RA`, and `SA`.
* `not_R_RA_same_parent_updates` (refutation of Theorem 2 `\label{rr_same}`): on the connected
  8-vertex path `0 - 7 - 2 - 3 - 4 - 5 - 6 - 1`, algorithms `R` and `RA` agree for rounds 1 and 2
  but perform different parent updates in round 3 (`RA` terminates in 3 rounds while `R` needs 4).
* `algoS_eq_algoSA`: algorithms `S` and `SA` perform identical parent updates in every round
  (Section 3, line 311).
* `algoA_ne_algoP`: algorithms `A` and `P` do not perform identical parent updates (Figure 1).
* `path_lemma`: every algorithm maintains a path of current edges between
  any two tree roots in the same connected component.
* `correctness`: every algorithm terminates in finitely many rounds with
  one flat tree per connected component, labeling every vertex with the minimum vertex of its
  component.
* `connect_green`, `connect_green_strong` (Remark after Lemma 6),
  and `parent_monotone`.
-/

public section

namespace Papers.arxiv_1812_06177

/-! ### Section 3.1: Algorithm States, Primitives, and Execution -/

section Definitions

variable {V : Type*}

/-- State of a concurrent labeling algorithm: current parent map and current undirected edge
set. Non-altering algorithms (`P`, `E`, `R`, `S`) keep `edges` fixed at `G.edgeFinset`. -/
@[ext]
structure AlgState (V : Type*) where
  /-- Current parent (label) of each vertex. -/
  parent : V → V
  /-- Current set of undirected edges (possibly including self-loops in the loop-preserving
  analysis model). -/
  edges : Finset (Sym2 V)

/-- The seven concurrent labeling algorithms studied in the paper. -/
inductive Algo where
  /-- `P`: `parent-connect; update; shortcut`. -/
  | P
  /-- `E`: `extended-connect; update; shortcut`. -/
  | E
  /-- `A`: `connect; update; shortcut; alter`. -/
  | A
  /-- `R`: `parent-connect; root-update; shortcut`. -/
  | R
  /-- `RA`: `connect; root-update; shortcut; alter`. -/
  | RA
  /-- `S`: `parent-connect; root-update; repeat shortcut until flat`. -/
  | S
  /-- `SA`: `connect; root-update; repeat shortcut until flat; alter`. -/
  | SA
  deriving DecidableEq

/-- Initial state for a simple graph `G`: every vertex is its own parent (`id`) and the current
edge set is `G.edgeFinset`. -/
def initState [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    AlgState V where
  parent := id
  edges := G.edgeFinset

/-- `\textsc{update}`: replace each vertex `v`'s parent by the minimum of `v.p` and all vertices
received by `v`. -/
def updateParents [LinearOrder V] (p : V → V) (msgs : V → Finset V) : V → V :=
  fun v ↦ (insert (p v) (msgs v)).min' (Finset.insert_nonempty _ _)

/-- `\textsc{root-update}`: replace each root `v`'s parent by the minimum of `v.p` and all
vertices received by `v`, leaving non-roots unchanged. -/
def rootUpdateParents [LinearOrder V] (p : V → V) (msgs : V → Finset V) : V → V :=
  fun v ↦ if p v = v then updateParents p msgs v else p v

/-- `\textsc{alter}` (Section 3): replace each edge `s(a, b)` by `s(p a, p b)` and delete loops
(`p a = p b`). -/
def alterEdges [DecidableEq V] (p : V → V) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (E.image (Sym2.map p)).filter (fun e ↦ ¬ e.IsDiag)

/-- Loop-preserving `\textsc{alter}` (Section 5 analysis): replace each edge `s(a, b)` by
`s(p a, p b)` without deleting self-loops. -/
def alterEdgesKeepLoops [DecidableEq V] (p : V → V) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.image (Sym2.map p)

/-- Messages received by vertex `v` under `\textsc{connect}`: each edge `s(a, b) ∈ E` sends
`min a b` to `max a b`. Equivalently, `v` receives all `w ≤ v` with `s(w, v) ∈ E`. -/
def connectMsgs [Fintype V] [LinearOrder V] (E : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter (fun w ↦ w ≤ v ∧ s(w, v) ∈ E)

/-- Messages received by vertex `v` under `\textsc{parent-connect}`: each edge `s(a, b) ∈ E`
sends `min (p a) (p b)` to `max (p a) (p b)`. -/
def parentConnectMsgs [Fintype V] [LinearOrder V] (E : Finset (Sym2 V)) (p : V → V) (v : V) :
    Finset V :=
  connectMsgs (E.image (Sym2.map p)) v

/-- Messages received by vertex `v` under `\textsc{extended-connect}`: for each edge `s(a, b)`
with `p b ≤ p a`, `p b` is sent to both `a` and `p a`. -/
def extendedConnectMsgs [Fintype V] [LinearOrder V] (E : Finset (Sym2 V)) (p : V → V) (v : V) :
    Finset V :=
  Finset.univ.filter (fun w ↦
    ∃ a b : V, s(a, b) ∈ E ∧ p b ≤ p a ∧ w = p b ∧ (v = a ∨ v = p a))

/-- The combined connect + update phase preceding `shortcut` in one round of `alg`. -/
def connectStep [Fintype V] [LinearOrder V] (alg : Algo) (s : AlgState V) : V → V :=
  match alg with
  | .P  => updateParents s.parent (parentConnectMsgs s.edges s.parent)
  | .E  => updateParents s.parent (extendedConnectMsgs s.edges s.parent)
  | .A  => updateParents s.parent (connectMsgs s.edges)
  | .R  => rootUpdateParents s.parent (parentConnectMsgs s.edges s.parent)
  | .RA => rootUpdateParents s.parent (connectMsgs s.edges)
  | .S  => rootUpdateParents s.parent (parentConnectMsgs s.edges s.parent)
  | .SA => rootUpdateParents s.parent (connectMsgs s.edges)

/-- The shortcut phase of one round of `alg`: one `shortcut` for `P, E, A, R, RA`, and full
flattening (`repeat shortcut until no parent changes`) for `S, SA`. -/
def shortcutStep [Fintype V] (alg : Algo) (p : V → V) : V → V :=
  match alg with
  | .S | .SA => flatten p
  | _        => shortcut p

/-- The edge-alteration phase at the end of one round of `alg`. -/
def alterStep [DecidableEq V] (alg : Algo) (keepLoops : Bool) (p : V → V) (E : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  match alg with
  | .A | .RA | .SA => if keepLoops then alterEdgesKeepLoops p E else alterEdges p E
  | _              => E

/-- One complete round of algorithm `alg` (optionally retaining self-loops in `alter`). -/
def roundStep [Fintype V] [LinearOrder V] (alg : Algo) (keepLoops : Bool)
    (s : AlgState V) : AlgState V :=
  let p₁ := connectStep alg s
  let p₂ := shortcutStep alg p₁
  ⟨p₂, alterStep alg keepLoops p₂ s.edges⟩

/-- State of algorithm `alg` on graph `G` after `k` rounds. -/
def runRounds [Fintype V] [LinearOrder V] (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) : AlgState V :=
  (roundStep alg keepLoops)^[k] (initState G)

/-- Whether algorithm `alg` uses edge alteration (`A`, `RA`, `SA`). -/
def Algo.usesAlter : Algo → Bool
  | .A | .RA | .SA => true
  | _              => false

/-- Whether algorithm `alg` uses root-only updating (`R`, `RA`, `S`, `SA`). -/
def Algo.usesRootUpdate : Algo → Bool
  | .R | .RA | .S | .SA => true
  | _                   => false

/-- Vertex color in altering algorithms (`A`, `RA`, `SA`): green iff root or incident to a
current edge. -/
def isGreenAltering (s : AlgState V) (v : V) : Prop :=
  isRoot s.parent v ∨ ∃ e ∈ s.edges, v ∈ e

/-- Vertex color in non-altering algorithms (`P`, `E`, `R`, `S`): red iff leaf, green otherwise. -/
def isGreenNonAltering (p : V → V) (v : V) : Prop :=
  ¬ isLeaf p v

/-- Unified green-vertex predicate of Section 5 for any algorithm `alg`. -/
def isGreen (alg : Algo) (s : AlgState V) (v : V) : Prop :=
  if alg.usesAlter then isGreenAltering s v else isGreenNonAltering s.parent v

lemma isGreenAltering_iff {s : AlgState V} {v : V} :
    isGreenAltering s v ↔ isRoot s.parent v ∨ ∃ e ∈ s.edges, v ∈ e :=
  Iff.rfl

lemma isGreenNonAltering_iff {p : V → V} {v : V} :
    isGreenNonAltering p v ↔ ¬ isLeaf p v :=
  Iff.rfl

lemma isGreen_iff {alg : Algo} {s : AlgState V} {v : V} :
    isGreen alg s v ↔
      if alg.usesAlter then isGreenAltering s v else isGreenNonAltering s.parent v :=
  Iff.rfl

instance instDecidablePredIsGreenAltering [LinearOrder V] (s : AlgState V) :
    DecidablePred (isGreenAltering s) :=
  fun v ↦ inferInstanceAs (Decidable (isRoot s.parent v ∨ ∃ e ∈ s.edges, v ∈ e))

instance instDecidablePredIsGreenNonAltering [Fintype V] [LinearOrder V] (p : V → V) :
    DecidablePred (isGreenNonAltering p) :=
  fun v ↦ inferInstanceAs (Decidable (¬ isLeaf p v))

instance instDecidablePredIsGreen [Fintype V] [LinearOrder V] (alg : Algo) (s : AlgState V) :
    DecidablePred (isGreen alg s) :=
  fun _ ↦ decidable_of_iff' _ isGreen_iff

lemma usesAlter_S : Algo.S.usesAlter = false := by rfl

lemma usesAlter_R : Algo.R.usesAlter = false := by rfl

lemma usesAlter_E : Algo.E.usesAlter = false := by rfl

lemma usesAlter_P : Algo.P.usesAlter = false := by rfl

lemma usesAlter_A : Algo.A.usesAlter = true := by rfl

lemma usesAlter_RA : Algo.RA.usesAlter = true := by rfl

lemma usesAlter_SA : Algo.SA.usesAlter = true := by rfl

end Definitions

/-! ### Section 3.2: Basic API for Messages, Updates, and Monotonicity -/

section UpdateAPI

variable {V : Type*} [LinearOrder V]

lemma updateParents_le_self (p : V → V) (msgs : V → Finset V) (v : V) :
    updateParents p msgs v ≤ p v :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma updateParents_le_of_mem (p : V → V) (msgs : V → Finset V) {v w : V} (hw : w ∈ msgs v) :
    updateParents p msgs v ≤ w :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem hw)

lemma le_updateParents_iff (p : V → V) (msgs : V → Finset V) {v x : V} :
    x ≤ updateParents p msgs v ↔ x ≤ p v ∧ ∀ w ∈ msgs v, x ≤ w := by
  simp [updateParents, Finset.le_min'_iff]

lemma updateParents_mem (p : V → V) (msgs : V → Finset V) (v : V) :
    updateParents p msgs v = p v ∨ updateParents p msgs v ∈ msgs v := by
  have hmem := Finset.min'_mem (insert (p v) (msgs v)) (Finset.insert_nonempty _ _)
  simpa [updateParents] using hmem

lemma rootUpdateParents_le_self (p : V → V) (msgs : V → Finset V) (v : V) :
    rootUpdateParents p msgs v ≤ p v := by
  unfold rootUpdateParents
  split_ifs
  · exact updateParents_le_self p msgs v
  · exact le_rfl

lemma rootUpdateParents_eq_of_not_root (p : V → V) (msgs : V → Finset V) {v : V}
    (hne : p v ≠ v) :
    rootUpdateParents p msgs v = p v := by
  simp [rootUpdateParents, hne]

lemma rootUpdateParents_of_root (p : V → V) (msgs : V → Finset V) {v : V} (hr : p v = v) :
    rootUpdateParents p msgs v = updateParents p msgs v := by
  simp [rootUpdateParents, hr]

lemma rootUpdateParents_mem (p : V → V) (msgs : V → Finset V) (v : V) :
    rootUpdateParents p msgs v = p v ∨ (p v = v ∧ rootUpdateParents p msgs v ∈ msgs v) := by
  by_cases hr : p v = v
  · rw [rootUpdateParents_of_root p msgs hr]
    rcases updateParents_mem p msgs v with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hr, h⟩
  · exact Or.inl (rootUpdateParents_eq_of_not_root p msgs hr)

end UpdateAPI

section AlterAPI

variable {V : Type*} [DecidableEq V]

lemma mem_alterEdgesKeepLoops {p : V → V} {E : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ alterEdgesKeepLoops p E ↔ ∃ e' ∈ E, Sym2.map p e' = e := by
  simp [alterEdgesKeepLoops]

lemma mem_alterEdges {p : V → V} {E : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ alterEdges p E ↔ (∃ e' ∈ E, Sym2.map p e' = e) ∧ ¬ e.IsDiag := by
  simp [alterEdges]

lemma alterEdges_filter_not_isDiag (p : V → V) (E : Finset (Sym2 V)) :
    alterEdges p (E.filter (fun e ↦ ¬ e.IsDiag)) = alterEdges p E := by
  ext e
  simp only [alterEdges, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', ⟨he', -⟩, rfl⟩, hnd⟩
    exact ⟨⟨e', he', rfl⟩, hnd⟩
  · rintro ⟨⟨e', he', rfl⟩, hnd⟩
    refine ⟨⟨e', ⟨he', ?_⟩, rfl⟩, hnd⟩
    intro hdiag
    apply hnd
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff] at hdiag
      subst hdiag
      simp

lemma alterStep_A (keepLoops : Bool) (p : V → V) (E : Finset (Sym2 V)) :
    alterStep .A keepLoops p E =
      if keepLoops then alterEdgesKeepLoops p E else alterEdges p E := by rfl

lemma alterStep_RA (keepLoops : Bool) (p : V → V) (E : Finset (Sym2 V)) :
    alterStep .RA keepLoops p E =
      if keepLoops then alterEdgesKeepLoops p E else alterEdges p E := by rfl

lemma alterStep_SA (keepLoops : Bool) (p : V → V) (E : Finset (Sym2 V)) :
    alterStep .SA keepLoops p E =
      if keepLoops then alterEdgesKeepLoops p E else alterEdges p E := by rfl

end AlterAPI

section BasicAPI

variable {V : Type*} [Fintype V]

lemma initState_parent (G : SimpleGraph V) [DecidableRel G.Adj] :
    (initState G).parent = id := by
  rfl

lemma initState_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (initState G).edges = G.edgeFinset := by
  rfl

lemma shortcutStep_S (p : V → V) : shortcutStep .S p = flatten p := by rfl

lemma shortcutStep_SA (p : V → V) : shortcutStep .SA p = flatten p := by rfl

lemma shortcutStep_P (p : V → V) : shortcutStep .P p = shortcut p := by rfl

lemma shortcutStep_A (p : V → V) : shortcutStep .A p = shortcut p := by rfl

lemma shortcutStep_E (p : V → V) : shortcutStep .E p = shortcut p := by rfl

lemma shortcutStep_R (p : V → V) : shortcutStep .R p = shortcut p := by rfl

lemma shortcutStep_RA (p : V → V) : shortcutStep .RA p = shortcut p := by rfl

variable [LinearOrder V]

lemma runRounds_zero (alg : Algo) {G : SimpleGraph V} [DecidableRel G.Adj]
    (keepLoops : Bool) :
    runRounds alg G 0 keepLoops = initState G := by
  rfl

lemma runRounds_succ (alg : Algo) {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ)
    (keepLoops : Bool) :
    runRounds alg G (k + 1) keepLoops =
      roundStep alg keepLoops (runRounds alg G k keepLoops) := by
  exact Function.iterate_succ_apply' _ k _

lemma roundStep_parent (alg : Algo) (keepLoops : Bool) (s : AlgState V) :
    (roundStep alg keepLoops s).parent = shortcutStep alg (connectStep alg s) := by
  rfl

lemma roundStep_edges (alg : Algo) (keepLoops : Bool) (s : AlgState V) :
    (roundStep alg keepLoops s).edges =
      alterStep alg keepLoops (roundStep alg keepLoops s).parent s.edges := by
  rfl

lemma connectStep_P (s : AlgState V) :
    connectStep .P s = updateParents s.parent (parentConnectMsgs s.edges s.parent) := by rfl

lemma connectStep_E (s : AlgState V) :
    connectStep .E s = updateParents s.parent (extendedConnectMsgs s.edges s.parent) := by rfl

lemma connectStep_A (s : AlgState V) :
    connectStep .A s = updateParents s.parent (connectMsgs s.edges) := by rfl

lemma connectStep_R (s : AlgState V) :
    connectStep .R s = rootUpdateParents s.parent (parentConnectMsgs s.edges s.parent) := by rfl

lemma connectStep_RA (s : AlgState V) :
    connectStep .RA s = rootUpdateParents s.parent (connectMsgs s.edges) := by rfl

lemma connectStep_S (s : AlgState V) :
    connectStep .S s = rootUpdateParents s.parent (parentConnectMsgs s.edges s.parent) := by rfl

lemma connectStep_SA (s : AlgState V) :
    connectStep .SA s = rootUpdateParents s.parent (connectMsgs s.edges) := by rfl

lemma mem_connectMsgs {E : Finset (Sym2 V)} {v w : V} :
    w ∈ connectMsgs E v ↔ w ≤ v ∧ s(w, v) ∈ E := by
  simp [connectMsgs]

lemma mem_parentConnectMsgs {E : Finset (Sym2 V)} {p : V → V} {v w : V} :
    w ∈ parentConnectMsgs E p v ↔
      w ≤ v ∧ ∃ a b : V, s(a, b) ∈ E ∧ s(p a, p b) = s(w, v) := by
  simp only [parentConnectMsgs, mem_connectMsgs, Finset.mem_image]
  constructor
  · rintro ⟨hwv, e, he, hmap⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨hwv, a, b, he, hmap⟩
  · rintro ⟨hwv, a, b, he, hmap⟩
    exact ⟨hwv, s(a, b), he, hmap⟩

lemma mem_extendedConnectMsgs {E : Finset (Sym2 V)} {p : V → V} {v w : V} :
    w ∈ extendedConnectMsgs E p v ↔
      ∃ a b : V, s(a, b) ∈ E ∧ p b ≤ p a ∧ w = p b ∧ (v = a ∨ v = p a) := by
  simp [extendedConnectMsgs]

lemma connectStep_le (alg : Algo) (s : AlgState V) (v : V) :
    connectStep alg s v ≤ s.parent v := by
  cases alg <;> simp only [connectStep]
  · exact updateParents_le_self _ _ v
  · exact updateParents_le_self _ _ v
  · exact updateParents_le_self _ _ v
  · exact rootUpdateParents_le_self _ _ v
  · exact rootUpdateParents_le_self _ _ v
  · exact rootUpdateParents_le_self _ _ v
  · exact rootUpdateParents_le_self _ _ v

lemma isMinLabeling_connectStep (alg : Algo) {s : AlgState V} (hp : IsMinLabeling s.parent) :
    IsMinLabeling (connectStep alg s) :=
  isMinLabeling_iff.mpr fun v ↦ (connectStep_le alg s v).trans (hp.le v)

lemma shortcutStep_le (alg : Algo) {p : V → V} (hp : IsMinLabeling p) (v : V) :
    shortcutStep alg p v ≤ p v := by
  cases alg <;> simp only [shortcutStep]
  · exact hp.le (p v)
  · exact hp.le (p v)
  · exact hp.le (p v)
  · exact hp.le (p v)
  · exact hp.le (p v)
  · rw [flatten_eq_treeRoot hp v, ← treeRoot_parent hp v]
    exact treeRoot_le hp (p v)
  · rw [flatten_eq_treeRoot hp v, ← treeRoot_parent hp v]
    exact treeRoot_le hp (p v)

lemma isMinLabeling_shortcutStep (alg : Algo) {p : V → V} (hp : IsMinLabeling p) :
    IsMinLabeling (shortcutStep alg p) :=
  isMinLabeling_iff.mpr fun v ↦ (shortcutStep_le alg hp v).trans (hp.le v)

lemma roundStep_parent_le (alg : Algo) (keepLoops : Bool) {s : AlgState V}
    (hp : IsMinLabeling s.parent) (v : V) :
    (roundStep alg keepLoops s).parent v ≤ s.parent v :=
  (shortcutStep_le alg (isMinLabeling_connectStep alg hp) v).trans (connectStep_le alg s v)

lemma isMinLabeling_roundStep (alg : Algo) (keepLoops : Bool) {s : AlgState V}
    (hp : IsMinLabeling s.parent) :
    IsMinLabeling (roundStep alg keepLoops s).parent :=
  isMinLabeling_iff.mpr fun v ↦ (roundStep_parent_le alg keepLoops hp v).trans (hp.le v)

lemma isMinLabeling_runRounds (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (keepLoops : Bool) :
    IsMinLabeling (runRounds alg G k keepLoops).parent := by
  induction k with
  | zero => exact isMinLabeling_id
  | succ k ih =>
    rw [runRounds_succ]
    exact isMinLabeling_roundStep alg keepLoops ih

/-- **Lemma 7:** In every algorithm, the parent of a vertex never
increases across rounds, and once a vertex becomes a non-root it stays a non-root forever. -/
theorem parent_monotone (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) (v : V) :
    Antitone (fun k : ℕ ↦ (runRounds alg G k keepLoops).parent v) ∧
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        isChild (runRounds alg G k₁ keepLoops).parent v →
        isChild (runRounds alg G k₂ keepLoops).parent v := by
  have hanti : Antitone (fun k : ℕ ↦ (runRounds alg G k keepLoops).parent v) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [runRounds_succ]
      exact roundStep_parent_le alg keepLoops (isMinLabeling_runRounds alg G k keepLoops) v
  refine ⟨hanti, fun k₁ k₂ hle hchild ↦ ?_⟩
  rw [isChild_iff] at hchild ⊢
  intro hr2
  apply hchild
  have h1 : (runRounds alg G k₂ keepLoops).parent v ≤ (runRounds alg G k₁ keepLoops).parent v :=
    hanti hle
  have h2 : (runRounds alg G k₁ keepLoops).parent v ≤ v :=
    (isMinLabeling_runRounds alg G k₁ keepLoops).le v
  rw [hr2] at h1
  exact le_antisymm h2 h1

lemma isRoot_before_of_isRoot_connectStep (alg : Algo) {s : AlgState V}
    (hp : IsMinLabeling s.parent) {v : V} (hr : isRoot (connectStep alg s) v) :
    isRoot s.parent v := by
  rw [isRoot_iff] at hr ⊢
  exact le_antisymm (hp.le v) (hr.symm.le.trans (connectStep_le alg s v))

lemma isRoot_connectStep_of_isRoot_shortcutStep (alg : Algo) {p : V → V}
    (hp : IsMinLabeling p) {v : V} (hr : isRoot (shortcutStep alg p) v) :
    isRoot p v := by
  rw [isRoot_iff] at hr ⊢
  exact le_antisymm (hp.le v) (hr.symm.le.trans (shortcutStep_le alg hp v))

lemma isRoot_shortcutStep_iff (alg : Algo) {p : V → V} (hp : IsMinLabeling p) (v : V) :
    isRoot (shortcutStep alg p) v ↔ isRoot p v := by
  constructor
  · exact isRoot_connectStep_of_isRoot_shortcutStep alg hp
  · intro hr
    rw [isRoot_iff] at hr ⊢
    cases alg <;> simp only [shortcutStep]
    · rw [shortcut_eq, hr, hr]
    · rw [shortcut_eq, hr, hr]
    · rw [shortcut_eq, hr, hr]
    · rw [shortcut_eq, hr, hr]
    · rw [shortcut_eq, hr, hr]
    · rw [flatten_eq_treeRoot hp v, treeRoot_of_isRoot hp hr]
    · rw [flatten_eq_treeRoot hp v, treeRoot_of_isRoot hp hr]

lemma isRoot_before_of_isRoot_roundStep (alg : Algo) (keepLoops : Bool) {s : AlgState V}
    (hp : IsMinLabeling s.parent) {v : V} (hr : isRoot (roundStep alg keepLoops s).parent v) :
    isRoot s.parent v :=
  isRoot_before_of_isRoot_connectStep alg hp
    ((isRoot_shortcutStep_iff alg (isMinLabeling_connectStep alg hp) v).mp hr)

lemma runRounds_edges_of_not_usesAlter (alg : Algo) (hno : alg.usesAlter = false)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (keepLoops : Bool) :
    (runRounds alg G k keepLoops).edges = G.edgeFinset := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runRounds_succ, roundStep_edges]
    cases alg <;> simp only [Algo.usesAlter] at hno
    all_goals first | exact absurd hno (by decide) | simpa [alterStep] using ih

/-- **Lemma 6:** If a `\textsc{connect}` step changes the parent of a
vertex `v` to `w`, then `w` is green before the change. -/
theorem connect_green (alg : Algo) {s : AlgState V} {v w : V}
    (hchg : connectStep alg s v ≠ s.parent v) (hw : connectStep alg s v = w) :
    isGreen alg s w := by
  cases alg
  · -- P
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ parentConnectMsgs s.edges s.parent v := by
      rcases updateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | h
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_parentConnectMsgs.mp hmem with ⟨-, a, b, -, hmap⟩
    have hw_in : w ∈ s(s.parent a, s.parent b) := by rw [hmap]; exact Sym2.mem_mk_left w v
    rcases Sym2.mem_iff.mp hw_in with h | h
    · rintro ⟨-, hnochild⟩; exact hnochild a h.symm
    · rintro ⟨-, hnochild⟩; exact hnochild b h.symm
  · -- E
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ extendedConnectMsgs s.edges s.parent v := by
      rcases updateParents_mem s.parent (extendedConnectMsgs s.edges s.parent) v with h | h
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_extendedConnectMsgs.mp hmem with ⟨a, b, -, -, rfl, -⟩
    rintro ⟨-, hnochild⟩; exact hnochild b rfl
  · -- A
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ connectMsgs s.edges v := by
      rcases updateParents_mem s.parent (connectMsgs s.edges) v with h | h
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_connectMsgs.mp hmem with ⟨-, he⟩
    exact Or.inr ⟨s(w, v), he, Sym2.mem_mk_left w v⟩
  · -- R
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ parentConnectMsgs s.edges s.parent v := by
      rcases rootUpdateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | ⟨-, h⟩
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_parentConnectMsgs.mp hmem with ⟨-, a, b, -, hmap⟩
    have hw_in : w ∈ s(s.parent a, s.parent b) := by rw [hmap]; exact Sym2.mem_mk_left w v
    rcases Sym2.mem_iff.mp hw_in with h | h
    · rintro ⟨-, hnochild⟩; exact hnochild a h.symm
    · rintro ⟨-, hnochild⟩; exact hnochild b h.symm
  · -- RA
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ connectMsgs s.edges v := by
      rcases rootUpdateParents_mem s.parent (connectMsgs s.edges) v with h | ⟨-, h⟩
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_connectMsgs.mp hmem with ⟨-, he⟩
    exact Or.inr ⟨s(w, v), he, Sym2.mem_mk_left w v⟩
  · -- S
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ parentConnectMsgs s.edges s.parent v := by
      rcases rootUpdateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | ⟨-, h⟩
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_parentConnectMsgs.mp hmem with ⟨-, a, b, -, hmap⟩
    have hw_in : w ∈ s(s.parent a, s.parent b) := by rw [hmap]; exact Sym2.mem_mk_left w v
    rcases Sym2.mem_iff.mp hw_in with h | h
    · rintro ⟨-, hnochild⟩; exact hnochild a h.symm
    · rintro ⟨-, hnochild⟩; exact hnochild b h.symm
  · -- SA
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ connectMsgs s.edges v := by
      rcases rootUpdateParents_mem s.parent (connectMsgs s.edges) v with h | ⟨-, h⟩
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_connectMsgs.mp hmem with ⟨-, he⟩
    exact Or.inr ⟨s(w, v), he, Sym2.mem_mk_left w v⟩

/-- **Remark after Lemma 6 (Section 5, lines 524–528):** In all algorithms except `E`, if a
`\textsc{connect}` step changes the parent of `v` to `w`, then *both* `v` and `w` are green
before the change. -/
theorem connect_green_strong (alg : Algo) (hneE : alg ≠ .E) {s : AlgState V} {v w : V}
    (hchg : connectStep alg s v ≠ s.parent v) (hw : connectStep alg s v = w) :
    isGreen alg s v ∧ isGreen alg s w := by
  refine ⟨?_, connect_green alg hchg hw⟩
  cases alg
  · -- P
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ parentConnectMsgs s.edges s.parent v := by
      rcases updateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | h
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_parentConnectMsgs.mp hmem with ⟨-, a, b, -, hmap⟩
    have hv_in : v ∈ s(s.parent a, s.parent b) := by rw [hmap]; exact Sym2.mem_mk_right w v
    rcases Sym2.mem_iff.mp hv_in with h | h
    · rintro ⟨-, hnochild⟩; exact hnochild a h.symm
    · rintro ⟨-, hnochild⟩; exact hnochild b h.symm
  · exact (hneE rfl).elim
  · -- A
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff]
    simp only [connectStep] at hchg hw
    have hmem : w ∈ connectMsgs s.edges v := by
      rcases updateParents_mem s.parent (connectMsgs s.edges) v with h | h
      · exact absurd h hchg
      · rwa [hw] at h
    rcases mem_connectMsgs.mp hmem with ⟨-, he⟩
    exact Or.inr ⟨s(w, v), he, Sym2.mem_mk_right w v⟩
  · -- R
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg
    rcases rootUpdateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | ⟨hr, -⟩
    · exact absurd h hchg
    · rintro ⟨hne, -⟩; exact hne hr
  · -- RA
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff, isRoot_iff]
    simp only [connectStep] at hchg
    rcases rootUpdateParents_mem s.parent (connectMsgs s.edges) v with h | ⟨hr, -⟩
    · exact absurd h hchg
    · exact Or.inl hr
  · -- S
    rw [isGreen_iff]; simp only [Algo.usesAlter, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff, isLeaf_iff]
    simp only [connectStep] at hchg
    rcases rootUpdateParents_mem s.parent (parentConnectMsgs s.edges s.parent) v with h | ⟨hr, -⟩
    · exact absurd h hchg
    · rintro ⟨hne, -⟩; exact hne hr
  · -- SA
    rw [isGreen_iff]; simp only [Algo.usesAlter, ↓reduceIte, isGreenAltering_iff, isRoot_iff]
    simp only [connectStep] at hchg
    rcases rootUpdateParents_mem s.parent (connectMsgs s.edges) v with h | ⟨hr, -⟩
    · exact absurd h hchg
    · exact Or.inl hr

end BasicAPI

/-! ### Section 3.3: Loop-Preservation Invariance for `A`, `RA`, and `SA` -/

section LoopInvariance

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma updateParents_connectMsgs_filter_not_isDiag {p : V → V} (hp : IsMinLabeling p)
    (E : Finset (Sym2 V)) :
    updateParents p (connectMsgs (E.filter (fun e ↦ ¬ e.IsDiag))) =
      updateParents p (connectMsgs E) := by
  funext v
  apply le_antisymm
  · rw [le_updateParents_iff]
    refine ⟨updateParents_le_self _ _ v, fun w hw ↦ ?_⟩
    rcases mem_connectMsgs.mp hw with ⟨hwv, he⟩
    by_cases heq : w = v
    · subst heq
      exact (updateParents_le_self _ _ w).trans (hp.le w)
    · refine updateParents_le_of_mem _ _ ?_
      rw [mem_connectMsgs]
      refine ⟨hwv, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      simpa [Sym2.mk_isDiag_iff] using heq
  · rw [le_updateParents_iff]
    refine ⟨updateParents_le_self _ _ v, fun w hw ↦ ?_⟩
    rcases mem_connectMsgs.mp hw with ⟨hwv, he⟩
    refine updateParents_le_of_mem _ _ ?_
    exact mem_connectMsgs.mpr ⟨hwv, (Finset.mem_filter.mp he).1⟩

/-- Retaining self-loops during `\textsc{alter}` (Section 5 analysis convention) produces the
exact same parent function and the exact same non-loop edge set at every round of every
algorithm. -/
theorem runRounds_keepLoops_equiv (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds alg G k false).parent = (runRounds alg G k true).parent ∧
      (runRounds alg G k false).edges =
        (runRounds alg G k true).edges.filter (fun e ↦ ¬ e.IsDiag) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    ext e
    simp only [runRounds_zero, initState_edges, Finset.mem_filter, iff_self_and]
    intro he
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  | succ k ih =>
    rcases ih with ⟨ihp, ihe⟩
    set sF := runRounds alg G k false
    set sT := runRounds alg G k true
    have hpT : IsMinLabeling sT.parent := isMinLabeling_runRounds alg G k true
    have hconn : connectStep alg sF = connectStep alg sT := by
      cases alg
      · have hE1 := runRounds_edges_of_not_usesAlter .P rfl G k false
        have hE2 := runRounds_edges_of_not_usesAlter .P rfl G k true
        simp [connectStep, ihp, sF, sT, hE1, hE2]
      · have hE1 := runRounds_edges_of_not_usesAlter .E rfl G k false
        have hE2 := runRounds_edges_of_not_usesAlter .E rfl G k true
        simp [connectStep, ihp, sF, sT, hE1, hE2]
      · simp only [connectStep, ihp, ihe]
        exact updateParents_connectMsgs_filter_not_isDiag hpT sT.edges
      · have hE1 := runRounds_edges_of_not_usesAlter .R rfl G k false
        have hE2 := runRounds_edges_of_not_usesAlter .R rfl G k true
        simp [connectStep, ihp, sF, sT, hE1, hE2]
      · simp only [connectStep, ihp, ihe]
        funext v
        unfold rootUpdateParents
        rw [updateParents_connectMsgs_filter_not_isDiag hpT sT.edges]
      · have hE1 := runRounds_edges_of_not_usesAlter .S rfl G k false
        have hE2 := runRounds_edges_of_not_usesAlter .S rfl G k true
        simp [connectStep, ihp, sF, sT, hE1, hE2]
      · simp only [connectStep, ihp, ihe]
        funext v
        unfold rootUpdateParents
        rw [updateParents_connectMsgs_filter_not_isDiag hpT sT.edges]
    rw [runRounds_succ, runRounds_succ]
    change (roundStep alg false sF).parent = (roundStep alg true sT).parent ∧
      (roundStep alg false sF).edges =
        (roundStep alg true sT).edges.filter (fun e ↦ ¬ e.IsDiag)
    have hp2 : (roundStep alg false sF).parent = (roundStep alg true sT).parent := by
      simp [roundStep, hconn]
    refine ⟨hp2, ?_⟩
    cases alg
    · simpa [roundStep, alterStep] using ihe
    · simpa [roundStep, alterStep] using ihe
    · simp only [roundStep, alterStep, Bool.false_eq_true, ↓reduceIte, hconn, ihe]
      exact alterEdges_filter_not_isDiag _ _
    · simpa [roundStep, alterStep] using ihe
    · simp only [roundStep, alterStep, Bool.false_eq_true, ↓reduceIte, hconn, ihe]
      exact alterEdges_filter_not_isDiag _ _
    · simpa [roundStep, alterStep] using ihe
    · simp only [roundStep, alterStep, Bool.false_eq_true, ↓reduceIte, hconn, ihe]
      exact alterEdges_filter_not_isDiag _ _

/-- Direct parent-equality corollary of `runRounds_keepLoops_equiv`. -/
lemma runRounds_parent_keepLoops (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds alg G k true).parent = (runRounds alg G k false).parent :=
  (runRounds_keepLoops_equiv alg G k).1.symm

end LoopInvariance

/-! ### Section 3.4: `S` vs `SA` Equivalence and Disproof of Theorem 2 (`R` vs `RA`) -/

section Equivalences

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Equivalence of `S` and `SA` (Section 3, line 311):** Algorithms `S` and `SA` perform the
exact same parent updates at every connect step and every round, because full flattening makes
every vertex's parent equal to its tree root (`p (p v) = p v`). -/
theorem algoS_eq_algoSA (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds .S G k false).parent = (runRounds .SA G k false).parent ∧
      connectStep .S (runRounds .S G k false) = connectStep .SA (runRounds .SA G k false) ∧
      (runRounds .SA G k true).edges =
        G.edgeFinset.image (Sym2.map (runRounds .S G k false).parent) := by
  have hmain : ∀ m : ℕ,
      (runRounds .S G m false).parent = (runRounds .SA G m true).parent ∧
        (runRounds .SA G m true).edges =
          G.edgeFinset.image (Sym2.map (runRounds .S G m false).parent) := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp [runRounds_zero, initState]
    | succ m ih =>
      rcases ih with ⟨ihp, ihe⟩
      set sS := runRounds .S G m false
      set sSA := runRounds .SA G m true
      have hsS_edges : sS.edges = G.edgeFinset := runRounds_edges_of_not_usesAlter .S rfl G m false
      have hconn : connectStep .S sS = connectStep .SA sSA := by
        simp only [connectStep, ihp, ihe, hsS_edges]
        congr 1
      have hp_next : (roundStep .S false sS).parent = (roundStep .SA true sSA).parent := by
        simp [roundStep, shortcutStep, hconn]
      rw [runRounds_succ, runRounds_succ]
      refine ⟨hp_next, ?_⟩
      change alterEdgesKeepLoops (roundStep .SA true sSA).parent sSA.edges =
        G.edgeFinset.image (Sym2.map (roundStep .S false sS).parent)
      rw [← hp_next, ihe, alterEdgesKeepLoops, Finset.image_image]
      have hp_m : IsMinLabeling sS.parent := isMinLabeling_runRounds .S G m false
      have hp_conn : IsMinLabeling (connectStep .S sS) := isMinLabeling_connectStep .S hp_m
      have hcomp_eq : ∀ v : V,
          (roundStep .S false sS).parent (sS.parent v) = (roundStep .S false sS).parent v := by
        intro v
        simp only [roundStep, shortcutStep]
        rw [flatten_eq_treeRoot hp_conn, flatten_eq_treeRoot hp_conn]
        by_cases hr : sS.parent v = v
        · rw [hr]
        · have hcp : connectStep .S sS v = sS.parent v :=
            rootUpdateParents_eq_of_not_root _ _ hr
          rw [← hcp, treeRoot_parent hp_conn v]
      have hmap_eq : Sym2.map (roundStep .S false sS).parent ∘ Sym2.map sS.parent =
          Sym2.map (roundStep .S false sS).parent := by
        funext e
        induction e using Sym2.ind with
        | _ a b => simp [hcomp_eq]
      rw [hmap_eq]
  rcases hmain k with ⟨hp, he⟩
  have hkeep := runRounds_keepLoops_equiv .SA G k
  have hp_eq : (runRounds .S G k false).parent = (runRounds .SA G k false).parent := by
    rw [hp, hkeep.1]
  have hsS_edges : (runRounds .S G k false).edges = G.edgeFinset :=
    runRounds_edges_of_not_usesAlter .S rfl G k false
  have hconn_eq : connectStep .S (runRounds .S G k false) =
      connectStep .SA (runRounds .SA G k false) := by
    have hT : connectStep .S (runRounds .S G k false) =
        connectStep .SA (runRounds .SA G k true) := by
      simp only [connectStep, hp, he, hsS_edges]
      congr 1
    rw [hT]
    have hminT : IsMinLabeling (runRounds .SA G k true).parent :=
      isMinLabeling_runRounds .SA G k true
    simp only [connectStep, hkeep.1, hkeep.2]
    funext v
    unfold rootUpdateParents
    rw [updateParents_connectMsgs_filter_not_isDiag hminT]
  exact ⟨hp_eq, hconn_eq, he⟩

end Equivalences

section Counterexamples

/-- Boolean adjacency predicate for the 8-vertex path `0 - 7 - 2 - 3 - 4 - 5 - 6 - 1`. -/
@[expose]
def rrCounterexampleAdj (u v : Fin 8) : Bool :=
  (u == 0 && v == 7) || (u == 7 && v == 0) ||
  (u == 7 && v == 2) || (u == 2 && v == 7) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 5 && v == 6) || (u == 6 && v == 5) ||
  (u == 6 && v == 1) || (u == 1 && v == 6)

/-- Concrete 8-vertex path graph `0 - 7 - 2 - 3 - 4 - 5 - 6 - 1` refuting Theorem 2. -/
@[expose]
def rrCounterexampleGraph : SimpleGraph (Fin 8) where
  Adj u v := rrCounterexampleAdj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelRRCounterexample : DecidableRel rrCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (rrCounterexampleAdj u v = true))

/-- The 8-vertex counterexample graph `rrCounterexampleGraph` satisfies all standing hypotheses
of the paper: it is connected, has `n = 8 > 1` vertices, and `m = 7 > 0` edges. -/
theorem rrCounterexampleGraph_valid :
    rrCounterexampleGraph.Connected ∧
      1 < Fintype.card (Fin 8) ∧
      0 < rrCounterexampleGraph.edgeFinset.card := by
  have hadj07 : rrCounterexampleGraph.Adj 0 7 := by decide
  have hadj72 : rrCounterexampleGraph.Adj 7 2 := by decide
  have hadj23 : rrCounterexampleGraph.Adj 2 3 := by decide
  have hadj34 : rrCounterexampleGraph.Adj 3 4 := by decide
  have hadj45 : rrCounterexampleGraph.Adj 4 5 := by decide
  have hadj56 : rrCounterexampleGraph.Adj 5 6 := by decide
  have hadj61 : rrCounterexampleGraph.Adj 6 1 := by decide
  have hr0 : ∀ v : Fin 8, rrCounterexampleGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hadj07.reachable.trans (hadj72.reachable.trans (hadj23.reachable.trans
        (hadj34.reachable.trans (hadj45.reachable.trans
          (hadj56.reachable.trans hadj61.reachable)))))
    · exact hadj07.reachable.trans hadj72.reachable
    · exact hadj07.reachable.trans (hadj72.reachable.trans hadj23.reachable)
    · exact hadj07.reachable.trans (hadj72.reachable.trans (hadj23.reachable.trans
        hadj34.reachable))
    · exact hadj07.reachable.trans (hadj72.reachable.trans (hadj23.reachable.trans
        (hadj34.reachable.trans hadj45.reachable)))
    · exact hadj07.reachable.trans (hadj72.reachable.trans (hadj23.reachable.trans
        (hadj34.reachable.trans (hadj45.reachable.trans hadj56.reachable))))
    · exact hadj07.reachable
  have hconn : rrCounterexampleGraph.Connected :=
    ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  refine ⟨hconn, by decide, by decide⟩

/-- **Refutation of Theorem 2:** Algorithms `R` and `RA` do *not* perform the
same parent updates in every step. On the connected 8-vertex path `rrCounterexampleGraph`
(`0 - 7 - 2 - 3 - 4 - 5 - 6 - 1`), `R` and `RA` agree in rounds 1 and 2, but diverge in round 3
both at the connect/root-update step and at the end of the round. -/
theorem not_R_RA_same_parent_updates :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
      G.Connected ∧ 1 < Fintype.card (Fin 8) ∧ 0 < G.edgeFinset.card ∧
      connectStep .R (runRounds .R G 2 false) ≠ connectStep .RA (runRounds .RA G 2 false) ∧
      (runRounds .R G 3 false).parent ≠ (runRounds .RA G 3 false).parent := by
  refine ⟨rrCounterexampleGraph, instDecidableRelRRCounterexample,
    rrCounterexampleGraph_valid.1, rrCounterexampleGraph_valid.2.1,
    rrCounterexampleGraph_valid.2.2, ?_, ?_⟩
  · intro h
    have hval := congrFun h 1
    revert hval
    decide
  · intro h
    have hval := congrFun h 6
    revert hval
    decide

/-- Boolean adjacency predicate for the 8-vertex path `0 - 2 - 1 - 7 - 4 - 5 - 6 - 3`
separating algorithms `A` and `P` (Figure 1 remark). -/
@[expose]
def apCounterexampleAdj (u v : Fin 8) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 2 && v == 1) || (u == 1 && v == 2) ||
  (u == 1 && v == 7) || (u == 7 && v == 1) ||
  (u == 7 && v == 4) || (u == 4 && v == 7) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 5 && v == 6) || (u == 6 && v == 5) ||
  (u == 6 && v == 3) || (u == 3 && v == 6)

/-- Concrete 8-vertex path graph `0 - 2 - 1 - 7 - 4 - 5 - 6 - 3` separating `A` and `P`. -/
@[expose]
def apCounterexampleGraph : SimpleGraph (Fin 8) where
  Adj u v := apCounterexampleAdj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelAPCounterexample : DecidableRel apCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (apCounterexampleAdj u v = true))

/-- **Figure 1 remark (Section 3, lines 229–245):** Algorithms `A` and `P` are not equivalent;
they can perform different parent updates on a connected graph. -/
theorem algoA_ne_algoP :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (runRounds .A G 3 false).parent ≠ (runRounds .P G 3 false).parent := by
  have h02 : apCounterexampleGraph.Adj 0 2 := by decide
  have h21 : apCounterexampleGraph.Adj 2 1 := by decide
  have h17 : apCounterexampleGraph.Adj 1 7 := by decide
  have h74 : apCounterexampleGraph.Adj 7 4 := by decide
  have h45 : apCounterexampleGraph.Adj 4 5 := by decide
  have h56 : apCounterexampleGraph.Adj 5 6 := by decide
  have h63 : apCounterexampleGraph.Adj 6 3 := by decide
  have hr0 : ∀ v : Fin 8, apCounterexampleGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h02.reachable.trans h21.reachable
    · exact h02.reachable
    · exact h02.reachable.trans (h21.reachable.trans (h17.reachable.trans
        (h74.reachable.trans (h45.reachable.trans (h56.reachable.trans h63.reachable)))))
    · exact h02.reachable.trans (h21.reachable.trans (h17.reachable.trans h74.reachable))
    · exact h02.reachable.trans (h21.reachable.trans (h17.reachable.trans
        (h74.reachable.trans h45.reachable)))
    · exact h02.reachable.trans (h21.reachable.trans (h17.reachable.trans
        (h74.reachable.trans (h45.reachable.trans h56.reachable))))
    · exact h02.reachable.trans (h21.reachable.trans h17.reachable)
  refine ⟨apCounterexampleGraph, instDecidableRelAPCounterexample,
    ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩, ?_⟩
  intro h
  have hval := congrFun h 6
  revert hval
  decide

end Counterexamples

/-! ### Section 3.5: Component Safety, Path Invariant, and Correctness -/

section EdgeReachability

variable {V : Type*}

/-- Reachability along edges of a finite edge set `E`. -/
def EdgeReachable (E : Finset (Sym2 V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ s(x, y) ∈ E) u v

lemma edgeReachable_refl (E : Finset (Sym2 V)) (v : V) : EdgeReachable E v v :=
  Relation.ReflTransGen.refl

lemma edgeReachable_symm {E : Finset (Sym2 V)} {u v : V} (h : EdgeReachable E u v) :
    EdgeReachable E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    have hsym : s(c, b) ∈ E := by rwa [Sym2.eq_swap]
    exact Relation.ReflTransGen.head hsym ih

lemma edgeReachable_trans {E : Finset (Sym2 V)} {u v w : V}
    (h1 : EdgeReachable E u v) (h2 : EdgeReachable E v w) :
    EdgeReachable E u w :=
  h1.trans h2

lemma exists_crossing_edge_of_edgeReachable {E : Finset (Sym2 V)} {T : Finset V}
    {u z : V} (hreach : EdgeReachable E u z) (hu : u ∈ T) (hz : z ∉ T) :
    ∃ a b : V, a ∈ T ∧ b ∉ T ∧ s(a, b) ∈ E := by
  induction hreach with
  | refl => exact (hz hu).elim
  | @tail b c _ he ih =>
    by_cases hb : b ∈ T
    · exact ⟨b, c, hb, hz, he⟩
    · exact ih hb

lemma edgeReachable_of_graph_reachable [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    EdgeReachable G.edgeFinset u v := by
  classical
  rcases h with ⟨w⟩
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hadj _ ih =>
    have hmem : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    exact Relation.ReflTransGen.head hmem ih

lemma edgeReachable_map_alter [DecidableEq V] {E : Finset (Sym2 V)} {p : V → V}
    (keepLoops : Bool) {u v : V} (h : EdgeReachable E u v) :
    EdgeReachable (if keepLoops then alterEdgesKeepLoops p E else alterEdges p E) (p u) (p v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    by_cases heq : p b = p c
    · rwa [heq] at ih
    · apply ih.tail
      split_ifs
      · exact Finset.mem_image.mpr ⟨s(b, c), hstep, rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s(b, c), hstep, rfl⟩, ?_⟩
        simpa [Sym2.mk_isDiag_iff] using heq

private lemma reachable_iterate {G : SimpleGraph V} {p : V → V}
    (h : ∀ v, G.Reachable v (p v)) (k : ℕ) (v : V) :
    G.Reachable v (p^[k] v) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl v
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h _)

private lemma exists_edge_crossing_of_edgeReachable {E : Finset (Sym2 V)} {f : V → V} {u v : V}
    (hreach : EdgeReachable E u v) (hne : f u ≠ f v) :
    ∃ a b : V, s(a, b) ∈ E ∧ f a ≠ f b := by
  induction hreach with
  | refl => exact (hne rfl).elim
  | @tail b c _ hstep ih =>
    by_cases hfb : f u = f b
    · exact ⟨b, c, hstep, by rwa [← hfb]⟩
    · exact ih hfb

/-- Invariant capturing that every parent link and every current edge stays inside a single
connected component of `G`. -/
def PreservesComponents (G : SimpleGraph V) (s : AlgState V) : Prop :=
  (∀ v, G.Reachable v (s.parent v)) ∧
  (∀ a b, s(a, b) ∈ s.edges → G.Reachable a b)

lemma PreservesComponents.parent_reachable {G : SimpleGraph V} {s : AlgState V}
    (h : PreservesComponents G s) (v : V) :
    G.Reachable v (s.parent v) :=
  h.1 v

lemma PreservesComponents.edge_reachable {G : SimpleGraph V} {s : AlgState V}
    (h : PreservesComponents G s) {a b : V} (hab : s(a, b) ∈ s.edges) :
    G.Reachable a b :=
  h.2 a b hab

end EdgeReachability

section Correctness

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
lemma preservesComponents_init (G : SimpleGraph V) [DecidableRel G.Adj] :
    PreservesComponents G (initState G) := by
  refine ⟨fun v ↦ SimpleGraph.Reachable.refl v, fun a b hab ↦ ?_⟩
  exact (SimpleGraph.mem_edgeFinset.mp hab).reachable

private lemma reachable_connectStep (alg : Algo) {G : SimpleGraph V} {s : AlgState V}
    (hpres : PreservesComponents G s) (v : V) :
    G.Reachable v (connectStep alg s v) := by
  have hpm : ∀ x, G.Reachable x (s.parent x) := hpres.1
  have hem : ∀ a b, s(a, b) ∈ s.edges → G.Reachable a b := hpres.2
  have hpc : ∀ w, w ∈ parentConnectMsgs s.edges s.parent v → G.Reachable v w := by
    intro w hw
    rcases mem_parentConnectMsgs.mp hw with ⟨-, a, b, hab, hmap⟩
    have hre : G.Reachable a b := hem a b hab
    have hpa : G.Reachable (s.parent a) (s.parent b) := (hpm a).symm.trans (hre.trans (hpm b))
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hpa.symm
    · rw [← h1, ← h2]; exact hpa
  have hc : ∀ w, w ∈ connectMsgs s.edges v → G.Reachable v w := by
    intro w hw
    exact (hem w v (mem_connectMsgs.mp hw).2).symm
  cases alg <;> simp only [connectStep]
  · rcases updateParents_mem s.parent _ v with h | h
    · rw [h]; exact hpm v
    · exact hpc _ h
  · rcases updateParents_mem s.parent _ v with h | h
    · rw [h]; exact hpm v
    · rcases mem_extendedConnectMsgs.mp h with ⟨a, b, hab, -, heq, hv | hv⟩
      · rw [heq, hv]; exact (hem a b hab).trans (hpm b)
      · rw [heq, hv]; exact (hpm a).symm.trans ((hem a b hab).trans (hpm b))
  · rcases updateParents_mem s.parent _ v with h | h
    · rw [h]; exact hpm v
    · exact hc _ h
  · rcases rootUpdateParents_mem s.parent _ v with h | ⟨-, h⟩
    · rw [h]; exact hpm v
    · exact hpc _ h
  · rcases rootUpdateParents_mem s.parent _ v with h | ⟨-, h⟩
    · rw [h]; exact hpm v
    · exact hc _ h
  · rcases rootUpdateParents_mem s.parent _ v with h | ⟨-, h⟩
    · rw [h]; exact hpm v
    · exact hpc _ h
  · rcases rootUpdateParents_mem s.parent _ v with h | ⟨-, h⟩
    · rw [h]; exact hpm v
    · exact hc _ h

omit [Fintype V] in
private lemma reachable_of_mem_alter {G : SimpleGraph V} {p : V → V} {E : Finset (Sym2 V)}
    (hs : ∀ v, G.Reachable v (p v)) (he : ∀ a b, s(a, b) ∈ E → G.Reachable a b)
    (keepLoops : Bool) {a b : V}
    (hab : s(a, b) ∈ if keepLoops then alterEdgesKeepLoops p E else alterEdges p E) :
    G.Reachable a b := by
  have himg : s(a, b) ∈ E.image (Sym2.map p) := by
    split_ifs at hab
    · exact hab
    · exact (Finset.mem_filter.mp hab).1
  rcases Finset.mem_image.mp himg with ⟨e, hemem, hmap⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact (hs x).symm.trans ((he x y hemem).trans (hs y))
    · rw [← h1, ← h2]
      exact (hs y).symm.trans ((he x y hemem).symm.trans (hs x))

lemma preservesComponents_roundStep (alg : Algo) (keepLoops : Bool) {G : SimpleGraph V}
    {s : AlgState V} (hp : IsMinLabeling s.parent) (hpres : PreservesComponents G s) :
    PreservesComponents G (roundStep alg keepLoops s) := by
  have hc : ∀ v, G.Reachable v (connectStep alg s v) := reachable_connectStep alg hpres
  have hpc : IsMinLabeling (connectStep alg s) := isMinLabeling_connectStep alg hp
  have hs : ∀ v, G.Reachable v ((roundStep alg keepLoops s).parent v) := by
    intro v
    cases alg <;> simp only [roundStep, shortcutStep]
    · exact (hc v).trans (hc _)
    · exact (hc v).trans (hc _)
    · exact (hc v).trans (hc _)
    · exact (hc v).trans (hc _)
    · exact (hc v).trans (hc _)
    · rw [flatten_eq_treeRoot hpc v, treeRoot_eq_iterate_treeDepth hpc v]
      exact reachable_iterate hc _ v
    · rw [flatten_eq_treeRoot hpc v, treeRoot_eq_iterate_treeDepth hpc v]
      exact reachable_iterate hc _ v
  refine ⟨hs, fun a b hab ↦ ?_⟩
  cases alg <;> simp only [roundStep, alterStep] at hab
  · exact hpres.2 a b hab
  · exact hpres.2 a b hab
  · exact reachable_of_mem_alter hs hpres.2 keepLoops hab
  · exact hpres.2 a b hab
  · exact reachable_of_mem_alter hs hpres.2 keepLoops hab
  · exact hpres.2 a b hab
  · exact reachable_of_mem_alter hs hpres.2 keepLoops hab

/-- Every algorithm maintains component preservation (`v.p` and every current edge remain within
the same connected component of `G`) at every round `k`. -/
theorem preservesComponents_runRounds (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) :
    PreservesComponents G (runRounds alg G k keepLoops) := by
  induction k with
  | zero => exact preservesComponents_init G
  | succ k ih =>
    rw [runRounds_succ]
    exact preservesComponents_roundStep alg keepLoops (isMinLabeling_runRounds alg G k keepLoops) ih

/-- **Lemma 3:** All seven algorithms maintain the invariant that any two
tree roots in the same connected component of `G` are connected by a path of current edges. -/
theorem path_lemma (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (keepLoops : Bool) {r₁ r₂ : V}
    (hreach : G.Reachable r₁ r₂)
    (hr₁ : isRoot (runRounds alg G k keepLoops).parent r₁)
    (hr₂ : isRoot (runRounds alg G k keepLoops).parent r₂) :
    EdgeReachable (runRounds alg G k keepLoops).edges r₁ r₂ := by
  induction k with
  | zero =>
    exact edgeReachable_of_graph_reachable hreach
  | succ k ih =>
    set s := runRounds alg G k keepLoops
    have hp : IsMinLabeling s.parent := isMinLabeling_runRounds alg G k keepLoops
    rw [runRounds_succ] at hr₁ hr₂ ⊢
    have hr₁_prev : isRoot s.parent r₁ := isRoot_before_of_isRoot_roundStep alg keepLoops hp hr₁
    have hr₂_prev : isRoot s.parent r₂ := isRoot_before_of_isRoot_roundStep alg keepLoops hp hr₂
    have hprev : EdgeReachable s.edges r₁ r₂ := ih hr₁_prev hr₂_prev
    have hr₁' : (roundStep alg keepLoops s).parent r₁ = r₁ := isRoot_iff.mp hr₁
    have hr₂' : (roundStep alg keepLoops s).parent r₂ = r₂ := isRoot_iff.mp hr₂
    change EdgeReachable (roundStep alg keepLoops s).edges r₁ r₂
    cases alg
    · exact hprev
    · exact hprev
    · have hmap := edgeReachable_map_alter (p := (roundStep .A keepLoops s).parent) keepLoops hprev
      rw [hr₁', hr₂'] at hmap
      exact hmap
    · exact hprev
    · have hmap := edgeReachable_map_alter (p := (roundStep .RA keepLoops s).parent) keepLoops hprev
      rw [hr₁', hr₂'] at hmap
      exact hmap
    · exact hprev
    · have hmap := edgeReachable_map_alter (p := (roundStep .SA keepLoops s).parent) keepLoops hprev
      rw [hr₁', hr₂'] at hmap
      exact hmap

omit [Fintype V] in
private lemma endpoints_in_range_of_mem_alter {p : V → V} {E : Finset (Sym2 V)}
    (keepLoops : Bool) {a b : V}
    (hab : s(a, b) ∈ if keepLoops then alterEdgesKeepLoops p E else alterEdges p E) :
    (∃ x, p x = a) ∧ (∃ y, p y = b) := by
  have himg : s(a, b) ∈ E.image (Sym2.map p) := by
    split_ifs at hab
    · exact hab
    · exact (Finset.mem_filter.mp hab).1
  rcases Finset.mem_image.mp himg with ⟨e, -, hmap⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
    · exact ⟨⟨y, h2⟩, ⟨x, h1⟩⟩

/-- In edge-altering algorithms (`A`, `RA`, `SA`), after any number of rounds every current edge
endpoint lies in the range of the current parent map. -/
lemma altering_edge_endpoints_in_range (alg : Algo) (halt : alg.usesAlter = true)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (keepLoops : Bool)
    {a b : V} (hab : s(a, b) ∈ (runRounds alg G k keepLoops).edges) :
    (∃ x, (runRounds alg G k keepLoops).parent x = a) ∧
      (∃ y, (runRounds alg G k keepLoops).parent y = b) := by
  cases k with
  | zero =>
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  | succ k =>
    rw [runRounds_succ] at hab ⊢
    cases alg <;> simp only [Algo.usesAlter] at halt
    all_goals first
      | exact absurd halt (by decide)
      | exact endpoints_in_range_of_mem_alter keepLoops hab

/-- If a round makes no parent changes, then the forest is already flat and every connected
component has a single flat tree rooted at its minimum vertex. -/
theorem fixedPoint_characterization (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool)
    (hstop : (runRounds alg G (k + 1) keepLoops).parent = (runRounds alg G k keepLoops).parent) :
    let p := (runRounds alg G k keepLoops).parent
    isFlat p ∧
      (∀ u v, G.Reachable u v ↔ p u = p v) ∧
      (∀ u v, G.Reachable u v → p u ≤ v) := by
  set s := runRounds alg G k keepLoops
  have hp : IsMinLabeling s.parent := isMinLabeling_runRounds alg G k keepLoops
  have hpres : PreservesComponents G s := preservesComponents_runRounds alg G k keepLoops
  rw [runRounds_succ] at hstop
  have hconn_eq : connectStep alg s = s.parent := by
    funext v
    have h1 : (roundStep alg keepLoops s).parent v ≤ connectStep alg s v :=
      shortcutStep_le alg (isMinLabeling_connectStep alg hp) v
    have h2 : connectStep alg s v ≤ s.parent v := connectStep_le alg s v
    have h3 : (roundStep alg keepLoops s).parent v = s.parent v := congrFun hstop v
    exact le_antisymm h2 (h3 ▸ h1)
  have hflat : isFlat s.parent := by
    have hsc : shortcutStep alg s.parent = s.parent := by
      have : (roundStep alg keepLoops s).parent = shortcutStep alg (connectStep alg s) := rfl
      rw [hstop, hconn_eq] at this
      exact this.symm
    cases alg <;> simp only [shortcutStep] at hsc
    · exact isFlat_iff_shortcut_eq.mpr hsc
    · exact isFlat_iff_shortcut_eq.mpr hsc
    · exact isFlat_iff_shortcut_eq.mpr hsc
    · exact isFlat_iff_shortcut_eq.mpr hsc
    · exact isFlat_iff_shortcut_eq.mpr hsc
    · rw [← hsc]; exact isFlat_flatten hp
    · rw [← hsc]; exact isFlat_flatten hp
  have hflat' : ∀ v, s.parent (s.parent v) = s.parent v := isFlat_iff.mp hflat
  have hsame : ∀ u v, G.Reachable u v ↔ s.parent u = s.parent v := by
    intro u v
    constructor
    · intro huv
      by_contra hne
      have hr₁ : isRoot s.parent (s.parent u) := isRoot_iff.mpr (hflat' u)
      have hr₂ : isRoot s.parent (s.parent v) := isRoot_iff.mpr (hflat' v)
      have hrr : G.Reachable (s.parent u) (s.parent v) :=
        (hpres.1 u).symm.trans (huv.trans (hpres.1 v))
      have her : EdgeReachable s.edges (s.parent u) (s.parent v) :=
        path_lemma alg G k keepLoops hrr hr₁ hr₂
      have hpf : s.parent (s.parent u) ≠ s.parent (s.parent v) := by
        rwa [hflat' u, hflat' v]
      obtain ⟨a, b, hab, hpab⟩ := exists_edge_crossing_of_edgeReachable her hpf
      wlog hlt : s.parent a < s.parent b generalizing a b
      · exact this b a (by rwa [Sym2.eq_swap]) hpab.symm
          (lt_of_le_of_ne (le_of_not_gt hlt) hpab.symm)
      have hrb : s.parent (s.parent b) = s.parent b := hflat' b
      have hdrop : connectStep alg s (s.parent b) ≤ s.parent a := by
        cases alg
        · exact updateParents_le_of_mem _ _
            (mem_parentConnectMsgs.mpr ⟨hlt.le, a, b, hab, rfl⟩)
        · exact updateParents_le_of_mem _ _
            (mem_extendedConnectMsgs.mpr ⟨b, a, by rwa [Sym2.eq_swap], hlt.le, rfl, Or.inr rfl⟩)
        · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := altering_edge_endpoints_in_range .A rfl G k keepLoops hab
          have hra : s.parent a = a := by rw [← hx, hflat' x]
          have hrb' : s.parent b = b := by rw [← hy, hflat' y]
          rw [hrb', hra] at hlt ⊢
          exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hlt.le, hab⟩)
        · rw [connectStep, rootUpdateParents_of_root _ _ hrb]
          exact updateParents_le_of_mem _ _
            (mem_parentConnectMsgs.mpr ⟨hlt.le, a, b, hab, rfl⟩)
        · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := altering_edge_endpoints_in_range .RA rfl G k keepLoops hab
          have hra : s.parent a = a := by rw [← hx, hflat' x]
          have hrb' : s.parent b = b := by rw [← hy, hflat' y]
          rw [hrb', hra] at hlt ⊢
          rw [connectStep, rootUpdateParents_of_root _ _ hrb']
          exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hlt.le, hab⟩)
        · rw [connectStep, rootUpdateParents_of_root _ _ hrb]
          exact updateParents_le_of_mem _ _
            (mem_parentConnectMsgs.mpr ⟨hlt.le, a, b, hab, rfl⟩)
        · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := altering_edge_endpoints_in_range .SA rfl G k keepLoops hab
          have hra : s.parent a = a := by rw [← hx, hflat' x]
          have hrb' : s.parent b = b := by rw [← hy, hflat' y]
          rw [hrb', hra] at hlt ⊢
          rw [connectStep, rootUpdateParents_of_root _ _ hrb']
          exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hlt.le, hab⟩)
      have heq_pb : connectStep alg s (s.parent b) = s.parent b := by
        rw [congrFun hconn_eq (s.parent b), hrb]
      rw [heq_pb] at hdrop
      exact not_lt_of_ge hdrop hlt
    · intro heq
      exact (hpres.1 u).trans (heq ▸ (hpres.1 v).symm)
  refine ⟨hflat, hsame, fun u v huv ↦ ?_⟩
  rw [(hsame u v).mp huv]
  exact hp.le v

/-- Measure counting how many vertices are strictly below `p v`, summed over all vertices `v`:
strictly decreases whenever any parent changes. -/
private def parentPotential (p : V → V) : ℕ :=
  ∑ v : V, (Finset.univ.filter (· < p v)).card

private lemma parentPotential_strict_decrease {p₁ p₂ : V → V}
    (hle : ∀ v, p₂ v ≤ p₁ v) (hne : p₂ ≠ p₁) :
    parentPotential p₂ < parentPotential p₁ := by
  have hex : ∃ v, p₂ v ≠ p₁ v := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨v₀, hv₀⟩
  apply Finset.sum_lt_sum
  · intro v _
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans_le (hle v)
  · refine ⟨v₀, Finset.mem_univ v₀, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    have hlt : p₂ v₀ < p₁ v₀ := lt_of_le_of_ne (hle v₀) hv₀
    refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans hlt
    · have hmem : p₂ v₀ ∈ Finset.univ.filter (· < p₁ v₀) := by simp [hlt]
      rw [← heq] at hmem
      simp at hmem

/-- Every algorithm reaches a round where no parent changes within finitely many rounds. -/
theorem exists_stableRound (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) :
    ∃ k : ℕ, (runRounds alg G (k + 1) keepLoops).parent =
      (runRounds alg G k keepLoops).parent := by
  have hgen : ∀ M k, parentPotential (runRounds alg G k keepLoops).parent ≤ M →
      ∃ j, (runRounds alg G (j + 1) keepLoops).parent =
        (runRounds alg G j keepLoops).parent := by
    intro M
    induction M with
    | zero =>
      intro k hk
      by_cases heq : (runRounds alg G (k + 1) keepLoops).parent =
          (runRounds alg G k keepLoops).parent
      · exact ⟨k, heq⟩
      · have hle : ∀ v, (runRounds alg G (k + 1) keepLoops).parent v ≤
            (runRounds alg G k keepLoops).parent v :=
          fun v ↦ (parent_monotone alg G keepLoops v).1 (Nat.le_succ k)
        have hlt := parentPotential_strict_decrease hle heq
        omega
    | succ M ih =>
      intro k hk
      by_cases heq : (runRounds alg G (k + 1) keepLoops).parent =
          (runRounds alg G k keepLoops).parent
      · exact ⟨k, heq⟩
      · have hle : ∀ v, (runRounds alg G (k + 1) keepLoops).parent v ≤
            (runRounds alg G k keepLoops).parent v :=
          fun v ↦ (parent_monotone alg G keepLoops v).1 (Nat.le_succ k)
        have hlt := parentPotential_strict_decrease hle heq
        exact ih (k + 1) (by omega)
  exact hgen _ 0 le_rfl

/-- The first round index `k` at which the `(k + 1)`-st round makes no parent changes. -/
noncomputable def stableRound (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) : ℕ :=
  Nat.find (exists_stableRound alg G keepLoops)

/-- Total number of rounds executed by `alg` on `G` before terminating (`repeat ... until no
parent changes`), including the final verifying round in which no parent changes. -/
noncomputable def totalRounds (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  stableRound alg G false + 1

lemma stableRound_spec (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) :
    (runRounds alg G (stableRound alg G keepLoops + 1) keepLoops).parent =
      (runRounds alg G (stableRound alg G keepLoops) keepLoops).parent :=
  Nat.find_spec (exists_stableRound alg G keepLoops)

lemma stableRound_le_of_eq (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) {k : ℕ}
    (hk : (runRounds alg G (k + 1) keepLoops).parent = (runRounds alg G k keepLoops).parent) :
    stableRound alg G keepLoops ≤ k :=
  Nat.find_min' (exists_stableRound alg G keepLoops) hk

lemma stableRound_eq_of_parent_eq (alg₁ alg₂ : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (kl₁ kl₂ : Bool)
    (h : ∀ k, (runRounds alg₁ G k kl₁).parent = (runRounds alg₂ G k kl₂).parent) :
    stableRound alg₁ G kl₁ = stableRound alg₂ G kl₂ := by
  unfold stableRound
  exact Nat.find_congr' (by intro n; rw [h (n + 1), h n])

lemma stableRound_keepLoops (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] :
    stableRound alg G true = stableRound alg G false :=
  stableRound_eq_of_parent_eq alg alg G true false (runRounds_parent_keepLoops alg G)

lemma totalRounds_eq_succ_stableRound (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) :
    totalRounds alg G = stableRound alg G keepLoops + 1 := by
  cases keepLoops
  · rfl
  · unfold totalRounds; rw [stableRound_keepLoops]

lemma totalRounds_le_of_eq (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) {k : ℕ}
    (hk : (runRounds alg G (k + 1) keepLoops).parent = (runRounds alg G k keepLoops).parent) :
    totalRounds alg G ≤ k + 1 := by
  rw [totalRounds_eq_succ_stableRound alg G keepLoops]
  exact Nat.succ_le_succ (stableRound_le_of_eq alg G keepLoops hk)

/-- Once every vertex's parent already equals its component minimum, the next round makes no
parent changes. -/
lemma runRounds_parent_eq_of_eq_min (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool)
    (hmin : ∀ u v, G.Reachable u v → (runRounds alg G k keepLoops).parent u ≤ v) :
    (runRounds alg G (k + 1) keepLoops).parent = (runRounds alg G k keepLoops).parent := by
  funext v
  apply le_antisymm
  · exact (parent_monotone alg G keepLoops v).1 (Nat.le_succ k)
  · exact hmin v _ ((preservesComponents_runRounds alg G (k + 1) keepLoops).1 v)

/-- **Theorem 4:** All seven algorithms (`P`, `E`, `A`, `R`, `RA`, `S`,
`SA`) are correct: they terminate in finitely many rounds (`totalRounds`), preserve component
membership at every step, and upon termination produce one flat tree per connected component
whose root is the minimum vertex of that component. -/
theorem correctness (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (keepLoops : Bool) :
    let p := (runRounds alg G (totalRounds alg G) keepLoops).parent
    isFlat p ∧
      (∀ u v, G.Reachable u v ↔ p u = p v) ∧
      (∀ u v, G.Reachable u v → p u ≤ v) := by
  rw [totalRounds_eq_succ_stableRound alg G keepLoops]
  have hspec := stableRound_spec alg G keepLoops
  have hchar := fixedPoint_characterization alg G (stableRound alg G keepLoops) keepLoops hspec
  simpa only [hspec] using hchar

end Correctness

end Papers.arxiv_1812_06177
