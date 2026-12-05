module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_00483.CoBuchiBreakpoint

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Safra Determinisation for Nondeterministic Büchi Automata (Section 8.1)

This module formalizes Section 8.1 of Denis Kuperberg and Anirban Majumdar, *Computing the Width of
Non-deterministic Automata* (`arXiv:1811.00483`, `main.tex:1797–1874`): Safra's determinisation
construction from an NBA $\mathcal{A}$ to an equivalent deterministic Rabin automaton $\mathcal{D}$,
together with the generalized run-DAG slice correctness theorem used in Section 8.2 for the
incremental $k$-Safra construction.

It also includes the compiling witness for **Formalization Note 4** (`main.tex:1853`), showing that
omitting the nonempty guard $\sigma_1'(v) \neq \emptyset$ in step (vi) causes an empty-language NBA
to falsely accept every infinite word.

## Main definitions

* `RawSafraTree`, `SafraTree`: ordered labelled Safra trees with strict child-union containment,
  disjoint siblings, and empty-set-only-at-root invariants.
* `safraInit`, `safraStepRestricted`, `safraStep`: initial tree and single-step transition (steps
  (i)–(vi)) with optional root-label restriction `X'`.
* `safraRabinCond`, `safraDRA`: the deterministic Rabin automaton $\mathcal{D}$ of Section 8.1.
* `rawSafraStepUnguarded`: literal unguarded step (vi) from `main.tex:1853` (Formalization Note 4).

## Main results

* `RawSafraTree.IsValid.nodeCount_le_card`: every valid Safra tree has at most $|Q|$ nodes
  (`main.tex:1822`).
* `finite_safraTree`: finiteness of the Safra state space (`main.tex:1801`).
* `unguardedSafra_false_accepts_empty_nba`: Formalization Note 4 witness (`main.tex:1853`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib

universe u v

/-! ### Part 1: Raw and Valid Safra Trees (`main.tex:1805–1828`) -/

/-- An ordered rose tree representing a Safra tree state `(T, σ, χ, λ)` (`main.tex:1805–1827`),
identifying each node with its unique label `id : Fin (2 * n)`, state subset `states : Finset Q`,
colour `isGreen : Bool` (`true` = Green, `false` = White), and left-to-right `children`. -/
inductive RawSafraTree (Q : Type u) (n : ℕ) : Type u where
  | node (id : Fin (2 * n)) (states : Finset Q) (isGreen : Bool)
      (children : List (RawSafraTree Q n)) : RawSafraTree Q n

namespace RawSafraTree

variable {Q : Type u} {n : ℕ}

/-- Root label of a raw Safra tree. -/
def rootId : RawSafraTree Q n → Fin (2 * n)
  | .node id _ _ _ => id

/-- Root state set $\sigma(v_r)$ of a raw Safra tree. -/
def rootStates : RawSafraTree Q n → Finset Q
  | .node _ S _ _ => S

/-- Root colour $\chi(v_r)$ (`true` = Green, `false` = White). -/
def rootGreen : RawSafraTree Q n → Bool
  | .node _ _ g _ => g

/-- Left-to-right list of children of the root node. -/
def rootChildren : RawSafraTree Q n → List (RawSafraTree Q n)
  | .node _ _ _ cs => cs

@[simp] theorem rootId_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) : (node id S g cs).rootId = id := by rfl

@[simp] theorem rootStates_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) : (node id S g cs).rootStates = S := by rfl

@[simp] theorem rootGreen_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) : (node id S g cs).rootGreen = g := by rfl

@[simp] theorem rootChildren_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) : (node id S g cs).rootChildren = cs := by rfl

/-- Union of root state sets of a list of trees. -/
def unionStates [DecidableEq Q] : List (RawSafraTree Q n) → Finset Q
  | [] => ∅
  | c :: cs => c.rootStates ∪ unionStates cs

@[simp] theorem unionStates_nil [DecidableEq Q] :
    unionStates ([] : List (RawSafraTree Q n)) = ∅ := by rfl

@[simp] theorem unionStates_cons [DecidableEq Q] (c : RawSafraTree Q n)
    (cs : List (RawSafraTree Q n)) :
    unionStates (c :: cs) = c.rootStates ∪ unionStates cs := by rfl

theorem mem_unionStates [DecidableEq Q] {cs : List (RawSafraTree Q n)} {q : Q} :
    q ∈ unionStates cs ↔ ∃ c ∈ cs, q ∈ c.rootStates := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

theorem unionStates_append [DecidableEq Q] (cs₁ cs₂ : List (RawSafraTree Q n)) :
    unionStates (cs₁ ++ cs₂) = unionStates cs₁ ∪ unionStates cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, Finset.union_assoc]

theorem rootStates_subset_unionStates [DecidableEq Q] {c : RawSafraTree Q n}
    {cs : List (RawSafraTree Q n)} (hc : c ∈ cs) :
    c.rootStates ⊆ unionStates cs :=
  fun _ hq => mem_unionStates.2 ⟨c, hc, hq⟩

mutual
  /-- Pre-order list of all node labels in a raw Safra tree. -/
  def ids : RawSafraTree Q n → List (Fin (2 * n))
    | .node id _ _ cs => id :: idsList cs

  /-- Concatenation of `ids` across a list of sibling subtrees. -/
  def idsList : List (RawSafraTree Q n) → List (Fin (2 * n))
    | [] => []
    | c :: cs => ids c ++ idsList cs
end

@[simp] theorem ids_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) :
    (node id S g cs).ids = id :: idsList cs := by rfl

@[simp] theorem idsList_nil : idsList ([] : List (RawSafraTree Q n)) = [] := by rfl

@[simp] theorem idsList_cons (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n)) :
    idsList (c :: cs) = c.ids ++ idsList cs := by rfl

theorem idsList_append (cs₁ cs₂ : List (RawSafraTree Q n)) :
    idsList (cs₁ ++ cs₂) = idsList cs₁ ++ idsList cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, List.append_assoc]

theorem rootId_mem_ids (t : RawSafraTree Q n) : t.rootId ∈ t.ids := by
  cases t; simp

theorem mem_idsList_iff {cs : List (RawSafraTree Q n)} {ℓ : Fin (2 * n)} :
    ℓ ∈ idsList cs ↔ ∃ c ∈ cs, ℓ ∈ c.ids := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Number of nodes in a raw Safra tree. -/
def nodeCount (t : RawSafraTree Q n) : ℕ := t.ids.length

theorem nodeCount_pos (t : RawSafraTree Q n) : 1 ≤ t.nodeCount := by
  cases t; simp [nodeCount]

theorem idsList_length (cs : List (RawSafraTree Q n)) :
    (idsList cs).length = (cs.map nodeCount).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [nodeCount, ih]

theorem nodeCount_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) :
    (node id S g cs).nodeCount = 1 + (cs.map nodeCount).sum := by
  simp only [nodeCount, ids_node, List.length_cons, idsList_length]; omega

theorem length_le_sum_nodeCount (cs : List (RawSafraTree Q n)) :
    cs.length ≤ (cs.map nodeCount).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := c.nodeCount_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

mutual
  /-- Look up the leftmost subtree whose root has label `ℓ`. -/
  def findNode : RawSafraTree Q n → Fin (2 * n) → Option (RawSafraTree Q n)
    | .node id S g cs, ℓ =>
      if id = ℓ then some (.node id S g cs) else findNodeList cs ℓ

  /-- Search a list of sibling subtrees for root label `ℓ`. -/
  def findNodeList : List (RawSafraTree Q n) → Fin (2 * n) → Option (RawSafraTree Q n)
    | [], _ => none
    | c :: cs, ℓ =>
      match findNode c ℓ with
      | some s => some s
      | none => findNodeList cs ℓ
end

theorem findNode_node (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) (ℓ : Fin (2 * n)) :
    (node id S g cs).findNode ℓ =
      if id = ℓ then some (node id S g cs) else findNodeList cs ℓ := by rfl

@[simp] theorem findNodeList_nil (ℓ : Fin (2 * n)) :
    findNodeList ([] : List (RawSafraTree Q n)) ℓ = none := by rfl

theorem findNodeList_cons (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n))
    (ℓ : Fin (2 * n)) :
    findNodeList (c :: cs) ℓ =
      match c.findNode ℓ with | some s => some s | none => findNodeList cs ℓ := by rfl

theorem findNode_self (t : RawSafraTree Q n) : t.findNode t.rootId = some t := by
  cases t; simp [findNode_node]

theorem findNode_isSome_iff (t : RawSafraTree Q n) (ℓ : Fin (2 * n)) :
    (t.findNode ℓ).isSome ↔ ℓ ∈ t.ids := by
  match t with
  | .node id S g cs =>
    have hlist : ∀ l : List (RawSafraTree Q n),
        (∀ c ∈ l, (c.findNode ℓ).isSome ↔ ℓ ∈ c.ids) →
        ((findNodeList l ℓ).isSome ↔ ℓ ∈ idsList l) := by
      intro l hl
      induction l with
      | nil => simp
      | cons c cs ih =>
        rw [findNodeList_cons, idsList_cons, List.mem_append]
        have hc := hl c List.mem_cons_self
        have hcs := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
        cases h : c.findNode ℓ with
        | none => simp [h] at hc; simp [hc, hcs]
        | some s => simp [h] at hc; simp [hc]
    rw [findNode_node, ids_node, List.mem_cons]
    by_cases heq : id = ℓ
    · subst heq; simp
    · simp only [heq, ↓reduceIte, Ne.symm heq, false_or]
      exact hlist cs fun c hc => findNode_isSome_iff c ℓ
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem findNode_eq_none_iff (t : RawSafraTree Q n) (ℓ : Fin (2 * n)) :
    t.findNode ℓ = none ↔ ℓ ∉ t.ids := by
  have h := findNode_isSome_iff t ℓ
  cases hf : t.findNode ℓ with
  | none =>
    simp only [hf, Option.isSome_none, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some s =>
    simp only [hf, Option.isSome_some, true_iff] at h
    exact ⟨fun h' => (by cases h'), fun h' => absurd h h'⟩

theorem findNode_rootId_eq (t : RawSafraTree Q n) {ℓ : Fin (2 * n)} {s : RawSafraTree Q n}
    (h : t.findNode ℓ = some s) : s.rootId = ℓ := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at h
    split_ifs at h with heq
    · cases h; exact heq
    · have hlist : ∀ l : List (RawSafraTree Q n),
          (∀ c ∈ l, ∀ x, c.findNode ℓ = some x → x.rootId = ℓ) →
          findNodeList l ℓ = some s → s.rootId = ℓ := by
        intro l hl hfl
        induction l with
        | nil => simp at hfl
        | cons c cs ih =>
          rw [findNodeList_cons] at hfl
          cases hc : c.findNode ℓ with
          | none =>
            rw [hc] at hfl
            exact ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hfl
          | some x =>
            rw [hc] at hfl; cases hfl
            exact hl c List.mem_cons_self s hc
      exact hlist cs (fun c hc x hx => findNode_rootId_eq c hx) h
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem findNodeList_mem {l : List (RawSafraTree Q n)} {ℓ : Fin (2 * n)} {s : RawSafraTree Q n}
    (h : findNodeList l ℓ = some s) : ∃ c ∈ l, c.findNode ℓ = some s := by
  induction l with
  | nil => simp at h
  | cons c cs ih =>
    rw [findNodeList_cons] at h
    cases hc : c.findNode ℓ with
    | none =>
      rw [hc] at h
      obtain ⟨d, hd, hfd⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, hfd⟩
    | some x =>
      rw [hc] at h; cases h
      exact ⟨c, List.mem_cons_self, hc⟩

theorem nodup_of_mem_idsList {l : List (RawSafraTree Q n)} (hnd : (idsList l).Nodup)
    {c : RawSafraTree Q n} (hc : c ∈ l) : c.ids.Nodup := by
  induction l with
  | nil => cases hc
  | cons d ds ih =>
    rw [idsList_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hc with rfl | hcds
    · exact hnd.1
    · exact ih hnd.2.1 hcds

theorem findNode_of_child {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} (hnd : (node id S g cs).ids.Nodup)
    {c : RawSafraTree Q n} (hc : c ∈ cs) {ℓ : Fin (2 * n)} {s : RawSafraTree Q n}
    (hs : c.findNode ℓ = some s) : (node id S g cs).findNode ℓ = some s := by
  have hℓc : ℓ ∈ c.ids := (findNode_isSome_iff c ℓ).1 (by simp [hs])
  rw [ids_node, List.nodup_cons] at hnd
  have hne : id ≠ ℓ := fun h => hnd.1 (h ▸ mem_idsList_iff.2 ⟨c, hc, hℓc⟩)
  rw [findNode_node, ite_eq_right_iff.2 (fun h => absurd h hne)]
  have hlist : ∀ l : List (RawSafraTree Q n), (idsList l).Nodup → c ∈ l →
      findNodeList l ℓ = some s := by
    intro l hndl hcl
    induction l with
    | nil => cases hcl
    | cons d ds ih =>
      rw [idsList_cons, List.nodup_append] at hndl
      rw [findNodeList_cons]
      rcases List.mem_cons.1 hcl with rfl | hcds
      · simp [hs]
      · have hnotd : ℓ ∉ d.ids := fun h =>
          hndl.2.2 ℓ h ℓ (mem_idsList_iff.2 ⟨c, hcds, hℓc⟩) rfl
        rw [(findNode_eq_none_iff d ℓ).2 hnotd]
        exact ih hndl.2.1 hcds
  exact hlist cs hnd.2 hc

theorem findNode_sub_nodup {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)}
    (hnd : t.ids.Nodup) (hs : t.findNode ℓ = some s) : s.ids.Nodup := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hs
    split_ifs at hs with heq
    · cases hs; exact hnd
    · rw [ids_node, List.nodup_cons] at hnd
      obtain ⟨c, hc, hfc⟩ := findNodeList_mem hs
      exact findNode_sub_nodup (nodup_of_mem_idsList hnd.2 hc) hfc
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem findNode_trans {t s u : RawSafraTree Q n} {ℓ₁ ℓ₂ : Fin (2 * n)}
    (hnd : t.ids.Nodup) (hs : t.findNode ℓ₁ = some s) (hu : s.findNode ℓ₂ = some u) :
    t.findNode ℓ₂ = some u := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hs
    split_ifs at hs with heq
    · cases hs; exact hu
    · have hnd' := hnd
      rw [ids_node, List.nodup_cons] at hnd'
      obtain ⟨c, hc, hfc⟩ := findNodeList_mem hs
      exact findNode_of_child hnd hc (findNode_trans (nodup_of_mem_idsList hnd'.2 hc) hfc hu)
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

/-- Local structural invariants for a non-root subtree: nonempty state set, strict child-union
containment, and pairwise disjoint siblings (`main.tex:1815–1820`). -/
def SubtreeValid [DecidableEq Q] : RawSafraTree Q n → Prop
  | .node _ S _ cs =>
    S.Nonempty ∧
    unionStates cs ⊂ S ∧
    cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
    (∀ c ∈ cs, SubtreeValid c)

theorem subtreeValid_node_iff [DecidableEq Q] {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} :
    (node id S g cs).SubtreeValid ↔
      S.Nonempty ∧ unionStates cs ⊂ S ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
      (∀ c ∈ cs, SubtreeValid c) := by rw [SubtreeValid]

/-- Full Safra-tree validity (`main.tex:1805–1827`): distinct labels in `Fin (2 * n)`, every
non-root node has nonempty state set, strict child-union containment whenever `S.Nonempty` (and
empty children list when `S = ∅`), and pairwise disjoint siblings at every node. -/
def IsValid [DecidableEq Q] : RawSafraTree Q n → Prop
  | .node id S g cs =>
    (node id S g cs).ids.Nodup ∧
    (S.Nonempty → unionStates cs ⊂ S) ∧
    (S = ∅ → cs = []) ∧
    cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
    (∀ c ∈ cs, SubtreeValid c)

theorem isValid_node_iff [DecidableEq Q] {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} :
    (node id S g cs).IsValid ↔
      (node id S g cs).ids.Nodup ∧
      (S.Nonempty → unionStates cs ⊂ S) ∧
      (S = ∅ → cs = []) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
      (∀ c ∈ cs, SubtreeValid c) := by rfl

theorem IsValid.nodup [DecidableEq Q] {t : RawSafraTree Q n} (hv : t.IsValid) : t.ids.Nodup := by
  cases t; exact (isValid_node_iff.1 hv).1

theorem unionStates_card_eq_sum [DecidableEq Q] {cs : List (RawSafraTree Q n)}
    (hdisj : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates)) :
    (unionStates cs).card = (cs.map fun c => c.rootStates.card).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons] at hdisj
    have hd : Disjoint c.rootStates (unionStates cs) := by
      rw [Finset.disjoint_left]
      intro q hq hqu
      obtain ⟨d, hdmem, hqd⟩ := mem_unionStates.1 hqu
      exact Finset.disjoint_left.1 (hdisj.1 d hdmem) hq hqd
    simp [Finset.card_union_of_disjoint hd, ih hdisj.2]

theorem SubtreeValid.nodeCount_le_card [DecidableEq Q] {t : RawSafraTree Q n}
    (hv : t.SubtreeValid) : t.nodeCount ≤ t.rootStates.card := by
  match t with
  | .node id S g cs =>
    obtain ⟨_, hssub, hdisj, hch⟩ := subtreeValid_node_iff.1 hv
    rw [nodeCount_node, rootStates_node]
    have hsum : (cs.map nodeCount).sum ≤ (cs.map fun c => c.rootStates.card).sum := by
      have aux : ∀ l : List (RawSafraTree Q n), (∀ c ∈ l, c.nodeCount ≤ c.rootStates.card) →
          (l.map nodeCount).sum ≤ (l.map fun c => c.rootStates.card).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl c List.mem_cons_self)
            (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
      exact aux cs fun c hc => SubtreeValid.nodeCount_le_card (hch c hc)
    have hlt : (unionStates cs).card < S.card := Finset.card_lt_card hssub
    rw [unionStates_card_eq_sum hdisj] at hlt
    omega
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

/-- **`main.tex:1822`**: every valid Safra tree has at most `|Q|` nodes (when `1 ≤ |Q|`). -/
theorem IsValid.nodeCount_le_card [Fintype Q] [DecidableEq Q] (hn : 1 ≤ Fintype.card Q)
    {t : RawSafraTree Q n} (hv : t.IsValid) : t.nodeCount ≤ Fintype.card Q := by
  cases t with
  | node id S g cs =>
    obtain ⟨_, hssub, hemp, hdisj, hch⟩ := isValid_node_iff.1 hv
    by_cases hne : S.Nonempty
    · have hsub : (node id S g cs).SubtreeValid :=
        subtreeValid_node_iff.2 ⟨hne, hssub hne, hdisj, hch⟩
      exact hsub.nodeCount_le_card.trans (Finset.card_le_univ S)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hemp hne, nodeCount_node]
      simpa using hn

theorem SubtreeValid.rootStates_subset [DecidableEq Q] {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)}
    (hv : t.SubtreeValid) (hs : t.findNode ℓ = some s) : s.rootStates ⊆ t.rootStates := by
  match t with
  | .node id S g cs =>
    obtain ⟨_, hssub, _, hch⟩ := subtreeValid_node_iff.1 hv
    rw [findNode_node] at hs
    split_ifs at hs with heq
    · cases hs; exact subset_rfl
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hs
      exact ((SubtreeValid.rootStates_subset (hch c hc) hfc).trans
        (rootStates_subset_unionStates hc)).trans hssub.1
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem IsValid.rootStates_subset [DecidableEq Q] {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)}
    (hv : t.IsValid) (hs : t.findNode ℓ = some s) : s.rootStates ⊆ t.rootStates := by
  cases t with
  | node id S g cs =>
    obtain ⟨_, hssub, hemp, hdisj, hch⟩ := isValid_node_iff.1 hv
    by_cases hne : S.Nonempty
    · exact SubtreeValid.rootStates_subset
        (subtreeValid_node_iff.2 ⟨hne, hssub hne, hdisj, hch⟩) hs
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hemp hne, findNode_node] at hs
      split_ifs at hs
      · cases hs; exact subset_rfl
      · simp at hs

theorem SubtreeValid.findNode_subtreeValid [DecidableEq Q] {t s : RawSafraTree Q n}
    {ℓ : Fin (2 * n)} (hv : t.SubtreeValid) (hs : t.findNode ℓ = some s) : s.SubtreeValid := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hs
    split_ifs at hs with heq
    · cases hs; exact hv
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hs
      exact SubtreeValid.findNode_subtreeValid ((subtreeValid_node_iff.1 hv).2.2.2 c hc) hfc
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem IsValid.findNode_subtreeValid [DecidableEq Q] {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)}
    (hv : t.IsValid) (hs : t.findNode ℓ = some s) (hne : ℓ ≠ t.rootId) : s.SubtreeValid := by
  cases t with
  | node id S g cs =>
    rw [findNode_node] at hs
    rw [rootId_node] at hne
    rw [ite_eq_right_iff.2 (fun h : id = ℓ => absurd h.symm hne)] at hs
    obtain ⟨c, hc, hfc⟩ := findNodeList_mem hs
    exact SubtreeValid.findNode_subtreeValid ((isValid_node_iff.1 hv).2.2.2.2 c hc) hfc

/-- Condition (2) (`main.tex:1817`): for any two nodes in sibling subtrees of a valid Safra tree,
their state sets are disjoint. -/
theorem IsValid.disjoint_of_sibling_subtrees [DecidableEq Q] {c₁ c₂ s₁ s₂ : RawSafraTree Q n}
    {ℓ₁ ℓ₂ : Fin (2 * n)} (hv₁ : c₁.SubtreeValid) (hv₂ : c₂.SubtreeValid)
    (hdisj : Disjoint c₁.rootStates c₂.rootStates)
    (h₁ : c₁.findNode ℓ₁ = some s₁) (h₂ : c₂.findNode ℓ₂ = some s₂) :
    Disjoint s₁.rootStates s₂.rootStates :=
  hdisj.mono (hv₁.rootStates_subset h₁) (hv₂.rootStates_subset h₂)

/-- Finite encoding of a valid Safra tree into its root label and node table, proving finiteness
of the Safra state space (`main.tex:1801, 1822`). -/
private def toTable (t : RawSafraTree Q n) :
    Fin (2 * n) × (Fin (2 * n) → Option (Finset Q × Bool × (Fin n → Option (Fin (2 * n))))) :=
  (t.rootId, fun ℓ =>
    (t.findNode ℓ).map fun s =>
      (s.rootStates, s.rootGreen, fun k : Fin n => (s.rootChildren[k.val]?).map rootId))

private theorem sub_eq_of_toTable_eq {t₁ t₂ : RawSafraTree Q n}
    (hnd₁ : t₁.ids.Nodup) (hnd₂ : t₂.ids.Nodup) (htab : toTable t₁ = toTable t₂)
    (s₁ s₂ : RawSafraTree Q n) (ℓ : Fin (2 * n))
    (hs₁ : t₁.findNode ℓ = some s₁) (hs₂ : t₂.findNode ℓ = some s₂)
    (hc₁ : s₁.nodeCount ≤ n) (hc₂ : s₂.nodeCount ≤ n) : s₁ = s₂ := by
  match s₁ with
  | .node id₁ S₁ g₁ cs₁ =>
    have hid₁ : id₁ = ℓ := findNode_rootId_eq t₁ hs₁
    have htab_ℓ := congrArg (fun p => p.2 ℓ) htab
    dsimp only [toTable] at htab_ℓ
    rw [hs₁, hs₂] at htab_ℓ
    cases s₂ with
    | node id₂ S₂ g₂ cs₂ =>
      have hid₂ : id₂ = ℓ := findNode_rootId_eq t₂ hs₂
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, rootStates_node,
        rootGreen_node, rootChildren_node] at htab_ℓ
      obtain ⟨rfl, rfl, hch⟩ := htab_ℓ
      have hlen₁ : cs₁.length < n := by
        rw [nodeCount_node] at hc₁
        have := length_le_sum_nodeCount cs₁; omega
      have hlen₂ : cs₂.length < n := by
        rw [nodeCount_node] at hc₂
        have := length_le_sum_nodeCount cs₂; omega
      have hlenEq : cs₁.length = cs₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hk := congrFun hch ⟨cs₁.length, by omega⟩
          simp [List.getElem?_eq_getElem hlt] at hk
        · have hk := congrFun hch ⟨cs₂.length, by omega⟩
          simp [List.getElem?_eq_getElem hlt] at hk
      have hcs_eq : cs₁ = cs₂ := by
        refine List.ext_getElem hlenEq fun k hk₁ hk₂ => ?_
        have hk := congrFun hch ⟨k, by omega⟩
        simp only [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
          Option.map_some, Option.some.injEq] at hk
        have hf₁ : t₁.findNode (cs₁[k]'hk₁).rootId = some (cs₁[k]'hk₁) :=
          findNode_trans hnd₁ hs₁
            (findNode_of_child (findNode_sub_nodup hnd₁ hs₁) (List.getElem_mem hk₁)
              (findNode_self _))
        have hf₂ : t₂.findNode (cs₁[k]'hk₁).rootId = some (cs₂[k]'hk₂) := by
          rw [hk]
          exact findNode_trans hnd₂ hs₂
            (findNode_of_child (findNode_sub_nodup hnd₂ hs₂) (List.getElem_mem hk₂)
              (findNode_self _))
        have hck₁ : (cs₁[k]'hk₁).nodeCount ≤ n := by
          rw [nodeCount_node] at hc₁
          have hle : (cs₁[k]'hk₁).nodeCount ≤ (cs₁.map nodeCount).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk₁))
          omega
        have hck₂ : (cs₂[k]'hk₂).nodeCount ≤ n := by
          rw [nodeCount_node] at hc₂
          have hle : (cs₂[k]'hk₂).nodeCount ≤ (cs₂.map nodeCount).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk₂))
          omega
        exact sub_eq_of_toTable_eq hnd₁ hnd₂ htab (cs₁[k]'hk₁) (cs₂[k]'hk₂)
          (cs₁[k]'hk₁).rootId hf₁ hf₂ hck₁ hck₂
      rw [hid₁, hid₂, hcs_eq]
termination_by sizeOf s₁
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (List.getElem_mem hk₁)
  simp_wf; omega

private theorem eq_of_toTable_eq {t₁ t₂ : RawSafraTree Q n}
    (hnd₁ : t₁.ids.Nodup) (hnd₂ : t₂.ids.Nodup)
    (hcnt₁ : t₁.nodeCount ≤ n) (hcnt₂ : t₂.nodeCount ≤ n)
    (htab : toTable t₁ = toTable t₂) : t₁ = t₂ := by
  have hroot : t₁.rootId = t₂.rootId := congrArg Prod.fst htab
  exact sub_eq_of_toTable_eq hnd₁ hnd₂ htab t₁ t₂ t₁.rootId
    (findNode_self t₁) (hroot ▸ findNode_self t₂) hcnt₁ hcnt₂

/-! ### Part 2: Safra Transition Steps (i)–(vi) (`main.tex:1828–1856`) -/

mutual
  /-- Steps (i)–(ii) (`main.tex:1832–1838`): spawn a rightmost child labelled `S ∩ F` at each node
  whose state set intersects `F`, assigning distinct fresh labels drawn from `avail`. -/
  def spawnAux [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)] :
      RawSafraTree Q n → List (Fin (2 * n)) → RawSafraTree Q n × List (Fin (2 * n))
    | .node id S g cs, avail =>
      let (cs', avail') := spawnList F cs avail
      let SF := S.filter (· ∈ F)
      if SF.Nonempty then
        match avail' with
        | newId :: rest => (.node id S g (cs' ++ [.node newId SF false []]), rest)
        | [] => (.node id S g cs', [])
      else (.node id S g cs', avail')

  /-- Thread `avail` left-to-right across a list of sibling subtrees. -/
  def spawnList [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)] :
      List (RawSafraTree Q n) → List (Fin (2 * n)) →
        List (RawSafraTree Q n) × List (Fin (2 * n))
    | [], avail => ([], avail)
    | c :: cs, avail =>
      let (c', avail₁) := spawnAux F c avail
      let (cs', avail₂) := spawnList F cs avail₁
      (c' :: cs', avail₂)
end

mutual
  /-- Step (iii) (`main.tex:1839, 1897–1903`): apply local subset transition and intersect every
  node label with the chosen root target set `X'`. -/
  noncomputable def applyStep [Fintype Q] [DecidableEq Q] {α : Type v}
      (A : FinAutomaton Q α) (a : α) (X' : Finset Q) : RawSafraTree Q n → RawSafraTree Q n
    | .node id S g cs =>
      .node id (stepFinset A.toPointedNA S a ∩ X') g (applyStepList A a X' cs)

  /-- Map `applyStep` across children. -/
  noncomputable def applyStepList [Fintype Q] [DecidableEq Q] {α : Type v}
      (A : FinAutomaton Q α) (a : α) (X' : Finset Q) :
      List (RawSafraTree Q n) → List (RawSafraTree Q n)
    | [] => []
    | c :: cs => applyStep A a X' c :: applyStepList A a X' cs
end

mutual
  /-- Step (iv) (`main.tex:1847–1848`): horizontal deduplication keeping only the leftmost copy of
  each state among siblings (top-down intersection with `allowed`). -/
  def dedupAux [DecidableEq Q] : RawSafraTree Q n → Finset Q → RawSafraTree Q n
    | .node id S g cs, allowed =>
      let S' := S ∩ allowed
      .node id S' g (dedupList cs S' ∅)

  /-- Deduplicate siblings left-to-right against accumulated states `seen`. -/
  def dedupList [DecidableEq Q] :
      List (RawSafraTree Q n) → Finset Q → Finset Q → List (RawSafraTree Q n)
    | [], _, _ => []
    | c :: cs, parentS, seen =>
      dedupAux c (parentS \ seen) :: dedupList cs parentS (seen ∪ c.rootStates)
end

mutual
  /-- Step (v) (`main.tex:1850`): remove all non-root nodes whose state set is empty. -/
  def pruneEmpty [DecidableEq Q] : RawSafraTree Q n → RawSafraTree Q n
    | .node id S g cs => .node id S g (pruneList cs)

  /-- Filter out empty children and recurse on surviving children. -/
  def pruneList [DecidableEq Q] : List (RawSafraTree Q n) → List (RawSafraTree Q n)
    | [] => []
    | c :: cs =>
      if c.rootStates.Nonempty then pruneEmpty c :: pruneList cs else pruneList cs
end

mutual
  /-- Step (vi) (`main.tex:1852–1854`, with the essential `S.Nonempty` guard of Formalization
  Note 4): if a node has nonempty state set equal to the union of its children's state sets,
  delete its children and colour it Green; otherwise colour it White and recurse. -/
  def markGreen [DecidableEq Q] : RawSafraTree Q n → RawSafraTree Q n
    | .node id S _ cs =>
      if S.Nonempty ∧ unionStates cs = S then .node id S true []
      else .node id S false (markGreenList cs)

  /-- Apply `markGreen` to every child. -/
  def markGreenList [DecidableEq Q] : List (RawSafraTree Q n) → List (RawSafraTree Q n)
    | [] => []
    | c :: cs => markGreen c :: markGreenList cs
end

mutual
  /-- Literal unguarded Step (vi) from `main.tex:1853` (omitting `S.Nonempty`), formalized solely
  to verify **Formalization Note 4** (`unguardedSafra_false_accepts_empty_nba`). -/
  def markGreenUnguarded [DecidableEq Q] : RawSafraTree Q n → RawSafraTree Q n
    | .node id S _ cs =>
      if unionStates cs = S then .node id S true []
      else .node id S false (markGreenUnguardedList cs)

  /-- Apply `markGreenUnguarded` to every child. -/
  def markGreenUnguardedList [DecidableEq Q] : List (RawSafraTree Q n) → List (RawSafraTree Q n)
    | [] => []
    | c :: cs => markGreenUnguarded c :: markGreenUnguardedList cs
end

/-- Fresh label pool `Fin (2 * n) \ t.ids` for step (ii) (`main.tex:1837–1838`). -/
def freshLabels (t : RawSafraTree Q n) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter fun ℓ => decide (ℓ ∉ t.ids)

/-- Combined steps (i)–(vi) on a raw Safra tree with target root subset `X'`. -/
noncomputable def rawSafraStep [Fintype Q] [DecidableEq Q] {α : Type v}
    (A : FinAutomaton Q α) (t : RawSafraTree Q n) (a : α) (X' : Finset Q) :
    RawSafraTree Q n := by
  classical
  let t₁ := (spawnAux A.accept t (freshLabels t)).1
  let t₂ := applyStep A a X' t₁
  let t₃ := dedupAux t₂ X'
  let t₄ := pruneEmpty t₃
  exact markGreen t₄

/-- Literal unguarded Safra step using `markGreenUnguarded` (Formalization Note 4). -/
noncomputable def rawSafraStepUnguarded [Fintype Q] [DecidableEq Q] {α : Type v}
    (A : FinAutomaton Q α) (t : RawSafraTree Q n) (a : α) :
    RawSafraTree Q n := by
  classical
  let X' := stepFinset A.toPointedNA t.rootStates a
  let t₁ := (spawnAux A.accept t (freshLabels t)).1
  let t₂ := applyStep A a X' t₁
  let t₃ := dedupAux t₂ X'
  let t₄ := pruneEmpty t₃
  exact markGreenUnguarded t₄

/-! ### Part 3: Structural Invariant Preservation Through Steps (i)–(vi) -/

/-- Every child's state set is contained in its parent's state set throughout the tree. -/
def IsMonotone : RawSafraTree Q n → Prop
  | .node _ S _ cs => ∀ c ∈ cs, c.rootStates ⊆ S ∧ IsMonotone c

theorem isMonotone_node_iff {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} :
    (node id S g cs).IsMonotone ↔ ∀ c ∈ cs, c.rootStates ⊆ S ∧ IsMonotone c := by rw [IsMonotone]

/-- Siblings have pairwise disjoint state sets at every node in the tree. -/
def SiblingsDisjoint : RawSafraTree Q n → Prop
  | .node _ _ _ cs =>
    cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
    (∀ c ∈ cs, SiblingsDisjoint c)

theorem siblingsDisjoint_node_iff {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} :
    (node id S g cs).SiblingsDisjoint ↔
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
      (∀ c ∈ cs, SiblingsDisjoint c) := by rw [SiblingsDisjoint]

/-- Every node in the tree has nonempty state set. -/
def AllNonempty : RawSafraTree Q n → Prop
  | .node _ S _ cs => S.Nonempty ∧ ∀ c ∈ cs, AllNonempty c

theorem allNonempty_node_iff {id : Fin (2 * n)} {S : Finset Q} {g : Bool}
    {cs : List (RawSafraTree Q n)} :
    (node id S g cs).AllNonempty ↔ S.Nonempty ∧ ∀ c ∈ cs, AllNonempty c := by rw [AllNonempty]

theorem freshLabels_spec (t : RawSafraTree Q n) :
    (freshLabels t).Nodup ∧
    (∀ ℓ ∈ freshLabels t, ℓ ∉ t.ids) ∧
    2 * n - t.nodeCount ≤ (freshLabels t).length := by
  have hnd : (freshLabels t).Nodup := (List.nodup_finRange (2 * n)).filter _
  have hdisj : ∀ ℓ ∈ freshLabels t, ℓ ∉ t.ids := by
    intro ℓ hℓ
    simp only [freshLabels, List.mem_filter, decide_eq_true_eq] at hℓ
    exact hℓ.2
  have hlen : 2 * n - t.nodeCount ≤ (freshLabels t).length := by
    have hcard : ((freshLabels t).toFinset).card = (freshLabels t).length :=
      List.toFinset_card_of_nodup hnd
    have huniv : (freshLabels t).toFinset ∪ t.ids.toFinset = Finset.univ := by
      ext ℓ
      simp only [Finset.mem_union, List.mem_toFinset, freshLabels, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_univ, iff_true]
      tauto
    have hle := Finset.card_union_le (freshLabels t).toFinset t.ids.toFinset
    rw [huniv, Finset.card_univ, Fintype.card_fin, hcard] at hle
    have htid : t.ids.toFinset.card ≤ t.nodeCount := List.toFinset_card_le t.ids
    omega
  exact ⟨hnd, hdisj, hlen⟩

private theorem spawnAux_spec_list_of [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)]
    (l : List (RawSafraTree Q n))
    (hl : ∀ c ∈ l, ∀ av, ∃ pref, av = pref ++ (spawnAux F c av).2 ∧
      pref.length ≤ c.nodeCount ∧
      (spawnAux F c av).1.rootId = c.rootId ∧
      (spawnAux F c av).1.rootStates = c.rootStates ∧
      (∀ ℓ ∈ (spawnAux F c av).1.ids, ℓ ∈ c.ids ∨ ℓ ∈ pref) ∧
      (c.ids.Nodup → av.Nodup → (∀ ℓ ∈ c.ids, ℓ ∉ av) →
        (spawnAux F c av).1.ids.Nodup))
    (av : List (Fin (2 * n))) :
    ∃ pref, av = pref ++ (spawnList F l av).2 ∧
      pref.length ≤ (l.map nodeCount).sum ∧
      (∀ ℓ ∈ idsList (spawnList F l av).1, ℓ ∈ idsList l ∨ ℓ ∈ pref) ∧
      ((idsList l).Nodup → av.Nodup → (∀ ℓ ∈ idsList l, ℓ ∉ av) →
        (idsList (spawnList F l av).1).Nodup) := by
  induction l generalizing av with
  | nil =>
    exact ⟨[], by simp [spawnList], by simp, fun _ h => by simp [spawnList] at h,
      fun _ _ _ => by simp [spawnList]⟩
  | cons c cs ih =>
    obtain ⟨p₁, hp₁, hlen₁, _, _, hmem₁, hnd₁⟩ := hl c List.mem_cons_self av
    obtain ⟨p₂, hp₂, hlen₂, hmem₂, hnd₂⟩ :=
      ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) (spawnAux F c av).2
    refine ⟨p₁ ++ p₂, ?_, ?_, ?_, ?_⟩
    · change av = (p₁ ++ p₂) ++ (spawnList F cs (spawnAux F c av).2).2
      rw [List.append_assoc, ← hp₂]; exact hp₁
    · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · intro ℓ hℓ
      change ℓ ∈ (spawnAux F c av).1.ids ++ idsList (spawnList F cs (spawnAux F c av).2).1 at hℓ
      rw [List.mem_append] at hℓ
      rcases hℓ with h1 | h2
      · rcases hmem₁ ℓ h1 with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · rcases hmem₂ ℓ h2 with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
    · intro hnd_l hnd_av hdisj
      rw [idsList_cons, List.nodup_append] at hnd_l
      rw [hp₁, List.nodup_append] at hnd_av
      have hdisj₁ : ∀ ℓ ∈ c.ids, ℓ ∉ av := fun ℓ h => hdisj ℓ (by simp [h])
      have hdisj₂ : ∀ ℓ ∈ idsList cs, ℓ ∉ (spawnAux F c av).2 := fun ℓ h hmem =>
        hdisj ℓ (by simp [h]) (by rw [hp₁]; exact List.mem_append_right p₁ hmem)
      have hc' := hnd₁ hnd_l.1 (by rw [hp₁]; exact List.nodup_append.2 hnd_av) hdisj₁
      have hcs' := hnd₂ hnd_l.2.1 hnd_av.2.1 hdisj₂
      change ((spawnAux F c av).1.ids ++ idsList (spawnList F cs (spawnAux F c av).2).1).Nodup
      rw [List.nodup_append]
      refine ⟨hc', hcs', fun a ha b hb hEq => ?_⟩
      subst hEq
      rcases hmem₁ a ha with ha1 | ha1 <;> rcases hmem₂ a hb with ha2 | ha2
      · exact hnd_l.2.2 a ha1 a ha2 rfl
      · exact hdisj a (by simp [ha1])
          (by rw [hp₁, hp₂]; exact List.mem_append_right p₁ (List.mem_append_left _ ha2))
      · exact hdisj a (by simp [ha2]) (by rw [hp₁]; exact List.mem_append_left _ ha1)
      · exact hnd_av.2.2 a ha1 a (by rw [hp₂]; exact List.mem_append_left _ ha2) rfl

theorem spawnAux_spec_tree [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)]
    (t : RawSafraTree Q n) (avail : List (Fin (2 * n))) :
    ∃ pref, avail = pref ++ (spawnAux F t avail).2 ∧
      pref.length ≤ t.nodeCount ∧
      (spawnAux F t avail).1.rootId = t.rootId ∧
      (spawnAux F t avail).1.rootStates = t.rootStates ∧
      (∀ ℓ ∈ (spawnAux F t avail).1.ids, ℓ ∈ t.ids ∨ ℓ ∈ pref) ∧
      (t.ids.Nodup → avail.Nodup → (∀ ℓ ∈ t.ids, ℓ ∉ avail) →
        (spawnAux F t avail).1.ids.Nodup) := by
  match t with
  | .node id S g cs =>
    obtain ⟨p₁, hp₁, hlen₁, hmem₁, hnd₁⟩ :=
      spawnAux_spec_list_of F cs (fun c hc av => spawnAux_spec_tree F c av) avail
    simp only [spawnAux]
    by_cases hSF : (S.filter (· ∈ F)).Nonempty
    · simp only [hSF, ↓reduceIte]
      cases hrem : (spawnList F cs avail).2 with
      | nil =>
        refine ⟨p₁, by
            rw [hrem, List.append_nil] at hp₁; dsimp only; rw [List.append_nil]; exact hp₁,
          by rw [nodeCount_node]; omega,
          rfl, rfl, fun ℓ hℓ => ?_, fun hnd hnda hdisj => ?_⟩
        · simp only [ids_node, List.mem_cons] at hℓ ⊢
          rcases hℓ with rfl | hℓ
          · exact Or.inl (Or.inl rfl)
          · rcases hmem₁ ℓ hℓ with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        · rw [ids_node, List.nodup_cons] at hnd ⊢
          refine ⟨fun hmem => ?_, hnd₁ hnd.2 hnda (fun ℓ h => hdisj ℓ (by simp [h]))⟩
          rcases hmem₁ id hmem with h | h
          · exact hnd.1 h
          · exact hdisj id (by simp) (by rw [hp₁]; exact List.mem_append_left _ h)
      | cons newId rest =>
        refine ⟨p₁ ++ [newId], by rw [List.append_assoc]; simpa [hrem] using hp₁,
          by rw [nodeCount_node]; simp; omega, rfl, rfl, fun ℓ hℓ => ?_,
          fun hnd hnda hdisj => ?_⟩
        · simp only [ids_node, idsList_append, idsList_cons, idsList_nil, List.append_nil,
            List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hℓ ⊢
          rcases hℓ with rfl | (hℓ | rfl)
          · exact Or.inl (Or.inl rfl)
          · rcases hmem₁ ℓ hℓ with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr rfl)
        · rw [ids_node, List.nodup_cons] at hnd ⊢
          rw [hp₁, hrem, List.nodup_append, List.nodup_cons] at hnda
          have hcsnd := hnd₁ hnd.2 (by
            rw [hp₁, hrem]; exact List.nodup_append.2 ⟨hnda.1, List.nodup_cons.2 hnda.2.1,
              hnda.2.2⟩) (fun ℓ h => hdisj ℓ (by simp [h]))
          have hnew_not_t : newId ∉ id :: idsList cs := fun h =>
            hdisj newId h (by rw [hp₁, hrem]; exact List.mem_append_right _ List.mem_cons_self)
          have hnew_not_p1 : newId ∉ p₁ := fun h =>
            hnda.2.2 newId h newId List.mem_cons_self rfl
          refine ⟨fun hmem => ?_, ?_⟩
          · simp only [ids_node, idsList_append, idsList_cons, idsList_nil, List.append_nil,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | rfl
            · rcases hmem₁ id h with h | h
              · exact hnd.1 h
              · exact hdisj id (by simp) (by rw [hp₁]; exact List.mem_append_left _ h)
            · exact hnew_not_t (List.mem_cons_self)
          · simp only [idsList_append, idsList_cons, idsList_nil, List.append_nil, ids_node]
            rw [List.nodup_append]
            refine ⟨hcsnd, List.nodup_singleton newId, fun a ha b hb hEq => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb; subst hEq
            rcases hmem₁ a ha with h | h
            · exact hnew_not_t (List.mem_cons_of_mem _ h)
            · exact hnew_not_p1 h
    · simp only [hSF, ↓reduceIte]
      refine ⟨p₁, hp₁, by rw [nodeCount_node]; omega, rfl, rfl, fun ℓ hℓ => ?_,
        fun hnd hnda hdisj => ?_⟩
      · simp only [ids_node, List.mem_cons] at hℓ ⊢
        rcases hℓ with rfl | hℓ
        · exact Or.inl (Or.inl rfl)
        · rcases hmem₁ ℓ hℓ with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      · rw [ids_node, List.nodup_cons] at hnd ⊢
        refine ⟨fun hmem => ?_, hnd₁ hnd.2 hnda (fun ℓ h => hdisj ℓ (by simp [h]))⟩
        rcases hmem₁ id hmem with h | h
        · exact hnd.1 h
        · exact hdisj id (by simp) (by rw [hp₁]; exact List.mem_append_left _ h)
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem spawnAux_spec [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)] :
    (∀ (t : RawSafraTree Q n) (avail : List (Fin (2 * n))),
      ∃ pref, avail = pref ++ (spawnAux F t avail).2 ∧
        pref.length ≤ t.nodeCount ∧
        (spawnAux F t avail).1.rootId = t.rootId ∧
        (spawnAux F t avail).1.rootStates = t.rootStates ∧
        (∀ ℓ ∈ (spawnAux F t avail).1.ids, ℓ ∈ t.ids ∨ ℓ ∈ pref) ∧
        (t.ids.Nodup → avail.Nodup → (∀ ℓ ∈ t.ids, ℓ ∉ avail) →
          (spawnAux F t avail).1.ids.Nodup)) ∧
    (∀ (cs : List (RawSafraTree Q n)) (avail : List (Fin (2 * n))),
      ∃ pref, avail = pref ++ (spawnList F cs avail).2 ∧
        pref.length ≤ (cs.map nodeCount).sum ∧
        (∀ ℓ ∈ idsList (spawnList F cs avail).1, ℓ ∈ idsList cs ∨ ℓ ∈ pref) ∧
        ((idsList cs).Nodup → avail.Nodup → (∀ ℓ ∈ idsList cs, ℓ ∉ avail) →
          (idsList (spawnList F cs avail).1).Nodup)) :=
  ⟨spawnAux_spec_tree F, fun cs avail =>
    spawnAux_spec_list_of F cs (fun c _ => spawnAux_spec_tree F c) avail⟩

theorem applyStep_ids [Fintype Q] [DecidableEq Q] {α : Type v}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (t : RawSafraTree Q n) :
    (applyStep A a X' t).ids = t.ids := by
  match t with
  | .node id S g cs =>
    have hlist : ∀ l : List (RawSafraTree Q n),
        (∀ c ∈ l, (applyStep A a X' c).ids = c.ids) →
        idsList (applyStepList A a X' l) = idsList l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c cs ih =>
        simp [applyStepList, hl c List.mem_cons_self,
          ih fun d hd => hl d (List.mem_cons_of_mem _ hd)]
    simp [applyStep, hlist cs fun c hc => applyStep_ids A a X' c]
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem dedupAux_spec [DecidableEq Q] (t : RawSafraTree Q n) (allowed : Finset Q) :
    (dedupAux t allowed).ids = t.ids ∧
    (dedupAux t allowed).rootId = t.rootId ∧
    (dedupAux t allowed).rootStates = t.rootStates ∩ allowed ∧
    (dedupAux t allowed).IsMonotone ∧
    (dedupAux t allowed).SiblingsDisjoint := by
  match t with
  | .node id S g cs =>
    have hlist : ∀ (l : List (RawSafraTree Q n)) (parentS seen : Finset Q),
        (∀ c ∈ l, ∀ al, (dedupAux c al).ids = c.ids ∧
          (dedupAux c al).rootId = c.rootId ∧
          (dedupAux c al).rootStates = c.rootStates ∩ al ∧
          (dedupAux c al).IsMonotone ∧ (dedupAux c al).SiblingsDisjoint) →
        idsList (dedupList l parentS seen) = idsList l ∧
        (∀ c' ∈ dedupList l parentS seen,
          c'.rootStates ⊆ parentS \ seen ∧ c'.IsMonotone ∧ c'.SiblingsDisjoint) ∧
        (dedupList l parentS seen).Pairwise
          (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) := by
      intro l
      induction l with
      | nil =>
        intro _ _ _; exact ⟨rfl, fun _ h => (by cases h), List.Pairwise.nil⟩
      | cons c cs ih =>
        intro parentS seen hl
        obtain ⟨hids, _, hrs, hmono, hdisj⟩ := hl c List.mem_cons_self (parentS \ seen)
        obtain ⟨hids_cs, hmem_cs, hpw_cs⟩ :=
          ih parentS (seen ∪ c.rootStates) (fun d hd => hl d (List.mem_cons_of_mem _ hd))
        refine ⟨by simp [dedupList, hids, hids_cs], fun c' hc' => ?_, ?_⟩
        · simp only [dedupList, List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · exact ⟨by rw [hrs]; exact Finset.inter_subset_right, hmono, hdisj⟩
          · obtain ⟨hsub, hm, hd⟩ := hmem_cs c' hc'
            exact ⟨hsub.trans (Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left),
              hm, hd⟩
        · simp only [dedupList, List.pairwise_cons]
          refine ⟨fun d hd => ?_, hpw_cs⟩
          have hdsub := (hmem_cs d hd).1
          rw [hrs, Finset.disjoint_left]
          intro q hq hqd
          have hq1 : q ∈ c.rootStates := (Finset.mem_inter.1 hq).1
          have hq2 := Finset.mem_sdiff.1 (hdsub hqd)
          exact hq2.2 (Finset.mem_union_right _ hq1)
    obtain ⟨hids, hmem, hpw⟩ := hlist cs (S ∩ allowed) ∅ fun c hc al => dedupAux_spec c al
    refine ⟨by simp [dedupAux, hids], rfl, rfl, ?_, ?_⟩
    · rw [dedupAux, isMonotone_node_iff]
      intro c' hc'
      obtain ⟨hsub, hm, _⟩ := hmem c' hc'
      exact ⟨by simpa using hsub, hm⟩
    · rw [dedupAux, siblingsDisjoint_node_iff]
      exact ⟨hpw, fun c' hc' => (hmem c' hc').2.2⟩
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem pruneEmpty_spec [DecidableEq Q] (t : RawSafraTree Q n) :
    (pruneEmpty t).rootId = t.rootId ∧
    (pruneEmpty t).rootStates = t.rootStates ∧
    (pruneEmpty t).ids.Sublist t.ids ∧
    (∀ c ∈ (pruneEmpty t).rootChildren, c.AllNonempty) ∧
    (t.IsMonotone → (pruneEmpty t).IsMonotone) ∧
    (t.SiblingsDisjoint → (pruneEmpty t).SiblingsDisjoint) := by
  match t with
  | .node id S g cs =>
    have hlist : ∀ l : List (RawSafraTree Q n),
        (∀ c ∈ l, (pruneEmpty c).rootId = c.rootId ∧
          (pruneEmpty c).rootStates = c.rootStates ∧
          (pruneEmpty c).ids.Sublist c.ids ∧
          (∀ d ∈ (pruneEmpty c).rootChildren, d.AllNonempty) ∧
          (c.IsMonotone → (pruneEmpty c).IsMonotone) ∧
          (c.SiblingsDisjoint → (pruneEmpty c).SiblingsDisjoint)) →
        (idsList (pruneList l)).Sublist (idsList l) ∧
        (∀ c' ∈ pruneList l, c'.AllNonempty) ∧
        (∀ c' ∈ pruneList l, ∃ c ∈ l, c' = pruneEmpty c ∧ c'.rootStates = c.rootStates) ∧
        ((∀ c ∈ l, c.rootStates ⊆ S ∧ c.IsMonotone) →
          ∀ c' ∈ pruneList l, c'.rootStates ⊆ S ∧ c'.IsMonotone) ∧
        (l.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) →
          (∀ c ∈ l, c.SiblingsDisjoint) →
          (pruneList l).Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) ∧
            ∀ c' ∈ pruneList l, c'.SiblingsDisjoint) := by
      intro l hl
      induction l with
      | nil =>
        exact ⟨List.Sublist.slnil, fun _ h => (by cases h), fun _ h => (by cases h),
          fun _ _ h => (by cases h), fun _ _ => ⟨List.Pairwise.nil, fun _ h => (by cases h)⟩⟩
      | cons c cs ih =>
        obtain ⟨_, hrs, hsub, hch_ne, hm, hd⟩ := hl c List.mem_cons_self
        obtain ⟨hsub_cs, hne_cs, hex_cs, hm_cs, hd_cs⟩ :=
          ih fun d hd' => hl d (List.mem_cons_of_mem _ hd')
        simp only [pruneList]
        split_ifs with hne
        · refine ⟨List.Sublist.append hsub hsub_cs, fun c' hc' => ?_, fun c' hc' => ?_,
            fun hall c' hc' => ?_, fun hpw hds => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · cases hp : pruneEmpty c with
              | node pid pS pg pcs =>
                rw [allNonempty_node_iff]
                have hpS : pS = c.rootStates := by
                  have := hrs; rw [hp, rootStates_node] at this; exact this
                exact ⟨hpS ▸ hne, fun d hd' => hch_ne d (by rw [hp, rootChildren_node]; exact hd')⟩
            · exact hne_cs c' hc'
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact ⟨c, List.mem_cons_self, rfl, hrs⟩
            · obtain ⟨d, hd', rfl, hdr⟩ := hex_cs c' hc'
              exact ⟨d, List.mem_cons_of_mem _ hd', rfl, hdr⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · obtain ⟨hsubc, hmc⟩ := hall c List.mem_cons_self
              exact ⟨hrs ▸ hsubc, hm hmc⟩
            · exact hm_cs (fun d hd' => hall d (List.mem_cons_of_mem _ hd')) c' hc'
          · rw [List.pairwise_cons] at hpw ⊢
            obtain ⟨hpw', hds'⟩ := hd_cs hpw.2 (fun d hd' => hds d (List.mem_cons_of_mem _ hd'))
            refine ⟨⟨fun d' hd' => ?_, hpw'⟩, fun c' hc' => ?_⟩
            · obtain ⟨d, hdl, rfl, hdr⟩ := hex_cs d' hd'
              rw [hrs, hdr]; exact hpw.1 d hdl
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · exact hd (hds c List.mem_cons_self)
              · exact hds' c' hc'
        · refine ⟨hsub_cs.trans (List.sublist_append_right c.ids (idsList cs)), hne_cs,
            fun c' hc' => ?_, fun hall => hm_cs (fun d hd' => hall d (List.mem_cons_of_mem _ hd')),
            fun hpw hds => hd_cs (List.pairwise_cons.1 hpw).2
              (fun d hd' => hds d (List.mem_cons_of_mem _ hd'))⟩
          obtain ⟨d, hdl, rfl, hdr⟩ := hex_cs c' hc'
          exact ⟨d, List.mem_cons_of_mem _ hdl, rfl, hdr⟩
    obtain ⟨hsub, hne, _, hm, hd⟩ := hlist cs fun c hc => pruneEmpty_spec c
    refine ⟨rfl, rfl, by simpa [pruneEmpty] using hsub.cons_cons id, hne, fun hmono => ?_,
      fun hdisj => ?_⟩
    · rw [pruneEmpty, isMonotone_node_iff]
      exact hm (isMonotone_node_iff.1 hmono)
    · rw [pruneEmpty, siblingsDisjoint_node_iff]
      obtain ⟨hpw, hds⟩ := siblingsDisjoint_node_iff.1 hdisj
      exact hd hpw hds
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem markGreen_spec [DecidableEq Q] (t : RawSafraTree Q n) :
    (markGreen t).rootId = t.rootId ∧
    (markGreen t).rootStates = t.rootStates ∧
    (markGreen t).ids.Sublist t.ids ∧
    (t.IsMonotone → t.SiblingsDisjoint → t.AllNonempty → (markGreen t).SubtreeValid) := by
  match t with
  | .node id S g cs =>
    have hlist : ∀ l : List (RawSafraTree Q n),
        (∀ c ∈ l, (markGreen c).rootId = c.rootId ∧
          (markGreen c).rootStates = c.rootStates ∧
          (markGreen c).ids.Sublist c.ids ∧
          (c.IsMonotone → c.SiblingsDisjoint → c.AllNonempty → (markGreen c).SubtreeValid)) →
        (idsList (markGreenList l)).Sublist (idsList l) ∧
        unionStates (markGreenList l) = unionStates l ∧
        (l.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) →
          (markGreenList l).Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates)) ∧
        ((∀ c ∈ l, c.IsMonotone) → (∀ c ∈ l, c.SiblingsDisjoint) → (∀ c ∈ l, c.AllNonempty) →
          ∀ c' ∈ markGreenList l, c'.SubtreeValid) := by
      intro l hl
      induction l with
      | nil =>
        exact ⟨List.Sublist.slnil, rfl, fun _ => List.Pairwise.nil, fun _ _ _ _ h => by cases h⟩
      | cons c cs ih =>
        obtain ⟨_, hrs, hsub, hv⟩ := hl c List.mem_cons_self
        obtain ⟨hsub_cs, hu_cs, hpw_cs, hv_cs⟩ :=
          ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
        have hmem_ex : ∀ c' ∈ markGreenList cs, ∃ d ∈ cs, c' = markGreen d ∧
            c'.rootStates = d.rootStates := by
          have aux : ∀ m : List (RawSafraTree Q n),
              (∀ d ∈ m, (markGreen d).rootStates = d.rootStates) →
              ∀ c' ∈ markGreenList m, ∃ d ∈ m, c' = markGreen d ∧
                c'.rootStates = d.rootStates := by
            intro m hm c' hc'
            induction m with
            | nil => cases hc'
            | cons x xs ihx =>
              rcases List.mem_cons.1 hc' with rfl | hc'
              · exact ⟨x, List.mem_cons_self, rfl, hm x List.mem_cons_self⟩
              · obtain ⟨d, hd, rfl, hdr⟩ := ihx (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hc'
                exact ⟨d, List.mem_cons_of_mem _ hd, rfl, hdr⟩
          exact aux cs fun d hd => (hl d (List.mem_cons_of_mem _ hd)).2.1
        refine ⟨List.Sublist.append hsub hsub_cs, by simp [markGreenList, hrs, hu_cs],
          fun hpw => ?_, fun hm hd hne c' hc' => ?_⟩
        · simp only [markGreenList]
          rw [List.pairwise_cons] at hpw ⊢
          refine ⟨fun d' hd' => ?_, hpw_cs hpw.2⟩
          obtain ⟨d, hdl, _, hdr⟩ := hmem_ex d' hd'
          rw [hrs, hdr]; exact hpw.1 d hdl
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact hv (hm c List.mem_cons_self) (hd c List.mem_cons_self) (hne c List.mem_cons_self)
          · exact hv_cs (fun d hd' => hm d (List.mem_cons_of_mem _ hd'))
              (fun d hd' => hd d (List.mem_cons_of_mem _ hd'))
              (fun d hd' => hne d (List.mem_cons_of_mem _ hd')) c' hc'
    obtain ⟨hsub, hu, hpw, hv⟩ := hlist cs fun c hc => markGreen_spec c
    simp only [markGreen]
    split_ifs with hcond
    · refine ⟨rfl, rfl, by simp, fun _ _ _ => ?_⟩
      rw [subtreeValid_node_iff]
      exact ⟨hcond.1, Finset.empty_ssubset.2 hcond.1, List.Pairwise.nil, fun _ h => (by cases h)⟩
    · refine ⟨rfl, rfl, by simpa using hsub.cons_cons id, fun hm hd hne => ?_⟩
      rw [subtreeValid_node_iff]
      obtain ⟨hSne, hch_ne⟩ := allNonempty_node_iff.1 hne
      have hsub_u : unionStates cs ⊆ S := by
        intro q hq
        obtain ⟨c, hc, hqc⟩ := mem_unionStates.1 hq
        exact (isMonotone_node_iff.1 hm c hc).1 hqc
      have hne_u : unionStates cs ≠ S := fun hEq => hcond ⟨hSne, hEq⟩
      obtain ⟨hpw0, hds0⟩ := siblingsDisjoint_node_iff.1 hd
      exact ⟨hSne, by rw [hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨hsub_u, hne_u⟩, hpw hpw0,
        hv (fun c hc => (isMonotone_node_iff.1 hm c hc).2) hds0 hch_ne⟩
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem markGreen_isValid [DecidableEq Q] {t : RawSafraTree Q n}
    (hnd : t.ids.Nodup) (hm : t.IsMonotone) (hd : t.SiblingsDisjoint)
    (hch_ne : ∀ c ∈ t.rootChildren, c.AllNonempty) : (markGreen t).IsValid := by
  cases t with
  | node id S g cs =>
    by_cases hSne : S.Nonempty
    · have hall : (node id S g cs).AllNonempty := allNonempty_node_iff.2 ⟨hSne, hch_ne⟩
      have hsubv := (markGreen_spec (node id S g cs)).2.2.2 hm hd hall
      have hsub_ids := (markGreen_spec (node id S g cs)).2.2.1
      have hnd' : (markGreen (node id S g cs)).ids.Nodup := hnd.sublist hsub_ids
      cases hmg : markGreen (node id S g cs) with
      | node mid mS mg mcs =>
        rw [hmg] at hsubv hnd'
        obtain ⟨hmne, hssub, hpw, hch⟩ := subtreeValid_node_iff.1 hsubv
        exact isValid_node_iff.2 ⟨hnd', fun _ => hssub, fun hemp => absurd hemp hmne.ne_empty,
          hpw, hch⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c cs =>
          cases hc : c with
          | node _ cS _ ccs =>
            have h1 := (allNonempty_node_iff.1 (hc ▸ hch_ne c List.mem_cons_self)).1
            have h2 := (isMonotone_node_iff.1 hm c List.mem_cons_self).1
            rw [hc, rootStates_node] at h2
            obtain ⟨q, hq⟩ := h1
            exact absurd (h2 hq) (Finset.notMem_empty q)
      subst hcs
      simp [markGreen, markGreenList, isValid_node_iff]

/-- Every Safra step preserves `IsValid` and sets the root label to `X'` when
`X' ⊆ stepFinset A t.rootStates a` (`main.tex:1830–1856, 1897–1903`). -/
theorem rawSafraStep_isValid [Fintype Q] [DecidableEq Q] {α : Type v}
    (A : FinAutomaton Q α) {t : RawSafraTree Q n} (hv : t.IsValid) (a : α)
    {X' : Finset Q} (hX' : X' ⊆ stepFinset A.toPointedNA t.rootStates a) :
    (rawSafraStep A t a X').IsValid ∧
    (rawSafraStep A t a X').rootId = t.rootId ∧
    (rawSafraStep A t a X').rootStates = X' := by
  classical
  unfold rawSafraStep
  dsimp only
  let t₁ := (spawnAux A.accept t (freshLabels t)).1
  let t₂ := applyStep A a X' t₁
  let t₃ := dedupAux t₂ X'
  let t₄ := pruneEmpty t₃
  let t₅ := markGreen t₄
  obtain ⟨hfl_nd, hfl_disj, _⟩ := freshLabels_spec t
  obtain ⟨_, _, _, ht1_id, ht1_st, _, ht1_nd⟩ := spawnAux_spec A.accept |>.1 t (freshLabels t)
  have hnd₁ : t₁.ids.Nodup := ht1_nd hv.nodup hfl_nd (fun ℓ hℓ hmem => hfl_disj ℓ hmem hℓ)
  have hnd₂ : t₂.ids.Nodup := by rw [applyStep_ids]; exact hnd₁
  obtain ⟨ht3_ids, ht3_id, ht3_st, ht3_mono, ht3_disj⟩ := dedupAux_spec t₂ X'
  have hnd₃ : t₃.ids.Nodup := by rw [ht3_ids]; exact hnd₂
  obtain ⟨ht4_id, ht4_st, ht4_sub, ht4_ne, ht4_mono, ht4_disj⟩ := pruneEmpty_spec t₃
  have hnd₄ : t₄.ids.Nodup := hnd₃.sublist ht4_sub
  have hv₅ : t₅.IsValid := markGreen_isValid hnd₄ (ht4_mono ht3_mono) (ht4_disj ht3_disj) ht4_ne
  obtain ⟨ht5_id, ht5_st, _, _⟩ := markGreen_spec t₄
  have ht2_id : t₂.rootId = t.rootId := by
    cases h1 : t₁ with | node id S g cs =>
    have h := ht1_id; change t₁.rootId = t.rootId at h; rw [h1, rootId_node] at h
    simpa [t₂, h1, applyStep] using h
  have ht2_st : t₂.rootStates = X' := by
    cases h1 : t₁ with | node id S g cs =>
    have hS : S = t.rootStates := by
      have h := ht1_st; change t₁.rootStates = t.rootStates at h; rw [h1, rootStates_node] at h
      exact h
    simp [t₂, h1, applyStep, hS, Finset.inter_eq_right.2 hX']
  refine ⟨hv₅, by rw [ht5_id, ht4_id, ht3_id, ht2_id], ?_⟩
  rw [ht5_st, ht4_st, ht3_st, ht2_st, Finset.inter_self]

theorem spawnAux_node [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)]
    (id : Fin (2 * n)) (S : Finset Q) (g : Bool) (cs : List (RawSafraTree Q n))
    (avail : List (Fin (2 * n))) :
    spawnAux F (.node id S g cs) avail =
      let (cs', avail') := spawnList F cs avail
      let SF := S.filter (· ∈ F)
      if SF.Nonempty then
        match avail' with
        | newId :: rest => (.node id S g (cs' ++ [.node newId SF false []]), rest)
        | [] => (.node id S g cs', [])
      else (.node id S g cs', avail') := by rfl

theorem spawnList_nil [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)]
    (avail : List (Fin (2 * n))) : spawnList F ([] : List (RawSafraTree Q n)) avail =
      ([], avail) := by
  rfl

theorem spawnList_cons [DecidableEq Q] (F : Set Q) [DecidablePred (· ∈ F)]
    (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n)) (avail : List (Fin (2 * n))) :
    spawnList F (c :: cs) avail =
      let (c', avail₁) := spawnAux F c avail
      let (cs', avail₂) := spawnList F cs avail₁
      (c' :: cs', avail₂) := by rfl

theorem applyStep_node [Fintype Q] [DecidableEq Q] {α : Type v} (A : FinAutomaton Q α) (a : α)
    (X' : Finset Q) (id : Fin (2 * n)) (S : Finset Q) (g : Bool) (cs : List (RawSafraTree Q n)) :
    applyStep A a X' (.node id S g cs) =
      .node id (stepFinset A.toPointedNA S a ∩ X') g (applyStepList A a X' cs) := by rfl

theorem applyStepList_nil [Fintype Q] [DecidableEq Q] {α : Type v} (A : FinAutomaton Q α) (a : α)
    (X' : Finset Q) : applyStepList A a X' ([] : List (RawSafraTree Q n)) = [] := by rfl

theorem applyStepList_cons [Fintype Q] [DecidableEq Q] {α : Type v} (A : FinAutomaton Q α) (a : α)
    (X' : Finset Q) (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n)) :
    applyStepList A a X' (c :: cs) = applyStep A a X' c :: applyStepList A a X' cs := by rfl

theorem dedupAux_node [DecidableEq Q] (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) (allowed : Finset Q) :
    dedupAux (.node id S g cs) allowed =
      .node id (S ∩ allowed) g (dedupList cs (S ∩ allowed) ∅) := by rfl

theorem dedupList_nil [DecidableEq Q] (P seen : Finset Q) :
    dedupList ([] : List (RawSafraTree Q n)) P seen = [] := by rfl

theorem dedupList_cons [DecidableEq Q] (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n))
    (P seen : Finset Q) :
    dedupList (c :: cs) P seen =
      dedupAux c (P \ seen) :: dedupList cs P (seen ∪ c.rootStates) := by rfl

theorem pruneEmpty_node [DecidableEq Q] (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) :
    pruneEmpty (.node id S g cs) = .node id S g (pruneList cs) := by rfl

theorem pruneList_nil [DecidableEq Q] :
    pruneList ([] : List (RawSafraTree Q n)) = [] := by rfl

theorem pruneList_cons [DecidableEq Q] (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n)) :
    pruneList (c :: cs) =
      if c.rootStates.Nonempty then pruneEmpty c :: pruneList cs else pruneList cs := by rfl

theorem markGreen_node [DecidableEq Q] (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) :
    markGreen (.node id S g cs) =
      if S.Nonempty ∧ unionStates cs = S then .node id S true []
      else .node id S false (markGreenList cs) := by rfl

theorem markGreenList_nil [DecidableEq Q] :
    markGreenList ([] : List (RawSafraTree Q n)) = [] := by rfl

theorem markGreenList_cons [DecidableEq Q] (c : RawSafraTree Q n) (cs : List (RawSafraTree Q n)) :
    markGreenList (c :: cs) = markGreen c :: markGreenList cs := by rfl

theorem rawSafraStep_eq [Fintype Q] [DecidableEq Q] {α : Type v}
    (A : FinAutomaton Q α) [inst : DecidablePred (· ∈ A.accept)]
    (t : RawSafraTree Q n) (a : α) (X' : Finset Q) :
    rawSafraStep A t a X' =
      markGreen (pruneEmpty (dedupAux
        (applyStep A a X' (spawnAux A.accept t (freshLabels t)).1) X')) := by
  have h : inst = Classical.decPred (· ∈ A.accept) := Subsingleton.elim _ _
  subst h; rfl

end RawSafraTree

/-! ### Part 4: Safra DRA and Formalization Note 4 Witness (`main.tex:1828–1874`) -/

/-- A valid Safra tree state `(T, σ, χ, λ)` for state space `Q` with label bound `n = |Q|`
(`arXiv:1811.00483`, Section 8.1, `main.tex:1805–1827`). -/
@[ext]
structure SafraTree (Q : Type u) [DecidableEq Q] (n : ℕ) : Type u where
  /-- Underlying ordered rose tree. -/
  raw : RawSafraTree Q n
  /-- Validity invariants (1)–(3) and distinct labels in `Fin (2 * n)`. -/
  valid : raw.IsValid

/-- The set of valid Safra trees over a finite state space `Q` is finite (`main.tex:1801`). -/
theorem finite_safraTree {Q : Type u} [Fintype Q] [DecidableEq Q] (hn : 1 ≤ Fintype.card Q) :
    Finite (SafraTree Q (Fintype.card Q)) := by
  refine Finite.of_injective (fun t : SafraTree Q (Fintype.card Q) => RawSafraTree.toTable t.raw) ?_
  intro t₁ t₂ hEq
  apply SafraTree.ext
  exact RawSafraTree.eq_of_toTable_eq t₁.valid.nodup t₂.valid.nodup
    (t₁.valid.nodeCount_le_card hn) (t₂.valid.nodeCount_le_card hn) hEq

/-- Initial Safra tree `q₀'` (`main.tex:1828`): single White root labelled `0` with `{A.start}`. -/
def safraInit {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) : SafraTree Q (Fintype.card Q) where
  raw := .node ⟨0, by have := Fintype.card_pos_iff.2 ⟨A.start⟩; omega⟩ {A.start} false []
  valid := RawSafraTree.isValid_node_iff.2
    ⟨by simp, fun _ => by simp, fun h => absurd h (Finset.singleton_ne_empty _),
      List.Pairwise.nil, fun _ h => by cases h⟩

/-- Single Safra transition with restricted root subset `X' ⊆ Δ(σ(v_r), a)` (`main.tex:1830–1856,
1897–1903`). -/
noncomputable def safraStepRestricted {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) (T : SafraTree Q (Fintype.card Q)) (a : α)
    (X' : Finset Q) (hX' : X' ⊆ stepFinset A.toPointedNA T.raw.rootStates a) :
    SafraTree Q (Fintype.card Q) where
  raw := RawSafraTree.rawSafraStep A T.raw a X'
  valid := (RawSafraTree.rawSafraStep_isValid A T.valid a hX').1

/-- Deterministic Safra transition `Δ'(T, a)` taking `X' = Δ(σ(v_r), a)` (`main.tex:1839`). -/
noncomputable def safraStep {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) (T : SafraTree Q (Fintype.card Q)) (a : α) :
    SafraTree Q (Fintype.card Q) :=
  safraStepRestricted A T a (stepFinset A.toPointedNA T.raw.rootStates a) subset_rfl

/-- Rabin acceptance pairs `{(Gᵢ, Bᵢ) | i ∈ Fin (2 * n)}` on Safra trees (`main.tex:1860–1866`):
- `Gᵢ`: label `i` is present and coloured Green;
- `Bᵢ`: label `i` does not appear in the tree. -/
def safraRabinPairs (Q : Type u) [DecidableEq Q] (n : ℕ) :
    List (Set (SafraTree Q n) × Set (SafraTree Q n)) :=
  (List.finRange (2 * n)).map fun ℓ =>
    ({T | ∃ s, T.raw.findNode ℓ = some s ∧ s.rootGreen = true},
     {T | ℓ ∉ T.raw.ids})

/-- Rabin acceptance condition for Safra trees (`main.tex:1860–1867`). -/
def safraRabinCond (Q : Type u) [DecidableEq Q] (n : ℕ) : OmegaCond (SafraTree Q n) :=
  rabinCond (safraRabinPairs Q n)

theorem safraRabinCond_iff {Q : Type u} [DecidableEq Q] {n : ℕ}
    {ρ : ωSequence (SafraTree Q n)} :
    safraRabinCond Q n ρ ↔
      ∃ ℓ : Fin (2 * n),
        (∃ᶠ i in atTop, ∃ s, (ρ i).raw.findNode ℓ = some s ∧ s.rootGreen = true) ∧
        (∀ᶠ i in atTop, ℓ ∈ (ρ i).raw.ids) := by
  simp only [safraRabinCond, rabinCond_iff, safraRabinPairs, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, Set.mem_ofPred_eq, not_not]

/-- The deterministic Safra Rabin automaton $\mathcal{D}$ for an NBA `A` (`main.tex:1801–1867`). -/
noncomputable def safraDRA {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) : PointedNA (SafraTree Q (Fintype.card Q)) α where
  start := safraInit A
  step T a := {safraStep A T a}

theorem safraInit_rootStates {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) : (safraInit A).raw.rootStates = {A.start} := by rfl

theorem safraStepRestricted_raw {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) (T : SafraTree Q (Fintype.card Q)) (a : α)
    (X' : Finset Q) (hX' : X' ⊆ stepFinset A.toPointedNA T.raw.rootStates a) :
    (safraStepRestricted A T a X' hX').raw = RawSafraTree.rawSafraStep A T.raw a X' := by rfl

theorem safraStep_eq {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) (T : SafraTree Q (Fintype.card Q)) (a : α) :
    safraStep A T a =
      safraStepRestricted A T a (stepFinset A.toPointedNA T.raw.rootStates a) subset_rfl := by rfl

theorem safraDRA_start {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) : (safraDRA A).start = safraInit A := by rfl

theorem safraDRA_mem_step_iff {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) (T T' : SafraTree Q (Fintype.card Q)) (a : α) :
    T' ∈ (safraDRA A).step T a ↔ T' = safraStep A T a := by rfl

theorem safraDRA_isTotalDeterministic {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) : (safraDRA A).IsTotalDeterministic := by
  rw [PointedNA.isTotalDeterministic_iff, PointedNA.isDeterministic_iff, PointedNA.isComplete_iff]
  exact ⟨fun T a t₁ h₁ t₂ h₂ => by
    rw [show t₁ = safraStep A T a from h₁, show t₂ = safraStep A T a from h₂],
    fun T a => ⟨safraStep A T a, rfl⟩⟩

/-- **Formalization Note 4 witness (`arXiv:1811.00483`, Section 8.1, `main.tex:1853`)**:
on the 1-state empty-transition NBA `A` (`F = ∅`, `L(A) = ∅`), the literal unguarded step (vi)
from `main.tex:1853` (checking `⋃_{c ∈ cl(v)} σ₁'(c) = σ₁'(v)` without requiring
`σ₁'(v) ≠ ∅`) marks the empty root Green at every step `t ≥ 1` and thus satisfies the Safra Rabin
condition on every infinite word `w`. -/
theorem unguardedSafra_false_accepts_empty_nba :
    let A : FinAutomaton Unit Unit := ⟨⟨(), fun _ _ => ∅⟩, ∅⟩
    (∀ w : ωSequence Unit, w ∉ A.toPointedNA.omegaLanguage (buchiCond A.accept)) ∧
    ∀ w : ωSequence Unit,
      let ρ : ωSequence (RawSafraTree Unit (Fintype.card Unit)) :=
        ⟨Nat.rec (safraInit A).raw fun i t => RawSafraTree.rawSafraStepUnguarded A t (w i)⟩
      ∃ ℓ : Fin (2 * Fintype.card Unit),
        (∃ᶠ i in atTop, ∃ s, (ρ i).findNode ℓ = some s ∧ s.rootGreen = true) ∧
        (∀ᶠ i in atTop, ℓ ∈ (ρ i).ids) := by
  intro A
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · obtain ⟨ρ, hρ, _⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
    exact (PointedNA.isRunInf_iff.1 hρ).2 0
  · let ℓ0 : Fin (2 * Fintype.card Unit) := ⟨0, by decide⟩
    let ρfn : ℕ → RawSafraTree Unit (Fintype.card Unit) :=
      Nat.rec (safraInit A).raw fun i t => RawSafraTree.rawSafraStepUnguarded A t (w i)
    have hstep_empty : ∀ (S : Finset Unit) (a : Unit), stepFinset A.toPointedNA S a = ∅ :=
      fun S a => by ext x; simp [mem_stepFinset_iff, A]
    have hge1 : ∀ k ≥ 1, ρfn k = .node ℓ0 ∅ true [] := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        induction k with
        | zero =>
          change RawSafraTree.rawSafraStepUnguarded A (safraInit A).raw (w 0) = _
          unfold RawSafraTree.rawSafraStepUnguarded
          simp only [safraInit, RawSafraTree.rootStates_node, hstep_empty, RawSafraTree.spawnAux]
          split_ifs with hc
          · exfalso; obtain ⟨x, hx⟩ := hc; simp only [Finset.mem_filter] at hx; exact hx.2
          · simp only [RawSafraTree.applyStep, RawSafraTree.dedupAux, RawSafraTree.pruneEmpty,
              RawSafraTree.markGreenUnguarded, Finset.inter_empty]
            rfl
        | succ k ih =>
          change RawSafraTree.rawSafraStepUnguarded A (ρfn (k + 1)) (w (k + 1)) = _
          rw [ih (by omega)]
          unfold RawSafraTree.rawSafraStepUnguarded
          simp only [RawSafraTree.rootStates_node, hstep_empty, RawSafraTree.spawnAux]
          split_ifs with hc
          · exfalso; obtain ⟨x, hx⟩ := hc; simp only [Finset.mem_filter] at hx; exact hx.2
          · simp only [RawSafraTree.applyStep, RawSafraTree.dedupAux, RawSafraTree.pruneEmpty,
              RawSafraTree.markGreenUnguarded, Finset.inter_empty]
            rfl
    refine ⟨ℓ0, ?_, ?_⟩
    · rw [Filter.frequently_atTop]
      intro a
      refine ⟨a + 1, by omega, .node ℓ0 ∅ true [], ?_, rfl⟩
      change (ρfn (a + 1)).findNode ℓ0 = _
      rw [hge1 (a + 1) (by omega), RawSafraTree.findNode_node]
      simp only [↓reduceIte]
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => ?_⟩
      change ℓ0 ∈ (ρfn k).ids
      rw [hge1 k hk, RawSafraTree.ids_node]
      exact List.mem_cons_self

end Papers.arxiv_1811_00483
