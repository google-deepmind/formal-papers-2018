module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenge Guo, Gavin Lynch, Joseph P. Romano,
   "A New Approach for Large Scale Multiple Testing with Application to FDR Control for
   Graphically Structured Hypotheses", arXiv:1812.00258 (v1), https://arxiv.org/abs/1812.00258.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed Acyclic Graph Ancestors, Flow Weights, and Leaf Weights

This module formalizes the directed acyclic graph (DAG) structures, ancestor/descendant sets,
layer decomposition, flow weights `s_{i,j}`, leaf weights `\ell_i`, flow conservation laws, and
nine-hypothesis benchmark DAG from Section 4 and Section 9.4 of Wenge Guo, Gavin Lynch, and
Joseph P. Romano, *"A New Approach for Large Scale Multiple Testing with Application to FDR
Control for Graphically Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **Parents, children, ancestors, descendants, leaves, roots, and layers**:
   `dagParents`, `dagParentsIter`, `dagChildren`, `dagAncestors`, `dagDescendants`, `dagLeaves`,
   `dagLeafCount`, `dagRoots`, `dagCumLayer`, `dagLayer`
   (`\mathcal{T}_i`, `\mathcal{T}_i^{(k)}`, `\mathcal{D}_i`, `\mathcal{M}_i`, `\mathcal{F}_t`).
2. **DAG flow weights `s_{i,j}` (`\label{EQN_S_DAG}`) and leaf weights `\ell_i`
   (`\label{equation:elli}`)**:
   `dagFlowWeight` defined by well-founded recursion along `Relation.TransGen D.Adj` on finite
   acyclic digraphs (`Digraph.IsAcyclic`), and
   `dagNodeWeight D i = ∑ j ∈ dagLeaves D, dagFlowWeight D i j`, with nonnegativity, sink
   normalization (`\ell_i = 1`), and strict positivity (`0 < \ell_i`).
3. **Flow conservation laws (`\label{LEM2}`, Lemma 4.1)**:
   - `(i)` `sum_roots_dagFlowWeight_eq_one`: `∑ k ∈ dagRoots D, s_{k, j} = 1` for every `j`.
   - `(ii)` `dagFlowWeight_eq_sum_children`:
     `s_{i, j} = ∑ k ∈ dagChildren D i, s_{k, j} / #(dagParents D k)` for every `i ≠ j`,
     together with the non-sink leaf-weight identity `sum_children_dagNodeWeight_div_eq`.
4. **Nine-hypothesis DAG benchmark (`\label{IMG_DAG_EXAMPLE}`, Figure 1)**:
   `fig1Digraph` on `Fin 9`, verifying acyclicity, `\mathcal{T}_4`, `\mathcal{D}_6`,
   `\mathcal{M}_4`, `\mathcal{F}_1..3`, `\ell = 4`, `s_{1,6..9}`, and
   `(\ell_1, ..., \ell_9) = (2, 2, 3/2, 1, 3/2, 1, 1, 1, 1)`.

## Main declarations

- `Papers.arxiv_1812_00258.dagParents`, `Papers.arxiv_1812_00258.dagParentsIter`,
  `Papers.arxiv_1812_00258.dagChildren`, `Papers.arxiv_1812_00258.dagAncestors`,
  `Papers.arxiv_1812_00258.dagDescendants`, `Papers.arxiv_1812_00258.dagLeaves`,
  `Papers.arxiv_1812_00258.dagLeafCount`, `Papers.arxiv_1812_00258.dagRoots`,
  `Papers.arxiv_1812_00258.dagCumLayer`, `Papers.arxiv_1812_00258.dagLayer`
- `Papers.arxiv_1812_00258.mem_dagAncestors_iff_exists_mem_dagParentsIter`,
  `Papers.arxiv_1812_00258.dagLayer_disjoint`,
  `Papers.arxiv_1812_00258.exists_mem_dagLayer_of_isAcyclic`
- `Papers.arxiv_1812_00258.dagFlowWeight`, `Papers.arxiv_1812_00258.dagNodeWeight`,
  `Papers.arxiv_1812_00258.sum_roots_dagFlowWeight_eq_one`,
  `Papers.arxiv_1812_00258.dagFlowWeight_eq_sum_children`,
  `Papers.arxiv_1812_00258.sum_children_dagNodeWeight_div_eq`,
  `Papers.arxiv_1812_00258.dagFlowWeight_of_card_parents_le_one`,
  `Papers.arxiv_1812_00258.dagNodeWeight_of_card_parents_le_one`
- `Papers.arxiv_1812_00258.fig1Digraph`, `Papers.arxiv_1812_00258.fig1_descendants_three`,
  `Papers.arxiv_1812_00258.fig1_layers`, `Papers.arxiv_1812_00258.fig1_flow_weights_zero`,
  `Papers.arxiv_1812_00258.fig1_node_weights`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- Section 4 (`\mathcal{T}_i`, `\mathcal{T}_i^{(k)}`, `\mathcal{D}_i`, `\mathcal{M}_i`,
  `\mathcal{F}_j`): `dagParents`, `dagParentsIter`, `dagAncestors`, `dagDescendants`, `dagLayer`.
- `\label{IMG_DAG_EXAMPLE}` (Figure 1, `example1.png`): `fig1Digraph` and its verified identities.
- Eq. (9) (`\label{EQN_S_DAG}`), Eq. (10) (`\label{equation:elli}`), Lemma 4.1 (`\label{LEM2}`,
  Eqs. (11)--(12), Sec. 9.4), and Remark 4.1: `dagFlowWeight`, `dagNodeWeight`, and
  conservation/tree identities.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1812_00258

section DAGSets

variable {ι : Type*} [Fintype ι]

/-- The finite set of parent vertices `\mathcal{T}_i = {j | D.Adj j i}` of `i` in `D`. -/
noncomputable def dagParents (D : Digraph ι) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ D.Adj j i

/-- Definitional unfolding of `dagParents`. -/
lemma dagParents_def (D : Digraph ι) (i : ι) :
    dagParents D i = @Finset.filter ι (fun j ↦ D.Adj j i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagParents_iff (D : Digraph ι) (i j : ι) : j ∈ dagParents D i ↔ D.Adj j i := by
  classical
  simp [dagParents_def]

/-- The finite set of child vertices `{k | D.Adj i k}` of `i` in `D`. -/
noncomputable def dagChildren (D : Digraph ι) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ D.Adj i k

/-- Definitional unfolding of `dagChildren`. -/
lemma dagChildren_def (D : Digraph ι) (i : ι) :
    dagChildren D i = @Finset.filter ι (fun k ↦ D.Adj i k) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagChildren_iff (D : Digraph ι) (i k : ι) : k ∈ dagChildren D i ↔ D.Adj i k := by
  classical
  simp [dagChildren_def]

/-- The ancestor set `\mathcal{D}_i = {j | ReflTransGen D.Adj j i}` of `i` (including `i`). -/
noncomputable def dagAncestors (D : Digraph ι) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ ReflTransGen D.Adj j i

/-- Definitional unfolding of `dagAncestors`. -/
lemma dagAncestors_def (D : Digraph ι) (i : ι) :
    dagAncestors D i =
      @Finset.filter ι (fun j ↦ ReflTransGen D.Adj j i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagAncestors_iff (D : Digraph ι) (i j : ι) :
    j ∈ dagAncestors D i ↔ ReflTransGen D.Adj j i := by
  classical
  simp [dagAncestors_def]

theorem self_mem_dagAncestors (D : Digraph ι) (i : ι) : i ∈ dagAncestors D i := by
  simp [ReflTransGen.refl]

theorem dagAncestors_subset_of_adj {D : Digraph ι} {i k : ι} (hik : D.Adj i k) :
    dagAncestors D i ⊆ dagAncestors D k := by
  intro j hj
  rw [mem_dagAncestors_iff] at hj ⊢
  exact hj.tail hik

/-- Iterated parent sets `\mathcal{T}_i^{(k)}` of depth `k` starting from `i`:
`\mathcal{T}_i^{(0)} = {i}` and
`\mathcal{T}_i^{(k+1)} = \bigcup_{j ∈ \mathcal{T}_i^{(k)}} \mathcal{T}_j`. -/
noncomputable def dagParentsIter (D : Digraph ι) : ℕ → ι → Finset ι
  | 0, i => {i}
  | k + 1, i => by
    classical
    exact (dagParentsIter D k i).biUnion (dagParents D)

@[simp]
theorem dagParentsIter_zero (D : Digraph ι) (i : ι) : dagParentsIter D 0 i = {i} := rfl

/-- Definitional unfolding of `dagParentsIter` at a successor step. -/
lemma dagParentsIter_succ (D : Digraph ι) (k : ℕ) (i : ι) :
    dagParentsIter D (k + 1) i =
      @Finset.biUnion ι ι (Classical.decEq ι) (dagParentsIter D k i) (dagParents D) := rfl

@[simp, grind =]
theorem mem_dagParentsIter_succ (D : Digraph ι) (k : ℕ) (i j : ι) :
    j ∈ dagParentsIter D (k + 1) i ↔ ∃ p ∈ dagParentsIter D k i, D.Adj j p := by
  classical
  simp [dagParentsIter_succ]

private theorem mem_dagParentsIter_succ_of_adj {D : Digraph ι} {k : ℕ} {u w v : ι}
    (huw : u ∈ dagParentsIter D k w) (hwv : D.Adj w v) : u ∈ dagParentsIter D (k + 1) v := by
  induction k generalizing u with
  | zero =>
    rw [dagParentsIter_zero, Finset.mem_singleton] at huw; subst huw
    exact (mem_dagParentsIter_succ D 0 v u).mpr ⟨v, by simp, hwv⟩
  | succ k ih =>
    obtain ⟨x, hx, hux⟩ := (mem_dagParentsIter_succ D k w u).mp huw
    exact (mem_dagParentsIter_succ D (k + 1) v u).mpr ⟨x, ih hx, hux⟩

/-- Ancestor characterization `\mathcal{D}_i = \bigcup_{k=0}^m \mathcal{T}_i^{(k)}`: `j` is an
ancestor of `i` if and only if `j ∈ dagParentsIter D k i` for some `k ≤ Fintype.card ι`. -/
theorem mem_dagAncestors_iff_exists_mem_dagParentsIter (D : Digraph ι) (i j : ι) :
    j ∈ dagAncestors D i ↔ ∃ k ≤ Fintype.card ι, j ∈ dagParentsIter D k i := by
  constructor
  · intro hj
    obtain ⟨p⟩ :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr ((mem_dagAncestors_iff D i j).mp hj)
    obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_vertices_subset p
    have hmem : ∀ {x y : ι} (r : TauCeti.ArrowWalk D.AdjHom x y),
        x ∈ dagParentsIter D r.length y := fun r ↦ by
      induction r with
      | nil => simp | @cons _ _ _ e ih => exact mem_dagParentsIter_succ_of_adj ih e.down
    have hcard : q.length ≤ Fintype.card ι := by
      have hlen : q.vertices.length = q.length + 1 := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
          List.length_map, TauCeti.ArrowWalk.length_arrows]
      have := ((TauCeti.ArrowWalk.isPath_def q).mp hq).length_le_card; omega
    exact ⟨q.length, hcard, hmem q⟩
  · rintro ⟨k, -, hk⟩; rw [mem_dagAncestors_iff]
    induction k generalizing j with
    | zero => rw [dagParentsIter_zero, Finset.mem_singleton] at hk; subst hk; exact .refl
    | succ k ih =>
      obtain ⟨p, hp, hjp⟩ := (mem_dagParentsIter_succ D k i j).mp hk; exact .head hjp (ih p hp)

/-- The descendant set `\mathcal{M}_i = {j | ReflTransGen D.Adj i j}` of `i` (including `i`). -/
noncomputable def dagDescendants (D : Digraph ι) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ ReflTransGen D.Adj i j

/-- Definitional unfolding of `dagDescendants`. -/
lemma dagDescendants_def (D : Digraph ι) (i : ι) :
    dagDescendants D i =
      @Finset.filter ι (fun j ↦ ReflTransGen D.Adj i j) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagDescendants_iff (D : Digraph ι) (i j : ι) :
    j ∈ dagDescendants D i ↔ ReflTransGen D.Adj i j := by
  classical
  simp [dagDescendants_def]

theorem self_mem_dagDescendants (D : Digraph ι) (i : ι) : i ∈ dagDescendants D i := by
  simp [ReflTransGen.refl]

theorem mem_dagDescendants_iff_mem_dagAncestors (D : Digraph ι) (i j : ι) :
    j ∈ dagDescendants D i ↔ i ∈ dagAncestors D j := by
  simp

/-- The finite set of leaf (sink) vertices `{i | D.IsSink i}` of `D`. -/
noncomputable def dagLeaves (D : Digraph ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ D.IsSink i

/-- Definitional unfolding of `dagLeaves`. -/
lemma dagLeaves_def (D : Digraph ι) :
    dagLeaves D = @Finset.filter ι (fun i ↦ D.IsSink i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagLeaves_iff (D : Digraph ι) (i : ι) : i ∈ dagLeaves D ↔ D.IsSink i := by
  classical
  simp [dagLeaves_def]

/-- Total number of leaf hypotheses `\ell = #(dagLeaves D)`. -/
noncomputable def dagLeafCount (D : Digraph ι) : ℕ := #(dagLeaves D)

/-- Definitional unfolding of `dagLeafCount`. -/
lemma dagLeafCount_def (D : Digraph ι) : dagLeafCount D = #(dagLeaves D) := rfl

/-- On a nonempty finite acyclic digraph, there is at least one leaf (`0 < dagLeafCount D`). -/
theorem dagLeafCount_pos [Nonempty ι] {D : Digraph ι} (hD : D.IsAcyclic) :
    0 < dagLeafCount D := by
  obtain ⟨v, hv⟩ := hD.exists_isSink
  exact Finset.card_pos.mpr ⟨v, (mem_dagLeaves_iff D v).mpr hv⟩

/-- In a finite acyclic digraph, every vertex reaches at least one leaf. -/
theorem exists_mem_dagLeaves_of_isAcyclic {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    ∃ j ∈ dagLeaves D, ReflTransGen D.Adj i j := by
  have _ : Nonempty {v : ι // ReflTransGen D.Adj i v} := ⟨⟨i, ReflTransGen.refl⟩⟩
  have hacyc_sub : (D.induce {v : ι | ReflTransGen D.Adj i v}).IsAcyclic := hD.induce _
  obtain ⟨⟨j, hj_reach⟩, hj_sink⟩ := hacyc_sub.exists_isSink
  refine ⟨j, (mem_dagLeaves_iff D j).mpr fun w hjw ↦ ?_, hj_reach⟩
  exact hj_sink ⟨w, hj_reach.tail hjw⟩ (Digraph.induce_adj.mpr hjw)

/-- A vertex in a finite acyclic digraph is a leaf if and only if its descendant set is `{i}`. -/
theorem isSink_iff_dagDescendants_eq_singleton {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    D.IsSink i ↔ dagDescendants D i = {i} := by
  constructor
  · intro hi
    ext j
    simp only [mem_dagDescendants_iff, Finset.mem_singleton]
    exact ⟨fun hij ↦ hi.eq_of_reflTransGen hij, fun hji ↦ hji ▸ ReflTransGen.refl⟩
  · intro hset w hiw
    have hw : w ∈ dagDescendants D i :=
      (mem_dagDescendants_iff D i w).mpr (ReflTransGen.single hiw)
    rw [hset, Finset.mem_singleton] at hw
    subst hw
    exact hD w (TransGen.single hiw)

/-- The finite set of root (source) vertices `\mathcal{F}_1 = {i | D.IsSource i}` of `D`. -/
noncomputable def dagRoots (D : Digraph ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ D.IsSource i

/-- Definitional unfolding of `dagRoots`. -/
lemma dagRoots_def (D : Digraph ι) :
    dagRoots D = @Finset.filter ι (fun i ↦ D.IsSource i) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_dagRoots_iff (D : Digraph ι) (i : ι) : i ∈ dagRoots D ↔ D.IsSource i := by
  classical
  simp [dagRoots_def]

/-- `i` is a root of `D` if and only if `dagParents D i = ∅`. -/
theorem mem_dagRoots_iff_dagParents_eq_empty (D : Digraph ι) (i : ι) :
    i ∈ dagRoots D ↔ dagParents D i = ∅ := by
  rw [mem_dagRoots_iff, Digraph.isSource_iff, Finset.eq_empty_iff_forall_notMem]
  simp

/-- Cumulative union of the first `n` DAG layers (`0`-indexed: `dagCumLayer D 0 = \mathcal{F}_1`).
-/
noncomputable def dagCumLayer (D : Digraph ι) : ℕ → Finset ι
  | 0 => dagRoots D
  | n + 1 => by
    classical
    exact dagCumLayer D n ∪ Finset.univ.filter fun i ↦ dagParents D i ⊆ dagCumLayer D n

/-- The `n`-th layer `\mathcal{F}_{n+1}` of `D` (`0`-indexed: `dagLayer D 0 = \mathcal{F}_1`,
`dagLayer D 1 = \mathcal{F}_2`, etc.). -/
noncomputable def dagLayer (D : Digraph ι) : ℕ → Finset ι
  | 0 => dagRoots D
  | n + 1 => by
    classical
    let prev := dagCumLayer D n
    exact Finset.univ.filter fun i ↦ i ∉ prev ∧ dagParents D i ⊆ prev

@[simp]
theorem dagLayer_zero (D : Digraph ι) : dagLayer D 0 = dagRoots D := rfl

@[simp]
theorem dagCumLayer_zero (D : Digraph ι) : dagCumLayer D 0 = dagRoots D := rfl

@[simp]
theorem mem_dagCumLayer_succ_iff (D : Digraph ι) (n : ℕ) (i : ι) :
    i ∈ dagCumLayer D (n + 1) ↔ i ∈ dagCumLayer D n ∨ dagParents D i ⊆ dagCumLayer D n := by
  classical
  simp [dagCumLayer]

theorem dagCumLayer_mono (D : Digraph ι) : Monotone (dagCumLayer D) :=
  monotone_nat_of_le_succ fun n i hi ↦ (mem_dagCumLayer_succ_iff D n i).mpr (.inl hi)

@[simp]
theorem mem_dagLayer_succ_iff (D : Digraph ι) (n : ℕ) (i : ι) :
    i ∈ dagLayer D (n + 1) ↔ i ∉ dagCumLayer D n ∧ dagParents D i ⊆ dagCumLayer D n := by
  classical
  simp [dagLayer]

theorem dagLayer_subset_dagCumLayer (D : Digraph ι) (n : ℕ) : dagLayer D n ⊆ dagCumLayer D n := by
  cases n with
  | zero => simp
  | succ n =>
    intro i hi
    exact (mem_dagCumLayer_succ_iff D n i).mpr (.inr ((mem_dagLayer_succ_iff D n i).mp hi).2)

theorem dagLayer_disjoint (D : Digraph ι) {t₁ t₂ : ℕ} (h : t₁ ≠ t₂) :
    Disjoint (dagLayer D t₁) (dagLayer D t₂) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (dagLayer D a) (dagLayer D b) := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    exact ((mem_dagLayer_succ_iff D m i).mp hi₂).1
      (dagCumLayer_mono D (Nat.lt_succ_iff.mp hab) (dagLayer_subset_dagCumLayer D a hi₁))
  rcases Nat.lt_or_gt_of_ne h with h₁₂ | h₂₁
  exacts [hlt h₁₂, (hlt h₂₁).symm]

theorem dagCumLayer_eq_biUnion_dagLayer [DecidableEq ι] (D : Digraph ι) (n : ℕ) :
    dagCumLayer D n = (Finset.range (n + 1)).biUnion (dagLayer D) := by
  induction n with
  | zero => simp [Finset.range_one]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext i; simp only [mem_dagCumLayer_succ_iff, Finset.mem_union, mem_dagLayer_succ_iff]; tauto

private theorem dagLayer_eq_empty_succ (D : Digraph ι) {t : ℕ} (ht : dagLayer D t = ∅) :
    dagLayer D (t + 1) = ∅ := by
  cases t with
  | zero =>
    rw [dagLayer_zero] at ht; ext i
    simp only [mem_dagLayer_succ_iff, dagCumLayer_zero, ht, Finset.notMem_empty,
      not_false_eq_true, Finset.subset_empty, true_and, iff_false]
    exact fun hp ↦ by simpa [ht] using (mem_dagRoots_iff_dagParents_eq_empty D i).mpr hp
  | succ n =>
    have hcum : dagCumLayer D (n + 1) = dagCumLayer D n := by
      ext i; simp only [mem_dagCumLayer_succ_iff]
      exact ⟨fun h ↦ h.elim id fun hp ↦ by_contra fun hi ↦
        by simpa [ht] using (mem_dagLayer_succ_iff D n i).mpr ⟨hi, hp⟩, Or.inl⟩
    ext i; rw [mem_dagLayer_succ_iff, hcum, ← mem_dagLayer_succ_iff, ht]

private theorem dagLayer_eq_empty_of_le (D : Digraph ι) {t₀ t : ℕ} (ht₀ : dagLayer D t₀ = ∅)
    (hle : t₀ ≤ t) : dagLayer D t = ∅ := by
  induction t, hle using Nat.le_induction with
  | base => exact ht₀
  | succ _ _ ih => exact dagLayer_eq_empty_succ D ih

omit [Fintype ι] in
/-- Well-foundedness of the transitive closure `TransGen D.Adj` on a finite acyclic digraph. -/
lemma wfTransGen [Finite ι] {D : Digraph ι} (hD : D.IsAcyclic) :
    WellFounded (TransGen D.Adj) :=
  let _ : IsTrans ι (TransGen D.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let _ : Std.Irrefl (TransGen D.Adj) := ⟨hD⟩
  Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)

/-- In a finite acyclic digraph, every vertex `i` belongs to some layer `dagLayer D t` with
`t < Fintype.card ι`. -/
theorem exists_mem_dagLayer_of_isAcyclic {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    ∃ t < Fintype.card ι, i ∈ dagLayer D t := by
  classical
  have hex : ∀ v : ι, ∃ t : ℕ, v ∈ dagCumLayer D t := fun v ↦ by
    induction v using (wfTransGen hD).induction with
    | h v ih =>
      choose f hf using fun p (hp : p ∈ dagParents D v) ↦
        ih p (.single ((mem_dagParents_iff D v p).mp hp))
      refine ⟨(dagParents D v).attach.sup (fun p ↦ f p.1 p.2) + 1,
        (mem_dagCumLayer_succ_iff D _ v).mpr (.inr fun p hp ↦ dagCumLayer_mono D
          (Finset.le_sup (f := fun q : {x // x ∈ dagParents D v} ↦ f q.1 q.2)
            (Finset.mem_attach _ ⟨p, hp⟩)) (hf p hp))⟩
  let t := Nat.find (hex i); have ht_mem : i ∈ dagCumLayer D t := Nat.find_spec (hex i)
  have ht_layer : i ∈ dagLayer D t := by
    cases ht : t with
    | zero => simpa [ht] using ht_mem
    | succ n =>
      have hnot : i ∉ dagCumLayer D n := Nat.find_min (hex i) (by omega)
      exact (mem_dagLayer_succ_iff D n i).mpr
        ⟨hnot, ((mem_dagCumLayer_succ_iff D n i).mp (ht ▸ ht_mem)).resolve_left hnot⟩
  have hsum : t + 1 ≤ ∑ s ∈ Finset.range (t + 1), #(dagLayer D s) :=
    calc t + 1 = ∑ _s ∈ Finset.range (t + 1), 1 := by simp
      _ ≤ ∑ s ∈ Finset.range (t + 1), #(dagLayer D s) := Finset.sum_le_sum fun s hs ↦
        Finset.card_pos.mpr <| Finset.nonempty_iff_ne_empty.mpr fun hs0 ↦ by
          have h0 := dagLayer_eq_empty_of_le D hs0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          simp [h0] at ht_layer
  have hle : ∑ s ∈ Finset.range (t + 1), #(dagLayer D s) ≤ Fintype.card ι := by
    rw [← Finset.card_biUnion fun _ _ _ _ hab ↦ dagLayer_disjoint D hab]
    exact Finset.card_le_univ _
  exact ⟨t, by omega, ht_layer⟩

end DAGSets

section FlowWeights

variable {ι : Type*} [Fintype ι]

/-- Flow weight `s_{i, j}` (`\label{EQN_S_DAG}`) on a finite acyclic digraph `(D, hD)`:
`0` if `i` is not an ancestor of `j`, `1` if `i = j`, and
`(∑_{k ∈ \mathcal{T}_j} s_{i, k}) / #(\mathcal{T}_j)` otherwise. -/
noncomputable def dagFlowWeight {D : Digraph ι}
    (hD : D.IsAcyclic) (i : ι) : ι → ℝ := by
  classical
  exact (wfTransGen hD).fix fun j ih ↦
    if ¬ ReflTransGen D.Adj i j then 0
    else if i = j then 1
    else (∑ k ∈ dagParents D j,
      if hk : D.Adj k j then ih k (.single hk) else 0) / (#(dagParents D j) : ℝ)

/-- Equation `(9)` (`\label{EQN_S_DAG}`): unfolding of `dagFlowWeight` on an acyclic digraph. -/
theorem dagFlowWeight_eq {D : Digraph ι} (hD : D.IsAcyclic) (i j : ι) :
    dagFlowWeight hD i j =
      @ite ℝ (¬ ReflTransGen D.Adj i j) (Classical.propDecidable _) 0
        (@ite ℝ (i = j) (Classical.propDecidable _) 1
          ((∑ k ∈ dagParents D j, dagFlowWeight hD i k) / (#(dagParents D j) : ℝ))) := by
  classical
  unfold dagFlowWeight
  rw [WellFounded.fix_eq]
  by_cases h1 : ¬ ReflTransGen D.Adj i j
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = j
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mem_dagParents_iff] at hk
      simp [hk]

@[simp]
theorem dagFlowWeight_self {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    dagFlowWeight hD i i = 1 := by
  rw [dagFlowWeight_eq]
  simp [ReflTransGen.refl]

theorem dagFlowWeight_eq_zero_of_not_reflTransGen {D : Digraph ι}
    (hD : D.IsAcyclic) {i j : ι} (h : ¬ ReflTransGen D.Adj i j) :
    dagFlowWeight hD i j = 0 := by
  rw [dagFlowWeight_eq]
  simp [h]

theorem dagFlowWeight_of_ne {D : Digraph ι} (hD : D.IsAcyclic)
    {i j : ι} (hij : i ≠ j) :
    dagFlowWeight hD i j =
      (∑ k ∈ dagParents D j, dagFlowWeight hD i k) / (#(dagParents D j) : ℝ) := by
  rw [dagFlowWeight_eq]
  by_cases hreach : ReflTransGen D.Adj i j
  · simp [hreach, hij]
  · simp only [hreach, not_false_eq_true, ↓reduceIte]
    have hsum0 : ∑ k ∈ dagParents D j, dagFlowWeight hD i k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [mem_dagParents_iff] at hk
      exact dagFlowWeight_eq_zero_of_not_reflTransGen hD fun hik ↦ hreach (hik.tail hk)
    rw [hsum0, zero_div]

/-- Flow weights `s_{i, j}` are everywhere nonnegative. -/
theorem dagFlowWeight_nonneg {D : Digraph ι} (hD : D.IsAcyclic)
    (i j : ι) : 0 ≤ dagFlowWeight hD i j := by
  induction j using (wfTransGen hD).induction with
  | h j ih =>
    by_cases hreach : ReflTransGen D.Adj i j
    · by_cases hij : i = j
      · subst hij; simp
      · rw [dagFlowWeight_of_ne hD hij]
        refine div_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (Nat.cast_nonneg _)
        rw [mem_dagParents_iff] at hk
        exact ih k (.single hk)
    · rw [dagFlowWeight_eq_zero_of_not_reflTransGen hD hreach]

/-- If `ReflTransGen D.Adj i j` holds, then `0 < dagFlowWeight hD i j`. -/
theorem dagFlowWeight_pos_of_reflTransGen {D : Digraph ι}
    (hD : D.IsAcyclic) {i j : ι} (hij : ReflTransGen D.Adj i j) :
    0 < dagFlowWeight hD i j := by
  induction j using (wfTransGen hD).induction with
  | h j ih =>
    by_cases heq : i = j
    · subst heq; simp
    · rw [dagFlowWeight_of_ne hD heq]
      obtain ⟨k, hik, hkj⟩ := TransGen.tail'_iff.mp
        ((reflTransGen_iff_eq_or_transGen.mp hij).resolve_left (Ne.symm heq))
      have hk_mem : k ∈ dagParents D j := (mem_dagParents_iff D j k).mpr hkj
      have hcard_pos : (0 : ℝ) < (#(dagParents D j) : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, hk_mem⟩)
      refine div_pos ?_ hcard_pos
      exact Finset.sum_pos' (fun k' _ ↦ dagFlowWeight_nonneg hD i k')
        ⟨k, hk_mem, ih k (.single hkj) hik⟩

/-- Leaf weight `\ell_i = ∑_{j ∈ dagLeaves D} s_{i, j}` (`\label{equation:elli}`). -/
noncomputable def dagNodeWeight {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) : ℝ :=
  ∑ j ∈ dagLeaves D, dagFlowWeight hD i j

/-- Definitional unfolding of `dagNodeWeight`. -/
lemma dagNodeWeight_def {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    dagNodeWeight hD i = ∑ j ∈ dagLeaves D, dagFlowWeight hD i j :=
  rfl

/-- For every leaf hypothesis `i`, `\ell_i = 1`. -/
theorem dagNodeWeight_of_isSink {D : Digraph ι} (hD : D.IsAcyclic) {i : ι} (hi : D.IsSink i) :
    dagNodeWeight hD i = 1 := by
  rw [dagNodeWeight_def, Finset.sum_eq_single i]
  · exact dagFlowWeight_self hD i
  · intro j _ hji
    refine dagFlowWeight_eq_zero_of_not_reflTransGen hD fun hij ↦ hji (hi.eq_of_reflTransGen hij)
  · intro hnot
    exact absurd ((mem_dagLeaves_iff D i).mpr hi) hnot

/-- In a finite acyclic digraph, every vertex `i` has positive leaf weight `0 < \ell_i`. -/
theorem dagNodeWeight_pos {D : Digraph ι} (hD : D.IsAcyclic) (i : ι) :
    0 < dagNodeWeight hD i := by
  obtain ⟨j, hj_leaf, hij⟩ := exists_mem_dagLeaves_of_isAcyclic hD i
  rw [dagNodeWeight_def]
  exact Finset.sum_pos' (fun j' _ ↦ dagFlowWeight_nonneg hD i j')
    ⟨j, hj_leaf, dagFlowWeight_pos_of_reflTransGen hD hij⟩

/-- **Root-flow normalization** (`\label{LEM2}`, `\label{property1}`): for every vertex `j` in a
finite acyclic digraph, the flow weights from all root vertices sum to `1`: `∑ k ∈ dagRoots D,
s_{k, j} = 1`. -/
theorem sum_roots_dagFlowWeight_eq_one {D : Digraph ι} (hD : D.IsAcyclic) (j : ι) :
    ∑ k ∈ dagRoots D, dagFlowWeight hD k j = 1 := by
  induction j using (wfTransGen hD).induction with
  | h j ih =>
    by_cases hj : D.IsSource j
    · rw [Finset.sum_eq_single j]
      · exact dagFlowWeight_self hD j
      · intro k _ hkj
        exact dagFlowWeight_eq_zero_of_not_reflTransGen hD fun hreach ↦
          hkj (hj.eq_of_reflTransGen hreach)
      · intro hnot
        exact absurd ((mem_dagRoots_iff D j).mpr hj) hnot
    · have hne_par : (dagParents D j).Nonempty := by
        rw [Digraph.isSource_iff] at hj
        push Not at hj
        obtain ⟨k, hkj⟩ := hj
        exact ⟨k, (mem_dagParents_iff D j k).mpr hkj⟩
      have hcard_ne : (#(dagParents D j) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne_par).ne'
      have h_eq : ∑ k ∈ dagRoots D, dagFlowWeight hD k j =
          ∑ k ∈ dagRoots D, (∑ p ∈ dagParents D j, dagFlowWeight hD k p) /
            (#(dagParents D j) : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mem_dagRoots_iff] at hk
        refine dagFlowWeight_of_ne hD fun hkj ↦ hj (hkj ▸ hk)
      rw [h_eq]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_comm]
      have h_inner : ∑ p ∈ dagParents D j, ∑ k ∈ dagRoots D, dagFlowWeight hD k p =
          ∑ _p ∈ dagParents D j, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [mem_dagParents_iff] at hp
        exact ih p (.single hp)
      rw [h_inner, Finset.sum_const, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hcard_ne]

/-- **Child-flow recurrence** (`\label{LEM2}`, `\label{property2}`): for every `i ≠ j` in a finite
acyclic digraph, `s_{i, j} = ∑_{k ∈ dagChildren D i} s_{k, j} / #(dagParents D k)`. -/
theorem dagFlowWeight_eq_sum_children {D : Digraph ι} (hD : D.IsAcyclic) {i j : ι} (hij : i ≠ j) :
    dagFlowWeight hD i j =
      ∑ k ∈ dagChildren D i, dagFlowWeight hD k j / (#(dagParents D k) : ℝ) := by
  classical
  induction j using (wfTransGen hD).induction with
  | h j ih =>
    by_cases hj_par : dagParents D j = ∅
    · have hj_src : D.IsSource j :=
        (mem_dagRoots_iff D j).mp ((mem_dagRoots_iff_dagParents_eq_empty D j).mpr hj_par)
      rw [dagFlowWeight_of_ne hD hij, hj_par, Finset.sum_empty, zero_div]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [mem_dagChildren_iff] at hk
      have hkj_not : ¬ ReflTransGen D.Adj k j := fun hreach ↦
        hj_src i (hj_src.eq_of_reflTransGen hreach ▸ hk)
      simp [dagFlowWeight_eq_zero_of_not_reflTransGen hD hkj_not]
    · rw [dagFlowWeight_of_ne hD hij]
      have h_split : ∑ p ∈ dagParents D j, dagFlowWeight hD i p =
          (if i ∈ dagParents D j then (1 : ℝ) else 0) +
          ∑ p ∈ (dagParents D j).erase i, dagFlowWeight hD i p := by
        by_cases hi_mem : i ∈ dagParents D j
        · simp only [hi_mem, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hi_mem, dagFlowWeight_self]
        · simp only [hi_mem, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hi_mem]
      have h_ih_sum : ∑ p ∈ (dagParents D j).erase i, dagFlowWeight hD i p =
          ∑ p ∈ (dagParents D j).erase i,
            ∑ k ∈ dagChildren D i, dagFlowWeight hD k p / (#(dagParents D k) : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_erase, mem_dagParents_iff] at hp
        exact ih p (.single hp.2) hp.1.symm
      rw [h_split, h_ih_sum]
      have h_rhs : ∑ k ∈ dagChildren D i, dagFlowWeight hD k j / (#(dagParents D k) : ℝ) =
          (if j ∈ dagChildren D i then 1 / (#(dagParents D j) : ℝ) else 0) +
          ∑ k ∈ (dagChildren D i).erase j,
            (∑ p ∈ dagParents D j, dagFlowWeight hD k p) /
              ((#(dagParents D j) : ℝ) * (#(dagParents D k) : ℝ)) := by
        by_cases hj_child : j ∈ dagChildren D i
        · simp only [hj_child, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hj_child, dagFlowWeight_self]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_erase] at hk
          rw [dagFlowWeight_of_ne hD hk.1, div_div]
        · simp only [hj_child, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hj_child]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mem_dagChildren_iff] at hk
          have hkj : k ≠ j := fun h ↦ hj_child ((mem_dagChildren_iff D i j).mpr (h ▸ hk))
          rw [dagFlowWeight_of_ne hD hkj, div_div]
      have h_comm : ∑ p ∈ (dagParents D j).erase i,
          ∑ k ∈ dagChildren D i, dagFlowWeight hD k p / (#(dagParents D k) : ℝ) =
          ∑ k ∈ (dagChildren D i).erase j,
            ∑ p ∈ dagParents D j, dagFlowWeight hD k p / (#(dagParents D k) : ℝ) := by
        rw [Finset.sum_comm]
        have h_erase_j : ∀ k ∈ (dagChildren D i).erase j,
            ∑ p ∈ (dagParents D j).erase i, dagFlowWeight hD k p / (#(dagParents D k) : ℝ) =
              ∑ p ∈ dagParents D j, dagFlowWeight hD k p / (#(dagParents D k) : ℝ) := by
          intro k hk
          rw [Finset.mem_erase, mem_dagChildren_iff] at hk
          by_cases hi_par : i ∈ dagParents D j
          · rw [← Finset.add_sum_erase _ _ hi_par]
            have hki_zero : dagFlowWeight hD k i = 0 :=
              dagFlowWeight_eq_zero_of_not_reflTransGen hD fun hki ↦
                hD i (TransGen.head' hk.2 hki)
            simp [hki_zero]
          · rw [Finset.erase_eq_of_notMem hi_par]
        by_cases hj_child : j ∈ dagChildren D i
        · rw [← Finset.add_sum_erase _ _ hj_child]
          have hj_zero : ∑ p ∈ (dagParents D j).erase i,
              dagFlowWeight hD j p / (#(dagParents D j) : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_erase, mem_dagParents_iff] at hp
            have hjp_zero : dagFlowWeight hD j p = 0 :=
              dagFlowWeight_eq_zero_of_not_reflTransGen hD fun hjp ↦
                hD j (TransGen.tail' hjp hp.2)
            simp [hjp_zero]
          rw [hj_zero, zero_add]
          exact Finset.sum_congr rfl h_erase_j
        · rw [Finset.erase_eq_of_notMem hj_child]
          exact Finset.sum_congr rfl fun k hk ↦
            h_erase_j k (Finset.mem_erase.mpr ⟨fun h ↦ hj_child (h ▸ hk), hk⟩)
      rw [h_rhs, h_comm]
      have h_mem_iff : (i ∈ dagParents D j) ↔ (j ∈ dagChildren D i) := by simp
      have h_div_sum :
          (∑ k ∈ (dagChildren D i).erase j,
            ∑ p ∈ dagParents D j, dagFlowWeight hD k p / (#(dagParents D k) : ℝ)) /
              (#(dagParents D j) : ℝ) =
          ∑ k ∈ (dagChildren D i).erase j,
            (∑ p ∈ dagParents D j, dagFlowWeight hD k p) /
              ((#(dagParents D j) : ℝ) * (#(dagParents D k) : ℝ)) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [add_div, h_div_sum]
      congr 1
      by_cases hi_par : i ∈ dagParents D j
      · simp [h_mem_iff.mp hi_par, hi_par]
      · simp [mt h_mem_iff.mpr hi_par, hi_par]

/-- **Weighted child leaf-weight identity**: for any non-leaf hypothesis `i`, the weighted child
leaf weights sum to `\ell_i`: `∑ k ∈ dagChildren D i, \ell_k / #(dagParents D k) = \ell_i`. -/
theorem sum_children_dagNodeWeight_div_eq {D : Digraph ι} (hD : D.IsAcyclic) {i : ι}
    (hi : ¬ D.IsSink i) :
    ∑ k ∈ dagChildren D i, dagNodeWeight hD k / (#(dagParents D k) : ℝ) = dagNodeWeight hD i := by
  simp_rw [dagNodeWeight_def, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_dagLeaves_iff] at hj
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  simpa [div_eq_mul_inv] using (dagFlowWeight_eq_sum_children hD hij).symm

/-- **Hierarchical DAG specialization**: in a hierarchical DAG where every vertex has at most one
parent, the flow weight `s_{i, j}` is `1` when `i ∈ \mathcal{D}_j` and `0` otherwise. -/
theorem dagFlowWeight_of_card_parents_le_one [DecidableEq ι] {D : Digraph ι} (hD : D.IsAcyclic)
    (htree : ∀ v : ι, #(dagParents D v) ≤ 1) (i j : ι) :
    dagFlowWeight hD i j = if i ∈ dagAncestors D j then 1 else 0 := by
  induction j using (wfTransGen hD).induction with
  | h j ih =>
    by_cases hanc : i ∈ dagAncestors D j
    · simp only [hanc, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; exact dagFlowWeight_self hD i
      · rw [dagFlowWeight_of_ne hD hij]
        obtain ⟨p, hip, hpj⟩ := TransGen.tail'_iff.mp
          ((reflTransGen_iff_eq_or_transGen.mp ((mem_dagAncestors_iff D j i).mp
            hanc)).resolve_left (Ne.symm hij))
        have hp_mem : p ∈ dagParents D j := (mem_dagParents_iff D j p).mpr hpj
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
          (le_antisymm (htree j) (Finset.card_pos.mpr ⟨p, hp_mem⟩))
        obtain rfl : p = a := Finset.mem_singleton.mp (ha ▸ hp_mem)
        rw [ha, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
          ih p (.single hpj)]; simp [(mem_dagAncestors_iff D p i).mpr hip]
    · simp only [hanc, ↓reduceIte]
      exact dagFlowWeight_eq_zero_of_not_reflTransGen hD
        ((mem_dagAncestors_iff D j i).not.mp hanc)

/-- **Hierarchical DAG specialization**: in a hierarchical DAG where every vertex has at most one
parent, the leaf weight `\ell_i` equals the number of leaf descendants `#(dagLeaves D ∩
dagDescendants D i)`. -/
theorem dagNodeWeight_of_card_parents_le_one [DecidableEq ι] {D : Digraph ι} (hD : D.IsAcyclic)
    (htree : ∀ v : ι, #(dagParents D v) ≤ 1) (i : ι) :
    dagNodeWeight hD i = (#(dagLeaves D ∩ dagDescendants D i) : ℝ) := by
  rw [dagNodeWeight_def]
  trans ∑ j ∈ dagLeaves D, (if j ∈ dagDescendants D i then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dagFlowWeight_of_card_parents_le_one hD htree]
      by_cases h : ReflTransGen D.Adj i j <;> simp [h]
  · simp [Finset.sum_ite_mem]

end FlowWeights

section FigureOneBenchmark

/-! ### Figure 1 (`\label{IMG_DAG_EXAMPLE}`) 9-Hypothesis DAG Benchmark -/

/-- The 9-hypothesis directed acyclic graph from Figure 1 (`\label{IMG_DAG_EXAMPLE}`,
`example1.png`), indexed by `0..8` corresponding to `H_1..H_9`. -/
def fig1Digraph : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 6 ∨ v = 7)) ∨
    (u = 4 ∧ (v = 7 ∨ v = 8))

/-- `fig1Digraph` is acyclic (verified via the layer rank `[0, 0, 1, 1, 1, 2, 2, 2, 2]`). -/
theorem isAcyclic_fig1Digraph : fig1Digraph.IsAcyclic := by
  let rank : Fin 9 → ℕ := ![0, 0, 1, 1, 1, 2, 2, 2, 2]
  have hrank : ∀ u v : Fin 9, fig1Digraph.Adj u v → rank u < rank v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [fig1Digraph, rank]
  have htrans : ∀ u v : Fin 9, TransGen fig1Digraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h => exact hrank _ _ h
    | tail _ h ih => exact ih.trans (hrank _ _ h)
  exact fun v hv ↦ Nat.lt_irrefl _ (htrans v v hv)

/-- In `fig1Digraph`, `H_4` (index `3`) has parents `{H_1, H_2}` (`{0, 1}`). -/
theorem fig1_parents_three : dagParents fig1Digraph 3 = {0, 1} := by
  ext u
  fin_cases u <;> simp [dagParents_def, fig1Digraph]

private theorem fig1_not_reflTransGen_five {u : Fin 9} (hu : u ≠ 0 ∧ u ≠ 2 ∧ u ≠ 5) :
    ¬ ReflTransGen fig1Digraph.Adj u 5 := by
  intro h
  rcases TransGen.tail'_iff.mp
    ((reflTransGen_iff_eq_or_transGen.mp h).resolve_left (Ne.symm hu.2.2)) with ⟨w, huw, hw5⟩
  have hw2 : w = 2 := by fin_cases w <;> simp_all [fig1Digraph]
  subst hw2
  rcases reflTransGen_iff_eq_or_transGen.mp huw with rfl | hu2
  · exact hu.2.1 rfl
  · rcases TransGen.tail'_iff.mp hu2 with ⟨z, huz, hz2⟩
    have hz0 : z = 0 := by fin_cases z <;> simp_all [fig1Digraph]
    subst hz0
    rcases reflTransGen_iff_eq_or_transGen.mp huz with rfl | hu0
    · exact hu.1 rfl
    · rcases TransGen.tail'_iff.mp hu0 with ⟨y, _, hy0⟩
      fin_cases y <;> simp_all [fig1Digraph]

/-- In `fig1Digraph`, `H_6` (index `5`) has ancestors `{H_1, H_3, H_6}` (`{0, 2, 5}`). -/
theorem fig1_ancestors_five : dagAncestors fig1Digraph 5 = {0, 2, 5} := by
  ext u
  rw [mem_dagAncestors_iff]
  fin_cases u
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    have h02 : fig1Digraph.Adj 0 2 := by simp [fig1Digraph]
    have h25 : fig1Digraph.Adj 2 5 := by simp [fig1Digraph]
    exact iff_of_true ((ReflTransGen.single h02).tail h25) (Or.inl rfl)
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    have h25 : fig1Digraph.Adj 2 5 := by simp [fig1Digraph]
    exact iff_of_true (ReflTransGen.single h25) (Or.inr (Or.inl rfl))
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)
  · simp [ReflTransGen.refl]
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)
  · exact iff_of_false (fig1_not_reflTransGen_five (by decide)) (by decide)

/-- In `fig1Digraph`, the leaf set is `{H_6, H_7, H_8, H_9}` (`{5, 6, 7, 8}`) and `\ell = 4`. -/
theorem fig1_leaves_and_count :
    dagLeaves fig1Digraph = {5, 6, 7, 8} ∧ dagLeafCount fig1Digraph = 4 := by
  have hleaves : dagLeaves fig1Digraph = {5, 6, 7, 8} := by
    ext u
    rw [mem_dagLeaves_iff, Digraph.isSink_iff]
    fin_cases u
    · exact iff_of_false (fun h ↦ h 2 (by simp [fig1Digraph])) (by decide)
    · exact iff_of_false (fun h ↦ h 3 (by simp [fig1Digraph])) (by decide)
    · exact iff_of_false (fun h ↦ h 5 (by simp [fig1Digraph])) (by decide)
    · exact iff_of_false (fun h ↦ h 6 (by simp [fig1Digraph])) (by decide)
    · exact iff_of_false (fun h ↦ h 7 (by simp [fig1Digraph])) (by decide)
    all_goals simp [fig1Digraph]
  refine ⟨hleaves, ?_⟩
  rw [dagLeafCount_def, hleaves]
  decide

/-- In `fig1Digraph`, `H_4` (index `3`) has descendants `{H_4, H_7, H_8}` (`{3, 6, 7}`). -/
theorem fig1_descendants_three : dagDescendants fig1Digraph 3 = {3, 6, 7} := by
  ext u; rw [mem_dagDescendants_iff]; constructor
  · intro h
    rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | ht; · simp
    obtain ⟨w, h3w, hwu⟩ := TransGen.head'_iff.mp ht
    have hw : w = 6 ∨ w = 7 := by fin_cases w <;> simp_all [fig1Digraph]
    have hs : ∀ {x : Fin 9}, x ∈ ({5, 6, 7, 8} : Finset (Fin 9)) → fig1Digraph.IsSink x :=
      fun hx ↦ (mem_dagLeaves_iff fig1Digraph _).mp (fig1_leaves_and_count.1 ▸ hx)
    rcases hw with rfl | rfl <;> simp [(hs (by simp)).eq_of_reflTransGen hwu]
  · intro h; rcases (by simpa using h : u = 3 ∨ u = 6 ∨ u = 7) with rfl | rfl | rfl
    exacts [.refl, .single (by simp [fig1Digraph]), .single (by simp [fig1Digraph])]

private theorem fig1_parents_eq (v : Fin 9) :
    dagParents fig1Digraph v = match v with
      | 0 => ∅ | 1 => ∅ | 2 => {0} | 3 => {0, 1} | 4 => {1}
      | 5 => {2} | 6 => {2, 3} | 7 => {3, 4} | 8 => {4} := by
  fin_cases v <;> (ext u; fin_cases u <;> simp [dagParents_def, fig1Digraph])

private theorem fig1_children_eq (v : Fin 9) :
    dagChildren fig1Digraph v = match v with
      | 0 => {2, 3} | 1 => {3, 4} | 2 => {5, 6} | 3 => {6, 7}
      | 4 => {7, 8} | 5 => ∅ | 6 => ∅ | 7 => ∅ | 8 => ∅ := by
  fin_cases v <;> (ext u; fin_cases u <;> simp [dagChildren_def, fig1Digraph])

/-- Exact layer decomposition of Figure 1: `\mathcal{F}_1 = {H_1, H_2}`,
`\mathcal{F}_2 = {H_3, H_4, H_5}`, `\mathcal{F}_3 = {H_6, H_7, H_8, H_9}`, and
`\mathcal{F}_t = ∅` for `t ≥ 4`. -/
theorem fig1_layers :
    dagLayer fig1Digraph 0 = {0, 1} ∧ dagLayer fig1Digraph 1 = {2, 3, 4} ∧
    dagLayer fig1Digraph 2 = {5, 6, 7, 8} ∧ ∀ t ≥ 3, dagLayer fig1Digraph t = ∅ := by
  have h0 : dagLayer fig1Digraph 0 = {0, 1} := by
    rw [dagLayer_zero]; ext u; rw [mem_dagRoots_iff_dagParents_eq_empty]
    fin_cases u <;> simp [fig1_parents_eq]
  have hc0 : dagCumLayer fig1Digraph 0 = {0, 1} := h0
  have h1 : dagLayer fig1Digraph 1 = {2, 3, 4} := by
    ext u; rw [mem_dagLayer_succ_iff, hc0]; fin_cases u <;> rw [fig1_parents_eq] <;> decide
  have hc1 : dagCumLayer fig1Digraph 1 = {0, 1, 2, 3, 4} := by
    ext u; rw [mem_dagCumLayer_succ_iff, hc0]; fin_cases u <;> rw [fig1_parents_eq] <;> decide
  have h2 : dagLayer fig1Digraph 2 = {5, 6, 7, 8} := by
    ext u; rw [mem_dagLayer_succ_iff, hc1]; fin_cases u <;> rw [fig1_parents_eq] <;> decide
  have hc2 : dagCumLayer fig1Digraph 2 = Finset.univ := by
    ext u; rw [mem_dagCumLayer_succ_iff, hc1]; fin_cases u <;> rw [fig1_parents_eq] <;> decide
  have h3 : dagLayer fig1Digraph 3 = ∅ := by ext u; rw [mem_dagLayer_succ_iff, hc2]; simp
  exact ⟨h0, h1, h2, fun t ht ↦ dagLayer_eq_empty_of_le fig1Digraph h3 ht⟩

/-- Exact flow weights `s_{1, 6} = 1`, `s_{1, 7} = 3/4`, `s_{1, 8} = 1/4`, and `s_{1, 9} = 0`
from `H_1` (index `0`) to the four leaf hypotheses in Figure 1. -/
theorem fig1_flow_weights_zero :
    dagFlowWeight isAcyclic_fig1Digraph 0 5 = 1 ∧
    dagFlowWeight isAcyclic_fig1Digraph 0 6 = 3 / 4 ∧
    dagFlowWeight isAcyclic_fig1Digraph 0 7 = 1 / 4 ∧
    dagFlowWeight isAcyclic_fig1Digraph 0 8 = 0 := by
  let w := dagFlowWeight isAcyclic_fig1Digraph 0
  have s1 {j a : Fin 9} (hj : (0 : Fin 9) ≠ j) (hp : dagParents fig1Digraph j = {a}) :
      w j = w a := by
    rw [show w j = _ from dagFlowWeight_of_ne isAcyclic_fig1Digraph hj, hp,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  have s2 {j a b : Fin 9} (hj : (0 : Fin 9) ≠ j) (hp : dagParents fig1Digraph j = {a, b})
      (hab : a ≠ b) : w j = (w a + w b) / 2 := by
    rw [show w j = _ from dagFlowWeight_of_ne isAcyclic_fig1Digraph hj, hp, Finset.sum_pair hab,
      Finset.card_pair hab]; dsimp only [w]; norm_num
  have hs0 : w 0 = 1 := dagFlowWeight_self isAcyclic_fig1Digraph 0
  have hs1 : w 1 = 0 := dagFlowWeight_eq_zero_of_not_reflTransGen isAcyclic_fig1Digraph fun h ↦
    absurd (((mem_dagRoots_iff fig1Digraph 1).mp ((mem_dagRoots_iff_dagParents_eq_empty
      fig1Digraph 1).mpr (fig1_parents_eq 1))).eq_of_reflTransGen h) (by decide)
  have hs2 : w 2 = 1 := by rw [s1 (by decide) (fig1_parents_eq 2), hs0]
  have hs3 : w 3 = 1 / 2 := by
    rw [s2 (by decide) (fig1_parents_eq 3) (by decide), hs0, hs1]; norm_num
  have hs4 : w 4 = 0 := by rw [s1 (by decide) (fig1_parents_eq 4), hs1]
  have hs5 : w 5 = 1 := by rw [s1 (by decide) (fig1_parents_eq 5), hs2]
  have hs6 : w 6 = 3 / 4 := by
    rw [s2 (by decide) (fig1_parents_eq 6) (by decide), hs2, hs3]; norm_num
  have hs7 : w 7 = 1 / 4 := by
    rw [s2 (by decide) (fig1_parents_eq 7) (by decide), hs3, hs4]; norm_num
  have hs8 : w 8 = 0 := by rw [s1 (by decide) (fig1_parents_eq 8), hs4]
  exact ⟨hs5, hs6, hs7, hs8⟩

/-- Exact leaf weights `\ell_1 = 2`, `\ell_2 = 2`, `\ell_3 = 3/2`, `\ell_4 = 1`, `\ell_5 = 3/2`,
and `\ell_6 = \ell_7 = \ell_8 = \ell_9 = 1` in Figure 1 (`\label{IMG_DAG_EXAMPLE}`). -/
theorem fig1_node_weights :
    dagNodeWeight isAcyclic_fig1Digraph 0 = 2 ∧ dagNodeWeight isAcyclic_fig1Digraph 1 = 2 ∧
    dagNodeWeight isAcyclic_fig1Digraph 2 = 3 / 2 ∧ dagNodeWeight isAcyclic_fig1Digraph 3 = 1 ∧
    dagNodeWeight isAcyclic_fig1Digraph 4 = 3 / 2 ∧ dagNodeWeight isAcyclic_fig1Digraph 5 = 1 ∧
    dagNodeWeight isAcyclic_fig1Digraph 6 = 1 ∧ dagNodeWeight isAcyclic_fig1Digraph 7 = 1 ∧
    dagNodeWeight isAcyclic_fig1Digraph 8 = 1 := by
  let l := dagNodeWeight isAcyclic_fig1Digraph
  have hsl : ∀ i ∈ ({5, 6, 7, 8} : Finset (Fin 9)), l i = 1 := fun i hi ↦
    dagNodeWeight_of_isSink isAcyclic_fig1Digraph
      ((mem_dagLeaves_iff fig1Digraph i).mp (fig1_leaves_and_count.1 ▸ hi))
  have sn (i c a b : Fin 9) (hi : fig1Digraph.Adj i c)
      (hch : dagChildren fig1Digraph i = {a, b}) (hab : a ≠ b) :
      l i = l a / #(dagParents fig1Digraph a) + l b / #(dagParents fig1Digraph b) := by
    rw [show l i = _ from (sum_children_dagNodeWeight_div_eq isAcyclic_fig1Digraph
      (fun h ↦ h c hi)).symm, hch, Finset.sum_pair hab]
  have hl2 : l 2 = 3 / 2 := by
    rw [sn 2 5 5 6 (by simp [fig1Digraph]) (fig1_children_eq 2) (by decide),
      fig1_parents_eq 5, fig1_parents_eq 6, hsl 5 (by simp), hsl 6 (by simp)]; norm_num
  have hl3 : l 3 = 1 := by
    rw [sn 3 6 6 7 (by simp [fig1Digraph]) (fig1_children_eq 3) (by decide),
      fig1_parents_eq 6, fig1_parents_eq 7, hsl 6 (by simp), hsl 7 (by simp)]; norm_num
  have hl4 : l 4 = 3 / 2 := by
    rw [sn 4 7 7 8 (by simp [fig1Digraph]) (fig1_children_eq 4) (by decide),
      fig1_parents_eq 7, fig1_parents_eq 8, hsl 7 (by simp), hsl 8 (by simp)]; norm_num
  have hl0 : l 0 = 2 := by
    rw [sn 0 2 2 3 (by simp [fig1Digraph]) (fig1_children_eq 0) (by decide),
      fig1_parents_eq 2, fig1_parents_three, hl2, hl3]; norm_num
  have hl1 : l 1 = 2 := by
    rw [sn 1 3 3 4 (by simp [fig1Digraph]) (fig1_children_eq 1) (by decide),
      fig1_parents_three, fig1_parents_eq 4, hl3, hl4]; norm_num
  exact ⟨hl0, hl1, hl2, hl3, hl4,
    hsl 5 (by simp), hsl 6 (by simp), hsl 7 (by simp), hsl 8 (by simp)⟩

end FigureOneBenchmark

end Papers.arxiv_1812_00258
