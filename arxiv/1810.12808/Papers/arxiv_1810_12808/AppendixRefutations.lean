module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_12808.AppendixGraphs

/-!
# Case-2 Refutations of Appendix Converse Claims (`\label{lem:lem3}`, Lemma 11)

Formal disproofs (under standard Lean axioms) of the false converse characterization claims in the
Appendix (`main.tex:314-317, 483, 538-548`) of João F. Doriguello and Ashley Montanaro,
*Quantum sketching protocols for Hamming distance and beyond* (`arXiv:1810.12808`).

Specifically, the 5-vertex connected graph `counterexampleGraph` (`K_{2,3}` plus the single edge
`{2, 3}` inside the 3-vertex part, on `Fin 5`) satisfies:
- every edge half-space `G(a | b)` is convex (`counterexampleGraph_all_closerSet_convex`),
- `counterexampleGraph` violates the 5-gonal inequality satisfied by all `ℓ₁`-metrics
  (`pentagonal_ineq_real`, `counterexampleGraph_not_isL1Graph`), refuting Theorem `\label{lem:lem3}`
  and Lemma 11 (`refute_l1Graph_characterization`, `refute_l1Graph_converse`),
- its 2-rescaling `rescaledGraph counterexampleGraph 2` fails half-space convexity on the
  subdivided edge incident to vertex `0`, refuting Lemma `\label{lem:lem4}`
  (`refute_rescaled_closerSet_convex`).

No downstream result (in particular Theorem 2 `\label{thm:l1graph}`) depends on these refuted
claims.

## Main definitions

- `counterexampleGraph`: `K_{2,3} + (2, 3)` on `Fin 5`.

## Main results

- `counterexampleGraph_connected`, `counterexampleGraph_all_closerSet_convex`,
  `counterexampleGraph_not_isL1Graph`.
- `pentagonal_ineq_real`: 5-gonal inequality on `ℝ`.
- `refute_l1Graph_characterization` (disproof of Theorem `\label{lem:lem3}`).
- `refute_l1Graph_converse` (disproof of Lemma 11).
- `refute_rescaled_closerSet_convex` (disproof of Lemma `\label{lem:lem4}`).
-/

public section

namespace Papers.arxiv_1810_12808

open Finset SimpleGraph

/-- Decidable adjacency predicate for `K_{2,3} + (2, 3)` on `Fin 5`. -/
private def ceAdj (u v : Fin 5) : Prop :=
  (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
  (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)

private instance : DecidableRel ceAdj := fun u v ↦ by
  unfold ceAdj
  infer_instance

/-- The 5-vertex simple graph `K_{2,3} + (2, 3)` on `Fin 5`: vertex parts `{0, 1}` and
`{2, 3, 4}` with all 6 bipartite edges plus the single edge `{2, 3}`. -/
def counterexampleGraph : SimpleGraph (Fin 5) where
  Adj := ceAdj
  symm := ⟨fun u v h ↦ by unfold ceAdj at h ⊢; omega⟩
  loopless := ⟨fun u h ↦ by unfold ceAdj at h; omega⟩

/-- Semantic adjacency characterization for `counterexampleGraph`. -/
theorem counterexampleGraph_adj_iff (u v : Fin 5) :
    counterexampleGraph.Adj u v ↔
      (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) :=
  Iff.rfl

/-- Decidability of adjacency on `counterexampleGraph`. -/
instance : DecidableRel counterexampleGraph.Adj := fun u v ↦
  decidable_of_iff
    ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2))
    (counterexampleGraph_adj_iff u v).symm

/-- Explicit distance table of `counterexampleGraph`: `0` on the diagonal, `1` on edges, and `2`
on the three non-adjacent pairs `{0, 1}`, `{2, 4}`, `{3, 4}`. -/
private def ceDist (u v : Fin 5) : ℕ :=
  if u = v then 0 else if ceAdj u v then 1 else 2

private theorem ceDist_le_add_one {u v : Fin 5} (huv : counterexampleGraph.Adj u v) (w : Fin 5) :
    ceDist u w ≤ ceDist v w + 1 := by
  have hdec : ∀ a b c : Fin 5, ceAdj a b → ceDist a c ≤ ceDist b c + 1 := by decide
  exact hdec u v w huv

private theorem ceDist_le_walk_length {u v : Fin 5} (p : counterexampleGraph.Walk u v) :
    ceDist u v ≤ p.length := by
  induction p with
  | nil => simp [ceDist]
  | @cons a b c hab p ih =>
    have := ceDist_le_add_one hab c
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- `counterexampleGraph` is connected. -/
theorem counterexampleGraph_connected : counterexampleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
  · by_cases hadj : counterexampleGraph.Adj u v
    · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
    · by_cases hu2 : counterexampleGraph.Adj u 2 ∧ counterexampleGraph.Adj 2 v
      · exact ⟨SimpleGraph.Walk.cons hu2.1 (SimpleGraph.Walk.cons hu2.2 SimpleGraph.Walk.nil)⟩
      · have hdec : ∀ a b : Fin 5, a ≠ b → ¬ ceAdj a b →
            ¬ (ceAdj a 2 ∧ ceAdj 2 b) → ceAdj a 0 ∧ ceAdj 0 b := by
          decide
        have h0 := hdec u v huv hadj hu2
        exact ⟨SimpleGraph.Walk.cons h0.1 (SimpleGraph.Walk.cons h0.2 SimpleGraph.Walk.nil)⟩

/-- Exact distance values of `counterexampleGraph`. -/
private theorem counterexampleGraph_dist_eq (u v : Fin 5) :
    counterexampleGraph.dist u v = ceDist u v := by
  apply le_antisymm
  · by_cases huv : u = v
    · subst huv; simp [ceDist]
    · by_cases hadj : counterexampleGraph.Adj u v
      · have hce : ceAdj u v := hadj
        simp [ceDist, huv, hce, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      · have hce : ¬ ceAdj u v := hadj
        simp only [ceDist, huv, hce, ite_false]
        by_cases hu2 : counterexampleGraph.Adj u 2 ∧ counterexampleGraph.Adj 2 v
        · exact SimpleGraph.dist_le
            (SimpleGraph.Walk.cons hu2.1 (SimpleGraph.Walk.cons hu2.2 SimpleGraph.Walk.nil))
        · have hdec : ∀ a b : Fin 5, a ≠ b → ¬ ceAdj a b →
              ¬ (ceAdj a 2 ∧ ceAdj 2 b) → ceAdj a 0 ∧ ceAdj 0 b := by
            decide
          have h0 := hdec u v huv hadj hu2
          exact SimpleGraph.dist_le
            (SimpleGraph.Walk.cons (show counterexampleGraph.Adj u 0 from h0.1)
              (SimpleGraph.Walk.cons (show counterexampleGraph.Adj 0 v from h0.2)
                SimpleGraph.Walk.nil))
  · obtain ⟨p, hp⟩ := counterexampleGraph_connected.exists_walk_length_eq_dist u v
    rw [← hp]
    exact ceDist_le_walk_length p

/-- Every half-space `G(a | b)` of `counterexampleGraph` is convex (in fact, a clique). -/
theorem counterexampleGraph_all_closerSet_convex :
    ∀ a b : Fin 5, counterexampleGraph.Adj a b →
      IsGraphConvex counterexampleGraph (closerSet counterexampleGraph a b) := by
  have hdec : ∀ a b x y z : Fin 5,
      ceAdj a b →
      ceDist x a < ceDist x b →
      ceDist y a < ceDist y b →
      ceDist x y = ceDist x z + ceDist z y →
      ceDist z a < ceDist z b := by
    decide
  intro a b hab
  rw [isGraphConvex_iff]
  intro x y z hx hy hgeod
  simp only [mem_closerSet, counterexampleGraph_dist_eq] at hx hy hgeod ⊢
  exact hdec a b x y z hab hx hy hgeod

/-- **5-gonal inequality on `ℝ`**: every 5 real numbers satisfy
`|t₀ - t₁| + |t₂ - t₃| + |t₂ - t₄| + |t₃ - t₄| ≤ ∑_{i ∈ {0,1}, j ∈ {2,3,4}} |t_i - t_j|`. -/
theorem pentagonal_ineq_real (t : Fin 5 → ℝ) :
    |t 0 - t 1| + |t 2 - t 3| + |t 2 - t 4| + |t 3 - t 4| ≤
      |t 0 - t 2| + |t 0 - t 3| + |t 0 - t 4| +
        |t 1 - t 2| + |t 1 - t 3| + |t 1 - t 4| := by
  wlog h01 : t 0 ≤ t 1 generalizing t
  · have h := this (fun i ↦ if i = 0 then t 1 else if i = 1 then t 0 else t i)
      (by simpa using le_of_not_ge h01)
    simp only [Fin.reduceEq, ite_true, ite_false] at h
    rw [abs_sub_comm (t 1) (t 0)] at h
    linarith
  wlog h23 : t 2 ≤ t 3 generalizing t
  · have h := this (fun i ↦ if i = 2 then t 3 else if i = 3 then t 2 else t i)
      (by simpa using h01) (by simpa using le_of_not_ge h23)
    simp only [Fin.reduceEq, ite_true, ite_false] at h
    rw [abs_sub_comm (t 3) (t 2)] at h
    linarith
  wlog h34 : t 3 ≤ t 4 generalizing t
  · have h := this (fun i ↦ if i = 3 then t 4 else if i = 4 then t 3 else t i)
      (by simpa using h01)
    rcases le_total (t 2) (t 4) with h24 | h42
    · have h' := h (by simpa using h24) (by simpa using le_of_not_ge h34)
      simp only [Fin.reduceEq, ite_true, ite_false] at h'
      rw [abs_sub_comm (t 4) (t 3)] at h'
      linarith
    · have h' := this
        (fun i ↦ if i = 2 then t 4 else if i = 3 then t 2 else if i = 4 then t 3 else t i)
        (by simpa using h01) (by simpa using h42) (by simpa using h23)
      simp only [Fin.reduceEq, ite_true, ite_false] at h'
      rw [abs_sub_comm (t 4) (t 2), abs_sub_comm (t 4) (t 3)] at h'
      linarith
  have hlhs : |t 0 - t 1| + |t 2 - t 3| + |t 2 - t 4| + |t 3 - t 4| =
      (t 1 - t 0) + 2 * (t 4 - t 2) := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  rw [hlhs]
  have a04 : t 4 - t 0 ≤ |t 0 - t 4| := by linarith [neg_le_abs (t 0 - t 4)]
  have a14 : t 4 - t 1 ≤ |t 1 - t 4| := by linarith [neg_le_abs (t 1 - t 4)]
  have a02 : t 0 - t 2 ≤ |t 0 - t 2| := le_abs_self _
  have a12 : t 1 - t 2 ≤ |t 1 - t 2| := le_abs_self _
  rcases le_total (t 0) (t 3) with h03 | h30 <;> rcases le_total (t 1) (t 3) with h13 | h31
  · have a03 : t 3 - t 0 ≤ |t 0 - t 3| := by linarith [neg_le_abs (t 0 - t 3)]
    linarith [abs_nonneg (t 1 - t 3)]
  · have a03 : t 3 - t 0 ≤ |t 0 - t 3| := by linarith [neg_le_abs (t 0 - t 3)]
    have a13 : t 1 - t 3 ≤ |t 1 - t 3| := le_abs_self _
    linarith
  · linarith [abs_nonneg (t 0 - t 3), abs_nonneg (t 1 - t 3)]
  · have a13 : t 1 - t 3 ≤ |t 1 - t 3| := le_abs_self _
    linarith [abs_nonneg (t 0 - t 3)]

/-- `counterexampleGraph` is NOT an `ℓ₁`-graph: its path metric violates the 5-gonal inequality
(`7 > 6`). -/
theorem counterexampleGraph_not_isL1Graph : ¬ IsL1Graph counterexampleGraph := by
  intro hL1
  obtain ⟨m, f, hf⟩ := isL1Graph_iff.mp hL1
  have hsum :
      (counterexampleGraph.dist 0 1 : ℝ) + (counterexampleGraph.dist 2 3 : ℝ) +
        (counterexampleGraph.dist 2 4 : ℝ) + (counterexampleGraph.dist 3 4 : ℝ) ≤
      (counterexampleGraph.dist 0 2 : ℝ) + (counterexampleGraph.dist 0 3 : ℝ) +
        (counterexampleGraph.dist 0 4 : ℝ) + (counterexampleGraph.dist 1 2 : ℝ) +
        (counterexampleGraph.dist 1 3 : ℝ) + (counterexampleGraph.dist 1 4 : ℝ) := by
    simp_rw [hf]
    have h1 : (∑ i : Fin m, |f 0 i - f 1 i|) + (∑ i : Fin m, |f 2 i - f 3 i|) +
        (∑ i : Fin m, |f 2 i - f 4 i|) + (∑ i : Fin m, |f 3 i - f 4 i|) =
        ∑ i : Fin m, (|f 0 i - f 1 i| + |f 2 i - f 3 i| +
          |f 2 i - f 4 i| + |f 3 i - f 4 i|) := by
      simp only [Finset.sum_add_distrib]
    have h2 : (∑ i : Fin m, |f 0 i - f 2 i|) + (∑ i : Fin m, |f 0 i - f 3 i|) +
        (∑ i : Fin m, |f 0 i - f 4 i|) + (∑ i : Fin m, |f 1 i - f 2 i|) +
        (∑ i : Fin m, |f 1 i - f 3 i|) + (∑ i : Fin m, |f 1 i - f 4 i|) =
        ∑ i : Fin m, (|f 0 i - f 2 i| + |f 0 i - f 3 i| + |f 0 i - f 4 i| +
          |f 1 i - f 2 i| + |f 1 i - f 3 i| + |f 1 i - f 4 i|) := by
      simp only [Finset.sum_add_distrib]
    rw [h1, h2]
    exact Finset.sum_le_sum fun i _ ↦ pentagonal_ineq_real (fun v ↦ f v i)
  simp only [counterexampleGraph_dist_eq] at hsum
  have hd01 : ceDist 0 1 = 2 := by decide
  have hd23 : ceDist 2 3 = 1 := by decide
  have hd24 : ceDist 2 4 = 2 := by decide
  have hd34 : ceDist 3 4 = 2 := by decide
  have hd02 : ceDist 0 2 = 1 := by decide
  have hd03 : ceDist 0 3 = 1 := by decide
  have hd04 : ceDist 0 4 = 1 := by decide
  have hd12 : ceDist 1 2 = 1 := by decide
  have hd13 : ceDist 1 3 = 1 := by decide
  have hd14 : ceDist 1 4 = 1 := by decide
  rw [hd01, hd23, hd24, hd34, hd02, hd03, hd04, hd12, hd13, hd14] at hsum
  norm_num at hsum

/-- **Case-2 Refutation of Theorem `\label{lem:lem3}` (`main.tex:314-317, 483`)**:
It is FALSE that a finite connected graph `G` is an `ℓ₁`-graph if and only if every edge half-space
`G(a | b)` is convex. Witnessed unconditionally by `counterexampleGraph` (`K_{2,3} + (2,3)`). -/
theorem refute_l1Graph_characterization :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      (IsL1Graph G ↔ ∀ a b : V, G.Adj a b → IsGraphConvex G (closerSet G a b)) := by
  intro hall
  have hiff := hall counterexampleGraph counterexampleGraph_connected
  exact counterexampleGraph_not_isL1Graph (hiff.mpr counterexampleGraph_all_closerSet_convex)

/-- **Case-2 Refutation of Lemma 11 (`main.tex:546-548`)**:
It is FALSE that convexity of every edge half-space `G(a | b)` implies `G` is an `ℓ₁`-graph. -/
theorem refute_l1Graph_converse :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      (∀ a b : V, G.Adj a b → IsGraphConvex G (closerSet G a b)) → IsL1Graph G := by
  intro hall
  exact counterexampleGraph_not_isL1Graph
    (hall counterexampleGraph counterexampleGraph_connected
      counterexampleGraph_all_closerSet_convex)

/-- **Case-2 Refutation of Lemma `\label{lem:lem4}` (`main.tex:538-543`)**:
It is FALSE that if `G(a | b)` is convex for every edge `(a, b)` of a connected graph `G`, then
`G^{(k)}(a' | b')` is convex for every edge `(a', b')` of the `k`-rescaled graph `G^{(k)}`.

Witness: `G = counterexampleGraph`, `k = 2`, edge `(inl 0, inr (e_{02}, 0))` in `G^{(2)}`, where
vertices `inl 3, inl 4` lie in `G^{(2)}(inl 0 | inr (e_{02}, 0))` (`d(3, 0) = 2 < 3 = d(3, w_{02})`,
`d(4, 0) = 2 < 3 = d(4, w_{02})`), `inl 1` lies on a shortest path between `inl 3` and `inl 4`
(`d(3, 4) = 4 = 2 + 2`), yet `d(1, 0) = 4 > 3 = d(1, w_{02})`. -/
theorem refute_rescaled_closerSet_convex :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), 0 < k → G.Connected →
      (∀ a b : V, G.Adj a b → IsGraphConvex G (closerSet G a b)) →
      ∀ a' b' : RescaledVert G k, (rescaledGraph G k).Adj a' b' →
        IsGraphConvex (rescaledGraph G k) (closerSet (rescaledGraph G k) a' b') := by
  intro hall
  have hconv := hall counterexampleGraph 2 (by norm_num) counterexampleGraph_connected
    counterexampleGraph_all_closerSet_convex
  have h02 : counterexampleGraph.Adj 0 2 := by
    rw [counterexampleGraph_adj_iff]; decide
  let e02 : counterexampleGraph.edgeSet := ⟨s(0, 2), counterexampleGraph.mem_edgeSet.mpr h02⟩
  let w02 : RescaledVert counterexampleGraph 2 := .inr (e02, ⟨0, by norm_num⟩)
  have hsym : s(edgeEnd₁ e02, edgeEnd₂ e02) = s(0, 2) := edgeEnd_sym2 e02
  have hadj : (rescaledGraph counterexampleGraph 2).Adj (.inl 0) w02 := by
    rw [rescaledGraph_adj_inl_inr (by norm_num)]
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨rfl, h1.symm⟩
    · right; exact ⟨rfl, h2.symm⟩
  have hce := (isGraphConvex_iff.mp (hconv (.inl 0) w02 hadj))
  have hd_w (v : Fin 5) :
      (rescaledGraph counterexampleGraph 2).dist (.inl v) w02 =
        min (2 * counterexampleGraph.dist v 0 + 1) (2 * counterexampleGraph.dist v 2 + 1) := by
    rw [rescaledGraph_dist_inl_inr counterexampleGraph_connected (by norm_num)]
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2, min_comm]; rfl
  have h3_mem : (.inl 3 : RescaledVert counterexampleGraph 2) ∈
      closerSet (rescaledGraph counterexampleGraph 2) (.inl 0) w02 := by
    rw [mem_closerSet, rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
      hd_w 3, counterexampleGraph_dist_eq, counterexampleGraph_dist_eq]
    decide
  have h4_mem : (.inl 4 : RescaledVert counterexampleGraph 2) ∈
      closerSet (rescaledGraph counterexampleGraph 2) (.inl 0) w02 := by
    rw [mem_closerSet, rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
      hd_w 4, counterexampleGraph_dist_eq, counterexampleGraph_dist_eq]
    decide
  have hgeod : (rescaledGraph counterexampleGraph 2).dist (.inl 3) (.inl 4) =
      (rescaledGraph counterexampleGraph 2).dist (.inl 3) (.inl 1) +
        (rescaledGraph counterexampleGraph 2).dist (.inl 1) (.inl 4) := by
    rw [rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
      rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
      rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
      counterexampleGraph_dist_eq, counterexampleGraph_dist_eq, counterexampleGraph_dist_eq]
    decide
  have h1_mem := hce h3_mem h4_mem hgeod
  rw [mem_closerSet, rescaledGraph_dist_inl counterexampleGraph_connected (by norm_num),
    hd_w 1, counterexampleGraph_dist_eq, counterexampleGraph_dist_eq] at h1_mem
  have hcontra : ¬ (2 * ceDist 1 0 < min (2 * ceDist 1 0 + 1) (2 * ceDist 1 2 + 1)) := by decide
  exact hcontra h1_mem

end Papers.arxiv_1810_12808
