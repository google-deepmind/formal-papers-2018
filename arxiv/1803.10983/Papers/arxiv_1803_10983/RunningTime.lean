module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.Defs
public import Papers.arxiv_1803_10983.CrossingRemoval
public import Papers.arxiv_1803_10983.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running Time Analysis (Theorem 2)

This module formalizes the algorithmic running-time analysis of Section 3.4 (`Running time`) of
Dahn, Kriege, and Mutzel (arXiv:1803.10983):

- `planarCallCount` and `planarCallCount_le_three_pow`: exact count of planar Max-Cut subroutine
  calls made by Algorithm 1, bounded between `1` and `3 ^ E.crossings.card`.
- `algoWork` and `recurrenceTime`: exact total work of Algorithm 1 under a planar subroutine time
  bound `T_p(n)` and per-node step cost `C * (k + n + m)`.
- `recurrenceTime_eq_geom_sum`: exact geometric-series expansion (`main.tex` line 629).
- `theorem2_work_bound`: simplification via the unconditionally proved Pach–Tóth (1997) bounds
  `m ≤ 4n - 8` and `k ≤ 2n - 4` to `≤ 3^k * (T_p(n) + 7 * C * n)`.
- `theorem2_parametric_time`: Theorem 2 (`\label{theo:time_calc_mc_kap}`), `O(3^k * T_p(n))`.
- `theorem2_shih_liers_time`: Theorem 2 concrete instantiation, `O(3^k * n^{3/2} * log n)`.
- `theorem3_fpt_algorithmic`: algorithmic FPT separation `f(k) * (n + 1)^(max d 1)`.

## References

* C. Dahn, N. M. Kriege, P. Mutzel, *A Fixed-Parameter Algorithm for the Max-Cut Problem on
  Embedded 1-Planar Graphs*, arXiv:1803.10983, IWOCA 2018, LNCS 10979, pp. 141–152, Section 3.4.
* J. Pach, G. Tóth, *Graphs drawn with few crossings per edge*, Combinatorica 17 (1997), 427–439.
* W.-K. Shih, S. Wu, Y. S. Kuo, *Unifying maximum cut and minimum cut of a planar graph*,
  IEEE Trans. Computers 39(5) (1990), 694–697.
* F. Liers, G. Pardella, *A simple max-cut algorithm for planar graphs*, Proc. CTW 2009.
-/

public section

namespace Papers.arxiv_1803_10983

section Theorem2

universe u

/-- Exact number of planar Max-Cut subroutine calls made by Algorithm 1 (`maxCutAlgo`) on `(G, E)`,
tracing the identical crossing choice and recursion tree. -/
noncomputable def planarCallCount {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) : ℕ :=
  let rec go : ∀ (k : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (H : WeightedGraph W R) (EH : OnePlanarEmbedding H.graph),
      EH.crossings.card ≤ k → ℕ
    | 0, _, _, _, _, _, _ => 1
    | k + 1, _, _, _, H, EH, hk =>
        if h0 : EH.crossings = ∅ then 1
        else
          let _ : DecidableRel H.graph.Adj := Classical.decRel H.graph.Adj
          let hne : EH.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
          let q := pickCrossingEndpoints EH hne
          let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
          let hχ : s(s(v, y), s(w, z)) ∈ EH.crossings := q.2
          let hχ_wy : s(s(w, z), s(y, v)) ∈ EH.crossings := by
            rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
          let hχ_yz : s(s(y, v), s(z, w)) ∈ EH.crossings := by
            rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
          let c₁ := contractEmbedding EH hχ_wy
          let c₂ := contractEmbedding EH hχ_yz
          let E₁ := c₁.2.choose
          let E₂ := c₂.2.choose
          let E₃ := deleteEdgeEmbedding EH hχ
          have hk₁ : E₁.crossings.card ≤ k := by
            have hlt : E₁.crossings.card < EH.crossings.card := by
              rw [c₁.2.choose_spec]
              exact card_updateCrossings_lt H.graph c₁.1 hχ_wy
                (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _,
                  Sym2.mem_mk_left _ _⟩)
                (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _,
                  Sym2.mem_mk_left _ _⟩)
            omega
          have hk₂ : E₂.crossings.card ≤ k := by
            have hlt : E₂.crossings.card < EH.crossings.card := by
              rw [c₂.2.choose_spec]
              exact card_updateCrossings_lt H.graph c₂.1 hχ_yz
                (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _,
                  Sym2.mem_mk_left _ _⟩)
                (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _,
                  Sym2.mem_mk_left _ _⟩)
            omega
          have hk₃ : E₃.crossings.card ≤ k := by
            have hcard : E₃.crossings.card = EH.crossings.card - 1 := by
              rw [deleteEdgeEmbedding_crossings]
              exact Finset.card_erase_of_mem hχ
            have hpos : 0 < EH.crossings.card := Finset.card_pos.mpr hne
            omega
          go k (H.contract w y c₁.1) E₁ hk₁ +
            go k (H.contract y z c₂.1) E₂ hk₂ +
            go k (H.deleteEdge w z) E₃ hk₃
  go E.crossings.card G E le_rfl

private theorem planarCallCount_go_le {R : Type*} [AddCommMonoid R] :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
      (E : OnePlanarEmbedding G.graph) (hk : E.crossings.card ≤ k),
      1 ≤ planarCallCount.go k G E hk ∧ planarCallCount.go k G E hk ≤ 3 ^ k := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G E hk
    simp [planarCallCount.go]
  | succ k ih =>
    intro V _ _ G E hk
    unfold planarCallCount.go
    split_ifs with h0
    · exact ⟨le_rfl, Nat.one_le_pow _ _ (by decide)⟩
    · classical
      let hne : E.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      let q := pickCrossingEndpoints E hne
      let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
      let hχ : s(s(v, y), s(w, z)) ∈ E.crossings := q.2
      let hχ_wy : s(s(w, z), s(y, v)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
      let hχ_yz : s(s(y, v), s(z, w)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
      let c₁ := contractEmbedding (G := G.graph) E hχ_wy
      let c₂ := contractEmbedding (G := G.graph) E hχ_yz
      let E₁ := c₁.2.choose
      let E₂ := c₂.2.choose
      let E₃ := deleteEdgeEmbedding E hχ
      have hk₁ : E₁.crossings.card ≤ k := by
        have hlt : E₁.crossings.card < E.crossings.card := by
          rw [c₁.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₁.1 hχ_wy
            (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₂ : E₂.crossings.card ≤ k := by
        have hlt : E₂.crossings.card < E.crossings.card := by
          rw [c₂.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₂.1 hχ_yz
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₃ : E₃.crossings.card ≤ k := by
        have hcard : E₃.crossings.card = E.crossings.card - 1 := by
          rw [deleteEdgeEmbedding_crossings]
          exact Finset.card_erase_of_mem hχ
        have hpos : 0 < E.crossings.card := Finset.card_pos.mpr hne
        omega
      have h1 := ih (G.contract w y c₁.1) E₁ hk₁
      have h2 := ih (G.contract y z c₂.1) E₂ hk₂
      have h3 := ih (G.deleteEdge w z) E₃ hk₃
      have hpow : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by ring
      change 1 ≤ planarCallCount.go k (G.contract w y c₁.1) E₁ hk₁ +
          planarCallCount.go k (G.contract y z c₂.1) E₂ hk₂ +
          planarCallCount.go k (G.deleteEdge w z) E₃ hk₃ ∧
        planarCallCount.go k (G.contract w y c₁.1) E₁ hk₁ +
          planarCallCount.go k (G.contract y z c₂.1) E₂ hk₂ +
          planarCallCount.go k (G.deleteEdge w z) E₃ hk₃ ≤ 3 ^ (k + 1)
      exact ⟨by omega, by rw [hpow]; omega⟩

/-- Algorithm 1 makes at least `1` and at most `3 ^ k` calls to the planar Max-Cut subroutine,
where `k = E.crossings.card`. -/
theorem planarCallCount_le_three_pow {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) :
    1 ≤ planarCallCount G E ∧ planarCallCount G E ≤ 3 ^ E.crossings.card :=
  planarCallCount_go_le E.crossings.card G E le_rfl

/-- Total algorithmic work of Algorithm 1 on `(G, E)` given a planar Max-Cut subroutine cost
`T_p : ℕ → ℕ` (a function of vertex count) and a per-node branching overhead constant `C : ℕ`
charging `C * (k + n + m)` for `Update`, `G / wy`, `G / yz`, `G - e_{wz}`, and `Split`
(`main.tex` lines 625–628). -/
noncomputable def algoWork (T_p : ℕ → ℕ) (C : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    {R : Type*} [AddCommMonoid R] (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) : ℕ :=
  let rec go : ∀ (k : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (H : WeightedGraph W R) (EH : OnePlanarEmbedding H.graph),
      EH.crossings.card ≤ k → ℕ
    | 0, W, _, _, _, _, _ => T_p (Fintype.card W)
    | k + 1, W, _, _, H, EH, hk =>
        if h0 : EH.crossings = ∅ then T_p (Fintype.card W)
        else
          let _ : DecidableRel H.graph.Adj := Classical.decRel H.graph.Adj
          let hne : EH.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
          let q := pickCrossingEndpoints EH hne
          let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
          let hχ : s(s(v, y), s(w, z)) ∈ EH.crossings := q.2
          let hχ_wy : s(s(w, z), s(y, v)) ∈ EH.crossings := by
            rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
          let hχ_yz : s(s(y, v), s(z, w)) ∈ EH.crossings := by
            rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
          let c₁ := contractEmbedding EH hχ_wy
          let c₂ := contractEmbedding EH hχ_yz
          let E₁ := c₁.2.choose
          let E₂ := c₂.2.choose
          let E₃ := deleteEdgeEmbedding EH hχ
          have hk₁ : E₁.crossings.card ≤ k := by
            have hlt : E₁.crossings.card < EH.crossings.card := by
              rw [c₁.2.choose_spec]
              exact card_updateCrossings_lt H.graph c₁.1 hχ_wy
                (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _,
                  Sym2.mem_mk_left _ _⟩)
                (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _,
                  Sym2.mem_mk_left _ _⟩)
            omega
          have hk₂ : E₂.crossings.card ≤ k := by
            have hlt : E₂.crossings.card < EH.crossings.card := by
              rw [c₂.2.choose_spec]
              exact card_updateCrossings_lt H.graph c₂.1 hχ_yz
                (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _,
                  Sym2.mem_mk_left _ _⟩)
                (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _,
                  Sym2.mem_mk_left _ _⟩)
            omega
          have hk₃ : E₃.crossings.card ≤ k := by
            have hcard : E₃.crossings.card = EH.crossings.card - 1 := by
              rw [deleteEdgeEmbedding_crossings]
              exact Finset.card_erase_of_mem hχ
            have hpos : 0 < EH.crossings.card := Finset.card_pos.mpr hne
            omega
          go k (H.contract w y c₁.1) E₁ hk₁ +
            go k (H.contract y z c₂.1) E₂ hk₂ +
            go k (H.deleteEdge w z) E₃ hk₃ +
            C * (EH.crossings.card + Fintype.card W + H.graph.edgeFinset.card)
  go E.crossings.card G E le_rfl

/-- Exact worst-case recurrence `T(k, n) = 3 * T(k - 1, n) + C * (k + n + m)` with base
`T(0, n) = T_p(n)` from `main.tex` lines 624–628. -/
@[expose]
def recurrenceTime (T_p : ℕ → ℕ) (C n m : ℕ) : ℕ → ℕ
  | 0 => T_p n
  | k + 1 => 3 * recurrenceTime T_p C n m k + C * ((k + 1) + n + m)

/-- Closed-form geometric-series identity (`main.tex` line 629):
`T(k, n) = 3^k * (T_p(n) + ∑_{i=0}^{k-1} 3^{-(i+1)} * C * (i + 1 + n + m))`. -/
theorem recurrenceTime_eq_geom_sum (T_p : ℕ → ℕ) (C n m k : ℕ) :
    (recurrenceTime T_p C n m k : ℝ) =
      (3 : ℝ) ^ k *
        ((T_p n : ℝ) + ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * (C * ((i + 1) + n + m))) := by
  induction k with
  | zero => simp [recurrenceTime]
  | succ k ih =>
    simp only [recurrenceTime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih,
      Finset.sum_range_succ]
    have hinv : (3 : ℝ) ^ (k + 1) * (3 : ℝ)⁻¹ ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
    calc
      3 * ((3 : ℝ) ^ k *
            ((T_p n : ℝ) + ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * (C * ((i + 1) + n + m)))) +
          (C : ℝ) * (((k : ℝ) + 1) + n + m)
        = (3 : ℝ) ^ (k + 1) *
            ((T_p n : ℝ) + ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * (C * ((i + 1) + n + m))) +
          ((3 : ℝ) ^ (k + 1) * (3 : ℝ)⁻¹ ^ (k + 1)) * ((C : ℝ) * (((k : ℝ) + 1) + n + m)) := by
            rw [hinv, one_mul, hpow]; ring
      _ = (3 : ℝ) ^ (k + 1) *
            ((T_p n : ℝ) +
              (∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * (C * ((i + 1) + n + m)) +
                (3 : ℝ)⁻¹ ^ (k + 1) * (C * (((k : ℝ) + 1) + n + m)))) := by ring

/-- Exact geometric-series sum `∑_{i=0}^{k-1} (1/3)^{i+1} = (1 - (1/3)^k) / 2 < 1 / 2 < 1`. -/
private theorem geom_sum_inv_three_lt_one (k : ℕ) :
    ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) < 1 := by
  have hclosed : ∀ j : ℕ,
      ∑ i ∈ Finset.range j, (3 : ℝ)⁻¹ ^ (i + 1) = (1 - (3 : ℝ)⁻¹ ^ j) / 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed]
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ k := by positivity
  linarith

private theorem edgeFinset_card_contractSimpleGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b)
    [DecidableRel (contractSimpleGraph G a b hab).Adj] :
    (contractSimpleGraph G a b hab).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  have hsub : (contractSimpleGraph G a b hab).edgeFinset ⊆
      G.edgeFinset.image (Sym2.map (contractMap a b hab)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet, contractSimpleGraph_adj_iff] at he
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := he
    exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem edgeFinset_card_deleteEdges_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set (Sym2 V))
    [DecidableRel (G.deleteEdges s).Adj] :
    (G.deleteEdges s).edgeFinset.card ≤ G.edgeFinset.card := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at he
  exact SimpleGraph.mem_edgeFinset.mpr he.1

private theorem recurrenceTime_mono_n_m (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C : ℕ) :
    ∀ k {n₁ n₂ m₁ m₂ : ℕ}, n₁ ≤ n₂ → m₁ ≤ m₂ →
      recurrenceTime T_p C n₁ m₁ k ≤ recurrenceTime T_p C n₂ m₂ k := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hn _; exact hmono hn
  | succ k ih =>
    intro n₁ n₂ m₁ m₂ hn hm
    simp only [recurrenceTime]
    have h1 := ih hn hm
    have h2 : C * (k + 1 + n₁ + m₁) ≤ C * (k + 1 + n₂ + m₂) := Nat.mul_le_mul_left C (by omega)
    omega

private theorem algoWork_go_le_recurrenceTime (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C : ℕ)
    {R : Type*} [AddCommMonoid R] :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
      (E : OnePlanarEmbedding G.graph) (hk : E.crossings.card ≤ k),
      algoWork.go T_p C k G E hk ≤
        recurrenceTime T_p C (Fintype.card V) G.graph.edgeSet.ncard k := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G E hk
    simp [algoWork.go, recurrenceTime]
  | succ k ih =>
    intro V _ _ G E hk
    classical
    unfold algoWork.go
    split_ifs with h0
    · have hbase : T_p (Fintype.card V) ≤
          recurrenceTime T_p C (Fintype.card V) G.graph.edgeSet.ncard k := by
        clear h0 ih hk E
        induction k with
        | zero => exact le_rfl
        | succ j ihj =>
          simp only [recurrenceTime]
          omega
      simp only [recurrenceTime]
      omega
    · let hne : E.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      let q := pickCrossingEndpoints E hne
      let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
      let hχ : s(s(v, y), s(w, z)) ∈ E.crossings := q.2
      let hχ_wy : s(s(w, z), s(y, v)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
      let hχ_yz : s(s(y, v), s(z, w)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
      let c₁ := @contractEmbedding V _ _ G.graph (Classical.decRel G.graph.Adj) E _ _ _ _ hχ_wy
      let c₂ := @contractEmbedding V _ _ G.graph (Classical.decRel G.graph.Adj) E _ _ _ _ hχ_yz
      let E₁ := c₁.2.choose
      let E₂ := c₂.2.choose
      let E₃ := deleteEdgeEmbedding E hχ
      have hk₁ : E₁.crossings.card ≤ k := by
        have hlt : E₁.crossings.card < E.crossings.card := by
          rw [c₁.2.choose_spec]
          exact @card_updateCrossings_lt V _ G.graph (Classical.decRel G.graph.Adj)
            E.crossings w y c₁.1 _ hχ_wy
            (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₂ : E₂.crossings.card ≤ k := by
        have hlt : E₂.crossings.card < E.crossings.card := by
          rw [c₂.2.choose_spec]
          exact @card_updateCrossings_lt V _ G.graph (Classical.decRel G.graph.Adj)
            E.crossings y z c₂.1 _ hχ_yz
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₃ : E₃.crossings.card ≤ k := by
        have hcard : E₃.crossings.card = E.crossings.card - 1 := by
          rw [deleteEdgeEmbedding_crossings]
          exact Finset.card_erase_of_mem hχ
        have hpos : 0 < E.crossings.card := Finset.card_pos.mpr hne
        omega
      have hcard_c₁ : Fintype.card (ContractVert V y) ≤ Fintype.card V :=
        Fintype.card_subtype_le (fun u : V ↦ u ≠ y)
      have hcard_c₂ : Fintype.card (ContractVert V z) ≤ Fintype.card V :=
        Fintype.card_subtype_le (fun u : V ↦ u ≠ z)
      have hncard_eq : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          H.edgeSet.ncard = H.edgeFinset.card := fun H _ ↦ by
        rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
      have hedge_c₁ : (contractSimpleGraph G.graph w y c₁.1).edgeSet.ncard ≤
          G.graph.edgeSet.ncard := by
        rw [hncard_eq, hncard_eq]
        exact edgeFinset_card_contractSimpleGraph_le G.graph c₁.1
      have hedge_c₂ : (contractSimpleGraph G.graph y z c₂.1).edgeSet.ncard ≤
          G.graph.edgeSet.ncard := by
        rw [hncard_eq, hncard_eq]
        exact edgeFinset_card_contractSimpleGraph_le G.graph c₂.1
      have hedge_d : (G.deleteEdge w z).graph.edgeSet.ncard ≤ G.graph.edgeSet.ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rw [WeightedGraph.deleteEdge_graph, SimpleGraph.edgeSet_deleteEdges]
        exact Set.sdiff_subset
      have h1 := (ih (G.contract w y c₁.1) E₁ hk₁).trans
        (recurrenceTime_mono_n_m T_p hmono C k hcard_c₁ hedge_c₁)
      have h2 := (ih (G.contract y z c₂.1) E₂ hk₂).trans
        (recurrenceTime_mono_n_m T_p hmono C k hcard_c₂ hedge_c₂)
      have h3 := (ih (G.deleteEdge w z) E₃ hk₃).trans
        (recurrenceTime_mono_n_m T_p hmono C k le_rfl hedge_d)
      have hedge_card_eq :
          (@SimpleGraph.edgeFinset V G.graph
            (@SimpleGraph.fintypeEdgeSet V G.graph _ (Classical.decRel G.graph.Adj))).card =
            G.graph.edgeSet.ncard :=
        (@hncard_eq V _ G.graph (Classical.decRel G.graph.Adj)).symm
      have hstep : C * (E.crossings.card + Fintype.card V +
            (@SimpleGraph.edgeFinset V G.graph
              (@SimpleGraph.fintypeEdgeSet V G.graph _ (Classical.decRel G.graph.Adj))).card) ≤
          C * (k + 1 + Fintype.card V + G.graph.edgeSet.ncard) := by
        rw [hedge_card_eq]
        exact Nat.mul_le_mul_left C (by omega)
      change algoWork.go T_p C k (G.contract w y c₁.1) E₁ hk₁ +
          algoWork.go T_p C k (G.contract y z c₂.1) E₂ hk₂ +
          algoWork.go T_p C k (G.deleteEdge w z) E₃ hk₃ +
          C * (E.crossings.card + Fintype.card V +
            (@SimpleGraph.edgeFinset V G.graph
              (@SimpleGraph.fintypeEdgeSet V G.graph _ (Classical.decRel G.graph.Adj))).card) ≤ _
      simp only [recurrenceTime]
      omega

/-- **Theorem 2 work bound (`main.tex` line 630)**:
combining the exact geometric-series expansion of `algoWork` with the proved Pach–Tóth bounds
`m ≤ 4n - 8` (`onePlanarEmbedding_edge_bound`) and `k ≤ 2n - 4`
(`onePlanarEmbedding_crossing_bound`), Algorithm 1 takes total work at most
`3^k * (T_p(n) + 7 * C * n)` on every embedded `1`-planar graph with `n ≥ 3` vertices and `k`
crossings. -/
theorem theorem2_work_bound {V : Type u} [Fintype V] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C : ℕ)
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) (hV : 3 ≤ Fintype.card V) :
    (algoWork T_p C G E : ℝ) ≤
      (3 : ℝ) ^ E.crossings.card *
        ((T_p (Fintype.card V) : ℝ) + (7 * C : ℝ) * Fintype.card V) := by
  classical
  set n := Fintype.card V
  set m := G.graph.edgeSet.ncard
  set k := E.crossings.card
  have hle_rec : (algoWork T_p C G E : ℝ) ≤ (recurrenceTime T_p C n m k : ℝ) := by
    exact_mod_cast algoWork_go_le_recurrenceTime T_p hmono C k G E le_rfl
  have hV_nat : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hm_bound : m + 8 ≤ 4 * n := by
    have hpt := onePlanarEmbedding_edge_bound E hV_nat
    rwa [Nat.card_eq_fintype_card] at hpt
  have hk_bound : k + 4 ≤ 2 * n := by
    have hcr := (onePlanarEmbedding_crossing_bound E).2 hV_nat
    simpa [Nat.card_eq_fintype_card] using hcr.2
  have hsum_bound :
      ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * ((C : ℝ) * ((i + 1) + n + m)) ≤
        (7 * C : ℝ) * n := by
    have hterm : ∀ i ∈ Finset.range k,
        (3 : ℝ)⁻¹ ^ (i + 1) * ((C : ℝ) * ((i + 1) + n + m)) ≤
          (3 : ℝ)⁻¹ ^ (i + 1) * ((7 * C : ℝ) * n) := by
      intro i hi
      have hik : i + 1 ≤ k := Finset.mem_range.mp hi
      have hlin : ((i + 1 : ℕ) : ℝ) + n + m ≤ 7 * (n : ℝ) := by
        exact_mod_cast (show i + 1 + n + m ≤ 7 * n by omega)
      have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hinv : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (i + 1) := by positivity
      calc
        (3 : ℝ)⁻¹ ^ (i + 1) * ((C : ℝ) * ((i + 1) + n + m))
          ≤ (3 : ℝ)⁻¹ ^ (i + 1) * ((C : ℝ) * (7 * (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hinv
            have : ((i : ℝ) + 1 + n + m) ≤ 7 * (n : ℝ) := by simpa using hlin
            exact mul_le_mul_of_nonneg_left this hC
        _ = (3 : ℝ)⁻¹ ^ (i + 1) * ((7 * C : ℝ) * n) := by ring
    calc
      ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * ((C : ℝ) * ((i + 1) + n + m))
        ≤ ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * ((7 * C : ℝ) * n) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1)) * ((7 * C : ℝ) * n) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ((7 * C : ℝ) * n) :=
          mul_le_mul_of_nonneg_right (geom_sum_inv_three_lt_one k).le (by positivity)
      _ = (7 * C : ℝ) * n := one_mul _
  calc
    (algoWork T_p C G E : ℝ)
      ≤ (recurrenceTime T_p C n m k : ℝ) := hle_rec
    _ = (3 : ℝ) ^ k *
          ((T_p n : ℝ) + ∑ i ∈ Finset.range k, (3 : ℝ)⁻¹ ^ (i + 1) * (C * ((i + 1) + n + m))) :=
        recurrenceTime_eq_geom_sum T_p C n m k
    _ ≤ (3 : ℝ) ^ k * ((T_p n : ℝ) + (7 * C : ℝ) * n) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_bound) (by positivity)

/-- **Theorem 2, parametric bound** (`\label{theo:time_calc_mc_kap}`, `main.tex` lines 618–633):
if the planar Max-Cut subroutine running time `T_p` is monotone and at least linear
(`n ≤ A * T_p(n)` for `n ≥ 3`), then Algorithm 1 runs in time `O(3^k * T_p(n))` with explicit
constant `1 + 7 * C * A`. -/
theorem theorem2_parametric_time {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C : ℕ) {A : ℝ}
    (hlin : ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ A * (T_p n : ℝ))
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) (hV : 3 ≤ Fintype.card V) :
    (algoWork T_p C G E : ℝ) ≤
      (1 + 7 * (C : ℝ) * A) * ((3 : ℝ) ^ E.crossings.card * (T_p (Fintype.card V) : ℝ)) := by
  have hw := theorem2_work_bound T_p hmono C G E hV
  have hn := hlin (Fintype.card V) hV
  have hC : (0 : ℝ) ≤ 7 * C := by positivity
  have h1 : (T_p (Fintype.card V) : ℝ) + (7 * C : ℝ) * Fintype.card V ≤
      (1 + 7 * (C : ℝ) * A) * (T_p (Fintype.card V) : ℝ) := by
    nlinarith
  calc
    (algoWork T_p C G E : ℝ)
      ≤ (3 : ℝ) ^ E.crossings.card *
          ((T_p (Fintype.card V) : ℝ) + (7 * C : ℝ) * Fintype.card V) := hw
    _ ≤ (3 : ℝ) ^ E.crossings.card * ((1 + 7 * (C : ℝ) * A) * (T_p (Fintype.card V) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + 7 * (C : ℝ) * A) * ((3 : ℝ) ^ E.crossings.card * (T_p (Fintype.card V) : ℝ)) := by
        ring

/-- **Theorem 2, concrete Shih–Wu–Kuo / Liers–Pardella bound** (`\label{theo:time_calc_mc_kap}`,
`main.tex` line 620): using any monotone planar Max-Cut algorithm running in time
`T_p(n) ≤ D * n^{3/2} * log n` (as in Shih–Wu–Kuo 1990 and Liers–Pardella 2009), Algorithm 1 runs
in time `O(3^k * n^{3/2} * log n)` with explicit constant `D + 7 * C`. -/
theorem theorem2_shih_liers_time {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C : ℕ) {D : ℝ}
    (hplanar : ∀ n : ℕ, 3 ≤ n → (T_p n : ℝ) ≤ D * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n)
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) (hV : 3 ≤ Fintype.card V) :
    (algoWork T_p C G E : ℝ) ≤
      (D + 7 * (C : ℝ)) *
        ((3 : ℝ) ^ E.crossings.card * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
          Real.log (Fintype.card V))) := by
  set n := Fintype.card V
  have hw := theorem2_work_bound T_p hmono C G E hV
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hV
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log n := by
    have hexp : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlog
  have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n :=
        mul_le_mul hrpow hlog1 (by positivity) (by positivity)
  have hTp := hplanar n hV
  have hC : (0 : ℝ) ≤ 7 * (C : ℝ) := by positivity
  have hcomb : (T_p n : ℝ) + (7 * C : ℝ) * n ≤
      (D + 7 * (C : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log n) := by
    nlinarith
  calc
    (algoWork T_p C G E : ℝ)
      ≤ (3 : ℝ) ^ E.crossings.card * ((T_p n : ℝ) + (7 * C : ℝ) * n) := hw
    _ ≤ (3 : ℝ) ^ E.crossings.card *
          ((D + 7 * (C : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log n)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (D + 7 * (C : ℝ)) *
          ((3 : ℝ) ^ E.crossings.card * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log n)) := by ring

/-- Algorithmic FPT corollary (`main.tex` lines 635–636): whenever `T_p(n) ≤ C_p * (n + 1)^d`,
`algoWork T_p C G E` separates into `f(k) * (n + 1)^(max d 1)` with
`f(k) = (C_p + 7 * C) * 3^k`. -/
theorem theorem3_fpt_algorithmic {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (T_p : ℕ → ℕ) (hmono : Monotone T_p) (C C_p d : ℕ)
    (hpoly : ∀ n : ℕ, T_p n ≤ C_p * (n + 1) ^ d)
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) (hV : 3 ≤ Fintype.card V) :
    (algoWork T_p C G E : ℝ) ≤
      (((C_p + 7 * C : ℕ) : ℝ) * (3 : ℝ) ^ E.crossings.card) *
        ((Fintype.card V + 1 : ℕ) : ℝ) ^ max d 1 := by
  set n := Fintype.card V
  have hw := theorem2_work_bound T_p hmono C G E hV
  have hbase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hTp_r : (T_p n : ℝ) ≤ (C_p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ max d 1 := by
    have h1 : (T_p n : ℝ) ≤ (C_p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hpoly n
    have h2 : ((n + 1 : ℕ) : ℝ) ^ d ≤ ((n + 1 : ℕ) : ℝ) ^ max d 1 :=
      pow_le_pow_right₀ hbase (le_max_left d 1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C_p))
  have hn_r : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ max d 1 := by
    calc
      (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 1 := by rw [pow_one]; push_cast; linarith
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ max d 1 := pow_le_pow_right₀ hbase (le_max_right d 1)
  have hcomb : (T_p n : ℝ) + (7 * C : ℝ) * n ≤
      ((C_p + 7 * C : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ max d 1 := by
    push_cast at hTp_r hn_r ⊢
    nlinarith [show (0 : ℝ) ≤ 7 * (C : ℝ) by positivity]
  calc
    (algoWork T_p C G E : ℝ)
      ≤ (3 : ℝ) ^ E.crossings.card * ((T_p n : ℝ) + (7 * C : ℝ) * n) := hw
    _ ≤ (3 : ℝ) ^ E.crossings.card *
          (((C_p + 7 * C : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ max d 1) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (((C_p + 7 * C : ℕ) : ℝ) * (3 : ℝ) ^ E.crossings.card) *
          ((n + 1 : ℕ) : ℝ) ^ max d 1 := by ring

end Theorem2

end Papers.arxiv_1803_10983
