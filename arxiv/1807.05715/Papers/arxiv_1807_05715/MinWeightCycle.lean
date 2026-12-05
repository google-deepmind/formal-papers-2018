module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Bortolussi, Zeger Hoogeboom,
   Frank W. Takes, "Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency
   Market Networks", arXiv:1807.05715, https://arxiv.org/abs/1807.05715. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall
public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_1807_05715.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Minimum Weight Cycles, Modified Floyd–Warshall, and Tripartite Triangle Reduction

Formalizes the algorithmic graph reductions of Bortolussi, Hoogeboom, and Takes
(`arXiv:1807.05715`), building directly on `Cslib.Algorithms.ShortestPaths` and
`Cslib.Query.floydWarshall`:

1. **Modified Floyd–Warshall baseline (`main.tex:148-152`)**: initializing the distance matrix
   with diagonal `∞` (instead of `0`), running `Cslib.Algorithms.ShortestPaths.fwStep` over all
   pivots, and taking `min_v D[v, v]` computes the exact minimum weight of a nonempty cycle in
   `n^3` additions and `n^3` comparisons (`O(n^3)`).
2. **APSP reduction (`main.tex:161`)**: proves the exact identity
   `minCycleWeight W = min_{u, v} (D[v, u] + W[u, v])` for an exact shortest-distance matrix
   `D`, and provides a concrete counterexample to the literal `D[u, v] + w(u, v)` index order
   and `d ≤ D` inequality printed at `main.tex:161`.
3. **Distance product (`main.tex:321-323`)**: proves that `(1 + W) * (1 + W)` computes at-most-2
   hop distances using `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_le` and
   `exists_walk_of_one_add_pow`, and documents the literal `a_{uk} + b_{vk}` typo at `main.tex:322`.
4. **Tripartite undirected graph `G'` and critical-edge reduction (`main.tex:304-335`)**:
   constructs the undirected tripartite `SimpleGraph (Fin 3 × V)` on copies `V^1, V^2, V^3`,
   proves that every triangle in `G'` corresponds to a nonempty cycle in `G`, proves the
   Roditty–Vassilevska Williams critical-edge lemma, and proves that minimum triangle weight in
   `G'` equals minimum cycle weight in `G` both for exact APSP and for any sound matrix `D`
   exact up to half the minimum cycle weight.

## Main definitions

- `Papers.arxiv_1807_05715.IsMinCycleWeight`
- `Papers.arxiv_1807_05715.floydWarshallCycle` and `floydWarshallCycleQuery`
- `Papers.arxiv_1807_05715.tripartiteCycleGraph`, `IsTripartiteTriangle`,
  `triangleWeight`, and `minTriangleWeight`

## Main results

- `Papers.arxiv_1807_05715.isMinCycleWeight_floydWarshallCycle`
- `Papers.arxiv_1807_05715.cost_floydWarshallCycleQuery` and
  `Papers.arxiv_1807_05715.isMinCycleWeight_floydWarshallCycleQuery`
- `Papers.arxiv_1807_05715.isMinCycleWeight_of_isShortestDistances` and
  `Papers.arxiv_1807_05715.apsp_formula_literal_counterexample`
- `Papers.arxiv_1807_05715.two_hop_distance_product` and
  `Papers.arxiv_1807_05715.distance_product_transpose_typo_counterexample`
- `Papers.arxiv_1807_05715.exists_critical_edge`
- `Papers.arxiv_1807_05715.isMinCycleWeight_minTriangleWeight`
- `Papers.arxiv_1807_05715.isMinCycleWeight_minTriangleWeight_of_half_exact`
-/

public section

open Cslib Cslib.Algorithms.ShortestPaths Cslib.Query MinTropical

namespace Papers.arxiv_1807_05715

universe u

/-! ### Minimum Nonempty Cycle Weight & Cycle Shortening -/

section MinCycleBasics

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- `m` is the minimum weight of a nonempty closed walk (cycle) in `W` (`main.tex:143`):
the greatest lower bound of `walkWeight W v l` over all nonempty `l` with `l.getLastD v = v`. -/
def IsMinCycleWeight (W : Matrix V V (MinTropical R)) (m : MinTropical R) : Prop :=
  IsGLB {x | ∃ (v : V) (l : List V), l ≠ [] ∧ l.getLastD v = v ∧ walkWeight W v l = x} m

/-- Minimum cycle weight is unique. -/
theorem IsMinCycleWeight.unique {W : Matrix V V (MinTropical R)} {m₁ m₂ : MinTropical R}
    (h₁ : IsMinCycleWeight W m₁) (h₂ : IsMinCycleWeight W m₂) : m₁ = m₂ :=
  IsGLB.unique h₁ h₂

/-- Splitting a list with a repeated element into prefix, nonempty closed subwalk, and suffix. -/
private theorem exists_closed_split_of_not_nodup :
    ∀ (i : V) (l : List V), ¬ l.Nodup →
      ∃ (u : V) (p c s : List V), l = p ++ c ++ s ∧ p.getLastD i = u ∧
        p ≠ [] ∧ c ≠ [] ∧ c.getLastD u = u
  | _, [], h => absurd List.nodup_nil h
  | i, a :: rest, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ rest
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      refine ⟨a, [a], s ++ [a], t, by simp [List.append_assoc], rfl, by simp, by simp, ?_⟩
      rw [List.getLastD_append]
      rfl
    · obtain ⟨u, p, c, s, rfl, hp, _, hc, hcu⟩ :=
        exists_closed_split_of_not_nodup a rest (fun hn ↦ h ⟨ha, hn⟩)
      exact ⟨u, a :: p, c, s, rfl, by rw [List.getLastD_cons, hp], List.cons_ne_nil _ _, hc, hcu⟩

private theorem walkWeight_closed_split {W : Matrix V V (MinTropical R)} {i u : V}
    {p c s : List V} (hp : p.getLastD i = u) (hcu : c.getLastD u = u) :
    walkWeight W i (p ++ c ++ s) = walkWeight W i (p ++ s) * walkWeight W u c := by
  rw [walkWeight_append, walkWeight_append, List.getLastD_append, hp, hcu, walkWeight_append, hp]
  exact mul_right_comm _ _ _

private theorem getLastD_closed_split {i u : V} {p c s : List V} (hp : p.getLastD i = u)
    (hcu : c.getLastD u = u) : (p ++ c ++ s).getLastD i = (p ++ s).getLastD i := by
  rw [List.getLastD_append, List.getLastD_append, List.getLastD_append, hp, hcu]

/-- **Simple-cycle shortening.** Without negative cycles, every nonempty closed walk at `v` can
be shortened to a nonempty closed walk at `v` with no repeated vertices in `l` (`l.Nodup`) and
no larger weight. -/
theorem exists_nodup_cycle_le {W : Matrix V V (MinTropical R)} (hW : NoNegCycle W)
    (v : V) (l : List V) (hne : l ≠ []) (hlast : l.getLastD v = v) :
    ∃ l' : List V, l' ≠ [] ∧ l'.Nodup ∧ l'.getLastD v = v ∧
      walkWeight W v l' ≤ walkWeight W v l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hnd : l.Nodup
    · exact ⟨l, hne, hnd, hlast, le_rfl⟩
    · obtain ⟨u, p, c, s, rfl, hp, hpne, hc, hcu⟩ := exists_closed_split_of_not_nodup v l hnd
      have hcpos : 0 < c.length := List.length_pos_iff.2 hc
      have hlen : (p ++ s).length < n := by
        simp only [List.length_append] at hn ⊢
        omega
      have hne' : p ++ s ≠ [] := fun h0 ↦ hpne (List.append_eq_nil_iff.1 h0).1
      have hlast' : (p ++ s).getLastD v = v := by
        rw [← getLastD_closed_split hp hcu, hlast]
      obtain ⟨l', hl'ne, hl'nd, hl'last, hw⟩ := ih (p ++ s).length hlen (p ++ s) hne' hlast' rfl
      refine ⟨l', hl'ne, hl'nd, hl'last, hw.trans ?_⟩
      rw [walkWeight_closed_split hp hcu]
      exact le_mul_of_one_le_right' (hW u c hcu)

end MinCycleBasics

/-! ### Baseline Modified Floyd–Warshall (`main.tex:148-152`) -/

section ModifiedFloydWarshall

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- The modified Floyd–Warshall algorithm (`main.tex:148-152`): run
`Cslib.Algorithms.ShortestPaths.fwStep` starting directly from `W` (with diagonal `∞` instead
of `withOneDiag W`), so diagonal entries track nonempty closed walks. -/
def floydWarshallCycle (W : Matrix V V (MinTropical R)) (ks : List V) :
    Matrix V V (MinTropical R) :=
  ks.foldl fwStep W

/-- Loop invariant for modified Floyd–Warshall over nonempty walks. -/
private structure FWInvNonempty (W : Matrix V V (MinTropical R)) (S : Set V)
    (D : Matrix V V (MinTropical R)) : Prop where
  sound : ∀ i j, D i j = 0 ∨
    ∃ l : List V, l ≠ [] ∧ l.getLastD i = j ∧ walkWeight W i l = D i j
  complete : ∀ i (l : List V), l ≠ [] → l.Nodup → (∀ v ∈ l.dropLast, v ∈ S) →
    D i (l.getLastD i) ≤ walkWeight W i l

private theorem fwInvNonempty_init (W : Matrix V V (MinTropical R)) :
    FWInvNonempty W ∅ W where
  sound i j := Or.inr ⟨[j], List.cons_ne_nil _ _, rfl, by simp⟩
  complete i l hne _ hS := by
    rcases l with _ | ⟨a, rest⟩
    · exact absurd rfl hne
    · rcases rest with _ | ⟨b, tail⟩
      · simp
      · exact absurd (hS a (by simp)) (Set.notMem_empty _)

private theorem FWInvNonempty.step {W : Matrix V V (MinTropical R)} {S : Set V}
    {D : Matrix V V (MinTropical R)} (h : FWInvNonempty W S D) (k : V) :
    FWInvNonempty W (insert k S) (fwStep D k) where
  sound i j := by
    rcases add_eq_or (D i j) (D i k * D k j) with he | he <;>
      simp only [fwStep, he]
    · exact h.sound i j
    · rcases h.sound i k with h1 | ⟨l₁, hl₁ne, hl₁, hw₁⟩
      · exact Or.inl (by rw [h1, zero_mul])
      · rcases h.sound k j with h2 | ⟨l₂, _, hl₂, hw₂⟩
        · exact Or.inl (by rw [h2, mul_zero])
        · refine Or.inr ⟨l₁ ++ l₂, fun h0 ↦ hl₁ne (List.append_eq_nil_iff.1 h0).1,
            by rw [List.getLastD_append, hl₁, hl₂], ?_⟩
          rw [walkWeight_append, hl₁, hw₁, hw₂]
  complete i l hne hnd hS := by
    by_cases hk : k ∈ l.dropLast
    · have hkl : k ∈ l := List.dropLast_subset _ hk
      obtain ⟨s, u, rfl⟩ := List.append_of_mem hkl
      have hnd_split := List.nodup_append.1 hnd
      have hk_not_s : k ∉ s := fun hks ↦ hnd_split.2.2 k hks k List.mem_cons_self rfl
      have hk_not_u : k ∉ u := (List.nodup_cons.1 hnd_split.2.1).1
      have hu_ne : u ≠ [] := by
        intro hu0
        subst hu0
        rw [List.dropLast_concat] at hk
        exact hk_not_s hk
      have hlast₁ : (s ++ [k]).getLastD i = k := by simp
      have hS₁ : ∀ v ∈ (s ++ [k]).dropLast, v ∈ S := fun v hv ↦ by
        rw [List.dropLast_concat] at hv
        have hvk : v ≠ k := fun he ↦ hk_not_s (he ▸ hv)
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_append_left _ hv
        exact (Set.mem_insert_iff.1 (hS v hmem)).resolve_left hvk
      have hS₂ : ∀ v ∈ u.dropLast, v ∈ S := fun v hv ↦ by
        have hvk : v ≠ k := fun he ↦ hk_not_u (he ▸ List.dropLast_subset _ hv)
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil hu_ne]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        exact (Set.mem_insert_iff.1 (hS v hmem)).resolve_left hvk
      have h1 := hlast₁ ▸ h.complete i (s ++ [k]) (by simp) (hnd.sublist (by simp)) hS₁
      have h2 := h.complete k u hu_ne (hnd.sublist (by simp)) hS₂
      rw [List.append_cons, List.getLastD_append, hlast₁, walkWeight_append, hlast₁]
      exact (add_le_right _ _).trans (mul_le_mul' h1 h2)
    · have hS' : ∀ v ∈ l.dropLast, v ∈ S := fun v hv ↦ by
        have hvk : v ≠ k := fun he ↦ hk (he ▸ hv)
        exact (Set.mem_insert_iff.1 (hS v hv)).resolve_left hvk
      exact (add_le_left _ _).trans (h.complete i l hne hnd hS')

private theorem FWInvNonempty.foldl {W : Matrix V V (MinTropical R)} {S : Set V}
    {D : Matrix V V (MinTropical R)} (h : FWInvNonempty W S D) (ks : List V) :
    FWInvNonempty W (S ∪ {v | v ∈ ks}) (ks.foldl fwStep D) := by
  induction ks generalizing S D with
  | nil => simpa using h
  | cons k ks ih =>
    have e : S ∪ {v | v ∈ k :: ks} = insert k S ∪ {v | v ∈ ks} :=
      Set.ext fun _ ↦ by simp [or_left_comm, or_assoc]
    rw [List.foldl_cons, e]
    exact ih (h.step k)

/-- **Correctness of modified Floyd–Warshall for minimum weight cycles (`main.tex:148-152`).**
If `W` has no negative cycles and `ks` contains every vertex, then the minimum over all diagonal
entries of `floydWarshallCycle W ks` (the tropical sum `∑ v, D v v`) equals the exact minimum
weight of a nonempty cycle in `W`. -/
theorem isMinCycleWeight_floydWarshallCycle [Fintype V] {W : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) {ks : List V} (hks : ∀ v : V, v ∈ ks) :
    IsMinCycleWeight W (∑ v : V, floydWarshallCycle W ks v v) := by
  have hinv := (fwInvNonempty_init W).foldl ks
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, l, hne, hlast, rfl⟩
    obtain ⟨l', hl'ne, hl'nd, hl'last, hw⟩ := exists_nodup_cycle_le hW v l hne hlast
    have hcomp := hinv.complete v l' hl'ne hl'nd (fun u _ ↦ by simp [hks u])
    rw [hl'last] at hcomp
    exact (sum_le_of_mem _ (Finset.mem_univ v)).trans (hcomp.trans hw)
  · intro b hb
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact le_zero b
    · obtain ⟨v, -, hv⟩ := exists_sum_eq Finset.univ_nonempty
        (fun v : V ↦ floydWarshallCycle W ks v v)
      rw [hv, floydWarshallCycle]
      rcases hinv.sound v v with h0 | ⟨l, hne, hlast, hw⟩
      · exact h0 ▸ le_zero b
      · exact hw ▸ hb ⟨v, l, hne, hlast, rfl⟩

/-- Modified Floyd–Warshall in the arithmetic query model (`Cslib.Query.FreeM`), starting from
`W` directly rather than `withOneDiag W` (`main.tex:148-152`). -/
def floydWarshallCycleQuery {S : Type} (n : ℕ) (W : Matrix (Fin n) (Fin n) S) :
    FreeM (ArithQuery S) (Matrix (Fin n) (Fin n) S) :=
  (List.finRange n).foldlM fwRound W

/-- Exact `O(n^3)` query complexity of the modified Floyd–Warshall baseline (`main.tex:152`):
exactly `n^3` tropical multiplications (additions) and `n^3` tropical additions (comparisons). -/
theorem cost_floydWarshallCycleQuery {S : Type} (oracle : {ι : Type} → ArithQuery S ι → ι)
    (cAdd cMul n : ℕ) (W : Matrix (Fin n) (Fin n) S) :
    (floydWarshallCycleQuery n W).cost oracle (ArithQuery.weight cAdd cMul) =
      n ^ 3 * (cAdd + cMul) := by
  rw [floydWarshallCycleQuery,
    FreeM.cost_foldlM oracle _ fwRound _ (cost_fwRound oracle cAdd cMul),
    List.length_finRange, smul_eq_mul]
  ring

/-- Evaluation of `floydWarshallCycleQuery` under an honest `MinTropical` oracle yields the
exact minimum cycle weight along the diagonal (`main.tex:148-152`). -/
theorem isMinCycleWeight_floydWarshallCycleQuery {R' : Type}
    [LinearOrderedAddCommMonoidWithTop R']
    (oracle : {ι : Type} → ArithQuery (MinTropical R') ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b)
    (hmul : ∀ a b, oracle (.mul a b) = a * b)
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R')} (hW : NoNegCycle W) :
    IsMinCycleWeight W (∑ v : Fin n, (floydWarshallCycleQuery n W).eval oracle v v) := by
  have heval : (floydWarshallCycleQuery n W).eval oracle =
      floydWarshallCycle W (List.finRange n) := by
    rw [floydWarshallCycleQuery, floydWarshallCycle,
      FreeM.eval_foldlM oracle fwRound fwStep (eval_fwRound oracle hadd hmul)]
  rw [heval]
  exact isMinCycleWeight_floydWarshallCycle hW List.mem_finRange

end ModifiedFloydWarshall

/-! ### APSP Reduction and Distance Product (`main.tex:161, 321-323`) -/

section APSPAndDistanceProduct

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- Every finite entry of an exact shortest-distance matrix on a finite graph without negative
cycles is attained by a walk. -/
theorem exists_walk_of_isShortestDistances [Finite V] {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D) (u v : V) :
    D u v = 0 ∨ ∃ l : List V, l.getLastD u = v ∧ walkWeight W u l = D u v := by
  classical
  have := Fintype.ofFinite V
  have heq : D = (1 + W) ^ (Fintype.card V - 1) :=
    hD.unique (isShortestDistances_one_add_pow hW le_rfl)
  rw [heq]
  exact (exists_walk_of_one_add_pow W (Fintype.card V - 1) u v).imp id
    fun ⟨l, _, hlast, hw⟩ ↦ ⟨l, hlast, hw⟩

/-- **Exact APSP reduction for minimum weight cycle (`main.tex:161`, repaired index order).**
Given the exact shortest-distance matrix `D` of a finite graph `W` without negative cycles,
the minimum weight of a nonempty cycle equals `min_{u, v} (D[v, u] + W[u, v])`. -/
theorem isMinCycleWeight_of_isShortestDistances [Fintype V] {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D) :
    IsMinCycleWeight W (∑ u : V, ∑ v : V, D v u * W u v) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, l, hne, hlast, rfl⟩
    rcases l with _ | ⟨v, rest⟩
    · exact absurd rfl hne
    · rw [List.getLastD_cons] at hlast
      rw [walkWeight_cons]
      have hd : D v u ≤ walkWeight W v rest := (hD v u).1 ⟨rest, hlast, rfl⟩
      have hterm : ∑ a : V, ∑ b : V, D b a * W a b ≤ D v u * W u v :=
        (sum_le_of_mem _ (Finset.mem_univ u)).trans (sum_le_of_mem _ (Finset.mem_univ v))
      exact hterm.trans (by rw [mul_comm (D v u)]; exact mul_le_mul_right hd _)
  · intro b hb
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact le_zero b
    · obtain ⟨u, -, hu⟩ := exists_sum_eq Finset.univ_nonempty
        (fun u : V ↦ ∑ v : V, D v u * W u v)
      obtain ⟨v, -, hv⟩ := exists_sum_eq Finset.univ_nonempty (fun v : V ↦ D v u * W u v)
      rw [hu, hv]
      rcases exists_walk_of_isShortestDistances hW hD v u with h0 | ⟨l, hlast, hw⟩
      · rw [h0, zero_mul]
        exact le_zero b
      · have hcyc : walkWeight W u (v :: l) = D v u * W u v := by
          rw [walkWeight_cons, hw, mul_comm]
        exact hcyc ▸ hb ⟨u, v :: l, List.cons_ne_nil _ _, by rw [List.getLastD_cons, hlast], rfl⟩

/-- Counterexample to the literal APSP formula `min_{u, v} (D[u, v] + w(u, v))` (`main.tex:161`):
on the directed 3-cycle `0 → 1 → 2 → 0` with unit weights, the minimum cycle weight is `3`,
whereas `min_{u, v} (D[u, v] + W[u, v]) = D[0, 1] + W[0, 1] = 2`. -/
theorem apsp_formula_literal_counterexample :
    ∃ (W D : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ))),
      (∀ v, W v v = 0) ∧
      NoNegCycle W ∧
      IsShortestDistances W D ∧
      IsMinCycleWeight W (trop (3 : WithTop ℕ)) ∧
      (∑ u : Fin 3, ∑ v : Fin 3, D u v * W u v) = trop (2 : WithTop ℕ) := by
  let W : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ)) :=
    Matrix.of fun u v ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then trop (1 : WithTop ℕ) else 0
  have hdiag : ∀ v : Fin 3, W v v = 0 := by
    intro v
    fin_cases v <;> simp [W]
  have hW : NoNegCycle W := by
    intro i l _
    clear ‹l.getLastD i = i›
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v rest ih =>
      rw [walkWeight_cons]
      have hw1 : (1 : MinTropical (WithTop ℕ)) ≤ W i v := by
        fin_cases i <;> fin_cases v <;> decide
      exact one_le_mul hw1 (ih v)
  let D : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ)) := (1 + W) ^ 2
  have hD : IsShortestDistances W D := isShortestDistances_one_add_pow hW (by simp)
  have hmin : IsMinCycleWeight W (∑ u : Fin 3, ∑ v : Fin 3, D v u * W u v) :=
    isMinCycleWeight_of_isShortestDistances hW hD
  have hsum3 : (∑ u : Fin 3, ∑ v : Fin 3, D v u * W u v) = trop (3 : WithTop ℕ) := by
    decide
  have hlit2 : (∑ u : Fin 3, ∑ v : Fin 3, D u v * W u v) = trop (2 : WithTop ℕ) := by
    decide
  exact ⟨W, D, hdiag, hW, hD, hsum3 ▸ hmin, hlit2⟩

/-- **Two-hop distance product (`main.tex:321-323`).** For `D = 1 + W` (equivalently
`withOneDiag W` under `NoNegCycle W`), the standard `(min, +)` matrix product `(D * D) u v`
equals the minimum weight of a walk from `u` to `v` with at most `2` steps. -/
theorem two_hop_distance_product [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical R)) (u v : V) :
    IsGLB {x | ∃ l : List V, l.length ≤ 2 ∧ l.getLastD u = v ∧ walkWeight W u l = x}
      (((1 + W) * (1 + W)) u v) := by
  rw [← sq]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨l, hlen, rfl, rfl⟩
    exact one_add_pow_apply_le W 2 u l hlen
  · rcases exists_walk_of_one_add_pow W 2 u v with h0 | ⟨l, hlen, hlast, hw⟩
    · exact h0 ▸ le_zero b
    · exact hw ▸ hb ⟨l, hlen, hlast, rfl⟩

/-- Counterexample to the literal index transposition `min_k (a_{uk} + b_{vk})` in
`main.tex:322`: on asymmetric matrices `A` and `B`, `min_k (A u k + B v k)` differs from the
standard distance product `(A * B) u v = min_k (A u k + B k v)`. -/
theorem distance_product_transpose_typo_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ))),
      (A * A) 0 2 = trop (2 : WithTop ℕ) ∧
      (∑ k : Fin 3, A 0 k * A 2 k) = 0 := by
  let A : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ)) :=
    Matrix.of fun u v ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then trop (1 : WithTop ℕ) else 0
  refine ⟨A, ?_, ?_⟩ <;> decide

end APSPAndDistanceProduct

/-! ### Tripartite Undirected Graph `G'` & Critical-Edge Reduction (`main.tex:304-335`) -/

section TripartiteReduction

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- The undirected tripartite auxiliary graph `G'` on `V^1 ∪ V^2 ∪ V^3` (`Fin 3 × V`)
constructed in `main.tex:326-330`:
- edges `{u^1, v^2}` whenever `D u v < ∞` (`D u v ≠ 0`),
- edges `{u^2, v^3}` whenever `(u, v) ∈ E_G` (`W u v ≠ 0`),
- edges `{u^3, v^1}` whenever `D u v < ∞` (`D u v ≠ 0`). -/
def tripartiteCycleGraph (D W : Matrix V V (MinTropical R)) : SimpleGraph (Fin 3 × V) where
  Adj p q :=
    (p.1 = 0 ∧ q.1 = 1 ∧ D p.2 q.2 ≠ 0) ∨
    (p.1 = 1 ∧ q.1 = 0 ∧ D q.2 p.2 ≠ 0) ∨
    (p.1 = 1 ∧ q.1 = 2 ∧ W p.2 q.2 ≠ 0) ∨
    (p.1 = 2 ∧ q.1 = 1 ∧ W q.2 p.2 ≠ 0) ∨
    (p.1 = 2 ∧ q.1 = 0 ∧ D p.2 q.2 ≠ 0) ∨
    (p.1 = 0 ∧ q.1 = 2 ∧ D q.2 p.2 ≠ 0)
  symm := ⟨by
    intro p q h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))))⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ <;> simp_all⟩

/-- Symmetric edge weights on the undirected tripartite graph `G'` (`main.tex:328-329`). -/
def tripartiteEdgeWeight (D W : Matrix V V (MinTropical R)) (p q : Fin 3 × V) :
    MinTropical R :=
  if p.1 = 0 ∧ q.1 = 1 then D p.2 q.2
  else if p.1 = 1 ∧ q.1 = 0 then D q.2 p.2
  else if p.1 = 1 ∧ q.1 = 2 then W p.2 q.2
  else if p.1 = 2 ∧ q.1 = 1 then W q.2 p.2
  else if p.1 = 2 ∧ q.1 = 0 then D p.2 q.2
  else if p.1 = 0 ∧ q.1 = 2 then D q.2 p.2
  else 0

/-- Every edge of `tripartiteCycleGraph D W` connects two distinct layers of `Fin 3 × V`. -/
theorem tripartiteCycleGraph_adj_ne_layer {D W : Matrix V V (MinTropical R)}
    {p q : Fin 3 × V} (h : (tripartiteCycleGraph D W).Adj p q) : p.1 ≠ q.1 := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
    ⟨h1, h2, _⟩ <;> simp [h1, h2]

/-- Every triangle in `tripartiteCycleGraph D W` uses one vertex from each of the three layers
`V^1, V^2, V^3`. -/
theorem tripartiteCycleGraph_triangle_layers {D W : Matrix V V (MinTropical R)}
    {p q r : Fin 3 × V} (hpq : (tripartiteCycleGraph D W).Adj p q)
    (hqr : (tripartiteCycleGraph D W).Adj q r) (hrp : (tripartiteCycleGraph D W).Adj r p) :
    p.1 ≠ q.1 ∧ q.1 ≠ r.1 ∧ r.1 ≠ p.1 :=
  ⟨tripartiteCycleGraph_adj_ne_layer hpq,
    tripartiteCycleGraph_adj_ne_layer hqr,
    tripartiteCycleGraph_adj_ne_layer hrp⟩

/-- `(x^1, y^2, z^3)` forms a triangle in the tripartite graph `G'` (`main.tex:333`). -/
def IsTripartiteTriangle (D W : Matrix V V (MinTropical R)) (x y z : V) : Prop :=
  (tripartiteCycleGraph D W).Adj (0, x) (1, y) ∧
  (tripartiteCycleGraph D W).Adj (1, y) (2, z) ∧
  (tripartiteCycleGraph D W).Adj (2, z) (0, x)

theorem isTripartiteTriangle_iff (D W : Matrix V V (MinTropical R)) (x y z : V) :
    IsTripartiteTriangle D W x y z ↔ D x y ≠ 0 ∧ W y z ≠ 0 ∧ D z x ≠ 0 := by
  simp [IsTripartiteTriangle, tripartiteCycleGraph]

/-- Weight of the triangle `(x^1, y^2, z^3)` in `G'`: `D[x, y] + W[y, z] + D[z, x]` in `R`
(written multiplicatively in `MinTropical R`, `main.tex:333`). -/
def triangleWeight (D W : Matrix V V (MinTropical R)) (x y z : V) : MinTropical R :=
  D x y * W y z * D z x

theorem triangleWeight_eq (D W : Matrix V V (MinTropical R)) (x y z : V) :
    triangleWeight D W x y z = D x y * W y z * D z x := by
  rfl

theorem triangleWeight_eq_tripartiteEdgeWeight (D W : Matrix V V (MinTropical R)) (x y z : V) :
    triangleWeight D W x y z =
      tripartiteEdgeWeight D W (0, x) (1, y) *
      tripartiteEdgeWeight D W (1, y) (2, z) *
      tripartiteEdgeWeight D W (2, z) (0, x) := by
  simp [triangleWeight, tripartiteEdgeWeight]

/-- The minimum triangle weight in `G'` (tropical sum over all triples `(x, y, z)`). -/
def minTriangleWeight [Fintype V] (D W : Matrix V V (MinTropical R)) : MinTropical R :=
  ∑ x : V, ∑ y : V, ∑ z : V, triangleWeight D W x y z

theorem minTriangleWeight_eq [Fintype V] (D W : Matrix V V (MinTropical R)) :
    minTriangleWeight D W = ∑ x : V, ∑ y : V, ∑ z : V, triangleWeight D W x y z := by
  rfl

/-- **Soundness of triangles in `G'` (`main.tex:333`).** Whenever `D` is sound (every finite
entry is realized by a walk in `W`), every triangle `(x^1, y^2, z^3)` in `G'` corresponds to an
explicit nonempty closed walk in `G` passing through the critical edge `(y, z)` with exact
weight `triangleWeight D W x y z`. -/
theorem triangle_corresponds_to_cycle {D W : Matrix V V (MinTropical R)}
    (hsound : ∀ u v, D u v = 0 ∨ ∃ l : List V, l.getLastD u = v ∧ walkWeight W u l = D u v)
    {x y z : V} (htri : IsTripartiteTriangle D W x y z) :
    ∃ l : List V, l ≠ [] ∧ l.getLastD x = x ∧
      walkWeight W x l = triangleWeight D W x y z := by
  rw [isTripartiteTriangle_iff] at htri
  rcases hsound x y with hxy0 | ⟨l₁, hl₁, hw₁⟩
  · exact absurd hxy0 htri.1
  · rcases hsound z x with hzx0 | ⟨l₂, hl₂, hw₂⟩
    · exact absurd hzx0 htri.2.2
    · refine ⟨l₁ ++ z :: l₂, by simp, ?_, ?_⟩
      · rw [List.getLastD_append, hl₁, List.getLastD_cons, hl₂]
      · rw [walkWeight_append, hl₁, walkWeight_cons, hw₁, hw₂, triangleWeight, mul_assoc]

/-- **Exact APSP min-triangle = min-cycle theorem (`main.tex:333`).** For any finite graph `W`
without negative cycles and its exact shortest-distance matrix `D`, the minimum triangle weight
in the tripartite graph `G'` equals the minimum nonempty cycle weight in `G`. -/
theorem isMinCycleWeight_minTriangleWeight [Fintype V] {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D) :
    IsMinCycleWeight W (minTriangleWeight D W) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, l, hne, hlast, rfl⟩
    rcases l with _ | ⟨v, rest⟩
    · exact absurd rfl hne
    · rw [List.getLastD_cons] at hlast
      rw [walkWeight_cons]
      have hduu : D u u ≤ 1 := (hD u u).1 ⟨[], rfl, rfl⟩
      have hdvu : D v u ≤ walkWeight W v rest := (hD v u).1 ⟨rest, hlast, rfl⟩
      have hterm : minTriangleWeight D W ≤ triangleWeight D W u u v :=
        (sum_le_of_mem _ (Finset.mem_univ u)).trans
          ((sum_le_of_mem _ (Finset.mem_univ u)).trans (sum_le_of_mem _ (Finset.mem_univ v)))
      refine hterm.trans ?_
      rw [triangleWeight]
      calc D u u * W u v * D v u ≤ 1 * W u v * walkWeight W v rest :=
            mul_le_mul' (mul_le_mul_left hduu _) hdvu
        _ = W u v * walkWeight W v rest := by rw [one_mul]
  · intro b hb
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [minTriangleWeight, Finset.univ_eq_empty, Finset.sum_empty]
      exact le_zero b
    · obtain ⟨x, -, hx⟩ := exists_sum_eq Finset.univ_nonempty
        (fun x : V ↦ ∑ y : V, ∑ z : V, triangleWeight D W x y z)
      obtain ⟨y, -, hy⟩ := exists_sum_eq Finset.univ_nonempty
        (fun y : V ↦ ∑ z : V, triangleWeight D W x y z)
      obtain ⟨z, -, hz⟩ := exists_sum_eq Finset.univ_nonempty
        (fun z : V ↦ triangleWeight D W x y z)
      rw [minTriangleWeight, hx, hy, hz]
      by_cases h0 : D x y = 0 ∨ W y z = 0 ∨ D z x = 0
      · rcases h0 with h | h | h
        · rw [triangleWeight, h, zero_mul, zero_mul]; exact le_zero b
        · rw [triangleWeight, h, mul_zero, zero_mul]; exact le_zero b
        · rw [triangleWeight, h, mul_zero]; exact le_zero b
      · push Not at h0
        have htri : IsTripartiteTriangle D W x y z :=
          (isTripartiteTriangle_iff D W x y z).2 h0
        obtain ⟨l, hne, hlast, hw⟩ :=
          triangle_corresponds_to_cycle (exists_walk_of_isShortestDistances hW hD) htri
        exact hw ▸ hb ⟨x, l, hne, hlast, rfl⟩

/-- Nonnegative edge weights (`∀ u v, 1 ≤ W u v` in `MinTropical R`) imply monotone prefix walk
weights. -/
private theorem walkWeight_take_mono {W : Matrix V V (MinTropical R)}
    (hnonneg : ∀ u v : V, 1 ≤ W u v) (v₀ : V) (l : List V) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → walkWeight W v₀ (l.take k₁) ≤ walkWeight W v₀ (l.take k₂) := by
  intro k₁ k₂ hle
  have hsplit : l.take k₂ = l.take k₁ ++ (l.take k₂).drop k₁ := by
    have h1 : (l.take k₂).take k₁ = l.take k₁ := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [← h1, List.take_append_drop]
  rw [hsplit, walkWeight_append]
  have hge1 : ∀ (u : V) (m : List V), 1 ≤ walkWeight W u m := by
    intro u m
    induction m generalizing u with
    | nil => exact le_rfl
    | cons a rest ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hnonneg u a) (ih a)
  exact le_mul_of_one_le_right' (hge1 _ _)

/-- **Roditty–Vassilevska Williams Critical-Edge Lemma (`main.tex:320, 333-334`).**
In any graph with nonnegative edge weights (`∀ u v, 1 ≤ W u v` in `MinTropical R`), every
finite nonempty closed walk `(v₀, l)` splits at a *critical edge* `(y, z)` into a prefix
`p₁ : v₀ ↝ y`, the edge `(y, z)`, and a suffix `p₂ : z ↝ v₀` such that both `p₁` and `p₂`
have weight at most half the cycle weight (`w(p₁) + w(p₁) ≤ w(C)` and `w(p₂) + w(p₂) ≤ w(C)`,
written multiplicatively in `MinTropical R`). -/
theorem exists_critical_edge {W : Matrix V V (MinTropical R)}
    (hnonneg : ∀ u v : V, 1 ≤ W u v) {v₀ : V} {l : List V} (hne : l ≠ [])
    (hlast : l.getLastD v₀ = v₀) (hfin : walkWeight W v₀ l ≠ 0) :
    ∃ (y z : V) (p₁ p₂ : List V),
      l = p₁ ++ z :: p₂ ∧
      p₁.getLastD v₀ = y ∧
      p₂.getLastD z = v₀ ∧
      walkWeight W v₀ l = walkWeight W v₀ p₁ * W y z * walkWeight W z p₂ ∧
      walkWeight W v₀ p₁ * walkWeight W v₀ p₁ ≤ walkWeight W v₀ l ∧
      walkWeight W z p₂ * walkWeight W z p₂ ≤ walkWeight W v₀ l := by
  let f : ℕ → MinTropical R := fun k ↦ walkWeight W v₀ (l.take k)
  let S : Finset ℕ := (Finset.range l.length).filter fun k ↦ f k * f k ≤ walkWeight W v₀ l
  have hge1_l : 1 ≤ walkWeight W v₀ l := by
    simpa [f] using walkWeight_take_mono hnonneg v₀ l (Nat.zero_le l.length)
  have h0mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, f, List.take_zero, walkWeight_nil, mul_one]
    exact ⟨List.length_pos_iff.2 hne, hge1_l⟩
  let i : ℕ := S.max' ⟨0, h0mem⟩
  have hi_mem : i ∈ S := Finset.max'_mem S ⟨0, h0mem⟩
  have hi_lt : i < l.length := (Finset.mem_filter.1 hi_mem).1 |> Finset.mem_range.1
  have hi_le : f i * f i ≤ walkWeight W v₀ l := (Finset.mem_filter.1 hi_mem).2
  let p₁ : List V := l.take i
  let z : V := l[i]'hi_lt
  let p₂ : List V := l.drop (i + 1)
  let y : V := p₁.getLastD v₀
  have hdecomp : l = p₁ ++ z :: p₂ := by
    simp only [p₁, z, p₂]
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hp₂_last : p₂.getLastD z = v₀ := by
    have h1 := hlast
    rw [hdecomp, List.getLastD_append, List.getLastD_cons] at h1
    exact h1
  have hw_eq : walkWeight W v₀ l = walkWeight W v₀ p₁ * W y z * walkWeight W z p₂ := by
    conv_lhs => rw [hdecomp]
    rw [walkWeight_append, walkWeight_cons, mul_assoc]
  have htake_succ : l.take (i + 1) = p₁ ++ [z] :=
    List.take_succ_eq_append_getElem hi_lt
  have hf_succ : f (i + 1) = walkWeight W v₀ p₁ * W y z := by
    simp only [f, htake_succ, walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one, y]
  have hw_succ : walkWeight W v₀ l = f (i + 1) * walkWeight W z p₂ := by
    rw [hw_eq, hf_succ]
  have hp₂_half : walkWeight W z p₂ * walkWeight W z p₂ ≤ walkWeight W v₀ l := by
    by_cases hlast_idx : i + 1 = l.length
    · have hp₂_nil : p₂ = [] := by
        simp [p₂, hlast_idx]
      rw [hp₂_nil, walkWeight_nil, mul_one]
      exact hge1_l
    · have hi1_lt : i + 1 < l.length := by omega
      have hi1_not : i + 1 ∉ S := fun hmem ↦
        Nat.not_succ_le_self i (Finset.le_max' S (i + 1) hmem)
      have hgt : walkWeight W v₀ l < f (i + 1) * f (i + 1) := by
        by_contra hle
        push Not at hle
        exact hi1_not (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi1_lt, hle⟩)
      have hf_ne : f (i + 1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hw_succ
        exact hfin hw_succ
      have hf_untrop_ne : untrop (f (i + 1)) ≠ ⊤ := fun htop ↦
        hf_ne (untrop_injective (by simpa only [untrop_zero] using htop))
      have hlt_w : walkWeight W z p₂ < f (i + 1) := by
        rw [hw_succ, ← untrop_lt_iff, untrop_mul, untrop_mul] at hgt
        rw [← untrop_lt_iff]
        exact (add_lt_add_iff_right_of_ne_top hf_untrop_ne).1 hgt
      calc walkWeight W z p₂ * walkWeight W z p₂
          ≤ f (i + 1) * walkWeight W z p₂ := mul_le_mul_left hlt_w.le _
        _ = walkWeight W v₀ l := hw_succ.symm
  exact ⟨y, z, p₁, p₂, hdecomp, rfl, hp₂_last, hw_eq, hi_le, hp₂_half⟩

/-- **Half-threshold tripartite reduction theorem (`main.tex:320, 333-334`, Roditty–Vassilevska
Williams 2011).** Suppose `W` has nonnegative edge weights (`∀ u v, 1 ≤ W u v`) and minimum
nonempty cycle weight `m`. If `D` is sound (every finite entry is realized by a walk) and exact
on every pair reachable by a walk of weight at most `m / 2` (`w * w ≤ m`), then the minimum
triangle weight in `G'(D, W)` equals `m`. -/
theorem isMinCycleWeight_minTriangleWeight_of_half_exact [Fintype V]
    {W D : Matrix V V (MinTropical R)} (hnonneg : ∀ u v : V, 1 ≤ W u v)
    {m : MinTropical R} (hm : IsMinCycleWeight W m)
    (hsound : ∀ u v, D u v = 0 ∨ ∃ l : List V, l.getLastD u = v ∧ walkWeight W u l = D u v)
    (hhalf : ∀ u v l, l.getLastD u = v → walkWeight W u l * walkWeight W u l ≤ m →
      D u v ≤ walkWeight W u l) :
    minTriangleWeight D W = m := by
  have hW : NoNegCycle W := by
    intro i l _
    clear ‹l.getLastD i = i›
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v rest ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hnonneg i v) (ih v)
  apply le_antisymm
  · by_cases hm0 : m = 0
    · rw [hm0]
      exact le_zero _
    · have hfw := isMinCycleWeight_floydWarshallCycle hW (ks := (Finset.univ : Finset V).toList)
        (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v))
      have hm_eq : m = ∑ v : V, floydWarshallCycle W (Finset.univ : Finset V).toList v v :=
        hm.unique hfw
      rcases isEmpty_or_nonempty V with hV | hV
      · rw [hm_eq, Finset.univ_eq_empty, Finset.sum_empty] at hm0
        exact absurd rfl hm0
      · obtain ⟨v₀, -, hv₀⟩ := exists_sum_eq Finset.univ_nonempty
          (fun v : V ↦ floydWarshallCycle W (Finset.univ : Finset V).toList v v)
        have hinv := (fwInvNonempty_init W).foldl (Finset.univ : Finset V).toList
        have hv₀' : m = List.foldl fwStep W (Finset.univ : Finset V).toList v₀ v₀ := by
          rw [hm_eq, hv₀, floydWarshallCycle]
        rcases hinv.sound v₀ v₀ with h0 | ⟨l, hne, hlast, hw⟩
        · exact absurd (hv₀'.trans h0) hm0
        · have hwl : walkWeight W v₀ l = m := hw.trans hv₀'.symm
          obtain ⟨y, z, p₁, p₂, -, hp₁, hp₂, hweq, hhalf₁, hhalf₂⟩ :=
            exists_critical_edge hnonneg hne hlast (hwl.symm ▸ hm0)
          have hd₁ : D v₀ y ≤ walkWeight W v₀ p₁ := hhalf v₀ y p₁ hp₁ (hwl ▸ hhalf₁)
          have hd₂ : D z v₀ ≤ walkWeight W z p₂ := hhalf z v₀ p₂ hp₂ (hwl ▸ hhalf₂)
          have hterm : minTriangleWeight D W ≤ triangleWeight D W v₀ y z :=
            (sum_le_of_mem _ (Finset.mem_univ v₀)).trans
              ((sum_le_of_mem _ (Finset.mem_univ y)).trans (sum_le_of_mem _ (Finset.mem_univ z)))
          refine hterm.trans ?_
          rw [triangleWeight, ← hwl, hweq]
          exact mul_le_mul' (mul_le_mul_left hd₁ _) hd₂
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [minTriangleWeight, Finset.univ_eq_empty, Finset.sum_empty]
      exact le_zero m
    · obtain ⟨x, -, hx⟩ := exists_sum_eq Finset.univ_nonempty
        (fun x : V ↦ ∑ y : V, ∑ z : V, triangleWeight D W x y z)
      obtain ⟨y, -, hy⟩ := exists_sum_eq Finset.univ_nonempty
        (fun y : V ↦ ∑ z : V, triangleWeight D W x y z)
      obtain ⟨z, -, hz⟩ := exists_sum_eq Finset.univ_nonempty
        (fun z : V ↦ triangleWeight D W x y z)
      rw [minTriangleWeight, hx, hy, hz]
      by_cases h0 : D x y = 0 ∨ W y z = 0 ∨ D z x = 0
      · rcases h0 with h | h | h
        · rw [triangleWeight, h, zero_mul, zero_mul]; exact le_zero m
        · rw [triangleWeight, h, mul_zero, zero_mul]; exact le_zero m
        · rw [triangleWeight, h, mul_zero]; exact le_zero m
      · push Not at h0
        have htri : IsTripartiteTriangle D W x y z :=
          (isTripartiteTriangle_iff D W x y z).2 h0
        obtain ⟨l, hne, hlast, hw⟩ := triangle_corresponds_to_cycle hsound htri
        exact hw ▸ hm.1 ⟨x, l, hne, hlast, rfl⟩

end TripartiteReduction

end Papers.arxiv_1807_05715
