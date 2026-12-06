module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02943.ProofTrees
public import Mathlib.Data.ENat.Lattice

/-!
# Weighted Graphs: Shortest Distances and Minimum Paths

This module formalizes Section 6.3 (distances and shortest paths on weighted directed graphs) from
Francesco Dagnino's paper *Coaxioms: flexible coinductive definitions by inference systems*
(`arXiv:1808.02943v4`, DOI `10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **Weighted graphs and distances**: `IsPathFromTo`, `Reachable`, `IsFirstArrivalPath`,
  `pathWeight`, `graphDist`, `iInf_adjSet_eq_finsetInf'`, `graphDist_eq_iInf`.
- **Distance system (`dist`) & 5-node graph (Fig. 2)**: `DistJudgement`, `distRules`,
  `distCoaxioms`, `distSpec`, `dist_completeness`, `dist_soundness`, `mem_gen_distRules_iff`;
  `FiveNode`, `fiveNodeGraph`, `fiveNodeWeight`, `fiveNode_c_e_nat_mem_coind`,
  `fiveNode_a_d_mem_coind`, `fiveNode_c_e_notMem_gen`, `fiveNode_a_d_notMem_gen`.
- **Facts 6.1–6.4**: `starOneCounterGraph`, `starOneCounterTree`, `fact_starone_counterexample`,
  `fact_starone_counterexample_all`, `fact_starone_counterexample_ne`,
  `starOneCounter_exists_proofTree_ne`, `fact_starone_left`, `fact_starone_right_of_firstArrival`,
  `fact_starone_repaired_iff`, `exists_node_zero_of_reachable`, `fact_startwo_exists`,
  `fact_startwo`, `fact_starthree`, `fact_starfour`.
- **Minimum-weight paths (`minPath`)**: `MinPathJudgement`, `minPathRules`, `minPathCoaxioms`,
  `minPath_soundness_some`, `minPath_soundness_top`, `minPath_soundness_none`,
  `minPath_completeness_self`, `minPath_completeness_not_reachable`,
  `minPath_completeness_of_firstArrival`, `minPath_completeness_reachable`,
  `mem_gen_minPathRules_iff`.

## Source correspondence

- `examples.tex` (`arXiv:1808.02943v4`, §6.3): weighted graphs (`271-280`), `dist` (`281-305`),
  5-node graph (`306-339`, Fig. 2), completeness (`343-364`), Facts 6.1–6.4 and soundness
  (`365-435`), and `minPath` (`439-474`, Fig. 3).

## Formalization notes

- **Fact 6.1 (`examples.tex:368` in `arXiv:1808.02943v4`)**: The forward direction fails when
  `v = u` or an intermediate vertex visits `u` early (since `dist(u, u, 0)` terminates proof
  trees). On `Fin 2` (`0 ↔ 1`, unit weight), `starOneCounterTree` has depth `0` while `[0, 1, 0]`
  has length `2` (`fact_starone_counterexample`, `fact_starone_counterexample_all`), and for
  `v ≠ u` no proof tree for `(0, 1, δ)` reaches `(1, 1, 0)` at depth `3`
  (`fact_starone_counterexample_ne`, witness `starOneCounter_exists_proofTree_ne`). Restricting
  forward paths to `IsFirstArrivalPath u p` gives `fact_starone_repaired_iff` and
  `exists_node_zero_of_reachable`. See `README.md`.
-/

public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### Weighted directed graphs, paths, and distances -/

section WeightedGraphs

variable {V : Type*}

/-- A finite graph path `p` from `v` to `u` in `G`. Its edge-length is `p.length - 1`. -/
def IsPathFromTo (G : _root_.Digraph V) (v u : V) (p : List V) : Prop :=
  Digraph.IsGraphPath G p ∧ p.head? = some v ∧ p.getLast? = some u

/-- Unfolding lemma for `IsPathFromTo`. -/
theorem isPathFromTo_def (G : _root_.Digraph V) (v u : V) (p : List V) :
    IsPathFromTo G v u p ↔
      Digraph.IsGraphPath G p ∧ p.head? = some v ∧ p.getLast? = some u := Iff.rfl

/-- Any path from `v` to `u` is nonempty. -/
theorem IsPathFromTo.ne_nil {G : _root_.Digraph V} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) : p ≠ [] := hp.1.1

/-- Any path from `v` to `u` has length at least `1`. -/
theorem IsPathFromTo.length_pos {G : _root_.Digraph V} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) : 0 < p.length := List.length_pos_of_ne_nil hp.ne_nil

/-- The trivial singleton path `[v]` goes from `v` to `v`. -/
@[simp] theorem isPathFromTo_singleton (G : _root_.Digraph V) (v : V) :
    IsPathFromTo G v v [v] := ⟨Digraph.isGraphPath_singleton G v, rfl, rfl⟩

/-- Prepending `v` along `G.Adj v w` to a path from `w` to `u` gives a path from `v` to `u`. -/
theorem isPathFromTo_cons_of_adj {G : _root_.Digraph V} {v w u : V} {q : List V}
    (hvw : G.Adj v w) (hq : IsPathFromTo G w u q) : IsPathFromTo G v u (v :: q) := by
  rcases hq with ⟨hq_path, hhead, hlast⟩
  cases q with
  | nil => exact absurd rfl hq_path.1
  | cons x _ =>
    obtain rfl : w = x := Option.some.inj hhead.symm
    exact ⟨Digraph.isGraphPath_cons_cons.mpr ⟨hvw, hq_path⟩, rfl,
      by simpa [List.getLast?_cons_cons] using hlast⟩

/-- A path of length `1` from `v` to `u` is `[v]` with `v = u`. -/
theorem isPathFromTo_length_one {G : _root_.Digraph V} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) (hlen : p.length = 1) : p = [v] ∧ v = u := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain rfl : x = v := Option.some.inj hp.2.1; exact ⟨rfl, Option.some.inj hp.2.2⟩

/-- Decomposing a path from `v` to `u` into `[v]` (with `v = u`) or `v :: q` via `G.Adj v w`. -/
theorem isPathFromTo_uncons {G : _root_.Digraph V} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) :
    (p = [v] ∧ v = u) ∨
      ∃ (w : V) (q : List V), p = v :: q ∧ G.Adj v w ∧ IsPathFromTo G w u q := by
  rcases hp with ⟨hp_path, hhead, hlast⟩
  cases p with
  | nil => exact absurd rfl hp_path.1
  | cons x q =>
    obtain rfl : x = v := Option.some.inj hhead
    cases q with
    | nil => exact Or.inl ⟨rfl, Option.some.inj hlast⟩
    | cons w q' =>
      obtain ⟨hvw, hq_path⟩ := Digraph.isGraphPath_cons_cons.mp hp_path
      exact Or.inr ⟨w, w :: q', rfl, hvw, hq_path, rfl,
        by simpa [List.getLast?_cons_cons] using hlast⟩

/-- Two-step path characterization for `v :: w :: q`. -/
@[simp, grind =] theorem isPathFromTo_cons_cons {G : _root_.Digraph V} {v' v w u : V}
    {q : List V} :
    IsPathFromTo G v' u (v :: w :: q) ↔ v' = v ∧ G.Adj v w ∧ IsPathFromTo G w u (w :: q) :=
  ⟨fun ⟨hp_path, hhead, hlast⟩ => by
    obtain ⟨hvw, hq_path⟩ := Digraph.isGraphPath_cons_cons.mp hp_path
    exact ⟨(Option.some.inj hhead).symm, hvw, hq_path, rfl,
      by simpa [List.getLast?_cons_cons] using hlast⟩,
   by rintro ⟨rfl, hvw, hq⟩; exact isPathFromTo_cons_of_adj hvw hq⟩

/-- Reachability from `v` to `u` in `G`. -/
def Reachable (G : _root_.Digraph V) (v u : V) : Prop := ∃ p : List V, IsPathFromTo G v u p

/-- Unfolding lemma for `Reachable`. -/
theorem reachable_def (G : _root_.Digraph V) (v u : V) :
    Reachable G v u ↔ ∃ p : List V, IsPathFromTo G v u p := Iff.rfl

/-- Every vertex is reachable from itself. -/
@[simp] theorem reachable_self (G : _root_.Digraph V) (v : V) : Reachable G v v :=
  ⟨[v], isPathFromTo_singleton G v⟩

/-- Reachability steps backwards along an edge `G.Adj v w`. -/
theorem reachable_step {G : _root_.Digraph V} {v w u : V} (hvw : G.Adj v w)
    (hwu : Reachable G w u) : Reachable G v u :=
  let ⟨q, hq⟩ := hwu; ⟨v :: q, isPathFromTo_cons_of_adj hvw hq⟩

/-- One-step characterization of `Reachable`. -/
theorem reachable_iff (G : _root_.Digraph V) (v u : V) :
    Reachable G v u ↔ v = u ∨ ∃ w ∈ Digraph.adjSet G v, Reachable G w u :=
  ⟨fun ⟨_, hp⟩ => (isPathFromTo_uncons hp).elim (fun ⟨_, hvu⟩ => Or.inl hvu)
    (fun ⟨w, q, _, hvw, hq⟩ => Or.inr ⟨w, hvw, q, hq⟩),
   fun h => h.elim (fun hvu => hvu ▸ reachable_self G v)
     (fun ⟨_, hvw, hwu⟩ => reachable_step hvw hwu)⟩

/-- If `G.adjSet v = ∅` and `v ≠ u`, then `u` is not reachable from `v`. -/
theorem not_reachable_of_adjSet_eq_empty {G : _root_.Digraph V} {v u : V} (hne : v ≠ u)
    (hemp : Digraph.adjSet G v = ∅) : ¬ Reachable G v u := fun h => by
  rcases (reachable_iff G v u).mp h with rfl | ⟨_, hw, _⟩
  · exact hne rfl
  · rw [hemp] at hw; exact hw

/-- A path `p` satisfies the **first-arrival condition** at `u` when `u` does not occur strictly
before the last element of `p`. -/
def IsFirstArrivalPath (u : V) (p : List V) : Prop := ∀ i < p.length - 1, p[i]? ≠ some u

/-- Unfolding lemma for `IsFirstArrivalPath`. -/
theorem isFirstArrivalPath_def (u : V) (p : List V) :
    IsFirstArrivalPath u p ↔ ∀ i < p.length - 1, p[i]? ≠ some u := Iff.rfl

/-- Every singleton path trivially satisfies `IsFirstArrivalPath`. -/
@[simp] theorem isFirstArrivalPath_singleton (u v : V) :
    IsFirstArrivalPath u [v] := fun _ hi => by simp at hi

/-- Prepending `v ≠ u` to a nonempty first-arrival path preserves `IsFirstArrivalPath`. -/
theorem isFirstArrivalPath_cons_of_ne {u v : V} {q : List V} (hv : v ≠ u) (hq_ne : q ≠ [])
    (hq : IsFirstArrivalPath u q) : IsFirstArrivalPath u (v :: q) := fun
  | 0, _ => by simp [hv]
  | i + 1, hi =>
    have := List.length_pos_of_ne_nil hq_ne
    by simpa using hq i (by simp only [List.length_cons] at hi; omega)

/-- Taking the tail of a first-arrival path preserves `IsFirstArrivalPath`. -/
theorem isFirstArrivalPath_tail {u v : V} {q : List V} (h : IsFirstArrivalPath u (v :: q)) :
    IsFirstArrivalPath u q :=
  fun i hi => by simpa using h (i + 1) (by simp only [List.length_cons]; omega)

/-- In a first-arrival path from `v` to `u` of length at least `2`, necessarily `v ≠ u`. -/
theorem isFirstArrivalPath_head_ne {G : _root_.Digraph V} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) (hfa : IsFirstArrivalPath u p) (hlen : 2 ≤ p.length) : v ≠ u := by
  rintro rfl; have h0 := hfa 0 (by omega)
  cases p with | nil => simp at hlen | cons x _ =>
    obtain rfl : x = v := Option.some.inj hp.2.1; exact h0 rfl

/-- In a first-arrival path from `u` to `u`, the path must be `[u]`. -/
theorem isFirstArrivalPath_self_eq_singleton {G : _root_.Digraph V} {u : V} {p : List V}
    (hp : IsPathFromTo G u u p) (hfa : IsFirstArrivalPath u p) : p = [u] :=
  if hlen : 2 ≤ p.length then absurd rfl (isFirstArrivalPath_head_ne hp hfa hlen)
  else (isPathFromTo_length_one hp (by have := hp.length_pos; omega)).1

/-- Sum of edge weights along a vertex list `p` with respect to `w : V → V → ℕ`. -/
def pathWeight (w : V → V → ℕ) : List V → ℕ
  | [] | [_] => 0
  | v :: u :: p => w v u + pathWeight w (u :: p)

/-- `pathWeight` of `[]` is `0`. -/
@[simp] theorem pathWeight_nil (w : V → V → ℕ) : pathWeight w [] = 0 := by rfl

/-- `pathWeight` of `[v]` is `0`. -/
@[simp] theorem pathWeight_singleton (w : V → V → ℕ) (v : V) : pathWeight w [v] = 0 := by rfl

/-- Step formula for `pathWeight` on `v :: u :: p`. -/
@[simp, grind =] theorem pathWeight_cons_cons (w : V → V → ℕ) (v u : V) (p : List V) :
    pathWeight w (v :: u :: p) = w v u + pathWeight w (u :: p) := by rfl

/-- Step formula for `pathWeight` when prepending a vertex onto a path from `v'`. -/
theorem pathWeight_cons_of_isPathFromTo {G : _root_.Digraph V} (w : V → V → ℕ)
    {v v' u : V} {q : List V} (hq : IsPathFromTo G v' u q) :
    pathWeight w (v :: q) = w v v' + pathWeight w q := by
  cases q with | nil => exact absurd rfl hq.ne_nil | cons x _ =>
    obtain rfl : x = v' := Option.some.inj hq.2.1; rfl

/-- `ℕ∞`-cast form of `pathWeight_cons_of_isPathFromTo`. -/
theorem pathWeight_cons_enat {G : _root_.Digraph V} (w : V → V → ℕ)
    {v v' u : V} {q : List V} (hq : IsPathFromTo G v' u q) :
    (pathWeight w (v :: q) : ℕ∞) = (w v v' : ℕ∞) + (pathWeight w q : ℕ∞) := by
  rw [pathWeight_cons_of_isPathFromTo w hq, Nat.cast_add]

/-- Modifying `w` outside edges of `G` does not change `pathWeight` on paths in `G`. -/
theorem pathWeight_congr_adj {G : _root_.Digraph V} {w₁ w₂ : V → V → ℕ}
    (hw : ∀ v u, G.Adj v u → w₁ v u = w₂ v u) :
    ∀ {p : List V}, Digraph.IsGraphPath G p → pathWeight w₁ p = pathWeight w₂ p
  | [], hp => absurd rfl hp.1
  | [_], _ => rfl
  | v :: u :: q, hp => by
    obtain ⟨hvu, hq⟩ := Digraph.isGraphPath_cons_cons.mp hp
    rw [pathWeight_cons_cons, pathWeight_cons_cons, hw v u hvu, pathWeight_congr_adj hw hq]

/-- Any nonempty prefix of a path has weight at most the weight of the whole path. -/
theorem pathWeight_prefix_le (w : V → V → ℕ) :
    ∀ {q p : List V}, q ≠ [] → q <+: p → pathWeight w q ≤ pathWeight w p
  | [], _, hq, _ => absurd rfl hq
  | [_], _, _, _ => Nat.zero_le _
  | v :: u :: q', _, _, ⟨r, rfl⟩ => by
    simp only [List.cons_append, pathWeight_cons_cons]
    exact Nat.add_le_add_left (pathWeight_prefix_le w (List.cons_ne_nil u q') ⟨r, rfl⟩) (w v u)

/-- Extracting a first-arrival prefix path without increasing length or weight. -/
theorem exists_firstArrivalPath_of_isPathFromTo {G : _root_.Digraph V} (w : V → V → ℕ)
    {v u : V} {p : List V} (hp : IsPathFromTo G v u p) :
    ∃ q : List V, IsPathFromTo G v u q ∧ q.length ≤ p.length ∧
      pathWeight w q ≤ pathWeight w p ∧ IsFirstArrivalPath u q := by
  classical
  have hex : ∃ k : ℕ, k < p.length ∧ p[k]? = some u := ⟨p.length - 1,
    Nat.sub_lt hp.length_pos Nat.one_pos, by rw [← List.getLast?_eq_getElem?]; exact hp.2.2⟩
  let k := Nat.find hex; have hk := Nat.find_spec hex; let q := p.take (k + 1)
  have hq_len : q.length = k + 1 := List.length_take_of_le hk.1
  have hq_ne : q ≠ [] := fun h0 => by simp [q, h0] at hq_len
  have hq_head : q.head? = some v := by
    cases p with | nil => exact absurd rfl hp.ne_nil | cons x _ =>
      obtain rfl : x = v := Option.some.inj hp.2.1; simp [q]
  have hq_last : q.getLast? = some u := by
    rw [List.getLast?_eq_getElem?, hq_len, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), List.getElem_take]
    simpa [List.getElem?_eq_getElem hk.1] using hk.2
  refine ⟨q, ⟨Digraph.isGraphPath_prefix hq_ne (p.take_prefix _) hp.1, hq_head, hq_last⟩,
    by omega, pathWeight_prefix_le w hq_ne (p.take_prefix _), fun i hi => ?_⟩
  have hik : i < k := by omega
  rw [List.getElem?_eq_getElem (by omega), List.getElem_take]
  exact fun heq => Nat.find_min hex hik ⟨lt_trans hik hk.1,
    by rw [List.getElem?_eq_getElem (lt_trans hik hk.1)]; exact heq⟩

/-- The weighted graph distance from `v` to `u` in `(G, w)`. -/
noncomputable def graphDist (G : _root_.Digraph V) (w : V → V → ℕ) (v u : V) : ℕ∞ :=
  ⨅ (p : List V) (_ : IsPathFromTo G v u p), (pathWeight w p : ℕ∞)

/-- Unfolding lemma for `graphDist`. -/
theorem graphDist_def (G : _root_.Digraph V) (w : V → V → ℕ) (v u : V) :
    graphDist G w v u = ⨅ (p : List V) (_ : IsPathFromTo G v u p), (pathWeight w p : ℕ∞) := by rfl

/-- Modifying `w` off edges of `G` does not change `graphDist`. -/
theorem graphDist_congr_adj {G : _root_.Digraph V} {w₁ w₂ : V → V → ℕ}
    (hw : ∀ v u, G.Adj v u → w₁ v u = w₂ v u) (v u : V) :
    graphDist G w₁ v u = graphDist G w₂ v u :=
  le_antisymm
    (le_iInf₂ fun p hp => by rw [← pathWeight_congr_adj hw hp.1]; exact iInf₂_le p hp)
    (le_iInf₂ fun p hp => by rw [pathWeight_congr_adj hw hp.1]; exact iInf₂_le p hp)

/-- `graphDist G w v u` is at most the weight of any path from `v` to `u`. -/
theorem graphDist_le_pathWeight {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V} {p : List V}
    (hp : IsPathFromTo G v u p) : graphDist G w v u ≤ (pathWeight w p : ℕ∞) := iInf₂_le p hp

/-- Lower-bound characterization of `graphDist G w v u`. -/
theorem le_graphDist_iff {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V} {δ : ℕ∞} :
    δ ≤ graphDist G w v u ↔ ∀ p : List V, IsPathFromTo G v u p → δ ≤ (pathWeight w p : ℕ∞) :=
  le_iInf₂_iff

/-- The distance from any vertex `v` to itself is `0`. -/
@[simp] theorem graphDist_self (G : _root_.Digraph V) (w : V → V → ℕ) (v : V) :
    graphDist G w v v = 0 :=
  le_antisymm (by simpa using graphDist_le_pathWeight (w := w) (isPathFromTo_singleton G v)) zero_le

/-- `graphDist G w v u = ⊤` iff `u` is not reachable from `v`. -/
theorem graphDist_eq_top_iff {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V} :
    graphDist G w v u = ⊤ ↔ ¬ Reachable G v u :=
  ⟨fun htop ⟨_, hp⟩ => absurd (htop ▸ graphDist_le_pathWeight (w := w) hp)
    (not_le_of_gt (ENat.natCast_lt_top _)),
   fun hnot => by unfold graphDist; simp only [iInf_eq_top]; exact fun p hp => absurd ⟨p, hp⟩ hnot⟩

/-- If `Reachable G v u`, then there exists a path from `v` to `u` attaining `graphDist G w v u`.
-/
theorem exists_path_graphDist_eq {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V}
    (hreach : Reachable G v u) :
    ∃ p : List V, IsPathFromTo G v u p ∧ (pathWeight w p : ℕ∞) = graphDist G w v u := by
  have : Nonempty { p : List V // IsPathFromTo G v u p } := ⟨⟨hreach.choose, hreach.choose_spec⟩⟩
  have hinf : graphDist G w v u = ⨅ p : { p : List V // IsPathFromTo G v u p },
      (pathWeight w p.1 : ℕ∞) := by unfold graphDist; rw [iInf_subtype']
  obtain ⟨⟨p, hp⟩, hpeq⟩ := ENat.exists_eq_iInf fun p : { p : List V // IsPathFromTo G v u p } =>
    (pathWeight w p.1 : ℕ∞)
  exact ⟨p, hp, hpeq.trans hinf.symm⟩

/-- Minimum-weight first-arrival path existence for reachable pairs. -/
theorem exists_firstArrival_minPath {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V}
    (hreach : Reachable G v u) :
    ∃ p : List V, IsPathFromTo G v u p ∧ (pathWeight w p : ℕ∞) = graphDist G w v u ∧
      IsFirstArrivalPath u p := by
  obtain ⟨_, hp, hpeq⟩ := exists_path_graphDist_eq (w := w) hreach
  obtain ⟨q, hq, _, hqw, hfa⟩ := exists_firstArrivalPath_of_isPathFromTo w hp
  exact ⟨q, hq, le_antisymm ((Nat.cast_le.mpr hqw).trans_eq hpeq) (graphDist_le_pathWeight hq), hfa⟩

/-- If `v` is adjacent to `v'`, then `graphDist G w v u ≤ w v v' + graphDist G w v' u`. -/
theorem graphDist_le_add_adj {G : _root_.Digraph V} (w : V → V → ℕ) {v v' u : V}
    (hvv' : G.Adj v v') : graphDist G w v u ≤ (w v v' : ℕ∞) + graphDist G w v' u := by
  unfold graphDist; simp only [ENat.add_iInf]
  exact le_iInf fun p => le_iInf fun hp =>
    (iInf₂_le (v :: p) (isPathFromTo_cons_of_adj hvv' hp)).trans_eq (pathWeight_cons_enat w hp)

/-- Bellman recursion for `graphDist` when `v ≠ u`. -/
theorem graphDist_eq_iInf {G : _root_.Digraph V} (w : V → V → ℕ) {v u : V} (hne : v ≠ u) :
    graphDist G w v u = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + graphDist G w v' u := by
  refine le_antisymm (le_iInf₂ fun _ hv' => graphDist_le_add_adj w hv') (le_graphDist_iff.mpr ?_)
  intro p hp; rcases isPathFromTo_uncons hp with ⟨_, rfl⟩ | ⟨v', q, rfl, hvv', hq⟩
  · exact absurd rfl hne
  · exact ((iInf₂_le v' hvv').trans (add_le_add le_rfl (graphDist_le_pathWeight hq))).trans_eq
      (pathWeight_cons_enat w hq).symm

/-- On finite nonempty out-neighborhoods, `⨅` over `Digraph.adjSet G v` equals `Finset.inf'`. -/
theorem iInf_adjSet_eq_finsetInf' {G : _root_.Digraph V} {v : V}
    (hfin : (Digraph.adjSet G v).Finite) (hne : (Digraph.adjSet G v).Nonempty) (g : V → ℕ∞) :
    ⨅ v' ∈ Digraph.adjSet G v, g v' = hfin.toFinset.inf' (hfin.toFinset_nonempty.mpr hne) g :=
  le_antisymm (Finset.le_inf' _ _ fun v' hv' => iInf₂_le v' (hfin.mem_toFinset.mp hv'))
    (le_iInf₂ fun _ hv' => Finset.inf'_le g (hfin.mem_toFinset.mpr hv'))

/-- Finite-neighborhood form of the Bellman recursion for `graphDist`. -/
theorem graphDist_eq_finsetInf' {G : _root_.Digraph V} (w : V → V → ℕ) {v u : V} (hne : v ≠ u)
    (hfin : (Digraph.adjSet G v).Finite) (hnon : (Digraph.adjSet G v).Nonempty) :
    graphDist G w v u = hfin.toFinset.inf' (hfin.toFinset_nonempty.mpr hnon)
      (fun v' => (w v v' : ℕ∞) + graphDist G w v' u) :=
  (graphDist_eq_iInf w hne).trans (iInf_adjSet_eq_finsetInf' hfin hnon _)

private lemma pathWeight_tail_eq_graphDist {G : _root_.Digraph V} {w : V → V → ℕ}
    {v v' u : V} {q : List V} (hvv' : G.Adj v v') (hq : IsPathFromTo G v' u q)
    (hmin : (pathWeight w (v :: q) : ℕ∞) = graphDist G w v u) :
    (pathWeight w q : ℕ∞) = graphDist G w v' u :=
  le_antisymm ((ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp
    ((pathWeight_cons_enat w hq).symm.trans_le (hmin.trans_le (graphDist_le_add_adj w hvv'))))
    (graphDist_le_pathWeight hq)

private lemma iInf_branch_eq_graphDist {G : _root_.Digraph V} (w : V → V → ℕ)
    {v v' u : V} {q : List V} (hvv' : G.Adj v v') (hq : IsPathFromTo G v' u q)
    (hmin : (pathWeight w (v :: q) : ℕ∞) = graphDist G w v u)
    (hq_min : (pathWeight w q : ℕ∞) = graphDist G w v' u) (f : V → ℕ∞)
    (hf1 : f v' = graphDist G w v' u) (hf2 : v' ≠ u → f u = 0)
    (hf3 : ∀ v'', v'' ≠ v' → v'' ≠ u → f v'' = ⊤) :
    (⨅ v'' ∈ Digraph.adjSet G v, (w v v'' : ℕ∞) + f v'') = graphDist G w v u := by
  refine le_antisymm ((iInf₂_le_of_le v' hvv' (by rw [hf1, ← hq_min])).trans_eq
    ((pathWeight_cons_enat w hq).symm.trans hmin)) (le_iInf₂ fun v'' hv'' => ?_)
  by_cases h1 : v'' = v'
  · subst h1; rw [hf1]; exact graphDist_le_add_adj w hvv'
  · by_cases h2 : v'' = u
    · subst h2; rw [hf2 (Ne.symm h1), add_zero]
      simpa [pathWeight] using graphDist_le_pathWeight (w := w)
        (isPathFromTo_cons_of_adj hv'' (isPathFromTo_singleton G v''))
    · simp [hf3 v'' h1 h2]

private lemma iInf_adjSet_congr_adj {G : _root_.Digraph V} {w₁ w₂ : V → V → ℕ}
    (hw : ∀ v u, G.Adj v u → w₁ v u = w₂ v u) (v : V) (f : V → ℕ∞) :
    (⨅ v' ∈ Digraph.adjSet G v, (w₁ v v' : ℕ∞) + f v') =
      (⨅ v' ∈ Digraph.adjSet G v, (w₂ v v' : ℕ∞) + f v') :=
  le_antisymm (le_iInf₂ fun v' hv' => by rw [← hw v v' hv']; exact iInf₂_le v' hv')
    (le_iInf₂ fun v' hv' => by rw [hw v v' hv']; exact iInf₂_le v' hv')

end WeightedGraphs

/-! ### Inference system with coaxioms for `dist` -/

section DistSystem

variable {V : Type*}

/-- Judgements `dist(v, u, δ)` with `v, u : V` and `δ : ℕ∞`. -/
abbrev DistJudgement (V : Type*) : Type _ := V × V × ℕ∞

/-- Inference rules for weighted graph distance `dist(v, u, δ)`. -/
def distRules (G : _root_.Digraph V) (w : V → V → ℕ) : InferenceSystem (DistJudgement V) :=
  { r | (∃ v : V, r = InferenceRule.axiom (v, v, 0)) ∨
        (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, ⊤)) ∨
        (∃ (v u : V) (f : V → ℕ∞), v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧
          r = ⟨(fun v' => (v', u, f v')) '' Digraph.adjSet G v,
               (v, u, ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + f v')⟩) }

/-- Unfolding lemma for `distRules`. -/
theorem distRules_def (G : _root_.Digraph V) (w : V → V → ℕ) :
    distRules G w = { r | (∃ v : V, r = InferenceRule.axiom (v, v, 0)) ∨
      (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, ⊤)) ∨
      (∃ (v u : V) (f : V → ℕ∞), v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧
        r = ⟨(fun v' => (v', u, f v')) '' Digraph.adjSet G v,
             (v, u, ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + f v')⟩) } := by rfl

/-- Characterization of rule membership in `distRules`. -/
@[simp, grind =] lemma mem_distRules_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {r : InferenceRule (DistJudgement V)} :
    r ∈ distRules G w ↔ (∃ v : V, r = InferenceRule.axiom (v, v, 0)) ∨
      (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, ⊤)) ∨
      (∃ (v u : V) (f : V → ℕ∞), v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧
        r = ⟨(fun v' => (v', u, f v')) '' Digraph.adjSet G v,
             (v, u, ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + f v')⟩) := Iff.rfl

/-- Modifying `w` off edges of `G` leaves `distRules G w` unchanged. -/
theorem distRules_congr_adj {G : _root_.Digraph V} {w₁ w₂ : V → V → ℕ}
    (hw : ∀ v u, G.Adj v u → w₁ v u = w₂ v u) : distRules G w₁ = distRules G w₂ := by
  ext r; simp only [mem_distRules_iff]; refine or_congr_right (or_congr_right ?_)
  constructor <;> rintro ⟨v, u, f, hne, hnon, rfl⟩ <;> refine ⟨v, u, f, hne, hnon, ?_⟩
  · rw [iInf_adjSet_congr_adj hw v f]
  · rw [← iInf_adjSet_congr_adj hw v f]

private lemma eq_axiom_iff {U : Type*} {P : Set U} {c c' : U} :
    (⟨P, c⟩ : InferenceRule U) = InferenceRule.axiom c' ↔ P = ∅ ∧ c = c' :=
  ⟨fun h => ⟨(congrArg InferenceRule.premises h).trans (InferenceRule.premises_axiom c'),
      (congrArg InferenceRule.conclusion h).trans (InferenceRule.conclusion_axiom c')⟩,
   fun ⟨hP, hc⟩ => InferenceRule.ext (hP.trans (InferenceRule.premises_axiom c').symm)
     (hc.trans (InferenceRule.conclusion_axiom c').symm)⟩

/-- Any rule in `distRules G w` concluding `(u, u, δ)` has `P = ∅` and `δ = 0`. -/
theorem distRules_self_rule_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (DistJudgement V)} {u : V} {δ : ℕ∞} :
    ⟨P, (u, u, δ)⟩ ∈ distRules G w ↔ P = ∅ ∧ δ = 0 :=
  ⟨fun h => by
    rcases h with ⟨v, hv⟩ | ⟨_, _, hne, _, hv⟩ | ⟨_, _, _, hne, _, hv⟩ <;>
      simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv
    · exact ⟨hv.1, hv.2.2.2⟩
    · obtain ⟨_, rfl, rfl, _⟩ := hv; exact absurd rfl hne
    · obtain ⟨_, rfl, rfl, _⟩ := hv; exact absurd rfl hne,
   fun ⟨hP, hδ⟩ => hP ▸ hδ ▸ Or.inl ⟨u, rfl⟩⟩

private lemma distRules_step_of_mem {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (DistJudgement V)} {v u : V} {δ : ℕ∞} {a : DistJudgement V}
    (hr : ⟨P, (v, u, δ)⟩ ∈ distRules G w) (ha : a ∈ P) :
    v ≠ u ∧ ∃ f : V → ℕ∞, P = (fun v' => (v', u, f v')) '' Digraph.adjSet G v ∧
      δ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + f v' := by
  rcases hr with ⟨_, hv₀⟩ | ⟨_, _, _, _, hv₀⟩ | ⟨_, _, f, hne, _, hv₀⟩ <;>
    simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv₀
  · rw [hv₀.1] at ha; cases ha
  · rw [hv₀.1] at ha; cases ha
  · obtain ⟨hP, rfl, rfl, rfl⟩ := hv₀; exact ⟨hne, f, hP, rfl⟩

private lemma distRules_ne_of_adj {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (DistJudgement V)} {v u v' : V} {δ : ℕ∞}
    (hr : ⟨P, (v, u, δ)⟩ ∈ distRules G w) (hne : v ≠ u) (hv' : G.Adj v v') :
    ∃ f : V → ℕ∞, P = (fun v'' => (v'', u, f v'')) '' Digraph.adjSet G v ∧
      δ = ⨅ v'' ∈ Digraph.adjSet G v, (w v v'' : ℕ∞) + f v'' := by
  rcases hr with ⟨_, hv₀⟩ | ⟨_, _, _, hemp, hv₀⟩ | ⟨_, _, f, _, _, hv₀⟩ <;>
    simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv₀
  · obtain ⟨_, rfl, rfl, _⟩ := hv₀; exact absurd rfl hne
  · obtain ⟨_, rfl, _⟩ := hv₀; have hmem : v' ∈ Digraph.adjSet G v := hv'
    rw [hemp] at hmem; cases hmem
  · obtain ⟨hP, rfl, rfl, rfl⟩ := hv₀; exact ⟨f, hP, rfl⟩

/-- Coaxioms for `distRules`: `(v, u, ⊤)` whenever `v ≠ u`. -/
def distCoaxioms (V : Type*) : Set (DistJudgement V) := { j | j.1 ≠ j.2.1 ∧ j.2.2 = ⊤ }

/-- Unfolding lemma for `distCoaxioms`. -/
theorem distCoaxioms_def (V : Type*) : distCoaxioms V = { j | j.1 ≠ j.2.1 ∧ j.2.2 = ⊤ } := by rfl

/-- Membership characterization for `distCoaxioms`. -/
@[simp, grind =] lemma mem_distCoaxioms_iff {v u : V} {δ : ℕ∞} :
    (v, u, δ) ∈ distCoaxioms V ↔ v ≠ u ∧ δ = ⊤ := Iff.rfl

/-- Intended semantic specification of `dist`: `(v, u, δ)` where `δ = graphDist G w v u`. -/
noncomputable def distSpec (G : _root_.Digraph V) (w : V → V → ℕ) : Set (DistJudgement V) :=
  { j | j.2.2 = graphDist G w j.1 j.2.1 }

/-- Unfolding lemma for `distSpec`. -/
theorem distSpec_def (G : _root_.Digraph V) (w : V → V → ℕ) :
    distSpec G w = { j | j.2.2 = graphDist G w j.1 j.2.1 } := by rfl

/-- Membership characterization for `distSpec`. -/
@[simp, grind =] lemma mem_distSpec_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {δ : ℕ∞} : (v, u, δ) ∈ distSpec G w ↔ δ = graphDist G w v u := Iff.rfl

end DistSystem

/-! ### Concrete 5-node weighted graph (Figure 2) -/

section ConcreteFiveNodeGraph

/-- Vertices of the concrete 5-node weighted graph illustrating zero-weight cycles. -/
inductive FiveNode : Type | a | b | c | d | e deriving DecidableEq

/-- Directed edges of the concrete 5-node graph (`a ↔ b`, `a → e`, `c → a`, `d → a`). -/
def fiveNodeGraph : _root_.Digraph FiveNode where
  Adj u v := (u = .a ∧ v = .b) ∨ (u = .a ∧ v = .e) ∨ (u = .b ∧ v = .a) ∨
    (u = .c ∧ v = .a) ∨ (u = .d ∧ v = .a)

/-- Adjacency characterization for `fiveNodeGraph`. -/
@[simp, grind =] lemma fiveNodeGraph_adj_iff (u v : FiveNode) :
    fiveNodeGraph.Adj u v ↔ (u = .a ∧ v = .b) ∨ (u = .a ∧ v = .e) ∨ (u = .b ∧ v = .a) ∨
      (u = .c ∧ v = .a) ∨ (u = .d ∧ v = .a) := Iff.rfl

/-- Edge weights on `fiveNodeGraph`. -/
def fiveNodeWeight : FiveNode → FiveNode → ℕ
  | .a, .e => 5 | .c, .a => 1 | .d, .a => 2 | _, _ => 0

@[simp] lemma fiveNodeGraph_adjSet_a :
    Digraph.adjSet fiveNodeGraph .a = {.b, .e} := by ext v; cases v <;> simp
@[simp] lemma fiveNodeGraph_adjSet_b :
    Digraph.adjSet fiveNodeGraph .b = {.a} := by ext v; cases v <;> simp
@[simp] lemma fiveNodeGraph_adjSet_c :
    Digraph.adjSet fiveNodeGraph .c = {.a} := by ext v; cases v <;> simp
@[simp] lemma fiveNodeGraph_adjSet_d :
    Digraph.adjSet fiveNodeGraph .d = {.a} := by ext v; cases v <;> simp
@[simp] lemma fiveNodeGraph_adjSet_e :
    Digraph.adjSet fiveNodeGraph .e = ∅ := by ext v; cases v <;> simp

/-- Every vertex in `fiveNodeGraph` has a finite out-neighborhood. -/
theorem fiveNodeGraph_finite (v : FiveNode) : (Digraph.adjSet fiveNodeGraph v).Finite := by
  cases v <;> simp [Set.finite_empty, Set.finite_singleton, Set.finite_insert]

private lemma fiveNode_pathWeight_ge_five :
    ∀ (p : List FiveNode), Digraph.IsGraphPath fiveNodeGraph p →
      p.head? ≠ some .e → p.getLast? = some .e → 5 ≤ pathWeight fiveNodeWeight p
  | [], hp, _, _ => absurd rfl hp.1
  | [_], _, hhead, hlast => by simp_all
  | x :: y :: t, hp, _, hlast => by
    obtain ⟨hxy, hyt⟩ := Digraph.isGraphPath_cons_cons.mp hp
    by_cases hye : y = .e
    · subst hye; obtain rfl : x = .a := by cases x <;> simp at hxy; rfl
      simp [fiveNodeWeight]
    · have := fiveNode_pathWeight_ge_five (y :: t) hyt (by simp [hye])
        (by simpa [List.getLast?_cons_cons] using hlast)
      simp only [pathWeight_cons_cons]; omega

/-- In `fiveNodeGraph`, the weighted distance from `c` to `e` is `6`. -/
theorem fiveNode_graphDist_c_e : graphDist fiveNodeGraph fiveNodeWeight .c .e = 6 := by
  refine le_antisymm ?_ (le_graphDist_iff.mpr fun p hp => ?_)
  · simpa [fiveNodeWeight] using graphDist_le_pathWeight (G := fiveNodeGraph)
      (w := fiveNodeWeight) (p := [.c, .a, .e]) (by simp)
  · rcases isPathFromTo_uncons hp with ⟨_, hce⟩ | ⟨w, q, rfl, hcw, hq⟩
    · cases hce
    · obtain rfl : w = .a := by simpa using (hcw : w ∈ Digraph.adjSet fiveNodeGraph .c)
      have h5 := fiveNode_pathWeight_ge_five q hq.1 (by rw [hq.2.1]; decide) hq.2.2
      rw [pathWeight_cons_enat fiveNodeWeight hq]
      have hca : fiveNodeWeight .c .a = 1 := rfl
      rw [hca]; exact_mod_cast (by omega : 6 ≤ 1 + pathWeight fiveNodeWeight q)

private lemma fiveNode_head_eq_d :
    ∀ q : List FiveNode, Digraph.IsGraphPath fiveNodeGraph q →
      q.getLast? = some .d → q.head? = some .d
  | [], hp, _ => absurd rfl hp.1
  | [_], _, hlast => hlast
  | x :: y :: t, hp, hlast => by
    obtain ⟨hxy, hyt⟩ := Digraph.isGraphPath_cons_cons.mp hp
    have hlast' : (y :: t).getLast? = some .d := by simpa [List.getLast?_cons_cons] using hlast
    obtain rfl : y = .d := Option.some.inj (fiveNode_head_eq_d (y :: t) hyt hlast')
    cases x <;> simp at hxy

/-- In `fiveNodeGraph`, `d` is not reachable from `a`. -/
theorem fiveNode_not_reachable_a_d : ¬ Reachable fiveNodeGraph .a .d := by
  rintro ⟨p, hp⟩; have heq := fiveNode_head_eq_d p hp.1 hp.2.2
  rw [hp.2.1] at heq; exact absurd (Option.some.inj heq) (by decide)

/-- In `fiveNodeGraph`, `coind` derives `(c, e, 1 + δ₁)` for every `δ₁ ≤ 5`. -/
theorem fiveNode_c_e_mem_coind {δ₁ : ℕ∞} (hδ₁ : δ₁ ≤ 5) :
    (FiveNode.c, FiveNode.e, 1 + δ₁) ∈ (distRules fiveNodeGraph fiveNodeWeight).coind := by
  let S : Set (DistJudgement FiveNode) :=
    {(.c, .e, 1 + δ₁), (.a, .e, δ₁), (.b, .e, δ₁), (.e, .e, 0)}
  refine InferenceSystem.coind_principle (S := S) ?_ (Or.inl rfl)
  rintro j (rfl | rfl | rfl | rfl)
  · refine ⟨_, Or.inr (Or.inr ⟨.c, .e, fun _ => δ₁, by decide, ⟨.a, by simp⟩, rfl⟩),
      by rintro _ ⟨v', hv', rfl⟩; obtain rfl : v' = .a := by simpa using hv'
         exact Or.inr (Or.inl rfl), by simp [fiveNodeWeight]⟩
  · let f : FiveNode → ℕ∞ := fun v' => if v' = .e then 0 else δ₁
    have hinf : (⨅ v' ∈ Digraph.adjSet fiveNodeGraph .a,
        (fiveNodeWeight .a v' : ℕ∞) + f v') = δ₁ :=
      le_antisymm (iInf₂_le_of_le .b (by simp) (by simp [fiveNodeWeight, f]))
        (le_iInf₂ fun v' hv' => (by simpa using hv' : v' = .b ∨ v' = .e).elim
          (fun h => by subst h; simp [fiveNodeWeight, f])
          (fun h => by subst h; simpa [fiveNodeWeight, f] using hδ₁))
    refine ⟨_, Or.inr (Or.inr ⟨.a, .e, f, by decide, ⟨.b, by simp⟩, rfl⟩),
      by rintro _ ⟨v', hv', rfl⟩; rcases (by simpa using hv' : v' = .b ∨ v' = .e) with rfl | rfl
         · exact Or.inr (Or.inr (Or.inl (by simp [f])))
         · exact Or.inr (Or.inr (Or.inr (by simp [f]))), by rw [hinf]⟩
  · refine ⟨_, Or.inr (Or.inr ⟨.b, .e, fun _ => δ₁, by decide, ⟨.a, by simp⟩, rfl⟩),
      by rintro _ ⟨v', hv', rfl⟩; obtain rfl : v' = .a := by simpa using hv'
         exact Or.inr (Or.inl rfl), by simp [fiveNodeWeight]⟩
  · exact ⟨_, Or.inl ⟨.e, rfl⟩, Set.empty_subset _, rfl⟩

/-- For every `d ∈ {1, ..., 5}`, `(c, e, d)` is coinductively derivable in `distRules`. -/
theorem fiveNode_c_e_nat_mem_coind {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) :
    (FiveNode.c, FiveNode.e, (d : ℕ∞)) ∈ (distRules fiveNodeGraph fiveNodeWeight).coind := by
  have h1 : (d : ℕ∞) = 1 + ((d - 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have hle : ((d - 1 : ℕ) : ℕ∞) ≤ 5 := by exact_mod_cast (by omega : d - 1 ≤ 5)
  rw [h1]; exact fiveNode_c_e_mem_coind hle

/-- In `fiveNodeGraph`, `coind` derives `(a, d, δ)` for every `δ : ℕ∞`. -/
theorem fiveNode_a_d_mem_coind (δ : ℕ∞) :
    (FiveNode.a, FiveNode.d, δ) ∈ (distRules fiveNodeGraph fiveNodeWeight).coind := by
  let S : Set (DistJudgement FiveNode) := {(.a, .d, δ), (.b, .d, δ), (.e, .d, ⊤)}
  refine InferenceSystem.coind_principle (S := S) ?_ (Or.inl rfl)
  rintro j (rfl | rfl | rfl)
  · let f : FiveNode → ℕ∞ := fun v' => if v' = .e then ⊤ else δ
    have hinf : (⨅ v' ∈ Digraph.adjSet fiveNodeGraph .a,
        (fiveNodeWeight .a v' : ℕ∞) + f v') = δ :=
      le_antisymm (iInf₂_le_of_le .b (by simp) (by simp [fiveNodeWeight, f]))
        (le_iInf₂ fun v' hv' => (by simpa using hv' : v' = .b ∨ v' = .e).elim
          (fun h => by subst h; simp [fiveNodeWeight, f])
          (fun h => by subst h; simp [fiveNodeWeight, f]))
    refine ⟨_, Or.inr (Or.inr ⟨.a, .d, f, by decide, ⟨.b, by simp⟩, rfl⟩),
      by rintro _ ⟨v', hv', rfl⟩; rcases (by simpa using hv' : v' = .b ∨ v' = .e) with rfl | rfl
         · exact Or.inr (Or.inl (by simp [f]))
         · exact Or.inr (Or.inr (by simp [f])), by rw [hinf]⟩
  · refine ⟨_, Or.inr (Or.inr ⟨.b, .d, fun _ => δ, by decide, ⟨.a, by simp⟩, rfl⟩),
      by rintro _ ⟨v', hv', rfl⟩; obtain rfl : v' = .a := by simpa using hv'
         exact Or.inl rfl, by simp [fiveNodeWeight]⟩
  · exact ⟨_, Or.inr (Or.inl ⟨.e, .d, by decide, fiveNodeGraph_adjSet_e, rfl⟩),
      Set.empty_subset _, rfl⟩

end ConcreteFiveNodeGraph

/-! ### Completeness of `dist` -/

section DistCompleteness

variable {V : Type*}

/-- `distSpec G w` is consistent with respect to `distRules G w`. -/
theorem isConsistent_distSpec (G : _root_.Digraph V) (w : V → V → ℕ) :
    (distRules G w).IsConsistent (distSpec G w) := by
  rintro ⟨v, u, δ⟩ hmem; rw [mem_distSpec_iff] at hmem; subst hmem
  by_cases hvu : v = u
  · subst hvu; rw [graphDist_self]
    exact ⟨InferenceRule.axiom (v, v, 0), Or.inl ⟨v, rfl⟩, Set.empty_subset _, rfl⟩
  · by_cases hadj : (Digraph.adjSet G v).Nonempty
    · let f : V → ℕ∞ := fun v' => graphDist G w v' u
      exact ⟨_, Or.inr (Or.inr ⟨v, u, f, hvu, hadj, rfl⟩),
        by rintro _ ⟨v', _, rfl⟩; exact rfl, by dsimp [f]; rw [← graphDist_eq_iInf w hvu]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hadj
      rw [graphDist_eq_top_iff.mpr (not_reachable_of_adjSet_eq_empty hvu hadj)]
      exact ⟨_, Or.inr (Or.inl ⟨v, u, hvu, hadj, rfl⟩), Set.empty_subset _, rfl⟩

private lemma distSpec_path_mem_ind_extendWith {G : _root_.Digraph V} {w : V → V → ℕ} {u : V} :
    ∀ (n : ℕ) (v : V) (p : List V),
      p.length = n + 1 → IsPathFromTo G v u p → (pathWeight w p : ℕ∞) = graphDist G w v u →
        (v, u, graphDist G w v u) ∈ ((distRules G w).extendWith (distCoaxioms V)).ind
  | 0, v, p, hlen, hp, _ => by
    obtain ⟨_, rfl⟩ := isPathFromTo_length_one hp hlen; rw [graphDist_self]
    exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, v, 0),
      InferenceSystem.subset_extendWith _ _ (Or.inl ⟨v, rfl⟩), Set.empty_subset _, rfl⟩
  | n + 1, v, p, hlen, hp, hmin => by
    by_cases hvu : v = u
    · subst hvu; rw [graphDist_self]
      exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, v, 0),
        InferenceSystem.subset_extendWith _ _ (Or.inl ⟨v, rfl⟩), Set.empty_subset _, rfl⟩
    · rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨v', q, rfl, hvv', hq⟩
      · exact absurd hvu' hvu
      · have hq_len : q.length = n + 1 := by simp only [List.length_cons] at hlen; omega
        have hq_min := pathWeight_tail_eq_graphDist hvv' hq hmin
        have ih := distSpec_path_mem_ind_extendWith n v' q hq_len hq hq_min
        classical
        let f : V → ℕ∞ :=
          fun v'' => if v'' = v' then graphDist G w v' u else if v'' = u then 0 else ⊤
        have hbranch := iInf_branch_eq_graphDist w hvv' hq hmin hq_min f
          (by simp [f]) (fun h => by simp [f, h.symm]) (fun _ h1 h2 => by simp [f, h1, h2])
        refine InferenceSystem.isClosed_ind _ ⟨_,
          InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inr ⟨v, u, f, hvu, ⟨v', hvv'⟩, rfl⟩)),
          fun _ ⟨v'', _, h⟩ => h ▸ ?_, by rw [hbranch]⟩
        by_cases hv''1 : v'' = v'
        · subst hv''1; simpa [f] using ih
        · by_cases hv''2 : v'' = u
          · subst hv''2; simp only [f, hv''1, ↓reduceIte]
            exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v'', v'', 0),
              InferenceSystem.subset_extendWith _ _ (Or.inl ⟨v'', rfl⟩), Set.empty_subset _, rfl⟩
          · simp only [f, hv''1, hv''2, ↓reduceIte]
            exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v'', u, ⊤),
              InferenceSystem.axiom_mem_extendWith (mem_distCoaxioms_iff.mpr ⟨hv''2, rfl⟩),
              Set.empty_subset _, rfl⟩

/-- Every judgement in `distSpec G w` has a well-founded derivation using coaxioms. -/
theorem distSpec_subset_ind_extendWith (G : _root_.Digraph V) (w : V → V → ℕ) :
    distSpec G w ⊆ ((distRules G w).extendWith (distCoaxioms V)).ind := by
  rintro ⟨v, u, δ⟩ hmem; rw [mem_distSpec_iff] at hmem; subst hmem
  by_cases hreach : Reachable G v u
  · obtain ⟨p, hp, hmin⟩ := exists_path_graphDist_eq (w := w) hreach
    exact distSpec_path_mem_ind_extendWith (p.length - 1) v p
      (Nat.sub_add_cancel hp.length_pos).symm hp hmin
  · have hvu : v ≠ u := by rintro rfl; exact hreach (reachable_self G v)
    rw [graphDist_eq_top_iff.mpr hreach]
    exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, u, ⊤),
      InferenceSystem.axiom_mem_extendWith (mem_distCoaxioms_iff.mpr ⟨hvu, rfl⟩),
      Set.empty_subset _, rfl⟩

/-- Completeness of `dist`: every valid distance judgement belongs to `gen`. -/
theorem dist_completeness (G : _root_.Digraph V) (w : V → V → ℕ) :
    distSpec G w ⊆ (distRules G w).gen (distCoaxioms V) :=
  InferenceSystem.bounded_coinduction (isConsistent_distSpec G w)
    (distSpec_subset_ind_extendWith G w)

/-- For any `v, u : V`, `(v, u, graphDist G w v u)` is derivable in `distRules G w`. -/
theorem graphDist_mem_gen_distRules (G : _root_.Digraph V) (w : V → V → ℕ) (v u : V) :
    (v, u, graphDist G w v u) ∈ (distRules G w).gen (distCoaxioms V) :=
  dist_completeness G w rfl

end DistCompleteness

/-! ### Proof-tree facts (Facts 6.1–6.4), counterexamples, sharp repair, and soundness -/

section DistSoundness

variable {V : Type*}

/-- The 2-vertex directed cycle `0 ↔ 1` on `Fin 2`, witnessing the non-first-arrival counterexample
to the unguarded forward direction of Fact 6.1. -/
def starOneCounterGraph : _root_.Digraph (Fin 2) where Adj a b := a ≠ b

/-- Unit edge-weight function `1` on `starOneCounterGraph`. -/
def starOneCounterWeight : Fin 2 → Fin 2 → ℕ := fun _ _ => 1

/-- Every vertex of `starOneCounterGraph` has a finite out-neighborhood. -/
theorem starOneCounterGraph_finite (v : Fin 2) :
    (Digraph.adjSet starOneCounterGraph v).Finite := Set.toFinite _

private lemma singleton_dist_isProofTree {G : _root_.Digraph V} {w : V → V → ℕ} (v : V) :
    (⟨(v, v, 0), default⟩ : CITree (DistJudgement V)).IsProofTree (distRules G w) := by
  intro α hα; obtain rfl : α = [] := hα
  have hch : (⟨(v, v, 0), default⟩ : CITree (DistJudgement V)).children [] = ∅ := by
    ext x; simp only [CITree.mem_children, List.nil_append, Set.mem_empty_iff_false, iff_false]
    exact fun hx => by have := congrArg List.length (hx : [x] = []); simp at this
  change ⟨(⟨(v, v, 0), default⟩ : CITree _).children [], _⟩ ∈ distRules G w
  rw [hch]; exact Or.inl ⟨v, rfl⟩

/-- The unique proof tree for `(0, 0, 0)` in `starOneCounterGraph`: a single root node `[]`. -/
def starOneCounterTree : CITree (DistJudgement (Fin 2)) := ⟨(0, 0, 0), default⟩

/-- `starOneCounterTree` is a valid proof tree in `distRules`. -/
theorem starOneCounterTree_isProofTree :
    starOneCounterTree.IsProofTree (distRules starOneCounterGraph starOneCounterWeight) :=
  singleton_dist_isProofTree 0

/-- `[0, 1, 0]` is a path from `0` to `0` of edge-length `2` in `starOneCounterGraph`. -/
theorem starOneCounterPath_isPathFromTo :
    IsPathFromTo starOneCounterGraph 0 0 [0, 1, 0] ∧ ([0, 1, 0] : List (Fin 2)).length - 1 = 2 :=
  ⟨⟨⟨by simp, by simp [starOneCounterGraph]⟩, rfl, rfl⟩, rfl⟩

/-- Diagonal counterexample to unguarded Fact 6.1: `starOneCounterTree` is a proof tree for
`(0, 0, 0)` and `[0, 1, 0]` is a path from `0` to `0` of edge-length `2`, yet `starOneCounterTree`
has no node at depth `2`. -/
theorem fact_starone_counterexample :
    ¬ ∃ α ∈ starOneCounterTree.paths,
        α.length = 2 ∧ starOneCounterTree.nodeLabel α = (0, 0, 0) := by
  rintro ⟨α, hα, hlen, _⟩; obtain rfl : α = [] := hα; simp at hlen

/-- Stronger diagonal counterexample to unguarded Fact 6.1: *no* proof tree `t` for `(0, 0, 0)` in
`starOneCounterGraph` has a node at depth `2` labelled `(0, 0, 0)`. -/
theorem fact_starone_counterexample_all (t : CITree (DistJudgement (Fin 2)))
    (ht : t.IsProofTree (distRules starOneCounterGraph starOneCounterWeight))
    (hroot : t.root = (0, 0, 0)) :
    ¬ ∃ α ∈ t.paths, α.length = 2 ∧ t.nodeLabel α = (0, 0, 0) := by
  rintro ⟨_ | ⟨a, β⟩, hα, hlen, _⟩; · simp at hlen
  have ha : a ∈ t.children [] := t.paths.mem_of_append (β := β) (by simpa using hα)
  have hr := ht.root_rule_mem; rw [hroot, distRules_self_rule_iff] at hr
  rw [hr.1] at ha; exact ha

/-- Non-diagonal counterexample (`v ≠ u`) to unguarded **Fact 6.1** (`examples.tex:367-369`):
`[0, 1, 0, 1]` is a path from `0` to `1` of edge-length `3` in `starOneCounterGraph`, yet *no*
proof tree `t` for `(0, 1, δ)` has a node at depth `3` labelled `(1, 1, 0)`. -/
theorem fact_starone_counterexample_ne (δ : ℕ∞) (t : CITree (DistJudgement (Fin 2)))
    (ht : t.IsProofTree (distRules starOneCounterGraph starOneCounterWeight))
    (hroot : t.root = (0, 1, δ)) :
    IsPathFromTo starOneCounterGraph 0 1 [0, 1, 0, 1] ∧
      ([0, 1, 0, 1] : List (Fin 2)).length - 1 = 3 ∧
      ¬ ∃ α ∈ t.paths, α.length = 3 ∧ t.nodeLabel α = (1, 1, 0) := by
  refine ⟨⟨⟨by simp, by simp [starOneCounterGraph]⟩, rfl, rfl⟩, rfl, ?_⟩
  rintro ⟨α, hα, hlen, _⟩; rcases α with _ | ⟨a, _ | ⟨b, γ⟩⟩ <;> try (simp at hlen; done)
  have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := b :: γ) (by simpa using hα)
  have hab : [a] ++ [b] ∈ t.paths := t.paths.mem_of_append (β := γ) (by simpa using hα)
  have hr0 := ht.root_rule_mem; rw [hroot] at hr0
  obtain ⟨_, f, hch, _⟩ := distRules_step_of_mem hr0 (by exact ha)
  have ha_ch : a ∈ t.children [] := ha; rw [hch] at ha_ch; obtain ⟨v', hv', rfl⟩ := ha_ch
  obtain rfl : v' = 1 := by have : (0 : Fin 2) ≠ v' := hv'; omega
  have hr1 := (ht.subtree [(1, 1, f 1)] ha).root_rule_mem
  have hsub_root : (t.subtree [(1, 1, f 1)] ha).root = (1, 1, f 1) := by simp
  rw [hsub_root, distRules_self_rule_iff] at hr1
  have hb_ch : b ∈ (t.subtree [(1, 1, f 1)] ha).children [] := by
    simpa [CITree.mem_children, CITree.paths_subtree, TreeLanguage.mem_subAt] using hab
  rw [hr1.1] at hb_ch; exact hb_ch

/-- Non-vacuity witness for `fact_starone_counterexample_ne`: `(0, 1, 1)` admits a valid proof
tree in `distRules starOneCounterGraph starOneCounterWeight`. -/
theorem starOneCounter_exists_proofTree_ne :
    ∃ t : CITree (DistJudgement (Fin 2)),
      t.IsProofTree (distRules starOneCounterGraph starOneCounterWeight) ∧ t.root = (0, 1, 1) := by
  let s : CITree (DistJudgement (Fin 2)) := ⟨(1, 1, 0), default⟩
  refine ⟨CITree.ruleStack (0, 1, 1) {s}, CITree.ruleStack_isProofTree (Set.injOn_singleton _ _)
    ?_ (fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ singleton_dist_isProofTree 1), rfl⟩
  have hadj : Digraph.adjSet starOneCounterGraph 0 = {1} := by
    ext x; fin_cases x <;> simp [starOneCounterGraph]
  refine Or.inr (Or.inr ⟨0, 1, fun _ => 0, by decide, ⟨1, by simp [hadj]⟩, ?_⟩)
  simp [hadj, s, starOneCounterWeight]

/-- Backward implication of **Fact 6.1** (`examples.tex:367-369`), producing a first-arrival
path. -/
theorem fact_starone_left {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {n : ℕ} {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)} {α : List (DistJudgement V)},
      t.IsProofTree (distRules G w) → t.root = (v, u, δ) →
        α ∈ t.paths → α.length = n → t.nodeLabel α = (u, u, 0) →
          ∃ p : List V, IsPathFromTo G v u p ∧ p.length = n + 1 ∧ IsFirstArrivalPath u p
  | 0, _, _, _, _, α, _, hroot, _, hlen, hlab => by
    obtain rfl := List.length_eq_zero_iff.mp hlen; rw [CITree.nodeLabel_nil, hroot] at hlab
    obtain ⟨rfl, _⟩ := Prod.mk.inj hlab
    exact ⟨[_], isPathFromTo_singleton G _, rfl, isFirstArrivalPath_singleton _ _⟩
  | n + 1, v, u, δ, t, α, ht, hroot, hα, hlen, hlab => by
    cases α with
    | nil => simp at hlen
    | cons a β =>
      have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := β) (by simpa using hα)
      have hr := ht.root_rule_mem; rw [hroot] at hr
      obtain ⟨hne, f, hch, _⟩ := distRules_step_of_mem hr (by exact ha)
      have ha_ch : a ∈ t.children [] := ha; rw [hch] at ha_ch; obtain ⟨v', hv', rfl⟩ := ha_ch
      obtain ⟨q, hq_path, hq_len, hq_fa⟩ := fact_starone_left (ht.subtree [(v', u, f v')] ha)
        (by simp : (t.subtree [(v', u, f v')] ha).root = (v', u, f v'))
        (by simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hα)
        (by simpa using hlen) (by simpa [CITree.nodeLabel_subtree] using hlab)
      exact ⟨v :: q, isPathFromTo_cons_of_adj hv' hq_path, by simp [hq_len],
        isFirstArrivalPath_cons_of_ne hne hq_path.ne_nil hq_fa⟩

/-- Unrestricted backward implication of **Fact 6.1** (`examples.tex:367-369`). -/
theorem fact_starone_left' {G : _root_.Digraph V} {w : V → V → ℕ}
    {n : ℕ} {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)}
    (ht : t.IsProofTree (distRules G w)) (hroot : t.root = (v, u, δ))
    (hnode : ∃ α ∈ t.paths, α.length = n ∧ t.nodeLabel α = (u, u, 0)) :
    ∃ p : List V, IsPathFromTo G v u p ∧ p.length = n + 1 :=
  let ⟨_, hα, hlen, hlab⟩ := hnode
  let ⟨p, hp, hplen, _⟩ := fact_starone_left ht hroot hα hlen hlab; ⟨p, hp, hplen⟩

/-- Repaired forward implication of **Fact 6.1** (`examples.tex:367-369`) for first-arrival
paths. -/
theorem fact_starone_right_of_firstArrival {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {n : ℕ} {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)} {p : List V},
      t.IsProofTree (distRules G w) → t.root = (v, u, δ) →
        IsPathFromTo G v u p → p.length = n + 1 → IsFirstArrivalPath u p →
          ∃ α ∈ t.paths, α.length = n ∧ t.nodeLabel α = (u, u, 0)
  | 0, _, _, _, t, p, ht, hroot, hp, hlen, _ => by
    obtain ⟨_, rfl⟩ := isPathFromTo_length_one hp hlen
    have hr := ht.root_rule_mem; rw [hroot, distRules_self_rule_iff] at hr
    exact ⟨[], t.paths.root_mem, rfl, by rw [CITree.nodeLabel_nil, hroot, hr.2]⟩
  | n + 1, v, u, δ, t, p, ht, hroot, hp, hlen, hfa => by
    have hvu : v ≠ u := isFirstArrivalPath_head_ne hp hfa (by omega)
    rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨v', q, rfl, hvv', hq⟩
    · exact absurd hvu' hvu
    · have hq_len : q.length = n + 1 := by simp only [List.length_cons] at hlen; omega
      have hr := ht.root_rule_mem; rw [hroot] at hr
      obtain ⟨f, hch, _⟩ := distRules_ne_of_adj hr hvu hvv'
      have ha : [(v', u, f v')] ∈ t.paths := by
        change (v', u, f v') ∈ t.children []; rw [hch]; exact ⟨v', hvv', rfl⟩
      obtain ⟨β, hβ, hβ_len, hβ_lab⟩ := fact_starone_right_of_firstArrival
        (ht.subtree [(v', u, f v')] ha)
        (by simp : (t.subtree [(v', u, f v')] ha).root = (v', u, f v'))
        hq hq_len (isFirstArrivalPath_tail hfa)
      exact ⟨(v', u, f v') :: β, by simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hβ,
        by simp [hβ_len], by simpa [CITree.nodeLabel_subtree] using hβ_lab⟩

/-- Sharp equivalence repairing **Fact 6.1** (`examples.tex:367-369`). -/
theorem fact_starone_repaired_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)} (n : ℕ)
    (ht : t.IsProofTree (distRules G w)) (hroot : t.root = (v, u, δ)) :
    (∃ p : List V, IsPathFromTo G v u p ∧ p.length = n + 1 ∧ IsFirstArrivalPath u p) ↔
      (∃ α ∈ t.paths, α.length = n ∧ t.nodeLabel α = (u, u, 0)) :=
  ⟨fun ⟨_, hp, hlen, hfa⟩ => fact_starone_right_of_firstArrival ht hroot hp hlen hfa,
   fun ⟨_, hα, hlen, hlab⟩ => fact_starone_left ht hroot hα hlen hlab⟩

/-- Reachability corollary of repaired **Fact 6.1** (`examples.tex:367-369`). -/
theorem exists_node_zero_of_reachable {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)}
    (ht : t.IsProofTree (distRules G w)) (hroot : t.root = (v, u, δ))
    (hreach : Reachable G v u) : ∃ α ∈ t.paths, t.nodeLabel α = (u, u, 0) := by
  obtain ⟨_, hp⟩ := hreach
  obtain ⟨q, hq, _, _, hfa⟩ := exists_firstArrivalPath_of_isPathFromTo w hp
  obtain ⟨α, hα, _, hlab⟩ := fact_starone_right_of_firstArrival ht hroot hq
    (Nat.sub_add_cancel hq.length_pos).symm hfa
  exact ⟨α, hα, hlab⟩

private lemma fact_startwo_aux {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {α : List (DistJudgement V)} {v u : V} {t : CITree (DistJudgement V)},
      t.IsProofTree (distRules G w) → t.root = (v, u, ⊤) → α ∈ t.paths →
        ∃ v' : V, t.nodeLabel α = (v', u, ⊤)
  | [], _, _, _, _, hroot, _ => ⟨_, by simpa using hroot⟩
  | a :: β, v, u, t, ht, hroot, hα => by
    have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := β) (by simpa using hα)
    have hr := ht.root_rule_mem; rw [hroot] at hr
    obtain ⟨_, f, hch, hinf_eq⟩ := distRules_step_of_mem hr (by exact ha)
    have ha_ch : a ∈ t.children [] := ha; rw [hch] at ha_ch; obtain ⟨v', hv', rfl⟩ := ha_ch
    have hf_top : f v' = ⊤ := (ENat.add_eq_top.mp
      (top_le_iff.mp (hinf_eq.symm ▸ iInf₂_le v' hv'))).resolve_left (ENat.natCast_ne_top _)
    obtain ⟨v'', hv''⟩ := fact_startwo_aux (ht.subtree [(v', u, f v')] ha)
      (by simp [hf_top] : (t.subtree [(v', u, f v')] ha).root = (v', u, ⊤))
      (by simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hα)
    exact ⟨v'', by simpa [CITree.nodeLabel_subtree] using hv''⟩

/-- Existence-form of **Fact 6.2** (`examples.tex:390-392`): `t` is rooted at some `(v, u, ⊤)` iff
all nodes in `t` have the form `(v', u, ⊤)`. -/
theorem fact_startwo_exists {G : _root_.Digraph V} {w : V → V → ℕ}
    {u : V} {t : CITree (DistJudgement V)} (ht : t.IsProofTree (distRules G w)) :
    (∃ v : V, t.root = (v, u, ⊤)) ↔ ∀ α ∈ t.paths, ∃ v' : V, t.nodeLabel α = (v', u, ⊤) :=
  ⟨fun ⟨_, hroot⟩ α hα => fact_startwo_aux ht hroot hα,
   fun hall => by simpa using hall [] t.paths.root_mem⟩

/-- **Fact 6.2** (`examples.tex:390-392`): for any proof tree `t` for `(v, u, δ)`, `δ = ⊤` iff
every node in `t` has label `(v', u, ⊤)` for some `v'`. -/
theorem fact_startwo {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)}
    (ht : t.IsProofTree (distRules G w)) (hroot : t.root = (v, u, δ)) :
    δ = ⊤ ↔ ∀ α ∈ t.paths, ∃ v' : V, t.nodeLabel α = (v', u, ⊤) :=
  ⟨fun h α hα => fact_startwo_aux ht (h ▸ hroot) hα,
   fun hall => by
     obtain ⟨v', hv'⟩ := hall [] t.paths.root_mem
     rw [CITree.nodeLabel_nil, hroot] at hv'; exact congrArg (·.2.2) hv'⟩

/-- **Fact 6.3** (`examples.tex:406-408`): if `(v, u, d)` with `d : ℕ` has an approximated proof
tree, then there exists a path `p` from `v` to `u` with weight `d`. -/
theorem fact_starthree {G : _root_.Digraph V} {w : V → V → ℕ}
    {n : ℕ} {v u : V} {d : ℕ} {t : CITree (DistJudgement V)}
    (ht : IsApproxProofTree (distRules G w) (distCoaxioms V) n t)
    (hroot : t.root = (v, u, (d : ℕ∞))) :
    ∃ p : List V, IsPathFromTo G v u p ∧ pathWeight w p = d := by
  have hind := (mem_ind_iff_exists_wf_proofTree ((distRules G w).extendWith (distCoaxioms V))
    (v, u, (d : ℕ∞))).mpr
    ⟨t, isApproxProofTree_isProofTree_extendWith ht, isApproxProofTree_isWellFounded ht, hroot⟩
  let C : Set (DistJudgement V) :=
    { j | ∀ d₀ : ℕ, j.2.2 = d₀ → ∃ p : List V, IsPathFromTo G j.1 j.2.1 p ∧ pathWeight w p = d₀ }
  refine InferenceSystem.ind_principle (S := C)
    ((InferenceSystem.isClosed_iff_forall _ C).mpr ?_) hind d rfl
  rintro r (hr | ⟨⟨_, _, _⟩, hc, rfl⟩) hprem
  · rcases hr with ⟨v₀, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v₀, u₀, f, _, hadj, rfl⟩
    · intro d₀ hd0; obtain rfl : d₀ = 0 := ENat.natCast_inj.mp hd0.symm
      exact ⟨[v₀], isPathFromTo_singleton G v₀, rfl⟩
    · intro d₀ hd0; exact absurd hd0 (ENat.top_ne_natCast d₀)
    · intro d₀ hd0
      change (⨅ v' ∈ Digraph.adjSet G v₀, (w v₀ v' : ℕ∞) + f v') = (d₀ : ℕ∞) at hd0
      let g : Digraph.adjSet G v₀ → ℕ∞ := fun x => (w v₀ x.1 : ℕ∞) + f x.1
      have : Nonempty (Digraph.adjSet G v₀) := ⟨⟨hadj.some, hadj.some_mem⟩⟩
      obtain ⟨⟨v', hv'⟩, hv'_eq⟩ := ENat.exists_eq_iInf g
      have hinf_sub : (⨅ x : Digraph.adjSet G v₀, g x) =
          ⨅ v'' ∈ Digraph.adjSet G v₀, (w v₀ v'' : ℕ∞) + f v'' :=
        le_antisymm (le_iInf₂ fun v'' hv'' => iInf_le g ⟨v'', hv''⟩)
          (le_iInf fun ⟨v'', hv''⟩ => iInf₂_le v'' hv'')
      have hsum_eq : (w v₀ v' : ℕ∞) + f v' = (d₀ : ℕ∞) := by
        change g ⟨v', hv'⟩ = _; rw [hv'_eq, hinf_sub, hd0]
      have hf_ne : f v' ≠ ⊤ := fun htop => by
        rw [htop, add_top] at hsum_eq; exact ENat.top_ne_natCast d₀ hsum_eq
      obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp hf_ne
      obtain ⟨p', hp', hpw'⟩ := hprem (a := (v', u₀, f v')) ⟨v', hv', rfl⟩ d' hd'.symm
      exact ⟨v₀ :: p', isPathFromTo_cons_of_adj hv' hp', by
        rw [pathWeight_cons_of_isPathFromTo w hp', hpw']
        exact ENat.natCast_inj.mp (by simpa [Nat.cast_add, hd'] using hsum_eq)⟩
  · intro d₀ hd0; rw [(mem_distCoaxioms_iff.mp hc).2] at hd0
    exact absurd hd0 (ENat.top_ne_natCast d₀)

/-- **Fact 6.4** (`examples.tex:416-418`): if `(v, u, δ)` has an approximated proof tree of level
`n`, then `δ` is at most the weight of any path `p` from `v` to `u` with `p.length ≤ n + 1`. -/
theorem fact_starfour {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {n : ℕ} {v u : V} {δ : ℕ∞} {t : CITree (DistJudgement V)} {p : List V},
      IsApproxProofTree (distRules G w) (distCoaxioms V) n t →
        t.root = (v, u, δ) → IsPathFromTo G v u p → p.length ≤ n + 1 →
          δ ≤ (pathWeight w p : ℕ∞)
  | n, v, u, δ, t, p, ht, hroot, hp, hlen => by
    by_cases hvu : v = u
    · subst hvu
      have hr := (isApproxProofTree_isProofTree_extendWith ht).root_rule_mem; rw [hroot] at hr
      rcases hr with hr_dist | ⟨⟨_, _, _⟩, hc, heq⟩
      · rw [(distRules_self_rule_iff.mp hr_dist).2]; exact zero_le
      · symm at heq; simp only [eq_axiom_iff, Prod.mk.injEq] at heq
        obtain ⟨_, rfl, rfl, _⟩ := heq; exact absurd rfl (mem_distCoaxioms_iff.mp hc).1
    · cases n with
      | zero =>
        have hp_one : p.length = 1 := by have := hp.length_pos; omega
        exact absurd (isPathFromTo_length_one hp hp_one).2 hvu
      | succ n =>
        rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨v', q, rfl, hvv', hq⟩
        · exact absurd hvu' hvu
        · obtain ⟨⟨P, c⟩, hr, T, _, hroot_T, hsub, rfl⟩ := ht
          simp only [CITree.root_ruleStack] at hroot; obtain rfl : c = (v, u, δ) := hroot
          obtain ⟨f, hP, hδ_eq⟩ := distRules_ne_of_adj hr hvu hvv'
          obtain ⟨s, hs, hs_root⟩ : (v', u, f v') ∈ CITree.root '' T := by
            rw [hroot_T, hP]; exact ⟨v', hvv', rfl⟩
          have ih := fact_starfour (hsub s hs) hs_root hq
            (by simp only [List.length_cons] at hlen; omega)
          exact ((hδ_eq ▸ iInf₂_le v' hvv').trans (add_le_add le_rfl ih)).trans_eq
            (pathWeight_cons_enat w hq).symm

/-- Soundness of `dist`: every derivable judgement `(v, u, δ)` satisfies `δ = graphDist G w v u`.
-/
theorem dist_soundness {G : _root_.Digraph V} {w : V → V → ℕ} {v u : V} {δ : ℕ∞}
    (hgen : (v, u, δ) ∈ (distRules G w).gen (distCoaxioms V)) : δ = graphDist G w v u := by
  obtain ⟨t, ht, hroot, happrox⟩ := (mem_gen_iff_exists_proofTree_forall_approxProofTree
    (distRules G w) (distCoaxioms V) (v, u, δ)).mp hgen
  cases δ with
  | top =>
    symm; rw [graphDist_eq_top_iff]; intro hreach
    obtain ⟨α, hα, hlab⟩ := exists_node_zero_of_reachable ht hroot hreach
    obtain ⟨v', hv'⟩ := (fact_startwo ht hroot).mp rfl α hα
    rw [hlab] at hv'; exact ENat.zero_ne_top (congrArg (·.2.2) hv')
  | coe d =>
    have happ_n : ∀ n : ℕ, ∃ t' : CITree (DistJudgement V),
        IsApproxProofTree (distRules G w) (distCoaxioms V) n t' ∧ t'.root = (v, u, (d : ℕ∞)) :=
      fun n => by simpa [hroot] using happrox [] t.paths.root_mem n
    obtain ⟨t₀, ht₀, ht₀_root⟩ := happ_n 0; obtain ⟨q, hq, hqw⟩ := fact_starthree ht₀ ht₀_root
    refine le_antisymm (le_graphDist_iff.mpr fun p hp => ?_)
      (by simpa [hqw] using graphDist_le_pathWeight (w := w) hq)
    obtain ⟨tₙ, htₙ, htₙ_root⟩ := happ_n p.length
    exact fact_starfour htₙ htₙ_root hp (Nat.le_succ p.length)

/-- Soundness and completeness characterization of `dist`. -/
theorem mem_gen_distRules_iff (G : _root_.Digraph V) (w : V → V → ℕ) (v u : V) (δ : ℕ∞) :
    (v, u, δ) ∈ (distRules G w).gen (distCoaxioms V) ↔ δ = graphDist G w v u :=
  ⟨dist_soundness, fun h => h ▸ graphDist_mem_gen_distRules G w v u⟩

/-- On the 5-node graph, `gen` rejects `(c, e, d)` for `d ≤ 5`. -/
theorem fiveNode_c_e_notMem_gen {d : ℕ} (hd : d ≤ 5) :
    (FiveNode.c, FiveNode.e, (d : ℕ∞)) ∉
      (distRules fiveNodeGraph fiveNodeWeight).gen (distCoaxioms FiveNode) := by
  rw [mem_gen_distRules_iff, fiveNode_graphDist_c_e]; intro heq
  have hd6 : d = 6 := ENat.natCast_inj.mp heq; omega

/-- On the 5-node graph, `(c, e, 6)` is derivable in `gen`. -/
theorem fiveNode_c_e_six_mem_gen :
    (FiveNode.c, FiveNode.e, 6) ∈
      (distRules fiveNodeGraph fiveNodeWeight).gen (distCoaxioms FiveNode) := by
  rw [mem_gen_distRules_iff, fiveNode_graphDist_c_e]

/-- On the 5-node graph, `gen` rejects `(a, d, δ)` for every `δ ≠ ⊤`. -/
theorem fiveNode_a_d_notMem_gen {δ : ℕ∞} (hδ : δ ≠ ⊤) :
    (FiveNode.a, FiveNode.d, δ) ∉
      (distRules fiveNodeGraph fiveNodeWeight).gen (distCoaxioms FiveNode) := by
  rw [mem_gen_distRules_iff, graphDist_eq_top_iff.mpr fiveNode_not_reachable_a_d]; exact hδ

/-- On the 5-node graph, `(a, d, ⊤)` is derivable in `gen`. -/
theorem fiveNode_a_d_top_mem_gen :
    (FiveNode.a, FiveNode.d, ⊤) ∈
      (distRules fiveNodeGraph fiveNodeWeight).gen (distCoaxioms FiveNode) := by
  rw [mem_gen_distRules_iff, graphDist_eq_top_iff.mpr fiveNode_not_reachable_a_d]

end DistSoundness

/-! ### Shortest-path inference system `minPath` (Figure 3) -/

section MinPathSystem

variable {V : Type*}

/-- Judgements `spath(v, u, α, δ)` where `α : Option (List V)` represents a path or `⊥` (`none`)
and `δ : ℕ∞` is the distance. -/
abbrev MinPathJudgement (V : Type*) : Type _ := V × V × Option (List V) × ℕ∞

/-- Inference rules for shortest paths `spath(v, u, α, δ)`. -/
def minPathRules (G : _root_.Digraph V) (w : V → V → ℕ) :
    InferenceSystem (MinPathJudgement V) :=
  { r | (∃ v : V, r = InferenceRule.axiom (v, v, some [v], 0)) ∨
        (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, none, ⊤)) ∨
        (∃ (v u : V) (α : V → Option (List V)) (δ : V → ℕ∞) (vᵢ : V),
          v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧ vᵢ ∈ Digraph.adjSet G v ∧
          (w v vᵢ : ℕ∞) + δ vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δ v' ∧
          r = ⟨(fun v' => (v', u, α v', δ v')) '' Digraph.adjSet G v,
               (v, u, (α vᵢ).map (v :: ·), (w v vᵢ : ℕ∞) + δ vᵢ)⟩) }

/-- Unfolding lemma for `minPathRules`. -/
theorem minPathRules_def (G : _root_.Digraph V) (w : V → V → ℕ) :
    minPathRules G w = { r | (∃ v : V, r = InferenceRule.axiom (v, v, some [v], 0)) ∨
      (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, none, ⊤)) ∨
      (∃ (v u : V) (α : V → Option (List V)) (δ : V → ℕ∞) (vᵢ : V),
        v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧ vᵢ ∈ Digraph.adjSet G v ∧
        (w v vᵢ : ℕ∞) + δ vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δ v' ∧
        r = ⟨(fun v' => (v', u, α v', δ v')) '' Digraph.adjSet G v,
             (v, u, (α vᵢ).map (v :: ·), (w v vᵢ : ℕ∞) + δ vᵢ)⟩) } := by rfl

/-- Characterization of rule membership in `minPathRules`. -/
@[simp, grind =] lemma mem_minPathRules_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {r : InferenceRule (MinPathJudgement V)} :
    r ∈ minPathRules G w ↔ (∃ v : V, r = InferenceRule.axiom (v, v, some [v], 0)) ∨
      (∃ v u : V, v ≠ u ∧ Digraph.adjSet G v = ∅ ∧ r = InferenceRule.axiom (v, u, none, ⊤)) ∨
      (∃ (v u : V) (α : V → Option (List V)) (δ : V → ℕ∞) (vᵢ : V),
        v ≠ u ∧ (Digraph.adjSet G v).Nonempty ∧ vᵢ ∈ Digraph.adjSet G v ∧
        (w v vᵢ : ℕ∞) + δ vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δ v' ∧
        r = ⟨(fun v' => (v', u, α v', δ v')) '' Digraph.adjSet G v,
             (v, u, (α vᵢ).map (v :: ·), (w v vᵢ : ℕ∞) + δ vᵢ)⟩) := Iff.rfl

/-- Modifying `w` off edges of `G` leaves `minPathRules G w` unchanged. -/
theorem minPathRules_congr_adj {G : _root_.Digraph V} {w₁ w₂ : V → V → ℕ}
    (hw : ∀ v u, G.Adj v u → w₁ v u = w₂ v u) : minPathRules G w₁ = minPathRules G w₂ := by
  ext r; simp only [mem_minPathRules_iff]; refine or_congr_right (or_congr_right ?_)
  constructor <;> rintro ⟨v, u, α, δ, vᵢ, hne, hnon, hmem, harg, rfl⟩ <;>
    refine ⟨v, u, α, δ, vᵢ, hne, hnon, hmem, ?_, ?_⟩
  · rw [← hw v vᵢ hmem, harg, iInf_adjSet_congr_adj hw v δ]
  · rw [hw v vᵢ hmem]
  · rw [hw v vᵢ hmem, harg, ← iInf_adjSet_congr_adj hw v δ]
  · rw [← hw v vᵢ hmem]

private lemma minPathRules_self_rule {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (MinPathJudgement V)} {u : V} {α : Option (List V)} {δ : ℕ∞}
    (hr : ⟨P, (u, u, α, δ)⟩ ∈ minPathRules G w) : P = ∅ ∧ α = some [u] ∧ δ = 0 := by
  rcases hr with ⟨v₀, hv₀⟩ | ⟨_, _, hne, _, hv₀⟩ | ⟨_, _, _, _, _, hne, _, _, _, hv₀⟩ <;>
    simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv₀
  · obtain ⟨hP, rfl, _, hα, hδ⟩ := hv₀; exact ⟨hP, hα, hδ⟩
  · obtain ⟨_, rfl, rfl, _⟩ := hv₀; exact absurd rfl hne
  · obtain ⟨_, rfl, rfl, _⟩ := hv₀; exact absurd rfl hne

private lemma minPathRules_step_of_mem {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (MinPathJudgement V)} {v u : V} {α : Option (List V)} {δ : ℕ∞}
    {a : MinPathJudgement V} (hr : ⟨P, (v, u, α, δ)⟩ ∈ minPathRules G w) (ha : a ∈ P) :
    v ≠ u ∧ ∃ (αf : V → Option (List V)) (δf : V → ℕ∞) (vᵢ : V), vᵢ ∈ Digraph.adjSet G v ∧
      (w v vᵢ : ℕ∞) + δf vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δf v' ∧
      P = (fun v' => (v', u, αf v', δf v')) '' Digraph.adjSet G v ∧
      α = (αf vᵢ).map (v :: ·) ∧ δ = (w v vᵢ : ℕ∞) + δf vᵢ := by
  rcases hr with ⟨_, hv₀⟩ | ⟨_, _, _, _, hv₀⟩ | ⟨_, _, αf, δf, vᵢ, hne, _, hvᵢ, harg, hv₀⟩ <;>
    simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv₀
  · rw [hv₀.1] at ha; cases ha
  · rw [hv₀.1] at ha; cases ha
  · obtain ⟨hP, rfl, rfl, hα, hδ⟩ := hv₀; exact ⟨hne, αf, δf, vᵢ, hvᵢ, harg, hP, hα, hδ⟩

private lemma minPathRules_ne_of_adj {G : _root_.Digraph V} {w : V → V → ℕ}
    {P : Set (MinPathJudgement V)} {v u v' : V} {α : Option (List V)} {δ : ℕ∞}
    (hr : ⟨P, (v, u, α, δ)⟩ ∈ minPathRules G w) (hne : v ≠ u) (hv' : G.Adj v v') :
    ∃ (αf : V → Option (List V)) (δf : V → ℕ∞) (vᵢ : V),
      (w v vᵢ : ℕ∞) + δf vᵢ = ⨅ v'' ∈ Digraph.adjSet G v, (w v v'' : ℕ∞) + δf v'' ∧
      P = (fun v'' => (v'', u, αf v'', δf v'')) '' Digraph.adjSet G v ∧
      δ = (w v vᵢ : ℕ∞) + δf vᵢ := by
  rcases hr with ⟨_, hv₀⟩ | ⟨_, _, _, hemp, hv₀⟩ | ⟨_, _, αf, δf, vᵢ, _, _, _, harg, hv₀⟩ <;>
    simp only [eq_axiom_iff, InferenceRule.mk.injEq, Prod.mk.injEq] at hv₀
  · obtain ⟨_, rfl, rfl, _⟩ := hv₀; exact absurd rfl hne
  · obtain ⟨_, rfl, _⟩ := hv₀; have hmem : v' ∈ Digraph.adjSet G v := hv'
    rw [hemp] at hmem; cases hmem
  · obtain ⟨hP, rfl, rfl, _, hδ⟩ := hv₀; exact ⟨αf, δf, vᵢ, harg, hP, hδ⟩

/-- Coaxioms for `minPathRules`: `(v, u, none, ⊤)` for all `v, u : V`. -/
def minPathCoaxioms (V : Type*) : Set (MinPathJudgement V) := { j | j.2.2.1 = none ∧ j.2.2.2 = ⊤ }

/-- Unfolding lemma for `minPathCoaxioms`. -/
theorem minPathCoaxioms_def (V : Type*) :
    minPathCoaxioms V = { j | j.2.2.1 = none ∧ j.2.2.2 = ⊤ } := by rfl

/-- Membership characterization for `minPathCoaxioms`. -/
@[simp, grind =] lemma mem_minPathCoaxioms_iff {v u : V} {α : Option (List V)} {δ : ℕ∞} :
    (v, u, α, δ) ∈ minPathCoaxioms V ↔ α = none ∧ δ = ⊤ := Iff.rfl

/-- Intended semantic specification of `minPath`. -/
noncomputable def minPathSpec (G : _root_.Digraph V) (w : V → V → ℕ) :
    Set (MinPathJudgement V) :=
  { j | (j.2.2.1 = none ∧ j.2.2.2 = ⊤ ∧ ¬ Reachable G j.1 j.2.1) ∨
        (∃ p : List V, j.2.2.1 = some p ∧ IsPathFromTo G j.1 j.2.1 p ∧
          IsFirstArrivalPath j.2.1 p ∧ j.2.2.2 = (pathWeight w p : ℕ∞) ∧
          j.2.2.2 = graphDist G w j.1 j.2.1) }

/-- Unfolding lemma for `minPathSpec`. -/
theorem minPathSpec_def (G : _root_.Digraph V) (w : V → V → ℕ) :
    minPathSpec G w =
      { j | (j.2.2.1 = none ∧ j.2.2.2 = ⊤ ∧ ¬ Reachable G j.1 j.2.1) ∨
            (∃ p : List V, j.2.2.1 = some p ∧ IsPathFromTo G j.1 j.2.1 p ∧
              IsFirstArrivalPath j.2.1 p ∧ j.2.2.2 = (pathWeight w p : ℕ∞) ∧
              j.2.2.2 = graphDist G w j.1 j.2.1) } := by rfl

/-- Membership characterization for `minPathSpec`. -/
@[simp, grind =] lemma mem_minPathSpec_iff {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {α : Option (List V)} {δ : ℕ∞} :
    (v, u, α, δ) ∈ minPathSpec G w ↔
      (α = none ∧ δ = ⊤ ∧ ¬ Reachable G v u) ∨
      (∃ p : List V, α = some p ∧ IsPathFromTo G v u p ∧ IsFirstArrivalPath u p ∧
        δ = (pathWeight w p : ℕ∞) ∧ δ = graphDist G w v u) := Iff.rfl

private lemma minPath_ind_extendWith_invariant {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {α : Option (List V)} {δ : ℕ∞}
    (hind : (v, u, α, δ) ∈ ((minPathRules G w).extendWith (minPathCoaxioms V)).ind) :
    (δ = ⊤ → α = none) ∧ (α = none → δ = ⊤) ∧
      ∀ p : List V, α = some p → ∃ d : ℕ, δ = (d : ℕ∞) ∧
        IsPathFromTo G v u p ∧ pathWeight w p = d ∧ IsFirstArrivalPath u p := by
  let C : Set (MinPathJudgement V) :=
    { j | (j.2.2.2 = ⊤ → j.2.2.1 = none) ∧ (j.2.2.1 = none → j.2.2.2 = ⊤) ∧
          ∀ p : List V, j.2.2.1 = some p → ∃ d : ℕ, j.2.2.2 = (d : ℕ∞) ∧
            IsPathFromTo G j.1 j.2.1 p ∧ pathWeight w p = d ∧ IsFirstArrivalPath j.2.1 p }
  refine InferenceSystem.ind_principle (S := C)
    ((InferenceSystem.isClosed_iff_forall _ C).mpr ?_) hind
  rintro r (hr | ⟨⟨_, _, _, _⟩, hc, rfl⟩) hprem
  · rcases hr with ⟨v₀, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨v₀, u₀, αf, δf, vᵢ, hne, _, hvᵢ, _, rfl⟩
    · refine ⟨fun h => absurd h ENat.zero_ne_top, fun h => by simp at h, fun p hp => ?_⟩
      obtain rfl : p = [v₀] := Option.some.inj hp.symm
      exact ⟨0, rfl, isPathFromTo_singleton G v₀, rfl, isFirstArrivalPath_singleton v₀ v₀⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => by simp at h⟩
    · obtain ⟨ih_top, ih_none, ih_some⟩ := hprem ⟨vᵢ, hvᵢ, rfl⟩
      dsimp at ih_top ih_none ih_some ⊢
      refine ⟨fun h => by simp [ih_top ((ENat.add_eq_top.mp h).resolve_left
          (ENat.natCast_ne_top _))],
        fun h => by simp [ih_none (by cases hc : αf vᵢ <;> simp [hc] at h; rfl)], fun p hp => ?_⟩
      cases hc : αf vᵢ with
      | none => simp [hc] at hp
      | some p' =>
        rw [hc, Option.map_some] at hp; obtain rfl : p = v₀ :: p' := Option.some.inj hp.symm
        obtain ⟨d', hd', hp', hpw', hfa'⟩ := ih_some p' hc
        exact ⟨w v₀ vᵢ + d', by simp [hd', Nat.cast_add], isPathFromTo_cons_of_adj hvᵢ hp',
          by rw [pathWeight_cons_of_isPathFromTo w hp', hpw'],
          isFirstArrivalPath_cons_of_ne hne hp'.ne_nil hfa'⟩
  · obtain ⟨rfl, rfl⟩ := mem_minPathCoaxioms_iff.mp hc
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => by simp at h⟩

private lemma minPath_all_nodes_top {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {γ : List (MinPathJudgement V)} {v u : V} {α : Option (List V)}
      {t : CITree (MinPathJudgement V)},
      t.IsProofTree (minPathRules G w) → t.root = (v, u, α, ⊤) → γ ∈ t.paths →
        ∃ (v' : V) (α' : Option (List V)), t.nodeLabel γ = (v', u, α', ⊤)
  | [], _, _, _, _, _, hroot, _ => ⟨_, _, by simpa using hroot⟩
  | a :: β, v, u, α, t, ht, hroot, hγ => by
    have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := β) (by simpa using hγ)
    have hr := ht.root_rule_mem; rw [hroot] at hr
    obtain ⟨_, αf, δf, vᵢ, _, harg, hch, _, htop_eq⟩ := minPathRules_step_of_mem hr (by exact ha)
    have ha_ch : a ∈ t.children [] := ha; rw [hch] at ha_ch; obtain ⟨v', hv', rfl⟩ := ha_ch
    have hδ'_top : δf v' = ⊤ := (ENat.add_eq_top.mp (top_le_iff.mp
      ((harg.symm.trans htop_eq.symm) ▸ iInf₂_le v' hv'))).resolve_left (ENat.natCast_ne_top _)
    obtain ⟨v'', α'', hlab⟩ := minPath_all_nodes_top (ht.subtree [(v', u, αf v', δf v')] ha)
      (by simp [hδ'_top] : (t.subtree [(v', u, αf v', δf v')] ha).root = (v', u, αf v', ⊤))
      (by simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hγ)
    exact ⟨v'', α'', by simpa [CITree.nodeLabel_subtree] using hlab⟩

private lemma minPath_exists_node_zero_of_firstArrival {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {n : ℕ} {v u : V} {α : Option (List V)} {δ : ℕ∞}
      {t : CITree (MinPathJudgement V)} {p : List V},
      t.IsProofTree (minPathRules G w) → t.root = (v, u, α, δ) →
        IsPathFromTo G v u p → p.length = n + 1 → IsFirstArrivalPath u p →
          ∃ γ ∈ t.paths, γ.length = n ∧ t.nodeLabel γ = (u, u, some [u], 0)
  | 0, _, _, _, _, t, p, ht, hroot, hp, hlen, _ => by
    obtain ⟨_, rfl⟩ := isPathFromTo_length_one hp hlen
    have hr := ht.root_rule_mem; rw [hroot] at hr
    obtain ⟨_, hα0, hδ0⟩ := minPathRules_self_rule hr
    exact ⟨[], t.paths.root_mem, rfl, by rw [CITree.nodeLabel_nil, hroot, hα0, hδ0]⟩
  | n + 1, v, u, α, δ, t, p, ht, hroot, hp, hlen, hfa => by
    have hvu : v ≠ u := isFirstArrivalPath_head_ne hp hfa (by omega)
    rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨v', q, rfl, hvv', hq⟩
    · exact absurd hvu' hvu
    · have hq_len : q.length = n + 1 := by simp only [List.length_cons] at hlen; omega
      have hr := ht.root_rule_mem; rw [hroot] at hr
      obtain ⟨αf, δf, _, _, hch, _⟩ := minPathRules_ne_of_adj hr hvu hvv'
      have ha : [(v', u, αf v', δf v')] ∈ t.paths := by
        change (v', u, αf v', δf v') ∈ t.children []; rw [hch]; exact ⟨v', hvv', rfl⟩
      obtain ⟨γ, hγ, hγ_len, hγ_lab⟩ := minPath_exists_node_zero_of_firstArrival
        (ht.subtree [(v', u, αf v', δf v')] ha)
        (by simp : (t.subtree [(v', u, αf v', δf v')] ha).root = (v', u, αf v', δf v'))
        hq hq_len (isFirstArrivalPath_tail hfa)
      exact ⟨(v', u, αf v', δf v') :: γ,
        by simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hγ,
        by simp [hγ_len], by simpa [CITree.nodeLabel_subtree] using hγ_lab⟩

private lemma minPath_approx_le_pathWeight {G : _root_.Digraph V} {w : V → V → ℕ} :
    ∀ {n : ℕ} {v u : V} {α : Option (List V)} {δ : ℕ∞}
      {t : CITree (MinPathJudgement V)} {q : List V},
      IsApproxProofTree (minPathRules G w) (minPathCoaxioms V) (n + 1) t →
        t.root = (v, u, α, δ) → IsPathFromTo G v u q → q.length ≤ n + 1 →
          δ ≤ (pathWeight w q : ℕ∞)
  | n, v, u, α, δ, t, q, ht, hroot, hq, hlen => by
    by_cases hvu : v = u
    · subst hvu
      have hr := isApproxProofTree_rule_lt ht t.paths.root_mem (Nat.zero_lt_succ n)
      rw [CITree.nodeLabel_nil, hroot] at hr; rw [(minPathRules_self_rule hr).2.2]; exact zero_le
    · cases n with
      | zero =>
        have hq_one : q.length = 1 := by have := hq.length_pos; omega
        exact absurd (isPathFromTo_length_one hq hq_one).2 hvu
      | succ n =>
        rcases isPathFromTo_uncons hq with ⟨_, hvu'⟩ | ⟨v', q', rfl, hvv', hq'⟩
        · exact absurd hvu' hvu
        · obtain ⟨⟨P, c⟩, hr, T, _, hroot_T, hsub, rfl⟩ := ht
          simp only [CITree.root_ruleStack] at hroot; obtain rfl : c = (v, u, α, δ) := hroot
          obtain ⟨αf, δf, vᵢ, harg, hP, hδ_eq⟩ := minPathRules_ne_of_adj hr hvu hvv'
          obtain ⟨s, hs, hs_root⟩ : (v', u, αf v', δf v') ∈ CITree.root '' T := by
            rw [hroot_T, hP]; exact ⟨v', hvv', rfl⟩
          have ih := minPath_approx_le_pathWeight (hsub s hs) hs_root hq'
            (by simp only [List.length_cons] at hlen; omega)
          exact (((hδ_eq.trans harg) ▸ iInf₂_le v' hvv').trans (add_le_add le_rfl ih)).trans_eq
            (pathWeight_cons_enat w hq').symm

/-- Soundness of `minPath` for finite path judgements `(v, u, some p, d)` with first-arrival. -/
theorem minPath_soundness_some_full {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {p : List V} {d : ℕ}
    (hgen : (v, u, some p, (d : ℕ∞)) ∈ (minPathRules G w).gen (minPathCoaxioms V)) :
    IsPathFromTo G v u p ∧ pathWeight w p = d ∧ IsFirstArrivalPath u p ∧
      (d : ℕ∞) = graphDist G w v u := by
  have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
  obtain ⟨d', hd', hp, hpw, hfa⟩ := (minPath_ind_extendWith_invariant hind).2.2 p rfl
  obtain rfl : d = d' := ENat.natCast_inj.mp hd'
  obtain ⟨t, _, hroot, happrox⟩ := (mem_gen_iff_exists_proofTree_forall_approxProofTree
    (minPathRules G w) (minPathCoaxioms V) (v, u, some p, (d : ℕ∞))).mp hgen
  refine ⟨hp, hpw, hfa, le_antisymm (le_graphDist_iff.mpr fun q hq => ?_)
    (by simpa [hpw] using graphDist_le_pathWeight (w := w) hp)⟩
  obtain ⟨tₙ, htₙ, htₙ_root⟩ := happrox [] t.paths.root_mem (q.length + 1)
  rw [CITree.nodeLabel_nil, hroot] at htₙ_root
  exact minPath_approx_le_pathWeight htₙ htₙ_root hq (Nat.le_succ q.length)

/-- Soundness of `minPath` for finite path judgements `(v, u, some p, d)`. -/
theorem minPath_soundness_some {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {p : List V} {d : ℕ}
    (hgen : (v, u, some p, (d : ℕ∞)) ∈ (minPathRules G w).gen (minPathCoaxioms V)) :
    IsPathFromTo G v u p ∧ pathWeight w p = d ∧ (d : ℕ∞) = graphDist G w v u :=
  let ⟨hp, hpw, _, hdist⟩ := minPath_soundness_some_full hgen; ⟨hp, hpw, hdist⟩

/-- Soundness of `minPath` for infinite distance `(v, u, α, ⊤)`: `α = none` and `¬ Reachable`. -/
theorem minPath_soundness_top {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {α : Option (List V)}
    (hgen : (v, u, α, ⊤) ∈ (minPathRules G w).gen (minPathCoaxioms V)) :
    α = none ∧ ¬ Reachable G v u := by
  have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
  refine ⟨(minPath_ind_extendWith_invariant hind).1 rfl, fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨t, ht, hroot, _⟩ := (mem_gen_iff_exists_proofTree_forall_approxProofTree
    (minPathRules G w) (minPathCoaxioms V) (v, u, α, ⊤)).mp hgen
  obtain ⟨q, hq, _, _, hfa⟩ := exists_firstArrivalPath_of_isPathFromTo w hp
  obtain ⟨γ, hγ, _, hlab⟩ := minPath_exists_node_zero_of_firstArrival ht hroot hq
    (Nat.sub_add_cancel hq.length_pos).symm hfa
  obtain ⟨_, _, htop_lab⟩ := minPath_all_nodes_top ht hroot hγ
  rw [hlab] at htop_lab; exact ENat.zero_ne_top (congrArg (·.2.2.2) htop_lab)

/-- Soundness of `minPath` for missing-path judgements `(v, u, none, δ)`. -/
theorem minPath_soundness_none {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {δ : ℕ∞}
    (hgen : (v, u, none, δ) ∈ (minPathRules G w).gen (minPathCoaxioms V)) :
    δ = ⊤ ∧ ¬ Reachable G v u := by
  have htop := (minPath_ind_extendWith_invariant
    (InferenceSystem.gen_subset_ind_extendWith _ _ hgen)).2.1 rfl
  subst htop; exact ⟨rfl, (minPath_soundness_top hgen).2⟩

private theorem isConsistent_minPathSpec (G : _root_.Digraph V) (w : V → V → ℕ) :
    (minPathRules G w).IsConsistent (minPathSpec G w) := by
  rintro ⟨v, u, α, δ⟩ hmem; rw [mem_minPathSpec_iff] at hmem
  rcases hmem with ⟨rfl, rfl, hnot⟩ | ⟨p, rfl, hp, hfa, hpw, hdist⟩
  · have hvu : v ≠ u := by rintro rfl; exact hnot (reachable_self G v)
    by_cases hadj : (Digraph.adjSet G v).Nonempty
    · obtain ⟨vᵢ, hvᵢ⟩ := hadj
      exact ⟨⟨_, (v, u, Option.map (v :: ·) none, (w v vᵢ : ℕ∞) + ⊤)⟩,
        Or.inr (Or.inr ⟨v, u, fun _ => none, fun _ => ⊤, vᵢ, hvu, ⟨vᵢ, hvᵢ⟩, hvᵢ,
          le_antisymm (le_iInf₂ fun _ _ => by simp) (by simp), rfl⟩),
        fun _ ⟨v', hv', h⟩ => h ▸ Or.inl ⟨rfl, rfl, fun hr => hnot (reachable_step hv' hr)⟩,
        by simp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hadj
      exact ⟨InferenceRule.axiom (v, u, none, ⊤),
        Or.inr (Or.inl ⟨v, u, hvu, hadj, rfl⟩), Set.empty_subset _, rfl⟩
  · by_cases hvu : v = u
    · subst hvu; obtain rfl : p = [v] := isFirstArrivalPath_self_eq_singleton hp hfa
      rw [hdist, graphDist_self]
      exact ⟨InferenceRule.axiom (v, v, some [v], 0), Or.inl ⟨v, rfl⟩, Set.empty_subset _, rfl⟩
    · rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨vᵢ, q, rfl, hvvᵢ, hq⟩
      · exact absurd hvu' hvu
      · have hq_fa := isFirstArrivalPath_tail hfa
        have hq_min := pathWeight_tail_eq_graphDist hvvᵢ hq (hpw.symm.trans hdist)
        classical
        let pick : V → Option (List V) := fun v' => if v' = vᵢ then some q
          else if hr : Reachable G v' u then some (exists_firstArrival_minPath (w := w) hr).choose
          else none
        let δf : V → ℕ∞ := fun v' => graphDist G w v' u
        have hsum : (w v vᵢ : ℕ∞) + δf vᵢ = δ := by
          dsimp [δf]; rw [← hq_min, ← pathWeight_cons_enat w hq, ← hpw]
        have harg : (w v vᵢ : ℕ∞) + δf vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δf v' :=
          by rw [← graphDist_eq_iInf w hvu, hsum, hdist]
        refine ⟨⟨_, (v, u, (pick vᵢ).map (v :: ·), (w v vᵢ : ℕ∞) + δf vᵢ)⟩,
          Or.inr (Or.inr ⟨v, u, pick, δf, vᵢ, hvu, ⟨vᵢ, hvvᵢ⟩, hvvᵢ, harg, rfl⟩),
          fun _ ⟨v', _, h⟩ => h ▸ ?_, by simp [pick, hsum]⟩
        by_cases hv'i : v' = vᵢ
        · subst hv'i; exact Or.inr ⟨q, by simp [pick], hq, hq_fa, hq_min.symm, rfl⟩
        · by_cases hrv' : Reachable G v' u
          · obtain ⟨hp', hpw', hfa'⟩ := (exists_firstArrival_minPath (G := G) hrv').choose_spec
            exact Or.inr ⟨_, by simp [pick, hv'i, hrv'], hp', hfa', hpw'.symm, rfl⟩
          · exact Or.inl ⟨by simp [pick, hv'i, hrv'], graphDist_eq_top_iff.mpr hrv', hrv'⟩

private lemma minPathSpec_path_mem_ind_extendWith {G : _root_.Digraph V} {w : V → V → ℕ} {u : V} :
    ∀ (n : ℕ) (v : V) (p : List V), p.length = n + 1 → IsPathFromTo G v u p →
      (pathWeight w p : ℕ∞) = graphDist G w v u → IsFirstArrivalPath u p →
        (v, u, some p, graphDist G w v u) ∈
          ((minPathRules G w).extendWith (minPathCoaxioms V)).ind
  | 0, v, p, hlen, hp, _, _ => by
    obtain ⟨rfl, rfl⟩ := isPathFromTo_length_one hp hlen; rw [graphDist_self]
    exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, v, some [v], 0),
      InferenceSystem.subset_extendWith _ _ (Or.inl ⟨v, rfl⟩), Set.empty_subset _, rfl⟩
  | n + 1, v, p, hlen, hp, hmin, hfa => by
    have hvu : v ≠ u := isFirstArrivalPath_head_ne hp hfa (by omega)
    rcases isPathFromTo_uncons hp with ⟨_, hvu'⟩ | ⟨vᵢ, q, rfl, hvvᵢ, hq⟩
    · exact absurd hvu' hvu
    · have hq_len : q.length = n + 1 := by simp only [List.length_cons] at hlen; omega
      have hq_min := pathWeight_tail_eq_graphDist hvvᵢ hq hmin
      have ih := minPathSpec_path_mem_ind_extendWith n vᵢ q hq_len hq hq_min
        (isFirstArrivalPath_tail hfa)
      classical
      let αf : V → Option (List V) := fun v' =>
        if v' = vᵢ then some q else if v' = u then some [u] else none
      let δf : V → ℕ∞ := fun v' => if v' = vᵢ then graphDist G w vᵢ u else if v' = u then 0 else ⊤
      have hsum : (w v vᵢ : ℕ∞) + δf vᵢ = graphDist G w v u := by
        simp only [δf, ↓reduceIte]; rw [← hq_min, ← pathWeight_cons_enat w hq, hmin]
      have harg : (w v vᵢ : ℕ∞) + δf vᵢ = ⨅ v' ∈ Digraph.adjSet G v, (w v v' : ℕ∞) + δf v' :=
        hsum.trans (iInf_branch_eq_graphDist w hvvᵢ hq hmin hq_min δf
          (by simp [δf]) (fun h => by simp [δf, h.symm]) (fun _ h1 h2 => by simp [δf, h1, h2])).symm
      refine InferenceSystem.isClosed_ind _
        ⟨⟨_, (v, u, (αf vᵢ).map (v :: ·), (w v vᵢ : ℕ∞) + δf vᵢ)⟩,
          InferenceSystem.subset_extendWith _ _
            (Or.inr (Or.inr ⟨v, u, αf, δf, vᵢ, hvu, ⟨vᵢ, hvvᵢ⟩, hvvᵢ, harg, rfl⟩)),
          fun _ ⟨v', _, h⟩ => h ▸ ?_, by simp [αf, hsum]⟩
      by_cases hv'i : v' = vᵢ
      · subst hv'i; simpa [αf, δf] using ih
      · by_cases hv'u : v' = u
        · subst hv'u; simp only [αf, δf, hv'i, ↓reduceIte]
          exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v', v', some [v'], 0),
            InferenceSystem.subset_extendWith _ _ (Or.inl ⟨v', rfl⟩), Set.empty_subset _, rfl⟩
        · simp only [αf, δf, hv'i, hv'u, ↓reduceIte]
          exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v', u, none, ⊤),
            InferenceSystem.axiom_mem_extendWith (mem_minPathCoaxioms_iff.mpr ⟨rfl, rfl⟩),
            Set.empty_subset _, rfl⟩

private theorem minPathSpec_subset_ind_extendWith (G : _root_.Digraph V) (w : V → V → ℕ) :
    minPathSpec G w ⊆ ((minPathRules G w).extendWith (minPathCoaxioms V)).ind := by
  rintro ⟨v, u, α, δ⟩ hmem; rw [mem_minPathSpec_iff] at hmem
  rcases hmem with ⟨rfl, rfl, _⟩ | ⟨p, rfl, hp, hfa, hpw, hdist⟩
  · exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, u, none, ⊤),
      InferenceSystem.axiom_mem_extendWith (mem_minPathCoaxioms_iff.mpr ⟨rfl, rfl⟩),
      Set.empty_subset _, rfl⟩
  · exact hdist ▸ minPathSpec_path_mem_ind_extendWith (p.length - 1) v p
      (Nat.sub_add_cancel hp.length_pos).symm hp (hpw.symm.trans hdist) hfa

/-- Completeness of `minPath` on `minPathSpec G w`. -/
theorem minPath_completeness (G : _root_.Digraph V) (w : V → V → ℕ) :
    minPathSpec G w ⊆ (minPathRules G w).gen (minPathCoaxioms V) :=
  InferenceSystem.bounded_coinduction (isConsistent_minPathSpec G w)
    (minPathSpec_subset_ind_extendWith G w)

/-- Completeness at diagonal vertices: `(u, u, some [u], 0)` is derivable in `minPath`. -/
theorem minPath_completeness_self (G : _root_.Digraph V) (w : V → V → ℕ) (u : V) :
    (u, u, some [u], 0) ∈ (minPathRules G w).gen (minPathCoaxioms V) :=
  minPath_completeness G w (Or.inr ⟨[u], rfl, isPathFromTo_singleton G u,
    isFirstArrivalPath_singleton u u, rfl, (graphDist_self G w u).symm⟩)

/-- Completeness for unreachable pairs: `¬ Reachable G v u` yields `(v, u, none, ⊤) ∈ gen`. -/
theorem minPath_completeness_not_reachable {G : _root_.Digraph V} (w : V → V → ℕ) {v u : V}
    (hnot : ¬ Reachable G v u) :
    (v, u, none, ⊤) ∈ (minPathRules G w).gen (minPathCoaxioms V) :=
  minPath_completeness G w (Or.inl ⟨rfl, rfl, hnot⟩)

/-- Completeness for minimum-weight first-arrival paths. -/
theorem minPath_completeness_of_firstArrival {G : _root_.Digraph V} {w : V → V → ℕ}
    {v u : V} {p : List V} (hp : IsPathFromTo G v u p)
    (hmin : (pathWeight w p : ℕ∞) = graphDist G w v u) (hfa : IsFirstArrivalPath u p) :
    (v, u, some p, graphDist G w v u) ∈ (minPathRules G w).gen (minPathCoaxioms V) :=
  minPath_completeness G w (Or.inr ⟨p, rfl, hp, hfa, hmin.symm, rfl⟩)

/-- Existence completeness for reachable pairs. -/
theorem minPath_completeness_reachable {G : _root_.Digraph V} (w : V → V → ℕ) {v u : V}
    (hreach : Reachable G v u) :
    ∃ p : List V, IsPathFromTo G v u p ∧ (pathWeight w p : ℕ∞) = graphDist G w v u ∧
      (v, u, some p, graphDist G w v u) ∈ (minPathRules G w).gen (minPathCoaxioms V) :=
  let ⟨p, hp, hmin, hfa⟩ := exists_firstArrival_minPath (G := G) (w := w) hreach
  ⟨p, hp, hmin, minPath_completeness_of_firstArrival hp hmin hfa⟩

/-- Soundness and completeness characterization of `minPathRules G w`. -/
theorem mem_gen_minPathRules_iff (G : _root_.Digraph V) (w : V → V → ℕ)
    (v u : V) (α : Option (List V)) (δ : ℕ∞) :
    (v, u, α, δ) ∈ (minPathRules G w).gen (minPathCoaxioms V) ↔
      (α = none ∧ δ = ⊤ ∧ ¬ Reachable G v u) ∨
      (∃ p : List V, α = some p ∧ IsPathFromTo G v u p ∧ IsFirstArrivalPath u p ∧
        δ = (pathWeight w p : ℕ∞) ∧ δ = graphDist G w v u) :=
  ⟨fun hgen => match α, δ with
    | none, _ => let ⟨htop, hnot⟩ := minPath_soundness_none hgen; Or.inl ⟨rfl, htop, hnot⟩
    | some _, ⊤ => absurd (minPath_soundness_top hgen).1 (by simp)
    | some p, (d : ℕ) =>
      let ⟨hp, hpw, hfa, hdist⟩ := minPath_soundness_some_full hgen
      Or.inr ⟨p, rfl, hp, hfa, congrArg Nat.cast hpw.symm, hdist⟩,
   fun h => minPath_completeness G w h⟩

end MinPathSystem

end Papers.arxiv_1808_02943
