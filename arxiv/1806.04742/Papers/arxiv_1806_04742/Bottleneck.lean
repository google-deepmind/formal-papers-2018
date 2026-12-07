module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Kshitij Jain, Anna Lubiw,
   Debajyoti Mondal, "Minimum Shared-Power Edge Cut", arXiv:1806.04742,
   https://arxiv.org/abs/1806.04742. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04742.Defs
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Minimum Bottleneck Shared-Power Edge Cut

This module formalizes Section 4 (`main.tex:309–348`) of Sergio Cabello, Kshitij Jain,
Anna Lubiw, and Debajyoti Mondal, *Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`):

* **Claim 1 (`main.tex:323–326`)**: when `s` and `t` are connected in `G`, there exists a removed
  edge `e ∈ M*` that is tight for the optimal bottleneck power `p*` (`w_{u,v} = 2 p*` for internal
  edges, or `w_{u,v} = p*` for edges incident to `{s, t}`).
* **Theorem 1 (`main.tex:332–348`)**: Minimum Bottleneck Shared-Power Edge Cut is solved
  optimally by sorting the `m` edge power requirements and binary searching with `s`–`t`
  connectivity probes, using at most `Nat.clog 2 (m + 1)` probes and `O((n + m) log m)` total
  work.

## Main definitions

* `Papers.arxiv_1806_04742.bottleneckCandidates`: the finite set `{0} ∪ {edgePowerReq e | e ∈ E}`.
* `Papers.arxiv_1806_04742.binSearchMin`: lower-bound binary search on a sorted array returning
  both the minimum index satisfying a monotone Boolean test and the exact number of probes.
* `Papers.arxiv_1806_04742.bfsReachable`: work-counted breadth-first search checking `s`–`t`
  reachability on an adjacency-list graph on `Fin n`.
* `Papers.arxiv_1806_04742.bottleneckProbe`: filtered-adjacency + BFS connectivity probe returning
  disconnected status and exact step count.

## Main results

* `Papers.arxiv_1806_04742.exists_isBottleneckOptimal`: existence and attainment of
  `bottleneckOpt` inside `bottleneckCandidates`.
* `Papers.arxiv_1806_04742.claim_tight`: Claim 1 (`main.tex:323–326`) of the paper.
* `Papers.arxiv_1806_04742.theorem_bottleneck`: Theorem 1 (`main.tex:332–348`) of the paper
  (exact optimality and `O((n + m) log m)` work bound).
-/

public section

namespace Papers.arxiv_1806_04742

section BottleneckStructure

variable {α : Type*} [DecidableEq α]

/-- The finite candidate set `{0} ∪ {edgePowerReq s t w e | e ∈ E(G)}` for the minimum bottleneck
power. -/
noncomputable def bottleneckCandidates [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : Sym2 α → ℝ) (s t : α) : Finset ℝ :=
  insert 0 (G.edgeFinset.image (edgePowerReq s t w))

/-- Zero is always a candidate bottleneck power. -/
theorem zero_mem_bottleneckCandidates [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : Sym2 α → ℝ) (s t : α) :
    (0 : ℝ) ∈ bottleneckCandidates G w s t :=
  Finset.mem_insert_self 0 _

/-- Every edge's power requirement belongs to `bottleneckCandidates`. -/
theorem edgePowerReq_mem_bottleneckCandidates [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {w : Sym2 α → ℝ} {s t : α} {e : Sym2 α} (he : e ∈ G.edgeFinset) :
    edgePowerReq s t w e ∈ bottleneckCandidates G w s t :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)

/-- Any non-`{s, t}` edge remains in `residualGraph G w (uniformPower s t c)` if and only if
`c < edgePowerReq s t w s(u, v)`. -/
theorem adj_residualGraph_uniformPower_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t u v : α}
    (hnadj : ¬ G.Adj s t) (c : ℝ) :
    (residualGraph G w (uniformPower s t c)).Adj u v ↔
      G.Adj u v ∧ c < edgePowerReq s t w s(u, v) := by
  rw [residualGraph_adj]
  constructor
  · rintro ⟨huv, hlt⟩
    refine ⟨huv, ?_⟩
    have hne : u ≠ v := G.ne_of_adj huv
    have hnst : ¬ (u = s ∧ v = t) ∧ ¬ (u = t ∧ v = s) :=
      ⟨fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv), fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv.symm)⟩
    by_contra hle
    push Not at hle
    have := (uniformPower_add_ge_iff hne hnst w c).mpr hle
    linarith
  · rintro ⟨huv, hlt⟩
    refine ⟨huv, ?_⟩
    have hne : u ≠ v := G.ne_of_adj huv
    have hnst : ¬ (u = s ∧ v = t) ∧ ¬ (u = t ∧ v = s) :=
      ⟨fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv), fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv.symm)⟩
    by_contra hle
    push Not at hle
    have := (uniformPower_add_ge_iff hne hnst w c).mp hle
    linarith

/-- Any feasible bottleneck power can be lowered to an element of `bottleneckCandidates` without
losing feasibility. -/
theorem exists_candidate_le_of_isBottleneckFeasible [Fintype α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {w : Sym2 α → ℝ} {s t : α} (hnadj : ¬ G.Adj s t) {c : ℝ}
    (hc : IsBottleneckFeasible G w s t c) :
    ∃ r ∈ bottleneckCandidates G w s t, r ≤ c ∧ IsBottleneckFeasible G w s t r := by
  classical
  let S := (bottleneckCandidates G w s t).filter (· ≤ c)
  have h0S : (0 : ℝ) ∈ S :=
    Finset.mem_filter.mpr ⟨zero_mem_bottleneckCandidates G w s t, hc.nonneg⟩
  let r := S.max' ⟨0, h0S⟩
  have hr_mem : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hr_cand : r ∈ bottleneckCandidates G w s t := (Finset.mem_filter.mp hr_mem).1
  have hr_le : r ≤ c := (Finset.mem_filter.mp hr_mem).2
  have hr_nn : 0 ≤ r := Finset.le_max' S 0 h0S
  refine ⟨r, hr_cand, hr_le, isBottleneckFeasible_iff.mpr ⟨hr_nn, fun hr_reach => ?_⟩⟩
  refine hc.not_reachable (hr_reach.mono fun u v huv => ?_)
  rw [adj_residualGraph_uniformPower_iff hnadj] at huv ⊢
  refine ⟨huv.1, ?_⟩
  by_contra hle
  push Not at hle
  have he_mem : edgePowerReq s t w s(u, v) ∈ S :=
    Finset.mem_filter.mpr
      ⟨edgePowerReq_mem_bottleneckCandidates (SimpleGraph.mem_edgeFinset.mpr huv.1), hle⟩
  have hle_r : edgePowerReq s t w s(u, v) ≤ r := Finset.le_max' S _ he_mem
  linarith [huv.2]

/-- Every finite MSPEC instance with `s ≠ t` and `¬ G.Adj s t` admits an optimal bottleneck power
`p* ∈ bottleneckCandidates G w s t`, attaining `bottleneckOpt`. -/
theorem exists_isBottleneckOptimal [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {w : Sym2 α → ℝ} {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ p ∈ bottleneckCandidates G w s t,
      IsBottleneckOptimal G w s t p ∧ p = bottleneckOpt G w s t := by
  classical
  have hM_feas : IsBottleneckFeasible G w s t (maxEdgeWeight G w) :=
    isBottleneckFeasible_iff.mpr
      ⟨maxEdgeWeight_nonneg G w, (isFeasible_uniformPower_maxEdgeWeight hst hnadj).not_reachable⟩
  obtain ⟨r₀, hr₀_cand, _, hr₀_feas⟩ := exists_candidate_le_of_isBottleneckFeasible hnadj hM_feas
  let F := (bottleneckCandidates G w s t).filter (IsBottleneckFeasible G w s t)
  have hF_ne : F.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_cand, hr₀_feas⟩⟩
  let p := F.min' hF_ne
  have hp_mem : p ∈ F := Finset.min'_mem F hF_ne
  have hp_cand : p ∈ bottleneckCandidates G w s t := (Finset.mem_filter.mp hp_mem).1
  have hp_feas : IsBottleneckFeasible G w s t p := (Finset.mem_filter.mp hp_mem).2
  have hp_opt : IsBottleneckOptimal G w s t p := by
    refine isBottleneckOptimal_iff.mpr ⟨hp_feas, fun c hc => ?_⟩
    obtain ⟨r, hr_cand, hr_le, hr_feas⟩ := exists_candidate_le_of_isBottleneckFeasible hnadj hc
    have hr_F : r ∈ F := Finset.mem_filter.mpr ⟨hr_cand, hr_feas⟩
    exact (Finset.min'_le F r hr_F).trans hr_le
  exact ⟨p, hp_cand, hp_opt, hp_opt.eq_bottleneckOpt⟩

/-- When `s` and `t` are already disconnected in `G`, the optimal bottleneck power is `0`. -/
theorem bottleneckOpt_eq_zero_of_not_reachable {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hnr : ¬ G.Reachable s t) :
    bottleneckOpt G w s t = 0 := by
  have hopt : IsBottleneckOptimal G w s t 0 :=
    isBottleneckOptimal_iff.mpr
      ⟨isBottleneckFeasible_iff.mpr ⟨le_rfl, fun hr => hnr (hr.mono (residualGraph_le G w _))⟩,
        fun _ hc => hc.nonneg⟩
  exact hopt.eq_bottleneckOpt.symm

/-- **Claim 1 (Section 4, `main.tex:323–326`)**: when `s` and `t` are
connected in `G` (and `¬ G.Adj s t`), there exists an edge `e = {u, v}` removed by the optimal
bottleneck power `p* = bottleneckOpt G w s t` that is *tight* for `p*`: `w_{u,v} = 2 p*` if
`u, v ∈ V`, and `w_{u,v} = p*` if one endpoint lies in `{s, t}`. -/
theorem claim_tight [Finite α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) (hconn : G.Reachable s t) :
    let pStar := bottleneckOpt G w s t
    ∃ u v : α, G.Adj u v ∧
      s(u, v) ∈ removedEdges G w (uniformPower s t pStar) ∧
      edgePowerReq s t w s(u, v) = pStar ∧
      ((u ≠ s ∧ u ≠ t ∧ v ≠ s ∧ v ≠ t ∧ w s(u, v) = 2 * pStar) ∨
        (((u = s ∨ u = t) ∨ (v = s ∨ v = t)) ∧ w s(u, v) = pStar)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro pStar
  obtain ⟨pVal, _, hopt, hpVal⟩ := exists_isBottleneckOptimal (G := G) (w := w) hst hnadj
  have hp_eq : pVal = pStar := hpVal
  rw [← hp_eq]
  let Mstar : Finset (Sym2 α) :=
    G.edgeFinset.filter fun e => edgePowerReq s t w e ≤ pVal
  have hM_ne : Mstar.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hreach : (residualGraph G w (uniformPower s t pVal)).Reachable s t := by
      refine hconn.mono fun u v huv => ?_
      rw [adj_residualGraph_uniformPower_iff hnadj]
      refine ⟨huv, ?_⟩
      by_contra hle
      push Not at hle
      have hmem : s(u, v) ∈ Mstar :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, hle⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    exact hopt.feasible.not_reachable hreach
  obtain ⟨e, heM, he_max⟩ := Mstar.exists_max_image (edgePowerReq s t w) hM_ne
  set r := edgePowerReq s t w e
  have hr_nn : 0 ≤ r := edgePowerReq_nonneg hw e
  have hr_le : r ≤ pVal := (Finset.mem_filter.mp heM).2
  have hr_feas : IsBottleneckFeasible G w s t r := by
    refine isBottleneckFeasible_iff.mpr ⟨hr_nn, fun hreach => hopt.feasible.not_reachable ?_⟩
    refine hreach.mono fun u v huv => ?_
    rw [adj_residualGraph_uniformPower_iff hnadj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    by_contra hle
    push Not at hle
    have hmem : s(u, v) ∈ Mstar :=
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv.1, hle⟩
    linarith [he_max s(u, v) hmem, huv.2]
  have hr_eq : r = pVal := le_antisymm hr_le (hopt.le_of_feasible hr_feas)
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heM).1
    have hne : u ≠ v := G.ne_of_adj huv
    have hnst : ¬ (u = s ∧ v = t) ∧ ¬ (u = t ∧ v = s) :=
      ⟨fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv), fun ⟨h1, h2⟩ => hnadj (h1 ▸ h2 ▸ huv.symm)⟩
    have hrem : s(u, v) ∈ removedEdges G w (uniformPower s t pVal) := by
      rw [mem_removedEdges_mk]
      exact ⟨huv, (uniformPower_add_ge_iff hne hnst w pVal).mpr (by rw [← hr_eq])⟩
    refine ⟨u, v, huv, hrem, hr_eq, ?_⟩
    have hr_eq' : edgePowerReq s t w s(u, v) = pVal := hr_eq
    rw [edgePowerReq_mk] at hr_eq'
    by_cases hterm : (u = s ∨ u = t) ∨ (v = s ∨ v = t)
    · simp only [hterm, ↓reduceIte] at hr_eq'
      exact Or.inr ⟨hterm, hr_eq'⟩
    · simp only [hterm, ↓reduceIte] at hr_eq'
      refine Or.inl ⟨?_, ?_, ?_, ?_, by linarith⟩
      · intro h; exact hterm (Or.inl (Or.inl h))
      · intro h; exact hterm (Or.inl (Or.inr h))
      · intro h; exact hterm (Or.inr (Or.inl h))
      · intro h; exact hterm (Or.inr (Or.inr h))

end BottleneckStructure

section BinarySearchAndSort

/-- Lower-bound binary search on index range `[lo, hi]` of an array `arr`, returning
`(idx, probes)` where `idx` is the first index in `[lo, hi]` with `P arr[idx]! = true` and
`probes` is the exact number of evaluations of `P`. -/
def binSearchMin {K : Type*} [Inhabited K] (arr : Array K) (P : K → Bool) (lo hi : ℕ) :
    ℕ × ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if P arr[mid]! then
      let r := binSearchMin arr P lo mid
      (r.1, r.2 + 1)
    else
      let r := binSearchMin arr P (mid + 1) hi
      (r.1, r.2 + 1)
  else
    (lo, 0)
termination_by hi - lo

/-- Exact correctness and logarithmic probe count of `binSearchMin`. -/
theorem binSearchMin_spec {K : Type*} [Inhabited K] (arr : Array K) (P : K → Bool)
    (hmono : ∀ i j, i ≤ j → j < arr.size → P arr[i]! = true → P arr[j]! = true) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi → hi < arr.size →
      P arr[hi]! = true → (∀ j < lo, P arr[j]! = false) →
      let r := binSearchMin arr P lo hi
      lo ≤ r.1 ∧ r.1 ≤ hi ∧ P arr[r.1]! = true ∧ (∀ j < r.1, P arr[j]! = false) ∧
        r.2 ≤ Nat.clog 2 (hi - lo + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hle hsz hhi hlo
    unfold binSearchMin
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := (lo + hi) / 2
      by_cases hmid : P arr[mid]! = true
      · simp only [hmid, ↓reduceIte]
        have hmid_lt : mid - lo < d := by omega
        have hrec := ih (mid - lo) hmid_lt lo mid rfl (by omega) (by omega) hmid hlo
        refine ⟨hrec.1, hrec.2.1.trans (by omega), hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have hclog : Nat.clog 2 (mid - lo + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
          rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < hi - lo + 1)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        exact (Nat.add_le_add_right hrec.2.2.2.2 1).trans hclog
      · have hmid_false : P arr[mid]! = false := Bool.eq_false_iff.mpr hmid
        simp only [hmid_false, Bool.false_eq_true, ↓reduceIte]
        have hlo' : ∀ j < mid + 1, P arr[j]! = false := by
          intro j hj
          by_contra hne
          have htrue : P arr[j]! = true := Bool.eq_true_of_not_eq_false hne
          have := hmono j mid (by omega) (by omega) htrue
          rw [hmid_false] at this
          exact Bool.noConfusion this
        have hrec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hsz hhi hlo'
        refine ⟨le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have hclog : Nat.clog 2 (hi - (mid + 1) + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
          rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < hi - lo + 1)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        exact (Nat.add_le_add_right hrec.2.2.2.2 1).trans hclog
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hhi, hlo, Nat.zero_le _⟩

end BinarySearchAndSort

section BFSConnectivity

/-- Adjacency-list validity for a simple graph on `Fin n` (with no duplicate neighbors). -/
def AdjListValid {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  (∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v) ∧ ∀ u : Fin n, (adj u).Nodup

/-- Characterization of `AdjListValid`. -/
theorem adjListValid_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)} :
    AdjListValid G adj ↔
      (∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v) ∧ ∀ u : Fin n, (adj u).Nodup :=
  Iff.rfl

/-- Scan one vertex's adjacency list, marking unvisited neighbors and enqueueing them, returning
`(visited', queue', edgeSteps)`. -/
def bfsScan {n : ℕ} (vis : Vector Bool n) (q : List (Fin n)) :
    List (Fin n) → Vector Bool n × List (Fin n) × ℕ
  | [] => (vis, q, 0)
  | v :: vs =>
    if vis[v.1] then
      let r := bfsScan vis q vs
      (r.1, r.2.1, r.2.2 + 1)
    else
      let r := bfsScan (vis.set v.1 true) (v :: q) vs
      (r.1, r.2.1, r.2.2 + 1)

private theorem bfsScan_steps {n : ℕ} (vis : Vector Bool n) (q : List (Fin n))
    (nbrs : List (Fin n)) : (bfsScan vis q nbrs).2.2 = nbrs.length := by
  induction nbrs generalizing vis q with
  | nil => rfl
  | cons v vs ih =>
    unfold bfsScan
    split_ifs <;> simp [ih]

private theorem bfsScan_vis_mono {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    (x : Fin n) (hx : vis[x.1] = true) :
    (bfsScan vis q nbrs).1[x.1] = true := by
  induction nbrs generalizing vis q with
  | nil => exact hx
  | cons v vs ih =>
    unfold bfsScan
    split_ifs with hv
    · exact ih vis q hx
    · refine ih (vis.set v.1 true) (v :: q) ?_
      by_cases hxv : v.1 = x.1
      · simp [hxv]
      · simpa [Vector.getElem_set_ne (h := hxv)] using hx

private theorem bfsScan_mem_vis {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    {v : Fin n} (hv : v ∈ nbrs) :
    (bfsScan vis q nbrs).1[v.1] = true := by
  induction nbrs generalizing vis q with
  | nil => cases hv
  | cons u us ih =>
    unfold bfsScan
    rcases List.mem_cons.mp hv with rfl | hmem
    · split_ifs with hu
      · exact bfsScan_vis_mono vis q us v hu
      · exact bfsScan_vis_mono (vis.set v.1 true) (v :: q) us v (by simp)
    · split_ifs
      · exact ih vis q hmem
      · exact ih (vis.set u.1 true) (u :: q) hmem

private theorem bfsScan_new_in_queue {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    {x : Fin n} (hx : x ∈ q ∨ (vis[x.1] = false ∧ (bfsScan vis q nbrs).1[x.1] = true)) :
    x ∈ (bfsScan vis q nbrs).2.1 := by
  induction nbrs generalizing vis q with
  | nil =>
    rcases hx with hq | ⟨h1, h2⟩
    · exact hq
    · simp only [bfsScan] at h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  | cons u us ih =>
    unfold bfsScan at hx ⊢
    split_ifs at hx ⊢ with hu
    · exact ih vis q hx
    · apply ih (vis.set u.1 true) (u :: q)
      rcases hx with hq | ⟨h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem u hq)
      · by_cases hxu : x = u
        · subst hxu; exact Or.inl List.mem_cons_self
        · have hne : u.1 ≠ x.1 := fun h => hxu (Fin.ext h.symm)
          exact Or.inr ⟨by simpa [Vector.getElem_set_ne (h := hne)] using h1, h2⟩

private theorem bfsScan_vis_mem {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    {x : Fin n} (hx : (bfsScan vis q nbrs).1[x.1] = true) :
    vis[x.1] = true ∨ x ∈ nbrs := by
  induction nbrs generalizing vis q with
  | nil => exact Or.inl hx
  | cons u us ih =>
    unfold bfsScan at hx
    split_ifs at hx with hu
    · rcases ih vis q hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem u h2)
    · rcases ih (vis.set u.1 true) (u :: q) hx with h1 | h2
      · by_cases hxu : x = u
        · subst hxu; exact Or.inr List.mem_cons_self
        · have hne : u.1 ≠ x.1 := fun h => hxu (Fin.ext h.symm)
          exact Or.inl (by simpa [Vector.getElem_set_ne (h := hne)] using h1)
      · exact Or.inr (List.mem_cons_of_mem u h2)

private theorem bfsScan_queue_sub_vis {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    (hq : ∀ x ∈ q, vis[x.1] = true) {x : Fin n} (hx : x ∈ (bfsScan vis q nbrs).2.1) :
    (bfsScan vis q nbrs).1[x.1] = true := by
  induction nbrs generalizing vis q with
  | nil => exact hq x hx
  | cons u us ih =>
    unfold bfsScan at hx ⊢
    split_ifs at hx ⊢ with hu
    · exact ih vis q hq hx
    · refine ih (vis.set u.1 true) (u :: q) (fun y hy => ?_) hx
      rcases List.mem_cons.mp hy with rfl | hyq
      · simp
      · by_cases hyu : u.1 = y.1
        · simp [hyu]
        · simpa [Vector.getElem_set_ne (h := hyu)] using hq y hyq

private theorem bfsScan_queue_nodup {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    (hnd : q.Nodup) (hq : ∀ x ∈ q, vis[x.1] = true) :
    (bfsScan vis q nbrs).2.1.Nodup := by
  induction nbrs generalizing vis q with
  | nil => exact hnd
  | cons u us ih =>
    unfold bfsScan
    split_ifs with hu
    · exact ih vis q hnd hq
    · have hu_not_q : u ∉ q := fun h => by have := hq u h; rw [this] at hu; exact hu rfl
      refine ih (vis.set u.1 true) (u :: q) (List.nodup_cons.mpr ⟨hu_not_q, hnd⟩) fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hyq
      · simp
      · by_cases hyu : u.1 = y.1
        · simp [hyu]
        · simpa [Vector.getElem_set_ne (h := hyu)] using hq y hyq

private theorem bfsScan_queue_disjoint {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n))
    (done : Finset (Fin n)) (hdone : ∀ x ∈ done, vis[x.1] = true)
    (hdisj : ∀ x ∈ q, x ∉ done) :
    ∀ x ∈ (bfsScan vis q nbrs).2.1, x ∉ done := by
  induction nbrs generalizing vis q with
  | nil => exact hdisj
  | cons u us ih =>
    unfold bfsScan
    split_ifs with hu
    · exact ih vis q hdone hdisj
    · have hu_not : u ∉ done := fun h => by have := hdone u h; rw [this] at hu; exact hu rfl
      refine ih (vis.set u.1 true) (u :: q) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases hux : u.1 = x.1
        · simp [hux]
        · simpa [Vector.getElem_set_ne (h := hux)] using hdone x hx
      · rcases List.mem_cons.mp hx with rfl | hxq
        · exact hu_not
        · exact hdisj x hxq

/-- Number of unvisited vertices in `vis`. -/
private def unvisitedCount {n : ℕ} (vis : Vector Bool n) : ℕ :=
  (Finset.univ.filter fun v : Fin n => vis[v.1] = false).card

private theorem bfsScan_unvisited_add_queue {n : ℕ} (vis : Vector Bool n) (q nbrs : List (Fin n)) :
    unvisitedCount (bfsScan vis q nbrs).1 + (bfsScan vis q nbrs).2.1.length =
      unvisitedCount vis + q.length := by
  induction nbrs generalizing vis q with
  | nil => rfl
  | cons u us ih =>
    unfold bfsScan
    split_ifs with hu
    · exact ih vis q
    · rw [ih (vis.set u.1 true) (u :: q), List.length_cons]
      have hu_f : vis[u.1] = false := Bool.eq_false_iff.mpr hu
      have hdrop : unvisitedCount (vis.set u.1 true) + 1 = unvisitedCount vis := by
        unfold unvisitedCount
        have hfilt : (Finset.univ.filter fun v : Fin n => (vis.set u.1 true)[v.1] = false) =
            (Finset.univ.filter fun v : Fin n => vis[v.1] = false).erase u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hvu : v = u
          · subst hvu; simp
          · have hne : u.1 ≠ v.1 := fun h => hvu (Fin.ext h.symm)
            simp [Vector.getElem_set_ne (h := hne), hvu]
        rw [hfilt]
        exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_f⟩)
      omega

/-- Work-counted BFS loop exploring from a frontier queue `q` with visited set `vis`, returning
`(finalVis, totalWork)` where `totalWork` counts vertex pops plus edge inspections. -/
def bfsLoop {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → Vector Bool n → List (Fin n) → Vector Bool n × ℕ
  | 0, vis, _ => (vis, 0)
  | _ + 1, vis, [] => (vis, 0)
  | fuel + 1, vis, u :: q =>
    let r := bfsScan vis q (adj u)
    let res := bfsLoop adj fuel r.1 r.2.1
    (res.1, res.2 + r.2.2 + 1)

/-- Executable work-counted BFS testing whether `t` is reachable from `s`, returning
`(reachable, work)`. -/
def bfsReachable {n : ℕ} (adj : Fin n → List (Fin n)) (s t : Fin n) : Bool × ℕ :=
  let vis0 := (Vector.replicate n false).set s.1 true
  let res := bfsLoop adj n vis0 [s]
  (res.1[t.1], res.2 + 1)

private theorem bfsLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : AdjListValid G adj) (s : Fin n) :
    ∀ (fuel : ℕ) (vis : Vector Bool n) (q : List (Fin n)) (done : Finset (Fin n)),
      unvisitedCount vis + q.length ≤ fuel →
      vis[s.1] = true →
      q.Nodup →
      (∀ x ∈ q, vis[x.1] = true) →
      (∀ x ∈ done, vis[x.1] = true) →
      (∀ x ∈ q, x ∉ done) →
      (∀ x : Fin n, vis[x.1] = true → G.Reachable s x) →
      (∀ x ∈ done, ∀ y, G.Adj x y → vis[y.1] = true) →
      (∀ x : Fin n, vis[x.1] = true → x ∈ done ∨ x ∈ q) →
      let res := bfsLoop adj fuel vis q
      (∀ x : Fin n, res.1[x.1] = true ↔ G.Reachable s x) ∧
      res.2 ≤ ∑ u ∈ Finset.univ \ done, ((adj u).length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis q done hfuel hs_vis _ _ _ _ hreach hclosed hpart
    have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq0
    simp only [bfsLoop, Nat.zero_le, and_true]
    intro x
    refine ⟨hreach x, fun ⟨w⟩ => ?_⟩
    suffices ∀ {a b : Fin n}, G.Walk a b → vis[a.1] = true → vis[b.1] = true from this w hs_vis
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons u v _ huv _ ihw =>
      intro hu
      apply ihw
      rcases hpart u hu with hu_done | hu_q
      · exact hclosed u hu_done v huv
      · cases hu_q
  | succ fuel ih =>
    intro vis q done hfuel hs_vis hnd hqv hdone hdisj hreach hclosed hpart
    cases q with
    | nil =>
      simp only [bfsLoop, Nat.zero_le, and_true]
      intro x
      refine ⟨hreach x, fun ⟨w⟩ => ?_⟩
      suffices ∀ {a b : Fin n}, G.Walk a b → vis[a.1] = true → vis[b.1] = true from this w hs_vis
      intro a b w'
      induction w' with
      | nil => exact id
      | @cons u v _ huv _ ihw =>
        intro hu
        apply ihw
        rcases hpart u hu with hu_done | hu_q
        · exact hclosed u hu_done v huv
        · cases hu_q
    | cons u q' =>
      set r := bfsScan vis q' (adj u)
      have hu_vis : vis[u.1] = true := hqv u List.mem_cons_self
      have hu_not_q' : u ∉ q' := (List.nodup_cons.mp hnd).1
      have hq'_nd : q'.Nodup := (List.nodup_cons.mp hnd).2
      have hq'_vis : ∀ x ∈ q', vis[x.1] = true := fun x hx => hqv x (List.mem_cons_of_mem u hx)
      have hu_not_done : u ∉ done := hdisj u List.mem_cons_self
      have hfuel' : unvisitedCount r.1 + r.2.1.length ≤ fuel := by
        have hbal := bfsScan_unvisited_add_queue vis q' (adj u)
        simp only [List.length_cons] at hfuel
        change unvisitedCount (bfsScan vis q' (adj u)).1 + (bfsScan vis q' (adj u)).2.1.length ≤
          fuel
        omega
      have hs_vis' : r.1[s.1] = true := bfsScan_vis_mono vis q' (adj u) s hs_vis
      have hnd' : r.2.1.Nodup := bfsScan_queue_nodup vis q' (adj u) hq'_nd hq'_vis
      have hqv' : ∀ x ∈ r.2.1, r.1[x.1] = true := fun x hx =>
        bfsScan_queue_sub_vis vis q' (adj u) hq'_vis hx
      have hdone' : ∀ x ∈ insert u done, r.1[x.1] = true := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxu | hxd
        · subst x; exact bfsScan_vis_mono vis q' (adj u) u hu_vis
        · exact bfsScan_vis_mono vis q' (adj u) x (hdone x hxd)
      have hdisj' : ∀ x ∈ r.2.1, x ∉ insert u done := by
        refine bfsScan_queue_disjoint vis q' (adj u) (insert u done)
          (fun x hx => ?_) (fun x hx => ?_)
        · rcases Finset.mem_insert.mp hx with hxu | hxd
          · subst x; exact hu_vis
          · exact hdone x hxd
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hxu | hxd
          · subst x; exact hu_not_q' hx
          · exact hdisj x (List.mem_cons_of_mem u hx) hxd
      have hreach' : ∀ x : Fin n, r.1[x.1] = true → G.Reachable s x := by
        intro x hx
        rcases bfsScan_vis_mem vis q' (adj u) hx with hv | hnbr
        · exact hreach x hv
        · exact (hreach u hu_vis).trans ((hadj.1 u x).mp hnbr).reachable
      have hclosed' : ∀ x ∈ insert u done, ∀ y, G.Adj x y → r.1[y.1] = true := by
        intro x hx y hxy
        rcases Finset.mem_insert.mp hx with hxu | hxd
        · subst x; exact bfsScan_mem_vis vis q' (adj u) ((hadj.1 u y).mpr hxy)
        · exact bfsScan_vis_mono vis q' (adj u) y (hclosed x hxd y hxy)
      have hpart' : ∀ x : Fin n, r.1[x.1] = true → x ∈ insert u done ∨ x ∈ r.2.1 := by
        intro x hx
        by_cases hxv : vis[x.1] = true
        · rcases hpart x hxv with hxd | hxq
          · exact Or.inl (Finset.mem_insert_of_mem hxd)
          · rcases List.mem_cons.mp hxq with rfl | hxq'
            · exact Or.inl (Finset.mem_insert_self x done)
            · exact Or.inr (bfsScan_new_in_queue vis q' (adj u) (Or.inl hxq'))
        · have hxf : vis[x.1] = false := Bool.eq_false_iff.mpr hxv
          exact Or.inr (bfsScan_new_in_queue vis q' (adj u) (Or.inr ⟨hxf, hx⟩))
      have hrec := ih r.1 r.2.1 (insert u done) hfuel' hs_vis' hnd' hqv' hdone' hdisj'
        hreach' hclosed' hpart'
      refine ⟨hrec.1, ?_⟩
      change (bfsLoop adj fuel r.1 r.2.1).2 + r.2.2 + 1 ≤ _
      have hsteps : r.2.2 = (adj u).length := bfsScan_steps vis q' (adj u)
      have hu_sdiff : u ∈ Finset.univ \ done :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_done⟩
      have hsdiff_eq : Finset.univ \ insert u done = (Finset.univ \ done).erase u := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
          Finset.mem_erase]
      have hsum_split := Finset.sum_erase_add (Finset.univ \ done)
        (fun v : Fin n => (adj v).length + 1) hu_sdiff
      have hrec2 := hrec.2
      rw [hsdiff_eq] at hrec2
      omega

/-- Exact correctness and linear `O(n + m)` work bound for `bfsReachable`. -/
theorem bfsReachable_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hadj : AdjListValid G adj) (s t : Fin n) :
    let res := bfsReachable adj s t
    (res.1 = true ↔ G.Reachable s t) ∧
    res.2 ≤ 2 * G.edgeFinset.card + n + 1 := by
  let vis0 := (Vector.replicate n false).set s.1 true
  have hs0 : vis0[s.1] = true := by simp [vis0]
  have hunvis : unvisitedCount vis0 + 1 = n := by
    unfold unvisitedCount
    have hfilt : (Finset.univ.filter fun v : Fin n => vis0[v.1] = false) = Finset.univ.erase s := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, vis0]
      by_cases hvs : v = s
      · subst hvs; simp
      · have hne : s.1 ≠ v.1 := fun h => hvs (Fin.ext h.symm)
        simp [Vector.getElem_set_ne (h := hne), hvs]
    rw [hfilt]
    have := Finset.card_erase_add_one (Finset.mem_univ s)
    rwa [Finset.card_fin] at this
  have hloop := bfsLoop_spec hadj s n vis0 [s] ∅ (by simp [hunvis]) hs0
    (List.nodup_singleton s)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hs0)
    (fun x hx => (Finset.notMem_empty x hx).elim)
    (fun x _ => Finset.notMem_empty x)
    (fun x hx => by
      by_cases hxs : x = s
      · subst hxs; exact SimpleGraph.Reachable.refl x
      · have hne : s.1 ≠ x.1 := fun h => hxs (Fin.ext h.symm)
        simp [vis0, Vector.getElem_set_ne (h := hne)] at hx)
    (fun x hx => (Finset.notMem_empty x hx).elim)
    (fun x hx => by
      by_cases hxs : x = s
      · subst hxs; exact Or.inr List.mem_cons_self
      · have hne : s.1 ≠ x.1 := fun h => hxs (Fin.ext h.symm)
        simp [vis0, Vector.getElem_set_ne (h := hne)] at hx)
  refine ⟨hloop.1 t, ?_⟩
  have hsum_deg : ∑ u : Fin n, (adj u).length = 2 * G.edgeFinset.card := by
    have hlen (u : Fin n) : (adj u).length = G.degree u := by
      rw [← List.toFinset_card_of_nodup (hadj.2 u)]
      congr 1
      ext v
      simp [List.mem_toFinset, SimpleGraph.mem_neighborFinset, hadj.1]
    simp only [hlen]
    exact G.sum_degrees_eq_twice_card_edges
  have hsum_bound : ∑ u ∈ Finset.univ \ (∅ : Finset (Fin n)), ((adj u).length + 1) =
      2 * G.edgeFinset.card + n := by
    rw [Finset.sdiff_empty, Finset.sum_add_distrib, hsum_deg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have h2 := hloop.2
  rw [hsum_bound] at h2
  change (bfsLoop adj n vis0 [s]).2 + 1 ≤ _
  omega

end BFSConnectivity

section TheoremBottleneck

/-- Filtered adjacency list keeping edges of `G` whose bottleneck power requirement is strictly
greater than `p`. -/
noncomputable def filteredAdj {n : ℕ} (adj : Fin n → List (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (s t : Fin n) (p : ℝ) : Fin n → List (Fin n) :=
  fun u => (adj u).filter fun v => decide (p < edgePowerReq s t w s(u, v))

/-- Validity of `filteredAdj` for `residualGraph G w (uniformPower s t p)`. -/
theorem adjListValid_filteredAdj {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : AdjListValid G adj) {w : Sym2 (Fin n) → ℝ} {s t : Fin n} (hnadj : ¬ G.Adj s t)
    (p : ℝ) :
    AdjListValid (residualGraph G w (uniformPower s t p)) (filteredAdj adj w s t p) := by
  classical
  refine ⟨fun u v => ?_, fun u => (hadj.2 u).filter _⟩
  simp only [filteredAdj, List.mem_filter, decide_eq_true_eq, hadj.1 u v,
    adj_residualGraph_uniformPower_iff hnadj]

/-- Connectivity probe used by binary search: returns `(disconnected, work)` where `work` counts
both edge-filtering scans and BFS operations. -/
noncomputable def bottleneckProbe {n : ℕ} (adj : Fin n → List (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (s t : Fin n) (p : ℝ) : Bool × ℕ :=
  let adj' := filteredAdj adj w s t p
  let res := bfsReachable adj' s t
  (!res.1, res.2 + ∑ u : Fin n, (adj u).length)

/-- **Theorem 1 (Section 4, `main.tex:332–348`)**: Minimum Bottleneck
Shared-Power Edge Cut can be solved optimally via step-counted merge sort
(`Cslib.Algorithms.Lean.TimeM.mergeSort`) on the `m` edge power requirements and binary search with
`s`–`t` connectivity probes, using at most `Nat.clog 2 (m + 1)` probes, at most `m * Nat.clog 2 m`
sorting comparisons, and `O((n + m) log m)` total work (specifically, at most
`5 * (n + m + 1) * (Nat.clog 2 (m + 1) + 1)` elementary operations, counting `TimeM.mergeSort`
comparisons, adjacency filtering, and BFS steps). -/
theorem theorem_bottleneck {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → List (Fin n)) (hadj : AdjListValid G adj)
    (w : Sym2 (Fin n) → ℝ) (s t : Fin n)
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) :
    let m := G.edgeFinset.card
    let rawReqs : List ℝ := G.edgeFinset.toList.map (edgePowerReq s t w)
    let sortRes := Cslib.Algorithms.Lean.TimeM.mergeSort rawReqs
    let sortedReqs : List ℝ := 0 :: sortRes.ret
    let arr : Array ℝ := sortedReqs.toArray
    let test : ℝ → Bool := fun p => (bottleneckProbe adj w s t p).1
    let res := binSearchMin arr test 0 m
    arr[res.1]! = bottleneckOpt G w s t ∧
    IsBottleneckOptimal G w s t arr[res.1]! ∧
    res.2 ≤ Nat.clog 2 (m + 1) ∧
    sortRes.time ≤ m * Nat.clog 2 m ∧
    (∀ p, (bottleneckProbe adj w s t p).2 ≤ 4 * m + n + 1) ∧
    sortRes.time + res.2 * (4 * m + n + 1) ≤
      5 * (n + m + 1) * (Nat.clog 2 (m + 1) + 1) := by
  classical
  intro m rawReqs sortRes sortedReqs arr test res
  have hsort_ret : sortRes.ret = rawReqs.mergeSort (fun a b => decide (a ≤ b)) :=
    Cslib.Algorithms.Lean.TimeM.ret_mergeSortM rawReqs _
  have hraw_len : rawReqs.length = m := by
    simp [rawReqs, m]
  have hsorted_len : sortedReqs.length = m + 1 := by
    simp [sortedReqs, hsort_ret, hraw_len]
  have harr_size : arr.size = m + 1 := by
    simp [arr, hsorted_len]
  have hsorted_pair : sortRes.ret.Pairwise (· ≤ ·) := by
    simpa [sortRes] using Cslib.Algorithms.Lean.TimeM.mergeSort_sorted rawReqs
  have hsorted_all : sortedReqs.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hsorted_pair⟩
    have hx_raw : x ∈ rawReqs := by
      rw [hsort_ret] at hx
      exact (List.mem_mergeSort (le := fun a b => decide (a ≤ b))).mp hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx_raw
    exact edgePowerReq_nonneg hw e
  have harr_mono : ∀ i j, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]! := by
    intro i j hij hj
    have hi : i < sortedReqs.length := by simpa [arr] using Nat.lt_of_le_of_lt hij hj
    have hj' : j < sortedReqs.length := by simpa [arr] using hj
    have hget_i : arr[i]! = sortedReqs[i] := by simp [arr, hi]
    have hget_j : arr[j]! = sortedReqs[j] := by simp [arr, hj']
    rw [hget_i, hget_j]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted_all i j hi hj' hlt
  have hprobe_spec (p : ℝ) :
      test p = true ↔ ¬ (residualGraph G w (uniformPower s t p)).Reachable s t := by
    have hvalid := adjListValid_filteredAdj hadj (w := w) hnadj p
    have hbfs := (bfsReachable_spec hvalid s t).1
    simp only [test, bottleneckProbe, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr hbfs
  have hprobe_feas (p : ℝ) (hp : 0 ≤ p) :
      test p = true ↔ IsBottleneckFeasible G w s t p := by
    rw [hprobe_spec p, isBottleneckFeasible_iff]
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  have harr_nonneg (i : ℕ) (hi : i < arr.size) : 0 ≤ arr[i]! := by
    have h0 : arr[0]! = 0 := by simp [arr, sortedReqs]
    rw [← h0]
    exact harr_mono 0 i (Nat.zero_le i) hi
  have htest_mono : ∀ i j, i ≤ j → j < arr.size → test arr[i]! = true → test arr[j]! = true := by
    intro i j hij hj hi
    have hfi : IsBottleneckFeasible G w s t arr[i]! :=
      (hprobe_feas arr[i]! (harr_nonneg i (Nat.lt_of_le_of_lt hij hj))).mp hi
    exact (hprobe_feas arr[j]! (harr_nonneg j hj)).mpr (hfi.mono (harr_mono i j hij hj))
  -- Every element of `bottleneckCandidates` appears in `arr`.
  have hcand_mem : ∀ r ∈ bottleneckCandidates G w s t, ∃ i < arr.size, arr[i]! = r := by
    intro r hr
    have hr_list : r ∈ sortedReqs := by
      rcases Finset.mem_insert.mp hr with rfl | himg
      · exact List.mem_cons_self
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himg
        refine List.mem_cons_of_mem 0 ?_
        rw [hsort_ret]
        exact (List.mem_mergeSort (le := fun a b => decide (a ≤ b))).mpr
          (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_list
    exact ⟨i, by simpa [arr] using hi, by simp [arr, hi]⟩
  obtain ⟨pStar, hpStar_cand, hpStar_opt, hpStar_eq⟩ := exists_isBottleneckOptimal hst hnadj
  obtain ⟨iStar, hiStar_lt, hiStar_eq⟩ := hcand_mem pStar hpStar_cand
  have htest_hi : test arr[m]! = true := by
    have hstar_true : test arr[iStar]! = true :=
      (hprobe_feas arr[iStar]! (harr_nonneg iStar hiStar_lt)).mpr (hiStar_eq ▸ hpStar_opt.feasible)
    exact htest_mono iStar m (by omega) (by omega) hstar_true
  have hbs := binSearchMin_spec arr test htest_mono m 0 m (by omega) (Nat.zero_le m)
    (by omega) htest_hi (fun j hj => (Nat.not_lt_zero j hj).elim)
  have hres_le_m : res.1 ≤ m := hbs.2.1
  have hres_lt : res.1 < arr.size := by omega
  have hres_feas : IsBottleneckFeasible G w s t arr[res.1]! :=
    (hprobe_feas arr[res.1]! (harr_nonneg res.1 hres_lt)).mp hbs.2.2.1
  have hres_le_pStar : arr[res.1]! ≤ pStar := by
    have hidx_le : res.1 ≤ iStar := by
      by_contra hgt
      push Not at hgt
      have hfalse := hbs.2.2.2.1 iStar hgt
      have htrue : test arr[iStar]! = true :=
        (hprobe_feas arr[iStar]! (harr_nonneg iStar hiStar_lt)).mpr
          (hiStar_eq ▸ hpStar_opt.feasible)
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    rw [← hiStar_eq]
    exact harr_mono res.1 iStar hidx_le hiStar_lt
  have hres_eq_pStar : arr[res.1]! = pStar :=
    le_antisymm hres_le_pStar (hpStar_opt.le_of_feasible hres_feas)
  have hprobe_work (p : ℝ) : (bottleneckProbe adj w s t p).2 ≤ 4 * m + n + 1 := by
    have hvalid := adjListValid_filteredAdj hadj (w := w) hnadj p
    have hbfs := (bfsReachable_spec hvalid s t).2
    have hcard_le : (residualGraph G w (uniformPower s t p)).edgeFinset.card ≤ m := by
      refine Finset.card_le_card fun e he => ?_
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono (residualGraph_le G w _) he
    have hsum_adj : ∑ u : Fin n, (adj u).length = 2 * m := by
      have hlen (u : Fin n) : (adj u).length = G.degree u := by
        rw [← List.toFinset_card_of_nodup (hadj.2 u)]
        congr 1
        ext v
        simp [List.mem_toFinset, SimpleGraph.mem_neighborFinset, hadj.1]
      simp only [hlen]
      exact G.sum_degrees_eq_twice_card_edges
    simp only [bottleneckProbe, hsum_adj]
    omega
  have hprobes_le : res.2 ≤ Nat.clog 2 (m + 1) := by
    simpa [res] using hbs.2.2.2.2
  have hsort_time : sortRes.time ≤ m * Nat.clog 2 m := by
    simpa [sortRes, hraw_len] using Cslib.Algorithms.Lean.TimeM.mergeSort_time rawReqs
  have hclog_mono : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  have hsort_time_le : sortRes.time ≤ m * Nat.clog 2 (m + 1) :=
    le_trans hsort_time (Nat.mul_le_mul_left m hclog_mono)
  have htotal_work : sortRes.time + res.2 * (4 * m + n + 1) ≤
      5 * (n + m + 1) * (Nat.clog 2 (m + 1) + 1) := by
    have h1 : res.2 * (4 * m + n + 1) ≤ Nat.clog 2 (m + 1) * (4 * m + n + 1) :=
      Nat.mul_le_mul_right _ hprobes_le
    nlinarith
  exact ⟨hres_eq_pStar.trans hpStar_eq, hres_eq_pStar ▸ hpStar_opt, hprobes_le, hsort_time,
    hprobe_work, htotal_work⟩

end TheoremBottleneck

end Papers.arxiv_1806_04742
