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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Minimum Shared-Power Edge Cut: Core Definitions and Existence of Optima

This module introduces the core mathematical definitions for the Minimum Shared-Power Edge Cut
problem (MSPEC) and the Minimum Bottleneck Shared-Power Edge Cut problem from
Sergio Cabello, Kshitij Jain, Anna Lubiw, and Debajyoti Mondal,
*Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`, Sections 1 and 4), and proves foundational
properties including cut-partition characterization and attainment of optima.

## Main definitions

* `Papers.arxiv_1806_04742.internalVerts`: the internal vertex set `V = α \ {s, t}`.
* `Papers.arxiv_1806_04742.IsPowerAssignment`: a non-negative vertex power assignment with
  `p s = p t = 0`.
* `Papers.arxiv_1806_04742.residualGraph`: the subgraph obtained by removing all edges
  `{u, v}` with `p u + p v ≥ w s(u, v)`.
* `Papers.arxiv_1806_04742.removedEdges`: the set of edges removed by a power assignment.
* `Papers.arxiv_1806_04742.IsFeasible`, `IsOptimal`, `mspecOpt`: feasible solutions, optimal
  solutions, and optimal objective value of MSPEC.
* `Papers.arxiv_1806_04742.uniformPower`, `edgePowerReq`, `IsBottleneckFeasible`,
  `IsBottleneckOptimal`, `bottleneckOpt`: definitions for Minimum Bottleneck Shared-Power Edge Cut.

## Main results

* `Papers.arxiv_1806_04742.isFeasible_iff_exists_cut`: a power assignment disconnects `s` and `t`
  if and only if it covers all crossing edges of some `s`–`t` vertex partition.
* `Papers.arxiv_1806_04742.exists_isOptimal`: every finite MSPEC instance with `s ≠ t` and
  `¬ G.Adj s t` admits an optimal power assignment attaining `mspecOpt`.
-/

public section

namespace Papers.arxiv_1806_04742

section BasicDefs

variable {α : Type*}

/-- The set of internal vertices `V` (all vertices other than the terminals `s` and `t`). -/
def internalVerts [Fintype α] [DecidableEq α] (s t : α) : Finset α :=
  (Finset.univ.erase s).erase t

/-- The number `n = |V|` of internal vertices. -/
def numInternal [Fintype α] [DecidableEq α] (s t : α) : ℕ :=
  (internalVerts s t).card

/-- `numInternal s t` equals the cardinality of `internalVerts s t`. -/
theorem numInternal_eq_card [Fintype α] [DecidableEq α] (s t : α) :
    numInternal s t = (internalVerts s t).card := by
  rfl

theorem mem_internalVerts [Fintype α] [DecidableEq α] {s t v : α} :
    v ∈ internalVerts s t ↔ v ≠ s ∧ v ≠ t := by
  simp only [internalVerts, Finset.mem_erase, Finset.mem_univ, and_true]
  exact and_comm

theorem card_internalVerts_add_two [Fintype α] [DecidableEq α] {s t : α} (hst : s ≠ t) :
    numInternal s t + 2 = Fintype.card α := by
  have ht : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  have h1 : ((Finset.univ.erase s).erase t).card + 1 = (Finset.univ.erase s).card :=
    Finset.card_erase_add_one ht
  have h2 : (Finset.univ.erase s).card + 1 = Fintype.card α :=
    Finset.card_erase_add_one (Finset.mem_univ s)
  simp only [numInternal, internalVerts]
  omega

/-- A valid power assignment for MSPEC assigns a non-negative power to every vertex and fixes
`p s = p t = 0`. -/
def IsPowerAssignment (s t : α) (p : α → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ p s = 0 ∧ p t = 0

theorem isPowerAssignment_iff {s t : α} {p : α → ℝ} :
    IsPowerAssignment s t p ↔ (∀ v, 0 ≤ p v) ∧ p s = 0 ∧ p t = 0 :=
  Iff.rfl

theorem IsPowerAssignment.nonneg {s t : α} {p : α → ℝ} (hp : IsPowerAssignment s t p) (v : α) :
    0 ≤ p v :=
  hp.1 v

theorem IsPowerAssignment.at_s {s t : α} {p : α → ℝ} (hp : IsPowerAssignment s t p) :
    p s = 0 :=
  hp.2.1

theorem IsPowerAssignment.at_t {s t : α} {p : α → ℝ} (hp : IsPowerAssignment s t p) :
    p t = 0 :=
  hp.2.2

/-- The residual subgraph `G_p` obtained from `G` by removing all edges `{u, v}` satisfying
`p u + p v ≥ w s(u, v)`. -/
def residualGraph (G : SimpleGraph α) (w : Sym2 α → ℝ) (p : α → ℝ) : SimpleGraph α where
  Adj u v := G.Adj u v ∧ p u + p v < w s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [add_comm, Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

theorem residualGraph_adj {G : SimpleGraph α} {w : Sym2 α → ℝ} {p : α → ℝ} {u v : α} :
    (residualGraph G w p).Adj u v ↔ G.Adj u v ∧ p u + p v < w s(u, v) :=
  Iff.rfl

theorem residualGraph_le (G : SimpleGraph α) (w : Sym2 α → ℝ) (p : α → ℝ) :
    residualGraph G w p ≤ G :=
  fun _ _ h => h.1

theorem residualGraph_anti (G : SimpleGraph α) (w : Sym2 α → ℝ) {p q : α → ℝ}
    (hpq : ∀ v, p v ≤ q v) :
    residualGraph G w q ≤ residualGraph G w p :=
  fun u v ⟨huv, hlt⟩ => ⟨huv, lt_of_le_of_lt (add_le_add (hpq u) (hpq v)) hlt⟩

/-- The set of edges of `G` removed (activated) by the power assignment `p`. -/
def removedEdges (G : SimpleGraph α) (w : Sym2 α → ℝ) (p : α → ℝ) : Set (Sym2 α) :=
  {e ∈ G.edgeSet |
    Sym2.lift ⟨fun u v => w s(u, v) ≤ p u + p v,
      fun u v => by simp only [add_comm, Sym2.eq_swap]⟩ e}

theorem mem_removedEdges_mk {G : SimpleGraph α} {w : Sym2 α → ℝ} {p : α → ℝ} {u v : α} :
    s(u, v) ∈ removedEdges G w p ↔ G.Adj u v ∧ w s(u, v) ≤ p u + p v := by
  simp only [removedEdges, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.lift_mk]

theorem residualGraph_eq_deleteEdges (G : SimpleGraph α) (w : Sym2 α → ℝ) (p : α → ℝ) :
    residualGraph G w p = G.deleteEdges (removedEdges G w p) := by
  ext u v
  simp only [residualGraph_adj, SimpleGraph.deleteEdges_adj, mem_removedEdges_mk, not_and, not_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩

/-- Total power `∑ v, p v` of a power assignment (which equals `∑ v ∈ internalVerts s t, p v`
whenever `p s = p t = 0`). -/
def totalPower [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ v, p v

theorem totalPower_eq_sum [Fintype α] (p : α → ℝ) : totalPower p = ∑ v, p v := by
  rfl

theorem totalPower_nonneg [Fintype α] {s t : α} {p : α → ℝ} (hp : IsPowerAssignment s t p) :
    0 ≤ totalPower p :=
  Finset.sum_nonneg fun v _ => hp.1 v

@[gcongr]
theorem totalPower_mono [Fintype α] {p q : α → ℝ} (hpq : ∀ v, p v ≤ q v) :
    totalPower p ≤ totalPower q :=
  Finset.sum_le_sum fun v _ => hpq v

theorem totalPower_eq_sum_internal [Fintype α] [DecidableEq α] {s t : α} {p : α → ℝ}
    (hp : IsPowerAssignment s t p) :
    totalPower p = ∑ v ∈ internalVerts s t, p v := by
  unfold totalPower internalVerts
  symm
  by_cases hts : t = s
  · subst hts
    rw [Finset.erase_idem, Finset.sum_erase_eq_sub (Finset.mem_univ t), hp.2.1, sub_zero]
  · rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩), hp.2.2, sub_zero,
      Finset.sum_erase_eq_sub (Finset.mem_univ s), hp.2.1, sub_zero]

/-- A power assignment `p` is feasible for MSPEC on `(G, w, s, t)` if it is a valid power
assignment and `s` and `t` are disconnected in `residualGraph G w p`. -/
def IsFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ) : Prop :=
  IsPowerAssignment s t p ∧ ¬ (residualGraph G w p).Reachable s t

theorem isFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ} :
    IsFeasible G w s t p ↔ IsPowerAssignment s t p ∧ ¬ (residualGraph G w p).Reachable s t :=
  Iff.rfl

theorem IsFeasible.power {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    (hp : IsFeasible G w s t p) : IsPowerAssignment s t p :=
  hp.1

theorem IsFeasible.not_reachable {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    (hp : IsFeasible G w s t p) : ¬ (residualGraph G w p).Reachable s t :=
  hp.2

theorem IsFeasible.mono {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p q : α → ℝ}
    (hp : IsFeasible G w s t p) (hq : IsPowerAssignment s t q) (hpq : ∀ v, p v ≤ q v) :
    IsFeasible G w s t q :=
  ⟨hq, fun hr => hp.2 (hr.mono (residualGraph_anti G w hpq))⟩

theorem IsFeasible.of_removed_subset {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p q : α → ℝ}
    (hp : IsFeasible G w s t p) (hq : IsPowerAssignment s t q)
    (hsub : removedEdges G w p ⊆ removedEdges G w q) :
    IsFeasible G w s t q := by
  refine ⟨hq, fun hr => hp.2 ?_⟩
  refine hr.mono fun u v h => ?_
  rw [residualGraph_adj] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hle
  push Not at hle
  have hmem : s(u, v) ∈ removedEdges G w q := hsub (mem_removedEdges_mk.mpr ⟨h.1, hle⟩)
  linarith [(mem_removedEdges_mk.mp hmem).2]

/-- A power assignment `p` is optimal for MSPEC if it is feasible and minimizes `totalPower`. -/
def IsOptimal [Fintype α] (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ) : Prop :=
  IsFeasible G w s t p ∧ ∀ q, IsFeasible G w s t q → totalPower p ≤ totalPower q

theorem isOptimal_iff [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ} :
    IsOptimal G w s t p ↔
      IsFeasible G w s t p ∧ ∀ q, IsFeasible G w s t q → totalPower p ≤ totalPower q :=
  Iff.rfl

theorem IsOptimal.feasible [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    (hp : IsOptimal G w s t p) : IsFeasible G w s t p :=
  hp.1

theorem IsOptimal.le_totalPower [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {p q : α → ℝ} (hp : IsOptimal G w s t p) (hq : IsFeasible G w s t q) :
    totalPower p ≤ totalPower q :=
  hp.2 q hq

/-- The optimal MSPEC objective value `OPT`. -/
noncomputable def mspecOpt [Fintype α] (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) : ℝ :=
  sInf (totalPower '' {p | IsFeasible G w s t p})

/-- Cut-partition characterization of MSPEC feasibility: a valid power assignment disconnects `s`
and `t` if and only if there exists a vertex set `S` with `s ∈ S` and `t ∉ S` such that every
crossing edge is removed by `p`. -/
theorem isFeasible_iff_exists_cut [Finite α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {p : α → ℝ} (hp : IsPowerAssignment s t p) :
    IsFeasible G w s t p ↔
      ∃ S : Finset α, s ∈ S ∧ t ∉ S ∧
        ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → w s(u, v) ≤ p u + p v := by
  classical
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro hfeas
    refine ⟨Finset.univ.filter fun v => (residualGraph G w p).Reachable s v, ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact SimpleGraph.Reachable.refl s
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfeas.2
    · intro u hu v hv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      by_contra hlt
      push Not at hlt
      exact hv (hu.trans (SimpleGraph.Adj.reachable ⟨huv, hlt⟩))
  · rintro ⟨S, hs, ht, hcut⟩
    refine ⟨hp, fun ⟨walk⟩ => ht ?_⟩
    suffices ∀ {a b : α}, (residualGraph G w p).Walk a b → a ∈ S → b ∈ S from this walk hs
    intro a b w_walk
    induction w_walk with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      by_contra hy
      linarith [hcut x hx y hy hxy.1, hxy.2]

end BasicDefs

section UniformPower

variable {α : Type*}

/-- Uniform power assignment assigning `c` to every internal vertex and `0` to `s` and `t`. -/
def uniformPower [DecidableEq α] (s t : α) (c : ℝ) : α → ℝ :=
  fun v => if v = s ∨ v = t then 0 else c

theorem uniformPower_apply_s [DecidableEq α] (s t : α) (c : ℝ) :
    uniformPower s t c s = 0 := by
  simp [uniformPower]

theorem uniformPower_apply_t [DecidableEq α] (s t : α) (c : ℝ) :
    uniformPower s t c t = 0 := by
  simp [uniformPower]

theorem uniformPower_apply_internal [DecidableEq α] {s t v : α} (hs : v ≠ s) (ht : v ≠ t)
    (c : ℝ) : uniformPower s t c v = c := by
  simp [uniformPower, hs, ht]

theorem isPowerAssignment_uniformPower [DecidableEq α] {s t : α} {c : ℝ} (hc : 0 ≤ c) :
    IsPowerAssignment s t (uniformPower s t c) := by
  refine ⟨fun v => ?_, uniformPower_apply_s s t c, uniformPower_apply_t s t c⟩
  unfold uniformPower
  split_ifs <;> linarith

theorem totalPower_uniformPower [Fintype α] [DecidableEq α] {s t : α} {c : ℝ} (hc : 0 ≤ c) :
    totalPower (uniformPower s t c) = (numInternal s t : ℝ) * c := by
  rw [totalPower_eq_sum_internal (isPowerAssignment_uniformPower hc)]
  have hsum : ∑ v ∈ internalVerts s t, uniformPower s t c v = ∑ _v ∈ internalVerts s t, c :=
    Finset.sum_congr rfl fun v hv => by
      obtain ⟨hs, ht⟩ := mem_internalVerts.mp hv
      exact uniformPower_apply_internal hs ht c
  rw [hsum, Finset.sum_const, nsmul_eq_mul, numInternal]

/-- Maximum non-negative edge weight of `G` (or `0` if `G` has no edges). -/
noncomputable def maxEdgeWeight (G : SimpleGraph α) (w : Sym2 α → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) (w '' G.edgeSet))

theorem maxEdgeWeight_nonneg [Finite α] (G : SimpleGraph α) (w : Sym2 α → ℝ) :
    0 ≤ maxEdgeWeight G w := by
  have hfin : (insert (0 : ℝ) (w '' G.edgeSet)).Finite :=
    (Set.toFinite G.edgeSet).image w |>.insert 0
  exact le_csSup hfin.bddAbove (Set.mem_insert 0 _)

theorem le_maxEdgeWeight [Finite α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {u v : α}
    (huv : G.Adj u v) : w s(u, v) ≤ maxEdgeWeight G w := by
  have hfin : (insert (0 : ℝ) (w '' G.edgeSet)).Finite :=
    (Set.toFinite G.edgeSet).image w |>.insert 0
  exact le_csSup hfin.bddAbove (Set.mem_insert_of_mem 0 ⟨s(u, v), huv, rfl⟩)

/-- Assigning `maxEdgeWeight G w` to every internal vertex is always feasible when `s ≠ t` and
`¬ G.Adj s t`. -/
theorem isFeasible_uniformPower_maxEdgeWeight [Finite α] [DecidableEq α] {G : SimpleGraph α}
    {w : Sym2 α → ℝ} {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    IsFeasible G w s t (uniformPower s t (maxEdgeWeight G w)) := by
  refine ⟨isPowerAssignment_uniformPower (maxEdgeWeight_nonneg G w), fun ⟨walk⟩ => ?_⟩
  cases walk with
  | nil => exact hst rfl
  | @cons _ u _ hsu _ =>
    have hus : u ≠ s := (G.ne_of_adj hsu.1).symm
    have hut : u ≠ t := fun h => hnadj (h ▸ hsu.1)
    have hle : w s(s, u) ≤ maxEdgeWeight G w := le_maxEdgeWeight hsu.1
    rw [residualGraph_adj, uniformPower_apply_s, uniformPower_apply_internal hus hut,
      zero_add] at hsu
    linarith [hsu.2]

end UniformPower

section Existence

variable {α : Type*} [Fintype α]

/-- Clamping every vertex power at `maxEdgeWeight G w` preserves feasibility and does not increase
total power. -/
theorem IsFeasible.min_maxEdgeWeight {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    (hp : IsFeasible G w s t p) :
    IsFeasible G w s t (fun v => min (p v) (maxEdgeWeight G w)) ∧
      totalPower (fun v => min (p v) (maxEdgeWeight G w)) ≤ totalPower p := by
  set M := maxEdgeWeight G w
  have hM : 0 ≤ M := maxEdgeWeight_nonneg G w
  have hpa : IsPowerAssignment s t (fun v => min (p v) M) :=
    ⟨fun v => le_min (hp.1.1 v) hM, by simp [hp.1.2.1, hM], by simp [hp.1.2.2, hM]⟩
  refine ⟨hp.of_removed_subset hpa fun e he => ?_, totalPower_mono fun v => min_le_left _ _⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨huv, hle⟩ := mem_removedEdges_mk.mp he
    refine mem_removedEdges_mk.mpr ⟨huv, ?_⟩
    have hwM : w s(u, v) ≤ M := le_maxEdgeWeight huv
    rcases le_total (p u) M with hu | hu <;> rcases le_total (p v) M with hv | hv
    · rw [min_eq_left hu, min_eq_left hv]; exact hle
    · rw [min_eq_right hv]; linarith [le_min (hp.1.1 u) hM]
    · rw [min_eq_right hu]; linarith [le_min (hp.1.1 v) hM]
    · rw [min_eq_right hu, min_eq_right hv]; linarith

/-- Every finite MSPEC instance with `s ≠ t` and `¬ G.Adj s t` admits an optimal power assignment,
and its total power equals `mspecOpt G w s t`. -/
theorem exists_isOptimal {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ p, IsOptimal G w s t p ∧ totalPower p = mspecOpt G w s t := by
  classical
  set M := maxEdgeWeight G w
  set Box : Set (α → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M
  have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  let cutSet (S : Finset α) : Set (α → ℝ) :=
    {p | p s = 0 ∧ p t = 0 ∧ ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → w s(u, v) ≤ p u + p v}
  have hclosed_cut (S : Finset α) : IsClosed (cutSet S) := by
    have h1 : IsClosed {p : α → ℝ | p s = 0} :=
      isClosed_eq (continuous_apply s) continuous_const
    have h2 : IsClosed {p : α → ℝ | p t = 0} :=
      isClosed_eq (continuous_apply t) continuous_const
    have h3 : IsClosed {p : α → ℝ | ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → w s(u, v) ≤ p u + p v} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply u).add (continuous_apply v))
    exact h1.inter (h2.inter h3)
  let validCuts : Finset (Finset α) := Finset.univ.filter fun S => s ∈ S ∧ t ∉ S
  have hclosed_union : IsClosed (⋃ S ∈ validCuts, cutSet S) :=
    validCuts.finite_toSet.isClosed_biUnion fun S _ => hclosed_cut S
  set K : Set (α → ℝ) := Box ∩ ⋃ S ∈ validCuts, cutSet S
  have hK_compact : IsCompact K := hBox.inter_right hclosed_union
  have hK_eq : K = {p | IsFeasible G w s t p ∧ ∀ v, p v ≤ M} := by
    ext p
    simp only [K, Box, validCuts, cutSet, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hbox, S, ⟨hs, ht⟩, hps, hpt, hcut⟩
      have hpa : IsPowerAssignment s t p := ⟨fun v => (hbox v).1, hps, hpt⟩
      exact ⟨(isFeasible_iff_exists_cut hpa).mpr ⟨S, hs, ht, hcut⟩, fun v => (hbox v).2⟩
    · rintro ⟨hfeas, hle⟩
      obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hfeas.1).mp hfeas
      exact ⟨fun v => ⟨hfeas.1.1 v, hle v⟩, S, ⟨hs, ht⟩, hfeas.1.2.1, hfeas.1.2.2, hcut⟩
  have hK_nonempty : K.Nonempty := by
    rw [hK_eq]
    refine ⟨uniformPower s t M, isFeasible_uniformPower_maxEdgeWeight hst hnadj, fun v => ?_⟩
    unfold uniformPower
    split_ifs
    · exact maxEdgeWeight_nonneg G w
    · exact le_rfl
  have hcont : Continuous (totalPower : (α → ℝ) → ℝ) := by
    unfold totalPower
    fun_prop
  obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn hK_nonempty hcont.continuousOn
  rw [hK_eq] at hpK
  have hopt : IsOptimal G w s t p := by
    refine ⟨hpK.1, fun q hq => ?_⟩
    obtain ⟨hq_clamped, hle_q⟩ := hq.min_maxEdgeWeight
    have hqK : (fun v => min (q v) M) ∈ K := by
      rw [hK_eq]
      exact ⟨hq_clamped, fun v => min_le_right _ _⟩
    exact (hpmin hqK).trans hle_q
  refine ⟨p, hopt, ?_⟩
  unfold mspecOpt
  apply le_antisymm
  · exact le_csInf ⟨totalPower p, p, hopt.1, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hopt.2 q hq)
  · exact csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact totalPower_nonneg hq.1⟩ ⟨p, hopt.1, rfl⟩

theorem mspecOpt_nonneg {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    0 ≤ mspecOpt G w s t := by
  obtain ⟨p, hopt, hval⟩ := exists_isOptimal hst hnadj
  rw [← hval]
  exact totalPower_nonneg hopt.1.1

theorem mspecOpt_le_totalPower {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    (hp : IsFeasible G w s t p) :
    mspecOpt G w s t ≤ totalPower p := by
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact totalPower_nonneg hq.1

theorem IsOptimal.totalPower_eq_mspecOpt {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {p : α → ℝ} (hp : IsOptimal G w s t p) :
    totalPower p = mspecOpt G w s t := by
  apply le_antisymm
  · exact le_csInf ⟨totalPower p, p, hp.1, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hp.2 q hq)
  · exact mspecOpt_le_totalPower hp.1

end Existence

section BottleneckDefs

variable {α : Type*} [DecidableEq α]

/-- The bottleneck power requirement of an edge `{u, v}` (Section 4, proof of Theorem 1,
`main.tex:338`): `w s(u, v)` if one endpoint is in `{s, t}`, and `w s(u, v) / 2` if both endpoints
are internal. -/
noncomputable def edgePowerReq (s t : α) (w : Sym2 α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift
    ⟨fun u v => if (u = s ∨ u = t) ∨ (v = s ∨ v = t) then w s(u, v) else w s(u, v) / 2,
      fun u v => by
        simp only [Sym2.eq_swap]
        have hiff : ((u = s ∨ u = t) ∨ (v = s ∨ v = t)) ↔
            ((v = s ∨ v = t) ∨ (u = s ∨ u = t)) := or_comm
        simp only [hiff]⟩

theorem edgePowerReq_mk (s t : α) (w : Sym2 α → ℝ) (u v : α) :
    edgePowerReq s t w s(u, v) =
      if (u = s ∨ u = t) ∨ (v = s ∨ v = t) then w s(u, v) else w s(u, v) / 2 := by
  simp only [edgePowerReq, Sym2.lift_mk]

theorem edgePowerReq_nonneg {s t : α} {w : Sym2 α → ℝ} (hw : ∀ e, 0 ≤ w e) (e : Sym2 α) :
    0 ≤ edgePowerReq s t w e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgePowerReq_mk]
    split_ifs
    · exact hw _
    · linarith [hw s(u, v)]

/-- Equivalence between uniform power removal and `edgePowerReq` threshold for any non-`(s, t)`
edge. -/
theorem uniformPower_add_ge_iff {s t u v : α} (huv : u ≠ v)
    (hnst : ¬ (u = s ∧ v = t) ∧ ¬ (u = t ∧ v = s)) (w : Sym2 α → ℝ) (c : ℝ) :
    w s(u, v) ≤ uniformPower s t c u + uniformPower s t c v ↔
      edgePowerReq s t w s(u, v) ≤ c := by
  rw [edgePowerReq_mk]
  unfold uniformPower
  by_cases hu : u = s ∨ u = t <;> by_cases hv : v = s ∨ v = t
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact (hnst.1 ⟨rfl, rfl⟩).elim
    · exact (hnst.2 ⟨rfl, rfl⟩).elim
    · exact (huv rfl).elim
  · simp only [hu, hv, true_or, ↓reduceIte, zero_add]
  · simp only [hu, hv, or_true, ↓reduceIte, add_zero]
  · simp only [hu, hv, or_self, ↓reduceIte]
    constructor <;> intro h <;> linarith

/-- A bottleneck power `c` is feasible if `0 ≤ c` and assigning `uniformPower s t c` disconnects
`s` and `t`. -/
def IsBottleneckFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (c : ℝ) : Prop :=
  0 ≤ c ∧ ¬ (residualGraph G w (uniformPower s t c)).Reachable s t

theorem isBottleneckFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c : ℝ} :
    IsBottleneckFeasible G w s t c ↔
      0 ≤ c ∧ ¬ (residualGraph G w (uniformPower s t c)).Reachable s t :=
  Iff.rfl

theorem IsBottleneckFeasible.nonneg {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c : ℝ}
    (hc : IsBottleneckFeasible G w s t c) : 0 ≤ c :=
  hc.1

theorem IsBottleneckFeasible.not_reachable {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c : ℝ}
    (hc : IsBottleneckFeasible G w s t c) :
    ¬ (residualGraph G w (uniformPower s t c)).Reachable s t :=
  hc.2

theorem isBottleneckFeasible_iff_isFeasible {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {c : ℝ} :
    IsBottleneckFeasible G w s t c ↔
      0 ≤ c ∧ IsFeasible G w s t (uniformPower s t c) :=
  ⟨fun ⟨hc, hnr⟩ => ⟨hc, isPowerAssignment_uniformPower hc, hnr⟩, fun ⟨hc, _, hnr⟩ => ⟨hc, hnr⟩⟩

theorem IsBottleneckFeasible.mono {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c₁ c₂ : ℝ}
    (hc : IsBottleneckFeasible G w s t c₁) (hle : c₁ ≤ c₂) :
    IsBottleneckFeasible G w s t c₂ := by
  refine ⟨hc.1.trans hle, fun hr => hc.2 (hr.mono (residualGraph_anti G w fun v => ?_))⟩
  unfold uniformPower
  split_ifs
  · exact le_rfl
  · exact hle

/-- A bottleneck power `c` is optimal if it is feasible and minimum among all feasible bottleneck
powers. -/
def IsBottleneckOptimal (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (c : ℝ) : Prop :=
  IsBottleneckFeasible G w s t c ∧ ∀ c', IsBottleneckFeasible G w s t c' → c ≤ c'

theorem isBottleneckOptimal_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c : ℝ} :
    IsBottleneckOptimal G w s t c ↔
      IsBottleneckFeasible G w s t c ∧ ∀ c', IsBottleneckFeasible G w s t c' → c ≤ c' :=
  Iff.rfl

theorem IsBottleneckOptimal.feasible {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {c : ℝ}
    (hc : IsBottleneckOptimal G w s t c) : IsBottleneckFeasible G w s t c :=
  hc.1

theorem IsBottleneckOptimal.le_of_feasible {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {c c' : ℝ} (hc : IsBottleneckOptimal G w s t c) (hc' : IsBottleneckFeasible G w s t c') :
    c ≤ c' :=
  hc.2 c' hc'

/-- The minimum bottleneck shared-power value `p*`. -/
noncomputable def bottleneckOpt (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) : ℝ :=
  sInf {c : ℝ | IsBottleneckFeasible G w s t c}

theorem IsBottleneckOptimal.eq_bottleneckOpt {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {c : ℝ} (hc : IsBottleneckOptimal G w s t c) :
    c = bottleneckOpt G w s t := by
  apply le_antisymm
  · exact le_csInf ⟨c, hc.1⟩ hc.2
  · exact csInf_le ⟨0, fun _ h => h.1⟩ hc.1

end BottleneckDefs

end Papers.arxiv_1806_04742
