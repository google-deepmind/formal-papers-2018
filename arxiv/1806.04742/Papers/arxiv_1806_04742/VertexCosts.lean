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
public import Papers.arxiv_1806_04742.Discretization
public import Papers.arxiv_1806_04742.FPTAS
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# MSPEC with Multiplicative Vertex Costs

This module formalizes Subsection 6.3 (`main.tex:595–613`) of Sergio Cabello, Kshitij Jain,
Anna Lubiw, and Debajyoti Mondal, *Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`):

* **Definitions & Attainment**: `weightedTotalPower`, `IsVertexCostOptimal`, `vertexCostOpt`, and
  compactness attainment (`exists_isVertexCostOptimal`).
* **Zero-Cost Vertex Preprocessing (`vertexCost_zero_reduction`)**: vertices with `cost v = 0` can
  be assigned `maxEdgeWeight G w` at zero cost (pruning all their incident edges), reducing
  `cost v ≥ 0` to strictly positive internal costs `cost v > 0`.
* **Power-Cost Bottleneck (`vertexCostBottleneckOpt`, `vertexCost_n_approx`)**: uniform power-cost
  `q₀ = cost v * p v`, finite candidate attainment over `O(m)` edge thresholds, and the
  `n`-approximation `q* ≤ OPT_c ≤ n * q*`.
* **Cost-Discretized FPTAS (`costDiscretizedGraph`, `mspecVertexCostFPTAS`,
  `theorem_vertexCost_fptas`)**: edge criterion `i * α / cost u + j * α / cost v < w s(u, v)`
  (`main.tex:612`), repaired copy count `c = ⌈n² / ε⌉₊ + n`, `(1 + ε)`-approximation guarantee,
  and `O(n^{5.5} m ε^{-2.5})` runtime bound.
-/

public section

namespace Papers.arxiv_1806_04742

section VertexCostDefs

variable {α : Type*}

/-- Weighted total power `∑ v, cost v * p v` for MSPEC with vertex costs (Section 6.3, line 604). -/
def weightedTotalPower [Fintype α] (cost p : α → ℝ) : ℝ :=
  ∑ v, cost v * p v

/-- `weightedTotalPower` equals the sum over all vertices. -/
theorem weightedTotalPower_eq_sum [Fintype α] (cost p : α → ℝ) :
    weightedTotalPower cost p = ∑ v, cost v * p v := by
  rfl

/-- For any valid MSPEC power assignment, `weightedTotalPower` restricts to `internalVerts s t`. -/
theorem weightedTotalPower_eq_sum_internal [Fintype α] [DecidableEq α] {s t : α}
    {cost p : α → ℝ} (hp : IsPowerAssignment s t p) :
    weightedTotalPower cost p = ∑ v ∈ internalVerts s t, cost v * p v := by
  rw [weightedTotalPower_eq_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  rw [mem_internalVerts, not_and_or, not_not, not_not] at hv
  rcases hv with rfl | rfl
  · simp [hp.at_s]
  · simp [hp.at_t]

/-- Optimality predicate for MSPEC with multiplicative vertex costs. -/
def IsVertexCostOptimal [Fintype α] (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ)
    (s t : α) (p : α → ℝ) : Prop :=
  IsFeasible G w s t p ∧
    ∀ q, IsFeasible G w s t q → weightedTotalPower cost p ≤ weightedTotalPower cost q

/-- Characterization of `IsVertexCostOptimal`. -/
theorem isVertexCostOptimal_iff [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {cost : α → ℝ}
    {s t : α} {p : α → ℝ} :
    IsVertexCostOptimal G w cost s t p ↔
      IsFeasible G w s t p ∧
        ∀ q, IsFeasible G w s t q → weightedTotalPower cost p ≤ weightedTotalPower cost q :=
  Iff.rfl

/-- Optimal objective value `OPT_c` for MSPEC with multiplicative vertex costs. -/
noncomputable def vertexCostOpt [Fintype α] (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ)
    (s t : α) : ℝ :=
  sInf {x : ℝ | ∃ p : α → ℝ, IsFeasible G w s t p ∧ weightedTotalPower cost p = x}

/-- An optimal vertex-cost power assignment attains `vertexCostOpt`. -/
theorem IsVertexCostOptimal.eq_vertexCostOpt [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {cost : α → ℝ} {s t : α} {p : α → ℝ} (hopt : IsVertexCostOptimal G w cost s t p) :
    weightedTotalPower cost p = vertexCostOpt G w cost s t := by
  apply le_antisymm
  · refine le_csInf ⟨weightedTotalPower cost p, p, hopt.1, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hopt.2 q hq
  · exact csInf_le ⟨weightedTotalPower cost p, fun _ ⟨q, hq, hx⟩ => hx ▸ hopt.2 q hq⟩
      ⟨p, hopt.1, rfl⟩

/-- Compactness attainment: every finite MSPEC instance with `s ≠ t`, `¬ G.Adj s t`, and
non-negative vertex costs admits an optimal power assignment achieving `vertexCostOpt`. -/
theorem exists_isVertexCostOptimal [Fintype α] {G : SimpleGraph α}
    {w : Sym2 α → ℝ} {cost : α → ℝ} (hcost : ∀ v, 0 ≤ cost v) {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ p : α → ℝ, IsVertexCostOptimal G w cost s t p ∧
      weightedTotalPower cost p = vertexCostOpt G w cost s t := by
  classical
  set W := maxEdgeWeight G w
  have hW_nn : 0 ≤ W := maxEdgeWeight_nonneg G w
  let Box : Set (α → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 W
  let Feas : Set (α → ℝ) := {p | IsFeasible G w s t p}
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hFeas_closed : IsClosed Feas := by
    have h1 : Feas =
        {p : α → ℝ | (∀ v, 0 ≤ p v) ∧ p s = 0 ∧ p t = 0} ∩
          ⋃ (S : Finset α) (_ : s ∈ S) (_ : t ∉ S),
            ⋂ (u ∈ S) (v : α) (_ : v ∉ S) (_ : G.Adj u v),
              {p : α → ℝ | w s(u, v) ≤ p u + p v} := by
      ext p
      simp only [Feas, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hp
        obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hp.power).mp hp
        exact ⟨isPowerAssignment_iff.mp hp.power, S, hs, ht, hcut⟩
      · rintro ⟨hpa, S, hs, ht, hcut⟩
        exact (isFeasible_iff_exists_cut (isPowerAssignment_iff.mpr hpa)).mpr ⟨S, hs, ht, hcut⟩
    rw [h1]
    refine IsClosed.inter ?_ ?_
    · have : {p : α → ℝ | (∀ v, 0 ≤ p v) ∧ p s = 0 ∧ p t = 0} =
          (⋂ v, {p : α → ℝ | 0 ≤ p v}) ∩ {p | p s = 0} ∩ {p | p t = 0} := by
        ext p; simp [and_assoc]
      rw [this]
      exact ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
        (isClosed_eq (continuous_apply s) continuous_const)).inter
        (isClosed_eq (continuous_apply t) continuous_const)
    · refine isClosed_iUnion_of_finite fun S =>
        isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
          isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun v =>
            isClosed_iInter fun _ => isClosed_iInter fun _ =>
              isClosed_le continuous_const
                ((continuous_apply u : Continuous fun p : α → ℝ => p u).add (continuous_apply v))
  have hK_compact : IsCompact (Box ∩ Feas) := hBox_compact.inter_right hFeas_closed
  have hK_nonempty : (Box ∩ Feas).Nonempty := by
    refine ⟨uniformPower s t W, fun v _ => ?_,
      isFeasible_uniformPower_maxEdgeWeight hst hnadj⟩
    by_cases hvs : v = s
    · subst hvs; rw [uniformPower_apply_s]; exact ⟨le_rfl, hW_nn⟩
    · by_cases hvt : v = t
      · subst hvt; rw [uniformPower_apply_t]; exact ⟨le_rfl, hW_nn⟩
      · rw [uniformPower_apply_internal hvs hvt]; exact ⟨hW_nn, le_rfl⟩
  have hcont : Continuous (weightedTotalPower cost) := by
    change Continuous fun p : α → ℝ => ∑ v : α, cost v * p v
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (continuous_const.mul (continuous_apply a)).add ih
  obtain ⟨p, ⟨_, hp_feas⟩, hp_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hcont.continuousOn
  have hp_opt : IsVertexCostOptimal G w cost s t p := by
    refine ⟨hp_feas, fun q hq => ?_⟩
    let q' : α → ℝ := fun v => min (q v) W
    have hq'_pa : IsPowerAssignment s t q' := by
      rw [isPowerAssignment_iff]
      exact ⟨fun v => le_min (hq.power.nonneg v) hW_nn, by simp [q', hq.power.at_s, hW_nn],
        by simp [q', hq.power.at_t, hW_nn]⟩
    have hq'_feas : IsFeasible G w s t q' := by
      obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hq.power).mp hq
      refine (isFeasible_iff_exists_cut hq'_pa).mpr ⟨S, hs, ht, fun u hu v hv huv => ?_⟩
      have hcov := hcut u hu v hv huv
      have hwW : w s(u, v) ≤ W := le_maxEdgeWeight huv
      dsimp only [q']
      rcases le_total (q u) W with hqu | hqu <;> rcases le_total (q v) W with hqv | hqv
      · rw [min_eq_left hqu, min_eq_left hqv]; exact hcov
      · rw [min_eq_right hqv]; linarith [le_min (hq.power.nonneg u) hW_nn]
      · rw [min_eq_right hqu]; linarith [le_min (hq.power.nonneg v) hW_nn]
      · rw [min_eq_right hqu, min_eq_right hqv]; linarith
    have hq'_box : q' ∈ Box := fun v _ => ⟨hq'_pa.nonneg v, min_le_right _ _⟩
    have h1 : weightedTotalPower cost p ≤ weightedTotalPower cost q' := hp_min ⟨hq'_box, hq'_feas⟩
    have h2 : weightedTotalPower cost q' ≤ weightedTotalPower cost q :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hcost v)
    exact h1.trans h2
  exact ⟨p, hp_opt, hp_opt.eq_vertexCostOpt⟩

/-- Graph obtained by deleting all edges incident to internal vertices with `cost v = 0`. -/
def zeroCostPrunedGraph (G : SimpleGraph α) (cost : α → ℝ) (s t : α) : SimpleGraph α where
  Adj u v := G.Adj u v ∧
    (u = s ∨ u = t ∨ cost u ≠ 0) ∧ (v = s ∨ v = t ∨ cost v ≠ 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- Strictly positive cost function obtained by replacing zero costs with `1`. -/
noncomputable def positiveCost (cost : α → ℝ) : α → ℝ := by
  classical
  exact fun v => if cost v = 0 then 1 else cost v

/-- **Zero-cost preprocessing reduction** (Section 6.3): for `∀ v, 0 ≤ cost v`, assigning
`maxEdgeWeight G w` to every zero-cost internal vertex removes all its incident edges at zero cost,
reducing MSPEC with non-negative vertex costs to MSPEC with strictly positive costs on
`zeroCostPrunedGraph G cost s t`. -/
theorem vertexCost_zero_reduction [Fintype α] (G : SimpleGraph α)
    (w : Sym2 α → ℝ) (cost : α → ℝ) (hcost : ∀ v, 0 ≤ cost v) {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    (∀ v, 0 < positiveCost cost v) ∧
    ¬ (zeroCostPrunedGraph G cost s t).Adj s t ∧
    vertexCostOpt G w cost s t =
      vertexCostOpt (zeroCostPrunedGraph G cost s t) w (positiveCost cost) s t ∧
    ∀ p', IsFeasible (zeroCostPrunedGraph G cost s t) w s t p' →
      ∃ p, IsFeasible G w s t p ∧
        weightedTotalPower cost p ≤ weightedTotalPower (positiveCost cost) p' := by
  classical
  have hpos : ∀ v, 0 < positiveCost cost v := fun v => by
    dsimp only [positiveCost]
    split_ifs with h0
    · norm_num
    · exact lt_of_le_of_ne (hcost v) (Ne.symm h0)
  have hnadj' : ¬ (zeroCostPrunedGraph G cost s t).Adj s t := fun h => hnadj h.1
  have hlift : ∀ p', IsFeasible (zeroCostPrunedGraph G cost s t) w s t p' →
      ∃ p, IsFeasible G w s t p ∧
        weightedTotalPower cost p ≤ weightedTotalPower (positiveCost cost) p' := by
    intro p' hp'
    let p : α → ℝ := fun v =>
      if v ≠ s ∧ v ≠ t ∧ cost v = 0 then maxEdgeWeight G w else p' v
    have hp_pa : IsPowerAssignment s t p := by
      rw [isPowerAssignment_iff]
      refine ⟨fun v => ?_, by simp [p, hp'.power.at_s], by simp [p, hp'.power.at_t]⟩
      dsimp only [p]
      split_ifs
      · exact maxEdgeWeight_nonneg G w
      · exact hp'.power.nonneg v
    have hp_feas : IsFeasible G w s t p := by
      refine isFeasible_iff.mpr ⟨hp_pa, fun ⟨walk⟩ => hp'.not_reachable ⟨walk.map
        ⟨id, fun {a b} h => ?_⟩⟩⟩
      rw [residualGraph_adj] at h ⊢
      have hpu_nz : a = s ∨ a = t ∨ cost a ≠ 0 := by
        by_contra hnot
        push Not at hnot
        have hp_eq : p a = maxEdgeWeight G w := by simp [p, hnot]
        have hW := le_maxEdgeWeight (w := w) h.1
        linarith [hp_pa.nonneg b]
      have hpv_nz : b = s ∨ b = t ∨ cost b ≠ 0 := by
        by_contra hnot
        push Not at hnot
        have hp_eq : p b = maxEdgeWeight G w := by simp [p, hnot]
        have hW := le_maxEdgeWeight (w := w) h.1
        linarith [hp_pa.nonneg a]
      have hpu_eq : p a = p' a := by
        dsimp only [p]
        split_ifs with hc
        · exfalso; rcases hpu_nz with rfl | rfl | hne
          · exact hc.1 rfl
          · exact hc.2.1 rfl
          · exact hne hc.2.2
        · rfl
      have hpv_eq : p b = p' b := by
        dsimp only [p]
        split_ifs with hc
        · exfalso; rcases hpv_nz with rfl | rfl | hne
          · exact hc.1 rfl
          · exact hc.2.1 rfl
          · exact hne hc.2.2
        · rfl
      refine ⟨⟨h.1, hpu_nz, hpv_nz⟩, ?_⟩
      dsimp only [id]
      linarith [h.2]
    have hle : weightedTotalPower cost p ≤ weightedTotalPower (positiveCost cost) p' := by
      rw [weightedTotalPower_eq_sum, weightedTotalPower_eq_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [p, positiveCost]
      by_cases hc : cost v = 0
      · simp only [hc, zero_mul, ↓reduceIte, one_mul]
        exact hp'.power.nonneg v
      · simp [hc]
    exact ⟨p, hp_feas, hle⟩
  refine ⟨hpos, hnadj', ?_, hlift⟩
  obtain ⟨p1, hp1, hp1_eq⟩ := exists_isVertexCostOptimal (G := G) (w := w) hcost hst hnadj
  obtain ⟨p2, hp2, hp2_eq⟩ :=
    exists_isVertexCostOptimal (G := zeroCostPrunedGraph G cost s t) (w := w)
      (fun v => (hpos v).le) hst hnadj'
  apply le_antisymm
  · obtain ⟨p, hp_feas, hp_le⟩ := hlift p2 hp2.1
    rw [← hp1_eq, ← hp2_eq]
    exact (hp1.2 p hp_feas).trans hp_le
  · let q : α → ℝ := fun v => if cost v = 0 then 0 else p1 v
    have hq_pa : IsPowerAssignment s t q := by
      rw [isPowerAssignment_iff]
      refine ⟨fun v => ?_, by simp [q, hp1.1.power.at_s], by simp [q, hp1.1.power.at_t]⟩
      dsimp only [q]
      split_ifs
      · exact le_rfl
      · exact hp1.1.power.nonneg v
    have hq_feas : IsFeasible (zeroCostPrunedGraph G cost s t) w s t q := by
      refine isFeasible_iff.mpr ⟨hq_pa, fun ⟨walk⟩ => hp1.1.not_reachable ⟨walk.map
        ⟨id, fun {a b} h => ?_⟩⟩⟩
      rw [residualGraph_adj] at h ⊢
      have h1 : q a = p1 a := by
        rcases h.1.2.1 with rfl | rfl | hne
        · simp [q, hp1.1.power.at_s]
        · simp [q, hp1.1.power.at_t]
        · simp [q, hne]
      have h2 : q b = p1 b := by
        rcases h.1.2.2 with rfl | rfl | hne
        · simp [q, hp1.1.power.at_s]
        · simp [q, hp1.1.power.at_t]
        · simp [q, hne]
      exact ⟨h.1.1, by dsimp only [id]; linarith [h.2]⟩
    have hq_cost : weightedTotalPower (positiveCost cost) q = weightedTotalPower cost p1 := by
      rw [weightedTotalPower_eq_sum, weightedTotalPower_eq_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [q, positiveCost]
      by_cases hc : cost v = 0 <;> simp [hc]
    rw [← hp1_eq, ← hp2_eq, ← hq_cost]
    exact hp2.2 q hq_feas

end VertexCostDefs

section VertexCostBottleneck

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform power-cost assignment (Section 6.3, line 609): assigns power `q₀ / cost v` to every
internal vertex `v` (so each internal vertex has equal power-cost `cost v * p v = q₀`), and `0` to
`s` and `t`. -/
noncomputable def costUniformPower (s t : α) (cost : α → ℝ) (q₀ : ℝ) : α → ℝ :=
  fun v => if v = s ∨ v = t then 0 else q₀ / cost v

/-- Feasibility of a uniform power-cost `q₀ ≥ 0` for the vertex-cost bottleneck problem. -/
def IsVertexCostBottleneckFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ)
    (s t : α) (q₀ : ℝ) : Prop :=
  0 ≤ q₀ ∧ ¬ (residualGraph G w (costUniformPower s t cost q₀)).Reachable s t

omit [Fintype α] in
/-- Characterization of `IsVertexCostBottleneckFeasible`. -/
theorem isVertexCostBottleneckFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {cost : α → ℝ}
    {s t : α} {q₀ : ℝ} :
    IsVertexCostBottleneckFeasible G w cost s t q₀ ↔
      0 ≤ q₀ ∧ ¬ (residualGraph G w (costUniformPower s t cost q₀)).Reachable s t :=
  Iff.rfl

/-- Minimum uniform power-cost `q*` separating `s` from `t` (Section 6.3, line 610). -/
noncomputable def vertexCostBottleneckOpt (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ)
    (s t : α) : ℝ :=
  sInf {q₀ : ℝ | IsVertexCostBottleneckFeasible G w cost s t q₀}

/-- Power-cost threshold required to remove edge `{u, v}` under uniform power-cost `q₀`. -/
noncomputable def costEdgeThreshold (s t : α) (cost : α → ℝ) (w : Sym2 α → ℝ) (u v : α) : ℝ :=
  if u = s ∨ u = t then
    if v = s ∨ v = t then 0 else max 0 (w s(u, v)) * cost v
  else
    if v = s ∨ v = t then max 0 (w s(u, v)) * cost u
    else max 0 (w s(u, v)) * cost u * cost v / (cost u + cost v)

/-- Finite candidate set of size at most `|E| + 1` attaining `vertexCostBottleneckOpt`
(enabling `O((n + m) log m)` binary search as in Theorem 1). -/
noncomputable def vertexCostBottleneckCandidates (G : SimpleGraph α) (w : Sym2 α → ℝ)
    (cost : α → ℝ) (s t : α) : Finset ℝ := by
  classical
  exact insert 0
    (((Finset.univ : Finset (α × α)).filter fun e => G.Adj e.1 e.2).image
      fun e => costEdgeThreshold s t cost w e.1 e.2)

/-- Exact attainment of `vertexCostBottleneckOpt` inside `vertexCostBottleneckCandidates`
(Section 6.3, line 610). -/
theorem exists_vertexCostBottleneckOpt {G : SimpleGraph α} {w : Sym2 α → ℝ} {cost : α → ℝ}
    {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t)
    (hcost : ∀ v ∈ internalVerts s t, 0 < cost v) :
    ∃ qStar ∈ vertexCostBottleneckCandidates G w cost s t,
      IsVertexCostBottleneckFeasible G w cost s t qStar ∧
      (∀ q₀, IsVertexCostBottleneckFeasible G w cost s t q₀ → qStar ≤ q₀) ∧
      qStar = vertexCostBottleneckOpt G w cost s t := by
  classical
  have hthresh_iff (q₀ : ℝ) (hq₀ : 0 ≤ q₀) (u v : α) (huv : G.Adj u v) :
      costUniformPower s t cost q₀ u + costUniformPower s t cost q₀ v < w s(u, v) ↔
        q₀ < costEdgeThreshold s t cost w u v := by
    have hnot_both : ¬ ((u = s ∨ u = t) ∧ (v = s ∨ v = t)) := by
      rintro ⟨hu, hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hnadj huv
      · exact hnadj huv.symm
      · exact G.loopless.irrefl _ huv
    dsimp only [costUniformPower, costEdgeThreshold]
    by_cases hu : u = s ∨ u = t <;> by_cases hv : v = s ∨ v = t
    · exact (hnot_both ⟨hu, hv⟩).elim
    · have hcv : 0 < cost v := hcost v (mem_internalVerts.mpr (not_or.mp hv))
      simp only [hu, hv, ↓reduceIte, zero_add]
      constructor
      · intro hlt
        have hw_pos : 0 ≤ w s(u, v) := by
          have : 0 ≤ q₀ / cost v := div_nonneg hq₀ hcv.le
          linarith
        rw [max_eq_right hw_pos]
        exact (div_lt_iff₀ hcv).mp hlt
      · intro hlt
        rcases le_total 0 (w s(u, v)) with hw_nn | hw_np
        · rw [max_eq_right hw_nn] at hlt
          exact (div_lt_iff₀ hcv).mpr hlt
        · rw [max_eq_left hw_np, zero_mul] at hlt
          linarith
    · have hcu : 0 < cost u := hcost u (mem_internalVerts.mpr (not_or.mp hu))
      simp only [hu, hv, ↓reduceIte, add_zero]
      constructor
      · intro hlt
        have hw_pos : 0 ≤ w s(u, v) := by
          have : 0 ≤ q₀ / cost u := div_nonneg hq₀ hcu.le
          linarith
        rw [max_eq_right hw_pos]
        exact (div_lt_iff₀ hcu).mp hlt
      · intro hlt
        rcases le_total 0 (w s(u, v)) with hw_nn | hw_np
        · rw [max_eq_right hw_nn] at hlt
          exact (div_lt_iff₀ hcu).mpr hlt
        · rw [max_eq_left hw_np, zero_mul] at hlt
          linarith
    · have hcu : 0 < cost u := hcost u (mem_internalVerts.mpr (not_or.mp hu))
      have hcv : 0 < cost v := hcost v (mem_internalVerts.mpr (not_or.mp hv))
      have hsum_pos : 0 < cost u + cost v := add_pos hcu hcv
      simp only [hu, hv, ↓reduceIte]
      have hlhs : q₀ / cost u + q₀ / cost v = q₀ * (cost u + cost v) / (cost u * cost v) := by
        field_simp [hcu.ne', hcv.ne']
        ring
      rw [hlhs]
      constructor
      · intro hlt
        have hw_nn : 0 ≤ w s(u, v) := by
          have : 0 ≤ q₀ * (cost u + cost v) / (cost u * cost v) := by positivity
          linarith
        rw [max_eq_right hw_nn, lt_div_iff₀ hsum_pos]
        have := (div_lt_iff₀ (mul_pos hcu hcv)).mp hlt
        linarith
      · intro hlt
        rcases le_total 0 (w s(u, v)) with hw_nn | hw_np
        · rw [max_eq_right hw_nn, lt_div_iff₀ hsum_pos] at hlt
          rw [div_lt_iff₀ (mul_pos hcu hcv)]
          linarith
        · rw [max_eq_left hw_np, zero_mul, zero_mul, zero_div] at hlt
          linarith
  let C := vertexCostBottleneckCandidates G w cost s t
  have hC_nn : ∀ c ∈ C, 0 ≤ c := by
    intro c hc
    simp only [C, vertexCostBottleneckCandidates, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with rfl | ⟨⟨u, v⟩, huv, rfl⟩
    · exact le_rfl
    · dsimp only [costEdgeThreshold]
      by_cases hu : u = s ∨ u = t <;> by_cases hv : v = s ∨ v = t
      · simp [hu, hv]
      · simp only [hu, hv, ↓reduceIte]
        exact mul_nonneg (le_max_left _ _) (hcost v (mem_internalVerts.mpr (not_or.mp hv))).le
      · simp only [hu, hv, ↓reduceIte]
        exact mul_nonneg (le_max_left _ _) (hcost u (mem_internalVerts.mpr (not_or.mp hu))).le
      · simp only [hu, hv, ↓reduceIte]
        have hcu := hcost u (mem_internalVerts.mpr (not_or.mp hu))
        have hcv := hcost v (mem_internalVerts.mpr (not_or.mp hv))
        positivity
  have hC_ne : C.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let qMax := C.max' hC_ne
  have hqMax_feas : IsVertexCostBottleneckFeasible G w cost s t qMax := by
    refine ⟨hC_nn qMax (Finset.max'_mem C hC_ne), fun ⟨walk⟩ => ?_⟩
    cases walk with
    | nil => exact hst rfl
    | @cons _ b _ hab _ =>
      rw [residualGraph_adj] at hab
      have hlt := (hthresh_iff qMax (hC_nn qMax (Finset.max'_mem C hC_ne)) s b hab.1).mp hab.2
      have hmem : costEdgeThreshold s t cost w s b ∈ C :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(s, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1⟩, rfl⟩)
      have hle := Finset.le_max' C _ hmem
      linarith
  let F := C.filter fun q₀ => IsVertexCostBottleneckFeasible G w cost s t q₀
  have hF_ne : F.Nonempty :=
    ⟨qMax, Finset.mem_filter.mpr ⟨Finset.max'_mem C hC_ne, hqMax_feas⟩⟩
  let qStar := F.min' hF_ne
  have hqStar_mem : qStar ∈ C := (Finset.mem_filter.mp (Finset.min'_mem F hF_ne)).1
  have hqStar_feas : IsVertexCostBottleneckFeasible G w cost s t qStar :=
    (Finset.mem_filter.mp (Finset.min'_mem F hF_ne)).2
  have hqStar_min : ∀ q₀, IsVertexCostBottleneckFeasible G w cost s t q₀ → qStar ≤ q₀ := by
    intro q₀ hq₀
    let C_le := C.filter fun c => c ≤ q₀
    have hCle_ne : C_le.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hq₀.1⟩⟩
    let c₀ := C_le.max' hCle_ne
    have hc₀_C : c₀ ∈ C := (Finset.mem_filter.mp (Finset.max'_mem C_le hCle_ne)).1
    have hc₀_le : c₀ ≤ q₀ := (Finset.mem_filter.mp (Finset.max'_mem C_le hCle_ne)).2
    have hc₀_feas : IsVertexCostBottleneckFeasible G w cost s t c₀ := by
      refine ⟨hC_nn c₀ hc₀_C, fun ⟨walk⟩ => hq₀.2 ⟨walk.map ⟨id, fun h => ?_⟩⟩⟩
      rw [residualGraph_adj] at h ⊢
      refine ⟨h.1, (hthresh_iff q₀ hq₀.1 _ _ h.1).mpr ?_⟩
      have hlt := (hthresh_iff c₀ (hC_nn c₀ hc₀_C) _ _ h.1).mp h.2
      by_contra hge
      push Not at hge
      have hmem : costEdgeThreshold s t cost w _ _ ∈ C_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(_, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩), hge⟩
      have := Finset.le_max' C_le _ hmem
      linarith
    have hqStar_le_c₀ : qStar ≤ c₀ :=
      Finset.min'_le F c₀ (Finset.mem_filter.mpr ⟨hc₀_C, hc₀_feas⟩)
    exact hqStar_le_c₀.trans hc₀_le
  have hqStar_eq : qStar = vertexCostBottleneckOpt G w cost s t := by
    apply le_antisymm
    · exact le_csInf ⟨qStar, hqStar_feas⟩ fun q₀ hq₀ => hqStar_min q₀ hq₀
    · exact csInf_le ⟨qStar, fun q₀ hq₀ => hqStar_min q₀ hq₀⟩ hqStar_feas
  exact ⟨qStar, hqStar_mem, hqStar_feas, hqStar_min, hqStar_eq⟩

/-- **Power-cost `n`-approximation** (Section 6.3, lines 609–610): for strictly positive internal
vertex costs, `q* ≤ vertexCostOpt G w cost s t ≤ n * q*`. -/
theorem vertexCost_n_approx {G : SimpleGraph α} {w : Sym2 α → ℝ} {cost : α → ℝ}
    {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t)
    (hcost : ∀ v ∈ internalVerts s t, 0 < cost v) :
    vertexCostBottleneckOpt G w cost s t ≤ vertexCostOpt G w cost s t ∧
      vertexCostOpt G w cost s t ≤
        (numInternal s t : ℝ) * vertexCostBottleneckOpt G w cost s t := by
  classical
  -- Extend `cost` on `{s, t}`; `weightedTotalPower` on valid power assignments ignores `s, t`.
  let cost' : α → ℝ := fun v => if v = s ∨ v = t then 0 else cost v
  have hcost'_nn : ∀ v, 0 ≤ cost' v := fun v => by
    dsimp [cost']; split_ifs with h
    · exact le_rfl
    · exact (hcost v (mem_internalVerts.mpr (not_or.mp h))).le
  have hwt_eq : ∀ p, IsPowerAssignment s t p →
      weightedTotalPower cost' p = weightedTotalPower cost p := by
    intro p hp
    rw [weightedTotalPower_eq_sum_internal hp, weightedTotalPower_eq_sum_internal hp]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvs, hvt⟩ := mem_internalVerts.mp hv
    simp [cost', hvs, hvt]
  obtain ⟨pOpt, hpOpt', _⟩ :=
    exists_isVertexCostOptimal (G := G) (w := w) hcost'_nn hst hnadj
  have hpOpt : IsVertexCostOptimal G w cost s t pOpt :=
    ⟨hpOpt'.1, fun q hq => by
      rw [← hwt_eq pOpt hpOpt'.1.power, ← hwt_eq q hq.power]; exact hpOpt'.2 q hq⟩
  have hpOpt_eq : weightedTotalPower cost pOpt = vertexCostOpt G w cost s t :=
    hpOpt.eq_vertexCostOpt
  obtain ⟨qStar, _, hqStar_feas, hqStar_min, hqStar_eq⟩ :=
    exists_vertexCostBottleneckOpt (G := G) (w := w) hst hnadj hcost
  rw [← hqStar_eq, ← hpOpt_eq]
  constructor
  · have hne : (Finset.univ : Finset α).Nonempty := ⟨s, Finset.mem_univ s⟩
    obtain ⟨vMax, _, hvMax⟩ := Finset.univ.exists_max_image (fun v => cost' v * pOpt v) hne
    set qMax := cost' vMax * pOpt vMax
    have hqMax_nn : 0 ≤ qMax := mul_nonneg (hcost'_nn vMax) (hpOpt.1.power.nonneg vMax)
    have hle_unif : ∀ v, pOpt v ≤ costUniformPower s t cost qMax v := by
      intro v
      by_cases hv : v = s ∨ v = t
      · rcases hv with rfl | rfl
        · simp [costUniformPower, hpOpt.1.power.at_s]
        · simp [costUniformPower, hpOpt.1.power.at_t]
      · have hcv : 0 < cost v := hcost v (mem_internalVerts.mpr (not_or.mp hv))
        simp only [costUniformPower, hv, ↓reduceIte]
        rw [le_div_iff₀ hcv, mul_comm]
        have h1 : cost' v * pOpt v ≤ qMax := hvMax v (Finset.mem_univ v)
        simpa [cost', hv] using h1
    have hunif_pa : IsPowerAssignment s t (costUniformPower s t cost qMax) := by
      rw [isPowerAssignment_iff]
      refine ⟨fun v => ?_, by simp [costUniformPower], by simp [costUniformPower]⟩
      dsimp only [costUniformPower]
      split_ifs with hv
      · exact le_rfl
      · exact div_nonneg hqMax_nn (hcost v (mem_internalVerts.mpr (not_or.mp hv))).le
    have hqMax_feas : IsVertexCostBottleneckFeasible G w cost s t qMax :=
      ⟨hqMax_nn, (hpOpt.1.mono hunif_pa hle_unif).not_reachable⟩
    have h1 : qStar ≤ qMax := hqStar_min qMax hqMax_feas
    have h2 : qMax ≤ weightedTotalPower cost pOpt := by
      rw [← hwt_eq pOpt hpOpt.1.power, weightedTotalPower_eq_sum]
      exact Finset.single_le_sum (fun v _ => mul_nonneg (hcost'_nn v) (hpOpt.1.power.nonneg v))
        (Finset.mem_univ vMax)
    exact h1.trans h2
  · have hunif_pa : IsPowerAssignment s t (costUniformPower s t cost qStar) := by
      rw [isPowerAssignment_iff]
      refine ⟨fun v => ?_, by simp [costUniformPower], by simp [costUniformPower]⟩
      dsimp only [costUniformPower]
      split_ifs with hv
      · exact le_rfl
      · exact div_nonneg hqStar_feas.1 (hcost v (mem_internalVerts.mpr (not_or.mp hv))).le
    have hunif_feas : IsFeasible G w s t (costUniformPower s t cost qStar) :=
      isFeasible_iff.mpr ⟨hunif_pa, hqStar_feas.2⟩
    have hunif_tot : weightedTotalPower cost (costUniformPower s t cost qStar) =
        (numInternal s t : ℝ) * qStar := by
      rw [weightedTotalPower_eq_sum_internal hunif_pa]
      have hsum : ∑ v ∈ internalVerts s t, cost v * costUniformPower s t cost qStar v =
          ∑ _v ∈ internalVerts s t, qStar := by
        refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨hvs, hvt⟩ := mem_internalVerts.mp hv
        have hcv : 0 < cost v := hcost v hv
        simp only [costUniformPower, hvs, hvt, or_self, ↓reduceIte]
        exact mul_div_cancel₀ qStar hcv.ne'
      rw [hsum, Finset.sum_const, nsmul_eq_mul, numInternal_eq_card]
    calc weightedTotalPower cost pOpt
        ≤ weightedTotalPower cost (costUniformPower s t cost qStar) := hpOpt.2 _ hunif_feas
      _ = (numInternal s t : ℝ) * qStar := hunif_tot

end VertexCostBottleneck

section VertexCostFPTAS

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Cost-discretized graph `G'`** (Section 6.3, line 612): edge between `u(i)` and `v(j)` iff
`{u, v} ∈ E` and `i * αStep / cost u + j * αStep / cost v < w s(u, v)`. -/
def costDiscretizedGraph (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ) (s t : α)
    (αStep : ℝ) (c : ℕ) : SimpleGraph (DiscretizedVert α s t c) where
  Adj
    | .copy u i, .copy v j =>
        G.Adj u.1 v.1 ∧
          (i.1 : ℝ) * αStep / cost u.1 + (j.1 : ℝ) * αStep / cost v.1 < w s(u.1, v.1)
    | .src, .copy u i => G.Adj s u.1 ∧ (i.1 : ℝ) * αStep / cost u.1 < w s(s, u.1)
    | .copy u i, .src => G.Adj s u.1 ∧ (i.1 : ℝ) * αStep / cost u.1 < w s(s, u.1)
    | .snk, .copy u i => G.Adj t u.1 ∧ (i.1 : ℝ) * αStep / cost u.1 < w s(t, u.1)
    | .copy u i, .snk => G.Adj t u.1 ∧ (i.1 : ℝ) * αStep / cost u.1 < w s(t, u.1)
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [add_comm, Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact h
    · exact G.loopless.irrefl _ h.1⟩

omit [Fintype α] [DecidableEq α] in
/-- `src` and `snk` are non-adjacent in `costDiscretizedGraph`. -/
theorem costDiscretizedGraph_not_adj_terminals (G : SimpleGraph α) (w : Sym2 α → ℝ)
    (cost : α → ℝ) (s t : α) (αStep : ℝ) (c : ℕ) :
    ¬ (costDiscretizedGraph G w cost s t αStep c).Adj .src .snk :=
  fun h => h

omit [DecidableEq α] in
/-- Edge-count bound for `costDiscretizedGraph`: `|E'| ≤ |E| * c²` when `s ≠ t` and `1 ≤ c`. -/
theorem ncard_edgeSet_costDiscretizedGraph_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : Sym2 α → ℝ) (cost : α → ℝ) {s t : α} (hst : s ≠ t) (αStep : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (costDiscretizedGraph G w cost s t αStep c).edgeSet.ncard ≤ G.edgeFinset.card * c ^ 2 := by
  classical
  set G' := costDiscretizedGraph G w cost s t αStep c
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let projEdge : Sym2 (DiscretizedVert α s t c) → Sym2 α := Sym2.map DiscretizedVert.proj
  have himg_sub : G'.edgeFinset.image projEdge ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : G'.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
      rw [SimpleGraph.mem_edgeFinset]
      change G.Adj a.proj b.proj
      cases a <;> cases b
      · exact hab.elim
      · exact hab.elim
      · rw [DiscretizedVert.proj_src, DiscretizedVert.proj_copy]; exact hab.1
      · exact hab.elim
      · exact hab.elim
      · rw [DiscretizedVert.proj_snk, DiscretizedVert.proj_copy]; exact hab.1
      · rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_src]; exact hab.1.symm
      · rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_snk]; exact hab.1.symm
      · rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_copy]; exact hab.1
  let liftV (x : α) : Finset (DiscretizedVert α s t c) :=
    if hx : x = s then {.src}
    else if hxt : x = t then {.snk}
    else Finset.univ.image fun i : Fin c => DiscretizedVert.copy ⟨x, hx, hxt⟩ i
  have hlift_card (x : α) : (liftV x).card ≤ c := by
    dsimp only [liftV]
    split_ifs
    · simpa using hc
    · simpa using hc
    · exact Finset.card_image_le.trans (by simp)
  have hmem_lift (v : DiscretizedVert α s t c) : v ∈ liftV v.proj := by
    cases v with
    | src => rw [DiscretizedVert.proj_src]; simp [liftV]
    | snk => rw [DiscretizedVert.proj_snk]; simp [liftV, hst.symm]
    | copy u i =>
      rw [DiscretizedVert.proj_copy]
      simp only [liftV, u.2.1, u.2.2, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
  let EF := G'.edgeFinset
  have hfiber (e : Sym2 α) : (EF.filter fun e' => projEdge e' = e).card ≤ c ^ 2 := by
    induction e using Sym2.ind with
    | _ a b =>
      let S : Finset (Sym2 (DiscretizedVert α s t c)) :=
        ((liftV a) ×ˢ (liftV b)).image fun p => s(p.1, p.2)
      have hsub : (EF.filter fun e' => projEdge e' = s(a, b)) ⊆ S := by
        intro e' he'
        have hpe := (Finset.mem_filter.mp he').2
        induction e' using Sym2.ind with
        | _ u v =>
          change s(u.proj, v.proj) = s(a, b) at hpe
          rw [Sym2.eq_iff] at hpe
          rcases hpe with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ?_, rfl⟩
            exact ⟨hu ▸ hmem_lift u, hv ▸ hmem_lift v⟩
          · refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ?_, Sym2.eq_swap⟩
            exact ⟨hv ▸ hmem_lift v, hu ▸ hmem_lift u⟩
      calc (EF.filter fun e' => projEdge e' = s(a, b)).card
          ≤ S.card := Finset.card_le_card hsub
        _ ≤ ((liftV a) ×ˢ (liftV b)).card := Finset.card_image_le
        _ = (liftV a).card * (liftV b).card := Finset.card_product _ _
        _ ≤ c * c := Nat.mul_le_mul (hlift_card a) (hlift_card b)
        _ = c ^ 2 := (sq c).symm
  calc EF.card
      = ∑ e ∈ EF.image projEdge, (EF.filter fun e' => projEdge e' = e).card := by
        rw [Finset.card_eq_sum_card_image projEdge EF]
    _ ≤ ∑ _e ∈ EF.image projEdge, c ^ 2 := Finset.sum_le_sum fun e _ => hfiber e
    _ = (EF.image projEdge).card * c ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ G.edgeFinset.card * c ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)

/-- Power extraction for vertex-cost MSPEC: assigns `copyCount K v * αStep / cost v` to internal
`v` (so `cost v * p v = copyCount K v * αStep`). -/
noncomputable def costApproxPowerOfCut (s t : α) (cost : α → ℝ) (αStep : ℝ) (c : ℕ)
    (K : Finset (DiscretizedVert α s t c)) : α → ℝ :=
  fun v => if h : v ≠ s ∧ v ≠ t then (copyCount K ⟨v, h⟩ : ℝ) * αStep / cost v else 0

/-- Executable FPTAS solver for MSPEC with strictly positive internal vertex costs
(Section 6.3, lines 606–613, using repaired copy count `c = ⌈n² / ε⌉₊ + n`). -/
noncomputable def mspecVertexCostFPTAS (G : SimpleGraph α) (w : Sym2 α → ℝ) (cost : α → ℝ)
    (s t : α) (ε : ℝ) : α → ℝ := by
  classical
  let qBot := vertexCostBottleneckOpt G w cost s t
  let n := numInternal s t
  exact if qBot ≤ 0 ∨ n = 0 then fun _ => 0
    else
      let αStep := ε * qBot / (n : ℝ)
      let c := fptasCopies n ε
      let G' := costDiscretizedGraph G w cost s t αStep c
      let K := computeMinVertexSep G' .src .snk
      costApproxPowerOfCut s t cost αStep c K

/-- **FPTAS for MSPEC with Multiplicative Vertex Costs** (Section 6.3, lines 606–613):
for every finite MSPEC instance with `s ≠ t`, `¬ G.Adj s t`, strictly positive internal vertex
costs `∀ v ∈ internalVerts s t, 0 < cost v` (reduced from `cost v ≥ 0` by
`vertexCost_zero_reduction`), and `ε > 0`, `mspecVertexCostFPTAS` returns a feasible power
assignment `p` with `weightedTotalPower cost p ≤ (1 + ε) * vertexCostOpt G w cost s t`, on a
discretized graph of `n * c + 2` vertices and at most `m * c²` edges (`O(n^{5.5} m ε^{-2.5})`). -/
theorem theorem_vertexCost_fptas (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ)
    (cost : α → ℝ) (s t : α) (hst : s ≠ t) (hnadj : ¬ G.Adj s t)
    (hcost : ∀ v ∈ internalVerts s t, 0 < cost v) {ε : ℝ} (hε : 0 < ε) :
    let p := mspecVertexCostFPTAS G w cost s t ε
    let n := numInternal s t
    let m := G.edgeFinset.card
    let c := fptasCopies n ε
    IsFeasible G w s t p ∧
    weightedTotalPower cost p ≤ (1 + ε) * vertexCostOpt G w cost s t ∧
    Fintype.card (DiscretizedVert α s t c) = n * c + 2 ∧
    (1 ≤ n →
      (costDiscretizedGraph G w cost s t
        (ε * vertexCostBottleneckOpt G w cost s t / n) c).edgeSet.ncard ≤ m * c ^ 2) := by
  classical
  intro p n m c
  set qBot := vertexCostBottleneckOpt G w cost s t
  have hcardV : Fintype.card (DiscretizedVert α s t c) = n * c + 2 := card_discretizedVert s t c
  have hcardE : 1 ≤ n →
      (costDiscretizedGraph G w cost s t (ε * qBot / n) c).edgeSet.ncard ≤ m * c ^ 2 := by
    intro hn1
    have hc1 : 1 ≤ c := by dsimp [c]; rw [fptasCopies_eq]; omega
    exact ncard_edgeSet_costDiscretizedGraph_le G w cost hst (ε * qBot / n) hc1
  -- Positive-cost optimal solution exists.
  let cost' : α → ℝ := fun v => if v = s ∨ v = t then 0 else cost v
  have hcost'_nn : ∀ v, 0 ≤ cost' v := fun v => by
    dsimp [cost']; split_ifs with h
    · exact le_rfl
    · exact (hcost v (mem_internalVerts.mpr (not_or.mp h))).le
  have hwt_eq : ∀ q, IsPowerAssignment s t q →
      weightedTotalPower cost' q = weightedTotalPower cost q := by
    intro q hq
    rw [weightedTotalPower_eq_sum_internal hq, weightedTotalPower_eq_sum_internal hq]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvs, hvt⟩ := mem_internalVerts.mp hv
    simp [cost', hvs, hvt]
  obtain ⟨pOpt, hpOpt', _⟩ := exists_isVertexCostOptimal (G := G) (w := w) hcost'_nn hst hnadj
  have hpOpt : IsVertexCostOptimal G w cost s t pOpt :=
    ⟨hpOpt'.1, fun q hq => by
      rw [← hwt_eq pOpt hpOpt'.1.power, ← hwt_eq q hq.power]; exact hpOpt'.2 q hq⟩
  have hpOpt_eq : weightedTotalPower cost pOpt = vertexCostOpt G w cost s t :=
    hpOpt.eq_vertexCostOpt
  have hopt_nn : 0 ≤ vertexCostOpt G w cost s t := by
    rw [← hpOpt_eq, weightedTotalPower_eq_sum_internal hpOpt.1.power]
    exact Finset.sum_nonneg fun v hv =>
      mul_nonneg (hcost v hv).le (hpOpt.1.power.nonneg v)
  obtain ⟨qBot_le_opt, hopt_le_nqBot⟩ := vertexCost_n_approx (G := G) (w := w) hst hnadj hcost
  have hmain : IsFeasible G w s t p ∧
      weightedTotalPower cost p ≤ (1 + ε) * vertexCostOpt G w cost s t := by
    by_cases hbase : qBot ≤ 0 ∨ n = 0
    · have hp_zero : p = fun _ => 0 := by simp [p, mspecVertexCostFPTAS, qBot, n, hbase]
      rw [hp_zero]
      obtain ⟨qStar, _, hqStar_feas, hqStar_min, hqStar_eq⟩ :=
        exists_vertexCostBottleneckOpt (G := G) (w := w) hst hnadj hcost
      have hqStar_zero : qStar = 0 := by
        rcases hbase with hle0 | hn0
        · exact le_antisymm (hqStar_eq ▸ hle0) hqStar_feas.1
        · have h0_feas : IsVertexCostBottleneckFeasible G w cost s t 0 := by
            refine ⟨le_rfl, fun hreach => hqStar_feas.2 ?_⟩
            have heq : costUniformPower s t cost 0 = costUniformPower s t cost qStar := by
              funext v
              by_cases hv : v = s ∨ v = t
              · simp [costUniformPower, hv]
              · exfalso
                have hmem : v ∈ internalVerts s t := mem_internalVerts.mpr (not_or.mp hv)
                have hpos : 0 < n := by
                  dsimp [n]; rw [numInternal_eq_card]; exact Finset.card_pos.mpr ⟨v, hmem⟩
                omega
            rwa [← heq]
          exact le_antisymm (hqStar_min 0 h0_feas) hqStar_feas.1
      have hunif0 : costUniformPower s t cost 0 = fun _ => 0 := by
        funext v; unfold costUniformPower; split_ifs <;> simp
      have hfeas0 : IsFeasible G w s t (fun _ => 0) :=
        isFeasible_iff.mpr ⟨isPowerAssignment_iff.mpr ⟨fun _ => le_rfl, rfl, rfl⟩,
          by rw [← hunif0, ← hqStar_zero]; exact hqStar_feas.2⟩
      refine ⟨hfeas0, ?_⟩
      have htp0 : weightedTotalPower cost (fun _ : α => (0 : ℝ)) = 0 := by
        rw [weightedTotalPower_eq_sum]; simp
      rw [htp0]
      exact mul_nonneg (by linarith) hopt_nn
    · push Not at hbase
      obtain ⟨hqBot_pos, hn_ne⟩ := hbase
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      set αStep := ε * qBot / (n : ℝ)
      have hα_pos : 0 < αStep := by positivity
      set G' := costDiscretizedGraph G w cost s t αStep c
      set K := computeMinVertexSep G' .src .snk
      have hp_eq : p = costApproxPowerOfCut s t cost αStep c K := by
        simp [p, mspecVertexCostFPTAS, qBot, n, not_le.mpr hqBot_pos, hn_ne, αStep, c, G', K]
      rw [hp_eq]
      have hK : G'.IsVertexSeparator .src .snk K ∧
          ∀ K', G'.IsVertexSeparator .src .snk K' → K.card ≤ K'.card :=
        computeMinVertexSep_spec G' (fun h => by cases h)
          (costDiscretizedGraph_not_adj_terminals G w cost s t αStep c)
      -- Step 1: Nested neighborhoods and prefix structure of `K`.
      have hnbr : ∀ (v : {x : α // x ≠ s ∧ x ≠ t}) {i₁ i₂ : Fin c}, i₁.1 < i₂.1 →
          G'.neighborSet (.copy v i₂) ⊆ G'.neighborSet (.copy v i₁) := by
        intro v i₁ i₂ hlt x hx
        have hcv : 0 < cost v.1 := hcost v.1 (mem_internalVerts.mpr v.2)
        have hle : (i₁.1 : ℝ) * αStep / cost v.1 ≤ (i₂.1 : ℝ) * αStep / cost v.1 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hα_pos.le) hcv.le
        cases x with
        | src => exact ⟨hx.1, lt_of_le_of_lt hle hx.2⟩
        | snk => exact ⟨hx.1, lt_of_le_of_lt hle hx.2⟩
        | copy u j => exact ⟨hx.1, by linarith [hx.2]⟩
      have hnested : ∀ (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin c),
          DiscretizedVert.copy v i ∈ K ↔ i.1 < copyCount K v := by
        intro v i
        let S : Finset (Fin c) := Finset.univ.filter fun j : Fin c => DiscretizedVert.copy v j ∈ K
        have hdown : ∀ j₁ j₂ : Fin c, j₁.1 < j₂.1 → j₂ ∈ S → j₁ ∈ S := fun j₁ j₂ hlt hj₂ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_of_neighborSet_subset_of_isMinVertexSeparator hK.1 hK.2
              (hnbr v hlt) (Finset.mem_filter.mp hj₂).2⟩
        have hS_eq : S = Finset.univ.filter fun j : Fin c => j.1 < S.card := by
          have hsub : S ⊆ Finset.univ.filter fun j : Fin c => j.1 < S.card := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hle_sub : (Finset.univ.filter fun k : Fin c => k.1 ≤ j.1) ⊆ S := by
              intro k hk
              rcases eq_or_lt_of_le (Finset.mem_filter.mp hk).2 with heq | hlt
              · exact Fin.ext heq ▸ hj
              · exact hdown k j hlt hj
            have hcard_le := Finset.card_le_card hle_sub
            have hcard_init : (Finset.univ.filter fun k : Fin c => k.1 ≤ j.1).card = j.1 + 1 := by
              have hbij : Finset.univ.filter (fun k : Fin c => k.1 ≤ j.1) =
                  (Finset.univ : Finset (Fin (j.1 + 1))).map
                    ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                exact ⟨fun hk => ⟨⟨k.1, by omega⟩, rfl⟩,
                  fun ⟨r, hr⟩ => by have : r.1 = k.1 := congrArg Fin.val hr; omega⟩
              rw [hbij, Finset.card_map, Finset.card_fin]
            omega
          have hcard_eq : S.card = (Finset.univ.filter fun j : Fin c => j.1 < S.card).card := by
            have hSc : S.card ≤ c := by simpa using Finset.card_le_univ S
            have hbij : Finset.univ.filter (fun j : Fin c => j.1 < S.card) =
                (Finset.univ : Finset (Fin S.card)).map
                  ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hSc⟩,
                    fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩,
                fun ⟨r, hr⟩ => (congrArg Fin.val hr : r.1 = k.1) ▸ r.2⟩
            rw [hbij, Finset.card_map, Finset.card_fin]
          exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        have hmem : i ∈ S ↔ i.1 < S.card := by
          conv_lhs => rw [hS_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [copyCount_eq]
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
      -- Step 2: VC upper bound `K.card ≤ ∑ ⌈cost v * pOpt v / αStep⌉₊ < c`.
      let kv (v : {x : α // x ≠ s ∧ x ≠ t}) : ℕ := Nat.ceil (cost v.1 * pOpt v.1 / αStep)
      have hceil_le_c : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, kv v ≤ c := by
        intro v
        have hqv_le : cost v.1 * pOpt v.1 ≤ (n : ℝ) * qBot := by
          have h1 : cost v.1 * pOpt v.1 ≤ weightedTotalPower cost pOpt := by
            rw [weightedTotalPower_eq_sum_internal hpOpt.1.power]
            exact Finset.single_le_sum (fun u hu => mul_nonneg (hcost u hu).le
              (hpOpt.1.power.nonneg u)) (mem_internalVerts.mpr v.2)
          change vertexCostOpt G w cost s t ≤ (n : ℝ) * qBot at hopt_le_nqBot
          linarith
        have hdiv_le : cost v.1 * pOpt v.1 / αStep ≤ (n : ℝ) ^ 2 / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hqBot_pos) hε]
          have hmul := mul_le_mul_of_nonneg_right hqv_le (mul_pos hnR_pos hε).le
          linarith [show (n : ℝ) * qBot * ((n : ℝ) * ε) = (n : ℝ) ^ 2 * (ε * qBot) by ring,
            show cost v.1 * pOpt v.1 * ((n : ℝ) * ε) = cost v.1 * pOpt v.1 * (n : ℝ) * ε by ring]
        have hle := Nat.ceil_mono hdiv_le
        dsimp only [kv, c]
        rw [fptasCopies_eq]
        omega
      let Kopt : Finset (DiscretizedVert α s t c) :=
        Finset.univ.filter fun z =>
          match z with
          | .src => False
          | .snk => False
          | .copy v i => i.1 < kv v
      have hKopt_sep : G'.IsVertexSeparator .src .snk Kopt := by
        rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
        refine ⟨by simp [Kopt], by simp [Kopt], fun walk => ?_⟩
        by_contra hnone; push Not at hnone
        have hnot_copy (v : {x : α // x ≠ s ∧ x ≠ t}) (j : Fin c)
            (hj : DiscretizedVert.copy v j ∉ Kopt) : pOpt v.1 ≤ (j.1 : ℝ) * αStep / cost v.1 := by
          have hj_ge : kv v ≤ j.1 := by
            by_contra hlt; push Not at hlt
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ (DiscretizedVert.copy v j), hlt⟩)
          have hcv : 0 < cost v.1 := hcost v.1 (mem_internalVerts.mpr v.2)
          have h1 : cost v.1 * pOpt v.1 / αStep ≤ (j.1 : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hj_ge)
          have h2 : cost v.1 * pOpt v.1 ≤ (j.1 : ℝ) * αStep := (div_le_iff₀ hα_pos).mp h1
          rw [le_div_iff₀ hcv, mul_comm]
          exact h2
        have hproj_adj : ∀ {a b : DiscretizedVert α s t c},
            G'.Adj a b → a ∉ Kopt → b ∉ Kopt → (residualGraph G w pOpt).Adj a.proj b.proj := by
          intro a b hab ha hb
          rw [residualGraph_adj]
          cases a <;> cases b
          · exact hab.elim
          · exact hab.elim
          · rename_i v j
            have := hnot_copy v j hb
            rw [DiscretizedVert.proj_src, DiscretizedVert.proj_copy]
            exact ⟨hab.1, by rw [hpOpt.1.power.at_s, zero_add]; linarith [hab.2]⟩
          · exact hab.elim
          · exact hab.elim
          · rename_i v j
            have := hnot_copy v j hb
            rw [DiscretizedVert.proj_snk, DiscretizedVert.proj_copy]
            exact ⟨hab.1, by rw [hpOpt.1.power.at_t, zero_add]; linarith [hab.2]⟩
          · rename_i u i
            have := hnot_copy u i ha
            rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_src]
            exact ⟨hab.1.symm,
              by rw [hpOpt.1.power.at_s, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
          · rename_i u i
            have := hnot_copy u i ha
            rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_snk]
            exact ⟨hab.1.symm,
              by rw [hpOpt.1.power.at_t, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
          · rename_i u i v j
            have := hnot_copy u i ha
            have := hnot_copy v j hb
            rw [DiscretizedVert.proj_copy, DiscretizedVert.proj_copy]
            exact ⟨hab.1, by linarith [hab.2]⟩
        suffices ∀ {a b : DiscretizedVert α s t c} (w' : G'.Walk a b),
            (∀ x ∈ w'.support, x ∉ Kopt) → (residualGraph G w pOpt).Reachable a.proj b.proj by
          have hr := this walk hnone
          rw [DiscretizedVert.proj_src, DiscretizedVert.proj_snk] at hr
          exact hpOpt.1.not_reachable hr
        intro a b w'
        induction w' with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          intro hsupp
          exact (hproj_adj hxy (hsupp x List.mem_cons_self)
            (hsupp y (List.mem_cons_of_mem x rest.start_mem_support))).reachable.trans
            (ih fun u hu => hsupp u (List.mem_cons_of_mem x hu))
      have hKopt_card : Kopt.card =
          ∑ v ∈ internalVerts s t, Nat.ceil (cost v * pOpt v / αStep) := by
        have hbi : Kopt = Finset.univ.biUnion fun v : {x : α // x ≠ s ∧ x ≠ t} =>
            (Finset.univ.filter fun i : Fin c => i.1 < kv v).image (DiscretizedVert.copy v) := by
          ext z
          simp only [Kopt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          cases z with
          | src => simp
          | snk => simp
          | copy v i =>
            exact ⟨fun h => ⟨v, i, h, rfl⟩, fun ⟨v', i', h', heq⟩ => by cases heq; exact h'⟩
        rw [hbi, Finset.card_biUnion]
        · have hsum1 : ∑ v : {x : α // x ≠ s ∧ x ≠ t},
              ((Finset.univ.filter fun i : Fin c => i.1 < kv v).image
                (DiscretizedVert.copy v)).card =
              ∑ v : {x : α // x ≠ s ∧ x ≠ t}, kv v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
            have hkv_le := hceil_le_c v
            have hbij : Finset.univ.filter (fun i : Fin c => i.1 < kv v) =
                (Finset.univ : Finset (Fin (kv v))).map
                  ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hkv_le⟩,
                    fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩,
                fun ⟨r, hr⟩ => (congrArg Fin.val hr : r.1 = i.1) ▸ r.2⟩
            rw [hbij, Finset.card_map, Finset.card_fin]
          rw [hsum1]
          refine Finset.sum_nbij (fun v => v.1) (fun v _ => mem_internalVerts.mpr v.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, mem_internalVerts.mp hx⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
          cases heq; exact hne rfl
      have hK_le : K.card ≤ ∑ v ∈ internalVerts s t, Nat.ceil (cost v * pOpt v / αStep) :=
        hKopt_card ▸ hK.2 Kopt hKopt_sep
      have hsum_lt_c : ∑ v ∈ internalVerts s t, Nat.ceil (cost v * pOpt v / αStep) < c := by
        suffices hR :
            ((∑ v ∈ internalVerts s t, Nat.ceil (cost v * pOpt v / αStep) : ℕ) : ℝ) < (c : ℝ) by
          exact_mod_cast hR
        rw [Nat.cast_sum]
        have hne_int : (internalVerts s t).Nonempty := by
          rw [← Finset.card_pos, ← numInternal_eq_card]; exact hn_pos
        have hstrict : ∑ v ∈ internalVerts s t, (Nat.ceil (cost v * pOpt v / αStep) : ℝ) <
            ∑ v ∈ internalVerts s t, (cost v * pOpt v / αStep + 1) := by
          refine Finset.sum_lt_sum_of_nonempty hne_int fun v hv => ?_
          exact Nat.ceil_lt_add_one
            (div_nonneg (mul_nonneg (hcost v hv).le (hpOpt.1.power.nonneg v)) hα_pos.le)
        have hsum_eval : ∑ v ∈ internalVerts s t, (cost v * pOpt v / αStep + 1) =
            vertexCostOpt G w cost s t / αStep + (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div,
            ← weightedTotalPower_eq_sum_internal hpOpt.1.power, hpOpt_eq,
            Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
        have hopt_div : vertexCostOpt G w cost s t / αStep ≤ (n : ℝ) ^ 2 / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hqBot_pos) hε]
          change vertexCostOpt G w cost s t ≤ (n : ℝ) * qBot at hopt_le_nqBot
          have hmul := mul_le_mul_of_nonneg_right hopt_le_nqBot (mul_pos hnR_pos hε).le
          linarith [show (n : ℝ) * qBot * ((n : ℝ) * ε) = (n : ℝ) ^ 2 * (ε * qBot) by ring,
            show vertexCostOpt G w cost s t * ((n : ℝ) * ε) =
              vertexCostOpt G w cost s t * (n : ℝ) * ε by ring]
        have hcR : (n : ℝ) ^ 2 / ε + (n : ℝ) ≤ (c : ℝ) := by
          dsimp only [c]; rw [fptasCopies_eq]; push_cast
          linarith [Nat.le_ceil ((n : ℝ) ^ 2 / ε)]
        linarith
      have hcopy_lt : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v < c := fun v =>
        lt_of_le_of_lt ((copyCount_le_card K v).trans hK_le) hsum_lt_c
      -- Step 3: Feasibility and weighted cost `αStep * K.card ≤ (1 + ε) * OPT_c`.
      set q := costApproxPowerOfCut s t cost αStep c K
      have hq_pa : IsPowerAssignment s t q := by
        rw [isPowerAssignment_iff]
        refine ⟨fun v => ?_, by simp [q, costApproxPowerOfCut], by simp [q, costApproxPowerOfCut]⟩
        dsimp only [q, costApproxPowerOfCut]
        split_ifs with hv
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα_pos.le)
            (hcost v (mem_internalVerts.mpr hv)).le
        · exact le_rfl
      have hq_feas : IsFeasible G w s t q := by
        refine isFeasible_iff.mpr ⟨hq_pa, fun ⟨walk⟩ => ?_⟩
        let lift (x : α) : DiscretizedVert α s t c :=
          if hxs : x = s then .src
          else if hxt : x = t then .snk
          else .copy ⟨x, hxs, hxt⟩ ⟨copyCount K ⟨x, hxs, hxt⟩, hcopy_lt ⟨x, hxs, hxt⟩⟩
        have hlift_not (x : α) : lift x ∉ K := by
          dsimp only [lift]
          split_ifs with hxs hxt
          · exact hK.1.1
          · exact hK.1.2.1
          · intro hmem
            exact Nat.lt_irrefl _ ((hnested ⟨x, hxs, hxt⟩ _).mp hmem)
        have hlift_adj : ∀ {u v : α}, (residualGraph G w q).Adj u v → G'.Adj (lift u) (lift v) := by
          intro u v huv
          rw [residualGraph_adj] at huv
          dsimp only [lift]
          by_cases hus : u = s <;> by_cases hut : u = t <;>
            by_cases hvs : v = s <;> by_cases hvt : v = t
          · exact (hst (hus.symm.trans hut)).elim
          · exact (hst (hus.symm.trans hut)).elim
          · exact (hst (hus.symm.trans hut)).elim
          · exact (hst (hus.symm.trans hut)).elim
          · exact (hst (hvs.symm.trans hvt)).elim
          · subst hus; subst hvs; exact (G.loopless.irrefl _ huv.1).elim
          · subst hus; subst hvt; exact (hnadj huv.1).elim
          · subst hus
            simp only [↓reduceDIte, hvs, hvt]
            have hqv : q v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep / cost v := by
              simp [q, costApproxPowerOfCut, hvs, hvt]
            exact ⟨huv.1, by rw [hq_pa.at_s, zero_add, hqv] at huv; exact huv.2⟩
          · exact (hst (hvs.symm.trans hvt)).elim
          · subst hut; subst hvs; exact (hnadj huv.1.symm).elim
          · subst hut; subst hvt; exact (G.loopless.irrefl _ huv.1).elim
          · subst hut
            simp only [hst.symm, ↓reduceDIte, hvs, hvt]
            have hqv : q v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep / cost v := by
              simp [q, costApproxPowerOfCut, hvs, hvt]
            exact ⟨huv.1, by rw [hq_pa.at_t, zero_add, hqv] at huv; exact huv.2⟩
          · exact (hst (hvs.symm.trans hvt)).elim
          · subst hvs
            simp only [hus, hut, ↓reduceDIte]
            have hqu : q u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep / cost u := by
              simp [q, costApproxPowerOfCut, hus, hut]
            exact ⟨huv.1.symm, by rw [hq_pa.at_s, add_zero, hqu, Sym2.eq_swap] at huv; exact huv.2⟩
          · subst hvt
            simp only [hus, hut, hst.symm, ↓reduceDIte]
            have hqu : q u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep / cost u := by
              simp [q, costApproxPowerOfCut, hus, hut]
            exact ⟨huv.1.symm, by rw [hq_pa.at_t, add_zero, hqu, Sym2.eq_swap] at huv; exact huv.2⟩
          · simp only [hus, hut, hvs, hvt, ↓reduceDIte]
            have hqu : q u = (copyCount K ⟨u, hus, hut⟩ : ℝ) * αStep / cost u := by
              simp [q, costApproxPowerOfCut, hus, hut]
            have hqv : q v = (copyCount K ⟨v, hvs, hvt⟩ : ℝ) * αStep / cost v := by
              simp [q, costApproxPowerOfCut, hvs, hvt]
            exact ⟨huv.1, by rw [hqu, hqv] at huv; exact huv.2⟩
        let f : residualGraph G w q →g G' := ⟨lift, fun h => hlift_adj h⟩
        have hfs : f s = .src := by simp [f, lift]
        have hft : f t = .snk := by simp [f, lift, hst.symm]
        let w' := (walk.map f).copy hfs hft
        obtain ⟨z, hz_supp, hzK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK.1).2.2 w'
        have hz_map : z ∈ (walk.map f).support := by simpa [w'] using hz_supp
        rw [SimpleGraph.Walk.support_map] at hz_map
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz_map
        exact hlift_not u hzK
      have hq_wt : weightedTotalPower cost q = αStep * (K.card : ℝ) := by
        rw [weightedTotalPower_eq_sum_internal hq_pa]
        have hsum_eq : ∑ v ∈ internalVerts s t, cost v * q v =
            ∑ v ∈ internalVerts s t, approxPowerOfCut s t αStep c K v := by
          refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨hvs, hvt⟩ := mem_internalVerts.mp hv
          have hcv : 0 < cost v := hcost v hv
          rw [approxPowerOfCut_apply_internal hvs hvt]
          dsimp only [q, costApproxPowerOfCut]
          rw [dite_eq_left ⟨hvs, hvt⟩]
          exact mul_div_cancel₀ _ hcv.ne'
        rw [hsum_eq, ← totalPower_eq_sum_internal (isPowerAssignment_approxPowerOfCut hα_pos.le K),
          totalPower_approxPowerOfCut hα_pos.le hK.1.1 hK.1.2.1]
      refine ⟨hq_feas, ?_⟩
      rw [hq_wt]
      have hK_leR : (K.card : ℝ) ≤
          ∑ v ∈ internalVerts s t, (Nat.ceil (cost v * pOpt v / αStep) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hK_le
      have hsum_le : ∑ v ∈ internalVerts s t, (Nat.ceil (cost v * pOpt v / αStep) : ℝ) ≤
          ∑ v ∈ internalVerts s t, (cost v * pOpt v / αStep + 1) :=
        Finset.sum_le_sum fun v hv =>
          (Nat.ceil_lt_add_one
            (div_nonneg (mul_nonneg (hcost v hv).le (hpOpt.1.power.nonneg v)) hα_pos.le)).le
      have hsum_eval : ∑ v ∈ internalVerts s t, (cost v * pOpt v / αStep + 1) =
          vertexCostOpt G w cost s t / αStep + (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          ← weightedTotalPower_eq_sum_internal hpOpt.1.power, hpOpt_eq,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
      have hmul := mul_le_mul_of_nonneg_left (hK_leR.trans (hsum_le.trans_eq hsum_eval)) hα_pos.le
      have hα_mul : αStep * (vertexCostOpt G w cost s t / αStep + (n : ℝ)) =
          vertexCostOpt G w cost s t + ε * qBot := by
        have h1 : αStep * (vertexCostOpt G w cost s t / αStep) = vertexCostOpt G w cost s t :=
          mul_div_cancel₀ _ hα_pos.ne'
        have h2 : αStep * (n : ℝ) = ε * qBot := by
          dsimp only [αStep]; exact div_mul_cancel₀ _ hnR_pos.ne'
        linarith [mul_add αStep (vertexCostOpt G w cost s t / αStep) (n : ℝ)]
      have hε_bound : ε * qBot ≤ ε * vertexCostOpt G w cost s t :=
        mul_le_mul_of_nonneg_left qBot_le_opt hε.le
      linarith
  exact ⟨hmain.1, hmain.2, hcardV, hcardE⟩

end VertexCostFPTAS

end Papers.arxiv_1806_04742
