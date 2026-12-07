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
public import Papers.arxiv_1806_04742.Formulations
public import Papers.arxiv_1806_04742.Discretization
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variations of MSPEC: Uniform/Integral Weights and Polynomial Domain

This module formalizes Subsections 6.1 and 6.2 (`main.tex:541–592`) of Sergio Cabello,
Kshitij Jain, Anna Lubiw, and Debajyoti Mondal, *Minimum Shared-Power Edge Cut*
(`arXiv:1806.04742v1`):

* **Subsection 6.1 (`main.tex:541–557`)**:
  - `exists_isOptimal_nat_of_nat_weights`: integral edge weights admit an integral optimal power
    assignment (via Egerváry's theorem, `exists_nat_cut_matching_duality`).
  - `isOptimal_le_of_weights_le`: every optimal power assignment is bounded above by any uniform
    upper bound `W ≥ 0` on edge weights.
  - `exists_isOptimal_zero_one_of_unit_weights`: unit edge weights admit a `{0, 1}`-valued optimal
    power assignment.
  - `mspecOpt_unit_weights_eq_minVertexSeparator` and `mspecOpt_uniform_weights`: exact reduction
    of uniform-weight MSPEC to minimum `s`–`t` vertex cut (`O(n^{1/2} m)` via
    `dinitz_unit_vertex_cap_phases_le`).
  - `integral_mspec_exact_discretization`: for integer weights bounded by `W`, `discretizedGraph`
    with `W + 1` copies and `α = 1` solves MSPEC **exactly** in `O(n^{1/2} m W^{5/2})` time.
* **Subsection 6.2 (`main.tex:561–592`)**:
  - `domain_shift_min`: shifting nonzero minimum domain values `min D^v` out of the objective and
    edge weights.
  - `PolyDomainVert`, `polyDomainGraph`, `polyDomainCost`, `polyDomainPowerOfCut`: the weighted
    discretized graph with `|V'| = (∑ v, (c v + 1)) + 2` vertices.
  - `polyDomain_nested_neighborhoods`, `polyDomain_prefix_of_minCost`,
    `polyDomain_equiv_minCostSep`: nested neighborhoods, prefix property, infeasibility
    equivalence, and exact optimality of minimum-cost finite vertex cuts.
  - `polyDomain_vertexSplit_maxFlow_minCut`: West vertex-splitting reduction wired to
    `Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween`, proving max-flow = min-cut =
    exact polynomial-domain MSPEC optimum (and infeasibility iff min-cut ≥ `M`).
-/

public section

namespace Papers.arxiv_1806_04742

section UniformAndIntegral

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exists_adj_of_mem_walk_support {β : Type*} {H : SimpleGraph β} {a b v : β}
    (hab : a ≠ b) (w : H.Walk a b) (hv : v ∈ w.support) : ∃ u, H.Adj v u := by
  suffices ∀ {x y : β} (p : H.Walk x y), p.length ≠ 0 → v ∈ p.support → ∃ u, H.Adj v u from
    this w (fun h0 => hab (SimpleGraph.Walk.eq_of_length_eq_zero h0)) hv
  intro x y p
  induction p with
  | nil => intro h0; exact (h0 rfl).elim
  | @cons x y z hxy rest ih =>
    intro _ hmem
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨y, hxy⟩
    · cases rest with
      | nil =>
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem'
        subst hmem'
        exact ⟨x, hxy.symm⟩
      | @cons _ d _ hyd rest' =>
        exact ih (by simp) hmem'

omit [DecidableEq α] in
/-- Every optimal MSPEC power assignment is bounded pointwise by any non-negative upper bound `W`
on the edge weights (Section 6.1, line 555). -/
theorem isOptimal_le_of_weights_le {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {W : ℝ}
    (hW : 0 ≤ W) (hw : ∀ e, w e ≤ W) {p : α → ℝ} (hopt : IsOptimal G w s t p) (v : α) :
    p v ≤ W := by
  by_contra hgt
  push Not at hgt
  let q : α → ℝ := fun u => min (p u) W
  have hq_pa : IsPowerAssignment s t q := by
    rw [isPowerAssignment_iff]
    refine ⟨fun u => le_min (hopt.feasible.power.nonneg u) hW, ?_, ?_⟩
    · simp [q, hopt.feasible.power.at_s, hW]
    · simp [q, hopt.feasible.power.at_t, hW]
  have hq_feas : IsFeasible G w s t q := by
    obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hopt.feasible.power).mp hopt.feasible
    refine (isFeasible_iff_exists_cut hq_pa).mpr ⟨S, hs, ht, fun u hu x hx hux => ?_⟩
    have hcov := hcut u hu x hx hux
    have hw_le := hw s(u, x)
    dsimp only [q]
    rcases le_total (p u) W with hpu | hpu <;> rcases le_total (p x) W with hpx | hpx
    · rw [min_eq_left hpu, min_eq_left hpx]; exact hcov
    · rw [min_eq_right hpx]; linarith [le_min (hopt.feasible.power.nonneg u) hW]
    · rw [min_eq_right hpu]; linarith [le_min (hopt.feasible.power.nonneg x) hW]
    · rw [min_eq_right hpu, min_eq_right hpx]; linarith
  have hlt_tot : totalPower q < totalPower p := by
    rw [totalPower_eq_sum, totalPower_eq_sum]
    refine Finset.sum_lt_sum (fun u _ => min_le_left _ _) ⟨v, Finset.mem_univ v, ?_⟩
    dsimp only [q]
    rw [min_eq_right hgt.le]
    exact hgt
  linarith [hopt.le_totalPower hq_feas]

omit [DecidableEq α] in
/-- **Integrality of MSPEC under integral weights** (Section 6.1, line 550): if all edge weights
are natural numbers, then there exists an optimal `ℕ`-valued power assignment `pNat`. -/
theorem exists_isOptimal_nat_of_nat_weights {G : SimpleGraph α} (wNat : Sym2 α → ℕ) {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ pNat : α → ℕ, pNat s = 0 ∧ pNat t = 0 ∧
      IsOptimal G (fun e => (wNat e : ℝ)) s t (fun v => (pNat v : ℝ)) := by
  classical
  let w : Sym2 α → ℝ := fun e => (wNat e : ℝ)
  obtain ⟨pOpt, hpOpt, _⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
  obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hpOpt.feasible.power).mp hpOpt.feasible
  obtain ⟨M, pNat, hM, hcov, hps, hpt, heq⟩ :=
    exists_nat_cut_matching_duality (G := G) (w := wNat) hs ht hnadj
  have hcov_unfold := isCutCover_iff.mp hcov
  have hpNat_feas : IsFeasible G w s t (fun v => (pNat v : ℝ)) :=
    (isFeasible_iff_exists_cut hcov_unfold.1).mpr ⟨S, hs, ht, hcov_unfold.2⟩
  have hweak : ∑ e ∈ M, (wNat s(e.1, e.2) : ℝ) ≤ totalPower pOpt :=
    cut_matching_weak_duality (w := w) hM (isCutCover_iff.mpr ⟨hpOpt.feasible.power, hcut⟩)
  have hle : totalPower (fun v => (pNat v : ℝ)) ≤ totalPower pOpt := by linarith
  refine ⟨pNat, hps, hpt, isOptimal_iff.mpr ⟨hpNat_feas, fun q hq => ?_⟩⟩
  exact hle.trans (hpOpt.le_totalPower hq)

omit [DecidableEq α] in
/-- **Unit-weight `{0, 1}` integrality** (Section 6.1, line 550): when all edge weights equal `1`,
there exists an optimal power assignment taking values in `{0, 1}`. -/
theorem exists_isOptimal_zero_one_of_unit_weights {G : SimpleGraph α} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ p : α → ℝ, (∀ v, p v = 0 ∨ p v = 1) ∧ IsOptimal G (fun _ => 1) s t p := by
  obtain ⟨pNat, _, _, hopt⟩ :=
    exists_isOptimal_nat_of_nat_weights (G := G) (fun _ => 1) hst hnadj
  have h1 : (fun e : Sym2 α => ((1 : ℕ) : ℝ)) = fun _ => 1 := by funext _; simp
  rw [h1] at hopt
  refine ⟨fun v => (pNat v : ℝ), fun v => ?_, hopt⟩
  have hle : (pNat v : ℝ) ≤ 1 := isOptimal_le_of_weights_le zero_le_one (fun _ => le_rfl) hopt v
  have hleN : pNat v ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hleN with h0 | h1'
  · left; simp [h0]
  · right; simp [h1']

/-- **Reduction of unit-weight MSPEC to Minimum `s`–`t` Vertex Cut** (Section 6.1, line 552):
with unit weights, `mspecOpt G 1 s t` equals the size of a minimum `s`–`t` vertex separator
`computeMinVertexSep G s t`, and the indicator function of `K` is optimal. -/
theorem mspecOpt_unit_weights_eq_minVertexSeparator (G : SimpleGraph α) [DecidableRel G.Adj]
    {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    let K := computeMinVertexSep G s t
    mspecOpt G (fun _ => 1) s t = (K.card : ℝ) ∧
    IsOptimal G (fun _ => 1) s t (fun v => if v ∈ K then 1 else 0) := by
  classical
  intro K
  have hK : G.IsVertexSeparator s t K ∧ ∀ K', G.IsVertexSeparator s t K' → K.card ≤ K'.card :=
    computeMinVertexSep_spec G hst hnadj
  let pK : α → ℝ := fun v => if v ∈ K then 1 else 0
  have hpK_pa : IsPowerAssignment s t pK := by
    rw [isPowerAssignment_iff]
    exact ⟨fun v => by dsimp [pK]; split_ifs <;> norm_num, by simp [pK, hK.1.1],
      by simp [pK, hK.1.2.1]⟩
  have hpK_tot : totalPower pK = (K.card : ℝ) := by
    rw [totalPower_eq_sum]
    simp only [pK, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpK_feas : IsFeasible G (fun _ => 1) s t pK := by
    refine isFeasible_iff.mpr ⟨hpK_pa, fun ⟨walk⟩ => ?_⟩
    let wG : G.Walk s t := walk.map ⟨id, fun h => (residualGraph_adj.mp h).1⟩
    obtain ⟨v, hv_supp, hvK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK.1).2.2 wG
    have hv_walk : v ∈ walk.support := by
      have : wG.support = walk.support := by simp [wG, SimpleGraph.Walk.support_map]
      rwa [← this]
    obtain ⟨u, huv⟩ := exists_adj_of_mem_walk_support hst walk hv_walk
    have hlt := (residualGraph_adj.mp huv).2
    have hpv : pK v = 1 := by simp [pK, hvK]
    have hpu : 0 ≤ pK u := hpK_pa.nonneg u
    linarith
  obtain ⟨p01, h01, hopt01⟩ := exists_isOptimal_zero_one_of_unit_weights (G := G) hst hnadj
  let K' : Finset α := Finset.univ.filter fun v => p01 v = 1
  have hK'_sep : G.IsVertexSeparator s t K' := by
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    refine ⟨by simp [K', hopt01.feasible.power.at_s],
      by simp [K', hopt01.feasible.power.at_t], fun wG => ?_⟩
    by_contra hnone
    push Not at hnone
    have hres_adj : ∀ {u v : α}, G.Adj u v → u ∉ K' → v ∉ K' →
        (residualGraph G (fun _ => 1) p01).Adj u v := by
      intro u v huv hu hv
      rw [residualGraph_adj]
      have hpu : p01 u = 0 := (h01 u).resolve_right fun h =>
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hpv : p01 v = 0 := (h01 v).resolve_right fun h =>
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ⟨huv, by linarith⟩
    suffices ∀ {a b : α} (w : G.Walk a b),
        (∀ x ∈ w.support, x ∉ K') → (residualGraph G (fun _ => 1) p01).Reachable a b from
      hopt01.feasible.not_reachable (this wG hnone)
    intro a b w
    induction w with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy rest ih =>
      intro hsupp
      have hx := hsupp x List.mem_cons_self
      have hy := hsupp y (List.mem_cons_of_mem x rest.start_mem_support)
      exact (hres_adj hxy hx hy).reachable.trans
        (ih fun u hu => hsupp u (List.mem_cons_of_mem x hu))
  have hK'_card : (K'.card : ℝ) = totalPower p01 := by
    rw [totalPower_eq_sum]
    have hsum : ∑ v : α, p01 v = ∑ v : α, if v ∈ K' then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases h01 v with h0 | h1
      · have : v ∉ K' := by simp [K', h0]
        simp [this, h0]
      · have : v ∈ K' := by simp [K', h1]
        simp [this, h1]
    rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hle1 : (K.card : ℝ) ≤ (K'.card : ℝ) := by exact_mod_cast hK.2 K' hK'_sep
  have hle2 : totalPower p01 ≤ totalPower pK := hopt01.le_totalPower hpK_feas
  have heq_tot : totalPower pK = totalPower p01 := by linarith
  have hpK_opt : IsOptimal G (fun _ => 1) s t pK :=
    isOptimal_iff.mpr ⟨hpK_feas, fun q hq => heq_tot ▸ hopt01.le_totalPower hq⟩
  exact ⟨hpK_tot ▸ hpK_opt.totalPower_eq_mspecOpt.symm, hpK_opt⟩

omit [DecidableEq α] in
/-- Scaling edge weights by a non-negative factor `c ≥ 0` scales `mspecOpt` by `c`. -/
theorem mspecOpt_smul_weights {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) {c : ℝ} (hc : 0 ≤ c) :
    mspecOpt G (fun e => c * w e) s t = c * mspecOpt G w s t := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    have h0_pa : IsPowerAssignment s t (fun _ : α => (0 : ℝ)) :=
      isPowerAssignment_iff.mpr ⟨fun _ => le_rfl, rfl, rfl⟩
    have h0_feas : IsFeasible G (fun _ => 0) s t (fun _ => 0) := by
      refine isFeasible_iff.mpr ⟨h0_pa, fun ⟨walk⟩ => ?_⟩
      cases walk with
      | nil => exact hst rfl
      | @cons _ b _ hab _ =>
        have hlt := (residualGraph_adj.mp hab).2
        linarith
    have h0_opt : IsOptimal G (fun _ => 0) s t (fun _ => 0) :=
      isOptimal_iff.mpr ⟨h0_feas, fun q hq => by
        rw [totalPower_eq_sum, totalPower_eq_sum]
        exact Finset.sum_le_sum fun v _ => hq.power.nonneg v⟩
    have htot0 : totalPower (fun _ : α => (0 : ℝ)) = 0 := by rw [totalPower_eq_sum]; simp
    rw [← h0_opt.totalPower_eq_mspecOpt, htot0]
  · obtain ⟨pOpt, hpOpt, hpOpt_eq⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
    let q : α → ℝ := fun v => c * pOpt v
    have hq_pa : IsPowerAssignment s t q := by
      rw [isPowerAssignment_iff]
      exact ⟨fun v => mul_nonneg hc (hpOpt.feasible.power.nonneg v),
        by simp [q, hpOpt.feasible.power.at_s], by simp [q, hpOpt.feasible.power.at_t]⟩
    have hq_feas : IsFeasible G (fun e => c * w e) s t q := by
      refine isFeasible_iff.mpr ⟨hq_pa, fun ⟨walk⟩ => hpOpt.feasible.not_reachable ⟨walk.map
        ⟨id, fun {a b} h => ?_⟩⟩⟩
      rw [residualGraph_adj] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 : c * (pOpt a + pOpt b) < c * w s(a, b) := by dsimp only [q] at h; linarith [h.2]
      exact lt_of_mul_lt_mul_left h2 hc
    have hq_opt : IsOptimal G (fun e => c * w e) s t q := by
      refine isOptimal_iff.mpr ⟨hq_feas, fun r hr => ?_⟩
      let r' : α → ℝ := fun v => r v / c
      have hr'_pa : IsPowerAssignment s t r' := by
        rw [isPowerAssignment_iff]
        exact ⟨fun v => div_nonneg (hr.power.nonneg v) hc,
          by simp [r', hr.power.at_s], by simp [r', hr.power.at_t]⟩
      have hr'_feas : IsFeasible G w s t r' := by
        refine isFeasible_iff.mpr ⟨hr'_pa, fun ⟨walk⟩ => hr.not_reachable ⟨walk.map
          ⟨id, fun {a b} h => ?_⟩⟩⟩
        rw [residualGraph_adj] at h ⊢
        refine ⟨h.1, ?_⟩
        have hmul := mul_lt_mul_of_pos_left h.2 hc_pos
        have hrew : c * (r a / c + r b / c) = r a + r b := by
          rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_div_cancel₀ _ hc_pos.ne']
        dsimp only [r', id] at hmul ⊢
        linarith
      have hle := hpOpt.le_totalPower hr'_feas
      have htot_q : totalPower q = c * totalPower pOpt := by
        rw [totalPower_eq_sum, totalPower_eq_sum, Finset.mul_sum]
      have htot_r' : c * totalPower r' = totalPower r := by
        rw [totalPower_eq_sum, totalPower_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hc_pos.ne'
      rw [htot_q, ← htot_r']
      exact mul_le_mul_of_nonneg_left hle hc
    have htot_q : totalPower q = c * totalPower pOpt := by
      rw [totalPower_eq_sum, totalPower_eq_sum, Finset.mul_sum]
    rw [← hq_opt.totalPower_eq_mspecOpt, htot_q, hpOpt_eq]

/-- **Uniform-weight MSPEC exact reduction** (Section 6.1, line 552): for constant edge weight
`c ≥ 0`, `mspecOpt G (fun _ => c) s t = c * (computeMinVertexSep G s t).card`. -/
theorem mspecOpt_uniform_weights (G : SimpleGraph α) [DecidableRel G.Adj] {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) {c : ℝ} (hc : 0 ≤ c) :
    mspecOpt G (fun _ => c) s t = c * ((computeMinVertexSep G s t).card : ℝ) := by
  have h1 : (fun _ : Sym2 α => c) = fun e => c * (fun _ : Sym2 α => (1 : ℝ)) e := by
    funext _; simp
  rw [h1, mspecOpt_smul_weights hst hnadj hc,
    (mspecOpt_unit_weights_eq_minVertexSeparator G hst hnadj).1]

/-- Exact pseudo-polynomial MSPEC solver for bounded integral edge weights `wNat e ≤ W`
(Section 6.1, lines 554–557): builds `discretizedGraph` with step `1` and `W + 1` copies,
computes a minimum `s`–`t` vertex separator, and extracts the optimal power assignment. -/
noncomputable def exactIntegralMSPEC (G : SimpleGraph α) (wNat : Sym2 α → ℕ) (W : ℕ)
    (s t : α) : α → ℝ := by
  classical
  let w : Sym2 α → ℝ := fun e => (wNat e : ℝ)
  let G' := discretizedGraph G w s t 1 (W + 1)
  let K := computeMinVertexSep G' .src .snk
  exact approxPowerOfCut s t 1 (W + 1) K

/-- **Exact pseudo-polynomial algorithm for bounded integral edge weights** (Section 6.1, lines
554–557): if `w e = (wNat e : ℝ)` with `∀ e, wNat e ≤ W`, then `exactIntegralMSPEC` (via
`discretizedGraph G w s t 1 (W + 1)` and `computeMinVertexSep`) produces an **exact optimal**
MSPEC power assignment, with `|V'| = n * (W + 1) + 2`, `|E'| ≤ m * (W + 1)²`, and runtime bound
`√|V'| * |E'| ≤ 8 * √n * m * W² * √W` (`O(n^{1/2} m W^{5/2})`) for `1 ≤ n, 1 ≤ W`. -/
theorem integral_mspec_exact_discretization (G : SimpleGraph α) [DecidableRel G.Adj]
    (wNat : Sym2 α → ℕ) (W : ℕ) (hW : ∀ e, wNat e ≤ W) {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    let w : Sym2 α → ℝ := fun e => (wNat e : ℝ)
    let G' := discretizedGraph G w s t 1 (W + 1)
    let p := exactIntegralMSPEC G wNat W s t
    let n := numInternal s t
    let m := G.edgeFinset.card
    IsOptimal G w s t p ∧
    totalPower p = mspecOpt G w s t ∧
    Fintype.card (DiscretizedVert α s t (W + 1)) = n * (W + 1) + 2 ∧
    G'.edgeSet.ncard ≤ m * (W + 1) ^ 2 ∧
    (1 ≤ n → 1 ≤ W →
      Real.sqrt ((n * (W + 1) + 2 : ℕ) : ℝ) * ((m * (W + 1) ^ 2 : ℕ) : ℝ) ≤
        8 * Real.sqrt (n : ℝ) * (m : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (W : ℝ)) := by
  classical
  intro w G' p n m
  set K := computeMinVertexSep G' .src .snk
  have hp_eq : p = approxPowerOfCut s t 1 (W + 1) K := rfl
  rw [hp_eq]
  have hK : G'.IsVertexSeparator .src .snk K ∧
      ∀ K', G'.IsVertexSeparator .src .snk K' → K.card ≤ K'.card :=
    computeMinVertexSep_spec G' (fun h => by cases h)
      (discretizedGraph_not_adj_terminals G w s t 1 (W + 1))
  -- Copy `v(W)` has no incident edges in `G'` because `W * 1 ≥ w e`, so `v(W) ∉ K`.
  have hlast_not_K : ∀ v : {x : α // x ≠ s ∧ x ≠ t},
      DiscretizedVert.copy v ⟨W, Nat.lt_succ_self W⟩ ∉ K := by
    intro v hmem
    have hsep_erase : G'.IsVertexSeparator .src .snk
        (K.erase (.copy v ⟨W, Nat.lt_succ_self W⟩)) := by
      rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
      refine ⟨fun h => hK.1.1 (Finset.mem_of_mem_erase h),
        fun h => hK.1.2.1 (Finset.mem_of_mem_erase h), fun walk => ?_⟩
      obtain ⟨z, hz_supp, hzK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK.1).2.2 walk
      refine ⟨z, hz_supp, Finset.mem_erase.mpr ⟨fun heq => ?_, hzK⟩⟩
      subst heq
      obtain ⟨u, hu⟩ := exists_adj_of_mem_walk_support (fun h => by cases h) walk hz_supp
      cases u with
      | src =>
        have hlt := (discretizedGraph_adj_src_copy.mp hu.symm).2
        have hwW : w s(s, v.1) ≤ (W : ℝ) := by dsimp only [w]; exact_mod_cast hW s(s, v.1)
        linarith
      | snk =>
        have hlt := (discretizedGraph_adj_snk_copy.mp hu.symm).2
        have hwW : w s(t, v.1) ≤ (W : ℝ) := by dsimp only [w]; exact_mod_cast hW s(t, v.1)
        linarith
      | copy u j =>
        have hlt := (discretizedGraph_adj_copy_copy.mp hu).2
        have hwW : w s(v.1, u.1) ≤ (W : ℝ) := by dsimp only [w]; exact_mod_cast hW s(v.1, u.1)
        have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        linarith
    have hle := hK.2 _ hsep_erase
    have hlt := Finset.card_erase_lt_of_mem hmem
    omega
  have hcopy_lt : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v < W + 1 := by
    intro v
    by_contra hge
    push Not at hge
    have hmem := (claim_nested_structure (by norm_num) hK.1 hK.2 v ⟨W, Nat.lt_succ_self W⟩).mpr
      (by dsimp only; omega)
    exact hlast_not_K v hmem
  obtain ⟨hfeas, hcost⟩ := lemma_feasible hst hnadj (by norm_num) hK.1 hK.2 hcopy_lt
  obtain ⟨pNat, _, _, hoptNat⟩ := exists_isOptimal_nat_of_nat_weights (G := G) wNat hst hnadj
  have hpNat_le : ∀ v, pNat v ≤ W := fun v => by
    have h1 : (pNat v : ℝ) ≤ (W : ℝ) :=
      isOptimal_le_of_weights_le (Nat.cast_nonneg W) (fun e => by exact_mod_cast hW e) hoptNat v
    exact_mod_cast h1
  have hceil_le : ∀ v ∈ internalVerts s t, Nat.ceil (((pNat v : ℝ)) / 1) ≤ W + 1 := by
    intro v _
    rw [div_one, Nat.ceil_natCast]
    exact (hpNat_le v).trans (Nat.le_succ W)
  obtain ⟨Kopt, hKopt_sep, hKopt_card⟩ := lemma_vc_bound zero_lt_one hoptNat.feasible hceil_le
  have hK_le : K.card ≤ ∑ v ∈ internalVerts s t, pNat v := by
    have h1 := hK.2 Kopt hKopt_sep
    rw [hKopt_card] at h1
    simpa only [div_one, Nat.ceil_natCast] using h1
  have htot_le :
      totalPower (approxPowerOfCut s t 1 (W + 1) K) ≤ totalPower (fun v => (pNat v : ℝ)) := by
    rw [hcost, one_mul, totalPower_eq_sum_internal hoptNat.feasible.power, ← Nat.cast_sum]
    exact_mod_cast hK_le
  have hp_opt : IsOptimal G w s t (approxPowerOfCut s t 1 (W + 1) K) :=
    isOptimal_iff.mpr ⟨hfeas, fun q hq => htot_le.trans (hoptNat.le_totalPower hq)⟩
  refine ⟨hp_opt, hp_opt.totalPower_eq_mspecOpt, card_discretizedVert s t (W + 1),
    ncard_edgeSet_discretizedGraph_le G w hst 1 (Nat.succ_pos W), fun hn1 hW1 => ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hV_le : ((n * (W + 1) + 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) * (W : ℝ) := by
    push_cast; nlinarith
  have hsqrtV : Real.sqrt ((n * (W + 1) + 2 : ℕ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ) * Real.sqrt (W : ℝ) := by
    calc Real.sqrt ((n * (W + 1) + 2 : ℕ) : ℝ)
        ≤ Real.sqrt (4 * (n : ℝ) * (W : ℝ)) := Real.sqrt_le_sqrt hV_le
      _ = Real.sqrt 4 * Real.sqrt (n : ℝ) * Real.sqrt (W : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 2 * Real.sqrt (n : ℝ) * Real.sqrt (W : ℝ) := by
          have h4 : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]
  have hE_le : ((m * (W + 1) ^ 2 : ℕ) : ℝ) ≤ 4 * (m : ℝ) * (W : ℝ) ^ 2 := by
    push_cast
    have hsq : ((W : ℝ) + 1) ^ 2 ≤ 4 * (W : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
    linarith [show (m : ℝ) * (4 * (W : ℝ) ^ 2) = 4 * (m : ℝ) * (W : ℝ) ^ 2 by ring]
  have hprod := mul_le_mul hsqrtV hE_le (by positivity) (by positivity)
  linarith [show (2 * Real.sqrt (n : ℝ) * Real.sqrt (W : ℝ)) * (4 * (m : ℝ) * (W : ℝ) ^ 2) =
    8 * Real.sqrt (n : ℝ) * (m : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (W : ℝ) by ring]

end UniformAndIntegral

section PolynomialDomain

variable {α : Type*}

/-- **Minimum-value shifting reduction** (Section 6.2, line 575): if each internal vertex `v` must
receive power at least `m v ≥ 0` (with `m s = m t = 0`), shifting `p' v = p v - m v` and
`w' s(u, v) = w s(u, v) - m u - m v` yields an exact cost-shifted bijection of feasible solutions
satisfying `totalPower p = totalPower p' + ∑ v, m v`. -/
theorem domain_shift_min [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {m : α → ℝ} (hm_pa : IsPowerAssignment s t m) (p : α → ℝ) (hge : ∀ v, m v ≤ p v) :
    let w' : Sym2 α → ℝ := Sym2.lift ⟨fun u v => w s(u, v) - m u - m v,
      fun u v => by dsimp only; rw [Sym2.eq_swap]; ring⟩
    let p' : α → ℝ := fun v => p v - m v
    (IsFeasible G w s t p ↔ IsFeasible G w' s t p') ∧
    totalPower p = totalPower p' + totalPower m := by
  intro w' p'
  have hp_iff : IsPowerAssignment s t p ↔ IsPowerAssignment s t p' := by
    rw [isPowerAssignment_iff, isPowerAssignment_iff]
    constructor
    · rintro ⟨_, hps, hpt⟩
      exact ⟨fun v => sub_nonneg.mpr (hge v), by simp [p', hps, hm_pa.at_s],
        by simp [p', hpt, hm_pa.at_t]⟩
    · rintro ⟨_, hp's, hp't⟩
      refine ⟨fun v => (hm_pa.nonneg v).trans (hge v), ?_, ?_⟩
      · dsimp [p'] at hp's; linarith [hm_pa.at_s]
      · dsimp [p'] at hp't; linarith [hm_pa.at_t]
  have hres_eq : residualGraph G w p = residualGraph G w' p' := by
    ext u v
    simp only [residualGraph_adj, w', Sym2.lift_mk, p']
    constructor <;> rintro ⟨huv, hlt⟩ <;> exact ⟨huv, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [isFeasible_iff, isFeasible_iff, hp_iff, hres_eq]
  · rw [totalPower_eq_sum, totalPower_eq_sum, totalPower_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by dsimp [p']; ring

/-- A power assignment `p` is domain-feasible if it is MSPEC-feasible and every internal vertex
`v` takes a value in its prescribed finite domain `D^v = {d v 0, …, d v (c v)}`. -/
def IsDomainFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ)
    (d : ∀ v, Fin (c v + 1) → ℝ) (p : α → ℝ) : Prop :=
  IsFeasible G w s t p ∧ ∀ v : {x : α // x ≠ s ∧ x ≠ t}, ∃ i : Fin (c v + 1), p v.1 = d v i

/-- Characterization of `IsDomainFeasible`. -/
theorem isDomainFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ} {d : ∀ v, Fin (c v + 1) → ℝ} {p : α → ℝ} :
    IsDomainFeasible G w s t c d p ↔
      IsFeasible G w s t p ∧
        ∀ v : {x : α // x ≠ s ∧ x ≠ t}, ∃ i : Fin (c v + 1), p v.1 = d v i :=
  Iff.rfl

/-- Vertices of the polynomial-domain graph `G'` (Section 6.2, line 577): `src`, `snk`, and
`|D^v| = c v + 1` copies `copy v i` (`0 ≤ i ≤ c v`) for each internal vertex `v`. -/
inductive PolyDomainVert (α : Type*) (s t : α) (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) where
  /-- Source terminal `s`. -/
  | src : PolyDomainVert α s t c
  /-- Sink terminal `t`. -/
  | snk : PolyDomainVert α s t c
  /-- Copy `v(i)` (`0 ≤ i ≤ c v`) of an internal vertex `v`. -/
  | copy (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) : PolyDomainVert α s t c
  deriving DecidableEq

/-- Equivalence between `PolyDomainVert α s t c` and
`Option (Option (Σ v, Fin (c v + 1)))`. -/
def PolyDomainVert.equivOption (α : Type*) (s t : α) (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) :
    PolyDomainVert α s t c ≃ Option (Option (Σ v : {x : α // x ≠ s ∧ x ≠ t}, Fin (c v + 1))) where
  toFun
    | .src => none
    | .snk => some none
    | .copy v i => some (some ⟨v, i⟩)
  invFun
    | none => .src
    | some none => .snk
    | some (some ⟨v, i⟩) => .copy v i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | ⟨v, i⟩) <;> rfl

instance PolyDomainVert.instFintype [Fintype α] [DecidableEq α] (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) : Fintype (PolyDomainVert α s t c) :=
  Fintype.ofEquiv _ (PolyDomainVert.equivOption α s t c).symm

/-- Vertex count of the polynomial-domain graph `G'` (Section 6.2, line 592):
`|V'| = (∑ v, |D^v|) + 2`. -/
theorem card_polyDomainVert [Fintype α] [DecidableEq α] (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) :
    Fintype.card (PolyDomainVert α s t c) =
      (∑ v : {x : α // x ≠ s ∧ x ≠ t}, (c v + 1)) + 2 := by
  rw [Fintype.card_congr (PolyDomainVert.equivOption α s t c), Fintype.card_option,
    Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Project a vertex of `PolyDomainVert` back to `α`. -/
def PolyDomainVert.proj {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ} :
    PolyDomainVert α s t c → α
  | .src => s
  | .snk => t
  | .copy v _ => v.1

/-- The polynomial-domain discretized graph `G'` (Section 6.2, line 580): `u(i)` is adjacent to
`v(j)` iff `{u, v} ∈ E` and `d u i + d v j < w s(u, v)`. -/
def polyDomainGraph (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ) :
    SimpleGraph (PolyDomainVert α s t c) where
  Adj
    | .copy u i, .copy v j => G.Adj u.1 v.1 ∧ d u i + d v j < w s(u.1, v.1)
    | .src, .copy u i => G.Adj s u.1 ∧ d u i < w s(s, u.1)
    | .copy u i, .src => G.Adj s u.1 ∧ d u i < w s(s, u.1)
    | .snk, .copy u i => G.Adj t u.1 ∧ d u i < w s(t, u.1)
    | .copy u i, .snk => G.Adj t u.1 ∧ d u i < w s(t, u.1)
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

/-- Vertex cost `d v (i + 1) - d v i` assigned to `copy v i` for `i < c v` (Section 6.2, line
578); the final copy `copy v (c v)` is forbidden from finite-cost cuts (`∞` cost). -/
def polyDomainCost {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ}
    (d : ∀ v, Fin (c v + 1) → ℝ) : PolyDomainVert α s t c → ℝ
  | .src => 0
  | .snk => 0
  | .copy v i => if h : i.1 < c v then d v ⟨i.1 + 1, by omega⟩ - d v i else 0

/-- Total cost `∑ z ∈ K, polyDomainCost d z` of a vertex set `K` in `polyDomainGraph`. -/
def polyDomainSepCost {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ}
    (d : ∀ v, Fin (c v + 1) → ℝ) (K : Finset (PolyDomainVert α s t c)) : ℝ :=
  ∑ z ∈ K, polyDomainCost d z

/-- A finite-cost `src`–`snk` vertex separator of `polyDomainGraph`: a `src`–`snk` vertex separator
that avoids every infinite-cost last copy `copy v (c v)`. -/
def IsPolyDomainSep (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ)
    (K : Finset (PolyDomainVert α s t c)) : Prop :=
  (polyDomainGraph G w s t c d).IsVertexSeparator .src .snk K ∧
    ∀ v, .copy v ⟨c v, Nat.lt_succ_self _⟩ ∉ K

/-- Characterization of `IsPolyDomainSep`. -/
theorem isPolyDomainSep_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ} {d : ∀ v, Fin (c v + 1) → ℝ}
    {K : Finset (PolyDomainVert α s t c)} :
    IsPolyDomainSep G w s t c d K ↔
      (polyDomainGraph G w s t c d).IsVertexSeparator .src .snk K ∧
        ∀ v, .copy v ⟨c v, Nat.lt_succ_self _⟩ ∉ K :=
  Iff.rfl

/-- Number of copies of `v` in `K`. -/
def polyCopyCount [DecidableEq α] {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ}
    (K : Finset (PolyDomainVert α s t c)) (v : {x : α // x ≠ s ∧ x ≠ t}) : ℕ :=
  (Finset.univ.filter fun i : Fin (c v + 1) => PolyDomainVert.copy v i ∈ K).card

/-- Power extraction from a finite-cost separator `K` (Section 6.2, line 584): assigns
`d v (polyCopyCount K v)` to each internal vertex `v` (and `0` to `s, t`). -/
def polyDomainPowerOfCut [DecidableEq α] (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ)
    (K : Finset (PolyDomainVert α s t c)) : α → ℝ :=
  fun x =>
    if h : x ≠ s ∧ x ≠ t then
      let v : {x : α // x ≠ s ∧ x ≠ t} := ⟨x, h⟩
      if hk : polyCopyCount K v < c v + 1 then d v ⟨polyCopyCount K v, hk⟩
      else d v ⟨c v, Nat.lt_succ_self _⟩
    else 0

/-- Nested neighborhoods in `polyDomainGraph`: `i₁ < i₂ → N(v(i₂)) ⊆ N(v(i₁))`. -/
theorem polyDomain_nested_neighborhoods (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ)
    (hmono : ∀ v, StrictMono (d v)) (v : {x : α // x ≠ s ∧ x ≠ t})
    {i₁ i₂ : Fin (c v + 1)} (hlt : i₁ < i₂) :
    (polyDomainGraph G w s t c d).neighborSet (.copy v i₂) ⊆
      (polyDomainGraph G w s t c d).neighborSet (.copy v i₁) := by
  intro x hx
  have hd : d v i₁ < d v i₂ := hmono v hlt
  cases x with
  | src => exact ⟨hx.1, lt_trans hd hx.2⟩
  | snk => exact ⟨hx.1, lt_trans hd hx.2⟩
  | copy u j => exact ⟨hx.1, by linarith [hx.2]⟩

/-- Telescoping sum of incremental domain costs:
`∑_{i < k} (d v (i + 1) - d v i) = d v k - d v 0`. -/
private theorem sum_polyDomainCost_prefix {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ}
    (d : ∀ v, Fin (c v + 1) → ℝ) (v : {x : α // x ≠ s ∧ x ≠ t}) (k : ℕ) (hk : k ≤ c v) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (c v + 1) => i.1 < k),
        polyDomainCost d (.copy v i) = d v ⟨k, by omega⟩ - d v ⟨0, Nat.succ_pos _⟩ := by
  induction k with
  | zero =>
    have hfilt : (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < 0) = ∅ := by
      ext i; simp
    rw [hfilt, Finset.sum_empty, sub_self]
  | succ k ih =>
    have hsplit : Finset.univ.filter (fun i : Fin (c v + 1) => i.1 < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, by omega⟩ : Fin (c v + 1)) ∉
        Finset.univ.filter (fun i : Fin (c v + 1) => i.1 < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
    have hcost : polyDomainCost d (.copy v ⟨k, by omega⟩) =
        d v ⟨k + 1, by omega⟩ - d v ⟨k, by omega⟩ := by
      simp [polyDomainCost, show k < c v by omega]
    rw [hcost]
    ring

/-- **Prefix property of minimum-cost finite separators** (Section 6.2, line 586):
in any minimum-cost finite separator `K` of `polyDomainGraph`, the copies of `v` in `K` form the
exact prefix `{v(0), …, v(k_v - 1)}` with `k_v ≤ c v`. -/
theorem polyDomain_prefix_of_minCost [DecidableEq α] {G : SimpleGraph α} {w : Sym2 α → ℝ}
    {s t : α} {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ} {d : ∀ v, Fin (c v + 1) → ℝ}
    (hmono : ∀ v, StrictMono (d v))
    {K : Finset (PolyDomainVert α s t c)}
    (hK : IsPolyDomainSep G w s t c d K)
    (hmin : ∀ K', IsPolyDomainSep G w s t c d K' → polyDomainSepCost d K ≤ polyDomainSepCost d K')
    (v : {x : α // x ≠ s ∧ x ≠ t}) :
    polyCopyCount K v ≤ c v ∧
      ∀ i : Fin (c v + 1), PolyDomainVert.copy v i ∈ K ↔ i.1 < polyCopyCount K v := by
  let H := polyDomainGraph G w s t c d
  let S : Finset (Fin (c v + 1)) := Finset.univ.filter fun j => PolyDomainVert.copy v j ∈ K
  have hlast_not : (⟨c v, Nat.lt_succ_self _⟩ : Fin (c v + 1)) ∉ S := by
    simp [S, hK.2 v]
  have hS_le : S.card ≤ c v := by
    have hsub : S ⊆ Finset.univ.erase ⟨c v, Nat.lt_succ_self _⟩ := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hlast_not (h ▸ hj), Finset.mem_univ j⟩
    have hle := Finset.card_le_card hsub
    have her : (Finset.univ.erase (⟨c v, Nat.lt_succ_self _⟩ : Fin (c v + 1))).card = c v := by
      have := Finset.card_erase_add_one
        (Finset.mem_univ (⟨c v, Nat.lt_succ_self _⟩ : Fin (c v + 1)))
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have hdown : ∀ j₁ j₂ : Fin (c v + 1), j₁ < j₂ → j₂ ∈ S → j₁ ∈ S := by
    intro j₁ j₂ hlt hj₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hyK
    have hxK : PolyDomainVert.copy v j₂ ∈ K := (Finset.mem_filter.mp hj₂).2
    have hj₂_lt : j₂.1 < c v := by
      have hne : j₂ ≠ ⟨c v, Nat.lt_succ_self _⟩ := fun h => hlast_not (h ▸ hj₂)
      have := j₂.2
      have : j₂.1 ≠ c v := fun h => hne (Fin.ext h)
      omega
    have hcost_pos : 0 < polyDomainCost d (.copy v j₂) := by
      simp only [polyDomainCost, hj₂_lt, ↓reduceDIte]
      have hlt' : j₂ < ⟨j₂.1 + 1, by omega⟩ := by exact Nat.lt_succ_self _
      linarith [hmono v hlt']
    have hnot_sep : ¬ H.IsVertexSeparator .src .snk (K.erase (.copy v j₂)) := by
      intro hsep
      have hfin : IsPolyDomainSep G w s t c d (K.erase (.copy v j₂)) :=
        ⟨hsep, fun u hu => hK.2 u (Finset.mem_of_mem_erase hu)⟩
      have hle := hmin _ hfin
      have hsum : polyDomainSepCost d (K.erase (.copy v j₂)) + polyDomainCost d (.copy v j₂) =
          polyDomainSepCost d K :=
        Finset.sum_erase_add K (polyDomainCost d) hxK
      linarith
    have hK_walk := SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK.1
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at hnot_sep
    push Not at hnot_sep
    obtain ⟨walk, hwalk⟩ := hnot_sep (fun h => hK_walk.1 (Finset.mem_of_mem_erase h))
      (fun h => hK_walk.2.1 (Finset.mem_of_mem_erase h))
    have hnbr := polyDomain_nested_neighborhoods G w s t c d hmono v hlt
    let f : H →g H :=
      { toFun := fun z => if z = .copy v j₂ then .copy v j₁ else z
        map_rel' := by
          intro a b hab
          by_cases ha : a = .copy v j₂ <;> by_cases hb : b = .copy v j₂
          · subst ha; subst hb; exact (H.loopless.irrefl _ hab).elim
          · subst ha; simp only [↓reduceIte, hb]; exact hnbr hab
          · subst hb; simp only [ha, ↓reduceIte]; exact (hnbr hab.symm).symm
          · simp only [ha, hb, ↓reduceIte]; exact hab }
    have hfs : f .src = .src := by simp [f]
    have hft : f .snk = .snk := by simp [f]
    let w' : H.Walk .src .snk := (walk.map f).copy hfs hft
    obtain ⟨z, hz_supp, hzK⟩ := hK_walk.2.2 w'
    have hz_map : z ∈ (walk.map f).support := by simpa [w'] using hz_supp
    rw [SimpleGraph.Walk.support_map] at hz_map
    obtain ⟨u, hu_supp, rfl⟩ := List.mem_map.mp hz_map
    by_cases hux : u = .copy v j₂
    · subst hux
      have hfu : f (.copy v j₂) = .copy v j₁ := by simp [f]
      rw [hfu] at hzK; exact hyK hzK
    · have hfu : f u = u := by simp [f, hux]
      rw [hfu] at hzK; exact hwalk u hu_supp (Finset.mem_erase.mpr ⟨hux, hzK⟩)
  have hS_eq : S = Finset.univ.filter fun j : Fin (c v + 1) => j.1 < S.card := by
    have hsub : S ⊆ Finset.univ.filter fun j : Fin (c v + 1) => j.1 < S.card := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle_sub : (Finset.univ.filter fun k : Fin (c v + 1) => k.1 ≤ j.1) ⊆ S := by
        intro k hk
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hk).2 with heq | hlt
        · exact Fin.ext heq ▸ hj
        · exact hdown k j hlt hj
      have hcard_le := Finset.card_le_card hle_sub
      have hcard_init : (Finset.univ.filter fun k : Fin (c v + 1) => k.1 ≤ j.1).card = j.1 + 1 := by
        have hbij : Finset.univ.filter (fun k : Fin (c v + 1) => k.1 ≤ j.1) =
            (Finset.univ : Finset (Fin (j.1 + 1))).map
              ⟨fun m => ⟨m.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hk => ⟨⟨k.1, by omega⟩, rfl⟩,
            fun ⟨m, hm⟩ => by have : m.1 = k.1 := congrArg Fin.val hm; omega⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      omega
    have hcard_eq : S.card = (Finset.univ.filter fun j : Fin (c v + 1) => j.1 < S.card).card := by
      have hbij : Finset.univ.filter (fun j : Fin (c v + 1) => j.1 < S.card) =
          (Finset.univ : Finset (Fin S.card)).map
            ⟨fun m => ⟨m.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩,
          fun ⟨m, hm⟩ => by have : m.1 = k.1 := congrArg Fin.val hm; omega⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  refine ⟨hS_le, fun i => ?_⟩
  have hmem : i ∈ S ↔ i.1 < S.card := by
    conv_lhs => rw [hS_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simpa only [S, polyCopyCount, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- **Exact equivalence between Polynomial-Domain MSPEC and minimum-cost finite vertex cuts**
(Section 6.2, lines 583–590):
1. Every domain-feasible power assignment `p` induces a finite-cost separator `K` of equal cost
   `polyDomainSepCost d K = totalPower p`.
2. Every minimum-cost finite separator `K` yields a domain-feasible power assignment
   `polyDomainPowerOfCut s t c d K` of equal cost `totalPower p = polyDomainSepCost d K`, which is
   optimal over all domain-feasible solutions.
3. Hence a domain-feasible power assignment exists iff a finite-cost separator exists. -/
theorem polyDomain_equiv_minCostSep [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {w : Sym2 α → ℝ} {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t)
    {c : {x : α // x ≠ s ∧ x ≠ t} → ℕ} {d : ∀ v, Fin (c v + 1) → ℝ}
    (hd0 : ∀ v, d v ⟨0, Nat.succ_pos _⟩ = 0) (hmono : ∀ v, StrictMono (d v)) :
    (∀ p, IsDomainFeasible G w s t c d p →
      ∃ K, IsPolyDomainSep G w s t c d K ∧ polyDomainSepCost d K = totalPower p) ∧
    (∀ K, IsPolyDomainSep G w s t c d K →
      (∀ K', IsPolyDomainSep G w s t c d K' → polyDomainSepCost d K ≤ polyDomainSepCost d K') →
      let p := polyDomainPowerOfCut s t c d K
      IsDomainFeasible G w s t c d p ∧
      totalPower p = polyDomainSepCost d K ∧
      ∀ q, IsDomainFeasible G w s t c d q → totalPower p ≤ totalPower q) := by
  classical
  have hdir1 : ∀ p, IsDomainFeasible G w s t c d p →
      ∃ K, IsPolyDomainSep G w s t c d K ∧ polyDomainSepCost d K = totalPower p := by
    intro p ⟨hp_feas, hp_dom⟩
    let idx (v : {x : α // x ≠ s ∧ x ≠ t}) : Fin (c v + 1) := Classical.choose (hp_dom v)
    have hidx (v : {x : α // x ≠ s ∧ x ≠ t}) : p v.1 = d v (idx v) :=
      Classical.choose_spec (hp_dom v)
    let K : Finset (PolyDomainVert α s t c) :=
      Finset.univ.biUnion fun v =>
        (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < (idx v).1).image (.copy v)
    have hmem_K_iff (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) :
        PolyDomainVert.copy v i ∈ K ↔ i.1 < (idx v).1 := by
      simp only [K, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter]
      exact ⟨fun ⟨v', i', hi', heq⟩ => by cases heq; exact hi', fun h => ⟨v, i, h, rfl⟩⟩
    have hsrc : .src ∉ K := by simp [K]
    have hsnk : .snk ∉ K := by simp [K]
    have hno_last (v : {x : α // x ≠ s ∧ x ≠ t}) :
        .copy v ⟨c v, Nat.lt_succ_self _⟩ ∉ K := by
      rw [hmem_K_iff]; dsimp only; have := (idx v).2; omega
    have hsep : (polyDomainGraph G w s t c d).IsVertexSeparator .src .snk K := by
      rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
      refine ⟨hsrc, hsnk, fun walk => ?_⟩
      by_contra hnone
      push Not at hnone
      have hge_d (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1))
          (hi : PolyDomainVert.copy v i ∉ K) : p v.1 ≤ d v i := by
        have hle : idx v ≤ i := by
          rw [hmem_K_iff] at hi; exact not_lt.mp hi
        rw [hidx v]
        exact (hmono v).monotone hle
      have hproj_adj : ∀ {a b : PolyDomainVert α s t c},
          (polyDomainGraph G w s t c d).Adj a b → a ∉ K → b ∉ K →
          (residualGraph G w p).Adj a.proj b.proj := by
        intro a b hab ha hb
        rw [residualGraph_adj]
        cases a <;> cases b
        · exact hab.elim
        · exact hab.elim
        · rename_i v j
          have := hge_d v j hb
          dsimp only [PolyDomainVert.proj]
          exact ⟨hab.1, by rw [hp_feas.power.at_s, zero_add]; linarith [hab.2]⟩
        · exact hab.elim
        · exact hab.elim
        · rename_i v j
          have := hge_d v j hb
          dsimp only [PolyDomainVert.proj]
          exact ⟨hab.1, by rw [hp_feas.power.at_t, zero_add]; linarith [hab.2]⟩
        · rename_i u i
          have := hge_d u i ha
          dsimp only [PolyDomainVert.proj]
          exact ⟨hab.1.symm, by rw [hp_feas.power.at_s, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
        · rename_i u i
          have := hge_d u i ha
          dsimp only [PolyDomainVert.proj]
          exact ⟨hab.1.symm, by rw [hp_feas.power.at_t, add_zero, Sym2.eq_swap]; linarith [hab.2]⟩
        · rename_i u i v j
          have := hge_d u i ha
          have := hge_d v j hb
          dsimp only [PolyDomainVert.proj]
          exact ⟨hab.1, by linarith [hab.2]⟩
      suffices ∀ {a b : PolyDomainVert α s t c} (w' : (polyDomainGraph G w s t c d).Walk a b),
          (∀ x ∈ w'.support, x ∉ K) → (residualGraph G w p).Reachable a.proj b.proj from
        hp_feas.not_reachable (this walk hnone)
      intro a b w'
      induction w' with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy rest ih =>
        intro hsupp
        exact (hproj_adj hxy (hsupp x List.mem_cons_self)
          (hsupp y (List.mem_cons_of_mem x rest.start_mem_support))).reachable.trans
          (ih fun u hu => hsupp u (List.mem_cons_of_mem x hu))
    have hcost : polyDomainSepCost d K = totalPower p := by
      rw [polyDomainSepCost, Finset.sum_biUnion]
      · have hsum_v : ∑ v : {x : α // x ≠ s ∧ x ≠ t},
            ∑ z ∈ (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < (idx v).1).image (.copy v),
              polyDomainCost d z = ∑ v : {x : α // x ≠ s ∧ x ≠ t}, p v.1 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
            sum_polyDomainCost_prefix d v (idx v).1 (Nat.lt_succ_iff.mp (idx v).2), hd0 v, sub_zero,
            hidx v]
        rw [hsum_v, totalPower_eq_sum_internal hp_feas.power]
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
        cases heq
        exact hne rfl
    exact ⟨K, ⟨hsep, hno_last⟩, hcost⟩
  refine ⟨hdir1, fun K hK hmin => ?_⟩
  intro p
  have hpref := polyDomain_prefix_of_minCost hmono hK hmin
  have hp_val (v : {x : α // x ≠ s ∧ x ≠ t}) :
      p v.1 = d v ⟨polyCopyCount K v, Nat.lt_succ_of_le (hpref v).1⟩ := by
    simp [p, polyDomainPowerOfCut, v.2.1, v.2.2, Nat.lt_succ_of_le (hpref v).1]
  have hp_pa : IsPowerAssignment s t p := by
    rw [isPowerAssignment_iff]
    refine ⟨fun x => ?_, by simp [p, polyDomainPowerOfCut], by simp [p, polyDomainPowerOfCut]⟩
    by_cases hx : x ≠ s ∧ x ≠ t
    · rw [hp_val ⟨x, hx⟩, ← hd0 ⟨x, hx⟩]
      exact (hmono ⟨x, hx⟩).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    · simp [p, polyDomainPowerOfCut, hx]
  have hp_feas : IsFeasible G w s t p := by
    refine isFeasible_iff.mpr ⟨hp_pa, fun ⟨walk⟩ => ?_⟩
    let lift (x : α) : PolyDomainVert α s t c :=
      if hxs : x = s then .src
      else if hxt : x = t then .snk
      else .copy ⟨x, hxs, hxt⟩
        ⟨polyCopyCount K ⟨x, hxs, hxt⟩, Nat.lt_succ_of_le (hpref ⟨x, hxs, hxt⟩).1⟩
    have hlift_not (x : α) : lift x ∉ K := by
      dsimp only [lift]
      split_ifs with hxs hxt
      · exact hK.1.1
      · exact hK.1.2.1
      · intro hmem
        have := ((hpref ⟨x, hxs, hxt⟩).2 _).mp hmem
        exact Nat.lt_irrefl _ this
    have hlift_adj : ∀ {u v : α}, (residualGraph G w p).Adj u v →
        (polyDomainGraph G w s t c d).Adj (lift u) (lift v) := by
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
        exact ⟨huv.1, by rw [hp_pa.at_s, zero_add, hp_val ⟨v, hvs, hvt⟩] at huv; exact huv.2⟩
      · exact (hst (hvs.symm.trans hvt)).elim
      · subst hut; subst hvs; exact (hnadj huv.1.symm).elim
      · subst hut; subst hvt; exact (G.loopless.irrefl _ huv.1).elim
      · subst hut
        simp only [hst.symm, ↓reduceDIte, hvs, hvt]
        exact ⟨huv.1, by rw [hp_pa.at_t, zero_add, hp_val ⟨v, hvs, hvt⟩] at huv; exact huv.2⟩
      · exact (hst (hvs.symm.trans hvt)).elim
      · subst hvs
        simp only [hus, hut, ↓reduceDIte]
        exact ⟨huv.1.symm,
          by rw [hp_pa.at_s, add_zero, hp_val ⟨u, hus, hut⟩, Sym2.eq_swap] at huv; exact huv.2⟩
      · subst hvt
        simp only [hus, hut, hst.symm, ↓reduceDIte]
        exact ⟨huv.1.symm,
          by rw [hp_pa.at_t, add_zero, hp_val ⟨u, hus, hut⟩, Sym2.eq_swap] at huv; exact huv.2⟩
      · simp only [hus, hut, hvs, hvt, ↓reduceDIte]
        exact ⟨huv.1,
          by rw [hp_val ⟨u, hus, hut⟩, hp_val ⟨v, hvs, hvt⟩] at huv; exact huv.2⟩
    let f : residualGraph G w p →g polyDomainGraph G w s t c d := ⟨lift, fun h => hlift_adj h⟩
    have hfs : f s = .src := by simp [f, lift]
    have hft : f t = .snk := by simp [f, lift, hst.symm]
    let w' := (walk.map f).copy hfs hft
    obtain ⟨z, hz_supp, hzK⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hK.1).2.2 w'
    have hz_map : z ∈ (walk.map f).support := by simpa [w'] using hz_supp
    rw [SimpleGraph.Walk.support_map] at hz_map
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz_map
    exact hlift_not u hzK
  have hp_dom : IsDomainFeasible G w s t c d p :=
    ⟨hp_feas, fun v => ⟨⟨polyCopyCount K v, Nat.lt_succ_of_le (hpref v).1⟩, hp_val v⟩⟩
  have hp_tot : totalPower p = polyDomainSepCost d K := by
    have hK_bi : K = Finset.univ.biUnion fun v : {x : α // x ≠ s ∧ x ≠ t} =>
        (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < polyCopyCount K v).image (.copy v) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
      cases z with
      | src => simp [hK.1.1]
      | snk => simp [hK.1.2.1]
      | copy v i =>
        rw [(hpref v).2 i]
        exact ⟨fun h => ⟨v, i, h, rfl⟩, fun ⟨v', i', h', heq⟩ => by cases heq; exact h'⟩
    rw [polyDomainSepCost, hK_bi, Finset.sum_biUnion]
    · rw [totalPower_eq_sum_internal hp_pa]
      symm
      have hsum_v : ∑ v : {x : α // x ≠ s ∧ x ≠ t},
          ∑ z ∈ (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < polyCopyCount K v).image
              (.copy v),
            polyDomainCost d z = ∑ v : {x : α // x ≠ s ∧ x ≠ t}, p v.1 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
          sum_polyDomainCost_prefix d v (polyCopyCount K v) (hpref v).1, hd0 v, sub_zero, hp_val v]
      rw [hsum_v]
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
      cases heq
      exact hne rfl
  refine ⟨hp_dom, hp_tot, fun q hq => ?_⟩
  obtain ⟨Kq, hKq_sep, hKq_cost⟩ := hdir1 q hq
  rw [hp_tot, ← hKq_cost]
  exact hmin Kq hKq_sep

/-- Vertex-split nodes for reducing weighted vertex cut on `polyDomainGraph` to directed real
max-flow / min-cut (West's transformation, Section 6.2, line 582). -/
inductive PolySplitNode (α : Type*) (s t : α) (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) where
  /-- Source node. -/
  | src : PolySplitNode α s t c
  /-- Sink node. -/
  | snk : PolySplitNode α s t c
  /-- In-copy of `v(i)`. -/
  | inV (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) : PolySplitNode α s t c
  /-- Out-copy of `v(i)`. -/
  | outV (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) : PolySplitNode α s t c
  deriving DecidableEq

/-- Equivalence certifying finiteness of `PolySplitNode`. -/
def PolySplitNode.equivOption (α : Type*) (s t : α) (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) :
    PolySplitNode α s t c ≃
      Option (Option (Bool × Σ v : {x : α // x ≠ s ∧ x ≠ t}, Fin (c v + 1))) where
  toFun
    | .src => none
    | .snk => some none
    | .inV v i => some (some (false, ⟨v, i⟩))
    | .outV v i => some (some (true, ⟨v, i⟩))
  invFun
    | none => .src
    | some none => .snk
    | some (some (false, ⟨v, i⟩)) => .inV v i
    | some (some (true, ⟨v, i⟩)) => .outV v i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | (_ | ⟨b, v, i⟩)
    · rfl
    · rfl
    · cases b <;> rfl

instance PolySplitNode.instFintype [Fintype α] [DecidableEq α] (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) : Fintype (PolySplitNode α s t c) :=
  Fintype.ofEquiv _ (PolySplitNode.equivOption α s t c).symm

/-- Directed arc capacities for the West vertex-splitting network on `polyDomainGraph` with
finite big-`M` sentinel representing `∞` (Section 6.2, lines 581–583). -/
noncomputable def polySplitCap (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ) (M : ℝ) :
    PolySplitNode α s t c → PolySplitNode α s t c → ℝ := by
  classical
  exact fun a b =>
    match a, b with
    | .inV v i, .outV v' i' =>
        if h : v = v' ∧ HEq i i' then
          if hlt : i.1 < c v then d v ⟨i.1 + 1, by omega⟩ - d v i else M
        else 0
    | .src, .inV v i => if G.Adj s v.1 ∧ d v i < w s(s, v.1) then M else 0
    | .outV v i, .snk => if G.Adj t v.1 ∧ d v i < w s(t, v.1) then M else 0
    | .outV u i, .inV v j => if G.Adj u.1 v.1 ∧ d u i + d v j < w s(u.1, v.1) then M else 0
    | _, _ => 0

/-- **Polynomial-Domain Max-Flow / Min-Cut Reduction** (Section 6.2, lines 581–593):
using `M = (∑ v, d v (c v)) + 1` as the finite `∞`-capacity sentinel in the vertex-split network
`W = polySplitCap G w s t c d M`:
1. `Cslib.Algorithms.Lean.MaxFlow.IsMaxRealFlow W .src .snk (minRealCutBetween W .src .snk)` holds.
2. A domain-feasible MSPEC solution exists iff `minRealCutBetween W .src .snk < M`.
3. Whenever domain-feasible, `minRealCutBetween W .src .snk` equals the exact minimum total power
   of a domain-feasible MSPEC solution (attained by a domain-feasible `p*`). -/
theorem polyDomain_vertexSplit_maxFlow_minCut [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (w : Sym2 α → ℝ) {s t : α} (hst : s ≠ t) (hnadj : ¬ G.Adj s t)
    (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ)
    (hd0 : ∀ v, d v ⟨0, Nat.succ_pos _⟩ = 0) (hmono : ∀ v, StrictMono (d v)) :
    let M : ℝ := (∑ v : {x : α // x ≠ s ∧ x ≠ t}, d v ⟨c v, Nat.lt_succ_self _⟩) + 1
    let W := polySplitCap G w s t c d M
    let opt := Cslib.WeightedCut.minRealCutBetween W .src .snk
    Cslib.Algorithms.Lean.MaxFlow.IsMaxRealFlow W .src .snk opt ∧
    ((∃ p, IsDomainFeasible G w s t c d p) ↔ opt < M) ∧
    (opt < M →
      ∃ pStar, IsDomainFeasible G w s t c d pStar ∧ totalPower pStar = opt ∧
        ∀ q, IsDomainFeasible G w s t c d q → opt ≤ totalPower q) := by
  classical
  intro M W opt
  have hd_nn (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) : 0 ≤ d v i := by
    rw [← hd0 v]
    exact (hmono v).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ v : {x : α // x ≠ s ∧ x ≠ t}, d v ⟨c v, Nat.lt_succ_self _⟩ :=
      Finset.sum_nonneg fun v _ => hd_nn v _
    linarith
  have hW_nn : ∀ a b, 0 ≤ W a b := by
    intro a b
    cases a <;> cases b <;> dsimp only [W, polySplitCap] <;> try exact le_rfl
    · split_ifs <;> linarith
    · rename_i v i v' i'
      split_ifs with h hlt
      · have hlt' : i < ⟨i.1 + 1, by omega⟩ := Nat.lt_succ_self _
        linarith [hmono v hlt']
      · exact hM_pos.le
      · exact le_rfl
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have hmaxflow : Cslib.Algorithms.Lean.MaxFlow.IsMaxRealFlow W .src .snk opt :=
    Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween hW_nn (fun h => by cases h)
  -- Helper 1: Every finite-cost separator `K` induces an `src`–`snk` edge cut `X` with
  -- `cutWeight W X ≤ polyDomainSepCost d K < M`.
  have hsep_to_cut : ∀ K, IsPolyDomainSep G w s t c d K →
      polyDomainSepCost d K < M ∧ opt ≤ polyDomainSepCost d K := by
    intro K hK
    let H := polyDomainGraph G w s t c d
    -- Bound `polyDomainSepCost d K < M`.
    have hcost_lt : polyDomainSepCost d K < M := by
      have hK_sub : K ⊆ Finset.univ.biUnion fun v : {x : α // x ≠ s ∧ x ≠ t} =>
          (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < c v).image (.copy v) := by
        intro z hz
        cases z with
        | src => exact (hK.1.1 hz).elim
        | snk => exact (hK.1.2.1 hz).elim
        | copy v i =>
          have hlt : i.1 < c v := by
            have hne : i ≠ ⟨c v, Nat.lt_succ_self _⟩ := fun h => hK.2 v (h ▸ hz)
            have : i.1 ≠ c v := fun h => hne (Fin.ext h)
            have := i.2; omega
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩⟩
      have hcost_nn (z : PolyDomainVert α s t c) : 0 ≤ polyDomainCost d z := by
        cases z with
        | src => exact le_rfl
        | snk => exact le_rfl
        | copy v i =>
          dsimp only [polyDomainCost]
          split_ifs with hlt
          · have hlt' : i < ⟨i.1 + 1, by omega⟩ := Nat.lt_succ_self _
            linarith [hmono v hlt']
          · exact le_rfl
      have hle_all : polyDomainSepCost d K ≤
          ∑ v : {x : α // x ≠ s ∧ x ≠ t}, d v ⟨c v, Nat.lt_succ_self _⟩ := by
        calc polyDomainSepCost d K
            ≤ ∑ z ∈ Finset.univ.biUnion (fun v : {x : α // x ≠ s ∧ x ≠ t} =>
                (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < c v).image (.copy v)),
                polyDomainCost d z :=
              Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun z _ _ => hcost_nn z
          _ = ∑ v : {x : α // x ≠ s ∧ x ≠ t},
                ∑ z ∈ (Finset.univ.filter fun i : Fin (c v + 1) => i.1 < c v).image (.copy v),
                  polyDomainCost d z := by
              rw [Finset.sum_biUnion]
              intro v₁ _ v₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro z h1 h2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
              cases heq; exact hne rfl
          _ = ∑ v : {x : α // x ≠ s ∧ x ≠ t}, d v ⟨c v, Nat.lt_succ_self _⟩ := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
                sum_polyDomainCost_prefix d v (c v) le_rfl, hd0 v, sub_zero]
      linarith
    -- Construct the `src`–`snk` cut `X` from reachability in `H - K`.
    let R : Set (PolyDomainVert α s t c) := H.reachAvoiding {.src} (K : Set _)
    have hsrcR : PolyDomainVert.src ∈ R :=
      SimpleGraph.mem_reachAvoiding_of_mem (Set.mem_singleton _) hK.1.1
    have hsnkR : PolyDomainVert.snk ∉ R := by
      have hsep := (SimpleGraph.isVertexSeparator_iff_isSeparator.mp hK.1).2.2
      exact (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.mp hsep) .snk rfl
    let X : Finset (PolySplitNode α s t c) :=
      Finset.univ.filter fun node =>
        match node with
        | .src => True
        | .snk => False
        | .outV v i => PolyDomainVert.copy v i ∈ R
        | .inV v i => PolyDomainVert.copy v i ∈ R ∨
            (PolyDomainVert.copy v i ∈ K ∧ ∃ a ∈ R, H.Adj a (.copy v i))
    have hsrcX : PolySplitNode.src ∈ X := by simp [X]
    have hsnkX : PolySplitNode.snk ∉ X := by simp [X]
    have hcut_le : Cslib.WeightedCut.cutWeight W X ≤ polyDomainSepCost d K := by
      rw [Cslib.WeightedCut.cutWeight]
      -- Every nonzero crossing arc `(a, b)` with `a ∈ X, b ∉ X` has the form
      -- `(.inV v i, .outV v i)` with `.copy v i ∈ K`, contributing `polyDomainCost d (.copy v i)`.
      have hcross_zero (a b : PolySplitNode α s t c) (ha : a ∈ X) (hb : b ∉ X)
          (hne : ∀ v i, ¬ (a = .inV v i ∧ b = .outV v i ∧ PolyDomainVert.copy v i ∈ K)) :
          W a b = 0 := by
        cases a <;> cases b <;> try rfl
        · -- `src → inV v i`
          rename_i v i
          dsimp only [W, polySplitCap]
          split_ifs with hadj
          · exfalso
            have hH : H.Adj .src (.copy v i) := hadj
            by_cases hiK : PolyDomainVert.copy v i ∈ K
            · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hiK, .src, hsrcR, hH⟩⟩)
            · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl (SimpleGraph.mem_reachAvoiding_of_adj hsrcR hH hiK)⟩)
          · rfl
        · -- `inV v i → outV v' i'`
          rename_i v i v' i'
          dsimp only [W, polySplitCap]
          by_cases heq : v = v' ∧ HEq i i'
          · rcases heq with ⟨rfl, hi⟩
            cases eq_of_heq hi
            exfalso
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' : PolyDomainVert.copy v i ∉ R := fun h =>
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rcases ha' with hR | ⟨hK', _⟩
            · exact hb' hR
            · exact hne v i ⟨rfl, rfl, hK'⟩
          · simp [heq]
        · -- `outV v i → snk`
          rename_i v i
          dsimp only [W, polySplitCap]
          split_ifs with hadj
          · exfalso
            have hR : PolyDomainVert.copy v i ∈ R := (Finset.mem_filter.mp ha).2
            have hH : H.Adj (.copy v i) .snk := hadj
            exact hsnkR (SimpleGraph.mem_reachAvoiding_of_adj hR hH hK.1.2.1)
          · rfl
        · -- `outV u i → inV v j`
          rename_i u i v j
          dsimp only [W, polySplitCap]
          split_ifs with hadj
          · exfalso
            have hR : PolyDomainVert.copy u i ∈ R := (Finset.mem_filter.mp ha).2
            have hH : H.Adj (.copy u i) (.copy v j) := hadj
            by_cases hjK : PolyDomainVert.copy v j ∈ K
            · exact hb (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Or.inr ⟨hjK, .copy u i, hR, hH⟩⟩)
            · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl (SimpleGraph.mem_reachAvoiding_of_adj hR hH hjK)⟩)
          · rfl
      let g : PolySplitNode α s t c → ℝ := fun a =>
        match a with
        | .inV v i => if PolyDomainVert.copy v i ∈ K then polyDomainCost d (.copy v i) else 0
        | _ => 0
      have hterm (a : PolySplitNode α s t c) (ha : a ∈ X) :
          ∑ b ∈ Finset.univ \ X, W a b ≤ g a := by
        cases a with
        | src =>
          exact (Finset.sum_eq_zero fun b hb =>
            hcross_zero .src b ha (Finset.mem_sdiff.mp hb).2 fun _ _ h => by cases h.1).le
        | snk =>
          exact (Finset.sum_eq_zero fun b hb =>
            hcross_zero .snk b ha (Finset.mem_sdiff.mp hb).2 fun _ _ h => by cases h.1).le
        | outV u i =>
          exact (Finset.sum_eq_zero fun b hb =>
            hcross_zero (.outV u i) b ha (Finset.mem_sdiff.mp hb).2 fun _ _ h => by cases h.1).le
        | inV v i =>
          dsimp only [g]
          by_cases hiK : PolyDomainVert.copy v i ∈ K
          · simp only [hiK, ↓reduceIte]
            by_cases hout : PolySplitNode.outV v i ∈ Finset.univ \ X
            · rw [Finset.sum_eq_single (PolySplitNode.outV v i)]
              · have hlt : i.1 < c v := by
                  have hne : i ≠ ⟨c v, Nat.lt_succ_self _⟩ := fun h => hK.2 v (h ▸ hiK)
                  have : i.1 ≠ c v := fun h => hne (Fin.ext h)
                  have := i.2; omega
                simp [W, polySplitCap, polyDomainCost, hlt]
              · intro b hb hne
                exact hcross_zero (.inV v i) b ha (Finset.mem_sdiff.mp hb).2 fun v' i' h => by
                  rcases h with ⟨h1, h2, _⟩
                  cases h1; exact hne h2
              · intro h; exact (h hout).elim
            · have hzero : ∑ b ∈ Finset.univ \ X, W (.inV v i) b = 0 :=
                Finset.sum_eq_zero fun b hb =>
                  hcross_zero (.inV v i) b ha (Finset.mem_sdiff.mp hb).2 fun v' i' h => by
                    rcases h with ⟨h1, rfl, _⟩; cases h1; exact hout hb
              rw [hzero]
              dsimp only [polyDomainCost]
              split_ifs with hlt
              · have hlt' : i < ⟨i.1 + 1, by omega⟩ := Nat.lt_succ_self _
                linarith [hmono v hlt']
              · exact le_rfl
          · simp only [hiK, ↓reduceIte]
            exact (Finset.sum_eq_zero fun b hb =>
              hcross_zero (.inV v i) b ha (Finset.mem_sdiff.mp hb).2 fun v' i' h => by
                rcases h with ⟨h1, _, hmem⟩; cases h1; exact hiK hmem).le
      have hg_nn (a : PolySplitNode α s t c) : 0 ≤ g a := by
        cases a with
        | src => exact le_rfl
        | snk => exact le_rfl
        | outV _ _ => exact le_rfl
        | inV v i =>
          dsimp only [g]
          split_ifs
          · dsimp only [polyDomainCost]
            split_ifs with hlt
            · have hlt' : i < ⟨i.1 + 1, by omega⟩ := Nat.lt_succ_self _
              linarith [hmono v hlt']
            · exact le_rfl
          · exact le_rfl
      calc ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, W a b
          ≤ ∑ a ∈ X, g a := Finset.sum_le_sum fun a ha => hterm a ha
        _ ≤ ∑ a : PolySplitNode α s t c, g a :=
            Finset.sum_le_univ_sum_of_nonneg hg_nn
        _ = polyDomainSepCost d K := by
            let emb : PolyDomainVert α s t c → PolySplitNode α s t c := fun z =>
              match z with
              | .src => .src
              | .snk => .snk
              | .copy v i => .inV v i
            rw [polyDomainSepCost]
            have hsum_emb : ∑ z ∈ K, polyDomainCost d z = ∑ a ∈ K.image emb, g a := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun z hz => ?_
                cases z with
                | src => exact (hK.1.1 hz).elim
                | snk => exact (hK.1.2.1 hz).elim
                | copy v i => simp [emb, g, hz]
              · intro z₁ _ z₂ _ h
                cases z₁ <;> cases z₂ <;> cases h <;> rfl
            rw [hsum_emb]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            cases a with
            | src => rfl
            | snk => rfl
            | outV _ _ => rfl
            | inV v i =>
              have hiK : PolyDomainVert.copy v i ∉ K := fun h =>
                ha (Finset.mem_image.mpr ⟨.copy v i, h, rfl⟩)
              simp [g, hiK]
    exact ⟨hcost_lt, (Cslib.WeightedCut.minRealCutBetween_le_cutWeight W hsrcX hsnkX).trans hcut_le⟩
  -- Helper 2: Every `src`–`snk` edge cut `X` with `cutWeight W X < M` yields a finite-cost
  -- separator `K` with `polyDomainSepCost d K ≤ cutWeight W X`.
  have hcut_to_sep : ∀ X : Finset (PolySplitNode α s t c),
      .src ∈ X → .snk ∉ X → Cslib.WeightedCut.cutWeight W X < M →
      ∃ K, IsPolyDomainSep G w s t c d K ∧
        polyDomainSepCost d K ≤ Cslib.WeightedCut.cutWeight W X := by
    intro X hsrcX hsnkX hltM
    have hno_M : ∀ a ∈ X, ∀ b ∉ X, W a b < M := by
      intro a ha b hb
      have hle : W a b ≤ Cslib.WeightedCut.cutWeight W X := by
        rw [Cslib.WeightedCut.cutWeight]
        calc W a b ≤ ∑ v ∈ Finset.univ \ X, W a v :=
              Finset.single_le_sum (fun v _ => hW_nn a v)
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
          _ ≤ ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, W u v :=
              Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hW_nn u v) ha
      linarith
    let K : Finset (PolyDomainVert α s t c) :=
      Finset.univ.filter fun z =>
        match z with
        | .src => False
        | .snk => False
        | .copy v i => PolySplitNode.inV v i ∈ X ∧ PolySplitNode.outV v i ∉ X
    have hno_last (v : {x : α // x ≠ s ∧ x ≠ t}) :
        .copy v ⟨c v, Nat.lt_succ_self _⟩ ∉ K := by
      intro hmem
      obtain ⟨hin, hout⟩ := (Finset.mem_filter.mp hmem).2
      have hlt := hno_M (.inV v ⟨c v, Nat.lt_succ_self _⟩) hin
        (.outV v ⟨c v, Nat.lt_succ_self _⟩) hout
      simp [W, polySplitCap] at hlt
    have hsep : (polyDomainGraph G w s t c d).IsVertexSeparator .src .snk K := by
      rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
      refine ⟨by simp [K], by simp [K], fun walk => ?_⟩
      by_contra hnone
      push Not at hnone
      let P (z : PolyDomainVert α s t c) : Prop :=
        match z with
        | .src => True
        | .snk => False
        | .copy v i => PolySplitNode.outV v i ∈ X
      have hstep : ∀ {a b : PolyDomainVert α s t c},
          (polyDomainGraph G w s t c d).Adj a b → P a → b ∉ K → P b := by
        intro a b hab hPa hbK
        cases a <;> cases b
        · exact hab.elim
        · exact hab.elim
        · rename_i v j
          have hin : PolySplitNode.inV v j ∈ X := by
            by_contra hnot
            have hlt := hno_M .src hsrcX (.inV v j) hnot
            simp [W, polySplitCap, hab.1, hab.2] at hlt
          by_contra hout
          exact hbK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hout⟩)
        · exact hab.elim
        · exact hab.elim
        · exact hPa.elim
        · exact trivial
        · rename_i u i
          have hlt := hno_M (.outV u i) hPa .snk hsnkX
          simp [W, polySplitCap, hab.1, hab.2] at hlt
        · rename_i u i v j
          have hin : PolySplitNode.inV v j ∈ X := by
            by_contra hnot
            have hlt := hno_M (.outV u i) hPa (.inV v j) hnot
            simp [W, polySplitCap, hab.1, hab.2] at hlt
          by_contra hout
          exact hbK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hout⟩)
      suffices ∀ {a b : PolyDomainVert α s t c} (w' : (polyDomainGraph G w s t c d).Walk a b),
          P a → (∀ x ∈ w'.support, x ∉ K) → P b from this walk trivial hnone
      intro a b w'
      induction w' with
      | nil => intro hPa _; exact hPa
      | @cons x y z hxy rest ih =>
        intro hPx hsupp
        have hPy := hstep hxy hPx (hsupp y (List.mem_cons_of_mem x rest.start_mem_support))
        exact ih hPy fun u hu => hsupp u (List.mem_cons_of_mem x hu)
    have hcost_le : polyDomainSepCost d K ≤ Cslib.WeightedCut.cutWeight W X := by
      rw [Cslib.WeightedCut.cutWeight, polyDomainSepCost]
      let emb : PolyDomainVert α s t c → PolySplitNode α s t c := fun z =>
        match z with
        | .src => .src
        | .snk => .snk
        | .copy v i => .inV v i
      have hsub : K.image emb ⊆ X := by
        intro a ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
        cases z with
        | src => simp [K] at hz
        | snk => simp [K] at hz
        | copy v i => exact (Finset.mem_filter.mp hz).2.1
      have hsum_le : ∑ z ∈ K, polyDomainCost d z ≤
          ∑ a ∈ K.image emb, ∑ b ∈ Finset.univ \ X, W a b := by
        rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun z hz => ?_
          cases z with
          | src => simp [K] at hz
          | snk => simp [K] at hz
          | copy v i =>
            obtain ⟨_, hout⟩ := (Finset.mem_filter.mp hz).2
            have hlt : i.1 < c v := by
              have hne : i ≠ ⟨c v, Nat.lt_succ_self _⟩ := fun h => hno_last v (h ▸ hz)
              have : i.1 ≠ c v := fun h => hne (Fin.ext h)
              have := i.2; omega
            have hW_eq : W (.inV v i) (.outV v i) = polyDomainCost d (.copy v i) := by
              simp [W, polySplitCap, polyDomainCost, hlt]
            rw [← hW_eq]
            exact Finset.single_le_sum (fun b _ => hW_nn _ b)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩)
        · intro z₁ _ z₂ _ h
          cases z₁ <;> cases z₂ <;> cases h <;> rfl
      exact hsum_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun u _ _ => Finset.sum_nonneg fun v _ => hW_nn u v)
    exact ⟨K, ⟨hsep, hno_last⟩, hcost_le⟩
  obtain ⟨hdir1, hdir2⟩ := polyDomain_equiv_minCostSep (G := G) (w := w) hst hnadj hd0 hmono
  refine ⟨hmaxflow, ?_, ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      obtain ⟨K, hK, _⟩ := hdir1 p hp
      obtain ⟨hlt, hle⟩ := hsep_to_cut K hK
      linarith
    · intro hltM
      have hne_st : (PolySplitNode.src : PolySplitNode α s t c) ≠ .snk := fun h => by cases h
      obtain ⟨X, hsrcX, hsnkX, hXeq⟩ :=
        Cslib.WeightedCut.exists_cutWeight_eq_minRealCutBetween W hne_st
      obtain ⟨K, hK, _⟩ := hcut_to_sep X hsrcX hsnkX (hXeq.symm ▸ hltM)
      let validSeps : Finset (Finset (PolyDomainVert α s t c)) :=
        Finset.univ.filter fun K' => IsPolyDomainSep G w s t c d K'
      have hne : validSeps.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
      obtain ⟨KStar, hKStar_mem, hKStar_min⟩ :=
        validSeps.exists_min_image (polyDomainSepCost d) hne
      have hKStar_sep := (Finset.mem_filter.mp hKStar_mem).2
      have hKStar_opt : ∀ K', IsPolyDomainSep G w s t c d K' →
          polyDomainSepCost d KStar ≤ polyDomainSepCost d K' :=
        fun K' hK' => hKStar_min K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
      exact ⟨polyDomainPowerOfCut s t c d KStar, (hdir2 KStar hKStar_sep hKStar_opt).1⟩
  · intro hltM
    have hne_st : (PolySplitNode.src : PolySplitNode α s t c) ≠ .snk := fun h => by cases h
    obtain ⟨X, hsrcX, hsnkX, hXeq⟩ :=
      Cslib.WeightedCut.exists_cutWeight_eq_minRealCutBetween W hne_st
    obtain ⟨K, hK, hKcost⟩ := hcut_to_sep X hsrcX hsnkX (hXeq.symm ▸ hltM)
    let validSeps : Finset (Finset (PolyDomainVert α s t c)) :=
      Finset.univ.filter fun K' => IsPolyDomainSep G w s t c d K'
    have hne : validSeps.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
    obtain ⟨KStar, hKStar_mem, hKStar_min⟩ :=
      validSeps.exists_min_image (polyDomainSepCost d) hne
    have hKStar_sep := (Finset.mem_filter.mp hKStar_mem).2
    have hKStar_opt : ∀ K', IsPolyDomainSep G w s t c d K' →
        polyDomainSepCost d KStar ≤ polyDomainSepCost d K' :=
      fun K' hK' => hKStar_min K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
    obtain ⟨hp_dom, hp_tot, hp_opt⟩ := hdir2 KStar hKStar_sep hKStar_opt
    have hopt_eq : polyDomainSepCost d KStar = opt := by
      apply le_antisymm
      · exact (hKStar_opt K hK).trans (hKcost.trans_eq hXeq)
      · exact (hsep_to_cut KStar hKStar_sep).2
    refine ⟨polyDomainPowerOfCut s t c d KStar, hp_dom, hp_tot.trans hopt_eq, fun q hq => ?_⟩
    rw [← hopt_eq, ← hp_tot]
    exact hp_opt q hq

end PolynomialDomain

end Papers.arxiv_1806_04742
