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
public import Papers.arxiv_1806_04742.BarrierCoverage
public import Papers.arxiv_1806_04742.Discretization
public import Papers.arxiv_1806_04742.FPTAS
public import Papers.arxiv_1806_04742.Variations
public import Papers.arxiv_1806_04742.VertexCosts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster FPTAS via Discrete 2-Approximation and Non-Vacuity Witnesses

This module formalizes Section 7 (`main.tex:618–662`) of Sergio Cabello, Kshitij Jain,
Anna Lubiw, and Debajyoti Mondal, *Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`), together
with concrete non-degenerate joint non-vacuity witnesses for the main theorems:

* **Discrete MSPEC (`discreteDomain`, `IsDiscreteFeasible`, `discreteMspecOpt`)**:
  - `card_discreteDomain_le` and `sum_card_discreteDomain_le`: `|D^v| ≤ deg(v) + 1` and
    `∑_{v ∈ V} |D^v| ≤ 2 * m + n`, certifying polynomial-domain solvability in `O(m³ / log m)`
    via Section 6.2 (`polyDomain_vertexSplit_maxFlow_minCut`).
  - `exists_isDiscreteOptimal`: finite attainment of `Z = discreteMspecOpt G w s t`.
* **Theorem 6 (`theorem_two_approx`, Panigrahi 2011, `main.tex:637–647`) & Equation (3)
  (`main.tex:652–655`)**: `OPT ≤ Z ≤ 2 * OPT` (equivalently `Z / 2 ≤ OPT ≤ Z`).
* **Formalization Note Counterexample (`fast_fptas_literal_infeasible_counterexample`)**: proves
  that with the literal Section 7 copy count `c = ⌈2n / ε⌉₊` (`main.tex:659`), Algorithm 2 outputs
  an infeasible power assignment on `literalCopyCounterexampleGraph` (`Z = OPT = 2`, `n = 2`) for
  every `m ≥ 1` and `ε = 4 / (4 * m + 1) ∈ (0, 1)` (and remains infeasible at `⌈2n / ε⌉₊ + n - 1`).
* **Repaired Faster FPTAS (`fastFptasCopies`, `mspecFastFPTAS`, `theorem_fast_fptas`)**: using
  `c = ⌈2n / ε⌉₊ + n` and `α = ε Z / (2n)`, proves unconditional feasibility, `(1 + ε)`-optimality,
  `|V'| = n * c + 2`, `|E'| ≤ m * c²`, and the `O(n³ m ε^{-2.5})` Dinitz bound.
* **Joint Non-Vacuity Witnesses (`mspec_nontrivial_joint_witness`,
  `barrier_coverage_nontrivial_witness`)**: concrete non-degenerate graph and geometric sensor
  instances satisfying all hypotheses of the headline theorems with positive optima.
-/

public section

namespace Papers.arxiv_1806_04742

section DiscreteMSPEC

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Discrete allowed power domain `D^v = {0} ∪ {w s(u, v) | G.Adj u v}` at vertex `v`
(Section 7, lines 629 and 646). -/
noncomputable def discreteDomain (G : SimpleGraph α) (w : Sym2 α → ℝ) (v : α) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.univ.filter fun u => G.Adj u v).image fun u => w s(u, v))

omit [DecidableEq α] in
/-- At each vertex `v`, the discrete domain has size at most `G.degree v + 1` (line 631). -/
theorem card_discreteDomain_le (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ) (v : α) :
    (discreteDomain G w v).card ≤ G.degree v + 1 := by
  unfold discreteDomain
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right Finset.card_image_le 1).trans ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Nat.add_le_add_right (le_of_eq ?_) 1
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

/-- Total discrete domain size across all internal vertices is bounded by `2 * |E| + n`
(Section 7, line 633: `∑_v |D^v| = O(m + n)`). -/
theorem sum_card_discreteDomain_le (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ)
    (s t : α) :
    ∑ v ∈ internalVerts s t, (discreteDomain G w v).card ≤
      2 * G.edgeFinset.card + numInternal s t := by
  have h1 : ∑ v ∈ internalVerts s t, (discreteDomain G w v).card ≤
      ∑ v ∈ internalVerts s t, (G.degree v + 1) :=
    Finset.sum_le_sum fun v _ => card_discreteDomain_le G w v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← numInternal_eq_card] at h1
  have h2 : ∑ v ∈ internalVerts s t, G.degree v ≤ ∑ v : α, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

/-- A power assignment belongs to Discrete MSPEC if it is a valid MSPEC power assignment and every
vertex receives either `0` or the weight of one of its incident edges (lines 629, 646). -/
def IsDiscretePowerAssignment (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ) : Prop :=
  IsPowerAssignment s t p ∧ ∀ v, p v = 0 ∨ ∃ u, G.Adj u v ∧ p v = w s(u, v)

omit [Fintype α] [DecidableEq α] in
/-- Characterization of `IsDiscretePowerAssignment`. -/
theorem isDiscretePowerAssignment_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {p : α → ℝ} :
    IsDiscretePowerAssignment G w s t p ↔
      IsPowerAssignment s t p ∧ ∀ v, p v = 0 ∨ ∃ u, G.Adj u v ∧ p v = w s(u, v) :=
  Iff.rfl

/-- Feasibility for Discrete MSPEC. -/
def IsDiscreteFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ) : Prop :=
  IsFeasible G w s t p ∧ IsDiscretePowerAssignment G w s t p

omit [Fintype α] [DecidableEq α] in
/-- Characterization of `IsDiscreteFeasible`. -/
theorem isDiscreteFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ} :
    IsDiscreteFeasible G w s t p ↔
      IsFeasible G w s t p ∧ IsPowerAssignment s t p ∧
        ∀ v, p v = 0 ∨ ∃ u, G.Adj u v ∧ p v = w s(u, v) :=
  Iff.rfl

/-- Optimal objective value `Z` of Discrete MSPEC (Section 7, line 650). -/
noncomputable def discreteMspecOpt (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) : ℝ :=
  sInf {x : ℝ | ∃ p : α → ℝ, IsDiscreteFeasible G w s t p ∧ totalPower p = x}

omit [DecidableEq α] in
/-- Equivalence between `p v ∈ discreteDomain G w v` and the discrete power condition. -/
private theorem mem_discreteDomain_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {v : α} {x : ℝ} :
    x ∈ discreteDomain G w v ↔ x = 0 ∨ ∃ u, G.Adj u v ∧ w s(u, v) = x := by
  classical
  simp [discreteDomain]

omit [DecidableEq α] in
/-- Attainment of `Z = discreteMspecOpt G w s t` over the finite discrete search space. -/
theorem exists_isDiscreteOptimal {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) :
    ∃ pZ : α → ℝ, IsDiscreteFeasible G w s t pZ ∧
      totalPower pZ = discreteMspecOpt G w s t ∧
      ∀ q, IsDiscreteFeasible G w s t q → totalPower pZ ≤ totalPower q := by
  classical
  -- Show there exists at least one discrete-feasible solution (assigning each internal vertex the
  -- maximum weight among its incident edges, or `0` if isolated).
  have hdom_ne (v : α) : (discreteDomain G w v).Nonempty :=
    ⟨0, mem_discreteDomain_iff.mpr (Or.inl rfl)⟩
  let pMax : α → ℝ := fun v => if v = s ∨ v = t then 0 else (discreteDomain G w v).max' (hdom_ne v)
  have hpMax_nn (v : α) : 0 ≤ pMax v := by
    dsimp only [pMax]
    split_ifs
    · exact le_rfl
    · exact Finset.le_max' _ 0 (mem_discreteDomain_iff.mpr (Or.inl rfl))
  have hpMax_pa : IsPowerAssignment s t pMax :=
    isPowerAssignment_iff.mpr ⟨hpMax_nn, by simp [pMax], by simp [pMax]⟩
  have hpMax_disc : IsDiscretePowerAssignment G w s t pMax := by
    refine ⟨hpMax_pa, fun v => ?_⟩
    dsimp only [pMax]
    split_ifs
    · left; rfl
    · have hmem := Finset.max'_mem (discreteDomain G w v) (hdom_ne v)
      rcases mem_discreteDomain_iff.mp hmem with h0 | ⟨u, huv, heq⟩
      · left; exact h0
      · right; exact ⟨u, huv, heq.symm⟩
  have hpMax_feas : IsFeasible G w s t pMax := by
    refine isFeasible_iff.mpr ⟨hpMax_pa, fun ⟨walk⟩ => ?_⟩
    cases walk with
    | nil => exact hst rfl
    | @cons _ b _ hsb _ =>
      rw [residualGraph_adj] at hsb
      have hbs : b ≠ s := (G.ne_of_adj hsb.1).symm
      have hbt : b ≠ t := fun h => hnadj (h ▸ hsb.1)
      have hmem : w s(s, b) ∈ discreteDomain G w b :=
        mem_discreteDomain_iff.mpr (Or.inr ⟨s, hsb.1, rfl⟩)
      have hle : w s(s, b) ≤ pMax b := by
        simp only [pMax, hbs, hbt, or_self, ↓reduceIte]
        exact Finset.le_max' _ _ hmem
      linarith [hpMax_pa.at_s, hsb.2]
  -- Enumerate all discrete-feasible functions in the finite Pi finset
  -- `Fintype.piFinset (discreteDomain G w)`.
  let AllPi : Finset (α → ℝ) := Fintype.piFinset fun v => discreteDomain G w v
  let FeasPi : Finset (α → ℝ) := AllPi.filter fun p => IsDiscreteFeasible G w s t p
  have hpMax_mem : pMax ∈ FeasPi := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_, hpMax_feas, hpMax_disc⟩
    rcases hpMax_disc.2 v with h0 | ⟨u, huv, heq⟩
    · exact mem_discreteDomain_iff.mpr (Or.inl h0)
    · exact mem_discreteDomain_iff.mpr (Or.inr ⟨u, huv, heq.symm⟩)
  obtain ⟨pZ, hpZ_mem, hpZ_min⟩ := FeasPi.exists_min_image totalPower ⟨pMax, hpMax_mem⟩
  have hpZ_feas : IsDiscreteFeasible G w s t pZ := (Finset.mem_filter.mp hpZ_mem).2
  have hpZ_opt : ∀ q, IsDiscreteFeasible G w s t q → totalPower pZ ≤ totalPower q := by
    intro q hq
    refine hpZ_min q (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_, hq⟩)
    rcases hq.2.2 v with h0 | ⟨u, huv, heq⟩
    · exact mem_discreteDomain_iff.mpr (Or.inl h0)
    · exact mem_discreteDomain_iff.mpr (Or.inr ⟨u, huv, heq.symm⟩)
  have hval : totalPower pZ = discreteMspecOpt G w s t := by
    apply le_antisymm
    · refine le_csInf ⟨totalPower pZ, pZ, hpZ_feas, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hpZ_opt q hq
    · exact csInf_le ⟨totalPower pZ, fun _ ⟨q, hq, hx⟩ => hx ▸ hpZ_opt q hq⟩ ⟨pZ, hpZ_feas, rfl⟩
  have _ := hw
  exact ⟨pZ, hpZ_feas, hval, hpZ_opt⟩

/-- **Polynomial-domain embedding of Discrete MSPEC** (Section 7, line 633): sorting each vertex's
non-negative `discreteDomain G w v` yields strictly increasing domains `d v : Fin (c v + 1) → ℝ`
with `d v 0 = 0`, `∑ v, (c v + 1) ≤ 2 * m + n`, and exact equivalence
`IsDiscreteFeasible G w s t p ↔ IsDomainFeasible G w s t c d p` (hence solvable via Section 6.2
`polyDomain_vertexSplit_maxFlow_minCut`). -/
theorem discrete_is_polyDomain (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ)
    (hw : ∀ e, 0 ≤ w e) (s t : α) :
    ∃ (c : {x : α // x ≠ s ∧ x ≠ t} → ℕ) (d : ∀ v, Fin (c v + 1) → ℝ),
      (∀ v, d v ⟨0, Nat.succ_pos _⟩ = 0) ∧
      (∀ v, StrictMono (d v)) ∧
      (∑ v : {x : α // x ≠ s ∧ x ≠ t}, (c v + 1)) ≤ 2 * G.edgeFinset.card + numInternal s t ∧
      ∀ p, IsDiscreteFeasible G w s t p ↔ IsDomainFeasible G w s t c d p := by
  classical
  have h0_mem (v : {x : α // x ≠ s ∧ x ≠ t}) : (0 : ℝ) ∈ discreteDomain G w v.1 :=
    mem_discreteDomain_iff.mpr (Or.inl rfl)
  have hpos_card (v : {x : α // x ≠ s ∧ x ≠ t}) : 0 < (discreteDomain G w v.1).card :=
    Finset.card_pos.mpr ⟨0, h0_mem v⟩
  let c (v : {x : α // x ≠ s ∧ x ≠ t}) : ℕ := (discreteDomain G w v.1).card - 1
  have hc_succ (v : {x : α // x ≠ s ∧ x ≠ t}) : c v + 1 = (discreteDomain G w v.1).card := by
    dsimp only [c]; have := hpos_card v; omega
  let emb (v : {x : α // x ≠ s ∧ x ≠ t}) : Fin (c v + 1) ≃o discreteDomain G w v.1 :=
    (Finset.orderIsoOfFin (discreteDomain G w v.1) (hc_succ v).symm)
  let d (v : {x : α // x ≠ s ∧ x ≠ t}) (i : Fin (c v + 1)) : ℝ := (emb v i).1
  have hdom_nn (v : {x : α // x ≠ s ∧ x ≠ t}) : ∀ x ∈ discreteDomain G w v.1, 0 ≤ x := by
    intro x hx
    rcases mem_discreteDomain_iff.mp hx with rfl | ⟨u, _, rfl⟩
    · exact le_rfl
    · exact hw _
  have hd0 (v : {x : α // x ≠ s ∧ x ≠ t}) : d v ⟨0, Nat.succ_pos _⟩ = 0 := by
    apply le_antisymm
    · let i0 : Fin (c v + 1) := (emb v).symm ⟨0, h0_mem v⟩
      have hle : (⟨0, Nat.succ_pos _⟩ : Fin (c v + 1)) ≤ i0 := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have hmono_le := (emb v).monotone hle
      have hval : ((emb v) ⟨0, Nat.succ_pos _⟩ : ℝ) ≤ ((emb v) i0 : ℝ) :=
        Subtype.coe_le_coe.mpr hmono_le
      simpa [d, i0] using hval
    · exact hdom_nn v _ (emb v ⟨0, Nat.succ_pos _⟩).2
  have hmono (v : {x : α // x ≠ s ∧ x ≠ t}) : StrictMono (d v) := fun i j hij =>
    (emb v).strictMono hij
  have hsum_le : (∑ v : {x : α // x ≠ s ∧ x ≠ t}, (c v + 1)) ≤
      2 * G.edgeFinset.card + numInternal s t := by
    calc (∑ v : {x : α // x ≠ s ∧ x ≠ t}, (c v + 1))
        = ∑ v : {x : α // x ≠ s ∧ x ≠ t}, (discreteDomain G w v.1).card :=
          Finset.sum_congr rfl fun v _ => hc_succ v
      _ = ∑ v ∈ internalVerts s t, (discreteDomain G w v).card :=
          Finset.sum_nbij (fun v => v.1) (fun v _ => mem_internalVerts.mpr v.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, mem_internalVerts.mp hx⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
      _ ≤ 2 * G.edgeFinset.card + numInternal s t := sum_card_discreteDomain_le G w s t
  refine ⟨c, d, hd0, hmono, hsum_le, fun p => ?_⟩
  rw [isDiscreteFeasible_iff, isDomainFeasible_iff]
  constructor
  · rintro ⟨hfeas, _, hdisc⟩
    refine ⟨hfeas, fun v => ?_⟩
    have hmem : p v.1 ∈ discreteDomain G w v.1 := by
      rcases hdisc v.1 with h0 | ⟨u, huv, heq⟩
      · exact mem_discreteDomain_iff.mpr (Or.inl h0)
      · exact mem_discreteDomain_iff.mpr (Or.inr ⟨u, huv, heq.symm⟩)
    refine ⟨(emb v).symm ⟨p v.1, hmem⟩, ?_⟩
    simp [d]
  · rintro ⟨hfeas, hdom⟩
    refine ⟨hfeas, hfeas.power, fun v => ?_⟩
    by_cases hvs : v = s
    · subst hvs; left; exact hfeas.power.at_s
    · by_cases hvt : v = t
      · subst hvt; left; exact hfeas.power.at_t
      · obtain ⟨i, hi⟩ := hdom ⟨v, hvs, hvt⟩
        have hmem : p v ∈ discreteDomain G w v := hi ▸ (emb ⟨v, hvs, hvt⟩ i).2
        rcases mem_discreteDomain_iff.mp hmem with h0 | ⟨u, huv, heq⟩
        · left; exact h0
        · right; exact ⟨u, huv, heq.symm⟩

omit [DecidableEq α] in
/-- **Theorem 6 (Section 7, Panigrahi 2011, `main.tex:637–647`) & Equation (3)
(`main.tex:652–655`)**:
Discrete MSPEC is a 2-approximation for MSPEC:
`mspecOpt G w s t ≤ discreteMspecOpt G w s t ≤ 2 * mspecOpt G w s t`, equivalently
`discreteMspecOpt G w s t / 2 ≤ mspecOpt G w s t ≤ discreteMspecOpt G w s t`. -/
theorem theorem_two_approx {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) :
    mspecOpt G w s t ≤ discreteMspecOpt G w s t ∧
    discreteMspecOpt G w s t ≤ 2 * mspecOpt G w s t ∧
    discreteMspecOpt G w s t / 2 ≤ mspecOpt G w s t := by
  classical
  obtain ⟨pZ, hpZ_feas, hpZ_eq, hpZ_opt⟩ := exists_isDiscreteOptimal (G := G) (w := w) hst hnadj hw
  have hopt_le_Z : mspecOpt G w s t ≤ discreteMspecOpt G w s t := by
    rw [← hpZ_eq]
    exact mspecOpt_le_totalPower hpZ_feas.1
  obtain ⟨pOpt, hpOpt, hpOpt_eq⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
  obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hpOpt.feasible.power).mp hpOpt.feasible
  let C : Finset (α × α) := (S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2
  -- For each crossing edge `(u, v) ∈ C`, pick the internal endpoint of larger `pOpt` value.
  let selectEnd (u v : α) : α :=
    if u = s then v
    else if v = t then u
    else if pOpt v ≤ pOpt u then u
    else v
  have hsel_props : ∀ e ∈ C,
      (selectEnd e.1 e.2 = e.1 ∨ selectEnd e.1 e.2 = e.2) ∧
      selectEnd e.1 e.2 ≠ s ∧ selectEnd e.1 e.2 ≠ t ∧
      w s(e.1, e.2) ≤ 2 * pOpt (selectEnd e.1 e.2) := by
    intro ⟨u, v⟩ he
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at he
    obtain ⟨⟨huS, hvS⟩, huv⟩ := he
    have hut : u ≠ t := fun h => ht (h ▸ huS)
    have hvs : v ≠ s := fun h => hvS (h ▸ hs)
    have hcov : w s(u, v) ≤ pOpt u + pOpt v := hcut u huS v hvS huv
    dsimp only [selectEnd]
    by_cases hus : u = s
    · subst hus
      have hvt : v ≠ t := fun h => hnadj (h ▸ huv)
      simp only [↓reduceIte]
      exact ⟨Or.inr trivial, hvs, hvt,
        by linarith [hpOpt.feasible.power.at_s, hpOpt.feasible.power.nonneg v]⟩
    · by_cases hvt : v = t
      · subst hvt
        simp only [hus, ↓reduceIte]
        exact ⟨Or.inl trivial, hus, hut,
          by linarith [hpOpt.feasible.power.at_t, hpOpt.feasible.power.nonneg u]⟩
      · simp only [hus, hvt, ↓reduceIte]
        by_cases hle : pOpt v ≤ pOpt u
        · simp only [hle, ↓reduceIte]
          exact ⟨Or.inl trivial, hus, hut, by linarith⟩
        · simp only [hle, ↓reduceIte]
          exact ⟨Or.inr trivial, hvs, hvt, by linarith⟩
  let selWeights (v : α) : Finset ℝ :=
    (C.filter fun e => selectEnd e.1 e.2 = v).image fun e => w s(e.1, e.2)
  let pDisc : α → ℝ := fun v =>
    if h : (selWeights v).Nonempty then (selWeights v).max' h else 0
  have hpDisc_le_two (v : α) : pDisc v ≤ 2 * pOpt v := by
    dsimp only [pDisc]
    split_ifs with hne
    · obtain ⟨e, he_f, heq⟩ := Finset.mem_image.mp (Finset.max'_mem (selWeights v) hne)
      obtain ⟨heC, hsel⟩ := Finset.mem_filter.mp he_f
      rw [← heq, ← hsel]
      exact (hsel_props e heC).2.2.2
    · linarith [hpOpt.feasible.power.nonneg v]
  have hpDisc_nn (v : α) : 0 ≤ pDisc v := by
    dsimp only [pDisc]
    split_ifs with hne
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp (Finset.max'_mem (selWeights v) hne)
      rw [← heq]; exact hw _
    · exact le_rfl
  have hpDisc_s : pDisc s = 0 := by
    dsimp only [pDisc]
    split_ifs with hne
    · exfalso
      obtain ⟨_, he_f, _⟩ := Finset.mem_image.mp (Finset.max'_mem (selWeights s) hne)
      obtain ⟨heC, hsel⟩ := Finset.mem_filter.mp he_f
      exact (hsel_props _ heC).2.1 hsel
    · rfl
  have hpDisc_t : pDisc t = 0 := by
    dsimp only [pDisc]
    split_ifs with hne
    · exfalso
      obtain ⟨_, he_f, _⟩ := Finset.mem_image.mp (Finset.max'_mem (selWeights t) hne)
      obtain ⟨heC, hsel⟩ := Finset.mem_filter.mp he_f
      exact (hsel_props _ heC).2.2.1 hsel
    · rfl
  have hpDisc_pa : IsPowerAssignment s t pDisc :=
    isPowerAssignment_iff.mpr ⟨hpDisc_nn, hpDisc_s, hpDisc_t⟩
  have hpDisc_discrete : IsDiscretePowerAssignment G w s t pDisc := by
    refine ⟨hpDisc_pa, fun v => ?_⟩
    dsimp only [pDisc]
    split_ifs with hne
    · right
      obtain ⟨⟨a, b⟩, he_f, heq⟩ := Finset.mem_image.mp (Finset.max'_mem (selWeights v) hne)
      obtain ⟨heC, hsel⟩ := Finset.mem_filter.mp he_f
      have hab : G.Adj a b := (Finset.mem_filter.mp heC).2
      rcases (hsel_props (a, b) heC).1 with h1 | h2
      · have hv : a = v := h1.symm.trans hsel
        subst hv
        exact ⟨b, hab.symm, by rw [← heq, Sym2.eq_swap]⟩
      · have hv : b = v := h2.symm.trans hsel
        subst hv
        exact ⟨a, hab, heq.symm⟩
    · left; rfl
  have hpDisc_feas : IsFeasible G w s t pDisc := by
    refine (isFeasible_iff_exists_cut hpDisc_pa).mpr ⟨S, hs, ht, fun u hu v hv huv => ?_⟩
    have heC : (u, v) ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩, huv⟩
    set x := selectEnd u v
    have hmem : w s(u, v) ∈ selWeights x :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨heC, rfl⟩, rfl⟩
    have hle_x : w s(u, v) ≤ pDisc x := by
      have hne : (selWeights x).Nonempty := ⟨_, hmem⟩
      simp only [pDisc, hne, ↓reduceDIte]
      exact Finset.le_max' _ _ hmem
    rcases (hsel_props (u, v) heC).1 with hx | hx
    · have : x = u := hx
      rw [this] at hle_x
      linarith [hpDisc_nn v]
    · have : x = v := hx
      rw [this] at hle_x
      linarith [hpDisc_nn u]
  have hZ_le_two : discreteMspecOpt G w s t ≤ 2 * mspecOpt G w s t := by
    calc discreteMspecOpt G w s t
        = totalPower pZ := hpZ_eq.symm
      _ ≤ totalPower pDisc := hpZ_opt pDisc ⟨hpDisc_feas, hpDisc_discrete⟩
      _ ≤ 2 * totalPower pOpt := by
          rw [totalPower_eq_sum, totalPower_eq_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun v _ => hpDisc_le_two v
      _ = 2 * mspecOpt G w s t := by rw [hpOpt_eq]
  exact ⟨hopt_le_Z, hZ_le_two, by linarith⟩

end DiscreteMSPEC

section FasterFPTAS

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Source Discrepancy Counterexample for Section 7 (`main.tex:659`)**:
on `literalCopyCounterexampleGraph` (`n = 2`, `OPT = 2`, `Z = discreteMspecOpt = 2`), for every
`m ≥ 1` and `ε = 4 / (4 * m + 1) ∈ (0, 1)`, using the literal Section 7 copy count
`c = ⌈2n / ε⌉₊ = 4 * m + 1` with `α = ε Z / (2n)` produces a unique minimum `s`–`t` vertex
separator whose Algorithm 2 power assignment is **infeasible** (and remains infeasible at
`c = ⌈2n / ε⌉₊ + n - 1 = 4 * m + 2`, confirming sharpness of the `+ n` repair). -/
theorem fast_fptas_literal_infeasible_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let G := literalCopyCounterexampleGraph
    let w := literalCopyCounterexampleWeight
    let ε : ℝ := 4 / (4 * (m : ℝ) + 1)
    let n : ℕ := numInternal (0 : Fin 4) 3
    let Z : ℝ := discreteMspecOpt G w 0 3
    let αStep : ℝ := ε * Z / (2 * (n : ℝ))
    let cLit : ℕ := Nat.ceil (2 * (n : ℝ) / ε)
    let cMinusOne : ℕ := cLit + n - 1
    0 < ε ∧ ε < 1 ∧ n = 2 ∧ mspecOpt G w 0 3 = 2 ∧ Z = 2 ∧ cLit = 4 * m + 1 ∧
    (∃ K : Finset (DiscretizedVert (Fin 4) 0 3 cLit),
      (discretizedGraph G w 0 3 αStep cLit).IsVertexSeparator .src .snk K ∧
      (∀ K', (discretizedGraph G w 0 3 αStep cLit).IsVertexSeparator .src .snk K' →
        K' ≠ K → K.card < K'.card) ∧
      ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep cLit K)) ∧
    (∃ K : Finset (DiscretizedVert (Fin 4) 0 3 cMinusOne),
      (discretizedGraph G w 0 3 αStep cMinusOne).IsVertexSeparator .src .snk K ∧
      (∀ K', (discretizedGraph G w 0 3 αStep cMinusOne).IsVertexSeparator .src .snk K' →
        K.card ≤ K'.card) ∧
      ¬ IsFeasible G w 0 3 (approxPowerOfCut 0 3 αStep cMinusOne K)) := by
  intro G w ε n Z αStep cLit cMinusOne
  have hsec5 := algorithm1_literal_infeasible_counterexample m hm
  have hε_pos : 0 < ε := hsec5.1
  have hε_lt : ε < 1 := hsec5.2.1
  have h03 : (0 : Fin 4) ≠ 3 := hsec5.2.2.1
  have hnadj : ¬ G.Adj 0 3 := hsec5.2.2.2.1
  have hn_eq : n = 2 := hsec5.2.2.2.2.2.1
  have hopt_eq : mspecOpt G w 0 3 = 2 := hsec5.2.2.2.2.2.2.2.1
  have hw_nn : ∀ e, 0 ≤ w e := fun e => by
    dsimp only [w]; rw [literalCopyCounterexampleWeight_apply]; split_ifs <;> norm_num
  have hZ_eq : Z = 2 := by
    apply le_antisymm
    · let p : Fin 4 → ℝ := fun v => if v = 1 ∨ v = 2 then 1 else 0
      have hp_pa : IsPowerAssignment (0 : Fin 4) 3 p :=
        isPowerAssignment_iff.mpr
          ⟨fun v => by dsimp [p]; split_ifs <;> norm_num, by simp [p], by simp [p]⟩
      have hp_feas : IsFeasible G w 0 3 p := by
        refine (isFeasible_iff_exists_cut hp_pa).mpr ⟨{0, 1, 2}, by decide, by decide, ?_⟩
        intro u hu v hv huv
        have hv3 : v = 3 := by fin_cases v <;> simp_all
        subst hv3
        have hu12 : u = 1 ∨ u = 2 := by
          dsimp only [G] at huv
          rw [literalCopyCounterexampleGraph_adj] at huv
          fin_cases u <;> simp at huv ⊢
        rcases hu12 with rfl | rfl
        · dsimp only [w]; rw [literalCopyCounterexampleWeight_apply]; simp [p]
        · dsimp only [w]; rw [literalCopyCounterexampleWeight_apply]; simp [p]
      have hp_disc : IsDiscreteFeasible G w 0 3 p := by
        refine ⟨hp_feas, hp_pa, fun v => ?_⟩
        fin_cases v
        · left; simp [p]
        · right
          refine ⟨3, ?_, ?_⟩
          · dsimp only [G]; rw [literalCopyCounterexampleGraph_adj]; decide
          · dsimp only [w, p]; rw [literalCopyCounterexampleWeight_apply]; simp
        · right
          refine ⟨3, ?_, ?_⟩
          · dsimp only [G]; rw [literalCopyCounterexampleGraph_adj]; decide
          · dsimp only [w, p]; rw [literalCopyCounterexampleWeight_apply]; simp
        · left; simp [p]
      obtain ⟨pZ, _, hpZ_eq, hpZ_opt⟩ := exists_isDiscreteOptimal (G := G) (w := w) h03 hnadj hw_nn
      calc Z = totalPower pZ := hpZ_eq.symm
        _ ≤ totalPower p := hpZ_opt p hp_disc
        _ = 2 := by rw [totalPower_eq_sum, Fin.sum_univ_four]; simp [p]; norm_num
    · rw [← hopt_eq]
      exact (theorem_two_approx (G := G) (w := w) h03 hnadj hw_nn).1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < 4 * (m : ℝ) + 1 := by linarith
  have hcLit_eq : cLit = 4 * m + 1 := by
    have hcalc : 2 * (n : ℝ) / ε = ((4 * m + 1 : ℕ) : ℝ) := by
      rw [hn_eq]; dsimp only [ε]; push_cast; field_simp [hden_pos.ne']; norm_num
    dsimp only [cLit]; rw [hcalc, Nat.ceil_natCast]
  have hα_eq : αStep = 2 / (4 * (m : ℝ) + 1) := by
    dsimp only [αStep, ε]; rw [hn_eq, hZ_eq]; field_simp [hden_pos.ne']; ring
  refine ⟨hε_pos, hε_lt, hn_eq, hopt_eq, hZ_eq, hcLit_eq, ?_, ?_⟩
  · obtain ⟨K, hKsep, hKcard, hKother, hKinfeas⟩ :=
      literalCopyCounterexample_core m hm (c := cLit) (by omega) (by omega)
    rw [hα_eq]
    refine ⟨K, hKsep, fun K' hK' hne => ?_, hKinfeas⟩
    rcases hKother K' hK' hne with h1 | h2 <;> omega
  · have hcM : cMinusOne = 4 * m + 2 := by dsimp [cMinusOne]; omega
    obtain ⟨K, hKsep, hKcard, hKother, hKinfeas⟩ :=
      literalCopyCounterexample_core m hm (c := cMinusOne) (by omega) (by omega)
    rw [hα_eq]
    refine ⟨K, hKsep, fun K' hK' => ?_, hKinfeas⟩
    by_cases heq : K' = K
    · subst heq; exact le_rfl
    · rcases hKother K' hK' heq with h1 | h2 <;> omega

/-- Repaired Section 7 copy count `c = ⌈2n / ε⌉₊ + n`, strictly exceeding `|K*|` for all `n ≥ 1`
and `ε > 0`. -/
noncomputable def fastFptasCopies (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (2 * (n : ℝ) / ε) + n

/-- Faster FPTAS for MSPEC (Section 7, lines 657–662) using the Discrete MSPEC 2-approximation
`Z = discreteMspecOpt G w s t`, step `α = ε Z / (2n)`, and repaired copy count
`c = ⌈2n / ε⌉₊ + n`. -/
noncomputable def mspecFastFPTAS (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (ε : ℝ) :
    α → ℝ := by
  classical
  let Z := discreteMspecOpt G w s t
  let n := numInternal s t
  exact if Z ≤ 0 ∨ n = 0 then fun _ => 0
    else
      let αStep := ε * Z / (2 * (n : ℝ))
      let c := fastFptasCopies n ε
      let G' := discretizedGraph G w s t αStep c
      let K := computeMinVertexSep G' .src .snk
      approxPowerOfCut s t αStep c K

/-- **Faster FPTAS Guarantee (Section 7, lines 657–662)**: for every finite MSPEC instance with
`s ≠ t`, `¬ G.Adj s t`, non-negative weights, and accuracy `ε > 0`, `mspecFastFPTAS` (with
repaired copy count `c = ⌈2n / ε⌉₊ + n`):
1. returns a feasible MSPEC power assignment `p` with `totalPower p ≤ (1 + ε) * mspecOpt G w s t`;
2. builds `G'` with `|V'| = n * c + 2` vertices and `|E'| ≤ m * c²` edges;
3. for `0 < ε ≤ 1` and `1 ≤ n`, satisfies the `O(n³ m ε^{-2.5})` Dinitz complexity bound
   `√|V'| * |E'| ≤ 40 * n ^ 3 * m / (ε ^ 2 * √ε)`, alongside the concrete Dinitz
   phase and augmentation bounds on `computeMinVertexSepDinitzOut`. -/
theorem theorem_fast_fptas (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ) (s t : α)
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) {ε : ℝ} (hε : 0 < ε) :
    let p := mspecFastFPTAS G w s t ε
    let n := numInternal s t
    let m := G.edgeFinset.card
    let c := fastFptasCopies n ε
    IsFeasible G w s t p ∧
    totalPower p ≤ (1 + ε) * mspecOpt G w s t ∧
    Fintype.card (DiscretizedVert α s t c) = n * c + 2 ∧
    (1 ≤ n →
      (discretizedGraph G w s t (ε * discreteMspecOpt G w s t / (2 * n)) c).edgeSet.ncard ≤
        m * c ^ 2) ∧
    (ε ≤ 1 → 1 ≤ n →
      Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ) ≤
        40 * (n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) ∧
    (1 ≤ n →
      let G' := discretizedGraph G w s t (ε * discreteMspecOpt G w s t / (2 * n)) c
      let out := @computeMinVertexSepDinitzOut _ _ _ G' (Classical.decRel _) .src .snk
      out.phases ≤ 4 * Nat.sqrt (n * c + 2) + 3 ∧
      out.augmentations ≤ out.phases * (2 * m * c ^ 2 + 3 * (n * c + 2))) := by
  intro p n m c
  classical
  set Z := discreteMspecOpt G w s t
  have hcardV : Fintype.card (DiscretizedVert α s t c) = n * c + 2 := card_discretizedVert s t c
  have hcardE : 1 ≤ n →
      (discretizedGraph G w s t (ε * Z / (2 * n)) c).edgeSet.ncard ≤ m * c ^ 2 := by
    intro hn1
    have hc1 : 1 ≤ c := by dsimp [c, fastFptasCopies]; omega
    exact ncard_edgeSet_discretizedGraph_le G w hst (ε * Z / (2 * n)) hc1
  have hdinitz : 1 ≤ n →
      let G' := discretizedGraph G w s t (ε * Z / (2 * n)) c
      let out := @computeMinVertexSepDinitzOut _ _ _ G' (Classical.decRel _) .src .snk
      out.phases ≤ 4 * Nat.sqrt (n * c + 2) + 3 ∧
      out.augmentations ≤ out.phases * (2 * m * c ^ 2 + 3 * (n * c + 2)) := by
    intro hn1 G' out
    obtain ⟨hph, haug, harcs, _⟩ := @computeMinVertexSepDinitzOut_spec _ _ _ G'
      (Classical.decRel _) .src .snk
    have hsqrt_eq : Nat.sqrt (Fintype.card (DiscretizedVert α s t c)) = Nat.sqrt (n * c + 2) :=
      congrArg Nat.sqrt hcardV
    have hE' : G'.edgeFinset.card ≤ m * c ^ 2 := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      exact hcardE hn1
    have hph' : out.phases ≤ 4 * Nat.sqrt (n * c + 2) + 3 := by
      dsimp only [out, G']
      rw [← hsqrt_eq]
      exact hph
    have hmul : 2 * G'.edgeFinset.card + 3 * Fintype.card (DiscretizedVert α s t c) ≤
        2 * m * c ^ 2 + 3 * (n * c + 2) := by
      rw [hcardV]
      have h2 := Nat.mul_le_mul_left 2 hE'
      rw [← mul_assoc] at h2
      omega
    exact ⟨hph', haug.trans (Nat.mul_le_mul_left _ (harcs.trans hmul))⟩
  have hruntime : ε ≤ 1 → 1 ≤ n →
      Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ) ≤
        40 * (n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by
    intro hε1 hn1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hc_le : (c : ℝ) ≤ 4 * (n : ℝ) / ε := by
      dsimp only [c, fastFptasCopies]
      push_cast
      have hceil : (Nat.ceil (2 * (n : ℝ) / ε) : ℝ) < 2 * (n : ℝ) / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h2 : (n : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h4 : 4 * (n : ℝ) / ε = 2 * (n : ℝ) / ε + (n : ℝ) / ε + (n : ℝ) / ε := by ring
      linarith
    have hV_le : ((n * c + 2 : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 / ε := by
      push_cast
      have h1 : (n : ℝ) * (c : ℝ) ≤ 4 * (n : ℝ) ^ 2 / ε := by
        have := mul_le_mul_of_nonneg_left hc_le (by linarith : (0 : ℝ) ≤ n)
        linarith [show (n : ℝ) * (4 * (n : ℝ) / ε) = 4 * (n : ℝ) ^ 2 / ε by ring]
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h6 : 6 * (n : ℝ) ^ 2 / ε = 4 * (n : ℝ) ^ 2 / ε + 2 * (n : ℝ) ^ 2 / ε := by ring
      linarith
    have hsqrtV : Real.sqrt ((n * c + 2 : ℕ) : ℝ) ≤
        Real.sqrt 6 * (n : ℝ) / Real.sqrt ε := by
      calc Real.sqrt ((n * c + 2 : ℕ) : ℝ)
          ≤ Real.sqrt (6 * (n : ℝ) ^ 2 / ε) := Real.sqrt_le_sqrt hV_le
        _ = Real.sqrt 6 * (n : ℝ) / Real.sqrt ε := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by linarith)]
    have hE_le : ((m * c ^ 2 : ℕ) : ℝ) ≤ 16 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by
      push_cast
      have hcsq : (c : ℝ) ^ 2 ≤ (4 * (n : ℝ) / ε) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg c) hc_le 2
      have hrhs : (4 * (n : ℝ) / ε) ^ 2 = 16 * (n : ℝ) ^ 2 / ε ^ 2 := by ring
      rw [hrhs] at hcsq
      have hmul := mul_le_mul_of_nonneg_left hcsq (Nat.cast_nonneg m)
      linarith [show (m : ℝ) * (16 * (n : ℝ) ^ 2 / ε ^ 2) =
        16 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 by ring]
    have hsqrt6_le : Real.sqrt 6 * 16 ≤ 40 := by
      have h6 : Real.sqrt 6 ≤ 40 / 16 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hprod := mul_le_mul hsqrtV hE_le (by positivity) (by positivity)
    have hrew : (Real.sqrt 6 * (n : ℝ) / Real.sqrt ε) *
        (16 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) =
        (Real.sqrt 6 * 16) * ((n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) := by ring
    rw [hrew] at hprod
    have hfac_nn : 0 ≤ (n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by positivity
    calc Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ)
        ≤ (Real.sqrt 6 * 16) * ((n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) := hprod
      _ ≤ 40 * ((n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_right hsqrt6_le hfac_nn
      _ = 40 * (n : ℝ) ^ 3 * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by ring
  obtain ⟨hopt_le_Z, hZ_le_2opt, hZhalf_le_opt⟩ := theorem_two_approx (G := G) (w := w) hst hnadj hw
  obtain ⟨pOpt, hpOpt, hpOpt_eq⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
  have hmain : IsFeasible G w s t p ∧ totalPower p ≤ (1 + ε) * mspecOpt G w s t := by
    by_cases hbase : Z ≤ 0 ∨ n = 0
    · have hp_zero : p = fun _ => 0 := by simp [p, mspecFastFPTAS, Z, n, hbase]
      rw [hp_zero]
      have hpOpt_zero : pOpt = fun _ => 0 := by
        funext v
        rcases hbase with hZ0 | hn0
        · have htot0 : totalPower pOpt = 0 := by
            have := mspecOpt_nonneg (G := G) (w := w) hst hnadj
            linarith
          have hv_le : pOpt v ≤ 0 := by
            rw [← htot0, totalPower_eq_sum]
            exact Finset.single_le_sum (fun u _ => hpOpt.feasible.power.nonneg u)
              (Finset.mem_univ v)
          exact le_antisymm hv_le (hpOpt.feasible.power.nonneg v)
        · by_cases hvs : v = s
          · subst hvs; exact hpOpt.feasible.power.at_s
          · by_cases hvt : v = t
            · subst hvt; exact hpOpt.feasible.power.at_t
            · exfalso
              have hpos : 0 < n := by
                dsimp [n]; rw [numInternal_eq_card]
                exact Finset.card_pos.mpr ⟨v, mem_internalVerts.mpr ⟨hvs, hvt⟩⟩
              omega
      have hfeas0 : IsFeasible G w s t (fun _ => 0) := hpOpt_zero ▸ hpOpt.feasible
      refine ⟨hfeas0, ?_⟩
      have htp0 : totalPower (fun _ : α => (0 : ℝ)) = 0 := by rw [totalPower_eq_sum]; simp
      rw [htp0]
      exact mul_nonneg (by linarith) (mspecOpt_nonneg hst hnadj)
    · push Not at hbase
      obtain ⟨hZ_pos, hn_ne⟩ := hbase
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      set αStep := ε * Z / (2 * (n : ℝ))
      have hα_pos : 0 < αStep := by positivity
      set G' := discretizedGraph G w s t αStep c
      set K := computeMinVertexSep G' .src .snk
      have hp_eq : p = approxPowerOfCut s t αStep c K := by
        dsimp only [p, mspecFastFPTAS, Z, n, αStep, c, G', K]
        split_ifs with hbad
        · exact (not_or.mpr ⟨not_le.mpr hZ_pos, hn_ne⟩ hbad).elim
        · rfl
      rw [hp_eq]
      have hK : G'.IsVertexSeparator .src .snk K ∧
          ∀ K', G'.IsVertexSeparator .src .snk K' → K.card ≤ K'.card :=
        computeMinVertexSep_spec G' (fun h => by cases h)
          (discretizedGraph_not_adj_terminals G w s t αStep c)
      have hceil_le_c : ∀ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) ≤ c := by
        intro v _
        have hpv_le : pOpt v ≤ Z := by
          have h1 : pOpt v ≤ totalPower pOpt := by
            rw [totalPower_eq_sum]
            exact Finset.single_le_sum (fun u _ => hpOpt.feasible.power.nonneg u)
              (Finset.mem_univ v)
          linarith
        have hdiv_le : pOpt v / αStep ≤ 2 * (n : ℝ) / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hZ_pos) hε]
          have hmul := mul_le_mul_of_nonneg_right hpv_le
            (mul_pos (by positivity : (0 : ℝ) < 2 * n) hε).le
          linarith [show Z * (2 * (n : ℝ) * ε) = 2 * (n : ℝ) * (ε * Z) by ring,
            show pOpt v * (2 * (n : ℝ) * ε) = pOpt v * (2 * (n : ℝ)) * ε by ring]
        have hle := Nat.ceil_mono hdiv_le
        dsimp only [c, fastFptasCopies]
        omega
      obtain ⟨Kopt, hKopt_sep, hKopt_card⟩ := lemma_vc_bound hα_pos hpOpt.feasible hceil_le_c
      have hK_le : K.card ≤ ∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) :=
        hKopt_card ▸ hK.2 Kopt hKopt_sep
      have hsum_lt_c : ∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) < c := by
        suffices hR : ((∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) : ℕ) : ℝ) < (c : ℝ) by
          exact_mod_cast hR
        rw [Nat.cast_sum]
        have hne_int : (internalVerts s t).Nonempty := by
          rw [← Finset.card_pos, ← numInternal_eq_card]; exact hn_pos
        have hstrict : ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) <
            ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) :=
          Finset.sum_lt_sum_of_nonempty hne_int fun v _ =>
            Nat.ceil_lt_add_one (div_nonneg (hpOpt.feasible.power.nonneg v) hα_pos.le)
        have hsum_eval : ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) =
            mspecOpt G w s t / αStep + (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div,
            ← totalPower_eq_sum_internal hpOpt.feasible.power, hpOpt_eq,
            Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
        have hopt_div : mspecOpt G w s t / αStep ≤ 2 * (n : ℝ) / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hZ_pos) hε]
          have hmul := mul_le_mul_of_nonneg_right hopt_le_Z
            (mul_pos (by positivity : (0 : ℝ) < 2 * n) hε).le
          linarith [show Z * (2 * (n : ℝ) * ε) = 2 * (n : ℝ) * (ε * Z) by ring,
            show mspecOpt G w s t * (2 * (n : ℝ) * ε) =
              mspecOpt G w s t * (2 * (n : ℝ)) * ε by ring]
        have hcR : 2 * (n : ℝ) / ε + (n : ℝ) ≤ (c : ℝ) := by
          dsimp only [c, fastFptasCopies]; push_cast; linarith [Nat.le_ceil (2 * (n : ℝ) / ε)]
        linarith
      have hcopy_lt : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v < c := fun v =>
        lt_of_le_of_lt ((copyCount_le_card K v).trans hK_le) hsum_lt_c
      obtain ⟨hfeas, hcost⟩ := lemma_feasible hst hnadj hα_pos.le hK.1 hK.2 hcopy_lt
      refine ⟨hfeas, ?_⟩
      rw [hcost]
      have hK_leR : (K.card : ℝ) ≤ ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hK_le
      have hsum_le : ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) ≤
          ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) :=
        Finset.sum_le_sum fun v _ =>
          (Nat.ceil_lt_add_one (div_nonneg (hpOpt.feasible.power.nonneg v) hα_pos.le)).le
      have hsum_eval : ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) =
          mspecOpt G w s t / αStep + (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          ← totalPower_eq_sum_internal hpOpt.feasible.power, hpOpt_eq,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
      have hmul := mul_le_mul_of_nonneg_left (hK_leR.trans (hsum_le.trans_eq hsum_eval)) hα_pos.le
      have hα_mul : αStep * (mspecOpt G w s t / αStep + (n : ℝ)) =
          mspecOpt G w s t + ε * (Z / 2) := by
        have h1 : αStep * (mspecOpt G w s t / αStep) = mspecOpt G w s t :=
          mul_div_cancel₀ _ hα_pos.ne'
        have h2 : αStep * (n : ℝ) = ε * (Z / 2) := by
          dsimp only [αStep]; field_simp [hnR_pos.ne']
        linarith [mul_add αStep (mspecOpt G w s t / αStep) (n : ℝ)]
      have hε_bound : ε * (Z / 2) ≤ ε * mspecOpt G w s t :=
        mul_le_mul_of_nonneg_left hZhalf_le_opt hε.le
      linarith
  exact ⟨hmain.1, hmain.2, hcardV, hcardE, hruntime, hdinitz⟩

end FasterFPTAS

section JointNonVacuityWitnesses

/-- **Concrete Non-Degenerate MSPEC Joint Witness**: a 5-vertex, non-uniform-weight graph (`n = 3`
internal vertices, `s = 0`, `t = 4`, `s ≠ t`, `¬ G.Adj s t`, `G.Reachable s t`, positive weights,
strictly positive vertex costs, `ε = 1/2`) simultaneously satisfying all hypotheses of
`lemma_n_approx`, `theorem_fptas`, `theorem_two_approx`, `theorem_fast_fptas`, and
`theorem_vertexCost_fptas`, with strictly positive optima. -/
theorem mspec_nontrivial_joint_witness :
    let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 4)
    let w : Sym2 (Fin 5) → ℝ := fun e =>
      if e = s(0, 1) then 4
      else if e = s(1, 2) then 6
      else if e = s(2, 4) then 4
      else if e = s(0, 3) then 2
      else if e = s(3, 4) then 2
      else 1
    let cost : Fin 5 → ℝ := fun v => if v = 1 then 2 else 1
    (0 : Fin 5) ≠ 4 ∧ ¬ G.Adj 0 4 ∧ G.Reachable 0 4 ∧ numInternal (0 : Fin 5) 4 = 3 ∧
    (∀ e, 0 < w e) ∧ (∀ v ∈ internalVerts (0 : Fin 5) 4, 0 < cost v) ∧
    0 < bottleneckOpt G w 0 4 ∧ 0 < mspecOpt G w 0 4 ∧
    IsFeasible G w 0 4 (mspecFPTAS G w 0 4 (1 / 2)) ∧
    IsFeasible G w 0 4 (mspecFastFPTAS G w 0 4 (1 / 2)) ∧
    IsFeasible G w 0 4 (mspecVertexCostFPTAS G w cost 0 4 (1 / 2)) := by
  classical
  intro G w cost
  have h04 : (0 : Fin 5) ≠ 4 := by decide
  have hnadj : ¬ G.Adj 0 4 := by simp [G]
  have hadj03 : G.Adj 0 3 := by simp [G]
  have hadj34 : G.Adj 3 4 := by simp [G]
  have hreach : G.Reachable 0 4 := hadj03.reachable.trans hadj34.reachable
  have hn : numInternal (0 : Fin 5) 4 = 3 := by
    have := card_internalVerts_add_two h04
    rw [Fintype.card_fin] at this; omega
  have hw_pos : ∀ e, 0 < w e := fun e => by dsimp [w]; split_ifs <;> norm_num
  have hcost_pos : ∀ v ∈ internalVerts (0 : Fin 5) 4, 0 < cost v := fun v _ => by
    dsimp [cost]; split_ifs <;> norm_num
  have hbot_pos : 0 < bottleneckOpt G w 0 4 := by
    obtain ⟨pB, _, hpB_opt, hpB_eq⟩ := exists_isBottleneckOptimal (G := G) (w := w) h04 hnadj
    rw [← hpB_eq]
    by_contra hle; push Not at hle
    have hpB0 : pB = 0 := le_antisymm hle hpB_opt.feasible.nonneg
    have e03 : (residualGraph G w (uniformPower 0 4 pB)).Adj 0 3 := by
      rw [residualGraph_adj, hpB0, uniformPower_apply_s,
        uniformPower_apply_internal (by decide) (by decide)]
      exact ⟨hadj03, by linarith [hw_pos s(0, 3)]⟩
    have e34 : (residualGraph G w (uniformPower 0 4 pB)).Adj 3 4 := by
      rw [residualGraph_adj, hpB0, uniformPower_apply_t,
        uniformPower_apply_internal (by decide) (by decide)]
      exact ⟨hadj34, by linarith [hw_pos s(3, 4)]⟩
    exact hpB_opt.feasible.not_reachable (e03.reachable.trans e34.reachable)
  have hopt_pos : 0 < mspecOpt G w 0 4 :=
    lt_of_lt_of_le hbot_pos (lemma_n_approx (G := G) (w := w) h04 hnadj).1
  refine ⟨h04, hnadj, hreach, hn, hw_pos, hcost_pos, hbot_pos, hopt_pos,
    (theorem_fptas G w 0 4 h04 hnadj (by norm_num : (0 : ℝ) < 1 / 2)).1,
    (theorem_fast_fptas G w 0 4 h04 hnadj (fun e => (hw_pos e).le)
      (by norm_num : (0 : ℝ) < 1 / 2)).1,
    (theorem_vertexCost_fptas G w cost 0 4 h04 hnadj hcost_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).1⟩

/-- **Concrete Non-Degenerate Geometric Barrier Coverage Witness** (Section 3):
two unit disks centered at `(1/2, 0)` and `(3/2, 0)` spanning the strip `[0, 2]`, certifying that
the hypotheses of `unitDisk_minShrinkageOpt_eq_mspecOpt` are jointly satisfiable with an active
initial barrier and strictly positive `minShrinkageOpt > 0`. -/
theorem barrier_coverage_nontrivial_witness :
    let c : Fin 2 → PlanePt := fun i =>
      if i = 0 then WithLp.toLp 2 ![((1 : ℝ) / 2), 0]
      else WithLp.toLp 2 ![((3 : ℝ) / 2), 0]
    (0 : ℝ) < 2 ∧
    (shrunkenDiskGraph c (fun _ => 1) 0 2 (fun _ => 0)).Reachable .left .right ∧
    0 < minShrinkageOpt c (fun _ => 1) 0 2 ∧
    minShrinkageOpt c (fun _ => 1) 0 2 = mspecOpt (barrierGraph c (fun _ => 1) 0 2)
      (barrierWeight c (fun _ => 1) 0 2) .left .right := by
  intro c
  have hdist01 : dist (c 0) (c 1) = 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [c, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  have hdl0 : distToVerticalLine 0 (c 0) = 1 / 2 := by
    rw [distToVerticalLine_eq]
    simp [c]
  have hdr1 : distToVerticalLine 2 (c 1) = 1 / 2 := by
    rw [distToVerticalLine_eq]
    simp [c]
    norm_num
  have hlt02 : (0 : ℝ) < 2 := by norm_num
  have heq := unitDisk_minShrinkageOpt_eq_mspecOpt c 0 2
  have hreach : (shrunkenDiskGraph c (fun _ => 1) 0 2 (fun _ => 0)).Reachable .left .right := by
    have e1 : (shrunkenDiskGraph c (fun _ => 1) 0 2 (fun _ => 0)).Adj .left (.sensor 0) := by
      rw [shrunkenDiskGraph_adj_left_sensor, inter_ball_verticalLine_nonempty_iff]
      exact ⟨by norm_num, by rw [hdl0]; norm_num⟩
    have e2 : (shrunkenDiskGraph c (fun _ => 1) 0 2 (fun _ => 0)).Adj (.sensor 0) (.sensor 1) := by
      rw [shrunkenDiskGraph_adj_sensor_sensor,
        inter_ball_nonempty_iff_dist_lt (by norm_num) (by norm_num)]
      exact ⟨by decide, by norm_num, by norm_num, by rw [hdist01]; norm_num⟩
    have e3 : (shrunkenDiskGraph c (fun _ => 1) 0 2 (fun _ => 0)).Adj (.sensor 1) .right := by
      rw [shrunkenDiskGraph_adj_sensor_right, inter_ball_verticalLine_nonempty_iff]
      exact ⟨by norm_num, by rw [hdr1]; norm_num⟩
    exact e1.reachable.trans (e2.reachable.trans e3.reachable)
  have hpos : 0 < minShrinkageOpt c (fun _ => 1) 0 2 := by
    rw [heq]
    obtain ⟨p, hp, hpval⟩ := exists_isOptimal (G := barrierGraph c (fun _ => 1) 0 2)
      (w := barrierWeight c (fun _ => 1) 0 2)
      (show (BarrierVert.left : BarrierVert (Fin 2)) ≠ .right from fun h => by cases h)
      (barrierGraph_not_adj_terminals c (fun _ => 1) 0 2)
    rw [← hpval]
    by_contra hle; push Not at hle
    have hp0 : ∀ v, p v = 0 := fun v =>
      le_antisymm
        (by
          have h1 := Finset.single_le_sum (fun u _ => hp.feasible.power.nonneg u)
            (Finset.mem_univ v)
          rw [← totalPower_eq_sum] at h1; linarith)
        (hp.feasible.power.nonneg v)
    have hp_eq : p = shrinkageToPower (fun _ : Fin 2 => (0 : ℝ)) := by
      funext v
      cases v with
      | left => rw [hp0, shrinkageToPower_left]
      | right => rw [hp0, shrinkageToPower_right]
      | sensor i => rw [hp0, shrinkageToPower_sensor]
    have hfeas0 : IsShrinkageFeasible c (fun _ => 1) 0 2 (fun _ => 0) :=
      (isShrinkageFeasible_iff_mspec (fun _ => ⟨le_rfl, by norm_num⟩)).mpr
        (hp_eq ▸ hp.feasible)
    exact (isShrinkageFeasible_iff.mp hfeas0).2 hreach
  exact ⟨hlt02, hreach, hpos, heq⟩

/-- **Concrete Non-Degenerate Continuous Barrier Coverage Witness** (Section 3.2–3.3):
two unit disks centered at `(1/2, 0)` and `(3/2, 0)` inside `[0, 2] × [-2, 2]`, certifying that
the open-strip continuous barrier theorems `isContinuousShrinkageFeasible_iff_isShrinkageFeasible`
and `unitDisk_minContinuousShrinkageOpt_eq_mspecOpt` are jointly satisfiable with no initial
continuous crossing (`s = 0` infeasible) and strictly positive `minContinuousShrinkageOpt > 0`. -/
theorem continuous_barrier_coverage_nontrivial_witness :
    let c : Fin 2 → PlanePt := fun i =>
      if i = 0 then WithLp.toLp 2 ![((1 : ℝ) / 2), 0]
      else WithLp.toLp 2 ![((3 : ℝ) / 2), 0]
    (0 : ℝ) < 2 ∧ (-2 : ℝ) < 2 ∧
    (∀ i : Fin 2, (-2 : ℝ) < (c i) 1 - 1 ∧ (c i) 1 + 1 < 2) ∧
    ¬ IsContinuousShrinkageFeasible c (fun _ => 1) 0 2 (-2) 2 (fun _ => 0) ∧
    0 < minContinuousShrinkageOpt c (fun _ => 1) 0 2 (-2) 2 ∧
    minContinuousShrinkageOpt c (fun _ => 1) 0 2 (-2) 2 =
      mspecOpt (barrierGraph c (fun _ => 1) 0 2) (barrierWeight c (fun _ => 1) 0 2)
        .left .right := by
  intro c
  obtain ⟨hlt02, hreach, hpos, heq⟩ := barrier_coverage_nontrivial_witness
  have hy : (-2 : ℝ) < 2 := by norm_num
  have hstrip : ∀ i : Fin 2, (-2 : ℝ) < (c i) 1 - 1 ∧ (c i) 1 + 1 < 2 := fun i => by
    fin_cases i <;> simp [c]
  have hnot_cont : ¬ IsContinuousShrinkageFeasible c (fun _ => 1) 0 2 (-2) 2 (fun _ => 0) := by
    intro hfeas
    have hcomb := (isContinuousShrinkageFeasible_iff_isShrinkageFeasible hlt02 hy
      (fun i => Or.inr (hstrip i))).mp hfeas
    exact (isShrinkageFeasible_iff.mp hcomb).2 hreach
  have heq_cont := unitDisk_minContinuousShrinkageOpt_eq_mspecOpt c 0 2 (-2) 2 hlt02 hy hstrip
  have hpos_cont : 0 < minContinuousShrinkageOpt c (fun _ => 1) 0 2 (-2) 2 := by
    rw [heq_cont, ← heq]; exact hpos
  exact ⟨hlt02, hy, hstrip, hnot_cont, hpos_cont, heq_cont⟩

end JointNonVacuityWitnesses

end Papers.arxiv_1806_04742
