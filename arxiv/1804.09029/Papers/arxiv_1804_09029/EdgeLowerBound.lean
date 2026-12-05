module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Robert Johnson, Trevor Pinto, "The
   $Q_2$-Free Process in the Hypercube", arXiv:1804.09029v2, https://arxiv.org/abs/1804.09029,
   DOI: https://doi.org/10.37236/8864. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.FreeProcess.Coupling
public import Papers.arxiv_1804_09029.HypercubeSquares
public import Papers.arxiv_1804_09029.IntegralEstimates

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Lower Bound on the Number of Edges in the Hypercube $Q_2$-Free Process

This module formalizes the global edge-count lower bound, sharp `c < e⁻¹` constant, good-edge
concentration window, and early-prefix refinement for the $(Q_d, Q_2)$-free random graph process
from Section 2 of J. Robert Johnson and Trevor Pinto, *The $Q_2$-free process in the hypercube*
(`arXiv:1804.09029v2`):
1. **Single-edge and truncated good-edge probability identities**: bridges between
   `Papers.arxiv_1804_09029.IsHypercubeGoodEdge` /
   `Papers.arxiv_1804_09029.hypercubeSquareNeighborhood` and `SimpleGraph.IsLocalGoodEdge` /
   `SimpleGraph.forbiddenCopyNeighborhood`, and exact evaluation of single-edge and
   threshold-truncated good-edge probabilities under `edgeArrivalMeasure`.
2. **Good-edge counts, expectations, and variance bounds**:
   `Papers.arxiv_1804_09029.hypercubeGoodEdgeCount` and
   `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeCount`, deterministic comparisons with
   `freeProcessArrival` and `freeProcessAcceptedCount`, exact expectations, the
   `(3 / 8) d^{2/3} 2^d` lower bound, `Var(A) ≤ E(A) + 9 d^3 2^d`, and `Var(A) / E(A)^2 → 0`.
3. **Asymptotic high-probability lower bounds and concentration**: terminal lower bounds
   `M > c d^{2/3} 2^d` WHP for every `c < 3 / 8` (hence every `c < e⁻¹`) and `∃ c > 0`, two-sided
   `A = Θ(d^{2/3} 2^{d - 1})` concentration WHP, and the prefix accepted-count lower bound among the
   first `⌊d^{2/3} 2^{d - 1}⌋₊` edges considered.

## Main declarations

* `Papers.arxiv_1804_09029.isHypercubeGoodEdge_iff_isLocalGoodEdge`,
  `Papers.arxiv_1804_09029.coe_hypercubeSquareNeighborhood`,
  `Papers.arxiv_1804_09029.edgeArrivalMeasure_real_le_and_isLocalGoodEdge_hypercube`,
  `Papers.arxiv_1804_09029.edgeArrivalMeasure_real_isLocalGoodEdge_hypercube`.
* `Papers.arxiv_1804_09029.hypercubeGoodEdgeCount`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeCount_def`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeCount_eq_ncard`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeCount_le_ncard_freeProcessArrival`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeCount`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeCount_def`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeCount_eq_ncard`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeCount_le_freeProcessAcceptedCount`,
  `Papers.arxiv_1804_09029.integral_hypercubeGoodEdgeCount`,
  `Papers.arxiv_1804_09029.three_eighths_mul_le_integral_hypercubeGoodEdgeCount`,
  `Papers.arxiv_1804_09029.integral_hypercubeGoodEdgeCount_le`,
  `Papers.arxiv_1804_09029.integral_hypercubeTruncatedGoodEdgeCount`,
  `Papers.arxiv_1804_09029.variance_hypercubeGoodEdgeCount_le`,
  `Papers.arxiv_1804_09029.variance_hypercubeTruncatedGoodEdgeCount_le`,
  `Papers.arxiv_1804_09029.tendsto_variance_hypercubeGoodEdgeCount_div_sq_integral`.
* `Papers.arxiv_1804_09029.tendsto_hypercubeGoodEdgeCount_gt_of_lt_three_eighths`,
  `Papers.arxiv_1804_09029.tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_three_eighths`,
  `Papers.arxiv_1804_09029.tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_inv_exp_one`,
  `Papers.arxiv_1804_09029.exists_pos_tendsto_hypercubeFreeProcess_ncard_edgeSet_gt`,
  `Papers.arxiv_1804_09029.tendsto_hypercubeGoodEdgeCount_window`,
  `Papers.arxiv_1804_09029.exists_pos_tendsto_hypercubeGoodEdgeCount_window`,
  `Papers.arxiv_1804_09029.tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt`,
  `Papers.arxiv_1804_09029.exists_pos_tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt`.

## Source correspondence

* `main.tex`, Section 2:
  * Theorem 2 (lines 63–100): `isHypercubeGoodEdge_iff_isLocalGoodEdge`,
    `coe_hypercubeSquareNeighborhood`, `edgeArrivalMeasure_real_isLocalGoodEdge_hypercube`,
    `hypercubeGoodEdgeCount`, `hypercubeGoodEdgeCount_le_ncard_freeProcessArrival`,
    `integral_hypercubeGoodEdgeCount`, `three_eighths_mul_le_integral_hypercubeGoodEdgeCount`,
    `variance_hypercubeGoodEdgeCount_le`,
    `tendsto_variance_hypercubeGoodEdgeCount_div_sq_integral`,
    `tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_three_eighths`,
    `tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_inv_exp_one`,
    `exists_pos_tendsto_hypercubeFreeProcess_ncard_edgeSet_gt`.
  * Good-edge order of magnitude `A = Θ(d^{2/3} 2^{d - 1})` WHP (line 102):
    `integral_hypercubeGoodEdgeCount_le`, `tendsto_hypercubeGoodEdgeCount_window`,
    `exists_pos_tendsto_hypercubeGoodEdgeCount_window`.
  * Prefix lower bound among the first `⌊d^{2/3} 2^{d - 1}⌋₊` edges considered (line 104):
    `edgeArrivalMeasure_real_le_and_isLocalGoodEdge_hypercube`, `hypercubeTruncatedGoodEdgeCount`,
    `hypercubeTruncatedGoodEdgeCount_le_freeProcessAcceptedCount`,
    `integral_hypercubeTruncatedGoodEdgeCount`, `variance_hypercubeTruncatedGoodEdgeCount_le`,
    `tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt`,
    `exists_pos_tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1804_09029

open SimpleGraph

/-! ### 1. Single-edge and truncated good-edge probability identities -/

/-- `SimpleGraph.IsHypercubeGoodEdge` coincides with `SimpleGraph.IsLocalGoodEdge` for host graph
`hypercubeGraph d` and forbidden graph `hypercubeGraph 2`. -/
theorem isHypercubeGoodEdge_iff_isLocalGoodEdge {d : ℕ} {ω : (hypercubeGraph d).edgeSet → ℝ}
    {e : (hypercubeGraph d).edgeSet} :
    IsHypercubeGoodEdge ω e ↔ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e :=
  isHypercubeGoodEdge_iff.trans isLocalGoodEdge_iff.symm

/-- Coercing `SimpleGraph.hypercubeSquareNeighborhood e` to a set yields
`(hypercubeGraph d).forbiddenCopyNeighborhood (hypercubeGraph 2) e`. -/
@[simp]
theorem coe_hypercubeSquareNeighborhood {d : ℕ} (e : (hypercubeGraph d).edgeSet) :
    (hypercubeSquareNeighborhood e : Set (hypercubeGraph d).edgeSet) =
      (hypercubeGraph d).forbiddenCopyNeighborhood (hypercubeGraph 2) e := by
  ext f; rw [Finset.mem_coe, mem_hypercubeSquareNeighborhood, mem_forbiddenCopyNeighborhood]

private lemma ae_mem_Icc_uniformMeasure_zero_one :
    ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, TauCeti.Probability.uniformMeasure_apply]
  have hinter : {u : ℝ | ¬ u ∈ Set.Icc (0 : ℝ) 1} ∩ Set.Ioc (0 : ℝ) 1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hnot, hu0, hu1⟩ ↦ hnot ⟨hu0.le, hu1⟩
  rw [hinter, measure_empty, mul_zero]

private lemma measurableSet_setOf_le_and_isLocalGoodEdge (d : ℕ) (t : ℝ)
    (e : (hypercubeGraph d).edgeSet) :
    MeasurableSet {ω : (hypercubeGraph d).edgeSet → ℝ |
      ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} :=
  (measurableSet_le (measurable_pi_apply e) measurable_const).inter
    ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)

/-- Under `(hypercubeGraph d).edgeArrivalMeasure`, the probability that edge `e` arrives by time
`t ∈ [0, 1]` and is locally good for `hypercubeGraph 2` equals
`hypercubeTruncatedGoodEdgeProb d t`. -/
theorem edgeArrivalMeasure_real_le_and_isLocalGoodEdge_hypercube (d : ℕ)
    (e : (hypercubeGraph d).edgeSet) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((hypercubeGraph d).edgeArrivalMeasure).real
        {ω | ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} =
      hypercubeTruncatedGoodEdgeProb d t := by
  obtain ⟨x, i, he_val⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp e.2
  have he : e = ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ :=
    Subtype.ext he_val
  subst he
  let e₀ : (hypercubeGraph d).edgeSet :=
    ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩
  let K := ↥(Finset.univ.erase i)
  have hcardK : Fintype.card K = d - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let ν₃ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ
  let νK : Measure (K → Fin 3 → ℝ) := Measure.pi fun _ : K ↦ ν₃
  let X : ((hypercubeGraph d).edgeSet → ℝ) → ℝ := fun ω ↦ ω e₀
  let W : ((hypercubeGraph d).edgeSet → ℝ) → (K × Fin 3 → ℝ) :=
    fun ω p ↦ ω (hypercubeSquareOtherMap x i p)
  let Y : ((hypercubeGraph d).edgeSet → ℝ) → (K → Fin 3 → ℝ) :=
    MeasurableEquiv.curry K (Fin 3) ℝ ∘ W
  have hidx : Function.Injective (Sum.elim (fun _ : Unit ↦ e₀) (hypercubeSquareOtherMap x i)) := by
    rintro (_ | p₁) (_ | p₂) h
    exacts [rfl, (hypercubeSquareOtherMap_ne_incidentEdge x i p₂ h.symm).elim,
      (hypercubeSquareOtherMap_ne_incidentEdge x i p₁ h).elim,
      congrArg Sum.inr (hypercubeSquareOtherMap_injective x i h)]
  have hind_sum : iIndepFun
      (Sum.elim (fun (_ : Unit) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦ ω e₀)
        (fun (p : K × Fin 3) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦
          ω (hypercubeSquareOtherMap x i p))) P := by
    convert (hypercubeGraph d).iIndepFun_eval_edgeArrivalMeasure.precomp hidx using 1
    ext s ω; cases s <;> rfl
  have hindXY : IndepFun X Y P :=
    (hind_sum.indepFun_fun_sumElim (fun _ ↦ measurable_pi_apply _)
      (fun _ ↦ measurable_pi_apply _)).comp
      (measurable_pi_apply ()) (MeasurableEquiv.curry K (Fin 3) ℝ).measurable
  have hmapX : P.map X = μ := ((hypercubeGraph d).hasLaw_eval_edgeArrivalMeasure e₀).map_eq
  have hmapW : P.map W = Measure.infinitePi (fun _ : K × Fin 3 ↦ μ) := by
    dsimp [P]; rw [(hypercubeGraph d).edgeArrivalMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (hypercubeSquareOtherMap_injective x i)
  have hmapY : P.map Y = νK := by
    calc P.map Y
        = (P.map W).map (MeasurableEquiv.curry K (Fin 3) ℝ) :=
          (Measure.map_map (MeasurableEquiv.curry K (Fin 3) ℝ).measurable (by fun_prop)).symm
      _ = Measure.infinitePi (fun _ : K ↦ Measure.infinitePi (fun _ : Fin 3 ↦ μ)) := by
          rw [hmapW]; exact Measure.infinitePi_map_curry (fun (_ : K) (_ : Fin 3) ↦ μ)
      _ = νK := by
          rw [Measure.infinitePi_eq_pi]; congr 1; funext _; exact Measure.infinitePi_eq_pi _
  have hmeasXY : Measurable (fun ω ↦ (X ω, Y ω)) := by fun_prop
  have hmapXY : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod νK := by
    rw [hindXY.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hmapX, hmapY]
  let S : Set (ℝ × (K → Fin 3 → ℝ)) :=
    {q | q.1 ≤ t} ∩ ⋂ k : K, {q | q.1 < max (q.2 k 0) (max (q.2 k 1) (q.2 k 2))}
  have hS_meas : MeasurableSet S := by
    refine (measurableSet_le measurable_fst measurable_const).inter
      (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_fst ?_)
    have hm : ∀ r : Fin 3, Measurable fun q : ℝ × (K → Fin 3 → ℝ) ↦ q.2 k r :=
      fun r ↦ (measurable_pi_apply r).comp ((measurable_pi_apply k).comp measurable_snd)
    exact (hm 0).max ((hm 1).max (hm 2))
  have hpreS : (fun ω ↦ (X ω, Y ω)) ⁻¹' S =
      {ω | ω e₀ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₀} := by
    ext ω
    simp only [Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      ← isHypercubeGoodEdge_iff_isLocalGoodEdge, e₀, X, Y, W, Function.comp_apply,
      MeasurableEquiv.curry_apply, isHypercubeGoodEdge_incidentEdge_iff]
    rfl
  have hreal : P.real {ω | ω e₀ ≤ t ∧
      (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₀} = (μ.prod νK).real S := by
    rw [← hpreS, measureReal_def, ← Measure.map_apply hmeasXY hS_meas, hmapXY, ← measureReal_def]
  have hprod_int : ∫ q, S.indicator (1 : (ℝ × (K → Fin 3 → ℝ)) → ℝ) q ∂(μ.prod νK) =
      ∫ u, ∫ v, S.indicator (1 : (ℝ × (K → Fin 3 → ℝ)) → ℝ) (u, v) ∂νK ∂μ :=
    integral_prod (S.indicator (1 : (ℝ × (K → Fin 3 → ℝ)) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hS_meas)
  rw [hreal, ← integral_indicator_one hS_meas, hprod_int,
    ← integral_uniformMeasure_indicator_Iic_one_sub_cube_pow d ht]
  refine integral_congr_ae (ae_mem_Icc_uniformMeasure_zero_one.mono fun u hu ↦ ?_)
  have hslice_eq : (fun v : K → Fin 3 → ℝ ↦
      S.indicator (1 : (ℝ × (K → Fin 3 → ℝ)) → ℝ) (u, v)) =
      (Prod.mk u ⁻¹' S).indicator (1 : (K → Fin 3 → ℝ) → ℝ) := by
    ext v; by_cases h : (u, v) ∈ S <;> simp [h]
  change (∫ v : K → Fin 3 → ℝ, S.indicator (1 : (ℝ × (K → Fin 3 → ℝ)) → ℝ) (u, v) ∂νK) = _
  rw [hslice_eq, integral_indicator_one (hS_meas.preimage measurable_prodMk_left)]
  by_cases hut : u ≤ t
  · have hpi : Prod.mk u ⁻¹' S =
        Set.univ.pi (fun _ : K ↦ {w : Fin 3 → ℝ | u < max (w 0) (max (w 1) (w 2))}) := by
      ext v; simp [S, hut]
    rw [hpi, Set.indicator_of_mem hut, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    dsimp [ν₃, μ]
    simp_rw [← measureReal_def, pi_uniformMeasure_zero_one_real_lt_max_fin_three hu,
      Finset.prod_const, Finset.card_univ, hcardK]
  · have hempty : Prod.mk u ⁻¹' S = ∅ := by ext v; simp [S, hut]
    rw [hempty, Set.indicator_of_notMem hut, measureReal_empty]

/-- Under `(hypercubeGraph d).edgeArrivalMeasure`, the probability that edge `e` is locally good
for `hypercubeGraph 2` equals `hypercubeGoodEdgeProb d`. -/
theorem edgeArrivalMeasure_real_isLocalGoodEdge_hypercube (d : ℕ)
    (e : (hypercubeGraph d).edgeSet) :
    ((hypercubeGraph d).edgeArrivalMeasure).real
        {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} =
      hypercubeGoodEdgeProb d := by
  let P := (hypercubeGraph d).edgeArrivalMeasure
  have hgt_zero : P {ω | 1 < ω e} = 0 := by
    have hreal :
        P.real ((fun ω : (hypercubeGraph d).edgeSet → ℝ ↦ ω e) ⁻¹' Set.Ioi (1 : ℝ)) = 0 := by
      rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply e) measurableSet_Ioi,
        ((hypercubeGraph d).hasLaw_eval_edgeArrivalMeasure e).map_eq, ← measureReal_def,
        uniformMeasure_zero_one_real_Ioi ⟨zero_le_one, le_rfl⟩, sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal
  have hae : ({ω | ω e ≤ 1 ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} :
      Set ((hypercubeGraph d).edgeSet → ℝ)) =ᵐ[P]
      {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} := by
    filter_upwards [ae_iff.mpr (by simpa [not_le] using hgt_zero : P {ω | ¬ ω e ≤ 1} = 0)] with ω hω
    exact ⟨And.right, fun hg ↦ ⟨hω, hg⟩⟩
  rw [← measureReal_congr hae,
    edgeArrivalMeasure_real_le_and_isLocalGoodEdge_hypercube d e ⟨zero_le_one, le_rfl⟩,
    hypercubeTruncatedGoodEdgeProb_one_right]

/-! ### 2. Good-edge counts, deterministic bounds, expectation, and variance -/

/-- Total number of locally good edges in `hypercubeGraph d` relative to `hypercubeGraph 2` under
arrival vector `ω`, defined as the sum of single-edge good indicators. -/
noncomputable def hypercubeGoodEdgeCount (d : ℕ) (ω : (hypercubeGraph d).edgeSet → ℝ) : ℝ :=
  ∑ e : (hypercubeGraph d).edgeSet,
    {ω' | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω' e}.indicator
      (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω

/-- Indicator-sum formula for `SimpleGraph.hypercubeGoodEdgeCount`. -/
theorem hypercubeGoodEdgeCount_def (d : ℕ) (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeGoodEdgeCount d ω =
      ∑ e : (hypercubeGraph d).edgeSet,
        {ω' | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω' e}.indicator
          (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω := rfl

/-- Threshold-truncated count of locally good edges in `hypercubeGraph d` arriving at or before
time `t` under `ω`. -/
noncomputable def hypercubeTruncatedGoodEdgeCount (d : ℕ) (t : ℝ)
    (ω : (hypercubeGraph d).edgeSet → ℝ) : ℝ :=
  ∑ e : (hypercubeGraph d).edgeSet,
    {ω' | ω' e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω' e}.indicator
      (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω

/-- Indicator-sum formula for `SimpleGraph.hypercubeTruncatedGoodEdgeCount`. -/
theorem hypercubeTruncatedGoodEdgeCount_def (d : ℕ) (t : ℝ)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeTruncatedGoodEdgeCount d t ω =
      ∑ e : (hypercubeGraph d).edgeSet,
        {ω' | ω' e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω' e}.indicator
          (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω := rfl

private lemma sum_indicator_one_eq_ncard {α Ω : Type*} [Fintype α] (p : α → Ω → Prop) (ω : Ω) :
    (∑ a : α, {ω' : Ω | p a ω'}.indicator (1 : Ω → ℝ) ω) = ({a : α | p a ω}.ncard : ℝ) := by
  classical
  have hsum : (∑ a : α, {ω' : Ω | p a ω'}.indicator (1 : Ω → ℝ) ω) =
      ((Finset.univ.filter fun a ↦ p a ω).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a ω <;> simp [ha]
  have hset : ((Finset.univ.filter fun a ↦ p a ω : Finset α) : Set α) = {a : α | p a ω} := by
    ext a; simp
  rw [hsum, ← Set.ncard_coe_finset, hset]

/-- `hypercubeGoodEdgeCount d ω` equals the cardinality of the set of locally good edges. -/
theorem hypercubeGoodEdgeCount_eq_ncard (d : ℕ) (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeGoodEdgeCount d ω =
      ({e : (hypercubeGraph d).edgeSet |
        (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e}.ncard : ℝ) := by
  rw [hypercubeGoodEdgeCount_def, sum_indicator_one_eq_ncard]

/-- `hypercubeTruncatedGoodEdgeCount d t ω` equals the cardinality of locally good edges with
arrival time at most `t`. -/
theorem hypercubeTruncatedGoodEdgeCount_eq_ncard (d : ℕ) (t : ℝ)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeTruncatedGoodEdgeCount d t ω =
      ({e : (hypercubeGraph d).edgeSet |
        ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e}.ncard : ℝ) := by
  rw [hypercubeTruncatedGoodEdgeCount_def, sum_indicator_one_eq_ncard]

/-- `hypercubeGoodEdgeCount d ω` is nonnegative for every `ω`. -/
theorem hypercubeGoodEdgeCount_nonneg (d : ℕ) (ω : (hypercubeGraph d).edgeSet → ℝ) :
    0 ≤ hypercubeGoodEdgeCount d ω := by rw [hypercubeGoodEdgeCount_eq_ncard]; positivity

/-- `hypercubeTruncatedGoodEdgeCount d t ω` is nonnegative for every `t` and `ω`. -/
theorem hypercubeTruncatedGoodEdgeCount_nonneg (d : ℕ) (t : ℝ)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    0 ≤ hypercubeTruncatedGoodEdgeCount d t ω := by
  rw [hypercubeTruncatedGoodEdgeCount_eq_ncard]; positivity

/-- Deterministic terminal lower bound: for injective arrival times `ω`, every locally good edge
belongs to `(hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω`, so
`hypercubeGoodEdgeCount d ω` bounds the terminal edge count from below. -/
theorem hypercubeGoodEdgeCount_le_ncard_freeProcessArrival {d : ℕ}
    {ω : (hypercubeGraph d).edgeSet → ℝ} (hω : Function.Injective ω) :
    hypercubeGoodEdgeCount d ω ≤
      (((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω).edgeSet.ncard : ℝ) := by
  rw [hypercubeGoodEdgeCount_eq_ncard]
  exact_mod_cast ncard_isLocalGoodEdge_le_freeProcessArrival (free_hypercubeGraph_two_bot d) hω

/-- Deterministic prefix lower bound: if `ω` is injective and at most `j` edges have `ω f ≤ t`,
then `hypercubeTruncatedGoodEdgeCount d t ω` bounds the accepted edge count after `j` steps along
`(hypercubeGraph d).arrivalEdgeOrdering hω`. -/
theorem hypercubeTruncatedGoodEdgeCount_le_freeProcessAcceptedCount {d : ℕ} {t : ℝ} {j : ℕ}
    {ω : (hypercubeGraph d).edgeSet → ℝ} (hω : Function.Injective ω)
    (hcard : {f : (hypercubeGraph d).edgeSet | ω f ≤ t}.ncard ≤ j) :
    hypercubeTruncatedGoodEdgeCount d t ω ≤
      ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2)
        ((hypercubeGraph d).arrivalEdgeOrdering hω) j : ℝ) := by
  rw [hypercubeTruncatedGoodEdgeCount_eq_ncard, freeProcessAcceptedCount_def]
  refine Nat.cast_le.mpr ?_
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard (fun _ ⟨e, he, hEq⟩ ↦ ?_) (Set.toFinite _)
  exact hEq ▸ mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge_of_le
    (free_hypercubeGraph_two_bot d) hω he.2 he.1 hcard

/-- `hypercubeGoodEdgeCount d` belongs to `L²((hypercubeGraph d).edgeArrivalMeasure)`. -/
theorem memLp_hypercubeGoodEdgeCount (d : ℕ) :
    MemLp (hypercubeGoodEdgeCount d) 2 (hypercubeGraph d).edgeArrivalMeasure :=
  memLp_finsetSum Finset.univ fun e _ ↦ (memLp_const (1 : ℝ)).indicator
    ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e).nullMeasurableSet

/-- `hypercubeTruncatedGoodEdgeCount d t` belongs to `L²((hypercubeGraph d).edgeArrivalMeasure)`. -/
theorem memLp_hypercubeTruncatedGoodEdgeCount (d : ℕ) (t : ℝ) :
    MemLp (hypercubeTruncatedGoodEdgeCount d t) 2 (hypercubeGraph d).edgeArrivalMeasure :=
  memLp_finsetSum Finset.univ fun e _ ↦ (memLp_const (1 : ℝ)).indicator
    (measurableSet_setOf_le_and_isLocalGoodEdge d t e).nullMeasurableSet

/-- Exact expectation of `hypercubeGoodEdgeCount d` under
`(hypercubeGraph d).edgeArrivalMeasure`. -/
theorem integral_hypercubeGoodEdgeCount (d : ℕ) :
    ∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure =
      (d * 2 ^ (d - 1) : ℝ) * hypercubeGoodEdgeProb d := by
  simp_rw [hypercubeGoodEdgeCount_def]
  rw [ProbabilityTheory.integral_sum_indicator_one _ Finset.univ _
    (fun e _ ↦ (hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)]
  simp_rw [edgeArrivalMeasure_real_isLocalGoodEdge_hypercube]
  rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, ncard_edgeSet_hypercubeGraph,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Non-asymptotic lower bound `(3 / 8) * d ^ (2 / 3) * 2 ^ d` on the expected good-edge count for
every `1 ≤ d`. -/
theorem three_eighths_mul_le_integral_hypercubeGoodEdgeCount {d : ℕ} (hd : 1 ≤ d) :
    (3 / 8) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
      ∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure := by
  rw [integral_hypercubeGoodEdgeCount]
  exact three_eighths_mul_rpow_two_thirds_mul_two_pow_le hd

private lemma nat_mul_rpow_neg_one_third {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) = (d : ℝ) ^ ((2 : ℝ) / 3) := by
  calc (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)
      = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    _ = (d : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) :=
        (Real.rpow_add (by positivity : (0 : ℝ) < d) _ _).symm
    _ = (d : ℝ) ^ ((2 : ℝ) / 3) := by norm_num

private lemma two_pow_eq_two_mul_pred {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']

/-- Explicit upper bound `3 * d ^ (2 / 3) * 2 ^ (d - 1)` on the expected good-edge count for every
`1 ≤ d`. -/
theorem integral_hypercubeGoodEdgeCount_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure ≤
      3 * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1) := by
  rw [integral_hypercubeGoodEdgeCount]
  have hmul := mul_le_mul_of_nonneg_left (hypercubeGoodEdgeProb_le_three_mul_rpow hd)
    (by positivity : (0 : ℝ) ≤ (d * 2 ^ (d - 1) : ℝ))
  have hrhs : (d * 2 ^ (d - 1) : ℝ) * (3 * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      3 * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1) := by
    rw [show (d * 2 ^ (d - 1) : ℝ) * (3 * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      3 * ((d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)) * (2 : ℝ) ^ (d - 1) by ring,
      nat_mul_rpow_neg_one_third hd]
  linarith

/-- Exact expectation of `hypercubeTruncatedGoodEdgeCount d t` for `t ∈ [0, 1]`. -/
theorem integral_hypercubeTruncatedGoodEdgeCount (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, hypercubeTruncatedGoodEdgeCount d t ω ∂(hypercubeGraph d).edgeArrivalMeasure =
      (d * 2 ^ (d - 1) : ℝ) * hypercubeTruncatedGoodEdgeProb d t := by
  simp_rw [hypercubeTruncatedGoodEdgeCount_def]
  rw [ProbabilityTheory.integral_sum_indicator_one _ Finset.univ _
    (fun e _ ↦ measurableSet_setOf_le_and_isLocalGoodEdge d t e)]
  simp_rw [edgeArrivalMeasure_real_le_and_isLocalGoodEdge_hypercube d _ ht]
  rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, ncard_edgeSet_hypercubeGraph,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Non-asymptotic Bernoulli lower bound on the expected truncated good-edge count at threshold
`α * d ^ (-1 / 3)` for `1 ≤ d` and `α ∈ [0, 1]`. -/
theorem half_mul_sub_quartic_le_integral_hypercubeTruncatedGoodEdgeCount {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2) * (α - α ^ 4 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
      ∫ ω, hypercubeTruncatedGoodEdgeCount d (α * (d : ℝ) ^ (-(1 : ℝ) / 3)) ω
        ∂(hypercubeGraph d).edgeArrivalMeasure := by
  have ht₀ : (d : ℝ) ^ (-(1 : ℝ) / 3) ∈ Set.Icc (0 : ℝ) 1 := rpow_neg_one_third_mem_Icc hd
  have ht : α * (d : ℝ) ^ (-(1 : ℝ) / 3) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα.1 ht₀.1, (mul_le_of_le_one_right hα.1 ht₀.2).trans hα.2⟩
  rw [integral_hypercubeTruncatedGoodEdgeCount d ht]
  have hmul := mul_le_mul_of_nonneg_left
    (sub_quartic_div_four_mul_rpow_le_hypercubeTruncatedGoodEdgeProb hd hα)
    (by positivity : (0 : ℝ) ≤ (d * 2 ^ (d - 1) : ℝ))
  have hlhs : (d * 2 ^ (d - 1) : ℝ) * ((α - α ^ 4 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      (1 / 2) * (α - α ^ 4 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d := by
    rw [two_pow_eq_two_mul_pred hd, ← nat_mul_rpow_neg_one_third hd]; ring
  linarith

private lemma measurableSet_blockSigma_le_and_isLocalGoodEdge (d : ℕ) (t : ℝ)
    (e : (hypercubeGraph d).edgeSet) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun (g : (hypercubeGraph d).edgeSet) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦ ω g)
      (hypercubeSquareNeighborhood e : Set (hypercubeGraph d).edgeSet)]
      {ω : (hypercubeGraph d).edgeSet → ℝ |
        ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e} := by
  obtain ⟨x, i, he_val⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp e.2
  have he : e = ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ :=
    Subtype.ext he_val
  subst he
  let e₀ : (hypercubeGraph d).edgeSet :=
    ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩
  let Z : (hypercubeGraph d).edgeSet → ((hypercubeGraph d).edgeSet → ℝ) → ℝ := fun g ω ↦ ω g
  let 𝔪 := TauCeti.Probability.blockSigma Z
    (hypercubeSquareNeighborhood e₀ : Set (hypercubeGraph d).edgeSet)
  have hZe : Measurable[𝔪] (Z e₀) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Finset.mem_coe.mpr (self_mem_hypercubeSquareNeighborhood e₀))
  have hZother : ∀ (k : ↥(Finset.univ.erase i)) (r : Fin 3),
      Measurable[𝔪] (Z (hypercubeSquareOtherMap x i (k, r))) := fun k r ↦
    TauCeti.Probability.measurable_blockSigma_of_mem <| Finset.mem_coe.mpr <| by
      rw [hypercubeSquareNeighborhood_incidentEdge]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (k, r)))
  have heq : {ω : (hypercubeGraph d).edgeSet → ℝ |
      ω e₀ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₀} =
      (Z e₀ ⁻¹' Set.Iic t) ∩ ⋂ k : ↥(Finset.univ.erase i),
        {ω | Z e₀ ω < max (Z (hypercubeSquareOtherMap x i (k, 0)) ω)
          (max (Z (hypercubeSquareOtherMap x i (k, 1)) ω)
            (Z (hypercubeSquareOtherMap x i (k, 2)) ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_iInter,
      ← isHypercubeGoodEdge_iff_isLocalGoodEdge, e₀, isHypercubeGoodEdge_incidentEdge_iff, Z]
  rw [heq]
  exact (measurableSet_Iic.preimage hZe).inter (@MeasurableSet.iInter _ _ 𝔪 _ _ fun k ↦
    (hZe.prodMk ((hZother k 0).max ((hZother k 1).max (hZother k 2)))) measurableSet_lt')

private lemma edgeArrivalMeasure_real_inter_le_and_isLocalGoodEdge_of_disjoint {d : ℕ} {t : ℝ}
    {e₁ e₂ : (hypercubeGraph d).edgeSet}
    (hdisj : Disjoint (hypercubeSquareNeighborhood e₁) (hypercubeSquareNeighborhood e₂)) :
    ((hypercubeGraph d).edgeArrivalMeasure).real
        ({ω | ω e₁ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₁} ∩
          {ω | ω e₂ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₂}) =
      ((hypercubeGraph d).edgeArrivalMeasure).real
          {ω | ω e₁ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₁} *
        ((hypercubeGraph d).edgeArrivalMeasure).real
          {ω | ω e₂ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₂} := by
  have hind : IndepSet
      {ω | ω e₁ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₁}
      {ω | ω e₂ ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e₂}
      (hypercubeGraph d).edgeArrivalMeasure :=
    (TauCeti.Probability.indep_blockSigma_of_disjoint
      (hypercubeGraph d).iIndepFun_eval_edgeArrivalMeasure (fun g ↦ measurable_pi_apply g)
      (Finset.disjoint_coe.mpr hdisj)).indepSet_of_measurableSet
      (measurableSet_blockSigma_le_and_isLocalGoodEdge d t e₁)
      (measurableSet_blockSigma_le_and_isLocalGoodEdge d t e₂)
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]

private lemma variance_sum_hypercube_local_indicator_le (d : ℕ)
    (E : (hypercubeGraph d).edgeSet → Set ((hypercubeGraph d).edgeSet → ℝ))
    (hE : ∀ e, MeasurableSet (E e))
    (hdisj_indep : ∀ e f : (hypercubeGraph d).edgeSet,
      Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f) →
      ((hypercubeGraph d).edgeArrivalMeasure).real (E e ∩ E f) =
        ((hypercubeGraph d).edgeArrivalMeasure).real (E e) *
          ((hypercubeGraph d).edgeArrivalMeasure).real (E f)) :
    Var[fun ω ↦ ∑ e : (hypercubeGraph d).edgeSet,
        (E e).indicator (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω;
      (hypercubeGraph d).edgeArrivalMeasure] ≤
      (∫ ω, (∑ e : (hypercubeGraph d).edgeSet,
          (E e).indicator (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω)
        ∂(hypercubeGraph d).edgeArrivalMeasure) + 9 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by
  classical
  let P := (hypercubeGraph d).edgeArrivalMeasure
  have hvar := ProbabilityTheory.variance_sum_indicator_one_le (P := P)
    (Finset.univ : Finset (hypercubeGraph d).edgeSet) (A := E) (fun e _ ↦ hE e)
  rw [ProbabilityTheory.integral_sum_indicator_one P Finset.univ E (fun e _ ↦ hE e)]
  refine hvar.trans (add_le_add le_rfl ?_)
  have hrow : ∀ (e : (hypercubeGraph d).edgeSet) (dec : DecidablePred (fun j ↦ j ≠ e)),
      (∑ j ∈ @Finset.filter _ (fun j ↦ j ≠ e) dec Finset.univ,
        (P.real (E e ∩ E j) - P.real (E e) * P.real (E j))) ≤ 9 * (d : ℝ) ^ 2 := fun e dec ↦ by
    let ov := Finset.univ.filter fun f : (hypercubeGraph d).edgeSet ↦
      f ≠ e ∧ ¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f)
    have hsplit : ∑ j ∈ @Finset.filter _ (fun j ↦ j ≠ e) dec Finset.univ,
        (P.real (E e ∩ E j) - P.real (E e) * P.real (E j)) ≤ ∑ _f ∈ ov, (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (@Finset.filter _ (fun j ↦ j ≠ e) dec Finset.univ)
        (fun f ↦ ¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f))]
      have hzero : ∑ f ∈ (@Finset.filter _ (fun j ↦ j ≠ e) dec Finset.univ).filter
          (fun f ↦ ¬¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f)),
          (P.real (E e ∩ E f) - P.real (E e) * P.real (E f)) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          rw [hdisj_indep e f (not_not.mp (Finset.mem_filter.mp hf).2), sub_self]
      have hov_eq : (@Finset.filter _ (fun j ↦ j ≠ e) dec Finset.univ).filter
          (fun f ↦ ¬ Disjoint (hypercubeSquareNeighborhood e) (hypercubeSquareNeighborhood f)) =
          ov := by ext f; simp [ov]
      rw [hzero, add_zero, hov_eq]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      linarith [measureReal_le_one (μ := P) (s := E e ∩ E f),
        mul_nonneg (measureReal_nonneg (μ := P) (s := E e))
          (measureReal_nonneg (μ := P) (s := E f))]
    have hcard : (#ov : ℝ) ≤ 9 * (d : ℝ) ^ 2 := by
      exact_mod_cast card_filter_not_disjoint_hypercubeSquareNeighborhood_le e
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
    exact hsplit.trans hcard
  refine le_trans (Finset.sum_le_sum (g := fun _ : (hypercubeGraph d).edgeSet ↦ 9 * (d : ℝ) ^ 2)
    fun e _ ↦ hrow e _) ?_
  calc ∑ _e : (hypercubeGraph d).edgeSet, (9 * (d : ℝ) ^ 2)
      = (d * 2 ^ (d - 1) : ℝ) * (9 * (d : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard,
          ncard_edgeSet_hypercubeGraph, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = 9 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (d - 1) := by ring
    _ ≤ 9 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.sub_le d 1)) (by positivity)

/-- Variance bound for the total good-edge count `hypercubeGoodEdgeCount d`: for every `d : ℕ`,
`Var(A) ≤ E(A) + 9 * d ^ 3 * 2 ^ d`. -/
theorem variance_hypercubeGoodEdgeCount_le (d : ℕ) :
    Var[hypercubeGoodEdgeCount d; (hypercubeGraph d).edgeArrivalMeasure] ≤
      (∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure) +
        9 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d :=
  variance_sum_hypercube_local_indicator_le d
    (fun e ↦ {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e})
    (fun e ↦ (hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)
    (fun _ _ hdisj ↦ edgeArrivalMeasure_real_inter_isLocalGoodEdge_of_disjoint <| by
      rwa [← coe_hypercubeSquareNeighborhood, ← coe_hypercubeSquareNeighborhood,
        Finset.disjoint_coe])

/-- Variance bound for the threshold-truncated good-edge count
`hypercubeTruncatedGoodEdgeCount d t`: for every `d : ℕ` and `t : ℝ`,
`Var(A_t) ≤ E(A_t) + 9 * d ^ 3 * 2 ^ d`. -/
theorem variance_hypercubeTruncatedGoodEdgeCount_le (d : ℕ) (t : ℝ) :
    Var[hypercubeTruncatedGoodEdgeCount d t; (hypercubeGraph d).edgeArrivalMeasure] ≤
      (∫ ω, hypercubeTruncatedGoodEdgeCount d t ω ∂(hypercubeGraph d).edgeArrivalMeasure) +
        9 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d :=
  variance_sum_hypercube_local_indicator_le d
    (fun e ↦ {ω | ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e})
    (fun e ↦ measurableSet_setOf_le_and_isLocalGoodEdge d t e)
    (fun _ _ hdisj ↦ edgeArrivalMeasure_real_inter_le_and_isLocalGoodEdge_of_disjoint hdisj)

private lemma integral_sum_indicator_hypercube_le (d : ℕ)
    (E : (hypercubeGraph d).edgeSet → Set ((hypercubeGraph d).edgeSet → ℝ))
    (hE : ∀ e, MeasurableSet (E e)) :
    ∫ ω, (∑ e : (hypercubeGraph d).edgeSet,
        (E e).indicator (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω)
      ∂(hypercubeGraph d).edgeArrivalMeasure ≤ (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by
  rw [ProbabilityTheory.integral_sum_indicator_one _ Finset.univ E (fun e _ ↦ hE e)]
  have hd_pow : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
  calc (∑ e : (hypercubeGraph d).edgeSet, ((hypercubeGraph d).edgeArrivalMeasure).real (E e))
      ≤ ∑ _e : (hypercubeGraph d).edgeSet, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
    _ = ((d * 2 ^ (d - 1) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard,
          ncard_edgeSet_hypercubeGraph, nsmul_eq_mul, mul_one]
    _ ≤ ((d ^ 3 * 2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hd_pow (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))
    _ = (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by push_cast; rfl

private lemma variance_hypercubeGoodEdgeCount_le_ten (d : ℕ) :
    Var[hypercubeGoodEdgeCount d; (hypercubeGraph d).edgeArrivalMeasure] ≤
      10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by
  have hm := integral_sum_indicator_hypercube_le d
    (fun e ↦ {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e})
    (fun e ↦ (hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)
  simp_rw [← hypercubeGoodEdgeCount_def] at hm; linarith [variance_hypercubeGoodEdgeCount_le d]

private lemma variance_hypercubeTruncatedGoodEdgeCount_le_ten (d : ℕ) (t : ℝ) :
    Var[hypercubeTruncatedGoodEdgeCount d t; (hypercubeGraph d).edgeArrivalMeasure] ≤
      10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by
  have hm := integral_sum_indicator_hypercube_le d
    (fun e ↦ {ω | ω e ≤ t ∧ (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω e})
    (fun e ↦ measurableSet_setOf_le_and_isLocalGoodEdge d t e)
  simp_rw [← hypercubeTruncatedGoodEdgeCount_def] at hm
  linarith [variance_hypercubeTruncatedGoodEdgeCount_le d t]

private lemma one_le_rpow_two_thirds {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) :=
  Real.one_le_rpow (by exact_mod_cast hd) (by positivity)

private lemma tendsto_const_mul_cube_div_two_pow (C : ℝ) :
    Tendsto (fun d : ℕ ↦ C * ((d : ℝ) ^ 3 / (2 : ℝ) ^ d)) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)).const_mul C

/-- Second-moment relative variance decay `Var(A) / E(A) ^ 2 → 0` as `d → ∞` for
`hypercubeGoodEdgeCount d`. -/
theorem tendsto_variance_hypercubeGoodEdgeCount_div_sq_integral :
    Tendsto (fun d : ℕ ↦
      Var[hypercubeGoodEdgeCount d; (hypercubeGraph d).edgeArrivalMeasure] /
        (∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure) ^ 2)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    (tendsto_const_mul_cube_div_two_pow (640 / 9))
  filter_upwards [eventually_ge_atTop 1] with d hd
  let m := ∫ ω, hypercubeGoodEdgeCount d ω ∂(hypercubeGraph d).edgeArrivalMeasure
  have hm_low : (3 / 8) * (2 : ℝ) ^ d ≤ m :=
    (mul_le_mul_of_nonneg_right
      (by linarith [one_le_rpow_two_thirds hd] : (3 / 8 : ℝ) ≤ (3 / 8) * (d : ℝ) ^ ((2 : ℝ) / 3))
      (by positivity)).trans (three_eighths_mul_le_integral_hypercubeGoodEdgeCount hd)
  calc Var[hypercubeGoodEdgeCount d; (hypercubeGraph d).edgeArrivalMeasure] / m ^ 2
      ≤ (10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d) / ((3 / 8) * (2 : ℝ) ^ d) ^ 2 :=
        div_le_div₀ (by positivity) (variance_hypercubeGoodEdgeCount_le_ten d) (by positivity)
          (pow_le_pow_left₀ (by positivity) hm_low 2)
    _ = (640 / 9 : ℝ) * ((d : ℝ) ^ 3 / (2 : ℝ) ^ d) := by
        have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2ne]; norm_num

/-! ### 3. High-probability terminal lower bounds, `Θ`-window, and prefix refinement -/

private lemma edgeArrivalMeasure_compl_le_ten_div_sq {d : ℕ}
    {X : ((hypercubeGraph d).edgeSet → ℝ) → ℝ}
    (hX : MemLp X 2 (hypercubeGraph d).edgeArrivalMeasure)
    (hvar : Var[X; (hypercubeGraph d).edgeArrivalMeasure] ≤ 10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d)
    {A : Set ((hypercubeGraph d).edgeSet → ℝ)} {δ κ : ℝ} (hκ : 0 < κ)
    (hκδ : κ * (2 : ℝ) ^ d ≤ δ)
    (hsub : Aᶜ ⊆ {ω | δ ≤ |X ω - ∫ x, X x ∂(hypercubeGraph d).edgeArrivalMeasure|}) :
    ((hypercubeGraph d).edgeArrivalMeasure).real Aᶜ ≤
      (10 / κ ^ 2) * ((d : ℝ) ^ 3 / (2 : ℝ) ^ d) := by
  let P := (hypercubeGraph d).edgeArrivalMeasure
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hκδ
  calc P.real Aᶜ
      ≤ P.real {ω | δ ≤ |X ω - ∫ x, X x ∂P|} := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Var[X; P] / δ ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg X P) (sq_nonneg δ))
          (meas_ge_le_variance_div_sq hX hδ)
    _ ≤ (10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d) / (κ * (2 : ℝ) ^ d) ^ 2 :=
        div_le_div₀ (by positivity) hvar (by positivity) (pow_le_pow_left₀ (by positivity) hκδ 2)
    _ = (10 / κ ^ 2) * ((d : ℝ) ^ 3 / (2 : ℝ) ^ d) := by
        have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2ne, hκ.ne']

private lemma tendsto_probReal_one_of_compl_le {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {A : ∀ d, Set (Ω d)} (hA : ∀ᶠ d in atTop, MeasurableSet (A d))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ᶠ d in atTop, (P d).real (A d)ᶜ ≤ u d) :
    Tendsto (fun d ↦ (P d).real (A d)) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun d ↦ (P d).real (A d)ᶜ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle hu
  have heq : (fun d ↦ (P d).real (A d)) =ᶠ[atTop] fun d ↦ 1 - (P d).real (A d)ᶜ := by
    filter_upwards [hA] with d hm; linarith [probReal_compl_eq_one_sub (μ := P d) hm]
  exact ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl :
    Tendsto (fun d ↦ 1 - (P d).real (A d)ᶜ) atTop (𝓝 1))).congr' heq.symm

private lemma tendsto_compl_gt_of_mean_ge_of_var_le
    (X : ∀ d : ℕ, ((hypercubeGraph d).edgeSet → ℝ) → ℝ)
    (hLp : ∀ d : ℕ, MemLp (X d) 2 (hypercubeGraph d).edgeArrivalMeasure) {c γ : ℝ} (hcγ : c < γ)
    (hmean : ∀ d : ℕ, 1 ≤ d →
      γ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
        ∫ ω, X d ω ∂(hypercubeGraph d).edgeArrivalMeasure)
    (hvar : ∀ d : ℕ,
      Var[X d; (hypercubeGraph d).edgeArrivalMeasure] ≤ 10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).edgeArrivalMeasure).real
      {ω | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < X d ω}ᶜ) atTop (𝓝 0) := by
  let η : ℝ := γ - c
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_mul_cube_div_two_pow (10 / η ^ 2))
  filter_upwards [eventually_ge_atTop 1] with d hd
  let δ := η * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d
  have hm_low := hmean d hd
  have hη : 0 < η := sub_pos.mpr hcγ
  have hδ_low : η * (2 : ℝ) ^ d ≤ δ := mul_le_mul_of_nonneg_right
    (by nlinarith [one_le_rpow_two_thirds hd] : η ≤ η * (d : ℝ) ^ ((2 : ℝ) / 3)) (by positivity)
  refine edgeArrivalMeasure_compl_le_ten_div_sq (hLp d) (hvar d) hη hδ_low fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
  have h1 : c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d + δ =
      γ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d := by dsimp [δ, η]; ring
  exact (by linarith : δ ≤ -(X d ω - ∫ x, X d x ∂(hypercubeGraph d).edgeArrivalMeasure)).trans
    (neg_le_abs _)

/-- For every `c < 3 / 8`, with high probability as `d → ∞`, the total good-edge count
`hypercubeGoodEdgeCount d` strictly exceeds `c * d ^ (2 / 3) * 2 ^ d`. -/
theorem tendsto_hypercubeGoodEdgeCount_gt_of_lt_three_eighths {c : ℝ} (hc : c < 3 / 8) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).edgeArrivalMeasure).real
      {ω | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < hypercubeGoodEdgeCount d ω})
      atTop (𝓝 1) :=
  tendsto_probReal_one_of_compl_le
    (Eventually.of_forall fun d ↦ measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun e _ ↦ measurable_const.indicator
        ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)))
    (tendsto_compl_gt_of_mean_ge_of_var_le hypercubeGoodEdgeCount memLp_hypercubeGoodEdgeCount hc
      (fun _ hd ↦ three_eighths_mul_le_integral_hypercubeGoodEdgeCount hd)
      variance_hypercubeGoodEdgeCount_le_ten)
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- **Sharp-constant terminal edge-count lower bound (`c < 3 / 8`)**: for every `c < 3 / 8`, with
high probability as `d → ∞`, the saturated subgraph generated by the
`(hypercubeGraph d, hypercubeGraph 2)`-free process has strictly more than
`c * d ^ (2 / 3) * 2 ^ d` edges. -/
theorem tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_three_eighths {c : ℝ}
    (hc : c < 3 / 8) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G : SimpleGraph (Fin d → Bool) |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)})
      atTop (𝓝 1) := by
  have hcompl := tendsto_compl_gt_of_mean_ge_of_var_le hypercubeGoodEdgeCount
    memLp_hypercubeGoodEdgeCount hc
    (fun _ hd ↦ three_eighths_mul_le_integral_hypercubeGoodEdgeCount hd)
    variance_hypercubeGoodEdgeCount_le_ten
  refine tendsto_probReal_one_of_compl_le (Eventually.of_forall fun _ ↦ .of_discrete) hcompl ?_
  refine Eventually.of_forall fun d ↦ ?_
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let B : Set (SimpleGraph (Fin d → Bool)) :=
    {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)}
  let Egood : Set ((hypercubeGraph d).edgeSet → ℝ) :=
    {ω | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < hypercubeGoodEdgeCount d ω}
  have hpull : ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real B =
      P.real ((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ⁻¹' B) := by
    rw [← (hypercubeGraph d).map_freeProcessArrival_edgeArrivalMeasure (hypercubeGraph 2),
      measureReal_def,
      Measure.map_apply ((hypercubeGraph d).measurable_freeProcessArrival (hypercubeGraph 2))
        (Set.toFinite B).measurableSet,
      ← measureReal_def]
  have hae_inj : (Egood ∩ (hypercubeGraph d).injEdgeArrivalSet : Set _) =ᵐ[P] Egood := by
    have hnull : P (hypercubeGraph d).injEdgeArrivalSetᶜ = 0 :=
      (prob_compl_eq_zero_iff (hypercubeGraph d).measurableSet_injEdgeArrivalSet).mpr
        (hypercubeGraph d).edgeArrivalMeasure_injEdgeArrivalSet
    filter_upwards [ae_iff.mpr hnull] with ω hω
    exact ⟨And.left, fun hg ↦ ⟨hg, hω⟩⟩
  have hsub : Egood ∩ (hypercubeGraph d).injEdgeArrivalSet ⊆
      (hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ⁻¹' B := fun _ ⟨hg, hinj⟩ ↦
    lt_of_lt_of_le hg (hypercubeGoodEdgeCount_le_ncard_freeProcessArrival
      (mem_injEdgeArrivalSet.mp hinj))
  have hle : P.real Egood ≤ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real B := by
    rw [hpull, ← measureReal_congr hae_inj]; exact measureReal_mono hsub (measure_ne_top P _)
  have hEgood_meas : MeasurableSet Egood := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun e _ ↦ measurable_const.indicator
      ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e))
  rw [probReal_compl_eq_one_sub .of_discrete, probReal_compl_eq_one_sub hEgood_meas]; linarith

/-- **Sharp `c < e⁻¹` terminal edge-count lower bound**: for every `c < (Real.exp 1)⁻¹`, with high
probability as `d → ∞`, the saturated subgraph generated by the
`(hypercubeGraph d, hypercubeGraph 2)`-free process has strictly more than
`c * d ^ (2 / 3) * 2 ^ d` edges. -/
theorem tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G : SimpleGraph (Fin d → Bool) |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)})
      atTop (𝓝 1) :=
  tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_three_eighths
    (hc.trans inv_exp_one_lt_three_eighths)

private lemma one_third_lt_inv_exp_one : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  have hexp : (Real.exp (-1 / 6)) ^ 6 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg]
  linarith [show (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 by norm_num, hexp ▸ h6]

/-- **Main edge-count lower bound for the hypercube $Q_2$-free process**: there exists a positive
constant `c > 0` such that with high probability as `d → ∞`, the terminal graph generated by the
`(hypercubeGraph d, hypercubeGraph 2)`-free process has strictly more than
`c * d ^ (2 / 3) * 2 ^ d` edges. -/
theorem exists_pos_tendsto_hypercubeFreeProcess_ncard_edgeSet_gt :
    ∃ c > (0 : ℝ), Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G : SimpleGraph (Fin d → Bool) |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)}) atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num,
    tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_inv_exp_one one_third_lt_inv_exp_one⟩

/-- Explicit two-sided concentration window for `hypercubeGoodEdgeCount d`: for every
`c₁ < 3 / 4` and `3 < c₂`, with high probability as `d → ∞`,
`c₁ * d ^ (2 / 3) * 2 ^ (d - 1) ≤ A ≤ c₂ * d ^ (2 / 3) * 2 ^ (d - 1)`. -/
theorem tendsto_hypercubeGoodEdgeCount_window {c₁ c₂ : ℝ} (hc₁ : c₁ < 3 / 4) (hc₂ : 3 < c₂) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).edgeArrivalMeasure).real
      {ω | c₁ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ) ≤ hypercubeGoodEdgeCount d ω ∧
        hypercubeGoodEdgeCount d ω ≤ c₂ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)})
      atTop (𝓝 1) := by
  let η : ℝ := min (3 / 4 - c₁) (c₂ - 3)
  have hη : 0 < η := lt_min (sub_pos.mpr hc₁) (sub_pos.mpr hc₂)
  have hmeas_count : ∀ d : ℕ, Measurable (hypercubeGoodEdgeCount d) := fun d ↦
    Finset.measurable_sum _ fun e _ ↦ measurable_const.indicator
      ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) e)
  refine tendsto_probReal_one_of_compl_le
    (Eventually.of_forall fun d ↦ (measurableSet_le measurable_const (hmeas_count d)).inter
      (measurableSet_le (hmeas_count d) measurable_const))
    (tendsto_const_mul_cube_div_two_pow (10 / (η / 2) ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let m := ∫ ω, hypercubeGoodEdgeCount d ω ∂P
  let S := (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)
  let δ := η * S
  have hm_low : (3 / 4) * S ≤ m := by
    have h := three_eighths_mul_le_integral_hypercubeGoodEdgeCount hd
    dsimp [S, m] at h ⊢
    linarith [show (3 / 8) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d =
      (3 / 4) * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)) by
        rw [two_pow_eq_two_mul_pred hd]; ring]
  have hm_high : m ≤ 3 * S := by simpa [m, S, mul_assoc] using integral_hypercubeGoodEdgeCount_le hd
  have hδ_low : (η / 2) * (2 : ℝ) ^ d ≤ δ := by
    have hηd : η ≤ η * (d : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith [one_le_rpow_two_thirds hd]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1 : ℕ) := by positivity
    dsimp [δ, S]; rw [two_pow_eq_two_mul_pred hd]; nlinarith
  refine edgeArrivalMeasure_compl_le_ten_div_sq (memLp_hypercubeGoodEdgeCount d)
    (variance_hypercubeGoodEdgeCount_le_ten d) (half_pos hη) hδ_low fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω ⊢
  have hS_nn : 0 ≤ S := by positivity
  rcases hω with hlow | hhigh
  · have hη₁ : η * S ≤ (3 / 4 - c₁) * S := mul_le_mul_of_nonneg_right (min_le_left _ _) hS_nn
    have hcS : c₁ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ) = c₁ * S := by dsimp [S]; ring
    exact (by dsimp [δ]; linarith : δ ≤ -(hypercubeGoodEdgeCount d ω - m)).trans (neg_le_abs _)
  · have hη₂ : η * S ≤ (c₂ - 3) * S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS_nn
    have hcS : c₂ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ) = c₂ * S := by dsimp [S]; ring
    exact (by dsimp [δ]; linarith : δ ≤ hypercubeGoodEdgeCount d ω - m).trans (le_abs_self _)

/-- **Two-sided good-edge concentration (`A = Θ(d ^ (2 / 3) * 2 ^ (d - 1))` WHP)**: there exist
constants `c₁ > 0` and `c₂ > 0` such that `hypercubeGoodEdgeCount d` lies in
`[c₁ * d ^ (2 / 3) * 2 ^ (d - 1), c₂ * d ^ (2 / 3) * 2 ^ (d - 1)]` with probability tending to `1`
as `d → ∞`. -/
theorem exists_pos_tendsto_hypercubeGoodEdgeCount_window :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).edgeArrivalMeasure).real
        {ω | c₁ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ) ≤ hypercubeGoodEdgeCount d ω ∧
          hypercubeGoodEdgeCount d ω ≤ c₂ * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)})
        atTop (𝓝 1) :=
  ⟨1 / 2, by norm_num, 4, by norm_num,
    tendsto_hypercubeGoodEdgeCount_window (by norm_num) (by norm_num)⟩

private lemma measurable_dite_arrivalEdgeOrdering_prefix (d j : ℕ) :
    Measurable (fun ω : (hypercubeGraph d).edgeSet → ℝ ↦
      @dite _ (Function.Injective ω) (Classical.propDecidable _)
        (fun hω ↦ (hypercubeGraph d).freeProcessGreedyPrefix (hypercubeGraph 2)
          ((hypercubeGraph d).arrivalEdgeOrdering hω) j)
        (fun _ ↦ ⊥)) := by
  classical
  let H := hypercubeGraph d
  let g : EdgeOrdering H.edgeSet → SimpleGraph (Fin d → Bool) :=
    fun π ↦ H.freeProcessGreedyPrefix (hypercubeGraph 2) π j
  refine measurable_to_countable' fun G ↦ ?_
  let ch : EdgeOrdering H.edgeSet → Set (H.edgeSet → ℝ) := fun π ↦ {ω | StrictMono (ω ∘ π)}
  have hch_meas : ∀ π : EdgeOrdering H.edgeSet, MeasurableSet (ch π) := fun π ↦ by
    have heq : ch π = ⋂ (k₁ : Fin H.edgeSet.ncard) (k₂ : Fin H.edgeSet.ncard) (_ : k₁ < k₂),
        {ω : H.edgeSet → ℝ | ω (π k₁) < ω (π k₂)} := by ext ω; simp [ch, StrictMono]
    rw [heq]
    exact MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply (π k₁)) (measurable_pi_apply (π k₂))
  have hch_iff : ∀ (π : EdgeOrdering H.edgeSet) (ω : H.edgeSet → ℝ),
      ω ∈ ch π ↔ ∃ hω : Function.Injective ω, H.arrivalEdgeOrdering hω = π := fun π ω ↦ by
    refine ⟨fun hπ ↦ ?_, fun ⟨hω, hEq⟩ ↦ hEq ▸ H.strictMono_comp_arrivalEdgeOrdering hω⟩
    have hω : Function.Injective ω := fun e₁ e₂ heq ↦ by
      have hcomp : (ω ∘ π) (π.symm e₁) = (ω ∘ π) (π.symm e₂) := by simp [heq]
      simpa using congrArg π (hπ.injective hcomp)
    exact ⟨hω, (eq_arrivalEdgeOrdering_of_strictMono hω hπ).symm⟩
  have hpre : (fun ω : H.edgeSet → ℝ ↦
      @dite _ (Function.Injective ω) (Classical.propDecidable _)
        (fun hω ↦ g (H.arrivalEdgeOrdering hω)) (fun _ ↦ ⊥)) ⁻¹' {G} =
      (⋃ (π : EdgeOrdering H.edgeSet) (_ : g π = G), ch π) ∪
        (if (⊥ : SimpleGraph (Fin d → Bool)) = G then H.injEdgeArrivalSetᶜ else ∅) := by
    ext ω; by_cases hω : Function.Injective ω
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        hch_iff, dite_eq_left hω]
      refine ⟨fun h ↦ Or.inl ⟨H.arrivalEdgeOrdering hω, h, hω, rfl⟩, fun h ↦ h.elim ?_ ?_⟩
      · rintro ⟨_, hg, _, hπ⟩; exact hπ ▸ hg
      · intro h2; split_ifs at h2 <;> simp [mem_injEdgeArrivalSet, hω] at h2
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        hch_iff, dite_eq_right hω]
      split_ifs with hb
      · exact ⟨fun _ ↦ Or.inr hω, fun _ ↦ hb⟩
      · exact ⟨fun h ↦ (hb h).elim,
          fun h ↦ h.elim (fun ⟨_, _, hω', _⟩ ↦ (hω hω').elim) False.elim⟩
  change MeasurableSet ((fun ω : H.edgeSet → ℝ ↦
      @dite _ (Function.Injective ω) (Classical.propDecidable _)
        (fun hω ↦ g (H.arrivalEdgeOrdering hω)) (fun _ ↦ ⊥)) ⁻¹' {G})
  rw [hpre]
  refine (MeasurableSet.iUnion fun π ↦ MeasurableSet.iUnion fun _ ↦ hch_meas π).union ?_
  split_ifs
  exacts [H.measurableSet_injEdgeArrivalSet.compl, MeasurableSet.empty]

private lemma tendsto_edgeArrivalMeasure_ncard_le_prefix_compl {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).edgeArrivalMeasure).real
      {ω | {f : (hypercubeGraph d).edgeSet |
          ω f ≤ α * (d : ℝ) ^ (-(1 : ℝ) / 3)}.ncard ≤
        ⌊(d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)⌋₊}ᶜ) atTop (𝓝 0) := by
  let β : ℝ := (1 - α) / 4
  have hβ : 0 < β := by dsimp [β]; linarith [hα.2]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_mul_cube_div_two_pow (10 / β ^ 2))
  have hpow_large : ∀ᶠ d : ℕ in atTop, 2 / (1 - α) ≤ (2 : ℝ) ^ (d - 1 : ℕ) := by
    have hdiv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop 1,
      hdiv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 - α) / 4))] with d hd hsmall
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4),
      two_pow_eq_two_mul_pred hd] at hsmall
    rw [div_le_iff₀ (sub_pos.mpr hα.2)]; linarith
  filter_upwards [eventually_ge_atTop 1, hpow_large] with d hd hlarge
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let t := α * (d : ℝ) ^ (-(1 : ℝ) / 3)
  let S := (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)
  let δ := β * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d
  let N : ((hypercubeGraph d).edgeSet → ℝ) → ℝ := fun ω ↦
    ∑ f : (hypercubeGraph d).edgeSet,
      {ω' | ω' f ≤ t}.indicator (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω
  have hN_eq : ∀ ω, N ω = ({f : (hypercubeGraph d).edgeSet | ω f ≤ t}.ncard : ℝ) := fun ω ↦
    sum_indicator_one_eq_ncard (fun (f : (hypercubeGraph d).edgeSet) ω' ↦ ω' f ≤ t) ω
  have ht₀ : (d : ℝ) ^ (-(1 : ℝ) / 3) ∈ Set.Icc (0 : ℝ) 1 := rpow_neg_one_third_mem_Icc hd
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα.1.le ht₀.1, (mul_le_of_le_one_right hα.1.le ht₀.2).trans hα.2.le⟩
  have hprob_f : ∀ f : (hypercubeGraph d).edgeSet, P.real {ω | ω f ≤ t} = t := fun f ↦ by
    change P.real ((fun ω : (hypercubeGraph d).edgeSet → ℝ ↦ ω f) ⁻¹' Set.Iic t) = t
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply f) measurableSet_Iic,
      ((hypercubeGraph d).hasLaw_eval_edgeArrivalMeasure f).map_eq, ← measureReal_def,
      uniformMeasure_zero_one_real_Iic ht]
  have hmean : ∫ ω, N ω ∂P = α * S := by
    rw [ProbabilityTheory.integral_sum_indicator_one P Finset.univ _
      (fun f _ ↦ measurableSet_le (measurable_pi_apply f) measurable_const)]
    simp_rw [hprob_f]
    rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard,
      ncard_edgeSet_hypercubeGraph, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [t, S]
    rw [show ((d : ℝ) * (2 : ℝ) ^ (d - 1)) * (α * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      α * ((d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)) * (2 : ℝ) ^ (d - 1) by ring,
      nat_mul_rpow_neg_one_third hd]; ring
  have hvar : Var[N; P] ≤ 10 * (d : ℝ) ^ 3 * (2 : ℝ) ^ d := by
    have hv := variance_sum_hypercube_local_indicator_le d (fun f ↦ {ω | ω f ≤ t})
      (fun f ↦ measurableSet_le (measurable_pi_apply f) measurable_const) fun e f hdisj ↦ by
        have hef : e ≠ f := fun h ↦ Finset.disjoint_left.mp hdisj
          (self_mem_hypercubeSquareNeighborhood e) (h ▸ self_mem_hypercubeSquareNeighborhood e)
        have hind : IndepSet {ω | ω e ≤ t} {ω | ω f ≤ t} P :=
          ((hypercubeGraph d).iIndepFun_eval_edgeArrivalMeasure.indepFun
            hef).indepSet_of_measurableSet
            (measurableSet_Iic.preimage (Measurable.of_comap_le le_rfl))
            (measurableSet_Iic.preimage (Measurable.of_comap_le le_rfl))
        rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def]
    have hm := integral_sum_indicator_hypercube_le d (fun f ↦ {ω | ω f ≤ t})
      (fun f ↦ measurableSet_le (measurable_pi_apply f) measurable_const)
    dsimp [N, P] at hv hm ⊢; linarith
  have hS_ge : 2 / (1 - α) ≤ S := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) := one_le_rpow_two_thirds hd
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1 : ℕ) := by positivity
    dsimp [S]; nlinarith
  have hgap : α * S + δ ≤ (⌊S⌋₊ : ℝ) + 1 := by
    have hfloor : S < (⌊S⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one S
    have hδS : δ = ((1 - α) / 2) * S := by dsimp [δ, β, S]; rw [two_pow_eq_two_mul_pred hd]; ring
    have := (div_le_iff₀ (sub_pos.mpr hα.2)).mp hS_ge; linarith
  have hN_Lp : MemLp N 2 P := memLp_finsetSum Finset.univ fun f _ ↦
    (memLp_const (1 : ℝ)).indicator
      (measurableSet_le (measurable_pi_apply f) measurable_const).nullMeasurableSet
  have hδ_low : β * (2 : ℝ) ^ d ≤ δ := mul_le_mul_of_nonneg_right
    (by nlinarith [one_le_rpow_two_thirds hd] : β ≤ β * (d : ℝ) ^ ((2 : ℝ) / 3)) (by positivity)
  refine edgeArrivalMeasure_compl_le_ten_div_sq hN_Lp hvar hβ hδ_low fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  have hsucc : ⌊S⌋₊ + 1 ≤ {f : (hypercubeGraph d).edgeSet | ω f ≤ t}.ncard :=
    Nat.lt_iff_add_one_le.mp hω
  have hcast : (⌊S⌋₊ : ℝ) + 1 ≤ N ω := by rw [hN_eq]; exact_mod_cast hsucc
  rw [hmean]; exact (by linarith : δ ≤ N ω - α * S).trans (le_abs_self _)

/-- **Early-prefix accepted-count lower bound (`c < e⁻¹`)**: for every `c < (Real.exp 1)⁻¹`, with
high probability under a uniform random edge ordering of `hypercubeGraph d`, strictly more than
`c * d ^ (2 / 3) * 2 ^ d` edges are already accepted among the first
`⌊d ^ (2 / 3) * 2 ^ (d - 1)⌋₊` candidate edges inspected. -/
theorem tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt {c : ℝ} (hc : c < (Real.exp 1)⁻¹) :
    Tendsto (fun d : ℕ ↦ (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
      {π : EdgeOrdering (hypercubeGraph d).edgeSet |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d <
          ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π
            ⌊(d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)⌋₊ : ℝ)})
      atTop (𝓝 1) := by
  obtain ⟨α, hα, hcα⟩ := exists_mem_Ioo_half_mul_sub_quartic_gt_of_lt_inv_exp_one hc
  have htrunc_compl := tendsto_compl_gt_of_mean_ge_of_var_le
    (fun d ↦ hypercubeTruncatedGoodEdgeCount d (α * (d : ℝ) ^ (-(1 : ℝ) / 3)))
    (fun d ↦ memLp_hypercubeTruncatedGoodEdgeCount d _) hcα
    (fun _ hd ↦ half_mul_sub_quartic_le_integral_hypercubeTruncatedGoodEdgeCount hd
      ⟨hα.1.le, hα.2.le⟩)
    (fun d ↦ variance_hypercubeTruncatedGoodEdgeCount_le_ten d _)
  have hcard_compl := tendsto_edgeArrivalMeasure_ncard_le_prefix_compl hα
  refine tendsto_probReal_one_of_compl_le (Eventually.of_forall fun _ ↦ .of_discrete)
    (by simpa using htrunc_compl.add hcard_compl) ?_
  refine Eventually.of_forall fun d ↦ ?_
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let j := ⌊(d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)⌋₊
  let t := α * (d : ℝ) ^ (-(1 : ℝ) / 3)
  let B : Set (SimpleGraph (Fin d → Bool)) :=
    {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)}
  let Ψ : ((hypercubeGraph d).edgeSet → ℝ) → SimpleGraph (Fin d → Bool) := fun ω ↦
    @dite _ (Function.Injective ω) (Classical.propDecidable _)
      (fun hω ↦ (hypercubeGraph d).freeProcessGreedyPrefix (hypercubeGraph 2)
        ((hypercubeGraph d).arrivalEdgeOrdering hω) j)
      (fun _ ↦ ⊥)
  have hpull : (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
      {π | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d <
        ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π j : ℝ)} =
      P.real (Ψ ⁻¹' B) := by
    have hpre_ord : {π : EdgeOrdering (hypercubeGraph d).edgeSet |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d <
          ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π j : ℝ)} =
        (fun π ↦ (hypercubeGraph d).freeProcessGreedyPrefix (hypercubeGraph 2) π j) ⁻¹' B := by
      ext π; simp [B, freeProcessAcceptedCount_def]
    rw [hpre_ord, measureReal_def,
      ← Measure.map_apply (measurable_of_countable _) (Set.toFinite B).measurableSet,
      ← (hypercubeGraph d).map_freeProcessGreedyPrefix_arrivalEdgeOrdering (hypercubeGraph 2) j,
      Measure.map_apply (measurable_dite_arrivalEdgeOrdering_prefix d j)
        (Set.toFinite B).measurableSet,
      ← measureReal_def]
  have hcompl_pull : (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
      {π | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d <
        ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π j : ℝ)}ᶜ =
      P.real (Ψ ⁻¹' B)ᶜ := by
    rw [probReal_compl_eq_one_sub .of_discrete, hpull,
      probReal_compl_eq_one_sub
        ((Set.toFinite B).measurableSet.preimage (measurable_dite_arrivalEdgeOrdering_prefix d j))]
  let E₁ : Set ((hypercubeGraph d).edgeSet → ℝ) :=
    {ω | c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < hypercubeTruncatedGoodEdgeCount d t ω}
  let E₂ : Set ((hypercubeGraph d).edgeSet → ℝ) :=
    {ω | {f : (hypercubeGraph d).edgeSet | ω f ≤ t}.ncard ≤ j}
  have hsub_compl : (Ψ ⁻¹' B)ᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ (hypercubeGraph d).injEdgeArrivalSetᶜ := by
    intro ω hnot
    by_contra hall
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hall
    obtain ⟨⟨h1, h2⟩, hinj⟩ := hall
    have hω : Function.Injective ω := mem_injEdgeArrivalSet.mp hinj
    apply hnot
    simp only [Set.mem_preimage, Ψ, dite_eq_left hω, B, Set.mem_ofPred_eq,
      ← freeProcessAcceptedCount_def]
    exact lt_of_lt_of_le h1 (hypercubeTruncatedGoodEdgeCount_le_freeProcessAcceptedCount hω h2)
  have hinj_zero : P.real (hypercubeGraph d).injEdgeArrivalSetᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (hypercubeGraph d).measurableSet_injEdgeArrivalSet,
      measureReal_def, (hypercubeGraph d).edgeArrivalMeasure_injEdgeArrivalSet, ENNReal.toReal_one,
      sub_self]
  rw [hcompl_pull]
  calc P.real (Ψ ⁻¹' B)ᶜ
      ≤ P.real (E₁ᶜ ∪ E₂ᶜ ∪ (hypercubeGraph d).injEdgeArrivalSetᶜ) :=
        measureReal_mono hsub_compl (measure_ne_top P _)
    _ ≤ P.real (E₁ᶜ ∪ E₂ᶜ) + P.real (hypercubeGraph d).injEdgeArrivalSetᶜ :=
        measureReal_union_le _ _
    _ ≤ P.real E₁ᶜ + P.real E₂ᶜ + P.real (hypercubeGraph d).injEdgeArrivalSetᶜ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = P.real E₁ᶜ + P.real E₂ᶜ := by rw [hinj_zero, add_zero]

/-- **Existential early-prefix accepted-count lower bound**: there exists `c > 0` such that with
high probability under a uniform random edge ordering of `hypercubeGraph d`, strictly more than
`c * d ^ (2 / 3) * 2 ^ d` edges are accepted among the first `⌊d ^ (2 / 3) * 2 ^ (d - 1)⌋₊`
candidate edges inspected. -/
theorem exists_pos_tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt :
    ∃ c > (0 : ℝ),
      Tendsto (fun d : ℕ ↦ (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
        {π : EdgeOrdering (hypercubeGraph d).edgeSet |
          c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d <
            ((hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π
              ⌊(d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (d - 1 : ℕ)⌋₊ : ℝ)})
        atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num,
    tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt one_third_lt_inv_exp_one⟩

end Papers.arxiv_1804_09029
