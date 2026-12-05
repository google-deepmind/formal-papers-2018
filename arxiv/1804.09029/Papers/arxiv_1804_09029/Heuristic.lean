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
public import Papers.arxiv_1804_09029.HypercubePaths
public import Papers.arxiv_1804_09029.IntegralEstimates

import Papers.arxiv_1804_09029.EdgeLowerBound

/-!
# Differential Equations Heuristic, Isolation Bounds, and Isometric Subgraphs

This module formalizes Sections 3 and 4 of J. Robert Johnson and Trevor Pinto, *The $Q_2$-free
process in the hypercube* (`arXiv:1804.09029v2`):
1. **Heuristic scaling, deterministic step-`i` sandwich, Conjecture 4, and Question 5**:
   `Papers.arxiv_1804_09029.hypercubeScaledStep`,
   `Papers.arxiv_1804_09029.hypercubeOpenCount`,
   `Papers.arxiv_1804_09029.le_freeProcessTerminalCount_and_add_hypercubeOpenCount`,
   `Papers.arxiv_1804_09029.tendsto_hypercubeHeuristicQ_rpow_log`, and
   `Papers.arxiv_1804_09029.HypercubeQ2FreeProcessEdgeOrderConjecture` together with conditional
   implications proved under standard Lean axioms.
2. **Unconstrained prefix $H(j)$ and isolation lower bound for $\mathbb{P}(Y_{uv}(i(j)) = 0)$**:
   `Papers.arxiv_1804_09029.hypercubeUnconstrainedPrefix`,
   `Papers.arxiv_1804_09029.hypercubeAcceptedCount`,
   `Papers.arxiv_1804_09029.hypercubeAcceptedGraph`,
   `Papers.arxiv_1804_09029.hypercubePathY_acceptedGraph_eq_zero_of_isolated`,
   `Papers.arxiv_1804_09029.edgeOrderingUniformMeasure_real_isolated_unconstrainedPrefix`,
   `Papers.arxiv_1804_09029.choose_sub_two_mul_div_choose_le_prob_hypercubePathY_eq_zero`,
   `Papers.arxiv_1804_09029.choose_sub_div_choose_eq_prod_div`,
   `Papers.arxiv_1804_09029.choose_sub_div_choose_le_pow_one_sub_div`,
   `Papers.arxiv_1804_09029.pow_one_sub_div_sub_le_choose_sub_div_choose`,
   `Papers.arxiv_1804_09029.exp_neg_div_le_pow_one_sub_div_of_le_two_pow`,
   `Papers.arxiv_1804_09029.exp_neg_two_mul_div_le_pow_one_sub_div`, and the `d = 4`
   exponent-factor witnesses `Papers.arxiv_1804_09029.pow_one_sub_div_lt_exp_neg_div_v2_four_four`
   (`j = 4`, `j + d = 8`) and `Papers.arxiv_1804_09029.pow_one_sub_div_lt_exp_neg_div_four_eight`.
3. **Isometric subgraphs of $Q_d$, empty subcubes, and open questions**:
   `Papers.arxiv_1804_09029.IsIsometricSubcubeSubgraph`,
   `Papers.arxiv_1804_09029.isIsometricSubcubeSubgraph_hypercubeGraph_two_iff`,
   `Papers.arxiv_1804_09029.exists_not_free_and_not_isIsometricSubcubeSubgraph_pathFour`,
   `Papers.arxiv_1804_09029.HypercubeEmptySubcubeExpectedPositiveQuestion`, and
   `Papers.arxiv_1804_09029.HypercubeGeneralFreeProcessQuestion`.

## Main declarations

* `Papers.arxiv_1804_09029.hypercubeScaledStep`, `Papers.arxiv_1804_09029.hypercubeOpenCount`,
  `Papers.arxiv_1804_09029.le_freeProcessTerminalCount_and_add_hypercubeOpenCount`,
  `Papers.arxiv_1804_09029.tendsto_hypercubeHeuristicQ_rpow_log`,
  `Papers.arxiv_1804_09029.HypercubeQ2FreeProcessEdgeOrderConjecture`,
  `Papers.arxiv_1804_09029.hypercubeQ2FreeProcessEdgeOrderConjecture_def`,
  `Papers.arxiv_1804_09029.hypercubeQ2FreeProcessEdgeOrderConjecture_iff`,
  `Papers.arxiv_1804_09029.le_of_hypercubeQ2FreeProcessEdgeOrderConjecture`,
  `Papers.arxiv_1804_09029.tendsto_ncard_edgeSet_gt_of_hypercubeQ2FreeProcessEdgeOrderConjecture`.
* `Papers.arxiv_1804_09029.hypercubeUnconstrainedPrefix`,
  `Papers.arxiv_1804_09029.hypercubeAcceptedCount`,
  `Papers.arxiv_1804_09029.hypercubeAcceptedGraph`,
  `Papers.arxiv_1804_09029.hypercubePathY_acceptedGraph_eq_zero_of_isolated`,
  `Papers.arxiv_1804_09029.edgeOrderingUniformMeasure_real_isolated_unconstrainedPrefix`,
  `Papers.arxiv_1804_09029.choose_sub_two_mul_div_choose_le_prob_hypercubePathY_eq_zero`,
  `Papers.arxiv_1804_09029.choose_sub_div_choose_eq_prod_div`,
  `Papers.arxiv_1804_09029.choose_sub_div_choose_le_pow_one_sub_div`,
  `Papers.arxiv_1804_09029.pow_one_sub_div_sub_le_choose_sub_div_choose`,
  `Papers.arxiv_1804_09029.exp_neg_div_le_pow_one_sub_div_of_le_two_pow`,
  `Papers.arxiv_1804_09029.exp_neg_two_mul_div_le_pow_one_sub_div`,
  `Papers.arxiv_1804_09029.pow_one_sub_div_lt_exp_neg_div_v2_four_four`,
  `Papers.arxiv_1804_09029.pow_one_sub_div_lt_exp_neg_div_four_eight`.
* `Papers.arxiv_1804_09029.IsIsometricSubcubeSubgraph`,
  `Papers.arxiv_1804_09029.isIsometricSubcubeSubgraph_def`,
  `Papers.arxiv_1804_09029.isIsometricSubcubeSubgraph_iff`,
  `Papers.arxiv_1804_09029.IsIsometricSubcubeSubgraph.not_free`,
  `Papers.arxiv_1804_09029.isIsometricSubcubeSubgraph_hypercubeGraph_two_iff`,
  `Papers.arxiv_1804_09029.exists_not_free_and_not_isIsometricSubcubeSubgraph_pathFour`,
  `Papers.arxiv_1804_09029.HypercubeEmptySubcubeExpectedPositiveQuestion`,
  `Papers.arxiv_1804_09029.HypercubeGeneralFreeProcessQuestion`.

## Source correspondence

* `main.tex`:
  * Section 3 (lines 165–198): `hypercubeScaledStep`, `hypercubeOpenCount`,
    `le_freeProcessTerminalCount_and_add_hypercubeOpenCount`,
    `tendsto_hypercubeHeuristicQ_rpow_log`, `HypercubeQ2FreeProcessEdgeOrderConjecture`,
    `le_of_hypercubeQ2FreeProcessEdgeOrderConjecture`,
    `tendsto_ncard_edgeSet_gt_of_hypercubeQ2FreeProcessEdgeOrderConjecture`.
  * Section 3 (lines 202–212): `hypercubeUnconstrainedPrefix`, `hypercubeAcceptedCount`,
    `hypercubeAcceptedGraph`, `hypercubePathY_acceptedGraph_eq_zero_of_isolated`,
    `edgeOrderingUniformMeasure_real_isolated_unconstrainedPrefix`,
    `choose_sub_two_mul_div_choose_le_prob_hypercubePathY_eq_zero`,
    `choose_sub_div_choose_eq_prod_div`, `choose_sub_div_choose_le_pow_one_sub_div`,
    `pow_one_sub_div_sub_le_choose_sub_div_choose`,
    `exp_neg_div_le_pow_one_sub_div_of_le_two_pow`, `exp_neg_two_mul_div_le_pow_one_sub_div`.
  * Section 4 (lines 214–238): `IsIsometricSubcubeSubgraph`,
    `isIsometricSubcubeSubgraph_hypercubeGraph_two_iff`,
    `exists_not_free_and_not_isIsometricSubcubeSubgraph_pathFour`,
    `HypercubeEmptySubcubeExpectedPositiveQuestion`, `HypercubeGeneralFreeProcessQuestion`.

## Formalization Notes

* `main.tex`, Section 3, lines 208–209: staged `arXiv:1804.09029v2`
  writes $\binom{d 2^{d - 1} - 2d}{j} / \binom{d 2^{d - 1}}{j} \ge$
  $(1 - (j + d) / (d 2^{d - 1}))^{2d - 1} \ge \exp(-(j + d) / 2^{d - 2})$.
  Using $1 - z \ge e^{-2z}$ on $z \in [0, 1/2]$ gives the sharper
  denominator / exponent factor of $2$, namely $\exp(-2(j + d) / 2^{d - 2})$:
  omitting the factor of $2$ in the exponent yields $\exp(-(j + d) / 2^{d - 2})$, which fails once
  $(j + d) / (d 2^{d - 1})$ is bounded away from $0$.
  `pow_one_sub_div_lt_exp_neg_div_v2_four_four` witnesses the counterexample at $d = 4, j = 4$
  ($j + d = 8$, $(3/4)^7 < e^{-2}$, alongside `pow_one_sub_div_lt_exp_neg_div_four_eight` at
  unshifted parameter $8$), `exp_neg_div_le_pow_one_sub_div_of_le_two_pow` proves the unscaled
  exponent bound on $j \le 2^{d - 2}$, and `exp_neg_two_mul_div_le_pow_one_sub_div` proves the
  sharp $\exp(-2 j / 2^{d - 2})$ bound across the full range $2 j \le d 2^{d - 1}$.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1804_09029

open SimpleGraph

/-! ### 1. Heuristic trajectory scaling, deterministic sandwich, and Conjecture 4 -/

/-- Rescaled time parameter `t = i / (d ^ (2 / 3) * 2 ^ d)` for the $(Q_d, Q_2)$-free process. -/
noncomputable def hypercubeScaledStep (d i : ℕ) : ℝ :=
  (i : ℝ) / ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d)
theorem hypercubeScaledStep_def (d i : ℕ) :
    hypercubeScaledStep d i = (i : ℝ) / ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := rfl

/-- Number `O(G)` of `(Q_d, Q_2)`-open edges in a subgraph `G` of `Q_d`. -/
noncomputable def hypercubeOpenCount {d : ℕ} (G : SimpleGraph (Fin d → Bool)) : ℕ :=
  ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard
theorem hypercubeOpenCount_def {d : ℕ} (G : SimpleGraph (Fin d → Bool)) :
    hypercubeOpenCount G = ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard := rfl

/-- Deterministic step-`i` terminal sandwich `i ≤ M ≤ i + O(G_i)` for the `(Q_d, Q_2)`-free
process along an edge ordering `π`. -/
theorem le_freeProcessTerminalCount_and_add_hypercubeOpenCount {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) {i : ℕ}
    (hi : i ≤ (hypercubeGraph d).freeProcessTerminalCount (hypercubeGraph 2) π) :
    i ≤ (hypercubeGraph d).freeProcessTerminalCount (hypercubeGraph 2) π ∧
      (hypercubeGraph d).freeProcessTerminalCount (hypercubeGraph 2) π ≤
        i + hypercubeOpenCount
          ((hypercubeGraph d).freeProcessAcceptedGraph (hypercubeGraph 2) π i) :=
  le_freeProcessTerminalCount_and_le_add_ncard_openEdgeSet hi

/-- At rescaled time `t = c * (Real.log d) ^ (1 / 3)` with `c > 1 / 2`, the heuristic open-edge
prediction `q(t) * d * 2 ^ d` is `o(d ^ (2 / 3) * 2 ^ d)` as `d → ∞`. -/
theorem tendsto_hypercubeHeuristicQ_rpow_log {c : ℝ} (hc : (1 : ℝ) / 2 < c) :
    Tendsto
      (fun d : ℕ ↦
        (hypercubeHeuristicQ (c * (Real.log d) ^ ((1 : ℝ) / 3)) * (d : ℝ) * (2 : ℝ) ^ d) /
          ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ ↦ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 3 - 8 * c ^ 3))
      atTop (𝓝 0) := by
    have hexp_neg : (1 : ℝ) / 3 - 8 * c ^ 3 < 0 := by
      have hc3 : (1 : ℝ) / 8 < c ^ 3 := by
        calc (1 : ℝ) / 8 = ((1 : ℝ) / 2) ^ 3 := by norm_num
          _ < c ^ 3 := by gcongr
      linarith
    have hrpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(((8 * c ^ 3) - (1 : ℝ) / 3))))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 8 * c ^ 3 - (1 : ℝ) / 3)).comp
        tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using hrpow.const_mul ((1 : ℝ) / 2)
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2d_ne : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  have hd23_ne : ((d : ℝ) ^ ((2 : ℝ) / 3)) ≠ 0 := by positivity
  have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hcube : (c * (Real.log d) ^ ((1 : ℝ) / 3)) ^ 3 = c ^ 3 * Real.log d := by
    calc (c * (Real.log d) ^ ((1 : ℝ) / 3)) ^ 3
        = c ^ 3 * ((Real.log d) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
      _ = c ^ 3 * (Real.log d) ^ (((1 : ℝ) / 3) * (3 : ℕ)) := by
          rw [← Real.rpow_natCast ((Real.log d) ^ ((1 : ℝ) / 3)) 3,
            ← Real.rpow_mul hlog_nonneg]
      _ = c ^ 3 * Real.log d := by norm_num
  rw [hypercubeHeuristicQ_def, hcube,
    show -8 * (c ^ 3 * Real.log d) = Real.log d * (-8 * c ^ 3) by ring,
    Real.exp_mul, Real.exp_log hd_pos]
  have hrpow_div : (d : ℝ) / (d : ℝ) ^ ((2 : ℝ) / 3) = (d : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hd_pos]
    norm_num
  symm
  calc ((1 : ℝ) / 2 * (d : ℝ) ^ (-8 * c ^ 3) * (d : ℝ) * (2 : ℝ) ^ d) /
        ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d)
      = ((1 : ℝ) / 2) * ((d : ℝ) / (d : ℝ) ^ ((2 : ℝ) / 3)) * (d : ℝ) ^ (-8 * c ^ 3) := by
        field_simp
    _ = ((1 : ℝ) / 2) * ((d : ℝ) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ (-8 * c ^ 3)) := by
        rw [hrpow_div]; ring
    _ = ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 3 - 8 * c ^ 3) := by
        rw [← Real.rpow_add hd_pos]; ring_nf

/-- **Conjecture 4 & Question 5 (`arXiv:1804.09029v2`, Sections 3–4)**: with high probability, the
number of edges `M` in the subgraph `G_M` generated by the `(Q_d, Q_2)`-free process satisfies
`c₁ * (log d) ^ (1 / 3) * d ^ (2 / 3) * 2 ^ d ≤ M ≤ c₂ * (log d) ^ (1 / 3) * d ^ (2 / 3) * 2 ^ d`
for some constants `c₁, c₂ > 0`. -/
def HypercubeQ2FreeProcessEdgeOrderConjecture : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    Tendsto (fun d : ℕ ↦
      ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G : SimpleGraph (Fin d → Bool) |
          c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
            (G.edgeSet.ncard : ℝ) ∧
          (G.edgeSet.ncard : ℝ) ≤
            c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d})
      atTop (𝓝 1)
theorem hypercubeQ2FreeProcessEdgeOrderConjecture_def :
    HypercubeQ2FreeProcessEdgeOrderConjecture =
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        Tendsto (fun d : ℕ ↦
          ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
            {G : SimpleGraph (Fin d → Bool) |
              c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
                (G.edgeSet.ncard : ℝ) ∧
              (G.edgeSet.ncard : ℝ) ≤
                c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d})
          atTop (𝓝 1) := rfl
theorem hypercubeQ2FreeProcessEdgeOrderConjecture_iff :
    HypercubeQ2FreeProcessEdgeOrderConjecture ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        Tendsto (fun d : ℕ ↦
          ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
            {G : SimpleGraph (Fin d → Bool) |
              c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
                (G.edgeSet.ncard : ℝ) ∧
              (G.edgeSet.ncard : ℝ) ≤
                c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d})
          atTop (𝓝 1) := Iff.rfl

/-- Any constants `c₁, c₂` witnessing `HypercubeQ2FreeProcessEdgeOrderConjecture` satisfy
`c₁ ≤ c₂`. -/
theorem le_of_hypercubeQ2FreeProcessEdgeOrderConjecture {c₁ c₂ : ℝ}
    (ht : Tendsto (fun d : ℕ ↦
      ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G : SimpleGraph (Fin d → Bool) |
          c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
            (G.edgeSet.ncard : ℝ) ∧
          (G.edgeSet.ncard : ℝ) ≤
            c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d})
      atTop (𝓝 1)) : c₁ ≤ c₂ := by
  have hev := (ht.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
    (eventually_ge_atTop 3)
  obtain ⟨d, hprob, hd3⟩ := hev.exists
  let μ := (hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)
  let S := {G : SimpleGraph (Fin d → Bool) |
    c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
      (G.edgeSet.ncard : ℝ) ∧
    (G.edgeSet.ncard : ℝ) ≤
      c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : μ.real S = 0 := by simp [hemp]
    linarith
  obtain ⟨G, hG1, hG2⟩ := hne
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hscale_pos : 0 < (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d :=
    by positivity
  have hle_mul : c₁ * ((Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) ≤
      c₂ * ((Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := by
    linarith [show c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d =
      c₁ * ((Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) by ring,
      show c₂ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d =
      c₂ * ((Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) by ring]
  exact le_of_mul_le_mul_right hle_mul hscale_pos

/-- Conditional edge lower bound: `HypercubeQ2FreeProcessEdgeOrderConjecture` implies that for
every constant `c : ℝ`, `|E(G_M)| > c * d ^ (2 / 3) * 2 ^ d` with high probability. -/
theorem tendsto_ncard_edgeSet_gt_of_hypercubeQ2FreeProcessEdgeOrderConjecture
    (hconj : HypercubeQ2FreeProcessEdgeOrderConjecture) (c : ℝ) :
    Tendsto (fun d : ℕ ↦
      ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G : SimpleGraph (Fin d → Bool) |
          c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d < (G.edgeSet.ncard : ℝ)})
      atTop (𝓝 1) := by
  obtain ⟨c₁, c₂, hc₁, -, ht⟩ := hconj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · have hlog_tend : Tendsto (fun d : ℕ ↦ c₁ * (Real.log d) ^ ((1 : ℝ) / 3)) atTop atTop :=
      Tendsto.const_mul_atTop hc₁
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [hlog_tend.eventually_gt_atTop c, eventually_ge_atTop 2] with d hd_gt hd2
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hscale : 0 < (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d := by positivity
    have hlt : c * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) <
        (c₁ * (Real.log d) ^ ((1 : ℝ) / 3)) * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) :=
      mul_lt_mul_of_pos_right hd_gt hscale
    have h1 : c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d =
        c * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := by ring
    have h2 : c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d =
        (c₁ * (Real.log d) ^ ((1 : ℝ) / 3)) * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := by ring
    calc c * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d
        = c * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := h1
      _ < (c₁ * (Real.log d) ^ ((1 : ℝ) / 3)) * ((d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d) := hlt
      _ = c₁ * (Real.log d) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d := h2.symm
      _ ≤ (G.edgeSet.ncard : ℝ) := hG.1
  · filter_upwards with d
    rw [Measure.real_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-! ### 2. Unconstrained prefix `H(j)` and isolation lower bound for `P(Y_{uv}(i(j)) = 0)` -/

/-- Unconstrained Erdős–Rényi prefix `H(j)` of the first `j` edges in `π` (`main.tex` line 202). -/
noncomputable def hypercubeUnconstrainedPrefix {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) : SimpleGraph (Fin d → Bool) :=
  (hypercubeGraph d).unconstrainedPrefix π j
theorem hypercubeUnconstrainedPrefix_def {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) :
    hypercubeUnconstrainedPrefix π j = (hypercubeGraph d).unconstrainedPrefix π j := rfl

/-- Acceptance counter `i(j)` after inspecting `j` edges of `π` (`main.tex` line 204). -/
noncomputable def hypercubeAcceptedCount {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) : ℕ :=
  (hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π j
theorem hypercubeAcceptedCount_def {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) :
    hypercubeAcceptedCount π j =
      (hypercubeGraph d).freeProcessAcceptedCount (hypercubeGraph 2) π j := rfl

/-- Accepted subgraph `G_{i(j)}(π)` after inspecting `j` edges of `π`. -/
noncomputable def hypercubeAcceptedGraph {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) : SimpleGraph (Fin d → Bool) :=
  (hypercubeGraph d).freeProcessGreedyPrefix (hypercubeGraph 2) π j
theorem hypercubeAcceptedGraph_def {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) :
    hypercubeAcceptedGraph π j =
      (hypercubeGraph d).freeProcessGreedyPrefix (hypercubeGraph 2) π j := rfl

/-- If `u` and `v` are isolated in `H(j)`, then `Y_{uv}(i(j)) = 0` (`main.tex` line 204). -/
theorem hypercubePathY_acceptedGraph_eq_zero_of_isolated {d : ℕ}
    (π : EdgeOrdering (hypercubeGraph d).edgeSet) (j : ℕ) (u v : Fin d → Bool)
    [Fintype ((hypercubeUnconstrainedPrefix π j).neighborSet u)]
    [Fintype ((hypercubeUnconstrainedPrefix π j).neighborSet v)]
    (hu : (hypercubeUnconstrainedPrefix π j).degree u = 0)
    (hv : (hypercubeUnconstrainedPrefix π j).degree v = 0) :
    hypercubePathY (hypercubeAcceptedGraph π j) s(u, v) = 0 :=
  hypercubePathY_eq_zero_of_degree_eq_zero (H' := hypercubeUnconstrainedPrefix π j)
    ((hypercubeGraph d).freeProcessGreedyPrefix_le_unconstrainedPrefix (hypercubeGraph 2) π j) hu hv

/-- Exact hypergeometric probability that `u` and `v` are isolated in `H(j)` for `Q_d`-adjacent
`u, v` and `j ≤ d * 2 ^ (d - 1)`. -/
theorem edgeOrderingUniformMeasure_real_isolated_unconstrainedPrefix {d : ℕ} {u v : Fin d → Bool}
    (he : s(u, v) ∈ (hypercubeGraph d).edgeSet) {j : ℕ} (hj : j ≤ d * 2 ^ (d - 1)) :
    (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
        {π : EdgeOrdering (hypercubeGraph d).edgeSet |
          Disjoint (hypercubeUnconstrainedPrefix π j).edgeSet
            {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}} =
      ((d * 2 ^ (d - 1) - (2 * d - 1)).choose j : ℝ) / ((d * 2 ^ (d - 1)).choose j : ℝ) := by
  have hj' : j ≤ (hypercubeGraph d).edgeSet.ncard := by
    rwa [ncard_edgeSet_hypercubeGraph]
  rw [show {π : EdgeOrdering (hypercubeGraph d).edgeSet |
      Disjoint (hypercubeUnconstrainedPrefix π j).edgeSet
        {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}} =
      {π | Disjoint ((hypercubeGraph d).unconstrainedPrefix π j).edgeSet
        {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}} from rfl,
    edgeOrderingUniformMeasure_real_disjoint_unconstrainedPrefix
      (B := {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}) (fun _ hf ↦ hf.1) hj',
    ncard_edgeSet_hypercubeGraph, ncard_edgeSet_hypercubeGraph_incident_pair he]

/-- Hypergeometric lower bound (`main.tex` line 206):
`P(Y_{uv}(i(j)) = 0) ≥ choose (d * 2 ^ (d - 1) - 2 * d) j / choose (d * 2 ^ (d - 1)) j`. -/
theorem choose_sub_two_mul_div_choose_le_prob_hypercubePathY_eq_zero {d : ℕ} {u v : Fin d → Bool}
    (he : s(u, v) ∈ (hypercubeGraph d).edgeSet) {j : ℕ} (hj : j ≤ d * 2 ^ (d - 1)) :
    ((d * 2 ^ (d - 1) - 2 * d).choose j : ℝ) / ((d * 2 ^ (d - 1)).choose j : ℝ) ≤
      (edgeOrderingUniformMeasure (hypercubeGraph d).edgeSet).real
        {π : EdgeOrdering (hypercubeGraph d).edgeSet |
          hypercubePathY (hypercubeAcceptedGraph π j) s(u, v) = 0} := by
  classical
  have hsub : {π : EdgeOrdering (hypercubeGraph d).edgeSet |
      Disjoint (hypercubeUnconstrainedPrefix π j).edgeSet
        {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}} ⊆
      {π : EdgeOrdering (hypercubeGraph d).edgeSet |
        hypercubePathY (hypercubeAcceptedGraph π j) s(u, v) = 0} := by
    intro π hdisj
    have hno : ∀ w ∈ ({u, v} : Finset (Fin d → Bool)),
        (hypercubeUnconstrainedPrefix π j).degree w = 0 := by
      intro w hw
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_neighborFinset] at hz
      have hmemH : s(w, z) ∈ (hypercubeGraph d).edgeSet := by
        rw [mem_edgeSet]
        exact (hypercubeGraph d).unconstrainedPrefix_le π j hz
      have hmemP : s(w, z) ∈ (hypercubeUnconstrainedPrefix π j).edgeSet := by
        rwa [hypercubeUnconstrainedPrefix_def, mem_edgeSet]
      have hmemB : s(w, z) ∈ {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f} := by
        refine ⟨hmemH, ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwv
        · exact Or.inl (Sym2.mem_mk_left w z)
        · rw [Finset.mem_singleton.mp hwv]
          exact Or.inr (Sym2.mem_mk_left v z)
      exact Set.disjoint_left.mp hdisj hmemP hmemB
    exact hypercubePathY_acceptedGraph_eq_zero_of_isolated π j u v
      (hno u (Finset.mem_insert_self u _))
      (hno v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
  have hchoose_mono : ((d * 2 ^ (d - 1) - 2 * d).choose j : ℝ) / ((d * 2 ^ (d - 1)).choose j : ℝ) ≤
      ((d * 2 ^ (d - 1) - (2 * d - 1)).choose j : ℝ) / ((d * 2 ^ (d - 1)).choose j : ℝ) := by
    gcongr
    omega
  exact hchoose_mono.trans
    ((edgeOrderingUniformMeasure_real_isolated_unconstrainedPrefix he hj).symm.trans_le
      (measureReal_mono hsub (measure_ne_top _ _)))

/-- Falling-factorial identity (`main.tex` line 207):
`choose (N - m) j / choose N j = (∏ k ∈ range m, (N - k - j)) / (∏ k ∈ range m, (N - k))`
for `j + m ≤ N`. -/
theorem choose_sub_div_choose_eq_prod_div {N m j : ℕ} (hjm : j + m ≤ N) :
    ((N - m).choose j : ℝ) / (N.choose j : ℝ) =
      (∏ k ∈ Finset.range m, ((N - k - j : ℕ) : ℝ)) /
        (∏ k ∈ Finset.range m, ((N - k : ℕ) : ℝ)) := by
  have hN_pos : 0 < N.choose j := Nat.choose_pos (by omega)
  have hprod_den_pos : 0 < ∏ k ∈ Finset.range m, ((N - k : ℕ) : ℝ) :=
    Finset.prod_pos fun k hk ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      exact Nat.cast_pos.mpr (by omega)
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hN_pos.ne') hprod_den_pos.ne']
  norm_cast
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (N - (m + 1)).choose j * (N - m) = (N - m).choose j * (N - m - j) := by
      let a := N - (m + 1)
      have ha1 : N - m = a + 1 := by omega
      rw [ha1]
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ a)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ a + 1)
      have hfac1 : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a := Nat.factorial_succ a
      have hfac2 : Nat.factorial (a + 1 - j) = (a + 1 - j) * Nat.factorial (a - j) := by
        rw [show a + 1 - j = (a - j) + 1 by omega, Nat.factorial_succ]
      have hpos_f : 0 < Nat.factorial j * Nat.factorial (a - j) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hpos_f ?_
      calc a.choose j * (a + 1) * (Nat.factorial j * Nat.factorial (a - j))
          = (a + 1) * (a.choose j * Nat.factorial j * Nat.factorial (a - j)) := by ring
        _ = (a + 1) * Nat.factorial a := by rw [hf1]
        _ = Nat.factorial (a + 1) := hfac1.symm
        _ = (a + 1).choose j * Nat.factorial j * Nat.factorial (a + 1 - j) := hf2.symm
        _ = (a + 1).choose j * (a + 1 - j) * (Nat.factorial j * Nat.factorial (a - j)) := by
            rw [hfac2]; ring
    calc (N - (m + 1)).choose j * ((∏ k ∈ Finset.range m, (N - k)) * (N - m))
        = ((N - (m + 1)).choose j * (N - m)) * ∏ k ∈ Finset.range m, (N - k) := by ring
      _ = ((N - m).choose j * (N - m - j)) * ∏ k ∈ Finset.range m, (N - k) := by rw [hstep]
      _ = ((N - m).choose j * ∏ k ∈ Finset.range m, (N - k)) * (N - m - j) := by ring
      _ = ((∏ k ∈ Finset.range m, (N - k - j)) * N.choose j) * (N - m - j) := by
          rw [ih (by omega) (Finset.prod_pos fun k hk ↦
            Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega))]
      _ = ((∏ k ∈ Finset.range m, (N - k - j)) * (N - m - j)) * N.choose j := by ring

/-- Product-of-ratios upper bound (`main.tex` line 207–208):
`choose (N - m) j / choose N j ≤ (1 - j / N) ^ m` for `j + m ≤ N`. -/
theorem choose_sub_div_choose_le_pow_one_sub_div {N m j : ℕ} (hjm : j + m ≤ N) :
    ((N - m).choose j : ℝ) / (N.choose j : ℝ) ≤ (1 - (j : ℝ) / (N : ℝ)) ^ m := by
  rw [choose_sub_div_choose_eq_prod_div hjm]
  have hpow : (1 - (j : ℝ) / (N : ℝ)) ^ m = ∏ _k ∈ Finset.range m, (1 - (j : ℝ) / (N : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hk_lt : k < m := Finset.mem_range.mp hk
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (Nat.cast_nonneg _) hNk_pos.le
  · have hk_lt : k < m := Finset.mem_range.mp hk
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum : ((N - k - j : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) =
        1 - (j : ℝ) / ((N - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ N - k), sub_div, div_self hNk_pos.ne']
    rw [hnum]
    gcongr
    exact Nat.sub_le N k

/-- Product-of-ratios shifted lower bound (`main.tex` line 207–208):
`(1 - j / (N - m)) ^ m ≤ choose (N - m) j / choose N j` for `j + m ≤ N` and `m < N`. -/
theorem pow_one_sub_div_sub_le_choose_sub_div_choose {N m j : ℕ} (hmN : m < N) (hjm : j + m ≤ N) :
    (1 - (j : ℝ) / ((N - m : ℕ) : ℝ)) ^ m ≤ ((N - m).choose j : ℝ) / (N.choose j : ℝ) := by
  rw [choose_sub_div_choose_eq_prod_div hjm]
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjNm : 0 ≤ 1 - (j : ℝ) / ((N - m : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hNm_pos]
    exact Nat.cast_le.mpr (by omega)
  have hpow : (1 - (j : ℝ) / ((N - m : ℕ) : ℝ)) ^ m =
      ∏ _k ∈ Finset.range m, (1 - (j : ℝ) / ((N - m : ℕ) : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ hjNm) (fun k hk ↦ ?_)
  have hk_lt : k < m := Finset.mem_range.mp hk
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : ((N - k - j : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) =
      1 - (j : ℝ) / ((N - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ N - k), sub_div, div_self hNk_pos.ne']
  rw [hnum]
  gcongr

/-- Exact unscaled exponential lower bound (`main.tex` line 209) in the initial regime
`j ≤ 2 ^ (d - 2)` (`2 ≤ d`):
`exp (-j / 2 ^ (d - 2)) ≤ (1 - j / (d * 2 ^ (d - 1))) ^ (2 * d - 1)`. -/
theorem exp_neg_div_le_pow_one_sub_div_of_le_two_pow {d j : ℕ} (hd : 2 ≤ d)
    (hj : j ≤ 2 ^ (d - 2)) :
    Real.exp (-(j : ℝ) / (2 : ℝ) ^ (d - 2)) ≤
      (1 - (j : ℝ) / ((d : ℝ) * (2 : ℝ) ^ (d - 1))) ^ (2 * d - 1) := by
  let N : ℝ := (d : ℝ) * (2 : ℝ) ^ (d - 1)
  let x : ℝ := (j : ℝ) / N
  have hN_eq : N = 2 * ((d : ℝ) * (2 : ℝ) ^ (d - 2)) := by
    dsimp [N]
    have hpow : (2 : ℝ) ^ (d - 1) = 2 * (2 : ℝ) ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    rw [hpow]; ring
  have hN_pos : 0 < N := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 2) := by positivity
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ (d - 2) := by exact_mod_cast hj
  have h2dx_le : 2 * (d : ℝ) * x ≤ 1 := by
    have heq : 2 * (d : ℝ) * x = (j : ℝ) / (2 : ℝ) ^ (d - 2) := by
      dsimp [x]; rw [hN_eq]; field_simp
    rw [heq, div_le_one h2_pos]
    exact hj_le
  have hx_quarter : x ≤ 1 / 4 := by
    nlinarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp_1x : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1x_pos]
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x + x ^ 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have h1f : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    have h0f : ((0 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [h2f, h1f, h0f] at hsum
    have hpoly : 1 ≤ (1 - x) * ((x + x ^ 2) ^ 0 / 1 + (x + x ^ 2) ^ 1 / 1 +
        (x + x ^ 2) ^ 2 / 2) := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), mul_nonneg hx0 (sq_nonneg x)]
    have hmul : (1 - x) * ((x + x ^ 2) ^ 0 / 1 + (x + x ^ 2) ^ 1 / 1 +
        (x + x ^ 2) ^ 2 / 2) ≤ (1 - x) * Real.exp (x + x ^ 2) :=
      mul_le_mul_of_nonneg_left hsum h1x_pos.le
    exact (inv_le_iff_one_le_mul₀ h1x_pos).mpr (by linarith)
  have hpow_ge : Real.exp (-(((2 * d - 1 : ℕ) : ℝ) * (x + x ^ 2))) ≤ (1 - x) ^ (2 * d - 1) := by
    calc Real.exp (-(((2 * d - 1 : ℕ) : ℝ) * (x + x ^ 2)))
        = (Real.exp (-(x + x ^ 2))) ^ (2 * d - 1) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - x) ^ (2 * d - 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1x _
  refine (Real.exp_le_exp.mpr ?_).trans hpow_ge
  have hm_eq : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
  have h2d_x : 2 * (d : ℝ) * x = (j : ℝ) / (2 : ℝ) ^ (d - 2) := by
    dsimp [x]; rw [hN_eq]; field_simp
  have hbound : ((2 * d - 1 : ℕ) : ℝ) * (x + x ^ 2) ≤ 2 * (d : ℝ) * x := by
    rw [hm_eq]
    nlinarith [sq_nonneg x]
  calc -(j : ℝ) / (2 : ℝ) ^ (d - 2)
      = -((j : ℝ) / (2 : ℝ) ^ (d - 2)) := by ring
    _ = -(2 * (d : ℝ) * x) := by rw [← h2d_x]
    _ ≤ -(((2 * d - 1 : ℕ) : ℝ) * (x + x ^ 2)) := by linarith

/-- Sharp exponential lower bound (`main.tex` line 209–212) across the full range
`2 * j ≤ d * 2 ^ (d - 1)` (`1 ≤ d`):
`exp (-2 * j / 2 ^ (d - 2)) ≤ (1 - j / (d * 2 ^ (d - 1))) ^ (2 * d - 1)`. -/
theorem exp_neg_two_mul_div_le_pow_one_sub_div {d j : ℕ} (hd : 1 ≤ d)
    (hj : 2 * j ≤ d * 2 ^ (d - 1)) :
    Real.exp (-2 * (j : ℝ) / (2 : ℝ) ^ (d - 2)) ≤
      (1 - (j : ℝ) / ((d : ℝ) * (2 : ℝ) ^ (d - 1))) ^ (2 * d - 1) := by
  let N : ℝ := (d : ℝ) * (2 : ℝ) ^ (d - 1)
  let x : ℝ := (j : ℝ) / N
  have hN_pos : 0 < N := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp [x]
    have h2j : ((2 * j : ℕ) : ℝ) ≤ ((d * 2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at h2j
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp_1x : Real.exp (-2 * x) ≤ 1 - x := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) h1x_pos]
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have h1f : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    have h0f : ((0 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [h2f, h1f, h0f] at hsum
    ring_nf at hsum
    rw [show x * 2 = 2 * x by ring] at hsum
    have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + x ^ 2 * 2) := by
      nlinarith [sq_nonneg x, mul_nonneg hx0 (sq_nonneg x)]
    have hmul : (1 - x) * (1 + 2 * x + x ^ 2 * 2) ≤ (1 - x) * Real.exp (2 * x) :=
      mul_le_mul_of_nonneg_left hsum h1x_pos.le
    exact (inv_le_iff_one_le_mul₀ h1x_pos).mpr (by linarith)
  have hpow_ge : Real.exp (-(((2 * d - 1 : ℕ) : ℝ) * (2 * x))) ≤ (1 - x) ^ (2 * d - 1) := by
    calc Real.exp (-(((2 * d - 1 : ℕ) : ℝ) * (2 * x)))
        = (Real.exp (-2 * x)) ^ (2 * d - 1) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - x) ^ (2 * d - 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1x _
  refine (Real.exp_le_exp.mpr ?_).trans hpow_ge
  rcases eq_or_lt_of_le hd with rfl | hd2
  · norm_num [x, N]
  · have hm_le : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast (by omega : 2 * d - 1 ≤ 2 * d)
    have hN_eq : N = 2 * ((d : ℝ) * (2 : ℝ) ^ (d - 2)) := by
      dsimp [N]
      have hpow : (2 : ℝ) ^ (d - 1) = 2 * (2 : ℝ) ^ (d - 2) := by
        rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
      rw [hpow]; ring
    have h2d_eq : 2 * (d : ℝ) * (2 * x) = 2 * (j : ℝ) / (2 : ℝ) ^ (d - 2) := by
      dsimp [x]; rw [hN_eq]; field_simp
    have hprod_le : ((2 * d - 1 : ℕ) : ℝ) * (2 * x) ≤ 2 * (d : ℝ) * (2 * x) :=
      mul_le_mul_of_nonneg_right hm_le (by linarith)
    calc -2 * (j : ℝ) / (2 : ℝ) ^ (d - 2)
        = -(2 * (j : ℝ) / (2 : ℝ) ^ (d - 2)) := by ring
      _ = -(2 * (d : ℝ) * (2 * x)) := by rw [← h2d_eq]
      _ ≤ -(((2 * d - 1 : ℕ) : ℝ) * (2 * x)) := by linarith

/-- Counterexample at `d = 4` (with unshifted parameter `8`, matching `j + d = 8` at `j = 4`) for
the omitted factor of `2` in `exp(-· / 2 ^ (d - 2))` on line 209 of
`main.tex`: `(3 / 4) ^ 7 < exp (-2)`. -/
theorem pow_one_sub_div_lt_exp_neg_div_four_eight :
    (1 - (8 : ℝ) / ((4 : ℝ) * (2 : ℝ) ^ (4 - 1))) ^ (2 * 4 - 1) <
      Real.exp (-(8 : ℝ) / (2 : ℝ) ^ (4 - 2)) := by
  norm_num only [Nat.reduceSub, Nat.reduceMul]
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h1 : (127 : ℝ) / 128 ≤ Real.exp (-((1 : ℝ) / 128)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 128))]
  have hstep : Real.exp ((1 : ℝ) / 128) ≤ 128 / 127 := by
    have hinv : (Real.exp ((1 : ℝ) / 128))⁻¹ = Real.exp (-((1 : ℝ) / 128)) :=
      (Real.exp_neg _).symm
    have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 128) := Real.exp_pos _
    have h1' : (127 : ℝ) / 128 ≤ (Real.exp ((1 : ℝ) / 128))⁻¹ := hinv ▸ h1
    have hle := (le_inv_comm₀ (by norm_num) hpos).mp h1'
    linarith [show ((127 : ℝ) / 128)⁻¹ = 128 / 127 by norm_num]
  have hexp2 : Real.exp 2 = (Real.exp ((1 : ℝ) / 128)) ^ 256 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp 2
      = (Real.exp ((1 : ℝ) / 128)) ^ 256 := hexp2
    _ ≤ ((128 : ℝ) / 127) ^ 256 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 256
    _ < (2187 / 16384 : ℝ)⁻¹ := by norm_num

/-- Counterexample at `d = 4, j = 4` (`j + d = 8`) for the omitted factor of `2` in the
`arXiv:1804.09029v2` line 209 estimate
`(1 - (j + d) / (d * 2 ^ (d - 1))) ^ (2 * d - 1) ≥ exp(-(j + d) / 2 ^ (d - 2))`:
`(3 / 4) ^ 7 < exp (-2)`. -/
theorem pow_one_sub_div_lt_exp_neg_div_v2_four_four :
    (1 - ((4 : ℝ) + 4) / ((4 : ℝ) * (2 : ℝ) ^ (4 - 1))) ^ (2 * 4 - 1) <
      Real.exp (-((4 : ℝ) + 4) / (2 : ℝ) ^ (4 - 2)) := by
  simpa [show ((4 : ℝ) + 4) = 8 by norm_num] using pow_one_sub_div_lt_exp_neg_div_four_eight

/-! ### 3. Isometric subgraphs of `Q_d` and Section 4 open questions -/

/-- A graph `H` on `Fin k → Bool` is an *isometric subgraph* of `G` on `Fin d → Bool`
(`arXiv:1804.09029v2`, Section 4 context) if there exists an injective map
`ι : (Fin k → Bool) → (Fin d → Bool)` that preserves `Q_k`/`Q_d` adjacency in both directions
and embeds `H` into `G`. -/
def IsIsometricSubcubeSubgraph {k d : ℕ} (H : SimpleGraph (Fin k → Bool))
    (G : SimpleGraph (Fin d → Bool)) : Prop :=
  ∃ ι : (Fin k → Bool) → (Fin d → Bool),
    Function.Injective ι ∧
    (∀ x y, (hypercubeGraph k).Adj x y ↔ (hypercubeGraph d).Adj (ι x) (ι y)) ∧
    (∀ x y, H.Adj x y → G.Adj (ι x) (ι y))
theorem isIsometricSubcubeSubgraph_def {k d : ℕ} (H : SimpleGraph (Fin k → Bool))
    (G : SimpleGraph (Fin d → Bool)) :
    IsIsometricSubcubeSubgraph H G =
      ∃ ι : (Fin k → Bool) → (Fin d → Bool),
        Function.Injective ι ∧
        (∀ x y, (hypercubeGraph k).Adj x y ↔ (hypercubeGraph d).Adj (ι x) (ι y)) ∧
        (∀ x y, H.Adj x y → G.Adj (ι x) (ι y)) := rfl
theorem isIsometricSubcubeSubgraph_iff {k d : ℕ} (H : SimpleGraph (Fin k → Bool))
    (G : SimpleGraph (Fin d → Bool)) :
    IsIsometricSubcubeSubgraph H G ↔
      ∃ ι : (Fin k → Bool) → (Fin d → Bool),
        Function.Injective ι ∧
        (∀ x y, (hypercubeGraph k).Adj x y ↔ (hypercubeGraph d).Adj (ι x) (ι y)) ∧
        (∀ x y, H.Adj x y → G.Adj (ι x) (ι y)) := Iff.rfl

/-- Every isometric subgraph of `G` in `Q_d` is an ordinary subgraph of `G` (`¬ H.Free G`). -/
theorem IsIsometricSubcubeSubgraph.not_free {k d : ℕ} {H : SimpleGraph (Fin k → Bool)}
    {G : SimpleGraph (Fin d → Bool)} (hiso : IsIsometricSubcubeSubgraph H G) : ¬ H.Free G := by
  obtain ⟨ι, hinj, -, hadj⟩ := hiso
  intro hfree
  exact hfree ⟨SimpleGraph.Copy.mk { toFun := ι, map_rel' := fun h ↦ hadj _ _ h } hinj⟩

/-- For `H = Q_2` (`hypercubeGraph 2`), being an isometric subgraph of `G ≤ hypercubeGraph d`
coincides with containing a copy of `Q_2` in the ordinary sense
(`arXiv:1804.09029v2`, Section 4). -/
theorem isIsometricSubcubeSubgraph_hypercubeGraph_two_iff {d : ℕ}
    {G : SimpleGraph (Fin d → Bool)} (hGH : G ≤ hypercubeGraph d) :
    IsIsometricSubcubeSubgraph (hypercubeGraph 2) G ↔ ¬ (hypercubeGraph 2).Free G := by
  refine ⟨IsIsometricSubcubeSubgraph.not_free, fun hnfree ↦ ?_⟩
  rw [free_hypercubeGraph_two_iff hGH] at hnfree
  push Not at hnfree
  obtain ⟨x, i, k, hik, hsub⟩ := hnfree
  let ι : (Fin 2 → Bool) → (Fin d → Bool) := fun b j ↦
    if j = i then bne (b 0) (x i) else if j = k then bne (b 1) (x k) else x j
  have hinj : Function.Injective ι := by
    intro a b hab
    ext r; fin_cases r
    · simpa [ι] using congrFun hab i
    · simpa [ι, hik.symm] using congrFun hab k
  have hι_adj : ∀ a b : Fin 2 → Bool,
      (hypercubeGraph 2).Adj a b ↔ (hypercubeGraph d).Adj (ι a) (ι b) := by
    intro a b
    simp only [hypercubeGraph_adj_iff_exists_hypercubeFlip]
    constructor
    · rintro ⟨r, rfl⟩; fin_cases r
      · refine ⟨i, funext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [ι]
        · by_cases hjk : j = k
          · subst hjk; simp [ι, hik.symm]
          · simp [ι, hji, hjk]
      · refine ⟨k, funext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [ι, hik]
        · by_cases hjk : j = k
          · subst hjk; simp [ι, hik.symm]
          · simp [ι, hji, hjk]
    · rintro ⟨r, hr⟩
      by_cases hri : r = i
      · subst hri
        have hi' : b 0 = !a 0 := by
          have h0 : (b 0 != x r) = (!a 0 != x r) := by
            simpa [ι] using congrFun hr r
          revert h0; cases b 0 <;> cases a 0 <;> cases x r <;> decide
        have hk' : b 1 = a 1 := by
          simpa [ι, hik.symm] using congrFun hr k
        refine ⟨0, funext fun t ↦ ?_⟩
        fin_cases t
        · simpa using hi'
        · simpa using hk'
      · by_cases hrk : r = k
        · subst hrk
          have hi' : b 0 = a 0 := by
            simpa [ι, hik] using congrFun hr i
          have hk' : b 1 = !a 1 := by
            have h1 : (b 1 != x r) = (!a 1 != x r) := by
              simpa [ι, Ne.symm hik] using congrFun hr r
            revert h1; cases b 1 <;> cases a 1 <;> cases x r <;> decide
          refine ⟨1, funext fun t ↦ ?_⟩
          fin_cases t
          · simpa using hi'
          · simpa using hk'
        · have hi' : b 0 = a 0 := by
            simpa [ι, Ne.symm hri] using congrFun hr i
          have hk' : b 1 = a 1 := by
            simpa [ι, hik.symm, Ne.symm hrk] using congrFun hr k
          have hab : a = b := by
            ext t; fin_cases t
            · exact hi'.symm
            · exact hk'.symm
          subst hab
          exact (hypercubeFlip_ne_self (ι a) r hr.symm).elim
  have hv00_0 : (![false, false] : Fin 2 → Bool) 0 = false := rfl
  have hv00_1 : (![false, false] : Fin 2 → Bool) 1 = false := rfl
  have hv10_0 : (![true, false] : Fin 2 → Bool) 0 = true := rfl
  have hv10_1 : (![true, false] : Fin 2 → Bool) 1 = false := rfl
  have hv01_0 : (![false, true] : Fin 2 → Bool) 0 = false := rfl
  have hv01_1 : (![false, true] : Fin 2 → Bool) 1 = true := rfl
  have hv11_0 : (![true, true] : Fin 2 → Bool) 0 = true := rfl
  have hv11_1 : (![true, true] : Fin 2 → Bool) 1 = true := rfl
  have h00 : ι ![false, false] = x := by
    funext j; by_cases hji : j = i
    · subst hji; simp [ι, hv00_0]
    · by_cases hjk : j = k
      · subst hjk; simp [ι, hv00_1, hik.symm]
      · simp [ι, hji, hjk]
  have h10 : ι ![true, false] = hypercubeFlip x i := by
    funext j; by_cases hji : j = i
    · subst hji; simp [ι, hv10_0]
    · by_cases hjk : j = k
      · subst hjk; simp [ι, hv10_1, hik.symm]
      · simp [ι, hji, hjk]
  have h01 : ι ![false, true] = hypercubeFlip x k := by
    funext j; by_cases hji : j = i
    · subst hji; simp [ι, hv01_0, hik]
    · by_cases hjk : j = k
      · subst hjk; simp [ι, hv01_1, hik.symm]
      · simp [ι, hji, hjk]
  have h11 : ι ![true, true] = hypercubeFlip (hypercubeFlip x i) k := by
    funext j; by_cases hji : j = i
    · subst hji; simp [ι, hv11_0, hik]
    · by_cases hjk : j = k
      · subst hjk; simp [ι, hv11_1, hik.symm]
      · simp [ι, hji, hjk]
  refine ⟨ι, hinj, hι_adj, fun a b hab ↦ ?_⟩
  have he_sq : s(ι a, ι b) ∈ (hypercubeSquareEdges x i k : Set (Sym2 (Fin d → Bool))) := by
    rw [hypercubeSquareEdges_def, hypercubeSquareOtherEdges_def, hypercubeIncidentEdge_def]
    have hcases : (a = ![false, false] ∧ b = ![true, false]) ∨
        (a = ![true, false] ∧ b = ![false, false]) ∨
        (a = ![false, false] ∧ b = ![false, true]) ∨
        (a = ![false, true] ∧ b = ![false, false]) ∨
        (a = ![true, false] ∧ b = ![true, true]) ∨
        (a = ![true, true] ∧ b = ![true, false]) ∨
        (a = ![false, true] ∧ b = ![true, true]) ∨
        (a = ![true, true] ∧ b = ![false, true]) := by
      revert a b; decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [h00, h10, h01, h11, hypercubeFlip_comm x hik, Sym2.eq_swap]
  rw [← mem_edgeSet]
  exact hsub he_sq

/-- Separation between ordinary and isometric subgraphs (`arXiv:1804.09029v2`, Section 4): for
the $4$-vertex path `P_4` in `Q_2` (obtained by deleting one edge of `Q_2`), there exists a
subgraph `G ≤ Q_3` containing `P_4` as an ordinary subgraph (`¬ P_4.Free G`) yet not as an
isometric subgraph. -/
theorem exists_not_free_and_not_isIsometricSubcubeSubgraph_pathFour :
    ∃ (P4 : SimpleGraph (Fin 2 → Bool)) (G : SimpleGraph (Fin 3 → Bool)),
      P4 ≤ hypercubeGraph 2 ∧ G ≤ hypercubeGraph 3 ∧
      ¬ P4.Free G ∧ ¬ IsIsometricSubcubeSubgraph P4 G := by
  let v00 : Fin 2 → Bool := ![false, false]
  let v10 : Fin 2 → Bool := ![true, false]
  let v11 : Fin 2 → Bool := ![true, true]
  let v01 : Fin 2 → Bool := ![false, true]
  let P4 : SimpleGraph (Fin 2 → Bool) :=
    fromEdgeSet {s(v00, v10), s(v10, v11), s(v11, v01)}
  let w0 : Fin 3 → Bool := ![false, false, false]
  let w1 : Fin 3 → Bool := ![true, false, false]
  let w2 : Fin 3 → Bool := ![true, true, false]
  let w3 : Fin 3 → Bool := ![true, true, true]
  let G : SimpleGraph (Fin 3 → Bool) :=
    fromEdgeSet {s(w0, w1), s(w1, w2), s(w2, w3)}
  refine ⟨P4, G, ?_, ?_, ?_, ?_⟩
  · intro a b hab; rw [fromEdgeSet_adj] at hab
    rcases hab.1 with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b hab; rw [fromEdgeSet_adj] at hab
    rcases hab.1 with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro hfree
    let gFun : (Fin 2 → Bool) → (Fin 3 → Bool) := fun b ↦
      if b 0 then (if b 1 then w2 else w1) else (if b 1 then w3 else w0)
    have hgInj : Function.Injective gFun := by decide
    have hgAdj : ∀ {a b : Fin 2 → Bool}, P4.Adj a b → G.Adj (gFun a) (gFun b) := by
      intro a b hab
      rw [fromEdgeSet_adj] at hab ⊢
      revert a b; decide
    exact hfree ⟨SimpleGraph.Copy.mk { toFun := gFun, map_rel' := hgAdj } hgInj⟩
  · rintro ⟨ι, hinj, hiso, hadj⟩
    have h01 : P4.Adj v00 v10 := by simp [P4, v00, v10, fromEdgeSet_adj]
    have h12 : P4.Adj v10 v11 := by simp [P4, v10, v11, fromEdgeSet_adj]
    have h23 : P4.Adj v11 v01 := by simp [P4, v11, v01, fromEdgeSet_adj]
    have h03_Q2 : (hypercubeGraph 2).Adj v00 v01 := by decide
    have h03_Q3 : (hypercubeGraph 3).Adj (ι v00) (ι v01) := (hiso v00 v01).mp h03_Q2
    have hG_mem : ∀ x y : Fin 3 → Bool, G.Adj x y →
        (x = w0 ∨ x = w1 ∨ x = w2 ∨ x = w3) ∧ (y = w0 ∨ y = w1 ∨ y = w2 ∨ y = w3) := by
      intro x y hxy
      rw [fromEdgeSet_adj] at hxy
      rcases hxy.1 with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hQ3_to_G : ∀ x y : Fin 3 → Bool,
        (x = w0 ∨ x = w1 ∨ x = w2 ∨ x = w3) →
        (y = w0 ∨ y = w1 ∨ y = w2 ∨ y = w3) →
        (hypercubeGraph 3).Adj x y → G.Adj x y := by
      rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hadj3
      all_goals
        first
        | exact absurd hadj3 (by decide)
        | simp [G, w0, w1, w2, w3, fromEdgeSet_adj]
    have h03_G : G.Adj (ι v00) (ι v01) :=
      hQ3_to_G _ _ (hG_mem _ _ (hadj v00 v10 h01)).1 (hG_mem _ _ (hadj v11 v01 h23)).2 h03_Q3
    have hι_Q2 : ∀ a b : Fin 2 → Bool, (hypercubeGraph 2).Adj a b → G.Adj (ι a) (ι b) := by
      intro a b hab
      have hcases : (a = v00 ∧ b = v10) ∨ (a = v10 ∧ b = v00) ∨
          (a = v10 ∧ b = v11) ∨ (a = v11 ∧ b = v10) ∨
          (a = v11 ∧ b = v01) ∨ (a = v01 ∧ b = v11) ∨
          (a = v00 ∧ b = v01) ∨ (a = v01 ∧ b = v00) := by
        revert a b; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj v00 v10 h01
      · exact (hadj v00 v10 h01).symm
      · exact hadj v10 v11 h12
      · exact (hadj v10 v11 h12).symm
      · exact hadj v11 v01 h23
      · exact (hadj v11 v01 h23).symm
      · exact h03_G
      · exact h03_G.symm
    have hw0_deg1 : ∀ y : Fin 3 → Bool, G.Adj w0 y → y = w1 := by
      intro y hy; rw [fromEdgeSet_adj] at hy
      rcases hy.1 with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h', _⟩
        · rfl
        · exact absurd h' (by decide)
      · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · rcases Sym2.eq_iff.mp h3 with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
    have hw3_deg1 : ∀ y : Fin 3 → Bool, G.Adj w3 y → y = w2 := by
      intro y hy; rw [fromEdgeSet_adj] at hy
      rcases hy.1 with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · rcases Sym2.eq_iff.mp h3 with ⟨h', _⟩ | ⟨_, rfl⟩
        · exact absurd h' (by decide)
        · rfl
    have hQ2_two_nbrs : ∀ v : Fin 2 → Bool, ∃ u₁ u₂ : Fin 2 → Bool,
        u₁ ≠ u₂ ∧ (hypercubeGraph 2).Adj v u₁ ∧ (hypercubeGraph 2).Adj v u₂ := by decide
    have hι_mid : ∀ v : Fin 2 → Bool, ι v = w1 ∨ ι v = w2 := by
      intro v
      obtain ⟨u₁, u₂, hu12, hvu1, hvu2⟩ := hQ2_two_nbrs v
      have hmem := (hG_mem _ _ (hι_Q2 v u₁ hvu1)).1
      rcases hmem with h0 | h1 | h2 | h3
      · exfalso
        have e1 := hw0_deg1 _ (h0 ▸ hι_Q2 v u₁ hvu1)
        have e2 := hw0_deg1 _ (h0 ▸ hι_Q2 v u₂ hvu2)
        exact hu12 (hinj (e1.trans e2.symm))
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso
        have e1 := hw3_deg1 _ (h3 ▸ hι_Q2 v u₁ hvu1)
        have e2 := hw3_deg1 _ (h3 ▸ hι_Q2 v u₂ hvu2)
        exact hu12 (hinj (e1.trans e2.symm))
    rcases hι_mid v00 with h0 | h0 <;> rcases hι_mid v10 with h1 | h1 <;>
      rcases hι_mid v11 with h2 | h2
    all_goals
      first
      | exact absurd (hinj (h0.trans h1.symm)) (by decide)
      | exact absurd (hinj (h0.trans h2.symm)) (by decide)
      | exact absurd (hinj (h1.trans h2.symm)) (by decide)

/-- **Question 6 (`arXiv:1804.09029v2`, Section 4)**: for a fixed subcube dimension `k`, is the
expected number of empty copies of `Q_k` in `G_M` bounded away from `0` as `d → ∞`? -/
def HypercubeEmptySubcubeExpectedPositiveQuestion (k : ℕ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    ε ≤ ∫ G, ({c : (hypercubeGraph k).Copy (hypercubeGraph d) |
        Disjoint (Sym2.map c '' (hypercubeGraph k).edgeSet) G.edgeSet}.ncard : ℝ)
      ∂((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2))

/-- **Question 7 (`arXiv:1804.09029v2`, Section 4)**: asymptotic order of magnitude `f(d)` for
the expected edge count of the `(Q_d, F)`-free process for a fixed forbidden graph `F`. -/
def HypercubeGeneralFreeProcessQuestion {W : Type*} (F : SimpleGraph W) (f : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    Tendsto (fun d : ℕ ↦
      ((hypercubeGraph d).freeProcessLaw F).real
        {G : SimpleGraph (Fin d → Bool) |
          c₁ * f d ≤ (G.edgeSet.ncard : ℝ) ∧ (G.edgeSet.ncard : ℝ) ≤ c₂ * f d})
      atTop (𝓝 1)

end Papers.arxiv_1804_09029
