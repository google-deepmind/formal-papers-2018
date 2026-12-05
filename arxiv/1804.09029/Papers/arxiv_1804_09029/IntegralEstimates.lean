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

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Integral Estimates and Heuristic ODE Trajectories for the Hypercube $Q_2$-Free Process

Measure-theoretic probability bridges on `[0, 1]`, integral inequalities, asymptotic covariance
estimates, and differential-equation trajectory verifications for J. Robert Johnson and Trevor
Pinto, *The $Q_2$-free process in the hypercube*, `arXiv:1804.09029v2`
(`main.tex`).

## Main declarations

* **Uniform-measure bridges on `[0, 1]`**:
  `Papers.arxiv_1804_09029.uniformMeasure_zero_one_real_Iic`,
  `Papers.arxiv_1804_09029.uniformMeasure_zero_one_real_Ioi`,
  `Papers.arxiv_1804_09029.pi_uniformMeasure_zero_one_real_lt_max_fin_three`,
  `Papers.arxiv_1804_09029.integrable_uniformMeasure_zero_one_iff_intervalIntegrable`,
  `Papers.arxiv_1804_09029.integral_uniformMeasure_zero_one_eq_intervalIntegral`.
* **Single-edge good probability integrals and sharp bounds**:
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_def`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_zero`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_one`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_def`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_zero_right`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_one_right`,
  `Papers.arxiv_1804_09029.integrable_one_sub_cube_pow_uniformMeasure`,
  `Papers.arxiv_1804_09029.integral_uniformMeasure_one_sub_cube_pow`,
  `Papers.arxiv_1804_09029.integrable_indicator_Iic_one_sub_cube_pow_uniformMeasure`,
  `Papers.arxiv_1804_09029.integral_uniformMeasure_indicator_Iic_one_sub_cube_pow`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_nonneg`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_nonneg`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_le_one`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_le_hypercubeGoodEdgeProb`,
  `Papers.arxiv_1804_09029.mul_one_sub_cube_pow_le_hypercubeTruncatedGoodEdgeProb`,
  `Papers.arxiv_1804_09029.rpow_neg_one_third_mem_Icc`,
  `Papers.arxiv_1804_09029.hypercubeTruncatedGoodEdgeProb_rpow_le_hypercubeGoodEdgeProb`,
  `Papers.arxiv_1804_09029.rpow_mul_one_sub_one_div_pow_le_hypercubeTruncatedGoodEdgeProb`,
  `Papers.arxiv_1804_09029.rpow_mul_one_sub_one_div_pow_le_hypercubeGoodEdgeProb`,
  `Papers.arxiv_1804_09029.tendsto_one_sub_one_div_pow_sub_one`,
  `Papers.arxiv_1804_09029.sub_quartic_div_four_mul_rpow_le_hypercubeTruncatedGoodEdgeProb`,
  `Papers.arxiv_1804_09029.three_fourths_mul_rpow_le_hypercubeTruncatedGoodEdgeProb`,
  `Papers.arxiv_1804_09029.three_fourths_mul_rpow_le_hypercubeGoodEdgeProb`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_pos`,
  `Papers.arxiv_1804_09029.three_eighths_mul_rpow_two_thirds_mul_two_pow_le`,
  `Papers.arxiv_1804_09029.inv_exp_one_lt_three_eighths`,
  `Papers.arxiv_1804_09029.exists_mem_Ioo_half_mul_sub_quartic_gt_of_lt_inv_exp_one`,
  `Papers.arxiv_1804_09029.hypercubeGoodEdgeProb_le_three_mul_rpow`,
  `Papers.arxiv_1804_09029.exists_pos_hypercubeGoodEdgeProb_le_mul_rpow`.
* **Incident-pair good probability integral and covariance asymptotics**:
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_def`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_symm`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairGoodProb`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairGoodProb_def`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairGoodProb_eq_intervalIntegral`,
  `Papers.arxiv_1804_09029.integrable_uncurry_hypercubeIncidentPairIntegrand_prod`,
  `Papers.arxiv_1804_09029.integral_prod_hypercubeIncidentPairIntegrand`,
  `Papers.arxiv_1804_09029.prod_uniformMeasure_zero_one_real_max_lt_max`,
  `Papers.arxiv_1804_09029.pi_uniformMeasure_zero_one_real_incident_pair_fin_five`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_nonneg`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_left`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_right`,
  `Papers.arxiv_1804_09029.neg_max_sq_le_hypercubeIncidentPairIntegrand_sub`,
  `Papers.arxiv_1804_09029.hypercubeIncidentPairIntegrand_sub_le_three_mul_rpow`,
  `Papers.arxiv_1804_09029.integral_hypercubeIncidentPairIntegrand_sub_on_small_box_le`,
  `Papers.arxiv_1804_09029.abs_hypercubeIncidentPairGoodProb_sub_sq_le`,
  `Papers.arxiv_1804_09029.tendsto_rpow_two_thirds_mul_hypercubeIncidentPairGoodProb_sub_sq`.
* **Heuristic differential-equation trajectories**:
  `Papers.arxiv_1804_09029.hypercubeHeuristicQ`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicQ_def`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicQ_zero`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicW`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicW_def`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicW_zero`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicX`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicX_def`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicX_zero`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicY`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicY_def`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicY_zero`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicQ_pos`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicW_pos`,
  `Papers.arxiv_1804_09029.hypercubeHeuristicQ_ne_zero`,
  `Papers.arxiv_1804_09029.hasDerivAt_hypercubeHeuristicQ`,
  `Papers.arxiv_1804_09029.hasDerivAt_hypercubeHeuristicX`,
  `Papers.arxiv_1804_09029.hasDerivAt_hypercubeHeuristicY`,
  `Papers.arxiv_1804_09029.hasDerivAt_hypercubeHeuristicW`,
  `Papers.arxiv_1804_09029.differentiable_hypercubeHeuristicQ`,
  `Papers.arxiv_1804_09029.differentiable_hypercubeHeuristicX`,
  `Papers.arxiv_1804_09029.differentiable_hypercubeHeuristicY`,
  `Papers.arxiv_1804_09029.differentiable_hypercubeHeuristicW`,
  `Papers.arxiv_1804_09029.deriv_hypercubeHeuristicQ`,
  `Papers.arxiv_1804_09029.deriv_hypercubeHeuristicX`,
  `Papers.arxiv_1804_09029.deriv_hypercubeHeuristicY`,
  `Papers.arxiv_1804_09029.deriv_hypercubeHeuristicW`.

## Source correspondence

* Section 2, Theorem 2 (lines 78–90, 102–104): single-edge good probability integral
  `hypercubeGoodEdgeProb`, truncated prefix integral `hypercubeTruncatedGoodEdgeProb`, rectangle
  and Bernoulli lower bounds, `(1 - 1 / d) ^ (d - 1) → e⁻¹`, sharp `c < e⁻¹` constant witness,
  and matching `O(d^{-1/3})` upper bound.
* Section 2, Theorem 3 (lines 118–154): joint incident-pair good probability integral
  `hypercubeIncidentPairGoodProb`, conditional probability identities over independent uniform
  variables, small-box bound `3 * d^{-3/4}`, and two-sided covariance estimate
  `d^{2/3} * (r_d - p_d^2) → 0`.
* Section 3 (lines 179–186): closed-form heuristic trajectory functions
  `(hypercubeHeuristicQ, hypercubeHeuristicW, hypercubeHeuristicX, hypercubeHeuristicY)` and their
  coupled ordinary differential equations.

## Formalization Notes

* `main.tex`, Section 2, line 136: for $\max\{x, y\} > d^{-1/4}$,
  the tail bound on $f(x, y, d)$ and $g(x, y, d)$ is printed as $\exp(d^{-1/4}) > 1$ instead of
  $\exp(-d^{1/4})$ (or $\exp(-(d - 1) d^{-3/4})$). `one_lt_exp_rpow_neg_one_fourth_two` notes
  that $\exp(2^{-1/4}) > 1$, while `abs_hypercubeIncidentPairGoodProb_sub_sq_le` establishes the
  decaying tail bound $48 d^{-3/4} = o(d^{-2/3})$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1804_09029

/-! ### Uniform-measure probability and integral bridges on `[0, 1]` -/

/-- Under the standard uniform law on `[0, 1]`, the real measure of `(-∞, x]` equals `x` for every
`x ∈ [0, 1]`. -/
theorem uniformMeasure_zero_one_real_Iic {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic x) = x := by
  have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans hx.2⟩⟩
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  simp [hx.1]

/-- Under the standard uniform law on `[0, 1]`, the real measure of `(x, ∞)` equals `1 - x` for
every `x ∈ [0, 1]`. -/
theorem uniformMeasure_zero_one_real_Ioi {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioi x) = 1 - x := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    uniformMeasure_zero_one_real_Iic hx]

/-- Under three independent standard uniform variables on `[0, 1]`, the probability that their
maximum exceeds `x ∈ [0, 1]` equals `1 - x ^ 3`. -/
theorem pi_uniformMeasure_zero_one_real_lt_max_fin_three {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)).real
      {u : Fin 3 → ℝ | x < max (u 0) (max (u 1) (u 2))} = 1 - x ^ 3 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Iic x
  have hset : {u : Fin 3 → ℝ | x < max (u 0) (max (u 1) (u 2))} = boxᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, box, Set.mem_univ_pi, Set.mem_Iic,
      Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.forall_iff, and_true]
    rw [← not_le, max_le_iff, max_le_iff]
  have hbox : (Measure.pi fun _ : Fin 3 ↦ μ).real box = x ^ 3 := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_three, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, uniformMeasure_zero_one_real_Iic hx]
    ring
  rw [hset, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic), hbox]

/-- Integrability with respect to `TauCeti.Probability.uniformMeasure 0 1` is equivalent to
interval integrability over `0..1` with respect to Lebesgue measure. -/
theorem integrable_uniformMeasure_zero_one_iff_intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f (TauCeti.Probability.uniformMeasure 0 1) ↔
      IntervalIntegrable f volume 0 1 := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  rw [hμ, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn]

/-- Integrating against `TauCeti.Probability.uniformMeasure 0 1` coincides with the interval
integral over `(0 : ℝ)..1`. -/
theorem integral_uniformMeasure_zero_one_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(TauCeti.Probability.uniformMeasure 0 1) = ∫ x in (0 : ℝ)..1, f x := by
  simpa using TauCeti.Probability.integral_uniformMeasure (zero_le_one : (0 : ℝ) ≤ 1) f

/-! ### Single-edge good probability integral and sharp bounds -/

/-- The probability `∫ x in 0..1, (1 - x ^ 3) ^ (d - 1)` that a fixed hypercube edge is good under
a uniform random edge ordering of `Q_d`. -/
noncomputable def hypercubeGoodEdgeProb (d : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x ^ 3) ^ (d - 1)

/-- Explicit interval-integral formula for `hypercubeGoodEdgeProb`. -/
theorem hypercubeGoodEdgeProb_def (d : ℕ) :
    hypercubeGoodEdgeProb d = ∫ x in (0 : ℝ)..1, (1 - x ^ 3) ^ (d - 1) := rfl

/-- Evaluation of `hypercubeGoodEdgeProb` at `d = 0`. -/
@[simp, grind =]
theorem hypercubeGoodEdgeProb_zero : hypercubeGoodEdgeProb 0 = 1 := by
  simp [hypercubeGoodEdgeProb]

/-- Evaluation of `hypercubeGoodEdgeProb` at `d = 1`. -/
@[simp, grind =]
theorem hypercubeGoodEdgeProb_one : hypercubeGoodEdgeProb 1 = 1 := by
  simp [hypercubeGoodEdgeProb]

/-- The truncated good-edge probability integral `∫ x in 0..t, (1 - x ^ 3) ^ (d - 1)` corresponding
to good edges arriving by threshold `t`. -/
noncomputable def hypercubeTruncatedGoodEdgeProb (d : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, (1 - x ^ 3) ^ (d - 1)

/-- Explicit interval-integral formula for `hypercubeTruncatedGoodEdgeProb`. -/
theorem hypercubeTruncatedGoodEdgeProb_def (d : ℕ) (t : ℝ) :
    hypercubeTruncatedGoodEdgeProb d t = ∫ x in (0 : ℝ)..t, (1 - x ^ 3) ^ (d - 1) := rfl

/-- Evaluation of `hypercubeTruncatedGoodEdgeProb` at threshold `t = 0`. -/
@[simp, grind =]
theorem hypercubeTruncatedGoodEdgeProb_zero_right (d : ℕ) :
    hypercubeTruncatedGoodEdgeProb d 0 = 0 := by
  simp [hypercubeTruncatedGoodEdgeProb]

/-- Evaluation of `hypercubeTruncatedGoodEdgeProb` at threshold `t = 1`. -/
@[simp, grind =]
theorem hypercubeTruncatedGoodEdgeProb_one_right (d : ℕ) :
    hypercubeTruncatedGoodEdgeProb d 1 = hypercubeGoodEdgeProb d := rfl

private lemma continuous_one_sub_cube_pow (d : ℕ) :
    Continuous fun x : ℝ ↦ (1 - x ^ 3) ^ (d - 1) := by fun_prop

private lemma one_sub_cube_pow_mem_Icc (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x ^ 3) ^ (d - 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hx3_0 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
  have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
  exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- The polynomial `(1 - x ^ 3) ^ (d - 1)` is integrable with respect to the standard uniform
measure on `[0, 1]`. -/
theorem integrable_one_sub_cube_pow_uniformMeasure (d : ℕ) :
    Integrable (fun x : ℝ ↦ (1 - x ^ 3) ^ (d - 1)) (TauCeti.Probability.uniformMeasure 0 1) := by
  rw [integrable_uniformMeasure_zero_one_iff_intervalIntegrable]
  exact (continuous_one_sub_cube_pow d).intervalIntegrable 0 1

/-- Integrating `(1 - x ^ 3) ^ (d - 1)` against `TauCeti.Probability.uniformMeasure 0 1` yields
`hypercubeGoodEdgeProb d`. -/
theorem integral_uniformMeasure_one_sub_cube_pow (d : ℕ) :
    ∫ x, (1 - x ^ 3) ^ (d - 1) ∂(TauCeti.Probability.uniformMeasure 0 1) =
      hypercubeGoodEdgeProb d := by
  rw [integral_uniformMeasure_zero_one_eq_intervalIntegral, hypercubeGoodEdgeProb_def]

/-- The truncated indicator `(Set.Iic t).indicator (fun x ↦ (1 - x ^ 3) ^ (d - 1))` is integrable
against `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem integrable_indicator_Iic_one_sub_cube_pow_uniformMeasure (d : ℕ) (t : ℝ) :
    Integrable ((Set.Iic t).indicator fun x : ℝ ↦ (1 - x ^ 3) ^ (d - 1))
      (TauCeti.Probability.uniformMeasure 0 1) :=
  (integrable_one_sub_cube_pow_uniformMeasure d).indicator measurableSet_Iic

/-- Integrating `(Set.Iic t).indicator (fun x ↦ (1 - x ^ 3) ^ (d - 1))` against
`TauCeti.Probability.uniformMeasure 0 1` for `t ∈ [0, 1]` yields
`hypercubeTruncatedGoodEdgeProb d t`. -/
theorem integral_uniformMeasure_indicator_Iic_one_sub_cube_pow (d : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, (Set.Iic t).indicator (fun x ↦ (1 - x ^ 3) ^ (d - 1)) x
        ∂(TauCeti.Probability.uniformMeasure 0 1) =
      hypercubeTruncatedGoodEdgeProb d t := by
  have hinter : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht.2⟩⟩
  rw [integral_uniformMeasure_zero_one_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hinter,
    ← intervalIntegral.integral_of_le ht.1, hypercubeTruncatedGoodEdgeProb_def]

/-- For `t ∈ [0, 1]`, `hypercubeTruncatedGoodEdgeProb d t` is nonnegative. -/
theorem hypercubeTruncatedGoodEdgeProb_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ hypercubeTruncatedGoodEdgeProb d t := by
  rw [hypercubeTruncatedGoodEdgeProb_def]
  exact intervalIntegral.integral_nonneg ht.1 fun x hx ↦
    (one_sub_cube_pow_mem_Icc d ⟨hx.1, hx.2.trans ht.2⟩).1

/-- The good-edge probability `hypercubeGoodEdgeProb d` is nonnegative for every `d`. -/
theorem hypercubeGoodEdgeProb_nonneg (d : ℕ) : 0 ≤ hypercubeGoodEdgeProb d :=
  hypercubeTruncatedGoodEdgeProb_nonneg d ⟨zero_le_one, le_rfl⟩

/-- The good-edge probability `hypercubeGoodEdgeProb d` is at most `1` for every `d`. -/
theorem hypercubeGoodEdgeProb_le_one (d : ℕ) : hypercubeGoodEdgeProb d ≤ 1 := by
  rw [hypercubeGoodEdgeProb_def]
  calc (∫ x in (0 : ℝ)..1, (1 - x ^ 3) ^ (d - 1))
      ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
          ((continuous_one_sub_cube_pow d).intervalIntegrable 0 1) intervalIntegrable_const
          fun x hx ↦ (one_sub_cube_pow_mem_Icc d hx).2
    _ = 1 := by simp

/-- Truncating the good-edge integral at `t ∈ [0, 1]` bounds `hypercubeGoodEdgeProb d` from
below. -/
theorem hypercubeTruncatedGoodEdgeProb_le_hypercubeGoodEdgeProb (d : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    hypercubeTruncatedGoodEdgeProb d t ≤ hypercubeGoodEdgeProb d := by
  rw [hypercubeTruncatedGoodEdgeProb_def, hypercubeGoodEdgeProb_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_one_sub_cube_pow d).intervalIntegrable 0 t)
      ((continuous_one_sub_cube_pow d).intervalIntegrable t 1)]
  have hrem : 0 ≤ ∫ x in t..1, (1 - x ^ 3) ^ (d - 1) :=
    intervalIntegral.integral_nonneg ht.2 fun x hx ↦
      (one_sub_cube_pow_mem_Icc d ⟨ht.1.trans hx.1, hx.2⟩).1
  linarith

/-- Since `x ↦ (1 - x ^ 3) ^ (d - 1)` is nonincreasing on `[0, t] ⊆ [0, 1]`, the truncated
integral is bounded below by `t * (1 - t ^ 3) ^ (d - 1)`. -/
theorem mul_one_sub_cube_pow_le_hypercubeTruncatedGoodEdgeProb (d : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - t ^ 3) ^ (d - 1) ≤ hypercubeTruncatedGoodEdgeProb d t := by
  rw [hypercubeTruncatedGoodEdgeProb_def]
  have hconst : t * (1 - t ^ 3) ^ (d - 1) = ∫ _ in (0 : ℝ)..t, (1 - t ^ 3) ^ (d - 1) := by
    simp [smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
    ((continuous_one_sub_cube_pow d).intervalIntegrable 0 t) fun x hx ↦ ?_
  have hx3 : x ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
  exact pow_le_pow_left₀ (sub_nonneg.2 ht3) (by linarith) (d - 1)

private lemma rpow_neg_inv_nat_mem_Icc {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (d : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  exact ⟨Real.rpow_nonneg (by positivity) _,
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk0)⟩

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (n : ℕ) :
    (x ^ r) ^ n = x ^ (r * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private lemma rpow_neg_one_third_cube {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / (d : ℝ) := by
  calc ((d : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = (d : ℝ) ^ (-(1 : ℝ) / 3 * (3 : ℕ)) :=
        rpow_pow_nat (by positivity) _ 3
    _ = (d : ℝ) ^ (-1 : ℝ) := by norm_num
    _ = 1 / (d : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- For `1 ≤ d`, the threshold `(d : ℝ) ^ (-(1 : ℝ) / 3)` lies in `[0, 1]`. -/
theorem rpow_neg_one_third_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(1 : ℝ) / 3) ∈ Set.Icc (0 : ℝ) 1 := by
  simpa using rpow_neg_inv_nat_mem_Icc hd (k := 3) (by decide)

/-- For `1 ≤ d`, truncating at `(d : ℝ) ^ (-(1 : ℝ) / 3)` bounds `hypercubeGoodEdgeProb d` from
below. -/
theorem hypercubeTruncatedGoodEdgeProb_rpow_le_hypercubeGoodEdgeProb {d : ℕ} (hd : 1 ≤ d) :
    hypercubeTruncatedGoodEdgeProb d ((d : ℝ) ^ (-(1 : ℝ) / 3)) ≤ hypercubeGoodEdgeProb d :=
  hypercubeTruncatedGoodEdgeProb_le_hypercubeGoodEdgeProb d (rpow_neg_one_third_mem_Icc hd)

/-- For `1 ≤ d`, `d ^ (-1 / 3) * (1 - 1 / d) ^ (d - 1)` bounds
`hypercubeTruncatedGoodEdgeProb d (d ^ (-1 / 3))` from below. -/
theorem rpow_mul_one_sub_one_div_pow_le_hypercubeTruncatedGoodEdgeProb {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(1 : ℝ) / 3) * (1 - 1 / (d : ℝ)) ^ (d - 1) ≤
      hypercubeTruncatedGoodEdgeProb d ((d : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have h := mul_one_sub_cube_pow_le_hypercubeTruncatedGoodEdgeProb d (rpow_neg_one_third_mem_Icc hd)
  rwa [rpow_neg_one_third_cube hd] at h

/-- For `1 ≤ d`, `d ^ (-1 / 3) * (1 - 1 / d) ^ (d - 1) ≤ hypercubeGoodEdgeProb d`. -/
theorem rpow_mul_one_sub_one_div_pow_le_hypercubeGoodEdgeProb {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(1 : ℝ) / 3) * (1 - 1 / (d : ℝ)) ^ (d - 1) ≤ hypercubeGoodEdgeProb d :=
  (rpow_mul_one_sub_one_div_pow_le_hypercubeTruncatedGoodEdgeProb hd).trans
    (hypercubeTruncatedGoodEdgeProb_rpow_le_hypercubeGoodEdgeProb hd)

/-- As `d → ∞`, `(1 - 1 / d) ^ (d - 1)` converges to `Real.exp (-1)`. -/
theorem tendsto_one_sub_one_div_pow_sub_one :
    Tendsto (fun d : ℕ ↦ (1 - 1 / (d : ℝ)) ^ (d - 1)) atTop (𝓝 (Real.exp (-1))) := by
  have hpow : Tendsto (fun d : ℕ ↦ (1 - 1 / (d : ℝ)) ^ d) atTop (𝓝 (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1 : ℝ)
  have hbase : Tendsto (fun d : ℕ ↦ 1 - 1 / (d : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hquot : Tendsto (fun d : ℕ ↦ (1 - 1 / (d : ℝ)) ^ d / (1 - 1 / (d : ℝ))) atTop
      (𝓝 (Real.exp (-1))) := by
    have h := hpow.div hbase one_ne_zero
    rwa [div_one] at h
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hlt : 1 / (d : ℝ) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hd)
  have hne : 1 - 1 / (d : ℝ) ≠ 0 := by linarith
  have hp : ∀ a : ℝ, a ^ d = a ^ (d - 1) * a := fun a ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
  rw [hp, mul_div_cancel_right₀ _ hne]

/-- Bernoulli lower bound on the truncated good-edge integral: for every `1 ≤ d` and `α ∈ [0, 1]`,
`(α - α ^ 4 / 4) * d ^ (-1 / 3) ≤ hypercubeTruncatedGoodEdgeProb d (α * d ^ (-1 / 3))`. -/
theorem sub_quartic_div_four_mul_rpow_le_hypercubeTruncatedGoodEdgeProb {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α - α ^ 4 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3) ≤
      hypercubeTruncatedGoodEdgeProb d (α * (d : ℝ) ^ (-(1 : ℝ) / 3)) := by
  let t₀ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 3)
  let t : ℝ := α * t₀
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := rpow_neg_one_third_mem_Icc hd
  have ht0 : 0 ≤ t := mul_nonneg hα.1 ht₀.1
  have ht1 : t ≤ 1 := (mul_le_of_le_one_right hα.1 ht₀.2).trans hα.2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ ↦ y - (d : ℝ) * y ^ 4 / 4) (1 - (d : ℝ) * x ^ 3) x := fun x _ ↦ by
    have h4 : HasDerivAt (fun y : ℝ ↦ (d : ℝ) * y ^ 4 / 4) ((d : ℝ) * x ^ 3) x := by
      convert ((hasDerivAt_pow 4 x).const_mul (d : ℝ)).div_const (4 : ℝ) using 1; ring
    exact (hasDerivAt_id x).sub h4
  have hint : ∫ x in (0 : ℝ)..t, (1 - (d : ℝ) * x ^ 3) = t - (d : ℝ) * t ^ 4 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - (d : ℝ) * x ^ 3).intervalIntegrable 0 t)]
    ring
  have hmono : (∫ x in (0 : ℝ)..t, (1 - (d : ℝ) * x ^ 3)) ≤
      ∫ x in (0 : ℝ)..t, (1 - x ^ 3) ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on ht0
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - (d : ℝ) * x ^ 3).intervalIntegrable 0 t)
      ((continuous_one_sub_cube_pow d).intervalIntegrable 0 t) fun x hx ↦ ?_
    have hx3_0 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 (hx.2.trans ht1)
    have hbern : 1 - ((d - 1 : ℕ) : ℝ) * x ^ 3 ≤ (1 - x ^ 3) ^ (d - 1) := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x ^ 3) (by linarith) (d - 1)
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    linarith [mul_le_mul_of_nonneg_right hd_sub hx3_0]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hval : t - (d : ℝ) * t ^ 4 / 4 = (α - α ^ 4 / 4) * t₀ := by
    have ht4 : t ^ 4 = α ^ 4 * (t₀ ^ 3 * t₀) := by dsimp [t]; ring
    rw [ht4, rpow_neg_one_third_cube hd]
    dsimp [t]
    field_simp
  rw [hypercubeTruncatedGoodEdgeProb_def, ← hval, ← hint]
  exact hmono

/-- For every `1 ≤ d`, `(3 / 4) * d ^ (-1 / 3)` bounds
`hypercubeTruncatedGoodEdgeProb d (d ^ (-1 / 3))` from below. -/
theorem three_fourths_mul_rpow_le_hypercubeTruncatedGoodEdgeProb {d : ℕ} (hd : 1 ≤ d) :
    (3 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3) ≤
      hypercubeTruncatedGoodEdgeProb d ((d : ℝ) ^ (-(1 : ℝ) / 3)) := by
  calc (3 / 4 : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)
      = (1 - 1 ^ 4 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3) := by norm_num
    _ ≤ hypercubeTruncatedGoodEdgeProb d (1 * (d : ℝ) ^ (-(1 : ℝ) / 3)) :=
        sub_quartic_div_four_mul_rpow_le_hypercubeTruncatedGoodEdgeProb hd ⟨zero_le_one, le_rfl⟩
    _ = hypercubeTruncatedGoodEdgeProb d ((d : ℝ) ^ (-(1 : ℝ) / 3)) := by rw [one_mul]

/-- Non-asymptotic Bernoulli lower bound: for every `1 ≤ d`,
`(3 / 4) * d ^ (-1 / 3) ≤ hypercubeGoodEdgeProb d`. -/
theorem three_fourths_mul_rpow_le_hypercubeGoodEdgeProb {d : ℕ} (hd : 1 ≤ d) :
    (3 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3) ≤ hypercubeGoodEdgeProb d :=
  (three_fourths_mul_rpow_le_hypercubeTruncatedGoodEdgeProb hd).trans
    (hypercubeTruncatedGoodEdgeProb_rpow_le_hypercubeGoodEdgeProb hd)

/-- For every `d : ℕ`, `hypercubeGoodEdgeProb d` is strictly positive. -/
theorem hypercubeGoodEdgeProb_pos (d : ℕ) : 0 < hypercubeGoodEdgeProb d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (by positivity : 0 < (3 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3)).trans_le
      (three_fourths_mul_rpow_le_hypercubeGoodEdgeProb hd)

/-- Expected good-edge count lower bound: for every `1 ≤ d`,
`(3 / 8) * d ^ (2 / 3) * 2 ^ d ≤ (d * 2 ^ (d - 1)) * hypercubeGoodEdgeProb d`. -/
theorem three_eighths_mul_rpow_two_thirds_mul_two_pow_le {d : ℕ} (hd : 1 ≤ d) :
    (3 / 8) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d ≤
      (d * 2 ^ (d - 1) : ℝ) * hypercubeGoodEdgeProb d := by
  have hdrpow : (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) = (d : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)
        = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) :=
          (Real.rpow_add (by positivity : (0 : ℝ) < d) _ _).symm
      _ = (d : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
  have htwo : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hmul := mul_le_mul_of_nonneg_left (three_fourths_mul_rpow_le_hypercubeGoodEdgeProb hd)
    (by positivity : (0 : ℝ) ≤ (d * 2 ^ (d - 1) : ℝ))
  have hlhs : (d * 2 ^ (d - 1) : ℝ) * ((3 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      (3 / 8) * (d : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ d := by rw [htwo, ← hdrpow]; ring
  linarith

private lemma inv_exp_one_le_twenty_four_div_sixty_five :
    (Real.exp 1)⁻¹ ≤ 24 / 65 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 65 / 24) (hval ▸ hsum)
  norm_num at hinv; exact hinv

/-- The reciprocal of Euler's number satisfies `(Real.exp 1)⁻¹ < 3 / 8`. -/
theorem inv_exp_one_lt_three_eighths : (Real.exp 1)⁻¹ < 3 / 8 :=
  inv_exp_one_le_twenty_four_div_sixty_five.trans_lt (by norm_num)

/-- For every constant `c < (Real.exp 1)⁻¹`, there exists a strict prefix fraction
`α ∈ (0, 1)` such that `c < (1 / 2) * (α - α ^ 4 / 4)`. -/
theorem exists_mem_Ioo_half_mul_sub_quartic_gt_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, c < (1 / 2) * (α - α ^ 4 / 4) := by
  refine ⟨19 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hbound := inv_exp_one_le_twenty_four_div_sixty_five
  have hnum : (24 : ℝ) / 65 < (1 / 2) * ((19 / 20 : ℝ) - (19 / 20 : ℝ) ^ 4 / 4) := by norm_num
  linarith

/-- Explicit upper bound matching the `Θ(d ^ (-1 / 3))` order of magnitude: for every `1 ≤ d`,
`hypercubeGoodEdgeProb d ≤ 3 * d ^ (-1 / 3)`. -/
theorem hypercubeGoodEdgeProb_le_three_mul_rpow {d : ℕ} (hd : 1 ≤ d) :
    hypercubeGoodEdgeProb d ≤ 3 * (d : ℝ) ^ (-(1 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have hm : 1 ≤ d - 1 := by omega
    let a : ℝ := ((d - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := rpow_neg_one_third_mem_Icc hm
    have ha_cube : a ^ 3 = 1 / ((d - 1 : ℕ) : ℝ) := rpow_neg_one_third_cube hm
    have ha_pos : 0 < a := by positivity
    have hm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by positivity
    have hsplit : hypercubeGoodEdgeProb d =
        (∫ x in (0 : ℝ)..a, (1 - x ^ 3) ^ (d - 1)) + ∫ x in a..1, (1 - x ^ 3) ^ (d - 1) := by
      rw [hypercubeGoodEdgeProb_def, ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_one_sub_cube_pow d).intervalIntegrable 0 a)
        ((continuous_one_sub_cube_pow d).intervalIntegrable a 1)]
    have hhead : (∫ x in (0 : ℝ)..a, (1 - x ^ 3) ^ (d - 1)) ≤ a := by
      calc (∫ x in (0 : ℝ)..a, (1 - x ^ 3) ^ (d - 1))
          ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) := intervalIntegral.integral_mono_on ha_mem.1
              ((continuous_one_sub_cube_pow d).intervalIntegrable 0 a) intervalIntegrable_const
              fun x hx ↦ (one_sub_cube_pow_mem_Icc d ⟨hx.1, hx.2.trans ha_mem.2⟩).2
        _ = a := by simp
    have htail_pt : ∀ x ∈ Set.Icc a 1,
        (1 - x ^ 3) ^ (d - 1) ≤ (1 / ((d - 1 : ℕ) : ℝ)) * (x ^ 3)⁻¹ := fun x hx ↦ by
      have hx_pos : 0 < x := ha_pos.trans_le hx.1
      have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx.2
      have h2 : (1 - x ^ 3) ^ (d - 1) ≤ Real.exp (-(((d - 1 : ℕ) : ℝ) * x ^ 3)) := by
        calc (1 - x ^ 3) ^ (d - 1) ≤ (Real.exp (-x ^ 3)) ^ (d - 1) :=
              pow_le_pow_left₀ (sub_nonneg.2 hx3_1) (by linarith [Real.add_one_le_exp (-x ^ 3)]) _
          _ = Real.exp (-(((d - 1 : ℕ) : ℝ) * x ^ 3)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hu_pos : 0 < ((d - 1 : ℕ) : ℝ) * x ^ 3 := by positivity
      have h4 : Real.exp (-(((d - 1 : ℕ) : ℝ) * x ^ 3)) ≤ (1 / ((d - 1 : ℕ) : ℝ)) * (x ^ 3)⁻¹ := by
        calc Real.exp (-(((d - 1 : ℕ) : ℝ) * x ^ 3))
            = (Real.exp (((d - 1 : ℕ) : ℝ) * x ^ 3))⁻¹ := Real.exp_neg _
          _ ≤ (((d - 1 : ℕ) : ℝ) * x ^ 3)⁻¹ :=
              inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp (((d - 1 : ℕ) : ℝ) * x ^ 3)])
          _ = (1 / ((d - 1 : ℕ) : ℝ)) * (x ^ 3)⁻¹ := by rw [mul_inv, one_div]
      exact h2.trans h4
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ (x ^ 3)⁻¹) (Set.uIcc a 1) := by
      rw [Set.uIcc_of_le ha_mem.2]
      exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ pow_ne_zero 3 (ha_pos.trans_le hx.1).ne'
    have hderiv_inv : ∀ x ∈ Set.uIcc a 1,
        HasDerivAt (fun y : ℝ ↦ -(1 / 2) * (y ^ 2)⁻¹) ((x ^ 3)⁻¹) x := fun x hx ↦ by
      rw [Set.uIcc_of_le ha_mem.2] at hx
      have hx_ne : x ≠ 0 := (ha_pos.trans_le hx.1).ne'
      refine (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx_ne)).const_mul
        (-(1 / 2 : ℝ))).congr_deriv ?_
      field_simp; ring
    have hint_inv : ∫ x in a..1, (x ^ 3)⁻¹ = (1 / 2) * (a ^ 2)⁻¹ - 1 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hcont_inv.intervalIntegrable]
      ring
    have htail : (∫ x in a..1, (1 - x ^ 3) ^ (d - 1)) ≤ a / 2 := by
      calc (∫ x in a..1, (1 - x ^ 3) ^ (d - 1))
          ≤ ∫ x in a..1, (1 / ((d - 1 : ℕ) : ℝ)) * (x ^ 3)⁻¹ :=
            intervalIntegral.integral_mono_on ha_mem.2
              ((continuous_one_sub_cube_pow d).intervalIntegrable a 1)
              (hcont_inv.intervalIntegrable.const_mul _) htail_pt
        _ = (1 / ((d - 1 : ℕ) : ℝ)) * ((1 / 2) * (a ^ 2)⁻¹ - 1 / 2) := by
            rw [intervalIntegral.integral_const_mul, hint_inv]
        _ ≤ (1 / ((d - 1 : ℕ) : ℝ)) * ((1 / 2) * (a ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a / 2 := by rw [← ha_cube]; field_simp [ha_pos.ne']
    have ha_le_two : a ≤ 2 * (d : ℝ) ^ (-(1 : ℝ) / 3) := by
      let b : ℝ := 2 * (d : ℝ) ^ (-(1 : ℝ) / 3)
      have hb_cube : b ^ 3 = 8 / (d : ℝ) := by
        calc b ^ 3 = 8 * ((d : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 := by dsimp [b]; ring
          _ = 8 / (d : ℝ) := by rw [rpow_neg_one_third_cube hd]; ring
      have hd_le : (d : ℝ) ≤ 8 * ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d ≤ 8 * (d - 1))
      have hcube_le : a ^ 3 ≤ b ^ 3 := by
        rw [ha_cube, hb_cube, div_le_div_iff₀ hm_pos (by positivity)]; linarith
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcube_le
    linarith

/-- Existence of an explicit positive constant `C` such that
`hypercubeGoodEdgeProb d ≤ C * d ^ (-1 / 3)` for all `2 ≤ d`. -/
theorem exists_pos_hypercubeGoodEdgeProb_le_mul_rpow :
    ∃ C > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → hypercubeGoodEdgeProb d ≤ C * (d : ℝ) ^ (-(1 : ℝ) / 3) :=
  ⟨3, by norm_num, fun _ hd ↦ hypercubeGoodEdgeProb_le_three_mul_rpow (by omega)⟩

/-! ### Incident-pair good probability integral and covariance asymptotics -/

/-- Joint conditional probability integrand
`(1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y) ^ (d - 2) * (1 - max x y ^ 2)` for a pair of
incident edges in `Q_d` both being good given their arrival times `x` and `y`. -/
def hypercubeIncidentPairIntegrand (d : ℕ) (x y : ℝ) : ℝ :=
  (1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y) ^ (d - 2) * (1 - max x y ^ 2)

/-- Explicit formula for `hypercubeIncidentPairIntegrand`. -/
theorem hypercubeIncidentPairIntegrand_def (d : ℕ) (x y : ℝ) :
    hypercubeIncidentPairIntegrand d x y =
      (1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y) ^ (d - 2) * (1 - max x y ^ 2) := rfl

/-- The joint integrand `hypercubeIncidentPairIntegrand d x y` is symmetric in `x` and `y`. -/
theorem hypercubeIncidentPairIntegrand_symm (d : ℕ) (x y : ℝ) :
    hypercubeIncidentPairIntegrand d x y = hypercubeIncidentPairIntegrand d y x := by
  simp only [hypercubeIncidentPairIntegrand, min_comm x y, max_comm x y]; ring

/-- The joint probability `r_d` that two fixed incident edges of `Q_d` are both good under a
uniform random edge ordering, expressed as an iterated integral against
`TauCeti.Probability.uniformMeasure 0 1`. -/
noncomputable def hypercubeIncidentPairGoodProb (d : ℕ) : ℝ :=
  ∫ x, ∫ y, hypercubeIncidentPairIntegrand d x y
    ∂(TauCeti.Probability.uniformMeasure 0 1) ∂(TauCeti.Probability.uniformMeasure 0 1)

/-- Explicit iterated uniform-integral formula for `hypercubeIncidentPairGoodProb`. -/
theorem hypercubeIncidentPairGoodProb_def (d : ℕ) :
    hypercubeIncidentPairGoodProb d =
      ∫ x, ∫ y, hypercubeIncidentPairIntegrand d x y
        ∂(TauCeti.Probability.uniformMeasure 0 1) ∂(TauCeti.Probability.uniformMeasure 0 1) := rfl

/-- Iterated interval-integral representation of `hypercubeIncidentPairGoodProb`. -/
theorem hypercubeIncidentPairGoodProb_eq_intervalIntegral (d : ℕ) :
    hypercubeIncidentPairGoodProb d =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, hypercubeIncidentPairIntegrand d x y := by
  rw [hypercubeIncidentPairGoodProb_def]
  simp_rw [integral_uniformMeasure_zero_one_eq_intervalIntegral]

private lemma continuous_uncurry_hypercubeIncidentPairIntegrand (d : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ hypercubeIncidentPairIntegrand d p.1 p.2 := by
  unfold hypercubeIncidentPairIntegrand; fun_prop

/-- The uncurried integrand `p ↦ hypercubeIncidentPairIntegrand d p.1 p.2` is integrable against
the product of two standard uniform laws on `[0, 1]`. -/
theorem integrable_uncurry_hypercubeIncidentPairIntegrand_prod (d : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ hypercubeIncidentPairIntegrand d p.1 p.2)
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)) := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  rw [hμ, Measure.prod_restrict]
  exact ((continuous_uncurry_hypercubeIncidentPairIntegrand d).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Fubini bridge identifying the integral of `hypercubeIncidentPairIntegrand` over the product of
two standard uniform measures with `hypercubeIncidentPairGoodProb d`. -/
theorem integral_prod_hypercubeIncidentPairIntegrand (d : ℕ) :
    ∫ p : ℝ × ℝ, hypercubeIncidentPairIntegrand d p.1 p.2
        ∂((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)) =
      hypercubeIncidentPairGoodProb d := by
  rw [integral_prod _ (integrable_uncurry_hypercubeIncidentPairIntegrand_prod d),
    hypercubeIncidentPairGoodProb_def]

/-- Under two independent standard uniform variables on `[0, 1]`, the probability that their
maximum exceeds `max x y` for `x, y ∈ [0, 1]` equals `1 - max x y ^ 2`. -/
theorem prod_uniformMeasure_zero_one_real_max_lt_max {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | max x y < max p.1 p.2} = 1 - max x y ^ 2 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let z : ℝ := max x y
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩
  let box : Set (ℝ × ℝ) := Set.Iic z ×ˢ Set.Iic z
  have hset : {p : ℝ × ℝ | z < max p.1 p.2} = boxᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, box, Set.mem_prod, Set.mem_Iic]
    rw [← not_le, max_le_iff]
  have hbox : (μ.prod μ).real box = z ^ 2 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      uniformMeasure_zero_one_real_Iic hz, sq]
  rw [hset, probReal_compl_eq_one_sub (measurableSet_Iic.prod measurableSet_Iic), hbox]

private lemma mem_univ_pi_fin_five {α : Type*} (s : Fin 5 → Set α) (u : Fin 5 → α) :
    u ∈ Set.univ.pi s ↔ u 0 ∈ s 0 ∧ u 1 ∈ s 1 ∧ u 2 ∈ s 2 ∧ u 3 ∈ s 3 ∧ u 4 ∈ s 4 := by
  simp only [Set.mem_univ_pi, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  rfl

private lemma measurableSet_univ_pi_fin_five (s : Fin 5 → Set ℝ)
    (h0 : MeasurableSet (s 0)) (h1 : MeasurableSet (s 1)) (h2 : MeasurableSet (s 2))
    (h3 : MeasurableSet (s 3)) (h4 : MeasurableSet (s 4)) :
    MeasurableSet (Set.univ.pi s) :=
  MeasurableSet.univ_pi (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_succ.2
    ⟨h1, Fin.forall_fin_succ.2 ⟨h2, Fin.forall_fin_succ.2
      ⟨h3, Fin.forall_fin_succ.2 ⟨h4, IsEmpty.forall_iff.2 trivial⟩⟩⟩⟩⟩)

private lemma pi_fin_five_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Fin 5 → Set ℝ) :
    (Measure.pi fun _ : Fin 5 ↦ μ).real (Set.univ.pi s) =
      μ.real (s 0) * μ.real (s 1) * μ.real (s 2) * μ.real (s 3) * μ.real (s 4) := by
  rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_five]
  simp only [ENNReal.toReal_mul, ← measureReal_def]

/-- Under five independent standard uniform variables `(u 0, u 1, u 2, u 3, u 4)` on `[0, 1]`
sharing coordinate `u 0`, the joint probability that `x < max (u 0) (max (u 1) (u 2))` and
`y < max (u 0) (max (u 3) (u 4))` for `x, y ∈ [0, 1]` equals
`1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y`. -/
theorem pi_uniformMeasure_zero_one_real_incident_pair_fin_five {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin 5 ↦ TauCeti.Probability.uniformMeasure 0 1)).real
      {u : Fin 5 → ℝ | x < max (u 0) (max (u 1) (u 2)) ∧
        y < max (u 0) (max (u 3) (u 4))} =
      1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let P := Measure.pi fun _ : Fin 5 ↦ μ
  let sA : Fin 5 → Set ℝ := ![Set.Iic x, Set.Iic x, Set.Iic x, Set.univ, Set.univ]
  let sB : Fin 5 → Set ℝ := ![Set.Iic y, Set.univ, Set.univ, Set.Iic y, Set.Iic y]
  let sAB : Fin 5 → Set ℝ := ![Set.Iic (min x y), Set.Iic x, Set.Iic x, Set.Iic y, Set.Iic y]
  have hmeasA : MeasurableSet (Set.univ.pi sA) := measurableSet_univ_pi_fin_five sA
    measurableSet_Iic measurableSet_Iic measurableSet_Iic MeasurableSet.univ MeasurableSet.univ
  have hmeasB : MeasurableSet (Set.univ.pi sB) := measurableSet_univ_pi_fin_five sB
    measurableSet_Iic MeasurableSet.univ MeasurableSet.univ measurableSet_Iic measurableSet_Iic
  have hsA : ∀ u : Fin 5 → ℝ, u ∈ Set.univ.pi sA ↔ u 0 ≤ x ∧ u 1 ≤ x ∧ u 2 ≤ x := fun u ↦ by
    rw [mem_univ_pi_fin_five]
    change u 0 ∈ Set.Iic x ∧ u 1 ∈ Set.Iic x ∧ u 2 ∈ Set.Iic x ∧
      u 3 ∈ Set.univ ∧ u 4 ∈ Set.univ ↔ _
    simp only [Set.mem_Iic, Set.mem_univ, and_true]
  have hsB : ∀ u : Fin 5 → ℝ, u ∈ Set.univ.pi sB ↔ u 0 ≤ y ∧ u 3 ≤ y ∧ u 4 ≤ y := fun u ↦ by
    rw [mem_univ_pi_fin_five]
    change u 0 ∈ Set.Iic y ∧ u 1 ∈ Set.univ ∧ u 2 ∈ Set.univ ∧
      u 3 ∈ Set.Iic y ∧ u 4 ∈ Set.Iic y ↔ _
    simp only [Set.mem_Iic, Set.mem_univ, true_and]
  have hsAB : ∀ u : Fin 5 → ℝ, u ∈ Set.univ.pi sAB ↔
      u 0 ≤ min x y ∧ u 1 ≤ x ∧ u 2 ≤ x ∧ u 3 ≤ y ∧ u 4 ≤ y := fun u ↦ by
    rw [mem_univ_pi_fin_five]
    change u 0 ∈ Set.Iic (min x y) ∧ u 1 ∈ Set.Iic x ∧ u 2 ∈ Set.Iic x ∧
      u 3 ∈ Set.Iic y ∧ u 4 ∈ Set.Iic y ↔ _
    simp only [Set.mem_Iic]
  have htarget : {u : Fin 5 → ℝ | x < max (u 0) (max (u 1) (u 2)) ∧
      y < max (u 0) (max (u 3) (u 4))} = (Set.univ.pi sA ∪ Set.univ.pi sB)ᶜ := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, hsA, hsB, not_or,
      ← not_le (a := max _ _), ← not_le (a := max _ _),
      max_le_iff, max_le_iff, max_le_iff, max_le_iff]
  have hinter : Set.univ.pi sA ∩ Set.univ.pi sB = Set.univ.pi sAB := by
    ext u
    rw [Set.mem_inter_iff, hsA, hsB, hsAB, le_min_iff]
    exact ⟨fun ⟨⟨h0x, h1x, h2x⟩, ⟨h0y, h3y, h4y⟩⟩ ↦ ⟨⟨h0x, h0y⟩, h1x, h2x, h3y, h4y⟩,
      fun ⟨⟨h0x, h0y⟩, h1x, h2x, h3y, h4y⟩ ↦ ⟨⟨h0x, h1x, h2x⟩, ⟨h0y, h3y, h4y⟩⟩⟩
  have hmin : min x y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hx.1 hy.1, min_le_of_left_le hx.2⟩
  have hPA : P.real (Set.univ.pi sA) = x ^ 3 := by
    rw [pi_fin_five_real]
    change μ.real (Set.Iic x) * μ.real (Set.Iic x) * μ.real (Set.Iic x) *
      μ.real Set.univ * μ.real Set.univ = x ^ 3
    rw [uniformMeasure_zero_one_real_Iic hx, probReal_univ]; ring
  have hPB : P.real (Set.univ.pi sB) = y ^ 3 := by
    rw [pi_fin_five_real]
    change μ.real (Set.Iic y) * μ.real Set.univ * μ.real Set.univ *
      μ.real (Set.Iic y) * μ.real (Set.Iic y) = y ^ 3
    rw [uniformMeasure_zero_one_real_Iic hy, probReal_univ]; ring
  have hPAB : P.real (Set.univ.pi sAB) = x ^ 2 * y ^ 2 * min x y := by
    rw [pi_fin_five_real]
    change μ.real (Set.Iic (min x y)) * μ.real (Set.Iic x) * μ.real (Set.Iic x) *
      μ.real (Set.Iic y) * μ.real (Set.Iic y) = x ^ 2 * y ^ 2 * min x y
    rw [uniformMeasure_zero_one_real_Iic hmin, uniformMeasure_zero_one_real_Iic hx,
      uniformMeasure_zero_one_real_Iic hy]; ring
  have hie := measureReal_union_add_inter (μ := P) hmeasB (s := Set.univ.pi sA)
  rw [hinter, hPA, hPB, hPAB] at hie
  rw [htarget, probReal_compl_eq_one_sub (hmeasA.union hmeasB)]
  linarith

private lemma shared_cube_base_bounds {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x ^ 3) * (1 - y ^ 3) ≤ 1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y ∧
      1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y ≤ 1 - x ^ 3 := by
  have hxy_min : x * y ≤ min x y :=
    le_min (mul_le_of_le_one_right hx.1 hy.2) (mul_le_of_le_one_left hy.1 hx.2)
  have hlow : (1 - x ^ 3) * (1 - y ^ 3) ≤ 1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y := by
    have hnn : 0 ≤ x ^ 2 * y ^ 2 * (min x y - x * y) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hxy_min)
    linarith [show (1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y) - (1 - x ^ 3) * (1 - y ^ 3) =
      x ^ 2 * y ^ 2 * (min x y - x * y) by ring]
  have hhigh : 1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y ≤ 1 - x ^ 3 := by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have hmin0 : 0 ≤ min x y := le_min hx.1 hy.1
    have hprod : x ^ 2 * y ^ 2 * min x y ≤ y ^ 3 := by
      calc x ^ 2 * y ^ 2 * min x y
          ≤ (1 * y ^ 2) * y := mul_le_mul
            (mul_le_mul_of_nonneg_right hx2 (sq_nonneg y)) (min_le_right x y) hmin0 (by positivity)
        _ = y ^ 3 := by ring
    linarith
  exact ⟨hlow, hhigh⟩

/-- For `x, y ∈ [0, 1]`, the joint integrand `hypercubeIncidentPairIntegrand d x y` is
nonnegative. -/
theorem hypercubeIncidentPairIntegrand_nonneg (d : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ hypercubeIncidentPairIntegrand d x y := by
  rw [hypercubeIncidentPairIntegrand_def]
  have hA0 : 0 ≤ (1 - x ^ 3) * (1 - y ^ 3) :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ hx.1 hx.2)) (sub_nonneg.2 (pow_le_one₀ hy.1 hy.2))
  have hmax : max x y ^ 2 ≤ 1 := pow_le_one₀ (le_max_of_le_left hx.1) (max_le hx.2 hy.2)
  exact mul_nonneg (pow_nonneg (hA0.trans (shared_cube_base_bounds hx hy).1) _) (by linarith)

/-- For `2 ≤ d` and `x, y ∈ [0, 1]`,
`hypercubeIncidentPairIntegrand d x y ≤ (1 - x ^ 3) ^ (d - 1)`. -/
theorem hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_left {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    hypercubeIncidentPairIntegrand d x y ≤ (1 - x ^ 3) ^ (d - 1) := by
  rw [hypercubeIncidentPairIntegrand_def]
  have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hA0 : 0 ≤ (1 - x ^ 3) * (1 - y ^ 3) :=
    mul_nonneg (sub_nonneg.2 hx3_1) (sub_nonneg.2 (pow_le_one₀ hy.1 hy.2))
  have ⟨hlow, hhigh⟩ := shared_cube_base_bounds hx hy
  have hx3_sq : x ^ 3 ≤ x ^ 2 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  have hsq_max : x ^ 2 ≤ max x y ^ 2 := pow_le_pow_left₀ hx.1 (le_max_left x y) 2
  have hmax1 : max x y ^ 2 ≤ 1 := pow_le_one₀ (le_max_of_le_left hx.1) (max_le hx.2 hy.2)
  have hfac : 1 - max x y ^ 2 ≤ 1 - x ^ 3 := by linarith
  have hpow0 : 0 ≤ (1 - x ^ 3) ^ (d - 2) := pow_nonneg (sub_nonneg.2 hx3_1) (d - 2)
  have hmul : (1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y) ^ (d - 2) * (1 - max x y ^ 2) ≤
      (1 - x ^ 3) ^ (d - 2) * (1 - x ^ 3) :=
    mul_le_mul (pow_le_pow_left₀ (hA0.trans hlow) hhigh (d - 2)) hfac (by linarith) hpow0
  rwa [← pow_succ, show (d - 2) + 1 = d - 1 by omega] at hmul

/-- For `2 ≤ d` and `x, y ∈ [0, 1]`,
`hypercubeIncidentPairIntegrand d x y ≤ (1 - y ^ 3) ^ (d - 1)`. -/
theorem hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_right {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    hypercubeIncidentPairIntegrand d x y ≤ (1 - y ^ 3) ^ (d - 1) := by
  rw [hypercubeIncidentPairIntegrand_symm]
  exact hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_left hd hy hx

/-- Pointwise lower bound on the covariance integrand: for `2 ≤ d` and `x, y ∈ [0, 1]`,
`-max x y ^ 2` bounds `hypercubeIncidentPairIntegrand d x y` minus
`(1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)` from below. -/
theorem neg_max_sq_le_hypercubeIncidentPairIntegrand_sub {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    -max x y ^ 2 ≤
      hypercubeIncidentPairIntegrand d x y - (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) := by
  rw [hypercubeIncidentPairIntegrand_def]
  let A : ℝ := (1 - x ^ 3) * (1 - y ^ 3)
  let B : ℝ := 1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y
  have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hy3_1 : y ^ 3 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have hA0 : 0 ≤ A := mul_nonneg (sub_nonneg.2 hx3_1) (sub_nonneg.2 hy3_1)
  have hA1 : A ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.2 hx3_1)
    (sub_le_self 1 (pow_nonneg hy.1 3))).trans (sub_le_self 1 (pow_nonneg hx.1 3))
  have hmax1 : max x y ^ 2 ≤ 1 := pow_le_one₀ (le_max_of_le_left hx.1) (max_le hx.2 hy.2)
  have hprod : (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) = A ^ (d - 2) * A := by
    rw [← mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]
  rw [hprod]
  change -max x y ^ 2 ≤ B ^ (d - 2) * (1 - max x y ^ 2) - A ^ (d - 2) * A
  have h1 : A ^ (d - 2) * (1 - max x y ^ 2) ≤ B ^ (d - 2) * (1 - max x y ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 (shared_cube_base_bounds hx hy).1 (d - 2))
      (by linarith)
  have hApow0 : 0 ≤ A ^ (d - 2) := pow_nonneg hA0 _
  have hApow1 : A ^ (d - 2) ≤ 1 := pow_le_one₀ hA0 hA1
  have h2 : -max x y ^ 2 ≤ -A ^ (d - 2) * max x y ^ 2 := by nlinarith [sq_nonneg (max x y)]
  have h3 : 0 ≤ A ^ (d - 2) * (1 - A) := mul_nonneg hApow0 (by linarith)
  linarith

private lemma pow_sub_pow_le_mul_sub_of_mem_Icc {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hB : B ≤ 1) (n : ℕ) :
    B ^ n - A ^ n ≤ (n : ℝ) * (B - A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hBn_ge : A ^ n ≤ B ^ n := pow_le_pow_left₀ hA hAB n
    have hAn1 : A ^ n ≤ 1 := pow_le_one₀ hA (hAB.trans hB)
    calc B ^ (n + 1) - A ^ (n + 1)
        = B * (B ^ n - A ^ n) + A ^ n * (B - A) := by ring
      _ ≤ 1 * ((n : ℝ) * (B - A)) + 1 * (B - A) :=
          add_le_add (mul_le_mul hB ih (by linarith) zero_le_one)
            (mul_le_mul_of_nonneg_right hAn1 (by linarith))
      _ = ((n + 1 : ℕ) : ℝ) * (B - A) := by push_cast; ring

private lemma rpow_neg_one_fourth_pow_four {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = 1 / (d : ℝ) := by
  calc ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = (d : ℝ) ^ (-(1 : ℝ) / 4 * (4 : ℕ)) :=
        rpow_pow_nat (by positivity) _ 4
    _ = (d : ℝ) ^ (-1 : ℝ) := by norm_num
    _ = 1 / (d : ℝ) := by rw [Real.rpow_neg_one, one_div]

private lemma rpow_neg_one_fourth_cube {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ 3 = (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  rw [rpow_pow_nat (by positivity) _ 3]; norm_num

private lemma hypercubeIncidentPairIntegrand_sub_le_ordered {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyδ : y ≤ (d : ℝ) ^ (-(1 : ℝ) / 4)) :
    hypercubeIncidentPairIntegrand d x y - (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) ≤
      3 * (d : ℝ) ^ (-(1 : ℝ) / 4) := by
  let δ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 4)
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using rpow_neg_inv_nat_mem_Icc (by omega : 1 ≤ d) (k := 4) (by decide)
  have hx1 : x ≤ 1 := (hxy.trans hyδ).trans hδ_mem.2
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hy1 : y ≤ 1 := hyδ.trans hδ_mem.2
  let A : ℝ := (1 - x ^ 3) * (1 - y ^ 3)
  let B : ℝ := 1 - x ^ 3 - y ^ 3 + x ^ 2 * y ^ 2 * min x y
  have hA0 : 0 ≤ A :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ hx0 hx1)) (sub_nonneg.2 (pow_le_one₀ hy0 hy1))
  have ⟨hAB, hB_le⟩ := shared_cube_base_bounds ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
  have hB1 : B ≤ 1 := hB_le.trans (sub_le_self 1 (pow_nonneg hx0 3))
  have hBA : B - A ≤ δ ^ 5 := by
    have hdiff : B - A = x ^ 3 * y ^ 2 * (1 - y) := by dsimp [A, B]; rw [min_eq_left hxy]; ring
    have hx3 : x ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hx0 (hxy.trans hyδ) 3
    have hy2 : y ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hy0 hyδ 2
    calc B - A = x ^ 3 * y ^ 2 * (1 - y) := hdiff
      _ ≤ x ^ 3 * y ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = x ^ 3 * y ^ 2 := mul_one _
      _ ≤ δ ^ 3 * δ ^ 2 := mul_le_mul hx3 hy2 (sq_nonneg y) (pow_nonneg hδ_mem.1 3)
      _ = δ ^ 5 := by ring
  have hpow_diff : B ^ (d - 2) - A ^ (d - 2) ≤ δ := by
    have hd_sub : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 2
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hdδ4 : (d : ℝ) * δ ^ 4 = 1 := by
      rw [rpow_neg_one_fourth_pow_four (by omega)]; field_simp
    calc B ^ (d - 2) - A ^ (d - 2)
        ≤ ((d - 2 : ℕ) : ℝ) * (B - A) := pow_sub_pow_le_mul_sub_of_mem_Icc hA0 hAB hB1 (d - 2)
      _ ≤ (d : ℝ) * δ ^ 5 := mul_le_mul hd_sub hBA (sub_nonneg.2 hAB) (by positivity)
      _ = ((d : ℝ) * δ ^ 4) * δ := by ring
      _ = δ := by rw [hdδ4, one_mul]
  have hprod : (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) = A ^ (d - 2) * A := by
    rw [← mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]
  rw [hypercubeIncidentPairIntegrand_def, max_eq_right hxy, hprod]
  change B ^ (d - 2) * (1 - y ^ 2) - A ^ (d - 2) * A ≤ 3 * δ
  have hterm1 : (B ^ (d - 2) - A ^ (d - 2)) * (1 - y ^ 2) ≤ δ := by
    have hy2_0 : 0 ≤ 1 - y ^ 2 := sub_nonneg.2 (pow_le_one₀ hy0 hy1)
    exact (mul_le_mul hpow_diff (sub_le_self 1 (sq_nonneg y)) hy2_0 hδ_mem.1).trans_eq (mul_one δ)
  have hterm2 : A ^ (d - 2) * (1 - y ^ 2 - A) ≤ δ ^ 3 := by
    have hrem : 1 - y ^ 2 - A ≤ x ^ 3 := by
      have hnn : 0 ≤ y ^ 2 * (1 - y) + x ^ 3 * y ^ 3 :=
        add_nonneg (mul_nonneg (sq_nonneg y) (by linarith)) (by positivity)
      linarith [show x ^ 3 - (1 - y ^ 2 - A) = y ^ 2 * (1 - y) + x ^ 3 * y ^ 3 by dsimp [A]; ring]
    exact (mul_le_mul_of_nonneg_left hrem (pow_nonneg hA0 _)).trans
      ((mul_le_mul (pow_le_one₀ hA0 (hAB.trans hB1))
        (pow_le_pow_left₀ hx0 (hxy.trans hyδ) 3) (pow_nonneg hx0 3) zero_le_one).trans_eq
          (one_mul _))
  have hδ3_le : δ ^ 3 ≤ δ := by
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_mem.1 hδ_mem.2) hδ_mem.1
      _ = δ := mul_one δ
  linarith [hδ_mem.1, show B ^ (d - 2) * (1 - y ^ 2) - A ^ (d - 2) * A =
    (B ^ (d - 2) - A ^ (d - 2)) * (1 - y ^ 2) + A ^ (d - 2) * (1 - y ^ 2 - A) by ring]

/-- Pointwise covariance upper bound on `[0, d ^ (-1 / 4)] ^ 2`: for `2 ≤ d` and
`x, y ∈ [0, d ^ (-1 / 4)]`, the covariance integrand is at most `3 * d ^ (-1 / 4)`. -/
theorem hypercubeIncidentPairIntegrand_sub_le_three_mul_rpow {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((d : ℝ) ^ (-(1 : ℝ) / 4)))
    (hy : y ∈ Set.Icc (0 : ℝ) ((d : ℝ) ^ (-(1 : ℝ) / 4))) :
    hypercubeIncidentPairIntegrand d x y - (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) ≤
      3 * (d : ℝ) ^ (-(1 : ℝ) / 4) := by
  rcases le_total x y with hxy | hyx
  · exact hypercubeIncidentPairIntegrand_sub_le_ordered hd hx.1 hxy hy.2
  · rw [hypercubeIncidentPairIntegrand_symm, mul_comm ((1 - x ^ 3) ^ (d - 1))]
    exact hypercubeIncidentPairIntegrand_sub_le_ordered hd hy.1 hyx hx.2

private lemma continuous_covIntegrand (d : ℕ) :
    Continuous fun p : ℝ × ℝ ↦
      hypercubeIncidentPairIntegrand d p.1 p.2 -
        (1 - p.1 ^ 3) ^ (d - 1) * (1 - p.2 ^ 3) ^ (d - 1) :=
  (continuous_uncurry_hypercubeIncidentPairIntegrand d).sub (by fun_prop)

private lemma continuous_covIntegrand_right (d : ℕ) (x : ℝ) :
    Continuous fun y : ℝ ↦
      hypercubeIncidentPairIntegrand d x y - (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) := by
  unfold hypercubeIncidentPairIntegrand; fun_prop

private lemma continuous_inner_covIntegral (d : ℕ) (a b : ℝ) :
    Continuous fun x : ℝ ↦
      ∫ y in a..b,
        (hypercubeIncidentPairIntegrand d x y -
          (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_covIntegrand d) a b

/-- Integrating the covariance difference over `[0, d ^ (-1 / 4)] ^ 2` contributes at most
`3 * d ^ (-3 / 4)` for all `2 ≤ d`. -/
theorem integral_hypercubeIncidentPairIntegrand_sub_on_small_box_le {d : ℕ} (hd : 2 ≤ d) :
    (∫ x in (0 : ℝ)..(d : ℝ) ^ (-(1 : ℝ) / 4),
      ∫ y in (0 : ℝ)..(d : ℝ) ^ (-(1 : ℝ) / 4),
        (hypercubeIncidentPairIntegrand d x y -
          (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))) ≤
      3 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  let δ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 4)
  have hδ0 : 0 ≤ δ := by positivity
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      (∫ y in (0 : ℝ)..δ,
        (hypercubeIncidentPairIntegrand d x y -
          (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))) ≤ δ * (3 * δ) := fun x hx ↦ by
    calc (∫ y in (0 : ℝ)..δ,
          (hypercubeIncidentPairIntegrand d x y -
            (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)))
        ≤ ∫ _ in (0 : ℝ)..δ, (3 * δ) :=
          intervalIntegral.integral_mono_on hδ0
            ((continuous_covIntegrand_right d x).intervalIntegrable 0 δ)
            intervalIntegrable_const fun _ hy ↦
              hypercubeIncidentPairIntegrand_sub_le_three_mul_rpow hd hx hy
      _ = δ * (3 * δ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (∫ x in (0 : ℝ)..δ,
        ∫ y in (0 : ℝ)..δ,
          (hypercubeIncidentPairIntegrand d x y -
            (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)))
      ≤ ∫ _ in (0 : ℝ)..δ, (δ * (3 * δ)) :=
        intervalIntegral.integral_mono_on hδ0
          ((continuous_inner_covIntegral d 0 δ).intervalIntegrable 0 δ)
          intervalIntegrable_const hinner
    _ = 3 * δ ^ 3 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = 3 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by rw [rpow_neg_one_fourth_cube (by omega)]

private lemma one_sub_delta_cube_pow_le {d : ℕ} (hd : 2 ≤ d) :
    (1 - ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ 3) ^ (d - 1) ≤ 48 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  let δ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 4)
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using rpow_neg_inv_nat_mem_Icc (by omega : 1 ≤ d) (k := 4) (by decide)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_mem.1 hδ_mem.2
  have h1 : (1 - δ ^ 3) ^ (d - 1) ≤ Real.exp (-(((d - 1 : ℕ) : ℝ) * δ ^ 3)) := by
    calc (1 - δ ^ 3) ^ (d - 1) ≤ (Real.exp (-δ ^ 3)) ^ (d - 1) :=
          pow_le_pow_left₀ (sub_nonneg.2 hδ3_le) (by linarith [Real.add_one_le_exp (-δ ^ 3)]) _
      _ = Real.exp (-(((d - 1 : ℕ) : ℝ) * δ ^ 3)) := by rw [← Real.exp_nat_mul]; ring_nf
  let u : ℝ := (1 / 2) * (d : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := by positivity
  have hm_ge : (1 / 2) * (d : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    have hreal : (d : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * (d - 1))
    linarith
  have hd_mul_δ3 : (d : ℝ) * δ ^ 3 = (d : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [rpow_neg_one_fourth_cube (by omega)]
    calc (d : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4)
        = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((1 : ℝ) + (-(3 : ℝ) / 4)) := (Real.rpow_add hd_pos _ _).symm
      _ = (d : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
  have hu_le : u ≤ ((d - 1 : ℕ) : ℝ) * δ ^ 3 := by
    calc u = ((1 / 2) * (d : ℝ)) * δ ^ 3 := by dsimp [u]; rw [← hd_mul_δ3]; ring
      _ ≤ ((d - 1 : ℕ) : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_right hm_ge (pow_nonneg hδ_mem.1 3)
  have hexp_u : (1 / 48) * (d : ℝ) ^ ((3 : ℝ) / 4) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
    have hterms : u ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ]
      have h0 : 0 ≤ ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h3]; linarith
    have hu3 : u ^ 3 / 6 = (1 / 48) * (d : ℝ) ^ ((3 : ℝ) / 4) := by
      have hrpow : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = (d : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [rpow_pow_nat hd_pos.le _ 3]; norm_num
      calc u ^ 3 / 6 = (1 / 48) * ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by dsimp [u]; ring
        _ = (1 / 48) * (d : ℝ) ^ ((3 : ℝ) / 4) := by rw [hrpow]
    exact (hu3 ▸ hterms).trans hsum
  have h2 : Real.exp (-(((d - 1 : ℕ) : ℝ) * δ ^ 3)) ≤ Real.exp (-u) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-u) ≤ 48 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [Real.exp_neg]
    calc (Real.exp u)⁻¹ ≤ ((1 / 48) * (d : ℝ) ^ ((3 : ℝ) / 4))⁻¹ :=
          inv_anti₀ (by positivity) hexp_u
      _ = 48 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [mul_inv, ← Real.rpow_neg hd_pos.le, neg_div]; norm_num
  exact h1.trans (h2.trans h3)

private lemma abs_iterated_integral_le_of_bound {d : ℕ} {a₁ b₁ a₂ b₂ M : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hb₁ : b₁ - a₁ ≤ 1) (hb₂ : b₂ - a₂ ≤ 1) (hM : 0 ≤ M)
    (hpt : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      |hypercubeIncidentPairIntegrand d x y -
        (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)| ≤ M) :
    |∫ x in a₁..b₁, ∫ y in a₂..b₂,
      (hypercubeIncidentPairIntegrand d x y -
        (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))| ≤ M := by
  have hinner : ∀ x ∈ Set.Ioc a₁ b₁,
      ‖∫ y in a₂..b₂,
        (hypercubeIncidentPairIntegrand d x y -
          (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))‖ ≤ M := fun x hx ↦ by
    calc ‖∫ y in a₂..b₂,
          (hypercubeIncidentPairIntegrand d x y -
            (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))‖
        ≤ M * |b₂ - a₂| := intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le h₂] at hy
            simpa [Real.norm_eq_abs] using hpt x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩
      _ = M * (b₂ - a₂) := by rw [abs_of_nonneg (sub_nonneg.2 h₂)]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hb₂ hM
      _ = M := mul_one M
  calc |∫ x in a₁..b₁, ∫ y in a₂..b₂,
        (hypercubeIncidentPairIntegrand d x y -
          (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))|
      = ‖∫ x in a₁..b₁, ∫ y in a₂..b₂,
          (hypercubeIncidentPairIntegrand d x y -
            (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ M * |b₁ - a₁| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [Set.uIoc_of_le h₁] at hx; exact hinner x hx
    _ = M * (b₁ - a₁) := by rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hb₁ hM
    _ = M := mul_one M

/-- Quantitative two-sided covariance bound: for every `2 ≤ d`,
`|hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2| ≤ 99 * d ^ (-3 / 4)`. -/
theorem abs_hypercubeIncidentPairGoodProb_sub_sq_le {d : ℕ} (hd : 2 ≤ d) :
    |hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2| ≤
      99 * (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  let δ : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 4)
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using rpow_neg_inv_nat_mem_Icc (by omega : 1 ≤ d) (k := 4) (by decide)
  let h : ℝ → ℝ → ℝ := fun x y ↦
    hypercubeIncidentPairIntegrand d x y - (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)
  have hsq : hypercubeGoodEdgeProb d ^ 2 =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) := by
    have hinner : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1)) =
          (1 - x ^ 3) ^ (d - 1) * hypercubeGoodEdgeProb d := fun x ↦ by
      rw [intervalIntegral.integral_const_mul, hypercubeGoodEdgeProb_def]
    simp_rw [hinner, intervalIntegral.integral_mul_const, ← hypercubeGoodEdgeProb_def, sq]
  have hdiff_eq : hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2 =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y := by
    rw [hypercubeIncidentPairGoodProb_eq_intervalIntegral, hsq]
    have hcont_g : Continuous fun x : ℝ ↦
        ∫ y in (0 : ℝ)..1, hypercubeIncidentPairIntegrand d x y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_uncurry_hypercubeIncidentPairIntegrand d) 0 1
    have hcont_f : Continuous fun x : ℝ ↦
        ∫ y in (0 : ℝ)..1, (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
    have hcont_gx : ∀ x : ℝ, Continuous fun y : ℝ ↦ hypercubeIncidentPairIntegrand d x y := by
      intro x; unfold hypercubeIncidentPairIntegrand; fun_prop
    rw [← intervalIntegral.integral_sub (hcont_g.intervalIntegrable 0 1)
      (hcont_f.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun x _ ↦ (intervalIntegral.integral_sub
      ((hcont_gx x).intervalIntegrable 0 1)
      (((continuous_one_sub_cube_pow d).const_mul _).intervalIntegrable 0 1)).symm
  have hdecomp : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y) =
      ((∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y) +
        (∫ x in (0 : ℝ)..δ, ∫ y in δ..1, h x y)) +
        ∫ x in δ..1, ∫ y in (0 : ℝ)..1, h x y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_inner_covIntegral d 0 1).intervalIntegrable 0 δ)
      ((continuous_inner_covIntegral d 0 1).intervalIntegrable δ 1)]
    congr 1
    have hin : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, h x y) =
        (∫ y in (0 : ℝ)..δ, h x y) + (∫ y in δ..1, h x y) := fun x ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_covIntegrand_right d x).intervalIntegrable 0 δ)
        ((continuous_covIntegrand_right d x).intervalIntegrable δ 1)).symm
    refine (intervalIntegral.integral_congr fun x _ ↦ hin x).trans ?_
    exact intervalIntegral.integral_add
      ((continuous_inner_covIntegral d 0 δ).intervalIntegrable 0 δ)
      ((continuous_inner_covIntegral d δ 1).intervalIntegrable 0 δ)
  have hbox_low : -(3 * (d : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      ∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y := by
    have hinner_low : ∀ x ∈ Set.Icc (0 : ℝ) δ,
        δ * (-δ ^ 2) ≤ ∫ y in (0 : ℝ)..δ, h x y := fun x hx ↦ by
      have hc : δ * (-δ ^ 2) = ∫ _ in (0 : ℝ)..δ, (-δ ^ 2) := by simp [smul_eq_mul]
      rw [hc]
      refine intervalIntegral.integral_mono_on hδ_mem.1 intervalIntegrable_const
        ((continuous_covIntegrand_right d x).intervalIntegrable 0 δ) fun y hy ↦ ?_
      have hlow_pt := neg_max_sq_le_hypercubeIncidentPairIntegrand_sub hd
        ⟨hx.1, hx.2.trans hδ_mem.2⟩ ⟨hy.1, hy.2.trans hδ_mem.2⟩
      have hmax_sq : max x y ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (le_max_of_le_left hx.1) (max_le hx.2 hy.2) 2
      dsimp [h]; linarith
    have hlow_δ4 : -δ ^ 4 ≤ ∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y := by
      have hc : -δ ^ 4 = ∫ _ in (0 : ℝ)..δ, (δ * (-δ ^ 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      exact intervalIntegral.integral_mono_on hδ_mem.1 intervalIntegrable_const
        ((continuous_inner_covIntegral d 0 δ).intervalIntegrable 0 δ) hinner_low
    have hδ4_le : δ ^ 4 ≤ (d : ℝ) ^ (-(3 : ℝ) / 4) := by
      rw [← rpow_neg_one_fourth_cube (by omega)]
      calc δ ^ 4 = δ ^ 3 * δ := by ring
        _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ_mem.2 (pow_nonneg hδ_mem.1 3)
        _ = δ ^ 3 := mul_one _
    linarith [show (0 : ℝ) ≤ (d : ℝ) ^ (-(3 : ℝ) / 4) by positivity]
  have hbox_abs : |∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y| ≤
      3 * (d : ℝ) ^ (-(3 : ℝ) / 4) :=
    abs_le.2 ⟨hbox_low, integral_hypercubeIncidentPairIntegrand_sub_on_small_box_le hd⟩
  have htail_right : ∀ x ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Set.Icc δ 1,
      |h x y| ≤ 48 * (d : ℝ) ^ (-(3 : ℝ) / 4) := fun x hx y hy ↦ by
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ_mem.2⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_mem.1.trans hy.1, hy.2⟩
    have hg0 := hypercubeIncidentPairIntegrand_nonneg d hxI hyI
    have hgy := hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_right hd hxI hyI
    have hf0 : 0 ≤ (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) :=
      mul_nonneg (one_sub_cube_pow_mem_Icc d hxI).1 (one_sub_cube_pow_mem_Icc d hyI).1
    have hfy := mul_le_of_le_one_left (one_sub_cube_pow_mem_Icc d hyI).1
      (one_sub_cube_pow_mem_Icc d hxI).2
    have hy_δ : (1 - y ^ 3) ^ (d - 1) ≤ (1 - δ ^ 3) ^ (d - 1) :=
      pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hyI.1 hyI.2))
        (by linarith [pow_le_pow_left₀ hδ_mem.1 hy.1 3]) (d - 1)
    exact (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans
      (hy_δ.trans (one_sub_delta_cube_pow_le hd))
  have htail_left : ∀ x ∈ Set.Icc δ 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x y| ≤ 48 * (d : ℝ) ^ (-(3 : ℝ) / 4) := fun x hx y hyI ↦ by
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_mem.1.trans hx.1, hx.2⟩
    have hg0 := hypercubeIncidentPairIntegrand_nonneg d hxI hyI
    have hgx := hypercubeIncidentPairIntegrand_le_one_sub_cube_pow_left hd hxI hyI
    have hf0 : 0 ≤ (1 - x ^ 3) ^ (d - 1) * (1 - y ^ 3) ^ (d - 1) :=
      mul_nonneg (one_sub_cube_pow_mem_Icc d hxI).1 (one_sub_cube_pow_mem_Icc d hyI).1
    have hfx := mul_le_of_le_one_right (one_sub_cube_pow_mem_Icc d hxI).1
      (one_sub_cube_pow_mem_Icc d hyI).2
    have hx_δ : (1 - x ^ 3) ^ (d - 1) ≤ (1 - δ ^ 3) ^ (d - 1) :=
      pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hxI.1 hxI.2))
        (by linarith [pow_le_pow_left₀ hδ_mem.1 hx.1 3]) (d - 1)
    exact (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans
      (hx_δ.trans (one_sub_delta_cube_pow_le hd))
  have hrect2 := abs_iterated_integral_le_of_bound hδ_mem.1 hδ_mem.2
    (by linarith [hδ_mem.2]) (by linarith [hδ_mem.1]) (by positivity) htail_right
  have hrect3 := abs_iterated_integral_le_of_bound hδ_mem.2 zero_le_one
    (by linarith [hδ_mem.1]) (by norm_num) (by positivity) htail_left
  rw [hdiff_eq, hdecomp]
  have habs1 := abs_add_le
    ((∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y) +
      ∫ x in (0 : ℝ)..δ, ∫ y in δ..1, h x y)
    (∫ x in δ..1, ∫ y in (0 : ℝ)..1, h x y)
  have habs2 := abs_add_le
    (∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, h x y)
    (∫ x in (0 : ℝ)..δ, ∫ y in δ..1, h x y)
  linarith

/-- Two-sided asymptotic covariance estimate `r_d - p_d ^ 2 = o(d ^ (-2 / 3))`:
`d ^ (2 / 3) * (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) → 0` as `d → ∞`. -/
theorem tendsto_rpow_two_thirds_mul_hypercubeIncidentPairGoodProb_sub_sq :
    Tendsto
      (fun d : ℕ ↦
        (d : ℝ) ^ ((2 : ℝ) / 3) *
          (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ ↦ 99 * (d : ℝ) ^ (-(1 : ℝ) / 12)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 12)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
    simpa using hrpow.const_mul 99
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (d : ℝ) ^ ((2 : ℝ) / 3) * |hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2|
      ≤ (d : ℝ) ^ ((2 : ℝ) / 3) * (99 * (d : ℝ) ^ (-(3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (abs_hypercubeIncidentPairGoodProb_sub_sq_le hd) (by positivity)
    _ = 99 * ((d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
    _ = 99 * (d : ℝ) ^ (((2 : ℝ) / 3) + (-(3 : ℝ) / 4)) := by rw [← Real.rpow_add hd_pos]
    _ = 99 * (d : ℝ) ^ (-(1 : ℝ) / 12) := by norm_num

/-! ### Heuristic differential-equation trajectories -/

/-- Rescaled heuristic open-edge density trajectory `q(t) = (1 / 2) * exp (-8 * t ^ 3)`. -/
noncomputable def hypercubeHeuristicQ (t : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-8 * t ^ 3)

/-- Explicit formula for `hypercubeHeuristicQ`. -/
theorem hypercubeHeuristicQ_def (t : ℝ) :
    hypercubeHeuristicQ t = (1 / 2) * Real.exp (-8 * t ^ 3) := rfl

/-- Rescaled heuristic three-open-pair path trajectory `w(t) = exp (-24 * t ^ 3)`. -/
noncomputable def hypercubeHeuristicW (t : ℝ) : ℝ :=
  Real.exp (-24 * t ^ 3)

/-- Explicit formula for `hypercubeHeuristicW`. -/
theorem hypercubeHeuristicW_def (t : ℝ) :
    hypercubeHeuristicW t = Real.exp (-24 * t ^ 3) := rfl

/-- Rescaled heuristic two-open-one-edge path trajectory `x(t) = 6 * t * exp (-16 * t ^ 3)`. -/
noncomputable def hypercubeHeuristicX (t : ℝ) : ℝ :=
  6 * t * Real.exp (-16 * t ^ 3)

/-- Explicit formula for `hypercubeHeuristicX`. -/
theorem hypercubeHeuristicX_def (t : ℝ) :
    hypercubeHeuristicX t = 6 * t * Real.exp (-16 * t ^ 3) := rfl

/-- Rescaled heuristic one-open-two-edge path trajectory `y(t) = 12 * t ^ 2 * exp (-8 * t ^ 3)`. -/
noncomputable def hypercubeHeuristicY (t : ℝ) : ℝ :=
  12 * t ^ 2 * Real.exp (-8 * t ^ 3)

/-- Explicit formula for `hypercubeHeuristicY`. -/
theorem hypercubeHeuristicY_def (t : ℝ) :
    hypercubeHeuristicY t = 12 * t ^ 2 * Real.exp (-8 * t ^ 3) := rfl

/-- Initial value `hypercubeHeuristicQ 0 = 1 / 2`. -/
@[simp, grind =]
theorem hypercubeHeuristicQ_zero : hypercubeHeuristicQ 0 = 1 / 2 := by
  simp [hypercubeHeuristicQ]

/-- Initial value `hypercubeHeuristicW 0 = 1`. -/
@[simp, grind =]
theorem hypercubeHeuristicW_zero : hypercubeHeuristicW 0 = 1 := by
  simp [hypercubeHeuristicW]

/-- Initial value `hypercubeHeuristicX 0 = 0`. -/
@[simp, grind =]
theorem hypercubeHeuristicX_zero : hypercubeHeuristicX 0 = 0 := by
  simp [hypercubeHeuristicX]

/-- Initial value `hypercubeHeuristicY 0 = 0`. -/
@[simp, grind =]
theorem hypercubeHeuristicY_zero : hypercubeHeuristicY 0 = 0 := by
  simp [hypercubeHeuristicY]

/-- The heuristic open-edge density `hypercubeHeuristicQ t` is strictly positive for all `t`. -/
theorem hypercubeHeuristicQ_pos (t : ℝ) : 0 < hypercubeHeuristicQ t := by
  rw [hypercubeHeuristicQ_def]; positivity

/-- The heuristic three-open-pair trajectory `hypercubeHeuristicW t` is strictly positive for all
`t`. -/
theorem hypercubeHeuristicW_pos (t : ℝ) : 0 < hypercubeHeuristicW t := by
  rw [hypercubeHeuristicW_def]; positivity

/-- The heuristic open-edge density `hypercubeHeuristicQ t` is nonzero for all `t`. -/
theorem hypercubeHeuristicQ_ne_zero (t : ℝ) : hypercubeHeuristicQ t ≠ 0 :=
  (hypercubeHeuristicQ_pos t).ne'

private lemma hasDerivAt_exp_const_cube (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s ^ 3)) (3 * c * t ^ 2 * Real.exp (c * t ^ 3)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ c * s ^ 3) (3 * c * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul c using 1; ring
  convert hpoly.exp using 1; ring

private lemma exp_neg_sixteen_cube (t : ℝ) :
    Real.exp (-16 * t ^ 3) = Real.exp (-8 * t ^ 3) ^ 2 := by
  rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_neg_twenty_four_cube (t : ℝ) :
    Real.exp (-24 * t ^ 3) = Real.exp (-8 * t ^ 3) ^ 3 := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- Derivative of `hypercubeHeuristicQ` at `t`: `q'(t) = -y(t)`. -/
theorem hasDerivAt_hypercubeHeuristicQ (t : ℝ) :
    HasDerivAt hypercubeHeuristicQ (-hypercubeHeuristicY t) t := by
  unfold hypercubeHeuristicQ hypercubeHeuristicY
  convert (hasDerivAt_exp_const_cube (-8) t).const_mul (1 / 2 : ℝ) using 1; ring

/-- Derivative of `hypercubeHeuristicX` at `t`:
`x'(t) = 3 * w(t) / q(t) - 2 * x(t) * y(t) / q(t)`. -/
theorem hasDerivAt_hypercubeHeuristicX (t : ℝ) :
    HasDerivAt hypercubeHeuristicX
      (3 * hypercubeHeuristicW t / hypercubeHeuristicQ t -
        2 * hypercubeHeuristicX t * hypercubeHeuristicY t / hypercubeHeuristicQ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 6 * s) 6 t := by
    simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
  refine (hlin.mul (hasDerivAt_exp_const_cube (-16) t)).congr_deriv ?_
  rw [hypercubeHeuristicW_def, hypercubeHeuristicQ_def, hypercubeHeuristicX_def,
    hypercubeHeuristicY_def, exp_neg_sixteen_cube, exp_neg_twenty_four_cube]
  have hexp : Real.exp (-8 * t ^ 3) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring

/-- Derivative of `hypercubeHeuristicY` at `t`:
`y'(t) = 2 * x(t) / q(t) - y(t) ^ 2 / q(t)`. -/
theorem hasDerivAt_hypercubeHeuristicY (t : ℝ) :
    HasDerivAt hypercubeHeuristicY
      (2 * hypercubeHeuristicX t / hypercubeHeuristicQ t -
        hypercubeHeuristicY t ^ 2 / hypercubeHeuristicQ t) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2) (24 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (12 : ℝ) using 1; ring
  refine (hsq.mul (hasDerivAt_exp_const_cube (-8) t)).congr_deriv ?_
  rw [hypercubeHeuristicQ_def, hypercubeHeuristicX_def, hypercubeHeuristicY_def,
    exp_neg_sixteen_cube]
  have hexp : Real.exp (-8 * t ^ 3) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring

/-- Derivative of `hypercubeHeuristicW` at `t`:
`w'(t) = -3 * y(t) * w(t) / q(t)`. -/
theorem hasDerivAt_hypercubeHeuristicW (t : ℝ) :
    HasDerivAt hypercubeHeuristicW
      (-3 * hypercubeHeuristicY t * hypercubeHeuristicW t / hypercubeHeuristicQ t) t := by
  refine (hasDerivAt_exp_const_cube (-24) t).congr_deriv ?_
  rw [hypercubeHeuristicQ_def, hypercubeHeuristicW_def, hypercubeHeuristicY_def,
    exp_neg_twenty_four_cube]
  have hexp : Real.exp (-8 * t ^ 3) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring

/-- The heuristic open-edge density `hypercubeHeuristicQ` is differentiable on `ℝ`. -/
theorem differentiable_hypercubeHeuristicQ : Differentiable ℝ hypercubeHeuristicQ :=
  fun t ↦ (hasDerivAt_hypercubeHeuristicQ t).differentiableAt

/-- The heuristic trajectory `hypercubeHeuristicX` is differentiable on `ℝ`. -/
theorem differentiable_hypercubeHeuristicX : Differentiable ℝ hypercubeHeuristicX :=
  fun t ↦ (hasDerivAt_hypercubeHeuristicX t).differentiableAt

/-- The heuristic trajectory `hypercubeHeuristicY` is differentiable on `ℝ`. -/
theorem differentiable_hypercubeHeuristicY : Differentiable ℝ hypercubeHeuristicY :=
  fun t ↦ (hasDerivAt_hypercubeHeuristicY t).differentiableAt

/-- The heuristic trajectory `hypercubeHeuristicW` is differentiable on `ℝ`. -/
theorem differentiable_hypercubeHeuristicW : Differentiable ℝ hypercubeHeuristicW :=
  fun t ↦ (hasDerivAt_hypercubeHeuristicW t).differentiableAt

/-- First coupled heuristic ODE identity: `deriv hypercubeHeuristicQ t = -hypercubeHeuristicY t`. -/
theorem deriv_hypercubeHeuristicQ (t : ℝ) :
    deriv hypercubeHeuristicQ t = -hypercubeHeuristicY t :=
  (hasDerivAt_hypercubeHeuristicQ t).deriv

/-- Second coupled heuristic ODE identity:
`deriv hypercubeHeuristicX t = 3 * w(t) / q(t) - 2 * x(t) * y(t) / q(t)`. -/
theorem deriv_hypercubeHeuristicX (t : ℝ) :
    deriv hypercubeHeuristicX t =
      3 * hypercubeHeuristicW t / hypercubeHeuristicQ t -
        2 * hypercubeHeuristicX t * hypercubeHeuristicY t / hypercubeHeuristicQ t :=
  (hasDerivAt_hypercubeHeuristicX t).deriv

/-- Third coupled heuristic ODE identity:
`deriv hypercubeHeuristicY t = 2 * x(t) / q(t) - y(t) ^ 2 / q(t)`. -/
theorem deriv_hypercubeHeuristicY (t : ℝ) :
    deriv hypercubeHeuristicY t =
      2 * hypercubeHeuristicX t / hypercubeHeuristicQ t -
        hypercubeHeuristicY t ^ 2 / hypercubeHeuristicQ t :=
  (hasDerivAt_hypercubeHeuristicY t).deriv

/-- Fourth coupled heuristic ODE identity:
`deriv hypercubeHeuristicW t = -3 * y(t) * w(t) / q(t)`. -/
theorem deriv_hypercubeHeuristicW (t : ℝ) :
    deriv hypercubeHeuristicW t =
      -3 * hypercubeHeuristicY t * hypercubeHeuristicW t / hypercubeHeuristicQ t :=
  (hasDerivAt_hypercubeHeuristicW t).deriv

/-- Counterexample witness at `d = 2` for the sign typo `exp(d^{-1/4})` on line 136 of
`main.tex`: `Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 4)) > 1`. -/
theorem one_lt_exp_rpow_neg_one_fourth_two :
    1 < Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 4)) :=
  Real.one_lt_exp_iff.mpr (by positivity)

end Papers.arxiv_1804_09029
