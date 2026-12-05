module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.BinomialMoments
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Convolution Sampling on Measurable Groups

Formalizes the group-convolution random sampling inequality (`\label{lemma:probsampMeasureApp}` /
`\label{lemma:probsampMeasure}`) of Bloom and Sisask, *"Logarithmic bounds for Roth's theorem via
almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4), for measurable groups,
second-countable locally compact Borel groups with Haar measure, and the subgroup-vanishing edge
case.

## Main declarations

- `Papers.arxiv_1810_12791.haarIndicatorConv`,
  `Papers.arxiv_1810_12791.empiricalIndicatorConv`,
  `Papers.arxiv_1810_12791.haarConvVar`,
  `Papers.arxiv_1810_12791.haarIndicatorConv_eq_integral_smul_restrict`,
  and the $L^{2m}(\mu)$ random convolution sampling bounds (`lintegral_abs_empirical...`),
  `Papers.arxiv_1810_12791.haarIndicatorConv_subgroup_self`,
  `Papers.arxiv_1810_12791.haarConvVar_subgroup_self`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Appendix B):
- Lemma B.1 (`\label{lemma:probsampMeasureApp}`, lines 711–721):
  `haarIndicatorConv`, `empiricalIndicatorConv`, `haarConvVar`,
  `lintegral_abs_empiricalIndicatorConv_sub_haarIndicatorConv_pow_two_mul_le`,
  `lintegral_abs_empiricalIndicatorConv_sub_haar_pow_two_mul_le`,
  `haarIndicatorConv_subgroup_self`, `haarConvVar_subgroup_self`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1810_12791

/-! ### Random convolution sampling on measurable and locally compact groups -/

/-- Normalized indicator convolution $\mu_A * 1_L(x) =
\int \mu_G(A)^{-1} 1_A(y) 1_L(y^{-1} x)\,\mathrm{d}\mu_G(y)$ on a group $G$. -/
noncomputable def haarIndicatorConv {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (A L : Set G) (x : G) : ℝ :=
  ∫ y, (μG A).toReal⁻¹ * Set.indicator A (1 : G → ℝ) y * Set.indicator L (1 : G → ℝ) (y⁻¹ * x) ∂μG

/-- Definitional unfolding of `haarIndicatorConv`. -/
theorem haarIndicatorConv_def {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (A L : Set G) (x : G) : haarIndicatorConv μG A L x =
      ∫ y, (μG A).toReal⁻¹ * Set.indicator A (1 : G → ℝ) y *
        Set.indicator L (1 : G → ℝ) (y⁻¹ * x) ∂μG := rfl

/-- Empirical $k$-sample indicator convolution
$\mu_{\vec a} * 1_L(x) = \frac{1}{k} \sum_{j \in \mathrm{Fin}\, k} 1_L(a_j^{-1} x)$. -/
noncomputable def empiricalIndicatorConv {G : Type*} [Group G] {k : ℕ} (L : Set G)
    (a : Fin k → G) (x : G) : ℝ :=
  (1 / (k : ℝ)) * ∑ j : Fin k, Set.indicator L (1 : G → ℝ) ((a j)⁻¹ * x)

/-- Definitional unfolding of `empiricalIndicatorConv`. -/
theorem empiricalIndicatorConv_def {G : Type*} [Group G] {k : ℕ} (L : Set G) (a : Fin k → G)
    (x : G) : empiricalIndicatorConv L a x =
      (1 / (k : ℝ)) * ∑ j : Fin k, Set.indicator L (1 : G → ℝ) ((a j)⁻¹ * x) := rfl

/-- Pointwise Bernoulli variance weight $f(x) = (\mu_A * 1_L)(x) (1 - (\mu_A * 1_L)(x))$. -/
noncomputable def haarConvVar {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (A L : Set G) (x : G) : ℝ :=
  haarIndicatorConv μG A L x * (1 - haarIndicatorConv μG A L x)

/-- Definitional unfolding of `haarConvVar`. -/
theorem haarConvVar_def {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G) (A L : Set G)
    (x : G) :
    haarConvVar μG A L x = haarIndicatorConv μG A L x * (1 - haarIndicatorConv μG A L x) := rfl

/-- Expresses `haarIndicatorConv μG A L x` as the integral of $y \mapsto 1_L(y^{-1} x)$ against the
normalized restriction $(\mu_G(A))^{-1} \bullet \mu_G.\mathrm{restrict}\, A$. -/
theorem haarIndicatorConv_eq_integral_smul_restrict {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) {A : Set G} (hA : MeasurableSet A) (L : Set G) (x : G) :
    haarIndicatorConv μG A L x =
      ∫ y, Set.indicator L (1 : G → ℝ) (y⁻¹ * x) ∂((μG A)⁻¹ • μG.restrict A) := by
  rw [haarIndicatorConv, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← integral_const_mul, ← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]

private lemma isProbabilityMeasure_inv_smul_restrict {α : Type*} [MeasurableSpace α]
    (μG : Measure α) {A : Set α} (hA0 : 0 < μG A) (hAtop : μG A ≠ ⊤) :
    IsProbabilityMeasure ((μG A)⁻¹ • μG.restrict A) :=
  ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hA0.ne' hAtop]⟩

private lemma lintegral_abs_empiricalIndicatorConv_pointwise_le
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μG : Measure G) {A L : Set G} (hA : MeasurableSet A) (hL : MeasurableSet L)
    (hA0 : 0 < μG A) (hAtop : μG A ≠ ⊤) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hkε : 4 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ)) (x : G) :
    ∫⁻ a, ENNReal.ofReal (|empiricalIndicatorConv L a x - haarIndicatorConv μG A L x| ^ (2 * m))
        ∂Measure.pi (fun _ : Fin k ↦ (μG A)⁻¹ • μG.restrict A) ≤
      ENNReal.ofReal (ε ^ (2 * m)) * ENNReal.ofReal (haarConvVar μG A L x ^ m) +
        ENNReal.ofReal (ε ^ (4 * m - 2)) * ENNReal.ofReal (haarConvVar μG A L x) := by
  let νA : Measure G := (μG A)⁻¹ • μG.restrict A
  have hprob_νA : IsProbabilityMeasure νA := isProbabilityMeasure_inv_smul_restrict μG hA0 hAtop
  let hx_fn : G → ℝ := fun y ↦ Set.indicator L (1 : G → ℝ) (y⁻¹ * x)
  have hhx_meas : Measurable hx_fn :=
    (measurable_const.indicator hL).comp (measurable_inv.mul_const x)
  have hhx01 : ∀ y : G, hx_fn y = 0 ∨ hx_fn y = 1 := fun y ↦ by
    by_cases hy : y⁻¹ * x ∈ L <;> simp [hx_fn, Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hpx_eq : haarIndicatorConv μG A L x = ∫ y, hx_fn y ∂νA :=
    haarIndicatorConv_eq_integral_smul_restrict μG hA L x
  obtain ⟨_, hpx0', hpx1'⟩ := integral_bernoulli_bounds νA hhx_meas hhx01
  have hvar_nonneg : 0 ≤ haarConvVar μG A L x :=
    mul_nonneg (hpx_eq ▸ hpx0') (sub_nonneg.mpr (hpx_eq ▸ hpx1'))
  obtain ⟨hgx_int, hbin⟩ := integral_pi_abs_bernoulli_avg_sub_pow_two_mul_le νA
    hhx_meas hhx01 hk hm (sq_pos_of_pos hε) hkε
  rw [← hpx_eq] at hgx_int hbin
  unfold empiricalIndicatorConv
  rw [← ofReal_integral_eq_lintegral_ofReal hgx_int
    (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  refine (ENNReal.ofReal_le_ofReal hbin).trans_eq ?_
  rw [← haarConvVar_def, show (ε ^ 2) ^ m = ε ^ (2 * m) by rw [← pow_mul],
    show (ε ^ 2) ^ (2 * m - 1) = ε ^ (4 * m - 2) by
      rw [← pow_mul, show 2 * (2 * m - 1) = 4 * m - 2 by omega],
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- Random convolution sampling bound in $L^{2m}(\mu)$ on a measurable group $G$: for a reference
measure $\mu_G$ on $G$, measurable sets $A, L \subseteq G$ with $0 < \mu_G(A) < \infty$, a
$\sigma$-finite measure $\mu$ on $G$, integers $m, k \ge 1$, and $\varepsilon > 0$ satisfying
$k \ge 4 m / \varepsilon^2$, sampling $a \in A^k$ from the product probability measure
$\mu_{A^k} = \bigotimes_{j=1}^k (\mu_G(A)^{-1} \mu_G|_A)$ gives
$\int \int \lvert \mu_a * 1_L - \mu_A * 1_L \rvert^{2m}\,\mathrm{d}\mu\,\mathrm{d}\mu_{A^k}
\le \varepsilon^{2m} \int f^m\,\mathrm{d}\mu + \varepsilon^{4m - 2} \int f\,\mathrm{d}\mu$,
where $f = (\mu_A * 1_L)(1 - \mu_A * 1_L)$. -/
theorem lintegral_abs_empiricalIndicatorConv_sub_haarIndicatorConv_pow_two_mul_le
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μG μ : Measure G) [SigmaFinite μ] {A L : Set G} (hA : MeasurableSet A) (hL : MeasurableSet L)
    (hA0 : 0 < μG A) (hAtop : μG A ≠ ⊤) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hkε : 4 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ)) :
    ∫⁻ a, ∫⁻ x,
        ENNReal.ofReal (|empiricalIndicatorConv L a x - haarIndicatorConv μG A L x| ^ (2 * m))
        ∂μ ∂Measure.pi (fun _ : Fin k ↦ (μG A)⁻¹ • μG.restrict A) ≤
      ENNReal.ofReal (ε ^ (2 * m)) * ∫⁻ x, ENNReal.ofReal (haarConvVar μG A L x ^ m) ∂μ +
        ENNReal.ofReal (ε ^ (4 * m - 2)) * ∫⁻ x, ENNReal.ofReal (haarConvVar μG A L x) ∂μ := by
  let νA : Measure G := (μG A)⁻¹ • μG.restrict A
  have hprob_νA : IsProbabilityMeasure νA := isProbabilityMeasure_inv_smul_restrict μG hA0 hAtop
  have hmeas_ind : Measurable (fun p : G × G ↦ Set.indicator L (1 : G → ℝ) (p.2⁻¹ * p.1)) :=
    (measurable_const.indicator hL).comp (measurable_snd.inv.mul measurable_fst)
  have hmeas_haar : Measurable (haarIndicatorConv μG A L) := by
    rw [show haarIndicatorConv μG A L = fun x ↦ ∫ y, Set.indicator L (1 : G → ℝ) (y⁻¹ * x) ∂νA from
      funext fun x ↦ haarIndicatorConv_eq_integral_smul_restrict μG hA L x]
    exact (hmeas_ind.stronglyMeasurable.integral_prod_right (ν := νA)).measurable
  have hmeas_emp : Measurable (Function.uncurry (empiricalIndicatorConv (k := k) L)) := by
    unfold Function.uncurry empiricalIndicatorConv
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact (measurable_const.indicator hL).comp
      (((measurable_pi_apply j).comp measurable_fst).inv.mul measurable_snd)
  have hmeas_joint : Measurable (fun z : (Fin k → G) × G ↦ ENNReal.ofReal
      (|empiricalIndicatorConv L z.1 z.2 - haarIndicatorConv μG A L z.2| ^ (2 * m))) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
      (hmeas_emp.sub (hmeas_haar.comp measurable_snd))).pow_const (2 * m))
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  have hmeas_var : Measurable (haarConvVar μG A L) :=
    hmeas_haar.mul (measurable_const.sub hmeas_haar)
  have hmeas_t1 : Measurable (fun x : G ↦
      ENNReal.ofReal (ε ^ (2 * m)) * ENNReal.ofReal (haarConvVar μG A L x ^ m)) :=
    (ENNReal.measurable_ofReal.comp (hmeas_var.pow_const m)).const_mul _
  refine (lintegral_mono fun x ↦ lintegral_abs_empiricalIndicatorConv_pointwise_le μG hA hL hA0
    hAtop hm hk hε hkε x).trans_eq ?_
  rw [lintegral_add_left hmeas_t1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Specialization of the $L^{2m}(\mu)$ random convolution sampling bound to the canonical left
Haar measure `Measure.haar` on a second-countable locally compact Borel group $G$. -/
theorem lintegral_abs_empiricalIndicatorConv_sub_haar_pow_two_mul_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SigmaFinite μ]
    {A L : Set G} (hA : MeasurableSet A) (hL : MeasurableSet L) (hA0 : 0 < Measure.haar A)
    (hAtop : Measure.haar A ≠ ⊤) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : 4 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ)) :
    ∫⁻ a, ∫⁻ x, ENNReal.ofReal
          (|empiricalIndicatorConv L a x - haarIndicatorConv Measure.haar A L x| ^ (2 * m))
        ∂μ ∂Measure.pi (fun _ : Fin k ↦ (Measure.haar A)⁻¹ • Measure.haar.restrict A) ≤
      ENNReal.ofReal (ε ^ (2 * m)) *
          ∫⁻ x, ENNReal.ofReal (haarConvVar Measure.haar A L x ^ m) ∂μ +
        ENNReal.ofReal (ε ^ (4 * m - 2)) *
          ∫⁻ x, ENNReal.ofReal (haarConvVar Measure.haar A L x) ∂μ :=
  lintegral_abs_empiricalIndicatorConv_sub_haarIndicatorConv_pow_two_mul_le
    Measure.haar μ hA hL hA0 hAtop hm hk hε hkε

private lemma haarIndicatorConv_subgroup_self_eq_mul_toReal {G : Type*} [Group G]
    [MeasurableSpace G] (μG : Measure G) (H : Subgroup G) (hH : MeasurableSet (H : Set G))
    (x : G) :
    haarIndicatorConv μG H H x =
      ((μG H).toReal⁻¹ * (μG H).toReal) * Set.indicator (H : Set G) (1 : G → ℝ) x := by
  have hpt : (fun y : G ↦ (μG H).toReal⁻¹ * Set.indicator (H : Set G) (1 : G → ℝ) y *
        Set.indicator (H : Set G) (1 : G → ℝ) (y⁻¹ * x)) =
      fun y ↦ ((μG H).toReal⁻¹ * Set.indicator (H : Set G) (1 : G → ℝ) x) *
        Set.indicator (H : Set G) (1 : G → ℝ) y := by
    ext y
    by_cases hy : y ∈ (H : Set G)
    · have hiff : y⁻¹ * x ∈ (H : Set G) ↔ x ∈ (H : Set G) := H.mul_mem_cancel_left (H.inv_mem hy)
      by_cases hx : x ∈ (H : Set G)
      · simp [Set.indicator_of_mem, hy, hx, hiff.mpr hx]
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy, hx, mt hiff.mp hx]
    · simp [Set.indicator_of_notMem, hy]
  rw [haarIndicatorConv, hpt, integral_const_mul, integral_indicator_one hH, measureReal_def]
  ring

/-- When $H \le G$ is a measurable subgroup of finite positive measure, the normalized
self-convolution $\mu_H * 1_H$ equals the indicator $1_H$. -/
theorem haarIndicatorConv_subgroup_self {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (hH0 : 0 < μG H) (hHtop : μG H ≠ ⊤)
    (x : G) : haarIndicatorConv μG H H x = Set.indicator (H : Set G) (1 : G → ℝ) x := by
  rw [haarIndicatorConv_subgroup_self_eq_mul_toReal μG H hH x,
    inv_mul_cancel₀ (ENNReal.toReal_pos hH0.ne' hHtop).ne', one_mul]

/-- For any measurable subgroup $H \le G$ and any measure $\mu_G$ on $G$, the convolution variance
weight $f = (\mu_H * 1_H)(1 - \mu_H * 1_H)$ vanishes identically on $G$. -/
theorem haarConvVar_subgroup_self {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (x : G) :
    haarConvVar μG H H x = 0 := by
  rw [haarConvVar, haarIndicatorConv_subgroup_self_eq_mul_toReal μG H hH x]
  rcases eq_or_ne (μG H).toReal 0 with h0 | h0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0, one_mul]
    by_cases hx : x ∈ (H : Set G) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

end Papers.arxiv_1810_12791
