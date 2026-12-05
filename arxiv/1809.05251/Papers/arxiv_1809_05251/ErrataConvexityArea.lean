module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_1809_05251.AreaEstimation

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Disproofs and Sharp Repairs for Convexity and Area Bounds in `arXiv:1809.05251v1`

Formalizes the literal statement disproofs and sharp repairs for B. K. Chinhara, P. Gochhayat,
and S. Maharana, *"A subclass of harmonic univalent mappings with a restricted analytic part"*,
`arXiv:1809.05251v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Line 73 coefficient slip (`IsHarmonicSchlichtZero`)**: proves
   `isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one` ($a_1 = 1$ for every
   $f \in \mathcal{S}_{\mathcal{H}}^0$) and
   `exists_isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one_ne_zero` (witnessed by `id`),
   refuting the printed slip $a_1 = 0$.
2. **Proposition 1.1 (lines 86--88) disproof and sharp repairs**:
   proves `not_convex_isHarmonicRestrictedAnalytic_zero` for every $\delta \ge 0$ and
   $0 \le \alpha < 1$ by constructing quadratic analytic parts
   $h_{1,2}(z) = z \pm a_2 z^2 \in \mathcal{S}^\delta[\alpha]$ paired with rotated dilatations
   $\mu_{1,2} z$ yielding $f_1, f_2 \in \mathcal{S}_H^\delta[\alpha, 0]$ whose midpoint fails
   to be sense-preserving at $z_0 = i r$. Also proves three sharp repairs:
   `isHarmonicRestrictedAnalytic_convex_analyticPart` (convexity of the analytic part and
   vanishing $g'(0)$), `isHarmonicRestrictedAnalytic_convex_of_sensePreserving` (convexity under
   explicit sense-preservation of the convex combination), and
   `isHarmonicRestrictedAnalytic_convex_of_eqOn_analyticPart` (unconditional convexity along
   fibers of fixed analytic part).
3. **Theorem 2.4 (Eq. (2.17), lines 364--367) literal disproofs**:
   defines the literal integrands `areaLiteralLowerIntegrand` and `areaLiteralUpperIntegrand`
   printed with squared factors $(2-\alpha)^2 2^{2(\delta-1)}$ inside the numerator, and refutes
   both the literal lower bound (`not_Veq10a_lhs` at $(\delta, \alpha, \beta) = (1, 0, 0)$), the
   literal upper bound (`not_Veq10a_rhs` at $(\delta, \alpha, \beta) = (0, 1/2, 0)$), and the
   repaired-numerator upper bound without the dilatation lower-bound cutoff
   (`not_Veq10a_repaired_rhs_without_dilatation_lower` at $(\delta, \alpha, \beta) = (2, 0, 0)$),
   all witnessed by `id`.

## Main declarations

* `Papers.arxiv_1809_05251.isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one`,
  `exists_isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one_ne_zero`:
  exact analytic coefficient $a_1 = 1$ in $\mathcal{S}_{\mathcal{H}}^0$ and refutation of the
  line-73 slip.
* `Papers.arxiv_1809_05251.not_convex_isHarmonicRestrictedAnalytic_zero`,
  `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_analyticPart`,
  `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_of_sensePreserving`,
  `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_of_eqOn_analyticPart`:
  refutation of Proposition 1.1 and its three sharp repairs.
* `Papers.arxiv_1809_05251.areaLiteralLowerIntegrand`,
  `Papers.arxiv_1809_05251.areaLiteralUpperIntegrand`,
  `Papers.arxiv_1809_05251.not_Veq10a_lhs`, `Papers.arxiv_1809_05251.not_Veq10a_rhs`,
  `Papers.arxiv_1809_05251.not_Veq10a_repaired_rhs_without_dilatation_lower`:
  literal integrands and counterexamples for Theorem 2.4 (Eq. (2.17)).

## Source correspondence

* Line 73 (Section 1): `isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one`,
  `exists_isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one_ne_zero`.
* Proposition 1.1 (lines 86--88): `not_convex_isHarmonicRestrictedAnalytic_zero`,
  `isHarmonicRestrictedAnalytic_convex_analyticPart`,
  `isHarmonicRestrictedAnalytic_convex_of_sensePreserving`,
  `isHarmonicRestrictedAnalytic_convex_of_eqOn_analyticPart`.
* Theorem 2.4, Eq. (2.17) (lines 364--367, 378, 383--384):
  `areaLiteralLowerIntegrand`, `areaLiteralUpperIntegrand`, `not_Veq10a_lhs`, `not_Veq10a_rhs`,
  `not_Veq10a_repaired_rhs_without_dilatation_lower`.
-/

public section

namespace Papers.arxiv_1809_05251

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Line 73 coefficient slip in $\mathcal{S}_{\mathcal{H}}^0$ -/

section Line73Slip

private lemma isHarmonicRestrictedAnalytic_id (δ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsHarmonicRestrictedAnalytic δ α 0 id :=
  isHarmonicRestrictedAnalytic_of_add_conj le_rfl zero_lt_one (isKumarStarlike_id δ hα0 hα1)
    (differentiableOn_const 0) rfl (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Every mapping in $\mathcal{S}_{\mathcal{H}}^0$ (`IsHarmonicSchlichtZero`) has first analytic
Taylor coefficient `taylorCoeffZero (harmonicAnalyticPart f) 1 = 1`. -/
theorem isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) :
    taylorCoeffZero (harmonicAnalyticPart f) 1 = 1 := by
  rw [taylorCoeffZero_one]
  exact (isHarmonicSchlicht_iff.mp (isHarmonicSchlichtZero_iff.mp hf).1).2.2.2

/-- Witness showing that the line-73 restatement $a_1 = 0$ for $\mathcal{S}_{\mathcal{H}}^0$
fails: the identity mapping lies in `IsHarmonicSchlichtZero` and has first analytic Taylor
coefficient `1 ≠ 0`. -/
theorem exists_isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one_ne_zero :
    ∃ f : ℂ → ℂ,
      IsHarmonicSchlichtZero f ∧ taylorCoeffZero (harmonicAnalyticPart f) 1 ≠ 0 := by
  have hid : IsHarmonicSchlichtZero id :=
    (isHarmonicRestrictedAnalytic_id 1 le_rfl zero_lt_one).isHarmonicSchlichtZero le_rfl
  refine ⟨id, hid, ?_⟩
  rw [isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one hid]
  exact one_ne_zero

end Line73Slip

/-! ### 2. Disproof and sharp repairs of Proposition 1.1 -/

section Proposition1_1

private lemma hasDerivAt_quadPlusMinus (c : ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w + c * w ^ 2) (1 + 2 * c * z) z ∧
      HasDerivAt (fun w : ℂ ↦ w - c * w ^ 2) (1 - 2 * c * z) z := by
  have hsq : HasDerivAt (fun w : ℂ ↦ c * w ^ 2) (2 * c * z) z :=
    ((hasDerivAt_pow 2 z).const_mul c).congr_deriv (by ring)
  exact ⟨(hasDerivAt_id' z).fun_add hsq, (hasDerivAt_id' z).fun_sub hsq⟩

private lemma hasDerivAt_coanalyticCubic (μ c : ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ μ * (w ^ 2 / 2 + 2 * c * w ^ 3 / 3))
        (μ * z * (1 + 2 * c * z)) z ∧
      HasDerivAt (fun w : ℂ ↦ μ * (w ^ 2 / 2 - 2 * c * w ^ 3 / 3))
        (μ * z * (1 - 2 * c * z)) z := by
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun w : ℂ ↦ 2 * c * w ^ 3 / 3) (2 * c * z ^ 2) z :=
    (((hasDerivAt_pow 3 z).const_mul (2 * c)).div_const 3).congr_deriv (by norm_num; ring)
  refine ⟨((h2.fun_add h3).const_mul μ).congr_deriv (by ring),
    ((h2.fun_sub h3).const_mul μ).congr_deriv (by ring)⟩

private lemma norm_unitComplex_div_sqrt (s : ℝ) :
    let m : ℝ := Real.sqrt (1 + s ^ 2)
    ‖-I * ((1 - I * (s : ℂ)) / (m : ℂ))‖ = 1 ∧
      ‖-I * ((1 + I * (s : ℂ)) / (m : ℂ))‖ = 1 := by
  intro m
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm_sq : m ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hn_sub : ‖1 - I * (s : ℂ)‖ = m := by
    refine (sq_eq_sq₀ (norm_nonneg _) hm_pos.le).mp ?_
    rw [hm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hn_add : ‖1 + I * (s : ℂ)‖ = m := by
    refine (sq_eq_sq₀ (norm_nonneg _) hm_pos.le).mp ?_
    rw [hm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hm_norm : ‖(m : ℂ)‖ = m := by rw [norm_real, Real.norm_of_nonneg hm_pos.le]
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_neg, norm_I, one_mul, norm_div, hn_sub, hm_norm, div_self hm_pos.ne']
  · rw [norm_mul, norm_neg, norm_I, one_mul, norm_div, hn_add, hm_norm, div_self hm_pos.ne']

/-- **Disproof of Proposition 1.1 (lines 86--88):** for every `δ ≥ 0` and
`0 ≤ α < 1`, the class `IsHarmonicRestrictedAnalytic δ α 0` ($\mathcal{S}_H^\delta[\alpha, 0]$)
is not convex over `ℝ`. -/
theorem not_convex_isHarmonicRestrictedAnalytic_zero {δ α : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ¬ Convex ℝ {f : ℂ → ℂ | IsHarmonicRestrictedAnalytic δ α 0 f} := by
  intro hconv
  let a₂ : ℝ := (1 - α) / ((2 : ℝ) ^ δ * (2 - α))
  have ha₂_pos : 0 < a₂ := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
    have h3 : 0 < 2 - α := by linarith
    exact div_pos h1 (mul_pos h2 h3)
  have h2a₂_le : 2 * a₂ ≤ 1 := by
    have h2δ : (1 : ℝ) ≤ (2 : ℝ) ^ δ := one_le_rpow one_le_two hδ
    have h3 : 0 < 2 - α := by linarith
    have hden_pos : 0 < (2 : ℝ) ^ δ * (2 - α) := mul_pos (by linarith) h3
    rw [show 2 * a₂ = (2 * (1 - α)) / ((2 : ℝ) ^ δ * (2 - α)) by dsimp [a₂]; ring,
      div_le_one hden_pos]
    exact (show 2 * (1 - α) ≤ 2 - α by linarith).trans (le_mul_of_one_le_left h3.le h2δ)
  let h₁ : ℂ → ℂ := fun z ↦ z + (a₂ : ℂ) * z ^ 2
  let h₂ : ℂ → ℂ := fun z ↦ z - (a₂ : ℂ) * z ^ 2
  have hh₁_kumar : IsKumarStarlike δ α h₁ := by
    refine (isKumarStarlike_kumarExtremal δ hα0 hα1 (by omega : 2 ≤ 2) 0).congr fun z _ ↦ ?_
    simp [kumarExtremal_apply, h₁, a₂]
  have hh₂_kumar : IsKumarStarlike δ α h₂ := by
    refine (isKumarStarlike_kumarExtremal δ hα0 hα1 (by omega : 2 ≤ 2) Real.pi).congr
      fun z _ ↦ ?_
    rw [kumarExtremal_apply, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    simp [h₂, a₂]
    ring
  have hh_deriv : ∀ z : ℂ, deriv h₁ z = 1 + 2 * (a₂ : ℂ) * z ∧
      deriv h₂ z = 1 - 2 * (a₂ : ℂ) * z := fun z ↦
    ⟨(hasDerivAt_quadPlusMinus (a₂ : ℂ) z).1.deriv, (hasDerivAt_quadPlusMinus (a₂ : ℂ) z).2.deriv⟩
  have hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h₁ z ≠ 0 ∧ deriv h₂ z ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hbound : ‖2 * (a₂ : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg ha₂_pos.le]
      nlinarith [norm_nonneg z]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [(hh_deriv z).1] at h0
      have heq : 2 * (a₂ : ℂ) * z = -1 := by linear_combination h0
      have hn : ‖2 * (a₂ : ℂ) * z‖ = 1 := by rw [heq, norm_neg, norm_one]
      linarith
    · rw [(hh_deriv z).2] at h0
      have heq : 2 * (a₂ : ℂ) * z = 1 := by linear_combination -h0
      have hn : ‖2 * (a₂ : ℂ) * z‖ = 1 := by rw [heq, norm_one]
      linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 * (1 + 4 * a₂ ^ 2 * t ^ 2)
  have hφ_cont : Continuous φ :=
    (continuous_pow 2).mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))
  have hφ_one : 1 < φ 1 := by dsimp [φ]; nlinarith [sq_pos_of_pos ha₂_pos]
  obtain ⟨δ', hδ'_pos, hδ'_lt⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 1 - 1) (sub_pos.mpr hφ_one)
  let r : ℝ := 1 - min (1 / 2 : ℝ) (δ' / 2)
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (δ' / 2)]
  have hr_lt : r < 1 := by
    have hmin : 0 < min (1 / 2 : ℝ) (δ' / 2) := lt_min (by norm_num) (by linarith)
    dsimp [r]; linarith
  have hr_gt : 1 < r ^ 2 * (1 + 4 * a₂ ^ 2 * r ^ 2) := by
    have hdist : dist r 1 < δ' := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have hmin : min (1 / 2 : ℝ) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
      dsimp [r]; linarith
    have hφ_dist := hδ'_lt hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hφ_dist
    change 1 < φ r
    linarith [hφ_dist.2]
  let s : ℝ := 2 * a₂ * r
  let m : ℝ := Real.sqrt (1 + s ^ 2)
  let μ₁ : ℂ := -I * ((1 - I * (s : ℂ)) / (m : ℂ))
  let μ₂ : ℂ := -I * ((1 + I * (s : ℂ)) / (m : ℂ))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm_sq : m ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_gt : 1 < r * m := by
    have hsq : 1 < (r * m) ^ 2 := by
      have hs : s ^ 2 = 4 * a₂ ^ 2 * r ^ 2 := by dsimp [s]; ring
      calc (1 : ℝ) < r ^ 2 * (1 + 4 * a₂ ^ 2 * r ^ 2) := hr_gt
        _ = r ^ 2 * m ^ 2 := by rw [hm_sq, hs]
        _ = (r * m) ^ 2 := by ring
    nlinarith [mul_nonneg hr_pos.le hm_pos.le]
  obtain ⟨hμ₁_norm, hμ₂_norm⟩ := norm_unitComplex_div_sqrt s
  let g₁ : ℂ → ℂ := fun z ↦ μ₁ * (z ^ 2 / 2 + 2 * (a₂ : ℂ) * z ^ 3 / 3)
  let g₂ : ℂ → ℂ := fun z ↦ μ₂ * (z ^ 2 / 2 - 2 * (a₂ : ℂ) * z ^ 3 / 3)
  have hg_hasDeriv : ∀ z : ℂ, HasDerivAt g₁ (μ₁ * z * deriv h₁ z) z ∧
      HasDerivAt g₂ (μ₂ * z * deriv h₂ z) z := fun z ↦ by
    rw [(hh_deriv z).1, (hh_deriv z).2]
    exact ⟨(hasDerivAt_coanalyticCubic μ₁ (a₂ : ℂ) z).1,
      (hasDerivAt_coanalyticCubic μ₂ (a₂ : ℂ) z).2⟩
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball 0 1) :=
    fun z _ ↦ (hg_hasDeriv z).1.differentiableAt.differentiableWithinAt
  have hg₂_diff : DifferentiableOn ℂ g₂ (ball 0 1) :=
    fun z _ ↦ (hg_hasDeriv z).2.differentiableAt.differentiableWithinAt
  let f₁ : ℂ → ℂ := fun z ↦ h₁ z + conj (g₁ z)
  let f₂ : ℂ → ℂ := fun z ↦ h₂ z + conj (g₂ z)
  have hf₁ : IsHarmonicRestrictedAnalytic δ α 0 f₁ := by
    refine isHarmonicRestrictedAnalytic_of_add_conj le_rfl zero_lt_one hh₁_kumar hg₁_diff
      (by simp [g₁]) (by rw [(hg_hasDeriv 0).1.deriv]; simp) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    rw [(hg_hasDeriv z).1.deriv, norm_mul, norm_mul, hμ₁_norm, one_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hh_ne z hz).1) (mem_ball_zero_iff.mp hz)
  have hf₂ : IsHarmonicRestrictedAnalytic δ α 0 f₂ := by
    refine isHarmonicRestrictedAnalytic_of_add_conj le_rfl zero_lt_one hh₂_kumar hg₂_diff
      (by simp [g₂]) (by rw [(hg_hasDeriv 0).2.deriv]; simp) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    rw [(hg_hasDeriv z).2.deriv, norm_mul, norm_mul, hμ₂_norm, one_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hh_ne z hz).2) (mem_ball_zero_iff.mp hz)
  have hf : IsHarmonicRestrictedAnalytic δ α 0 ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂) :=
    hconv hf₁ hf₂ (by norm_num) (by norm_num) (by norm_num)
  let f : ℂ → ℂ := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  let g : ℂ → ℂ := fun z ↦ ((1 / 2 : ℝ) : ℂ) * (g₁ z + g₂ z)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hg₁_diff.add hg₂_diff).const_mul ((1 / 2 : ℝ) : ℂ)
  have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = id z + conj (g z) := fun z _ ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, Complex.real_smul, f₁, f₂, h₁, h₂, g, map_mul,
      map_add, Complex.conj_ofReal, id_eq]
    push_cast
    ring
  obtain ⟨heq_h, heq_g⟩ := harmonicAnalyticPart_eqOn_of_add_conj differentiableOn_id hg_diff
    (by simp [g, g₁, g₂]) hf_eq
  let z₀ : ℂ := (r : ℂ) * I
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simpa [z₀, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt
  have hlt := (hf.canonical_parts).2.2.2.2.2.2.2.2.2 z₀ hz₀
  have hdh : deriv (harmonicAnalyticPart f) z₀ = 1 := by
    rw [(heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀)).deriv_eq, deriv_id]
  have hdg : deriv (harmonicCoanalyticPart f) z₀ = deriv g z₀ :=
    (heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀)).deriv_eq
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hm_sq_c : (m : ℂ) ^ 2 = 1 + (s : ℂ) ^ 2 := by exact_mod_cast hm_sq
  have hdg₁_val : deriv g₁ z₀ = ((r * m : ℝ) : ℂ) := by
    rw [(hg_hasDeriv z₀).1.deriv, (hh_deriv z₀).1]
    have hs_eq : 2 * (a₂ : ℂ) * z₀ = I * (s : ℂ) := by dsimp [z₀, s]; push_cast; ring
    rw [hs_eq]
    dsimp [μ₁, z₀]
    field_simp [hm_ne]
    push_cast
    ring_nf
    rw [show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq, hm_sq_c]
    ring
  have hdg₂_val : deriv g₂ z₀ = ((r * m : ℝ) : ℂ) := by
    rw [(hg_hasDeriv z₀).2.deriv, (hh_deriv z₀).2]
    have hs_eq : 2 * (a₂ : ℂ) * z₀ = I * (s : ℂ) := by dsimp [z₀, s]; push_cast; ring
    rw [hs_eq]
    dsimp [μ₂, z₀]
    field_simp [hm_ne]
    push_cast
    ring_nf
    rw [show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq, hm_sq_c]
    ring
  have hdg_val : deriv g z₀ = ((r * m : ℝ) : ℂ) := by
    have hg_at := (((hg_hasDeriv z₀).1.add (hg_hasDeriv z₀).2).const_mul ((1 / 2 : ℝ) : ℂ))
    change HasDerivAt g (((1 / 2 : ℝ) : ℂ) * (μ₁ * z₀ * deriv h₁ z₀ + μ₂ * z₀ * deriv h₂ z₀)) z₀
      at hg_at
    rw [hg_at.deriv, ← (hg_hasDeriv z₀).1.deriv, ← (hg_hasDeriv z₀).2.deriv, hdg₁_val, hdg₂_val]
    push_cast
    ring
  rw [hdh, hdg, hdg_val, norm_one, norm_real,
    Real.norm_of_nonneg (mul_nonneg hr_pos.le hm_pos.le)] at hlt
  linarith

/-- **Sharp repair 1 of Proposition 1.1:** for any `f₁, f₂` in
`IsHarmonicRestrictedAnalytic δ α 0` and `t ∈ [0, 1]`, the convex combination
`f z = (1 - t) • f₁ z + t • f₂ z` is harmonic on `Metric.ball (0 : ℂ) 1`, has analytic part in
`IsKumarStarlike δ α`, and satisfies `deriv (harmonicCoanalyticPart f) 0 = 0`. -/
theorem isHarmonicRestrictedAnalytic_convex_analyticPart {δ α t : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : IsHarmonicRestrictedAnalytic δ α 0 f₁)
    (hf₂ : IsHarmonicRestrictedAnalytic δ α 0 f₂) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let f : ℂ → ℂ := fun z ↦ (1 - t) • f₁ z + t • f₂ z
    HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) ∧
      IsKumarStarlike δ α (harmonicAnalyticPart f) ∧
      deriv (harmonicCoanalyticPart f) 0 = 0 := by
  intro f
  obtain ⟨hh₁_kumar, hg₁_diff, hh₁0, hg₁0, hh₁d0, hg₁d0, _, _, hf₁_eq, _⟩ := hf₁.canonical_parts
  obtain ⟨hh₂_kumar, hg₂_diff, hh₂0, hg₂0, hh₂d0, hg₂d0, _, _, hf₂_eq, _⟩ := hf₂.canonical_parts
  let h₁ := harmonicAnalyticPart f₁
  let g₁ := harmonicCoanalyticPart f₁
  let h₂ := harmonicAnalyticPart f₂
  let g₂ := harmonicCoanalyticPart f₂
  let h : ℂ → ℂ := fun z ↦ ((1 - t : ℝ) : ℂ) * h₁ z + (t : ℂ) * h₂ z
  let g : ℂ → ℂ := fun z ↦ ((1 - t : ℝ) : ℂ) * g₁ z + (t : ℂ) * g₂ z
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    (hh₁_kumar.isNormalizedAnalytic.differentiableOn.const_mul _).add
      (hh₂_kumar.isNormalizedAnalytic.differentiableOn.const_mul _)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hg₁_diff.const_mul _).add (hg₂_diff.const_mul _)
  have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := fun z hz ↦ by
    simp only [f, Complex.real_smul, hf₁_eq z hz, hf₂_eq z hz, h, g, h₁, g₁, h₂, g₂, map_add,
      map_mul, Complex.conj_ofReal]
    ring
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := fun z hz ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ hf_eq w hw)).mpr
      (harmonicOnNhd_add_conj_of_analyticOnNhd (hh_diff.analyticOnNhd isOpen_ball)
        (hg_diff.analyticOnNhd isOpen_ball) z hz)
  have hg0 : g 0 = 0 := by simp [g, g₁, g₂, hg₁0, hg₂0]
  obtain ⟨heq_h, heq_g⟩ := harmonicAnalyticPart_eqOn_of_add_conj hh_diff hg_diff hg0 hf_eq
  have hdg0 : deriv (harmonicCoanalyticPart f) 0 = 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [(heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    have hd₁ : HasDerivAt g₁ 0 0 := by
      have hd := (hg₁_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      simpa [norm_eq_zero.mp hg₁d0] using hd
    have hd₂ : HasDerivAt g₂ 0 0 := by
      have hd := (hg₂_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      simpa [norm_eq_zero.mp hg₂d0] using hd
    have hdg_at : HasDerivAt g 0 0 :=
      ((hd₁.const_mul ((1 - t : ℝ) : ℂ)).fun_add (hd₂.const_mul (t : ℂ))).congr_deriv
        (by simp)
    exact hdg_at.deriv
  have hh_norm : IsNormalizedAnalytic h := by
    rw [← isNormalizedHolomorphicOn_ball_iff]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hd₁ : HasDerivAt h₁ 1 0 := by
      have hd := (hh₁_kumar.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
      simpa [hh₁d0] using hd
    have hd₂ : HasDerivAt h₂ 1 0 := by
      have hd := (hh₂_kumar.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
      simpa [hh₂d0] using hd
    have hdh_at : HasDerivAt h 1 0 := by
      refine ((hd₁.const_mul ((1 - t : ℝ) : ℂ)).fun_add (hd₂.const_mul (t : ℂ))).congr_deriv ?_
      push_cast
      ring
    exact ⟨hh_diff, by simp [h, h₁, h₂, hh₁0, hh₂0], hdh_at.deriv⟩
  have htc : ∀ n : ℕ, taylorCoeffZero h n =
      ((1 - t : ℝ) : ℂ) * taylorCoeffZero h₁ n + (t : ℂ) * taylorCoeffZero h₂ n := fun n ↦ by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (f := h)
      (a := fun k ↦ ((1 - t : ℝ) : ℂ) * taylorCoeffZero h₁ k +
        (t : ℂ) * taylorCoeffZero h₂ k) (fun z hz ↦ ?_) n
    have hs₁ := (hasSum_taylorCoeffZero_mul_pow
      hh₁_kumar.isNormalizedAnalytic.differentiableOn hz).mul_left ((1 - t : ℝ) : ℂ)
    have hs₂ := (hasSum_taylorCoeffZero_mul_pow
      hh₂_kumar.isNormalizedAnalytic.differentiableOn hz).mul_left (t : ℂ)
    exact (hs₁.add hs₂).congr_fun fun m ↦ by ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht0 : 0 ≤ t := ht.1
  have hwt_nn : ∀ m : ℕ,
      0 ≤ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦
    mul_nonneg (kumarStarlikeWeight_pos hh₁_kumar.alpha_lt_one (by omega)).le (norm_nonneg _)
  have hle : ∀ m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ ≤
      (1 - t) * (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h₁ (m + 2)‖) +
        t * (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h₂ (m + 2)‖) := fun m ↦ by
    have htri : ‖taylorCoeffZero h (m + 2)‖ ≤
        (1 - t) * ‖taylorCoeffZero h₁ (m + 2)‖ + t * ‖taylorCoeffZero h₂ (m + 2)‖ := by
      rw [htc (m + 2)]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h1t,
        norm_real, Real.norm_of_nonneg ht0]
    have hw_pos := kumarStarlikeWeight_pos (δ := δ) hh₁_kumar.alpha_lt_one (by omega : 2 ≤ m + 2)
    exact (mul_le_mul_of_nonneg_left htri hw_pos.le).trans_eq (by ring)
  have hrhs1 := hh₁_kumar.summable.mul_left (1 - t)
  have hrhs2 := hh₂_kumar.summable.mul_left t
  have hsum_h : Summable (fun m : ℕ ↦
      kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) :=
    Summable.of_nonneg_of_le hwt_nn hle (hrhs1.add hrhs2)
  have htsum_h :
      (∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1 := by
    have h1 := Summable.tsum_le_tsum hle hsum_h (hrhs1.add hrhs2)
    rw [hrhs1.tsum_add hrhs2, tsum_mul_left, tsum_mul_left] at h1
    nlinarith [hh₁_kumar.tsum_le_one, hh₂_kumar.tsum_le_one]
  have hh_kumar : IsKumarStarlike δ α h :=
    ⟨hh₁_kumar.alpha_nonneg, hh₁_kumar.alpha_lt_one, hh_norm, hsum_h, htsum_h⟩
  exact ⟨hf_harm, hh_kumar.congr heq_h.symm, hdg0⟩

/-- **Sharp repair 2 of Proposition 1.1:** if `f₁, f₂` belong to
`IsHarmonicRestrictedAnalytic δ α 0` and their convex combination
`fun z ↦ (1 - t) • f₁ z + t • f₂ z` (`t ∈ [0, 1]`) is sense-preserving on
`Metric.ball (0 : ℂ) 1`, then it belongs to `IsHarmonicRestrictedAnalytic δ α 0`. -/
theorem isHarmonicRestrictedAnalytic_convex_of_sensePreserving {δ α t : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : IsHarmonicRestrictedAnalytic δ α 0 f₁)
    (hf₂ : IsHarmonicRestrictedAnalytic δ α 0 f₂) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hsense :
      IsSensePreservingOn (fun z ↦ (1 - t) • f₁ z + t • f₂ z) (Metric.ball (0 : ℂ) 1)) :
    IsHarmonicRestrictedAnalytic δ α 0 (fun z ↦ (1 - t) • f₁ z + t • f₂ z) := by
  obtain ⟨hf_harm, hh_kumar, hdg0⟩ :=
    isHarmonicRestrictedAnalytic_convex_analyticPart hf₁ hf₂ ht
  exact ⟨hf₁.1, hf₁.2.1, le_rfl, zero_lt_one, ⟨hf_harm, hsense⟩, hh_kumar,
    by rw [hdg0, norm_zero]⟩

/-- **Sharp repair 3 of Proposition 1.1:** along any fiber where `f₁` and `f₂`
share the same analytic part on `Metric.ball (0 : ℂ) 1`, `IsHarmonicRestrictedAnalytic δ α 0` is
unconditionally convex. -/
theorem isHarmonicRestrictedAnalytic_convex_of_eqOn_analyticPart {δ α t : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : IsHarmonicRestrictedAnalytic δ α 0 f₁)
    (hf₂ : IsHarmonicRestrictedAnalytic δ α 0 f₂) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (heq :
      Set.EqOn (harmonicAnalyticPart f₁) (harmonicAnalyticPart f₂) (Metric.ball (0 : ℂ) 1)) :
    IsHarmonicRestrictedAnalytic δ α 0 (fun z ↦ (1 - t) • f₁ z + t • f₂ z) := by
  obtain ⟨hh₁_kumar, hg₁_diff, _, _, _, _, _, _, hf₁_eq, hlt₁⟩ := hf₁.canonical_parts
  obtain ⟨_, hg₂_diff, _, _, _, _, _, _, hf₂_eq, hlt₂⟩ := hf₂.canonical_parts
  let h := harmonicAnalyticPart f₁
  let g₁ := harmonicCoanalyticPart f₁
  let g₂ := harmonicCoanalyticPart f₂
  let g : ℂ → ℂ := fun z ↦ ((1 - t : ℝ) : ℂ) * g₁ z + (t : ℂ) * g₂ z
  let f : ℂ → ℂ := fun z ↦ (1 - t) • f₁ z + t • f₂ z
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    hh₁_kumar.isNormalizedAnalytic.differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hg₁_diff.const_mul _).add (hg₂_diff.const_mul _)
  have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := fun z hz ↦ by
    simp only [f, Complex.real_smul, hf₁_eq z hz, hf₂_eq z hz, ← heq hz, h, g, g₁, g₂, map_add,
      map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hsense_sum : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball 0 1) := by
    refine (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hh_diff.differentiableAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ hg_diff.differentiableAt (isOpen_ball.mem_nhds hz))).mpr fun z hz ↦ ?_
    have hdg₁_at : HasDerivAt g₁ (deriv g₁ z) z :=
      (hg₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg₂_at : HasDerivAt g₂ (deriv g₂ z) z :=
      (hg₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg_at : HasDerivAt g (((1 - t : ℝ) : ℂ) * deriv g₁ z + (t : ℂ) * deriv g₂ z) z :=
      (hdg₁_at.const_mul _).fun_add (hdg₂_at.const_mul _)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht0 : 0 ≤ t := ht.1
    have htri : ‖deriv g z‖ ≤ (1 - t) * ‖deriv g₁ z‖ + t * ‖deriv g₂ z‖ := by
      rw [hdg_at.deriv]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h1t,
        norm_real, Real.norm_of_nonneg ht0]
    have hlt2' : ‖deriv g₂ z‖ < ‖deriv h z‖ := by
      have hdh_eq : deriv (harmonicAnalyticPart f₂) z = deriv h z :=
        (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
      simpa [h, g₂, hdh_eq] using hlt₂ z hz
    have hlt1' : ‖deriv g₁ z‖ < ‖deriv h z‖ := hlt₁ z hz
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · have ha : (1 - t) * ‖deriv g₁ z‖ ≤ (1 - t) * ‖deriv h z‖ :=
        mul_le_mul_of_nonneg_left hlt1'.le h1t
      have hb : t * ‖deriv g₂ z‖ < t * ‖deriv h z‖ :=
        mul_lt_mul_of_pos_left hlt2' ht_pos
      linarith
  have hsense : IsSensePreservingOn f (ball 0 1) := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hf_eq w hw
    rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
    exact hsense_sum z hz
  exact isHarmonicRestrictedAnalytic_convex_of_sensePreserving hf₁ hf₂ ht hsense

end Proposition1_1

/-! ### 3. Literal disproofs for Theorem 2.4 (Eq. (2.17)) -/

section AreaDisproofs

/-- Literal lower integrand printed in Theorem 2.4 (Eq. (2.17), lines 365 and 378), which
squares `(2 - α) * 2^(δ - 1)` inside the numerator difference. -/
noncomputable def areaLiteralLowerIntegrand (δ α β r : ℝ) : ℝ :=
  r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) - r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
    (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2)

/-- Function-level unfolding lemma for `areaLiteralLowerIntegrand`. -/
lemma areaLiteralLowerIntegrand_def (δ α β : ℝ) :
    areaLiteralLowerIntegrand δ α β = fun r ↦
      r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) - r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2) := by rfl

/-- Pointwise evaluation lemma for `areaLiteralLowerIntegrand`. -/
@[simp, grind =]
lemma areaLiteralLowerIntegrand_apply (δ α β r : ℝ) :
    areaLiteralLowerIntegrand δ α β r =
      r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) - r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2) := by rfl

/-- Literal upper integrand printed in Theorem 2.4 (Eq. (2.17), lines 366 and 384), which
squares `(2 - α) * 2^(δ - 1)` inside the numerator sum. -/
noncomputable def areaLiteralUpperIntegrand (δ α β r : ℝ) : ℝ :=
  r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) + r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
    (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2)

/-- Function-level unfolding lemma for `areaLiteralUpperIntegrand`. -/
lemma areaLiteralUpperIntegrand_def (δ α β : ℝ) :
    areaLiteralUpperIntegrand δ α β = fun r ↦
      r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2) := by rfl

/-- Pointwise evaluation lemma for `areaLiteralUpperIntegrand`. -/
@[simp, grind =]
lemma areaLiteralUpperIntegrand_apply (δ α β r : ℝ) :
    areaLiteralUpperIntegrand δ α β r =
      r * ((((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2) := by rfl

private lemma integral_complexJacobian_id :
    (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian id z) = Real.pi := by
  have hid := isHarmonicRestrictedAnalytic_id 1 le_rfl zero_lt_one
  rw [hid.area_eq_polar (by norm_num : (0 : ℝ) ≤ 1)]
  have hjac : ∀ z : ℂ, Complex.complexJacobian id z = 1 := fun z ↦ by
    rw [complexJacobian_apply, planarWirtingerDeriv_id', planarWirtingerDerivBar_id']
    norm_num
  have hinner : ∀ r : ℝ,
      (∫ θ in -Real.pi..Real.pi, Complex.complexJacobian id (circleMap 0 r θ)) =
        2 * Real.pi := fun r ↦ by
    simp only [hjac, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [hinner]
  have hcont : Continuous fun r : ℝ ↦ r * (2 * Real.pi) := continuous_id.mul continuous_const
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.pi) (x * (2 * Real.pi)) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).mul_const Real.pi).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  ring

/-- **Literal disproof of the left-hand side of Eq. (2.17) (lines 365 and 378):**
at `(δ, α, β) = (1, 0, 0)`, the identity map belongs to `IsHarmonicRestrictedAnalytic 1 0 0` and
has area `π`, whereas `2π * ∫ r in 0..1, areaLiteralLowerIntegrand 1 0 0 r = (181 / 120) * π > π`.
-/
theorem not_Veq10a_lhs :
    IsHarmonicRestrictedAnalytic 1 0 0 id ∧
      (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian id z) = Real.pi ∧
      Real.pi < 2 * Real.pi * ∫ r in (0 : ℝ)..1, areaLiteralLowerIntegrand 1 0 0 r := by
  refine ⟨isHarmonicRestrictedAnalytic_id 1 le_rfl zero_lt_one, integral_complexJacobian_id, ?_⟩
  let P : ℝ → ℝ := fun r ↦
    (16 * r - 8 * r ^ 2 - 15 * r ^ 3 + 8 * r ^ 4 - r ^ 5) / 4
  let G : ℝ → ℝ := fun r ↦
    (8 * r ^ 2 - (8 / 3 : ℝ) * r ^ 3 - (15 / 4 : ℝ) * r ^ 4 +
      (8 / 5 : ℝ) * r ^ 5 - (1 / 6 : ℝ) * r ^ 6) / 4
  have hP_eq : areaLiteralLowerIntegrand 1 0 0 = P := by
    ext r
    simp [areaLiteralLowerIntegrand_apply, P]
    ring
  have hP_cont : Continuous P := by
    dsimp only [P]
    continuity
  have hG_deriv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (P r) r := fun r _ ↦ by
    have h2 := (hasDerivAt_pow 2 r).const_mul (8 : ℝ)
    have h3 := (hasDerivAt_pow 3 r).const_mul (8 / 3 : ℝ)
    have h4 := (hasDerivAt_pow 4 r).const_mul (15 / 4 : ℝ)
    have h5 := (hasDerivAt_pow 5 r).const_mul (8 / 5 : ℝ)
    have h6 := (hasDerivAt_pow 6 r).const_mul (1 / 6 : ℝ)
    refine (((((h2.fun_sub h3).fun_sub h4).fun_add h5).fun_sub h6).div_const 4).congr_deriv ?_
    dsimp only [P]
    ring
  have hint : ∫ r in (0 : ℝ)..1, areaLiteralLowerIntegrand 1 0 0 r = 181 / 240 := by
    rw [hP_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hP_cont.intervalIntegrable 0 1)]
    dsimp only [G]
    norm_num
  rw [hint]
  nlinarith [Real.pi_pos]

/-- **Literal disproof of the right-hand side of Eq. (2.17) (lines 366 and 384):**
at `(δ, α, β) = (0, 1 / 2, 0)`, the identity map belongs to
`IsHarmonicRestrictedAnalytic 0 (1 / 2) 0` and has area `π`, whereas
`2π * ∫ r in 0..1, areaLiteralUpperIntegrand 0 (1 / 2) 0 r = (2687 / 4320) * π < π`. -/
theorem not_Veq10a_rhs :
    IsHarmonicRestrictedAnalytic 0 (1 / 2) 0 id ∧
      (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian id z) = Real.pi ∧
      2 * Real.pi * ∫ r in (0 : ℝ)..1, areaLiteralUpperIntegrand 0 (1 / 2) 0 r < Real.pi := by
  refine ⟨isHarmonicRestrictedAnalytic_id 0 (by norm_num) (by norm_num),
    integral_complexJacobian_id, ?_⟩
  let P : ℝ → ℝ := fun r ↦
    (9 / 16 : ℝ) * r + r ^ 2 - (17 / 144 : ℝ) * r ^ 3 - r ^ 4 - (4 / 9 : ℝ) * r ^ 5
  let G : ℝ → ℝ := fun r ↦
    (9 / 32 : ℝ) * r ^ 2 + (1 / 3 : ℝ) * r ^ 3 - (17 / 576 : ℝ) * r ^ 4 -
      (1 / 5 : ℝ) * r ^ 5 - (2 / 27 : ℝ) * r ^ 6
  have hP_eq : areaLiteralUpperIntegrand 0 (1 / 2) 0 = P := by
    ext r
    simp [areaLiteralUpperIntegrand_apply, P]
    ring
  have hP_cont : Continuous P := by
    dsimp only [P]
    continuity
  have hG_deriv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (P r) r := fun r _ ↦ by
    have h2 := (hasDerivAt_pow 2 r).const_mul (9 / 32 : ℝ)
    have h3 := (hasDerivAt_pow 3 r).const_mul (1 / 3 : ℝ)
    have h4 := (hasDerivAt_pow 4 r).const_mul (17 / 576 : ℝ)
    have h5 := (hasDerivAt_pow 5 r).const_mul (1 / 5 : ℝ)
    have h6 := (hasDerivAt_pow 6 r).const_mul (2 / 27 : ℝ)
    refine (((((h2.fun_add h3).fun_sub h4).fun_sub h5).fun_sub h6)).congr_deriv ?_
    dsimp only [P]
    ring
  have hint : ∫ r in (0 : ℝ)..1, areaLiteralUpperIntegrand 0 (1 / 2) 0 r = 2687 / 8640 := by
    rw [hP_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hP_cont.intervalIntegrable 0 1)]
    dsimp only [G]
    norm_num
  rw [hint]
  nlinarith [Real.pi_pos]

/-- **Necessity of the dilatation lower-bound cutoff in Theorem 2.4:**
even after repairing the squared-factor error in the numerator (`areaUpperIntegrandCond`), the
unconditional upper bound without `max 0 ((β - r) / (1 - β * r))` still fails: at
`(δ, α, β) = (2, 0, 0)`, `id ∈ IsHarmonicRestrictedAnalytic 2 0 0` has area `π`, whereas
`2π * ∫ r in 0..1, areaUpperIntegrandCond 2 0 0 r = (103 / 160) * π < π`. -/
theorem not_Veq10a_repaired_rhs_without_dilatation_lower :
    IsHarmonicRestrictedAnalytic 2 0 0 id ∧
      (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian id z) = Real.pi ∧
      2 * Real.pi * ∫ r in (0 : ℝ)..1, areaUpperIntegrandCond 2 0 0 r < Real.pi := by
  refine ⟨isHarmonicRestrictedAnalytic_id 2 le_rfl zero_lt_one, integral_complexJacobian_id, ?_⟩
  let P : ℝ → ℝ := fun r ↦
    (16 * r + 8 * r ^ 2 - 15 * r ^ 3 - 8 * r ^ 4 - r ^ 5) / 16
  let G : ℝ → ℝ := fun r ↦
    (8 * r ^ 2 + (8 / 3 : ℝ) * r ^ 3 - (15 / 4 : ℝ) * r ^ 4 -
      (8 / 5 : ℝ) * r ^ 5 - (1 / 6 : ℝ) * r ^ 6) / 16
  have hrpow1 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  have hrpow2 : (2 : ℝ) ^ (2 * ((2 : ℝ) - 1)) = 4 := by
    rw [show (2 : ℝ) * (2 - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hP_eq : areaUpperIntegrandCond 2 0 0 = P := by
    ext r
    simp [areaUpperIntegrandCond_apply, hrpow1, hrpow2, P]
    ring
  have hP_cont : Continuous P := by
    dsimp only [P]
    continuity
  have hG_deriv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (P r) r := fun r _ ↦ by
    have h2 := (hasDerivAt_pow 2 r).const_mul (8 : ℝ)
    have h3 := (hasDerivAt_pow 3 r).const_mul (8 / 3 : ℝ)
    have h4 := (hasDerivAt_pow 4 r).const_mul (15 / 4 : ℝ)
    have h5 := (hasDerivAt_pow 5 r).const_mul (8 / 5 : ℝ)
    have h6 := (hasDerivAt_pow 6 r).const_mul (1 / 6 : ℝ)
    refine (((((h2.fun_add h3).fun_sub h4).fun_sub h5).fun_sub h6).div_const 16).congr_deriv ?_
    dsimp only [P]
    ring
  have hint : ∫ r in (0 : ℝ)..1, areaUpperIntegrandCond 2 0 0 r = 103 / 320 := by
    rw [hP_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hP_cont.intervalIntegrable 0 1)]
    dsimp only [G]
    norm_num
  rw [hint]
  nlinarith [Real.pi_pos]

end AreaDisproofs

end Papers.arxiv_1809_05251
