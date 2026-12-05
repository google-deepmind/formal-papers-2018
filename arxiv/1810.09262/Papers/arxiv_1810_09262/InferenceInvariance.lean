module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven A. Frank, "The Price equation
   program: simple invariances unify population dynamics, thermodynamics, probability,
   information and inference", arXiv:1810.09262 (v3), https://arxiv.org/abs/1810.09262, DOI:
   https://doi.org/10.3390/e20120978. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09262.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_1810_09262.InformationAction

/-!
# Sufficiency, Bayesian Inference as a Force, and Affine Scale Invariance

This module formalizes Sections *Invariance and sufficiency*, *Inference: data as a force*,
*Invariance and probability*, and Appendix A of Steven A. Frank's *The Price equation program*
(`arXiv:1810.09262v3`, *Entropy* 20:978, 2018) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1810_09262.conserved_mean_iff_dotProduct_delta_eq_zero`: characterization of
  invariant expectation fibers under property-preserving frequency changes.
- `Papers.arxiv_1810_09262.popMean_normLikelihood_eq_one`,
  `Papers.arxiv_1810_09262.bayes_posterior_is_prob_dist`,
  `Papers.arxiv_1810_09262.bayes_fitness_and_excess`,
  `Papers.arxiv_1810_09262.bayes_information_gain_eq_jeffreys`,
  `Papers.arxiv_1810_09262.bayes_data_work_eq_unitary_norm_sq`,
  `Papers.arxiv_1810_09262.bayes_canonical_price_equation`: Bayesian updating
  $q'_\theta = q_\theta L_\theta$ as Price dynamics driven by the normalized likelihood force
  $\mathbf{L}$, including information gain $\Delta\mathbf{q} \cdot \log\mathbf{L} =
  \mathcal{J}(\mathbf{q}', \mathbf{q})$, unitary work $\Delta\mathbf{q} \cdot \mathbf{L} =
  \|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\|^2$, and $\Delta\bar{\mathbf{L}} = 0$.
- `Papers.arxiv_1810_09262.exponential_affine_parameter_invariance`,
  `Papers.arxiv_1810_09262.shift_conservation_total_probability`,
  `Papers.arxiv_1810_09262.shift_conservation_norm_const`,
  `Papers.arxiv_1810_09262.shift_invariance_kappa_of_const_ratio`,
  `Papers.arxiv_1810_09262.shift_invariance_implies_exponential`,
  `Papers.arxiv_1810_09262.exp_density_integral_Ioi`,
  `Papers.arxiv_1810_09262.exp_density_shift_conservation_Ioi`,
  `Papers.arxiv_1810_09262.exp_density_mean_Ioi`,
  `Papers.arxiv_1810_09262.exp_density_params_iff_integral_and_mean_Ioi`: shift-dependent
  total-probability conservation $\int_S k_a f(a + z)\,\mathrm{d}z = 1$, derivation of
  $\kappa(a) = k_0/k_a$ and of the ODE $f'(z) = -\lambda f(z)$ and exponential solution
  $f(z) = f(0)e^{-\lambda z}$ from shift invariance without external derivative assumptions
  on $\kappa$, plus instantiation on $(0, \infty)$ with $k_a = \lambda e^{\lambda a}$ and
  unique determination $k = \lambda = \bar{z}^{-1}$.
- `Papers.arxiv_1810_09262.canonicalScaleDensity`,
  `Papers.arxiv_1810_09262.canonicalScaleDensity_shift_invariant`,
  `Papers.arxiv_1810_09262.canonicalScaleDensity_log_eq_stretched_exp`: shift-invariant scale
  representation $q(z) = k e^{-\lambda e^{\beta w(z)}}$ and stretched-exponential reduction.

## Source correspondence

Steven A. Frank, *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018):

- Section *Invariance and sufficiency*: `conserved_mean_iff_dotProduct_delta_eq_zero`.
- Section *Inference: data as a force* (Eqs. (9), (37)–(40)): `popMean_normLikelihood_eq_one`,
  `bayes_posterior_is_prob_dist`, `bayes_fitness_and_excess`,
  `bayes_information_gain_eq_jeffreys`, `bayes_data_work_eq_unitary_norm_sq`,
  `bayes_canonical_price_equation`.
- Section *Invariance and probability* (Eqs. (41)–(44)) and Appendix A (*The universal law of
  generalization in psychology*): `exponential_affine_parameter_invariance`,
  `shift_conservation_total_probability`, `shift_conservation_norm_const`,
  `shift_invariance_kappa_of_const_ratio`, `shift_invariance_implies_exponential`,
  `exp_density_integral_Ioi`, `exp_density_shift_conservation_Ioi`, `exp_density_mean_Ioi`,
  `exp_density_params_iff_integral_and_mean_Ioi`, `canonicalScaleDensity`,
  `canonicalScaleDensity_shift_invariant`, `canonicalScaleDensity_log_eq_stretched_exp`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_1810_09262

section SufficiencyAndBayes

variable {ι : Type*} [Fintype ι]

/-- Invariant expectation fiber (Section *Invariance and sufficiency*): when property values
do not change ($\mathbf{z}' = \mathbf{z}$), the average value $\bar{z}$ is conserved if and only
if $\Delta\mathbf{q} \cdot \mathbf{z} = 0$. -/
theorem conserved_mean_iff_dotProduct_delta_eq_zero (q q' z : ι → ℝ) :
    popMean q' z = popMean q z ↔ delta q q' ⬝ᵥ z = 0 := by
  simp only [popMean_eq_sum, dotProduct, delta_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]

/-- Normalized Bayesian likelihood $\mathbf{L}$ has unit prior expectation
$\bar{\mathbf{L}} = \mathbf{q} \cdot \mathbf{L} = 1$ (Eq. (9)). -/
theorem popMean_normLikelihood_eq_one {q Ltilde : ι → ℝ} (hZ : q ⬝ᵥ Ltilde ≠ 0) :
    popMean q (normLikelihood q Ltilde) = 1 := by
  rw [popMean_eq_sum]
  simp_rw [normLikelihood_apply, mul_div_assoc', ← Finset.sum_div]
  change (q ⬝ᵥ Ltilde) / (q ⬝ᵥ Ltilde) = 1
  exact div_self hZ

/-- Bayesian posterior $q'_\theta = q_\theta L_\theta$ is a probability distribution
(Eq. (37)). -/
theorem bayes_posterior_is_prob_dist {q Ltilde : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hLtilde : ∀ θ, 0 ≤ Ltilde θ)
    (hZ : 0 < q ⬝ᵥ Ltilde) :
    ProbabilityTheory.IsProbDist (fun θ ↦ q θ * normLikelihood q Ltilde θ) := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · dsimp only
    rw [normLikelihood_apply]
    exact mul_nonneg (hq.nonneg θ) (div_nonneg (hLtilde θ) hZ.le)
  · simpa [popMean_eq_sum] using popMean_normLikelihood_eq_one hZ.ne'

/-- Under Bayesian updating $q'_\theta = q_\theta L_\theta$ with positive prior $q_\theta > 0$
and nonzero normalizing constant $\mathbf{q} \cdot \tilde{\mathbf{L}} \ne 0$, the normalized
likelihood satisfies $\bar{L} = 1$, relative fitness equals $\mathbf{w} = \mathbf{L}$, and
average excess equals $\mathbf{a} = \mathbf{L} - \mathbf{1}$. -/
theorem bayes_fitness_and_excess {q Ltilde : ι → ℝ} (hq_pos : ∀ θ, 0 < q θ)
    (hZ : q ⬝ᵥ Ltilde ≠ 0) :
    let q' := fun θ ↦ q θ * normLikelihood q Ltilde θ
    popMean q (normLikelihood q Ltilde) = 1 ∧
      relFitness q q' = normLikelihood q Ltilde ∧
      ∀ θ, relChange q q' θ = normLikelihood q Ltilde θ - 1 := by
  intro q'
  refine ⟨popMean_normLikelihood_eq_one hZ, ?_, fun θ ↦ ?_⟩
  · ext θ
    simp only [q', relFitness_apply, mul_div_cancel_left₀ _ (hq_pos θ).ne']
  · simp only [q', relChange_apply]
    field_simp [(hq_pos θ).ne']

/-- Log-likelihood correspondence $\mathbf{m} = \log(\mathbf{q}'/\mathbf{q}) = \log\mathbf{L}$
and Bayesian information gain $\Delta\mathbf{q} \cdot \log\mathbf{L} =
\mathcal{J}(\mathbf{q}', \mathbf{q})$ under positive prior and likelihood (Eqs. (38)–(39)). -/
theorem bayes_information_gain_eq_jeffreys {q Ltilde : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ θ, 0 < q θ)
    (hLtilde_pos : ∀ θ, 0 < Ltilde θ) :
    let q' := fun θ ↦ q θ * normLikelihood q Ltilde θ
    let L := normLikelihood q Ltilde
    (∀ θ, 0 < q' θ) ∧ (∀ θ, malthusParam q q' θ = Real.log (L θ)) ∧
      delta q q' ⬝ᵥ (fun θ ↦ Real.log (L θ)) = discreteJeffreysDiv q' q := by
  intro q' L
  have hZ : 0 < q ⬝ᵥ Ltilde := by
    obtain ⟨θ₀, -⟩ : ∃ θ₀ : ι, True := by
      by_contra hempty
      have : IsEmpty ι := ⟨fun θ ↦ hempty ⟨θ, trivial⟩⟩
      have h1 := hq.sum_eq_one
      simp at h1
    rw [dotProduct]
    refine Finset.sum_pos' (fun θ _ ↦ mul_nonneg (hq_pos θ).le (hLtilde_pos θ).le) ?_
    exact ⟨θ₀, Finset.mem_univ θ₀, mul_pos (hq_pos θ₀) (hLtilde_pos θ₀)⟩
  have hL_pos : ∀ θ, 0 < L θ := fun θ ↦ by
    simp only [L, normLikelihood_apply]
    exact div_pos (hLtilde_pos θ) hZ
  have hq'_pos : ∀ θ, 0 < q' θ := fun θ ↦ mul_pos (hq_pos θ) (hL_pos θ)
  have hm : ∀ θ, malthusParam q q' θ = Real.log (L θ) := fun θ ↦ by
    simp only [q', L, malthusParam_apply, mul_div_cancel_left₀ _ (hq_pos θ).ne']
  refine ⟨hq'_pos, hm, ?_⟩
  rw [← malthus_dotProduct_eq_jeffreys hq_pos hq'_pos, dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [hm θ]

/-- Unitary work of the data force $\Delta\mathbf{q} \cdot \mathbf{L} =
\|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\|^2$ (Section *Inference: data as a force*). -/
theorem bayes_data_work_eq_unitary_norm_sq {q Ltilde : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ θ, 0 < q θ) (hZ : q ⬝ᵥ Ltilde ≠ 0) :
    let q' := fun θ ↦ q θ * normLikelihood q Ltilde θ
    let L := normLikelihood q Ltilde
    delta q q' ⬝ᵥ L = euclidNorm (fun θ ↦ delta q q' θ / Real.sqrt (q θ)) ^ 2 := by
  intro q' L
  rw [euclidNorm_sq, dotProduct]
  have hmeanL : ∑ θ, q θ * (L θ - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq.sum_eq_one]
    have h1 : ∑ θ, q θ * L θ = 1 := by
      have hpop := popMean_normLikelihood_eq_one hZ
      rw [popMean_eq_sum] at hpop
      exact hpop
    linarith
  have hdiff : ∑ θ, delta q q' θ * L θ - ∑ θ, (delta q q' θ / Real.sqrt (q θ)) ^ 2 =
      ∑ θ, q θ * (L θ - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hdelta : delta q q' θ = q θ * (L θ - 1) := by
      simp only [q', delta_apply]; ring
    rw [hdelta, div_pow, Real.sq_sqrt (hq.nonneg θ)]
    have hqne : q θ ≠ 0 := (hq_pos θ).ne'
    field_simp [hqne]
    ring
  linarith

/-- Canonical Price equation for normalized likelihoods:
$\Delta\bar{\mathbf{L}} = \Delta\mathbf{q} \cdot \mathbf{L} +
\mathbf{q}' \cdot \Delta\mathbf{L} = 0$ (Eq. (40)). -/
theorem bayes_canonical_price_equation {q q' L L' : ι → ℝ}
    (hL : popMean q L = 1) (hL' : popMean q' L' = 1) :
    delta q q' ⬝ᵥ L + q' ⬝ᵥ delta L L' = 0 := by
  simp only [dotProduct, delta_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, q i * L i = 1 := by simpa [popMean_eq_sum] using hL
  have h2 : ∑ i, q' i * L' i = 1 := by simpa [popMean_eq_sum] using hL'
  have hcomm : ∑ i, q' i * L i = ∑ i, L i * q' i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

end SufficiencyAndBayes

section AffineAndScaleInvariance

/-- Affine transformation $z \mapsto a + b z$ preserves the exponential log-density form
$\log k - \lambda(a + b z) = \log k_a - \lambda_b z$ with $k_a = k e^{-a\lambda}$ and
$\lambda_b = b\lambda$ (Section *Invariance and probability*). -/
theorem exponential_affine_parameter_invariance {k : ℝ} (hk : 0 < k) (a b lam z : ℝ) :
    Real.log k - lam * (a + b * z) =
      Real.log (k * Real.exp (-a * lam)) - (b * lam) * z := by
  rw [Real.log_mul hk.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Conservation of total probability under shifts (Eq. (41)): on a measurable domain
$S \subseteq \mathbb{R}$, if $\int_S k_0 f(z)\,\mathrm{d}z = 1$ and the shift-dependent
normalizing constant $k_a$ satisfies the shift-invariance condition $k_a f(a + z) = k_0 f(z)$
on $S$ (Eq. (42)), then $\int_S k_a f(a + z)\,\mathrm{d}z = 1$. -/
theorem shift_conservation_total_probability {S : Set ℝ} (hS : MeasurableSet S)
    {f k : ℝ → ℝ} {k₀ : ℝ} (hnorm : ∫ z in S, k₀ * f z = 1) (a : ℝ)
    (hshift : ∀ z ∈ S, k a * f (a + z) = k₀ * f z) :
    ∫ z in S, k a * f (a + z) = 1 := by
  rw [MeasureTheory.setIntegral_congr_fun hS hshift, hnorm]

/-- Determination of the shift-dependent normalizing constant $k_a$ in Eq. (41): whenever
$\int_S f(a + z)\,\mathrm{d}z \ne 0$, conservation of total probability
$\int_S k_a f(a + z)\,\mathrm{d}z = 1$ holds if and only if
$k_a = \left(\int_S f(a + z)\,\mathrm{d}z\right)^{-1}$. -/
theorem shift_conservation_norm_const {S : Set ℝ} {f k : ℝ → ℝ} (a : ℝ)
    (hne : ∫ z in S, f (a + z) ≠ 0) :
    (∫ z in S, k a * f (a + z) = 1) ↔ k a = (∫ z in S, f (a + z))⁻¹ := by
  rw [MeasureTheory.integral_const_mul]
  constructor
  · exact fun h ↦ eq_inv_of_mul_eq_one_left h
  · intro hk
    rw [hk, inv_mul_cancel₀ hne]

/-- Shift-invariance ratio relation (Eq. (42)): from $k_a f(a + z) = k_0 f(z)$
with $k_a \ne 0$, it follows that $f(a + z) = (k_0 / k_a) f(z)$. -/
theorem shift_invariance_kappa_of_const_ratio {f : ℝ → ℝ} {k₀ : ℝ} {k : ℝ → ℝ}
    (hk : ∀ a, k a ≠ 0) (hbasic : ∀ a z, k a * f (a + z) = k₀ * f z) :
    ∀ a z, f (a + z) = (k₀ / k a) * f z := by
  intro a z
  have h := hbasic a z
  have hdiv : f (a + z) = (k₀ * f z) / k a := eq_div_of_mul_eq (hk a) (by linarith)
  rw [hdiv, div_mul_eq_mul_div]

/-- Shift invariance $f(a + z) = \kappa(a) f(z)$ (Eq. (42)) for a differentiable
nontrivial function ($\exists z_0, f(z_0) \ne 0$) automatically determines the decay rate
$\lambda = -f'(z_0)/f(z_0)$ with $\kappa'(0) = -\lambda$, yields the ODE
$f'(z) = -\lambda f(z)$, and proves $f(z) = f(0) e^{-\lambda z}$ (Eq. (43),
Appendix A universal law of generalization). -/
theorem shift_invariance_implies_exponential {f κ : ℝ → ℝ}
    (hf_shift : ∀ a z, f (a + z) = κ a * f z)
    (hf_diff : ∀ z, DifferentiableAt ℝ f z)
    (hf_ne : ∃ z₀, f z₀ ≠ 0) :
    ∃ lam : ℝ,
      HasDerivAt κ (-lam) 0 ∧
      (∀ z, HasDerivAt f (-lam * f z) z) ∧
      (∀ z, f z = f 0 * Real.exp (-lam * z)) := by
  obtain ⟨z₀, hz₀⟩ := hf_ne
  let lam : ℝ := -(deriv f z₀ / f z₀)
  have hκ_eq : κ = fun a ↦ f (a + z₀) / f z₀ := by
    ext a
    rw [hf_shift a z₀, mul_div_cancel_right₀ _ hz₀]
  have hf_at₀ : HasDerivAt f (deriv f z₀) (0 + z₀) := by simpa using (hf_diff z₀).hasDerivAt
  have hf_shift_d : HasDerivAt (fun a ↦ f (a + z₀)) (deriv f z₀) 0 := by
    simpa using hf_at₀.comp_add_const 0 z₀
  have hκ_deriv : HasDerivAt κ (-lam) 0 := by
    rw [hκ_eq]
    have hd := hf_shift_d.div_const (f z₀)
    simpa [lam] using hd
  have hf_ode : ∀ z, HasDerivAt f (-lam * f z) z := by
    intro z
    have hf_at : HasDerivAt f (deriv f z) (0 + z) := by simpa using (hf_diff z).hasDerivAt
    have h_lhs : HasDerivAt (fun a ↦ f (a + z)) (deriv f z) 0 := by
      simpa using hf_at.comp_add_const 0 z
    have h_rhs : HasDerivAt (fun a ↦ κ a * f z) (-lam * f z) 0 :=
      hκ_deriv.mul_const (f z)
    have heq_fn : (fun a ↦ f (a + z)) = fun a ↦ κ a * f z := funext fun a ↦ hf_shift a z
    rw [heq_fn] at h_lhs
    have hval : deriv f z = -lam * f z := h_lhs.unique h_rhs
    rw [← hval]
    exact (hf_diff z).hasDerivAt
  refine ⟨lam, hκ_deriv, hf_ode, fun z ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ f x * Real.exp (lam * x)
  have hg_deriv : ∀ x, HasDerivAt g 0 x := by
    intro x
    have hexp : HasDerivAt (fun x ↦ Real.exp (lam * x)) (lam * Real.exp (lam * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul lam).exp
    have hprod := (hf_ode x).mul hexp
    convert hprod using 1
    ring
  have hg_const : g z = g 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
      (fun x ↦ (hg_deriv x).deriv) z 0
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hg_const
  calc
    f z = (f z * Real.exp (lam * z)) * Real.exp (-lam * z) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = f 0 * Real.exp (-lam * z) := by rw [hg_const]

private lemma tendsto_neg_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun z : ℝ ↦ -Real.exp (-lam * z)) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun z : ℝ ↦ -lam * z) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
  simpa using (Real.tendsto_exp_atBot.comp hmul).neg

/-- Normalization of the continuous exponential density on $(0, \infty)$:
$\int_0^\infty \lambda e^{-\lambda z}\,\mathrm{d}z = 1$ for $\lambda > 0$ (Eq. (43)). -/
theorem exp_density_integral_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ z in Set.Ioi (0 : ℝ), lam * Real.exp (-lam * z) = 1 := by
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x)) (lam * Real.exp (-lam * z)) z := by
    intro z _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-lam)).exp
    convert hexp.neg using 1
    ring
  have hint : MeasureTheory.IntegrableOn (fun z : ℝ ↦ lam * Real.exp (-lam * z)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun z _ ↦ mul_nonneg hlam.le (Real.exp_nonneg _)) (tendsto_neg_exp_neg_mul hlam)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    (tendsto_neg_exp_neg_mul hlam)]
  simp

/-- Instantiation of Eqs. (41)–(42) on $(0, \infty)$ for the exponential density
$f(z) = e^{-\lambda z}$ ($\lambda > 0$): with shift-dependent normalizing constant
$k_a = \lambda e^{\lambda a}$, both $k_a f(a + z) = \lambda e^{-\lambda z}$ and
$\int_0^\infty k_a f(a + z)\,\mathrm{d}z = 1$ hold for every shift $a \in \mathbb{R}$. -/
theorem exp_density_shift_conservation_Ioi {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    (∀ z, (lam * Real.exp (lam * a)) * Real.exp (-lam * (a + z)) =
      lam * Real.exp (-lam * z)) ∧
    ∫ z in Set.Ioi (0 : ℝ), (lam * Real.exp (lam * a)) * Real.exp (-lam * (a + z)) = 1 := by
  have hpt : ∀ z, (lam * Real.exp (lam * a)) * Real.exp (-lam * (a + z)) =
      lam * Real.exp (-lam * z) := by
    intro z
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  exact ⟨hpt, shift_conservation_total_probability (k := fun t ↦ lam * Real.exp (lam * t))
    measurableSet_Ioi (exp_density_integral_Ioi hlam) a (fun z _ ↦ hpt z)⟩

private lemma tendsto_linear_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun z : ℝ ↦ -(z + lam⁻¹) * Real.exp (-lam * z)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hscale : Filter.Tendsto (fun z : ℝ ↦ lam * z) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hlam
  have h2 : Filter.Tendsto (fun z : ℝ ↦ -(lam⁻¹ * ((lam * z) * Real.exp (-(lam * z)))))
      Filter.atTop (nhds 0) := by
    simpa using ((h1.comp hscale).const_mul lam⁻¹).neg
  have h3 := (tendsto_neg_exp_neg_mul hlam).const_mul lam⁻¹
  rw [mul_zero] at h3
  have hsum := h2.add h3
  rw [zero_add] at hsum
  refine hsum.congr fun z ↦ ?_
  have hne : lam ≠ 0 := hlam.ne'
  have hneg : -(lam * z) = -lam * z := by ring
  rw [hneg]
  field_simp [hne]
  ring

/-- Mean of the continuous exponential density on $(0, \infty)$:
$\int_0^\infty z (\lambda e^{-\lambda z})\,\mathrm{d}z = \lambda^{-1}$ for $\lambda > 0$
(Eq. (43)). -/
theorem exp_density_mean_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ z in Set.Ioi (0 : ℝ), z * (lam * Real.exp (-lam * z)) = lam⁻¹ := by
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(x + lam⁻¹) * Real.exp (-lam * x))
        (z * (lam * Real.exp (-lam * z))) z := by
    intro z _
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x + lam⁻¹)) (-1) z := by
      convert ((hasDerivAt_id z).add_const lam⁻¹).neg using 1
      ext x
      simp
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-lam)).exp
    convert hlin.mul hexp using 1
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
    ring
  have hint : MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z * (lam * Real.exp (-lam * z))) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun z hz ↦ mul_nonneg (le_of_lt hz) (mul_nonneg hlam.le (Real.exp_nonneg _)))
      (tendsto_linear_exp_neg_mul hlam)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    (tendsto_linear_exp_neg_mul hlam)]
  simp

/-- Unique parameter determination on $(0, \infty)$ (Eq. (43)):
for $\lambda > 0$ and $\bar{z} \in \mathbb{R}$, total probability
$\int_0^\infty k e^{-\lambda z}\,\mathrm{d}z = 1$ and mean
$\int_0^\infty z (k e^{-\lambda z})\,\mathrm{d}z = \bar{z}$ hold if and only if
$k = \lambda$ and $\lambda = \bar{z}^{-1}$ (which in particular forces $\bar{z} > 0$). -/
theorem exp_density_params_iff_integral_and_mean_Ioi {k lam : ℝ} (zbar : ℝ)
    (hlam : 0 < lam) :
    ((∫ z in Set.Ioi (0 : ℝ), k * Real.exp (-lam * z) = 1) ∧
      (∫ z in Set.Ioi (0 : ℝ), z * (k * Real.exp (-lam * z)) = zbar)) ↔
      (k = lam ∧ lam = zbar⁻¹) := by
  have hint_eq : ∫ z in Set.Ioi (0 : ℝ), k * Real.exp (-lam * z) = k / lam := by
    have hfn : (fun z : ℝ ↦ k * Real.exp (-lam * z)) =
        fun z ↦ (k / lam) * (lam * Real.exp (-lam * z)) := by
      ext z
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
    rw [hfn, MeasureTheory.integral_const_mul, exp_density_integral_Ioi hlam, mul_one]
  have hmean_eq : ∫ z in Set.Ioi (0 : ℝ), z * (k * Real.exp (-lam * z)) = (k / lam) * lam⁻¹ := by
    have hfn : (fun z : ℝ ↦ z * (k * Real.exp (-lam * z))) =
        fun z ↦ (k / lam) * (z * (lam * Real.exp (-lam * z))) := by
      ext z
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
    rw [hfn, MeasureTheory.integral_const_mul, exp_density_mean_Ioi hlam]
  rw [hint_eq, hmean_eq]
  constructor
  · rintro ⟨hk_div, hmean_val⟩
    have hk_eq : k = lam := by
      rw [div_eq_one_iff_eq hlam.ne'] at hk_div
      exact hk_div
    rw [hk_div, one_mul] at hmean_val
    have hlam_eq : lam = zbar⁻¹ := by
      have h := congrArg (·⁻¹) hmean_val
      simpa using h
    exact ⟨hk_eq, hlam_eq⟩
  · rintro ⟨rfl, hlam_eq⟩
    refine ⟨div_self hlam.ne', ?_⟩
    rw [div_self hlam.ne', one_mul, hlam_eq, inv_inv]

/-- Canonical continuous probability density $q(z) = k e^{-\lambda e^{\beta w(z)}}$ expressed
in terms of a shift-invariant scale $w(z)$ (Eq. (44)). -/
noncomputable def canonicalScaleDensity (w : ℝ → ℝ) (k lam beta z : ℝ) : ℝ :=
  k * Real.exp (-lam * Real.exp (beta * w z))

/-- Unfolding formula for `canonicalScaleDensity`. -/
lemma canonicalScaleDensity_def (w : ℝ → ℝ) (k lam beta z : ℝ) :
    canonicalScaleDensity w k lam beta z = k * Real.exp (-lam * Real.exp (beta * w z)) := by
  rw [canonicalScaleDensity]

/-- Shift invariance of `canonicalScaleDensity`: shifting the measurement scale
$w \mapsto \alpha + w$ absorbs into $\lambda \mapsto \lambda e^{\alpha\beta}$ (Eq. (44)). -/
theorem canonicalScaleDensity_shift_invariant (w : ℝ → ℝ) (α k lam beta z : ℝ) :
    canonicalScaleDensity (fun x ↦ α + w x) k lam beta z =
      canonicalScaleDensity w k (lam * Real.exp (α * beta)) beta z := by
  simp only [canonicalScaleDensity_def, mul_add, Real.exp_add]
  ring_nf

/-- Logarithmic scale $w(z) = \log z$ ($z > 0$) specializes `canonicalScaleDensity` to the
stretched exponential / Weibull form $k e^{-\lambda z^\beta}$ (Eq. (44)). -/
theorem canonicalScaleDensity_log_eq_stretched_exp (k lam beta : ℝ) {z : ℝ} (hz : 0 < z) :
    canonicalScaleDensity Real.log k lam beta z = k * Real.exp (-lam * z ^ beta) := by
  simp only [canonicalScaleDensity_def, Real.rpow_def_of_pos hz, mul_comm beta (Real.log z)]

end AffineAndScaleInvariance

end Papers.arxiv_1810_09262

end
