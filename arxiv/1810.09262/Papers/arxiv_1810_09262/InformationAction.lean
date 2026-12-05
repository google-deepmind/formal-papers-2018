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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1810_09262.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Information Theory, Extreme Action, and Maximum Entropy Production

This module formalizes Sections *Information theory*, *Extreme action*, *Entropy and
thermodynamics*, and *Entropy and statistical mechanics* of Steven A. Frank's *The Price equation
program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1810_09262.malthusParam_eq_log_relFitness`,
  `Papers.arxiv_1810_09262.eq_mul_exp_malthusParam`,
  `Papers.arxiv_1810_09262.malthus_dotProduct_eq_jeffreys`,
  `Papers.arxiv_1810_09262.discreteJeffreysDiv_nonneg`: Malthusian growth representation
  $q'_i = q_i e^{m_i}$ with $m_i = \log w_i$, and equivalence of the direct-force work
  $\Delta\mathbf{q} \cdot \mathbf{m}$ with Jeffreys divergence
  $\mathcal{J}(\mathbf{q}', \mathbf{q}) \ge 0$.
- `Papers.arxiv_1810_09262.small_change_jeffreys_tendsto_fisher`: quadratic small-change
  asymptotic $h^{-2}\mathcal{J}(\mathbf{q}(t_0+h), \mathbf{q}(t_0)) \to \mathcal{F}$ along
  differentiable curves on the positive probability simplex.
- `Papers.arxiv_1810_09262.linear_path_fisher_integral_eq_jeffreys`: exact path-integral
  identity $\int_0^1 \mathcal{F}(\mathbf{q}(t), \dot{\mathbf{q}}(t))\,\mathrm{d}t =
  \mathcal{J}(\mathbf{q}', \mathbf{q})$ along the linear simplex path.
- `Papers.arxiv_1810_09262.actionLagrangian`,
  `Papers.arxiv_1810_09262.extreme_action_stationary`,
  `Papers.arxiv_1810_09262.extreme_action_multipliers`,
  `Papers.arxiv_1810_09262.extreme_action_global_max`: Lagrangian stationarity and global
  Cauchy–Schwarz optimality yielding $\dot{q}_i = \kappa q_i(\phi_i - \bar{\phi})$ with
  $\xi = \bar{\phi}$ and $\kappa = C / \sigma_\phi$.
- `Papers.arxiv_1810_09262.hasDerivAt_discreteShannonEntropy`,
  `Papers.arxiv_1810_09262.work_log_force_split`,
  `Papers.arxiv_1810_09262.entropy_constraint_log_eq`,
  `Papers.arxiv_1810_09262.entropyLagrangian`,
  `Papers.arxiv_1810_09262.max_entropy_production_stationary`,
  `Papers.arxiv_1810_09262.max_entropy_constraint_multiplier`: differential entropy production
  $\mathrm{d}\mathcal{E} = -\dot{\mathbf{q}} \cdot \log\mathbf{q}$, log-force splitting,
  constraint equivalence $\dot{\mathbf{q}} \cdot \log\mathbf{q}' = -\lambda(\dot{\mathbf{q}}
  \cdot \mathbf{z}) = -\lambda B$, constrained entropy-production dynamics
  $\dot{q}_i = \kappa q_i(\mathcal{E}^*_i - \lambda z^*_i)$, and regression multiplier
  $\lambda = \beta_{\mathcal{E}z} - B / (\kappa \sigma_z^2)$.
- `Papers.arxiv_1810_09262.gibbs_boltzmann_equilibrium`,
  `Papers.arxiv_1810_09262.jaynes_max_entropy_le`,
  `Papers.arxiv_1810_09262.gaussian_max_entropy_of_variance_constraint`: Gibbs–Boltzmann
  exponential equilibrium, general Jaynesian maximum-entropy optimality, and Gaussian
  maximum-entropy optimality under a variance constraint $\mathbf{q}\cdot(\mathbf{z}-\mu)^2 =
  \sigma^2$.

## Source correspondence

Steven A. Frank, *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018):

- Section *Information theory* (Eqs. (5), (8), (26)–(28)): `malthusParam_eq_log_relFitness`,
  `eq_mul_exp_malthusParam`, `malthus_dotProduct_eq_jeffreys`, `discreteJeffreysDiv_nonneg`,
  `small_change_jeffreys_tendsto_fisher`, `linear_path_fisher_integral_eq_jeffreys`.
- Section *Extreme action* (Eqs. (6), (29)–(30)): `actionLagrangian`,
  `extreme_action_stationary`, `extreme_action_multipliers`, `extreme_action_global_max`.
- Section *Entropy and thermodynamics* (Eqs. (31)–(35)): `hasDerivAt_discreteShannonEntropy`,
  `work_log_force_split`, `entropy_constraint_log_eq`, `delta_log_eq_constraint_of_const_val`,
  `entropyLagrangian`, `entropyLagrangian_eq_actionLagrangian`,
  `max_entropy_production_stationary`, `max_entropy_constraint_multiplier`.
- Section *Entropy and statistical mechanics* (Eqs. (7), (36), Table 3):
  `gibbs_boltzmann_equilibrium`, `jaynes_max_entropy_le`,
  `gaussian_max_entropy_of_variance_constraint`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_1810_09262

section PointwiseMalthus

variable {ι : Type*}

/-- Malthusian parameter equals the logarithm of relative fitness (Eq. (27)):
$m_i = \log(q'_i / q_i) = \log w_i$. -/
theorem malthusParam_eq_log_relFitness (q q' : ι → ℝ) (i : ι) :
    malthusParam q q' i = Real.log (relFitness q q' i) := by
  rw [malthusParam_apply, relFitness_apply]

/-- Exponential growth representation via Malthusian parameter (Eq. (26)):
for positive frequencies $q_i, q'_i > 0$, $q'_i = q_i e^{m_i}$. -/
theorem eq_mul_exp_malthusParam {q q' : ι → ℝ} {i : ι} (hq : 0 < q i) (hq' : 0 < q' i) :
    q' i = q i * Real.exp (malthusParam q q' i) := by
  rw [malthusParam_apply, Real.exp_log (div_pos hq' hq), mul_div_cancel₀ _ hq.ne']

end PointwiseMalthus

section InformationTheory

variable {ι : Type*} [Fintype ι]

/-- Direct-force work with the Malthusian parameter $\mathbf{m} = \log(\mathbf{q}'/\mathbf{q})$
equals the Jeffreys divergence $\mathcal{J}(\mathbf{q}', \mathbf{q}) =
D_{\mathrm{KL}}(\mathbf{q}' \Vert \mathbf{q}) + D_{\mathrm{KL}}(\mathbf{q} \Vert \mathbf{q}')$
on strictly positive frequency vectors (Eq. (28)). -/
theorem malthus_dotProduct_eq_jeffreys {q q' : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i) :
    delta q q' ⬝ᵥ malthusParam q q' = discreteJeffreysDiv q' q := by
  rw [dotProduct, discreteJeffreysDiv_def,
    InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [delta_apply, malthusParam_apply,
    Real.log_div (hq i).ne' (hq' i).ne', Real.log_div (hq' i).ne' (hq i).ne']
  ring

/-- Nonnegativity of discrete Jeffreys divergence on strictly positive probability distributions.
-/
theorem discreteJeffreysDiv_nonneg {q q' : ι → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq'_pos : ∀ i, 0 < q' i)
    (hq_sum : ∑ i, q i = 1) (hq'_sum : ∑ i, q' i = 1) :
    0 ≤ discreteJeffreysDiv q' q := by
  rw [discreteJeffreysDiv_def]
  refine add_nonneg ?_ ?_
  · exact InformationTheory.discreteKLDiv_nonneg
      (fun i ↦ (hq'_pos i).le) (fun i ↦ (hq_pos i).le) hq'_sum hq_sum
      (fun i h0 ↦ absurd h0 (hq_pos i).ne')
  · exact InformationTheory.discreteKLDiv_nonneg
      (fun i ↦ (hq_pos i).le) (fun i ↦ (hq'_pos i).le) hq_sum hq'_sum
      (fun i h0 ↦ absurd h0 (hq'_pos i).ne')

private lemma tendsto_finset_sum_real {α : Type*} {l : Filter ℝ}
    (s : Finset α) {f : α → ℝ → ℝ} {a : α → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun h ↦ ∑ i ∈ s, f i h) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_coord_jeffreys_div_sq {f : ℝ → ℝ} {p₀ v t₀ : ℝ}
    (hp₀ : 0 < p₀) (hf : HasDerivAt f v t₀) (hf0 : f t₀ = p₀) :
    Filter.Tendsto
      (fun h ↦ h⁻¹ ^ 2 * ((f (t₀ + h) - f t₀) * Real.log (f (t₀ + h) / f t₀)))
      (nhdsWithin 0 {0}ᶜ) (nhds (v ^ 2 / p₀)) := by
  have hf_at : HasDerivAt f v (t₀ + 0) := by simpa using hf
  have hf_shift : HasDerivAt (fun h ↦ f (t₀ + h)) v 0 := by
    simpa using hf_at.comp_const_add t₀ 0
  have hslope_f : Filter.Tendsto (fun h ↦ h⁻¹ * (f (t₀ + h) - f t₀))
      (nhdsWithin 0 {0}ᶜ) (nhds v) := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf_shift
  have hlog_deriv : HasDerivAt (fun h ↦ Real.log (f (t₀ + h))) (v / p₀) 0 := by
    have h0_ne : f (t₀ + 0) ≠ 0 := by simp [hf0, hp₀.ne']
    have hlog : HasDerivAt (Real.log ∘ fun h ↦ f (t₀ + h)) ((f (t₀ + 0))⁻¹ * v) 0 :=
      (Real.hasDerivAt_log h0_ne).comp 0 hf_shift
    simpa [Function.comp_def, hf0, div_eq_mul_inv, mul_comm] using hlog
  have hslope_log : Filter.Tendsto
      (fun h ↦ h⁻¹ * (Real.log (f (t₀ + h)) - Real.log (f t₀)))
      (nhdsWithin 0 {0}ᶜ) (nhds (v / p₀)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hlog_deriv
  have hcont : ContinuousAt (fun h ↦ f (t₀ + h)) 0 := hf_shift.continuousAt
  have hev_pos : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < f (t₀ + h) :=
    nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by simpa [hf0] using hp₀)))
  have hprod := hslope_f.mul hslope_log
  have hlim : v * (v / p₀) = v ^ 2 / p₀ := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_pos] with h hh
  have hp₀' : 0 < f t₀ := by rw [hf0]; exact hp₀
  rw [Real.log_div hh.ne' hp₀'.ne']
  ring

/-- Small-change asymptotic (Eqs. (5), (8)): along a differentiable curve $\mathbf{q}(t)$ on
the strictly positive probability simplex with velocity $\dot{\mathbf{q}} = \mathbf{q}'(t_0)$,
$h^{-2}\mathcal{J}(\mathbf{q}(t_0+h), \mathbf{q}(t_0)) \to \mathcal{F}(\mathbf{q}(t_0),
\dot{\mathbf{q}})$ as $h \to 0$. -/
theorem small_change_jeffreys_tendsto_fisher {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ}
    (hq_pos : ∀ i, 0 < q t₀ i)
    (hq_deriv : ∀ i, HasDerivAt (fun t ↦ q t i) (q' i) t₀) :
    Filter.Tendsto
      (fun h ↦ h⁻¹ ^ 2 * discreteJeffreysDiv (q (t₀ + h)) (q t₀))
      (nhdsWithin 0 {0}ᶜ) (nhds (discreteFisher (q t₀) q')) := by
  classical
  rw [discreteFisher_def]
  have hsum : Filter.Tendsto
      (fun h ↦ ∑ i, h⁻¹ ^ 2 * ((q (t₀ + h) i - q t₀ i) * Real.log (q (t₀ + h) i / q t₀ i)))
      (nhdsWithin 0 {0}ᶜ) (nhds (∑ i, q' i ^ 2 / q t₀ i)) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      tendsto_coord_jeffreys_div_sq (hq_pos i) (hq_deriv i) rfl
  refine hsum.congr' ?_
  have hcont_all : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ i, 0 < q (t₀ + h) i := by
    rw [Filter.eventually_all]
    intro i
    have hf_at : HasDerivAt (fun t ↦ q t i) (q' i) (t₀ + 0) := by simpa using hq_deriv i
    have hshift : HasDerivAt (fun h ↦ q (t₀ + h) i) (q' i) 0 := by
      simpa using hf_at.comp_const_add t₀ 0
    have hmem : Set.Ioi 0 ∈ nhds (q (t₀ + 0) i) := Ioi_mem_nhds (by simpa using hq_pos i)
    exact nhdsWithin_le_nhds (hshift.continuousAt.eventually hmem)
  filter_upwards [hcont_all] with h hh
  rw [← malthus_dotProduct_eq_jeffreys hq_pos hh, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [delta_apply, malthusParam_apply]

private lemma linear_seg_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.uIcc 0 1) :
    0 < (1 - t) * a + t * b := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rcases ht with ⟨ht0, ht1⟩
  by_cases h0 : t = 0
  · subst h0; simpa using ha
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha.le
    have h2 : 0 < t * b := mul_pos ht_pos hb
    linarith

private lemma intervalIntegral_finset_sum_real {α : Type*}
    (s : Finset α) {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] using hadd

private lemma intervalIntegral_linear_fisher_coord {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, (b - a) ^ 2 / ((1 - t) * a + t * b) = (b - a) * Real.log (b / a) := by
  by_cases hab : b = a
  · subst hab; simp
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ (b - a) * Real.log ((1 - s) * a + s * b))
          ((b - a) ^ 2 / ((1 - t) * a + t * b)) t := by
      intro t ht
      have hpos := linear_seg_pos ha hb ht
      have hlin : HasDerivAt (fun s ↦ (1 - s) * a + s * b) (b - a) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a) (-a) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a
        have h2 : HasDerivAt (fun s : ℝ ↦ s * b) b t := by
          simpa using (hasDerivAt_id t).mul_const b
        convert h1.add h2 using 1
        ring
      have hlog : HasDerivAt (fun s ↦ (b - a) * Real.log ((1 - s) * a + s * b))
          ((b - a) * (((1 - t) * a + t * b)⁻¹ * (b - a))) t :=
        ((Real.hasDerivAt_log hpos.ne').comp t hlin).const_mul (b - a)
      convert hlog using 1
      field_simp [hpos.ne']
    have hint : IntervalIntegrable (fun t ↦ (b - a) ^ 2 / ((1 - t) * a + t * b))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have hpos := linear_seg_pos ha hb ht
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div (by fun_prop) hpos.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_zero, one_mul, zero_mul, add_zero, zero_add, sub_self]
    rw [← mul_sub, Real.log_div hb.ne' ha.ne']

/-- Integrated Fisher information along the linear simplex path $\mathbf{q}(t) =
(1 - t)\mathbf{q} + t\mathbf{q}'$ equals the Jeffreys divergence
$\mathcal{J}(\mathbf{q}', \mathbf{q})$. -/
theorem linear_path_fisher_integral_eq_jeffreys {q q' : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i) :
    ∫ t in (0 : ℝ)..1,
      discreteFisher (fun i ↦ (1 - t) * q i + t * q' i) (delta q q') =
      discreteJeffreysDiv q' q := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t ↦ delta q q' i ^ 2 / ((1 - t) * q i + t * q' i))
        MeasureTheory.volume 0 1 := by
    intro i _
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hpos := linear_seg_pos (hq i) (hq' i) ht
    exact ContinuousAt.continuousWithinAt
      (continuousAt_const.div (by fun_prop) hpos.ne')
  simp_rw [discreteFisher_def]
  rw [intervalIntegral_finset_sum_real Finset.univ hint,
    ← malthus_dotProduct_eq_jeffreys hq hq', dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [delta_apply, malthusParam_apply]
  exact intervalIntegral_linear_fisher_coord (hq i) (hq' i)

end InformationTheory

section ExtremeAction

variable {ι : Type*} [Fintype ι]

/-- Action Lagrangian $\mathcal{L} = \dot{\mathbf{q}} \cdot \boldsymbol{\phi} -
\frac{1}{2\kappa}(\mathcal{F} - C^2) - \xi(\dot{\mathbf{q}} \cdot \mathbf{1})$
(Eqs. (6), (29)). -/
noncomputable def actionLagrangian (q φ dq : ι → ℝ) (κ C ξ : ℝ) : ℝ :=
  dq ⬝ᵥ φ - (1 / (2 * κ)) * (discreteFisher q dq - C ^ 2) - ξ * ∑ i, dq i

/-- Unfolding formula for `actionLagrangian`. -/
lemma actionLagrangian_def (q φ dq : ι → ℝ) (κ C ξ : ℝ) :
    actionLagrangian q φ dq κ C ξ =
      dq ⬝ᵥ φ - (1 / (2 * κ)) * (discreteFisher q dq - C ^ 2) - ξ * ∑ i, dq i := by
  rw [actionLagrangian]

/-- Stationarity $\partial\mathcal{L}/\partial \dot{q}_i = 0$ of the action Lagrangian yields
$\dot{q}_i = \kappa q_i(\phi_i - \xi)$ (Eq. (30)). -/
theorem extreme_action_stationary [DecidableEq ι] {q φ dq : ι → ℝ} {κ C ξ : ℝ}
    (hq : ∀ i, 0 < q i) (hκ : κ ≠ 0) :
    (∀ i, deriv (fun u ↦
      actionLagrangian q φ (fun j ↦ if j = i then u else dq j) κ C ξ)
      (dq i) = 0) ↔
      ∀ i, dq i = κ * q i * (φ i - ξ) := by
  refine forall_congr' fun i ↦ ?_
  let upd : ℝ → ι → ℝ := fun u j ↦ if j = i then u else dq j
  have hupd_self : ∀ u, upd u i = u := fun u ↦ by simp [upd]
  have hupd_ne : ∀ u {j : ι}, j ≠ i → upd u j = dq j := fun u _ hj ↦ by simp [upd, hj]
  have hderiv : HasDerivAt (fun u ↦ actionLagrangian q φ (upd u) κ C ξ)
      (φ i - dq i / (κ * q i) - ξ) (dq i) := by
    have h1 : HasDerivAt (fun u ↦ upd u ⬝ᵥ φ) (φ i) (dq i) := by
      have hsum : (fun u ↦ upd u ⬝ᵥ φ) =
          fun u ↦ u * φ i + ∑ j ∈ Finset.univ.erase i, dq j * φ j := by
        ext u
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hupd_self u]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hupd_ne u (Finset.ne_of_mem_erase hj)]
      rw [hsum]
      simpa using ((hasDerivAt_id (dq i)).mul_const (φ i)).add_const
        (∑ j ∈ Finset.univ.erase i, dq j * φ j)
    have h2 : HasDerivAt
        (fun u ↦ (1 / (2 * κ)) * (discreteFisher q (upd u) - C ^ 2))
        (dq i / (κ * q i)) (dq i) := by
      have hsum : (fun u ↦ discreteFisher q (upd u)) =
          fun u ↦ u ^ 2 / q i + ∑ j ∈ Finset.univ.erase i, dq j ^ 2 / q j := by
        ext u
        rw [discreteFisher_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hupd_self u]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hupd_ne u (Finset.ne_of_mem_erase hj)]
      change HasDerivAt
        (fun u ↦ (1 / (2 * κ)) * ((fun u ↦ discreteFisher q (upd u)) u - C ^ 2))
        (dq i / (κ * q i)) (dq i)
      rw [hsum]
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / q i) (2 * dq i / q i) (dq i) := by
        simpa using ((hasDerivAt_pow 2 (dq i)).div_const (q i))
      have hmul := ((hsq.add_const (∑ j ∈ Finset.univ.erase i, dq j ^ 2 / q j)).sub_const
        (C ^ 2)).const_mul (1 / (2 * κ))
      convert hmul using 1
      field_simp [hκ, (hq i).ne']
    have h3 : HasDerivAt (fun u ↦ ξ * ∑ j, upd u j) ξ (dq i) := by
      have hsum : (fun u ↦ ∑ j, upd u j) =
          fun u ↦ u + ∑ j ∈ Finset.univ.erase i, dq j := by
        ext u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hupd_self u]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hupd_ne u (Finset.ne_of_mem_erase hj)]
      change HasDerivAt (fun u ↦ ξ * (fun u ↦ ∑ j, upd u j) u) ξ (dq i)
      rw [hsum]
      simpa using ((hasDerivAt_id (dq i)).add_const (∑ j ∈ Finset.univ.erase i, dq j)).const_mul ξ
    have hsub := (h1.sub h2).sub h3
    convert hsub using 1
    ext u
    simp only [actionLagrangian_def, Pi.sub_apply]
  rw [hderiv.deriv]
  constructor
  · intro h0
    have h1 : dq i / (κ * q i) = φ i - ξ := by linarith
    have h2 := (div_eq_iff (mul_ne_zero hκ (hq i).ne')).mp h1
    linarith [show (φ i - ξ) * (κ * q i) = κ * q i * (φ i - ξ) by ring]
  · intro heq
    rw [heq]
    have hdiv : κ * q i * (φ i - ξ) / (κ * q i) = φ i - ξ :=
      mul_div_cancel_left₀ _ (mul_ne_zero hκ (hq i).ne')
    linarith

/-- Constraint determination for the extreme-action solution
$\dot{q}_i = \kappa q_i(\phi_i - \xi)$: total-probability conservation forces $\xi = \bar{\phi}$,
and Fisher path-length constraint $\mathcal{F} = C^2$ forces $\kappa^2 \sigma_\phi^2 = C^2$. -/
theorem extreme_action_multipliers {q φ dq : ι → ℝ} {κ C ξ : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ i, 0 < q i) (hκ : κ ≠ 0)
    (hdq : ∀ i, dq i = κ * q i * (φ i - ξ)) :
    ((∑ i, dq i = 0) ↔ ξ = popMean q φ) ∧
      (ξ = popMean q φ → (discreteFisher q dq = C ^ 2 ↔ κ ^ 2 * popVar q φ = C ^ 2)) := by
  constructor
  · have hsum : ∑ i, dq i = κ * (popMean q φ - ξ) := by
      simp_rw [hdq]
      rw [popMean_eq_sum]
      have hfac : ∑ i, κ * q i * (φ i - ξ) = κ * ∑ i, q i * (φ i - ξ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
    rw [hsum, mul_eq_zero, or_iff_right hκ, sub_eq_zero, eq_comm]
  · intro hξ
    rw [discreteFisher_def, popVar_def]
    have hcongr : ∑ i, dq i ^ 2 / q i = κ ^ 2 * ∑ i, q i * (φ i - popMean q φ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdq, hξ]
      field_simp [(hq_pos i).ne']
    rw [hcongr]

/-- Global optimality of the extreme-action dynamics (Eq. (30)): among all tangent
vectors $\dot{\mathbf{q}}$ conserving total probability ($\sum_i \dot{q}_i = 0$) with Fisher
information length $\mathcal{F}(\mathbf{q}, \dot{\mathbf{q}}) = C^2$, the action
$\dot{\mathbf{q}} \cdot \boldsymbol{\phi}$ is bounded above by $C \sigma_\phi$ and attains this
maximum at $\dot{q}^*_i = (C / \sigma_\phi) q_i (\phi_i - \bar{\phi})$. -/
theorem extreme_action_global_max {q φ dq : ι → ℝ} {C σ : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ i, 0 < q i)
    (hC : 0 ≤ C) (hσ : 0 < σ) (hvar : σ ^ 2 = popVar q φ)
    (hsum0 : ∑ i, dq i = 0) (hfisher : discreteFisher q dq = C ^ 2) :
    dq ⬝ᵥ φ ≤ C * σ ∧
      (fun i ↦ (C / σ) * q i * (φ i - popMean q φ)) ⬝ᵥ φ = C * σ := by
  have hshift : dq ⬝ᵥ φ = ∑ i, dq i * (φ i - popMean q φ) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul,
      sub_zero]
  have hcs_sq : (dq ⬝ᵥ φ) ^ 2 ≤ (C * σ) ^ 2 := by
    rw [hshift]
    have hsplit : ∑ i, dq i * (φ i - popMean q φ) =
        ∑ i, (dq i / Real.sqrt (q i)) * (Real.sqrt (q i) * (φ i - popMean q φ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (q i) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos i)).ne'
      field_simp [hsq]
    rw [hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ dq i / Real.sqrt (q i)) (fun i ↦ Real.sqrt (q i) * (φ i - popMean q φ))
    have hterm1 : ∑ i, (dq i / Real.sqrt (q i)) ^ 2 = discreteFisher q dq := by
      rw [discreteFisher_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hq.nonneg i)]
    have hterm2 : ∑ i, (Real.sqrt (q i) * (φ i - popMean q φ)) ^ 2 = popVar q φ := by
      rw [popVar_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hq.nonneg i)]
    rw [hterm1, hterm2, hfisher, ← hvar] at hcs
    calc
      (∑ i, (dq i / Real.sqrt (q i)) * (Real.sqrt (q i) * (φ i - popMean q φ))) ^ 2
        ≤ C ^ 2 * σ ^ 2 := hcs
      _ = (C * σ) ^ 2 := by ring
  have hle : dq ⬝ᵥ φ ≤ C * σ := by
    nlinarith [mul_nonneg hC hσ.le]
  have hatt : (fun i ↦ (C / σ) * q i * (φ i - popMean q φ)) ⬝ᵥ φ = C * σ := by
    simp only [dotProduct]
    have hzero_term : (C / σ) * popMean q φ * ∑ i, q i * (φ i - popMean q φ) = 0 := by
      have h0 : ∑ i, q i * (φ i - popMean q φ) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, popMean_eq_sum, ← Finset.sum_mul, hq.sum_eq_one,
          one_mul, sub_self]
      rw [h0, mul_zero]
    have hdiff : ∑ i, (C / σ) * q i * (φ i - popMean q φ) * φ i -
        (C / σ) * ∑ i, q i * (φ i - popMean q φ) ^ 2 =
        (C / σ) * popMean q φ * ∑ i, q i * (φ i - popMean q φ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hre : ∑ i, (C / σ) * q i * (φ i - popMean q φ) * φ i =
        (C / σ) * ∑ i, q i * (φ i - popMean q φ) ^ 2 := by
      linarith
    rw [hre, ← popVar_def, ← hvar]
    field_simp [hσ.ne']
  exact ⟨hle, hatt⟩

end ExtremeAction

section ThermodynamicsAndMaxEnt

variable {ι : Type*} [Fintype ι]

/-- Differential entropy production identity (Section *Entropy and thermodynamics*):
along a differentiable trajectory $\mathbf{q}(t)$ with $q_i(t_0) > 0$ and velocity
$\dot{\mathbf{q}} = \mathbf{q}'(t_0)$ satisfying $\sum_i \dot{q}_i = 0$, the derivative
of Shannon entropy is $\mathrm{d}\mathcal{E} = -\dot{\mathbf{q}} \cdot \log\mathbf{q}$. -/
theorem hasDerivAt_discreteShannonEntropy {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ}
    (hq_pos : ∀ i, 0 < q t₀ i)
    (hq_deriv : ∀ i, HasDerivAt (fun t ↦ q t i) (q' i) t₀)
    (hsum0 : ∑ i, q' i = 0) :
    HasDerivAt (fun t ↦ discreteShannonEntropy (q t))
      (-(q' ⬝ᵥ fun i ↦ Real.log (q t₀ i))) t₀ := by
  have hfn : (fun t ↦ discreteShannonEntropy (q t)) = fun t ↦ ∑ i, -q t i * Real.log (q t i) :=
    funext fun t ↦ discreteShannonEntropy_eq_sum (q t)
  rw [hfn]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun t ↦ -q t i * Real.log (q t i))
        (-(q' i * Real.log (q t₀ i)) - q' i) t₀ := by
    intro i _
    have hmul := (hq_deriv i).neg.mul ((hq_deriv i).log (hq_pos i).ne')
    convert hmul using 1
    simp only [Pi.neg_apply]
    have hne : q t₀ i ≠ 0 := (hq_pos i).ne'
    field_simp [hne]
    ring
  convert HasDerivAt.fun_sum hterm using 1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum0, sub_zero, dotProduct]

/-- Splitting of direct work into target log-frequency work and entropy production
$\dot{\mathbf{q}} \cdot \boldsymbol{\phi} = \dot{\mathbf{q}} \cdot \log\mathbf{q}' -
\dot{\mathbf{q}} \cdot \log\mathbf{q}$ (Eq. (31)). -/
theorem work_log_force_split {q q' dq : ι → ℝ} (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i) :
    dq ⬝ᵥ malthusParam q q' =
      dq ⬝ᵥ (fun i ↦ Real.log (q' i)) - dq ⬝ᵥ (fun i ↦ Real.log (q i)) := by
  simp only [dotProduct, malthusParam_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hq' i).ne' (hq i).ne', mul_sub]

/-- Target-frequency log constraint equivalence (Eq. (32), Table 3):
under probability conservation $\sum_i \dot{q}_i = 0$ and the force-of-constraint relation
$\log q'_i = \log k - \lambda z_i$, one has
$\dot{\mathbf{q}} \cdot \log\mathbf{q}' = -\lambda(\dot{\mathbf{q}} \cdot \mathbf{z})$;
moreover, if $\dot{\mathbf{q}} \cdot \mathbf{z} = B$ (e.g. from $\dot{\mathbf{q}} =
\Delta\mathbf{q}$, $\mathbf{z}' = \mathbf{z}$, and $\Delta\bar{z} = B$), then both equal
$-\lambda B$. -/
theorem entropy_constraint_log_eq {q' z dq : ι → ℝ} {k lam B : ℝ}
    (hsum0 : ∑ i, dq i = 0) (hlog : ∀ i, Real.log (q' i) = Real.log k - lam * z i)
    (hB : dq ⬝ᵥ z = B) :
    dq ⬝ᵥ (fun i ↦ Real.log (q' i)) = -lam * (dq ⬝ᵥ z) ∧
      -lam * (dq ⬝ᵥ z) = -lam * B := by
  have h1 : dq ⬝ᵥ (fun i ↦ Real.log (q' i)) = -lam * (dq ⬝ᵥ z) := by
    simp only [dotProduct, hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0,
      zero_mul, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact ⟨h1, by rw [hB]⟩

/-- Price-equation form of Eq. (32): when $\Delta\mathbf{z} = 0$ and
$\Delta\bar{z} = B$, then $\Delta\mathbf{q} \cdot \mathbf{z} = B$ and hence
$\Delta\mathbf{q} \cdot \log\mathbf{q}' = -\lambda(\Delta\mathbf{q} \cdot \mathbf{z}) =
-\lambda B$. -/
theorem delta_log_eq_constraint_of_const_val {q q' qNext z z' : ι → ℝ} {k lam B : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hz : z' = z) (hmean : popMean q' z' - popMean q z = B)
    (hlog : ∀ i, Real.log (qNext i) = Real.log k - lam * z i) :
    delta q q' ⬝ᵥ z = B ∧
      delta q q' ⬝ᵥ (fun i ↦ Real.log (qNext i)) = -lam * (delta q q' ⬝ᵥ z) ∧
      -lam * (delta q q' ⬝ᵥ z) = -lam * B := by
  have hdot : delta q q' ⬝ᵥ z = B := by
    have hprice : popMean q' z' - popMean q z = delta q q' ⬝ᵥ z := by
      simp only [popMean_eq_sum, dotProduct, delta_apply, hz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hprice.symm.trans hmean
  have hpair := entropy_constraint_log_eq (sum_delta_eq_zero hq hq') hlog hdot
  exact ⟨hdot, hpair.1, hpair.2⟩

/-- Entropy production Lagrangian (Eq. (33)). -/
noncomputable def entropyLagrangian (q z dq : ι → ℝ) (κ C ξ lam B : ℝ) : ℝ :=
  -dq ⬝ᵥ (fun i ↦ Real.log (q i)) - (1 / (2 * κ)) * (discreteFisher q dq - C ^ 2) -
    ξ * (∑ i, dq i) - lam * (dq ⬝ᵥ z - B)

/-- Unfolding formula for `entropyLagrangian`. -/
lemma entropyLagrangian_def (q z dq : ι → ℝ) (κ C ξ lam B : ℝ) :
    entropyLagrangian q z dq κ C ξ lam B =
      -dq ⬝ᵥ (fun i ↦ Real.log (q i)) - (1 / (2 * κ)) * (discreteFisher q dq - C ^ 2) -
        ξ * (∑ i, dq i) - lam * (dq ⬝ᵥ z - B) := by
  rw [entropyLagrangian]

/-- Relating `entropyLagrangian` to `actionLagrangian` with effective force
$-\log\mathbf{q} - \lambda\mathbf{z}$. -/
lemma entropyLagrangian_eq_actionLagrangian (q z dq : ι → ℝ) (κ C ξ lam B : ℝ) :
    entropyLagrangian q z dq κ C ξ lam B =
      actionLagrangian q (fun i ↦ -Real.log (q i) - lam * z i) dq κ C ξ + lam * B := by
  rw [entropyLagrangian_def, actionLagrangian_def, dotProduct, dotProduct, dotProduct]
  have hsum : ∑ x, dq x * (-Real.log (q x) - lam * z x) =
      -∑ x, dq x * Real.log (q x) - lam * ∑ x, dq x * z x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun x _ ↦ by ring) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hneg : (∑ i, (-dq) i * Real.log (q i)) = -∑ x, dq x * Real.log (q x) := by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hsum, hneg]
  ring

/-- Maximum entropy production dynamics (Eqs. (34)–(35)):
stationarity of `entropyLagrangian` together with $\sum_i \dot{q}_i = 0$ yields
$\dot{q}_i = \kappa q_i(\mathcal{E}^*_i - \lambda z^*_i)$ where
$\mathcal{E}^*_i = -\log q_i - \mathcal{E}(\mathbf{q})$ and $z^*_i = z_i - \bar{z}$. -/
theorem max_entropy_production_stationary [DecidableEq ι] {q z dq : ι → ℝ} {κ C ξ lam B : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ i, 0 < q i) (hκ : κ ≠ 0) :
    ((∀ i, deriv (fun u ↦ entropyLagrangian q z
        (fun j ↦ if j = i then u else dq j) κ C ξ lam B)
        (dq i) = 0) ∧ ∑ i, dq i = 0) ↔
      (ξ = discreteShannonEntropy q - lam * popMean q z ∧
        ∀ i, dq i = κ * q i * ((-Real.log (q i) - discreteShannonEntropy q) -
          lam * (z i - popMean q z))) := by
  have hfun : ∀ i,
      (fun u ↦ entropyLagrangian q z
        (fun j ↦ if j = i then u else dq j) κ C ξ lam B) =
      fun u ↦ actionLagrangian q (fun j ↦ -Real.log (q j) - lam * z j)
        (fun j ↦ if j = i then u else dq j) κ C ξ + lam * B := by
    intro i; ext u; exact entropyLagrangian_eq_actionLagrangian q z _ κ C ξ lam B
  have hderiv_rw : (∀ i, deriv (fun u ↦ entropyLagrangian q z
        (fun j ↦ if j = i then u else dq j) κ C ξ lam B) (dq i) = 0) ↔
      (∀ i, deriv (fun u ↦ actionLagrangian q (fun j ↦ -Real.log (q j) - lam * z j)
        (fun j ↦ if j = i then u else dq j) κ C ξ) (dq i) = 0) := by
    refine forall_congr' fun i ↦ ?_
    rw [hfun i, deriv_add_const]
  have hstat := extreme_action_stationary (q := q) (φ := fun j ↦ -Real.log (q j) - lam * z j)
    (dq := dq) (κ := κ) (C := C) (ξ := ξ) hq_pos hκ
  have hmean_eff : popMean q (fun j ↦ -Real.log (q j) - lam * z j) =
      discreteShannonEntropy q - lam * popMean q z := by
    simp only [popMean_eq_sum, discreteShannonEntropy_eq_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · rintro ⟨hstat_e, hsum0⟩
    have hdq : ∀ i, dq i = κ * q i * ((-Real.log (q i) - lam * z i) - ξ) :=
      hstat.mp (hderiv_rw.mp hstat_e)
    have hξ := ((extreme_action_multipliers (C := C) hq hq_pos hκ hdq).1).mp hsum0
    rw [hmean_eff] at hξ
    refine ⟨hξ, fun i ↦ ?_⟩
    rw [hdq i, hξ]
    ring
  · rintro ⟨hξ, hdq⟩
    have hdq' : ∀ i, dq i = κ * q i * ((-Real.log (q i) - lam * z i) - ξ) := by
      intro i; rw [hdq i, hξ]; ring
    refine ⟨hderiv_rw.mpr (hstat.mpr hdq'), ?_⟩
    rw [(extreme_action_multipliers (C := C) hq hq_pos hκ hdq').1, hmean_eff, hξ]

/-- Regression multiplier formula $\lambda = \beta_{\mathcal{E}z} - B / (\kappa \sigma_z^2)$
imposed by the linear constraint $\dot{\mathbf{q}} \cdot \mathbf{z} = B$ on the maximum-entropy
production dynamics (Eq. (35)). -/
theorem max_entropy_constraint_multiplier {q z dq : ι → ℝ} {κ lam B : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hκ : κ ≠ 0) (hvar : popVar q z ≠ 0)
    (hdq : ∀ i, dq i = κ * q i * ((-Real.log (q i) - discreteShannonEntropy q) -
      lam * (z i - popMean q z))) :
    dq ⬝ᵥ z = B ↔
      lam = popCov q (fun i ↦ -Real.log (q i)) z / popVar q z - B / (κ * popVar q z) := by
  have hmean_ent : popMean q (fun i ↦ -Real.log (q i)) = discreteShannonEntropy q := by
    simp only [popMean_eq_sum, discreteShannonEntropy_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum0 : ∑ i, dq i = 0 := by
    simp_rw [hdq]
    have hfac : ∑ i, κ * q i * ((-Real.log (q i) - discreteShannonEntropy q) -
        lam * (z i - popMean q z)) =
        κ * ∑ i, q i * ((-Real.log (q i) - discreteShannonEntropy q) -
          lam * (z i - popMean q z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    have h0 : ∑ i, q i * ((-Real.log (q i) - discreteShannonEntropy q) -
        lam * (z i - popMean q z)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul,
        discreteShannonEntropy_eq_sum, popMean_eq_sum]
      have h1 : ∑ i, q i * -Real.log (q i) = ∑ i, -q i * Real.log (q i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i, q i * (lam * z i) = lam * ∑ i, q i * z i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
      ring
    rw [h0, mul_zero]
  have hdot : dq ⬝ᵥ z =
      κ * (popCov q (fun i ↦ -Real.log (q i)) z - lam * popVar q z) := by
    have hshift : dq ⬝ᵥ z = ∑ i, dq i * (z i - popMean q z) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul,
        sub_zero]
    have hlam_sum : ∑ i, lam * (q i * (z i - popMean q z) ^ 2) =
        lam * ∑ i, q i * (z i - popMean q z) ^ 2 := by
      rw [Finset.mul_sum]
    rw [hshift, popCov_def, popVar_def, hmean_ent, ← hlam_sum, mul_sub, Finset.mul_sum,
      Finset.mul_sum]
    simp_rw [hdq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  constructor
  · intro hB
    have h1 : popCov q (fun i ↦ -Real.log (q i)) z - lam * popVar q z = B / κ :=
      (eq_div_iff_mul_eq hκ).mpr (by linarith)
    have h2 : lam * popVar q z = popCov q (fun i ↦ -Real.log (q i)) z - B / κ := by linarith
    have h3 : lam = (popCov q (fun i ↦ -Real.log (q i)) z - B / κ) / popVar q z :=
      eq_div_of_mul_eq hvar h2
    rw [h3]
    field_simp [hκ, hvar]
  · intro hlam
    rw [hlam]
    field_simp [hκ, hvar]
    ring

/-- Gibbs–Boltzmann exponential distribution (Eqs. (7), (36)):
if the equilibrium force balance $\log q_i = \log k - \lambda z_i$ holds with $q_i > 0$ and
$k > 0$, then $q_i = k e^{-\lambda z_i}$ and $k = \left(\sum_i e^{-\lambda z_i}\right)^{-1}$. -/
theorem gibbs_boltzmann_equilibrium {q z : ι → ℝ} {k lam : ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ i, 0 < q i) (hk : 0 < k)
    (heq : ∀ i, Real.log (q i) = Real.log k - lam * z i) :
    (∀ i, q i = k * Real.exp (-lam * z i)) ∧ k = (∑ i, Real.exp (-lam * z i))⁻¹ := by
  have hform : ∀ i, q i = k * Real.exp (-lam * z i) := by
    intro i
    have h := congrArg Real.exp (heq i)
    rw [Real.exp_log (hq_pos i), sub_eq_add_neg, Real.exp_add, Real.exp_log hk, ← neg_mul] at h
    exact h
  refine ⟨hform, ?_⟩
  have hsum := hq.sum_eq_one
  simp_rw [hform, ← Finset.mul_sum] at hsum
  exact eq_inv_of_mul_eq_one_left hsum

/-- Jaynesian maximum-entropy optimality (Table 3): for an exponential-family
equilibrium $q_i = k e^{-\lambda T(z_i)}$ ($k > 0$), any probability distribution $\mathbf{p}$
matching the conserved expectation $\bar{T}_{\mathbf{p}} = \bar{T}_{\mathbf{q}}$ satisfies
$\mathcal{E}(\mathbf{p}) \le \mathcal{E}(\mathbf{q})$. -/
theorem jaynes_max_entropy_le {p q z : ι → ℝ} {T : ℝ → ℝ} {k lam : ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hk : 0 < k) (hq_form : ∀ i, q i = k * Real.exp (-lam * T (z i)))
    (hmean : popMean p (fun i ↦ T (z i)) = popMean q (fun i ↦ T (z i))) :
    discreteShannonEntropy p ≤ discreteShannonEntropy q := by
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by
    rw [hq_form i]
    exact mul_pos hk (Real.exp_pos _)
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p q :=
    InformationTheory.discreteKLDiv_nonneg
      (fun i ↦ hp.nonneg i) (fun i ↦ hq.nonneg i) hp.sum_eq_one hq.sum_eq_one
      (fun i h0 ↦ absurd h0 (hq_pos i).ne')
  have hlog_q : ∀ i, Real.log (q i) = Real.log k - lam * T (z i) := by
    intro i
    rw [hq_form i, Real.log_mul hk.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hcross : ∑ i, (p i - q i) * Real.log (q i) = 0 := by
    simp_rw [hlog_q, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlam_p : ∑ i, p i * (lam * T (z i)) = lam * ∑ i, p i * T (z i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hlam_q : ∑ i, q i * (lam * T (z i)) = lam * ∑ i, q i * T (z i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hp1 : ∑ i, p i = 1 := hp.sum_eq_one
    have hq1 : ∑ i, q i = 1 := hq.sum_eq_one
    have hm : ∑ i, p i * T (z i) = ∑ i, q i * T (z i) := by
      simpa [popMean_eq_sum] using hmean
    rw [hlam_p, hlam_q, hp1, hq1, hm]
    ring
  rw [InformationTheory.discreteKLDiv_eq_sum] at hkl_nn
  rw [discreteShannonEntropy_eq_sum, discreteShannonEntropy_eq_sum]
  have hdiff : ∑ i, -q i * Real.log (q i) - ∑ i, -p i * Real.log (q i) =
      ∑ i, (p i - q i) * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hkl_expand : ∑ i, p i * Real.log (p i / q i) =
      ∑ i, p i * Real.log (p i) - ∑ i, p i * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : p i = 0
    · rw [hpi]; norm_num
    · rw [Real.log_div hpi (hq_pos i).ne', mul_sub]
  have hp_neg : ∑ i, -p i * Real.log (p i) = -∑ i, p i * Real.log (p i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hp_q_neg : ∑ i, -p i * Real.log (q i) = -∑ i, p i * Real.log (q i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Gaussian maximum-entropy optimality under a quadratic variance constraint
$\mathbf{q} \cdot (\mathbf{z} - \mu)^2 = \sigma^2$ (Eq. (36), Table 3):
given $\sigma > 0$ and a Gaussian distribution $q_i = k e^{-(z_i - \mu)^2 / (2\sigma^2)}$ ($k > 0$)
satisfying $\mathrm{E}_{\mathbf{q}}[(z - \mu)^2] = \sigma^2$, any probability distribution
$\mathbf{p}$ satisfying the variance constraint $\mathrm{E}_{\mathbf{p}}[(z - \mu)^2] = \sigma^2$
satisfies $\mathcal{E}(\mathbf{p}) \le \mathcal{E}(\mathbf{q})$. -/
theorem gaussian_max_entropy_of_variance_constraint {p q z : ι → ℝ} {k μ σ : ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hk : 0 < k) (hσ : 0 < σ)
    (hq_gauss : ∀ i, q i = k * Real.exp (-(z i - μ) ^ 2 / (2 * σ ^ 2)))
    (hq_var : popMean q (fun i ↦ (z i - μ) ^ 2) = σ ^ 2)
    (hp_var : popMean p (fun i ↦ (z i - μ) ^ 2) = σ ^ 2) :
    discreteShannonEntropy p ≤ discreteShannonEntropy q := by
  have hσ_ne : (2 * σ ^ 2) ≠ 0 := by positivity
  have hq_exp : ∀ i, q i = k * Real.exp (-(1 / (2 * σ ^ 2)) * (z i - μ) ^ 2) := by
    intro i
    rw [hq_gauss i]
    congr 2
    field_simp [hσ_ne]
  exact jaynes_max_entropy_le (T := fun x ↦ (x - μ) ^ 2) hp hq hk hq_exp (hp_var.trans hq_var.symm)

end ThermodynamicsAndMaxEnt

end Papers.arxiv_1810_09262

end
