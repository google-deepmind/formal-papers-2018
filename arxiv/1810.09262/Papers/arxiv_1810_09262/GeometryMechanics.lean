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

public import Papers.arxiv_1810_09262.AbstractPrice
public import Papers.arxiv_1810_09262.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry, Affine Invariance, and D'Alembert's Principle

This module formalizes the geometric interpretation of work via Euclidean angles, divergence between
sets in unitary square-root coordinates, affine invariance of the abstract Price equation, and
d'Alembert's principle in both discrete difference form and continuous logarithmic-derivative form
from Steven A. Frank's *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018)
under standard Lean axioms, reusing Mathlib's `dotProduct`, `InnerProductGeometry.angle`, and
`_root_.logDeriv`.

## Main declarations

- `Papers.arxiv_1810_09262.abs_dotProduct_le_euclidNorm_mul`,
  `Papers.arxiv_1810_09262.dotProduct_eq_euclidNorm_mul_cos_angle`,
  `Papers.arxiv_1810_09262.dotProduct_delta_eq_euclidNorm_mul_cos_angle_eq_popCov`:
  Cauchy–Schwarz bound, canonical Euclidean angle representation
  $\Delta\mathbf{q}\cdot\mathbf{F} = \|\Delta\mathbf{q}\|\|\mathbf{F}\|\cos\omega$, and
  equivalence $\Delta\mathbf{q}\cdot\mathbf{z} = \|\Delta\mathbf{q}\|\|\mathbf{z}\|\cos\omega
  = \mathrm{Cov}_{\mathbf{q}}(w, z)$.
- `Papers.arxiv_1810_09262.dotProduct_delta_relChange_eq_euclidNorm_sq`,
  `Papers.arxiv_1810_09262.euclidNorm_div_sqrt_sq_eq_popVar`: divergence between sets
  $\Delta\mathbf{q}\cdot\mathbf{a} = \|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\|^2 = V_w$.
- `Papers.arxiv_1810_09262.affine_popMean_diff`,
  `Papers.arxiv_1810_09262.affine_price_equation_invariance`: affine transformation invariance
  under $\mathbf{z} \mapsto \alpha + \beta\mathbf{z}$.
- `Papers.arxiv_1810_09262.dalembert_discrete_total_work`,
  `Papers.arxiv_1810_09262.dalembert_discrete_inertial_work`: discrete d'Alembert virtual work
  balance $(\mathbf{a} + \mathbf{I})\cdot\Delta\mathbf{q} = 0$ and inertial work loss $-V_w$.
- `Papers.arxiv_1810_09262.unitary_fisher_identity`: unitary coordinate Fisher identity
  $4\|\dot{\mathbf{r}}\|^2 = \mathcal{F}$ using Mathlib's `logDeriv`.
- `Papers.arxiv_1810_09262.dalembert_continuous`,
  `Papers.arxiv_1810_09262.dalembert_continuous_logDeriv`,
  `Papers.arxiv_1810_09262.dalembert_continuous_inertial_work`: continuous logarithmic-derivative
  d'Alembert balance $(\mathrm{d}\log\mathbf{q} + \mathrm{d}\log^2\mathbf{q})\cdot\dot{\mathbf{q}}
  = 0$ and Fisher information loss $-\mathcal{F}$.

## Source correspondence

Steven A. Frank, *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018):

- Section *Geometry and work* (Eqs. (18)–(19)):
  `abs_dotProduct_le_euclidNorm_mul`, `dotProduct_eq_euclidNorm_mul_cos_angle`,
  `dotProduct_le_euclidNorm_mul`, `dotProduct_eq_euclidNorm_mul_of_angle_zero`,
  `dotProduct_delta_eq_euclidNorm_mul_cos_angle_eq_popCov`.
- Section *Divergence between sets* (Eq. (20)) and Figure 1(a):
  `fig1a_normDiff_eq`, `dotProduct_delta_relChange_eq_euclidNorm_sq`,
  `euclidNorm_div_sqrt_sq_eq_popVar`, `euclidNorm_div_sqrt_eq_sqrt_popVar`.
- Section *Affine invariance*: `affine_popMean_diff`, `affine_dotProduct_delta`,
  `affine_dotProduct_q'_delta`, `affine_price_equation_invariance`.
- Section *D'Alembert's principle* (Eqs. (4), (23)–(24), Table 2):
  `relChange_add_inertialForce_mul_delta`, `sum_delta2_eq_zero`,
  `dalembert_discrete_total_work`, `dalembert_discrete_total_work_of_ne_zero`,
  `dalembert_discrete_inertial_work`, `dalembert_discrete_inertial_work_eq_q'_delta`.
- Sections *Small changes, paths and logarithms* (Eq. (21)) and *Unitary and canonical
  coordinates* (Eq. (22)), and Figure 1(b):
  `sum_deriv_prob_eq_zero`, `hasDerivAt_log_prob`, `logDeriv_prob_eq`,
  `dotProduct_deriv_logDeriv_eq_fisher`, `hasDerivAt_unitaryCoord`, `unitary_fisher_identity`,
  `euclidNorm_unitaryDeriv_eq`.
- Section *D'Alembert's principle* (Eq. (25), Table 2): `hasDerivAt_logDeriv_prob`,
  `logDeriv_logDeriv_eq`, `iterated_logDeriv_prob_eq`, `sum_second_deriv_prob_eq_zero`,
  `dalembert_continuous`, `dalembert_continuous_logDeriv`, `dalembert_continuous_inertial_work`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_1810_09262

section GeometryAndWork

variable {ι : Type*} [Fintype ι]

/-- `dotProduct` agrees with the inner product on `EuclideanSpace ℝ ι`. -/
lemma dotProduct_eq_inner (u v : ι → ℝ) :
    u ⬝ᵥ v =
      @inner ℝ (EuclideanSpace ℝ ι) _
        ((WithLp.equiv 2 (ι → ℝ)).symm u) ((WithLp.equiv 2 (ι → ℝ)).symm v) := by
  rw [dotProduct, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [RCLike.inner_apply, mul_comm]

/-- Cauchy–Schwarz inequality for abstract work:
$|\Delta\mathbf{q}\cdot\mathbf{F}| \le \|\Delta\mathbf{q}\|\|\mathbf{F}\|$
(Eqs. (18)–(19)). -/
theorem abs_dotProduct_le_euclidNorm_mul (dq F : ι → ℝ) :
    |dq ⬝ᵥ F| ≤ euclidNorm dq * euclidNorm F := by
  rw [dotProduct_eq_inner, euclidNorm_def, euclidNorm_def]
  exact abs_real_inner_le_norm _ _

/-- Canonical Euclidean angle representation of abstract physical work (Eq. (19)):
$\Delta\mathbf{q}\cdot\mathbf{F} = \|\Delta\mathbf{q}\|\|\mathbf{F}\|\cos\omega$, where
$\omega = \mathrm{angle}(\Delta\mathbf{q}, \mathbf{F})$ is `InnerProductGeometry.angle` on
`EuclideanSpace ℝ ι`. -/
theorem dotProduct_eq_euclidNorm_mul_cos_angle (dq F : ι → ℝ) :
    dq ⬝ᵥ F =
      euclidNorm dq * euclidNorm F *
        Real.cos (InnerProductGeometry.angle
          ((WithLp.equiv 2 (ι → ℝ)).symm dq)
          ((WithLp.equiv 2 (ι → ℝ)).symm F)) := by
  rw [dotProduct_eq_inner, euclidNorm_def, euclidNorm_def,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  ring

/-- Work is bounded above by the product of displacement and force magnitudes (Eq. (19)). -/
theorem dotProduct_le_euclidNorm_mul (dq F : ι → ℝ) :
    dq ⬝ᵥ F ≤ euclidNorm dq * euclidNorm F := by
  rw [dotProduct_eq_euclidNorm_mul_cos_angle]
  exact mul_le_of_le_one_right
    (mul_nonneg (euclidNorm_nonneg dq) (euclidNorm_nonneg F)) (Real.cos_le_one _)

/-- Maximum work occurs when the angle between displacement and force is zero (Eq. (19)). -/
theorem dotProduct_eq_euclidNorm_mul_of_angle_zero {dq F : ι → ℝ}
    (hω : InnerProductGeometry.angle
      ((WithLp.equiv 2 (ι → ℝ)).symm dq) ((WithLp.equiv 2 (ι → ℝ)).symm F) = 0) :
    dq ⬝ᵥ F = euclidNorm dq * euclidNorm F := by
  rw [dotProduct_eq_euclidNorm_mul_cos_angle, hω, Real.cos_zero, mul_one]

/-- Combined geometric-covariance identity for any property vector $\mathbf{z}$:
$\Delta\mathbf{q}\cdot\mathbf{z} = \|\Delta\mathbf{q}\|\|\mathbf{z}\|\cos\omega =
\mathrm{Cov}_{\mathbf{q}}(w, z)$. -/
theorem dotProduct_delta_eq_euclidNorm_mul_cos_angle_eq_popCov {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) (z : ι → ℝ) :
    delta q q' ⬝ᵥ z =
      euclidNorm (delta q q') * euclidNorm z *
        Real.cos (InnerProductGeometry.angle
          ((WithLp.equiv 2 (ι → ℝ)).symm (delta q q'))
          ((WithLp.equiv 2 (ι → ℝ)).symm z)) ∧
      euclidNorm (delta q q') * euclidNorm z *
        Real.cos (InnerProductGeometry.angle
          ((WithLp.equiv 2 (ι → ℝ)).symm (delta q q'))
          ((WithLp.equiv 2 (ι → ℝ)).symm z)) = popCov q (relFitness q q') z := by
  have h1 := dotProduct_eq_euclidNorm_mul_cos_angle (delta q q') z
  have h2 := dotProduct_delta_eq_popCov hq hq' hpos z
  exact ⟨h1, h1.symm.trans h2⟩

end GeometryAndWork

section DivergenceAndFigure1a

variable {ι : Type*}

/-- Normalized coordinate difference in Figure 1(a):
$q'_i / \sqrt{q_i} - q_i / \sqrt{q_i} = \Delta q_i / \sqrt{q_i}$. -/
lemma fig1a_normDiff_eq (q q' : ι → ℝ) (i : ι) :
    q' i / Real.sqrt (q i) - q i / Real.sqrt (q i) = delta q q' i / Real.sqrt (q i) := by
  rw [← sub_div, delta_apply]

variable [Fintype ι]

/-- Work of relative fitness change equals the squared Euclidean norm of
$\Delta\mathbf{q}/\sqrt{\mathbf{q}}$:
$\Delta\mathbf{q}\cdot\mathbf{a} = \|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\|^2$
(Eq. (20)). -/
theorem dotProduct_delta_relChange_eq_euclidNorm_sq {q q' : ι → ℝ}
    (hpos : ∀ i, 0 < q i) :
    delta q q' ⬝ᵥ relChange q q' =
      euclidNorm (fun i ↦ delta q q' i / Real.sqrt (q i)) ^ 2 := by
  rw [dotProduct, euclidNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relChange_apply, ← delta_apply, div_pow, Real.sq_sqrt (hpos i).le, sq, mul_div_assoc]

/-- Squared Euclidean norm of $\Delta\mathbf{q}/\sqrt{\mathbf{q}}$ equals variance in relative
fitness: $\|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\|^2 = V_w$ (Eq. (20)). -/
theorem euclidNorm_div_sqrt_sq_eq_popVar {q q' : ι → ℝ}
    (hq' : ProbabilityTheory.IsProbDist q') (hpos : ∀ i, 0 < q i) :
    euclidNorm (fun i ↦ delta q q' i / Real.sqrt (q i)) ^ 2 = popVar q (relFitness q q') := by
  rw [euclidNorm_sq, popVar_def, popMean_relFitness_eq_one hq' hpos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relFitness_apply, delta_apply, div_pow, Real.sq_sqrt (hpos i).le]
  have hqi : q i ≠ 0 := (hpos i).ne'
  field_simp

/-- Sphere radius relation in Figure 1(a):
$\|\Delta\mathbf{q}/\sqrt{\mathbf{q}}\| = \sqrt{V_w}$. -/
theorem euclidNorm_div_sqrt_eq_sqrt_popVar {q q' : ι → ℝ}
    (hq' : ProbabilityTheory.IsProbDist q') (hpos : ∀ i, 0 < q i) :
    euclidNorm (fun i ↦ delta q q' i / Real.sqrt (q i)) =
      Real.sqrt (popVar q (relFitness q q')) := by
  rw [← euclidNorm_div_sqrt_sq_eq_popVar hq' hpos, Real.sqrt_sq (euclidNorm_nonneg _)]

end DivergenceAndFigure1a

section AffineInvariance

variable {ι : Type*} [Fintype ι]

/-- Under an affine transformation $\mathbf{z} \mapsto \alpha + \beta\mathbf{z}$, the change in
population mean scales by $\beta$. -/
theorem affine_popMean_diff {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (z z' : ι → ℝ) (α β : ℝ) :
    popMean q' (fun i ↦ α + β * z' i) - popMean q (fun i ↦ α + β * z i) =
      β * (popMean q' z' - popMean q z) := by
  rw [popMean_add, popMean_const hq', popMean_smul,
    popMean_add, popMean_const hq, popMean_smul]
  ring

/-- Under $\mathbf{z} \mapsto \alpha + \beta\mathbf{z}$, the direct-force term
$\Delta\mathbf{q}\cdot\mathbf{z}$ scales by $\beta$ because $\sum_i \Delta q_i = 0$. -/
theorem affine_dotProduct_delta {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (z : ι → ℝ) (α β : ℝ) :
    delta q q' ⬝ᵥ (fun i ↦ α + β * z i) = β * (delta q q' ⬝ᵥ z) := by
  have hfn : (fun i ↦ α + β * z i) = (fun _ ↦ α) + β • z := rfl
  rw [hfn, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hconst : delta q q' ⬝ᵥ (fun _ ↦ α) = 0 := by
    rw [dotProduct, ← Finset.sum_mul, sum_delta_eq_zero hq hq', zero_mul]
  rw [hconst, zero_add]

/-- Under $\mathbf{z} \mapsto \alpha + \beta\mathbf{z}$, the inertial-force term
$\mathbf{q}'\cdot\Delta\mathbf{z}$ scales by $\beta$. -/
theorem affine_dotProduct_q'_delta (q' z z' : ι → ℝ) (α β : ℝ) :
    q' ⬝ᵥ delta (fun i ↦ α + β * z i) (fun i ↦ α + β * z' i) =
      β * (q' ⬝ᵥ delta z z') := by
  have hdelta :
      delta (fun i ↦ α + β * z i) (fun i ↦ α + β * z' i) = β • delta z z' := by
    ext i
    simp only [delta_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdelta, dotProduct_smul, smul_eq_mul]

/-- Full affine invariance of the abstract Price equation: both sides scale homogeneously by
$\beta$ under $\mathbf{z} \mapsto \alpha + \beta\mathbf{z}$. -/
theorem affine_price_equation_invariance {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (z z' : ι → ℝ) (α β : ℝ) :
    popMean q' (fun i ↦ α + β * z' i) - popMean q (fun i ↦ α + β * z i) =
      delta q q' ⬝ᵥ (fun i ↦ α + β * z i) +
        q' ⬝ᵥ delta (fun i ↦ α + β * z i) (fun i ↦ α + β * z' i) := by
  rw [affine_popMean_diff hq hq', affine_dotProduct_delta hq hq', affine_dotProduct_q'_delta,
    delta_popMean_eq, mul_add]

end AffineInvariance

section DAlembertDiscrete

variable {ι : Type*}

/-- Pointwise cancellation of direct and inertial forces against displacement (Eq. (24)):
$(a_i + I_i)\Delta q_i = \Delta^2 q_i$. -/
lemma relChange_add_inertialForce_mul_delta (q q' q'' : ι → ℝ) (i : ι)
    (hstep : delta q q' i = 0 → delta q' q'' i = 0) :
    (relChange q q' i + inertialForce q q' q'' i) * delta q q' i = delta2 q q' q'' i := by
  rw [relChange_apply, inertialForce_apply, ← delta_apply, add_sub_cancel]
  by_cases h0 : delta q q' i = 0
  · rw [h0, div_zero, zero_mul, delta2_apply, ← delta_apply, ← delta_apply, h0, hstep h0, sub_zero]
  · exact div_mul_cancel₀ _ h0

variable [Fintype ι]

/-- Sum of second discrete differences vanishes across a sequence of probability distributions. -/
lemma sum_delta2_eq_zero {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'') :
    ∑ i, delta2 q q' q'' i = 0 := by
  have hcongr : ∑ i, delta2 q q' q'' i = ∑ i, (delta q' q'' i - delta q q' i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [delta2_apply, ← delta_apply, ← delta_apply]
  rw [hcongr, Finset.sum_sub_distrib, sum_delta_eq_zero hq' hq'', sum_delta_eq_zero hq hq',
    sub_self]

/-- Discrete d'Alembert principle (Eqs. (4), (23)): total virtual work of direct forces
$\mathbf{a}$ and inertial forces $\mathbf{I}$ along $\Delta\mathbf{q}$ vanishes:
$(\mathbf{a} + \mathbf{I})\cdot\Delta\mathbf{q} = 0$. -/
theorem dalembert_discrete_total_work {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hstep : ∀ i, delta q q' i = 0 → delta q' q'' i = 0) :
    (fun i ↦ relChange q q' i + inertialForce q q' q'' i) ⬝ᵥ delta q q' = 0 := by
  rw [dotProduct]
  have hcongr :
      ∑ i, (relChange q q' i + inertialForce q q' q'' i) * delta q q' i =
        ∑ i, delta2 q q' q'' i :=
    Finset.sum_congr rfl fun i _ ↦ relChange_add_inertialForce_mul_delta q q' q'' i (hstep i)
  rw [hcongr, sum_delta2_eq_zero hq hq' hq'']

/-- Discrete d'Alembert principle under nonvanishing coordinate displacements
$\Delta q_i \ne 0$ (Eqs. (4), (23)). -/
theorem dalembert_discrete_total_work_of_ne_zero {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hne : ∀ i, delta q q' i ≠ 0) :
    (fun i ↦ relChange q q' i + inertialForce q q' q'' i) ⬝ᵥ delta q q' = 0 :=
  dalembert_discrete_total_work hq hq' hq'' fun i h0 ↦ absurd h0 (hne i)

/-- Discrete inertial work balance (Eq. (23)): the work of inertial forces balances
the gain in fitness variance, $\Delta\mathbf{q}\cdot\mathbf{I} = -V_w$. -/
theorem dalembert_discrete_inertial_work {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hpos : ∀ i, 0 < q i)
    (hstep : ∀ i, delta q q' i = 0 → delta q' q'' i = 0) :
    delta q q' ⬝ᵥ inertialForce q q' q'' = -popVar q (relFitness q q') := by
  have htot := dalembert_discrete_total_work hq hq' hq'' hstep
  have hsplit : (fun i ↦ relChange q q' i + inertialForce q q' q'' i) =
      relChange q q' + inertialForce q q' q'' := rfl
  rw [hsplit, add_dotProduct, dotProduct_comm (relChange q q'),
    dotProduct_comm (inertialForce q q' q''),
    dotProduct_delta_relChange_eq_popVar_relFitness hq' hpos] at htot
  linarith

/-- Inertial work equals the inertial term of the canonical Price equation
(Table 2, Eq. (23)):
$\Delta\mathbf{q}\cdot\mathbf{I} = \mathbf{q}'\cdot\Delta\mathbf{a}$. -/
theorem dalembert_discrete_inertial_work_eq_q'_delta {q q' q'' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hq'' : ProbabilityTheory.IsProbDist q'')
    (hpos : ∀ i, 0 < q i) (hpos' : ∀ i, 0 < q' i)
    (hstep : ∀ i, delta q q' i = 0 → delta q' q'' i = 0) :
    delta q q' ⬝ᵥ inertialForce q q' q'' =
      q' ⬝ᵥ delta (relChange q q') (relChange q' q'') := by
  have hcan := canonical_price_equation hq hq' hq'' hpos hpos'
  rw [dalembert_discrete_inertial_work hq hq' hq'' hpos hstep,
    ← dotProduct_delta_relChange_eq_popVar_relFitness hq' hpos]
  linarith

end DAlembertDiscrete

section UnitaryAndFisher

variable {ι : Type*}

/-- Derivative of the logarithm of a positive coordinate along a curve (Eq. (25)). -/
lemma hasDerivAt_log_prob {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀) (hpos : 0 < q t₀ i) :
    HasDerivAt (fun t ↦ Real.log (q t i)) (q' i / q t₀ i) t₀ :=
  hq'.log hpos.ne'

/-- Evaluation of Mathlib's `logDeriv` along a differentiable probability coordinate. -/
lemma logDeriv_prob_eq {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀) :
    _root_.logDeriv (fun t ↦ q t i) t₀ = q' i / q t₀ i := by
  rw [_root_.logDeriv_apply, hq'.deriv]

/-- Derivative of unitary square-root coordinates $r_i(t) = \sqrt{q_i(t)}$:
$\dot{r}_i = \dot{q}_i / (2\sqrt{q_i})$ (Eq. (22)). -/
lemma hasDerivAt_unitaryCoord {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀) (hpos : 0 < q t₀ i) :
    HasDerivAt (fun t ↦ unitaryCoord (q t) i) (q' i / (2 * Real.sqrt (q t₀ i))) t₀ := by
  simpa only [unitaryCoord_apply] using hq'.sqrt hpos.ne'

variable [Fintype ι]

/-- Conservation of total probability differentiates to $\sum_i \dot{q}_i = 0$. -/
theorem sum_deriv_prob_eq_zero {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ}
    (hq : ∀ t, ProbabilityTheory.IsProbDist (q t))
    (hq' : ∀ i, HasDerivAt (fun t ↦ q t i) (q' i) t₀) :
    ∑ i, q' i = 0 := by
  have hsum : HasDerivAt (fun t ↦ ∑ i, q t i) (∑ i, q' i) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hq' i
  have hconst : (fun t ↦ ∑ i, q t i) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ (hq t).sum_eq_one
  rw [hconst] at hsum
  exact hsum.unique (hasDerivAt_const t₀ (1 : ℝ))

/-- Differential direct-force work equals the discrete Fisher information metric
(Eq. (21)): $\dot{\mathbf{q}}\cdot(\dot{\mathbf{q}}/\mathbf{q}) = \mathcal{F}$. -/
theorem dotProduct_deriv_logDeriv_eq_fisher (q : ℝ → ι → ℝ) (q' : ι → ℝ) (t₀ : ℝ) :
    q' ⬝ᵥ (fun i ↦ q' i / q t₀ i) = discreteFisher (q t₀) q' := by
  rw [dotProduct, discreteFisher_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, mul_div_assoc]

/-- Unitary coordinate Fisher identity (Eq. (22)):
$4\|\dot{\mathbf{r}}\|^2 = \mathcal{F}$. -/
theorem unitary_fisher_identity {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ}
    (hpos : ∀ i, 0 < q t₀ i) :
    4 * euclidNorm (fun i ↦ q' i / (2 * Real.sqrt (q t₀ i))) ^ 2 = discreteFisher (q t₀) q' := by
  rw [euclidNorm_sq, discreteFisher_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (hpos i).le]
  have hqi : q t₀ i ≠ 0 := (hpos i).ne'
  field_simp
  ring

/-- Figure 1(b) unitary tangent norm formula: $\|\dot{\mathbf{r}}\| = \sqrt{\mathcal{F}}/2$. -/
theorem euclidNorm_unitaryDeriv_eq {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t₀ : ℝ}
    (hpos : ∀ i, 0 < q t₀ i) :
    euclidNorm (fun i ↦ q' i / (2 * Real.sqrt (q t₀ i))) =
      Real.sqrt (discreteFisher (q t₀) q') / 2 := by
  have h1 := unitary_fisher_identity (q := q) (q' := q') (t₀ := t₀) hpos
  have hsq : euclidNorm (fun i ↦ q' i / (2 * Real.sqrt (q t₀ i))) ^ 2 =
      discreteFisher (q t₀) q' / 4 := by
    linarith
  have hfisher : 0 ≤ discreteFisher (q t₀) q' := by
    rw [discreteFisher_def]
    exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hpos i).le
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_sq (euclidNorm_nonneg _), hsq, Real.sqrt_div hfisher, h4]

end UnitaryAndFisher

section DAlembertContinuous

variable {ι : Type*}

/-- Derivative of the logarithmic derivative $\dot{q}_i / q_i$ along a twice-differentiable curve
(Eq. (25)). -/
lemma hasDerivAt_logDeriv_prob {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀)
    (hq'' : HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hpos : 0 < q t₀ i) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t / q t i)
      ((q'' i * q t₀ i - q' i ^ 2) / q t₀ i ^ 2) t₀ := by
  have hdiv := hq''.div hq' hpos.ne'
  rwa [hq'.deriv, ← sq] at hdiv

/-- Second logarithmic derivative $\mathrm{d}\log^2 q_i = \ddot{q}_i / \dot{q}_i - \dot{q}_i / q_i$
(Eq. (25)). -/
theorem logDeriv_logDeriv_eq {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀)
    (hq'' : HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hpos : 0 < q t₀ i) (hq'_ne : q' i ≠ 0) :
    deriv (fun t ↦ deriv (fun s ↦ q s i) t / q t i) t₀ / (q' i / q t₀ i) =
      q'' i / q' i - q' i / q t₀ i := by
  rw [(hasDerivAt_logDeriv_prob hq' hq'' hpos).deriv]
  have hqi : q t₀ i ≠ 0 := hpos.ne'
  field_simp

/-- Iterated `logDeriv` representation of the continuous inertial acceleration (Eq. (25)). -/
theorem iterated_logDeriv_prob_eq {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ} {i : ι}
    (hq' : HasDerivAt (fun t ↦ q t i) (q' i) t₀)
    (hq'' : HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hpos : 0 < q t₀ i) (hq'_ne : q' i ≠ 0) :
    _root_.logDeriv (_root_.logDeriv (fun s ↦ q s i)) t₀ = q'' i / q' i - q' i / q t₀ i := by
  rw [_root_.logDeriv_apply, logDeriv_prob_eq hq']
  have hfun : _root_.logDeriv (fun s ↦ q s i) = fun t ↦ deriv (fun s ↦ q s i) t / q t i :=
    funext fun t ↦ _root_.logDeriv_apply _ t
  rw [hfun]
  exact logDeriv_logDeriv_eq hq' hq'' hpos hq'_ne

variable [Fintype ι]

/-- Conservation of total probability differentiates twice to $\sum_i \ddot{q}_i = 0$ along any
locally differentiable probability trajectory. -/
theorem sum_second_deriv_prob_eq_zero {q : ℝ → ι → ℝ} {q'' : ι → ℝ} {t₀ : ℝ}
    (hq : ∀ t, ProbabilityTheory.IsProbDist (q t))
    (hdiff : ∀ᶠ t in nhds t₀, ∀ i, DifferentiableAt ℝ (fun s ↦ q s i) t)
    (hq'' : ∀ i, HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀) :
    ∑ i, q'' i = 0 := by
  have hev_sum : (fun t ↦ ∑ i, deriv (fun s ↦ q s i) t) =ᶠ[nhds t₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hdiff] with t ht
    have hsum_d : HasDerivAt (fun s ↦ ∑ i, q s i) (∑ i, deriv (fun s ↦ q s i) t) t :=
      HasDerivAt.fun_sum fun i _ ↦ (ht i).hasDerivAt
    have hconst : (fun s ↦ ∑ i, q s i) = fun _ ↦ (1 : ℝ) :=
      funext fun s ↦ (hq s).sum_eq_one
    rw [hconst] at hsum_d
    exact hsum_d.unique (hasDerivAt_const t (1 : ℝ))
  have hsum2 : HasDerivAt (fun t ↦ ∑ i, deriv (fun s ↦ q s i) t) (∑ i, q'' i) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hq'' i
  exact (hsum2.congr_of_eventuallyEq hev_sum.symm).unique (hasDerivAt_const t₀ (0 : ℝ))

/-- Continuous logarithmic-derivative d'Alembert principle (Eq. (25)):
$(\mathrm{d}\log\mathbf{q} + \mathrm{d}\log^2\mathbf{q})\cdot\dot{\mathbf{q}} = 0$. -/
theorem dalembert_continuous {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ}
    (hq : ∀ t, ProbabilityTheory.IsProbDist (q t))
    (hdiff : ∀ᶠ t in nhds t₀, ∀ i, DifferentiableAt ℝ (fun s ↦ q s i) t)
    (hq'' : ∀ i, HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hq'_ne : ∀ i, q' i ≠ 0) :
    (fun i ↦ q' i / q t₀ i + (q'' i / q' i - q' i / q t₀ i)) ⬝ᵥ q' = 0 := by
  rw [dotProduct]
  have hcongr :
      ∑ i, (q' i / q t₀ i + (q'' i / q' i - q' i / q t₀ i)) * q' i = ∑ i, q'' i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_cancel]
    exact div_mul_cancel₀ _ (hq'_ne i)
  rw [hcongr, sum_second_deriv_prob_eq_zero hq hdiff hq'']

/-- Continuous d'Alembert principle written directly with `logDeriv` (Eq. (25)). -/
theorem dalembert_continuous_logDeriv {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ}
    (hq : ∀ t, ProbabilityTheory.IsProbDist (q t))
    (hdiff : ∀ᶠ t in nhds t₀, ∀ i, DifferentiableAt ℝ (fun s ↦ q s i) t)
    (hq' : ∀ i, HasDerivAt (fun t ↦ q t i) (q' i) t₀)
    (hq'' : ∀ i, HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hpos : ∀ i, 0 < q t₀ i) (hq'_ne : ∀ i, q' i ≠ 0) :
    (fun i ↦ _root_.logDeriv (fun s ↦ q s i) t₀ +
      _root_.logDeriv (_root_.logDeriv (fun s ↦ q s i)) t₀) ⬝ᵥ q' = 0 := by
  have hcongr :
      (fun i ↦ _root_.logDeriv (fun s ↦ q s i) t₀ +
        _root_.logDeriv (_root_.logDeriv (fun s ↦ q s i)) t₀) =
        fun i ↦ q' i / q t₀ i + (q'' i / q' i - q' i / q t₀ i) := by
    ext i
    rw [logDeriv_prob_eq (hq' i), iterated_logDeriv_prob_eq (hq' i) (hq'' i) (hpos i) (hq'_ne i)]
  rw [hcongr]
  exact dalembert_continuous hq hdiff hq'' hq'_ne

/-- Continuous inertial work balance (Eq. (25), Table 2):
$\dot{\mathbf{q}}\cdot\mathrm{d}\log^2\mathbf{q} = -\mathcal{F}(\mathbf{q}, \dot{\mathbf{q}})$. -/
theorem dalembert_continuous_inertial_work {q : ℝ → ι → ℝ} {q' q'' : ι → ℝ} {t₀ : ℝ}
    (hq : ∀ t, ProbabilityTheory.IsProbDist (q t))
    (hdiff : ∀ᶠ t in nhds t₀, ∀ i, DifferentiableAt ℝ (fun s ↦ q s i) t)
    (hq'' : ∀ i, HasDerivAt (fun t ↦ deriv (fun s ↦ q s i) t) (q'' i) t₀)
    (hq'_ne : ∀ i, q' i ≠ 0) :
    q' ⬝ᵥ (fun i ↦ q'' i / q' i - q' i / q t₀ i) = -discreteFisher (q t₀) q' := by
  have htot := dalembert_continuous hq hdiff hq'' hq'_ne
  have hsplit : (fun i ↦ q' i / q t₀ i + (q'' i / q' i - q' i / q t₀ i)) =
      (fun i ↦ q' i / q t₀ i) + (fun i ↦ q'' i / q' i - q' i / q t₀ i) := rfl
  rw [hsplit, add_dotProduct, dotProduct_comm (fun i ↦ q' i / q t₀ i),
    dotProduct_comm (fun i ↦ q'' i / q' i - q' i / q t₀ i),
    dotProduct_deriv_logDeriv_eq_fisher] at htot
  linarith

end DAlembertContinuous

end Papers.arxiv_1810_09262

end
