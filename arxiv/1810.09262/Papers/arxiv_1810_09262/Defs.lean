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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for the Abstract Price Equation Program

This module defines the discrete vector operators, population averages, relative fitness and
average excess, statistical moments, Euclidean norms, unitary square-root coordinates, Fisher
information metric, Jeffreys divergence, Shannon entropy bridge, inertial forces, and
normalized likelihoods used throughout Steven A. Frank's *The Price equation program*
(`arXiv:1810.09262v3`, *Entropy* 20:978, 2018). Standard vector inner products reuse Mathlib's
canonical `dotProduct` (`⬝ᵥ`).

## Main declarations

- `Papers.arxiv_1810_09262.delta`, `Papers.arxiv_1810_09262.delta2`: first and second discrete
  differences between state vectors on a finite index type `ι`.
- `Papers.arxiv_1810_09262.euclidNorm`, `Papers.arxiv_1810_09262.popMean`: Euclidean norm via
  `EuclideanSpace ℝ ι` and population-weighted average $\bar{z} = \mathbf{q} \cdot \mathbf{z}$
  defined via Mathlib's `dotProduct`.
- `Papers.arxiv_1810_09262.relChange`, `Papers.arxiv_1810_09262.relFitness`,
  `Papers.arxiv_1810_09262.malthusParam`: relative frequency change $a_i = \Delta q_i / q_i$,
  relative fitness $w_i = q'_i / q_i$, and Malthusian parameter $m_i = \log(q'_i / q_i)$.
- `Papers.arxiv_1810_09262.popCov`, `Papers.arxiv_1810_09262.popVar`: population-weighted
  covariance $\mathrm{Cov}_{\mathbf{q}}(x, y)$ and variance $\mathrm{Var}_{\mathbf{q}}(x)$.
- `Papers.arxiv_1810_09262.discreteFisher`, `Papers.arxiv_1810_09262.discreteJeffreysDiv`,
  `Papers.arxiv_1810_09262.discreteShannonEntropy`,
  `Papers.arxiv_1810_09262.discreteShannonEntropy_eq_pmfShannonEntropyReal`: discrete Fisher
  information metric $\mathcal{F}$, discrete Jeffreys divergence $\mathcal{J}$ via
  `InformationTheory.discreteKLDiv`, and Shannon entropy $\mathcal{E}$ bridged to
  `InformationTheory.pmfShannonEntropyReal` and `Real.negMulLog`.
- `Papers.arxiv_1810_09262.unitaryCoord`, `Papers.arxiv_1810_09262.inertialForce`,
  `Papers.arxiv_1810_09262.normLikelihood`: unitary square-root coordinates
  $\mathbf{r} = \sqrt{\mathbf{q}}$, d'Alembert inertial force $\mathbf{I}$, and normalized
  Bayesian likelihood $\mathbf{L}$.

## Source correspondence

Steven A. Frank, *The Price equation program* (`arXiv:1810.09262v3`, *Entropy* 20:978, 2018):

- Table 1 and Section *The abstract Price equation* (Eq. (1)): `delta`, `popMean` (using
  `dotProduct`).
- Section *Canonical form* (Eq. (2)) and Section *Fitness and average excess* (Eq. (10)):
  `relChange`, `relFitness`.
- Section *Covariance form and replicators* (Eq. (13)): `popCov`, `popVar`.
- Section *Geometry and work* (Eq. (18)) and Section *Unitary and canonical coordinates*
  (Eq. (22)): `euclidNorm`, `unitaryCoord`.
- Section *D'Alembert's principle* (Eq. (24)): `delta2`, `inertialForce`.
- Section *Information theory* (Eqs. (5), (27), (28)): `discreteFisher`, `malthusParam`,
  `discreteJeffreysDiv`.
- Section *Entropy and thermodynamics*: `discreteShannonEntropy`,
  `discreteShannonEntropy_eq_pmfShannonEntropyReal`.
- Section *Inference: data as a force* (Eq. (9)): `normLikelihood`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1810_09262

section PointwiseDefinitions

variable {ι : Type*}

/-- First discrete difference $\Delta \mathbf{x} = \mathbf{x}' - \mathbf{x}$. -/
def delta (x x' : ι → ℝ) (i : ι) : ℝ :=
  x' i - x i

/-- Unfolding formula for `delta`. -/
lemma delta_def (x x' : ι → ℝ) : delta x x' = fun i ↦ x' i - x i := by
  funext i; rw [delta]

/-- Pointwise evaluation of `delta`. -/
@[simp]
lemma delta_apply (x x' : ι → ℝ) (i : ι) : delta x x' i = x' i - x i := by
  rw [delta]

/-- Second discrete difference
$\Delta^2 \mathbf{x} = \Delta(\Delta \mathbf{x}) = (\mathbf{x}'' - \mathbf{x}') -
(\mathbf{x}' - \mathbf{x})$. -/
def delta2 (x x' x'' : ι → ℝ) : ι → ℝ :=
  delta (delta x x') (delta x' x'')

/-- Unfolding formula for `delta2`. -/
lemma delta2_def (x x' x'' : ι → ℝ) :
    delta2 x x' x'' = fun i ↦ (x'' i - x' i) - (x' i - x i) := by
  funext i; rw [delta2, delta, delta, delta]

/-- Pointwise evaluation of `delta2`. -/
@[simp]
lemma delta2_apply (x x' x'' : ι → ℝ) (i : ι) :
    delta2 x x' x'' i = (x'' i - x' i) - (x' i - x i) := by
  rw [delta2, delta, delta, delta]

/-- Relative frequency change (Fisher's average excess in fitness)
$a_i = \Delta q_i / q_i = (q'_i - q_i) / q_i$. -/
noncomputable def relChange (q q' : ι → ℝ) (i : ι) : ℝ :=
  delta q q' i / q i

/-- Unfolding formula for `relChange`. -/
lemma relChange_def (q q' : ι → ℝ) : relChange q q' = fun i ↦ (q' i - q i) / q i := by
  funext i; rw [relChange, delta]

/-- Pointwise evaluation of `relChange`. -/
@[simp]
lemma relChange_apply (q q' : ι → ℝ) (i : ι) : relChange q q' i = (q' i - q i) / q i := by
  rw [relChange, delta]

/-- Relative fitness $w_i = q'_i / q_i$. -/
noncomputable def relFitness (q q' : ι → ℝ) (i : ι) : ℝ :=
  q' i / q i

/-- Unfolding formula for `relFitness`. -/
lemma relFitness_def (q q' : ι → ℝ) : relFitness q q' = fun i ↦ q' i / q i := by
  funext i; rw [relFitness]

/-- Pointwise evaluation of `relFitness`. -/
@[simp]
lemma relFitness_apply (q q' : ι → ℝ) (i : ι) : relFitness q q' i = q' i / q i := by
  rw [relFitness]

/-- Malthusian parameter $m_i = \log(q'_i / q_i)$. -/
noncomputable def malthusParam (q q' : ι → ℝ) (i : ι) : ℝ :=
  Real.log (q' i / q i)

/-- Unfolding formula for `malthusParam`. -/
lemma malthusParam_def (q q' : ι → ℝ) : malthusParam q q' = fun i ↦ Real.log (q' i / q i) := by
  funext i; rw [malthusParam]

/-- Pointwise evaluation of `malthusParam`. -/
@[simp]
lemma malthusParam_apply (q q' : ι → ℝ) (i : ι) : malthusParam q q' i = Real.log (q' i / q i) := by
  rw [malthusParam]

/-- Unitary square-root coordinates $r_i = \sqrt{q_i}$. -/
noncomputable def unitaryCoord (q : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (q i)

/-- Unfolding formula for `unitaryCoord`. -/
lemma unitaryCoord_def (q : ι → ℝ) : unitaryCoord q = fun i ↦ Real.sqrt (q i) := by
  funext i; rw [unitaryCoord]

/-- Pointwise evaluation of `unitaryCoord`. -/
@[simp]
lemma unitaryCoord_apply (q : ι → ℝ) (i : ι) : unitaryCoord q i = Real.sqrt (q i) := by
  rw [unitaryCoord]

/-- Discrete inertial force (acceleration)
$I_i = \Delta^2 q_i / \Delta q_i - \Delta q_i / q_i$. -/
noncomputable def inertialForce (q q' q'' : ι → ℝ) (i : ι) : ℝ :=
  delta2 q q' q'' i / delta q q' i - delta q q' i / q i

/-- Unfolding formula for `inertialForce`. -/
lemma inertialForce_def (q q' q'' : ι → ℝ) :
    inertialForce q q' q'' = fun i ↦ delta2 q q' q'' i / delta q q' i - delta q q' i / q i := by
  funext i; rw [inertialForce]

/-- Pointwise evaluation of `inertialForce`. -/
@[simp]
lemma inertialForce_apply (q q' q'' : ι → ℝ) (i : ι) :
    inertialForce q q' q'' i = delta2 q q' q'' i / delta q q' i - delta q q' i / q i := by
  rw [inertialForce]

end PointwiseDefinitions

section FiniteDefinitions

variable {ι : Type*} [Fintype ι]

/-- Euclidean vector length $\|\mathbf{z}\| = \sqrt{\sum_i z_i^2}$ defined via the canonical
`EuclideanSpace ℝ ι` norm. -/
noncomputable def euclidNorm (z : ι → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (ι → ℝ)).symm z‖

/-- Unfolding formula for `euclidNorm`. -/
lemma euclidNorm_def (z : ι → ℝ) :
    euclidNorm z = ‖(WithLp.equiv 2 (ι → ℝ)).symm z‖ := by
  rw [euclidNorm]

/-- Population average value $\bar{z} = \mathbf{q} \cdot \mathbf{z} = \sum_i q_i z_i$ using
Mathlib's `dotProduct`. -/
def popMean (q z : ι → ℝ) : ℝ :=
  q ⬝ᵥ z

/-- Unfolding formula for `popMean` via `dotProduct`. -/
lemma popMean_def (q z : ι → ℝ) : popMean q z = q ⬝ᵥ z := by
  rw [popMean]

/-- Sum unfolding formula for `popMean`. -/
lemma popMean_eq_sum (q z : ι → ℝ) : popMean q z = ∑ i, q i * z i := by
  rw [popMean]; rfl

/-- Population-weighted covariance
$\mathrm{Cov}_{\mathbf{q}}(x, y) = \sum_i q_i (x_i - \bar{x})(y_i - \bar{y})$. -/
def popCov (q x y : ι → ℝ) : ℝ :=
  ∑ i, q i * (x i - popMean q x) * (y i - popMean q y)

/-- Unfolding formula for `popCov`. -/
lemma popCov_def (q x y : ι → ℝ) :
    popCov q x y = ∑ i, q i * (x i - popMean q x) * (y i - popMean q y) := by
  rw [popCov]

/-- Population-weighted variance $\mathrm{Var}_{\mathbf{q}}(x) = \mathrm{Cov}_{\mathbf{q}}(x, x)$.
-/
def popVar (q x : ι → ℝ) : ℝ :=
  popCov q x x

/-- Unfolding formula for `popVar`. -/
lemma popVar_def (q x : ι → ℝ) :
    popVar q x = ∑ i, q i * (x i - popMean q x) ^ 2 := by
  simp only [popVar, popCov, sq, mul_assoc]

/-- Nondimensional discrete Fisher information metric
$\mathcal{F}(\mathbf{q}, \dot{\mathbf{q}}) = \sum_i \dot{q}_i^2 / q_i$. -/
noncomputable def discreteFisher (q dq : ι → ℝ) : ℝ :=
  ∑ i, dq i ^ 2 / q i

/-- Unfolding formula for `discreteFisher`. -/
lemma discreteFisher_def (q dq : ι → ℝ) :
    discreteFisher q dq = ∑ i, dq i ^ 2 / q i := by
  rw [discreteFisher]

/-- Discrete Jeffreys divergence
$\mathcal{J}(\mathbf{q}', \mathbf{q}) = D_{\mathrm{KL}}(\mathbf{q}' \Vert \mathbf{q}) +
D_{\mathrm{KL}}(\mathbf{q} \Vert \mathbf{q}')$ defined via `InformationTheory.discreteKLDiv`. -/
noncomputable def discreteJeffreysDiv (q' q : ι → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv q' q + InformationTheory.discreteKLDiv q q'

/-- Unfolding formula for `discreteJeffreysDiv`. -/
lemma discreteJeffreysDiv_def (q' q : ι → ℝ) :
    discreteJeffreysDiv q' q =
      InformationTheory.discreteKLDiv q' q + InformationTheory.discreteKLDiv q q' := by
  rw [discreteJeffreysDiv]

/-- Discrete Shannon information entropy $\mathcal{E}(\mathbf{q}) = \sum_i \mathrm{negMulLog}(q_i)
= -\sum_i q_i \log q_i$. -/
noncomputable def discreteShannonEntropy (q : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (q i)

/-- Unfolding formula for `discreteShannonEntropy` via `Real.negMulLog`. -/
lemma discreteShannonEntropy_def (q : ι → ℝ) :
    discreteShannonEntropy q = ∑ i, Real.negMulLog (q i) := by
  rw [discreteShannonEntropy]

/-- Sum-of-negated-log unfolding formula for `discreteShannonEntropy`. -/
lemma discreteShannonEntropy_eq_sum (q : ι → ℝ) :
    discreteShannonEntropy q = ∑ i, -q i * Real.log (q i) := by
  rw [discreteShannonEntropy_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.negMulLog_def]

/-- Bridge between `discreteShannonEntropy` and `InformationTheory.pmfShannonEntropyReal` for any
finite probability distribution `hq : ProbabilityTheory.IsProbDist q`. -/
lemma discreteShannonEntropy_eq_pmfShannonEntropyReal {q : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    discreteShannonEntropy q = InformationTheory.pmfShannonEntropyReal hq.toPMF := by
  rw [discreteShannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Normalized Bayesian likelihood $L_\theta = \tilde{L}(D \mid \theta) /
\sum_\eta q_\eta \tilde{L}(D \mid \eta)$. -/
noncomputable def normLikelihood (q Ltilde : ι → ℝ) (i : ι) : ℝ :=
  Ltilde i / (q ⬝ᵥ Ltilde)

/-- Unfolding formula for `normLikelihood`. -/
lemma normLikelihood_def (q Ltilde : ι → ℝ) :
    normLikelihood q Ltilde = fun i ↦ Ltilde i / (q ⬝ᵥ Ltilde) := by
  funext i; rw [normLikelihood]

/-- Pointwise evaluation of `normLikelihood`. -/
@[simp]
lemma normLikelihood_apply (q Ltilde : ι → ℝ) (i : ι) :
    normLikelihood q Ltilde i = Ltilde i / (q ⬝ᵥ Ltilde) := by
  rw [normLikelihood]

end FiniteDefinitions

section BasicAPI

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean norm equals the sum of squared coordinates (Eq. (18)). -/
lemma euclidNorm_sq (z : ι → ℝ) : euclidNorm z ^ 2 = ∑ i, z i ^ 2 := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Euclidean norm is nonnegative. -/
lemma euclidNorm_nonneg (z : ι → ℝ) : 0 ≤ euclidNorm z := by
  rw [euclidNorm_def]
  exact norm_nonneg _

/-- Euclidean norm equals $\sqrt{\sum_i z_i^2}$ (Eq. (18)). -/
lemma euclidNorm_eq_sqrt (z : ι → ℝ) : euclidNorm z = Real.sqrt (∑ i, z i ^ 2) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg z)]

/-- The sum of discrete frequency differences between two probability distributions is zero. -/
lemma sum_delta_eq_zero {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q') :
    ∑ i, delta q q' i = 0 := by
  simp only [delta_apply, Finset.sum_sub_distrib, hq.sum_eq_one, hq'.sum_eq_one, sub_self]

/-- Mean of a constant property under a probability distribution equals that constant. -/
lemma popMean_const {q : ι → ℝ} (hq : ProbabilityTheory.IsProbDist q) (c : ℝ) :
    popMean q (fun _ ↦ c) = c := by
  simp only [popMean_eq_sum, ← Finset.sum_mul, hq.sum_eq_one, one_mul]

/-- Additivity of `popMean` in the property vector. -/
lemma popMean_add (q z₁ z₂ : ι → ℝ) :
    popMean q (fun i ↦ z₁ i + z₂ i) = popMean q z₁ + popMean q z₂ := by
  simpa [popMean_def, Pi.add_def] using dotProduct_add q z₁ z₂

/-- Homogeneity of `popMean` in the property vector. -/
lemma popMean_smul (q : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    popMean q (fun i ↦ c * z i) = c * popMean q z := by
  simpa [popMean_def, Pi.smul_def, smul_eq_mul] using dotProduct_smul c q z

/-- Unitary coordinates $\mathbf{r} = \sqrt{\mathbf{q}}$ of a probability distribution lie on
the unit sphere $\|\mathbf{r}\| = 1$ (Eq. (22)). -/
lemma euclidNorm_unitaryCoord_eq_one {q : ι → ℝ} (hq : ProbabilityTheory.IsProbDist q) :
    euclidNorm (unitaryCoord q) = 1 := by
  rw [euclidNorm_eq_sqrt]
  have hsq : ∑ i, unitaryCoord q i ^ 2 = 1 := by
    simp only [unitaryCoord_apply]
    have hcongr : ∑ i, Real.sqrt (q i) ^ 2 = ∑ i, q i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hq.nonneg i)
    rw [hcongr, hq.sum_eq_one]
  rw [hsq, Real.sqrt_one]

/-- Mean relative fitness equals one: $\bar{w} = \mathbf{q} \cdot \mathbf{w} = 1$. -/
lemma popMean_relFitness_eq_one {q q' : ι → ℝ}
    (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) :
    popMean q (relFitness q q') = 1 := by
  simp only [popMean_eq_sum, relFitness_apply]
  have hcongr : ∑ i, q i * (q' i / q i) = ∑ i, q' i :=
    Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hpos i).ne'
  rw [hcongr, hq'.sum_eq_one]

/-- Mean relative frequency change vanishes: $\bar{a} = \mathbf{q} \cdot \mathbf{a} = 0$. -/
lemma popMean_relChange_eq_zero {q q' : ι → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) (hq' : ProbabilityTheory.IsProbDist q')
    (hpos : ∀ i, 0 < q i) :
    popMean q (relChange q q') = 0 := by
  rw [popMean_eq_sum]
  have hcongr : ∑ i, q i * relChange q q' i = ∑ i, delta q q' i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [relChange_apply]
      exact mul_div_cancel₀ _ (hpos i).ne'
  rw [hcongr, sum_delta_eq_zero hq hq']

end BasicAPI

end Papers.arxiv_1810_09262

end
