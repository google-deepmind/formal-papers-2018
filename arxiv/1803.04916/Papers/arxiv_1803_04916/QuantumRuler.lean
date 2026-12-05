module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantum Ruler Measurement Statistics (Section 2 and Appendix A)

This module formalizes the quantum ruler position-measurement model from Section 2 and Appendix A
of Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models for non-commutative
kinematics"*, `arXiv:1803.04916v1` (`b2.tex`).

1. **General Measure-Theoretic Quantum Ruler Detection Probability**:
   `quantumRulerDetectionProb` and `quantumRulerDetectionProbDensity` formalize the spin-flip
   detection probability $P[d(O, A) = i] = \int \rho_A(y_i)\,d\mu_R(y)$ and its $N$-fold product
   density integral $\int \psi_{\mathrm{sq}}(y)\,\varphi_{\mathrm{sq}}(y_i)\,dy_1\cdots dy_N$,
   together with nonnegativity (`quantumRulerDetectionProb_nonneg`,
   `quantumRulerDetectionProbDensity_nonneg`), coordinate-marginal factorization
   (`quantumRulerDetectionProb_eq_integral_map`), Dirac localization
   (`quantumRulerDetectionProb_dirac`, `quantumRulerDetectionProb_of_map_eq_dirac`), and
   sequential marginal convergence (`tendsto_quantumRulerDetectionProb_of_tendsto_marginal`).
2. **Complex Wave-Function Bridge (Equation (35))**:
   `quantumRulerWaveDetectionProb` instantiates the product-density detection probability on a
   complex ruler wave function $\psi_R : (\mathrm{Fin}\,N \to X) \to \mathbb{C}$ and measured
   particle wave function $\varphi_A : X \to \mathbb{C}$, using $|\psi_R(y)|^2 = \|\psi_R(y)\|^2$
   and $|\varphi_A(x)|^2 = \|\varphi_A(x)\|^2$, and relates separable square-root wave functions
   $\psi_R(y) = \prod_{j=1}^N \sqrt{f_j(y_j)}$ to product densities
   (`quantumRulerWaveDetectionProb_prod_sqrt`).
3. **Product-Gaussian Marginalization and Standardization**:
   Using `MeasurePreserving` coordinate splitting (`measurePreserving_piFinSuccAbove`) and
   Fubini's theorem (`integral_prod`), `quantumRulerDetectionProbDensity_prod_gaussianPDFReal` and
   `quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd` integrate out the $N - 1$
   non-clicked ruler coordinates for a product Gaussian density
   $\prod_{j=1}^N \mathcal{N}(X_j, v)(y_j)$, reducing the $N$-dimensional integral to the $i$-th
   single-particle Gaussian integral $\int_{\mathbb{R}} \mathcal{N}(X_i, v)(x)\,\rho_A(x)\,dx$.
   Change of variables $x = \mu + \sqrt{v}\,z$ (`integral_gaussianPDFReal_mul_eq_std`) expresses
   this integral against the standard normal distribution $\mathcal{N}(0, 1)$.
4. **Gaussian Dense-Limit Theorem (Appendix A, lines 1247–1256)**:
   As the Gaussian variance $v_n \to 0^+$ ($v_n \neq 0$) at fixed ruler centers
   $X_{\mathrm{ruler}}$, Lebesgue's dominated convergence theorem
   (`tendsto_integral_of_dominated_convergence`) proves that `quantumRulerDetectionProbDensity`
   converges to $\rho_A(X_{\mathrm{ruler}, i})$ for any continuous bounded density $\rho_A$
   (`tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit`), and that
   `quantumRulerWaveDetectionProb` for the unit-$L^2$ product Gaussian wave function
   $\psi_{R, n}(y) = \prod_{j=1}^N \sqrt{\mathcal{N}(X_j, v_n)(y_j)}$ converges to
   $\|\varphi_A(X_{\mathrm{ruler}, i})\|^2$ for any continuous bounded wave function $\varphi_A$
   (`tendsto_quantumRulerWaveDetectionProb_gaussian_denseLimit`).

## Main declarations

- `Papers.«arxiv-1803.04916».quantumRulerDetectionProb`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProb_def`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProbDensity`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProbDensity_def`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProb_nonneg`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProbDensity_nonneg`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProb_eq_integral_map`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProb_dirac`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProb_of_map_eq_dirac`,
  `Papers.«arxiv-1803.04916».tendsto_quantumRulerDetectionProb_of_tendsto_marginal`: general
  measure-theoretic detection probability, marginal factorization, and Dirac localization.
- `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb`,
  `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb_def`,
  `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb_nonneg`,
  `Papers.«arxiv-1803.04916».norm_sq_prod_ofReal_sqrt`,
  `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb_prod_sqrt`: complex wave-function
  detection probability bridge matching Equation (35).
- `Papers.«arxiv-1803.04916».integral_pi_prod_gaussianPDFReal_eq_one`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProbDensity_prod_gaussianPDFReal`,
  `Papers.«arxiv-1803.04916».quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd`,
  `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal`,
  `Papers.«arxiv-1803.04916».quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal_const_one`,
  `Papers.«arxiv-1803.04916».integral_gaussianPDFReal_mul_eq_std`: $N$-fold product-Gaussian
  marginalization, unit normalization, and standard-normal change of variables.
- `Papers.«arxiv-1803.04916».tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit`,
  `Papers.«arxiv-1803.04916».tendsto_quantumRulerWaveDetectionProb_gaussian_denseLimit`:
  Gaussian dense-limit convergence to $\rho_A(X_{\mathrm{ruler}, i})$ and
  $\|\varphi_A(X_{\mathrm{ruler}, i})\|^2$ as $v_n \to 0^+$.

## Source correspondence

- Paper: Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models for
  non-commutative kinematics"*, `arXiv:1803.04916v1` (`b2.tex`).
- Section 2 unlabeled display (line 290) and Appendix A, Figure 4 (lines 1175–1240):
  `quantumRulerDetectionProb`, `quantumRulerDetectionProb_def`, `quantumRulerDetectionProbDensity`,
  `quantumRulerDetectionProbDensity_def`, `quantumRulerDetectionProb_nonneg`,
  `quantumRulerDetectionProbDensity_nonneg`, `quantumRulerDetectionProb_eq_integral_map`,
  `quantumRulerDetectionProb_dirac`, `quantumRulerDetectionProb_of_map_eq_dirac`,
  `tendsto_quantumRulerDetectionProb_of_tendsto_marginal`.
- Appendix A, Equation (35) (lines 1241–1246):
  `quantumRulerWaveDetectionProb`, `quantumRulerWaveDetectionProb_def`,
  `quantumRulerWaveDetectionProb_nonneg`, `norm_sq_prod_ofReal_sqrt`,
  `quantumRulerWaveDetectionProb_prod_sqrt`.
- Appendix A Gaussian dense limit (lines 1247–1256):
  `integral_pi_prod_gaussianPDFReal_eq_one`,
  `quantumRulerDetectionProbDensity_prod_gaussianPDFReal`,
  `quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd`,
  `quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal`,
  `quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal_const_one`,
  `integral_gaussianPDFReal_mul_eq_std`,
  `tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit`,
  `tendsto_quantumRulerWaveDetectionProb_gaussian_denseLimit`.
-/

@[expose] public section

namespace Papers.arxiv_1803_04916

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped NNReal

/-! ### Section 2 & Appendix A: General Quantum Ruler Measurement Statistics -/

section QuantumRuler

variable {N : ℕ} {X : Type*} [MeasurableSpace X]

/-- The spin-flip detection probability at the $i$-th particle of an $N$-particle quantum ruler
with configuration measure $\mu_R$ on $\mathrm{Fin}\,N \to X$ when measuring a particle with
position probability density $\rho_A : X \to \mathbb{R}$. -/
noncomputable def quantumRulerDetectionProb (μ_R : Measure (Fin N → X)) (i : Fin N)
    (ρ_A : X → ℝ) : ℝ :=
  ∫ y : Fin N → X, ρ_A (y i) ∂μ_R

/-- Equational unfolding of `quantumRulerDetectionProb`. -/
theorem quantumRulerDetectionProb_def (μ_R : Measure (Fin N → X)) (i : Fin N) (ρ_A : X → ℝ) :
    quantumRulerDetectionProb μ_R i ρ_A = ∫ y : Fin N → X, ρ_A (y i) ∂μ_R := rfl

/-- The spin-flip detection probability at the $i$-th particle of an $N$-particle quantum ruler
expressed as an $N$-fold product integral against a single-particle reference measure $\mu$ on $X$,
with ruler joint density $\psi_{\mathrm{sq}} : (\mathrm{Fin}\,N \to X) \to \mathbb{R}$ and
particle position density $\varphi_{\mathrm{sq}} : X \to \mathbb{R}$. -/
noncomputable def quantumRulerDetectionProbDensity (μ : Measure X) (i : Fin N)
    (ψ_sq : (Fin N → X) → ℝ) (φ_sq : X → ℝ) : ℝ :=
  ∫ y : Fin N → X, ψ_sq y * φ_sq (y i) ∂(Measure.pi fun _ : Fin N ↦ μ)

/-- Equational unfolding of `quantumRulerDetectionProbDensity`. -/
theorem quantumRulerDetectionProbDensity_def (μ : Measure X) (i : Fin N)
    (ψ_sq : (Fin N → X) → ℝ) (φ_sq : X → ℝ) :
    quantumRulerDetectionProbDensity μ i ψ_sq φ_sq =
      ∫ y : Fin N → X, ψ_sq y * φ_sq (y i) ∂(Measure.pi fun _ : Fin N ↦ μ) := rfl

/-- When the measured particle density $\rho_A$ is pointwise nonnegative, the quantum ruler
detection probability at index $i$ is nonnegative. -/
theorem quantumRulerDetectionProb_nonneg (μ_R : Measure (Fin N → X)) (i : Fin N)
    {ρ_A : X → ℝ} (hρ : ∀ x : X, 0 ≤ ρ_A x) :
    0 ≤ quantumRulerDetectionProb μ_R i ρ_A :=
  integral_nonneg fun y ↦ hρ (y i)

/-- When both the ruler joint density $\psi_{\mathrm{sq}}$ and the measured particle density
$\varphi_{\mathrm{sq}}$ are pointwise nonnegative, the $N$-fold product-measure detection
probability is nonnegative. -/
theorem quantumRulerDetectionProbDensity_nonneg (μ : Measure X) (i : Fin N)
    {ψ_sq : (Fin N → X) → ℝ} {φ_sq : X → ℝ}
    (hψ : ∀ y : Fin N → X, 0 ≤ ψ_sq y) (hφ : ∀ x : X, 0 ≤ φ_sq x) :
    0 ≤ quantumRulerDetectionProbDensity μ i ψ_sq φ_sq :=
  integral_nonneg fun y ↦ mul_nonneg (hψ y) (hφ (y i))

/-- Coordinate marginal factorization: the detection probability at ruler particle $i$ equals the
integral of $\rho_A$ against the $i$-th coordinate pushforward marginal
$\mu_R.\mathrm{map}\,(y \mapsto y_i)$. -/
theorem quantumRulerDetectionProb_eq_integral_map (μ_R : Measure (Fin N → X)) (i : Fin N)
    {ρ_A : X → ℝ} (hρ : AEStronglyMeasurable ρ_A (μ_R.map fun y : Fin N → X ↦ y i)) :
    quantumRulerDetectionProb μ_R i ρ_A =
      ∫ x : X, ρ_A x ∂(μ_R.map fun y : Fin N → X ↦ y i) :=
  (integral_map (measurable_pi_apply i).aemeasurable hρ).symm

/-- Localized point-mass ruler limit: when the ruler configuration measure is a Dirac measure
$\delta_{X_{\mathrm{ruler}}}$ concentrated at $X_{\mathrm{ruler}} : \mathrm{Fin}\,N \to X$, the
detection probability at particle $i$ equals $\rho_A(X_{\mathrm{ruler}, i})$. -/
@[simp, grind =]
theorem quantumRulerDetectionProb_dirac (X_ruler : Fin N → X) (i : Fin N) (ρ_A : X → ℝ)
    [MeasurableSingletonClass (Fin N → X)] :
    quantumRulerDetectionProb (Measure.dirac X_ruler) i ρ_A = ρ_A (X_ruler i) := by
  rw [quantumRulerDetectionProb_def, integral_dirac]

/-- Marginal Dirac localization: if the $i$-th coordinate marginal of $\mu_R$ is the Dirac measure
$\delta_{x_i}$ at $x_i \in X$ and $\rho_A$ is strongly measurable, then
`quantumRulerDetectionProb μ_R i ρ_A = ρ_A x_i`. -/
theorem quantumRulerDetectionProb_of_map_eq_dirac (μ_R : Measure (Fin N → X)) (i : Fin N)
    {ρ_A : X → ℝ} (hρ : StronglyMeasurable ρ_A) (x_i : X)
    (hmap : μ_R.map (fun y : Fin N → X ↦ y i) = Measure.dirac x_i) :
    quantumRulerDetectionProb μ_R i ρ_A = ρ_A x_i := by
  rw [quantumRulerDetectionProb_eq_integral_map μ_R i hρ.aestronglyMeasurable, hmap,
    integral_dirac' ρ_A x_i hρ]

/-- Sequential dense-limit convergence: for any sequence of ruler configuration measures
$(\mu_{R, n})_{n \in \mathbb{N}}$ such that $\rho_A$ is a.e. strongly measurable with respect to
each $i$-th marginal and the marginal integrals $\int \rho_A\,d((\mu_{R, n})_i)$ converge to
$\rho_A(x_i)$, the detection probabilities `quantumRulerDetectionProb (μ_R n) i ρ_A` converge to
$\rho_A(x_i)$. -/
theorem tendsto_quantumRulerDetectionProb_of_tendsto_marginal
    (μ_R : ℕ → Measure (Fin N → X)) (i : Fin N) (ρ_A : X → ℝ) (x_i : X)
    (hρ : ∀ n : ℕ, AEStronglyMeasurable ρ_A ((μ_R n).map fun y : Fin N → X ↦ y i))
    (htendsto :
      Tendsto (fun n : ℕ ↦ ∫ x : X, ρ_A x ∂((μ_R n).map fun y : Fin N → X ↦ y i))
        atTop (𝓝 (ρ_A x_i))) :
    Tendsto (fun n : ℕ ↦ quantumRulerDetectionProb (μ_R n) i ρ_A) atTop (𝓝 (ρ_A x_i)) :=
  htendsto.congr' (Eventually.of_forall fun n ↦
    (quantumRulerDetectionProb_eq_integral_map (μ_R n) i (hρ n)).symm)

end QuantumRuler

/-! ### Appendix A (Equation (35)): Complex Wave-Function Bridge -/

section WaveFunctionBridge

variable {N : ℕ} {X : Type*} [MeasurableSpace X]

/-- The spin-flip detection probability at the $i$-th particle of an $N$-particle quantum ruler
expressed directly in terms of the complex ruler wave function
$\psi_R : (\mathrm{Fin}\,N \to X) \to \mathbb{C}$ and measured particle wave function
$\varphi_A : X \to \mathbb{C}$ (Appendix A, Equation (35)):
$P[d(O, A) = i] = \int \prod_{j=1}^N d\mu(y_j)\, \|\psi_R(y)\|^2 \|\varphi_A(y_i)\|^2$. -/
noncomputable def quantumRulerWaveDetectionProb (μ : Measure X) (i : Fin N)
    (ψ_R : (Fin N → X) → ℂ) (φ_A : X → ℂ) : ℝ :=
  quantumRulerDetectionProbDensity μ i (fun y ↦ ‖ψ_R y‖ ^ 2) (fun x ↦ ‖φ_A x‖ ^ 2)

/-- Equational unfolding of `quantumRulerWaveDetectionProb`. -/
theorem quantumRulerWaveDetectionProb_def (μ : Measure X) (i : Fin N)
    (ψ_R : (Fin N → X) → ℂ) (φ_A : X → ℂ) :
    quantumRulerWaveDetectionProb μ i ψ_R φ_A =
      quantumRulerDetectionProbDensity μ i (fun y ↦ ‖ψ_R y‖ ^ 2) (fun x ↦ ‖φ_A x‖ ^ 2) :=
  rfl

/-- The complex wave-function detection probability is always nonnegative. -/
theorem quantumRulerWaveDetectionProb_nonneg (μ : Measure X) (i : Fin N)
    (ψ_R : (Fin N → X) → ℂ) (φ_A : X → ℂ) :
    0 ≤ quantumRulerWaveDetectionProb μ i ψ_R φ_A :=
  quantumRulerDetectionProbDensity_nonneg μ i (fun y ↦ sq_nonneg ‖ψ_R y‖)
    (fun x ↦ sq_nonneg ‖φ_A x‖)

omit [MeasurableSpace X] in
/-- Squared modulus of a real-valued product wave function formed from nonnegative coordinate
densities $f_j : X \to \mathbb{R}$:
$\left\|\prod_{j=1}^N \sqrt{f_j(y_j)}\right\|^2 = \prod_{j=1}^N f_j(y_j)$. -/
theorem norm_sq_prod_ofReal_sqrt {f : Fin N → X → ℝ} (hf : ∀ j : Fin N, ∀ x : X, 0 ≤ f j x)
    (y : Fin N → X) :
    ‖∏ j : Fin N, (Real.sqrt (f j (y j)) : ℂ)‖ ^ 2 = ∏ j : Fin N, f j (y j) := by
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hf j (y j))]

/-- Bridge from a separable square-root product wave function
$\psi_R(y) = \prod_{j=1}^N \sqrt{f_j(y_j)}$ to the product-density detection probability
with joint ruler density $\prod_{j=1}^N f_j(y_j)$ and particle density $\|\varphi_A(x)\|^2$. -/
theorem quantumRulerWaveDetectionProb_prod_sqrt (μ : Measure X) (i : Fin N)
    {f : Fin N → X → ℝ} (hf : ∀ j : Fin N, ∀ x : X, 0 ≤ f j x) (φ_A : X → ℂ) :
    quantumRulerWaveDetectionProb μ i
        (fun y ↦ ∏ j : Fin N, (Real.sqrt (f j (y j)) : ℂ)) φ_A =
      quantumRulerDetectionProbDensity μ i
        (fun y ↦ ∏ j : Fin N, f j (y j)) (fun x ↦ ‖φ_A x‖ ^ 2) := by
  rw [quantumRulerWaveDetectionProb_def, quantumRulerDetectionProbDensity_def,
    quantumRulerDetectionProbDensity_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [norm_sq_prod_ofReal_sqrt hf y]

end WaveFunctionBridge

/-! ### Product-Gaussian Marginalization and Standard-Normal Change of Variables -/

section GaussianMarginalization

private lemma integrable_pi_prod_gaussianPDFReal (M : ℕ) (μ : Fin M → ℝ) (v : ℝ≥0) :
    Integrable (fun z : Fin M → ℝ ↦ ∏ k : Fin M, gaussianPDFReal (μ k) v (z k))
      (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)) := by
  induction M with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
  | succ M ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
      have hmp :
          MeasurePreserving e.symm
            ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)))
            (Measure.pi fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) :=
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
      dsimp only [Function.comp_def]
      have h_eq :
          (fun p : ℝ × (Fin M → ℝ) ↦
            ∏ k : Fin (M + 1), gaussianPDFReal (μ k) v (e.symm p k)) =
            (fun p : ℝ × (Fin M → ℝ) ↦
              gaussianPDFReal (μ 0) v p.1 *
                ∏ k : Fin M, gaussianPDFReal (μ k.succ) v (p.2 k)) := by
        funext ⟨x, z⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [h_eq]
      exact (integrable_gaussianPDFReal (μ 0) v).mul_prod (ih fun k ↦ μ k.succ)

/-- The $M$-fold product of one-dimensional Gaussian probability density functions with nonzero
variance $v \neq 0$ integrates to $1$ with respect to the product Lebesgue measure on
$\mathrm{Fin}\,M \to \mathbb{R}$. -/
theorem integral_pi_prod_gaussianPDFReal_eq_one (M : ℕ) (μ : Fin M → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    ∫ z : Fin M → ℝ, (∏ k : Fin M, gaussianPDFReal (μ k) v (z k))
      ∂(Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)) = 1 := by
  induction M with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
      simp [Measure.real_def]
  | succ M ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
      have hmp :
          MeasurePreserving e.symm
            ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)))
            (Measure.pi fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) :=
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.integral_comp'
        (fun y : Fin (M + 1) → ℝ ↦ ∏ k : Fin (M + 1), gaussianPDFReal (μ k) v (y k))]
      have h_eq :
          (fun p : ℝ × (Fin M → ℝ) ↦
            ∏ k : Fin (M + 1), gaussianPDFReal (μ k) v (e.symm p k)) =
            (fun p : ℝ × (Fin M → ℝ) ↦
              gaussianPDFReal (μ 0) v p.1 *
                ∏ k : Fin M, gaussianPDFReal (μ k.succ) v (p.2 k)) := by
        funext ⟨x, z⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [h_eq, integral_prod _
        ((integrable_gaussianPDFReal (μ 0) v).mul_prod (integrable_pi_prod_gaussianPDFReal M
          (fun k ↦ μ k.succ) v))]
      simp_rw [integral_const_mul, ih fun k ↦ μ k.succ, mul_one]
      exact integral_gaussianPDFReal_eq_one (μ 0) hv

/-- Coordinate marginalization for an $N$-particle product-Gaussian quantum ruler: integrating the
$N$-fold product density $\prod_{j=1}^N \mathcal{N}(X_j, v)(y_j)\,\rho_A(y_i)$ against product
Lebesgue measure on $\mathrm{Fin}\,N \to \mathbb{R}$ reduces to the single-coordinate Gaussian
integral $\int_{\mathbb{R}} \mathcal{N}(X_i, v)(x)\,\rho_A(x)\,dx$. -/
theorem quantumRulerDetectionProbDensity_prod_gaussianPDFReal {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ρ_A : ℝ → ℝ}
    (hρ : Integrable (fun x : ℝ ↦ gaussianPDFReal (X_ruler i) v x * ρ_A x)) :
    quantumRulerDetectionProbDensity volume i
        (fun y ↦ ∏ j : Fin N, gaussianPDFReal (X_ruler j) v (y j)) ρ_A =
      ∫ x : ℝ, gaussianPDFReal (X_ruler i) v x * ρ_A x := by
  cases N with
  | zero => exact i.elim0
  | succ M =>
      rw [quantumRulerDetectionProbDensity_def]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) i
      have hmp :
          MeasurePreserving e.symm
            ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)))
            (Measure.pi fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) :=
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) i).symm
      rw [← hmp.integral_comp'
        (fun y : Fin (M + 1) → ℝ ↦
          (∏ j : Fin (M + 1), gaussianPDFReal (X_ruler j) v (y j)) * ρ_A (y i))]
      have h_eq :
          (fun p : ℝ × (Fin M → ℝ) ↦
            (∏ j : Fin (M + 1), gaussianPDFReal (X_ruler j) v (e.symm p j)) *
              ρ_A (e.symm p i)) =
            (fun p : ℝ × (Fin M → ℝ) ↦
              (gaussianPDFReal (X_ruler i) v p.1 * ρ_A p.1) *
                ∏ k : Fin M, gaussianPDFReal (X_ruler (i.succAbove k)) v (p.2 k)) := by
        funext ⟨x, z⟩
        rw [Fin.prod_univ_succAbove _ i]
        have hi : e.symm (x, z) i = x := by
          simp [e]
        have hs : ∀ k : Fin M, e.symm (x, z) (i.succAbove k) = z k := fun k ↦ by
          simp [e]
        simp only [hi, hs]
        ring
      have h_tail_int :
          Integrable (fun z : Fin M → ℝ ↦
            ∏ k : Fin M, gaussianPDFReal (X_ruler (i.succAbove k)) v (z k))
            (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)) :=
        integrable_pi_prod_gaussianPDFReal M (fun k ↦ X_ruler (i.succAbove k)) v
      rw [h_eq, integral_prod _ (hρ.mul_prod h_tail_int)]
      simp_rw [integral_const_mul,
        integral_pi_prod_gaussianPDFReal_eq_one M (fun k ↦ X_ruler (i.succAbove k)) hv, mul_one]

/-- Bounded-measurable variant of `quantumRulerDetectionProbDensity_prod_gaussianPDFReal`. -/
theorem quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ρ_A : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_A volume) (hρ_bdd : ∃ C : ℝ, ∀ x : ℝ, |ρ_A x| ≤ C) :
    quantumRulerDetectionProbDensity volume i
        (fun y ↦ ∏ j : Fin N, gaussianPDFReal (X_ruler j) v (y j)) ρ_A =
      ∫ x : ℝ, gaussianPDFReal (X_ruler i) v x * ρ_A x := by
  obtain ⟨C, hC⟩ := hρ_bdd
  have hρ_int : Integrable (fun x : ℝ ↦ gaussianPDFReal (X_ruler i) v x * ρ_A x) := by
    simpa [mul_comm] using
      (integrable_gaussianPDFReal (X_ruler i) v).bdd_mul hρ_meas
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  exact quantumRulerDetectionProbDensity_prod_gaussianPDFReal i X_ruler hv hρ_int

/-- Complex wave-function marginalization for a product-Gaussian ruler state
$\psi_R(y) = \prod_{j=1}^N \sqrt{\mathcal{N}(X_j, v)(y_j)}$ and bounded a.e. strongly measurable
particle wave function $\varphi_A : \mathbb{R} \to \mathbb{C}$. -/
theorem quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {φ_A : ℝ → ℂ}
    (hφ_meas : AEStronglyMeasurable φ_A volume) (hφ_bdd : ∃ C : ℝ, ∀ x : ℝ, ‖φ_A x‖ ≤ C) :
    quantumRulerWaveDetectionProb volume i
        (fun y ↦ ∏ j : Fin N, (Real.sqrt (gaussianPDFReal (X_ruler j) v (y j)) : ℂ)) φ_A =
      ∫ x : ℝ, gaussianPDFReal (X_ruler i) v x * ‖φ_A x‖ ^ 2 := by
  rw [quantumRulerWaveDetectionProb_prod_sqrt volume i
    (fun j x ↦ gaussianPDFReal_nonneg (X_ruler j) v x) φ_A]
  obtain ⟨C, hC⟩ := hφ_bdd
  refine quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd i X_ruler hv
    (hφ_meas.norm.pow 2) ⟨C ^ 2, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

/-- Total detection probability for a unit-density particle ($\varphi_A(x) = 1$) equals $1$,
confirming $L^2(\mathbb{R}^N)$ unit normalization of the product-Gaussian ruler wave function. -/
theorem quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal_const_one {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    quantumRulerWaveDetectionProb volume i
        (fun y ↦ ∏ j : Fin N, (Real.sqrt (gaussianPDFReal (X_ruler j) v (y j)) : ℂ))
        (fun _ ↦ 1) = 1 := by
  rw [quantumRulerWaveDetectionProb_prod_sqrt_gaussianPDFReal i X_ruler hv
    aestronglyMeasurable_const ⟨1, fun _ ↦ by simp⟩]
  simp [integral_gaussianPDFReal_eq_one (X_ruler i) hv]

/-- Standardization change of variables for a Gaussian integral: for nonzero variance $v \neq 0$
and any a.e. strongly measurable $\rho_A : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} \mathcal{N}(\mu, v)(x)\,\rho_A(x)\,dx =
\int_{\mathbb{R}} \mathcal{N}(0, 1)(z)\,\rho_A(\mu + \sqrt{v}\,z)\,dz$. -/
theorem integral_gaussianPDFReal_mul_eq_std (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ρ_A : ℝ → ℝ}
    (hρ : AEStronglyMeasurable ρ_A volume) :
    ∫ x : ℝ, gaussianPDFReal μ v x * ρ_A x =
      ∫ z : ℝ, gaussianPDFReal 0 1 z * ρ_A (μ + √(v : ℝ) * z) := by
  have h_map :
      (gaussianReal 0 1).map (fun z : ℝ ↦ μ + √(v : ℝ) * z) = gaussianReal μ v := by
    have h_comp :
        (fun z : ℝ ↦ μ + √(v : ℝ) * z) = (fun w : ℝ ↦ μ + w) ∘ (fun z : ℝ ↦ √(v : ℝ) * z) := rfl
    rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have h_lhs :
      ∫ x : ℝ, gaussianPDFReal μ v x * ρ_A x = ∫ x : ℝ, ρ_A x ∂(gaussianReal μ v) := by
    simpa [smul_eq_mul] using (integral_gaussianReal_eq_integral_smul (μ := μ) (f := ρ_A) hv).symm
  have h_rhs :
      ∫ z : ℝ, gaussianPDFReal 0 1 z * ρ_A (μ + √(v : ℝ) * z) =
        ∫ z : ℝ, ρ_A (μ + √(v : ℝ) * z) ∂(gaussianReal 0 1) := by
    simpa [smul_eq_mul] using
      (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
        (f := fun z : ℝ ↦ ρ_A (μ + √(v : ℝ) * z)) one_ne_zero).symm
  rw [h_lhs, h_rhs, ← h_map, integral_map (by fun_prop)]
  rw [h_map]
  exact hρ.mono_ac (gaussianReal_absolutelyContinuous μ hv)

end GaussianMarginalization

/-! ### Appendix A: Gaussian Dense-Limit Theorem ($\sigma \to 0^+$) -/

section GaussianDenseLimit

/-- **Gaussian dense-limit theorem for measurement densities** (Appendix A, lines 1247–1256):
if the ruler particles have product-Gaussian distributions centered at $X_{\mathrm{ruler}}$ with
nonzero variances $v_n \to 0$, and $\rho_A : \mathbb{R} \to \mathbb{R}$ is continuous and bounded,
then the spin-flip detection probability at index $i$ converges to
$\rho_A(X_{\mathrm{ruler}, i})$. -/
theorem tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℕ → ℝ≥0} (hv_ne : ∀ n : ℕ, v n ≠ 0)
    (hv_lim : Tendsto (fun n : ℕ ↦ (v n : ℝ)) atTop (𝓝 0)) {ρ_A : ℝ → ℝ}
    (hρ_cont : Continuous ρ_A) (hρ_bdd : ∃ C : ℝ, ∀ x : ℝ, |ρ_A x| ≤ C) :
    Tendsto
      (fun n : ℕ ↦
        quantumRulerDetectionProbDensity volume i
          (fun y ↦ ∏ j : Fin N, gaussianPDFReal (X_ruler j) (v n) (y j)) ρ_A)
      atTop (𝓝 (ρ_A (X_ruler i))) := by
  obtain ⟨C, hC⟩ := hρ_bdd
  have h_eq :
      ∀ n : ℕ,
        quantumRulerDetectionProbDensity volume i
            (fun y ↦ ∏ j : Fin N, gaussianPDFReal (X_ruler j) (v n) (y j)) ρ_A =
          ∫ z : ℝ, gaussianPDFReal 0 1 z * ρ_A (X_ruler i + √(v n : ℝ) * z) := fun n ↦ by
    rw [quantumRulerDetectionProbDensity_prod_gaussianPDFReal_of_bdd i X_ruler (hv_ne n)
      hρ_cont.aestronglyMeasurable ⟨C, hC⟩,
      integral_gaussianPDFReal_mul_eq_std (X_ruler i) (hv_ne n) hρ_cont.aestronglyMeasurable]
  simp_rw [h_eq]
  have h_lim_val :
      ∫ z : ℝ, gaussianPDFReal 0 1 z * ρ_A (X_ruler i) = ρ_A (X_ruler i) := by
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  rw [← h_lim_val]
  refine tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ gaussianPDFReal 0 1 z * C)
    (fun n ↦ ?_) ((integrable_gaussianPDFReal 0 1).mul_const C)
    (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · exact ((stronglyMeasurable_gaussianPDFReal 0 1).mul
      (hρ_cont.comp (by fun_prop)).stronglyMeasurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
    exact mul_le_mul_of_nonneg_left (hC _) (gaussianPDFReal_nonneg 0 1 z)
  · have h_sqrt : Tendsto (fun n : ℕ ↦ √(v n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv_lim
    have h_arg : Tendsto (fun n : ℕ ↦ X_ruler i + √(v n : ℝ) * z) atTop (𝓝 (X_ruler i)) := by
      simpa using tendsto_const_nhds.add (h_sqrt.mul tendsto_const_nhds)
    exact tendsto_const_nhds.mul ((hρ_cont.tendsto (X_ruler i)).comp h_arg)

/-- **Gaussian dense-limit theorem for complex wave functions** (Appendix A, lines 1247–1256):
for any continuous bounded particle wave function $\varphi_A : \mathbb{R} \to \mathbb{C}$ and
sequence of product-Gaussian ruler wave functions
$\psi_{R, n}(y) = \prod_{j=1}^N \sqrt{\mathcal{N}(X_j, v_n)(y_j)}$ with $v_n \neq 0$ and
$v_n \to 0$, the spin-flip detection probability `quantumRulerWaveDetectionProb` at index $i$
converges to $\|\varphi_A(X_{\mathrm{ruler}, i})\|^2$. -/
theorem tendsto_quantumRulerWaveDetectionProb_gaussian_denseLimit {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → ℝ) {v : ℕ → ℝ≥0} (hv_ne : ∀ n : ℕ, v n ≠ 0)
    (hv_lim : Tendsto (fun n : ℕ ↦ (v n : ℝ)) atTop (𝓝 0)) {φ_A : ℝ → ℂ}
    (hφ_cont : Continuous φ_A) (hφ_bdd : ∃ C : ℝ, ∀ x : ℝ, ‖φ_A x‖ ≤ C) :
    Tendsto
      (fun n : ℕ ↦
        quantumRulerWaveDetectionProb volume i
          (fun y ↦ ∏ j : Fin N, (Real.sqrt (gaussianPDFReal (X_ruler j) (v n) (y j)) : ℂ))
          φ_A)
      atTop (𝓝 (‖φ_A (X_ruler i)‖ ^ 2)) := by
  have h_eq :
      ∀ n : ℕ,
        quantumRulerWaveDetectionProb volume i
            (fun y ↦ ∏ j : Fin N, (Real.sqrt (gaussianPDFReal (X_ruler j) (v n) (y j)) : ℂ))
            φ_A =
          quantumRulerDetectionProbDensity volume i
            (fun y ↦ ∏ j : Fin N, gaussianPDFReal (X_ruler j) (v n) (y j))
            (fun x ↦ ‖φ_A x‖ ^ 2) := fun n ↦
    quantumRulerWaveDetectionProb_prod_sqrt volume i
      (fun j x ↦ gaussianPDFReal_nonneg (X_ruler j) (v n) x) φ_A
  simp_rw [h_eq]
  obtain ⟨C, hC⟩ := hφ_bdd
  exact tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit i X_ruler hv_ne hv_lim
    (hφ_cont.norm.pow 2) ⟨C ^ 2, fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩

/-- **Appendix A(ii) localization support lemma (`b2.tex`, lines 1192–1200)**: if the ruler
distribution $\mu_R$ is supported inside $L^N$ (i.e., $\mu_R((Set.univ.pi (\text{fun } \_ \mapsto
L))^c) = 0$) and the particle density $\rho_A$ vanishes on $L$, then the spin-flip detection
probability at every ruler site $i$ is $0$. -/
theorem quantumRulerDetectionProb_eq_zero_of_support_subset {N : ℕ} {X : Type*}
    [MeasurableSpace X] (μ_R : Measure (Fin N → X)) (i : Fin N) (L : Set X) (ρ_A : X → ℝ)
    (hsupp : μ_R (Set.univ.pi (fun _ : Fin N ↦ L))ᶜ = 0) (hvanish : ∀ x ∈ L, ρ_A x = 0) :
    quantumRulerDetectionProb μ_R i ρ_A = 0 := by
  rw [quantumRulerDetectionProb_def]
  refine integral_eq_zero_of_ae ?_
  have h_ae : ∀ᵐ y : Fin N → X ∂μ_R, y ∈ Set.univ.pi (fun _ : Fin N ↦ L) :=
    ae_iff.mpr hsupp
  filter_upwards [h_ae] with y hy
  exact hvanish (y i) (Set.mem_univ_pi.mp hy i)

/-- **3-D Gaussian dense-limit theorem (Appendix A, $\mathbb{R}^3$ specialization, `b2.tex`,
lines 1185–1256)**: for $N$ ruler particles in $\mathbb{R}^3$ (`Fin 3 → ℝ`) with independent
isotropic 3-D Gaussian distributions centered at $X_{\mathrm{ruler}} : \mathrm{Fin}\,N \to
(\mathrm{Fin}\,3 \to \mathbb{R})$ of variance $v_n \to 0^+$, and any continuous bounded density
$\rho_A : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{R}$, the spin-flip detection probability
at site $i$ converges to $\rho_A(X_{\mathrm{ruler}, i})$. -/
theorem tendsto_quantumRulerDetectionProb_gaussian_denseLimit_fin3 {N : ℕ} (i : Fin N)
    (X_ruler : Fin N → (Fin 3 → ℝ)) {v : ℕ → ℝ≥0}
    (hv_lim : Tendsto (fun n : ℕ ↦ (v n : ℝ)) atTop (𝓝 0))
    {ρ_A : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ_A)
    (hρ_bdd : ∃ C : ℝ, ∀ x : Fin 3 → ℝ, |ρ_A x| ≤ C) :
    Tendsto
      (fun n : ℕ ↦
        quantumRulerDetectionProb
          (Measure.pi fun j : Fin N ↦ Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler j k) (v n))
          i ρ_A)
      atTop (𝓝 (ρ_A (X_ruler i))) := by
  obtain ⟨C, hC⟩ := hρ_bdd
  have h_map : ∀ n : ℕ,
      (Measure.pi fun j : Fin N ↦ Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler j k) (v n)).map
        (fun y : Fin N → (Fin 3 → ℝ) ↦ y i) =
      Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler i k) (v n) := fun n ↦
    (MeasureTheory.measurePreserving_eval
      (fun j : Fin N ↦ Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler j k) (v n)) i).map_eq
  let std3 : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
  have h_std_map : ∀ n : ℕ,
      std3.map (fun z : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ X_ruler i k + √(v n : ℝ) * z k) =
        Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler i k) (v n) := fun n ↦ by
    have h1 : ∀ k : Fin 3,
        (gaussianReal 0 1).map (fun z : ℝ ↦ X_ruler i k + √(v n : ℝ) * z) =
          gaussianReal (X_ruler i k) (v n) := fun k ↦ by
      have hcomp : (fun z : ℝ ↦ X_ruler i k + √(v n : ℝ) * z) =
          (fun w : ℝ ↦ X_ruler i k + w) ∘ (fun z : ℝ ↦ √(v n : ℝ) * z) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg (v n))]
    have hpi := MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ gaussianReal 0 1)
      (f := fun k : Fin 3 ↦ fun z : ℝ ↦ X_ruler i k + √(v n : ℝ) * z)
      (fun k ↦ (by fun_prop : Measurable _).aemeasurable)
    simpa [std3, h1] using hpi
  have h_eq : ∀ n : ℕ,
      quantumRulerDetectionProb
          (Measure.pi fun j : Fin N ↦ Measure.pi fun k : Fin 3 ↦ gaussianReal (X_ruler j k) (v n))
          i ρ_A =
        ∫ z : Fin 3 → ℝ, ρ_A (fun k ↦ X_ruler i k + √(v n : ℝ) * z k) ∂std3 := fun n ↦ by
    rw [quantumRulerDetectionProb_eq_integral_map _ i hρ_cont.aestronglyMeasurable, h_map n,
      ← h_std_map n,
      integral_map (continuous_pi fun k ↦ by fun_prop).measurable.aemeasurable
        hρ_cont.aestronglyMeasurable]
  simp_rw [h_eq]
  have h_lim_val : ∫ _ : Fin 3 → ℝ, ρ_A (X_ruler i) ∂std3 = ρ_A (X_ruler i) := by
    simp [std3]
  rw [← h_lim_val]
  refine tendsto_integral_of_dominated_convergence (fun _ : Fin 3 → ℝ ↦ C)
    (fun n ↦ (hρ_cont.comp (continuous_pi fun k ↦ by fun_prop)).aestronglyMeasurable)
    (integrable_const C) (fun n ↦ ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC _)
    (ae_of_all _ fun z ↦ ?_)
  have h_sqrt : Tendsto (fun n : ℕ ↦ √(v n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv_lim
  have h_arg : Tendsto (fun n : ℕ ↦ fun k : Fin 3 ↦ X_ruler i k + √(v n : ℝ) * z k)
      atTop (𝓝 (X_ruler i)) := by
    rw [tendsto_pi_nhds]
    intro k
    simpa using tendsto_const_nhds.add (h_sqrt.mul tendsto_const_nhds)
  exact (hρ_cont.tendsto (X_ruler i)).comp h_arg

end GaussianDenseLimit

end Papers.arxiv_1803_04916
