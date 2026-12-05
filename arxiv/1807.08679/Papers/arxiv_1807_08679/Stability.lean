module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Bansode, Sharad Jadhav, Mukesh
   Patil, Navdeep Singh, "On a Potential Game-theoretic Approach to Event-triggered Distributed
   Resource Allocation", arXiv:1807.08679v1, https://arxiv.org/abs/1807.08679v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1807_08679.Replicator

/-!
# Event-Triggered Fitness Consensus, Lyapunov Stability, and Component Decomposition

Formalizes Section 4.1 (Eq. (14)) and Section 4.2 (Section 4.2.1, Theorem 4.1, Corollary 4.2, and
Section 4.2.2) of Bansode, Jadhav, Patil, and Singh (`arXiv:1807.08679v1`):
1. The event-triggered fitness consensus vector field $\dot{f} = -N(p)\hat{f} = -N(p)f - N(p)e$
   (`eventTriggeredFitnessField`, `eventTriggeredFitnessField_eq_sub_error`).
2. The quadratic Lyapunov candidate $V(f) = \frac{1}{2} f^\top \Pi^{-1} f$ (Eq. (15)) and its
   shifted disagreement counterpart $\tilde{V}(f) = \frac{1}{2}(f - \bar{f}\mathbf{1}_V)^\top
   \Pi^{-1}(f - \bar{f}\mathbf{1}_V)$ (`shiftedLyapunovCandidate`), with positive definiteness
   and exact right-hand derivatives along event-triggered trajectories
   (`hasDerivWithinAt_lyapunovCandidate`, `hasDerivAt_lyapunovCandidate`,
   `hasDerivWithinAt_shiftedLyapunovCandidate`).
3. Exact weighted Lyapunov dissipation (`neg_dotProduct_stateLaplacian_sub_le`,
   `lyapunov_dissipation_bound`, `shifted_lyapunov_dissipation_bound`), its uniform-simplex
   corollary (`lyapunov_dissipation_bound_on_simplex`), and time-varying right-derivative
   exponential decay (`lyapunovCandidate_exp_decay_of_dissipation`,
   `lyapunovCandidate_exp_decay_along_eventTriggered`,
   `shiftedLyapunovCandidate_exp_decay_along_eventTriggered`) via
   `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`.
4. Zero-dissipation characterization for Corollary 4.2: the shifted disagreement Lyapunov
   derivative $\dot{\tilde{V}}(f) = 0 \iff \forall i, f_i = \bar{f}$ with $e_i = 0$ on
   non-isolated vertices and $N(p)(f + e) = 0$ (`shifted_dissipation_eq_zero_iff_consensus`,
   `hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff`), together with the algebraic
   characterizations (`dissipation_eq_zero_iff`, `dissipation_eq_zero_iff_consensus`).
5. Connected-component decomposition of $L(p)$ (`stateLaplacian_mulVec_apply_eq_componentSum`,
   `dotProduct_stateLaplacian_mulVec_eq_sum_components`) and stationarity of isolated / abandoned
   strategies $p_i = 0$ (`stateLaplacian_row_col_zero_of_coord_zero`, Section 4.2.2).
6. Concrete counterexamples on `Fin 2` (`theorem2_unweighted_counterexample`,
   `theorem2_consensus_counterexample`, and `cor1_unshifted_counterexample`) documenting the
   omitted edge weights $p_i p_j$, the disagreement-subspace restriction $f \perp \mathbf{1}_n$,
   and the failure of unshifted Corollary 4.2 under uncentered triggers.

## Main declarations

- `eventTriggeredFitnessField` (`_def`, `_apply`, `eventTriggeredFitnessField_eq_sub_error`)
- `lyapunovCandidate` (`_def`, `lyapunovCandidate_nonneg`, `lyapunovCandidate_eq_zero_iff`,
  `hasDerivWithinAt_lyapunovCandidate`, `hasDerivAt_lyapunovCandidate`)
- `shiftedLyapunovCandidate` (`_def`, `shiftedLyapunovCandidate_nonneg`,
  `shiftedLyapunovCandidate_eq_zero_iff`, `hasDerivWithinAt_shiftedLyapunovCandidate`)
- `weightedDegree` (`_def`, `weightedDegree_eq_stateLaplacian_diag`,
  `weightedDegree_le_of_mem_populationSimplex`), `neg_dotProduct_stateLaplacian_sub_le`,
  `lyapunov_dissipation_bound`, `shifted_lyapunov_dissipation_bound`,
  `lyapunov_dissipation_bound_on_simplex`, `lyapunovCandidate_exp_decay_of_dissipation`,
  `lyapunovCandidate_exp_decay_along_eventTriggered`,
  `shiftedLyapunovCandidate_exp_decay_along_eventTriggered`
- `dissipation_eq_zero_iff`, `dissipation_eq_zero_iff_consensus`,
  `shifted_dissipation_eq_zero_iff_consensus`,
  `hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff`
- `stateLaplacian_mulVec_apply_eq_componentSum`,
  `dotProduct_stateLaplacian_mulVec_eq_sum_components`,
  `stateLaplacian_row_col_zero_of_coord_zero`
- `theorem2_unweighted_counterexample`, `theorem2_consensus_counterexample`,
  `cor1_unshifted_counterexample`

## Source correspondence

`ieee_temp.tex` (`arXiv:1807.08679v1`):
- Section 4.1 (Eq. (14) and unnumbered error expansion on line 263): `eventTriggeredFitnessField`,
  `eventTriggeredFitnessField_eq_sub_error`.
- Section 4.2.1 (Theorem 4.1, Eqs. (15)–(17)): `lyapunovCandidate`, `shiftedLyapunovCandidate`,
  `hasDerivWithinAt_lyapunovCandidate`, `hasDerivWithinAt_shiftedLyapunovCandidate`,
  `weightedDegree`, `neg_dotProduct_stateLaplacian_sub_le`, `lyapunov_dissipation_bound`,
  `shifted_lyapunov_dissipation_bound`, `lyapunov_dissipation_bound_on_simplex`,
  `lyapunovCandidate_exp_decay_of_dissipation`,
  `lyapunovCandidate_exp_decay_along_eventTriggered`,
  `shiftedLyapunovCandidate_exp_decay_along_eventTriggered`.
- Section 4.2.1, Corollary 4.2: `dissipation_eq_zero_iff`, `dissipation_eq_zero_iff_consensus`,
  `shifted_dissipation_eq_zero_iff_consensus`,
  `hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff`, `cor1_unshifted_counterexample`.
- Section 4.2.2: `stateLaplacian_mulVec_apply_eq_componentSum`,
  `dotProduct_stateLaplacian_mulVec_eq_sum_components`,
  `stateLaplacian_row_col_zero_of_coord_zero`.

## Formalization notes

- In Theorem 4.1 (unnumbered expansion on line 298 and Eqs. (16)–(17)), expanding $-f^\top L(p) e$
  omits the state-dependent edge weights $p_i p_j$ from Eq. (6), replacing
  $\sum_{j \in \mathcal{N}_i} p_i p_j$ by $|\mathcal{N}_i|$; `theorem2_unweighted_counterexample`
  exhibits a concrete instance on $K_2$ with $p = (10, 10)$ where the unweighted trigger holds
  strictly yet $\dot{V}(f) = 2400 > 0$.
- In Theorem 4.1 (unnumbered Fiedler inequality on line 292), $f^\top L(p) f \ge \lambda_2 f^\top f$
  holds on the disagreement subspace $f \perp \mathbf{1}_n$ rather than for arbitrary
  $f \in \mathbb{R}^n$ (`theorem2_consensus_counterexample`).
- In Corollary 4.2, the unshifted derivative $\dot{V}(f) = 0$ can vanish away from consensus even
  under the repaired weighted uncentered trigger rule (`cor1_unshifted_counterexample`); passing
  to the shifted disagreement Lyapunov candidate $\tilde{V}(f)$ and disagreement trigger restores
  $\dot{\tilde{V}}(f) = 0 \iff \forall i, f_i = \bar{f}$ with $N(p)(f + e) = 0$
  (`shifted_dissipation_eq_zero_iff_consensus`).
-/

public section

open Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_1807_08679

/-! ### Event-Triggered Fitness Vector Field -/

section EventTriggeredField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Event-triggered fitness consensus vector field $\dot{f} = -N(p)\hat{f}$ from Eq. (14),
evaluated at sampled fitness vector `f_hat`. -/
@[expose] noncomputable def eventTriggeredFitnessField (G : SimpleGraph V) (P : Matrix V V ℝ)
    (p f_hat : V → ℝ) : V → ℝ :=
  -(fitnessOperator G P p *ᵥ f_hat)

/-- Definitional expansion of `eventTriggeredFitnessField`. -/
theorem eventTriggeredFitnessField_def (G : SimpleGraph V) (P : Matrix V V ℝ)
    (p f_hat : V → ℝ) :
    eventTriggeredFitnessField G P p f_hat = -(fitnessOperator G P p *ᵥ f_hat) := rfl

/-- Coordinate evaluation of `eventTriggeredFitnessField`. -/
@[simp, grind =]
theorem eventTriggeredFitnessField_apply (G : SimpleGraph V) (P : Matrix V V ℝ)
    (p f_hat : V → ℝ) (i : V) :
    eventTriggeredFitnessField G P p f_hat i = -(fitnessOperator G P p *ᵥ f_hat) i := rfl

/-- Error decomposition (Section 4.1, line 263): setting $e = \hat{f} - f$,
$-N(p)\hat{f} = -N(p)f - N(p)e$. -/
theorem eventTriggeredFitnessField_eq_sub_error (G : SimpleGraph V) (P : Matrix V V ℝ)
    (p f f_hat : V → ℝ) :
    eventTriggeredFitnessField G P p f_hat =
      -(fitnessOperator G P p *ᵥ f) - fitnessOperator G P p *ᵥ (f_hat - f) := by
  have h := congrArg (fun v ↦ -(fitnessOperator G P p *ᵥ v)) (add_sub_cancel f f_hat)
  rw [mulVec_add, neg_add, ← sub_eq_add_neg] at h
  exact h.symm

end EventTriggeredField

/-! ### Candidate Lyapunov Function and Time Derivative -/

section LyapunovCandidate

variable {V : Type*} [Fintype V]

/-- Candidate quadratic Lyapunov function $V(f) = \frac{1}{2} f^\top \Pi^{-1} f$ from Eq. (15). -/
@[expose] noncomputable def lyapunovCandidate (P_inv : Matrix V V ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f ⬝ᵥ (P_inv *ᵥ f))

/-- Definitional expansion of `lyapunovCandidate`. -/
theorem lyapunovCandidate_def (P_inv : Matrix V V ℝ) (f : V → ℝ) :
    lyapunovCandidate P_inv f = (1 / 2 : ℝ) * (f ⬝ᵥ (P_inv *ᵥ f)) := rfl

/-- Nonnegativity of `lyapunovCandidate P_inv f` when `P_inv` is positive definite. -/
theorem lyapunovCandidate_nonneg {P_inv : Matrix V V ℝ} (hP : P_inv.PosDef) (f : V → ℝ) :
    0 ≤ lyapunovCandidate P_inv f := by
  by_cases hf : f = 0
  · subst hf
    simp [lyapunovCandidate_def]
  · have hpos : 0 < f ⬝ᵥ (P_inv *ᵥ f) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hf
    rw [lyapunovCandidate_def]
    positivity

/-- Positive definiteness characterization: when `P_inv.PosDef`, `lyapunovCandidate P_inv f = 0`
if and only if `f = 0`. -/
theorem lyapunovCandidate_eq_zero_iff {P_inv : Matrix V V ℝ} (hP : P_inv.PosDef) (f : V → ℝ) :
    lyapunovCandidate P_inv f = 0 ↔ f = 0 := by
  constructor
  · intro hzero
    by_contra hf
    have hpos : 0 < f ⬝ᵥ (P_inv *ᵥ f) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hf
    rw [lyapunovCandidate_def] at hzero
    linarith
  · rintro rfl
    simp [lyapunovCandidate_def]

private lemma continuousOn_lyapunovCandidate {P_inv : Matrix V V ℝ}
    {f : ℝ → V → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun u ↦ lyapunovCandidate P_inv (f u)) s := by
  have hcoord : ∀ i : V, ContinuousOn (fun u ↦ f u i) s := fun i ↦
    (continuous_apply i).comp_continuousOn hf
  have hfun : (fun u ↦ lyapunovCandidate P_inv (f u)) =
      fun u ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, P_inv i j * (f u i * f u j) := by
    ext u
    rw [lyapunovCandidate_def]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  exact continuousOn_const.mul <|
    continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul ((hcoord i).mul (hcoord j))

private lemma hasDerivWithinAt_lyapunovCandidate_general {P_inv : Matrix V V ℝ}
    (hsymm : P_inv.IsSymm) {f : ℝ → V → ℝ} {df : V → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df s t) :
    HasDerivWithinAt (fun u ↦ lyapunovCandidate P_inv (f u)) (f t ⬝ᵥ (P_inv *ᵥ df)) s t := by
  have hcoord : ∀ i : V, HasDerivWithinAt (fun u ↦ f u i) (df i) s t := fun i ↦
    ((((ContinuousLinearMap.proj (R := ℝ) i : (V → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      t hf.hasFDerivWithinAt).hasDerivWithinAt)).congr_deriv (by simp)
  have hsum : HasDerivWithinAt
      (fun u ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, P_inv i j * (f u i * f u j))
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, P_inv i j * (df i * f t j + f t i * df j)) s t := by
    refine (HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_).const_mul
      (1 / 2 : ℝ)
    exact ((hcoord i).mul (hcoord j)).const_mul (P_inv i j)
  have hfun : (fun u ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, P_inv i j * (f u i * f u j)) =
      (fun u ↦ lyapunovCandidate P_inv (f u)) := by
    ext u
    rw [lyapunovCandidate_def]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hswap : (∑ i : V, ∑ j : V, P_inv i j * (df i * f t j)) =
      ∑ i : V, ∑ j : V, P_inv i j * (f t i * df j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : P_inv j i = P_inv i j := by
      simpa [transpose_apply] using congrFun (congrFun hsymm.eq i) j
    rw [hij]
    ring
  have hderiv : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, P_inv i j * (df i * f t j + f t i * df j) =
      f t ⬝ᵥ (P_inv *ᵥ df) := by
    have hsplit : (∑ i : V, ∑ j : V, P_inv i j * (df i * f t j + f t i * df j)) =
        (∑ i : V, ∑ j : V, P_inv i j * (df i * f t j)) +
          (∑ i : V, ∑ j : V, P_inv i j * (f t i * df j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, hswap]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have h2 : (1 / 2 : ℝ) *
        ((∑ i : V, ∑ j : V, P_inv i j * (f t i * df j)) +
          ∑ i : V, ∑ j : V, P_inv i j * (f t i * df j)) =
        ∑ i : V, ∑ j : V, P_inv i j * (f t i * df j) := by ring
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hfun, ← hderiv]
  exact hsum

/-- Exact Lyapunov one-sided / within-set time derivative (Theorem 4.1, line 285) along the
event-triggered fitness dynamic $\dot{f} = -N(p)(f + e)$: when $\Pi^{-1}$ is symmetric and
$\Pi^{-1}\Pi = I$, $\dot{V}(f) = -f^\top L(p) f - f^\top L(p) e$. -/
theorem hasDerivWithinAt_lyapunovCandidate (G : SimpleGraph V) [DecidableEq V]
    {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    (p : V → ℝ) {f e : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (-(fitnessOperator G P p *ᵥ (f t + e t))) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovCandidate P_inv (f u))
      (-(f t ⬝ᵥ (stateLaplacian G p *ᵥ f t) + f t ⬝ᵥ (stateLaplacian G p *ᵥ e t))) s t := by
  refine (hasDerivWithinAt_lyapunovCandidate_general hsymm hf).congr_deriv ?_
  have hmul : P_inv *ᵥ (-(fitnessOperator G P p *ᵥ (f t + e t))) =
      -(stateLaplacian G p *ᵥ f t + stateLaplacian G p *ᵥ e t) := by
    rw [mulVec_neg, fitnessOperator_def, mulVec_mulVec, ← Matrix.mul_assoc, hinv,
      Matrix.one_mul, mulVec_add]
  rw [hmul, dotProduct_neg, dotProduct_add]

/-- Exact Lyapunov two-sided time derivative (Theorem 4.1, line 285) along the event-triggered
fitness dynamic $\dot{f} = -N(p)(f + e)$: when $\Pi^{-1}$ is symmetric and $\Pi^{-1}\Pi = I$,
$\dot{V}(f) = -f^\top L(p) f - f^\top L(p) e$. -/
theorem hasDerivAt_lyapunovCandidate (G : SimpleGraph V) [DecidableEq V]
    {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    (p : V → ℝ) {f e : ℝ → V → ℝ} {t : ℝ}
    (hf : HasDerivAt f (-(fitnessOperator G P p *ᵥ (f t + e t))) t) :
    HasDerivAt (fun s ↦ lyapunovCandidate P_inv (f s))
      (-(f t ⬝ᵥ (stateLaplacian G p *ᵥ f t) + f t ⬝ᵥ (stateLaplacian G p *ᵥ e t))) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_lyapunovCandidate G hsymm hinv p hf.hasDerivWithinAt)

/-- Shifted disagreement quadratic Lyapunov candidate
$\tilde{V}(f) = \frac{1}{2}(f - \bar{f}\mathbf{1}_V)^\top \Pi^{-1}(f - \bar{f}\mathbf{1}_V)$
measuring distance to the consensus value $\bar{f}$. -/
@[expose] noncomputable def shiftedLyapunovCandidate (P_inv : Matrix V V ℝ)
    (f : V → ℝ) (f_bar : ℝ) : ℝ :=
  lyapunovCandidate P_inv (fun i ↦ f i - f_bar)

/-- Definitional expansion of `shiftedLyapunovCandidate`. -/
theorem shiftedLyapunovCandidate_def (P_inv : Matrix V V ℝ) (f : V → ℝ) (f_bar : ℝ) :
    shiftedLyapunovCandidate P_inv f f_bar = lyapunovCandidate P_inv (fun i ↦ f i - f_bar) := rfl

/-- Nonnegativity of `shiftedLyapunovCandidate P_inv f f_bar` when `P_inv` is positive definite. -/
theorem shiftedLyapunovCandidate_nonneg {P_inv : Matrix V V ℝ} (hP : P_inv.PosDef)
    (f : V → ℝ) (f_bar : ℝ) : 0 ≤ shiftedLyapunovCandidate P_inv f f_bar :=
  lyapunovCandidate_nonneg hP (fun i ↦ f i - f_bar)

/-- Positive definiteness characterization: when `P_inv.PosDef`,
`shiftedLyapunovCandidate P_inv f f_bar = 0` if and only if `∀ i, f i = f_bar`. -/
theorem shiftedLyapunovCandidate_eq_zero_iff {P_inv : Matrix V V ℝ} (hP : P_inv.PosDef)
    (f : V → ℝ) (f_bar : ℝ) :
    shiftedLyapunovCandidate P_inv f f_bar = 0 ↔ ∀ i : V, f i = f_bar := by
  rw [shiftedLyapunovCandidate_def, lyapunovCandidate_eq_zero_iff hP, funext_iff]
  simp [sub_eq_zero]

private lemma stateLaplacian_mulVec_sub_const (G : SimpleGraph V) [DecidableEq V]
    (p f : V → ℝ) (c : ℝ) :
    stateLaplacian G p *ᵥ (fun i ↦ f i - c) = stateLaplacian G p *ᵥ f := by
  have hsplit : (fun i ↦ f i - c) = f - c • (fun _ : V ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [hsplit, mulVec_sub, mulVec_smul, stateLaplacian_mulVec_ones_eq_zero, smul_zero, sub_zero]

/-- Exact time derivative of `shiftedLyapunovCandidate` along the event-triggered fitness dynamic
$\dot{f} = -N(p)(f + e)$: because $L(p)(\bar{f}\mathbf{1}_V) = 0$,
$\dot{\tilde{V}}(f) = -((f - \bar{f}\mathbf{1}_V)^\top L(p)(f - \bar{f}\mathbf{1}_V) +
(f - \bar{f}\mathbf{1}_V)^\top L(p) e)$. -/
theorem hasDerivWithinAt_shiftedLyapunovCandidate (G : SimpleGraph V) [DecidableEq V]
    {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    (p : V → ℝ) (f_bar : ℝ) {f e : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (-(fitnessOperator G P p *ᵥ (f t + e t))) s t) :
    HasDerivWithinAt (fun u ↦ shiftedLyapunovCandidate P_inv (f u) f_bar)
      (-((fun i ↦ f t i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f t i - f_bar)) +
        (fun i ↦ f t i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ e t))) s t := by
  have hg : HasDerivWithinAt (fun u ↦ f u - (fun _ : V ↦ f_bar))
      (-(fitnessOperator G P p *ᵥ (f t + e t))) s t :=
    hf.sub_const (fun _ : V ↦ f_bar)
  have hgen := hasDerivWithinAt_lyapunovCandidate_general hsymm hg
  refine hgen.congr_deriv ?_
  have hmul : P_inv *ᵥ (-(fitnessOperator G P p *ᵥ (f t + e t))) =
      -(stateLaplacian G p *ᵥ (fun i ↦ f t i - f_bar) + stateLaplacian G p *ᵥ e t) := by
    rw [mulVec_neg, fitnessOperator_def, mulVec_mulVec, ← Matrix.mul_assoc, hinv,
      Matrix.one_mul, mulVec_add, stateLaplacian_mulVec_sub_const]
  rw [hmul, dotProduct_neg, dotProduct_add]
  rfl

end LyapunovCandidate

/-! ### Theorem 4.1: Exact Weighted Dissipation and Exponential Decay -/

section Theorem41

variable {V : Type*} [Fintype V]

/-- State-weighted vertex degree $d_i(p) = \sum_{j \in \mathcal{N}_i} p_i p_j$, equal to the
$i$-th diagonal entry of $L(p)$. -/
@[expose] def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, p i * p j

/-- Definitional expansion of `weightedDegree`. -/
theorem weightedDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (i : V) :
    weightedDegree G p i = ∑ j ∈ G.neighborFinset i, p i * p j := rfl

/-- `weightedDegree G p i` is nonnegative whenever `∀ j, 0 ≤ p j`. -/
theorem weightedDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {p : V → ℝ}
    (hp : ∀ j : V, 0 ≤ p j) (i : V) : 0 ≤ weightedDegree G p i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp i) (hp j)

/-- `weightedDegree G p i` equals the diagonal entry `stateLaplacian G p i i`. -/
theorem weightedDegree_eq_stateLaplacian_diag (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (p : V → ℝ) (i : V) :
    weightedDegree G p i = stateLaplacian G p i i := by
  rw [weightedDegree_def, stateLaplacian_def, G.weightedLapMatrix_apply_same, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun j _ ↦ mul_comm (p i) (p j)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, G.adj_comm]

/-- On `populationSimplex V P_tot`, `weightedDegree G p i ≤ P_tot ^ 2 * G.degree i`. -/
theorem weightedDegree_le_of_mem_populationSimplex (G : SimpleGraph V) [DecidableRel G.Adj]
    {P_tot : ℝ} {p : V → ℝ} (hp : p ∈ populationSimplex V P_tot) (i : V) :
    weightedDegree G p i ≤ P_tot ^ 2 * (G.degree i : ℝ) := by
  have hP0 : 0 ≤ P_tot := by
    rw [← hp.2]
    exact Finset.sum_nonneg fun k _ ↦ hp.1 k
  calc
    weightedDegree G p i = ∑ j ∈ G.neighborFinset i, p i * p j := rfl
    _ ≤ ∑ _j ∈ G.neighborFinset i, P_tot ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [sq]
        exact mul_le_mul (le_total_of_mem_populationSimplex hp i)
          (le_total_of_mem_populationSimplex hp j) (hp.1 j) hP0
    _ = P_tot ^ 2 * (G.degree i : ℝ) := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]

private lemma young_neg_mul_le {a u v : ℝ} (ha : 0 < a) :
    -(u * v) ≤ (1 / 2 : ℝ) * (a * u ^ 2 + a⁻¹ * v ^ 2) := by
  have hsq : 0 ≤ a * (u + a⁻¹ * v) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have ha_mul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hid : a * (u + a⁻¹ * v) ^ 2 =
      a * u ^ 2 + 2 * (a * a⁻¹) * (u * v) + a * a⁻¹ * a⁻¹ * v ^ 2 := by ring
  rw [hid, ha_mul] at hsq
  linarith

private lemma young_pos_mul_le {a u v : ℝ} (ha : 0 < a) :
    u * v ≤ (1 / 2 : ℝ) * (a * u ^ 2 + a⁻¹ * v ^ 2) := by
  have h := young_neg_mul_le (u := -u) (v := v) ha
  simpa using h

/-- Exact Young's inequality cross-term bound (Eq. (16) with state edge weights $p_i p_j$):
for $a > 0$ and $p_i \ge 0$,
$-(f^\top L(p) f + f^\top L(p) e) \le -f^\top L(p) f + \sum_{i} d_i(p)(a f_i^2 + a^{-1} e_i^2)$. -/
theorem neg_dotProduct_stateLaplacian_sub_le (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i) (f e : V → ℝ)
    {a : ℝ} (ha : 0 < a) :
    -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) ≤
      -(f ⬝ᵥ (stateLaplacian G p *ᵥ f)) +
        ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2) := by
  suffices hcross : -(f ⬝ᵥ (stateLaplacian G p *ᵥ e)) ≤
      ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2) by
    linarith
  have hexpand : -(f ⬝ᵥ (stateLaplacian G p *ᵥ e)) =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * (-(f i * e i) + f i * e j) := by
    simp only [dotProduct, stateLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hyoung :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * (-(f i * e i) + f i * e j)) ≤
        ∑ i : V, ∑ j ∈ G.neighborFinset i,
          p i * p j * ((1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e i ^ 2) +
            (1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e j ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp i) (hp j))
    exact add_le_add (young_neg_mul_le ha) (young_pos_mul_le ha)
  have hsymm_e :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * ((1 / 2 : ℝ) * (a⁻¹ * e j ^ 2))) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * ((1 / 2 : ℝ) * (a⁻¹ * e i ^ 2)) := by
    have hfilter : ∀ u v : V → ℝ,
        (∑ i : V, ∑ j ∈ G.neighborFinset i, u i * v j) =
          ∑ i : V, ∑ j : V, if G.Adj i j then u i * v j else 0 := by
      intro u v
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp
    have h1 : (∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * ((1 / 2 : ℝ) * (a⁻¹ * e j ^ 2))) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, p i * (p j * ((1 / 2 : ℝ) * (a⁻¹ * e j ^ 2))) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * ((1 / 2 : ℝ) * (a⁻¹ * e i ^ 2))) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, (p i * ((1 / 2 : ℝ) * (a⁻¹ * e i ^ 2))) * p j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hfilter, hfilter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hadj : G.Adj i j
    · simp only [hadj, hadj.symm, ↓reduceIte]
      ring
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hcombine :
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        p i * p j * ((1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e i ^ 2) +
          (1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e j ^ 2))) =
      ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2) := by
    have hsplit :
        (∑ i : V, ∑ j ∈ G.neighborFinset i,
          p i * p j * ((1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e i ^ 2) +
            (1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e j ^ 2))) =
        (∑ i : V, ∑ j ∈ G.neighborFinset i,
          p i * p j * ((1 / 2 : ℝ) * (a * f i ^ 2 + a⁻¹ * e i ^ 2) +
            (1 / 2 : ℝ) * (a * f i ^ 2))) +
        (∑ i : V, ∑ j ∈ G.neighborFinset i, p i * p j * ((1 / 2 : ℝ) * (a⁻¹ * e j ^ 2))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, hsymm_e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, weightedDegree_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand]
  exact hyoung.trans_eq hcombine

/-- Exact weighted Theorem 4.1 (Eqs. (16)–(17) and unnumbered dissipation bound on line 312):
under spectral gap $\lambda_2 \|f\|^2 \le f^\top L(p) f$ and weighted event-trigger threshold
$d_i(p) e_i^2 \le \rho_i a (\lambda_2 - a d_i(p)) f_i^2$ with $0 \le \rho_i \le 1$,
$\dot{V} \le \sum_i (\rho_i - 1)(\lambda_2 - a d_i(p)) f_i^2 \le 0$. -/
theorem lyapunov_dissipation_bound (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i) (f e : V → ℝ) {lam2 a : ℝ} {ρ : V → ℝ}
    (ha : 0 < a) (hspec : lam2 * (f ⬝ᵥ f) ≤ f ⬝ᵥ (stateLaplacian G p *ᵥ f))
    (hρ : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hpos_coeff : ∀ i : V, 0 ≤ lam2 - a * weightedDegree G p i)
    (htrig : ∀ i : V,
      weightedDegree G p i * e i ^ 2 ≤ ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2) :
    -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) ≤
      ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 ∧
    ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 ≤ 0 := by
  have h1 := neg_dotProduct_stateLaplacian_sub_le G hp f e ha
  have h2 : -(f ⬝ᵥ (stateLaplacian G p *ᵥ f)) +
      ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2) ≤
      ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 := by
    have hdot : lam2 * (f ⬝ᵥ f) = ∑ i : V, lam2 * f i ^ 2 := by
      simp only [dotProduct, Finset.mul_sum, sq]
    have ha_inv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    calc
      -(f ⬝ᵥ (stateLaplacian G p *ᵥ f)) +
          ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2)
          ≤ -(lam2 * (f ⬝ᵥ f)) +
              ∑ i : V, weightedDegree G p i * (a * f i ^ 2 + a⁻¹ * e i ^ 2) := by
            linarith
      _ = ∑ i : V, (-(lam2 - a * weightedDegree G p i) * f i ^ 2 +
            a⁻¹ * (weightedDegree G p i * e i ^ 2)) := by
            rw [hdot, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ ≤ ∑ i : V, (-(lam2 - a * weightedDegree G p i) * f i ^ 2 +
            a⁻¹ * (ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left (htrig i) (inv_nonneg.mpr ha.le)) _
      _ = ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc
              -(lam2 - a * weightedDegree G p i) * f i ^ 2 +
                  a⁻¹ * (ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2)
                  = -(lam2 - a * weightedDegree G p i) * f i ^ 2 +
                      (a⁻¹ * a) * (ρ i * (lam2 - a * weightedDegree G p i) * f i ^ 2) := by ring
              _ = (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 := by
                    rw [ha_inv]
                    ring
  refine ⟨h1.trans h2, Finset.sum_nonpos fun i _ ↦ ?_⟩
  have hρ_nonpos : ρ i - 1 ≤ 0 := sub_nonpos.mpr (hρ i).2
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hρ_nonpos (hpos_coeff i)) (sq_nonneg _)

/-- Shifted disagreement-coordinate weighted dissipation bound for Theorem 4.1: applying
`lyapunov_dissipation_bound` to $f - \bar{f}\mathbf{1}_V$ yields
$\dot{\tilde{V}}(f) \le \sum_i (\rho_i - 1)(\lambda_2 - a d_i(p))(f_i - \bar{f})^2 \le 0$. -/
theorem shifted_lyapunov_dissipation_bound (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i) (f e : V → ℝ) (f_bar : ℝ) {lam2 a : ℝ} {ρ : V → ℝ}
    (ha : 0 < a)
    (hspec : lam2 * ((fun i ↦ f i - f_bar) ⬝ᵥ (fun i ↦ f i - f_bar)) ≤
      (fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f i - f_bar)))
    (hρ : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hpos_coeff : ∀ i : V, 0 ≤ lam2 - a * weightedDegree G p i)
    (htrig : ∀ i : V,
      weightedDegree G p i * e i ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2) :
    -((fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f i - f_bar)) +
        (fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ e)) ≤
      ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2 ∧
    ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2 ≤ 0 :=
  lyapunov_dissipation_bound G hp (fun i ↦ f i - f_bar) e ha hspec hρ hpos_coeff htrig

/-- Uniform-simplex corollary of Theorem 4.1: on `populationSimplex V P_tot`,
replacing $d_i(p)$ by $P_{\mathrm{tot}}^2 |\mathcal{N}_i|$ yields the same nonpositive
dissipation bound. -/
theorem lyapunov_dissipation_bound_on_simplex (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {P_tot : ℝ} {p : V → ℝ} (hp : p ∈ populationSimplex V P_tot)
    (f e : V → ℝ) {lam2 a : ℝ} {ρ : V → ℝ} (ha : 0 < a)
    (hspec : lam2 * (f ⬝ᵥ f) ≤ f ⬝ᵥ (stateLaplacian G p *ᵥ f))
    (hρ : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hpos_coeff : ∀ i : V, 0 ≤ lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ)))
    (htrig : ∀ i : V,
      P_tot ^ 2 * (G.degree i : ℝ) * e i ^ 2 ≤
        ρ i * a * (lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ))) * f i ^ 2) :
    -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) ≤
      ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 ∧
    ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 ≤ 0 := by
  have hdeg : ∀ i : V, weightedDegree G p i ≤ P_tot ^ 2 * (G.degree i : ℝ) :=
    weightedDegree_le_of_mem_populationSimplex G hp
  refine lyapunov_dissipation_bound G hp.1 f e ha hspec hρ ?_ ?_
  · intro i
    have := hpos_coeff i
    nlinarith [hdeg i]
  · intro i
    have hcoeff_le : lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ)) ≤
        lam2 - a * weightedDegree G p i := by
      nlinarith [hdeg i]
    have hrhs : ρ i * a * (lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ))) * f i ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2 := by
      have hnonneg : 0 ≤ ρ i * a * f i ^ 2 :=
        mul_nonneg (mul_nonneg (hρ i).1 ha.le) (sq_nonneg _)
      calc
        ρ i * a * (lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ))) * f i ^ 2
            = (ρ i * a * f i ^ 2) * (lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ))) := by ring
        _ ≤ (ρ i * a * f i ^ 2) * (lam2 - a * weightedDegree G p i) :=
            mul_le_mul_of_nonneg_left hcoeff_le hnonneg
        _ = ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2 := by ring
    calc
      weightedDegree G p i * e i ^ 2
          ≤ P_tot ^ 2 * (G.degree i : ℝ) * e i ^ 2 :=
            mul_le_mul_of_nonneg_right (hdeg i) (sq_nonneg _)
      _ ≤ ρ i * a * (lam2 - a * (P_tot ^ 2 * (G.degree i : ℝ))) * f i ^ 2 := htrig i
      _ ≤ ρ i * a * (lam2 - a * weightedDegree G p i) * f i ^ 2 := hrhs

/-- Exponential Lyapunov decay from quadratic upper and dissipation bounds via
`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`. -/
theorem lyapunovCandidate_exp_decay_of_dissipation (P_inv : Matrix V V ℝ)
    {f : ℝ → V → ℝ} {dV : ℝ → ℝ} {c_upper μ : ℝ}
    (hc : 0 < c_upper) (hμ : 0 ≤ μ)
    (hV_cont : ContinuousOn (fun s ↦ lyapunovCandidate P_inv (f s)) (Set.Ici 0))
    (hVd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ lyapunovCandidate P_inv (f u)) (dV s) (Set.Ici s) s)
    (hup : ∀ s ∈ Set.Ici (0 : ℝ), lyapunovCandidate P_inv (f s) ≤ c_upper * (f s ⬝ᵥ f s))
    (hdec : ∀ s ∈ Set.Ici (0 : ℝ), dV s ≤ -μ * (f s ⬝ᵥ f s))
    {t : ℝ} (ht : 0 ≤ t) :
    lyapunovCandidate P_inv (f t) ≤
      lyapunovCandidate P_inv (f 0) * Real.exp (-(μ / c_upper) * t) := by
  have hle : ∀ s ∈ Set.Ici (0 : ℝ),
      dV s ≤ -(μ / c_upper) * lyapunovCandidate P_inv (f s) := by
    intro s hs
    have hdiv : lyapunovCandidate P_inv (f s) / c_upper ≤ f s ⬝ᵥ f s := by
      rw [div_le_iff₀ hc]
      linarith [hup s hs]
    calc
      dV s ≤ -μ * (f s ⬝ᵥ f s) := hdec s hs
      _ ≤ -μ * (lyapunovCandidate P_inv (f s) / c_upper) :=
          mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hμ)
      _ = -(μ / c_upper) * lyapunovCandidate P_inv (f s) := by ring
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hle ht
  simpa only [sub_zero] using hbound

/-- End-to-end Theorem 4.1 exponential Lyapunov decay along a continuous event-triggered
fitness trajectory with time-varying population state `p : ℝ → V → ℝ` and right-hand derivative
$\dot{f}^+(s) = -N(p(s))(f(s) + e(s))$ for $s \ge 0$ (accommodating sampling jumps in $e$). -/
theorem lyapunovCandidate_exp_decay_along_eventTriggered (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    {p : ℝ → V → ℝ} (hp : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V, 0 ≤ p s i)
    {f e : ℝ → V → ℝ} {lam2 a c_upper μ : ℝ}
    {ρ : V → ℝ} (ha : 0 < a) (hc : 0 < c_upper) (hμ : 0 ≤ μ)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hode : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt f (-(fitnessOperator G P (p s) *ᵥ (f s + e s))) (Set.Ici s) s)
    (hup : ∀ s ∈ Set.Ici (0 : ℝ), lyapunovCandidate P_inv (f s) ≤ c_upper * (f s ⬝ᵥ f s))
    (hspec : ∀ s ∈ Set.Ici (0 : ℝ),
      lam2 * (f s ⬝ᵥ f s) ≤ f s ⬝ᵥ (stateLaplacian G (p s) *ᵥ f s))
    (hρ : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hpos_coeff : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V, 0 ≤ lam2 - a * weightedDegree G (p s) i)
    (hmargin : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V,
      μ ≤ (1 - ρ i) * (lam2 - a * weightedDegree G (p s) i))
    (htrig : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V,
      weightedDegree G (p s) i * (e s i) ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G (p s) i) * (f s i) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    lyapunovCandidate P_inv (f t) ≤
      lyapunovCandidate P_inv (f 0) * Real.exp (-(μ / c_upper) * t) := by
  let dV : ℝ → ℝ := fun s ↦
    -(f s ⬝ᵥ (stateLaplacian G (p s) *ᵥ f s) + f s ⬝ᵥ (stateLaplacian G (p s) *ᵥ e s))
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ lyapunovCandidate P_inv (f u)) (dV s) (Set.Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_lyapunovCandidate G hsymm hinv (p s) (hode s hs)
  have hV_cont : ContinuousOn (fun s ↦ lyapunovCandidate P_inv (f s)) (Set.Ici 0) :=
    continuousOn_lyapunovCandidate hf_cont
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), dV s ≤ -μ * (f s ⬝ᵥ f s) := by
    intro s hs
    have hdiss := (lyapunov_dissipation_bound G (hp s hs) (f s) (e s) ha (hspec s hs) hρ
      (hpos_coeff s hs) (htrig s hs)).1
    have hsum : (∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G (p s) i) * f s i ^ 2) ≤
        -μ * (f s ⬝ᵥ f s) := by
      have hdot : -μ * (f s ⬝ᵥ f s) = ∑ i : V, (-μ) * f s i ^ 2 := by
        simp only [dotProduct, Finset.mul_sum, sq]
      rw [hdot]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoeff : (ρ i - 1) * (lam2 - a * weightedDegree G (p s) i) ≤ -μ := by
        linarith [hmargin s hs i]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    exact hdiss.trans hsum
  exact lyapunovCandidate_exp_decay_of_dissipation P_inv hc hμ hV_cont hVd hup hdec ht

/-- Disagreement-coordinate Theorem 4.1 exponential Lyapunov decay along a continuous
event-triggered fitness trajectory with time-varying population state `p : ℝ → V → ℝ` and
right-hand derivative $\dot{f}^+(s) = -N(p(s))(f(s) + e(s))$ toward any consensus level
`f_bar`. -/
theorem shiftedLyapunovCandidate_exp_decay_along_eventTriggered (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    {p : ℝ → V → ℝ} (hp : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V, 0 ≤ p s i)
    {f e : ℝ → V → ℝ} (f_bar : ℝ) {lam2 a c_upper μ : ℝ}
    {ρ : V → ℝ} (ha : 0 < a) (hc : 0 < c_upper) (hμ : 0 ≤ μ)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hode : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt f (-(fitnessOperator G P (p s) *ᵥ (f s + e s))) (Set.Ici s) s)
    (hup : ∀ s ∈ Set.Ici (0 : ℝ),
      shiftedLyapunovCandidate P_inv (f s) f_bar ≤
        c_upper * ((fun i ↦ f s i - f_bar) ⬝ᵥ (fun i ↦ f s i - f_bar)))
    (hspec : ∀ s ∈ Set.Ici (0 : ℝ),
      lam2 * ((fun i ↦ f s i - f_bar) ⬝ᵥ (fun i ↦ f s i - f_bar)) ≤
        (fun i ↦ f s i - f_bar) ⬝ᵥ (stateLaplacian G (p s) *ᵥ (fun i ↦ f s i - f_bar)))
    (hρ : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hpos_coeff : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V, 0 ≤ lam2 - a * weightedDegree G (p s) i)
    (hmargin : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V,
      μ ≤ (1 - ρ i) * (lam2 - a * weightedDegree G (p s) i))
    (htrig : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i : V,
      weightedDegree G (p s) i * (e s i) ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G (p s) i) * (f s i - f_bar) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedLyapunovCandidate P_inv (f t) f_bar ≤
      shiftedLyapunovCandidate P_inv (f 0) f_bar * Real.exp (-(μ / c_upper) * t) := by
  let g : ℝ → V → ℝ := fun s i ↦ f s i - f_bar
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hf_cont.sub continuousOn_const
  have hV_cont : ContinuousOn (fun s ↦ lyapunovCandidate P_inv (g s)) (Set.Ici 0) :=
    continuousOn_lyapunovCandidate hg_cont
  let dV : ℝ → ℝ := fun s ↦
    -(g s ⬝ᵥ (stateLaplacian G (p s) *ᵥ g s) + g s ⬝ᵥ (stateLaplacian G (p s) *ᵥ e s))
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ lyapunovCandidate P_inv (g u)) (dV s) (Set.Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_shiftedLyapunovCandidate G hsymm hinv (p s) f_bar (hode s hs)
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), dV s ≤ -μ * (g s ⬝ᵥ g s) := by
    intro s hs
    have hdiss := (shifted_lyapunov_dissipation_bound G (hp s hs) (f s) (e s) f_bar ha
      (hspec s hs) hρ (hpos_coeff s hs) (htrig s hs)).1
    have hsum : (∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G (p s) i) * g s i ^ 2) ≤
        -μ * (g s ⬝ᵥ g s) := by
      have hdot : -μ * (g s ⬝ᵥ g s) = ∑ i : V, (-μ) * g s i ^ 2 := by
        simp only [dotProduct, Finset.mul_sum, sq]
      rw [hdot]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoeff : (ρ i - 1) * (lam2 - a * weightedDegree G (p s) i) ≤ -μ := by
        linarith [hmargin s hs i]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    exact hdiss.trans hsum
  exact lyapunovCandidate_exp_decay_of_dissipation P_inv hc hμ hV_cont hVd hup hdec ht

end Theorem41

/-! ### Corollary 4.2: Zero-Dissipation Characterization on the Disagreement Subspace -/

section Corollary42

variable {V : Type*} [Fintype V]

/-- Corollary 4.2 (algebraic upper bound): for $0 < \rho_i < 1$ and $\lambda_2 - a d_i(p) > 0$,
the Theorem 4.1 dissipation upper bound vanishes if and only if $f = 0$. -/
theorem dissipation_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (p f : V → ℝ) {lam2 a : ℝ} {ρ : V → ℝ}
    (hρ : ∀ i : V, 0 < ρ i ∧ ρ i < 1)
    (hpos_coeff : ∀ i : V, 0 < lam2 - a * weightedDegree G p i) :
    (∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2 = 0) ↔ f = 0 := by
  have hneg_eq : (∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * f i ^ 2) =
      -(∑ i : V, (1 - ρ i) * (lam2 - a * weightedDegree G p i) * f i ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hneg_eq, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_implies, mul_eq_zero, sq_eq_zero_iff]
    constructor
    · intro h
      ext i
      rcases h i with (h1 | h2) | h3
      · linarith [(hρ i).2]
      · linarith [hpos_coeff i]
      · exact h3
    · rintro rfl i
      exact Or.inr rfl
  · intro i _
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hρ i).2.le) (hpos_coeff i).le) (sq_nonneg _)

/-- Algebraic disagreement-coordinate helper for Corollary 4.2: for $0 < \rho_i < 1$ and
$\lambda_2 - a d_i(p) > 0$, the dissipation bound on $f - \bar{f}\mathbf{1}_V$ vanishes if and
only if $f_i = \bar{f}$ for all $i \in V$, which implies $N(p)f = 0$. -/
theorem dissipation_eq_zero_iff_consensus (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (P : Matrix V V ℝ) (p f : V → ℝ) (f_bar lam2 a : ℝ) {ρ : V → ℝ}
    (hρ : ∀ i : V, 0 < ρ i ∧ ρ i < 1)
    (hpos_coeff : ∀ i : V, 0 < lam2 - a * weightedDegree G p i) :
    ((∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2 = 0) ↔
      ∀ i : V, f i = f_bar) ∧
    ((∀ i : V, f i = f_bar) → fitnessOperator G P p *ᵥ f = 0) := by
  refine ⟨?_, ?_⟩
  · have h := dissipation_eq_zero_iff G p (fun i ↦ f i - f_bar) hρ hpos_coeff
    rw [h, funext_iff]
    simp only [Pi.zero_apply, sub_eq_zero]
  · intro hcons
    have hf_eq : f = f_bar • (fun _ : V ↦ (1 : ℝ)) := by
      ext i
      simp [hcons i]
    rw [hf_eq, mulVec_smul, fitnessOperator_mulVec_ones_eq_zero, smul_zero]

/-- Repaired disagreement-coordinate Corollary 4.2: along the event-triggered dynamic Eq. (14)
with the shifted Lyapunov candidate $\tilde{V}(f) = \frac{1}{2}(f - \bar{f}\mathbf{1}_V)^\top
\Pi^{-1}(f - \bar{f}\mathbf{1}_V)$ and weighted disagreement trigger rule
$d_i(p) e_i^2 \le \rho_i a (\lambda_2 - a d_i(p))(f_i - \bar{f})^2$, the exact Lyapunov
derivative
$\dot{\tilde{V}}(f) = -((f - \bar{f}\mathbf{1}_V)^\top L(p)(f - \bar{f}\mathbf{1}_V) +
(f - \bar{f}\mathbf{1}_V)^\top L(p) e)$
vanishes if and only if all agents reach consensus $f_i = \bar{f}$; moreover, at consensus every
non-isolated agent has $e_i = 0$, $L(p)e = 0$, and the event-triggered vector field vanishes:
$N(p)(f + e) = 0$. -/
theorem shifted_dissipation_eq_zero_iff_consensus (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (P : Matrix V V ℝ) {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i)
    (f e : V → ℝ) (f_bar lam2 a : ℝ) {ρ : V → ℝ} (ha : 0 < a)
    (hρ : ∀ i : V, 0 < ρ i ∧ ρ i < 1)
    (hpos_coeff : ∀ i : V, 0 < lam2 - a * weightedDegree G p i)
    (hspec : lam2 * ((fun i ↦ f i - f_bar) ⬝ᵥ (fun i ↦ f i - f_bar)) ≤
      (fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f i - f_bar)))
    (htrig : ∀ i : V,
      weightedDegree G p i * e i ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2) :
    (-((fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f i - f_bar)) +
      (fun i ↦ f i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ e)) = 0 ↔
      ∀ i : V, f i = f_bar) ∧
    ((∀ i : V, f i = f_bar) →
      (∀ i : V, weightedDegree G p i ≠ 0 → e i = 0) ∧
      stateLaplacian G p *ᵥ e = 0 ∧
      fitnessOperator G P p *ᵥ (f + e) = 0) := by
  have hρ_le : ∀ i : V, 0 ≤ ρ i ∧ ρ i ≤ 1 := fun i ↦ ⟨(hρ i).1.le, (hρ i).2.le⟩
  have hpos_le : ∀ i : V, 0 ≤ lam2 - a * weightedDegree G p i := fun i ↦ (hpos_coeff i).le
  have hbound := shifted_lyapunov_dissipation_bound G hp f e f_bar ha hspec hρ_le hpos_le htrig
  have halg := dissipation_eq_zero_iff_consensus G P p f f_bar lam2 a hρ hpos_coeff
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hdV
    have hsum_zero :
        ∑ i : V, (ρ i - 1) * (lam2 - a * weightedDegree G p i) * (f i - f_bar) ^ 2 = 0 :=
      le_antisymm hbound.2 (hdV ▸ hbound.1)
    exact halg.1.mp hsum_zero
  · intro hcons
    have hzero : (fun i : V ↦ f i - f_bar) = 0 := by
      ext i
      simp [hcons i]
    simp [hzero]
  · intro hcons
    have he_zero : ∀ i : V, weightedDegree G p i ≠ 0 → e i = 0 := by
      intro i hdi
      have hd_pos : 0 < weightedDegree G p i :=
        lt_of_le_of_ne (weightedDegree_nonneg G hp i) (Ne.symm hdi)
      have hti := htrig i
      rw [hcons i, sub_self, zero_pow two_ne_zero, mul_zero] at hti
      have he_sq : e i ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hti hd_pos
      exact sq_eq_zero_iff.mp (le_antisymm he_sq (sq_nonneg _))
    have hLe : stateLaplacian G p *ᵥ e = 0 := by
      ext i
      rw [Pi.zero_apply, stateLaplacian_mulVec_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hpij : p i * p j = 0
      · simp [hpij]
      · have hpij_pos : 0 < p i * p j :=
          lt_of_le_of_ne (mul_nonneg (hp i) (hp j)) (Ne.symm hpij)
        have hdi_pos : 0 < weightedDegree G p i :=
          hpij_pos.trans_le (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp i) (hp k)) hj)
        have hji : i ∈ G.neighborFinset j :=
          (G.mem_neighborFinset j i).mpr ((G.mem_neighborFinset i j).mp hj).symm
        have hdj_pos : 0 < weightedDegree G p j := by
          have hpji_pos : 0 < p j * p i := by simpa only [mul_comm] using hpij_pos
          exact hpji_pos.trans_le (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp j) (hp k)) hji)
        rw [he_zero i hdi_pos.ne', he_zero j hdj_pos.ne', sub_self, mul_zero]
    have hNfe : fitnessOperator G P p *ᵥ (f + e) = 0 := by
      rw [mulVec_add, halg.2 hcons, zero_add, fitnessOperator_def, ← mulVec_mulVec, hLe,
        mulVec_zero]
    exact ⟨he_zero, hLe, hNfe⟩

/-- Trajectory-level Corollary 4.2: along an event-triggered trajectory satisfying
`HasDerivWithinAt f (eventTriggeredFitnessField G P p (f t + e t)) (Set.Ici t) t`, the exact
right-hand derivative `dV` of `shiftedLyapunovCandidate P_inv (f u) f_bar` at `t` satisfies
`dV = 0 ↔ ∀ i, f t i = f_bar`, and consensus implies
`eventTriggeredFitnessField G P p (f t + e t) = 0`. -/
theorem hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {P P_inv : Matrix V V ℝ} (hsymm : P_inv.IsSymm) (hinv : P_inv * P = 1)
    {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i) {f e : ℝ → V → ℝ} (f_bar lam2 a : ℝ) {ρ : V → ℝ}
    {t : ℝ} (ha : 0 < a)
    (hρ : ∀ i : V, 0 < ρ i ∧ ρ i < 1)
    (hpos_coeff : ∀ i : V, 0 < lam2 - a * weightedDegree G p i)
    (hspec : lam2 * ((fun i ↦ f t i - f_bar) ⬝ᵥ (fun i ↦ f t i - f_bar)) ≤
      (fun i ↦ f t i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f t i - f_bar)))
    (htrig : ∀ i : V,
      weightedDegree G p i * (e t i) ^ 2 ≤
        ρ i * a * (lam2 - a * weightedDegree G p i) * (f t i - f_bar) ^ 2)
    (hf : HasDerivWithinAt f (eventTriggeredFitnessField G P p (f t + e t)) (Set.Ici t) t) :
    ∃ dV : ℝ,
      HasDerivWithinAt (fun u ↦ shiftedLyapunovCandidate P_inv (f u) f_bar) dV (Set.Ici t) t ∧
      (dV = 0 ↔ ∀ i : V, f t i = f_bar) ∧
      ((∀ i : V, f t i = f_bar) → eventTriggeredFitnessField G P p (f t + e t) = 0) := by
  have hcor := shifted_dissipation_eq_zero_iff_consensus G P hp (f t) (e t) f_bar lam2 a ha hρ
    hpos_coeff hspec htrig
  refine ⟨-((fun i ↦ f t i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ (fun i ↦ f t i - f_bar)) +
      (fun i ↦ f t i - f_bar) ⬝ᵥ (stateLaplacian G p *ᵥ e t)),
    hasDerivWithinAt_shiftedLyapunovCandidate G hsymm hinv p f_bar hf, hcor.1, fun hcons ↦ ?_⟩
  rw [eventTriggeredFitnessField_def, (hcor.2 hcons).2.2, neg_zero]

end Corollary42

/-! ### Section 4.2.2: Connected-Component Decomposition and Isolated Strategies -/

section ConnectedComponents

variable {V : Type*} [Fintype V]

/-- Every neighbor $j \in \mathcal{N}_i$ lies in the same connected component of $\mathcal{G}$ as
$i$, so $(L(p) x)_i$ restricts to the connected component of $i$ (Section 4.2.2). -/
theorem stateLaplacian_mulVec_apply_eq_componentSum (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] (p x : V → ℝ) (i : V) :
    (stateLaplacian G p *ᵥ x) i =
      ∑ j ∈ G.neighborFinset i with G.connectedComponentMk j = G.connectedComponentMk i,
        p i * p j * (x i - x j) := by
  rw [stateLaplacian_mulVec_apply]
  refine (Finset.sum_filter_of_ne ?_).symm
  intro j hj _
  have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
  exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm

/-- Connected-component quadratic form decomposition (Section 4.2.2):
$x^\top L(p) x$ decomposes as a direct sum over the connected components $c$ of $\mathcal{G}$. -/
theorem dotProduct_stateLaplacian_mulVec_eq_sum_components (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] (p x : V → ℝ) :
    x ⬝ᵥ (stateLaplacian G p *ᵥ x) =
      ∑ c : G.ConnectedComponent, (1 / 2 : ℝ) *
        ∑ i : V, ∑ j : V,
          if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0 := by
  have hrhs : (∑ c : G.ConnectedComponent, (1 / 2 : ℝ) *
        ∑ i : V, ∑ j : V,
          if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ c : G.ConnectedComponent,
        ∑ i : V, ∑ j : V,
          if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0 := by
    rw [← Finset.mul_sum]
  rw [dotProduct_stateLaplacian_mulVec_eq, hrhs]
  congr 1
  rw [Finset.sum_comm (f := fun (c : G.ConnectedComponent) (i : V) ↦
    ∑ j : V, if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (f := fun (c : G.ConnectedComponent) (j : V) ↦
    if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle :
      (∑ c : G.ConnectedComponent,
        if G.connectedComponentMk i = c ∧ G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0) =
      ∑ c : G.ConnectedComponent,
        if c = G.connectedComponentMk i then
          (if G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c = G.connectedComponentMk i
    · subst hc
      simp
    · have hc' : G.connectedComponentMk i ≠ c := Ne.symm hc
      simp [hc, hc']
  rw [hsingle, Finset.sum_ite_eq' Finset.univ (G.connectedComponentMk i)]
  simp

/-- Isolated node / abandoned strategy property (Section 4.2.2): if $p_i = 0$, then row $i$ and
column $i$ of $L(p)$ vanish identically, so $(L(p) v)_i = 0$ and $(N(p) v)_i = 0$ for diagonal
$\Pi = \mathrm{diag}(\pi)$. -/
theorem stateLaplacian_row_col_zero_of_coord_zero (G : SimpleGraph V) [DecidableEq V]
    {p : V → ℝ} {i : V} (hpi : p i = 0) :
    (∀ j : V, stateLaplacian G p i j = 0) ∧
    (∀ j : V, stateLaplacian G p j i = 0) ∧
    (∀ v : V → ℝ, (stateLaplacian G p *ᵥ v) i = 0) ∧
    (∀ π v : V → ℝ, (fitnessOperator G (Matrix.diagonal π) p *ᵥ v) i = 0) := by
  classical
  have hrow : ∀ j : V, stateLaplacian G p i j = 0 := by
    intro j
    rw [stateLaplacian_def]
    by_cases hij : i = j
    · subst hij
      rw [G.weightedLapMatrix_apply_same]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [hpi]
    · rw [G.weightedLapMatrix_apply_of_ne _ hij]
      split_ifs <;> simp [hpi]
  have hcol : ∀ j : V, stateLaplacian G p j i = 0 := by
    intro j
    have hsymm := isSymm_stateLaplacian G p
    have hij : stateLaplacian G p j i = stateLaplacian G p i j := by
      simpa [transpose_apply] using congrFun (congrFun hsymm.eq i) j
    rw [hij, hrow j]
  have hLmul : ∀ v : V → ℝ, (stateLaplacian G p *ᵥ v) i = 0 := by
    intro v
    simp [mulVec, dotProduct, hrow]
  refine ⟨hrow, hcol, hLmul, fun π v ↦ ?_⟩
  rw [fitnessOperator_def, ← mulVec_mulVec, mulVec_diagonal, hLmul, mul_zero]

end ConnectedComponents

/-! ### Compiling Counterexamples for Theorem 4.1 and Corollary 4.2 -/

section Counterexamples

private lemma compl_singleton_zero_fin2 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide

private lemma compl_singleton_one_fin2 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide

/-- Explicit counterexample on $K_2$ (`V = Fin 2`, `G = ⊤`) showing that the unweighted
event-trigger condition (Theorem 4.1, unnumbered inequality on line 279 and Eq. (17)) does not
guarantee $\dot{V} \le 0$ when $p_i p_j \ne 1$: with $p = (10, 10) \in \Delta_{20}$,
$f = (1, -1) \perp \mathbf{1}_2$, $\lambda_2 = 200$, $a = 100$, $\rho = (1/2, 1/2)$, and
$e = (-7, 7)$, the unweighted inequality holds strictly at every vertex ($49 \le 5000$) while
$-(f^\top L(p) f + f^\top L(p) e) = 2400 > 0$. -/
theorem theorem2_unweighted_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℝ := ![10, 10]
    let f : Fin 2 → ℝ := ![1, -1]
    let e : Fin 2 → ℝ := ![-7, 7]
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : ℝ := 100
    G.Connected ∧
    p ∈ populationSimplex (Fin 2) 20 ∧
    f ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 ∧
    f ⬝ᵥ (stateLaplacian G p *ᵥ f) = 200 * (f ⬝ᵥ f) ∧
    (∀ i : Fin 2, 0 < ρ i ∧ ρ i < 1) ∧
    (∀ i : Fin 2, 0 < 200 - a * (G.degree i : ℝ)) ∧
    (∀ i : Fin 2,
      e i ^ 2 ≤ ρ i * a * (200 - a * (G.degree i : ℝ)) / (G.degree i : ℝ) * f i ^ 2) ∧
    -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) = 2400 ∧
    0 < -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hp : (![10, 10] : Fin 2 → ℝ) ∈ populationSimplex (Fin 2) 20 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
      norm_num
  have horth : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hLf : stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![1, -1] = ![200, -200] := by
    ext i
    fin_cases i <;>
      simp [stateLaplacian_mulVec_apply, compl_singleton_zero_fin2, compl_singleton_one_fin2] <;>
      norm_num
  have hLe : stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![-7, 7] = ![-1400, 1400] := by
    ext i
    fin_cases i <;>
      simp [stateLaplacian_mulVec_apply, compl_singleton_zero_fin2, compl_singleton_one_fin2] <;>
      norm_num
  have hspec : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
      (stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![1, -1]) =
      200 * ((![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1]) := by
    rw [hLf]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hρ : ∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) i < 1 := by
    intro i
    fin_cases i <;> norm_num
  have hdeg : ∀ i : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree i : ℝ) = 1 := by
    intro i
    fin_cases i <;> simp
  have ha_pos : ∀ i : Fin 2, 0 < 200 - 100 * ((⊤ : SimpleGraph (Fin 2)).degree i : ℝ) := by
    intro i
    rw [hdeg i]
    norm_num
  have htrig : ∀ i : Fin 2,
      (![-7, 7] : Fin 2 → ℝ) i ^ 2 ≤
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * 100 *
          (200 - 100 * ((⊤ : SimpleGraph (Fin 2)).degree i : ℝ)) /
          ((⊤ : SimpleGraph (Fin 2)).degree i : ℝ) * (![1, -1] : Fin 2 → ℝ) i ^ 2 := by
    intro i
    rw [hdeg i]
    fin_cases i <;> norm_num
  have hvdot : -((![1, -1] : Fin 2 → ℝ) ⬝ᵥ
      (stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![1, -1]) +
      (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
        (stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![-7, 7])) = 2400 := by
    rw [hLf, hLe]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hconn, hp, horth, hspec, hρ, ha_pos, htrig, hvdot, by linarith⟩

/-- Explicit consensus-mode counterexample on $K_2$ (`V = Fin 2`, `G = ⊤`) showing that the
unnumbered Fiedler inequality $f^\top L(p) f \ge \lambda_2 f^\top f$ in Theorem 4.1 (line 292)
requires $f \perp \mathbf{1}_n$: for $f = (1, 1) \ne 0$,
$f^\top L(p) f = 0 < 400 = 200 f^\top f$. -/
theorem theorem2_consensus_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℝ := ![10, 10]
    let f : Fin 2 → ℝ := ![1, 1]
    G.Connected ∧
    f ≠ 0 ∧
    f ⬝ᵥ (stateLaplacian G p *ᵥ f) = 0 ∧
    200 * (f ⬝ᵥ f) = 400 ∧
    f ⬝ᵥ (stateLaplacian G p *ᵥ f) < 200 * (f ⬝ᵥ f) := by
  dsimp only
  have hLf : stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![1, 1] = ![0, 0] := by
    ext i
    fin_cases i <;>
      simp [stateLaplacian_mulVec_apply, compl_singleton_zero_fin2, compl_singleton_one_fin2]
  have hquad : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
      (stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![10, 10] *ᵥ ![1, 1]) = 0 := by
    rw [hLf]
    simp [dotProduct, Fin.sum_univ_two]
  have hnorm : 200 * ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1]) = 400 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨SimpleGraph.connected_top, hne, hquad, hnorm, by linarith⟩

/-- Explicit counterexample on $K_2$ (`V = Fin 2`, `G = ⊤`) disproving unshifted Corollary 4.2
even under the repaired weighted uncentered trigger rule: with $p = (1, 1) \in \Delta_2$ (so
$d_i(p) = 1$, $\lambda_2 = 2$), $a = 1$, $\rho = (1/2, 1/2)$, $f = (10, 11)$ (away from
consensus), and $e = (1/2, -1/2)$, every weighted uncentered trigger inequality holds strictly,
yet both the unshifted Lyapunov derivative $\dot{V}(f) = -(f^\top L(p) f + f^\top L(p) e) = 0$
and $L(p)(f + e) = 0$ vanish away from consensus. -/
theorem cor1_unshifted_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → ℝ := ![10, 11]
    let e : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : ℝ := 1
    G.Connected ∧
    p ∈ populationSimplex (Fin 2) 2 ∧
    f 0 ≠ f 1 ∧
    (∀ i : Fin 2, 0 < ρ i ∧ ρ i < 1) ∧
    (∀ i : Fin 2, 0 < 2 - a * weightedDegree G p i) ∧
    (∀ i : Fin 2,
      weightedDegree G p i * e i ^ 2 ≤
        ρ i * a * (2 - a * weightedDegree G p i) * f i ^ 2) ∧
    -(f ⬝ᵥ (stateLaplacian G p *ᵥ f) + f ⬝ᵥ (stateLaplacian G p *ᵥ e)) = 0 ∧
    stateLaplacian G p *ᵥ (f + e) = 0 := by
  dsimp only
  have hwd : ∀ i : Fin 2, weightedDegree (⊤ : SimpleGraph (Fin 2)) ![1, 1] i = 1 := by
    intro i
    fin_cases i <;>
      simp [weightedDegree_def, compl_singleton_zero_fin2, compl_singleton_one_fin2]
  have hp : (![1, 1] : Fin 2 → ℝ) ∈ populationSimplex (Fin 2) 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]
    norm_num
  have hLf : stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![1, 1] *ᵥ ![10, 11] = ![-1, 1] := by
    ext i
    fin_cases i <;>
      simp [stateLaplacian_mulVec_apply, compl_singleton_zero_fin2, compl_singleton_one_fin2] <;>
      norm_num
  have hLe : stateLaplacian (⊤ : SimpleGraph (Fin 2)) ![1, 1] *ᵥ ![1 / 2, -1 / 2] = ![1, -1] := by
    ext i
    fin_cases i <;>
      simp [stateLaplacian_mulVec_apply, compl_singleton_zero_fin2, compl_singleton_one_fin2] <;>
      norm_num
  refine ⟨SimpleGraph.connected_top, hp, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by rw [hwd i]; norm_num,
    fun i ↦ by rw [hwd i]; fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [hLf, hLe]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [mulVec_add, hLf, hLe]
    ext i
    fin_cases i <;> simp

end Counterexamples

end Papers.arxiv_1807_08679
