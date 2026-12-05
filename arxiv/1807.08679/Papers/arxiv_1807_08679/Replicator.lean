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

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1807_08679.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Monoid

/-!
# Replicator Dynamics, State-Dependent Laplacian, and Fitness Consensus Protocol

Formalizes Section 3 and Section 4 (Remark 1 and Section 4.1, Remark 2) of Bansode, Jadhav,
Patil, and Singh (`arXiv:1807.08679v1`):
1. Centralized replicator dynamic (Eq. (3)) and distributed replicator dynamic (Eq. (4)).
2. State-dependent graph Laplacian $L(p) = G.\mathrm{weightedLapMatrix}(p_i p_j)$ (Eq. (6)),
   proving $\dot{p} = L(p) f(p)$ (Eq. (5)), symmetry, positive semidefiniteness on
   $\mathbb{R}^V_+$, $L(p)\mathbf{1}_V = 0$, and uniform entry, spectral-norm, and derivative
   bounds on $\Delta$ (Section 3.1, properties 1–2).
3. Mass conservation and simplex invariance of $\Delta$ under both replicator dynamics via
   integrating factors.
4. The fitness consensus protocol $\dot{f}(p) = -N(p) f(p)$ with $N(p) = \Pi L(p)$ (Eqs. (9)–(10)),
   proving $N(p)\mathbf{1}_V = 0$ (Eq. (12)), $\Pi^{-1} N(p) = L(p) \ge 0$ (Eq. (11)), and
   coordinate-wise steady-state concurrency $\dot{f}_i = -\pi_{ii}\dot{p}_i$ (Remark 1, Eq. (13)).

## Main declarations

- `avgFitness`, `centralizedReplicatorField`, `distributedReplicatorField`
- `stateLaplacian` (`_def`, `isSymm_stateLaplacian`, `stateLaplacian_mulVec_apply`,
  `stateLaplacian_mulVec_eq_distributedReplicatorField`, `stateLaplacian_mulVec_ones_eq_zero`,
  `dotProduct_stateLaplacian_mulVec_eq`, `posSemidef_stateLaplacian`,
  `abs_stateLaplacian_entry_le`), `spectralNorm`, `stateLaplacianDeriv`
- `sum_centralizedReplicatorField_eq_zero`, `sum_distributedReplicatorField_eq_zero`,
  `nonneg_of_hasDerivAt_mul`, `pos_of_hasDerivAt_mul`, `simplex_invariant_of_replicator`,
  `simplex_invariant_of_distributedReplicator`
- `fitnessOperator` (`_def`, `hasDerivAt_quadraticFitness_of_replicator`,
  `fitnessOperator_mulVec_ones_eq_zero`, `fitnessOperator_weighted_posSemidef`,
  `hasDerivAt_coord_relat`, `steady_state_concurrent_iff`, `sampledPopulationOfFitness`)

## Source correspondence

`ieee_temp.tex` (`arXiv:1807.08679v1`):
- Section 3 (Eqs. (3)–(4)): `avgFitness`, `centralizedReplicatorField`,
  `distributedReplicatorField`, `simplex_invariant_of_replicator`.
- Section 3.1 (Eqs. (5)–(6), properties 1–2): `stateLaplacian`, `posSemidef_stateLaplacian`,
  `abs_stateLaplacian_entry_le`, `spectralNorm_stateLaplacian_le`,
  `spectralNorm_stateLaplacianDeriv_le`.
- Section 3.2 (Eqs. (9)–(12)): `fitnessOperator`, `hasDerivAt_quadraticFitness_of_replicator`,
  `fitnessOperator_mulVec_ones_eq_zero`, `fitnessOperator_weighted_posSemidef`.
- Section 4, Remark 1 (Eq. (13)) & Section 4.1, Remark 2: `hasDerivAt_coord_relat`,
  `steady_state_concurrent_iff`, `sampledPopulationOfFitness`.

## Formalization notes

- Eq. (11) ($N(p) \ge 0$) is formalized as $\Pi^{-1}$-weighted positive semidefiniteness
  $\Pi^{-1} N(p) = L(p) \ge 0$ (`fitnessOperator_weighted_posSemidef`), because $N(p) = \Pi L(p)$
  is generally non-symmetric and not Euclidean positive semidefinite for non-scalar $\Pi$.
-/

@[expose] public section

open Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_1807_08679

/-! ### Replicator Vector Fields and State-Dependent Laplacian -/

section ReplicatorFields

variable {V : Type*} [Fintype V]

/-- Population-weighted average fitness
$\bar{f}(p) = \frac{1}{P_{\mathrm{tot}}} \sum_{j \in V} p_j f_j$. -/
noncomputable def avgFitness (P_tot : ℝ) (f p : V → ℝ) : ℝ :=
  (1 / P_tot) * ∑ j : V, p j * f j

/-- Definitional expansion of `avgFitness`. -/
theorem avgFitness_def (P_tot : ℝ) (f p : V → ℝ) :
    avgFitness P_tot f p = (1 / P_tot) * ∑ j : V, p j * f j := rfl

/-- Centralized replicator vector field $\dot{p}_i = p_i [f_i(p) - \bar{f}(p)]$ (Eq. (3)). -/
noncomputable def centralizedReplicatorField (P_tot : ℝ) (f : (V → ℝ) → (V → ℝ))
    (p : V → ℝ) (i : V) : ℝ :=
  p i * (f p i - avgFitness P_tot (f p) p)

/-- Definitional expansion of `centralizedReplicatorField`. -/
theorem centralizedReplicatorField_def (P_tot : ℝ) (f : (V → ℝ) → (V → ℝ))
    (p : V → ℝ) (i : V) :
    centralizedReplicatorField P_tot f p i = p i * (f p i - avgFitness P_tot (f p) p) := rfl

/-- Distributed replicator vector field
$\dot{p}_i = \sum_{j \in \mathcal{N}_i} p_i p_j (f_i(p) - f_j(p))$ (Eq. (4)). -/
def distributedReplicatorField (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : (V → ℝ) → (V → ℝ)) (p : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, p i * p j * (f p i - f p j)

/-- Definitional expansion of `distributedReplicatorField`. -/
theorem distributedReplicatorField_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : (V → ℝ) → (V → ℝ)) (p : V → ℝ) (i : V) :
    distributedReplicatorField G f p i =
      ∑ j ∈ G.neighborFinset i, p i * p j * (f p i - f p j) := rfl

/-- State-dependent interaction graph Laplacian $L(p)$ (Eq. (6)) with edge weights
$w_{ij}(p) = p_i p_j$. -/
noncomputable def stateLaplacian (G : SimpleGraph V) (p : V → ℝ) [DecidableEq V] :
    Matrix V V ℝ :=
  G.weightedLapMatrix (fun i j ↦ p i * p j)

/-- Definitional expansion of `stateLaplacian`. -/
theorem stateLaplacian_def (G : SimpleGraph V) (p : V → ℝ) [DecidableEq V] :
    stateLaplacian G p = G.weightedLapMatrix (fun i j ↦ p i * p j) := rfl

/-- `stateLaplacian G p` is real symmetric for every state `p`. -/
theorem isSymm_stateLaplacian (G : SimpleGraph V) (p : V → ℝ) [DecidableEq V] :
    (stateLaplacian G p).IsSymm :=
  G.isSymm_weightedLapMatrix fun i j ↦ mul_comm (p i) (p j)

/-- Coordinate action of `stateLaplacian G p`:
$(L(p) v)_i = \sum_{j \in \mathcal{N}_i} p_i p_j (v_i - v_j)$. -/
theorem stateLaplacian_mulVec_apply (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (p v : V → ℝ) (i : V) :
    (stateLaplacian G p *ᵥ v) i = ∑ j ∈ G.neighborFinset i, p i * p j * (v i - v j) := by
  simp only [mulVec, dotProduct, stateLaplacian_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [G.weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k i then p k * p i else 0) * v i =
      ∑ j ∈ G.neighborFinset i, p i * p j * v i := by
    simp only [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ ?_
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, G.adj_comm]
    · ring
  have hoff : (∑ j ∈ Finset.univ.erase i,
      G.weightedLapMatrix (fun a b ↦ p a * p b) i j * v j) =
      -(∑ j ∈ G.neighborFinset i, p i * p j * v j) := by
    have h1 : ∑ j ∈ Finset.univ.erase i,
        G.weightedLapMatrix (fun a b ↦ p a * p b) i j * v j =
        -(∑ j ∈ Finset.univ.erase i, if G.Adj i j then p i * p j * v j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [G.weightedLapMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hj).symm]
      split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Matrix form of the multi-agent distributed replicator dynamic (Eq. (5)):
$L(p) f(p) = \dot{p}_{\mathrm{DRD}}(p)$. -/
theorem stateLaplacian_mulVec_eq_distributedReplicatorField (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (f : (V → ℝ) → (V → ℝ)) (p : V → ℝ) :
    stateLaplacian G p *ᵥ f p = distributedReplicatorField G f p := by
  ext i
  exact stateLaplacian_mulVec_apply G p (f p) i

/-- The all-ones vector lies in the kernel of `stateLaplacian G p`: $L(p)\mathbf{1}_V = 0$. -/
theorem stateLaplacian_mulVec_ones_eq_zero (G : SimpleGraph V) [DecidableEq V] (p : V → ℝ) :
    stateLaplacian G p *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  classical
  ext i
  simp [stateLaplacian_mulVec_apply]

/-- Quadratic form of `stateLaplacian G p`:
$x^\top L(p) x = \frac{1}{2} \sum_{i \sim j} p_i p_j (x_i - x_j)^2$. -/
theorem dotProduct_stateLaplacian_mulVec_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (p x : V → ℝ) :
    x ⬝ᵥ (stateLaplacian G p *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0 := by
  have h1 : x ⬝ᵥ (stateLaplacian G p *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * x i * (x i - x j) else 0 := by
    simp only [dotProduct, stateLaplacian_mulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ ?_
    · ext j
      simp
    · ring
  have h2 : x ⬝ᵥ (stateLaplacian G p *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * x j * (x j - x i) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      simp only [hadj, hadj', ↓reduceIte]
      ring
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hsum : 2 * (x ⬝ᵥ (stateLaplacian G p *ᵥ x)) =
      ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0 := by
    calc
      2 * (x ⬝ᵥ (stateLaplacian G p *ᵥ x))
          = (x ⬝ᵥ (stateLaplacian G p *ᵥ x)) + (x ⬝ᵥ (stateLaplacian G p *ᵥ x)) := two_mul _
      _ = (∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * x i * (x i - x j) else 0) +
            (∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * x j * (x j - x i) else 0) := by
          conv_lhs =>
            arg 1
            rw [h1]
          conv_lhs =>
            arg 2
            rw [h2]
      _ = ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (x i - x j) ^ 2 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
  linarith

/-- Whenever `∀ i, 0 ≤ p i`, `stateLaplacian G p` is real symmetric positive semidefinite. -/
theorem posSemidef_stateLaplacian (G : SimpleGraph V) [DecidableEq V] {p : V → ℝ}
    (hp : ∀ i : V, 0 ≤ p i) : (stateLaplacian G p).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_stateLaplacian G p, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_stateLaplacian_mulVec_eq]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  · exact le_rfl

/-- Uniform entrywise bound for `stateLaplacian G p` on `populationSimplex V P_tot`
(Section 3.1, property 1). -/
theorem abs_stateLaplacian_entry_le (G : SimpleGraph V) [DecidableEq V] {P_tot : ℝ}
    {p : V → ℝ} (hp : p ∈ populationSimplex V P_tot) (i j : V) :
    |stateLaplacian G p i j| ≤ (Fintype.card V : ℝ) * P_tot ^ 2 := by
  classical
  have hP0 : 0 ≤ P_tot := by
    rw [← hp.2]
    exact Finset.sum_nonneg fun k _ ↦ hp.1 k
  have hprod : ∀ a b : V, |p a * p b| ≤ P_tot ^ 2 := fun a b ↦ by
    rw [abs_mul, abs_of_nonneg (hp.1 a), abs_of_nonneg (hp.1 b), sq]
    exact mul_le_mul (le_total_of_mem_populationSimplex hp a)
      (le_total_of_mem_populationSimplex hp b) (hp.1 b) hP0
  rw [stateLaplacian_def]
  by_cases hij : i = j
  · subst hij
    rw [G.weightedLapMatrix_apply_same]
    calc
      |∑ k : V, if G.Adj k i then p k * p i else 0|
          ≤ ∑ k : V, |if G.Adj k i then p k * p i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : V, P_tot ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs
          · exact hprod k i
          · rw [abs_zero]
            exact sq_nonneg P_tot
      _ = (Fintype.card V : ℝ) * P_tot ^ 2 := by simp
  · rw [G.weightedLapMatrix_apply_of_ne _ hij]
    split_ifs
    · rw [abs_neg]
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
        exact Nat.one_le_cast.mpr hpos
      calc
        |p i * p j| ≤ P_tot ^ 2 := hprod i j
        _ = 1 * P_tot ^ 2 := (one_mul _).symm
        _ ≤ (Fintype.card V : ℝ) * P_tot ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg P_tot)
    · rw [abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg P_tot)

/-- Spectral ($\ell_2$-operator) norm $\|M\|_2$ of a real square matrix acting on
`EuclideanSpace ℝ V`. -/
noncomputable def spectralNorm [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def [DecidableEq V] (M : Matrix V V ℝ) :
    spectralNorm M = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := rfl

/-- `spectralNorm M` is always nonnegative. -/
theorem spectralNorm_nonneg [DecidableEq V] (M : Matrix V V ℝ) : 0 ≤ spectralNorm M :=
  norm_nonneg _

/-- Euclidean matrix-vector norm bound $\|M x\|_2 \le \|M\|_2 \|x\|_2$. -/
theorem spectralNorm_mulVec_le [DecidableEq V] (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ spectralNorm M * ‖x‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
  have hx : Matrix.toEuclideanCLM (𝕜 := ℝ) M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    calc
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x
          = Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x.ofLp) := by rw [WithLp.toLp_ofLp]
      _ = WithLp.toLp 2 (M *ᵥ x.ofLp) := Matrix.toEuclideanCLM_toLp M x.ofLp
  rwa [spectralNorm_def, ← hx]

/-- Submultiplicativity of the spectral norm: $\|A B\|_2 \le \|A\|_2 \|B\|_2$. -/
theorem spectralNorm_mul_le [DecidableEq V] (A B : Matrix V V ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  simp only [spectralNorm_def, Matrix.l2_opNorm_toEuclideanCLM]
  exact Matrix.l2_opNorm_mul A B

/-- Spectral ($\ell_2$-operator) norm bound from a uniform entrywise bound $|M_{ij}| \le B$:
$\|M\|_2 \le |V| \cdot B$. -/
theorem spectralNorm_le_of_entry_bound [DecidableEq V] (M : Matrix V V ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hent : ∀ i j : V, |M i j| ≤ B) :
    spectralNorm M ≤ (Fintype.card V : ℝ) * B := by
  rw [spectralNorm_def]
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound
    (mul_nonneg (Nat.cast_nonneg _) hB) fun x ↦ ?_
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * B * ‖x‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (norm_nonneg x)
  suffices hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤
      ((Fintype.card V : ℝ) * B * ‖x‖) ^ 2 by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : V, (∑ j : V, M i j * x.ofLp j) ^ 2 ≤
      ((Fintype.card V : ℝ) * B ^ 2) * ∑ j : V, x.ofLp j ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun j ↦ M i j)
      (fun j ↦ x.ofLp j)
    have hMrow : ∑ j : V, M i j ^ 2 ≤ (Fintype.card V : ℝ) * B ^ 2 := by
      calc
        ∑ j : V, M i j ^ 2 = ∑ j : V, |M i j| ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ (sq_abs (M i j)).symm
        _ ≤ ∑ _j : V, B ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hent i j)
        _ = (Fintype.card V : ℝ) * B ^ 2 := by simp
    exact hcs.trans (mul_le_mul_of_nonneg_right hMrow (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  calc
    ∑ i : V, (∑ j : V, M i j * x.ofLp j) ^ 2
        ≤ ∑ _i : V, ((Fintype.card V : ℝ) * B ^ 2) * ∑ j : V, x.ofLp j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((Fintype.card V : ℝ) * B * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow,
            EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          ring

/-- Uniform spectral norm bound on `stateLaplacian G p` over `populationSimplex V P_tot`
(Section 3.1, property 1). -/
theorem spectralNorm_stateLaplacian_le (G : SimpleGraph V) [DecidableEq V] {P_tot : ℝ}
    {p : V → ℝ} (hp : p ∈ populationSimplex V P_tot) :
    spectralNorm (stateLaplacian G p) ≤ (Fintype.card V : ℝ) ^ 2 * P_tot ^ 2 := by
  have hB : 0 ≤ (Fintype.card V : ℝ) * P_tot ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg P_tot)
  calc
    spectralNorm (stateLaplacian G p)
        ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * P_tot ^ 2) :=
          spectralNorm_le_of_entry_bound (stateLaplacian G p) hB (abs_stateLaplacian_entry_le G hp)
    _ = (Fintype.card V : ℝ) ^ 2 * P_tot ^ 2 := by ring

/-- Existence of a strict uniform spectral norm bound $\eta > 0$ with $\|L(p)\| < \eta$ for all
$p \in \Delta$ (Section 3.1, property 1). -/
theorem exists_spectralNorm_stateLaplacian_lt (G : SimpleGraph V) [DecidableEq V] (P_tot : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ populationSimplex V P_tot, spectralNorm (stateLaplacian G p) < η := by
  refine ⟨(Fintype.card V : ℝ) ^ 2 * P_tot ^ 2 + 1, by positivity, fun p hp ↦ ?_⟩
  linarith [spectralNorm_stateLaplacian_le G hp]

/-- Directional derivative $DL(p)[h]$ of `stateLaplacian G` at `p` in direction `h`, given by
the weighted Laplacian with linearized edge weights $p_i h_j + h_i p_j$. -/
noncomputable def stateLaplacianDeriv (G : SimpleGraph V) [DecidableEq V] (p h : V → ℝ) :
    Matrix V V ℝ :=
  G.weightedLapMatrix (fun i j ↦ p i * h j + h i * p j)

/-- Definitional expansion of `stateLaplacianDeriv`. -/
theorem stateLaplacianDeriv_def (G : SimpleGraph V) [DecidableEq V] (p h : V → ℝ) :
    stateLaplacianDeriv G p h = G.weightedLapMatrix (fun i j ↦ p i * h j + h i * p j) := rfl

/-- Exact quadratic increment identity $L(p + h) - L(p) = DL(p)[h] + L(h)$. -/
theorem stateLaplacian_add_sub_eq (G : SimpleGraph V) [DecidableEq V] (p h : V → ℝ) :
    stateLaplacian G (p + h) - stateLaplacian G p =
      stateLaplacianDeriv G p h + stateLaplacian G h := by
  classical
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, stateLaplacian_def, stateLaplacian_def,
    stateLaplacian_def, stateLaplacianDeriv_def]
  by_cases hij : i = j
  · subst hij
    simp only [G.weightedLapMatrix_apply_same (R := ℝ), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.Adj k i
    · simp only [hadj, ↓reduceIte, Pi.add_apply]
      ring
    · simp [hadj]
  · simp only [G.weightedLapMatrix_apply_of_ne (R := ℝ) _ hij]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte, Pi.add_apply]
      ring
    · simp [hadj]

/-- Uniform spectral norm bound on the directional derivative $DL(p)[h]$ over
`populationSimplex V P_tot` (Section 3.1, property 2). -/
theorem spectralNorm_stateLaplacianDeriv_le (G : SimpleGraph V) [DecidableEq V] {P_tot : ℝ}
    {p : V → ℝ} (hp : p ∈ populationSimplex V P_tot) (h : V → ℝ) :
    spectralNorm (stateLaplacianDeriv G p h) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * P_tot * ‖h‖ := by
  classical
  have hP0 : 0 ≤ P_tot := by
    rw [← hp.2]
    exact Finset.sum_nonneg fun k _ ↦ hp.1 k
  have hwt : ∀ a b : V, |p a * h b + h a * p b| ≤ 2 * P_tot * ‖h‖ := fun a b ↦ by
    calc
      |p a * h b + h a * p b| ≤ |p a * h b| + |h a * p b| := abs_add_le _ _
      _ = p a * |h b| + |h a| * p b := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 a), abs_of_nonneg (hp.1 b)]
      _ ≤ P_tot * ‖h‖ + ‖h‖ * P_tot :=
          add_le_add
            (mul_le_mul (le_total_of_mem_populationSimplex hp a) (norm_le_pi_norm h b)
              (abs_nonneg _) hP0)
            (mul_le_mul (norm_le_pi_norm h a) (le_total_of_mem_populationSimplex hp b)
              (hp.1 b) (norm_nonneg h))
      _ = 2 * P_tot * ‖h‖ := by ring
  have hent : ∀ i j : V, |stateLaplacianDeriv G p h i j| ≤
      (Fintype.card V : ℝ) * (2 * P_tot * ‖h‖) := by
    intro i j
    rw [stateLaplacianDeriv_def]
    by_cases hij : i = j
    · subst hij
      rw [G.weightedLapMatrix_apply_same]
      calc
        |∑ k : V, if G.Adj k i then p k * h i + h k * p i else 0|
            ≤ ∑ k : V, |if G.Adj k i then p k * h i + h k * p i else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : V, 2 * P_tot * ‖h‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs
            · exact hwt k i
            · rw [abs_zero]
              positivity
        _ = (Fintype.card V : ℝ) * (2 * P_tot * ‖h‖) := by simp
    · rw [G.weightedLapMatrix_apply_of_ne _ hij]
      split_ifs
      · rw [abs_neg]
        have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
        calc
          |p i * h j + h i * p j| ≤ 2 * P_tot * ‖h‖ := hwt i j
          _ = 1 * (2 * P_tot * ‖h‖) := (one_mul _).symm
          _ ≤ (Fintype.card V : ℝ) * (2 * P_tot * ‖h‖) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      · rw [abs_zero]
        positivity
  have hB : 0 ≤ (Fintype.card V : ℝ) * (2 * P_tot * ‖h‖) := by positivity
  calc
    spectralNorm (stateLaplacianDeriv G p h)
        ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (2 * P_tot * ‖h‖)) :=
          spectralNorm_le_of_entry_bound _ hB hent
    _ = 2 * (Fintype.card V : ℝ) ^ 2 * P_tot * ‖h‖ := by ring

end ReplicatorFields

/-! ### Mass Conservation and Simplex Invariance -/

section SimplexInvariance

variable {V : Type*} [Fintype V]

/-- Total mass conservation under the centralized replicator field (Eq. (3)). -/
theorem sum_centralizedReplicatorField_eq_zero {P_tot : ℝ} (hP : P_tot ≠ 0)
    (f : (V → ℝ) → (V → ℝ)) {p : V → ℝ} (hp : ∑ i : V, p i = P_tot) :
    ∑ i : V, centralizedReplicatorField P_tot f p i = 0 := by
  simp only [centralizedReplicatorField_def, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp, avgFitness_def]
  have h1 : P_tot * ((1 / P_tot) * ∑ j : V, p j * f p j) = ∑ j : V, p j * f p j := by
    field_simp [hP]
  rw [h1, sub_self]

/-- Total mass conservation under the distributed replicator field (Eq. (4)). -/
theorem sum_distributedReplicatorField_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : (V → ℝ) → (V → ℝ)) (p : V → ℝ) :
    ∑ i : V, distributedReplicatorField G f p i = 0 := by
  have h1 : ∑ i : V, distributedReplicatorField G f p i =
      ∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (f p i - f p j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [distributedReplicatorField_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
  have h2 : (∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (f p i - f p j) else 0) =
      -(∑ i : V, ∑ j : V, if G.Adj i j then p i * p j * (f p i - f p j) else 0) := by
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hadj : G.Adj i j
    · simp only [hadj, hadj.symm, ↓reduceIte]
      ring
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  linarith

/-- Integrating-factor representation for scalar multiplicative ODEs $\dot{x}(t) = x(t) g(t)$:
$x(t) = x(0) \exp(\int_0^t g(s)\,ds)$. -/
theorem eq_mul_exp_integral_of_hasDerivAt_mul {x g : ℝ → ℝ} (hg : Continuous g)
    (hode : ∀ t : ℝ, HasDerivAt x (x t * g t) t) (t : ℝ) :
    x t = x 0 * Real.exp (∫ s in (0 : ℝ)..t, g s) := by
  let I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  let E : ℝ → ℝ := fun u ↦ Real.exp (-I u)
  have hI : ∀ u : ℝ, HasDerivAt I (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hE : ∀ u : ℝ, HasDerivAt E (E u * (-g u)) u := fun u ↦
    (hI u).neg.exp
  have hprod : ∀ u : ℝ, HasDerivAt (fun s ↦ x s * E s) 0 u := by
    intro u
    convert (hode u).mul (hE u) using 1
    ring
  have hconst : ∀ u : ℝ, x u * E u = x 0 * E 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun v ↦ (hprod v).differentiableAt) (fun v ↦ (hprod v).deriv) u 0
  have ht := hconst t
  have hE0 : E 0 = 1 := by simp [E, I]
  rw [hE0, mul_one] at ht
  calc
    x t = (x t * E t) * Real.exp (I t) := by
      simp only [E, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x 0 * Real.exp (∫ s in (0 : ℝ)..t, g s) := by rw [ht]

/-- Nonnegativity invariance for $\dot{x}(t) = x(t) g(t)$ with continuous `g`. -/
theorem nonneg_of_hasDerivAt_mul {x g : ℝ → ℝ} (hg : Continuous g)
    (hode : ∀ t : ℝ, HasDerivAt x (x t * g t) t) (hx0 : 0 ≤ x 0) (t : ℝ) :
    0 ≤ x t := by
  rw [eq_mul_exp_integral_of_hasDerivAt_mul hg hode t]
  exact mul_nonneg hx0 (Real.exp_pos _).le

/-- Strict positivity invariance for $\dot{x}(t) = x(t) g(t)$ with continuous `g`. -/
theorem pos_of_hasDerivAt_mul {x g : ℝ → ℝ} (hg : Continuous g)
    (hode : ∀ t : ℝ, HasDerivAt x (x t * g t) t) (hx0 : 0 < x 0) (t : ℝ) :
    0 < x t := by
  rw [eq_mul_exp_integral_of_hasDerivAt_mul hg hode t]
  exact mul_pos hx0 (Real.exp_pos _)

/-- Forward and backward invariance of `populationSimplex V P_tot` under any mass-conserving
multiplicative replicator dynamic $\dot{p}_i(t) = p_i(t) g_i(t)$. -/
theorem simplex_invariant_of_replicator {P_tot : ℝ} {p g : ℝ → V → ℝ}
    (hg_cont : ∀ i : V, Continuous (fun t ↦ g t i))
    (hode : ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ p s i) (p t i * g t i) t)
    (hsum_zero : ∀ t : ℝ, ∑ i : V, p t i * g t i = 0)
    (hp0 : p 0 ∈ populationSimplex V P_tot) (t : ℝ) :
    p t ∈ populationSimplex V P_tot := by
  refine ⟨fun i ↦ nonneg_of_hasDerivAt_mul (x := fun s ↦ p s i) (hg_cont i)
    (fun s ↦ hode s i) (hp0.1 i) t, ?_⟩
  have hsum_deriv : ∀ u : ℝ, HasDerivAt (fun s ↦ ∑ i : V, p s i) 0 u := by
    intro u
    rw [← hsum_zero u]
    exact HasDerivAt.fun_sum fun i _ ↦ hode u i
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hsum_deriv u).differentiableAt)
    (fun u ↦ (hsum_deriv u).deriv) t 0
  exact hconst.trans hp0.2

/-- Simplex invariance of $\Delta$ under the distributed replicator dynamic
$\dot{p}(t) = L(p(t)) f(p(t))$ (Eq. (5)). -/
theorem simplex_invariant_of_distributedReplicator (G : SimpleGraph V) [DecidableEq V]
    {P_tot : ℝ} {f : (V → ℝ) → (V → ℝ)} {p : ℝ → V → ℝ}
    (hp_cont : Continuous p) (hf_cont : Continuous f)
    (hode : ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ p s i) ((stateLaplacian G (p t) *ᵥ f (p t)) i) t)
    (hp0 : p 0 ∈ populationSimplex V P_tot) (t : ℝ) :
    p t ∈ populationSimplex V P_tot := by
  classical
  let g : ℝ → V → ℝ := fun s i ↦ ∑ j ∈ G.neighborFinset i, p s j * (f (p s) i - f (p s) j)
  have hg_cont : ∀ i : V, Continuous (fun s ↦ g s i) := by
    intro i
    dsimp only [g]
    refine Finset.induction_on (G.neighborFinset i) continuous_const fun j s hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    exact ((continuous_apply j |>.comp hp_cont).mul
      (((continuous_apply i).comp (hf_cont.comp hp_cont)).sub
        ((continuous_apply j).comp (hf_cont.comp hp_cont)))).add ih
  have hode_mul : ∀ s : ℝ, ∀ i : V, HasDerivAt (fun u ↦ p u i) (p s i * g s i) s := by
    intro s i
    convert hode s i using 1
    rw [stateLaplacian_mulVec_apply]
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_zero : ∀ s : ℝ, ∑ i : V, p s i * g s i = 0 := by
    intro s
    have h1 : ∀ i : V, p s i * g s i = distributedReplicatorField G f (p s) i := by
      intro i
      simp only [g, distributedReplicatorField_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [h1]
    exact sum_distributedReplicatorField_eq_zero G f (p s)
  exact simplex_invariant_of_replicator hg_cont hode_mul hsum_zero hp0 t

end SimplexInvariance

/-! ### Fitness Consensus Protocol -/

section FitnessConsensus

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Linear parameter-varying fitness consensus operator $N(p) = \Pi L(p)$ from Eq. (10). -/
noncomputable def fitnessOperator (G : SimpleGraph V) (P : Matrix V V ℝ) (p : V → ℝ) :
    Matrix V V ℝ :=
  P * stateLaplacian G p

/-- Definitional expansion of `fitnessOperator`. -/
theorem fitnessOperator_def (G : SimpleGraph V) (P : Matrix V V ℝ) (p : V → ℝ) :
    fitnessOperator G P p = P * stateLaplacian G p := rfl

/-- Fitness consensus ODE (Eqs. (9)–(10)): along $\dot{p} = L(p) f(p)$,
the quadratic fitness vector $f(p) = -\Pi p + b$ evolves via $\dot{f}(p) = -N(p) f(p)$. -/
theorem hasDerivAt_quadraticFitness_of_replicator (G : SimpleGraph V) (P : Matrix V V ℝ)
    (b : V → ℝ) {p : ℝ → V → ℝ} {t : ℝ}
    (hp : HasDerivAt p (stateLaplacian G (p t) *ᵥ quadraticFitness P b (p t)) t) :
    HasDerivAt (fun s ↦ quadraticFitness P b (p s))
      (-(fitnessOperator G P (p t) *ᵥ quadraticFitness P b (p t))) t := by
  have hcoord : ∀ i : V, HasDerivAt (fun s ↦ quadraticFitness P b (p s) i)
      ((-(fitnessOperator G P (p t) *ᵥ quadraticFitness P b (p t))) i) t := by
    intro i
    have hrow : HasDerivAt (fun s ↦ ∑ j : V, P i j * p s j)
        (∑ j : V, P i j * (stateLaplacian G (p t) *ᵥ quadraticFitness P b (p t)) j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hp j).const_mul (P i j)
    have hfit : HasDerivAt (fun s ↦ -(∑ j : V, P i j * p s j) + b i)
        (-(∑ j : V, P i j * (stateLaplacian G (p t) *ᵥ quadraticFitness P b (p t)) j)) t :=
      hrow.neg.add_const (b i)
    convert hfit using 1
    · ext s
      simp [quadraticFitness_apply, mulVec, dotProduct]
    · simp only [Pi.neg_apply, fitnessOperator_def, ← mulVec_mulVec, mulVec, dotProduct]
  exact hasDerivAt_pi.mpr hcoord

/-- Eq. (12): $N(p)\mathbf{1}_V = 0$, so uniform fitness vectors are equilibria
of the fitness consensus protocol. -/
theorem fitnessOperator_mulVec_ones_eq_zero (G : SimpleGraph V) (P : Matrix V V ℝ) (p : V → ℝ) :
    fitnessOperator G P p *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  rw [fitnessOperator_def, ← mulVec_mulVec, stateLaplacian_mulVec_ones_eq_zero, mulVec_zero]

/-- Eq. (11): with respect to the $\Pi^{-1}$-inner product,
$\Pi^{-1} N(p) = L(p) \ge 0$ is symmetric positive semidefinite whenever $\forall i, 0 \le p_i$. -/
theorem fitnessOperator_weighted_posSemidef (G : SimpleGraph V) {P P_inv : Matrix V V ℝ}
    (hinv : P_inv * P = 1) {p : V → ℝ} (hp : ∀ i : V, 0 ≤ p i) :
    (P_inv * fitnessOperator G P p).PosSemidef := by
  rw [fitnessOperator_def, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  exact posSemidef_stateLaplacian G hp

/-- Remark 1 (Eq. (13)): for diagonal $\Pi = \mathrm{diag}(\pi)$,
$\dot{f}_i(p) = -\pi_i \dot{p}_i$ along any differentiable trajectory. -/
theorem hasDerivAt_coord_relat (π b : V → ℝ) {p : ℝ → V → ℝ} {dp : V → ℝ} {t : ℝ}
    (hp : HasDerivAt p dp t) (i : V) :
    HasDerivAt (fun s ↦ quadraticFitness (Matrix.diagonal π) b (p s) i) (-(π i * dp i)) t := by
  have hpi : HasDerivAt (fun s ↦ p s i) (dp i) t := hasDerivAt_pi.mp hp i
  convert (hpi.const_mul (π i)).neg.add_const (b i) using 1
  ext s
  simp [quadraticFitness_apply, mulVec_diagonal]

/-- Concurrency of steady states in Remark 1: when $\pi_i \ne 0$,
$\dot{f}_i = -\pi_i \dot{p}_i = 0 \iff \dot{p}_i = 0$. -/
theorem steady_state_concurrent_iff {π_i dp_i : ℝ} (hπ : π_i ≠ 0) :
    -(π_i * dp_i) = 0 ↔ dp_i = 0 := by
  simp [hπ]

end FitnessConsensus

section SampledPopulation

variable {V : Type*}

/-- Sampled population scalar $\hat{p}_i = \pi_i^{-1} (b_i - \hat{f}_i)$ reconstructed from the
sampled fitness scalar $\hat{f}_i$ under diagonal $\Pi = \mathrm{diag}(\pi)$ (Section 4.1,
Remark 2). -/
noncomputable def sampledPopulationOfFitness (π b f_hat : V → ℝ) (i : V) : ℝ :=
  (π i)⁻¹ * (b i - f_hat i)

/-- Definitional expansion of `sampledPopulationOfFitness`. -/
theorem sampledPopulationOfFitness_def (π b f_hat : V → ℝ) (i : V) :
    sampledPopulationOfFitness π b f_hat i = (π i)⁻¹ * (b i - f_hat i) := rfl

/-- When $\pi_i \ne 0$, evaluating the affine fitness map at `sampledPopulationOfFitness π b f_hat`
recovers `f_hat i` (Section 4.1, Remark 2). -/
theorem quadraticFitness_sampledPopulationOfFitness [Fintype V] [DecidableEq V]
    {π : V → ℝ} (hπ : ∀ i : V, π i ≠ 0) (b f_hat : V → ℝ) (i : V) :
    quadraticFitness (Matrix.diagonal π) b (sampledPopulationOfFitness π b f_hat) i = f_hat i := by
  simp only [quadraticFitness_apply, mulVec_diagonal, sampledPopulationOfFitness_def]
  have h1 : π i * ((π i)⁻¹ * (b i - f_hat i)) = b i - f_hat i := by
    rw [← mul_assoc, mul_inv_cancel₀ (hπ i), one_mul]
  rw [h1]
  ring

/-- Affine gap identity $\hat{f}_i - f_i(p) = -\pi_i (\hat{p}_i - p_i)$ linking the fitness
sampling error and population sampling error when $\pi_i \ne 0$ (Section 4.1, Remark 2). -/
theorem fitness_sub_eq_neg_mul_sampledPopulation_sub [Fintype V] [DecidableEq V]
    {π : V → ℝ} (hπ : ∀ i : V, π i ≠ 0) (b f_hat p : V → ℝ) (i : V) :
    f_hat i - quadraticFitness (Matrix.diagonal π) b p i =
      -(π i * (sampledPopulationOfFitness π b f_hat i - p i)) := by
  calc
    f_hat i - quadraticFitness (Matrix.diagonal π) b p i
        = quadraticFitness (Matrix.diagonal π) b (sampledPopulationOfFitness π b f_hat) i -
            quadraticFitness (Matrix.diagonal π) b p i := by
          rw [quadraticFitness_sampledPopulationOfFitness hπ]
    _ = -(π i * (sampledPopulationOfFitness π b f_hat i - p i)) := by
          simp only [quadraticFitness_apply, mulVec_diagonal]
          ring

end SampledPopulation

end Papers.arxiv_1807_08679
