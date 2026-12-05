module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic Definitions and Structures of the Minimum Sum-of-Squares Clustering Problem

Core objects, objective functions, solution predicates, attraction sets, natural clustering
partitions, data barycenter/radius sets, and the $k$-means update operator for the minimum
sum-of-squares clustering (MSSC) problem from Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen,
*Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem* (`arXiv:1810.02057v1`,
`CYY_p1_181004f.tex`).

## Main declarations

- **Product bridges (`PiLp 1`, `PiLp 2`)**: `Papers.arxiv_1810_02057.piLp1Equiv`,
  `Papers.arxiv_1810_02057.piLp2Equiv`, `Papers.arxiv_1810_02057.norm_toLp_one_eq_sum`,
  `Papers.arxiv_1810_02057.dist_toLp_one_eq_sum`,
  `Papers.arxiv_1810_02057.norm_toLp_two_sq_eq_sum`,
  `Papers.arxiv_1810_02057.dist_toLp_two_sq_eq_sum`,
  `Papers.arxiv_1810_02057.inner_toLp_two_eq_sum`,
  `Papers.arxiv_1810_02057.mem_ball_piLp1_iff`,
  `Papers.arxiv_1810_02057.mem_closedBall_piLp1_iff`,
  `Papers.arxiv_1810_02057.norm_apply_le_norm_toLp_one`,
  `Papers.arxiv_1810_02057.norm_toLp_one_le_mul_norm`.
- **MSSC problems `(1)` and `(2)`**: `Papers.arxiv_1810_02057.IsIncidenceMatrix`,
  `Papers.arxiv_1810_02057.msscPsi`, `Papers.arxiv_1810_02057.IsBasicSolution`,
  `Papers.arxiv_1810_02057.msscObj`, `Papers.arxiv_1810_02057.continuous_msscObj`,
  `Papers.arxiv_1810_02057.msscObj_comp_perm`, `Papers.arxiv_1810_02057.msscObj_le_msscPsi`,
  `Papers.arxiv_1810_02057.IsGlobalSolution`, `Papers.arxiv_1810_02057.IsLocalSolution`,
  `Papers.arxiv_1810_02057.isLocalSolution_iff_ball`,
  `Papers.arxiv_1810_02057.isLocalSolution_iff_piLp1`,
  `Papers.arxiv_1810_02057.isLocalSolution_iff_piLp2`.
- **Condition `(C1)`, attraction sets, and natural clustering `(3)`**:
  `Papers.arxiv_1810_02057.HasDistinctComponents`,
  `Papers.arxiv_1810_02057.IsNontrivialLocalSolution`,
  `Papers.arxiv_1810_02057.attractionIndexSet`, `Papers.arxiv_1810_02057.attractionSet`,
  `Papers.arxiv_1810_02057.IsAttractiveComponent`, `Papers.arxiv_1810_02057.naturalCluster`,
  `Papers.arxiv_1810_02057.naturalClusterIdx`,
  `Papers.arxiv_1810_02057.naturalClusterIdx_eq_clusterFiber_genVoronoiAssign`,
  `Papers.arxiv_1810_02057.naturalIncidence`,
  `Papers.arxiv_1810_02057.msscPsi_naturalIncidence_eq_msscObj`.
- **Barycenter, radius, subset barycenters, and $k$-means**:
  `Papers.arxiv_1810_02057.dataBarycenter`, `Papers.arxiv_1810_02057.dataRadius`,
  `Papers.arxiv_1810_02057.subsetBarycenterSet`, `Papers.arxiv_1810_02057.kmeansStep`,
  `Papers.arxiv_1810_02057.kmeansStopWith`, `Papers.arxiv_1810_02057.msscObj_kmeansStep_le`.

## Source correspondence

From `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):
- Product space norms (Sec. 2, line 139; Sec. 4, lines 537–553): `piLp1Equiv`, `piLp2Equiv`.
- Problem `(1)` (, lines 142–151): `IsIncidenceMatrix`,
  `msscPsi`, `IsBasicSolution`.
- Problem `(2)` (, lines 155–157; ,
  line 250): `msscObj`, `IsGlobalSolution`, `IsLocalSolution`.
- Condition `(C1)` and  (lines 384–388):
  `HasDistinctComponents`, `IsNontrivialLocalSolution`.
- Definition  (lines 169–172) & index sets (line 198):
  `attractionIndexSet`, `attractionSet`, `IsAttractiveComponent`.
- Natural clustering `(3)` / `\eqref{natural_clusters}` (lines 162–175, 272–273):
  `naturalCluster`, `naturalClusterIdx`, `naturalIncidence`.
- Data barycenter `\eqref{barycenter_A}`, radius $\rho$, and $\mathcal{B}$ (lines 202–204, 223,
  244–248): `dataBarycenter`, `dataRadius`, `subsetBarycenterSet`.
- $k$-means (`Steps 1–5`, `\eqref{new_centroids}`, lines 256–278): `kmeansStep`, `kmeansStopWith`,
  `kmeansStopWith_zero_iff`, `msscObj_kmeansStep_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1810_02057

open ProbabilityTheory

section ProductBridges
variable {n k : ℕ}

/-- Equivalence between `PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))` and
`Fin k → EuclideanSpace ℝ (Fin n)` via `WithLp.equiv`. -/
def piLp1Equiv (n k : ℕ) :
    PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ≃ (Fin k → EuclideanSpace ℝ (Fin n)) :=
  WithLp.equiv 1 (Fin k → EuclideanSpace ℝ (Fin n))
lemma piLp1Equiv_def (n k : ℕ) :
    piLp1Equiv n k = WithLp.equiv 1 (Fin k → EuclideanSpace ℝ (Fin n)) := rfl
@[simp, grind =] lemma piLp1Equiv_apply
    (z : PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) : piLp1Equiv n k z = z.ofLp := rfl
@[simp, grind =] lemma piLp1Equiv_symm_apply (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (piLp1Equiv n k).symm x = WithLp.toLp 1 x := rfl
/-- Equivalence between the Hilbert Euclidean product
`PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))` and `Fin k → EuclideanSpace ℝ (Fin n)` via
`WithLp.equiv`. -/
def piLp2Equiv (n k : ℕ) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ≃ (Fin k → EuclideanSpace ℝ (Fin n)) :=
  WithLp.equiv 2 (Fin k → EuclideanSpace ℝ (Fin n))
lemma piLp2Equiv_def (n k : ℕ) :
    piLp2Equiv n k = WithLp.equiv 2 (Fin k → EuclideanSpace ℝ (Fin n)) := rfl
@[simp, grind =] lemma piLp2Equiv_apply
    (z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) : piLp2Equiv n k z = z.ofLp := rfl
@[simp, grind =] lemma piLp2Equiv_symm_apply (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (piLp2Equiv n k).symm x = WithLp.toLp 2 x := rfl
section
variable (x y : Fin k → EuclideanSpace ℝ (Fin n))
/-- The $\ell_1$-product norm equals the sum of component norms. -/
theorem norm_toLp_one_eq_sum : ‖WithLp.toLp 1 x‖ = ∑ j : Fin k, ‖x j‖ := by
  rw [PiLp.norm_eq_of_L1]
/-- The $\ell_1$-product distance equals `∑ j, ‖x j - y j‖`. -/
theorem dist_toLp_one_eq_sum :
    dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) = ∑ j : Fin k, ‖x j - y j‖ := by
  rw [PiLp.dist_eq_of_L1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dist_eq_norm]
/-- The squared Hilbert $\ell_2$-product norm equals `∑ j, ‖x j‖ ^ 2`. -/
theorem norm_toLp_two_sq_eq_sum : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : Fin k, ‖x j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
/-- The squared Hilbert $\ell_2$-product distance equals `∑ j, ‖x j - y j‖ ^ 2`. -/
theorem dist_toLp_two_sq_eq_sum :
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 = ∑ j : Fin k, ‖x j - y j‖ ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dist_eq_norm]
/-- The inner product on `PiLp 2` is the sum of component inner products. -/
theorem inner_toLp_two_eq_sum :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ j : Fin k, ⟪x j, y j⟫ := by rw [PiLp.inner_apply]
/-- Open ball membership in `PiLp 1` expressed via the sum norm. -/
theorem mem_ball_piLp1_iff {ε : ℝ} :
    WithLp.toLp 1 y ∈ Metric.ball (WithLp.toLp 1 x) ε ↔ ∑ j : Fin k, ‖y j - x j‖ < ε := by
  rw [Metric.mem_ball, dist_toLp_one_eq_sum]
/-- Closed ball membership in `PiLp 1` expressed via the sum norm. -/
theorem mem_closedBall_piLp1_iff {ε : ℝ} :
    WithLp.toLp 1 y ∈ Metric.closedBall (WithLp.toLp 1 x) ε ↔ ∑ j : Fin k, ‖y j - x j‖ ≤ ε := by
  rw [Metric.mem_closedBall, dist_toLp_one_eq_sum]
/-- Each component norm is at most the $\ell_1$-product norm. -/
theorem norm_apply_le_norm_toLp_one (j : Fin k) : ‖x j‖ ≤ ‖WithLp.toLp 1 x‖ :=
  PiLp.norm_apply_le (WithLp.toLp 1 x) j
/-- The $\ell_1$-product norm is bounded by `k * ‖x‖` in the sup norm. -/
theorem norm_toLp_one_le_mul_norm : ‖WithLp.toLp 1 x‖ ≤ (k : ℝ) * ‖x‖ := by
  rw [norm_toLp_one_eq_sum]
  calc ∑ j : Fin k, ‖x j‖ ≤ ∑ _j : Fin k, ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm x j
    _ = (k : ℝ) * ‖x‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end

end ProductBridges

section BasicFormulation
variable {n m k : ℕ}

/-- Binary row-stochastic incidence matrix predicate (`α i j ∈ {0, 1}` and `∑ j, α i j = 1`). -/
def IsIncidenceMatrix (α : Fin m → Fin k → ℝ) : Prop :=
  (∀ i j, α i j = 0 ∨ α i j = 1) ∧ ∀ i, ∑ j, α i j = 1
lemma isIncidenceMatrix_def (α : Fin m → Fin k → ℝ) :
    IsIncidenceMatrix α = ((∀ i j, α i j = 0 ∨ α i j = 1) ∧ ∀ i, ∑ j, α i j = 1) := rfl
@[simp, grind =] lemma isIncidenceMatrix_iff (α : Fin m → Fin k → ℝ) :
    IsIncidenceMatrix α ↔ (∀ i j, α i j = 0 ∨ α i j = 1) ∧ ∀ i, ∑ j, α i j = 1 := Iff.rfl
/-- Every entry of an incidence matrix is `0` or `1`. -/
lemma IsIncidenceMatrix.eq_zero_or_one {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α)
    (i : Fin m) (j : Fin k) : α i j = 0 ∨ α i j = 1 := hα.1 i j
/-- Every entry of an incidence matrix is nonnegative. -/
lemma IsIncidenceMatrix.nonneg {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α)
    (i : Fin m) (j : Fin k) : 0 ≤ α i j := by
  rcases hα.eq_zero_or_one i j with h0 | h1 <;> [rw [h0]; (rw [h1]; exact zero_le_one)]
/-- Every entry of an incidence matrix is at most `1`. -/
lemma IsIncidenceMatrix.le_one {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α)
    (i : Fin m) (j : Fin k) : α i j ≤ 1 := by
  rcases hα.eq_zero_or_one i j with h0 | h1 <;> [(rw [h0]; exact zero_le_one); rw [h1]]
/-- Each row of an incidence matrix sums to `1`. -/
lemma IsIncidenceMatrix.sum_row_eq_one {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α)
    (i : Fin m) : ∑ j : Fin k, α i j = 1 := hα.2 i

/-- Every row of an incidence matrix has a unique index `j` with `α i j = 1`. -/
theorem IsIncidenceMatrix.existsUnique_eq_one {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α)
    (i : Fin m) : ∃! j : Fin k, α i j = 1 := by
  have hsum : ∑ j : Fin k, α i j = 1 := hα.sum_row_eq_one i
  have hex : ∃ j : Fin k, α i j = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j : Fin k, α i j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (hα.eq_zero_or_one i j).resolve_right (hnone j)
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j', j} : Finset (Fin k))) fun q _ _ ↦ hα.nonneg i q
  rw [Finset.sum_pair hne] at hle; linarith
/-- Any assignment `c : Fin m → Fin k` induces an incidence matrix. -/
theorem isIncidenceMatrix_ite (c : Fin m → Fin k) :
    IsIncidenceMatrix fun i j ↦ if c i = j then (1 : ℝ) else 0 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp⟩; dsimp only; split_ifs <;> simp
/-- Every incidence matrix `α` arises from an assignment function `c : Fin m → Fin k`. -/
theorem IsIncidenceMatrix.exists_assign {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α) :
    ∃ c : Fin m → Fin k, ∀ i j, α i j = if c i = j then 1 else 0 := by
  choose c hc _ using fun i ↦ hα.existsUnique_eq_one i
  refine ⟨c, fun i j ↦ ?_⟩
  split_ifs with h
  · rw [← h]; exact hc i
  · exact (hα.eq_zero_or_one i j).resolve_right
      fun h1 ↦ h ((hα.existsUnique_eq_one i).unique h1 (hc i)).symm

section
variable (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))

/-- Mixed-integer MSSC objective
$\psi(\mathbf{x}, \alpha) = \frac{1}{m} \sum_{i=1}^m \sum_{j=1}^k \alpha_{ij}
\|\mathbf{a}^i - \mathbf{x}^j\|^2$. Totalizes to `0` when `m = 0`. -/
noncomputable def msscPsi (α : Fin m → Fin k → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, α i j * ‖a i - x j‖ ^ 2
lemma msscPsi_def (α : Fin m → Fin k → ℝ) :
    msscPsi a x α = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, α i j * ‖a i - x j‖ ^ 2 := rfl
@[simp, grind =] lemma msscPsi_apply (α : Fin m → Fin k → ℝ) :
    msscPsi a x α = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, α i j * ‖a i - x j‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_1810_02057.msscPsi` on any incidence matrix. -/
theorem msscPsi_nonneg {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α) :
    0 ≤ msscPsi a x α := by
  rw [msscPsi_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hα.nonneg i j) (sq_nonneg _))
/-- Evaluation of `msscPsi` on an assignment indicator matrix `if c i = j then 1 else 0`. -/
theorem msscPsi_ite_eq_sum (c : Fin m → Fin k) :
    msscPsi a x (fun i j ↦ if c i = j then 1 else 0) =
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖a i - x (c i)‖ ^ 2 := by
  rw [msscPsi_apply]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [ite_mul])
/-- Bridge identifying `msscPsi` on an assignment indicator matrix with scaled
`ProbabilityTheory.indexedGenCVTEnergy`. -/
theorem msscPsi_ite_eq_indexedGenCVTEnergy (c : Fin m → Fin k) :
    msscPsi a x (fun i j ↦ if c i = j then 1 else 0) =
      (1 / (m : ℝ)) * indexedGenCVTEnergy (fun u g ↦ ‖u - g‖ ^ 2) a c x := by
  rw [msscPsi_ite_eq_sum, indexedGenCVTEnergy_eq_sum_assign]
/-- Bridge identifying `msscPsi` on an assignment indicator matrix with scaled
`ProbabilityTheory.partitionWCSS` over `clusterFiber c`. -/
theorem msscPsi_ite_eq_partitionWCSS (c : Fin m → Fin k) :
    msscPsi a x (fun i j ↦ if c i = j then 1 else 0) =
      (1 / (m : ℝ)) * partitionWCSS Finset.univ (clusterFiber c) a x := by
  rw [msscPsi_ite_eq_indexedGenCVTEnergy, indexedGenCVTEnergy_apply, partitionWCSS_apply]
  exact congrArg _
    (Finset.sum_congr rfl fun j _ ↦ indexedGenClusterLoss_norm_sq_eq_clusterWCSS _ _ _)

/-- Global optimality predicate for problem `(1)`: `(x, α)` is an incidence solution minimizing
`msscPsi a · ·` over all `x' : Fin k → EuclideanSpace ℝ (Fin n)` and incidence matrices `α'`. -/
def IsBasicSolution (α : Fin m → Fin k → ℝ) : Prop :=
  IsIncidenceMatrix α ∧
    ∀ (x' : Fin k → EuclideanSpace ℝ (Fin n)) (α' : Fin m → Fin k → ℝ),
      IsIncidenceMatrix α' → msscPsi a x α ≤ msscPsi a x' α'
lemma isBasicSolution_def (α : Fin m → Fin k → ℝ) :
    IsBasicSolution a x α =
      (IsIncidenceMatrix α ∧
        ∀ (x' : Fin k → EuclideanSpace ℝ (Fin n)) (α' : Fin m → Fin k → ℝ),
          IsIncidenceMatrix α' → msscPsi a x α ≤ msscPsi a x' α') := rfl
@[simp, grind =] lemma isBasicSolution_iff (α : Fin m → Fin k → ℝ) :
    IsBasicSolution a x α ↔
      IsIncidenceMatrix α ∧
        ∀ (x' : Fin k → EuclideanSpace ℝ (Fin n)) (α' : Fin m → Fin k → ℝ),
          IsIncidenceMatrix α' → msscPsi a x α ≤ msscPsi a x' α' := Iff.rfl
end

/-- The matrix component of a basic solution is an incidence matrix. -/
lemma IsBasicSolution.isIncidenceMatrix {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin m → Fin k → ℝ}
    (h : IsBasicSolution a x α) : IsIncidenceMatrix α := h.1
/-- Optimality inequality for a basic solution against any `(x', α')`. -/
lemma IsBasicSolution.le {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin m → Fin k → ℝ} (h : IsBasicSolution a x α)
    (x' : Fin k → EuclideanSpace ℝ (Fin n)) {α' : Fin m → Fin k → ℝ}
    (hα' : IsIncidenceMatrix α') : msscPsi a x α ≤ msscPsi a x' α' := h.2 x' α' hα'

end BasicFormulation

section DCFormulation
variable {n m k : ℕ} [NeZero k]

/-- Unconstrained MSSC objective
$f(\mathbf{x}) = \frac{1}{m} \sum_{i=1}^m \min_{j=1,\dots,k} \|\mathbf{a}^i - \mathbf{x}^j\|^2$,
guarded by `[NeZero k]` and totalizing to `0` when `m = 0`. -/
noncomputable def msscObj (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) *
    ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2)
lemma msscObj_def (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscObj a x = (1 / (m : ℝ)) *
      ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2) := rfl
@[simp, grind =] lemma msscObj_apply (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscObj a x = (1 / (m : ℝ)) *
      ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2) := rfl
private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun p ↦ s.inf' hs (fun j ↦ f j p)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    simpa only [Finset.inf'_cons ht] using (hf a (Finset.mem_cons_self a t)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Joint continuity of `(a, x) ↦ msscObj a x`. -/
theorem continuous_msscObj_uncurry :
    Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin n)) ×
      (Fin k → EuclideanSpace ℝ (Fin n)) ↦ msscObj p.1 p.2) := by
  simp only [msscObj_apply]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finset_inf' Finset.univ_nonempty fun j _ ↦ (((continuous_apply i).comp
      continuous_fst).sub ((continuous_apply j).comp continuous_snd)).norm.pow 2)
/-- Continuity of `x ↦ msscObj a x`. -/
theorem continuous_msscObj (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x : Fin k → EuclideanSpace ℝ (Fin n) ↦ msscObj a x) := by
  simp only [msscObj_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finset_inf' Finset.univ_nonempty fun j _ ↦
      (continuous_const.sub (continuous_apply j)).norm.pow 2)

section
variable (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))

/-- Nonnegativity of `Papers.arxiv_1810_02057.msscObj`. -/
theorem msscObj_nonneg : 0 ≤ msscObj a x := by
  rw [msscObj_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ sq_nonneg _)
/-- Permutation invariance of `msscObj` under reordering of centroid components. -/
theorem msscObj_comp_perm (σ : Equiv.Perm (Fin k)) : msscObj a (x ∘ σ) = msscObj a x := by
  simp only [msscObj_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      Finset.inf'_le (fun q : Fin k ↦ ‖a i - (x ∘ σ) q‖ ^ 2) (Finset.mem_univ (σ.symm j))
  · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      Finset.inf'_le (fun q : Fin k ↦ ‖a i - x q‖ ^ 2) (Finset.mem_univ (σ j))
/-- For any incidence matrix `α`, `msscObj a x ≤ msscPsi a x α`. -/
theorem msscObj_le_msscPsi {α : Fin m → Fin k → ℝ} (hα : IsIncidenceMatrix α) :
    msscObj a x ≤ msscPsi a x α := by
  rw [msscObj_apply, msscPsi_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  set M : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2)
  calc M = (∑ j : Fin k, α i j) * M := by rw [hα.sum_row_eq_one i, one_mul]
    _ = ∑ j : Fin k, α i j * M := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin k, α i j * ‖a i - x j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun q : Fin k ↦ ‖a i - x q‖ ^ 2) (Finset.mem_univ j)) (hα.nonneg i j)

/-- Predicate asserting that `x` is a global solution of the unconstrained MSSC problem `(2)`. -/
def IsGlobalSolution : Prop :=
  ∀ x' : Fin k → EuclideanSpace ℝ (Fin n), msscObj a x ≤ msscObj a x'
lemma isGlobalSolution_def : IsGlobalSolution a x =
    (∀ x' : Fin k → EuclideanSpace ℝ (Fin n), msscObj a x ≤ msscObj a x') := rfl
@[simp, grind =] lemma isGlobalSolution_iff : IsGlobalSolution a x ↔
    ∀ x' : Fin k → EuclideanSpace ℝ (Fin n), msscObj a x ≤ msscObj a x' := Iff.rfl

/-- Predicate asserting that `x` is a local solution of the unconstrained MSSC problem `(2)`. -/
def IsLocalSolution : Prop := IsLocalMin (msscObj a) x
lemma isLocalSolution_def : IsLocalSolution a x = IsLocalMin (msscObj a) x := rfl
@[simp, grind =] lemma isLocalSolution_iff :
    IsLocalSolution a x ↔ IsLocalMin (msscObj a) x := Iff.rfl
/-- Ball characterization of `IsLocalSolution` on `Fin k → EuclideanSpace ℝ (Fin n)`. -/
theorem isLocalSolution_iff_ball :
    IsLocalSolution a x ↔ ∃ ε > 0, ∀ y ∈ Metric.ball x ε, msscObj a x ≤ msscObj a y := by
  rw [isLocalSolution_iff, IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff_ball]
/-- Bridge characterizing `IsLocalSolution` via an open ball in `PiLp 1`. -/
theorem isLocalSolution_iff_piLp1 : IsLocalSolution a x ↔
    ∃ ε > 0, ∀ z ∈ Metric.ball (WithLp.toLp 1 x) ε, msscObj a x ≤ msscObj a z.ofLp := by
  have hmin : IsLocalMin (msscObj a) x ↔
      IsLocalMin (fun z : PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscObj a z.ofLp)
        (WithLp.toLp 1 x) :=
    ⟨fun h ↦ IsMinFilter.comp_of_tendsto (g := WithLp.ofLp) h
      (PiLp.continuous_ofLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))).continuousAt,
      fun h ↦ IsMinFilter.comp_of_tendsto (g := WithLp.toLp 1) h
      (PiLp.continuous_toLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))).continuousAt⟩
  rw [isLocalSolution_iff, hmin, IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff_ball]
/-- Bridge characterizing `IsLocalSolution` as `IsLocalMin` on `PiLp 2`. -/
theorem isLocalSolution_iff_piLp2 : IsLocalSolution a x ↔
    IsLocalMin (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscObj a z.ofLp)
      (WithLp.toLp 2 x) := by
  rw [isLocalSolution_iff]
  exact ⟨fun h ↦ IsMinFilter.comp_of_tendsto (g := WithLp.ofLp) h
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))).continuousAt,
    fun h ↦ IsMinFilter.comp_of_tendsto (g := WithLp.toLp 2) h
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))).continuousAt⟩
end

section
variable {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}

/-- Global optimality inequality against any centroid system `x'`. -/
lemma IsGlobalSolution.le (hx : IsGlobalSolution a x) (x' : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscObj a x ≤ msscObj a x' := hx x'
/-- Global solutions are invariant under component permutations. -/
theorem IsGlobalSolution.comp_perm (hx : IsGlobalSolution a x) (σ : Equiv.Perm (Fin k)) :
    IsGlobalSolution a (x ∘ σ) := fun x' ↦ by rw [msscObj_comp_perm]; exact hx x'
/-- Every global solution of `(2)` is a local solution. -/
theorem IsGlobalSolution.isLocalSolution (hx : IsGlobalSolution a x) : IsLocalSolution a x :=
  Filter.Eventually.of_forall fun y ↦ hx.le y
/-- Local solutions are invariant under component permutations. -/
theorem IsLocalSolution.comp_perm (hx : IsLocalSolution a x) (σ : Equiv.Perm (Fin k)) :
    IsLocalSolution a (x ∘ σ) := by
  rw [isLocalSolution_iff] at hx ⊢
  let f : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ y ∘ σ.symm
  have hf_cont : Continuous f := continuous_pi fun j ↦ continuous_apply (σ.symm j)
  have hx' : IsLocalMin (msscObj a) (f (x ∘ σ)) := by simpa [f, Function.comp_assoc] using hx
  have hcomp := IsMinFilter.comp_of_tendsto (g := f) hx' hf_cont.continuousAt
  have hfun : msscObj a ∘ f = msscObj a := funext fun y ↦ msscObj_comp_perm a y σ.symm
  rwa [hfun] at hcomp
/-- A local solution restricts to a local minimum under single-component `Function.update`. -/
theorem IsLocalSolution.isLocalMin_update (hx : IsLocalSolution a x) (j : Fin k) :
    IsLocalMin (fun z : EuclideanSpace ℝ (Fin n) ↦ msscObj a (Function.update x j z)) (x j) := by
  rw [isLocalSolution_iff] at hx
  have hcont : Continuous (Function.update x j) := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : q = j
    · subst hq; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hq] using continuous_const
  have hloc : IsLocalMin (msscObj a) (Function.update x j (x j)) := by
    simpa only [Function.update_eq_self] using hx
  exact IsMinFilter.comp_of_tendsto (g := Function.update x j) hloc hcont.continuousAt
end

end DCFormulation

section ConditionC1AndNontrivial
variable {n m k : ℕ}

/-- Condition `(C1)`: the components `x j` of a centroid system are pairwise distinct. -/
def HasDistinctComponents (x : Fin k → EuclideanSpace ℝ (Fin n)) : Prop :=
  Pairwise (fun j₁ j₂ ↦ x j₁ ≠ x j₂)
lemma hasDistinctComponents_def (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasDistinctComponents x = Pairwise (fun j₁ j₂ ↦ x j₁ ≠ x j₂) := rfl
@[simp, grind =] lemma hasDistinctComponents_iff (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasDistinctComponents x ↔ Pairwise (fun j₁ j₂ ↦ x j₁ ≠ x j₂) := Iff.rfl
/-- `HasDistinctComponents x` is equivalent to `Function.Injective x`. -/
theorem hasDistinctComponents_iff_injective (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasDistinctComponents x ↔ Function.Injective x := by
  rw [hasDistinctComponents_iff, Pairwise]
  exact ⟨fun h _ _ heq ↦ by_contra fun hne ↦ h hne heq, fun h _ _ hne heq ↦ hne (h heq)⟩
/-- Distinct indices in a `HasDistinctComponents` tuple map to distinct points. -/
lemma HasDistinctComponents.ne {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : HasDistinctComponents x) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) : x j₁ ≠ x j₂ := hx hne
/-- `HasDistinctComponents` is invariant under component permutations. -/
theorem HasDistinctComponents.comp_perm {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : HasDistinctComponents x) (σ : Equiv.Perm (Fin k)) :
    HasDistinctComponents (x ∘ σ) := fun _ _ hne ↦ hx (σ.injective.ne hne)

/-- Predicate asserting that `x` is a nontrivial local solution of `(2)`, i.e., a local solution
satisfying condition `(C1)`. -/
def IsNontrivialLocalSolution [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLocalSolution a x ∧ HasDistinctComponents x
lemma isNontrivialLocalSolution_def [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsNontrivialLocalSolution a x = (IsLocalSolution a x ∧ HasDistinctComponents x) := rfl
@[simp, grind =] lemma isNontrivialLocalSolution_iff [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsNontrivialLocalSolution a x ↔ IsLocalSolution a x ∧ HasDistinctComponents x := Iff.rfl
lemma IsNontrivialLocalSolution.isLocalSolution [NeZero k] {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hx : IsNontrivialLocalSolution a x) :
    IsLocalSolution a x := hx.1
lemma IsNontrivialLocalSolution.hasDistinctComponents [NeZero k]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) : HasDistinctComponents x := hx.2
/-- Nontrivial local solutions are invariant under component permutations. -/
theorem IsNontrivialLocalSolution.comp_perm [NeZero k] {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hx : IsNontrivialLocalSolution a x)
    (σ : Equiv.Perm (Fin k)) : IsNontrivialLocalSolution a (x ∘ σ) :=
  ⟨hx.isLocalSolution.comp_perm σ, hx.hasDistinctComponents.comp_perm σ⟩
end ConditionC1AndNontrivial

section AttractionSets
variable {n m k : ℕ} [NeZero k]
  (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))

private lemma sq_eq_inf'_sq_iff_forall_le (y : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    ‖y - x j‖ ^ 2 = Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖y - x q‖ ^ 2) ↔
      ∀ q : Fin k, ‖y - x j‖ ≤ ‖y - x q‖ := by
  refine ⟨fun heq q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    fun hle ↦ le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun q _ ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hle q))
      (Finset.inf'_le (fun r : Fin k ↦ ‖y - x r‖ ^ 2) (Finset.mem_univ j))⟩
  rw [heq]; exact Finset.inf'_le (fun r : Fin k ↦ ‖y - x r‖ ^ 2) (Finset.mem_univ q)

private lemma norm_eq_inf'_norm_iff_forall_le (y : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    ‖y - x j‖ = Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖y - x q‖) ↔
      ∀ q : Fin k, ‖y - x j‖ ≤ ‖y - x q‖ :=
  ⟨fun heq q ↦ by rw [heq]; exact Finset.inf'_le (fun r : Fin k ↦ ‖y - x r‖) (Finset.mem_univ q),
    fun hle ↦ le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun q _ ↦ hle q)
      (Finset.inf'_le (fun r : Fin k ↦ ‖y - x r‖) (Finset.mem_univ j))⟩

/-- Attraction index set $I(j) = \{i \in \mathrm{Fin}\, m \mid \mathbf{a}^i \in A[\mathbf{x}^j]\}$
of data indices for which `x j` attains the minimal squared distance to `a i`. -/
noncomputable def attractionIndexSet (j : Fin k) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖a i - x j‖ ^ 2 = Finset.univ.inf' Finset.univ_nonempty fun q ↦ ‖a i - x q‖ ^ 2
lemma attractionIndexSet_def (j : Fin k) : attractionIndexSet a x j = by
    classical
    exact Finset.univ.filter fun i ↦
      ‖a i - x j‖ ^ 2 = Finset.univ.inf' Finset.univ_nonempty fun q ↦ ‖a i - x q‖ ^ 2 := rfl
@[simp, grind =] lemma mem_attractionIndexSet_iff (j : Fin k) (i : Fin m) :
    i ∈ attractionIndexSet a x j ↔ ∀ q : Fin k, ‖a i - x j‖ ≤ ‖a i - x q‖ := by
  classical
  rw [attractionIndexSet_def, Finset.mem_filter]
  exact ⟨fun h ↦ (sq_eq_inf'_sq_iff_forall_le x (a i) j).mp h.2,
    fun h ↦ ⟨Finset.mem_univ i, (sq_eq_inf'_sq_iff_forall_le x (a i) j).mpr h⟩⟩
/-- Squared-norm infimum characterization of `Papers.arxiv_1810_02057.attractionIndexSet`. -/
theorem mem_attractionIndexSet_iff_sq_eq_inf' (j : Fin k) (i : Fin m) :
    i ∈ attractionIndexSet a x j ↔
      ‖a i - x j‖ ^ 2 = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖ ^ 2) := by
  rw [mem_attractionIndexSet_iff, sq_eq_inf'_sq_iff_forall_le]
/-- Norm infimum characterization of `Papers.arxiv_1810_02057.attractionIndexSet`. -/
theorem mem_attractionIndexSet_iff_norm_eq_inf' (j : Fin k) (i : Fin m) :
    i ∈ attractionIndexSet a x j ↔
      ‖a i - x j‖ = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖) := by
  rw [mem_attractionIndexSet_iff, norm_eq_inf'_norm_iff_forall_le]
/-- Generalized Voronoi cell characterization of `Papers.arxiv_1810_02057.attractionIndexSet`. -/
theorem mem_attractionIndexSet_iff_isInGenVoronoiCell (j : Fin k) (i : Fin m) :
    i ∈ attractionIndexSet a x j ↔ IsInGenVoronoiCell (fun u g ↦ ‖u - g‖ ^ 2) x j (a i) := by
  rw [mem_attractionIndexSet_iff, isInGenVoronoiCell_iff]
  exact ⟨fun h q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h q),
    fun h q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h q)⟩
/-- Attraction set $A[\mathbf{x}^j] = \{\mathbf{a}^i \in A \mid \|\mathbf{a}^i - \mathbf{x}^j\| =
\min_q \|\mathbf{a}^i - \mathbf{x}^q\|\}$ of component `x j`. -/
def attractionSet (j : Fin k) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | y ∈ Set.range a ∧ ‖y - x j‖ = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖y - x q‖)}
lemma attractionSet_def (j : Fin k) : attractionSet a x j = {y | y ∈ Set.range a ∧
    ‖y - x j‖ = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖y - x q‖)} := rfl
@[simp, grind =] lemma mem_attractionSet_iff (j : Fin k) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ attractionSet a x j ↔ y ∈ Set.range a ∧ ∀ q : Fin k, ‖y - x j‖ ≤ ‖y - x q‖ := by
  rw [attractionSet_def, Set.mem_ofPred_eq, norm_eq_inf'_norm_iff_forall_le]
/-- Norm infimum characterization of `Papers.arxiv_1810_02057.attractionSet`. -/
theorem mem_attractionSet_iff_norm_eq_inf' (j : Fin k) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ attractionSet a x j ↔
      y ∈ Set.range a ∧ ‖y - x j‖ = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖y - x q‖) :=
  Iff.rfl
/-- Squared-norm infimum characterization of `Papers.arxiv_1810_02057.attractionSet`. -/
theorem mem_attractionSet_iff_sq_eq_inf' (j : Fin k) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ attractionSet a x j ↔ y ∈ Set.range a ∧
      ‖y - x j‖ ^ 2 = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖y - x q‖ ^ 2) := by
  rw [mem_attractionSet_iff, sq_eq_inf'_sq_iff_forall_le]
/-- Generalized Voronoi cell characterization of `Papers.arxiv_1810_02057.attractionSet`. -/
theorem mem_attractionSet_iff_isInGenVoronoiCell (j : Fin k) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ attractionSet a x j ↔
      y ∈ Set.range a ∧ IsInGenVoronoiCell (fun u g ↦ ‖u - g‖ ^ 2) x j y := by
  rw [mem_attractionSet_iff, isInGenVoronoiCell_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h q),
      fun h q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h q)⟩

/-- Equivalence between `i ∈ attractionIndexSet a x j` and `a i ∈ attractionSet a x j`. -/
theorem mem_attractionIndexSet_iff_mem_attractionSet (j : Fin k) (i : Fin m) :
    i ∈ attractionIndexSet a x j ↔ a i ∈ attractionSet a x j := by
  rw [mem_attractionIndexSet_iff, mem_attractionSet_iff]
  exact ⟨fun h ↦ ⟨Set.mem_range_self i, h⟩, fun h ↦ h.2⟩
/-- The attraction set `attractionSet a x j` equals `a '' (attractionIndexSet a x j : Set (Fin m))`.
-/
theorem attractionSet_eq_image_attractionIndexSet (j : Fin k) :
    attractionSet a x j = a '' (attractionIndexSet a x j : Set (Fin m)) := by
  ext y; rw [mem_attractionSet_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨i, rfl⟩, hle⟩; exact ⟨i, (mem_attractionIndexSet_iff a x j i).mpr hle, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨Set.mem_range_self i, (mem_attractionIndexSet_iff a x j i).mp hi⟩
/-- Every data point in `Set.range a` belongs to at least one attraction set. -/
theorem iUnion_attractionSet_eq_range : ⋃ j : Fin k, attractionSet a x j = Set.range a := by
  ext y; simp only [Set.mem_iUnion, mem_attractionSet_iff]
  refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖y - x q‖)
  exact ⟨j, hy, (norm_eq_inf'_norm_iff_forall_le x y j).mp hj.symm⟩
/-- Every data index belongs to at least one attraction index set. -/
theorem biUnion_attractionIndexSet_eq_univ :
    Finset.univ.biUnion (attractionIndexSet a x) = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ,
    mem_attractionIndexSet_iff_mem_attractionSet, true_and, iff_true]
  exact Set.mem_iUnion.mp ((iUnion_attractionSet_eq_range a x).symm ▸ Set.mem_range_self i)

/-- Predicate asserting that `x j` is attractive with respect to `a`, i.e., `attractionSet a x j`
is nonempty. -/
def IsAttractiveComponent (j : Fin k) : Prop := (attractionSet a x j).Nonempty
lemma isAttractiveComponent_def (j : Fin k) :
    IsAttractiveComponent a x j = (attractionSet a x j).Nonempty := rfl
@[simp, grind =] lemma isAttractiveComponent_iff (j : Fin k) :
    IsAttractiveComponent a x j ↔ (attractionSet a x j).Nonempty := Iff.rfl
/-- `IsAttractiveComponent a x j` holds iff `attractionIndexSet a x j` is nonempty. -/
theorem isAttractiveComponent_iff_attractionIndexSet_nonempty (j : Fin k) :
    IsAttractiveComponent a x j ↔ (attractionIndexSet a x j).Nonempty := by
  rw [isAttractiveComponent_iff, attractionSet_eq_image_attractionIndexSet, Set.image_nonempty]
  exact Finset.coe_nonempty

end AttractionSets

section NaturalClustering
variable {n m k : ℕ} [NeZero k]
  (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))

/-- Inductive natural cluster $A^j = A[\mathbf{x}^j] \setminus \bigcup_{p < j} A^p$ associated
with a centroid system `x`. -/
noncomputable def naturalCluster (j : Fin k) : Set (EuclideanSpace ℝ (Fin n)) :=
  attractionSet a x j \ ⋃ (p : Fin k) (_ : p < j), naturalCluster p
termination_by j.val
/-- Exact inductive subtraction formula for `Papers.arxiv_1810_02057.naturalCluster`. -/
theorem naturalCluster_def (j : Fin k) : naturalCluster a x j =
    attractionSet a x j \ ⋃ (p : Fin k) (_ : p < j), naturalCluster a x p := by
  rw [naturalCluster]
/-- Every natural cluster is contained in its attraction set. -/
theorem naturalCluster_subset_attractionSet (j : Fin k) :
    naturalCluster a x j ⊆ attractionSet a x j := by rw [naturalCluster_def]; exact Set.sdiff_subset

private lemma mem_naturalCluster_of_minimal {j : Fin k} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ attractionSet a x j) (hprev : ∀ p < j, y ∉ attractionSet a x p) :
    y ∈ naturalCluster a x j := by
  rw [naturalCluster_def, Set.mem_sdiff, Set.mem_iUnion]
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
  exact ⟨hy, fun p hp hnat ↦ hprev p hp (naturalCluster_subset_attractionSet a x p hnat)⟩
/-- Membership characterization for `Papers.arxiv_1810_02057.naturalCluster`. -/
@[simp, grind =] theorem mem_naturalCluster_iff (j : Fin k) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ naturalCluster a x j ↔ y ∈ attractionSet a x j ∧ ∀ p < j, y ∉ attractionSet a x p := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, hprev⟩ ↦ mem_naturalCluster_of_minimal a x hy hprev⟩
  rw [naturalCluster_def, Set.mem_sdiff, Set.mem_iUnion] at hy
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hy
  refine ⟨hy.1, fun p hp hpattr ↦ ?_⟩
  classical
  let P : ℕ → Prop := fun m ↦ ∃ h : m < k, y ∈ attractionSet a x ⟨m, h⟩
  have hP : ∃ m, P m := ⟨p.val, p.isLt, hpattr⟩
  let q₀ := Nat.find hP; have hq₀ := Nat.find_spec hP; let q : Fin k := ⟨q₀, hq₀.1⟩
  have hq_min : ∀ r < q, y ∉ attractionSet a x r := fun r hr hrattr ↦
    Nat.find_min hP hr ⟨r.isLt, hrattr⟩
  exact hy.2 q (lt_of_le_of_lt (Nat.find_min' hP ⟨p.isLt, hpattr⟩) hp)
    (mem_naturalCluster_of_minimal a x hq₀.2 hq_min)
/-- Natural clusters are contained in `Set.range a`. -/
theorem naturalCluster_subset_range (j : Fin k) : naturalCluster a x j ⊆ Set.range a := fun _ hy ↦
  ((mem_attractionSet_iff a x j _).mp (naturalCluster_subset_attractionSet a x j hy)).1

/-- Distinct natural cluster indices yield pairwise disjoint sets. -/
theorem naturalCluster_pairwiseDisjoint :
    Pairwise (fun j₁ j₂ ↦ Disjoint (naturalCluster a x j₁) (naturalCluster a x j₂)) := by
  intro j₁ j₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
  rw [mem_naturalCluster_iff] at hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hy₂.2 j₁ hlt hy₁.1
  · exact hy₁.2 j₂ hgt hy₂.1
/-- The union of all natural clusters equals `Set.range a`. -/
theorem iUnion_naturalCluster_eq_range : ⋃ j : Fin k, naturalCluster a x j = Set.range a := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ naturalCluster_subset_range a x j) ?_
  intro y hy
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ((iUnion_attractionSet_eq_range a x).symm ▸ hy)
  classical
  let P : ℕ → Prop := fun m ↦ ∃ h : m < k, y ∈ attractionSet a x ⟨m, h⟩
  have hP : ∃ m, P m := ⟨j₀.val, j₀.isLt, hj₀⟩
  let q₀ := Nat.find hP; have hq₀ := Nat.find_spec hP
  exact Set.mem_iUnion.mpr ⟨⟨q₀, hq₀.1⟩, (mem_naturalCluster_iff a x ⟨q₀, hq₀.1⟩ y).mpr
    ⟨hq₀.2, fun r hr hrattr ↦ Nat.find_min hP hr ⟨r.isLt, hrattr⟩⟩⟩

/-- Index set $I(A^j) = \{i \in \mathrm{Fin}\, m \mid \mathbf{a}^i \in A^j\}$ of the `j`-th
natural cluster. -/
noncomputable def naturalClusterIdx (j : Fin k) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ a i ∈ naturalCluster a x j
lemma naturalClusterIdx_def (j : Fin k) : naturalClusterIdx a x j = by
    classical exact Finset.univ.filter fun i ↦ a i ∈ naturalCluster a x j := rfl
@[simp, grind =] lemma mem_naturalClusterIdx_iff (j : Fin k) (i : Fin m) :
    i ∈ naturalClusterIdx a x j ↔ a i ∈ naturalCluster a x j := by
  classical simp [naturalClusterIdx_def]
/-- Bridge identifying `naturalClusterIdx` with the cluster fibers of
`ProbabilityTheory.genVoronoiAssign`. -/
theorem naturalClusterIdx_eq_clusterFiber_genVoronoiAssign :
    naturalClusterIdx a x =
      clusterFiber (genVoronoiAssign (fun u g ↦ ‖u - g‖ ^ 2) x ∘ a) := by
  ext j i
  rw [mem_naturalClusterIdx_iff, mem_naturalCluster_iff, mem_clusterFiber_iff,
    Function.comp_apply, genVoronoiAssign_eq_iff, isInGenVoronoiCell_iff]
  constructor
  · rintro ⟨hi, hprev⟩
    refine ⟨fun q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (((mem_attractionSet_iff a x j (a i)).mp hi).2 q), fun p hp ↦ ?_⟩
    have hle : ‖a i - x j‖ ≤ ‖a i - x p‖ := ((mem_attractionSet_iff a x j (a i)).mp hi).2 p
    have hne : ‖a i - x j‖ ≠ ‖a i - x p‖ := fun heq ↦ hprev p hp <|
      (mem_attractionSet_iff a x p (a i)).mpr ⟨Set.mem_range_self i, fun q ↦ by
        rw [← heq]; exact ((mem_attractionSet_iff _ _ _ _).mp hi).2 q⟩
    have hlt : ‖a i - x j‖ < ‖a i - x p‖ := lt_of_le_of_ne hle hne
    exact sq_lt_sq' (by linarith [norm_nonneg (a i - x j), hlt]) hlt
  · rintro ⟨hcell, hlt⟩
    refine ⟨(mem_attractionSet_iff_isInGenVoronoiCell a x j (a i)).mpr
      ⟨Set.mem_range_self i, hcell⟩, fun p hp hpattr ↦ ?_⟩
    exact (hlt p hp).not_ge <| (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (((mem_attractionSet_iff a x p (a i)).mp hpattr).2 j)
/-- The natural cluster index sets form a `ProbabilityTheory.IsClusterPartition` of `Finset.univ`.
-/
theorem naturalClusterIdx_isClusterPartition :
    IsClusterPartition (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin k))
      (naturalClusterIdx a x) := by
  rw [naturalClusterIdx_eq_clusterFiber_genVoronoiAssign]; exact isClusterPartition_clusterFiber _

/-- Incidence matrix induced by the natural clustering associated with `x`. -/
noncomputable def naturalIncidence : Fin m → Fin k → ℝ :=
  fun i j ↦ if i ∈ naturalClusterIdx a x j then 1 else 0
lemma naturalIncidence_def :
    naturalIncidence a x = fun i j ↦ if i ∈ naturalClusterIdx a x j then 1 else 0 := rfl
@[simp, grind =] lemma naturalIncidence_apply (i : Fin m) (j : Fin k) :
    naturalIncidence a x i j = if i ∈ naturalClusterIdx a x j then 1 else 0 := rfl
/-- Characterization of `naturalIncidence a x i j = 1`. -/
theorem naturalIncidence_eq_one_iff (i : Fin m) (j : Fin k) :
    naturalIncidence a x i j = 1 ↔ a i ∈ naturalCluster a x j := by
  rw [naturalIncidence_apply]; split_ifs with h
  · exact iff_of_true rfl ((mem_naturalClusterIdx_iff a x j i).mp h)
  · exact iff_of_false zero_ne_one fun ha ↦ h ((mem_naturalClusterIdx_iff a x j i).mpr ha)
/-- Characterization of `naturalIncidence a x i j = 0`. -/
theorem naturalIncidence_eq_zero_iff (i : Fin m) (j : Fin k) :
    naturalIncidence a x i j = 0 ↔ a i ∉ naturalCluster a x j := by
  rw [naturalIncidence_apply]; split_ifs with h
  · exact iff_of_false one_ne_zero fun hnot ↦ hnot ((mem_naturalClusterIdx_iff a x j i).mp h)
  · exact iff_of_true rfl fun ha ↦ h ((mem_naturalClusterIdx_iff a x j i).mpr ha)
/-- Bridge expressing `naturalIncidence` via `ProbabilityTheory.genVoronoiAssign`. -/
theorem naturalIncidence_eq_ite_genVoronoiAssign (i : Fin m) (j : Fin k) :
    naturalIncidence a x i j =
      if genVoronoiAssign (fun u g ↦ ‖u - g‖ ^ 2) x (a i) = j then 1 else 0 := by
  rw [naturalIncidence_apply, naturalClusterIdx_eq_clusterFiber_genVoronoiAssign]
  simp only [mem_clusterFiber_iff, Function.comp_apply]
/-- `naturalIncidence a x` is a valid incidence matrix. -/
theorem isIncidenceMatrix_naturalIncidence : IsIncidenceMatrix (naturalIncidence a x) := by
  have hpart := naturalClusterIdx_isClusterPartition a x
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [naturalIncidence_apply]; split_ifs <;> simp
  · obtain ⟨j, ⟨_, hj⟩, huniq⟩ := hpart.existsUnique_mem_of_mem (Finset.mem_univ i)
    rw [Finset.sum_eq_single j]
    · simp [naturalIncidence_apply, hj]
    · intro q _ hq
      have hq' : i ∉ naturalClusterIdx a x q := fun hmem ↦ hq (huniq q ⟨Finset.mem_univ q, hmem⟩)
      simp [naturalIncidence_apply, hq']
    · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
/-- Exact agreement `msscPsi a x (naturalIncidence a x) = msscObj a x`. -/
theorem msscPsi_naturalIncidence_eq_msscObj :
    msscPsi a x (naturalIncidence a x) = msscObj a x := by
  rw [msscPsi_apply, msscObj_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨j, ⟨_, hj⟩, huniq⟩ :=
    (naturalClusterIdx_isClusterPartition a x).existsUnique_mem_of_mem (Finset.mem_univ i)
  rw [Finset.sum_eq_single j]
  · simp only [naturalIncidence_apply, hj, ↓reduceIte, one_mul]
    have hattr : i ∈ attractionIndexSet a x j :=
      (mem_attractionIndexSet_iff_mem_attractionSet a x j i).mpr
        (naturalCluster_subset_attractionSet a x j ((mem_naturalClusterIdx_iff a x j i).mp hj))
    exact (mem_attractionIndexSet_iff_sq_eq_inf' a x j i).mp hattr
  · intro q _ hq
    have hq' : i ∉ naturalClusterIdx a x q := fun hmem ↦ hq (huniq q ⟨Finset.mem_univ q, hmem⟩)
    simp [naturalIncidence_apply, hq']
  · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
/-- Bridge identifying `msscPsi a y (naturalIncidence a x)` with scaled `partitionWCSS` over
`naturalClusterIdx a x`. -/
theorem msscPsi_naturalIncidence_eq_partitionWCSS (y : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscPsi a y (naturalIncidence a x) =
      (1 / (m : ℝ)) * partitionWCSS Finset.univ (naturalClusterIdx a x) a y := by
  have hfun : naturalIncidence a x =
      fun i j ↦ if (genVoronoiAssign (fun u g ↦ ‖u - g‖ ^ 2) x ∘ a) i = j then 1 else 0 := by
    ext i j; exact naturalIncidence_eq_ite_genVoronoiAssign a x i j
  rw [hfun, msscPsi_ite_eq_partitionWCSS, ← naturalClusterIdx_eq_clusterFiber_genVoronoiAssign]

end NaturalClustering

section BarycenterAndRadius
variable {n m : ℕ}

section
variable (a : Fin m → EuclideanSpace ℝ (Fin n))
/-- Barycenter $\mathbf{a}^0 = \frac{1}{m} \sum_{i=1}^m \mathbf{a}^i$ of the data set `a`,
defined as `Finset.univ.centroid ℝ a`. -/
noncomputable def dataBarycenter : EuclideanSpace ℝ (Fin n) := Finset.univ.centroid ℝ a
lemma dataBarycenter_def : dataBarycenter a = Finset.univ.centroid ℝ a := rfl
/-- Set $\mathcal{B} = \{\mathbf{b}_\Omega \mid \emptyset \neq \Omega \subseteq \mathrm{Fin}\, m\}$
of barycenters of all nonempty finite index subsets. -/
def subsetBarycenterSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ Ω : Finset (Fin m), Ω.Nonempty ∧ y = Ω.centroid ℝ a}
lemma subsetBarycenterSet_def :
    subsetBarycenterSet a = {y | ∃ Ω : Finset (Fin m), Ω.Nonempty ∧ y = Ω.centroid ℝ a} := rfl
@[simp, grind =] lemma mem_subsetBarycenterSet_iff (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ subsetBarycenterSet a ↔ ∃ Ω : Finset (Fin m), Ω.Nonempty ∧ y = Ω.centroid ℝ a := Iff.rfl
/-- Finiteness of `subsetBarycenterSet a`. -/
theorem subsetBarycenterSet_finite : (subsetBarycenterSet a).Finite :=
  (Set.finite_range fun Ω : Finset (Fin m) ↦ Ω.centroid ℝ a).subset
    fun _ ⟨Ω, _, hy⟩ ↦ ⟨Ω, hy.symm⟩
/-- Every subset barycenter lies in `convexHull ℝ (Set.range a)`. -/
theorem subsetBarycenterSet_subset_convexHull :
    subsetBarycenterSet a ⊆ convexHull ℝ (Set.range a) := by
  rintro _ ⟨Ω, hΩ, rfl⟩; rw [Finset.centroid_def]
  exact affineCombination_mem_convexHull (fun _ _ ↦ by simp [Finset.centroidWeights_apply])
    (Ω.sum_centroidWeights_eq_one_of_nonempty ℝ hΩ)
end

section NonemptyData
variable [NeZero m] (a : Fin m → EuclideanSpace ℝ (Fin n))

/-- Explicit sum representation `dataBarycenter a = (m : ℝ)⁻¹ • ∑ i, a i` when `m ≠ 0`. -/
theorem dataBarycenter_eq_smul_sum : dataBarycenter a = (m : ℝ)⁻¹ • ∑ i : Fin m, a i := by
  rw [dataBarycenter_def, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum]
/-- Zero-sum deviation identity around `dataBarycenter a`. -/
theorem sum_sub_dataBarycenter : ∑ i : Fin m, (a i - dataBarycenter a) = 0 :=
  Finset.sum_sub_centroid ℝ Finset.univ_nonempty a
/-- Radius $\rho = \max_{i \in I} \|\mathbf{a}^i - \mathbf{a}^0\|$ of the data set `a` around
its barycenter, guarded by `[NeZero m]`. -/
noncomputable def dataRadius : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i - dataBarycenter a‖)
lemma dataRadius_def :
    dataRadius a = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i - dataBarycenter a‖) := rfl
/-- Nonnegativity of `Papers.arxiv_1810_02057.dataRadius`. -/
theorem dataRadius_nonneg : 0 ≤ dataRadius a := le_trans (norm_nonneg _)
  (Finset.le_sup' (fun i : Fin m ↦ ‖a i - dataBarycenter a‖) (Finset.mem_univ 0))
/-- Every data point lies within distance `dataRadius a` of `dataBarycenter a`. -/
theorem norm_sub_dataBarycenter_le_dataRadius (i : Fin m) :
    ‖a i - dataBarycenter a‖ ≤ dataRadius a :=
  Finset.le_sup' (fun q : Fin m ↦ ‖a q - dataBarycenter a‖) (Finset.mem_univ i)
/-- Every data point lies in `Metric.closedBall (dataBarycenter a) (dataRadius a)`. -/
theorem range_subset_closedBall_dataRadius :
    Set.range a ⊆ Metric.closedBall (dataBarycenter a) (dataRadius a) := by
  rintro _ ⟨i, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_dataBarycenter_le_dataRadius a i
/-- `dataBarycenter a` belongs to `subsetBarycenterSet a` when `m ≠ 0`. -/
theorem dataBarycenter_mem_subsetBarycenterSet : dataBarycenter a ∈ subsetBarycenterSet a :=
  ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
/-- `convexHull ℝ (Set.range a) ⊆ Metric.closedBall (dataBarycenter a) (dataRadius a)`. -/
theorem convexHull_range_subset_closedBall_dataRadius :
    convexHull ℝ (Set.range a) ⊆ Metric.closedBall (dataBarycenter a) (dataRadius a) :=
  convexHull_min (range_subset_closedBall_dataRadius a) (convex_closedBall _ _)
/-- Every subset barycenter lies in `Metric.closedBall (dataBarycenter a) (dataRadius a)`. -/
theorem subsetBarycenterSet_subset_closedBall_dataRadius :
    subsetBarycenterSet a ⊆ Metric.closedBall (dataBarycenter a) (dataRadius a) :=
  (subsetBarycenterSet_subset_convexHull a).trans (convexHull_range_subset_closedBall_dataRadius a)
end NonemptyData
end BarycenterAndRadius

section KMeansAlgorithm
variable {n m k : ℕ} [NeZero k]

section
variable (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))
/-- One $k$-means centroid update step (`Steps 2–4`): updates each nonempty natural cluster's
centroid to `(naturalClusterIdx a x j).centroid ℝ a` and leaves empty clusters unchanged. -/
noncomputable def kmeansStep (j : Fin k) : EuclideanSpace ℝ (Fin n) :=
  if (naturalClusterIdx a x j).Nonempty then (naturalClusterIdx a x j).centroid ℝ a else x j
lemma kmeansStep_def : kmeansStep a x = fun j ↦
    if (naturalClusterIdx a x j).Nonempty then (naturalClusterIdx a x j).centroid ℝ a else x j :=
  rfl
@[simp, grind =] lemma kmeansStep_apply (j : Fin k) : kmeansStep a x j =
    if (naturalClusterIdx a x j).Nonempty then (naturalClusterIdx a x j).centroid ℝ a else x j :=
  rfl
/-- Evaluation of `kmeansStep` on a nonempty natural cluster index set. -/
lemma kmeansStep_apply_of_nonempty {j : Fin k} (hj : (naturalClusterIdx a x j).Nonempty) :
    kmeansStep a x j = (naturalClusterIdx a x j).centroid ℝ a := by simp [kmeansStep_apply, hj]
/-- Evaluation of `kmeansStep` on an empty natural cluster index set. -/
lemma kmeansStep_apply_of_not_nonempty {j : Fin k} (hj : ¬(naturalClusterIdx a x j).Nonempty) :
    kmeansStep a x j = x j := by simp [kmeansStep_apply, hj]
end
/-- Tolerance stopping criterion (`Step 5`) for the $k$-means algorithm: every nonempty natural
cluster moves by at most `tol`. -/
def kmeansStopWith (tol : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j, (naturalClusterIdx a x j).Nonempty → ‖kmeansStep a x j - x j‖ ≤ tol
lemma kmeansStopWith_def (tol : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : kmeansStopWith tol a x =
    (∀ j, (naturalClusterIdx a x j).Nonempty → ‖kmeansStep a x j - x j‖ ≤ tol) := rfl
@[simp, grind =] lemma kmeansStopWith_iff (tol : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : kmeansStopWith tol a x ↔
    ∀ j, (naturalClusterIdx a x j).Nonempty → ‖kmeansStep a x j - x j‖ ≤ tol := Iff.rfl
section
variable (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n))
/-- At tolerance `0`, the $k$-means stopping criterion holds iff `x` is a fixed point of
`kmeansStep a`. -/
theorem kmeansStopWith_zero_iff : kmeansStopWith 0 a x ↔ kmeansStep a x = x := by
  constructor
  · intro h; funext j
    by_cases hj : (naturalClusterIdx a x j).Nonempty
    · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h j hj) (norm_nonneg _)))
    · exact kmeansStep_apply_of_not_nonempty a x hj
  · intro h j _; rw [h, sub_self, norm_zero]
/-- Monotone objective descent under one $k$-means update step:
`msscObj a (kmeansStep a x) ≤ msscObj a x`. -/
theorem msscObj_kmeansStep_le : msscObj a (kmeansStep a x) ≤ msscObj a x := by
  calc msscObj a (kmeansStep a x)
      ≤ msscPsi a (kmeansStep a x) (naturalIncidence a x) :=
        msscObj_le_msscPsi a (kmeansStep a x) (isIncidenceMatrix_naturalIncidence a x)
    _ = (1 / (m : ℝ)) * partitionWCSS Finset.univ (naturalClusterIdx a x) a (kmeansStep a x) :=
        msscPsi_naturalIncidence_eq_partitionWCSS a x (kmeansStep a x)
    _ ≤ (1 / (m : ℝ)) * partitionWCSS Finset.univ (naturalClusterIdx a x) a x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [partitionWCSS_apply]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : (naturalClusterIdx a x j).Nonempty
        · rw [kmeansStep_apply_of_nonempty a x hj]
          exact clusterWCSS_centroid_le (naturalClusterIdx a x j) a (x j)
        · rw [kmeansStep_apply_of_not_nonempty a x hj]
    _ = msscPsi a x (naturalIncidence a x) :=
        (msscPsi_naturalIncidence_eq_partitionWCSS a x x).symm
    _ = msscObj a x := msscPsi_naturalIncidence_eq_msscObj a x
/-- Iterating `kmeansStep a` produces a monotonically nonincreasing sequence of MSSC objective
values. -/
theorem antitone_msscObj_iterate_kmeansStep :
    Antitone fun t : ℕ ↦ msscObj a ((kmeansStep a)^[t] x) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [Function.iterate_succ_apply']; exact msscObj_kmeansStep_le a ((kmeansStep a)^[t] x)
end
end KMeansAlgorithm
end Papers.arxiv_1810_02057
