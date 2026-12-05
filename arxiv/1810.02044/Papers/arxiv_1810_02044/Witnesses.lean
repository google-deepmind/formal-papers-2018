module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Hung Cuong, Yongdo Lim, Nguyen Dong
   Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming",
   arXiv:1810.02044, https://arxiv.org/abs/1810.02044. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02044.Convergence
public import Papers.arxiv_1810_02044.Stability

import Papers.arxiv_1810_02044.KKTComponents

/-!
# Domain-Authentic Witnesses and Hypothesis-Sharpness Counterexamples

Concrete non-degenerate indefinite quadratic programming witnesses validating joint satisfiability
of all main hypotheses and sharpness of key assumptions for Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`):

1. **Non-degenerate indefinite IQP on `[0, 1]^2`**:
   - Symmetric indefinite matrix `witnessQ = diag(1, -1)` (neither positive semidefinite nor
     negative semidefinite, operator norm `≤ 1`, `-λ_min(Q) < 2`), box constraints `[0, 1]^2`,
     and step parameter `ρ = 2 > ‖Q‖`.
   - Global and locally unique solution `witnessSol = (0, 1)` where strict complementarity fails
     at the active first coordinate (`λ₀ = 0`).
   - Non-minimal KKT saddle point `0 ∈ iqpKKTSet` with objective `0 ≠ -1 / 2` that fails local
     optimality (`zero_not_isLocalSolution_witness`).
   - Instantiations of `algBSeq_convergesRLinearlyTo_kkt`, `algBSeq_limsup_rpow_lt_one_kkt`,
     `isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution`,
     `isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution`,
     `luoTseng_kkt_errorBound`, `exists_iqpKKTSet_connected_components`, and
     `ncard_iqpObj_image_iqpKKTSet_le`.
   - Sharpness of the Algorithm B spectral threshold `-λ_min(Q) < ρ`: `algBQ1 witnessQ 1` fails to
     be positive definite (`not_posDef_algBQ1_witnessQ_at_one`).
2. **Unbounded-below sharpness witness (`m = 0, n = 2`)**:
   - Unconstrained concave quadratic `Q = -I_2`, `q = 0`, `ρ = 2 > -λ_min(Q) = 1`, `x₀ = (1, 0)`.
   - The global solution set is empty, `algBSeq` grows exponentially as `2^k • x₀`, objective
     values diverge to `⊥` in `EReal`, and R-linear convergence fails
     (`not_convergesRLinearlyTo_algBSeq_unbounded`), demonstrating sharpness of the nonempty
     solution-set hypothesis.

## Main declarations

- `witnessQ`, `witnessA`, `witnessB`, `witnessSol`: canonical 2D box-constrained indefinite IQP.
- `witnessSol_isGlobalSolution`, `witnessSol_isLocallyUniqueSolution`,
  `witnessSol_strict_complementarity_fails`, `zero_mem_iqpKKTSet_witness`,
  `zero_not_isLocalSolution_witness`, `not_posDef_algBQ1_witnessQ_at_one`.
- `witness_algBSeq_convergesRLinearlyTo_kkt`, `witness_algBSeq_asymptoticallyStable`,
  `witness_errorBound_and_components`.
- `unboundedQ`, `unboundedA`, `unboundedB`, `unboundedX0`, `iqpGlobalSolSet_unbounded_eq_empty`,
  `algBSeq_unbounded_eq`, `algBSeq_unbounded_obj_tendsto_bot`,
  `not_convergesRLinearlyTo_algBSeq_unbounded`.

## Source correspondence

- Joint non-vacuity and sharpness examples supporting Sections 2–4 of `arXiv:1810.02044`
  (global/locally unique solutions, non-optimal KKT points, spectral threshold `ρ > -λ₁(Q)`, and
  unbounded-below failure of R-linear convergence when `\mathcal{S} = ∅`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_1810_02044

/-! ### 1. Non-Degenerate 2D Box-Constrained Indefinite IQP Witness -/

section BoxIndefiniteWitness

/-- Indefinite diagonal Hessian `diag(1, -1)` on `ℝ²`. -/
def witnessQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

lemma witnessQ_def :
    witnessQ = Matrix.of (fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0) :=
  rfl

/-- Constraint matrix for the box `[0, 1]^2 = {x ∈ ℝ² | witnessA x ≥ witnessB}`. -/
def witnessA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

lemma witnessA_def :
    witnessA = Matrix.of (fun i : Fin 4 ↦ fun j : Fin 2 ↦ match i, j with
      | 0, 0 => 1
      | 1, 0 => -1
      | 2, 1 => 1
      | 3, 1 => -1
      | _, _ => 0) :=
  rfl

/-- Right-hand side vector `(0, -1, 0, -1)` defining the unit square `[0, 1]^2`. -/
def witnessB : Fin 4 → ℝ := fun i ↦ match i with
  | 0 => 0
  | 1 => -1
  | 2 => 0
  | 3 => -1

lemma witnessB_def :
    witnessB = (fun i : Fin 4 ↦ match i with | 0 => 0 | 1 => -1 | 2 => 0 | 3 => -1) :=
  rfl

/-- Unique global minimizer `(0, 1)` of `tfrac{1}{2}(x₀² - x₁²)` on `[0, 1]^2`. -/
def witnessSol : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)

lemma witnessSol_def :
    witnessSol = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) :=
  rfl

lemma mem_iqpConstraintSet_witness_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ iqpConstraintSet witnessA witnessB ↔
      (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
  rw [mem_iqpConstraintSet_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [witnessA_def, witnessB_def, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨⟨h0, by linarith⟩, ⟨h2, by linarith⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i
    fin_cases i <;>
      simp [witnessA_def, witnessB_def, mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

lemma iqpObj_witness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    iqpObj witnessQ 0 x = (1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) := by
  rw [iqpObj_apply, zero_dotProduct, zero_add]
  simp only [witnessQ_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  change (1 / 2 : ℝ) * (x 0 *
      ((if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then 1 else -1) else 0) * x 0 +
        (if (0 : Fin 2) = 1 then (if (0 : Fin 2) = 0 then 1 else -1) else 0) * x 1) +
    x 1 * ((if (1 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then 1 else -1) else 0) * x 0 +
      (if (1 : Fin 2) = 1 then (if (1 : Fin 2) = 0 then 1 else -1) else 0) * x 1)) = _
  norm_num
  ring

/-- `witnessQ` is symmetric. -/
theorem witnessQ_isSymm : witnessQ.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessQ_def]

/-- `witnessQ` is not positive semidefinite (indefinite along `(0, 1)`). -/
theorem witnessQ_not_posSemidef : ¬ witnessQ.PosSemidef := fun h ↦ by
  have h1 := h.diag_nonneg (i := 1)
  simp [witnessQ_def] at h1
  norm_num at h1

/-- `-witnessQ` is not positive semidefinite (indefinite along `(1, 0)`). -/
theorem neg_witnessQ_not_posSemidef : ¬ (-witnessQ).PosSemidef := fun h ↦ by
  have h0 := h.diag_nonneg (i := 0)
  simp [witnessQ_def] at h0
  norm_num at h0

/-- Operator norm bound `‖witnessQ‖ ≤ 1`. -/
theorem opNorm_witnessQ_le_one : ‖toEuclideanCLM (𝕜 := ℝ) witnessQ‖ ≤ 1 := by
  refine (toEuclideanCLM (𝕜 := ℝ) witnessQ).opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h0 : (toEuclideanCLM (𝕜 := ℝ) witnessQ x) 0 = x 0 := by
    simp [witnessQ_def, mulVec, dotProduct]
  have h1 : (toEuclideanCLM (𝕜 := ℝ) witnessQ x) 1 = -x 1 := by
    simp [witnessQ_def, mulVec, dotProduct]
  rw [h0, h1, neg_sq]

/-- Strict spectral threshold `‖witnessQ‖ < 2` for asymptotic stability under Algorithm B. -/
theorem opNorm_witnessQ_lt_two : ‖toEuclideanCLM (𝕜 := ℝ) witnessQ‖ < 2 :=
  opNorm_witnessQ_le_one.trans_lt one_lt_two

private lemma neg_minEigenvalue_le_opNorm {k : ℕ} [NeZero k] {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) :
    -(isHermitian_of_isSymm hM).minEigenvalue ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by
  have hspec := (isHermitian_of_isSymm hM).isLeast_spectrum_real_minEigenvalue.1
  rw [(isHermitian_of_isSymm hM).spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  set u := (isHermitian_of_isSymm hM).eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 :=
    (isHermitian_of_isSymm hM).eigenvectorBasis.orthonormal.1 i
  have heig : M.toEuclideanLin u = ((isHermitian_of_isSymm hM).eigenvalues i : ℝ) • u := by
    ext j
    exact congrFun ((isHermitian_of_isSymm hM).mulVec_eigenvectorBasis i) j
  have hle : |(isHermitian_of_isSymm hM).minEigenvalue| ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by
    calc |(isHermitian_of_isSymm hM).minEigenvalue|
        = |(isHermitian_of_isSymm hM).eigenvalues i| * ‖u‖ := by
          rw [hi, hu_norm, mul_one]
      _ = ‖((isHermitian_of_isSymm hM).eigenvalues i : ℝ) • u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = ‖M.toEuclideanLin u‖ := by rw [← heig]
      _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖ := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm u
      _ = ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by rw [hu_norm, mul_one]
  exact neg_le.mp (abs_le.mp hle).1

/-- Spectral threshold `-(minEigenvalue witnessQ) < 2` for Algorithm B with `ρ = 2`. -/
theorem neg_minEigenvalue_witnessQ_lt_two :
    -(isHermitian_of_isSymm witnessQ_isSymm).minEigenvalue < 2 :=
  (neg_minEigenvalue_le_opNorm witnessQ_isSymm).trans_lt opNorm_witnessQ_lt_two

/-- Sharpness of the Algorithm B spectral bound `-λ_min(Q) < ρ`: at `ρ = 1 = -λ_min(witnessQ)`,
the decomposed Hessian `algBQ1 witnessQ 1 = diag(2, 0)` is not positive definite. -/
theorem not_posDef_algBQ1_witnessQ_at_one : ¬ (algBQ1 witnessQ 1).PosDef := fun h ↦ by
  have h1 := h.diag_pos (i := 1)
  simp [algBQ1_def, witnessQ_def] at h1

/-- `witnessSol = (0, 1)` is feasible in `[0, 1]^2`. -/
theorem witnessSol_mem_iqpConstraintSet :
    witnessSol ∈ iqpConstraintSet witnessA witnessB := by
  rw [mem_iqpConstraintSet_witness_iff]
  simp [witnessSol_def]

/-- `witnessSol = (0, 1)` is a global minimizer of the indefinite box IQP. -/
theorem witnessSol_isGlobalSolution :
    IsGlobalSolution witnessQ 0 witnessA witnessB witnessSol := by
  refine ⟨witnessSol_mem_iqpConstraintSet, fun y hy ↦ ?_⟩
  change iqpObj witnessQ 0 witnessSol ≤ iqpObj witnessQ 0 y
  rw [iqpObj_witness_apply, iqpObj_witness_apply]
  have hy_box := mem_iqpConstraintSet_witness_iff.mp hy
  have hsol0 : witnessSol 0 = 0 := by simp [witnessSol_def]
  have hsol1 : witnessSol 1 = 1 := by simp [witnessSol_def]
  rw [hsol0, hsol1]
  nlinarith [sq_nonneg (y 0), hy_box.2.1, hy_box.2.2]

/-- `witnessSol = (0, 1)` is a locally unique solution of the indefinite box IQP. -/
theorem witnessSol_isLocallyUniqueSolution :
    IsLocallyUniqueSolution witnessQ 0 witnessA witnessB witnessSol := by
  rw [isLocallyUniqueSolution_iff_ball]
  refine ⟨witnessSol_mem_iqpConstraintSet, 1, one_pos, fun y hy hne ↦ ?_⟩
  rw [iqpObj_witness_apply, iqpObj_witness_apply]
  have hy_box := mem_iqpConstraintSet_witness_iff.mp hy.1
  have hsol0 : witnessSol 0 = 0 := by simp [witnessSol_def]
  have hsol1 : witnessSol 1 = 1 := by simp [witnessSol_def]
  rw [hsol0, hsol1]
  have hdiff_ne : y 0 ≠ 0 ∨ y 1 ≠ 1 := by
    by_contra hnot
    push Not at hnot
    apply hne
    ext i
    fin_cases i
    · simpa [witnessSol_def] using hnot.1
    · simpa [witnessSol_def] using hnot.2
  have hsq : 0 < y 0 ^ 2 + (1 - y 1 ^ 2) := by
    rcases hdiff_ne with h0 | h1
    · have hpos : 0 < y 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [hy_box.2.1, hy_box.2.2]
    · have hlt : y 1 < 1 := lt_of_le_of_ne hy_box.2.2 h1
      nlinarith [sq_nonneg (y 0), hy_box.2.1]
  linarith

/-- Strict complementarity fails at the active coordinate `0` of `witnessSol = (0, 1)`: every KKT
multiplier satisfies `lam 0 = 0`. -/
theorem witnessSol_strict_complementarity_fails (lam : Fin 4 → ℝ)
    (hlam : IsIQPKKTPoint witnessQ 0 witnessA witnessB witnessSol lam) :
    lam 0 = 0 := by
  obtain ⟨_, _, hcomp, hstat⟩ := isIQPKKTPoint_iff.mp hlam
  have h1 : lam 1 = 0 := by
    have hc1 := hcomp 1
    have hval : (witnessA *ᵥ witnessSol.ofLp) 1 - witnessB 1 = 1 := by
      simp [witnessA_def, witnessB_def, witnessSol_def, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval, mul_one] at hc1
    exact hc1
  have hs0 := congrFun hstat 0
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, witnessQ_def, witnessA_def, witnessSol_def,
    mulVec, dotProduct, transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    Fin.isValue] at hs0
  norm_num at hs0
  linarith

/-- The origin `0` belongs to the KKT set `iqpKKTSet witnessQ 0 witnessA witnessB` with
objective value `0 ≠ -1 / 2`. -/
theorem zero_mem_iqpKKTSet_witness :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ iqpKKTSet witnessQ 0 witnessA witnessB ∧
      iqpObj witnessQ 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  refine ⟨⟨?_, fun y _ ↦ ?_⟩, ?_⟩
  · rw [mem_iqpConstraintSet_witness_iff]
    norm_num
  · have hgrad0 : iqpGrad witnessQ 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      simp [iqpGrad_apply, mulVec_zero]
    rw [hgrad0, inner_zero_left]
  · rw [iqpObj_witness_apply]
    norm_num

/-- The KKT saddle point `0` is not a local solution of the indefinite box IQP. -/
theorem zero_not_isLocalSolution_witness :
    ¬ IsLocalSolution witnessQ 0 witnessA witnessB (0 : EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨_, hloc⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by positivity)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else t)
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le,
      EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin 2, ‖x i‖ ^ 2 = t ^ 2 := by
      simp [Fin.sum_univ_two, x, Real.norm_eq_abs]
    rw [hsq]
    have ht_lt : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    exact sq_lt_sq' (by linarith) ht_lt
  have hx_mem : x ∈ iqpConstraintSet witnessA witnessB := by
    rw [mem_iqpConstraintSet_witness_iff]
    simp only [x, Fin.isValue]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨ht_pos.le, ht_le_one⟩⟩
  have hle := hr x hx_ball hx_mem
  rw [iqpObj_witness_apply, iqpObj_witness_apply] at hle
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = t := by simp [x]
  rw [h00, h01, hx0, hx1] at hle
  nlinarith [sq_pos_of_pos ht_pos]

/-- Instantiation of `algBSeq_convergesRLinearlyTo_kkt` and `algBSeq_limsup_rpow_lt_one_kkt`
on the 2D indefinite box IQP with `ρ = 2` and initial point `x₀ = (1, 1/2)`. -/
theorem witness_algBSeq_convergesRLinearlyTo_kkt :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 1 / 2)
    (∃ xStar ∈ iqpKKTSet witnessQ 0 witnessA witnessB,
      Optimization.ConvergesRLinearlyTo (algBSeq witnessQ 0 witnessA witnessB 2 x₀) xStar) ∧
    (∃ xStar ∈ iqpKKTSet witnessQ 0 witnessA witnessB,
      Filter.limsup
        (fun k : ℕ ↦ ((‖algBSeq witnessQ 0 witnessA witnessB 2 x₀ k - xStar‖ ^
          ((k : ℝ)⁻¹) : ℝ) : EReal)) Filter.atTop < 1) := by
  intro x₀
  have hsol : (iqpGlobalSolSet witnessQ 0 witnessA witnessB).Nonempty :=
    ⟨witnessSol, witnessSol_isGlobalSolution⟩
  exact ⟨algBSeq_convergesRLinearlyTo_kkt witnessQ_isSymm 0 witnessA witnessB
      two_pos neg_minEigenvalue_witnessQ_lt_two hsol x₀,
    algBSeq_limsup_rpow_lt_one_kkt witnessQ_isSymm 0 witnessA witnessB
      two_pos neg_minEigenvalue_witnessQ_lt_two hsol x₀⟩

/-- Instantiation of both feasible-domain (`Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`)
and ambient-space (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`) asymptotic stability at
`witnessSol` for Algorithm B with `ρ = 2 > ‖witnessQ‖`. -/
theorem witness_algBSeq_asymptoticallyStable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
        (algBStep witnessQ 0 witnessA witnessB 2)
        (iqpConstraintSet witnessA witnessB) witnessSol ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (algBStep witnessQ 0 witnessA witnessB 2) witnessSol :=
  ⟨isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution witnessQ_isSymm 0
      witnessA witnessB opNorm_witnessQ_lt_two witnessSol_isLocallyUniqueSolution,
    isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution witnessQ_isSymm 0
      witnessA witnessB opNorm_witnessQ_lt_two witnessSol_isLocallyUniqueSolution⟩

/-- Instantiation of the Luo–Tseng local error bound, KKT connected-component decomposition, and
`2^m` restart value bound on the 2D indefinite box IQP. -/
theorem witness_errorBound_and_components :
    (∃ ε > 0, ∃ ℓ > 0, ∀ x ∈ iqpConstraintSet witnessA witnessB,
      ‖x - iqpProj witnessA witnessB (x - (2 : ℝ)⁻¹ • iqpGrad witnessQ 0 x)‖ ≤ ε →
      Metric.infDist x (iqpKKTSet witnessQ 0 witnessA witnessB) ≤
        ℓ * ‖x - iqpProj witnessA witnessB (x - (2 : ℝ)⁻¹ • iqpGrad witnessQ 0 x)‖) ∧
    (∃ (r : ℕ) (Ccomp : Fin r → Set (EuclideanSpace ℝ (Fin 2))),
      0 < r ∧ iqpKKTSet witnessQ 0 witnessA witnessB = ⋃ i, Ccomp i ∧
      (∀ i, ∃ val : ℝ, ∀ x ∈ Ccomp i, iqpObj witnessQ 0 x = val)) ∧
    (iqpObj witnessQ 0 '' iqpKKTSet witnessQ 0 witnessA witnessB).ncard ≤ 2 ^ 4 := by
  have hkkt_ne : (iqpKKTSet witnessQ 0 witnessA witnessB).Nonempty :=
    ⟨0, zero_mem_iqpKKTSet_witness.1⟩
  obtain ⟨r, Ccomp, hr_pos, hUnion, _, _, _, hConst⟩ :=
    exists_iqpKKTSet_connected_components witnessQ witnessQ_isSymm 0 witnessA witnessB
  exact ⟨luoTseng_kkt_errorBound witnessQ 0 witnessA witnessB two_pos hkkt_ne,
    ⟨r, Ccomp, hr_pos hkkt_ne, hUnion, hConst⟩,
    ncard_iqpObj_image_iqpKKTSet_le witnessQ_isSymm 0 witnessA witnessB⟩

end BoxIndefiniteWitness

/-! ### 2. Unbounded-Below Sharpness Witness (`S = ∅`) -/

section UnboundedSharpnessWitness

/-- Negative identity Hessian `-I₂` for the unbounded-below concave quadratic sharpness example. -/
def unboundedQ : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma unboundedQ_def : unboundedQ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Empty-constraint matrix (`0 × 2`) giving unconstrained feasibility `C = ℝ²`. -/
def unboundedA : Matrix (Fin 0) (Fin 2) ℝ := 0

/-- Empty-constraint RHS (`Fin 0 → ℝ`). -/
def unboundedB : Fin 0 → ℝ := 0

/-- Unit basis initial point `e₀ = (1, 0)` in `ℝ²`. -/
def unboundedX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)

lemma unboundedX0_def :
    unboundedX0 = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) :=
  rfl

private lemma norm_unboundedX0 : ‖unboundedX0‖ = 1 := by
  have hsq : ‖unboundedX0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [unboundedX0_def]
  nlinarith [norm_nonneg unboundedX0]

lemma iqpConstraintSet_unbounded_eq_univ :
    iqpConstraintSet unboundedA unboundedB = Set.univ := by
  ext x
  simp [mem_iqpConstraintSet_iff]

/-- `unboundedQ = -I₂` is symmetric. -/
theorem unboundedQ_isSymm : unboundedQ.IsSymm := by
  ext i j
  simp [unboundedQ_def, Matrix.one_apply, eq_comm]

/-- Admissibility `-(minEigenvalue (-I₂)) = 1 < 2` for Algorithm B at `ρ = 2`. -/
theorem neg_minEigenvalue_unboundedQ_lt_two :
    -(isHermitian_of_isSymm unboundedQ_isSymm).minEigenvalue < 2 := by
  have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := isHermitian_zero
  have hcongr : (isHermitian_of_isSymm unboundedQ_isSymm).minEigenvalue = -1 := by
    have hc := (isHermitian_of_isSymm unboundedQ_isSymm).minEigenvalue_congr
      (by simp [unboundedQ_def] : unboundedQ = 0 + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (hzero.add_smul_one (-1 : ℝ))
    rw [hc, hzero.minEigenvalue_add_smul_one, Matrix.IsHermitian.minEigenvalue_zero, zero_add]
  rw [hcongr]
  norm_num

/-- The unconstrained concave quadratic `-(1/2) ‖x‖²` has empty global solution set. -/
theorem iqpGlobalSolSet_unbounded_eq_empty :
    iqpGlobalSolSet unboundedQ 0 unboundedA unboundedB = ∅ := by
  ext x
  simp only [mem_iqpGlobalSolSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hsol
  let y : EuclideanSpace ℝ (Fin 2) := (‖x‖ + 1) • unboundedX0
  have hy_mem : y ∈ iqpConstraintSet unboundedA unboundedB := by
    rw [iqpConstraintSet_unbounded_eq_univ]; exact Set.mem_univ _
  have hmin := hsol.2 hy_mem
  change iqpObj unboundedQ 0 x ≤ iqpObj unboundedQ 0 y at hmin
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      iqpObj unboundedQ 0 z = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := fun z ↦ by
    rw [iqpObj_apply, zero_dotProduct, zero_add, unboundedQ_def, neg_mulVec, one_mulVec,
      dotProduct_neg, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
    ring
  have hy_norm : ‖y‖ = ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unboundedX0, mul_one]
  rw [hobj_eq x, hobj_eq y, hy_norm] at hmin
  nlinarith [norm_nonneg x]

/-- Closed-form geometric blowup `algBSeq (-I₂) 0 0 0 2 x₀ k = 2^k • x₀`. -/
theorem algBSeq_unbounded_eq (k : ℕ) :
    algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0 k = ((2 : ℝ) ^ k) • unboundedX0 := by
  have hstep : ∀ x : EuclideanSpace ℝ (Fin 2),
      algBStep unboundedQ 0 unboundedA unboundedB 2 x = (2 : ℝ) • x := fun x ↦ by
    symm
    refine eq_algBStep_of_isMinOn unboundedQ_isSymm neg_minEigenvalue_unboundedQ_lt_two
      (by rw [iqpConstraintSet_unbounded_eq_univ]; exact Set.mem_univ _) fun y _ ↦ ?_
    change algBSubprobObj unboundedQ 0 2 x ((2 : ℝ) • x) ≤ algBSubprobObj unboundedQ 0 2 x y
    have hobj_sub : ∀ z : EuclideanSpace ℝ (Fin 2),
        algBSubprobObj unboundedQ 0 2 x z = (1 / 2 : ℝ) * ‖z - (2 : ℝ) • x‖ ^ 2 - ‖x‖ ^ 2 :=
      fun z ↦ by
        have hq : iqpObj unboundedQ 0 z = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := by
          rw [iqpObj_apply, zero_dotProduct, zero_add, unboundedQ_def, neg_mulVec, one_mulVec,
            dotProduct_neg, EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
          ring
        have h2 : (2 / 2 : ℝ) * ‖z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x⟫_ℝ + ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real]
          ring
        have h3 : (1 / 2 : ℝ) * ‖z - (2 : ℝ) • x‖ ^ 2 =
            (1 / 2 : ℝ) * ‖z‖ ^ 2 - 2 * ⟪z, x⟫_ℝ + 2 * ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg two_pos.le]
          ring
        rw [algBSubprobObj_def, hq, h2, h3]
        ring
    rw [hobj_sub ((2 : ℝ) • x), hobj_sub y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    linarith [sq_nonneg ‖y - (2 : ℝ) • x‖]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [algBSeq_succ, ih, hstep, pow_succ', mul_smul]

/-- Along the unbounded trajectory, objective values tend to `⊥` in `EReal` (sharpness for the
finite-limit hypothesis in `algBSeq_obj_tendsto_of_bddBelow`). -/
theorem algBSeq_unbounded_obj_tendsto_bot :
    Tendsto (fun k : ℕ ↦
      (iqpObj unboundedQ 0 (algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0 k) : EReal))
      atTop (𝓝 ⊥) := by
  have hval : ∀ k : ℕ,
      iqpObj unboundedQ 0 (algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0 k) =
      -(1 / 2 : ℝ) * (4 : ℝ) ^ k := fun k ↦ by
    rw [algBSeq_unbounded_eq k, iqpObj_apply, zero_dotProduct, zero_add, unboundedQ_def,
      neg_mulVec, one_mulVec, dotProduct_neg]
    have hdot : (((2 : ℝ) ^ k) • unboundedX0).ofLp ⬝ᵥ (((2 : ℝ) ^ k) • unboundedX0).ofLp =
        (4 : ℝ) ^ k := by
      simp only [dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        unboundedX0_def]
      norm_num
      calc (2 : ℝ) ^ k * (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := (sq _).symm
        _ = ((2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (4 : ℝ) ^ k := by norm_num
    rw [hdot]
    ring
  simp_rw [hval]
  have hbot : Tendsto (fun k : ℕ ↦ -(1 / 2 : ℝ) * (4 : ℝ) ^ k) atTop atBot := by
    have h4 : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) h4
  exact EReal.tendsto_coe_nhds_bot_iff.mpr hbot

/-- No point `xStar` is an R-linear limit of the unbounded trajectory (sharpness of the nonempty
solution-set hypothesis `hsol` in `algBSeq_convergesRLinearlyTo_kkt`). -/
theorem not_convergesRLinearlyTo_algBSeq_unbounded :
    ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
      Optimization.ConvergesRLinearlyTo
        (algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0) xStar := by
  rintro ⟨xStar, hconv⟩
  have hlim : Tendsto
      (fun k : ℕ ↦ ‖algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0 k‖)
      atTop (𝓝 ‖xStar‖) := hconv.tendsto.norm
  have hnorm_eq : (fun k : ℕ ↦ ‖algBSeq unboundedQ 0 unboundedA unboundedB 2 unboundedX0 k‖) =
      fun k : ℕ ↦ (2 : ℝ) ^ k := by
    funext k
    rw [algBSeq_unbounded_eq k, norm_smul, Real.norm_of_nonneg (by positivity), norm_unboundedX0,
      mul_one]
  rw [hnorm_eq] at hlim
  have htop : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds hlim htop

end UnboundedSharpnessWitness

end Papers.arxiv_1810_02044
