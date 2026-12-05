module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wenqiang Yang, Wenyuan Wu, and
Robert M. Corless, "SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by
Conjugate Gradient Method", arXiv:1805.01085 (v2), https://arxiv.org/abs/1805.01085.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_01085.GlobalAssembly
public import Papers.arxiv_1805_01085.QuadraticElimination
public import Papers.arxiv_1805_01085.RCLadderExact

/-!
# Optimal Linear ODE Spline Solutions, Conjugate Gradient Refinement, and RC Ladder Benchmarks

Constrained $L^2$ residual minimization over $C^1$ piecewise-cubic Hermite splines for initial
value problems (IVPs) and boundary value problems (BVPs) of linear ordinary differential equations
$x'(t) = A(t) x(t) + q(t)$, Conjugate Gradient finite termination and Chebyshev $\kappa_2$
convergence, and concrete $50 \times 50$ IVP and $38 \times 38$ BVP RC ladder benchmarks, proved in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1805_01085.residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj`,
  `residualError_hermiteSplineOfGlobalVec_le_iff`, `residualError_hermiteSplineOfGlobalVec_lt_iff`.
- `Papers.arxiv_1805_01085.constrainedGramMatrix`, `constrainedLoadVec`,
  `constrainedOptVec`, `optimalConstrainedSpline`, `constrainedCGSpline`,
  `isSymm_constrainedGramMatrix`, `isHermitian_constrainedGramMatrix`,
  `posSemidef_constrainedGramMatrix`, `posDef_constrainedGramMatrix_iff`,
  `posDef_constrainedGramMatrix_of_const_isUnit`, `exists_bvp_not_posDef_constrainedGramMatrix`,
  `energyNorm_constrainedGramMatrix_sub`, `constrainedGramMatrix_toEuclideanLin_constrainedOptVec`,
  `residualError_optimalConstrainedSpline_le`, `residualError_optimalConstrainedSpline_lt_of_ne`,
  `constrainedCGSpline_eq_optimalConstrainedSpline_of_le`,
  `residualError_homogeneous_constrainedCGSpline_sub_le_l2CondNumber`.
- `Papers.arxiv_1805_01085.ivpFreeIdx`, `not_mem_range_ivpFreeIdx_iff`,
  `ivpBoundaryVec`, `ivpBoundaryVec_apply_ivpFreeIdx`,
  `hermiteSplineOfGlobalVec_liftBoundaryVec_ivp_left`,
  `hermiteSplineOfGlobalVec_ivp_iff_exists_liftBoundaryVec`, `ivpGramMatrix`, `ivpLoadVec`,
  `ivpOptVec`, `optimalIVPSpline`, `ivpCGSpline`, `posDef_ivpGramMatrix`, `optimalIVPSpline_init`,
  `residualError_optimalIVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_optimalIVPSpline_iff_isLeast_residualError`, `eqOn_optimalIVPSpline_of_exact_spline`,
  `globalError_optimalIVPSpline_le`, `ivpCGSpline_eq_optimalIVPSpline_of_le`,
  `residualError_homogeneous_ivpCGSpline_sub_le_l2CondNumber`.
- `Papers.arxiv_1805_01085.rcOptimalIVPSpline`, `rcIVPCGSpline`,
  `rcIVP_numUnknowns_twelve`, `posDef_rcIVPGramMatrix`,
  `residualError_rcOptimalIVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_rcOptimalIVPSpline_iff_isLeast_residualError`, `rcIVPCGSpline_eq_rcOptimalIVPSpline_of_le`,
  `residualError_homogeneous_rcIVPCGSpline_sub_le_l2CondNumber`,
  `globalError_rcExactIVPSolution_rcOptimalIVPSpline_le`.
- `Papers.arxiv_1805_01085.rcBVPFreeIdx`, `not_mem_range_rcBVPFreeIdx_iff`,
  `rcBVPBoundaryVec`, `rcBVPBoundaryVec_apply_rcBVPFreeIdx`,
  `hermiteSplineOfGlobalVec_rcBVP_iff_exists_liftBoundaryVec`, `rcBVPGramMatrix`, `rcBVPLoadVec`,
  `rcBVPOptVec`, `rcOptimalBVPSpline`, `rcBVPCGSpline`, `rcBVP_numUnknowns_nine`,
  `posDef_rcBVPGramMatrix`, `rcOptimalBVPSpline_bc_left`, `rcOptimalBVPSpline_bc_right`,
  `residualError_rcOptimalBVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_rcOptimalBVPSpline_iff_isLeast_residualError`, `rcBVPCGSpline_eq_rcOptimalBVPSpline_of_le`,
  `residualError_homogeneous_rcBVPCGSpline_sub_le_l2CondNumber`,
  `abs_sub_rcInitialVoltageX2_rcOptimalBVPSpline_le`,
  `globalError_rcExactBVPSolution_rcOptimalBVPSpline_le`, `rcLadder_benchmark_ivp50_and_bvp38`.

## Source correspondence

Formalizes Sections 3, 4.1, 4.2, and 5 of Wenqiang Yang, Wenyuan Wu, and Robert M. Corless,
*SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by Conjugate Gradient
Method*, `arXiv:1805.01085v2`:
- Section 3, Eq. (4) and Eq. (6):
  `residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj`,
  `residualError_hermiteSplineOfGlobalVec_le_iff`, `residualError_hermiteSplineOfGlobalVec_lt_iff`.
- Section 3, Eq. (7), Conjugate Gradient refinement, and IVP/BVP row-column
  elimination (lines 198–205): `constrainedGramMatrix`..`constrainedCGSpline`,
  `posDef_constrainedGramMatrix_iff`, `posDef_constrainedGramMatrix_of_const_isUnit`,
  `energyNorm_constrainedGramMatrix_sub`, `constrainedGramMatrix_toEuclideanLin_constrainedOptVec`,
  `residualError_optimalConstrainedSpline_le`, `residualError_optimalConstrainedSpline_lt_of_ne`,
  `constrainedCGSpline_eq_optimalConstrainedSpline_of_le`,
  `residualError_homogeneous_constrainedCGSpline_sub_le_l2CondNumber`, `ivpFreeIdx`,
  `ivpBoundaryVec`, `ivpGramMatrix`, `posDef_ivpGramMatrix`, `optimalIVPSpline`, `ivpCGSpline`,
  `residualError_optimalIVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_optimalIVPSpline_iff_isLeast_residualError`, `eqOn_optimalIVPSpline_of_exact_spline`,
  `globalError_optimalIVPSpline_le`, `ivpCGSpline_eq_optimalIVPSpline_of_le`, and
  `residualError_homogeneous_ivpCGSpline_sub_le_l2CondNumber`.
- Section 4.1 ($13$ mesh points, $50 \times 50$ SPD matrix) and Section 5:
  `rcOptimalIVPSpline`, `rcIVPCGSpline`, `rcIVP_numUnknowns_twelve`,
  `posDef_rcIVPGramMatrix`, `residualError_rcOptimalIVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_rcOptimalIVPSpline_iff_isLeast_residualError`, `rcIVPCGSpline_eq_rcOptimalIVPSpline_of_le`,
  `residualError_homogeneous_rcIVPCGSpline_sub_le_l2CondNumber`, and
  `globalError_rcExactIVPSolution_rcOptimalIVPSpline_le`.
- Section 4.2 ($10$ mesh points, $38 \times 38$ SPD matrix, $x_1(0) = 0$ and
  $x_2(2) = 1$) and Section 5: `rcBVPFreeIdx`, `rcBVPBoundaryVec`,
  `rcBVPGramMatrix`, `rcOptimalBVPSpline`, `rcBVPCGSpline`, `rcBVP_numUnknowns_nine`,
  `posDef_rcBVPGramMatrix`, `rcOptimalBVPSpline_bc_left`, `rcOptimalBVPSpline_bc_right`,
  `residualError_rcOptimalBVPSpline_le_of_isPiecewiseCubicSplineOn`,
  `eqOn_rcOptimalBVPSpline_iff_isLeast_residualError`, `rcBVPCGSpline_eq_rcOptimalBVPSpline_of_le`,
  `residualError_homogeneous_rcBVPCGSpline_sub_le_l2CondNumber`,
  `abs_sub_rcInitialVoltageX2_rcOptimalBVPSpline_le`,
  `globalError_rcExactBVPSolution_rcOptimalBVPSpline_le`, and `rcLadder_benchmark_ivp50_and_bvp38`.

## Formalization Notes

1. **Section 3, lines 198 and 204 (positive definiteness after IVP vs. BVP coordinate removal)**:
   Removing the first $n$ rows and columns for an IVP makes `ivpGramMatrix` unconditionally
   positive definite for every continuous $\bm{A}(t)$ (`posDef_ivpGramMatrix`), even when
   unconstrained $\bm{F}$ has a nontrivial kernel. For general boundary eliminations (`freeEmb`),
   positive definiteness holds if and only if $\bm{x}'(t) = \bm{A}(t)\bm{x}(t)$ admits no nonzero
   $C^1$ cubic spline in the free boundary subspace (`posDef_constrainedGramMatrix_iff`), which
   holds for every invertible constant $\bm{A}_0$ (`posDef_constrainedGramMatrix_of_const_isUnit`),
   including the $38 \times 38$ RC ladder BVP (`posDef_rcBVPGramMatrix`), whereas an ill-posed BVP
   boundary choice for singular $\bm{A}$ can fail positive definiteness
   (`exists_bvp_not_posDef_constrainedGramMatrix`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1805_01085

/-! ### 1. Equivalence of $L^2$ Residual Minimization and Quadratic Programming -/

section ResidualQuadraticEquivalence
variable {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
  {s : Fin (m + 1) → ℝ} {a b : ℝ}

private lemma residualError_congr_eqOn {u v : ℝ → EuclideanSpace ℝ (Fin n)} (hab : a ≤ b)
    (heq : EqOn u v (Icc a b)) : residualError A q a b u = residualError A q a b v := by
  rw [residualError_def, residualError_def, residualErrorSq_def, residualErrorSq_def]
  refine congrArg Real.sqrt (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hab] at ht
  rw [odeResidual_def, odeResidual_def, heq ht, derivWithin_congr heq (heq ht)]

/-- **Global $L^2$ residual-to-quadratic-program identity**: over any strict interval subdivision
`s` of `[a, b]` with continuous `A` and `q`, `residualErrorSq` on `hermiteSplineOfGlobalVec s y`
equals `quadFormObj` plus $\int_a^b \langle q(t), q(t) \rangle\,dt$. -/
theorem residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    residualErrorSq A q a b (hermiteSplineOfGlobalVec s y) =
      quadFormObj (globalGramMatrix A s) (globalLoadVec A q s) y + ∫ t in a..b, ⟪q t, q t⟫_ℝ := by
  rw [residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic hs hA hq y, ← quadFormObj_def]

/-- **Order equivalence (`≤`) between $L^2$ residual error and `quadFormObj`** over a strict
interval subdivision `s` of `[a, b]` with continuous `A` and `q`. -/
theorem residualError_hermiteSplineOfGlobalVec_le_iff
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    residualError A q a b (hermiteSplineOfGlobalVec s y₁) ≤
        residualError A q a b (hermiteSplineOfGlobalVec s y₂) ↔
      quadFormObj (globalGramMatrix A s) (globalLoadVec A q s) y₁ ≤
        quadFormObj (globalGramMatrix A s) (globalLoadVec A q s) y₂ := by
  rw [residualError_def, residualError_def,
    Real.sqrt_le_sqrt_iff (residualErrorSq_nonneg hs.isIntervalSubdivision.le _),
    residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj hs hA hq y₁,
    residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj hs hA hq y₂, add_le_add_iff_right]

/-- **Strict order equivalence (`<`) between $L^2$ residual error and `quadFormObj`** over a strict
interval subdivision `s` of `[a, b]` with continuous `A` and `q`. -/
theorem residualError_hermiteSplineOfGlobalVec_lt_iff
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    residualError A q a b (hermiteSplineOfGlobalVec s y₁) <
        residualError A q a b (hermiteSplineOfGlobalVec s y₂) ↔
      quadFormObj (globalGramMatrix A s) (globalLoadVec A q s) y₁ <
        quadFormObj (globalGramMatrix A s) (globalLoadVec A q s) y₂ := by
  rw [residualError_def, residualError_def,
    Real.sqrt_lt_sqrt_iff (residualErrorSq_nonneg hs.isIntervalSubdivision.le _),
    residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj hs hA hq y₁,
    residualErrorSq_hermiteSplineOfGlobalVec_eq_quadFormObj hs hA hq y₂, add_lt_add_iff_right]

end ResidualQuadraticEquivalence

/-! ### 2. Boundary-Constrained Optimal Hermite Splines and Conjugate Gradient Refinement -/

section ConstrainedOptimalSpline

section ConstrainedDefs
variable {n m K : ℕ} (freeEmb : Fin K ↪ Fin (2 * n * (m + 1)))
  (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n)) (s : Fin (m + 1) → ℝ)
  (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1))))

/-- Boundary-eliminated $K \times K$ Gram matrix restricting `globalGramMatrix A s` to `freeEmb`. -/
noncomputable def constrainedGramMatrix : Matrix (Fin K) (Fin K) ℝ :=
  elimMatrix freeEmb (globalGramMatrix A s)
/-- Definitional formula for `constrainedGramMatrix`. -/
theorem constrainedGramMatrix_def :
    constrainedGramMatrix freeEmb A s = elimMatrix freeEmb (globalGramMatrix A s) := rfl

/-- Boundary-substituted $K$-dimensional load vector for prescribed boundary values `yBc`. -/
noncomputable def constrainedLoadVec : EuclideanSpace ℝ (Fin K) :=
  elimLoadVec freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc
/-- Definitional formula for `constrainedLoadVec`. -/
theorem constrainedLoadVec_def : constrainedLoadVec freeEmb A q s yBc =
    elimLoadVec freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc := rfl
@[simp, grind =] theorem constrainedLoadVec_zero_bc :
    constrainedLoadVec freeEmb A q s 0 = extractFreeVec freeEmb (globalLoadVec A q s) := by
  rw [constrainedLoadVec_def, elimLoadVec_zero_bc]

/-- Optimal $K$-dimensional free-unknown vector solving the eliminated normal system for `yBc`. -/
noncomputable def constrainedOptVec : EuclideanSpace ℝ (Fin K) :=
  elimOptVec freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc
/-- Definitional formula for `constrainedOptVec`. -/
theorem constrainedOptVec_def : constrainedOptVec freeEmb A q s yBc =
    elimOptVec freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc := rfl

/-- Boundary-constrained optimal $C^1$ Hermite cubic spline reconstructed by lifting
`constrainedOptVec freeEmb A q s yBc` with `yBc`. -/
noncomputable def optimalConstrainedSpline (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  hermiteSplineOfGlobalVec s
    (liftBoundaryVec freeEmb yBc (constrainedOptVec freeEmb A q s yBc)) t
/-- Definitional formula for `optimalConstrainedSpline`. -/
theorem optimalConstrainedSpline_def (t : ℝ) : optimalConstrainedSpline freeEmb A q s yBc t =
    hermiteSplineOfGlobalVec s
      (liftBoundaryVec freeEmb yBc (constrainedOptVec freeEmb A q s yBc)) t := rfl

/-- $C^1$ Hermite cubic spline corresponding to the `k`-th Conjugate Gradient iterate on the
boundary-eliminated system starting from `z₀`. -/
noncomputable def constrainedCGSpline (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc
    (elimCGIterate freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc z₀ k)) t
/-- Definitional formula for `constrainedCGSpline`. -/
theorem constrainedCGSpline_def (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) (t : ℝ) :
    constrainedCGSpline freeEmb A q s yBc z₀ k t =
      hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc
        (elimCGIterate freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc z₀ k)) t := rfl
@[simp, grind =] theorem constrainedCGSpline_zero (z₀ : EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    constrainedCGSpline freeEmb A q s yBc z₀ 0 t =
      hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z₀) t := by
  rw [constrainedCGSpline_def, elimCGIterate_zero]

/-- Symmetry of `constrainedGramMatrix freeEmb A s`. -/
theorem isSymm_constrainedGramMatrix : (constrainedGramMatrix freeEmb A s).IsSymm :=
  isSymm_elimMatrix freeEmb (isSymm_globalGramMatrix A s)
/-- Hermitian symmetry of `constrainedGramMatrix freeEmb A s`. -/
theorem isHermitian_constrainedGramMatrix : (constrainedGramMatrix freeEmb A s).IsHermitian :=
  isHermitian_elimMatrix freeEmb (isHermitian_globalGramMatrix A s)

end ConstrainedDefs

section ConstrainedProperties
variable {n m K : ℕ} {freeEmb : Fin K ↪ Fin (2 * n * (m + 1))}
  {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)} {s : Fin (m + 1) → ℝ}
  {a b : ℝ}

/-- Positive semidefiniteness of `constrainedGramMatrix freeEmb A s` on `[a, b]`. -/
theorem posSemidef_constrainedGramMatrix (freeEmb : Fin K ↪ Fin (2 * n * (m + 1)))
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b)) :
    (constrainedGramMatrix freeEmb A s).PosSemidef :=
  posSemidef_elimMatrix freeEmb (posSemidef_globalGramMatrix hs hA)

/-- **Exact positive-definiteness criterion for `constrainedGramMatrix`**: for `0 < m`, strict
subdivision `s` of `[a, b]`, and continuous `A`, `constrainedGramMatrix` is positive definite iff
no nonzero free vector `z` scatters to a homogeneous spline solution on `[a, b]`. -/
theorem posDef_constrainedGramMatrix_iff (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b)) :
    (constrainedGramMatrix freeEmb A s).PosDef ↔
      ∀ z : EuclideanSpace ℝ (Fin K),
        IsLinearODESolutionOn A 0 a b
          (hermiteSplineOfGlobalVec s (scatterFreeVec freeEmb z)) → z = 0 := by
  have hab : a < b := hs.lt_of_pos hm
  rw [constrainedGramMatrix_def, posDef_elimMatrix_iff freeEmb (posSemidef_globalGramMatrix hs hA)]
  refine forall_congr' fun z ↦ imp_congr_left ?_
  rw [inner_globalGramMatrix_eq_residualErrorSq hs hA,
    ← Real.sqrt_eq_zero (residualErrorSq_nonneg hab.le _), ← residualError_def]
  exact residualError_eq_zero_iff_isLinearODESolutionOn (q := 0) hab hA continuousOn_const
    (contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono _ a b)

/-- **Positive definiteness of `constrainedGramMatrix` for invertible constant state matrices**
when `0 < m`, `s` is a strict subdivision of `[a, b]`, and `IsUnit A₀`. -/
theorem posDef_constrainedGramMatrix_of_const_isUnit (freeEmb : Fin K ↪ Fin (2 * n * (m + 1)))
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hm : 0 < m) (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA₀ : IsUnit A₀) : (constrainedGramMatrix freeEmb (fun _ ↦ A₀) s).PosDef :=
  posDef_elimMatrix_of_posDef freeEmb (posDef_globalGramMatrix_of_const_isUnit hm hs hA₀)

/-- **Energy-norm-to-homogeneous-residual identity**: the energy norm on `constrainedGramMatrix`
of `z₁ - z₂` equals the homogeneous $L^2$ ODE residual error of the difference of lifted splines. -/
theorem energyNorm_constrainedGramMatrix_sub (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1))))
    (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    (constrainedGramMatrix freeEmb A s).energyNorm (z₁ - z₂) =
      residualError A 0 a b (fun t ↦
        hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z₁) t -
          hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z₂) t) := by
  rw [← Real.sqrt_sq (Matrix.energyNorm_nonneg _ _), constrainedGramMatrix_def,
    energyNorm_elimMatrix_sub_sq freeEmb (posSemidef_globalGramMatrix hs hA) yBc z₁ z₂,
    inner_globalGramMatrix_eq_residualErrorSq hs hA, funext (hermiteSplineOfGlobalVec_sub s _ _),
    ← residualError_def]

/-- `optimalConstrainedSpline` belongs to `IsPiecewiseCubicSplineOn s a b`. -/
theorem isPiecewiseCubicSplineOn_optimalConstrainedSpline
    (freeEmb : Fin K ↪ Fin (2 * n * (m + 1))) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (hs : Order.IsStrictIntervalSubdivision s a b)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    HermiteSpline.IsPiecewiseCubicSplineOn s a b
      (optimalConstrainedSpline freeEmb A q s yBc) :=
  isPiecewiseCubicSplineOn_hermiteSplineOfGlobalVec hs _

/-- $C^1$ regularity of `optimalConstrainedSpline` on `Icc a b`. -/
theorem contDiffOn_optimalConstrainedSpline (freeEmb : Fin K ↪ Fin (2 * n * (m + 1)))
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (hs : Order.IsStrictIntervalSubdivision s a b)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ContDiffOn ℝ 1 (optimalConstrainedSpline freeEmb A q s yBc) (Icc a b) :=
  contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono _ a b

/-- Eliminated normal equation `(constrainedGramMatrix freeEmb A s) constrainedOptVec =
constrainedLoadVec` under positive definiteness. -/
theorem constrainedGramMatrix_toEuclideanLin_constrainedOptVec
    (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    (constrainedGramMatrix freeEmb A s).toEuclideanLin (constrainedOptVec freeEmb A q s yBc) =
      constrainedLoadVec freeEmb A q s yBc :=
  elimMatrix_toEuclideanLin_elimOptVec freeEmb (globalGramMatrix A s) hPD

/-- **Global constrained optimality of `optimalConstrainedSpline`** over all `z : Fin K → ℝ`. -/
theorem residualError_optimalConstrainedSpline_le
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (z : EuclideanSpace ℝ (Fin K)) :
    residualError A q a b (optimalConstrainedSpline freeEmb A q s yBc) ≤
      residualError A q a b (hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z)) := by
  rw [funext (optimalConstrainedSpline_def freeEmb A q s yBc),
    residualError_hermiteSplineOfGlobalVec_le_iff hs hA hq, constrainedOptVec_def]
  exact quadFormObj_liftBoundaryVec_elimOptVec_le freeEmb (isSymm_globalGramMatrix A s) hPD
    (globalLoadVec A q s) yBc z

/-- **Strict constrained optimality of `optimalConstrainedSpline`** for every `z ≠
constrainedOptVec`. -/
theorem residualError_optimalConstrainedSpline_lt_of_ne
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) {z : EuclideanSpace ℝ (Fin K)}
    (hz : z ≠ constrainedOptVec freeEmb A q s yBc) :
    residualError A q a b (optimalConstrainedSpline freeEmb A q s yBc) <
      residualError A q a b (hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z)) := by
  rw [funext (optimalConstrainedSpline_def freeEmb A q s yBc),
    residualError_hermiteSplineOfGlobalVec_lt_iff hs hA hq, constrainedOptVec_def]
  exact quadFormObj_liftBoundaryVec_elimOptVec_lt_of_ne freeEmb (isSymm_globalGramMatrix A s) hPD
    (globalLoadVec A q s) yBc hz

/-- **Exact finite termination of Conjugate Gradient spline refinement** (`K ≤ k`). -/
theorem constrainedCGSpline_eq_optimalConstrainedSpline_of_le
    (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1))))
    (z₀ : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hk : K ≤ k) :
    constrainedCGSpline freeEmb A q s yBc z₀ k = optimalConstrainedSpline freeEmb A q s yBc := by
  ext t; rw [constrainedCGSpline_def, optimalConstrainedSpline_def, constrainedOptVec_def,
    elimCGIterate_eq_elimOptVec_of_le freeEmb hPD (globalLoadVec A q s) yBc z₀ hk]

/-- **Spectral condition-number Chebyshev convergence rate for `constrainedCGSpline`** (`0 < K`). -/
theorem residualError_homogeneous_constrainedCGSpline_sub_le_l2CondNumber
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1))))
    (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) (hK : 0 < K) :
    residualError A 0 a b
        (fun t ↦ constrainedCGSpline freeEmb A q s yBc z₀ k t -
          optimalConstrainedSpline freeEmb A q s yBc t) ≤
      2 * ((Real.sqrt (constrainedGramMatrix freeEmb A s).l2CondNumber - 1) /
          (Real.sqrt (constrainedGramMatrix freeEmb A s).l2CondNumber + 1)) ^ k *
        residualError A 0 a b
          (fun t ↦ hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z₀) t -
            optimalConstrainedSpline freeEmb A q s yBc t) := by
  have h1 := energyNorm_constrainedGramMatrix_sub (freeEmb := freeEmb) hs hA yBc
    (elimCGIterate freeEmb (globalGramMatrix A s) (globalLoadVec A q s) yBc z₀ k)
    (constrainedOptVec freeEmb A q s yBc)
  have h2 := energyNorm_constrainedGramMatrix_sub (freeEmb := freeEmb) hs hA yBc z₀
    (constrainedOptVec freeEmb A q s yBc)
  simp only [← constrainedCGSpline_def, ← optimalConstrainedSpline_def] at h1 h2
  rw [← h1, ← h2, constrainedGramMatrix_def, constrainedOptVec_def]
  exact energyNorm_elimCGIterate_sub_le_l2CondNumber freeEmb hPD (globalLoadVec A q s) yBc z₀ hK

private lemma exists_eqOn_hermiteSplineOfGlobalVec (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u) :
    ∃ y : EuclideanSpace ℝ (Fin (2 * n * (m + 1))),
      EqOn u (hermiteSplineOfGlobalVec s y) (Icc a b) :=
  ⟨packGlobalVec (fun k ↦ u (s k)) (fun k ↦ derivWithin u (Icc a b) (s k)), fun t ht ↦ by
    rw [hermiteSplineOfGlobalVec_packGlobalVec]
    exact eqOn_hermiteCubicSpline_euclidean hs hm _ _ hu (fun _ ↦ ⟨rfl, rfl⟩) ht⟩

private lemma constrained_spline_le_and_eq_iff (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin K)}
    (heq : EqOn u (hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z)) (Icc a b)) :
    residualError A q a b (optimalConstrainedSpline freeEmb A q s yBc) ≤
        residualError A q a b u ∧
      (residualError A q a b u =
          residualError A q a b (optimalConstrainedSpline freeEmb A q s yBc) ↔
        EqOn u (optimalConstrainedSpline freeEmb A q s yBc) (Icc a b)) := by
  have hab : a ≤ b := hs.isIntervalSubdivision.le
  have hres_u := residualError_congr_eqOn (A := A) (q := q) hab heq
  refine ⟨hres_u ▸ residualError_optimalConstrainedSpline_le hs hA hq hPD yBc z,
    ⟨fun hEq ↦ ?_, fun hEqOn ↦ residualError_congr_eqOn hab hEqOn⟩⟩
  have hz : z = constrainedOptVec freeEmb A q s yBc := by
    by_contra hne
    exact (hEq.symm.trans hres_u).not_lt
      (residualError_optimalConstrainedSpline_lt_of_ne hs hA hq hPD yBc hne)
  subst hz; exact heq

private lemma eqOn_optimalConstrainedSpline_iff_isLeast_of_class
    {P : (ℝ → EuclideanSpace ℝ (Fin n)) → Prop}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hPD : (constrainedGramMatrix freeEmb A s).PosDef)
    (yBc : EuclideanSpace ℝ (Fin (2 * n * (m + 1))))
    (hOptP : P (optimalConstrainedSpline freeEmb A q s yBc))
    (hLift : ∀ v, HermiteSpline.IsPiecewiseCubicSplineOn s a b v → P v →
      ∃ z : EuclideanSpace ℝ (Fin K),
        EqOn v (hermiteSplineOfGlobalVec s (liftBoundaryVec freeEmb yBc z)) (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u)
    (hPu : P u) :
    EqOn u (optimalConstrainedSpline freeEmb A q s yBc) (Icc a b) ↔
      IsLeast
        (residualError A q a b '' {v | HermiteSpline.IsPiecewiseCubicSplineOn s a b v ∧ P v})
        (residualError A q a b u) := by
  obtain ⟨z, hz⟩ := hLift u hu hPu
  obtain ⟨hle_u, hiff_u⟩ := constrained_spline_le_and_eq_iff hs hA hq hPD yBc hz
  refine ⟨fun heq ↦ ⟨⟨u, ⟨hu, hPu⟩, rfl⟩, ?_⟩, fun hLeast ↦ ?_⟩
  · rintro _ ⟨v, ⟨hv, hPv⟩, rfl⟩
    obtain ⟨zv, hzv⟩ := hLift v hv hPv
    exact (hiff_u.mpr heq) ▸ (constrained_spline_le_and_eq_iff hs hA hq hPD yBc hzv).1
  · exact hiff_u.mp (le_antisymm (hLeast.2 ⟨optimalConstrainedSpline freeEmb A q s yBc,
      ⟨isPiecewiseCubicSplineOn_optimalConstrainedSpline freeEmb A q hs yBc, hOptP⟩, rfl⟩) hle_u)

end ConstrainedProperties

/-- **Ill-posed BVP non-positivity witness**: for $n = 2$ on `![0, 1, 2]` with $A = 0$, removing
two boundary rows/columns that both constrain the first component ($x_1(0) = 0$ and $x_1(2) = 0$)
leaves $x(t) = (0, 1)^T$ in the homogeneous spline kernel, so `constrainedGramMatrix` is not
positive definite. -/
theorem exists_bvp_not_posDef_constrainedGramMatrix :
    ∃ freeEmb : Fin 10 ↪ Fin (2 * 2 * (2 + 1)),
      Order.IsStrictIntervalSubdivision ![(0 : ℝ), 1, 2] 0 2 ∧
      ¬ (constrainedGramMatrix freeEmb (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          ![(0 : ℝ), 1, 2]).PosDef := by
  let freeEmb : Fin 10 ↪ Fin (2 * 2 * (2 + 1)) :=
    ⟨fun j ↦ if j.val < 7 then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by omega⟩, fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : j₁.val < 7 <;> by_cases h2 : j₂.val < 7 <;> simp [h1, h2] at hv <;>
        exact Fin.ext (by omega)⟩
  have hs := HermiteSpline.isStrictIntervalSubdivision_zero_one_two
  refine ⟨freeEmb, hs, fun hpd ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let y : EuclideanSpace ℝ (Fin (2 * 2 * (2 + 1))) := packGlobalVec (fun _ ↦ e₁) 0
  have hy_off : ∀ p : Fin (2 * 2 * (2 + 1)), p ∉ Set.range freeEmb → y.ofLp p = 0 := by
    intro p hp
    have hp08 : p.val = 0 ∨ p.val = 8 := by
      by_contra hne; apply hp
      by_cases hlt : p.val ≤ 7
      · refine ⟨⟨p.val - 1, by omega⟩, Fin.ext ?_⟩
        change (if p.val - 1 < 7 then (⟨(p.val - 1) + 1, _⟩ : Fin 12) else ⟨(p.val - 1) + 2, _⟩).val
          = p.val
        simp only [show p.val - 1 < 7 by omega, ↓reduceIte]; omega
      · refine ⟨⟨p.val - 2, by omega⟩, Fin.ext ?_⟩
        change (if p.val - 2 < 7 then (⟨(p.val - 2) + 1, _⟩ : Fin 12) else ⟨(p.val - 2) + 2, _⟩).val
          = p.val
        simp only [show ¬ p.val - 2 < 7 by omega, ↓reduceIte]; omega
    rcases hp08 with hp0 | hp8
    · rw [show p = globalIdxEquiv 2 2 (0, 0, 0) from
        Fin.ext (hp0.trans (by rw [globalIdxEquiv_apply]; rfl)),
        show y.ofLp (globalIdxEquiv 2 2 (0, 0, 0)) = (globalVecVal y 0).ofLp 0 by
          rw [globalVecVal_def, WithLp.ofLp_toLp]]; simp [y, e₁]
    · rw [show p = globalIdxEquiv 2 2 (2, 0, 0) from
        Fin.ext (hp8.trans (by rw [globalIdxEquiv_apply]; rfl)),
        show y.ofLp (globalIdxEquiv 2 2 (2, 0, 0)) = (globalVecVal y 2).ofLp 0 by
          rw [globalVecVal_def, WithLp.ofLp_toLp]]; simp [y, e₁]
  have hy_scat : y = scatterFreeVec freeEmb (extractFreeVec freeEmb y) := by
    simpa only [liftBoundaryVec_zero_bc] using
      (liftBoundaryVec_extractFreeVec_of_eq_off_range (yBc := 0) (fun _ ↦ rfl) hy_off).symm
  have hsol : IsLinearODESolutionOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 0 2
      (hermiteSplineOfGlobalVec ![(0 : ℝ), 1, 2]
        (scatterFreeVec freeEmb (extractFreeVec freeEmb y))) := by
    have hcd := contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono y 0 2
    have hsp : hermiteSplineOfGlobalVec ![(0 : ℝ), 1, 2] y = fun _ ↦ e₁ := funext fun t ↦ by
      rw [hermiteSplineOfGlobalVec_packGlobalVec, HermiteSpline.hermiteCubicSpline_const]
    rw [hsp] at hcd; rw [← hy_scat, hsp, isLinearODESolutionOn_iff]
    exact ⟨hcd, fun _ _ ↦ by simp⟩
  have hz0 := (posDef_constrainedGramMatrix_iff (by decide : 0 < 2) hs continuousOn_const).mp
    hpd (extractFreeVec freeEmb y) hsol
  have hy0 : y = 0 := by rw [hy_scat, hz0, scatterFreeVec_zero]
  have hv0 : e₁ = 0 := by simpa [y] using congrArg (fun u ↦ globalVecVal u 0) hy0
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hv0
  simp [e₁] at hcoord

end ConstrainedOptimalSpline

/-! ### 3. Initial Value Problem Elimination and Unconditional Positive Definiteness -/

section IVPElimination

private lemma ofLp_globalIdxEquiv_zero {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) (r : Fin n) :
    y.ofLp (globalIdxEquiv n m (k, 0, r)) = (globalVecVal y k).ofLp r := by
  rw [globalVecVal_def, WithLp.ofLp_toLp]

private lemma ofLp_globalIdxEquiv_one {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) (r : Fin n) :
    y.ofLp (globalIdxEquiv n m (k, 1, r)) = (globalVecDeriv y k).ofLp r := by
  rw [globalVecDeriv_def, WithLp.ofLp_toLp]

private lemma globalIdxEquiv_val_lt_iff {n m : ℕ} (k : Fin (m + 1)) (d : Fin 2) (r : Fin n) :
    (globalIdxEquiv n m (k, d, r)).val < n ↔ k = 0 ∧ d = 0 := by
  simp only [globalIdxEquiv_apply, Fin.ext_iff, Fin.val_zero]; have hr := r.isLt
  refine ⟨fun hlt ↦ ?_, fun ⟨hk, hd⟩ ↦ by rw [hk, hd]; simp⟩
  by_contra hne
  have hmul : n ≤ (2 * k.val + d.val) * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-- Embedding of the $2nm + n$ free IVP unknowns into `Fin (2 * n * (m + 1))` removing the first
$n$ coordinates. -/
def ivpFreeIdx (n m : ℕ) : Fin (2 * n * m + n) ↪ Fin (2 * n * (m + 1)) where
  toFun j := ⟨n + j.val, by have := j.isLt; linarith⟩
  inj' j₁ j₂ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
/-- Definitional formula for `ivpFreeIdx`. -/
theorem ivpFreeIdx_def (n m : ℕ) :
    (ivpFreeIdx n m : Fin (2 * n * m + n) → Fin (2 * n * (m + 1))) =
      fun j ↦ ⟨n + j.val, by have := j.isLt; linarith⟩ := rfl
@[simp, grind =] theorem ivpFreeIdx_apply (n m : ℕ) (j : Fin (2 * n * m + n)) :
    ivpFreeIdx n m j = ⟨n + j.val, by have := j.isLt; linarith⟩ := rfl

/-- A global coordinate `p` lies outside `Set.range (ivpFreeIdx n m)` iff `p.val < n`. -/
theorem not_mem_range_ivpFreeIdx_iff {n m : ℕ} {p : Fin (2 * n * (m + 1))} :
    p ∉ Set.range (ivpFreeIdx n m) ↔ p.val < n := by
  have hdim : 2 * n * (m + 1) = 2 * n * m + 2 * n := by ring
  refine ⟨fun hp ↦ ?_, fun hlt ⟨j, hj⟩ ↦ ?_⟩
  · by_contra hge; have hp_lt := p.isLt
    exact hp ⟨⟨p.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  · have hv := congrArg Fin.val hj; simp only [ivpFreeIdx_apply] at hv; omega

/-- Global boundary vector placing prescribed initial value `x₀` at knot `0` and zeros elsewhere. -/
noncomputable def ivpBoundaryVec {n : ℕ} (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * n * (m + 1))) :=
  packGlobalVec (fun k ↦ if k = 0 then x₀ else 0) 0
/-- Definitional formula for `ivpBoundaryVec`. -/
theorem ivpBoundaryVec_def {n : ℕ} (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ivpBoundaryVec m x₀ = packGlobalVec (fun k ↦ if k = 0 then x₀ else 0) 0 := rfl
@[simp, grind =] theorem ivpBoundaryVec_zero {n : ℕ} (m : ℕ) :
    ivpBoundaryVec m (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [ivpBoundaryVec_def,
    show (fun k : Fin (m + 1) ↦ if k = 0 then (0 : EuclideanSpace ℝ (Fin n)) else 0) = 0 from
      funext fun k ↦ by simp, packGlobalVec_zero]

/-- `ivpBoundaryVec m x₀` vanishes on every free IVP coordinate `ivpFreeIdx n m j`. -/
theorem ivpBoundaryVec_apply_ivpFreeIdx {n m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin (2 * n * m + n)) :
    (ivpBoundaryVec m x₀).ofLp (ivpFreeIdx n m j) = 0 := by
  obtain ⟨⟨k, d, r⟩, hp⟩ := (globalIdxEquiv n m).surjective (ivpFreeIdx n m j)
  have hnot_lt : ¬ (globalIdxEquiv n m (k, d, r)).val < n := by
    rw [hp, ← not_mem_range_ivpFreeIdx_iff]; exact not_not.mpr ⟨j, rfl⟩
  rw [← hp, ivpBoundaryVec_def]
  rcases d with ⟨_ | _ | l, hl⟩
  · have hk : k ≠ 0 := fun hk0 ↦ hnot_lt ((globalIdxEquiv_val_lt_iff k 0 r).mpr ⟨hk0, rfl⟩)
    change (packGlobalVec (fun k ↦ if k = 0 then x₀ else 0) 0).ofLp
      (globalIdxEquiv n m (k, 0, r)) = 0
    rw [ofLp_globalIdxEquiv_zero, globalVecVal_packGlobalVec]; simp [hk]
  · change (packGlobalVec (fun k ↦ if k = 0 then x₀ else 0) 0).ofLp
      (globalIdxEquiv n m (k, 1, r)) = 0
    rw [ofLp_globalIdxEquiv_one, globalVecDeriv_packGlobalVec, Pi.zero_apply, PiLp.zero_apply]
  · omega

/-- Every Hermite spline lifted via `(ivpFreeIdx n m, ivpBoundaryVec m x₀)` satisfies `u a = x₀`. -/
theorem hermiteSplineOfGlobalVec_liftBoundaryVec_ivp_left {n m : ℕ} {s : Fin (m + 1) → ℝ}
    {a b : ℝ} (hs : Order.IsStrictIntervalSubdivision s a b) (x₀ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n * m + n))) :
    hermiteSplineOfGlobalVec s (liftBoundaryVec (ivpFreeIdx n m) (ivpBoundaryVec m x₀) z) a =
      x₀ := by
  rw [← hs.isIntervalSubdivision.apply_zero, hermiteSplineOfGlobalVec_knot hs.strictMono]
  ext r; rw [← ofLp_globalIdxEquiv_zero]
  have hmem : globalIdxEquiv n m (0, 0, r) ∉ Set.range (ivpFreeIdx n m) :=
    not_mem_range_ivpFreeIdx_iff.mpr ((globalIdxEquiv_val_lt_iff 0 0 r).mpr ⟨rfl, rfl⟩)
  have hval := (mem_affineConstraint_iff_exists_liftBoundaryVec
    (ivpBoundaryVec_apply_ivpFreeIdx x₀) _).mpr ⟨z, rfl⟩ _ hmem
  rw [hval, ivpBoundaryVec_def, ofLp_globalIdxEquiv_zero, globalVecVal_packGlobalVec]; simp

/-- **Affine parameterization of IVP Hermite splines**: `hermiteSplineOfGlobalVec s y a = x₀` iff
`y` is lifted from some `z : EuclideanSpace ℝ (Fin (2 * n * m + n))` via `ivpBoundaryVec m x₀`. -/
theorem hermiteSplineOfGlobalVec_ivp_iff_exists_liftBoundaryVec {n m : ℕ} {s : Fin (m + 1) → ℝ}
    {a b : ℝ} (hs : Order.IsStrictIntervalSubdivision s a b) (x₀ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    hermiteSplineOfGlobalVec s y a = x₀ ↔
      ∃ z : EuclideanSpace ℝ (Fin (2 * n * m + n)),
        y = liftBoundaryVec (ivpFreeIdx n m) (ivpBoundaryVec m x₀) z := by
  rw [← mem_affineConstraint_iff_exists_liftBoundaryVec (ivpBoundaryVec_apply_ivpFreeIdx x₀) y]
  refine ⟨fun hinit p hp ↦ ?_, fun hoff ↦ ?_⟩
  · obtain ⟨⟨k, d, r⟩, rfl⟩ := (globalIdxEquiv n m).surjective p
    obtain ⟨rfl, rfl⟩ := (globalIdxEquiv_val_lt_iff k d r).mp (not_mem_range_ivpFreeIdx_iff.mp hp)
    rw [ofLp_globalIdxEquiv_zero, ivpBoundaryVec_def, ofLp_globalIdxEquiv_zero,
      globalVecVal_packGlobalVec, ← hermiteSplineOfGlobalVec_knot hs.strictMono y 0,
      hs.isIntervalSubdivision.apply_zero, hinit]; simp
  · rw [← hs.isIntervalSubdivision.apply_zero, hermiteSplineOfGlobalVec_knot hs.strictMono]
    ext r
    have hmem : globalIdxEquiv n m (0, 0, r) ∉ Set.range (ivpFreeIdx n m) :=
      not_mem_range_ivpFreeIdx_iff.mpr ((globalIdxEquiv_val_lt_iff 0 0 r).mpr ⟨rfl, rfl⟩)
    rw [← ofLp_globalIdxEquiv_zero, hoff _ hmem, ivpBoundaryVec_def, ofLp_globalIdxEquiv_zero,
      globalVecVal_packGlobalVec]; simp

section IVPDefs
variable {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
  (s : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))

/-- The $(2nm + n) \times (2nm + n)$ IVP Gram matrix removing the first $n$ rows and columns. -/
noncomputable def ivpGramMatrix : Matrix (Fin (2 * n * m + n)) (Fin (2 * n * m + n)) ℝ :=
  constrainedGramMatrix (ivpFreeIdx n m) A s
/-- Definitional formula for `ivpGramMatrix`. -/
theorem ivpGramMatrix_def : ivpGramMatrix A s = constrainedGramMatrix (ivpFreeIdx n m) A s := rfl

/-- The $(2nm + n)$-dimensional IVP load vector after substituting $x(a) = x_0$. -/
noncomputable def ivpLoadVec : EuclideanSpace ℝ (Fin (2 * n * m + n)) :=
  constrainedLoadVec (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀)
/-- Definitional formula for `ivpLoadVec`. -/
theorem ivpLoadVec_def :
    ivpLoadVec A q s x₀ = constrainedLoadVec (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) := rfl

/-- Optimal $(2nm + n)$-dimensional free-unknown vector for the linear ODE IVP. -/
noncomputable def ivpOptVec : EuclideanSpace ℝ (Fin (2 * n * m + n)) :=
  constrainedOptVec (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀)
/-- Definitional formula for `ivpOptVec`. -/
theorem ivpOptVec_def :
    ivpOptVec A q s x₀ = constrainedOptVec (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) := rfl

/-- Optimal $C^1$ piecewise-cubic Hermite spline minimizing `residualError` subject to
$x(a) = x_0$. -/
noncomputable def optimalIVPSpline (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  optimalConstrainedSpline (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) t
/-- Definitional formula for `optimalIVPSpline`. -/
theorem optimalIVPSpline_def (t : ℝ) : optimalIVPSpline A q s x₀ t =
    optimalConstrainedSpline (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) t := rfl

/-- $C^1$ Hermite cubic spline produced by `k` Conjugate Gradient steps on the IVP linear system. -/
noncomputable def ivpCGSpline (z₀ : EuclideanSpace ℝ (Fin (2 * n * m + n))) (k : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  constrainedCGSpline (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) z₀ k t
/-- Definitional formula for `ivpCGSpline`. -/
theorem ivpCGSpline_def (z₀ : EuclideanSpace ℝ (Fin (2 * n * m + n))) (k : ℕ) (t : ℝ) :
    ivpCGSpline A q s x₀ z₀ k t =
      constrainedCGSpline (ivpFreeIdx n m) A q s (ivpBoundaryVec m x₀) z₀ k t := rfl

end IVPDefs

section IVPTheorems
variable {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
  {s : Fin (m + 1) → ℝ} {a b : ℝ}

/-- **Unconditional positive definiteness of `ivpGramMatrix`**: for every dimension `n`, `0 < m`,
strict subdivision `s` of `[a, b]`, and continuous `A`, `ivpGramMatrix A s` is positive definite. -/
theorem posDef_ivpGramMatrix (hm : 0 < m) (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) : (ivpGramMatrix A s).PosDef := by
  rw [ivpGramMatrix_def, posDef_constrainedGramMatrix_iff hm hs hA]
  intro z hsol
  have hinit : hermiteSplineOfGlobalVec s (scatterFreeVec (ivpFreeIdx n m) z) a = 0 := by
    rw [show scatterFreeVec (ivpFreeIdx n m) z =
        liftBoundaryVec (ivpFreeIdx n m) (ivpBoundaryVec m (0 : EuclideanSpace ℝ (Fin n))) z by
      rw [ivpBoundaryVec_zero, liftBoundaryVec_zero_bc]]
    exact hermiteSplineOfGlobalVec_liftBoundaryVec_ivp_left hs 0 z
  have hzero_on := eqOn_zero_of_isLinearODESolutionOn_zero (hs.lt_of_pos hm) hA hsol hinit
  exact (scatterFreeVec_eq_zero_iff (ivpFreeIdx n m) z).mp
    ((hermiteSplineOfGlobalVec_eq_zero_on_Icc_iff hs hm).mp hzero_on)

/-- `optimalIVPSpline A q s x₀` belongs to `IsPiecewiseCubicSplineOn s a b`. -/
theorem isPiecewiseCubicSplineOn_optimalIVPSpline (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (hs : Order.IsStrictIntervalSubdivision s a b)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HermiteSpline.IsPiecewiseCubicSplineOn s a b (optimalIVPSpline A q s x₀) :=
  isPiecewiseCubicSplineOn_optimalConstrainedSpline (ivpFreeIdx n m) A q hs (ivpBoundaryVec m x₀)

/-- `optimalIVPSpline A q s x₀` satisfies the exact initial condition `u a = x₀`. -/
theorem optimalIVPSpline_init (hs : Order.IsStrictIntervalSubdivision s a b)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : optimalIVPSpline A q s x₀ a = x₀ :=
  hermiteSplineOfGlobalVec_liftBoundaryVec_ivp_left hs x₀ _

private lemma exists_lift_of_ivp_spline (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u)
    (hua : u a = x₀) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * n * m + n)),
      EqOn u (hermiteSplineOfGlobalVec s
        (liftBoundaryVec (ivpFreeIdx n m) (ivpBoundaryVec m x₀) z)) (Icc a b) := by
  obtain ⟨y, hy⟩ := exists_eqOn_hermiteSplineOfGlobalVec hm hs hu
  obtain ⟨z, rfl⟩ := (hermiteSplineOfGlobalVec_ivp_iff_exists_liftBoundaryVec hs x₀ y).mp
    ((hy (left_mem_Icc.mpr hs.isIntervalSubdivision.le)).symm.trans hua)
  exact ⟨z, hy⟩

/-- **Global IVP spline optimality** over all $C^1$ piecewise-cubic splines `u` on `s` (`0 < m`)
satisfying `u a = x₀`. -/
theorem residualError_optimalIVPSpline_le_of_isPiecewiseCubicSplineOn (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u)
    (hua : u a = x₀) :
    residualError A q a b (optimalIVPSpline A q s x₀) ≤ residualError A q a b u := by
  obtain ⟨z, hz⟩ := exists_lift_of_ivp_spline hm hs hu hua
  exact (constrained_spline_le_and_eq_iff hs hA hq (posDef_ivpGramMatrix hm hs hA)
    (ivpBoundaryVec m x₀) hz).1

/-- **Unique `IsLeast` characterization of `optimalIVPSpline`** among $C^1$ piecewise-cubic splines
`u` on `s` (`0 < m`) with `u a = x₀`. -/
theorem eqOn_optimalIVPSpline_iff_isLeast_residualError (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u)
    (hua : u a = x₀) :
    EqOn u (optimalIVPSpline A q s x₀) (Icc a b) ↔
      IsLeast (residualError A q a b ''
          {v | HermiteSpline.IsPiecewiseCubicSplineOn s a b v ∧ v a = x₀})
        (residualError A q a b u) :=
  eqOn_optimalConstrainedSpline_iff_isLeast_of_class (P := fun v ↦ v a = x₀)
    hs hA hq (posDef_ivpGramMatrix hm hs hA) (ivpBoundaryVec m x₀)
    (optimalIVPSpline_init hs A q x₀) (fun _ hv hva ↦ exists_lift_of_ivp_spline hm hs hv hva) hu hua

/-- **Exact cubic-spline IVP reproduction**: if `xExact` solves the IVP and lies in
`IsPiecewiseCubicSplineOn s a b`, `optimalIVPSpline` coincides with `xExact` on `[a, b]` with zero
residual and global errors. -/
theorem eqOn_optimalIVPSpline_of_exact_spline (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) {x₀ : EuclideanSpace ℝ (Fin n)}
    {xExact : ℝ → EuclideanSpace ℝ (Fin n)} (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hx0 : xExact a = x₀) (hsp : HermiteSpline.IsPiecewiseCubicSplineOn s a b xExact) :
    EqOn (optimalIVPSpline A q s x₀) xExact (Icc a b) ∧
      residualError A q a b (optimalIVPSpline A q s x₀) = 0 ∧
      globalError a b xExact (optimalIVPSpline A q s x₀) = 0 := by
  have hab : a < b := hs.lt_of_pos hm
  have hres_ex : residualError A q a b xExact = 0 :=
    (residualError_eq_zero_iff_isLinearODESolutionOn hab hA hq hxExact.contDiffOn).mpr hxExact
  obtain ⟨z, hz⟩ := exists_lift_of_ivp_spline hm hs hsp hx0
  obtain ⟨hle, hiff⟩ := constrained_spline_le_and_eq_iff hs hA hq (posDef_ivpGramMatrix hm hs hA)
    (ivpBoundaryVec m x₀) hz
  have hres_opt : residualError A q a b (optimalIVPSpline A q s x₀) = 0 :=
    le_antisymm (hle.trans_eq hres_ex) (residualError_nonneg A q a b _)
  have heq := hiff.mp (hres_ex.trans hres_opt.symm)
  exact ⟨heq.symm, hres_opt, (globalError_eq_zero_iff_eqOn hab hxExact.continuousOn
    (contDiffOn_optimalConstrainedSpline (ivpFreeIdx n m) A q hs
      (ivpBoundaryVec m x₀)).continuousOn).mpr heq⟩

/-- **Quantitative Grönwall $L^2$ global-error bound for `optimalIVPSpline`** (`0 < m`). -/
theorem globalError_optimalIVPSpline_le (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) {x₀ : EuclideanSpace ℝ (Fin n)}
    {xExact : ℝ → EuclideanSpace ℝ (Fin n)} (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hx0 : xExact a = x₀) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)‖ ≤ M) :
    globalError a b xExact (optimalIVPSpline A q s x₀) ≤
      (b - a) * Real.exp (M * (b - a)) * residualError A q a b (optimalIVPSpline A q s x₀) :=
  globalError_le_of_residualError (hs.lt_of_pos hm) hA hq hxExact
    (contDiffOn_optimalConstrainedSpline (ivpFreeIdx n m) A q hs (ivpBoundaryVec m x₀))
    ((optimalIVPSpline_init hs A q x₀).trans hx0.symm) hM0 hM

/-- **Exact finite termination of Conjugate Gradient for IVPs** (`2 * n * m + n ≤ k`). -/
theorem ivpCGSpline_eq_optimalIVPSpline_of_le (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin (2 * n * m + n))) {k : ℕ} (hk : 2 * n * m + n ≤ k) :
    ivpCGSpline A q s x₀ z₀ k = optimalIVPSpline A q s x₀ :=
  constrainedCGSpline_eq_optimalConstrainedSpline_of_le (posDef_ivpGramMatrix hm hs hA)
    q (ivpBoundaryVec m x₀) z₀ hk

/-- **Chebyshev $\kappa_2$ convergence rate for `ivpCGSpline`** (`0 < n`, `0 < m`). -/
theorem residualError_homogeneous_ivpCGSpline_sub_le_l2CondNumber (hn : 0 < n) (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b))
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin (2 * n * m + n))) (k : ℕ) :
    residualError A 0 a b
        (fun t ↦ ivpCGSpline A q s x₀ z₀ k t - optimalIVPSpline A q s x₀ t) ≤
      2 * ((Real.sqrt (ivpGramMatrix A s).l2CondNumber - 1) /
          (Real.sqrt (ivpGramMatrix A s).l2CondNumber + 1)) ^ k *
        residualError A 0 a b (fun t ↦ hermiteSplineOfGlobalVec s
            (liftBoundaryVec (ivpFreeIdx n m) (ivpBoundaryVec m x₀) z₀) t -
          optimalIVPSpline A q s x₀ t) :=
  residualError_homogeneous_constrainedCGSpline_sub_le_l2CondNumber hs hA
    (posDef_ivpGramMatrix hm hs hA) q (ivpBoundaryVec m x₀) z₀ k (by omega)

end IVPTheorems

end IVPElimination

/-! ### 4. Concrete RC Ladder Optimal IVP ($50 \times 50$) and Optimal BVP ($38 \times 38$) -/

section RCLadderIVP

/-- Optimal $C^1$ Hermite cubic spline solving the RC ladder IVP ($x(0) = 0$) on `s`. -/
noncomputable def rcOptimalIVPSpline {m : ℕ} (s : Fin (m + 1) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  optimalIVPSpline (fun _ ↦ rcStateMatrix) rcForcing s 0
/-- Definitional formula for `rcOptimalIVPSpline`. -/
theorem rcOptimalIVPSpline_def {m : ℕ} (s : Fin (m + 1) → ℝ) :
    rcOptimalIVPSpline s = optimalIVPSpline (fun _ ↦ rcStateMatrix) rcForcing s 0 := rfl

/-- $C^1$ Hermite cubic spline produced by `k` Conjugate Gradient steps on the RC ladder IVP. -/
noncomputable def rcIVPCGSpline {m : ℕ} (s : Fin (m + 1) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (2 * 2 * m + 2))) (k : ℕ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ivpCGSpline (fun _ ↦ rcStateMatrix) rcForcing s 0 z₀ k
/-- Definitional formula for `rcIVPCGSpline`. -/
theorem rcIVPCGSpline_def {m : ℕ} (s : Fin (m + 1) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (2 * 2 * m + 2))) (k : ℕ) :
    rcIVPCGSpline s z₀ k = ivpCGSpline (fun _ ↦ rcStateMatrix) rcForcing s 0 z₀ k := rfl

/-- On a $13$-knot ($m = 12$) subdivision with $n = 2$, the eliminated RC ladder IVP has $50$
unknowns. -/
theorem rcIVP_numUnknowns_twelve : 2 * 2 * 12 + 2 = 50 := rfl

/-- Symmetric positive definiteness of the RC ladder IVP Gram matrix on `[0, 2]` (`0 < m`). -/
theorem posDef_rcIVPGramMatrix {m : ℕ} {s : Fin (m + 1) → ℝ} (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s 0 2) :
    (ivpGramMatrix (fun _ ↦ rcStateMatrix) s).PosDef :=
  posDef_ivpGramMatrix hm hs continuousOn_const

/-- Initial condition `rcOptimalIVPSpline s 0 = 0` on any strict subdivision `s` of `[0, 2]`. -/
theorem rcOptimalIVPSpline_zero {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) : rcOptimalIVPSpline s 0 = 0 :=
  optimalIVPSpline_init hs (fun _ ↦ rcStateMatrix) rcForcing 0

/-- **Global spline optimality of `rcOptimalIVPSpline`** over all $C^1$ cubic splines on `s` with
`u 0 = 0`. -/
theorem residualError_rcOptimalIVPSpline_le_of_isPiecewiseCubicSplineOn {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 2)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u)
    (hu0 : u 0 = 0) :
    residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 (rcOptimalIVPSpline s) ≤
      residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u :=
  residualError_optimalIVPSpline_le_of_isPiecewiseCubicSplineOn
    (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs continuousOn_const
    continuous_rcForcing.continuousOn 0 hu hu0

/-- **Unique `IsLeast` characterization of `rcOptimalIVPSpline`** on `[0, 2]`. -/
theorem eqOn_rcOptimalIVPSpline_iff_isLeast_residualError {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u) (hu0 : u 0 = 0) :
    EqOn u (rcOptimalIVPSpline s) (Icc 0 2) ↔
      IsLeast (residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 ''
          {v | HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 v ∧ v 0 = 0})
        (residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u) :=
  eqOn_optimalIVPSpline_iff_isLeast_residualError
    (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs continuousOn_const
    continuous_rcForcing.continuousOn 0 hu hu0

/-- **Finite termination of Conjugate Gradient for the RC ladder IVP** (`2 * 2 * m + 2 ≤ k`). -/
theorem rcIVPCGSpline_eq_rcOptimalIVPSpline_of_le {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2)
    (z₀ : EuclideanSpace ℝ (Fin (2 * 2 * m + 2))) {k : ℕ} (hk : 2 * 2 * m + 2 ≤ k) :
    rcIVPCGSpline s z₀ k = rcOptimalIVPSpline s :=
  ivpCGSpline_eq_optimalIVPSpline_of_le (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs
    continuousOn_const rcForcing 0 z₀ hk

/-- **Chebyshev $\kappa_2$ convergence rate for `rcIVPCGSpline`** on `[0, 2]`. -/
theorem residualError_homogeneous_rcIVPCGSpline_sub_le_l2CondNumber {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2)
    (z₀ : EuclideanSpace ℝ (Fin (2 * 2 * m + 2))) (k : ℕ) :
    residualError (fun _ ↦ rcStateMatrix) 0 0 2
        (fun t ↦ rcIVPCGSpline s z₀ k t - rcOptimalIVPSpline s t) ≤
      2 * ((Real.sqrt (ivpGramMatrix (fun _ ↦ rcStateMatrix) s).l2CondNumber - 1) /
          (Real.sqrt (ivpGramMatrix (fun _ ↦ rcStateMatrix) s).l2CondNumber + 1)) ^ k *
        residualError (fun _ ↦ rcStateMatrix) 0 0 2 (fun t ↦ hermiteSplineOfGlobalVec s
            (liftBoundaryVec (ivpFreeIdx 2 m) (ivpBoundaryVec m 0) z₀) t -
          rcOptimalIVPSpline s t) :=
  residualError_homogeneous_ivpCGSpline_sub_le_l2CondNumber zero_lt_two
    (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs continuousOn_const rcForcing 0 z₀ k

/-- **Quantitative $L^2$ global-error bound for `rcOptimalIVPSpline`** against `rcExactIVPSolution`
on `[0, 2]`. -/
theorem globalError_rcExactIVPSolution_rcOptimalIVPSpline_le {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) :
    globalError 0 2 rcExactIVPSolution (rcOptimalIVPSpline s) ≤
      2 * Real.exp (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix‖) *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 (rcOptimalIVPSpline s) := by
  rw [rcOptimalIVPSpline_def]
  simpa only [sub_zero, mul_comm ‖Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix‖ 2] using
    globalError_optimalIVPSpline_le (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs
      continuousOn_const continuous_rcForcing.continuousOn isLinearODESolutionOn_rcExactIVPSolution
      rcExactIVPSolution_zero (norm_nonneg _) (fun _ _ ↦ le_rfl)

end RCLadderIVP

section RCLadderBVP

/-- Embedding of the $4m + 2$ free unknowns for the RC ladder BVP ($n = 2$), removing coordinate
`0` ($x_1(0) = 0$) and coordinate `4 * m + 1` ($x_2(t_m) = 1$). -/
def rcBVPFreeIdx (m : ℕ) : Fin (4 * m + 2) ↪ Fin (2 * 2 * (m + 1)) where
  toFun j := if j.val < 4 * m then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by omega⟩
  inj' j₁ j₂ h := by
    have hv := congrArg Fin.val h; dsimp only at hv
    by_cases h1 : j₁.val < 4 * m <;> by_cases h2 : j₂.val < 4 * m <;>
      simp [h1, h2] at hv <;> exact Fin.ext (by omega)
/-- Definitional formula for `rcBVPFreeIdx`. -/
theorem rcBVPFreeIdx_def (m : ℕ) :
    (rcBVPFreeIdx m : Fin (4 * m + 2) → Fin (2 * 2 * (m + 1))) =
      fun j ↦ if j.val < 4 * m then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by omega⟩ := rfl
@[simp, grind =] theorem rcBVPFreeIdx_apply (m : ℕ) (j : Fin (4 * m + 2)) :
    rcBVPFreeIdx m j =
      if j.val < 4 * m then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by omega⟩ := rfl

/-- A global coordinate `p` lies outside `Set.range (rcBVPFreeIdx m)` iff `p` is index `0`
(`globalIdxEquiv 2 m (0, 0, 0)`) or index `4 * m + 1` (`globalIdxEquiv 2 m (Fin.last m, 0, 1)`). -/
theorem not_mem_range_rcBVPFreeIdx_iff {m : ℕ} {p : Fin (2 * 2 * (m + 1))} :
    p ∉ Set.range (rcBVPFreeIdx m) ↔
      p = globalIdxEquiv 2 m (0, 0, 0) ∨ p = globalIdxEquiv 2 m (Fin.last m, 0, 1) := by
  have h0_val : (globalIdxEquiv 2 m (0, 0, 0)).val = 0 := by rw [globalIdxEquiv_apply]; simp
  have hlast_val : (globalIdxEquiv 2 m (Fin.last m, 0, 1)).val = 4 * m + 1 := by
    simp only [globalIdxEquiv_apply, Fin.val_last, Fin.val_zero, Fin.val_one]; ring
  refine ⟨fun hp ↦ ?_, fun hor ⟨j, hj⟩ ↦ ?_⟩
  · by_contra hne; push Not at hne
    have hp0 : p.val ≠ 0 := fun h ↦ hne.1 (Fin.ext (h.trans h0_val.symm))
    have hpl : p.val ≠ 4 * m + 1 := fun h ↦ hne.2 (Fin.ext (h.trans hlast_val.symm))
    have hp_lt := p.isLt
    by_cases hle : p.val ≤ 4 * m
    · refine hp ⟨⟨p.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [rcBVPFreeIdx_apply, show p.val - 1 < 4 * m by omega, ↓reduceIte]; omega
    · refine hp ⟨⟨p.val - 2, by omega⟩, Fin.ext ?_⟩
      simp only [rcBVPFreeIdx_apply, show ¬ p.val - 2 < 4 * m by omega, ↓reduceIte]; omega
  · have hv := congrArg Fin.val hj
    rcases hor with rfl | rfl <;> rw [rcBVPFreeIdx_apply] at hv
    · rw [h0_val] at hv
      by_cases hjlt : j.val < 4 * m <;> simp only [hjlt, ↓reduceIte] at hv <;> omega
    · rw [hlast_val] at hv
      by_cases hjlt : j.val < 4 * m <;> simp only [hjlt, ↓reduceIte] at hv <;> omega

/-- Global boundary vector for the RC ladder BVP placing $(0, 1)^T$ at `Fin.last m` and zeros
elsewhere. -/
noncomputable def rcBVPBoundaryVec (m : ℕ) : EuclideanSpace ℝ (Fin (2 * 2 * (m + 1))) :=
  packGlobalVec (fun k ↦ if k = Fin.last m then EuclideanSpace.single 1 1 else 0) 0
/-- Definitional formula for `rcBVPBoundaryVec`. -/
theorem rcBVPBoundaryVec_def (m : ℕ) : rcBVPBoundaryVec m =
    packGlobalVec (fun k ↦ if k = Fin.last m then EuclideanSpace.single 1 1 else 0) 0 := rfl

private lemma rcBVPBoundaryVec_apply_zero (m : ℕ) :
    (rcBVPBoundaryVec m).ofLp (globalIdxEquiv 2 m (0, 0, 0)) = 0 := by
  rw [rcBVPBoundaryVec_def, ofLp_globalIdxEquiv_zero, globalVecVal_packGlobalVec]
  split_ifs <;> simp

private lemma rcBVPBoundaryVec_apply_last_one (m : ℕ) :
    (rcBVPBoundaryVec m).ofLp (globalIdxEquiv 2 m (Fin.last m, 0, 1)) = 1 := by
  rw [rcBVPBoundaryVec_def, ofLp_globalIdxEquiv_zero, globalVecVal_packGlobalVec]; simp

/-- `rcBVPBoundaryVec m` vanishes on every free BVP coordinate `rcBVPFreeIdx m j`. -/
theorem rcBVPBoundaryVec_apply_rcBVPFreeIdx (m : ℕ) (j : Fin (4 * m + 2)) :
    (rcBVPBoundaryVec m).ofLp (rcBVPFreeIdx m j) = 0 := by
  obtain ⟨⟨k, d, r⟩, hp⟩ := (globalIdxEquiv 2 m).surjective (rcBVPFreeIdx m j)
  have hne : globalIdxEquiv 2 m (k, d, r) ≠ globalIdxEquiv 2 m (Fin.last m, 0, 1) :=
    fun heq ↦ (not_mem_range_rcBVPFreeIdx_iff.mpr (Or.inr heq)) ⟨j, hp.symm⟩
  rw [← hp, rcBVPBoundaryVec_def]
  rcases d with ⟨_ | _ | l, hl⟩
  · change (packGlobalVec (fun k ↦ if k = Fin.last m then EuclideanSpace.single 1 1 else 0) 0).ofLp
      (globalIdxEquiv 2 m (k, 0, r)) = 0
    rw [ofLp_globalIdxEquiv_zero, globalVecVal_packGlobalVec]
    by_cases hk : k = Fin.last m
    · subst hk; rcases r with ⟨_ | _ | lr, hlr⟩
      · simp
      · exact (hne rfl).elim
      · omega
    · simp [hk]
  · change (packGlobalVec (fun k ↦ if k = Fin.last m then EuclideanSpace.single 1 1 else 0) 0).ofLp
      (globalIdxEquiv 2 m (k, 1, r)) = 0
    rw [ofLp_globalIdxEquiv_one, globalVecDeriv_packGlobalVec, Pi.zero_apply, PiLp.zero_apply]
  · omega

/-- **Affine parameterization of RC ladder BVP Hermite splines** on `[a, b]` (`s` strict
subdivision): `(u a)_1 = 0` and `(u b)_2 = 1` iff `y` is lifted via `rcBVPBoundaryVec m`. -/
theorem hermiteSplineOfGlobalVec_rcBVP_iff_exists_liftBoundaryVec {m : ℕ} {a b : ℝ}
    {s : Fin (m + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s a b)
    (y : EuclideanSpace ℝ (Fin (2 * 2 * (m + 1)))) :
    ((hermiteSplineOfGlobalVec s y a).ofLp 0 = 0 ∧
        (hermiteSplineOfGlobalVec s y b).ofLp 1 = 1) ↔
      ∃ z : EuclideanSpace ℝ (Fin (4 * m + 2)),
        y = liftBoundaryVec (rcBVPFreeIdx m) (rcBVPBoundaryVec m) z := by
  rw [← mem_affineConstraint_iff_exists_liftBoundaryVec (rcBVPBoundaryVec_apply_rcBVPFreeIdx m) y]
  have h0 : (hermiteSplineOfGlobalVec s y a).ofLp 0 = y.ofLp (globalIdxEquiv 2 m (0, 0, 0)) := by
    rw [← hs.isIntervalSubdivision.apply_zero, hermiteSplineOfGlobalVec_knot hs.strictMono,
      ofLp_globalIdxEquiv_zero]
  have h2 : (hermiteSplineOfGlobalVec s y b).ofLp 1 =
      y.ofLp (globalIdxEquiv 2 m (Fin.last m, 0, 1)) := by
    rw [← hs.isIntervalSubdivision.apply_last, hermiteSplineOfGlobalVec_knot hs.strictMono,
      ofLp_globalIdxEquiv_zero]
  rw [h0, h2]
  refine ⟨fun ⟨hy0, hy2⟩ p hp ↦ ?_, fun hoff ↦ ⟨?_, ?_⟩⟩
  · rcases not_mem_range_rcBVPFreeIdx_iff.mp hp with rfl | rfl
    · rw [hy0, rcBVPBoundaryVec_apply_zero]
    · rw [hy2, rcBVPBoundaryVec_apply_last_one]
  · rw [hoff _ (not_mem_range_rcBVPFreeIdx_iff.mpr (Or.inl rfl)), rcBVPBoundaryVec_apply_zero]
  · rw [hoff _ (not_mem_range_rcBVPFreeIdx_iff.mpr (Or.inr rfl)), rcBVPBoundaryVec_apply_last_one]

/-- Eliminated $(4m + 2) \times (4m + 2)$ Gram matrix of the RC ladder BVP on `s`. -/
noncomputable def rcBVPGramMatrix {m : ℕ} (s : Fin (m + 1) → ℝ) :
    Matrix (Fin (4 * m + 2)) (Fin (4 * m + 2)) ℝ :=
  constrainedGramMatrix (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) s
/-- Definitional formula for `rcBVPGramMatrix`. -/
theorem rcBVPGramMatrix_def {m : ℕ} (s : Fin (m + 1) → ℝ) :
    rcBVPGramMatrix s = constrainedGramMatrix (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) s := rfl

/-- Eliminated $(4m + 2)$-dimensional load vector of the RC ladder BVP on `s`. -/
noncomputable def rcBVPLoadVec {m : ℕ} (s : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * m + 2)) :=
  constrainedLoadVec (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s (rcBVPBoundaryVec m)
/-- Definitional formula for `rcBVPLoadVec`. -/
theorem rcBVPLoadVec_def {m : ℕ} (s : Fin (m + 1) → ℝ) : rcBVPLoadVec s =
    constrainedLoadVec (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
      (rcBVPBoundaryVec m) := rfl

/-- Optimal $(4m + 2)$-dimensional free-unknown vector of the RC ladder BVP on `s`. -/
noncomputable def rcBVPOptVec {m : ℕ} (s : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * m + 2)) :=
  constrainedOptVec (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s (rcBVPBoundaryVec m)
/-- Definitional formula for `rcBVPOptVec`. -/
theorem rcBVPOptVec_def {m : ℕ} (s : Fin (m + 1) → ℝ) : rcBVPOptVec s =
    constrainedOptVec (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
      (rcBVPBoundaryVec m) := rfl

/-- Optimal $C^1$ Hermite cubic spline solving the RC ladder BVP ($x_1(0) = 0$, $x_2(2) = 1$) on
`s`. -/
noncomputable def rcOptimalBVPSpline {m : ℕ} (s : Fin (m + 1) → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  optimalConstrainedSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
    (rcBVPBoundaryVec m) t
/-- Definitional formula for `rcOptimalBVPSpline`. -/
theorem rcOptimalBVPSpline_def {m : ℕ} (s : Fin (m + 1) → ℝ) (t : ℝ) :
    rcOptimalBVPSpline s t =
      optimalConstrainedSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
        (rcBVPBoundaryVec m) t := rfl

/-- $C^1$ Hermite cubic spline produced by `k` Conjugate Gradient steps on the RC ladder BVP. -/
noncomputable def rcBVPCGSpline {m : ℕ} (s : Fin (m + 1) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (4 * m + 2))) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  constrainedCGSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
    (rcBVPBoundaryVec m) z₀ k t
/-- Definitional formula for `rcBVPCGSpline`. -/
theorem rcBVPCGSpline_def {m : ℕ} (s : Fin (m + 1) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (4 * m + 2))) (k : ℕ) (t : ℝ) :
    rcBVPCGSpline s z₀ k t =
      constrainedCGSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing s
        (rcBVPBoundaryVec m) z₀ k t := rfl

/-- On a $10$-knot ($m = 9$) subdivision with $n = 2$, the eliminated RC ladder BVP has $38$
unknowns. -/
theorem rcBVP_numUnknowns_nine : 4 * 9 + 2 = 38 := rfl

/-- **Positive definiteness of `rcBVPGramMatrix s`** on `[0, 2]` (`0 < m`). -/
theorem posDef_rcBVPGramMatrix {m : ℕ} {s : Fin (m + 1) → ℝ} (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s 0 2) : (rcBVPGramMatrix s).PosDef :=
  posDef_constrainedGramMatrix_of_const_isUnit (rcBVPFreeIdx m) hm hs isUnit_rcStateMatrix

/-- Left boundary condition `(rcOptimalBVPSpline s 0).ofLp 0 = 0` on `[0, 2]`. -/
theorem rcOptimalBVPSpline_bc_left {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) : (rcOptimalBVPSpline s 0).ofLp 0 = 0 :=
  ((hermiteSplineOfGlobalVec_rcBVP_iff_exists_liftBoundaryVec hs _).mpr ⟨_, rfl⟩).1

/-- Right boundary condition `(rcOptimalBVPSpline s 2).ofLp 1 = 1` on `[0, 2]`. -/
theorem rcOptimalBVPSpline_bc_right {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) : (rcOptimalBVPSpline s 2).ofLp 1 = 1 :=
  ((hermiteSplineOfGlobalVec_rcBVP_iff_exists_liftBoundaryVec hs _).mpr ⟨_, rfl⟩).2

private lemma exists_lift_of_rcBVP_spline {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u)
    (hbc0 : (u 0).ofLp 0 = 0) (hbc2 : (u 2).ofLp 1 = 1) :
    ∃ z : EuclideanSpace ℝ (Fin (4 * m + 2)),
      EqOn u (hermiteSplineOfGlobalVec s
        (liftBoundaryVec (rcBVPFreeIdx m) (rcBVPBoundaryVec m) z)) (Icc 0 2) := by
  obtain ⟨y, hy⟩ := exists_eqOn_hermiteSplineOfGlobalVec
    (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs hu
  obtain ⟨z, rfl⟩ := (hermiteSplineOfGlobalVec_rcBVP_iff_exists_liftBoundaryVec hs y).mp
    ⟨by rw [← hy ⟨le_rfl, zero_le_two⟩, hbc0], by rw [← hy ⟨zero_le_two, le_rfl⟩, hbc2]⟩
  exact ⟨z, hy⟩

/-- **Global BVP spline optimality of `rcOptimalBVPSpline`** over all $C^1$ cubic splines on `s`
satisfying `(u 0).ofLp 0 = 0` and `(u 2).ofLp 1 = 1`. -/
theorem residualError_rcOptimalBVPSpline_le_of_isPiecewiseCubicSplineOn {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 2)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u)
    (hbc0 : (u 0).ofLp 0 = 0) (hbc2 : (u 2).ofLp 1 = 1) :
    residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 (rcOptimalBVPSpline s) ≤
      residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u := by
  obtain ⟨z, hz⟩ := exists_lift_of_rcBVP_spline hs hu hbc0 hbc2
  exact (constrained_spline_le_and_eq_iff hs continuousOn_const continuous_rcForcing.continuousOn
    (posDef_rcBVPGramMatrix (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs)
    (rcBVPBoundaryVec m) hz).1

/-- **Unique `IsLeast` characterization of `rcOptimalBVPSpline`** on `[0, 2]`. -/
theorem eqOn_rcOptimalBVPSpline_iff_isLeast_residualError {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u)
    (hbc0 : (u 0).ofLp 0 = 0) (hbc2 : (u 2).ofLp 1 = 1) :
    EqOn u (rcOptimalBVPSpline s) (Icc 0 2) ↔
      IsLeast (residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 ''
          {v | HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 v ∧
            (v 0).ofLp 0 = 0 ∧ (v 2).ofLp 1 = 1})
        (residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u) :=
  eqOn_optimalConstrainedSpline_iff_isLeast_of_class
    (P := fun v ↦ (v 0).ofLp 0 = 0 ∧ (v 2).ofLp 1 = 1) hs continuousOn_const
    continuous_rcForcing.continuousOn
    (posDef_rcBVPGramMatrix (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs)
    (rcBVPBoundaryVec m) ⟨rcOptimalBVPSpline_bc_left hs, rcOptimalBVPSpline_bc_right hs⟩
    (fun _ hv ⟨hv0, hv2⟩ ↦ exists_lift_of_rcBVP_spline hs hv hv0 hv2) hu ⟨hbc0, hbc2⟩

/-- **Finite termination of Conjugate Gradient for the RC ladder BVP** (`4 * m + 2 ≤ k`). -/
theorem rcBVPCGSpline_eq_rcOptimalBVPSpline_of_le {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2)
    (z₀ : EuclideanSpace ℝ (Fin (4 * m + 2))) {k : ℕ} (hk : 4 * m + 2 ≤ k) :
    rcBVPCGSpline s z₀ k = rcOptimalBVPSpline s :=
  constrainedCGSpline_eq_optimalConstrainedSpline_of_le
    (posDef_rcBVPGramMatrix (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs)
    rcForcing (rcBVPBoundaryVec m) z₀ hk

/-- **Chebyshev $\kappa_2$ convergence rate for `rcBVPCGSpline`** on `[0, 2]`. -/
theorem residualError_homogeneous_rcBVPCGSpline_sub_le_l2CondNumber {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2)
    (z₀ : EuclideanSpace ℝ (Fin (4 * m + 2))) (k : ℕ) :
    residualError (fun _ ↦ rcStateMatrix) 0 0 2
        (fun t ↦ rcBVPCGSpline s z₀ k t - rcOptimalBVPSpline s t) ≤
      2 * ((Real.sqrt (rcBVPGramMatrix s).l2CondNumber - 1) /
          (Real.sqrt (rcBVPGramMatrix s).l2CondNumber + 1)) ^ k *
        residualError (fun _ ↦ rcStateMatrix) 0 0 2 (fun t ↦ hermiteSplineOfGlobalVec s
            (liftBoundaryVec (rcBVPFreeIdx m) (rcBVPBoundaryVec m) z₀) t -
          rcOptimalBVPSpline s t) :=
  residualError_homogeneous_constrainedCGSpline_sub_le_l2CondNumber hs continuousOn_const
    (posDef_rcBVPGramMatrix (hs.isIntervalSubdivision.pos_of_lt zero_lt_two) hs)
    rcForcing (rcBVPBoundaryVec m) z₀ k (by omega)

/-- **Quantitative initial-voltage stability bound for `rcOptimalBVPSpline`** on `[0, 2]`. -/
theorem abs_sub_rcInitialVoltageX2_rcOptimalBVPSpline_le {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) :
    |(rcOptimalBVPSpline s 0).ofLp 1 - rcInitialVoltageX2| ≤
      rcBVPInitErrorConst *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 (rcOptimalBVPSpline s) :=
  abs_sub_rcInitialVoltageX2_le_of_residualError
    (contDiffOn_optimalConstrainedSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing hs
      (rcBVPBoundaryVec m))
    (rcOptimalBVPSpline_bc_left hs) (rcOptimalBVPSpline_bc_right hs)

/-- **Quantitative $L^2$ global-error bound for `rcOptimalBVPSpline`** against `rcExactBVPSolution`
on `[0, 2]`. -/
theorem globalError_rcExactBVPSolution_rcOptimalBVPSpline_le {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 2) :
    globalError 0 2 rcExactBVPSolution (rcOptimalBVPSpline s) ≤
      rcBVPGlobalErrorConst *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 (rcOptimalBVPSpline s) :=
  globalError_rcExactBVPSolution_le_of_residualError
    (contDiffOn_optimalConstrainedSpline (rcBVPFreeIdx m) (fun _ ↦ rcStateMatrix) rcForcing hs
      (rcBVPBoundaryVec m))
    (rcOptimalBVPSpline_bc_left hs) (rcOptimalBVPSpline_bc_right hs)

/-- **Joint RC ladder benchmark theorem ($50 \times 50$ IVP on $13$ knots and $38 \times 38$ BVP on
$10$ knots)**: simultaneously instantiates positive definiteness, exact boundary conditions, global
$L^2$ residual optimality over $C^1$ piecewise-cubic splines, exact Conjugate Gradient termination
at $k = 50$ (IVP) and $k = 38$ (BVP), and quantitative initial-voltage and $L^2$ global-error
bounds on `rcIVPUniformMesh` and `rcBVPUniformMesh`. -/
theorem rcLadder_benchmark_ivp50_and_bvp38 :
    Fintype.card (Fin (2 * 2 * 12 + 2)) = 50 ∧
    (ivpGramMatrix (fun _ ↦ rcStateMatrix) rcIVPUniformMesh).PosDef ∧
    rcOptimalIVPSpline rcIVPUniformMesh 0 = 0 ∧
    (∀ z₀, rcIVPCGSpline rcIVPUniformMesh z₀ 50 = rcOptimalIVPSpline rcIVPUniformMesh) ∧
    (∀ u, HermiteSpline.IsPiecewiseCubicSplineOn rcIVPUniformMesh 0 2 u → u 0 = 0 →
      residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2
          (rcOptimalIVPSpline rcIVPUniformMesh) ≤
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u) ∧
    globalError 0 2 rcExactIVPSolution (rcOptimalIVPSpline rcIVPUniformMesh) ≤
      2 * Real.exp (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix‖) *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2
          (rcOptimalIVPSpline rcIVPUniformMesh) ∧
    Fintype.card (Fin (4 * 9 + 2)) = 38 ∧
    (rcBVPGramMatrix rcBVPUniformMesh).PosDef ∧
    (rcOptimalBVPSpline rcBVPUniformMesh 0).ofLp 0 = 0 ∧
    (rcOptimalBVPSpline rcBVPUniformMesh 2).ofLp 1 = 1 ∧
    (∀ z₀, rcBVPCGSpline rcBVPUniformMesh z₀ 38 = rcOptimalBVPSpline rcBVPUniformMesh) ∧
    (∀ u, HermiteSpline.IsPiecewiseCubicSplineOn rcBVPUniformMesh 0 2 u →
      (u 0).ofLp 0 = 0 → (u 2).ofLp 1 = 1 →
      residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2
          (rcOptimalBVPSpline rcBVPUniformMesh) ≤
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 u) ∧
    |(rcOptimalBVPSpline rcBVPUniformMesh 0).ofLp 1 - rcInitialVoltageX2| ≤
      rcBVPInitErrorConst *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2
          (rcOptimalBVPSpline rcBVPUniformMesh) ∧
    globalError 0 2 rcExactBVPSolution (rcOptimalBVPSpline rcBVPUniformMesh) ≤
      rcBVPGlobalErrorConst *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2
          (rcOptimalBVPSpline rcBVPUniformMesh) := by
  have hsIVP := isStrictIntervalSubdivision_rcIVPUniformMesh
  have hsBVP := isStrictIntervalSubdivision_rcBVPUniformMesh
  exact ⟨Fintype.card_fin 50, posDef_rcIVPGramMatrix (by decide) hsIVP,
    rcOptimalIVPSpline_zero hsIVP,
    fun z₀ ↦ rcIVPCGSpline_eq_rcOptimalIVPSpline_of_le hsIVP z₀ le_rfl,
    fun _ hu hu0 ↦ residualError_rcOptimalIVPSpline_le_of_isPiecewiseCubicSplineOn hsIVP hu hu0,
    globalError_rcExactIVPSolution_rcOptimalIVPSpline_le hsIVP,
    Fintype.card_fin 38, posDef_rcBVPGramMatrix (by decide) hsBVP,
    rcOptimalBVPSpline_bc_left hsBVP, rcOptimalBVPSpline_bc_right hsBVP,
    fun z₀ ↦ rcBVPCGSpline_eq_rcOptimalBVPSpline_of_le hsBVP z₀ le_rfl,
    fun _ hu h0 h2 ↦
      residualError_rcOptimalBVPSpline_le_of_isPiecewiseCubicSplineOn hsBVP hu h0 h2,
    abs_sub_rcInitialVoltageX2_rcOptimalBVPSpline_le hsBVP,
    globalError_rcExactBVPSolution_rcOptimalBVPSpline_le hsBVP⟩

end RCLadderBVP

end Papers.arxiv_1805_01085
