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

public import PaperLib.NumericalAnalysis.Interpolation.GlobalHermiteSpline
public import Papers.arxiv_1805_01085.ElementMatrices

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Hermite Spline Assembly, Block-Tridiagonal Structure, and Residual Quadratic Form

Global assembly of the $L^2$ linear ODE residual minimization functional over $C^1$ piecewise-cubic
Hermite splines on $\mathbb{R}^n$, proved under standard Lean axioms:

1. **Global Hermite spline bridge on `EuclideanSpace ℝ (Fin n)`**: `hermiteSplineOfGlobalVec`
   mapping a global nodal vector $y \in \mathbb{R}^{2n(m+1)}$ to its $C^1$ Hermite cubic spline,
   existence and uniqueness (`exists_hermiteCubicSpline_euclidean`,
   `eqOn_hermiteCubicSpline_euclidean`), and witnesses for statement discrepancies in the printed
   spline and element-load formulas.
2. **Global Gram matrix $\bm{F}$, global load vector $\bm{B}$, and block-overlapping sparsity**:
   element restriction matrices `elemScatterMatrix`, global assembly `globalGramMatrix` and
   `globalLoadVec`, inner-product decompositions, block-tridiagonal vanishing outside adjacent
   knots, off-diagonal coupling blocks, boundary blocks, and interior-knot `"+"` overlapping sums.
3. **Global quadratic residual identity and spectral positivity**: exact global quadratic form
   identities (`residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic`,
   `residualErrorSq_hermiteCubicSpline_eq_quadratic`,
   `residualErrorSq_hermiteSplineOfGlobalVec_eq_dotProduct`), symmetry and positive
   semidefiniteness of `globalGramMatrix`, exact criterion `posDef_globalGramMatrix_iff` via
   absence of nonzero homogeneous spline ODE solutions, positive definiteness for invertible
   constant state matrices (`posDef_globalGramMatrix_of_const_isUnit`), and unconstrained
   singular/nilpotent counterexamples (`not_posDef_globalGramMatrix_zero`,
   `exists_nonzero_const_not_posDef_globalGramMatrix`).

## Main declarations

- `Papers.arxiv_1805_01085.hermiteSplineOfGlobalVec`,
  `hermiteSplineOfGlobalVec_def`, `hermiteSplineOfGlobalVec_packGlobalVec`,
  `hermiteSplineOfGlobalVec_zero`, `hermiteSplineOfGlobalVec_add`, `hermiteSplineOfGlobalVec_sub`,
  `hermiteSplineOfGlobalVec_smul`, `contDiff_hermiteSplineOfGlobalVec`,
  `contDiffOn_hermiteSplineOfGlobalVec_Icc`, `isPiecewiseCubicSplineOn_hermiteSplineOfGlobalVec`,
  `hermiteSplineOfGlobalVec_knot`, `deriv_hermiteSplineOfGlobalVec_knot`,
  `derivWithin_hermiteSplineOfGlobalVec_Icc_knot`, `hermiteSplineOfGlobalVec_eq_piece`,
  `hermiteSplineOfGlobalVec_eq_zero_on_Icc_iff`, `eqOn_hermiteCubicSpline_euclidean`,
  `exists_hermiteCubicSpline_euclidean`.
- `Papers.arxiv_1805_01085.exists_distinct_hermiteSplines_matching_init_knots`,
  `exists_shifted_hermiteFormula_ne_knot`, `exists_nonSymm_untransposed_elemLoad_quadratic_ne`.
- `Papers.arxiv_1805_01085.elemScatterMatrix`, `elemScatterMatrix_def`,
  `elemScatterMatrix_apply`, `elemScatterMatrix_mulVec`, `elemScatterMatrix_toEuclideanLin`,
  `globalGramMatrix`, `globalGramMatrix_def`, `globalLoadVec`, `globalLoadVec_def`,
  `globalLoadVec_zero`, `inner_globalGramMatrix_eq_sum`, `inner_globalLoadVec_eq_sum`.
- `Papers.arxiv_1805_01085.globalGramMatrix_eq_zero_of_nonadjacent`,
  `globalGramMatrix_upper_adjacent`, `globalGramMatrix_lower_adjacent`,
  `globalGramMatrix_left_endpoint`, `globalLoadVec_left_endpoint`,
  `globalGramMatrix_right_endpoint`, `globalLoadVec_right_endpoint`,
  `globalGramMatrix_interior_overlap`, `globalLoadVec_interior_overlap`.
- `Papers.arxiv_1805_01085.residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic`,
  `residualErrorSq_hermiteCubicSpline_eq_quadratic`,
  `residualErrorSq_hermiteSplineOfGlobalVec_eq_dotProduct`,
  `inner_globalGramMatrix_eq_residualErrorSq`, `isSymm_globalGramMatrix`,
  `isHermitian_globalGramMatrix`, `posSemidef_globalGramMatrix`, `posDef_globalGramMatrix_iff`,
  `posDef_globalGramMatrix_of_const_isUnit`, `not_posDef_globalGramMatrix_zero`,
  `exists_nonzero_const_not_posDef_globalGramMatrix`.

## Source correspondence

Formalizes Section 2.1 and the global assembly half of Section 3 of Wenqiang Yang, Wenyuan Wu, and
Robert M. Corless, *SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by
Conjugate Gradient Method*, `arXiv:1805.01085v2`:
- Section 2.1, Theorem 1: `hermiteSplineOfGlobalVec`,
  `exists_hermiteCubicSpline_euclidean`, `eqOn_hermiteCubicSpline_euclidean`.
- Section 3, Figure 1: `elemScatterMatrix`, `globalGramMatrix`,
  `globalLoadVec`, `globalGramMatrix_eq_zero_of_nonadjacent`, `globalGramMatrix_upper_adjacent`,
  `globalGramMatrix_lower_adjacent`, `globalGramMatrix_left_endpoint`,
  `globalLoadVec_left_endpoint`, `globalGramMatrix_right_endpoint`, `globalLoadVec_right_endpoint`,
  `globalGramMatrix_interior_overlap`, `globalLoadVec_interior_overlap`.
- Section 3, Eq. (6) and positivity of $\bm{F}$:
  `residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic`,
  `residualErrorSq_hermiteCubicSpline_eq_quadratic`,
  `residualErrorSq_hermiteSplineOfGlobalVec_eq_dotProduct`, `isSymm_globalGramMatrix`,
  `posSemidef_globalGramMatrix`, `posDef_globalGramMatrix_iff`,
  `posDef_globalGramMatrix_of_const_isUnit`.

## Formalization Notes

Several minor statement discrepancies in `Refine_5.17.tex` are repaired in the main theorems and
witnessed explicitly:
1. **Section 2.1, Theorem 1**:
   - The nodal interpolation quantifier $i = 0, \dots, m - 1$ omits the right endpoint $i = m$.
     Requiring all knots $k \in \{0, \dots, m\}$ (`Fin (m + 1)`) yields uniqueness on $[t_0, t_m]$
     (`eqOn_hermiteCubicSpline_euclidean`), whereas omitting $i = m$ admits distinct $C^1$ cubic
     splines on $[0, 2]$ (`exists_distinct_hermiteSplines_matching_init_knots`). Also $0 < m$
     suffices in place of $m \ge 2$.
   - On $[t_i, t_{i+1}]$, the cell formula is printed with shifted nodal subscripts
     $x_{i-1}, x'_{i-1}, x_i, x'_i$ instead of $x_i, x'_i, x_{i+1}, x'_{i+1}$ (used later in
     Section 3). On $[t_1, t_2] = [1, 2]$ at $\tau = 0$, the printed formula evaluates to $x_0$
     rather than $x_1$ (`exists_shifted_hermiteFormula_ne_knot`).
2. **Section 3, element load vector $\bm{B}_i$ and Eq. (6)**:
   - Eq. (5) stacks $1 \times n$ rows $\bm{q}^T \bm{a}_i, \dots, \bm{q}^T \bm{d}_i$ while treating
     $\bm{B}_i$ as a $4n$-dimensional column vector in $\bm{B}_i^T \bm{y}_i$. The column-vector
     representation requires blockwise transposes $\bm{a}_i^T \bm{q}, \dots, \bm{d}_i^T \bm{q}$;
     omitting those transposes alters the quadratic residual value for non-symmetric $\bm{A}$
     (`exists_nonSymm_untransposed_elemLoad_quadratic_ne`).
   - Line 192 writes $-2 \bm{q}_i^T \bm{B}_i \bm{y}_i$ for $-2 \bm{B}_i^T \bm{y}_i$, and Eq. (6)
     writes $-2 \bm{B}^T \bm{y}_i$ with a stray subscript $i$ for the global linear term
     $-2 \bm{B}^T \bm{y}$ (`residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic`).
3. **Section 3, line 198 (positive definiteness of unconstrained $\bm{F}$)**:
   - Before eliminating the $n$ rows and columns fixed by initial or boundary conditions (line
     204), the unconstrained $2n(m+1) \times 2n(m+1)$ matrix $\bm{F}$ is symmetric positive
     semidefinite (`posSemidef_globalGramMatrix`) and is positive definite if and only if
     $\bm{x}' = \bm{A}(t)\bm{x}$ admits no nonzero $C^1$ cubic spline solution on $[t_0, t_m]$
     (`posDef_globalGramMatrix_iff`). Invertible constant matrices $\bm{A}_0$ make unconstrained
     $\bm{F}$ positive definite (`posDef_globalGramMatrix_of_const_isUnit`), whereas $\bm{A} = 0$
     and nonzero nilpotent constant matrices such as $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
     admit nonzero polynomial spline solutions and hence a nontrivial kernel
     (`not_posDef_globalGramMatrix_zero`, `exists_nonzero_const_not_posDef_globalGramMatrix`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_1805_01085

/-! ### 1. Global Hermite Cubic Spline Bridge and Discrepancy Witnesses -/

section BridgeAPI
variable {n m : ℕ}

/-- Evaluates the $C^1$ piecewise-cubic Hermite spline on `EuclideanSpace ℝ (Fin n)` associated
with knot sequence `s` and packed $2n(m+1)$-dimensional global nodal vector `y`. -/
noncomputable def hermiteSplineOfGlobalVec (s : Fin (m + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  HermiteSpline.hermiteCubicSpline s (globalVecVal y) (globalVecDeriv y) t

section BridgeAlgebra
variable (s : Fin (m + 1) → ℝ) (c : ℝ) (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
  (y y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (t : ℝ)

/-- Definitional formula for `hermiteSplineOfGlobalVec`. -/
theorem hermiteSplineOfGlobalVec_def : hermiteSplineOfGlobalVec s y t =
    HermiteSpline.hermiteCubicSpline s (globalVecVal y) (globalVecDeriv y) t := rfl

@[simp, grind =] theorem hermiteSplineOfGlobalVec_packGlobalVec :
    hermiteSplineOfGlobalVec s (packGlobalVec x dx) t =
      HermiteSpline.hermiteCubicSpline s x dx t := by
  rw [hermiteSplineOfGlobalVec_def, funext (globalVecVal_packGlobalVec x dx),
    funext (globalVecDeriv_packGlobalVec x dx)]

@[simp, grind =] theorem hermiteSplineOfGlobalVec_zero :
    hermiteSplineOfGlobalVec s (0 : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) t = 0 := by
  rw [← packGlobalVec_zero, hermiteSplineOfGlobalVec_packGlobalVec,
    HermiteSpline.hermiteCubicSpline_zero]

/-- Pointwise additivity of `hermiteSplineOfGlobalVec` in `y`. -/
theorem hermiteSplineOfGlobalVec_add :
    hermiteSplineOfGlobalVec s (y₁ + y₂) t =
      hermiteSplineOfGlobalVec s y₁ t + hermiteSplineOfGlobalVec s y₂ t := by
  rw [hermiteSplineOfGlobalVec_def,
    show globalVecVal (y₁ + y₂) = globalVecVal y₁ + globalVecVal y₂ from
      funext (globalVecVal_add y₁ y₂),
    show globalVecDeriv (y₁ + y₂) = globalVecDeriv y₁ + globalVecDeriv y₂ from
      funext (globalVecDeriv_add y₁ y₂), HermiteSpline.hermiteCubicSpline_add]; rfl

/-- Pointwise subtraction preservation of `hermiteSplineOfGlobalVec` in `y`. -/
theorem hermiteSplineOfGlobalVec_sub :
    hermiteSplineOfGlobalVec s (y₁ - y₂) t =
      hermiteSplineOfGlobalVec s y₁ t - hermiteSplineOfGlobalVec s y₂ t := by
  rw [hermiteSplineOfGlobalVec_def,
    show globalVecVal (y₁ - y₂) = globalVecVal y₁ - globalVecVal y₂ from
      funext (globalVecVal_sub y₁ y₂),
    show globalVecDeriv (y₁ - y₂) = globalVecDeriv y₁ - globalVecDeriv y₂ from
      funext (globalVecDeriv_sub y₁ y₂), HermiteSpline.hermiteCubicSpline_sub]; rfl

/-- Real scalar homogeneity of `hermiteSplineOfGlobalVec` in `y`. -/
theorem hermiteSplineOfGlobalVec_smul :
    hermiteSplineOfGlobalVec s (c • y) t = c • hermiteSplineOfGlobalVec s y t := by
  rw [hermiteSplineOfGlobalVec_def,
    show globalVecVal (c • y) = c • globalVecVal y from funext fun k ↦ globalVecVal_smul y k c,
    show globalVecDeriv (c • y) = c • globalVecDeriv y from
      funext fun k ↦ globalVecDeriv_smul y k c, HermiteSpline.hermiteCubicSpline_smul]; rfl
end BridgeAlgebra

section BridgeCalculus
variable {s : Fin (m + 1) → ℝ} {a b : ℝ}

/-- Global $C^1$ regularity of `hermiteSplineOfGlobalVec s y` for strictly monotone knots `s`. -/
theorem contDiff_hermiteSplineOfGlobalVec (hs : StrictMono s)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ContDiff ℝ 1 (hermiteSplineOfGlobalVec s y) :=
  HermiteSpline.contDiff_hermiteCubicSpline hs (globalVecVal y) (globalVecDeriv y)

/-- Relative $C^1$ regularity of `hermiteSplineOfGlobalVec s y` on `Icc a b`. -/
theorem contDiffOn_hermiteSplineOfGlobalVec_Icc (hs : StrictMono s)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (a b : ℝ) :
    ContDiffOn ℝ 1 (hermiteSplineOfGlobalVec s y) (Icc a b) :=
  HermiteSpline.contDiffOn_hermiteCubicSpline_Icc hs (globalVecVal y) (globalVecDeriv y) a b

/-- `hermiteSplineOfGlobalVec s y` belongs to `IsPiecewiseCubicSplineOn s a b`. -/
theorem isPiecewiseCubicSplineOn_hermiteSplineOfGlobalVec
    (hs : Order.IsStrictIntervalSubdivision s a b)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    HermiteSpline.IsPiecewiseCubicSplineOn s a b (hermiteSplineOfGlobalVec s y) :=
  HermiteSpline.isPiecewiseCubicSplineOn_hermiteCubicSpline hs (globalVecVal y) (globalVecDeriv y)

/-- Nodal value interpolation of `hermiteSplineOfGlobalVec s y` at `s k`. -/
theorem hermiteSplineOfGlobalVec_knot (hs : StrictMono s)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    hermiteSplineOfGlobalVec s y (s k) = globalVecVal y k :=
  HermiteSpline.hermiteCubicSpline_knot hs (globalVecVal y) (globalVecDeriv y) k

/-- Nodal global derivative interpolation of `hermiteSplineOfGlobalVec s y` at `s k`. -/
theorem deriv_hermiteSplineOfGlobalVec_knot (hs : StrictMono s)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    deriv (hermiteSplineOfGlobalVec s y) (s k) = globalVecDeriv y k :=
  HermiteSpline.deriv_hermiteCubicSpline_knot hs (globalVecVal y) (globalVecDeriv y) k

/-- Nodal relative derivative interpolation on `Icc a b` (`0 < m`) at `s k`. -/
theorem derivWithin_hermiteSplineOfGlobalVec_Icc_knot
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    derivWithin (hermiteSplineOfGlobalVec s y) (Icc a b) (s k) = globalVecDeriv y k :=
  HermiteSpline.derivWithin_hermiteCubicSpline_Icc_knot hs hm (globalVecVal y) (globalVecDeriv y) k

/-- Cellwise representation of `hermiteSplineOfGlobalVec s y` on `[s i.castSucc, s i.succ]`. -/
theorem hermiteSplineOfGlobalVec_eq_piece (hs : StrictMono s)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (i : Fin m) {t : ℝ}
    (ht : t ∈ Icc (s i.castSucc) (s i.succ)) :
    hermiteSplineOfGlobalVec s y t = HermiteSpline.hermiteCubicPiece (s i.castSucc) (s i.succ)
      (globalVecVal y i.castSucc) (globalVecDeriv y i.castSucc)
      (globalVecVal y i.succ) (globalVecDeriv y i.succ) t :=
  HermiteSpline.hermiteCubicSpline_eq_piece hs (globalVecVal y) (globalVecDeriv y) i ht

/-- On a strict interval subdivision `s` of `[a, b]` (`0 < m`), `hermiteSplineOfGlobalVec s y`
vanishes identically on `[a, b]` if and only if `y = 0`. -/
theorem hermiteSplineOfGlobalVec_eq_zero_on_Icc_iff
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    {y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))} :
    (∀ t ∈ Icc a b, hermiteSplineOfGlobalVec s y t = 0) ↔ y = 0 := by
  refine (HermiteSpline.hermiteCubicSpline_eq_zero_on_Icc_iff hs hm
    (x := globalVecVal y) (dx := globalVecDeriv y)).trans ?_
  rw [← packGlobalVec_eq_zero_iff, packGlobalVec_globalVecVal_deriv]

/-- **Uniqueness of Euclidean $C^1$ Hermite cubic splines on `[a, b]`**: any $C^1$ piecewise-cubic
spline `u` on `s` (`0 < m`) matching `(x k, dx k)` at all `k : Fin (m + 1)` agrees on `Icc a b`
with `HermiteSpline.hermiteCubicSpline s x dx`. -/
theorem eqOn_hermiteCubicSpline_euclidean (hs : Order.IsStrictIntervalSubdivision s a b)
    (hm : 0 < m) (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : HermiteSpline.IsPiecewiseCubicSplineOn s a b u)
    (hinterp : ∀ k : Fin (m + 1), u (s k) = x k ∧ derivWithin u (Icc a b) (s k) = dx k) :
    EqOn u (HermiteSpline.hermiteCubicSpline s x dx) (Icc a b) :=
  HermiteSpline.eqOn_hermiteCubicSpline_of_isPiecewiseCubicSplineOn hs hm hu
    (fun k ↦ (hinterp k).1) (fun k ↦ (hinterp k).2)

/-- **Existence, cellwise basis representation, and uniqueness of Euclidean $C^1$ Hermite cubic
splines** on any strict subdivision `s : Fin (m + 1) → ℝ` of `[a, b]` with `0 < m`. -/
theorem exists_hermiteCubicSpline_euclidean (hs : Order.IsStrictIntervalSubdivision s a b)
    (hm : 0 < m) (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
      HermiteSpline.IsPiecewiseCubicSplineOn s a b u ∧ ContDiffOn ℝ 1 u (Icc a b) ∧
      (∀ k : Fin (m + 1), u (s k) = x k ∧ derivWithin u (Icc a b) (s k) = dx k) ∧
      (∀ (i : Fin m), ∀ t ∈ Icc (s i.castSucc) (s i.succ),
        u t = HermiteSpline.hermiteCubicPiece (s i.castSucc) (s i.succ)
          (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) t ∧
        u t = let h := s i.succ - s i.castSucc; let τ := (t - s i.castSucc) / h
          NumericalAnalysis.hermiteH00 τ • x i.castSucc +
            (h * NumericalAnalysis.hermiteH10 τ) • dx i.castSucc +
            NumericalAnalysis.hermiteH01 τ • x i.succ +
            (h * NumericalAnalysis.hermiteH11 τ) • dx i.succ) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin n), HermiteSpline.IsPiecewiseCubicSplineOn s a b v →
        (∀ k : Fin (m + 1), v (s k) = x k ∧ derivWithin v (Icc a b) (s k) = dx k) →
        EqOn v u (Icc a b) := by
  refine ⟨HermiteSpline.hermiteCubicSpline s x dx,
    HermiteSpline.isPiecewiseCubicSplineOn_hermiteCubicSpline hs x dx,
    HermiteSpline.contDiffOn_hermiteCubicSpline_Icc hs.strictMono x dx a b,
    fun k ↦ ⟨HermiteSpline.hermiteCubicSpline_knot hs.strictMono x dx k,
      HermiteSpline.derivWithin_hermiteCubicSpline_Icc_knot hs hm x dx k⟩, fun i t ht ↦ ?_,
    fun v hv hinterp ↦ eqOn_hermiteCubicSpline_euclidean hs hm x dx hv hinterp⟩
  have hpiece := HermiteSpline.hermiteCubicSpline_eq_piece hs.strictMono x dx i ht
  exact ⟨hpiece, hpiece.trans (HermiteSpline.hermiteCubicPiece_def _ _ _ _ _ _ t)⟩
end BridgeCalculus
end BridgeAPI

/-- **Right-endpoint omission counterexample on `EuclideanSpace ℝ (Fin 2)`**: on `![0, 1, 2]`,
prescribing values and slopes only at `i.castSucc` (`i : Fin 2`) fails to determine the $C^1$ cubic
spline uniquely on `[0, 2]`. -/
theorem exists_distinct_hermiteSplines_matching_init_knots :
    ∃ (s : Fin (2 + 1) → ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
      Order.IsStrictIntervalSubdivision s 0 2 ∧
      HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u₁ ∧
      HermiteSpline.IsPiecewiseCubicSplineOn s 0 2 u₂ ∧
      (∀ i : Fin 2, u₁ (s i.castSucc) = u₂ (s i.castSucc) ∧
        derivWithin u₁ (Icc 0 2) (s i.castSucc) = derivWithin u₂ (Icc 0 2) (s i.castSucc)) ∧
      ¬ EqOn u₁ u₂ (Icc 0 2) := by
  let s : Fin (2 + 1) → ℝ := ![0, 1, 2]; let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, 0, e₀]
  let dx : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, 0, 0]
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) := HermiteSpline.hermiteCubicSpline s x dx
  have hs := HermiteSpline.isStrictIntervalSubdivision_zero_one_two
  refine ⟨s, u₁, 0, hs, HermiteSpline.isPiecewiseCubicSplineOn_hermiteCubicSpline hs x dx,
    HermiteSpline.IsPiecewiseCubicSplineOn.zero s 0 2, fun i ↦ ?_, fun heq ↦ ?_⟩
  · have hx0 : x i.castSucc = 0 := by fin_cases i <;> rfl
    have hdx0 : dx i.castSucc = 0 := by fin_cases i <;> rfl
    dsimp only [u₁, s]
    exact ⟨by rw [HermiteSpline.hermiteCubicSpline_knot hs.strictMono x dx i.castSucc, hx0]; rfl,
      by rw [HermiteSpline.derivWithin_hermiteCubicSpline_Icc_knot hs (by decide) x dx i.castSucc,
        hdx0, derivWithin_zero, Pi.zero_apply]⟩
  · have h2 : u₁ (s 2) = 0 := heq (hs.isIntervalSubdivision.mem_Icc 2)
    dsimp only [u₁, s] at h2; rw [HermiteSpline.hermiteCubicSpline_knot hs.strictMono x dx 2] at h2
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h2
    norm_num [x, e₀] at hcoord

/-- **Shifted cell-subscript discrepancy witness on `EuclideanSpace ℝ (Fin 2)`**: on `![0, 1, 2]`
and the second cell `[1, 2]`, evaluating the shifted-subscript combination
$\alpha_0(0) x_0 + h_1 \alpha_1(0) x'_0 + \beta_0(0) x_1 + h_1 \beta_1(0) x'_1$ at $\tau = 0$
yields $x_0$ rather than the knot value $x_1$. -/
theorem exists_shifted_hermiteFormula_ne_knot :
    ∃ x dx : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Order.IsStrictIntervalSubdivision ![(0 : ℝ), 1, 2] 0 2 ∧
      HermiteSpline.hermiteCubicSpline ![(0 : ℝ), 1, 2] x dx (![(0 : ℝ), 1, 2] 1) = x 1 ∧
      NumericalAnalysis.hermiteH00 0 • x 0 +
          (![(0 : ℝ), 1, 2] 2 - ![(0 : ℝ), 1, 2] 1) • NumericalAnalysis.hermiteH10 0 • dx 0 +
          NumericalAnalysis.hermiteH01 0 • x 1 +
          (![(0 : ℝ), 1, 2] 2 - ![(0 : ℝ), 1, 2] 1) •
            NumericalAnalysis.hermiteH11 0 • dx 1 ≠ x 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, 0]
  have hs := HermiteSpline.isStrictIntervalSubdivision_zero_one_two
  refine ⟨x, 0, hs, HermiteSpline.hermiteCubicSpline_knot hs.strictMono x 0 1, fun h ↦ ?_⟩
  simp only [NumericalAnalysis.hermiteH00_zero, NumericalAnalysis.hermiteH10_zero,
    NumericalAnalysis.hermiteH01_zero, NumericalAnalysis.hermiteH11_zero,
    zero_smul, smul_zero, one_smul, add_zero] at h
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  norm_num [x, e₀] at hcoord

/-- **Untransposed element-load discrepancy witness**: for $n = 2$ on `[0, 1]`, there exist a
non-symmetric constant matrix $A_0$, smooth forcing $q$, and nodal data `(xi, dxi, xip1, dxip1)`
such that omitting the blockwise transpose on $[a_i, b_i, c_i, d_i]$ in the element load vector
alters the quadratic residual expression away from `residualErrorSq`. -/
theorem exists_nonSymm_untransposed_elemLoad_quadratic_ne :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
      (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin 2)),
      ¬ A₀.IsSymm ∧ ContDiff ℝ ⊤ q ∧
      let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
      let yi := packElemVec xi dxi xip1 dxip1
      let bUntrans : Fin (4 * 2) → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1,
        (![elemMatA A 0 1 t, elemMatB A 0 1 t, elemMatC A 0 1 t, elemMatD A 0 1 t]
          ((elemIdxEquiv 2).symm p).1 *ᵥ (q t).ofLp) ((elemIdxEquiv 2).symm p).2
      yi.ofLp ⬝ᵥ (elemGramMatrix A 0 1 *ᵥ yi.ofLp) - 2 * (bUntrans ⬝ᵥ yi.ofLp) +
          (∫ t in (0 : ℝ)..1, ⟪q t, q t⟫_ℝ) ≠
        residualErrorSq A q 0 1 (HermiteSpline.hermiteCubicPiece 0 1 xi dxi xip1 dxip1) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨A₀, q, xi, 0, 0, 0, fun hsym ↦ ?_, contDiff_const, ?_⟩
  · have h01 := congrFun (congrFun hsym.eq 1) 0; norm_num [A₀] at h01
  · intro A yi bUntrans hquad
    have htrue := residualErrorSq_hermiteCubicPiece_eq_dotProduct (A := A) (q := q)
      zero_lt_one continuousOn_const continuousOn_const xi 0 0 0
    have hqq : (∫ t in (0 : ℝ)..1, ⟪q t, q t⟫_ℝ) = ∫ t in (0 : ℝ)..1, (q t).ofLp ⬝ᵥ (q t).ofLp :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [htrue, hqq] at hquad
    have hdot_eq : bUntrans ⬝ᵥ yi.ofLp = (elemLoadVec A q 0 1).ofLp ⬝ᵥ yi.ofLp := by linarith
    have hyi_eval : ∀ v : Fin (4 * 2) → ℝ, v ⬝ᵥ yi.ofLp = v (elemIdxEquiv 2 (0, 1)) := fun v ↦ by
      simp only [dotProduct]
      rw [← (elemIdxEquiv 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [yi, packElemVec_def, xi]
    rw [hyi_eval, hyi_eval, elemLoadVec_block] at hdot_eq; dsimp only [bUntrans] at hdot_eq
    rw [Equiv.symm_apply_apply] at hdot_eq; simp only [Matrix.cons_val_zero] at hdot_eq
    have huntrans : (∫ t in (0 : ℝ)..1, (elemMatA A 0 1 t *ᵥ (q t).ofLp) 1) = 0 := by
      have h0 : ∀ t : ℝ, (elemMatA A 0 1 t *ᵥ (q t).ofLp) 1 = 0 := fun t ↦ by
        rw [elemMatA_def]; simp [A, A₀, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [h0]
    have htrans_pt : ∀ t : ℝ, ((elemMatA A 0 1 t)ᵀ *ᵥ (q t).ofLp) 1 =
        -NumericalAnalysis.hermiteH00 t := fun t ↦ by
      rw [elemMatA_def]; simp [A, A₀, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hftc : (∫ t in (0 : ℝ)..1, -NumericalAnalysis.hermiteH00 t) = -(1 / 2 : ℝ) := by
      let F : ℝ → ℝ := fun t ↦ -(t ^ 4 / 2 - t ^ 3 + t)
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (-NumericalAnalysis.hermiteH00 t) t :=
        fun t _ ↦ by
        rw [NumericalAnalysis.hermiteH00_apply]
        exact (((((hasDerivAt_pow 4 t).div_const 2).sub (hasDerivAt_pow 3 t)).add
          (hasDerivAt_id' t)).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((NumericalAnalysis.contDiff_hermiteH00 0).continuous.neg.intervalIntegrable 0 1)]
      norm_num [F]
    rw [huntrans, show (∫ t in (0 : ℝ)..1, ((elemMatA A 0 1 t)ᵀ *ᵥ (q t).ofLp) 1) =
      ∫ t in (0 : ℝ)..1, -NumericalAnalysis.hermiteH00 t from
        intervalIntegral.integral_congr fun t _ ↦ htrans_pt t, hftc] at hdot_eq
    norm_num at hdot_eq

/-! ### 2. Global Matrix `globalGramMatrix`, Load Vector `globalLoadVec`, and Block Sparsity -/

/-- Boolean element-to-global coordinate restriction matrix $S_i \in \mathbb{R}^{4n \times 2n(m+1)}$
extracting the $4n$ local degrees of freedom of element `i : Fin m` from a global vector. -/
def elemScatterMatrix (n : ℕ) {m : ℕ} (i : Fin m) :
    Matrix (Fin (4 * n)) (Fin (2 * n * (m + 1))) ℝ :=
  fun p P ↦ if elemToGlobalIdx n i p = P then 1 else 0

/-- Definitional formula for `elemScatterMatrix`. -/
theorem elemScatterMatrix_def (n : ℕ) {m : ℕ} (i : Fin m) :
    elemScatterMatrix n i = fun p P ↦ if elemToGlobalIdx n i p = P then 1 else 0 := rfl

@[simp, grind =] theorem elemScatterMatrix_apply (n : ℕ) {m : ℕ} (i : Fin m) (p : Fin (4 * n))
    (P : Fin (2 * n * (m + 1))) :
    elemScatterMatrix n i p P = if elemToGlobalIdx n i p = P then 1 else 0 := rfl

@[simp, grind =] theorem elemScatterMatrix_mulVec (n : ℕ) {m : ℕ} (i : Fin m)
    (v : Fin (2 * n * (m + 1)) → ℝ) :
    elemScatterMatrix n i *ᵥ v = fun p ↦ v (elemToGlobalIdx n i p) := by
  ext p; simp only [Matrix.mulVec, dotProduct, elemScatterMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action of `(elemScatterMatrix n i).toEuclideanLin` on `y` equals `extractElemVec y i`. -/
@[simp, grind =] theorem elemScatterMatrix_toEuclideanLin (n : ℕ) {m : ℕ} (i : Fin m)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    (elemScatterMatrix n i).toEuclideanLin y = extractElemVec y i := by
  ext p; simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, extractElemVec_def]

section AssembledOperators
variable {n m : ℕ}

section AssemblyDefs
variable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
  (s : Fin (m + 1) → ℝ)

/-- Assembled $2n(m+1) \times 2n(m+1)$ global Gram matrix $F = \sum_{i=0}^{m-1} S_i^T F_i S_i$. -/
noncomputable def globalGramMatrix :
    Matrix (Fin (2 * n * (m + 1))) (Fin (2 * n * (m + 1))) ℝ :=
  ∑ i : Fin m,
    (elemScatterMatrix n i)ᵀ * elemGramMatrix A (s i.castSucc) (s i.succ) * elemScatterMatrix n i

/-- Definitional formula for `globalGramMatrix`. -/
theorem globalGramMatrix_def : globalGramMatrix A s = ∑ i : Fin m, (elemScatterMatrix n i)ᵀ *
    elemGramMatrix A (s i.castSucc) (s i.succ) * elemScatterMatrix n i := rfl

/-- Assembled $2n(m+1)$-dimensional global load vector $B = \sum_{i=0}^{m-1} S_i^T B_i$. -/
noncomputable def globalLoadVec : EuclideanSpace ℝ (Fin (2 * n * (m + 1))) :=
  ∑ i : Fin m,
    ((elemScatterMatrix n i)ᵀ).toEuclideanLin (elemLoadVec A q (s i.castSucc) (s i.succ))

/-- Definitional formula for `globalLoadVec`. -/
theorem globalLoadVec_def : globalLoadVec A q s = ∑ i : Fin m,
    ((elemScatterMatrix n i)ᵀ).toEuclideanLin (elemLoadVec A q (s i.castSucc) (s i.succ)) := rfl

@[simp, grind =] theorem globalLoadVec_zero : globalLoadVec A 0 s = 0 := by simp [globalLoadVec_def]
end AssemblyDefs

private lemma inner_transpose_elemScatterMatrix (i : Fin m) (w : EuclideanSpace ℝ (Fin (4 * n)))
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ⟪((elemScatterMatrix n i)ᵀ).toEuclideanLin w, y⟫_ℝ = ⟪w, extractElemVec y i⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, extractElemVec_def,
    WithLp.ofLp_toLp]
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, elemScatterMatrix_mulVec, dotProduct_comm]

private lemma inner_conj_elemScatterMatrix (i : Fin m) (G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ⟪y₁, ((elemScatterMatrix n i)ᵀ * G * elemScatterMatrix n i).toEuclideanLin y₂⟫_ℝ =
      ⟪extractElemVec y₁ i, G.toEuclideanLin (extractElemVec y₂ i)⟫_ℝ := by
  have hmul : ((elemScatterMatrix n i)ᵀ * G * elemScatterMatrix n i).toEuclideanLin y₂ =
      ((elemScatterMatrix n i)ᵀ).toEuclideanLin
        (G.toEuclideanLin ((elemScatterMatrix n i).toEuclideanLin y₂)) := by
    ext P; simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [hmul, elemScatterMatrix_toEuclideanLin, real_inner_comm,
    inner_transpose_elemScatterMatrix, real_inner_comm]

/-- Bilinear form of `globalGramMatrix` decomposes as the sum of element Gram bilinear forms. -/
theorem inner_globalGramMatrix_eq_sum (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ⟪y₁, (globalGramMatrix A s).toEuclideanLin y₂⟫_ℝ = ∑ i : Fin m, ⟪extractElemVec y₁ i,
      (elemGramMatrix A (s i.castSucc) (s i.succ)).toEuclideanLin (extractElemVec y₂ i)⟫_ℝ := by
  rw [globalGramMatrix_def, map_sum, LinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    inner_conj_elemScatterMatrix i (elemGramMatrix A (s i.castSucc) (s i.succ)) y₁ y₂

/-- Inner product with `globalLoadVec` decomposes as the sum of element load inner products. -/
theorem inner_globalLoadVec_eq_sum (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (s : Fin (m + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ⟪globalLoadVec A q s, y⟫_ℝ =
      ∑ i : Fin m, ⟪elemLoadVec A q (s i.castSucc) (s i.succ), extractElemVec y i⟫_ℝ := by
  rw [globalLoadVec_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦
    inner_transpose_elemScatterMatrix i (elemLoadVec A q (s i.castSucc) (s i.succ)) y

private lemma ofLp_sum_apply {N : ℕ} {ι : Type*} (u : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin N)) (P : Fin N) :
    (∑ i ∈ u, f i).ofLp P = ∑ i ∈ u, (f i).ofLp P := by
  induction u using Finset.cons_induction <;> simp [*]

private lemma elemToGlobalIdx_castSucc (i : Fin m) (d : Fin 2) (r : Fin n) :
    elemToGlobalIdx n i (elemIdxEquiv n (⟨d.val, by omega⟩, r)) =
      globalIdxEquiv n m (i.castSucc, d, r) := by
  ext; simp only [elemToGlobalIdx_apply, elemIdxEquiv_apply, globalIdxEquiv_apply,
    Fin.val_castSucc]; ring

private lemma elemToGlobalIdx_succ (i : Fin m) (d : Fin 2) (r : Fin n) :
    elemToGlobalIdx n i (elemIdxEquiv n (⟨2 + d.val, by omega⟩, r)) =
      globalIdxEquiv n m (i.succ, d, r) := by
  ext; simp only [elemToGlobalIdx_apply, elemIdxEquiv_apply, globalIdxEquiv_apply,
    Fin.val_succ]; ring

private lemma eq_or_succ_of_elemToGlobalIdx_eq {i : Fin m} {p : Fin (4 * n)} {k : Fin (m + 1)}
    {d : Fin 2} {r : Fin n} (h : elemToGlobalIdx n i p = globalIdxEquiv n m (k, d, r)) :
    k.val = i.val ∨ k.val = i.val + 1 := by
  have hv : 2 * i.val * n + p.val = (2 * k.val + d.val) * n + r.val := by
    simpa only [elemToGlobalIdx_apply, globalIdxEquiv_apply] using congrArg Fin.val h
  have hp := p.isLt; have hd := d.isLt; have hr := r.isLt
  have hlo : i.val ≤ k.val := by by_contra hlt; nlinarith
  have hhi : k.val ≤ i.val + 1 := by by_contra hgt; nlinarith
  omega

private lemma scatter_gram_of_eq (i : Fin m) (G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ)
    {p q : Fin (4 * n)} {P Q : Fin (2 * n * (m + 1))}
    (hp : elemToGlobalIdx n i p = P) (hq : elemToGlobalIdx n i q = Q) :
    ((elemScatterMatrix n i)ᵀ * G * elemScatterMatrix n i) P Q = G p q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemScatterMatrix_apply, ← hp, ← hq,
    EmbeddingLike.apply_eq_iff_eq, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma scatter_gram_eq_zero_left (i : Fin m) (G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ)
    {P Q : Fin (2 * n * (m + 1))} (hP : ∀ p, elemToGlobalIdx n i p ≠ P) :
    ((elemScatterMatrix n i)ᵀ * G * elemScatterMatrix n i) P Q = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemScatterMatrix_apply, hP, ↓reduceIte,
    zero_mul, Finset.sum_const_zero]

private lemma scatter_gram_eq_zero_right (i : Fin m) (G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ)
    {P Q : Fin (2 * n * (m + 1))} (hQ : ∀ q, elemToGlobalIdx n i q ≠ Q) :
    ((elemScatterMatrix n i)ᵀ * G * elemScatterMatrix n i) P Q = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemScatterMatrix_apply, hQ, ↓reduceIte,
    mul_zero, Finset.sum_const_zero]

private lemma scatter_load_of_eq (i : Fin m) (w : EuclideanSpace ℝ (Fin (4 * n)))
    {p : Fin (4 * n)} {P : Fin (2 * n * (m + 1))} (hp : elemToGlobalIdx n i p = P) :
    (((elemScatterMatrix n i)ᵀ).toEuclideanLin w).ofLp P = w.ofLp p := by
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, elemScatterMatrix_apply, ← hp, EmbeddingLike.apply_eq_iff_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma scatter_load_eq_zero (i : Fin m) (w : EuclideanSpace ℝ (Fin (4 * n)))
    {P : Fin (2 * n * (m + 1))} (hP : ∀ p, elemToGlobalIdx n i p ≠ P) :
    (((elemScatterMatrix n i)ᵀ).toEuclideanLin w).ofLp P = 0 := by
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, elemScatterMatrix_apply, hP, ↓reduceIte, zero_mul,
    Finset.sum_const_zero]

/-- **Block-tridiagonal sparsity of `globalGramMatrix`**: all $2n \times 2n$ nodal coupling blocks
between non-adjacent knots (`|k - l| ≥ 2`) vanish identically. -/
theorem globalGramMatrix_eq_zero_of_nonadjacent (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin (m + 1) → ℝ) {k l : Fin (m + 1)} (hkl : k.val + 1 < l.val ∨ l.val + 1 < k.val)
    (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (k, d₁, r₁)) (globalIdxEquiv n m (l, d₂, r₂)) = 0 := by
  rw [globalGramMatrix_def, Matrix.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hk : ∃ p, elemToGlobalIdx n i p = globalIdxEquiv n m (k, d₁, r₁)
  · obtain ⟨p, hp⟩ := hk; have hik := eq_or_succ_of_elemToGlobalIdx_eq hp
    refine scatter_gram_eq_zero_right i _ fun q hq ↦ ?_
    have hil := eq_or_succ_of_elemToGlobalIdx_eq hq; omega
  · push Not at hk; exact scatter_gram_eq_zero_left i _ hk

/-- **Upper-adjacent off-diagonal block of `globalGramMatrix`**: coupling between knot `i.castSucc`
and knot `i.succ` equals the top-right $2n \times 2n$ block of element `i`. -/
theorem globalGramMatrix_upper_adjacent (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ)
    (i : Fin m) (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (i.castSucc, d₁, r₁))
      (globalIdxEquiv n m (i.succ, d₂, r₂)) =
      elemGramMatrix A (s i.castSucc) (s i.succ) (elemIdxEquiv n (⟨d₁.val, by omega⟩, r₁))
        (elemIdxEquiv n (⟨2 + d₂.val, by omega⟩, r₂)) := by
  rw [globalGramMatrix_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · exact scatter_gram_of_eq i _ (elemToGlobalIdx_castSucc i d₁ r₁) (elemToGlobalIdx_succ i d₂ r₂)
  · intro j _ hji; have hjv : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    by_cases hk : ∃ p, elemToGlobalIdx n j p = globalIdxEquiv n m (i.castSucc, d₁, r₁)
    · obtain ⟨p, hp⟩ := hk; have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp
      refine scatter_gram_eq_zero_right j _ fun q hq ↦ ?_
      have hjl := eq_or_succ_of_elemToGlobalIdx_eq hq
      simp only [Fin.val_castSucc, Fin.val_succ] at hjk hjl; omega
    · push Not at hk; exact scatter_gram_eq_zero_left j _ hk
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Lower-adjacent off-diagonal block of `globalGramMatrix`**: coupling between knot `i.succ` and
knot `i.castSucc` equals the bottom-left $2n \times 2n$ block of element `i`. -/
theorem globalGramMatrix_lower_adjacent (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ)
    (i : Fin m) (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (i.succ, d₁, r₁))
      (globalIdxEquiv n m (i.castSucc, d₂, r₂)) =
      elemGramMatrix A (s i.castSucc) (s i.succ) (elemIdxEquiv n (⟨2 + d₁.val, by omega⟩, r₁))
        (elemIdxEquiv n (⟨d₂.val, by omega⟩, r₂)) := by
  rw [globalGramMatrix_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · exact scatter_gram_of_eq i _ (elemToGlobalIdx_succ i d₁ r₁) (elemToGlobalIdx_castSucc i d₂ r₂)
  · intro j _ hji; have hjv : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    by_cases hk : ∃ p, elemToGlobalIdx n j p = globalIdxEquiv n m (i.succ, d₁, r₁)
    · obtain ⟨p, hp⟩ := hk; have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp
      refine scatter_gram_eq_zero_right j _ fun q hq ↦ ?_
      have hjl := eq_or_succ_of_elemToGlobalIdx_eq hq
      simp only [Fin.val_castSucc, Fin.val_succ] at hjk hjl; omega
    · push Not at hk; exact scatter_gram_eq_zero_left j _ hk
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Left-endpoint diagonal block of `globalGramMatrix`**: at knot `0` (`0 < m`), the diagonal
$2n \times 2n$ block equals the top-left block of element `0`. -/
theorem globalGramMatrix_left_endpoint (hm : 0 < m) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin (m + 1) → ℝ) (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (0, d₁, r₁)) (globalIdxEquiv n m (0, d₂, r₂)) =
      elemGramMatrix A (s (⟨0, hm⟩ : Fin m).castSucc) (s (⟨0, hm⟩ : Fin m).succ)
        (elemIdxEquiv n (⟨d₁.val, by omega⟩, r₁)) (elemIdxEquiv n (⟨d₂.val, by omega⟩, r₂)) := by
  let i₀ : Fin m := ⟨0, hm⟩; have hc0 : i₀.castSucc = 0 := rfl
  rw [globalGramMatrix_def, Matrix.sum_apply, Finset.sum_eq_single i₀]
  · exact scatter_gram_of_eq i₀ _ (hc0 ▸ elemToGlobalIdx_castSucc i₀ d₁ r₁)
      (hc0 ▸ elemToGlobalIdx_castSucc i₀ d₂ r₂)
  · intro j _ hj; have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    refine scatter_gram_eq_zero_left j _ fun p hp ↦ ?_
    have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp; simp only [Fin.val_zero] at hjk; omega
  · intro hi; exact (hi (Finset.mem_univ i₀)).elim

/-- **Left-endpoint block of `globalLoadVec`**: at knot `0` (`0 < m`), the load block equals the
top $2n$-block of element `0`. -/
theorem globalLoadVec_left_endpoint (hm : 0 < m) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (s : Fin (m + 1) → ℝ) (d : Fin 2) (r : Fin n) :
    (globalLoadVec A q s).ofLp (globalIdxEquiv n m (0, d, r)) =
      (elemLoadVec A q (s (⟨0, hm⟩ : Fin m).castSucc) (s (⟨0, hm⟩ : Fin m).succ)).ofLp
        (elemIdxEquiv n (⟨d.val, by omega⟩, r)) := by
  let i₀ : Fin m := ⟨0, hm⟩; have hc0 : i₀.castSucc = 0 := rfl
  rw [globalLoadVec_def, ofLp_sum_apply, Finset.sum_eq_single i₀]
  · exact scatter_load_of_eq i₀ _ (hc0 ▸ elemToGlobalIdx_castSucc i₀ d r)
  · intro j _ hj; have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    refine scatter_load_eq_zero j _ fun p hp ↦ ?_
    have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp; simp only [Fin.val_zero] at hjk; omega
  · intro hi; exact (hi (Finset.mem_univ i₀)).elim

/-- **Right-endpoint diagonal block of `globalGramMatrix`**: at `Fin.last m` (`0 < m`), the
diagonal $2n \times 2n$ block equals the bottom-right block of the last element `m - 1`. -/
theorem globalGramMatrix_right_endpoint (hm : 0 < m) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin (m + 1) → ℝ) (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (Fin.last m, d₁, r₁))
      (globalIdxEquiv n m (Fin.last m, d₂, r₂)) =
      elemGramMatrix A (s (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castSucc)
        (s (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ)
        (elemIdxEquiv n (⟨2 + d₁.val, by omega⟩, r₁))
        (elemIdxEquiv n (⟨2 + d₂.val, by omega⟩, r₂)) := by
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hslast : iLast.succ = Fin.last m := Fin.ext (by simp [iLast]; omega)
  rw [globalGramMatrix_def, Matrix.sum_apply, Finset.sum_eq_single iLast]
  · exact scatter_gram_of_eq iLast _ (hslast ▸ elemToGlobalIdx_succ iLast d₁ r₁)
      (hslast ▸ elemToGlobalIdx_succ iLast d₂ r₂)
  · intro j _ hj; have hjv : j.val ≠ m - 1 := fun h ↦ hj (Fin.ext h)
    refine scatter_gram_eq_zero_left j _ fun p hp ↦ ?_
    have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp; have hlt := j.isLt
    simp only [Fin.val_last] at hjk; omega
  · intro hi; exact (hi (Finset.mem_univ iLast)).elim

/-- **Right-endpoint block of `globalLoadVec`**: at `Fin.last m` (`0 < m`), the load block equals
the bottom $2n$-block of the last element `m - 1`. -/
theorem globalLoadVec_right_endpoint (hm : 0 < m) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (s : Fin (m + 1) → ℝ) (d : Fin 2) (r : Fin n) :
    (globalLoadVec A q s).ofLp (globalIdxEquiv n m (Fin.last m, d, r)) =
      (elemLoadVec A q (s (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castSucc)
        (s (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ)).ofLp
        (elemIdxEquiv n (⟨2 + d.val, by omega⟩, r)) := by
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hslast : iLast.succ = Fin.last m := Fin.ext (by simp [iLast]; omega)
  rw [globalLoadVec_def, ofLp_sum_apply, Finset.sum_eq_single iLast]
  · exact scatter_load_of_eq iLast _ (hslast ▸ elemToGlobalIdx_succ iLast d r)
  · intro j _ hj; have hjv : j.val ≠ m - 1 := fun h ↦ hj (Fin.ext h)
    refine scatter_load_eq_zero j _ fun p hp ↦ ?_
    have hjk := eq_or_succ_of_elemToGlobalIdx_eq hp; have hlt := j.isLt
    simp only [Fin.val_last] at hjk; omega
  · intro hi; exact (hi (Finset.mem_univ iLast)).elim

/-- **Interior-knot overlapping `"+"` diagonal block of `globalGramMatrix`**: at any interior knot
`i.succ` (`i.val + 1 < m`), the diagonal $2n \times 2n$ block is the sum of the bottom-right block
of element `i` and the top-left block of element `i + 1`. -/
theorem globalGramMatrix_interior_overlap (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ)
    (i : Fin m) (hi : i.val + 1 < m) (d₁ d₂ : Fin 2) (r₁ r₂ : Fin n) :
    globalGramMatrix A s (globalIdxEquiv n m (i.succ, d₁, r₁))
      (globalIdxEquiv n m (i.succ, d₂, r₂)) =
      elemGramMatrix A (s i.castSucc) (s i.succ)
        (elemIdxEquiv n (⟨2 + d₁.val, by omega⟩, r₁))
        (elemIdxEquiv n (⟨2 + d₂.val, by omega⟩, r₂)) +
      elemGramMatrix A (s (⟨i.val + 1, hi⟩ : Fin m).castSucc) (s (⟨i.val + 1, hi⟩ : Fin m).succ)
        (elemIdxEquiv n (⟨d₁.val, by omega⟩, r₁))
        (elemIdxEquiv n (⟨d₂.val, by omega⟩, r₂)) := by
  let j : Fin m := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j] at hv; omega
  have hjc : j.castSucc = i.succ := Fin.ext rfl
  rw [globalGramMatrix_def, Matrix.sum_apply, Fintype.sum_eq_add i j hij]
  · rw [scatter_gram_of_eq i _ (elemToGlobalIdx_succ i d₁ r₁) (elemToGlobalIdx_succ i d₂ r₂),
      scatter_gram_of_eq j _ (hjc ▸ elemToGlobalIdx_castSucc j d₁ r₁)
        (hjc ▸ elemToGlobalIdx_castSucc j d₂ r₂)]
  · rintro l ⟨hli, hlj⟩
    have hliv : l.val ≠ i.val := fun h ↦ hli (Fin.ext h)
    have hljv : l.val ≠ i.val + 1 := fun h ↦ hlj (Fin.ext h)
    refine scatter_gram_eq_zero_left l _ fun p hp ↦ ?_
    have hlk := eq_or_succ_of_elemToGlobalIdx_eq hp; simp only [Fin.val_succ] at hlk; omega

/-- **Interior-knot overlapping `"+"` block of `globalLoadVec`**: at any interior knot `i.succ`
(`i.val + 1 < m`), the load block is the sum of the bottom $2n$-block of element `i` and the top
$2n$-block of element `i + 1`. -/
theorem globalLoadVec_interior_overlap (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (s : Fin (m + 1) → ℝ) (i : Fin m) (hi : i.val + 1 < m)
    (d : Fin 2) (r : Fin n) :
    (globalLoadVec A q s).ofLp (globalIdxEquiv n m (i.succ, d, r)) =
      (elemLoadVec A q (s i.castSucc) (s i.succ)).ofLp
        (elemIdxEquiv n (⟨2 + d.val, by omega⟩, r)) +
      (elemLoadVec A q (s (⟨i.val + 1, hi⟩ : Fin m).castSucc)
        (s (⟨i.val + 1, hi⟩ : Fin m).succ)).ofLp (elemIdxEquiv n (⟨d.val, by omega⟩, r)) := by
  let j : Fin m := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j] at hv; omega
  have hjc : j.castSucc = i.succ := Fin.ext rfl
  rw [globalLoadVec_def, ofLp_sum_apply, Fintype.sum_eq_add i j hij]
  · rw [scatter_load_of_eq i _ (elemToGlobalIdx_succ i d r),
      scatter_load_of_eq j _ (hjc ▸ elemToGlobalIdx_castSucc j d r)]
  · rintro l ⟨hli, hlj⟩
    have hliv : l.val ≠ i.val := fun h ↦ hli (Fin.ext h)
    have hljv : l.val ≠ i.val + 1 := fun h ↦ hlj (Fin.ext h)
    refine scatter_load_eq_zero l _ fun p hp ↦ ?_
    have hlk := eq_or_succ_of_elemToGlobalIdx_eq hp; simp only [Fin.val_succ] at hlk; omega

end AssembledOperators

/-! ### 3. Global Quadratic Residual Identity, Symmetry, and Spectral Positivity -/

section QuadraticAndSpectral
variable {n m : ℕ}

private lemma extractElemVec_eq_packElemVec
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (i : Fin m) :
    extractElemVec y i = packElemVec (globalVecVal y i.castSucc) (globalVecDeriv y i.castSucc)
      (globalVecVal y i.succ) (globalVecDeriv y i.succ) := by
  conv_lhs => rw [← packGlobalVec_globalVecVal_deriv y]
  exact extractElemVec_packGlobalVec (globalVecVal y) (globalVecDeriv y) i

private lemma residualErrorSq_congr_eqOn {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q u v : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (heq : EqOn u v (Icc t₀ t₁)) :
    residualErrorSq A q t₀ t₁ u = residualErrorSq A q t₀ t₁ v := by
  rw [residualErrorSq_def, residualErrorSq_def]
  refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
  rw [uIcc_of_le ht] at ht_mem
  have hres : odeResidual A q t₀ t₁ u t = odeResidual A q t₀ t₁ v t := by
    rw [odeResidual_def, odeResidual_def, heq ht_mem, derivWithin_congr heq (heq ht_mem)]
  rw [hres]

private lemma residualErrorSq_zero_curve (q : ℝ → EuclideanSpace ℝ (Fin n)) (c d : ℝ) :
    residualErrorSq (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) q c d 0 = ∫ t in c..d, ⟪q t, q t⟫_ℝ := by
  rw [residualErrorSq_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [odeResidual_def]; simp

/-- **Exact global quadratic residual identity** (`hermiteSplineOfGlobalVec` inner-product form)
over any strict interval subdivision `s` of `[a, b]`. -/
theorem residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    residualErrorSq A q a b (hermiteSplineOfGlobalVec s y) =
      ⟪y, (globalGramMatrix A s).toEuclideanLin y⟫_ℝ - 2 * ⟪globalLoadVec A q s, y⟫_ℝ +
        ∫ t in a..b, ⟪q t, q t⟫_ℝ := by
  rw [residualErrorSq_eq_sum_subintervals hs hA hq
    (contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono y a b)]
  have hcell : ∀ i : Fin m,
      residualErrorSq A q (s i.castSucc) (s i.succ) (hermiteSplineOfGlobalVec s y) =
        ⟪extractElemVec y i,
          (elemGramMatrix A (s i.castSucc) (s i.succ)).toEuclideanLin (extractElemVec y i)⟫_ℝ -
        2 * ⟪elemLoadVec A q (s i.castSucc) (s i.succ), extractElemVec y i⟫_ℝ +
        ∫ t in (s i.castSucc)..(s i.succ), ⟪q t, q t⟫_ℝ := fun i ↦ by
    have hlt := hs.apply_castSucc_lt_succ i
    have hsub : Icc (s i.castSucc) (s i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hs.isIntervalSubdivision.mem_Icc i.succ).2
    rw [residualErrorSq_congr_eqOn hlt.le
        (fun _ ht ↦ hermiteSplineOfGlobalVec_eq_piece hs.strictMono y i ht),
      residualErrorSq_hermiteCubicPiece_eq_quadratic hlt (hA.mono hsub) (hq.mono hsub),
      ← extractElemVec_eq_packElemVec]
  have hq_sum : (∑ i : Fin m, ∫ t in (s i.castSucc)..(s i.succ), ⟪q t, q t⟫_ℝ) =
      ∫ t in a..b, ⟪q t, q t⟫_ℝ := by
    simp_rw [← residualErrorSq_zero_curve q]
    exact (residualErrorSq_eq_sum_subintervals hs continuousOn_const hq contDiffOn_const).symm
  simp_rw [hcell]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← inner_globalGramMatrix_eq_sum, ← inner_globalLoadVec_eq_sum, hq_sum]

/-- **Exact global quadratic residual identity** for `HermiteSpline.hermiteCubicSpline s x dx` in
terms of `packGlobalVec x dx`. -/
theorem residualErrorSq_hermiteCubicSpline_eq_quadratic {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q a b (HermiteSpline.hermiteCubicSpline s x dx) =
      ⟪packGlobalVec x dx, (globalGramMatrix A s).toEuclideanLin (packGlobalVec x dx)⟫_ℝ -
        2 * ⟪globalLoadVec A q s, packGlobalVec x dx⟫_ℝ + ∫ t in a..b, ⟪q t, q t⟫_ℝ := by
  rw [show HermiteSpline.hermiteCubicSpline s x dx =
      hermiteSplineOfGlobalVec s (packGlobalVec x dx) from
    funext fun t ↦ (hermiteSplineOfGlobalVec_packGlobalVec s x dx t).symm,
    residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic hs hA hq]

/-- **Exact global quadratic residual identity** (`dotProduct` coordinate form
$y^T F y - 2 B^T y + \int_a^b q^T q\,dt$). -/
theorem residualErrorSq_hermiteSplineOfGlobalVec_eq_dotProduct {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    residualErrorSq A q a b (hermiteSplineOfGlobalVec s y) =
      y.ofLp ⬝ᵥ (globalGramMatrix A s *ᵥ y.ofLp) - 2 * ((globalLoadVec A q s).ofLp ⬝ᵥ y.ofLp) +
        ∫ t in a..b, (q t).ofLp ⬝ᵥ (q t).ofLp := by
  rw [residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic hs hA hq y]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm y.ofLp]

/-- Homogeneous quadratic form identity `⟪y, F y⟫ = residualErrorSq A 0 a b ...`. -/
theorem inner_globalGramMatrix_eq_residualErrorSq {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Fin (m + 1) → ℝ} {a b : ℝ} (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) :
    ⟪y, (globalGramMatrix A s).toEuclideanLin y⟫_ℝ =
      residualErrorSq A 0 a b (hermiteSplineOfGlobalVec s y) := by
  have hq := residualErrorSq_hermiteSplineOfGlobalVec_eq_quadratic (q := 0) hs hA
    continuousOn_const y
  simp only [globalLoadVec_zero, inner_zero_left, mul_zero, sub_zero, Pi.zero_apply,
    intervalIntegral.integral_zero, add_zero] at hq
  exact hq.symm

/-- Symmetry of `globalGramMatrix A s` for arbitrary `A` and `s`. -/
theorem isSymm_globalGramMatrix (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ) :
    (globalGramMatrix A s).IsSymm := by
  rw [Matrix.IsSymm, globalGramMatrix_def, Matrix.transpose_sum]; refine Finset.sum_congr rfl ?_
  intro i _; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_elemGramMatrix A (s i.castSucc) (s i.succ)).eq, Matrix.mul_assoc]

/-- Hermitian symmetry of the real global Gram matrix `globalGramMatrix A s`. -/
theorem isHermitian_globalGramMatrix (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Fin (m + 1) → ℝ) :
    (globalGramMatrix A s).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_globalGramMatrix A s)

/-- **Positive semidefiniteness of `globalGramMatrix A s`** on any strict interval subdivision `s`
of `[a, b]` with continuous `A`. -/
theorem posSemidef_globalGramMatrix {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Fin (m + 1) → ℝ}
    {a b : ℝ} (hs : Order.IsStrictIntervalSubdivision s a b) (hA : ContinuousOn A (Icc a b)) :
    (globalGramMatrix A s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_globalGramMatrix A s) fun v ↦ ?_
  let y : EuclideanSpace ℝ (Fin (2 * n * (m + 1))) := WithLp.toLp 2 v
  have hinner : star v ⬝ᵥ (globalGramMatrix A s *ᵥ v) =
      ⟪y, (globalGramMatrix A s).toEuclideanLin y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct_comm]
  rw [hinner, inner_globalGramMatrix_eq_residualErrorSq hs hA y]
  exact residualErrorSq_nonneg hs.isIntervalSubdivision.le _

/-- **Exact positive-definiteness criterion for `globalGramMatrix A s`**: for `0 < m`, strict
subdivision `s` of `[a, b]`, and continuous `A`, `globalGramMatrix A s` is positive definite iff
no nonzero `y` generates an exact $C^1$ cubic spline solution of $x'(t) = A(t) x(t)$ on `[a, b]`. -/
theorem posDef_globalGramMatrix_iff {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Fin (m + 1) → ℝ}
    {a b : ℝ} (hm : 0 < m) (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) :
    (globalGramMatrix A s).PosDef ↔
      ∀ y : EuclideanSpace ℝ (Fin (2 * n * (m + 1))),
        IsLinearODESolutionOn A 0 a b (hermiteSplineOfGlobalVec s y) → y = 0 := by
  have hab : a < b := hs.lt_of_pos hm
  constructor
  · intro hpd y hsol; by_contra hy
    have hpos := hpd.dotProduct_mulVec_pos (fun hv ↦ hy (WithLp.ofLp_injective 2 hv))
    have hinner : star y.ofLp ⬝ᵥ (globalGramMatrix A s *ᵥ y.ofLp) =
        ⟪y, (globalGramMatrix A s).toEuclideanLin y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
    have hres0 : residualError A 0 a b (hermiteSplineOfGlobalVec s y) = 0 :=
      (residualError_eq_zero_iff_isLinearODESolutionOn hab hA continuousOn_const
        (contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono y a b)).mpr hsol
    rw [residualError_def, Real.sqrt_eq_zero (residualErrorSq_nonneg hab.le _)] at hres0
    rw [hinner, inner_globalGramMatrix_eq_residualErrorSq hs hA y, hres0] at hpos
    exact lt_irrefl 0 hpos
  · intro htriv
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_globalGramMatrix A s) fun v hv ↦ ?_
    refine lt_of_le_of_ne ((posSemidef_globalGramMatrix hs hA).dotProduct_mulVec_nonneg v)
      fun heq0 ↦ hv ?_
    let y : EuclideanSpace ℝ (Fin (2 * n * (m + 1))) := WithLp.toLp 2 v
    have hinner : star v ⬝ᵥ (globalGramMatrix A s *ᵥ v) =
        ⟪y, (globalGramMatrix A s).toEuclideanLin y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct_comm]
    have hres0 : residualError A 0 a b (hermiteSplineOfGlobalVec s y) = 0 := by
      rw [residualError_def, ← inner_globalGramMatrix_eq_residualErrorSq hs hA y, ← hinner,
        ← heq0, Real.sqrt_zero]
    exact congrArg WithLp.ofLp (htriv y ((residualError_eq_zero_iff_isLinearODESolutionOn hab hA
      continuousOn_const (contDiffOn_hermiteSplineOfGlobalVec_Icc hs.strictMono y a b)).mp hres0))

/-- **Positive definiteness of `globalGramMatrix` for invertible constant state matrices**: when
`0 < m`, `s` is a strict subdivision of `[a, b]`, and `IsUnit A₀`, the unconstrained matrix
`globalGramMatrix (fun _ ↦ A₀) s` is positive definite. -/
theorem posDef_globalGramMatrix_of_const_isUnit {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin (m + 1) → ℝ} {a b : ℝ} (hm : 0 < m)
    (hs : Order.IsStrictIntervalSubdivision s a b) (hA₀ : IsUnit A₀) :
    (globalGramMatrix (fun _ ↦ A₀) s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_globalGramMatrix (fun _ ↦ A₀) s) fun v hv ↦ ?_
  refine lt_of_le_of_ne
    ((posSemidef_globalGramMatrix (A := fun _ ↦ A₀) hs continuousOn_const).dotProduct_mulVec_nonneg
      v) fun heq0 ↦ hv ?_
  let y : EuclideanSpace ℝ (Fin (2 * n * (m + 1))) := WithLp.toLp 2 v
  have hsum0 : (∑ i : Fin m, ⟪extractElemVec y i,
      (elemGramMatrix (fun _ ↦ A₀) (s i.castSucc) (s i.succ)).toEuclideanLin
        (extractElemVec y i)⟫_ℝ) = 0 := by
    rw [← inner_globalGramMatrix_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [y, dotProduct_comm] using heq0.symm
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ⟪extractElemVec y i, (elemGramMatrix (fun _ ↦ A₀) (s i.castSucc)
        (s i.succ)).toEuclideanLin (extractElemVec y i)⟫_ℝ := fun i _ ↦ by
    rw [inner_elemGramMatrix_eq_residualErrorSq (hs.apply_castSucc_lt_succ i) continuousOn_const]
    exact residualErrorSq_nonneg (hs.apply_castSucc_lt_succ i).le _
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
  have helem0 : ∀ i : Fin m, extractElemVec y i = 0 := fun i ↦ by
    by_contra hi
    have hpd_i := posDef_elemGramMatrix_of_const_isUnit (hs.apply_castSucc_lt_succ i) hA₀
    have hpos_i := hpd_i.dotProduct_mulVec_pos (fun h ↦ hi (WithLp.ofLp_injective 2 h))
    have h0_i := hall0 i (Finset.mem_univ i)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0_i
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm] at h0_i
    rw [star_trivial] at hpos_i; linarith
  have hk0 : ∀ k : Fin (m + 1), globalVecVal y k = 0 ∧ globalVecDeriv y k = 0 := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · have h0 := helem0 ⟨0, hm⟩; rw [extractElemVec_eq_packElemVec, packElemVec_eq_zero_iff] at h0
      exact ⟨h0.1, h0.2.1⟩
    · have hi := helem0 i; rw [extractElemVec_eq_packElemVec, packElemVec_eq_zero_iff] at hi
      exact ⟨hi.2.2.1, hi.2.2.2⟩
  have hy0 : y = 0 := by
    rw [← packGlobalVec_globalVecVal_deriv y, packGlobalVec_eq_zero_iff]
    exact ⟨funext fun k ↦ (hk0 k).1, funext fun k ↦ (hk0 k).2⟩
  exact congrArg WithLp.ofLp hy0

end QuadraticAndSpectral

/-- **Unconstrained non-positivity witness ($A = 0$)**: on `![0, 1, 2]` with $n = 2$, the
unconstrained $12 \times 12$ matrix `globalGramMatrix 0 ![0, 1, 2]` is not positive definite
because nonzero constant trajectories are exact cubic-spline solutions of $x' = 0$. -/
theorem not_posDef_globalGramMatrix_zero :
    ¬ (globalGramMatrix (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) ![(0 : ℝ), 1, 2]).PosDef := by
  intro hpd; have hs := HermiteSpline.isStrictIntervalSubdivision_zero_one_two
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin (2 * 2 * (2 + 1))) := packGlobalVec (fun _ ↦ e₀) 0
  have hsp : hermiteSplineOfGlobalVec ![(0 : ℝ), 1, 2] y = fun _ ↦ e₀ := funext fun t ↦ by
    rw [hermiteSplineOfGlobalVec_packGlobalVec, HermiteSpline.hermiteCubicSpline_const]
  have hsol : IsLinearODESolutionOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 0 2
      (hermiteSplineOfGlobalVec ![(0 : ℝ), 1, 2] y) := by
    rw [hsp, isLinearODESolutionOn_iff]; exact ⟨contDiffOn_const, fun _ _ ↦ by simp⟩
  have hy0 := (posDef_globalGramMatrix_iff (by decide : 0 < 2) hs continuousOn_const).mp hpd y hsol
  have hv0 : e₀ = 0 := by simpa [y] using congrArg (fun z ↦ globalVecVal z 0) hy0
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hv0
  norm_num [e₀] at hcoord

/-- **Unconstrained non-positivity witness for a nonzero constant matrix**: for $n = 2$, $m = 2$,
and $s = ![0, 1, 2]$, the nonzero nilpotent matrix $A_0 = \begin{pmatrix} 0 & 1 \\ 0 & 0
\end{pmatrix}$ satisfies `¬ (globalGramMatrix (fun _ ↦ A₀) s).PosDef` because the affine trajectory
$x(t) = (t, 1)^T$ lies in the Hermite cubic spline space and solves $x'(t) = A_0 x(t)$. -/
theorem exists_nonzero_const_not_posDef_globalGramMatrix :
    ∃ A₀ : Matrix (Fin 2) (Fin 2) ℝ,
      A₀ ≠ 0 ∧ Order.IsStrictIntervalSubdivision ![(0 : ℝ), 1, 2] 0 2 ∧
      ¬ (globalGramMatrix (fun _ ↦ A₀) ![(0 : ℝ), 1, 2]).PosDef := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let s : Fin (2 + 1) → ℝ := ![0, 1, 2]
  have hs := HermiteSpline.isStrictIntervalSubdivision_zero_one_two
  refine ⟨A₀, fun h0 ↦ ?_, hs, fun hpd ↦ ?_⟩
  · have h01 := congrFun (congrFun h0 0) 1; norm_num [A₀] at h01
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin (2 * 2 * (2 + 1))) :=
      packGlobalVec (fun j ↦ v + (s j - s 0) • w) (fun _ ↦ w)
    have hsp : hermiteSplineOfGlobalVec s y = fun t ↦ v + (t - s 0) • w := funext fun t ↦ by
      rw [hermiteSplineOfGlobalVec_packGlobalVec,
        HermiteSpline.hermiteCubicSpline_affine hs.strictMono v w t]
    have hsol : IsLinearODESolutionOn (fun _ ↦ A₀) 0 0 2 (hermiteSplineOfGlobalVec s y) := by
      rw [hsp]
      refine isLinearODESolutionOn_of_hasDerivAt (by norm_num : (0 : ℝ) < 2)
        (by fun_prop) fun t _ ↦ ?_
      have hd : HasDerivAt (fun r : ℝ ↦ v + (r - s 0) • w) w t := by
        have hsub : HasDerivAt (fun r : ℝ ↦ r - s 0) 1 t := (hasDerivAt_id' t).sub_const (s 0)
        exact ((hasDerivAt_const t v).add
          ((hsub.smul_const w).congr_deriv (one_smul ℝ w))).congr_deriv (zero_add w)
      have hrhs : A₀.toEuclideanLin (v + (t - s 0) • w) + (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t =
          w := by
        ext r; fin_cases r <;> simp [A₀, v, w, s, Matrix.toLin'_apply]
      exact hd.congr_deriv hrhs.symm
    have hy0 :=
      (posDef_globalGramMatrix_iff (by decide : 0 < 2) hs continuousOn_const).mp hpd y hsol
    have hv0 : v = 0 := by simpa [y] using congrArg (fun z ↦ globalVecVal z 0) hy0
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hv0
    norm_num [v] at hcoord

end Papers.arxiv_1805_01085
