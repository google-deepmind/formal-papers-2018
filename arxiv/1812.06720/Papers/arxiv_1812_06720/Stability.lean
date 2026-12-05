module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milena Veneva and Alexander Ayriyan, "Symbolic Algorithm for Solving SLAEs with Heptadiagonal
Coefficient Matrices", arXiv:1812.06720v1 (https://arxiv.org/abs/1812.06720, DOI:
10.26456/mmg/2018-633). Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1812_06720.SymbolicLU

/-!
# Determinant Identities, Leading Principal Minors, and Stability of the Symbolic Solver

Formalization of Section 3 (`Stability of the Algorithm`, lines 353–403) of Veneva–Ayriyan
(`arXiv:1812.06720v1`):

1. **Polynomial determinant and Equation (1)**: `heptaPolyMatrix` over $K[X]$, the rational
   identity `prod_heptaMu_eq_det_heptaPerturbed`, denominator triviality
   `denom_prod_heptaMu_eq_one`, and `eval_zero_prod_heptaMu_eq_det` establishing
   $\det(A) = \bigl(\prod_{i=0}^{N-1} \mu_i\bigr)\big|_{\mathrm{symb}=0}$ for all heptadiagonal
   matrices $A$ (including the matrix-level nonsingularity test
   `det_ne_zero_iff_eval_zero_prod_heptaMu_ne_zero`).
2. **Leading principal minors and Equation (2)**:
   `leadingPrincipalMinor_heptaPerturbed_eq_prod` ($M_k = \prod_{j \le k} \mu_j$), nonvanishing
   `leadingPrincipalMinor_heptaPerturbed_ne_zero` ($M_k \neq 0$ in `RatFunc K` for the perturbed
   matrix), pivot ratio `heptaMu_eq_leadingPrincipalMinor_div`, and the telescoping determinant
   product `prod_heptaMu_eq_prod_leadingPrincipalMinors_div`.
3. **Stability equals nonsingularity (repaired Theorem 1)**: Cramer's rule over $K[X]$ proves
   `(heptaX ... j).denom ∣ (heptaPolyMatrix ...).det`, whence `(heptaX ... j).denom.eval 0 ≠ 0`
   whenever `A.det ≠ 0`. Thus `heptaSolve` and `heptaMatrixSolve` compute $A^{-1} y$ without
   division by zero for every nonsingular heptadiagonal matrix (`mulVec_heptaSolve`,
   `mulVec_heptaMatrixSolve_of_det_ne_zero`, and necessity/sufficiency
   `isUnit_det_iff_forall_mulVec_heptaMatrixSolve`).

## Main declarations

* `Papers.arxiv_1812_06720.heptaPolyMatrix`,
  `Papers.arxiv_1812_06720.eval_zero_det_heptaPolyMatrix`,
  `Papers.arxiv_1812_06720.prod_heptaMu_eq_det_heptaPerturbed`,
  `Papers.arxiv_1812_06720.denom_prod_heptaMu_eq_one`,
  `Papers.arxiv_1812_06720.eval_zero_prod_heptaMu_eq_det`,
  `Papers.arxiv_1812_06720.eval_zero_prod_heptaMu_matrix_eq_det`,
  `Papers.arxiv_1812_06720.det_ne_zero_iff_eval_zero_prod_heptaMu_ne_zero`.
* `Papers.arxiv_1812_06720.leadingPrincipalMinor_heptaPerturbed_eq_prod`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor_heptaPerturbed_ne_zero`,
  `Papers.arxiv_1812_06720.heptaMu_eq_leadingPrincipalMinor_zero`,
  `Papers.arxiv_1812_06720.heptaMu_eq_leadingPrincipalMinor_div`,
  `Papers.arxiv_1812_06720.prod_heptaMu_eq_prod_leadingPrincipalMinors_div`.
* `Papers.arxiv_1812_06720.denom_heptaX_dvd_det_heptaPolyMatrix`,
  `Papers.arxiv_1812_06720.eval_zero_denom_heptaX_ne_zero`,
  `Papers.arxiv_1812_06720.heptaSolve_eq_inv_mulVec`,
  `Papers.arxiv_1812_06720.mulVec_heptaSolve`,
  `Papers.arxiv_1812_06720.heptaMatrixSolve_eq_inv_mulVec`,
  `Papers.arxiv_1812_06720.mulVec_heptaMatrixSolve_of_det_ne_zero`,
  `Papers.arxiv_1812_06720.isUnit_det_iff_forall_mulVec_heptaMatrixSolve`.

## Source correspondence

* `arXiv:1812.06720v1`, Section 3 (Equation (1), Equation (2), and Theorem 1, lines 353–403):
  Equations (1) and (2) and the repaired stability theorem under exact zero-testing in `RatFunc K`
  without the single-replacement `flag` guard.

## Implementation notes

* Equation (2) holds without division by zero for the leading principal minors $M_k$ of the
  symbolically perturbed matrix `heptaPerturbed` (with every identically zero pivot replaced by
  `RatFunc.X`), whereas unperturbed minors of $A$ or single-replacement `flag` outputs can vanish
  when $\det(A) \neq 0$. See `README.md`.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_1812_06720

noncomputable section

section Stability

variable {N : ℕ} {K : Type*} [Field K]

/-! ### 1. Polynomial perturbed matrix and Equation (1) -/

/-- Polynomial matrix over $K[X]$ lifting `heptaPerturbed`, obtained by adding
`Polynomial.X` to diagonal entry `i` whenever `heptaPivotReplaced` holds. -/
@[expose] def heptaPolyMatrix (cStar bStar aStar d a b c : Fin N → K) :
    Matrix (Fin N) (Fin N) K[X] :=
  (heptadiag cStar bStar aStar d a b c).map Polynomial.C +
    Matrix.diagonal fun i ↦
      if heptaPivotReplaced cStar bStar aStar d a b c i.val then Polynomial.X else 0

theorem heptaPolyMatrix_def (cStar bStar aStar d a b c : Fin N → K) :
    heptaPolyMatrix cStar bStar aStar d a b c =
      (heptadiag cStar bStar aStar d a b c).map Polynomial.C +
        Matrix.diagonal fun i ↦
          if heptaPivotReplaced cStar bStar aStar d a b c i.val then Polynomial.X else 0 := rfl

/-- Mapping `heptaPolyMatrix` into `RatFunc K` yields `heptaPerturbed`. -/
theorem map_algebraMap_heptaPolyMatrix (cStar bStar aStar d a b c : Fin N → K) :
    (heptaPolyMatrix cStar bStar aStar d a b c).map (algebraMap K[X] (RatFunc K)) =
      heptaPerturbed cStar bStar aStar d a b c := by
  ext i j
  simp only [heptaPolyMatrix_def, heptaPerturbed_def, Matrix.map_apply, Matrix.add_apply,
    map_add, RatFunc.algebraMap_C]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Evaluating `heptaPolyMatrix` at $X = 0$ recovers the original matrix `heptadiag`. -/
theorem map_evalZero_heptaPolyMatrix (cStar bStar aStar d a b c : Fin N → K) :
    (heptaPolyMatrix cStar bStar aStar d a b c).map (Polynomial.evalRingHom 0) =
      heptadiag cStar bStar aStar d a b c := by
  ext i j
  simp only [heptaPolyMatrix_def, Matrix.map_apply, Matrix.add_apply, Polynomial.coe_evalRingHom]
  have h1 : (Polynomial.C (heptadiag cStar bStar aStar d a b c i j)).eval 0 =
      heptadiag cStar bStar aStar d a b c i j := by simp
  have h2 : (Matrix.diagonal (fun i : Fin N ↦
      if heptaPivotReplaced cStar bStar aStar d a b c i.val then (Polynomial.X : K[X]) else 0)
      i j).eval 0 = 0 := by
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [Polynomial.eval_add, h1, h2, add_zero]

/-- Evaluating `(heptaPolyMatrix ...).det` at $X = 0$ equals `(heptadiag ...).det`. -/
theorem eval_zero_det_heptaPolyMatrix (cStar bStar aStar d a b c : Fin N → K) :
    (heptaPolyMatrix cStar bStar aStar d a b c).det.eval 0 =
      (heptadiag cStar bStar aStar d a b c).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    map_evalZero_heptaPolyMatrix]

/-- Product of all symbolic pivots $\prod_{i=0}^{N-1} \mu_i$ equals the determinant of the
perturbed matrix `heptaPerturbed` in `RatFunc K`. -/
theorem prod_heptaMu_eq_det_heptaPerturbed (cStar bStar aStar d a b c : Fin N → K) :
    (∏ i : Fin N, heptaMu cStar bStar aStar d a b c i.val) =
      (heptaPerturbed cStar bStar aStar d a b c).det := by
  rw [← heptaL_mul_heptaU, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_heptaL cStar bStar aStar d a b c),
    (isUpperUnitriangular_heptaU cStar bStar aStar d a b c).det_eq_one, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [heptaL_apply_self]

/-- Product of all symbolic pivots equals the polynomial determinant `(heptaPolyMatrix ...).det`
embedded in `RatFunc K`. -/
theorem prod_heptaMu_eq_algebraMap_det_heptaPolyMatrix (cStar bStar aStar d a b c : Fin N → K) :
    (∏ i : Fin N, heptaMu cStar bStar aStar d a b c i.val) =
      algebraMap K[X] (RatFunc K) (heptaPolyMatrix cStar bStar aStar d a b c).det := by
  rw [prod_heptaMu_eq_det_heptaPerturbed, ← map_algebraMap_heptaPolyMatrix]
  exact ((algebraMap K[X] (RatFunc K)).map_det (heptaPolyMatrix cStar bStar aStar d a b c)).symm

/-- Reduced denominator of the product $\prod_{i=0}^{N-1} \mu_i$ in `RatFunc K` is `1`. -/
theorem denom_prod_heptaMu_eq_one (cStar bStar aStar d a b c : Fin N → K) :
    (∏ i : Fin N, heptaMu cStar bStar aStar d a b c i.val).denom = 1 := by
  rw [prod_heptaMu_eq_algebraMap_det_heptaPolyMatrix, RatFunc.denom_algebraMap]

/-- After cancelling common polynomial factors in `RatFunc K` and evaluating at
$\mathrm{symb} = 0$, the product $\prod_{i=0}^{N-1} \mu_i$ equals $\det(A)$. -/
theorem eval_zero_prod_heptaMu_eq_det (cStar bStar aStar d a b c : Fin N → K) :
    RatFunc.eval (RingHom.id K) 0 (∏ i : Fin N, heptaMu cStar bStar aStar d a b c i.val) =
      (heptadiag cStar bStar aStar d a b c).det := by
  rw [prod_heptaMu_eq_algebraMap_det_heptaPolyMatrix, RatFunc.eval_algebraMap]
  have h := eval_zero_det_heptaPolyMatrix cStar bStar aStar d a b c
  simpa only [Polynomial.eval, Algebra.algebraMap_self, RingHom.id_apply] using h

/-- Matrix-level determinant factorization at $\mathrm{symb} = 0$ for any heptadiagonal
matrix `A`. -/
theorem eval_zero_prod_heptaMu_matrix_eq_det {A : Matrix (Fin N) (Fin N) K}
    (hA : IsHeptadiagonal A) :
    RatFunc.eval (RingHom.id K) 0
        (∏ i : Fin N, heptaMu (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1)
          (heptaSupVec A 0) (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3) i.val) =
      A.det := by
  rw [eval_zero_prod_heptaMu_eq_det, heptadiag_extract_eq_of_isHeptadiagonal hA]

/-- Nonsingularity characterization via the symbolic pivot product: a heptadiagonal matrix `A`
is nonsingular iff the reduced product $\bigl(\prod_{i=0}^{N-1} \mu_i\bigr)\big|_{\mathrm{symb}=0}$
is nonzero. -/
theorem det_ne_zero_iff_eval_zero_prod_heptaMu_ne_zero {A : Matrix (Fin N) (Fin N) K}
    (hA : IsHeptadiagonal A) :
    A.det ≠ 0 ↔
      RatFunc.eval (RingHom.id K) 0
        (∏ i : Fin N, heptaMu (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1)
          (heptaSupVec A 0) (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3) i.val) ≠ 0 := by
  rw [eval_zero_prod_heptaMu_matrix_eq_det hA]

/-! ### 2. Leading principal minors and perturbed minor ratios -/

/-- Every 0-indexed leading principal minor $M_k$ of the perturbed matrix `heptaPerturbed`
equals the prefix pivot product $\prod_{j=0}^{k} \mu_j$. -/
theorem leadingPrincipalMinor_heptaPerturbed_eq_prod (cStar bStar aStar d a b c : Fin N → K)
    (k : Fin N) :
    leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) k =
      ∏ j : Fin (k.val + 1), heptaMu cStar bStar aStar d a b c j.val := by
  rw [← heptaL_mul_heptaU,
    leadingPrincipalMinor_mul_of_triangular (isLowerTriangular_heptaL cStar bStar aStar d a b c)
      (isUpperTriangular_heptaU cStar bStar aStar d a b c) k]
  have hU : (∏ j : Fin (k.val + 1),
      heptaU cStar bStar aStar d a b c (Fin.castLE k.isLt j) (Fin.castLE k.isLt j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ heptaU_apply_self _ _ _ _ _ _ _ _
  rw [hU, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [heptaL_apply_self]
  rfl

/-- Every leading principal minor $M_k$ of the perturbed matrix `heptaPerturbed` is nonzero
in `RatFunc K`. -/
theorem leadingPrincipalMinor_heptaPerturbed_ne_zero (cStar bStar aStar d a b c : Fin N → K)
    (k : Fin N) :
    leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) k ≠ 0 := by
  rw [leadingPrincipalMinor_heptaPerturbed_eq_prod, Finset.prod_ne_zero_iff]
  intro j _
  exact heptaMu_ne_zero cStar bStar aStar d a b c j.val

/-- Base minor identity $\mu_0 = M_0$ on the perturbed matrix `heptaPerturbed`. -/
theorem heptaMu_eq_leadingPrincipalMinor_zero {n : ℕ}
    (cStar bStar aStar d a b c : Fin (n + 1) → K) :
    heptaMu cStar bStar aStar d a b c 0 =
      leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) 0 := by
  rw [leadingPrincipalMinor_heptaPerturbed_eq_prod]
  have h0 : (0 : Fin (n + 1)).val + 1 = 1 := rfl
  let e : Fin ((0 : Fin (n + 1)).val + 1) ≃ Fin 1 := (Fin.castOrderIso h0).toEquiv
  rw [← Equiv.prod_comp e.symm (fun j : Fin 1 ↦ heptaMu cStar bStar aStar d a b c j.val)]
  simp

/-- Inductive minor-ratio identity $\mu_{k+1} = M_{k+1} / M_k$ in `RatFunc K` for the perturbed
matrix `heptaPerturbed`. -/
theorem heptaMu_eq_leadingPrincipalMinor_div {n : ℕ} (cStar bStar aStar d a b c : Fin (n + 1) → K)
    (k : Fin n) :
    heptaMu cStar bStar aStar d a b c (k.val + 1) =
      leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) k.succ /
        leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) k.castSucc := by
  have hk_ne := leadingPrincipalMinor_heptaPerturbed_ne_zero cStar bStar aStar d a b c k.castSucc
  rw [eq_div_iff hk_ne, leadingPrincipalMinor_heptaPerturbed_eq_prod,
    leadingPrincipalMinor_heptaPerturbed_eq_prod]
  have hcast : (k.castSucc : Fin (n + 1)).val + 1 = k.val + 1 := rfl
  have hsucc : (k.succ : Fin (n + 1)).val + 1 = (k.val + 1) + 1 := rfl
  let e1 : Fin ((k.castSucc : Fin (n + 1)).val + 1) ≃ Fin (k.val + 1) :=
    (Fin.castOrderIso hcast).toEquiv
  let e2 : Fin ((k.succ : Fin (n + 1)).val + 1) ≃ Fin ((k.val + 1) + 1) :=
    (Fin.castOrderIso hsucc).toEquiv
  have hp1 : (∏ j : Fin ((k.castSucc : Fin (n + 1)).val + 1),
      heptaMu cStar bStar aStar d a b c j.val) =
      ∏ j : Fin (k.val + 1), heptaMu cStar bStar aStar d a b c j.val :=
    Fintype.prod_equiv e1 _ _ fun _ ↦ rfl
  have hp2 : (∏ j : Fin ((k.succ : Fin (n + 1)).val + 1),
      heptaMu cStar bStar aStar d a b c j.val) =
      ∏ j : Fin ((k.val + 1) + 1), heptaMu cStar bStar aStar d a b c j.val :=
    Fintype.prod_equiv e2 _ _ fun _ ↦ rfl
  rw [hp1, hp2]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  rw [mul_comm]
  rfl

/-- For $N = n + 1 \ge 1$, the denominator product $\prod_{i=0}^{n-1} M_i$ of the perturbed
leading principal minors is nonzero in `RatFunc K`, and
$\prod_{i=0}^{n} \mu_i = \frac{\prod_{i=0}^{n} M_i}{\prod_{i=0}^{n-1} M_i} = M_n$. -/
theorem prod_heptaMu_eq_prod_leadingPrincipalMinors_div {n : ℕ}
    (cStar bStar aStar d a b c : Fin (n + 1) → K) :
    (∏ i : Fin n, leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c)
        i.castSucc) ≠ 0 ∧
      (∏ i : Fin (n + 1), heptaMu cStar bStar aStar d a b c i.val) =
        (∏ i : Fin (n + 1),
            leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i) /
          (∏ i : Fin n,
            leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i.castSucc) ∧
      (∏ i : Fin (n + 1),
          leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i) /
        (∏ i : Fin n,
          leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i.castSucc) =
        leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) (Fin.last n) := by
  have hden : (∏ i : Fin n, leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c)
      i.castSucc) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact leadingPrincipalMinor_heptaPerturbed_ne_zero cStar bStar aStar d a b c i.castSucc
  have htel : (∏ i : Fin (n + 1),
      leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i) /
      (∏ i : Fin n, leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) i.castSucc) =
      leadingPrincipalMinor (heptaPerturbed cStar bStar aStar d a b c) (Fin.last n) := by
    rw [Fin.prod_univ_castSucc, mul_div_cancel_left₀ _ hden]
  refine ⟨hden, ?_, htel⟩
  rw [htel, leadingPrincipalMinor_last, prod_heptaMu_eq_det_heptaPerturbed]

/-! ### 3. Repaired Theorem 1: stability equals nonsingularity -/

/-- Cramer identity for `heptaX` over `RatFunc K`: multiplying `heptaX ... j` by the polynomial
determinant `(heptaPolyMatrix ...).det` gives the polynomial `cramer` determinant. -/
theorem det_heptaPolyMatrix_mul_heptaX (cStar bStar aStar d a b c y : Fin N → K) (j : Fin N) :
    algebraMap K[X] (RatFunc K) (heptaPolyMatrix cStar bStar aStar d a b c).det *
        heptaX cStar bStar aStar d a b c y j =
      algebraMap K[X] (RatFunc K)
        (((heptaPolyMatrix cStar bStar aStar d a b c).adjugate.mulVec (Polynomial.C ∘ y)) j) := by
  have hsys := congrArg (fun v ↦ (heptaPerturbed cStar bStar aStar d a b c).adjugate.mulVec v)
    (heptaPerturbed_mulVec_heptaX cStar bStar aStar d a b c y)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hsys
  have hj := congrFun hsys j
  rw [Pi.smul_apply, smul_eq_mul, ← map_algebraMap_heptaPolyMatrix] at hj
  have hdet : ((heptaPolyMatrix cStar bStar aStar d a b c).map
      (algebraMap K[X] (RatFunc K))).det =
      algebraMap K[X] (RatFunc K) (heptaPolyMatrix cStar bStar aStar d a b c).det :=
    ((algebraMap K[X] (RatFunc K)).map_det (heptaPolyMatrix cStar bStar aStar d a b c)).symm
  have hadj : ((heptaPolyMatrix cStar bStar aStar d a b c).map
      (algebraMap K[X] (RatFunc K))).adjugate =
      (heptaPolyMatrix cStar bStar aStar d a b c).adjugate.map
        (algebraMap K[X] (RatFunc K)) :=
    ((algebraMap K[X] (RatFunc K)).map_adjugate (heptaPolyMatrix cStar bStar aStar d a b c)).symm
  rw [hdet, hadj] at hj
  refine hj.trans ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.map_apply, RatFunc.algebraMap_C]

/-- Whenever `A` is nonsingular, the reduced denominator of every `heptaX ... j` divides
`(heptaPolyMatrix ...).det` in $K[X]$. -/
theorem denom_heptaX_dvd_det_heptaPolyMatrix {cStar bStar aStar d a b c : Fin N → K}
    (hdet : (heptadiag cStar bStar aStar d a b c).det ≠ 0) (y : Fin N → K) (j : Fin N) :
    (heptaX cStar bStar aStar d a b c y j).denom ∣
      (heptaPolyMatrix cStar bStar aStar d a b c).det := by
  have hpoly_ne : (heptaPolyMatrix cStar bStar aStar d a b c).det ≠ 0 := by
    intro h0
    apply hdet
    rw [← eval_zero_det_heptaPolyMatrix cStar bStar aStar d a b c, h0, Polynomial.eval_zero]
  have hrat_ne : algebraMap K[X] (RatFunc K)
      (heptaPolyMatrix cStar bStar aStar d a b c).det ≠ 0 :=
    RatFunc.algebraMap_ne_zero hpoly_ne
  have heq : heptaX cStar bStar aStar d a b c y j =
      algebraMap K[X] (RatFunc K)
          (((heptaPolyMatrix cStar bStar aStar d a b c).adjugate.mulVec (Polynomial.C ∘ y)) j) /
        algebraMap K[X] (RatFunc K) (heptaPolyMatrix cStar bStar aStar d a b c).det := by
    rw [eq_div_iff hrat_ne, mul_comm]
    exact det_heptaPolyMatrix_mul_heptaX cStar bStar aStar d a b c y j
  rw [heq]
  exact RatFunc.denom_div_dvd _ _

/-- Whenever `A` is nonsingular, the reduced denominator of `heptaX ... j` does not vanish at
$\mathrm{symb} = 0$, so `RatFunc.eval (RingHom.id K) 0` is pole-free. -/
theorem eval_zero_denom_heptaX_ne_zero {cStar bStar aStar d a b c : Fin N → K}
    (hdet : (heptadiag cStar bStar aStar d a b c).det ≠ 0) (y : Fin N → K) (j : Fin N) :
    (heptaX cStar bStar aStar d a b c y j).denom.eval 0 ≠ 0 := by
  intro h0
  apply hdet
  rw [← eval_zero_det_heptaPolyMatrix cStar bStar aStar d a b c]
  exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (denom_heptaX_dvd_det_heptaPolyMatrix hdet y j) h0

/-- For every nonsingular heptadiagonal matrix `A`, `heptaSolve` equals `A⁻¹ *ᵥ y`. -/
theorem heptaSolve_eq_inv_mulVec {cStar bStar aStar d a b c : Fin N → K}
    (hdet : (heptadiag cStar bStar aStar d a b c).det ≠ 0) (y : Fin N → K) :
    heptaSolve cStar bStar aStar d a b c y =
      (heptadiag cStar bStar aStar d a b c)⁻¹ *ᵥ y := by
  have hpoly_ne : (heptaPolyMatrix cStar bStar aStar d a b c).det ≠ 0 := by
    intro h0
    apply hdet
    rw [← eval_zero_det_heptaPolyMatrix cStar bStar aStar d a b c, h0, Polynomial.eval_zero]
  have hrat_ne : algebraMap K[X] (RatFunc K)
      (heptaPolyMatrix cStar bStar aStar d a b c).det ≠ 0 :=
    RatFunc.algebraMap_ne_zero hpoly_ne
  ext j
  have hrel : heptaX cStar bStar aStar d a b c y j =
      algebraMap K[X] (RatFunc K)
          (((heptaPolyMatrix cStar bStar aStar d a b c).adjugate.mulVec (Polynomial.C ∘ y)) j) /
        algebraMap K[X] (RatFunc K) (heptaPolyMatrix cStar bStar aStar d a b c).det := by
    rw [eq_div_iff hrat_ne, mul_comm]
    exact det_heptaPolyMatrix_mul_heptaX cStar bStar aStar d a b c y j
  have hnum := (RatFunc.num_mul_eq_mul_denom_iff hpoly_ne).mpr hrel
  have hev := congrArg (Polynomial.eval 0) hnum
  simp only [Polynomial.eval_mul] at hev
  rw [eval_zero_det_heptaPolyMatrix] at hev
  have hadj_ev :
      (((heptaPolyMatrix cStar bStar aStar d a b c).adjugate.mulVec (Polynomial.C ∘ y)) j).eval 0 =
        ((heptadiag cStar bStar aStar d a b c).adjugate.mulVec y) j := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Polynomial.coe_evalRingHom,
      map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Function.comp_apply,
      Polynomial.eval_C]
    congr 1
    have hadj_map :=
      (Polynomial.evalRingHom 0).map_adjugate (heptaPolyMatrix cStar bStar aStar d a b c)
    simp only [RingHom.mapMatrix_apply, map_evalZero_heptaPolyMatrix] at hadj_map
    simpa [Matrix.map_apply, Polynomial.coe_evalRingHom] using congrFun (congrFun hadj_map j) k
  rw [hadj_ev] at hev
  have hden_ne := eval_zero_denom_heptaX_ne_zero hdet y j
  rw [heptaSolve_def, RatFunc.eval]
  simp only [Polynomial.eval₂_id]
  rw [div_eq_iff hden_ne]
  have hinv : ((heptadiag cStar bStar aStar d a b c)⁻¹ *ᵥ y) j *
      (heptadiag cStar bStar aStar d a b c).det =
      ((heptadiag cStar bStar aStar d a b c).adjugate *ᵥ y) j := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    field_simp
  exact mul_right_cancel₀ hdet (by rw [hev, ← hinv]; ring)

/-- For every nonsingular heptadiagonal matrix `A`, `heptaSolve` solves $A x = y$. -/
theorem mulVec_heptaSolve {cStar bStar aStar d a b c : Fin N → K}
    (hdet : (heptadiag cStar bStar aStar d a b c).det ≠ 0) (y : Fin N → K) :
    (heptadiag cStar bStar aStar d a b c).mulVec (heptaSolve cStar bStar aStar d a b c y) = y := by
  rw [heptaSolve_eq_inv_mulVec hdet, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Matrix-level exact solution formula `heptaMatrixSolve A y = A⁻¹ *ᵥ y` for any nonsingular
heptadiagonal matrix `A`. -/
theorem heptaMatrixSolve_eq_inv_mulVec {A : Matrix (Fin N) (Fin N) K} (hA : IsHeptadiagonal A)
    (hdet : A.det ≠ 0) (y : Fin N → K) :
    heptaMatrixSolve A y = A⁻¹ *ᵥ y := by
  have hdet' :
      (heptadiag (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1) (heptaSupVec A 0)
        (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3)).det ≠ 0 := by
    rwa [heptadiag_extract_eq_of_isHeptadiagonal hA]
  rw [heptaMatrixSolve_def, heptaSolve_eq_inv_mulVec hdet',
    heptadiag_extract_eq_of_isHeptadiagonal hA]

/-- For any nonsingular heptadiagonal matrix `A` (`A.det ≠ 0`), `heptaMatrixSolve` solves
$A x = y$ over any field $K$. -/
theorem mulVec_heptaMatrixSolve_of_det_ne_zero {A : Matrix (Fin N) (Fin N) K}
    (hA : IsHeptadiagonal A) (hdet : A.det ≠ 0) (y : Fin N → K) :
    A.mulVec (heptaMatrixSolve A y) = y := by
  rw [heptaMatrixSolve_eq_inv_mulVec hA hdet, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- For a heptadiagonal matrix `A` over a field $K$, the symbolic solver `heptaMatrixSolve`
solves $A x = y$ for every right-hand side $y$ if and only if $A$ is nonsingular (`IsUnit A.det`,
i.e. `A.det ≠ 0`). -/
theorem isUnit_det_iff_forall_mulVec_heptaMatrixSolve {A : Matrix (Fin N) (Fin N) K}
    (hA : IsHeptadiagonal A) :
    IsUnit A.det ↔ ∀ y : Fin N → K, A.mulVec (heptaMatrixSolve A y) = y := by
  refine ⟨fun h y ↦ mulVec_heptaMatrixSolve_of_det_ne_zero hA h.ne_zero y, fun hsolve ↦ ?_⟩
  let B : Matrix (Fin N) (Fin N) K := Matrix.of fun i j ↦ heptaMatrixSolve A (Pi.single j 1) i
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (A.mulVec (heptaMatrixSolve A (Pi.single j 1))) i = (1 : Matrix (Fin N) (Fin N) K) i j
    rw [hsolve (Pi.single j 1), Pi.single_apply]
    simp [Matrix.one_apply]
  have hdetMul : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdetMul⟩

end Stability

end

end Papers.arxiv_1812_06720
