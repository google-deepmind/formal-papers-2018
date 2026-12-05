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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

/-!
# Quadratic Functional Minimization, Coordinate Elimination, and Conjugate Gradient Solver

Quadratic normal-equations minimization, prescribed-coordinate row/column elimination for initial
and boundary value constraints, and Conjugate Gradient optimality, finite termination, and spectral
condition-number convergence on the eliminated linear system, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1805_01085.quadFormObj` (`quadFormObj_def`, `quadFormObj_zero_right`,
  `quadFormObj_eq_dotProduct`, `quadFormObj_sub_eq`, `quadFormObj_sub_of_normalEq`,
  `quadFormObj_sub_eq_energyNorm_sq`, `toEuclideanLin_eq_iff_mulVec_eq`,
  `forall_quadFormObj_le_iff_normalEq`, `isLeast_quadFormObj_iff_normalEq`,
  `toEuclideanLin_inv_of_posDef`, `quadFormObj_inv_of_posDef`, `quadFormObj_inv_lt_of_ne`,
  `existsUnique_quadFormObj_min_of_posDef`): quadratic functional
  $\langle y, F y \rangle - 2 \langle B, y \rangle$, completion-of-squares excess, positive
  semidefinite normal-equation characterization $F y = B$, and unique positive definite minimizer.
- `Papers.arxiv_1805_01085.extractFreeVec`, `scatterFreeVec`, `liftBoundaryVec`
  (`mem_affineConstraint_iff_exists_liftBoundaryVec`,
  `liftBoundaryVec_extractFreeVec_of_eq_off_range`): free-unknown extraction, isometric coordinate
  scattering, and affine parameterization of prescribed boundary constraints.
- `Papers.arxiv_1805_01085.elimMatrix`, `elimLoadVec`
  (`inner_scatterFreeVec_mul_scatterFreeVec`, `quadFormObj_liftBoundaryVec`, `isSymm_elimMatrix`,
  `isHermitian_elimMatrix`, `posSemidef_elimMatrix`, `posDef_elimMatrix_of_posDef`,
  `posDef_elimMatrix_iff`): row/column-eliminated principal submatrix, substituted load vector,
  exact quadratic functional shift identity, and positive (semi)definiteness criteria.
- `Papers.arxiv_1805_01085.elimOptVec`, `elimCGIterate`
  (`elimMatrix_toEuclideanLin_elimOptVec`, `quadFormObj_liftBoundaryVec_sub_elimOptVec`,
  `quadFormObj_liftBoundaryVec_elimOptVec_le`, `quadFormObj_liftBoundaryVec_elimOptVec_lt_of_ne`,
  `energyNorm_elimMatrix_sub_sq`, `elimCGIterate_orthog`, `isLeast_energyNorm_elimCGIterate_sub`,
  `elimCGIterate_eq_elimOptVec_of_le`, `energyNorm_elimCGIterate_sub_le_l2CondNumber`,
  `exists_elimCGIterate_fin_three`): optimal free-unknown vector, warm-start Conjugate Gradient
  iterates on the eliminated system, Krylov energy optimality, finite termination in at most $K$
  steps, Chebyshev $\kappa_2$ convergence, and a concrete $3 \times 3$ non-vacuity witness.

## Source correspondence

Formalizes Section 3 (second half, lines 192–206) of Wenqiang Yang, Wenyuan Wu, and
Robert M. Corless, *SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by
Conjugate Gradient Method*, `arXiv:1805.01085v2`:
- Section 3, Eq. (6) and Eq. (7): `quadFormObj`,
  `quadFormObj_eq_dotProduct`, `quadFormObj_sub_eq`, `quadFormObj_sub_of_normalEq`,
  `quadFormObj_sub_eq_energyNorm_sq`, `forall_quadFormObj_le_iff_normalEq`,
  `isLeast_quadFormObj_iff_normalEq`, `quadFormObj_inv_lt_of_ne`, and
  `existsUnique_quadFormObj_min_of_posDef`.
- Section 3, row and column removal for IVPs and BVPs (line 204):
  `extractFreeVec`, `scatterFreeVec`, `liftBoundaryVec`,
  `mem_affineConstraint_iff_exists_liftBoundaryVec`, `elimMatrix`, `elimLoadVec`,
  `quadFormObj_liftBoundaryVec`, `posSemidef_elimMatrix`, `posDef_elimMatrix_of_posDef`, and
  `posDef_elimMatrix_iff`.
- Section 3, Conjugate Gradient refinement with warm-start initial guess
  (lines 202–205): `elimOptVec`, `elimCGIterate`, `elimMatrix_toEuclideanLin_elimOptVec`,
  `quadFormObj_liftBoundaryVec_elimOptVec_le`, `quadFormObj_liftBoundaryVec_elimOptVec_lt_of_ne`,
  `energyNorm_elimMatrix_sub_sq`, `elimCGIterate_orthog`, `isLeast_energyNorm_elimCGIterate_sub`,
  `elimCGIterate_eq_elimOptVec_of_le`, and `energyNorm_elimCGIterate_sub_le_l2CondNumber`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1805_01085

/-! ### 1. Quadratic Functional and Normal-Equations Minimization -/

section QuadFormObj
variable {N : ℕ}

private lemma inner_toEuclideanLin_comm {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪u, F.toEuclideanLin v⟫_ℝ = ⟪F.toEuclideanLin u, v⟫_ℝ := by
  have hHerm : F.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm.eq]

private lemma inner_toEuclideanLin_eq_dotProduct (F : Matrix (Fin N) (Fin N) ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) : ⟪u, F.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (F *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm]

private lemma energyNorm_sq_of_posSemidef {F : Matrix (Fin N) (Fin N) ℝ} (hPSD : F.PosSemidef)
    (v : EuclideanSpace ℝ (Fin N)) : F.energyNorm v ^ 2 = ⟪v, F.toEuclideanLin v⟫_ℝ := by
  have hnonneg : 0 ≤ ⟪v, F.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, ← star_trivial v.ofLp]
    exact hPSD.dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt hnonneg]

private lemma toEuclideanLin_inv_mul_self {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsUnit F)
    (v : EuclideanSpace ℝ (Fin N)) : F.toEuclideanLin (F⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit F.det := F.isUnit_iff_isUnit_det.mp hF
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv F hdet, Matrix.one_mulVec]

/-- The quadratic objective functional $\langle y, F y \rangle - 2 \langle B, y \rangle$ on
$\mathbb{R}^N$. -/
noncomputable def quadFormObj (F : Matrix (Fin N) (Fin N) ℝ)
    (B y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪y, F.toEuclideanLin y⟫_ℝ - 2 * ⟪B, y⟫_ℝ

/-- Definitional expansion of `quadFormObj`. -/
theorem quadFormObj_def (F : Matrix (Fin N) (Fin N) ℝ) (B y : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B y = ⟪y, F.toEuclideanLin y⟫_ℝ - 2 * ⟪B, y⟫_ℝ := rfl

@[simp, grind =] theorem quadFormObj_zero_right (F : Matrix (Fin N) (Fin N) ℝ)
    (B : EuclideanSpace ℝ (Fin N)) : quadFormObj F B 0 = 0 := by simp [quadFormObj_def]

/-- Coordinate dot-product representation $y^T (F y) - 2 B^T y$ of `quadFormObj`. -/
theorem quadFormObj_eq_dotProduct (F : Matrix (Fin N) (Fin N) ℝ) (B y : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B y = y.ofLp ⬝ᵥ (F *ᵥ y.ofLp) - 2 * (B.ofLp ⬝ᵥ y.ofLp) := by
  rw [quadFormObj_def, inner_toEuclideanLin_eq_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm y.ofLp B.ofLp]

/-- Symmetric Taylor and completion-of-squares expansion of `quadFormObj` around an arbitrary base
vector `y₀`. -/
theorem quadFormObj_sub_eq {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm)
    (B y y₀ : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B y - quadFormObj F B y₀ =
      ⟪y - y₀, F.toEuclideanLin (y - y₀)⟫_ℝ + 2 * ⟪F.toEuclideanLin y₀ - B, y - y₀⟫_ℝ := by
  have hadd : ∀ d : EuclideanSpace ℝ (Fin N),
      quadFormObj F B (y₀ + d) - quadFormObj F B y₀ =
        ⟪d, F.toEuclideanLin d⟫_ℝ + 2 * ⟪F.toEuclideanLin y₀ - B, d⟫_ℝ := fun d ↦ by
    have hcross : ⟪y₀, F.toEuclideanLin d⟫_ℝ = ⟪F.toEuclideanLin y₀, d⟫_ℝ :=
      inner_toEuclideanLin_comm hSymm y₀ d
    have hcross2 : ⟪d, F.toEuclideanLin y₀⟫_ℝ = ⟪F.toEuclideanLin y₀, d⟫_ℝ := real_inner_comm _ _
    rw [quadFormObj_def, quadFormObj_def, map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_add_right, inner_sub_left, hcross, hcross2]; ring
  simpa only [add_sub_cancel] using hadd (y - y₀)

/-- Excess quadratic identity around any solution `yStar` of the normal equations $F y^* = B$ for
symmetric $F$. -/
theorem quadFormObj_sub_of_normalEq {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm)
    {B yStar : EuclideanSpace ℝ (Fin N)} (hSol : F.toEuclideanLin yStar = B)
    (y : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B y - quadFormObj F B yStar =
      ⟪y - yStar, F.toEuclideanLin (y - yStar)⟫_ℝ := by
  rw [quadFormObj_sub_eq hSymm B y yStar, hSol, sub_self, inner_zero_left, mul_zero, add_zero]

/-- Energy-norm excess identity `quadFormObj F B y - quadFormObj F B yStar = ‖y - yStar‖_F ^ 2`
around any normal-equation solution `yStar` when `F` is positive semidefinite. -/
theorem quadFormObj_sub_eq_energyNorm_sq {F : Matrix (Fin N) (Fin N) ℝ} (hPSD : F.PosSemidef)
    {B yStar : EuclideanSpace ℝ (Fin N)} (hSol : F.toEuclideanLin yStar = B)
    (y : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B y - quadFormObj F B yStar = F.energyNorm (y - yStar) ^ 2 := by
  have hSymm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian
  rw [quadFormObj_sub_of_normalEq hSymm hSol y, energyNorm_sq_of_posSemidef hPSD]

/-- Equivalence between the Euclidean linear operator equation `F.toEuclideanLin yStar = B` and the
coordinate matrix-vector normal equation `F *ᵥ yStar.ofLp = B.ofLp`. -/
theorem toEuclideanLin_eq_iff_mulVec_eq (F : Matrix (Fin N) (Fin N) ℝ)
    (yStar B : EuclideanSpace ℝ (Fin N)) :
    F.toEuclideanLin yStar = B ↔ F *ᵥ yStar.ofLp = B.ofLp :=
  ⟨fun h ↦ by simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using congr_arg WithLp.ofLp h,
    fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using h)⟩

/-- For positive semidefinite `F`, a vector `yStar` globally minimizes `quadFormObj F B` if and
only if it satisfies the normal equation `F.toEuclideanLin yStar = B`. -/
theorem forall_quadFormObj_le_iff_normalEq {F : Matrix (Fin N) (Fin N) ℝ} (hPSD : F.PosSemidef)
    (B yStar : EuclideanSpace ℝ (Fin N)) :
    (∀ y, quadFormObj F B yStar ≤ quadFormObj F B y) ↔ F.toEuclideanLin yStar = B := by
  have hSymm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian
  refine ⟨fun hmin ↦ ?_, fun hSol y ↦ ?_⟩
  · let r := F.toEuclideanLin yStar - B
    by_contra hr_ne
    have hnorm_pos : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hr_ne)
    let q := ⟪r, F.toEuclideanLin r⟫_ℝ
    have hq_nonneg : 0 ≤ q := by
      rw [show q = ⟪r, F.toEuclideanLin r⟫_ℝ from rfl, inner_toEuclideanLin_eq_dotProduct,
        ← star_trivial r.ofLp]
      exact hPSD.dotProduct_mulVec_nonneg r.ofLp
    let t : ℝ := -⟪r, r⟫_ℝ / (q + 1)
    have ht_step := sub_nonneg.mpr (hmin (yStar + t • r))
    rw [quadFormObj_sub_eq hSymm B (yStar + t • r) yStar, add_sub_cancel_left, map_smul,
      inner_smul_left, inner_smul_right, inner_smul_right, starRingEnd_apply, star_trivial]
      at ht_step
    have hden_pos : 0 < q + 1 := by linarith
    have ht_neg : t * (q + 1) = -⟪r, r⟫_ℝ := div_mul_cancel₀ (-⟪r, r⟫_ℝ) hden_pos.ne'
    have hcalc : (q + 1) ^ 2 * (t * (t * q) + 2 * (t * ⟪r, r⟫_ℝ)) =
        -(⟪r, r⟫_ℝ ^ 2 * (q + 2)) := by
      calc (q + 1) ^ 2 * (t * (t * q) + 2 * (t * ⟪r, r⟫_ℝ))
          = (t * (q + 1)) ^ 2 * q + 2 * (q + 1) * (t * (q + 1)) * ⟪r, r⟫_ℝ := by ring
        _ = (-⟪r, r⟫_ℝ) ^ 2 * q + 2 * (q + 1) * (-⟪r, r⟫_ℝ) * ⟪r, r⟫_ℝ := by rw [ht_neg]
        _ = -(⟪r, r⟫_ℝ ^ 2 * (q + 2)) := by ring
    have hneg : (q + 1) ^ 2 * (t * (t * q) + 2 * (t * ⟪r, r⟫_ℝ)) < 0 := by
      rw [hcalc]; nlinarith [sq_pos_of_pos hnorm_pos]
    nlinarith [sq_pos_of_pos hden_pos]
  · linarith [quadFormObj_sub_eq_energyNorm_sq hPSD hSol y, sq_nonneg (F.energyNorm (y - yStar))]

/-- Order-theoretic `IsLeast` characterization of global minimizers of `quadFormObj F B` under
positive semidefiniteness. -/
theorem isLeast_quadFormObj_iff_normalEq {F : Matrix (Fin N) (Fin N) ℝ} (hPSD : F.PosSemidef)
    (B yStar : EuclideanSpace ℝ (Fin N)) :
    IsLeast (Set.range (quadFormObj F B)) (quadFormObj F B yStar) ↔
      F.toEuclideanLin yStar = B := by
  rw [← forall_quadFormObj_le_iff_normalEq hPSD B yStar]
  exact ⟨fun h y ↦ h.2 ⟨y, rfl⟩, fun h ↦ ⟨⟨yStar, rfl⟩, by rintro _ ⟨y, rfl⟩; exact h y⟩⟩

/-- For positive definite `F`, `F⁻¹.toEuclideanLin B` solves `F.toEuclideanLin y = B`. -/
theorem toEuclideanLin_inv_of_posDef {F : Matrix (Fin N) (Fin N) ℝ} (hPD : F.PosDef)
    (B : EuclideanSpace ℝ (Fin N)) : F.toEuclideanLin (F⁻¹.toEuclideanLin B) = B :=
  toEuclideanLin_inv_mul_self hPD.isUnit B

/-- Minimum value `quadFormObj F B (F⁻¹ B) = -⟪B, F⁻¹ B⟫_ℝ` for positive definite `F`. -/
theorem quadFormObj_inv_of_posDef {F : Matrix (Fin N) (Fin N) ℝ} (hPD : F.PosDef)
    (B : EuclideanSpace ℝ (Fin N)) :
    quadFormObj F B (F⁻¹.toEuclideanLin B) = -⟪B, F⁻¹.toEuclideanLin B⟫_ℝ := by
  rw [quadFormObj_def, toEuclideanLin_inv_of_posDef hPD B, real_inner_comm _ B]; ring

/-- Strict optimality `quadFormObj F B (F⁻¹ B) < quadFormObj F B y` for every `y ≠ F⁻¹ B` when
`F` is positive definite. -/
theorem quadFormObj_inv_lt_of_ne {F : Matrix (Fin N) (Fin N) ℝ} (hPD : F.PosDef)
    (B : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ≠ F⁻¹.toEuclideanLin B) :
    quadFormObj F B (F⁻¹.toEuclideanLin B) < quadFormObj F B y := by
  have hexcess := quadFormObj_sub_eq_energyNorm_sq hPD.posSemidef
    (toEuclideanLin_inv_of_posDef hPD B) y
  have hpos : 0 < F.energyNorm (y - F⁻¹.toEuclideanLin B) ^ 2 :=
    sq_pos_of_ne_zero ((F.energyNorm_eq_zero_iff hPD).not.mpr (sub_ne_zero.mpr hy))
  linarith

/-- Unique global minimizer of `quadFormObj F B` when `F` is positive definite. -/
theorem existsUnique_quadFormObj_min_of_posDef {F : Matrix (Fin N) (Fin N) ℝ} (hPD : F.PosDef)
    (B : EuclideanSpace ℝ (Fin N)) :
    ∃! y : EuclideanSpace ℝ (Fin N), ∀ z, quadFormObj F B y ≤ quadFormObj F B z := by
  refine ⟨F⁻¹.toEuclideanLin B, (forall_quadFormObj_le_iff_normalEq hPD.posSemidef B _).mpr
    (toEuclideanLin_inv_of_posDef hPD B), fun y hy ↦ ?_⟩
  by_contra hne
  exact (hy (F⁻¹.toEuclideanLin B)).not_gt (quadFormObj_inv_lt_of_ne hPD B hne)

end QuadFormObj

/-! ### 2. Coordinate Row-Column Elimination for Prescribed Unknowns -/

section CoordinateElimination
variable {N K : ℕ}

/-- Extracts the `K`-dimensional vector of free unknowns along `freeEmb : Fin K ↪ Fin N`. -/
noncomputable def extractFreeVec (freeEmb : Fin K ↪ Fin N)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j ↦ y.ofLp (freeEmb j)

/-- Definitional expansion of `extractFreeVec`. -/
theorem extractFreeVec_def (freeEmb : Fin K ↪ Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    extractFreeVec freeEmb y = WithLp.toLp 2 fun j ↦ y.ofLp (freeEmb j) := rfl

@[simp, grind =] theorem extractFreeVec_apply (freeEmb : Fin K ↪ Fin N)
    (y : EuclideanSpace ℝ (Fin N)) (j : Fin K) :
    (extractFreeVec freeEmb y).ofLp j = y.ofLp (freeEmb j) := rfl

/-- Scatters a `K`-dimensional free vector into `EuclideanSpace ℝ (Fin N)` along `freeEmb`, padding
prescribed coordinates outside `Set.range freeEmb` with zeros. -/
noncomputable def scatterFreeVec (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun p ↦ ∑ j : Fin K, if freeEmb j = p then z.ofLp j else 0

/-- Definitional expansion of `scatterFreeVec`. -/
theorem scatterFreeVec_def (freeEmb : Fin K ↪ Fin N) (z : EuclideanSpace ℝ (Fin K)) :
    scatterFreeVec freeEmb z =
      WithLp.toLp 2 fun p ↦ ∑ j : Fin K, if freeEmb j = p then z.ofLp j else 0 := rfl

@[simp, grind =] theorem scatterFreeVec_apply_freeEmb (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    (scatterFreeVec freeEmb z).ofLp (freeEmb j) = z.ofLp j := by
  rw [scatterFreeVec_def, WithLp.ofLp_toLp]
  simp only [freeEmb.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Outside the range of `freeEmb`, `scatterFreeVec freeEmb z` vanishes. -/
theorem scatterFreeVec_apply_of_not_mem (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) {p : Fin N} (hp : p ∉ Set.range freeEmb) :
    (scatterFreeVec freeEmb z).ofLp p = 0 := by
  rw [scatterFreeVec_def, WithLp.ofLp_toLp]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ (hp ⟨j, h⟩).elim

@[simp, grind =] theorem extractFreeVec_scatterFreeVec (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) : extractFreeVec freeEmb (scatterFreeVec freeEmb z) = z := by
  ext j; simp

@[simp, grind =] theorem extractFreeVec_zero (freeEmb : Fin K ↪ Fin N) :
    extractFreeVec freeEmb 0 = 0 := by ext; rfl

@[simp, grind =] theorem extractFreeVec_add (freeEmb : Fin K ↪ Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin N)) :
    extractFreeVec freeEmb (y₁ + y₂) = extractFreeVec freeEmb y₁ + extractFreeVec freeEmb y₂ := by
  ext; rfl

@[simp, grind =] theorem extractFreeVec_neg (freeEmb : Fin K ↪ Fin N)
    (y : EuclideanSpace ℝ (Fin N)) :
    extractFreeVec freeEmb (-y) = -extractFreeVec freeEmb y := by ext; rfl

@[simp, grind =] theorem extractFreeVec_sub (freeEmb : Fin K ↪ Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin N)) :
    extractFreeVec freeEmb (y₁ - y₂) = extractFreeVec freeEmb y₁ - extractFreeVec freeEmb y₂ := by
  ext; rfl

@[simp, grind =] theorem extractFreeVec_smul (freeEmb : Fin K ↪ Fin N) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    extractFreeVec freeEmb (c • y) = c • extractFreeVec freeEmb y := by ext; rfl

@[simp, grind =] theorem scatterFreeVec_zero (freeEmb : Fin K ↪ Fin N) :
    scatterFreeVec freeEmb 0 = 0 := by ext p; simp [scatterFreeVec_def]

@[simp, grind =] theorem scatterFreeVec_add (freeEmb : Fin K ↪ Fin N)
    (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    scatterFreeVec freeEmb (z₁ + z₂) = scatterFreeVec freeEmb z₁ + scatterFreeVec freeEmb z₂ := by
  ext p
  simp only [scatterFreeVec_def, WithLp.ofLp_toLp, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

@[simp, grind =] theorem scatterFreeVec_neg (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) :
    scatterFreeVec freeEmb (-z) = -scatterFreeVec freeEmb z := by
  ext p
  simp only [scatterFreeVec_def, WithLp.ofLp_toLp, PiLp.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

@[simp, grind =] theorem scatterFreeVec_sub (freeEmb : Fin K ↪ Fin N)
    (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    scatterFreeVec freeEmb (z₁ - z₂) = scatterFreeVec freeEmb z₁ - scatterFreeVec freeEmb z₂ := by
  rw [sub_eq_add_neg, scatterFreeVec_add, scatterFreeVec_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem scatterFreeVec_smul (freeEmb : Fin K ↪ Fin N) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin K)) :
    scatterFreeVec freeEmb (c • z) = c • scatterFreeVec freeEmb z := by
  ext p
  simp only [scatterFreeVec_def, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Adjointness of `scatterFreeVec` and `extractFreeVec` with respect to the Euclidean inner
product. -/
theorem inner_scatterFreeVec_left (freeEmb : Fin K ↪ Fin N) (z : EuclideanSpace ℝ (Fin K))
    (y : EuclideanSpace ℝ (Fin N)) :
    ⟪scatterFreeVec freeEmb z, y⟫_ℝ = ⟪z, extractFreeVec freeEmb y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, scatterFreeVec_def, WithLp.ofLp_toLp, extractFreeVec_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Isometric inner-product preservation by `scatterFreeVec`. -/
theorem inner_scatterFreeVec_scatterFreeVec (freeEmb : Fin K ↪ Fin N)
    (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    ⟪scatterFreeVec freeEmb z₁, scatterFreeVec freeEmb z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  rw [inner_scatterFreeVec_left, extractFreeVec_scatterFreeVec]

/-- Euclidean norm preservation `‖scatterFreeVec freeEmb z‖ = ‖z‖`. -/
theorem norm_scatterFreeVec (freeEmb : Fin K ↪ Fin N) (z : EuclideanSpace ℝ (Fin K)) :
    ‖scatterFreeVec freeEmb z‖ = ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_scatterFreeVec_scatterFreeVec]

@[simp, grind =] theorem scatterFreeVec_eq_zero_iff (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) : scatterFreeVec freeEmb z = 0 ↔ z = 0 :=
  ⟨fun h ↦ by
      have hex := congr_arg (extractFreeVec freeEmb) h
      rwa [extractFreeVec_scatterFreeVec, extractFreeVec_zero] at hex,
    fun h ↦ by rw [h, scatterFreeVec_zero]⟩

/-- Affine lifting `yBc + scatterFreeVec freeEmb z` combining prescribed boundary/initial values in
`yBc` with free unknowns `z`. -/
noncomputable def liftBoundaryVec (freeEmb : Fin K ↪ Fin N) (yBc : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin N) :=
  yBc + scatterFreeVec freeEmb z

/-- Definitional expansion of `liftBoundaryVec`. -/
theorem liftBoundaryVec_def (freeEmb : Fin K ↪ Fin N) (yBc : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin K)) :
    liftBoundaryVec freeEmb yBc z = yBc + scatterFreeVec freeEmb z := rfl

@[simp, grind =] theorem liftBoundaryVec_zero_bc (freeEmb : Fin K ↪ Fin N)
    (z : EuclideanSpace ℝ (Fin K)) :
    liftBoundaryVec freeEmb 0 z = scatterFreeVec freeEmb z := zero_add _

/-- Injectivity of `liftBoundaryVec freeEmb yBc` in the free-unknown vector `z`. -/
theorem liftBoundaryVec_injective (freeEmb : Fin K ↪ Fin N) (yBc : EuclideanSpace ℝ (Fin N)) :
    Function.Injective (liftBoundaryVec freeEmb yBc) := fun z₁ z₂ h ↦ by
  have hscat : scatterFreeVec freeEmb (z₁ - z₂) = 0 := by
    rw [scatterFreeVec_sub, sub_eq_zero]; exact add_left_cancel h
  exact sub_eq_zero.mp ((scatterFreeVec_eq_zero_iff freeEmb _).mp hscat)

/-- Difference of two affine lifts equals `scatterFreeVec` of the free-unknown difference. -/
theorem liftBoundaryVec_sub_liftBoundaryVec (freeEmb : Fin K ↪ Fin N)
    (yBc : EuclideanSpace ℝ (Fin N)) (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    liftBoundaryVec freeEmb yBc z₁ - liftBoundaryVec freeEmb yBc z₂ =
      scatterFreeVec freeEmb (z₁ - z₂) := by
  rw [liftBoundaryVec_def, liftBoundaryVec_def, add_sub_add_left_eq_sub, ← scatterFreeVec_sub]

/-- Explicit reconstruction `y = liftBoundaryVec freeEmb yBc (extractFreeVec freeEmb y)` for any
vector `y` matching `yBc` on all prescribed coordinates when `yBc` vanishes on free coordinates. -/
theorem liftBoundaryVec_extractFreeVec_of_eq_off_range {freeEmb : Fin K ↪ Fin N}
    {yBc : EuclideanSpace ℝ (Fin N)} (hyBc : ∀ j : Fin K, yBc.ofLp (freeEmb j) = 0)
    {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∀ p : Fin N, p ∉ Set.range freeEmb → y.ofLp p = yBc.ofLp p) :
    liftBoundaryVec freeEmb yBc (extractFreeVec freeEmb y) = y := by
  ext p; rw [liftBoundaryVec_def, PiLp.add_apply]
  by_cases hp : p ∈ Set.range freeEmb
  · rcases hp with ⟨j, rfl⟩
    rw [hyBc j, scatterFreeVec_apply_freeEmb, extractFreeVec_apply, zero_add]
  · rw [scatterFreeVec_apply_of_not_mem freeEmb _ hp, add_zero, hy p hp]

/-- Affine constraint parameterization: when `yBc` is supported on prescribed coordinates, `y`
agrees with `yBc` off `Set.range freeEmb` if and only if `y = liftBoundaryVec freeEmb yBc z` for a
free vector `z`. -/
theorem mem_affineConstraint_iff_exists_liftBoundaryVec {freeEmb : Fin K ↪ Fin N}
    {yBc : EuclideanSpace ℝ (Fin N)} (hyBc : ∀ j : Fin K, yBc.ofLp (freeEmb j) = 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    (∀ p : Fin N, p ∉ Set.range freeEmb → y.ofLp p = yBc.ofLp p) ↔
      ∃ z : EuclideanSpace ℝ (Fin K), y = liftBoundaryVec freeEmb yBc z := by
  refine ⟨fun hy ↦ ⟨extractFreeVec freeEmb y,
      (liftBoundaryVec_extractFreeVec_of_eq_off_range hyBc hy).symm⟩, ?_⟩
  rintro ⟨z, rfl⟩ p hp
  rw [liftBoundaryVec_def, PiLp.add_apply, scatterFreeVec_apply_of_not_mem freeEmb z hp, add_zero]

/-- The $K \times K$ principal submatrix obtained by removing prescribed rows and columns outside
`freeEmb`. -/
def elimMatrix (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  F.submatrix freeEmb freeEmb

/-- Definitional expansion of `elimMatrix`. -/
theorem elimMatrix_def (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ) :
    elimMatrix freeEmb F = F.submatrix freeEmb freeEmb := rfl

@[simp, grind =] theorem elimMatrix_apply (freeEmb : Fin K ↪ Fin N)
    (F : Matrix (Fin N) (Fin N) ℝ) (i j : Fin K) :
    elimMatrix freeEmb F i j = F (freeEmb i) (freeEmb j) := rfl

/-- The $K$-dimensional substituted load vector obtained after shifting `B` by prescribed boundary
contributions `F yBc` and restricting to `freeEmb`. -/
noncomputable def elimLoadVec (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin K) :=
  extractFreeVec freeEmb (B - F.toEuclideanLin yBc)

/-- Definitional expansion of `elimLoadVec`. -/
theorem elimLoadVec_def (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) :
    elimLoadVec freeEmb F B yBc = extractFreeVec freeEmb (B - F.toEuclideanLin yBc) := rfl

@[simp, grind =] theorem elimLoadVec_zero_bc (freeEmb : Fin K ↪ Fin N)
    (F : Matrix (Fin N) (Fin N) ℝ) (B : EuclideanSpace ℝ (Fin N)) :
    elimLoadVec freeEmb F B 0 = extractFreeVec freeEmb B := by
  rw [elimLoadVec_def, map_zero, sub_zero]

/-- Bilinear compression identity restricting `F` along `scatterFreeVec` to `elimMatrix freeEmb F`.
-/
theorem inner_scatterFreeVec_mul_scatterFreeVec (freeEmb : Fin K ↪ Fin N)
    (F : Matrix (Fin N) (Fin N) ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    ⟪scatterFreeVec freeEmb z₁, F.toEuclideanLin (scatterFreeVec freeEmb z₂)⟫_ℝ =
      ⟪z₁, (elimMatrix freeEmb F).toEuclideanLin z₂⟫_ℝ := by
  rw [inner_scatterFreeVec_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ congr_arg (fun x ↦ x * z₁.ofLp i) ?_
  simp only [extractFreeVec_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, scatterFreeVec_def, elimMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact elimination quadratic identity: evaluating `quadFormObj F B` at `liftBoundaryVec` reduces
to `quadFormObj` on `(elimMatrix freeEmb F, elimLoadVec freeEmb F B yBc)` plus the constant offset
`quadFormObj F B yBc`. -/
theorem quadFormObj_liftBoundaryVec (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : F.IsSymm) (B yBc : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin K)) :
    quadFormObj F B (liftBoundaryVec freeEmb yBc z) =
      quadFormObj (elimMatrix freeEmb F) (elimLoadVec freeEmb F B yBc) z +
        quadFormObj F B yBc := by
  have hsub := quadFormObj_sub_eq hSymm B (liftBoundaryVec freeEmb yBc z) yBc
  have hlin : ⟪F.toEuclideanLin yBc - B, scatterFreeVec freeEmb z⟫_ℝ =
      -⟪elimLoadVec freeEmb F B yBc, z⟫_ℝ := by
    rw [real_inner_comm, inner_scatterFreeVec_left,
      show F.toEuclideanLin yBc - B = -(B - F.toEuclideanLin yBc) by abel,
      extractFreeVec_neg, inner_neg_right, real_inner_comm, ← elimLoadVec_def]
  rw [liftBoundaryVec_def, add_sub_cancel_left, inner_scatterFreeVec_mul_scatterFreeVec, hlin]
    at hsub
  rw [← liftBoundaryVec_def] at hsub
  linarith [quadFormObj_def (elimMatrix freeEmb F) (elimLoadVec freeEmb F B yBc) z]

/-- Symmetry of `elimMatrix freeEmb F` inherited from `F.IsSymm`. -/
theorem isSymm_elimMatrix (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : F.IsSymm) : (elimMatrix freeEmb F).IsSymm := hSymm.submatrix freeEmb

/-- Hermitian symmetry of `elimMatrix freeEmb F` inherited from `F.IsHermitian`. -/
theorem isHermitian_elimMatrix (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hHerm : F.IsHermitian) : (elimMatrix freeEmb F).IsHermitian := hHerm.submatrix freeEmb

/-- Positive semidefiniteness of `elimMatrix freeEmb F` inherited from `F.PosSemidef`. -/
theorem posSemidef_elimMatrix (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hPSD : F.PosSemidef) : (elimMatrix freeEmb F).PosSemidef := hPSD.submatrix freeEmb

/-- Positive definiteness of `elimMatrix freeEmb F` inherited from `F.PosDef`. -/
theorem posDef_elimMatrix_of_posDef (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hPD : F.PosDef) : (elimMatrix freeEmb F).PosDef := hPD.submatrix freeEmb.injective

/-- For positive semidefinite `F`, the eliminated matrix `elimMatrix freeEmb F` is positive definite
if and only if `F`'s quadratic form has trivial kernel on the scattered free subspace. -/
theorem posDef_elimMatrix_iff (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hPSD : F.PosSemidef) :
    (elimMatrix freeEmb F).PosDef ↔
      ∀ z : EuclideanSpace ℝ (Fin K),
        ⟪scatterFreeVec freeEmb z, F.toEuclideanLin (scatterFreeVec freeEmb z)⟫_ℝ = 0 →
          z = 0 := by
  have hElimPSD : (elimMatrix freeEmb F).PosSemidef := posSemidef_elimMatrix freeEmb hPSD
  refine ⟨fun hPD z hz ↦ ?_, fun hker ↦ ?_⟩
  · rw [inner_scatterFreeVec_mul_scatterFreeVec, inner_toEuclideanLin_eq_dotProduct] at hz
    by_contra hz0
    have hpos := hPD.dotProduct_mulVec_pos (x := z.ofLp) fun h ↦ hz0 (WithLp.ofLp_injective 2 h)
    rw [star_trivial] at hpos; linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hElimPSD.isHermitian fun x hx ↦ ?_
    refine lt_of_le_of_ne (hElimPSD.dotProduct_mulVec_nonneg x) fun h0 ↦ hx ?_
    let z : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 x
    have hz0 : ⟪scatterFreeVec freeEmb z, F.toEuclideanLin (scatterFreeVec freeEmb z)⟫_ℝ = 0 := by
      rw [inner_scatterFreeVec_mul_scatterFreeVec, inner_toEuclideanLin_eq_dotProduct,
        ← star_trivial z.ofLp]
      exact h0.symm
    exact congr_arg WithLp.ofLp (hker z hz0)

end CoordinateElimination

/-! ### 3. Conjugate Gradient Solver and Convergence on the Eliminated System -/

section EliminatedConjugateGradient
variable {N K : ℕ}

/-- Exact optimal free-unknown vector `(elimMatrix freeEmb F)⁻¹ (elimLoadVec freeEmb F B yBc)`. -/
noncomputable def elimOptVec (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin K) :=
  (elimMatrix freeEmb F)⁻¹.toEuclideanLin (elimLoadVec freeEmb F B yBc)

/-- Definitional expansion of `elimOptVec`. -/
theorem elimOptVec_def (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) :
    elimOptVec freeEmb F B yBc =
      (elimMatrix freeEmb F)⁻¹.toEuclideanLin (elimLoadVec freeEmb F B yBc) := rfl

/-- The `k`-th Conjugate Gradient iterate on the eliminated linear system starting from an initial
guess `z₀` (such as a warm-start numerical approximation). -/
noncomputable def elimCGIterate (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  (elimMatrix freeEmb F).cgIterate (elimLoadVec freeEmb F B yBc) z₀ k

/-- Definitional expansion of `elimCGIterate`. -/
theorem elimCGIterate_def (freeEmb : Fin K ↪ Fin N) (F : Matrix (Fin N) (Fin N) ℝ)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) :
    elimCGIterate freeEmb F B yBc z₀ k =
      (elimMatrix freeEmb F).cgIterate (elimLoadVec freeEmb F B yBc) z₀ k := rfl

@[simp, grind =] theorem elimCGIterate_zero (freeEmb : Fin K ↪ Fin N)
    (F : Matrix (Fin N) (Fin N) ℝ) (B yBc : EuclideanSpace ℝ (Fin N))
    (z₀ : EuclideanSpace ℝ (Fin K)) : elimCGIterate freeEmb F B yBc z₀ 0 = z₀ := by
  rw [elimCGIterate_def, Matrix.cgIterate_zero]

/-- Normal-equation identity `(elimMatrix freeEmb F) (elimOptVec freeEmb F B yBc) = elimLoadVec`
when `elimMatrix freeEmb F` is positive definite. -/
theorem elimMatrix_toEuclideanLin_elimOptVec (freeEmb : Fin K ↪ Fin N)
    (F : Matrix (Fin N) (Fin N) ℝ) {B yBc : EuclideanSpace ℝ (Fin N)}
    (hPD : (elimMatrix freeEmb F).PosDef) :
    (elimMatrix freeEmb F).toEuclideanLin (elimOptVec freeEmb F B yBc) =
      elimLoadVec freeEmb F B yBc :=
  toEuclideanLin_inv_of_posDef hPD (elimLoadVec freeEmb F B yBc)

/-- Exact energy-norm excess identity for `quadFormObj F B (liftBoundaryVec freeEmb yBc z)` around
`elimOptVec`. -/
theorem quadFormObj_liftBoundaryVec_sub_elimOptVec (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm) (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin K)) :
    quadFormObj F B (liftBoundaryVec freeEmb yBc z) -
        quadFormObj F B (liftBoundaryVec freeEmb yBc (elimOptVec freeEmb F B yBc)) =
      (elimMatrix freeEmb F).energyNorm (z - elimOptVec freeEmb F B yBc) ^ 2 := by
  rw [quadFormObj_liftBoundaryVec freeEmb hSymm B yBc z,
    quadFormObj_liftBoundaryVec freeEmb hSymm B yBc (elimOptVec freeEmb F B yBc),
    add_sub_add_right_eq_sub,
    quadFormObj_sub_eq_energyNorm_sq hPD.posSemidef
      (elimMatrix_toEuclideanLin_elimOptVec freeEmb F hPD) z]

/-- Global optimality of `elimOptVec` for the constrained quadratic objective
`z ↦ quadFormObj F B (liftBoundaryVec freeEmb yBc z)`. -/
theorem quadFormObj_liftBoundaryVec_elimOptVec_le (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm) (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin K)) :
    quadFormObj F B (liftBoundaryVec freeEmb yBc (elimOptVec freeEmb F B yBc)) ≤
      quadFormObj F B (liftBoundaryVec freeEmb yBc z) := by
  linarith [quadFormObj_liftBoundaryVec_sub_elimOptVec freeEmb hSymm hPD B yBc z,
    sq_nonneg ((elimMatrix freeEmb F).energyNorm (z - elimOptVec freeEmb F B yBc))]

/-- Strict constrained optimality of `elimOptVec` against every `z ≠ elimOptVec freeEmb F B yBc`.
-/
theorem quadFormObj_liftBoundaryVec_elimOptVec_lt_of_ne (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hSymm : F.IsSymm) (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) {z : EuclideanSpace ℝ (Fin K)}
    (hz : z ≠ elimOptVec freeEmb F B yBc) :
    quadFormObj F B (liftBoundaryVec freeEmb yBc (elimOptVec freeEmb F B yBc)) <
      quadFormObj F B (liftBoundaryVec freeEmb yBc z) := by
  have hexcess := quadFormObj_liftBoundaryVec_sub_elimOptVec freeEmb hSymm hPD B yBc z
  have hpos : 0 < (elimMatrix freeEmb F).energyNorm (z - elimOptVec freeEmb F B yBc) ^ 2 :=
    sq_pos_of_ne_zero (((elimMatrix freeEmb F).energyNorm_eq_zero_iff hPD).not.mpr
      (sub_ne_zero.mpr hz))
  linarith

/-- Bridge equating the squared energy norm on `elimMatrix freeEmb F` to the full ambient `F`-form
on lifted vectors when `F` is positive semidefinite. -/
theorem energyNorm_elimMatrix_sub_sq (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hPSD : F.PosSemidef) (yBc : EuclideanSpace ℝ (Fin N)) (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    (elimMatrix freeEmb F).energyNorm (z₁ - z₂) ^ 2 =
      ⟪liftBoundaryVec freeEmb yBc z₁ - liftBoundaryVec freeEmb yBc z₂,
        F.toEuclideanLin (liftBoundaryVec freeEmb yBc z₁ - liftBoundaryVec freeEmb yBc z₂)⟫_ℝ := by
  rw [energyNorm_sq_of_posSemidef (posSemidef_elimMatrix freeEmb hPSD),
    liftBoundaryVec_sub_liftBoundaryVec, inner_scatterFreeVec_mul_scatterFreeVec]

/-- Petrov--Galerkin residual orthogonality of `elimCGIterate` over the eliminated Krylov subspace.
-/
theorem elimCGIterate_orthog (freeEmb : Fin K ↪ Fin N) {F : Matrix (Fin N) (Fin N) ℝ}
    (hPD : (elimMatrix freeEmb F).PosDef) (B yBc : EuclideanSpace ℝ (Fin N))
    (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ Module.End.krylovSubspace (elimMatrix freeEmb F).toEuclideanLin
      (elimLoadVec freeEmb F B yBc - (elimMatrix freeEmb F).toEuclideanLin z₀) k) :
    ⟪elimLoadVec freeEmb F B yBc -
        (elimMatrix freeEmb F).toEuclideanLin (elimCGIterate freeEmb F B yBc z₀ k), w⟫_ℝ = 0 := by
  rw [elimCGIterate_def]
  exact (elimMatrix freeEmb F).cgIterate_orthog hPD (elimLoadVec freeEmb F B yBc) z₀ k hw

/-- Residual-polynomial energy-norm optimality of `elimCGIterate` from any warm-start initial guess
`z₀`. -/
theorem isLeast_energyNorm_elimCGIterate_sub (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z₀ : EuclideanSpace ℝ (Fin K)) (k : ℕ) :
    IsLeast
      ((fun p : Polynomial ℝ ↦ (elimMatrix freeEmb F).energyNorm
          ((Polynomial.aeval (elimMatrix freeEmb F).toEuclideanLin p)
            (z₀ - elimOptVec freeEmb F B yBc))) '' Polynomial.residualPolySet ℝ k)
      ((elimMatrix freeEmb F).energyNorm
        (elimCGIterate freeEmb F B yBc z₀ k - elimOptVec freeEmb F B yBc)) := by
  rw [elimCGIterate_def, elimOptVec_def]
  exact (elimMatrix freeEmb F).isLeast_energyNorm_cgIterate_sub hPD
    (elimLoadVec freeEmb F B yBc) z₀ k

/-- Exact finite termination `elimCGIterate freeEmb F B yBc z₀ k = elimOptVec freeEmb F B yBc` in at
most `K` Conjugate Gradient steps (`K ≤ k`). -/
theorem elimCGIterate_eq_elimOptVec_of_le (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z₀ : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hk : K ≤ k) :
    elimCGIterate freeEmb F B yBc z₀ k = elimOptVec freeEmb F B yBc := by
  rw [elimCGIterate_def, elimOptVec_def]
  exact (elimMatrix freeEmb F).cgIterate_eq_of_card_le hPD (elimLoadVec freeEmb F B yBc) z₀
    ((Fintype.card_fin K).le.trans hk)

/-- Spectral condition-number Chebyshev convergence rate for `elimCGIterate` on a nontrivial free
space (`0 < K`). -/
theorem energyNorm_elimCGIterate_sub_le_l2CondNumber (freeEmb : Fin K ↪ Fin N)
    {F : Matrix (Fin N) (Fin N) ℝ} (hPD : (elimMatrix freeEmb F).PosDef)
    (B yBc : EuclideanSpace ℝ (Fin N)) (z₀ : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hK : 0 < K) :
    (elimMatrix freeEmb F).energyNorm
        (elimCGIterate freeEmb F B yBc z₀ k - elimOptVec freeEmb F B yBc) ≤
      2 * ((Real.sqrt (elimMatrix freeEmb F).l2CondNumber - 1) /
          (Real.sqrt (elimMatrix freeEmb F).l2CondNumber + 1)) ^ k *
        (elimMatrix freeEmb F).energyNorm (z₀ - elimOptVec freeEmb F B yBc) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [elimCGIterate_def, elimOptVec_def]
  exact (elimMatrix freeEmb F).energyNorm_cgIterate_sub_le_l2CondNumber hPD
    (elimLoadVec freeEmb F B yBc) z₀ k

end EliminatedConjugateGradient

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete constrained-system witness on `Fin 3` with two free coordinates (`Fin 2 ↪ Fin 3`) and a
prescribed boundary value at coordinate `0`: `F = diagonal ![2, 4, 1]` is positive definite, its
eliminated matrix `diagonal ![4, 1]` is positive definite, `elimOptVec` strictly minimizes the
lifted quadratic functional, the `0`-th CG iterate from `0` is not exact, and the `2`-nd CG iterate
equals `elimOptVec`. -/
theorem exists_elimCGIterate_fin_three :
    ∃ (freeEmb : Fin 2 ↪ Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ) (B yBc : EuclideanSpace ℝ (Fin 3)),
      F.PosDef ∧ (elimMatrix freeEmb F).PosDef ∧ (∀ j : Fin 2, yBc.ofLp (freeEmb j) = 0) ∧
        yBc ≠ 0 ∧ elimCGIterate freeEmb F B yBc 0 0 ≠ elimOptVec freeEmb F B yBc ∧
        elimCGIterate freeEmb F B yBc 0 2 = elimOptVec freeEmb F B yBc ∧
        quadFormObj F B (liftBoundaryVec freeEmb yBc (elimOptVec freeEmb F B yBc)) <
          quadFormObj F B (liftBoundaryVec freeEmb yBc 0) := by
  let freeEmb : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 1]
  let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 1]
  let yBc : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 3
  have hF_pd : F.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have helim_pd : (elimMatrix freeEmb F).PosDef := posDef_elimMatrix_of_posDef freeEmb hF_pd
  have hyBc_free : ∀ j : Fin 2, yBc.ofLp (freeEmb j) = 0 := fun j ↦ by
    fin_cases j <;> simp [yBc, freeEmb]
  have hyBc_ne : yBc ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [yBc] at h0
  have hopt_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ elimOptVec freeEmb F B yBc := fun h0 ↦ by
    have hload := elimMatrix_toEuclideanLin_elimOptVec freeEmb F helim_pd (B := B) (yBc := yBc)
    rw [← h0, map_zero] at hload
    have h0' := congr_fun (congr_arg WithLp.ofLp hload.symm) 0
    simp [elimLoadVec_def, B, yBc, F, freeEmb, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec_diagonal] at h0'
  refine ⟨freeEmb, F, B, yBc, hF_pd, helim_pd, hyBc_free, hyBc_ne, ?_,
    elimCGIterate_eq_elimOptVec_of_le freeEmb helim_pd B yBc 0 le_rfl,
    quadFormObj_liftBoundaryVec_elimOptVec_lt_of_ne freeEmb
      (Matrix.isHermitian_iff_isSymm.mp hF_pd.isHermitian) helim_pd B yBc hopt_ne⟩
  rw [elimCGIterate_zero]; exact hopt_ne

end NonVacuityWitness

end Papers.arxiv_1805_01085
