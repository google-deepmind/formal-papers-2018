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

public import PaperLib.NumericalAnalysis.Interpolation.HermiteSpline
public import PaperLib.Order.Interval.Subdivision
public import Papers.arxiv_1805_01085.LinearODEDefect

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Element Residual Matrices, Element Gram Matrix, and Quadratic Residual Identity

Element-level discretization of the $L^2$ linear ODE residual functional for $C^1$ Hermite cubic
splines: nodal index equivalences and vector packing, subinterval splitting of `residualErrorSq` and
`residualError`, element matrices $a_i, b_i, c_i, d_i$, element Gram matrix $F_i$ and load vector
$B_i$, the exact element quadratic identity, symmetry and positive semidefiniteness of $F_i$, and
positive definiteness of $F_i$ for invertible constant $A_0$.

## Main declarations

- `Papers.arxiv_1805_01085.elemIdxEquiv`, `packElemVec`, `elemVecBlock`,
  `inner_packElemVec`, `norm_sq_packElemVec`, `packElemVec_eq_zero_iff`, `globalIdxEquiv`,
  `packGlobalVec`, `globalVecVal`, `globalVecDeriv`, `elemToGlobalIdx`, `extractElemVec`.
- `Papers.arxiv_1805_01085.residualErrorSq_eq_sum_subintervals`,
  `residualError_eq_sqrt_sum_subintervals`.
- `Papers.arxiv_1805_01085.elemMatA`, `elemMatB`, `elemMatC`, `elemMatD`,
  `elemBlockOp`, `odeResidual_hermiteCubicPiece_eq`, `odeResidual_hermiteCubicPiece_eq_elemBlockOp`.
- `Papers.arxiv_1805_01085.elemGramMatrix`, `elemGramMatrix_block`, `elemLoadVec`,
  `elemLoadVec_block`, `vecMul_elemBlockOp_eq_transpose_mulVec`,
  `exists_nonSymm_elemMatA_transpose_mulVec_ne`, `residualErrorSq_hermiteCubicPiece_eq_quadratic`,
  `residualErrorSq_hermiteCubicPiece_eq_dotProduct`, `inner_elemGramMatrix_eq_residualErrorSq`,
  `inner_elemGramMatrix_packElemVec`, `isSymm_elemGramMatrix`, `isHermitian_elemGramMatrix`,
  `posSemidef_elemGramMatrix`, `posDef_elemGramMatrix_of_const_isUnit`,
  `posDef_elemGramMatrix_of_const_isUnit_det`, `posDef_elemGramMatrix_rcNetwork`,
  `not_posDef_elemGramMatrix_zero`.

## Source correspondence

Section 3 (first half) of Wenqiang Yang, Wenyuan Wu, and Robert M. Corless, *SHORT-MT:
Optimal Solution of Linear Ordinary Differential Equations by Conjugate Gradient Method*,
`arXiv:1805.01085v2`: Eq. (4) (`residualErrorSq_eq_sum_subintervals`,
`residualError_eq_sqrt_sum_subintervals`), element matrices $\bm{a}_i, \bm{b}_i, \bm{c}_i, \bm{d}_i$
(`elemMatA`..`elemMatD`, `elemBlockOp`, `odeResidual_hermiteCubicPiece_eq`), and Eq. (5)
($\bm{F}_i$, $\bm{B}_i$, quadratic identity, positivity: `elemGramMatrix`, `elemGramMatrix_block`,
`elemLoadVec`, `residualErrorSq_hermiteCubicPiece_eq_quadratic`, `isSymm_elemGramMatrix`,
`posSemidef_elemGramMatrix`, `posDef_elemGramMatrix_of_const_isUnit`).

## Formalization Notes

In Eq. (5) (`Refine_5.17.tex`, lines 166–171, `arXiv:1805.01085v2`), the $4n$-dimensional column
vector $\bm{B}_i$ in $\bm{B}_i^T \bm{y}_i$ requires blockwise transposes
$(\bm{a}_i^T \bm{q}; \bm{b}_i^T \bm{q}; \bm{c}_i^T \bm{q}; \bm{d}_i^T \bm{q})$ (`elemLoadVec_block`,
`vecMul_elemBlockOp_eq_transpose_mulVec`); omitting the block transposes differs for non-symmetric
$\bm{A}$ (`exists_nonSymm_elemMatA_transpose_mulVec_ne`).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_1805_01085

/-! ### 1. Nodal Index Equivalences and Vector Packing -/

/-- Equivalence `(Fin 4 × Fin n) ≃ Fin (4 * n)` sending `(b, r) ↦ b * n + r`. -/
def elemIdxEquiv (n : ℕ) : (Fin 4 × Fin n) ≃ Fin (4 * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun p :=
    (⟨p.val / n, Nat.div_lt_of_lt_mul (mul_comm 4 n ▸ p.isLt)⟩,
     ⟨p.val % n, Nat.mod_lt _
       (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt))⟩)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le p.2.val) p.2.isLt
    ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv p := by ext; dsimp only; rw [mul_comm, Nat.div_add_mod]
@[simp, grind =] theorem elemIdxEquiv_apply (n : ℕ) (p : Fin 4 × Fin n) : elemIdxEquiv n p =
    ⟨p.1.val * n + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩ := rfl
@[simp, grind =] theorem elemIdxEquiv_symm_apply (n : ℕ) (p : Fin (4 * n)) :
    (elemIdxEquiv n).symm p = (⟨p.val / n, Nat.div_lt_of_lt_mul (mul_comm 4 n ▸ p.isLt)⟩,
      ⟨p.val % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le p.val)
        p.isLt))⟩) := rfl

section ElemPacking
variable {n : ℕ}

/-- Packs `(xi, dxi, xip1, dxip1)` into a `4n`-dimensional Euclidean vector. -/
noncomputable def packElemVec (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (4 * n)) :=
  WithLp.toLp 2 fun p ↦ (![xi, dxi, xip1, dxip1] ((elemIdxEquiv n).symm p).1).ofLp
    ((elemIdxEquiv n).symm p).2
theorem packElemVec_def (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    packElemVec xi dxi xip1 dxip1 = WithLp.toLp 2 fun p ↦
      (![xi, dxi, xip1, dxip1] ((elemIdxEquiv n).symm p).1).ofLp
        ((elemIdxEquiv n).symm p).2 := rfl

/-- Extracts block `b : Fin 4` (`0 ↦ xᵢ`, `1 ↦ x'ᵢ`, `2 ↦ xᵢ₊₁`, `3 ↦ x'ᵢ₊₁`) from `y`. -/
noncomputable def elemVecBlock (y : EuclideanSpace ℝ (Fin (4 * n))) (b : Fin 4) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦ y.ofLp (elemIdxEquiv n (b, r))
theorem elemVecBlock_def (y : EuclideanSpace ℝ (Fin (4 * n))) (b : Fin 4) :
    elemVecBlock y b = WithLp.toLp 2 fun r ↦ y.ofLp (elemIdxEquiv n (b, r)) := rfl
@[simp, grind =] theorem elemVecBlock_apply (y : EuclideanSpace ℝ (Fin (4 * n))) (b : Fin 4)
    (r : Fin n) : (elemVecBlock y b).ofLp r = y.ofLp (elemIdxEquiv n (b, r)) := rfl

section ElemVars
variable (xi dxi xip1 dxip1 x₁ dx₁ u₁ du₁ x₂ dx₂ u₂ du₂ : EuclideanSpace ℝ (Fin n))
  (y y₁ y₂ : EuclideanSpace ℝ (Fin (4 * n))) (b : Fin 4) (c : ℝ)

/-- General block extraction from `packElemVec`. -/
theorem elemVecBlock_packElemVec :
    elemVecBlock (packElemVec xi dxi xip1 dxip1) b = ![xi, dxi, xip1, dxip1] b := by
  ext r; simp only [elemVecBlock_def, packElemVec_def, WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]
@[simp, grind =] theorem elemVecBlock_packElemVec_zero :
    elemVecBlock (packElemVec xi dxi xip1 dxip1) 0 = xi := by rw [elemVecBlock_packElemVec]; rfl
@[simp, grind =] theorem elemVecBlock_packElemVec_one :
    elemVecBlock (packElemVec xi dxi xip1 dxip1) 1 = dxi := by rw [elemVecBlock_packElemVec]; rfl
@[simp, grind =] theorem elemVecBlock_packElemVec_two :
    elemVecBlock (packElemVec xi dxi xip1 dxip1) 2 = xip1 := by rw [elemVecBlock_packElemVec]; rfl
@[simp, grind =] theorem elemVecBlock_packElemVec_three :
    elemVecBlock (packElemVec xi dxi xip1 dxip1) 3 = dxip1 := by rw [elemVecBlock_packElemVec]; rfl
@[simp, grind =] theorem packElemVec_elemVecBlock :
    packElemVec (elemVecBlock y 0) (elemVecBlock y 1) (elemVecBlock y 2) (elemVecBlock y 3) =
      y := by
  ext p; obtain ⟨⟨b₀, r⟩, rfl⟩ := (elemIdxEquiv n).surjective p
  simp only [packElemVec_def, WithLp.ofLp_toLp]; rw [Equiv.symm_apply_apply]; fin_cases b₀ <;> rfl
@[simp, grind =] theorem elemVecBlock_zero : elemVecBlock (n := n) 0 b = 0 := by ext; rfl
@[simp, grind =] theorem elemVecBlock_add :
    elemVecBlock (y₁ + y₂) b = elemVecBlock y₁ b + elemVecBlock y₂ b := by ext; rfl
@[simp, grind =] theorem elemVecBlock_neg : elemVecBlock (-y) b = -elemVecBlock y b := by ext; rfl
@[simp, grind =] theorem elemVecBlock_sub :
    elemVecBlock (y₁ - y₂) b = elemVecBlock y₁ b - elemVecBlock y₂ b := by ext; rfl
@[simp, grind =] theorem elemVecBlock_smul : elemVecBlock (c • y) b = c • elemVecBlock y b := by
  ext; rfl
@[simp, grind =] theorem packElemVec_zero : packElemVec (n := n) 0 0 0 0 = 0 := by
  simpa using packElemVec_elemVecBlock (0 : EuclideanSpace ℝ (Fin (4 * n)))
@[simp, grind =] theorem packElemVec_add :
    packElemVec (x₁ + x₂) (dx₁ + dx₂) (u₁ + u₂) (du₁ + du₂) =
      packElemVec x₁ dx₁ u₁ du₁ + packElemVec x₂ dx₂ u₂ du₂ := by
  simpa using packElemVec_elemVecBlock (packElemVec x₁ dx₁ u₁ du₁ + packElemVec x₂ dx₂ u₂ du₂)
@[simp, grind =] theorem packElemVec_neg :
    packElemVec (-xi) (-dxi) (-xip1) (-dxip1) = -packElemVec xi dxi xip1 dxip1 := by
  simpa using packElemVec_elemVecBlock (-packElemVec xi dxi xip1 dxip1)
@[simp, grind =] theorem packElemVec_sub :
    packElemVec (x₁ - x₂) (dx₁ - dx₂) (u₁ - u₂) (du₁ - du₂) =
      packElemVec x₁ dx₁ u₁ du₁ - packElemVec x₂ dx₂ u₂ du₂ := by
  simpa using packElemVec_elemVecBlock (packElemVec x₁ dx₁ u₁ du₁ - packElemVec x₂ dx₂ u₂ du₂)
@[simp, grind =] theorem packElemVec_smul :
    packElemVec (c • xi) (c • dxi) (c • xip1) (c • dxip1) = c • packElemVec xi dxi xip1 dxip1 := by
  simpa using packElemVec_elemVecBlock (c • packElemVec xi dxi xip1 dxip1)

/-- Inner product of two packed $4n$-element vectors splits over the four $n$-blocks. -/
theorem inner_packElemVec : ⟪packElemVec x₁ dx₁ u₁ du₁, packElemVec x₂ dx₂ u₂ du₂⟫_ℝ =
    ⟪x₁, x₂⟫_ℝ + ⟪dx₁, dx₂⟫_ℝ + ⟪u₁, u₂⟫_ℝ + ⟪du₁, du₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← (elemIdxEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, packElemVec_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]; rfl

/-- Squared Euclidean norm of `packElemVec` equals the sum of its four block norm-squares. -/
theorem norm_sq_packElemVec :
    ‖packElemVec xi dxi xip1 dxip1‖ ^ 2 = ‖xi‖ ^ 2 + ‖dxi‖ ^ 2 + ‖xip1‖ ^ 2 + ‖dxip1‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_packElemVec]
@[simp, grind =] theorem packElemVec_eq_zero_iff :
    packElemVec xi dxi xip1 dxip1 = 0 ↔ xi = 0 ∧ dxi = 0 ∧ xip1 = 0 ∧ dxip1 = 0 := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun z ↦ elemVecBlock z 0) h
    · simpa using congrArg (fun z ↦ elemVecBlock z 1) h
    · simpa using congrArg (fun z ↦ elemVecBlock z 2) h
    · simpa using congrArg (fun z ↦ elemVecBlock z 3) h
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact packElemVec_zero
end ElemVars
end ElemPacking

/-- Equivalence `(Fin (m + 1) × Fin 2 × Fin n) ≃ Fin (2 * n * (m + 1))` via `(2*k+d)*n + r`. -/
def globalIdxEquiv (n m : ℕ) : (Fin (m + 1) × Fin 2 × Fin n) ≃ Fin (2 * n * (m + 1)) where
  toFun p := ⟨(2 * p.1.val + p.2.1.val) * n + p.2.2.val, by
    have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; nlinarith⟩
  invFun p :=
    (⟨(p.val / n) / 2, by rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by
      have := p.isLt; nlinarith)⟩,
     ⟨(p.val / n) % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨p.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hn ↦ by have hp := p.isLt; simp [hn] at hp)⟩)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le p.2.2.val) p.2.2.isLt
    have hdiv : ((2 * p.1.val + p.2.1.val) * n + p.2.2.val) / n = 2 * p.1.val + p.2.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.2.isLt, Nat.zero_add]
    ext <;> dsimp only
    · rw [hdiv, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
        Nat.div_eq_of_lt p.2.1.isLt, Nat.zero_add]
    · rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.1.isLt]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2.isLt]
  right_inv p := by ext; dsimp only; rw [Nat.div_add_mod, Nat.div_add_mod']
@[simp, grind =] theorem globalIdxEquiv_apply (n m : ℕ) (p : Fin (m + 1) × Fin 2 × Fin n) :
    globalIdxEquiv n m p = ⟨(2 * p.1.val + p.2.1.val) * n + p.2.2.val, by
      have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; nlinarith⟩ := rfl
@[simp, grind =] theorem globalIdxEquiv_symm_apply (n m : ℕ) (p : Fin (2 * n * (m + 1))) :
    (globalIdxEquiv n m).symm p =
      (⟨(p.val / n) / 2, by rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by
        have := p.isLt; nlinarith)⟩, ⟨(p.val / n) % 2, Nat.mod_lt _ (by decide)⟩,
       ⟨p.val % n, Nat.mod_lt _
         (Nat.pos_of_ne_zero fun hn ↦ by have hp := p.isLt; simp [hn] at hp)⟩) := rfl

/-- The first $n$ global indices `(0, 0, r)` occupy coordinates `0 .. n - 1` ($x_0$). -/
theorem globalIdxEquiv_zero_zero_val (n m : ℕ) (r : Fin n) :
    (globalIdxEquiv n m (0, 0, r)).val = r.val := by simp

/-- Embedding from element `i : Fin m` indices `Fin (4 * n)` into `Fin (2 * n * (m + 1))`. -/
def elemToGlobalIdx (n : ℕ) {m : ℕ} (i : Fin m) : Fin (4 * n) ↪ Fin (2 * n * (m + 1)) where
  toFun p := ⟨2 * i.val * n + p.val, by have := i.isLt; have := p.isLt; nlinarith⟩
  inj' p₁ p₂ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
@[simp, grind =] theorem elemToGlobalIdx_apply (n : ℕ) {m : ℕ} (i : Fin m) (p : Fin (4 * n)) :
    elemToGlobalIdx n i p =
      ⟨2 * i.val * n + p.val, by have := i.isLt; have := p.isLt; nlinarith⟩ := rfl

section GlobalPacking
variable {n m : ℕ}

/-- Packs nodal value and derivative families `x, dx` into a `2n(m+1)`-dimensional global vector. -/
noncomputable def packGlobalVec (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * n * (m + 1))) :=
  WithLp.toLp 2 fun p ↦ (![x ((globalIdxEquiv n m).symm p).1,
    dx ((globalIdxEquiv n m).symm p).1] ((globalIdxEquiv n m).symm p).2.1).ofLp
      ((globalIdxEquiv n m).symm p).2.2
theorem packGlobalVec_def (x dx : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    packGlobalVec x dx = WithLp.toLp 2 fun p ↦
      (![x ((globalIdxEquiv n m).symm p).1,
        dx ((globalIdxEquiv n m).symm p).1] ((globalIdxEquiv n m).symm p).2.1).ofLp
          ((globalIdxEquiv n m).symm p).2.2 := rfl

/-- Extracts nodal value $x_k$ at node `k : Fin (m + 1)` from global vector `y`. -/
noncomputable def globalVecVal (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦ y.ofLp (globalIdxEquiv n m (k, 0, r))
theorem globalVecVal_def (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    globalVecVal y k = WithLp.toLp 2 fun r ↦ y.ofLp (globalIdxEquiv n m (k, 0, r)) := rfl

/-- Extracts nodal derivative $x'_k$ at node `k : Fin (m + 1)` from global vector `y`. -/
noncomputable def globalVecDeriv (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦ y.ofLp (globalIdxEquiv n m (k, 1, r))
theorem globalVecDeriv_def (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) :
    globalVecDeriv y k = WithLp.toLp 2 fun r ↦ y.ofLp (globalIdxEquiv n m (k, 1, r)) := rfl

/-- Extracts local $4n$-element vector `(xᵢ, x'ᵢ, xᵢ₊₁, x'ᵢ₊₁)` on element `i : Fin m`. -/
noncomputable def extractElemVec (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (i : Fin m) :
    EuclideanSpace ℝ (Fin (4 * n)) := WithLp.toLp 2 fun p ↦ y.ofLp (elemToGlobalIdx n i p)
theorem extractElemVec_def (y : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (i : Fin m) :
    extractElemVec y i = WithLp.toLp 2 fun p ↦ y.ofLp (elemToGlobalIdx n i p) := rfl

section GlobalVars
variable (x dx x₁ dx₁ x₂ dx₂ : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
  (y y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n * (m + 1)))) (k : Fin (m + 1)) (i : Fin m)
  (r : Fin n) (c : ℝ)
@[simp, grind =] theorem globalVecVal_packGlobalVec :
    globalVecVal (packGlobalVec x dx) k = x k := by
  ext s; simp only [globalVecVal_def, packGlobalVec_def, WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem globalVecDeriv_packGlobalVec :
    globalVecDeriv (packGlobalVec x dx) k = dx k := by
  ext s; simp only [globalVecDeriv_def, packGlobalVec_def, WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem packGlobalVec_globalVecVal_deriv :
    packGlobalVec (globalVecVal y) (globalVecDeriv y) = y := by
  ext p; obtain ⟨⟨k₀, d, s⟩, rfl⟩ := (globalIdxEquiv n m).surjective p
  simp only [packGlobalVec_def, WithLp.ofLp_toLp]; rw [Equiv.symm_apply_apply]; fin_cases d <;> rfl
@[simp, grind =] theorem globalVecVal_zero : globalVecVal (n := n) (m := m) 0 k = 0 := by ext; rfl
@[simp, grind =] theorem globalVecVal_add :
    globalVecVal (y₁ + y₂) k = globalVecVal y₁ k + globalVecVal y₂ k := by ext; rfl
@[simp, grind =] theorem globalVecVal_neg : globalVecVal (-y) k = -globalVecVal y k := by ext; rfl
@[simp, grind =] theorem globalVecVal_sub :
    globalVecVal (y₁ - y₂) k = globalVecVal y₁ k - globalVecVal y₂ k := by ext; rfl
@[simp, grind =] theorem globalVecVal_smul : globalVecVal (c • y) k = c • globalVecVal y k := by
  ext; rfl
@[simp, grind =] theorem globalVecDeriv_zero : globalVecDeriv (n := n) (m := m) 0 k = 0 := by
  ext; rfl
@[simp, grind =] theorem globalVecDeriv_add :
    globalVecDeriv (y₁ + y₂) k = globalVecDeriv y₁ k + globalVecDeriv y₂ k := by ext; rfl
@[simp, grind =] theorem globalVecDeriv_neg : globalVecDeriv (-y) k = -globalVecDeriv y k := by
  ext; rfl
@[simp, grind =] theorem globalVecDeriv_sub :
    globalVecDeriv (y₁ - y₂) k = globalVecDeriv y₁ k - globalVecDeriv y₂ k := by ext; rfl
@[simp, grind =] theorem globalVecDeriv_smul :
    globalVecDeriv (c • y) k = c • globalVecDeriv y k := by ext; rfl
@[simp, grind =] theorem packGlobalVec_zero : packGlobalVec (n := n) (m := m) 0 0 = 0 := by
  ext p; simp only [packGlobalVec_def, WithLp.ofLp_toLp, PiLp.zero_apply]
  rcases ((globalIdxEquiv n m).symm p).2.1 with ⟨_ | _ | l, hl⟩ <;> [rfl; rfl; omega]
@[simp, grind =] theorem packGlobalVec_add :
    packGlobalVec (x₁ + x₂) (dx₁ + dx₂) = packGlobalVec x₁ dx₁ + packGlobalVec x₂ dx₂ := by
  ext p; simp only [packGlobalVec_def, WithLp.ofLp_toLp, PiLp.add_apply]
  rcases ((globalIdxEquiv n m).symm p).2.1 with ⟨_ | _ | l, hl⟩ <;> [rfl; rfl; omega]
@[simp, grind =] theorem packGlobalVec_neg : packGlobalVec (-x) (-dx) = -packGlobalVec x dx := by
  ext p; simp only [packGlobalVec_def, WithLp.ofLp_toLp, PiLp.neg_apply]
  rcases ((globalIdxEquiv n m).symm p).2.1 with ⟨_ | _ | l, hl⟩ <;> [rfl; rfl; omega]
@[simp, grind =] theorem packGlobalVec_sub :
    packGlobalVec (x₁ - x₂) (dx₁ - dx₂) = packGlobalVec x₁ dx₁ - packGlobalVec x₂ dx₂ := by
  ext p; simp only [packGlobalVec_def, WithLp.ofLp_toLp, PiLp.sub_apply]
  rcases ((globalIdxEquiv n m).symm p).2.1 with ⟨_ | _ | l, hl⟩ <;> [rfl; rfl; omega]
@[simp, grind =] theorem packGlobalVec_smul :
    packGlobalVec (c • x) (c • dx) = c • packGlobalVec x dx := by
  ext p; simp only [packGlobalVec_def, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
  rcases ((globalIdxEquiv n m).symm p).2.1 with ⟨_ | _ | l, hl⟩ <;> [rfl; rfl; omega]
@[simp, grind =] theorem packGlobalVec_eq_zero_iff : packGlobalVec x dx = 0 ↔ x = 0 ∧ dx = 0 := by
  constructor
  · intro h; constructor <;> ext k₀ s
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp s)
        (congrArg (fun z ↦ globalVecVal z k₀) h)
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp s)
        (congrArg (fun z ↦ globalVecDeriv z k₀) h)
  · rintro ⟨rfl, rfl⟩; exact packGlobalVec_zero

/-- Compatibility of `elemToGlobalIdx` with `elemIdxEquiv` and `globalIdxEquiv` on block `0`. -/
theorem elemToGlobalIdx_elemIdxEquiv_zero : elemToGlobalIdx n i (elemIdxEquiv n (0, r)) =
    globalIdxEquiv n m (i.castSucc, 0, r) := by ext; simp
/-- Compatibility of `elemToGlobalIdx` with `elemIdxEquiv` and `globalIdxEquiv` on block `1`. -/
theorem elemToGlobalIdx_elemIdxEquiv_one : elemToGlobalIdx n i (elemIdxEquiv n (1, r)) =
    globalIdxEquiv n m (i.castSucc, 1, r) := by ext; simp; ring
/-- Compatibility of `elemToGlobalIdx` with `elemIdxEquiv` and `globalIdxEquiv` on block `2`. -/
theorem elemToGlobalIdx_elemIdxEquiv_two : elemToGlobalIdx n i (elemIdxEquiv n (2, r)) =
    globalIdxEquiv n m (i.succ, 0, r) := by ext; simp; ring
/-- Compatibility of `elemToGlobalIdx` with `elemIdxEquiv` and `globalIdxEquiv` on block `3`. -/
theorem elemToGlobalIdx_elemIdxEquiv_three : elemToGlobalIdx n i (elemIdxEquiv n (3, r)) =
    globalIdxEquiv n m (i.succ, 1, r) := by ext; simp; ring
@[simp, grind =] theorem extractElemVec_packGlobalVec :
    extractElemVec (packGlobalVec x dx) i =
      packElemVec (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) := by
  ext p; obtain ⟨⟨b, s⟩, rfl⟩ := (elemIdxEquiv n).surjective p
  simp only [extractElemVec_def, packElemVec_def, WithLp.ofLp_toLp]; rw [Equiv.symm_apply_apply]
  rcases b with ⟨_ | _ | _ | _ | l, hl⟩
  · change (packGlobalVec x dx).ofLp (elemToGlobalIdx n i (elemIdxEquiv n (0, s))) = _
    rw [elemToGlobalIdx_elemIdxEquiv_zero, packGlobalVec_def, WithLp.ofLp_toLp,
      Equiv.symm_apply_apply]; rfl
  · change (packGlobalVec x dx).ofLp (elemToGlobalIdx n i (elemIdxEquiv n (1, s))) = _
    rw [elemToGlobalIdx_elemIdxEquiv_one, packGlobalVec_def, WithLp.ofLp_toLp,
      Equiv.symm_apply_apply]; rfl
  · change (packGlobalVec x dx).ofLp (elemToGlobalIdx n i (elemIdxEquiv n (2, s))) = _
    rw [elemToGlobalIdx_elemIdxEquiv_two, packGlobalVec_def, WithLp.ofLp_toLp,
      Equiv.symm_apply_apply]; rfl
  · change (packGlobalVec x dx).ofLp (elemToGlobalIdx n i (elemIdxEquiv n (3, s))) = _
    rw [elemToGlobalIdx_elemIdxEquiv_three, packGlobalVec_def, WithLp.ofLp_toLp,
      Equiv.symm_apply_apply]; rfl
  · omega
@[simp, grind =] theorem extractElemVec_zero : extractElemVec (n := n) (m := m) 0 i = 0 := by
  ext; rfl
@[simp, grind =] theorem extractElemVec_add :
    extractElemVec (y₁ + y₂) i = extractElemVec y₁ i + extractElemVec y₂ i := by ext; rfl
@[simp, grind =] theorem extractElemVec_neg : extractElemVec (-y) i = -extractElemVec y i := by
  ext; rfl
@[simp, grind =] theorem extractElemVec_sub :
    extractElemVec (y₁ - y₂) i = extractElemVec y₁ i - extractElemVec y₂ i := by ext; rfl
@[simp, grind =] theorem extractElemVec_smul :
    extractElemVec (c • y) i = c • extractElemVec y i := by ext; rfl
end GlobalVars
end GlobalPacking

/-! ### 2. Subinterval Splitting of `residualErrorSq` and `residualError` -/

section SubintervalSplitting
variable {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {q xApprox : ℝ → EuclideanSpace ℝ (Fin n)}
  {s : Fin (m + 1) → ℝ} {a b : ℝ}

/-- **Subinterval splitting of squared residual error** over any strict interval subdivision `s`
of `[a, b]` with continuous `A`, `q` and $C^1$ curve `xApprox`. -/
theorem residualErrorSq_eq_sum_subintervals (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx : ContDiffOn ℝ 1 xApprox (Icc a b)) :
    residualErrorSq A q a b xApprox =
      ∑ i : Fin m, residualErrorSq A q (s i.castSucc) (s i.succ) xApprox := by
  let g : ℝ → ℝ := fun t ↦ ⟪odeResidual A q a b xApprox t, odeResidual A q a b xApprox t⟫_ℝ
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuousOn_odeResidual hA hq hx).inner (continuousOn_odeResidual hA hq hx)
  let sNat : ℕ → ℝ := fun k ↦ if hk : k ≤ m then s ⟨k, Nat.lt_succ_of_le hk⟩ else b
  have hs0 : sNat 0 = a := by
    simp only [sNat, Nat.zero_le, ↓reduceDIte]; exact hs.isIntervalSubdivision.apply_zero
  have hsm : sNat m = b := by
    simp only [sNat, le_rfl, ↓reduceDIte]; exact hs.isIntervalSubdivision.apply_last
  have hint : ∀ k < m, IntervalIntegrable g volume (sNat k) (sNat (k + 1)) := fun k hk ↦ by
    let i : Fin m := ⟨k, hk⟩
    rw [show sNat k = s i.castSucc by simp [sNat, hk.le, i],
      show sNat (k + 1) = s i.succ by simp [sNat, hk, i]]
    exact (hg_cont.mono (Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hs.isIntervalSubdivision.mem_Icc i.succ).2)).intervalIntegrable_of_Icc
      (hs.apply_castSucc_lt_succ i).le
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hs0, hsm] at hsplit; rw [residualErrorSq_def, ← hsplit]; symm
  let F : ℕ → ℝ := fun k ↦ if hk : k < m then
    residualErrorSq A q (s ⟨k, Nat.lt_succ_of_le hk.le⟩) (s ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      xApprox else 0
  rw [Finset.sum_congr rfl (fun i _ ↦ (by dsimp only [F]; rw [dite_eq_left i.isLt]; rfl :
    residualErrorSq A q (s i.castSucc) (s i.succ) xApprox = F i.val)),
    Fin.sum_univ_eq_sum_range F m]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk; let i : Fin m := ⟨k, hkm⟩
  dsimp only [F]
  rw [dite_eq_left hkm, show sNat k = s i.castSucc by simp [sNat, hkm.le, i],
    show sNat (k + 1) = s i.succ by simp [sNat, hkm, i]]
  change residualErrorSq A q (s i.castSucc) (s i.succ) xApprox = _; rw [residualErrorSq_def]
  refine intervalIntegral.integral_congr_Ioo_of_le (hs.apply_castSucc_lt_succ i).le fun t ht ↦ ?_
  have hsub_ab : Icc a b ∈ 𝓝 t :=
    Icc_mem_nhds ((hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans_lt ht.1)
      (ht.2.trans_le (hs.isIntervalSubdivision.mem_Icc i.succ).2)
  dsimp only [g]; rw [odeResidual_def, odeResidual_def,
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), derivWithin_of_mem_nhds hsub_ab]

/-- **Subinterval splitting of $L^2$ residual error** over a strict interval subdivision. -/
theorem residualError_eq_sqrt_sum_subintervals (hs : Order.IsStrictIntervalSubdivision s a b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx : ContDiffOn ℝ 1 xApprox (Icc a b)) :
    residualError A q a b xApprox =
      Real.sqrt (∑ i : Fin m, residualErrorSq A q (s i.castSucc) (s i.succ) xApprox) := by
  rw [residualError_def, residualErrorSq_eq_sum_subintervals hs hA hq hx]
end SubintervalSplitting

/-! ### 3. Element Residual Matrices and Exact Element Residual Identity -/

section ElementMatrices
variable {n : ℕ}

section Pointwise
variable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ t : ℝ)

/-- Element residual matrix $a_i(t) = \frac{\alpha_0'(\tau)}{h} I - \alpha_0(\tau) A(t)$. -/
noncomputable def elemMatA : Matrix (Fin n) (Fin n) ℝ :=
  (NumericalAnalysis.hermiteH00Deriv ((t - t₀) / (t₁ - t₀)) / (t₁ - t₀)) •
      (1 : Matrix (Fin n) (Fin n) ℝ) -
    NumericalAnalysis.hermiteH00 ((t - t₀) / (t₁ - t₀)) • A t
/-- Element residual matrix $b_i(t) = \alpha_1'(\tau) I - h \alpha_1(\tau) A(t)$. -/
noncomputable def elemMatB : Matrix (Fin n) (Fin n) ℝ :=
  NumericalAnalysis.hermiteH10Deriv ((t - t₀) / (t₁ - t₀)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    ((t₁ - t₀) * NumericalAnalysis.hermiteH10 ((t - t₀) / (t₁ - t₀))) • A t
/-- Element residual matrix $c_i(t) = \frac{\beta_0'(\tau)}{h} I - \beta_0(\tau) A(t)$. -/
noncomputable def elemMatC : Matrix (Fin n) (Fin n) ℝ :=
  (NumericalAnalysis.hermiteH01Deriv ((t - t₀) / (t₁ - t₀)) / (t₁ - t₀)) •
      (1 : Matrix (Fin n) (Fin n) ℝ) -
    NumericalAnalysis.hermiteH01 ((t - t₀) / (t₁ - t₀)) • A t
/-- Element residual matrix $d_i(t) = \beta_1'(\tau) I - h \beta_1(\tau) A(t)$. -/
noncomputable def elemMatD : Matrix (Fin n) (Fin n) ℝ :=
  NumericalAnalysis.hermiteH11Deriv ((t - t₀) / (t₁ - t₀)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    ((t₁ - t₀) * NumericalAnalysis.hermiteH11 ((t - t₀) / (t₁ - t₀))) • A t

theorem elemMatA_def : elemMatA A t₀ t₁ t =
    (NumericalAnalysis.hermiteH00Deriv ((t - t₀) / (t₁ - t₀)) / (t₁ - t₀)) •
      (1 : Matrix (Fin n) (Fin n) ℝ) -
      NumericalAnalysis.hermiteH00 ((t - t₀) / (t₁ - t₀)) • A t := rfl
theorem elemMatB_def : elemMatB A t₀ t₁ t =
    NumericalAnalysis.hermiteH10Deriv ((t - t₀) / (t₁ - t₀)) •
    (1 : Matrix (Fin n) (Fin n) ℝ) -
    ((t₁ - t₀) * NumericalAnalysis.hermiteH10 ((t - t₀) / (t₁ - t₀))) • A t := rfl
theorem elemMatC_def : elemMatC A t₀ t₁ t =
    (NumericalAnalysis.hermiteH01Deriv ((t - t₀) / (t₁ - t₀)) / (t₁ - t₀)) •
      (1 : Matrix (Fin n) (Fin n) ℝ) -
      NumericalAnalysis.hermiteH01 ((t - t₀) / (t₁ - t₀)) • A t := rfl
theorem elemMatD_def : elemMatD A t₀ t₁ t =
    NumericalAnalysis.hermiteH11Deriv ((t - t₀) / (t₁ - t₀)) •
    (1 : Matrix (Fin n) (Fin n) ℝ) -
    ((t₁ - t₀) * NumericalAnalysis.hermiteH11 ((t - t₀) / (t₁ - t₀))) • A t := rfl

/-- Assembled $n \times 4n$ element residual operator $[a_i, b_i, c_i, d_i]$. -/
noncomputable def elemBlockOp : Matrix (Fin n) (Fin (4 * n)) ℝ := fun row col ↦
  ![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t, elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t]
    ((elemIdxEquiv n).symm col).1 row ((elemIdxEquiv n).symm col).2
theorem elemBlockOp_def : elemBlockOp A t₀ t₁ t = fun row col ↦
    ![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t, elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t]
      ((elemIdxEquiv n).symm col).1 row ((elemIdxEquiv n).symm col).2 := rfl

/-- Block entry evaluation of `elemBlockOp` at `elemIdxEquiv n (b, r)`. -/
theorem elemBlockOp_block (row : Fin n) (b : Fin 4) (r : Fin n) :
    elemBlockOp A t₀ t₁ t row (elemIdxEquiv n (b, r)) =
      ![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t, elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t]
        b row r := by simp only [elemBlockOp_def]; rw [Equiv.symm_apply_apply]

/-- Action of `(elemBlockOp A t₀ t₁ t).toEuclideanLin` on `packElemVec xi dxi xip1 dxip1`. -/
theorem elemBlockOp_toEuclideanLin_packElemVec (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    (elemBlockOp A t₀ t₁ t).toEuclideanLin (packElemVec xi dxi xip1 dxip1) =
      (elemMatA A t₀ t₁ t).toEuclideanLin xi + (elemMatB A t₀ t₁ t).toEuclideanLin dxi +
        (elemMatC A t₀ t₁ t).toEuclideanLin xip1 + (elemMatD A t₀ t₁ t).toEuclideanLin dxip1 := by
  ext row
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, PiLp.add_apply]
  rw [← (elemIdxEquiv n).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [elemBlockOp_block, packElemVec_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]; rfl
end Pointwise

private lemma continuousOn_scaled_sub {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (row r : Fin n) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁)) :
    ContinuousOn (fun t ↦ (f t • (1 : Matrix (Fin n) (Fin n) ℝ) - g t • A t) row r)
      (Icc t₀ t₁) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hf.mul continuousOn_const).sub
    (hg.mul ((continuous_apply r).comp_continuousOn ((continuous_apply row).comp_continuousOn hA)))

private lemma continuousOn_elemBlockOp_entry {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (row : Fin n) (col : Fin (4 * n)) :
    ContinuousOn (fun t ↦ elemBlockOp A t₀ t₁ t row col) (Icc t₀ t₁) := by
  obtain ⟨⟨b, r⟩, rfl⟩ := (elemIdxEquiv n).surjective col
  have hτ : ContinuousOn (fun t : ℝ ↦ (t - t₀) / (t₁ - t₀)) (Icc t₀ t₁) :=
    ((continuous_id.sub continuous_const).div_const (t₁ - t₀)).continuousOn
  rw [show (fun t ↦ elemBlockOp A t₀ t₁ t row (elemIdxEquiv n (b, r))) = fun t ↦
    ![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t, elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t] b row r
    from funext fun t ↦ elemBlockOp_block A t₀ t₁ t row b r]
  rcases b with ⟨_ | _ | _ | _ | k, hk⟩
  · exact continuousOn_scaled_sub hA row r
      (((NumericalAnalysis.contDiff_hermiteH00Deriv 0).continuous.comp_continuousOn hτ).div_const _)
      ((NumericalAnalysis.contDiff_hermiteH00 0).continuous.comp_continuousOn hτ)
  · exact continuousOn_scaled_sub hA row r
      ((NumericalAnalysis.contDiff_hermiteH10Deriv 0).continuous.comp_continuousOn hτ)
      (continuousOn_const.mul
        ((NumericalAnalysis.contDiff_hermiteH10 0).continuous.comp_continuousOn hτ))
  · exact continuousOn_scaled_sub hA row r
      (((NumericalAnalysis.contDiff_hermiteH01Deriv 0).continuous.comp_continuousOn hτ).div_const _)
      ((NumericalAnalysis.contDiff_hermiteH01 0).continuous.comp_continuousOn hτ)
  · exact continuousOn_scaled_sub hA row r
      ((NumericalAnalysis.contDiff_hermiteH11Deriv 0).continuous.comp_continuousOn hτ)
      (continuousOn_const.mul
        ((NumericalAnalysis.contDiff_hermiteH11 0).continuous.comp_continuousOn hτ))
  · omega

/-- **Exact pointwise element residual identity (blockwise form)** on `[t₀, t₁]` (`t₀ < t₁`). -/
theorem odeResidual_hermiteCubicPiece_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ t₁ t : ℝ} (ht : t₀ < t₁) (ht_mem : t ∈ Icc t₀ t₁)
    (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    odeResidual A q t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) t =
      (elemMatA A t₀ t₁ t).toEuclideanLin xi + (elemMatB A t₀ t₁ t).toEuclideanLin dxi +
        (elemMatC A t₀ t₁ t).toEuclideanLin xip1 + (elemMatD A t₀ t₁ t).toEuclideanLin dxip1 -
        q t := by
  rw [odeResidual_def, HermiteSpline.derivWithin_hermiteCubicPiece_Icc ht xi dxi xip1 dxip1 ht_mem,
    HermiteSpline.hermiteCubicPieceDeriv_def, HermiteSpline.hermiteCubicPiece_def]
  simp only [elemMatA_def, elemMatB_def, elemMatC_def, elemMatD_def, map_sub, map_smul,
    Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add]
  abel

/-- **Exact pointwise element residual identity (operator form)** on `[t₀, t₁]` (`t₀ < t₁`). -/
theorem odeResidual_hermiteCubicPiece_eq_elemBlockOp (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ t₁ t : ℝ} (ht : t₀ < t₁) (ht_mem : t ∈ Icc t₀ t₁)
    (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    odeResidual A q t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) t =
      (elemBlockOp A t₀ t₁ t).toEuclideanLin (packElemVec xi dxi xip1 dxip1) - q t := by
  rw [odeResidual_hermiteCubicPiece_eq A q ht ht_mem, elemBlockOp_toEuclideanLin_packElemVec]
end ElementMatrices

/-! ### 4. Element Gram Matrix, Element Load Vector, Quadratic Identity, and Positivity -/

private lemma cubic_shifted_eq_zero_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {w₀ w₁ w₂ w₃ : E}
    (h : ∀ t ∈ Icc t₀ t₁, w₀ + (t - t₀) • w₁ + (t - t₀) ^ 2 • w₂ + (t - t₀) ^ 3 • w₃ = 0) :
    w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0 ∧ w₃ = 0 := by
  let d : ℝ := (t₁ - t₀) / 3
  have hd_ne : d ≠ 0 := (by dsimp [d]; linarith : 0 < d).ne'
  have hw₀ : w₀ = 0 := by simpa using h t₀ ⟨le_rfl, ht.le⟩
  have hp1 : d • w₁ + d ^ 2 • w₂ + d ^ 3 • w₃ = 0 := by
    simpa [hw₀, add_sub_cancel_left] using
      h (t₀ + d) ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have hp2 : (2 * d) • w₁ + (4 * d ^ 2) • w₂ + (8 * d ^ 3) • w₃ = 0 := by
    simpa [hw₀, add_sub_cancel_left, show (2 * d) ^ 2 = 4 * d ^ 2 by ring,
      show (2 * d) ^ 3 = 8 * d ^ 3 by ring] using
        h (t₀ + 2 * d) ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have hp3 : (3 * d) • w₁ + (9 * d ^ 2) • w₂ + (27 * d ^ 3) • w₃ = 0 := by
    simpa [hw₀, add_sub_cancel_left, show (3 * d) ^ 2 = 9 * d ^ 2 by ring,
      show (3 * d) ^ 3 = 27 * d ^ 3 by ring] using
        h (t₀ + 3 * d) ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have hw₃ : w₃ = 0 := (smul_eq_zero.mp (by
    calc (6 * d ^ 3) • w₃ = ((3 * d) • w₁ + (9 * d ^ 2) • w₂ + (27 * d ^ 3) • w₃) -
          (3 : ℝ) • ((2 * d) • w₁ + (4 * d ^ 2) • w₂ + (8 * d ^ 3) • w₃) +
          (3 : ℝ) • (d • w₁ + d ^ 2 • w₂ + d ^ 3 • w₃) := by module
      _ = 0 := by rw [hp3, hp2, hp1]; simp)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd_ne))
  have hw₂ : w₂ = 0 := (smul_eq_zero.mp (by
    calc (2 * d ^ 2) • w₂ = ((2 * d) • w₁ + (4 * d ^ 2) • w₂ + (8 * d ^ 3) • w₃) -
          (2 : ℝ) • (d • w₁ + d ^ 2 • w₂ + d ^ 3 • w₃) - (6 * d ^ 3) • w₃ := by module
      _ = 0 := by rw [hp2, hp1, hw₃]; simp)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne))
  exact ⟨hw₀, (smul_eq_zero.mp (by simpa [hw₂, hw₃] using hp1)).resolve_left hd_ne, hw₂, hw₃⟩

private lemma hasDerivAt_shifted_cubic_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ : ℝ) (c₀ c₁ c₂ c₃ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + (s - t₀) • c₁ + (s - t₀) ^ 2 • c₂ + (s - t₀) ^ 3 • c₃)
      (c₁ + (2 * (t - t₀)) • c₂ + (3 * (t - t₀) ^ 2) • c₃) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) • c₁) c₁ t :=
    (hsub.smul_const c₁).congr_deriv (one_smul ℝ c₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 • c₂) ((2 * (t - t₀)) • c₂) t :=
    ((hsub.pow 2).congr_deriv (by ring)).smul_const c₂
  have h3 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 3 • c₃) ((3 * (t - t₀) ^ 2) • c₃) t :=
    ((hsub.pow 3).congr_deriv (by ring)).smul_const c₃
  exact ((((hasDerivAt_const t c₀).add h1).add h2).add h3).congr_deriv (by simp [add_assoc])

section ElementGramAndPositivity
variable {n : ℕ}

section GramDefs
variable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t₁ : ℝ)

/-- The $4n \times 4n$ element Gram matrix $F_i = \int_{t_0}^{t_1} M_i(t)^T M_i(t)\,dt$. -/
noncomputable def elemGramMatrix : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  fun p r ↦ ∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) p r
theorem elemGramMatrix_def : elemGramMatrix A t₀ t₁ =
    fun p r ↦ ∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) p r := rfl

/-- Explicit $4 \times 4$ block representation of `elemGramMatrix`. -/
theorem elemGramMatrix_block (b₁ b₂ : Fin 4) (r₁ r₂ : Fin n) :
    elemGramMatrix A t₀ t₁ (elemIdxEquiv n (b₁, r₁)) (elemIdxEquiv n (b₂, r₂)) =
      ∫ t in t₀..t₁, ((![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t,
        elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t] b₁)ᵀ * ![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t,
          elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t] b₂) r₁ r₂ := by
  rw [elemGramMatrix_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, elemBlockOp_block]

/-- The $4n$-dimensional element load vector $B_i = \int_{t_0}^{t_1} M_i(t)^T q(t)\,dt$. -/
noncomputable def elemLoadVec : EuclideanSpace ℝ (Fin (4 * n)) :=
  WithLp.toLp 2 fun p ↦ ∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) p
theorem elemLoadVec_def : elemLoadVec A q t₀ t₁ =
    WithLp.toLp 2 fun p ↦ ∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) p := rfl
@[simp, grind =] theorem elemLoadVec_zero : elemLoadVec A 0 t₀ t₁ = 0 := by
  ext p; simp [elemLoadVec_def]

/-- Block entry formula for `elemLoadVec` at `elemIdxEquiv n (b, r)`. -/
theorem elemLoadVec_block (b : Fin 4) (r : Fin n) :
    (elemLoadVec A q t₀ t₁).ofLp (elemIdxEquiv n (b, r)) = ∫ t in t₀..t₁,
      ((![elemMatA A t₀ t₁ t, elemMatB A t₀ t₁ t,
        elemMatC A t₀ t₁ t, elemMatD A t₀ t₁ t] b)ᵀ *ᵥ (q t).ofLp) r := by
  rw [elemLoadVec_def, WithLp.ofLp_toLp]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, elemBlockOp_block]

/-- Row-vector transpose bridge `q(t)^T M_i(t) = (M_i(t)^T q(t))^T` componentwise. -/
theorem vecMul_elemBlockOp_eq_transpose_mulVec (t : ℝ) (p : Fin (4 * n)) :
    ((q t).ofLp ᵥ* elemBlockOp A t₀ t₁ t) p = ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) p := by
  rw [Matrix.mulVec_transpose]
end GramDefs

private lemma continuousOn_elemGram_entry {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (p r : Fin (4 * n)) :
    ContinuousOn (fun t ↦ ((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) p r) (Icc t₀ t₁) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuousOn_finsetSum Finset.univ fun row _ ↦
    (continuousOn_elemBlockOp_entry hA row p).mul (continuousOn_elemBlockOp_entry hA row r)

private lemma continuousOn_elemLoad_entry {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hq : ContinuousOn q (Icc t₀ t₁)) (p : Fin (4 * n)) :
    ContinuousOn (fun t ↦ ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) p) (Icc t₀ t₁) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact continuousOn_finsetSum Finset.univ fun row _ ↦
    (continuousOn_elemBlockOp_entry hA row p).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).comp_continuousOn hq)

private lemma intervalIntegral_quad_elemBlockOp {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hA : ContinuousOn A (Icc t₀ t₁)) (y : EuclideanSpace ℝ (Fin (4 * n))) :
    ∫ t in t₀..t₁, y.ofLp ⬝ᵥ (((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) *ᵥ y.ofLp) =
      ⟪y, (elemGramMatrix A t₀ t₁).toEuclideanLin y⟫_ℝ := by
  have heq : (fun t ↦ y.ofLp ⬝ᵥ (((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) *ᵥ
      y.ofLp)) = fun t ↦ ∑ p : Fin (4 * n), ∑ r : Fin (4 * n),
        y.ofLp p * (((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) p r * y.ofLp r) := by
    ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq, intervalIntegral.integral_finsetSum]
  · have hinner : ∀ p ∈ (Finset.univ : Finset (Fin (4 * n))),
        ∫ t in t₀..t₁, ∑ r : Fin (4 * n), y.ofLp p * (((elemBlockOp A t₀ t₁ t)ᵀ *
          elemBlockOp A t₀ t₁ t) p r * y.ofLp r) = ∑ r : Fin (4 * n), y.ofLp p *
            ((∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) p r) *
              y.ofLp r) := fun p _ ↦ by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      · intro r _; exact (continuousOn_const.mul ((continuousOn_elemGram_entry hA p r).mul
          continuousOn_const)).intervalIntegrable_of_Icc ht.le
    rw [Finset.sum_congr rfl hinner, EuclideanSpace.inner_eq_star_dotProduct, show
      ((elemGramMatrix A t₀ t₁).toEuclideanLin y).ofLp = elemGramMatrix A t₀ t₁ *ᵥ y.ofLp from rfl]
    simp only [star_trivial, dotProduct, Matrix.mulVec, elemGramMatrix_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  · intro p _; exact (continuousOn_finsetSum Finset.univ fun r _ ↦ continuousOn_const.mul
      ((continuousOn_elemGram_entry hA p r).mul continuousOn_const)).intervalIntegrable_of_Icc
      ht.le

private lemma intervalIntegral_load_elemBlockOp {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hq : ContinuousOn q (Icc t₀ t₁))
    (y : EuclideanSpace ℝ (Fin (4 * n))) :
    ∫ t in t₀..t₁, ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) ⬝ᵥ y.ofLp =
      ⟪elemLoadVec A q t₀ t₁, y⟫_ℝ := by
  have heq : (fun t ↦ ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) ⬝ᵥ y.ofLp) =
      fun t ↦ ∑ p : Fin (4 * n), ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) p * y.ofLp p := by
    ext t; simp [dotProduct]
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_mul_const]; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [elemLoadVec_def, WithLp.ofLp_toLp, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  · intro p _; exact ((continuousOn_elemLoad_entry hA hq p).mul
      continuousOn_const).intervalIntegrable_of_Icc ht.le

/-- **Exact quadratic form identity on an element** (inner-product form). -/
theorem residualErrorSq_hermiteCubicPiece_eq_quadratic {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hq : ContinuousOn q (Icc t₀ t₁))
    (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) =
      ⟪packElemVec xi dxi xip1 dxip1,
        (elemGramMatrix A t₀ t₁).toEuclideanLin (packElemVec xi dxi xip1 dxip1)⟫_ℝ -
        2 * ⟪elemLoadVec A q t₀ t₁, packElemVec xi dxi xip1 dxip1⟫_ℝ +
        ∫ t in t₀..t₁, ⟪q t, q t⟫_ℝ := by
  let yi := packElemVec xi dxi xip1 dxip1
  have hf₁ : IntervalIntegrable (fun t ↦ yi.ofLp ⬝ᵥ
      (((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) *ᵥ yi.ofLp)) volume t₀ t₁ := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.le ?_; simp only [dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum Finset.univ fun p _ ↦ continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ fun r _ ↦
        (continuousOn_elemGram_entry hA p r).mul continuousOn_const)
  have hf₂ : IntervalIntegrable (fun t ↦ ((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) ⬝ᵥ yi.ofLp)
      volume t₀ t₁ := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.le ?_; simp only [dotProduct]
    exact continuousOn_finsetSum Finset.univ fun p _ ↦
      (continuousOn_elemLoad_entry hA hq p).mul continuousOn_const
  have hf₃ : IntervalIntegrable (fun t ↦ ⟪q t, q t⟫_ℝ) volume t₀ t₁ :=
    (hq.inner hq).intervalIntegrable_of_Icc ht.le
  have hcongr : residualErrorSq A q t₀ t₁
      (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) = ∫ t in t₀..t₁,
        (yi.ofLp ⬝ᵥ (((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t) *ᵥ yi.ofLp) -
          2 * (((elemBlockOp A t₀ t₁ t)ᵀ *ᵥ (q t).ofLp) ⬝ᵥ yi.ofLp) + ⟪q t, q t⟫_ℝ) := by
    rw [residualErrorSq_def]; refine intervalIntegral.integral_congr fun t ht_uIcc ↦ ?_
    rw [uIcc_of_le ht.le] at ht_uIcc
    rw [odeResidual_hermiteCubicPiece_eq_elemBlockOp A q ht ht_uIcc]
    set M := elemBlockOp A t₀ t₁ t
    have hm1 : ⟪M.toEuclideanLin yi, M.toEuclideanLin yi⟫_ℝ = yi.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ yi.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose M,
        dotProduct_comm, Matrix.mulVec_mulVec]
    have hm2 : ⟪M.toEuclideanLin yi, q t⟫_ℝ = (Mᵀ *ᵥ (q t).ofLp) ⬝ᵥ yi.ofLp := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]; simp only [Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, star_trivial, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose M]
    have hq_sym : ⟪q t, M.toEuclideanLin yi⟫_ℝ = ⟪M.toEuclideanLin yi, q t⟫_ℝ := real_inner_comm _ _
    change ⟪M.toEuclideanLin yi - q t, M.toEuclideanLin yi - q t⟫_ℝ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hq_sym, hm1, hm2]; ring
  rw [hcongr, intervalIntegral.integral_add (hf₁.sub (hf₂.const_mul 2)) hf₃,
    intervalIntegral.integral_sub hf₁ (hf₂.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral_quad_elemBlockOp ht hA yi, intervalIntegral_load_elemBlockOp ht hA hq yi]

/-- **Exact quadratic form identity on an element** (`dotProduct` form). -/
theorem residualErrorSq_hermiteCubicPiece_eq_dotProduct {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hq : ContinuousOn q (Icc t₀ t₁))
    (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) =
      (packElemVec xi dxi xip1 dxip1).ofLp ⬝ᵥ
          (elemGramMatrix A t₀ t₁ *ᵥ (packElemVec xi dxi xip1 dxip1).ofLp) -
        2 * ((elemLoadVec A q t₀ t₁).ofLp ⬝ᵥ (packElemVec xi dxi xip1 dxip1).ofLp) +
        ∫ t in t₀..t₁, (q t).ofLp ⬝ᵥ (q t).ofLp := by
  rw [residualErrorSq_hermiteCubicPiece_eq_quadratic ht hA hq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm (packElemVec xi dxi xip1 dxip1).ofLp]

/-- Homogeneous quadratic form identity for arbitrary `y : EuclideanSpace ℝ (Fin (4 * n))`. -/
theorem inner_elemGramMatrix_eq_residualErrorSq {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hA : ContinuousOn A (Icc t₀ t₁)) (y : EuclideanSpace ℝ (Fin (4 * n))) :
    ⟪y, (elemGramMatrix A t₀ t₁).toEuclideanLin y⟫_ℝ =
      residualErrorSq A 0 t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ (elemVecBlock y 0)
        (elemVecBlock y 1) (elemVecBlock y 2) (elemVecBlock y 3)) := by
  have hq := residualErrorSq_hermiteCubicPiece_eq_quadratic ht hA continuousOn_const
    (elemVecBlock y 0) (elemVecBlock y 1) (elemVecBlock y 2) (elemVecBlock y 3) (q := 0)
  simp only [packElemVec_elemVecBlock, elemLoadVec_zero, inner_zero_left, mul_zero, sub_zero,
    Pi.zero_apply, intervalIntegral.integral_zero, add_zero] at hq
  exact hq.symm

/-- Homogeneous quadratic form identity specialized to `packElemVec xi dxi xip1 dxip1`. -/
theorem inner_elemGramMatrix_packElemVec {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hA : ContinuousOn A (Icc t₀ t₁))
    (xi dxi xip1 dxip1 : EuclideanSpace ℝ (Fin n)) :
    ⟪packElemVec xi dxi xip1 dxip1,
      (elemGramMatrix A t₀ t₁).toEuclideanLin (packElemVec xi dxi xip1 dxip1)⟫_ℝ =
      residualErrorSq A 0 t₀ t₁ (HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1) := by
  simpa using inner_elemGramMatrix_eq_residualErrorSq ht hA (packElemVec xi dxi xip1 dxip1)

/-- Symmetry of `elemGramMatrix A t₀ t₁` for any `A`, `t₀`, `t₁`. -/
theorem isSymm_elemGramMatrix (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ) :
    (elemGramMatrix A t₀ t₁).IsSymm := by
  ext p r; simp only [elemGramMatrix_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsym : ((elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t)ᵀ =
      (elemBlockOp A t₀ t₁ t)ᵀ * elemBlockOp A t₀ t₁ t := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact congrFun (congrFun hsym p) r

/-- Hermitian symmetry of the real element Gram matrix `elemGramMatrix A t₀ t₁`. -/
theorem isHermitian_elemGramMatrix (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ) :
    (elemGramMatrix A t₀ t₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_elemGramMatrix A t₀ t₁)

/-- **Positive semidefiniteness of `elemGramMatrix A t₀ t₁`** when `t₀ < t₁` and `A` is continuous
on `[t₀, t₁]`. -/
theorem posSemidef_elemGramMatrix {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hA : ContinuousOn A (Icc t₀ t₁)) : (elemGramMatrix A t₀ t₁).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_elemGramMatrix A t₀ t₁) ?_
  intro v; let y : EuclideanSpace ℝ (Fin (4 * n)) := WithLp.toLp 2 v
  have hinner : star v ⬝ᵥ (elemGramMatrix A t₀ t₁ *ᵥ v) =
      ⟪y, (elemGramMatrix A t₀ t₁).toEuclideanLin y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct_comm]
  rw [hinner, inner_elemGramMatrix_eq_residualErrorSq ht hA y]
  exact residualErrorSq_nonneg ht.le _

private lemma toEuclideanLin_injective_of_isUnit {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : IsUnit A₀) : Function.Injective A₀.toEuclideanLin := fun x y hxy ↦ by
  ext i; exact congrFun (Matrix.mulVec_injective_of_isUnit hA₀ (by
    simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using congrArg WithLp.ofLp hxy)) i

/-- **Positive definiteness of `elemGramMatrix (fun _ ↦ A₀) t₀ t₁`** when `t₀ < t₁` and `IsUnit A₀`.
-/
theorem posDef_elemGramMatrix_of_const_isUnit {A₀ : Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hA₀ : IsUnit A₀) : (elemGramMatrix (fun _ ↦ A₀) t₀ t₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_elemGramMatrix (fun _ ↦ A₀) t₀ t₁) fun v hv ↦ ?_
  have hpsd := posSemidef_elemGramMatrix (A := fun _ ↦ A₀) ht continuousOn_const
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) fun heq0 ↦ hv ?_
  let y : EuclideanSpace ℝ (Fin (4 * n)) := WithLp.toLp 2 v
  let xi := elemVecBlock y 0; let dxi := elemVecBlock y 1
  let xip1 := elemVecBlock y 2; let dxip1 := elemVecBlock y 3
  let u := HermiteSpline.hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1
  have hres0 : residualError (fun _ ↦ A₀) 0 t₀ t₁ u = 0 := by
    have hinner : star v ⬝ᵥ (elemGramMatrix (fun _ ↦ A₀) t₀ t₁ *ᵥ v) =
        ⟪y, (elemGramMatrix (fun _ ↦ A₀) t₀ t₁).toEuclideanLin y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct_comm]
    rw [residualError_def, ← inner_elemGramMatrix_eq_residualErrorSq ht continuousOn_const y,
      ← hinner, ← heq0, Real.sqrt_zero]
  have hsol : IsLinearODESolutionOn (fun _ ↦ A₀) 0 t₀ t₁ u :=
    (residualError_eq_zero_iff_isLinearODESolutionOn ht continuousOn_const continuousOn_const
      (HermiteSpline.contDiff_hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1).contDiffOn).mp hres0
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := (HermiteSpline.isCubicVecPoly_iff_sub t₀).mp
    (HermiteSpline.isCubicVecPoly_hermiteCubicPiece t₀ t₁ xi dxi xip1 dxip1)
  have hu_eq : u = fun s ↦ c₀ + (s - t₀) • c₁ + (s - t₀) ^ 2 • c₂ + (s - t₀) ^ 3 • c₃ :=
    funext hc
  have hpoly_zero : ∀ t ∈ Icc t₀ t₁, (c₁ - A₀.toEuclideanLin c₀) +
      (t - t₀) • (2 • c₂ - A₀.toEuclideanLin c₁) + (t - t₀) ^ 2 • (3 • c₃ - A₀.toEuclideanLin c₂) +
      (t - t₀) ^ 3 • (-A₀.toEuclideanLin c₃) = 0 := fun t ht_mem ↦ by
    have hode := hsol.2 t ht_mem
    have hd : HasDerivAt u (c₁ + (2 * (t - t₀)) • c₂ + (3 * (t - t₀) ^ 2) • c₃) t :=
      hu_eq ▸ hasDerivAt_shifted_cubic_eval t₀ c₀ c₁ c₂ c₃ t
    have hut : u t = c₀ + (t - t₀) • c₁ + (t - t₀) ^ 2 • c₂ + (t - t₀) ^ 3 • c₃ := hc t
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t ht_mem), hut, Pi.zero_apply,
      add_zero] at hode
    have hode' := sub_eq_zero.mpr hode; simp only [map_add, map_smul] at hode'; rw [← hode']; module
  obtain ⟨hw₀, hw₁, hw₂, hw₃⟩ := cubic_shifted_eq_zero_of_Icc ht hpoly_zero
  have hinj := toEuclideanLin_injective_of_isUnit hA₀
  have hc₃ : c₃ = 0 := hinj (by simpa using neg_eq_zero.mp hw₃)
  have hc₂ : c₂ = 0 := hinj (by simpa [hc₃, sub_eq_zero] using hw₂.symm)
  have hc₁ : c₁ = 0 := hinj (by simpa [hc₂, sub_eq_zero] using hw₁.symm)
  have hc₀ : c₀ = 0 := hinj (by simpa [hc₁, sub_eq_zero] using hw₀.symm)
  have hu0 : ∀ t, u t = 0 := fun t ↦ by dsimp only [u]; rw [hc t, hc₀, hc₁, hc₂, hc₃]; simp
  have hdu0 : ∀ t, deriv u t = 0 := fun t ↦ by rw [show u = 0 from funext hu0]; simp
  have hy0 : y = 0 := by
    rw [← packElemVec_elemVecBlock y]; change packElemVec xi dxi xip1 dxip1 = 0
    simp [show xi = 0 by simpa [u, HermiteSpline.hermiteCubicPiece_left] using hu0 t₀,
      show dxi = 0 by simpa [u, HermiteSpline.deriv_hermiteCubicPiece_left ht] using hdu0 t₀,
      show xip1 = 0 by simpa [u, HermiteSpline.hermiteCubicPiece_right ht] using hu0 t₁,
      show dxip1 = 0 by simpa [u, HermiteSpline.deriv_hermiteCubicPiece_right ht] using hdu0 t₁]
  exact congrArg WithLp.ofLp hy0

/-- Determinant criterion `IsUnit A₀.det` for positive definiteness of `elemGramMatrix`. -/
theorem posDef_elemGramMatrix_of_const_isUnit_det {A₀ : Matrix (Fin n) (Fin n) ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hdet : IsUnit A₀.det) : (elemGramMatrix (fun _ ↦ A₀) t₀ t₁).PosDef :=
  posDef_elemGramMatrix_of_const_isUnit ht (A₀.isUnit_iff_isUnit_det.mpr hdet)
end ElementGramAndPositivity

/-! ### 5. Concrete Non-Symmetry, Non-Vacuity, and Sharpness Witnesses -/

/-- Concrete $2 \times 2$ witness showing `(elemMatA A t₀ t₁ t)ᵀ *ᵥ v ≠ elemMatA A t₀ t₁ t *ᵥ v`
for a non-symmetric state matrix $A$. -/
theorem exists_nonSymm_elemMatA_transpose_mulVec_ne :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t₀ t₁ t : ℝ) (v : Fin 2 → ℝ),
      t₀ < t₁ ∧ t ∈ Icc t₀ t₁ ∧ (elemMatA A t₀ t₁ t)ᵀ *ᵥ v ≠ elemMatA A t₀ t₁ t *ᵥ v := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨fun _ ↦ A₀, 0, 1, 0, ![1, 0], zero_lt_one, ⟨le_rfl, zero_le_one⟩, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp only [elemMatA_def, sub_zero, div_one, NumericalAnalysis.hermiteH00Deriv_zero,
    NumericalAnalysis.hermiteH00_zero, zero_smul, one_smul, zero_sub, Matrix.transpose_neg] at h1
  simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Non-vacuity witness on the $2 \times 2$ RC ladder network constant state matrix
$A_0 = \begin{pmatrix} -2 & 1 \\ 1 & -1 \end{pmatrix}$ for any $t_0 < t_1$. -/
theorem posDef_elemGramMatrix_rcNetwork {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    (elemGramMatrix (fun _ ↦ Matrix.of ![![(-2 : ℝ), 1], ![1, -1]]) t₀ t₁).PosDef := by
  refine posDef_elemGramMatrix_of_const_isUnit_det ht ?_
  have hdet : (Matrix.of ![![(-2 : ℝ), 1], ![1, -1]]).det = 1 := by
    rw [Matrix.det_fin_two]; norm_num
  rw [hdet]; exact isUnit_one

/-- Sharpness witness: for $n = 1$ and $A_0 = 0$, `elemGramMatrix` on `[0, 1]` is not `PosDef`. -/
theorem not_posDef_elemGramMatrix_zero :
    ¬ (elemGramMatrix (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 1).PosDef := by
  intro hpd
  let oneVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ (Fin (4 * 1)) := packElemVec oneVec 0 oneVec 0
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0)
      ((packElemVec_eq_zero_iff oneVec 0 oneVec 0).mp hy0).1
    simp [oneVec] at this
  have hpos := hpd.dotProduct_mulVec_pos (fun h ↦ hy_ne (WithLp.ofLp_injective 2 h))
  have hinner : star y.ofLp ⬝ᵥ
      (elemGramMatrix (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 1 *ᵥ y.ofLp) =
      ⟪y, (elemGramMatrix (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1).toEuclideanLin y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]; rfl
  rw [hinner, inner_elemGramMatrix_packElemVec zero_lt_one continuousOn_const,
    funext (HermiteSpline.hermiteCubicPiece_const 0 1 oneVec), residualErrorSq_def] at hpos
  have hzero : (∫ t in (0 : ℝ)..1,
      ⟪odeResidual (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 (fun _ ↦ oneVec) t,
        odeResidual (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 (fun _ ↦ oneVec) t⟫_ℝ) = 0 := by
    trans (∫ _ in (0 : ℝ)..1, (0 : ℝ))
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_; rw [odeResidual_def]; simp
    · simp
  linarith

end Papers.arxiv_1805_01085
