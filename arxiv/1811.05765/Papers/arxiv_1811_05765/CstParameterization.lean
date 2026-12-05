module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, "Koopman-Based
   Approach to Non-intrusive Projection-Based Reduced-Order Modeling with Black-Box
   High-Fidelity Models. Part II: Application", arXiv:1811.05765 (v1),
   https://arxiv.org/abs/1811.05765v1, DOI: https://doi.org/10.2514/1.J058744. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Class–Shape Transformation (CST) Airfoil Parameterization and Bernstein Shape Theory

This module formalizes the Class–Shape Transformation (CST) geometric parameterization of
aerodynamic profiles, its Bernstein and monomial polynomial shape bases, baseline symmetric
(NACA0012) and cambered transonic (RAE2822) airfoil parameterizations, relative design-space
perturbation boxes, and nodal least-squares shape fitting under standard Lean axioms.

## Main declarations

- **CST class functions**:
  `cstClassFun`, `cstClassFun_zero_left`, `cstClassFun_one_right`, `cstClassFun_nonneg`,
  `cstClassFun_pos`, `continuousOn_cstClassFun`, `airfoilClassFun`,
  `airfoilClassFun_eq_sqrt_mul`.
- **Monomial and Bernstein shape functions, partition of unity, and peak equidistribution**:
  `cstMonomialShape`, `cstBernsteinBasis`, `cstBernsteinBasis_eq_eval_bernsteinPolynomial`,
  `cstBernsteinShape`, `sum_cstBernsteinBasis`, `cstBernsteinShape_const_one`,
  `cstBernsteinShape_const`, `cstBernsteinBasis_lt_of_ne`, `isMaxOn_cstBernsteinBasis_Icc`.
- **Change-of-basis equivalence between Bernstein and monomial shape representations**:
  `cstBernsteinPolyMap`, `cstBernsteinPolyMap_injective`,
  `linearIndependent_bernsteinPolynomial_real`, `range_cstBernsteinPolyMap`,
  `cstBernsteinToMonomialEquiv`, `cstMonomialShape_cstBernsteinToMonomialEquiv`,
  `cstBernsteinShape_cstBernsteinToMonomialEquiv_symm`,
  `range_cstBernsteinShape_eq_range_cstMonomialShape`.
- **CST curves, paired upper/lower airfoil surfaces, baseline airfoils, and perturbation box**:
  `cstCurve`, `airfoilCstCurve`, `cstAirfoilUpper`, `cstAirfoilLower`, `cstAirfoilCamber`,
  `cstAirfoilThickness`, `cstSurfaceParamsEquiv`, `finrank_cstSurfaceParams`,
  `naca0012CstParams`, `rae2822CstParams`, `airfoilCstCurve_lower_eq_neg_upper_iff`,
  `naca0012_symmetric`, `naca0012_camber_eq_zero`, `naca0012_thickness_pos`,
  `rae2822_asymmetric`, `cstDefaultPerturbRadius`, `cstPerturbBox`,
  `self_mem_cstPerturbBox`, `convex_cstPerturbBox`, `isCompact_cstPerturbBox`.
- **Least-squares CST shape fitting and boundary vs. interior nodal rank theory**:
  `cstUniformNodes`, `cstInteriorUniformNodes`, `cstDesignMatrix`, `cstEvalLinearMap`,
  `cstFitLoss`, `exists_isMinOn_cstFitLoss`,
  `cstDesignMatrix_uniformNodes_rank_le`, `exists_ne_isMinOn_cstFitLoss_uniformNodes`,
  `cstDesignMatrix_interior_rank_eq`, `existsUnique_cstFitLoss_eq_zero_of_interior`.

## Source correspondence

From `main.tex` (`arXiv:1811.05765v1`):
- Section III.B and Appendix A:
  - : `cstClassFun`, `airfoilClassFun`, `airfoilClassFun_eq_sqrt_mul`,
    endpoint vanishing, interior positivity, and continuity on `[0, 1]`.
  -  and : `cstMonomialShape`, `cstBernsteinBasis`,
    `cstBernsteinShape`, unit shape function partition of unity `cstBernsteinShape_const_one`,
    component peak equidistribution at `i / n` (`cstBernsteinBasis_lt_of_ne`,
    `isMaxOn_cstBernsteinBasis_Icc`, Figure ), and change-of-basis
    linear equivalence `cstBernsteinToMonomialEquiv`.
  -  and : `cstCurve`, `airfoilCstCurve`,
    `naca0012CstParams`, `rae2822CstParams`, chord-symmetry characterization
    `airfoilCstCurve_lower_eq_neg_upper_iff`, NACA0012 symmetry and positive thickness, and
    RAE2822 camber asymmetry.
- Section IV and Section V.C:
  `cstDefaultPerturbRadius` (`±30%`) and `cstPerturbBox` (baseline containment, convexity,
  and compactness).
- Appendix A ( and footnote 3): `cstUniformNodes`, `cstFitLoss`,
  unconditional existence of global least-squares minimizers `exists_isMinOn_cstFitLoss`,
  endpoint rank deficiency `≤ n - 1` on `[0, 1]`-spanning uniform nodes
  `cstDesignMatrix_uniformNodes_rank_le`, and full rank `n + 1` with unique zero-loss exact
  interpolation on distinct interior chord stations `existsUnique_cstFitLoss_eq_zero_of_interior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1811_05765

open Polynomial
open scoped BigOperators

/-! ### 1. CST Class Function and Airfoil Specialization -/

/-- General Class–Shape Transformation (CST) class function
$c_{n_1}^{n_2}(\psi) = \psi^{n_1} (1 - \psi)^{n_2}$ on non-dimensional chord coordinate
$\psi \in \mathbb{R}$. -/
noncomputable def cstClassFun (n₁ n₂ ψ : ℝ) : ℝ :=
  ψ ^ n₁ * (1 - ψ) ^ n₂

/-- Definitional unfolding of `cstClassFun`. -/
lemma cstClassFun_def (n₁ n₂ ψ : ℝ) :
    cstClassFun n₁ n₂ ψ = ψ ^ n₁ * (1 - ψ) ^ n₂ := by rfl

/-- When the leading-edge exponent satisfies $n_1 > 0$, the CST class function vanishes at the
leading edge $\psi = 0$. -/
@[simp, grind =]
theorem cstClassFun_zero_left {n₁ : ℝ} (hn₁ : 0 < n₁) (n₂ : ℝ) :
    cstClassFun n₁ n₂ 0 = 0 := by
  rw [cstClassFun_def, Real.zero_rpow hn₁.ne', zero_mul]

/-- When the trailing-edge exponent satisfies $n_2 > 0$, the CST class function vanishes at the
trailing edge $\psi = 1$. -/
@[simp, grind =]
theorem cstClassFun_one_right (n₁ : ℝ) {n₂ : ℝ} (hn₂ : 0 < n₂) :
    cstClassFun n₁ n₂ 1 = 0 := by
  rw [cstClassFun_def, sub_self, Real.zero_rpow hn₂.ne', mul_zero]

/-- Reflection identity $c_{n_1}^{n_2}(1 - \psi) = c_{n_2}^{n_1}(\psi)$ exchanging leading and
trailing edges. -/
theorem cstClassFun_one_sub (n₁ n₂ ψ : ℝ) :
    cstClassFun n₁ n₂ (1 - ψ) = cstClassFun n₂ n₁ ψ := by
  rw [cstClassFun_def, cstClassFun_def, sub_sub_cancel, mul_comm]

/-- For every chord coordinate $\psi \in [0, 1]$ and arbitrary real exponents $n_1, n_2$, the CST
class function is nonnegative. -/
theorem cstClassFun_nonneg (n₁ n₂ : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cstClassFun n₁ n₂ ψ := by
  rw [cstClassFun_def]
  exact mul_nonneg (Real.rpow_nonneg hψ.1 n₁) (Real.rpow_nonneg (sub_nonneg.mpr hψ.2) n₂)

/-- For every interior chord station $\psi \in (0, 1)$ and arbitrary real exponents $n_1, n_2$,
the CST class function is strictly positive. -/
theorem cstClassFun_pos (n₁ n₂ : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < cstClassFun n₁ n₂ ψ := by
  rw [cstClassFun_def]
  exact mul_pos (Real.rpow_pos_of_pos hψ.1 n₁) (Real.rpow_pos_of_pos (sub_pos.mpr hψ.2) n₂)

/-- On the open chord interval $(0, 1)$, the CST class function is nonzero. -/
theorem cstClassFun_ne_zero (n₁ n₂ : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    cstClassFun n₁ n₂ ψ ≠ 0 :=
  (cstClassFun_pos n₁ n₂ hψ).ne'

/-- For nonnegative exponents $n_1 \ge 0$ and $n_2 \ge 0$, `cstClassFun n₁ n₂` is continuous on
the closed unit chord $[0, 1]$. -/
theorem continuousOn_cstClassFun {n₁ n₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    ContinuousOn (cstClassFun n₁ n₂) (Set.Icc 0 1) := by
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hn₁
  · exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hn₂

/-- Rounded-leading-edge, sharp-trailing-edge airfoil CST class function
$c_{1/2}^{1}(\psi) = \psi^{1/2}(1 - \psi)^{1}$. -/
noncomputable def airfoilClassFun (ψ : ℝ) : ℝ :=
  cstClassFun (1 / 2) 1 ψ

/-- Definitional unfolding of `airfoilClassFun`. -/
lemma airfoilClassFun_def (ψ : ℝ) :
    airfoilClassFun ψ = cstClassFun (1 / 2) 1 ψ := by rfl

/-- For $\psi \ge 0$, the airfoil CST class function equals $\sqrt{\psi}(1 - \psi)$. -/
theorem airfoilClassFun_eq_sqrt_mul {ψ : ℝ} (hψ : 0 ≤ ψ) :
    airfoilClassFun ψ = √ψ * (1 - ψ) := by
  have hsqrt : ψ ^ (1 / 2 : ℝ) = √ψ := by
    symm
    refine (Real.sqrt_eq_iff_eq_sq hψ (Real.rpow_nonneg hψ _)).mpr ?_
    rw [sq, ← Real.rpow_add_of_nonneg hψ (by norm_num) (by norm_num)]
    norm_num
  rw [airfoilClassFun_def, cstClassFun_def, hsqrt, Real.rpow_one]

/-- The airfoil CST class function vanishes at the leading edge $\psi = 0$. -/
@[simp, grind =]
theorem airfoilClassFun_zero : airfoilClassFun 0 = 0 :=
  cstClassFun_zero_left (by norm_num) 1

/-- The airfoil CST class function vanishes at the trailing edge $\psi = 1$. -/
@[simp, grind =]
theorem airfoilClassFun_one : airfoilClassFun 1 = 0 :=
  cstClassFun_one_right (1 / 2) zero_lt_one

/-- Nonnegativity of `airfoilClassFun` on $[0, 1]$. -/
theorem airfoilClassFun_nonneg {ψ : ℝ} (hψ : ψ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ airfoilClassFun ψ :=
  cstClassFun_nonneg (1 / 2) 1 hψ

/-- Strict positivity of `airfoilClassFun` on the open chord $(0, 1)$. -/
theorem airfoilClassFun_pos {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < airfoilClassFun ψ :=
  cstClassFun_pos (1 / 2) 1 hψ

/-- Continuity of `airfoilClassFun` on $[0, 1]$. -/
theorem continuousOn_airfoilClassFun : ContinuousOn airfoilClassFun (Set.Icc 0 1) :=
  continuousOn_cstClassFun (by norm_num) zero_le_one

/-! ### 2. Monomial & Bernstein Shape Functions, Partition of Unity & Peak Equidistribution -/

/-- Monomial CST shape function $s(\psi) = \sum_{i=0}^{n} A_i \psi^i$ of order $n$. -/
def cstMonomialShape (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), A i * ψ ^ (i : ℕ)

/-- Definitional unfolding of `cstMonomialShape`. -/
lemma cstMonomialShape_def (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstMonomialShape n A ψ = ∑ i : Fin (n + 1), A i * ψ ^ (i : ℕ) := by rfl

/-- Bernstein basis component $K_{i,n} \psi^i (1 - \psi)^{n - i}$ of order $n$ and index
$i \in \{0, \dots, n\}$, where $K_{i,n} = \binom{n}{i}$. -/
def cstBernsteinBasis (n : ℕ) (i : Fin (n + 1)) (ψ : ℝ) : ℝ :=
  (n.choose i : ℝ) * ψ ^ (i : ℕ) * (1 - ψ) ^ (n - (i : ℕ))

/-- Definitional unfolding of `cstBernsteinBasis`. -/
lemma cstBernsteinBasis_def (n : ℕ) (i : Fin (n + 1)) (ψ : ℝ) :
    cstBernsteinBasis n i ψ = (n.choose i : ℝ) * ψ ^ (i : ℕ) * (1 - ψ) ^ (n - (i : ℕ)) := by rfl

/-- Pointwise agreement between `cstBernsteinBasis` and evaluation of `bernsteinPolynomial ℝ n i`.
-/
theorem cstBernsteinBasis_eq_eval_bernsteinPolynomial (n : ℕ) (i : Fin (n + 1)) (ψ : ℝ) :
    cstBernsteinBasis n i ψ = (bernsteinPolynomial ℝ n i).eval ψ := by
  simp [cstBernsteinBasis_def, bernsteinPolynomial]

/-- Nonnegativity of every Bernstein basis component on $[0, 1]$. -/
theorem cstBernsteinBasis_nonneg (n : ℕ) (i : Fin (n + 1)) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cstBernsteinBasis n i ψ := by
  rw [cstBernsteinBasis_eq_eval_bernsteinPolynomial]
  exact Polynomial.bernsteinPolynomial_eval_nonneg hψ.1 hψ.2

/-- Strict positivity of every Bernstein basis component on the open chord $(0, 1)$. -/
theorem cstBernsteinBasis_pos (n : ℕ) (i : Fin (n + 1)) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < cstBernsteinBasis n i ψ := by
  rw [cstBernsteinBasis_eq_eval_bernsteinPolynomial]
  exact Polynomial.bernsteinPolynomial_eval_pos (Nat.lt_succ_iff.mp i.2) hψ.1 hψ.2

/-- Continuity of `cstBernsteinBasis n i` on $\mathbb{R}$. -/
theorem continuous_cstBernsteinBasis (n : ℕ) (i : Fin (n + 1)) :
    Continuous (cstBernsteinBasis n i) := by
  change Continuous fun ψ : ℝ ↦ (n.choose i : ℝ) * ψ ^ (i : ℕ) * (1 - ψ) ^ (n - (i : ℕ))
  exact (continuous_const.mul (continuous_pow _)).mul
    ((continuous_const.sub continuous_id).pow _)

/-- Bernstein CST shape function
$S(\psi) = \sum_{i=0}^{n} A_i \binom{n}{i} \psi^i (1 - \psi)^{n - i}$ of order $n$. -/
def cstBernsteinShape (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), A i * cstBernsteinBasis n i ψ

/-- Definitional unfolding of `cstBernsteinShape`. -/
lemma cstBernsteinShape_def (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstBernsteinShape n A ψ = ∑ i : Fin (n + 1), A i * cstBernsteinBasis n i ψ := by rfl

@[simp, grind =]
theorem cstBernsteinShape_zero_coeff (n : ℕ) (ψ : ℝ) :
    cstBernsteinShape n 0 ψ = 0 := by
  simp [cstBernsteinShape_def]

/-- Additivity of `cstBernsteinShape` in the Bernstein weight vector. -/
theorem cstBernsteinShape_add (n : ℕ) (A B : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstBernsteinShape n (A + B) ψ = cstBernsteinShape n A ψ + cstBernsteinShape n B ψ := by
  simp [cstBernsteinShape_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `cstBernsteinShape` in the Bernstein weight vector. -/
theorem cstBernsteinShape_smul (n : ℕ) (c : ℝ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstBernsteinShape n (c • A) ψ = c * cstBernsteinShape n A ψ := by
  simp [cstBernsteinShape_def, mul_assoc, ← Finset.mul_sum]

/-- Negation equivariance of `cstBernsteinShape` in the Bernstein weight vector. -/
theorem cstBernsteinShape_neg (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstBernsteinShape n (-A) ψ = -cstBernsteinShape n A ψ := by
  simp [cstBernsteinShape_def, Finset.sum_neg_distrib]

/-- Continuity of `cstBernsteinShape n A` on $\mathbb{R}$. -/
theorem continuous_cstBernsteinShape (n : ℕ) (A : Fin (n + 1) → ℝ) :
    Continuous (cstBernsteinShape n A) := by
  change Continuous fun ψ : ℝ ↦ ∑ i : Fin (n + 1), A i * cstBernsteinBasis n i ψ
  have hsum : Continuous (∑ i : Fin (n + 1), fun ψ : ℝ ↦ A i * cstBernsteinBasis n i ψ) :=
    Finset.sum_induction _ (fun f : ℝ → ℝ ↦ Continuous f)
      (fun _ _ hf hg ↦ hf.add hg) continuous_zero
      (fun i _ ↦ continuous_const.mul (continuous_cstBernsteinBasis n i))
  exact hsum.congr fun ψ ↦ by simp

/-- At the leading edge $\psi = 0$, the Bernstein shape function evaluates to the first
coefficient $A_0$. -/
@[simp, grind =]
theorem cstBernsteinShape_at_zero (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstBernsteinShape n A 0 = A 0 := by
  simp_rw [cstBernsteinShape_def, cstBernsteinBasis_eq_eval_bernsteinPolynomial,
    bernsteinPolynomial.eval_at_0]
  rw [Fin.sum_univ_succ]
  simp

/-- At the trailing edge $\psi = 1$, the Bernstein shape function evaluates to the last
coefficient $A_n$. -/
@[simp, grind =]
theorem cstBernsteinShape_at_one (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstBernsteinShape n A 1 = A (Fin.last n) := by
  simp_rw [cstBernsteinShape_def, cstBernsteinBasis_eq_eval_bernsteinPolynomial,
    bernsteinPolynomial.eval_at_1]
  rw [Fin.sum_univ_castSucc]
  have hzero : (∑ i : Fin n, A i.castSucc * (if (i.castSucc : ℕ) = n then (1 : ℝ) else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Fin.val_castSucc, i.isLt.ne]
  rw [hzero, zero_add]
  simp

/-- Partition of unity for the Bernstein basis polynomials of degree $n$ at every
$\psi \in \mathbb{R}$. -/
@[simp]
theorem sum_cstBernsteinBasis (n : ℕ) (ψ : ℝ) :
    (∑ i : Fin (n + 1), cstBernsteinBasis n i ψ) = 1 := by
  simp_rw [cstBernsteinBasis_eq_eval_bernsteinPolynomial]
  rw [← Polynomial.eval_finsetSum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bernsteinPolynomial ℝ n k),
    bernsteinPolynomial.sum ℝ n, Polynomial.eval_one]

/-- Unit shape function decomposition: setting every Bernstein weight equal to $1$ yields the
constant unit shape function $S(\psi) = 1$ for all $\psi \in \mathbb{R}$. -/
@[simp, grind =]
theorem cstBernsteinShape_const_one (n : ℕ) (ψ : ℝ) :
    cstBernsteinShape n (fun _ ↦ 1) ψ = 1 := by
  simp [cstBernsteinShape_def, sum_cstBernsteinBasis]

/-- Setting every Bernstein weight equal to a constant $c \in \mathbb{R}$ yields the constant
shape function $S(\psi) = c$ for all $\psi \in \mathbb{R}$. -/
@[simp]
theorem cstBernsteinShape_const (n : ℕ) (c ψ : ℝ) :
    cstBernsteinShape n (fun _ ↦ c) ψ = c := by
  rw [cstBernsteinShape_def, ← Finset.mul_sum, sum_cstBernsteinBasis, mul_one]

/-- Strict global maximum of each Bernstein basis component at its equally spaced chord station
$i / n \in [0, 1]$: for $n > 0$, every $\psi \in [0, 1]$ with $\psi \ne i / n$ satisfies
`cstBernsteinBasis n i ψ < cstBernsteinBasis n i (i / n)`. -/
theorem cstBernsteinBasis_lt_of_ne {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc (0 : ℝ) 1) (hne : ψ ≠ (i : ℝ) / (n : ℝ)) :
    cstBernsteinBasis n i ψ < cstBernsteinBasis n i ((i : ℝ) / (n : ℝ)) := by
  have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hi_pos
  · have hi0' : (i : ℕ) = 0 := hi0.symm
    have hψ_ne0 : ψ ≠ 0 := by simpa [hi0'] using hne
    have hψ_pos : 0 < ψ := lt_of_le_of_ne hψ.1 hψ_ne0.symm
    simp only [cstBernsteinBasis_def, hi0', Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero, CharP.cast_eq_zero, zero_div, sub_zero, one_pow]
    exact pow_lt_one₀ (sub_nonneg.mpr hψ.2) (sub_lt_self 1 hψ_pos) hn.ne'
  · rcases eq_or_lt_of_le hi_le with hin | hi_lt
    · have hψ_ne1 : ψ ≠ 1 := by simpa [hin, div_self hn_pos.ne'] using hne
      have hψ_lt1 : ψ < 1 := lt_of_le_of_ne hψ.2 hψ_ne1
      simp only [cstBernsteinBasis_def, hin, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, pow_zero, mul_one, div_self hn_pos.ne', one_pow]
      exact pow_lt_one₀ hψ.1 hψ_lt1 hn.ne'
    · set k : ℕ := (i : ℕ)
      set m : ℕ := n - k
      have hm_pos : 0 < m := Nat.sub_pos_of_lt hi_lt
      set p : ℝ := (k : ℝ) / (n : ℝ)
      set q : ℝ := (m : ℝ) / (n : ℝ)
      have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hi_pos) hn_pos
      have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hm_pos) hn_pos
      have hpq : p + q = 1 := by
        dsimp [p, q]
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hi_le, div_self hn_pos.ne']
      have h1sub_p : 1 - p = q := by linarith
      have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, by linarith⟩
      rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
      · have hzero : cstBernsteinBasis n i 0 = 0 := by
          rw [cstBernsteinBasis_def, zero_pow hi_pos.ne', mul_zero, zero_mul]
        rw [hzero]
        exact cstBernsteinBasis_pos n i hp_Ioo
      · rcases eq_or_lt_of_le hψ.2 with rfl | hψ1
        · have hzero : cstBernsteinBasis n i 1 = 0 := by
            rw [cstBernsteinBasis_def, sub_self, zero_pow hm_pos.ne', mul_zero]
          rw [hzero]
          exact cstBernsteinBasis_pos n i hp_Ioo
        · have hu_pos : 0 < ψ / p := div_pos hψ0 hp_pos
          have hv_pos : 0 < (1 - ψ) / q := div_pos (sub_pos.mpr hψ1) hq_pos
          have huv_comb : p * (ψ / p) + q * ((1 - ψ) / q) = 1 := by
            rw [mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hq_pos.ne', add_sub_cancel]
          have huv_ne : ψ / p ≠ (1 - ψ) / q := by
            intro heq
            have h1 : ψ / p = 1 := by
              calc
                ψ / p = (p + q) * (ψ / p) := by rw [hpq, one_mul]
                _ = p * (ψ / p) + q * ((1 - ψ) / q) := by rw [add_mul, heq]
                _ = 1 := huv_comb
            exact hne ((div_eq_one_iff_eq hp_pos.ne').mp h1)
          have hconc := strictConcaveOn_log_Ioi.2 hu_pos hv_pos huv_ne hp_pos hq_pos hpq
          simp only [smul_eq_mul, huv_comb, Real.log_one] at hconc
          have hlog_neg : (k : ℝ) * Real.log (ψ / p) + (m : ℝ) * Real.log ((1 - ψ) / q) < 0 := by
            have hnk : (n : ℝ) * p = k := mul_div_cancel₀ _ hn_pos.ne'
            have hnm : (n : ℝ) * q = m := mul_div_cancel₀ _ hn_pos.ne'
            calc
              (k : ℝ) * Real.log (ψ / p) + (m : ℝ) * Real.log ((1 - ψ) / q)
                = (n : ℝ) * (p * Real.log (ψ / p) + q * Real.log ((1 - ψ) / q)) := by
                  rw [← hnk, ← hnm]; ring
              _ < (n : ℝ) * 0 := mul_lt_mul_of_pos_left hconc hn_pos
              _ = 0 := mul_zero _
          have hratio_pos : 0 < (ψ / p) ^ k * ((1 - ψ) / q) ^ m :=
            mul_pos (pow_pos hu_pos k) (pow_pos hv_pos m)
          have hlog_eq : Real.log ((ψ / p) ^ k * ((1 - ψ) / q) ^ m) =
              (k : ℝ) * Real.log (ψ / p) + (m : ℝ) * Real.log ((1 - ψ) / q) := by
            rw [Real.log_mul (pow_pos hu_pos k).ne' (pow_pos hv_pos m).ne',
              Real.log_pow, Real.log_pow]
          have hratio_lt1 : (ψ / p) ^ k * ((1 - ψ) / q) ^ m < 1 := by
            calc
              (ψ / p) ^ k * ((1 - ψ) / q) ^ m
                = Real.exp (Real.log ((ψ / p) ^ k * ((1 - ψ) / q) ^ m)) :=
                  (Real.exp_log hratio_pos).symm
              _ < Real.exp 0 := Real.exp_lt_exp.mpr (hlog_eq.trans_lt hlog_neg)
              _ = 1 := Real.exp_zero
          have hprod_lt : ψ ^ k * (1 - ψ) ^ m < p ^ k * (1 - p) ^ m := by
            have hdenom_pos : 0 < p ^ k * q ^ m := mul_pos (pow_pos hp_pos k) (pow_pos hq_pos m)
            calc
              ψ ^ k * (1 - ψ) ^ m
                = ((ψ / p) ^ k * ((1 - ψ) / q) ^ m) * (p ^ k * q ^ m) := by
                  rw [div_pow ψ p k, div_pow (1 - ψ) q m]
                  field_simp [hp_pos.ne', hq_pos.ne']
              _ < 1 * (p ^ k * q ^ m) := mul_lt_mul_of_pos_right hratio_lt1 hdenom_pos
              _ = p ^ k * (1 - p) ^ m := by rw [one_mul, h1sub_p]
          have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos hi_le)
          simp only [cstBernsteinBasis_def]
          calc
            (n.choose k : ℝ) * ψ ^ k * (1 - ψ) ^ m
              = (n.choose k : ℝ) * (ψ ^ k * (1 - ψ) ^ m) := by ring
            _ < (n.choose k : ℝ) * (p ^ k * (1 - p) ^ m) :=
                mul_lt_mul_of_pos_left hprod_lt hchoose_pos
            _ = (n.choose k : ℝ) * p ^ k * (1 - p) ^ m := by ring

/-- Component peak equidistribution: for $n > 0$ and every $i \in \{0, \dots, n\}$,
`cstBernsteinBasis n i` attains its global maximum on $[0, 1]$ at the equally spaced chord
station $i / n$. -/
theorem isMaxOn_cstBernsteinBasis_Icc {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    IsMaxOn (cstBernsteinBasis n i) (Set.Icc 0 1) ((i : ℝ) / (n : ℝ)) := by
  intro ψ hψ
  rcases eq_or_ne ψ ((i : ℝ) / (n : ℝ)) with rfl | hne
  · exact le_rfl
  · exact (cstBernsteinBasis_lt_of_ne hn i hψ hne).le

/-! ### 3. Change-of-Basis Linear Equivalence Between Bernstein and Monomial Shapes -/

/-- Linear polynomial synthesis map sending Bernstein CST coefficients $A : \mathrm{Fin}(n+1) \to
\mathbb{R}$ to $\sum_{i=0}^{n} A_i B_{i,n}(X) \in \mathbb{R}[X]$. -/
noncomputable def cstBernsteinPolyMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun A := ∑ i : Fin (n + 1), Polynomial.C (A i) * bernsteinPolynomial ℝ n i
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, ← C_eq_algebraMap, Algebra.smul_def]

/-- Definitional unfolding of `cstBernsteinPolyMap`. -/
lemma cstBernsteinPolyMap_apply (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstBernsteinPolyMap n A =
      ∑ i : Fin (n + 1), Polynomial.C (A i) * bernsteinPolynomial ℝ n i := by rfl

/-- Evaluating `cstBernsteinPolyMap n A` at $\psi$ recovers `cstBernsteinShape n A ψ`. -/
@[simp, grind =]
theorem eval_cstBernsteinPolyMap (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    (cstBernsteinPolyMap n A).eval ψ = cstBernsteinShape n A ψ := by
  simp [cstBernsteinPolyMap_apply, cstBernsteinShape_def,
    cstBernsteinBasis_eq_eval_bernsteinPolynomial, eval_finsetSum]

private lemma degree_one_sub_X_pow_le_nat (m : ℕ) :
    ((1 - Polynomial.X : ℝ[X]) ^ m).degree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hsub : (1 - Polynomial.X : ℝ[X]).degree ≤ 1 :=
      (degree_sub_le 1 Polynomial.X).trans (by simp)
    refine (degree_mul_le _ _).trans ((add_le_add ih hsub).trans ?_)
    exact_mod_cast le_rfl

private lemma degree_bernsteinPolynomial_real_le (n : ℕ) (i : Fin (n + 1)) :
    (bernsteinPolynomial ℝ n i).degree ≤ n := by
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
  rw [bernsteinPolynomial]
  have h1 : ((n.choose i : ℝ[X]) * Polynomial.X ^ (i : ℕ)).degree ≤ ((i : ℕ) : WithBot ℕ) :=
    (degree_mul_le _ _).trans
      ((add_le_add (degree_natCast_le _) (degree_X_pow_le _)).trans (by simp))
  refine (degree_mul_le _ _).trans
    ((add_le_add h1 (degree_one_sub_X_pow_le_nat (n - i))).trans ?_)
  exact_mod_cast (Nat.add_sub_of_le hi).le

/-- Every Bernstein shape polynomial synthesized from $A : \mathrm{Fin}(n+1) \to \mathbb{R}$ lies
in `Polynomial.degreeLE ℝ n`. -/
theorem cstBernsteinPolyMap_mem_degreeLE (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstBernsteinPolyMap n A ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE, cstBernsteinPolyMap_apply]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [← Polynomial.smul_eq_C_mul]
  exact (Polynomial.degree_smul_le _ _).trans (degree_bernsteinPolynomial_real_le n i)

/-- Injectivity of the Bernstein polynomial synthesis map `cstBernsteinPolyMap n`, proved via
iterated differentiation at $\psi = 0$. -/
theorem cstBernsteinPolyMap_injective (n : ℕ) :
    Function.Injective (cstBernsteinPolyMap n) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  suffices ∀ k : ℕ, (hk : k < n + 1) → A ⟨k, hk⟩ = 0 by
    ext ⟨k, hk⟩
    exact this k hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hderiv0 : (Polynomial.derivative^[k] (cstBernsteinPolyMap n A)).eval 0 = 0 := by
      rw [hA, Polynomial.iterate_derivative_zero, Polynomial.eval_zero]
    rw [cstBernsteinPolyMap_apply, Polynomial.iterate_derivative_sum,
      Polynomial.eval_finsetSum] at hderiv0
    have hsingle : (∑ i : Fin (n + 1),
        (Polynomial.derivative^[k] (Polynomial.C (A i) * bernsteinPolynomial ℝ n i)).eval 0) =
        A ⟨k, hk⟩ * (Polynomial.derivative^[k] (bernsteinPolynomial ℝ n k)).eval 0 := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.iterate_derivative_C_mul]
      · intro i _ hne
        rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
        have hval_ne : (i : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [ih i.1 hlt i.2, zero_mul]
        · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ n hgt, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsingle] at hderiv0
    exact (mul_eq_zero.mp hderiv0).resolve_right
      (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ n k (Nat.lt_succ_iff.mp hk))

/-- Linear independence over $\mathbb{R}$ of the Bernstein basis polynomials of degree $n$. -/
theorem linearIndependent_bernsteinPolynomial_real (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦ bernsteinPolynomial ℝ n i) := by
  rw [Fintype.linearIndependent_iff]
  intro A hA
  have hzero : cstBernsteinPolyMap n A = 0 := by
    rw [cstBernsteinPolyMap_apply]
    simpa [Algebra.smul_def, C_eq_algebraMap] using hA
  exact congrFun (cstBernsteinPolyMap_injective n (hzero.trans (map_zero _).symm))

private noncomputable def cstBernsteinToMonomialLinearMap (n : ℕ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (Polynomial.degreeLTEquiv ℝ (n + 1)).toLinearMap.comp
    ((cstBernsteinPolyMap n).codRestrict (Polynomial.degreeLT ℝ (n + 1)) fun A ↦ by
      rw [Polynomial.degreeLT_succ_eq_degreeLE]
      exact cstBernsteinPolyMap_mem_degreeLE n A)

private lemma cstBernsteinToMonomialLinearMap_bijective (n : ℕ) :
    Function.Bijective (cstBernsteinToMonomialLinearMap n) := by
  have hinj : Function.Injective (cstBernsteinToMonomialLinearMap n) := by
    intro A B hAB
    have hcod := (Polynomial.degreeLTEquiv ℝ (n + 1)).injective hAB
    exact cstBernsteinPolyMap_injective n (congrArg Subtype.val hcod)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The image of `cstBernsteinPolyMap n` equals the submodule `Polynomial.degreeLE ℝ n` of real
polynomials of degree at most $n$. -/
theorem range_cstBernsteinPolyMap (n : ℕ) :
    LinearMap.range (cstBernsteinPolyMap n) = Polynomial.degreeLE ℝ n := by
  apply le_antisymm
  · rintro _ ⟨A, rfl⟩
    exact cstBernsteinPolyMap_mem_degreeLE n A
  · intro p hp
    have hp' : p ∈ Polynomial.degreeLT ℝ (n + 1) := by
      rwa [Polynomial.degreeLT_succ_eq_degreeLE]
    obtain ⟨A, hA⟩ := (cstBernsteinToMonomialLinearMap_bijective n).2
      (Polynomial.degreeLTEquiv ℝ (n + 1) ⟨p, hp'⟩)
    refine ⟨A, ?_⟩
    have hsub := (Polynomial.degreeLTEquiv ℝ (n + 1)).injective hA
    exact congrArg Subtype.val hsub

/-- Change-of-basis `ℝ`-linear equivalence sending Bernstein shape coefficients
$A : \mathrm{Fin}(n+1) \to \mathbb{R}$ to the unique monomial shape coefficients
$B : \mathrm{Fin}(n+1) \to \mathbb{R}$ representing the same polynomial of degree at most $n$. -/
noncomputable def cstBernsteinToMonomialEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.ofBijective (cstBernsteinToMonomialLinearMap n)
    (cstBernsteinToMonomialLinearMap_bijective n)

/-- Explicit coefficient formula: entry $j$ of `cstBernsteinToMonomialEquiv n A` is the $j$-th
monomial coefficient of `cstBernsteinPolyMap n A`. -/
theorem cstBernsteinToMonomialEquiv_apply (n : ℕ) (A : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    cstBernsteinToMonomialEquiv n A j = (cstBernsteinPolyMap n A).coeff j := by rfl

/-- Exact pointwise identity between the monomial CST shape function evaluated at
`cstBernsteinToMonomialEquiv n A` and the Bernstein CST shape function evaluated at `A` across
all $\psi \in \mathbb{R}$. -/
@[simp, grind =]
theorem cstMonomialShape_cstBernsteinToMonomialEquiv (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstMonomialShape n (cstBernsteinToMonomialEquiv n A) ψ = cstBernsteinShape n A ψ := by
  have hp : cstBernsteinPolyMap n A ∈ Polynomial.degreeLT ℝ (n + 1) := by
    rw [Polynomial.degreeLT_succ_eq_degreeLE]
    exact cstBernsteinPolyMap_mem_degreeLE n A
  rw [← eval_cstBernsteinPolyMap n A ψ, Polynomial.eval_eq_sum_degreeLTEquiv hp ψ]
  rfl

/-- Inverse change-of-basis identity: converting any monomial coefficient vector $B$ via
`(cstBernsteinToMonomialEquiv n).symm` reproduces `cstMonomialShape n B` at every $\psi$. -/
@[simp, grind =]
theorem cstBernsteinShape_cstBernsteinToMonomialEquiv_symm (n : ℕ) (B : Fin (n + 1) → ℝ)
    (ψ : ℝ) :
    cstBernsteinShape n ((cstBernsteinToMonomialEquiv n).symm B) ψ =
      cstMonomialShape n B ψ := by
  rw [← cstMonomialShape_cstBernsteinToMonomialEquiv, LinearEquiv.apply_symm_apply]

/-- The Bernstein and monomial CST shape parameterizations of order $n$ span the exact same
family of real shape functions $\mathbb{R} \to \mathbb{R}$. -/
theorem range_cstBernsteinShape_eq_range_cstMonomialShape (n : ℕ) :
    Set.range (cstBernsteinShape n) = Set.range (cstMonomialShape n) := by
  ext f
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨cstBernsteinToMonomialEquiv n A,
      funext (cstMonomialShape_cstBernsteinToMonomialEquiv n A)⟩
  · rintro ⟨B, rfl⟩
    exact ⟨(cstBernsteinToMonomialEquiv n).symm B,
      funext (cstBernsteinShape_cstBernsteinToMonomialEquiv_symm n B)⟩

/-! ### 4. CST Curves, Paired Upper/Lower Airfoil Surfaces, Symmetry & Perturbation Box -/

/-- General CST curve $y(\psi) = c_{n_1}^{n_2}(\psi) S(\psi)$ combining class exponents
$(n_1, n_2)$ with Bernstein shape coefficients $A : \mathrm{Fin}(n+1) \to \mathbb{R}$. -/
noncomputable def cstCurve (n₁ n₂ : ℝ) (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) : ℝ :=
  cstClassFun n₁ n₂ ψ * cstBernsteinShape n A ψ

/-- Definitional unfolding of `cstCurve`. -/
lemma cstCurve_def (n₁ n₂ : ℝ) (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstCurve n₁ n₂ n A ψ = cstClassFun n₁ n₂ ψ * cstBernsteinShape n A ψ := by rfl

@[simp, grind =]
theorem cstCurve_zero_left {n₁ : ℝ} (hn₁ : 0 < n₁) (n₂ : ℝ) (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstCurve n₁ n₂ n A 0 = 0 := by
  rw [cstCurve_def, cstClassFun_zero_left hn₁, zero_mul]

@[simp, grind =]
theorem cstCurve_one_right (n₁ : ℝ) {n₂ : ℝ} (hn₂ : 0 < n₂) (n : ℕ) (A : Fin (n + 1) → ℝ) :
    cstCurve n₁ n₂ n A 1 = 0 := by
  rw [cstCurve_def, cstClassFun_one_right n₁ hn₂, zero_mul]

@[simp, grind =]
theorem cstCurve_zero_coeff (n₁ n₂ : ℝ) (n : ℕ) (ψ : ℝ) :
    cstCurve n₁ n₂ n 0 ψ = 0 := by
  simp [cstCurve_def]

/-- Additivity of `cstCurve` in the Bernstein weight vector. -/
theorem cstCurve_add (n₁ n₂ : ℝ) (n : ℕ) (A B : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstCurve n₁ n₂ n (A + B) ψ = cstCurve n₁ n₂ n A ψ + cstCurve n₁ n₂ n B ψ := by
  rw [cstCurve_def, cstBernsteinShape_add, mul_add, cstCurve_def, cstCurve_def]

/-- Scalar homogeneity of `cstCurve` in the Bernstein weight vector. -/
theorem cstCurve_smul (n₁ n₂ : ℝ) (n : ℕ) (c : ℝ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstCurve n₁ n₂ n (c • A) ψ = c * cstCurve n₁ n₂ n A ψ := by
  rw [cstCurve_def, cstBernsteinShape_smul, cstCurve_def, mul_left_comm]

/-- Negation equivariance of `cstCurve` in the Bernstein weight vector. -/
theorem cstCurve_neg (n₁ n₂ : ℝ) (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    cstCurve n₁ n₂ n (-A) ψ = -cstCurve n₁ n₂ n A ψ := by
  rw [cstCurve_def, cstBernsteinShape_neg, mul_neg, cstCurve_def]

/-- Unit-shape CST curve: when $A_i = 1$ for all $i$, `cstCurve` reduces to `cstClassFun`. -/
@[simp, grind =]
theorem cstCurve_const_one (n₁ n₂ : ℝ) (n : ℕ) (ψ : ℝ) :
    cstCurve n₁ n₂ n (fun _ ↦ 1) ψ = cstClassFun n₁ n₂ ψ := by
  rw [cstCurve_def, cstBernsteinShape_const_one, mul_one]

/-- Continuity of `cstCurve n₁ n₂ n A` on $[0, 1]$ for $n_1 \ge 0$ and $n_2 \ge 0$. -/
theorem continuousOn_cstCurve {n₁ n₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (n : ℕ)
    (A : Fin (n + 1) → ℝ) :
    ContinuousOn (cstCurve n₁ n₂ n A) (Set.Icc 0 1) :=
  (continuousOn_cstClassFun hn₁ hn₂).mul (continuous_cstBernsteinShape n A).continuousOn

/-- Airfoil CST surface curve $y(\psi) = c_{1/2}^{1}(\psi) S(\psi)$ with rounded leading edge
($n_1 = 1 / 2$) and sharp trailing edge ($n_2 = 1$). -/
noncomputable def airfoilCstCurve (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) : ℝ :=
  cstCurve (1 / 2) 1 n A ψ

/-- Definitional unfolding of `airfoilCstCurve`. -/
lemma airfoilCstCurve_def (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    airfoilCstCurve n A ψ = cstCurve (1 / 2) 1 n A ψ := by rfl

@[simp, grind =]
theorem airfoilCstCurve_zero (n : ℕ) (A : Fin (n + 1) → ℝ) :
    airfoilCstCurve n A 0 = 0 :=
  cstCurve_zero_left (by norm_num) 1 n A

@[simp, grind =]
theorem airfoilCstCurve_one (n : ℕ) (A : Fin (n + 1) → ℝ) :
    airfoilCstCurve n A 1 = 0 :=
  cstCurve_one_right (1 / 2) zero_lt_one n A

/-- Negation equivariance of `airfoilCstCurve` in the Bernstein weight vector. -/
theorem airfoilCstCurve_neg (n : ℕ) (A : Fin (n + 1) → ℝ) (ψ : ℝ) :
    airfoilCstCurve n (-A) ψ = -airfoilCstCurve n A ψ :=
  cstCurve_neg (1 / 2) 1 n A ψ

/-- Additivity of `airfoilCstCurve` in the Bernstein weight vector. -/
theorem airfoilCstCurve_add (n : ℕ) (A B : Fin (n + 1) → ℝ) (ψ : ℝ) :
    airfoilCstCurve n (A + B) ψ = airfoilCstCurve n A ψ + airfoilCstCurve n B ψ :=
  cstCurve_add (1 / 2) 1 n A B ψ

/-- Upper airfoil surface curve encoded by row $0$ of a $2 \times (n + 1)$ CST parameter matrix. -/
noncomputable def cstAirfoilUpper (n : ℕ) (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) (ψ : ℝ) : ℝ :=
  airfoilCstCurve n (A 0) ψ

/-- Lower airfoil surface curve encoded by row $1$ of a $2 \times (n + 1)$ CST parameter matrix. -/
noncomputable def cstAirfoilLower (n : ℕ) (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) (ψ : ℝ) : ℝ :=
  airfoilCstCurve n (A 1) ψ

/-- Mean camber line $(y_{\mathrm{upper}}(\psi) + y_{\mathrm{lower}}(\psi)) / 2$ of a paired CST
airfoil parameterization. -/
noncomputable def cstAirfoilCamber (n : ℕ) (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) (ψ : ℝ) : ℝ :=
  (cstAirfoilUpper n A ψ + cstAirfoilLower n A ψ) / 2

/-- Chordwise thickness distribution $y_{\mathrm{upper}}(\psi) - y_{\mathrm{lower}}(\psi)$ of a
paired CST airfoil parameterization. -/
noncomputable def cstAirfoilThickness (n : ℕ) (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) (ψ : ℝ) : ℝ :=
  cstAirfoilUpper n A ψ - cstAirfoilLower n A ψ

/-- Flattening `ℝ`-linear equivalence identifying paired upper/lower $n$-th order CST airfoil
matrices `Matrix (Fin 2) (Fin (n + 1)) ℝ` with `Fin (2 * (n + 1)) → ℝ`. -/
def cstSurfaceParamsEquiv (n : ℕ) :
    Matrix (Fin 2) (Fin (n + 1)) ℝ ≃ₗ[ℝ] (Fin (2 * (n + 1)) → ℝ) :=
  (Matrix.ofLinearEquiv ℝ).symm.trans
    ((LinearEquiv.curry ℝ ℝ (Fin 2) (Fin (n + 1))).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm))

/-- A paired upper/lower $n$-th order CST airfoil parameterization has vector-space dimension
$2(n + 1)$ over $\mathbb{R}$. -/
@[simp]
theorem finrank_cstSurfaceParams (n : ℕ) :
    Module.finrank ℝ (Matrix (Fin 2) (Fin (n + 1)) ℝ) = 2 * (n + 1) := by
  rw [(cstSurfaceParamsEquiv n).finrank_eq, Module.finrank_fin_fun]

/-- Baseline NACA0012 CST coefficient matrix ($n = 2$, $6$ parameters: row $0$ upper surface,
row $1$ lower surface). -/
noncomputable def naca0012CstParams : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0.1689, 0.2699, 0.1387], ![-0.1689, -0.2699, -0.1387]]

/-- Baseline RAE2822 CST coefficient matrix ($n = 3$, $8$ parameters: row $0$ upper surface,
row $1$ lower surface). -/
noncomputable def rae2822CstParams : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0.1268, 0.4670, 0.5834, 0.2103], ![-0.1268, -0.5425, -0.5096, 0.0581]]

/-- Equally spaced interior chord stations $(j + 1) / (n + 2) \in (0, 1)$ for
$j \in \{0, \dots, n\}$. -/
noncomputable def cstInteriorUniformNodes (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ((j : ℝ) + 1) / ((n : ℝ) + 2)

/-- Every node of `cstInteriorUniformNodes n` lies strictly inside the open chord $(0, 1)$. -/
theorem cstInteriorUniformNodes_mem_Ioo (n : ℕ) (j : Fin (n + 1)) :
    cstInteriorUniformNodes n j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Injectivity of `cstInteriorUniformNodes n` on `Fin (n + 1)`. -/
theorem cstInteriorUniformNodes_injective (n : ℕ) :
    Function.Injective (cstInteriorUniformNodes n) := by
  intro i j hij
  have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [cstInteriorUniformNodes, cstInteriorUniformNodes, div_left_inj₀ hden] at hij
  have h2 : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h2)

/-- A CST curve `cstCurve n₁ n₂ n A` vanishes identically on the open chord $(0, 1)$ if and only
if the Bernstein coefficient vector $A$ is zero. -/
theorem cstCurve_eq_zero_on_Ioo_iff (n₁ n₂ : ℝ) (n : ℕ) (A : Fin (n + 1) → ℝ) :
    (∀ ψ ∈ Set.Ioo (0 : ℝ) 1, cstCurve n₁ n₂ n A ψ = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ψ _ ↦ by rw [h, cstCurve_zero_coeff]⟩
  have heval : ∀ j : Fin (n + 1),
      (cstBernsteinPolyMap n A).eval (cstInteriorUniformNodes n j) = 0 := by
    intro j
    have hj := cstInteriorUniformNodes_mem_Ioo n j
    have hcurve := h (cstInteriorUniformNodes n j) hj
    rw [cstCurve_def, ← eval_cstBernsteinPolyMap] at hcurve
    exact (mul_eq_zero.mp hcurve).resolve_left (cstClassFun_ne_zero n₁ n₂ hj)
  have hdeg : (cstBernsteinPolyMap n A).natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le
      (Polynomial.natDegree_le_of_degree_le
        (Polynomial.mem_degreeLE.mp (cstBernsteinPolyMap_mem_degreeLE n A)))
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (cstBernsteinPolyMap n A) (cstInteriorUniformNodes_injective n) heval hdeg
  exact cstBernsteinPolyMap_injective n (hp0.trans (map_zero _).symm)

/-- Chord-symmetry characterization for paired airfoil CST matrices: the lower-surface Bernstein
weights equal the negation of the upper-surface weights ($A_1 = -A_0$) if and only if the lower
surface equals the negated upper surface across the entire chord $[0, 1]$. -/
theorem airfoilCstCurve_lower_eq_neg_upper_iff {n : ℕ}
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    A 1 = -A 0 ↔
      ∀ ψ ∈ Set.Icc (0 : ℝ) 1, airfoilCstCurve n (A 1) ψ = -airfoilCstCurve n (A 0) ψ := by
  constructor
  · intro h ψ _
    rw [h, airfoilCstCurve_neg]
  · intro h
    have hsum : ∀ ψ ∈ Set.Ioo (0 : ℝ) 1, cstCurve (1 / 2) 1 n (A 1 + A 0) ψ = 0 := by
      intro ψ hψ
      have hIcc : ψ ∈ Set.Icc (0 : ℝ) 1 := ⟨hψ.1.le, hψ.2.le⟩
      have hψ_eq := h ψ hIcc
      rw [← airfoilCstCurve_def, airfoilCstCurve_add, hψ_eq, neg_add_cancel]
    have hzero := (cstCurve_eq_zero_on_Ioo_iff (1 / 2) 1 n (A 1 + A 0)).mp hsum
    exact eq_neg_of_add_eq_zero_left hzero

/-- The baseline NACA0012 CST matrix has equal-and-opposite lower and upper Bernstein rows. -/
theorem naca0012CstParams_lower_eq_neg_upper :
    naca0012CstParams 1 = -naca0012CstParams 0 := by
  ext j
  fin_cases j <;> norm_num [naca0012CstParams]

/-- Symmetry of the NACA0012 CST airfoil about the chord line across $[0, 1]$. -/
theorem naca0012_symmetric :
    ∀ ψ ∈ Set.Icc (0 : ℝ) 1,
      airfoilCstCurve 2 (naca0012CstParams 1) ψ =
        -airfoilCstCurve 2 (naca0012CstParams 0) ψ :=
  (airfoilCstCurve_lower_eq_neg_upper_iff naca0012CstParams).mp
    naca0012CstParams_lower_eq_neg_upper

/-- Identically zero camber line of the baseline NACA0012 CST airfoil at all $\psi \in \mathbb{R}$.
-/
@[simp, grind =]
theorem naca0012_camber_eq_zero (ψ : ℝ) :
    cstAirfoilCamber 2 naca0012CstParams ψ = 0 := by
  rw [cstAirfoilCamber, cstAirfoilUpper, cstAirfoilLower,
    naca0012CstParams_lower_eq_neg_upper, airfoilCstCurve_neg, add_neg_cancel, zero_div]

/-- Strict interior thickness positivity of the baseline NACA0012 CST airfoil on $(0, 1)$. -/
theorem naca0012_thickness_pos {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < cstAirfoilThickness 2 naca0012CstParams ψ := by
  rw [cstAirfoilThickness, cstAirfoilUpper, cstAirfoilLower,
    naca0012CstParams_lower_eq_neg_upper, airfoilCstCurve_neg, sub_neg_eq_add, ← two_mul,
    airfoilCstCurve_def, cstCurve_def]
  have hclass : 0 < cstClassFun (1 / 2) 1 ψ := airfoilClassFun_pos hψ
  have hshape : 0 < cstBernsteinShape 2 (naca0012CstParams 0) ψ := by
    rw [cstBernsteinShape_def]
    refine Finset.sum_pos (fun j _ ↦ mul_pos ?_ (cstBernsteinBasis_pos 2 j hψ))
      Finset.univ_nonempty
    fin_cases j <;> norm_num [naca0012CstParams]
  positivity

/-- The baseline RAE2822 CST matrix has non-opposite upper and lower rows ($A_1 \ne -A_0$). -/
theorem rae2822CstParams_lower_ne_neg_upper :
    rae2822CstParams 1 ≠ -rae2822CstParams 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num [rae2822CstParams] at h1

/-- Camber asymmetry of the baseline RAE2822 CST airfoil: there exists an interior chord station
$\psi \in (0, 1)$ where $y_{\mathrm{lower}}(\psi) \ne -y_{\mathrm{upper}}(\psi)$. -/
theorem rae2822_asymmetric :
    ∃ ψ ∈ Set.Ioo (0 : ℝ) 1,
      airfoilCstCurve 3 (rae2822CstParams 1) ψ ≠
        -airfoilCstCurve 3 (rae2822CstParams 0) ψ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro h
  have hsum : airfoilCstCurve 3 (rae2822CstParams 1 + rae2822CstParams 0) (1 / 2) = 0 := by
    rw [airfoilCstCurve_add, h, neg_add_cancel]
  rw [airfoilCstCurve_def, cstCurve_def] at hsum
  have hclass : cstClassFun (1 / 2) 1 (1 / 2) ≠ 0 :=
    cstClassFun_ne_zero (1 / 2) 1 (by norm_num)
  have hshape := (mul_eq_zero.mp hsum).resolve_left hclass
  rw [cstBernsteinShape_def, Fin.sum_univ_four] at hshape
  norm_num [rae2822CstParams, cstBernsteinBasis_def] at hshape

/-- Default relative CST coefficient perturbation half-width $\delta = 3 / 10$ ($\pm 30\%$) used
for ROM training, validation, and Monte Carlo uncertainty quantification. -/
noncomputable def cstDefaultPerturbRadius : ℝ := 3 / 10

/-- Entrywise relative CST perturbation hyperrectangle around a baseline airfoil matrix $A_0$:
$|A_{r,j} - (A_0)_{r,j}| \le \delta |(A_0)_{r,j}|$ for all $r \in \{0, 1\}$ and
$j \in \{0, \dots, n\}$. -/
def cstPerturbBox {n : ℕ} (δ : ℝ) (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    Set (Matrix (Fin 2) (Fin (n + 1)) ℝ) :=
  {A | ∀ r j, |A r j - A₀ r j| ≤ δ * |A₀ r j|}

@[simp, grind =]
theorem mem_cstPerturbBox_iff {n : ℕ} {δ : ℝ} {A₀ A : Matrix (Fin 2) (Fin (n + 1)) ℝ} :
    A ∈ cstPerturbBox δ A₀ ↔ ∀ r j, |A r j - A₀ r j| ≤ δ * |A₀ r j| := Iff.rfl

/-- For $\delta \ge 0$, the baseline CST matrix $A_0$ belongs to its own relative perturbation
box `cstPerturbBox δ A₀`. -/
theorem self_mem_cstPerturbBox {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    A₀ ∈ cstPerturbBox δ A₀ := by
  intro r j
  simp only [sub_self, abs_zero]
  exact mul_nonneg hδ (abs_nonneg _)

/-- Convexity of the relative CST perturbation box `cstPerturbBox δ A₀` over $\mathbb{R}$. -/
theorem convex_cstPerturbBox {n : ℕ} (δ : ℝ) (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    Convex ℝ (cstPerturbBox δ A₀) := by
  intro A hA B hB a b ha hb hab r j
  have hlin : (a • A + b • B) r j - A₀ r j =
      a * (A r j - A₀ r j) + b * (B r j - A₀ r j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      a * A r j + b * B r j - A₀ r j
        = a * A r j + b * B r j - (a + b) * A₀ r j := by rw [hab, one_mul]
      _ = a * (A r j - A₀ r j) + b * (B r j - A₀ r j) := by ring
  rw [hlin]
  calc
    |a * (A r j - A₀ r j) + b * (B r j - A₀ r j)|
      ≤ |a * (A r j - A₀ r j)| + |b * (B r j - A₀ r j)| := abs_add_le _ _
    _ = a * |A r j - A₀ r j| + b * |B r j - A₀ r j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (δ * |A₀ r j|) + b * (δ * |A₀ r j|) :=
        add_le_add (mul_le_mul_of_nonneg_left (hA r j) ha)
          (mul_le_mul_of_nonneg_left (hB r j) hb)
    _ = (a + b) * (δ * |A₀ r j|) := by ring
    _ = δ * |A₀ r j| := by rw [hab, one_mul]

/-- Compactness of the relative CST perturbation box `cstPerturbBox δ A₀` in
`Matrix (Fin 2) (Fin (n + 1)) ℝ`. -/
theorem isCompact_cstPerturbBox {n : ℕ} (δ : ℝ) (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    IsCompact (cstPerturbBox δ A₀) := by
  let S : Set (Fin 2 → Fin (n + 1) → ℝ) :=
    Set.pi Set.univ fun r ↦
      Set.pi Set.univ fun j ↦
        Set.Icc (A₀ r j - δ * |A₀ r j|) (A₀ r j + δ * |A₀ r j|)
  have hS_compact : IsCompact S :=
    isCompact_univ_pi fun r ↦ isCompact_univ_pi fun j ↦ isCompact_Icc
  have hcont :
      Continuous (Matrix.of : (Fin 2 → Fin (n + 1) → ℝ) → Matrix (Fin 2) (Fin (n + 1)) ℝ) :=
    continuous_matrix fun r j ↦ (continuous_apply j).comp (continuous_apply r)
  have himg : cstPerturbBox δ A₀ = Matrix.of '' S := by
    ext A
    constructor
    · intro hA
      refine ⟨fun r j ↦ A r j, ?_, rfl⟩
      intro r _ j _
      obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hA r j)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨F, hF, rfl⟩ r j
      obtain ⟨h1, h2⟩ := hF r (Set.mem_univ r) j (Set.mem_univ j)
      rw [Matrix.of_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [himg]
  exact hS_compact.image hcont

/-! ### 5. CST Least-Squares Parameterization & Boundary vs. Interior Nodal Rank -/

/-- Equally spaced endpoint-inclusive chord grid $\tilde{\psi}_j = j / n$ for
$j \in \{0, \dots, n\}$. -/
noncomputable def cstUniformNodes (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (j : ℝ) / (n : ℝ)

@[simp, grind =]
theorem cstUniformNodes_zero (n : ℕ) : cstUniformNodes n 0 = 0 := by
  simp [cstUniformNodes]

@[simp, grind =]
theorem cstUniformNodes_last {n : ℕ} (hn : 0 < n) :
    cstUniformNodes n (Fin.last n) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [cstUniformNodes, div_self hn']

/-- For $n > 0$, `cstUniformNodes n` maps $\mathrm{Fin}(n + 1)$ into $[0, 1]$. -/
theorem cstUniformNodes_mem_Icc {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    cstUniformNodes n j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr hj_le⟩

/-- Strict monotonicity of `cstUniformNodes n` for $n > 0$. -/
theorem cstUniformNodes_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (cstUniformNodes n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos

/-- Nodal CST design matrix $M \in \mathbb{R}^{m \times (n + 1)}$ with entries
$M_{j,i} = c_{n_1}^{n_2}(\psi_j) B_{i,n}(\psi_j)$. -/
noncomputable def cstDesignMatrix (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun j i ↦ cstClassFun n₁ n₂ (ψNodes j) * cstBernsteinBasis n i (ψNodes j)

/-- Linear nodal CST evaluation map sending Bernstein coefficients $A : \mathrm{Fin}(n+1) \to
\mathbb{R}$ to $(y(\psi_0), \dots, y(\psi_{m-1})) \in \mathbb{R}^m$. -/
noncomputable def cstEvalLinearMap (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  (cstDesignMatrix n₁ n₂ n m ψNodes).mulVecLin

@[simp, grind =]
theorem cstEvalLinearMap_apply (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (A : Fin (n + 1) → ℝ) (j : Fin m) :
    cstEvalLinearMap n₁ n₂ n m ψNodes A j = cstCurve n₁ n₂ n A (ψNodes j) := by
  simp only [cstEvalLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    cstDesignMatrix, Matrix.of_apply, cstCurve_def, cstBernsteinShape_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nodal CST least-squares fitting objective
$\sum_{j=0}^{m-1} \bigl(y_{\mathrm{target}, j} - c_{n_1}^{n_2}(\psi_j) S(\psi_j; A)\bigr)^2$. -/
noncomputable def cstFitLoss (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) (A : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin m, (yTarget j - cstCurve n₁ n₂ n A (ψNodes j)) ^ 2

/-- Definitional unfolding of `cstFitLoss`. -/
lemma cstFitLoss_def (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) (A : Fin (n + 1) → ℝ) :
    cstFitLoss n₁ n₂ n m ψNodes yTarget A =
      ∑ j : Fin m, (yTarget j - cstCurve n₁ n₂ n A (ψNodes j)) ^ 2 := by rfl

/-- Nonnegativity of `cstFitLoss`. -/
theorem cstFitLoss_nonneg (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) (A : Fin (n + 1) → ℝ) :
    0 ≤ cstFitLoss n₁ n₂ n m ψNodes yTarget A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero least-squares loss holds if and only if the CST curve interpolates every target value
at the sample nodes. -/
theorem cstFitLoss_eq_zero_iff (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) (A : Fin (n + 1) → ℝ) :
    cstFitLoss n₁ n₂ n m ψNodes yTarget A = 0 ↔
      ∀ j : Fin m, cstCurve n₁ n₂ n A (ψNodes j) = yTarget j := by
  rw [cstFitLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))).symm,
    fun h j _ ↦ by rw [h j, sub_self, sq, mul_zero]⟩

private noncomputable def cstEuclideanEvalMap (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (cstEvalLinearMap n₁ n₂ n m ψNodes)

private lemma cstFitLoss_eq_norm_sq (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) (A : Fin (n + 1) → ℝ) :
    cstFitLoss n₁ n₂ n m ψNodes yTarget A =
      ‖WithLp.toLp 2 yTarget - cstEuclideanEvalMap n₁ n₂ n m ψNodes A‖ ^ 2 := by
  rw [cstFitLoss_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [cstEuclideanEvalMap]

private lemma exists_norm_sq_sub_min {m k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    ∃ Astar : Fin k → ℝ, ∀ A : Fin k → ℝ, ‖y - L Astar‖ ^ 2 ≤ ‖y - L A‖ ^ 2 := by
  have hp_mem : (LinearMap.range L).starProjection y ∈ LinearMap.range L :=
    Submodule.coe_mem ((LinearMap.range L).orthogonalProjectionOnto y)
  obtain ⟨Astar, hAstar⟩ := hp_mem
  refine ⟨Astar, fun A ↦ ?_⟩
  have hLA : L A ∈ LinearMap.range L := LinearMap.mem_range_self L A
  have hproj_sub :
      (LinearMap.range L).starProjection (y - L A) =
        (LinearMap.range L).starProjection y - L A := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hLA]
  have horth_sub : (LinearMap.range L)ᗮ.starProjection (y - L A) = y - L Astar := by
    rw [Submodule.starProjection_orthogonal_val, hproj_sub, hAstar, sub_sub_sub_cancel_right]
  have hpyth := (LinearMap.range L).norm_sq_eq_add_norm_sq_starProjection (y - L A)
  rw [horth_sub] at hpyth
  linarith [sq_nonneg ‖(LinearMap.range L).starProjection (y - L A)‖]

/-- Unconditional existence of global least-squares minimizers for `cstFitLoss` across arbitrary
chord nodes `ψNodes` and target vectors `yTarget`, proved via `Submodule.starProjection` onto the
CST design subspace in `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_isMinOn_cstFitLoss (n₁ n₂ : ℝ) (n m : ℕ) (ψNodes : Fin m → ℝ)
    (yTarget : Fin m → ℝ) :
    ∃ Astar : Fin (n + 1) → ℝ,
      IsMinOn (cstFitLoss n₁ n₂ n m ψNodes yTarget) Set.univ Astar := by
  obtain ⟨Astar, hAstar⟩ :=
    exists_norm_sq_sub_min (cstEuclideanEvalMap n₁ n₂ n m ψNodes) (WithLp.toLp 2 yTarget)
  refine ⟨Astar, fun A _ ↦ ?_⟩
  change cstFitLoss n₁ n₂ n m ψNodes yTarget Astar ≤ cstFitLoss n₁ n₂ n m ψNodes yTarget A
  rw [cstFitLoss_eq_norm_sq, cstFitLoss_eq_norm_sq]
  exact hAstar A

/-- Endpoint vanishing of the CST evaluation map on `cstUniformNodes n` when $n \ge 1$,
$n_1 > 0$, and $n_2 > 0$: both the first row ($j = 0$, $\psi = 0$) and last row ($j = n$,
$\psi = 1$) vanish identically. -/
theorem cstEvalLinearMap_uniformNodes_endpoints {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {n : ℕ} (hn : 0 < n) (A : Fin (n + 1) → ℝ) :
    cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n) A 0 = 0 ∧
      cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n) A (Fin.last n) = 0 := by
  rw [cstEvalLinearMap_apply, cstEvalLinearMap_apply, cstUniformNodes_zero,
    cstUniformNodes_last hn]
  exact ⟨cstCurve_zero_left hn₁ n₂ n A, cstCurve_one_right n₁ hn₂ n A⟩

private lemma finrank_le_sub_one_of_endpoints_zero {n : ℕ} (hn : 1 ≤ n)
    (S : Submodule ℝ (Fin (n + 1) → ℝ)) (hS : ∀ v ∈ S, v 0 = 0 ∧ v (Fin.last n) = 0) :
    Module.finrank ℝ S ≤ n - 1 := by
  let res : S →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun v k ↦ v.1 ⟨k.1 + 1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv_mem⟩ hv
    ext ⟨j, hj⟩
    have hend := hS v hv_mem
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · exact hend.1
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
      · exact hend.2
      · have hj_eq : (⟨(j - 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨j, hj⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [res, hj_eq] using congrFun hv ⟨j - 1, by omega⟩
  calc
    Module.finrank ℝ S ≤ Module.finrank ℝ (Fin (n - 1) → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hres_inj
    _ = n - 1 := Module.finrank_fin_fun ℝ

/-- Rank-deficiency bound on endpoint-inclusive uniform chord nodes: for $n \ge 1$, $n_1 > 0$,
and $n_2 > 0$, the $(n + 1) \times (n + 1)$ CST design matrix at `cstUniformNodes n` has rank at
most $n - 1$. -/
theorem cstDesignMatrix_uniformNodes_rank_le {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {n : ℕ} (hn : 1 ≤ n) :
    (cstDesignMatrix n₁ n₂ n (n + 1) (cstUniformNodes n)).rank ≤ n - 1 := by
  rw [Matrix.rank]
  refine finrank_le_sub_one_of_endpoints_zero hn _ ?_
  rintro _ ⟨A, rfl⟩
  exact cstEvalLinearMap_uniformNodes_endpoints hn₁ hn₂ (by omega) A

/-- Non-uniqueness of least-squares CST minimizers on endpoint-inclusive `cstUniformNodes n`
for $n \ge 1$, $n_1 > 0$, and $n_2 > 0$: every target vector admits at least two distinct global
minimizers of `cstFitLoss`. -/
theorem exists_ne_isMinOn_cstFitLoss_uniformNodes {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {n : ℕ} (hn : 1 ≤ n) (yTarget : Fin (n + 1) → ℝ) :
    ∃ A₁ A₂ : Fin (n + 1) → ℝ, A₁ ≠ A₂ ∧
      IsMinOn (cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget) Set.univ A₁ ∧
      IsMinOn (cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget) Set.univ A₂ := by
  have hrank :
      Module.finrank ℝ
        (LinearMap.range (cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n))) ≤ n - 1 :=
    cstDesignMatrix_uniformNodes_rank_le hn₁ hn₂ hn
  have hdim :=
    LinearMap.finrank_range_add_finrank_ker
      (cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n))
  rw [Module.finrank_fin_fun] at hdim
  have hker_pos :
      0 < Module.finrank ℝ
        (LinearMap.ker (cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n))) := by omega
  have hbot : LinearMap.ker (cstEvalLinearMap n₁ n₂ n (n + 1) (cstUniformNodes n)) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨K, hK_mem, hK_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨Astar, hAstar⟩ :=
    exists_isMinOn_cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget
  have hloss_eq : ∀ j : Fin (n + 1),
      cstCurve n₁ n₂ n (Astar + K) (cstUniformNodes n j) =
        cstCurve n₁ n₂ n Astar (cstUniformNodes n j) := by
    intro j
    rw [← cstEvalLinearMap_apply, map_add, LinearMap.mem_ker.mp hK_mem, add_zero,
      cstEvalLinearMap_apply]
  have hfun_eq : cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget (Astar + K) =
      cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget Astar := by
    simp_rw [cstFitLoss_def, hloss_eq]
  refine ⟨Astar, Astar + K, fun h ↦ hK_ne0 (by simpa using congrArg (· - Astar) h.symm),
    hAstar, ?_⟩
  intro B hB
  change cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget (Astar + K) ≤
    cstFitLoss n₁ n₂ n (n + 1) (cstUniformNodes n) yTarget B
  rw [hfun_eq]
  exact hAstar hB

/-- Bijectivity of the $(n + 1)$-node CST evaluation map on any $n + 1$ pairwise distinct
interior chord stations $\psi_j \in (0, 1)$. -/
theorem cstEvalLinearMap_bijective_of_interior (n₁ n₂ : ℝ) (n : ℕ)
    {ψNodes : Fin (n + 1) → ℝ} (hIoo : ∀ j, ψNodes j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective ψNodes) :
    Function.Bijective (cstEvalLinearMap n₁ n₂ n (n + 1) ψNodes) := by
  have hmap_inj : Function.Injective (cstEvalLinearMap n₁ n₂ n (n + 1) ψNodes) := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have heval : ∀ j : Fin (n + 1), (cstBernsteinPolyMap n A).eval (ψNodes j) = 0 := by
      intro j
      have hj := congrFun hA j
      rw [cstEvalLinearMap_apply, cstCurve_def, ← eval_cstBernsteinPolyMap] at hj
      exact (mul_eq_zero.mp hj).resolve_left (cstClassFun_ne_zero n₁ n₂ (hIoo j))
    have hdeg : (cstBernsteinPolyMap n A).natDegree < Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le
        (Polynomial.natDegree_le_of_degree_le
          (Polynomial.mem_degreeLE.mp (cstBernsteinPolyMap_mem_degreeLE n A)))
    have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (cstBernsteinPolyMap n A) hinj heval hdeg
    exact cstBernsteinPolyMap_injective n (hp0.trans (map_zero _).symm)
  exact ⟨hmap_inj, LinearMap.injective_iff_surjective.mp hmap_inj⟩

/-- Full rank $n + 1$ of the CST design matrix at any $n + 1$ pairwise distinct interior chord
stations $\psi_j \in (0, 1)$. -/
theorem cstDesignMatrix_interior_rank_eq (n₁ n₂ : ℝ) (n : ℕ)
    {ψNodes : Fin (n + 1) → ℝ} (hIoo : ∀ j, ψNodes j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective ψNodes) :
    (cstDesignMatrix n₁ n₂ n (n + 1) ψNodes).rank = n + 1 := by
  rw [Matrix.rank]
  have hbij := cstEvalLinearMap_bijective_of_interior n₁ n₂ n hIoo hinj
  have hrange : LinearMap.range (cstDesignMatrix n₁ n₂ n (n + 1) ψNodes).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hbij.2
  rw [hrange, finrank_top, Module.finrank_fin_fun]

/-- Unique zero-loss CST interpolation on distinct interior chord stations: for any $n + 1$
pairwise distinct nodes $\psi_j \in (0, 1)$ and any target vector
$y_{\mathrm{target}} \in \mathbb{R}^{n + 1}$, there exists a unique Bernstein coefficient vector
$A \in \mathbb{R}^{n + 1}$ achieving `cstFitLoss n₁ n₂ n (n + 1) ψNodes yTarget A = 0`. -/
theorem existsUnique_cstFitLoss_eq_zero_of_interior (n₁ n₂ : ℝ) (n : ℕ)
    {ψNodes : Fin (n + 1) → ℝ} (hIoo : ∀ j, ψNodes j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective ψNodes) (yTarget : Fin (n + 1) → ℝ) :
    ∃! A : Fin (n + 1) → ℝ, cstFitLoss n₁ n₂ n (n + 1) ψNodes yTarget A = 0 := by
  have hbij := cstEvalLinearMap_bijective_of_interior n₁ n₂ n hIoo hinj
  obtain ⟨A, hA⟩ := hbij.2 yTarget
  refine ⟨A, ?_, fun B hB ↦ hbij.1 ?_⟩
  · dsimp only
    rw [cstFitLoss_eq_zero_iff]
    intro j
    simpa [cstEvalLinearMap_apply] using congrFun hA j
  · ext j
    have hBj := (cstFitLoss_eq_zero_iff n₁ n₂ n (n + 1) ψNodes yTarget B).mp hB j
    rw [cstEvalLinearMap_apply, hBj, ← hA]

/-- Unconditional instantiation of unique interior CST interpolation on the canonical interior
grid `cstInteriorUniformNodes n`. -/
theorem existsUnique_cstFitLoss_eq_zero_interiorUniformNodes (n₁ n₂ : ℝ) (n : ℕ)
    (yTarget : Fin (n + 1) → ℝ) :
    ∃! A : Fin (n + 1) → ℝ,
      cstFitLoss n₁ n₂ n (n + 1) (cstInteriorUniformNodes n) yTarget A = 0 :=
  existsUnique_cstFitLoss_eq_zero_of_interior n₁ n₂ n
    (cstInteriorUniformNodes_mem_Ioo n) (cstInteriorUniformNodes_injective n) yTarget

end Papers.arxiv_1811_05765
