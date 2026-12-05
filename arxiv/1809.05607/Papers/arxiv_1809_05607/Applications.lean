module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.NumericalAnalysis.Collocation.LegendreIndefiniteIntegration
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Collocation Applications: Legendre Approximation and Transform Inversion

This module formalizes Subsections 4.1–4.3(ii) of Frank Stenger, *Indefinite Integration
Operators Identities and their Approximations* (`arXiv:1809.05607v2`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1809_05607.normLegendre`, `Papers.arxiv_1809_05607.integral_normLegendre_mul`,
  `Papers.arxiv_1809_05607.legendreTruncApprox_eval_poly`,
  `Papers.arxiv_1809_05607.legendreGaussCoeff_eval_poly_eq`,
  `Papers.arxiv_1809_05607.legendreLagrangeInterp_eq_self`: orthonormal Legendre expansion,
  Gauss–Legendre quadrature, and nodal Lagrange interpolation (§4.1).
- `Papers.arxiv_1809_05607.fourierInv_exp_neg_colloc_eq`,
  `Papers.arxiv_1809_05607.fourierInv_exp_neg_legendre_five`: collocation Fourier
  inversion for $\exp(-t)$ on $(0, 4)$ (§4.3(i)).
- `Papers.arxiv_1809_05607.integral_Ioi_sinc_pi_mul_exp_neg`,
  `Papers.arxiv_1809_05607.sincLaplace`,
  `Papers.arxiv_1809_05607.sincLaplace_colloc_diagonalizable`: Laplace transform of
  $\mathrm{sinc}(\pi t)$ and collocation inversion on $(0, 2)$ (§4.3(ii)).

## Source correspondence

- Subsection 4.1, Equations (4.1)–(4.3): `normLegendre` through `legendreLagrangeInterp_eq_self`.
- Subsection 4.3(i), Equation (4.4): `fourierInv_exp_neg_colloc_eq` and
  `fourierInv_exp_neg_legendre_five`.
- Subsection 4.3(ii), Equations (4.5)–(4.7): `integral_Ioi_sinc_pi_mul_exp_neg` through
  `sincLaplace_colloc_diagonalizable`.

## Formalization notes

All statements formalized in Subsections 4.1–4.3(ii) match the source formulation; statement
notes for Subsections 4.3(iii), 4.3(iv), and 4.3(v) are recorded in
`ApplicationsBesselControl.lean` and `ApplicationsODEWienerHopf.lean`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix PaperLib Polynomial Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1809_05607

/-! ### 1. Orthonormal Legendre Expansion and Gauss–Legendre Quadrature (§4.1, Eqs. 4.1–4.3) -/

section LegendreApproximation

/-- The $L^2(-1, 1)$-orthonormal Legendre polynomial
$\phi_j(x) = \sqrt{\frac{2j + 1}{2}}\,P_j^{(0,0)}(x)$ of degree $j$. -/
def normLegendre (j : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((2 * (j : ℝ) + 1) / 2)) * Polynomial.jacobiPoly ℝ 0 0 j

theorem normLegendre_def (j : ℕ) :
    normLegendre j =
      Polynomial.C (Real.sqrt ((2 * (j : ℝ) + 1) / 2)) * Polynomial.jacobiPoly ℝ 0 0 j :=
  rfl

@[simp, grind =]
theorem eval_normLegendre (j : ℕ) (x : ℝ) :
    (normLegendre j).eval x =
      Real.sqrt ((2 * (j : ℝ) + 1) / 2) * (Polynomial.jacobiPoly ℝ 0 0 j).eval x := by
  simp [normLegendre]

/-- `normLegendre j` is nonzero for every `j : ℕ`. -/
theorem normLegendre_ne_zero (j : ℕ) : normLegendre j ≠ 0 := by
  rw [normLegendre_def]
  have hc : Real.sqrt ((2 * (j : ℝ) + 1) / 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
    (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 j)

/-- `normLegendre j` has exact degree `j`. -/
@[simp]
theorem natDegree_normLegendre (j : ℕ) : (normLegendre j).natDegree = j := by
  rw [normLegendre_def]
  have hc : Real.sqrt ((2 * (j : ℝ) + 1) / 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) j]

/-- **Orthonormality of `normLegendre` on `(-1, 1)`**:
$\int_{-1}^1 \phi_j(x)\,\phi_k(x)\,dx = \delta_{j,k}$. -/
theorem integral_normLegendre_mul (j k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (normLegendre j).eval x * (normLegendre k).eval x) =
      if j = k then 1 else 0 := by
  let cj : ℝ := Real.sqrt ((2 * (j : ℝ) + 1) / 2)
  let ck : ℝ := Real.sqrt ((2 * (k : ℝ) + 1) / 2)
  have hfun : (fun x : ℝ ↦ (normLegendre j).eval x * (normLegendre k).eval x) =
      fun x : ℝ ↦ (cj * ck) *
        ((1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ 0 0 j).eval x * (Polynomial.jacobiPoly ℝ 0 0 k).eval x) := by
    ext x
    simp only [eval_normLegendre, Real.rpow_zero, one_mul]
    dsimp [cj, ck]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  split_ifs with hjk
  · subst hjk
    have hnorm : (∫ x in (-1 : ℝ)..1,
        (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ 0 0 j).eval x * (Polynomial.jacobiPoly ℝ 0 0 j).eval x) =
        Polynomial.jacobiNormSq 0 0 j := by
      rw [Polynomial.jacobiNormSq_def]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Polynomial.jacobiWeight_def, sq]
    rw [hnorm, Polynomial.jacobiNormSq_zero_zero]
    have hsq : cj * cj = (2 * (j : ℝ) + 1) / 2 := by
      dsimp [cj]
      exact Real.mul_self_sqrt (by positivity)
    rw [hsq]
    have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
  · rw [Polynomial.integral_jacobiPoly_mul_eq_zero (by norm_num) (by norm_num) hjk, mul_zero]

/-- The $k$-th orthonormal Legendre expansion coefficient
$c_k(f) = \int_{-1}^1 f(x)\,\phi_k(x)\,dx$. -/
def legendreCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * (normLegendre k).eval x

theorem legendreCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    legendreCoeff f k = ∫ x in (-1 : ℝ)..1, f x * (normLegendre k).eval x :=
  rfl

/-- Truncated degree-$n$ orthonormal Legendre series $\sum_{k=0}^n c_k(f)\,\phi_k(x)$. -/
def legendreTruncApprox (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), legendreCoeff f k * (normLegendre k).eval x

theorem legendreTruncApprox_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    legendreTruncApprox n f x =
      ∑ k ∈ Finset.range (n + 1), legendreCoeff f k * (normLegendre k).eval x :=
  rfl

/-- Any real polynomial $P$ of degree at most $n$ is reproduced identically by its truncated
orthonormal Legendre expansion of order $n$. -/
theorem legendreTruncApprox_eval_poly {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) (x : ℝ) :
    legendreTruncApprox n (fun t ↦ P.eval t) x = P.eval x := by
  have hdeg : P.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hexp := congrArg (Polynomial.eval x)
    (Polynomial.poly_eq_sum_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) (n + 1) hdeg)
  rw [Polynomial.eval_finsetSum] at hexp
  rw [legendreTruncApprox_def, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ legendreCoeff (fun t ↦ P.eval t) k * (normLegendre k).eval x) (n + 1)]
  rw [hexp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, legendreCoeff_def, eval_normLegendre,
    Polynomial.jacobiNormSq_zero_zero]
  have hw : (∫ t in (-1 : ℝ)..1,
      Polynomial.jacobiWeight 0 0 t * P.eval t * (Polynomial.jacobiPoly ℝ 0 0 k).eval t) =
      ∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.jacobiPoly ℝ 0 0 k).eval t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Polynomial.jacobiWeight_def]
  have hpull : (∫ t in (-1 : ℝ)..1,
      P.eval t * (Real.sqrt ((2 * (k : ℝ) + 1) / 2) *
        (Polynomial.jacobiPoly ℝ 0 0 k).eval t)) =
      Real.sqrt ((2 * (k : ℝ) + 1) / 2) *
        ∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.jacobiPoly ℝ 0 0 k).eval t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hw, hpull]
  have hsq : Real.sqrt ((2 * (k : ℝ) + 1) / 2) * Real.sqrt ((2 * (k : ℝ) + 1) / 2) =
      (2 / (2 * (k : ℝ) + 1))⁻¹ := by
    rw [Real.mul_self_sqrt (by positivity), inv_div]
  linear_combination (∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.jacobiPoly ℝ 0 0 k).eval t) *
    (Polynomial.jacobiPoly ℝ 0 0 k).eval x * hsq

/-- The $m$-point Gauss–Legendre quadrature approximation to $c_k(f)$ evaluated at the zeros
$x_\ell$ of $P_m^{(0,0)}$ with Gauss–Legendre weights $w_\ell$. -/
def legendreGaussCoeff (m : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ ℓ : Fin m, Polynomial.gaussJacobiWeight 0 0 m ℓ * f (Polynomial.jacobiZero 0 0 m ℓ) *
    (normLegendre k).eval (Polynomial.jacobiZero 0 0 m ℓ)

theorem legendreGaussCoeff_def (m : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    legendreGaussCoeff m f k =
      ∑ ℓ : Fin m, Polynomial.gaussJacobiWeight 0 0 m ℓ * f (Polynomial.jacobiZero 0 0 m ℓ) *
        (normLegendre k).eval (Polynomial.jacobiZero 0 0 m ℓ) :=
  rfl

/-- **Gauss–Legendre quadrature exactness**: when $1 \le m$ and $\deg P + k \le 2m - 1$, the
$m$-point Gauss–Legendre sum `legendreGaussCoeff` computes `legendreCoeff` with zero error. -/
theorem legendreGaussCoeff_eval_poly_eq {m k : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hdeg : P.natDegree + k ≤ 2 * m - 1) :
    legendreGaussCoeff m (fun x ↦ P.eval x) k = legendreCoeff (fun x ↦ P.eval x) k := by
  have hlt : (P * normLegendre k).natDegree < 2 * m := by
    refine Polynomial.natDegree_mul_le.trans_lt ?_
    rw [natDegree_normLegendre]
    omega
  have hquad := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num) (n := m) hlt
  have hLHS : (∫ x in (-1 : ℝ)..1,
      Polynomial.jacobiWeight 0 0 x * (P * normLegendre k).eval x) =
      legendreCoeff (fun x ↦ P.eval x) k := by
    rw [legendreCoeff_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Polynomial.jacobiWeight_def, Polynomial.eval_mul]
  have hRHS : (∑ ℓ : Fin m,
      Polynomial.gaussJacobiWeight 0 0 m ℓ *
        (P * normLegendre k).eval (Polynomial.jacobiZero 0 0 m ℓ)) =
      legendreGaussCoeff m (fun x ↦ P.eval x) k := by
    rw [legendreGaussCoeff_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Polynomial.eval_mul, mul_assoc]
  exact hRHS.symm.trans (hquad.symm.trans hLHS)

/-- The $m$-point Gauss–Legendre Lagrange interpolating polynomial $P_{m-1}(f)$ at the Legendre
zeros `jacobiZero 0 0 m`. -/
def legendreLagrangeInterp (m : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (Polynomial.jacobiZero 0 0 m)
    (fun ℓ ↦ f (Polynomial.jacobiZero 0 0 m ℓ))

theorem legendreLagrangeInterp_def (m : ℕ) (f : ℝ → ℝ) :
    legendreLagrangeInterp m f =
      Lagrange.interpolate Finset.univ (Polynomial.jacobiZero 0 0 m)
        (fun ℓ ↦ f (Polynomial.jacobiZero 0 0 m ℓ)) :=
  rfl

/-- Nodal basis expansion of `legendreLagrangeInterp m f`. -/
theorem eval_legendreLagrangeInterp (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (legendreLagrangeInterp m f).eval x =
      ∑ ℓ : Fin m, f (Polynomial.jacobiZero 0 0 m ℓ) *
        (Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 0 m) ℓ).eval x := by
  simp [legendreLagrangeInterp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]

/-- Nodal interpolation property $(P_{m-1} f)(x_\ell) = f(x_\ell)$ at every Gauss–Legendre zero. -/
@[simp]
theorem eval_legendreLagrangeInterp_node (m : ℕ) (f : ℝ → ℝ) (ℓ : Fin m) :
    (legendreLagrangeInterp m f).eval (Polynomial.jacobiZero 0 0 m ℓ) =
      f (Polynomial.jacobiZero 0 0 m ℓ) := by
  have hinj : Set.InjOn (Polynomial.jacobiZero 0 0 m) (Finset.univ : Finset (Fin m)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m).injective.injOn
  exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ ℓ)

/-- Exact polynomial reproduction: if $\deg P < m$, then the $m$-point Gauss–Legendre Lagrange
interpolant of $P$ equals $P$. -/
theorem legendreLagrangeInterp_eq_self {m : ℕ} {P : ℝ[X]} (hP : P.degree < (m : WithBot ℕ)) :
    legendreLagrangeInterp m (fun x ↦ P.eval x) = P := by
  have hinj : Set.InjOn (Polynomial.jacobiZero 0 0 m) (Finset.univ : Finset (Fin m)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m).injective.injOn
  have hcard : P.degree < ((Finset.univ : Finset (Fin m)).card : WithBot ℕ) := by simpa using hP
  exact (Lagrange.eq_interpolate_of_eval_eq _ hinj hcard fun _ _ ↦ rfl).symm

end LegendreApproximation

/-! ### 2. Fourier Transform Inversion of $\exp(-t)$ on $(0, 4)$ (§4.3(i), Eq. 4.4) -/

section FourierTransformInversion

private lemma integral_Ioi_cexp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-α * t) = α⁻¹ := by
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -α⁻¹ * Complex.exp (-α * u)) (Complex.exp (-α * t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -α * (u : ℂ)) (-α) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-α)
      convert h1.cexp.const_mul (-α⁻¹) using 1; field_simp [hα_ne]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-α * t)) (Ioi 0) volume :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-α * t)).aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re])
  have htend : Tendsto (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-α * t)) atTop (𝓝 0) := by
    rw [← mul_zero (-α⁻¹)]; refine Tendsto.const_mul (-α⁻¹) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-α * t)‖) = fun t : ℝ ↦ Real.exp (-α.re * t) := by
      ext t; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]; simp

/-- **Exact forward half-line Fourier transform of $\exp(-t)$**: for every $z \in \mathbb{C}$ with
$-1 < \mathrm{Im}\,z$, $\int_0^\infty e^{-t} e^{i z t}\,dt = (1 - i z)^{-1}$. -/
theorem integral_Ioi_exp_neg_smul_cexp {z : ℂ} (hz : -1 < z.im) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Complex.exp (Complex.I * z * t) =
      (1 - Complex.I * z)⁻¹ := by
  have heq : ∀ t : ℝ, Real.exp (-t) • Complex.exp (Complex.I * z * t) =
      Complex.exp (-(1 - Complex.I * z) * t) := fun t ↦ by
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp [Complex.ofReal_neg]; ring
  simp_rw [heq]
  exact integral_Ioi_cexp_neg_mul (by simp; linarith)

/-- Real-axis specialization of `integral_Ioi_exp_neg_smul_cexp`: for all $y \in \mathbb{R}$,
$\int_0^\infty e^{-t} e^{i y t}\,dt = (1 - i y)^{-1}$. -/
theorem integral_Ioi_exp_neg_smul_cexp_ofReal (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Complex.exp (Complex.I * (y : ℂ) * t) =
      (1 - Complex.I * (y : ℂ))⁻¹ :=
  integral_Ioi_exp_neg_smul_cexp (by simp)

/-- **Nonsingularity of $I + C$ under closed right half-plane spectrum**: for any real matrix $C$
whose complex eigenvalues all have nonnegative real part, both $1 + C_{\mathbb{C}}$ and $1 + C$
are invertible. -/
theorem isUnit_one_add_of_re_nonneg_spectrum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ z ∈ spectrum ℂ (C.map Complex.ofReal), 0 ≤ z.re) :
    IsUnit (1 + C.map Complex.ofReal) ∧ IsUnit (1 + C) := by
  let CC := C.map Complex.ofReal
  have hnot : (-1 : ℂ) ∉ spectrum ℂ CC := fun hmem ↦ by
    have hre := hC (-1) hmem
    norm_num at hre
  have hu_sub : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-1) - CC) :=
    spectrum.notMem_iff.mp hnot
  have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-1) - CC = -(1 + CC) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [heq] at hu_sub
  obtain ⟨u, hu⟩ := hu_sub
  have hu_plus : IsUnit (1 + CC) := ⟨-u, by simpa using congrArg (- ·) hu⟩
  have hdetC : (1 + CC).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu_plus).ne_zero
  have hdetR : (1 + C).det ≠ 0 := by
    intro h0
    apply hdetC
    have hmap : ((1 + C).map (algebraMap ℝ ℂ)).det = Complex.ofReal (1 + C).det := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ) (1 + C)).symm
    have h1 : (1 + C).map (algebraMap ℝ ℂ) = 1 + CC := by
      ext i j; simp [CC, Matrix.one_apply]
      split_ifs <;> simp
    rw [← h1, hmap, h0, Complex.ofReal_zero]
  exact ⟨hu_plus, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR)⟩

/-- Nonsingularity of $I + C$ whenever `Collocation.HasPositiveRealSpectrum C` holds. -/
theorem isUnit_one_add_of_hasPositiveRealSpectrum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) :
    IsUnit (1 + C.map Complex.ofReal) ∧ IsUnit (1 + C) :=
  isUnit_one_add_of_re_nonneg_spectrum fun z hz ↦ (hC z hz).le

/-- **All-order unconditional nonsingularity for scaled Gauss–Legendre integration matrices**:
for every $n \in \mathbb{N}$ and every nonnegative scaling factor $c \ge 0$, $I + c A_n^+$ is
invertible over both $\mathbb{C}$ and $\mathbb{R}$. -/
theorem isUnit_one_add_smul_legendre_indefIntMatrixPos (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    let A := Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)
    IsUnit (1 + (c • A).map Complex.ofReal) ∧ IsUnit (1 + c • A) := by
  intro A
  refine isUnit_one_add_of_re_nonneg_spectrum fun z hz ↦ ?_
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hzero : ((0 : ℝ) • A).map Complex.ofReal = 0 := by ext i j; simp
    rw [hzero] at hz
    rcases isEmpty_or_nonempty (Fin n) with hE | hNE
    · exfalso
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
      rcases hz with ⟨v, hv, _⟩
      exact hv (Subsingleton.elim v 0)
    · rw [spectrum.zero_eq, Set.mem_singleton_iff] at hz
      simp [hz]
  · rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
    obtain ⟨v, hv, hzv⟩ := hz
    have hsmul : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
      ext i j; simp
    rw [hsmul, Matrix.smul_mulVec] at hzv
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have heig : A.map Complex.ofReal *ᵥ v = ((c : ℂ)⁻¹ * z) • v := by
      have h1 := congrArg ((c : ℂ)⁻¹ • ·) hzv
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul] at h1
    have hmem : (c : ℂ)⁻¹ * z ∈ spectrum ℂ (A.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩
    have hre := (Collocation.re_nonneg_mem_spectrum_legendre_indefIntMatrixPos n).1 _ hmem
    have hcre : ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [hcre] at hre
    exact nonneg_of_mul_nonneg_right hre (inv_pos.mpr hc_pos)

/-- **Holomorphic matrix identity for $(1 - i z)^{-1}$ at $z = i C^{-1}$**: for any nonsingular
real matrix $C$ whose complex eigenvalues have nonnegative real part,
`Matrix.analyticCalc (fun z ↦ (1 - I * z)⁻¹) (I • C_ℂ⁻¹) = C_ℂ * (1 + C_ℂ)⁻¹`. -/
theorem analyticCalc_one_sub_I_mul_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (C.map Complex.ofReal))
    (hspec : ∀ z ∈ spectrum ℂ (C.map Complex.ofReal), 0 ≤ z.re) :
    let CC := C.map Complex.ofReal
    Matrix.analyticCalc (fun z ↦ (1 - Complex.I * z)⁻¹) (Complex.I • CC⁻¹) =
      CC * (1 + CC)⁻¹ := by
  intro CC
  have hdetC : IsUnit CC.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1C : IsUnit (1 + CC) := (isUnit_one_add_of_re_nonneg_spectrum hspec).1
  have hdet1C : IsUnit (1 + CC).det := (Matrix.isUnit_iff_isUnit_det _).mp h1C
  let M : Matrix (Fin n) (Fin n) ℂ := Complex.I • CC⁻¹
  let U : Set ℂ := {(-Complex.I)}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hMU : spectrum ℂ M ⊆ U := by
    intro μ hμ hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv, hMv⟩ := hμ
    have hCM : CC *ᵥ (M *ᵥ v) = Complex.I • v := by
      rw [Matrix.mulVec_mulVec]
      have hmul : CC * M = Complex.I • 1 := by
        dsimp [M]; rw [mul_smul_comm, Matrix.mul_nonsing_inv _ hdetC]
      rw [hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_smul] at hCM
    have hv_eig : CC *ᵥ v = (-1 : ℂ) • v := by
      have h1 := congrArg (Complex.I • ·) hCM
      simp only [smul_smul] at h1
      have hI1 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rwa [hI1, hI2, one_smul] at h1
    have hneg1 : (-1 : ℂ) ∈ spectrum ℂ CC :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hv_eig⟩
    have hre := hspec (-1) hneg1
    norm_num at hre
  have hne : ∀ z ∈ U, 1 - Complex.I * z ≠ 0 := by
    intro z hz h0
    apply hz
    rw [Set.mem_singleton_iff]
    have hIz : Complex.I * z = 1 := sub_eq_zero.mp h0 |>.symm
    calc z = -Complex.I * (Complex.I * z) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
        one_mul]
      _ = -Complex.I := by rw [hIz, mul_one]
  let F : ℂ → ℂ := fun z ↦ (1 - Complex.I * z)⁻¹
  let G : ℂ → ℂ := fun z ↦ 1 - Complex.I * z
  have hG_diff : DifferentiableOn ℂ G U :=
    (differentiableOn_const 1).sub (differentiableOn_id.const_mul Complex.I)
  have hF_diff : DifferentiableOn ℂ F U := hG_diff.fun_inv hne
  have hG_eval : Matrix.holoCalc U G M = 1 + CC⁻¹ := by
    change Matrix.holoCalc U (fun z ↦ (1 : ℂ) - Complex.I * id z) M = 1 + CC⁻¹
    rw [Matrix.holoCalc_sub hU hMU (differentiableOn_const 1)
        (differentiableOn_id.const_mul Complex.I),
      Matrix.holoCalc_one hU hMU, Matrix.holoCalc_smul, Matrix.holoCalc_id hU hMU]
    dsimp [M]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  have hFG_mul : Matrix.holoCalc U F M * (1 + CC⁻¹) = 1 := by
    rw [← hG_eval, ← Matrix.holoCalc_mul hU hMU hF_diff hG_diff,
      Matrix.holoCalc_congr hU hMU (ψ := fun _ ↦ 1) (fun z hz ↦ inv_mul_cancel₀ (hne z hz)),
      Matrix.holoCalc_one hU hMU]
  have hR_inv : (1 + CC⁻¹) * (CC * (1 + CC)⁻¹) = 1 := by
    have hmid : (1 + CC⁻¹) * CC = 1 + CC := by
      rw [add_mul, one_mul, Matrix.nonsing_inv_mul _ hdetC, add_comm]
    rw [← mul_assoc, hmid, Matrix.mul_nonsing_inv _ hdet1C]
  rw [Matrix.analyticCalc_eq_holoCalc hU hMU hF_diff]
  calc Matrix.holoCalc U F M
      = Matrix.holoCalc U F M * ((1 + CC⁻¹) * (CC * (1 + CC)⁻¹)) := by rw [hR_inv, mul_one]
    _ = (Matrix.holoCalc U F M * (1 + CC⁻¹)) * (CC * (1 + CC)⁻¹) := by rw [mul_assoc]
    _ = CC * (1 + CC)⁻¹ := by rw [hFG_mul, one_mul]

/-- **Operational collocation inversion formula for $\exp(-t)$**: multiplying
$\widehat{f^+}(i C^{-1})\,\mathbf{1}$ on the left by $C^{-1}$ yields $(I + C)^{-1}\,\mathbf{1}$. -/
theorem fourierInv_exp_neg_colloc_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (C.map Complex.ofReal))
    (hspec : ∀ z ∈ spectrum ℂ (C.map Complex.ofReal), 0 ≤ z.re) :
    let CC := C.map Complex.ofReal
    (CC⁻¹ * Matrix.analyticCalc (fun z ↦ (1 - Complex.I * z)⁻¹) (Complex.I • CC⁻¹)) *ᵥ
        (fun _ ↦ (1 : ℂ)) =
      (1 + CC)⁻¹ *ᵥ (fun _ ↦ (1 : ℂ)) := by
  intro CC
  have hdetC : IsUnit CC.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [analyticCalc_one_sub_I_mul_inv hunit hspec, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hdetC, one_mul]

/-- **Unconditional rank-five instantiation on $(0, 4)$**: for the $5$-point Gauss–Legendre nodes
mapped to $\xi_j = 2(1 + x_j) \in (0, 4)$ and $C = 2 A_5^+$, $C$ equals the forward integration
matrix on $(0, 4)$, both $C$ and $I + C$ are nonsingular, and the operational Fourier inversion
formula simplifies unconditionally to $(I + C)^{-1}\,\mathbf{1}$. -/
theorem fourierInv_exp_neg_legendre_five :
    let A5 := Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 5) (fun _ ↦ 1)
    let C := (2 : ℝ) • A5
    let CC := C.map Complex.ofReal
    C = Collocation.indefIntMatrixPos 0 (fun j ↦ 2 * (1 + Polynomial.jacobiZero 0 0 5 j))
          (fun _ ↦ 1) ∧
      IsUnit CC ∧ IsUnit (1 + CC) ∧ IsUnit (1 + C) ∧
      (CC⁻¹ * Matrix.analyticCalc (fun z ↦ (1 - Complex.I * z)⁻¹) (Complex.I • CC⁻¹)) *ᵥ
          (fun _ ↦ (1 : ℂ)) =
        (1 + CC)⁻¹ *ᵥ (fun _ ↦ (1 : ℂ)) := by
  intro A5 C CC
  have haff : Collocation.indefIntMatrixPos 0
      (fun j ↦ 2 * (1 + Polynomial.jacobiZero 0 0 5 j)) (fun _ ↦ 1) = C := by
    have h := Collocation.indefIntMatrixPos_affine_const_one (a := 0) (b := 4) (by norm_num)
      (Polynomial.jacobiZero 0 0 5)
    have hnodes : (fun j : Fin 5 ↦ (0 + 4 : ℝ) / 2 + ((4 - 0 : ℝ) / 2) *
        Polynomial.jacobiZero 0 0 5 j) =
        fun j : Fin 5 ↦ 2 * (1 + Polynomial.jacobiZero 0 0 5 j) := by
      ext j; ring
    have hscale : ((4 - 0 : ℝ) / 2) = 2 := by norm_num
    rwa [hnodes, hscale] at h
  have hA5_unit : IsUnit (A5.map Complex.ofReal) :=
    (Collocation.isUnit_legendre_indefIntMatrixPos 5).1
  have hCC_eq : CC = (2 : ℂ) • A5.map Complex.ofReal := by ext i j; simp [CC, C]
  have hCC_unit : IsUnit CC := by
    rw [hCC_eq]
    have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr two_ne_zero
    exact IsUnit.smul h2.unit hA5_unit
  have h1C := isUnit_one_add_smul_legendre_indefIntMatrixPos 5 (c := 2) (by norm_num)
  have hspec : ∀ z ∈ spectrum ℂ CC, 0 ≤ z.re := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
    obtain ⟨v, hv, hzv⟩ := hz
    rw [hCC_eq, Matrix.smul_mulVec] at hzv
    have heig : A5.map Complex.ofReal *ᵥ v = ((2 : ℂ)⁻¹ * z) • v := by
      have h1 := congrArg ((2 : ℂ)⁻¹ • ·) hzv
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_smul] at h1
    have hmem : (2 : ℂ)⁻¹ * z ∈ spectrum ℂ (A5.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩
    have hre := (Collocation.re_nonneg_mem_spectrum_legendre_indefIntMatrixPos 5).1 _ hmem
    have h2re : ((2 : ℂ)⁻¹ * z).re = 2⁻¹ * z.re := by
      rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [h2re] at hre
    linarith
  exact ⟨haff.symm, hCC_unit, h1C.1, h1C.2, fourierInv_exp_neg_colloc_eq hCC_unit hspec⟩

end FourierTransformInversion

/-!
### 3. Laplace Transform Inversion of $\mathrm{sinc}(\pi t)$ on $(0, 2)$ (§4.3(ii), Eqs. 4.5–4.7)
-/

section LaplaceTransformInversion

private lemma integral_Ioi_sin_pi_mul_exp_neg {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), Real.sin (Real.pi * t) * Real.exp (-u * t) =
      Real.pi / (u ^ 2 + Real.pi ^ 2) := by
  let den : ℝ := u ^ 2 + Real.pi ^ 2
  have hden_pos : 0 < den := by dsimp [den]; positivity
  let H : ℝ → ℝ := fun t ↦
    Real.exp (-u * t) * (-u * Real.sin (Real.pi * t) - Real.pi * Real.cos (Real.pi * t)) / den
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt H (Real.sin (Real.pi * t) * Real.exp (-u * t)) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-u * x)) (-u * Real.exp (-u * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-u)).exp
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
        (Real.pi * Real.cos (Real.pi * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul Real.pi).sin
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
        (-Real.pi * Real.sin (Real.pi * t)) t := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).const_mul Real.pi).cos
    have htrig := (hsin.const_mul (-u)).sub (hcos.const_mul Real.pi)
    refine ((hexp.mul htrig).div_const den).congr_deriv ?_
    dsimp [den]
    field_simp [hden_pos.ne']
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ Real.sin (Real.pi * t) * Real.exp (-u * t)) (Ioi 0) :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0)
      (by fun_prop : Continuous fun t : ℝ ↦
        Real.sin (Real.pi * t) * Real.exp (-u * t)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _))
  have htend : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t ↦ ((u + Real.pi) / den) * Real.exp (-u * t))
      (fun t ↦ ?_) ?_
    · change |H t| ≤ (u + Real.pi) / den * Real.exp (-u * t)
      dsimp [H]
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden_pos]
      have htrig_le : |-u * Real.sin (Real.pi * t) - Real.pi * Real.cos (Real.pi * t)| ≤
          u + Real.pi := by
        calc |-u * Real.sin (Real.pi * t) - Real.pi * Real.cos (Real.pi * t)|
            ≤ |-u * Real.sin (Real.pi * t)| + |Real.pi * Real.cos (Real.pi * t)| := abs_sub _ _
          _ = u * |Real.sin (Real.pi * t)| + Real.pi * |Real.cos (Real.pi * t)| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos hu, abs_of_pos Real.pi_pos]
          _ ≤ u * 1 + Real.pi * 1 := by
              gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
          _ = u + Real.pi := by ring
      calc Real.exp (-u * t) *
            |-u * Real.sin (Real.pi * t) - Real.pi * Real.cos (Real.pi * t)| / den
          ≤ Real.exp (-u * t) * (u + Real.pi) / den := by gcongr
        _ = (u + Real.pi) / den * Real.exp (-u * t) := by ring
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu))).const_mul ((u + Real.pi) / den)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]
  dsimp [H, den]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul,
    zero_sub, neg_div, neg_neg, mul_one]

private lemma integrableOn_sinc_pi_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.sinc (Real.pi * t) * Real.exp (-r * t)) (Ioi 0) volume :=
  Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0)
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.sinc (Real.pi * t) * Real.exp (-r * t)).aestronglyMeasurable
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sinc_le_one _))

/-- **Exact Laplace transform of $\mathrm{sinc}(\pi t)$**: for every $s > 0$,
$$\int_0^\infty \mathrm{sinc}(\pi t)\,e^{-s t}\,dt =
  \frac{1}{2} - \frac{1}{\pi}\arctan(s / \pi).$$ -/
theorem integral_Ioi_sinc_pi_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-s * t) =
      1 / 2 - (1 / Real.pi) * Real.arctan (s / Real.pi) := by
  let g : ℝ → ℝ → ℝ := fun t u ↦ Real.pi⁻¹ * Real.sin (Real.pi * t) * Real.exp (-u * t)
  have hident : ∀ R : ℝ, s < R →
      (∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-s * t)) -
        (∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)) =
      Real.pi⁻¹ * (Real.arctan (R / Real.pi) - Real.arctan (s / Real.pi)) := by
    intro R hR
    have hR_pos : 0 < R := hs.trans hR
    let μ₁ := volume.restrict (Ioi (0 : ℝ))
    let μ₂ := volume.restrict (Ioc s R)
    have hg_int : Integrable (Function.uncurry g) (μ₁.prod μ₂) := by
      have hb1 : Integrable (fun t : ℝ ↦ Real.pi⁻¹ * Real.exp (-s * t)) μ₁ :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul Real.pi⁻¹
      have hb2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ₂ := by
        change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc s R) volume
        exact integrableOn_const (hs := by simp)
      have hprod : Integrable (fun p : ℝ × ℝ ↦ (Real.pi⁻¹ * Real.exp (-s * p.1)) * 1)
          (μ₁.prod μ₂) := hb1.mul_prod hb2
      rw [Measure.prod_restrict] at hprod ⊢
      refine Integrable.mono' hprod
        (by fun_prop : Continuous (Function.uncurry g)).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) ?_
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      change |g t u| ≤ Real.pi⁻¹ * Real.exp (-s * t) * 1
      dsimp [g]
      rw [Set.mem_Ioi] at ht
      rw [Set.mem_Ioc] at hu
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-u * t) ≤ Real.exp (-s * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.1])
      calc Real.pi⁻¹ * |Real.sin (Real.pi * t)| * Real.exp (-u * t)
          ≤ Real.pi⁻¹ * 1 * Real.exp (-s * t) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = Real.pi⁻¹ * Real.exp (-s * t) * 1 := by ring
    have hswap := MeasureTheory.integral_integral_swap hg_int
    have hLHS_inner : ∀ t ∈ Ioi (0 : ℝ),
        (∫ u, g t u ∂μ₂) =
          Real.sinc (Real.pi * t) * Real.exp (-s * t) -
            Real.sinc (Real.pi * t) * Real.exp (-R * t) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      change ∫ u in Ioc s R, g t u = _
      rw [← intervalIntegral.integral_of_le hR.le]
      have hpit_ne : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht.ne'
      let Fu : ℝ → ℝ := fun u ↦ -(Real.sinc (Real.pi * t)) * Real.exp (-u * t)
      have hd : ∀ u ∈ Set.uIcc s R, HasDerivAt Fu (g t u) u := by
        intro u _
        have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t)) (-t * Real.exp (-u * t)) u := by
          simpa [mul_comm, neg_mul] using ((hasDerivAt_id u).neg.mul_const t).exp
        refine (hexp.const_mul (-(Real.sinc (Real.pi * t)))).congr_deriv ?_
        dsimp [g]
        rw [Real.sinc_of_ne_zero hpit_ne]
        field_simp [Real.pi_ne_zero, ht.ne']
      have hint_u : IntervalIntegrable (g t) volume s R :=
        (by fun_prop : Continuous (g t)).intervalIntegrable s R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_u]
      dsimp [Fu]; ring
    have hLHS : (∫ t, (∫ u, g t u ∂μ₂) ∂μ₁) =
        (∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-s * t)) -
          (∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)) := by
      change (∫ t in Ioi (0 : ℝ), ∫ u, g t u ∂μ₂) = _
      rw [setIntegral_congr_fun measurableSet_Ioi hLHS_inner,
        integral_sub (integrableOn_sinc_pi_mul_exp_neg hs)
          (integrableOn_sinc_pi_mul_exp_neg hR_pos)]
    have hRHS_inner : ∀ u ∈ Ioc s R,
        (∫ t, g t u ∂μ₁) = (u ^ 2 + Real.pi ^ 2)⁻¹ := by
      intro u hu
      have hu_pos : 0 < u := hs.trans hu.1
      change ∫ t in Ioi (0 : ℝ), Real.pi⁻¹ * Real.sin (Real.pi * t) * Real.exp (-u * t) = _
      have hpull : (fun t : ℝ ↦ Real.pi⁻¹ * Real.sin (Real.pi * t) * Real.exp (-u * t)) =
          fun t : ℝ ↦ Real.pi⁻¹ * (Real.sin (Real.pi * t) * Real.exp (-u * t)) := by
        ext t; ring
      rw [hpull, integral_const_mul, integral_Ioi_sin_pi_mul_exp_neg hu_pos]
      field_simp [Real.pi_ne_zero]
    have hRHS : (∫ u, (∫ t, g t u ∂μ₁) ∂μ₂) =
        Real.pi⁻¹ * (Real.arctan (R / Real.pi) - Real.arctan (s / Real.pi)) := by
      change (∫ u in Ioc s R, ∫ t, g t u ∂μ₁) = _
      rw [setIntegral_congr_fun measurableSet_Ioc hRHS_inner,
        ← intervalIntegral.integral_of_le hR.le]
      let Ku : ℝ → ℝ := fun u ↦ Real.pi⁻¹ * Real.arctan (u / Real.pi)
      have hdK : ∀ u ∈ Set.uIcc s R, HasDerivAt Ku ((u ^ 2 + Real.pi ^ 2)⁻¹) u := by
        intro u _
        have h1 := (Real.hasDerivAt_arctan (u / Real.pi)).comp u
          ((hasDerivAt_id u).div_const Real.pi)
        refine (h1.const_mul Real.pi⁻¹).congr_deriv ?_
        have hden : u ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hden]
        ring
      have hintK : IntervalIntegrable (fun u : ℝ ↦ (u ^ 2 + Real.pi ^ 2)⁻¹) volume s R :=
        (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).intervalIntegrable s R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdK hintK]
      dsimp [Ku]; ring
    exact hLHS.symm.trans (hswap.trans hRHS)
  have htail : Tendsto (fun R : ℝ ↦
      ∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop (max s (ε⁻¹ + 1))] with R hR
    have hR_pos : 0 < R := hs.trans (lt_of_le_of_lt (le_max_left _ _) hR)
    have hR_gt : ε⁻¹ < R := lt_of_lt_of_le (by linarith) ((le_max_right s (ε⁻¹ + 1)).trans hR.le)
    rw [Real.dist_eq, sub_zero]
    have hle : |∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)| ≤ R⁻¹ := by
      calc |∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)|
          ≤ ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-R * t) := by
            have hint1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * Real.exp (-R * t)) (Ioi 0) := by
              simpa [one_mul, neg_mul] using
                integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR_pos) 0
            have hle_norm : ‖∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)‖ ≤
                ∫ t in Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-R * t) :=
              norm_integral_le_of_norm_le hint1 (.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one _) (Real.exp_pos _).le)
            simpa only [Real.norm_eq_abs] using hle_norm
        _ = R⁻¹ := by
            have hpt : (fun t : ℝ ↦ (1 : ℝ) * Real.exp (-R * t)) =
                fun t : ℝ ↦ Real.exp ((-R) * t) := funext fun t ↦ by rw [one_mul, neg_mul]
            rw [hpt, integral_exp_mul_Ioi (neg_lt_zero.mpr hR_pos)]
            simp
    exact hle.trans_lt ((inv_lt_comm₀ hε hR_pos).mp hR_gt)
  let I_s : ℝ := ∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-s * t)
  have htendL : Tendsto (fun R : ℝ ↦
      I_s - ∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t)) atTop (𝓝 I_s) := by
    simpa using tendsto_const_nhds.sub htail
  have htendR : Tendsto (fun R : ℝ ↦
      Real.pi⁻¹ * (Real.arctan (R / Real.pi) - Real.arctan (s / Real.pi))) atTop
      (𝓝 (1 / 2 - (1 / Real.pi) * Real.arctan (s / Real.pi))) := by
    have hdiv : Tendsto (fun R : ℝ ↦ R / Real.pi) atTop atTop :=
      tendsto_id.atTop_div_const Real.pi_pos
    have harctan : Tendsto (fun R : ℝ ↦ Real.arctan (R / Real.pi)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhdsWithin_iff.mp (Real.tendsto_arctan_atTop.comp hdiv)).1
    have hlim := (harctan.sub (tendsto_const_nhds (x := Real.arctan (s / Real.pi)))).const_mul
      Real.pi⁻¹
    convert hlim using 2
    field_simp [Real.pi_ne_zero]
  have hev : (fun R : ℝ ↦ I_s - ∫ t in Ioi (0 : ℝ), Real.sinc (Real.pi * t) * Real.exp (-R * t))
      =ᶠ[atTop] fun R : ℝ ↦
        Real.pi⁻¹ * (Real.arctan (R / Real.pi) - Real.arctan (s / Real.pi)) := by
    filter_upwards [eventually_gt_atTop s] with R hR using hident R hR
  exact tendsto_nhds_unique htendL (htendR.congr' hev.symm)

/-- Holomorphic continuation of the Laplace transform of $\mathrm{sinc}(\pi t)$:
$F(z) = \frac{1}{2} - \frac{1}{\pi}\arctan(z / \pi)$. -/
def sincLaplace (z : ℂ) : ℂ :=
  1 / 2 - (1 / (Real.pi : ℂ)) * Complex.arctan (z / Real.pi)

theorem sincLaplace_def (z : ℂ) :
    sincLaplace z = 1 / 2 - (1 / (Real.pi : ℂ)) * Complex.arctan (z / Real.pi) :=
  rfl

/-- Compatibility of `sincLaplace` with the real formula along $\mathbb{R}$. -/
@[simp]
theorem sincLaplace_ofReal (s : ℝ) :
    sincLaplace (s : ℂ) = ((1 / 2 - (1 / Real.pi) * Real.arctan (s / Real.pi) : ℝ) : ℂ) := by
  rw [sincLaplace_def, ← Complex.ofReal_div, ← Complex.ofReal_arctan]
  push_cast; rfl

private lemma one_add_mul_I_div_mem_slitPlane {w : ℂ} (hw : 0 < w.re) :
    (1 + w * Complex.I) / (1 - w * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have hden_pos : 0 < Complex.normSq (1 - w * Complex.I) := by
    rw [Complex.normSq_pos]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have him_eq : ((1 + w * Complex.I) / (1 - w * Complex.I)).im =
      (2 * w.re) / Complex.normSq (1 - w * Complex.I) := by
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_add, zero_sub]
    field_simp [hden_pos.ne']
    ring
  rw [him_eq]
  exact (div_pos (by linarith) hden_pos).ne'

/-- `sincLaplace` is complex-analytic at every point in the open right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$. -/
theorem analyticAt_sincLaplace {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ sincLaplace z := by
  have hw_re : 0 < (z / (Real.pi : ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_pos hz Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_an : AnalyticAt ℂ (fun u : ℂ ↦ u / (Real.pi : ℂ)) z :=
    analyticAt_id.div (analyticAt_const) hpi_ne
  have hden_ne : 1 - (z / (Real.pi : ℂ)) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hquot_an : AnalyticAt ℂ
      (fun u : ℂ ↦ (1 + (u / (Real.pi : ℂ)) * Complex.I) /
        (1 - (u / (Real.pi : ℂ)) * Complex.I)) z :=
    (analyticAt_const.add (hw_an.mul analyticAt_const)).div
      (analyticAt_const.sub (hw_an.mul analyticAt_const)) hden_ne
  have hlog_an : AnalyticAt ℂ (fun u : ℂ ↦ Complex.arctan (u / (Real.pi : ℂ))) z := by
    change AnalyticAt ℂ (fun u : ℂ ↦ -Complex.I / 2 *
      Complex.log ((1 + (u / (Real.pi : ℂ)) * Complex.I) /
        (1 - (u / (Real.pi : ℂ)) * Complex.I))) z
    exact analyticAt_const.mul (hquot_an.clog (one_add_mul_I_div_mem_slitPlane hw_re))
  change AnalyticAt ℂ (fun u : ℂ ↦ (1 / 2 : ℂ) - (1 / (Real.pi : ℂ)) *
    Complex.arctan (u / (Real.pi : ℂ))) z
  exact analyticAt_const.sub (analyticAt_const.mul hlog_an)

/-- `sincLaplace` is holomorphic on $\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$. -/
theorem differentiableOn_sincLaplace :
    DifferentiableOn ℂ sincLaplace {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (analyticAt_sincLaplace hz).differentiableAt.differentiableWithinAt

private lemma mem_spectrum_of_diagonalizable {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X.det) (hM : M = X * Matrix.diagonal lam * X⁻¹) (j : Fin n) :
    lam j ∈ spectrum ℂ M := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let ej : Fin n → ℂ := Pi.single j 1
  have hej_ne : ej ≠ 0 := fun h0 ↦ by simpa [ej] using congrFun h0 j
  have hXej_ne : X *ᵥ ej ≠ 0 := by
    intro h0
    have h1 := congrArg (X⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact hej_ne h1
  refine ⟨X *ᵥ ej, hXej_ne, ?_⟩
  calc M *ᵥ (X *ᵥ ej)
      = (X * Matrix.diagonal lam * X⁻¹) *ᵥ (X *ᵥ ej) := by rw [hM]
    _ = ((X * Matrix.diagonal lam) * (X⁻¹ * X)) *ᵥ ej := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (X * Matrix.diagonal lam) *ᵥ ej := by
        rw [Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]
    _ = X *ᵥ (Matrix.diagonal lam *ᵥ ej) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = X *ᵥ (lam j • ej) := by
        congr 1
        ext k
        by_cases hkj : k = j <;> simp [ej, hkj]
    _ = lam j • (X *ᵥ ej) := Matrix.mulVec_smul X (lam j) ej

private lemma inv_eq_of_diagonalizable {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X.det) (hM : M = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, lam j ≠ 0) :
    M⁻¹ = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hM]
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfn : (fun j : Fin n ↦ lam j * (lam j)⁻¹) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hlam j)
    rw [hfn, Matrix.diagonal_one]
  calc X * Matrix.diagonal lam * X⁻¹ * (X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹)
      = X * Matrix.diagonal lam * (X⁻¹ * X) * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ := by
          simp only [mul_assoc]
    _ = X * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hX, mul_one, mul_assoc X]
    _ = 1 := by rw [hdiag, mul_one, Matrix.mul_nonsing_inv _ hX]

/-- **Spectral diagonalization of the collocation Laplace inversion formula for
$\mathrm{sinc}(\pi t)$**: for any real matrix $A$ with strictly positive real spectrum and complex
diagonalization $A_{\mathbb{C}} = X\,\mathrm{diag}(\lambda)\,X^{-1}$,
$$(A_{\mathbb{C}})^{-1}\,F((A_{\mathbb{C}})^{-1})\,\mathbf{1} =
  X\,\mathrm{diag}\!\left(\lambda_j^{-1}\,F(\lambda_j^{-1})\right) X^{-1}\,\mathbf{1}.$$ -/
theorem sincLaplace_colloc_diagonalizable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Collocation.HasPositiveRealSpectrum A)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X.det) {lam : Fin n → ℂ}
    (hdiag : A.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) :
    let AC := A.map Complex.ofReal
    (AC⁻¹ * Matrix.analyticCalc sincLaplace AC⁻¹) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (X * Matrix.diagonal (fun j ↦ (lam j)⁻¹ * sincLaplace ((lam j)⁻¹)) * X⁻¹) *ᵥ
        (fun _ ↦ (1 : ℂ)) := by
  intro AC
  have hlam_re : ∀ j : Fin n, 0 < (lam j).re := fun j ↦
    hA (lam j) (mem_spectrum_of_diagonalizable hX hdiag j)
  have hlam_ne : ∀ j : Fin n, lam j ≠ 0 := fun j h0 ↦ by
    have := hlam_re j; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hinv_re : ∀ j : Fin n, 0 < ((lam j)⁻¹).re := fun j ↦ by
    rw [Complex.inv_re]
    exact div_pos (hlam_re j) (Complex.normSq_pos.mpr (hlam_ne j))
  have hAC_inv : AC⁻¹ = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ :=
    inv_eq_of_diagonalizable hX hdiag hlam_ne
  have hcalc : Matrix.analyticCalc sincLaplace AC⁻¹ =
      X * Matrix.diagonal (fun j ↦ sincLaplace ((lam j)⁻¹)) * X⁻¹ :=
    Matrix.analyticCalc_eq_of_diagonalizable hX hAC_inv fun j ↦
      analyticAt_sincLaplace (hinv_re j)
  congr 1
  rw [hcalc, hAC_inv]
  calc X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * X⁻¹ *
        (X * Matrix.diagonal (fun j ↦ sincLaplace ((lam j)⁻¹)) * X⁻¹)
      = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * (X⁻¹ * X) *
          Matrix.diagonal (fun j ↦ sincLaplace ((lam j)⁻¹)) * X⁻¹ := by simp only [mul_assoc]
    _ = X * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) *
          Matrix.diagonal (fun j ↦ sincLaplace ((lam j)⁻¹))) * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hX, mul_one, mul_assoc X]
    _ = X * Matrix.diagonal (fun j ↦ (lam j)⁻¹ * sincLaplace ((lam j)⁻¹)) * X⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal]

end LaplaceTransformInversion

end Papers.arxiv_1809_05607

end
