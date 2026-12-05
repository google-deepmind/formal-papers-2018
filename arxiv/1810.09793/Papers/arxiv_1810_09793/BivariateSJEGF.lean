module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import Papers.arxiv_1810_09793.EulerNormalOrdering
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bivariate Sobolev-Jacobi Polynomials `P_n(x, y)` and Exponential Generating Function

Section 5.2 and Appendix B of
*Operational Methods in the Study of Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`,
`umbral-SJ-BDDLP-arXivV2.tex`), proved under standard Lean axioms.

## Main declarations

- `mulYBOp`, `pderivXOp`, `bivEulerXOp`, `bivEulerYOp`, `bivEulerFunOp`, `bivBOpWith`, `bivBOp`,
  `bivBOp_comp_mulY_pderivX`, `mulY_pderivX_comp_bivBOp`, `bivBOp_comm_mulY_pderivX`: bivariate
  operators and Appendix B commutation lemma (Lemma A1, Eqs. (A3)–(A4)).
- `bivBigBOpWith`, `bivBigBOp`, `bivSJPolyWith`, `bivSJPoly`, `bivBProd`, `bivPSOp`, `bivExpXY`,
  `bivSJPolyEGF`, `bivSJPolyWith_indep_completion`, `aeval_bivSJPoly_y_one`,
  `eval_bivSJPoly_y_one`, `bivBigBOp_pow_bivExpXY`, `eval_bivSJPoly_eq_sum_Gamma`:
  bivariate polynomials `P_n(x, y)` (Eq. (62)) and Appendix B induction.
- `bivSJEGF`, `coeff_bivSJEGF_eq_sum_Gamma`, `coeff_bivSJEGF_eq_sum_hypergeom`,
  `bivSJEGF_eq_tsum_Gamma`, `bivSJEGF_eq_tsum_hypergeom`: bivariate EGF (Proposition 4,
  Eqs. (64)–(65b)).

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.2 and Appendix B.
- Minor print typos in source prose (no mathematical impact): Eq. (A3) right prints
  `\mathbf{b}_n` for `\mathbf{b}_m`; Appendix B Eq. (A8) prints `\Gamma(n/2 - 1/2)` and
  `(n + 1/4)_m` for `\Gamma(n - 1/2)` and `(n/2 + 1/4)_m` (as in Eq. (65b)).
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open Finset
open scoped BigOperators

/-! ### Section 5.2 & Appendix B: Bivariate Operators and Commutation Relations -/

section BivariateOperators
open MvPolynomial

private def bivExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
private lemma bivExp_zero (a b : ℕ) : bivExp a b 0 = a := by simp [bivExp]
private lemma bivExp_one (a b : ℕ) : bivExp a b 1 = b := by simp [bivExp]
private lemma bivExp_sub_zero (a b q : ℕ) :
    bivExp a b - Finsupp.single 0 q = bivExp (a - q) b := by ext i; fin_cases i <;> simp [bivExp]
private lemma bivExp_add_one (a b p : ℕ) :
    Finsupp.single 1 p + bivExp a b = bivExp a (b + p) := by
  ext i; fin_cases i <;> simp [bivExp, add_comm]
private lemma monomial_bivExp_eq {K : Type*} [CommRing K] (a b : ℕ) :
    (monomial (bivExp a b) (1 : K) : MvPolynomial (Fin 2) K) = X 0 ^ a * X 1 ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]; rfl

private def bivCoeffLM {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K →ₗ[K] ((Fin 2 →₀ ℕ) →₀ K) where
  toFun P := P.coeff
  map_add' := AddMonoidAlgebra.coeff_add
  map_smul' _ _ := by ext s; simp
private def bivDiagOp {K : Type*} [CommRing K] (w : (Fin 2 →₀ ℕ) → K) :
    MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  (Finsupp.linearCombination K fun s ↦ monomial s (w s)) ∘ₗ bivCoeffLM
private lemma bivDiagOp_monomial {K : Type*} [CommRing K] (w : (Fin 2 →₀ ℕ) → K)
    (s : Fin 2 →₀ ℕ) (c : K) : bivDiagOp w (monomial s c) = monomial s (w s * c) := by
  rw [bivDiagOp, LinearMap.comp_apply, ← single_eq_monomial]
  change (Finsupp.linearCombination K fun s ↦ monomial s (w s))
    (AddMonoidAlgebra.single s c).coeff = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_monomial, smul_eq_mul,
    mul_comm]
private lemma coeff_bivDiagOp {K : Type*} [CommRing K] (w : (Fin 2 →₀ ℕ) → K)
    (P : MvPolynomial (Fin 2) K) (t : Fin 2 →₀ ℕ) : (bivDiagOp w P).coeff t = w t * P.coeff t := by
  refine MvPolynomial.induction_on' P (fun s c ↦ ?_) (fun P Q hP hQ ↦ ?_)
  · rw [bivDiagOp_monomial, coeff_monomial, coeff_monomial]
    by_cases hst : s = t <;> [subst hst; skip] <;> simp [*]
  · rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hP, hQ]; ring
private lemma linearMap_mvpoly_ext_monomial {K : Type*} [CommRing K]
    {L₁ L₂ : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K}
    (h : ∀ s : Fin 2 →₀ ℕ, L₁ (monomial s 1) = L₂ (monomial s 1)) : L₁ = L₂ :=
  MvPolynomial.linearMap_ext fun s ↦ LinearMap.ext fun c ↦ by
    simp only [LinearMap.comp_apply, show monomial s c = c • monomial s (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, h s]

variable (K : Type*) [CommRing K]

/-- Multiplication by `y` (`X 1`) on `MvPolynomial (Fin 2) K`. -/
def mulYBOp : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K := LinearMap.mulLeft K (X 1)
@[simp] theorem mulYBOp_apply (P : MvPolynomial (Fin 2) K) : mulYBOp K P = X 1 * P := by rfl

/-- Partial derivative `\partial_x` (`pderiv 0`) on `MvPolynomial (Fin 2) K`. -/
def pderivXOp : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  (pderiv (0 : Fin 2)).toLinearMap
@[simp] theorem pderivXOp_apply (P : MvPolynomial (Fin 2) K) : pderivXOp K P = pderiv 0 P := by rfl

/-- Bivariate Euler operator `\hat{D}_x = x \partial_x` on `MvPolynomial (Fin 2) K`. -/
def bivEulerXOp : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  LinearMap.mulLeft K (X 0) ∘ₗ pderivXOp K

/-- Bivariate Euler operator `\hat{D}_y = y \partial_y` on `MvPolynomial (Fin 2) K`. -/
def bivEulerYOp : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  mulYBOp K ∘ₗ (pderiv (1 : Fin 2)).toLinearMap

/-- Bivariate diagonal functional calculus `f(\hat{D}_x, \hat{D}_y)` on `MvPolynomial (Fin 2) K`.
-/
def bivEulerFunOp (f : K → K → K) : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  bivDiagOp fun s ↦ f (s 0 : K) (s 1 : K)
@[simp] theorem coeff_bivEulerFunOp (f : K → K → K) (P : MvPolynomial (Fin 2) K)
    (s : Fin 2 →₀ ℕ) : (bivEulerFunOp K f P).coeff s = f (s 0 : K) (s 1 : K) * P.coeff s :=
  coeff_bivDiagOp _ P s
theorem bivEulerFunOp_monomial (f : K → K → K) (s : Fin 2 →₀ ℕ) (c : K) :
    bivEulerFunOp K f (monomial s c) = monomial s (f (s 0 : K) (s 1 : K) * c) :=
  bivDiagOp_monomial _ s c
theorem bivEulerFunOp_fst : bivEulerFunOp K (fun x _ ↦ x) = bivEulerXOp K :=
  linearMap_mvpoly_ext_monomial fun s ↦ by
    rw [bivEulerFunOp_monomial, mul_one, bivEulerXOp, LinearMap.comp_apply, pderivXOp_apply,
      LinearMap.mulLeft_apply, X_mul_pderiv_monomial, smul_monomial, nsmul_eq_mul, mul_one]
theorem bivEulerFunOp_snd : bivEulerFunOp K (fun _ y ↦ y) = bivEulerYOp K :=
  linearMap_mvpoly_ext_monomial fun s ↦ by
    rw [bivEulerFunOp_monomial, mul_one, bivEulerYOp, LinearMap.comp_apply, mulYBOp_apply]
    simpa [smul_monomial, nsmul_eq_mul] using
      (X_mul_pderiv_monomial (i := (1 : Fin 2)) (m := s) (r := (1 : K))).symm
theorem bivEulerFunOp_comp (f g : K → K → K) :
    bivEulerFunOp K f ∘ₗ bivEulerFunOp K g = bivEulerFunOp K (fun x y ↦ f x y * g x y) :=
  LinearMap.ext fun P ↦ AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun s ↦ by
    rw [LinearMap.comp_apply, coeff_bivEulerFunOp, coeff_bivEulerFunOp, coeff_bivEulerFunOp,
      mul_assoc]
theorem mulYBOp_pow_apply (p : ℕ) (P : MvPolynomial (Fin 2) K) :
    (mulYBOp K ^ p) P = X 1 ^ p * P := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_apply_eq_comp, mulYBOp_apply, ih, pow_succ', mul_assoc]
theorem pderivXOp_pow_monomial (q : ℕ) (s : Fin 2 →₀ ℕ) (c : K) :
    (pderivXOp K ^ q) (monomial s c) =
      monomial (s - Finsupp.single 0 q) (((s 0).descFactorial q : K) * c) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pderivXOp_apply, pderiv_monomial, tsub_tsub,
      ← Finsupp.single_add, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ]
    congr 1; push_cast; ring
theorem mulYBOp_comm_pderivXOp (p q : ℕ) :
    (mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q) = (pderivXOp K ^ q) ∘ₗ (mulYBOp K ^ p) := by
  refine linearMap_mvpoly_ext_monomial fun s ↦ ?_
  have hYp : (X 1 : MvPolynomial (Fin 2) K) ^ p = monomial (Finsupp.single 1 p) 1 :=
    X_pow_eq_monomial
  simp only [LinearMap.comp_apply, mulYBOp_pow_apply, hYp, pderivXOp_pow_monomial,
    monomial_mul_monomial, one_mul, mul_one]
  rw [show (Finsupp.single (1 : Fin 2) p + s : Fin 2 →₀ ℕ) 0 = s 0 by simp,
    show Finsupp.single (1 : Fin 2) p + (s - Finsupp.single 0 q) =
      Finsupp.single 1 p + s - Finsupp.single 0 q by ext i; fin_cases i <;> simp]

/-- Bivariate Euler normal-ordering relation (first form, Appendix B). -/
theorem bivEulerFunOp_comp_mulY_pderivX (f : K → K → K) (p q : ℕ) :
    bivEulerFunOp K f ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) =
      ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) ∘ₗ
        bivEulerFunOp K (fun dx dy ↦ f (dx - (q : K)) (dy + (p : K))) := by
  refine linearMap_mvpoly_ext_monomial fun s ↦ ?_
  have hYp : (X 1 : MvPolynomial (Fin 2) K) ^ p = monomial (Finsupp.single 1 p) 1 :=
    X_pow_eq_monomial
  simp only [LinearMap.comp_apply, bivEulerFunOp_monomial, mulYBOp_pow_apply, hYp,
    pderivXOp_pow_monomial, monomial_mul_monomial, one_mul, mul_one]
  rcases lt_or_ge (s 0) q with hlt | hle
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · congr 1
    rw [show (Finsupp.single (1 : Fin 2) p + (s - Finsupp.single 0 q) : Fin 2 →₀ ℕ) 0 =
        s 0 - q by simp,
      show (Finsupp.single (1 : Fin 2) p + (s - Finsupp.single 0 q) : Fin 2 →₀ ℕ) 1 =
        p + s 1 by simp, Nat.cast_sub hle, Nat.cast_add, add_comm (p : K), mul_comm]

/-- Bivariate Euler normal-ordering relation (second form, Appendix B). -/
theorem mulY_pderivX_comp_bivEulerFunOp (f : K → K → K) (p q : ℕ) :
    ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) ∘ₗ bivEulerFunOp K f =
      bivEulerFunOp K (fun dx dy ↦ f (dx + (q : K)) (dy - (p : K))) ∘ₗ
        ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) := by
  rw [bivEulerFunOp_comp_mulY_pderivX]; congr 1; ext dx dy; ring_nf

end BivariateOperators

section BivariateSJEGF
open MvPolynomial
variable (K : Type*) [Field K]

/-- Completed bivariate operator `\mathbf{b}_m = -\frac{1}{2}(\hat{D}_x + \hat{D}_y + m - 1)^{-1}`
with kernel completion `ψ` (Eq. (63)). -/
def bivBOpWith (m : ℤ) (ψ : (Fin 2 →₀ ℕ) → K) :
    MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  bivDiagOp fun s ↦ by
    classical
    exact if (s 0 : K) + (s 1 : K) + (m : K) - 1 = 0 then ψ s
      else -(1 / 2 : K) * ((s 0 : K) + (s 1 : K) + (m : K) - 1)⁻¹

/-- Canonical bivariate operator `\mathbf{b}_m` with uniform kernel completion `-1/2`. -/
def bivBOp (m : ℤ) : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  bivBOpWith K m (fun _ ↦ -(1 / 2 : K))

theorem bivBOp_eq_bivEulerFunOp (m : ℤ) :
    bivBOp K m = bivEulerFunOp K (fun dx dy ↦ by
      classical
      exact if dx + dy + (m : K) - 1 = 0 then -(1 / 2 : K)
        else -(1 / 2 : K) * (dx + dy + (m : K) - 1)⁻¹) := by rfl

theorem coeff_bivBOpWith_of_ne_zero {m : ℤ} {s : Fin 2 →₀ ℕ}
    (h : (s 0 : K) + (s 1 : K) + (m : K) - 1 ≠ 0) (ψ : (Fin 2 →₀ ℕ) → K)
    (P : MvPolynomial (Fin 2) K) :
    (bivBOpWith K m ψ P).coeff s =
      -(1 / 2 : K) * ((s 0 : K) + (s 1 : K) + (m : K) - 1)⁻¹ * P.coeff s := by
  rw [bivBOpWith, coeff_bivDiagOp]; simp [h]

/-- First Appendix B commutation relation (Lemma A1, Eq. (A3) left):
`\mathbf{b}_m \hat{y}^p \partial_x^q = \hat{y}^p \partial_x^q \mathbf{b}_{m + p - q}`. -/
theorem bivBOp_comp_mulY_pderivX (m : ℤ) (p q : ℕ) :
    bivBOp K m ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) =
      ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) ∘ₗ bivBOp K (m + p - q) := by
  rw [bivBOp_eq_bivEulerFunOp, bivBOp_eq_bivEulerFunOp, bivEulerFunOp_comp_mulY_pderivX]
  congr 2; ext dx dy
  rw [show dx - (q : K) + (dy + (p : K)) + (m : K) - 1 =
      dx + dy + ((m + (p : ℤ) - (q : ℤ) : ℤ) : K) - 1 by push_cast; ring]

/-- Second Appendix B commutation relation (Lemma A1, Eq. (A3) right):
`\hat{y}^p \partial_x^q \mathbf{b}_m = \mathbf{b}_{m - p + q} \hat{y}^p \partial_x^q`. -/
theorem mulY_pderivX_comp_bivBOp (m : ℤ) (p q : ℕ) :
    ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) ∘ₗ bivBOp K m =
      bivBOp K (m - p + q) ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) := by
  rw [bivBOp_comp_mulY_pderivX, show m - (p : ℤ) + (q : ℤ) + (p : ℤ) - (q : ℤ) = m by ring]

/-- Equal-power commutation (Lemma A1, Eq. (A4)):
`\mathbf{b}_m \hat{y}^p \partial_x^p = \hat{y}^p \partial_x^p \mathbf{b}_m`. -/
theorem bivBOp_comm_mulY_pderivX (m : ℤ) (p : ℕ) :
    bivBOp K m ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ p)) =
      ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ p)) ∘ₗ bivBOp K m := by
  simpa using bivBOp_comp_mulY_pderivX K m p p

/-- Bivariate operator `\mathbb{B} = \mathbf{b}_0 \partial_x^2` with completion `ψ` (Eq. (63)).
-/
def bivBigBOpWith (ψ : (Fin 2 →₀ ℕ) → K) : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  bivBOpWith K 0 ψ ∘ₗ (pderivXOp K ^ 2)

/-- Canonical bivariate operator `\mathbb{B} = \mathbf{b}_0 \partial_x^2` (Eq. (63)). -/
def bivBigBOp : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  bivBOp K 0 ∘ₗ (pderivXOp K ^ 2)

/-- Bivariate Sobolev-Jacobi polynomial `P_n(x, y) = e^{\mathbb{B}} (xy)^n` with completion `ψ`. -/
def bivSJPolyWith (n : ℕ) (ψ : (Fin 2 →₀ ℕ) → K) : MvPolynomial (Fin 2) K :=
  ∑ m ∈ range (n / 2 + 1), ((m.factorial : K)⁻¹) • ((bivBigBOpWith K ψ ^ m) ((X 0 * X 1) ^ n))

/-- Canonical bivariate Sobolev-Jacobi polynomial `P_n(x, y)` (Eq. (62)). -/
def bivSJPoly (n : ℕ) : MvPolynomial (Fin 2) K := bivSJPolyWith K n (fun _ ↦ -(1 / 2 : K))

theorem bivSJPoly_def (n : ℕ) : bivSJPoly K n = bivSJPolyWith K n (fun _ ↦ -(1 / 2 : K)) := by rfl

/-- Ordered product `\prod_{j=0}^{m-1} \mathbf{b}_{2(m+j)}` (Appendix B). -/
def bivBProd (m : ℕ) : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  ((List.range m).map fun j ↦ bivBOp K (2 * ((m + j : ℕ) : ℤ))).prod

/-- Coefficientwise lift of a `K`-linear operator on `MvPolynomial (Fin 2) K` to `PowerSeries`. -/
def bivPSOp (L : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K) :
    PowerSeries (MvPolynomial (Fin 2) K) →ₗ[K] PowerSeries (MvPolynomial (Fin 2) K) where
  toFun F := PowerSeries.mk fun n ↦ L (PowerSeries.coeff n F)
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp

@[simp] theorem coeff_bivPSOp (L : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)
    (F : PowerSeries (MvPolynomial (Fin 2) K)) (n : ℕ) :
    PowerSeries.coeff n (bivPSOp K L F) = L (PowerSeries.coeff n F) := by simp [bivPSOp]

theorem bivPSOp_comp (L₁ L₂ : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K) :
    bivPSOp K (L₁ ∘ₗ L₂) = bivPSOp K L₁ ∘ₗ bivPSOp K L₂ :=
  LinearMap.ext fun F ↦ PowerSeries.ext fun n ↦ by simp

theorem bivPSOp_pow (L : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K) (m : ℕ) :
    bivPSOp K (L ^ m) = bivPSOp K L ^ m := by
  induction m with
  | zero => exact LinearMap.ext fun F ↦ PowerSeries.ext fun n ↦ by simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, bivPSOp_comp, ih]

theorem bivPSOp_mul_X_pow (L : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)
    (k : ℕ) (F : PowerSeries (MvPolynomial (Fin 2) K)) :
    bivPSOp K L (PowerSeries.X ^ k * F) = PowerSeries.X ^ k * bivPSOp K L F := by
  ext n; rw [coeff_bivPSOp, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Formal exponential `e^{\lambda x y} = \sum_{n \ge 0} \frac{\lambda^n}{n!} (xy)^n`. -/
def bivExpXY : PowerSeries (MvPolynomial (Fin 2) K) :=
  PowerSeries.mk fun n ↦ ((n.factorial : K)⁻¹) • (X 0 * X 1) ^ n

@[simp] theorem coeff_bivExpXY (n : ℕ) :
    PowerSeries.coeff n (bivExpXY K) = ((n.factorial : K)⁻¹) • (X 0 * X 1) ^ n := by simp [bivExpXY]

/-- Formal exponential generating function `\sum_{n \ge 0} \frac{\lambda^n}{n!} P_n(x, y)`. -/
def bivSJPolyEGF : PowerSeries (MvPolynomial (Fin 2) K) :=
  PowerSeries.mk fun n ↦ ((n.factorial : K)⁻¹) • bivSJPoly K n

@[simp] theorem coeff_bivSJPolyEGF (n : ℕ) :
    PowerSeries.coeff n (bivSJPolyEGF K) = ((n.factorial : K)⁻¹) • bivSJPoly K n := by
  simp [bivSJPolyEGF]

private lemma xy_pow_eq_monomial (n : ℕ) :
    (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (bivExp n n) 1 := by
  rw [mul_pow, ← monomial_bivExp_eq]

private lemma bivBOpWith_monomial_of_ne_zero {m : ℤ} {s : Fin 2 →₀ ℕ}
    (h : (s 0 : K) + (s 1 : K) + (m : K) - 1 ≠ 0) (ψ : (Fin 2 →₀ ℕ) → K) :
    bivBOpWith K m ψ (monomial s 1) =
      (-(1 / 2 : K) * ((s 0 : K) + (s 1 : K) + (m : K) - 1)⁻¹) • monomial s 1 := by
  rw [bivBOpWith, bivDiagOp_monomial, smul_monomial, smul_eq_mul, mul_one]; simp [h]

private lemma bivBOp_comp_mulY_pow (m : ℤ) (p : ℕ) :
    bivBOp K m ∘ₗ (mulYBOp K ^ p) = (mulYBOp K ^ p) ∘ₗ bivBOp K (m + p) := by
  simpa [Module.End.one_eq_id] using bivBOp_comp_mulY_pderivX K m p 0

private lemma bivBOp_listProd_comp (l : List ℤ) (p q : ℕ) :
    (l.map (bivBOp K)).prod ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) =
      ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ q)) ∘ₗ (l.map fun a ↦ bivBOp K (a + p - q)).prod := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      bivBOp_comp_mulY_pderivX, LinearMap.comp_assoc]

private lemma bivBProd_comm_mulY_pderivX (m p : ℕ) :
    bivBProd K m ∘ₗ ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ p)) =
      ((mulYBOp K ^ p) ∘ₗ (pderivXOp K ^ p)) ∘ₗ bivBProd K m := by
  have h := bivBOp_listProd_comp K ((List.range m).map fun j ↦ (2 * ((m + j : ℕ) : ℤ))) p p
  simpa [bivBProd, List.map_map, Function.comp_def] using h

private lemma bivBProd_comp_mulY_pow (m p : ℕ) :
    bivBProd K m ∘ₗ (mulYBOp K ^ p) =
      (mulYBOp K ^ p) ∘ₗ
        ((List.range m).map fun j ↦ bivBOp K (2 * ((m + j : ℕ) : ℤ) + p)).prod := by
  have h := bivBOp_listProd_comp K ((List.range m).map fun j ↦ (2 * ((m + j : ℕ) : ℤ))) p 0
  simpa [bivBProd, List.map_map, Function.comp_def, Module.End.one_eq_id] using h

section BivCharZero
variable [CharZero K]

private lemma bivBigBOpWith_pow_xy_pow (n m : ℕ) (ψ : (Fin 2 →₀ ℕ) → K) :
    (bivBigBOpWith K ψ ^ m) ((X 0 * X 1) ^ n) =
      if 2 * m ≤ n then
        ((-(1 / 2 : K)) ^ m * (n.descFactorial (2 * m) : K) *
          ∏ r ∈ range m, ((2 * n - 2 * r - 3 : ℕ) : K)⁻¹) •
            monomial (bivExp (n - 2 * m) n) 1
      else 0 := by
  induction m with
  | zero => simp [xy_pow_eq_monomial]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    split_ifs with h1 h2
    · rw [bivBigBOpWith, LinearMap.comp_apply, map_smul, pderivXOp_pow_monomial, bivExp_zero,
        bivExp_sub_zero, Nat.sub_sub, show 2 * m + 2 = 2 * (m + 1) by omega, mul_one,
        show monomial (bivExp (n - 2 * (m + 1)) n) (((n - 2 * m).descFactorial 2 : K)) =
          (((n - 2 * m).descFactorial 2 : K)) • monomial (bivExp (n - 2 * (m + 1)) n) 1 by
          rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, smul_smul]
      set s := bivExp (n - 2 * (m + 1)) n
      have hden : ((n - 2 * (m + 1) : ℕ) : K) + (n : K) - 1 = ((2 * n - 2 * m - 3 : ℕ) : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hne : (s 0 : K) + (s 1 : K) + ((0 : ℤ) : K) - 1 ≠ 0 := by
        rw [bivExp_zero, bivExp_one, Int.cast_zero, add_zero, hden]
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [bivBOpWith_monomial_of_ne_zero K hne, bivExp_zero, bivExp_one, Int.cast_zero, add_zero,
        hden, smul_smul, pow_succ, prod_range_succ, descFactorial_two_mul_succ,
        Nat.cast_mul]; congr 1; ring
    · rw [bivBigBOpWith, LinearMap.comp_apply, map_smul, pderivXOp_pow_monomial, bivExp_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (show n - 2 * m < 2 by omega), Nat.cast_zero,
        zero_mul, map_zero, smul_zero, map_zero]
    · omega
    · simp

/-- Independence of `bivSJPolyWith` from the kernel completion `ψ`. -/
theorem bivSJPolyWith_indep_completion (n : ℕ) (ψ₁ ψ₂ : (Fin 2 →₀ ℕ) → K) :
    bivSJPolyWith K n ψ₁ = bivSJPolyWith K n ψ₂ := by
  rw [bivSJPolyWith, bivSJPolyWith]
  exact sum_congr rfl fun m _ ↦ by rw [bivBigBOpWith_pow_xy_pow, bivBigBOpWith_pow_xy_pow]

/-- Specialization of `P_n(x, y)` at `y = 1` recovers `\tilde{P}_n^{(-1,-1)}(X)`. -/
theorem aeval_bivSJPoly_y_one (n : ℕ) :
    aeval ![Polynomial.X, (1 : Polynomial K)] (bivSJPoly K n) = sjPolyMM K 0 n := by
  rw [bivSJPoly_def, bivSJPolyWith, map_sum, sjPolyMM_zero_eq_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [bivBigBOpWith_pow_xy_pow, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, smul_smul, map_smul,
    monomial_bivExp_eq, map_mul, map_pow, map_pow, aeval_X, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one, Polynomial.smul_eq_C_mul,
    hermiteMatchingCoeff_eq_desc hle]
  congr 2; ring

/-- Scalar evaluation of `P_n(x, y)` at `y = 1` equals `\tilde{P}_n^{(-1,-1)}(x)`. -/
theorem eval_bivSJPoly_y_one (n : ℕ) (x : K) :
    eval ![x, 1] (bivSJPoly K n) = (sjPolyMM K 0 n).eval x := by
  rw [← aeval_bivSJPoly_y_one K n]
  let f : MvPolynomial (Fin 2) K →+* K :=
    (Polynomial.evalRingHom x).comp (aeval ![Polynomial.X, (1 : Polynomial K)]).toRingHom
  have hf : f = eval ![x, 1] :=
    ringHom_ext (fun c ↦ by simp [f]) (fun i ↦ by fin_cases i <;> simp [f])
  exact (congrFun (congrArg DFunLike.coe hf) (bivSJPoly K n)).symm

private lemma bivPSOp_pderivX_bivExpXY :
    bivPSOp K (pderivXOp K) (bivExpXY K) = PowerSeries.X * bivPSOp K (mulYBOp K) (bivExpXY K) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [coeff_bivPSOp, coeff_bivExpXY, PowerSeries.coeff_succ_X_mul, coeff_bivPSOp, coeff_bivExpXY,
      map_smul, map_smul, xy_pow_eq_monomial, xy_pow_eq_monomial, pderivXOp_apply, pderiv_monomial,
      bivExp_zero, bivExp_sub_zero, Nat.add_sub_cancel, mulYBOp_apply, MvPolynomial.X,
      monomial_mul_monomial, bivExp_add_one, one_mul, one_mul,
      show monomial (bivExp k (k + 1)) ((k + 1 : ℕ) : K) =
        ((k + 1 : ℕ) : K) • monomial (bivExp k (k + 1)) 1 by
        rw [smul_monomial, smul_eq_mul, mul_one],
      smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    congr 1; push_cast; field_simp [show ((k : K) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]

private lemma bivPSOp_pderivX_sq_bivExpXY :
    bivPSOp K (pderivXOp K ^ 2) (bivExpXY K) =
      PowerSeries.X ^ 2 * bivPSOp K (mulYBOp K ^ 2) (bivExpXY K) := by
  have hcomm : pderivXOp K ∘ₗ mulYBOp K = mulYBOp K ∘ₗ pderivXOp K := by
    simpa using (mulYBOp_comm_pderivXOp K 1 1).symm
  have hX : ∀ L F, bivPSOp K L (PowerSeries.X * F) = PowerSeries.X * bivPSOp K L F := fun L F ↦ by
    simpa using bivPSOp_mul_X_pow K L 1 F
  rw [pow_two (pderivXOp K), pow_two (mulYBOp K), Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    bivPSOp_comp, bivPSOp_comp, LinearMap.comp_apply, bivPSOp_pderivX_bivExpXY, hX,
    ← LinearMap.comp_apply, ← bivPSOp_comp, hcomm, bivPSOp_comp, LinearMap.comp_apply,
    bivPSOp_pderivX_bivExpXY, hX, ← mul_assoc, ← sq, LinearMap.comp_apply]

/-- Appendix B induction formula:
`\mathbb{B}^m e^{\lambda x y} = (\lambda\hat{y})^{2m} (\prod_j \mathbf{b}_{2(m+j)})`
applied to `e^{\lambda x y}`. -/
theorem bivBigBOp_pow_bivExpXY (m : ℕ) :
    (bivPSOp K (bivBigBOp K) ^ m) (bivExpXY K) =
      PowerSeries.X ^ (2 * m) * bivPSOp K ((mulYBOp K ^ (2 * m)) ∘ₗ bivBProd K m) (bivExpXY K) :=
  by
  have h0 : (mulYBOp K ^ 0) ∘ₗ bivBProd K 0 = LinearMap.id := by
    simp [bivBProd, Module.End.one_eq_id]
  have hid : bivPSOp K LinearMap.id (bivExpXY K) = bivExpXY K := by ext n; simp
  induction m with
  | zero => rw [pow_zero, one_apply_eq_self, mul_zero, pow_zero, one_mul, h0, hid]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, bivPSOp_mul_X_pow]
    cases m with
    | zero =>
      rw [mul_zero, pow_zero, one_mul, h0, hid, bivBigBOp, bivPSOp_comp, LinearMap.comp_apply,
        bivPSOp_pderivX_sq_bivExpXY, bivPSOp_mul_X_pow, ← LinearMap.comp_apply, ← bivPSOp_comp,
        bivBOp_comp_mulY_pow]; simp [bivBProd, List.range_one]
    | succ k =>
      set m := k + 1
      have hcomm1 : (pderivXOp K ^ 2) ∘ₗ (mulYBOp K ^ (2 * m)) =
          (mulYBOp K ^ (2 * k)) ∘ₗ ((mulYBOp K ^ 2) ∘ₗ (pderivXOp K ^ 2)) := by
        rw [← mulYBOp_comm_pderivXOp, show mulYBOp K ^ (2 * m) =
          (mulYBOp K ^ (2 * k)) ∘ₗ (mulYBOp K ^ 2) by
            rw [← Module.End.mul_eq_comp, ← pow_add]; congr 1, LinearMap.comp_assoc]
      have hprod : bivBOp K (2 * ((m + 1 : ℕ) : ℤ)) ∘ₗ
          ((List.range m).map fun j ↦ bivBOp K (2 * ((m + j : ℕ) : ℤ) + (4 : ℕ))).prod =
          bivBProd K (m + 1) := by
        conv_rhs => rw [bivBProd, List.range_succ_eq_map, List.map_cons, List.prod_cons]
        rw [Module.End.mul_eq_comp, List.map_map]; congr 1
        refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
        simp only [Function.comp_apply]; congr 1; push_cast; ring
      have hL1 : bivBigBOp K ∘ₗ ((mulYBOp K ^ (2 * m)) ∘ₗ bivBProd K m) =
          ((mulYBOp K ^ (2 * k)) ∘ₗ bivBOp K (2 * (k : ℤ)) ∘ₗ bivBProd K m ∘ₗ
            (mulYBOp K ^ 2)) ∘ₗ (pderivXOp K ^ 2) := by
        rw [bivBigBOp, LinearMap.comp_assoc, ← LinearMap.comp_assoc (bivBProd K m), hcomm1,
          LinearMap.comp_assoc (bivBProd K m), ← bivBProd_comm_mulY_pderivX,
          ← LinearMap.comp_assoc _ (mulYBOp K ^ (2 * k)), bivBOp_comp_mulY_pow]
        simp only [LinearMap.comp_assoc, zero_add, Nat.cast_mul, Nat.cast_ofNat]
      have hL2 : ((mulYBOp K ^ (2 * k)) ∘ₗ bivBOp K (2 * (k : ℤ)) ∘ₗ bivBProd K m ∘ₗ
            (mulYBOp K ^ 2)) ∘ₗ (mulYBOp K ^ 2) =
          (mulYBOp K ^ (2 * (m + 1))) ∘ₗ bivBProd K (m + 1) := by
        simp only [LinearMap.comp_assoc]
        rw [show (mulYBOp K ^ 2) ∘ₗ (mulYBOp K ^ 2) = mulYBOp K ^ 4 by
            rw [← Module.End.mul_eq_comp, ← pow_add],
          bivBProd_comp_mulY_pow, ← LinearMap.comp_assoc _ (mulYBOp K ^ 4), bivBOp_comp_mulY_pow,
          show (2 * (k : ℤ) + (4 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by omega,
          LinearMap.comp_assoc, hprod, ← LinearMap.comp_assoc (bivBProd K (m + 1)),
          show (mulYBOp K ^ (2 * k)) ∘ₗ (mulYBOp K ^ 4) = mulYBOp K ^ (2 * (m + 1)) by
            rw [← Module.End.mul_eq_comp, ← pow_add]; congr 1]
      rw [← LinearMap.comp_apply, ← bivPSOp_comp, hL1, bivPSOp_comp, LinearMap.comp_apply,
        bivPSOp_pderivX_sq_bivExpXY, bivPSOp_mul_X_pow, ← LinearMap.comp_apply, ← bivPSOp_comp,
        hL2, ← mul_assoc, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]

private lemma list_prod_range_eq_finset_prod {R : Type*} [CommMonoid R] (f : ℕ → R) (m : ℕ) :
    ((List.range m).map f).prod = ∏ j ∈ range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, prod_range_succ]

private lemma bivBProd_xy_pow (n m : ℕ) :
    bivBProd K m ((X 0 * X 1) ^ n) =
      ((-(1 / 2 : K)) ^ m * ∏ j ∈ range m, ((2 * (n + m + j) - 1 : ℕ) : K)⁻¹) •
        ((X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n) := by
  let step : ℕ → Module.End K (MvPolynomial (Fin 2) K) := fun a ↦ bivBOp K (2 * (a : ℤ))
  have hlist : ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a) →
      (l.map step).prod ((X 0 * X 1) ^ n) =
        ((-(1 / 2 : K)) ^ l.length * (l.map fun a ↦ ((2 * (n + a) - 1 : ℕ) : K)⁻¹).prod) •
          ((X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n) := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : 1 ≤ a := hl a (List.mem_cons_self ..)
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb), map_smul, List.length_cons,
        List.map_cons, List.prod_cons, pow_succ']
      set s := bivExp n n
      have harg : (s 0 : K) + (s 1 : K) + ((2 * (a : ℤ) : ℤ) : K) - 1 =
          ((2 * (n + a) - 1 : ℕ) : K) := by
        rw [bivExp_zero, bivExp_one, Nat.cast_sub (by omega)]; push_cast; ring
      have hne : (s 0 : K) + (s 1 : K) + ((2 * (a : ℤ) : ℤ) : K) - 1 ≠ 0 := by
        rw [harg]; exact Nat.cast_ne_zero.mpr (by omega)
      have hB : step a (monomial s 1) =
          (-(1 / 2 : K) * ((2 * (n + a) - 1 : ℕ) : K)⁻¹) • monomial s 1 := by
        change bivBOpWith K (2 * (a : ℤ)) (fun _ ↦ -(1 / 2 : K)) (monomial s 1) = _
        rw [bivBOpWith_monomial_of_ne_zero K hne, harg]
      rw [xy_pow_eq_monomial, hB, smul_smul]; congr 1; ring
  have h := hlist ((List.range m).map fun j ↦ m + j) fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega
  simp only [List.map_map, List.length_map, List.length_range] at h
  rw [list_prod_range_eq_finset_prod] at h
  change bivBProd K m ((X 0 * X 1) ^ n) = _; rw [bivBProd]
  simpa only [step, Function.comp_def, add_assoc] using h

end BivCharZero
end BivariateSJEGF

section ComplexSJEGF
open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma isNotNonposInt_quarter (a b : ℤ) (hb : b = -1 ∨ b = 1) :
    IsNotNonposInt ((a : ℂ) / 2 + (b : ℂ) / 4) := by
  rw [isNotNonposInt_iff]; intro k hk
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re, Complex.neg_re,
    Complex.natCast_re] at hre
  have h4 : (2 * a + b : ℤ) = -4 * (k : ℤ) := by
    exact_mod_cast (by linarith : (2 * (a : ℝ) + (b : ℝ)) = -4 * (k : ℝ))
  omega

private lemma ascPochhammer_ne_zero {z : ℂ} (hz : IsNotNonposInt z) (m : ℕ) :
    (ascPochhammer ℂ m).eval z ≠ 0 := by
  rw [ascPochhammer_eval_eq_Gamma_div hz]
  exact div_ne_zero (isNotNonposInt_Gamma_ne_zero (isNotNonposInt_add_nat hz m))
    (isNotNonposInt_Gamma_ne_zero hz)

private lemma inv_prod_two_mul_sub_one_eq_Gamma_div (n m : ℕ) :
    (-(1 / 2 : ℂ)) ^ m * (∏ j ∈ range m, ((2 * (n + m + j) - 1 : ℕ) : ℂ)⁻¹) =
      (-(1 / 4 : ℂ)) ^ m *
        (Complex.Gamma ((m : ℂ) + (n : ℂ) - 1 / 2) /
          Complex.Gamma (2 * (m : ℂ) + (n : ℂ) - 1 / 2)) := by
  have hα : IsNotNonposInt ((m : ℂ) + (n : ℂ) - 1 / 2) := by
    simpa [Int.cast_add] using isNotNonposInt_sub_half ((m : ℤ) + (n : ℤ))
  have hpoch := ascPochhammer_eval_eq_Gamma_div hα m
  rw [show (m : ℂ) + (n : ℂ) - 1 / 2 + (m : ℂ) = 2 * (m : ℂ) + (n : ℂ) - 1 / 2 by ring] at hpoch
  have hprod_poch : ∀ (z : ℂ) (k : ℕ),
      (ascPochhammer ℂ k).eval z = ∏ j ∈ range k, (z + (j : ℂ)) := fun z k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  have h2prod : (2 : ℂ) ^ m * ∏ j ∈ range m, ((m : ℂ) + (n : ℂ) - 1 / 2 + (j : ℂ)) =
      ∏ j ∈ range m, ((2 * (n + m + j) - 1 : ℕ) : ℂ) := by
    rw [show (2 : ℂ) ^ m = ∏ _j ∈ range m, (2 : ℂ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [prod_inv_distrib, ← h2prod, ← hprod_poch, hpoch, mul_inv, inv_div, ← mul_assoc,
    show (-(1 / 2 : ℂ)) ^ m * ((2 : ℂ) ^ m)⁻¹ = (-(1 / 4 : ℂ)) ^ m by
      rw [← inv_pow, ← mul_pow]; congr 1; ring]

private lemma Gamma_div_eq_hypergeomCoeff_mul (n m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * (-(1 / 4 : ℂ)) ^ m *
        (Complex.Gamma ((m : ℂ) + (n : ℂ) - 1 / 2) /
          Complex.Gamma (2 * (m : ℂ) + (n : ℂ) - 1 / 2)) =
      hypergeomCoeff [(n : ℂ) - 1 / 2] [(n : ℂ) / 2 - 1 / 4, (n : ℂ) / 2 + 1 / 4] m *
        (-(1 / 16 : ℂ)) ^ m := by
  have hα : IsNotNonposInt ((n : ℂ) - 1 / 2) := by
    simpa [Int.cast_natCast] using isNotNonposInt_sub_half (n : ℤ)
  have hGne : Complex.Gamma ((n : ℂ) - 1 / 2) ≠ 0 := isNotNonposInt_Gamma_ne_zero hα
  have hnum : Complex.Gamma ((m : ℂ) + (n : ℂ) - 1 / 2) =
      (ascPochhammer ℂ m).eval ((n : ℂ) - 1 / 2) * Complex.Gamma ((n : ℂ) - 1 / 2) := by
    rw [show (m : ℂ) + (n : ℂ) - 1 / 2 = ((n : ℂ) - 1 / 2) + (m : ℂ) by ring,
      ascPochhammer_eval_eq_Gamma_div hα m, div_mul_cancel₀ _ hGne]
  have h2x : IsNotNonposInt (((2 : ℕ) : ℂ) * ((n : ℂ) / 2 - 1 / 4)) := by
    rwa [show ((2 : ℕ) : ℂ) * ((n : ℂ) / 2 - 1 / 4) = (n : ℂ) - 1 / 2 by push_cast; ring]
  have hden := Gamma_mul_add_eq_prod (n := 2) (by omega) m h2x
  rw [prod_range_succ, prod_range_one] at hden
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div, add_zero, Nat.cast_one,
    show (2 : ℂ) * ((m : ℂ) + ((n : ℂ) / 2 - 1 / 4)) = 2 * (m : ℂ) + (n : ℂ) - 1 / 2 by ring,
    show (2 : ℂ) * ((n : ℂ) / 2 - 1 / 4) = (n : ℂ) - 1 / 2 by ring,
    show (n : ℂ) / 2 - 1 / 4 + 1 / 2 = (n : ℂ) / 2 + 1 / 4 by ring,
    show (2 : ℂ) ^ (m * 2) = (4 : ℂ) ^ m by rw [mul_comm, pow_mul]; norm_num] at hden
  have hq1 : IsNotNonposInt ((n : ℂ) / 2 - 1 / 4) := by
    convert isNotNonposInt_quarter (n : ℤ) (-1) (Or.inl rfl) using 1; push_cast; ring
  have hq2 : IsNotNonposInt ((n : ℂ) / 2 + 1 / 4) := by
    convert isNotNonposInt_quarter (n : ℤ) 1 (Or.inr rfl) using 1; push_cast; ring
  have hp1 := ascPochhammer_ne_zero hq1 m
  have hp2 := ascPochhammer_ne_zero hq2 m
  rw [hnum, hden, hypergeomCoeff_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set G := Complex.Gamma ((n : ℂ) - 1 / 2)
  set P1 := (ascPochhammer ℂ m).eval ((n : ℂ) / 2 - 1 / 4)
  set P2 := (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1 / 4)
  rw [show (-(1 / 4 : ℂ)) ^ m = (4 : ℂ) ^ m * (-(1 / 16 : ℂ)) ^ m by
    rw [← mul_pow]; congr 1; ring]
  field_simp [hGne, hp1, hp2, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    pow_ne_zero m (show (4 : ℂ) ≠ 0 by norm_num)]

/-- Explicit closed form of `P_n(x, y)` in terms of Gamma ratios (Appendix B). -/
theorem eval_bivSJPoly_eq_sum_Gamma (n : ℕ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (bivSJPoly ℂ n) =
      ∑ m ∈ range (n / 2 + 1),
        ((n.factorial : ℂ) / ((m.factorial : ℂ) * ((n - 2 * m).factorial : ℂ))) *
          (x * y) ^ (n - 2 * m) * (-(y ^ 2 / 4)) ^ m *
            (Complex.Gamma ((n - m : ℕ) - 1 / 2) / Complex.Gamma ((n : ℂ) - 1 / 2)) := by
  have hcoeff : coeff n (bivSJPolyEGF ℂ) =
      ∑ m ∈ range (n / 2 + 1),
        ((m.factorial : ℂ)⁻¹) • coeff n ((bivPSOp ℂ (bivBigBOp ℂ) ^ m) (bivExpXY ℂ)) := by
    rw [coeff_bivSJPolyEGF, bivSJPoly_def, bivSJPolyWith, smul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← bivPSOp_pow, coeff_bivPSOp, coeff_bivExpXY, map_smul, smul_smul, smul_smul,
      mul_comm ((n.factorial : ℂ)⁻¹)]; rfl
  have hev := congrArg (MvPolynomial.aeval ![x, y]) hcoeff
  rw [coeff_bivSJPolyEGF, map_smul, map_sum, smul_eq_mul] at hev
  have hfac : ((n.factorial : ℂ)⁻¹) * MvPolynomial.aeval ![x, y] (bivSJPoly ℂ n) =
      ∑ m ∈ range (n / 2 + 1),
        ((m.factorial : ℂ)⁻¹) *
          MvPolynomial.aeval ![x, y] (coeff n ((bivPSOp ℂ (bivBigBOp ℂ) ^ m) (bivExpXY ℂ))) := by
    simpa [map_smul, smul_eq_mul] using hev
  have hev' := (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp hfac
  change MvPolynomial.aeval ![x, y] (bivSJPoly ℂ n) = _
  rw [hev', mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [bivBigBOp_pow_bivExpXY, coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
    coeff_bivPSOp, coeff_bivExpXY, map_smul, LinearMap.comp_apply, bivBProd_xy_pow, map_smul,
    mulYBOp_pow_apply, map_mul, map_smul, map_pow, map_pow, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, smul_eq_mul, inv_prod_two_mul_sub_one_eq_Gamma_div,
    show (m : ℂ) + ((n - 2 * m : ℕ) : ℂ) - 1 / 2 = ((n - m : ℕ) : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring,
    show 2 * (m : ℂ) + ((n - 2 * m : ℕ) : ℂ) - 1 / 2 = (n : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle]; push_cast; ring,
    show (-(y ^ 2 / 4)) ^ m = y ^ (2 * m) * (-(1 / 4 : ℂ)) ^ m by
      rw [pow_mul, ← mul_pow]; congr 1; ring]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero]

/-- Exponential generating function `\mathcal{G}(\lambda; x, y)` of `P_n(x, y)`
(Proposition 4, Eq. (64)). -/
def bivSJEGF (x y : ℂ) : PowerSeries ℂ := egfOfSeq fun n ↦ MvPolynomial.eval ![x, y] (bivSJPoly ℂ n)

theorem bivSJEGF_def (x y : ℂ) :
    bivSJEGF x y = egfOfSeq fun n ↦ MvPolynomial.eval ![x, y] (bivSJPoly ℂ n) := by rfl

@[simp] theorem coeff_bivSJEGF (x y : ℂ) (n : ℕ) :
    coeff n (bivSJEGF x y) = ((n.factorial : ℂ)⁻¹) * MvPolynomial.eval ![x, y] (bivSJPoly ℂ n) := by
  simp [bivSJEGF_def]

/-- Coefficientwise Gamma-ratio form of Proposition 4 (Eq. (65a)). -/
theorem coeff_bivSJEGF_eq_sum_Gamma (x y : ℂ) (k : ℕ) :
    coeff k (bivSJEGF x y) =
      ∑ m ∈ range (k / 2 + 1),
        (((k - 2 * m).factorial : ℂ)⁻¹ * (x * y) ^ (k - 2 * m)) *
          (((m.factorial : ℂ)⁻¹) * (-(y ^ 2 / 4)) ^ m *
            (Complex.Gamma ((m : ℂ) + ((k - 2 * m : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (2 * (m : ℂ) + ((k - 2 * m : ℕ) : ℂ) - 1 / 2))) := by
  rw [coeff_bivSJEGF, eval_bivSJPoly_eq_sum_Gamma, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ k := by rw [mem_range] at hm; omega
  rw [show (m : ℂ) + ((k - 2 * m : ℕ) : ℂ) - 1 / 2 = ((k - m : ℕ) : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring,
    show 2 * (m : ℂ) + ((k - 2 * m : ℕ) : ℂ) - 1 / 2 = (k : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle]; push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (k - 2 * m).factorial_ne_zero]

/-- Coefficientwise `_1F_2` form of Proposition 4 (Eq. (65b)). -/
theorem coeff_bivSJEGF_eq_sum_hypergeom (x y : ℂ) (k : ℕ) :
    coeff k (bivSJEGF x y) =
      ∑ m ∈ range (k / 2 + 1),
        (((k - 2 * m).factorial : ℂ)⁻¹ * (x * y) ^ (k - 2 * m)) *
          (hypergeomCoeff [((k - 2 * m : ℕ) : ℂ) - 1 / 2]
            [((k - 2 * m : ℕ) : ℂ) / 2 - 1 / 4, ((k - 2 * m : ℕ) : ℂ) / 2 + 1 / 4] m *
              (-(y ^ 2 / 16)) ^ m) := by
  rw [coeff_bivSJEGF_eq_sum_Gamma]
  refine sum_congr rfl fun m _ ↦ congrArg _ ?_
  rw [show (-(y ^ 2 / 4)) ^ m = (y ^ 2) ^ m * (-(1 / 4 : ℂ)) ^ m by rw [← mul_pow]; congr 1; ring,
    show (-(y ^ 2 / 16)) ^ m = (y ^ 2) ^ m * (-(1 / 16 : ℂ)) ^ m by rw [← mul_pow]; congr 1; ring,
    mul_left_comm ((m.factorial : ℂ)⁻¹), mul_assoc ((y ^ 2) ^ m),
    Gamma_div_eq_hypergeomCoeff_mul]; ring

private lemma tsum_coeff_of_vanish_ps {f : ℕ → PowerSeries ℂ}
    (hf : ∀ s k, k < s → coeff k (f s) = 0) (k : ℕ) :
    coeff k (∑' s, f s) = ∑ s ∈ range (k + 1), coeff k (f s) := by
  have hfin : ∀ m, ∀ s ∉ range (m + 1), coeff m (f s) = 0 := fun m s hs ↦
    hf s m (by rw [mem_range] at hs; omega)
  have hsum : Summable f := (WithPiTopology.summable_iff_summable_coeff ℂ).mpr fun m ↦
    summable_of_ne_finset_zero (s := range (m + 1)) (hfin m)
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff ℂ k),
    tsum_eq_sum (s := range (k + 1)) (hfin k)]

private lemma sum_even_shift_eq_sum_range (f : ℕ → ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ range (k + 1), (if 2 ∣ k - n then f n ((k - n) / 2) else 0) =
      ∑ m ∈ range (k / 2 + 1), f (k - 2 * m) m := by
  rw [← sum_filter]
  refine (sum_nbij (fun m ↦ k - 2 * m)
    (fun m hm ↦ by
      have := mem_range.mp hm; exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨m, by omega⟩⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have := mem_range.mp (mem_coe.mp hm₁); have := mem_range.mp (mem_coe.mp hm₂)
      dsimp only at h; omega)
    (fun n hn ↦ by
      rcases mem_filter.mp (mem_coe.mp hn) with ⟨hnr, ⟨m, hm⟩⟩
      have := mem_range.mp hnr
      exact ⟨m, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩)
    (fun m hm ↦ by have := mem_range.mp hm; rw [show (k - (k - 2 * m)) / 2 = m by omega])).symm

private lemma coeff_subst_C_mul_X_sq (f : PowerSeries ℂ) (d : ℂ) (r : ℕ) :
    coeff r (f.subst (C d * X ^ 2)) = if 2 ∣ r then d ^ (r / 2) * coeff (r / 2) f else 0 := by
  rw [show C d * X ^ 2 = (d • X : PowerSeries ℂ).subst (X ^ 2) by
      rw [subst_smul (HasSubst.X_pow (by decide)), subst_X (HasSubst.X_pow (by decide)),
        smul_eq_C_mul],
    ← subst_comp_subst_apply (HasSubst.smul_X' d) (HasSubst.X_pow (by decide)),
    ← rescale_eq_subst, coeff_subst_X_pow (by decide)]
  split_ifs <;> simp [coeff_rescale]

private lemma bivSJEGF_eq_tsum_of_inner (x y : ℂ) (G : ℕ → PowerSeries ℂ) (g : ℕ → ℕ → ℂ)
    (hcoef : ∀ k, coeff k (bivSJEGF x y) =
      ∑ m ∈ range (k / 2 + 1), (((k - 2 * m).factorial : ℂ)⁻¹ * (x * y) ^ (k - 2 * m)) *
        g (k - 2 * m) m)
    (hG : ∀ n r, coeff r (G n) = if 2 ∣ r then g n (r / 2) else 0) :
    bivSJEGF x y = ∑' n : ℕ, (C ((x * y) ^ n / (n.factorial : ℂ)) * X ^ n) * G n := by
  ext k
  rw [hcoef, tsum_coeff_of_vanish_ps (fun n r hr ↦ by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), mul_zero]),
    ← sum_even_shift_eq_sum_range fun n m ↦ (((n.factorial : ℂ)⁻¹ * (x * y) ^ n) * g n m)]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := by rw [mem_range] at hn; omega
  conv_rhs => rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h ↦ (h hnk).elim, hG]
  split_ifs <;> ring

/-- Proposition 4, first identity (Eq. (65a)) in `PowerSeries ℂ`. -/
theorem bivSJEGF_eq_tsum_Gamma (x y : ℂ) :
    bivSJEGF x y =
      ∑' n : ℕ, (C ((x * y) ^ n / (n.factorial : ℂ)) * X ^ n) *
        ∑' m : ℕ, C (((m.factorial : ℂ)⁻¹) * (-(y ^ 2 / 4)) ^ m *
          (Complex.Gamma ((m : ℂ) + (n : ℂ) - 1 / 2) /
            Complex.Gamma (2 * (m : ℂ) + (n : ℂ) - 1 / 2))) * X ^ (2 * m) := by
  refine bivSJEGF_eq_tsum_of_inner x y _
    (fun n m ↦ ((m.factorial : ℂ)⁻¹) * (-(y ^ 2 / 4)) ^ m *
      (Complex.Gamma ((m : ℂ) + (n : ℂ) - 1 / 2) /
        Complex.Gamma (2 * (m : ℂ) + (n : ℂ) - 1 / 2)))
    (coeff_bivSJEGF_eq_sum_Gamma x y) fun n r ↦ ?_
  rw [tsum_coeff_of_vanish_ps (fun m j hj ↦ by
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)])]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hdvd
  · rw [sum_eq_single (r / 2) (fun m _ hne ↦ ite_eq_right_iff.mpr (by omega))
      (fun hnot ↦ (hnot (mem_range.mpr (by omega))).elim),
      ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
  · exact sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ (hdvd ⟨m, by omega⟩).elim

/-- Proposition 4, second (`_1F_2`) identity (Eq. (65b)) in `PowerSeries ℂ`. -/
theorem bivSJEGF_eq_tsum_hypergeom (x y : ℂ) :
    bivSJEGF x y =
      ∑' n : ℕ, (C ((x * y) ^ n / (n.factorial : ℂ)) * X ^ n) *
        (hypergeomSeries [(n : ℂ) - 1 / 2] [(n : ℂ) / 2 - 1 / 4, (n : ℂ) / 2 + 1 / 4]).subst
          (C (-(y ^ 2 / 16)) * X ^ 2) :=
  bivSJEGF_eq_tsum_of_inner x y _
    (fun n m ↦ hypergeomCoeff [(n : ℂ) - 1 / 2] [(n : ℂ) / 2 - 1 / 4, (n : ℂ) / 2 + 1 / 4] m *
      (-(y ^ 2 / 16)) ^ m)
    (coeff_bivSJEGF_eq_sum_hypergeom x y) fun n r ↦ by
      rw [coeff_subst_C_mul_X_sq, coeff_hypergeomSeries]; split_ifs <;> ring

end ComplexSJEGF

end Papers.arxiv_1810_09793
