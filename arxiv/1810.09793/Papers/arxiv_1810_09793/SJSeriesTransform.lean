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

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import Papers.arxiv_1810_09793.EulerNormalOrdering
public import Papers.arxiv_1810_09793.BivariateSJEGF
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Series Transform Techniques, Theorem 1, and Table A1

Section 5.3 (Eq. (67), Theorem 1 / Eqs. (72)–(73)) and Appendix A Table A1
of *Operational Methods in the Study of Sobolev-Jacobi Polynomials*
(`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved under standard Lean axioms.

## Main declarations

- `umbralEval_uVar_mul_vVar`, `inUmbralDomain_sum_uVar_vVar`: umbral evaluation and domain
  admissibility helpers for sums of `(uVar, vVar)` monomials.
- `bivSJUmbralSeries`, `bivSJUmbralSeries_eq_mul_exp`, `coeff_bivSJUmbralSeries`,
  `inUmbralPSDomain_bivSJUmbralSeries`, `bivSJEGF_eq_umbralEvalPS`: bivariate umbral transform
  (Eq. (67)).
- `sjEGF`, `sjEGF_eq_egfOfSeq`, `coeff_sjEGF`, `sjHermiteUmbralPoly`,
  `sjHermiteUmbralSeries`, `sjEGF_eq_umbralEvalPS`, `eval_sjPolyMM_zero_eq_umbralEval`,
  `sjOpUmbralPoly`, `umbralEvalPoly`, `sjOpUmbralPoly_eq_bivHermitePoly`,
  `sjPolyMM_zero_eq_umbralEval_poly`, `sjPolyMM_zero_eq_sum_Gamma`: Theorem 1
  (Eqs. (72)–(73)) and Gamma-ratio closed form of `\tilde{P}_n^{(-1,-1)}(X)`.
- `sjPolyMM_zero_table1`: explicit Table A1 polynomials for `n = 0, ..., 10`.

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.3 and Appendix A Table A1.
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open Finset
open scoped BigOperators

/-! ### Section 5.3: Series Transform Techniques and Theorem 1 -/

section SeriesTransformAndSJP
open PowerSeries

local notation "UmbralUV" => AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)

private lemma uv_mul (a b c d : ℂ) :
    (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () a * vVar () b) * (uVar () c * vVar () d) =
      uVar () (a + c) * vVar () (b + d) := by
  calc _ = (uVar () a * uVar () c) * (vVar () b * vVar () d) := by ring
    _ = _ := by rw [uVar_mul_uVar, vVar_mul_vVar]

private lemma eq_of_deriv_eq_mul_alg {A : Type*} [CommRing A] [Algebra ℂ A]
    {F G H : PowerSeries A} (hF : derivative F = F * H)
    (hG : derivative G = G * H) (h0 : F.constantCoeff = G.constantCoeff) : F = G := by
  ext n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ m =>
      have hdm : coeff m (derivative F) = coeff m (derivative G) := by
        rw [hF, hG, coeff_mul, coeff_mul]
        exact sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal] at hp; rw [ih p.1 (by omega)]
      rw [coeff_derivative, coeff_derivative] at hdm
      have hcancel : ∀ x : A, (((m : ℂ) + 1)⁻¹) • (x * ((m : A) + 1)) = x := fun x ↦ by
        rw [mul_comm, show ((m : A) + 1) * x = ((m : ℂ) + 1) • x by
          rw [Algebra.smul_def, map_add, map_natCast, map_one], smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), one_smul]
      simpa [hcancel] using congrArg (fun x : A ↦ (((m : ℂ) + 1)⁻¹) • x) hdm

private lemma hasSubst_quad {A : Type*} [CommRing A] (a b : A) :
    HasSubst (C a * X + C b * X ^ 2) :=
  HasSubst.of_constantCoeff_zero' (by simp [map_add, map_mul, map_pow])

private lemma deriv_exp_subst_quad {A : Type*} [CommRing A] [Algebra ℚ A] (a b : A) :
    derivative ((exp A).subst (C a * X + C b * X ^ 2)) =
      (exp A).subst (C a * X + C b * X ^ 2) * (C a + 2 * C b * X) := by
  rw [derivative_subst (hasSubst_quad a b), derivative_exp, map_add,
    derivative.leibniz, derivative.leibniz, derivative_C, derivative_C, derivative_X,
    derivative_pow, derivative_X]
  simp only [smul_eq_mul, mul_one, Nat.cast_ofNat]; ring

private lemma hermitePS_eq_exp_subst {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    (a b : A) :
    PowerSeries.mk (fun n ↦ ((n.factorial : ℂ)⁻¹) • bivHermite n a b) =
      (exp A).subst (C a * X + C b * X ^ 2) := by
  set F : PowerSeries A := PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) • bivHermite n a b
  have hF : derivative F = F * (C a + 2 * C b * X) := by
    ext n
    have hrec := congrArg (Polynomial.eval a) (bivHermitePoly_succ n b)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      bivHermitePoly_eval, derivative_bivHermitePoly, nsmul_eq_mul, Polynomial.eval_natCast] at hrec
    conv_rhs =>
      rw [mul_add, map_add, mul_comm F (C a), coeff_C_mul,
        show F * (2 * C b * X) = C (2 * b) * (X * F) by rw [map_mul, map_ofNat]; ring, coeff_C_mul]
    rw [coeff_derivative]
    cases n with
    | zero => simp [F, coeff_zero_X_mul]
    | succ m =>
      rw [Nat.add_sub_cancel] at hrec; rw [coeff_succ_X_mul]
      simp only [F, coeff_mk, hrec, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [show (((m + 1 : ℕ) : A) + 1) = (((m + 2 : ℕ) : A)) by push_cast; ring,
        mul_comm _ (((m + 2 : ℕ) : A)), ← map_natCast (algebraMap ℂ A), ← Algebra.smul_def,
        smul_smul,
        show ((m + 2 : ℕ) : ℂ) * (((m + 2 : ℕ) * ((m + 1) * m.factorial) : ℕ) : ℂ)⁻¹ =
          (((m + 1) * m.factorial : ℕ) : ℂ)⁻¹ by push_cast; field_simp [hm2, hm1, hmf],
        smul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      congr 1
      rw [show (2 * b) * (((m + 1 : ℕ) : A) * bivHermite m a b) =
          (((m + 1 : ℕ) : ℂ)) • ((2 * b) * bivHermite m a b) by
        rw [Algebra.smul_def, map_natCast]; ring, smul_smul]
      congr 1; push_cast; field_simp [hm1, hmf]
  refine eq_of_deriv_eq_mul_alg hF (deriv_exp_subst_quad a b) ?_
  rw [← coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by
      simp only [← constantCoeff_eq, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]),
    constantCoeff_exp]
  simp only [F, coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, bivHermite_zero,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma hasSubst_C_mul_X {A : Type*} [CommRing A] (a : A) : HasSubst (C a * X) :=
  HasSubst.of_constantCoeff_zero' (by
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero])

private lemma hasSubst_C_mul_X_sq {A : Type*} [CommRing A] (b : A) : HasSubst (C b * X ^ 2) :=
  HasSubst.of_constantCoeff_zero' (by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_pow two_ne_zero, mul_zero])

private lemma exp_subst_add_sq_eq_mul {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    (a b : A) :
    (exp A).subst (C a * X + C b * X ^ 2) =
      rescale a (exp A) * (exp A).subst (C b * X ^ 2) := by
  refine eq_of_deriv_eq_mul_alg (deriv_exp_subst_quad a b) ?_ ?_
  · rw [rescale_eq_subst, show a • X = C a * X from smul_eq_C_mul .., derivative.leibniz,
      derivative_subst (hasSubst_C_mul_X_sq b), derivative_subst (hasSubst_C_mul_X a),
      derivative_exp, derivative.leibniz, derivative.leibniz, derivative_C, derivative_C,
      derivative_X, derivative_pow, derivative_X]
    simp only [smul_eq_mul, mul_one, Nat.cast_ofNat]; ring
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (rescale a (exp A)), coeff_rescale, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, one_mul, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero
        (by simp [← constantCoeff_eq, map_add, map_mul, map_pow]),
      constantCoeff_exp]
    conv_rhs =>
      rw [constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero
          (by simp [← constantCoeff_eq, map_mul, map_pow]),
        constantCoeff_exp]

/-- Umbral evaluation of a bivariate monomial `u^α v^β` with nonzero exponents. -/
theorem umbralEval_uVar_mul_vVar {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () α * vVar () β) =
      Complex.Gamma α / Complex.Gamma β := by
  have hdisj : Disjoint (Finsupp.single (Sum.inl () : Unit ⊕ Unit ⊕ Empty) α).support
      (Finsupp.single (Sum.inr (Sum.inl ())) β).support :=
    disjoint_left.mpr fun c h1 h2 ↦ Sum.inl_ne_inr
      ((mem_singleton.mp (Finsupp.support_single_subset h1)).symm.trans
        (mem_singleton.mp (Finsupp.support_single_subset h2)))
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v, ite_eq_right_iff.mpr fun h ↦ (hα h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hβ h).elim, div_eq_mul_inv]

/-- Domain admissibility for finite linear combinations of `(uVar () α, vVar () β)` monomials. -/
theorem inUmbralDomain_sum_uVar_vVar {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (α β : ι → ℂ) (hα : ∀ i ∈ s, IsNotNonposInt (α i)) :
    InUmbralDomain (∑ i ∈ s, c i • (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (α i) *
      vVar () (β i))) := by
  rw [inUmbralDomain_iff]; intro γ hγ
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum] at hγ
  have hsum : (∑ i ∈ s, (c i • (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (α i) *
      vVar () (β i))).coeff) γ = ∑ i ∈ s, (c i • (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) ()
      (α i) * vVar () (β i))).coeff γ := map_sum (Finsupp.applyAddHom γ) _ s
  rw [hsum] at hγ
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hγ
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hne
  have hmem := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, genMonomial_def,
    AddMonoidAlgebra.coeff_single] at hmem
  have hγeq := mem_singleton.mp (Finsupp.support_single_subset hmem)
  subst hγeq; rw [isAdmissibleExp_iff]; intro u _; cases u; simpa using hα i hi

/-- Bivariate umbral generating series
`\frac{1}{\sqrt{uv}} e^{\lambda (uvxy) + \lambda^2 (-uv^2 y^2 / 4)}` (Eq. (67)). -/
def bivSJUmbralSeries (x y : ℂ) : PowerSeries UmbralUV :=
  C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
    (exp UmbralUV).subst
      (C ((x * y) • (uVar () 1 * vVar () 1)) * X +
        C ((-(y ^ 2 / 4)) • (uVar () 1 * vVar () 2)) * X ^ 2)

/-- Product-of-exponentials factorization of `bivSJUmbralSeries`. -/
theorem bivSJUmbralSeries_eq_mul_exp (x y : ℂ) :
    bivSJUmbralSeries x y =
      C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
        (rescale ((x * y) • (uVar () 1 * vVar () 1)) (exp UmbralUV) *
          (exp UmbralUV).subst (C ((-(y ^ 2 / 4)) • (uVar () 1 * vVar () 2)) * X ^ 2)) := by
  rw [bivSJUmbralSeries, exp_subst_add_sq_eq_mul]

/-- Explicit coefficient expansion of `bivSJUmbralSeries`. -/
theorem coeff_bivSJUmbralSeries (x y : ℂ) (r : ℕ) :
    coeff r (bivSJUmbralSeries x y) =
      ∑ m ∈ range (r / 2 + 1),
        ((((r - 2 * m).factorial : ℂ)⁻¹ * (x * y) ^ (r - 2 * m)) *
          (((m.factorial : ℂ)⁻¹) * (-(y ^ 2 / 4)) ^ m)) •
          (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (((r - m : ℕ) : ℂ) - 1 / 2) *
            vVar () ((r : ℂ) - 1 / 2)) := by
  rw [bivSJUmbralSeries, ← hermitePS_eq_exp_subst, coeff_C_mul, coeff_mk,
    bivHermite_eq_sum_matchingCoeff, smul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ r := by rw [mem_range] at hm; omega
  rw [show (hermiteMatchingCoeff r m : UmbralUV) = (hermiteMatchingCoeff r m : ℂ) • 1 by
      rw [Algebra.smul_def, map_natCast, mul_one],
    smul_pow, smul_pow, mul_pow (uVar () 1), mul_pow (uVar () 1), uVar_pow, vVar_pow, uVar_pow,
    vVar_pow]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul]
  rw [uv_mul, uv_mul, show -(1 / 2 : ℂ) + (((r - 2 * m : ℕ) : ℂ) + (m : ℂ)) =
      ((r - m : ℕ) : ℂ) - 1 / 2 by rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring,
    show -(1 / 2 : ℂ) + (((r - 2 * m : ℕ) : ℂ) + (m : ℂ) * 2) = (r : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle]; push_cast; ring]
  congr 1; rw [hermiteMatchingCoeff_cast hle]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (r - 2 * m).factorial_ne_zero]

/-- Admissibility of `bivSJUmbralSeries` in `InUmbralPSDomain` (Eq. (10)). -/
theorem inUmbralPSDomain_bivSJUmbralSeries (x y : ℂ) :
    InUmbralPSDomain (bivSJUmbralSeries x y) := by
  rw [inUmbralPSDomain_iff]; intro r; rw [coeff_bivSJUmbralSeries]
  exact inUmbralDomain_sum_uVar_vVar _ _ _ _ fun m _ ↦ by
    simpa using isNotNonposInt_sub_half ((r - m : ℕ) : ℤ)

/-- Bivariate umbral transform (Eq. (67)):
`\mathcal{G}(\lambda; x, y) =`
`\hat{\mathbb{I}}((uv)^{-1/2} e^{\lambda uvxy - \lambda^2 uv^2 y^2/4})`. -/
theorem bivSJEGF_eq_umbralEvalPS (x y : ℂ) :
    bivSJEGF x y = umbralEvalPS (bivSJUmbralSeries x y) := by
  ext r
  rw [coeff_umbralEvalPS, coeff_bivSJUmbralSeries, map_sum, coeff_bivSJEGF_eq_sum_Gamma]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ r := by rw [mem_range] at hm; omega
  rw [map_smul, smul_eq_mul, umbralEval_uVar_mul_vVar
    (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_sub_half ((r - m : ℕ) : ℤ)))
    (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_sub_half (r : ℤ))),
    show (m : ℂ) + ((r - 2 * m : ℕ) : ℂ) - 1 / 2 = ((r - m : ℕ) : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]; push_cast; ring,
    show 2 * (m : ℂ) + ((r - 2 * m : ℕ) : ℂ) - 1 / 2 = (r : ℂ) - 1 / 2 by
      rw [Nat.cast_sub hle]; push_cast; ring]; ring

/-- Exponential generating function `\mathcal{G}(\lambda; x) = \mathcal{G}(\lambda; x, 1)` of
`\tilde{P}_n^{(-1,-1)}(x)`. -/
def sjEGF (x : ℂ) : PowerSeries ℂ := bivSJEGF x 1

theorem sjEGF_def (x : ℂ) : sjEGF x = bivSJEGF x 1 := by rfl

theorem sjEGF_eq_egfOfSeq (x : ℂ) : sjEGF x = egfOfSeq fun n ↦ (sjPolyMM ℂ 0 n).eval x := by
  ext n; simp [sjEGF_def, eval_bivSJPoly_y_one]

@[simp] theorem coeff_sjEGF (x : ℂ) (n : ℕ) :
    coeff n (sjEGF x) = ((n.factorial : ℂ)⁻¹) * (sjPolyMM ℂ 0 n).eval x := by
  simp [sjEGF_eq_egfOfSeq]

/-- Umbral Hermite polynomial `(uv)^{n - 1/2} H_n(x, -1/(4u))` (Theorem 1, Eq. (73)). -/
def sjHermiteUmbralPoly (n : ℕ) (x : ℂ) : UmbralUV :=
  (uVar () ((n : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) *
    bivHermite n (x • (1 : UmbralUV)) ((-(1 / 4 : ℂ)) • uVar () (-1))

theorem sjHermiteUmbralPoly_def (n : ℕ) (x : ℂ) :
    sjHermiteUmbralPoly n x =
      (uVar () ((n : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) *
        bivHermite n (x • (1 : UmbralUV)) ((-(1 / 4 : ℂ)) • uVar () (-1)) := by rfl

/-- Explicit monomial expansion of `sjHermiteUmbralPoly n x`. -/
theorem sjHermiteUmbralPoly_eq_sum (n : ℕ) (x : ℂ) :
    sjHermiteUmbralPoly n x =
      ∑ m ∈ range (n / 2 + 1),
        ((hermiteMatchingCoeff n m : ℂ) * x ^ (n - 2 * m) * (-(1 / 4 : ℂ)) ^ m) •
          (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (((n - m : ℕ) : ℂ) - 1 / 2) *
            vVar () ((n : ℂ) - 1 / 2)) := by
  rw [sjHermiteUmbralPoly_def, bivHermite_eq_sum_matchingCoeff, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [show (hermiteMatchingCoeff n m : UmbralUV) = (hermiteMatchingCoeff n m : ℂ) • 1 by
      rw [Algebra.smul_def, map_natCast, mul_one], smul_pow, smul_pow, one_pow, uVar_pow]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
  rw [show (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((n : ℂ) - 1 / 2) *
        vVar () ((n : ℂ) - 1 / 2)) * uVar () ((m : ℂ) * (-1)) =
      uVar () (((n - m : ℕ) : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2) by
    rw [mul_right_comm, uVar_mul_uVar, show (n : ℂ) - 1 / 2 + (m : ℂ) * (-1) =
      ((n - m : ℕ) : ℂ) - 1 / 2 by rw [Nat.cast_sub (by omega)]; ring]]
  congr 1; ring

/-- Umbral Hermite series `\frac{1}{\sqrt{uv}} \mathcal{H}(\lambda uv; x, -1/(4u))`
(Theorem 1, Eq. (72)). -/
def sjHermiteUmbralSeries (x : ℂ) : PowerSeries UmbralUV :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) • sjHermiteUmbralPoly n x

@[simp] theorem coeff_sjHermiteUmbralSeries (x : ℂ) (n : ℕ) :
    coeff n (sjHermiteUmbralSeries x) = ((n.factorial : ℂ)⁻¹) • sjHermiteUmbralPoly n x := by
  simp [sjHermiteUmbralSeries]

/-- Identification `sjHermiteUmbralSeries x = bivSJUmbralSeries x 1` (Eq. (72)). -/
theorem sjHermiteUmbralSeries_eq_bivSJUmbralSeries (x : ℂ) :
    sjHermiteUmbralSeries x = bivSJUmbralSeries x 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_sjHermiteUmbralSeries, sjHermiteUmbralPoly_eq_sum, smul_sum, coeff_bivSJUmbralSeries]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [smul_smul, mul_one, one_pow, hermiteMatchingCoeff_cast hle]; congr 1
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero]

/-- Exponential form `\frac{1}{\sqrt{uv}} e^{(\lambda uv) x + (\lambda uv)^2 (-1/(4u))}`
(Eq. (72)). -/
theorem sjHermiteUmbralSeries_eq_exp (x : ℂ) :
    sjHermiteUmbralSeries x =
      C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
        (exp UmbralUV).subst
          (C (x • (uVar () 1 * vVar () 1)) * X +
            C (((-(1 / 4 : ℂ)) • uVar () (-1)) * (uVar () 1 * vVar () 1) ^ 2) * X ^ 2) := by
  rw [sjHermiteUmbralSeries_eq_bivSJUmbralSeries, bivSJUmbralSeries, mul_one,
    show ((-(1 / 4 : ℂ)) • uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (-1)) *
        (uVar () 1 * vVar () 1) ^ 2 = (-(1 ^ 2 / 4 : ℂ)) • (uVar () 1 * vVar () 2) by
      rw [one_pow, mul_pow, uVar_pow, vVar_pow, Algebra.smul_mul_assoc, ← mul_assoc, uVar_mul_uVar]
      congr 1; congr 1 <;> congr 1 <;> norm_num]

theorem inUmbralDomain_sjHermiteUmbralPoly (n : ℕ) (x : ℂ) :
    InUmbralDomain (sjHermiteUmbralPoly n x) := by
  rw [sjHermiteUmbralPoly_eq_sum]
  exact inUmbralDomain_sum_uVar_vVar _ _ _ _ fun m _ ↦ by
    simpa using isNotNonposInt_sub_half ((n - m : ℕ) : ℤ)

theorem inUmbralPSDomain_sjHermiteUmbralSeries (x : ℂ) :
    InUmbralPSDomain (sjHermiteUmbralSeries x) := by
  rw [sjHermiteUmbralSeries_eq_bivSJUmbralSeries]; exact inUmbralPSDomain_bivSJUmbralSeries x 1

/-- Theorem 1 (Eq. (72)):
`\mathcal{G}(\lambda; x) = \hat{\mathbb{I}}((uv)^{-1/2} \mathcal{H}(\lambda uv; x, -1/(4u)))`. -/
theorem sjEGF_eq_umbralEvalPS (x : ℂ) : sjEGF x = umbralEvalPS (sjHermiteUmbralSeries x) := by
  rw [sjEGF_def, bivSJEGF_eq_umbralEvalPS, sjHermiteUmbralSeries_eq_bivSJUmbralSeries]

/-- Theorem 1 (Eq. (73), first equality):
`\tilde{P}_n^{(-1,-1)}(x) = \hat{\mathbb{I}}((uv)^{n - 1/2} H_n(x, -1/(4u)))`. -/
theorem eval_sjPolyMM_zero_eq_umbralEval (n : ℕ) (x : ℂ) :
    (sjPolyMM ℂ 0 n).eval x = umbralEval (sjHermiteUmbralPoly n x) := by
  have h := congrArg (coeff n) (sjEGF_eq_umbralEvalPS x)
  rw [coeff_sjEGF, coeff_umbralEvalPS, coeff_sjHermiteUmbralSeries, map_smul, smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) h

/-- Operational Hermite umbral polynomial
`\frac{1}{\sqrt{uv}} e^{-\frac{1}{4u}\partial_x^2} (x u v)^n` (Eq. (73)). -/
def sjOpUmbralPoly (n : ℕ) : Polynomial UmbralUV :=
  Polynomial.C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
    ∑ m ∈ range (n / 2 + 1),
      Polynomial.C ((((m.factorial : ℂ)⁻¹) * (-(1 / 4 : ℂ)) ^ m) • uVar () (-(m : ℂ))) *
        (Polynomial.derivative^[2 * m]
          ((Polynomial.C (uVar () 1 * vVar () 1) * Polynomial.X) ^ n))

private lemma coeff_mapLinearPolySum {A : Type*} [CommRing A] [Algebra ℂ A] (f : A →ₗ[ℂ] ℂ)
    (P : Polynomial A) (k : ℕ) :
    (P.sum fun j c ↦ Polynomial.monomial j (f c)).coeff k = f (P.coeff k) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [sum_eq_single k] <;> simp +contextual [Polynomial.coeff_monomial, hk]
  · rw [sum_eq_zero, Polynomial.mem_support_iff.not.mp hk |> not_not.mp, map_zero]
    exact fun j hj ↦ by simp [Polynomial.coeff_monomial, show j ≠ k from fun h ↦ hk (h ▸ hj)]

private def mapLinearPoly {A : Type*} [CommRing A] [Algebra ℂ A] (f : A →ₗ[ℂ] ℂ) :
    Polynomial A →ₗ[ℂ] Polynomial ℂ where
  toFun P := P.sum fun k c ↦ Polynomial.monomial k (f c)
  map_add' _ _ := by
    ext k
    rw [Polynomial.coeff_add, coeff_mapLinearPolySum, coeff_mapLinearPolySum,
      coeff_mapLinearPolySum, Polynomial.coeff_add, map_add]
  map_smul' _ _ := by
    ext k
    dsimp only [RingHom.id_apply]
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, coeff_mapLinearPolySum,
      coeff_mapLinearPolySum, AddMonoidAlgebra.coeff_smul_apply, map_smul, smul_eq_mul]

private lemma eval_mapLinearPoly {A : Type*} [CommRing A] [Algebra ℂ A] (f : A →ₗ[ℂ] ℂ)
    (P : Polynomial A) (x : ℂ) : (mapLinearPoly f P).eval x = f (P.eval (x • 1)) := by
  refine Polynomial.induction_on' P (fun _ _ hp hq ↦ by simp [hp, hq]) (fun k a ↦ by
    have hmon : mapLinearPoly f (Polynomial.monomial k a) = Polynomial.monomial k (f a) := by
      ext j
      rw [mapLinearPoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_mapLinearPolySum,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    rw [hmon, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_pow, one_pow, Algebra.mul_smul_comm, mul_one, map_smul, smul_eq_mul]; ring)

/-- Coefficientwise evaluation of `umbralEval` on polynomials with umbral coefficients. -/
def umbralEvalPoly : Polynomial UmbralUV →ₗ[ℂ] Polynomial ℂ := mapLinearPoly umbralEval

@[simp] theorem coeff_umbralEvalPoly (P : Polynomial UmbralUV) (k : ℕ) :
    (umbralEvalPoly P).coeff k = umbralEval (P.coeff k) := coeff_mapLinearPolySum umbralEval P k

private lemma eval_sjOpUmbralPoly (n : ℕ) (x : ℂ) :
    (sjOpUmbralPoly n).eval (x • 1) = sjHermiteUmbralPoly n x := by
  rw [sjOpUmbralPoly, sjHermiteUmbralPoly_eq_sum, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  have hcomm : ∀ k (c : UmbralUV) (p : Polynomial UmbralUV),
      Polynomial.derivative^[k] (Polynomial.C c * p) =
        Polynomial.C c * Polynomial.derivative^[k] p := fun k c p ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']
  rw [mul_pow, ← map_pow, hcomm, ← derivOp_pow_apply, derivOp_pow_X_pow, Polynomial.smul_eq_C_mul]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, smul_pow, one_pow, mul_pow, uVar_pow, vVar_pow]
  rw [show (n.descFactorial (2 * m) : UmbralUV) = (n.descFactorial (2 * m) : ℂ) • 1 by
    rw [Algebra.smul_def, map_natCast, mul_one]]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul]
  rw [← mul_assoc (uVar () (-(m : ℂ))), uVar_mul_uVar, uv_mul,
    show -(1 / 2 : ℂ) + (-(m : ℂ) + (n : ℂ)) = ((n - m : ℕ) : ℂ) - 1 / 2 by
      rw [Nat.cast_sub (by omega)]; ring,
    show -(1 / 2 : ℂ) + (n : ℂ) = (n : ℂ) - 1 / 2 by ring, hermiteMatchingCoeff_eq_desc hle]
  congr 1; ring

/-- Identification of `sjOpUmbralPoly n` with `(uv)^{n-1/2} H_n(X, -1/(4u))` (Eq. (73)). -/
theorem sjOpUmbralPoly_eq_bivHermitePoly (n : ℕ) :
    sjOpUmbralPoly n =
      Polynomial.C (uVar () ((n : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) *
        bivHermitePoly n ((-(1 / 4 : ℂ)) • uVar () (-1)) := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦
    AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun γ ↦ ?_
  let proj : UmbralUV →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ P.coeff γ
      map_add' := fun P Q ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun _ _ ↦ by simp }
  have hpoly : mapLinearPoly proj (sjOpUmbralPoly n) =
      mapLinearPoly proj (Polynomial.C (uVar () ((n : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) *
        bivHermitePoly n ((-(1 / 4 : ℂ)) • uVar () (-1))) :=
    Polynomial.funext fun x ↦ by
      rw [eval_mapLinearPoly, eval_mapLinearPoly, eval_sjOpUmbralPoly, Polynomial.eval_mul,
        Polynomial.eval_C, bivHermitePoly_eval, sjHermiteUmbralPoly_def]
  have hk := congrArg (fun P : Polynomial ℂ ↦ P.coeff k) hpoly
  rwa [mapLinearPoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_mapLinearPolySum,
    coeff_mapLinearPolySum] at hk

/-- Polynomial-level form of Eq. (73), including both the Hermite and operational
`e^{-\frac{1}{4u}\partial_x^2}(x u v)^n` representations. -/
theorem sjPolyMM_zero_eq_umbralEval_poly (n : ℕ) :
    sjPolyMM ℂ 0 n = umbralEvalPoly (sjOpUmbralPoly n) ∧
      umbralEvalPoly (sjOpUmbralPoly n) =
        umbralEvalPoly (Polynomial.C (uVar () ((n : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) *
          bivHermitePoly n ((-(1 / 4 : ℂ)) • uVar () (-1))) := by
  refine ⟨Polynomial.funext fun x ↦ ?_, by rw [sjOpUmbralPoly_eq_bivHermitePoly]⟩
  rw [umbralEvalPoly, eval_mapLinearPoly, eval_sjOpUmbralPoly, eval_sjPolyMM_zero_eq_umbralEval]

/-- Gamma-ratio closed form of `\tilde{P}_n^{(-1,-1)}(X)` over `ℂ`. -/
theorem sjPolyMM_zero_eq_sum_Gamma (n : ℕ) :
    sjPolyMM ℂ 0 n = ∑ m ∈ range (n / 2 + 1),
      Polynomial.C ((hermiteMatchingCoeff n m : ℂ) * (-(1 / 4 : ℂ)) ^ m *
        (Complex.Gamma ((n - m : ℕ) - 1 / 2) / Complex.Gamma ((n : ℂ) - 1 / 2))) *
        Polynomial.X ^ (n - 2 * m) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_sjPolyMM_zero_eq_umbralEval, sjHermiteUmbralPoly_eq_sum, map_sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, umbralEval_uVar_mul_vVar
    (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_sub_half ((n - m : ℕ) : ℤ)))
    (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_sub_half (n : ℤ))),
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; ring

end SeriesTransformAndSJP

section TableOne
open Polynomial

/-- Table A1: explicit polynomials `\tilde{P}_n^{(-1,-1)}(X)` for `n = 0, ..., 10`
over any characteristic-zero field `K`. -/
theorem sjPolyMM_zero_table1 (K : Type*) [Field K] [CharZero K] :
    sjPolyMM K 0 0 = 1 ∧ sjPolyMM K 0 1 = X ∧
    sjPolyMM K 0 2 = X ^ 2 - 1 ∧ sjPolyMM K 0 3 = X ^ 3 - X ∧
    sjPolyMM K 0 4 = X ^ 4 - C (6 / 5 : K) * X ^ 2 + C (1 / 5 : K) ∧
    sjPolyMM K 0 5 = X ^ 5 - C (10 / 7 : K) * X ^ 3 + C (3 / 7 : K) * X ∧
    sjPolyMM K 0 6 = X ^ 6 - C (5 / 3 : K) * X ^ 4 + C (5 / 7 : K) * X ^ 2 - C (1 / 21 : K) ∧
    sjPolyMM K 0 7 = X ^ 7 - C (21 / 11 : K) * X ^ 5 + C (35 / 33 : K) * X ^ 3 -
      C (5 / 33 : K) * X ∧
    sjPolyMM K 0 8 = X ^ 8 - C (28 / 13 : K) * X ^ 6 + C (210 / 143 : K) * X ^ 4 -
      C (140 / 429 : K) * X ^ 2 + C (5 / 429 : K) ∧
    sjPolyMM K 0 9 = X ^ 9 - C (12 / 5 : K) * X ^ 7 + C (126 / 65 : K) * X ^ 5 -
      C (84 / 143 : K) * X ^ 3 + C (7 / 143 : K) * X ∧
    sjPolyMM K 0 10 = X ^ 10 - C (45 / 17 : K) * X ^ 8 + C (42 / 17 : K) * X ^ 6 -
      C (210 / 221 : K) * X ^ 4 + C (315 / 2431 : K) * X ^ 2 - C (7 / 2431 : K) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [sjPolyMM_zero_eq_sum, sum_congr rfl fun m hm ↦ by
      rw [hermiteMatchingCoeff_of_le (by rw [mem_range] at hm; omega)]]
    simp only [sum_range_succ, range_zero, sum_empty, prod_range_succ, prod_empty, zero_add]
    norm_num [Nat.factorial]; ring

end TableOne

end Papers.arxiv_1810_09793
