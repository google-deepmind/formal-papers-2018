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

public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary

/-!
# Euler Operators, Normal Ordering, and Exponential Formula (Section 5.1)

Section 5.1 of *Operational Methods in the Study of Sobolev-Jacobi
Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`).

## Main declarations

- `eulerFunOp`, `eulerFunOp_comp_mulX_deriv`, `mulX_deriv_comp_eulerFunOp`: diagonal functional
  calculus `f(\hat{D}_x)` and Euler normal ordering (Lemma 2, Eqs. (60a)–(60b)).
- `eulerShiftInvOp`, `eulerProdInvOp`, `nonDiagOp_neg_one_neg_one`, `sjExpPolyWith`,
  `eulerProdInvOp_deriv_sq_pow_X_pow`, `sjExpPolyWith_indep_completion`, `sjExpPolyWith_eq_sum`,
  `sjExpPolyWith_eq_sjPolyMM_zero`, `sjExpPolyWith_eq_gpJacobiPoly`, `sjPolyMM_zero_eq_sum`:
  exponential formula (Proposition 3, Eq. (61)) for `\tilde{P}_n^{(-1,-1)}(x)`.

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.1 (Lemma 2 / Eqs. (60a)–(60b), Prop. 3 / Eq. (61)).
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open Finset Polynomial
open scoped BigOperators

/-! ### Section 5.1: Euler Operators and Normal-Ordering Identities (Lemma 2) -/

section EulerNormalOrdering

/-- Factorization of even descending factorials `n.descFactorial (2 * (m + 1))`. -/
theorem descFactorial_two_mul_succ (n m : ℕ) :
    n.descFactorial (2 * (m + 1)) =
      n.descFactorial (2 * m) * (n - 2 * m).descFactorial 2 := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_one, Nat.sub_sub]; ring

/-- Expression of `hermiteMatchingCoeff n m` via `n.descFactorial (2 * m)`. -/
theorem hermiteMatchingCoeff_eq_desc {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hle : 2 * m ≤ n) :
    (hermiteMatchingCoeff n m : K) = (m.factorial : K)⁻¹ * (n.descFactorial (2 * m) : K) := by
  have hdesc : (n.factorial : K) =
      ((n - 2 * m).factorial : K) * (n.descFactorial (2 * m) : K) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hle).symm
  rw [hermiteMatchingCoeff_cast hle, hdesc]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero]

private lemma coeff_diagPolySum {K : Type*} [CommRing K] (w : ℕ → K) (p : K[X]) (j : ℕ) :
    (p.sum fun k c ↦ monomial k (w k * c)).coeff j = w j * p.coeff j := by
  rw [Polynomial.sum_def, finsetSum_coeff]
  by_cases hj : j ∈ p.support
  · rw [sum_eq_single j] <;> simp +contextual [coeff_monomial, hj]
  · rw [sum_eq_zero, mem_support_iff.not.mp hj |> not_not.mp, mul_zero]
    exact fun k hk ↦ by simp [coeff_monomial, show k ≠ j from fun h ↦ hj (h ▸ hk)]

private def diagPolyOp {K : Type*} [CommRing K] (w : ℕ → K) : K[X] →ₗ[K] K[X] where
  toFun p := p.sum fun k c ↦ monomial k (w k * c)
  map_add' _ _ := by
    ext j
    rw [coeff_add, coeff_diagPolySum, coeff_diagPolySum, coeff_diagPolySum, coeff_add]; ring
  map_smul' _ _ := by
    ext j
    dsimp only [RingHom.id_apply]
    rw [smul_eq_C_mul, smul_eq_C_mul, coeff_C_mul, coeff_diagPolySum, coeff_diagPolySum,
      coeff_C_mul]; ring

private lemma diagPolyOp_X_pow {K : Type*} [CommRing K] (w : ℕ → K) (n : ℕ) :
    diagPolyOp w (X ^ n) = w n • (X ^ n : K[X]) := by
  ext k; rw [diagPolyOp, LinearMap.coe_mk, AddHom.coe_mk, coeff_diagPolySum, smul_eq_C_mul,
    coeff_C_mul, coeff_X_pow]
  by_cases hkn : k = n <;> [subst hkn; skip] <;> simp [*]

private lemma linearMap_poly_ext_X_pow {K : Type*} [CommRing K] {L₁ L₂ : K[X] →ₗ[K] K[X]}
    (h : ∀ n : ℕ, L₁ (X ^ n) = L₂ (X ^ n)) : L₁ = L₂ :=
  LinearMap.ext fun p ↦ Polynomial.induction_on' p
    (fun _ _ hp hq ↦ by rw [map_add, map_add, hp, hq])
    (fun n _ ↦ by rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, h n])

variable (K : Type*) [CommRing K]

/-- Diagonal spectral functional calculus `f(\hat{D}_x)` on `K[X]`, acting on `X ^ k` by
multiplication by `f (k : K)`. Over `ℂ`, this encompasses every entire function `f : ℂ → ℂ`. -/
def eulerFunOp (f : K → K) : K[X] →ₗ[K] K[X] := diagPolyOp fun k ↦ f (k : K)

@[simp] theorem coeff_eulerFunOp (f : K → K) (p : K[X]) (k : ℕ) :
    (eulerFunOp K f p).coeff k = f (k : K) * p.coeff k := coeff_diagPolySum _ p k

theorem eulerFunOp_X_pow (f : K → K) (n : ℕ) :
    eulerFunOp K f (X ^ n) = f (n : K) • (X ^ n : K[X]) := diagPolyOp_X_pow _ n

theorem eulerFunOp_id : eulerFunOp K id = eulerOp K :=
  LinearMap.ext fun p ↦ by ext k; rw [coeff_eulerFunOp, id_eq, coeff_eulerOp]

theorem eulerFunOp_comp (f g : K → K) :
    eulerFunOp K f ∘ₗ eulerFunOp K g = eulerFunOp K (fun z ↦ f z * g z) :=
  LinearMap.ext fun p ↦ by
    ext k
    rw [LinearMap.comp_apply, coeff_eulerFunOp, coeff_eulerFunOp, coeff_eulerFunOp, mul_assoc]

theorem mulXOp_pow_apply (p : ℕ) (P : K[X]) : (mulXOp K ^ p) P = X ^ p * P := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_apply_eq_comp, mulXOp_apply, ih, pow_succ', mul_assoc]

theorem derivOp_pow_apply (q : ℕ) (P : K[X]) : (derivOp K ^ q) P = derivative^[q] P := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', mul_apply_eq_comp, derivOp_apply, ih, Function.iterate_succ_apply']

theorem derivOp_pow_X_pow (q n : ℕ) :
    (derivOp K ^ q) (X ^ n) = (n.descFactorial q : K) • (X ^ (n - q) : K[X]) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, derivOp_apply, derivative_X_pow, smul_eq_C_mul,
      smul_eq_C_mul, ← mul_assoc, ← C_mul, Nat.sub_sub, Nat.descFactorial_succ]
    congr 2; push_cast; ring

/-- First Euler normal-ordering identity (Lemma 2, Eqs. (60a)–(60b)):
`f(\hat{D}_x) \hat{x}^p \partial_x^q = \hat{x}^p \partial_x^q f(\hat{D}_x + p - q)`. -/
theorem eulerFunOp_comp_mulX_deriv (f : K → K) (p q : ℕ) :
    eulerFunOp K f ∘ₗ ((mulXOp K ^ p) ∘ₗ (derivOp K ^ q)) =
      ((mulXOp K ^ p) ∘ₗ (derivOp K ^ q)) ∘ₗ
        eulerFunOp K (fun z ↦ f (z + (p : K) - (q : K))) := by
  refine linearMap_poly_ext_X_pow fun n ↦ ?_
  simp only [LinearMap.comp_apply, eulerFunOp_X_pow, map_smul, derivOp_pow_X_pow, mulXOp_pow_apply,
    smul_smul]
  rcases lt_or_ge n q with hlt | hle
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · rw [← pow_add, eulerFunOp_X_pow, smul_smul, mul_comm (f _),
      show ((p + (n - q) : ℕ) : K) = (n : K) + (p : K) - (q : K) by
        rw [Nat.cast_add, Nat.cast_sub hle]; ring]

/-- Second Euler normal-ordering identity (Lemma 2, Eqs. (60a)–(60b)):
`\hat{x}^p \partial_x^q f(\hat{D}_x) = f(\hat{D}_x - p + q) \hat{x}^p \partial_x^q`. -/
theorem mulX_deriv_comp_eulerFunOp (f : K → K) (p q : ℕ) :
    ((mulXOp K ^ p) ∘ₗ (derivOp K ^ q)) ∘ₗ eulerFunOp K f =
      eulerFunOp K (fun z ↦ f (z - (p : K) + (q : K))) ∘ₗ
        ((mulXOp K ^ p) ∘ₗ (derivOp K ^ q)) := by
  rw [eulerFunOp_comp_mulX_deriv]
  exact congrArg (((mulXOp K ^ p) ∘ₗ (derivOp K ^ q)).comp ∘ eulerFunOp K)
    (funext fun z ↦ congrArg f (by ring))

end EulerNormalOrdering

section ExpFormula
variable (K : Type*) [Field K]

/-- Completed inverse of `\hat{D}_x + n - 1` on `K[X]` with kernel completion `ψ`. -/
def eulerShiftInvOp (n : ℕ) (ψ : ℕ → K) : K[X] →ₗ[K] K[X] :=
  diagPolyOp fun k ↦ by
    classical exact if (k : K) + (n : K) - 1 = 0 then ψ k else ((k : K) + (n : K) - 1)⁻¹

theorem coeff_eulerShiftInvOp_of_ne_zero {n k : ℕ} (h : (k : K) + (n : K) - 1 ≠ 0)
    (ψ : ℕ → K) (p : K[X]) :
    (eulerShiftInvOp K n ψ p).coeff k = ((k : K) + (n : K) - 1)⁻¹ * p.coeff k := by
  rw [eulerShiftInvOp]; change (diagPolyOp _ p).coeff k = _; rw [diagPolyOp]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_diagPolySum, h, ↓reduceIte]

/-- Completed inverse of `(\hat{D}_x - n)(\hat{D}_x + n - 1)` on `K[X]`. -/
def eulerProdInvOp (n : ℕ) (φ : ℕ → K) : K[X] →ₗ[K] K[X] :=
  diagPolyOp fun k ↦ by
    classical
    exact if ((k : K) - n) * ((k : K) + n - 1) = 0 then φ k
      else (((k : K) - n) * ((k : K) + n - 1))⁻¹

theorem coeff_eulerProdInvOp_of_ne_zero {n k : ℕ}
    (h : ((k : K) - n) * ((k : K) + n - 1) ≠ 0) (φ : ℕ → K) (p : K[X]) :
    (eulerProdInvOp K n φ p).coeff k = (((k : K) - n) * ((k : K) + n - 1))⁻¹ * p.coeff k := by
  rw [eulerProdInvOp]; change (diagPolyOp _ p).coeff k = _; rw [diagPolyOp]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_diagPolySum, h, ↓reduceIte]

/-- For `\alpha = \beta = -1`, `nonDiagOp K (-1) (-1) = derivOp K ^ 2`. -/
theorem nonDiagOp_neg_one_neg_one : nonDiagOp K (-1) (-1) = derivOp K ^ 2 := by
  refine linearMap_poly_ext_X_pow fun k ↦ ?_
  have hsplit := congrArg (fun f : K[X] →ₗ[K] K[X] ↦ f (X ^ k))
    (jacobiDiffOp_add_eigen_eq_diagOp_add_nonDiagOp K (-1) (-1) k)
  rw [LinearMap.add_apply, LinearMap.add_apply, diagOp_X_pow_self, zero_add, LinearMap.smul_apply,
    LinearMap.id_apply, jacobiDiffOp_neg_one_apply] at hsplit
  rw [← hsplit, derivOp_pow_apply, Function.iterate_succ_apply', Function.iterate_one]
  simp only [neg_add_cancel, map_zero, zero_mul, add_zero, smul_eq_C_mul, derivative_X_pow]
  rcases k with _ | _ | m
  · simp
  · simp
  · rw [derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one, map_neg,
      pow_succ]; ring

/-- Truncated exponential operator polynomial
`e^{-\frac{1}{2}(\hat{D}_x+n-1)^{-1}\partial_x^2} x^n` with kernel completion `ψ`
(Proposition 3, Eq. (61)). -/
def sjExpPolyWith (n : ℕ) (ψ : ℕ → K) : K[X] :=
  ∑ m ∈ range (n / 2 + 1),
    ((m.factorial : K)⁻¹ * (-(1 / 2 : K)) ^ m) •
      ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n)

theorem sjExpPolyWith_def (n : ℕ) (ψ : ℕ → K) :
    sjExpPolyWith K n ψ = ∑ m ∈ range (n / 2 + 1),
      ((m.factorial : K)⁻¹ * (-(1 / 2 : K)) ^ m) •
        ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n) := by rfl

private lemma eulerShift_denom_eq {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    ((n - 2 * (r + 1) : ℕ) : K) + (n : K) - 1 = ((2 * n - 2 * r - 3 : ℕ) : K) := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

private lemma eulerFunOp_comm_shiftInv (n : ℕ) (ψ : ℕ → K) (g : K → K) :
    eulerFunOp K g ∘ₗ eulerShiftInvOp K n ψ = eulerShiftInvOp K n ψ ∘ₗ eulerFunOp K g :=
  LinearMap.ext fun p ↦ by
    ext k
    simp only [LinearMap.comp_apply, coeff_eulerFunOp, eulerShiftInvOp, diagPolyOp,
      LinearMap.coe_mk, AddHom.coe_mk, coeff_diagPolySum]; ring

private lemma eulerFunOp_comp_shift_pow (n : ℕ) (ψ : ℕ → K) (g : K → K) (t : ℕ) :
    eulerFunOp K g ∘ₗ ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ t) =
      ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ t) ∘ₗ
        eulerFunOp K (fun z ↦ g (z - 2 * (t : K))) := by
  set S : K[X] →ₗ[K] K[X] := eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)
  have h1 : ∀ h : K → K, eulerFunOp K h ∘ₗ S = S ∘ₗ eulerFunOp K (fun z ↦ h (z - 2)) := fun h ↦ by
    have hd : eulerFunOp K h ∘ₗ (derivOp K ^ 2) =
        (derivOp K ^ 2) ∘ₗ eulerFunOp K (fun z ↦ h (z - 2)) := by
      simpa [Module.End.one_eq_id] using eulerFunOp_comp_mulX_deriv K h 0 2
    rw [show S = eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2) from rfl, ← LinearMap.comp_assoc,
      eulerFunOp_comm_shiftInv, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]
  induction t generalizing g with
  | zero => simp [Module.End.one_eq_id]
  | succ t ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc, show (fun z ↦ g (z - 2 * (t : K) - 2)) =
        (fun z ↦ g (z - 2 * ((t + 1 : ℕ) : K))) from funext fun z ↦ congrArg g (by push_cast; ring)]

private lemma eulerShiftInvOp_X_pow_of_ne_zero {n k : ℕ} (h : (k : K) + (n : K) - 1 ≠ 0)
    (ψ : ℕ → K) : eulerShiftInvOp K n ψ (X ^ k) = ((k : K) + (n : K) - 1)⁻¹ • (X ^ k : K[X]) := by
  rw [eulerShiftInvOp, diagPolyOp_X_pow]; simp [h]

private lemma eulerProdInvOp_X_pow_of_ne_zero {n k : ℕ}
    (h : ((k : K) - n) * ((k : K) + n - 1) ≠ 0) (φ : ℕ → K) :
    eulerProdInvOp K n φ (X ^ k) = (((k : K) - n) * ((k : K) + n - 1))⁻¹ • (X ^ k : K[X]) := by
  rw [eulerProdInvOp, diagPolyOp_X_pow]; simp [h]

section ExpCharZero
variable [CharZero K]

private lemma eulerShift_denom_ne_zero {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    (((n - 2 * (r + 1) : ℕ) : K) + (n : K) - 1) ≠ 0 := by
  rw [eulerShift_denom_eq K hr]; exact Nat.cast_ne_zero.mpr (by omega)

private lemma eulerSub_denom_ne_zero {n m : ℕ} (hm : 2 * (m + 1) ≤ n) :
    (((n - 2 * (m + 1) : ℕ) : K) - (n : K)) ≠ 0 := by
  rw [Nat.cast_sub (by omega)]
  have : (-(2 * ((m : K) + 1))) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero m))
  convert this using 1; push_cast; ring

private lemma eulerShiftInvOp_deriv_sq_pow_X_pow (n m : ℕ) (ψ : ℕ → K) :
    ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n) =
      if 2 * m ≤ n then
        ((n.descFactorial (2 * m) : K) *
          ∏ r ∈ range m, ((2 * n - 2 * r - 3 : ℕ) : K)⁻¹) • (X ^ (n - 2 * m) : K[X])
      else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    split_ifs with h1 h2
    · rw [LinearMap.comp_apply, map_smul, derivOp_pow_X_pow, map_smul, map_smul, smul_smul,
        Nat.sub_sub, show 2 * m + 2 = 2 * (m + 1) by omega,
        eulerShiftInvOp_X_pow_of_ne_zero K (eulerShift_denom_ne_zero K h2),
        eulerShift_denom_eq K h2, smul_smul, prod_range_succ, descFactorial_two_mul_succ,
        Nat.cast_mul]; congr 1; ring
    · rw [LinearMap.comp_apply, map_smul, derivOp_pow_X_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (show n - 2 * m < 2 by omega), Nat.cast_zero,
        zero_smul, smul_zero, map_zero]
    · omega
    · simp

/-- Normal-ordering factorization (Proposition 3 proof) via Lemma 2:
`[((D_x - n)(D_x + n - 1))⁻¹ ∂_x²]^m x^n = (m!)⁻¹ (-1/2)^m [(D_x + n - 1)⁻¹ ∂_x²]^m x^n`. -/
theorem eulerProdInvOp_deriv_sq_pow_X_pow (n m : ℕ) (φ ψ : ℕ → K) :
    ((eulerProdInvOp K n φ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n) =
      ((m.factorial : K)⁻¹ * (-(1 / 2 : K)) ^ m) •
        ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n) := by
  let fInv : K → K := fun z ↦ (z - (n : K))⁻¹
  have hpush : ∀ r : ℕ, (eulerFunOp K fInv ∘ₗ (derivOp K ^ 2)) ∘ₗ
      ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ r) =
      (derivOp K ^ 2) ∘ₗ ((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ r) ∘ₗ
        eulerFunOp K (fun z ↦ fInv (z - 2 * ((r : K) + 1))) := fun r ↦ by
    have h1 : eulerFunOp K fInv ∘ₗ (derivOp K ^ 2) =
        (derivOp K ^ 2) ∘ₗ eulerFunOp K (fun z ↦ fInv (z - 2)) := by
      simpa [Module.End.one_eq_id] using eulerFunOp_comp_mulX_deriv K fInv 0 2
    rw [h1, LinearMap.comp_assoc, eulerFunOp_comp_shift_pow,
      show (fun z ↦ fInv (z - 2 * (r : K) - 2)) = (fun z ↦ fInv (z - 2 * ((r : K) + 1))) from
        funext fun z ↦ congrArg fInv (by ring)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.comp_apply]
    have hprod_eq : eulerProdInvOp K n φ
        ((derivOp K ^ 2) (((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n))) =
        eulerShiftInvOp K n ψ ((eulerFunOp K fInv)
          ((derivOp K ^ 2) (((eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) ^ m) (X ^ n)))) := by
      rw [eulerShiftInvOp_deriv_sq_pow_X_pow]
      split_ifs with hm
      · simp only [map_smul, derivOp_pow_X_pow]
        rcases lt_or_ge (n - 2 * m) 2 with hlt | hle
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
        · have h2m : 2 * (m + 1) ≤ n := by omega
          have hsub := eulerSub_denom_ne_zero K h2m; have hsh := eulerShift_denom_ne_zero K h2m
          rw [show n - 2 * m - 2 = n - 2 * (m + 1) by omega,
            eulerProdInvOp_X_pow_of_ne_zero K (mul_ne_zero hsub hsh), eulerFunOp_X_pow, map_smul,
            eulerShiftInvOp_X_pow_of_ne_zero K hsh, mul_inv]
          simp only [fInv, smul_smul]
      · simp
    have hpull := congrArg (fun L : K[X] →ₗ[K] K[X] ↦ eulerShiftInvOp K n ψ (L (X ^ n))) (hpush m)
    simp only [LinearMap.comp_apply] at hpull
    rw [hprod_eq, hpull, eulerFunOp_X_pow, map_smul, map_smul, map_smul, smul_smul,
      pow_succ' (eulerShiftInvOp K n ψ ∘ₗ (derivOp K ^ 2)) m, mul_apply_eq_comp,
      LinearMap.comp_apply]
    congr 1
    rw [show fInv ((n : K) - 2 * ((m : K) + 1)) = (-(2 * ((m : K) + 1)))⁻¹ by
        simp only [fInv]; congr 1; ring,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]; push_cast
    field_simp [show ((m : K) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m,
      Nat.cast_ne_zero.mpr m.factorial_ne_zero]

/-- Independence of `sjExpPolyWith` from the kernel completion `ψ`. -/
theorem sjExpPolyWith_indep_completion (n : ℕ) (ψ₁ ψ₂ : ℕ → K) :
    sjExpPolyWith K n ψ₁ = sjExpPolyWith K n ψ₂ := by
  rw [sjExpPolyWith_def, sjExpPolyWith_def]
  exact sum_congr rfl fun m _ ↦ by
    rw [eulerShiftInvOp_deriv_sq_pow_X_pow, eulerShiftInvOp_deriv_sq_pow_X_pow]

/-- Explicit closed-form monomial expansion of `sjExpPolyWith`. -/
theorem sjExpPolyWith_eq_sum (n : ℕ) (ψ : ℕ → K) :
    sjExpPolyWith K n ψ = ∑ m ∈ range (n / 2 + 1),
      C ((hermiteMatchingCoeff n m : K) * (-(1 / 2 : K)) ^ m *
        ∏ r ∈ range m, ((2 * n - 2 * r - 3 : ℕ) : K)⁻¹) * X ^ (n - 2 * m) := by
  rw [sjExpPolyWith_def]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [eulerShiftInvOp_deriv_sq_pow_X_pow, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, smul_smul,
    smul_eq_C_mul, hermiteMatchingCoeff_eq_desc hle]
  congr 2; ring

private lemma sjExpPolyWith_ode (n : ℕ) (ψ : ℕ → K) :
    jacobiDiffOp K (-1) (-1) (sjExpPolyWith K n ψ) =
      C (-((n : K) * ((n : K) - 1))) * sjExpPolyWith K n ψ := by
  set φ : ℕ → K := fun _ ↦ 1
  set T : K[X] →ₗ[K] K[X] := eulerProdInvOp K n φ ∘ₗ (derivOp K ^ 2)
  set E : K[X] →ₗ[K] K[X] :=
    (eulerOp K - (n : K) • LinearMap.id) ∘ₗ (eulerOp K + ((n : K) - 1) • LinearMap.id)
  have hE_X_pow : ∀ k : ℕ, E (X ^ k) = (((k : K) - n) * ((k : K) + n - 1)) • (X ^ k : K[X]) :=
    fun k ↦ by
      simp only [E, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, eulerOp_X_pow, map_smul, smul_smul,
        ← add_smul, ← sub_smul]; congr 1; ring
  have hsplit : jacobiDiffOp K (-1) (-1) + ((n : K) * ((n : K) - 1)) • LinearMap.id =
      -E + derivOp K ^ 2 := linearMap_poly_ext_X_pow fun k ↦ by
    have h0 := congrArg (fun f : K[X] →ₗ[K] K[X] ↦ f (X ^ k))
      (jacobiDiffOp_add_eigen_eq_diagOp_add_nonDiagOp K (-1) (-1) k)
    rw [LinearMap.add_apply, LinearMap.add_apply, diagOp_X_pow_self, zero_add,
      LinearMap.smul_apply, LinearMap.id_apply, nonDiagOp_neg_one_neg_one] at h0
    have h1 : jacobiDiffOp K (-1) (-1) (X ^ k) =
        (-((k : K) * ((k : K) + (-1 : K) + (-1 : K) + 1))) • (X ^ k : K[X]) +
          (derivOp K ^ 2) (X ^ k) := by
      rw [neg_smul, ← sub_eq_neg_add]; exact eq_sub_of_add_eq h0
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, h1, add_right_comm,
      ← add_smul, LinearMap.add_apply, LinearMap.neg_apply, hE_X_pow, ← neg_smul]; congr 2; ring
  have hsum_eq : sjExpPolyWith K n ψ = ∑ m ∈ range (n / 2 + 1), (T ^ m) (X ^ n) := by
    rw [sjExpPolyWith_def]
    exact sum_congr rfl fun m _ ↦ (eulerProdInvOp_deriv_sq_pow_X_pow K n m φ ψ).symm
  have hstep : ∀ m, E ((T ^ (m + 1)) (X ^ n)) = (derivOp K ^ 2) ((T ^ m) (X ^ n)) := fun m ↦ by
    rw [pow_succ', mul_apply_eq_comp, eulerProdInvOp_deriv_sq_pow_X_pow K n m φ ψ,
      eulerShiftInvOp_deriv_sq_pow_X_pow]
    split_ifs with hm
    · simp only [map_smul, T, LinearMap.comp_apply, derivOp_pow_X_pow]
      rcases lt_or_ge (n - 2 * m) 2 with hlt | hle
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      · have h2m : 2 * (m + 1) ≤ n := by omega
        have hsub := eulerSub_denom_ne_zero K h2m; have hsh := eulerShift_denom_ne_zero K h2m
        rw [show n - 2 * m - 2 = n - 2 * (m + 1) by omega,
          eulerProdInvOp_X_pow_of_ne_zero K (mul_ne_zero hsub hsh), map_smul, hE_X_pow]
        simp only [smul_smul]; congr 1; field_simp [hsub, hsh]
    · simp
  have htop : (T ^ (n / 2 + 1)) (X ^ n) = 0 := by
    rw [eulerProdInvOp_deriv_sq_pow_X_pow K n (n / 2 + 1) φ ψ, eulerShiftInvOp_deriv_sq_pow_X_pow,
      ite_eq_right_iff.mpr (by omega), smul_zero]
  have htele : (-E + derivOp K ^ 2) (sjExpPolyWith K n ψ) = 0 := by
    rw [hsum_eq, map_sum, sum_congr rfl fun m _ ↦ by
        rw [LinearMap.add_apply, LinearMap.neg_apply, ← hstep m, add_comm, ← sub_eq_add_neg],
      sum_range_sub (fun m ↦ E ((T ^ m) (X ^ n))) (n / 2 + 1), htop, map_zero,
      pow_zero, one_apply_eq_self, hE_X_pow, sub_self, zero_mul, zero_smul, sub_self]
  have happ := congrArg (fun L : K[X] →ₗ[K] K[X] ↦ L (sjExpPolyWith K n ψ)) hsplit
  rw [htele, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_C_mul] at happ
  rw [map_neg]; linear_combination happ

/-- Proposition 3 (Eq. (61)):
`\tilde{P}_n^{(-1,-1)}(x) = e^{-\frac{1}{2}(\hat{D}_x+n-1)^{-1}\partial_x^2} x^n`. -/
theorem sjExpPolyWith_eq_sjPolyMM_zero (n : ℕ) (ψ : ℕ → K) :
    sjExpPolyWith K n ψ = sjPolyMM K 0 n := by
  rcases n with _ | _ | m
  · simp [sjExpPolyWith_eq_sum, hermiteMatchingCoeff_of_le (show 2 * 0 ≤ 0 by omega)]
  · simp [sjExpPolyWith_eq_sum, hermiteMatchingCoeff_of_le (show 2 * 0 ≤ 1 by omega)]
  · have hreg : ∀ k < m + 2, (k : K) + (m + 2 : ℕ) + (-1 : K) + (-1 : K) + 1 ≠ 0 := fun k _ ↦ by
      rw [show (k : K) + (m + 2 : ℕ) + (-1 : K) + (-1 : K) + 1 = ((k + m + 1 : ℕ) : K) by
        push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hode := sjExpPolyWith_ode K (m + 2) ψ
    rw [jacobiDiffOp_apply, map_neg] at hode
    have hdeg : (sjExpPolyWith K (m + 2) ψ).natDegree ≤ m + 2 := by
      rw [sjExpPolyWith_eq_sum]
      exact natDegree_sum_le_of_forall_le _ _ fun r _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    have hcoeff : (sjExpPolyWith K (m + 2) ψ).coeff (m + 2) = 1 := by
      rw [sjExpPolyWith_eq_sum, finsetSum_coeff, sum_range_succ',
        sum_eq_zero fun r _ ↦ by rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]]
      simp [hermiteMatchingCoeff_of_le (show 2 * 0 ≤ m + 2 by omega),
        Nat.div_self (Nat.factorial_pos _)]
    have hode' : (1 - X ^ 2) * (sjExpPolyWith K (m + 2) ψ).derivative.derivative +
        (C ((-1 : K) - (-1 : K)) - C ((-1 : K) + (-1 : K) + 2) * X) *
          (sjExpPolyWith K (m + 2) ψ).derivative +
        C (((m + 2 : ℕ) : K) * (((m + 2 : ℕ) : K) + (-1 : K) + (-1 : K) + 1)) *
          sjExpPolyWith K (m + 2) ψ = 0 := by
      rw [show ((m + 2 : ℕ) : K) + (-1 : K) + (-1 : K) + 1 = ((m + 2 : ℕ) : K) - 1 by ring]
      linear_combination hode
    have huniq := eq_C_mul_jacobiPoly_of_ode (K := K) (-1) (-1) (m + 2) hreg hdeg hode'
    rw [hcoeff, one_div] at huniq
    rw [huniq, sjPolyMM_eq_monic_jacobiPoly K 0 (by omega)]

/-- Identification of `sjExpPolyWith` with the Gurappa-Panigrahi polynomial `gpJacobiPoly`. -/
theorem sjExpPolyWith_eq_gpJacobiPoly (n : ℕ) (ψ : ℕ → K) :
    sjExpPolyWith K n ψ = gpJacobiPoly K (-1) (-1) n := by
  rw [sjExpPolyWith_eq_sjPolyMM_zero, gpJacobiPoly_eq_sjPolyMM_zero]

/-- Explicit algebraic expansion of `\tilde{P}_n^{(-1,-1)}(X)` over any characteristic-zero
field `K`. -/
theorem sjPolyMM_zero_eq_sum (n : ℕ) :
    sjPolyMM K 0 n = ∑ m ∈ range (n / 2 + 1),
      C ((hermiteMatchingCoeff n m : K) * (-(1 / 2 : K)) ^ m *
        ∏ r ∈ range m, ((2 * n - 2 * r - 3 : ℕ) : K)⁻¹) * X ^ (n - 2 * m) := by
  rw [← sjExpPolyWith_eq_sjPolyMM_zero K n (fun _ ↦ 1), sjExpPolyWith_eq_sum]

end ExpCharZero
end ExpFormula

end Papers.arxiv_1810_09793
