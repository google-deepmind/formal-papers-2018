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

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sobolev-Jacobi Polynomials and the Gurappa-Panigrahi Construction

Section 3 and Appendix A of `arXiv:1810.09793v2`:
Bargmann-Fock/Jacobi operators, Kwon-Littlejohn Sobolev inner products, monic SJ polynomials and
orthogonality (Proposition 1 / Eqs. (41)–(45), Note 2), operator splitting (Eqs. (46), (A1)),
kernel characterization (Note 3), and Gurappa-Panigrahi construction (Proposition 2 / Eq. (53)).
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793
open Polynomial MeasureTheory
open scoped BigOperators

/-! ### Bargmann-Fock Operators and Classical Jacobi Bridge (L482–547) -/

section CommRingOps
variable (K : Type*) [CommRing K]
/-- Multiplication-by-`X` operator `\hat{x} f(x) = x f(x)` on `K[X]` (L495). -/
def mulXOp : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X
@[simp] theorem mulXOp_apply (p : K[X]) : mulXOp K p = X * p := by rfl
/-- Formal differentiation operator `\partial_x f(x) = f'(x)` on `K[X]` (L495). -/
def derivOp : K[X] →ₗ[K] K[X] := Polynomial.derivative
@[simp] theorem derivOp_apply (p : K[X]) : derivOp K p = p.derivative := by rfl
/-- Canonical Heisenberg-Weyl commutation relation `[\partial_x, \hat{x}] = 1` (Eq. (33)). -/
theorem derivOp_comm_mulXOp : derivOp K ∘ₗ mulXOp K - mulXOp K ∘ₗ derivOp K = LinearMap.id :=
  LinearMap.ext fun p ↦ by simp [derivative_mul]
/-- Jacobi differential operator (Eq. (34)). -/
def jacobiDiffOp (α β : K) : K[X] →ₗ[K] K[X] where
  toFun p :=
    (1 - X ^ 2) * p.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * p.derivative
  map_add' _ _ := by simp only [derivative_add]; ring
  map_smul' _ _ := by simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]; ring
@[simp] theorem jacobiDiffOp_apply (α β : K) (p : K[X]) : jacobiDiffOp K α β p =
    (1 - X ^ 2) * p.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * p.derivative := by
  rfl
/-- Specialization of `jacobiDiffOp` to `\alpha = -1` (Eq. (31)). -/
theorem jacobiDiffOp_neg_one_apply (β : K) (p : K[X]) : jacobiDiffOp K (-1) β p =
    (1 - X ^ 2) * p.derivative.derivative + C (β + 1) * (1 - X) * p.derivative := by
  rw [jacobiDiffOp_apply, show β - (-1 : K) = β + 1 by ring,
    show (-1 : K) + β + 2 = β + 1 by ring]; ring
end CommRingOps

/-- Eigenequation of the classical Jacobi polynomials (Eq. (37)). -/
theorem jacobiDiffOp_jacobiPoly (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    jacobiDiffOp K α β (jacobiPoly K α β n) =
      C (-((n : K) * ((n : K) + α + β + 1))) * jacobiPoly K α β n := by
  rw [jacobiDiffOp_apply, map_neg]; linear_combination jacobiPoly_ode K α β n
/-- Classical Jacobi inner product `\Phi_{\alpha,\beta}` on `ℝ[X]` (Eq. (38a)). -/
def jacobiInnerProd (α β : ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * p.eval x * q.eval x
theorem jacobiInnerProd_def (α β : ℝ) (p q : ℝ[X]) : jacobiInnerProd α β p q =
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * p.eval x * q.eval x := by rfl
theorem jacobiInnerProd_jacobiPoly_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    jacobiInnerProd α β (jacobiPoly ℝ α β m) (jacobiPoly ℝ α β n) = 0 :=
  integral_jacobiPoly_mul_eq_zero hα hβ hmn
/-- Strict positivity of classical Jacobi squared norms `\phi_{\alpha,\beta}(n) > 0` (L543–545). -/
theorem jacobiInnerProd_jacobiPoly_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiInnerProd α β (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β n) := by
  rw [show jacobiInnerProd α β (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β n) =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 by
    rw [jacobiInnerProd_def]; congr 1; ext x; ring]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [integral_jacobiPoly_zero_sq hα hβ, ProbabilityTheory.beta]
    refine mul_pos (by positivity) (div_pos (mul_pos (Real.Gamma_pos_of_pos ?_)
      (Real.Gamma_pos_of_pos ?_)) (Real.Gamma_pos_of_pos ?_)) <;> linarith
  · rw [integral_jacobiPoly_sq hα hβ n (Or.inl hn)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine mul_pos (div_pos (by positivity) (by linarith)) (div_pos (mul_pos
      (Real.Gamma_pos_of_pos ?_) (Real.Gamma_pos_of_pos ?_))
      (mul_pos (Real.Gamma_pos_of_pos ?_) (by exact_mod_cast Nat.factorial_pos n))) <;> linarith
/-- Degeneracy of the degree-1 classical Jacobi polynomial at `\alpha = \beta = -1` (L547). -/
theorem jacobiPoly_neg_one_neg_one_one (K : Type*) [Field K] [CharZero K] :
    jacobiPoly K (-1) (-1) 1 = 0 := by rw [jacobiPoly_one]; norm_num

/-! ### Sobolev Inner Products and Positive Definiteness (Proposition 1, Eqs. (41)–(43)) -/

/-- Kwon-Littlejohn Sobolev inner product `\Phi_{A,B}^{(-1,-1)}` on `ℝ[X]` (L552). -/
def sobolevInnerMM (A B : ℝ) (p q : ℝ[X]) : ℝ :=
  A * p.eval 1 * q.eval 1 + B * p.eval (-1) * q.eval (-1) +
    ∫ x in (-1 : ℝ)..1, p.derivative.eval x * q.derivative.eval x
theorem sobolevInnerMM_def (A B : ℝ) (p q : ℝ[X]) : sobolevInnerMM A B p q =
    A * p.eval 1 * q.eval 1 + B * p.eval (-1) * q.eval (-1) +
      ∫ x in (-1 : ℝ)..1, p.derivative.eval x * q.derivative.eval x := by rfl
theorem sobolevInnerMM_symm (A B : ℝ) (p q : ℝ[X]) :
    sobolevInnerMM A B p q = sobolevInnerMM A B q p := by
  rw [sobolevInnerMM_def, sobolevInnerMM_def]; congr 1
  · ring
  · congr 1; ext x; ring
/-- Kwon-Littlejohn Sobolev inner product `\Phi_C^{(-1,\beta)}` on `ℝ[X]` (`\beta > -1`, L553). -/
def sobolevInnerBeta (β C : ℝ) (p q : ℝ[X]) : ℝ :=
  C * p.eval 1 * q.eval 1 +
    ∫ x in (-1 : ℝ)..1, (x + 1) ^ (β + 1) * p.derivative.eval x * q.derivative.eval x
theorem sobolevInnerBeta_def (β C : ℝ) (p q : ℝ[X]) : sobolevInnerBeta β C p q =
    C * p.eval 1 * q.eval 1 +
      ∫ x in (-1 : ℝ)..1, (x + 1) ^ (β + 1) * p.derivative.eval x * q.derivative.eval x := by rfl
theorem sobolevInnerBeta_symm (β C : ℝ) (p q : ℝ[X]) :
    sobolevInnerBeta β C p q = sobolevInnerBeta β C q p := by
  rw [sobolevInnerBeta_def, sobolevInnerBeta_def]; congr 1
  · ring
  · congr 1; ext x; ring

private lemma integral_rpow_mul_sq_pos {w : ℝ} (hw : 0 ≤ w) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, (x + 1) ^ w * q.eval x * q.eval x := by
  rcases ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff
    q.roots.toFinset.finite_toSet).nonempty with ⟨x₀, hx₀, hne⟩
  have hq0 : q.eval x₀ ≠ 0 := fun h ↦ hne (by simp [Multiset.mem_toFinset, mem_roots hq, IsRoot, h])
  exact intervalIntegral.integral_pos (by norm_num)
    ((((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hw).mul
      q.continuous).mul q.continuous).continuousOn
    (fun x hx ↦ by
      have := Real.rpow_nonneg (by linarith [hx.1] : 0 ≤ x + 1) w
      nlinarith [mul_self_nonneg (q.eval x)])
    ⟨x₀, Set.Ioo_subset_Icc_self hx₀, by
      have := Real.rpow_pos_of_pos (by linarith [hx₀.1] : 0 < x₀ + 1) w
      nlinarith [mul_self_pos.mpr hq0]⟩
/-- Note 2 witness (Prop. 1, Eq. (42)): `A = 2, B = -1, \gamma = -3` satisfies `≠ 0`, not PD. -/
theorem sobolevInnerMM_ne_zero_not_posDef_counterexample :
    let A : ℝ := 2; let B : ℝ := -1; let γ : ℝ := (B - A) / (A + B)
    0 < A + B ∧ A * (γ + 1) ^ 2 + B * (γ - 1) ^ 2 + 2 ≠ 0 ∧ A * (γ + 1) + B * (γ - 1) = 0 ∧
      (X - C (3 : ℝ) ≠ 0) ∧ sobolevInnerMM A B (X - C 3) (X - C 3) = -6 ∧
      ¬ (∀ p : ℝ[X], p ≠ 0 → 0 < sobolevInnerMM A B p p) := by
  intro A B γ; have hne : (X - C (3 : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 3
  have hval : sobolevInnerMM A B (X - C 3) (X - C 3) = -6 := by
    rw [sobolevInnerMM_def]; simp [A, B, derivative_sub]; norm_num
  exact ⟨by norm_num [A, B], by norm_num [A, B, γ], by norm_num [A, B, γ], hne, hval,
    fun hpos ↦ by linarith [hpos (X - C 3) hne]⟩
/-- Positive-definiteness criterion for `\Phi_{A,B}^{(-1,-1)}` (Prop. 1, Eq. (42) repaired). -/
theorem sobolevInnerMM_posDef_iff (A B : ℝ) :
    (∀ p : ℝ[X], p ≠ 0 → 0 < sobolevInnerMM A B p p) ↔
      let γ := (B - A) / (A + B)
      0 < A + B ∧ 0 < A * (γ + 1) ^ 2 + B * (γ - 1) ^ 2 + 2 := by
  dsimp only; set γ := (B - A) / (A + B); constructor
  · intro hpos; have h1 := hpos 1 one_ne_zero; have h2 := hpos (X + C γ) (monic_X_add_C γ).ne_zero
    rw [sobolevInnerMM_def] at h1 h2
    simp only [eval_one, derivative_one, eval_zero, mul_zero, intervalIntegral.integral_zero,
      add_zero, mul_one, eval_add, eval_X, eval_C, derivative_add, derivative_X, derivative_C,
      intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul] at h1 h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨hAB, hquad⟩ p hp
    set a := (p.eval 1 + p.eval (-1)) / 2; set b := (p.eval 1 - p.eval (-1)) / 2
    set r : ℝ[X] := p - (C a + C b * X)
    have hr : r.eval 1 = 0 ∧ r.eval (-1) = 0 := ⟨by simp [r, a, b]; ring, by simp [r, a, b]; ring⟩
    have hftc : ∫ x in (-1 : ℝ)..1, r.derivative.eval x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ r.hasDerivAt x)
        (r.derivative.continuous.intervalIntegrable _ _), hr.1, hr.2, sub_self]
    have hint : ∫ x in (-1 : ℝ)..1, p.derivative.eval x * p.derivative.eval x =
        2 * b ^ 2 + ∫ x in (-1 : ℝ)..1, (r.derivative.eval x) ^ 2 := by
      have hc2 : IntervalIntegrable (fun x : ℝ ↦ 2 * b * r.derivative.eval x) volume (-1) 1 :=
        (continuous_const.mul r.derivative.continuous).intervalIntegrable _ _
      have hri : IntervalIntegrable (fun x : ℝ ↦ (r.derivative.eval x) ^ 2) volume (-1) 1 :=
        (r.derivative.continuous.pow 2).intervalIntegrable _ _
      have hdp : p.derivative = C b + r.derivative := by simp [r, derivative_sub, derivative_add]
      rw [show (fun x ↦ p.derivative.eval x * p.derivative.eval x) =
          fun x ↦ (b ^ 2 + 2 * b * r.derivative.eval x) + (r.derivative.eval x) ^ 2 by
            ext x; rw [hdp]; simp; ring,
        intervalIntegral.integral_add (intervalIntegrable_const.add hc2) hri,
        intervalIntegral.integral_add intervalIntegrable_const hc2,
        intervalIntegral.integral_const_mul, hftc, mul_zero, add_zero,
        intervalIntegral.integral_const]; simp only [sub_neg_eq_add, smul_eq_mul]; ring
    have halg : A * p.eval 1 * p.eval 1 + B * p.eval (-1) * p.eval (-1) + 2 * b ^ 2 =
        (A + B) * (a - γ * b) ^ 2 + (A * (γ + 1) ^ 2 + B * (γ - 1) ^ 2 + 2) * b ^ 2 := by
      rw [show p.eval 1 = a + b by dsimp [a, b]; ring,
        show p.eval (-1) = a - b by dsimp [a, b]; ring]
      dsimp only [γ]; field_simp [hAB.ne']; ring
    rw [sobolevInnerMM_def, hint]
    have hr_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, (r.derivative.eval x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    rcases eq_or_ne b 0 with hb0 | hb0
    · rcases eq_or_ne a 0 with ha0 | ha0
      · have hrd : r.derivative ≠ 0 := fun hz ↦ by
          have hC := Polynomial.eq_C_of_derivative_eq_zero hz
          have h1 := hr.1; rw [hC, eval_C] at h1
          exact hp (by rw [show p = r by simp [r, ha0, hb0], hC, h1, map_zero])
        have : 0 < ∫ x in (-1 : ℝ)..1, (r.derivative.eval x) ^ 2 := by
          simpa [Real.rpow_zero, sq] using integral_rpow_mul_sq_pos (w := 0) le_rfl hrd
        nlinarith [sq_nonneg (a - γ * b), sq_nonneg b]
      · rw [hb0] at halg; nlinarith [sq_pos_of_ne_zero ha0]
    · nlinarith [sq_nonneg (a - γ * b), sq_pos_of_ne_zero hb0]
/-- Equivalent polynomial form of the positive-definiteness criterion for `\Phi_{A,B}^{(-1,-1)}`. -/
theorem sobolevInnerMM_posDef_iff_mul (A B : ℝ) :
    (∀ p : ℝ[X], p ≠ 0 → 0 < sobolevInnerMM A B p p) ↔ 0 < A + B ∧ 0 < 2 * A * B + A + B := by
  rw [sobolevInnerMM_posDef_iff]; constructor <;> rintro ⟨hAB, h2⟩ <;> refine ⟨hAB, ?_⟩
  · have : (A * ((B - A) / (A + B) + 1) ^ 2 + B * ((B - A) / (A + B) - 1) ^ 2 + 2) * (A + B) =
        2 * (2 * A * B + A + B) := by field_simp [hAB.ne']; ring
    nlinarith
  · rw [show A * ((B - A) / (A + B) + 1) ^ 2 + B * ((B - A) / (A + B) - 1) ^ 2 + 2 =
        2 * (2 * A * B + A + B) / (A + B) by field_simp [hAB.ne']; ring]; positivity
/-- Positive-definiteness characterization for `\Phi_C^{(-1,\beta)}` (`\beta > -1`, Prop. 1). -/
theorem sobolevInnerBeta_posDef_iff {β : ℝ} (hβ : -1 < β) (C : ℝ) :
    (∀ p : ℝ[X], p ≠ 0 → 0 < sobolevInnerBeta β C p p) ↔ 0 < C := by
  refine ⟨fun hpos ↦ by simpa [sobolevInnerBeta_def] using hpos 1 one_ne_zero, fun hC p hp ↦ ?_⟩
  rw [sobolevInnerBeta_def]; by_cases hd : p.derivative = 0
  · have hCp := Polynomial.eq_C_of_derivative_eq_zero hd
    have hc0 : p.eval 1 ≠ 0 := fun h0 ↦ hp (by rw [hCp, eval_C] at h0; rw [hCp, h0, map_zero])
    rw [hd]; simp only [eval_zero, mul_zero, intervalIntegral.integral_zero, add_zero]
    nlinarith [mul_self_pos.mpr hc0]
  · have := integral_rpow_mul_sq_pos (w := β + 1) (by linarith) hd
    nlinarith [mul_self_nonneg (p.eval 1)]

/-! ### Monic Sobolev-Jacobi Polynomials and Orthogonality (Prop. 1, Eqs. (44)–(45)) -/

/-- Monic Sobolev-Jacobi polynomials `\tilde{P}_n^{(-1,-1)}(X)` (Eq. (44)). -/
def sjPolyMM (K : Type*) [Field K] (γ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => X + C γ
  | n => (Nat.choose (2 * n - 2) n : K)⁻¹ • ∑ k ∈ Finset.Icc 1 (n - 1),
      C ((Nat.choose (n - 1) k * Nat.choose (n - 1) (n - k) : ℕ) : K) *
        (X - 1) ^ (n - k) * (X + 1) ^ k
@[simp] theorem sjPolyMM_zero (K : Type*) [Field K] (γ : K) : sjPolyMM K γ 0 = 1 := by rfl
@[simp] theorem sjPolyMM_one (K : Type*) [Field K] (γ : K) : sjPolyMM K γ 1 = X + C γ := by rfl
theorem sjPolyMM_of_two_le (K : Type*) [Field K] (γ : K) {n : ℕ} (hn : 2 ≤ n) :
    sjPolyMM K γ n = (Nat.choose (2 * n - 2) n : K)⁻¹ • ∑ k ∈ Finset.Icc 1 (n - 1),
      C ((Nat.choose (n - 1) k * Nat.choose (n - 1) (n - k) : ℕ) : K) *
        (X - 1) ^ (n - k) * (X + 1) ^ k := by rcases n with _ | _ | m <;> [omega; omega; rfl]

section SJPolys
variable (K : Type*) [Field K] [CharZero K]
private lemma C_two_pow_mul_jacobiPoly (α β : K) (n : ℕ) :
    C ((2 : K) ^ n) * jacobiPoly K α β n = ∑ k ∈ Finset.range (n + 1),
      C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
        (X - 1) ^ (n - k) * (X + 1) ^ k := by
  rw [jacobiPoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h2 : C ((2 : K) ^ n) * (C (2 : K)⁻¹ ^ (n - k) * C (2 : K)⁻¹ ^ k) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, map_one]
  rw [mul_pow, mul_pow]; linear_combination (C (Ring.choose (α + n) k *
    Ring.choose (β + n) (n - k)) * (X - 1) ^ (n - k) * (X + 1) ^ k) * h2
private lemma hreg_mm {n : ℕ} (hn : 2 ≤ n) :
    ∀ k < n, (k : K) + n + (-1 : K) + (-1 : K) + 1 ≠ 0 := fun k _ ↦ by
  rw [show (k : K) + n + (-1 : K) + (-1 : K) + 1 = ((k + n - 1 : ℕ) : K) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring]; exact Nat.cast_ne_zero.mpr (by omega)
private lemma choose_neg_one_add_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    Ring.choose ((-1 : K) + n) n = 0 := by
  rw [show (-1 : K) + n = ((n - 1 : ℕ) : K) by rw [Nat.cast_sub hn]; push_cast; ring,
    Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
private lemma monic_and_natDegree_scale_jacobi {α β : K} {n : ℕ}
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (C ((jacobiPoly K α β n).coeff n)⁻¹ * jacobiPoly K α β n).Monic ∧
      (C ((jacobiPoly K α β n).coeff n)⁻¹ * jacobiPoly K α β n).natDegree = n := by
  have hcne := coeff_jacobiPoly_self_ne_zero α β n hreg
  have hdeg : (C ((jacobiPoly K α β n).coeff n)⁻¹ * jacobiPoly K α β n).natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hcne), natDegree_jacobiPoly α β n hreg]
  exact ⟨by rw [Monic, leadingCoeff, hdeg, coeff_C_mul, inv_mul_cancel₀ hcne], hdeg⟩
private lemma jacobiDiffOp_scale_jacobi (α β c : K) (n : ℕ) :
    jacobiDiffOp K α β (C c * jacobiPoly K α β n) =
      C (-((n : K) * ((n : K) + α + β + 1))) * (C c * jacobiPoly K α β n) := by
  rw [← smul_eq_C_mul, map_smul, jacobiDiffOp_jacobiPoly, smul_eq_C_mul, smul_eq_C_mul]; ring

/-- For `n ≥ 2`, `\tilde{P}_n^{(-1,-1)}` is the monic rescaling of `jacobiPoly K (-1) (-1) n`. -/
theorem sjPolyMM_eq_monic_jacobiPoly (γ : K) {n : ℕ} (hn : 2 ≤ n) :
    sjPolyMM K γ n = C ((jacobiPoly K (-1) (-1) n).coeff n)⁻¹ * jacobiPoly K (-1) (-1) n := by
  have hcast : (-1 : K) + n = ((n - 1 : ℕ) : K) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1),
      C ((Nat.choose (n - 1) k * Nat.choose (n - 1) (n - k) : ℕ) : K) *
        (X - 1) ^ (n - k) * (X + 1) ^ k = C ((2 : K) ^ n) * jacobiPoly K (-1) (-1) n := by
    rw [C_two_pow_mul_jacobiPoly]
    calc _ = ∑ k ∈ Finset.Icc 1 (n - 1),
          C (Ring.choose ((-1 : K) + n) k * Ring.choose ((-1 : K) + n) (n - k)) *
            (X - 1) ^ (n - k) * (X + 1) ^ k := Finset.sum_congr rfl fun k _ ↦ by
          rw [hcast, Ring.choose_natCast, Ring.choose_natCast, Nat.cast_mul]
      _ = _ := Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
          have := (Finset.mem_Icc.mp hk).2; omega)) fun k hk hnot ↦ by
        have h0 : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rcases (by have := Finset.mem_range.mp hk; simp only [Finset.mem_Icc] at hnot; omega :
            k = 0 ∨ k = n) with rfl | rfl <;> simp [hcast, Ring.choose_natCast, h0]
  rw [sjPolyMM_of_two_le K γ hn, smul_eq_C_mul, hsum, coeff_jacobiPoly_self, ← mul_assoc,
    ← map_mul]; congr 2
  rw [show (-1 : K) + (-1) + 2 * n = ((2 * n - 2 : ℕ) : K) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Ring.choose_natCast, inv_div, div_eq_mul_inv,
    mul_comm]
theorem monic_sjPolyMM (γ : K) (n : ℕ) : (sjPolyMM K γ n).Monic := by
  rcases n with _ | _ | m <;> [simp; simpa using monic_X_add_C γ;
    exact (sjPolyMM_eq_monic_jacobiPoly K γ (n := m + 2) (by omega)).symm ▸
      (monic_and_natDegree_scale_jacobi K (hreg_mm K (by omega))).1]
theorem natDegree_sjPolyMM (γ : K) (n : ℕ) : (sjPolyMM K γ n).natDegree = n := by
  rcases n with _ | _ | m <;> [simp; simp;
    exact (sjPolyMM_eq_monic_jacobiPoly K γ (n := m + 2) (by omega)).symm ▸
      (monic_and_natDegree_scale_jacobi K (hreg_mm K (by omega))).2]
theorem eval_one_sjPolyMM (γ : K) {n : ℕ} (hn : 2 ≤ n) : (sjPolyMM K γ n).eval 1 = 0 := by
  rw [sjPolyMM_eq_monic_jacobiPoly K γ hn, eval_mul, eval_one_jacobiPoly,
    choose_neg_one_add_eq_zero K (by omega), mul_zero]
theorem eval_neg_one_sjPolyMM (γ : K) {n : ℕ} (hn : 2 ≤ n) : (sjPolyMM K γ n).eval (-1) = 0 := by
  rw [sjPolyMM_eq_monic_jacobiPoly K γ hn, eval_mul, eval_neg_one_jacobiPoly,
    choose_neg_one_add_eq_zero K (by omega), mul_zero, mul_zero]
/-- Eigenfunction property of `\tilde{P}_n^{(-1,-1)}` (Proposition 1, Eq. (31)). -/
theorem jacobiDiffOp_sjPolyMM (γ : K) (n : ℕ) :
    jacobiDiffOp K (-1) (-1) (sjPolyMM K γ n) =
      C (-((n : K) * ((n : K) - 1))) * sjPolyMM K γ n := by
  rcases n with _ | _ | m
  · simp
  · rw [sjPolyMM_one, jacobiDiffOp_neg_one_apply]; simp
  · rw [sjPolyMM_eq_monic_jacobiPoly K γ (by omega), jacobiDiffOp_scale_jacobi]; congr 2; ring

/-- Monic Sobolev-Jacobi polynomials `\tilde{P}_n^{(-1,\beta)}(X)` (Eq. (45)). -/
def sjPolyBeta (β : K) : ℕ → K[X]
  | 0 => 1
  | 1 => X - 1
  | n => (Ring.choose (2 * (n : K) + β - 1) n)⁻¹ • ∑ k ∈ Finset.range (n + 1),
      C (Ring.choose ((n : K) - 1) k * Ring.choose ((n : K) + β) (n - k)) *
        (X - 1) ^ (n - k) * (X + 1) ^ k
@[simp] theorem sjPolyBeta_zero (β : K) : sjPolyBeta K β 0 = 1 := by rfl
@[simp] theorem sjPolyBeta_one (β : K) : sjPolyBeta K β 1 = X - 1 := by rfl
theorem sjPolyBeta_of_two_le (β : K) {n : ℕ} (hn : 2 ≤ n) :
    sjPolyBeta K β n = (Ring.choose (2 * (n : K) + β - 1) n)⁻¹ • ∑ k ∈ Finset.range (n + 1),
      C (Ring.choose ((n : K) - 1) k * Ring.choose ((n : K) + β) (n - k)) *
        (X - 1) ^ (n - k) * (X + 1) ^ k := by rcases n with _ | _ | m <;> [omega; omega; rfl]
/-- Substituting `n = 1` into the `n ≥ 2` formula of Eq. (45) recovers `X - 1` (Section 4). -/
theorem sjPolyBeta_one_eq_formula {β : K} (hβ : β + 1 ≠ 0) :
    sjPolyBeta K β 1 = (Ring.choose (2 * (1 : K) + β - 1) 1)⁻¹ • ∑ k ∈ Finset.range (1 + 1),
      C (Ring.choose ((1 : K) - 1) k * Ring.choose ((1 : K) + β) (1 - k)) *
        (X - 1) ^ (1 - k) * (X + 1) ^ k := by
  rw [sjPolyBeta_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_mul, sub_self, zero_mul, map_zero, add_zero, smul_eq_C_mul]
  rw [show (2 : K) + β - 1 = β + 1 by ring, show (1 : K) + β = β + 1 by ring,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ, map_one, one_mul]
/-- For `n ≥ 1`, `\tilde{P}_n^{(-1,\beta)}` is the monic rescaling of `jacobiPoly K (-1) β n`. -/
theorem sjPolyBeta_eq_monic_jacobiPoly (β : K) {n : ℕ} (hn : 1 ≤ n) (hβ1 : n = 1 → β + 1 ≠ 0) :
    sjPolyBeta K β n = C ((jacobiPoly K (-1) β n).coeff n)⁻¹ * jacobiPoly K (-1) β n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hinv : ((β + 1) / 2)⁻¹ * ((β + 1) / 2) = 1 :=
      inv_mul_cancel₀ (div_ne_zero (hβ1 rfl) two_ne_zero)
    have hc : (jacobiPoly K (-1) β 1).coeff 1 = (β + 1) / 2 := by
      rw [jacobiPoly_one]; simp only [coeff_add, coeff_C_mul_X, coeff_C, Nat.one_ne_zero,
        ↓reduceIte, add_zero]; ring
    rw [sjPolyBeta_one, hc, jacobiPoly_one, show (-1 : K) + β + 2 = β + 1 by ring,
      show (-1 : K) - β = -(β + 1) by ring, mul_add, ← mul_assoc, ← map_mul, ← map_mul, hinv,
      neg_div, mul_neg, hinv, map_neg, map_one]; ring
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        C (Ring.choose ((n : K) - 1) k * Ring.choose ((n : K) + β) (n - k)) *
          (X - 1) ^ (n - k) * (X + 1) ^ k = C ((2 : K) ^ n) * jacobiPoly K (-1) β n := by
      rw [C_two_pow_mul_jacobiPoly]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (-1 : K) + n = n - 1 by ring, show β + n = n + β by ring]
    rw [sjPolyBeta_of_two_le K β hgt, smul_eq_C_mul, hsum, coeff_jacobiPoly_self, ← mul_assoc,
      ← map_mul]; congr 2
    rw [show (-1 : K) + β + 2 * n = 2 * n + β - 1 by ring, inv_div, div_eq_mul_inv, mul_comm]
theorem monic_sjPolyBeta (β : K) (n : ℕ) (hreg : ∀ k < n, (k : K) + n + β ≠ 0) :
    (sjPolyBeta K β n).Monic := by
  rcases n with _ | _ | m <;> [simp; simpa using monic_X_sub_C (1 : K);
    exact (sjPolyBeta_eq_monic_jacobiPoly K β (n := m + 2) (by omega) (fun _ ↦ by omega)).symm ▸
      (monic_and_natDegree_scale_jacobi K (fun k hk ↦ by simpa [add_assoc] using hreg k hk)).1]
theorem natDegree_sjPolyBeta (β : K) (n : ℕ) (hreg : ∀ k < n, (k : K) + n + β ≠ 0) :
    (sjPolyBeta K β n).natDegree = n := by
  rcases n with _ | _ | m <;> [simp; simpa [sjPolyBeta_one] using natDegree_X_sub_C (1 : K);
    exact (sjPolyBeta_eq_monic_jacobiPoly K β (n := m + 2) (by omega) (fun _ ↦ by omega)).symm ▸
      (monic_and_natDegree_scale_jacobi K (fun k hk ↦ by simpa [add_assoc] using hreg k hk)).2]
theorem eval_one_sjPolyBeta (β : K) {n : ℕ} (hn : 1 ≤ n) : (sjPolyBeta K β n).eval 1 = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · rw [sjPolyBeta_eq_monic_jacobiPoly K β hn (fun h ↦ by omega), eval_mul, eval_one_jacobiPoly,
      choose_neg_one_add_eq_zero K hn, mul_zero]
/-- Eigenfunction property of `\tilde{P}_n^{(-1,\beta)}` (Proposition 1, Eq. (31)). -/
theorem jacobiDiffOp_sjPolyBeta (β : K) (n : ℕ) :
    jacobiDiffOp K (-1) β (sjPolyBeta K β n) =
      C (-((n : K) * ((n : K) + β))) * sjPolyBeta K β n := by
  rcases n with _ | _ | m
  · simp
  · rw [sjPolyBeta_one, jacobiDiffOp_neg_one_apply]
    simp only [derivative_sub, derivative_X, derivative_one, sub_zero, mul_zero, zero_add,
      mul_one, Nat.cast_one, one_mul, map_neg, map_add, map_one]; ring
  · rw [sjPolyBeta_eq_monic_jacobiPoly K β (by omega) (fun h ↦ by omega), jacobiDiffOp_scale_jacobi]
    congr 2; ring
end SJPolys

private lemma span_eq_top_of_monic_natDegree {K : Type*} [Field K] (P : ℕ → K[X])
    (hmonic : ∀ n, (P n).Monic) (hdeg : ∀ n, (P n).natDegree = n) :
    Submodule.span K (Set.range P) = ⊤ := by
  suffices ∀ d (q : K[X]), q.natDegree ≤ d → q ∈ Submodule.span K (Set.range P) from
    eq_top_iff.mpr fun p _ ↦ this p.natDegree p le_rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro q hqd; rcases eq_or_ne q 0 with rfl | hq0
  · exact Submodule.zero_mem _
  · set n := q.natDegree; set r := q - q.leadingCoeff • P n
    have hlc : (P n).coeff n = 1 := by simpa [hdeg n] using (hmonic n).coeff_natDegree
    have hrmem : r ∈ Submodule.span K (Set.range P) := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · exact hr0 ▸ Submodule.zero_mem _
      · refine ih r.natDegree ((lt_of_le_of_ne (natDegree_sub_le_iff_left (by
          rw [smul_eq_C_mul]; exact (natDegree_C_mul_le _ _).trans (hdeg n).le) |>.mpr le_rfl)
          fun heq ↦ leadingCoeff_ne_zero.mpr hr0 (by
            rw [leadingCoeff, heq]; change (q - q.leadingCoeff • P n).coeff n = 0
            simp only [smul_eq_C_mul, coeff_sub, coeff_C_mul, hlc, mul_one]
            exact sub_self _)).trans_le hqd) r le_rfl
    rw [show q = r + q.leadingCoeff • P n by simp [r]]
    exact Submodule.add_mem _ hrmem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
/-- Completeness of `\tilde{P}_n^{(-1,-1)}` in `K[X]` (Proposition 1). -/
theorem span_sjPolyMM_eq_top (K : Type*) [Field K] [CharZero K] (γ : K) :
    Submodule.span K (Set.range (sjPolyMM K γ)) = ⊤ :=
  span_eq_top_of_monic_natDegree (sjPolyMM K γ) (monic_sjPolyMM K γ) (natDegree_sjPolyMM K γ)
/-- Completeness of `\tilde{P}_n^{(-1,\beta)}` in `ℝ[X]` for `\beta > -1` (Proposition 1). -/
theorem span_sjPolyBeta_eq_top {β : ℝ} (hβ : -1 < β) :
    Submodule.span ℝ (Set.range (sjPolyBeta ℝ β)) = ⊤ := by
  have hreg : ∀ n : ℕ, ∀ k < n, (k : ℝ) + n + β ≠ 0 := fun n k hk ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact span_eq_top_of_monic_natDegree (sjPolyBeta ℝ β)
    (fun n ↦ monic_sjPolyBeta ℝ β n (hreg n)) (fun n ↦ natDegree_sjPolyBeta ℝ β n (hreg n))

private lemma integral_sobolev_orthog {w : ℝ} (hw : 0 ≤ w) {P Q : ℝ[X]} {lm ln : ℝ}
    (hne : lm ≠ ln) (hP : jacobiDiffOp ℝ (-1) (w - 1) P = C (-lm) * P)
    (hQ : jacobiDiffOp ℝ (-1) (w - 1) Q = C (-ln) * Q) (h1 : P.eval 1 = 0 ∧ Q.eval 1 = 0)
    (hm1 : w ≠ 0 ∨ (P.eval (-1) = 0 ∧ Q.eval (-1) = 0)) :
    ∫ x in (-1 : ℝ)..1, (x + 1) ^ w * P.derivative.eval x * Q.derivative.eval x = 0 := by
  let H : ℝ → ℝ := fun x ↦ (x + 1) ^ w *
    (lm * (P.eval x * Q.derivative.eval x) - ln * (P.derivative.eval x * Q.eval x))
  have hwc : Continuous fun x : ℝ ↦ (x + 1) ^ w :=
    (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hw
  have hcont : ContinuousOn H (Set.Icc (-1) 1) :=
    (hwc.mul ((continuous_const.mul (P.continuous.mul Q.derivative.continuous)).sub
      (continuous_const.mul (P.derivative.continuous.mul Q.continuous)))).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt H
      ((lm - ln) * ((x + 1) ^ w * P.derivative.eval x * Q.derivative.eval x)) x := by
    intro x hx; have hx1 : 0 < x + 1 := by linarith [hx.1]
    have hdw : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ w) (w * (x + 1) ^ (w - 1)) x :=
      (((hasDerivAt_id x).add_const 1).rpow_const (Or.inl hx1.ne')).congr_deriv (by simp)
    refine (hdw.mul (((P.hasDerivAt x).mul (Q.derivative.hasDerivAt x)).const_mul lm |>.sub
      (((P.derivative.hasDerivAt x).mul (Q.hasDerivAt x)).const_mul ln))).congr_deriv ?_
    have hrpow : (x + 1) ^ w = (x + 1) * (x + 1) ^ (w - 1) := by
      conv_lhs => rw [show w = 1 + (w - 1) by ring]
      rw [Real.rpow_add hx1, Real.rpow_one]
    let D (R : ℝ[X]) := (1 + x) * R.derivative.derivative.eval x + w * R.derivative.eval x
    have hev {R : ℝ[X]} {c : ℝ} (hR : jacobiDiffOp ℝ (-1) (w - 1) R = C (-c) * R) :
        (1 - x) * D R = -c * R.eval x := by
      have h := congrArg (eval x) hR; rw [jacobiDiffOp_neg_one_apply, sub_add_cancel] at h
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one] at h
      dsimp only [D]; linear_combination h
    have hbr := (mul_eq_zero.mp (show (1 - x) * (lm * P.eval x * D Q - ln * Q.eval x * D P) = 0 by
      linear_combination lm * P.eval x * hev hQ - ln * Q.eval x * hev hP)).resolve_left
      (sub_ne_zero.mpr hx.2.ne')
    dsimp only [D, Pi.mul_apply, Pi.sub_apply] at hbr ⊢
    rw [hrpow]; linear_combination (x + 1) ^ (w - 1) * hbr
  have hint : IntervalIntegrable (fun x ↦ (lm - ln) * ((x + 1) ^ w *
      P.derivative.eval x * Q.derivative.eval x)) volume (-1) 1 :=
    (continuous_const.mul ((hwc.mul P.derivative.continuous).mul
      Q.derivative.continuous)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint
  rw [intervalIntegral.integral_const_mul, show H 1 = 0 by simp [H, h1.1, h1.2],
    show H (-1) = 0 by rcases hm1 with hw0 | ⟨hp, hq⟩ <;> simp [H, Real.zero_rpow, *],
    sub_self] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr hne)
/-- Sobolev orthogonality of `\tilde{P}_n^{(-1,-1)}` under `\Phi_{A,B}^{(-1,-1)}` (Prop. 1). -/
theorem sobolevInnerMM_sjPolyMM_eq_zero {A B : ℝ} (hAB : A + B ≠ 0) {m n : ℕ} (hmn : m ≠ n) :
    sobolevInnerMM A B (sjPolyMM ℝ ((B - A) / (A + B)) m)
      (sjPolyMM ℝ ((B - A) / (A + B)) n) = 0 := by
  set γ := (B - A) / (A + B); wlog hlt : m < n generalizing m n
  · rw [sobolevInnerMM_symm]; exact this hmn.symm (by omega)
  rcases m with _ | _ | m'
  · rcases n with _ | _ | n'
    · omega
    · change sobolevInnerMM A B (sjPolyMM ℝ γ 0) (sjPolyMM ℝ γ 1) = 0
      rw [sobolevInnerMM_def]; simp only [sjPolyMM_zero, sjPolyMM_one, eval_one, eval_add, eval_X,
        eval_C, derivative_one, eval_zero, zero_mul, intervalIntegral.integral_zero, add_zero,
        mul_one]; dsimp only [γ]; field_simp [hAB]; ring
    · rw [sobolevInnerMM_def, eval_one_sjPolyMM ℝ γ (n := n' + 2) (by omega),
        eval_neg_one_sjPolyMM ℝ γ (n := n' + 2) (by omega)]; simp
  · have hn2 : 2 ≤ n := by omega
    rw [sobolevInnerMM_def, eval_one_sjPolyMM ℝ γ hn2, eval_neg_one_sjPolyMM ℝ γ hn2]
    simp only [sjPolyMM_one, mul_zero, add_zero, zero_add, derivative_add, derivative_X,
      derivative_C, eval_one, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (sjPolyMM ℝ γ n).hasDerivAt x)
      ((sjPolyMM ℝ γ n).derivative.continuous.intervalIntegrable _ _),
      eval_one_sjPolyMM ℝ γ hn2, eval_neg_one_sjPolyMM ℝ γ hn2, sub_self]
  · set m := m' + 2; obtain ⟨hm2, hn2⟩ : 2 ≤ m ∧ 2 ≤ n := ⟨by omega, by omega⟩
    have hne : (m : ℝ) * ((m : ℝ) - 1) ≠ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (m : ℝ) < n := Nat.cast_lt.mpr hlt; have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      intro h; nlinarith
    have hI := integral_sobolev_orthog (w := 0) le_rfl hne
      (by simpa using jacobiDiffOp_sjPolyMM ℝ γ m) (by simpa using jacobiDiffOp_sjPolyMM ℝ γ n)
      ⟨eval_one_sjPolyMM ℝ γ hm2, eval_one_sjPolyMM ℝ γ hn2⟩
      (Or.inr ⟨eval_neg_one_sjPolyMM ℝ γ hm2, eval_neg_one_sjPolyMM ℝ γ hn2⟩)
    rw [sobolevInnerMM_def, eval_one_sjPolyMM ℝ γ hm2, eval_neg_one_sjPolyMM ℝ γ hm2]
    simpa [Real.rpow_zero] using hI
/-- Sobolev orthogonality of `\tilde{P}_n^{(-1,\beta)}` under `\Phi_C^{(-1,\beta)}` (Prop. 1). -/
theorem sobolevInnerBeta_sjPolyBeta_eq_zero {β : ℝ} (hβ : -1 < β) (C : ℝ)
    {m n : ℕ} (hmn : m ≠ n) :
    sobolevInnerBeta β C (sjPolyBeta ℝ β m) (sjPolyBeta ℝ β n) = 0 := by
  wlog hlt : m < n generalizing m n
  · rw [sobolevInnerBeta_symm]; exact this hmn.symm (by omega)
  rcases m with _ | m'
  · rw [sobolevInnerBeta_def, eval_one_sjPolyBeta ℝ β (n := n) (by omega)]; simp
  · set m := m' + 1; obtain ⟨hm1, hn1⟩ : 1 ≤ m ∧ 1 ≤ n := ⟨by omega, by omega⟩
    have hne : (m : ℝ) * ((m : ℝ) + β) ≠ (n : ℝ) * ((n : ℝ) + β) := by
      have : (m : ℝ) < n := Nat.cast_lt.mpr hlt; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      intro h; nlinarith
    have hI := integral_sobolev_orthog (w := β + 1) (by linarith) hne
      (by simpa using jacobiDiffOp_sjPolyBeta ℝ β m) (by simpa using jacobiDiffOp_sjPolyBeta ℝ β n)
      ⟨eval_one_sjPolyBeta ℝ β hm1, eval_one_sjPolyBeta ℝ β hn1⟩ (Or.inl (by linarith))
    rw [sobolevInnerBeta_def, eval_one_sjPolyBeta ℝ β hm1]
    simp only [mul_zero, zero_mul, zero_add]; exact hI

/-! ### Euler Operator, Operator Splitting (Appendix A), and Kernel Characterization -/

section EulerSplit
variable (K : Type*) [CommRing K]
/-- The Euler operator `\hat{D}_x := \hat{x}\partial_x` on `K[X]` (L596). -/
def eulerOp : K[X] →ₗ[K] K[X] := mulXOp K ∘ₗ derivOp K
@[simp] theorem eulerOp_apply (p : K[X]) : eulerOp K p = X * p.derivative := by rfl
theorem eulerOp_X_pow (n : ℕ) : eulerOp K (X ^ n) = (n : K) • X ^ n := by
  rw [eulerOp_apply, derivative_X_pow, smul_eq_C_mul]
  cases n with | zero => simp | succ m => rw [Nat.add_sub_cancel, pow_succ']; ring
theorem coeff_eulerOp (p : K[X]) (k : ℕ) : (eulerOp K p).coeff k = (k : K) * p.coeff k := by
  rw [eulerOp_apply]; cases k with
  | zero => simp | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
/-- Auxiliary square identity `\hat{D}_x^2 = \hat{x}^2 \partial_x^2 + \hat{D}_x` (Eq. (48)). -/
theorem eulerOp_sq :
    eulerOp K ∘ₗ eulerOp K = (mulXOp K ∘ₗ mulXOp K) ∘ₗ (derivOp K ∘ₗ derivOp K) + eulerOp K :=
  LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, eulerOp_apply, mulXOp_apply,
      derivOp_apply, derivative_mul, derivative_X, one_mul]; ring
/-- Positive-sign diagonal operator `(\hat{D}_x - n)(\hat{D}_x + n + \alpha + \beta + 1)`. -/
def negDiagOp (α β : K) (n : ℕ) : K[X] →ₗ[K] K[X] :=
  (eulerOp K - (n : K) • LinearMap.id) ∘ₗ (eulerOp K + ((n : K) + α + β + 1) • LinearMap.id)
/-- Diagonal operator `F_n^{(\alpha,\beta)}(\hat{D}_x) = -negDiagOp K α β n` (L608–609). -/
def diagOp (α β : K) (n : ℕ) : K[X] →ₗ[K] K[X] := -negDiagOp K α β n
/-- Non-diagonal operator `N(\hat{x}, \partial_x) = \partial_x^2 + (\beta - \alpha)\partial_x`. -/
def nonDiagOp (α β : K) : K[X] →ₗ[K] K[X] := derivOp K ∘ₗ derivOp K + (β - α) • derivOp K
/-- Operator splitting of the Jacobi eigenequation (Eqs. (46) and (A1)). -/
theorem jacobiDiffOp_add_eigen_eq_diagOp_add_nonDiagOp (α β : K) (n : ℕ) :
    jacobiDiffOp K α β + ((n : K) * ((n : K) + α + β + 1)) • LinearMap.id =
      diagOp K α β n + nonDiagOp K α β :=
  LinearMap.ext fun p ↦ by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, jacobiDiffOp_apply,
      diagOp, negDiagOp, nonDiagOp, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      derivOp_apply, eulerOp_apply, smul_eq_C_mul, derivative_mul, derivative_X, derivative_C,
      derivative_one, one_mul, map_add, map_sub, map_mul, map_one, map_ofNat]; ring
/-- Monomial eigenvalue of `negDiagOp K α β n` on `X ^ k`. -/
def negDiagEigen (α β : K) (n k : ℕ) : K := ((k : K) - n) * ((k : K) + n + α + β + 1)
theorem coeff_negDiagOp (α β : K) (n : ℕ) (p : K[X]) (k : ℕ) :
    (negDiagOp K α β n p).coeff k = negDiagEigen K α β n k * p.coeff k := by
  simp only [negDiagOp, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, coeff_sub, coeff_add, coeff_eulerOp,
    smul_eq_C_mul, coeff_C_mul, negDiagEigen]; ring
/-- Auxiliary annihilation relation `F_n^{(\alpha,\beta)}(\hat{D}_x) X^n = 0` (Eq. (50)). -/
theorem diagOp_X_pow_self (α β : K) (n : ℕ) : diagOp K α β n (X ^ n) = 0 := by
  ext k; simp only [diagOp, LinearMap.neg_apply, coeff_neg, coeff_negDiagOp, negDiagEigen,
    coeff_X_pow, coeff_zero]
  by_cases hkn : k = n <;> [subst hkn; skip] <;> simp [*]
end EulerSplit

/-- Note 3a witness (Prop. 2): `\alpha = \beta = -1, n = 1` has `1 ∈ ker` yet `\alpha+\beta+1 ≠ 0`.
-/
theorem negDiagOp_ker_counterexample_mm (K : Type*) [Field K] [CharZero K] :
    (-1 : K) + (-1) + 1 ≠ 0 ∧ (1 : K[X]) ∈ LinearMap.ker (negDiagOp K (-1) (-1) 1) ∧
      (1 : K[X]) ∉ Submodule.span K {(X : K[X]) ^ 1} := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [LinearMap.mem_ker]; ext k; rw [coeff_negDiagOp, coeff_zero, coeff_one]
    by_cases hk : k = 0 <;> [subst hk; skip] <;> simp [negDiagEigen, *]
  · rw [pow_one, Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have := congrArg (fun p : K[X] ↦ p.coeff 0) hc; simp [smul_eq_C_mul] at this
/-- Note 3b witness (Prop. 2): `\alpha = -1, \beta = 0, n = 1` has `1 ∉ ker`
yet `\alpha + \beta + 1 = 0`. -/
theorem negDiagOp_ker_counterexample_sum_neg_one (K : Type*) [Field K] [CharZero K] :
    (-1 : K) + 0 + 1 = 0 ∧ (1 : K[X]) ∉ LinearMap.ker (negDiagOp K (-1) 0 1) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have := congrArg (fun p : K[X] ↦ p.coeff 0) (LinearMap.mem_ker.mp h)
  rw [coeff_negDiagOp, coeff_zero, AddMonoidAlgebra.coeff_one_zero] at this
  norm_num [negDiagEigen] at this
/-- Exact repaired kernel of `(D_x - n)(D_x + n + \alpha + \beta + 1)` for `\alpha, \beta ≥ -1`. -/
theorem ker_negDiagOp_eq {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    LinearMap.ker (negDiagOp ℝ α β n) =
      if α = -1 ∧ β = -1 ∧ n ≤ 1 then Submodule.span ℝ {(1 : ℝ[X]), X}
      else Submodule.span ℝ {X ^ n} := by
  have hmem (p : ℝ[X]) : p ∈ LinearMap.ker (negDiagOp ℝ α β n) ↔
      ∀ k, negDiagEigen ℝ α β n k * p.coeff k = 0 := by
    rw [LinearMap.mem_ker, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; simp [coeff_negDiagOp]
  split_ifs with hspec
  · rcases hspec with ⟨rfl, rfl, hn⟩; ext p; rw [hmem, Submodule.mem_span_pair]
    refine ⟨fun hp ↦ ⟨p.coeff 0, p.coeff 1, ?_⟩, fun ⟨a, b, hp⟩ k ↦ ?_⟩
    · ext k; rcases k with _ | _ | m <;> [simp [smul_eq_C_mul]; simp [smul_eq_C_mul]; skip]
      simp only [smul_eq_C_mul, coeff_add, coeff_C_mul, coeff_one, coeff_X,
        show m + 2 ≠ 0 by omega, show 1 ≠ m + 2 by omega, ↓reduceIte, mul_zero, add_zero]
      have : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
      exact ((mul_eq_zero.mp (hp (m + 2))).resolve_left (mul_ne_zero (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))).symm
    · subst hp; rcases lt_or_ge k 2 with hk | hk
      · rcases (by omega : k = n ∨ k + n = 1) with rfl | hkn
        · simp [negDiagEigen]
        · have : (k : ℝ) + n = 1 := by exact_mod_cast hkn
          rw [negDiagEigen, show (k : ℝ) + n + -1 + -1 + 1 = 0 by linarith]; simp
      · simp [smul_eq_C_mul, coeff_C, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega]
  · ext p; rw [hmem, Submodule.mem_span_singleton]
    refine ⟨fun hp ↦ ⟨p.coeff n, ?_⟩, fun ⟨c, hp⟩ k ↦ ?_⟩
    · ext k; simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp only [hkn, ↓reduceIte, mul_zero]
        refine ((mul_eq_zero.mp (hp k)).resolve_left (mul_ne_zero
          (sub_ne_zero.mpr (Nat.cast_injective.ne hkn)) fun h0 ↦ ?_)).symm
        have hkn1 : k + n ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) + n ≤ 1)
        have : (k : ℝ) + n = 1 := by exact_mod_cast (by omega : k + n = 1)
        exact hspec ⟨by linarith, by linarith, by omega⟩
    · subst hp; simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkn : k = n <;> [subst hkn; skip] <;> simp [negDiagEigen, *]

/-! ### Gurappa-Panigrahi Construction (Proposition 2, Eq. (53)) -/

private lemma coeff_diagPoly {K : Type*} [CommRing K] (w : ℕ → K) (p : K[X]) (j : ℕ) :
    (p.sum fun k c ↦ monomial k (w k * c)).coeff j = w j * p.coeff j := by
  rw [Polynomial.sum_def, finsetSum_coeff]; by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j] <;> simp +contextual [coeff_monomial, hj]
  · rw [Finset.sum_eq_zero, mem_support_iff.not.mp hj |> not_not.mp, mul_zero]
    intro k hk; simp [coeff_monomial, show k ≠ j from fun h ↦ hj (h ▸ hk)]
private def diagLinearMap {K : Type*} [CommRing K] (w : ℕ → K) : K[X] →ₗ[K] K[X] where
  toFun p := p.sum fun k c ↦ monomial k (w k * c)
  map_add' _ _ := by
    ext j
    rw [coeff_add, coeff_diagPoly, coeff_diagPoly, coeff_diagPoly, coeff_add]; ring
  map_smul' _ _ := by
    ext j
    dsimp only [RingHom.id_apply]
    rw [smul_eq_C_mul, smul_eq_C_mul, coeff_C_mul, coeff_diagPoly, coeff_diagPoly, coeff_C_mul]
    ring
private lemma coeff_diagLinearMap {K : Type*} [CommRing K] (w : ℕ → K) (p : K[X]) (j : ℕ) :
    (diagLinearMap w p).coeff j = w j * p.coeff j := coeff_diagPoly w p j
private lemma coeff_nonDiagOp_eq_zero_of_ge {K : Type*} [CommRing K] (α β : K) {p : K[X]} {d : ℕ}
    (hp : ∀ k, d < k → p.coeff k = 0) {k : ℕ} (hk : d ≤ k) : (nonDiagOp K α β p).coeff k = 0 := by
  simp only [nonDiagOp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    derivOp_apply, smul_eq_C_mul, coeff_add, coeff_C_mul, coeff_derivative]
  rw [hp (k + 2) (by omega), hp (k + 1) (by omega)]; simp

section GPField
variable (K : Type*) [Field K]
/-- Completed inverse of `negDiagOp K α β n`: `(negDiagEigen)⁻¹` off kernel, `\varphi k` on it. -/
def negDiagOpInvComplete (α β : K) (n : ℕ) (φ : ℕ → K) : K[X] →ₗ[K] K[X] :=
  diagLinearMap fun k ↦ by
    classical exact if negDiagEigen K α β n k = 0 then φ k else (negDiagEigen K α β n k)⁻¹
theorem coeff_negDiagOpInvComplete_of_ne_zero {α β : K} {n k : ℕ}
    (h : negDiagEigen K α β n k ≠ 0) (φ : ℕ → K) (p : K[X]) :
    (negDiagOpInvComplete K α β n φ p).coeff k = (negDiagEigen K α β n k)⁻¹ * p.coeff k := by
  rw [negDiagOpInvComplete, coeff_diagLinearMap]; simp [h]
theorem coeff_negDiagOpInvComplete_of_eq_zero {α β : K} {n k : ℕ}
    (h : negDiagEigen K α β n k = 0) (φ : ℕ → K) (p : K[X]) :
    (negDiagOpInvComplete K α β n φ p).coeff k = φ k * p.coeff k := by
  rw [negDiagOpInvComplete, coeff_diagLinearMap]; simp [h]
private lemma coeff_negDiagOpInvComplete_eq_zero {α β : K} {n k : ℕ} {φ : ℕ → K} {p : K[X]}
    (hp : p.coeff k = 0) : (negDiagOpInvComplete K α β n φ p).coeff k = 0 := by
  rw [negDiagOpInvComplete, coeff_diagLinearMap, hp, mul_zero]
/-- Gurappa-Panigrahi polynomial with kernel completion `\varphi : ℕ → K` (Eq. (53)). -/
def gpJacobiPolyWith (α β : K) (n : ℕ) (φ : ℕ → K) : K[X] :=
  ∑ m ∈ Finset.range (n + 1), (negDiagOpInvComplete K α β n φ ∘ₗ nonDiagOp K α β)^[m] (X ^ n)
/-- Canonical Gurappa-Panigrahi polynomial with identity kernel completion (Eq. (53)). -/
def gpJacobiPoly (α β : K) (n : ℕ) : K[X] := gpJacobiPolyWith K α β n (fun _ ↦ 1)
theorem gpJacobiPoly_def (α β : K) (n : ℕ) :
    gpJacobiPoly K α β n = gpJacobiPolyWith K α β n (fun _ ↦ 1) := by rfl
private lemma coeff_gpStep_iterate_eq_zero (α β : K) (n : ℕ) (φ : ℕ → K) : ∀ m k, n < k + m →
    ((negDiagOpInvComplete K α β n φ ∘ₗ nonDiagOp K α β)^[m] (X ^ n)).coeff k = 0 := by
  intro m; induction m with
  | zero => intro k hk; rw [Function.iterate_zero_apply, coeff_X_pow]; simp [show k ≠ n by omega]
  | succ m ih =>
    intro k hk; rw [Function.iterate_succ_apply', LinearMap.comp_apply]
    refine coeff_negDiagOpInvComplete_eq_zero K ?_
    rcases lt_or_ge n m with hnm | hnm
    · rw [show (negDiagOpInvComplete K α β n φ ∘ₗ nonDiagOp K α β)^[m] (X ^ n) = 0 from by
        ext j; rw [coeff_zero]; exact ih j (by omega), map_zero, coeff_zero]
    · exact coeff_nonDiagOp_eq_zero_of_ge α β (d := n - m) (fun j hj ↦ ih j (by omega)) (by omega)
private lemma coeff_nonDiagOp_gpStep_eq_zero (α β : K) (n m : ℕ) (φ : ℕ → K) {k : ℕ}
    (hk : n ≤ k) : (nonDiagOp K α β
      ((negDiagOpInvComplete K α β n φ ∘ₗ nonDiagOp K α β)^[m] (X ^ n))).coeff k = 0 :=
  coeff_nonDiagOp_eq_zero_of_ge α β (d := n)
    (fun j hj ↦ coeff_gpStep_iterate_eq_zero K α β n φ m j (by omega)) hk
private lemma gpJacobiPolyWith_natDegree_and_coeff (α β : K) (n : ℕ) (φ : ℕ → K) :
    (gpJacobiPolyWith K α β n φ).natDegree = n ∧ (gpJacobiPolyWith K α β n φ).coeff n = 1 := by
  have hdeg : (gpJacobiPolyWith K α β n φ).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [gpJacobiPolyWith, finsetSum_coeff]
      exact Finset.sum_eq_zero fun m _ ↦ coeff_gpStep_iterate_eq_zero K α β n φ m k (by omega)
  have hcn : (gpJacobiPolyWith K α β n φ).coeff n = 1 := by
    rw [gpJacobiPolyWith, finsetSum_coeff, Finset.sum_range_succ',
      Finset.sum_eq_zero fun m _ ↦ coeff_gpStep_iterate_eq_zero K α β n φ (m + 1) n (by omega),
      zero_add, Function.iterate_zero_apply, coeff_X_pow_self]
  exact ⟨le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero)), hcn⟩
/-- `gpJacobiPolyWith` is monic of degree `n` for all parameters and kernel completions. -/
theorem monic_gpJacobiPolyWith (α β : K) (n : ℕ) (φ : ℕ → K) :
    (gpJacobiPolyWith K α β n φ).Monic := by
  rcases gpJacobiPolyWith_natDegree_and_coeff K α β n φ with ⟨hnd, hcn⟩
  rw [Monic, leadingCoeff, hnd, hcn]
theorem natDegree_gpJacobiPolyWith (α β : K) (n : ℕ) (φ : ℕ → K) :
    (gpJacobiPolyWith K α β n φ).natDegree = n :=
  (gpJacobiPolyWith_natDegree_and_coeff K α β n φ).1
private lemma gpJacobiPolyWith_mm_one (φ : ℕ → K) : gpJacobiPolyWith K (-1) (-1) 1 φ = X := by
  rw [gpJacobiPolyWith, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp [show nonDiagOp K (-1) (-1) X = 0 by simp [nonDiagOp, derivative_X]]
end GPField

section GPCharZero
variable (K : Type*) [Field K] [CharZero K]
/-- Algebraic Gurappa-Panigrahi eigenfunction theorem (Proposition 2). -/
theorem jacobiDiffOp_gpJacobiPolyWith_of_reg {α β : K} {n : ℕ}
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) (φ : ℕ → K) :
    jacobiDiffOp K α β (gpJacobiPolyWith K α β n φ) =
      C (-((n : K) * ((n : K) + α + β + 1))) * gpJacobiPolyWith K α β n φ := by
  set T := negDiagOpInvComplete K α β n φ ∘ₗ nonDiagOp K α β
  have hstep : ∀ m, negDiagOp K α β n (T^[m + 1] (X ^ n)) = nonDiagOp K α β (T^[m] (X ^ n)) := by
    intro m; ext k; rw [Function.iterate_succ_apply', coeff_negDiagOp, LinearMap.comp_apply]
    by_cases hkn : k < n
    · have heig : negDiagEigen K α β n k ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hkn.ne)) (hreg k hkn)
      rw [coeff_negDiagOpInvComplete_of_ne_zero K heig, ← mul_assoc, mul_inv_cancel₀ heig, one_mul]
    · have hz := coeff_nonDiagOp_gpStep_eq_zero K α β n m φ (by omega : n ≤ k)
      rw [coeff_negDiagOpInvComplete_eq_zero K hz, mul_zero, hz]
  have hbot : negDiagOp K α β n (X ^ n) = 0 :=
    neg_eq_zero.mp (by simpa [diagOp] using diagOp_X_pow_self K α β n)
  have hsum : (diagOp K α β n + nonDiagOp K α β) (gpJacobiPolyWith K α β n φ) = 0 := by
    rw [show gpJacobiPolyWith K α β n φ = ∑ m ∈ Finset.range (n + 1), T^[m] (X ^ n) from rfl,
      map_sum, Finset.sum_congr rfl fun m _ ↦ by
        rw [LinearMap.add_apply, diagOp, LinearMap.neg_apply, ← hstep m, add_comm,
          ← sub_eq_add_neg],
      Finset.sum_range_sub (fun m ↦ negDiagOp K α β n (T^[m] (X ^ n))) (n + 1),
      show T^[n + 1] (X ^ n) = 0 from by
        ext k; rw [coeff_zero]; exact coeff_gpStep_iterate_eq_zero K α β n φ (n + 1) k (by omega),
      map_zero, Function.iterate_zero_apply, hbot, sub_self]
  have hsplit := congrArg (fun f : K[X] →ₗ[K] K[X] ↦ f (gpJacobiPolyWith K α β n φ))
    (jacobiDiffOp_add_eigen_eq_diagOp_add_nonDiagOp K α β n)
  rw [hsum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_C_mul] at hsplit
  rw [map_neg]; linear_combination hsplit
/-- Identification of `gpJacobiPoly` with monic `jacobiPoly` (Proposition 2, Eq. (53)). -/
theorem gpJacobiPoly_eq_monic_jacobiPoly (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    gpJacobiPoly K α β n = C ((jacobiPoly K α β n).coeff n)⁻¹ * jacobiPoly K α β n := by
  have heig := jacobiDiffOp_gpJacobiPolyWith_of_reg K hreg (fun _ ↦ 1)
  rw [← gpJacobiPoly_def, jacobiDiffOp_apply, map_neg] at heig
  rcases gpJacobiPolyWith_natDegree_and_coeff K α β n (fun _ ↦ 1) with ⟨hdeg, hmon⟩
  rw [← gpJacobiPoly_def] at hdeg hmon
  have huniq := eq_C_mul_jacobiPoly_of_ode α β n hreg hdeg.le (by linear_combination heig)
  rwa [hmon, one_div] at huniq
/-- For `\alpha = \beta = -1`, `gpJacobiPoly K (-1) (-1) n = sjPolyMM K 0 n` (Proposition 2). -/
theorem gpJacobiPoly_eq_sjPolyMM_zero (n : ℕ) : gpJacobiPoly K (-1) (-1) n = sjPolyMM K 0 n := by
  rcases n with _ | _ | m
  · simp [gpJacobiPoly, gpJacobiPolyWith]
  · rw [gpJacobiPoly_def, gpJacobiPolyWith_mm_one, sjPolyMM_one, map_zero, add_zero]
  · rw [gpJacobiPoly_eq_monic_jacobiPoly K (-1) (-1) (m + 2) (hreg_mm K (by omega)),
      sjPolyMM_eq_monic_jacobiPoly K 0 (by omega)]
end GPCharZero

private lemma reg_of_ge_neg_one {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β) {n : ℕ}
    (hspec : ¬ (α = -1 ∧ β = -1 ∧ n = 1)) : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := by
  intro k hk h0
  have hkn : k + n ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) + n ≤ 1)
  obtain ⟨rfl, rfl⟩ : n = 1 ∧ k = 0 := ⟨by omega, by omega⟩
  norm_num at h0; exact hspec ⟨by linarith, by linarith, rfl⟩
/-- Independence of `gpJacobiPolyWith` from kernel completion `\varphi` (`\alpha, \beta ≥ -1`). -/
theorem gpJacobiPolyWith_indep_completion {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β)
    (n : ℕ) (φ₁ φ₂ : ℕ → ℝ) : gpJacobiPolyWith ℝ α β n φ₁ = gpJacobiPolyWith ℝ α β n φ₂ := by
  by_cases hspec : α = -1 ∧ β = -1 ∧ n = 1
  · rcases hspec with ⟨rfl, rfl, rfl⟩; rw [gpJacobiPolyWith_mm_one, gpJacobiPolyWith_mm_one]
  · have hreg := reg_of_ge_neg_one hα hβ hspec
    have hiter : ∀ m, (negDiagOpInvComplete ℝ α β n φ₁ ∘ₗ nonDiagOp ℝ α β)^[m] (X ^ n) =
        (negDiagOpInvComplete ℝ α β n φ₂ ∘ₗ nonDiagOp ℝ α β)^[m] (X ^ n) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; ext k
        simp only [LinearMap.comp_apply]
        by_cases hkn : k < n
        · have heig : negDiagEigen ℝ α β n k ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hkn.ne)) (hreg k hkn)
          rw [coeff_negDiagOpInvComplete_of_ne_zero ℝ heig,
            coeff_negDiagOpInvComplete_of_ne_zero ℝ heig]
        · have hz := coeff_nonDiagOp_gpStep_eq_zero ℝ α β n m φ₂ (by omega : n ≤ k)
          rw [coeff_negDiagOpInvComplete_eq_zero ℝ hz, coeff_negDiagOpInvComplete_eq_zero ℝ hz]
    rw [gpJacobiPolyWith, gpJacobiPolyWith]; exact Finset.sum_congr rfl fun m _ ↦ hiter m
/-- Eigenfunction property of `gpJacobiPoly ℝ α β n` for all `\alpha, \beta ≥ -1` (Prop. 2). -/
theorem jacobiDiffOp_gpJacobiPoly {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β) (n : ℕ) :
    jacobiDiffOp ℝ α β (gpJacobiPoly ℝ α β n) =
      C (-((n : ℝ) * ((n : ℝ) + α + β + 1))) * gpJacobiPoly ℝ α β n := by
  by_cases hspec : α = -1 ∧ β = -1 ∧ n = 1
  · rcases hspec with ⟨rfl, rfl, rfl⟩
    rw [gpJacobiPoly_def, gpJacobiPolyWith_mm_one, jacobiDiffOp_neg_one_apply]; simp
  · exact jacobiDiffOp_gpJacobiPolyWith_of_reg ℝ (reg_of_ge_neg_one hα hβ hspec) (fun _ ↦ 1)
/-- For `\alpha, \beta > -1`, `gpJacobiPoly ℝ α β n` equals monic `jacobiPoly` (Proposition 2). -/
theorem gpJacobiPoly_eq_monic_jacobiPoly_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gpJacobiPoly ℝ α β n = C ((jacobiPoly ℝ α β n).coeff n)⁻¹ * jacobiPoly ℝ α β n :=
  gpJacobiPoly_eq_monic_jacobiPoly ℝ α β n (reg_of_ge_neg_one hα.le hβ.le fun h ↦ by linarith)
/-- For `\alpha = -1, \beta > -1`, `gpJacobiPoly ℝ (-1) β n = sjPolyBeta ℝ β n` (Proposition 2). -/
theorem gpJacobiPoly_eq_sjPolyBeta {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    gpJacobiPoly ℝ (-1) β n = sjPolyBeta ℝ β n := by
  rcases n with _ | m
  · simp [gpJacobiPoly, gpJacobiPolyWith]
  · rw [gpJacobiPoly_eq_monic_jacobiPoly ℝ (-1) β (m + 1)
      (reg_of_ge_neg_one le_rfl hβ.le fun h ↦ by linarith),
      sjPolyBeta_eq_monic_jacobiPoly ℝ β (by omega) (fun _ ↦ by linarith)]

end Papers.arxiv_1810_09793
