module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Reverse Markov- and
   Bernstein-type inequalities for incomplete polynomials", arXiv:1809.07733 (v1),
   https://arxiv.org/abs/1809.07733. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Incomplete Polynomials, Variation Norms, Müntz Spaces, and Exterior Growth Bounds

Foundational definitions and Chebyshev-type exterior and subinterval decay estimates for real
algebraic and incomplete polynomials, proved under standard Lean axioms.

## Main declarations

- `polyDegLe`: the set $\mathcal{P}_k$ of real algebraic polynomials of degree at most $k$.
- `incompletePoly`: the set $\mathcal{P}_{n,k}$ of nonzero real polynomials of degree at most
  $n + k$ having root multiplicity exactly $n + 1$ at $0$, together with the factorization
  $P(x) = x^{n+1} R(x)$ ($R \in \mathcal{P}_{k-1}$, $R(0) \neq 0$) and derivative factorization
  $P'(x) = x^n Q(x)$ ($Q \in \mathcal{P}_{k-1}$).
- `supNormOn`, `totalVariationIcc`: the uniform supremum norm $\|f\|_A = \sup_{x \in A} |f(x)|$ and
  interval total variation $V_a^b(f) = \int_a^b |f'(x)|\,dx$, with compactness attainment and
  positivity properties on nondegenerate intervals.
- `openUnitDiameterDisk`, `muntzSpace`, `alphaNode`, `gammaNode`: the open disk in $\mathbb{C}$
  with diameter $(0, 1)$, the Müntz polynomial subspace
  $\mathrm{span}\{x^\nu, x^{\nu+1}, \dots, x^{\nu+\kappa}\}$, and the shifted Chebyshev node upper
  bounds $\alpha_j$ and $\gamma_j$.
- `lemma_3_1`, `lemma_3_2`, `lemma_3_3`, `lemma_3_4`, `lemma_3_5`: exterior Chebyshev growth
  inequalities on $[-1, 1]$ and $[a, b]$, and weighted subinterval decay bounds on
  $[0, 1 - 10k/n]$.

## Source correspondence

- Section 1 (`main.tex`, lines 81–89):
  - $\mathcal{P}_k$: `polyDegLe`, `mem_polyDegLe_iff`, `mem_polyDegLe_iff_degree_le`,
    `mem_polyDegLe_iff_coeff_eq_zero`.
  - $\mathcal{P}_{n,k}$ and factorization $P(x) = x^{n+1} R(x)$: `incompletePoly`,
    `mem_incompletePoly_iff_exists_mul`, `derivative_factor_of_mem_incompletePoly`.
  - $\|f\|_A$ and $V_a^b(f)$: `supNormOn`, `totalVariationIcc`,
    `abs_eval_one_le_totalVariationIcc_of_mem_incompletePoly`.
- Section 3 (`main.tex`, lines 110–181, 201–241):
  - Lemma 3.1: `lemma_3_1`.
  - Lemma 3.2: `lemma_3_2`.
  - Lemma 3.3: `lemma_3_3`.
  - Lemma 3.4: `lemma_3_4`.
  - Lemma 3.5: `lemma_3_5`.
  - Open disk with diameter $(0, 1)$: `openUnitDiameterDisk`.
  - Nodes $\alpha_j$ and $\gamma_j$: `alphaNode`, `gammaNode`, `one_sub_gammaNode_ge`.
  - Müntz space $\mathrm{span}\{x^\nu, \dots, x^{\nu+\kappa}\}$: `muntzSpace`,
    `mem_muntzSpace_iff`.
-/

public section

namespace Papers.arxiv_1809_07733

open Polynomial

/-! ### Polynomial degree bounds and incomplete polynomials -/

/-- The set $\mathcal{P}_k$ of real algebraic polynomials of degree at most $k$. -/
def polyDegLe (k : ℕ) : Set ℝ[X] :=
  {P : ℝ[X] | P.natDegree ≤ k}

/-- Definitional unfolding of `polyDegLe`. -/
theorem polyDegLe_def (k : ℕ) : polyDegLe k = {P : ℝ[X] | P.natDegree ≤ k} := by
  rfl

/-- Membership in `polyDegLe k` is equivalent to `P.natDegree ≤ k`. -/
@[simp, grind =]
theorem mem_polyDegLe_iff {k : ℕ} {P : ℝ[X]} : P ∈ polyDegLe k ↔ P.natDegree ≤ k := by
  rfl

/-- Membership in `polyDegLe k` is equivalent to `P.degree ≤ k` in `WithBot ℕ`. -/
theorem mem_polyDegLe_iff_degree_le {k : ℕ} {P : ℝ[X]} :
    P ∈ polyDegLe k ↔ P.degree ≤ (k : WithBot ℕ) := by
  rw [mem_polyDegLe_iff]
  exact natDegree_le_iff_degree_le

/-- Membership in `polyDegLe k` is equivalent to vanishing of all coefficients above degree $k$. -/
theorem mem_polyDegLe_iff_coeff_eq_zero {k : ℕ} {P : ℝ[X]} :
    P ∈ polyDegLe k ↔ ∀ j > k, P.coeff j = 0 := by
  rw [mem_polyDegLe_iff]
  exact natDegree_le_iff_coeff_eq_zero

/-- The zero polynomial belongs to `polyDegLe k` for every $k$. -/
theorem zero_mem_polyDegLe (k : ℕ) : (0 : ℝ[X]) ∈ polyDegLe k := by
  simp

/-- Every constant polynomial belongs to `polyDegLe k`. -/
theorem C_mem_polyDegLe (c : ℝ) (k : ℕ) : C c ∈ polyDegLe k := by
  simp

/-- A monomial $X^j$ with $j \le k$ belongs to `polyDegLe k`. -/
theorem X_pow_mem_polyDegLe {j k : ℕ} (hjk : j ≤ k) : (X : ℝ[X]) ^ j ∈ polyDegLe k := by
  simpa using hjk

/-- Monotonicity of `polyDegLe` in the degree bound. -/
theorem polyDegLe_mono {j k : ℕ} (hjk : j ≤ k) : polyDegLe j ⊆ polyDegLe k := by
  intro P hP
  rw [mem_polyDegLe_iff] at hP ⊢
  exact le_trans hP hjk

/-- Closure of `polyDegLe k` under addition. -/
theorem add_mem_polyDegLe {k : ℕ} {P Q : ℝ[X]} (hP : P ∈ polyDegLe k) (hQ : Q ∈ polyDegLe k) :
    P + Q ∈ polyDegLe k := by
  rw [mem_polyDegLe_iff] at hP hQ ⊢
  exact (natDegree_add_le P Q).trans (max_le hP hQ)

/-- Closure of `polyDegLe k` under scalar multiplication. -/
theorem smul_mem_polyDegLe {k : ℕ} (c : ℝ) {P : ℝ[X]} (hP : P ∈ polyDegLe k) :
    c • P ∈ polyDegLe k := by
  rw [mem_polyDegLe_iff] at hP ⊢
  exact (natDegree_smul_le c P).trans hP

/-- Product degree bound for `polyDegLe`. -/
theorem mul_mem_polyDegLe {j k : ℕ} {P Q : ℝ[X]} (hP : P ∈ polyDegLe j) (hQ : Q ∈ polyDegLe k) :
    P * Q ∈ polyDegLe (j + k) := by
  rw [mem_polyDegLe_iff] at hP hQ ⊢
  exact natDegree_mul_le.trans (Nat.add_le_add hP hQ)

/-- The set $\mathcal{P}_{n,k}$ of nonzero real algebraic polynomials of degree at most $n + k$
having root multiplicity exactly $n + 1$ at $0$. -/
def incompletePoly (n k : ℕ) : Set ℝ[X] :=
  {P : ℝ[X] | P ≠ 0 ∧ P.natDegree ≤ n + k ∧ P.rootMultiplicity 0 = n + 1}

/-- Definitional unfolding of `incompletePoly`. -/
theorem incompletePoly_def (n k : ℕ) :
    incompletePoly n k =
      {P : ℝ[X] | P ≠ 0 ∧ P.natDegree ≤ n + k ∧ P.rootMultiplicity 0 = n + 1} := by
  rfl

/-- Membership in `incompletePoly n k` unfolds to nonvanishing, degree at most $n + k$, and root
multiplicity $n + 1$ at $0$. -/
@[simp, grind =]
theorem mem_incompletePoly_iff {n k : ℕ} {P : ℝ[X]} :
    P ∈ incompletePoly n k ↔ P ≠ 0 ∧ P.natDegree ≤ n + k ∧ P.rootMultiplicity 0 = n + 1 := by
  rfl

/-- When $k = 0$, no nonzero polynomial of degree at most $n$ can vanish at $0$ to order $n + 1$. -/
theorem incompletePoly_eq_empty_of_eq_zero (n : ℕ) : incompletePoly n 0 = ∅ := by
  ext P
  simp only [mem_incompletePoly_iff, Nat.add_zero, Set.mem_empty_iff_false, iff_false, not_and]
  intro hP hdeg hmult
  have hdvd : (X : ℝ[X]) ^ (n + 1) ∣ P := by
    simpa [← hmult] using pow_rootMultiplicity_dvd P (0 : ℝ)
  have hle : n + 1 ≤ P.natDegree := by
    simpa using Polynomial.natDegree_le_of_dvd hdvd hP
  omega

/-- Every polynomial in `incompletePoly n k` is nonzero. -/
theorem ne_zero_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]} (hP : P ∈ incompletePoly n k) :
    P ≠ 0 :=
  (mem_incompletePoly_iff.mp hP).1

/-- For $k \ge 1$, a polynomial belongs to `incompletePoly n k` if and only if it factors as
$P = X^{n+1} R$ with $R \in \mathcal{P}_{k-1}$ and $R(0) \neq 0$. -/
theorem mem_incompletePoly_iff_exists_mul {n k : ℕ} (hk : 1 ≤ k) {P : ℝ[X]} :
    P ∈ incompletePoly n k ↔ ∃ R ∈ polyDegLe (k - 1), R.eval 0 ≠ 0 ∧ P = X ^ (n + 1) * R := by
  rw [mem_incompletePoly_iff]
  constructor
  · rintro ⟨hP, hdeg, hmult⟩
    have hdvd : (X : ℝ[X]) ^ (n + 1) ∣ P := by
      simpa [← hmult] using pow_rootMultiplicity_dvd P (0 : ℝ)
    obtain ⟨R, rfl⟩ := hdvd
    have hXn : (X : ℝ[X]) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) X_ne_zero
    have hR0 : R ≠ 0 := right_ne_zero_of_mul hP
    have hRdeg : R ∈ polyDegLe (k - 1) := by
      rw [mem_polyDegLe_iff]
      rw [natDegree_mul hXn hR0, natDegree_X_pow] at hdeg
      omega
    have hReval : R.eval 0 ≠ 0 := by
      intro h0
      have hXdvd : X ∣ R := by simpa using dvd_iff_isRoot.mpr h0
      obtain ⟨S, rfl⟩ := hXdvd
      have hdvd2 : (X - C (0 : ℝ)) ^ (n + 2) ∣ X ^ (n + 1) * (X * S) :=
        ⟨S, by simp [pow_succ, mul_assoc]⟩
      have hle : n + 2 ≤ (X ^ (n + 1) * (X * S)).rootMultiplicity 0 :=
        (le_rootMultiplicity_iff hP).mpr hdvd2
      omega
    exact ⟨R, hRdeg, hReval, rfl⟩
  · rintro ⟨R, hRdeg, hReval, rfl⟩
    have hR0 : R ≠ 0 := fun h ↦ hReval (by simp [h])
    have hXn : (X : ℝ[X]) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) X_ne_zero
    have hP0 : X ^ (n + 1) * R ≠ 0 := mul_ne_zero hXn hR0
    refine ⟨hP0, ?_, ?_⟩
    · rw [natDegree_mul hXn hR0, natDegree_X_pow]
      rw [mem_polyDegLe_iff] at hRdeg
      omega
    · refine le_antisymm ?_ ?_
      · by_contra! hlt
        have hdvd2 : (X - C (0 : ℝ)) ^ (n + 2) ∣ X ^ (n + 1) * R :=
          (le_rootMultiplicity_iff hP0).mp (by omega)
        rw [C_0, sub_zero, pow_succ] at hdvd2
        obtain ⟨S, hS⟩ := hdvd2
        have hRS : R = X * S := mul_left_cancel₀ hXn (by linear_combination hS)
        exact hReval (by simp [hRS])
      · exact (le_rootMultiplicity_iff hP0).mpr ⟨R, by simp⟩

/-- The monomial $X^{n+1}$ belongs to `incompletePoly n k` whenever $k \ge 1$. -/
theorem X_pow_succ_mem_incompletePoly (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (X : ℝ[X]) ^ (n + 1) ∈ incompletePoly n k :=
  (mem_incompletePoly_iff_exists_mul hk).mpr ⟨1, by simp, by simp, by ring⟩

/-- Every polynomial in `incompletePoly n k` vanishes at $0$. -/
theorem eval_zero_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]} (hP : P ∈ incompletePoly n k) :
    P.eval 0 = 0 := by
  rw [mem_incompletePoly_iff] at hP
  have hpos : 0 < P.rootMultiplicity 0 := by rw [hP.2.2]; omega
  exact (rootMultiplicity_pos hP.1).mp hpos

/-- Every polynomial in `incompletePoly n k` has nonzero algebraic derivative. -/
theorem derivative_ne_zero_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) : P.derivative ≠ 0 := by
  intro hderiv
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hderiv)
  rw [coeff_zero_eq_eval_zero, eval_zero_of_mem_incompletePoly hP, C_0] at hC
  exact (ne_zero_of_mem_incompletePoly hP) hC

/-- For $k \ge 1$ and $P \in \mathcal{P}_{n,k}$, the derivative $P'$ factors as $X^n Q$ with
$Q \in \mathcal{P}_{k-1}$. -/
theorem derivative_factor_of_mem_incompletePoly {n k : ℕ} (hk : 1 ≤ k) {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) : ∃ Q ∈ polyDegLe (k - 1), P.derivative = X ^ n * Q := by
  obtain ⟨R, hR, -, rfl⟩ := (mem_incompletePoly_iff_exists_mul hk).mp hP
  refine ⟨C ((n + 1 : ℕ) : ℝ) * R + X * R.derivative, ?_, ?_⟩
  · rw [mem_polyDegLe_iff_coeff_eq_zero] at hR ⊢
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, hR (m + 1) hj]
    ring
  · rw [derivative_mul, derivative_X_pow, C_eq_natCast]
    push_cast
    ring

/-! ### Uniform supremum norm and interval total variation -/

/-- The uniform supremum norm $\|f\|_A = \sup_{x \in A} |f(x)|$ of $f : \mathbb{R} \to \mathbb{R}$
on $A \subseteq \mathbb{R}$. -/
noncomputable def supNormOn (A : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' A)

/-- Definitional unfolding of `supNormOn`. -/
theorem supNormOn_def (A : Set ℝ) (f : ℝ → ℝ) : supNormOn A f = sSup ((fun x ↦ |f x|) '' A) := by
  rfl

/-- The supremum norm `supNormOn A f` is always nonnegative. -/
theorem supNormOn_nonneg (A : Set ℝ) (f : ℝ → ℝ) : 0 ≤ supNormOn A f := by
  rw [supNormOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact abs_nonneg (f x)

/-- Pointwise upper bound $|f(x)| \le \|f\|_A$ for a continuous function on a compact set $A$. -/
theorem le_supNormOn_of_continuousOn {A : Set ℝ} (hA : IsCompact A) {f : ℝ → ℝ}
    (hf : ContinuousOn f A) {x : ℝ} (hx : x ∈ A) : |f x| ≤ supNormOn A f := by
  rw [supNormOn_def]
  exact le_csSup (hA.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Least-upper-bound property of `supNormOn` on a nonempty set $A$. -/
theorem supNormOn_le_of_forall {A : Set ℝ} (hA : A.Nonempty) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ A, |f x| ≤ M) : supNormOn A f ≤ M := by
  rw [supNormOn_def]
  refine csSup_le (hA.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- A continuous function on a nonempty compact set attains its `supNormOn`. -/
theorem exists_mem_eq_supNormOn {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty) {f : ℝ → ℝ}
    (hf : ContinuousOn f A) : ∃ y ∈ A, |f y| = supNormOn A f := by
  obtain ⟨y, hy, hmax⟩ := hA.exists_isMaxOn hne hf.abs
  refine ⟨y, hy, le_antisymm (le_supNormOn_of_continuousOn hA hf hy) ?_⟩
  exact supNormOn_le_of_forall hne fun x hx ↦ hmax hx

/-- Every nonzero polynomial has strictly positive uniform norm on any nontrivial closed interval
$[a, b]$ ($a < b$). -/
theorem supNormOn_poly_pos_of_ne_zero {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P ≠ 0) :
    0 < supNormOn (Set.Icc a b) (fun x ↦ P.eval x) := by
  classical
  obtain ⟨x, hxIoo, hxnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finset P.roots.toFinset
  have hx0 : P.eval x ≠ 0 := by
    intro h0
    exact hxnot (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0))
  exact lt_of_lt_of_le (abs_pos.mpr hx0)
    (le_supNormOn_of_continuousOn isCompact_Icc P.continuous.continuousOn ⟨hxIoo.1.le, hxIoo.2.le⟩)

/-- The total variation functional $V_a^b(f) = \int_a^b |f'(x)|\,dx$ on $[a, b]$. -/
noncomputable def totalVariationIcc (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, |deriv f x|

/-- Definitional unfolding of `totalVariationIcc`. -/
theorem totalVariationIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    totalVariationIcc a b f = ∫ x in a..b, |deriv f x| := by
  rfl

/-- For a polynomial $P$, `totalVariationIcc a b (fun x ↦ P.eval x)` equals
$\int_a^b |P'(x)|\,dx$. -/
theorem totalVariationIcc_poly (a b : ℝ) (P : ℝ[X]) :
    totalVariationIcc a b (fun x ↦ P.eval x) = ∫ x in a..b, |P.derivative.eval x| := by
  rw [totalVariationIcc_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Polynomial.deriv]

/-- Nonnegativity of `totalVariationIcc a b` for polynomials when $a \le b$. -/
theorem totalVariationIcc_poly_nonneg {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) :
    0 ≤ totalVariationIcc a b (fun x ↦ P.eval x) := by
  rw [totalVariationIcc_poly]
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ abs_nonneg _

/-- Every incomplete polynomial $P \in \mathcal{P}_{n,k}$ has strictly positive total variation on
$[0, 1]$. -/
theorem totalVariationIcc_poly_pos_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) : 0 < totalVariationIcc 0 1 (fun x ↦ P.eval x) := by
  classical
  have hP' : P.derivative ≠ 0 := derivative_ne_zero_of_mem_incompletePoly hP
  obtain ⟨x₀, hx₀, hxnot⟩ :=
    (Set.Ioo_infinite zero_lt_one).exists_notMem_finset P.derivative.roots.toFinset
  have heval : P.derivative.eval x₀ ≠ 0 := fun h0 ↦
    hxnot (Multiset.mem_toFinset.mpr ((mem_roots hP').mpr h0))
  rw [totalVariationIcc_poly]
  exact intervalIntegral.integral_pos zero_lt_one P.derivative.continuous.abs.continuousOn
    (fun x _ ↦ abs_nonneg _) ⟨x₀, ⟨hx₀.1.le, hx₀.2.le⟩, abs_pos.mpr heval⟩

/-- For every incomplete polynomial $P \in \mathcal{P}_{n,k}$, $|P(1)| \le V_0^1(P)$. -/
theorem abs_eval_one_le_totalVariationIcc_of_mem_incompletePoly {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompletePoly n k) : |P.eval 1| ≤ totalVariationIcc 0 1 (fun x ↦ P.eval x) := by
  have hftc : ∫ x in (0 : ℝ)..1, P.derivative.eval x = P.eval 1 - P.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      (P.derivative.continuous.intervalIntegrable 0 1)
  rw [eval_zero_of_mem_incompletePoly hP, sub_zero] at hftc
  rw [totalVariationIcc_poly, ← hftc]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

/-! ### Disk with unit diameter, Müntz polynomial subspaces, and Chebyshev-type nodes -/

/-- The open disk $\{z \in \mathbb{C} : |z - 1/2| < 1/2\}$ having $(0, 1)$ as diameter. -/
noncomputable def openUnitDiameterDisk : Set ℂ :=
  Metric.ball (1 / 2 : ℂ) (1 / 2)

/-- Definitional unfolding of `openUnitDiameterDisk`. -/
theorem openUnitDiameterDisk_def : openUnitDiameterDisk = Metric.ball (1 / 2 : ℂ) (1 / 2) := by
  rfl

/-- Membership in `openUnitDiameterDisk` unfolds to membership in `Metric.ball (1 / 2) (1 / 2)`. -/
@[simp, grind =]
theorem mem_openUnitDiameterDisk_iff {z : ℂ} :
    z ∈ openUnitDiameterDisk ↔ z ∈ Metric.ball (1 / 2 : ℂ) (1 / 2) := by
  rfl

/-- Coordinate characterization of `openUnitDiameterDisk`:
$z \in D \iff (\mathrm{Re}\,z)^2 - \mathrm{Re}\,z + (\mathrm{Im}\,z)^2 < 0$. -/
theorem mem_openUnitDiameterDisk_iff_re_im {z : ℂ} :
    z ∈ openUnitDiameterDisk ↔ z.re ^ 2 - z.re + z.im ^ 2 < 0 := by
  rw [mem_openUnitDiameterDisk_iff, Metric.mem_ball, Complex.dist_eq,
    ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hre, him]
  constructor <;> intro h <;> linarith

/-- A real point $x$ lies in `openUnitDiameterDisk` if and only if $x \in (0, 1)$. -/
theorem ofReal_mem_openUnitDiameterDisk_iff {x : ℝ} :
    (x : ℂ) ∈ openUnitDiameterDisk ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_openUnitDiameterDisk_iff_re_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · intro h
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx0, hx1⟩
    nlinarith

/-- The left diameter endpoint $0$ does not belong to `openUnitDiameterDisk`. -/
theorem zero_notMem_openUnitDiameterDisk : (0 : ℂ) ∉ openUnitDiameterDisk := by
  rw [mem_openUnitDiameterDisk_iff_re_im]
  norm_num

/-- The right diameter endpoint $1$ does not belong to `openUnitDiameterDisk`. -/
theorem one_notMem_openUnitDiameterDisk : (1 : ℂ) ∉ openUnitDiameterDisk := by
  rw [mem_openUnitDiameterDisk_iff_re_im]
  norm_num

/-- The Müntz polynomial subspace $\mathrm{span}_{\mathbb{R}}\{X^\nu, X^{\nu+1}, \dots,
X^{\nu+\kappa}\} \le \mathbb{R}[X]$. -/
noncomputable def muntzSpace (ν κ : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ ((fun j : Fin (κ + 1) ↦ (X : ℝ[X]) ^ (ν + (j : ℕ))) '' Set.univ)

/-- Definitional unfolding of `muntzSpace`. -/
theorem muntzSpace_def (ν κ : ℕ) :
    muntzSpace ν κ =
      Submodule.span ℝ ((fun j : Fin (κ + 1) ↦ (X : ℝ[X]) ^ (ν + (j : ℕ))) '' Set.univ) := by
  rfl

/-- Every spanning monomial $X^{\nu + j}$ with $j \le \kappa$ belongs to `muntzSpace ν κ`. -/
theorem X_pow_mem_muntzSpace {ν κ j : ℕ} (hj : j ≤ κ) :
    (X : ℝ[X]) ^ (ν + j) ∈ muntzSpace ν κ := by
  rw [muntzSpace_def]
  exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, Set.mem_univ _, rfl⟩

/-- A polynomial belongs to `muntzSpace ν κ` if and only if it has the form $X^\nu S$ with
$S \in \mathcal{P}_\kappa$. -/
theorem mem_muntzSpace_iff {ν κ : ℕ} {P : ℝ[X]} :
    P ∈ muntzSpace ν κ ↔ ∃ S ∈ polyDegLe κ, P = X ^ ν * S := by
  constructor
  · intro hP
    rw [muntzSpace_def] at hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨j, -, rfl⟩
      exact ⟨X ^ (j : ℕ), X_pow_mem_polyDegLe (Nat.lt_succ_iff.mp j.isLt), by
        dsimp only; rw [pow_add]⟩
    · exact ⟨0, zero_mem_polyDegLe κ, by simp⟩
    · rintro _ _ - - ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
      exact ⟨S₁ + S₂, add_mem_polyDegLe hS₁ hS₂, by rw [mul_add]⟩
    · rintro c _ - ⟨S, hS, rfl⟩
      exact ⟨c • S, smul_mem_polyDegLe c hS, by rw [mul_smul_comm]⟩
  · rintro ⟨S, hS, rfl⟩
    rw [mem_polyDegLe_iff] at hS
    rw [S.as_sum_range' (κ + 1) (Nat.lt_succ_of_le hS), Finset.mul_sum]
    refine Submodule.sum_mem (muntzSpace ν κ) fun j hj ↦ ?_
    have hjle : j ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hterm : (X : ℝ[X]) ^ ν * monomial j (S.coeff j) = S.coeff j • X ^ (ν + j) := by
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, ← pow_add]
    rw [hterm]
    exact Submodule.smul_mem _ _ (X_pow_mem_muntzSpace hjle)

/-- The node $\alpha_j = 1 + \cos\bigl(\frac{\pi (2j - 1)}{4k}\bigr)$. -/
noncomputable def alphaNode (k j : ℕ) : ℝ :=
  1 + Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (4 * (k : ℝ)))

/-- Definitional unfolding of `alphaNode`. -/
theorem alphaNode_def (k j : ℕ) :
    alphaNode k j = 1 + Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (4 * (k : ℝ))) := by
  rfl

/-- The rescaled node $\gamma_j = \frac{\alpha_j - (1 - m/k)}{1 + m/k}$. -/
noncomputable def gammaNode (k m j : ℕ) : ℝ :=
  (alphaNode k j - (1 - (m : ℝ) / (k : ℝ))) / (1 + (m : ℝ) / (k : ℝ))

/-- Definitional unfolding of `gammaNode`. -/
theorem gammaNode_def (k m j : ℕ) :
    gammaNode k m j = (alphaNode k j - (1 - (m : ℝ) / (k : ℝ))) / (1 + (m : ℝ) / (k : ℝ)) := by
  rfl

/-- For $1 \le j \le k$, $\alpha_j \in (1, 2)$. -/
theorem alphaNode_mem_Ioo {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    alphaNode k j ∈ Set.Ioo 1 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjk))
  have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk_le : (j : ℝ) ≤ k := by exact_mod_cast hjk
  set θ := Real.pi * (2 * (j : ℝ) - 1) / (4 * (k : ℝ))
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  rw [alphaNode_def]
  exact ⟨by linarith, by linarith⟩

/-- For $m \ge 1$ and $1 \le j \le k$, $\gamma_j \in (0, 1)$. -/
theorem gammaNode_mem_Ioo {k m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    gammaNode k m j ∈ Set.Ioo 0 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjk))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk_pos : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
  have hden_pos : 0 < 1 + (m : ℝ) / (k : ℝ) := by linarith
  obtain ⟨hα1, hα2⟩ := alphaNode_mem_Ioo hj1 hjk
  rw [gammaNode_def, Set.mem_Ioo]
  exact ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Strict antitonicity $\gamma_j < \gamma_i$ for $1 \le i < j \le k$. -/
theorem gammaNode_strictAnti {k m i j : ℕ} (hk : 1 ≤ k) (hij : i < j) (hj1 : 1 ≤ i)
    (hjk : j ≤ k) : gammaNode k m j < gammaNode k m i := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hi_ge : (1 : ℝ) ≤ i := by exact_mod_cast hj1
  have hij_lt : (i : ℝ) < j := by exact_mod_cast hij
  have hjk_le : (j : ℝ) ≤ k := by exact_mod_cast hjk
  set θi := Real.pi * (2 * (i : ℝ) - 1) / (4 * (k : ℝ))
  set θj := Real.pi * (2 * (j : ℝ) - 1) / (4 * (k : ℝ))
  have hθi_nn : 0 ≤ θi := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
  have hθj_le : θj ≤ Real.pi := by
    dsimp [θj]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_lt : θi < θj :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (by positivity)
  have hcos_lt : Real.cos θj < Real.cos θi :=
    Real.strictAntiOn_cos ⟨hθi_nn, hθ_lt.le.trans hθj_le⟩ ⟨hθi_nn.trans hθ_lt.le, hθj_le⟩ hθ_lt
  have hden_pos : 0 < 1 + (m : ℝ) / (k : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg m) hk_pos.le)
  rw [gammaNode_def, gammaNode_def, alphaNode_def, alphaNode_def]
  exact div_lt_div_of_pos_right (by linarith) hden_pos

/-- Quadratic gap lower bound $1 - \gamma_j \ge \frac{j^2}{16(2k + m)k}$ for $k, m \ge 1$ and
$1 \le j \le k$. -/
theorem one_sub_gammaNode_ge {k m j : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (j : ℝ) ^ 2 / (16 * ((2 * k + m : ℕ) : ℝ) * (k : ℝ)) ≤ 1 - gammaNode k m j := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk_le : (j : ℝ) ≤ k := by exact_mod_cast hjk
  set θ := Real.pi * (2 * (j : ℝ) - 1) / (4 * (k : ℝ))
  have hθ_half_nn : 0 ≤ θ / 2 :=
    div_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)) zero_le_two
  have hθ_half_le : θ / 2 ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  have hsin_ge : (2 * (j : ℝ) - 1) / (4 * (k : ℝ)) ≤ Real.sin (θ / 2) := by
    have hjord := Real.mul_le_sin hθ_half_nn hθ_half_le
    have hsimp : 2 / Real.pi * (θ / 2) = (2 * (j : ℝ) - 1) / (4 * (k : ℝ)) := by
      dsimp [θ]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [hsimp] at hjord
  have h1cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hcos_ge : (j : ℝ) ^ 2 / (16 * (k : ℝ) ^ 2) ≤ 1 - Real.cos θ := by
    have hsq : ((2 * (j : ℝ) - 1) / (4 * (k : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hsin_ge 2
    have hj_sq : (j : ℝ) ^ 2 ≤ 2 * (2 * (j : ℝ) - 1) ^ 2 := by nlinarith
    rw [h1cos]
    calc (j : ℝ) ^ 2 / (16 * (k : ℝ) ^ 2)
        ≤ 2 * ((2 * (j : ℝ) - 1) / (4 * (k : ℝ))) ^ 2 := by
          rw [div_pow, show (4 * (k : ℝ)) ^ 2 = 16 * (k : ℝ) ^ 2 by ring, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hj_sq (by positivity)
      _ ≤ 2 * Real.sin (θ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
  have hgamma_eq : 1 - gammaNode k m j =
      (k : ℝ) / ((k : ℝ) + (m : ℝ)) * (1 - Real.cos θ) := by
    rw [gammaNode_def, alphaNode_def]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hkm_ne : (k : ℝ) + (m : ℝ) ≠ 0 := (add_pos hk_pos hm_pos).ne'
    have hden_ne : 1 + (m : ℝ) / (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hgamma_eq]
  calc (j : ℝ) ^ 2 / (16 * ((2 * k + m : ℕ) : ℝ) * (k : ℝ))
      ≤ (j : ℝ) ^ 2 / (16 * ((k : ℝ) + (m : ℝ)) * (k : ℝ)) := by
        refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        push_cast
        nlinarith
    _ = (k : ℝ) / ((k : ℝ) + (m : ℝ)) * ((j : ℝ) ^ 2 / (16 * (k : ℝ) ^ 2)) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hkm_ne : (k : ℝ) + (m : ℝ) ≠ 0 := (add_pos hk_pos hm_pos).ne'
        field_simp
    _ ≤ (k : ℝ) / ((k : ℝ) + (m : ℝ)) * (1 - Real.cos θ) :=
        mul_le_mul_of_nonneg_left hcos_ge (by positivity)

/-! ### Exterior Chebyshev bounds and subinterval decay inequalities -/

private lemma abs_eval_T_le_abs_two_mul_pow (k : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |(Chebyshev.T ℝ k).eval x| ≤ |2 * x| ^ k := by
  have habs_eq : |(Chebyshev.T ℝ k).eval x| = |(Chebyshev.T ℝ k).eval (|x|)| := by
    rcases le_or_gt 0 x with hx0 | hxneg
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hxneg]
      conv_lhs => rw [show x = -(-x) by ring, Chebyshev.T_eval_neg]
      simp [abs_mul]
  rw [habs_eq]
  set u := |x|
  set t := Real.arcosh u
  have ht_nn : 0 ≤ t := Real.arcosh_nonneg hx
  have hcosh_t : Real.cosh t = u := Real.cosh_arcosh hx
  have hT_cosh : (Chebyshev.T ℝ k).eval u = Real.cosh ((k : ℝ) * t) := by
    rw [← hcosh_t]
    simp [Chebyshev.T_real_cosh]
  rw [hT_cosh, abs_of_pos (Real.cosh_pos _)]
  have hcosh_le_exp : Real.cosh ((k : ℝ) * t) ≤ Real.exp ((k : ℝ) * t) := by
    rw [Real.cosh_eq]
    have hkt_nn : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht_nn
    have hexp_le : Real.exp (-((k : ℝ) * t)) ≤ Real.exp ((k : ℝ) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_le_two_cosh : Real.exp t ≤ 2 * u := by
    rw [← hcosh_t, Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  calc Real.cosh ((k : ℝ) * t)
      ≤ Real.exp ((k : ℝ) * t) := hcosh_le_exp
    _ = Real.exp t ^ k := Real.exp_nat_mul t k
    _ ≤ (2 * u) ^ k := pow_le_pow_left₀ (Real.exp_nonneg t) hexp_le_two_cosh k
    _ = |2 * x| ^ k := by rw [abs_mul, abs_of_pos zero_lt_two]

/-- Exterior polynomial growth bound outside $(-1, 1)$: for every $Q \in \mathcal{P}_k$ and
$x \in \mathbb{R} \setminus (-1, 1)$, $|Q(x)| \le |2x|^k \|Q\|_{[-1, 1]}$. -/
theorem lemma_3_1 (k : ℕ) {Q : ℝ[X]} (hQ : Q ∈ polyDegLe k) {x : ℝ}
    (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    |Q.eval x| ≤ |2 * x| ^ k * supNormOn (Set.Icc (-1) 1) (fun u ↦ Q.eval u) := by
  have hx1 : 1 ≤ |x| := by
    by_contra! hlt
    exact hx (abs_lt.mp hlt)
  set M := supNormOn (Set.Icc (-1) 1) (fun u ↦ Q.eval u)
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  have hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ M := fun u hu ↦
    le_supNormOn_of_continuousOn isCompact_Icc Q.continuous.continuousOn hu
  have hcheb := Polynomial.abs_eval_le_abs_T_of_notMem_Ioo (mem_polyDegLe_iff_coeff_eq_zero.mp hQ)
    (by norm_num : (-1 : ℝ) < 1) hbnd hx
  have harg : (2 * x - (-1 + 1)) / (1 - -1) = x := by ring
  rw [harg] at hcheb
  exact hcheb.trans (mul_le_mul_of_nonneg_right (abs_eval_T_le_abs_two_mul_pow k hx1) hM_nn)

/-- Affine exterior polynomial growth bound outside $(a, b)$ ($a < b$): for every
$Q \in \mathcal{P}_k$ and $x \in \mathbb{R} \setminus (a, b)$,
$|Q(x)| \le \bigl|\frac{4x - 2(a + b)}{b - a}\bigr|^k \|Q\|_{[a, b]}$. -/
theorem lemma_3_2 {a b : ℝ} (hab : a < b) (k : ℕ) {Q : ℝ[X]} (hQ : Q ∈ polyDegLe k) {x : ℝ}
    (hx : x ∉ Set.Ioo a b) :
    |Q.eval x| ≤ |(4 * x - 2 * (a + b)) / (b - a)| ^ k *
      supNormOn (Set.Icc a b) (fun u ↦ Q.eval u) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let L : ℝ[X] := C ((a + b) / 2) + C ((b - a) / 2) * X
  let R : ℝ[X] := Q.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hR : R ∈ polyDegLe k := by
    rw [mem_polyDegLe_iff] at hQ ⊢
    exact natDegree_comp.trans_le (by nlinarith)
  set y := (2 * x - (a + b)) / (b - a)
  have hy : y ∉ Set.Ioo (-1 : ℝ) 1 := by
    rintro ⟨hy1, hy2⟩
    rw [lt_div_iff₀ hba_pos] at hy1
    rw [div_lt_iff₀ hba_pos] at hy2
    exact hx ⟨by linarith, by linarith⟩
  have hReval : R.eval y = Q.eval x := by
    simp only [R, L, y, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    congr 1
    have hba_ne : b - a ≠ 0 := hba_pos.ne'
    field_simp
    ring
  have h2y : 2 * y = (4 * x - 2 * (a + b)) / (b - a) := by
    dsimp [y]
    ring
  have hne_Icc : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hsup : supNormOn (Set.Icc (-1) 1) (fun v ↦ R.eval v) ≤
      supNormOn (Set.Icc a b) (fun u ↦ Q.eval u) := by
    refine supNormOn_le_of_forall hne_Icc fun v hv ↦ ?_
    have hv_mem : (a + b) / 2 + (b - a) / 2 * v ∈ Set.Icc a b :=
      ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    simpa [R, L, eval_comp] using
      le_supNormOn_of_continuousOn isCompact_Icc Q.continuous.continuousOn hv_mem
  have h1 := lemma_3_1 k hR hy
  rw [hReval, h2y] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hsup (pow_nonneg (abs_nonneg _) k))

/-- Weighted squared polynomial growth bound outside $(a, b)$ ($a < b$): for $k \ge 1$,
$Q \in \mathcal{P}_{k-1}$, and $x \in \mathbb{R} \setminus (a, b)$,
$|Q(x)^2 (1 - x^2)| \le \bigl|\frac{4x - 2(a + b)}{b - a}\bigr|^{2k}
\|u \mapsto Q(u)^2 (1 - u^2)\|_{[a, b]}$. -/
theorem lemma_3_3 {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 1 ≤ k) {Q : ℝ[X]}
    (hQ : Q ∈ polyDegLe (k - 1)) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    |Q.eval x ^ 2 * (1 - x ^ 2)| ≤ |(4 * x - 2 * (a + b)) / (b - a)| ^ (2 * k) *
      supNormOn (Set.Icc a b) (fun u ↦ Q.eval u ^ 2 * (1 - u ^ 2)) := by
  let P : ℝ[X] := Q ^ 2 * (1 - X ^ 2)
  have hQ2 : Q ^ 2 ∈ polyDegLe (2 * (k - 1)) := by
    simpa [two_mul, sq] using mul_mem_polyDegLe hQ hQ
  have h1X2 : (1 - X ^ 2 : ℝ[X]) ∈ polyDegLe 2 := by
    rw [mem_polyDegLe_iff]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hP : P ∈ polyDegLe (2 * k) :=
    polyDegLe_mono (by omega : 2 * (k - 1) + 2 ≤ 2 * k) (mul_mem_polyDegLe hQ2 h1X2)
  have heval : ∀ t : ℝ, P.eval t = Q.eval t ^ 2 * (1 - t ^ 2) := fun t ↦ by simp [P]
  simpa [heval] using lemma_3_2 hab (2 * k) hP hx

private lemma forty_le_exp_four : (40 : ℝ) ≤ Real.exp 4 := by
  have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hpow : (8 / 3 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

private lemma subinterval_weight_sq_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - 10 * (k : ℝ) / (n : ℝ)) :
    x ^ n * ((4 - 4 * x) / ((k : ℝ) / (n : ℝ))) ^ (2 * k) ≤
      (1 - (k : ℝ) / (n : ℝ)) ^ (2 * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set δ := (k : ℝ) / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hk_pos hn_pos
  set y₀ := 1 - 10 * δ
  have hx1' : x ≤ y₀ := hx1.trans_eq (by dsimp [y₀, δ]; ring)
  have hy₀_nn : 0 ≤ y₀ := hx0.trans hx1'
  have hδ_lt : δ ≤ 1 / 10 := by linarith
  have h1δ_nn : 0 ≤ 1 - δ := by linarith
  have h14δ_nn : 0 ≤ 1 - 4 * δ := by linarith
  let g : ℝ → ℝ := fun t ↦ t ^ n * (1 - t) ^ (2 * k)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (t ^ (n - 1) * (1 - t) ^ (2 * k - 1) * ((n : ℝ) - ((n : ℝ) + 2 * (k : ℝ)) * t)) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * t ^ (n - 1)) t := hasDerivAt_pow n t
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (2 * k))
        (((2 * k : ℕ) : ℝ) * (1 - t) ^ (2 * k - 1) * (0 - 1)) t :=
      (hasDerivAt_pow (2 * k) (1 - t)).comp t hd_sub
    have hmul := hd1.mul hd2
    have htn : t ^ n = t ^ (n - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    have h1t : (1 - t) ^ (2 * k) = (1 - t) ^ (2 * k - 1) * (1 - t) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), pow_succ]
    convert hmul using 1
    rw [htn, h1t]
    push_cast
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 y₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y₀)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hty : t ≤ y₀ := (interior_subset ht).2
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have hlin_nn : 0 ≤ (n : ℝ) - ((n : ℝ) + 2 * (k : ℝ)) * t := by
      have hmul_le : ((n : ℝ) + 2 * (k : ℝ)) * t ≤ ((n : ℝ) + 2 * (k : ℝ)) * y₀ :=
        mul_le_mul_of_nonneg_left hty (by positivity)
      have hy₀_expand : ((n : ℝ) + 2 * (k : ℝ)) * y₀ =
          (n : ℝ) - 8 * (k : ℝ) - 20 * (k : ℝ) * δ := by
        dsimp [y₀, δ]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring
      nlinarith
    exact mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg h1t_nn _)) hlin_nn
  have hgx_le : g x ≤ g y₀ := hg_mono ⟨hx0, hx1'⟩ ⟨hy₀_nn, le_rfl⟩ hx1'
  have hscale : x ^ n * ((4 - 4 * x) / δ) ^ (2 * k) ≤ y₀ ^ n * 40 ^ (2 * k) := by
    have hfactor : ∀ t : ℝ, t ^ n * ((4 - 4 * t) / δ) ^ (2 * k) = (4 / δ) ^ (2 * k) * g t := by
      intro t
      dsimp [g]
      rw [show (4 - 4 * t) / δ = (4 / δ) * (1 - t) by ring, mul_pow]
      ring
    have hy₀_40 : (4 - 4 * y₀) / δ = 40 := by
      dsimp [y₀]
      have hδ_ne : δ ≠ 0 := hδ_pos.ne'
      field_simp
      ring
    rw [hfactor x, ← hy₀_40, hfactor y₀]
    exact mul_le_mul_of_nonneg_left hgx_le (by positivity)
  have hy₀_pow : y₀ ^ n ≤ (1 - 5 * δ) ^ (2 * n) := by
    have hsq : y₀ ≤ (1 - 5 * δ) ^ 2 := by dsimp [y₀]; nlinarith [sq_nonneg δ]
    calc y₀ ^ n ≤ ((1 - 5 * δ) ^ 2) ^ n := pow_le_pow_left₀ hy₀_nn hsq n
      _ = (1 - 5 * δ) ^ (2 * n) := (pow_mul (1 - 5 * δ) 2 n).symm
  have h5_pow : (1 - 5 * δ) ^ (2 * n) ≤ (1 - δ) ^ (2 * n) * (1 - 4 * δ) ^ (2 * n) := by
    have h5 : 1 - 5 * δ ≤ (1 - δ) * (1 - 4 * δ) := by nlinarith [sq_nonneg δ]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h5 (2 * n)
  have h4_exp : (1 - 4 * δ) ^ (2 * n) ≤ Real.exp (-4) ^ (2 * k) := by
    have h1 : 1 - 4 * δ ≤ Real.exp (-4 * δ) := by linarith [Real.add_one_le_exp (-4 * δ)]
    calc (1 - 4 * δ) ^ (2 * n)
        ≤ Real.exp (-4 * δ) ^ (2 * n) := pow_le_pow_left₀ h14δ_nn h1 (2 * n)
      _ = Real.exp ((2 * n : ℕ) * (-4 * δ)) := (Real.exp_nat_mul (-4 * δ) (2 * n)).symm
      _ = Real.exp ((2 * k : ℕ) * (-4 : ℝ)) := by
          congr 1
          dsimp [δ]
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          push_cast
          field_simp
      _ = Real.exp (-4) ^ (2 * k) := Real.exp_nat_mul (-4) (2 * k)
  have h40_exp : (40 * Real.exp (-4)) ^ (2 * k) ≤ 1 := by
    have hle1 : 40 * Real.exp (-4) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos 4)).mpr forty_le_exp_four
    calc (40 * Real.exp (-4)) ^ (2 * k)
        ≤ 1 ^ (2 * k) := pow_le_pow_left₀ (by positivity) hle1 (2 * k)
      _ = 1 := one_pow (2 * k)
  calc x ^ n * ((4 - 4 * x) / δ) ^ (2 * k)
      ≤ y₀ ^ n * 40 ^ (2 * k) := hscale
    _ ≤ (1 - 5 * δ) ^ (2 * n) * 40 ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hy₀_pow (by positivity)
    _ ≤ ((1 - δ) ^ (2 * n) * (1 - 4 * δ) ^ (2 * n)) * 40 ^ (2 * k) :=
        mul_le_mul_of_nonneg_right h5_pow (by positivity)
    _ ≤ ((1 - δ) ^ (2 * n) * Real.exp (-4) ^ (2 * k)) * 40 ^ (2 * k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4_exp (pow_nonneg h1δ_nn (2 * n))) (by positivity)
    _ = (1 - δ) ^ (2 * n) * (40 * Real.exp (-4)) ^ (2 * k) := by rw [mul_pow]; ring
    _ ≤ (1 - δ) ^ (2 * n) * 1 := mul_le_mul_of_nonneg_left h40_exp (pow_nonneg h1δ_nn (2 * n))
    _ = (1 - δ) ^ (2 * n) := mul_one _

/-- Subinterval decay inequality for $S(x) = x^n R(x)$ ($R \in \mathcal{P}_k$, $n, k \ge 1$):
for all $x \in [0, 1 - 10k/n]$, $|x^n R(x)| \le x^{n/2} \|u \mapsto u^n R(u)\|_{[0, 1]}$. -/
theorem lemma_3_4 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {R : ℝ[X]} (hR : R ∈ polyDegLe k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 - 10 * (k : ℝ) / (n : ℝ))) :
    |x ^ n * R.eval x| ≤
      x ^ ((n : ℝ) / 2) * supNormOn (Set.Icc 0 1) (fun u ↦ u ^ n * R.eval u) := by
  set M := supNormOn (Set.Icc 0 1) (fun u ↦ u ^ n * R.eval u)
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [zero_pow (by omega : n ≠ 0), zero_mul, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) hM_nn
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    set δ := (k : ℝ) / (n : ℝ)
    have hδ_pos : 0 < δ := div_pos hk_pos hn_pos
    have hx_top : x ≤ 1 - 10 * δ := hx.2.trans_eq (by dsimp [δ]; ring)
    have hδ_lt : δ < 1 / 10 := by linarith
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hab : 1 - δ < 1 := by linarith
    have hx_notMem : x ∉ Set.Ioo (1 - δ) 1 := fun h ↦ by linarith [h.1]
    have hR_ext := lemma_3_2 hab k hR hx_notMem
    have hS_cont : ContinuousOn (fun u : ℝ ↦ u ^ n * R.eval u) (Set.Icc 0 1) :=
      (continuous_pow n).continuousOn.mul R.continuous.continuousOn
    have hne_sub : (Set.Icc (1 - δ) 1).Nonempty := Set.nonempty_Icc.mpr hab.le
    have hsup_R : supNormOn (Set.Icc (1 - δ) 1) (fun u ↦ R.eval u) ≤ M / (1 - δ) ^ n := by
      refine supNormOn_le_of_forall hne_sub fun u hu ↦ ?_
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h1δ_pos.le.trans hu.1, hu.2⟩
      have hu_M : |u ^ n * R.eval u| ≤ M :=
        le_supNormOn_of_continuousOn isCompact_Icc hS_cont hu_Icc
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu_Icc.1 n)] at hu_M
      rw [le_div_iff₀ (pow_pos h1δ_pos n), mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h1δ_pos.le hu.1 n) (abs_nonneg _)).trans hu_M
    have hquot : |(4 * x - 2 * (1 - δ + 1)) / (1 - (1 - δ))| ≤ (4 - 4 * x) / δ := by
      rw [show 1 - (1 - δ) = δ by ring, abs_div, abs_of_pos hδ_pos]
      refine div_le_div_of_nonneg_right ?_ hδ_pos.le
      rw [abs_of_neg (by linarith)]
      linarith
    have hR_bound : |R.eval x| ≤ ((4 - 4 * x) / δ) ^ k * (M / (1 - δ) ^ n) :=
      hR_ext.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hquot k) hsup_R
        (supNormOn_nonneg _ _) (pow_nonneg (div_nonneg (by linarith) hδ_pos.le) k))
    set W := x ^ ((n : ℝ) / 2) * ((4 - 4 * x) / δ) ^ k / (1 - δ) ^ n
    have hW_nn : 0 ≤ W :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (pow_nonneg (div_nonneg (by linarith) hδ_pos.le) k)) (pow_nonneg h1δ_pos.le n)
    have hW_sq : W ^ 2 ≤ 1 := by
      have hx_sq : (x ^ ((n : ℝ) / 2)) ^ 2 = x ^ n := by
        rw [← Real.rpow_natCast (x ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hx_pos.le]
        norm_num [Real.rpow_natCast]
      have hW2 : W ^ 2 = x ^ n * ((4 - 4 * x) / δ) ^ (2 * k) / (1 - δ) ^ (2 * n) := by
        dsimp [W]
        rw [div_pow, mul_pow, hx_sq, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm n 2]
      rw [hW2, div_le_one (pow_pos h1δ_pos (2 * n))]
      exact subinterval_weight_sq_le hn hk hx_pos.le hx.2
    have hW_le1 : W ≤ 1 := by nlinarith
    have hxn_split : x ^ n = x ^ ((n : ℝ) / 2) * x ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add hx_pos, add_halves, Real.rpow_natCast]
    calc |x ^ n * R.eval x|
        = x ^ n * |R.eval x| := by rw [abs_mul, abs_of_pos (pow_pos hx_pos n)]
      _ ≤ x ^ n * (((4 - 4 * x) / δ) ^ k * (M / (1 - δ) ^ n)) :=
          mul_le_mul_of_nonneg_left hR_bound (pow_nonneg hx_pos.le n)
      _ = x ^ ((n : ℝ) / 2) * W * M := by dsimp [W]; rw [hxn_split]; ring
      _ ≤ x ^ ((n : ℝ) / 2) * 1 * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW_le1 (Real.rpow_nonneg hx_pos.le _)) hM_nn
      _ = x ^ ((n : ℝ) / 2) * M := by ring

/-- Weighted subinterval decay inequality for $S(x) = x^n Q(x) \sqrt{1 - x^2}$
($Q \in \mathcal{P}_{k-1}$, $n, k \ge 1$): for all $x \in [0, 1 - 10k/n]$,
$|x^n Q(x) \sqrt{1 - x^2}| \le x^{n/2} \|u \mapsto u^n Q(u) \sqrt{1 - u^2}\|_{[0, 1]}$. -/
theorem lemma_3_5 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {Q : ℝ[X]} (hQ : Q ∈ polyDegLe (k - 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 - 10 * (k : ℝ) / (n : ℝ))) :
    |x ^ n * Q.eval x * Real.sqrt (1 - x ^ 2)| ≤
      x ^ ((n : ℝ) / 2) *
        supNormOn (Set.Icc 0 1) (fun u ↦ u ^ n * Q.eval u * Real.sqrt (1 - u ^ 2)) := by
  let S : ℝ → ℝ := fun u ↦ u ^ n * Q.eval u * Real.sqrt (1 - u ^ 2)
  set M := supNormOn (Set.Icc 0 1) S
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  let U : ℝ[X] := Q ^ 2 * (1 - X ^ 2)
  have hQ2 : Q ^ 2 ∈ polyDegLe (2 * (k - 1)) := by
    simpa [two_mul, sq] using mul_mem_polyDegLe hQ hQ
  have h1X2 : (1 - X ^ 2 : ℝ[X]) ∈ polyDegLe 2 := by
    rw [mem_polyDegLe_iff]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hU : U ∈ polyDegLe (2 * k) :=
    polyDegLe_mono (by omega : 2 * (k - 1) + 2 ≤ 2 * k) (mul_mem_polyDegLe hQ2 h1X2)
  have hS_sq : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ^ (2 * n) * U.eval u = (S u) ^ 2 := fun u hu ↦ by
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    dsimp [S, U]
    rw [eval_mul, eval_pow, eval_sub, eval_one, eval_pow, eval_X, mul_pow, mul_pow,
      Real.sq_sqrt h1u, ← pow_mul, mul_comm n 2]
    ring
  have hx2 : x ∈ Set.Icc (0 : ℝ) (1 - 10 * ((2 * k : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) := by
    refine ⟨hx.1, hx.2.trans_eq ?_⟩
    push_cast
    ring_nf
  have h34 := lemma_3_4 (by omega : 1 ≤ 2 * n) (by omega : 1 ≤ 2 * k) hU hx2
  have hS_cont : ContinuousOn S (Set.Icc 0 1) :=
    ((continuous_pow n).mul Q.continuous).continuousOn.mul
      (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn
  have hne_01 : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  have hsup_sq : supNormOn (Set.Icc 0 1) (fun u ↦ u ^ (2 * n) * U.eval u) ≤ M ^ 2 := by
    refine supNormOn_le_of_forall hne_01 fun u hu ↦ ?_
    have hu_M : |S u| ≤ M := le_supNormOn_of_continuousOn isCompact_Icc hS_cont hu
    rw [hS_sq u hu, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu_M 2
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv_pos : 0 < 10 * (k : ℝ) / (n : ℝ) := by positivity
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hrpow_sq : x ^ (((2 * n : ℕ) : ℝ) / 2) = (x ^ ((n : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hx.1]
    congr 1
    push_cast
    ring
  have hsq_le : |S x| ^ 2 ≤ (x ^ ((n : ℝ) / 2) * M) ^ 2 := by
    calc |S x| ^ 2 = |x ^ (2 * n) * U.eval x| := by rw [hS_sq x hx_Icc, abs_sq, sq_abs]
      _ ≤ x ^ (((2 * n : ℕ) : ℝ) / 2) *
            supNormOn (Set.Icc 0 1) (fun u ↦ u ^ (2 * n) * U.eval u) := h34
      _ ≤ x ^ (((2 * n : ℕ) : ℝ) / 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsup_sq (Real.rpow_nonneg hx.1 _)
      _ = (x ^ ((n : ℝ) / 2) * M) ^ 2 := by rw [hrpow_sq, mul_pow]
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.rpow_nonneg hx.1 _) hM_nn)

end Papers.arxiv_1809_07733
