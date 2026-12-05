module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.HammersteinReduction
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Algebra.Polynomial.BudanFourier
import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.SignVariations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Analysis of the 2-Dimensional Operator $V_{k,n}$

Auxiliary polynomial and Descartes' rule of signs analysis for Proposition 3.3 and Table 1
of Golibjon Botirov and Benedikt Jahnel, *Phase transitions for a model with uncountable spin space
on the Cayley tree: the general case* (`arXiv:1803.02867v1`): monotonicity of critical thresholds
$\theta_{k,i}$, reduction of $P(z) = z F_2(z) - \theta F_1(z)$ (Eq. (4.6)) to $z Q(z^2)$, absence
of nonzero roots for $\theta \le \theta_{\rm c}$, uniqueness of the positive root $z_0$ via
Descartes' rule of signs for $\theta_{\rm c} < \theta < 1$, and the positivity criterion
$z_0 < 2^{-1/(2n+1)}$ (Eq. (4.7)).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `critThetaCoeff`: critical threshold sequence
  $\theta_{k,i} = \frac{i}{k - i + 1}\frac{2n + 2 + i}{2n + i}$ (Section 4, after Eq. (4.6)).
- `reducedEvenPoly`, `reducedOddPoly`, `reducedPolyP`, `reducedPolyQ`: the polynomials
  $F_2(z)$, $F_1(z)$, $P(z) = z F_2(z) - \theta F_1(z)$, and $Q(w)$ with $P(z) = z Q(z^2)$.
- `no_ne_zero_root_reducedPolyP_of_le`: absence of nonzero real roots of $P(z)$ for
  $0 < \theta \le \theta_{\rm c}$.
- `existsUnique_pos_root_reducedPolyQ`, `existsUnique_pos_root_reducedPolyP`,
  `reducedPolyP_eval_eq_zero_iff`: Descartes' rule of signs analysis giving uniqueness of the
  positive root $z_0 \in (0, 2^{-1/(2n+1)})$ of $P(z)$ for $\theta_{\rm c} < \theta < 1$.

## Source correspondence

- Section 4, display after Eq. (4.6): `critThetaCoeff`, `critThetaCoeff_lt_of_add_two`.
- Section 4, Eq. (4.6): `reducedPolyP`, `reducedPolyQ`.
- Section 4, Eq. (4.7): `reducedPolyP_eval_two_inv_oddRoot_pos`,
  `existsUnique_pos_root_reducedPolyP`, `reducedPolyP_eval_eq_zero_iff`.
-/

public section

open Polynomial MeasureTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_1803_02867

/-! ### 1. Critical Threshold Sequence $\theta_{k,i}$ (Section 4) -/

section CriticalThresholds

/-- Critical parameter sequence $\theta_{k,i} = \frac{i}{k - i + 1}\frac{2n + 2 + i}{2n + i}$
appearing in the coefficients $r_\theta(k, i)$ of the reduced characteristic polynomial. -/
@[expose] noncomputable def critThetaCoeff (k n i : ℕ) : ℝ :=
  ((i : ℝ) / ((k : ℝ) - (i : ℝ) + 1)) *
    ((2 * (n : ℝ) + 2 + (i : ℝ)) / (2 * (n : ℝ) + (i : ℝ)))

/-- Definitional unfolding of `critThetaCoeff`. -/
theorem critThetaCoeff_def (k n i : ℕ) :
    critThetaCoeff k n i =
      ((i : ℝ) / ((k : ℝ) - (i : ℝ) + 1)) *
        ((2 * (n : ℝ) + 2 + (i : ℝ)) / (2 * (n : ℝ) + (i : ℝ))) := rfl

/-- At $i = 1$, $\theta_{k,1} = \theta_{\rm c}(k, n) = \frac{2n + 3}{k(2n + 1)}$. -/
theorem critThetaCoeff_one (k n : ℕ) :
    critThetaCoeff k n 1 = criticalTheta k n := by
  rw [critThetaCoeff_def, criticalTheta_def]
  push_cast
  field_simp
  ring

/-- Strict monotonicity $i \mapsto \theta_{k,i}$ along odd indices ($i \mapsto i + 2$) for
$1 \le i$ and $i + 2 \le k$. -/
theorem critThetaCoeff_lt_of_add_two {k i : ℕ} (n : ℕ) (hi1 : 1 ≤ i) (hik : i + 2 ≤ k) :
    critThetaCoeff k n i < critThetaCoeff k n (i + 2) := by
  rw [critThetaCoeff_def, critThetaCoeff_def]
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hik_real : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hik
  have hd1 : (0 : ℝ) < (k : ℝ) - (i : ℝ) + 1 := by linarith
  have hd2 : (0 : ℝ) < 2 * (n : ℝ) + (i : ℝ) := by linarith
  have hd3 : (0 : ℝ) < (k : ℝ) - ((i + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hd4 : (0 : ℝ) < 2 * (n : ℝ) + ((i + 2 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd3 hd4)]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have hdiff :
      ((i : ℝ) + 2) * (2 * (n : ℝ) + 2 + ((i : ℝ) + 2)) *
          (((k : ℝ) - (i : ℝ) + 1) * (2 * (n : ℝ) + (i : ℝ))) -
        (i : ℝ) * (2 * (n : ℝ) + 2 + (i : ℝ)) *
          (((k : ℝ) - ((i : ℝ) + 2) + 1) * (2 * (n : ℝ) + ((i : ℝ) + 2))) =
      8 * (k : ℝ) * (n : ℝ) ^ 2 + 8 * (k : ℝ) * (n : ℝ) * (i : ℝ) + 16 * (k : ℝ) * (n : ℝ) +
        2 * (k : ℝ) * (i : ℝ) ^ 2 + 4 * (k : ℝ) * (i : ℝ) + 6 * (i : ℝ) ^ 2 + 12 * (i : ℝ) +
        8 * (i : ℝ) * (n : ℝ) + 16 * (n : ℝ) + 8 * (n : ℝ) ^ 2 := by
    ring
  have hpos :
      0 < 8 * (k : ℝ) * (n : ℝ) ^ 2 + 8 * (k : ℝ) * (n : ℝ) * (i : ℝ) + 16 * (k : ℝ) * (n : ℝ) +
        2 * (k : ℝ) * (i : ℝ) ^ 2 + 4 * (k : ℝ) * (i : ℝ) + 6 * (i : ℝ) ^ 2 + 12 * (i : ℝ) +
        8 * (i : ℝ) * (n : ℝ) + 16 * (n : ℝ) + 8 * (n : ℝ) ^ 2 := by
    positivity
  linarith

/-- For $k \ge 3$, the top critical threshold $\theta_{k,k} = k \frac{2n + 2 + k}{2n + k}$
strictly exceeds $1$. -/
theorem one_lt_critThetaCoeff_self {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    1 < critThetaCoeff k n k := by
  rw [critThetaCoeff_def]
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd1 : (0 : ℝ) < (k : ℝ) - (k : ℝ) + 1 := by linarith
  have hd2 : (0 : ℝ) < 2 * (n : ℝ) + (k : ℝ) := by linarith
  rw [div_mul_div_comm, one_lt_div (mul_pos hd1 hd2)]
  nlinarith

end CriticalThresholds

/-! ### 2. Reduced Polynomials $F_2(z)$, $F_1(z)$, $P(z)$, and $Q(w)$ (Eq. (4.6)) -/

section ReducedPolynomials

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (z : ℝ) :
    (∑ j ∈ s, f j).eval z = ∑ j ∈ s, (f j).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, eval_add, ih]

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (d : ℕ) :
    (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
  simp

private lemma poly_continuous_eval (p : ℝ[X]) : Continuous (fun z : ℝ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial d c =>
    simp only [eval_monomial]
    exact continuous_const.mul (continuous_pow d)

/-- The even-power polynomial $F_2(z) = \sum_{j=0}^{\lfloor k/2 \rfloor}
\binom{k}{2j}\frac{2n+1}{2n+1+2j} 2^{2j/(2n+1)} z^{2j}$. -/
noncomputable def reducedEvenPoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    monomial (2 * j)
      ((Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)))

/-- The odd-power polynomial $F_1(z) = \sum_{j=0}^{\lfloor k/2 \rfloor}
\binom{k}{2j+1}\frac{2n+1}{2n+2+2j+1} 2^{2j/(2n+1)} z^{2j+1}$. -/
noncomputable def reducedOddPoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    monomial (2 * j + 1)
      ((Nat.choose k (2 * j + 1) : ℝ) *
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)))

/-- The odd characteristic polynomial $P(z) = z F_2(z) - \theta F_1(z)$. -/
noncomputable def reducedPolyP (k n : ℕ) (θ : ℝ) : ℝ[X] :=
  X * reducedEvenPoly k n - C θ * reducedOddPoly k n

/-- The reduced degree-$\lfloor k/2 \rfloor$ polynomial $Q(w)$ satisfying $P(z) = z Q(z^2)$. -/
noncomputable def reducedPolyQ (k n : ℕ) (θ : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    monomial j
      ((Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) -
      θ * ((Nat.choose k (2 * j + 1) : ℝ) *
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))))

/-- Evaluation formula for `reducedEvenPoly`. -/
theorem reducedEvenPoly_eval (k n : ℕ) (z : ℝ) :
    (reducedEvenPoly k n).eval z =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * z ^ (2 * j) := by
  simp [reducedEvenPoly, poly_eval_finset_sum]

/-- Evaluation formula for `reducedOddPoly`. -/
theorem reducedOddPoly_eval (k n : ℕ) (z : ℝ) :
    (reducedOddPoly k n).eval z =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j + 1) : ℝ) *
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * z ^ (2 * j + 1) := by
  simp [reducedOddPoly, poly_eval_finset_sum]

/-- Evaluation formula $P(z) = z F_2(z) - \theta F_1(z)$ for `reducedPolyP`. -/
theorem reducedPolyP_eval (k n : ℕ) (θ z : ℝ) :
    (reducedPolyP k n θ).eval z =
      z * (reducedEvenPoly k n).eval z - θ * (reducedOddPoly k n).eval z := by
  simp [reducedPolyP]

/-- For every $z \in \mathbb{R}$, $1 \le F_2(z)$ and hence $0 < F_2(z)$. -/
theorem one_le_reducedEvenPoly_eval (k n : ℕ) (z : ℝ) :
    1 ≤ (reducedEvenPoly k n).eval z := by
  rw [reducedEvenPoly_eval, Finset.sum_range_succ']
  have h0 :
      (Nat.choose k (2 * 0) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (0 : ℕ))) *
        (2 : ℝ) ^ ((2 * (0 : ℕ)) / (2 * (n : ℝ) + 1)) * z ^ (2 * 0) = 1 := by
    have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self hm]
  rw [h0]
  have hrest :
      0 ≤ ∑ j ∈ Finset.range (k / 2),
        (Nat.choose k (2 * (j + 1)) : ℝ) *
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * ((j + 1 : ℕ) : ℝ))) *
          (2 : ℝ) ^ ((2 * ((j + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) + 1)) * z ^ (2 * (j + 1)) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hz : 0 ≤ z ^ (2 * (j + 1)) := Even.pow_nonneg ⟨j + 1, by ring⟩ z
    positivity
  linarith

/-- Strict positivity $0 < F_2(z)$ for all $z \in \mathbb{R}$. -/
theorem reducedEvenPoly_eval_pos (k n : ℕ) (z : ℝ) :
    0 < (reducedEvenPoly k n).eval z :=
  lt_of_lt_of_le zero_lt_one (one_le_reducedEvenPoly_eval k n z)

/-- Even symmetry $F_2(-z) = F_2(z)$. -/
theorem reducedEvenPoly_eval_neg (k n : ℕ) (z : ℝ) :
    (reducedEvenPoly k n).eval (-z) = (reducedEvenPoly k n).eval z := by
  simp only [reducedEvenPoly_eval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Even.neg_pow ⟨j, by ring⟩]

/-- Odd symmetry $F_1(-z) = -F_1(z)$. -/
theorem reducedOddPoly_eval_neg (k n : ℕ) (z : ℝ) :
    (reducedOddPoly k n).eval (-z) = -(reducedOddPoly k n).eval z := by
  simp only [reducedOddPoly_eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Odd.neg_pow ⟨j, rfl⟩]
  ring

/-- Factorization $P(z) = z \cdot Q(z^2)$. -/
theorem reducedPolyP_eval_eq_mul_Q (k n : ℕ) (θ z : ℝ) :
    (reducedPolyP k n θ).eval z = z * (reducedPolyQ k n θ).eval (z ^ 2) := by
  simp only [reducedPolyP, reducedPolyQ, eval_sub, eval_mul, eval_X, eval_C,
    reducedEvenPoly_eval, reducedOddPoly_eval, poly_eval_finset_sum, eval_monomial]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow1 : z ^ (2 * j + 1) = z * (z ^ 2) ^ j := by
    rw [← pow_mul, pow_succ']
  have hpow2 : z ^ (2 * j) = (z ^ 2) ^ j := by
    rw [← pow_mul]
  rw [hpow1, hpow2]
  ring

/-- Projective representation of $V_{k,n}(x, y)$ for $x \neq 0$ in terms of $z = \theta y / x$:
$V_{k,n}(x, y) = (x^k F_2(z), x^k F_1(z))$. -/
theorem reducedOp_eq_eval_of_ne_zero (k n : ℕ) (θ : ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    reducedOp k n θ (x, y) =
      (x ^ k * (reducedEvenPoly k n).eval (θ * y / x),
       x ^ k * (reducedOddPoly k n).eval (θ * y / x)) := by
  ext
  · simp only [reducedOp_fst, reducedEvenPoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : 2 * j ≤ k
    · have hpow : x ^ k * (θ * y / x) ^ (2 * j) = x ^ (k - 2 * j) * (θ * y) ^ (2 * j) := by
        rw [div_pow, ← mul_div_assoc, mul_comm (x ^ k), mul_div_assoc, div_eq_mul_inv,
          ← pow_sub₀ x hx hjk, mul_comm]
      calc (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * x ^ (k - 2 * j) * (θ * y) ^ (2 * j)
        _ = (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
              (x ^ (k - 2 * j) * (θ * y) ^ (2 * j)) := by ring
        _ = (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
              (x ^ k * (θ * y / x) ^ (2 * j)) := by rw [← hpow]
        _ = x ^ k * ((Nat.choose k (2 * j) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * (θ * y / x) ^ (2 * j)) := by ring
    · have hch : Nat.choose k (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]
  · simp only [reducedOp_snd, reducedOddPoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : 2 * j + 1 ≤ k
    · have hpow : x ^ k * (θ * y / x) ^ (2 * j + 1) =
          x ^ (k - (2 * j + 1)) * (θ * y) ^ (2 * j + 1) := by
        rw [div_pow, ← mul_div_assoc, mul_comm (x ^ k), mul_div_assoc, div_eq_mul_inv,
          ← pow_sub₀ x hx hjk, mul_comm]
      calc (Nat.choose k (2 * j + 1) : ℝ) *
            ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
            x ^ (k - (2 * j + 1)) * (θ * y) ^ (2 * j + 1)
        _ = (Nat.choose k (2 * j + 1) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
              (x ^ (k - (2 * j + 1)) * (θ * y) ^ (2 * j + 1)) := by ring
        _ = (Nat.choose k (2 * j + 1) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
              (x ^ k * (θ * y / x) ^ (2 * j + 1)) := by rw [← hpow]
        _ = x ^ k * ((Nat.choose k (2 * j + 1) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
              (θ * y / x) ^ (2 * j + 1)) := by ring
    · have hch : Nat.choose k (2 * j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]

end ReducedPolynomials

/-! ### 3. Positivity at $z = 2^{-1/(2n+1)}$ and Root Uniqueness via Descartes' Rule of Signs -/

section RootAnalysis

private lemma intervalIntegral_finset_sum_poly {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext u
      simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma alt_choose_beta_sum_pos (k n : ℕ) :
    0 < ∑ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 / (2 * (n : ℝ) + 2 + (i : ℝ))) := by
  have hint :
      (∫ t in (0 : ℝ)..1, t ^ (2 * n + 1) * (1 - t) ^ k) =
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 / (2 * (n : ℝ) + 2 + (i : ℝ))) := by
    have hexpand : ∀ t : ℝ,
        t ^ (2 * n + 1) * (1 - t) ^ k =
          ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ)) * t ^ (2 * n + 1 + i) := by
      intro t
      rw [sub_eq_neg_add, add_pow (-t) 1 k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_pow, one_pow, mul_one, pow_add]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum_poly]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero]
      push_cast
      ring
    · intro i _
      exact (continuous_const.mul (continuous_pow (2 * n + 1 + i))).intervalIntegrable _ _
  rw [← hint]
  refine intervalIntegral.integral_pos zero_lt_one
    ((continuous_pow (2 * n + 1)).mul ((continuous_const.sub continuous_id).pow k)).continuousOn
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (by linarith [ht.2]) _))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩

/-- Strict positivity $P(2^{-1/(2n+1)}) > 0$ for all $k \ge 2$, $n \in \mathbb{N}$, and
$\theta < 1$, establishing the positivity criterion $z_0 < 2^{-1/(2n+1)}$. -/
theorem reducedPolyP_eval_two_inv_oddRoot_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθ1 : θ < 1) :
    0 < (reducedPolyP k n θ).eval ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))) := by
  set z : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))
  set m : ℝ := 2 * (n : ℝ) + 1
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hm_pos : 0 < m := by positivity
  have hpow_even : ∀ j : ℕ,
      (2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j + 1) = z := by
    intro j
    rw [← Real.rpow_natCast z, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    field_simp [hm_pos.ne']
    ring
  have heval :
      (reducedPolyP k n θ).eval z =
        m * z *
          ((∑ j ∈ Finset.range (k / 2 + 1),
              (Nat.choose k (2 * j) : ℝ) * (1 / (m + 2 * (j : ℝ)))) -
            θ * ∑ j ∈ Finset.range (k / 2 + 1),
              (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2))) := by
    simp only [reducedPolyP, eval_sub, eval_mul, eval_X, eval_C,
      reducedEvenPoly_eval, reducedOddPoly_eval, Finset.mul_sum]
    have h1 :
        (∑ j ∈ Finset.range (k / 2 + 1),
            z * ((Nat.choose k (2 * j) : ℝ) * (m / (m + 2 * (j : ℝ))) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j))) =
          m * z * ∑ j ∈ Finset.range (k / 2 + 1),
            (Nat.choose k (2 * j) : ℝ) * (1 / (m + 2 * (j : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z * z ^ (2 * j) = z ^ (2 * j + 1) := (pow_succ' z (2 * j)).symm
      calc z * ((Nat.choose k (2 * j) : ℝ) * (m / (m + 2 * (j : ℝ))) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j))
        _ = (Nat.choose k (2 * j) : ℝ) * (m / (m + 2 * (j : ℝ))) *
              ((2 : ℝ) ^ ((2 * (j : ℝ)) / m) * (z * z ^ (2 * j))) := by ring
        _ = (Nat.choose k (2 * j) : ℝ) * (m / (m + 2 * (j : ℝ))) * z := by
              rw [hzj, hpow_even]
        _ = m * z * ((Nat.choose k (2 * j) : ℝ) * (1 / (m + 2 * (j : ℝ)))) := by ring
    have h2 :
        (∑ j ∈ Finset.range (k / 2 + 1),
            θ * ((Nat.choose k (2 * j + 1) : ℝ) * (m / (m + 2 * (j : ℝ) + 2)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j + 1))) =
          m * z * (θ * ∑ j ∈ Finset.range (k / 2 + 1),
            (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc θ * ((Nat.choose k (2 * j + 1) : ℝ) * (m / (m + 2 * (j : ℝ) + 2)) *
            (2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j + 1))
        _ = θ * ((Nat.choose k (2 * j + 1) : ℝ) * (m / (m + 2 * (j : ℝ) + 2)) *
              ((2 : ℝ) ^ ((2 * (j : ℝ)) / m) * z ^ (2 * j + 1))) := by ring
        _ = θ * ((Nat.choose k (2 * j + 1) : ℝ) * (m / (m + 2 * (j : ℝ) + 2)) * z) := by
              rw [hpow_even]
        _ = m * z * (θ * ((Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2)))) := by
              ring
    have h2' :
        (∑ j ∈ Finset.range (k / 2 + 1),
            θ * ((Nat.choose k (2 * j + 1) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * z ^ (2 * j + 1))) =
          m * z * (θ * ∑ j ∈ Finset.range (k / 2 + 1),
            (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2))) := by
      convert h2 using 5 with j _
      dsimp only [m]
      ring
    rw [h1, h2']
    simp_rw [← Finset.mul_sum]
    ring
  rw [heval]
  have hodd_sum_pos :
      0 < ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2)) := by
    have hk2 : 0 < k / 2 + 1 := by omega
    rw [Finset.sum_range_succ']
    have h0 :
        0 < (Nat.choose k (2 * 0 + 1) : ℝ) * (1 / (m + 2 * (0 : ℕ) + 2)) := by
      simp only [mul_zero, zero_add, Nat.choose_one_right, CharP.cast_eq_zero, add_zero]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hrest :
        0 ≤ ∑ j ∈ Finset.range (k / 2),
          (Nat.choose k (2 * (j + 1) + 1) : ℝ) * (1 / (m + 2 * ((j + 1 : ℕ) : ℝ) + 2)) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  have halt_split :
      (∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 / (m + 1 + (i : ℝ)))) =
      (∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j) : ℝ) * (1 / (m + 1 + 2 * (j : ℝ)))) -
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2)) := by
    let b : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 / (m + 1 + (i : ℝ)))
    have hb_gt : ∀ i, k < i → b i = 0 := fun i hi ↦ by
      simp [b, Nat.choose_eq_zero_of_lt hi]
    have hb_even : ∀ j, b (2 * j) = (Nat.choose k (2 * j) : ℝ) * (1 / (m + 1 + 2 * (j : ℝ))) := by
      intro j
      have hev : (-1 : ℝ) ^ (2 * j) = 1 := Even.neg_one_pow ⟨j, two_mul j⟩
      simp [b, hev]
    have hb_odd :
        ∀ j, b (2 * j + 1) = -((Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2))) := by
      intro j
      have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
      simp only [b, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hsum_even_odd :
        ∑ i ∈ Finset.range (k + 1), b i =
          (∑ j ∈ Finset.range (k / 2 + 1), b (2 * j)) +
            ∑ j ∈ Finset.range (k / 2 + 1), b (2 * j + 1) := by
      have haux : ∀ q : ℕ, ∑ i ∈ Finset.range (2 * q + 1), b i =
          (∑ j ∈ Finset.range (q + 1), b (2 * j)) + ∑ j ∈ Finset.range q, b (2 * j + 1) := by
        intro q
        induction q with
        | zero => simp
        | succ r ih =>
          have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          conv_rhs =>
            rw [Finset.sum_range_succ (fun j ↦ b (2 * j)) (r + 1),
              Finset.sum_range_succ (fun j ↦ b (2 * j + 1)) r]
          have e1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
          rw [e1]
          ring
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · have hq : (2 * q) / 2 = q := by omega
        rw [hq, haux]
        conv_rhs => rw [Finset.sum_range_succ (fun j ↦ b (2 * j + 1)) q]
        rw [hb_gt (2 * q + 1) (by omega), add_zero]
      · have hq : (2 * q + 1) / 2 = q := by omega
        have hstep : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
        rw [hq, hstep]
        have hpad : ∑ i ∈ Finset.range (2 * (q + 1)), b i =
            ∑ i ∈ Finset.range (2 * (q + 1) + 1), b i := by
          rw [Finset.sum_range_succ, hb_gt (2 * (q + 1)) (by omega), add_zero]
        rw [hpad, haux]
        conv_lhs => rw [Finset.sum_range_succ (fun j ↦ b (2 * j)) (q + 1)]
        rw [hb_gt (2 * (q + 1)) (by omega), add_zero]
    change ∑ i ∈ Finset.range (k + 1), b i = _
    rw [hsum_even_odd]
    simp_rw [hb_even, hb_odd, Finset.sum_neg_distrib, sub_eq_add_neg]
  have halt_pos :
      0 < ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * (1 / (m + 1 + (i : ℝ))) := by
    convert alt_choose_beta_sum_pos k n using 4 with i _
    dsimp only [m]
    ring
  rw [halt_split] at halt_pos
  have heven_le :
      (∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j) : ℝ) * (1 / (m + 1 + 2 * (j : ℝ)))) ≤
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j) : ℝ) * (1 / (m + 2 * (j : ℝ))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdiff :
      0 < (∑ j ∈ Finset.range (k / 2 + 1),
            (Nat.choose k (2 * j) : ℝ) * (1 / (m + 2 * (j : ℝ)))) -
          θ * ∑ j ∈ Finset.range (k / 2 + 1),
            (Nat.choose k (2 * j + 1) : ℝ) * (1 / (m + 2 * (j : ℝ) + 2)) := by
    nlinarith
  positivity

private noncomputable def reducedQCoeff (k n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
      (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) -
    θ * ((Nat.choose k (2 * j + 1) : ℝ) *
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
      (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)))

private lemma reducedQCoeff_zero (k n : ℕ) (θ : ℝ) :
    reducedQCoeff k n θ 0 =
      1 - θ * ((k : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 3))) := by
  simp only [reducedQCoeff, Nat.cast_zero, mul_zero, zero_add, Nat.choose_zero_right,
    Nat.cast_one, zero_div, Real.rpow_zero, mul_one, Nat.choose_one_right, add_zero]
  have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_self hm]
  ring

private lemma reducedQCoeff_eq_mul_sub {k n j : ℕ} (hjk : 2 * j + 1 ≤ k) (θ : ℝ) :
    ∃ b : ℝ, 0 < b ∧ reducedQCoeff k n θ j = (critThetaCoeff k n (2 * j + 1) - θ) * b := by
  let b : ℝ := (Nat.choose k (2 * j + 1) : ℝ) *
    ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
    (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))
  have hb : 0 < b := by
    have hch : 0 < Nat.choose k (2 * j + 1) := Nat.choose_pos hjk
    dsimp [b]
    positivity
  refine ⟨b, hb, ?_⟩
  have hratio :
      (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) =
        critThetaCoeff k n (2 * j + 1) * b := by
    rw [critThetaCoeff_def]
    dsimp [b]
    have hch_rel : (Nat.choose k (2 * j + 1) : ℝ) * ((2 * (j : ℝ) + 1) : ℝ) =
        (Nat.choose k (2 * j) : ℝ) * ((k : ℝ) - (2 * (j : ℝ))) := by
      have hnat := Nat.choose_succ_right_eq k (2 * j)
      have hcast : ((Nat.choose k (2 * j + 1) * (2 * j + 1) : ℕ) : ℝ) =
          ((Nat.choose k (2 * j) * (k - 2 * j) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 2 * j ≤ k)] at hcast
      exact hcast
    have hjk_real : (2 : ℝ) * (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
    have hd0 : (k : ℝ) - 2 * (j : ℝ) ≠ 0 := by linarith
    have hd1 : (k : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith
    have hd2 : 2 * (n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd3 : 2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    have hd0' : (k : ℝ) - 2 * (j : ℝ) ≠ 0 := hd0
    have hd1' : (k : ℝ) - (2 * (j : ℝ) + 1) + 1 ≠ 0 := by linarith
    have hd2' : 2 * (n : ℝ) + (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    calc (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))
      _ = ((Nat.choose k (2 * j) : ℝ) * ((k : ℝ) - 2 * (j : ℝ))) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2 + (2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))) /
            (((k : ℝ) - (2 * (j : ℝ) + 1) + 1) * (2 * (n : ℝ) + (2 * (j : ℝ) + 1)) *
              (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) := by
          field_simp [hd0', hd1', hd2', hd3]
          ring
      _ = ((Nat.choose k (2 * j + 1) : ℝ) * (2 * (j : ℝ) + 1)) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2 + (2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))) /
            (((k : ℝ) - (2 * (j : ℝ) + 1) + 1) * (2 * (n : ℝ) + (2 * (j : ℝ) + 1)) *
              (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) := by rw [← hch_rel]
      _ = ((2 * (j : ℝ) + 1) / ((k : ℝ) - (2 * (j : ℝ) + 1) + 1)) *
            ((2 * (n : ℝ) + 2 + (2 * (j : ℝ) + 1)) / (2 * (n : ℝ) + (2 * (j : ℝ) + 1))) *
            ((Nat.choose k (2 * j + 1) : ℝ) *
              ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
              (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1))) := by
          field_simp [hd1', hd2', hd3]
  dsimp [reducedQCoeff, b] at hratio ⊢
  rw [hratio]
  ring

private lemma reducedQCoeff_pos_of_lt_crit {k n j : ℕ} (hjk : 2 * j + 1 ≤ k)
    {θ : ℝ} (hθ : θ < critThetaCoeff k n (2 * j + 1)) :
    0 < reducedQCoeff k n θ j := by
  obtain ⟨b, hb, heq⟩ := reducedQCoeff_eq_mul_sub (n := n) hjk θ
  rw [heq]
  exact mul_pos (sub_pos.mpr hθ) hb

private lemma reducedQCoeff_top_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ : ℝ} (hθ1 : θ < 1) :
    0 < reducedQCoeff k n θ (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : (2 * s) / 2 = s := by omega
    rw [hs, reducedQCoeff]
    have hch0 : Nat.choose (2 * s) (2 * s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hch0, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.choose_self, Nat.cast_one,
      one_mul]
    positivity
  · have hs : (2 * s + 1) / 2 = s := by omega
    rw [hs]
    refine reducedQCoeff_pos_of_lt_crit (by omega) ?_
    have htop := one_lt_critThetaCoeff_self (by omega : 3 ≤ 2 * s + 1) n
    linarith

private lemma critThetaCoeff_lt_of_odd_lt {k : ℕ} (n : ℕ) {i₁ i₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hi12 : i₁ < i₂) (hi2k : i₂ ≤ k) (hpar : i₁ % 2 = i₂ % 2) :
    critThetaCoeff k n i₁ < critThetaCoeff k n i₂ := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i₂ - i₁ = d := ⟨i₂ - i₁, rfl⟩
  induction d using Nat.strong_induction_on generalizing i₁ i₂ with
  | ind d ih =>
    have hge2 : i₁ + 2 ≤ i₂ := by omega
    rcases eq_or_lt_of_le hge2 with rfl | hgt
    · exact critThetaCoeff_lt_of_add_two n hi1 hi2k
    · refine lt_trans (critThetaCoeff_lt_of_add_two n hi1 (by omega)) ?_
      exact ih (i₂ - (i₁ + 2)) (by omega) (by omega) (by omega) hi2k (by omega) rfl

private lemma reducedQCoeff_pos_of_lt {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ : ℝ} (hθ1 : θ < 1)
    {j₁ j₂ : ℕ} (hj12 : j₁ < j₂) (hj2 : j₂ ≤ k / 2) (h1 : 0 < reducedQCoeff k n θ j₁) :
    0 < reducedQCoeff k n θ j₂ := by
  rcases eq_or_lt_of_le hj2 with rfl | hj2_lt
  · exact reducedQCoeff_top_pos hk n hθ1
  · have hk_div : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have h2j1 : 2 * j₁ + 1 ≤ k := by omega
    have h2j2 : 2 * j₂ + 1 ≤ k := by omega
    obtain ⟨b₁, hb₁, heq₁⟩ := reducedQCoeff_eq_mul_sub (n := n) h2j1 θ
    rw [heq₁] at h1
    have hθ_lt : θ < critThetaCoeff k n (2 * j₁ + 1) :=
      sub_pos.mp (pos_of_mul_pos_left h1 hb₁.le)
    have hcrit_lt : critThetaCoeff k n (2 * j₁ + 1) < critThetaCoeff k n (2 * j₂ + 1) :=
      critThetaCoeff_lt_of_odd_lt n (by omega) (by omega) h2j2 (by omega)
    exact reducedQCoeff_pos_of_lt_crit h2j2 (lt_trans hθ_lt hcrit_lt)

/-- For $\theta \le \theta_{\rm c}(k, n)$, the odd polynomial $P(z)$ has no nonzero real roots. -/
theorem no_ne_zero_root_reducedPolyP_of_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : θ ≤ criticalTheta k n) {z : ℝ} (hz : z ≠ 0) :
    (reducedPolyP k n θ).eval z ≠ 0 := by
  rw [reducedPolyP_eval_eq_mul_Q]
  refine mul_ne_zero hz ?_
  have hw_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hQ_eval : (reducedPolyQ k n θ).eval (z ^ 2) =
      ∑ j ∈ Finset.range (k / 2 + 1), reducedQCoeff k n θ j * (z ^ 2) ^ j := by
    simp [reducedPolyQ, reducedQCoeff, poly_eval_finset_sum, sub_mul, Finset.sum_sub_distrib]
  rw [hQ_eval]
  have hk_div : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hc0 : 0 ≤ reducedQCoeff k n θ 0 := by
    rw [reducedQCoeff_zero]
    rw [criticalTheta_def] at hθc
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hmul : θ * ((k : ℝ) * (2 * (n : ℝ) + 1)) ≤ 2 * (n : ℝ) + 3 :=
      (le_div_iff₀ (by positivity)).mp hθc
    have hd : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    rw [sub_nonneg, ← mul_assoc, ← mul_div_assoc, div_le_one hd]
    linarith
  have hc_pos_of_ge_one : ∀ j : ℕ, 1 ≤ j → j ≤ k / 2 → 0 < reducedQCoeff k n θ j := by
    intro j hj1 hj_le
    rcases eq_or_lt_of_le hj_le with rfl | hj_lt
    · rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
      · have hs : (2 * s) / 2 = s := by omega
        rw [hs, reducedQCoeff]
        have hch0 : Nat.choose (2 * s) (2 * s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [hch0, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.choose_self,
          Nat.cast_one, one_mul]
        positivity
      · have hs : (2 * s + 1) / 2 = s := by omega
        rw [hs]
        refine reducedQCoeff_pos_of_lt_crit (by omega) ?_
        have htop := one_lt_critThetaCoeff_self (by omega : 3 ≤ 2 * s + 1) n
        have hcrit1 : criticalTheta (2 * s + 1) n ≤ 1 :=
          criticalTheta_le_one_of_three_le (by omega) n
        linarith
    · have h2j : 2 * j + 1 ≤ k := by omega
      refine reducedQCoeff_pos_of_lt_crit h2j ?_
      have hcrit_lt : critThetaCoeff k n 1 < critThetaCoeff k n (2 * j + 1) :=
        critThetaCoeff_lt_of_odd_lt n le_rfl (by omega) h2j (by omega)
      rw [critThetaCoeff_one] at hcrit_lt
      linarith
  have hrest_nonneg : ∀ j ∈ Finset.range (k / 2 + 1),
      0 ≤ reducedQCoeff k n θ j * (z ^ 2) ^ j := by
    intro j hj
    have hj_le : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hc0]
    · exact mul_nonneg (hc_pos_of_ge_one j (by omega) hj_le).le (pow_nonneg hw_pos.le j)
  have hsum_pos : 0 < ∑ j ∈ Finset.range (k / 2 + 1), reducedQCoeff k n θ j * (z ^ 2) ^ j := by
    refine Finset.sum_pos' hrest_nonneg ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simpa using mul_pos (hc_pos_of_ge_one 1 le_rfl (by omega)) hw_pos
  exact hsum_pos.ne'

private lemma signVariations_replicate_pos_eq_zero (b : ℕ) :
    (List.replicate (b + 1) (1 : SignType)).signVariations = 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, List.replicate_succ,
      List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide)]
    simp only [↓reduceIte, add_zero]
    rw [← List.replicate_succ]
    exact ih

private lemma signVariations_replicate_neg_eq_zero (a : ℕ) :
    (List.replicate (a + 1) (-1 : SignType)).signVariations = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.replicate_succ,
      List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide)]
    simp only [↓reduceIte, add_zero]
    rw [← List.replicate_succ]
    exact ih

private lemma signVariations_replicate_neg_append_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (List.replicate a (-1 : SignType) ++ List.replicate b (1 : SignType)).signVariations = 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  clear ha hb
  induction a' with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
    rw [List.replicate_succ, List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide)]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [← List.replicate_succ, signVariations_replicate_pos_eq_zero]
  | succ a' ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
      List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide)]
    split_ifs with h
    · exact ih
    · exact absurd rfl h

private lemma filter_neg_append_filter_pos_of_pairwise :
    ∀ (l : List ℝ), (∀ x ∈ l, x ≠ 0) → l.Pairwise (fun a b ↦ 0 < a → 0 < b) →
      l = l.filter (fun x ↦ decide (x < 0)) ++ l.filter (fun x ↦ decide (0 < x))
  | [], _, _ => rfl
  | x :: xs, hne, hpair => by
    have hx_ne : x ≠ 0 := hne x (List.mem_cons_self ..)
    have hxs_ne : ∀ y ∈ xs, y ≠ 0 := fun y hy ↦ hne y (List.mem_cons_of_mem _ hy)
    rcases List.pairwise_cons.mp hpair with ⟨hx_rel, hxs_pair⟩
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [List.filter_cons_of_pos (by simp [hx_neg]),
        List.filter_cons_of_neg (by simp [not_lt.mpr hx_neg.le]), List.cons_append]
      congr 1
      exact filter_neg_append_filter_pos_of_pairwise xs hxs_ne hxs_pair
    · exact absurd rfl hx_ne
    · have hall_pos : ∀ y ∈ xs, 0 < y := fun y hy ↦ hx_rel y hy hx_pos
      have hneg_nil : xs.filter (fun y ↦ decide (y < 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [not_lt.mpr (hall_pos y hy).le]
      have hpos_eq : xs.filter (fun y ↦ decide (0 < y)) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        simp [hall_pos y hy]
      rw [List.filter_cons_of_neg (by simp [not_lt.mpr hx_pos.le]),
        List.filter_cons_of_pos (by simp [hx_pos]), hneg_nil, hpos_eq, List.nil_append]

private lemma reducedPolyQ_eval_zero {k : ℕ} (n : ℕ) (θ : ℝ) :
    (reducedPolyQ k n θ).eval 0 = reducedQCoeff k n θ 0 := by
  have hQ_eval : (reducedPolyQ k n θ).eval 0 =
      ∑ j ∈ Finset.range (k / 2 + 1), reducedQCoeff k n θ j * (0 : ℝ) ^ j := by
    simp [reducedPolyQ, reducedQCoeff, poly_eval_finset_sum, sub_mul, Finset.sum_sub_distrib]
  rw [hQ_eval, Finset.sum_range_succ']
  simp

private lemma reducedQCoeff_zero_neg_of_criticalTheta_lt {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) :
    reducedQCoeff k n θ 0 < 0 := by
  rw [reducedQCoeff_zero]
  rw [criticalTheta_def] at hθc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmul : 2 * (n : ℝ) + 3 < θ * ((k : ℝ) * (2 * (n : ℝ) + 1)) :=
    (div_lt_iff₀ (by positivity)).mp hθc
  have hd : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  rw [sub_neg, ← mul_assoc, ← mul_div_assoc, one_lt_div hd]
  linarith

/-- For $\theta_{\rm c}(k, n) < \theta < 1$, the reduced polynomial $Q(w)$ has sign variations
equal to $1$, hence by Descartes' rule of signs
(`Polynomial.descartes_rule_of_signs_of_isRealClosed`) a unique positive root $w_0 > 0$. -/
theorem existsUnique_pos_root_reducedPolyQ {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1) :
    ∃! w₀ : ℝ, 0 < w₀ ∧ (reducedPolyQ k n θ).eval w₀ = 0 := by
  set Q := reducedPolyQ k n θ
  set s := k / 2
  have hs1 : 1 ≤ s := by omega
  have hc_coeff : ∀ j, Q.coeff j = if j ≤ s then reducedQCoeff k n θ j else 0 := by
    intro j
    have hcoeff_sum :
        Q.coeff j = ∑ i ∈ Finset.range (s + 1), (monomial i (reducedQCoeff k n θ i)).coeff j := by
      dsimp [Q, s, reducedPolyQ, reducedQCoeff]
      rw [poly_coeff_finset_sum]
    rw [hcoeff_sum]
    by_cases hj : j ≤ s
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp (h ▸ hi)))
      simp [hij.symm]
  have hcs_pos : 0 < reducedQCoeff k n θ s := reducedQCoeff_top_pos hk n hθ1
  have hdeg : Q.natDegree = s := by
    refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc_coeff, ite_eq_right_iff]
      intro hle
      omega
    · refine le_natDegree_of_ne_zero ?_
      rw [hc_coeff, ite_eq_left_iff.mpr (by omega)]
      exact hcs_pos.ne'
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hc0_neg : reducedQCoeff k n θ 0 < 0 := reducedQCoeff_zero_neg_of_criticalTheta_lt hk n hθc
  have hsignVar : Q.signVariations = 1 := by
    rw [Polynomial.signVariations_eq_signVariations_map_coeff hQ_ne, hdeg]
    have hcoeff_eq :
        (List.range (s + 1)).map (⇑Q.coeff) = (List.range (s + 1)).map (reducedQCoeff k n θ) := by
      refine List.map_congr_left fun j hj ↦ ?_
      rw [List.mem_range] at hj
      rw [hc_coeff, ite_eq_left_iff.mpr (by omega)]
    rw [hcoeff_eq, ← List.signVariations_filter_ne_zero]
    set l := ((List.range (s + 1)).map (reducedQCoeff k n θ)).filter
      (fun x ↦ !decide (x = 0))
    have hpair_full :
        ((List.range (s + 1)).map (reducedQCoeff k n θ)).Pairwise (fun a b ↦ 0 < a → 0 < b) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      exact reducedQCoeff_pos_of_lt hk n hθ1 hij (by omega)
    have hpair : l.Pairwise (fun a b ↦ 0 < a → 0 < b) := hpair_full.filter _
    have hne : ∀ x ∈ l, x ≠ 0 := by
      intro x hx
      have := (List.mem_filter.mp hx).2
      simpa using this
    have h0_mem : reducedQCoeff k n θ 0 ∈ l := by
      rw [List.mem_filter]
      exact ⟨List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, by simp [hc0_neg.ne]⟩
    have hs_mem : reducedQCoeff k n θ s ∈ l := by
      rw [List.mem_filter]
      exact ⟨List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩, by simp [hcs_pos.ne']⟩
    let lneg := l.filter (fun x ↦ decide (x < 0))
    let lpos := l.filter (fun x ↦ decide (0 < x))
    have hl_split : l = lneg ++ lpos := filter_neg_append_filter_pos_of_pairwise l hne hpair
    have hneg_len : 1 ≤ lneg.length := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨h0_mem, by simp [hc0_neg]⟩)
    have hpos_len : 1 ≤ lpos.length := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨hs_mem, by simp [hcs_pos]⟩)
    have hmap_neg : lneg.map SignType.sign = List.replicate lneg.length (-1 : SignType) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx_neg : x < 0 := by simpa using (List.mem_filter.mp hx).2
      exact sign_eq_neg_one_iff.mpr hx_neg
    have hmap_pos : lpos.map SignType.sign = List.replicate lpos.length (1 : SignType) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx_pos : 0 < x := by simpa using (List.mem_filter.mp hx).2
      exact sign_eq_one_iff.mpr hx_pos
    rw [← List.signVariations_map_sign, hl_split, List.map_append, hmap_neg, hmap_pos]
    exact signVariations_replicate_neg_append_pos hneg_len hpos_len
  obtain ⟨ν, ⟨m, hm⟩, hcount⟩ := Polynomial.descartes_rule_of_signs_of_isRealClosed Q
  rw [hsignVar] at hcount
  have hν0 : ν = 0 := by omega
  subst hν0
  rw [add_zero] at hcount
  have hpos_count : 0 < Q.roots.countP (fun r ↦ 0 < r) := by
    rw [hcount]
    decide
  obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ := Multiset.countP_pos.mp hpos_count
  have hw₀_eval : Q.eval w₀ = 0 := (mem_roots hQ_ne).mp hw₀_mem
  refine ⟨w₀, ⟨hw₀_pos, hw₀_eval⟩, ?_⟩
  intro w₁ ⟨hw₁_pos, hw₁_eval⟩
  by_contra hne_w
  have hw₁_mem : w₁ ∈ Q.roots := (mem_roots hQ_ne).mpr hw₁_eval
  have hw₁_erase : w₁ ∈ Q.roots.erase w₀ := (Multiset.mem_erase_of_ne hne_w).mpr hw₁_mem
  have herase_pos : 0 < (Q.roots.erase w₀).countP (fun r ↦ 0 < r) :=
    Multiset.countP_pos.mpr ⟨w₁, hw₁_erase, hw₁_pos⟩
  have hsplit_count : Q.roots.countP (fun r ↦ 0 < r) =
      (Q.roots.erase w₀).countP (fun r ↦ 0 < r) + 1 := by
    have hcons := Multiset.cons_erase hw₀_mem
    have hcp := congrArg (Multiset.countP (fun r ↦ 0 < r)) hcons
    rw [Multiset.countP_cons_of_pos _ hw₀_pos] at hcp
    exact hcp.symm
  omega

/-- For $\theta_{\rm c}(k, n) < \theta < 1$, the odd characteristic polynomial $P(z)$ has a
unique positive root $z_0 > 0$, and it satisfies $z_0 < 2^{-1/(2n+1)}$. -/
theorem existsUnique_pos_root_reducedPolyP {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1) :
    ∃! z₀ : ℝ, 0 < z₀ ∧ (reducedPolyP k n θ).eval z₀ = 0 ∧
      z₀ < (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) := by
  obtain ⟨w₀, ⟨hw₀_pos, hw₀_eval⟩, hw₀_uniq⟩ :=
    existsUnique_pos_root_reducedPolyQ hk n hθc hθ1
  set z_crit : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))
  have hz_crit_pos : 0 < z_crit := Real.rpow_pos_of_pos (by norm_num) _
  have hP_crit : 0 < (reducedPolyP k n θ).eval z_crit :=
    reducedPolyP_eval_two_inv_oddRoot_pos hk n hθ1
  rw [reducedPolyP_eval_eq_mul_Q] at hP_crit
  have hQ_crit : 0 < (reducedPolyQ k n θ).eval (z_crit ^ 2) :=
    pos_of_mul_pos_right hP_crit hz_crit_pos.le
  have hQ_zero : (reducedPolyQ k n θ).eval 0 < 0 := by
    rw [reducedPolyQ_eval_zero]
    exact reducedQCoeff_zero_neg_of_criticalTheta_lt hk n hθc
  have hw₀_lt_sq : w₀ < z_crit ^ 2 := by
    by_contra hge
    push Not at hge
    have h0_le : (0 : ℝ) ≤ z_crit ^ 2 := sq_nonneg z_crit
    obtain ⟨w', ⟨hw'_0, hw'_le⟩, hw'_eval⟩ :=
      intermediate_value_Icc h0_le (poly_continuous_eval (reducedPolyQ k n θ)).continuousOn
        (⟨hQ_zero.le, hQ_crit.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    rcases eq_or_lt_of_le hw'_le with rfl | hw'_lt
    · linarith
    · have hw'_pos : 0 < w' := by
        rcases eq_or_lt_of_le hw'_0 with h0 | hpos
        · rw [← h0] at hw'_eval
          linarith
        · exact hpos
      have hw'_eq_w₀ : w' = w₀ := hw₀_uniq w' ⟨hw'_pos, hw'_eval⟩
      linarith
  set z₀ : ℝ := Real.sqrt w₀
  have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr hw₀_pos
  have hz₀_sq : z₀ ^ 2 = w₀ := Real.sq_sqrt hw₀_pos.le
  have hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0 := by
    rw [reducedPolyP_eval_eq_mul_Q, hz₀_sq, hw₀_eval, mul_zero]
  have hz₀_lt : z₀ < z_crit := by
    have h1 : z₀ ^ 2 < z_crit ^ 2 := by rw [hz₀_sq]; exact hw₀_lt_sq
    nlinarith
  refine ⟨z₀, ⟨hz₀_pos, hz₀_eval, hz₀_lt⟩, ?_⟩
  intro z₁ ⟨hz₁_pos, hz₁_eval, _⟩
  rw [reducedPolyP_eval_eq_mul_Q] at hz₁_eval
  have hQ₁ : (reducedPolyQ k n θ).eval (z₁ ^ 2) = 0 :=
    (mul_eq_zero.mp hz₁_eval).resolve_left hz₁_pos.ne'
  have hsq_eq : z₁ ^ 2 = w₀ := hw₀_uniq (z₁ ^ 2) ⟨sq_pos_of_ne_zero hz₁_pos.ne', hQ₁⟩
  have h1 : z₁ ^ 2 = z₀ ^ 2 := by rw [hsq_eq, hz₀_sq]
  nlinarith

/-- Complete characterization of the real roots of $P(z)$ for $\theta_{\rm c}(k, n) < \theta < 1$:
$P(z) = 0 \iff z = 0 \vee z = z_0 \vee z = -z_0$. -/
theorem reducedPolyP_eval_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1)
    {z₀ : ℝ} (hz₀_pos : 0 < z₀) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) (z : ℝ) :
    (reducedPolyP k n θ).eval z = 0 ↔ z = 0 ∨ z = z₀ ∨ z = -z₀ := by
  obtain ⟨w₀, ⟨_, hw₀_eval⟩, hw₀_uniq⟩ :=
    existsUnique_pos_root_reducedPolyQ hk n hθc hθ1
  rw [reducedPolyP_eval_eq_mul_Q] at hz₀_eval
  have hz₀_sq : z₀ ^ 2 = w₀ := hw₀_uniq (z₀ ^ 2) ⟨sq_pos_of_ne_zero hz₀_pos.ne',
    (mul_eq_zero.mp hz₀_eval).resolve_left hz₀_pos.ne'⟩
  rw [reducedPolyP_eval_eq_mul_Q, mul_eq_zero]
  constructor
  · rintro (rfl | hQz)
    · exact Or.inl rfl
    · right
      have hz_ne : z ≠ 0 := by
        rintro rfl
        have h1 : (reducedPolyQ k n θ).eval 0 = 0 := by simpa using hQz
        have h3 : (reducedPolyQ k n θ).eval 0 < 0 := by
          rw [reducedPolyQ_eval_zero]
          exact reducedQCoeff_zero_neg_of_criticalTheta_lt hk n hθc
        linarith
      have hz_sq : z ^ 2 = w₀ := hw₀_uniq (z ^ 2) ⟨sq_pos_of_ne_zero hz_ne, hQz⟩
      rw [← hz₀_sq] at hz_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [hz₀_sq]
      exact hw₀_eval
    · right
      rw [neg_sq, hz₀_sq]
      exact hw₀_eval

end RootAnalysis

end Papers.arxiv_1803_02867
