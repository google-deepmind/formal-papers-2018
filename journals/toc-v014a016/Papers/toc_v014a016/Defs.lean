module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Numerical Estimates, and Multi-r-ic Formulas

This module formalizes Section 1 (Definition 1.1) and Section 3 (Proposition 3.1, Definitions 3.2
and 3.3, Proposition 3.4) of Kayal, Saha, and Tavenas, *On the Size of Homogeneous and of
Depth-Four Formulas with Low Individual Degree* (`toc-v014a016`,
`doi:10.4086/toc.2018.v014a016`).

## Main definitions

* `Papers.toc_v014a016.expVectorsLe`, `Papers.toc_v014a016.monomialsOfDegEq`,
  `Papers.toc_v014a016.monomialsOfDegLe`, `Papers.toc_v014a016.zDegree`,
  `Papers.toc_v014a016.monomialZSupp`, `Papers.toc_v014a016.polyZSuppSize`,
  `Papers.toc_v014a016.IsIsomorphicPoly`, `Papers.toc_v014a016.zeroOut`: polynomial
  support, `z`-degree, variable-renaming isomorphism, and zero-out homomorphism `σ_y`.
* `Papers.toc_v014a016.formalDeg`, `Papers.toc_v014a016.treeLeaves`,
  `Papers.toc_v014a016.IsHomogeneousFormula`: formal individual degrees, leaf size, and
  homogeneity on unbounded fan-in arithmetic formulas (`Cslib.Circuits.Arithmetic.SPFormula`).
* `Papers.toc_v014a016.degSupp`, `Papers.toc_v014a016.IsMultiRPoly`,
  `Papers.toc_v014a016.IsMultiRFormula`, `Papers.toc_v014a016.CertifiedFormula`: multi-`r`-ic
  polynomials, formulas, and certified multi-`r`-ic formulas (Definitions 3.2 and 3.3).

## Main results

* `Papers.toc_v014a016.div_pow_le_choose`, `Papers.toc_v014a016.choose_le_exp_mul_div_pow`,
  `Papers.toc_v014a016.centralBinom_lower_bound`,
  `Papers.toc_v014a016.centralBinom_upper_bound`,
  `Papers.toc_v014a016.choose_half_le_two_pow_div_sqrt`,
  `Papers.toc_v014a016.choose_half_ge_two_pow_div_two_sqrt`,
  `Papers.toc_v014a016.one_add_le_exp`, `Papers.toc_v014a016.exp_le_one_add_two_mul`:
  Proposition 3.1 (binomial and exponential estimates).
* `Papers.toc_v014a016.card_expVectorsLe`: exact stars-and-bars count `(|Z| + ℓ).choose |Z|`.
* `Papers.toc_v014a016.CertifiedFormula.isMultiRFormula` and
  `Papers.toc_v014a016.exists_certifiedFormula`: Proposition 3.4 (equivalence of multi-`r`-ic
  and certified multi-`r`-ic formulas).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Proposition 3.1: Numerical Estimates -/

/-- Lower binomial estimate `(n / k)^k ≤ choose n k` for `1 ≤ k ≤ n` (Proposition 3.1(1)). -/
theorem div_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (n.choose k : ℝ) := by
  have hnat : n ^ k ≤ n.choose k * k ^ k := by
    induction k generalizing n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have hk1 : 1 ≤ k + 1 := by omega
        have hkn' : k + 1 ≤ n - 1 := by omega
        have hn1 : 1 ≤ n := by omega
        have hstep := ih hk1 hkn'
        have hchoose : n * (n - 1).choose (k + 1) = (k + 2) * n.choose (k + 2) := by
          have := Nat.add_one_mul_choose_eq (n - 1) (k + 1)
          have hsub : n - 1 + 1 = n := by omega
          rw [hsub] at this
          linarith
        have hratio :
            n ^ (k + 1) * (k + 1) ^ (k + 1) ≤ (n - 1) ^ (k + 1) * (k + 2) ^ (k + 1) := by
          rw [← mul_pow, ← mul_pow]
          apply Nat.pow_le_pow_left
          zify [hn1]
          nlinarith
        have h1 : n ^ (k + 2) * (k + 1) ^ (k + 1) ≤
            n * ((n - 1).choose (k + 1) * (k + 1) ^ (k + 1)) * (k + 2) ^ (k + 1) := by
          calc
            n ^ (k + 2) * (k + 1) ^ (k + 1)
                = n * (n ^ (k + 1) * (k + 1) ^ (k + 1)) := by ring
            _ ≤ n * ((n - 1) ^ (k + 1) * (k + 2) ^ (k + 1)) := Nat.mul_le_mul_left n hratio
            _ ≤ n * ((n - 1).choose (k + 1) * (k + 1) ^ (k + 1) * (k + 2) ^ (k + 1)) :=
              Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hstep)
            _ = n * ((n - 1).choose (k + 1) * (k + 1) ^ (k + 1)) * (k + 2) ^ (k + 1) := by ring
        have h2 : n * ((n - 1).choose (k + 1) * (k + 1) ^ (k + 1)) * (k + 2) ^ (k + 1) =
            n.choose (k + 2) * (k + 2) ^ (k + 2) * (k + 1) ^ (k + 1) := by
          calc
            n * ((n - 1).choose (k + 1) * (k + 1) ^ (k + 1)) * (k + 2) ^ (k + 1)
                = (n * (n - 1).choose (k + 1)) * (k + 2) ^ (k + 1) * (k + 1) ^ (k + 1) := by ring
            _ = ((k + 2) * n.choose (k + 2)) * (k + 2) ^ (k + 1) * (k + 1) ^ (k + 1) := by
              rw [hchoose]
            _ = n.choose (k + 2) * (k + 2) ^ (k + 2) * (k + 1) ^ (k + 1) := by ring
        rw [h2] at h1
        exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  exact_mod_cast hnat

/-- Upper binomial estimate `choose n k ≤ (e * n / k)^k` for `k ≤ n` (Proposition 3.1(1)). -/
theorem choose_le_exp_mul_div_pow {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hsum := Real.sum_choose_le_exp_pow hkn
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hsingle : (n.choose k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ)) (fun i _ ↦ Nat.cast_nonneg _) hmem
  calc
    (n.choose k : ℝ) ≤ (Real.exp 1 / k * n) ^ k := hsingle.trans hsum
    _ = (Real.exp 1 * n / k) ^ k := by ring

/-- Recurrence `(m + 1) * choose (2 * m + 1) m = (2 * m + 1) * choose (2 * m) m`. -/
private theorem succ_mul_choose_two_mul_add_one (m : ℕ) :
    (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  have h1 := Nat.add_one_mul_choose_eq (2 * m) m
  rw [hsym] at h1
  linarith

/-- Recurrence `(m + 1) * choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * choose (2 * m) m`. -/
private theorem succ_mul_centralBinom (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  have h5 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.choose_succ_succ, hsym]; ring
  rw [h5]
  have h6 := succ_mul_choose_two_mul_add_one m
  linarith

/-- Integer lower bound `16^n ≤ 4 * n * (choose (2n) n)^2` for `1 ≤ n`. -/
private theorem sixteen_pow_le_four_mul_sq_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * ((2 * n).choose n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hrec := succ_mul_centralBinom m
    have hmul : 16 ^ (m + 1) * (m + 1) ≤
        4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) := by
      have hsq : ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrec
      have hkey : 16 * m * (m + 1) ≤ 4 * (2 * m + 1) ^ 2 := by nlinarith
      calc
        16 ^ (m + 1) * (m + 1) = 16 * 16 ^ m * (m + 1) := by ring
        _ ≤ 16 * (4 * m * ((2 * m).choose m) ^ 2) * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
        _ = 4 * (16 * m * (m + 1)) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 4 * (4 * (2 * m + 1) ^ 2) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hkey)
        _ = 4 * (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by ring
        _ = 4 * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [← hsq]
        _ = 4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)

/-- Integer upper bound `(3 * n + 1) * (choose (2n) n)^2 ≤ 16^n` for all `n`. -/
private theorem three_mul_add_one_mul_sq_centralBinom_le (n : ℕ) :
    (3 * n + 1) * ((2 * n).choose n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hrec := succ_mul_centralBinom m
    have hmul : (3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) ^ 2 ≤
        16 ^ (m + 1) * (m + 1) ^ 2 := by
      have hsq : ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrec
      have hpoly : (3 * m + 4) * (2 * m + 1) ^ 2 ≤ 4 * (3 * m + 1) * (m + 1) ^ 2 := by nlinarith
      calc
        (3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) ^ 2
            = (3 * m + 4) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
        _ = (3 * m + 4) * (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by rw [hsq]
        _ = 4 * ((3 * m + 4) * (2 * m + 1) ^ 2) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 4 * (4 * (3 * m + 1) * (m + 1) ^ 2) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
        _ = 16 * ((3 * m + 1) * ((2 * m).choose m) ^ 2) * (m + 1) ^ 2 := by ring
        _ ≤ 16 * 16 ^ m * (m + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
        _ = 16 ^ (m + 1) * (m + 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.succ_pos m))

/-- Central binomial lower bound `2^(2n) / (2 √n) ≤ choose (2n) n` for `1 ≤ n`
(Proposition 3.1(1)). -/
theorem centralBinom_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * n) / (2 * Real.sqrt n) ≤ ((2 * n).choose n : ℝ) := by
  have hpos : (0 : ℝ) < 2 * Real.sqrt n := by positivity
  rw [div_le_iff₀ hpos]
  have hsq : ((2 : ℝ) ^ (2 * n)) ^ 2 ≤ (((2 * n).choose n : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
    have hnat : (16 : ℝ) ^ n ≤ 4 * (n : ℝ) * ((2 * n).choose n : ℝ) ^ 2 := by
      exact_mod_cast sixteen_pow_le_four_mul_sq_centralBinom hn
    have hsqrt : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h16 : ((2 : ℝ) ^ (2 * n)) ^ 2 = (16 : ℝ) ^ n := by
      rw [← pow_mul, show 2 * n * 2 = 4 * n by ring, pow_mul]
      norm_num
    calc
      ((2 : ℝ) ^ (2 * n)) ^ 2 = (16 : ℝ) ^ n := h16
      _ ≤ 4 * (n : ℝ) * ((2 * n).choose n : ℝ) ^ 2 := hnat
      _ = (((2 * n).choose n : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt]; ring
  nlinarith [sq_nonneg ((2 : ℝ) ^ (2 * n) - ((2 * n).choose n : ℝ) * (2 * Real.sqrt n)),
    show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) by positivity,
    show (0 : ℝ) ≤ ((2 * n).choose n : ℝ) * (2 * Real.sqrt n) by positivity]

/-- Central binomial upper bound `choose (2n) n ≤ 2^(2n) / √(2n)` for `1 ≤ n`
(Proposition 3.1(1)). -/
theorem centralBinom_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (2 * n) / Real.sqrt (2 * n) := by
  have hpos : (0 : ℝ) < Real.sqrt (2 * n) := by positivity
  rw [le_div_iff₀ hpos]
  have hnat : (2 * n) * ((2 * n).choose n) ^ 2 ≤ 16 ^ n :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 * n ≤ 3 * n + 1))
      (three_mul_add_one_mul_sq_centralBinom_le n)
  have hreal : (2 * (n : ℝ)) * ((2 * n).choose n : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
    exact_mod_cast hnat
  have hsq : (((2 * n).choose n : ℝ) * Real.sqrt (2 * n)) ^ 2 ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)]
    have h16 : ((2 : ℝ) ^ (2 * n)) ^ 2 = (16 : ℝ) ^ n := by
      rw [← pow_mul, show 2 * n * 2 = 4 * n by ring, pow_mul]
      norm_num
    linarith
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) by positivity,
    show (0 : ℝ) ≤ ((2 * n).choose n : ℝ) * Real.sqrt (2 * n) by positivity]

/-- Middle binomial upper bound `choose n (n / 2) ≤ 2^n / √n` for all `1 ≤ n` (even and odd). -/
theorem choose_half_le_two_pow_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, show m + m = 2 * m by ring]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using centralBinom_upper_bound hm1
  · subst hm
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hpos : (0 : ℝ) < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    have hrel := succ_mul_choose_two_mul_add_one m
    have hnat : (2 * m + 1) * ((2 * m + 1).choose m) ^ 2 ≤ 4 ^ (2 * m + 1) := by
      have hmul : (2 * m + 1) * ((2 * m + 1).choose m) ^ 2 * (m + 1) ^ 2 ≤
          4 ^ (2 * m + 1) * (m + 1) ^ 2 := by
        have hsq : ((m + 1) * (2 * m + 1).choose m) ^ 2 =
            ((2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrel
        have hpoly : (2 * m + 1) ^ 3 ≤ 4 * (3 * m + 1) * (m + 1) ^ 2 := by nlinarith
        have hcb := three_mul_add_one_mul_sq_centralBinom_le m
        have h4 : 4 ^ (2 * m + 1) = 4 * 16 ^ m := by
          rw [pow_succ, pow_mul]; norm_num; ring
        calc
          (2 * m + 1) * ((2 * m + 1).choose m) ^ 2 * (m + 1) ^ 2
              = (2 * m + 1) * ((m + 1) * (2 * m + 1).choose m) ^ 2 := by ring
          _ = (2 * m + 1) ^ 3 * ((2 * m).choose m) ^ 2 := by rw [hsq]; ring
          _ ≤ 4 * (3 * m + 1) * (m + 1) ^ 2 * ((2 * m).choose m) ^ 2 :=
              Nat.mul_le_mul_right _ hpoly
          _ = 4 * ((3 * m + 1) * ((2 * m).choose m) ^ 2) * (m + 1) ^ 2 := by ring
          _ ≤ 4 * 16 ^ m * (m + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcb)
          _ = 4 ^ (2 * m + 1) * (m + 1) ^ 2 := by rw [h4]
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.succ_pos m))
    have hreal : ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1).choose m : ℝ) ^ 2 ≤
        (4 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hnat
    have hsq : (((2 * m + 1).choose m : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 2 ≤
        ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h4 : ((2 : ℝ) ^ (2 * m + 1)) ^ 2 = (4 : ℝ) ^ (2 * m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) by positivity,
      show (0 : ℝ) ≤ ((2 * m + 1).choose m : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) by positivity]

/-- Middle binomial lower bound `2^n / (2 √n) ≤ choose n (n / 2)` for all `1 ≤ n` (even and odd). -/
theorem choose_half_ge_two_pow_div_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (2 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, show m + m = 2 * m by ring]
    have h := centralBinom_lower_bound hm1
    have hle : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m)
    have hsqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_le_sqrt hle
    calc
      (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt ((2 * m : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (m : ℝ)) := by gcongr
      _ ≤ ((2 * m).choose m : ℝ) := h
  · subst hm
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    rcases m with _ | m
    · norm_num
    · have hpos : (0 : ℝ) < 2 * Real.sqrt ((2 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hrel := succ_mul_choose_two_mul_add_one (m + 1)
      have hnat : 4 ^ (2 * (m + 1) + 1) ≤
          4 * (2 * (m + 1) + 1) * ((2 * (m + 1) + 1).choose (m + 1)) ^ 2 := by
        have hcb := sixteen_pow_le_four_mul_sq_centralBinom (n := m + 1) (by omega)
        have hmul : 4 ^ (2 * (m + 1) + 1) * (m + 2) ^ 2 ≤
            4 * (2 * (m + 1) + 1) * ((2 * (m + 1) + 1).choose (m + 1)) ^ 2 * (m + 2) ^ 2 := by
          have hsq : ((m + 2) * (2 * (m + 1) + 1).choose (m + 1)) ^ 2 =
              ((2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := congrArg (· ^ 2) hrel
          have h4 : 4 ^ (2 * (m + 1) + 1) = 4 * 16 ^ (m + 1) := by
            rw [pow_succ, pow_mul]; norm_num; ring
          have hpoly : 4 * (m + 1) * (m + 2) ^ 2 ≤ (2 * (m + 1) + 1) ^ 3 := by nlinarith
          calc
            4 ^ (2 * (m + 1) + 1) * (m + 2) ^ 2
                = 4 * 16 ^ (m + 1) * (m + 2) ^ 2 := by rw [h4]
            _ ≤ 4 * (4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) * (m + 2) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcb)
            _ = 4 * (4 * (m + 1) * (m + 2) ^ 2) * ((2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
            _ ≤ 4 * (2 * (m + 1) + 1) ^ 3 * ((2 * (m + 1)).choose (m + 1)) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
            _ = 4 * (2 * (m + 1) + 1) *
                ((2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
            _ = 4 * (2 * (m + 1) + 1) *
                ((m + 2) * (2 * (m + 1) + 1).choose (m + 1)) ^ 2 := by rw [← hsq]
            _ = 4 * (2 * (m + 1) + 1) *
                ((2 * (m + 1) + 1).choose (m + 1)) ^ 2 * (m + 2) ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      have hreal : (4 : ℝ) ^ (2 * (m + 1) + 1) ≤
          4 * ((2 * (m + 1) + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1).choose (m + 1) : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have hsq : ((2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2 ≤
          (((2 * (m + 1) + 1).choose (m + 1) : ℝ) *
            (2 * Real.sqrt ((2 * (m + 1) + 1 : ℕ) : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have h4 : ((2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2 = (4 : ℝ) ^ (2 * (m + 1) + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1) + 1) by positivity,
        show (0 : ℝ) ≤ ((2 * (m + 1) + 1).choose (m + 1) : ℝ) *
          (2 * Real.sqrt ((2 * (m + 1) + 1 : ℕ) : ℝ)) by positivity]

/-- Exponential lower estimate `1 + x ≤ exp x` for all `x ∈ ℝ` (Proposition 3.1(2)). -/
theorem one_add_le_exp (x : ℝ) : 1 + x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- Exponential upper estimate `exp x ≤ 1 + 2 * x` for `x ∈ [0, 1]` (Proposition 3.1(2)). -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h1
  have h2 := (abs_le.mp h1).2
  have h3 : |x| ^ 2 = x ^ 2 := by rw [abs_of_nonneg hx0]
  rw [h3] at h2
  nlinarith

/-! ### Polynomial Support, z-Degree, Isomorphism, and Zero-Out Homomorphism (Section 3.1) -/

section PolyNotation

variable {K : Type*} {σ : Type*}

/-- Exponent vectors supported in a finite variable subset `Z` with total degree at most `ℓ`. -/
noncomputable def expVectorsLe [DecidableEq σ] (Z : Finset σ) (ℓ : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Z ↦ Finset.range (ℓ + 1)).image
    (fun f ↦ ∑ i : Z, Finsupp.single i.1 (f i)) |>.filter
    (fun e ↦ e.sum (fun _ v ↦ v) ≤ ℓ)

/-- Membership characterization for `expVectorsLe`. -/
theorem mem_expVectorsLe_iff [DecidableEq σ] {Z : Finset σ} {ℓ : ℕ} {e : σ →₀ ℕ} :
    e ∈ expVectorsLe Z ℓ ↔ (∀ i, e i ≠ 0 → i ∈ Z) ∧ e.sum (fun _ v ↦ v) ≤ ℓ := by
  simp only [expVectorsLe, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hdeg⟩
    refine ⟨fun i hi ↦ ?_, hdeg⟩
    by_contra hiZ
    apply hi
    change Finsupp.applyAddHom i (∑ j : Z, Finsupp.single j.1 (f j)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [Finsupp.applyAddHom_apply]
      exact Finsupp.single_eq_of_ne (fun h ↦ hiZ (h ▸ j.2))
  · rintro ⟨hsupp, hdeg⟩
    refine ⟨⟨fun i ↦ e i.1, fun i ↦ ?_, ?_⟩, hdeg⟩
    · have hle : e i.1 ≤ e.sum (fun _ v ↦ v) := by
        by_cases h0 : e i.1 = 0
        · omega
        · exact Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
      dsimp only
      omega
    · ext x
      change Finsupp.applyAddHom x (∑ j : Z, Finsupp.single j.1 (e j.1)) = e x
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply]
      by_cases hx : x ∈ Z
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro b _ hb
          exact Finsupp.single_eq_of_ne (fun h ↦ hb (Subtype.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero (fun j _ ↦ Finsupp.single_eq_of_ne (fun h : x = j.1 ↦ hx (h ▸ j.2)))]
        by_contra hne
        exact hx (hsupp x (Ne.symm hne))

/-- Hockey-stick binomial identity
`∑ j ∈ range (ℓ + 1), (m + j).choose m = (m + 1 + ℓ).choose (m + 1)`. -/
private theorem sum_choose_add_eq (m ℓ : ℕ) :
    ∑ j ∈ Finset.range (ℓ + 1), (m + j).choose m = (m + 1 + ℓ).choose (m + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + (ℓ + 1) = (m + 1 + ℓ) + 1 by ring,
      Nat.choose_succ_succ, show m + (ℓ + 1) = m + 1 + ℓ by ring]
    ring

/-- Stars-and-bars cardinality of `expVectorsLe Z ℓ`: `(|Z| + ℓ).choose |Z|`. -/
theorem card_expVectorsLe [DecidableEq σ] (Z : Finset σ) (ℓ : ℕ) :
    (expVectorsLe Z ℓ).card = (Z.card + ℓ).choose Z.card := by
  induction Z using Finset.induction_on generalizing ℓ with
  | empty =>
    have heq : expVectorsLe (∅ : Finset σ) ℓ = {0} := by
      ext e
      simp only [mem_expVectorsLe_iff, Finset.notMem_empty, imp_false, not_not,
        Finset.mem_singleton]
      constructor
      · intro ⟨h0, _⟩; ext i; exact h0 i
      · rintro rfl; simp
    rw [heq]; simp
  | insert a Z ha ih =>
    have hbiUnion : expVectorsLe (insert a Z) ℓ =
        (Finset.range (ℓ + 1)).biUnion fun j ↦
          (expVectorsLe Z (ℓ - j)).image (fun e ↦ e + Finsupp.single a j) := by
      ext e
      simp only [mem_expVectorsLe_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hsupp, hdeg⟩
        have hea : e a ≤ ℓ := by
          by_cases h0 : e a = 0
          · omega
          · exact (Finset.single_le_sum (f := fun i ↦ e i) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr h0)).trans hdeg
        refine ⟨e a, by omega, e.erase a, ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
        · by_cases hia : i = a
          · subst hia; simp at hi
          · rw [Finsupp.erase_ne hia] at hi
            exact (Finset.mem_insert.mp (hsupp i hi)).resolve_left hia
        · have hsplit : e.sum (fun _ v ↦ v) = e a + (e.erase a).sum (fun _ v ↦ v) := by
            have heq : e.erase a + Finsupp.single a (e a) = e := Finsupp.erase_add_single a e
            calc
              e.sum (fun _ v ↦ v)
                  = (e.erase a + Finsupp.single a (e a)).sum (fun _ v ↦ v) := by rw [heq]
              _ = (e.erase a).sum (fun _ v ↦ v) + (Finsupp.single a (e a)).sum (fun _ v ↦ v) :=
                  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
              _ = e a + (e.erase a).sum (fun _ v ↦ v) := by
                  rw [Finsupp.sum_single_index rfl, add_comm]
          omega
        · exact Finsupp.erase_add_single a e
      · rintro ⟨j, hj, e', ⟨hsupp', hdeg'⟩, rfl⟩
        have he'a : e' a = 0 := by
          by_contra hne; exact ha (hsupp' a hne)
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [Finsupp.add_apply] at hi
          by_cases hia : i = a
          · exact hia ▸ Finset.mem_insert_self a Z
          · have hsing : (Finsupp.single a j) i = 0 :=
              Finsupp.single_eq_of_ne hia
            rw [hsing, add_zero] at hi
            exact Finset.mem_insert_of_mem (hsupp' i hi)
        · have hsum : (e' + Finsupp.single a j).sum (fun _ v ↦ v) =
              e'.sum (fun _ v ↦ v) + j := by
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl]
          omega
    rw [hbiUnion, Finset.card_biUnion]
    · rw [Finset.card_insert_of_notMem ha]
      have hcard : ∀ j ∈ Finset.range (ℓ + 1),
          ((expVectorsLe Z (ℓ - j)).image (fun e ↦ e + Finsupp.single a j)).card =
            (Z.card + (ℓ - j)).choose Z.card := fun j _ ↦ by
        rw [Finset.card_image_of_injective _ (fun e₁ e₂ h ↦ add_right_cancel h), ih]
      rw [Finset.sum_congr rfl hcard]
      have hrev : ∑ j ∈ Finset.range (ℓ + 1), (Z.card + (ℓ - j)).choose Z.card =
          ∑ j ∈ Finset.range (ℓ + 1), (Z.card + j).choose Z.card := by
        rw [← Finset.sum_range_reflect (fun j ↦ (Z.card + j).choose Z.card) (ℓ + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ by rfl
      rw [hrev, sum_choose_add_eq]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨e₁, he₁', rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨e₂, he₂', heq⟩ := Finset.mem_image.mp he₂
      have ha1 : e₁ a = 0 := by
        by_contra h; exact ha ((mem_expVectorsLe_iff.mp he₁').1 a h)
      have ha2 : e₂ a = 0 := by
        by_contra h; exact ha ((mem_expVectorsLe_iff.mp he₂').1 a h)
      have hval := congrArg (fun f : σ →₀ ℕ ↦ f a) heq
      simp [ha1, ha2] at hval
      exact hne hval.symm

/-- The set `z^{=ℓ}` of monomials in the `Z`-variables of degree exactly `ℓ` (Eq. (3.1)). -/
def monomialsOfDegEq (K : Type*) [CommSemiring K] (Z : Set σ) (ℓ : ℕ) : Set (MvPolynomial σ K) :=
  {p | ∃ e : σ →₀ ℕ, (∀ i, e i ≠ 0 → i ∈ Z) ∧ e.sum (fun _ v ↦ v) = ℓ ∧
    p = MvPolynomial.monomial e 1}

/-- The set `z^{≤ℓ}` of monomials in the `Z`-variables of degree at most `ℓ` (Section 3.1). -/
def monomialsOfDegLe (K : Type*) [CommSemiring K] (Z : Set σ) (ℓ : ℕ) : Set (MvPolynomial σ K) :=
  {p | ∃ e : σ →₀ ℕ, (∀ i, e i ≠ 0 → i ∈ Z) ∧ e.sum (fun _ v ↦ v) ≤ ℓ ∧
    p = MvPolynomial.monomial e 1}

/-- Every exponent `e i` in the support of `f` is at most `f.degreeOf i`. -/
theorem coeff_exp_le_degreeOf [CommSemiring K] {f : MvPolynomial σ K} {e : σ →₀ ℕ}
    (he : e ∈ f.support) (i : σ) : e i ≤ f.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d i) he

/-- The `Z`-degree `deg_Z(f)` of a polynomial `f` (Section 3.1). -/
noncomputable def zDegree [CommSemiring K] (Z : Set σ) (f : MvPolynomial σ K) : ℕ := by
  classical
  exact f.support.sup fun e ↦ e.sum fun i v ↦ if i ∈ Z then v else 0

/-- Every monomial in `f.support` has `Z`-degree at most `zDegree (Z : Set σ) f`. -/
theorem sum_filter_le_zDegree [CommSemiring K] [DecidableEq σ] {Z : Finset σ}
    {f : MvPolynomial σ K} {e : σ →₀ ℕ} (he : e ∈ f.support) :
    (e.sum fun i k ↦ if i ∈ Z then k else 0) ≤ zDegree (Z : Set σ) f := by
  rw [zDegree]
  have hle := Finset.le_sup
    (f := fun e : σ →₀ ℕ ↦ e.sum fun i v ↦ @ite ℕ (i ∈ (Z : Set σ)) (Classical.propDecidable _) v 0)
    he
  refine (le_of_eq ?_).trans hle
  rw [Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Z
  · have hi' : i ∈ (Z : Set σ) := hi
    simp only [hi, hi', ↓reduceIte]
  · have hi' : i ∉ (Z : Set σ) := hi
    simp only [hi, hi', ↓reduceIte]

/-- The `Z`-degree of zero is zero. -/
@[simp] theorem zDegree_zero [CommSemiring K] (Z : Set σ) :
    zDegree Z (0 : MvPolynomial σ K) = 0 := by
  classical simp [zDegree]

/-- The `Z`-degree of a constant polynomial is zero. -/
@[simp] theorem zDegree_C [CommSemiring K] (Z : Set σ) (a : K) :
    zDegree Z (C a : MvPolynomial σ K) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  rw [MvPolynomial.C_apply] at he
  have he0 : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  subst he0
  simp

/-- The `Z`-degree of `1` is zero. -/
@[simp] theorem zDegree_one [CommSemiring K] (Z : Set σ) :
    zDegree Z (1 : MvPolynomial σ K) = 0 := by
  simpa using zDegree_C Z (1 : K)

/-- The `Z`-degree is bounded by the sum of individual degrees over `Z`. -/
theorem zDegree_le_sum_degreeOf [CommSemiring K] (Z : Finset σ) (f : MvPolynomial σ K) :
    zDegree (Z : Set σ) f ≤ ∑ i ∈ Z, f.degreeOf i := by
  classical
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  rw [Finsupp.sum]
  refine (Finset.sum_le_sum (g := fun a ↦ if a ∈ Z then f.degreeOf a else 0) fun a _ ↦ ?_).trans ?_
  · by_cases ha : a ∈ Z
    · simp [ha, coeff_exp_le_degreeOf he a]
    · simp [ha]
  · rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- The `Z`-degree of a sum is at most the maximum of the `Z`-degrees. -/
theorem zDegree_add_le [CommSemiring K] (Z : Set σ) (f g : MvPolynomial σ K) :
    zDegree Z (f + g) ≤ max (zDegree Z f) (zDegree Z g) := by
  classical
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hf | hg
  · exact le_max_of_le_left (Finset.le_sup (f := fun e : σ →₀ ℕ ↦
      e.sum fun i v ↦ if i ∈ Z then v else 0) hf)
  · exact le_max_of_le_right (Finset.le_sup (f := fun e : σ →₀ ℕ ↦
      e.sum fun i v ↦ if i ∈ Z then v else 0) hg)

/-- The `Z`-degree of a product is at most the sum of the `Z`-degrees. -/
theorem zDegree_mul_le [CommSemiring K] (Z : Set σ) (f g : MvPolynomial σ K) :
    zDegree Z (f * g) ≤ zDegree Z f + zDegree Z g := by
  classical
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g he)
  have hadd : (e₁ + e₂).sum (fun i v ↦ if i ∈ Z then v else 0) =
      e₁.sum (fun i v ↦ if i ∈ Z then v else 0) + e₂.sum (fun i v ↦ if i ∈ Z then v else 0) :=
    Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> rfl)
  rw [hadd]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun i v ↦ if i ∈ Z then v else 0) he₁)
    (Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun i v ↦ if i ∈ Z then v else 0) he₂)

/-- The `Z`-degree of a finite product is at most the sum of the `Z`-degrees. -/
theorem zDegree_prod_le [CommSemiring K] {ι : Type*} (Z : Set σ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    zDegree Z (∏ i ∈ s, f i) ≤ ∑ i ∈ s, zDegree Z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (zDegree_mul_le Z (f a) _).trans (Nat.add_le_add_left ih _)

/-- Partial differentiation with respect to a variable outside `Z` does not increase `Z`-degree. -/
theorem zDegree_pderiv_le_of_notMem [CommSemiring K] {Z : Set σ} {y : σ} (hy : y ∉ Z)
    (f : MvPolynomial σ K) :
    zDegree Z (pderiv y f) ≤ zDegree Z f := by
  classical
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
  have hne : f.coeff (e + Finsupp.single y 1) ≠ 0 := by
    intro h0; simp [h0] at he
  have hmem : e + Finsupp.single y 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hsum : (e + Finsupp.single y 1).sum (fun i v ↦ if i ∈ Z then v else 0) =
      e.sum (fun i v ↦ if i ∈ Z then v else 0) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> rfl),
      Finsupp.sum_single_index (by simp)]
    simp [hy]
  rw [← hsum]
  exact Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun i v ↦ if i ∈ Z then v else 0) hmem

/-- The `Z`-support of a monomial exponent vector `e` (Eq. (3.4)). -/
noncomputable def monomialZSupp (Z : Set σ) (e : σ →₀ ℕ) : Finset σ := by
  classical
  exact e.support.filter fun i ↦ i ∈ Z

/-- Membership in `monomialZSupp`. -/
theorem mem_monomialZSupp {Z : Set σ} {e : σ →₀ ℕ} {i : σ} :
    i ∈ monomialZSupp Z e ↔ i ∈ e.support ∧ i ∈ Z := by
  classical simp [monomialZSupp]

/-- The `Z`-support of the zero exponent vector is empty. -/
@[simp] theorem monomialZSupp_zero (Z : Set σ) : monomialZSupp Z (0 : σ →₀ ℕ) = ∅ := by
  classical simp [monomialZSupp]

/-- A single-variable exponent vector has `Z`-support cardinality at most `1`. -/
theorem card_monomialZSupp_single_le (Z : Set σ) (v : σ) (k : ℕ) :
    (monomialZSupp Z (Finsupp.single v k)).card ≤ 1 := by
  classical
  rw [monomialZSupp]
  exact (Finset.card_filter_le _ _).trans
    ((Finset.card_le_card Finsupp.support_single_subset).trans (by simp))

/-- The `Z`-support size of a polynomial `f` (Definition 7.1). -/
noncomputable def polyZSuppSize [CommSemiring K] (Z : Set σ) (f : MvPolynomial σ K) : ℕ := by
  classical
  exact f.support.sup fun e ↦ (monomialZSupp Z e).card

/-- Characterization of `polyZSuppSize Z f ≤ τ`. -/
theorem polyZSuppSize_le_iff [CommSemiring K] {Z : Set σ} {f : MvPolynomial σ K} {τ : ℕ} :
    polyZSuppSize Z f ≤ τ ↔ ∀ e ∈ f.support, (monomialZSupp Z e).card ≤ τ := by
  classical simp [polyZSuppSize]

/-- If every variable in `Z` has degree at most `r` in `f`, then
`zDegree Z f ≤ r * polyZSuppSize Z f`. -/
theorem zDegree_le_mul_polyZSuppSize [CommSemiring K] {Z : Set σ} {r : ℕ}
    {f : MvPolynomial σ K} (hr : ∀ i ∈ Z, f.degreeOf i ≤ r) :
    zDegree Z f ≤ r * polyZSuppSize Z f := by
  classical
  rw [zDegree, Finset.sup_le_iff]
  intro e he
  have hsum : e.sum (fun i v ↦ if i ∈ Z then v else 0) = ∑ i ∈ monomialZSupp Z e, e i := by
    simp only [Finsupp.sum, monomialZSupp, Finset.sum_filter]
  rw [hsum]
  calc
    ∑ i ∈ monomialZSupp Z e, e i
        ≤ ∑ _i ∈ monomialZSupp Z e, r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiZ : i ∈ Z := (Finset.mem_filter.mp hi).2
          exact (coeff_exp_le_degreeOf he i).trans (hr i hiZ)
    _ = (monomialZSupp Z e).card * r := by simp
    _ = r * (monomialZSupp Z e).card := mul_comm _ _
    _ ≤ r * polyZSuppSize Z f :=
        Nat.mul_le_mul_left r (Finset.le_sup (f := fun e ↦ (monomialZSupp Z e).card) he)

/-- Two polynomials are isomorphic if one is obtained from the other by a variable permutation
(Eq. (3.5)). -/
def IsIsomorphicPoly [CommSemiring K] (f g : MvPolynomial σ K) : Prop :=
  ∃ π : Equiv.Perm σ, MvPolynomial.rename π f = g

/-- The `K`-algebra homomorphism `σ_Y : K[x] → K[x]` setting all variables in `Y` to `0` and
fixing all other variables (Eq. (3.6)). -/
noncomputable def zeroOut (K : Type*) [CommSemiring K] (Y : Set σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := by
  classical
  exact MvPolynomial.aeval fun i ↦ if i ∈ Y then 0 else MvPolynomial.X i

/-- `zeroOut` sends variables in `Y` to `0`. -/
@[simp] theorem zeroOut_X_of_mem [CommSemiring K] {Y : Set σ} {i : σ} (hi : i ∈ Y) :
    zeroOut K Y (X i) = 0 := by
  classical simp [zeroOut, hi]

/-- `zeroOut` fixes variables outside `Y`. -/
@[simp] theorem zeroOut_X_of_notMem [CommSemiring K] {Y : Set σ} {i : σ} (hi : i ∉ Y) :
    zeroOut K Y (X i) = X i := by
  classical simp [zeroOut, hi]

/-- `zeroOut` fixes monomials whose support is disjoint from `Y`. -/
theorem zeroOut_monomial_of_disjoint [CommSemiring K] {Y : Set σ} {e : σ →₀ ℕ} (a : K)
    (h : ∀ i ∈ e.support, i ∉ Y) :
    zeroOut K Y (monomial e a) = monomial e a := by
  classical
  rw [zeroOut, aeval_monomial]
  have hprod : e.prod (fun i k ↦ (if i ∈ Y then (0 : MvPolynomial σ K) else X i) ^ k) =
      e.prod (fun i k ↦ (X i : MvPolynomial σ K) ^ k) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [h i hi]
  rw [hprod, algebraMap_eq, ← MvPolynomial.monomial_eq]

/-- `zeroOut` annihilates monomials whose support intersects `Y`. -/
theorem zeroOut_monomial_of_mem [CommSemiring K] {Y : Set σ} {e : σ →₀ ℕ} (a : K)
    {i : σ} (hi : i ∈ e.support) (hiY : i ∈ Y) :
    zeroOut K Y (monomial e a) = 0 := by
  classical
  rw [zeroOut, aeval_monomial]
  have hzero : e.prod (fun j k ↦ (if j ∈ Y then (0 : MvPolynomial σ K) else X j) ^ k) = 0 := by
    refine Finset.prod_eq_zero hi ?_
    simp [hiY, Finsupp.mem_support_iff.mp hi]
  rw [hzero, mul_zero]

/-- If `f` is supported entirely on `Y`, then `zeroOut K Y f` is a constant polynomial. -/
theorem exists_C_zeroOut_of_supported [CommSemiring K] {Y : Set σ} {f : MvPolynomial σ K}
    (hf : f ∈ MvPolynomial.supported K Y) :
    ∃ c : K, zeroOut K Y f = C c := by
  classical
  refine ⟨f.coeff 0, ?_⟩
  rw [MvPolynomial.as_sum f, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [zeroOut_monomial_of_disjoint _ (by simp)]
    simp [MvPolynomial.monomial_zero']
  · intro e he hne
    obtain ⟨i, hi⟩ : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    have hiY : i ∈ Y := MvPolynomial.mem_supported.mp hf
      (Finset.mem_coe.mpr ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨e, he, hi⟩))
    exact zeroOut_monomial_of_mem _ hi hiY
  · intro h0
    rw [MvPolynomial.notMem_support_iff.mp h0, map_zero, map_zero]

end PolyNotation

/-! ### Multi-r-ic Formulas and Certified Multi-r-ic Formulas (Defs 1.1, 3.2, 3.3, Prop 3.4) -/

section Formulas

variable {K : Type*} {N : ℕ}

/-- The formal degree of an unbounded fan-in arithmetic formula `Φ` with respect to variable `x_i`
(Definition 1.1). -/
def formalDeg : SPFormula K N → Fin N → ℕ
  | .input j, i => if j = i then 1 else 0
  | .gate (.const _) _, _ => 0
  | .gate (.add _ _) args, i => Finset.univ.sup fun j ↦ formalDeg (args j) i
  | .gate (.mul _) args, i => ∑ j, formalDeg (args j) i

/-- Formal degree of an input leaf. -/
@[simp] theorem formalDeg_input (j i : Fin N) :
    formalDeg (.input j : SPFormula K N) i = if j = i then 1 else 0 := by
  rw [formalDeg]

/-- Formal degree of a constant leaf. -/
@[simp] theorem formalDeg_const (a : K) (i : Fin N) :
    formalDeg (SPFormula.const a : SPFormula K N) i = 0 := by
  rw [formalDeg]

/-- Formal degree of a sum gate. -/
@[simp] theorem formalDeg_add {m : ℕ} (c : Fin m → K) (args : Fin m → SPFormula K N) (i : Fin N) :
    formalDeg (SPFormula.add c args) i = Finset.univ.sup fun j ↦ formalDeg (args j) i := by
  rw [formalDeg]

/-- Formal degree of a product gate. -/
@[simp] theorem formalDeg_mul {m : ℕ} (args : Fin m → SPFormula K N) (i : Fin N) :
    formalDeg (SPFormula.mul args) i = ∑ j, formalDeg (args j) i := by
  rw [formalDeg]

/-- The number of leaves of an arithmetic formula tree (counting inputs, constants, and nullary
gates as one leaf each; Definition 1.1 / Section 3.2). -/
def treeLeaves : SPFormula K N → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 1
  | .gate (.add 0 _) _ => 1
  | .gate (.add (_ + 1) _) args => ∑ j, treeLeaves (args j)
  | .gate (.mul 0) _ => 1
  | .gate (.mul (_ + 1)) args => ∑ j, treeLeaves (args j)

/-- Leaf count of an input leaf. -/
@[simp] theorem treeLeaves_input (i : Fin N) : treeLeaves (.input i : SPFormula K N) = 1 := by
  rw [treeLeaves]

/-- Leaf count of a constant leaf. -/
@[simp] theorem treeLeaves_const (a : K) : treeLeaves (SPFormula.const a : SPFormula K N) = 1 := by
  rw [treeLeaves]

/-- Leaf count of an empty addition gate. -/
@[simp] theorem treeLeaves_add_zero (c : Fin 0 → K) (args : Fin 0 → SPFormula K N) :
    treeLeaves (SPFormula.add c args) = 1 := by
  rw [treeLeaves]

/-- Leaf count of a non-empty addition gate. -/
@[simp] theorem treeLeaves_add_succ {m : ℕ} (c : Fin (m + 1) → K)
    (args : Fin (m + 1) → SPFormula K N) :
    treeLeaves (SPFormula.add c args) = ∑ j, treeLeaves (args j) := by
  rw [treeLeaves]

/-- Leaf count of an empty multiplication gate. -/
@[simp] theorem treeLeaves_mul_zero (args : Fin 0 → SPFormula K N) :
    treeLeaves (SPFormula.mul args) = 1 := by
  rw [treeLeaves]

/-- Leaf count of a non-empty multiplication gate. -/
@[simp] theorem treeLeaves_mul_succ {m : ℕ} (args : Fin (m + 1) → SPFormula K N) :
    treeLeaves (SPFormula.mul args) = ∑ j, treeLeaves (args j) := by
  rw [treeLeaves]

/-- Every formula tree has at least one leaf. -/
theorem one_le_treeLeaves (F : SPFormula K N) : 1 ≤ treeLeaves F := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => rw [treeLeaves]
    | add m c =>
      cases m with
      | zero => rw [treeLeaves]
      | succ m =>
        rw [treeLeaves]
        calc
          1 ≤ treeLeaves (args 0) := ih 0
          _ ≤ ∑ j : Fin (m + 1), treeLeaves (args j) :=
            Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ treeLeaves (args j))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
    | mul m =>
      cases m with
      | zero => rw [treeLeaves]
      | succ m =>
        rw [treeLeaves]
        calc
          1 ≤ treeLeaves (args 0) := ih 0
          _ ≤ ∑ j : Fin (m + 1), treeLeaves (args j) :=
            Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ treeLeaves (args j))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))

/-- The input-leaf size `Formula.leafSize` is at most `treeLeaves`. -/
theorem leafSize_le_treeLeaves (F : SPFormula K N) : F.leafSize ≤ treeLeaves F := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [treeLeaves]
    | add m c =>
      cases m with
      | zero => simp [treeLeaves]
      | succ m => exact Finset.sum_le_sum fun j _ ↦ ih j
    | mul m =>
      cases m with
      | zero => simp [treeLeaves]
      | succ m => exact Finset.sum_le_sum fun j _ ↦ ih j

/-- The leaf count `treeLeaves` is at most the total node count `Formula.nodeCount`. -/
theorem treeLeaves_le_nodeCount (F : SPFormula K N) : treeLeaves F ≤ F.nodeCount := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [treeLeaves, Formula.nodeCount]
    | add m c =>
      cases m with
      | zero => simp [treeLeaves, Formula.nodeCount]
      | succ m =>
        simp only [treeLeaves, Formula.nodeCount_gate]
        exact (Finset.sum_le_sum fun j _ ↦ ih j).trans (Nat.le_succ _)
    | mul m =>
      cases m with
      | zero => simp [treeLeaves, Formula.nodeCount]
      | succ m =>
        simp only [treeLeaves, Formula.nodeCount_gate]
        exact (Finset.sum_le_sum fun j _ ↦ ih j).trans (Nat.le_succ _)

/-- A formula is homogeneous if every node (sub-formula) computes a homogeneous polynomial
(Section 1). -/
def IsHomogeneousFormula [CommSemiring K] : SPFormula K N → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ c) args =>
      (∃ d, (SPFormula.add c args).polynomial.IsHomogeneous d) ∧
        ∀ j, IsHomogeneousFormula (args j)
  | .gate (.mul _) args =>
      (∃ d, (SPFormula.mul args).polynomial.IsHomogeneous d) ∧
        ∀ j, IsHomogeneousFormula (args j)

/-- An input leaf is a homogeneous formula. -/
theorem isHomogeneousFormula_input [CommSemiring K] (i : Fin N) :
    IsHomogeneousFormula (Formula.input i : SPFormula K N) := trivial

/-- A constant leaf is a homogeneous formula. -/
theorem isHomogeneousFormula_const [CommSemiring K] (a : K) :
    IsHomogeneousFormula (SPFormula.const a : SPFormula K N) := trivial

/-- A sum gate is homogeneous iff it computes a homogeneous polynomial and all children are
homogeneous. -/
theorem isHomogeneousFormula_add [CommSemiring K] {m : ℕ} (c : Fin m → K)
    (args : Fin m → SPFormula K N)
    (hdeg : ∃ d, (SPFormula.add c args).polynomial.IsHomogeneous d)
    (hargs : ∀ j, IsHomogeneousFormula (args j)) :
    IsHomogeneousFormula (SPFormula.add c args) :=
  ⟨hdeg, hargs⟩

/-- A product gate is homogeneous iff it computes a homogeneous polynomial and all children are
homogeneous. -/
theorem isHomogeneousFormula_mul [CommSemiring K] {m : ℕ}
    (args : Fin m → SPFormula K N)
    (hdeg : ∃ d, (SPFormula.mul args).polynomial.IsHomogeneous d)
    (hargs : ∀ j, IsHomogeneousFormula (args j)) :
    IsHomogeneousFormula (SPFormula.mul args) :=
  ⟨hdeg, hargs⟩

/-- Every homogeneous formula computes a homogeneous polynomial. -/
theorem IsHomogeneousFormula.isHomogeneous [CommSemiring K] {F : SPFormula K N}
    (hF : IsHomogeneousFormula F) : ∃ d, F.polynomial.IsHomogeneous d := by
  cases F with
  | input i => exact ⟨1, by simpa using MvPolynomial.isHomogeneous_X K i⟩
  | gate op args =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := Subsingleton.elim _ _
      subst hargs
      exact ⟨0, by simpa using MvPolynomial.isHomogeneous_C (Fin N) a⟩
    | add m c => exact hF.1
    | mul m => exact hF.1

/-- The formal degree upper bounds the actual polynomial degree in every variable. -/
theorem degreeOf_polynomial_le_formalDeg [CommSemiring K] (F : SPFormula K N) (i : Fin N) :
    F.polynomial.degreeOf i ≤ formalDeg F i := by
  induction F with
  | input j =>
    rw [SPFormula.polynomial_input, formalDeg_input, MvPolynomial.degreeOf_eq_sup]
    rw [Finset.sup_le_iff]
    intro e he
    rw [MvPolynomial.X] at he
    have heq : e = Finsupp.single j 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst heq
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := Subsingleton.elim _ _
      subst hargs
      rw [SPFormula.polynomial_const, formalDeg_const, MvPolynomial.degreeOf_C]
    | add m c =>
      rw [SPFormula.polynomial_add, formalDeg_add]
      refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro j _
      have hmul : (C (c j) * SPFormula.polynomial (args j)).degreeOf i ≤
          (SPFormula.polynomial (args j)).degreeOf i := by
        calc
          (C (c j) * SPFormula.polynomial (args j)).degreeOf i
              ≤ (C (c j)).degreeOf i + (SPFormula.polynomial (args j)).degreeOf i :=
                MvPolynomial.degreeOf_mul_le i _ _
          _ = (SPFormula.polynomial (args j)).degreeOf i := by simp
      exact (hmul.trans (ih j)).trans
        (Finset.le_sup (f := fun j ↦ formalDeg (args j) i) (Finset.mem_univ j))
    | mul m =>
      rw [SPFormula.polynomial_mul, formalDeg_mul]
      exact (MvPolynomial.degreeOf_prod_le i _ _).trans (Finset.sum_le_sum fun j _ ↦ ih j)

/-- The support `Supp(r) = {i ∈ Fin N | r i ≠ 0}` of a degree tuple `r` (Definition 3.2(1)). -/
def degSupp (r : Fin N → ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ r i ≠ 0

/-- Membership in `degSupp`. -/
@[simp] theorem mem_degSupp {r : Fin N → ℕ} {i : Fin N} : i ∈ degSupp r ↔ r i ≠ 0 := by
  simp [degSupp]

/-- A polynomial is multi-`r`-ic if `deg_{x_i}(f) ≤ r i` for all `i` (Definition 3.2(2)). -/
def IsMultiRPoly [CommSemiring K] (r : Fin N → ℕ) (f : MvPolynomial (Fin N) K) : Prop :=
  ∀ i, f.degreeOf i ≤ r i

/-- Characterization of `IsMultiRPoly`. -/
theorem isMultiRPoly_iff [CommSemiring K] {r : Fin N → ℕ} {f : MvPolynomial (Fin N) K} :
    IsMultiRPoly r f ↔ ∀ i, f.degreeOf i ≤ r i := Iff.rfl

/-- The zero polynomial is multi-`r`-ic for every `r`. -/
@[simp] theorem isMultiRPoly_zero [CommSemiring K] (r : Fin N → ℕ) :
    IsMultiRPoly r (0 : MvPolynomial (Fin N) K) := fun i ↦ by simp

/-- The constant polynomial `1` is multi-`r`-ic for every `r`. -/
@[simp] theorem isMultiRPoly_one [CommSemiring K] (r : Fin N → ℕ) :
    IsMultiRPoly r (1 : MvPolynomial (Fin N) K) := fun i ↦ by simp

/-- A polynomial is multi-`r`-ic (scalar `r`) if `deg_{x_i}(f) ≤ r` for all `i`. -/
def IsMultiScalarPoly [CommSemiring K] (r : ℕ) (f : MvPolynomial (Fin N) K) : Prop :=
  IsMultiRPoly (fun _ ↦ r) f

/-- Characterization of `IsMultiScalarPoly`. -/
theorem isMultiScalarPoly_iff [CommSemiring K] {r : ℕ} {f : MvPolynomial (Fin N) K} :
    IsMultiScalarPoly r f ↔ ∀ i, f.degreeOf i ≤ r := Iff.rfl

/-- A formula is multi-`r`-ic if its formal degree in `x_i` is at most `r i` for all `i`
(Definition 3.2(3)). -/
def IsMultiRFormula (r : Fin N → ℕ) (F : SPFormula K N) : Prop :=
  ∀ i, formalDeg F i ≤ r i

/-- Characterization of `IsMultiRFormula`. -/
theorem isMultiRFormula_iff {r : Fin N → ℕ} {F : SPFormula K N} :
    IsMultiRFormula r F ↔ ∀ i, formalDeg F i ≤ r i := Iff.rfl

/-- A formula is multi-`r`-ic (scalar `r`) if its formal degree in every variable is at most `r`. -/
def IsMultiScalarFormula (r : ℕ) (F : SPFormula K N) : Prop :=
  IsMultiRFormula (fun _ ↦ r) F

/-- Characterization of `IsMultiScalarFormula`. -/
theorem isMultiScalarFormula_iff {r : ℕ} {F : SPFormula K N} :
    IsMultiScalarFormula r F ↔ ∀ i, formalDeg F i ≤ r := Iff.rfl

/-- A multi-`r`-ic formula computes a multi-`r`-ic polynomial. -/
theorem IsMultiRFormula.isMultiRPoly [CommSemiring K] {r : Fin N → ℕ} {F : SPFormula K N}
    (hF : IsMultiRFormula r F) : IsMultiRPoly r F.polynomial := fun i ↦
  (degreeOf_polynomial_le_formalDeg F i).trans (hF i)

/-- A certified multi-`d`-ic arithmetic formula: every node carries an `N`-tuple label indexed in
its type, satisfying all four certification conditions of Definition 3.3. -/
inductive CertifiedFormula (K : Type*) (N : ℕ) : (Fin N → ℕ) → Type _ where
  /-- An input leaf `x_i` with label `d` satisfying `1 ≤ d i`. -/
  | input (i : Fin N) (d : Fin N → ℕ) (hi : 1 ≤ d i) : CertifiedFormula K N d
  /-- A constant leaf `a` with arbitrary label `d`. -/
  | const (a : K) (d : Fin N → ℕ) : CertifiedFormula K N d
  /-- An addition gate with edge weights `c`, label `d`, and children all labelled `d`. -/
  | add {m : ℕ} (c : Fin m → K) (d : Fin N → ℕ) (args : Fin m → CertifiedFormula K N d) :
      CertifiedFormula K N d
  /-- A multiplication gate with label `d` equal to the componentwise sum of children's labels. -/
  | mul {m : ℕ} (d : Fin N → ℕ) (dj : Fin m → Fin N → ℕ)
      (args : (j : Fin m) → CertifiedFormula K N (dj j))
      (hargs : ∀ i, d i = ∑ j, dj j i) : CertifiedFormula K N d

namespace CertifiedFormula

/-- Forget the degree labels to obtain the underlying `SPFormula`. -/
def toSPFormula {d : Fin N → ℕ} : CertifiedFormula K N d → SPFormula K N
  | .input i _ _ => .input i
  | .const a _ => SPFormula.const a
  | .add c _ args => SPFormula.add c fun j ↦ (args j).toSPFormula
  | .mul _ _ args _ => SPFormula.mul fun j ↦ (args j).toSPFormula

/-- The polynomial computed by a certified formula. -/
noncomputable def polynomial [CommSemiring K] {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) :
    MvPolynomial (Fin N) K :=
  Φ.toSPFormula.polynomial

/-- The leaf count of a certified formula. -/
def leafCount {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) : ℕ :=
  treeLeaves Φ.toSPFormula

/-- The product-depth of a certified formula. -/
def productDepth {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) : ℕ :=
  Φ.toSPFormula.productDepth

/-- A certified formula is homogeneous if its underlying formula is homogeneous. -/
def IsHomogeneous [CommSemiring K] {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) : Prop :=
  IsHomogeneousFormula Φ.toSPFormula

/-- Polynomial of an input leaf. -/
@[simp] theorem polynomial_input [CommSemiring K] (i : Fin N) (d : Fin N → ℕ) (hi : 1 ≤ d i) :
    (input (K := K) i d hi).polynomial = X i := by
  simp [polynomial, toSPFormula]

/-- Polynomial of a constant leaf. -/
@[simp] theorem polynomial_const [CommSemiring K] (a : K) (d : Fin N → ℕ) :
    (const a d).polynomial = C a := by
  simp [polynomial, toSPFormula]

/-- Polynomial of an addition gate. -/
@[simp] theorem polynomial_add [CommSemiring K] {m : ℕ} (c : Fin m → K) (d : Fin N → ℕ)
    (args : Fin m → CertifiedFormula K N d) :
    (add c d args).polynomial = ∑ j, C (c j) * (args j).polynomial := by
  simp [polynomial, toSPFormula]

/-- Polynomial of a multiplication gate. -/
@[simp] theorem polynomial_mul [CommSemiring K] {m : ℕ} (d : Fin N → ℕ) (dj : Fin m → Fin N → ℕ)
    (args : (j : Fin m) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).polynomial = ∏ j, (args j).polynomial := by
  simp [polynomial, toSPFormula]

/-- Leaf count of an input leaf. -/
@[simp] theorem leafCount_input (i : Fin N) (d : Fin N → ℕ) (hi : 1 ≤ d i) :
    (input (K := K) i d hi).leafCount = 1 := by
  simp [leafCount, toSPFormula]

/-- Leaf count of a constant leaf. -/
@[simp] theorem leafCount_const (a : K) (d : Fin N → ℕ) :
    (const a d).leafCount = 1 := by
  simp [leafCount, toSPFormula]

/-- Leaf count of an empty addition gate. -/
@[simp] theorem leafCount_add_zero (c : Fin 0 → K) (d : Fin N → ℕ)
    (args : Fin 0 → CertifiedFormula K N d) :
    (add c d args).leafCount = 1 := by
  simp [leafCount, toSPFormula]

/-- Leaf count of a non-empty addition gate. -/
@[simp] theorem leafCount_add_succ {m : ℕ} (c : Fin (m + 1) → K) (d : Fin N → ℕ)
    (args : Fin (m + 1) → CertifiedFormula K N d) :
    (add c d args).leafCount = ∑ j, (args j).leafCount := by
  simp [leafCount, toSPFormula]

/-- Leaf count of an addition gate with positive fan-in. -/
theorem leafCount_add_of_pos {m : ℕ} (hm : 1 ≤ m) (c : Fin m → K) (d : Fin N → ℕ)
    (args : Fin m → CertifiedFormula K N d) :
    (add c d args).leafCount = ∑ j, (args j).leafCount := by
  cases m with
  | zero => omega
  | succ m => exact leafCount_add_succ c d args

/-- Leaf count of an empty multiplication gate. -/
@[simp] theorem leafCount_mul_zero (d : Fin N → ℕ) (dj : Fin 0 → Fin N → ℕ)
    (args : (j : Fin 0) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).leafCount = 1 := by
  simp [leafCount, toSPFormula]

/-- Leaf count of a non-empty multiplication gate. -/
@[simp] theorem leafCount_mul_succ {m : ℕ} (d : Fin N → ℕ) (dj : Fin (m + 1) → Fin N → ℕ)
    (args : (j : Fin (m + 1)) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).leafCount = ∑ j, (args j).leafCount := by
  simp [leafCount, toSPFormula]

/-- Leaf count of a multiplication gate with positive fan-in. -/
theorem leafCount_mul_of_pos {m : ℕ} (hm : 1 ≤ m) (d : Fin N → ℕ) (dj : Fin m → Fin N → ℕ)
    (args : (j : Fin m) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).leafCount = ∑ j, (args j).leafCount := by
  cases m with
  | zero => omega
  | succ m => exact leafCount_mul_succ d dj args hargs

/-- Product-depth of an input leaf. -/
@[simp] theorem productDepth_input (i : Fin N) (d : Fin N → ℕ) (hi : 1 ≤ d i) :
    (input (K := K) i d hi).productDepth = 0 := by
  simp [productDepth, toSPFormula]

/-- Product-depth of a constant leaf. -/
@[simp] theorem productDepth_const (a : K) (d : Fin N → ℕ) :
    (const a d).productDepth = 0 := by
  simp [productDepth, toSPFormula]

/-- Product-depth of an addition gate. -/
@[simp] theorem productDepth_add {m : ℕ} (c : Fin m → K) (d : Fin N → ℕ)
    (args : Fin m → CertifiedFormula K N d) :
    (add c d args).productDepth = Finset.univ.sup fun j ↦ (args j).productDepth := by
  simp [productDepth, toSPFormula]

/-- Product-depth of a multiplication gate. -/
@[simp] theorem productDepth_mul {m : ℕ} (d : Fin N → ℕ) (dj : Fin m → Fin N → ℕ)
    (args : (j : Fin m) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).productDepth = (Finset.univ.sup fun j ↦ (args j).productDepth) + 1 := by
  simp [productDepth, toSPFormula]

/-- An input leaf is homogeneous. -/
@[simp] theorem isHomogeneous_input [CommSemiring K] (i : Fin N) (d : Fin N → ℕ) (hi : 1 ≤ d i) :
    (input (K := K) i d hi).IsHomogeneous := by
  trivial

/-- A constant leaf is homogeneous. -/
@[simp] theorem isHomogeneous_const [CommSemiring K] (a : K) (d : Fin N → ℕ) :
    (const a d).IsHomogeneous := by
  trivial

/-- Characterization of homogeneity for an addition gate. -/
theorem isHomogeneous_add_iff [CommSemiring K] {m : ℕ} (c : Fin m → K) (d : Fin N → ℕ)
    (args : Fin m → CertifiedFormula K N d) :
    (add c d args).IsHomogeneous ↔
      (∃ deg, (add c d args).polynomial.IsHomogeneous deg) ∧
        ∀ j, (args j).IsHomogeneous := Iff.rfl

/-- Characterization of homogeneity for a multiplication gate. -/
theorem isHomogeneous_mul_iff [CommSemiring K] {m : ℕ} (d : Fin N → ℕ) (dj : Fin m → Fin N → ℕ)
    (args : (j : Fin m) → CertifiedFormula K N (dj j)) (hargs : ∀ i, d i = ∑ j, dj j i) :
    (mul d dj args hargs).IsHomogeneous ↔
      (∃ deg, (mul d dj args hargs).polynomial.IsHomogeneous deg) ∧
        ∀ j, (args j).IsHomogeneous := Iff.rfl

/-- Every certified formula has leaf count at least `1`. -/
theorem one_le_leafCount {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) : 1 ≤ Φ.leafCount :=
  one_le_treeLeaves Φ.toSPFormula

/-- **Proposition 3.4 (forward direction)**: a certified multi-`d`-ic formula has formal degree
at most `d` in every variable. -/
theorem isMultiRFormula {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) :
    IsMultiRFormula d Φ.toSPFormula := by
  intro i
  induction Φ with
  | input j d hj =>
    simp only [toSPFormula, formalDeg_input]
    split_ifs with h
    · subst h; exact hj
    · exact Nat.zero_le _
  | const a d => simp [toSPFormula]
  | add c d args ih =>
    simp only [toSPFormula, formalDeg_add, Finset.sup_le_iff]
    intro j _
    exact ih j
  | mul d dj args hargs ih =>
    simp only [toSPFormula, formalDeg_mul, hargs i]
    exact Finset.sum_le_sum fun j _ ↦ ih j

/-- A certified multi-`d`-ic formula computes a multi-`d`-ic polynomial. -/
theorem isMultiRPoly [CommSemiring K] {d : Fin N → ℕ} (Φ : CertifiedFormula K N d) :
    IsMultiRPoly d Φ.polynomial :=
  Φ.isMultiRFormula.isMultiRPoly

end CertifiedFormula

/-- **Proposition 3.4 (converse)**: any multi-`r`-ic arithmetic formula admits a certification
labelling with root label `r`, computing the same polynomial, with the same leaf count, no larger
product-depth, and preserving homogeneity. (Nullary product gates are normalized to `const 1`.) -/
theorem exists_certifiedFormula [CommSemiring K] {r : Fin N → ℕ} {F : SPFormula K N}
    (hr : IsMultiRFormula r F) :
    ∃ Φ : CertifiedFormula K N r,
      Φ.polynomial = F.polynomial ∧
      Φ.leafCount = treeLeaves F ∧
      Φ.productDepth ≤ F.productDepth ∧
      (IsHomogeneousFormula F → Φ.IsHomogeneous) := by
  induction F generalizing r with
  | input j =>
    have hj : 1 ≤ r j := by simpa using hr j
    exact ⟨.input j r hj, rfl, rfl, le_rfl, fun _ ↦ trivial⟩
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := Subsingleton.elim _ _
      subst hargs
      exact ⟨.const a r, rfl, rfl, le_rfl, fun _ ↦ trivial⟩
    | add m c =>
      have hchild : ∀ j : Fin m, IsMultiRFormula r (args j) := fun j i ↦
        (Finset.le_sup (f := fun k ↦ formalDeg (args k) i) (Finset.mem_univ j)).trans (hr i)
      choose Φ hpoly hleaf hpd hhom using fun j ↦ ih j (hchild j)
      have hpoly' : ∀ j : Fin m, (Φ j).toSPFormula.polynomial = SPFormula.polynomial (args j) :=
        fun j ↦ hpoly j
      refine ⟨.add c r Φ, ?_, ?_, ?_, fun hF ↦ ?_⟩
      · simp only [CertifiedFormula.polynomial, CertifiedFormula.toSPFormula,
          SPFormula.polynomial_add]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpoly' j)
      · cases m with
        | zero => rfl
        | succ m =>
          simp only [CertifiedFormula.leafCount, CertifiedFormula.toSPFormula, treeLeaves_add_succ]
          exact Finset.sum_congr rfl fun j _ ↦ hleaf j
      · simp only [CertifiedFormula.productDepth, CertifiedFormula.toSPFormula,
          SPFormula.productDepth_add]
        exact Finset.sup_le fun j _ ↦
          (hpd j).trans (Finset.le_sup (f := fun k ↦ SPFormula.productDepth (args k))
            (Finset.mem_univ j))
      · refine ⟨?_, fun j ↦ hhom j (hF.2 j)⟩
        have hpeq : (SPFormula.add c fun j ↦ (Φ j).toSPFormula).polynomial =
            (SPFormula.add c args).polynomial := by
          simp only [SPFormula.polynomial_add]
          exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpoly' j)
        rw [hpeq]
        exact hF.1
    | mul m =>
      cases m with
      | zero =>
        refine ⟨.const 1 r, ?_, rfl, Nat.zero_le _, fun _ ↦ ?_⟩
        · simp [CertifiedFormula.polynomial, CertifiedFormula.toSPFormula]
        · change IsHomogeneousFormula (SPFormula.const (1 : K))
          trivial
      | succ m =>
        let d : Fin (m + 1) → Fin N → ℕ := fun j i ↦
          if j = 0 then r i - ∑ k : Fin m, formalDeg (args k.succ) i else formalDeg (args j) i
        have hsum : ∀ i, r i = ∑ j : Fin (m + 1), d j i := fun i ↦ by
          rw [Fin.sum_univ_succ]
          simp only [d, ↓reduceIte, Fin.succ_ne_zero]
          have hle : ∑ k : Fin m, formalDeg (args k.succ) i ≤ r i := by
            have h1 := hr i
            rw [formalDeg_mul, Fin.sum_univ_succ] at h1
            omega
          omega
        have hchild : ∀ j : Fin (m + 1), IsMultiRFormula (d j) (args j) := fun j i ↦ by
          simp only [d]
          split_ifs with hj
          · subst hj
            have h1 := hr i
            rw [formalDeg_mul, Fin.sum_univ_succ] at h1
            omega
          · exact le_rfl
        choose Φ hpoly hleaf hpd hhom using fun j ↦ ih j (hchild j)
        have hpoly' : ∀ j : Fin (m + 1),
            (Φ j).toSPFormula.polynomial = SPFormula.polynomial (args j) := fun j ↦ hpoly j
        refine ⟨.mul r d Φ hsum, ?_, ?_, ?_, fun hF ↦ ?_⟩
        · simp only [CertifiedFormula.polynomial, CertifiedFormula.toSPFormula,
            SPFormula.polynomial_mul]
          exact Finset.prod_congr rfl fun j _ ↦ hpoly' j
        · simp only [CertifiedFormula.leafCount, CertifiedFormula.toSPFormula, treeLeaves_mul_succ]
          exact Finset.sum_congr rfl fun j _ ↦ hleaf j
        · simp only [CertifiedFormula.productDepth, CertifiedFormula.toSPFormula,
            SPFormula.productDepth_mul]
          exact Nat.add_le_add_right
            (Finset.sup_le fun j _ ↦
              (hpd j).trans (Finset.le_sup (f := fun k ↦ SPFormula.productDepth (args k))
                (Finset.mem_univ j))) 1
        · refine ⟨?_, fun j ↦ hhom j (hF.2 j)⟩
          have hpeq : (SPFormula.mul fun j ↦ (Φ j).toSPFormula).polynomial =
              (SPFormula.mul args).polynomial := by
            simp only [SPFormula.polynomial_mul]
            exact Finset.prod_congr rfl fun j _ ↦ hpoly' j
          rw [hpeq]
          exact hF.1

end Formulas

end Papers.toc_v014a016
