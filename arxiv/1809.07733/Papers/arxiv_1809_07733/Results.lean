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

public import Papers.arxiv_1809_07733.MainTheorems
public import Papers.arxiv_1809_07733.RestrictedZerosBernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Unconditional Main Results and Non-Vacuity Witnesses

Combines the restricted-zeros Bernstein bound (`restricted_zeros_bernstein_bound` / `lemma_3_6`)
with the parameterized Müntz–Chebyshev $L^2$ lower bound and reverse Markov/Bernstein theorems to
export unconditional statements of Lemma 3.9, Theorem 2.1, Theorem 2.2, and concrete non-vacuity
witnesses under standard Lean axioms.

## Main declarations

- `muntzChebyshevL2Const`, `muntzChebyshevL2Const_def`, `muntzChebyshevL2Const_pos`, `lemma_3_9`:
  explicit positive constant $c_5 = 1 / (768 c_3)$ and unconditional $L^2([0, 1])$ lower bound
  $\int_0^1 T_{\nu,\kappa}(u)^2 \, du \ge c_5 \kappa / \nu$ for $\kappa \ge 2$ and
  $20\kappa \le \nu$.
- `theorem_2_1_upper`, `theorem_2_1`, `theorem_2_1_ennreal`:
  unconditional two-sided reverse Markov-type inequality on $[0, 1]$ with explicit lower constant
  $c_1 = 1 / 12$, in both real `sInf` and extended nonnegative real `⨅` forms.
- `theorem_2_2_upper`, `theorem_2_2`, `theorem_2_2_ennreal`:
  unconditional two-sided reverse Bernstein-type inequality on $[0, 1]$ with explicit lower constant
  $c_1 = 1 / 6$, in both real `sInf` and extended nonnegative real `⨅` forms.
- `nonvacuity_witness_1_1`, `nonvacuity_witness_80_6`:
  explicit non-degenerate witnesses in `incompletePoly 1 1` and `incompletePoly 80 6` with
  nonvanishing values at $1$ and explicit ratio bounds.

## Source correspondence

- Section 2 (`main.tex`, lines 93–103) and Section 5 (`main.tex`, lines 270–364):
  - Theorem 2.1: `theorem_2_1_upper`, `theorem_2_1`, `theorem_2_1_ennreal`.
  - Theorem 2.2: `theorem_2_2_upper`, `theorem_2_2`, `theorem_2_2_ennreal`.
- Section 3 (`main.tex`, lines 192–197) and Section 4 (`main.tex`, lines 243–266):
  - Lemma 3.9: `muntzChebyshevL2Const`, `lemma_3_9`.
-/

public section

namespace Papers.arxiv_1809_07733

open Polynomial

/-- Explicit positive constant $c_5 = 1 / (768 c_3)$ in Lemma 3.9, instantiated with
$c_3 = \text{restrictedZerosBernsteinConst}$. -/
noncomputable def muntzChebyshevL2Const : ℝ :=
  muntzChebyshevL2ConstOf restrictedZerosBernsteinConst

/-- Definitional unfolding of `muntzChebyshevL2Const`. -/
theorem muntzChebyshevL2Const_def :
    muntzChebyshevL2Const = muntzChebyshevL2ConstOf restrictedZerosBernsteinConst := by
  rfl

/-- Strict positivity of `muntzChebyshevL2Const`. -/
theorem muntzChebyshevL2Const_pos : 0 < muntzChebyshevL2Const :=
  muntzChebyshevL2ConstOf_pos restrictedZerosBernsteinConst_pos

/-- Lemma 3.9: for integers $\kappa \ge 2$ and $20\kappa \le \nu$, the normalized Müntz–Chebyshev
polynomial $T_{\nu,\kappa}$ satisfies $\int_0^1 T_{\nu,\kappa}(u)^2 \, du \ge c_5 \kappa / \nu$
with $c_5 = \text{muntzChebyshevL2Const} > 0$. -/
theorem lemma_3_9 {ν κ : ℕ} (hκ : 2 ≤ κ) (hνκ : 20 * κ ≤ ν) :
    muntzChebyshevL2Const * (κ : ℝ) / (ν : ℝ) ≤
      ∫ u in (0 : ℝ)..1, ((muntzChebyshev ν κ).eval u) ^ 2 := by
  have hhalf := lemma_3_9_half_of_bernstein restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)
    hκ hνκ
  have hcont := (muntzChebyshev ν κ).continuous.pow 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2 : ℝ))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) (1 : ℝ))
  simp only [Pi.pow_apply] at hsplit
  have hleft_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ((muntzChebyshev ν κ).eval u) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ sq_nonneg _
  rw [muntzChebyshevL2Const_def]
  linarith [hsplit, hleft_nn, hhalf]

/-- Upper bound witness in Theorem 2.1: there exists $c_2 > 0$ such that for all $n, k \ge 1$
there is $P \in \mathcal{P}_{n,k}$ with $P(1) \neq 0$ and
$\|P'\|_{[0, 1]} / |P(1)| \le c_2 (n / k + 1)$. -/
theorem theorem_2_1_upper :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ P ∈ incompletePoly n k, P.eval 1 ≠ 0 ∧
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1| ≤
          c₂ * ((n : ℝ) / (k : ℝ) + 1) :=
  theorem_2_1_upper_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-- Theorem 2.1 (real `sInf` form): there exists $c_2 > 0$ such that for all $n, k \ge 1$,
$\frac{1}{12} \frac{n}{k} \le \inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'\|_{[0,1]}}{V_0^1(P)} \le
\inf_{P \in \mathcal{P}_{n,k},\, P(1) \neq 0} \frac{\|P'\|_{[0,1]}}{|P(1)|} \le
c_2 \left(\frac{n}{k} + 1\right)$. -/
theorem theorem_2_1 :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvSet : Set ℝ :=
        (fun P : ℝ[X] ↦ supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k
      let endSet : Set ℝ :=
        (fun P : ℝ[X] ↦ supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1|) ''
          {P ∈ incompletePoly n k | P.eval 1 ≠ 0}
      (1 / 12 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ sInf tvSet ∧
        sInf tvSet ≤ sInf endSet ∧
        sInf endSet ≤ c₂ * ((n : ℝ) / (k : ℝ) + 1) :=
  theorem_2_1_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-- Theorem 2.1 (`ℝ≥0∞`-valued `⨅` form): there exists $c_2 > 0$ such that for all $n, k \ge 1$,
$\frac{1}{12} \frac{n}{k} \le \inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'\|_{[0,1]}}{V_0^1(P)} \le
\inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'\|_{[0,1]}}{|P(1)|} \le
c_2 \left(\frac{n}{k} + 1\right)$ in `ℝ≥0∞`. -/
theorem theorem_2_1_ennreal :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))
      let endInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x)) /
          ENNReal.ofReal |P.eval 1|
      ENNReal.ofReal ((1 / 12 : ℝ) * ((n : ℝ) / (k : ℝ))) ≤ tvInf ∧
        tvInf ≤ endInf ∧
        endInf ≤ ENNReal.ofReal (c₂ * ((n : ℝ) / (k : ℝ) + 1)) :=
  theorem_2_1_ennreal_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-- Upper bound witness in Theorem 2.2: there exists $c_2 > 0$ such that for all $n, k \ge 1$
there is $P \in \mathcal{P}_{n,k}$ with $P(1) \neq 0$ and
$\|P'(x)\sqrt{1-x^2}\|_{[0, 1]} / |P(1)| \le c_2 (n / k + 1)^{1/2}$. -/
theorem theorem_2_2_upper :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ P ∈ incompletePoly n k, P.eval 1 ≠ 0 ∧
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          |P.eval 1| ≤ c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
  theorem_2_2_upper_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-- Theorem 2.2 (real `sInf` form): there exists $c_2 > 0$ such that for all $n, k \ge 1$,
$\frac{1}{6} \left(\frac{n}{k}\right)^{1/2} \le
\inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'(x)\sqrt{1-x^2}\|_{[0,1]}}{V_0^1(P)} \le
\inf_{P \in \mathcal{P}_{n,k},\, P(1) \neq 0} \frac{\|P'(x)\sqrt{1-x^2}\|_{[0,1]}}{|P(1)|} \le
c_2 \left(\frac{n}{k} + 1\right)^{1/2}$. -/
theorem theorem_2_2 :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvSet : Set ℝ :=
        (fun P : ℝ[X] ↦
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            totalVariationIcc 0 1 (fun x ↦ P.eval x)) '' incompletePoly n k
      let endSet : Set ℝ :=
        (fun P : ℝ[X] ↦
          supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
            |P.eval 1|) '' {P ∈ incompletePoly n k | P.eval 1 ≠ 0}
      (1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2)) ≤ sInf tvSet ∧
        sInf tvSet ≤ sInf endSet ∧
        sInf endSet ≤ c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
  theorem_2_2_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-- Theorem 2.2 (`ℝ≥0∞`-valued `⨅` form): there exists $c_2 > 0$ such that for all $n, k \ge 1$,
$\frac{1}{6} \left(\frac{n}{k}\right)^{1/2} \le
\inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'(x)\sqrt{1-x^2}\|_{[0,1]}}{V_0^1(P)} \le
\inf_{P \in \mathcal{P}_{n,k}} \frac{\|P'(x)\sqrt{1-x^2}\|_{[0,1]}}{|P(1)|} \le
c_2 \left(\frac{n}{k} + 1\right)^{1/2}$ in `ℝ≥0∞`. -/
theorem theorem_2_2_ennreal :
    ∃ c₂ > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      let tvInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal (totalVariationIcc 0 1 (fun x ↦ P.eval x))
      let endInf : ENNReal := ⨅ P ∈ incompletePoly n k,
        ENNReal.ofReal (supNormOn (Set.Icc 0 1)
          (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2))) /
        ENNReal.ofReal |P.eval 1|
      ENNReal.ofReal ((1 / 6 : ℝ) * (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 2))) ≤ tvInf ∧
        tvInf ≤ endInf ∧
        endInf ≤ ENNReal.ofReal (c₂ * (((n : ℝ) / (k : ℝ) + 1) ^ ((1 : ℝ) / 2))) :=
  theorem_2_2_ennreal_of_lemma_3_9 restrictedZerosBernsteinConst_pos
    (fun {_ _} hκ' {_} hP_deg hroots {_} hx ↦
      @restricted_zeros_bernstein_bound _ _ hκ' _ hP_deg
        (Classical.decPred _) (@hroots (Classical.decPred _)) _ hx)

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness at $(n, k) = (1, 1)$: $P(x) = x^2 \in \mathcal{P}_{1,1}$ satisfies
$P(1) = 1 \neq 0$, $\|P'\|_{[0, 1]} / V_0^1(P) = \|P'\|_{[0, 1]} / |P(1)| = 2$, and
$\|P'(x)\sqrt{1 - x^2}\|_{[0, 1]} / V_0^1(P) = \|P'(x)\sqrt{1 - x^2}\|_{[0, 1]} / |P(1)| = 1$. -/
theorem nonvacuity_witness_1_1 :
    let P : ℝ[X] := X ^ 2
    P ∈ incompletePoly 1 1 ∧ P.eval 1 ≠ 0 ∧
      supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
        totalVariationIcc 0 1 (fun x ↦ P.eval x) = 2 ∧
      supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) / |P.eval 1| = 2 ∧
      supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
        totalVariationIcc 0 1 (fun x ↦ P.eval x) = 1 ∧
      supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
        |P.eval 1| = 1 := by
  intro P
  have hP : P ∈ incompletePoly 1 1 := X_pow_succ_mem_incompletePoly 1 le_rfl
  have hP1 : P.eval 1 = 1 := by simp [P]
  have hderiv : P.derivative = C 2 * X := by dsimp [P]; rw [derivative_X_pow]; norm_num
  have hsup1 : supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) = 2 := by
    refine le_antisymm (supNormOn_le_of_forall (Set.nonempty_Icc.mpr zero_le_one) fun u hu ↦ ?_) ?_
    · rw [hderiv, eval_mul, eval_C, eval_X, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hu.1]
      linarith [hu.2]
    · have h1 := le_supNormOn_of_continuousOn isCompact_Icc P.derivative.continuous.continuousOn
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      simpa [hderiv] using h1
  have htv : totalVariationIcc 0 1 (fun x ↦ P.eval x) = 1 := by
    rw [totalVariationIcc_poly, intervalIntegral.integral_congr
      (f := fun x ↦ |P.derivative.eval x|) (g := fun x ↦ P.derivative.eval x) fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        dsimp only
        rw [hderiv, eval_mul, eval_C, eval_X, abs_of_nonneg (by linarith [hx.1])],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
        (P.derivative.continuous.intervalIntegrable 0 1),
      eval_zero_of_mem_incompletePoly hP, hP1, sub_zero]
  have hsup2 : supNormOn (Set.Icc 0 1)
      (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) = 1 := by
    refine le_antisymm (supNormOn_le_of_forall (Set.nonempty_Icc.mpr zero_le_one) fun x hx ↦ ?_) ?_
    · rw [hderiv, eval_mul, eval_C, eval_X]
      have hsq : |2 * x * Real.sqrt (1 - x ^ 2)| ^ 2 ≤ 1 ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
        nlinarith [sq_nonneg (2 * x ^ 2 - 1)]
      exact le_of_sq_le_sq hsq zero_le_one
    · set x₀ := Real.sqrt 2 / 2
      have hx₀_sq : x₀ ^ 2 = 1 / 2 := by
        dsimp [x₀]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, le_of_sq_le_sq (by linarith : x₀ ^ 2 ≤ 1 ^ 2) zero_le_one⟩
      have hval := le_supNormOn_of_continuousOn (A := Set.Icc (0 : ℝ) 1)
        (f := fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) isCompact_Icc
        (P.derivative.continuous.continuousOn.mul
          ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)) hx₀_mem
      have hx₀_eq : |P.derivative.eval x₀ * Real.sqrt (1 - x₀ ^ 2)| = 1 := by
        rw [hderiv, eval_mul, eval_C, eval_X, hx₀_sq, show (1 : ℝ) - 1 / 2 = x₀ ^ 2 by linarith,
          Real.sqrt_sq (by positivity), show 2 * x₀ * x₀ = 1 by linarith [hx₀_sq], abs_one]
      rwa [hx₀_eq] at hval
  exact ⟨hP, by rw [hP1]; norm_num, by rw [hsup1, htv, div_one],
    by rw [hsup1, hP1, abs_one, div_one], by rw [hsup2, htv, div_one],
    by rw [hsup2, hP1, abs_one, div_one]⟩

/-- Non-vacuity witness at $(n, k) = (80, 6)$: there exists $P \in \mathcal{P}_{80,6}$
with $P(1) \neq 0$ and $\|P'\|_{[0, 1]} / |P(1)| \le c_2 (80 / 6 + 1)$ and
$\|P'(x)\sqrt{1 - x^2}\|_{[0, 1]} / |P(1)| \le c_2' (80 / 6 + 1)^{1/2}$. -/
theorem nonvacuity_witness_80_6 :
    ∃ P ∈ incompletePoly 80 6, P.eval 1 ≠ 0 ∧
      0 < totalVariationIcc 0 1 (fun x ↦ P.eval x) ∧
      (1 / 12 : ℝ) * ((80 : ℝ) / (6 : ℝ)) ≤
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x) ∧
      (1 / 6 : ℝ) * (((80 : ℝ) / (6 : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        supNormOn (Set.Icc 0 1) (fun x ↦ P.derivative.eval x * Real.sqrt (1 - x ^ 2)) /
          totalVariationIcc 0 1 (fun x ↦ P.eval x) := by
  obtain ⟨c₂, -, hup⟩ := theorem_2_1_upper
  obtain ⟨P, hP, hP1, -⟩ := hup 80 6 (by norm_num) (by norm_num)
  exact ⟨P, hP, hP1, totalVariationIcc_poly_pos_of_mem_incompletePoly hP,
    (theorem_2_1_lower (by norm_num) (by norm_num) hP).1,
    (theorem_2_2_lower (by norm_num) (by norm_num) hP).1⟩

end Papers.arxiv_1809_07733
