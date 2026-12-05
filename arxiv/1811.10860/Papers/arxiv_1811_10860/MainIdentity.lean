module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagnachew Jenber Negash, "An Explicit
   Identity to solve sums of Powers of Complex Functions", arXiv:1811.10860 (v1),
   https://arxiv.org/abs/1811.10860v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_10860.Elimination

/-!
# Main Identities: Explicit Power-Sum Formulas, Examples, and Alternating Counterparts

This module formalizes Theorems 6 and 7, Corollaries 1 and 2, and Examples 1 and 2
of Dagnachew Jenber Negash, *An Explicit Identity to Solve Sums of Powers of Complex Functions*
(`arXiv:1811.10860v1`):

- Theorem 6 (`powerSum_eq_iteratedS_div`, `powerSum_eq_explicit_m_zero`,
  `powerSum_eq_explicit_m_one`, `theorem6_counterexample`, and `powerSum_eq_sum_bernoulli`,
  Eq. `(5)`): intermediate Cramer identity $\sum_{r=1}^k (a+(r-1)d)^{n-1} = \frac{1}{nd}
  S^{(n-3)}_n$, valid $m \in \{0, 1\}$ specializations, counterexample at $m = 2$, and the
  sharp Bernoulli power-sum formula;
- Corollary 1 (`corollary1_at_four`, `corollary1_counterexample`, and
  `corollary1_bernoulli_repaired`, Eqs. `(6)`–`(7)`): $n = 4$ specialization, counterexample at
  $n = 5$, and the sharp repaired identity;
- Example 1 (`example1_bernoulli_repaired`, `main.tex`, lines 617–632): explicit formula for
  $\sum_{r=1}^k r^{3000}$;
- Example 2 (`example2_at_four`, `example2_counterexample`, and `example2_bernoulli_repaired`,
  `main.tex`, lines 633–641): complex-shifted arithmetic progression $a = x + i y$, $d = 1$;
- Theorem 7 and Corollary 2 (`theorem7_counterexample`, `corollary2_counterexample`,
  `altPowerSum_eq_bernoulli_even`, and `altPowerSum_eq_bernoulli_odd`, Eqs. `(8)`–`(10)`):
  counterexamples (`n = 4, m = 1, k = 3, a = 0, d = 1` for Theorem 7; `n = 4, k = 2, a = 0, d = 1`
  for Corollary 2) and sharp closed-form alternating power-sum identities via even/odd
  arithmetic-progression splitting.

## Formalization Notes

- Theorem 6 (Eq. `(5)`), Corollary 1 (Eqs. `(6)`–`(7)`), Example 1, and Example 2 inherit the
  $m \ge 2$ expansion error from Theorem 5 (`main.tex`, line 544) for $n \ge 5$, while holding
  for $n = 4$ ($m \in \{0, 1\}$) and in the intermediate form $\frac{1}{nd} S^{(n-3)}_n$.
- Theorem 7 (Eq. `(8)`) and Corollary 2 (Eqs. `(9)`–`(10)`) additionally inherit the missing
  $2 T_{r,k}(a,d)$ and sign discrepancy from Theorem 3 (`main.tex`, Eq. `(2)`), failing already at
  $n = 4$ (`n = 4, k = 2, a = 0, d = 1` in Corollary 2 and `n = 4, m = 1, k = 3, a = 0, d = 1` in
  Theorem 7).
-/

@[expose] public section

namespace Papers.arxiv_1811_10860

open Finset

/-- **Theorem 6, Intermediate Cramer Identity** (`main.tex`, line 593):
For all $n \ge 3$, $k \in \mathbb{N}$, and $a, d \in \mathbb{C}$ with $d \neq 0$,
$$\sum_{r=1}^{k} (a + (r - 1) d)^{n-1} = \frac{1}{n d} S^{(n-3)}_n.$$ -/
theorem powerSum_eq_iteratedS_div {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / ((n : ℂ) * d)) * iteratedS (n - 3) n a d k := by
  rw [← powerSum_eq_sum_Icc, powerSum_eq_det_updateCol_div (by omega) k a hd,
    det_cramerMatrix_eq hn]
  have hfac : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    have hmul : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt (by omega : 0 < n))).symm
    exact_mod_cast hmul
  have hpow : d ^ n = d * d ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hne1 : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hne2 : d ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hd
  have hnen : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac, hpow]
  field_simp [hne1, hne2, hnen, hd]

/-- **Theorem 6, $m = 0$ case** (`main.tex`, lines 586–590, Eq. `(5)`):
For $n \ge 4$ and $d \neq 0$, Eq. `(5)` holds for $m = 0$. -/
theorem powerSum_eq_explicit_m_zero {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / ((n : ℂ) * d)) *
        ∑ i ∈ range (0 + 1),
          ((0 : ℕ).choose i : ℂ) * (d / 2) ^ i *
            ((n.factorial : ℂ) / ((n - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
            iteratedS (n - 3 - 0) (n - i) a d k := by
  rw [powerSum_eq_iteratedS_div (by omega) k a hd, iteratedS_diag_zero hn]

/-- **Theorem 6, $m = 1$ case** (`main.tex`, lines 586–590, Eq. `(5)`):
For $n \ge 4$ and $d \neq 0$, Eq. `(5)` holds for $m = 1$. -/
theorem powerSum_eq_explicit_m_one {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / ((n : ℂ) * d)) *
        ∑ i ∈ range (1 + 1),
          ((1 : ℕ).choose i : ℂ) * (d / 2) ^ i *
            ((n.factorial : ℂ) / ((n - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
            iteratedS (n - 3 - 1) (n - i) a d k := by
  rw [powerSum_eq_iteratedS_div (by omega) k a hd, iteratedS_diag_one hn]

/-- **Counterexample to Theorem 6 for $m \ge 2$** (`main.tex`, lines 586–590, Eq. `(5)`):
For $n = 5, m = 2, k = 1, a = 1, d = 1$, the left-hand side equals $1$, whereas the right-hand
side of Eq. `(5)` evaluates to $-2$. -/
theorem theorem6_counterexample :
    ∑ r ∈ Icc 1 1, ((1 : ℂ) + ((r - 1 : ℕ) : ℂ) * 1) ^ (5 - 1) ≠
      (1 / ((5 : ℂ) * 1)) *
        ∑ i ∈ range (2 + 1),
          ((2 : ℕ).choose i : ℂ) * ((1 : ℂ) / 2) ^ i *
            (((5 : ℕ).factorial : ℂ) / ((5 - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
            iteratedS (5 - 3 - 2) (5 - i) 1 1 1 := by
  simp [baseS_def, sum_range_succ, Nat.factorial]
  norm_num

/-- **Repaired Theorem 6** (Explicit Bernoulli power-sum identity; cf. `main.tex`, Eq. `(5)`):
For all $n \ge 3$, $k \in \mathbb{N}$, and $a, d \in \mathbb{C}$ with $d \neq 0$,
$$\sum_{r=1}^{k} (a + (r - 1) d)^{n-1}
  = \frac{1}{n d} \sum_{i=0}^{n-3} \binom{n}{i} B_i \, d^i \, S_{n-i}.$$ -/
theorem powerSum_eq_sum_bernoulli {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / ((n : ℂ) * d)) *
        ∑ i ∈ range (n - 2),
          (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i * baseS (n - i) a d k := by
  rw [powerSum_eq_iteratedS_div hn k a hd, iteratedS_eq_sum_bernoulli hn]

/-- **Corollary 1 at $n = 4$** (`main.tex`, lines 602–613, Eqs. `(6)`–`(7)`):
When $n = 4$, Corollary 1 holds for all $k \in \mathbb{N}$, $a \in \mathbb{C}$, and $d \neq 0$. -/
theorem corollary1_at_four (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    (d / (((4 - 1).factorial : ℂ) * ((4 - 3).factorial : ℂ))) *
        ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (4 - 1) =
      ∑ i ∈ range (4 - 2),
        (1 / ((i.factorial : ℂ) * (((4 - i).factorial : ℂ)) * (((4 - 3 - i).factorial : ℂ)))) *
          (d / 2) ^ i * (-1 : ℂ) ^ i * baseS (4 - i) a d k := by
  rw [powerSum_eq_explicit_m_one le_rfl k a hd, sum_range_succ, sum_range_succ, sum_range_zero,
    sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num [Nat.factorial]
  field_simp [hd]
  ring

/-- **Counterexample to Corollary 1 for $n \ge 5$** (`main.tex`, lines 602–613, Eq. `(6)`):
For $n = 5, k = 1, a = 1, d = 1$, the left-hand side of Eq. `(6)` equals $1 / 48$, whereas the
right-hand side evaluates to $-1 / 24$. -/
theorem corollary1_counterexample :
    ((1 : ℂ) / (((5 - 1).factorial : ℂ) * ((5 - 3).factorial : ℂ))) *
        ∑ r ∈ Icc 1 1, ((1 : ℂ) + ((r - 1 : ℕ) : ℂ) * 1) ^ (5 - 1) ≠
      ∑ i ∈ range (5 - 2),
        (1 / ((i.factorial : ℂ) * (((5 - i).factorial : ℂ)) * (((5 - 3 - i).factorial : ℂ)))) *
          ((1 : ℂ) / 2) ^ i * (-1 : ℂ) ^ i * baseS (5 - i) 1 1 1 := by
  simp [baseS_def, sum_range_succ, Nat.factorial]
  norm_num

/-- **Repaired Corollary 1** (cf. `main.tex`, Eqs. `(6)`–`(7)`):
For all $n \ge 3$, $k \in \mathbb{N}$, and $a, d \in \mathbb{C}$ with $d \neq 0$,
$$\frac{d}{(n - 1)!} \sum_{r=1}^{k} (a + (r - 1) d)^{n-1}
  = \sum_{i=0}^{n-3} \frac{B_i}{i! (n - i)!} d^i \, S_{n-i}.$$ -/
theorem corollary1_bernoulli_repaired {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    (d / ((n - 1).factorial : ℂ)) *
        ∑ r ∈ Icc 1 k, (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      ∑ i ∈ range (n - 2),
        ((bernoulli i : ℂ) / ((i.factorial : ℂ) * (((n - i).factorial : ℂ)))) *
          d ^ i * baseS (n - i) a d k := by
  rw [powerSum_eq_sum_bernoulli hn k a hd]
  simp_rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hcho : (n.choose i : ℂ) * ((i.factorial : ℂ) * (((n - i).factorial : ℂ))) =
      (n.factorial : ℂ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n)
  have hfacn : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    have hmul : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt (by omega : 0 < n))).symm
    exact_mod_cast hmul
  have hne1 : ((n - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hne2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hne3 : (((n - i).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hnen : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcho' : (n.choose i : ℂ) =
      ((n : ℂ) * ((n - 1).factorial : ℂ)) / ((i.factorial : ℂ) * (((n - i).factorial : ℂ))) := by
    rw [← hfacn, ← hcho]
    field_simp [hne2, hne3]
  rw [hcho']
  field_simp [hd, hnen, hne1, hne2, hne3]

/-- **Repaired Example 1** (cf. `main.tex`, lines 617–632):
Explicit Bernoulli identity for $\sum_{r=1}^{k} r^{3000}$ ($a = d = 1$, $n = 3001$):
$$\sum_{r=1}^{k} r^{3000} = 3000! \sum_{i=0}^{2998} \frac{B_i}{i! (3001 - i)!}
  \left[\left(\frac{3001 - i}{2} - 1\right) k - \frac{3001 - i}{2} (k^2 + 2k)
    + (1 + k)^{3001 - i} - 1\right].$$ -/
theorem example1_bernoulli_repaired (k : ℕ) :
    ∑ r ∈ Icc 1 k, (r : ℂ) ^ 3000 =
      ((3000 : ℕ).factorial : ℂ) *
        ∑ i ∈ range 2999,
          ((bernoulli i : ℂ) / ((i.factorial : ℂ) * (((3001 - i).factorial : ℂ)))) *
            ((((3001 - i : ℕ) : ℂ) / 2 - 1) * (k : ℂ) -
              (((3001 - i : ℕ) : ℂ) / 2) * ((k : ℂ) ^ 2 + 2 * (k : ℂ)) +
              (1 + (k : ℂ)) ^ (3001 - i) - 1) := by
  have hcor := corollary1_bernoulli_repaired (n := 3001) (by omega) k 1 (d := 1) one_ne_zero
  simp only [one_div, one_pow, mul_one] at hcor
  have hsum :
      ∑ r ∈ Icc 1 k, (1 + ((r - 1 : ℕ) : ℂ)) ^ (3001 - 1) =
        ∑ r ∈ Icc 1 k, (r : ℂ) ^ 3000 := by
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_Icc] at hr
    have hcast : 1 + ((r - 1 : ℕ) : ℂ) = (r : ℂ) := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this]
      push_cast
      ring
    rw [hcast]
  rw [hsum] at hcor
  have hne : (((3000 : ℕ).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3000)
  have hmul := congr_arg (((3000 : ℕ).factorial : ℂ) * ·) hcor
  have h3000 : (3001 - 1 : ℕ) = 3000 := rfl
  rw [h3000, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
  rw [hmul]
  refine congr_arg (((3000 : ℕ).factorial : ℂ) * ·) (sum_congr rfl fun i _ ↦ ?_)
  refine congr_arg
    (((bernoulli i : ℂ) / ((i.factorial : ℂ) * (((3001 - i).factorial : ℂ)))) * ·) ?_
  rw [baseS_def]
  simp only [mul_one, one_pow]
  ring

/-- **Example 2 at $n = 4$** (`main.tex`, lines 633–641):
For $d = 1$ and $a = x + i y$ ($x, y \in \mathbb{R}$), Example 2 holds at $n = 4$. -/
theorem example2_at_four (k : ℕ) (x y : ℝ) :
    (1 / (((4 - 1).factorial : ℂ) * ((4 - 3).factorial : ℂ))) *
        ∑ r ∈ Icc 1 k, ((x : ℂ) + (y : ℂ) * Complex.I + ((r - 1 : ℕ) : ℂ)) ^ (4 - 1) =
      ∑ i ∈ range (4 - 2),
        (1 / ((i.factorial : ℂ) * (((4 - i).factorial : ℂ)) * (((4 - 3 - i).factorial : ℂ)))) *
          ((1 : ℂ) / 2) ^ i * (-1 : ℂ) ^ i * baseS (4 - i) ((x : ℂ) + (y : ℂ) * Complex.I) 1 k := by
  have h := corollary1_at_four k ((x : ℂ) + (y : ℂ) * Complex.I) (d := 1) one_ne_zero
  simpa only [mul_one] using h

/-- **Counterexample to Example 2 for $n \ge 5$** (`main.tex`, lines 633–641):
At $n = 5, k = 1, x = 1, y = 0$, the left-hand side equals $1 / 48$ while the right-hand side
evaluates to $-1 / 24$. -/
theorem example2_counterexample :
    (1 / (((5 - 1).factorial : ℂ) * ((5 - 3).factorial : ℂ))) *
        ∑ r ∈ Icc 1 1, (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + ((r - 1 : ℕ) : ℂ)) ^ (5 - 1) ≠
      ∑ i ∈ range (5 - 2),
        (1 / ((i.factorial : ℂ) * (((5 - i).factorial : ℂ)) * (((5 - 3 - i).factorial : ℂ)))) *
          ((1 : ℂ) / 2) ^ i * (-1 : ℂ) ^ i *
          baseS (5 - i) (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) 1 1 := by
  simpa using corollary1_counterexample

/-- **Repaired Example 2** (cf. `main.tex`, lines 633–641):
For all $n \ge 3$, $k \in \mathbb{N}$, and $x, y \in \mathbb{R}$ ($a = x + i y$, $d = 1$),
$$\frac{1}{(n - 1)!} \sum_{r=1}^{k} (x + i y + r - 1)^{n-1}
  = \sum_{i=0}^{n-3} \frac{B_i}{i! (n - i)!} S_{n-i}(x + i y, 1).$$ -/
theorem example2_bernoulli_repaired {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (x y : ℝ) :
    (1 / ((n - 1).factorial : ℂ)) *
        ∑ r ∈ Icc 1 k, ((x : ℂ) + (y : ℂ) * Complex.I + ((r - 1 : ℕ) : ℂ)) ^ (n - 1) =
      ∑ i ∈ range (n - 2),
        ((bernoulli i : ℂ) / ((i.factorial : ℂ) * (((n - i).factorial : ℂ)))) *
          baseS (n - i) ((x : ℂ) + (y : ℂ) * Complex.I) 1 k := by
  have h := corollary1_bernoulli_repaired hn k ((x : ℂ) + (y : ℂ) * Complex.I) (d := 1) one_ne_zero
  simpa only [mul_one, one_pow] using h

/-- **Counterexample to Corollary 2** (`main.tex`, lines 651–662, Eqs. `(9)`–`(10)`):
For $n = 4, k = 2, a = 0, d = 1$, the alternating sum $\sum_{r=1}^{2} (-1)^{r-1} (r-1)^3$
equals $-1$, whereas the right-hand side of Eqs. `(9)`–`(10)` evaluates to $+1$. -/
theorem corollary2_counterexample :
    ∑ r ∈ Icc 1 2, (-1 : ℂ) ^ (r - 1) * ((0 : ℂ) + ((r - 1 : ℕ) : ℂ) * 1) ^ (4 - 1) ≠
      (1 / ((4 : ℂ) * 1)) *
        ∑ i ∈ range (4 - 2),
          ((4 - 3).choose i : ℂ) * ((1 : ℂ) / 2) ^ i *
            (((4 : ℕ).factorial : ℂ) / ((4 - i).factorial : ℂ)) * (-1 : ℂ) ^ (i + 1) *
            ((((4 - i : ℕ) : ℂ) / 2 - 1) * 2 * (1 : ℂ) ^ (4 - i) +
              (((4 - i : ℕ) : ℂ) / 2) * (1 : ℂ) ^ (4 - i - 2) *
                (((0 : ℂ) + 2 * 1 - 1) ^ 2 - ((0 : ℂ) - 1) ^ 2) +
              (-1 : ℂ) ^ (4 - i - 1) *
                (((0 : ℂ) + 2 * 1 - 1) ^ (4 - i) - ((0 : ℂ) - 1) ^ (4 - i))) := by
  rw [← altPowerSum_eq_sum_Icc]
  simp [altPowerSum_def, sum_range_succ, Nat.factorial]
  norm_num

/-- **Counterexample to Theorem 7** (`main.tex`, lines 643–647, Eq. `(8)`):
For $n = 4, m = 1, k = 3, a = 0, d = 1$, the left-hand side equals $7$, whereas the right-hand
side of Eq. `(8)` evaluates to $-9$. -/
theorem theorem7_counterexample :
    ∑ r ∈ Icc 1 3, (-1 : ℂ) ^ (r - 1) * ((0 : ℂ) + ((r - 1 : ℕ) : ℂ) * 1) ^ (4 - 1) ≠
      (1 / ((4 : ℂ) * 1)) *
        ∑ i ∈ range (1 + 1),
          ((1 : ℕ).choose i : ℂ) * ((1 : ℂ) / 2) ^ i *
            (((4 : ℕ).factorial : ℂ) / ((4 - i).factorial : ℂ)) * (-1 : ℂ) ^ (i + 1) *
            iteratedS (4 - 3 - 1) (4 - i) 0 1 3 := by
  rw [← altPowerSum_eq_sum_Icc]
  simp [altPowerSum_def, baseS_def, sum_range_succ, Nat.factorial]
  norm_num

/-- **Repaired Theorem 7 / Corollary 2 (Even Length)** (cf. `main.tex`, Eqs. `(8)`–`(10)`):
For an even number of terms $k = 2q$, $n \ge 3$, $a \in \mathbb{C}$, and $d \neq 0$,
$$\sum_{r=1}^{2q} (-1)^{r-1} (a + (r - 1) d)^{n-1}
  = \frac{1}{2 n d} \sum_{i=0}^{n-3} \binom{n}{i} B_i \, (2 d)^i
      \left(S_{n-i}(a, 2 d, q) - S_{n-i}(a + d, 2 d, q)\right).$$ -/
theorem altPowerSum_eq_bernoulli_even {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 (2 * q), (-1 : ℂ) ^ (r - 1) * (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / (2 * (n : ℂ) * d)) *
        ∑ i ∈ range (n - 2),
          (n.choose i : ℂ) * (bernoulli i : ℂ) * (2 * d) ^ i *
            (baseS (n - i) a (2 * d) q - baseS (n - i) (a + d) (2 * d) q) := by
  have hd2 : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hd
  rw [← altPowerSum_eq_sum_Icc, altPowerSum_two_mul,
    powerSum_eq_sum_Icc (n - 1) q a (2 * d), powerSum_eq_sum_Icc (n - 1) q (a + d) (2 * d),
    powerSum_eq_sum_bernoulli hn q a hd2, powerSum_eq_sum_bernoulli hn q (a + d) hd2]
  have h1 : 1 / ((n : ℂ) * (2 * d)) = 1 / (2 * (n : ℂ) * d) := by ring
  rw [h1, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Repaired Theorem 7 / Corollary 2 (Odd Length)** (cf. `main.tex`, Eqs. `(8)`–`(10)`):
For an odd number of terms $k = 2q + 1$, $n \ge 3$, $a \in \mathbb{C}$, and $d \neq 0$,
$$\sum_{r=1}^{2q+1} (-1)^{r-1} (a + (r - 1) d)^{n-1}
  = \frac{1}{2 n d} \sum_{i=0}^{n-3} \binom{n}{i} B_i \, (2 d)^i
      \left(S_{n-i}(a, 2 d, q + 1) - S_{n-i}(a + d, 2 d, q)\right).$$ -/
theorem altPowerSum_eq_bernoulli_odd {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ r ∈ Icc 1 (2 * q + 1), (-1 : ℂ) ^ (r - 1) * (a + ((r - 1 : ℕ) : ℂ) * d) ^ (n - 1) =
      (1 / (2 * (n : ℂ) * d)) *
        ∑ i ∈ range (n - 2),
          (n.choose i : ℂ) * (bernoulli i : ℂ) * (2 * d) ^ i *
            (baseS (n - i) a (2 * d) (q + 1) - baseS (n - i) (a + d) (2 * d) q) := by
  have hd2 : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hd
  rw [← altPowerSum_eq_sum_Icc, altPowerSum_two_mul_add_one,
    powerSum_eq_sum_Icc (n - 1) (q + 1) a (2 * d), powerSum_eq_sum_Icc (n - 1) q (a + d) (2 * d),
    powerSum_eq_sum_bernoulli hn (q + 1) a hd2, powerSum_eq_sum_bernoulli hn q (a + d) hd2]
  have h1 : 1 / ((n : ℂ) * (2 * d)) = 1 / (2 * (n : ℂ) * d) := by ring
  rw [h1, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end Papers.arxiv_1811_10860
