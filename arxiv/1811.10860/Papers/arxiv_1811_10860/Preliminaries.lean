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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.Nat.Choose.Sum

/-!
# Preliminaries: Power Sums, Linear System, and Alternating Power Sums

This module formalizes Section 2 of Dagnachew Jenber Negash,
*An Explicit Identity to Solve Sums of Powers of Complex Functions* (`arXiv:1811.10860v1`):

- `powerSum` ($L_{j,n}(a,d)$) and `altPowerSum` ($T_{j,n}(a,d)$) for arithmetic progressions in
  $\mathbb{C}$, together with 1-indexed summation bridges and even/odd decompositions;
- Theorem 1 (`sum_choose_mul_pow_mul_powerSum`, Eq. `(1)`): binomial telescoping recurrence for
  $L_{j,n}(a,d)$;
- Theorem 2 (`powerSumMatrix_mulVec`, `det_powerSumMatrix`, `powerSumVec_eq_cramer`,
  `powerSum_eq_det_updateCol_div`): lower-triangular linear system $A X = B$, non-vanishing
  determinant $\det(A) = N! d^N$, and Cramer's rule solution;
- Theorem 3 (`theorem3_counterexample` and `sum_choose_mul_pow_mul_altPowerSum`, Eq. `(2)`):
  counterexample to the unadjusted alternating identity for $n \ge 2$ and the sharp repaired
  alternating telescoping identity (Wiener's recurrence).

## Formalization Notes

- Theorem 3 (`main.tex`, lines 253–265, Eq. `(2)`) omits the leading $2 T_{k+1,n}(a,d)$ term and
  uses $+1$ instead of $-(-1)^{n-1}$ on $(a+nd-d)^{k+1}$, which fails for $n \ge 2$ (witnessed by
  `theorem3_counterexample` at $n = 2, k = 0, a = 0, d = 1$). Both the counterexample and the
  sharp repaired identity (`sum_choose_mul_pow_mul_altPowerSum`) are proved here.
-/

@[expose] public section

namespace Papers.arxiv_1811_10860

open Finset Matrix

/-- The $j$-th power sum $L_{j,n}(a,d) = \sum_{r=0}^{n-1} (a + r d)^j$ of an arithmetic
progression in $\mathbb{C}$. -/
def powerSum (j n : ℕ) (a d : ℂ) : ℂ :=
  ∑ r ∈ range n, (a + (r : ℂ) * d) ^ j

/-- Definitional unfolding lemma for `powerSum`. -/
theorem powerSum_def (j n : ℕ) (a d : ℂ) :
    powerSum j n a d = ∑ r ∈ range n, (a + (r : ℂ) * d) ^ j :=
  rfl

@[simp]
theorem powerSum_zero (j : ℕ) (a d : ℂ) : powerSum j 0 a d = 0 := by
  simp [powerSum_def]

@[simp]
theorem powerSum_one (j : ℕ) (a d : ℂ) : powerSum j 1 a d = a ^ j := by
  simp [powerSum_def]

/-- Step recurrence for `powerSum` when extending the progression by one term. -/
theorem powerSum_succ (j n : ℕ) (a d : ℂ) :
    powerSum j (n + 1) a d = powerSum j n a d + (a + (n : ℂ) * d) ^ j := by
  simp [powerSum_def, sum_range_succ]

/-- Equivalence between 0-indexed `range n` and the paper's 1-indexed `Icc 1 n` representation
$\sum_{r=1}^{n} (a + (r-1)d)^j$. -/
theorem powerSum_eq_sum_Icc (j n : ℕ) (a d : ℂ) :
    powerSum j n a d = ∑ r ∈ Icc 1 n, (a + ((r - 1 : ℕ) : ℂ) * d) ^ j := by
  rw [powerSum_def]
  refine sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    rw [mem_Icc]
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro r hr
    rw [mem_Icc] at hr
    refine ⟨r - 1, mem_range.mpr (by omega), by omega⟩
  · intro r _
    simp

/-- The $j$-th alternating power sum
$T_{j,n}(a,d) = \sum_{r=0}^{n-1} (-1)^r (a + r d)^j$ in $\mathbb{C}$. -/
def altPowerSum (j n : ℕ) (a d : ℂ) : ℂ :=
  ∑ r ∈ range n, (-1 : ℂ) ^ r * (a + (r : ℂ) * d) ^ j

/-- Definitional unfolding lemma for `altPowerSum`. -/
theorem altPowerSum_def (j n : ℕ) (a d : ℂ) :
    altPowerSum j n a d = ∑ r ∈ range n, (-1 : ℂ) ^ r * (a + (r : ℂ) * d) ^ j :=
  rfl

@[simp]
theorem altPowerSum_zero (j : ℕ) (a d : ℂ) : altPowerSum j 0 a d = 0 := by
  simp [altPowerSum_def]

@[simp]
theorem altPowerSum_one (j : ℕ) (a d : ℂ) : altPowerSum j 1 a d = a ^ j := by
  simp [altPowerSum_def]

/-- Step recurrence for `altPowerSum` when extending the progression by one term. -/
theorem altPowerSum_succ (j n : ℕ) (a d : ℂ) :
    altPowerSum j (n + 1) a d = altPowerSum j n a d + (-1 : ℂ) ^ n * (a + (n : ℂ) * d) ^ j := by
  simp [altPowerSum_def, sum_range_succ]

/-- Equivalence between 0-indexed `range n` and the paper's 1-indexed `Icc 1 n` representation
$\sum_{r=1}^{n} (-1)^{r-1} (a + (r-1)d)^j$. -/
theorem altPowerSum_eq_sum_Icc (j n : ℕ) (a d : ℂ) :
    altPowerSum j n a d =
      ∑ r ∈ Icc 1 n, (-1 : ℂ) ^ (r - 1) * (a + ((r - 1 : ℕ) : ℂ) * d) ^ j := by
  rw [altPowerSum_def]
  refine sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    rw [mem_Icc]
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro r hr
    rw [mem_Icc] at hr
    refine ⟨r - 1, mem_range.mpr (by omega), by omega⟩
  · intro r _
    simp

/-- Decomposition of an even-length alternating power sum into two non-alternating power sums
with common difference $2d$. -/
theorem altPowerSum_two_mul (j q : ℕ) (a d : ℂ) :
    altPowerSum j (2 * q) a d = powerSum j q a (2 * d) - powerSum j q (a + d) (2 * d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 2 * (q + 1) = (2 * q + 1) + 1 := by ring
    rw [h1, altPowerSum_succ, altPowerSum_succ, ih, powerSum_succ, powerSum_succ]
    have heven : (-1 : ℂ) ^ (2 * q) = 1 := Even.neg_one_pow (even_two_mul q)
    have hodd : (-1 : ℂ) ^ (2 * q + 1) = -1 := Odd.neg_one_pow ⟨q, rfl⟩
    rw [heven, hodd]
    push_cast
    ring

/-- Decomposition of an odd-length alternating power sum into two non-alternating power sums
with common difference $2d$. -/
theorem altPowerSum_two_mul_add_one (j q : ℕ) (a d : ℂ) :
    altPowerSum j (2 * q + 1) a d =
      powerSum j (q + 1) a (2 * d) - powerSum j q (a + d) (2 * d) := by
  rw [altPowerSum_succ, altPowerSum_two_mul, powerSum_succ]
  have heven : (-1 : ℂ) ^ (2 * q) = 1 := Even.neg_one_pow (even_two_mul q)
  rw [heven]
  push_cast
  ring

/-- **Theorem 1** (`main.tex`, lines 191–203, Eq. `(1)`):
For all $n, k \in \mathbb{N}$ and $a, d \in \mathbb{C}$,
$$\sum_{j=0}^{k} \binom{k+1}{j} d^{k+1-j} L_{j,n}(a,d) = (a + n d)^{k+1} - a^{k+1}.$$ -/
theorem sum_choose_mul_pow_mul_powerSum (n k : ℕ) (a d : ℂ) :
    ∑ j ∈ range (k + 1), ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * powerSum j n a d =
      (a + (n : ℂ) * d) ^ (k + 1) - a ^ (k + 1) := by
  have hstep : ∀ r : ℕ,
      (a + ((r + 1 : ℕ) : ℂ) * d) ^ (k + 1) - (a + (r : ℂ) * d) ^ (k + 1) =
        ∑ j ∈ range (k + 1),
          ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * (a + (r : ℂ) * d) ^ j := by
    intro r
    have hshift : a + ((r + 1 : ℕ) : ℂ) * d = (a + (r : ℂ) * d) + d := by
      push_cast
      ring
    rw [hshift, add_pow, sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, add_sub_cancel_right]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have htele :
      ∑ r ∈ range n,
        ((a + ((r + 1 : ℕ) : ℂ) * d) ^ (k + 1) - (a + (r : ℂ) * d) ^ (k + 1)) =
      (a + (n : ℂ) * d) ^ (k + 1) - a ^ (k + 1) := by
    have h := sum_range_sub (fun r : ℕ ↦ (a + (r : ℂ) * d) ^ (k + 1)) n
    simpa using h
  rw [← htele]
  simp_rw [hstep, powerSum_def, mul_sum]
  rw [sum_comm]

/-- The $N \times N$ lower-triangular binomial-difference matrix $A$ of Theorem 2 (`main.tex`,
lines 211–224), with $(i, j)$ entry $\binom{i+1}{j} d^{i+1-j}$ for $j \le i$ and $0$ for
$j > i$. -/
def powerSumMatrix (N : ℕ) (d : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then
      (((i : ℕ) + 1).choose (j : ℕ) : ℂ) * d ^ ((i : ℕ) + 1 - (j : ℕ))
    else 0

/-- Entry-wise formula for `powerSumMatrix`. -/
theorem powerSumMatrix_apply (N : ℕ) (d : ℂ) (i j : Fin N) :
    powerSumMatrix N d i j =
      if (j : ℕ) ≤ (i : ℕ) then
        (((i : ℕ) + 1).choose (j : ℕ) : ℂ) * d ^ ((i : ℕ) + 1 - (j : ℕ))
      else 0 :=
  rfl

/-- The unknown column vector $X = (L_{0,n}(a,d), \dots, L_{N-1,n}(a,d))^T$ of Theorem 2. -/
def powerSumVec (N n : ℕ) (a d : ℂ) : Fin N → ℂ :=
  fun j ↦ powerSum (j : ℕ) n a d

/-- The right-hand side vector $B = ((a+nd)^1 - a^1, \dots, (a+nd)^N - a^N)^T$ of Theorem 2. -/
def powerSumRhs (N n : ℕ) (a d : ℂ) : Fin N → ℂ :=
  fun i ↦ (a + (n : ℂ) * d) ^ ((i : ℕ) + 1) - a ^ ((i : ℕ) + 1)

/-- Entry-wise formula for `powerSumRhs`. -/
theorem powerSumRhs_apply (N n : ℕ) (a d : ℂ) (i : Fin N) :
    powerSumRhs N n a d i = (a + (n : ℂ) * d) ^ ((i : ℕ) + 1) - a ^ ((i : ℕ) + 1) :=
  rfl

/-- **Theorem 2, Part 1** (`main.tex`, lines 205–250):
The power sums satisfy the linear system $A X = B$. -/
theorem powerSumMatrix_mulVec (N n : ℕ) (a d : ℂ) :
    powerSumMatrix N d *ᵥ powerSumVec N n a d = powerSumRhs N n a d := by
  ext i
  simp only [mulVec, dotProduct, powerSumMatrix, of_apply, powerSumVec, powerSumRhs]
  have h1 := sum_choose_mul_pow_mul_powerSum n (i : ℕ) a d
  rw [← h1, ← sum_subset (subset_univ (univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (i : ℕ)))]
  · refine sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hjle : (j : ℕ) ≤ (i : ℕ) := (mem_filter.mp hj).2
      rw [mem_range]
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [mem_range] at hm
      have hm_le : m ≤ (i : ℕ) := by omega
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hm_le⟩, rfl⟩
    · intro j hj
      have hjle : (j : ℕ) ≤ (i : ℕ) := (mem_filter.mp hj).2
      simp [hjle]
  · intro j _ hj
    simp only [mem_filter, mem_univ, true_and, not_le] at hj
    simp [not_le.mpr hj]

/-- The matrix `powerSumMatrix N d` is lower triangular. -/
theorem powerSumMatrix_isLowerTriangular (N : ℕ) (d : ℂ) :
    (powerSumMatrix N d).IsLowerTriangular := by
  intro i j hij
  have hij' : ¬ j ≤ i := not_le.mpr hij
  simp [powerSumMatrix, hij']

/-- **Theorem 2, Part 2** (`main.tex`, line 251):
The determinant of the lower-triangular matrix $A$ is $\det(A) = N! \, d^N$. -/
theorem det_powerSumMatrix (N : ℕ) (d : ℂ) :
    (powerSumMatrix N d).det = (N.factorial : ℂ) * d ^ N := by
  have hfac : ∀ M : ℕ, ∏ i ∈ range M, (i + 1) = M.factorial := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ]
      ring
  rw [det_of_isLowerTriangular _ (powerSumMatrix_isLowerTriangular N d)]
  have hdiag : ∀ i : Fin N, powerSumMatrix N d i i = (((i : ℕ) + 1 : ℕ) : ℂ) * d := by
    intro i
    simp [powerSumMatrix]
  simp_rw [hdiag, prod_mul_distrib, prod_const, card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ((i + 1 : ℕ) : ℂ)) N]
  norm_cast
  rw [hfac N]

/-- For $d \neq 0$, $\det(A) \neq 0$. -/
theorem det_powerSumMatrix_ne_zero (N : ℕ) {d : ℂ} (hd : d ≠ 0) :
    (powerSumMatrix N d).det ≠ 0 := by
  rw [det_powerSumMatrix]
  refine mul_ne_zero ?_ (pow_ne_zero N hd)
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)

/-- **Theorem 2, Part 3** (`main.tex`, line 251):
Cramer's rule gives $X = (\det A)^{-1} \mathrm{cramer}(A, B)$ when $d \neq 0$. -/
theorem powerSumVec_eq_cramer (N n : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    powerSumVec N n a d =
      ((powerSumMatrix N d).det)⁻¹ • (powerSumMatrix N d).cramer (powerSumRhs N n a d) := by
  have hmul :
      powerSumMatrix N d *ᵥ
        (((powerSumMatrix N d).det)⁻¹ • (powerSumMatrix N d).cramer (powerSumRhs N n a d)) =
      powerSumMatrix N d *ᵥ powerSumVec N n a d := by
    rw [mulVec_smul, mulVec_cramer, powerSumMatrix_mulVec,
      smul_smul, inv_mul_cancel₀ (det_powerSumMatrix_ne_zero N hd), one_smul]
  have hdet : IsUnit (powerSumMatrix N d).det :=
    Ne.isUnit (det_powerSumMatrix_ne_zero N hd)
  have hinv := congr_arg ((powerSumMatrix N d)⁻¹ *ᵥ ·) hmul
  simpa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using hinv.symm

/-- Cramer's formula for the top power sum $L_{n-1, k}(a,d)$ in terms of the matrix $M_1$
obtained by replacing the last column of $A$ with $B$ (`main.tex`, line 593). -/
theorem powerSum_eq_det_updateCol_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    powerSum (n - 1) k a d =
      ((powerSumMatrix n d).updateCol ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        (powerSumRhs n k a d)).det / ((n.factorial : ℂ) * d ^ n) := by
  have hc := congr_fun (powerSumVec_eq_cramer n k a hd) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  simp only [powerSumVec, Pi.smul_apply, smul_eq_mul, cramer_apply, det_powerSumMatrix] at hc
  rw [hc, div_eq_inv_mul]

/-- **Counterexample to Theorem 3** (`main.tex`, lines 253–265, Eq. `(2)`):
For $n = 2, k = 0, a = 0, d = 1$ (which satisfy $n, k \in \mathbb{N}$ and $d \neq 0$), the
left-hand side of Eq. `(2)` equals $0$, whereas the right-hand side equals $2$. -/
theorem theorem3_counterexample :
    ∑ j ∈ range (0 + 1),
      (-1 : ℂ) ^ j * ((0 + 1).choose j : ℂ) * (1 : ℂ) ^ (0 + 1 - j) * altPowerSum j 2 0 1 ≠
    (-1 : ℂ) ^ 0 * ((0 + (2 : ℕ) * 1 - 1) ^ (0 + 1) - (0 - 1) ^ (0 + 1)) := by
  simp [altPowerSum_def, sum_range_succ]

/-- **Repaired Theorem 3** (Wiener's alternating telescoping recurrence; cf. `main.tex`, Eq. `(2)`):
For all $n \ge 1$, $k \in \mathbb{N}$, and $a, d \in \mathbb{C}$,
$$\sum_{j=0}^{k} (-1)^j \binom{k+1}{j} d^{k+1-j} T_{j,n}(a,d)
  = (-1)^k \left[ 2 T_{k+1,n}(a,d) - (-1)^{n-1} (a + n d - d)^{k+1} - (a - d)^{k+1} \right].$$ -/
theorem sum_choose_mul_pow_mul_altPowerSum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a d : ℂ) :
    ∑ j ∈ range (k + 1),
      (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * altPowerSum j n a d =
    (-1 : ℂ) ^ k *
      (2 * altPowerSum (k + 1) n a d -
        (-1 : ℂ) ^ (n - 1) * (a + (n : ℂ) * d - d) ^ (k + 1) - (a - d) ^ (k + 1)) := by
  have hterm : ∀ r : ℕ,
      (a + (r : ℂ) * d) ^ (k + 1) + (a + (r : ℂ) * d - d) ^ (k + 1) =
        2 * (a + (r : ℂ) * d) ^ (k + 1) +
          (-1 : ℂ) ^ (k + 1) *
            ∑ j ∈ range (k + 1),
              (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) *
                (a + (r : ℂ) * d) ^ j := by
    intro r
    have hbin : (a + (r : ℂ) * d - d) ^ (k + 1) =
        ∑ j ∈ range (k + 1 + 1),
          (a + (r : ℂ) * d) ^ j * (-d) ^ (k + 1 - j) * ((k + 1).choose j : ℂ) := by
      have hsub : a + (r : ℂ) * d - d = (a + (r : ℂ) * d) + (-d) := sub_eq_add_neg _ _
      rw [hsub, add_pow]
    rw [hbin, sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one]
    have hsum :
        ∑ j ∈ range (k + 1),
          (a + (r : ℂ) * d) ^ j * (-d) ^ (k + 1 - j) * ((k + 1).choose j : ℂ) =
        (-1 : ℂ) ^ (k + 1) *
          ∑ j ∈ range (k + 1),
            (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) *
              (a + (r : ℂ) * d) ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k + 1 := Nat.le_of_lt (mem_range.mp hj)
      rw [neg_pow, ← mul_assoc, ← mul_assoc]
      have hsign : (-1 : ℂ) ^ (k + 1 - j) = (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ j := by
        have h1 : (-1 : ℂ) ^ (k + 1 - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hjle]
        have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow (even_two_mul j)
        calc
          (-1 : ℂ) ^ (k + 1 - j) = (-1 : ℂ) ^ (k + 1 - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by
            rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (k + 1 - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
          _ = (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ j := by rw [h1]
      rw [hsign]
      ring
    rw [hsum]
    ring
  have htele :
      ∑ r ∈ range n,
        (-1 : ℂ) ^ r * ((a + (r : ℂ) * d) ^ (k + 1) + (a + (r : ℂ) * d - d) ^ (k + 1)) =
      (-1 : ℂ) ^ (n - 1) * (a + (n : ℂ) * d - d) ^ (k + 1) + (a - d) ^ (k + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have h0 :
        (-1 : ℂ) ^ 0 * ((a + (0 : ℕ) * d) ^ (k + 1) + (a + (0 : ℕ) * d - d) ^ (k + 1)) =
          (a - d) ^ (k + 1) + a ^ (k + 1) := by
      simp [add_comm]
    rw [sum_range_succ', h0]
    have hrest :
        ∑ r ∈ range m,
          (-1 : ℂ) ^ (r + 1) *
            ((a + ((r + 1 : ℕ) : ℂ) * d) ^ (k + 1) + (a + ((r + 1 : ℕ) : ℂ) * d - d) ^ (k + 1)) =
        (-1 : ℂ) ^ m * (a + (m : ℂ) * d) ^ (k + 1) - a ^ (k + 1) := by
      have hsub : ∀ r ∈ range m,
          (-1 : ℂ) ^ (r + 1) *
            ((a + ((r + 1 : ℕ) : ℂ) * d) ^ (k + 1) + (a + ((r + 1 : ℕ) : ℂ) * d - d) ^ (k + 1)) =
          (-1 : ℂ) ^ (r + 1) * (a + ((r + 1 : ℕ) : ℂ) * d) ^ (k + 1) -
            (-1 : ℂ) ^ r * (a + (r : ℂ) * d) ^ (k + 1) := by
        intro r _
        have hcast : a + ((r + 1 : ℕ) : ℂ) * d - d = a + (r : ℂ) * d := by
          push_cast
          ring
        rw [hcast, pow_succ]
        ring
      rw [sum_congr rfl hsub,
        sum_range_sub (fun r : ℕ ↦ (-1 : ℂ) ^ r * (a + (r : ℂ) * d) ^ (k + 1))]
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    rw [hrest, Nat.succ_sub_one]
    have hend : a + ((m + 1 : ℕ) : ℂ) * d - d = a + (m : ℂ) * d := by
      push_cast
      ring
    rw [hend]
    ring
  have hexpand :
      ∑ r ∈ range n,
        (-1 : ℂ) ^ r * ((a + (r : ℂ) * d) ^ (k + 1) + (a + (r : ℂ) * d - d) ^ (k + 1)) =
      2 * altPowerSum (k + 1) n a d +
        (-1 : ℂ) ^ (k + 1) *
          ∑ j ∈ range (k + 1),
            (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * altPowerSum j n a d := by
    simp_rw [hterm, mul_add, sum_add_distrib, ← mul_assoc]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [altPowerSum_def, mul_sum]
      refine sum_congr rfl fun r _ ↦ by ring
    · simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [altPowerSum_def, mul_sum, mul_sum]
      refine sum_congr rfl fun r _ ↦ by ring
  rw [hexpand] at htele
  have hsignk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul]
    rw [Even.neg_one_pow (even_two_mul k)]
    ring
  calc
    ∑ j ∈ range (k + 1),
        (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * altPowerSum j n a d
      = -((-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ (k + 1) *
            ∑ j ∈ range (k + 1),
              (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * altPowerSum j n a d)) := by
        rw [← mul_assoc, hsignk]
        ring
    _ = -((-1 : ℂ) ^ k *
          ((-1 : ℂ) ^ (n - 1) * (a + (n : ℂ) * d - d) ^ (k + 1) + (a - d) ^ (k + 1) -
            2 * altPowerSum (k + 1) n a d)) := by
        have hsub :
            (-1 : ℂ) ^ (k + 1) *
              ∑ j ∈ range (k + 1),
                (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * d ^ (k + 1 - j) * altPowerSum j n a d =
            (-1 : ℂ) ^ (n - 1) * (a + (n : ℂ) * d - d) ^ (k + 1) + (a - d) ^ (k + 1) -
              2 * altPowerSum (k + 1) n a d :=
          eq_sub_of_add_eq' htele
        rw [hsub]
    _ = (-1 : ℂ) ^ k *
          (2 * altPowerSum (k + 1) n a d -
            (-1 : ℂ) ^ (n - 1) * (a + (n : ℂ) * d - d) ^ (k + 1) - (a - d) ^ (k + 1)) := by
        ring

end Papers.arxiv_1811_10860
