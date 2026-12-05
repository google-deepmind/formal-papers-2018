module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Partial Sums of the Stern–Brocot Sequence

Formalization of the Stern–Brocot (Stern diatomic) sequence $s_k$ (`sternBrocotSeq`, OEIS A002487),
its partial sums $\sigma_k = \sum_{0 \le i \le k} s_i$ (`sternBrocotPartialSum`, OEIS A174868), and
the paired-term recurrence derivations from Michael J. Collins and David Wilson, *Equivalence of
OEIS A007729 and A174868* (`EquivSeq.tex`, `arXiv:1812.11174v1`).

## Main declarations

- **Stern–Brocot sequence (`Papers.arxiv_1812_11174`)**: `sternBrocotSeq`, `sternBrocotSeq_zero`,
  `sternBrocotSeq_one`, `sternBrocotSeq_two_mul`, `sternBrocotSeq_two_mul_add_one`,
  `sternBrocotSeq_two`, `sternBrocotSeq_three`, `sternBrocotSeq_pos`.
- **Partial sums**: `sternBrocotPartialSum`, `sternBrocotPartialSum_def`,
  `sternBrocotPartialSum_eq_sum_range`, `sternBrocotPartialSum_zero`, `sternBrocotPartialSum_one`,
  `sternBrocotPartialSum_succ`, `sternBrocotPartialSum_pos`, `sternBrocotPartialSum_strictMono`,
  `sternBrocotPartialSum_mono`.
- **Even-index paired terms and recurrence**: `sternBrocotEvenPair`, `sternBrocotEvenPair_def`,
  `sternBrocotEvenPair_eq`, `sternBrocotEvenPair_succ`,
  `sternBrocotPartialSum_two_mul_eq_sum_evenPair`, `sum_sternBrocotEvenPair_eq`,
  `sternBrocotPartialSum_two_mul`, `sternBrocotPartialSum_two_mul_succ`.
- **Odd-index paired terms and recurrence**: `sternBrocotOddPair`, `sternBrocotOddPair_def`,
  `sternBrocotOddPair_eq`, `sternBrocotPartialSum_two_mul_add_one_eq_sum_oddPair`,
  `sum_sternBrocotOddPair_eq`, `sternBrocotPartialSum_two_mul_add_one`.

## Implementation notes

- The Stern–Brocot sequence $s_k$ (`EquivSeq.tex`, lines 50–54, Equation (5)) is defined directly
  by strong recursion via $s_0 = 0$, $s_1 = 1$, $s_{2k} = s_k$, and $s_{2k+1} = s_k + s_{k+1}$.
- In `EquivSeq.tex` (line 55), $\sigma_k = \sum_{0 \le i \le k} s_k$ has a typographical summand
  subscript $s_k$ for the bound index $i$, meaning $\sigma_k = \sum_{0 \le i \le k} s_i$.
- Recurrences referencing $j - 1$ or $k - 1$ (`EquivSeq.tex`, lines 55–58) carry the explicit
  positive-index guard `1 ≤ j` or `1 ≤ k` on `ℕ`, alongside shifted-index (`j + 1`, `k + 1`)
  versions.

## Source correspondence

Corresponds to `EquivSeq.tex` (`lines 50–62`):
- `lines 50–55`: `sternBrocotSeq`, `sternBrocotSeq_zero`, `sternBrocotSeq_one`,
  `sternBrocotSeq_two_mul`, `sternBrocotSeq_two_mul_add_one`, `sternBrocotPartialSum`,
  `sternBrocotPartialSum_zero`, `sternBrocotPartialSum_one`, `sternBrocotPartialSum_succ`.
- `lines 55–58`: `sternBrocotEvenPair`, `sternBrocotEvenPair_eq`, `sternBrocotEvenPair_succ`,
  `sternBrocotPartialSum_two_mul_eq_sum_evenPair`, `sum_sternBrocotEvenPair_eq`,
  `sternBrocotPartialSum_two_mul`, `sternBrocotPartialSum_two_mul_succ`.
- `lines 59–62`: `sternBrocotOddPair`, `sternBrocotOddPair_eq`,
  `sternBrocotPartialSum_two_mul_add_one_eq_sum_oddPair`, `sum_sternBrocotOddPair_eq`,
  `sternBrocotPartialSum_two_mul_add_one`.
-/

public section

namespace Papers.arxiv_1812_11174

/-! ### The Stern–Brocot Sequence `s_k` (`EquivSeq.tex`, Equation (5)) -/

/-- The Stern–Brocot (Stern diatomic) sequence `s_k` (OEIS A002487, also known as Dijkstra's `fusc`
function), defined recursively by `s_0 = 0`, `s_1 = 1`, `s_{2k} = s_k`, and
`s_{2k+1} = s_k + s_{k+1}`. -/
@[expose] def sternBrocotSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      sternBrocotSeq ((n + 2) / 2)
    else
      sternBrocotSeq ((n + 2) / 2) + sternBrocotSeq ((n + 2) / 2 + 1)
termination_by n => n

/-- Initial value `s_0 = 0`. -/
@[simp, grind =]
theorem sternBrocotSeq_zero : sternBrocotSeq 0 = 0 := by
  simp [sternBrocotSeq]

/-- Initial value `s_1 = 1`. -/
@[simp, grind =]
theorem sternBrocotSeq_one : sternBrocotSeq 1 = 1 := by
  simp [sternBrocotSeq]

/-- Even-index recurrence `s_{2k} = s_k` for all `k : ℕ`. -/
@[simp, grind =]
theorem sternBrocotSeq_two_mul (k : ℕ) : sternBrocotSeq (2 * k) = sternBrocotSeq k := by
  cases k with
  | zero => simp
  | succ m =>
    have h2 : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [h2, sternBrocotSeq]
    have hmod : (2 * m + 2) % 2 = 0 := by omega
    have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
    simp [hmod, hdiv]

/-- Odd-index recurrence `s_{2k+1} = s_k + s_{k+1}` for all `k : ℕ`. -/
@[simp, grind =]
theorem sternBrocotSeq_two_mul_add_one (k : ℕ) :
    sternBrocotSeq (2 * k + 1) = sternBrocotSeq k + sternBrocotSeq (k + 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2, sternBrocotSeq]
    have hdiv : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    simp [hdiv]

/-- Small value `s_2 = 1`. -/
@[simp, grind =]
theorem sternBrocotSeq_two : sternBrocotSeq 2 = 1 := by
  simpa using sternBrocotSeq_two_mul 1

/-- Small value `s_3 = 2`. -/
@[simp, grind =]
theorem sternBrocotSeq_three : sternBrocotSeq 3 = 2 := by
  simpa using sternBrocotSeq_two_mul_add_one 1

/-- Positivity of the Stern–Brocot sequence: `0 < s_n` for every `n ≥ 1`. -/
theorem sternBrocotSeq_pos {n : ℕ} (hn : 0 < n) : 0 < sternBrocotSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hne : n = 2 * (n / 2) := by omega
      rw [hne, sternBrocotSeq_two_mul]
      exact ih (n / 2) (by omega) (by omega)
    · have hne : n = 2 * (n / 2) + 1 := by omega
      rw [hne, sternBrocotSeq_two_mul_add_one]
      rcases hm : n / 2 with _ | m
      · simp
      · have hpos : 0 < sternBrocotSeq (m + 1) := ih (m + 1) (by omega) (by omega)
        omega

/-! ### Partial Sums `\sigma_k` of the Stern–Brocot Sequence -/

private theorem Iic_eq_range_succ (k : ℕ) : Finset.Iic k = Finset.range (k + 1) := by
  ext i; simp

/-- The partial sum `\sigma_k = \sum_{i \le k} s_i` of the Stern–Brocot (Stern diatomic) sequence
(OEIS A174868). -/
@[expose] def sternBrocotPartialSum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Iic k, sternBrocotSeq i

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sternBrocotPartialSum`. -/
theorem sternBrocotPartialSum_def (k : ℕ) :
    sternBrocotPartialSum k = ∑ i ∈ Finset.Iic k, sternBrocotSeq i := rfl

/-- Expression of `sternBrocotPartialSum k` as a sum over `Finset.range (k + 1)`. -/
theorem sternBrocotPartialSum_eq_sum_range (k : ℕ) :
    sternBrocotPartialSum k = ∑ i ∈ Finset.range (k + 1), sternBrocotSeq i := by
  rw [sternBrocotPartialSum_def, Iic_eq_range_succ]

/-- Initial value `\sigma_0 = 0`. -/
@[simp, grind =]
theorem sternBrocotPartialSum_zero : sternBrocotPartialSum 0 = 0 := by
  simp [sternBrocotPartialSum_eq_sum_range]

/-- Step identity `\sigma_{k+1} = \sigma_k + s_{k+1}`. -/
theorem sternBrocotPartialSum_succ (k : ℕ) :
    sternBrocotPartialSum (k + 1) = sternBrocotPartialSum k + sternBrocotSeq (k + 1) := by
  rw [sternBrocotPartialSum_eq_sum_range, sternBrocotPartialSum_eq_sum_range,
    Finset.sum_range_succ]

/-- Initial value `\sigma_1 = 1`. -/
@[simp, grind =]
theorem sternBrocotPartialSum_one : sternBrocotPartialSum 1 = 1 := by
  rw [sternBrocotPartialSum_succ, sternBrocotPartialSum_zero, zero_add, sternBrocotSeq_one]

/-- Strict monotonicity of `sternBrocotPartialSum`: since `s_n > 0` for `n ≥ 1`, `\sigma` is
strictly increasing on `ℕ`. -/
theorem sternBrocotPartialSum_strictMono : StrictMono sternBrocotPartialSum := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [sternBrocotPartialSum_succ]
  exact Nat.lt_add_of_pos_right (sternBrocotSeq_pos (Nat.succ_pos k))

/-- Monotonicity of `sternBrocotPartialSum`. -/
theorem sternBrocotPartialSum_mono : Monotone sternBrocotPartialSum :=
  sternBrocotPartialSum_strictMono.monotone

/-- Positivity `\sigma_k > 0` for all `k ≥ 1`. -/
theorem sternBrocotPartialSum_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sternBrocotPartialSum k :=
  lt_of_lt_of_le (by simp) (sternBrocotPartialSum_mono hk)

/-! ### Even-Index Paired Sum `\ell_j = s_{2j-1} + s_{2j}` and Recurrence -/

/-- Even-index adjacent pair sum `\ell_j = s_{2j-1} + s_{2j}` of the Stern–Brocot sequence. -/
@[expose] def sternBrocotEvenPair (j : ℕ) : ℕ :=
  sternBrocotSeq (2 * j - 1) + sternBrocotSeq (2 * j)

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sternBrocotEvenPair`. -/
theorem sternBrocotEvenPair_def (j : ℕ) :
    sternBrocotEvenPair j = sternBrocotSeq (2 * j - 1) + sternBrocotSeq (2 * j) := rfl

/-- For `j ≥ 1`, `\ell_j = 2 s_j + s_{j-1}`. -/
theorem sternBrocotEvenPair_eq {j : ℕ} (hj : 1 ≤ j) :
    sternBrocotEvenPair j = 2 * sternBrocotSeq j + sternBrocotSeq (j - 1) := by
  rw [sternBrocotEvenPair_def]
  have hidx : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : j - 1 + 1 = j := by omega
  rw [hidx, sternBrocotSeq_two_mul_add_one, hsucc, sternBrocotSeq_two_mul]
  ring

@[simp, grind =]
theorem sternBrocotEvenPair_succ (j : ℕ) :
    sternBrocotEvenPair (j + 1) = 2 * sternBrocotSeq (j + 1) + sternBrocotSeq j :=
  sternBrocotEvenPair_eq (Nat.le_add_left 1 j)

/-- Decomposition `\sigma_{2k} = \sum_{1 \le j \le k} \ell_j` for all `k : ℕ`. -/
theorem sternBrocotPartialSum_two_mul_eq_sum_evenPair (k : ℕ) :
    sternBrocotPartialSum (2 * k) = ∑ j ∈ Finset.Icc 1 k, sternBrocotEvenPair j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, sternBrocotPartialSum_succ, sternBrocotPartialSum_succ, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), sternBrocotEvenPair_def]
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hmul : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
    rw [hsub, hmul, add_assoc]

/-- Evaluation `\sum_{1 \le j \le k} \ell_j = 2 \sigma_k + \sigma_{k-1}` for `k ≥ 1`. -/
theorem sum_sternBrocotEvenPair_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, sternBrocotEvenPair j =
      2 * sternBrocotPartialSum k + sternBrocotPartialSum (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih hm1, sternBrocotEvenPair_succ,
      Nat.add_sub_cancel, Nat.add_sub_cancel, sternBrocotPartialSum_succ (m + 1),
      sternBrocotPartialSum_succ m]
    ring

/-- Even-index recurrence `\sigma_{2k} = 2 \sigma_k + \sigma_{k-1}` for `k ≥ 1`. -/
theorem sternBrocotPartialSum_two_mul {k : ℕ} (hk : 1 ≤ k) :
    sternBrocotPartialSum (2 * k) =
      2 * sternBrocotPartialSum k + sternBrocotPartialSum (k - 1) :=
  (sternBrocotPartialSum_two_mul_eq_sum_evenPair k).trans (sum_sternBrocotEvenPair_eq hk)

/-- Shifted even-index recurrence `\sigma_{2(k+1)} = 2 \sigma_{k+1} + \sigma_k` for all `k : ℕ`. -/
theorem sternBrocotPartialSum_two_mul_succ (k : ℕ) :
    sternBrocotPartialSum (2 * (k + 1)) =
      2 * sternBrocotPartialSum (k + 1) + sternBrocotPartialSum k :=
  sternBrocotPartialSum_two_mul (Nat.le_add_left 1 k)

/-! ### Odd-Index Paired Sum `\ell'_j = s_{2j} + s_{2j+1}` and Recurrence -/

/-- Odd-index adjacent pair sum `\ell'_j = s_{2j} + s_{2j+1}` of the Stern–Brocot sequence. -/
@[expose] def sternBrocotOddPair (j : ℕ) : ℕ :=
  sternBrocotSeq (2 * j) + sternBrocotSeq (2 * j + 1)

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sternBrocotOddPair`. -/
theorem sternBrocotOddPair_def (j : ℕ) :
    sternBrocotOddPair j = sternBrocotSeq (2 * j) + sternBrocotSeq (2 * j + 1) := rfl

/-- For every `j : ℕ`, `\ell'_j = 2 s_j + s_{j+1}`. -/
@[simp, grind =]
theorem sternBrocotOddPair_eq (j : ℕ) :
    sternBrocotOddPair j = 2 * sternBrocotSeq j + sternBrocotSeq (j + 1) := by
  rw [sternBrocotOddPair_def, sternBrocotSeq_two_mul, sternBrocotSeq_two_mul_add_one]
  ring

/-- Decomposition `\sigma_{2k+1} = \sum_{0 \le j \le k} \ell'_j` for all `k : ℕ`. -/
theorem sternBrocotPartialSum_two_mul_add_one_eq_sum_oddPair (k : ℕ) :
    sternBrocotPartialSum (2 * k + 1) = ∑ j ∈ Finset.Iic k, sternBrocotOddPair j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by ring
    have h2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
    rw [hidx, sternBrocotPartialSum_succ, sternBrocotPartialSum_succ, h2, ih,
      Iic_eq_range_succ (k + 1), Finset.sum_range_succ, ← Iic_eq_range_succ k,
      sternBrocotOddPair_eq, sternBrocotSeq_two_mul, sternBrocotSeq_two_mul_add_one]
    ring

/-- Evaluation `\sum_{0 \le j \le k} \ell'_j = 2 \sigma_k + \sigma_{k+1}` for all `k : ℕ`. -/
theorem sum_sternBrocotOddPair_eq (k : ℕ) :
    ∑ j ∈ Finset.Iic k, sternBrocotOddPair j =
      2 * sternBrocotPartialSum k + sternBrocotPartialSum (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Iic_eq_range_succ (k + 1), Finset.sum_range_succ, ← Iic_eq_range_succ k, ih,
      sternBrocotOddPair_eq, sternBrocotPartialSum_succ (k + 1), sternBrocotPartialSum_succ k]
    ring

/-- Odd-index recurrence `\sigma_{2k+1} = 2 \sigma_k + \sigma_{k+1}` for all `k : ℕ`. -/
theorem sternBrocotPartialSum_two_mul_add_one (k : ℕ) :
    sternBrocotPartialSum (2 * k + 1) =
      2 * sternBrocotPartialSum k + sternBrocotPartialSum (k + 1) :=
  (sternBrocotPartialSum_two_mul_add_one_eq_sum_oddPair k).trans (sum_sternBrocotOddPair_eq k)

end Papers.arxiv_1812_11174
