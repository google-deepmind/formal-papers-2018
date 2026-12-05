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

public import Papers.arxiv_1811_10860.Preliminaries
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Gaussian Elimination, Recurrence, and Bernoulli Expansion

This module formalizes the matrix row-reduction procedure and Theorems 4 and 5 of
Dagnachew Jenber Negash, *An Explicit Identity to Solve Sums of Powers of Complex Functions*
(`arXiv:1811.10860v1`):

- `baseS` ($S^0_r = S_r$) and `iteratedS` ($S^{(p)}_r$);
- `elimEntry` and `elimMatrix`: explicit sequence of upper-zeroed matrices $M_1, M_2, \dots,
  M_{n+1}$ (`main.tex`, lines 279–535) and determinant reduction
  $\det(M_1) = (n - 1)! \, d^{n-1} S^{(n-3)}_n$ (`det_cramerMatrix_eq`);
- Theorem 4 (`iteratedS_recurrence`, Eq. `(3)`): recurrence relation for $S^{k-2}_n$;
- Theorem 5 (`iteratedS_diag_zero`, `iteratedS_diag_one`, `theorem5_counterexample`, and
  `iteratedS_eq_sum_bernoulli`, Eq. `(4)`): proof of the $m \in \{0, 1\}$ cases, explicit
  counterexample for $m = 2$ ($n = 5$), and the sharp Bernoulli expansion
  $S^{(n-3)}_n = \sum_{i=0}^{n-3} \binom{n}{i} B_i d^i S_{n-i}$.

## Formalization Notes

- Theorem 4 (`main.tex`, line 270) prints $k = 2, 3, 4, \dots$ in the statement (where $k = 2$
  refers to $S^{-1}_2$), whereas the proof (`main.tex`, line 527) states $k = 3, 4, 5, \dots$.
- Theorem 5 (`main.tex`, lines 537–541, Eq. `(4)`) holds for $m \in \{0, 1\}$ ($n \ge 4$) but fails
  for $m \ge 2$ ($n \ge 5$) because line 544 expands $S^{n-4}_n$ using $-(n/2) d S^{n-5}_{n-1} +
  S^{n-5}_n$ instead of Eq. `(3)` at index $k = n - 2$. `theorem5_counterexample` exhibits the
  failure at $n = 5, m = 2, k = 1, a = 1, d = 1$, and `iteratedS_eq_sum_bernoulli` proves the
  sharp Bernoulli formula.
-/

@[expose] public section

namespace Papers.arxiv_1811_10860

open Finset Matrix

/-- The initial eliminated sequence $S^0_r = S_r$ (`main.tex`, line 275):
$$S_r = \left(\frac{r}{2} - 1\right) k d^r - \frac{r}{2} d^{r-2} ((a + kd)^2 - a^2)
  + (a + kd)^r - a^r.$$ -/
noncomputable def baseS (r : ℕ) (a d : ℂ) (k : ℕ) : ℂ :=
  ((r : ℂ) / 2 - 1) * (k : ℂ) * d ^ r -
    ((r : ℂ) / 2) * d ^ (r - 2) * ((a + (k : ℂ) * d) ^ 2 - a ^ 2) +
    (a + (k : ℂ) * d) ^ r - a ^ r

/-- Definitional unfolding lemma for `baseS`. -/
theorem baseS_def (r : ℕ) (a d : ℂ) (k : ℕ) :
    baseS r a d k =
      ((r : ℂ) / 2 - 1) * (k : ℂ) * d ^ r -
        ((r : ℂ) / 2) * d ^ (r - 2) * ((a + (k : ℂ) * d) ^ 2 - a ^ 2) +
        (a + (k : ℂ) * d) ^ r - a ^ r :=
  rfl

/-- The iterated row-elimination sequence $S^{(p)}_r$ (`main.tex`, lines 272 and 406–491),
defined by $S^{(0)}_r = S_r$ and
$$S^{(p+1)}_r = -\binom{r}{p+2} \frac{1}{p+3} d^{r - (p+3)} S^{(p)}_{p+3} + S^{(p)}_r.$$ -/
noncomputable def iteratedS : ℕ → ℕ → ℂ → ℂ → ℕ → ℂ
  | 0, r, a, d, k => baseS r a d k
  | p + 1, r, a, d, k =>
    -((r.choose (p + 2) : ℂ) * (1 / ((p + 3 : ℕ) : ℂ)) * d ^ (r - (p + 3))) *
      iteratedS p (p + 3) a d k + iteratedS p r a d k

@[simp]
theorem iteratedS_zero (r : ℕ) (a d : ℂ) (k : ℕ) :
    iteratedS 0 r a d k = baseS r a d k :=
  rfl

theorem iteratedS_succ (p r : ℕ) (a d : ℂ) (k : ℕ) :
    iteratedS (p + 1) r a d k =
      -((r.choose (p + 2) : ℂ) * (1 / ((p + 3 : ℕ) : ℂ)) * d ^ (r - (p + 3))) *
        iteratedS p (p + 3) a d k + iteratedS p r a d k :=
  rfl

/-- Last-column entry in 0-indexed row $i$ after $s$ Gaussian elimination steps on $M_1$
(`main.tex`, lines 279–525). -/
noncomputable def elimEntry : ℕ → ℕ → ℂ → ℂ → ℕ → ℂ
  | 0, i, a, d, k => (a + (k : ℂ) * d) ^ (i + 1) - a ^ (i + 1)
  | s + 1, i, a, d, k =>
    if s < i then
      -(((i + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (i - s)) *
        elimEntry s s a d k + elimEntry s i a d k
    else
      elimEntry s i a d k

@[simp]
theorem elimEntry_zero (i : ℕ) (a d : ℂ) (k : ℕ) :
    elimEntry 0 i a d k = (a + (k : ℂ) * d) ^ (i + 1) - a ^ (i + 1) :=
  rfl

theorem elimEntry_succ_of_lt {s i : ℕ} (hsi : s < i) (a d : ℂ) (k : ℕ) :
    elimEntry (s + 1) i a d k =
      -(((i + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (i - s)) *
        elimEntry s s a d k + elimEntry s i a d k := by
  simp [elimEntry, hsi]

theorem elimEntry_succ_of_le {s i : ℕ} (his : i ≤ s) (a d : ℂ) (k : ℕ) :
    elimEntry (s + 1) i a d k = elimEntry s i a d k := by
  simp [elimEntry, not_lt.mpr his]

/-- After two Gaussian elimination steps ($s = 2$), row $i \ge 2$ carries $S_{i+1} = S^0_{i+1}$
(`main.tex`, lines 337–367). -/
theorem elimEntry_two_eq_baseS {i : ℕ} (hi : 2 ≤ i) (a d : ℂ) (k : ℕ) :
    elimEntry 2 i a d k = baseS (i + 1) a d k := by
  have hi0 : 0 < i := by omega
  have hi1 : 1 < i := by omega
  have h01 : 0 < (1 : ℕ) := by omega
  rw [elimEntry_succ_of_lt hi1, elimEntry_succ_of_lt h01, elimEntry_succ_of_lt hi0,
    elimEntry_zero, elimEntry_zero, elimEntry_zero]
  have hcho1 : ((i + 1).choose 1 : ℂ) = ((i + 1 : ℕ) : ℂ) := by
    simp
  have hcho0 : ((i + 1).choose 0 : ℂ) = 1 := by simp
  have hcho20 : ((2 : ℕ).choose 0 : ℂ) = 1 := by simp
  rw [hcho1, hcho0, hcho20]
  have hpow1 : d ^ (i - 1) * d ^ (1 - 0) = d ^ i := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : d ^ (i - 0) = d ^ i := by simp
  rw [hpow2]
  have hj1 : (a + (k : ℂ) * d) ^ (0 + 1) - a ^ (0 + 1) = (k : ℂ) * d := by ring
  rw [hj1]
  have hp1 : d ^ (i - 1) * d ^ (1 - 0) * ((k : ℂ) * d) = (k : ℂ) * d ^ (i + 1) := by
    rw [hpow1, pow_succ]
    ring
  have hp2 : d ^ i * ((k : ℂ) * d) = (k : ℂ) * d ^ (i + 1) := by
    rw [pow_succ]
    ring
  have hsub : i + 1 - 2 = i - 1 := by omega
  rw [baseS_def, hsub]
  calc
    -(((i + 1 : ℕ) : ℂ) * (1 / ((1 + 1 : ℕ) : ℂ)) * d ^ (i - 1)) *
        (-(1 * (1 / ((0 + 1 : ℕ) : ℂ)) * d ^ (1 - 0)) * ((k : ℂ) * d) +
          ((a + (k : ℂ) * d) ^ (1 + 1) - a ^ (1 + 1))) +
      (-(1 * (1 / ((0 + 1 : ℕ) : ℂ)) * d ^ i) * ((k : ℂ) * d) +
        ((a + (k : ℂ) * d) ^ (i + 1) - a ^ (i + 1)))
      = ((i + 1 : ℕ) : ℂ) * (1 / 2) * (d ^ (i - 1) * d ^ (1 - 0) * ((k : ℂ) * d)) -
          ((i + 1 : ℕ) : ℂ) / 2 * d ^ (i - 1) * ((a + (k : ℂ) * d) ^ 2 - a ^ 2) -
          d ^ i * ((k : ℂ) * d) + (a + (k : ℂ) * d) ^ (i + 1) - a ^ (i + 1) := by
        norm_num
        ring
    _ = (((i + 1 : ℕ) : ℂ) / 2 - 1) * (k : ℂ) * d ^ (i + 1) -
          ((i + 1 : ℕ) : ℂ) / 2 * d ^ (i - 1) * ((a + (k : ℂ) * d) ^ 2 - a ^ 2) +
          (a + (k : ℂ) * d) ^ (i + 1) - a ^ (i + 1) := by
        rw [hp1, hp2]
        ring

/-- For all $p \in \mathbb{N}$ and $i \ge p + 2$, `elimEntry (p + 2) i` coincides with
`iteratedS p (i + 1)`. -/
theorem elimEntry_add_two_eq_iteratedS (p : ℕ) {i : ℕ} (hi : p + 2 ≤ i) (a d : ℂ) (k : ℕ) :
    elimEntry (p + 2) i a d k = iteratedS p (i + 1) a d k := by
  induction p generalizing i with
  | zero =>
    exact elimEntry_two_eq_baseS hi a d k
  | succ p ih =>
    have hlt : p + 2 < i := by omega
    have hdiag : p + 2 ≤ p + 2 := le_rfl
    have hrow : p + 2 ≤ i := le_of_lt hlt
    rw [show p + 1 + 2 = (p + 2) + 1 by omega, elimEntry_succ_of_lt hlt,
      ih hdiag, ih hrow, iteratedS_succ]
    have hsub : i + 1 - (p + 3) = i - (p + 2) := by omega
    rw [hsub]

/-- The $n \times n$ matrix $M^{(s)}$ after $s$ Gaussian elimination steps (`main.tex`,
lines 281–525): the first $s$ columns are diagonalized, columns $s, \dots, n-2$ retain their
lower-triangular binomial entries, and column $n-1$ holds `elimEntry s i a d k`. -/
noncomputable def elimMatrix (n s : ℕ) (a d : ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = n - 1 then elimEntry s (i : ℕ) a d k
    else if (j : ℕ) < s then
      if i = j then (((i : ℕ) + 1 : ℕ) : ℂ) * d else 0
    else if (j : ℕ) ≤ (i : ℕ) then
      (((i : ℕ) + 1).choose (j : ℕ) : ℂ) * d ^ ((i : ℕ) + 1 - (j : ℕ))
    else 0

/-- At $s = 0$, `elimMatrix n 0 a d k` is the Cramer matrix $M_1$ obtained by replacing the last
column of `powerSumMatrix n d` with `powerSumRhs n k a d`. -/
theorem elimMatrix_zero {n : ℕ} (hn : 1 ≤ n) (a d : ℂ) (k : ℕ) :
    elimMatrix n 0 a d k =
      (powerSumMatrix n d).updateCol ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (powerSumRhs n k a d) := by
  ext i j
  simp only [elimMatrix, of_apply, updateCol_apply, powerSumMatrix_apply, powerSumRhs_apply,
    elimEntry_zero]
  by_cases hj : (j : ℕ) = n - 1
  · have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hj
    simp [hjeq]
  · have hjne : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun h ↦ hj (congr_arg Fin.val h)
    simp [hj, hjne]

/-- At $s = n - 1$, `elimMatrix n (n - 1) a d k` is upper triangular with diagonal entries
$1 \cdot d, 2 \cdot d, \dots, (n - 1) \cdot d, \text{elimEntry}(n - 1, n - 1)$. -/
theorem elimMatrix_sub_one_isUpperTriangular {n : ℕ} (hn : 1 ≤ n) (a d : ℂ) (k : ℕ) :
    (elimMatrix n (n - 1) a d k).IsUpperTriangular := by
  have _ := hn
  intro i j hij
  have hlt : (j : ℕ) < (i : ℕ) := hij
  have hjne : (j : ℕ) ≠ n - 1 := by
    intro h
    rw [h] at hlt
    exact not_lt_of_ge (Nat.le_pred_of_lt i.isLt) hlt
  have hjs : (j : ℕ) < n - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt) hjne
  have hijne : i ≠ j := ne_of_gt hij
  simp [elimMatrix, hjne, hjs, hijne]

/-- Determinant of the reduced matrix `elimMatrix n (n - 1) a d k` (`main.tex`, line 533). -/
theorem det_elimMatrix_sub_one {n : ℕ} (hn : 1 ≤ n) (a d : ℂ) (k : ℕ) :
    (elimMatrix n (n - 1) a d k).det =
      ((n - 1).factorial : ℂ) * d ^ (n - 1) * elimEntry (n - 1) (n - 1) a d k := by
  rw [det_of_isUpperTriangular (elimMatrix_sub_one_isUpperTriangular hn a d k)]
  have hlast : ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ (univ : Finset (Fin n)) := mem_univ _
  rw [← mul_prod_erase univ _ hlast]
  have hdiagLast :
      elimMatrix n (n - 1) a d k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      elimEntry (n - 1) (n - 1) a d k := by
    simp [elimMatrix]
  rw [hdiagLast, mul_comm (elimEntry (n - 1) (n - 1) a d k)]
  congr 1
  have herase :
      ∏ i ∈ univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
        elimMatrix n (n - 1) a d k i i =
      ∏ r ∈ range (n - 1), (((r + 1 : ℕ) : ℂ) * d) := by
    refine prod_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_erase, ne_eq, mem_univ, and_true] at hi
      have hne : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      have hilt : (i : ℕ) < n := i.isLt
      rw [mem_range]
      omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro r hr
      rw [mem_range] at hr
      refine ⟨⟨r, by omega⟩, ?_, rfl⟩
      simp only [mem_erase, ne_eq, mem_univ, and_true]
      intro h
      have hval : (⟨r, by omega⟩ : Fin n).val = (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val :=
        congr_arg Fin.val h
      dsimp at hval
      omega
    · intro i hi
      simp only [mem_erase, ne_eq, mem_univ, and_true] at hi
      have hne : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      have hilt : (i : ℕ) < n := i.isLt
      have hlt : (i : ℕ) < n - 1 := by omega
      simp [elimMatrix, hne, hlt]
  have hfac : ∏ r ∈ range (n - 1), (r + 1) = (n - 1).factorial := by
    induction (n - 1) with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ]
      ring
  rw [herase, prod_mul_distrib, prod_const, card_range]
  norm_cast
  rw [hfac]

/-- Intermediate matrix applying the $(s + 1)$-st elimination step to rows $s < i < t$. -/
private noncomputable def elimPartial (n s t : ℕ) (a d : ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < t then elimMatrix n (s + 1) a d k i j
    else elimMatrix n s a d k i j

private theorem elimPartial_zero (n s : ℕ) (a d : ℂ) (k : ℕ) :
    elimPartial n s 0 a d k = elimMatrix n s a d k := by
  ext i j
  simp [elimPartial]

private theorem elimPartial_self (n s : ℕ) (a d : ℂ) (k : ℕ) :
    elimPartial n s n a d k = elimMatrix n (s + 1) a d k := by
  ext i j
  simp [elimPartial]

private theorem elimMatrix_succ_apply_of_le {n s : ℕ} {i : Fin n} (his : (i : ℕ) ≤ s)
    (j : Fin n) (a d : ℂ) (k : ℕ) :
    elimMatrix n (s + 1) a d k i j = elimMatrix n s a d k i j := by
  simp only [elimMatrix, of_apply]
  by_cases hjlast : (j : ℕ) = n - 1
  · simp [hjlast, elimEntry_succ_of_le his]
  · simp only [hjlast, ↓reduceIte]
    by_cases hjs : (j : ℕ) < s
    · have hjs1 : (j : ℕ) < s + 1 := Nat.lt_succ_of_lt hjs
      simp [hjs, hjs1]
    · by_cases hjeqs : (j : ℕ) = s
      · have hjs1 : (j : ℕ) < s + 1 := hjeqs ▸ Nat.lt_succ_self s
        by_cases hieq : (i : ℕ) = s
        · have hij : i = j := Fin.ext (hieq.trans hjeqs.symm)
          simp only [hjs, hjs1, hij, le_refl, ↓reduceIte]
          rw [hjeqs]
          simp
        · have hilt : (i : ℕ) < s := lt_of_le_of_ne his hieq
          have hnle : ¬ (j : ℕ) ≤ (i : ℕ) := by
            rw [hjeqs]
            exact not_le.mpr hilt
          have hneq : i ≠ j := fun h ↦ hieq ((congr_arg Fin.val h).trans hjeqs)
          simp [hjs, hjs1, hnle, hneq]
      · have hnjs1 : ¬ (j : ℕ) < s + 1 := fun hlt ↦
          hjeqs (Nat.eq_of_le_of_lt_succ (not_lt.mp hjs) hlt)
        simp [hjs, hnjs1]

private theorem elimMatrix_succ_apply_row {n s t : ℕ} (hs : s + 1 < n) (ht : t < n)
    (hst : s < t) (j : Fin n) (a d : ℂ) (k : ℕ) :
    elimMatrix n (s + 1) a d k ⟨t, ht⟩ j =
      elimMatrix n s a d k ⟨t, ht⟩ j +
        (-(((t + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (t - s))) *
          elimMatrix n s a d k ⟨s, by omega⟩ j := by
  let i0 : Fin n := ⟨t, ht⟩
  let s0 : Fin n := ⟨s, by omega⟩
  change elimMatrix n (s + 1) a d k i0 j =
    elimMatrix n s a d k i0 j +
      (-(((t + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (t - s))) *
        elimMatrix n s a d k s0 j
  simp only [elimMatrix, of_apply]
  by_cases hjlast : (j : ℕ) = n - 1
  · simp only [hjlast, ↓reduceIte]
    have hst' : s < (i0 : ℕ) := hst
    rw [elimEntry_succ_of_lt hst']
    dsimp [i0, s0]
    ring
  · simp only [hjlast, ↓reduceIte]
    by_cases hjs : (j : ℕ) < s
    · have hjs1 : (j : ℕ) < s + 1 := Nat.lt_succ_of_lt hjs
      have hneq1 : i0 ≠ j := fun h ↦ by
        have hval : (i0 : ℕ) = (j : ℕ) := congr_arg Fin.val h
        dsimp [i0] at hval
        omega
      have hneq2 : s0 ≠ j := fun h ↦ by
        have hval : (s0 : ℕ) = (j : ℕ) := congr_arg Fin.val h
        dsimp [s0] at hval
        omega
      simp [hjs, hjs1, hneq1, hneq2]
    · by_cases hjeqs : (j : ℕ) = s
      · have hjs1 : (j : ℕ) < s + 1 := hjeqs ▸ Nat.lt_succ_self s
        have hneq1 : i0 ≠ j := fun h ↦ by
          have hval : (i0 : ℕ) = (j : ℕ) := congr_arg Fin.val h
          dsimp [i0] at hval
          omega
        have heq2 : s0 = j := Fin.ext hjeqs.symm
        have hjlei : (j : ℕ) ≤ (i0 : ℕ) := by
          dsimp [i0]
          omega
        simp only [hjs1, ↓reduceIte, hneq1, hjs, hjlei, heq2]
        dsimp [i0, s0]
        rw [hjeqs]
        have hpow : d ^ (t - s) * d = d ^ (t + 1 - s) := by
          rw [← pow_succ]
          congr 1
          omega
        have hcho_s : ((s + 1).choose s : ℂ) = ((s + 1 : ℕ) : ℂ) := by
          rw [← Nat.choose_symm (Nat.le_add_right s 1), Nat.add_sub_cancel_left,
            Nat.choose_one_right]
        have hne_s : (((s + 1 : ℕ) : ℂ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        calc
          (0 : ℂ) = ((t + 1).choose s : ℂ) * d ^ (t + 1 - s) -
              ((t + 1).choose s : ℂ) * (d ^ (t - s) * d) := by
            rw [hpow]
            ring
          _ = ((t + 1).choose s : ℂ) * d ^ (t + 1 - s) +
              -(((t + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (t - s)) *
                (if s ≤ s then (((s + 1).choose s : ℂ) * d ^ (s + 1 - s)) else 0) := by
            simp only [le_refl, ↓reduceIte, hcho_s, Nat.add_sub_cancel_left, pow_one]
            field_simp [hne_s]
            ring
      · have hnjs1 : ¬ (j : ℕ) < s + 1 := by omega
        have hnles : ¬ (j : ℕ) ≤ (s0 : ℕ) := by
          dsimp [s0]
          omega
        simp [hjs, hnjs1, hnles]

private theorem det_elimPartial_succ {n s t : ℕ} (hs : s + 1 < n) (ht : t < n) (a d : ℂ) (k : ℕ) :
    (elimPartial n s (t + 1) a d k).det = (elimPartial n s t a d k).det := by
  by_cases hst : s < t
  · let i0 : Fin n := ⟨t, ht⟩
    let s0 : Fin n := ⟨s, by omega⟩
    have hne : i0 ≠ s0 := by
      intro h
      have hval : (i0 : ℕ) = (s0 : ℕ) := congr_arg Fin.val h
      dsimp [i0, s0] at hval
      omega
    let c : ℂ :=
      -(((t + 1).choose s : ℂ) * (1 / ((s + 1 : ℕ) : ℂ)) * d ^ (t - s))
    have hupd :
        elimPartial n s (t + 1) a d k =
          (elimPartial n s t a d k).updateRow i0
            ((elimPartial n s t a d k) i0 + c • (elimPartial n s t a d k) s0) := by
      ext i j
      simp only [elimPartial, of_apply, updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = i0
      · subst hi
        have hlt1 : (i0 : ℕ) < t + 1 := Nat.lt_succ_self t
        have hnotlt : ¬ (i0 : ℕ) < t := Nat.lt_irrefl t
        have hslt : (s0 : ℕ) < t := hst
        simp only [hlt1, hnotlt, hslt, ↓reduceIte]
        rw [elimMatrix_succ_apply_of_le (le_rfl : (s0 : ℕ) ≤ s)]
        exact elimMatrix_succ_apply_row hs ht hst j a d k
      · have hival : (i : ℕ) ≠ t := fun h ↦ hi (Fin.ext h)
        have hiff : (i : ℕ) < t + 1 ↔ (i : ℕ) < t := by omega
        simp [hi, hiff]
    rw [hupd, det_updateRow_add_smul_self _ hne c]
  · have heq : elimPartial n s (t + 1) a d k = elimPartial n s t a d k := by
      ext i j
      simp only [elimPartial, of_apply]
      by_cases hi : (i : ℕ) < t
      · have hi1 : (i : ℕ) < t + 1 := Nat.lt_succ_of_lt hi
        simp [hi, hi1]
      · by_cases hit : (i : ℕ) = t
        · have hi1 : (i : ℕ) < t + 1 := by omega
          have his : (i : ℕ) ≤ s := by omega
          simp only [hi, hi1, ↓reduceIte]
          exact elimMatrix_succ_apply_of_le his j a d k
        · have hi1 : ¬ (i : ℕ) < t + 1 := by omega
          simp [hi, hi1]
    rw [heq]

/-- Each Gaussian elimination step preserves the determinant (`main.tex`, lines 295–533). -/
theorem det_elimMatrix_succ {n s : ℕ} (hs : s + 1 < n) (a d : ℂ) (k : ℕ) :
    (elimMatrix n (s + 1) a d k).det = (elimMatrix n s a d k).det := by
  have h : ∀ t ≤ n, (elimPartial n s t a d k).det = (elimPartial n s 0 a d k).det := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [det_elimPartial_succ hs (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht)]
  rw [← elimPartial_self n s a d k, h n le_rfl, elimPartial_zero]

/-- Determinant of the Cramer matrix $M_1$ (`main.tex`, line 533):
$$\det(M_1) = (n - 1)! \, d^{n-1} S^{(n-3)}_n \quad (n \ge 3).$$ -/
theorem det_cramerMatrix_eq {n : ℕ} (hn : 3 ≤ n) (a d : ℂ) (k : ℕ) :
    ((powerSumMatrix n d).updateCol ⟨n - 1, by omega⟩ (powerSumRhs n k a d)).det =
      ((n - 1).factorial : ℂ) * d ^ (n - 1) * iteratedS (n - 3) n a d k := by
  have hn1 : 1 ≤ n := by omega
  rw [← elimMatrix_zero hn1]
  have hsteps : ∀ s ≤ n - 1, (elimMatrix n s a d k).det = (elimMatrix n 0 a d k).det := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [det_elimMatrix_succ (by omega), ih (Nat.le_of_succ_le hs)]
  rw [← hsteps (n - 1) le_rfl, det_elimMatrix_sub_one hn1]
  have hidx : n - 1 = (n - 3) + 2 := by omega
  have hsub : n - 3 + 2 + 1 = n := by omega
  congr 1
  rw [hidx, elimEntry_add_two_eq_iteratedS (n - 3) le_rfl a d k, hsub]

/-- **Theorem 4** (`main.tex`, lines 269–277, Eq. `(3)`; proof line 527):
For all $k \ge 3$ and $n \ge k + 1$,
$$S^{k-2}_n = -\binom{n}{k-1} \frac{1}{k} d^{n-k} S^{k-3}_k + S^{k-3}_n.$$ -/
theorem iteratedS_recurrence {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n) (a d : ℂ) (m : ℕ) :
    iteratedS (k - 2) n a d m =
      -((n.choose (k - 1) : ℂ) * (1 / (k : ℂ)) * d ^ (n - k)) * iteratedS (k - 3) k a d m +
        iteratedS (k - 3) n a d m := by
  have _ := hkn
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  have hk1 : k - 3 + 2 = k - 1 := by omega
  have hk3 : k - 3 + 3 = k := by omega
  rw [hk2, iteratedS_succ, hk1, hk3]

/-- Diagonal step specialization of Theorem 4 at $k = r - 1$ (`main.tex`, line 544):
$$S^{p+1}_{p+4} = -\frac{p+4}{2} d \, S^p_{p+3} + S^p_{p+4}.$$ -/
theorem iteratedS_diag_step (p : ℕ) (a d : ℂ) (k : ℕ) :
    iteratedS (p + 1) (p + 4) a d k =
      -(((p + 4 : ℕ) : ℂ) / 2) * d * iteratedS p (p + 3) a d k + iteratedS p (p + 4) a d k := by
  rw [iteratedS_succ]
  have hsub : p + 4 - (p + 3) = 1 := by omega
  rw [hsub, pow_one]
  have hcho : ((p + 4).choose (p + 2) : ℂ) * (1 / ((p + 3 : ℕ) : ℂ)) =
      ((p + 4 : ℕ) : ℂ) / 2 := by
    have hmul : (p + 4).choose (p + 2) * 2 = (p + 4) * (p + 3) := by
      have hsym : (p + 4).choose (p + 2) = (p + 4).choose 2 := by
        rw [← Nat.choose_symm (by omega : p + 2 ≤ p + 4)]
        congr 1
        omega
      have hdiv : 2 * ((p + 4) * (p + 4 - 1) / 2) = (p + 4) * (p + 4 - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (p + 4))
      have hp1 : p + 4 - 1 = p + 3 := by omega
      rw [hsym, Nat.choose_two_right, hp1]
      rw [hp1] at hdiv
      linarith
    have hcast : ((p + 4).choose (p + 2) : ℂ) =
        ((p + 4 : ℕ) : ℂ) * ((p + 3 : ℕ) : ℂ) / 2 := by
      have hm : (((p + 4).choose (p + 2) * 2 : ℕ) : ℂ) =
          (((p + 4) * (p + 3) : ℕ) : ℂ) := by
        exact_mod_cast hmul
      push_cast at hm ⊢
      linear_combination hm / 2
    have hne : (((p + 3 : ℕ) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (p + 2))
    rw [hcast]
    field_simp [hne]
  rw [hcho]
  ring

/-- **Theorem 5, $m = 0$ case** (`main.tex`, lines 537–541, Eq. `(4)`):
For $n \ge 4$, Eq. `(4)` holds identically for $m = 0$. -/
theorem iteratedS_diag_zero {n : ℕ} (hn : 4 ≤ n) (a d : ℂ) (k : ℕ) :
    iteratedS (n - 3) n a d k =
      ∑ i ∈ range (0 + 1),
        ((0 : ℕ).choose i : ℂ) * (d / 2) ^ i *
          ((n.factorial : ℂ) / ((n - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
          iteratedS (n - 3 - 0) (n - i) a d k := by
  have _ := hn
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [div_self hfact]

/-- **Theorem 5, $m = 1$ case** (`main.tex`, lines 537–541, Eq. `(4)`):
For $n \ge 4$, Eq. `(4)` holds for $m = 1$. -/
theorem iteratedS_diag_one {n : ℕ} (hn : 4 ≤ n) (a d : ℂ) (k : ℕ) :
    iteratedS (n - 3) n a d k =
      ∑ i ∈ range (1 + 1),
        ((1 : ℕ).choose i : ℂ) * (d / 2) ^ i *
          ((n.factorial : ℂ) / ((n - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
          iteratedS (n - 3 - 1) (n - i) a d k := by
  have hp : n - 3 = (n - 4) + 1 := by omega
  have hr : n = (n - 4) + 4 := by omega
  have hsub : n - 4 + 3 = n - 1 := by omega
  have hd := iteratedS_diag_step (n - 4) a d k
  rw [← hp, ← hr, hsub] at hd
  rw [sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
    tsub_zero]
  have hfact0 : (n.factorial : ℂ) / (n.factorial : ℂ) = 1 :=
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hfact1 : (n.factorial : ℂ) / ((n - 1).factorial : ℂ) = (n : ℂ) := by
    have hmul : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt (by omega : 0 < n))).symm
    have hne : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [hmul, Nat.cast_mul, mul_div_cancel_right₀ _ hne]
  have hsub1 : n - 3 - 1 = n - 4 := by omega
  rw [hfact0, hfact1, hsub1, hd]
  ring

/-- **Counterexample to Theorem 5 for $m \ge 2$** (`main.tex`, lines 537–541, Eq. `(4)`):
For $n = 5, m = 2, k = 1, a = 1, d = 1$, the true value $S^{(2)}_5$ is $5$, whereas the right-hand
side of Eq. `(4)` evaluates to $-10$. -/
theorem theorem5_counterexample :
    iteratedS (5 - 3) 5 1 1 1 ≠
      ∑ i ∈ range (2 + 1),
        ((2 : ℕ).choose i : ℂ) * ((1 : ℂ) / 2) ^ i *
          (((5 : ℕ).factorial : ℂ) / ((5 - i).factorial : ℂ)) * (-1 : ℂ) ^ i *
          iteratedS (5 - 3 - 2) (5 - i) 1 1 1 := by
  simp [iteratedS, baseS_def, sum_range_succ, Nat.factorial, Nat.choose]
  norm_num

/-- **Repaired Theorem 5** (Bernoulli expansion of $S^{(n-3)}_n$; cf. `main.tex`, Eq. `(4)`):
For all $n \ge 3$ and $a, d \in \mathbb{C}$, $k \in \mathbb{N}$,
$$S^{(n-3)}_n = \sum_{i=0}^{n-3} \binom{n}{i} B_i \, d^i \, S_{n-i},$$
where $B_i$ is the $i$-th Bernoulli number (`bernoulli i` with $B_1 = -1/2$). -/
theorem iteratedS_eq_sum_bernoulli {n : ℕ} (hn : 3 ≤ n) (a d : ℂ) (k : ℕ) :
    iteratedS (n - 3) n a d k =
      ∑ i ∈ range (n - 2),
        (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i * baseS (n - i) a d k := by
  have hrel : ∀ p r : ℕ, p + 3 ≤ r →
      iteratedS p r a d k =
        baseS r a d k -
          ∑ u ∈ range p,
            ((r.choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) * d ^ (r - (u + 3))) *
              iteratedS u (u + 3) a d k := by
    intro p
    induction p with
    | zero =>
      intro r _
      simp
    | succ p ih =>
      intro r hr
      rw [iteratedS_succ, ih r (by omega), sum_range_succ]
      ring
  have hbase : ∀ q : ℕ, 3 ≤ q →
      baseS q a d k =
        ∑ u ∈ range (q - 2),
          ((q.choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) * d ^ (q - (u + 3))) *
            iteratedS u (u + 3) a d k := by
    intro q hq
    have hqsub : q - 2 = (q - 3) + 1 := by omega
    have h1 := hrel (q - 3) q (by omega)
    have h2' : q - 3 + 3 = q := by omega
    rw [hqsub, sum_range_succ, h2']
    have hdiag : ((q.choose (q - 3 + 2) : ℂ) * (1 / ((q : ℂ))) * d ^ (q - q)) = 1 := by
      have h1' : q - 3 + 2 = q - 1 := by omega
      have hsub1 : q - (q - 1) = 1 := by omega
      rw [h1', Nat.sub_self, pow_zero, mul_one, ← Nat.choose_symm (by omega : q - 1 ≤ q)]
      rw [hsub1, Nat.choose_one_right]
      have hne : ((q : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    rw [hdiag, one_mul]
    linear_combination -h1
  calc
    iteratedS (n - 3) n a d k
      = ∑ u ∈ range (n - 2),
          iteratedS u (u + 3) a d k * d ^ (n - (u + 3)) *
            ((n.choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ))) *
            (if n - (u + 3) + 1 = 1 then (1 : ℂ) else 0) := by
          have hn2 : n - 2 = (n - 3) + 1 := by omega
          rw [hn2, sum_range_succ]
          have hinit :
              ∑ u ∈ range (n - 3),
                iteratedS u (u + 3) a d k * d ^ (n - (u + 3)) *
                  ((n.choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ))) *
                  (if n - (u + 3) + 1 = 1 then (1 : ℂ) else 0) = 0 := by
            refine sum_eq_zero fun u hu ↦ ?_
            rw [mem_range] at hu
            have hne : n - (u + 3) + 1 ≠ 1 := by omega
            rw [ite_eq_right hne, mul_zero]
          rw [hinit, zero_add]
          have h1' : n - 3 + 3 = n := by omega
          have h2' : n - 3 + 2 = n - 1 := by omega
          have hsub1 : n - (n - 1) = 1 := by omega
          rw [h1', h2', Nat.sub_self, pow_zero, mul_one, ← Nat.choose_symm (by omega : n - 1 ≤ n)]
          rw [hsub1, Nat.choose_one_right]
          have hne : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [↓reduceIte, mul_one]
          field_simp [hne]
    _ = ∑ u ∈ range (n - 2),
          ∑ i ∈ range (n - (u + 3) + 1),
            (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i *
              (((n - i).choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) *
                d ^ ((n - i) - (u + 3))) *
              iteratedS u (u + 3) a d k := by
          refine sum_congr rfl fun u hu ↦ ?_
          rw [mem_range] at hu
          have hbern :
              (if n - (u + 3) + 1 = 1 then (1 : ℂ) else 0) =
              ∑ i ∈ range (n - (u + 3) + 1),
                (((n - (u + 3) + 1).choose i : ℂ) * (bernoulli i : ℂ)) := by
            have hb := sum_bernoulli (n - (u + 3) + 1)
            by_cases h1 : n - (u + 3) + 1 = 1
            · simp only [h1, ↓reduceIte]
              simp only [h1, ↓reduceIte] at hb
              exact_mod_cast hb.symm
            · rw [ite_eq_right h1]
              rw [ite_eq_right h1] at hb
              exact_mod_cast hb.symm
          rw [hbern, mul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [mem_range] at hi
          have hcho :
              (n.choose i : ℂ) * ((n - i).choose (u + 2) : ℂ) =
              (n.choose (u + 2) : ℂ) * ((n - (u + 3) + 1).choose i : ℂ) := by
            have hnat : n.choose i * (n - i).choose (u + 2) =
                n.choose (u + 2) * (n - (u + 3) + 1).choose i := by
              rw [← Nat.choose_symm (by omega : i ≤ n),
                ← Nat.choose_symm (by omega : i ≤ n - (u + 3) + 1)]
              have h1 := Nat.choose_mul (n := n) (k := n - i) (s := u + 2) (by omega)
              have h2 : n - (u + 2) = n - (u + 3) + 1 := by omega
              have h3 : n - i - (u + 2) = n - (u + 3) + 1 - i := by omega
              rw [h2, h3] at h1
              exact h1
            exact_mod_cast hnat
          have hpow : d ^ i * d ^ ((n - i) - (u + 3)) = d ^ (n - (u + 3)) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            iteratedS u (u + 3) a d k * d ^ (n - (u + 3)) *
                ((n.choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ))) *
                (((n - (u + 3) + 1).choose i : ℂ) * (bernoulli i : ℂ))
              = (n.choose (u + 2) : ℂ) * ((n - (u + 3) + 1).choose i : ℂ) *
                  (bernoulli i : ℂ) * d ^ (n - (u + 3)) * (1 / ((u + 3 : ℕ) : ℂ)) *
                  iteratedS u (u + 3) a d k := by ring
            _ = (n.choose i : ℂ) * ((n - i).choose (u + 2) : ℂ) *
                  (bernoulli i : ℂ) * (d ^ i * d ^ ((n - i) - (u + 3))) *
                  (1 / ((u + 3 : ℕ) : ℂ)) * iteratedS u (u + 3) a d k := by
                rw [hcho, hpow]
            _ = (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i *
                  (((n - i).choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) *
                    d ^ ((n - i) - (u + 3))) *
                  iteratedS u (u + 3) a d k := by ring
    _ = ∑ i ∈ range (n - 2),
          (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i * baseS (n - i) a d k := by
          have hswap :
              ∑ u ∈ range (n - 2),
                ∑ i ∈ range (n - (u + 3) + 1),
                  (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i *
                    (((n - i).choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) *
                      d ^ ((n - i) - (u + 3))) *
                    iteratedS u (u + 3) a d k =
              ∑ i ∈ range (n - 2),
                ∑ u ∈ range (n - i - 2),
                  (n.choose i : ℂ) * (bernoulli i : ℂ) * d ^ i *
                    (((n - i).choose (u + 2) : ℂ) * (1 / ((u + 3 : ℕ) : ℂ)) *
                      d ^ ((n - i) - (u + 3))) *
                    iteratedS u (u + 3) a d k := by
            rw [sum_sigma', sum_sigma']
            refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro ⟨u, i⟩ hp
              simp only [mem_sigma, mem_range] at hp ⊢
              omega
            · intro ⟨u₁, i₁⟩ _ ⟨u₂, i₂⟩ _ h
              simp only [Sigma.mk.injEq] at h
              have h1 : i₁ = i₂ := h.1
              subst h1
              have h2 : u₁ = u₂ := eq_of_heq h.2
              subst h2
              rfl
            · intro ⟨i, u⟩ hp
              simp only [mem_sigma, mem_range] at hp
              refine ⟨⟨u, i⟩, ?_, rfl⟩
              simp only [mem_sigma, mem_range]
              omega
            · intro _ _
              rfl
          rw [hswap]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [mem_range] at hi
          rw [hbase (n - i) (by omega), mul_sum]
          refine sum_congr rfl fun u _ ↦ ?_
          ring

end Papers.arxiv_1811_10860
