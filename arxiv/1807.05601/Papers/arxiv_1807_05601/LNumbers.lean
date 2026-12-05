module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut and Diana Savin,
   "Some remarks regarding l elements defined in algebras obtained by the Cayley-Dickson
   process", arXiv:1807.05601 (v1), https://arxiv.org/abs/1807.05601 (DOI:
   10.1016/j.chaos.2018.11.002). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Data.Int.KPell
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge

/-!
# $l$-Numbers and Their Companion Doubling Factors (`arXiv:1807.05601`, Section 2)

This module formalizes Section 2 of Cristina Flaut and Diana Savin, *Some remarks regarding $l$
elements defined in algebras obtained by the Cayley-Dickson process* (`arXiv:1807.05601v1`,
`main.tex`, lines 228--357), developing the $(l, 1, 0, 1)$-sequence of $l$-numbers
`Papers.arxiv_1807_05601.lNum` and the companion doubling-factor sequence
`Papers.arxiv_1807_05601.lSeqFactor`.

## Main declarations

* **The $l$-number sequence (`Papers.arxiv_1807_05601.lNum`)**:
  `lNum`, `lNum_def`, `lNum_zero`, `lNum_one`, `lNum_add_two`, `lNum_two`, `lNum_pos`,
  `lNum_le_succ`, `lNum_monotone`, `lNum_lt_succ`, `lNum_lt_add_two`,
  `lNum_strictMono_of_two_le`, `lNum_lt_of_add_two_le`, `coprime_lNum_succ`.
* **Canonical recurrence and sequence bridges**:
  `cast_lNum_eq_lucasU`, `cast_lNum_eq_horadam`, `coe_lNum_eq_lucasSeqInt`, `lNum_one_eq_fib`,
  `lNum_two_eq_kPell`.
* **Quadratic sum, Binet, divisibility, and addition identities**:
  `lNum_sq_add_lNum_succ_sq`, `lNum_binet`, `lNum_dvd_of_dvd`, `lNum_add_one`, `lNum_add`.
* **Power-of-two sum relations and companion factors (`Papers.arxiv_1807_05601.lSeqFactor`)**:
  `lNum_add_four`, `lNum_add_eight`, `lSeqFactor`, `lSeqFactor_def`, `lSeqFactor_zero`,
  `lSeqFactor_one`, `lSeqFactor_two`, `lSeqFactor_three`, `two_le_lSeqFactor`,
  `three_le_lSeqFactor`, `lSeqFactor_pos`, `lSeqFactor_succ`, `cast_lSeqFactor_succ`,
  `cast_lSeqFactor_eq_lucasV`, `lNum_add_two_pow`, `lNum_add_two_pow_of_three_le`.

## Source correspondence

From `main.tex` (`arXiv:1807.05601v1`, Section 2, lines 228--357):
* Equation `(2.1)` and Fibonacci / Pell specializations (lines 232--241):
  `lNum`, `lNum_one_eq_fib`, `lNum_two_eq_kPell`.
* Remark 2.1 (lines 243--257): `lNum_sq_add_lNum_succ_sq` (part 1), `lNum_binet` (part 2).
* Proposition 2.2 (lines 259--284): `lNum_dvd_of_dvd` (part 1), `lNum_add` and `lNum_add_one`
  (part 2).
* Proposition 2.3, Equations `(2.2)`--`(2.4)` (lines 287--349):
  `lNum_add_four`, `lNum_add_eight`, `lNum_add_two_pow`, `lNum_add_two_pow_of_three_le`.
* Remark 2.4, Equation `(2.5)` (lines 350--357):
  `lSeqFactor`, `lSeqFactor_two`, `lSeqFactor_three`, `lSeqFactor_succ`, `lSeqFactor_pos`,
  `cast_lSeqFactor_eq_lucasV`.
-/

public section

namespace Papers.arxiv_1807_05601

open LinearRecurrence

/-! ### The $l$-number sequence, positivity, monotonicity, and coprimality -/

/-- The sequence of $l$-numbers `(p_n)_{n \ge 0}` with parameter `l : ℕ`, defined recursively by
`p_0 = 0`, `p_1 = 1`, and `p_{n + 2} = l * p_{n + 1} + p_n`. -/
@[expose] def lNum (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => l * lNum l (n + 1) + lNum l n

/-- Recursive unfolding equation for `Papers.arxiv_1807_05601.lNum`. -/
theorem lNum_def (l n : ℕ) :
    lNum l n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => l * lNum l (n + 1) + lNum l n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem lNum_zero (l : ℕ) : lNum l 0 = 0 :=
  rfl

@[simp, grind =]
theorem lNum_one (l : ℕ) : lNum l 1 = 1 :=
  rfl

@[simp, grind =]
theorem lNum_add_two (l n : ℕ) : lNum l (n + 2) = l * lNum l (n + 1) + lNum l n :=
  rfl

/-- Evaluation of the second $l$-number: `lNum l 2 = l`. -/
theorem lNum_two (l : ℕ) : lNum l 2 = l := by
  simp

/-- Positivity of $l$-numbers: for `1 ≤ l` and `1 ≤ n`, `0 < lNum l n`. -/
theorem lNum_pos {l n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) : 0 < lNum l n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [lNum_add_two]
      have hpos : 0 < lNum l (m + 1) := ih (Nat.succ_pos m)
      nlinarith

/-- Non-strict single-step monotonicity of `lNum l` when `1 ≤ l`. -/
theorem lNum_le_succ {l : ℕ} (hl : 1 ≤ l) (n : ℕ) : lNum l n ≤ lNum l (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [lNum_add_two]
    nlinarith

/-- Monotonicity of `lNum l` when `1 ≤ l`. -/
theorem lNum_monotone {l : ℕ} (hl : 1 ≤ l) : Monotone (lNum l) :=
  monotone_nat_of_le_succ (lNum_le_succ hl)

/-- Strict single-step increase `lNum l n < lNum l (n + 1)` for `1 ≤ l` and `2 ≤ n`. -/
theorem lNum_lt_succ {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) : lNum l n < lNum l (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs =>
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, lNum_add_two, show m + 1 + 1 = m + 2 by omega]
  have hpos : 0 < lNum l (m + 1) := lNum_pos hl (Nat.succ_pos m)
  nlinarith

/-- Two-step strict increase `lNum l n < lNum l (n + 2)` for `1 ≤ l`. -/
theorem lNum_lt_add_two {l : ℕ} (hl : 1 ≤ l) (n : ℕ) : lNum l n < lNum l (n + 2) := by
  rw [lNum_add_two]
  have hpos : 0 < lNum l (n + 1) := lNum_pos hl (Nat.succ_pos n)
  nlinarith

/-- Strict monotonicity of `lNum l` on indices `m ≥ 2` when `1 ≤ l`. -/
theorem lNum_strictMono_of_two_le {l m n : ℕ} (hl : 1 ≤ l) (hm : 2 ≤ m) (hmn : m < n) :
    lNum l m < lNum l n :=
  lt_of_lt_of_le (lNum_lt_succ hl hm) (lNum_monotone hl hmn)

/-- Strict inequality `lNum l m < lNum l n` whenever `1 ≤ l`, `1 ≤ m`, and `m + 2 ≤ n`. -/
theorem lNum_lt_of_add_two_le {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hmn : m + 2 ≤ n) :
    lNum l m < lNum l n := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h2n : lNum l 2 < lNum l n := lNum_strictMono_of_two_le hl le_rfl (by omega)
    rw [lNum_two] at h2n
    rw [lNum_one]
    omega
  · exact lNum_strictMono_of_two_le hl hm2 (by omega)

/-- Consecutive $l$-numbers `lNum l n` and `lNum l (n + 1)` are coprime for all `l, n : ℕ`. -/
theorem coprime_lNum_succ (l n : ℕ) : Nat.Coprime (lNum l n) (lNum l (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lNum_add_two, add_comm (l * lNum l (n + 1)), mul_comm l, Nat.coprime_add_mul_left_right]
    exact ih.symm

/-! ### Canonical bridges to Lucas, Horadam, integer Lucas, Fibonacci, and Pell sequences -/

/-- Bridge from `lNum l` to `LinearRecurrence.lucasU (l : R) (-1)` over any commutative ring `R`. -/
theorem cast_lNum_eq_lucasU {R : Type*} [CommRing R] (l n : ℕ) :
    (lNum l n : R) = lucasU (l : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lNum_add_two, lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Bridge from `lNum l` to `LinearRecurrence.horadam 0 1 (l : R) 1` over any semiring `R`. -/
theorem cast_lNum_eq_horadam {R : Type*} [Semiring R] (l n : ℕ) :
    (lNum l n : R) = horadam 0 1 (l : R) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lNum_add_two, horadam_add_two]
    push_cast
    simp [ih0, ih1]

/-- Bridge from `lNum l` to the integer Lucas sequence `lucasSeqInt (l : ℤ) (-1)`. -/
theorem coe_lNum_eq_lucasSeqInt (l n : ℕ) :
    (lNum l n : ℤ) = lucasSeqInt (l : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lNum_add_two, lucasSeqInt_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Specialization at `l = 1`: `lNum 1 n` equals the Fibonacci number `Nat.fib n`. -/
theorem lNum_one_eq_fib (n : ℕ) : lNum 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lNum_add_two, Nat.fib_add_two, one_mul, ih0, ih1, add_comm]

/-- Specialization at `l = 2`: `(lNum 2 n : ℤ)` equals the canonical 2-Pell sequence
`Int.kPellStdSeq 2 n`. -/
theorem lNum_two_eq_kPell (n : ℕ) : (lNum 2 n : ℤ) = Int.kPellStdSeq 2 n := by
  have hP := Int.isKPellSequence_kPellStdSeq 2
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lNum_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih0, ih1]
    have hrec := hP.apply_of_two_le (n := ((n + 2 : ℕ) : ℤ)) (by omega)
    rw [Finset.Icc_self, Finset.sum_singleton] at hrec
    have hn1 : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hn2 : ((n + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
    rw [hn1, hn2] at hrec
    exact hrec.symm

/-! ### Quadratic sum, Binet formula, divisibility, and addition identities -/

/-- Sum-of-squares identity `lNum l n ^ 2 + lNum l (n + 1) ^ 2 = lNum l (2 * n + 1)`. -/
theorem lNum_sq_add_lNum_succ_sq (l n : ℕ) :
    lNum l n ^ 2 + lNum l (n + 1) ^ 2 = lNum l (2 * n + 1) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  simp only [cast_lNum_eq_lucasU]
  have h := lucasU_add_one (l : ℤ) (-1) n n
  rw [show n + n + 1 = 2 * n + 1 by omega] at h
  rw [h]
  ring

/-- **Binet's formula for $l$-numbers.** For every `l, n : ℕ`, with roots
`α = (l + √(l ^ 2 + 4)) / 2` and `β = (l - √(l ^ 2 + 4)) / 2`, `(lNum l n : ℝ)` equals both
`(α ^ n - β ^ n) / (α - β)` and `(α ^ n - β ^ n) / √(l ^ 2 + 4)`. -/
theorem lNum_binet (l n : ℕ) :
    (lNum l n : ℝ) =
        ((((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2) ^ n -
          (((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2) ^ n) /
          ((((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2) -
            (((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2)) ∧
      (lNum l n : ℝ) =
        ((((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2) ^ n -
          (((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2) ^ n) /
          Real.sqrt ((l : ℝ) ^ 2 + 4) := by
  have hΔ : (0 : ℝ) < (l : ℝ) ^ 2 + 4 * 1 := by positivity
  have h := horadam_real_hyperbolic_zero_one hΔ n
  rw [← cast_lNum_eq_horadam l n] at h
  have hsub := horadamRootPlus_sub_horadamRootMinus (l : ℝ) 1
  simp only [horadamRootPlus_def, horadamRootMinus_def, mul_one] at h hsub
  refine ⟨h, ?_⟩
  rw [h, hsub]

/-- Divisibility along multiples: if `d ∣ n`, then `lNum l d ∣ lNum l n`. -/
theorem lNum_dvd_of_dvd (l : ℕ) {d n : ℕ} (hdn : d ∣ n) : lNum l d ∣ lNum l n := by
  rcases hdn with ⟨k, rfl⟩
  rw [← Int.natCast_dvd_natCast]
  simp only [cast_lNum_eq_lucasU]
  exact lucasU_dvd_lucasU_mul (l : ℤ) (-1) d k

/-- Shifted addition formula
`lNum l (m + 1 + n) = lNum l (m + 1) * lNum l (n + 1) + lNum l m * lNum l n`. -/
theorem lNum_add_one (l m n : ℕ) :
    lNum l (m + 1 + n) = lNum l (m + 1) * lNum l (n + 1) + lNum l m * lNum l n := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  simp only [cast_lNum_eq_lucasU]
  have h := lucasU_add_one (l : ℤ) (-1) m n
  rw [show m + n + 1 = m + 1 + n by omega] at h
  rw [h]
  ring

/-- Addition formula `lNum l (m + n) = lNum l m * lNum l (n + 1) + lNum l (m - 1) * lNum l n` for
`1 ≤ m`. -/
theorem lNum_add (l : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    lNum l (m + n) = lNum l m * lNum l (n + 1) + lNum l (m - 1) * lNum l n := by
  cases m with
  | zero => omega
  | succ k => simpa only [Nat.add_sub_cancel] using lNum_add_one l k n

/-! ### Power-of-two sum relations and the doubling-factor sequence `lSeqFactor` -/

/-- Four-step sum relation `lNum l n + lNum l (n + 4) = (l ^ 2 + 2) * lNum l (n + 2)`. -/
theorem lNum_add_four (l n : ℕ) :
    lNum l n + lNum l (n + 4) = (l ^ 2 + 2) * lNum l (n + 2) := by
  have h1 := lNum_add_two l (n + 2)
  have h2 := lNum_add_two l (n + 1)
  have h3 := lNum_add_two l n
  calc
    lNum l n + lNum l (n + 4)
      = lNum l n + (l * lNum l (n + 3) + lNum l (n + 2)) := by rw [h1]
    _ = lNum l n + (l * (l * lNum l (n + 2) + lNum l (n + 1)) + lNum l (n + 2)) := by rw [h2]
    _ = (l * lNum l (n + 1) + lNum l n) + (l ^ 2 + 1) * lNum l (n + 2) := by ring
    _ = lNum l (n + 2) + (l ^ 2 + 1) * lNum l (n + 2) := by rw [← h3]
    _ = (l ^ 2 + 2) * lNum l (n + 2) := by ring

/-- Companion doubling-factor sequence `(M_k)_{k \ge 0}` associated with `lNum l`:
`M_0 = 2`, `M_1 = l`, `M_2 = l ^ 2 + 2`, and `M_{k + 3} = M_{k + 2} ^ 2 - 2`. -/
@[expose] def lSeqFactor (l : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => l
  | 2 => l ^ 2 + 2
  | k + 3 => lSeqFactor l (k + 2) ^ 2 - 2

/-- Recursive unfolding equation for `Papers.arxiv_1807_05601.lSeqFactor`. -/
theorem lSeqFactor_def (l k : ℕ) :
    lSeqFactor l k = match k with
      | 0 => 2
      | 1 => l
      | 2 => l ^ 2 + 2
      | k + 3 => lSeqFactor l (k + 2) ^ 2 - 2 := by
  rcases k with _ | _ | _ | k <;> rfl

@[simp, grind =]
theorem lSeqFactor_zero (l : ℕ) : lSeqFactor l 0 = 2 :=
  rfl

@[simp, grind =]
theorem lSeqFactor_one (l : ℕ) : lSeqFactor l 1 = l :=
  rfl

@[simp, grind =]
theorem lSeqFactor_two (l : ℕ) : lSeqFactor l 2 = l ^ 2 + 2 :=
  rfl

@[simp, grind =]
theorem lSeqFactor_three (l : ℕ) : lSeqFactor l 3 = (l ^ 2 + 2) ^ 2 - 2 :=
  rfl

/-- Step recurrence `lSeqFactor l (k + 1) = lSeqFactor l k ^ 2 - 2` in `ℕ` for `2 ≤ k`. -/
theorem lSeqFactor_succ (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    lSeqFactor l (k + 1) = lSeqFactor l k ^ 2 - 2 := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rfl

/-- Lower bound `2 ≤ lSeqFactor l k` for all `l : ℕ` and `2 ≤ k`. -/
theorem two_le_lSeqFactor (l : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 ≤ lSeqFactor l k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, lSeqFactor_two]
    omega
  | succ m ih =>
    rw [show m + 1 + 2 = m + 2 + 1 by omega, lSeqFactor_succ l (by omega)]
    have hsq : 4 ≤ lSeqFactor l (m + 2) ^ 2 := by nlinarith [ih (by omega)]
    omega

/-- Lower bound `3 ≤ lSeqFactor l k` whenever `1 ≤ l` and `2 ≤ k`. -/
theorem three_le_lSeqFactor {l k : ℕ} (hl : 1 ≤ l) (hk : 2 ≤ k) : 3 ≤ lSeqFactor l k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, lSeqFactor_two]
    nlinarith
  | succ m ih =>
    rw [show m + 1 + 2 = m + 2 + 1 by omega, lSeqFactor_succ l (by omega)]
    have hsq : 9 ≤ lSeqFactor l (m + 2) ^ 2 := by nlinarith [ih (by omega)]
    omega

/-- Positivity `0 < lSeqFactor l k` for all `l : ℕ` and `2 ≤ k`. -/
theorem lSeqFactor_pos (l : ℕ) {k : ℕ} (hk : 2 ≤ k) : 0 < lSeqFactor l k :=
  lt_of_lt_of_le (by decide) (two_le_lSeqFactor l hk)

/-- Cast step recurrence `(lSeqFactor l (k + 1) : R) = (lSeqFactor l k : R) ^ 2 - 2` over any ring
`R` for `2 ≤ k`. -/
theorem cast_lSeqFactor_succ {R : Type*} [Ring R] (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (lSeqFactor l (k + 1) : R) = (lSeqFactor l k : R) ^ 2 - 2 := by
  have h2 : 2 ≤ lSeqFactor l k ^ 2 := by nlinarith [two_le_lSeqFactor l hk]
  rw [lSeqFactor_succ l hk, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat]

/-- Bridge from `lSeqFactor l k` to `LinearRecurrence.lucasV (l : R) (-1) (2 ^ (k - 1))` for
`2 ≤ k` over any commutative ring `R`. -/
theorem cast_lSeqFactor_eq_lucasV {R : Type*} [CommRing R] (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (lSeqFactor l k : R) = lucasV (l : R) (-1) (2 ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, lSeqFactor_two, show 2 - 1 = 1 by rfl, pow_one]
    have hV2 := lucasV_add_two (l : R) (-1) 0
    simp only [zero_add, lucasV_one, lucasV_zero] at hV2
    push_cast
    rw [hV2]
    ring
  | succ m ih =>
    have hk2 : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = m + 2 + 1 by omega, cast_lSeqFactor_succ l hk2, ih hk2]
    rw [show m + 2 + 1 - 1 = (m + 1) + 1 by omega, show m + 2 - 1 = m + 1 by omega]
    rw [pow_succ' 2 (m + 1), lucasV_two_mul]
    have heven : Even (2 ^ (m + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ m)
    rw [heven.neg_one_pow]
    ring

/-- Power-of-two sum relation
`lNum l n + lNum l (n + 2 ^ k) = lSeqFactor l k * lNum l (n + 2 ^ (k - 1))`
for all `l, n : ℕ` and `2 ≤ k`. -/
theorem lNum_add_two_pow (l n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    lNum l n + lNum l (n + 2 ^ k) = lSeqFactor l k * lNum l (n + 2 ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing n with
  | zero =>
    simpa [show (2 ^ 2 : ℕ) = 4 by norm_num, show 2 ^ (2 - 1) = 2 by norm_num] using
      lNum_add_four l n
  | succ m ih =>
    have hk2 : 2 ≤ m + 2 := by omega
    have ih1 := ih n hk2
    have ih2 := ih (n + 2 ^ (m + 2)) hk2
    have ih3 := ih (n + 2 ^ (m + 2 - 1)) hk2
    have heq1 : n + 2 ^ (m + 1 + 2) = n + 2 ^ (m + 2) + 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      omega
    have heq2 : n + 2 ^ (m + 2 - 1) + 2 ^ (m + 2) = n + 2 ^ (m + 2) + 2 ^ (m + 2 - 1) := by
      omega
    have heq3 : n + 2 ^ (m + 2 - 1) + 2 ^ (m + 2 - 1) = n + 2 ^ (m + 2) := by
      rw [add_assoc, ← two_mul, ← pow_succ', show m + 2 - 1 + 1 = m + 2 by omega]
    rw [heq2, heq3] at ih3
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [show m + 1 + 2 = m + 2 + 1 by omega, cast_lSeqFactor_succ l hk2]
    have h1 : (lNum l n : ℤ) + (lNum l (n + 2 ^ (m + 2)) : ℤ) =
        (lSeqFactor l (m + 2) : ℤ) * (lNum l (n + 2 ^ (m + 2 - 1)) : ℤ) := by
      exact_mod_cast ih1
    have h2 : (lNum l (n + 2 ^ (m + 2)) : ℤ) + (lNum l (n + 2 ^ (m + 1 + 2)) : ℤ) =
        (lSeqFactor l (m + 2) : ℤ) * (lNum l (n + 2 ^ (m + 2) + 2 ^ (m + 2 - 1)) : ℤ) := by
      rw [heq1]
      exact_mod_cast ih2
    have h3 : (lNum l (n + 2 ^ (m + 2 - 1)) : ℤ) +
        (lNum l (n + 2 ^ (m + 2) + 2 ^ (m + 2 - 1)) : ℤ) =
        (lSeqFactor l (m + 2) : ℤ) * (lNum l (n + 2 ^ (m + 2)) : ℤ) := by
      exact_mod_cast ih3
    linear_combination h1 + h2 + (lSeqFactor l (m + 2) : ℤ) * h3

/-- Power-of-two sum relation for `3 ≤ k`. -/
theorem lNum_add_two_pow_of_three_le (l n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    lNum l n + lNum l (n + 2 ^ k) = lSeqFactor l k * lNum l (n + 2 ^ (k - 1)) :=
  lNum_add_two_pow l n (by omega)

/-- Eight-step sum relation `lNum l n + lNum l (n + 8) = ((l ^ 2 + 2) ^ 2 - 2) * lNum l (n + 4)`. -/
theorem lNum_add_eight (l n : ℕ) :
    lNum l n + lNum l (n + 8) = ((l ^ 2 + 2) ^ 2 - 2) * lNum l (n + 4) := by
  simpa [show (2 ^ 3 : ℕ) = 8 by norm_num, show 2 ^ (3 - 1) = 4 by norm_num] using
    lNum_add_two_pow l n (k := 3) (by decide)

/-! ### Concrete sanity checks (Fibonacci and Pell specializations) -/

/-- Fibonacci sanity check (`l = 1`): small values, `lNum_one_eq_fib`, quadratic sum, Binet formula
at `n = 2`, and `k = 2, 3` power-of-two sum relations. -/
example :
    lNum 1 5 = Nat.fib 5 ∧
      lNum 1 2 ^ 2 + lNum 1 3 ^ 2 = lNum 1 5 ∧
      lNum 1 1 + lNum 1 5 = lSeqFactor 1 2 * lNum 1 3 ∧
      lNum 1 0 + lNum 1 8 = lSeqFactor 1 3 * lNum 1 4 ∧
      (lNum 1 2 : ℝ) =
        ((((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 + 4)) / 2) ^ 2 -
          (((1 : ℝ) - Real.sqrt ((1 : ℝ) ^ 2 + 4)) / 2) ^ 2) /
          Real.sqrt ((1 : ℝ) ^ 2 + 4) := by
  refine ⟨lNum_one_eq_fib 5, lNum_sq_add_lNum_succ_sq 1 2,
    lNum_add_two_pow 1 1 (k := 2) (by decide),
    lNum_add_two_pow_of_three_le 1 0 (k := 3) (by decide), by simpa using (lNum_binet 1 2).2⟩

/-- Pell sanity check (`l = 2`): `Int.kPellStdSeq` bridge, divisibility `lNum 2 3 ∣ lNum 2 6`,
`lNum_add_eight`, `coprime_lNum_succ`, and `lucasV` bridge for `lSeqFactor`. -/
example :
    (lNum 2 4 : ℤ) = Int.kPellStdSeq 2 4 ∧
      lNum 2 3 ∣ lNum 2 6 ∧
      lNum 2 1 + lNum 2 9 = ((2 ^ 2 + 2) ^ 2 - 2) * lNum 2 5 ∧
      Nat.Coprime (lNum 2 4) (lNum 2 5) ∧
      (lSeqFactor 2 3 : ℤ) = lucasV (2 : ℤ) (-1) 4 := by
  refine ⟨lNum_two_eq_kPell 4, lNum_dvd_of_dvd 2 (by decide : 3 ∣ 6),
    lNum_add_eight 2 1, coprime_lNum_succ 2 4, ?_⟩
  rw [cast_lSeqFactor_eq_lucasV (R := ℤ) 2 (k := 3) (by decide)]
  norm_num

end Papers.arxiv_1807_05601
