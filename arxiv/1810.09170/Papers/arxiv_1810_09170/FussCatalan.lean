module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "The Hessenberg matrices and
   Catalan and its generalized numbers", arXiv:1810.09170, https://arxiv.org/abs/1810.09170.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.RationalDyck
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_1810_09170.Defs
public import PaperLib.Combinatorics.LatticePath.Bizley

/-!
# The $k$-Fuss--Catalan Numbers and Normalized Hessenberg Determinants

Formalizes Section 2 of Jishe Feng's *The Hessenberg matrices and Catalan and its generalized
numbers* (`arXiv:1810.09170`), establishing the normalized upper Hessenberg determinantal
representation of the $k$-Fuss--Catalan numbers $F_n^{(k)} = \frac{1}{kn + 1} \binom{(k+1)n}{n}$
via Theorem 1 (Krattenthaler / Kreweras lattice-path determinant), its specializations to ternary
numbers ($k = 2$) and Catalan numbers ($k = 1$), and all explicit determinantal and numerical
examples from Sections 1--2.

## Main declarations

- `Papers.arxiv_1810_09170.FussCatalanPath`: $k$-Fuss--Catalan paths of length $n$ from
  `(0, 0)` to `(n, k * n)` staying weakly below `y = k * x`, instantiated as the canonical
  `Combinatorics.RationalDyckPath 1 k n`.
- `Papers.arxiv_1810_09170.fussCatalanPathEquivBounded`: explicit bijection between
  `FussCatalanPath k n` (`n > 0`) and Theorem 1's `Combinatorics.BoundedLatticePath` from `(0, 0)`
  to `(n, k * (n - 1))` with upper boundary `fussCatalanUpperBound k n` and lower boundary `0`.
- `Papers.arxiv_1810_09170.card_fussCatalanPath_eq_det_via_theorem1`: enumerates
  `FussCatalanPath k n` by `(fussCatalanHessenbergMatrix k n).det` directly via
  `fussCatalanPathEquivBounded` and `theorem1_krattenthaler_lattice_path_det`.
- `Papers.arxiv_1810_09170.theorem2_fussCatalan_det_nat`,
  `Papers.arxiv_1810_09170.theorem2_fussCatalan_det`,
  `Papers.arxiv_1810_09170.theorem2_fussCatalan_det_rat`,
  `Papers.arxiv_1810_09170.mul_det_fussCatalanHessenbergMatrix`: Theorem 2 in integer, combined
  path-enumeration, rational-division, and cleared-denominator forms.
- `Papers.arxiv_1810_09170.ternary_det`, `Papers.arxiv_1810_09170.ternary_det_rat`,
  `Papers.arxiv_1810_09170.ternary_matrix_apply`: ternary ($k = 2$) determinantal identities.
- `Papers.arxiv_1810_09170.catalan_det`, `Papers.arxiv_1810_09170.catalan_det_rat`,
  `Papers.arxiv_1810_09170.catalan_matrix_apply`: Catalan ($k = 1$) determinantal identities.
- Explicit Catalan matrix evaluations $C_1, \dots, C_4$, the Catalan sequence $C_0, \dots,
  C_{10}$, the ternary ($k = 2$) sequence for $n = 1, \dots, 10$, and the $k = 3$ Fuss--Catalan
  sequence for $n = 1, \dots, 10$, all verified against `(fussCatalanHessenbergMatrix k n).det`
  under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1810.09170`):
- Section 1 (lines 115--123): Catalan numbers $C_n$ and sequence $C_0, \dots, C_{10}$.
- Section 2, Theorem 2 and proof (lines 158--191): `FussCatalanPath`,
  `fussCatalanPathEquivBounded`, `card_fussCatalanPath_eq_det_via_theorem1`,
  `theorem2_fussCatalan_det_nat`, `theorem2_fussCatalan_det`, `theorem2_fussCatalan_det_rat`,
  `mul_det_fussCatalanHessenbergMatrix`.
- Section 2, $k = 3$ illustration (lines 208--213): `fussCatalan_three_det_list`.
- Section 2, ternary specialization $k = 2$ (lines 215--233): `ternary_det`, `ternary_det_rat`,
  `ternary_matrix_apply`, `ternary_det_list`.
- Section 2, Catalan specialization $k = 1$ (lines 235--276): `catalan_det`, `catalan_det_rat`,
  `catalan_matrix_apply`, `catalan_matrix_one_eq`..`catalan_matrix_four_eq`,
  `catalan_det_one`..`catalan_det_four`, `catalan_det_list`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1810_09170

open Combinatorics Matrix PaperLib

/-! ### Section 2: $k$-Fuss--Catalan Paths and Theorem 1 Bijection -/

section FussCatalanPaths

/-- A $k$-Fuss--Catalan path of length `n`: an East--North lattice path from `(0, 0)` to
`(n, k * n)` staying weakly below `y = k * x`, realized on the canonical
`Combinatorics.RationalDyckPath 1 k n` carrier. -/
abbrev FussCatalanPath (k n : ℕ) : Type :=
  Combinatorics.RationalDyckPath 1 k n

/-- Helper equivalence identifying bounded monotone tuples under `t ↦ k * t / 1` on `Fin (1 * n)`
with bounded monotone tuples under `fussCatalanUpperBound k n` on `Fin n`. -/
private def monotoneTupleOneEquiv (k n : ℕ) :
    BoundedMonotoneTuple (fun t : Fin (1 * n) ↦ ((k * t.val / 1 : ℕ) : ℤ)) 0 ≃
      BoundedMonotoneTuple (fussCatalanUpperBound k n) 0 where
  toFun y :=
    ⟨fun i ↦ y.1 (Fin.cast (one_mul n).symm i),
      fun _ _ hij ↦ y.2.1 (Fin.le_def.mpr hij),
      fun i ↦ by
        simpa [fussCatalanUpperBound_apply] using y.2.2 (Fin.cast (one_mul n).symm i)⟩
  invFun y :=
    ⟨fun t ↦ y.1 (Fin.cast (one_mul n) t),
      fun _ _ ht ↦ y.2.1 (Fin.le_def.mpr ht),
      fun t ↦ by
        simpa [fussCatalanUpperBound_apply] using y.2.2 (Fin.cast (one_mul n) t)⟩
  left_inv y := by
    apply Subtype.ext
    funext t
    simp
  right_inv y := by
    apply Subtype.ext
    funext i
    simp

/-- Explicit bijection between $k$-Fuss--Catalan paths of positive length `n` (from `(0, 0)` to
`(n, k * n)` staying weakly below `y = k * x`) and height-bounded East--North lattice paths from
`(0, 0)` to `(n, k * (n - 1))` with upper boundary `a i = k * i` and lower boundary `0`.

Geometrically, the two path families share the exact same weakly increasing East-step heights
`0 ≤ y_0 ≤ ⋯ ≤ y_{n-1}` with `y_i ≤ k * i`; passing between them simply trims or appends the
forced final `k` North steps from `(n, k * (n - 1))` to `(n, k * n)`. -/
def fussCatalanPathEquivBounded {k n : ℕ} (hn : 0 < n) :
    FussCatalanPath k n ≃ BoundedLatticePath hn (fussCatalanUpperBound k n) 0 :=
  ((rationalDyckPathEquivMonotone Nat.zero_lt_one k n).trans (monotoneTupleOneEquiv k n)).trans
    (boundedLatticePathEquivMonotone hn (monotone_fussCatalanUpperBound k n) monotone_const
      (fussCatalanUpperBound_nonneg k n)).symm

/-- `fussCatalanPathEquivBounded` preserves every East-step height `eastHeight i`. -/
theorem fussCatalanPathEquivBounded_eastHeight {k n : ℕ} (hn : 0 < n)
    (P : FussCatalanPath k n) (i : Fin n) :
    (fussCatalanPathEquivBounded hn P).1.eastHeight ⟨i.val, by omega⟩ =
      P.1.eastHeight ⟨i.val, by omega⟩ := by
  have h1 := boundedLatticePathEquivMonotone_apply hn (monotone_fussCatalanUpperBound k n)
    monotone_const (fussCatalanUpperBound_nonneg k n) (fussCatalanPathEquivBounded hn P) i
  rw [← h1]
  change (((boundedLatticePathEquivMonotone hn (monotone_fussCatalanUpperBound k n) monotone_const
    (fussCatalanUpperBound_nonneg k n))
      ((boundedLatticePathEquivMonotone hn (monotone_fussCatalanUpperBound k n) monotone_const
        (fussCatalanUpperBound_nonneg k n)).symm
        (monotoneTupleOneEquiv k n (rationalDyckPathEquivMonotone Nat.zero_lt_one k n P)))).1 i) =
    P.1.eastHeight ⟨i.val, by omega⟩
  rw [Equiv.apply_symm_apply]
  rfl

/-- For every `k : ℕ` and positive `n`, the number of $k$-Fuss--Catalan paths of length `n` equals
`(fussCatalanHessenbergMatrix k n).det`, proved directly by transporting cardinality across
`fussCatalanPathEquivBounded` and applying Krattenthaler's lattice-path determinant theorem. -/
theorem card_fussCatalanPath_eq_det_via_theorem1 (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (Fintype.card (FussCatalanPath k n) : ℤ) = (fussCatalanHessenbergMatrix k n).det := by
  rw [Fintype.card_congr (fussCatalanPathEquivBounded hn)]
  rw [fussCatalanHessenbergMatrix_def]
  exact theorem1_krattenthaler_lattice_path_det hn (monotone_fussCatalanUpperBound k n)
    monotone_const (fussCatalanUpperBound_nonneg k n)

end FussCatalanPaths

/-! ### Determinantal Formula for $k$-Fuss--Catalan Numbers -/

section Theorem2

/-- Unrestricted natural-number form of the determinantal identity for $k$-Fuss--Catalan numbers:
for all `k n : ℕ`, `Nat.fussCatalan k n` equals the determinant of the `n × n` normalized upper
Hessenberg binomial matrix `fussCatalanHessenbergMatrix k n`. -/
theorem theorem2_fussCatalan_det_nat (k n : ℕ) :
    (Nat.fussCatalan k n : ℤ) = (fussCatalanHessenbergMatrix k n).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.fussCatalan_zero_right]
  · rw [← card_rationalDyckPath_one_eq_fussCatalan k n]
    exact card_fussCatalanPath_eq_det_via_theorem1 k hn

/-- For all `k n : ℕ`, the number of $k$-Fuss--Catalan paths of length `n`, the
$k$-Fuss--Catalan number `Nat.fussCatalan k n`, and the determinant of
`fussCatalanHessenbergMatrix k n` all coincide. -/
theorem theorem2_fussCatalan_det (k n : ℕ) :
    (Fintype.card (FussCatalanPath k n) : ℤ) = (Nat.fussCatalan k n : ℤ) ∧
      (Nat.fussCatalan k n : ℤ) = (fussCatalanHessenbergMatrix k n).det := by
  have hcard : (Fintype.card (FussCatalanPath k n) : ℤ) = (Nat.fussCatalan k n : ℤ) := by
    exact_mod_cast card_rationalDyckPath_one_eq_fussCatalan k n
  exact ⟨hcard, theorem2_fussCatalan_det_nat k n⟩

/-- Cleared-denominator integer identity for $k$-Fuss--Catalan Hessenberg determinants:
`(k * n + 1) * det (fussCatalanHessenbergMatrix k n) = ((k + 1) * n).choose n`. -/
theorem mul_det_fussCatalanHessenbergMatrix (k n : ℕ) :
    ((k * n + 1 : ℕ) : ℤ) * (fussCatalanHessenbergMatrix k n).det =
      (((k + 1) * n).choose n : ℤ) := by
  rw [← theorem2_fussCatalan_det_nat k n]
  exact_mod_cast Nat.mul_fussCatalan_eq_choose k n

/-- Rational-division determinantal identity for $k$-Fuss--Catalan numbers: for all `k n : ℕ`,
`1 / (k * n + 1) * ((k + 1) * n).choose n = (fussCatalanHessenbergMatrix k n).det` in `ℚ`. -/
theorem theorem2_fussCatalan_det_rat (k n : ℕ) :
    (1 : ℚ) / ((k * n + 1 : ℕ) : ℚ) * (((k + 1) * n).choose n : ℚ) =
      ((fussCatalanHessenbergMatrix k n).det : ℚ) := by
  have hmul : (((k * n + 1 : ℕ) : ℚ)) * ((fussCatalanHessenbergMatrix k n).det : ℚ) =
      (((k + 1) * n).choose n : ℚ) := by
    exact_mod_cast mul_det_fussCatalanHessenbergMatrix k n
  have hne : ((k * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [one_div, ← hmul, inv_mul_cancel_left₀ hne]

end Theorem2

/-! ### Ternary ($k = 2$) and Catalan ($k = 1$) Specializations -/

section Specializations

/-- Entry formula for the ternary ($k = 2$) normalized upper Hessenberg matrix:
`(i, j)`-entry equals `Int.posChoose (2 * i + 1) (j - i + 1)`. -/
theorem ternary_matrix_apply (n : ℕ) (i j : Fin n) :
    fussCatalanHessenbergMatrix 2 n i j =
      Int.posChoose (2 * (i : ℤ) + 1) ((j : ℤ) - (i : ℤ) + 1) := by
  rw [fussCatalanHessenbergMatrix_apply]
  push_cast
  rfl

/-- Determinantal identity for the ternary numbers $T_n = F_n^{(2)}$. -/
theorem ternary_det (n : ℕ) :
    (Nat.fussCatalan 2 n : ℤ) = (fussCatalanHessenbergMatrix 2 n).det :=
  theorem2_fussCatalan_det_nat 2 n

/-- Rational-division determinantal identity for the ternary numbers:
`1 / (2 * n + 1) * (3 * n).choose n = det (fussCatalanHessenbergMatrix 2 n)`. -/
theorem ternary_det_rat (n : ℕ) :
    (1 : ℚ) / ((2 * n + 1 : ℕ) : ℚ) * ((3 * n).choose n : ℚ) =
      ((fussCatalanHessenbergMatrix 2 n).det : ℚ) :=
  theorem2_fussCatalan_det_rat 2 n

/-- Entry formula for the Catalan ($k = 1$) normalized upper Hessenberg matrix:
`(i, j)`-entry equals `Int.posChoose (i + 1) (j - i + 1)`. -/
theorem catalan_matrix_apply (n : ℕ) (i j : Fin n) :
    fussCatalanHessenbergMatrix 1 n i j =
      Int.posChoose ((i : ℤ) + 1) ((j : ℤ) - (i : ℤ) + 1) := by
  rw [fussCatalanHessenbergMatrix_apply]
  simp

private theorem fussCatalan_one_left (n : ℕ) : PaperLib.Nat.fussCatalan 1 n = catalan n := by
  rw [← card_rationalDyckPath_one_eq_fussCatalan 1 n, card_rationalDyckPath_one_one_eq_catalan]

/-- Determinantal identity for the Catalan numbers $C_n = F_n^{(1)}$. -/
theorem catalan_det (n : ℕ) :
    (catalan n : ℤ) = (fussCatalanHessenbergMatrix 1 n).det := by
  rw [← fussCatalan_one_left n]
  exact theorem2_fussCatalan_det_nat 1 n

/-- Rational-division determinantal identity for the Catalan numbers:
`1 / (n + 1) * (2 * n).choose n = det (fussCatalanHessenbergMatrix 1 n)`. -/
theorem catalan_det_rat (n : ℕ) :
    (1 : ℚ) / ((n + 1 : ℕ) : ℚ) * ((2 * n).choose n : ℚ) =
      ((fussCatalanHessenbergMatrix 1 n).det : ℚ) := by
  simpa only [one_mul] using theorem2_fussCatalan_det_rat 1 n

end Specializations

/-! ### Explicit Catalan Matrices and Verified Numerical Sequences -/

section ConcreteExamples

/-- Helper rewriting `(fussCatalanHessenbergMatrix k n).det` to the explicit natural-number
quotient `((k + 1) * n).choose n / (k * n + 1)`. -/
private theorem det_fussCatalanHessenbergMatrix_eq_choose_div (k n : ℕ) :
    (fussCatalanHessenbergMatrix k n).det = ((((k + 1) * n).choose n / (k * n + 1) : ℕ) : ℤ) := by
  rw [← theorem2_fussCatalan_det_nat k n, Nat.fussCatalan_def]

/-- Explicit `1 × 1` Catalan Hessenberg matrix: `[1]`. -/
theorem catalan_matrix_one_eq :
    fussCatalanHessenbergMatrix 1 1 = Matrix.of (fun (_ _ : Fin 1) ↦ (1 : ℤ)) := by
  ext i j
  fin_cases i; fin_cases j
  rw [catalan_matrix_apply, Int.posChoose_def, Matrix.of_apply]
  decide

/-- Explicit `2 × 2` Catalan Hessenberg matrix: `[[1, 0], [1, 2]]`. -/
theorem catalan_matrix_two_eq :
    fussCatalanHessenbergMatrix 1 2 =
      Matrix.of fun i j : Fin 2 ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℤ)
        | 0, 1 => 0
        | 1, 0 => 1
        | 1, 1 => 2
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [catalan_matrix_apply, Int.posChoose_def, Matrix.of_apply]; decide)

/-- Explicit `3 × 3` Catalan Hessenberg matrix: `[[1, 0, 0], [1, 2, 1], [0, 1, 3]]`. -/
theorem catalan_matrix_three_eq :
    fussCatalanHessenbergMatrix 1 3 =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℤ)
        | 1, 0 => 1
        | 1, 1 => 2
        | 1, 2 => 1
        | 2, 1 => 1
        | 2, 2 => 3
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [catalan_matrix_apply, Int.posChoose_def, Matrix.of_apply]; decide)

/-- Explicit `4 × 4` Catalan Hessenberg matrix:
`[[1, 0, 0, 0], [1, 2, 1, 0], [0, 1, 3, 3], [0, 0, 1, 4]]`. -/
theorem catalan_matrix_four_eq :
    fussCatalanHessenbergMatrix 1 4 =
      Matrix.of fun i j : Fin 4 ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℤ)
        | 1, 0 => 1
        | 1, 1 => 2
        | 1, 2 => 1
        | 2, 1 => 1
        | 2, 2 => 3
        | 2, 3 => 3
        | 3, 2 => 1
        | 3, 3 => 4
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [catalan_matrix_apply, Int.posChoose_def, Matrix.of_apply]; decide)

/-- Explicit `3 × 3` ternary ($k = 2$) Hessenberg matrix:
`[[1, 0, 0], [1, 3, 3], [0, 1, 5]]`. -/
theorem ternary_matrix_three_eq :
    fussCatalanHessenbergMatrix 2 3 =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => (1 : ℤ)
        | 1, 0 => 1
        | 1, 1 => 3
        | 1, 2 => 3
        | 2, 1 => 1
        | 2, 2 => 5
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [ternary_matrix_apply, Int.posChoose_def, Matrix.of_apply]; decide)

/-- Direct evaluation of the `1 × 1` Catalan Hessenberg determinant: $C_1 = 1$. -/
theorem catalan_det_one : (fussCatalanHessenbergMatrix 1 1).det = 1 := by
  rw [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Direct evaluation of the `2 × 2` Catalan Hessenberg determinant: $C_2 = 2$. -/
theorem catalan_det_two : (fussCatalanHessenbergMatrix 1 2).det = 2 := by
  rw [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Direct evaluation of the `3 × 3` Catalan Hessenberg determinant: $C_3 = 5$. -/
theorem catalan_det_three : (fussCatalanHessenbergMatrix 1 3).det = 5 := by
  rw [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Direct evaluation of the `4 × 4` Catalan Hessenberg determinant: $C_4 = 14$. -/
theorem catalan_det_four : (fussCatalanHessenbergMatrix 1 4).det = 14 := by
  rw [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Verification of the initial Catalan sequence $C_0, \dots, C_{10}$ (OEIS A000108) via the
normalized upper Hessenberg determinants `(fussCatalanHessenbergMatrix 1 n).det`. -/
theorem catalan_det_list :
    (List.range 11).map (fun n ↦ (fussCatalanHessenbergMatrix 1 n).det) =
      [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796] := by
  simp only [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Verification of the Catalan numbers $C_0, \dots, C_{10}$ directly on `catalan`. -/
theorem catalan_list :
    (List.range 11).map catalan =
      [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796] := by
  change (List.range 11).map (fun n ↦ catalan n) = _
  simp only [← fussCatalan_one_left, Nat.fussCatalan_def]
  decide

/-- Verification of the ternary ($k = 2$) Fuss--Catalan sequence for $n = 1, \dots, 10$
(OEIS A001764) via `(fussCatalanHessenbergMatrix 2 n).det`. -/
theorem ternary_det_list :
    (List.range' 1 10).map (fun n ↦ (fussCatalanHessenbergMatrix 2 n).det) =
      [1, 3, 12, 55, 273, 1428, 7752, 43263, 246675, 1430715] := by
  simp only [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Verification of the ternary ($k = 2$) Fuss--Catalan sequence for $n = 1, \dots, 10$ on
`Nat.fussCatalan 2`. -/
theorem ternary_list :
    (List.range' 1 10).map (Nat.fussCatalan 2) =
      [1, 3, 12, 55, 273, 1428, 7752, 43263, 246675, 1430715] := by
  change (List.range' 1 10).map (fun n ↦ Nat.fussCatalan 2 n) = _
  simp only [Nat.fussCatalan_def]
  decide

/-- Verification of the $k = 3$ Fuss--Catalan sequence for $n = 1, \dots, 10$ via
`(fussCatalanHessenbergMatrix 3 n).det`. -/
theorem fussCatalan_three_det_list :
    (List.range' 1 10).map (fun n ↦ (fussCatalanHessenbergMatrix 3 n).det) =
      [1, 4, 22, 140, 969, 7084, 53820, 420732, 3362260, 27343888] := by
  simp only [det_fussCatalanHessenbergMatrix_eq_choose_div]
  decide

/-- Verification of the $k = 3$ Fuss--Catalan sequence for $n = 1, \dots, 10$ on
`Nat.fussCatalan 3`. -/
theorem fussCatalan_three_list :
    (List.range' 1 10).map (Nat.fussCatalan 3) =
      [1, 4, 22, 140, 969, 7084, 53820, 420732, 3362260, 27343888] := by
  change (List.range' 1 10).map (fun n ↦ Nat.fussCatalan 3 n) = _
  simp only [Nat.fussCatalan_def]
  decide

end ConcreteExamples

end Papers.arxiv_1810_09170
