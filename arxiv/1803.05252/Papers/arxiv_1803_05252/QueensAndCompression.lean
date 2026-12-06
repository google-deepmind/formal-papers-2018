module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Gonzalo G. de
   Polavieja, "Algebraic Machine Learning", arXiv:1803.05252 (v1),
   https://arxiv.org/abs/1803.05252. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_05252.Defs
public import PaperLib.Combinatorics.Chessboard.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algebraic Machine Learning: N-Queens Completion, Compression-Error Bounds, and Voting

Formalization of three topics from `arXiv:1803.05252v1` (*Algebraic Machine Learning* by Fernando
Martin-Maroto and Gonzalo G. de Polavieja; pinned to `main.tex`):

1. **Section 5 ($N$-Queens Completion Problem)**: embedding of the $M \times M$ $N$-queens
   completion problem (`QueensConst`, `queensRuleSet`, `queensGameRelSet`) using
   `Combinatorics.Chessboard.queenGraphFin`, structural forcing for non-overlapping atoms
   (`queensRuleSet_atom_forces_solution`), general consistency
   (`queensGameRelSet_consistent_of_solutions`), and the 2-blocked $8 \times 8$ completion at `b4`
   and `d5` (`queensGameRelSet_eight_b4_d5_consistent`) via epoch-12/28 (`tablero8.png`).
2. **Section 3.5 & Appendix E (Compression-Error Theory)**: Bayes test-error tail bounds
   (`bayesTestError_tail_bound`, `bayesTestError_threshold_iff`,
   `bayesTestError_risk_one_threshold`), logarithmic atomization bounds (`log_choose_two_pow_le`,
   `log_choose_three_pow_le`), exact log-compression proportionality inequalities
   (`compression_error_bound_general`, `compression_error_bound_paired`), and $d \times d$
   row-column symmetry refinement (`card_orbit_staircaseGridAtom`,
   `compression_error_bound_symmetric_grid`).
3. **Section 4 (Multi-Atomization Voting & Misses-Cutoff Classifiers)**: `multiAtomizationVotes`,
   `missesCutoff`, monotonicity, zero-error separation, double-counting error bounds, and
   exponential binomial amplification.

## Source correspondence

- `main.tex` Section 3.5 (Eq. (37)), Section 4 (Section 4.1, Table 2, Figures 10--13), Section 5
  (Eq. (43), `tablero8.png`), and Appendix E (Eqs. (76)--(100)).

## Formalization notes

None in this module (`C_x` in Section 5.4 Eq. (43) at `main.tex:6549` is a minor index typo for
`C_y`, already written as `C_y` at `main.tex:6574`). Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1803_05252

universe u v w

/-! ## Section 1: N-Queens Completion Problem (`main.tex` Section 5) -/

/-- Constants for the $M \times M$ $N$-queens completion embedding (`main.tex` Section 5.1--5.6):
square queen constants $Q_{xy}$, square empty constants $E_{xy}$, row constants $R_x$,
column constants $C_y$, auxiliary rule constant $U$, and solution constant $S$. -/
inductive QueensConst (M : ℕ) : Type where
  /-- Queen at square `p = (x, y)` ($Q_{xy}$). -/
  | queen : Fin M × Fin M → QueensConst M
  /-- Empty square at `p = (x, y)` ($E_{xy}$). -/
  | empty : Fin M × Fin M → QueensConst M
  /-- Row indicator for row `x` ($R_x$). -/
  | row : Fin M → QueensConst M
  /-- Column indicator for column `y` ($C_y$). -/
  | col : Fin M → QueensConst M
  /-- Auxiliary constant $U$ enabling attack and row/column completion rules. -/
  | auxU : QueensConst M
  /-- Target solution board constant $S$. -/
  | sol : QueensConst M
  deriving DecidableEq

/-- Singleton term $Q_{xy}$ for a queen at `p`. -/
abbrev qTerm {M : ℕ} (p : Fin M × Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton (.queen p)

/-- Singleton term $E_{xy}$ for an empty square at `p`. -/
abbrev eTerm {M : ℕ} (p : Fin M × Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton (.empty p)

/-- Singleton term $R_x$ for row `x`. -/
abbrev rTerm {M : ℕ} (x : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton (.row x)

/-- Singleton term $C_y$ for column `y`. -/
abbrev cTerm {M : ℕ} (y : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton (.col y)

/-- Singleton term $U$ for the auxiliary constant. -/
abbrev uTerm (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton .auxU

/-- Singleton term $S$ for the solution constant. -/
abbrev sTerm (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.singleton .sol

/-- Term $\bigodot_{i,j} Q_{ij}$ combining all queen constants. -/
def allQueens (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.queen)

/-- Term $\bigodot_{i,j} E_{ij}$ combining all empty-square constants. -/
def allEmpties (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.empty)

/-- Term $\bigodot_i R_i$ combining all row constants. -/
def allRows (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.row)

/-- Term $\bigodot_j C_j$ combining all column constants. -/
def allCols (M : ℕ) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.col)

/-- Term $\bigodot_{(i,j) \neq p} Q_{ij}$ omitting square `p`. -/
def allQueensExcept {M : ℕ} (p : Fin M × Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset ((Finset.univ.erase p).image QueensConst.queen)

/-- Term $\bigodot_{(i,j) \neq p} E_{ij}$ omitting square `p`. -/
def allEmptiesExcept {M : ℕ} (p : Fin M × Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset ((Finset.univ.erase p).image QueensConst.empty)

/-- Term $\bigodot_{i \neq x, j} Q_{ij}$ omitting row `x`. -/
def allQueensExceptRow {M : ℕ} (x : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset
    ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ x).image QueensConst.queen)

/-- Term $\bigodot_{i, j \neq y} Q_{ij}$ omitting column `y`. -/
def allQueensExceptCol {M : ℕ} (y : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset
    ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 ≠ y).image QueensConst.queen)

/-- Term $\bigodot_{i \neq x} E_{iy}$ of empty squares in column `y` other than row `x`. -/
def colEmptiesExcept {M : ℕ} (x y : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset ((Finset.univ.erase x).image fun i ↦ QueensConst.empty (i, y))

/-- Term $\bigodot_{j \neq y} E_{xj}$ of empty squares in row `x` other than column `y`. -/
def rowEmptiesExcept {M : ℕ} (x y : Fin M) : FreeSemilatSup (QueensConst M) :=
  FreeSemilatSup.ofFinset ((Finset.univ.erase y).image fun j ↦ QueensConst.empty (x, j))

lemma allQueens_def (M : ℕ) :
    allQueens M = FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.queen) := by rfl

lemma allEmpties_def (M : ℕ) :
    allEmpties M = FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.empty) := by rfl

lemma allRows_def (M : ℕ) :
    allRows M = FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.row) := by rfl

lemma allCols_def (M : ℕ) :
    allCols M = FreeSemilatSup.ofFinset (Finset.univ.image QueensConst.col) := by rfl

lemma allQueensExcept_def {M : ℕ} (p : Fin M × Fin M) :
    allQueensExcept p =
      FreeSemilatSup.ofFinset ((Finset.univ.erase p).image QueensConst.queen) := by rfl

lemma allEmptiesExcept_def {M : ℕ} (p : Fin M × Fin M) :
    allEmptiesExcept p =
      FreeSemilatSup.ofFinset ((Finset.univ.erase p).image QueensConst.empty) := by rfl

lemma allQueensExceptRow_def {M : ℕ} (x : Fin M) :
    allQueensExceptRow x = FreeSemilatSup.ofFinset
      ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ x).image QueensConst.queen) := by rfl

lemma allQueensExceptCol_def {M : ℕ} (y : Fin M) :
    allQueensExceptCol y = FreeSemilatSup.ofFinset
      ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 ≠ y).image QueensConst.queen) := by rfl

lemma colEmptiesExcept_def {M : ℕ} (x y : Fin M) :
    colEmptiesExcept x y = FreeSemilatSup.ofFinset
      ((Finset.univ.erase x).image fun i ↦ QueensConst.empty (i, y)) := by rfl

lemma rowEmptiesExcept_def {M : ℕ} (x y : Fin M) :
    rowEmptiesExcept x y = FreeSemilatSup.ofFinset
      ((Finset.univ.erase y).image fun j ↦ QueensConst.empty (x, j)) := by rfl

@[simp, grind =] lemma mem_allQueens {M : ℕ} {c : QueensConst M} :
    c ∈ allQueens M ↔ ∃ p, c = .queen p := by
  simp [allQueens_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allEmpties {M : ℕ} {c : QueensConst M} :
    c ∈ allEmpties M ↔ ∃ p, c = .empty p := by
  simp [allEmpties_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allRows {M : ℕ} {c : QueensConst M} :
    c ∈ allRows M ↔ ∃ x, c = .row x := by
  simp [allRows_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allCols {M : ℕ} {c : QueensConst M} :
    c ∈ allCols M ↔ ∃ y, c = .col y := by
  simp [allCols_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allQueensExcept {M : ℕ} {p : Fin M × Fin M} {c : QueensConst M} :
    c ∈ allQueensExcept p ↔ ∃ q, q ≠ p ∧ c = .queen q := by
  simp [allQueensExcept_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allEmptiesExcept {M : ℕ} {p : Fin M × Fin M} {c : QueensConst M} :
    c ∈ allEmptiesExcept p ↔ ∃ q, q ≠ p ∧ c = .empty q := by
  simp [allEmptiesExcept_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allQueensExceptRow {M : ℕ} {x : Fin M} {c : QueensConst M} :
    c ∈ allQueensExceptRow x ↔ ∃ p : Fin M × Fin M, p.1 ≠ x ∧ c = .queen p := by
  simp [allQueensExceptRow_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_allQueensExceptCol {M : ℕ} {y : Fin M} {c : QueensConst M} :
    c ∈ allQueensExceptCol y ↔ ∃ p : Fin M × Fin M, p.2 ≠ y ∧ c = .queen p := by
  simp [allQueensExceptCol_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_colEmptiesExcept {M : ℕ} {x y : Fin M} {c : QueensConst M} :
    c ∈ colEmptiesExcept x y ↔ ∃ i : Fin M, i ≠ x ∧ c = .empty (i, y) := by
  simp [colEmptiesExcept_def, FreeSemilatSup.mem_ofFinset, eq_comm]

@[simp, grind =] lemma mem_rowEmptiesExcept {M : ℕ} {x y : Fin M} {c : QueensConst M} :
    c ∈ rowEmptiesExcept x y ↔ ∃ j : Fin M, j ≠ y ∧ c = .empty (x, j) := by
  simp [rowEmptiesExcept_def, FreeSemilatSup.mem_ofFinset, eq_comm]

/-- The $M \times M$ $N$-queens rule set (`main.tex` Sections 5.2--5.5), encoding attack rules,
row/column queen-addition rules, row/column lower bounds, and independence rules. -/
def queensRuleSet (M : ℕ) : RelSet (QueensConst M) where
  pos :=
    { r |
      (∃ u v : Fin M × Fin M, (Combinatorics.Chessboard.queenGraphFin M).Adj u v ∧
        r = (eTerm v, uTerm M ⊔ qTerm u)) ∨
      (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ colEmptiesExcept x y)) ∨
      (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ rowEmptiesExcept x y)) ∨
      (∃ x y : Fin M, r = (rTerm x ⊔ cTerm y, qTerm (x, y))) }
  neg :=
    { r |
      (∃ x : Fin M, r = (rTerm x, allQueensExceptRow x ⊔ allEmpties M)) ∨
      (∃ y : Fin M, r = (cTerm y, allQueensExceptCol y ⊔ allEmpties M)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, allQueensExcept p ⊔ allEmpties M)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, allEmptiesExcept p ⊔ allQueens M)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ eTerm p)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ qTerm p)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) }

lemma queensRuleSet_def (M : ℕ) :
    queensRuleSet M =
      ⟨{ r |
          (∃ u v : Fin M × Fin M, (Combinatorics.Chessboard.queenGraphFin M).Adj u v ∧
            r = (eTerm v, uTerm M ⊔ qTerm u)) ∨
          (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ colEmptiesExcept x y)) ∨
          (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ rowEmptiesExcept x y)) ∨
          (∃ x y : Fin M, r = (rTerm x ⊔ cTerm y, qTerm (x, y))) },
        { r |
          (∃ x : Fin M, r = (rTerm x, allQueensExceptRow x ⊔ allEmpties M)) ∨
          (∃ y : Fin M, r = (cTerm y, allQueensExceptCol y ⊔ allEmpties M)) ∨
          (∃ p : Fin M × Fin M, r = (qTerm p, allQueensExcept p ⊔ allEmpties M)) ∨
          (∃ p : Fin M × Fin M, r = (eTerm p, allEmptiesExcept p ⊔ allQueens M)) ∨
          (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ eTerm p)) ∨
          (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ qTerm p)) ∨
          (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) ∨
          (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) }⟩ := by
  unfold queensRuleSet; rfl

@[simp, grind =] lemma mem_queensRuleSet_pos {M : ℕ} {r : OrderRel (QueensConst M)} :
    r ∈ (queensRuleSet M).pos ↔
      (∃ u v : Fin M × Fin M, (Combinatorics.Chessboard.queenGraphFin M).Adj u v ∧
        r = (eTerm v, uTerm M ⊔ qTerm u)) ∨
      (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ colEmptiesExcept x y)) ∨
      (∃ x y : Fin M, r = (qTerm (x, y), uTerm M ⊔ rowEmptiesExcept x y)) ∨
      (∃ x y : Fin M, r = (rTerm x ⊔ cTerm y, qTerm (x, y))) := by
  rw [queensRuleSet_def]; rfl

@[simp, grind =] lemma mem_queensRuleSet_neg {M : ℕ} {r : OrderRel (QueensConst M)} :
    r ∈ (queensRuleSet M).neg ↔
      (∃ x : Fin M, r = (rTerm x, allQueensExceptRow x ⊔ allEmpties M)) ∨
      (∃ y : Fin M, r = (cTerm y, allQueensExceptCol y ⊔ allEmpties M)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, allQueensExcept p ⊔ allEmpties M)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, allEmptiesExcept p ⊔ allQueens M)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ eTerm p)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ qTerm p)) ∨
      (∃ p : Fin M × Fin M, r = (qTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) ∨
      (∃ p : Fin M × Fin M, r = (eTerm p, uTerm M ⊔ allRows M ⊔ allCols M)) := by
  rw [queensRuleSet_def]; rfl

/-- The full $M$-queens completion game relation set with fixed queens `fixed`
(`main.tex` Section 5.6). -/
def queensGameRelSet (M : ℕ) (fixed : Set (Fin M × Fin M)) : RelSet (QueensConst M) where
  pos :=
    (queensRuleSet M).pos ∪
    { r | (∃ p ∈ fixed, r = (qTerm p, sTerm M)) ∨ r = (sTerm M, allEmpties M ⊔ allQueens M) ∨
      (∃ x : Fin M, r = (rTerm x, sTerm M)) ∨ (∃ y : Fin M, r = (cTerm y, sTerm M)) }
  neg :=
    (queensRuleSet M).neg ∪
    { r | ∃ p : Fin M × Fin M, r = (eTerm p ⊔ qTerm p, uTerm M ⊔ sTerm M) }

lemma queensGameRelSet_def (M : ℕ) (fixed : Set (Fin M × Fin M)) :
    queensGameRelSet M fixed =
      ⟨(queensRuleSet M).pos ∪
        { r | (∃ p ∈ fixed, r = (qTerm p, sTerm M)) ∨ r = (sTerm M, allEmpties M ⊔ allQueens M) ∨
          (∃ x : Fin M, r = (rTerm x, sTerm M)) ∨ (∃ y : Fin M, r = (cTerm y, sTerm M)) },
       (queensRuleSet M).neg ∪
        { r | ∃ p : Fin M × Fin M, r = (eTerm p ⊔ qTerm p, uTerm M ⊔ sTerm M) }⟩ := by
  unfold queensGameRelSet; rfl

@[simp, grind =] lemma mem_queensGameRelSet_pos {M : ℕ} {fixed : Set (Fin M × Fin M)}
    {r : OrderRel (QueensConst M)} :
    r ∈ (queensGameRelSet M fixed).pos ↔
      r ∈ (queensRuleSet M).pos ∨ (∃ p ∈ fixed, r = (qTerm p, sTerm M)) ∨
      r = (sTerm M, allEmpties M ⊔ allQueens M) ∨
      (∃ x : Fin M, r = (rTerm x, sTerm M)) ∨ (∃ y : Fin M, r = (cTerm y, sTerm M)) := by
  rw [queensGameRelSet_def]; rfl

@[simp, grind =] lemma mem_queensGameRelSet_neg {M : ℕ} {fixed : Set (Fin M × Fin M)}
    {r : OrderRel (QueensConst M)} :
    r ∈ (queensGameRelSet M fixed).neg ↔
      r ∈ (queensRuleSet M).neg ∨
      ∃ p : Fin M × Fin M, r = (eTerm p ⊔ qTerm p, uTerm M ⊔ sTerm M) := by
  rw [queensGameRelSet_def]; rfl

/-- Valid $M$-queens placement `f : Fin M → Fin M` (queen in row `i` at column `f i`): distinct
rows have non-adjacent positions in `Combinatorics.Chessboard.queenGraphFin M`. -/
def IsValidQueensSol (M : ℕ) (f : Fin M → Fin M) : Prop :=
  ∀ i j : Fin M, i ≠ j → ¬ (Combinatorics.Chessboard.queenGraphFin M).Adj (i, f i) (j, f j)

lemma isValidQueensSol_def (M : ℕ) (f : Fin M → Fin M) :
    IsValidQueensSol M f =
      ∀ i j : Fin M, i ≠ j →
        ¬ (Combinatorics.Chessboard.queenGraphFin M).Adj (i, f i) (j, f j) := by
  unfold IsValidQueensSol; rfl

@[simp, grind =] lemma isValidQueensSol_iff (M : ℕ) (f : Fin M → Fin M) :
    IsValidQueensSol M f ↔
      ∀ i j : Fin M, i ≠ j →
        ¬ (Combinatorics.Chessboard.queenGraphFin M).Adj (i, f i) (j, f j) :=
  Iff.rfl

/-- Arithmetic characterization of `IsValidQueensSol` avoiding integer subtraction. -/
lemma isValidQueensSol_iff_nat (M : ℕ) (f : Fin M → Fin M) :
    IsValidQueensSol M f ↔
      ∀ i j : Fin M, i ≠ j →
        f i ≠ f j ∧ (i : ℕ) + (f j : ℕ) ≠ (j : ℕ) + (f i : ℕ) ∧
          (i : ℕ) + (f i : ℕ) ≠ (j : ℕ) + (f j : ℕ) := by
  rw [isValidQueensSol_iff]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [Combinatorics.Chessboard.queenGraphFin_adj,
    Combinatorics.Chessboard.queenAdj_iff_sub_or_add]
  dsimp only
  have hne : ((i : ℤ), (f i : ℤ)) ≠ ((j : ℤ), (f j : ℤ)) :=
    fun h ↦ hij (Fin.ext (Int.ofNat.inj (congrArg Prod.fst h)))
  have hrow : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
  constructor
  · intro h
    refine ⟨fun hf ↦ h ⟨hne, Or.inr (Or.inl (congrArg (Int.ofNat ∘ Fin.val) hf))⟩, ?_, ?_⟩
    · intro h1; exact h ⟨hne, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · intro h1; exact h ⟨hne, Or.inr (Or.inr (Or.inr (by omega)))⟩
  · rintro ⟨hcol, hsub, hadd⟩ ⟨_, h2 | h2 | h2 | h2⟩
    · exact hrow h2
    · exact hcol (Fin.ext (Int.ofNat.inj h2))
    · exact hsub (by omega)
    · exact hadd (by omega)

instance instDecidablePredIsValidQueensSol (M : ℕ) : DecidablePred (IsValidQueensSol M) :=
  fun f ↦ decidable_of_iff' _ (isValidQueensSol_iff_nat M f)

/-- Every valid $M$-queens solution is injective (hence a bijection on `Fin M`). -/
theorem IsValidQueensSol.injective {M : ℕ} {f : Fin M → Fin M} (hf : IsValidQueensSol M f) :
    Function.Injective f := by
  intro i j hfeq
  by_contra hij
  exact ((isValidQueensSol_iff_nat M f).mp hf i j hij).1 hfeq

/-- Every valid $M$-queens solution is surjective on `Fin M`. -/
theorem IsValidQueensSol.surjective {M : ℕ} {f : Fin M → Fin M} (hf : IsValidQueensSol M f) :
    Function.Surjective f :=
  Finite.injective_iff_surjective.mp hf.injective

private lemma queensRuleSet_attack_queen {M : ℕ} {A : Type u}
    (mod : AtomizedModel (QueensConst M) A) (hmod : mod.Models (queensRuleSet M))
    {p q : Fin M × Fin M} {α : A} (hE : α ∈ mod.constAtoms (.empty p))
    (hU : α ∉ mod.constAtoms .auxU)
    (hadj : (Combinatorics.Chessboard.queenGraphFin M).Adj p q) :
    α ∈ mod.constAtoms (.queen q) := by
  rw [AtomizedModel.models_iff] at hmod
  have hα : α ∈ mod.termAtoms (uTerm M ⊔ qTerm q) :=
    (AtomizedModel.modelLe_iff mod).mp
      (hmod.1 (eTerm p, uTerm M ⊔ qTerm q)
        (mem_queensRuleSet_pos.mpr (Or.inl ⟨q, p, hadj.symm, rfl⟩)))
      (by rw [AtomizedModel.termAtoms_singleton]; exact hE)
  rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
    AtomizedModel.termAtoms_singleton, Set.mem_union] at hα
  exact hα.resolve_left hU

private lemma queensRuleSet_row_empty {M : ℕ} {A : Type u}
    (mod : AtomizedModel (QueensConst M) A) (hmod : mod.Models (queensRuleSet M))
    {i y : Fin M} {α : A} (hQ : α ∈ mod.constAtoms (.queen (i, y)))
    (hU : α ∉ mod.constAtoms .auxU) :
    ∃ j : Fin M, j ≠ y ∧ α ∈ mod.constAtoms (.empty (i, j)) := by
  rw [AtomizedModel.models_iff] at hmod
  have hα : α ∈ mod.termAtoms (uTerm M ⊔ rowEmptiesExcept i y) :=
    (AtomizedModel.modelLe_iff mod).mp
      (hmod.1 (qTerm (i, y), uTerm M ⊔ rowEmptiesExcept i y)
        (mem_queensRuleSet_pos.mpr (Or.inr (Or.inr (Or.inl ⟨i, y, rfl⟩)))))
      (by rw [AtomizedModel.termAtoms_singleton]; exact hQ)
  rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
    AtomizedModel.mem_termAtoms] at hα
  rcases hα with hαU | ⟨c, hc, hαc⟩
  · exact absurd hαU hU
  · rw [mem_rowEmptiesExcept] at hc; rcases hc with ⟨j, hjy, rfl⟩; exact ⟨j, hjy, hαc⟩

private lemma queensRuleSet_col_empty {M : ℕ} {A : Type u}
    (mod : AtomizedModel (QueensConst M) A) (hmod : mod.Models (queensRuleSet M))
    {x j : Fin M} {α : A} (hQ : α ∈ mod.constAtoms (.queen (x, j)))
    (hU : α ∉ mod.constAtoms .auxU) :
    ∃ i : Fin M, i ≠ x ∧ α ∈ mod.constAtoms (.empty (i, j)) := by
  rw [AtomizedModel.models_iff] at hmod
  have hα : α ∈ mod.termAtoms (uTerm M ⊔ colEmptiesExcept x j) :=
    (AtomizedModel.modelLe_iff mod).mp
      (hmod.1 (qTerm (x, j), uTerm M ⊔ colEmptiesExcept x j)
        (mem_queensRuleSet_pos.mpr (Or.inr (Or.inl ⟨x, j, rfl⟩))))
      (by rw [AtomizedModel.termAtoms_singleton]; exact hQ)
  rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
    AtomizedModel.mem_termAtoms] at hα
  rcases hα with hαU | ⟨c, hc, hαc⟩
  · exact absurd hαU hU
  · rw [mem_colEmptiesExcept] at hc; rcases hc with ⟨i, hix, rfl⟩; exact ⟨i, hix, hαc⟩

/-- In any atomized model of `queensRuleSet M`, an atom `α ∈ E_{xy} \ U` forces `α ∈ Q_{ij}` at
every square `(i, j)` attacking `(x, y)` and at least one empty witness in every other row and
column (`main.tex` Section 5.5). -/
theorem queensRuleSet_atom_forces_row_col {M : ℕ} {A : Type u}
    (mod : AtomizedModel (QueensConst M) A) (hmod : mod.Models (queensRuleSet M))
    {x y : Fin M} {α : A} (hE : α ∈ mod.constAtoms (.empty (x, y)))
    (hU : α ∉ mod.constAtoms .auxU) :
    (∀ p : Fin M × Fin M, (Combinatorics.Chessboard.queenGraphFin M).Adj (x, y) p →
      α ∈ mod.constAtoms (.queen p)) ∧
    (∀ i : Fin M, i ≠ x → ∃ j : Fin M, j ≠ y ∧ α ∈ mod.constAtoms (.empty (i, j))) ∧
    (∀ j : Fin M, j ≠ y → ∃ i : Fin M, i ≠ x ∧ α ∈ mod.constAtoms (.empty (i, j))) := by
  refine ⟨fun p hadj ↦ queensRuleSet_attack_queen mod hmod hE hU hadj, fun i hix ↦ ?_,
    fun j hjy ↦ ?_⟩
  · have hadj : (Combinatorics.Chessboard.queenGraphFin M).Adj (x, y) (i, y) := by
      rw [Combinatorics.Chessboard.queenGraphFin_adj, Combinatorics.Chessboard.queenAdj_def]
      exact ⟨fun h ↦ hix (Fin.ext (Int.ofNat.inj (congrArg Prod.fst h))).symm,
        Or.inr (Or.inl rfl)⟩
    exact queensRuleSet_row_empty mod hmod (queensRuleSet_attack_queen mod hmod hE hU hadj) hU
  · have hadj : (Combinatorics.Chessboard.queenGraphFin M).Adj (x, y) (x, j) := by
      rw [Combinatorics.Chessboard.queenGraphFin_adj, Combinatorics.Chessboard.queenAdj_def]
      exact ⟨fun h ↦ hjy (Fin.ext (Int.ofNat.inj (congrArg Prod.snd h))).symm, Or.inl rfl⟩
    exact queensRuleSet_col_empty mod hmod (queensRuleSet_attack_queen mod hmod hE hU hadj) hU

/-- **Structural forcing theorem** (`main.tex` Section 5.5): in any atomized model of
`queensRuleSet M`, any non-overlapping atom `α ∈ E_{xy} \ U` forces a complete valid $M$-queens
solution `f` passing through `(x, y)` such that `α ∈ E_{i, f i}` for every row `i`. -/
theorem queensRuleSet_atom_forces_solution {M : ℕ} {A : Type u}
    (mod : AtomizedModel (QueensConst M) A) (hmod : mod.Models (queensRuleSet M))
    {x y : Fin M} {α : A} (hE : α ∈ mod.constAtoms (.empty (x, y)))
    (hU : α ∉ mod.constAtoms .auxU)
    (hdisj : ∀ p : Fin M × Fin M,
      ¬ (α ∈ mod.constAtoms (.empty p) ∧ α ∈ mod.constAtoms (.queen p))) :
    ∃ f : Fin M → Fin M, IsValidQueensSol M f ∧ f x = y ∧
      ∀ i : Fin M, α ∈ mod.constAtoms (.empty (i, f i)) := by
  have hrc := queensRuleSet_atom_forces_row_col mod hmod hE hU
  have hrow : ∀ i : Fin M, ∃ j : Fin M, α ∈ mod.constAtoms (.empty (i, j)) := fun i ↦
    if hix : i = x then ⟨y, hix ▸ hE⟩ else let ⟨j, _, hj⟩ := hrc.2.1 i hix; ⟨j, hj⟩
  choose f hfE using hrow
  refine ⟨f, fun i j _ hadj ↦ hdisj (j, f j)
    ⟨hfE j, queensRuleSet_attack_queen mod hmod (hfE i) hU hadj⟩, ?_, hfE⟩
  by_contra hne
  have hadj : (Combinatorics.Chessboard.queenGraphFin M).Adj (x, y) (x, f x) := by
    rw [Combinatorics.Chessboard.queenGraphFin_adj, Combinatorics.Chessboard.queenAdj_def]
    exact ⟨fun h ↦ hne (Fin.ext (Int.ofNat.inj (congrArg Prod.snd h))).symm, Or.inl rfl⟩
  exact hdisj (x, f x) ⟨hfE x, hrc.1 (x, f x) hadj⟩

/-- For `M = 2, 3, 4`, no valid $M$-queens solution places a queen at `(0, 0)`. -/
theorem no_validQueensSol_small_zero :
    (¬ ∃ f : Fin 2 → Fin 2, IsValidQueensSol 2 f ∧ f 0 = 0) ∧
    (¬ ∃ f : Fin 3 → Fin 3, IsValidQueensSol 3 f ∧ f 0 = 0) ∧
    (¬ ∃ f : Fin 4 → Fin 4, IsValidQueensSol 4 f ∧ f 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf, hf0⟩
    have h := (isValidQueensSol_iff_nat 2 f).mp hf
    have h01 := h 0 1 (by decide)
    omega
  · rintro ⟨f, hf, hf0⟩
    have h := (isValidQueensSol_iff_nat 3 f).mp hf
    have h01 := h 0 1 (by decide)
    have h02 := h 0 2 (by decide)
    have h12 := h 1 2 (by decide)
    omega
  · rintro ⟨f, hf, hf0⟩
    have h := (isValidQueensSol_iff_nat 4 f).mp hf
    have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
    have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
    omega

/-- Unconditional inconsistency of `queensRuleSet M` for `M = 1, 2, 3`. -/
theorem not_consistent_queensRuleSet_small :
    ¬ (queensRuleSet 1).Consistent ∧ ¬ (queensRuleSet 2).Consistent ∧
      ¬ (queensRuleSet 3).Consistent := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RelSet.consistent_iff_exists_atomizedModel]
    rintro ⟨A, mod, hmod⟩
    rw [AtomizedModel.models_iff] at hmod
    have hneg := hmod.2 (qTerm (0, 0), uTerm 1 ⊔ eTerm (0, 0))
      (mem_queensRuleSet_neg.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(0, 0), rfl⟩))))))
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_sup,
      AtomizedModel.termAtoms_singleton, Set.not_subset, Set.mem_union, not_or] at hneg
    rcases hneg with ⟨α, hQ, hU, _⟩
    have hpos := (AtomizedModel.modelLe_iff mod).mp
      (hmod.1 (qTerm (0, 0), uTerm 1 ⊔ rowEmptiesExcept 0 0)
        (mem_queensRuleSet_pos.mpr (Or.inr (Or.inr (Or.inl ⟨0, 0, rfl⟩)))))
    have hα : α ∈ mod.termAtoms (uTerm 1 ⊔ rowEmptiesExcept 0 0) := by
      apply hpos; rw [AtomizedModel.termAtoms_singleton]; exact hQ
    rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
      AtomizedModel.mem_termAtoms] at hα
    rcases hα with hαU | ⟨c, hc, _⟩
    · exact hU hαU
    · rw [mem_rowEmptiesExcept] at hc; rcases hc with ⟨j, hj, _⟩; exact hj (Fin.ext (by omega))
  · rw [RelSet.consistent_iff_exists_atomizedModel]
    rintro ⟨A, mod, hmod⟩
    have hmod' := hmod
    rw [AtomizedModel.models_iff] at hmod
    have hneg := hmod.2 (eTerm (0, 0), uTerm 2 ⊔ qTerm (0, 0))
      (mem_queensRuleSet_neg.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(0, 0), rfl⟩)))))))
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_sup,
      AtomizedModel.termAtoms_singleton, Set.not_subset, Set.mem_union, not_or] at hneg
    rcases hneg with ⟨α, hE, hU, hQ⟩
    obtain ⟨j, hj0, hE1j⟩ := (queensRuleSet_atom_forces_row_col mod hmod' hE hU).2.1 1 (by decide)
    have hj1 : j = 1 := by omega
    subst hj1
    exact hQ (queensRuleSet_attack_queen mod hmod' hE1j hU (by decide))
  · rw [RelSet.consistent_iff_exists_atomizedModel]
    rintro ⟨A, mod, hmod⟩
    have hmod' := hmod
    rw [AtomizedModel.models_iff] at hmod
    have hneg := hmod.2 (eTerm (1, 1), uTerm 3 ⊔ qTerm (1, 1))
      (mem_queensRuleSet_neg.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(1, 1), rfl⟩)))))))
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_sup,
      AtomizedModel.termAtoms_singleton, Set.not_subset, Set.mem_union, not_or] at hneg
    rcases hneg with ⟨α, hE, hU, hQ⟩
    obtain ⟨j, _, hE0j⟩ := (queensRuleSet_atom_forces_row_col mod hmod' hE hU).2.1 0 (by decide)
    have hadj : (Combinatorics.Chessboard.queenGraphFin 3).Adj (0, j) (1, 1) := by
      fin_cases j <;> decide
    exact hQ (queensRuleSet_attack_queen mod hmod' hE0j hU hadj)

private inductive QueensModelAtom (M : ℕ) : Type where
  | solAtom : {f : Fin M → Fin M // IsValidQueensSol M f} → QueensModelAtom M
  | rowAtom : Fin M → QueensModelAtom M
  | colAtom : Fin M → QueensModelAtom M
  | queenAtom : Fin M × Fin M → QueensModelAtom M
  | emptyAtom : Fin M × Fin M → QueensModelAtom M

private def queensCanonicalPred (M : ℕ) (fixed : Set (Fin M × Fin M))
    (c : QueensConst M) (α : QueensModelAtom M) : Prop :=
  match α, c with
  | .solAtom f, .queen p => f.1 p.1 ≠ p.2
  | .solAtom f, .empty p => f.1 p.1 = p.2
  | .solAtom f, .sol => ¬ (∀ p ∈ fixed, f.1 p.1 = p.2)
  | .solAtom _, _ => False
  | .rowAtom x, .queen p => p.1 = x
  | .rowAtom x, .row i => i = x
  | .rowAtom _, .auxU | .rowAtom _, .sol => True
  | .rowAtom _, _ => False
  | .colAtom y, .queen p => p.2 = y
  | .colAtom y, .col j => j = y
  | .colAtom _, .auxU | .colAtom _, .sol => True
  | .colAtom _, _ => False
  | .queenAtom q, .queen p => p = q
  | .queenAtom _, .auxU | .queenAtom _, .sol => True
  | .queenAtom _, _ => False
  | .emptyAtom q, .empty p => p = q
  | .emptyAtom _, .auxU => True
  | .emptyAtom _, _ => False

private noncomputable def queensCanonicalModel (M : ℕ) (fixed : Set (Fin M × Fin M)) :
    AtomizedModel (QueensConst M) (QueensModelAtom M) where
  constAtoms c := Set.ofPred (queensCanonicalPred M fixed c)

private lemma queensCanonicalModel_pos_rules {M : ℕ} (fixed : Set (Fin M × Fin M)) :
    ∀ r ∈ (queensRuleSet M).pos, (queensCanonicalModel M fixed).modelLe r.1 r.2 := by
  intro r hr
  rw [mem_queensRuleSet_pos] at hr
  rcases hr with ⟨u, v, hadj, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · rw [AtomizedModel.modelLe_iff]; intro α hα
    rw [AtomizedModel.termAtoms_singleton] at hα
    rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
      AtomizedModel.termAtoms_singleton, Set.mem_union]
    dsimp only [queensCanonicalModel] at hα ⊢
    cases α with
    | solAtom f =>
      right; intro hu
      have hne : u.1 ≠ v.1 := by
        intro h1; have h2 : u.2 = v.2 := hu.symm.trans ((congrArg f.1 h1).trans hα)
        exact (Combinatorics.Chessboard.queenGraphFin M).loopless.irrefl v
          ((Prod.ext h1 h2) ▸ hadj)
      have hadj' :
          (Combinatorics.Chessboard.queenGraphFin M).Adj (u.1, f.1 u.1) (v.1, f.1 v.1) := by
        rw [hu, hα]; exact hadj
      exact f.2 u.1 v.1 hne hadj'
    | emptyAtom _ => exact Or.inl trivial
    | _ => exact False.elim hα
  · rw [AtomizedModel.modelLe_iff]; intro α hα
    rw [AtomizedModel.termAtoms_singleton] at hα
    rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
      AtomizedModel.mem_termAtoms]
    dsimp only [queensCanonicalModel] at hα ⊢
    cases α with
    | solAtom f =>
      obtain ⟨i, hi⟩ := f.2.surjective y
      exact Or.inr ⟨.empty (i, y), mem_colEmptiesExcept.mpr ⟨i, fun h ↦ hα (h ▸ hi), rfl⟩, hi⟩
    | emptyAtom _ => exact False.elim hα
    | _ => exact Or.inl trivial
  · rw [AtomizedModel.modelLe_iff]; intro α hα
    rw [AtomizedModel.termAtoms_singleton] at hα
    rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
      AtomizedModel.mem_termAtoms]
    dsimp only [queensCanonicalModel] at hα ⊢
    cases α with
    | solAtom f =>
      exact Or.inr ⟨.empty (x, f.1 x), mem_rowEmptiesExcept.mpr ⟨f.1 x, hα, rfl⟩, rfl⟩
    | emptyAtom _ => exact False.elim hα
    | _ => exact Or.inl trivial
  · rw [AtomizedModel.modelLe_iff]; intro α hα
    rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
      AtomizedModel.termAtoms_singleton, Set.mem_union] at hα
    rw [AtomizedModel.termAtoms_singleton]
    dsimp only [queensCanonicalModel] at hα ⊢
    cases α with
    | rowAtom _ => rcases hα with h | h <;> [exact h; exact False.elim h]
    | colAtom _ => rcases hα with h | h <;> [exact False.elim h; exact h]
    | _ => rcases hα with h | h <;> exact False.elim h

/-- **General consistency theorem** (`main.tex` Section 5): if `fixed` extends to a valid
$M$-queens solution and every square `(x, y)` lies on a valid solution (`f x = y`) and avoids a
valid solution (`g x ≠ y`), then `queensGameRelSet M fixed` is consistent. -/
theorem queensGameRelSet_consistent_of_solutions (M : ℕ) (fixed : Set (Fin M × Fin M))
    (h_ext : ∃ h : Fin M → Fin M, IsValidQueensSol M h ∧ ∀ p ∈ fixed, h p.1 = p.2)
    (h_cover : ∀ p : Fin M × Fin M, ∃ f : Fin M → Fin M, IsValidQueensSol M f ∧ f p.1 = p.2)
    (h_avoid : ∀ p : Fin M × Fin M, ∃ g : Fin M → Fin M, IsValidQueensSol M g ∧ g p.1 ≠ p.2) :
    (queensGameRelSet M fixed).Consistent := by
  classical
  let mod := queensCanonicalModel M fixed
  apply mod.models_implies_consistent
  rw [AtomizedModel.models_iff]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [mem_queensGameRelSet_pos] at hr
    rcases hr with hrRule | ⟨p, hp, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact queensCanonicalModel_pos_rules fixed r hrRule
    · rw [AtomizedModel.modelLe_iff]; intro α hα
      rw [AtomizedModel.termAtoms_singleton] at hα ⊢
      dsimp only [mod, queensCanonicalModel] at hα ⊢
      cases α with
      | solAtom f => intro hfix; exact hα (hfix p hp)
      | emptyAtom _ => exact False.elim hα
      | _ => trivial
    · rw [AtomizedModel.modelLe_iff]; intro α hα
      rw [AtomizedModel.termAtoms_singleton] at hα
      rw [AtomizedModel.termAtoms_sup, Set.mem_union, AtomizedModel.mem_termAtoms,
        AtomizedModel.mem_termAtoms]
      dsimp only [mod, queensCanonicalModel] at hα ⊢
      cases α with
      | solAtom f =>
        by_cases hM : 0 < M
        · exact Or.inl ⟨.empty (⟨0, hM⟩, f.1 ⟨0, hM⟩),
            mem_allEmpties.mpr ⟨(⟨0, hM⟩, f.1 ⟨0, hM⟩), rfl⟩, rfl⟩
        · exact (hα fun p _ ↦ (hM (Nat.zero_lt_of_ne_zero fun _ ↦ by
            have := p.1.isLt; omega)).elim).elim
      | rowAtom x => exact Or.inr ⟨.queen (x, x), mem_allQueens.mpr ⟨(x, x), rfl⟩, rfl⟩
      | colAtom y => exact Or.inr ⟨.queen (y, y), mem_allQueens.mpr ⟨(y, y), rfl⟩, rfl⟩
      | queenAtom p => exact Or.inr ⟨.queen p, mem_allQueens.mpr ⟨p, rfl⟩, rfl⟩
      | emptyAtom _ => exact False.elim hα
    · rw [AtomizedModel.modelLe_iff]; intro α hα
      rw [AtomizedModel.termAtoms_singleton] at hα ⊢
      dsimp only [mod, queensCanonicalModel] at hα ⊢
      cases α with | rowAtom _ => trivial | _ => exact False.elim hα
    · rw [AtomizedModel.modelLe_iff]; intro α hα
      rw [AtomizedModel.termAtoms_singleton] at hα ⊢
      dsimp only [mod, queensCanonicalModel] at hα ⊢
      cases α with | colAtom _ => trivial | _ => exact False.elim hα
  · rw [mem_queensGameRelSet_neg] at hr
    have hdisc {a b : FreeSemilatSup (QueensConst M)} (α : QueensModelAtom M)
        (ha : α ∈ mod.termAtoms a) (hb : α ∉ mod.termAtoms b) : ¬ mod.modelLe a b :=
      (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mpr
        ⟨α, (AtomizedModel.mem_discriminant _).mpr ⟨ha, hb⟩⟩
    rcases hr with hrRule | ⟨p, rfl⟩
    · rw [mem_queensRuleSet_neg] at hrRule
      have hnotRC : ∀ f, .solAtom f ∉ mod.termAtoms (uTerm M ⊔ allRows M ⊔ allCols M) := by
        intro f h
        simp only [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton, Set.mem_union,
          AtomizedModel.mem_termAtoms] at h
        dsimp only [mod, queensCanonicalModel] at h
        rcases h with (h | ⟨c, hc, hα⟩) | ⟨c, hc, hα⟩
        · exact h
        · obtain ⟨x, rfl⟩ := mem_allRows.mp hc; exact hα
        · obtain ⟨y, rfl⟩ := mem_allCols.mp hc; exact hα
      rcases hrRule with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ |
          ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
      · refine (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mpr ⟨.rowAtom x, ?_⟩
        simp only [AtomizedModel.mem_discriminant, AtomizedModel.termAtoms_sup,
          AtomizedModel.termAtoms_singleton, Set.mem_union, AtomizedModel.mem_termAtoms, not_or]
        dsimp only [mod, queensCanonicalModel]; refine ⟨rfl, ?_, ?_⟩ <;> rintro ⟨c, hc, hα⟩
        · obtain ⟨p, hpx, rfl⟩ := mem_allQueensExceptRow.mp hc; exact hpx hα
        · obtain ⟨p, rfl⟩ := mem_allEmpties.mp hc; exact hα
      · refine (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mpr ⟨.colAtom y, ?_⟩
        simp only [AtomizedModel.mem_discriminant, AtomizedModel.termAtoms_sup,
          AtomizedModel.termAtoms_singleton, Set.mem_union, AtomizedModel.mem_termAtoms, not_or]
        dsimp only [mod, queensCanonicalModel]; refine ⟨rfl, ?_, ?_⟩ <;> rintro ⟨c, hc, hα⟩
        · obtain ⟨p, hpy, rfl⟩ := mem_allQueensExceptCol.mp hc; exact hpy hα
        · obtain ⟨p, rfl⟩ := mem_allEmpties.mp hc; exact hα
      · refine (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mpr ⟨.queenAtom p, ?_⟩
        simp only [AtomizedModel.mem_discriminant, AtomizedModel.termAtoms_sup,
          AtomizedModel.termAtoms_singleton, Set.mem_union, AtomizedModel.mem_termAtoms, not_or]
        dsimp only [mod, queensCanonicalModel]; refine ⟨rfl, ?_, ?_⟩ <;> rintro ⟨c, hc, hα⟩
        · obtain ⟨q, hqp, rfl⟩ := mem_allQueensExcept.mp hc; exact hqp hα
        · obtain ⟨q, rfl⟩ := mem_allEmpties.mp hc; exact hα
      · refine (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mpr ⟨.emptyAtom p, ?_⟩
        simp only [AtomizedModel.mem_discriminant, AtomizedModel.termAtoms_sup,
          AtomizedModel.termAtoms_singleton, Set.mem_union, AtomizedModel.mem_termAtoms, not_or]
        dsimp only [mod, queensCanonicalModel]; refine ⟨rfl, ?_, ?_⟩ <;> rintro ⟨c, hc, hα⟩
        · obtain ⟨q, hqp, rfl⟩ := mem_allEmptiesExcept.mp hc; exact hqp hα
        · obtain ⟨q, rfl⟩ := mem_allQueens.mp hc; exact hα
      · obtain ⟨g, hg, hgp⟩ := h_avoid p
        refine hdisc (.solAtom ⟨g, hg⟩) (by rw [AtomizedModel.termAtoms_singleton]; exact hgp) ?_
        rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
          AtomizedModel.termAtoms_singleton, Set.mem_union]
        dsimp only [mod, queensCanonicalModel]; exact fun h ↦ h.elim id hgp
      · obtain ⟨f, hf, hfp⟩ := h_cover p
        refine hdisc (.solAtom ⟨f, hf⟩) (by rw [AtomizedModel.termAtoms_singleton]; exact hfp) ?_
        rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
          AtomizedModel.termAtoms_singleton, Set.mem_union]
        dsimp only [mod, queensCanonicalModel]; exact fun h ↦ h.elim id fun hn ↦ hn hfp
      · obtain ⟨g, hg, hgp⟩ := h_avoid p
        exact hdisc (.solAtom ⟨g, hg⟩)
          (by rw [AtomizedModel.termAtoms_singleton]; exact hgp) (hnotRC _)
      · obtain ⟨f, hf, hfp⟩ := h_cover p
        exact hdisc (.solAtom ⟨f, hf⟩)
          (by rw [AtomizedModel.termAtoms_singleton]; exact hfp) (hnotRC _)
    · obtain ⟨h, hh, hhfix⟩ := h_ext
      refine hdisc (.solAtom ⟨h, hh⟩) ?_ ?_
      · rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
          AtomizedModel.termAtoms_singleton, Set.mem_union]
        dsimp only [mod, queensCanonicalModel]
        exact if hp : h p.1 = p.2 then Or.inl hp else Or.inr hp
      · rw [AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_singleton,
          AtomizedModel.termAtoms_singleton, Set.mem_union]
        dsimp only [mod, queensCanonicalModel]; exact fun h ↦ h.elim id fun hS ↦ hS hhfix

private def fin8Board (a b c d e f g h : Fin 8) (i : Fin 8) : Fin 8 :=
  match i.1 with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h

/-- Explicit epoch-12 solution from `tablero8.png`: `(a7, b4, c2, d5, e8, f1, g3, h6)`. -/
def epoch12QueensSol : Fin 8 → Fin 8 := fin8Board 6 3 1 4 7 0 2 5

/-- Explicit epoch-28 solution from `tablero8.png`: `(a6, b4, c1, d5, e8, f2, g7, h3)`. -/
def epoch28QueensSol : Fin 8 → Fin 8 := fin8Board 5 3 0 4 7 1 6 2

private def validQueensBool (f : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦
    i == j || (f i != f j && (i : ℕ) + (f j : ℕ) != (j : ℕ) + (f i : ℕ) &&
      (i : ℕ) + (f i : ℕ) != (j : ℕ) + (f j : ℕ))

private lemma isValidQueensSol_of_bool {f : Fin 8 → Fin 8} (h : validQueensBool f = true) :
    IsValidQueensSol 8 f := by
  rw [isValidQueensSol_iff_nat]
  intro i j hij
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  rcases h2 with rfl | ⟨⟨hcol, hsub⟩, hadd⟩
  · exact absurd rfl hij
  · exact ⟨hcol, hsub, hadd⟩

/-- Both epoch-12 and epoch-28 solutions are distinct valid 8-queens completions passing through
`b4 = (1, 3)` and `d5 = (3, 4)`. -/
theorem epoch12_epoch28_queens_valid :
    IsValidQueensSol 8 epoch12QueensSol ∧ IsValidQueensSol 8 epoch28QueensSol ∧
      epoch12QueensSol 1 = 3 ∧ epoch12QueensSol 3 = 4 ∧
      epoch28QueensSol 1 = 3 ∧ epoch28QueensSol 3 = 4 ∧
      epoch12QueensSol ≠ epoch28QueensSol := by
  refine ⟨isValidQueensSol_of_bool rfl, isValidQueensSol_of_bool rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have h0 : epoch12QueensSol 0 = epoch28QueensSol 0 := congrFun h 0
  contradiction

private def eightQueensCoverList : List (Fin 8 → Fin 8) :=
  [ epoch12QueensSol, epoch28QueensSol,
    fin8Board 0 4 7 5 2 6 1 3, fin8Board 3 1 6 2 5 7 0 4,
    fin8Board 1 6 4 7 0 3 5 2, fin8Board 2 5 3 0 7 4 6 1,
    fin8Board 4 0 7 3 1 6 2 5, fin8Board 5 2 0 7 4 1 3 6,
    fin8Board 2 7 3 6 0 5 1 4, fin8Board 4 1 5 0 6 3 7 2,
    fin8Board 2 5 3 1 7 4 6 0, fin8Board 2 5 7 0 3 6 4 1,
    fin8Board 1 6 2 5 7 4 0 3, fin8Board 3 0 4 7 5 2 6 1,
    fin8Board 3 6 4 1 5 0 2 7, fin8Board 7 1 3 0 6 4 2 5 ]

private lemma eightQueensCoverList_valid :
    eightQueensCoverList.all validQueensBool = true ∧
    ((List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
      eightQueensCoverList.any (fun f ↦ f x == y) &&
      eightQueensCoverList.any (fun f ↦ f x != y)) = true :=
  ⟨rfl, rfl⟩

/-- **Concrete 2-blocked $8 \times 8$ consistency theorem** (`main.tex` Section 5.7,
`tablero8.png`): the $8$-queens completion game with queens fixed at `b4 = (1, 3)` and
`d5 = (3, 4)` is consistent. -/
theorem queensGameRelSet_eight_b4_d5_consistent :
    (queensGameRelSet 8 {(1, 3), (3, 4)}).Consistent := by
  have hall := eightQueensCoverList_valid
  refine queensGameRelSet_consistent_of_solutions 8 {(1, 3), (3, 4)} ?_ ?_ ?_
  · refine ⟨epoch12QueensSol, epoch12_epoch28_queens_valid.1, ?_⟩
    rintro p (rfl | rfl)
    · exact epoch12_epoch28_queens_valid.2.2.1
    · exact epoch12_epoch28_queens_valid.2.2.2.1
  · rintro ⟨x, y⟩
    have hx := List.all_eq_true.mp hall.2 x (List.mem_finRange x)
    have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
    have hany := (Bool.and_eq_true _ _).mp hy |>.1
    obtain ⟨f, hfmem, hfx⟩ := List.any_eq_true.mp hany
    exact ⟨f, isValidQueensSol_of_bool (List.all_eq_true.mp hall.1 f hfmem), beq_iff_eq.mp hfx⟩
  · rintro ⟨x, y⟩
    have hx := List.all_eq_true.mp hall.2 x (List.mem_finRange x)
    have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
    have hany := (Bool.and_eq_true _ _).mp hy |>.2
    obtain ⟨f, hfmem, hfx⟩ := List.any_eq_true.mp hany
    exact ⟨f, isValidQueensSol_of_bool (List.all_eq_true.mp hall.1 f hfmem), bne_iff_ne.mp hfx⟩

/-! ## Section 2: Compression-Error Bounds (`main.tex` Section 3.5 & Appendix E) -/

/-- Probability `P(Q)` of answering all `Q` test questions correctly under prior `p` and
per-hypothesis failure rates `err` (`main.tex` Appendix E.1, Eq. (80)). -/
def bayesProbAllCorrect {Ω : Type u} [Fintype Ω] (p err : Ω → ℝ) (Q : ℕ) : ℝ :=
  ∑ ω : Ω, p ω * (1 - err ω) ^ Q

/-- Joint probability `P(err > ε ∧ Q tests correct)` (`main.tex` Appendix E). -/
noncomputable def bayesProbJointError {Ω : Type u} [Fintype Ω]
    (p err : Ω → ℝ) (ε : ℝ) (Q : ℕ) : ℝ :=
  ∑ ω ∈ @Finset.filter Ω (fun ω ↦ ε < err ω) (Classical.decPred _) Finset.univ,
    p ω * (1 - err ω) ^ Q

/-- Prior probability `P(err > ε)` (`main.tex` Appendix E). -/
noncomputable def bayesProbErrorGt {Ω : Type u} [Fintype Ω] (p err : Ω → ℝ) (ε : ℝ) : ℝ :=
  ∑ ω ∈ @Finset.filter Ω (fun ω ↦ ε < err ω) (Classical.decPred _) Finset.univ, p ω

lemma bayesProbAllCorrect_def {Ω : Type u} [Fintype Ω] (p err : Ω → ℝ) (Q : ℕ) :
    bayesProbAllCorrect p err Q = ∑ ω : Ω, p ω * (1 - err ω) ^ Q := by
  unfold bayesProbAllCorrect; rfl

lemma bayesProbJointError_def {Ω : Type u} [Fintype Ω] (p err : Ω → ℝ) (ε : ℝ) (Q : ℕ) :
    bayesProbJointError p err ε Q =
      ∑ ω ∈ @Finset.filter Ω (fun ω ↦ ε < err ω) (Classical.decPred _) Finset.univ,
        p ω * (1 - err ω) ^ Q := by
  unfold bayesProbJointError; rfl

lemma bayesProbErrorGt_def {Ω : Type u} [Fintype Ω] (p err : Ω → ℝ) (ε : ℝ) :
    bayesProbErrorGt p err ε =
      ∑ ω ∈ @Finset.filter Ω (fun ω ↦ ε < err ω) (Classical.decPred _) Finset.univ, p ω := by
  unfold bayesProbErrorGt; rfl

/-- Joint bound: `P(err > ε ∧ Q correct) ≤ P(err > ε) * (1 - ε)^Q` (`main.tex` Eq. (76)). -/
theorem bayesProbJointError_le {Ω : Type u} [Fintype Ω] {p err : Ω → ℝ} {ε : ℝ} (Q : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (herr : ∀ ω, err ω ≤ 1) :
    bayesProbJointError p err ε Q ≤ bayesProbErrorGt p err ε * (1 - ε) ^ Q := by
  rw [bayesProbJointError_def, bayesProbErrorGt_def, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω hω
  rw [Finset.mem_filter] at hω
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (herr ω)) (sub_le_sub_left hω.2.le 1) Q) (hp ω)

/-- Strict joint bound when `0 < Q` and `0 < P(err > ε)` (`main.tex` Eq. (76)). -/
theorem bayesProbJointError_lt {Ω : Type u} [Fintype Ω] {p err : Ω → ℝ} {ε : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hp : ∀ ω, 0 ≤ p ω) (herr : ∀ ω, err ω ≤ 1)
    (hgt : 0 < bayesProbErrorGt p err ε) :
    bayesProbJointError p err ε Q < bayesProbErrorGt p err ε * (1 - ε) ^ Q := by
  rw [bayesProbJointError_def, bayesProbErrorGt_def, Finset.sum_mul]
  rw [bayesProbErrorGt_def] at hgt
  refine Finset.sum_lt_sum ?_ ?_
  · intro ω hω
    rw [Finset.mem_filter] at hω
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (herr ω)) (sub_le_sub_left hω.2.le 1) Q) (hp ω)
  · by_contra hnone
    push Not at hnone
    have hsum0 : ∑ ω ∈ @Finset.filter Ω (fun ω ↦ ε < err ω) (Classical.decPred _) Finset.univ,
        p ω ≤ 0 := by
      apply Finset.sum_nonpos
      intro ω hω
      rw [Finset.mem_filter] at hω
      have hpow : (1 - err ω) ^ Q < (1 - ε) ^ Q :=
        pow_lt_pow_left₀ (sub_lt_sub_left hω.2 1) (sub_nonneg.mpr (herr ω)) hQ.ne'
      by_contra hpos
      push Not at hpos
      exact (hnone ω (Finset.mem_filter.mpr hω)).not_gt (mul_lt_mul_of_pos_left hpow hpos)
    exact hgt.not_ge hsum0

/-- **Bayes test-error tail bound** (`main.tex` Appendix E.1, Eq. (77)):
`P(err > ε | Q correct) ≤ P(err > ε) * (1 - ε)^Q / P(Q) ≤ (1 - ε)^Q / P(Q)`. -/
theorem bayesTestError_tail_bound {Ω : Type u} [Fintype Ω] {p err : Ω → ℝ} {ε : ℝ} (Q : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) (herr : ∀ ω, err ω ≤ 1)
    (hε1 : ε ≤ 1) (hPQ : 0 < bayesProbAllCorrect p err Q) :
    bayesProbJointError p err ε Q / bayesProbAllCorrect p err Q ≤
        bayesProbErrorGt p err ε * (1 - ε) ^ Q / bayesProbAllCorrect p err Q ∧
      bayesProbErrorGt p err ε * (1 - ε) ^ Q / bayesProbAllCorrect p err Q ≤
        (1 - ε) ^ Q / bayesProbAllCorrect p err Q := by
  have hgt_le : bayesProbErrorGt p err ε ≤ 1 := by
    rw [bayesProbErrorGt_def, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  refine ⟨div_le_div_of_nonneg_right (bayesProbJointError_le Q hp herr) hPQ.le,
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hε1) Q) hgt_le)
      hPQ.le⟩

/-- Threshold formula `δ = (1 - ε)^Q / P_Q ↔ ε = 1 - (δ * P_Q)^(1 / Q)`
(`main.tex` Appendix E.1, Eqs. (78), (79), (81)). -/
theorem bayesTestError_threshold_iff {Q : ℕ} {δ P_Q ε : ℝ}
    (hQ : 0 < Q) (hδ : 0 < δ) (hPQ : 0 < P_Q) (hε : ε ≤ 1) :
    δ = (1 - ε) ^ Q / P_Q ↔ ε = 1 - (δ * P_Q) ^ (1 / (Q : ℝ)) := by
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [eq_div_iff hPQ.ne', eq_comm, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [← h, ← Real.rpow_natCast (1 - ε) Q, ← Real.rpow_mul (sub_nonneg.mpr hε),
      mul_one_div_cancel hQr, Real.rpow_one]
  · intro h
    rw [← h, ← Real.rpow_natCast ((δ * P_Q) ^ (1 / (Q : ℝ))) Q,
      ← Real.rpow_mul (mul_pos hδ hPQ).le, one_div_mul_cancel hQr, Real.rpow_one]

/-- Limit-risk threshold (`δ = 1`): `(1 - ε)^Q / P_Q = 1 ↔ ε = 1 - P_Q^(1 / Q)`
(`main.tex` Appendix E.1, Eq. (81)). -/
theorem bayesTestError_risk_one_threshold {Q : ℕ} {P_Q ε : ℝ}
    (hQ : 0 < Q) (hPQ : 0 < P_Q) (hε : ε ≤ 1) :
    (1 - ε) ^ Q / P_Q = 1 ↔ ε = 1 - P_Q ^ (1 / (Q : ℝ)) := by
  simpa [eq_comm] using bayesTestError_threshold_iff hQ one_pos hPQ hε

private lemma log_choose_pow_le (b p Z : ℕ) (hb : 1 ≤ b) :
    Real.log (((b ^ p).choose Z : ℕ) : ℝ) ≤ (Z : ℝ) * (p : ℝ) * Real.log b := by
  rcases Nat.eq_zero_or_pos ((b ^ p).choose Z) with h0 | hpos_nat
  · simp only [h0, Nat.cast_zero, Real.log_eq_zero.mpr (Or.inl rfl)]
    positivity [Real.log_nonneg (by exact_mod_cast hb : (1 : ℝ) ≤ b)]
  · have hpos : (0 : ℝ) < ((b ^ p).choose Z : ℝ) := Nat.cast_pos.mpr hpos_nat
    have hle : (((b ^ p).choose Z : ℕ) : ℝ) ≤ (((b ^ p) ^ Z : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_pow (b ^ p) Z)
    calc Real.log (((b ^ p).choose Z : ℕ) : ℝ)
        ≤ Real.log (((b ^ p) ^ Z : ℕ) : ℝ) := Real.log_le_log hpos hle
      _ = (Z : ℝ) * (p : ℝ) * Real.log b := by
          push_cast; rw [Real.log_pow, Real.log_pow]; ring

/-- Logarithmic atomization bound `log ((2^C).choose Z) ≤ Z * C * log 2`
(`main.tex` Appendix E.1, Eq. (90)). -/
theorem log_choose_two_pow_le (C Z : ℕ) :
    Real.log (((2 ^ C).choose Z : ℕ) : ℝ) ≤ (Z : ℝ) * (C : ℝ) * Real.log 2 := by
  simpa using log_choose_pow_le 2 C Z (by omega)

/-- Paired-constant logarithmic bound `log ((3^p).choose Z) ≤ Z * p * log 3`
(`main.tex` Appendix E.1, Eq. (96)). -/
theorem log_choose_three_pow_le (p Z : ℕ) :
    Real.log (((3 ^ p).choose Z : ℕ) : ℝ) ≤ (Z : ℝ) * (p : ℝ) * Real.log 3 := by
  simpa using log_choose_pow_le 3 p Z (by omega)

private theorem compression_log_core {N Z R : ℕ} {ε Ω_RZ σ c0 : ℝ}
    (hZ : 0 < Z) (hε : ε < 1) (hΩ : 0 < Ω_RZ) (hσ : 0 < σ)
    (hEq : (N.choose Z : ℝ) * (1 - ε) ^ R / Ω_RZ = σ)
    (hLog : Real.log (N.choose Z : ℝ) ≤ (Z : ℝ) * c0) :
    ε * ((R : ℝ) / Z) ≤ c0 - (Real.log Ω_RZ + Real.log σ) / Z := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hpow : 0 < (1 - ε) ^ R := pow_pos h1ε R
  have hch_pos : (0 : ℝ) < (N.choose Z : ℝ) := by
    by_contra hle; push Not at hle
    have hch0 : (N.choose Z : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hch0, zero_mul, zero_div] at hEq
    exact hσ.not_ge hEq.ge
  have hlogEq : Real.log (N.choose Z : ℝ) + (R : ℝ) * Real.log (1 - ε) - Real.log Ω_RZ =
      Real.log σ := by
    rw [← hEq, Real.log_div (mul_pos hch_pos hpow).ne' hΩ.ne',
      Real.log_mul hch_pos.ne' hpow.ne', Real.log_pow]
  have hRε : (R : ℝ) * ε ≤ -(R : ℝ) * Real.log (1 - ε) := by
    have hle' : ε ≤ -Real.log (1 - ε) := by linarith [Real.log_le_sub_one_of_pos h1ε]
    calc (R : ℝ) * ε ≤ (R : ℝ) * (-Real.log (1 - ε)) :=
          mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg R)
      _ = -(R : ℝ) * Real.log (1 - ε) := by ring
  have hZR : (Z : ℝ) > 0 := Nat.cast_pos.mpr hZ
  have hmul : (R : ℝ) * ε ≤ (Z : ℝ) * c0 - (Real.log Ω_RZ + Real.log σ) := by linarith
  calc ε * ((R : ℝ) / Z) = ((R : ℝ) * ε) / Z := by ring
    _ ≤ ((Z : ℝ) * c0 - (Real.log Ω_RZ + Real.log σ)) / Z :=
        div_le_div_of_nonneg_right hmul hZR.le
    _ = c0 - (Real.log Ω_RZ + Real.log σ) / Z := by rw [sub_div, mul_div_cancel_left₀ _ hZR.ne']

/-- **General log-compression proportionality inequality** (`main.tex` Eqs. (89)--(95)):
for compression ratio `κ = R / Z`, `ε * κ ≤ log 2 * C - (log Ω_RZ + log σ) / Z`. -/
theorem compression_error_bound_general {C Z R : ℕ} {ε Ω_RZ σ : ℝ}
    (hZ : 0 < Z) (hε : ε < 1) (hΩ : 0 < Ω_RZ) (hσ : 0 < σ)
    (hEq : ((2 ^ C).choose Z : ℝ) * (1 - ε) ^ R / Ω_RZ = σ) :
    ε * ((R : ℝ) / Z) ≤ Real.log 2 * C - (Real.log Ω_RZ + Real.log σ) / Z := by
  have hLog : Real.log ((2 ^ C).choose Z : ℝ) ≤ (Z : ℝ) * ((C : ℝ) * Real.log 2) := by
    simpa [mul_assoc] using log_choose_two_pow_le C Z
  simpa [mul_comm] using compression_log_core hZ hε hΩ hσ hEq hLog

/-- **Paired-constant log-compression proportionality inequality**
(`main.tex` Appendix E.1, Eq. (96)): for `p` constant pairs (`C = 2 * p`),
`ε * κ ≤ log 3 * p - (log Ω_RZ + log σ) / Z`. -/
theorem compression_error_bound_paired {p Z R : ℕ} {ε Ω_RZ σ : ℝ}
    (hZ : 0 < Z) (hε : ε < 1) (hΩ : 0 < Ω_RZ) (hσ : 0 < σ)
    (hEq : ((3 ^ p).choose Z : ℝ) * (1 - ε) ^ R / Ω_RZ = σ) :
    ε * ((R : ℝ) / Z) ≤ Real.log 3 * p - (Real.log Ω_RZ + Real.log σ) / Z := by
  have hLog : Real.log ((3 ^ p).choose Z : ℝ) ≤ (Z : ℝ) * ((p : ℝ) * Real.log 3) := by
    simpa [mul_assoc] using log_choose_three_pow_le p Z
  simpa [mul_comm] using compression_log_core hZ hε hΩ hσ hEq hLog

/-- Row-and-column permutation action of `Equiv.Perm (Fin d) × Equiv.Perm (Fin d)` on subsets of
a $d \times d$ grid `Fin d × Fin d`. -/
def rowColPermAct (d : ℕ) (g : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (S : Finset (Fin d × Fin d)) : Finset (Fin d × Fin d) :=
  S.map (Equiv.prodCongr g.1 g.2).toEmbedding

lemma rowColPermAct_def (d : ℕ) (g : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (S : Finset (Fin d × Fin d)) :
    rowColPermAct d g S = S.map (Equiv.prodCongr g.1 g.2).toEmbedding := by
  unfold rowColPermAct; rfl

@[simp, grind =] lemma mem_rowColPermAct {d : ℕ} {g : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)}
    {S : Finset (Fin d × Fin d)} {p : Fin d × Fin d} :
    p ∈ rowColPermAct d g S ↔ (g.1.symm p.1, g.2.symm p.2) ∈ S := by
  rw [rowColPermAct_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨q₁, q₂⟩, hq, hqp⟩
    have h1 : g.1.symm p.1 = q₁ := (g.1.symm_apply_eq).mpr (congrArg Prod.fst hqp).symm
    have h2 : g.2.symm p.2 = q₂ := (g.2.symm_apply_eq).mpr (congrArg Prod.snd hqp).symm
    rw [h1, h2]
    exact hq
  · intro hmem
    exact ⟨(g.1.symm p.1, g.2.symm p.2), hmem,
      Prod.ext (g.1.apply_symm_apply p.1) (g.2.apply_symm_apply p.2)⟩

/-- Upper-left staircase grid subset `{(i, j) | i + j < d}` on `Fin d × Fin d`, whose row-column
permutation orbit has exact cardinality `(d!)^2`. -/
def staircaseGridAtom (d : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p : Fin d × Fin d ↦ (p.1 : ℕ) + (p.2 : ℕ) < d

lemma staircaseGridAtom_def (d : ℕ) :
    staircaseGridAtom d =
      Finset.univ.filter fun p : Fin d × Fin d ↦ (p.1 : ℕ) + (p.2 : ℕ) < d := by
  unfold staircaseGridAtom; rfl

@[simp, grind =] lemma mem_staircaseGridAtom {d : ℕ} {p : Fin d × Fin d} :
    p ∈ staircaseGridAtom d ↔ (p.1 : ℕ) + (p.2 : ℕ) < d := by
  simp only [staircaseGridAtom_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_fin_lt_sub (d k : ℕ) :
    (Finset.univ.filter fun j : Fin d ↦ k + (j : ℕ) < d).card = d - k := by
  have heq : (Finset.univ.filter fun j : Fin d ↦ k + (j : ℕ) < d) =
      (Finset.range (d - k)).attach.map ⟨fun m ↦ ⟨m.1, by
        have hm := Finset.mem_range.mp m.2; omega⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Finset.mem_range, Subtype.exists]
    refine ⟨fun hj ↦ ⟨j.1, by omega, rfl⟩, fun ⟨m, hm, hmj⟩ ↦ ?_⟩
    have hval : (j : ℕ) = m := congrArg Fin.val hmj.symm
    omega
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- The row-column permutation group has cardinality `(d!)^2` and acts faithfully on
`staircaseGridAtom d`, giving an orbit of exact cardinality `(d!)^2` (`main.tex` Eq. (97)). -/
theorem card_orbit_staircaseGridAtom (d : ℕ) :
    Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) = (Nat.factorial d) ^ 2 ∧
    (Finset.univ.image fun g : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
      rowColPermAct d g (staircaseGridAtom d)).card = (Nat.factorial d) ^ 2 := by
  have hcard :
      Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) = (Nat.factorial d) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
  refine ⟨hcard, ?_⟩
  have hinj : Function.Injective fun g : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
      rowColPermAct d g (staircaseGridAtom d) := by
    intro g h hgh
    have hrow : ∀ (σ₁ σ₂ : Equiv.Perm (Fin d)) (x : Fin d),
        (Finset.univ.filter fun y : Fin d ↦ (x, y) ∈
          rowColPermAct d (σ₁, σ₂) (staircaseGridAtom d)).card = d - (σ₁.symm x : ℕ) := by
      intro σ₁ σ₂ x
      rw [← card_fin_lt_sub d (σ₁.symm x : ℕ)]
      refine Finset.card_bij (fun y _ ↦ σ₂.symm y) ?_ (fun _ _ _ _ heq ↦ σ₂.symm.injective heq) ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        have hmem := mem_staircaseGridAtom.mp (mem_rowColPermAct.mp hy.2)
        exact ⟨Finset.mem_univ _, hmem⟩
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨σ₂ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_rowColPermAct.mpr ?_⟩,
          σ₂.symm_apply_apply y⟩
        rw [mem_staircaseGridAtom, σ₂.symm_apply_apply]; exact hy.2
    have hcol : ∀ (σ₁ σ₂ : Equiv.Perm (Fin d)) (y : Fin d),
        (Finset.univ.filter fun x : Fin d ↦ (x, y) ∈
          rowColPermAct d (σ₁, σ₂) (staircaseGridAtom d)).card = d - (σ₂.symm y : ℕ) := by
      intro σ₁ σ₂ y
      rw [← card_fin_lt_sub d (σ₂.symm y : ℕ)]
      refine Finset.card_bij (fun x _ ↦ σ₁.symm x) ?_ (fun _ _ _ _ heq ↦ σ₁.symm.injective heq) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hlt := mem_staircaseGridAtom.mp (mem_rowColPermAct.mp hx.2)
        dsimp only at hlt
        exact ⟨Finset.mem_univ _, by omega⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨σ₁ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_rowColPermAct.mpr ?_⟩,
          σ₁.symm_apply_apply x⟩
        rw [mem_staircaseGridAtom, σ₁.symm_apply_apply]; dsimp only; omega
    have h1 : g.1 = h.1 := by
      ext i
      have hset : (Finset.univ.filter fun j : Fin d ↦ (g.1 i, j) ∈
          rowColPermAct d g (staircaseGridAtom d)) =
          (Finset.univ.filter fun j : Fin d ↦ (g.1 i, j) ∈
          rowColPermAct d h (staircaseGridAtom d)) := by dsimp only at hgh; rw [hgh]
      have hsub : d - (i : ℕ) = d - (h.1.symm (g.1 i) : ℕ) := by
        simpa [g.1.symm_apply_apply] using
          (hrow g.1 g.2 (g.1 i)).symm.trans
            ((congrArg Finset.card hset).trans (hrow h.1 h.2 (g.1 i)))
      have hi1 : (i : ℕ) < d := i.isLt
      have hi2 : (h.1.symm (g.1 i) : ℕ) < d := (h.1.symm (g.1 i)).isLt
      have hval : (i : ℕ) = (h.1.symm (g.1 i) : ℕ) := by omega
      exact congrArg Fin.val ((h.1.symm_apply_eq).mp (Fin.ext hval).symm)
    have h2 : g.2 = h.2 := by
      ext j
      have hset : (Finset.univ.filter fun i : Fin d ↦ (i, g.2 j) ∈
          rowColPermAct d g (staircaseGridAtom d)) =
          (Finset.univ.filter fun i : Fin d ↦ (i, g.2 j) ∈
          rowColPermAct d h (staircaseGridAtom d)) := by dsimp only at hgh; rw [hgh]
      have hsub : d - (j : ℕ) = d - (h.2.symm (g.2 j) : ℕ) := by
        simpa [g.2.symm_apply_apply] using
          (hcol g.1 g.2 (g.2 j)).symm.trans
            ((congrArg Finset.card hset).trans (hcol h.1 h.2 (g.2 j)))
      have hj1 : (j : ℕ) < d := j.isLt
      have hj2 : (h.2.symm (g.2 j) : ℕ) < d := (h.2.symm (g.2 j)).isLt
      have hval : (j : ℕ) = (h.2.symm (g.2 j) : ℕ) := by omega
      exact congrArg Fin.val ((h.2.symm_apply_eq).mp (Fin.ext hval).symm)
    exact Prod.ext h1 h2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]

/-- **Symmetry-refined compression-error bound for $d \times d$ grids**
(`main.tex` Section 3.5 Eq. (37) & Appendix E.2 Eqs. (99)--(100)). -/
theorem compression_error_bound_symmetric_grid {d Z R : ℕ} {ε Ω_RZ σ α : ℝ}
    (hZ : 0 < Z) (hε : ε < 1) (hΩ : 0 < Ω_RZ) (hσ : 0 < σ) (hα : 0 < α)
    (hEq : ((3 ^ (d ^ 2)).choose Z : ℝ) * (1 - ε) ^ R / Ω_RZ = σ)
    (hSym : α * ((Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ) ^ Z) ≤ Ω_RZ) :
    ε * ((R : ℝ) / Z) ≤
      Real.log 3 * (d : ℝ) ^ 2 - 2 * Real.log (Nat.factorial d) -
        (Real.log α + Real.log σ) / Z := by
  have hbase := compression_error_bound_paired hZ hε hΩ hσ hEq
  rw [(card_orbit_staircaseGridAtom d).1] at hSym
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hlog : Real.log α + (Z : ℝ) * (2 * Real.log (Nat.factorial d)) ≤ Real.log Ω_RZ := by
    have hle := Real.log_le_log (by positivity) hSym
    rw [Real.log_mul hα.ne' (by positivity), Real.log_pow] at hle
    push_cast at hle
    rw [Real.log_pow] at hle
    simp only [Nat.cast_ofNat] at hle
    linarith
  have hZR : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hdiv : Real.log α / Z + 2 * Real.log (Nat.factorial d) ≤ Real.log Ω_RZ / Z := by
    have := div_le_div_of_nonneg_right hlog hZR.le
    rwa [add_div, mul_div_cancel_left₀ _ hZR.ne'] at this
  push_cast at hbase
  rw [add_div] at hbase ⊢
  linarith

/-! ## Section 3: Multi-Atomization Voting & Misses-Cutoff Classifiers (`main.tex` Section 4) -/

/-- Number of atomized models in a finite family `models : ι → AtomizedModel C A` predicting
`target ≤ img` (`main.tex` Section 4.1). -/
noncomputable def multiAtomizationVotes {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target img : FreeSemilatSup C) : ℕ :=
  (@Finset.filter ι (fun i ↦ (models i).modelLe target img)
    (Classical.decPred _) Finset.univ).card

/-- Multi-atomization voting classifier requiring at least `k` agreements (`main.tex`
Section 4.1, Table 2 caption). -/
def multiAtomizationClassify {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target : FreeSemilatSup C) (k : ℕ)
    (img : FreeSemilatSup C) : Prop :=
  k ≤ multiAtomizationVotes models target img

lemma multiAtomizationVotes_def {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target img : FreeSemilatSup C) :
    multiAtomizationVotes models target img =
      (@Finset.filter ι (fun i ↦ (models i).modelLe target img) (Classical.decPred _)
        Finset.univ).card := by
  unfold multiAtomizationVotes; rfl

lemma multiAtomizationClassify_def {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target : FreeSemilatSup C) (k : ℕ)
    (img : FreeSemilatSup C) :
    multiAtomizationClassify models target k img =
      (k ≤ multiAtomizationVotes models target img) := by
  unfold multiAtomizationClassify; rfl

@[simp, grind =] lemma multiAtomizationClassify_iff {C : Type u} {A : Type v} {ι : Type w}
    [Fintype ι] (models : ι → AtomizedModel C A) (target : FreeSemilatSup C) (k : ℕ)
    (img : FreeSemilatSup C) :
    multiAtomizationClassify models target k img ↔ k ≤ multiAtomizationVotes models target img :=
  Iff.rfl

/-- Number of recovered atoms `φ ∈ recovered` missing in `img` (`main.tex` Section 4.1). -/
noncomputable def atomMisses {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (img : FreeSemilatSup C) : ℕ :=
  (@Finset.filter A (fun φ ↦ φ ∉ M.termAtoms img) (Classical.decPred _) recovered).card

/-- Misses-cutoff classifier declaring `img` positive when at most `k` recovered atoms are
missing (`main.tex:6459`, Section 4.1, Figure 13). -/
def missesCutoff {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (k : ℕ) (img : FreeSemilatSup C) : Prop :=
  atomMisses M recovered img ≤ k

lemma atomMisses_def {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (img : FreeSemilatSup C) :
    atomMisses M recovered img =
      (@Finset.filter A (fun φ ↦ φ ∉ M.termAtoms img) (Classical.decPred _) recovered).card := by
  unfold atomMisses; rfl

lemma missesCutoff_def {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (k : ℕ) (img : FreeSemilatSup C) :
    missesCutoff M recovered k img = (atomMisses M recovered img ≤ k) := by rfl

@[simp, grind =] lemma missesCutoff_iff {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (k : ℕ) (img : FreeSemilatSup C) :
    missesCutoff M recovered k img ↔ atomMisses M recovered img ≤ k := Iff.rfl

private lemma termAtoms_mono_of_le {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {t₁ t₂ : FreeSemilatSup C} (h : t₁ ≤ t₂) : M.termAtoms t₁ ⊆ M.termAtoms t₂ := by
  intro φ hφ; rw [AtomizedModel.mem_termAtoms] at hφ ⊢
  rcases hφ with ⟨c, hc, hφc⟩; exact ⟨c, h hc, hφc⟩

private lemma card_cFilter_le {α : Type*} (s : Finset α) (p q : α → Prop)
    (h : ∀ x ∈ s, p x → q x) :
    (@Finset.filter α p (Classical.decPred p) s).card ≤
      (@Finset.filter α q (Classical.decPred q) s).card := by
  refine Finset.card_le_card fun x hx ↦ ?_
  have hx' := (@Finset.mem_filter α p (Classical.decPred p) s x).mp hx
  exact (@Finset.mem_filter α q (Classical.decPred q) s x).mpr ⟨hx'.1, h x hx'.1 hx'.2⟩

private lemma sum_card_cFilter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) :
    ∑ a ∈ s, (@Finset.filter β (fun b ↦ r a b) (Classical.decPred _) t).card =
      ∑ b ∈ t, (@Finset.filter α (fun a ↦ r a b) (Classical.decPred _) s).card := by
  simp only [@Finset.card_filter _ _ (Classical.decPred _)]; exact Finset.sum_comm

/-- `multiAtomizationVotes` is monotone in `img` and bounded by `Fintype.card ι`. -/
theorem multiAtomizationVotes_mono_img {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target : FreeSemilatSup C)
    {img₁ img₂ : FreeSemilatSup C} (h : img₁ ≤ img₂) :
    multiAtomizationVotes models target img₁ ≤ multiAtomizationVotes models target img₂ ∧
      multiAtomizationVotes models target img₂ ≤ Fintype.card ι := by
  rw [multiAtomizationVotes_def, multiAtomizationVotes_def]
  refine ⟨card_cFilter_le Finset.univ _ _ fun i _ hi ↦ ?_,
    (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans_eq Finset.card_univ⟩
  exact (AtomizedModel.modelLe_iff (models i)).mpr
    ((AtomizedModel.modelLe_iff (models i)).mp hi |>.trans (termAtoms_mono_of_le (models i) h))

/-- `atomMisses` is antitone in `img` (enlarging `img` can only reduce missed atoms). -/
theorem atomMisses_anti_img {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) {img₁ img₂ : FreeSemilatSup C}
    (h : img₁ ≤ img₂) :
    atomMisses M recovered img₂ ≤ atomMisses M recovered img₁ := by
  rw [atomMisses_def, atomMisses_def]
  exact card_cFilter_le recovered _ _ fun φ _ hφ hmem ↦ hφ (termAtoms_mono_of_le M h hmem)

/-- When `recovered` equals `M.termAtoms target`, `missesCutoff M recovered 0` reduces to
single-atomization inclusion `M.modelLe target img`. -/
theorem missesCutoff_zero_iff_modelLe {C : Type u} {A : Type v}
    (M : AtomizedModel C A) {recovered : Finset A} {target img : FreeSemilatSup C}
    (hrec : (recovered : Set A) = M.termAtoms target) :
    missesCutoff M recovered 0 img ↔ M.modelLe target img := by
  rw [missesCutoff_iff, Nat.le_zero, atomMisses_def, Finset.card_eq_zero,
    @Finset.filter_eq_empty_iff _ _ (Classical.decPred _), AtomizedModel.modelLe_iff]
  exact ⟨fun h φ hφ ↦ by_contra fun hn ↦ h (by rw [← Finset.mem_coe, hrec]; exact hφ) hn,
    fun h φ hφ hn ↦ hn (h (by rw [← hrec]; exact hφ))⟩

/-- When `recovered` equals `M.termAtoms target`, `missesCutoff M recovered 1 img` holds if and
only if either `M.modelLe target img` or `img` misses a single atom `φ ∈ M.termAtoms target`
(`M.termAtoms target \ {φ} ⊆ M.termAtoms img`). Under the inclusive cutoff `atomMisses ≤ k`,
the zero-miss equivalence with `M.modelLe target img` is `missesCutoff_zero_iff_modelLe`. -/
theorem missesCutoff_one_iff_modelLe {C : Type u} {A : Type v}
    (M : AtomizedModel C A) {recovered : Finset A} {target img : FreeSemilatSup C}
    (hrec : (recovered : Set A) = M.termAtoms target) :
    missesCutoff M recovered 1 img ↔
      M.modelLe target img ∨
        ∃ φ ∈ M.termAtoms target, M.termAtoms target \ {φ} ⊆ M.termAtoms img := by
  let filt := @Finset.filter A (fun ψ ↦ ψ ∉ M.termAtoms img) (Classical.decPred _) recovered
  have hmem_filt (ψ : A) : ψ ∈ filt ↔ ψ ∈ recovered ∧ ψ ∉ M.termAtoms img :=
    @Finset.mem_filter A (fun χ ↦ χ ∉ M.termAtoms img) (Classical.decPred _) recovered ψ
  rw [missesCutoff_iff, atomMisses_def]; change filt.card ≤ 1 ↔ _
  constructor
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      rw [AtomizedModel.modelLe_iff]
      exact fun φ hφ ↦ by_contra fun hnot ↦
        h0 φ ((hmem_filt φ).mpr ⟨by rw [← Finset.mem_coe, hrec]; exact hφ, hnot⟩)
    · right; rcases Finset.card_eq_one.mp h1 with ⟨φ, hEq⟩
      have hφ_rec := ((hmem_filt φ).mp (hEq ▸ Finset.mem_singleton_self φ)).1
      refine ⟨φ, by rw [← hrec]; exact hφ_rec, fun ψ ⟨hψt, hψne⟩ ↦ by_contra fun hnot ↦ hψne ?_⟩
      have hψf : ψ ∈ filt := (hmem_filt ψ).mpr ⟨by rw [← Finset.mem_coe, hrec]; exact hψt, hnot⟩
      exact Finset.mem_singleton.mp (hEq ▸ hψf)
  · rintro (hle | ⟨φ, -, hsub⟩)
    · have h0 : filt = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ψ hψ ↦
        ((hmem_filt ψ).mp hψ).2
          ((AtomizedModel.modelLe_iff M).mp hle (hrec ▸ ((hmem_filt ψ).mp hψ).1))
      rw [h0, Finset.card_empty]; exact Nat.zero_le 1
    · have hsub_fin : filt ⊆ {φ} := fun ψ hψ ↦ Finset.mem_singleton.mpr <| by_contra fun hne ↦
        ((hmem_filt ψ).mp hψ).2 (hsub ⟨hrec ▸ ((hmem_filt ψ).mp hψ).1, hne⟩)
      exact (Finset.card_le_card hsub_fin).trans_eq (Finset.card_singleton φ)

/-- **Misses-cutoff zero-error separation theorem** (`main.tex` Section 4.1). -/
theorem missesCutoff_zero_error_separation {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A) (k : ℕ)
    {posImgs negImgs : Set (FreeSemilatSup C)}
    (hpos : ∀ img ∈ posImgs, atomMisses M recovered img ≤ k)
    (hneg : ∀ img ∈ negImgs, k < atomMisses M recovered img) :
    (∀ img ∈ posImgs, missesCutoff M recovered k img) ∧
      (∀ img ∈ negImgs, ¬ missesCutoff M recovered k img) :=
  ⟨fun img h ↦ hpos img h,
    fun img h ↦ (missesCutoff_iff M recovered k img).not.mpr (not_le.mpr (hneg img h))⟩

/-- **Misses-cutoff FPR/FNR monotonicity** (`main.tex` Section 4.1, Figure 13). -/
theorem missesCutoff_fp_fn_mono {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (recovered : Finset A)
    (posImgs negImgs : Finset (FreeSemilatSup C)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (@Finset.filter _ (fun img ↦ missesCutoff M recovered k₁ img)
        (Classical.decPred _) negImgs).card ≤
      (@Finset.filter _ (fun img ↦ missesCutoff M recovered k₂ img)
        (Classical.decPred _) negImgs).card ∧
    (@Finset.filter _ (fun img ↦ ¬ missesCutoff M recovered k₂ img)
        (Classical.decPred _) posImgs).card ≤
      (@Finset.filter _ (fun img ↦ ¬ missesCutoff M recovered k₁ img)
        (Classical.decPred _) posImgs).card :=
  ⟨card_cFilter_le negImgs _ _ fun _ _ h ↦ le_trans h hk,
   card_cFilter_le posImgs _ _ fun _ _ h h1 ↦ h (le_trans h1 hk)⟩

/-- **Multi-atomization voting separation theorem** (`main.tex` Section 4.1). -/
theorem multiAtomization_zero_error_separation {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target : FreeSemilatSup C) (k : ℕ)
    {posImgs negImgs : Set (FreeSemilatSup C)}
    (hpos : ∀ img ∈ posImgs, k ≤ multiAtomizationVotes models target img)
    (hneg : ∀ img ∈ negImgs, multiAtomizationVotes models target img < k) :
    (∀ img ∈ posImgs, multiAtomizationClassify models target k img) ∧
      (∀ img ∈ negImgs, ¬ multiAtomizationClassify models target k img) :=
  ⟨fun img h ↦ hpos img h, fun img h ↦
    (multiAtomizationClassify_iff models target k img).not.mpr (not_le.mpr (hneg img h))⟩

/-- **Double-counting false-positive and false-negative voting bounds** (`main.tex` Section 4.1):
at least `k` (resp. `|ι| + 1 - k`) individual models must fail for an ensemble mistake. -/
theorem multiAtomization_fp_fn_count_bounds {C : Type u} {A : Type v} {ι : Type w} [Fintype ι]
    (models : ι → AtomizedModel C A) (target : FreeSemilatSup C) (k : ℕ)
    (posImgs negImgs : Finset (FreeSemilatSup C)) :
    k * (@Finset.filter _ (fun img ↦ multiAtomizationClassify models target k img)
        (Classical.decPred _) negImgs).card ≤
      ∑ i : ι, (@Finset.filter _ (fun img ↦ (models i).modelLe target img)
        (Classical.decPred _) negImgs).card ∧
    (Fintype.card ι + 1 - k) *
        (@Finset.filter _ (fun img ↦ ¬ multiAtomizationClassify models target k img)
          (Classical.decPred _) posImgs).card ≤
      ∑ i : ι, (@Finset.filter _ (fun img ↦ ¬ (models i).modelLe target img)
        (Classical.decPred _) posImgs).card := by
  constructor
  · let S := @Finset.filter _ (fun img ↦ multiAtomizationClassify models target k img)
      (Classical.decPred _) negImgs
    calc k * S.card
        = ∑ _img ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ img ∈ S, multiAtomizationVotes models target img := by
          apply Finset.sum_le_sum; intro img himg
          exact ((@Finset.mem_filter _ _ (Classical.decPred _) negImgs img).mp himg).2
      _ ≤ ∑ img ∈ negImgs,
            (@Finset.filter ι (fun i ↦ (models i).modelLe target img)
              (Classical.decPred _) Finset.univ).card := by
          simp only [multiAtomizationVotes_def]
          exact Finset.sum_le_sum_of_subset
            (@Finset.filter_subset _ _ (Classical.decPred _) negImgs)
      _ = ∑ i : ι, (@Finset.filter _ (fun img ↦ (models i).modelLe target img)
            (Classical.decPred _) negImgs).card :=
          sum_card_cFilter_comm negImgs Finset.univ (fun img i ↦ (models i).modelLe target img)
  · let S := @Finset.filter _ (fun img ↦ ¬ multiAtomizationClassify models target k img)
      (Classical.decPred _) posImgs
    calc (Fintype.card ι + 1 - k) * S.card
        = ∑ _img ∈ S, (Fintype.card ι + 1 - k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ img ∈ S, (@Finset.filter ι (fun i ↦ ¬ (models i).modelLe target img)
            (Classical.decPred _) Finset.univ).card := by
          apply Finset.sum_le_sum; intro img himg
          have himg' := (@Finset.mem_filter _ _ (Classical.decPred _) posImgs img).mp himg
          have hlt : multiAtomizationVotes models target img < k :=
            not_le.mp ((multiAtomizationClassify_iff models target k img).not.mp himg'.2)
          let dec : DecidablePred (fun i ↦ (models i).modelLe target img) :=
            Classical.decPred _
          have hcomp := @Finset.card_filter_add_card_filter_not ι (Finset.univ : Finset ι)
            (fun i ↦ (models i).modelLe target img) dec (fun i ↦ @instDecidableNot _ (dec i))
          rw [Finset.card_univ] at hcomp
          have hcard_eq : (@Finset.filter ι (fun i ↦ ¬ (models i).modelLe target img)
              (fun i ↦ @instDecidableNot _ (dec i)) Finset.univ).card =
              (@Finset.filter ι (fun i ↦ ¬ (models i).modelLe target img)
                (Classical.decPred _) Finset.univ).card := by
            congr 1; ext i; simp only [Finset.mem_filter]
          rw [multiAtomizationVotes_def] at hlt
          omega
      _ ≤ ∑ img ∈ posImgs, (@Finset.filter ι (fun i ↦ ¬ (models i).modelLe target img)
            (Classical.decPred _) Finset.univ).card :=
          Finset.sum_le_sum_of_subset
            (@Finset.filter_subset _ _ (Classical.decPred _) posImgs)
      _ = ∑ i : ι, (@Finset.filter _ (fun img ↦ ¬ (models i).modelLe target img)
            (Classical.decPred _) posImgs).card :=
          sum_card_cFilter_comm posImgs Finset.univ (fun img i ↦ ¬ (models i).modelLe target img)

/-- Binomial tail probability that at least `m` of `N` independent atomizations fail, each with
failure probability `p` (`main.tex` Section 4.1, lines 6438--6440). -/
def binomialTailProb (N m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)

lemma binomialTailProb_def (N m : ℕ) (p : ℝ) :
    binomialTailProb N m p =
      ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by rfl

/-- When all `N` atomizations must fail (`m = N`), `binomialTailProb N N p = p ^ N`. -/
theorem binomialTailProb_unanimous (N : ℕ) (p : ℝ) : binomialTailProb N N p = p ^ N := by
  rw [binomialTailProb_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]

/-- Exponential tail bound `binomialTailProb N m p ≤ 2^N * p^m` for `0 ≤ p ≤ 1`. -/
theorem binomialTailProb_le_two_pow_mul_pow {N m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTailProb N m p ≤ (2 : ℝ) ^ N * p ^ m := by
  rw [binomialTailProb_def]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
      ≤ ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * p ^ m := by
        apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Icc] at hj; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans
          (mul_le_of_le_one_right (pow_nonneg hp0 j) (pow_le_one₀ h1p0 (sub_le_self 1 hp0)))
          (pow_le_pow_of_le_one hp0 hp1 hj.1)) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.Icc m N, (N.choose j : ℝ)) * p ^ m := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) * p ^ m := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hp0 m)
        intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    _ = (2 : ℝ) ^ N * p ^ m := by
        have hsum : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) = (2 : ℝ) ^ N := by
          exact_mod_cast Nat.sum_range_choose N
        rw [hsum]

/-- **Majority binomial amplification bound** (`main.tex` Section 4.1, line 6440):
for `0 ≤ p ≤ 1 / 2` and majority threshold `N ≤ 2 * m`,
`binomialTailProb N m p ≤ (2 * √(p * (1 - p))) ^ N`, with base `< 1` whenever `p < 1 / 2`. -/
theorem binomialTailProb_majority_le {N m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (hmaj : N ≤ 2 * m) :
    binomialTailProb N m p ≤ (2 * Real.sqrt (p * (1 - p))) ^ N := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hprod0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 h1p0
  rw [binomialTailProb_def]
  calc ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
      ≤ ∑ j ∈ Finset.Icc m N, (N.choose j : ℝ) * (Real.sqrt (p * (1 - p))) ^ N := by
        apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Icc] at hj
        have h1 : 2 * j = 2 * (N - j) + 2 * (2 * j - N) := by omega
        have hp2 : p ^ 2 ≤ p * (1 - p) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hp0
        have hsq : (p ^ j * (1 - p) ^ (N - j)) ^ 2 ≤ (p * (1 - p)) ^ N := by
          calc (p ^ j * (1 - p) ^ (N - j)) ^ 2
              = p ^ (2 * (N - j) + 2 * (2 * j - N)) * (1 - p) ^ (2 * (N - j)) := by
                  rw [← h1]; ring
            _ = (p * (1 - p)) ^ (2 * (N - j)) * (p ^ 2) ^ (2 * j - N) := by
                  rw [pow_add, pow_mul, pow_mul, mul_pow]; ring
            _ ≤ (p * (1 - p)) ^ (2 * (N - j)) * (p * (1 - p)) ^ (2 * j - N) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg p) hp2 _)
                    (pow_nonneg hprod0 _)
            _ = (p * (1 - p)) ^ N := by rw [← pow_add]; congr 1; omega
        have hsq' : (p ^ j * (1 - p) ^ (N - j)) ^ 2 ≤ ((Real.sqrt (p * (1 - p))) ^ N) ^ 2 := by
          calc (p ^ j * (1 - p) ^ (N - j)) ^ 2 ≤ (p * (1 - p)) ^ N := hsq
            _ = ((Real.sqrt (p * (1 - p))) ^ 2) ^ N := by rw [Real.sq_sqrt hprod0]
            _ = ((Real.sqrt (p * (1 - p))) ^ N) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 N]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq' (pow_nonneg (Real.sqrt_nonneg _) N))
          (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.Icc m N, (N.choose j : ℝ)) * (Real.sqrt (p * (1 - p))) ^ N :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) * (Real.sqrt (p * (1 - p))) ^ N := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) N)
        intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    _ = (2 * Real.sqrt (p * (1 - p))) ^ N := by
        have hsum : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) = (2 : ℝ) ^ N := by
          exact_mod_cast Nat.sum_range_choose N
        rw [hsum, mul_pow]

/-- For any single-atomization error probability `p ∈ [0, 1/2)`, the majority amplification base
`2 * √(p * (1 - p))` lies strictly in `[0, 1)`. -/
theorem two_mul_sqrt_mul_one_sub_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p < 1 / 2) :
    0 ≤ 2 * Real.sqrt (p * (1 - p)) ∧ 2 * Real.sqrt (p * (1 - p)) < 1 := by
  have hprod0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * Real.sqrt (p * (1 - p))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod0]; nlinarith
  nlinarith [Real.sqrt_nonneg (p * (1 - p))]

end Papers.arxiv_1803_05252
