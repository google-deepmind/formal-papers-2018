module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinants Primer (*Counting trees in a graph*)

This module formalizes the determinant primer from Anton Petrunin's
*Counting trees in a graph* (`arXiv:1803.03749v1`).

## Main Definitions and Results

- `Papers.arxiv_1803_03749.IsDeterminantFunction`: Petrunin's three characterizing axioms for a
  determinant function `D : Matrix (Fin n) (Fin n) R → R` (normalization `D 1 = 1`, row scaling,
  and adding a scalar multiple of one row to a distinct row).
- `Papers.arxiv_1803_03749.matrixDet_isDeterminantFunction`: `Matrix.det` satisfies
  `IsDeterminantFunction`.
- `Papers.arxiv_1803_03749.det_swap_of_isDeterminantFunction` and
  `Papers.arxiv_1803_03749.det_eq_zero_of_row_eq_of_isDeterminantFunction`: row-swap sign
  reversal and vanishing under repeated rows derived directly from the three axioms.
- `Papers.arxiv_1803_03749.isDeterminantFunction_unique`: uniqueness `D M = M.det` over any field.
- `Papers.arxiv_1803_03749.det_eq_det_sub_single_add_det_submatrix`: the row-0 cofactor identity
  `M.det = (M - Matrix.single 0 0 1).det + (M.submatrix Fin.succ Fin.succ).det`.
- `Papers.arxiv_1803_03749.det_fin_three_formula`: explicit six-term $3 \times 3$ expansion.
- `Papers.arxiv_1803_03749.laplacianMinorModel` and
  `Papers.arxiv_1803_03749.det_laplacianMinorModel`: closed-form determinant
  `(c + 1 - m) * (c + 1) ^ (m - 1)` of `(c + 1) • 1 - J_m` via elementary row operations,
  together with the $4 \times 4$ benchmark `5 ^ 3` and the Cayley specialization `n ^ (n - 2)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1803_03749

open Matrix

/-! ### Petrunin's Three Determinant Axioms -/

/-- Petrunin's three characterizing axioms for a determinant function on `n × n` matrices over a
commutative ring `R`:
1. `D 1 = 1`;
2. multiplying row `i` by `c` multiplies `D M` by `c`;
3. adding `c` times row `j` (`j ≠ i`) to row `i` leaves `D M` unchanged. -/
structure IsDeterminantFunction {n : ℕ} {R : Type*} [CommRing R]
    (D : Matrix (Fin n) (Fin n) R → R) : Prop where
  /-- Axiom 1: the determinant of the identity matrix is `1`. -/
  det_one : D 1 = 1
  /-- Axiom 2: multiplying a single row by `c` multiplies the determinant by `c`. -/
  det_updateRow_smul : ∀ (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (c : R),
    D (M.updateRow i (c • M i)) = c * D M
  /-- Axiom 3: adding a scalar multiple of one row to a distinct row preserves the determinant. -/
  det_updateRow_add_smul_self : ∀ (M : Matrix (Fin n) (Fin n) R) {i j : Fin n},
    j ≠ i → ∀ (c : R), D (M.updateRow i (M i + c • M j)) = D M

/-- The standard matrix determinant `Matrix.det` satisfies Petrunin's three determinant axioms. -/
theorem matrixDet_isDeterminantFunction {n : ℕ} {R : Type*} [CommRing R] :
    IsDeterminantFunction (Matrix.det : Matrix (Fin n) (Fin n) R → R) where
  det_one := Matrix.det_one
  det_updateRow_smul M i c := by
    rw [Matrix.det_updateRow_smul, updateRow_eq_self]
  det_updateRow_add_smul_self M {_ _} hij c :=
    Matrix.det_updateRow_add_smul_self M (Ne.symm hij) c

/-! ### Consequences of the Three Axioms: Zero Rows, Repeated Rows, and Row Swaps -/

/-- If a row of `M` is identically zero, then `D M = 0` for any determinant function `D`. -/
theorem det_eq_zero_of_row_zero_of_isDeterminantFunction {n : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin n) (Fin n) R → R} (hD : IsDeterminantFunction D)
    {M : Matrix (Fin n) (Fin n) R} {i : Fin n} (hrow : M i = 0) :
    D M = 0 := by
  have h0 : M.updateRow i ((0 : R) • M i) = M := by
    rw [zero_smul, ← hrow, updateRow_eq_self]
  calc
    D M = D (M.updateRow i ((0 : R) • M i)) := by rw [h0]
    _ = 0 * D M := hD.det_updateRow_smul M i 0
    _ = 0 := zero_mul _

/-- If two distinct rows of `M` are equal, then `D M = 0` for any determinant function `D`. -/
theorem det_eq_zero_of_row_eq_of_isDeterminantFunction {n : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin n) (Fin n) R → R} (hD : IsDeterminantFunction D)
    {M : Matrix (Fin n) (Fin n) R} {i j : Fin n} (hij : i ≠ j) (hrow : M i = M j) :
    D M = 0 := by
  let M' := M.updateRow i (M i + (-1 : R) • M j)
  have hM' : D M' = D M := hD.det_updateRow_add_smul_self M (Ne.symm hij) (-1)
  have hrow' : M' i = 0 := by
    simp [M', hrow]
  rw [← hM']
  exact det_eq_zero_of_row_zero_of_isDeterminantFunction hD hrow'

/-- Swapping two distinct rows negates `D M`, deduced directly from the three axioms via the
three-shear and row-negation sequence `R_i ← R_i + R_j`, `R_j ← R_j - R_i`,
`R_i ← R_i + R_j`, `R_j ← -R_j`. -/
theorem det_swap_of_isDeterminantFunction {n : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin n) (Fin n) R → R} (hD : IsDeterminantFunction D)
    (M : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hij : i ≠ j) :
    D (M.submatrix (Equiv.swap i j) id) = -D M := by
  let M₁ := M.updateRow i (M i + (1 : R) • M j)
  let M₂ := M₁.updateRow j (M₁ j + (-1 : R) • M₁ i)
  let M₃ := M₂.updateRow i (M₂ i + (1 : R) • M₂ j)
  let M₄ := M₃.updateRow j ((-1 : R) • M₃ j)
  have h1 : D M₁ = D M := hD.det_updateRow_add_smul_self M (Ne.symm hij) 1
  have h2 : D M₂ = D M₁ := hD.det_updateRow_add_smul_self M₁ hij (-1)
  have h3 : D M₃ = D M₂ := hD.det_updateRow_add_smul_self M₂ (Ne.symm hij) 1
  have h4 : D M₄ = (-1 : R) * D M₃ := hD.det_updateRow_smul M₃ j (-1)
  have hM₄ : M₄ = M.submatrix (Equiv.swap i j) id := by
    ext k l
    by_cases hkj : k = j
    · subst hkj
      simp [M₄, M₃, M₂, M₁, hij, Ne.symm hij]
    · by_cases hki : k = i
      · subst hki
        simp [M₄, M₃, M₂, M₁, hij, Ne.symm hij]
      · simp [M₄, M₃, M₂, M₁, hkj, hki, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [← hM₄, h4, h3, h2, h1, neg_one_mul]

/-- Scaling every row of a diagonal matrix by its diagonal entry gives `∏ i, d i`. -/
theorem det_diagonal_of_isDeterminantFunction {n : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin n) (Fin n) R → R} (hD : IsDeterminantFunction D) (d : Fin n → R) :
    D (Matrix.diagonal d) = ∏ i : Fin n, d i := by
  suffices h : ∀ s : Finset (Fin n),
      D (Matrix.diagonal fun i => if i ∈ s then d i else 1) = ∏ i ∈ s, d i by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hone : (Matrix.diagonal fun _ : Fin n => (1 : R)) = 1 := Matrix.diagonal_one
    simp [hone, hD.det_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let A := Matrix.diagonal fun i : Fin n => if i ∈ s then d i else 1
    have hupd : A.updateRow a (d a • A a) =
        Matrix.diagonal fun i : Fin n => if i ∈ insert a s then d i else 1 := by
      ext i j
      by_cases hia : i = a
      · subst hia
        by_cases hij : i = j
        · subst hij
          simp [A, ha]
        · simp [A, hij]
      · by_cases hij : i = j
        · subst hij
          simp [A, hia]
        · simp [A, hia, hij]
    rw [← hupd, hD.det_updateRow_smul A a (d a), ih]

/-! ### Uniqueness of Determinant Over Fields -/

private def elimCol {n : ℕ} {K : Type*} [Field K]
    (M₁ : Matrix (Fin n) (Fin n) K) (r₀ c₀ : Fin n) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i ≠ r₀ ∧ i ∈ s then M₁ i j + (-M₁ i c₀ / M₁ r₀ c₀) * M₁ r₀ j else M₁ i j

private lemma elimCol_det_eq {n : ℕ} {K : Type*} [Field K]
    {D : Matrix (Fin n) (Fin n) K → K} (hD : IsDeterminantFunction D)
    (M₁ : Matrix (Fin n) (Fin n) K) (r₀ c₀ : Fin n) (s : Finset (Fin n)) :
    D (elimCol M₁ r₀ c₀ s) = D M₁ ∧ (elimCol M₁ r₀ c₀ s).det = M₁.det := by
  induction s using Finset.induction_on with
  | empty =>
    have hempty : elimCol M₁ r₀ c₀ ∅ = M₁ := by
      ext i j
      simp [elimCol]
    rw [hempty]
    exact ⟨rfl, rfl⟩
  | @insert a s ha ihs =>
    by_cases har : a = r₀
    · have hins : elimCol M₁ r₀ c₀ (insert a s) = elimCol M₁ r₀ c₀ s := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [elimCol, har]
        · simp [elimCol, hia]
      rw [hins]
      exact ihs
    · have hupd : (elimCol M₁ r₀ c₀ s).updateRow a
          ((elimCol M₁ r₀ c₀ s) a + (-M₁ a c₀ / M₁ r₀ c₀) • (elimCol M₁ r₀ c₀ s) r₀) =
          elimCol M₁ r₀ c₀ (insert a s) := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [elimCol, har, ha]
        · simp [elimCol, hia]
      rw [← hupd, hD.det_updateRow_add_smul_self (elimCol M₁ r₀ c₀ s) (Ne.symm har),
        Matrix.det_updateRow_add_smul_self (elimCol M₁ r₀ c₀ s) har]
      exact ihs

private lemma det_eq_det_of_echelon_step {n : ℕ} {K : Type*} [Field K]
    {D : Matrix (Fin n) (Fin n) K → K} (hD : IsDeterminantFunction D) :
    ∀ (k c r : ℕ) (_hk : n - c = k) (_hrc : r ≤ c) (_hcn : c ≤ n) (M : Matrix (Fin n) (Fin n) K),
      (∀ i j : Fin n, r ≤ i.val → j.val < c → M i j = 0) →
      (r = c → ∀ i j : Fin n, i ≠ j → j.val < c → M i j = 0) →
      D M = M.det := by
  intro k
  induction k with
  | zero =>
    intro c r _hk _hrc _hcn M hzero hdiag
    have hcn_eq : c = n := by omega
    by_cases hrn : r < n
    · let r₀ : Fin n := ⟨r, hrn⟩
      have hrow0 : M r₀ = 0 := by
        ext j
        exact hzero r₀ j le_rfl (by omega)
      rw [det_eq_zero_of_row_zero_of_isDeterminantFunction hD hrow0,
        Matrix.det_eq_zero_of_row_eq_zero r₀ (fun j => hzero r₀ j le_rfl (by omega))]
    · have hrc_eq : r = c := by omega
      have hM : M = Matrix.diagonal (fun i => M i i) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij, hdiag hrc_eq i j hij (by omega)]
      rw [hM, det_diagonal_of_isDeterminantFunction hD, Matrix.det_diagonal]
  | succ k ih =>
    intro c r hk hrc hcn M hzero hdiag
    have hclt : c < n := by omega
    let c₀ : Fin n := ⟨c, hclt⟩
    by_cases hpiv : ∃ p : Fin n, r ≤ p.val ∧ M p c₀ ≠ 0
    · rcases hpiv with ⟨p, hrp, hpne⟩
      have hrlt : r < n := by omega
      let r₀ : Fin n := ⟨r, hrlt⟩
      let M₁ := M.submatrix (Equiv.swap r₀ p) id
      have hD₁ : D M₁ = if r₀ = p then D M else -D M := by
        by_cases hrpeq : r₀ = p
        · subst hrpeq
          simp [M₁]
        · simp [M₁, hrpeq, det_swap_of_isDeterminantFunction hD M hrpeq]
      have hdet₁ : M₁.det = if r₀ = p then M.det else -M.det := by
        by_cases hrpeq : r₀ = p
        · subst hrpeq
          simp [M₁]
        · simp [M₁, hrpeq, Matrix.det_permute (Equiv.swap r₀ p) M]
      have hM₁_piv : M₁ r₀ c₀ ≠ 0 := by
        simpa [M₁] using hpne
      have hM₁_zero : ∀ i j : Fin n, r ≤ i.val → j.val < c → M₁ i j = 0 := by
        intro i j hi hj
        have hswap_ge : r ≤ (Equiv.swap r₀ p i).val := by
          by_cases hir : i = r₀
          · subst hir
            simpa using hrp
          · by_cases hip : i = p
            · subst hip
              simp [r₀]
            · rw [Equiv.swap_apply_of_ne_of_ne hir hip]
              exact hi
        exact hzero (Equiv.swap r₀ p i) j hswap_ge hj
      let B := elimCol M₁ r₀ c₀ Finset.univ
      have hB_zero : ∀ i j : Fin n, r + 1 ≤ i.val → j.val < c + 1 → B i j = 0 := by
        intro i j hi hj
        have hir : i ≠ r₀ := by
          intro h
          have : i.val = r := congrArg Fin.val h
          omega
        by_cases hjc : j.val < c
        · have hr₀j : M₁ r₀ j = 0 := hM₁_zero r₀ j le_rfl hjc
          have hij0 : M₁ i j = 0 := hM₁_zero i j (by omega) hjc
          simp [B, elimCol, hir, hr₀j, hij0]
        · have hjval : j.val = c := by omega
          have hjceq : j = c₀ := Fin.ext hjval
          subst hjceq
          simp only [B, elimCol, of_apply]
          split_ifs with hcond
          · field_simp [hM₁_piv]
            ring
          · exact absurd ⟨hir, Finset.mem_univ i⟩ hcond
      have hB_diag : r + 1 = c + 1 → ∀ i j : Fin n, i ≠ j → j.val < c + 1 → B i j = 0 := by
        intro hrc1 i j hij hj
        have hrc_eq : r = c := by omega
        have hr₀c₀ : r₀ = c₀ := Fin.ext hrc_eq
        by_cases hjc : j.val < c
        · have hr₀j : M₁ r₀ j = 0 := hM₁_zero r₀ j le_rfl hjc
          have hM₁_ij : M₁ i j = 0 := by
            by_cases hir₀ : i = r₀
            · subst hir₀
              exact hr₀j
            · by_cases hip : i = p
              · rcases hip with rfl
                have hswap_pr : Equiv.swap r₀ i i = r₀ := Equiv.swap_apply_right r₀ i
                simp only [M₁, submatrix_apply, hswap_pr, id_eq]
                exact hzero r₀ j le_rfl hjc
              · have hswap_i : Equiv.swap r₀ p i = i := Equiv.swap_apply_of_ne_of_ne hir₀ hip
                simp only [M₁, submatrix_apply, hswap_i, id_eq]
                exact hdiag hrc_eq i j hij hjc
          by_cases hir₀ : i = r₀ <;> simp [B, elimCol, hir₀, hr₀j, hM₁_ij]
        · have hjval : j.val = c := by omega
          have hjceq : j = c₀ := Fin.ext hjval
          subst hjceq
          have hir₀ : i ≠ r₀ := by rwa [hr₀c₀]
          simp only [B, elimCol, of_apply]
          split_ifs with hcond
          · field_simp [hM₁_piv]
            ring
          · exact absurd ⟨hir₀, Finset.mem_univ i⟩ hcond
      rcases elimCol_det_eq hD M₁ r₀ c₀ Finset.univ with ⟨hD_B, hdet_B⟩
      have ih_res := ih (c + 1) (r + 1) (by omega) (by omega) (by omega) B hB_zero hB_diag
      rw [hD_B, hD₁] at ih_res
      rw [hdet_B, hdet₁] at ih_res
      by_cases hrpeq : r₀ = p
      · simpa [hrpeq] using ih_res
      · simp only [hrpeq, ↓reduceIte, neg_inj] at ih_res
        exact ih_res
    · push Not at hpiv
      have hzero' : ∀ i j : Fin n, r ≤ i.val → j.val < c + 1 → M i j = 0 := by
        intro i j hi hj
        by_cases hjc : j.val < c
        · exact hzero i j hi hjc
        · have hjval : j.val = c := by omega
          have hjceq : j = c₀ := Fin.ext hjval
          subst hjceq
          exact hpiv i hi
      have hdiag' : r = c + 1 → ∀ i j : Fin n, i ≠ j → j.val < c + 1 → M i j = 0 := by
        intro hrc1
        omega
      exact ih (c + 1) r (by omega) (by omega) (by omega) M hzero' hdiag'

/-- Over a field `K`, Petrunin's three axioms uniquely determine the determinant: `D M = M.det`
for every `n × n` matrix `M`. -/
theorem isDeterminantFunction_unique {n : ℕ} {K : Type*} [Field K]
    {D : Matrix (Fin n) (Fin n) K → K} (hD : IsDeterminantFunction D)
    (M : Matrix (Fin n) (Fin n) K) :
    D M = M.det :=
  det_eq_det_of_echelon_step hD n 0 0 (Nat.sub_zero n) le_rfl (Nat.zero_le n) M
    (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _))

/-! ### Row-0 Cofactor Identity and $3 \times 3$ Expansion -/

/-- Row-0 cofactor decomposition used in Petrunin's deletion–contraction comparison:
`M.det = (M - Matrix.single 0 0 1).det + (M.submatrix Fin.succ Fin.succ).det`. -/
theorem det_eq_det_sub_single_add_det_submatrix {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    M.det = (M - Matrix.single 0 0 1).det + (M.submatrix Fin.succ Fin.succ).det := by
  let M' := M - Matrix.single 0 0 1
  have hsub : ∀ j : Fin (m + 1),
      M'.submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := by
    intro j
    ext i k
    dsimp only [M', submatrix_apply]
    rw [Matrix.sub_apply, Matrix.single_apply_of_row_ne (Fin.succ_ne_zero i).symm, sub_zero]
  rw [Matrix.det_succ_row_zero M, Matrix.det_succ_row_zero M',
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (-1 : R) ^ ((0 : Fin (m + 1)) : ℕ) * M 0 0 *
        (M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det =
      (-1 : R) ^ ((0 : Fin (m + 1)) : ℕ) * M' 0 0 *
        (M'.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det +
        (M.submatrix Fin.succ Fin.succ).det := by
    rw [hsub 0]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    dsimp only [M']
    rw [Matrix.sub_apply, Matrix.single_apply_same]
    ring
  have htail : ∑ j : Fin m,
      (-1 : R) ^ ((j.succ : Fin (m + 1)) : ℕ) * M 0 j.succ *
        (M.submatrix Fin.succ j.succ.succAbove).det =
      ∑ j : Fin m,
        (-1 : R) ^ ((j.succ : Fin (m + 1)) : ℕ) * M' 0 j.succ *
          (M'.submatrix Fin.succ j.succ.succAbove).det := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsub j.succ]
    dsimp only [M']
    rw [Matrix.sub_apply, Matrix.single_apply_of_col_ne 0 0 (Fin.succ_ne_zero j).symm, sub_zero]
  rw [h0, htail]
  ring

/-- Explicit six-term $3 \times 3$ determinant formula matching Petrunin's sign and factor
ordering. -/
theorem det_fin_three_formula {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 1 0 * M 2 1 * M 0 2 + M 2 0 * M 0 1 * M 1 2 -
      M 2 0 * M 1 1 * M 0 2 - M 1 0 * M 0 1 * M 2 2 - M 0 0 * M 2 1 * M 1 2 := by
  rw [Matrix.det_fin_three]
  ring

/-! ### Determinant of `(c + 1) I_m - J_m` and the $4 \times 4$ Benchmark -/

/-- The `m × m` all-ones matrix `J_m`. -/
def constAllOnesMatrix (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R :=
  fun _ _ ↦ 1

/-- The `m × m` Laplacian-minor model matrix `(c + 1) I_m - J_m`, having `c` on the diagonal
and `-1` off the diagonal. -/
def laplacianMinorModel (m : ℕ) {R : Type*} [Ring R] (c : R) : Matrix (Fin m) (Fin m) R :=
  (c + 1) • (1 : Matrix (Fin m) (Fin m) R) - constAllOnesMatrix m R

private lemma laplacianMinorModel_diag {m : ℕ} {R : Type*} [Ring R] (c : R) (i : Fin m) :
    laplacianMinorModel m c i i = c := by
  simp [laplacianMinorModel, constAllOnesMatrix]

private lemma laplacianMinorModel_off_diag {m : ℕ} {R : Type*} [Ring R] (c : R)
    {i j : Fin m} (hij : i ≠ j) :
    laplacianMinorModel m c i j = -1 := by
  simp [laplacianMinorModel, constAllOnesMatrix, hij]

private lemma laplacianMinor_step1 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D ((laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => c + 1 - ((k + 1 : ℕ) : R))) =
      D (laplacianMinorModel (k + 1) c) := by
  have haux : ∀ s : Finset (Fin k),
      D ((laplacianMinorModel (k + 1) c).updateRow 0
        ((laplacianMinorModel (k + 1) c) 0 + ∑ j ∈ s, (laplacianMinorModel (k + 1) c) j.succ)) =
      D (laplacianMinorModel (k + 1) c) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [updateRow_eq_self]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      let A := (laplacianMinorModel (k + 1) c).updateRow 0
        ((laplacianMinorModel (k + 1) c) 0 + ∑ j ∈ s, (laplacianMinorModel (k + 1) c) j.succ)
      have hAa : A a.succ = (laplacianMinorModel (k + 1) c) a.succ := by
        simp [A, Fin.succ_ne_zero]
      have hupd : A.updateRow 0 (A 0 + (1 : R) • A a.succ) =
          (laplacianMinorModel (k + 1) c).updateRow 0
            ((laplacianMinorModel (k + 1) c) 0 +
              ((laplacianMinorModel (k + 1) c) a.succ +
                ∑ j ∈ s, (laplacianMinorModel (k + 1) c) j.succ)) := by
        ext i l
        by_cases hi : i = 0
        · subst hi
          simp only [A, updateRow_self, Pi.add_apply, one_smul, hAa]
          ring
        · simp [A, hi]
      rw [← hupd, hD.det_updateRow_add_smul_self A (Fin.succ_ne_zero a) 1, ih]
  have hrow0 : (laplacianMinorModel (k + 1) c).updateRow 0
      ((laplacianMinorModel (k + 1) c) 0 + ∑ j : Fin k, (laplacianMinorModel (k + 1) c) j.succ) =
      (laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => c + 1 - ((k + 1 : ℕ) : R)) := by
    ext i l
    by_cases hi : i = 0
    · subst hi
      simp only [updateRow_self, Pi.add_apply, Finset.sum_apply]
      induction l using Fin.cases with
      | zero =>
        have hsum : ∑ j : Fin k, laplacianMinorModel (k + 1) c j.succ 0 = -((k : ℕ) : R) := by
          have : ∀ j : Fin k, laplacianMinorModel (k + 1) c j.succ 0 = -1 := fun j =>
            laplacianMinorModel_off_diag c (Fin.succ_ne_zero j)
          simp [Finset.sum_congr rfl fun j _ => this j]
        rw [laplacianMinorModel_diag, hsum]
        push_cast
        ring
      | succ l' =>
        have hsplit : ∑ j : Fin k, laplacianMinorModel (k + 1) c j.succ l'.succ =
            laplacianMinorModel (k + 1) c l'.succ l'.succ +
              ∑ j ∈ Finset.univ.erase l', laplacianMinorModel (k + 1) c j.succ l'.succ :=
          (Finset.add_sum_erase Finset.univ
            (fun j => laplacianMinorModel (k + 1) c j.succ l'.succ) (Finset.mem_univ l')).symm
        have herase : ∑ j ∈ Finset.univ.erase l', laplacianMinorModel (k + 1) c j.succ l'.succ =
            -((k - 1 : ℕ) : R) := by
          have hterm : ∀ j ∈ Finset.univ.erase l',
              laplacianMinorModel (k + 1) c j.succ l'.succ = -1 := by
            intro j hj
            have hjl : j.succ ≠ l'.succ := (Fin.succ_injective k).ne (Finset.ne_of_mem_erase hj)
            exact laplacianMinorModel_off_diag c hjl
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ l'), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rw [laplacianMinorModel_off_diag c (Fin.succ_ne_zero l').symm, hsplit,
          laplacianMinorModel_diag, herase]
        have hlt := l'.isLt
        have hk1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
          rw [Nat.cast_sub hk1]
          norm_num
        rw [hcast]
        push_cast
        ring
    · simp [hi]
  rw [← hrow0]
  exact haux Finset.univ

private lemma laplacianMinor_step3 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D (Matrix.of (Fin.cases (fun _ => (1 : R))
      (fun i' j => if i'.succ = j then c + 1 else 0))) =
    D ((laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => 1)) := by
  let M₂ := (laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => 1)
  let step3Mat : Finset (Fin k) → Matrix (Fin (k + 1)) (Fin (k + 1)) R := fun s =>
    Matrix.of (Fin.cases (fun _ => (1 : R))
      (fun i' j => if i' ∈ s then (if i'.succ = j then c + 1 else 0) else M₂ i'.succ j))
  suffices h : ∀ s : Finset (Fin k), D (step3Mat s) = D M₂ by
    have huniv : step3Mat Finset.univ =
        Matrix.of (Fin.cases (fun _ => (1 : R))
          (fun i' j => if i'.succ = j then c + 1 else 0)) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step3Mat]
      | succ b => simp [step3Mat]
    rw [← huniv]
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    congr 1
    ext i j
    induction i using Fin.cases with
    | zero => simp [step3Mat, M₂]
    | succ b => simp [step3Mat]
  | @insert a s ha ih =>
    have hA0 : step3Mat s 0 = fun _ => 1 := by
      ext j
      simp [step3Mat]
    have hAa : step3Mat s a.succ = M₂ a.succ := by
      ext j
      simp [step3Mat, ha]
    have hupd : (step3Mat s).updateRow a.succ ((step3Mat s) a.succ + (1 : R) • (step3Mat s) 0) =
        step3Mat (insert a s) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step3Mat, (Fin.succ_ne_zero a).symm]
      | succ b =>
        by_cases hba : b = a
        · subst hba
          simp only [updateRow_self, Pi.add_apply, one_smul, hAa, hA0, step3Mat, of_apply,
            Fin.cases_succ, Finset.mem_insert_self, ↓reduceIte]
          by_cases hj : b.succ = j
          · subst hj
            simp [M₂, Fin.succ_ne_zero, laplacianMinorModel_diag]
          · simp [M₂, Fin.succ_ne_zero, laplacianMinorModel_off_diag c hj, hj]
        · have hbs : b.succ ≠ a.succ := (Fin.succ_injective k).ne hba
          simp [step3Mat, hbs, hba]
    rw [← hupd, hD.det_updateRow_add_smul_self (step3Mat s) (Fin.succ_ne_zero a).symm 1, ih]

private lemma laplacianMinor_step4 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) (c : R) :
    D (Matrix.of (Fin.cases (fun _ => (1 : R))
      (fun i' j => if i'.succ = j then c + 1 else 0))) =
    (c + 1) ^ k * D ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ => 1)) := by
  let M₄ := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ => 1)
  let step4Mat : Finset (Fin k) → Matrix (Fin (k + 1)) (Fin (k + 1)) R := fun s =>
    Matrix.of (Fin.cases (fun _ => (1 : R))
      (fun i' j => if i' ∈ s then (if i'.succ = j then c + 1 else 0)
        else (if i'.succ = j then 1 else 0)))
  suffices h : ∀ s : Finset (Fin k), D (step4Mat s) = (c + 1) ^ s.card * D M₄ by
    have huniv : step4Mat Finset.univ =
        Matrix.of (Fin.cases (fun _ => (1 : R))
          (fun i' j => if i'.succ = j then c + 1 else 0)) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step4Mat]
      | succ b => simp [step4Mat]
    rw [← huniv, h Finset.univ, Finset.card_univ, Fintype.card_fin]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    ext i j
    induction i using Fin.cases with
    | zero => simp [step4Mat, M₄]
    | succ b =>
      by_cases hj : b.succ = j
      · subst hj
        simp [step4Mat, M₄, Fin.succ_ne_zero]
      · simp [step4Mat, M₄, Fin.succ_ne_zero, hj]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    have hupd : (step4Mat s).updateRow a.succ ((c + 1) • (step4Mat s) a.succ) =
        step4Mat (insert a s) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [step4Mat, (Fin.succ_ne_zero a).symm]
      | succ b =>
        by_cases hba : b = a
        · subst hba
          by_cases hj : b.succ = j
          · rcases hj with rfl
            simp [step4Mat, ha]
          · simp [step4Mat, ha, hj]
        · have hbs : b.succ ≠ a.succ := (Fin.succ_injective k).ne hba
          simp [step4Mat, hbs, hba]
    rw [← hupd, hD.det_updateRow_smul (step4Mat s) a.succ (c + 1), ih]

private lemma laplacianMinor_step5 {k : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) R → R} (hD : IsDeterminantFunction D) :
    D ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ => 1)) = 1 := by
  let M₄ := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).updateRow 0 (fun _ => 1)
  have haux : ∀ s : Finset (Fin k),
      D (M₄.updateRow 0 (M₄ 0 + ∑ j ∈ s, (-1 : R) • M₄ j.succ)) = D M₄ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [updateRow_eq_self]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      let A := M₄.updateRow 0 (M₄ 0 + ∑ j ∈ s, (-1 : R) • M₄ j.succ)
      have hAa : A a.succ = M₄ a.succ := by simp [A, Fin.succ_ne_zero]
      have hupd : A.updateRow 0 (A 0 + (-1 : R) • A a.succ) =
          M₄.updateRow 0 (M₄ 0 + ((-1 : R) • M₄ a.succ + ∑ j ∈ s, (-1 : R) • M₄ j.succ)) := by
        ext i l
        by_cases hi : i = 0
        · subst hi
          simp only [A, updateRow_self, Pi.add_apply, hAa]
          ring
        · simp [A, hi]
      rw [← hupd, hD.det_updateRow_add_smul_self A (Fin.succ_ne_zero a) (-1), ih]
  have hone : M₄.updateRow 0 (M₄ 0 + ∑ j : Fin k, (-1 : R) • M₄ j.succ) = 1 := by
    ext i j
    induction i using Fin.cases with
    | zero =>
      simp only [updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      induction j using Fin.cases with
      | zero =>
        have h0 : ∀ a : Fin k, M₄ a.succ 0 = 0 := fun a => by simp [M₄, Fin.succ_ne_zero]
        simp [M₄, h0]
      | succ l' =>
        have hsplit : ∑ a : Fin k, (-1 : R) * M₄ a.succ l'.succ =
            (-1 : R) * M₄ l'.succ l'.succ +
              ∑ a ∈ Finset.univ.erase l', (-1 : R) * M₄ a.succ l'.succ :=
          (Finset.add_sum_erase Finset.univ
            (fun a => (-1 : R) * M₄ a.succ l'.succ) (Finset.mem_univ l')).symm
        have herase : ∑ a ∈ Finset.univ.erase l', (-1 : R) * M₄ a.succ l'.succ = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hal : a.succ ≠ l'.succ := (Fin.succ_injective k).ne (Finset.ne_of_mem_erase ha)
          simp [M₄, Fin.succ_ne_zero, hal]
        rw [hsplit, herase]
        simp [M₄, Fin.succ_ne_zero, one_apply_ne (Fin.succ_ne_zero l').symm]
    | succ b =>
      by_cases hbj : b.succ = j
      · rcases hbj with rfl
        simp [M₄, Fin.succ_ne_zero]
      · simp [M₄, Fin.succ_ne_zero, hbj]
  have h := haux Finset.univ
  rw [hone, hD.det_one] at h
  exact h.symm

/-- Petrunin's five-step row-operation evaluation of `D ((c + 1) I_m - J_m)` directly from the
three determinant axioms `IsDeterminantFunction D`. -/
theorem det_laplacianMinorModel_of_isDeterminantFunction {m : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin m) (Fin m) R → R} (hD : IsDeterminantFunction D)
    (hm : 1 ≤ m) (c : R) :
    D (laplacianMinorModel m c) = (c + 1 - (m : R)) * (c + 1) ^ (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hsmul : ((laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => 1)).updateRow 0
      ((c + 1 - ((k + 1 : ℕ) : R)) •
        ((laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => 1)) 0) =
      (laplacianMinorModel (k + 1) c).updateRow 0 (fun _ => c + 1 - ((k + 1 : ℕ) : R)) := by
    ext i l
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  rw [← laplacianMinor_step1 hD c, ← hsmul, hD.det_updateRow_smul,
    ← laplacianMinor_step3 hD c, laplacianMinor_step4 hD c, laplacianMinor_step5 hD]
  simp only [Nat.succ_sub_one, mul_one, Nat.succ_eq_add_one]

/-- Closed-form determinant of `(c + 1) I_m - J_m` over any commutative ring `R`:
`det ((c + 1) I_m - J_m) = (c + 1 - m) * (c + 1) ^ (m - 1)` for `1 ≤ m`. -/
theorem det_laplacianMinorModel {m : ℕ} {R : Type*} [CommRing R] (hm : 1 ≤ m) (c : R) :
    (laplacianMinorModel m c).det = (c + 1 - (m : R)) * (c + 1) ^ (m - 1) :=
  det_laplacianMinorModel_of_isDeterminantFunction matrixDet_isDeterminantFunction hm c

/-- Petrunin's $4 \times 4$ benchmark determinant: `det (5 I_4 - J_4) = 5 ^ 3` (`= 125`). -/
theorem det_benchmark_four_by_four :
    (laplacianMinorModel 4 (4 : ℤ)).det = 5 ^ 3 := by
  rw [det_laplacianMinorModel (by decide : 1 ≤ 4)]
  norm_num

/-- Cayley minor specialization: for `n ≥ 2`, `det (n I_{n - 1} - J_{n - 1}) = n ^ (n - 2)`. -/
theorem det_laplacianMinorModel_cayley {n : ℕ} (hn : 2 ≤ n) :
    (laplacianMinorModel (n - 1) ((n : ℤ) - 1)).det = (n : ℤ) ^ (n - 2) := by
  rw [det_laplacianMinorModel (by omega)]
  have h1 : ((n : ℤ) - 1 + 1 - ((n - 1 : ℕ) : ℤ)) = 1 := by
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
    linarith
  have h2 : ((n : ℤ) - 1 + 1) = (n : ℤ) := by ring
  have h3 : n - 1 - 1 = n - 2 := by omega
  rw [h1, h2, h3, one_mul]

end Papers.arxiv_1803_03749
