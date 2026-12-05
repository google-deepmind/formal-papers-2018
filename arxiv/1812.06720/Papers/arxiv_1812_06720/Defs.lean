module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milena Veneva and Alexander Ayriyan, "Symbolic Algorithm for Solving SLAEs with Heptadiagonal
Coefficient Matrices", arXiv:1812.06720v1 (https://arxiv.org/abs/1812.06720, DOI:
10.26456/mmg/2018-633). Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Heptadiagonal Matrices and Leading Principal Minors

Definitions and structural APIs for $N \times N$ heptadiagonal coefficient matrices
$A = \mathrm{heptadiag}(\mathbf{c}^*, \mathbf{b}^*, \mathbf{a}^*, \mathbf{d}, \mathbf{a},
\mathbf{b}, \mathbf{c})$ and 0-indexed leading principal submatrices and minors $M_k$ from
Veneva–Ayriyan (`arXiv:1812.06720v1`, Sections 2–3):

1. **Heptadiagonal predicate and constructor**: `IsHeptadiagonal`, `heptadiag`, entry evaluation
   lemmas, diagonal-extraction maps `heptaSupVec` / `heptaSubVec`, ring-homomorphism and
   diagonal-addition compatibility, and the exact characterization
   `isHeptadiagonal_iff_exists_heptadiag`.
2. **Leading principal submatrices and minors**: `leadingPrincipalSubmatrix` and
   `leadingPrincipalMinor` on `Fin (k.val + 1)` for `k : Fin N`, base and full-dimension values
   $M_0 = A_{0,0}$ and $M_{N-1} = \det(A)$, triangular restriction preservation, and the
   factorization `leadingPrincipalMinor (L * U) k = (∏ j ≤ k, L j j) * (∏ j ≤ k, U j j)`.

## Main declarations

* `Papers.arxiv_1812_06720.IsHeptadiagonal`, `Papers.arxiv_1812_06720.isHeptadiagonal_def`,
  `Papers.arxiv_1812_06720.heptadiag`, `Papers.arxiv_1812_06720.heptadiag_def`,
  `Papers.arxiv_1812_06720.heptadiag_apply_self`,
  `Papers.arxiv_1812_06720.heptadiag_apply_supOne`,
  `Papers.arxiv_1812_06720.heptadiag_apply_supTwo`,
  `Papers.arxiv_1812_06720.heptadiag_apply_supThree`,
  `Papers.arxiv_1812_06720.heptadiag_apply_subOne`,
  `Papers.arxiv_1812_06720.heptadiag_apply_subTwo`,
  `Papers.arxiv_1812_06720.heptadiag_apply_subThree`,
  `Papers.arxiv_1812_06720.heptadiag_apply_of_dist_gt`,
  `Papers.arxiv_1812_06720.isHeptadiagonal_heptadiag`, `Papers.arxiv_1812_06720.heptadiag_map`,
  `Papers.arxiv_1812_06720.heptadiag_add_diagonal`.
* `Papers.arxiv_1812_06720.heptaSupVec`, `Papers.arxiv_1812_06720.heptaSubVec`,
  `Papers.arxiv_1812_06720.heptadiag_extract_eq_of_isHeptadiagonal`,
  `Papers.arxiv_1812_06720.isHeptadiagonal_iff_exists_heptadiag`.
* `Papers.arxiv_1812_06720.leadingPrincipalSubmatrix`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor_zero`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor_last`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor_map`,
  `Papers.arxiv_1812_06720.leadingPrincipalSubmatrix_mul_of_triangular`,
  `Papers.arxiv_1812_06720.leadingPrincipalMinor_mul_of_triangular`.

## Source correspondence

* `arXiv:1812.06720v1`, Section 2 (lines 97–138): `IsHeptadiagonal`, `heptadiag`,
  `isHeptadiagonal_heptadiag`, `isHeptadiagonal_iff_exists_heptadiag`.
* `arXiv:1812.06720v1`, Section 3 (Equation (2), lines 375–399): `leadingPrincipalSubmatrix`,
  `leadingPrincipalMinor`, and triangular minor factorization.
-/

public section

namespace Papers.arxiv_1812_06720

/-! ### 1. Heptadiagonal matrix predicate, constructor, and diagonal extraction -/

section HeptadiagZero

variable {N : ℕ} {R : Type*} [Zero R]

/-- A square matrix `A : Matrix (Fin N) (Fin N) R` is heptadiagonal (`(3, 3)`-banded) if every
entry outside the seven central diagonals (`(i : ℤ) - (j : ℤ) > 3` or `(j : ℤ) - (i : ℤ) > 3`)
vanishes. -/
@[expose] def IsHeptadiagonal (A : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, ((i : ℤ) - (j : ℤ) > 3 ∨ (j : ℤ) - (i : ℤ) > 3) → A i j = 0

/-- Definitional expansion of `IsHeptadiagonal`. -/
theorem isHeptadiagonal_def (A : Matrix (Fin N) (Fin N) R) :
    IsHeptadiagonal A ↔
      ∀ i j : Fin N, ((i : ℤ) - (j : ℤ) > 3 ∨ (j : ℤ) - (i : ℤ) > 3) → A i j = 0 :=
  Iff.rfl

/-- Construct the $N \times N$ heptadiagonal matrix
$\mathrm{heptadiag}(\mathbf{c}^*, \mathbf{b}^*, \mathbf{a}^*, \mathbf{d}, \mathbf{a},
\mathbf{b}, \mathbf{c})$ with main diagonal `d`, superdiagonals `a, b, c`, and subdiagonals
`aStar, bStar, cStar` (each indexed by row `i : Fin N`). -/
@[expose] def heptadiag (cStar bStar aStar d a b c : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun (i j : Fin N) ↦
    if j.val = i.val then d i
    else if j.val = i.val + 1 then a i
    else if j.val = i.val + 2 then b i
    else if j.val = i.val + 3 then c i
    else if i.val = j.val + 1 then aStar i
    else if i.val = j.val + 2 then bStar i
    else if i.val = j.val + 3 then cStar i
    else 0

/-- Definitional expansion of `heptadiag`. -/
theorem heptadiag_def (cStar bStar aStar d a b c : Fin N → R) :
    heptadiag cStar bStar aStar d a b c =
      Matrix.of fun (i j : Fin N) ↦
        if j.val = i.val then d i
        else if j.val = i.val + 1 then a i
        else if j.val = i.val + 2 then b i
        else if j.val = i.val + 3 then c i
        else if i.val = j.val + 1 then aStar i
        else if i.val = j.val + 2 then bStar i
        else if i.val = j.val + 3 then cStar i
        else 0 := rfl

@[simp, grind =]
theorem heptadiag_apply_self (cStar bStar aStar d a b c : Fin N → R) (i : Fin N) :
    heptadiag cStar bStar aStar d a b c i i = d i := by
  simp [heptadiag]

/-- First superdiagonal entry `(i, j)` of `heptadiag` when `j.val = i.val + 1`. -/
@[simp, grind =]
theorem heptadiag_apply_supOne (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : j.val = i.val + 1) :
    heptadiag cStar bStar aStar d a b c i j = a i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Second superdiagonal entry `(i, j)` of `heptadiag` when `j.val = i.val + 2`. -/
@[simp, grind =]
theorem heptadiag_apply_supTwo (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : j.val = i.val + 2) :
    heptadiag cStar bStar aStar d a b c i j = b i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Third superdiagonal entry `(i, j)` of `heptadiag` when `j.val = i.val + 3`. -/
@[simp, grind =]
theorem heptadiag_apply_supThree (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : j.val = i.val + 3) :
    heptadiag cStar bStar aStar d a b c i j = c i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- First subdiagonal entry `(i, j)` of `heptadiag` when `i.val = j.val + 1`. -/
@[simp, grind =]
theorem heptadiag_apply_subOne (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : i.val = j.val + 1) :
    heptadiag cStar bStar aStar d a b c i j = aStar i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Second subdiagonal entry `(i, j)` of `heptadiag` when `i.val = j.val + 2`. -/
@[simp, grind =]
theorem heptadiag_apply_subTwo (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : i.val = j.val + 2) :
    heptadiag cStar bStar aStar d a b c i j = bStar i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Third subdiagonal entry `(i, j)` of `heptadiag` when `i.val = j.val + 3`. -/
@[simp, grind =]
theorem heptadiag_apply_subThree (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : i.val = j.val + 3) :
    heptadiag cStar bStar aStar d a b c i j = cStar i := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Off-band entries of `heptadiag` (with `(i : ℤ) - j > 3` or `(j : ℤ) - i > 3`) vanish. -/
theorem heptadiag_apply_of_dist_gt (cStar bStar aStar d a b c : Fin N → R) {i j : Fin N}
    (hij : (i : ℤ) - (j : ℤ) > 3 ∨ (j : ℤ) - (i : ℤ) > 3) :
    heptadiag cStar bStar aStar d a b c i j = 0 := by
  dsimp [heptadiag]
  split_ifs <;> first | exact (by omega) | rfl

/-- Every matrix constructed by `heptadiag` satisfies `IsHeptadiagonal`. -/
theorem isHeptadiagonal_heptadiag (cStar bStar aStar d a b c : Fin N → R) :
    IsHeptadiagonal (heptadiag cStar bStar aStar d a b c) := by
  rw [isHeptadiagonal_def]
  intro i j hij
  exact heptadiag_apply_of_dist_gt cStar bStar aStar d a b c hij

/-- Extract the `k`-th superdiagonal of `A` as a row-indexed vector (`0` when `i + k ≥ N`). -/
@[expose] def heptaSupVec (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (i : Fin N) : R :=
  if h : i.val + k < N then A i ⟨i.val + k, h⟩ else 0

/-- Extract the `k`-th subdiagonal of `A` as a row-indexed vector (`0` when `i < k`). -/
@[expose] def heptaSubVec (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (i : Fin N) : R :=
  if h : k ≤ i.val then A i ⟨i.val - k, by omega⟩ else 0

theorem heptaSupVec_def (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (i : Fin N) :
    heptaSupVec A k i = if h : i.val + k < N then A i ⟨i.val + k, h⟩ else 0 := rfl

theorem heptaSubVec_def (A : Matrix (Fin N) (Fin N) R) (k : ℕ) (i : Fin N) :
    heptaSubVec A k i = if h : k ≤ i.val then A i ⟨i.val - k, by omega⟩ else 0 := rfl

/-- The `0`-th extracted superdiagonal of `A` equals the main diagonal `i ↦ A i i`. -/
theorem heptaSupVec_zero (A : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    heptaSupVec A 0 i = A i i := by
  simp [heptaSupVec, i.isLt]

/-- The `0`-th extracted subdiagonal of `A` equals the main diagonal `i ↦ A i i`. -/
theorem heptaSubVec_zero (A : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    heptaSubVec A 0 i = A i i := by
  simp [heptaSubVec]

@[simp]
theorem heptaSupVec_apply_of_lt (A : Matrix (Fin N) (Fin N) R) (k : ℕ) {i : Fin N}
    (h : i.val + k < N) :
    heptaSupVec A k i = A i ⟨i.val + k, h⟩ := by
  simp [heptaSupVec, h]

@[simp]
theorem heptaSupVec_apply_of_ge (A : Matrix (Fin N) (Fin N) R) (k : ℕ) {i : Fin N}
    (h : N ≤ i.val + k) :
    heptaSupVec A k i = 0 := by
  simp [heptaSupVec, not_lt.mpr h]

@[simp]
theorem heptaSubVec_apply_of_le (A : Matrix (Fin N) (Fin N) R) (k : ℕ) {i : Fin N}
    (h : k ≤ i.val) :
    heptaSubVec A k i = A i ⟨i.val - k, by omega⟩ := by
  simp [heptaSubVec, h]

@[simp]
theorem heptaSubVec_apply_of_lt (A : Matrix (Fin N) (Fin N) R) (k : ℕ) {i : Fin N}
    (h : i.val < k) :
    heptaSubVec A k i = 0 := by
  simp [heptaSubVec, not_le.mpr h]

/-- Reconstructing a heptadiagonal matrix from its seven extracted diagonals recovers `A`. -/
theorem heptadiag_extract_eq_of_isHeptadiagonal {A : Matrix (Fin N) (Fin N) R}
    (hA : IsHeptadiagonal A) :
    heptadiag (heptaSubVec A 3) (heptaSubVec A 2) (heptaSubVec A 1) (heptaSupVec A 0)
      (heptaSupVec A 1) (heptaSupVec A 2) (heptaSupVec A 3) = A := by
  ext i j
  rw [isHeptadiagonal_def] at hA
  by_cases h0 : j.val = i.val
  · have hij : i = j := Fin.ext h0.symm
    subst hij
    simp
  · by_cases h1 : j.val = i.val + 1
    · rw [heptadiag_apply_supOne _ _ _ _ _ _ _ h1, heptaSupVec_apply_of_lt _ 1 (by omega)]
      congr 1; exact Fin.ext h1.symm
    · by_cases h2 : j.val = i.val + 2
      · rw [heptadiag_apply_supTwo _ _ _ _ _ _ _ h2, heptaSupVec_apply_of_lt _ 2 (by omega)]
        congr 1; exact Fin.ext h2.symm
      · by_cases h3 : j.val = i.val + 3
        · rw [heptadiag_apply_supThree _ _ _ _ _ _ _ h3, heptaSupVec_apply_of_lt _ 3 (by omega)]
          congr 1; exact Fin.ext h3.symm
        · by_cases h4 : i.val = j.val + 1
          · rw [heptadiag_apply_subOne _ _ _ _ _ _ _ h4, heptaSubVec_apply_of_le _ 1 (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h5 : i.val = j.val + 2
            · rw [heptadiag_apply_subTwo _ _ _ _ _ _ _ h5, heptaSubVec_apply_of_le _ 2 (by omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            · by_cases h6 : i.val = j.val + 3
              · rw [heptadiag_apply_subThree _ _ _ _ _ _ _ h6,
                  heptaSubVec_apply_of_le _ 3 (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
              · have hdist : (i : ℤ) - (j : ℤ) > 3 ∨ (j : ℤ) - (i : ℤ) > 3 := by omega
                rw [heptadiag_apply_of_dist_gt _ _ _ _ _ _ _ hdist, hA i j hdist]

/-- A matrix `A : Matrix (Fin N) (Fin N) R` is heptadiagonal (`IsHeptadiagonal A`) if and only if
it arises from `heptadiag` of seven diagonal vectors. -/
theorem isHeptadiagonal_iff_exists_heptadiag (A : Matrix (Fin N) (Fin N) R) :
    IsHeptadiagonal A ↔
      ∃ cStar bStar aStar d a b c, A = heptadiag cStar bStar aStar d a b c :=
  ⟨fun hA ↦ ⟨heptaSubVec A 3, heptaSubVec A 2, heptaSubVec A 1, heptaSupVec A 0,
      heptaSupVec A 1, heptaSupVec A 2, heptaSupVec A 3,
      (heptadiag_extract_eq_of_isHeptadiagonal hA).symm⟩,
    fun ⟨_, _, _, _, _, _, _, hA⟩ ↦ hA ▸ isHeptadiagonal_heptadiag _ _ _ _ _ _ _⟩

/-- Mapping a zero-preserving function over `heptadiag` maps each diagonal vector. -/
theorem heptadiag_map {S F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    (f : F) (cStar bStar aStar d a b c : Fin N → R) :
    (heptadiag cStar bStar aStar d a b c).map f =
      heptadiag (f ∘ cStar) (f ∘ bStar) (f ∘ aStar) (f ∘ d) (f ∘ a) (f ∘ b) (f ∘ c) := by
  ext i j
  dsimp [Matrix.map_apply, heptadiag]
  split_ifs <;> simp [map_zero]

end HeptadiagZero

section HeptadiagAdd

variable {N : ℕ} {R : Type*}

/-- Adding a diagonal matrix to `heptadiag` shifts the main diagonal `d` by `r`. -/
theorem heptadiag_add_diagonal [AddZeroClass R] [DecidableEq (Fin N)]
    (cStar bStar aStar d a b c r : Fin N → R) :
    heptadiag cStar bStar aStar d a b c + Matrix.diagonal r =
      heptadiag cStar bStar aStar (fun i ↦ d i + r i) a b c := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
    simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, heptadiag, hne]

end HeptadiagAdd

/-! ### 2. Leading principal submatrices and minors -/

section LeadingPrincipal

/-- The 0-indexed `k`-th leading principal submatrix of `A : Matrix (Fin N) (Fin N) R`, obtained by
restricting rows and columns to `{0, ..., k}` (`Fin (k.val + 1)`). -/
@[expose] def leadingPrincipalSubmatrix {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k : Fin N) : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) R :=
  A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)

theorem leadingPrincipalSubmatrix_def {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k : Fin N) :
    leadingPrincipalSubmatrix A k = A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt) := rfl

@[simp, grind =]
theorem leadingPrincipalSubmatrix_apply {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k : Fin N) (i j : Fin (k.val + 1)) :
    leadingPrincipalSubmatrix A k i j = A (Fin.castLE k.isLt i) (Fin.castLE k.isLt j) := rfl

/-- The 0-indexed `k`-th leading principal minor $M_k$ of `A : Matrix (Fin N) (Fin N) R`. -/
@[expose] def leadingPrincipalMinor {N : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R)
    (k : Fin N) : R :=
  (leadingPrincipalSubmatrix A k).det

theorem leadingPrincipalMinor_def {N : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin N) (Fin N) R)
    (k : Fin N) :
    leadingPrincipalMinor A k = (leadingPrincipalSubmatrix A k).det := rfl

/-- The `0`-th leading principal minor $M_0$ equals the `(0, 0)` diagonal entry `A 0 0`. -/
@[simp]
theorem leadingPrincipalMinor_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    leadingPrincipalMinor A 0 = A 0 0 := by
  rw [leadingPrincipalMinor, leadingPrincipalSubmatrix]
  have _ : (0 : Fin (n + 1)).val = 0 := Fin.val_zero _
  have _ : Subsingleton (Fin ((0 : Fin (n + 1)).val + 1)) :=
    ⟨fun a b ↦ Fin.ext (by omega)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ 0]
  rfl

/-- The last leading principal minor $M_{N-1}$ equals `A.det`. -/
@[simp]
theorem leadingPrincipalMinor_last {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    leadingPrincipalMinor A (Fin.last n) = A.det := by
  rw [leadingPrincipalMinor, leadingPrincipalSubmatrix]
  simp

/-- Ring homomorphisms commute with `leadingPrincipalMinor`. -/
theorem leadingPrincipalMinor_map {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin N) (Fin N) R) (k : Fin N) :
    leadingPrincipalMinor (A.map f) k = f (leadingPrincipalMinor A k) := by
  rw [leadingPrincipalMinor, leadingPrincipalMinor, leadingPrincipalSubmatrix,
    leadingPrincipalSubmatrix, Matrix.submatrix_map]
  simpa only [RingHom.mapMatrix_apply] using (f.map_det (A.submatrix (Fin.castLE k.isLt)
    (Fin.castLE k.isLt))).symm

/-- Lower triangularity is inherited by every leading principal submatrix. -/
theorem isLowerTriangular_leadingPrincipalSubmatrix {N : ℕ} {R : Type*} [Zero R]
    {L : Matrix (Fin N) (Fin N) R} (hL : L.IsLowerTriangular) (k : Fin N) :
    (leadingPrincipalSubmatrix L k).IsLowerTriangular :=
  fun _ _ hij ↦ hL hij

/-- Upper triangularity is inherited by every leading principal submatrix. -/
theorem isUpperTriangular_leadingPrincipalSubmatrix {N : ℕ} {R : Type*} [Zero R]
    {U : Matrix (Fin N) (Fin N) R} (hU : U.IsUpperTriangular) (k : Fin N) :
    (leadingPrincipalSubmatrix U k).IsUpperTriangular :=
  fun _ _ hij ↦ hU hij

/-- Upper unitriangularity is inherited by every leading principal submatrix. -/
theorem isUpperUnitriangular_leadingPrincipalSubmatrix {N : ℕ} {R : Type*} [Zero R] [One R]
    {U : Matrix (Fin N) (Fin N) R} (hU : U.IsUpperUnitriangular) (k : Fin N) :
    (leadingPrincipalSubmatrix U k).IsUpperUnitriangular :=
  hU.submatrix fun _ _ h ↦ h

/-- Leading principal submatrices commute with `L * U` when `L` is lower triangular. -/
theorem leadingPrincipalSubmatrix_mul_of_triangular {N : ℕ} {R : Type*} [NonAssocSemiring R]
    {L U : Matrix (Fin N) (Fin N) R} (hL : L.IsLowerTriangular) (k : Fin N) :
    leadingPrincipalSubmatrix (L * U) k =
      leadingPrincipalSubmatrix L k * leadingPrincipalSubmatrix U k := by
  ext a b
  dsimp [leadingPrincipalSubmatrix]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsum :
      (∑ m : Fin N, L (Fin.castLE k.isLt a) m * U m (Fin.castLE k.isLt b)) =
        ∑ m ∈ Finset.univ.image (Fin.castLE k.isLt),
          L (Fin.castLE k.isLt a) m * U m (Fin.castLE k.isLt b) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    have hgt : k.val < m.val := by
      by_contra hle
      exact hm (Finset.mem_image.mpr ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have ha_lt : Fin.castLE k.isLt a < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt) hgt
    have hzero : L (Fin.castLE k.isLt a) m = 0 := hL ha_lt
    simp [hzero]
  rw [hsum, Finset.sum_image]
  · rfl
  · intro x _ y _ hxy
    exact Fin.castLE_injective k.isLt hxy

/-- Leading principal minor of a triangular product `L * U` equals the product of the leading
diagonal entries of `L` and `U`. -/
theorem leadingPrincipalMinor_mul_of_triangular {N : ℕ} {R : Type*} [CommRing R]
    {L U : Matrix (Fin N) (Fin N) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (k : Fin N) :
    leadingPrincipalMinor (L * U) k =
      (∏ j : Fin (k.val + 1), L (Fin.castLE k.isLt j) (Fin.castLE k.isLt j)) *
        (∏ j : Fin (k.val + 1), U (Fin.castLE k.isLt j) (Fin.castLE k.isLt j)) := by
  rw [leadingPrincipalMinor, leadingPrincipalSubmatrix_mul_of_triangular hL k, Matrix.det_mul]
  have hLsub : (leadingPrincipalSubmatrix L k).det =
      ∏ j : Fin (k.val + 1), L (Fin.castLE k.isLt j) (Fin.castLE k.isLt j) := by
    simpa [leadingPrincipalSubmatrix] using
      Matrix.det_of_isLowerTriangular _ (isLowerTriangular_leadingPrincipalSubmatrix hL k)
  have hUsub : (leadingPrincipalSubmatrix U k).det =
      ∏ j : Fin (k.val + 1), U (Fin.castLE k.isLt j) (Fin.castLE k.isLt j) := by
    simpa [leadingPrincipalSubmatrix] using
      Matrix.det_of_isUpperTriangular (isUpperTriangular_leadingPrincipalSubmatrix hU k)
  rw [hLsub, hUsub]

end LeadingPrincipal

end Papers.arxiv_1812_06720
