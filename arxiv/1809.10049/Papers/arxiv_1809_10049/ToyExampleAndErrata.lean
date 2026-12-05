module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Varma, Jelena Kovačević, "Sampling
   Theory for Graph Signals on Product Graphs", arXiv:1809.10049 (v1),
   https://arxiv.org/abs/1809.10049. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_1809_10049.SingleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section IV-B Toy Example and Proof-Step Rank Counterexample

Formalizes the concrete two-factor product-graph toy example from Section IV-B (`main.tex:282-321`
and `toy.pdf`) and constructs a concrete counterexample to the intermediate rank identity asserted
in the proof of Theorem 2 (Eq. (15), `main.tex:260-262`) of Rohan Varma and Jelena Kovačević,
*Sampling Theory for Graph Signals on Product Graphs* (`arXiv:1809.10049v1`).

## Main declarations

- `toyGraphShift1`, `toyGraphShift2`, `toyProductGraphShift`: weighted shift matrices of the
  4-node and 3-node atom graphs from `toy.pdf` and their 12-node Kronecker product.
- `toyEigvec2Neg`, `toyEigvec2Pos`, `toyGraphShift2_mulVec_eigvecNeg`,
  `toyGraphShift2_mulVec_eigvecPos`, `toyPhi2_colSpan_eq_eigenspace`: exact eigenvectors of
  `toyGraphShift2` for eigenvalues `-√2` and `√2` spanning the column space of `toyPhi2`.
- `toyPsi1`, `toyPhi1`, `toyPsi2`, `toyPhi2`, `toyPsi`, `toyPhi`: atom and Kronecker-product
  sampling and interpolation matrices from `main.tex:291-318`.
- `toyPsi1_mul_toyPhi1`, `toyPsi2_mul_toyPhi2`, `toyPsi_mul_toyPhi`, `toy_projector_idempotent`,
  `toy_perfect_recovery_colSpace`, `toy_perfect_recovery_of_mem_colSpan`: left-inverse, idempotence,
  and exact recovery identities on the 6-dimensional column space of `toyPhi`.
- `erratumV`, `erratumPsi`, `rank_mul_firstCols_le`, `erratum_proof_rank_counterexample`:
  explicit `J = 2`, `S = 4`, `K = 3` counterexample showing `rank(Ψ * V_{(K)}) = 3 ≠ 4 = R₁ * R₂`.

## Source correspondence

- `main.tex` (`arXiv:1809.10049v1`), Section IV-A and Section IV-B:
  - Figure 3 (`toy.pdf`, `main.tex:282-286`): `toyGraphShift1`, `toyGraphShift2`,
    `toyProductGraphShift`.
  - Section IV-B (`main.tex:291-321`): `toyPsi1`, `toyPhi1`, `toyPsi2`, `toyPhi2`, `toyPsi`,
    `toyPhi`, `toyPsi_mul_toyPhi`, and `toy_perfect_recovery_colSpace`.
  - Proof of Theorem 2 (Eq. (15), `main.tex:260-262`): `erratum_proof_rank_counterexample`.

## Formalization notes

In `main.tex:261` (Eq. (15)), the proof of Theorem 2 writes
`\Psi \mathbf{V}_{(K)} = \bigotimes_{j=1}^J \Psi^{(j)} \mathbf{V}^{(j)}_{R_{(j)}}` and
`\mathrm{rank}(\Psi \mathbf{V}_{(K)}) = \prod_{j=1}^J R_{(l)}`. Because `\mathbf{V}_{(K)}` has
`K` columns whereas `\bigotimes_{j=1}^J \mathbf{V}^{(j)}_{R_j}` has `S = \prod_{j=1}^J R_j`
columns, `\mathrm{rank}(\Psi \mathbf{V}_{(K)}) ≤ K < S` whenever `K < S`;
`erratum_proof_rank_counterexample` exhibits `J = 2`, `R₁ = R₂ = 2`, `S = 4`, `K = 3` with
`\mathrm{rank}(\Psi \mathbf{V}_{(K)}) = 3 ≠ 4`.
-/

public section

namespace Papers.arxiv_1809_10049

open Matrix
open scoped Kronecker

section ToyExample

/-- Weighted adjacency shift matrix `A₁ : Matrix (Fin 4) (Fin 4) ℝ` of the first 4-node graph atom
in `toy.pdf` (0-indexed for nodes `{1, 2, 3, 4}`), with symmetric edge weights `(0, 1) = 0.2`,
`(1, 2) = 0.4`, `(1, 3) = 0.4`, and `(0, 3) = 1`. -/
@[expose] def toyGraphShift1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => 0.2
    | 1, 2 | 2, 1 => 0.4
    | 1, 3 | 3, 1 => 0.4
    | 0, 3 | 3, 0 => 1
    | _, _ => 0

/-- Adjacency shift matrix `A₂ : Matrix (Fin 3) (Fin 3) ℝ` of the second 3-node path graph atom in
`toy.pdf` (0-indexed for nodes `{1, 2, 3}`), with symmetric unit-weight edges `(0, 1)` and `(1, 2)`.
-/
@[expose] def toyGraphShift2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => 1
    | 1, 2 | 2, 1 => 1
    | _, _ => 0

/-- Product graph shift `A = A₁ ⊗ A₂` on the 12-vertex product graph in `toy.pdf`. -/
@[expose] def toyProductGraphShift : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  toyGraphShift1 ⊗ₖ toyGraphShift2

theorem toyProductGraphShift_def :
    toyProductGraphShift = toyGraphShift1 ⊗ₖ toyGraphShift2 :=
  rfl

/-- The first atom graph shift matrix `toyGraphShift1` is symmetric. -/
theorem toyGraphShift1_isSymm : toyGraphShift1.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The second atom graph shift matrix `toyGraphShift2` is symmetric. -/
theorem toyGraphShift2_isSymm : toyGraphShift2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The product graph shift matrix `toyProductGraphShift` is symmetric. -/
theorem toyProductGraphShift_isSymm : toyProductGraphShift.IsSymm := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [toyProductGraphShift, toyGraphShift1_isSymm.apply, toyGraphShift2_isSymm.apply]

/-- Sampling operator `Ψ^{(1)} : Matrix (Fin 3) (Fin 4) ℝ` for the first graph atom (`main.tex`). -/
@[expose] def toyPsi1 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1
    | _, _ => 0

/-- Interpolation operator `Φ^{(1)} : Matrix (Fin 4) (Fin 3) ℝ` for the first graph atom
(`main.tex`). -/
@[expose] def toyPhi1 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | 3, 0 => 0.69
    | 3, 1 => 2.21
    | 3, 2 => -1
    | _, _ => 0

/-- Sampling operator `Ψ^{(2)} : Matrix (Fin 2) (Fin 3) ℝ` for the second graph atom (`main.tex`).
-/
@[expose] def toyPsi2 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | _, _ => 0

/-- Interpolation operator `Φ^{(2)} : Matrix (Fin 3) (Fin 2) ℝ` for the second graph atom
(`main.tex`). -/
@[expose] def toyPhi2 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Product-graph sampling operator `Ψ = Ψ^{(1)} ⊗ Ψ^{(2)}` selecting 6 of the 12 product nodes. -/
@[expose] def toyPsi : Matrix (Fin 3 × Fin 2) (Fin 4 × Fin 3) ℝ :=
  toyPsi1 ⊗ₖ toyPsi2

/-- Product-graph interpolation operator `Φ = Φ^{(1)} ⊗ Φ^{(2)}`. -/
@[expose] def toyPhi : Matrix (Fin 4 × Fin 3) (Fin 3 × Fin 2) ℝ :=
  toyPhi1 ⊗ₖ toyPhi2

theorem toyPsi_def : toyPsi = toyPsi1 ⊗ₖ toyPsi2 :=
  rfl

theorem toyPhi_def : toyPhi = toyPhi1 ⊗ₖ toyPhi2 :=
  rfl

/-- `Φ^{(1)}` is a right inverse of `Ψ^{(1)}`: `Ψ^{(1)} * Φ^{(1)} = 1`. -/
theorem toyPsi1_mul_toyPhi1 : toyPsi1 * toyPhi1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toyPsi1, toyPhi1, Matrix.mul_apply, Fin.sum_univ_four]

/-- `Φ^{(2)}` is a right inverse of `Ψ^{(2)}`: `Ψ^{(2)} * Φ^{(2)} = 1`. -/
theorem toyPsi2_mul_toyPhi2 : toyPsi2 * toyPhi2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toyPsi2, toyPhi2, Matrix.mul_apply, Fin.sum_univ_three]

/-- The product interpolation operator `toyPhi` is a right inverse of `toyPsi`:
`toyPsi * toyPhi = 1`. -/
theorem toyPsi_mul_toyPhi : toyPsi * toyPhi = 1 := by
  rw [toyPsi, toyPhi, ← Matrix.mul_kronecker_mul, toyPsi1_mul_toyPhi1, toyPsi2_mul_toyPhi2]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.one_apply, h1, h2]

/-- The product-graph recovery operator `toyPhi * toyPsi` is an idempotent projector. -/
theorem toy_projector_idempotent : (toyPhi * toyPsi) * (toyPhi * toyPsi) = toyPhi * toyPsi := by
  calc
    (toyPhi * toyPsi) * (toyPhi * toyPsi)
      = toyPhi * ((toyPsi * toyPhi) * toyPsi) := by simp only [Matrix.mul_assoc]
    _ = toyPhi * toyPsi := by rw [toyPsi_mul_toyPhi, Matrix.one_mul]

/-- Perfect recovery on the 6-dimensional column space of `toyPhi = toyPhi1 ⊗ₖ toyPhi2`: every
signal `x = toyPhi *ᵥ c` satisfies `toyPhi *ᵥ (toyPsi *ᵥ x) = x`. -/
theorem toy_perfect_recovery_colSpace (c : Fin 3 × Fin 2 → ℝ) :
    toyPhi *ᵥ (toyPsi *ᵥ (toyPhi *ᵥ c)) = toyPhi *ᵥ c := by
  calc
    toyPhi *ᵥ (toyPsi *ᵥ (toyPhi *ᵥ c))
      = (toyPhi * (toyPsi * toyPhi)) *ᵥ c := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = toyPhi *ᵥ c := by rw [toyPsi_mul_toyPhi, Matrix.mul_one]

/-- Perfect recovery for every signal in `Submodule.span ℝ (Set.range toyPhi.col)`, and hence for
any 3-dimensional subspace of columns of `toyPhi`. -/
theorem toy_perfect_recovery_of_mem_colSpan {x : Fin 4 × Fin 3 → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range toyPhi.col)) :
    toyPhi *ᵥ (toyPsi *ᵥ x) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩
    have hcol : toyPhi.col j = toyPhi *ᵥ Pi.single j 1 := by
      ext i
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    exact toy_perfect_recovery_colSpace (Pi.single j 1)
  | zero => simp
  | add u v _ _ hu hv => simp [mulVec_add, hu, hv]
  | smul a u _ hu => simp [mulVec_smul, hu]

/-- Eigenvector `[-1/2, √2 / 2, -1/2]` of `toyGraphShift2` for eigenvalue `-√2`. -/
@[expose] noncomputable def toyEigvec2Neg : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | 0 => -1 / 2
    | 1 => Real.sqrt 2 / 2
    | 2 => -1 / 2

/-- Eigenvector `[1/2, √2 / 2, 1/2]` of `toyGraphShift2` for eigenvalue `√2`. -/
@[expose] noncomputable def toyEigvec2Pos : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | 0 => 1 / 2
    | 1 => Real.sqrt 2 / 2
    | 2 => 1 / 2

/-- `toyEigvec2Neg` is an eigenvector of `toyGraphShift2` with eigenvalue `-√2`. -/
theorem toyGraphShift2_mulVec_eigvecNeg :
    toyGraphShift2 *ᵥ toyEigvec2Neg = (-Real.sqrt 2) • toyEigvec2Neg := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [toyGraphShift2, toyEigvec2Neg, mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith

/-- `toyEigvec2Pos` is an eigenvector of `toyGraphShift2` with eigenvalue `√2`. -/
theorem toyGraphShift2_mulVec_eigvecPos :
    toyGraphShift2 *ᵥ toyEigvec2Pos = Real.sqrt 2 • toyEigvec2Pos := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [toyGraphShift2, toyEigvec2Pos, mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith

private theorem toyPhi2_col0_eq :
    toyPhi2.col 0 = (Real.sqrt 2 / 2) • (toyEigvec2Pos + toyEigvec2Neg) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [toyPhi2, toyEigvec2Pos, toyEigvec2Neg] <;> nlinarith

private theorem toyPhi2_col1_eq :
    toyPhi2.col 1 = toyEigvec2Pos - toyEigvec2Neg := by
  ext i
  fin_cases i <;> simp [toyPhi2, toyEigvec2Pos, toyEigvec2Neg] <;> norm_num

private theorem toyEigvec2Neg_eq :
    toyEigvec2Neg = (Real.sqrt 2 / 2) • toyPhi2.col 0 + (-1 / 2 : ℝ) • toyPhi2.col 1 := by
  ext i
  fin_cases i <;> simp [toyPhi2, toyEigvec2Neg, Function.swap]

private theorem toyEigvec2Pos_eq :
    toyEigvec2Pos = (Real.sqrt 2 / 2) • toyPhi2.col 0 + (1 / 2 : ℝ) • toyPhi2.col 1 := by
  ext i
  fin_cases i <;> simp [toyPhi2, toyEigvec2Pos, Function.swap]

/-- The columns of `toyPhi2` span the exact same 2-dimensional eigenspace of `toyGraphShift2` as
`toyEigvec2Neg` and `toyEigvec2Pos`. -/
theorem toyPhi2_colSpan_eq_eigenspace :
    Submodule.span ℝ (Set.range toyPhi2.col) =
      Submodule.span ℝ ({toyEigvec2Neg, toyEigvec2Pos} : Set (Fin 3 → ℝ)) := by
  set E := Submodule.span ℝ ({toyEigvec2Neg, toyEigvec2Pos} : Set (Fin 3 → ℝ))
  have hneg_mem : toyEigvec2Neg ∈ E := Submodule.subset_span (by simp)
  have hpos_mem : toyEigvec2Pos ∈ E := Submodule.subset_span (by simp)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change toyPhi2.col 0 ∈ E
      rw [toyPhi2_col0_eq]
      exact E.smul_mem _ (E.add_mem hpos_mem hneg_mem)
    · change toyPhi2.col 1 ∈ E
      rw [toyPhi2_col1_eq]
      exact E.sub_mem hpos_mem hneg_mem
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · rw [toyEigvec2Neg_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨1, rfl⟩)))
    · rw [toyEigvec2Pos_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨1, rfl⟩)))

end ToyExample

section Theorem2ProofCounterexample

/-- Product eigenvector matrix `V = V₁ ⊗ V₂ = 1` on `Fin 4` (identifying `Fin 2 × Fin 2` with
`Fin 4` via `finProdFinEquiv`) for the counterexample to `main.tex:261`. -/
@[expose] def erratumV : Matrix (Fin 4) (Fin 4) ℝ :=
  1

/-- Product sampling matrix `Ψ = Ψ₁ ⊗ Ψ₂ = 1` on `Fin 4` with `R₁ = R₂ = 2` and `S = 4` for the
counterexample to `main.tex:261`. -/
@[expose] def erratumPsi : Matrix (Fin 4) (Fin 4) ℝ :=
  1

theorem erratumV_def : erratumV = 1 :=
  rfl

theorem erratumPsi_def : erratumPsi = 1 :=
  rfl

/-- Reindexing `(1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)` along
`finProdFinEquiv.symm` yields `erratumV` (and `erratumPsi`). -/
theorem kronecker_one_submatrix_finProdFinEquiv :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm = erratumV := by
  ext i j
  simp [erratumV, Matrix.one_apply]

/-- General rank upper bound: for any `Ψ : Matrix (Fin S) (Fin N) ℝ` and `K ≤ N`,
`rank(Ψ * V_{(K)}) ≤ K`, so `rank(Ψ * V_{(K)}) ≠ S` whenever `K < S`. -/
theorem rank_mul_firstCols_le {N S K : ℕ} (Ψ : Matrix (Fin S) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin N) ℝ) (hK : K ≤ N) :
    (Ψ * firstCols V K hK).rank ≤ K :=
  le_trans (Matrix.rank_mul_le_right Ψ (firstCols V K hK))
    (by simpa using Matrix.rank_le_width (firstCols V K hK))

/-- Concrete counterexample to the rank claim `\mathrm{rank}(\Psi \mathbf{V}_{(K)}) = \prod R_j`
in the proof of Theorem 2 (Eq. (15), `main.tex:261`): for `J = 2`, `N₁ = N₂ = 2`, `R₁ = R₂ = 2`,
`S = 4`, `K = 3`, `V₁ = V₂ = 1`, and `Ψ₁ = Ψ₂ = 1`, we have `rank(Ψ * V_{(3)}) = 3 ≠ 2 * 2`. -/
theorem erratum_proof_rank_counterexample :
    (erratumPsi * firstCols erratumV 3 (by decide)).rank = 3 ∧
      (erratumPsi * firstCols erratumV 3 (by decide)).rank ≠ 2 * 2 := by
  have hprod : erratumPsi * firstCols erratumV 3 (by decide) =
      firstCols (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 (by decide) := by
    simp [erratumPsi, erratumV]
  have hcol_li : LinearIndependent ℝ
      (fun k : Fin 3 ↦ (firstCols (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 (by decide)).col k) := by
    have hone_li : LinearIndependent ℝ (1 : Matrix (Fin 4) (Fin 4) ℝ).col :=
      (Matrix.linearIndependent_col_iff_isUnit).mpr isUnit_one
    exact hone_li.comp (Fin.castLE (by decide)) (Fin.castLE_injective (by decide))
  have hrank : (erratumPsi * firstCols erratumV 3 (by decide)).rank = 3 := by
    rw [hprod, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol_li, Fintype.card_fin]
  exact ⟨hrank, by omega⟩

end Theorem2ProofCounterexample

end Papers.arxiv_1809_10049
