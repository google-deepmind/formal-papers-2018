module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_1810_03699.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Framed Quiver Seeds, $F$-Polynomials, and $C$-Matrices

This module formalizes the framed quiver, $F$-polynomial, and $C$-matrix constructions in Sections
2.1–2.3 and 4 of Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`), together with
the Kronecker counterexample witness for the scalar-multiplied exchange expression on line 98 of
Section 2.1.

1. **Framed quivers, $F$-polynomials, and $C$-matrices**:
   - `Papers.arxiv_1810_03699.CoeffField`, `Papers.arxiv_1810_03699.polyToCoeffField`,
     `Papers.arxiv_1810_03699.frozenY`, and `Papers.arxiv_1810_03699.initialQuiverSeed`:
     ambient rational function field `FractionRing (MvPolynomial K R)` and canonical unframed
     initial seed.
   - `Papers.arxiv_1810_03699.framedQuiverMatrix`,
     `Papers.arxiv_1810_03699.framedQuiverMatrixAt`,
     `Papers.arxiv_1810_03699.framedCMatrixAt`,
     `Papers.arxiv_1810_03699.initialFramedSeed`, `Papers.arxiv_1810_03699.framedSeedAt`, and
     `Papers.arxiv_1810_03699.framedFVar` (together with their 2-cycle multigraph counterparts
     `Papers.arxiv_1810_03699.framedMultigraph`,
     `Papers.arxiv_1810_03699.framedMultigraphEdgesAt`,
     `Papers.arxiv_1810_03699.framedMultigraphCMatrixAt`,
     `Papers.arxiv_1810_03699.initialFramedMultigraphSeed`,
     `Papers.arxiv_1810_03699.framedMultigraphSeedAt`, and
     `Papers.arxiv_1810_03699.framedMultigraphFVar`), proving frozen-label invariance and
     `Function.Embedding.inl` left-submatrix evolution
     (`Papers.arxiv_1810_03699.mutate_inl_congr_of_submatrix_inl`).
2. **Scalar-multiplied vs exponent exchange formula witness**:
   - `Papers.arxiv_1810_03699.linearCoeffExchangeFormula`,
     `Papers.arxiv_1810_03699.kroneckerQuiverMatrix`,
     `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker`, and
     `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker_rat`: witness on
     the initial framed Kronecker quiver on `Fin 2 ⊕ Fin 2` separating the scalar-multiplied
     exchange expression (`y₀ + 2`) from Fomin–Zelevinsky mutation (`y₀ + 1`).

## Main declarations

- `Papers.arxiv_1810_03699.CoeffField`, `Papers.arxiv_1810_03699.polyToCoeffField`,
  `Papers.arxiv_1810_03699.frozenY`, `Papers.arxiv_1810_03699.initialQuiverSeed`
- `Papers.arxiv_1810_03699.framedQuiverMatrix`,
  `Papers.arxiv_1810_03699.framedQuiverMatrixAt`, `Papers.arxiv_1810_03699.framedCMatrixAt`,
  `Papers.arxiv_1810_03699.framedMultigraph`,
  `Papers.arxiv_1810_03699.framedMultigraphEdgesAt`,
  `Papers.arxiv_1810_03699.framedMultigraphCMatrixAt`,
  `Papers.arxiv_1810_03699.initialFramedSeed`,
  `Papers.arxiv_1810_03699.initialFramedMultigraphSeed`,
  `Papers.arxiv_1810_03699.framedSeedAt`, `Papers.arxiv_1810_03699.framedFVar`,
  `Papers.arxiv_1810_03699.framedMultigraphSeedAt`,
  `Papers.arxiv_1810_03699.framedMultigraphFVar`,
  `Papers.arxiv_1810_03699.mutate_inl_congr_of_submatrix_inl`
- `Papers.arxiv_1810_03699.linearCoeffExchangeFormula`,
  `Papers.arxiv_1810_03699.kroneckerQuiverMatrix`,
  `Papers.arxiv_1810_03699.isSkewSymmetric_kroneckerQuiverMatrix`,
  `Papers.arxiv_1810_03699.mutate_initialFramedSeed_kronecker_zero`,
  `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_initialFramedSeed_kronecker_zero`,
  `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker`,
  `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker_rat`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 2.1 (`lines 98–108`): `Papers.arxiv_1810_03699.initialQuiverSeed`,
    `TauCeti.ClusterSeed.clusterVariables`, `TauCeti.ClusterSeed.clusterAlgebra`,
    `Papers.arxiv_1810_03699.linearCoeffExchangeFormula`,
    `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker`.
  - Section 2.2 (`lines 110–115`): `Papers.arxiv_1810_03699.framedQuiverMatrix`,
    `Papers.arxiv_1810_03699.CoeffField`, `Papers.arxiv_1810_03699.frozenY`,
    `Papers.arxiv_1810_03699.initialFramedSeed`, `Papers.arxiv_1810_03699.framedSeedAt`,
    `Papers.arxiv_1810_03699.framedFVar`.
  - Section 2.3 (`lines 118–121`, $C$-matrices): `Papers.arxiv_1810_03699.framedQuiverMatrixAt`,
    `Papers.arxiv_1810_03699.framedCMatrixAt`,
    `Papers.arxiv_1810_03699.framedCMatrixAt_zero`.
  - Section 4 multigraph framed seeds (`line 486`): `Papers.arxiv_1810_03699.framedMultigraph`,
    `Papers.arxiv_1810_03699.framedMultigraphEdgesAt`,
    `Papers.arxiv_1810_03699.framedMultigraphCMatrixAt`,
    `Papers.arxiv_1810_03699.initialFramedMultigraphSeed`,
    `Papers.arxiv_1810_03699.framedMultigraphSeedAt`,
    `Papers.arxiv_1810_03699.framedMultigraphFVar`.

## Formalization notes

In Section 2.1 (`stable_cluster_variables_arxiv.tex`, line 98), the displayed exchange formula
writes scalar multiples $\prod_{B_{jk} > 0} B_{jk} \ell_j + \prod_{B_{kj} > 0} B_{kj} \ell_j$ in
place of the multiplicities-as-exponents products $\prod_{B_{jk} > 0} \ell_j^{B_{jk}} +
\prod_{B_{kj} > 0} \ell_j^{B_{kj}}$ stated equivalently in Step 1 of the arrow algorithm on
line 102 and used throughout Sections 3–5. On the initial framed Kronecker quiver (`Fin 2 ⊕ Fin 2`)
at mutable vertex `0`, line 98 evaluates to `y₀ + 2` whereas true quiver mutation yields
`F₁ = y₀ + 1` (`Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker`,
`Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker_rat`).
-/

public section

namespace Papers.arxiv_1810_03699

open Matrix TauCeti

/-! ### 1. Ambient Rational Function Field, Framed Quivers, $F$-Polynomials, and $C$-Matrices -/

/-- Ambient rational function ring `FractionRing (MvPolynomial K R)` (a field whenever `R` is a
domain). -/
abbrev CoeffField (K R : Type*) [CommRing R] : Type _ :=
  FractionRing (MvPolynomial K R)

section CoeffFieldAPI

variable {K R : Type*} [CommRing R]

/-- Canonical ring embedding `MvPolynomial K R →+* CoeffField K R`. -/
noncomputable def polyToCoeffField : MvPolynomial K R →+* CoeffField K R :=
  algebraMap (MvPolynomial K R) (CoeffField K R)

theorem polyToCoeffField_def :
    polyToCoeffField (K := K) (R := R) = algebraMap (MvPolynomial K R) (CoeffField K R) := by rfl

/-- `polyToCoeffField` is injective (`IsFractionRing.injective`). -/
theorem polyToCoeffField_injective : Function.Injective (polyToCoeffField (K := K) (R := R)) :=
  IsFractionRing.injective (MvPolynomial K R) (CoeffField K R)

@[simp, grind =] theorem polyToCoeffField_inj {p q : MvPolynomial K R} :
    polyToCoeffField p = polyToCoeffField q ↔ p = q := polyToCoeffField_injective.eq_iff

@[simp, grind =] theorem polyToCoeffField_eq_zero_iff {p : MvPolynomial K R} :
    polyToCoeffField p = 0 ↔ p = 0 := map_eq_zero_iff polyToCoeffField polyToCoeffField_injective

@[simp, grind =] theorem polyToCoeffField_C (r : R) :
    polyToCoeffField (MvPolynomial.C r : MvPolynomial K R) = algebraMap R (CoeffField K R) r :=
  (IsScalarTower.algebraMap_apply R (MvPolynomial K R) (CoeffField K R) r).symm

/-- Frozen variable `y_i ∈ CoeffField K R`, the image of `MvPolynomial.X i`. -/
noncomputable def frozenY (i : K) : CoeffField K R := polyToCoeffField (MvPolynomial.X i)

theorem frozenY_def (i : K) : frozenY (R := R) i = polyToCoeffField (MvPolynomial.X i) := by rfl

@[simp, grind =] theorem polyToCoeffField_X (i : K) :
    polyToCoeffField (MvPolynomial.X i : MvPolynomial K R) = frozenY i := by rfl

/-- Every frozen variable `frozenY i` is nonzero in `CoeffField K R` over a domain `R`. -/
@[simp] theorem frozenY_ne_zero [IsDomain R] (i : K) : (frozenY i : CoeffField K R) ≠ 0 := by
  rw [frozenY_def, ne_eq, polyToCoeffField_eq_zero_iff]; exact MvPolynomial.X_ne_zero i

variable (R) in
/-- Canonical unframed initial cluster seed `(x_i, B)` in `CoeffField K R` generating
`ClusterSeed.clusterVariables` and `ClusterSeed.clusterAlgebra R` inside $R(x_K)$. -/
noncomputable def initialQuiverSeed (B : Matrix K K ℤ) : ClusterSeed K (CoeffField K R) :=
  ⟨frozenY, B⟩

theorem initialQuiverSeed_def (B : Matrix K K ℤ) : initialQuiverSeed R B = ⟨frozenY, B⟩ := by rfl

@[simp, grind =] theorem initialQuiverSeed_x (B : Matrix K K ℤ) :
    (initialQuiverSeed R B).x = frozenY := by rfl

@[simp, grind =] theorem initialQuiverSeed_B (B : Matrix K K ℤ) :
    (initialQuiverSeed R B).B = B := by rfl

/-- Every initial generator `frozenY i` belongs to `(initialQuiverSeed R B).clusterAlgebra R`. -/
theorem frozenY_mem_clusterAlgebra_initialQuiverSeed [Fintype K] [DecidableEq K] [IsDomain R]
    (B : Matrix K K ℤ) (i : K) :
    frozenY (R := R) i ∈ (initialQuiverSeed R B).clusterAlgebra R :=
  (initialQuiverSeed R B).seedPolySubalgebra_le_clusterAlgebra (mem_seedPolySubalgebra_self _ i)

end CoeffFieldAPI

section FramedMatrixOnly

variable {K : Type*} [DecidableEq K]

/-- Framed quiver signed adjacency matrix on `K ⊕ K` with `B₀` on `inl × inl`, `1` on `inl × inr`
(arrows `v_i → v_i'`), `-1` on `inr × inl`, and `0` on `inr × inr`. -/
def framedQuiverMatrix (B₀ : Matrix K K ℤ) : Matrix (K ⊕ K) (K ⊕ K) ℤ :=
  Matrix.fromBlocks B₀ 1 (-1) 0

theorem framedQuiverMatrix_def (B₀ : Matrix K K ℤ) :
    framedQuiverMatrix B₀ = Matrix.fromBlocks B₀ 1 (-1) 0 := by rfl

@[simp, grind =] theorem framedQuiverMatrix_inl_inl (B₀ : Matrix K K ℤ) (i j : K) :
    framedQuiverMatrix B₀ (Sum.inl i) (Sum.inl j) = B₀ i j := by rfl

@[simp, grind =] theorem framedQuiverMatrix_inl_inr (B₀ : Matrix K K ℤ) (i j : K) :
    framedQuiverMatrix B₀ (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [framedQuiverMatrix_def, Matrix.one_apply]

@[simp, grind =] theorem framedQuiverMatrix_inr_inl (B₀ : Matrix K K ℤ) (i j : K) :
    framedQuiverMatrix B₀ (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [framedQuiverMatrix_def]
  · simp [framedQuiverMatrix_def, hij]

@[simp, grind =] theorem framedQuiverMatrix_inr_inr (B₀ : Matrix K K ℤ) (i j : K) :
    framedQuiverMatrix B₀ (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- When `B₀ᵀ = -B₀`, `(framedQuiverMatrix B₀)ᵀ = -framedQuiverMatrix B₀`. -/
theorem transpose_framedQuiverMatrix {B₀ : Matrix K K ℤ} (hB₀ : B₀ᵀ = -B₀) :
    (framedQuiverMatrix B₀)ᵀ = -framedQuiverMatrix B₀ := by
  rw [framedQuiverMatrix_def, Matrix.fromBlocks_transpose, hB₀, Matrix.transpose_neg,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_neg, neg_neg, neg_zero]

/-- `IsSkewSymmetric` is preserved by `framedQuiverMatrix`. -/
theorem IsSkewSymmetric.framedQuiverMatrix {B₀ : Matrix K K ℤ}
    (hB₀ : IsSkewSymmetric B₀) :
    IsSkewSymmetric (Papers.arxiv_1810_03699.framedQuiverMatrix B₀) := by
  rw [isSkewSymmetric_def]
  exact transpose_framedQuiverMatrix hB₀.transpose_eq

/-- Iterated framed quiver matrix along a mutable mutation sequence `μ : ℕ → K`. -/
def framedQuiverMatrixAt (μ : ℕ → K) (B₀ : Matrix K K ℤ) : ℕ → Matrix (K ⊕ K) (K ⊕ K) ℤ
  | 0 => framedQuiverMatrix B₀
  | k + 1 =>
      matrixMutation (Function.Embedding.refl (K ⊕ K)) (framedQuiverMatrixAt μ B₀ k) (Sum.inl (μ k))

@[simp, grind =] theorem framedQuiverMatrixAt_zero (μ : ℕ → K) (B₀ : Matrix K K ℤ) :
    framedQuiverMatrixAt μ B₀ 0 = framedQuiverMatrix B₀ := by rfl

@[simp, grind =] theorem framedQuiverMatrixAt_succ (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedQuiverMatrixAt μ B₀ (k + 1) =
      matrixMutation (Function.Embedding.refl (K ⊕ K)) (framedQuiverMatrixAt μ B₀ k)
        (Sum.inl (μ k)) := by rfl

/-- Skew-symmetry of `framedQuiverMatrixAt μ B₀ k` for all `k` when `B₀` is skew-symmetric. -/
theorem isSkewSymmetric_framedQuiverMatrixAt {B₀ : Matrix K K ℤ} (hB₀ : IsSkewSymmetric B₀)
    (μ : ℕ → K) (k : ℕ) : IsSkewSymmetric (framedQuiverMatrixAt μ B₀ k) := by
  induction k with
  | zero => exact hB₀.framedQuiverMatrix
  | succ k ih => exact ih.matrixMutation (Sum.inl (μ k))

/-- Restricting a mutated `(K ⊕ K) × (K ⊕ K)` matrix at `Sum.inl k` to its left `(K ⊕ K) × K`
block commutes with `TauCeti.matrixMutation Function.Embedding.inl`. -/
theorem submatrix_inl_matrixMutation (B : Matrix (K ⊕ K) (K ⊕ K) ℤ) (k : K) :
    (matrixMutation (Function.Embedding.refl (K ⊕ K)) B (Sum.inl k)).submatrix id Sum.inl =
      matrixMutation Function.Embedding.inl (B.submatrix id Sum.inl) k :=
  (matrixMutation_submatrix (row := Function.Embedding.refl (K ⊕ K))
    (row' := Function.Embedding.inl) Function.injective_id (fun _ ↦ rfl) B k).symm

/-- Lower-left `K × K` $C$-matrix `C_k` at step `k`, whose `(i, j)`-entry is the signed count of
arrows `i' → j` (`B (Sum.inr i) (Sum.inl j)`). -/
def framedCMatrixAt (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ framedQuiverMatrixAt μ B₀ k (Sum.inr i) (Sum.inl j)

theorem framedCMatrixAt_def (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedCMatrixAt μ B₀ k =
      Matrix.of fun i j ↦ framedQuiverMatrixAt μ B₀ k (Sum.inr i) (Sum.inl j) := by rfl

@[simp, grind =] theorem framedCMatrixAt_apply (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) (i j : K) :
    framedCMatrixAt μ B₀ k i j = framedQuiverMatrixAt μ B₀ k (Sum.inr i) (Sum.inl j) := by rfl

/-- Initial $C$-matrix identity `C_0 = -1`. -/
@[simp, grind =] theorem framedCMatrixAt_zero (μ : ℕ → K) (B₀ : Matrix K K ℤ) :
    framedCMatrixAt μ B₀ 0 = -1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, hij]

/-- Framed directed multigraph on `K ⊕ K` obtained from `E₀ : Matrix K K ℕ` by adding arrows
`i → i'`. -/
def framedMultigraph (E₀ : Matrix K K ℕ) : Matrix (K ⊕ K) (K ⊕ K) ℕ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j => E₀ i j
    | Sum.inl i, Sum.inr j => if i = j then 1 else 0
    | Sum.inr _, _ => 0

theorem framedMultigraph_def (E₀ : Matrix K K ℕ) :
    framedMultigraph E₀ = Matrix.of fun u v ↦ match u, v with
      | Sum.inl i, Sum.inl j => E₀ i j
      | Sum.inl i, Sum.inr j => if i = j then 1 else 0
      | Sum.inr _, _ => 0 := by rfl

@[simp, grind =] theorem framedMultigraph_inl_inl (E₀ : Matrix K K ℕ) (i j : K) :
    framedMultigraph E₀ (Sum.inl i) (Sum.inl j) = E₀ i j := by rfl

@[simp, grind =] theorem framedMultigraph_inl_inr (E₀ : Matrix K K ℕ) (i j : K) :
    framedMultigraph E₀ (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem framedMultigraph_inr (E₀ : Matrix K K ℕ) (i : K) (v : K ⊕ K) :
    framedMultigraph E₀ (Sum.inr i) v = 0 := by rfl

@[simp, grind =] theorem signedAdjacency_framedMultigraph (E₀ : Matrix K K ℕ) :
    signedAdjacency (framedMultigraph E₀) = framedQuiverMatrix (signedAdjacency E₀) := by
  ext (i | i) (j | j)
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp

/-- Iterated multigraph edges on `K ⊕ K` along `μ : ℕ → K` under
`mutateMultigraphEdgesWithTwoCycles`. -/
def framedMultigraphEdgesAt (μ : ℕ → K) (E₀ : Matrix K K ℕ) : ℕ → Matrix (K ⊕ K) (K ⊕ K) ℕ
  | 0 => framedMultigraph E₀
  | k + 1 => mutateMultigraphEdgesWithTwoCycles (framedMultigraphEdgesAt μ E₀ k) (μ k)

@[simp, grind =] theorem framedMultigraphEdgesAt_zero (μ : ℕ → K) (E₀ : Matrix K K ℕ) :
    framedMultigraphEdgesAt μ E₀ 0 = framedMultigraph E₀ := by rfl

@[simp, grind =] theorem framedMultigraphEdgesAt_succ (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) :
    framedMultigraphEdgesAt μ E₀ (k + 1) =
      mutateMultigraphEdgesWithTwoCycles (framedMultigraphEdgesAt μ E₀ k) (μ k) := by rfl

/-- Lower-left `K × K` $C$-matrix of `framedMultigraphEdgesAt μ E₀ k`. -/
def framedMultigraphCMatrixAt (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ signedAdjacency (framedMultigraphEdgesAt μ E₀ k) (Sum.inr i) (Sum.inl j)

theorem framedMultigraphCMatrixAt_def (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) :
    framedMultigraphCMatrixAt μ E₀ k =
      Matrix.of fun i j ↦
        signedAdjacency (framedMultigraphEdgesAt μ E₀ k) (Sum.inr i) (Sum.inl j) := by rfl

@[simp, grind =] theorem framedMultigraphCMatrixAt_apply (μ : ℕ → K) (E₀ : Matrix K K ℕ)
    (k : ℕ) (i j : K) :
    framedMultigraphCMatrixAt μ E₀ k i j =
      signedAdjacency (framedMultigraphEdgesAt μ E₀ k) (Sum.inr i) (Sum.inl j) := by rfl

@[simp, grind =] theorem framedMultigraphCMatrixAt_zero (μ : ℕ → K) (E₀ : Matrix K K ℕ) :
    framedMultigraphCMatrixAt μ E₀ 0 = -1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Ne.symm hij]

end FramedMatrixOnly

section InitialFramedSeed

variable {K R : Type*} [DecidableEq K] [CommRing R]

/-- Initial framed cluster seed `Q₀` on `K ⊕ K` over `CoeffField K R`, with `1` on `inl`,
`frozenY i` on `inr`, and exchange matrix `framedQuiverMatrix B₀`. -/
noncomputable def initialFramedSeed (B₀ : Matrix K K ℤ) :
    ClusterSeed (K ⊕ K) (CoeffField K R) :=
  ⟨Sum.elim (fun _ ↦ 1) frozenY, framedQuiverMatrix B₀⟩

theorem initialFramedSeed_def (B₀ : Matrix K K ℤ) :
    initialFramedSeed (R := R) B₀ = ⟨Sum.elim (fun _ ↦ 1) frozenY, framedQuiverMatrix B₀⟩ := by rfl

@[simp, grind =] theorem initialFramedSeed_x_inl (B₀ : Matrix K K ℤ) (i : K) :
    (initialFramedSeed (R := R) B₀).x (Sum.inl i) = 1 := by rfl

@[simp, grind =] theorem initialFramedSeed_x_inr (B₀ : Matrix K K ℤ) (i : K) :
    (initialFramedSeed (R := R) B₀).x (Sum.inr i) = frozenY i := by rfl

@[simp, grind =] theorem initialFramedSeed_B (B₀ : Matrix K K ℤ) :
    (initialFramedSeed (R := R) B₀).B = framedQuiverMatrix B₀ := by rfl

/-- Initial framed multigraph seed on `K ⊕ K` over `CoeffField K R`. -/
noncomputable def initialFramedMultigraphSeed (E₀ : Matrix K K ℕ) :
    MultigraphSeed (K ⊕ K) (CoeffField K R) :=
  ⟨Sum.elim (fun _ ↦ 1) frozenY, framedMultigraph E₀⟩

theorem initialFramedMultigraphSeed_def (E₀ : Matrix K K ℕ) :
    initialFramedMultigraphSeed (R := R) E₀ =
      ⟨Sum.elim (fun _ ↦ 1) frozenY, framedMultigraph E₀⟩ := by rfl

@[simp, grind =] theorem initialFramedMultigraphSeed_x_inl (E₀ : Matrix K K ℕ) (i : K) :
    (initialFramedMultigraphSeed (R := R) E₀).x (Sum.inl i) = 1 := by rfl

@[simp, grind =] theorem initialFramedMultigraphSeed_x_inr (E₀ : Matrix K K ℕ) (i : K) :
    (initialFramedMultigraphSeed (R := R) E₀).x (Sum.inr i) = frozenY i := by rfl

@[simp, grind =] theorem initialFramedMultigraphSeed_E (E₀ : Matrix K K ℕ) :
    (initialFramedMultigraphSeed (R := R) E₀).E = framedMultigraph E₀ := by rfl

end InitialFramedSeed

section FramedSeedEvolution

variable {K R : Type*} [Fintype K] [DecidableEq K] [CommRing R] [IsDomain R]

/-- Iterated framed cluster seed `Q_k` along a mutable mutation sequence `μ : ℕ → K`. -/
noncomputable def framedSeedAt (μ : ℕ → K) (B₀ : Matrix K K ℤ) :
    ℕ → ClusterSeed (K ⊕ K) (CoeffField K R)
  | 0 => initialFramedSeed B₀
  | k + 1 => (framedSeedAt μ B₀ k).mutate (Sum.inl (μ k))

@[simp, grind =] theorem framedSeedAt_zero (μ : ℕ → K) (B₀ : Matrix K K ℤ) :
    framedSeedAt (R := R) μ B₀ 0 = initialFramedSeed B₀ := by rfl

@[simp, grind =] theorem framedSeedAt_succ (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedSeedAt (R := R) μ B₀ (k + 1) =
      (framedSeedAt (R := R) μ B₀ k).mutate (Sum.inl (μ k)) := by rfl

/-- `framedSeedAt` expressed via `ClusterSeed.mutateWord` on `(List.range k).map (Sum.inl ∘ μ)`. -/
theorem framedSeedAt_eq_mutateWord (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedSeedAt (R := R) μ B₀ k =
      (initialFramedSeed B₀).mutateWord ((List.range k).map (fun m ↦ Sum.inl (μ m))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [framedSeedAt_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      ClusterSeed.mutateWord_concat]

@[simp, grind =] theorem framedSeedAt_B (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    (framedSeedAt (R := R) μ B₀ k).B = framedQuiverMatrixAt μ B₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Frozen vertex labels remain invariant (`frozenY i`) at all steps `k` of `framedSeedAt`. -/
@[simp, grind =] theorem framedSeedAt_x_inr (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) (i : K) :
    (framedSeedAt (R := R) μ B₀ k).x (Sum.inr i) = frozenY i := by
  induction k with
  | zero => simp
  | succ k ih => rw [framedSeedAt_succ, ClusterSeed.mutate_x_of_ne _ (by simp), ih]

/-- Left `(K ⊕ K) × K` submatrix of `framedSeedAt μ B₀ (k + 1)` evolves purely by
`TauCeti.matrixMutation Function.Embedding.inl`, independent of `inr × inr` entries. -/
theorem submatrix_inl_framedSeedAt_B_succ (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    ((framedSeedAt (R := R) μ B₀ (k + 1)).B).submatrix id Sum.inl =
      matrixMutation Function.Embedding.inl
        (((framedSeedAt (R := R) μ B₀ k).B).submatrix id Sum.inl) (μ k) := by
  rw [framedSeedAt_succ, ClusterSeed.mutate_B, submatrix_inl_matrixMutation]

variable (R) in
/-- Agreement of `framedCMatrixAt μ B₀ k` with the lower-left `inr × inl` block of
`(framedSeedAt μ B₀ k).B`. -/
theorem framedCMatrixAt_eq_of_framedSeedAt (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedCMatrixAt μ B₀ k =
      Matrix.of fun i j ↦ (framedSeedAt (R := R) μ B₀ k).B (Sum.inr i) (Sum.inl j) := by
  ext i j; simp

/-- Sequence of $F$-polynomial rational functions `F_k ∈ CoeffField K R`: `F_0 = 1` and
`F_{k + 1} = (framedSeedAt μ B₀ (k + 1)).x (Sum.inl (μ k))`. -/
noncomputable def framedFVar (μ : ℕ → K) (B₀ : Matrix K K ℤ) : ℕ → CoeffField K R
  | 0 => 1
  | k + 1 => (framedSeedAt μ B₀ (k + 1)).x (Sum.inl (μ k))

@[simp, grind =] theorem framedFVar_zero (μ : ℕ → K) (B₀ : Matrix K K ℤ) :
    framedFVar (R := R) μ B₀ 0 = 1 := by rfl

@[simp, grind =] theorem framedFVar_succ (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedFVar (R := R) μ B₀ (k + 1) =
      (framedSeedAt (R := R) μ B₀ (k + 1)).x (Sum.inl (μ k)) := by rfl

/-- Every `framedFVar μ B₀ k` belongs to `(initialFramedSeed B₀).clusterAlgebra R`. -/
theorem framedFVar_mem_clusterAlgebra (μ : ℕ → K) (B₀ : Matrix K K ℤ) (k : ℕ) :
    framedFVar (R := R) μ B₀ k ∈ (initialFramedSeed (R := R) B₀).clusterAlgebra R := by
  cases k with
  | zero => exact one_mem _
  | succ k =>
    rw [framedFVar_succ, framedSeedAt_eq_mutateWord]
    exact Algebra.subset_adjoin ⟨_, _, rfl⟩

/-- Iterated framed multigraph seed along `μ : ℕ → K` using `mutateMultigraphWithTwoCycles`. -/
noncomputable def framedMultigraphSeedAt (μ : ℕ → K) (E₀ : Matrix K K ℕ) :
    ℕ → MultigraphSeed (K ⊕ K) (CoeffField K R)
  | 0 => initialFramedMultigraphSeed E₀
  | k + 1 => mutateMultigraphWithTwoCycles (framedMultigraphSeedAt μ E₀ k) (μ k)

@[simp, grind =] theorem framedMultigraphSeedAt_zero (μ : ℕ → K) (E₀ : Matrix K K ℕ) :
    framedMultigraphSeedAt (R := R) μ E₀ 0 = initialFramedMultigraphSeed E₀ := by rfl

@[simp, grind =] theorem framedMultigraphSeedAt_succ (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) :
    framedMultigraphSeedAt (R := R) μ E₀ (k + 1) =
      mutateMultigraphWithTwoCycles (framedMultigraphSeedAt (R := R) μ E₀ k) (μ k) := by rfl

@[simp, grind =] theorem framedMultigraphSeedAt_x_inr (μ : ℕ → K) (E₀ : Matrix K K ℕ)
    (k : ℕ) (i : K) :
    (framedMultigraphSeedAt (R := R) μ E₀ k).x (Sum.inr i) = frozenY i := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp, grind =] theorem framedMultigraphSeedAt_E (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) :
    (framedMultigraphSeedAt (R := R) μ E₀ k).E = framedMultigraphEdgesAt μ E₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Sequence of $F$-polynomial rational functions generated by `framedMultigraphSeedAt`. -/
noncomputable def framedMultigraphFVar (μ : ℕ → K) (E₀ : Matrix K K ℕ) : ℕ → CoeffField K R
  | 0 => 1
  | k + 1 => (framedMultigraphSeedAt μ E₀ (k + 1)).x (Sum.inl (μ k))

@[simp, grind =] theorem framedMultigraphFVar_zero (μ : ℕ → K) (E₀ : Matrix K K ℕ) :
    framedMultigraphFVar (R := R) μ E₀ 0 = 1 := by rfl

@[simp, grind =] theorem framedMultigraphFVar_succ (μ : ℕ → K) (E₀ : Matrix K K ℕ) (k : ℕ) :
    framedMultigraphFVar (R := R) μ E₀ (k + 1) =
      (framedMultigraphSeedAt (R := R) μ E₀ (k + 1)).x (Sum.inl (μ k)) := by rfl

end FramedSeedEvolution

/-- Two seeds on `K ⊕ K` with identical cluster variables and identical left `(K ⊕ K) × K`
submatrices retain identical cluster variables and left submatrices after mutating at
`Sum.inl k`. -/
theorem mutate_inl_congr_of_submatrix_inl {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s₁ s₂ : ClusterSeed (K ⊕ K) F} (hx : s₁.x = s₂.x)
    (hB : s₁.B.submatrix id Sum.inl = s₂.B.submatrix id Sum.inl) (k : K) :
    (s₁.mutate (Sum.inl k)).x = (s₂.mutate (Sum.inl k)).x ∧
      ((s₁.mutate (Sum.inl k)).B).submatrix id Sum.inl =
        ((s₂.mutate (Sum.inl k)).B).submatrix id Sum.inl := by
  have hcol : ∀ u : K ⊕ K, s₁.B u (Sum.inl k) = s₂.B u (Sum.inl k) := fun u ↦
    congr_fun (congr_fun hB u) k
  refine ⟨?_, ?_⟩
  · ext v
    by_cases hvk : v = Sum.inl k
    · subst hvk
      simp only [ClusterSeed.mutate_x, clusterTupleMutation_apply, ↓reduceIte, hx,
        clusterExchangeBinomial_def, clusterPosMonomial_def, clusterNegMonomial_def]
      congr 1; congr 1 <;> refine Finset.prod_congr rfl fun u _ ↦ by rw [hcol u]
    · simp [hvk, hx]
  · rw [ClusterSeed.mutate_B, ClusterSeed.mutate_B, submatrix_inl_matrixMutation,
      submatrix_inl_matrixMutation, hB]

/-! ### 2. Source Discrepancy Witness: Scalar-Multiplied vs Exponent Exchange Formula -/

section ErratumOneWitness

/-- Literal scalar-multiplied exchange expression
`((∏_{B j k > 0} (B j k : F) * ℓ j) + (∏_{B k j > 0} (B k j : F) * ℓ j)) / ℓ k`. -/
def linearCoeffExchangeFormula {V F : Type*} [Fintype V] [Field F]
    (ℓ : V → F) (B : Matrix V V ℤ) (k : V) : F :=
  ((∏ j ∈ Finset.univ.filter (fun j ↦ 0 < B j k), (B j k : F) * ℓ j) +
    (∏ j ∈ Finset.univ.filter (fun j ↦ 0 < B k j), (B k j : F) * ℓ j)) / ℓ k

theorem linearCoeffExchangeFormula_def {V F : Type*} [Fintype V] [Field F]
    (ℓ : V → F) (B : Matrix V V ℤ) (k : V) :
    linearCoeffExchangeFormula ℓ B k =
      ((∏ j ∈ Finset.univ.filter (fun j ↦ 0 < B j k), (B j k : F) * ℓ j) +
        (∏ j ∈ Finset.univ.filter (fun j ↦ 0 < B k j), (B k j : F) * ℓ j)) / ℓ k := by rfl

/-- Signed adjacency matrix of the Kronecker quiver on `Fin 2` with two arrows `1 → 0`. -/
def kroneckerQuiverMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then -2 else 0

theorem kroneckerQuiverMatrix_def :
    kroneckerQuiverMatrix =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then -2 else 0 := by rfl

@[simp, grind =] theorem kroneckerQuiverMatrix_apply (i j : Fin 2) :
    kroneckerQuiverMatrix i j =
      if i = 1 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then -2 else 0 := by rfl

/-- `kroneckerQuiverMatrix` is skew-symmetric. -/
theorem isSkewSymmetric_kroneckerQuiverMatrix : IsSkewSymmetric kroneckerQuiverMatrix :=
  isSkewSymmetric_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- Mutating the initial framed Kronecker seed at `Sum.inl 0` produces `frozenY 0 + 1`. -/
theorem mutate_initialFramedSeed_kronecker_zero {R : Type*} [CommRing R] [IsDomain R] :
    ((initialFramedSeed (R := R) kroneckerQuiverMatrix).mutate (Sum.inl 0)).x (Sum.inl 0) =
      frozenY 0 + 1 := by
  rw [ClusterSeed.mutate_x_same, initialFramedSeed_x_inl, inv_one, one_mul,
    clusterExchangeBinomial_def, clusterPosMonomial_def, clusterNegMonomial_def,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_two]
  have hb00 : framedQuiverMatrix kroneckerQuiverMatrix (Sum.inr 0) (Sum.inl 0) = -1 := rfl
  have hb10 : framedQuiverMatrix kroneckerQuiverMatrix (Sum.inr 1) (Sum.inl 0) = 0 := rfl
  simp only [initialFramedSeed_B, initialFramedSeed_x_inl, initialFramedSeed_x_inr, one_pow,
    hb00, hb10]
  have hp : ((-1 : ℤ)⁺).toNat = 0 := by decide
  have hn : ((-1 : ℤ)⁻).toNat = 1 := by decide
  have hz1 : ((0 : ℤ)⁺).toNat = 0 := by decide
  have hz2 : ((0 : ℤ)⁻).toNat = 0 := by decide
  rw [hp, hn, hz1, hz2]; ring

/-- Evaluating `linearCoeffExchangeFormula` on the initial framed Kronecker seed at `Sum.inl 0`
produces `frozenY 0 + 2`. -/
theorem linearCoeffExchangeFormula_initialFramedSeed_kronecker_zero {R : Type*} [CommRing R]
    [IsDomain R] :
    linearCoeffExchangeFormula (initialFramedSeed (R := R) kroneckerQuiverMatrix).x
      (initialFramedSeed (R := R) kroneckerQuiverMatrix).B (Sum.inl 0) = frozenY 0 + 2 := by
  have hin : Finset.univ.filter
      (fun j : Fin 2 ⊕ Fin 2 ↦ 0 < framedQuiverMatrix kroneckerQuiverMatrix j (Sum.inl 0)) =
      {Sum.inl 1} := by ext (j | j) <;> fin_cases j <;> decide
  have hout : Finset.univ.filter
      (fun j : Fin 2 ⊕ Fin 2 ↦ 0 < framedQuiverMatrix kroneckerQuiverMatrix (Sum.inl 0) j) =
      {Sum.inr 0} := by ext (j | j) <;> fin_cases j <;> decide
  rw [linearCoeffExchangeFormula_def, initialFramedSeed_B, hin, hout, Finset.prod_singleton,
    Finset.prod_singleton, initialFramedSeed_x_inl, initialFramedSeed_x_inl,
    initialFramedSeed_x_inr, div_one]
  have hb1 : framedQuiverMatrix kroneckerQuiverMatrix (Sum.inl 1) (Sum.inl 0) = 2 := rfl
  have hb2 : framedQuiverMatrix kroneckerQuiverMatrix (Sum.inl 0) (Sum.inr 0) = 1 := rfl
  rw [hb1, hb2]; push_cast; ring

/-- Counterexample witness on `Fin 2 ⊕ Fin 2`: on the initial framed Kronecker seed over
`CoeffField (Fin 2) R`, `linearCoeffExchangeFormula` (`y₀ + 2`) disagrees with true cluster seed
mutation (`y₀ + 1`). -/
theorem linearCoeffExchangeFormula_ne_mutate_kronecker {R : Type*} [CommRing R] [IsDomain R] :
    let s₀ := initialFramedSeed (R := R) kroneckerQuiverMatrix
    linearCoeffExchangeFormula s₀.x s₀.B (Sum.inl 0) ≠ (s₀.mutate (Sum.inl 0)).x (Sum.inl 0) := by
  dsimp only
  rw [linearCoeffExchangeFormula_initialFramedSeed_kronecker_zero,
    mutate_initialFramedSeed_kronecker_zero]
  intro h
  have h21 : (1 : CoeffField (Fin 2) R) + 1 = 1 + 0 := by
    rw [one_add_one_eq_two, add_zero]; exact add_left_cancel h
  exact one_ne_zero (add_left_cancel h21)

/-- Rational specialization of `linearCoeffExchangeFormula_ne_mutate_kronecker`. -/
theorem linearCoeffExchangeFormula_ne_mutate_kronecker_rat :
    let s₀ := initialFramedSeed (R := ℚ) kroneckerQuiverMatrix
    linearCoeffExchangeFormula s₀.x s₀.B (Sum.inl 0) ≠ (s₀.mutate (Sum.inl 0)).x (Sum.inl 0) :=
  linearCoeffExchangeFormula_ne_mutate_kronecker

end ErratumOneWitness

end Papers.arxiv_1810_03699

end
