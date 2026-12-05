module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meurig T. Gallagher, Debajyoti Choudhuri,
   David J. Smith, "Sharp quadrature error bounds for the nearest-neighbor discretization of the
   regularized stokeslet boundary integral equation", arXiv:1806.01560 (v1),
   https://arxiv.org/abs/1806.01560. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for the Nearest-Neighbor Regularized Stokeslet Method

This module formalizes the core mathematical objects for the nearest-neighbor discretization of the
three-dimensional regularized stokeslet boundary integral equation:

1. **Regularized and classical stokeslet kernels**: `regStokesletKernel` (`S_{ij}^\varepsilon`) and
   `oseenTensor` (`S_{jk}`).
2. **Discretization operators**: `nystromVelocity`, `IsNearestNeighborProj`,
   `nearestNeighborMatrix`, and `nearestNeighborVelocity`.
3. **Discretization geometry and classification**: `minSetDist` (`\delta`), `pointSetFineness`
   (`h_f`, `h_q`), and the four discretization regimes `IsDisjointDiscretization`,
   `IsContainedDiscretization`, `IsGeneralDiscretization`, and `IsNystromDiscretization`.
4. **Near-singular radial kernel, annulus radii, and error bounds**: `nearSingularKernel`
   (`K^\varepsilon(r)`), `annulusExponent` (`\phi_n`), `threeRegionRadius`,
   `disjointAnnulusRadius`, `containedAnnulusRadius`, `disjointErrorBound` (`E_1`),
   `containedParamErrorBound`, and `containedErrorBound` (`E_2`).

## Main declarations

- `Papers.arxiv_1806_01560.regStokesletKernel`, `Papers.arxiv_1806_01560.oseenTensor`.
- `Papers.arxiv_1806_01560.nystromVelocity`, `Papers.arxiv_1806_01560.IsNearestNeighborProj`,
  `Papers.arxiv_1806_01560.nearestNeighborMatrix`,
  `Papers.arxiv_1806_01560.nearestNeighborVelocity`.
- `Papers.arxiv_1806_01560.minSetDist`, `Papers.arxiv_1806_01560.pointSetFineness`,
  `Papers.arxiv_1806_01560.IsDisjointDiscretization`,
  `Papers.arxiv_1806_01560.IsContainedDiscretization`,
  `Papers.arxiv_1806_01560.IsGeneralDiscretization`,
  `Papers.arxiv_1806_01560.IsNystromDiscretization`.
- `Papers.arxiv_1806_01560.nearSingularKernel`, `Papers.arxiv_1806_01560.annulusExponent`,
  `Papers.arxiv_1806_01560.threeRegionRadius`, `Papers.arxiv_1806_01560.disjointAnnulusRadius`,
  `Papers.arxiv_1806_01560.containedAnnulusRadius`,
  `Papers.arxiv_1806_01560.disjointErrorBound`,
  `Papers.arxiv_1806_01560.containedParamErrorBound`,
  `Papers.arxiv_1806_01560.containedErrorBound`.

## Source correspondence

- `main_v4.tex` (`arXiv:1806.01560v1`), Section 1.1:
  - Equation (3) (line 48): `regStokesletKernel`.
  - Equation (4) (line 53): `oseenTensor`.
  - Equation (5) (line 59): `nystromVelocity`.
  - Line 69 and Equation (7) (line 71): `IsNearestNeighborProj`, `nearestNeighborMatrix`,
    `nearestNeighborVelocity`.
- `main_v4.tex` (`arXiv:1806.01560v1`), Section 2:
  - Equation (8) (line 83): `minSetDist`.
  - Equations (9)–(10) (lines 88–89): `pointSetFineness`.
  - Lines 96–101 and Figure 1: `IsDisjointDiscretization`, `IsContainedDiscretization`,
    `IsGeneralDiscretization`, `IsNystromDiscretization`.
  - Line 112: `nearSingularKernel`.
  - Section 2.1 (line 120): `threeRegionRadius`.
  - Section 2.2 (lines 130–136) and Equation (12): `annulusExponent`, `disjointAnnulusRadius`,
    `disjointErrorBound`.
  - Section 2.3 (lines 141–147) and Equations (13)–(14): `containedAnnulusRadius`,
    `containedParamErrorBound`, `containedErrorBound`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_01560

/-! ### Regularized and classical stokeslet kernels -/

/-- The three-dimensional Cortez regularized stokeslet kernel `S_{ij}^\varepsilon(x, y)`
(Equation (3)) with regularization parameter `ε`:
`δ_{ij} (‖x - y‖^2 + 2 ε^2) / (‖x - y‖^2 + ε^2)^{3/2} + (x_i - y_i)(x_j - y_j) /
(‖x - y‖^2 + ε^2)^{3/2}`. -/
def regStokesletKernel (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  let r2 := ‖x - y‖ ^ 2
  let denom := (Real.sqrt (r2 + ε ^ 2)) ^ 3
  ((if i = j then 1 else 0) * (r2 + 2 * ε ^ 2) + (x i - y i) * (x j - y j)) / denom

/-- Definitional expansion of `regStokesletKernel`. -/
theorem regStokesletKernel_def (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    regStokesletKernel ε x y i j =
      ((if i = j then 1 else 0) * (‖x - y‖ ^ 2 + 2 * ε ^ 2) + (x i - y i) * (x j - y j)) /
        (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)) ^ 3 := by
  rfl

/-- Diagonal entry formula for `regStokesletKernel`. -/
@[simp] theorem regStokesletKernel_diag (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    regStokesletKernel ε x y i i =
      (‖x - y‖ ^ 2 + 2 * ε ^ 2 + (x i - y i) ^ 2) /
        (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)) ^ 3 := by
  simp [regStokesletKernel, sq]

/-- Off-diagonal entry formula for `regStokesletKernel`. -/
@[simp] theorem regStokesletKernel_offDiag (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    regStokesletKernel ε x y i j =
      ((x i - y i) * (x j - y j)) / (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)) ^ 3 := by
  simp [regStokesletKernel, hij]

/-- The classical singular three-dimensional stokeslet (Oseen tensor, Equation (4))
`S_{jk}(x, y) = δ_{jk} / ‖x - y‖ + (x_j - y_j)(x_k - y_k) / ‖x - y‖^3`. -/
def oseenTensor (x y : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) : ℝ :=
  (if j = k then 1 else 0) / ‖x - y‖ + ((x j - y j) * (x k - y k)) / ‖x - y‖ ^ 3

/-- Definitional expansion of `oseenTensor`. -/
theorem oseenTensor_def (x y : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    oseenTensor x y j k =
      (if j = k then 1 else 0) / ‖x - y‖ + ((x j - y j) * (x k - y k)) / ‖x - y‖ ^ 3 := by
  rfl

/-- Diagonal entry formula for `oseenTensor`. -/
@[simp] theorem oseenTensor_diag (x y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    oseenTensor x y j j = 1 / ‖x - y‖ + (x j - y j) ^ 2 / ‖x - y‖ ^ 3 := by
  simp [oseenTensor, sq]

/-- Off-diagonal entry formula for `oseenTensor`. -/
@[simp] theorem oseenTensor_offDiag (x y : EuclideanSpace ℝ (Fin 3)) {j k : Fin 3} (hjk : j ≠ k) :
    oseenTensor x y j k = ((x j - y j) * (x k - y k)) / ‖x - y‖ ^ 3 := by
  simp [oseenTensor, hjk]

/-! ### Nyström and nearest-neighbor discretizations -/

/-- Classic Nyström regularized stokeslet velocity evaluation (Equation (5))
`u_j(X[m]) = (8π)⁻¹ ∑_{q} ∑_{k} S_{jk}^\varepsilon(X[m], X[q]) F_k[q]`. -/
def nystromVelocity (ε : ℝ) {Q : ℕ} (X : Fin Q → EuclideanSpace ℝ (Fin 3))
    (F : Fin Q → EuclideanSpace ℝ (Fin 3)) (m : Fin Q) (j : Fin 3) : ℝ :=
  (8 * Real.pi)⁻¹ * ∑ q : Fin Q, ∑ k : Fin 3, regStokesletKernel ε (X m) (X q) j k * F q k

/-- Definitional expansion of `nystromVelocity`. -/
theorem nystromVelocity_def (ε : ℝ) {Q : ℕ} (X : Fin Q → EuclideanSpace ℝ (Fin 3))
    (F : Fin Q → EuclideanSpace ℝ (Fin 3)) (m : Fin Q) (j : Fin 3) :
    nystromVelocity ε X F m j =
      (8 * Real.pi)⁻¹ * ∑ q : Fin Q, ∑ k : Fin 3, regStokesletKernel ε (X m) (X q) j k * F q k := by
  rfl

/-- Predicate characterizing a binary nearest-neighbor projection matrix
`ν : Matrix (Fin Q) (Fin N) ℝ` mapping quadrature points `X : Fin Q → EuclideanSpace ℝ (Fin 3)`
to force points `x : Fin N → EuclideanSpace ℝ (Fin 3)`: every entry lies in `{0, 1}`, each row
has sum `1`, and whenever `ν q n = 1`, `x n` minimizes Euclidean distance from `X q` among all
force points. -/
def IsNearestNeighborProj {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (ν : Matrix (Fin Q) (Fin N) ℝ) : Prop :=
  (∀ q : Fin Q, ∀ n : Fin N, ν q n = 0 ∨ ν q n = 1) ∧
  (∀ q : Fin Q, ∑ n : Fin N, ν q n = 1) ∧
  (∀ q : Fin Q, ∀ n : Fin N, ν q n = 1 → ∀ m : Fin N, ‖X q - x n‖ ≤ ‖X q - x m‖)

/-- Definitional expansion of `IsNearestNeighborProj`. -/
theorem isNearestNeighborProj_def {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (ν : Matrix (Fin Q) (Fin N) ℝ) :
    IsNearestNeighborProj x X ν ↔
      (∀ q : Fin Q, ∀ n : Fin N, ν q n = 0 ∨ ν q n = 1) ∧
      (∀ q : Fin Q, ∑ n : Fin N, ν q n = 1) ∧
      (∀ q : Fin Q, ∀ n : Fin N, ν q n = 1 → ∀ m : Fin N, ‖X q - x n‖ ≤ ‖X q - x m‖) := by
  rfl

/-- Entries of a nearest-neighbor projection matrix are nonnegative. -/
theorem IsNearestNeighborProj.nonneg {N Q : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    {X : Fin Q → EuclideanSpace ℝ (Fin 3)} {ν : Matrix (Fin Q) (Fin N) ℝ}
    (hν : IsNearestNeighborProj x X ν) (q : Fin Q) (n : Fin N) : 0 ≤ ν q n := by
  rcases hν.1 q n with h0 | h1 <;> linarith

/-- Entries of a nearest-neighbor projection matrix are at most `1`. -/
theorem IsNearestNeighborProj.le_one {N Q : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    {X : Fin Q → EuclideanSpace ℝ (Fin 3)} {ν : Matrix (Fin Q) (Fin N) ℝ}
    (hν : IsNearestNeighborProj x X ν) (q : Fin Q) (n : Fin N) : ν q n ≤ 1 := by
  rcases hν.1 q n with h0 | h1 <;> linarith

/-- The `3N × 3N` block system matrix `A` of the nearest-neighbor regularized stokeslet
discretization (Equation (7)), indexed by `(m, j), (n, k) : Fin N × Fin 3`:
`A_{(m,j),(n,k)} = (8π)⁻¹ ∑_{q} S_{jk}^\varepsilon(x[m], X[q]) ν[q, n]`. -/
def nearestNeighborMatrix (ε : ℝ) {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (ν : Matrix (Fin Q) (Fin N) ℝ) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun row col ↦
    (8 * Real.pi)⁻¹ * ∑ q : Fin Q, regStokesletKernel ε (x row.1) (X q) row.2 col.2 * ν q col.1

/-- Entry evaluation lemma for `nearestNeighborMatrix`. -/
theorem nearestNeighborMatrix_apply (ε : ℝ) {N Q : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3))
    (ν : Matrix (Fin Q) (Fin N) ℝ) (m n : Fin N) (j k : Fin 3) :
    nearestNeighborMatrix ε x X ν (m, j) (n, k) =
      (8 * Real.pi)⁻¹ * ∑ q : Fin Q, regStokesletKernel ε (x m) (X q) j k * ν q n := by
  rfl

/-- Nearest-neighbor regularized stokeslet velocity evaluation at collocation point `x[m]`
(Equation (7)), `u_j(x[m]) = (8π)⁻¹ ∑_{n} (∑_{q} S_{jk}^\varepsilon(x[m], X[q]) ν[q, n]) F_k[n]`. -/
def nearestNeighborVelocity (ε : ℝ) {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (ν : Matrix (Fin Q) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin N) (j : Fin 3) : ℝ :=
  Matrix.mulVec (nearestNeighborMatrix ε x X ν) (fun col ↦ F col.1 col.2) (m, j)

/-- Definitional expansion of `nearestNeighborVelocity`. -/
theorem nearestNeighborVelocity_def (ε : ℝ) {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (ν : Matrix (Fin Q) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin N) (j : Fin 3) :
    nearestNeighborVelocity ε x X ν F m j =
      (8 * Real.pi)⁻¹ * ∑ n : Fin N, ∑ k : Fin 3,
        (∑ q : Fin Q, regStokesletKernel ε (x m) (X q) j k * ν q n) * F n k := by
  simp only [nearestNeighborVelocity, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    nearestNeighborMatrix_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Discretization distances, fineness, and regime classification -/

/-- Minimum Euclidean distance `δ = min_{q} min_{n} ‖x[n] - X[q]‖` (Equation (8)) between
non-empty force and quadrature point sets. -/
def minSetDist {N Q : ℕ} [NeZero N] [NeZero Q] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin Q ↦ ‖x p.1 - X p.2‖

/-- Definitional expansion of `minSetDist`. -/
theorem minSetDist_def {N Q : ℕ} [NeZero N] [NeZero Q] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    minSetDist x X =
      Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin Q ↦ ‖x p.1 - X p.2‖ := by
  rfl

/-- `minSetDist` is always nonnegative. -/
theorem minSetDist_nonneg {N Q : ℕ} [NeZero N] [NeZero Q] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : 0 ≤ minSetDist x X := by
  rw [minSetDist_def, Finset.le_inf'_iff]
  intro p _
  exact norm_nonneg _

/-- `minSetDist x X` is bounded above by every pairwise distance `‖x n - X q‖`. -/
theorem minSetDist_le {N Q : ℕ} [NeZero N] [NeZero Q] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) (n : Fin N) (q : Fin Q) :
    minSetDist x X ≤ ‖x n - X q‖ := by
  exact Finset.inf'_le (f := fun p : Fin N × Fin Q ↦ ‖x p.1 - X p.2‖) (Finset.mem_univ (n, q))

/-- Discretization fineness `h = max_{m} min_{n ≠ m} ‖pts[m] - pts[n]‖` (Equations (9)–(10)) for a
point family of cardinality `M ≥ 2`. -/
def pointSetFineness {M : ℕ} (hM : 2 ≤ M) (pts : Fin M → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦
    (Finset.univ.erase m).inf'
      (by
        have hcard : 1 < (Finset.univ : Finset (Fin M)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ m)]; omega))
      fun n : Fin M ↦ ‖pts m - pts n‖

/-- Definitional expansion of `pointSetFineness`. -/
theorem pointSetFineness_def {M : ℕ} (hM : 2 ≤ M) (pts : Fin M → EuclideanSpace ℝ (Fin 3)) :
    pointSetFineness hM pts =
      have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦
        (Finset.univ.erase m).inf'
          (by
            have hcard : 1 < (Finset.univ : Finset (Fin M)).card := by
              rw [Finset.card_univ, Fintype.card_fin]; omega
            exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ m)]; omega))
          fun n : Fin M ↦ ‖pts m - pts n‖ := by
  rfl

/-- Disjoint discretization regime (Section 2, Figure 1): `ℱ ∩ 𝒬 = ∅`. -/
def IsDisjointDiscretization {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Disjoint (Set.range x) (Set.range X)

/-- Definitional characterization of `IsDisjointDiscretization`. -/
theorem isDisjointDiscretization_iff {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsDisjointDiscretization x X ↔ ∀ n : Fin N, ∀ q : Fin Q, x n ≠ X q := by
  simp only [IsDisjointDiscretization, Set.disjoint_left, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  exact ⟨fun h n q hnq ↦ h n ⟨q, hnq.symm⟩, fun h n ⟨q, hnq⟩ ↦ h n q hnq.symm⟩

/-- Contained discretization regime (Section 2, Figure 1): `ℱ ⊆ 𝒬`. -/
def IsContainedDiscretization {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Set.range x ⊆ Set.range X

/-- Definitional characterization of `IsContainedDiscretization`. -/
theorem isContainedDiscretization_iff {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsContainedDiscretization x X ↔ ∀ n : Fin N, ∃ q : Fin Q, X q = x n := by
  simp only [IsContainedDiscretization, Set.range_subset_iff, Set.mem_range]

/-- General (partially overlapping) discretization regime (Section 2, Figure 1): `ℱ ∩ 𝒬 ≠ ∅` and
`ℱ ⊈ 𝒬`. -/
def IsGeneralDiscretization {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (Set.range x ∩ Set.range X).Nonempty ∧ ¬ Set.range x ⊆ Set.range X

/-- Definitional expansion of `IsGeneralDiscretization`. -/
theorem isGeneralDiscretization_def {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsGeneralDiscretization x X ↔
      (Set.range x ∩ Set.range X).Nonempty ∧ ¬ Set.range x ⊆ Set.range X := by
  rfl

/-- Classic Nyström coincidence regime (Figure 1): `ℱ = 𝒬`. -/
def IsNystromDiscretization {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Set.range x = Set.range X

/-- Definitional expansion of `IsNystromDiscretization`. -/
theorem isNystromDiscretization_def {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsNystromDiscretization x X ↔ Set.range x = Set.range X := by
  rfl

/-! ### Near-singular radial kernel, annulus radii, and error bound expressions -/

/-- The near-singular radial kernel `K^\varepsilon(r) = (r^2 + \varepsilon^2)^{-1/2}` modeling the
near-field singularity of the regularized stokeslet. -/
def nearSingularKernel (ε r : ℝ) : ℝ :=
  (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹

/-- Definitional expansion of `nearSingularKernel`. -/
theorem nearSingularKernel_def (ε r : ℝ) :
    nearSingularKernel ε r = (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ := by
  rfl

/-- `nearSingularKernel` is nonnegative for all `ε, r : ℝ`. -/
theorem nearSingularKernel_nonneg (ε r : ℝ) : 0 ≤ nearSingularKernel ε r :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- `nearSingularKernel` is strictly positive whenever `ε ≠ 0` or `r ≠ 0`. -/
theorem nearSingularKernel_pos {ε r : ℝ} (h : ε ≠ 0 ∨ r ≠ 0) :
    0 < nearSingularKernel ε r := by
  rw [nearSingularKernel_def, inv_pos, Real.sqrt_pos]
  rcases h with hε | hr
  · exact add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hε)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg ε)

/-- Annulus exponent `φ_n = 1 - (n - 1) / P` (`n = 1, ..., P + 1`, Section 2.2). -/
def annulusExponent (P n : ℕ) : ℝ :=
  1 - ((n : ℝ) - 1) / (P : ℝ)

/-- Definitional expansion of `annulusExponent`. -/
theorem annulusExponent_def (P n : ℕ) :
    annulusExponent P n = 1 - ((n : ℝ) - 1) / (P : ℝ) := by
  rfl

/-- At `n = 1`, `annulusExponent P 1 = 1` for every `P : ℕ`. -/
@[simp] theorem annulusExponent_one (P : ℕ) : annulusExponent P 1 = 1 := by
  simp [annulusExponent]

/-- At `n = P + 1`, `annulusExponent P (P + 1) = 0` for `P ≠ 0`. -/
@[simp] theorem annulusExponent_succ_self {P : ℕ} (hP : P ≠ 0) :
    annulusExponent P (P + 1) = 0 := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  simp [annulusExponent, hP']

/-- Radial endpoints `0, h_f, √h_f, 1` of the previous three-region decomposition (Section 2.1). -/
def threeRegionRadius (hf : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => hf
  | 2 => Real.sqrt hf
  | _ => 1

/-- At `j = 0`, `threeRegionRadius hf 0 = 0`. -/
@[simp] theorem threeRegionRadius_zero (hf : ℝ) : threeRegionRadius hf 0 = 0 := by rfl

/-- At `j = 1`, `threeRegionRadius hf 1 = hf`. -/
@[simp] theorem threeRegionRadius_one (hf : ℝ) : threeRegionRadius hf 1 = hf := by rfl

/-- At `j = 2`, `threeRegionRadius hf 2 = √hf`. -/
@[simp] theorem threeRegionRadius_two (hf : ℝ) : threeRegionRadius hf 2 = Real.sqrt hf := by rfl

/-- At `j = 3`, `threeRegionRadius hf 3 = 1`. -/
@[simp] theorem threeRegionRadius_three (hf : ℝ) : threeRegionRadius hf 3 = 1 := by rfl

/-- Radial endpoints `δ, h_q^{φ_1}, h_q^{φ_2}, ..., h_q^{φ_{P+1}} = 1` of the `1 + P` annuli in
the disjoint-case decomposition (Section 2.2). -/
def disjointAnnulusRadius (hq δ : ℝ) (P j : ℕ) : ℝ :=
  if j = 0 then δ else hq ^ annulusExponent P j

/-- At `j = 0`, `disjointAnnulusRadius hq δ P 0 = δ`. -/
@[simp] theorem disjointAnnulusRadius_zero (hq δ : ℝ) (P : ℕ) :
    disjointAnnulusRadius hq δ P 0 = δ := by
  simp [disjointAnnulusRadius]

/-- For `j ≠ 0`, `disjointAnnulusRadius hq δ P j = h_q^{φ_j}`. -/
theorem disjointAnnulusRadius_of_ne_zero (hq δ : ℝ) (P : ℕ) {j : ℕ} (hj : j ≠ 0) :
    disjointAnnulusRadius hq δ P j = hq ^ annulusExponent P j := by
  simp [disjointAnnulusRadius, hj]

/-- At `j = 1`, `disjointAnnulusRadius hq δ P 1 = hq`. -/
@[simp] theorem disjointAnnulusRadius_one (hq δ : ℝ) (P : ℕ) :
    disjointAnnulusRadius hq δ P 1 = hq := by
  simp [disjointAnnulusRadius]

/-- At `j = P + 1` with `P ≠ 0`, `disjointAnnulusRadius hq δ P (P + 1) = 1`. -/
@[simp] theorem disjointAnnulusRadius_succ_self (hq δ : ℝ) {P : ℕ} (hP : P ≠ 0) :
    disjointAnnulusRadius hq δ P (P + 1) = 1 := by
  simp [disjointAnnulusRadius, annulusExponent_succ_self hP]

/-- Radial endpoints `0, λ^{φ_1}, λ^{φ_2}, ..., λ^{φ_{P+1}} = 1` of the inner circle `[0, λ]` and
`P` outer annuli in the contained-case decomposition (Section 2.3). -/
def containedAnnulusRadius (lam : ℝ) (P j : ℕ) : ℝ :=
  if j = 0 then 0 else lam ^ annulusExponent P j

/-- At `j = 0`, `containedAnnulusRadius lam P 0 = 0`. -/
@[simp] theorem containedAnnulusRadius_zero (lam : ℝ) (P : ℕ) :
    containedAnnulusRadius lam P 0 = 0 := by
  simp [containedAnnulusRadius]

/-- For `j ≠ 0`, `containedAnnulusRadius lam P j = λ^{φ_j}`. -/
theorem containedAnnulusRadius_of_ne_zero (lam : ℝ) (P : ℕ) {j : ℕ} (hj : j ≠ 0) :
    containedAnnulusRadius lam P j = lam ^ annulusExponent P j := by
  simp [containedAnnulusRadius, hj]

/-- At `j = 1`, `containedAnnulusRadius lam P 1 = lam`. -/
@[simp] theorem containedAnnulusRadius_one (lam : ℝ) (P : ℕ) :
    containedAnnulusRadius lam P 1 = lam := by
  simp [containedAnnulusRadius]

/-- At `j = P + 1` with `P ≠ 0`, `containedAnnulusRadius lam P (P + 1) = 1`. -/
@[simp] theorem containedAnnulusRadius_succ_self (lam : ℝ) {P : ℕ} (hP : P ≠ 0) :
    containedAnnulusRadius lam P (P + 1) = 1 := by
  simp [containedAnnulusRadius, annulusExponent_succ_self hP]

/-- Total disjoint-case error bound expression (Equation (12)):
`E_1 = ε + h_f + (h_q / δ)^2 * h_q + P * h_q^{1 - 2 / P}` (up to `O(1)` constants). -/
def disjointErrorBound (ε hf hq δ : ℝ) (P : ℕ) : ℝ :=
  ε + hf + (hq / δ) ^ 2 * hq + (P : ℝ) * hq ^ (1 - 2 / (P : ℝ))

/-- Definitional expansion of `disjointErrorBound`. -/
theorem disjointErrorBound_def (ε hf hq δ : ℝ) (P : ℕ) :
    disjointErrorBound ε hf hq δ P =
      ε + hf + (hq / δ) ^ 2 * hq + (P : ℝ) * hq ^ (1 - 2 / (P : ℝ)) := by
  rfl

/-- Parameterized contained-case error bound expression (Equation (13)):
`ε + h_f + ε^{-2} * λ^2 * h_q + P * λ^{-2 / P} * h_q` (up to `O(1)` constants). -/
def containedParamErrorBound (ε hf hq lam : ℝ) (P : ℕ) : ℝ :=
  ε + hf + ε ^ (-2 : ℝ) * lam ^ 2 * hq + (P : ℝ) * lam ^ (-2 / (P : ℝ)) * hq

/-- Definitional expansion of `containedParamErrorBound`. -/
theorem containedParamErrorBound_def (ε hf hq lam : ℝ) (P : ℕ) :
    containedParamErrorBound ε hf hq lam P =
      ε + hf + ε ^ (-2 : ℝ) * lam ^ 2 * hq + (P : ℝ) * lam ^ (-2 / (P : ℝ)) * hq := by
  rfl

/-- Optimal contained-case error bound expression (`λ = ε^{1/2} h_q^{1/2}`, Equation (14)):
`E_2 = ε + h_f + ε^{-1} * h_q^2 + P * ε^{-1 / P} * h_q^{1 - 1 / P}` (up to `O(1)` constants). -/
def containedErrorBound (ε hf hq : ℝ) (P : ℕ) : ℝ :=
  ε + hf + ε⁻¹ * hq ^ 2 + (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ))

/-- Definitional expansion of `containedErrorBound`. -/
theorem containedErrorBound_def (ε hf hq : ℝ) (P : ℕ) :
    containedErrorBound ε hf hq P =
      ε + hf + ε⁻¹ * hq ^ 2 + (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ)) := by
  rfl

end Papers.arxiv_1806_01560
