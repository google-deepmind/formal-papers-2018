module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef

/-!
# Reduced Laplacian Lift, Feasible Sets, and Convex Relaxation

Matrix-analytic definitions and properties for topology identification and verification in radial
distribution networks (`arXiv:1802.06027v3`, Section III-A, Section III-C, and Section III-D):

1. **Full-Laplacian lift (Eq. (8), Eq. (9))**: `laplacianLift` lifts
   an `N × N` reduced matrix `Θ` to an `(N + 1) × (N + 1)` matrix on `Option N` (`none` = substation
   bus `0`) with zero all-ones right-kernel and quadratic-form congruence.
2. **Admissible and tree constraint sets (Eq. (10), Eq. (11))**:
   `offDiagPriorSet`, `substationPriorSet`, `admissibleReducedLaplacianSet`
   (convexity and positive semidefiniteness via diagonal dominance), and
   `treeReducedLaplacianConstraintSet` (with explicit `Fin 2` superconvexity / non-convexity
   witness and non-closedness of the `PosDef` cone).
3. **Weighted Frobenius norm & convex relaxation (Eq. (12), Eq. (22), Eq. (24))**:
   `weightedFrobSq`, `offDiagL1Norm`, `oneAddAllOnes`,
   exact identity `‖Φ(Θ)‖_{1,\mathrm{off}} = \mathrm{Tr}(Θ (I + 1 1ᵀ))`, strict convexity of
   `relaxedIdObj`, and feasibility/objective equivalence for the four-copy ADMM
   reformulation.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- `laplacianLift`, `laplacianLift_def`, `laplacianLift_isSymm_iff`, `laplacianLift_mulVec_one`,
  `laplacianLift_injective`, `dotProduct_laplacianLift_mulVec`, `laplacianLift_posSemidef_iff`.
- `offDiagPriorSet`, `substationPriorSet`, `admissibleReducedLaplacianSet`,
  `convex_admissibleReducedLaplacianSet`, `posSemidef_of_mem_admissibleReducedLaplacianSet`.
- `offDiagSupportCard`, `treeReducedLaplacianConstraintSet`,
  `exists_offDiagSupportCard_strict_superconvex`, `not_convex_treeReducedLaplacianConstraintSet`,
  `not_isClosed_setOfPred_posDef`.
- `weightedFrobSq`, `weightedFrobSq_eq_zero_iff`, `convexOn_weightedFrobSq`,
  `convexOn_weightedFrobSq_left`, `offDiagL1Norm`, `oneAddAllOnes`,
  `offDiagL1Norm_laplacianLift_eq_trace_mul_oneAddAllOnes`, `relaxedIdObj`,
  `strictConvexOn_relaxedIdObj`, `convexOn_relaxedIdObj`, `admmIdObj`,
  `admm_feasible_iff_mem_admissible_posDef`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section III-A (Eq. (8), Eq. (9), Eq. (10), Eq. (11), Eq. (12)): `laplacianLift*`,
    `offDiagPriorSet`, `substationPriorSet`, `admissibleReducedLaplacianSet`,
    `treeReducedLaplacianConstraintSet`, `weightedFrobSq*`.
  - Section III-C (Eq. (21), Eq. (22)): `offDiagL1Norm`, `oneAddAllOnes`,
    `offDiagL1Norm_laplacianLift_eq_trace_mul_oneAddAllOnes`, `relaxedIdObj*`.
  - Section III-D (Eq. (24)): `admmIdObj`, `admm_feasible_iff_mem_admissible_posDef`.
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix

private lemma isHermitian_iff_isSymm_real {ι : Type*} {A : Matrix ι ι ℝ} :
    A.IsHermitian ↔ A.IsSymm := by
  rw [IsHermitian, IsSymm, conjTranspose_eq_transpose_of_trivial]

/-! ### Full-Laplacian Lift -/

section LaplacianLift

variable {N : Type*} [Fintype N]

/-- Lift an `N × N` reduced Laplacian matrix `Θ` to the `(N + 1) × (N + 1)` full Laplacian matrix
on `Option N`, where `none` represents the substation bus and `some m` represents bus `m : N`. -/
def laplacianLift (Θ : Matrix N N ℝ) : Matrix (Option N) (Option N) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | none, none => ∑ i : N, ∑ j : N, Θ i j
    | none, some j => -(∑ i : N, Θ i j)
    | some i, none => -(∑ j : N, Θ i j)
    | some i, some j => Θ i j

/-- Definitional expansion of `Matrix.laplacianLift`. -/
theorem laplacianLift_def (Θ : Matrix N N ℝ) :
    laplacianLift Θ = Matrix.of fun u v ↦ match u, v with
      | none, none => ∑ i : N, ∑ j : N, Θ i j
      | none, some j => -(∑ i : N, Θ i j)
      | some i, none => -(∑ j : N, Θ i j)
      | some i, some j => Θ i j := rfl

@[simp, grind =] theorem laplacianLift_none_none (Θ : Matrix N N ℝ) :
    laplacianLift Θ none none = ∑ i : N, ∑ j : N, Θ i j := rfl

@[simp, grind =] theorem laplacianLift_none_some (Θ : Matrix N N ℝ) (j : N) :
    laplacianLift Θ none (some j) = -(∑ i : N, Θ i j) := rfl

@[simp, grind =] theorem laplacianLift_some_none (Θ : Matrix N N ℝ) (i : N) :
    laplacianLift Θ (some i) none = -(∑ j : N, Θ i j) := rfl

@[simp, grind =] theorem laplacianLift_some_some (Θ : Matrix N N ℝ) (i j : N) :
    laplacianLift Θ (some i) (some j) = Θ i j := rfl

@[simp, grind =] theorem laplacianLift_zero : laplacianLift (0 : Matrix N N ℝ) = 0 := by
  ext u v; cases u <;> cases v <;> simp

@[simp, grind =] theorem laplacianLift_add (Θ₁ Θ₂ : Matrix N N ℝ) :
    laplacianLift (Θ₁ + Θ₂) = laplacianLift Θ₁ + laplacianLift Θ₂ := by
  ext u v; cases u <;> cases v <;> simp [Finset.sum_add_distrib, add_comm]

@[simp, grind =] theorem laplacianLift_smul (c : ℝ) (Θ : Matrix N N ℝ) :
    laplacianLift (c • Θ) = c • laplacianLift Θ := by
  ext u v; cases u <;> cases v <;> simp [Finset.mul_sum]

@[simp, grind =] theorem laplacianLift_transpose (Θ : Matrix N N ℝ) :
    (laplacianLift Θ)ᵀ = laplacianLift Θᵀ := by
  ext u v; cases u <;> cases v
  · simpa [transpose_apply] using Finset.sum_comm
  · simp [transpose_apply]
  · simp [transpose_apply]
  · simp [transpose_apply]

/-- `laplacianLift Θ` is symmetric if and only if `Θ` is symmetric. -/
theorem laplacianLift_isSymm_iff {Θ : Matrix N N ℝ} : (laplacianLift Θ).IsSymm ↔ Θ.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [IsSymm, laplacianLift_transpose, h]⟩
  ext i j; simpa [transpose_apply] using congrFun (congrFun h (some i)) (some j)

/-- If `Θ` is symmetric, then `laplacianLift Θ` is symmetric. -/
theorem laplacianLift_isSymm {Θ : Matrix N N ℝ} (hΘ : Θ.IsSymm) : (laplacianLift Θ).IsSymm :=
  laplacianLift_isSymm_iff.mpr hΘ

/-- `laplacianLift Θ` is Hermitian if and only if `Θ` is Hermitian. -/
theorem laplacianLift_isHermitian_iff {Θ : Matrix N N ℝ} :
    (laplacianLift Θ).IsHermitian ↔ Θ.IsHermitian := by
  rw [isHermitian_iff_isSymm_real, isHermitian_iff_isSymm_real, laplacianLift_isSymm_iff]

/-- The all-ones vector lies in the right kernel of `laplacianLift Θ` for every `Θ`. -/
theorem laplacianLift_mulVec_one (Θ : Matrix N N ℝ) :
    laplacianLift Θ *ᵥ (1 : Option N → ℝ) = 0 := by
  ext u; cases u with
  | none =>
    simp only [mulVec, dotProduct, Fintype.sum_option, laplacianLift_none_none,
      laplacianLift_none_some, Pi.one_apply, mul_one, Pi.zero_apply, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, add_neg_cancel]
  | some i => simp [mulVec, dotProduct, Fintype.sum_option]

/-- The full-Laplacian lift `laplacianLift` is injective. -/
theorem laplacianLift_injective : Function.Injective (laplacianLift (N := N)) := by
  intro Θ₁ Θ₂ h; ext i j; simpa using congrFun (congrFun h (some i)) (some j)

/-- Quadratic-form congruence for `laplacianLift`: for every `Θ : Matrix N N ℝ` and
`v : Option N → ℝ`, `v ⬝ᵥ laplacianLift Θ *ᵥ v` equals the quadratic form of `Θ` at
`fun i ↦ v (some i) - v none`. -/
theorem dotProduct_laplacianLift_mulVec (Θ : Matrix N N ℝ) (v : Option N → ℝ) :
    v ⬝ᵥ (laplacianLift Θ *ᵥ v) =
      (fun i ↦ v (some i) - v none) ⬝ᵥ (Θ *ᵥ fun i ↦ v (some i) - v none) := by
  simp only [dotProduct, mulVec, Fintype.sum_option, laplacianLift_none_none,
    laplacianLift_none_some, laplacianLift_some_none, laplacianLift_some_some]
  have hinner_rhs : ∀ i : N,
      (v (some i) - v none) * ∑ j : N, Θ i j * (v (some j) - v none) =
        (∑ j : N, v (some i) * (Θ i j * v (some j))) -
        (∑ j : N, v (some i) * (Θ i j * v none)) -
        (∑ j : N, v none * (Θ i j * v (some j))) +
        (∑ j : N, v none * (Θ i j * v none)) := fun i ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : ∑ i : N, (v (some i) - v none) * ∑ j : N, Θ i j * (v (some j) - v none) =
      (∑ i : N, ∑ j : N, v (some i) * (Θ i j * v (some j))) -
      (∑ i : N, ∑ j : N, v (some i) * (Θ i j * v none)) -
      (∑ i : N, ∑ j : N, v none * (Θ i j * v (some j))) +
      (∑ i : N, ∑ j : N, v none * (Θ i j * v none)) := by
    simp_rw [hinner_rhs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1a : v none * ((∑ i : N, ∑ j : N, Θ i j) * v none) =
      ∑ i : N, ∑ j : N, v none * (Θ i j * v none) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have h1b : v none * ∑ j : N, -(∑ i : N, Θ i j) * v (some j) =
      -(∑ i : N, ∑ j : N, v none * (Θ i j * v (some j))) := by
    have hinner : ∑ j : N, v none * (-(∑ i : N, Θ i j) * v (some j)) =
        ∑ j : N, ∑ i : N, -(v none * (Θ i j * v (some j))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.mul_sum, hinner, Finset.sum_comm]
    simp_rw [Finset.sum_neg_distrib]
  have h2a : ∑ i : N, v (some i) * (-(∑ j : N, Θ i j) * v none) =
      -(∑ i : N, ∑ j : N, v (some i) * (Θ i j * v none)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have h2b : ∑ i : N, v (some i) * ∑ j : N, Θ i j * v (some j) =
      ∑ i : N, ∑ j : N, v (some i) * (Θ i j * v (some j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  rw [hrhs, mul_add, h1a, h1b]
  simp_rw [mul_add, Finset.sum_add_distrib, h2a, h2b]
  ring

/-- `laplacianLift Θ` is positive semidefinite if and only if `Θ` is positive semidefinite. -/
theorem laplacianLift_posSemidef_iff {Θ : Matrix N N ℝ} :
    (laplacianLift Θ).PosSemidef ↔ Θ.PosSemidef := by
  refine ⟨fun h ↦ PosSemidef.of_dotProduct_mulVec_nonneg
      (laplacianLift_isHermitian_iff.mp h.isHermitian) fun x ↦ ?_,
    fun h ↦ PosSemidef.of_dotProduct_mulVec_nonneg
      (laplacianLift_isHermitian_iff.mpr h.isHermitian) fun v ↦ ?_⟩
  · let v : Option N → ℝ := Option.elim' 0 x
    have hv : (fun i ↦ v (some i) - v none) = x := by ext i; simp [v]
    have hq := h.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hq ⊢; rwa [dotProduct_laplacianLift_mulVec, hv] at hq
  · simp only [star_trivial]; rw [dotProduct_laplacianLift_mulVec]
    simpa only [star_trivial] using h.dotProduct_mulVec_nonneg (fun i ↦ v (some i) - v none)

/-- Lifting a positive-semidefinite reduced Laplacian gives a positive-semidefinite Laplacian. -/
theorem laplacianLift_posSemidef_of_posSemidef {Θ : Matrix N N ℝ} (hΘ : Θ.PosSemidef) :
    (laplacianLift Θ).PosSemidef := laplacianLift_posSemidef_iff.mpr hΘ

end LaplacianLift

/-! ### Admissible Reduced Laplacians and Tree Constraints -/

section OffDiagPrior

variable {N : Type*}

/-- Off-diagonal sign and sparsity constraint set induced by a prior status matrix `Γ`. -/
def offDiagPriorSet (Γ : Matrix (Option N) (Option N) ℝ) : Set (Matrix N N ℝ) :=
  {Θ | ∀ m n : N, m ≠ n →
    (Γ (some m) (some n) = 1 → Θ m n ≤ 0) ∧ (Γ (some m) (some n) = 0 → Θ m n = 0)}

/-- Definitional expansion of `Matrix.offDiagPriorSet`. -/
theorem offDiagPriorSet_def (Γ : Matrix (Option N) (Option N) ℝ) :
    offDiagPriorSet Γ =
      {Θ | ∀ m n : N, m ≠ n →
        (Γ (some m) (some n) = 1 → Θ m n ≤ 0) ∧ (Γ (some m) (some n) = 0 → Θ m n = 0)} := rfl

@[simp, grind =] theorem mem_offDiagPriorSet {Γ : Matrix (Option N) (Option N) ℝ}
    {Θ : Matrix N N ℝ} :
    Θ ∈ offDiagPriorSet Γ ↔ ∀ m n : N, m ≠ n →
      (Γ (some m) (some n) = 1 → Θ m n ≤ 0) ∧ (Γ (some m) (some n) = 0 → Θ m n = 0) := Iff.rfl

/-- The off-diagonal prior set `offDiagPriorSet Γ` is convex over `ℝ`. -/
theorem convex_offDiagPriorSet (Γ : Matrix (Option N) (Option N) ℝ) :
    Convex ℝ (offDiagPriorSet Γ) := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb _ m n hmn
  change (Γ (some m) (some n) = 1 → a * Θ₁ m n + b * Θ₂ m n ≤ 0) ∧
    (Γ (some m) (some n) = 0 → a * Θ₁ m n + b * Θ₂ m n = 0)
  exact ⟨fun hΓ ↦ by nlinarith [(h₁ m n hmn).1 hΓ, (h₂ m n hmn).1 hΓ],
    fun hΓ ↦ by simp [(h₁ m n hmn).2 hΓ, (h₂ m n hmn).2 hΓ]⟩

/-- Under a `{0, 1}`-valued prior matrix `Γ`, every matrix in `offDiagPriorSet Γ` has nonpositive
off-diagonal entries. -/
theorem offDiag_nonpos_of_mem_offDiagPriorSet {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ offDiagPriorSet Γ) {m n : N} (hmn : m ≠ n) : Θ m n ≤ 0 :=
  (hΓ (some m) (some n)).elim (fun h0 ↦ ((hΘ m n hmn).2 h0).le) (fun h1 ↦ (hΘ m n hmn).1 h1)

end OffDiagPrior

section AdmissibleLaplacians

variable {N : Type*} [Fintype N]

/-- Row-sum constraint set encoding prior status information on lines incident to the substation. -/
def substationPriorSet (Γ : Matrix (Option N) (Option N) ℝ) : Set (Matrix N N ℝ) :=
  {Θ | ∀ n : N,
    (Γ none (some n) = 1 → 0 ≤ ∑ m : N, Θ n m) ∧ (Γ none (some n) = 0 → ∑ m : N, Θ n m = 0)}

/-- Definitional expansion of `Matrix.substationPriorSet`. -/
theorem substationPriorSet_def (Γ : Matrix (Option N) (Option N) ℝ) :
    substationPriorSet Γ =
      {Θ | ∀ n : N,
        (Γ none (some n) = 1 → 0 ≤ ∑ m : N, Θ n m) ∧
        (Γ none (some n) = 0 → ∑ m : N, Θ n m = 0)} := rfl

@[simp, grind =] theorem mem_substationPriorSet {Γ : Matrix (Option N) (Option N) ℝ}
    {Θ : Matrix N N ℝ} :
    Θ ∈ substationPriorSet Γ ↔ ∀ n : N,
      (Γ none (some n) = 1 → 0 ≤ ∑ m : N, Θ n m) ∧
      (Γ none (some n) = 0 → ∑ m : N, Θ n m = 0) := Iff.rfl

/-- Set of admissible symmetric reduced Laplacian matrices consistent with prior matrix `Γ`. -/
def admissibleReducedLaplacianSet (Γ : Matrix (Option N) (Option N) ℝ) : Set (Matrix N N ℝ) :=
  {Θ | Θ ∈ offDiagPriorSet Γ ∧ Θ ∈ substationPriorSet Γ ∧ Θ.IsSymm}

/-- Definitional expansion of `Matrix.admissibleReducedLaplacianSet`. -/
theorem admissibleReducedLaplacianSet_def (Γ : Matrix (Option N) (Option N) ℝ) :
    admissibleReducedLaplacianSet Γ =
      {Θ | Θ ∈ offDiagPriorSet Γ ∧ Θ ∈ substationPriorSet Γ ∧ Θ.IsSymm} := rfl

@[simp, grind =] theorem mem_admissibleReducedLaplacianSet {Γ : Matrix (Option N) (Option N) ℝ}
    {Θ : Matrix N N ℝ} :
    Θ ∈ admissibleReducedLaplacianSet Γ ↔
      Θ ∈ offDiagPriorSet Γ ∧ Θ ∈ substationPriorSet Γ ∧ Θ.IsSymm := Iff.rfl

/-- The substation prior set `substationPriorSet Γ` is convex over `ℝ`. -/
theorem convex_substationPriorSet (Γ : Matrix (Option N) (Option N) ℝ) :
    Convex ℝ (substationPriorSet Γ) := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb _ n
  have hsum : ∑ m : N, (a • Θ₁ + b • Θ₂) n m = a * (∑ m : N, Θ₁ n m) + b * (∑ m : N, Θ₂ n m) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  exact ⟨fun hΓ ↦ by nlinarith [(h₁ n).1 hΓ, (h₂ n).1 hΓ],
    fun hΓ ↦ by simp [(h₁ n).2 hΓ, (h₂ n).2 hΓ]⟩

/-- The admissible reduced Laplacian set `admissibleReducedLaplacianSet Γ` is convex over `ℝ`. -/
theorem convex_admissibleReducedLaplacianSet (Γ : Matrix (Option N) (Option N) ℝ) :
    Convex ℝ (admissibleReducedLaplacianSet Γ) := fun _ h₁ _ h₂ _ _ ha hb hab ↦
  ⟨convex_offDiagPriorSet Γ h₁.1 h₂.1 ha hb hab,
    convex_substationPriorSet Γ h₁.2.1 h₂.2.1 ha hb hab,
    by rw [IsSymm, transpose_add, transpose_smul, transpose_smul, h₁.2.2, h₂.2.2]⟩

/-- Under a `{0, 1}`-valued prior matrix `Γ`, every matrix in `substationPriorSet Γ` has
nonnegative row sums. -/
theorem rowSum_nonneg_of_mem_substationPriorSet {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ substationPriorSet Γ) (n : N) : 0 ≤ ∑ m : N, Θ n m :=
  (hΓ none (some n)).elim (fun h0 ↦ ((hΘ n).2 h0).symm.le) (fun h1 ↦ (hΘ n).1 h1)

/-- Every matrix in `admissibleReducedLaplacianSet Γ` (for `{0, 1}`-valued `Γ`) is weakly row
diagonally dominant with nonnegative diagonal, hence positive semidefinite. -/
theorem posSemidef_of_mem_admissibleReducedLaplacianSet {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ) : Θ.PosSemidef := by
  classical
  have hH : Θ.IsHermitian := isHermitian_iff_isSymm_real.mpr hΘ.2.2
  have hoff_le : ∀ i : N, Θ.offDiagRowSum i ≤ Θ i i := fun i ↦ by
    have hrow : 0 ≤ ∑ j : N, Θ i j := rowSum_nonneg_of_mem_substationPriorSet hΓ hΘ.2.1 i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Θ i j) (Finset.mem_univ i)] at hrow
    have hsum : Θ.offDiagRowSum i = -(∑ j ∈ Finset.univ.erase i, Θ i j) := by
      rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Real.norm_eq_abs, abs_of_nonpos
          (offDiag_nonpos_of_mem_offDiagPriorSet hΓ hΘ.1 (Finset.ne_of_mem_erase hj).symm)]
    linarith
  have hdiag : ∀ i : N, 0 ≤ RCLike.re (Θ i i) := fun i ↦
    (Θ.offDiagRowSum_nonneg i).trans (hoff_le i)
  have hdom : Θ.IsRowDiagDominant := fun i ↦ by
    have h0 : 0 ≤ Θ i i := hdiag i
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hoff_le i
  exact hH.posSemidef_of_isRowDiagDominant hdiag hdom

/-- Number of nonzero off-diagonal entries of a square real matrix. -/
noncomputable def offDiagSupportCard {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0).card

/-- Definitional expansion of `Matrix.offDiagSupportCard`. -/
theorem offDiagSupportCard_def {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ)
    [DecidablePred fun p : ι × ι ↦ p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0] :
    offDiagSupportCard X =
      (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0).card := by
  dsimp [offDiagSupportCard]; congr!

/-- Tree-structure constraint set of positive-definite reduced Laplacians whose full lift has
exactly `2 * Fintype.card N` nonzero off-diagonal entries. -/
def treeReducedLaplacianConstraintSet : Set (Matrix N N ℝ) :=
  {Θ | offDiagSupportCard (laplacianLift Θ) = 2 * Fintype.card N ∧ Θ.PosDef}

/-- Definitional expansion of `Matrix.treeReducedLaplacianConstraintSet`. -/
theorem treeReducedLaplacianConstraintSet_def :
    (treeReducedLaplacianConstraintSet (N := N)) =
      {Θ | offDiagSupportCard (laplacianLift Θ) = 2 * Fintype.card N ∧ Θ.PosDef} := rfl

@[simp, grind =] theorem mem_treeReducedLaplacianConstraintSet {Θ : Matrix N N ℝ} :
    Θ ∈ treeReducedLaplacianConstraintSet ↔
      offDiagSupportCard (laplacianLift Θ) = 2 * Fintype.card N ∧ Θ.PosDef := Iff.rfl

private lemma fin2_posDef_of_symm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm_real.mpr hM) fun x hx ↦ ?_
  have h10 : M 1 0 = M 0 1 := by simpa [transpose_apply] using congrFun (congrFun hM 0) 1
  have hq : star x ⬝ᵥ M *ᵥ x =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h10]; ring
  rw [hq]
  have hsq : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
  have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
  have hpos : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by
    rcases hxne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact pow_two_pos_of_ne_zero (mul_ne_zero h00.ne' h0)
      · linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1),
          mul_pos hdet (pow_two_pos_of_ne_zero hx1)]
    · linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), mul_pos hdet (pow_two_pos_of_ne_zero h1)]
  nlinarith

private lemma card_option_fin2_offDiag (X : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ) :
    offDiagSupportCard X =
      (if X none (some 0) ≠ 0 then 1 else 0) + (if X (some 0) none ≠ 0 then 1 else 0) +
      (if X none (some 1) ≠ 0 then 1 else 0) + (if X (some 1) none ≠ 0 then 1 else 0) +
      (if X (some 0) (some 1) ≠ 0 then 1 else 0) + (if X (some 1) (some 0) ≠ 0 then 1 else 0) := by
  classical
  rw [offDiagSupportCard_def, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fin.sum_univ_two, ne_eq, not_true_eq_false, false_and,
    ↓reduceIte, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq,
    zero_ne_one, one_ne_zero]
  omega

/-- Strict superconvexity witness for `offDiagSupportCard ∘ laplacianLift` on `Fin 2`. -/
theorem exists_offDiagSupportCard_strict_superconvex :
    ∃ Θ₁ Θ₂ : Matrix (Fin 2) (Fin 2) ℝ,
      Θ₁ ∈ treeReducedLaplacianConstraintSet ∧ Θ₂ ∈ treeReducedLaplacianConstraintSet ∧
      ((1 / 2 : ℝ) * (offDiagSupportCard (laplacianLift Θ₁) : ℝ) +
        (1 / 2 : ℝ) * (offDiagSupportCard (laplacianLift Θ₂) : ℝ)) <
        (offDiagSupportCard (laplacianLift ((1 / 2 : ℝ) • Θ₁ + (1 / 2 : ℝ) • Θ₂)) : ℝ) := by
  let Θ₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1
  have h1c : offDiagSupportCard (laplacianLift Θ₁) = 4 := by
    rw [card_option_fin2_offDiag]; simp [Θ₁, Fin.sum_univ_two]
  have h2c : offDiagSupportCard (laplacianLift Θ₂) = 4 := by
    rw [card_option_fin2_offDiag]; norm_num [Θ₂, Fin.sum_univ_two]
  have hmc : offDiagSupportCard (laplacianLift ((1 / 2 : ℝ) • Θ₁ + (1 / 2 : ℝ) • Θ₂)) = 6 := by
    rw [card_option_fin2_offDiag]; norm_num [Θ₁, Θ₂, Fin.sum_univ_two]
  have h2_pd : Θ₂.PosDef := by
    refine fin2_posDef_of_symm (by ext i j; fin_cases i <;> fin_cases j <;> simp [Θ₂]) ?_ ?_ <;>
      norm_num [Θ₂]
  refine ⟨Θ₁, Θ₂, ⟨by simpa using h1c, PosDef.one⟩, ⟨by simpa using h2c, h2_pd⟩, ?_⟩
  rw [h1c, h2c, hmc]; norm_num

/-- The tree constraint set `treeReducedLaplacianConstraintSet` is not convex on `Fin 2`. -/
theorem not_convex_treeReducedLaplacianConstraintSet :
    ¬ Convex ℝ (treeReducedLaplacianConstraintSet (N := Fin 2)) := by
  intro hconv
  obtain ⟨Θ₁, Θ₂, h₁, h₂, hlt⟩ := exists_offDiagSupportCard_strict_superconvex
  have hm := hconv h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h1c : (offDiagSupportCard (laplacianLift Θ₁) : ℝ) = 4 := by exact_mod_cast h₁.1
  have h2c : (offDiagSupportCard (laplacianLift Θ₂) : ℝ) = 4 := by exact_mod_cast h₂.1
  have hmc :
      (offDiagSupportCard (laplacianLift ((1 / 2 : ℝ) • Θ₁ + (1 / 2 : ℝ) • Θ₂)) : ℝ) = 4 := by
    exact_mod_cast hm.1
  linarith

end AdmissibleLaplacians

/-- For any nonempty finite index type `N`, the positive-definite cone `{Θ : Matrix N N ℝ |
Θ.PosDef}` is not closed (its boundary contains `0`). -/
theorem not_isClosed_setOfPred_posDef {N : Type*} [Finite N] [Nonempty N] :
    ¬ IsClosed {Θ : Matrix N N ℝ | Θ.PosDef} := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  intro hclosed
  let f : ℕ → Matrix N N ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ • (1 : Matrix N N ℝ)
  have htend_inv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Filter.Tendsto f Filter.atTop (nhds (0 : Matrix N N ℝ)) := by
    simpa [f] using htend_inv.smul_const (1 : Matrix N N ℝ)
  have h0_pd : (0 : Matrix N N ℝ).PosDef := hclosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k : ℕ ↦
      (PosDef.one (R := ℝ) (n := N)).smul (show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity))
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hne : (Pi.single i₀ (1 : ℝ) : N → ℝ) ≠ 0 := fun h ↦ by
    have hi := congrFun h i₀; simp at hi
  have hpos := h0_pd.dotProduct_mulVec_pos hne
  simp at hpos

/-! ### Weighted Frobenius Norm, Off-Diagonal `ℓ₁` Identity, and Convex Relaxation -/

section WeightedFrobAndRelaxation

variable {N T : Type*} [Fintype N] [Fintype T]

/-- Squared weighted Frobenius norm `‖X‖_W² = trace (Xᵀ * W * X)`. -/
def weightedFrobSq (W : Matrix N N ℝ) (X : Matrix N T ℝ) : ℝ := (Xᵀ * W * X).trace

/-- Definitional expansion of `Matrix.weightedFrobSq`. -/
theorem weightedFrobSq_def (W : Matrix N N ℝ) (X : Matrix N T ℝ) :
    weightedFrobSq W X = (Xᵀ * W * X).trace := rfl

@[simp, grind =] theorem weightedFrobSq_zero (W : Matrix N N ℝ) :
    weightedFrobSq W (0 : Matrix N T ℝ) = 0 := by simp [weightedFrobSq_def]

/-- Scaling invariance of the squared weighted Frobenius norm: `‖c • X‖_W² = c² * ‖X‖_W²`. -/
theorem weightedFrobSq_smul (W : Matrix N N ℝ) (c : ℝ) (X : Matrix N T ℝ) :
    weightedFrobSq W (c • X) = c ^ 2 * weightedFrobSq W X := by
  rw [weightedFrobSq_def, weightedFrobSq_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

/-- Columnwise quadratic-form expansion of `weightedFrobSq W X`. -/
theorem weightedFrobSq_eq_sum_dotProduct (W : Matrix N N ℝ) (X : Matrix N T ℝ) :
    weightedFrobSq W X = ∑ t : T, (fun i ↦ X i t) ⬝ᵥ (W *ᵥ fun i ↦ X i t) := by
  rw [weightedFrobSq_def, Matrix.mul_assoc]
  simp only [trace, diag_apply, dotProduct, mulVec]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_apply, Matrix.mul_apply]

/-- Unweighted squared Frobenius norm `weightedFrobSq 1 X` as the sum of squared entries. -/
theorem weightedFrobSq_one_eq_sum_sq [DecidableEq N] (X : Matrix N T ℝ) :
    weightedFrobSq 1 X = ∑ i : N, ∑ t : T, (X i t) ^ 2 := by
  rw [weightedFrobSq_eq_sum_dotProduct]; simp only [one_mulVec, dotProduct, ← sq]
  exact Finset.sum_comm

/-- For any positive-semidefinite weighting matrix `W`, `weightedFrobSq W X` is nonnegative. -/
theorem weightedFrobSq_nonneg {W : Matrix N N ℝ} (hW : W.PosSemidef) (X : Matrix N T ℝ) :
    0 ≤ weightedFrobSq W X := by
  rw [weightedFrobSq_eq_sum_dotProduct]
  exact Finset.sum_nonneg fun t _ ↦ by
    simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg (fun i ↦ X i t)

/-- For a positive-definite weighting matrix `W`, `weightedFrobSq W X = 0` iff `X = 0`. -/
theorem weightedFrobSq_eq_zero_iff {W : Matrix N N ℝ} (hW : W.PosDef) (X : Matrix N T ℝ) :
    weightedFrobSq W X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact weightedFrobSq_zero W⟩
  rw [weightedFrobSq_eq_sum_dotProduct] at h0
  have hcol : ∀ t : T, (fun i ↦ X i t) ⬝ᵥ (W *ᵥ fun i ↦ X i t) = 0 := fun t ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
      simpa only [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg
        (fun i ↦ X i s)).mp h0 t (Finset.mem_univ t)
  ext i t; by_contra hne
  have hpos : 0 < (fun k ↦ X k t) ⬝ᵥ (W *ᵥ fun k ↦ X k t) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_pos (fun h ↦ hne (congrFun h i))
  linarith [hcol t]

/-- Quadratic expansion of `weightedFrobSq W (X + Y)` for symmetric `W`. -/
theorem weightedFrobSq_add {W : Matrix N N ℝ} (hW : W.IsSymm) (X Y : Matrix N T ℝ) :
    weightedFrobSq W (X + Y) =
      weightedFrobSq W X + 2 * (Xᵀ * W * Y).trace + weightedFrobSq W Y := by
  have hcross : (Yᵀ * W * X).trace = (Xᵀ * W * Y).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, hW.eq, Matrix.mul_assoc]
  rw [weightedFrobSq_def, weightedFrobSq_def, weightedFrobSq_def, transpose_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, hcross]; ring

/-- Quadratic expansion of `weightedFrobSq W (X - Y)` for symmetric `W`. -/
theorem weightedFrobSq_sub {W : Matrix N N ℝ} (hW : W.IsSymm) (X Y : Matrix N T ℝ) :
    weightedFrobSq W (X - Y) =
      weightedFrobSq W X - 2 * (Xᵀ * W * Y).trace + weightedFrobSq W Y := by
  have h := weightedFrobSq_add hW X (-Y)
  have hneg1 : (Xᵀ * W * (-Y)).trace = -(Xᵀ * W * Y).trace := by rw [Matrix.mul_neg, trace_neg]
  have hneg2 : weightedFrobSq W (-Y) = weightedFrobSq W Y := by
    rw [weightedFrobSq_def, weightedFrobSq_def, transpose_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  rw [sub_eq_add_neg, h, hneg1, hneg2]; ring

/-- For positive-semidefinite `W`, `X ↦ weightedFrobSq W X` is convex on `Matrix N T ℝ`. -/
theorem convexOn_weightedFrobSq {W : Matrix N N ℝ} (hW : W.PosSemidef) :
    ConvexOn ℝ Set.univ (fun X : Matrix N T ℝ ↦ weightedFrobSq W X) := by
  have hsymm : W.IsSymm := isHermitian_iff_isSymm_real.mp hW.isHermitian
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have htr : ((a • X)ᵀ * W * (b • Y)).trace = a * b * (Xᵀ * W * Y).trace := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm b a]
  have hident : a * weightedFrobSq W X + b * weightedFrobSq W Y -
      weightedFrobSq W (a • X + b • Y) = a * b * weightedFrobSq W (X - Y) := by
    rw [weightedFrobSq_add hsymm, weightedFrobSq_smul, weightedFrobSq_smul,
      weightedFrobSq_sub hsymm, htr]
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    calc a * weightedFrobSq W X + b * weightedFrobSq W Y -
          (a ^ 2 * weightedFrobSq W X + 2 * (a * b * (Xᵀ * W * Y).trace) +
            b ^ 2 * weightedFrobSq W Y)
        = (a - a ^ 2) * weightedFrobSq W X - 2 * a * b * (Xᵀ * W * Y).trace +
            (b - b ^ 2) * weightedFrobSq W Y := by ring
      _ = a * b * (weightedFrobSq W X - 2 * (Xᵀ * W * Y).trace + weightedFrobSq W Y) := by
            rw [ha', hb']; ring
  have hnn : 0 ≤ a * b * weightedFrobSq W (X - Y) :=
    mul_nonneg (mul_nonneg ha hb) (weightedFrobSq_nonneg hW (X - Y))
  simp only [smul_eq_mul]; linarith

/-- For positive-semidefinite `W`, `Θ ↦ (1 / 2) * weightedFrobSq W (Θ * V - B)` is convex. -/
theorem convexOn_weightedFrobSq_left {W : Matrix N N ℝ} (hW : W.PosSemidef) (V B : Matrix N T ℝ) :
    ConvexOn ℝ Set.univ (fun Θ : Matrix N N ℝ ↦ (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B)) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : (a • Θ₁ + b • Θ₂) * V - B = a • (Θ₁ * V - B) + b • (Θ₂ * V - B) := by
    calc (a • Θ₁ + b • Θ₂) * V - B
        = a • (Θ₁ * V) + b • (Θ₂ * V) - (a + b) • B := by
            rw [hab, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = a • (Θ₁ * V - B) + b • (Θ₂ * V - B) := by module
  rw [hlin]
  have hc := (convexOn_weightedFrobSq (T := T) hW).2 (Set.mem_univ (Θ₁ * V - B))
    (Set.mem_univ (Θ₂ * V - B)) ha hb hab
  simp only [smul_eq_mul] at hc ⊢; linarith

/-- Sum of absolute values of all off-diagonal entries of a square real matrix. -/
def offDiagL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if i ≠ j then |X i j| else 0

/-- Definitional expansion of `Matrix.offDiagL1Norm`. -/
theorem offDiagL1Norm_def {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    offDiagL1Norm X = ∑ i : ι, ∑ j : ι, if i ≠ j then |X i j| else 0 := rfl

end WeightedFrobAndRelaxation

section OneAddAllOnes

/-- The matrix `I + 1 1ᵀ` appearing in the linear trace form of the off-diagonal `ℓ₁` penalty. -/
def oneAddAllOnes (N : Type*) [DecidableEq N] : Matrix N N ℝ :=
  (1 : Matrix N N ℝ) + Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `Matrix.oneAddAllOnes`. -/
theorem oneAddAllOnes_def (N : Type*) [DecidableEq N] :
    oneAddAllOnes N = (1 : Matrix N N ℝ) + Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =] theorem oneAddAllOnes_apply {N : Type*} [DecidableEq N] (i j : N) :
    oneAddAllOnes N i j = (if i = j then 1 else 0) + 1 := by
  rw [oneAddAllOnes_def, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]

@[simp, grind =] theorem oneAddAllOnes_transpose (N : Type*) [DecidableEq N] :
    (oneAddAllOnes N)ᵀ = oneAddAllOnes N := by ext i j; simp [eq_comm]

end OneAddAllOnes

section RelaxedIdObjective

variable {N T : Type*} [Fintype N] [Fintype T] [DecidableEq N]

/-- For a symmetric reduced Laplacian `Θ` with nonpositive off-diagonal entries and nonnegative row
sums, `offDiagL1Norm (laplacianLift Θ) = (Θ * oneAddAllOnes N).trace`. -/
theorem offDiagL1Norm_laplacianLift_eq_trace_mul_oneAddAllOnes
    {Θ : Matrix N N ℝ} (hSymm : Θ.IsSymm) (hOff : ∀ i j : N, i ≠ j → Θ i j ≤ 0)
    (hRow : ∀ i : N, 0 ≤ ∑ j : N, Θ i j) :
    offDiagL1Norm (laplacianLift Θ) = (Θ * oneAddAllOnes N).trace := by
  rw [offDiagL1Norm_def]
  simp only [Fintype.sum_option, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, reduceCtorEq,
    not_false_eq_true, Option.some.injEq, laplacianLift_none_some, laplacianLift_some_none,
    laplacianLift_some_some]
  have hcol : ∑ j : N, |-(∑ i : N, Θ i j)| = ∑ i : N, ∑ j : N, Θ i j := by
    calc ∑ j : N, |-(∑ i : N, Θ i j)|
        = ∑ j : N, |∑ i : N, Θ j i| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_neg]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by
              simpa [transpose_apply] using congrFun (congrFun hSymm j) i
      _ = ∑ j : N, ∑ i : N, Θ j i := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hRow j)
  have hrow : ∑ i : N, |-(∑ j : N, Θ i j)| = ∑ i : N, ∑ j : N, Θ i j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_neg, abs_of_nonneg (hRow i)]
  have hsub : ∑ i : N, ∑ j : N, (if ¬ i = j then |Θ i j| else 0) =
      (∑ i : N, Θ i i) - ∑ i : N, ∑ j : N, Θ i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : ∑ j : N, Θ i j = Θ i i + ∑ j : N, if ¬ i = j then Θ i j else 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ Θ i j) (Finset.mem_univ i)
      rw [← h1]; congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if ¬ i = j then Θ i j else 0)
        (Finset.mem_univ i)]
      simp only [not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    have hneg : ∑ j : N, (if ¬ i = j then |Θ i j| else 0) =
        -(∑ j : N, if ¬ i = j then Θ i j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, abs_of_nonpos (hOff i j hij)]
    linarith
  rw [Finset.sum_add_distrib, hcol, hrow, hsub]
  have htr : (Θ * oneAddAllOnes N).trace = (∑ i : N, Θ i i) + ∑ i : N, ∑ j : N, Θ i j := by
    rw [oneAddAllOnes_def, Matrix.mul_add, mul_one, trace_add]
    congr 1; simp only [trace, diag_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_apply]; simp
  rw [htr]; ring

/-- Specialization of `offDiagL1Norm_laplacianLift_eq_trace_mul_oneAddAllOnes` to
`admissibleReducedLaplacianSet Γ` for `{0, 1}`-valued `Γ`. -/
theorem offDiagL1Norm_laplacianLift_of_mem_admissibleReducedLaplacianSet
    {Γ : Matrix (Option N) (Option N) ℝ} (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1)
    {Θ : Matrix N N ℝ} (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ) :
    offDiagL1Norm (laplacianLift Θ) = (Θ * oneAddAllOnes N).trace :=
  offDiagL1Norm_laplacianLift_eq_trace_mul_oneAddAllOnes hΘ.2.2
    (fun _ _ hmn ↦ offDiag_nonpos_of_mem_offDiagPriorSet hΓ hΘ.1 hmn)
    (fun n ↦ rowSum_nonneg_of_mem_substationPriorSet hΓ hΘ.2.1 n)

/-- Convexly relaxed topology-identification objective:
`(1 / 2) * ‖Θ * V - B‖_W² + lam * trace (Θ * (I + 1 1ᵀ)) - μ * log det Θ`. -/
noncomputable def relaxedIdObj (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (lam μ : ℝ)
    (Θ : Matrix N N ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) +
    lam * (Θ * oneAddAllOnes N).trace - μ * Real.log Θ.det

/-- Definitional expansion of `Matrix.relaxedIdObj`. -/
theorem relaxedIdObj_def (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (lam μ : ℝ) (Θ : Matrix N N ℝ) :
    relaxedIdObj W V B lam μ Θ =
      (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) +
        lam * (Θ * oneAddAllOnes N).trace - μ * Real.log Θ.det := rfl

/-- For positive-semidefinite `W` and `0 < μ`, `relaxedIdObj W V B lam μ` is strictly convex on
`{Θ | Θ.PosDef}`. -/
theorem strictConvexOn_relaxedIdObj {W : Matrix N N ℝ} (hW : W.PosSemidef)
    (V B : Matrix N T ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef} (relaxedIdObj W V B lam μ) := by
  have hfit : ConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef}
      (fun Θ ↦ (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B)) :=
    (convexOn_weightedFrobSq_left hW V B).subset (Set.subset_univ _) TauCeti.convex_setOfPred_posDef
  have hlin : ConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef}
      (fun Θ ↦ lam * (Θ * oneAddAllOnes N).trace) :=
    ⟨TauCeti.convex_setOfPred_posDef, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [add_mul, smul_mul, trace_add, trace_smul, smul_eq_mul]; exact le_of_eq (by ring)⟩
  have hlog : StrictConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef} (fun Θ ↦ μ * (-Real.log Θ.det)) :=
    ⟨TauCeti.convex_setOfPred_posDef, fun _ h₁ _ h₂ hne _ _ ha hb hab ↦ by
      have hmul := mul_lt_mul_of_pos_left (neg_log_det_convex_combination_lt h₁ h₂ hne ha hb hab) hμ
      simp only [smul_eq_mul]; linarith⟩
  convert (hfit.add hlin).add_strictConvexOn hlog using 1
  ext Θ; simp only [relaxedIdObj_def, Pi.add_apply]; ring

/-- For positive-semidefinite `W` and `0 ≤ μ`, `relaxedIdObj W V B lam μ` is convex on
`{Θ | Θ.PosDef}`. -/
theorem convexOn_relaxedIdObj {W : Matrix N N ℝ} (hW : W.PosSemidef)
    (V B : Matrix N T ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef} (relaxedIdObj W V B lam μ) := by
  have hfit : ConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef}
      (fun Θ ↦ (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B)) :=
    (convexOn_weightedFrobSq_left hW V B).subset (Set.subset_univ _) TauCeti.convex_setOfPred_posDef
  have hlin : ConvexOn ℝ {Θ : Matrix N N ℝ | Θ.PosDef}
      (fun Θ ↦ lam * (Θ * oneAddAllOnes N).trace) :=
    ⟨TauCeti.convex_setOfPred_posDef, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [add_mul, smul_mul, trace_add, trace_smul, smul_eq_mul]; exact le_of_eq (by ring)⟩
  convert (hfit.add hlin).add ((convexOn_neg_log_det_posDef (ι := N)).smul hμ) using 1
  ext Θ; simp only [relaxedIdObj_def, Pi.add_apply]; ring

/-- Four-copy ADMM objective `(1/2) ‖Θ₁ V - B‖_W² + lam trace(Θ₁ Π) - μ log det Θ₂`. -/
noncomputable def admmIdObj (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (lam μ : ℝ)
    (Θ₁ Θ₂ : Matrix N N ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedFrobSq W (Θ₁ * V - B) +
    lam * (Θ₁ * oneAddAllOnes N).trace - μ * Real.log Θ₂.det

/-- Definitional expansion of `Matrix.admmIdObj`. -/
theorem admmIdObj_def (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (lam μ : ℝ)
    (Θ₁ Θ₂ : Matrix N N ℝ) :
    admmIdObj W V B lam μ Θ₁ Θ₂ =
      (1 / 2 : ℝ) * weightedFrobSq W (Θ₁ * V - B) +
        lam * (Θ₁ * oneAddAllOnes N).trace - μ * Real.log Θ₂.det := rfl

/-- Exact equivalence between the ADMM variable-splitting constraints (with positive-definite `Θ₂`)
and `Θ₁ ∈ admissibleReducedLaplacianSet Γ ∧ Θ₁.PosDef`, together with objective coincidence. -/
theorem admm_feasible_iff_mem_admissible_posDef (Γ : Matrix (Option N) (Option N) ℝ)
    (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (lam μ : ℝ) (Θ₁ : Matrix N N ℝ) :
    (Θ₁ ∈ admissibleReducedLaplacianSet Γ ∧ Θ₁.PosDef) ↔
      ∃ Θ₂ Θ₃ Θ₄ : Matrix N N ℝ,
        Θ₂.PosDef ∧ Θ₃ ∈ offDiagPriorSet Γ ∧ Θ₄ ∈ substationPriorSet Γ ∧
        Θ₁ = Θ₂ ∧ Θ₁ = Θ₃ ∧ Θ₁ = Θ₄ ∧
        admmIdObj W V B lam μ Θ₁ Θ₂ = relaxedIdObj W V B lam μ Θ₁ := by
  constructor
  · rintro ⟨⟨h3, h4, _⟩, hpd⟩
    exact ⟨Θ₁, Θ₁, Θ₁, hpd, h3, h4, rfl, rfl, rfl, rfl⟩
  · rintro ⟨Θ₂, Θ₃, Θ₄, hpd, h3, h4, rfl, h13, h14, _⟩
    refine ⟨⟨h13 ▸ h3, h14 ▸ h4, ?_⟩, hpd⟩
    exact isHermitian_iff_isSymm_real.mp hpd.isHermitian

end RelaxedIdObjective

end Papers.arxiv_1802_06027
