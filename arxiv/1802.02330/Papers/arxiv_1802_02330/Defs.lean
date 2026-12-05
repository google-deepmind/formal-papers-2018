module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Faudzi Umar, Nurisya Mohd Shah,
   Hishamuddin Zainuddin, "Two Dimensional Plane, Modified Symplectic Structure and
   Quantization", arXiv:1802.02330 (v1), https://arxiv.org/abs/1802.02330. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Phase Space, Noncommutativity Matrix, and Deformed Heisenberg Structures

This module defines the shared geometric and algebraic carriers for canonical group quantization of
the two-dimensional noncommutative plane (`arXiv:1802.02330v1`):

- `ConfigPlane` (`EuclideanSpace ℝ (Fin 2)`) and `PhaseSpace` (`ConfigPlane × ConfigPlane`),
  modeling configuration space `ℝ²` and cotangent phase space `T*ℝ² ≃ ℝ² × ℝ²`.
- `skewMatrix2D` and `thetaShift`, modeling the antisymmetric noncommutativity tensor `θ^{ij}` on
  `ℝ²` and its induced linear operator `(θ v)^i = ∑_j θ^{ij} v_j`.
- `DeformedHeisenbergLieAlgebra` and `DeformedHeisenbergGroup`, modeling the six-dimensional
  centrally extended Lie algebra `ℒ(H²_θ)` and deformed Heisenberg group `H²_θ` together with the
  Baker–Campbell–Hausdorff exponential map `expMap`.

## Main declarations

- `Papers.«arxiv-1802.02330».ConfigPlane`: Euclidean configuration plane `ℝ²`.
- `Papers.«arxiv-1802.02330».PhaseSpace`: classical phase space `ℝ² × ℝ²`.
- `Papers.«arxiv-1802.02330».skewMatrix2D`: canonical `2 × 2` skew-symmetric real matrix with
  upper-right entry `ϑ`.
- `Papers.«arxiv-1802.02330».thetaShift`: continuous linear endomorphism of `ℝ²` associated to a
  `2 × 2` real matrix `θ`.
- `Papers.«arxiv-1802.02330».DeformedHeisenbergLieAlgebra`: the six-dimensional centrally extended
  Lie algebra on `ℝ² × ℝ² × ℝ × ℝ`.
- `Papers.«arxiv-1802.02330».DeformedHeisenbergGroup`: the deformed two-dimensional Heisenberg
  group `H²_θ` on `ℝ² × ℝ² × ℝ × ℝ`.
- `Papers.«arxiv-1802.02330».expMap`: exponential coordinate map from the deformed Heisenberg Lie
  algebra to the deformed Heisenberg group satisfying the exact Baker–Campbell–Hausdorff identity.

## Source correspondence

- Phase space `T*ℝ² ≈ ℝ² × ℝ²` and antisymmetric parameter `θ^{ij} = -θ^{ji}`:
  `Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex`, lines 97–101.
- Centrally extended Lie algebra bracket (Eq. (17)): lines 143–146.
- Deformed Heisenberg group law `H²_θ` (Eq. (18)): lines 147–150.

## Formalization Notes

- In Eq. (18) (line 149), the fourth component is written `d + d' + (1/2)(b_i b'_j - b'_i b_j)`
  without contracting against the antisymmetric tensor `θ^{ij}` (or `ε^{ij}`). Contracting with
  `θ^{ij}` gives the `θ`-dependent cocycle `(1/2) ∑_{i,j} θ^{ij} b_i b'_j` implemented in
  `DeformedHeisenbergGroup`; see `CanonicalGroup.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1802_02330

open scoped InnerProductSpace Matrix commutatorElement

/-- The two-dimensional Euclidean configuration plane `ℝ²`. -/
abbrev ConfigPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The four-dimensional classical phase space `T*ℝ² ≃ ℝ² × ℝ²`, with coordinates `(q, p)`. -/
abbrev PhaseSpace : Type := ConfigPlane × ConfigPlane

/-- The `i`-th standard orthonormal basis vector of `ConfigPlane`. -/
noncomputable def stdBasisVec (i : Fin 2) : ConfigPlane :=
  EuclideanSpace.single i 1

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp]
theorem stdBasisVec_apply (i j : Fin 2) :
    (stdBasisVec i).ofLp j = if j = i then 1 else 0 := by
  simp [stdBasisVec, PiLp.single_apply, eq_comm]

/-- Inner product with `stdBasisVec i` extracts the `i`-th coordinate. -/
@[simp]
theorem inner_stdBasisVec_left (i : Fin 2) (v : ConfigPlane) :
    ⟪stdBasisVec i, v⟫_ℝ = v.ofLp i := by
  rw [PiLp.inner_apply]
  simp [stdBasisVec, PiLp.single_apply]

/-- Inner product with `stdBasisVec i` on the right extracts the `i`-th coordinate. -/
@[simp]
theorem inner_stdBasisVec_right (v : ConfigPlane) (i : Fin 2) :
    ⟪v, stdBasisVec i⟫_ℝ = v.ofLp i := by
  rw [PiLp.inner_apply]
  simp [stdBasisVec, PiLp.single_apply]

/-- Explicit expansion of the Euclidean inner product on `ConfigPlane` over `Fin 2`. -/
theorem inner_configPlane_eq (u v : ConfigPlane) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The canonical `2 × 2` skew-symmetric real matrix with `(0, 1)`-entry `ϑ` and `(1, 0)`-entry
`-ϑ`. -/
def skewMatrix2D (ϑ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then ϑ else if i = 1 ∧ j = 0 then -ϑ else 0

/-- Unfolded matrix-of-functions formula for `skewMatrix2D`. -/
theorem skewMatrix2D_def (ϑ : ℝ) :
    skewMatrix2D ϑ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then ϑ else if i = 1 ∧ j = 0 then -ϑ else 0 := by
  rfl

@[simp]
theorem skewMatrix2D_zero_zero (ϑ : ℝ) : skewMatrix2D ϑ 0 0 = 0 := by
  simp [skewMatrix2D]

@[simp]
theorem skewMatrix2D_zero_one (ϑ : ℝ) : skewMatrix2D ϑ 0 1 = ϑ := by
  simp [skewMatrix2D]

@[simp]
theorem skewMatrix2D_one_zero (ϑ : ℝ) : skewMatrix2D ϑ 1 0 = -ϑ := by
  simp [skewMatrix2D]

@[simp]
theorem skewMatrix2D_one_one (ϑ : ℝ) : skewMatrix2D ϑ 1 1 = 0 := by
  simp [skewMatrix2D]

@[simp]
theorem skewMatrix2D_zero : skewMatrix2D 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every `skewMatrix2D ϑ` is skew-symmetric (`θᵀ = -θ`). -/
theorem transpose_skewMatrix2D (ϑ : ℝ) : (skewMatrix2D ϑ)ᵀ = -skewMatrix2D ϑ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every `2 × 2` real skew-symmetric matrix `θ` is uniquely `skewMatrix2D (θ 0 1)`. -/
theorem eq_skewMatrix2D_of_transpose_eq_neg {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) : θ = skewMatrix2D (θ 0 1) := by
  have h00 : θ 0 0 = 0 := by
    have h := congr_fun (congr_fun hθ 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have h11 : θ 1 1 = 0 := by
    have h := congr_fun (congr_fun hθ 1) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have h10 : θ 1 0 = -θ 0 1 := by
    have h := congr_fun (congr_fun hθ 0) 1
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- The continuous linear endomorphism of `ConfigPlane` sending `v` to `(∑_j θ_{ij} v_j)_i`. -/
noncomputable def thetaShift (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ConfigPlane →L[ℝ] ConfigPlane :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin θ).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap))

/-- Coordinate formula for `thetaShift θ v`. -/
@[simp]
theorem thetaShift_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (v : ConfigPlane) (i : Fin 2) :
    (thetaShift θ v).ofLp i = ∑ j : Fin 2, θ i j * v.ofLp j := by
  simp [thetaShift, Matrix.mulVec, dotProduct]

@[simp]
theorem thetaShift_zero_matrix : thetaShift (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext v i
  simp

@[simp]
theorem thetaShift_neg_matrix (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    thetaShift (-θ) = -thetaShift θ := by
  ext v i
  simp [Fin.sum_univ_two]

@[simp]
theorem thetaShift_smul_matrix (c : ℝ) (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    thetaShift (c • θ) = c • thetaShift θ := by
  ext v i
  simp [Fin.sum_univ_two]
  ring

/-- Bilinear pairing `⟪u, thetaShift θ v⟫_ℝ` expanded as the double sum `∑_{i,j} θ_{ij} u_i v_j`. -/
theorem inner_thetaShift_eq_sum (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ConfigPlane) :
    ⟪u, thetaShift θ v⟫_ℝ = ∑ i : Fin 2, ∑ j : Fin 2, θ i j * u.ofLp i * v.ofLp j := by
  rw [inner_configPlane_eq]
  simp only [thetaShift_apply, Fin.sum_univ_two]
  ring

/-- Skew-symmetry of the bilinear pairing `⟪u, thetaShift θ v⟫_ℝ` when `θᵀ = -θ`. -/
theorem inner_thetaShift_skew {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (u v : ConfigPlane) :
    ⟪u, thetaShift θ v⟫_ℝ = -⟪v, thetaShift θ u⟫_ℝ := by
  rw [eq_skewMatrix2D_of_transpose_eq_neg hθ, inner_thetaShift_eq_sum, inner_thetaShift_eq_sum]
  simp only [Fin.sum_univ_two, skewMatrix2D_zero_zero, skewMatrix2D_zero_one,
    skewMatrix2D_one_zero, skewMatrix2D_one_one]
  ring

/-- Vanishing of `⟪v, thetaShift θ v⟫_ℝ` when `θᵀ = -θ`. -/
@[simp]
theorem inner_thetaShift_self {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (v : ConfigPlane) :
    ⟪v, thetaShift θ v⟫_ℝ = 0 := by
  have h := inner_thetaShift_skew hθ v v
  linarith

/-- Antisymmetrized `θ`-form `(1/2)(⟪u, thetaShift θ v⟫ - ⟪v, thetaShift θ u⟫)`, which is
alternating for every matrix `θ` and equals `⟪u, thetaShift θ v⟫ = ∑_{i,j} θ_{ij} u_i v_j`
whenever `θᵀ = -θ`. -/
noncomputable def skewThetaPairing (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ConfigPlane) : ℝ :=
  (1 / 2 : ℝ) * (⟪u, thetaShift θ v⟫_ℝ - ⟪v, thetaShift θ u⟫_ℝ)

/-- Unfolded formula for `skewThetaPairing`. -/
theorem skewThetaPairing_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ConfigPlane) :
    skewThetaPairing θ u v =
      (1 / 2 : ℝ) * (⟪u, thetaShift θ v⟫_ℝ - ⟪v, thetaShift θ u⟫_ℝ) := by
  rfl

@[simp]
theorem skewThetaPairing_self (θ : Matrix (Fin 2) (Fin 2) ℝ) (u : ConfigPlane) :
    skewThetaPairing θ u u = 0 := by
  simp [skewThetaPairing]

theorem skewThetaPairing_swap (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ConfigPlane) :
    skewThetaPairing θ u v = -skewThetaPairing θ v u := by
  simp only [skewThetaPairing]
  ring

@[simp]
theorem skewThetaPairing_zero_left (θ : Matrix (Fin 2) (Fin 2) ℝ) (v : ConfigPlane) :
    skewThetaPairing θ 0 v = 0 := by
  simp [skewThetaPairing]

@[simp]
theorem skewThetaPairing_zero_right (θ : Matrix (Fin 2) (Fin 2) ℝ) (u : ConfigPlane) :
    skewThetaPairing θ u 0 = 0 := by
  simp [skewThetaPairing]

theorem skewThetaPairing_add_left (θ : Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ v : ConfigPlane) :
    skewThetaPairing θ (u₁ + u₂) v =
      skewThetaPairing θ u₁ v + skewThetaPairing θ u₂ v := by
  simp only [skewThetaPairing, map_add, inner_add_left, inner_add_right]
  ring

theorem skewThetaPairing_add_right (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v₁ v₂ : ConfigPlane) :
    skewThetaPairing θ u (v₁ + v₂) =
      skewThetaPairing θ u v₁ + skewThetaPairing θ u v₂ := by
  simp only [skewThetaPairing, map_add, inner_add_left, inner_add_right]
  ring

theorem skewThetaPairing_smul_left (θ : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (u v : ConfigPlane) :
    skewThetaPairing θ (r • u) v = r * skewThetaPairing θ u v := by
  simp only [skewThetaPairing, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem skewThetaPairing_smul_right (θ : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (u v : ConfigPlane) :
    skewThetaPairing θ u (r • v) = r * skewThetaPairing θ u v := by
  simp only [skewThetaPairing, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- When `θᵀ = -θ`, `skewThetaPairing θ u v` coincides with `⟪u, thetaShift θ v⟫_ℝ`. -/
theorem skewThetaPairing_eq_inner {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (u v : ConfigPlane) :
    skewThetaPairing θ u v = ⟪u, thetaShift θ v⟫_ℝ := by
  rw [skewThetaPairing_def, inner_thetaShift_skew hθ v u]
  ring

/-- Explicit `2 × 2` determinant formula for `skewThetaPairing (skewMatrix2D ϑ) u v`. -/
theorem skewThetaPairing_skewMatrix2D (ϑ : ℝ) (u v : ConfigPlane) :
    skewThetaPairing (skewMatrix2D ϑ) u v = ϑ * (u.ofLp 0 * v.ofLp 1 - v.ofLp 0 * u.ofLp 1) := by
  rw [skewThetaPairing_eq_inner (transpose_skewMatrix2D ϑ), inner_thetaShift_eq_sum]
  simp only [Fin.sum_univ_two, skewMatrix2D_zero_zero, skewMatrix2D_zero_one,
    skewMatrix2D_one_zero, skewMatrix2D_one_one]
  ring

/-! ### Six-dimensional deformed Heisenberg Lie algebra `ℒ(H²_θ)` -/

/-- Elements `(a, b, c, d)` of the six-dimensional centrally extended Lie algebra `ℒ(H²_θ)` on
`ℝ² × ℝ² × ℝ × ℝ`, corresponding to `(A^i, B_i, C, D)` in Eq. (17). -/
@[ext]
structure DeformedHeisenbergLieAlgebra (θ : Matrix (Fin 2) (Fin 2) ℝ) where
  /-- Momentum-generator parameter `A^i ∈ ℝ²`. -/
  a : ConfigPlane
  /-- Position-generator parameter `B_i ∈ ℝ²`. -/
  b : ConfigPlane
  /-- First central extension parameter `C ∈ ℝ` (dual to `ħ`). -/
  c : ℝ
  /-- Second central extension parameter `D ∈ ℝ` (dual to the noncommutative cocycle). -/
  d : ℝ

namespace DeformedHeisenbergLieAlgebra

variable {θ : Matrix (Fin 2) (Fin 2) ℝ}

/-- Bijection between `DeformedHeisenbergLieAlgebra θ` and `ConfigPlane × ConfigPlane × ℝ × ℝ`. -/
def equivProd (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    DeformedHeisenbergLieAlgebra θ ≃ ConfigPlane × ConfigPlane × ℝ × ℝ where
  toFun X := (X.a, X.b, X.c, X.d)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv X := by cases X; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

@[simp]
theorem equivProd_apply (X : DeformedHeisenbergLieAlgebra θ) :
    equivProd θ X = (X.a, X.b, X.c, X.d) := by
  rfl

@[simp]
theorem equivProd_symm_apply (p : ConfigPlane × ConfigPlane × ℝ × ℝ) :
    (equivProd θ).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  rfl

noncomputable instance instZero : Zero (DeformedHeisenbergLieAlgebra θ) := ⟨⟨0, 0, 0, 0⟩⟩
noncomputable instance instAdd : Add (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun X Y ↦ ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩⟩
noncomputable instance instNeg : Neg (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun X ↦ ⟨-X.a, -X.b, -X.c, -X.d⟩⟩
noncomputable instance instSub : Sub (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun X Y ↦ ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩⟩
noncomputable instance instSMulNat : SMul ℕ (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun n X ↦ ⟨n • X.a, n • X.b, n • X.c, n • X.d⟩⟩
noncomputable instance instSMulInt : SMul ℤ (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun n X ↦ ⟨n • X.a, n • X.b, n • X.c, n • X.d⟩⟩
noncomputable instance instSMulReal : SMul ℝ (DeformedHeisenbergLieAlgebra θ) :=
  ⟨fun r X ↦ ⟨r • X.a, r • X.b, r * X.c, r * X.d⟩⟩

@[simp] theorem zero_a : (0 : DeformedHeisenbergLieAlgebra θ).a = 0 := by rfl
@[simp] theorem zero_b : (0 : DeformedHeisenbergLieAlgebra θ).b = 0 := by rfl
@[simp] theorem zero_c : (0 : DeformedHeisenbergLieAlgebra θ).c = 0 := by rfl
@[simp] theorem zero_d : (0 : DeformedHeisenbergLieAlgebra θ).d = 0 := by rfl

@[simp] theorem add_a (X Y : DeformedHeisenbergLieAlgebra θ) : (X + Y).a = X.a + Y.a := by rfl
@[simp] theorem add_b (X Y : DeformedHeisenbergLieAlgebra θ) : (X + Y).b = X.b + Y.b := by rfl
@[simp] theorem add_c (X Y : DeformedHeisenbergLieAlgebra θ) : (X + Y).c = X.c + Y.c := by rfl
@[simp] theorem add_d (X Y : DeformedHeisenbergLieAlgebra θ) : (X + Y).d = X.d + Y.d := by rfl

@[simp] theorem neg_a (X : DeformedHeisenbergLieAlgebra θ) : (-X).a = -X.a := by rfl
@[simp] theorem neg_b (X : DeformedHeisenbergLieAlgebra θ) : (-X).b = -X.b := by rfl
@[simp] theorem neg_c (X : DeformedHeisenbergLieAlgebra θ) : (-X).c = -X.c := by rfl
@[simp] theorem neg_d (X : DeformedHeisenbergLieAlgebra θ) : (-X).d = -X.d := by rfl

@[simp] theorem sub_a (X Y : DeformedHeisenbergLieAlgebra θ) : (X - Y).a = X.a - Y.a := by rfl
@[simp] theorem sub_b (X Y : DeformedHeisenbergLieAlgebra θ) : (X - Y).b = X.b - Y.b := by rfl
@[simp] theorem sub_c (X Y : DeformedHeisenbergLieAlgebra θ) : (X - Y).c = X.c - Y.c := by rfl
@[simp] theorem sub_d (X Y : DeformedHeisenbergLieAlgebra θ) : (X - Y).d = X.d - Y.d := by rfl

@[simp] theorem smul_a (r : ℝ) (X : DeformedHeisenbergLieAlgebra θ) : (r • X).a = r • X.a := by rfl
@[simp] theorem smul_b (r : ℝ) (X : DeformedHeisenbergLieAlgebra θ) : (r • X).b = r • X.b := by rfl
@[simp] theorem smul_c (r : ℝ) (X : DeformedHeisenbergLieAlgebra θ) : (r • X).c = r * X.c := by rfl
@[simp] theorem smul_d (r : ℝ) (X : DeformedHeisenbergLieAlgebra θ) : (r • X).d = r * X.d := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (DeformedHeisenbergLieAlgebra θ) where
  add_assoc X Y Z := by
    exact DeformedHeisenbergLieAlgebra.ext (add_assoc X.a Y.a Z.a) (add_assoc X.b Y.b Z.b)
      (add_assoc X.c Y.c Z.c) (add_assoc X.d Y.d Z.d)
  zero_add X := by
    exact DeformedHeisenbergLieAlgebra.ext (zero_add X.a) (zero_add X.b)
      (zero_add X.c) (zero_add X.d)
  add_zero X := by
    exact DeformedHeisenbergLieAlgebra.ext (add_zero X.a) (add_zero X.b)
      (add_zero X.c) (add_zero X.d)
  nsmul n X := n • X
  nsmul_zero X := by
    exact DeformedHeisenbergLieAlgebra.ext (zero_nsmul X.a) (zero_nsmul X.b)
      (zero_nsmul X.c) (zero_nsmul X.d)
  nsmul_succ n X := by
    exact DeformedHeisenbergLieAlgebra.ext (succ_nsmul X.a n) (succ_nsmul X.b n)
      (succ_nsmul X.c n) (succ_nsmul X.d n)
  zsmul n X := n • X
  zsmul_zero' X := by
    exact DeformedHeisenbergLieAlgebra.ext (zero_zsmul X.a) (zero_zsmul X.b)
      (zero_zsmul X.c) (zero_zsmul X.d)
  zsmul_succ' n X := by
    exact DeformedHeisenbergLieAlgebra.ext (SubNegMonoid.zsmul_succ' n X.a)
      (SubNegMonoid.zsmul_succ' n X.b) (SubNegMonoid.zsmul_succ' n X.c)
      (SubNegMonoid.zsmul_succ' n X.d)
  zsmul_neg' n X := by
    exact DeformedHeisenbergLieAlgebra.ext (SubNegMonoid.zsmul_neg' n X.a)
      (SubNegMonoid.zsmul_neg' n X.b) (SubNegMonoid.zsmul_neg' n X.c)
      (SubNegMonoid.zsmul_neg' n X.d)
  neg_add_cancel X := by
    exact DeformedHeisenbergLieAlgebra.ext (neg_add_cancel X.a) (neg_add_cancel X.b)
      (neg_add_cancel X.c) (neg_add_cancel X.d)
  sub_eq_add_neg X Y := by
    exact DeformedHeisenbergLieAlgebra.ext (sub_eq_add_neg X.a Y.a) (sub_eq_add_neg X.b Y.b)
      (sub_eq_add_neg X.c Y.c) (sub_eq_add_neg X.d Y.d)
  add_comm X Y := by
    exact DeformedHeisenbergLieAlgebra.ext (add_comm X.a Y.a) (add_comm X.b Y.b)
      (add_comm X.c Y.c) (add_comm X.d Y.d)

noncomputable instance instModuleReal : Module ℝ (DeformedHeisenbergLieAlgebra θ) where
  one_smul X := by
    exact DeformedHeisenbergLieAlgebra.ext (one_smul ℝ X.a) (one_smul ℝ X.b)
      (one_mul X.c) (one_mul X.d)
  mul_smul r s X := by
    exact DeformedHeisenbergLieAlgebra.ext (mul_smul r s X.a) (mul_smul r s X.b)
      (mul_assoc r s X.c) (mul_assoc r s X.d)
  smul_zero r := by
    exact DeformedHeisenbergLieAlgebra.ext (smul_zero r) (smul_zero r)
      (mul_zero r) (mul_zero r)
  smul_add r X Y := by
    exact DeformedHeisenbergLieAlgebra.ext (smul_add r X.a Y.a) (smul_add r X.b Y.b)
      (mul_add r X.c Y.c) (mul_add r X.d Y.d)
  add_smul r s X := by
    exact DeformedHeisenbergLieAlgebra.ext (add_smul r s X.a) (add_smul r s X.b)
      (add_mul r s X.c) (add_mul r s X.d)
  zero_smul X := by
    exact DeformedHeisenbergLieAlgebra.ext (zero_smul ℝ X.a) (zero_smul ℝ X.b)
      (zero_mul X.c) (zero_mul X.d)

/-- Lie bracket on `DeformedHeisenbergLieAlgebra θ` (Eq. (17)), sending
`((A, B, C, D), (A', B', C', D'))` to `(0, 0, B·A' - B'·A, skewThetaPairing θ B B')`. -/
noncomputable instance instBracket : Bracket (DeformedHeisenbergLieAlgebra θ)
    (DeformedHeisenbergLieAlgebra θ) where
  bracket X Y := ⟨0, 0, ⟪X.b, Y.a⟫_ℝ - ⟪Y.b, X.a⟫_ℝ, skewThetaPairing θ X.b Y.b⟩

@[simp]
theorem bracket_a (X Y : DeformedHeisenbergLieAlgebra θ) : ⁅X, Y⁆.a = 0 := by rfl

@[simp]
theorem bracket_b (X Y : DeformedHeisenbergLieAlgebra θ) : ⁅X, Y⁆.b = 0 := by rfl

@[simp]
theorem bracket_c (X Y : DeformedHeisenbergLieAlgebra θ) :
    ⁅X, Y⁆.c = ⟪X.b, Y.a⟫_ℝ - ⟪Y.b, X.a⟫_ℝ := by rfl

@[simp]
theorem bracket_d (X Y : DeformedHeisenbergLieAlgebra θ) :
    ⁅X, Y⁆.d = skewThetaPairing θ X.b Y.b := by rfl

/-- When `θᵀ = -θ`, the fourth component of `⁅X, Y⁆` equals `∑_{i,j} θ_{ij} X.b_i Y.b_j`. -/
theorem bracket_d_of_transpose_eq_neg (hθ : θᵀ = -θ) (X Y : DeformedHeisenbergLieAlgebra θ) :
    ⁅X, Y⁆.d = ⟪X.b, thetaShift θ Y.b⟫_ℝ :=
  skewThetaPairing_eq_inner hθ X.b Y.b

/-- Real Lie ring structure on `DeformedHeisenbergLieAlgebra θ`. -/
noncomputable instance instLieRing : LieRing (DeformedHeisenbergLieAlgebra θ) where
  add_lie X Y Z := by
    apply DeformedHeisenbergLieAlgebra.ext
    · simp
    · simp
    · simp only [bracket_c, add_c, add_a, add_b, inner_add_left, inner_add_right]
      ring
    · simp only [bracket_d, add_d, add_b, skewThetaPairing_add_left]
  lie_add X Y Z := by
    apply DeformedHeisenbergLieAlgebra.ext
    · simp
    · simp
    · simp only [bracket_c, add_c, add_a, add_b, inner_add_left, inner_add_right]
      ring
    · simp only [bracket_d, add_d, add_b, skewThetaPairing_add_right]
  lie_self X := by
    apply DeformedHeisenbergLieAlgebra.ext <;> simp
  leibniz_lie X Y Z := by
    apply DeformedHeisenbergLieAlgebra.ext <;> simp

/-- Real Lie algebra structure on `DeformedHeisenbergLieAlgebra θ`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℝ (DeformedHeisenbergLieAlgebra θ) where
  lie_smul r X Y := by
    apply DeformedHeisenbergLieAlgebra.ext
    · simp
    · simp
    · simp only [bracket_c, smul_c, smul_a, smul_b, real_inner_smul_left, real_inner_smul_right]
      ring
    · simp only [bracket_d, smul_d, smul_b, skewThetaPairing_smul_right]

end DeformedHeisenbergLieAlgebra

/-! ### Deformed two-dimensional Heisenberg group `H²_θ` -/

/-- Elements `(a, b, c, d)` of the six-dimensional deformed Heisenberg group `H²_θ` (Eq. (18)),
integrating `DeformedHeisenbergLieAlgebra θ` via Baker–Campbell–Hausdorff multiplication. -/
@[ext]
structure DeformedHeisenbergGroup (θ : Matrix (Fin 2) (Fin 2) ℝ) where
  /-- Configuration-translation parameter `a^i ∈ ℝ²`. -/
  a : ConfigPlane
  /-- Momentum-shift / Bopp-modulation parameter `b_i ∈ ℝ²`. -/
  b : ConfigPlane
  /-- First central parameter `c ∈ ℝ`. -/
  c : ℝ
  /-- Second central parameter `d ∈ ℝ`. -/
  d : ℝ

namespace DeformedHeisenbergGroup

variable {θ : Matrix (Fin 2) (Fin 2) ℝ}

/-- Bijection between `DeformedHeisenbergGroup θ` and `ConfigPlane × ConfigPlane × ℝ × ℝ`. -/
def equivProd (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    DeformedHeisenbergGroup θ ≃ ConfigPlane × ConfigPlane × ℝ × ℝ where
  toFun g := (g.a, g.b, g.c, g.d)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

@[simp]
theorem equivProd_apply (g : DeformedHeisenbergGroup θ) :
    equivProd θ g = (g.a, g.b, g.c, g.d) := by
  rfl

@[simp]
theorem equivProd_symm_apply (p : ConfigPlane × ConfigPlane × ℝ × ℝ) :
    (equivProd θ).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  rfl

noncomputable instance instOne : One (DeformedHeisenbergGroup θ) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Group multiplication on `DeformedHeisenbergGroup θ` (Eq. (18) with `θ`-contracted fourth
cocycle). -/
noncomputable instance instMul : Mul (DeformedHeisenbergGroup θ) where
  mul g h :=
    ⟨g.a + h.a,
     g.b + h.b,
     g.c + h.c + (1 / 2 : ℝ) * (⟪g.b, h.a⟫_ℝ - ⟪h.b, g.a⟫_ℝ),
     g.d + h.d + (1 / 2 : ℝ) * skewThetaPairing θ g.b h.b⟩

noncomputable instance instInv : Inv (DeformedHeisenbergGroup θ) where
  inv g := ⟨-g.a, -g.b, -g.c, -g.d⟩

@[simp] theorem one_a : (1 : DeformedHeisenbergGroup θ).a = 0 := by rfl
@[simp] theorem one_b : (1 : DeformedHeisenbergGroup θ).b = 0 := by rfl
@[simp] theorem one_c : (1 : DeformedHeisenbergGroup θ).c = 0 := by rfl
@[simp] theorem one_d : (1 : DeformedHeisenbergGroup θ).d = 0 := by rfl

@[simp] theorem mul_a (g h : DeformedHeisenbergGroup θ) : (g * h).a = g.a + h.a := by rfl
@[simp] theorem mul_b (g h : DeformedHeisenbergGroup θ) : (g * h).b = g.b + h.b := by rfl
@[simp] theorem mul_c (g h : DeformedHeisenbergGroup θ) :
    (g * h).c = g.c + h.c + (1 / 2 : ℝ) * (⟪g.b, h.a⟫_ℝ - ⟪h.b, g.a⟫_ℝ) := by rfl
@[simp] theorem mul_d (g h : DeformedHeisenbergGroup θ) :
    (g * h).d = g.d + h.d + (1 / 2 : ℝ) * skewThetaPairing θ g.b h.b := by rfl

@[simp] theorem inv_a (g : DeformedHeisenbergGroup θ) : g⁻¹.a = -g.a := by rfl
@[simp] theorem inv_b (g : DeformedHeisenbergGroup θ) : g⁻¹.b = -g.b := by rfl
@[simp] theorem inv_c (g : DeformedHeisenbergGroup θ) : g⁻¹.c = -g.c := by rfl
@[simp] theorem inv_d (g : DeformedHeisenbergGroup θ) : g⁻¹.d = -g.d := by rfl

/-- When `θᵀ = -θ`, the fourth component of `g * h` equals
`g.d + h.d + (1/2) * ∑_{i,j} θ_{ij} g.b_i h.b_j`. -/
theorem mul_d_of_transpose_eq_neg (hθ : θᵀ = -θ) (g h : DeformedHeisenbergGroup θ) :
    (g * h).d = g.d + h.d + (1 / 2 : ℝ) * ⟪g.b, thetaShift θ h.b⟫_ℝ := by
  rw [mul_d, skewThetaPairing_eq_inner hθ]

/-- Group structure on `DeformedHeisenbergGroup θ`. -/
noncomputable instance instGroup : Group (DeformedHeisenbergGroup θ) where
  mul_assoc g h k := by
    apply DeformedHeisenbergGroup.ext
    · exact add_assoc g.a h.a k.a
    · exact add_assoc g.b h.b k.b
    · simp only [mul_c, mul_a, mul_b, inner_add_left, inner_add_right]
      ring
    · simp only [mul_d, mul_b, skewThetaPairing_add_left, skewThetaPairing_add_right]
      ring
  one_mul g := by
    apply DeformedHeisenbergGroup.ext <;> simp
  mul_one g := by
    apply DeformedHeisenbergGroup.ext <;> simp
  inv_mul_cancel g := by
    apply DeformedHeisenbergGroup.ext <;> simp [skewThetaPairing]

/-- Group commutator `⁅g, h⁆ = g * h * g⁻¹ * h⁻¹` in `DeformedHeisenbergGroup θ` matches the Lie
bracket of `DeformedHeisenbergLieAlgebra θ`. -/
theorem commutatorElement_eq (g h : DeformedHeisenbergGroup θ) :
    ⁅g, h⁆ = ⟨0, 0, ⟪g.b, h.a⟫_ℝ - ⟪h.b, g.a⟫_ℝ, skewThetaPairing θ g.b h.b⟩ := by
  rw [commutatorElement_def]
  apply DeformedHeisenbergGroup.ext
  · simp [add_assoc]
  · simp [add_assoc]
  · simp only [mul_c, mul_a, mul_b, inv_a, inv_b, inv_c, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right]
    ring
  · simp only [mul_d, mul_b, inv_b, inv_d, skewThetaPairing, map_add, map_neg, inner_add_left,
      inner_add_right, inner_neg_left, inner_neg_right]
    ring

end DeformedHeisenbergGroup

/-- The Baker–Campbell–Hausdorff exponential map from `DeformedHeisenbergLieAlgebra θ` onto
`DeformedHeisenbergGroup θ`. -/
def expMap {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    DeformedHeisenbergGroup θ :=
  ⟨X.a, X.b, X.c, X.d⟩

/-- Unfolded definition of `expMap`. -/
theorem expMap_def {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    expMap X = ⟨X.a, X.b, X.c, X.d⟩ := by
  rfl

@[simp] theorem expMap_a {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    (expMap X).a = X.a := by rfl
@[simp] theorem expMap_b {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    (expMap X).b = X.b := by rfl
@[simp] theorem expMap_c {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    (expMap X).c = X.c := by rfl
@[simp] theorem expMap_d {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    (expMap X).d = X.d := by rfl

@[simp]
theorem expMap_zero (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    expMap (0 : DeformedHeisenbergLieAlgebra θ) = 1 := by
  rfl

@[simp]
theorem expMap_neg {θ : Matrix (Fin 2) (Fin 2) ℝ} (X : DeformedHeisenbergLieAlgebra θ) :
    expMap (-X) = (expMap X)⁻¹ := by
  rfl

/-- Exact Baker–Campbell–Hausdorff identity `exp(X) * exp(Y) = exp(X + Y + (1/2) ⁅X, Y⁆)` on
`DeformedHeisenbergLieAlgebra θ`. -/
theorem expMap_mul {θ : Matrix (Fin 2) (Fin 2) ℝ} (X Y : DeformedHeisenbergLieAlgebra θ) :
    expMap X * expMap Y = expMap (X + Y + (1 / 2 : ℝ) • ⁅X, Y⁆) := by
  apply DeformedHeisenbergGroup.ext <;> simp

/-- Along any single Lie algebra generator `X`, `t ↦ expMap (t • X)` is a one-parameter subgroup of
`DeformedHeisenbergGroup θ`. -/
theorem expMap_smul_add {θ : Matrix (Fin 2) (Fin 2) ℝ} (s t : ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) :
    expMap ((s + t) • X) = expMap (s • X) * expMap (t • X) := by
  rw [expMap_mul]
  congr 1
  apply DeformedHeisenbergLieAlgebra.ext
  · simp [add_smul]
  · simp [add_smul]
  · simp only [DeformedHeisenbergLieAlgebra.smul_c, DeformedHeisenbergLieAlgebra.add_c,
      DeformedHeisenbergLieAlgebra.bracket_c, DeformedHeisenbergLieAlgebra.smul_a,
      DeformedHeisenbergLieAlgebra.smul_b, real_inner_smul_left, real_inner_smul_right]
    ring
  · simp only [DeformedHeisenbergLieAlgebra.smul_d, DeformedHeisenbergLieAlgebra.add_d,
      DeformedHeisenbergLieAlgebra.bracket_d, DeformedHeisenbergLieAlgebra.smul_b,
      skewThetaPairing_smul_left, skewThetaPairing_smul_right, skewThetaPairing_self]
    ring

end Papers.arxiv_1802_02330
