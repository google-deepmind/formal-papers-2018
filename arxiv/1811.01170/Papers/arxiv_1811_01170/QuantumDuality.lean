module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.LocallyConvex.Bipolar

import Mathlib.Analysis.Matrix.PosDef

/-!
# Quantum Duality Pairings and Quantum Sets (Section 2.1)

Formalization of the matrix pairing `⟪v, w⟫`, scalar matrix pairing `⟨v, w⟩`, Euclidean norm
bounds, quantum sets `QuantumSet`, matrix additivity, absolute matrix convexity, and absolute
matrix polars from Section 2.1 (`\label{subsecDD}`) of Anar Dosi's paper *Separable morphisms
of operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».matrixPairingProd`, `Papers.«arxiv-1811.01170».matrixPairing`,
  `Papers.«arxiv-1811.01170».scalarMatrixPairing`: matrix pairing `⟪v, w⟫` and scalar pairing
  `⟨v, w⟩ = ∑ i j, B (v i j) (w i j)` on matrix spaces, with bimodule, quadratic-form,
  positivity, and Kronecker norm identities.
* `Papers.«arxiv-1811.01170».QuantumSet`: collection of subsets `B n ⊆ Matrix (Fin n) (Fin n) V`
  for all `n : ℕ`, with set-theoretic and algebraic operations (`⊆q`, `∩q`, `∪q`, `+q`, `-q`, `•q`,
  `star`, `map`, `hermitian`, `unitSet`), `IsMatrixAdditive`, `IsAbsMatrixConvex`,
  `closedAbsMatrixConvexHull`, and `absMatrixPolar`.

## Source correspondence

* `main.tex`, Section 2.1 (lines 256–380).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Matrix and Scalar Pairings, Conjugate Transposition, and Kronecker Formulae -/

section MatrixPairings

/-- Reindexed matrix pairing `⟪v, w⟫ : Matrix (Fin m × Fin n) (Fin p × Fin q) ℂ` sending
`v : Matrix (Fin m) (Fin p) V` and `w : Matrix (Fin n) (Fin q) W` to `[B (v i j) (w s t)]`. -/
def matrixPairingProd {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W) :
    Matrix (Fin m × Fin n) (Fin p × Fin q) ℂ :=
  Matrix.of fun (i : Fin m × Fin n) (j : Fin p × Fin q) ↦ B (v i.1 j.1) (w i.2 j.2)

/-- Flat-index matrix pairing `⟪v, w⟫ : Matrix (Fin (m * n)) (Fin (p * q)) ℂ` via
`finProdFinEquiv`. -/
def matrixPairing {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W) :
    Matrix (Fin (m * n)) (Fin (p * q)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (matrixPairingProd B v w)

@[simp, grind =]
theorem matrixPairingProd_apply {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W)
    (i : Fin m) (s : Fin n) (j : Fin p) (t : Fin q) :
    matrixPairingProd B v w (i, s) (j, t) = B (v i j) (w s t) := rfl

theorem matrixPairing_apply {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W)
    (i : Fin (m * n)) (j : Fin (p * q)) :
    matrixPairing B v w i j =
      B (v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
        (w (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) := by
  simp [matrixPairing]

@[simp, grind =]
theorem matrixPairing_finProdFinEquiv {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W)
    (i : Fin m) (s : Fin n) (j : Fin p) (t : Fin q) :
    matrixPairing B v w (finProdFinEquiv (i, s)) (finProdFinEquiv (j, t)) =
      B (v i j) (w s t) := by
  simp [matrixPairing]

/-- Scalar pairing `⟨v, w⟩ = ∑_{i,j} B (v i j) (w i j)` on same-size matrix spaces
`Matrix (Fin m) (Fin n) V` and `Matrix (Fin m) (Fin n) W`. -/
def scalarMatrixPairing {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (m n : ℕ) :
    Matrix (Fin m) (Fin n) V →ₗ[ℂ] Matrix (Fin m) (Fin n) W →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := fun w ↦ ∑ i : Fin m, ∑ j : Fin n, B (v i j) (w i j)
      map_add' := fun w₁ w₂ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp [map_smul, Finset.mul_sum, smul_eq_mul] }
  map_add' v₁ v₂ := by ext w; simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by ext w; simp [map_smul, Finset.mul_sum, smul_eq_mul]

@[simp, grind =]
theorem scalarMatrixPairing_apply {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m n : ℕ}
    (v : Matrix (Fin m) (Fin n) V) (w : Matrix (Fin m) (Fin n) W) :
    scalarMatrixPairing B m n v w = ∑ i : Fin m, ∑ j : Fin n, B (v i j) (w i j) := rfl

/-- On `V = W = ℂ` with the multiplication pairing, `scalarMatrixPairing` equals
`trace (a * bᵀ)`. -/
theorem scalarMatrixPairing_self_eq_trace_mul_transpose {m n : ℕ}
    (a b : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatrixPairing (LinearMap.mul ℂ ℂ) m n a b = (a * bᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- Bimodule equivariance of `matrixPairingProd` in the left argument:
`⟪α v β, w⟫ = (α ⊗ I_n) * ⟪v, w⟫ * (β ⊗ I_q)`. -/
theorem matrixPairingProd_opBimodule_left {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {m' m p p' n q : ℕ} (α : Matrix (Fin m') (Fin m) ℂ)
    (v : Matrix (Fin m) (Fin p) V) (β : Matrix (Fin p) (Fin p') ℂ)
    (w : Matrix (Fin n) (Fin q) W) :
    matrixPairingProd B (Matrix.opBimodule α v β) w =
      Matrix.kroneckerMap (· * ·) α (1 : Matrix (Fin n) (Fin n) ℂ) *
        matrixPairingProd B v w *
        Matrix.kroneckerMap (· * ·) β (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext ⟨i', s⟩ ⟨j', t⟩
  simp only [matrixPairingProd_apply, Matrix.opBimodule_apply, map_sum,
    map_smul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  symm
  calc ∑ x : Fin p, ∑ y : Fin q,
        (∑ k : Fin m, ∑ l : Fin n,
          α i' k * (if s = l then (1 : ℂ) else 0) * B (v k x) (w l y)) *
        (β x j' * (if y = t then (1 : ℂ) else 0))
      = ∑ x : Fin p,
          (∑ k : Fin m,
            α i' k * (if s = s then (1 : ℂ) else 0) * B (v k x) (w s t)) *
          (β x j' * (if t = t then (1 : ℂ) else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single t (fun y _ hy ↦ by simp [hy])
          (fun h ↦ False.elim (h (Finset.mem_univ t)))]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_eq_single s (fun l _ hl ↦ by simp [hl.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ s)))
    _ = ∑ k : Fin m, ∑ x : Fin p, (α i' k * β x j') * B (v k x) (w s t) := by
        simp only [↓reduceIte, mul_one, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = (∑ k : Fin m, ∑ x : Fin p, (α i' k * β x j') • B (v k x)) (w s t) := by
        simp [LinearMap.sum_apply, LinearMap.smul_apply]

/-- Bimodule equivariance of `matrixPairingProd` in the right argument:
`⟪v, α w β⟫ = (I_m ⊗ α) * ⟪v, w⟫ * (I_p ⊗ β)`. -/
theorem matrixPairingProd_opBimodule_right {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {m p n' n q q' : ℕ} (v : Matrix (Fin m) (Fin p) V)
    (α : Matrix (Fin n') (Fin n) ℂ) (w : Matrix (Fin n) (Fin q) W)
    (β : Matrix (Fin q) (Fin q') ℂ) :
    matrixPairingProd B v (Matrix.opBimodule α w β) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) α *
        matrixPairingProd B v w *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin p) (Fin p) ℂ) β := by
  ext ⟨i, s'⟩ ⟨j, t'⟩
  simp only [matrixPairingProd_apply, Matrix.opBimodule_apply, map_sum,
    map_smul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  symm
  calc ∑ x : Fin p, ∑ y : Fin q,
        (∑ k : Fin m, ∑ l : Fin n,
          (if i = k then (1 : ℂ) else 0) * α s' l * B (v k x) (w l y)) *
        ((if x = j then (1 : ℂ) else 0) * β y t')
      = ∑ y : Fin q,
          (∑ l : Fin n,
            (if i = i then (1 : ℂ) else 0) * α s' l * B (v i j) (w l y)) *
          ((if j = j then (1 : ℂ) else 0) * β y t') := by
        rw [Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ j)))]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1
        exact Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [hk.symm]) (fun h ↦ False.elim (h (Finset.mem_univ i)))
    _ = ∑ l : Fin n, ∑ y : Fin q, (α s' l * β y t') * B (v i j) (w l y) := by
        simp only [↓reduceIte, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring

/-- Quadratic-form relation between `matrixPairingProd B v w` and `scalarMatrixPairing`. -/
theorem dotProduct_matrixPairingProd_mulVec {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m n : ℕ}
    (v : Matrix (Fin m) (Fin m) V) (w : Matrix (Fin n) (Fin n) W)
    (ξ : Fin m × Fin n → ℂ) :
    star ξ ⬝ᵥ (matrixPairingProd B v w *ᵥ ξ) =
      scalarMatrixPairing B n n
        (Matrix.opBimodule (Matrix.of fun s i ↦ star (ξ (i, s))) v
          (Matrix.of fun k t ↦ ξ (k, t))) w := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, matrixPairingProd_apply,
    scalarMatrixPairing_apply, Matrix.opBimodule_apply, Matrix.of_apply, map_sum, map_smul,
    smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type]
  calc ∑ i : Fin m, ∑ s : Fin n,
        (starRingEnd ℂ) (ξ (i, s)) * ∑ k : Fin m, ∑ t : Fin n, B (v i k) (w s t) * ξ (k, t)
      = ∑ i : Fin m, ∑ s : Fin n, ∑ k : Fin m, ∑ t : Fin n,
          (starRingEnd ℂ) (ξ (i, s)) * (B (v i k) (w s t) * ξ (k, t)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum ..
    _ = ∑ s : Fin n, ∑ t : Fin n, ∑ i : Fin m, ∑ k : Fin m,
          (starRingEnd ℂ) (ξ (i, s)) * ξ (k, t) * B (v i k) (w s t) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc ∑ i : Fin m, ∑ k : Fin m, ∑ t : Fin n,
              (starRingEnd ℂ) (ξ (i, s)) * (B (v i k) (w s t) * ξ (k, t))
            = ∑ i : Fin m, ∑ t : Fin n, ∑ k : Fin m,
                (starRingEnd ℂ) (ξ (i, s)) * (B (v i k) (w s t) * ξ (k, t)) :=
              Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          _ = ∑ t : Fin n, ∑ i : Fin m, ∑ k : Fin m,
                (starRingEnd ℂ) (ξ (i, s)) * (B (v i k) (w s t) * ξ (k, t)) :=
              Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          _ = ∑ t : Fin n, ∑ i : Fin m, ∑ k : Fin m,
                (starRingEnd ℂ) (ξ (i, s)) * ξ (k, t) * B (v i k) (w s t) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Same quadratic-form identity in the `a^* v a` direction for `a : Matrix (Fin m) (Fin n) ℂ`
(acting on `v : M_m(V)` to produce `M_n(V)`). -/
theorem scalarMatrixPairing_opBimodule_conjTranspose {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m n : ℕ}
    (a : Matrix (Fin m) (Fin n) ℂ) (v : Matrix (Fin m) (Fin m) V)
    (w : Matrix (Fin n) (Fin n) W) :
    scalarMatrixPairing B n n (Matrix.opBimodule aᴴ v a) w =
      star (fun p : Fin m × Fin n ↦ a p.1 p.2) ⬝ᵥ
        (matrixPairingProd B v w *ᵥ (fun p : Fin m × Fin n ↦ a p.1 p.2)) := by
  simpa using (dotProduct_matrixPairingProd_mulVec B v w (fun p : Fin m × Fin n ↦ a p.1 p.2)).symm

/-- Reindexing preserves `Matrix.l2OpNorm` (for `Fin (m * n)` and `Fin m × Fin n`). -/
theorem l2OpNorm_matrixPairing_eq {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W) :
    Matrix.l2OpNorm (matrixPairing B v w) = Matrix.l2OpNorm (matrixPairingProd B v w) := by
  simp [matrixPairing]

/-- Matrix pairing norm `‖⟪v, w⟫‖` characterized via Euclidean bilinear forms. -/
theorem l2OpNorm_matrixPairingProd_le_iff {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m p n q : ℕ}
    (v : Matrix (Fin m) (Fin p) V) (w : Matrix (Fin n) (Fin q) W) {C : ℝ} (hC : 0 ≤ C) :
    Matrix.l2OpNorm (matrixPairingProd B v w) ≤ C ↔
      ∀ (ξ : EuclideanSpace ℂ (Fin p × Fin q)) (η : EuclideanSpace ℂ (Fin m × Fin n)),
        ‖ξ‖ ≤ 1 → ‖η‖ ≤ 1 →
        ‖∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin p, ∑ t : Fin q,
          star (η (i, s)) * B (v i j) (w s t) * ξ (j, t)‖ ≤ C := by
  rw [Matrix.l2OpNorm_def]
  set T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin m × Fin n) (n := Fin p × Fin q)).trans
    LinearMap.toContinuousLinearMap (matrixPairingProd B v w)
  have hform : ∀ (ξ : EuclideanSpace ℂ (Fin p × Fin q)) (η : EuclideanSpace ℂ (Fin m × Fin n)),
      inner ℂ η (T ξ) = ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin p, ∑ t : Fin q,
        star (η (i, s)) * B (v i j) (w s t) * ξ (j, t) := by
    intro ξ η
    have hT : ∀ p' : Fin m × Fin n,
        (T ξ).ofLp p' = (matrixPairingProd B v w *ᵥ ξ.ofLp) p' := fun _ ↦ rfl
    rw [PiLp.inner_apply]
    simp only [hT, Matrix.mulVec, dotProduct, matrixPairingProd_apply,
      Fintype.sum_prod_type, RCLike.inner_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  constructor
  · intro hT ξ η hξ hη
    rw [← hform]
    calc ‖inner ℂ η (T ξ)‖ ≤ ‖η‖ * ‖T ξ‖ := norm_inner_le_norm η (T ξ)
      _ ≤ 1 * (‖T‖ * ‖ξ‖) := mul_le_mul hη (T.le_opNorm ξ) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (C * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hT hξ (norm_nonneg _) hC) zero_le_one
      _ = C := by ring
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound T hC fun ξ ↦ ?_
    by_cases hTξ : T ξ = 0
    · rw [hTξ, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
    · by_cases hξ0 : ξ = 0
      · subst hξ0; simp
      · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        let ξ' : EuclideanSpace ℂ (Fin p × Fin q) := (‖ξ‖⁻¹ : ℂ) • ξ
        let η : EuclideanSpace ℂ (Fin m × Fin n) := (‖T ξ‖⁻¹ : ℂ) • T ξ
        have hξ' : ‖ξ'‖ = 1 := by
          simp [ξ', norm_smul, inv_mul_cancel₀ hξ_pos.ne']
        have hTξ_pos : 0 < ‖T ξ‖ := norm_pos_iff.mpr hTξ
        have hη : ‖η‖ = 1 := by
          simp [η, norm_smul, inv_mul_cancel₀ hTξ_pos.ne']
        have hbound := h ξ' η hξ'.le hη.le
        rw [← hform] at hbound
        have hval : ‖inner ℂ η (T ξ')‖ = ‖T ξ‖ / ‖ξ‖ := by
          simp only [η, ξ', map_smul, inner_smul_left, inner_smul_right,
            inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_inv,
            RCLike.norm_conj, Complex.norm_real, norm_norm]
          rw [RCLike.norm_ofReal, abs_of_pos hTξ_pos]
          field_simp [hTξ_pos.ne', hξ_pos.ne']
        rw [hval] at hbound
        exact (div_le_iff₀ hξ_pos).mp hbound

/-- Euclidean operator norm bound for `I_k ⊗ α`. -/
lemma l2OpNorm_one_kronecker_le {k m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) α) ≤
      Matrix.l2OpNorm α := by
  rw [Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
  set Tα := Matrix.toEuclideanRectCLM α
  set T := Matrix.toEuclideanRectCLM
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) α)
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg Tα) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Tα) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let ξi : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun t ↦ ξ.ofLp (i, t)
  have hTξ : ∑ s : Fin m, ‖(T ξ).ofLp (i, s)‖ ^ 2 = ‖Tα ξi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hval : (T ξ).ofLp (i, s) = (Tα ξi).ofLp s := by
      change (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) α *ᵥ ξ.ofLp) (i, s) =
        (α *ᵥ ξi.ofLp) s
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ξi, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun t _ ↦ by
        simp [hi'.symm]) (fun h ↦ False.elim (h (Finset.mem_univ i)))]
      simp only [↓reduceIte, one_mul]
    rw [hval]
  have hξi : ‖ξi‖ ^ 2 = ∑ t : Fin n, ‖ξ.ofLp (i, t)‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq ξi
  rw [hTξ, ← hξi, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Tα) (norm_nonneg _))).mpr
    (Tα.le_opNorm ξi)

/-- Euclidean operator norm bound for `α ⊗ I_k`. -/
lemma l2OpNorm_kronecker_one_le {k m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm (Matrix.kroneckerMap (· * ·) α (1 : Matrix (Fin k) (Fin k) ℂ)) ≤
      Matrix.l2OpNorm α := by
  let eL : Fin m × Fin k ≃ Fin k × Fin m := Equiv.prodComm _ _
  let eR : Fin n × Fin k ≃ Fin k × Fin n := Equiv.prodComm _ _
  have hre : Matrix.kroneckerMap (· * ·) α (1 : Matrix (Fin k) (Fin k) ℂ) =
      Matrix.reindex eL.symm eR.symm
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) α) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp [Matrix.kroneckerMap_apply, eL, eR, mul_comm]
  rw [hre, Matrix.l2OpNorm_reindex]
  exact l2OpNorm_one_kronecker_le α

/-- Positivity of `matrixPairingProd B v w` as a quadratic form: for `v : M_m(V)` and `w : M_n(W)`,
`0 ≤ matrixPairingProd B v w` iff `0 ≤ scalarMatrixPairing B n n (aᴴ v a) w` for all `a : M_{m,n}`
(and symmetrically for `m = n` or rectangular `a : Matrix (Fin m) (Fin n) ℂ`). -/
theorem matrixPairingProd_nonneg_iff {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m n : ℕ}
    (v : Matrix (Fin m) (Fin m) V) (w : Matrix (Fin n) (Fin n) W) :
    0 ≤ matrixPairingProd B v w ↔
      (matrixPairingProd B v w).IsHermitian ∧
      ∀ a : Matrix (Fin m) (Fin n) ℂ,
        0 ≤ scalarMatrixPairing B n n (Matrix.opBimodule aᴴ v a) w := by
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨hherm, hquad⟩
    refine ⟨hherm, fun a ↦ ?_⟩
    rw [scalarMatrixPairing_opBimodule_conjTranspose]
    exact hquad _
  · intro ⟨hherm, ha⟩
    refine ⟨hherm, fun ξ ↦ ?_⟩
    let a : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i s ↦ ξ (i, s)
    have hξ : ξ = fun p : Fin m × Fin n ↦ a p.1 p.2 := by ext ⟨i, s⟩; rfl
    rw [hξ, ← scalarMatrixPairing_opBimodule_conjTranspose]
    exact ha a

end MatrixPairings

/-! ### 2. Quantum Sets, Algebraic Operations, and Quantum Topologies -/

section QuantumSets

variable {V W : Type*}

/-- A quantum set on a complex vector space `V` is a collection `(B n)_{n : ℕ}` of subsets
`B n ⊆ Matrix (Fin n) (Fin n) V`. -/
def QuantumSet (V : Type*) : Type _ :=
  ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) V)

namespace QuantumSet

/-- Underlying level-`n` subset of a quantum set. -/
instance instCoeFunQuantumSet :
    CoeFun (QuantumSet V) (fun _ ↦ ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) V)) :=
  ⟨fun B ↦ B⟩

@[ext]
theorem ext {B C : QuantumSet V} (h : ∀ n, B n = C n) : B = C :=
  funext h

/-- Levelwise inclusion of quantum sets (`B ⊆q C` iff `B n ⊆ C n` for all `n`). -/
def Subset (B C : QuantumSet V) : Prop :=
  ∀ n : ℕ, B n ⊆ C n

/-- Levelwise inclusion of quantum sets (`B ⊆q C`). -/
scoped[Papers.arxiv_1811_01170] infixl:50 " ⊆q " =>
  Papers.arxiv_1811_01170.QuantumSet.Subset

theorem subset_def {B C : QuantumSet V} : (B ⊆q C) ↔ ∀ n : ℕ, B n ⊆ C n :=
  Iff.rfl

theorem subset_refl (B : QuantumSet V) : B ⊆q B := fun _ _ hx ↦ hx

theorem subset_trans {B C D : QuantumSet V} (h₁ : B ⊆q C) (h₂ : C ⊆q D) : B ⊆q D :=
  fun n ↦ (h₁ n).trans (h₂ n)

theorem subset_antisymm {B C : QuantumSet V} (h₁ : B ⊆q C) (h₂ : C ⊆q B) : B = C :=
  ext fun n ↦ (h₁ n).antisymm (h₂ n)

/-- Levelwise intersection of quantum sets. -/
def inter (B C : QuantumSet V) : QuantumSet V := fun n ↦ B n ∩ C n

/-- Notation for levelwise intersection of quantum sets (`B ∩q C`). -/
scoped[Papers.arxiv_1811_01170] infixl:70 " ∩q " =>
  Papers.arxiv_1811_01170.QuantumSet.inter

/-- Levelwise union of quantum sets. -/
def union (B C : QuantumSet V) : QuantumSet V := fun n ↦ B n ∪ C n

/-- Notation for levelwise union of quantum sets (`B ∪q C`). -/
scoped[Papers.arxiv_1811_01170] infixl:65 " ∪q " =>
  Papers.arxiv_1811_01170.QuantumSet.union

/-- Levelwise indexed intersection of quantum sets. -/
def iInter {ι : Type*} (f : ι → QuantumSet V) : QuantumSet V := fun n ↦ ⋂ i, f i n

/-- Levelwise indexed union of quantum sets. -/
def iUnion {ι : Type*} (f : ι → QuantumSet V) : QuantumSet V := fun n ↦ ⋃ i, f i n

/-- Levelwise empty quantum set. -/
def empty : QuantumSet V := fun _ ↦ ∅

/-- Levelwise universal quantum set. -/
def univ : QuantumSet V := fun _ ↦ Set.univ

/-- The zero quantum set `{0}` at each matrix level. -/
def zero [Zero V] : QuantumSet V := fun _ ↦ {(0 : Matrix _ _ V)}

/-- Levelwise Minkowski sum of quantum sets. -/
def add [Add V] (B C : QuantumSet V) : QuantumSet V :=
  fun n ↦ {z | ∃ x ∈ B n, ∃ y ∈ C n, z = x + y}

/-- Notation for levelwise Minkowski sum of quantum sets (`B +q C`). -/
scoped[Papers.arxiv_1811_01170] infixl:65 " +q " =>
  Papers.arxiv_1811_01170.QuantumSet.add

/-- Levelwise negation of a quantum set. -/
def neg [Neg V] (B : QuantumSet V) : QuantumSet V :=
  fun n ↦ {z | -z ∈ B n}

/-- Notation for levelwise negation of a quantum set (`-q B`). -/
scoped[Papers.arxiv_1811_01170] prefix:75 "-q " =>
  Papers.arxiv_1811_01170.QuantumSet.neg

/-- Levelwise Minkowski difference of quantum sets. -/
def sub [Add V] [Neg V] (B C : QuantumSet V) : QuantumSet V :=
  B +q (-q C)

/-- Notation for levelwise Minkowski difference of quantum sets (`B -q C`). -/
scoped[Papers.arxiv_1811_01170] infixl:65 " -q " =>
  Papers.arxiv_1811_01170.QuantumSet.sub

/-- Levelwise scalar dilation `c • B` of a quantum set. -/
def smul {R : Type*} [SMul R V] (c : R) (B : QuantumSet V) : QuantumSet V :=
  fun n ↦ {z | ∃ x ∈ B n, z = c • x}

/-- Notation for levelwise scalar dilation of a quantum set (`c •q B`). -/
scoped[Papers.arxiv_1811_01170] infixl:70 " •q " =>
  Papers.arxiv_1811_01170.QuantumSet.smul

/-- Levelwise adjoint `B^*` of a quantum set on a star-module. -/
def star [Star V] (B : QuantumSet V) : QuantumSet V :=
  fun n ↦ {z | zᴴ ∈ B n}

/-- Entrywise image `φ^{(∞)}(B)` of a quantum set under a map `φ : V → W`. -/
def map (φ : V → W) (B : QuantumSet V) : QuantumSet W :=
  fun n ↦ (Matrix.map · φ) '' B n

/-- Levelwise Hermitian matrix ambient quantum set `M(X)_h`. -/
def hermitian (X : Type*) [Star X] : QuantumSet X :=
  fun n ↦ {x : Matrix (Fin n) (Fin n) X | xᴴ = x}

/-- Quantum set `({e^{⊕ n}})` generated by a unit element `e : X`. -/
def unitSet {X : Type*} [Zero X] (e : X) : QuantumSet X :=
  fun n ↦ {Matrix.diagonal fun (_ : Fin n) ↦ e}

/-- A quantum set `B` is matrix-additive (closed under block-diagonal direct sums). -/
def IsMatrixAdditive [Zero V] (B : QuantumSet V) : Prop :=
  ∀ {m n : ℕ} {x : Matrix (Fin m) (Fin m) V} {y : Matrix (Fin n) (Fin n) V},
    x ∈ B m → y ∈ B n → Matrix.finBlockDiag x y ∈ B (m + n)

/-- A quantum set `B` is absolutely matrix convex if it is matrix-additive and closed under
two-sided scalar matrix contractions `α · x · β` for `‖α‖ ≤ 1` and `‖β‖ ≤ 1`. -/
def IsAbsMatrixConvex [AddCommMonoid V] [Module ℂ V] (B : QuantumSet V) : Prop :=
  B.IsMatrixAdditive ∧
    ∀ {m n : ℕ} {α : Matrix (Fin n) (Fin m) ℂ} {x : Matrix (Fin m) (Fin m) V}
      {β : Matrix (Fin m) (Fin n) ℂ},
      Matrix.l2OpNorm α ≤ 1 → Matrix.l2OpNorm β ≤ 1 → x ∈ B m →
        Matrix.opBimodule α x β ∈ B n

/-- An absolutely matrix convex set contains `0` at level `n` whenever any level `m` is
nonempty (take `α = 0, β = 0`). -/
theorem IsAbsMatrixConvex.zero_mem [AddCommMonoid V] [Module ℂ V] {B : QuantumSet V}
    (hB : B.IsAbsMatrixConvex) (hne : ∃ m, (B m).Nonempty) (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) V) ∈ B n := by
  obtain ⟨m, x, hx⟩ := hne
  have h0 : Matrix.opBimodule (0 : Matrix (Fin n) (Fin m) ℂ) x (0 : Matrix (Fin m) (Fin n) ℂ) =
      (0 : Matrix (Fin n) (Fin n) V) := by simp
  rw [← h0]
  exact hB.2 (by simp) (by simp) hx

/-- An absolutely matrix convex set is levelwise balanced over `ℂ` and convex over `ℝ`. -/
theorem IsAbsMatrixConvex.absConvex [AddCommGroup V] [Module ℂ V] {B : QuantumSet V}
    (hB : B.IsAbsMatrixConvex) (n : ℕ) : AbsConvex ℂ (B n) := by
  refine ⟨fun c hc ↦ Set.smul_set_subset_iff.mpr fun x hx ↦ ?_,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  · have hα : Matrix.l2OpNorm (c • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ 1 := by
      rw [Matrix.l2OpNorm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg c) Matrix.l2OpNorm_one_le).trans hc
    have heq : c • x = Matrix.opBimodule (c • (1 : Matrix (Fin n) (Fin n) ℂ)) x 1 := by
      rw [Matrix.opBimodule_smul_left, Matrix.opBimodule_one_one]
    rw [heq]
    exact hB.2 hα Matrix.l2OpNorm_one_le hx
  · rw [Complex.le_def] at ha hb
    have ha_eq : (a.re : ℂ) = a := Complex.ext rfl (by simpa using ha.2)
    have hb_eq : (b.re : ℂ) = b := Complex.ext rfl (by simpa using hb.2)
    have hab_re : a.re + b.re = 1 := by simpa using congrArg Complex.re hab
    have hbd : Matrix.finBlockDiag x y ∈ B (n + n) := hB.1 hx hy
    let fA (i j₁ : Fin n) : ℂ := if i = j₁ then (Real.sqrt a.re : ℂ) else 0
    let fB (i j₂ : Fin n) : ℂ := if i = j₂ then (Real.sqrt b.re : ℂ) else 0
    let α : Matrix (Fin n) (Fin (n + n)) ℂ :=
      Matrix.of fun i j ↦ Fin.addCases (fA i) (fB i) j
    have hα_mul : α * αᴴ = 1 := by
      ext i₁ i₂
      simp only [α, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [Finset.sum_eq_single i₁ (fun j₁ _ hj ↦ by simp [fA, Ne.symm hj]) (by simp),
          Finset.sum_eq_single i₁ (fun j₂ _ hj ↦ by simp [fB, Ne.symm hj]) (by simp)]
        simp [fA, fB, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.1, Real.mul_self_sqrt hb.1,
          ← Complex.ofReal_add, hab_re]
      · have hL : ∑ j₁ : Fin n, fA i₁ j₁ * Star.star (fA i₂ j₁) = 0 :=
          Finset.sum_eq_zero fun j₁ _ ↦ by
            by_cases h : i₁ = j₁
            · subst h; simp [fA, Ne.symm hi]
            · simp [fA, h]
        have hR : ∑ j₂ : Fin n, fB i₁ j₂ * Star.star (fB i₂ j₂) = 0 :=
          Finset.sum_eq_zero fun j₂ _ ↦ by
            by_cases h : i₁ = j₂
            · subst h; simp [fB, Ne.symm hi]
            · simp [fB, h]
        rw [hL, hR, add_zero, Matrix.one_apply_ne hi]
    have hα_norm : Matrix.l2OpNorm α ≤ 1 := by
      have hαT : (αᴴ)ᴴ * αᴴ = 1 := by simp [hα_mul]
      rw [← Matrix.l2OpNorm_conjTranspose]
      exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hαT
    have hcomb : Matrix.opBimodule α (Matrix.finBlockDiag x y) αᴴ = a • x + b • y := by
      ext i j
      simp only [Matrix.opBimodule_apply, Matrix.add_apply, Matrix.smul_apply,
        α, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Fin.sum_univ_add]
      have hL_row : ∀ k : Fin n,
          (∑ l : Fin (n + n),
            (α i (Fin.castAdd n k) * Star.star (α j l)) •
              Matrix.finBlockDiag x y (Fin.castAdd n k) l) =
          ∑ l₁ : Fin n, (fA i k * Star.star (fA j l₁)) • x k l₁ := fun k ↦ by
        rw [Fin.sum_univ_add]
        have h1 : ∀ l₁ : Fin n,
            (α i (Fin.castAdd n k) * Star.star (α j (Fin.castAdd n l₁))) •
              Matrix.finBlockDiag x y (Fin.castAdd n k) (Fin.castAdd n l₁) =
            (fA i k * Star.star (fA j l₁)) • x k l₁ := fun l₁ ↦ by
          simp [α, Fin.addCases_left, Matrix.finBlockDiag_castAdd_castAdd]
        have h2 : ∀ l₂ : Fin n,
            (α i (Fin.castAdd n k) * Star.star (α j (Fin.natAdd n l₂))) •
              Matrix.finBlockDiag x y (Fin.castAdd n k) (Fin.natAdd n l₂) = 0 := fun l₂ ↦ by
          rw [Matrix.finBlockDiag_castAdd_natAdd, smul_zero]
        simp_rw [h1, h2, Finset.sum_const_zero, add_zero]
      have hR_row : ∀ k : Fin n,
          (∑ l : Fin (n + n),
            (α i (Fin.natAdd n k) * Star.star (α j l)) •
              Matrix.finBlockDiag x y (Fin.natAdd n k) l) =
          ∑ l₂ : Fin n, (fB i k * Star.star (fB j l₂)) • y k l₂ := fun k ↦ by
        rw [Fin.sum_univ_add]
        have h1 : ∀ l₁ : Fin n,
            (α i (Fin.natAdd n k) * Star.star (α j (Fin.castAdd n l₁))) •
              Matrix.finBlockDiag x y (Fin.natAdd n k) (Fin.castAdd n l₁) = 0 := fun l₁ ↦ by
          rw [Matrix.finBlockDiag_natAdd_castAdd, smul_zero]
        have h2 : ∀ l₂ : Fin n,
            (α i (Fin.natAdd n k) * Star.star (α j (Fin.natAdd n l₂))) •
              Matrix.finBlockDiag x y (Fin.natAdd n k) (Fin.natAdd n l₂) =
            (fB i k * Star.star (fB j l₂)) • y k l₂ := fun l₂ ↦ by
          rw [Matrix.finBlockDiag_natAdd_natAdd]
          simp only [α, Matrix.of_apply]
          rw [Fin.addCases_right, Fin.addCases_right]
        simp_rw [h1, h2, Finset.sum_const_zero, zero_add]
      have hL_sum :
          (∑ k : Fin n, ∑ l : Fin (n + n),
            (α i (Fin.castAdd n k) * Star.star (α j l)) •
              Matrix.finBlockDiag x y (Fin.castAdd n k) l) =
          ∑ k : Fin n, ∑ l₁ : Fin n, (fA i k * Star.star (fA j l₁)) • x k l₁ :=
        Finset.sum_congr rfl fun k _ ↦ hL_row k
      have hR_sum :
          (∑ k : Fin n, ∑ l : Fin (n + n),
            (α i (Fin.natAdd n k) * Star.star (α j l)) •
              Matrix.finBlockDiag x y (Fin.natAdd n k) l) =
          ∑ k : Fin n, ∑ l₂ : Fin n, (fB i k * Star.star (fB j l₂)) • y k l₂ :=
        Finset.sum_congr rfl fun k _ ↦ hR_row k
      change (∑ k : Fin n, ∑ l : Fin (n + n),
          (α i (Fin.castAdd n k) * Star.star (α j l)) •
            Matrix.finBlockDiag x y (Fin.castAdd n k) l) +
        (∑ k : Fin n, ∑ l : Fin (n + n),
          (α i (Fin.natAdd n k) * Star.star (α j l)) •
            Matrix.finBlockDiag x y (Fin.natAdd n k) l) = a • x i j + b • y i j
      rw [hL_sum, hR_sum]
      have hL : ∑ k : Fin n, ∑ l : Fin n, (fA i k * Star.star (fA j l)) • x k l =
          a • x i j := by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [fA, hk.symm]) (fun h ↦ False.elim (h (Finset.mem_univ i))),
          Finset.sum_eq_single j (fun l _ hl ↦ by simp [fA, hl.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ j)))]
        simp [fA, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.1, ha_eq]
      have hR : ∑ k : Fin n, ∑ l : Fin n, (fB i k * Star.star (fB j l)) • y k l =
          b • y i j := by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [fB, hk.symm]) (fun h ↦ False.elim (h (Finset.mem_univ i))),
          Finset.sum_eq_single j (fun l _ hl ↦ by simp [fB, hl.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ j)))]
        simp [fB, ← Complex.ofReal_mul, Real.mul_self_sqrt hb.1, hb_eq]
      rw [hL, hR]
    rw [← hcomb]
    exact hB.2 hα_norm (by simpa using hα_norm) hbd

/-- Levelwise closure of a quantum set in a topological vector space `(V, t)`, with respect to the
product topology on `Matrix (Fin n) (Fin n) V`. -/
def closure [TopologicalSpace V] (B : QuantumSet V) : QuantumSet V :=
  fun n ↦ _root_.closure (B n)

/-- A quantum set `B` is levelwise closed in `(V, t)` if `B n` is closed for every `n`. -/
def IsClosed [TopologicalSpace V] (B : QuantumSet V) : Prop :=
  ∀ n : ℕ, _root_.IsClosed (B n)

/-- A quantum set `B` is absorbent if every matrix `x : Matrix (Fin n) (Fin n) V` is absorbed
by `B n` under positive real scaling. -/
def IsAbsorbent [AddCommMonoid V] [Module ℂ V] (B : QuantumSet V) : Prop :=
  ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, r ≤ t →
    (t⁻¹ : ℂ) • x ∈ B n

/-- The closed absolutely matrix convex hull of a quantum set `B` in `(V, t)`: intersection of
all levelwise closed, absolutely matrix convex quantum sets containing `B`. -/
def closedAbsMatrixConvexHull [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
    (B : QuantumSet V) : QuantumSet V :=
  iInter fun (C : {C : QuantumSet V // C.IsClosed ∧ C.IsAbsMatrixConvex ∧ B ⊆q C}) ↦ C.1

theorem subset_closedAbsMatrixConvexHull [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
    (B : QuantumSet V) : B ⊆q B.closedAbsMatrixConvexHull :=
  fun _ _ hx ↦ Set.mem_iInter.mpr fun C ↦ C.2.2.2 _ hx

theorem isClosed_closedAbsMatrixConvexHull [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
    (B : QuantumSet V) : B.closedAbsMatrixConvexHull.IsClosed :=
  fun n ↦ _root_.isClosed_iInter fun C ↦ C.2.1 n

theorem isAbsMatrixConvex_closedAbsMatrixConvexHull [AddCommMonoid V] [Module ℂ V]
    [TopologicalSpace V] (B : QuantumSet V) : B.closedAbsMatrixConvexHull.IsAbsMatrixConvex := by
  refine ⟨fun hx hy ↦ Set.mem_iInter.mpr fun C ↦ C.2.2.1.1 (Set.mem_iInter.mp hx C)
      (Set.mem_iInter.mp hy C),
    fun hα hβ hx ↦ Set.mem_iInter.mpr fun C ↦ C.2.2.1.2 hα hβ (Set.mem_iInter.mp hx C)⟩

/-- Absolute matrix polar `B^{⊙}` in `M(W)` of a quantum set `B` in `M(V)` with respect to
a bilinear pairing `pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ`:
`w ∈ B^{⊙}_n` iff `‖⟪v, w⟫‖ ≤ 1` for all `m` and all `v ∈ B m`. -/
def absMatrixPolar [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (B : QuantumSet V) : QuantumSet W :=
  fun n ↦ {w : Matrix (Fin n) (Fin n) W |
    ∀ (m : ℕ), ∀ v ∈ B m, Matrix.l2OpNorm (matrixPairingProd pair v w) ≤ 1}

@[simp, grind =]
theorem mem_absMatrixPolar_iff [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (B : QuantumSet V) {n : ℕ} (w : Matrix (Fin n) (Fin n) W) :
    w ∈ absMatrixPolar pair B n ↔
      ∀ (m : ℕ), ∀ v ∈ B m, Matrix.l2OpNorm (matrixPairingProd pair v w) ≤ 1 :=
  Iff.rfl

/-- `B ⊆q C` implies `C^{⊙} ⊆q B^{⊙}`. -/
theorem absMatrixPolar_antitone [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {B C : QuantumSet V} (h : B ⊆q C) :
    absMatrixPolar pair C ⊆q absMatrixPolar pair B :=
  fun _ _ hw m v hv ↦ hw m v (h m hv)

/-- Double polar containment `B ⊆q (B^{⊙})^{⊙}`. -/
theorem subset_absMatrixBipolar [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (B : QuantumSet V) :
    B ⊆q absMatrixPolar pair.flip (absMatrixPolar pair B) := by
  intro m v hv n w hw
  have hnorm : Matrix.l2OpNorm (matrixPairingProd pair.flip w v) =
      Matrix.l2OpNorm (matrixPairingProd pair v w) := by
    let e₁ : Fin n × Fin m ≃ Fin m × Fin n := Equiv.prodComm (Fin n) (Fin m)
    have hre : matrixPairingProd pair.flip w v =
        Matrix.reindex e₁.symm e₁.symm (matrixPairingProd pair v w) := by
      ext ⟨s, i⟩ ⟨t, j⟩
      simp [matrixPairingProd_apply, LinearMap.flip_apply, e₁]
    rw [hre, Matrix.l2OpNorm_reindex]
  rw [hnorm]
  exact hw m v hv

/-- The absolute matrix polar `B^{⊙}` is always absolutely matrix convex. -/
theorem isAbsMatrixConvex_absMatrixPolar [AddCommMonoid V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (B : QuantumSet V) :
    (absMatrixPolar pair B).IsAbsMatrixConvex := by
  refine ⟨?_, ?_⟩
  · intro n₁ n₂ w₁ w₂ hw₁ hw₂ m v hv
    let e : Fin m × Fin (n₁ + n₂) ≃ Fin (m * n₁ + m * n₂) :=
      ((Equiv.prodCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans
        (Equiv.prodSumDistrib (Fin m) (Fin n₁) (Fin n₂))).trans
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    have hbd : matrixPairingProd pair v (Matrix.finBlockDiag w₁ w₂) =
        Matrix.reindex e.symm e.symm
          (Matrix.finBlockDiag (matrixPairing pair v w₁) (matrixPairing pair v w₂)) := by
      ext ⟨i, s⟩ ⟨j, t⟩
      refine Fin.addCases
        (fun s₁ ↦ Fin.addCases
          (fun t₁ ↦ by simp [e, matrixPairingProd_apply, Matrix.finBlockDiag_def,
            Equiv.prodSumDistrib])
          (fun t₂ ↦ by simp [e, matrixPairingProd_apply, Matrix.finBlockDiag_def,
            Equiv.prodSumDistrib]) t)
        (fun s₂ ↦ Fin.addCases
          (fun t₁ ↦ by simp [e, matrixPairingProd_apply, Matrix.finBlockDiag_def,
            Equiv.prodSumDistrib])
          (fun t₂ ↦ by simp [e, matrixPairingProd_apply, Matrix.finBlockDiag_def,
            Equiv.prodSumDistrib]) t) s
    have hbd' : Matrix.l2OpNorm (matrixPairingProd pair v (Matrix.finBlockDiag w₁ w₂)) =
        max (Matrix.l2OpNorm (matrixPairing pair v w₁))
            (Matrix.l2OpNorm (matrixPairing pair v w₂)) := by
      rw [hbd, Matrix.l2OpNorm_reindex, Matrix.l2OpNorm_finBlockDiag]
    rw [hbd', l2OpNorm_matrixPairing_eq, l2OpNorm_matrixPairing_eq]
    exact max_le (hw₁ m v hv) (hw₂ m v hv)
  · intro m n α w β hα hβ hw k v hv
    rw [matrixPairingProd_opBimodule_right]
    have hα_kron : Matrix.l2OpNorm
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) α) ≤ 1 :=
      (l2OpNorm_one_kronecker_le α).trans hα
    have hβ_kron : Matrix.l2OpNorm
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) β) ≤ 1 :=
      (l2OpNorm_one_kronecker_le β).trans hβ
    exact (Matrix.l2OpNorm_mul_le _ _).trans <|
      (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans
        (mul_le_mul hα_kron (hw k v hv) (Matrix.l2OpNorm_nonneg _) zero_le_one))
        hβ_kron (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)

end QuantumSet

end QuantumSets

end

end Papers.arxiv_1811_01170

