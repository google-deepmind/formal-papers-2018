module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Maximum-Cut Semidefinite Relaxations, Cut Polytopes, and the Integrality Ratio Upper Bound

Formalization of the foundational definitions and the upper bound on the factor-revealing
convex optimization problem from Section 1 of de Oliveira Filho and Vallentin, *On the integrality
gap of the maximum-cut semidefinite programming relaxation in fixed dimension*.

## Main declarations

- `UnitSphere`, `UnitSphereInfty`: Euclidean unit spheres $S^{n-1} \subset \mathbb{R}^n$ and
  $S^\infty \subset \ell^2(\mathbb{N})$.
- `sdp`, `sdpInfty`, `exists_eq_sdp`, `sdp_mono`, `sdp_le_sdpInfty`,
  `sdp_eq_sSup_posSemidef_rank_le`: the $n$-dimensional and infinite-dimensional semidefinite
  programming relaxations of maximum cut and the rank-constrained Gram matrix equivalence.
- `cutWeight`, `maxCutWeight`, `maxCutWeight_eq_quarter_sdp_one`,
  `graphMaxCutWeight_eq_quarter_sdp_one`: maximum-cut weight and its exact equivalence with
  $\frac{1}{4}\mathrm{SDP}_1(A)$.
- `integralityRatio`, `integralityGap`, `integralityRatio_mul_sdp_le_sdp_one`,
  `integralityRatio_le_one`, `integralityRatio_antitone`, `integralityGap_eq_inv`: the
  $n$-dimensional integrality gap $\gamma_n$ and its reciprocal $\alpha_n = \gamma_n^{-1}$.
- `cutMatrix`, `cutPolytope`, `sphereCutPolytope`: the finite cut polytope
  $\mathrm{CUT}_\square(U)$ and its continuous spherical analogue $\mathrm{CUT}_\square(S^{n-1})$,
  together with convexity, compactness, positive semidefiniteness, and diagonal properties.
- `IsOrthoInvariant`, `kernelProfile`, `kernelProfile_inner_eq`: orthogonal invariance of kernels
  on $S^{n-1}$ and reduction to univariate inner-product profiles on $[-1, 1]$.
- `IsMainFeasible`, `mainOptValue`, `main_upper_bound`, `mainOptValue_le_integralityRatio`: the
  factor-revealing optimization problem for $\alpha_n$ and the proof that every feasible value
  satisfies $\alpha \le \alpha_n$ for $n \ge 2$.

## Source correspondence

- `oliveira2020.tex` (`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10), Section 1 and
  Subsection 1.1 (lines 191–392):
  - Eq. (1) and Eq. (2): `sdp`, `sdpInfty`, `exists_eq_sdp`, `sdp_mono`, `sdp_le_sdpInfty`,
    `sdp_eq_sSup_posSemidef_rank_le`.
  - Maximum-cut identity: `maxCutWeight_eq_quarter_sdp_one`,
    `graphMaxCutWeight_eq_quarter_sdp_one`.
  - Integrality gap $\gamma_n$ and ratio $\alpha_n = \gamma_n^{-1}$: `integralityGap`,
    `integralityRatio`, `integralityGap_eq_inv`, `integralityRatio_antitone`.
  - Cut polytope $\mathrm{CUT}_\square(U)$ and $\mathrm{CUT}_\square(S^{n-1})$: `cutPolytope`,
    `sphereCutPolytope`.
  - Orthogonal invariance and univariate profile $K(t)$: `IsOrthoInvariant`, `kernelProfile`,
    `kernelProfile_inner_eq`.
  - Factor-revealing problem (Theorem 1.1, Eq. (4)) and the easy upper bound $\alpha \le \alpha_n$:
    `IsMainFeasible`, `mainOptValue`, `main_upper_bound`, `mainOptValue_le_integralityRatio`.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Metric WithLp

namespace Papers.arxiv_1808_02346

/-! ### 1. Unit sphere and semidefinite relaxations -/

/-- The unit sphere $S^{n-1} = \{x \in \mathbb{R}^n : \|x\| = 1\}$ in $n$-dimensional Euclidean
space. -/
noncomputable abbrev UnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

lemma UnitSphere.nonempty {n : ℕ} (hn : 1 ≤ n) : Nonempty (UnitSphere n) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩

lemma UnitSphere.norm_coe {n : ℕ} (x : UnitSphere n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

lemma UnitSphere.inner_self_coe {n : ℕ} (x : UnitSphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, UnitSphere.norm_coe, one_pow]

lemma UnitSphere.abs_inner_le_one {n : ℕ} (x y : UnitSphere n) :
    |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫| ≤ 1 := by
  calc |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫|
      ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖(y : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ = 1 := by simp

lemma UnitSphere.inner_mem_Icc {n : ℕ} (x y : UnitSphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (UnitSphere.abs_inner_le_one x y)

lemma UnitSphere.one_sub_inner_nonneg {n : ℕ} (x y : UnitSphere n) :
    0 ≤ 1 - ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  linarith [(UnitSphere.inner_mem_Icc x y).2]

lemma UnitSphere.one_sub_inner_le_two {n : ℕ} (x y : UnitSphere n) :
    1 - ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ ≤ 2 := by
  linarith [(UnitSphere.inner_mem_Icc x y).1]

private noncomputable def sdpObj {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ)
    (f : V → UnitSphere n) : ℝ :=
  ∑ x : V, ∑ y : V,
    A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫)

private lemma continuous_sdpObj {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ) :
    Continuous (sdpObj n A) := by
  unfold sdpObj
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦ ?_
  refine Continuous.mul continuous_const (Continuous.sub continuous_const ?_)
  exact Continuous.inner (continuous_subtype_val.comp (continuous_apply x))
    (continuous_subtype_val.comp (continuous_apply y))

private lemma bddAbove_sdpRange {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ) :
    BddAbove (Set.range (sdpObj n A)) :=
  (isCompact_range (continuous_sdpObj n A)).bddAbove

/-- The value of the $n$-dimensional semidefinite relaxation of maximum cut for a real matrix $A$:
$$\mathrm{SDP}_n(A) = \sup\Bigl\{\sum_{x, y \in V} A(x, y) (1 - f(x) \cdot f(y)) :
  f \colon V \to S^{n-1}\Bigr\}.$$ -/
noncomputable def sdp {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ) : ℝ :=
  sSup (Set.range fun f : V → UnitSphere n ↦
    ∑ x : V, ∑ y : V,
      A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫))

/-- Definitional unfolding of `sdp`. -/
theorem sdp_def {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ) :
    sdp n A = sSup (Set.range fun f : V → UnitSphere n ↦
      ∑ x : V, ∑ y : V,
        A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫)) :=
  rfl

/-- Every spherical embedding $f \colon V \to S^{n-1}$ gives objective value at most
$\mathrm{SDP}_n(A)$. -/
theorem le_sdp {V : Type*} [Fintype V] (n : ℕ) (A : Matrix V V ℝ) (f : V → UnitSphere n) :
    ∑ x : V, ∑ y : V,
      A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫) ≤
      sdp n A :=
  le_csSup (bddAbove_sdpRange n A) (Set.mem_range_self f)

/-- For $n \ge 1$, the supremum in $\mathrm{SDP}_n(A)$ is attained by some
$f \colon V \to S^{n-1}$. -/
theorem exists_eq_sdp {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n) (A : Matrix V V ℝ) :
    ∃ f : V → UnitSphere n,
      ∑ x : V, ∑ y : V,
        A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫) =
        sdp n A := by
  have : Nonempty (UnitSphere n) := UnitSphere.nonempty hn
  obtain ⟨f, hf⟩ := (isCompact_range (continuous_sdpObj n A)).sSup_mem
    (Set.range_nonempty (sdpObj n A))
  exact ⟨f, hf⟩

/-- For $n \ge 1$, the zero matrix has $\mathrm{SDP}_n(0) = 0$. -/
@[simp]
theorem sdp_zero_matrix {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n) :
    sdp n (0 : Matrix V V ℝ) = 0 := by
  obtain ⟨f, hf⟩ := exists_eq_sdp hn (0 : Matrix V V ℝ)
  simpa using hf.symm

/-- For $n \ge 1$ and any real matrix $A$, $\mathrm{SDP}_n(A) \ge 0$ (achieved by mapping all
vertices to a single unit vector). -/
theorem sdp_nonneg {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n) (A : Matrix V V ℝ) :
    0 ≤ sdp n A := by
  obtain ⟨u⟩ := UnitSphere.nonempty hn
  simpa using le_sdp n A (fun _ ↦ u)

/-- Monotonicity in the dimension: $\mathrm{SDP}_n(A) \le \mathrm{SDP}_m(A)$ whenever
$1 \le n \le m$. -/
theorem sdp_mono {V : Type*} [Fintype V] {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (A : Matrix V V ℝ) : sdp n A ≤ sdp m A := by
  obtain ⟨f, hf⟩ := exists_eq_sdp hn A
  let emb : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun u ↦
    toLp 2 fun j : Fin m ↦ if hj : (j : ℕ) < n then ofLp u ⟨j, hj⟩ else 0
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪emb u, emb v⟫ = ⟪u, v⟫ := by
    intro u v
    simp only [emb, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < n)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < n),
        (if hj : (j : ℕ) < n then ofLp v ⟨j, hj⟩ else 0) *
          (if hj : (j : ℕ) < n then ofLp u ⟨j, hj⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : ¬ (j : ℕ) < n := (Finset.mem_filter.mp hj).2
      simp [hj']
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ Fin.castLE hnm i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)
    simp [i.2]
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin n), ‖emb u‖ = ‖u‖ := by
    intro u
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner]
  let g : V → UnitSphere m := fun x ↦
    ⟨emb (f x), by rw [mem_sphere_zero_iff_norm, hnorm, UnitSphere.norm_coe]⟩
  calc sdp n A
      = ∑ x : V, ∑ y : V,
          A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫) :=
        hf.symm
    _ = ∑ x : V, ∑ y : V,
          A x y * (1 - ⟪(g x : EuclideanSpace ℝ (Fin m)), (g y : EuclideanSpace ℝ (Fin m))⟫) := by
        simp only [g, hinner]
    _ ≤ sdp m A := le_sdp m A g

private lemma posSemidef_mul_transpose {V W : Type*} [Fintype W]
    (B : Matrix V W ℝ) : (B * Bᵀ).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B * Bᵀ) i j * xj) =
        ∑ k : W, (x.sum fun i xi ↦ xi * B i k) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, star_trivial, Finset.mul_sum,
        Finset.sum_mul, Finsupp.sum_finsetSum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sq, Finsupp.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

private lemma abs_entry_le_one_of_posSemidef_diag_one {V : Type*} [Finite V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) (hdiag : ∀ x, M x x = 1) (x y : V) :
    |M x y| ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  have hsymm : M y x = M x y := by simpa using hM.1.apply x y
  let v₁ : V → ℝ := fun i ↦ (if i = x then 1 else 0) + (if i = y then 1 else 0)
  let v₂ : V → ℝ := fun i ↦ (if i = x then 1 else 0) - (if i = y then 1 else 0)
  have h1 : 0 ≤ star v₁ ⬝ᵥ (M *ᵥ v₁) := hM.dotProduct_mulVec_nonneg v₁
  have h2 : 0 ≤ star v₂ ⬝ᵥ (M *ᵥ v₂) := hM.dotProduct_mulVec_nonneg v₂
  simp only [v₁, v₂, star_trivial, dotProduct, Matrix.mulVec, add_mul, sub_mul, mul_add,
    mul_sub, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hdiag, hsymm] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Equivalence between $\mathrm{SDP}_n(A)$ and the rank-constrained semidefinite program
maximizing $\sum_{x, y \in V} A(x, y)(1 - M(x, y))$ over real positive semidefinite matrices
$M \in \mathbb{R}^{V \times V}$ with unit diagonal and $\mathrm{rank}(M) \le n$. -/
theorem sdp_eq_sSup_posSemidef_rank_le {V : Type*} [Fintype V] {n : ℕ}
    (hn : 1 ≤ n) (A : Matrix V V ℝ) :
    sdp n A = sSup { v : ℝ | ∃ (M : Matrix V V ℝ), M.PosSemidef ∧ (∀ x, M x x = 1) ∧
      M.rank ≤ n ∧ v = ∑ x : V, ∑ y : V, A x y * (1 - M x y) } := by
  classical
  let S : Set ℝ := { v : ℝ | ∃ (M : Matrix V V ℝ), M.PosSemidef ∧ (∀ x, M x x = 1) ∧
    M.rank ≤ n ∧ v = ∑ x : V, ∑ y : V, A x y * (1 - M x y) }
  have hBdd : BddAbove S := by
    refine ⟨∑ x : V, ∑ y : V, |A x y| * 2, ?_⟩
    rintro _ ⟨M, hM, hdiag, _, rfl⟩
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    have habs := abs_entry_le_one_of_posSemidef_diag_one hM hdiag x y
    have h1M : |1 - M x y| ≤ 2 := by
      rw [abs_le] at habs ⊢
      constructor <;> linarith
    calc A x y * (1 - M x y) ≤ |A x y * (1 - M x y)| := le_abs_self _
      _ = |A x y| * |1 - M x y| := abs_mul _ _
      _ ≤ |A x y| * 2 := mul_le_mul_of_nonneg_left h1M (abs_nonneg _)
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_eq_sdp hn A
    let B : Matrix V (Fin n) ℝ :=
      Matrix.of fun x i ↦ ofLp (f x : EuclideanSpace ℝ (Fin n)) i
    let M : Matrix V V ℝ := B * Bᵀ
    have hM_psd : M.PosSemidef := posSemidef_mul_transpose B
    have hM_entry : ∀ x y : V, M x y =
        ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫ := by
      intro x y
      simp only [M, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hM_diag : ∀ x : V, M x x = 1 := fun x ↦ by
      rw [hM_entry, UnitSphere.inner_self_coe]
    have hM_rank : M.rank ≤ n := by
      calc (B * Bᵀ).rank ≤ B.rank := Matrix.rank_mul_le_left B Bᵀ
        _ ≤ Fintype.card (Fin n) := Matrix.rank_le_card_width B
        _ = n := Fintype.card_fin n
    refine le_csSup hBdd ⟨M, hM_psd, hM_diag, hM_rank, ?_⟩
    rw [← hf]
    simp only [hM_entry]
  · have hS_ne : S.Nonempty := by
      let B₁ : Matrix V (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      let M₁ : Matrix V V ℝ := B₁ * B₁ᵀ
      refine ⟨_, M₁, posSemidef_mul_transpose B₁, ?_, ?_, rfl⟩
      · intro x
        simp [M₁, B₁, Matrix.mul_apply]
      · calc (B₁ * B₁ᵀ).rank ≤ B₁.rank := Matrix.rank_mul_le_left B₁ B₁ᵀ
          _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width B₁
          _ = 1 := Fintype.card_fin 1
          _ ≤ n := hn
    refine csSup_le hS_ne ?_
    rintro _ ⟨M, hM, hdiag, hrank, rfl⟩
    let U : Matrix V V ℝ := (hM.1.eigenvectorUnitary : Matrix V V ℝ)
    let lam : V → ℝ := hM.1.eigenvalues
    have hM_spec : ∀ x y : V, M x y = ∑ k : V, U x k * lam k * U y k := by
      intro x y
      have hspec := congrFun (congrFun hM.1.spectral_theorem x) y
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.star_apply, RCLike.star_def, RCLike.conj_to_real, Function.comp_apply,
        RCLike.ofReal_real_eq_id, id_eq] at hspec
      exact hspec
    let Supp := { k : V // lam k ≠ 0 }
    have hcard : Fintype.card Supp ≤ n := by
      rw [← hM.1.rank_eq_card_non_zero_eigs]
      exact hrank
    let e : Supp ≃ Fin (Fintype.card Supp) := Fintype.equivFin Supp
    let f : V → EuclideanSpace ℝ (Fin n) := fun x ↦
      toLp 2 fun j : Fin n ↦
        if hj : (j : ℕ) < Fintype.card Supp then
          U x (e.symm ⟨j, hj⟩).1 * Real.sqrt (lam (e.symm ⟨j, hj⟩).1)
        else 0
    have hf_inner : ∀ x y : V, ⟪f x, f y⟫ = M x y := by
      intro x y
      simp only [f, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ (j : ℕ) < Fintype.card Supp)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < Fintype.card Supp),
          (if hj : (j : ℕ) < Fintype.card Supp then
            U y (e.symm ⟨j, hj⟩).1 * Real.sqrt (lam (e.symm ⟨j, hj⟩).1) else 0) *
          (if hj : (j : ℕ) < Fintype.card Supp then
            U x (e.symm ⟨j, hj⟩).1 * Real.sqrt (lam (e.symm ⟨j, hj⟩).1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : ¬ (j : ℕ) < Fintype.card Supp := (Finset.mem_filter.mp hj).2
        simp [hj']
      rw [hzero, add_zero]
      have hbij : ∑ s : Supp, U x s.1 * lam s.1 * U y s.1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Fintype.card Supp),
            (if hj : (j : ℕ) < Fintype.card Supp then
              U y (e.symm ⟨j, hj⟩).1 * Real.sqrt (lam (e.symm ⟨j, hj⟩).1) else 0) *
            (if hj : (j : ℕ) < Fintype.card Supp then
              U x (e.symm ⟨j, hj⟩).1 * Real.sqrt (lam (e.symm ⟨j, hj⟩).1) else 0) := by
        refine Finset.sum_bij (fun (s : Supp) _ ↦ Fin.castLE hcard (e s))
          (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e s).2⟩)
          (fun s₁ _ s₂ _ h ↦ e.injective (Fin.castLE_injective hcard h))
          (fun j hj ↦ ?_) (fun s _ ↦ ?_)
        · have hj' : (j : ℕ) < Fintype.card Supp := (Finset.mem_filter.mp hj).2
          refine ⟨e.symm ⟨j, hj'⟩, Finset.mem_univ _, ?_⟩
          ext
          simp
        · have hs' : ((Fin.castLE hcard (e s) : Fin n) : ℕ) < Fintype.card Supp := (e s).2
          simp only [hs', ↓reduceDIte]
          have hfin : (⟨((Fin.castLE hcard (e s) : Fin n) : ℕ), hs'⟩ :
              Fin (Fintype.card Supp)) = e s := by
            ext
            rfl
          rw [hfin, Equiv.symm_apply_apply]
          have hnonneg : 0 ≤ lam s.1 := hM.eigenvalues_nonneg s.1
          calc U x s.1 * lam s.1 * U y s.1
              = U x s.1 * (Real.sqrt (lam s.1) * Real.sqrt (lam s.1)) * U y s.1 := by
                rw [Real.mul_self_sqrt hnonneg]
            _ = (U y s.1 * Real.sqrt (lam s.1)) * (U x s.1 * Real.sqrt (lam s.1)) := by ring
      rw [← hbij, hM_spec x y]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : V ↦ lam k ≠ 0)]
      have hzero2 : ∑ k ∈ Finset.univ.filter (fun k : V ↦ ¬ lam k ≠ 0),
          U x k * lam k * U y k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : lam k = 0 := not_ne_iff.mp (Finset.mem_filter.mp hk).2
        simp [hk']
      rw [hzero2, add_zero]
      exact Finset.sum_subtype (Finset.univ.filter (fun k : V ↦ lam k ≠ 0))
        (fun k ↦ by simp) (fun k ↦ U x k * lam k * U y k)
    let f' : V → UnitSphere n := fun x ↦
      ⟨f x, by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
          ← real_inner_self_eq_norm_sq, hf_inner, hdiag]⟩
    calc ∑ x : V, ∑ y : V, A x y * (1 - M x y)
        = ∑ x : V, ∑ y : V,
            A x y * (1 - ⟪(f' x : EuclideanSpace ℝ (Fin n)),
              (f' y : EuclideanSpace ℝ (Fin n))⟫) := by
          simp only [f', hf_inner]
      _ ≤ sdp n A := le_sdp n A f'

/-- The unit sphere $S^\infty$ in the real sequence space $\ell^2(\mathbb{N})$. -/
noncomputable abbrev UnitSphereInfty : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1

/-- The value of the infinite-dimensional semidefinite relaxation of maximum cut for a real
matrix $A$:
$$\mathrm{SDP}_\infty(A) = \sup\Bigl\{\sum_{x, y \in V} A(x, y) (1 - f(x) \cdot f(y)) :
  f \colon V \to S^\infty\Bigr\}.$$ -/
noncomputable def sdpInfty {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  sSup (Set.range fun f : V → UnitSphereInfty ↦
    ∑ x : V, ∑ y : V,
      A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫))

/-- Definitional unfolding of `sdpInfty`. -/
theorem sdpInfty_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    sdpInfty A = sSup (Set.range fun f : V → UnitSphereInfty ↦
      ∑ x : V, ∑ y : V,
        A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫)) :=
  rfl

private lemma bddAbove_sdpInftyRange {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    BddAbove (Set.range fun f : V → UnitSphereInfty ↦
      ∑ x : V, ∑ y : V,
        A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫)) := by
  refine ⟨∑ x : V, ∑ y : V, |A x y| * 2, ?_⟩
  rintro _ ⟨f, rfl⟩
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have habs : |⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫| ≤ 1 := by
    calc |⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫|
        ≤ ‖(f x : lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖(f y : lp (fun _ : ℕ ↦ ℝ) 2)‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 := by
          rw [mem_sphere_zero_iff_norm.mp (f x).2, mem_sphere_zero_iff_norm.mp (f y).2, mul_one]
  have h1 : |1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫| ≤ 2 := by
    rw [abs_le] at habs ⊢
    constructor <;> linarith
  calc A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫)
      ≤ |A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫)| :=
        le_abs_self _
    _ = |A x y| * |1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫| :=
        abs_mul _ _
    _ ≤ |A x y| * 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Every $\ell^2$-spherical embedding $f \colon V \to S^\infty$ gives objective value at most
$\mathrm{SDP}_\infty(A)$. -/
theorem le_sdpInfty {V : Type*} [Fintype V] (A : Matrix V V ℝ) (f : V → UnitSphereInfty) :
    ∑ x : V, ∑ y : V,
      A x y * (1 - ⟪(f x : lp (fun _ : ℕ ↦ ℝ) 2), (f y : lp (fun _ : ℕ ↦ ℝ) 2)⟫) ≤
      sdpInfty A :=
  le_csSup (bddAbove_sdpInftyRange A) (Set.mem_range_self f)

/-- For every $n \ge 1$, $\mathrm{SDP}_n(A) \le \mathrm{SDP}_\infty(A)$. -/
theorem sdp_le_sdpInfty {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n) (A : Matrix V V ℝ) :
    sdp n A ≤ sdpInfty A := by
  obtain ⟨f, hf⟩ := exists_eq_sdp hn A
  let emb : EuclideanSpace ℝ (Fin n) → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦
    ∑ i : Fin n, lp.single 2 (i : ℕ) (ofLp u i)
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪emb u, emb v⟫ = ⟪u, v⟫ := by
    intro u v
    simp only [emb, sum_inner, inner_sum, lp.inner_single_left, lp.coeFn_single,
      RCLike.inner_apply, PiLp.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji
      have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
      rw [Pi.single_eq_of_ne hne, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin n), ‖emb u‖ = ‖u‖ := by
    intro u
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner]
  let g : V → UnitSphereInfty := fun x ↦
    ⟨emb (f x), by rw [mem_sphere_zero_iff_norm, hnorm, UnitSphere.norm_coe]⟩
  calc sdp n A
      = ∑ x : V, ∑ y : V,
          A x y * (1 - ⟪(f x : EuclideanSpace ℝ (Fin n)), (f y : EuclideanSpace ℝ (Fin n))⟫) :=
        hf.symm
    _ = ∑ x : V, ∑ y : V,
          A x y * (1 - ⟪(g x : lp (fun _ : ℕ ↦ ℝ) 2), (g y : lp (fun _ : ℕ ↦ ℝ) 2)⟫) := by
        simp only [g, hinner]
    _ ≤ sdpInfty A := le_sdpInfty A g

/-! ### 2. Maximum cut and the integrality ratio -/

/-- The cut weight $\sum_{x \in S,\, y \in V \setminus S} w(x, y)$ of a vertex subset
$S \subseteq V$ for an edge weight function $w$. -/
def cutWeight {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, w x y

/-- The maximum cut weight $\max_{S \subseteq V} \sum_{x \in S,\, y \in V \setminus S} w(x, y)$
over all vertex subsets $S \subseteq V$. -/
noncomputable def maxCutWeight {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) : ℝ :=
  sSup (Set.range (cutWeight w))

private lemma sdpObj_sign_eq_four_mul_cutWeight {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (S : Finset V) :
    (∑ x : V, ∑ y : V,
      w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1))) =
      4 * cutWeight w S := by
  have hsplit : ∀ f : V → ℝ, ∑ x : V, f x = (∑ x ∈ S, f x) + ∑ x ∈ Finset.univ \ S, f x := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  rw [hsplit]
  have h1 : ∑ x ∈ S, ∑ y : V,
      w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) =
      2 * cutWeight w S := by
    unfold cutWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hsplit, Finset.mul_sum]
    have h1a : ∑ y ∈ S,
        w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hx, hy]
    have h1b : ∑ y ∈ Finset.univ \ S,
        w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) =
        ∑ y ∈ Finset.univ \ S, 2 * w x y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' : y ∉ S := (Finset.mem_sdiff.mp hy).2
      simp only [hx, hy', ↓reduceIte]
      ring
    rw [h1a, zero_add, h1b]
  have h2 : ∑ x ∈ Finset.univ \ S, ∑ y : V,
      w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) =
      2 * cutWeight w S := by
    have h2a : ∑ x ∈ Finset.univ \ S, ∑ y : V,
        w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) =
        ∑ x ∈ Finset.univ \ S, ∑ y ∈ S, 2 * w y x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x ∉ S := (Finset.mem_sdiff.mp hx).2
      rw [hsplit]
      have h2a1 : ∑ y ∈ S,
          w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) =
          ∑ y ∈ S, 2 * w y x := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [hx', hy, ↓reduceIte, hw x y]
        ring
      have h2a2 : ∑ y ∈ Finset.univ \ S,
          w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1)) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hy' : y ∉ S := (Finset.mem_sdiff.mp hy).2
          simp [hx', hy']
      rw [h2a1, h2a2, add_zero]
    rw [h2a, Finset.sum_comm]
    unfold cutWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  ring

private noncomputable def signUnitVec1 (b : Bool) : UnitSphere 1 :=
  ⟨toLp 2 fun _ : Fin 1 ↦ if b then (1 : ℝ) else -1, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    split_ifs <;> norm_num⟩

private lemma inner_signUnitVec1 (b₁ b₂ : Bool) :
    ⟪(signUnitVec1 b₁ : EuclideanSpace ℝ (Fin 1)),
      (signUnitVec1 b₂ : EuclideanSpace ℝ (Fin 1))⟫ =
      (if b₁ then (1 : ℝ) else -1) * (if b₂ then 1 else -1) := by
  simp only [signUnitVec1, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_comm]

/-- For any symmetric edge weight matrix $w \colon V \times V \to \mathbb{R}$, the maximum cut
weight equals $\frac{1}{4}\mathrm{SDP}_1(w)$. -/
theorem maxCutWeight_eq_quarter_sdp_one {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) :
    maxCutWeight w = (1 / 4) * sdp 1 (Matrix.of w) := by
  have hrange : Set.range (sdpObj 1 (Matrix.of w)) =
      Set.range (fun S : Finset V ↦ 4 * cutWeight w S) := by
    ext r
    constructor
    · rintro ⟨f, rfl⟩
      let S : Finset V := Finset.univ.filter fun x ↦
        0 < ofLp (f x : EuclideanSpace ℝ (Fin 1)) 0
      refine ⟨S, ?_⟩
      have hsign : ∀ x : V,
          ofLp (f x : EuclideanSpace ℝ (Fin 1)) 0 = if x ∈ S then 1 else -1 := by
        intro x
        have hsq : (ofLp (f x : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
          have h : ⟪(f x : EuclideanSpace ℝ (Fin 1)), (f x : EuclideanSpace ℝ (Fin 1))⟫ = 1 :=
            UnitSphere.inner_self_coe (f x)
          rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real,
            ← sq] at h
          exact h
        rcases sq_eq_one_iff.mp hsq with hpos | hneg
        · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
          simp [hx, hpos]
        · have hx : x ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            linarith
          simp [hx, hneg]
      simp only [sdpObj, Matrix.of_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, RCLike.conj_to_real, hsign]
      have hcomm : (∑ x : V, ∑ y : V,
          w x y * (1 - (if y ∈ S then (1 : ℝ) else -1) * (if x ∈ S then 1 else -1))) =
          (∑ x : V, ∑ y : V,
          w x y * (1 - (if x ∈ S then (1 : ℝ) else -1) * (if y ∈ S then 1 else -1))) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      rw [hcomm]
      exact (sdpObj_sign_eq_four_mul_cutWeight hw S).symm
    · rintro ⟨S, rfl⟩
      let f : V → UnitSphere 1 := fun x ↦ signUnitVec1 (decide (x ∈ S))
      refine ⟨f, ?_⟩
      simp only [sdpObj, Matrix.of_apply, f, inner_signUnitVec1, decide_eq_true_eq]
      exact sdpObj_sign_eq_four_mul_cutWeight hw S
  have hfin : (Set.range (cutWeight w)).Finite := Set.finite_range _
  have hne : (Set.range (cutWeight w)).Nonempty := ⟨cutWeight w ∅, ∅, rfl⟩
  have h4fin : (Set.range (fun S : Finset V ↦ 4 * cutWeight w S)).Finite := Set.finite_range _
  have hsdp : sdp 1 (Matrix.of w) = 4 * maxCutWeight w := by
    rw [sdp_def]
    change sSup (Set.range (sdpObj 1 (Matrix.of w))) = 4 * sSup (Set.range (cutWeight w))
    rw [hrange]
    apply le_antisymm
    · refine csSup_le ⟨4 * cutWeight w ∅, ∅, rfl⟩ ?_
      rintro _ ⟨S, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hfin.bddAbove ⟨S, rfl⟩) (by norm_num)
    · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
      refine csSup_le hne ?_
      rintro _ ⟨S, rfl⟩
      rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
      exact le_csSup h4fin.bddAbove ⟨S, rfl⟩
  linarith

/-- For a simple graph $G = (V, E)$ with symmetric edge weights $w$, the maximum cut weight on $G$
equals $\frac{1}{4}\mathrm{SDP}_1(A)$ where $A(x, y) = w(x, y)$ for $xy \in E$ and $0$
otherwise. -/
theorem graphMaxCutWeight_eq_quarter_sdp_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) :
    maxCutWeight (fun x y ↦ if G.Adj x y then w x y else 0) =
      (1 / 4) * sdp 1 (Matrix.of fun x y ↦ if G.Adj x y then w x y else 0) :=
  maxCutWeight_eq_quarter_sdp_one fun x y ↦ by simp [G.adj_comm, hw x y]

/-- The reciprocal $\alpha_n = \gamma_n^{-1}$ of the $n$-dimensional integrality gap of the
maximum-cut semidefinite relaxation:
$$\alpha_n = \inf\Bigl\{\frac{\mathrm{SDP}_1(A)}{\mathrm{SDP}_n(A)} :
  A \in \mathbb{R}^{m \times m}_{\ge 0},\ \mathrm{SDP}_n(A) > 0\Bigr\}.$$ -/
noncomputable def integralityRatio (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp n A ∧ r = sdp 1 A / sdp n A }

private def k2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma sdp_one_k2Matrix : sdp 1 k2Matrix = 4 := by
  have hw : ∀ i j : Fin 2, (if i = j then (0 : ℝ) else 1) = (if j = i then 0 else 1) := by
    intro i j
    by_cases h : i = j <;> simp [h, eq_comm]
  have hmc := maxCutWeight_eq_quarter_sdp_one hw
  have hcut : maxCutWeight (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨cutWeight _ ∅, ∅, rfl⟩ ?_
      rintro _ ⟨S, rfl⟩
      fin_cases S <;> simp [cutWeight, Fin.sum_univ_two]
    · have h1 : cutWeight (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) {0} = 1 := by
        simp [cutWeight, Fin.sum_univ_two]
      calc (1 : ℝ) = cutWeight (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) {0} := h1.symm
        _ ≤ maxCutWeight (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) :=
          le_csSup (Set.finite_range _).bddAbove ⟨{0}, rfl⟩
  have hmat : Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) = k2Matrix := rfl
  rw [hmat, hcut] at hmc
  linarith

private lemma integralityRatio_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    { r : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp n A ∧ r = sdp 1 A / sdp n A }.Nonempty := by
  have hsdp : 0 < sdp n k2Matrix := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    rw [← sdp_one_k2Matrix] at h4
    exact lt_of_lt_of_le h4 (sdp_mono le_rfl hn k2Matrix)
  refine ⟨sdp 1 k2Matrix / sdp n k2Matrix, 2, k2Matrix, Nat.two_pos, ?_, hsdp, rfl⟩
  intro i j
  simp only [k2Matrix, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma integralityRatio_set_bddBelow (n : ℕ) :
    BddBelow { r : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp n A ∧ r = sdp 1 A / sdp n A } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, A, _, _, hsdp, rfl⟩
  exact div_nonneg (sdp_nonneg le_rfl A) hsdp.le

private lemma sdp_submatrix_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V) (n : ℕ) (A : Matrix V V ℝ) :
    sdp n (A.submatrix e e) = sdp n A := by
  simp only [sdp_def]
  congr 1
  ext r
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v ↦ f (e.symm v), ?_⟩
    simp only [Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Equiv.sum_comp e]
    simp
  · rintro ⟨f, rfl⟩
    refine ⟨fun w ↦ f (e w), ?_⟩
    simp only [Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Equiv.sum_comp e]

/-- For every $n \ge 1$, $\alpha_n \ge 0$. -/
theorem integralityRatio_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ integralityRatio n :=
  le_csInf (integralityRatio_set_nonempty hn) fun _ ⟨_, A, _, _, hsdp, hr⟩ ↦
    hr ▸ div_nonneg (sdp_nonneg le_rfl A) hsdp.le

/-- Any finite-indexed nonnegative matrix $A$ with $\mathrm{SDP}_n(A) > 0$ bounds $\alpha_n$
from above: $\alpha_n \le \mathrm{SDP}_1(A) / \mathrm{SDP}_n(A)$. -/
theorem integralityRatio_le_div {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y) (hsdp : 0 < sdp n A) :
    integralityRatio n ≤ sdp 1 A / sdp n A := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : sdp n A = 0 := by
      obtain ⟨f, hf⟩ := exists_eq_sdp hn A
      simpa using hf.symm
    linarith
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ := A.submatrix e.symm e.symm
  have hsdp1 : sdp 1 A' = sdp 1 A := sdp_submatrix_equiv e.symm 1 A
  have hsdpn : sdp n A' = sdp n A := sdp_submatrix_equiv e.symm n A
  refine csInf_le (integralityRatio_set_bddBelow n)
    ⟨Fintype.card V, A', Fintype.card_pos, fun i j ↦ hA _ _, ?_, ?_⟩
  · rwa [hsdpn]
  · rw [hsdp1, hsdpn]

/-- Fundamental defining inequality of $\alpha_n$: for every $n \ge 1$ and every entrywise
nonnegative matrix $A$, $\alpha_n \mathrm{SDP}_n(A) \le \mathrm{SDP}_1(A)$. -/
theorem integralityRatio_mul_sdp_le_sdp_one {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y) :
    integralityRatio n * sdp n A ≤ sdp 1 A := by
  rcases eq_or_lt_of_le (sdp_nonneg hn A) with h0 | hpos
  · rw [← h0, mul_zero]
    exact sdp_nonneg le_rfl A
  · exact (le_div_iff₀ hpos).mp (integralityRatio_le_div hn hA hpos)

/-- For every $n \ge 1$, $\alpha_n \le 1$. -/
theorem integralityRatio_le_one {n : ℕ} (hn : 1 ≤ n) : integralityRatio n ≤ 1 := by
  have h4 : sdp n k2Matrix = 4 := by
    apply le_antisymm
    · obtain ⟨f, hf⟩ := exists_eq_sdp hn k2Matrix
      rw [← hf]
      have h01 := UnitSphere.one_sub_inner_le_two (f 0) (f 1)
      have h10 := UnitSphere.one_sub_inner_le_two (f 1) (f 0)
      simp only [Fin.sum_univ_two, k2Matrix, Matrix.of_apply, ↓reduceIte, zero_mul, zero_add,
        add_zero, one_mul, zero_ne_one, one_ne_zero]
      linarith
    · rw [← sdp_one_k2Matrix]
      exact sdp_mono le_rfl hn k2Matrix
  have hnonneg : ∀ i j : Fin 2, 0 ≤ k2Matrix i j := by
    intro i j
    simp only [k2Matrix, Matrix.of_apply]
    split_ifs <;> norm_num
  have hle := integralityRatio_le_div hn hnonneg (by linarith : 0 < sdp n k2Matrix)
  rw [sdp_one_k2Matrix, h4] at hle
  linarith

/-- Monotonicity of $\alpha_n$: if $1 \le n \le m$, then $\alpha_m \le \alpha_n$. -/
theorem integralityRatio_antitone {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    integralityRatio m ≤ integralityRatio n := by
  refine le_csInf (integralityRatio_set_nonempty hn) ?_
  rintro _ ⟨k, A, hk, hA, hsdpn, rfl⟩
  have hmono : sdp n A ≤ sdp m A := sdp_mono hn hnm A
  have hsdpm : 0 < sdp m A := lt_of_lt_of_le hsdpn hmono
  have hle : integralityRatio m ≤ sdp 1 A / sdp m A :=
    integralityRatio_le_div (hn.trans hnm) hA hsdpm
  exact hle.trans (div_le_div_of_nonneg_left (sdp_nonneg le_rfl A) hsdpn hmono)

/-- The $n$-dimensional integrality gap of the maximum-cut semidefinite relaxation:
$$\gamma_n = \sup\Bigl\{\frac{\mathrm{SDP}_n(A)}{\mathrm{SDP}_1(A)} :
  A \in \mathbb{R}^{m \times m}_{\ge 0},\ \mathrm{SDP}_1(A) > 0\Bigr\}.$$ -/
noncomputable def integralityGap (n : ℕ) : ℝ :=
  sSup { g : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp 1 A ∧ g = sdp n A / sdp 1 A }

private lemma sdp_one_pos_iff_sdp_pos {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 < sdp 1 A ↔ 0 < sdp n A := by
  constructor
  · intro h1
    exact lt_of_lt_of_le h1 (sdp_mono le_rfl hn A)
  · intro hn_pos
    by_contra h1
    have h1_zero : sdp 1 A = 0 := le_antisymm (not_lt.mp h1) (sdp_nonneg le_rfl A)
    have hoff : ∀ i j : Fin m, i ≠ j → A i j = 0 := by
      intro i j hij
      let f : Fin m → UnitSphere 1 := fun k ↦ signUnitVec1 (decide (k = i))
      have hle := le_sdp 1 A f
      rw [h1_zero] at hle
      have hterm_nonneg : ∀ a b : Fin m, 0 ≤ A a b *
          (1 - ⟪(f a : EuclideanSpace ℝ (Fin 1)), (f b : EuclideanSpace ℝ (Fin 1))⟫) :=
        fun a b ↦ mul_nonneg (hA a b) (UnitSphere.one_sub_inner_nonneg (f a) (f b))
      have hij_le : A i j *
          (1 - ⟪(f i : EuclideanSpace ℝ (Fin 1)), (f j : EuclideanSpace ℝ (Fin 1))⟫) ≤ 0 := by
        calc A i j * (1 - ⟪(f i : EuclideanSpace ℝ (Fin 1)), (f j : EuclideanSpace ℝ (Fin 1))⟫)
            ≤ ∑ b : Fin m, A i b *
                (1 - ⟪(f i : EuclideanSpace ℝ (Fin 1)), (f b : EuclideanSpace ℝ (Fin 1))⟫) :=
              Finset.single_le_sum (fun b _ ↦ hterm_nonneg i b) (Finset.mem_univ j)
          _ ≤ ∑ a : Fin m, ∑ b : Fin m, A a b *
                (1 - ⟪(f a : EuclideanSpace ℝ (Fin 1)), (f b : EuclideanSpace ℝ (Fin 1))⟫) :=
              Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nonneg a b)
                (Finset.mem_univ i)
          _ ≤ 0 := hle
      have hinner_ij :
          ⟪(f i : EuclideanSpace ℝ (Fin 1)), (f j : EuclideanSpace ℝ (Fin 1))⟫ = -1 := by
        simp [f, inner_signUnitVec1, hij.symm]
      rw [hinner_ij] at hij_le
      linarith [hA i j]
    obtain ⟨g, hg⟩ := exists_eq_sdp hn A
    have hg0 : sdp n A = 0 := by
      rw [← hg]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hoff i j hij]
    linarith

/-- For every $n \ge 1$, $\gamma_n = \alpha_n^{-1}$. -/
theorem integralityGap_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    integralityGap n = (integralityRatio n)⁻¹ := by
  let S : Set ℝ := { r : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp n A ∧ r = sdp 1 A / sdp n A }
  let G : Set ℝ := { g : ℝ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp 1 A ∧ g = sdp n A / sdp 1 A }
  have hG_eq : G = Inv.inv '' S := by
    ext g
    constructor
    · rintro ⟨m, A, hm, hA, hsdp1, rfl⟩
      refine ⟨sdp 1 A / sdp n A, ⟨m, A, hm, hA, (sdp_one_pos_iff_sdp_pos hn hA).mp hsdp1, rfl⟩,
        inv_div _ _⟩
    · rintro ⟨_, ⟨m, A, hm, hA, hsdpn, rfl⟩, rfl⟩
      exact ⟨m, A, hm, hA, (sdp_one_pos_iff_sdp_pos hn hA).mpr hsdpn, inv_div _ _⟩
  change sSup G = (sInf S)⁻¹
  rw [hG_eq]
  have hS_ne : S.Nonempty := integralityRatio_set_nonempty hn
  have hS_pos : ∀ r ∈ S, 0 < r := by
    rintro _ ⟨m, A, _, hA, hsdpn, rfl⟩
    exact div_pos ((sdp_one_pos_iff_sdp_pos hn hA).mpr hsdpn) hsdpn
  rcases eq_or_lt_of_le (integralityRatio_nonneg hn) with h0 | hpos
  · have hsInf0 : sInf S = 0 := h0.symm
    rw [hsInf0, inv_zero]
    refine Real.sSup_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    set B' := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hlow : B'⁻¹ ≤ sInf S := by
      refine le_csInf hS_ne fun r hr ↦ ?_
      have hrB : r⁻¹ ≤ B' := (hB (Set.mem_image_of_mem _ hr)).trans (le_max_left B 1)
      exact (inv_le_comm₀ (hS_pos r hr) hB').mp hrB
    linarith [inv_pos.mpr hB']
  · change 0 < sInf S at hpos
    have hBddG : BddAbove (Inv.inv '' S) := by
      refine ⟨(sInf S)⁻¹, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact inv_anti₀ hpos (csInf_le (integralityRatio_set_bddBelow n) hr)
    apply le_antisymm
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact inv_anti₀ hpos (csInf_le (integralityRatio_set_bddBelow n) hr)
    · refine le_of_forall_lt fun y hy ↦ ?_
      rcases le_or_gt y 0 with hy0 | hy_pos
      · obtain ⟨r, hr⟩ := hS_ne
        have hle_sup : r⁻¹ ≤ sSup (Inv.inv '' S) :=
          le_csSup hBddG (Set.mem_image_of_mem _ hr)
        exact lt_of_lt_of_le (lt_of_le_of_lt hy0 (inv_pos.mpr (hS_pos r hr))) hle_sup
      · have hy_inv : sInf S < y⁻¹ := (lt_inv_comm₀ hy_pos hpos).mp hy
        obtain ⟨r, hr, hry⟩ := exists_lt_of_csInf_lt hS_ne hy_inv
        have hr_pos := hS_pos r hr
        exact lt_of_lt_of_le ((lt_inv_comm₀ hy_pos hr_pos).mpr hry)
          (le_csSup hBddG (Set.mem_image_of_mem _ hr))

/-! ### 3. The cut polytope and spherical cut polytope -/

/-- The rank-one cut matrix $f \otimes f^*$ with $(x, y)$-entry $f(x)f(y) \in \{-1, 1\}$
corresponding to a Boolean cut assignment $f \colon U \to \{\mathrm{false}, \mathrm{true}\}$. -/
def cutMatrix {U : Type*} (f : U → Bool) : Matrix U U ℝ :=
  Matrix.of fun x y ↦ (if f x then (1 : ℝ) else -1) * (if f y then 1 else -1)

/-- The cut polytope
$\mathrm{CUT}_\square(U) = \mathrm{conv}\{f \otimes f^* : f \colon U \to \{-1, 1\}\}$
for a finite set $U$. -/
def cutPolytope (U : Type*) : Set (Matrix U U ℝ) :=
  convexHull ℝ (Set.range (cutMatrix (U := U)))

/-- Convexity of the cut polytope $\mathrm{CUT}_\square(U)$. -/
theorem convex_cutPolytope (U : Type*) : Convex ℝ (cutPolytope U) :=
  convex_convexHull ℝ _

/-- Compactness of the cut polytope $\mathrm{CUT}_\square(U)$ for finite $U$. -/
theorem isCompact_cutPolytope (U : Type*) [Finite U] : IsCompact (cutPolytope U) :=
  (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

/-- Every matrix in $\mathrm{CUT}_\square(U)$ is positive semidefinite. -/
theorem posSemidef_of_mem_cutPolytope {U : Type*} {M : Matrix U U ℝ}
    (hM : M ∈ cutPolytope U) : M.PosSemidef := by
  have hsub : Set.range (cutMatrix (U := U)) ⊆ { N : Matrix U U ℝ | N.PosSemidef } := by
    rintro _ ⟨f, rfl⟩
    let B : Matrix U (Fin 1) ℝ := Matrix.of fun x _ ↦ if f x then (1 : ℝ) else -1
    have hBB : B * Bᵀ = cutMatrix f := by
      ext x y
      simp [B, cutMatrix, Matrix.mul_apply]
    rw [← hBB]
    exact posSemidef_mul_transpose B
  have hconv : Convex ℝ { N : Matrix U U ℝ | N.PosSemidef } := by
    intro N₁ hN₁ N₂ hN₂ a b ha hb _
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      have h1 : N₁ j i = N₁ i j := by simpa using hN₁.1.apply i j
      have h2 : N₂ j i = N₂ i j := by simpa using hN₂.1.apply i j
      simp [Matrix.add_apply, Matrix.smul_apply, h1, h2]
    · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * (a * N₁ i j + b * N₂ i j) * xj) =
          a * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * N₁ i j * xj) +
          b * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * N₂ i j * xj) := by
        simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hsum]
      exact add_nonneg (mul_nonneg ha (hN₁.2 x)) (mul_nonneg hb (hN₂.2 x))
  exact convexHull_min hsub hconv hM

/-- Every matrix in $\mathrm{CUT}_\square(U)$ has all diagonal entries equal to $1$. -/
theorem diag_eq_one_of_mem_cutPolytope {U : Type*} {M : Matrix U U ℝ}
    (hM : M ∈ cutPolytope U) (x : U) : M x x = 1 := by
  have hsub : Set.range (cutMatrix (U := U)) ⊆ { N : Matrix U U ℝ | N x x = 1 } := by
    rintro _ ⟨f, rfl⟩
    simp only [Set.mem_ofPred_eq, cutMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  have hconv : Convex ℝ { N : Matrix U U ℝ | N x x = 1 } := by
    intro N₁ hN₁ N₂ hN₂ a b _ _ hab
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hN₁ hN₂ ⊢
    rw [hN₁, hN₂, mul_one, mul_one, hab]
  exact convexHull_min hsub hconv hM

/-- Every entry of a matrix in $\mathrm{CUT}_\square(U)$ has absolute value at most $1$. -/
theorem abs_le_one_of_mem_cutPolytope {U : Type*} [Finite U] {M : Matrix U U ℝ}
    (hM : M ∈ cutPolytope U) (x y : U) : |M x y| ≤ 1 :=
  abs_entry_le_one_of_posSemidef_diag_one (posSemidef_of_mem_cutPolytope hM)
    (diag_eq_one_of_mem_cutPolytope hM) x y

/-- The spherical cut polytope $\mathrm{CUT}_\square(S^{n-1})$ of continuous kernels on
$S^{n-1}$ whose finite-sample Gram matrices belong to $\mathrm{CUT}_\square(\{1, \dots, m\})$
for all $m \ge 1$. -/
def sphereCutPolytope (n : ℕ) : Set (UnitSphere n → UnitSphere n → ℝ) :=
  { K | Continuous (Function.uncurry K) ∧
    ∀ (m : ℕ) (x : Fin m → UnitSphere n), 0 < m →
      Matrix.of (fun i j ↦ K (x i) (x j)) ∈ cutPolytope (Fin m) }

/-- Convexity of $\mathrm{CUT}_\square(S^{n-1})$. -/
theorem convex_sphereCutPolytope (n : ℕ) : Convex ℝ (sphereCutPolytope n) := by
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have huncurry : Function.uncurry (a • K₁ + b • K₂) =
        fun p ↦ a * Function.uncurry K₁ p + b * Function.uncurry K₂ p := by
      ext ⟨x, y⟩
      simp
    rw [huncurry]
    exact (continuous_const.mul hK₁.1).add (continuous_const.mul hK₂.1)
  · intro m x hm
    have hmat : Matrix.of (fun i j ↦ (a • K₁ + b • K₂) (x i) (x j)) =
        a • Matrix.of (fun i j ↦ K₁ (x i) (x j)) + b • Matrix.of (fun i j ↦ K₂ (x i) (x j)) := by
      ext i j
      simp
    rw [hmat]
    exact convex_cutPolytope (Fin m) (hK₁.2 m x hm) (hK₂.2 m x hm) ha hb hab

/-- Every finite sample matrix of a kernel $K \in \mathrm{CUT}_\square(S^{n-1})$ is positive
semidefinite. -/
theorem posSemidef_of_mem_sphereCutPolytope {n : ℕ}
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n)
    {m : ℕ} (hm : 0 < m) (x : Fin m → UnitSphere n) :
    (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef :=
  posSemidef_of_mem_cutPolytope (hK.2 m x hm)

/-- Every kernel $K \in \mathrm{CUT}_\square(S^{n-1})$ satisfies $K(x, x) = 1$ for all
$x \in S^{n-1}$. -/
theorem diag_eq_one_of_mem_sphereCutPolytope {n : ℕ}
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n) (x : UnitSphere n) :
    K x x = 1 :=
  diag_eq_one_of_mem_cutPolytope (hK.2 1 (fun _ ↦ x) Nat.one_pos) 0

/-- Every kernel $K \in \mathrm{CUT}_\square(S^{n-1})$ satisfies $|K(x, y)| \le 1$ for all
$x, y \in S^{n-1}$. -/
theorem abs_le_one_of_mem_sphereCutPolytope {n : ℕ}
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n)
    (x y : UnitSphere n) : |K x y| ≤ 1 :=
  abs_le_one_of_mem_cutPolytope (hK.2 2 ![x, y] Nat.two_pos) 0 1

/-- Any finite-indexed sample matrix $(K(f(x), f(y)))_{x, y \in V}$ of a kernel
$K \in \mathrm{CUT}_\square(S^{n-1})$ belongs to $\mathrm{CUT}_\square(V)$ when $V$ is
nonempty. -/
theorem sample_mem_cutPolytope_of_mem_sphereCutPolytope {n : ℕ}
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n)
    {V : Type*} [Finite V] [Nonempty V] (f : V → UnitSphere n) :
    Matrix.of (fun x y ↦ K (f x) (f y)) ∈ cutPolytope V := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let reindex : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ →ₗ[ℝ] Matrix V V ℝ :=
    { toFun := fun M ↦ M.submatrix e e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem := hK.2 (Fintype.card V) (fun i ↦ f (e.symm i)) Fintype.card_pos
  have himg : reindex (Matrix.of fun i j ↦ K (f (e.symm i)) (f (e.symm j))) ∈
      reindex '' convexHull ℝ (Set.range (cutMatrix (U := Fin (Fintype.card V)))) :=
    Set.mem_image_of_mem _ hmem
  rw [reindex.image_convexHull] at himg
  have hreindex : ∀ M, reindex M = M.submatrix e e := fun _ ↦ rfl
  have heq : reindex (Matrix.of fun i j ↦ K (f (e.symm i)) (f (e.symm j))) =
      Matrix.of (fun x y ↦ K (f x) (f y)) := by
    rw [hreindex]
    ext x y
    simp
  rw [heq] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  refine ⟨fun x ↦ g (e x), ?_⟩
  rw [hreindex]
  ext x y
  simp [cutMatrix]

/-! ### 4. Orthogonally invariant kernels and the factor-revealing problem -/

/-- A kernel $K \colon S^{n-1} \times S^{n-1} \to \mathbb{R}$ is orthogonally invariant if
$K(Tx, Ty) = K(x, y)$ for every orthogonal transformation $T \in \mathrm{O}(n)$ and all
$x, y \in S^{n-1}$. -/
def IsOrthoInvariant (n : ℕ) (K : UnitSphere n → UnitSphere n → ℝ) : Prop :=
  ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x y : UnitSphere n),
    K (T • x) (T • y) = K x y

/-- Two-point transitivity of $\mathrm{O}(n)$ on $S^{n-1}$: any two pairs of unit vectors with
the same inner product are mapped to each other by an orthogonal transformation. -/
theorem exists_ortho_apply_eq_of_inner_eq {n : ℕ} {x y x' y' : UnitSphere n}
    (h : ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ =
      ⟪(x' : EuclideanSpace ℝ (Fin n)), (y' : EuclideanSpace ℝ (Fin n))⟫) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      T • x = x' ∧ T • y = y' := by
  obtain ⟨T₁, hT₁⟩ :=
    MulAction.exists_smul_eq (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) x x'
  have hx' : T₁ (x : EuclideanSpace ℝ (Fin n)) = (x' : EuclideanSpace ℝ (Fin n)) := by
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hT₁
  let z : EuclideanSpace ℝ (Fin n) := T₁ (y : EuclideanSpace ℝ (Fin n))
  have hz_norm : ‖z‖ = ‖(y' : EuclideanSpace ℝ (Fin n))‖ := by
    simp [z]
  have hxz : ⟪(x' : EuclideanSpace ℝ (Fin n)), z⟫ =
      ⟪(x' : EuclideanSpace ℝ (Fin n)), (y' : EuclideanSpace ℝ (Fin n))⟫ := by
    calc ⟪(x' : EuclideanSpace ℝ (Fin n)), z⟫
        = ⟪T₁ (x : EuclideanSpace ℝ (Fin n)), T₁ (y : EuclideanSpace ℝ (Fin n))⟫ := by
          rw [← hx']
      _ = ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ :=
          T₁.inner_map_map _ _
      _ = ⟪(x' : EuclideanSpace ℝ (Fin n)), (y' : EuclideanSpace ℝ (Fin n))⟫ := h
  let R := (ℝ ∙ (z - (y' : EuclideanSpace ℝ (Fin n))))ᗮ.reflection
  have hRz : R z = (y' : EuclideanSpace ℝ (Fin n)) :=
    Submodule.reflection_sub_of_inner_comm hz_norm (real_inner_comm _ _)
  have hx'_orth : (x' : EuclideanSpace ℝ (Fin n)) ∈
      (ℝ ∙ (z - (y' : EuclideanSpace ℝ (Fin n))))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hxz, sub_self]
  have hRx' : R (x' : EuclideanSpace ℝ (Fin n)) = (x' : EuclideanSpace ℝ (Fin n)) :=
    Submodule.reflection_mem_subspace_eq_self hx'_orth
  refine ⟨T₁.trans R, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.trans_apply, hx', hRx']
  · simp only [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.trans_apply]
    exact hRz

/-- The first standard basis vector $e_0 \in S^{n-1}$ for $n \ge 2$. -/
noncomputable def stdSphereVec₀ {n : ℕ} (hn : 2 ≤ n) : UnitSphere n :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩

/-- The unit vector $v_t = t e_0 + \sqrt{1 - t^2}\, e_1 \in S^{n-1}$ for $n \ge 2$ and
$t \in [-1, 1]$. -/
noncomputable def stdSphereVec₁ {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    UnitSphere n :=
  ⟨toLp 2 fun i : Fin n ↦
      if i = ⟨0, by omega⟩ then t
      else if i = ⟨1, by omega⟩ then Real.sqrt (1 - t ^ 2)
      else 0, by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := h01.symm
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨1, by omega⟩,
        (if i = ⟨0, by omega⟩ then t
          else if i = ⟨1, by omega⟩ then Real.sqrt (1 - t ^ 2) else 0) *
          (if i = ⟨0, by omega⟩ then t
            else if i = ⟨1, by omega⟩ then Real.sqrt (1 - t ^ 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi0, hi1]
    simp only [↓reduceIte, h10, hrest, add_zero]
    nlinarith [Real.sq_sqrt h1t]⟩

private lemma inner_stdSphereVec {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ⟪(stdSphereVec₀ hn : EuclideanSpace ℝ (Fin n)),
      (stdSphereVec₁ hn ht : EuclideanSpace ℝ (Fin n))⟫ = t := by
  simp only [stdSphereVec₀, stdSphereVec₁, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The univariate profile $t \mapsto K(e_0, t e_0 + \sqrt{1 - t^2}\, e_1)$ on $[-1, 1]$ of a
kernel $K \colon S^{n-1} \times S^{n-1} \to \mathbb{R}$ for $n \ge 2$ (extended by $0$ outside
$[-1, 1]$ or for $n < 2$). -/
noncomputable def kernelProfile (n : ℕ) (K : UnitSphere n → UnitSphere n → ℝ) (t : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ t ∈ Set.Icc (-1 : ℝ) 1 then
    K (stdSphereVec₀ h.1) (stdSphereVec₁ h.1 h.2)
  else
    0

/-- Evaluation of `kernelProfile n K t` for $n \ge 2$ and $t \in [-1, 1]$. -/
@[simp]
theorem kernelProfile_apply {n : ℕ} (hn : 2 ≤ n) (K : UnitSphere n → UnitSphere n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    kernelProfile n K t = K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) := by
  unfold kernelProfile
  rw [dite_eq_left ⟨hn, ht⟩]

/-- For $n \ge 2$, every orthogonally invariant kernel
$K \colon S^{n-1} \times S^{n-1} \to \mathbb{R}$ depends only on the inner product:
$K(x, y) = K(x \cdot y)$ for all $x, y \in S^{n-1}$. -/
theorem kernelProfile_inner_eq {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : IsOrthoInvariant n K) (x y : UnitSphere n) :
    K x y = kernelProfile n K
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  have ht := UnitSphere.inner_mem_Icc x y
  have hprof : kernelProfile n K
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ =
      K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) := by
    unfold kernelProfile
    rw [dite_eq_left ⟨hn, ht⟩]
  obtain ⟨T, hTx, hTy⟩ := exists_ortho_apply_eq_of_inner_eq (inner_stdSphereVec hn ht)
  calc K x y
      = K (T • stdSphereVec₀ hn) (T • stdSphereVec₁ hn ht) := by rw [hTx, hTy]
    _ = K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) := hK T _ _
    _ = kernelProfile n K
          ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := hprof.symm

/-! ### 5. Main optimization problem and upper bound -/

/-- Feasibility of a pair $(K, \alpha)$ in the factor-revealing convex optimization problem for
the $n$-dimensional maximum-cut integrality ratio: $K \in \mathrm{CUT}_\square(S^{n-1})$ is
orthogonally invariant and $1 - K(t) \ge \alpha(1 - t)$ for all $t \in [-1, 1]$. -/
def IsMainFeasible (n : ℕ) (K : UnitSphere n → UnitSphere n → ℝ) (α : ℝ) : Prop :=
  K ∈ sphereCutPolytope n ∧ IsOrthoInvariant n K ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, α * (1 - t) ≤ 1 - kernelProfile n K t

/-- The optimal value of the factor-revealing optimization problem for the $n$-dimensional
maximum-cut integrality ratio. -/
noncomputable def mainOptValue (n : ℕ) : ℝ :=
  sSup { α : ℝ | ∃ K, IsMainFeasible n K α }

/-- The constant-$1$ kernel with $\alpha = 0$ is feasible for every dimension $n$. -/
theorem isMainFeasible_const_one (n : ℕ) :
    IsMainFeasible n (fun _ _ ↦ 1) 0 := by
  refine ⟨⟨continuous_const, fun m _ _ ↦ ?_⟩, fun _ _ _ ↦ rfl, fun t ht ↦ ?_⟩
  · refine subset_convexHull ℝ _ ⟨fun _ ↦ true, ?_⟩
    ext i j
    simp [cutMatrix]
  · simp only [zero_mul, kernelProfile]
    split_ifs <;> norm_num

/-- Upper bound direction of the factor-revealing theorem: for $n \ge 2$, every feasible value
$\alpha$ satisfies $\alpha \le \alpha_n$. -/
theorem main_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} {α : ℝ} (hfeas : IsMainFeasible n K α) :
    α ≤ integralityRatio n := by
  have hn1 : 1 ≤ n := by omega
  refine le_csInf (integralityRatio_set_nonempty hn1) ?_
  rintro _ ⟨m, A, hm, hA, hsdpn, rfl⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [le_div_iff₀ hsdpn]
  obtain ⟨f, hf⟩ := exists_eq_sdp hn1 A
  have hM_mem : Matrix.of (fun i j ↦ K (f i) (f j)) ∈ cutPolytope (Fin m) :=
    sample_mem_cutPolytope_of_mem_sphereCutPolytope hfeas.1 f
  have hcut_le : ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - K (f i) (f j)) ≤ sdp 1 A := by
    have hsub : Set.range (cutMatrix (U := Fin m)) ⊆
        { N : Matrix (Fin m) (Fin m) ℝ |
          ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - N i j) ≤ sdp 1 A } := by
      rintro _ ⟨g, rfl⟩
      let ug : Fin m → UnitSphere 1 := fun i ↦ signUnitVec1 (g i)
      have hle := le_sdp 1 A ug
      simp only [Set.mem_ofPred_eq, cutMatrix, Matrix.of_apply]
      convert hle using 3 with i _ j _
      simp only [ug, inner_signUnitVec1]
    have hconv : Convex ℝ { N : Matrix (Fin m) (Fin m) ℝ |
        ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - N i j) ≤ sdp 1 A } := by
      intro N₁ hN₁ N₂ hN₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hN₁ hN₂ ⊢
      have hdecomp : ∀ i j : Fin m,
          A i j * (1 - (a * N₁ i j + b * N₂ i j)) =
            a * (A i j * (1 - N₁ i j)) + b * (A i j * (1 - N₂ i j)) := by
        intro i j
        calc A i j * (1 - (a * N₁ i j + b * N₂ i j))
            = A i j * ((a + b) - (a * N₁ i j + b * N₂ i j)) := by rw [hab]
          _ = a * (A i j * (1 - N₁ i j)) + b * (A i j * (1 - N₂ i j)) := by ring
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc a * ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - N₁ i j) +
              b * ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - N₂ i j)
          ≤ a * sdp 1 A + b * sdp 1 A :=
            add_le_add (mul_le_mul_of_nonneg_left hN₁ ha) (mul_le_mul_of_nonneg_left hN₂ hb)
        _ = (a + b) * sdp 1 A := by ring
        _ = sdp 1 A := by rw [hab, one_mul]
    exact convexHull_min hsub hconv hM_mem
  calc α * sdp n A
      = α * ∑ i : Fin m, ∑ j : Fin m,
          A i j * (1 - ⟪(f i : EuclideanSpace ℝ (Fin n)), (f j : EuclideanSpace ℝ (Fin n))⟫) := by
        rw [hf]
    _ = ∑ i : Fin m, ∑ j : Fin m,
          A i j * (α * (1 - ⟪(f i : EuclideanSpace ℝ (Fin n)),
            (f j : EuclideanSpace ℝ (Fin n))⟫)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, A i j * (1 - K (f i) (f j)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [kernelProfile_inner_eq hn hfeas.2.1 (f i) (f j)]
        exact mul_le_mul_of_nonneg_left
          (hfeas.2.2 _ (UnitSphere.inner_mem_Icc (f i) (f j))) (hA i j)
    _ ≤ sdp 1 A := hcut_le

/-- For every $n \ge 2$, the optimal value of the factor-revealing problem satisfies
$\mathrm{mainOptValue}(n) \le \alpha_n$. -/
theorem mainOptValue_le_integralityRatio {n : ℕ} (hn : 2 ≤ n) :
    mainOptValue n ≤ integralityRatio n :=
  csSup_le ⟨0, _, isMainFeasible_const_one n⟩ fun _ ⟨_, hfeas⟩ ↦ main_upper_bound hn hfeas

end Papers.arxiv_1808_02346
