module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01053.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import PaperLib.LinearAlgebra.Matrix.SpectralPart
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Supporting Lemmas and Fixed-Penalty Floor for APM / APM-C

Formalizes the Frobenius inner-product identities, matrix KKT saddle-point characterization,
gossip-operator spectral coercivity, bounded KKT multiplier existence, quadratic recurrence bound,
and fixed-penalty consensus/suboptimality floor from `APM.tex` (Huan Li, Cong Fang, Wotao Yin,
and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With Increasing Penalty
Parameters*, arXiv:1810.01053).

## Main declarations

- **Frobenius inner-product identities**: `two_mul_frobenius_inner_sub_same`,
  `two_mul_frobenius_inner_sub_four`.
- **Matrix KKT pairs & Lagrangian gap**: `IsMatrixKKTPair`, `isMatrixKKTPair_iff_saddle`,
  `lagrangian_gap_nonneg_of_isMatrixKKTPair`.
- **Gossip-operator coercivity & bounded KKT multipliers**:
  `gossipSqrt_nonneg`, `gossipSqrt_le_one`, `frobenius_norm_gossipSqrt_mul_le`,
  `gossipSqrt_mul_consensusMat`, `norm_consensusProj_mul_le_div_sqrt`,
  `gossipSqrt_mul_eq_zero_iff`, `isMatrixKKTPair_neg_aggSmoothGrad_consensusProj`,
  `exists_isMatrixKKTPair_consensusProj`, `exists_isMatrixKKTPair_gossipSqrt_smooth`,
  `exists_isMatrixKKTPair_gossipSqrt_total`.
- **Recurrence bound & fixed-penalty floor**: `schmidt_le_roux_bach_bound`,
  `fixed_penalty_consensus_and_obj_bounds`.

## Source correspondence

Read against `APM.tex`:
- Section II-C.1: `fixed_penalty_consensus_and_obj_bounds`.
- Lemma 1: `two_mul_frobenius_inner_sub_same`, `two_mul_frobenius_inner_sub_four`.
- Lemma 2: `isMatrixKKTPair_neg_aggSmoothGrad_consensusProj`,
  `exists_isMatrixKKTPair_consensusProj`, `exists_isMatrixKKTPair_gossipSqrt_smooth`,
  `exists_isMatrixKKTPair_gossipSqrt_total`.
- Lemma 3: `lagrangian_gap_nonneg_of_isMatrixKKTPair`.
- Lemma 4: `norm_consensusProj_mul_le_div_sqrt`, `gossipSqrt_mul_eq_zero_iff`.
- Lemma 5: `schmidt_le_roux_bach_bound`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### Supporting Lemmas and Fixed-Penalty Floor -/

section SupportingLemmas

/-- Lemma 1 (`APM.tex:921–929`), three-point Frobenius inner-product identity:
`2 ⟪x - z, y - z⟫ = ‖x - z‖² + ‖y - z‖² - ‖x - y‖²`. -/
theorem two_mul_frobenius_inner_sub_same {m n : ℕ} (x y z : Matrix (Fin m) (Fin n) ℝ) :
    2 * ⟪x - z, y - z⟫_ℝ = ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have h := norm_sub_sq_real (x - z) (y - z)
  rw [show (x - z) - (y - z) = x - y by abel] at h
  linarith

/-- Lemma 1 (`APM.tex:921–929`), four-point Frobenius inner-product identity:
`2 ⟪x - z, y - w⟫ = ‖y - z‖² - ‖w - z‖² + ‖x - w‖² - ‖x - y‖²`. -/
theorem two_mul_frobenius_inner_sub_four {m n : ℕ} (x y z w : Matrix (Fin m) (Fin n) ℝ) :
    2 * ⟪x - z, y - w⟫_ℝ =
      ‖y - z‖ ^ 2 - ‖w - z‖ ^ 2 + ‖x - w‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have h1 := norm_sub_sq_real (x - z) (w - z)
  have h2 := norm_sub_sq_real (x - z) (y - z)
  rw [show (x - z) - (w - z) = x - w by abel] at h1
  rw [show (x - z) - (y - z) = x - y by abel] at h2
  have h3 : ⟪x - z, y - w⟫_ℝ = ⟪x - z, y - z⟫_ℝ - ⟪x - z, w - z⟫_ℝ := by
    rw [show y - w = (y - z) - (w - z) by abel, inner_sub_right]
  linarith

/-- Matrix KKT pair predicate for `min_x Φ(x) s.t. A * x = 0`: primal feasibility `A * xStar = 0`
and Lagrangian optimality `∀ x, Φ xStar ≤ Φ x + ⟪lamStar, A * x⟫_ℝ`. -/
@[expose]
def IsMatrixKKTPair {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A * xStar = 0 ∧ ∀ x, Φ xStar ≤ Φ x + ⟪lamStar, A * x⟫_ℝ

theorem isMatrixKKTPair_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) :
    IsMatrixKKTPair Φ A xStar lamStar ↔
      A * xStar = 0 ∧ ∀ x, Φ xStar ≤ Φ x + ⟪lamStar, A * x⟫_ℝ := by
  exact Iff.rfl

@[simp, grind =]
theorem isMatrixKKTPair_iff {m n : ℕ} {Φ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {xStar lamStar : Matrix (Fin m) (Fin n) ℝ} :
    IsMatrixKKTPair Φ A xStar lamStar ↔
      A * xStar = 0 ∧ ∀ x, Φ xStar ≤ Φ x + ⟪lamStar, A * x⟫_ℝ := by
  exact Iff.rfl

/-- Equivalence between `IsMatrixKKTPair` and the minimax saddle-point inequality for the ordinary
Lagrangian `L(x, lam) = Φ x + ⟪lam, A * x⟫_ℝ`. -/
theorem isMatrixKKTPair_iff_saddle {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) :
    IsMatrixKKTPair Φ A xStar lamStar ↔
      (∀ lam, Φ xStar + ⟪lam, A * xStar⟫_ℝ ≤ Φ xStar + ⟪lamStar, A * xStar⟫_ℝ) ∧
        (∀ x, Φ xStar + ⟪lamStar, A * xStar⟫_ℝ ≤ Φ x + ⟪lamStar, A * x⟫_ℝ) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨fun lam ↦ by simp [hfeas], fun x ↦ by simpa [hfeas] using hmin x⟩
  · rintro ⟨hmax, hmin⟩
    have hax : A * xStar = 0 := by
      have h := hmax (lamStar + A * xStar)
      rw [inner_add_left, real_inner_self_eq_norm_sq] at h
      have hsq : ‖A * xStar‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨hax, fun x ↦ ?_⟩
    simpa [hax] using hmin x

/-- Lemma 3 (`APM.tex:942–944`): for any KKT pair `(xStar, lamStar)` of
`min Φ(x)` subject to `A * x = 0`, `0 ≤ Φ x - Φ xStar + ⟪lamStar, A * x⟫_ℝ` holds for every
`x`. -/
theorem lagrangian_gap_nonneg_of_isMatrixKKTPair {m n : ℕ}
    {Φ : Matrix (Fin m) (Fin n) ℝ → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair Φ A xStar lamStar) (x : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ Φ x - Φ xStar + ⟪lamStar, A * x⟫_ℝ := by
  linarith [hkkt.2 x]

theorem gossipSqrt_nonneg {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (0 : Matrix (Fin m) (Fin m) ℝ) ≤ gossipSqrt W :=
  CFC.sqrt_nonneg (1 - W)

theorem gossipSqrt_le_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) :
    gossipSqrt W ≤ 1 := by
  set U := gossipSqrt W
  have hUh : U.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (gossipSqrt_isSymm W)
  have h1Uh : (1 - U).IsHermitian := Matrix.isHermitian_one.sub hUh
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1Uh fun v ↦ ?_
  let V : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hV_norm : ‖V‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hUV_eq : U.toEuclideanLin V = WithLp.toLp 2 (U *ᵥ v) := by
    ext i; simp [V, Matrix.toLpLin_apply]
  have hUUV_eq : U.toEuclideanLin (U.toEuclideanLin V) = WithLp.toLp 2 ((1 - W) *ᵥ v) := by
    have h1 : U.toEuclideanLin (WithLp.toLp 2 (U *ᵥ v)) = WithLp.toLp 2 (U *ᵥ (U *ᵥ v)) := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hUV_eq, h1, Matrix.mulVec_mulVec, gossipSqrt_mul_self hnet]
  have hUV_sq : ‖U.toEuclideanLin V‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hUh) V (U.toEuclideanLin V),
      hUUV_eq, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [V]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hV_norm]
    have hW_psd : W.PosSemidef := Matrix.LE.le.posSemidef hnet.2.2.1
    have hWv : 0 ≤ v ⬝ᵥ (W *ᵥ v) := by
      simpa [star_trivial] using hW_psd.dotProduct_mulVec_nonneg v
    linarith
  have hUV_norm : ‖U.toEuclideanLin V‖ ≤ ‖V‖ :=
    le_of_sq_le_sq hUV_sq (norm_nonneg V)
  have hle : v ⬝ᵥ (U *ᵥ v) ≤ v ⬝ᵥ v := by
    have hinner : v ⬝ᵥ (U *ᵥ v) = ⟪V, U.toEuclideanLin V⟫_ℝ := by
      rw [hUV_eq, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hcs : ⟪V, U.toEuclideanLin V⟫_ℝ ≤ ‖V‖ * ‖U.toEuclideanLin V‖ :=
      real_inner_le_norm V (U.toEuclideanLin V)
    have hmul : ‖V‖ * ‖U.toEuclideanLin V‖ ≤ ‖V‖ * ‖V‖ :=
      mul_le_mul_of_nonneg_left hUV_norm (norm_nonneg V)
    linarith [hV_norm, sq ‖V‖]
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

theorem frobenius_norm_gossipSqrt_mul_le {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖gossipSqrt W * x‖ ≤ ‖x‖ := by
  have hsq : ‖gossipSqrt W * x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_mul_matrix_left, gossipSqrt_isSymm W,
      ← Matrix.mul_assoc, gossipSqrt_mul_self hnet]
    have hW_psd : W.PosSemidef := Matrix.LE.le.posSemidef hnet.2.2.1
    have hWx_nonneg : 0 ≤ ⟪x, W * x⟫_ℝ := by
      have h := hW_psd.inner_kronIdMap_nonneg (matrixPiLpEquiv m n x)
      rwa [← matrixPiLpEquiv_mul, matrixPiLpEquiv_inner] at h
    have hsub : ⟪x, (1 - W) * x⟫_ℝ = ‖x‖ ^ 2 - ⟪x, W * x⟫_ℝ := by
      rw [Matrix.sub_mul, Matrix.one_mul, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg x)

theorem gossipSqrt_mul_consensusMat {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W)
    (u : EuclideanSpace ℝ (Fin n)) :
    gossipSqrt W * consensusMat m u = 0 := by
  have hsq : ‖gossipSqrt W * consensusMat m u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_mul_matrix_left, gossipSqrt_isSymm W,
      ← Matrix.mul_assoc, gossipSqrt_mul_self hnet]
    have h1Wc : (1 - W) * consensusMat m u = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have h1W : ∀ k, ∑ r, (1 - W) k r = 0 := fun k ↦ by
        have hmul : (1 - W) *ᵥ (fun _ ↦ 1) = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hnet.2.2.2.2, sub_self]
        have hk := congrFun hmul k
        simpa [Matrix.mulVec, dotProduct] using hk
      simp only [consensusMat_apply, ← Finset.sum_mul, h1W i, zero_mul]
    rw [h1Wc, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma rayleigh_one_sub_ge_of_sum_eq_zero {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hnet : IsNetworkWeightMatrix G W) (hgap : secondSingularValue hnet.1 hm < 1)
    {y : Fin m → ℝ} (hy : ∑ i, y i = 0) :
    (1 - secondSingularValue hnet.1 hm) * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 - W) *ᵥ y) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hWh := Matrix.isHermitian_iff_isSymm.mpr hnet.1
  let hW_ev := hWh.eigenvectorBasis
  let hW_vals := hWh.eigenvalues
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let Y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
  let R : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Matrix.consensusUnitVec (Fin m))
  have hRY : ⟪R, Y⟫_ℝ = 0 := by
    simp only [R, Y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.consensusUnitVec_apply]
    rw [← Finset.sum_mul, hy, zero_mul]
  have hWR : W.toEuclideanLin R = R := by
    ext i
    have h1 : W *ᵥ (fun _ : Fin m ↦ (1 : ℝ)) = fun _ ↦ 1 := hnet.2.2.2.2
    have hcu : ∀ k : Fin m, Matrix.consensusUnitVec (Fin m) k =
        (Real.sqrt (Fintype.card (Fin m)))⁻¹ := fun k ↦ Matrix.consensusUnitVec_apply k
    have hWr : (W *ᵥ Matrix.consensusUnitVec (Fin m)) i = Matrix.consensusUnitVec (Fin m) i := by
      have hmul := congrFun (congrArg ((Real.sqrt (Fintype.card (Fin m)))⁻¹ • ·) h1) i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct] at hmul ⊢
      simp_rw [hcu, ← Finset.sum_mul]
      simpa [mul_comm] using hmul
    simpa [R, Matrix.toLpLin_apply] using hWr
  have hR_coord : ∀ j : Fin (Fintype.card (Fin m)), 1 ≤ j.val → ⟪hW_ev (e j), R⟫_ℝ = 0 :=
    fun j hj ↦ by
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hWh) (hW_ev (e j)) R
      rw [hWh.toEuclideanLin_eigenvectorBasis, hWR, inner_smul_left, conj_trivial,
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh] at hsym
      have hj_lt : hWh.eigenvalues₀ j < 1 :=
        (hWh.eigenvalues₀_antitone (Fin.le_def.mpr hj)).trans_lt hgap
      have hcoeff : (hWh.eigenvalues₀ j - 1) * ⟪hW_ev (e j), R⟫_ℝ = 0 := by
        change hWh.eigenvalues₀ j * ⟪hW_ev (e j), R⟫_ℝ = ⟪hW_ev (e j), R⟫_ℝ at hsym
        linarith
      exact (mul_eq_zero.mp hcoeff).resolve_left (sub_ne_zero.mpr hj_lt.ne)
  have h0_lt_card : 0 < Fintype.card (Fin m) := by simp; omega
  let j0 : Fin (Fintype.card (Fin m)) := ⟨0, h0_lt_card⟩
  have hR_repr : R = ⟪hW_ev (e j0), R⟫_ℝ • hW_ev (e j0) := by
    have hfull := (hW_ev.sum_repr' R).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e j0))] at hfull
    have hrest : ∑ k ∈ Finset.univ.erase (e j0), ⟪hW_ev k, R⟫_ℝ • hW_ev k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ := e.surjective k
      have hj_ne : j ≠ j0 := fun h ↦ by simp [h] at hk
      have hj_pos : 1 ≤ j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj_ne)
      rw [hR_coord j hj_pos, zero_smul]
    rw [hrest, add_zero] at hfull
    exact hfull
  have hR_norm : ‖R‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
    have hself : Matrix.consensusUnitVec (Fin m) ⬝ᵥ Matrix.consensusUnitVec (Fin m) = 1 :=
      Matrix.consensusUnitVec_dotProduct_self
    simp only [R, Real.norm_eq_abs, sq_abs]
    simpa [dotProduct, sq] using hself
  have hcoeff_ne : ⟪hW_ev (e j0), R⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hR_repr
    rw [hR_repr, norm_zero] at hR_norm
    norm_num at hR_norm
  have hY0 : ⟪hW_ev (e j0), Y⟫_ℝ = 0 := by
    have hinner := hRY
    rw [hR_repr, inner_smul_left, conj_trivial] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left hcoeff_ne
  have hy_norm : y ⬝ᵥ y = ∑ j : Fin (Fintype.card (Fin m)), ⟪hW_ev (e j), Y⟫_ℝ ^ 2 := by
    have h1 := (hW_ev.sum_sq_norm_inner_right Y).symm
    have h2 : ‖Y‖ ^ 2 = y ⬝ᵥ y := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← h2, h1, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hy_quad : y ⬝ᵥ ((1 - W) *ᵥ y) =
      ∑ j : Fin (Fintype.card (Fin m)), (1 - hWh.eigenvalues₀ j) * ⟪hW_ev (e j), Y⟫_ℝ ^ 2 := by
    let subOp : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearMap.id - W.toEuclideanLin
    have h1 : y ⬝ᵥ ((1 - W) *ᵥ y) = ⟪Y, subOp Y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [subOp, LinearMap.sub_apply, LinearMap.id_apply, Y, Matrix.toLpLin_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_dotProduct, WithLp.ofLp_sub]
      rw [dotProduct_comm (W *ᵥ y) y]
    have hlin : subOp Y =
        ∑ k : Fin m, ((1 - hW_vals k) * ⟪hW_ev k, Y⟫_ℝ) • hW_ev k := by
      conv_lhs => rw [← hW_ev.sum_repr' Y, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [subOp, LinearMap.sub_apply, LinearMap.id_apply, map_smul]
      rw [show W.toEuclideanLin (hW_ev k) = (hW_vals k) • hW_ev k from
        hWh.toEuclideanLin_eigenvectorBasis k]
      rw [smul_sub, smul_smul, ← sub_smul]
      congr 1
      ring
    have hrepY : Y = ∑ k : Fin m, ⟪hW_ev k, Y⟫_ℝ • hW_ev k := (hW_ev.sum_repr' Y).symm
    have horth_sum : ∀ k : Fin m,
        ⟪hW_ev k, ∑ l : Fin m, ((1 - hW_vals l) * ⟪hW_ev l, Y⟫_ℝ) • hW_ev l⟫_ℝ =
          (1 - hW_vals k) * ⟪hW_ev k, Y⟫_ℝ := fun k ↦ by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, hW_ev.inner_eq_one k, mul_one]
      · intro l _ hlk
        rw [inner_smul_right, hW_ev.orthonormal.2 hlk.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    calc y ⬝ᵥ ((1 - W) *ᵥ y)
        = ⟪Y, subOp Y⟫_ℝ := h1
      _ = ⟪∑ k : Fin m, ⟪hW_ev k, Y⟫_ℝ • hW_ev k,
            ∑ l : Fin m, ((1 - hW_vals l) * ⟪hW_ev l, Y⟫_ℝ) • hW_ev l⟫_ℝ := by
          rw [hlin, ← hrepY]
      _ = ∑ k : Fin m, ⟪⟪hW_ev k, Y⟫_ℝ • hW_ev k,
            ∑ l : Fin m, ((1 - hW_vals l) * ⟪hW_ev l, Y⟫_ℝ) • hW_ev l⟫_ℝ := sum_inner _ _ _
      _ = ∑ k : Fin m, (1 - hW_vals k) * ⟪hW_ev k, Y⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_left, conj_trivial, horth_sum k]
          ring
      _ = ∑ j : Fin (Fintype.card (Fin m)), (1 - hWh.eigenvalues₀ j) * ⟪hW_ev (e j), Y⟫_ℝ ^ 2 := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have heig_j : hW_vals (e j) = hWh.eigenvalues₀ j :=
            Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh j
          rw [heig_j]
  rw [hy_norm, hy_quad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · have hj_eq : j = j0 := Fin.ext hj0
    rw [hj_eq, hY0]; simp
  · have h1_le : (⟨1, by simp; omega⟩ : Fin (Fintype.card (Fin m))) ≤ j :=
      Fin.le_def.mpr hj_pos
    have hle_eig : hWh.eigenvalues₀ j ≤ secondSingularValue hnet.1 hm := by
      rw [secondSingularValue_def]
      exact hWh.eigenvalues₀_antitone h1_le
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Lemma 4 (`APM.tex:947–949`): under `IsGossipWeightMatrix G W hm`, the
consensus-projection residual is bounded by the gossip-square-root residual:
`‖Π * x‖ ≤ ‖U * x‖ / √(1 - σ₂(W))` for every `x`. -/
theorem norm_consensusProj_mul_le_div_sqrt {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤
      ‖gossipSqrt W * x‖ / Real.sqrt (1 - secondSingularValue hg.isNetworkWeightMatrix.1 hm) := by
  have hnet := hg.isNetworkWeightMatrix
  have hgap := hg.secondSingularValue_lt_one
  have hm0 : 0 < m := by omega
  have hgap_pos : 0 < 1 - secondSingularValue hnet.1 hm := sub_pos.mpr hgap
  have hsq : (1 - secondSingularValue hnet.1 hm) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 ≤
      ‖gossipSqrt W * x‖ ^ 2 := by
    let xbar := Matrix.consensusProjMatrix (Fin m) * x
    have hU_eq : gossipSqrt W * x = gossipSqrt W * xbar := by
      have hx_split : x = xbar + consensusMat m (rowAvg x) := by
        rw [show xbar = x - consensusMat m (rowAvg x) from consensusProjMatrix_mul_eq hm0 x]; abel
      conv_lhs => rw [hx_split, Matrix.mul_add, gossipSqrt_mul_consensusMat hnet, add_zero]
    rw [hU_eq]
    have hnorm_xbar : ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 = ‖xbar‖ ^ 2 := rfl
    have hnorm_Ux : ‖gossipSqrt W * xbar‖ ^ 2 = ⟪xbar, (1 - W) * xbar⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_mul_matrix_left, gossipSqrt_isSymm W,
        ← Matrix.mul_assoc, gossipSqrt_mul_self hnet]
    rw [hnorm_xbar, hnorm_Ux]
    have hsum_col : ∀ j : Fin n, ∑ i : Fin m, xbar i j = 0 := fun j ↦ by
      have h1 : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ (Matrix.consensusProjMatrix (Fin m) *ᵥ fun i ↦ x i j) =
          0 := Matrix.const_dotProduct_consensusProjMatrix 1 _
      simpa [dotProduct, xbar, Matrix.mul_apply, Matrix.mulVec] using h1
    have hcol_norm : ‖xbar‖ ^ 2 = ∑ j : Fin n, (fun i ↦ xbar i j) ⬝ᵥ (fun i ↦ xbar i j) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      rfl
    have hcol_quad : ⟪xbar, (1 - W) * xbar⟫_ℝ =
        ∑ j : Fin n, (fun i ↦ xbar i j) ⬝ᵥ ((1 - W) *ᵥ fun i ↦ xbar i j) := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]
    rw [hcol_norm, hcol_quad, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact rayleigh_one_sub_ge_of_sum_eq_zero hm hnet hgap (hsum_col j)
  have hle_mul : Real.sqrt (1 - secondSingularValue hnet.1 hm) *
      ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤ ‖gossipSqrt W * x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hgap_pos.le]
    exact hsq
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hgap_pos)).mpr (by linarith)

theorem gossipSqrt_mul_eq_zero_iff {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    gossipSqrt W * x = 0 ↔ Matrix.consensusProjMatrix (Fin m) * x = 0 := by
  constructor
  · intro h
    have hle := norm_consensusProj_mul_le_div_sqrt hg x
    rw [h, norm_zero, zero_div] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · intro h
    have hm0 : 0 < m := by omega
    obtain ⟨u, rfl⟩ := (consensusProjMatrix_mul_eq_zero_iff hm0 x).mp h
    exact gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix u

/-- Helper: if `xStar₀` globally minimizes `u ↦ ∑ i, f i u` with gradient `g`, then
`∑ i, g i xStar₀ = 0`, and `consensusProjMatrix * aggSmoothGrad g xStar = aggSmoothGrad g xStar`. -/
private lemma aggSmoothGrad_consensusProj_eq_self {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀) :
    ∑ i, g i xStar₀ = 0 ∧
      Matrix.consensusProjMatrix (Fin m) * aggSmoothGrad g (consensusMat m xStar₀) =
        aggSmoothGrad g (consensusMat m xStar₀) := by
  have hsum_conv : ConvexOn ℝ Set.univ (fun u ↦ ∑ i, f i u) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hconv i).2 (mem_univ u) (mem_univ v) ha hb hab
  have hsum_grad : ∀ u, HasGradientAt (fun z ↦ ∑ i, f i z) (∑ i, g i u) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i u)
    have hclm : ∑ i : Fin m, innerSL ℝ (g i u) = innerSL ℝ (∑ i : Fin m, g i u) := by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner]
    rw [hclm] at hs
    have hfn : (∑ i : Fin m, f i) = fun z ↦ ∑ i, f i z := by
      ext z; simp [Finset.sum_apply]
    rwa [hfn] at hs
  have hsum0 : ∑ i, g i xStar₀ = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hsum_conv hsum_grad xStar₀).mp hmin
  refine ⟨hsum0, ?_⟩
  ext i j
  by_cases hm0 : m = 0
  · subst hm0; exact Fin.elim0 i
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [consensusProjMatrix_mul_eq hm_pos]
    have havg : rowAvg (aggSmoothGrad g (consensusMat m xStar₀)) = 0 := by
      ext l
      rw [rowAvg_apply]
      have hsum_l : ∑ i : Fin m, aggSmoothGrad g (consensusMat m xStar₀) i l = 0 := by
        have hrow : ∀ i : Fin m, aggSmoothGrad g (consensusMat m xStar₀) i l = g i xStar₀ l :=
          fun _ ↦ rfl
        simp_rw [hrow]
        have heval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v l) hsum0
        simpa [WithLp.ofLp_sum, Finset.sum_apply] using heval
      rw [hsum_l, mul_zero]
      rfl
    simp [havg, consensusMat_apply]

/-- Explicit consensus-projection KKT multiplier: under `IsSmoothStronglyConvexFamily μ L f g`
and `xStar₀` minimizing `u ↦ ∑ i, f i u`, `lamStar = -aggSmoothGrad g (consensusMat m xStar₀)`
forms a KKT pair with `xStar = consensusMat m xStar₀` for `Π * x = 0`. -/
theorem isMatrixKKTPair_neg_aggSmoothGrad_consensusProj {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀) :
    let xStar := consensusMat m xStar₀
    IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar
      (-aggSmoothGrad g xStar) := by
  let xStar := consensusMat m xStar₀
  have hg : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfam.2.2.2 i).hasFDerivAt x)
  have hconv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    have h := (hfam.2.2.1 i).mono hfam.1
    rwa [strongConvexOn_zero] at h
  have ⟨_, hproj_eq⟩ := aggSmoothGrad_consensusProj_eq_self hg hconv hmin
  refine ⟨consensusProjMatrix_mul_consensusMat xStar₀, fun x ↦ ?_⟩
  have htan := aggSmoothObj_tangent_lower_bound hfam xStar x
  have hnn : 0 ≤ μ / 2 * ‖x - xStar‖ ^ 2 :=
    mul_nonneg (div_nonneg hfam.1 zero_le_two) (sq_nonneg _)
  have hinner : ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ =
      -⟪-aggSmoothGrad g xStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ := by
    have hfeas : Matrix.consensusProjMatrix (Fin m) * xStar = 0 :=
      consensusProjMatrix_mul_consensusMat xStar₀
    calc ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ
        = ⟪Matrix.consensusProjMatrix (Fin m) * aggSmoothGrad g xStar, x - xStar⟫_ℝ := by
          rw [hproj_eq]
      _ = ⟪aggSmoothGrad g xStar,
          (Matrix.consensusProjMatrix (Fin m))ᵀ * (x - xStar)⟫_ℝ :=
          frobenius_inner_mul_matrix_left _ _ _
      _ = ⟪aggSmoothGrad g xStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ := by
          rw [Matrix.transpose_consensusProjMatrix, Matrix.mul_sub, hfeas, sub_zero]
      _ = -⟪-aggSmoothGrad g xStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ := by
          simp
  linarith

/-- Lemma 2 (`APM.tex:932–939`), part 1: existence of a bounded
consensus-projection KKT multiplier (`‖lamStar‖ ≤ ‖aggSmoothGrad g xStar‖`). -/
theorem exists_isMatrixKKTPair_consensusProj {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀) :
    let xStar := consensusMat m xStar₀
    ∃ lamStar : Matrix (Fin m) (Fin n) ℝ,
      IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar ∧
        ‖lamStar‖ ≤ ‖aggSmoothGrad g xStar‖ :=
  ⟨-aggSmoothGrad g (consensusMat m xStar₀),
    isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin, by simp⟩

private lemma exists_gossipSqrt_multiplier_of_agg_subgrad {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (v : Matrix (Fin m) (Fin n) ℝ)
    (hv : Matrix.consensusProjMatrix (Fin m) * v = v) :
    ∃ lamStar : Matrix (Fin m) (Fin n) ℝ,
      gossipSqrt W * lamStar = -v ∧
        ‖lamStar‖ ≤ ‖v‖ / Real.sqrt (1 - secondSingularValue hg.isNetworkWeightMatrix.1 hm) := by
  let hnet := hg.isNetworkWeightMatrix
  let U := gossipSqrt W
  let E := matrixPiLpEquiv m n
  let T : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) := Matrix.kronIdMap U
  have hT_symm : T.IsSymmetric := fun a b ↦ by
    dsimp only [T]
    rw [Matrix.inner_kronIdMap_left, gossipSqrt_isSymm W]
  have hv_orth : E (-v) ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hUz : U * E.symm z = 0 := by
      have hz0 : T z = 0 := LinearMap.mem_ker.mp hz
      have hEz : E (E.symm z) = z := E.apply_symm_apply z
      have hUz' : E (U * E.symm z) = 0 := by
        rw [matrixPiLpEquiv_mul, hEz]
        exact hz0
      exact E.injective (by simpa using hUz')
    have hPz : Matrix.consensusProjMatrix (Fin m) * E.symm z = 0 :=
      (gossipSqrt_mul_eq_zero_iff hg (E.symm z)).mp hUz
    have hz_eq : z = E (E.symm z) := (E.apply_symm_apply z).symm
    rw [hz_eq, matrixPiLpEquiv_inner, inner_neg_right]
    have h0 : ⟪E.symm z, v⟫_ℝ = 0 := by
      rw [← hv, ← Matrix.transpose_consensusProjMatrix, ← frobenius_inner_mul_matrix_left, hPz,
        inner_zero_left]
    rw [h0, neg_zero]
  have hrange_eq : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    rw [LinearMap.orthogonal_ker T, LinearMap.IsSymmetric.adjoint_eq hT_symm]
  have hv_mem : E (-v) ∈ LinearMap.range T := hrange_eq ▸ hv_orth
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hv_mem
  let y' : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) := (LinearMap.ker T)ᗮ.starProjection y
  let lamStar := E.symm y'
  have hy_sub : y - y' ∈ LinearMap.ker T := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.ker T)]
    exact Submodule.sub_starProjection_mem_orthogonal y
  have hTy' : T y' = E (-v) := by
    have hsub0 : T (y - y') = 0 := LinearMap.mem_ker.mp hy_sub
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm.trans hy
  have hU_lam : U * lamStar = -v := by
    apply E.injective
    rw [matrixPiLpEquiv_mul]
    have hE : E (E.symm y') = y' := E.apply_symm_apply y'
    change T (E lamStar) = E (-v)
    rw [show E lamStar = y' from hE]
    exact hTy'
  have hy'_range : y' ∈ LinearMap.range T :=
    hrange_eq ▸ (LinearMap.ker T)ᗮ.starProjection_apply_mem y
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hy'_range
  have hlam_eq_Uw : lamStar = U * E.symm w := by
    apply E.injective
    rw [matrixPiLpEquiv_mul]
    have hE1 : E (E.symm y') = y' := E.apply_symm_apply y'
    have hE2 : E (E.symm w) = w := E.apply_symm_apply w
    change E lamStar = T (E (E.symm w))
    rw [show E lamStar = y' from hE1, hE2]
    exact hw.symm
  have hP_lam : Matrix.consensusProjMatrix (Fin m) * lamStar = lamStar := by
    have hm0 : 0 < m := by omega
    rw [consensusProjMatrix_mul_eq hm0, sub_eq_self]
    have havg : rowAvg lamStar = 0 := by
      ext j
      rw [rowAvg_apply]
      have hcol_sum : ∑ i : Fin m, lamStar i j = 0 := by
        rw [hlam_eq_Uw]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [← Finset.sum_mul]
        have hcol_U : ∑ i : Fin m, U i r = 0 := by
          have hU_mul_one : U *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
            have hzero := gossipSqrt_mul_consensusMat hnet (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
            ext a
            have ha := congrArg (fun M : Matrix (Fin m) (Fin 1) ℝ ↦ M a 0) hzero
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using ha
          have hsym := gossipSqrt_isSymm W
          have hsum_r : ∑ i : Fin m, U i r = (U *ᵥ fun _ ↦ 1) r := by
            simp only [Matrix.mulVec, dotProduct, mul_one]
            exact Finset.sum_congr rfl fun i _ ↦ (hsym.apply i r).symm
          rw [hsum_r, hU_mul_one, Pi.zero_apply]
        rw [hcol_U, zero_mul]
      rw [hcol_sum, mul_zero]
      rfl
    ext i j
    simp [consensusMat_apply, havg]
  refine ⟨lamStar, hU_lam, ?_⟩
  have hle := norm_consensusProj_mul_le_div_sqrt hg lamStar
  rw [hP_lam, hU_lam, norm_neg] at hle
  exact hle

/-- Lemma 2 (`APM.tex:932–939`), part 2: existence of a bounded
gossip-square-root KKT multiplier for the smooth aggregate objective: under
`IsGossipWeightMatrix G W hm`, `IsSmoothStronglyConvexFamily μ L f g`, and `xStar₀` minimizing
`u ↦ ∑ i, f i u`, there exists `lamStar` with
`IsMatrixKKTPair (aggSmoothObj f) (gossipSqrt W) (consensusMat m xStar₀) lamStar` and
`‖lamStar‖ ≤ ‖aggSmoothGrad g (consensusMat m xStar₀)‖ / √(1 - σ₂(W))`. -/
theorem exists_isMatrixKKTPair_gossipSqrt_smooth {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    {μ L : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀) :
    let xStar := consensusMat m xStar₀
    ∃ lamStar : Matrix (Fin m) (Fin n) ℝ,
      IsMatrixKKTPair (aggSmoothObj f) (gossipSqrt W) xStar lamStar ∧
        ‖lamStar‖ ≤
          ‖aggSmoothGrad g xStar‖ /
            Real.sqrt (1 - secondSingularValue hg.isNetworkWeightMatrix.1 hm) := by
  let xStar := consensusMat m xStar₀
  have hgrad : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfam.2.2.2 i).hasFDerivAt x)
  have hconv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    have h := (hfam.2.2.1 i).mono hfam.1
    rwa [strongConvexOn_zero] at h
  have ⟨_, hproj_eq⟩ := aggSmoothGrad_consensusProj_eq_self hgrad hconv hmin
  obtain ⟨lamStar, hU_lam, hnorm⟩ :=
    exists_gossipSqrt_multiplier_of_agg_subgrad hg (aggSmoothGrad g xStar) hproj_eq
  refine ⟨lamStar, ⟨gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix xStar₀, fun x ↦ ?_⟩, hnorm⟩
  have htan := aggSmoothObj_tangent_lower_bound hfam xStar x
  have hnn : 0 ≤ μ / 2 * ‖x - xStar‖ ^ 2 := mul_nonneg (div_nonneg hfam.1 zero_le_two) (sq_nonneg _)
  have hfeas : gossipSqrt W * xStar = 0 :=
    gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix xStar₀
  have hinner : ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ = -⟪lamStar, gossipSqrt W * x⟫_ℝ := by
    calc ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ
        = -⟪-aggSmoothGrad g xStar, x - xStar⟫_ℝ := by simp
      _ = -⟪gossipSqrt W * lamStar, x - xStar⟫_ℝ := by rw [hU_lam]
      _ = -⟪lamStar, (gossipSqrt W)ᵀ * (x - xStar)⟫_ℝ := by
          rw [frobenius_inner_mul_matrix_left]
      _ = -⟪lamStar, gossipSqrt W * x⟫_ℝ := by
          rw [gossipSqrt_isSymm W, Matrix.mul_sub, hfeas, sub_zero]
  linarith

/-- Lemma 2 (`APM.tex:932–939`), part 3: existence of a bounded
gossip-square-root KKT multiplier for the composite aggregate objective: under
`IsGossipWeightMatrix G W hm`, `IsSmoothStronglyConvexFamily μ L f g`,
`IsConvexLipschitzFamily M h`, and `xStar₀` minimizing `u ↦ ∑ i, (f i u + h i u)`, there exists
`lamStar` with
`IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) (consensusMat m xStar₀) lamStar` and
`‖lamStar‖ ≤ (√m * M + ‖aggSmoothGrad g (consensusMat m xStar₀)‖) / √(1 - σ₂(W))`. -/
theorem exists_isMatrixKKTPair_gossipSqrt_total {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    {μ L M : ℝ} {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily μ L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, (f i u + h i u)) Set.univ xStar₀) :
    let xStar := consensusMat m xStar₀
    ∃ lamStar : Matrix (Fin m) (Fin n) ℝ,
      IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) xStar lamStar ∧
        ‖lamStar‖ ≤
          (Real.sqrt m * M + ‖aggSmoothGrad g xStar‖) /
            Real.sqrt (1 - secondSingularValue hg.isNetworkWeightMatrix.1 hm) := by
  let xStar := consensusMat m xStar₀
  have hgrad : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hf.2.2.2 i).hasFDerivAt x)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    have h1 := (hf.2.2.1 i).mono hf.1
    rwa [strongConvexOn_zero] at h1
  have hzero_sub : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((∑ i, (f i z + h i z) : ℝ) : EReal)) xStar₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    simp only [innerₗ_apply_apply, inner_zero_right, add_zero]
    exact hmin (mem_univ y)
  have hcont_h : ∀ i : Fin m, Continuous (h i) := fun i ↦ by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    let C : ℝ := max M 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    have hle := hh.2.2 i u y
    have hM_le : M * ‖y - u‖ ≤ C * ‖y - u‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hC_lt : C * ‖y - u‖ < ε := by
      have := mul_lt_mul_of_pos_left hy hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
    exact (hle.trans hM_le).trans_lt hC_lt
  have hsum_cont : ∀ s : Finset (Fin m), Continuous (fun u ↦ ∑ i ∈ s, h i u) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hcont_h a).add ih
  have hsub_sum_h : ∀ s : Finset (Fin m),
      (∀ z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun u ↦ ((∑ i ∈ s, h i u : ℝ) : EReal)) xStar₀,
        ∃ g_h : Fin m → EuclideanSpace ℝ (Fin n),
          (∀ i ∈ s, g_h i ∈ hilbertSubdiff (h i) xStar₀) ∧
          z = ∑ i ∈ s, g_h i) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      intro z hz
      rw [TauCeti.mem_subdifferential_coe_iff] at hz
      have hz0 : z = 0 := by
        by_contra hne
        have h1 := hz (xStar₀ + z)
        simp only [Finset.sum_empty, add_sub_cancel_left, innerₗ_apply_apply,
          real_inner_self_eq_norm_sq, zero_add] at h1
        have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        linarith
      exact ⟨fun _ ↦ 0, fun _ hi ↦ by simp at hi, by simpa using hz0⟩
    | @insert a s has ih =>
      intro z hz
      have hconv_a : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
          (h a p.1 : EReal) ≤ p.2} := by
        simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := h a)).1
          (hh.2.1 a)
      have hconv_s : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
          ((∑ i ∈ s, h i p.1 : ℝ) : EReal) ≤ p.2} := by
        have hcs : ConvexOn ℝ Set.univ (fun u ↦ ∑ i ∈ s, h i u) := by
          refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
          simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ (hh.2.1 i).2 (mem_univ u) (mem_univ v) hc₁ hc₂ hsum
        simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
          (u := fun u ↦ ∑ i ∈ s, h i u)).1 hcs
      have hqual : ∃ u₀ : EuclideanSpace ℝ (Fin n),
          (h a u₀ : EReal) ≠ ⊤ ∧ ((∑ i ∈ s, h i u₀ : ℝ) : EReal) ≠ ⊤ ∧
          ∃ B : ℝ, ∀ᶠ w in 𝓝 u₀, ((∑ i ∈ s, h i w : ℝ) : EReal) ≤ B := by
        refine ⟨xStar₀, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, h i xStar₀) + 1, ?_⟩
        filter_upwards [((hsum_cont s).continuousAt.eventually
          (isOpen_Iio.mem_nhds (lt_add_one (∑ i ∈ s, h i xStar₀))))] with w hw
        exact EReal.coe_le_coe_iff.mpr hw.le
      have heq_fn : (fun u ↦ ((∑ i ∈ insert a s, h i u : ℝ) : EReal)) =
          (fun u ↦ (h a u : EReal)) + (fun u ↦ ((∑ i ∈ s, h i u : ℝ) : EReal)) := by
        ext u; simp [Finset.sum_insert has]
      rw [heq_fn, TauCeti.subdifferential_innerₗ_add_eq hconv_a hconv_s
        (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual xStar₀] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Set.mem_add.mp hz
      obtain ⟨g_h, hgh_mem, hgh_sum⟩ := ih z₂ hz₂
      refine ⟨Function.update g_h a z₁, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa [Function.update_self, hilbertSubdiff_def] using hz₁
        · have hne : i ≠ a := fun h ↦ has (h ▸ his)
          rw [Function.update_of_ne hne]
          exact hgh_mem i his
      · rw [Finset.sum_insert has, Function.update_self, hgh_sum]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hne : i ≠ a := fun h ↦ has (h ▸ his)
        rw [Function.update_of_ne hne]
  have hconv_f_sum : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((∑ i, f i p.1 : ℝ) : EReal) ≤ p.2} := by
    have hcf : ConvexOn ℝ Set.univ (fun u ↦ ∑ i, f i u) := by
      refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hf_conv i).2 (mem_univ u) (mem_univ v) hc₁ hc₂ hsum
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
      (u := fun u ↦ ∑ i, f i u)).1 hcf
  have hconv_h_sum : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((∑ i, h i p.1 : ℝ) : EReal) ≤ p.2} := by
    have hch : ConvexOn ℝ Set.univ (fun u ↦ ∑ i, h i u) := by
      refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hh.2.1 i).2 (mem_univ u) (mem_univ v) hc₁ hc₂ hsum
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
      (u := fun u ↦ ∑ i, h i u)).1 hch
  have hqual_fh : ∃ u₀ : EuclideanSpace ℝ (Fin n),
      ((∑ i, f i u₀ : ℝ) : EReal) ≠ ⊤ ∧ ((∑ i, h i u₀ : ℝ) : EReal) ≠ ⊤ ∧
      ∃ B : ℝ, ∀ᶠ w in 𝓝 u₀, ((∑ i, h i w : ℝ) : EReal) ≤ B := by
    refine ⟨xStar₀, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i, h i xStar₀) + 1, ?_⟩
    filter_upwards [((hsum_cont Finset.univ).continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one (∑ i, h i xStar₀))))] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hzero_split : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        ((fun u ↦ ((∑ i, f i u : ℝ) : EReal)) + fun u ↦ ((∑ i, h i u : ℝ) : EReal)) xStar₀ := by
    have hfn_eq : (fun z ↦ ((∑ i, (f i z + h i z) : ℝ) : EReal)) =
        (fun u ↦ ((∑ i, f i u : ℝ) : EReal)) + fun u ↦ ((∑ i, h i u : ℝ) : EReal) := by
      ext u
      simp [Finset.sum_add_distrib]
    rwa [← hfn_eq]
  rw [TauCeti.subdifferential_innerₗ_add_eq hconv_f_sum hconv_h_sum
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual_fh xStar₀] at hzero_split
  obtain ⟨gf_sum, hgf_mem, gh_sum, hgh_mem, hsum_eq0⟩ := Set.mem_add.mp hzero_split
  have hsum_grad : HasGradientAt (fun u ↦ ∑ i, f i u) (∑ i, g i xStar₀) xStar₀ := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad i xStar₀)
    have hclm : ∑ i : Fin m, innerSL ℝ (g i xStar₀) = innerSL ℝ (∑ i : Fin m, g i xStar₀) := by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner]
    rw [hclm] at hs
    have hfn : (∑ i : Fin m, f i) = fun u ↦ ∑ i, f i u := by
      ext u; simp [Finset.sum_apply]
    rwa [hfn] at hs
  have hgf_eq : gf_sum = ∑ i, g i xStar₀ := by
    have hle : ∀ y, (∑ i, f i xStar₀) + ⟪gf_sum, y - xStar₀⟫_ℝ ≤ ∑ i, f i y := fun y ↦ by
      have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) _).mp hgf_mem y
      rw [innerₗ_apply_apply, real_inner_comm] at h1
      exact h1
    have hd : HasFDerivAt (fun u ↦ ∑ i, f i u) (innerSL ℝ (∑ i, g i xStar₀)) xStar₀ :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp hsum_grad
    have hdiff_grad : ∀ d : EuclideanSpace ℝ (Fin n),
        ⟪gf_sum - ∑ i, g i xStar₀, d⟫_ℝ ≤ 0 := fun d ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ xStar₀ + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar₀
      have hd0 : HasFDerivAt (fun u ↦ ∑ i, f i u) (innerSL ℝ (∑ i, g i xStar₀))
          (xStar₀ + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hd
      have hray : HasDerivAt (fun t : ℝ ↦ ∑ i, f i (xStar₀ + t • d))
          ⟪∑ i, g i xStar₀, d⟫_ℝ 0 := by
        have hc := hd0.comp_hasDerivAt 0 hp
        simpa only [Function.comp_def, innerSL_apply_apply] using hc
      have hlim := hray.tendsto_slope_zero_right
      have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0,
          ⟪gf_sum, d⟫_ℝ ≤ t⁻¹ • (∑ i, f i (xStar₀ + (0 + t) • d) -
            ∑ i, f i (xStar₀ + (0 : ℝ) • d)) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have h1 := hle (xStar₀ + t • d)
        rw [add_sub_cancel_left, real_inner_smul_right] at h1
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ ht.1).mpr (by linarith)
      have hle_lim : ⟪gf_sum, d⟫_ℝ ≤ ⟪∑ i, g i xStar₀, d⟫_ℝ :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim hslope
      rw [inner_sub_left]
      linarith
    have h0 : gf_sum - ∑ i, g i xStar₀ = 0 := by
      by_contra hne
      have hpos := hdiff_grad (gf_sum - ∑ i, g i xStar₀)
      rw [real_inner_self_eq_norm_sq] at hpos
      have hsq : 0 < ‖gf_sum - ∑ i, g i xStar₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      linarith
    exact sub_eq_zero.mp h0
  obtain ⟨gh_vec, hgh_vec_mem, hgh_vec_sum⟩ := hsub_sum_h Finset.univ gh_sum hgh_mem
  let gh : Matrix (Fin m) (Fin n) ℝ := ofAgentRows gh_vec
  have hgh_agg : IsAggSubgrad h xStar gh := fun i ↦ by
    simpa [gh, xStar] using hgh_vec_mem i (Finset.mem_univ i)
  let v := aggSmoothGrad g xStar + gh
  have hsum_v : ∑ i, agentRow v i = 0 := by
    have hv_eq : ∀ i, agentRow v i = g i xStar₀ + gh_vec i := fun i ↦ by
      simp [v, gh, xStar, agentRow_add]
    simp_rw [hv_eq, Finset.sum_add_distrib]
    rw [← hgf_eq, ← hgh_vec_sum]
    exact hsum_eq0
  have hv_proj : Matrix.consensusProjMatrix (Fin m) * v = v := by
    by_cases hm0 : m = 0
    · subst hm0; ext i; exact Fin.elim0 i
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      rw [consensusProjMatrix_mul_eq hm_pos]
      have havg : rowAvg v = 0 := by
        ext l
        rw [rowAvg_apply]
        have hsum_l : ∑ i : Fin m, v i l = 0 := by
          have heval := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u l) hsum_v
          simpa [WithLp.ofLp_sum, Finset.sum_apply, agentRow_apply] using heval
        rw [hsum_l, mul_zero]
        rfl
      have hcons0 : consensusMat m (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
        ext i j; rfl
      rw [havg, hcons0, sub_zero]
  obtain ⟨lamStar, hU_lam, hnorm_lam⟩ := exists_gossipSqrt_multiplier_of_agg_subgrad hg v hv_proj
  refine ⟨lamStar, ⟨gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix xStar₀, fun x ↦ ?_⟩, ?_⟩
  · have htan_f := aggSmoothObj_tangent_lower_bound hf xStar x
    have hf_nn : 0 ≤ μ / 2 * ‖x - xStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hf.1 zero_le_two) (sq_nonneg _)
    have htan_h : aggNonsmoothObj h xStar + ⟪gh, x - xStar⟫_ℝ ≤ aggNonsmoothObj h x := by
      have hmem := hgh_agg.mem_hilbertSubdiff
      exact mem_hilbertSubdiff_iff.mp hmem x
    have hfeas : gossipSqrt W * xStar = 0 :=
      gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix xStar₀
    have hinner : ⟪v, x - xStar⟫_ℝ = -⟪lamStar, gossipSqrt W * x⟫_ℝ := by
      calc ⟪v, x - xStar⟫_ℝ
          = -⟪-v, x - xStar⟫_ℝ := by simp
        _ = -⟪gossipSqrt W * lamStar, x - xStar⟫_ℝ := by rw [hU_lam]
        _ = -⟪lamStar, (gossipSqrt W)ᵀ * (x - xStar)⟫_ℝ := by
            rw [frobenius_inner_mul_matrix_left]
        _ = -⟪lamStar, gossipSqrt W * x⟫_ℝ := by
            rw [gossipSqrt_isSymm W, Matrix.mul_sub, hfeas, sub_zero]
    have hadd_inner : ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ + ⟪gh, x - xStar⟫_ℝ =
        ⟪v, x - xStar⟫_ℝ := by
      rw [← inner_add_left]
    simp only [aggTotalObj_def]
    linarith
  · have hv_norm : ‖v‖ ≤ Real.sqrt m * M + ‖aggSmoothGrad g xStar‖ := by
      have htri : ‖aggSmoothGrad g xStar + gh‖ ≤ ‖aggSmoothGrad g xStar‖ + ‖gh‖ := norm_add_le _ _
      have hgh_bd := hgh_agg.norm_le hh
      linarith
    exact hnorm_lam.trans (div_le_div_of_nonneg_right hv_norm (Real.sqrt_nonneg _))

/-- Lemma 5 (`APM.tex:963–965`), Schmidt–Le Roux–Bach quadratic
recurrence bound: if `s` is monotone, `α i ≥ 0`, `v 0 ^ 2 ≤ s 0`, and
`∀ j ≤ k, v j ^ 2 ≤ s j + ∑ i ∈ Finset.Icc 1 j, α i * v i`, then
`v k ≤ (1 / 2) * ∑ i ∈ Finset.Icc 1 k, α i + √(((1 / 2) * ∑ i ∈ Finset.Icc 1 k, α i) ^ 2 + s k)`. -/
theorem schmidt_le_roux_bach_bound {s v α : ℕ → ℝ} (hs : Monotone s)
    (hα : ∀ i, 0 ≤ α i) (h0 : v 0 ^ 2 ≤ s 0) (k : ℕ)
    (hrec : ∀ j ≤ k, v j ^ 2 ≤ s j + ∑ i ∈ Finset.Icc 1 j, α i * v i) :
    v k ≤ (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 1 k, α i) +
      Real.sqrt (((1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, α i) ^ 2 + s k) := by
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ (sq_nonneg (v 0)).trans (h0.trans (hs (Nat.zero_le j)))
  let A : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 j, α i
  have hA_mono : Monotone A := by
    intro a b hab
    dsimp only [A]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      fun _ _ _ ↦ hα _
  have hA_nonneg : ∀ j, 0 ≤ A j := fun j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hα _)
  have hmain : ∀ j, j ≤ k → v j ≤ A j + Real.sqrt (A j ^ 2 + s j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj_le
      cases j with
      | zero =>
        simp only [A, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, mul_zero,
          zero_pow (by decide : 2 ≠ 0), zero_add]
        exact Real.le_sqrt_of_sq_le h0
      | succ j =>
        have hrec_j := hrec (j + 1) hj_le
        set R₁ : ℝ := A (j + 1) + Real.sqrt (A (j + 1) ^ 2 + s (j + 1))
        have hAj1 : A (j + 1) = A j + (1 / 2 : ℝ) * α (j + 1) := by
          dsimp only [A]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
          ring
        have h_ih : ∀ i ∈ Finset.Icc 1 j, v i ≤ R₁ := fun i hi ↦ by
          have hi_le_j : i ≤ j := (Finset.mem_Icc.mp hi).2
          have hi_lt : i < j + 1 := Nat.lt_succ_of_le hi_le_j
          have hvi := ih i hi_lt (hi_le_j.trans (Nat.le_of_succ_le hj_le))
          have hAi : A i ≤ A (j + 1) := hA_mono (hi_le_j.trans (Nat.le_succ j))
          have hsi : s i ≤ s (j + 1) := hs (hi_le_j.trans (Nat.le_succ j))
          have hsq_le : A i ^ 2 + s i ≤ A (j + 1) ^ 2 + s (j + 1) :=
            add_le_add (pow_le_pow_left₀ (hA_nonneg i) hAi 2) hsi
          have hsqrt := Real.sqrt_le_sqrt hsq_le
          dsimp only [R₁]
          linarith
        have hsum_split : ∑ i ∈ Finset.Icc 1 (j + 1), α i * v i =
            (∑ i ∈ Finset.Icc 1 j, α i * v i) + α (j + 1) * v (j + 1) := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
        have hsum_le : ∑ i ∈ Finset.Icc 1 j, α i * v i ≤ 2 * A j * R₁ := by
          have h1 : ∑ i ∈ Finset.Icc 1 j, α i * v i ≤ ∑ i ∈ Finset.Icc 1 j, α i * R₁ :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h_ih i hi) (hα i)
          rw [← Finset.sum_mul] at h1
          have h2 : ∑ i ∈ Finset.Icc 1 j, α i = 2 * A j := by dsimp [A]; ring
          rwa [h2] at h1
        have hR₁_sq : R₁ ^ 2 = 2 * A (j + 1) * R₁ + s (j + 1) := by
          have hsq : Real.sqrt (A (j + 1) ^ 2 + s (j + 1)) ^ 2 = A (j + 1) ^ 2 + s (j + 1) :=
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (hs_nonneg _))
          dsimp only [R₁]
          nlinarith
        have h2Aj : 2 * A (j + 1) = 2 * A j + α (j + 1) := by linarith
        have hquad : v (j + 1) ^ 2 - α (j + 1) * v (j + 1) ≤ R₁ ^ 2 - α (j + 1) * R₁ := by
          have h1 : v (j + 1) ^ 2 ≤ s (j + 1) + 2 * A j * R₁ + α (j + 1) * v (j + 1) := by
            linarith
          have h2 : R₁ ^ 2 - α (j + 1) * R₁ = 2 * A j * R₁ + s (j + 1) := by
            rw [hR₁_sq, h2Aj]; ring
          linarith
        have hcomp : (v (j + 1) - (1 / 2 : ℝ) * α (j + 1)) ^ 2 ≤
            (R₁ - (1 / 2 : ℝ) * α (j + 1)) ^ 2 := by
          linarith
        have hR_half : 0 ≤ R₁ - (1 / 2 : ℝ) * α (j + 1) := by
          have h1 : R₁ - (1 / 2 : ℝ) * α (j + 1) = A j + Real.sqrt (A (j + 1) ^ 2 + s (j + 1)) := by
            dsimp only [R₁]; linarith
          rw [h1]
          exact add_nonneg (hA_nonneg j) (Real.sqrt_nonneg _)
        have hle_half := le_of_sq_le_sq hcomp hR_half
        linarith
  exact hmain k le_rfl

/-- Fixed-penalty consensus and objective suboptimality floor bounds: for a KKT pair
`(xStar, lamStar)` of `min f(x)` subject to `Π * x = 0`, if `0 < β`, `0 ≤ ε_sub`, and
`f x + (β / 2) * ‖Π * x‖² ≤ f x̂* + (β / 2) * ‖Π * x̂*‖² + ε_sub` where `x̂*` has penalized
objective at most that of `xStar`, then `‖Π * x‖ ≤ 2 * ‖lamStar‖ / β + √(2 * ε_sub / β)` and
`-(‖lamStar‖ * ‖Π * x‖) ≤ f x - f xStar ≤ ε_sub`. -/
theorem fixed_penalty_consensus_and_obj_bounds {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {xStar lamStar xHatStar x : Matrix (Fin m) (Fin n) ℝ} {β ε_sub : ℝ}
    (hβ : 0 < β) (hε : 0 ≤ ε_sub)
    (hkkt : IsMatrixKKTPair f (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    (hhat : f xHatStar + (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * xHatStar‖ ^ 2 ≤
      f xStar + (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * xStar‖ ^ 2)
    (hsub : f x + (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 ≤
      f xHatStar + (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * xHatStar‖ ^ 2 + ε_sub) :
    ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤
        2 * ‖lamStar‖ / β + Real.sqrt (2 * ε_sub / β) ∧
      -(‖lamStar‖ * ‖Matrix.consensusProjMatrix (Fin m) * x‖) ≤ f x - f xStar ∧
      f x - f xStar ≤ ε_sub := by
  have hfeas : Matrix.consensusProjMatrix (Fin m) * xStar = 0 := hkkt.1
  have hpen_le : f x + (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 - f xStar ≤
      ε_sub := by
    rw [hfeas, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hhat
    linarith
  have hlag : -(‖lamStar‖ * ‖Matrix.consensusProjMatrix (Fin m) * x‖) ≤ f x - f xStar := by
    have hk := hkkt.2 x
    have hcs : ⟪lamStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ ≤
        ‖lamStar‖ * ‖Matrix.consensusProjMatrix (Fin m) * x‖ :=
      real_inner_le_norm _ _
    linarith
  have hfx_upper : f x - f xStar ≤ ε_sub := by
    have hnn : 0 ≤ (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 := by positivity
    linarith
  have hquad : (β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 -
      ‖lamStar‖ * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤ ε_sub := by linarith
  have hcomp : (‖Matrix.consensusProjMatrix (Fin m) * x‖ - ‖lamStar‖ / β) ^ 2 ≤
      (‖lamStar‖ / β + Real.sqrt (2 * ε_sub / β)) ^ 2 := by
    have h1 : (‖Matrix.consensusProjMatrix (Fin m) * x‖ - ‖lamStar‖ / β) ^ 2 ≤
        (‖lamStar‖ / β) ^ 2 + 2 * ε_sub / β := by
      have hmul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2 / β by positivity)
      have hid1 : 2 / β * ((β / 2) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 -
          ‖lamStar‖ * ‖Matrix.consensusProjMatrix (Fin m) * x‖) =
          ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 -
            2 * (‖lamStar‖ / β) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ := by
        field_simp [hβ.ne']
      have hid2 : 2 / β * ε_sub = 2 * ε_sub / β := by ring
      rw [hid1, hid2] at hmul
      linarith [sq (‖Matrix.consensusProjMatrix (Fin m) * x‖ - ‖lamStar‖ / β)]
    have h2 : (‖lamStar‖ / β) ^ 2 + 2 * ε_sub / β ≤
        (‖lamStar‖ / β + Real.sqrt (2 * ε_sub / β)) ^ 2 := by
      have hsq : Real.sqrt (2 * ε_sub / β) ^ 2 = 2 * ε_sub / β :=
        Real.sq_sqrt (by positivity)
      have hcross : 0 ≤ 2 * (‖lamStar‖ / β) * Real.sqrt (2 * ε_sub / β) := by positivity
      nlinarith
    exact h1.trans h2
  have hroot : ‖Matrix.consensusProjMatrix (Fin m) * x‖ - ‖lamStar‖ / β ≤
      ‖lamStar‖ / β + Real.sqrt (2 * ε_sub / β) :=
    le_of_sq_le_sq hcomp (by positivity)
  have hfinal : ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤
      2 * ‖lamStar‖ / β + Real.sqrt (2 * ε_sub / β) := by
    have h2 : 2 * ‖lamStar‖ / β = ‖lamStar‖ / β + ‖lamStar‖ / β := by ring
    linarith
  exact ⟨hfinal, hlag, hfx_upper⟩

end SupportingLemmas

end Papers.arxiv_1810_01053
