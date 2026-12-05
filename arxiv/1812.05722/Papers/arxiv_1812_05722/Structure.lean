module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Mecheri, Sid Ahmed Ould Ahmed
   Mahmoud, "Classes of operators related to m-isometric operators", arXiv:1812.05722,
   https://arxiv.org/abs/1812.05722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_05722.ForwardDiff
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal Block Structure, Spectrum, Powers, and Order Monotonicity

Structural block representation, spectral characterization, power invariance, order monotonicity,
and normaloid reduction for $n$-quasi-$(m, C)$-isometric operators in Salah Mecheri and Sid Ahmed
Ould Ahmed Mahmoud, *Classes of operators related to $m$-isometric operators*
(`arXiv:1812.05722`), formalized in Lean with standard Lean axioms:

1. **Orthogonal decomposition $\mathcal{H} = \overline{\mathcal{R}(T^n)} \oplus \mathcal{N}(T^{*n})$
   and upper-triangular block form**: closedness and $T$-invariance of `rangeClosure n T`, the
   identity `(rangeClosure n T)ᗮ = ker (T^{*n})`, split conjugation `rangeClosureSplitConj` via
   `Submodule.orthogonalDecomposition`, and the upper-triangular representation `blockOp T₁ T₂ 0 T₃`
   with `T₃ ^ n = 0` (`unitaryConj_rangeClosure_eq_blockOp`,
   `subspaceBlock22_rangeClosure_pow_eq_zero`).
2. **Spectral theorem for upper-triangular block operators with nilpotent `(2, 2)` block**:
   exact formula `(blockOp T₁ T₂ 0 T₃) ^ k`, unitary spectral invariance `spectrum_unitaryConj`,
   and `spectrum ℂ (blockOp T₁ T₂ 0 T₃) = spectrum ℂ T₁ ∪ {0}`
   (`spectrum_blockOp_upperTriang_of_nilpotent`).
3. **Structure and density theorems (Theorem 2.1 and Corollary 2.2)**:
   block characterization `theorem2_1_block_iff`, the full structural and spectral equivalence
   `theorem2_1` when $\mathcal{R}(T^n)$ is not dense (`main.tex`, lines 129–139), and the
   dense-range collapse `corollary2_1` (`main.tex`, lines 215–217).
4. **Powers, order monotonicity, normaloid reduction, and proper inclusion (Theorem 2.3,
   Proposition 2.6, Lemma 2.7, Theorem 2.8, and `main.tex` line 112)**:
   power invariance `theorem2_2` (and `theorem2_2_of_one_le_order`), order monotonicity
   `proposition2_1` and `lemma2_1`, spectral-radius normaloid bridge
   `isNormaloid_iff_ofReal_norm_eq_spectralRadius`, normaloid reduction `theorem2_3`
   (`main.tex`, lines 220–286), and an explicit witness on `EuclideanSpace ℂ (Fin 2)` separating
   $1$-quasi-$(1, C)$-isometries from $(1, C)$-isometries
   (`exists_isNQuasiMCIsometry_not_isMCIsometry`).

## Main declarations

- `Papers.arxiv_1812_05722.rangeClosure`,
  `Papers.arxiv_1812_05722.instCompleteSpaceRangeClosure`,
  `Papers.arxiv_1812_05722.rangeClosureSplitConj`,
  `Papers.arxiv_1812_05722.restrictRangeClosure`,
  `Papers.arxiv_1812_05722.unitaryConj_rangeClosure_eq_blockOp`,
  `Papers.arxiv_1812_05722.subspaceBlock22_rangeClosure_pow_eq_zero`.
- `Papers.arxiv_1812_05722.blockOp_upperTriang_pow`,
  `Papers.arxiv_1812_05722.spectrum_unitaryConj`,
  `Papers.arxiv_1812_05722.spectrum_blockOp_upperTriang_of_nilpotent`.
- `Papers.arxiv_1812_05722.theorem2_1_block_iff`, `Papers.arxiv_1812_05722.theorem2_1`,
  `Papers.arxiv_1812_05722.corollary2_1`.
- `Papers.arxiv_1812_05722.theorem2_2`, `Papers.arxiv_1812_05722.theorem2_2_of_one_le_order`,
  `Papers.arxiv_1812_05722.IsMCIsometry.mono`, `Papers.arxiv_1812_05722.proposition2_1`,
  `Papers.arxiv_1812_05722.lemma2_1`,
  `Papers.arxiv_1812_05722.isNormaloid_iff_ofReal_norm_eq_spectralRadius`,
  `Papers.arxiv_1812_05722.theorem2_3`,
  `Papers.arxiv_1812_05722.exists_isNQuasiMCIsometry_not_isMCIsometry`.

## Source correspondence

- `main.tex` (`arXiv:1812.05722`):
  - Proper inclusion of $(m, C)$-isometries inside $n$-quasi-$(m, C)$-isometries (line 112):
    `exists_isNQuasiMCIsometry_not_isMCIsometry`.
  - Theorem 2.1 (lines 129–139): `theorem2_1_block_iff`, `theorem2_1`.
  - Corollary 2.2 (lines 215–217): `corollary2_1`.
  - Theorem 2.3 (lines 220–224): `theorem2_2`, `theorem2_2_of_one_le_order`.
  - Proposition 2.6 (lines 253–257): `proposition2_1`.
  - Lemma 2.7 (lines 271–273): `lemma2_1`.
  - Theorem 2.8 (lines 280–286): `isNormaloid_iff_ofReal_norm_eq_spectralRadius`, `theorem2_3`.
-/

public section

namespace Papers.arxiv_1812_05722

open _root_.InnerProductSpace _root_.ContinuousLinearMap
open PaperLib
open PaperLib.InnerProductSpace
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply unitaryConj_adjoint)
open PaperLib.ContinuousLinearMap (adjoint_unitaryConj)
open scoped InnerProductSpace ENNReal

/-! ### 1. Orthogonal Decomposition $\mathcal{H} = \overline{\mathcal{R}(T^n)} \oplus
\mathcal{N}(T^{*n})$ and Upper-Triangular Block Form -/

section OrthogonalDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Closure of the range $\overline{\mathcal{R}(T^n)}$ of the $n$-th iterate of `T`. -/
@[expose] noncomputable def rangeClosure (n : ℕ) (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure

/-- Definitional expansion of `rangeClosure`. -/
theorem rangeClosure_def (n : ℕ) (T : H →L[ℂ] H) :
    rangeClosure n T =
      (LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure :=
  rfl

/-- `rangeClosure n T` is a closed submodule of `H`. -/
theorem isClosed_rangeClosure (n : ℕ) (T : H →L[ℂ] H) :
    IsClosed (rangeClosure n T : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every vector `(T ^ n) x` lies in `rangeClosure n T`. -/
theorem mem_rangeClosure_of_apply (n : ℕ) (T : H →L[ℂ] H) (x : H) :
    (T ^ n) x ∈ rangeClosure n T :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

/-- `rangeClosure n T` is invariant under `T`. -/
theorem rangeClosure_invariant (n : ℕ) (T : H →L[ℂ] H) :
    ∀ x ∈ rangeClosure n T, T x ∈ rangeClosure n T := by
  let S : Submodule ℂ H := (rangeClosure n T).comap (T : H →ₗ[ℂ] H)
  have hS_closed : IsClosed (S : Set H) :=
    (isClosed_rangeClosure n T).preimage T.continuous
  have hS_le : LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ S := by
    rintro _ ⟨x, rfl⟩
    change T ((T ^ n) x) ∈ rangeClosure n T
    have hcomm : T ((T ^ n) x) = (T ^ n) (T x) := by
      calc
        T ((T ^ n) x) = (T * T ^ n) x := rfl
        _ = (T ^ (n + 1)) x := by rw [← pow_succ']
        _ = (T ^ n * T) x := by rw [pow_succ]
        _ = (T ^ n) (T x) := rfl
    rw [hcomm]
    exact mem_rangeClosure_of_apply n T (T x)
  exact Submodule.topologicalClosure_minimal _ hS_le hS_closed

/-- `T ^ n` has dense range if and only if `rangeClosure n T = ⊤`. -/
theorem denseRange_pow_iff_rangeClosure_eq_top (n : ℕ) (T : H →L[ℂ] H) :
    DenseRange (T ^ n) ↔ rangeClosure n T = ⊤ := by
  have hset : (LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) : Set H) = Set.range (T ^ n) := by
    ext x
    rfl
  rw [DenseRange, ← hset, dense_iff_closure_eq, rangeClosure_def,
    ← Submodule.topologicalClosure_coe, Submodule.ext_iff, Set.ext_iff]
  simp only [SetLike.mem_coe, Submodule.mem_top, Set.mem_univ]

/-- On a complete complex Hilbert space, `(rangeClosure n T)ᗮ = ker (T^{*n})`. -/
theorem orthogonal_rangeClosure_eq_ker_adjoint_pow [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    (rangeClosure n T)ᗮ = LinearMap.ker ((T.adjoint ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  rw [rangeClosure_def, Submodule.orthogonal_closure]
  ext y
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
  have hadj : (T ^ n).adjoint = T.adjoint ^ n := by
    simp [← star_eq_adjoint, star_pow]
  constructor
  · intro h
    refine ext_inner_left ℂ fun x ↦ ?_
    have hx := h x
    rw [← hadj, ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right]
  · intro hy x
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hy, inner_zero_right]

/-- Completeness of the closed range $\overline{\mathcal{R}(T^n)}$ on a complete Hilbert space. -/
scoped instance instCompleteSpaceRangeClosure [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    CompleteSpace (rangeClosure n T) :=
  (isClosed_rangeClosure n T).completeSpace_coe

/-- On a complete complex Hilbert space, `¬ DenseRange (T ^ n)` is equivalent to
`Nontrivial (rangeClosure n T)ᗮ`. -/
theorem not_denseRange_pow_iff_nontrivial_orthogonal [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    ¬ DenseRange (T ^ n) ↔ Nontrivial (rangeClosure n T)ᗮ := by
  rw [denseRange_pow_iff_rangeClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.nontrivial_iff_ne_bot]

/-- Restriction $T_1 = T|_{\overline{\mathcal{R}(T^n)}}$ of `T` to `rangeClosure n T`. -/
@[expose] noncomputable def restrictRangeClosure (n : ℕ) (T : H →L[ℂ] H) :
    rangeClosure n T →L[ℂ] rangeClosure n T :=
  T.restrict (rangeClosure_invariant n T)

/-- Definitional expansion of `restrictRangeClosure`. -/
theorem restrictRangeClosure_def (n : ℕ) (T : H →L[ℂ] H) :
    restrictRangeClosure n T = T.restrict (rangeClosure_invariant n T) :=
  rfl

/-- Coercion evaluation of `restrictRangeClosure`. -/
@[simp]
theorem restrictRangeClosure_apply (n : ℕ) (T : H →L[ℂ] H) (x : rangeClosure n T) :
    (restrictRangeClosure n T x : H) = T (x : H) :=
  rfl

/-- Coercion evaluation of `(restrictRangeClosure n T) ^ k`. -/
theorem restrictRangeClosure_pow_apply (n : ℕ) (T : H →L[ℂ] H) :
    ∀ (k : ℕ) (x : rangeClosure n T), ((restrictRangeClosure n T ^ k) x : H) = (T ^ k) (x : H)
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, restrictRangeClosure_apply,
      restrictRangeClosure_pow_apply n T k x, pow_succ', mul_apply_eq_comp]

/-- Split conjugation $C_1 \oplus C_2$ on `H` transported along
`(rangeClosure n T).orthogonalDecomposition`. -/
@[expose] noncomputable def rangeClosureSplitConj [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H)
    (C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T)
    (C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ) :
    H ≃ₗᵢ⋆[ℂ] H :=
  InnerProductSpace.conjConjugation (rangeClosure n T).orthogonalDecomposition.symm
    (InnerProductSpace.prodConjEquiv C₁ C₂)

/-- Definitional expansion of `rangeClosureSplitConj`. -/
theorem rangeClosureSplitConj_def [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H)
    (C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T)
    (C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ) :
    rangeClosureSplitConj n T C₁ C₂ =
      InnerProductSpace.conjConjugation (rangeClosure n T).orthogonalDecomposition.symm
        (InnerProductSpace.prodConjEquiv C₁ C₂) :=
  rfl

/-- Transporting `rangeClosureSplitConj` forward along `(rangeClosure n T).orthogonalDecomposition`
recovers `prodConjEquiv C₁ C₂`. -/
@[simp]
theorem conjConjugation_orthogonalDecomposition_rangeClosureSplitConj [CompleteSpace H]
    (n : ℕ) (T : H →L[ℂ] H)
    (C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T)
    (C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ) :
    InnerProductSpace.conjConjugation (rangeClosure n T).orthogonalDecomposition
        (rangeClosureSplitConj n T C₁ C₂) =
      InnerProductSpace.prodConjEquiv C₁ C₂ := by
  rw [rangeClosureSplitConj_def]
  refine LinearIsometryEquiv.ext fun p ↦ ?_
  simp only [InnerProductSpace.conjConjugation_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- `rangeClosureSplitConj n T C₁ C₂` is a conjugation whenever `C₁` and `C₂` are. -/
theorem isConjugation_rangeClosureSplitConj [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T} (hC₁ : IsConjugation C₁)
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ} (hC₂ : IsConjugation C₂) :
    IsConjugation (rangeClosureSplitConj n T C₁ C₂) :=
  (hC₁.prod hC₂).conjConjugation

/-- Under `(rangeClosure n T).orthogonalDecomposition`, `T` conjugates to the upper-triangular
block operator `blockOp (restrictRangeClosure n T) (T.subspaceBlock12 (rangeClosure n T)) 0
(T.subspaceBlock22 (rangeClosure n T))`. -/
theorem unitaryConj_rangeClosure_eq_blockOp [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    unitaryConj (rangeClosure n T).orthogonalDecomposition T =
      ContinuousLinearMap.blockOp (restrictRangeClosure n T)
        (T.subspaceBlock12 (rangeClosure n T)) 0 (T.subspaceBlock22 (rangeClosure n T)) := by
  have hconj :
      unitaryConj (rangeClosure n T).orthogonalDecomposition T =
        ((rangeClosure n T).orthogonalDecomposition :
            H →L[ℂ] WithLp 2 (↥(rangeClosure n T) × ↥(rangeClosure n T)ᗮ)) ∘L
          T ∘L
          ((rangeClosure n T).orthogonalDecomposition.symm :
            WithLp 2 (↥(rangeClosure n T) × ↥(rangeClosure n T)ᗮ) →L[ℂ] H) := by
    ext p
    rfl
  rw [hconj, conj_orthogonalDecomposition_eq_blockOp,
    subspaceBlock11_eq_restrict_of_mapsTo T (rangeClosure n T) (rangeClosure_invariant n T),
    (subspaceBlock21_eq_zero_iff T (rangeClosure n T)).mpr (rangeClosure_invariant n T)]
  rfl

private lemma subspaceBlock22_pow_sub_pow_mem [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    ∀ (k : ℕ) (x₂ : (rangeClosure n T)ᗮ),
      (((T.subspaceBlock22 (rangeClosure n T) ^ k) x₂ : (rangeClosure n T)ᗮ) : H) -
        (T ^ k) (x₂ : H) ∈ rangeClosure n T
  | 0, x₂ => by simp
  | k + 1, x₂ => by
    let K := rangeClosure n T
    let v : H := T ((T.subspaceBlock22 K ^ k) x₂ : H)
    have hprev :
        (((T.subspaceBlock22 K ^ k) x₂ : Kᗮ) : H) - (T ^ k) (x₂ : H) ∈ K :=
      subspaceBlock22_pow_sub_pow_mem n T k x₂
    have hTprev : T ((((T.subspaceBlock22 K ^ k) x₂ : Kᗮ) : H) - (T ^ k) (x₂ : H)) ∈ K :=
      rangeClosure_invariant n T _ hprev
    have hdecomp :
        (K.orthogonalProjectionOnto v : H) + (Kᗮ.orthogonalProjectionOnto v : H) = v := by
      have h := K.orthogonalDecomposition.symm_apply_apply v
      rw [Submodule.orthogonalDecomposition_symm_apply,
        Submodule.fst_orthogonalDecomposition_apply,
        Submodule.snd_orthogonalDecomposition_apply] at h
      exact h
    have hproj : (Kᗮ.orthogonalProjectionOnto v : H) - v ∈ K := by
      have heq :
          (Kᗮ.orthogonalProjectionOnto v : H) - v = -(K.orthogonalProjectionOnto v : H) := by
        calc
          (Kᗮ.orthogonalProjectionOnto v : H) - v
              = (Kᗮ.orthogonalProjectionOnto v : H) -
                  ((K.orthogonalProjectionOnto v : H) +
                    (Kᗮ.orthogonalProjectionOnto v : H)) := by
                conv_lhs => rhs; rw [← hdecomp]
          _ = -(K.orthogonalProjectionOnto v : H) := by abel
      rw [heq]
      exact K.neg_mem (K.orthogonalProjectionOnto v).2
    have hstep :
        (((T.subspaceBlock22 K ^ (k + 1)) x₂ : Kᗮ) : H) - (T ^ (k + 1)) (x₂ : H) =
          ((Kᗮ.orthogonalProjectionOnto v : H) - v) +
            T ((((T.subspaceBlock22 K ^ k) x₂ : Kᗮ) : H) - (T ^ k) (x₂ : H)) := by
      rw [pow_succ', mul_apply_eq_comp, subspaceBlock22_apply, pow_succ', mul_apply_eq_comp,
        map_sub]
      change ((Kᗮ.orthogonalProjectionOnto v : H) - T ((T ^ k) (x₂ : H))) = _
      abel
    rw [hstep]
    exact K.add_mem hproj hTprev

/-- The compression $T_3 = T.\mathrm{subspaceBlock22}\,(\overline{\mathcal{R}(T^n)})$ of `T` to
$\overline{\mathcal{R}(T^n)}^{\perp}$ is nilpotent of index dividing `n`: `T_3 ^ n = 0`. -/
theorem subspaceBlock22_rangeClosure_pow_eq_zero [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    (T.subspaceBlock22 (rangeClosure n T)) ^ n = 0 := by
  ext x₂
  have hdiff :
      (((T.subspaceBlock22 (rangeClosure n T) ^ n) x₂ : (rangeClosure n T)ᗮ) : H) -
        (T ^ n) (x₂ : H) ∈ rangeClosure n T :=
    subspaceBlock22_pow_sub_pow_mem n T n x₂
  have hTn : (T ^ n) (x₂ : H) ∈ rangeClosure n T := mem_rangeClosure_of_apply n T (x₂ : H)
  have hmemK :
      (((T.subspaceBlock22 (rangeClosure n T) ^ n) x₂ : (rangeClosure n T)ᗮ) : H) ∈
        rangeClosure n T := by
    simpa using (rangeClosure n T).add_mem hdiff hTn
  have hmemBot :
      (((T.subspaceBlock22 (rangeClosure n T) ^ n) x₂ : (rangeClosure n T)ᗮ) : H) ∈
        rangeClosure n T ⊓ (rangeClosure n T)ᗮ :=
    ⟨hmemK, ((T.subspaceBlock22 (rangeClosure n T) ^ n) x₂).2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmemBot
  rw [zero_apply, Submodule.coe_zero]
  exact hmemBot

end OrthogonalDecomposition

/-! ### 2. Upper-Triangular Block Power Formula and Spectral Characterization -/

section BlockPowerAndSpectrum

/-- Power formula for upper-triangular `2 × 2` block operators on `WithLp 2 (E₁ × E₂)`
(`main.tex`, line 169). -/
theorem blockOp_upperTriang_pow {𝕜 E₁ E₂ : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [Module 𝕜 E₁] [Module 𝕜 E₂]
    (T₁ : E₁ →L[𝕜] E₁) (T₂ : E₂ →L[𝕜] E₁) (T₃ : E₂ →L[𝕜] E₂) :
    ∀ k : ℕ,
      (ContinuousLinearMap.blockOp T₁ T₂ 0 T₃) ^ k =
        ContinuousLinearMap.blockOp (T₁ ^ k)
          (∑ j ∈ Finset.range k, (T₁ ^ j) ∘L T₂ ∘L (T₃ ^ (k - 1 - j))) 0 (T₃ ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', blockOp_upperTriang_pow T₁ T₂ T₃ k, blockOp_mul_blockOp]
    congr 1
    · simp [← mul_def, ← pow_succ']
    · ext x₂
      rw [Finset.sum_range_succ', add_apply, add_apply, comp_apply, sum_apply, map_sum,
        sum_apply]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
        simp only [hexp, comp_apply, pow_succ', mul_apply_eq_comp]
    · simp
    · simp [← mul_def, ← pow_succ']

/-- Conjugating a bounded operator by a unitary equivalence preserves its spectrum. -/
theorem spectrum_unitaryConj {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    spectrum ℂ (unitaryConj U T) = spectrum ℂ T :=
  AlgEquiv.spectrum_eq U.conjStarAlgEquiv.toAlgEquiv T

private lemma isUnit_sub_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₃ : E →L[ℂ] E) {n : ℕ} (hT₃ : T₃ ^ n = 0) {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - T₃) := by
  let R₃ : E →L[ℂ] E := ∑ j ∈ Finset.range n, (μ⁻¹ ^ (j + 1)) • T₃ ^ j
  have hgeom : ∀ j : ℕ,
      (algebraMap ℂ (E →L[ℂ] E) μ - T₃) * ((μ⁻¹ ^ (j + 1)) • T₃ ^ j) =
        (μ⁻¹ ^ j) • T₃ ^ j - (μ⁻¹ ^ (j + 1)) • T₃ ^ (j + 1) := by
    intro j
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, pow_succ',
      ← mul_assoc, mul_inv_cancel₀ hμ, one_mul, mul_smul_comm]
    congr 2
    exact (pow_succ' T₃ j).symm
  have hgeom_right : ∀ j : ℕ,
      ((μ⁻¹ ^ (j + 1)) • T₃ ^ j) * (algebraMap ℂ (E →L[ℂ] E) μ - T₃) =
        (μ⁻¹ ^ j) • T₃ ^ j - (μ⁻¹ ^ (j + 1)) • T₃ ^ (j + 1) := by
    intro j
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, pow_succ',
      ← mul_assoc, mul_inv_cancel₀ hμ, one_mul, smul_mul_assoc, ← pow_succ]
  refine isUnit_iff_exists.mpr ⟨R₃, ?_, ?_⟩
  · calc
      (algebraMap ℂ (E →L[ℂ] E) μ - T₃) * R₃
        = ∑ j ∈ Finset.range n,
            ((μ⁻¹ ^ j) • T₃ ^ j - (μ⁻¹ ^ (j + 1)) • T₃ ^ (j + 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hgeom j
      _ = (μ⁻¹ ^ 0) • T₃ ^ 0 - (μ⁻¹ ^ n) • T₃ ^ n :=
          Finset.sum_range_sub' (fun j ↦ (μ⁻¹ ^ j) • T₃ ^ j) n
      _ = 1 := by simp [hT₃]
  · calc
      R₃ * (algebraMap ℂ (E →L[ℂ] E) μ - T₃)
        = ∑ j ∈ Finset.range n,
            ((μ⁻¹ ^ j) • T₃ ^ j - (μ⁻¹ ^ (j + 1)) • T₃ ^ (j + 1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ hgeom_right j
      _ = (μ⁻¹ ^ 0) • T₃ ^ 0 - (μ⁻¹ ^ n) • T₃ ^ n :=
          Finset.sum_range_sub' (fun j ↦ (μ⁻¹ ^ j) • T₃ ^ j) n
      _ = 1 := by simp [hT₃]

/-- For an upper-triangular block operator `[[T₁, T₂], [0, T₃]]` on `WithLp 2 (E₁ × E₂)` with
`Nontrivial E₂` and nilpotent `T₃` (`T₃ ^ n = 0`), $\sigma(T) = \sigma(T_1) \cup \{0\}$
(`main.tex`, Theorem 2.1, line 138). -/
theorem spectrum_blockOp_upperTriang_of_nilpotent {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [Nontrivial E₂]
    (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₁) (T₃ : E₂ →L[ℂ] E₂)
    {n : ℕ} (hT₃ : T₃ ^ n = 0) :
    spectrum ℂ (ContinuousLinearMap.blockOp T₁ T₂ 0 T₃) = spectrum ℂ T₁ ∪ {0} := by
  let B := ContinuousLinearMap.blockOp T₁ T₂ 0 T₃
  have hzero : (0 : ℂ) ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu.pow n
    let uinv : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) := (u⁻¹ : _)
    have h1 : (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) = B ^ n * uinv := by
      rw [← hu_eq, u.mul_inv]
    have h22 := congrArg ContinuousLinearMap.blockEntry22 h1
    rw [← blockOp_one, blockEntry22_blockOp, ← blockOp_blockEntries uinv,
      blockOp_upperTriang_pow T₁ T₂ T₃ n, hT₃, blockOp_mul_blockOp, blockEntry22_blockOp] at h22
    simp only [zero_comp, add_zero] at h22
    exact one_ne_zero h22
  ext μ
  simp only [Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_cases hμ0 : μ = 0
    · exact Or.inr hμ0
    · refine Or.inl ?_
      by_contra hμ1
      rw [spectrum.mem_iff, not_not] at hμ1
      obtain ⟨u₁, hu₁⟩ := hμ1
      obtain ⟨u₃, hu₃⟩ := isUnit_sub_of_pow_eq_zero T₃ hT₃ hμ0
      let R₁ : E₁ →L[ℂ] E₁ := (u₁⁻¹ : _)
      let R₃ : E₂ →L[ℂ] E₂ := (u₃⁻¹ : _)
      have hR₁_left : (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) * R₁ = 1 := by
        rw [← hu₁]
        exact u₁.mul_inv
      have hR₁_right : R₁ * (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) = 1 := by
        rw [← hu₁]
        exact u₁.inv_mul
      have hR₃_left : (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) * R₃ = 1 := by
        rw [← hu₃]
        exact u₃.mul_inv
      have hR₃_right : R₃ * (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) = 1 := by
        rw [← hu₃]
        exact u₃.inv_mul
      have hsub_eq :
          algebraMap ℂ (WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) μ - B =
            ContinuousLinearMap.blockOp (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) (-T₂) 0
              (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) := by
        rw [Algebra.algebraMap_eq_smul_one, ← blockOp_one, ← blockOp_smul, ← blockOp_sub]
        simp [Algebra.algebraMap_eq_smul_one]
      have hinv : IsUnit (algebraMap ℂ (WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) μ - B) := by
        rw [hsub_eq]
        refine isUnit_iff_exists.mpr
          ⟨ContinuousLinearMap.blockOp R₁ (R₁ ∘L T₂ ∘L R₃) 0 R₃, ?_, ?_⟩
        · rw [blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff]
          refine ⟨?_, ?_, by simp, ?_⟩
          · simpa [mul_def] using hR₁_left
          · calc
              (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) ∘L (R₁ ∘L T₂ ∘L R₃) + (-T₂) ∘L R₃
                = (((algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) * R₁) ∘L T₂ ∘L R₃) - T₂ ∘L R₃ := by
                  simp [mul_def, comp_assoc, sub_eq_add_neg]
              _ = 0 := by rw [hR₁_left, one_def, id_comp, sub_self]
          · simpa [mul_def] using hR₃_left
        · rw [blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff]
          refine ⟨?_, ?_, by simp, ?_⟩
          · simpa [mul_def] using hR₁_right
          · calc
              R₁ ∘L (-T₂) + (R₁ ∘L T₂ ∘L R₃) ∘L (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃)
                = -(R₁ ∘L T₂) + R₁ ∘L T₂ ∘L (R₃ * (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃)) := by
                  simp [mul_def, comp_assoc]
              _ = 0 := by rw [hR₃_right, one_def, comp_id, neg_add_cancel]
          · simpa [mul_def] using hR₃_right
      exact hμ (spectrum.mem_resolventSet_iff.mpr hinv)
  · rintro (hμ1 | rfl)
    · by_cases hμ0 : μ = 0
      · subst hμ0
        exact hzero
      · rw [spectrum.mem_iff] at hμ1 ⊢
        intro hu
        obtain ⟨u₃, hu₃⟩ := isUnit_sub_of_pow_eq_zero T₃ hT₃ hμ0
        obtain ⟨u, hu_eq⟩ := hu
        let N : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) := (u⁻¹ : _)
        have hsub_eq :
            algebraMap ℂ (WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) μ - B =
              ContinuousLinearMap.blockOp (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) (-T₂) 0
                (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) := by
          rw [Algebra.algebraMap_eq_smul_one, ← blockOp_one, ← blockOp_smul, ← blockOp_sub]
          simp [Algebra.algebraMap_eq_smul_one]
        have hleft :
            ContinuousLinearMap.blockOp (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) (-T₂) 0
                (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) * N = 1 := by
          rw [← hsub_eq, ← hu_eq]
          exact u.mul_inv
        have hright :
            N * ContinuousLinearMap.blockOp (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - T₁) (-T₂) 0
                (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - T₃) = 1 := by
          rw [← hsub_eq, ← hu_eq]
          exact u.inv_mul
        have h21 := congrArg ContinuousLinearMap.blockEntry21 hleft
        rw [← blockOp_one, blockEntry21_blockOp, ← blockOp_blockEntries N,
          blockOp_mul_blockOp, blockEntry21_blockOp] at h21
        simp only [zero_comp, zero_add] at h21
        have hN21 : N.blockEntry21 = 0 := by
          have hmul0 : (u₃ : E₂ →L[ℂ] E₂) ∘L N.blockEntry21 = 0 := by
            rw [hu₃]
            exact h21
          have hcancel := congrArg
            (fun X : E₁ →L[ℂ] E₂ ↦ ((u₃⁻¹ : (E₂ →L[ℂ] E₂)ˣ) : E₂ →L[ℂ] E₂) ∘L X) hmul0
          simpa [← comp_assoc, ← mul_def, one_def] using hcancel
        have h11_l := congrArg ContinuousLinearMap.blockEntry11 hleft
        have h11_r := congrArg ContinuousLinearMap.blockEntry11 hright
        rw [← blockOp_one, blockEntry11_blockOp, ← blockOp_blockEntries N,
          blockOp_mul_blockOp, blockEntry11_blockOp] at h11_l h11_r
        simp only [hN21, comp_zero, add_zero] at h11_l h11_r
        exact hμ1 (isUnit_iff_exists.mpr
          ⟨N.blockEntry11, by simpa [mul_def] using h11_l, by simpa [mul_def] using h11_r⟩)
    · exact hzero

end BlockPowerAndSpectrum

/-! ### 3. Block Structure Theorem (Theorem 2.1) and Dense-Range Collapse (Corollary 2.2) -/

section Theorem21AndCorollary21

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
private lemma unitaryConj_pow (U : H ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) :
    ∀ k : ℕ, unitaryConj U (A ^ k) = (unitaryConj U A) ^ k
  | 0 => by
    ext y
    simp
  | k + 1 => by
    rw [pow_succ', pow_succ', ← unitaryConj_pow U A k]
    ext y
    simp [mul_apply_eq_comp]

omit [CompleteSpace H] [CompleteSpace K] in
private lemma conjOp_conjConjugation (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    conjOp (InnerProductSpace.conjConjugation U C) (unitaryConj U A) =
      unitaryConj U (conjOp C A) := by
  ext y
  simp [conjOp_apply]

/-- Transporting `mcIsometryOp` across a unitary equivalence `U : H ≃ₗᵢ[ℂ] K`. -/
theorem mcIsometryOp_conjConjugation (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H)
    (m : ℕ) (T : H →L[ℂ] H) :
    mcIsometryOp m (InnerProductSpace.conjConjugation U C) (unitaryConj U T) =
      unitaryConj U (mcIsometryOp m C T) := by
  rw [mcIsometryOp_def, mcIsometryOp_def]
  ext y
  simp only [sum_apply, smul_apply, unitaryConj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h1 :
      ((unitaryConj U T).adjoint ^ (m - j)) = unitaryConj U (T.adjoint ^ (m - j)) := by
    rw [adjoint_unitaryConj, ← unitaryConj_pow]
  have h2 :
      conjOp (InnerProductSpace.conjConjugation U C) ((unitaryConj U T) ^ (m - j)) =
        unitaryConj U (conjOp C (T ^ (m - j))) := by
    rw [← unitaryConj_pow, conjOp_conjConjugation]
  rw [h1, h2]
  simp only [mul_apply_eq_comp, unitaryConj_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Unitary invariance of `IsMCIsometry`. -/
theorem isMCIsometry_conjConjugation_iff (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H)
    {m : ℕ} {T : H →L[ℂ] H} :
    IsMCIsometry m (InnerProductSpace.conjConjugation U C) (unitaryConj U T) ↔
      IsMCIsometry m C T := by
  rw [isMCIsometry_iff, isMCIsometry_iff, mcIsometryOp_conjConjugation]
  constructor
  · intro h
    ext x
    have hx := DFunLike.congr_fun h (U x)
    simpa using congrArg U.symm hx
  · intro h
    rw [h]
    ext y
    simp

/-- Unitary invariance of `IsNQuasiMCIsometry`. -/
theorem isNQuasiMCIsometry_conjConjugation_iff (U : H ≃ₗᵢ[ℂ] K) (C : H ≃ₗᵢ⋆[ℂ] H)
    {n m : ℕ} {T : H →L[ℂ] H} :
    IsNQuasiMCIsometry n m (InnerProductSpace.conjConjugation U C) (unitaryConj U T) ↔
      IsNQuasiMCIsometry n m C T := by
  rw [isNQuasiMCIsometry_iff, isNQuasiMCIsometry_iff, mcIsometryOp_conjConjugation]
  have hconj :
      (unitaryConj U T).adjoint ^ n * unitaryConj U (mcIsometryOp m C T) *
          (unitaryConj U T) ^ n =
        unitaryConj U ((T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n)) := by
    rw [adjoint_unitaryConj, ← unitaryConj_pow, ← unitaryConj_pow]
    ext y
    simp only [mul_apply_eq_comp, unitaryConj_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hconj]
  constructor
  · intro h
    ext x
    have hx := DFunLike.congr_fun h (U x)
    simpa only [unitaryConj_apply, LinearIsometryEquiv.symm_apply_apply, map_zero,
      zero_apply] using congrArg U.symm hx
  · intro h
    rw [h]
    ext y
    simp

private lemma blockEntry11_mcIsometryOp_upperTriang
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (C₁ : E₁ ≃ₗᵢ⋆[ℂ] E₁) (C₂ : E₂ ≃ₗᵢ⋆[ℂ] E₂)
    (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₁) (T₃ : E₂ →L[ℂ] E₂) (m : ℕ) :
    (mcIsometryOp m (InnerProductSpace.prodConjEquiv C₁ C₂)
      (ContinuousLinearMap.blockOp T₁ T₂ 0 T₃)).blockEntry11 = mcIsometryOp m C₁ T₁ := by
  ext x₁
  change (mcIsometryOp m (InnerProductSpace.prodConjEquiv C₁ C₂)
    (ContinuousLinearMap.blockOp T₁ T₂ 0 T₃) (WithLp.toLp 2 (x₁, 0))).fst =
    mcIsometryOp m C₁ T₁ x₁
  rw [mcIsometryOp_def, mcIsometryOp_def, sum_apply, sum_apply]
  change (WithLp.ofLp (∑ k ∈ Finset.range (m + 1),
    (((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
      ((ContinuousLinearMap.blockOp T₁ T₂ 0 T₃).adjoint ^ (m - k) *
        conjOp (InnerProductSpace.prodConjEquiv C₁ C₂)
          ((ContinuousLinearMap.blockOp T₁ T₂ 0 T₃) ^ (m - k))))
      (WithLp.toLp 2 (x₁, 0)))).1 = _
  rw [WithLp.ofLp_sum, Prod.fst_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, WithLp.ofLp_smul]
  let B := ContinuousLinearMap.blockOp T₁ T₂ 0 T₃
  have hpow : B ^ (m - k) =
      ContinuousLinearMap.blockOp (T₁ ^ (m - k))
        (∑ j ∈ Finset.range (m - k), (T₁ ^ j) ∘L T₂ ∘L (T₃ ^ (m - k - 1 - j))) 0
        (T₃ ^ (m - k)) :=
    blockOp_upperTriang_pow T₁ T₂ T₃ (m - k)
  have hadj : (B.adjoint ^ (m - k)) = (B ^ (m - k)).adjoint := by
    simp [← star_eq_adjoint, star_pow]
  have hadj1 : (T₁.adjoint ^ (m - k)) = (T₁ ^ (m - k)).adjoint := by
    simp [← star_eq_adjoint, star_pow]
  rw [mul_apply_eq_comp, hadj, hadj1, hpow, adjoint_blockOp, blockOp_apply]
  simp [conjOp_apply]

private lemma isNQuasiMCIsometry_blockOp_of_isMCIsometry
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {C₁ : E₁ ≃ₗᵢ⋆[ℂ] E₁} (C₂ : E₂ ≃ₗᵢ⋆[ℂ] E₂)
    {T₁ : E₁ →L[ℂ] E₁} (T₂ : E₂ →L[ℂ] E₁) {T₃ : E₂ →L[ℂ] E₂}
    {n m : ℕ} (hT₁ : IsMCIsometry m C₁ T₁) (hT₃ : T₃ ^ n = 0) :
    IsNQuasiMCIsometry n m (InnerProductSpace.prodConjEquiv C₁ C₂)
      (ContinuousLinearMap.blockOp T₁ T₂ 0 T₃) := by
  rw [isNQuasiMCIsometry_iff]
  let B := ContinuousLinearMap.blockOp T₁ T₂ 0 T₃
  let B_n : E₂ →L[ℂ] E₁ := ∑ j ∈ Finset.range n, (T₁ ^ j) ∘L T₂ ∘L (T₃ ^ (n - 1 - j))
  have hBn : B ^ n = ContinuousLinearMap.blockOp (T₁ ^ n) B_n 0 0 := by
    simpa [B, B_n, hT₃] using blockOp_upperTriang_pow T₁ T₂ T₃ n
  have hBn_adj : B.adjoint ^ n = ContinuousLinearMap.blockOp (T₁.adjoint ^ n) 0 B_n.adjoint 0 := by
    have hadj : B.adjoint ^ n = (B ^ n).adjoint := by
      simp [← star_eq_adjoint, star_pow]
    rw [hadj, hBn, adjoint_blockOp]
    simp [← star_eq_adjoint, star_pow]
  let D := mcIsometryOp m (InnerProductSpace.prodConjEquiv C₁ C₂) B
  have hD11 : D.blockEntry11 = 0 := by
    rw [blockEntry11_mcIsometryOp_upperTriang]
    exact isMCIsometry_iff.mp hT₁
  change B.adjoint ^ n * D * B ^ n = 0
  rw [hBn_adj, hBn, ← blockOp_blockEntries D, blockOp_mul_blockOp, blockOp_mul_blockOp,
    ← blockOp_zero, blockOp_eq_iff]
  simp [hD11]

/-- Unconditional block characterization of $n$-quasi-$(m, C)$-isometries for
$C = C_1 \oplus C_2$ on $\mathcal{H} = \overline{\mathcal{R}(T^n)} \oplus \mathcal{N}(T^{*n})$
(generalizing to arbitrary antiunitary equivalences $C_1, C_2$). -/
theorem theorem2_1_block_iff (n m : ℕ) (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T}
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ} :
    IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T ↔
      IsMCIsometry m C₁ (restrictRangeClosure n T) := by
  let U := (rangeClosure n T).orthogonalDecomposition
  let C_prod := InnerProductSpace.prodConjEquiv C₁ C₂
  let C := rangeClosureSplitConj n T C₁ C₂
  have hC_trans : InnerProductSpace.conjConjugation U C = C_prod :=
    conjConjugation_orthogonalDecomposition_rangeClosureSplitConj n T C₁ C₂
  rw [← isNQuasiMCIsometry_conjConjugation_iff U C, hC_trans, unitaryConj_rangeClosure_eq_blockOp]
  constructor
  · intro hB
    rw [isNQuasiMCIsometry_iff] at hB
    rw [isMCIsometry_iff, ← blockEntry11_mcIsometryOp_upperTriang C₁ C₂
      (restrictRangeClosure n T) (T.subspaceBlock12 (rangeClosure n T))
      (T.subspaceBlock22 (rangeClosure n T)) m]
    let D := mcIsometryOp m C_prod
      (ContinuousLinearMap.blockOp (restrictRangeClosure n T)
        (T.subspaceBlock12 (rangeClosure n T)) 0 (T.subspaceBlock22 (rangeClosure n T)))
    change D.blockEntry11 = 0
    have hD_orig : unitaryConj U (mcIsometryOp m C T) = D := by
      rw [← mcIsometryOp_conjConjugation U C, hC_trans, unitaryConj_rangeClosure_eq_blockOp]
    have hq_orig : (T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n) = 0 := by
      have h' : IsNQuasiMCIsometry n m C T :=
        (isNQuasiMCIsometry_conjConjugation_iff U C).mp
          (by rw [hC_trans, unitaryConj_rangeClosure_eq_blockOp]; exact hB)
      exact isNQuasiMCIsometry_iff.mp h'
    have hrange_inner : ∀ x y : H, ⟪mcIsometryOp m C T ((T ^ n) x), (T ^ n) y⟫_ℂ = 0 := by
      intro x y
      have hadj : (T ^ n).adjoint = T.adjoint ^ n := by
        simp [← star_eq_adjoint, star_pow]
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      have hz := DFunLike.congr_fun hq_orig x
      change ((T.adjoint ^ n) (mcIsometryOp m C T ((T ^ n) x))) = 0 at hz
      rw [hz, inner_zero_left]
    have hK_inner : ∀ u v : rangeClosure n T,
        ⟪mcIsometryOp m C T (u : H), (v : H)⟫_ℂ = 0 := by
      intro u v
      have hv : ∀ x : H, ⟪mcIsometryOp m C T ((T ^ n) x), (v : H)⟫_ℂ = 0 := by
        intro x
        let S : Submodule ℂ H := LinearMap.ker
          ((innerSL ℂ (mcIsometryOp m C T ((T ^ n) x)) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
        have hS_closed : IsClosed (S : Set H) :=
          (innerSL ℂ (mcIsometryOp m C T ((T ^ n) x))).isClosed_ker
        have hS_le : LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ S := by
          rintro _ ⟨y, rfl⟩
          exact hrange_inner x y
        exact Submodule.topologicalClosure_minimal _ hS_le hS_closed v.2
      let S' : Submodule ℂ H := LinearMap.ker
        ((((innerSL ℂ (v : H)).comp (mcIsometryOp m C T)) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
      have hS'_closed : IsClosed (S' : Set H) :=
        (((innerSL ℂ (v : H)).comp (mcIsometryOp m C T))).isClosed_ker
      have hS'_le : LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ S' := by
        rintro _ ⟨x, rfl⟩
        change ⟪(v : H), mcIsometryOp m C T ((T ^ n) x)⟫_ℂ = 0
        rw [← inner_conj_symm, hv x, map_zero]
      have hu0 : ⟪(v : H), mcIsometryOp m C T (u : H)⟫_ℂ = 0 :=
        Submodule.topologicalClosure_minimal _ hS'_le hS'_closed u.2
      rw [← inner_conj_symm, hu0, map_zero]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [zero_apply, inner_zero_left]
    have hDu :
        D (WithLp.toLp 2 (u, 0)) =
          WithLp.toLp 2 (D.blockEntry11 u, D.blockEntry21 u) :=
      rfl
    have hinner_prod :
        ⟪D (WithLp.toLp 2 (u, 0)), WithLp.toLp 2 (v, 0)⟫_ℂ = ⟪D.blockEntry11 u, v⟫_ℂ := by
      rw [hDu, WithLp.prod_inner_apply]
      simp
    rw [← hinner_prod, ← hD_orig]
    have hUu : U.symm (WithLp.toLp 2 (u, 0)) = (u : H) := by
      simp [U]
    have hUv : U (v : H) = WithLp.toLp 2 (v, 0) :=
      Submodule.orthogonalDecomposition_apply_of_mem (rangeClosure n T) v
    simp only [unitaryConj_apply, hUu]
    have hUiso := U.inner_map_map (mcIsometryOp m C T (u : H)) (v : H)
    rw [← hUv, hUiso]
    exact hK_inner u v
  · intro hT₁
    exact isNQuasiMCIsometry_blockOp_of_isMCIsometry C₂ (T.subspaceBlock12 (rangeClosure n T))
      hT₁ (subspaceBlock22_rangeClosure_pow_eq_zero n T)

/-- Structure and spectral characterization of $n$-quasi-$(m, C)$-isometries when
$\mathcal{R}(T^n)$ is not dense (`main.tex`, Theorem 2.1, lines 129–139; generalizing to
arbitrary antiunitary equivalences $C_1, C_2$). -/
theorem theorem2_1 (n m : ℕ) (T : H →L[ℂ] H) (hnd : ¬ DenseRange (T ^ n))
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T}
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ} :
    IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T ↔
      IsMCIsometry m C₁ (restrictRangeClosure n T) ∧
        (T.subspaceBlock22 (rangeClosure n T)) ^ n = 0 ∧
        spectrum ℂ T = spectrum ℂ (restrictRangeClosure n T) ∪ {0} := by
  have : Nontrivial (rangeClosure n T)ᗮ :=
    (not_denseRange_pow_iff_nontrivial_orthogonal n T).mp hnd
  rw [theorem2_1_block_iff n m T]
  constructor
  · intro hT₁
    refine ⟨hT₁, subspaceBlock22_rangeClosure_pow_eq_zero n T, ?_⟩
    rw [← spectrum_unitaryConj (rangeClosure n T).orthogonalDecomposition T,
      unitaryConj_rangeClosure_eq_blockOp]
    exact spectrum_blockOp_upperTriang_of_nilpotent (restrictRangeClosure n T)
      (T.subspaceBlock12 (rangeClosure n T)) (T.subspaceBlock22 (rangeClosure n T))
      (subspaceBlock22_rangeClosure_pow_eq_zero n T)
  · exact fun h ↦ h.1

/-- If `T` is an $n$-quasi-$(m, C)$-isometry and $\mathcal{R}(T^n)$ is dense in $\mathcal{H}$,
then `T` is an $(m, C)$-isometry (`main.tex`, Corollary 2.2, lines 215–217). -/
theorem corollary2_1 {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsNQuasiMCIsometry n m C T) (hdense : DenseRange (T ^ n)) :
    IsMCIsometry m C T := by
  rw [isNQuasiMCIsometry_iff] at hT
  rw [isMCIsometry_iff]
  have hrange : ∀ x y : H, ⟪mcIsometryOp m C T ((T ^ n) x), (T ^ n) y⟫_ℂ = 0 := by
    intro x y
    have hadj : (T ^ n).adjoint = T.adjoint ^ n := by
      simp [← star_eq_adjoint, star_pow]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    have hz := DFunLike.congr_fun hT x
    change ((T.adjoint ^ n) (mcIsometryOp m C T ((T ^ n) x))) = 0 at hz
    rw [hz, inner_zero_left]
  have htop : rangeClosure n T = ⊤ := (denseRange_pow_iff_rangeClosure_eq_top n T).mp hdense
  have hall : ∀ u v : H, ⟪mcIsometryOp m C T u, v⟫_ℂ = 0 := by
    intro u v
    have hv : ∀ x : H, ⟪mcIsometryOp m C T ((T ^ n) x), v⟫_ℂ = 0 := by
      intro x
      let S : Submodule ℂ H := LinearMap.ker
        ((innerSL ℂ (mcIsometryOp m C T ((T ^ n) x)) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
      have hS_closed : IsClosed (S : Set H) :=
        (innerSL ℂ (mcIsometryOp m C T ((T ^ n) x))).isClosed_ker
      have hS_le : LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ S := by
        rintro _ ⟨y, rfl⟩
        exact hrange x y
      have hmem : v ∈ rangeClosure n T := by
        rw [htop]
        trivial
      exact Submodule.topologicalClosure_minimal _ hS_le hS_closed hmem
    let S' : Submodule ℂ H := LinearMap.ker
      ((((innerSL ℂ v).comp (mcIsometryOp m C T)) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
    have hS'_closed : IsClosed (S' : Set H) :=
      (((innerSL ℂ v).comp (mcIsometryOp m C T))).isClosed_ker
    have hS'_le : LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ S' := by
      rintro _ ⟨x, rfl⟩
      change ⟪v, mcIsometryOp m C T ((T ^ n) x)⟫_ℂ = 0
      rw [← inner_conj_symm, hv x, map_zero]
    have hmem' : u ∈ rangeClosure n T := by
      rw [htop]
      trivial
    have hu0 : ⟪v, mcIsometryOp m C T u⟫_ℂ = 0 :=
      Submodule.topologicalClosure_minimal _ hS'_le hS'_closed hmem'
    rw [← inner_conj_symm, hu0, map_zero]
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [zero_apply, inner_zero_left]
  exact hall u v

end Theorem21AndCorollary21

/-! ### 4. Powers, Order Monotonicity, Normaloid Reduction, and Proper Inclusion Witness -/

section PowersMonotonicityAndNormaloid

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every positive power `T ^ k` (`1 ≤ k`) of an $n$-quasi-$(m, C)$-isometry is again an
$n$-quasi-$(m, C)$-isometry (`main.tex`, Theorem 2.3, lines 220–224). -/
theorem theorem2_2 {n m k : ℕ} (hk : 1 ≤ k) (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ}
    (hT : IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T) :
    IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) (T ^ k) := by
  have hT₁ : IsMCIsometry m C₁ (restrictRangeClosure n T) :=
    (theorem2_1_block_iff n m T).mp hT
  have hT₁k : IsMCIsometry m C₁ ((restrictRangeClosure n T) ^ k) :=
    IsMCIsometry.pow hC₁ hT₁
  have hT₃k : ((T.subspaceBlock22 (rangeClosure n T)) ^ k) ^ n = 0 := by
    rw [← pow_mul, mul_comm, pow_mul, subspaceBlock22_rangeClosure_pow_eq_zero,
      zero_pow (by omega)]
  let U := (rangeClosure n T).orthogonalDecomposition
  let C := rangeClosureSplitConj n T C₁ C₂
  have hC_trans :
      InnerProductSpace.conjConjugation U C = InnerProductSpace.prodConjEquiv C₁ C₂ :=
    conjConjugation_orthogonalDecomposition_rangeClosureSplitConj n T C₁ C₂
  rw [← isNQuasiMCIsometry_conjConjugation_iff U C, hC_trans, unitaryConj_pow,
    unitaryConj_rangeClosure_eq_blockOp, blockOp_upperTriang_pow]
  exact isNQuasiMCIsometry_blockOp_of_isMCIsometry C₂ _ hT₁k hT₃k

/-- When `1 ≤ m`, every power `T ^ k` (including `k = 0`) of an $n$-quasi-$(m, C)$-isometry is an
$n$-quasi-$(m, C)$-isometry (`main.tex`, Theorem 2.3, lines 220–224). -/
theorem theorem2_2_of_one_le_order {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ}
    (hC₂ : InnerProductSpace.IsConjugation C₂)
    (hT : IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T) :
    IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) (T ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hC : InnerProductSpace.IsConjugation (rangeClosureSplitConj n T C₁ C₂) :=
      isConjugation_rangeClosureSplitConj n T hC₁ hC₂
    rw [pow_zero]
    exact (isMCIsometry_one hm hC).isNQuasiMCIsometry n
  · exact theorem2_2 hk T hC₁ hT

/-- Order monotonicity for $(m, C)$-isometries: every $(m, C)$-isometry is a $(k, C)$-isometry
for `m ≤ k` (`main.tex`, line 251). -/
theorem IsMCIsometry.mono {m k : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : InnerProductSpace.IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsMCIsometry m C T) (hmk : m ≤ k) :
    IsMCIsometry k C T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  rw [isMCIsometry_iff] at hT ⊢
  induction d with
  | zero => simpa using hT
  | succ d ih =>
    rw [← add_assoc, mcIsometryOp_succ hC, ih]
    simp

/-- Order monotonicity in both indices: every $n$-quasi-$(m, C)$-isometry is an
$l$-quasi-$(k, C)$-isometry whenever `m ≤ k` and `n ≤ l`
(`main.tex`, Proposition 2.6, lines 253–257). -/
theorem proposition2_1 {n m k l : ℕ} (hmk : m ≤ k) (hnl : n ≤ l) (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ}
    (hT : IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T) :
    IsNQuasiMCIsometry l k (rangeClosureSplitConj n T C₁ C₂) T := by
  have hT₁ : IsMCIsometry m C₁ (restrictRangeClosure n T) :=
    (theorem2_1_block_iff n m T).mp hT
  have hnk : IsNQuasiMCIsometry n k (rangeClosureSplitConj n T C₁ C₂) T :=
    (theorem2_1_block_iff n k T).mpr (IsMCIsometry.mono hC₁ hT₁ hmk)
  exact hnk.mono_quasi hnl

/-- If `T` is an $n$-quasi-$(m, C)$-isometry and $T(CTC) = (CTC)T$, then `T` is an
$n$-quasi-$(k, C)$-isometry for every `m ≤ k` (`main.tex`, Lemma 2.7, lines 271–273). -/
theorem lemma2_1 {n m k : ℕ} (hmk : m ≤ k) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : InnerProductSpace.IsConjugation C) {T : H →L[ℂ] H}
    (hT : IsNQuasiMCIsometry n m C T) (hcomm : T * conjOp C T = conjOp C T * T) :
    IsNQuasiMCIsometry n k C T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  rw [isNQuasiMCIsometry_iff] at hT ⊢
  have hcomm_pow : T ^ n * conjOp C T = conjOp C T * T ^ n :=
    (Commute.pow_left hcomm n).eq
  induction d with
  | zero => simpa using hT
  | succ d ih =>
    rw [← add_assoc, mcIsometryOp_succ hC, mul_sub, sub_mul, ih, sub_zero]
    have hadj_pow : T.adjoint ^ n * T.adjoint = T.adjoint * T.adjoint ^ n := by
      rw [← pow_succ, pow_succ']
    calc
      T.adjoint ^ n * (T.adjoint * mcIsometryOp (m + d) C T * conjOp C T) * T ^ n
        = (T.adjoint ^ n * T.adjoint) * mcIsometryOp (m + d) C T *
            (conjOp C T * T ^ n) := by noncomm_ring
      _ = (T.adjoint * T.adjoint ^ n) * mcIsometryOp (m + d) C T *
            (T ^ n * conjOp C T) := by rw [hadj_pow, hcomm_pow]
      _ = T.adjoint * ((T.adjoint ^ n) * mcIsometryOp (m + d) C T * (T ^ n)) *
            conjOp C T := by noncomm_ring
      _ = 0 := by rw [ih, mul_zero, zero_mul]

/-- Spectral-radius characterization of `ContinuousLinearMap.IsNormaloid`: on a complex Hilbert
space, `A` is normaloid if and only if $r(A) = \|A\|$ (`main.tex`, lines 280–281). -/
theorem isNormaloid_iff_ofReal_norm_eq_spectralRadius (A : H →L[ℂ] H) :
    ContinuousLinearMap.IsNormaloid A ↔ ENNReal.ofReal ‖A‖ = spectralRadius ℂ A := by
  rw [ContinuousLinearMap.isNormaloid_iff_spectralRadius_eq_nnnorm, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal, eq_comm]

/-- Every power-bounded $n$-quasi-$(m, C)$-isometry is an $n$-quasi-$(1, C)$-isometry
(`main.tex`, Theorem 2.8, lines 282–286; strengthens the source statement by omitting the
redundant normaloid assumption on $T_1 C_1 T_1 C_1 - I$). -/
theorem theorem2_3 {n m : ℕ} (T : H →L[ℂ] H)
    {C₁ : rangeClosure n T ≃ₗᵢ⋆[ℂ] rangeClosure n T} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n T)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n T)ᗮ}
    (hT : IsNQuasiMCIsometry n m (rangeClosureSplitConj n T C₁ C₂) T)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    IsNQuasiMCIsometry n 1 (rangeClosureSplitConj n T C₁ C₂) T := by
  have hT₁ : IsMCIsometry m C₁ (restrictRangeClosure n T) :=
    (theorem2_1_block_iff n m T).mp hT
  have hT₁_bdd : ∃ M : ℝ, ∀ k : ℕ, ‖(restrictRangeClosure n T) ^ k‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := (norm_nonneg (T ^ 0)).trans (hM 0)
    refine ⟨M, fun k ↦ ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_⟩
    change ‖((restrictRangeClosure n T ^ k) x : H)‖ ≤ M * ‖(x : H)‖
    rw [restrictRangeClosure_pow_apply]
    exact ((T ^ k).le_opNorm (x : H)).trans
      (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg (x : H)))
  exact (theorem2_1_block_iff n 1 T).mpr
    (IsMCIsometry.isOneCIsometry_of_powerBounded hC₁ hT₁ hT₁_bdd)

private noncomputable def coordProj0 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])

/-- The class of $n$-quasi-$(m, C)$-isometries properly contains the class of $(m, C)$-isometries
(`main.tex`, line 112): the rank-one orthogonal projection onto the first coordinate of
`EuclideanSpace ℂ (Fin 2)` is a $1$-quasi-$(1, C)$-isometry that is not a $(1, C)$-isometry. -/
theorem exists_isNQuasiMCIsometry_not_isMCIsometry :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (C : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2)),
      InnerProductSpace.IsConjugation C ∧
        IsNQuasiMCIsometry 1 1 C T ∧ ¬ IsMCIsometry 1 C T := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let C := b.conjugation
  have hC : InnerProductSpace.IsConjugation C := isConjugation_orthonormalBasis b
  have hcoord : ∀ x : EuclideanSpace ℂ (Fin 2), coordProj0 x = WithLp.toLp 2 ![x 0, 0] :=
    fun _ ↦ rfl
  have hadj : coordProj0.adjoint = coordProj0 := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    simp [hcoord, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  have hC_coord : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
      (C x).ofLp i = starRingEnd ℂ (x.ofLp i) := by
    intro x i
    have hx : x = ∑ j : Fin 2, x.ofLp j • b j := by
      simpa [b] using (b.sum_repr x).symm
    conv_lhs => rw [hx]
    simp only [C, map_sum, map_smulₛₗ, b.conjugation_basis]
    fin_cases i <;> simp [Fin.sum_univ_two, b, EuclideanSpace.basisFun_apply]
  have hconj : conjOp C coordProj0 = coordProj0 := by
    ext x i
    fin_cases i <;> simp [conjOp_apply, hC_coord, hcoord]
  have hidem : coordProj0 * coordProj0 = coordProj0 := by
    ext x i
    fin_cases i <;> simp [mul_apply_eq_comp, hcoord]
  refine ⟨coordProj0, C, hC, ?_, ?_⟩
  · rw [isNQuasiMCIsometry_iff, pow_one, pow_one, mcIsometryOp_one hC, hadj, hconj,
      mul_sub, sub_mul, mul_one, hidem, hidem, hidem, sub_self]
  · intro h1
    rw [isMCIsometry_iff, mcIsometryOp_one hC, hadj, hconj] at h1
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun h1 (b 1))
    simp [hcoord, b, EuclideanSpace.basisFun_apply] at hval

end PowersMonotonicityAndNormaloid

end Papers.arxiv_1812_05722
