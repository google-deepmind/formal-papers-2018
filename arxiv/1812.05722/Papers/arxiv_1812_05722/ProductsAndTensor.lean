module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Mecheri, Sid Ahmed Ould Ahmed
   Mahmoud, "Classes of operators related to m-isometric operators", arXiv:1812.05722,
   https://arxiv.org/abs/1812.05722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_05722.Structure
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Products and Hilbert-Space Tensor Products of $n$-Quasi-$(m, C)$-Isometries

Product calculus for doubly commuting $n$-quasi-$(m, C)$-isometric operators and tensor-product
constructions on completed Hilbert tensor products $\mathcal{H} \overline{\otimes} \mathcal{K}$
in Salah Mecheri and Sid Ahmed Ould Ahmed Mahmoud,
*Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`), formalized in Lean
with standard Lean axioms:

1. **Product calculus for doubly commuting operators (Theorem 2.12, Corollary 2.13,
   Proposition 2.14)**:
   - `mcIsometryOp_mul`: binomial expansion of $\Lambda_r(T S)$ for doubly commuting operators
     (`main.tex`, line 362).
   - `theorem2_5`: $T S$ is a $\max(n_1, n_2)$-quasi-$(k + m - 1, C)$-isometry when $C = C_1 \oplus
     C_2$ via `rangeClosureSplitConj` on $\overline{\mathcal{R}(S^{n_2})} \oplus
     \mathcal{N}(S^{*n_2})$ and $T, S$ doubly commute with $T(CTC) = (CTC)T$, $T(CSC) = (CSC)T$,
     and $S^*(CTC) = (CTC)S^*$ (Theorem 2.12, `main.tex`, lines 353–372).
   - `corollary2_3`: $T S^q$ is a $\max(n_1, n_2)$-quasi-$(k + m - 1, C)$-isometry for every
     $q \ge 1$ (Corollary 2.13, `main.tex`, lines 375–380).
   - `proposition2_5`: $T S$ is a $\max(n_1, n_2)$-quasi-$(k + m - 1, C)$-isometry for an arbitrary
     conjugation $C$ when additionally $S(CSC) = (CSC)S$ (Proposition 2.14, `main.tex`,
     lines 382–390).
2. **Completed Hilbert tensor products (Lemma 2.15 and Theorem 2.16)**:
   - `HilbertTensor.mapL` ($T \overline{\otimes} S$) and `hilbertTensorConj`
     ($C \overline{\otimes} D$) on `HilbertTensor ℂ H K`, with `isConjugation_hilbertTensorConj`
     (Chō–Lee–Motoyoshi [CLH], Lemma 4.5, `main.tex`, line 402) and `conjOp_hilbertTensor_mapL`.
   - `lemma2_3_left` and `lemma2_3_right`: $T$ is an $n$-quasi-$(m, C)$-isometry if and only if
     $T \overline{\otimes} I$ (respectively $I \overline{\otimes} T$) is an
     $n$-quasi-$(m, C \overline{\otimes} D)$-isometry (Lemma 2.15, `main.tex`, lines 404–413).
   - `theorem2_6`: $T \overline{\otimes} S$ is a $\max(n_1, n_2)$-quasi-$(m + k - 1,
     C \overline{\otimes} D)$-isometry (Theorem 2.16, `main.tex`, lines 418–430).

## Main declarations

- `Papers.arxiv_1812_05722.mcIsometryOp_mul`,
  `Papers.arxiv_1812_05722.theorem2_5`,
  `Papers.arxiv_1812_05722.corollary2_3`,
  `Papers.arxiv_1812_05722.proposition2_5`.
- `Papers.arxiv_1812_05722.hilbertTensorConj`,
  `Papers.arxiv_1812_05722.hilbertTensorConj_apply_tmul`,
  `Papers.arxiv_1812_05722.isConjugation_hilbertTensorConj`,
  `Papers.arxiv_1812_05722.conjOp_hilbertTensor_mapL`.
- `Papers.arxiv_1812_05722.lemma2_3_left`,
  `Papers.arxiv_1812_05722.lemma2_3_right`,
  `Papers.arxiv_1812_05722.theorem2_6`.

## Source correspondence

- `main.tex` (`arXiv:1812.05722`):
  - Theorem 2.12 (lines 353–372): `mcIsometryOp_mul`, `theorem2_5`.
  - Corollary 2.13 (lines 375–380): `corollary2_3`.
  - Proposition 2.14 (lines 382–390): `proposition2_5`.
  - Hilbert tensor product and Chō–Lee–Motoyoshi [CLH], Lemma 4.5 (lines 392–402):
    `HilbertTensor.mapL`, `hilbertTensorConj`, `isConjugation_hilbertTensorConj`,
    `conjOp_hilbertTensor_mapL`.
  - Lemma 2.15 (lines 404–413): `lemma2_3_left`, `lemma2_3_right`.
  - Theorem 2.16 (lines 418–430): `theorem2_6`.

## Formalization notes

- In `main.tex`, Theorem 2.12 (line 353) prints $T(CSC) = S(CTC)$ in place of the commutation
  hypothesis $T(CSC) = (CSC)T$ used in its proof (line 365) and in Corollary 2.13 (line 375);
  `theorem2_5` uses the intended hypothesis $T(CSC) = (CSC)T$ (see also
  `theorem2_5_hypothesis_counterexample` in `PerturbationAndExamples.lean`).
- In `main.tex`, Theorem 2.16 (lines 419–420) omits the prefix "quasi-" before "$(k, D)$-isometric
  operator" and omits the trailing $S$ in $S(DSD) = (DSD)S$, both of which are restored in
  `theorem2_6` in accordance with its proof (line 424).
-/

public section

namespace Papers.arxiv_1812_05722

open _root_.InnerProductSpace _root_.ContinuousLinearMap TensorProduct
open PaperLib
open PaperLib.InnerProductSpace
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply unitaryConj_adjoint)
open scoped InnerProductSpace TensorProduct Papers.arxiv_1812_05722

/-! ### 1. Product Calculus for Doubly Commuting $n$-Quasi-$(m, C)$-Isometries -/

section ProductCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_pow_eq (T : H →L[ℂ] H) (k : ℕ) : (T ^ k).adjoint = T.adjoint ^ k := by
  simp [← star_eq_adjoint, star_pow]

private lemma commute_adjoint_of_commute {A B : H →L[ℂ] H} (hAB : A * B = B * A) :
    Commute A.adjoint B.adjoint := by
  rw [Commute, SemiconjBy, ← star_eq_adjoint, ← star_eq_adjoint, ← star_mul B A, ← hAB,
    star_mul A B]

omit [CompleteSpace H] in
private lemma commute_conjOp_of_commute {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {A B : H →L[ℂ] H} (hAB : A * B = B * A) :
    Commute (conjOp C A) (conjOp C B) := by
  rw [Commute, SemiconjBy, ← hC.conjOp_mul, ← hC.conjOp_mul, hAB]

private lemma commute_adjoint_conjOp_of_commute {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hS_adj_CT : S.adjoint * conjOp C T = conjOp C T * S.adjoint) :
    T.adjoint * conjOp C S = conjOp C S * T.adjoint := by
  have hadj := congrArg ContinuousLinearMap.adjoint hS_adj_CT
  simp only [← star_eq_adjoint, star_mul, star_star] at hadj
  rw [star_eq_adjoint, adjoint_conjOp hC] at hadj
  have hconj := congrArg (conjOp C) hadj
  rw [hC.conjOp_mul, hC.conjOp_mul, conjOp_conjOp hC] at hconj
  exact hconj

omit [CompleteSpace H] in
private lemma commute_conjOp_left_of_commute_right {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hTCS : T * conjOp C S = conjOp C S * T) :
    conjOp C T * S = S * conjOp C T := by
  have hconj := congrArg (conjOp C) hTCS
  rw [hC.conjOp_mul, hC.conjOp_mul, conjOp_conjOp hC] at hconj
  exact hconj

private lemma commute_mcIsometryOp_of_commute {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {A B : H →L[ℂ] H} (hAB_adj : Commute A B.adjoint)
    (hAB_conj : Commute A (conjOp C B)) (r : ℕ) :
    Commute A (mcIsometryOp r C B) := by
  rw [Commute, SemiconjBy, mcIsometryOp_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [hC.conjOp_pow]
  have h1 : Commute A (B.adjoint ^ (r - k)) := hAB_adj.pow_right (r - k)
  have h2 : Commute A (conjOp C B ^ (r - k)) := hAB_conj.pow_right (r - k)
  calc
    A * (B.adjoint ^ (r - k) * conjOp C B ^ (r - k))
        = (A * B.adjoint ^ (r - k)) * conjOp C B ^ (r - k) := by noncomm_ring
    _ = (B.adjoint ^ (r - k) * A) * conjOp C B ^ (r - k) := by rw [h1.eq]
    _ = B.adjoint ^ (r - k) * (A * conjOp C B ^ (r - k)) := by noncomm_ring
    _ = B.adjoint ^ (r - k) * (conjOp C B ^ (r - k) * A) := by rw [h2.eq]
    _ = (B.adjoint ^ (r - k) * conjOp C B ^ (r - k)) * A := by noncomm_ring

private noncomputable def phiEnd (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    Module.End ℂ (H →L[ℂ] H) where
  toFun X := T.adjoint * X * conjOp C T
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private lemma phiEnd_pow_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T X : H →L[ℂ] H) :
    ∀ j : ℕ, (phiEnd C T ^ j) X = (T.adjoint ^ j) * X * conjOp C (T ^ j)
  | 0 => by simp [hC.conjOp_one]
  | j + 1 => by
    rw [pow_succ', mul_apply_eq_comp, phiEnd_pow_apply hC T X j]
    simp only [phiEnd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [pow_succ T j, hC.conjOp_mul, pow_succ' T.adjoint j]
    noncomm_ring

private lemma commute_phiEnd_mcDeltaEnd {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hTS : T * S = S * T) :
    Commute (phiEnd C T) (mcDeltaEnd C S) := by
  have hAdj : Commute T.adjoint S.adjoint := commute_adjoint_of_commute hTS
  have hConj : Commute (conjOp C T) (conjOp C S) := commute_conjOp_of_commute hC hTS
  ext X : 1
  simp only [mul_apply_eq_comp, phiEnd, mcDeltaEnd_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_sub, sub_mul]
  congr 1
  calc
    T.adjoint * (S.adjoint * X * conjOp C S) * conjOp C T
        = (T.adjoint * S.adjoint) * X * (conjOp C S * conjOp C T) := by noncomm_ring
    _ = (S.adjoint * T.adjoint) * X * (conjOp C T * conjOp C S) := by rw [hAdj.eq, hConj.eq]
    _ = S.adjoint * (T.adjoint * X * conjOp C T) * conjOp C S := by noncomm_ring

private lemma mcDeltaEnd_mul_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hTS : T * S = S * T) :
    mcDeltaEnd C (T * S) = phiEnd C T ∘ₗ mcDeltaEnd C S + mcDeltaEnd C T := by
  have hConj : Commute (conjOp C T) (conjOp C S) := commute_conjOp_of_commute hC hTS
  have hadj_mul : (T * S).adjoint = T.adjoint * S.adjoint := by
    rw [← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint,
      (commute_adjoint_of_commute hTS).symm.eq]
  ext X : 1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, phiEnd, mcDeltaEnd_apply,
    LinearMap.coe_mk, AddHom.coe_mk, hC.conjOp_mul, hadj_mul]
  rw [hConj.eq]
  noncomm_ring

private lemma mcDeltaEnd_pow_apply_of_commute {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S Y : H →L[ℂ] H} (hYS_adj : Commute Y S.adjoint) (hYS_conj : Commute Y (conjOp C S)) :
    ∀ j : ℕ, (mcDeltaEnd C S ^ j) Y = Y * mcIsometryOp j C S
  | 0 => by simp [mcIsometryOp_zero hC]
  | j + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mcDeltaEnd_pow_apply_of_commute hC hYS_adj hYS_conj j,
      mcDeltaEnd_apply, mcIsometryOp_succ hC]
    calc
      S.adjoint * (Y * mcIsometryOp j C S) * conjOp C S - Y * mcIsometryOp j C S
          = (S.adjoint * Y) * mcIsometryOp j C S * conjOp C S - Y * mcIsometryOp j C S := by
            noncomm_ring
      _ = (Y * S.adjoint) * mcIsometryOp j C S * conjOp C S - Y * mcIsometryOp j C S := by
            rw [hYS_adj.symm.eq]
      _ = Y * (S.adjoint * mcIsometryOp j C S * conjOp C S - mcIsometryOp j C S) := by
            noncomm_ring

/-- Product expansion of $\Lambda_r(T S)$ for commuting operators `T` and `S` satisfying
$S^*(CTC) = (CTC)S^*$ (`main.tex`, line 362; generalizing from doubly commuting operators). -/
theorem mcIsometryOp_mul {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hTS : T * S = S * T)
    (hS_adj_CT : S.adjoint * conjOp C T = conjOp C T * S.adjoint) (r : ℕ) :
    mcIsometryOp r C (T * S) =
      ∑ j ∈ Finset.range (r + 1),
        r.choose j •
          ((T.adjoint ^ j) * mcIsometryOp (r - j) C T * conjOp C (T ^ j) * mcIsometryOp j C S) := by
  have hT_adj_S_adj : Commute T.adjoint S.adjoint := commute_adjoint_of_commute hTS
  have hT_adj_CS : Commute T.adjoint (conjOp C S) :=
    commute_adjoint_conjOp_of_commute hC hS_adj_CT
  have hCT_S_adj : Commute (conjOp C T) S.adjoint := hS_adj_CT.symm
  have hCT_CS : Commute (conjOp C T) (conjOp C S) := commute_conjOp_of_commute hC hTS
  have hpm : Commute (phiEnd C T) (mcDeltaEnd C S) := commute_phiEnd_mcDeltaEnd hC hTS
  have hdelta_eq : mcDeltaEnd C T = phiEnd C T - 1 := by
    ext X : 1
    simp [phiEnd, mcDeltaEnd_apply]
  have hcomm_ends : Commute (phiEnd C T * mcDeltaEnd C S) (mcDeltaEnd C T) := by
    rw [hdelta_eq]
    exact (Commute.sub_right (Commute.refl _) (Commute.one_right _)).mul_left
      (hpm.symm.sub_right (Commute.one_right _))
  rw [← mcIsometryOp_eq_mcDeltaEnd_pow hC, mcDeltaEnd_mul_eq hC hTS, ← Module.End.mul_eq_comp,
    hcomm_ends.add_pow r, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul]
  congr 1
  rw [mul_apply_eq_comp, mcIsometryOp_eq_mcDeltaEnd_pow hC, hpm.mul_pow j, mul_apply_eq_comp]
  have hS_adj_Y : Commute (mcIsometryOp (r - j) C T) S.adjoint :=
    (commute_mcIsometryOp_of_commute hC hT_adj_S_adj.symm hCT_S_adj.symm (r - j)).symm
  have hCS_Y : Commute (mcIsometryOp (r - j) C T) (conjOp C S) :=
    (commute_mcIsometryOp_of_commute hC hT_adj_CS.symm hCT_CS.symm (r - j)).symm
  rw [mcDeltaEnd_pow_apply_of_commute hC hS_adj_Y hCS_Y j, phiEnd_pow_apply hC]
  have hCTj_S : Commute (conjOp C (T ^ j)) (mcIsometryOp j C S) := by
    rw [hC.conjOp_pow]
    exact (commute_mcIsometryOp_of_commute hC hCT_S_adj hCT_CS j).pow_left j
  calc
    (T.adjoint ^ j) * (mcIsometryOp (r - j) C T * mcIsometryOp j C S) * conjOp C (T ^ j)
        = (T.adjoint ^ j) * mcIsometryOp (r - j) C T *
            (mcIsometryOp j C S * conjOp C (T ^ j)) := by noncomm_ring
    _ = (T.adjoint ^ j) * mcIsometryOp (r - j) C T *
          (conjOp C (T ^ j) * mcIsometryOp j C S) := by rw [hCTj_S.symm.eq]
    _ = (T.adjoint ^ j) * mcIsometryOp (r - j) C T * conjOp C (T ^ j) *
          mcIsometryOp j C S := by noncomm_ring

private lemma quasi_mcIsometry_mul_core {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hTS : T * S = S * T) (hTS_adj : T * S.adjoint = S.adjoint * T)
    (hTCT : T * conjOp C T = conjOp C T * T) (hTCS : T * conjOp C S = conjOp C S * T)
    (hS_adj_CT : S.adjoint * conjOp C T = conjOp C T * S.adjoint)
    {n₁ n₂ k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hT_all : ∀ i : ℕ, k ≤ i → (T.adjoint ^ n₁) * mcIsometryOp i C T * (T ^ n₁) = 0)
    (hS_all : ∀ j : ℕ, m ≤ j → (S.adjoint ^ n₂) * mcIsometryOp j C S * (S ^ n₂) = 0) :
    IsNQuasiMCIsometry (max n₁ n₂) (k + m - 1) C (T * S) := by
  have hord : k + m - 1 = (k - 1) + (m - 1) + 1 := by
    calc
      k + m - 1 = k + (m - 1) := Nat.add_sub_assoc hm k
      _ = (k - 1 + 1) + (m - 1) := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) + (m - 1) + 1 := Nat.add_right_comm (k - 1) 1 (m - 1)
  rw [hord, isNQuasiMCIsometry_iff]
  set n' := max n₁ n₂
  have hn1 : n₁ ≤ n' := le_max_left n₁ n₂
  have hn2 : n₂ ≤ n' := le_max_right n₁ n₂
  have hT_all' : ∀ i : ℕ, k ≤ i → (T.adjoint ^ n') * mcIsometryOp i C T * (T ^ n') = 0 := by
    intro i hi
    have h0 := isNQuasiMCIsometry_iff.mpr (hT_all i hi)
    exact isNQuasiMCIsometry_iff.mp (h0.mono_quasi hn1)
  have hS_all' : ∀ j : ℕ, m ≤ j → (S.adjoint ^ n') * mcIsometryOp j C S * (S ^ n') = 0 := by
    intro j hj
    have h0 := isNQuasiMCIsometry_iff.mpr (hS_all j hj)
    exact isNQuasiMCIsometry_iff.mp (h0.mono_quasi hn2)
  have hTS_pow : (T * S) ^ n' = T ^ n' * S ^ n' := (show Commute T S from hTS).mul_pow n'
  have hT_adj_S_adj : Commute T.adjoint S.adjoint := commute_adjoint_of_commute hTS
  have hTS_adj_pow : (T * S).adjoint ^ n' = T.adjoint ^ n' * S.adjoint ^ n' := by
    rw [← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint, hT_adj_S_adj.symm.eq]
    exact hT_adj_S_adj.mul_pow n'
  have hT_S_adj : Commute T S.adjoint := hTS_adj
  have hT_CS : Commute T (conjOp C S) := hTCS
  have hS_adj_CT : Commute S.adjoint (conjOp C T) := hS_adj_CT
  rw [hTS_adj_pow, hTS_pow, mcIsometryOp_mul hC hTS hS_adj_CT,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ (k - 1) + (m - 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_smul_comm, smul_mul_assoc]
  suffices hterm :
      (T.adjoint ^ n' * S.adjoint ^ n') *
        ((T.adjoint ^ j) * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
          conjOp C (T ^ j) * mcIsometryOp j C S) *
        (T ^ n' * S ^ n') = 0 by
    rw [hterm, smul_zero]
  by_cases hjm : m ≤ j
  · have hS0 := hS_all' j hjm
    have hS_adj_Y :
        Commute (S.adjoint ^ n') (mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T) :=
      (commute_mcIsometryOp_of_commute hC hT_adj_S_adj.symm hS_adj_CT
        ((k - 1) + (m - 1) + 1 - j)).pow_left n'
    have hS_adj_CTj : Commute (S.adjoint ^ n') (conjOp C (T ^ j)) := by
      rw [hC.conjOp_pow]
      exact (hS_adj_CT.pow_left n').pow_right j
    have hS_adj_Tj : Commute (S.adjoint ^ n') (T.adjoint ^ j) :=
      (hT_adj_S_adj.symm.pow_left n').pow_right j
    calc
      (T.adjoint ^ n' * S.adjoint ^ n') *
          ((T.adjoint ^ j) * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
            conjOp C (T ^ j) * mcIsometryOp j C S) *
          (T ^ n' * S ^ n')
          = T.adjoint ^ n' * (S.adjoint ^ n' * T.adjoint ^ j) *
              mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T * conjOp C (T ^ j) *
              mcIsometryOp j C S * (T ^ n' * S ^ n') := by noncomm_ring
      _ = T.adjoint ^ n' * T.adjoint ^ j *
            (S.adjoint ^ n' * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T) *
            conjOp C (T ^ j) * mcIsometryOp j C S * (T ^ n' * S ^ n') := by
          rw [hS_adj_Tj.eq]
          noncomm_ring
      _ = T.adjoint ^ n' * T.adjoint ^ j * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
            (S.adjoint ^ n' * conjOp C (T ^ j)) * mcIsometryOp j C S * (T ^ n' * S ^ n') := by
          rw [hS_adj_Y.eq]
          noncomm_ring
      _ = T.adjoint ^ n' * T.adjoint ^ j * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
            conjOp C (T ^ j) * ((S.adjoint ^ n' * mcIsometryOp j C S * S ^ n') * T ^ n') := by
          rw [hS_adj_CTj.eq, ((show Commute T S from hTS).pow_left n' |>.pow_right n').eq]
          noncomm_ring
      _ = 0 := by rw [hS0, zero_mul, mul_zero]
  · have hki : k ≤ (k - 1) + (m - 1) + 1 - j := by omega
    have hT0 := hT_all' ((k - 1) + (m - 1) + 1 - j) hki
    have hT_CTj : Commute (T ^ n') (conjOp C (T ^ j)) := by
      rw [hC.conjOp_pow]
      exact ((show Commute T (conjOp C T) from hTCT).pow_left n').pow_right j
    have hT_S : Commute (T ^ n') (mcIsometryOp j C S) :=
      (commute_mcIsometryOp_of_commute hC hT_S_adj hT_CS j).pow_left n'
    have hT_adj_S_adj' : Commute (T.adjoint ^ n') (S.adjoint ^ n') :=
      (hT_adj_S_adj.pow_left n').pow_right n'
    have hT_adj_Tj : Commute (T.adjoint ^ n') (T.adjoint ^ j) :=
      (Commute.refl T.adjoint |>.pow_left n').pow_right j
    calc
      (T.adjoint ^ n' * S.adjoint ^ n') *
          ((T.adjoint ^ j) * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
            conjOp C (T ^ j) * mcIsometryOp j C S) *
          (T ^ n' * S ^ n')
          = (S.adjoint ^ n' * (T.adjoint ^ n' * T.adjoint ^ j)) *
              mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
              (conjOp C (T ^ j) * (mcIsometryOp j C S * T ^ n')) * S ^ n' := by
            rw [hT_adj_S_adj'.eq]
            noncomm_ring
      _ = S.adjoint ^ n' * T.adjoint ^ j * T.adjoint ^ n' *
            mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T *
            (conjOp C (T ^ j) * T ^ n') * mcIsometryOp j C S * S ^ n' := by
          rw [hT_adj_Tj.eq, hT_S.symm.eq]
          noncomm_ring
      _ = S.adjoint ^ n' * T.adjoint ^ j *
            (T.adjoint ^ n' * mcIsometryOp ((k - 1) + (m - 1) + 1 - j) C T * T ^ n') *
            conjOp C (T ^ j) * mcIsometryOp j C S * S ^ n' := by
          rw [hT_CTj.symm.eq]
          noncomm_ring
      _ = 0 := by rw [hT0, mul_zero, zero_mul, zero_mul, zero_mul]

/-- Product of doubly commuting $n$-quasi-$(m, C)$-isometries when $C = C_1 \oplus C_2$ on
$\overline{\mathcal{R}(S^{n_2})} \oplus \mathcal{N}(S^{*n_2})$ (`main.tex`, Theorem 2.12,
lines 353–372). -/
theorem theorem2_5 {n₁ n₂ k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (T S : H →L[ℂ] H)
    {C₁ : rangeClosure n₂ S ≃ₗᵢ⋆[ℂ] rangeClosure n₂ S} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n₂ S)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n₂ S)ᗮ}
    (hC₂ : InnerProductSpace.IsConjugation C₂)
    (hTS : T * S = S * T) (hTS_adj : T * S.adjoint = S.adjoint * T)
    (hTCT :
      T * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T * T)
    (hTCS :
      T * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) S =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) S * T)
    (hS_adj_CT :
      S.adjoint * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T * S.adjoint)
    (hT : IsNQuasiMCIsometry n₁ k (rangeClosureSplitConj n₂ S C₁ C₂) T)
    (hS : IsNQuasiMCIsometry n₂ m (rangeClosureSplitConj n₂ S C₁ C₂) S) :
    IsNQuasiMCIsometry (max n₁ n₂) (k + m - 1) (rangeClosureSplitConj n₂ S C₁ C₂) (T * S) := by
  have hC : InnerProductSpace.IsConjugation (rangeClosureSplitConj n₂ S C₁ C₂) :=
    isConjugation_rangeClosureSplitConj n₂ S hC₁ hC₂
  refine quasi_mcIsometry_mul_core hC hTS hTS_adj hTCT hTCS hS_adj_CT hk hm ?_ ?_
  · intro i hi
    exact isNQuasiMCIsometry_iff.mp (lemma2_1 hi hC hT hTCT)
  · intro j hj
    exact isNQuasiMCIsometry_iff.mp (proposition2_1 hj le_rfl S hC₁ hS)

/-- Product of `T` with any positive power `S ^ q` (`1 ≤ q`) under the hypotheses of Theorem 2.12
(`main.tex`, Corollary 2.13, lines 375–380). -/
theorem corollary2_3 {n₁ n₂ k m q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (T S : H →L[ℂ] H)
    {C₁ : rangeClosure n₂ S ≃ₗᵢ⋆[ℂ] rangeClosure n₂ S} (hC₁ : InnerProductSpace.IsConjugation C₁)
    {C₂ : (rangeClosure n₂ S)ᗮ ≃ₗᵢ⋆[ℂ] (rangeClosure n₂ S)ᗮ}
    (hC₂ : InnerProductSpace.IsConjugation C₂)
    (hTS : T * S = S * T) (hTS_adj : T * S.adjoint = S.adjoint * T)
    (hTCS :
      T * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) S =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) S * T)
    (hTCT :
      T * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T * T)
    (hS_adj_CT :
      S.adjoint * conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T =
        conjOp (rangeClosureSplitConj n₂ S C₁ C₂) T * S.adjoint)
    (hT : IsNQuasiMCIsometry n₁ k (rangeClosureSplitConj n₂ S C₁ C₂) T)
    (hS : IsNQuasiMCIsometry n₂ m (rangeClosureSplitConj n₂ S C₁ C₂) S) :
    IsNQuasiMCIsometry (max n₁ n₂) (k + m - 1)
      (rangeClosureSplitConj n₂ S C₁ C₂) (T * S ^ q) := by
  let C := rangeClosureSplitConj n₂ S C₁ C₂
  have hC : InnerProductSpace.IsConjugation C :=
    isConjugation_rangeClosureSplitConj n₂ S hC₁ hC₂
  have hTSq : T * S ^ q = S ^ q * T := (Commute.pow_right hTS q).eq
  have hTSq_adj : T * (S ^ q).adjoint = (S ^ q).adjoint * T := by
    rw [adjoint_pow_eq]
    exact (Commute.pow_right hTS_adj q).eq
  have hTCSq : T * conjOp C (S ^ q) = conjOp C (S ^ q) * T := by
    rw [hC.conjOp_pow]
    exact (Commute.pow_right hTCS q).eq
  have hSq_adj_CT : (S ^ q).adjoint * conjOp C T = conjOp C T * (S ^ q).adjoint := by
    rw [adjoint_pow_eq]
    exact (Commute.pow_left hS_adj_CT q).eq
  have hS₁ : IsMCIsometry m C₁ (restrictRangeClosure n₂ S) :=
    (theorem2_1_block_iff n₂ m S).mp hS
  have hS₁q : IsMCIsometry m C₁ ((restrictRangeClosure n₂ S) ^ q) :=
    IsMCIsometry.pow hC₁ hS₁
  have hSq_all : ∀ j : ℕ, m ≤ j →
      ((S ^ q).adjoint ^ n₂) * mcIsometryOp j C (S ^ q) * ((S ^ q) ^ n₂) = 0 := by
    intro j hj
    have hS₁qj : IsMCIsometry j C₁ ((restrictRangeClosure n₂ S) ^ q) :=
      IsMCIsometry.mono hC₁ hS₁q hj
    let S₁ := restrictRangeClosure n₂ S
    let S₂ := S.subspaceBlock12 (rangeClosure n₂ S)
    let S₃ := S.subspaceBlock22 (rangeClosure n₂ S)
    let S₂q := ∑ i ∈ Finset.range q, (S₁ ^ i) ∘L S₂ ∘L (S₃ ^ (q - 1 - i))
    have hS₃q : (S₃ ^ q) ^ n₂ = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, subspaceBlock22_rangeClosure_pow_eq_zero,
        zero_pow (by omega)]
    let U := (rangeClosure n₂ S).orthogonalDecomposition
    let C_prod := InnerProductSpace.prodConjEquiv C₁ C₂
    have hC_trans : InnerProductSpace.conjConjugation U C = C_prod :=
      conjConjugation_orthogonalDecomposition_rangeClosureSplitConj n₂ S C₁ C₂
    have hSq_block :
        IsNQuasiMCIsometry n₂ j C_prod
          (ContinuousLinearMap.blockOp (S₁ ^ q) S₂q 0 (S₃ ^ q)) := by
      let Bq := ContinuousLinearMap.blockOp (S₁ ^ q) S₂q 0 (S₃ ^ q)
      rw [isNQuasiMCIsometry_iff]
      let Bq_n : (rangeClosure n₂ S)ᗮ →L[ℂ] rangeClosure n₂ S :=
        ∑ r ∈ Finset.range n₂, ((S₁ ^ q) ^ r) ∘L S₂q ∘L ((S₃ ^ q) ^ (n₂ - 1 - r))
      have hBqn : Bq ^ n₂ = ContinuousLinearMap.blockOp ((S₁ ^ q) ^ n₂) Bq_n 0 0 := by
        simpa [Bq, Bq_n, hS₃q] using
          blockOp_upperTriang_pow (S₁ ^ q) S₂q (S₃ ^ q) n₂
      have hBqn_adj : Bq.adjoint ^ n₂ =
          ContinuousLinearMap.blockOp (((S₁ ^ q).adjoint) ^ n₂) 0 Bq_n.adjoint 0 := by
        rw [← adjoint_pow_eq, hBqn, adjoint_blockOp]
        simp [adjoint_pow_eq]
      let D := mcIsometryOp j C_prod Bq
      have hD11 : D.blockEntry11 = 0 := by
        have hblock11 : D.blockEntry11 = mcIsometryOp j C₁ (S₁ ^ q) := by
          refine ContinuousLinearMap.ext fun x₁ ↦ ?_
          change (mcIsometryOp j (InnerProductSpace.prodConjEquiv C₁ C₂) Bq
            (WithLp.toLp 2 (x₁, 0))).fst = mcIsometryOp j C₁ (S₁ ^ q) x₁
          rw [mcIsometryOp_def, mcIsometryOp_def, sum_apply, sum_apply]
          change (WithLp.ofLp (∑ r ∈ Finset.range (j + 1),
            (((-1 : ℤ) ^ r * (j.choose r : ℤ)) •
              (Bq.adjoint ^ (j - r) *
                conjOp (InnerProductSpace.prodConjEquiv C₁ C₂) (Bq ^ (j - r))))
              (WithLp.toLp 2 (x₁, 0)))).1 = _
          rw [WithLp.ofLp_sum, Prod.fst_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_apply, smul_apply, WithLp.ofLp_smul]
          have hpow := blockOp_upperTriang_pow (S₁ ^ q) S₂q (S₃ ^ q) (j - r)
          rw [mul_apply_eq_comp, ← adjoint_pow_eq, hpow, adjoint_blockOp, blockOp_apply]
          simp [conjOp_apply, adjoint_pow_eq]
        rw [hblock11]
        exact isMCIsometry_iff.mp hS₁qj
      change Bq.adjoint ^ n₂ * D * Bq ^ n₂ = 0
      rw [hBqn_adj, hBqn, ← blockOp_blockEntries D, blockOp_mul_blockOp, blockOp_mul_blockOp,
        ← blockOp_zero, blockOp_eq_iff]
      simp [hD11]
    have hconj_pow :
        unitaryConj U (S ^ q) = ContinuousLinearMap.blockOp (S₁ ^ q) S₂q 0 (S₃ ^ q) := by
      have hpow1 : unitaryConj U (S ^ q) = (unitaryConj U S) ^ q :=
        map_pow U.conjStarAlgEquiv S q
      rw [hpow1, unitaryConj_rangeClosure_eq_blockOp, blockOp_upperTriang_pow]
    have hfin : IsNQuasiMCIsometry n₂ j C (S ^ q) := by
      rw [← isNQuasiMCIsometry_conjConjugation_iff U C, hC_trans, hconj_pow]
      exact hSq_block
    exact isNQuasiMCIsometry_iff.mp hfin
  refine quasi_mcIsometry_mul_core hC hTSq hTSq_adj hTCT hTCSq hSq_adj_CT hk hm ?_ hSq_all
  intro i hi
  exact isNQuasiMCIsometry_iff.mp (lemma2_1 hi hC hT hTCT)

/-- Product of doubly commuting $n$-quasi-$(m, C)$-isometries for an arbitrary conjugation `C`
when both `T` and `S` commute with their $C$-conjugates (`main.tex`, Proposition 2.14,
lines 382–390). -/
theorem proposition2_5 {n₁ n₂ k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : InnerProductSpace.IsConjugation C) {T S : H →L[ℂ] H}
    (hTS : T * S = S * T) (hTS_adj : T * S.adjoint = S.adjoint * T)
    (hTCS : T * conjOp C S = conjOp C S * T) (hTCT : T * conjOp C T = conjOp C T * T)
    (hS_adj_CT : S.adjoint * conjOp C T = conjOp C T * S.adjoint)
    (hSCS : S * conjOp C S = conjOp C S * S)
    (hT : IsNQuasiMCIsometry n₁ k C T) (hS : IsNQuasiMCIsometry n₂ m C S) :
    IsNQuasiMCIsometry (max n₁ n₂) (k + m - 1) C (T * S) := by
  refine quasi_mcIsometry_mul_core hC hTS hTS_adj hTCT hTCS hS_adj_CT hk hm ?_ ?_
  · intro i hi
    exact isNQuasiMCIsometry_iff.mp (lemma2_1 hi hC hT hTCT)
  · intro j hj
    exact isNQuasiMCIsometry_iff.mp (lemma2_1 hj hC hS hSCS)

end ProductCalculus

/-! ### 2. Completed Hilbert Tensor Products (Lemma 2.15 and Theorem 2.16) -/

section HilbertTensorProduct

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private lemma mapL_pow (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    ∀ k : ℕ, HilbertTensor.mapL (T ^ k) (S ^ k) = HilbertTensor.mapL T S ^ k
  | 0 => HilbertTensor.mapL_one_one
  | k + 1 => by
    conv_lhs => rw [pow_succ', pow_succ']
    rw [HilbertTensor.mapL_mul, mapL_pow T S k, ← pow_succ']

private noncomputable def algTensorConjEquiv (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) :
    (H ⊗[ℂ] K) ≃ₗ⋆[ℂ] (H ⊗[ℂ] K) :=
  TensorProduct.congr C.toLinearEquiv D.toLinearEquiv

private lemma algTensorConjEquiv_tmul (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) (x : H) (y : K) :
    algTensorConjEquiv C D (x ⊗ₜ[ℂ] y) = C x ⊗ₜ[ℂ] D y :=
  TensorProduct.congr_tmul C.toLinearEquiv D.toLinearEquiv x y

private lemma inner_algTensorConjEquiv (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K)
    (u v : H ⊗[ℂ] K) :
    ⟪algTensorConjEquiv C D u, algTensorConjEquiv C D v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | tmul x' y' =>
      simp only [algTensorConjEquiv_tmul, TensorProduct.inner_tmul,
        inner_conjLinearIsometryEquiv, map_mul, inner_conj_symm]
    | add v₁ v₂ ih1 ih2 =>
      simp only [map_add, inner_add_right, ih1, ih2]
  | add u₁ u₂ ih1 ih2 =>
    simp only [map_add, inner_add_left, ih1, ih2]

private lemma norm_algTensorConjEquiv (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) (u : H ⊗[ℂ] K) :
    ‖algTensorConjEquiv C D u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, inner_algTensorConjEquiv,
    inner_conj_symm]

/-- Tensor-product antiunitary equivalence $C \overline{\otimes} D$ on the completed Hilbert
tensor product `HilbertTensor ℂ H K` (Chō–Lee–Motoyoshi [CLH], Lemma 4.5, `main.tex`,
line 402). -/
noncomputable def hilbertTensorConj (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) :
    HilbertTensor ℂ H K ≃ₗᵢ⋆[ℂ] HilbertTensor ℂ H K :=
  (algTensorConjEquiv C D).extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.denseRange_coe
    fun u ↦ by
      simp [UniformSpace.Completion.norm_coe, norm_algTensorConjEquiv]

private lemma hilbertTensorConj_apply_coe (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) (u : H ⊗[ℂ] K) :
    hilbertTensorConj C D (u : HilbertTensor ℂ H K) =
      ((algTensorConjEquiv C D u : H ⊗[ℂ] K) : HilbertTensor ℂ H K) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u

/-- Action of `hilbertTensorConj C D` on completed pure tensors `HilbertTensor.tmul ℂ x y`. -/
@[simp]
theorem hilbertTensorConj_apply_tmul (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K) (x : H) (y : K) :
    hilbertTensorConj C D (HilbertTensor.tmul ℂ x y) = HilbertTensor.tmul ℂ (C x) (D y) := by
  rw [HilbertTensor.tmul_def, HilbertTensor.tmul_def, hilbertTensorConj_apply_coe,
    algTensorConjEquiv_tmul]

/-- If `C` and `D` are conjugations, then `hilbertTensorConj C D` is a conjugation on
`HilbertTensor ℂ H K` (Chō–Lee–Motoyoshi [CLH], Lemma 4.5, `main.tex`, line 402). -/
theorem isConjugation_hilbertTensorConj {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {D : K ≃ₗᵢ⋆[ℂ] K} (hD : InnerProductSpace.IsConjugation D) :
    InnerProductSpace.IsConjugation (hilbertTensorConj C D) := by
  intro z
  have hcont : Continuous fun w : HilbertTensor ℂ H K ↦
      hilbertTensorConj C D (hilbertTensorConj C D w) :=
    (hilbertTensorConj C D).continuous.comp (hilbertTensorConj C D).continuous
  refine congrFun (UniformSpace.Completion.denseRange_coe.equalizer hcont continuous_id ?_) z
  ext u
  simp only [Function.comp_apply, id_eq, hilbertTensorConj_apply_coe]
  congr 1
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [algTensorConjEquiv_tmul, hC.apply_apply, hD.apply_apply]
  | add u₁ u₂ ih1 ih2 => simp [map_add, ih1, ih2]

/-- Operator conjugation of `HilbertTensor.mapL T S` by `hilbertTensorConj C D`:
`(C ⊗ D) (T ⊗ S) (C ⊗ D) = (C T C) ⊗ (D S D)`. -/
theorem conjOp_hilbertTensor_mapL (C : H ≃ₗᵢ⋆[ℂ] H) (D : K ≃ₗᵢ⋆[ℂ] K)
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    conjOp (hilbertTensorConj C D) (HilbertTensor.mapL T S) =
      HilbertTensor.mapL (conjOp C T) (conjOp D S) := by
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  simp [conjOp_apply]

private lemma mcIsometryOp_hilbertTensor_left [CompleteSpace H] [CompleteSpace K]
    (C : H ≃ₗᵢ⋆[ℂ] H) {D : K ≃ₗᵢ⋆[ℂ] K} (hD : InnerProductSpace.IsConjugation D)
    (m : ℕ) (T : H →L[ℂ] H) :
    mcIsometryOp m (hilbertTensorConj C D) (HilbertTensor.mapL T (1 : K →L[ℂ] K)) =
      HilbertTensor.mapL (mcIsometryOp m C T) (1 : K →L[ℂ] K) := by
  rw [mcIsometryOp_def, mcIsometryOp_def]
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  rw [HilbertTensor.mapL_tmul, sum_apply, sum_apply, one_apply_eq_self]
  conv_rhs => rw [HilbertTensor.tmul_def, TensorProduct.sum_tmul]
  let emb : (H ⊗[ℂ] K) →ₗ[ℂ] HilbertTensor ℂ H K :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
  change (∑ k ∈ Finset.range (m + 1), _) =
    emb (∑ k ∈ Finset.range (m + 1),
      ((((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
        (T.adjoint ^ (m - k) * conjOp C (T ^ (m - k)))) x) ⊗ₜ[ℂ] y)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply]
  conv_rhs =>
    rw [← Int.cast_smul_eq_zsmul ℂ, ← TensorProduct.smul_tmul', map_smul, Int.cast_smul_eq_zsmul]
  congr 1
  dsimp only [emb]
  change _ = ((_ ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor ℂ H K)
  rw [← HilbertTensor.tmul_def]
  change ((HilbertTensor.mapL T (1 : K →L[ℂ] K)).adjoint ^ (m - k) *
      conjOp (hilbertTensorConj C D)
        (HilbertTensor.mapL T (1 : K →L[ℂ] K) ^ (m - k))) (HilbertTensor.tmul ℂ x y) =
    HilbertTensor.tmul ℂ ((T.adjoint ^ (m - k) * conjOp C (T ^ (m - k))) x) y
  rw [← mapL_pow, HilbertTensor.adjoint_mapL, ← mapL_pow, conjOp_hilbertTensor_mapL C D,
    ← HilbertTensor.mapL_mul, HilbertTensor.mapL_tmul]
  simp [ContinuousLinearMap.adjoint_one, one_pow, hD.conjOp_one]

private lemma mcIsometryOp_hilbertTensor_right [CompleteSpace H] [CompleteSpace K]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C) (D : K ≃ₗᵢ⋆[ℂ] K)
    (m : ℕ) (S : K →L[ℂ] K) :
    mcIsometryOp m (hilbertTensorConj C D) (HilbertTensor.mapL (1 : H →L[ℂ] H) S) =
      HilbertTensor.mapL (1 : H →L[ℂ] H) (mcIsometryOp m D S) := by
  rw [mcIsometryOp_def, mcIsometryOp_def]
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  rw [HilbertTensor.mapL_tmul, sum_apply, sum_apply, one_apply_eq_self]
  conv_rhs => rw [HilbertTensor.tmul_def, TensorProduct.tmul_sum]
  let emb : (H ⊗[ℂ] K) →ₗ[ℂ] HilbertTensor ℂ H K :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
  change (∑ k ∈ Finset.range (m + 1), _) =
    emb (∑ k ∈ Finset.range (m + 1),
      x ⊗ₜ[ℂ]
        ((((-1 : ℤ) ^ k * (m.choose k : ℤ)) •
          (S.adjoint ^ (m - k) * conjOp D (S ^ (m - k)))) y))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply]
  conv_rhs =>
    rw [← Int.cast_smul_eq_zsmul ℂ, TensorProduct.tmul_smul, map_smul, Int.cast_smul_eq_zsmul]
  congr 1
  dsimp only [emb]
  change _ = ((x ⊗ₜ[ℂ] _ : H ⊗[ℂ] K) : HilbertTensor ℂ H K)
  rw [← HilbertTensor.tmul_def]
  change ((HilbertTensor.mapL (1 : H →L[ℂ] H) S).adjoint ^ (m - k) *
      conjOp (hilbertTensorConj C D)
        (HilbertTensor.mapL (1 : H →L[ℂ] H) S ^ (m - k))) (HilbertTensor.tmul ℂ x y) =
    HilbertTensor.tmul ℂ x ((S.adjoint ^ (m - k) * conjOp D (S ^ (m - k))) y)
  rw [← mapL_pow, HilbertTensor.adjoint_mapL, ← mapL_pow, conjOp_hilbertTensor_mapL C D,
    ← HilbertTensor.mapL_mul, HilbertTensor.mapL_tmul]
  simp [ContinuousLinearMap.adjoint_one, one_pow, hC.conjOp_one]

private lemma lemma2_3_left_fwd [CompleteSpace H] [CompleteSpace K]
    {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    {D : K ≃ₗᵢ⋆[ℂ] K} (hD : InnerProductSpace.IsConjugation D) {T : H →L[ℂ] H}
    (hT : IsNQuasiMCIsometry n m C T) :
    IsNQuasiMCIsometry n m (hilbertTensorConj C D) (HilbertTensor.mapL T (1 : K →L[ℂ] K)) := by
  rw [isNQuasiMCIsometry_iff] at hT ⊢
  rw [mcIsometryOp_hilbertTensor_left C hD, HilbertTensor.adjoint_mapL, ← mapL_pow, ← mapL_pow,
    ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul]
  simp only [ContinuousLinearMap.adjoint_one, one_pow, one_mul]
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  simp [hT]

private lemma lemma2_3_right_fwd [CompleteSpace H] [CompleteSpace K]
    {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {D : K ≃ₗᵢ⋆[ℂ] K} {S : K →L[ℂ] K} (hS : IsNQuasiMCIsometry n m D S) :
    IsNQuasiMCIsometry n m (hilbertTensorConj C D) (HilbertTensor.mapL (1 : H →L[ℂ] H) S) := by
  rw [isNQuasiMCIsometry_iff] at hS ⊢
  rw [mcIsometryOp_hilbertTensor_right hC D, HilbertTensor.adjoint_mapL, ← mapL_pow, ← mapL_pow,
    ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul]
  simp only [ContinuousLinearMap.adjoint_one, one_pow, one_mul]
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  simp [hS]

/-- `T` is an $n$-quasi-$(m, C)$-isometry if and only if $T \overline{\otimes} I$ is an
$n$-quasi-$(m, C \overline{\otimes} D)$-isometry on nonzero Hilbert spaces (`main.tex`, Lemma 2.15,
lines 404–413; generalizing `C` to an arbitrary antiunitary equivalence). -/
theorem lemma2_3_left [CompleteSpace H] [CompleteSpace K] [Nontrivial K]
    {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H}
    {D : K ≃ₗᵢ⋆[ℂ] K} (hD : InnerProductSpace.IsConjugation D) {T : H →L[ℂ] H} :
    IsNQuasiMCIsometry n m C T ↔
      IsNQuasiMCIsometry n m (hilbertTensorConj C D) (HilbertTensor.mapL T (1 : K →L[ℂ] K)) := by
  constructor
  · exact lemma2_3_left_fwd hD
  · intro hTen
    rw [isNQuasiMCIsometry_iff] at hTen ⊢
    rw [mcIsometryOp_hilbertTensor_left C hD, HilbertTensor.adjoint_mapL, ← mapL_pow, ← mapL_pow,
      ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul] at hTen
    simp only [ContinuousLinearMap.adjoint_one, one_pow, one_mul] at hTen
    ext x
    rw [zero_apply]
    obtain ⟨y, hy⟩ := exists_ne (0 : K)
    have hxy := DFunLike.congr_fun hTen (HilbertTensor.tmul ℂ x y)
    rw [zero_apply, HilbertTensor.mapL_tmul, one_apply_eq_self] at hxy
    have hnorm :
        ‖HilbertTensor.tmul ℂ (((T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n)) x) y‖ = 0 := by
      rw [hxy, norm_zero]
    rw [HilbertTensor.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
    exact hnorm.resolve_right hy

/-- `S` is an $n$-quasi-$(m, D)$-isometry if and only if $I \overline{\otimes} S$ is an
$n$-quasi-$(m, C \overline{\otimes} D)$-isometry on nonzero Hilbert spaces (`main.tex`, Lemma 2.15,
lines 404–413; generalizing `D` to an arbitrary antiunitary equivalence). -/
theorem lemma2_3_right [CompleteSpace H] [CompleteSpace K] [Nontrivial H]
    {n m : ℕ} {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {D : K ≃ₗᵢ⋆[ℂ] K} {S : K →L[ℂ] K} :
    IsNQuasiMCIsometry n m D S ↔
      IsNQuasiMCIsometry n m (hilbertTensorConj C D) (HilbertTensor.mapL (1 : H →L[ℂ] H) S) := by
  constructor
  · exact lemma2_3_right_fwd hC
  · intro hTen
    rw [isNQuasiMCIsometry_iff] at hTen ⊢
    rw [mcIsometryOp_hilbertTensor_right hC D, HilbertTensor.adjoint_mapL, ← mapL_pow, ← mapL_pow,
      ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul] at hTen
    simp only [ContinuousLinearMap.adjoint_one, one_pow, one_mul] at hTen
    ext y
    rw [zero_apply]
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hxy := DFunLike.congr_fun hTen (HilbertTensor.tmul ℂ x y)
    rw [zero_apply, HilbertTensor.mapL_tmul, one_apply_eq_self] at hxy
    have hnorm :
        ‖HilbertTensor.tmul ℂ x (((S.adjoint ^ n) * mcIsometryOp m D S * (S ^ n)) y)‖ = 0 := by
      rw [hxy, norm_zero]
    rw [HilbertTensor.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
    exact hnorm.resolve_left hx

/-- If `T` is an $n_1$-quasi-$(m, C)$-isometry with $T(CTC) = (CTC)T$ and `S` is an
$n_2$-quasi-$(k, D)$-isometry with $S(DSD) = (DSD)S$, then $T \overline{\otimes} S$ is a
$\max(n_1, n_2)$-quasi-$(m + k - 1, C \overline{\otimes} D)$-isometry
(`main.tex`, Theorem 2.16, lines 418–430). -/
theorem theorem2_6 [CompleteSpace H] [CompleteSpace K]
    {n₁ n₂ m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {D : K ≃ₗᵢ⋆[ℂ] K} (hD : InnerProductSpace.IsConjugation D)
    {T : H →L[ℂ] H} {S : K →L[ℂ] K}
    (hTCT : T * conjOp C T = conjOp C T * T) (hSDS : S * conjOp D S = conjOp D S * S)
    (hT : IsNQuasiMCIsometry n₁ m C T) (hS : IsNQuasiMCIsometry n₂ k D S) :
    IsNQuasiMCIsometry (max n₁ n₂) (m + k - 1) (hilbertTensorConj C D)
      (HilbertTensor.mapL T S) := by
  let T' := HilbertTensor.mapL T (1 : K →L[ℂ] K)
  let S' := HilbertTensor.mapL (1 : H →L[ℂ] H) S
  let CD := hilbertTensorConj C D
  have hCD : InnerProductSpace.IsConjugation CD := isConjugation_hilbertTensorConj hC hD
  have hprod : T' * S' = HilbertTensor.mapL T S := by
    rw [← HilbertTensor.mapL_mul, mul_one, one_mul]
  have hTS' : T' * S' = S' * T' := by
    rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, one_mul, mul_one]
  have hTS'_adj : T' * S'.adjoint = S'.adjoint * T' := by
    dsimp only [T', S']
    rw [HilbertTensor.adjoint_mapL, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      ContinuousLinearMap.adjoint_one, mul_one, one_mul, one_mul, mul_one]
  have hT'CS' : T' * conjOp CD S' = conjOp CD S' * T' := by
    dsimp only [T', S', CD]
    rw [conjOp_hilbertTensor_mapL C D, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      hC.conjOp_one, mul_one, one_mul, one_mul, mul_one]
  have hT'CT' : T' * conjOp CD T' = conjOp CD T' * T' := by
    dsimp only [T', CD]
    rw [conjOp_hilbertTensor_mapL C D, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      hD.conjOp_one, mul_one, hTCT]
  have hS'_adj_CT' : S'.adjoint * conjOp CD T' = conjOp CD T' * S'.adjoint := by
    dsimp only [T', S', CD]
    rw [HilbertTensor.adjoint_mapL, conjOp_hilbertTensor_mapL C D, ← HilbertTensor.mapL_mul,
      ← HilbertTensor.mapL_mul, ContinuousLinearMap.adjoint_one, hD.conjOp_one,
      mul_one, one_mul, one_mul, mul_one]
  have hS'CS' : S' * conjOp CD S' = conjOp CD S' * S' := by
    dsimp only [S', CD]
    rw [conjOp_hilbertTensor_mapL C D, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      hC.conjOp_one, mul_one, hSDS]
  have hT' : IsNQuasiMCIsometry n₁ m CD T' := lemma2_3_left_fwd hD hT
  have hS' : IsNQuasiMCIsometry n₂ k CD S' := lemma2_3_right_fwd hC hS
  rw [← hprod]
  exact proposition2_5 hm hk hCD hTS' hTS'_adj hT'CS' hT'CT' hS'_adj_CT' hS'CS' hT' hS'

end HilbertTensorProduct

end Papers.arxiv_1812_05722
