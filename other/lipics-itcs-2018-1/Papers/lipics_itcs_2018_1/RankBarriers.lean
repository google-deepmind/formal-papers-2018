/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Ankit Garg, Rafael
   Oliveira, Avi Wigderson, "Barriers for Rank Methods in Arithmetic Complexity",
   lipics-itcs-2018-1, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2018.1. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2018_1.Defs
public import Papers.lipics_itcs_2018_1.MatrixSpaces
public import Papers.lipics_itcs_2018_1.CoeffSpaces
public import Papers.lipics_itcs_2018_1.SymbolicDecomp
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barriers for Rank Methods in Arithmetic Complexity

This module proves the main results of Efremenko, Garg, Oliveira, and Wigderson (ITCS 2018),
*Barriers for Rank Methods in Arithmetic Complexity*, on standard Lean axioms:

- Section 1.1: Sub-additivity and scale-invariance of `rankMeasure`, the general lower bound
  `μ(f) ≤ c_S(f) * μ(S)` and its ratio form, and the specialization to tensor rank `Matrix.cpRank`.
- Theorem 3 (Section 2): `tensor_rank_upper_bound`, proving `rank(L(f)) ≤ r * 2 ^ d * n ^ (d / 2)`
  whenever `L` maps every rank-1 tensor to a matrix of rank at most `r`.
- Corollary 4 & Theorem 1 (Sections 1.2 & 2): `tensor_rank_barrier_mul`,
  `corollary_4_tensor_rank_barrier`, `theorem_1_tensor_rank_barrier`, and the order-3 bound
  `tensor_rank_barrier_three`.
- Theorem 2 (Section 1.2): `waring_rank_upper_bound`, `waring_rank_barrier_mul`,
  `waring_rank_barrier_ratio`, and `theorem_2_waring_rank_barrier`.
- Non-degenerate unconditional joint-hypothesis witnesses: `tensor_rank_barrier_witness` and
  `waring_rank_barrier_witness`.
-/

public section

namespace Papers.lipics_itcs_2018_1

/-! ### Section 1.1: Abstract Sub-Additive Measure & Rank Method Lower Bounds -/

section SubadditiveBounds

private lemma rank_add_le {m k : ℕ} {F : Type*} [Field F]
    (A B : Matrix (Fin m) (Fin k) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hrange : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hmul : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hmul]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono := Submodule.finrank_mono hrange
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank F (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank F (LinearMap.range A.mulVecLin) +
      Module.finrank F (LinearMap.range B.mulVecLin)
  omega

private lemma rank_smul_eq {m k : ℕ} {F : Type*} [Field F]
    {b : F} (hb : b ≠ 0) (A : Matrix (Fin m) (Fin k) F) :
    (b • A).rank = A.rank := by
  have hrange : LinearMap.range (b • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨b • x, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    · rintro ⟨x, rfl⟩
      refine ⟨b⁻¹ • x, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, hb]
  rw [Matrix.rank, hrange, ← Matrix.rank]

/-- Any linear map `L : V →ₗ[F] Mat_m(F)` induces a sub-additive measure `μ_L(f) = rank(L(f))`
(Section 1.1). -/
theorem isSubadditiveMeasure_rankMeasure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} (L : V →ₗ[F] Matrix (Fin m) (Fin m) F) :
    IsSubadditiveMeasure (rankMeasure L) := by
  rw [isSubadditiveMeasure_iff]
  refine ⟨?_, ?_⟩
  · simp [rankMeasure_apply]
  · intro g h
    simp only [rankMeasure_apply, map_add]
    exact rank_add_le (L g) (L h)

/-- Scale invariance of `rankMeasure` under nonzero scalar multiplication. -/
theorem rankMeasure_smul {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    (L : V →ₗ[F] Matrix (Fin m) (Fin m) F) {b : F} (hb : b ≠ 0) (f : V) :
    rankMeasure L (b • f) = rankMeasure L f := by
  simp only [rankMeasure_apply, map_smul]
  exact rank_smul_eq hb (L f)

/-- Abstract rank-method lower bound (Section 1.1): `μ(f) ≤ c_S(f) * μ(S)` for any sub-additive
measure `μ` bounded on `S`. -/
theorem measure_le_sComplexity_mul_setMeasure {V : Type*} [AddCommMonoid V] {μ : V → ℕ}
    (hμ : IsSubadditiveMeasure μ) {S : Set V} (hbdd : BddAbove (μ '' S)) {f : V}
    (hf : ∃ s, HasSDecomp S f s) :
    μ f ≤ sComplexity S f * setMeasure μ S := by
  obtain ⟨g, hg, hsum⟩ := hasSDecomp_iff.mp (hasSDecomp_sComplexity hf)
  conv_lhs => rw [hsum]
  calc
    μ (∑ i : Fin (sComplexity S f), g i)
        ≤ ∑ i : Fin (sComplexity S f), μ (g i) := hμ.sum_le Finset.univ g
    _ ≤ ∑ _i : Fin (sComplexity S f), setMeasure μ S :=
        Finset.sum_le_sum fun i _ ↦ le_setMeasure hbdd (hg i)
    _ = sComplexity S f * setMeasure μ S := by simp

/-- Real ratio form of the abstract rank-method lower bound (Section 1.1):
`μ(f) / μ(S) ≤ c_S(f)`. -/
theorem div_setMeasure_le_sComplexity {V : Type*} [AddCommMonoid V] {μ : V → ℕ}
    (hμ : IsSubadditiveMeasure μ) {S : Set V} (hbdd : BddAbove (μ '' S)) {f : V}
    (hf : ∃ s, HasSDecomp S f s) :
    (μ f : ℝ) / (setMeasure μ S : ℝ) ≤ (sComplexity S f : ℝ) := by
  by_cases h0 : setMeasure μ S = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < setMeasure μ S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    exact_mod_cast measure_le_sComplexity_mul_setMeasure hμ hbdd hf

/-- Specialization of the rank-method lower bound to tensor CP rank `Matrix.cpRank`. -/
theorem rankMeasure_le_cpRank_mul_setMeasure {F : Type*} [Field F] {m n d : ℕ}
    (L : TensorSpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) (T : TensorSpace F n d) :
    rankMeasure L T ≤ Matrix.cpRank T * setMeasure (rankMeasure L) (rankOneTensors F n d) := by
  obtain ⟨c, u, hT⟩ := Matrix.isCPDecomp_cpRank T
  conv_lhs => rw [hT]
  calc
    rankMeasure L (∑ t : Fin (Matrix.cpRank T), c t • Matrix.outerProd (u t))
        ≤ ∑ t : Fin (Matrix.cpRank T), rankMeasure L (c t • Matrix.outerProd (u t)) :=
          (isSubadditiveMeasure_rankMeasure L).sum_le Finset.univ _
    _ ≤ ∑ _t : Fin (Matrix.cpRank T), setMeasure (rankMeasure L) (rankOneTensors F n d) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hc : c t = 0
        · simp [hc, (isSubadditiveMeasure_rankMeasure L).map_zero]
        · rw [rankMeasure_smul L hc]
          exact le_setMeasure (bddAbove_rankMeasure_image L _) (outerProd_mem_rankOneTensors (u t))
    _ = Matrix.cpRank T * setMeasure (rankMeasure L) (rankOneTensors F n d) := by simp

end SubadditiveBounds

/-! ### Theorem 3, Corollary 4 & Theorem 1: Tensor Rank Barriers -/

section TensorRankBarriers

private noncomputable def tensorIdxExp {n d : ℕ} (α : Fin d → Fin n) : (Fin d × Fin n) →₀ ℕ :=
  ∑ j : Fin d, Finsupp.single (j, α j) 1

private lemma tensorIdxExp_apply {n d : ℕ} (α : Fin d → Fin n) (j : Fin d) (k : Fin n) :
    tensorIdxExp α (j, k) = if α j = k then 1 else 0 := by
  classical
  have hsum : ∀ s : Finset (Fin d),
      (∑ j' ∈ s, (Finsupp.single (j', α j') (1 : ℕ))) (j, k) =
        ∑ j' ∈ s, (Finsupp.single (j', α j') (1 : ℕ)) (j, k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [tensorIdxExp, hsum, Finset.sum_eq_single j]
  · simp [Finsupp.single_apply, eq_comm]
  · intro j' _ hj'
    have hne : (j', α j') ≠ (j, k) := fun h ↦ hj' (Prod.mk.inj h).1
    exact Finsupp.single_eq_of_ne hne.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

private lemma tensorIdxExp_injective {n d : ℕ} :
    Function.Injective (tensorIdxExp (n := n) (d := d)) := by
  intro α β h
  funext j
  have hval := congrArg (fun e : (Fin d × Fin n) →₀ ℕ ↦ e (j, α j)) h
  rw [tensorIdxExp_apply, tensorIdxExp_apply] at hval
  simp only [↓reduceIte] at hval
  by_cases heq : β j = α j
  · exact heq.symm
  · simp [heq] at hval

private lemma isSetMultilinearMonomial_tensorIdxExp {n d : ℕ} (α : Fin d → Fin n) :
    IsSetMultilinearMonomial Finset.univ (tensorIdxExp α) := by
  rw [isSetMultilinearMonomial_iff]
  intro j
  simp only [Finset.mem_univ, ↓reduceIte, tensorIdxExp_apply]
  rw [Finset.sum_eq_single (α j)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (α j)))

private lemma isSetMultilinear_sum {d n : ℕ} {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (S : Finset (Fin d)) (f : ι → MvPolynomial (Fin d × Fin n) R)
    (hf : ∀ i ∈ s, IsSetMultilinear S (f i)) :
    IsSetMultilinear S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isSetMultilinear_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSetMultilinear_monomial {d n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin d)) {e : (Fin d × Fin n) →₀ ℕ} (he : IsSetMultilinearMonomial S e)
    (c : R) :
    IsSetMultilinear S (MvPolynomial.monomial e c) := by
  rw [isSetMultilinear_iff]
  intro e' he'
  have hsub := MvPolynomial.support_monomial_subset he'
  rw [Finset.mem_singleton] at hsub
  rwa [hsub]

private lemma monomial_tensorIdxExp_eq {n d : ℕ} {F : Type*} [CommSemiring F]
    (α : Fin d → Fin n) (c : F) :
    MvPolynomial.monomial (tensorIdxExp α) c =
      MvPolynomial.C c * ∏ j : Fin d, MvPolynomial.X (j, α j) := by
  have hprod :
      (∏ j ∈ (Finset.univ : Finset (Fin d)),
        (MvPolynomial.X (j, α j) : MvPolynomial (Fin d × Fin n) F)) =
        MvPolynomial.monomial (∑ j ∈ Finset.univ, Finsupp.single (j, α j) 1) (1 : F) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod, tensorIdxExp, MvPolynomial.C_mul_monomial, mul_one]

private lemma tensor_eq_sum_single {F : Type*} [CommSemiring F] {n d : ℕ}
    (f : TensorSpace F n d) :
    f = ∑ α : Fin d → Fin n, f α • Pi.single α (1 : F) := by
  classical
  ext β
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    simp [Pi.single_eq_of_ne (Ne.symm hα)]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ β))

private lemma min_pow_compl_le_pow_half (n d : ℕ) (S : Finset (Fin d)) :
    min (n ^ S.card) (n ^ Sᶜ.card) ≤ n ^ (d / 2) := by
  have hsum : S.card + Sᶜ.card = d := by
    simp [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hd0 : d / 2 = 0 := by omega
      rw [hd0, pow_zero]
      have hle : 0 ^ S.card ≤ 1 := by
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · simp [h0]
        · simp [zero_pow hpos.ne']
      exact (min_le_left _ _).trans hle
    · have hhalf : d / 2 ≠ 0 := by omega
      rw [zero_pow hhalf]
      have hge : 1 ≤ S.card ∨ 1 ≤ Sᶜ.card := by omega
      rcases hge with h1 | h2
      · exact (min_le_left _ _).trans (by rw [zero_pow (by omega)])
      · exact (min_le_right _ _).trans (by rw [zero_pow (by omega)])
  · have hmin : S.card ≤ d / 2 ∨ Sᶜ.card ≤ d / 2 := by omega
    rcases hmin with h1 | h2
    · exact (min_le_left _ _).trans (Nat.pow_le_pow_right hn h1)
    · exact (min_le_right _ _).trans (Nat.pow_le_pow_right hn h2)

/-- **Theorem 3** (Section 2): if a linear map `L : Ten_{n,d}(F) →ₗ[F] Mat_m(F)` over an
infinite field `F` maps every rank-1 tensor to a matrix of rank at most `r`, then for every
tensor `f`, `rank(L(f)) ≤ r * 2 ^ d * n ^ (d / 2)`. -/
theorem tensor_rank_upper_bound {F : Type*} [Field F] [Infinite F] {m n d r : ℕ}
    (L : TensorSpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hL : ∀ u : (k : Fin d) → Fin n → F, (L (Matrix.outerProd u)).rank ≤ r)
    (f : TensorSpace F n d) :
    (L f).rank ≤ r * 2 ^ d * n ^ (d / 2) := by
  classical
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F) :=
    Matrix.of fun a b ↦ ∑ α : Fin d → Fin n,
      MvPolynomial.monomial (tensorIdxExp α) (L (Pi.single α 1) a b)
  have hM_sm : ∀ a b, IsSetMultilinear Finset.univ (M a b) := fun a b ↦
    isSetMultilinear_sum Finset.univ Finset.univ _ fun α _ ↦
      isSetMultilinear_monomial Finset.univ (isSetMultilinearMonomial_tensorIdxExp α) _
  have heval : ∀ v : Fin d × Fin n → F,
      evalMatrix v M = L (Matrix.outerProd fun j k ↦ v (j, k)) := by
    intro v
    let u : (k : Fin d) → Fin n → F := fun j k ↦ v (j, k)
    have hLouter : L (Matrix.outerProd u) =
        ∑ α : Fin d → Fin n, (Matrix.outerProd u α) • L (Pi.single α 1) := by
      conv_lhs => rw [tensor_eq_sum_single (Matrix.outerProd u)]
      simp [map_sum, map_smul]
    rw [hLouter]
    ext a b
    simp only [evalMatrix_apply, M, Matrix.of_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [monomial_tensorIdxExp_eq, map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X, Matrix.outerProd_apply, u]
    exact mul_comm _ _
  have hsym : symbolicRank M ≤ r := by
    refine symbolicRank_le_of_forall_eval_rank_le M fun v ↦ ?_
    rw [heval v]
    exact hL (fun j k ↦ v (j, k))
  obtain ⟨S, ft, gt, hft, hgt, hdecomp⟩ :=
    hasSetMultilinearDecomp_iff.mp (hasSetMultilinearDecomp_of_symbolicRank_le M hM_sm hsym)
  have hrank_coeff : matrixSetRank (coeffSpace M : Set (Matrix (Fin m) (Fin m) F)) ≤
      r * 2 ^ d * n ^ (d / 2) := by
    calc
      matrixSetRank (coeffSpace M : Set (Matrix (Fin m) (Fin m) F))
          = matrixSetRank (coeffSpace (∑ t : Fin (r * 2 ^ d),
              Matrix.vecMulVec (ft t) (gt t)) : Set (Matrix (Fin m) (Fin m) F)) := by
            rw [← hdecomp]
      _ ≤ ∑ t : Fin (r * 2 ^ d),
            matrixSetRank (coeffSpace (Matrix.vecMulVec (ft t) (gt t)) :
              Set (Matrix (Fin m) (Fin m) F)) :=
          matrixSetRank_coeffSpace_sum_le Finset.univ _
      _ ≤ ∑ t : Fin (r * 2 ^ d), min (n ^ (S t).card) (n ^ (S t)ᶜ.card) :=
          Finset.sum_le_sum fun t _ ↦
            matrixSetRank_coeffSpace_vecMulVec_setMultilinear_le (S t) (S t)ᶜ (ft t) (gt t)
              (hft t) (hgt t)
      _ ≤ ∑ _t : Fin (r * 2 ^ d), n ^ (d / 2) :=
          Finset.sum_le_sum fun t _ ↦ min_pow_compl_le_pow_half n d (S t)
      _ = r * 2 ^ d * n ^ (d / 2) := by simp
  have hcoeff_single : ∀ α : Fin d → Fin n, L (Pi.single α 1) = coeffMatrix M (tensorIdxExp α) := by
    intro α
    ext a b
    simp only [coeffMatrix_apply, M, Matrix.of_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ
      have hne : tensorIdxExp β ≠ tensorIdxExp α := fun h ↦ hβ (tensorIdxExp_injective h)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α))
  have hLf_eq : L f = ∑ α : Fin d → Fin n, f α • L (Pi.single α 1) := by
    conv_lhs => rw [tensor_eq_sum_single f]
    simp [map_sum, map_smul]
  have hLf_mem : L f ∈ coeffSpace M := by
    rw [hLf_eq]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [hcoeff_single α]
    exact (coeffSpace M).smul_mem _ (coeffMatrix_mem_coeffSpace M (tensorIdxExp α))
  exact (rank_le_matrixSetRank hLf_mem).trans hrank_coeff

/-- Multiplicative form of the tensor-rank barrier (Corollary 4 / Theorem 1):
`μ_L(f) ≤ μ_L(rankOneTensors) * (2 ^ d * n ^ (d / 2))`. -/
theorem tensor_rank_barrier_mul {F : Type*} [Field F] [Infinite F] {m n d : ℕ}
    (L : TensorSpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) (f : TensorSpace F n d) :
    rankMeasure L f ≤
      setMeasure (rankMeasure L) (rankOneTensors F n d) * (2 ^ d * n ^ (d / 2)) := by
  rw [rankMeasure_apply, ← mul_assoc]
  refine tensor_rank_upper_bound L ?_ f
  intro u
  rw [← rankMeasure_apply]
  exact le_setMeasure (bddAbove_rankMeasure_image L _) (outerProd_mem_rankOneTensors u)

/-- Per-tensor ratio form of **Corollary 4**:
`μ_L(f) / μ_L(rankOneTensors) ≤ 2 ^ d * n ^ (d / 2)`. -/
theorem corollary_4_tensor_rank_barrier {F : Type*} [Field F] [Infinite F] {m n d : ℕ}
    (L : TensorSpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) (f : TensorSpace F n d) :
    (rankMeasure L f : ℝ) /
      (setMeasure (rankMeasure L) (rankOneTensors F n d) : ℝ) ≤
      (2 ^ d * n ^ (d / 2) : ℝ) := by
  by_cases hs : setMeasure (rankMeasure L) (rankOneTensors F n d) = 0
  · simp [hs]
  · have hpos : (0 : ℝ) < setMeasure (rankMeasure L) (rankOneTensors F n d) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast tensor_rank_barrier_mul L f

/-- **Theorem 1** (Section 1.2 & Section 2): for every linear map `L : Ten_{n,d}(F) →ₗ[F] Mat_m(F)`
over an infinite field `F`, `μ_L(Ten_{n,d}(F)) / μ_L(rankOneTensors) ≤ 2 ^ d * n ^ (d / 2)`. -/
theorem theorem_1_tensor_rank_barrier {F : Type*} [Field F] [Infinite F] {m n d : ℕ}
    (L : TensorSpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) :
    (setMeasure (rankMeasure L) Set.univ : ℝ) /
      (setMeasure (rankMeasure L) (rankOneTensors F n d) : ℝ) ≤
      (2 ^ d * n ^ (d / 2) : ℝ) := by
  have hmul : setMeasure (rankMeasure L) Set.univ ≤
      setMeasure (rankMeasure L) (rankOneTensors F n d) * (2 ^ d * n ^ (d / 2)) :=
    setMeasure_le fun f _ ↦ tensor_rank_barrier_mul L f
  by_cases hs : setMeasure (rankMeasure L) (rankOneTensors F n d) = 0
  · simp [hs]
  · have hpos : (0 : ℝ) < setMeasure (rankMeasure L) (rankOneTensors F n d) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast hmul

/-- Concrete `d = 3` tensor-rank barrier (Abstract & Section 3):
`μ_L(f) / μ_L(rankOneTensors) ≤ 8 * n`. -/
theorem tensor_rank_barrier_three {F : Type*} [Field F] [Infinite F] {m n : ℕ}
    (L : TensorSpace F n 3 →ₗ[F] Matrix (Fin m) (Fin m) F) (f : TensorSpace F n 3) :
    (rankMeasure L f : ℝ) /
      (setMeasure (rankMeasure L) (rankOneTensors F n 3) : ℝ) ≤ (8 * n : ℝ) := by
  have h := corollary_4_tensor_rank_barrier L f
  norm_num at h
  exact h

end TensorRankBarriers

/-! ### Theorem 2: Waring Rank Barriers -/

section WaringRankBarriers

private noncomputable def phiToInnerMon {n d : ℕ} (φ : Fin d → Fin (n + 1)) : Fin n →₀ ℕ :=
  ∑ k : Fin d, Fin.cases 0 (fun i ↦ Finsupp.single i 1) (φ k)

private lemma degree_phiToInnerMon_le {n d : ℕ} (φ : Fin d → Fin (n + 1)) :
    Finsupp.degree (phiToInnerMon φ) ≤ d := by
  rw [phiToInnerMon, map_sum]
  calc
    ∑ k : Fin d, Finsupp.degree (Fin.cases (0 : Fin n →₀ ℕ) (fun i ↦ Finsupp.single i 1) (φ k))
        ≤ ∑ _k : Fin d, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rcases Fin.eq_zero_or_eq_succ (φ k) with hk0 | ⟨i, hki⟩
          · rw [hk0, Fin.cases_zero]
            simp
          · rw [hki, Fin.cases_succ]
            simp
      _ = d := by simp

private noncomputable def monElem {F : Type*} [CommSemiring F] {n d : ℕ}
    (e : Fin n →₀ ℕ) (he : Finsupp.degree e ≤ d) : PolySpace F n d :=
  ⟨MvPolynomial.monomial e 1, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_monomial_le e 1).trans he⟩

private noncomputable def monElemOfPhi {F : Type*} [CommSemiring F] {n d : ℕ}
    (φ : Fin d → Fin (n + 1)) : PolySpace F n d :=
  monElem (phiToInnerMon φ) (degree_phiToInnerMon_le φ)

private lemma coe_monElemOfPhi {F : Type*} [CommSemiring F] {n d : ℕ}
    (φ : Fin d → Fin (n + 1)) :
    (monElemOfPhi (F := F) φ : MvPolynomial (Fin n) F) =
      ∏ k : Fin d, Fin.cases (1 : MvPolynomial (Fin n) F) MvPolynomial.X (φ k) := by
  change MvPolynomial.monomial (phiToInnerMon φ) (1 : F) = _
  rw [phiToInnerMon]
  have hprod : ∀ s : Finset (Fin d),
      (∏ k ∈ s, Fin.cases (1 : MvPolynomial (Fin n) F) MvPolynomial.X (φ k)) =
        MvPolynomial.monomial
          (∑ k ∈ s, Fin.cases (0 : Fin n →₀ ℕ) (fun i ↦ Finsupp.single i 1) (φ k)) (1 : F) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, ih]
      rcases Fin.eq_zero_or_eq_succ (φ k) with hk0 | ⟨i, hki⟩
      · rw [hk0, Fin.cases_zero, Fin.cases_zero, one_mul, zero_add]
      · rw [hki, Fin.cases_succ, Fin.cases_succ, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]
  exact (hprod Finset.univ).symm

private lemma affinePower_eq_sum_phi {F : Type*} [CommSemiring F] {n d : ℕ}
    (a : Fin (n + 1) → F) :
    affinePower (d := d) a =
      ∑ φ : Fin d → Fin (n + 1), (∏ k : Fin d, a (φ k)) • monElemOfPhi φ := by
  apply Subtype.ext
  rw [coe_affinePower, Submodule.coe_sum]
  have hlin : affineLinearForm a =
      ∑ j : Fin (n + 1),
        MvPolynomial.C (a j) * Fin.cases (1 : MvPolynomial (Fin n) F) MvPolynomial.X j := by
    rw [affineLinearForm_eq, Fin.sum_univ_succ]
    simp
  rw [hlin, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [SetLike.val_smul, coe_monElemOfPhi, Finset.prod_mul_distrib]
  simp only [MvPolynomial.smul_eq_C_mul, map_prod]

private noncomputable def phiToOuterMon {n d : ℕ} (φ : Fin d → Fin (n + 1)) : Fin (n + 1) →₀ ℕ :=
  ∑ k : Fin d, Finsupp.single (φ k) 1

private lemma degree_phiToOuterMon {n d : ℕ} (φ : Fin d → Fin (n + 1)) :
    Finsupp.degree (phiToOuterMon φ) = d := by
  rw [phiToOuterMon, map_sum]
  simp

private lemma isHomogeneous_sum {σ R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    {d : ℕ} (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero σ R d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma monomial_phiToOuterMon_eq {n d : ℕ} {F : Type*} [CommSemiring F]
    (φ : Fin d → Fin (n + 1)) (c : F) :
    MvPolynomial.monomial (phiToOuterMon φ) c =
      MvPolynomial.C c * ∏ k : Fin d, MvPolynomial.X (φ k) := by
  have hprod :
      (∏ k ∈ (Finset.univ : Finset (Fin d)),
        (MvPolynomial.X (φ k) : MvPolynomial (Fin (n + 1)) F)) =
        MvPolynomial.monomial (∑ k ∈ Finset.univ, Finsupp.single (φ k) 1) (1 : F) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod, phiToOuterMon, MvPolynomial.C_mul_monomial, mul_one]

private noncomputable def homogExp {n : ℕ} (d : ℕ) (e : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.single 0 (d - Finsupp.degree e) + e.mapDomain Fin.succ

private lemma phiToOuterMon_apply_succ {n d : ℕ} (φ : Fin d → Fin (n + 1)) (i : Fin n) :
    phiToOuterMon φ i.succ = phiToInnerMon φ i := by
  have hsum_out : ∀ s : Finset (Fin d),
      (∑ k ∈ s, Finsupp.single (φ k) (1 : ℕ)) i.succ =
        ∑ k ∈ s, (Finsupp.single (φ k) (1 : ℕ)) i.succ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
  have hsum_in : ∀ s : Finset (Fin d),
      (∑ k ∈ s,
        Fin.cases (motive := fun _ ↦ Fin n →₀ ℕ) 0 (fun j ↦ Finsupp.single j 1) (φ k)) i =
        ∑ k ∈ s,
          (Fin.cases (motive := fun _ ↦ Fin n →₀ ℕ) 0 (fun j ↦ Finsupp.single j 1) (φ k)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
  rw [phiToOuterMon, phiToInnerMon, hsum_out, hsum_in]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Fin.eq_zero_or_eq_succ (φ k) with hk0 | ⟨j, hkj⟩
  · rw [hk0, Fin.cases_zero, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), Finsupp.zero_apply]
  · rw [hkj, Fin.cases_succ]
    simp [Finsupp.single_apply, Fin.succ_inj]

private lemma mapDomain_succ_apply {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    e.mapDomain Fin.succ i.succ = e i :=
  Finsupp.mapDomain_apply' Set.univ e (Set.subset_univ _) (Fin.succ_injective n).injOn
    (Set.mem_univ i)

private lemma phiToOuterMon_eq_homogExp_iff {n d : ℕ} {e : Fin n →₀ ℕ}
    (he : Finsupp.degree e ≤ d) (φ : Fin d → Fin (n + 1)) :
    phiToOuterMon φ = homogExp d e ↔ phiToInnerMon φ = e := by
  constructor
  · intro h
    ext i
    have hval := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i.succ) h
    rw [phiToOuterMon_apply_succ, homogExp, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), zero_add, mapDomain_succ_apply] at hval
    exact hval
  · intro h
    have hsucc : ∀ i : Fin n, phiToOuterMon φ i.succ = homogExp d e i.succ := by
      intro i
      rw [phiToOuterMon_apply_succ, h, homogExp, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), zero_add, mapDomain_succ_apply]
    have hsum_out : phiToOuterMon φ 0 + ∑ i : Fin n, phiToOuterMon φ i.succ = d := by
      have hdeg := degree_phiToOuterMon φ
      have hsum : Finsupp.degree (phiToOuterMon φ) = ∑ j : Fin (n + 1), phiToOuterMon φ j := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (Finset.subset_univ _) (by simp)
      have hsum_univ : ∑ j : Fin (n + 1), phiToOuterMon φ j =
          phiToOuterMon φ 0 + ∑ i : Fin n, phiToOuterMon φ i.succ := Fin.sum_univ_succ _
      rw [← hsum_univ, ← hsum, hdeg]
    have hsum_hom : homogExp d e 0 + ∑ i : Fin n, homogExp d e i.succ = d := by
      have h0 : homogExp d e 0 = d - Finsupp.degree e := by
        have hmap0 : (e.mapDomain Fin.succ) 0 = 0 := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum]
          exact Finset.sum_eq_zero fun a _ ↦ Finsupp.single_eq_of_ne (Fin.succ_ne_zero a).symm
        rw [homogExp, Finsupp.add_apply, Finsupp.single_eq_same, hmap0, add_zero]
      have hs : ∑ i : Fin n, homogExp d e i.succ = Finsupp.degree e := by
        calc
          ∑ i : Fin n, homogExp d e i.succ
              = ∑ i : Fin n, e i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [homogExp, Finsupp.add_apply,
                  Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
                  zero_add, mapDomain_succ_apply]
          _ = Finsupp.degree e := by
              rw [Finsupp.degree_apply]
              exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm
      rw [h0, hs]
      omega
    have h0 : phiToOuterMon φ 0 = homogExp d e 0 := by
      have hsum_eq : ∑ i : Fin n, phiToOuterMon φ i.succ = ∑ i : Fin n, homogExp d e i.succ :=
        Finset.sum_congr rfl fun i _ ↦ hsucc i
      omega
    ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact h0
    · exact hsucc i

private lemma exists_phiToInnerMon_eq {n d : ℕ} {e : Fin n →₀ ℕ} (he : Finsupp.degree e ≤ d) :
    ∃ φ : Fin d → Fin (n + 1), phiToInnerMon φ = e := by
  classical
  let l : List (Fin n) := e.toMultiset.toList
  have hlen : l.length = Finsupp.degree e := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
    rfl
  let φ : Fin d → Fin (n + 1) := fun k ↦
    if hk : k.1 < l.length then (l[k.1]'hk).succ else 0
  refine ⟨φ, ?_⟩
  ext i
  have hsum_in : ∀ s : Finset (Fin d),
      (∑ k ∈ s,
        Fin.cases (motive := fun _ ↦ Fin n →₀ ℕ) 0 (fun j ↦ Finsupp.single j 1) (φ k)) i =
        ∑ k ∈ s,
          (Fin.cases (motive := fun _ ↦ Fin n →₀ ℕ) 0 (fun j ↦ Finsupp.single j 1) (φ k)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
  rw [phiToInnerMon, hsum_in]
  have hsplit : (∑ k : Fin d,
      (Fin.cases (motive := fun _ ↦ Fin n →₀ ℕ) 0 (fun j ↦ Finsupp.single j 1) (φ k)) i) =
      ∑ k : Fin l.length, if l[k.1] = i then (1 : ℕ) else 0 := by
    have hle : l.length ≤ d := by omega
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hle hab]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [φ, k.isLt, Finsupp.single_apply, eq_comm]
    · intro k _ hk
      have hge : ¬ k.1 < l.length := fun hlt ↦
        hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [φ, hge]
  rw [hsplit]
  have hcount : ∀ l' : List (Fin n),
      (∑ k : Fin l'.length, if l'[k.1] = i then (1 : ℕ) else 0) = l'.count i := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih =>
      have hcast :
          (∑ k : Fin (a :: t).length, if (a :: t)[k.1] = i then (1 : ℕ) else 0) =
            ∑ k : Fin (t.length + 1), if (a :: t)[k.1] = i then (1 : ℕ) else 0 :=
        Fintype.sum_equiv (finCongr List.length_cons) _ _ fun _ ↦ rfl
      rw [hcast, Fin.sum_univ_succ, List.count_cons]
      have ih' : (∑ k : Fin t.length, if (a :: t)[k.succ.1] = i then (1 : ℕ) else 0) = t.count i :=
        ih
      simp only [Fin.val_zero, List.getElem_cons_zero]
      rw [ih']
      by_cases ha : a = i <;> simp [ha, add_comm]
  rw [hcount l]
  change (e.toMultiset.toList).count i = e i
  rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

private lemma choose_add_le_choose_half (n d k : ℕ) (hk : k ≤ d) :
    min (Nat.choose (n + k) k) (Nat.choose (n + (d - k)) (d - k)) ≤
      Nat.choose (n + d / 2) (d / 2) := by
  have hchoose_mono : ∀ {a b : ℕ}, a ≤ b → Nat.choose (n + a) a ≤ Nat.choose (n + b) b := by
    intro a b hab
    rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
    exact Nat.choose_le_choose n (Nat.add_le_add_left hab n)
  have hmin : k ≤ d / 2 ∨ d - k ≤ d / 2 := by omega
  rcases hmin with h1 | h2
  · exact (min_le_left _ _).trans (hchoose_mono h1)
  · exact (min_le_right _ _).trans (hchoose_mono h2)

/-- **Theorem 2** (upper-bound step, Section 1.2): if a linear map `L : poly_{n,d}(F) →ₗ[F]
Mat_m(F)` over a characteristic-zero field `F` maps every `d`-th power of an affine linear form to
a matrix of rank at most `r`, then for every `f ∈ poly_{n,d}(F)`,
`rank(L(f)) ≤ r * (d + 1) * Nat.choose (n + d / 2) (d / 2)`. -/
theorem waring_rank_upper_bound {F : Type*} [Field F] [CharZero F] {m n d r : ℕ}
    (L : PolySpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hL : ∀ a : Fin (n + 1) → F, (L (affinePower (d := d) a)).rank ≤ r)
    (f : PolySpace F n d) :
    (L f).rank ≤ r * (d + 1) * Nat.choose (n + d / 2) (d / 2) := by
  classical
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n + 1)) F) :=
    Matrix.of fun a b ↦ ∑ φ : Fin d → Fin (n + 1),
      MvPolynomial.monomial (phiToOuterMon φ) (L (monElemOfPhi φ) a b)
  have hM_hom : ∀ a b, (M a b).IsHomogeneous d := fun a b ↦
    isHomogeneous_sum Finset.univ _ fun φ _ ↦
      MvPolynomial.isHomogeneous_monomial _ (degree_phiToOuterMon φ)
  have heval : ∀ a : Fin (n + 1) → F, evalMatrix a M = L (affinePower (d := d) a) := by
    intro a
    rw [affinePower_eq_sum_phi, map_sum]
    ext i j
    simp only [evalMatrix_apply, M, Matrix.of_apply, map_sum, Matrix.sum_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [monomial_phiToOuterMon_eq, map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X]
    exact mul_comm _ _
  have hsym : symbolicRank M ≤ r := by
    refine symbolicRank_le_of_forall_eval_rank_le M fun a ↦ ?_
    rw [heval a]
    exact hL a
  obtain ⟨ft, gt, hft, hgt, hdecomp⟩ := homogeneous_matrix_decomp M hM_hom hsym
  have hrank_coeff : matrixSetRank (coeffSpace M : Set (Matrix (Fin m) (Fin m) F)) ≤
      r * (d + 1) * Nat.choose (n + d / 2) (d / 2) := by
    calc
      matrixSetRank (coeffSpace M : Set (Matrix (Fin m) (Fin m) F))
          = matrixSetRank (coeffSpace (∑ i : Fin r, ∑ k : Fin (d + 1),
              Matrix.vecMulVec (ft i k) (gt i k)) : Set (Matrix (Fin m) (Fin m) F)) := by
            rw [← hdecomp]
      _ ≤ ∑ i : Fin r,
            matrixSetRank (coeffSpace (∑ k : Fin (d + 1),
              Matrix.vecMulVec (ft i k) (gt i k)) : Set (Matrix (Fin m) (Fin m) F)) :=
          matrixSetRank_coeffSpace_sum_le Finset.univ _
      _ ≤ ∑ i : Fin r, ∑ k : Fin (d + 1),
            matrixSetRank (coeffSpace (Matrix.vecMulVec (ft i k) (gt i k)) :
              Set (Matrix (Fin m) (Fin m) F)) :=
          Finset.sum_le_sum fun i _ ↦ matrixSetRank_coeffSpace_sum_le Finset.univ _
      _ ≤ ∑ i : Fin r, ∑ k : Fin (d + 1),
            min (Nat.choose (n + k.1) k.1) (Nat.choose (n + (d - k.1)) (d - k.1)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact matrixSetRank_coeffSpace_vecMulVec_homogeneous_le (ft i k) (gt i k)
            (hft i k) (hgt i k)
      _ ≤ ∑ _i : Fin r, ∑ _k : Fin (d + 1), Nat.choose (n + d / 2) (d / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact choose_add_le_choose_half n d k.1 (Nat.lt_succ_iff.mp k.2)
      _ = r * (d + 1) * Nat.choose (n + d / 2) (d / 2) := by
          simp [mul_assoc]
  have hmon_mem : ∀ (e : Fin n →₀ ℕ) (he : Finsupp.degree e ≤ d),
      L (monElem e he) ∈ coeffSpace M := by
    intro e he
    let S_e : Finset (Fin d → Fin (n + 1)) :=
      Finset.univ.filter fun φ ↦ phiToOuterMon φ = homogExp d e
    obtain ⟨φ₀, hφ₀⟩ := exists_phiToInnerMon_eq he
    have hφ₀_mem : φ₀ ∈ S_e := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (phiToOuterMon_eq_homogExp_iff he φ₀).mpr hφ₀⟩
    have hcard_ne : (S_e.card : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨φ₀, hφ₀_mem⟩)
    have hcoeff_eq : coeffMatrix M (homogExp d e) = (S_e.card : F) • L (monElem e he) := by
      ext a b
      simp only [coeffMatrix_apply, M, Matrix.of_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter (p := fun φ ↦ phiToOuterMon φ = homogExp d e)]
      change ∑ φ ∈ S_e, L (monElemOfPhi φ) a b = (S_e.card : F) * L (monElem e he) a b
      have hterm : ∀ φ ∈ S_e, L (monElemOfPhi φ) a b = L (monElem e he) a b := by
        intro φ hφ
        have heq : phiToInnerMon φ = e :=
          (phiToOuterMon_eq_homogExp_iff he φ).mp (Finset.mem_filter.mp hφ).2
        have hmon : monElemOfPhi (F := F) φ = monElem e he := by
          apply Subtype.ext
          change MvPolynomial.monomial (phiToInnerMon φ) (1 : F) = MvPolynomial.monomial e 1
          rw [heq]
        rw [hmon]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hinv : L (monElem e he) = (S_e.card : F)⁻¹ • coeffMatrix M (homogExp d e) := by
      rw [hcoeff_eq, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    rw [hinv]
    exact (coeffSpace M).smul_mem _ (coeffMatrix_mem_coeffSpace M (homogExp d e))
  have hLf_mem : L f ∈ coeffSpace M := by
    have htot : f.1.totalDegree ≤ d := by
      have hf2 := f.2
      rw [MvPolynomial.mem_restrictTotalDegree] at hf2
      exact hf2
    have hdeg_le : ∀ e ∈ f.1.support, Finsupp.degree e ≤ d := fun e he ↦
      (Finset.le_sup (f := Finsupp.degree) he).trans htot
    have hf_sum : f = ∑ e ∈ f.1.support.attach,
        f.1.coeff e.1 • monElem e.1 (hdeg_le e.1 e.2) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [MvPolynomial.as_sum f.1]
      rw [← Finset.sum_attach (f.1.support) fun e ↦ MvPolynomial.monomial e (f.1.coeff e)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [monElem, MvPolynomial.smul_monomial]
    rw [hf_sum, map_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [map_smul]
    exact (coeffSpace M).smul_mem _ (hmon_mem e.1 (hdeg_le e.1 e.2))
  exact (rank_le_matrixSetRank hLf_mem).trans hrank_coeff

/-- Multiplicative form of **Theorem 2** (Waring rank barrier):
`μ_L(f) ≤ μ_L(waringPowers) * ((d + 1) * Nat.choose (n + d / 2) (d / 2))`. -/
theorem waring_rank_barrier_mul {F : Type*} [Field F] [CharZero F] {m n d : ℕ}
    (L : PolySpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) (f : PolySpace F n d) :
    rankMeasure L f ≤
      setMeasure (rankMeasure L) (waringPowers F n d) *
        ((d + 1) * Nat.choose (n + d / 2) (d / 2)) := by
  rw [rankMeasure_apply, ← mul_assoc]
  refine waring_rank_upper_bound L ?_ f
  intro a
  rw [← rankMeasure_apply]
  exact le_setMeasure (bddAbove_rankMeasure_image L _) (affinePower_mem_waringPowers a)

/-- Per-polynomial ratio form of **Theorem 2** (Waring rank barrier):
`μ_L(f) / μ_L(waringPowers) ≤ (d + 1) * Nat.choose (n + d / 2) (d / 2)`. -/
theorem waring_rank_barrier_ratio {F : Type*} [Field F] [CharZero F] {m n d : ℕ}
    (L : PolySpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) (f : PolySpace F n d) :
    (rankMeasure L f : ℝ) /
      (setMeasure (rankMeasure L) (waringPowers F n d) : ℝ) ≤
      ((d + 1) * Nat.choose (n + d / 2) (d / 2) : ℝ) := by
  by_cases hs : setMeasure (rankMeasure L) (waringPowers F n d) = 0
  · simp only [hs, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < setMeasure (rankMeasure L) (waringPowers F n d) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast waring_rank_barrier_mul L f

/-- **Theorem 2** (Section 1.2): for every linear map `L : poly_{n,d}(F) →ₗ[F] Mat_m(F)` over a
characteristic-zero field `F`,
`μ_L(poly_{n,d}(F)) / μ_L(waringPowers) ≤ (d + 1) * Nat.choose (n + d / 2) (d / 2)`. -/
theorem theorem_2_waring_rank_barrier {F : Type*} [Field F] [CharZero F] {m n d : ℕ}
    (L : PolySpace F n d →ₗ[F] Matrix (Fin m) (Fin m) F) :
    (setMeasure (rankMeasure L) Set.univ : ℝ) /
      (setMeasure (rankMeasure L) (waringPowers F n d) : ℝ) ≤
      ((d + 1) * Nat.choose (n + d / 2) (d / 2) : ℝ) := by
  have hmul : setMeasure (rankMeasure L) Set.univ ≤
      setMeasure (rankMeasure L) (waringPowers F n d) *
        ((d + 1) * Nat.choose (n + d / 2) (d / 2)) :=
    setMeasure_le fun f _ ↦ waring_rank_barrier_mul L f
  by_cases hs : setMeasure (rankMeasure L) (waringPowers F n d) = 0
  · simp only [hs, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < setMeasure (rankMeasure L) (waringPowers F n d) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast hmul

end WaringRankBarriers

/-! ### Non-Degenerate Unconditional Joint-Hypothesis Witnesses -/

section Witnesses

/-- Non-degenerate joint-hypothesis witness for the tensor-rank barrier (`ℚ`, `n = 2`, `d = 3`,
`m = 2`): exhibits a nonzero flattening map `L` and a tensor `T` with `rank(L(u₁ ⊗ u₂ ⊗ u₃)) ≤ 1`,
`μ_L(rankOneTensors) = 1`, and `rank(L(T)) = 2`. -/
theorem tensor_rank_barrier_witness :
    ∃ (L : TensorSpace ℚ 2 3 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) (T : TensorSpace ℚ 2 3),
      (∀ u : (k : Fin 3) → Fin 2 → ℚ, (L (Matrix.outerProd u)).rank ≤ 1) ∧
      setMeasure (rankMeasure L) (rankOneTensors ℚ 2 3) = 1 ∧
      (L T).rank = 2 := by
  let L : TensorSpace ℚ 2 3 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun T ↦ Matrix.of fun i j ↦ T ![i, j, 0]
      map_add' := fun T₁ T₂ ↦ by ext i j; rfl
      map_smul' := fun c T ↦ by ext i j; rfl }
  have hL : ∀ u : (k : Fin 3) → Fin 2 → ℚ, (L (Matrix.outerProd u)).rank ≤ 1 := by
    intro u
    have hmat : L (Matrix.outerProd u) =
        ∑ _t : Fin 1, (u 2 0) • Matrix.vecMulVec (u 0) (u 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.outerProd_apply, Fin.prod_univ_three, Matrix.vecMulVec_apply] <;> ring
    rw [hmat]
    exact Matrix.rank_sum_smul_vecMulVec_le (fun _ ↦ u 2 0) (fun _ ↦ u 0) (fun _ ↦ u 1)
  have hset : setMeasure (rankMeasure L) (rankOneTensors ℚ 2 3) = 1 := by
    refine le_antisymm ?_ ?_
    · refine setMeasure_le fun g hg ↦ ?_
      rw [mem_rankOneTensors_iff] at hg
      rcases hg with ⟨u, rfl⟩
      rw [rankMeasure_apply]
      exact hL u
    · have h1 : 1 ≤ (L (Matrix.outerProd (fun _ _ ↦ (1 : ℚ)))).rank := by
        rw [le_rank_iff_exists_det_submatrix_ne_zero]
        refine ⟨⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩,
          ⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩, ?_⟩
        simp [L]
      rw [← rankMeasure_apply] at h1
      exact h1.trans (le_setMeasure (bddAbove_rankMeasure_image L _)
        (outerProd_mem_rankOneTensors _))
  let T : TensorSpace ℚ 2 3 := fun idx ↦ if idx 0 = idx 1 ∧ idx 2 = 0 then 1 else 0
  have hT : (L T).rank = 2 := by
    have hLT : L T = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, T]
    rw [hLT]
    refine le_antisymm ((Matrix.rank_le_width _).trans (by simp)) ?_
    rw [le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Equiv.refl (Fin 2) |>.toEmbedding, Equiv.refl (Fin 2) |>.toEmbedding, by simp⟩
  exact ⟨L, T, hL, hset, hT⟩

private noncomputable def waringIdxMon : Fin 3 → (Fin 2 →₀ ℕ) :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1]

private lemma waringIdxMon_add_eq_iff (i₀ j₀ i j : Fin 3) :
    waringIdxMon i₀ + waringIdxMon j₀ = waringIdxMon i + waringIdxMon j ↔
      (i₀ = i ∧ j₀ = j) ∨ (i₀ = j ∧ j₀ = i) := by
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    simp [waringIdxMon, Finsupp.ext_iff, Fin.forall_fin_two]

/-- Non-degenerate joint-hypothesis witness for the Waring-rank barrier (`ℚ`, `n = 2`, `d = 2`,
`m = 3`): exhibits a symmetric-matrix flattening map `L` and a polynomial `f` with
`rank(L((a₀ + a₁ X₀ + a₂ X₁)²)) ≤ 1`, `μ_L(waringPowers) = 1`, and `rank(L(f)) = 3`. -/
theorem waring_rank_barrier_witness :
    ∃ (L : PolySpace ℚ 2 2 →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) (f : PolySpace ℚ 2 2),
      (∀ a : Fin 3 → ℚ, (L (affinePower (d := 2) a)).rank ≤ 1) ∧
      setMeasure (rankMeasure L) (waringPowers ℚ 2 2) = 1 ∧
      (L f).rank = 3 := by
  let L : PolySpace ℚ 2 2 →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
    { toFun := fun p ↦ Matrix.of fun i j ↦
        (if i = j then 1 else (1 / 2 : ℚ)) * p.1.coeff (waringIdxMon i + waringIdxMon j)
      map_add' := fun p q ↦ by
        ext i j
        simp [mul_add]
      map_smul' := fun c p ↦ by
        ext i j
        simp [mul_left_comm] }
  have hL : ∀ a : Fin 3 → ℚ, (L (affinePower (d := 2) a)).rank ≤ 1 := by
    intro a
    have hpow : (affinePower (d := 2) a : MvPolynomial (Fin 2) ℚ) =
        ∑ i₀ : Fin 3, ∑ j₀ : Fin 3,
          (a i₀ * a j₀) • MvPolynomial.monomial (waringIdxMon i₀ + waringIdxMon j₀) (1 : ℚ) := by
      have hlin : affineLinearForm a =
          ∑ i₀ : Fin 3, (a i₀) • MvPolynomial.monomial (waringIdxMon i₀) (1 : ℚ) := by
        rw [affineLinearForm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        simp [waringIdxMon, MvPolynomial.X, MvPolynomial.smul_eq_C_mul]
        ring
      rw [coe_affinePower, hlin, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        MvPolynomial.monomial_mul_monomial, mul_one]
    have hmat : L (affinePower (d := 2) a) =
        ∑ _t : Fin 1, (1 : ℚ) • Matrix.vecMulVec a a := by
      ext i j
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hpow,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.smul_apply, Matrix.vecMulVec_apply, one_mul]
      simp_rw [waringIdxMon_add_eq_iff]
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hmat]
    exact Matrix.rank_sum_smul_vecMulVec_le (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ a)
  have hset : setMeasure (rankMeasure L) (waringPowers ℚ 2 2) = 1 := by
    refine le_antisymm ?_ ?_
    · refine setMeasure_le fun g hg ↦ ?_
      rw [mem_waringPowers_iff] at hg
      rcases hg with ⟨a, rfl⟩
      rw [rankMeasure_apply]
      exact hL a
    · have h1 : 1 ≤ (L (affinePower (d := 2) (fun _ ↦ (1 : ℚ)))).rank := by
        rw [le_rank_iff_exists_det_submatrix_ne_zero]
        let z : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩
        refine ⟨z, z, ?_⟩
        have h00 : (L (affinePower (d := 2) (fun _ ↦ (1 : ℚ)))) 0 0 = 1 := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ↓reduceIte, one_mul,
            coe_affinePower, affineLinearForm_eq, waringIdxMon, Matrix.cons_val_zero, add_zero]
          have hlin1 :
              (MvPolynomial.C (1 : ℚ) +
                ∑ i : Fin 2, MvPolynomial.C (1 : ℚ) * MvPolynomial.X i) ^ 2 =
                (1 + MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 := by
            rw [Fin.sum_univ_two]
            simp only [map_one, one_mul]
            ring
          rw [hlin1]
          simp [sq, MvPolynomial.coeff_mul, MvPolynomial.X,
            MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
        rw [Matrix.det_fin_one, Matrix.submatrix_apply]
        change L (affinePower (d := 2) (fun _ ↦ (1 : ℚ))) 0 0 ≠ 0
        rw [h00]
        norm_num
      rw [← rankMeasure_apply] at h1
      exact h1.trans (le_setMeasure (bddAbove_rankMeasure_image L _)
        (affinePower_mem_waringPowers _))
  have hXdeg : ∀ k : Fin 2, (MvPolynomial.X (R := ℚ) k).totalDegree ≤ 1 := fun k ↦ by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hf_deg : (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 := by
    have h0 : (MvPolynomial.X (R := ℚ) (0 : Fin 2) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans
        (by have := Nat.mul_le_mul_left 2 (hXdeg 0); omega)
    have h1 : (MvPolynomial.X (R := ℚ) (1 : Fin 2) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans
        (by have := Nat.mul_le_mul_left 2 (hXdeg 1); omega)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h1)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) h0)
  let f : PolySpace ℚ 2 2 :=
    ⟨1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact hf_deg⟩
  have hf : (L f).rank = 3 := by
    have hLf : L f = (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      ext i j
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, f,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      fin_cases i <;> fin_cases j <;>
        simp [waringIdxMon, Finsupp.ext_iff, Fin.forall_fin_two]
    rw [hLf]
    refine le_antisymm ((Matrix.rank_le_width _).trans (by simp)) ?_
    rw [le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Equiv.refl (Fin 3) |>.toEmbedding, Equiv.refl (Fin 3) |>.toEmbedding, by simp⟩
  exact ⟨L, f, hL, hset, hf⟩

end Witnesses

end Papers.lipics_itcs_2018_1
