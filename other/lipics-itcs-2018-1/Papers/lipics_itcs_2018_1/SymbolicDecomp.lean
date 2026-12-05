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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Symbolic Matrix Decomposition and Set-Multilinear Rank

This module formalizes Appendix B of Efremenko, Garg, Oliveira, and Wigderson (ITCS 2018),
*Barriers for Rank Methods in Arithmetic Complexity*:

- Lemma 16 (`symbolic_matrix_decomp`): symbolic rank-`r` polynomial matrices whose entries are
  homogeneous of degree `d` admit a decomposition as a sum of `r` degree-`d` homogeneous parts of
  rank-1 polynomial matrices.
- Homogeneous rank-1 decomposition (`homogeneous_matrix_decomp`): splitting the rank-1 matrices
  into `d + 1` pairs of homogeneous vectors of complementary degrees `k` and `d - k`.
- Lemma 17 (`smRank_le_of_symbolicRank_le`): homogeneous set-multilinear polynomial matrices of
  symbolic rank at most `r` have set-multilinear rank at most `r * 2 ^ d`.
-/

public section

namespace Papers.lipics_itcs_2018_1

/-! ### Homogeneous Component Product and Shift Lemmas -/

section HomogeneousHelpers

/-- The `d`-th homogeneous component of a product `p * q` splits as a convolution of the
homogeneous components of `p` and `q`. -/
theorem homogeneousComponent_mul {σ R : Type*} [CommSemiring R] (d : ℕ)
    (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent d (p * q) =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent k p * MvPolynomial.homogeneousComponent (d - k) q := by
  classical
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hdeg : Finsupp.degree e = d
  · simp only [hdeg, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = d := by
      have hadd := (Finset.mem_antidiagonal.mp hx)
      rw [← map_add Finsupp.degree x.1 x.2, hadd, hdeg]
    have hle : Finsupp.degree x.1 ≤ d := by omega
    rw [Finset.sum_eq_single (Finsupp.degree x.1)]
    · have hsub : Finsupp.degree x.2 = d - Finsupp.degree x.1 := by omega
      simp [hsub]
    · intro k _ hk
      have : ¬(Finsupp.degree x.1 = k ∧ Finsupp.degree x.2 = d - k) := by omega
      split_ifs with h1 h2
      · exact False.elim (this ⟨h1, h2⟩)
      · simp
      · simp
      · simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  · simp only [hdeg, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    have hxdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
      have hadd := Finset.mem_antidiagonal.mp hx
      rw [← map_add Finsupp.degree x.1 x.2, hadd]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

private lemma homogeneousComponent_eq_self_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d p = p := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · exact (hp.coeff_eq_zero h).symm

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d k : ℕ} (hp : p.IsHomogeneous d) (hk : k ≠ d) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · exact hp.coeff_eq_zero (h ▸ hk)
  · rfl

private lemma homogeneousComponent_mul_eq_zero_of_lt {σ R : Type*} [CommSemiring R]
    {u v : MvPolynomial σ R} {a b : ℕ}
    (hu : ∀ t < a, MvPolynomial.homogeneousComponent t u = 0)
    (hv : ∀ t < b, MvPolynomial.homogeneousComponent t v = 0) :
    ∀ t < a + b, MvPolynomial.homogeneousComponent t (u * v) = 0 := by
  intro t ht
  rw [homogeneousComponent_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hka : k < a
  · rw [hu k hka, zero_mul]
  · have htb : t - k < b := by omega
    rw [hv (t - k) htb, mul_zero]

private lemma homogeneousComponent_pow_eq_zero_of_zero {σ R : Type*} [CommSemiring R]
    {u : MvPolynomial σ R} (hu : MvPolynomial.homogeneousComponent 0 u = 0) :
    ∀ m t, t < m → MvPolynomial.homogeneousComponent t (u ^ m) = 0 := by
  intro m
  induction m with
  | zero =>
    intro t ht
    omega
  | succ m ih =>
    intro t ht
    rw [pow_succ']
    refine homogeneousComponent_mul_eq_zero_of_lt (a := 1) (b := m) ?_ ih t (by omega)
    intro s hs
    obtain rfl : s = 0 := by omega
    exact hu

private lemma homogeneousComponent_zero_eq_zero_of_coeff_zero {σ R : Type*} [CommSemiring R]
    {u : MvPolynomial σ R} (hu : u.coeff 0 = 0) :
    MvPolynomial.homogeneousComponent 0 u = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).mp h
    exact hu
  · rfl

private lemma homogeneousComponent_zero_eq_one_of_coeff_zero {σ R : Type*} [CommSemiring R]
    {D : MvPolynomial σ R} (hD : D.coeff 0 = 1) :
    MvPolynomial.homogeneousComponent 0 D = 1 := by
  classical
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_one]
  by_cases he : e = 0
  · subst he
    simp [hD]
  · have hdeg : Finsupp.degree e ≠ 0 := fun h ↦ he ((Finsupp.degree_eq_zero_iff e).mp h)
    simp [Ne.symm he, hdeg]

private lemma homogeneousComponent_eq_zero_of_mul_eq_zero {σ R : Type*} [CommSemiring R]
    {D r : MvPolynomial σ R} {d : ℕ} (hD : D.coeff 0 = 1)
    (hDr : ∀ t ≤ d, MvPolynomial.homogeneousComponent t (D * r) = 0) :
    ∀ t ≤ d, MvPolynomial.homogeneousComponent t r = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htd
    have h0 := hDr t htd
    rw [homogeneousComponent_mul] at h0
    rw [Finset.sum_eq_single 0] at h0
    · simpa [homogeneousComponent_zero_eq_one_of_coeff_zero hD] using h0
    · intro k hk hk0
      have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htk : t - k < t := by omega
      have htkd : t - k ≤ d := by omega
      rw [ih (t - k) htk htkd, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ t)))

private lemma homogeneousComponent_mul_of_le {σ R : Type*} [CommSemiring R]
    {u v : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hu : ∀ t > d₁, MvPolynomial.homogeneousComponent t u = 0)
    (hv : ∀ t > d₂, MvPolynomial.homogeneousComponent t v = 0) :
    (∀ t > d₁ + d₂, MvPolynomial.homogeneousComponent t (u * v) = 0) ∧
      MvPolynomial.homogeneousComponent (d₁ + d₂) (u * v) =
        MvPolynomial.homogeneousComponent d₁ u * MvPolynomial.homogeneousComponent d₂ v := by
  constructor
  · intro t ht
    rw [homogeneousComponent_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkd : k > d₁
    · rw [hu k hkd, zero_mul]
    · have htk : t - k > d₂ := by omega
      rw [hv (t - k) htk, mul_zero]
  · rw [homogeneousComponent_mul]
    rw [Finset.sum_eq_single d₁]
    · simp
    · intro k hk hkd
      have hk_le : k ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hgt : k > d₁
      · rw [hu k hgt, zero_mul]
      · have htk : d₁ + d₂ - k > d₂ := by omega
        rw [hv (d₁ + d₂ - k) htk, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma homogeneousComponent_pow_of_le {σ R : Type*} [CommSemiring R]
    {u : MvPolynomial σ R} {d : ℕ}
    (hu : ∀ t > d, MvPolynomial.homogeneousComponent t u = 0) :
    ∀ k : ℕ,
      (∀ t > k * d, MvPolynomial.homogeneousComponent t (u ^ k) = 0) ∧
      MvPolynomial.homogeneousComponent (k * d) (u ^ k) =
        (MvPolynomial.homogeneousComponent d u) ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    constructor
    · intro t ht
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C σ 1)
        (by omega)
    · exact homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_C σ 1)
  | succ k ih =>
    simp only [Nat.succ_mul, pow_succ]
    have hmul := homogeneousComponent_mul_of_le ih.1 hu
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, ih.2]

private noncomputable def shiftAlgHom {σ F : Type*} [CommSemiring F] (a : σ → F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval fun s ↦ MvPolynomial.X s + MvPolynomial.C (a s)

private lemma eval_zero_shiftAlgHom {σ F : Type*} [CommSemiring F] (a : σ → F)
    (p : MvPolynomial σ F) :
    MvPolynomial.eval 0 (shiftAlgHom a p) = MvPolynomial.eval a p := by
  have hcomp :
      (MvPolynomial.eval (0 : σ → F)).comp (shiftAlgHom a).toRingHom =
        (MvPolynomial.eval a : MvPolynomial σ F →+* F) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp [shiftAlgHom]
    · intro s
      simp [shiftAlgHom]
  exact RingHom.congr_fun hcomp p

private lemma homogeneousComponent_shiftAlgHom_monomial {σ F : Type*} [CommSemiring F]
    (a : σ → F) (e : σ →₀ ℕ) :
    (∀ t > Finsupp.degree e,
      MvPolynomial.homogeneousComponent t (shiftAlgHom a (MvPolynomial.monomial e 1)) = 0) ∧
    MvPolynomial.homogeneousComponent (Finsupp.degree e)
      (shiftAlgHom a (MvPolynomial.monomial e 1)) = MvPolynomial.monomial e 1 := by
  induction e using Finsupp.induction with
  | zero =>
    simp only [map_zero, MvPolynomial.monomial_zero', map_one]
    constructor
    · intro t ht
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C σ 1)
        (by omega)
    · exact homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_C σ 1)
  | single_add s b e' _ _ ih =>
    have hmon :
        MvPolynomial.monomial (Finsupp.single s b + e') (1 : F) =
          (MvPolynomial.X s) ^ b * MvPolynomial.monomial e' 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    have hdeg : Finsupp.degree (Finsupp.single s b + e') = b + Finsupp.degree e' := by
      rw [map_add Finsupp.degree, Finsupp.degree_single]
    rw [hmon, map_mul, map_pow, hdeg]
    have hlin : shiftAlgHom a (MvPolynomial.X s) = MvPolynomial.X s + MvPolynomial.C (a s) := by
      simp [shiftAlgHom]
    rw [hlin]
    have hstep_gt : ∀ t > 1,
        MvPolynomial.homogeneousComponent t (MvPolynomial.X s + MvPolynomial.C (a s)) = 0 := by
      intro t ht
      rw [map_add]
      rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_X F s)
        (by omega)]
      rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C σ (a s))
        (by omega)]
      simp
    have hstep_one :
        MvPolynomial.homogeneousComponent 1 (MvPolynomial.X s + MvPolynomial.C (a s)) =
          MvPolynomial.X s := by
      rw [map_add]
      rw [homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_X F s)]
      rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne (MvPolynomial.isHomogeneous_C σ (a s))
        (by omega)]
      simp
    have hpow := homogeneousComponent_pow_of_le hstep_gt b
    simp only [mul_one, hstep_one] at hpow
    have hmul := homogeneousComponent_mul_of_le hpow.1 ih.1
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, hpow.2, ih.2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one]

private lemma homogeneousComponent_shiftAlgHom_eq_self {σ F : Type*} [CommSemiring F]
    (a : σ → F) {p : MvPolynomial σ F} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d (shiftAlgHom a p) = p := by
  have hp_sum : p = ∑ e ∈ p.support, p.coeff e • MvPolynomial.monomial e (1 : F) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hp_sum]
  rw [map_sum, map_sum]
  conv_rhs => rw [hp_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp only [map_smul]
  have hdeg : Finsupp.degree e = d := by
    have hcoeff : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    by_contra hne
    exact hcoeff (hp.coeff_eq_zero hne)
  rw [← hdeg, (homogeneousComponent_shiftAlgHom_monomial a e).2]

end HomogeneousHelpers

/-! ### Lemma 16: Symbolic Matrix Decomposition -/

section SymbolicMatrixDecomp

private lemma exists_rank_one_decomp_of_rank_le {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) {r : ℕ} (hr : A.rank ≤ r) :
    ∃ (u v : Fin r → Fin m → K),
      A = ∑ k : Fin r, Matrix.vecMulVec (u k) (v k) := by
  let b := Module.finBasis K ↥A.mulVecLin.range
  have hrank : A.rank = Module.finrank K ↥A.mulVecLin.range := rfl
  let e : Fin r ≃ Fin A.rank ⊕ Fin (r - A.rank) :=
    (finCongr (Nat.add_sub_cancel' hr)).symm.trans finSumFinEquiv.symm
  let col : Fin m → ↥A.mulVecLin.range := fun j ↦
    ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  let u : Fin r → Fin m → K := fun k ↦
    match e k with
    | Sum.inl idx => (b (Fin.cast hrank.symm idx) : Fin m → K)
    | Sum.inr _ => 0
  let v : Fin r → Fin m → K := fun k j ↦
    match e k with
    | Sum.inl idx => b.repr (col j) (Fin.cast hrank.symm idx)
    | Sum.inr _ => 0
  refine ⟨u, v, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  have hsum :
      (∑ k : Fin r, Matrix.vecMulVec (u k) (v k) i j) =
        ∑ s : Fin A.rank ⊕ Fin (r - A.rank),
          Matrix.vecMulVec
            (match s with
            | Sum.inl idx => (b (Fin.cast hrank.symm idx) : Fin m → K)
            | Sum.inr _ => 0)
            (fun j' ↦ match s with
            | Sum.inl idx => b.repr (col j') (Fin.cast hrank.symm idx)
            | Sum.inr _ => 0) i j := by
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    cases h : e k <;> simp [u, v, Matrix.vecMulVec_apply, h]
  rw [hsum, Fintype.sum_sum_type]
  simp only [Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hreidx :
      (∑ idx : Fin A.rank,
        (b (Fin.cast hrank.symm idx) : Fin m → K) i *
          b.repr (col j) (Fin.cast hrank.symm idx)) =
        ∑ idx : Fin (Module.finrank K ↥A.mulVecLin.range),
          (b idx : Fin m → K) i * b.repr (col j) idx :=
    Fintype.sum_equiv (finCongr hrank) _ _ fun _ ↦ rfl
  rw [hreidx]
  have hcol_repr :
      (∑ idx : Fin (Module.finrank K ↥A.mulVecLin.range),
        b.repr (col j) idx • b idx) = col j :=
    b.sum_repr (col j)
  have hval := congrArg (fun x : ↥A.mulVecLin.range ↦ (x : Fin m → K) i) hcol_repr
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  have hcol_ij : (col j : Fin m → K) i = A i j := by
    simp [col, Matrix.mulVec_single]
  rw [hcol_ij] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

private lemma cleared_denom_decomp {m r : ℕ} {σ F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hr : symbolicRank M ≤ r) :
    ∃ (t : Fin r → MvPolynomial σ F) (p q : Fin r → Fin m → MvPolynomial σ F),
      (∀ k, t k ≠ 0) ∧
      ∀ i j,
        (∏ k : Fin r, t k) * M i j =
          ∑ k : Fin r, (∏ l ∈ Finset.univ.erase k, t l) * (p k i * q k j) := by
  let R := MvPolynomial σ F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  rw [symbolicRank_eq] at hr
  obtain ⟨u, v, huv⟩ := exists_rank_one_decomp_of_rank_le (M.map ι) hr
  have hu : ∀ k, ∃ du : nonZeroDivisors R, ∃ pk : Fin m → R,
      ∀ i, ι (pk i) = ι (du : R) * u k i := by
    intro k
    obtain ⟨du, hdu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) (u k)
    choose pk hpk using fun i ↦ hdu i
    refine ⟨du, pk, fun i ↦ ?_⟩
    rw [hpk i, Algebra.smul_def]
  have hv : ∀ k, ∃ dv : nonZeroDivisors R, ∃ qk : Fin m → R,
      ∀ j, ι (qk j) = ι (dv : R) * v k j := by
    intro k
    obtain ⟨dv, hdv⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) (v k)
    choose qk hqk using fun j ↦ hdv j
    refine ⟨dv, qk, fun j ↦ ?_⟩
    rw [hqk j, Algebra.smul_def]
  choose du p hp using hu
  choose dv q hq using hv
  let t : Fin r → R := fun k ↦ (du k : R) * (dv k : R)
  have ht : ∀ k, t k ≠ 0 := fun k ↦
    mul_ne_zero (nonZeroDivisors.ne_zero (du k).2) (nonZeroDivisors.ne_zero (dv k).2)
  refine ⟨t, p, q, ht, fun i j ↦ ?_⟩
  apply IsFractionRing.injective R K
  rw [map_mul, map_prod]
  have hMij := congrArg (fun A : Matrix (Fin m) (Fin m) K ↦ A i j) huv
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hMij
  rw [hMij, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_mul, map_prod, map_mul]
  have hprod : (∏ l : Fin r, ι (t l)) = (∏ l ∈ Finset.univ.erase k, ι (t l)) * ι (t k) := by
    rw [← Finset.prod_erase_mul Finset.univ _ hk]
  rw [hprod, mul_assoc]
  congr 1
  calc ι (t k) * (u k i * v k j)
      = (ι (du k : R) * u k i) * (ι (dv k : R) * v k j) := by
        simp only [t, map_mul]
        ring
    _ = ι (p k i) * ι (q k j) := by rw [hp k i, hq k j]

private lemma one_sub_mul_geom_sum {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range n, x ^ j) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Lemma 16 (Symbolic Matrix Decomposition)**: if `M(x) ∈ Mat_m(F[x])` is homogeneous of
degree `d` and has symbolic rank at most `r` over `F(x)`, then `M(x)` is a sum of `r` degree-`d`
homogeneous parts of rank-1 polynomial matrices. -/
theorem symbolic_matrix_decomp {m d : ℕ} {σ F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hM : ∀ i j, (M i j).IsHomogeneous d)
    {r : ℕ} (hr : symbolicRank M ≤ r) :
    ∃ (f g : Fin r → Fin m → MvPolynomial σ F),
      M = ∑ k : Fin r, matrixHomogeneous d (Matrix.vecMulVec (f k) (g k)) := by
  obtain ⟨t, p, q, ht, hclear⟩ := cleared_denom_decomp M hr
  let T : MvPolynomial σ F := ∏ k : Fin r, t k
  have hT_ne : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ ht k
  have ha_ex : ∃ a : σ → F, MvPolynomial.eval a T ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hT_ne (MvPolynomial.funext hnot)
  obtain ⟨a, ha⟩ := ha_ex
  let b : Fin r → F := fun k ↦ MvPolynomial.eval a (t k)
  have hb : ∀ k, b k ≠ 0 := by
    have hprod : ∏ k : Fin r, b k ≠ 0 := by
      simpa [T, b, map_prod] using ha
    exact fun k ↦ (Finset.prod_ne_zero_iff.mp hprod) k (Finset.mem_univ k)
  let φ := shiftAlgHom a
  let tHat : Fin r → MvPolynomial σ F := fun k ↦ 1 - MvPolynomial.C (b k)⁻¹ * φ (t k)
  have htHat_coeff : ∀ k, (tHat k).coeff 0 = 0 := by
    intro k
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simp only [tHat, map_sub, map_one, map_mul, MvPolynomial.eval_C]
    rw [eval_zero_shiftAlgHom]
    simp only [b, inv_mul_cancel₀ (hb k), sub_self]
  have hphi_t : ∀ k, φ (t k) = MvPolynomial.C (b k) * (1 - tHat k) := by
    intro k
    simp only [tHat, sub_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hb k), map_one,
      one_mul]
  let S : Fin r → MvPolynomial σ F := fun k ↦ ∑ j ∈ Finset.range (d + 1), (tHat k) ^ j
  let f : Fin r → Fin m → MvPolynomial σ F := fun k i ↦ MvPolynomial.C (b k)⁻¹ * φ (p k i)
  let g : Fin r → Fin m → MvPolynomial σ F := fun k j ↦ φ (q k j) * S k
  let D : MvPolynomial σ F := ∏ k : Fin r, (1 - tHat k)
  have hD_coeff : D.coeff 0 = 1 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simp only [D, map_prod, map_sub, map_one]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, htHat_coeff k, sub_zero]
  let R : Matrix (Fin m) (Fin m) (MvPolynomial σ F) :=
    M.map φ - ∑ k : Fin r, Matrix.vecMulVec (f k) (g k)
  let B : F := ∏ k : Fin r, b k
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k
  have hDR : ∀ i j, ∀ s ≤ d, MvPolynomial.homogeneousComponent s (D * R i j) = 0 := by
    intro i j s hs
    have hclear_ij := congrArg φ (hclear i j)
    rw [map_mul, map_prod, map_sum] at hclear_ij
    have hphi_T : (∏ k : Fin r, φ (t k)) = MvPolynomial.C B * D := by
      simp only [B, D, hphi_t, Finset.prod_mul_distrib, map_prod]
    have hphi_erase : ∀ k : Fin r,
        φ (∏ l ∈ Finset.univ.erase k, t l) =
          MvPolynomial.C (∏ l ∈ Finset.univ.erase k, b l) *
            (∏ l ∈ Finset.univ.erase k, (1 - tHat l)) := by
      intro k
      rw [map_prod]
      simp_rw [hphi_t, Finset.prod_mul_distrib, map_prod]
    have hB_erase : ∀ k : Fin r, B * (b k)⁻¹ = ∏ l ∈ Finset.univ.erase k, b l := by
      intro k
      have hBk : B = (∏ l ∈ Finset.univ.erase k, b l) * b k :=
        (Finset.prod_erase_mul Finset.univ b (Finset.mem_univ k)).symm
      rw [hBk, mul_assoc, mul_inv_cancel₀ (hb k), mul_one]
    have hD_S : ∀ k : Fin r,
        D * S k = (∏ l ∈ Finset.univ.erase k, (1 - tHat l)) * (1 - (tHat k) ^ (d + 1)) := by
      intro k
      have hDk : D = (∏ l ∈ Finset.univ.erase k, (1 - tHat l)) * (1 - tHat k) :=
        (Finset.prod_erase_mul Finset.univ (fun l ↦ 1 - tHat l) (Finset.mem_univ k)).symm
      rw [hDk, mul_assoc, one_sub_mul_geom_sum]
    have hCBR :
        MvPolynomial.C B * (D * R i j) =
          ∑ k : Fin r,
            (MvPolynomial.C (∏ l ∈ Finset.univ.erase k, b l) *
              (∏ l ∈ Finset.univ.erase k, (1 - tHat l)) * (φ (p k i) * φ (q k j))) *
              (tHat k) ^ (d + 1) := by
      simp only [R, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [mul_sub, mul_sub, ← mul_assoc, ← hphi_T, hclear_ij, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, hphi_erase k]
      have hterm :
          MvPolynomial.C B * (D * (f k i * g k j)) =
            (MvPolynomial.C (∏ l ∈ Finset.univ.erase k, b l) *
              (∏ l ∈ Finset.univ.erase k, (1 - tHat l))) *
              (φ (p k i) * φ (q k j)) * (1 - (tHat k) ^ (d + 1)) := by
        simp only [f, g]
        calc MvPolynomial.C B * (D * ((MvPolynomial.C (b k)⁻¹ * φ (p k i)) * (φ (q k j) * S k)))
            = (MvPolynomial.C (B * (b k)⁻¹)) * (D * S k) * (φ (p k i) * φ (q k j)) := by
              rw [map_mul]; ring
          _ = (MvPolynomial.C (∏ l ∈ Finset.univ.erase k, b l) *
                ((∏ l ∈ Finset.univ.erase k, (1 - tHat l)) * (1 - (tHat k) ^ (d + 1)))) *
                (φ (p k i) * φ (q k j)) := by
              rw [hB_erase k, hD_S k]
          _ = _ := by ring
      rw [hterm]
      ring
    have hDR_eq :
        D * R i j =
          ∑ k : Fin r,
            (MvPolynomial.C B⁻¹ * MvPolynomial.C (∏ l ∈ Finset.univ.erase k, b l) *
              (∏ l ∈ Finset.univ.erase k, (1 - tHat l)) * (φ (p k i) * φ (q k j))) *
              (tHat k) ^ (d + 1) := by
      calc D * R i j
          = MvPolynomial.C B⁻¹ * (MvPolynomial.C B * (D * R i j)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hB_ne, map_one, one_mul]
        _ = _ := by
            rw [hCBR, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hDR_eq, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have htHat_zero := homogeneousComponent_pow_eq_zero_of_zero
      (homogeneousComponent_zero_eq_zero_of_coeff_zero (htHat_coeff k)) (d + 1)
    exact homogeneousComponent_mul_eq_zero_of_lt (a := 0) (b := d + 1)
      (fun t ht0 ↦ absurd ht0 (Nat.not_lt_zero t)) htHat_zero s (by omega)
  have hR_zero : ∀ i j, MvPolynomial.homogeneousComponent d (R i j) = 0 :=
    fun i j ↦ homogeneousComponent_eq_zero_of_mul_eq_zero hD_coeff (hDR i j) d le_rfl
  refine ⟨f, g, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hRij := hR_zero i j
  simp only [R, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    map_sub, map_sum, sub_eq_zero] at hRij
  simp only [Matrix.sum_apply, matrixHomogeneous_apply, Matrix.vecMulVec_apply]
  rw [← hRij, homogeneousComponent_shiftAlgHom_eq_self a (hM i j)]

/-- Exact-rank corollary of Lemma 16 (`symbolic_matrix_decomp`) with `r = symbolicRank M`. -/
theorem symbolic_matrix_decomp_eq {m d : ℕ} {σ F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hM : ∀ i j, (M i j).IsHomogeneous d) :
    ∃ (f g : Fin (symbolicRank M) → Fin m → MvPolynomial σ F),
      M = ∑ k : Fin (symbolicRank M), matrixHomogeneous d (Matrix.vecMulVec (f k) (g k)) :=
  symbolic_matrix_decomp M hM le_rfl

end SymbolicMatrixDecomp

/-! ### Homogeneous Rank-1 Decomposition -/

section HomogeneousDecomp

/-- **Homogeneous Rank-1 Decomposition**: if `M(x) ∈ Mat_m(F[x])` is homogeneous of degree `d` and
has symbolic rank at most `r` over `F(x)`, then `M(x)` decomposes as a sum over `i < r` and
`k ≤ d` of outer products of homogeneous polynomial vectors of complementary degrees `k` and
`d - k`. -/
theorem homogeneous_matrix_decomp {m d : ℕ} {σ F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hM : ∀ i j, (M i j).IsHomogeneous d)
    {r : ℕ} (hr : symbolicRank M ≤ r) :
    ∃ (f g : Fin r → Fin (d + 1) → Fin m → MvPolynomial σ F),
      (∀ i k a, (f i k a).IsHomogeneous k.1) ∧
      (∀ i k a, (g i k a).IsHomogeneous (d - k.1)) ∧
      M = ∑ i : Fin r, ∑ k : Fin (d + 1), Matrix.vecMulVec (f i k) (g i k) := by
  obtain ⟨u, v, huv⟩ := symbolic_matrix_decomp M hM hr
  refine ⟨fun i k a ↦ MvPolynomial.homogeneousComponent k.1 (u i a),
    fun i k b ↦ MvPolynomial.homogeneousComponent (d - k.1) (v i b),
    fun i k a ↦ MvPolynomial.homogeneousComponent_isHomogeneous k.1 (u i a),
    fun i k b ↦ MvPolynomial.homogeneousComponent_isHomogeneous (d - k.1) (v i b), ?_⟩
  conv_lhs => rw [huv]
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.sum_apply, matrixHomogeneous_apply, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [homogeneousComponent_mul,
    ← Fin.sum_univ_eq_sum_range fun k ↦
      MvPolynomial.homogeneousComponent k (u i a) *
        MvPolynomial.homogeneousComponent (d - k) (v i b)]

end HomogeneousDecomp

/-! ### Set-Multilinear Product Decomposition and Lemma 17 -/

section SetMultilinearDecomp

/-- The `Finset.univ`-set-multilinear component of a product `p * q` decomposes as a sum over all
bipartitions `(S, Sᶜ)` of `Fin d` of the `S`-component of `p` times the `Sᶜ`-component of `q`. -/
theorem setMultilinearComponent_univ_mul {d n : ℕ} {R : Type*} [CommSemiring R]
    (p q : MvPolynomial (Fin d × Fin n) R) :
    setMultilinearComponent Finset.univ (p * q) =
      ∑ S : Finset (Fin d), setMultilinearComponent S p * setMultilinearComponent Sᶜ q := by
  classical
  ext e
  rw [coeff_setMultilinearComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_setMultilinearComponent]
  rw [Finset.sum_comm]
  by_cases he : IsSetMultilinearMonomial Finset.univ e
  · simp only [he, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_add : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    let S₀ : Finset (Fin d) := Finset.univ.filter fun j ↦ ∑ k : Fin n, x.1 (j, k) = 1
    have hsplit : ∀ j : Fin d,
        ∑ k : Fin n, x.1 (j, k) + ∑ k : Fin n, x.2 (j, k) = 1 := by
      intro j
      calc ∑ k : Fin n, x.1 (j, k) + ∑ k : Fin n, x.2 (j, k)
          = ∑ k : Fin n, (x.1 + x.2) (j, k) := by
            rw [← Finset.sum_add_distrib]
            rfl
        _ = ∑ k : Fin n, e (j, k) := by rw [hx_add]
        _ = 1 := by simpa using isSetMultilinearMonomial_iff.mp he j
    have hS₀_1 : IsSetMultilinearMonomial S₀ x.1 := isSetMultilinearMonomial_iff.mpr fun j ↦ by
      have hle := hsplit j
      by_cases hj : j ∈ S₀
      · simp only [hj, ↓reduceIte]
        exact (Finset.mem_filter.mp hj).2
      · simp only [hj, ↓reduceIte]
        have hne1 : ∑ k : Fin n, x.1 (j, k) ≠ 1 := fun h1 ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
        omega
    have hS₀_2 : IsSetMultilinearMonomial S₀ᶜ x.2 := isSetMultilinearMonomial_iff.mpr fun j ↦ by
      have hle := hsplit j
      have h1 := isSetMultilinearMonomial_iff.mp hS₀_1 j
      by_cases hj : j ∈ S₀
      · have hjc : j ∉ S₀ᶜ := by simp [hj]
        simp only [hjc, ↓reduceIte]
        simp only [hj, ↓reduceIte] at h1
        omega
      · have hjc : j ∈ S₀ᶜ := by simp [hj]
        simp only [hjc, ↓reduceIte]
        simp only [hj, ↓reduceIte] at h1
        omega
    rw [Finset.sum_eq_single S₀]
    · simp [hS₀_1, hS₀_2]
    · intro S _ hSne
      split_ifs with h1 h2
      · exfalso
        apply hSne
        ext j
        have hj1 := isSetMultilinearMonomial_iff.mp h1 j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀]
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte] at hj1 ⊢
          simp only [hj1]
        · simp only [hj, ↓reduceIte] at hj1 ⊢
          rw [hj1]
          simp
      · simp
      · simp
      · simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ S₀))
  · simp only [he, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    have hx_add : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with h1 h2
    · exfalso
      apply he
      rw [isSetMultilinearMonomial_iff]
      intro j
      have h1j := isSetMultilinearMonomial_iff.mp h1 j
      have h2j := isSetMultilinearMonomial_iff.mp h2 j
      calc ∑ k : Fin n, e (j, k)
          = ∑ k : Fin n, (x.1 + x.2) (j, k) := by rw [hx_add]
        _ = ∑ k : Fin n, x.1 (j, k) + ∑ k : Fin n, x.2 (j, k) := by
          rw [← Finset.sum_add_distrib]
          rfl
        _ = (if j ∈ S then 1 else 0) + (if j ∈ Sᶜ then 1 else 0) := by rw [h1j, h2j]
        _ = if j ∈ (Finset.univ : Finset (Fin d)) then 1 else 0 := by
          by_cases hj : j ∈ S <;> simp [hj]
    · simp
    · simp
    · simp

/-- Projecting onto `Finset.univ`-set-multilinear monomials annihilates all degrees other than `d`,
so it commutes with taking the degree-`d` homogeneous component. -/
theorem setMultilinearComponent_univ_homogeneousComponent {d n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin d × Fin n) R) :
    setMultilinearComponent Finset.univ (MvPolynomial.homogeneousComponent d p) =
      setMultilinearComponent Finset.univ p := by
  ext e
  rw [coeff_setMultilinearComponent, coeff_setMultilinearComponent,
    MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he hdeg
  · rfl
  · exfalso
    exact hdeg (by simpa using he.degree_eq_card)
  · rfl

/-- Explicit decomposition witness version of Lemma 17: a homogeneous set-multilinear matrix of
symbolic rank at most `r` admits a set-multilinear decomposition of length `r * 2 ^ d`. -/
theorem hasSetMultilinearDecomp_of_symbolicRank_le {m d n : ℕ} {F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F))
    (hM : ∀ i j, IsSetMultilinear Finset.univ (M i j))
    {r : ℕ} (hr : symbolicRank M ≤ r) :
    HasSetMultilinearDecomp M (r * 2 ^ d) := by
  have hM_hom : ∀ i j, (M i j).IsHomogeneous d := fun i j ↦ by
    simpa using (hM i j).isHomogeneous
  obtain ⟨u, v, huv⟩ := symbolic_matrix_decomp M hM_hom hr
  have hcard : Fintype.card (Fin r × Finset (Fin d)) = r * 2 ^ d := by
    simp [Fintype.card_finset]
  let equiv := (Fintype.equivFinOfCardEq hcard).symm
  rw [hasSetMultilinearDecomp_iff]
  refine ⟨fun idx ↦ (equiv idx).2,
    fun idx a ↦ setMultilinearComponent (equiv idx).2 (u (equiv idx).1 a),
    fun idx b ↦ setMultilinearComponent (equiv idx).2ᶜ (v (equiv idx).1 b),
    fun idx a ↦ isSetMultilinear_setMultilinearComponent _ _,
    fun idx b ↦ isSetMultilinear_setMultilinearComponent _ _, ?_⟩
  refine Matrix.ext fun a b ↦ ?_
  have hMab := congrArg (fun A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F) ↦
    setMultilinearComponent Finset.univ (A a b)) huv
  simp only [Matrix.sum_apply, matrixHomogeneous_apply, Matrix.vecMulVec_apply, map_sum,
    setMultilinearComponent_univ_homogeneousComponent, setMultilinearComponent_univ_mul] at hMab
  rw [setMultilinearComponent_eq_self (hM a b)] at hMab
  rw [hMab, Matrix.sum_apply]
  have hreindex :
      (∑ idx : Fin (r * 2 ^ d),
        Matrix.vecMulVec
          (fun a' ↦ setMultilinearComponent (equiv idx).2 (u (equiv idx).1 a'))
          (fun b' ↦ setMultilinearComponent (equiv idx).2ᶜ (v (equiv idx).1 b')) a b) =
        ∑ p : Fin r × Finset (Fin d),
          setMultilinearComponent p.2 (u p.1 a) * setMultilinearComponent p.2ᶜ (v p.1 b) := by
    refine Fintype.sum_equiv equiv _ _ fun idx ↦ ?_
    simp [Matrix.vecMulVec_apply]
  rw [hreindex, Fintype.sum_prod_type]

/-- **Lemma 17 (Set-Multilinear Rank Bound)**: if `M(x) ∈ Mat_m(F[x])` is homogeneous
set-multilinear with respect to `Fin d × Fin n` and has symbolic rank at most `r` over `F(x)`,
then `smRank M ≤ r * 2 ^ d`. -/
theorem smRank_le_of_symbolicRank_le {m d n : ℕ} {F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F))
    (hM : ∀ i j, IsSetMultilinear Finset.univ (M i j))
    {r : ℕ} (hr : symbolicRank M ≤ r) :
    smRank M ≤ r * 2 ^ d :=
  smRank_le_of_hasSetMultilinearDecomp (hasSetMultilinearDecomp_of_symbolicRank_le M hM hr)

end SetMultilinearDecomp

end Papers.lipics_itcs_2018_1
