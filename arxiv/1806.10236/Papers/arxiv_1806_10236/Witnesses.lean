module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongwan Haah, "Product Decomposition of
   Periodic Functions in Quantum Signal Processing", arXiv:1806.10236,
   https://arxiv.org/abs/1806.10236, DOI: https://doi.org/10.22331/q-2019-10-07-190. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_10236.AlgorithmAnalysis
public import Papers.arxiv_1806_10236.Complementing
public import Papers.arxiv_1806_10236.Composition
public import Papers.arxiv_1806_10236.Defs
public import Papers.arxiv_1806_10236.JacobiAnger
public import Papers.arxiv_1806_10236.Jordan
public import Papers.arxiv_1806_10236.Laurent
public import Papers.arxiv_1806_10236.MatrixInversion
public import Papers.arxiv_1806_10236.Parity
public import Papers.arxiv_1806_10236.RootSeparation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:1806.10236`)

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for
every headline theorem in the formalization of `arXiv:1806.10236`:

- `witness_complementing_composition_parity`: degree-1 pure Laurent polynomials
  $a(z) = \frac{1}{4}(z + z^{-1})$ and $b(z) = \frac{1}{8i}(z - z^{-1})$ witnessing Lemma 4
  (`exists_complementing_polynomials_of_isPure`), Theorem 2 (`composition_decomposition` at
  degree $n = 2$), Section 3.1 (`parity_constraint_decomposition`), and Section 4 Steps 1 & 6
  (`step1_rational_approx`, `exists_bit_precision_bound`);
- `witness_root_separation_and_even_fejer_riesz`: non-constant real reciprocal Laurent
  polynomial $p(z) = \frac{5}{2} - (z + z^{-1})$ with exact root $z_0 = 2$ witnessing Lemma 5
  (`root_separation`), `step2_root_modulus_bound`, and `even_exponent_fejer_riesz`;
- `witness_jacobiAnger_truncation`: $(\tau, \varepsilon, N, z) = (1, 1/8, 4, i)$ witnessing
  Section 5 (`jacobiAnger_truncation_bound`);
- `witness_matrix_inversion`: $(\kappa, \varepsilon, b, b', z) = (2, 1/2, 6, 5, i)$ witnessing
  Section 6 Lemma 6 (`approx_inverse_error` and `approx_inverse_uniform_bound`);
- `witness_jordan_and_block_encoding`: 2-dimensional Hilbert space `EuclideanSpace ℂ (Fin 2)`
  with non-commuting Pauli reflections $(U_1, U_2) = (Z, X)$ witnessing Appendix A Lemma 7
  (`jordans_lemma`, `jordans_lemma_reflections`, `irreducible_two_dim_reflection_block`, and
  `block_encoding_eigenvalue_relation`).
-/

public section

namespace Papers.arxiv_1806_10236

open LaurentPolynomial

/-- Helper: coefficient of `LaurentPolynomial.T j` at exponent `k`. -/
private theorem coeff_T_eq (j k : ℤ) :
    (T j : ℂ[T;T⁻¹]).coeff k = if k = j then 1 else 0 := by
  have h : (T j : ℂ[T;T⁻¹]) = C 1 * T j := by simp
  rw [h, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp [eq_comm]

/-- Helper: concrete pure reciprocal Laurent polynomial $a(z) = \frac{1}{4}(z + z^{-1})$. -/
private noncomputable def sampleA : ℂ[T;T⁻¹] :=
  C ((4⁻¹ : ℝ) : ℂ) * (T 1 + T (-1))

/-- Helper: concrete pure anti-reciprocal Laurent polynomial $b(z) = \frac{1}{8i}(z - z^{-1})$. -/
private noncomputable def sampleB : ℂ[T;T⁻¹] :=
  C (((8 : ℂ) * Complex.I)⁻¹) * (T 1 - T (-1))

private theorem coeff_sampleA (k : ℤ) :
    sampleA.coeff k =
      ((4⁻¹ : ℝ) : ℂ) * ((if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) := by
  rw [sampleA, LaurentPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_T_eq, coeff_T_eq]

private theorem coeff_sampleB (k : ℤ) :
    sampleB.coeff k =
      (((8 : ℂ) * Complex.I)⁻¹) * ((if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)) := by
  rw [sampleB, LaurentPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_T_eq, coeff_T_eq]

private theorem sampleA_props :
    HasLaurentDegreeLe 1 sampleA ∧ IsRealLaurent sampleA ∧ IsReciprocal sampleA ∧
      IsPureLaurent sampleA ∧
      ∀ z : ℂ, ‖z‖ = 1 → |(evalC z sampleA).re| ≤ 1 / 2 := by
  have hdeg : HasLaurentDegreeLe 1 sampleA := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_sampleA]
    have h1 : k ≠ 1 := by rcases lt_abs.mp hk with h | h <;> omega
    have h2 : k ≠ -1 := by rcases lt_abs.mp hk with h | h <;> omega
    simp [h1, h2]
  have hreal : IsRealLaurent sampleA := by
    rw [isRealLaurent_iff]
    intro k
    rw [coeff_sampleA]
    split_ifs <;> simp
  have hrec : IsReciprocal sampleA := by
    rw [isReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, coeff_sampleA, coeff_sampleA]
    by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h2 : k = -1
      · subst h2; simp
      · have h3 : -k ≠ 1 := by omega
        have h4 : -k ≠ -1 := by omega
        simp [h1, h2, h3, h4]
  have hpure : IsPureLaurent sampleA :=
    ⟨isRealOnCircle_of_isReal_of_isReciprocal hreal hrec, Or.inl ⟨hreal, hrec⟩⟩
  refine ⟨hdeg, hreal, hrec, hpure, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have heval : evalC z sampleA = ((4⁻¹ : ℝ) : ℂ) * (z + z⁻¹) := by
    rw [sampleA, evalC_mul hz0, evalC_C, evalC_add, evalC_T, evalC_T, zpow_one, zpow_neg_one]
  have hnorm : ‖evalC z sampleA‖ ≤ 1 / 2 := by
    rw [heval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have htri : ‖z + z⁻¹‖ ≤ 2 := by
      calc
        ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le _ _
        _ = 2 := by rw [norm_inv, hz, inv_one]; norm_num
    linarith
  have hre : |(evalC z sampleA).re| ≤ ‖evalC z sampleA‖ := by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (evalC z sampleA)
  linarith

private theorem sampleB_props :
    HasLaurentDegreeLe 1 sampleB ∧
      IsRealLaurent (C Complex.I * sampleB) ∧
      IsAntiReciprocal (C Complex.I * sampleB) ∧
      IsPureLaurent sampleB ∧
      ∀ z : ℂ, ‖z‖ = 1 → |(evalC z sampleB).re| ≤ 1 / 4 := by
  have hIB : C Complex.I * sampleB = C ((8⁻¹ : ℝ) : ℂ) * (T 1 - T (-1)) := by
    rw [sampleB, ← mul_assoc, ← map_mul]
    congr 2
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hI]
  have hIB_coeff : ∀ k : ℤ, (C Complex.I * sampleB).coeff k =
      ((8⁻¹ : ℝ) : ℂ) * ((if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)) := fun k ↦ by
    rw [hIB, LaurentPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_T_eq, coeff_T_eq]
  have hdeg : HasLaurentDegreeLe 1 sampleB := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_sampleB]
    have h1 : k ≠ 1 := by rcases lt_abs.mp hk with h | h <;> omega
    have h2 : k ≠ -1 := by rcases lt_abs.mp hk with h | h <;> omega
    simp [h1, h2]
  have hIreal : IsRealLaurent (C Complex.I * sampleB) := by
    rw [isRealLaurent_iff]
    intro k
    rw [hIB_coeff]
    split_ifs <;> simp
  have hIanti : IsAntiReciprocal (C Complex.I * sampleB) := by
    rw [isAntiReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      hIB_coeff, hIB_coeff]
    by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h2 : k = -1
      · subst h2; simp
      · have h3 : -k ≠ 1 := by omega
        have h4 : -k ≠ -1 := by omega
        simp [h1, h2, h3, h4]
  have hpure : IsPureLaurent sampleB :=
    ⟨isRealOnCircle_of_I_mul_real_antiReciprocal hIreal hIanti, Or.inr ⟨hIreal, hIanti⟩⟩
  refine ⟨hdeg, hIreal, hIanti, hpure, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have heval : evalC z sampleB = (((8 : ℂ) * Complex.I)⁻¹) * (z - z⁻¹) := by
    rw [sampleB, evalC_mul hz0, evalC_C, evalC_sub, evalC_T, evalC_T, zpow_one, zpow_neg_one]
  have hnorm : ‖evalC z sampleB‖ ≤ 1 / 4 := by
    rw [heval, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one,
      show ‖(8 : ℂ)‖ = 8 by norm_num]
    have htri : ‖z - z⁻¹‖ ≤ 2 := by
      calc
        ‖z - z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_inv, hz, inv_one]; norm_num
    linarith
  have hre : |(evalC z sampleB).re| ≤ ‖evalC z sampleB‖ := by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (evalC z sampleB)
  linarith

/-- Joint non-degenerate intended-domain witness for Lemma 4
(`exists_complementing_polynomials_of_isPure`), Theorem 2 (`composition_decomposition` at exact
degree $n = 2$), Section 3.1 (`parity_constraint_decomposition`), and Section 4 Steps 1 and 6
(`step1_rational_approx`, `exists_bit_precision_bound`). -/
theorem witness_complementing_composition_parity :
    let a : ℂ[T;T⁻¹] := C ((4⁻¹ : ℝ) : ℂ) * (T 1 + T (-1))
    let b : ℂ[T;T⁻¹] := C (((8 : ℂ) * Complex.I)⁻¹) * (T 1 - T (-1))
    (∃ (c d : ℂ[T;T⁻¹]) (E₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (φ₀ : ℝ) (φ : Fin 2 → ℝ),
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧
      E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∀ i, IsRankOneProj (P i)) ∧
      prodPrimitive E₀ P = substSq (su2FromPauli a b d c) ∧
      E₀ = expZ (φ₀ / 2) ∧
      ∀ i, P i = expZ (φ i / 2) * projPlus * expZ (-(φ i / 2))) ∧
    (∃ (k : ℕ) (a' b' : ℂ[T;T⁻¹]),
      (2 : ℝ) ^ k ≤ 4 * (1 : ℝ) / (1 / 200 : ℝ) ∧
      HasLaurentDegreeLe 1 a' ∧ HasLaurentDegreeLe 1 b') ∧
    (∃ R : ℕ, (R : ℝ) ≤ (2 * (1 : ℝ) + 5) * Real.logb 2 (80 * (1 : ℝ) / (1 / 200 : ℝ)) + 13) := by
  obtain ⟨ha_deg, _, ha_rec, ha_pure, ha_bnd⟩ := sampleA_props
  obtain ⟨hb_deg, _, hb_Ianti, hb_pure, hb_bnd⟩ := sampleB_props
  have hstrict : ∀ η : ℂ, ‖η‖ = 1 →
      (evalC η sampleA).re ^ 2 + (evalC η sampleB).re ^ 2 < 1 := by
    intro η hη
    have h1 := ha_bnd η hη
    have h2 := hb_bnd η hη
    have hs1 : (evalC η sampleA).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (evalC η sampleB).re ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  -- Invoke Lemma 4
  obtain ⟨c, d, hc_deg, hd_deg, hc_pure, hd_pure, hc_plus, hd_minus, hsum1⟩ :=
    exists_complementing_polynomials_of_isPure ha_deg hb_deg ha_pure hb_pure hstrict
  -- Invoke Step 1 and Step 6 bit-precision bound on the same non-degenerate pair
  obtain ⟨k, a', b', _, hk_le, ha'_deg, hb'_deg, _⟩ :=
    step1_rational_approx (N := 1) le_rfl (ε := 1 / 200) (by norm_num) (by norm_num)
      ha_deg hb_deg ha_pure hb_pure (fun z hz ↦ (hstrict z hz).le)
  obtain ⟨R, hR_le, _⟩ :=
    exists_bit_precision_bound (N := 1) le_rfl (ε := 1 / 200) (by norm_num) (by norm_num)
  -- Build F(z) = a I + b iX + d iY + c iZ ∈ P_1 so F(t^2) ∈ E_2 has exact degree 2 and parity
  have hc_rec : IsReciprocal c := by
    rw [hc_plus]; exact isReciprocal_laurentPlus c
  have hd_anti : IsAntiReciprocal d := by
    rw [hd_minus, isAntiReciprocal_iff, map_mul, LaurentPolynomial.invert_C,
      (isAntiReciprocal_laurentMinus d).invert_eq, mul_neg]
  have hb_anti : IsAntiReciprocal sampleB := by
    rw [isAntiReciprocal_iff]
    have h := hb_Ianti.invert_eq
    rw [map_mul, LaurentPolynomial.invert_C] at h
    have hmul := congr_arg (C (-Complex.I) * ·) h
    simp only [← mul_assoc, ← map_mul, mul_neg, neg_mul, Complex.I_mul_I, neg_neg, map_one,
      one_mul] at hmul
    exact hmul
  have hF_memP : memP 1 (su2FromPauli sampleA sampleB d c) :=
    su2FromPauli_memP ha_deg hb_deg hd_deg hc_deg ha_pure.realOnCircle hb_pure.realOnCircle
      hd_pure.realOnCircle hc_pure.realOnCircle (by linear_combination hsum1)
  have hG_memE : memE 2 (substSq (su2FromPauli sampleA sampleB d c)) :=
    substSq_memE hF_memP
  -- Show substSq commutes with su2FromPauli
  have hG_eq : substSq (su2FromPauli sampleA sampleB d c) =
      su2FromPauli (substSqScalar sampleA) (substSqScalar sampleB)
        (substSqScalar d) (substSqScalar c) := by
    apply eq_of_evalMat_eq_on_circle
    intro t ht
    have ht0 : t ≠ 0 := by intro h; simp [h] at ht
    rw [evalMat_substSq, evalMat_su2FromPauli (pow_ne_zero 2 ht0),
      evalMat_su2FromPauli ht0, evalC_substSqScalar, evalC_substSqScalar,
      evalC_substSqScalar, evalC_substSqScalar]
  have hG_deg : HasMatLaurentDegree 2 (substSq (su2FromPauli sampleA sampleB d c)) := by
    refine ⟨hG_memE.toMemP.degreeLe, Or.inl ?_⟩
    intro h0
    have htr := congr_arg Matrix.trace h0
    rw [coeff_substSq, Nat.cast_ofNat] at htr
    simp only [show (2 : ℤ) ∣ (2 : ℤ) by decide, ↓reduceIte,
      show (2 : ℤ) / 2 = 1 by decide] at htr
    have hcoeff : ((su2FromPauli sampleA sampleB d c).coeff 1).trace =
        2 * sampleA.coeff 1 := by
      rw [coeff_su2FromPauli, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        trace_pauliX, trace_pauliY, trace_pauliZ, Matrix.trace_one]
      simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
      ring
    rw [hcoeff, Matrix.trace_zero, coeff_sampleA] at htr
    norm_num at htr
  -- Invoke Theorem 2
  obtain ⟨⟨⟨E₀, hE₀⟩, P_sub⟩, hEq, _⟩ := composition_decomposition hG_memE hG_deg
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ (P_sub i).1
  have hP : ∀ i, IsRankOneProj (P i) := fun i ↦ (P_sub i).2
  -- Show substSqScalar preserves real-on-circle, reciprocal, anti-reciprocal
  have hss_circle : ∀ {f : ℂ[T;T⁻¹]}, IsRealOnCircle f → IsRealOnCircle (substSqScalar f) := by
    intro f hf
    rw [isRealOnCircle_iff]
    intro z hz
    rw [evalC_substSqScalar]
    exact hf.im_evalC (by rw [norm_pow, hz, one_pow])
  have hss_rec : ∀ {f : ℂ[T;T⁻¹]}, IsReciprocal f → IsReciprocal (substSqScalar f) := by
    intro f hf
    rw [isReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, coeff_substSqScalar, coeff_substSqScalar]
    by_cases h2 : k % 2 = 0
    · have h2' : (-k) % 2 = 0 := by omega
      have hdiv : (-k) / 2 = -(k / 2) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2' h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        hdiv]
      have h := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff (k / 2)) hf.invert_eq
      rwa [LaurentPolynomial.invert_apply] at h
    · have h2' : (-k) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2'), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hss_anti : ∀ {f : ℂ[T;T⁻¹]}, IsAntiReciprocal f → IsAntiReciprocal (substSqScalar f) := by
    intro f hf
    rw [isAntiReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      coeff_substSqScalar, coeff_substSqScalar]
    by_cases h2 : k % 2 = 0
    · have h2' : (-k) % 2 = 0 := by omega
      have hdiv : (-k) / 2 = -(k / 2) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2' h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        hdiv]
      have h := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff (k / 2)) hf.invert_eq
      rwa [LaurentPolynomial.invert_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
    · have h2' : (-k) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2'), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        neg_zero]
  -- Invoke Section 3.1 parity_constraint_decomposition
  obtain ⟨hP_angles, _, φ₀, hφ₀⟩ := parity_constraint_decomposition
    (hss_circle ha_pure.realOnCircle) (hss_circle hb_pure.realOnCircle)
    (hss_circle hd_pure.realOnCircle) (hss_circle hc_pure.realOnCircle)
    (hss_rec ha_rec) (hss_rec hc_rec) (hss_anti hb_anti) (hss_anti hd_anti)
    (by rwa [← hG_eq]) (by rwa [← hG_eq]) hE₀ hP (by simpa [P, ← hG_eq] using hEq)
  choose φ hφ using fun i ↦ (hP_angles i).2
  exact ⟨⟨c, d, E₀, P, φ₀, φ, hsum1, hE₀, hP, hEq, hφ₀, hφ⟩,
    ⟨k, a', b', by simpa using hk_le, ha'_deg, hb'_deg⟩,
    ⟨R, by simpa using hR_le⟩⟩

/-- Joint non-degenerate intended-domain witness for Lemma 5 (`root_separation`),
`step2_root_modulus_bound`, and Section 5's `even_exponent_fejer_riesz` using
$p(z) = \frac{5}{2} - (z + z^{-1})$ (exact root $z_0 = 2$) and $p(z^2)$. -/
theorem witness_root_separation_and_even_fejer_riesz :
    let p : ℂ[T;T⁻¹] := C ((5 / 2 : ℝ) : ℂ) - (T 1 + T (-1))
    evalC 2 p = 0 ∧
      (1 / 2 : ℝ) / (4 * (9 / 2 : ℝ) * (1 : ℝ) ^ 2) ≤ ‖(2 : ℂ) - 1‖ ∧
      ∃ (m : ℕ) (g : ℂ[T;T⁻¹]) (α : ℝ),
        m ≤ 1 ∧ substSqScalar g = substSqScalar p ∧ 0 < α := by
  set p : ℂ[T;T⁻¹] := C ((5 / 2 : ℝ) : ℂ) - (T 1 + T (-1))
  have hp_coeff : ∀ k : ℤ, p.coeff k =
      (if k = 0 then ((5 / 2 : ℝ) : ℂ) else 0) -
        ((if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) := by
    intro k
    dsimp only [p]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, coeff_T_eq, coeff_T_eq]
    simp [eq_comm]
  have hp_degLe : HasLaurentDegreeLe 1 p := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [hp_coeff]
    have h0 : k ≠ 0 := by rcases lt_abs.mp hk with h | h <;> omega
    have h1 : k ≠ 1 := by rcases lt_abs.mp hk with h | h <;> omega
    have h2 : k ≠ -1 := by rcases lt_abs.mp hk with h | h <;> omega
    simp [h0, h1, h2]
  have hp_deg : HasLaurentDegree 1 p := by
    refine ⟨hp_degLe, Or.inl ?_⟩
    rw [hp_coeff]; norm_num
  have hp_real : IsRealLaurent p := by
    rw [isRealLaurent_iff]; intro k; rw [hp_coeff]; split_ifs <;> simp
  have hp_rec : IsReciprocal p := by
    rw [isReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, hp_coeff, hp_coeff]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h2 : k = -1
        · subst h2; simp
        · have h0' : -k ≠ 0 := by omega
          have h1' : -k ≠ 1 := by omega
          have h2' : -k ≠ -1 := by omega
          simp [h0, h1, h2, h0', h1', h2']
  have hp_circle : IsRealOnCircle p := isRealOnCircle_of_isReal_of_isReciprocal hp_real hp_rec
  have hp_bnd : ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 : ℝ) ≤ (evalC z p).re ∧ (evalC z p).re ≤ 9 / 2 := by
    intro z hz
    have heval : evalC z p = ((5 / 2 : ℝ) : ℂ) - (z + z⁻¹) := by
      dsimp only [p]
      rw [evalC_sub, evalC_C, evalC_add, evalC_T, evalC_T, zpow_one, zpow_neg_one]
    have hzinv : z⁻¹ = star z := by
      have hmul : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    have hsum_re : (z + z⁻¹).re = 2 * z.re := by
      rw [hzinv, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hzre_le : |z.re| ≤ 1 := by
      calc
        |z.re| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
        _ = 1 := hz
    have hpre : (evalC z p).re = 5 / 2 - 2 * z.re := by
      rw [heval, Complex.sub_re, Complex.ofReal_re, hsum_re]
    rw [hpre]
    have h1 := (abs_le.mp hzre_le).1
    have h2 := (abs_le.mp hzre_le).2
    constructor <;> linarith
  have hroot2 : evalC 2 p = 0 := by
    dsimp only [p]
    rw [evalC_sub, evalC_C, evalC_add, evalC_T, evalC_T, zpow_one, zpow_neg_one]
    norm_num
  have hsep := root_separation (d := 1) le_rfl hp_circle hp_deg (m := 1 / 2) (M := 9 / 2)
    (by norm_num) hp_bnd (z₀ := 2) (by norm_num) hroot2 (u := 1) (by simp)
  -- Also invoke even_exponent_fejer_riesz on substSqScalar p
  have hq_real : IsRealLaurent (substSqScalar p) := by
    rw [isRealLaurent_iff]; intro k; rw [coeff_substSqScalar]
    split_ifs with h
    · exact hp_real.im_coeff (k / 2)
    · simp
  have hq_rec : IsReciprocal (substSqScalar p) := by
    rw [isReciprocal_iff]; ext k
    rw [LaurentPolynomial.invert_apply, coeff_substSqScalar, coeff_substSqScalar]
    by_cases h2 : k % 2 = 0
    · have h2' : (-k) % 2 = 0 := by omega
      have hdiv : (-k) / 2 = -(k / 2) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2' h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        hdiv]
      have h := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff (k / 2)) hp_rec.invert_eq
      rwa [LaurentPolynomial.invert_apply] at h
    · have h2' : (-k) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2'), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hq_deg : HasLaurentDegreeLe (2 * 1) (substSqScalar p) := by
    rw [hasLaurentDegreeLe_iff]; intro k hk; rw [coeff_substSqScalar]
    split_ifs with h2
    · have hm : (1 : ℤ) < |k / 2| := by
        rcases lt_abs.mp hk with h | h
        · rw [abs_of_nonneg (by omega : 0 ≤ k / 2)]; omega
        · rw [abs_of_neg (by omega : k / 2 < 0)]; omega
      exact hp_degLe.coeff_eq_zero hm
    · rfl
  have hq_even : ∀ k : ℤ, k % 2 ≠ 0 → (substSqScalar p).coeff k = 0 := by
    intro k hk; rw [coeff_substSqScalar]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hq_pos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (evalC z (substSqScalar p)).re := by
    intro z hz
    rw [evalC_substSqScalar]
    linarith [(hp_bnd (z ^ 2) (by rw [norm_pow, hz, one_pow])).1]
  obtain ⟨m, g, α, hm, _, _, _, hgeq, hα, _⟩ :=
    even_exponent_fejer_riesz hq_real hq_rec hq_deg hq_even hq_pos
  exact ⟨hroot2, by simpa using hsep, m, g, α, hm, hgeq, hα⟩

/-- Joint non-degenerate intended-domain witness for Section 5 (`jacobiAnger_truncation_bound`)
at $\tau = 1$, $\varepsilon = 1/8$, $N = 4$, and $z = i \in U(1)$. -/
theorem witness_jacobiAnger_truncation :
    ‖Complex.exp ((1 : ℂ) * (Complex.I - Complex.I⁻¹) / 2) -
      (evalC Complex.I (jacobiAngerPartialA 1 4) +
        Complex.I * evalC Complex.I (jacobiAngerPartialB 1 4))‖ ≤ 1 / 8 := by
  have he : Real.exp 1 * |(1 : ℝ)| ≤ (4 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  exact jacobiAnger_truncation_bound (τ := 1) (ε := 1 / 8) (N := 4) he (by norm_num)
    (z := Complex.I) Complex.norm_I

/-- Joint non-degenerate intended-domain witness for Section 6 Lemma 6 (`approx_inverse_error`
and `approx_inverse_uniform_bound`) at $\kappa = 2$, $\varepsilon = 1/2$, $b = 6$, $b' = 5$,
and $z = i \in U(1)$. -/
theorem witness_matrix_inversion :
    ‖2 * Complex.I / ((2 : ℂ) * (Complex.I - Complex.I⁻¹)) -
      evalC Complex.I (approxInverseLaurent 2 6 5)‖ ≤ 1 / 2 ∧
    ‖evalC Complex.I (approxInverseLaurent 2 6 5)‖ ≤ 2 * (5 : ℝ) / 2 := by
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 < 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hlog16 : Real.log 16 < 14 / 5 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hb : (2 : ℝ) ^ 2 * Real.log (2 / (1 / 2 : ℝ)) ≤ (6 : ℕ) := by
    rw [show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num]; push_cast; linarith
  have hb' : Real.sqrt ((6 : ℕ) * Real.log (8 / (1 / 2 : ℝ))) ≤ (5 : ℕ) := by
    rw [show (8 : ℝ) / (1 / 2 : ℝ) = 16 by norm_num]
    push_cast
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsin : (1 / 2 : ℝ) ≤ ‖(Complex.I - Complex.I⁻¹) / (2 * Complex.I)‖ := by
    have hval : (Complex.I - Complex.I⁻¹) / (2 * Complex.I) = 1 := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      simp [Complex.I_sq]
      norm_num
    rw [hval, norm_one]
    norm_num
  exact ⟨approx_inverse_error (ε := 1 / 2) (κ := 2) (b := 6) (b' := 5)
      (by norm_num) (by norm_num) (by omega) (by omega) hb hb' Complex.norm_I hsin,
    approx_inverse_uniform_bound (κ := 2) (by norm_num) (b := 6) (b' := 5)
      (by omega) Complex.norm_I⟩

/-- Joint non-degenerate intended-domain witness for Appendix A Lemma 7 (`jordans_lemma`,
`jordans_lemma_reflections`, `irreducible_two_dim_reflection_block`, and
`block_encoding_eigenvalue_relation`) on `EuclideanSpace ℂ (Fin 2)` with Pauli reflections
$U_1 = Z$ and $U_2 = X$. -/
theorem witness_jordan_and_block_encoding :
    let U₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ).toLinearMap
    let U₂ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX).toLinearMap
    IsReflection U₁ ∧ IsReflection U₂ ∧
      (∃ L : List (Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
        (∀ W ∈ L, 1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2) ∧ L.foldr (· ⊔ ·) ⊥ = ⊤) ∧
      ∃ (e₀ v₁ v₂ : EuclideanSpace ℂ (Fin 2)) (lam θ : ℝ) (c : ℂ),
        ‖e₀‖ = 1 ∧ projOfReflection U₁ e₀ = e₀ ∧ Real.sin θ = lam ∧
        (projOfReflection U₁ ∘ₗ U₂ ∘ₗ projOfReflection U₁) e₀ = (lam : ℂ) • e₀ ∧
        ‖c‖ = (2⁻¹ : ℝ) ∧ e₀ = c • (v₁ + v₂) := by
  let U₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ).toLinearMap
  let U₂ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX).toLinearMap
  have hsymm : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian →
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).toLinearMap.IsSymmetric := by
    intro M hM x y
    have hstar := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) y x
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose, hM.eq]
    rw [hadj] at hstar
    exact hstar
  have hU₁ : IsReflection U₁ := by
    refine ⟨hsymm pauliZ pauliZ_isHermitian, ?_⟩
    apply LinearMap.ext; intro x
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ)
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ) x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      pauliZ_mul_self, map_one]
    rfl
  have hU₂ : IsReflection U₂ := by
    refine ⟨hsymm pauliX pauliX_isHermitian, ?_⟩
    apply LinearMap.ext; intro x
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX)
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX) x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      pauliX_mul_self, map_one]
    rfl
  have hU_ne : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M ≠ 1 → M ≠ -1 →
      let T := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).toLinearMap
      T ≠ LinearMap.id ∧ T ≠ -LinearMap.id := by
    intro M h1 hm1
    refine ⟨fun h ↦ h1 ?_, fun h ↦ hm1 ?_⟩
    · apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
      rw [map_one]
      apply ContinuousLinearMap.ext; intro x
      exact LinearMap.congr_fun h x
    · apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
      rw [map_neg, map_one]
      apply ContinuousLinearMap.ext; intro x
      exact LinearMap.congr_fun h x
  have hU₁_ne : U₁ ≠ LinearMap.id ∧ U₁ ≠ -LinearMap.id := hU_ne pauliZ
    (fun h ↦ by
      have h11 := congr_fun (congr_fun h 1) 1
      simp [pauliZ_apply] at h11; norm_num at h11)
    (fun h ↦ by
      have h00 := congr_fun (congr_fun h 0) 0
      simp [pauliZ_apply] at h00; norm_num at h00)
  have hU₂_ne : U₂ ≠ LinearMap.id ∧ U₂ ≠ -LinearMap.id := hU_ne pauliX
    (fun h ↦ by
      have h00 := congr_fun (congr_fun h 0) 0
      simp [pauliX_apply] at h00)
    (fun h ↦ by
      have h00 := congr_fun (congr_fun h 0) 0
      simp [pauliX_apply] at h00)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  obtain ⟨L, hLdim, _, _, hLtop⟩ := jordans_lemma_reflections hU₁ hU₂
  obtain ⟨e₀, v₁, v₂, lam, θ, c, he0, hP1, _, _, hsin, hH, hc, hsup, _, _, _, _, _⟩ :=
    block_encoding_eigenvalue_relation hdim hU₁ hU₂ hU₁_ne hU₂_ne
  exact ⟨hU₁, hU₂, ⟨L, hLdim, hLtop⟩, e₀, v₁, v₂, lam, θ, c, he0, hP1, hsin, hH, hc, hsup⟩

end Papers.arxiv_1806_10236
