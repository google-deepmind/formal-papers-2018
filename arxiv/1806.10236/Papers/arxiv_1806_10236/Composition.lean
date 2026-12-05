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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1806_10236.Defs
public import Papers.arxiv_1806_10236.Laurent

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Product Decomposition Theorem (Theorem 2 of `arXiv:1806.10236`)

This module proves Theorem 2 (, `main.tex:268–333`) from Jeongwan Haah,
*Product Decomposition of Periodic Functions in Quantum Signal Processing* (`arXiv:1806.10236`):

- Polynomial unitarity `F * F†(1/t) = I = F†(1/t) * F` and leading-term identities
  `det C_{±n} = 0`, `C_{-n}† C_n = 0 = C_n C_{-n}†` for `F ∈ P_n`;
- Rank-1 projector construction `projOfRankOne C = C† C / Tr(C† C)` and uniqueness of the
  annihilating rank-1 projector;
- `prodPrimitive_memE`, `existsUnique_degree_reduction`, and `composition_decomposition`
  (Theorem 2: existence, uniqueness, explicit formula for `P_n`, and `C_n ≠ 0 ↔ C_{-n} ≠ 0`);
- Embedding `substSq : P_n → E_{2n}` via `t ↦ F(t²)` (`main.tex:276–278`).
-/

public section

namespace Papers.arxiv_1806_10236

open scoped Matrix ComplexConjugate
open LaurentPolynomial

/-! ### Polynomial Unitarity and Leading-Term Identities -/

/-- For any $F \in \mathcal{P}_n$, $F(t) F^\dagger(1/t) = I$ as matrix Laurent polynomials
(`main.tex:263`). -/
theorem mul_matLaurentInvert_conjTranspose_eq_one {n : ℕ}
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : memP n F) :
    F * matLaurentInvert (laurentConjTranspose F) = 1 := by
  apply eq_of_evalMat_eq_on_circle
  intro η hη
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  rw [evalMat_mul hη0, evalMat_matLaurentInvert_conjTranspose_on_circle hη, evalMat_one]
  exact Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup (hF.eval_mem_su2 η hη))

/-- For any $F \in \mathcal{P}_n$, $F^\dagger(1/t) F(t) = I$ as matrix Laurent polynomials
(`main.tex:263`). -/
theorem matLaurentInvert_conjTranspose_mul_eq_one {n : ℕ}
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : memP n F) :
    matLaurentInvert (laurentConjTranspose F) * F = 1 := by
  apply eq_of_evalMat_eq_on_circle
  intro η hη
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  rw [evalMat_mul hη0, evalMat_matLaurentInvert_conjTranspose_on_circle hη, evalMat_one]
  exact Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup (hF.eval_mem_su2 η hη))

/-- Degree bound for `matLaurentInvert (laurentConjTranspose F)`. -/
theorem hasMatLaurentDegreeLe_invert_conjTranspose {n : ℕ}
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : HasMatLaurentDegreeLe n F) :
    HasMatLaurentDegreeLe n (matLaurentInvert (laurentConjTranspose F)) := by
  rw [hasMatLaurentDegreeLe_iff]
  intro k hk
  simp only [coeff_matLaurentInvert, coeff_laurentConjTranspose]
  rw [hF.coeff_eq_zero (by rwa [abs_neg]), Matrix.conjTranspose_zero]

/-- Top coefficient of a product of two scalar Laurent polynomials of degree $\le n$. -/
theorem coeff_mul_two_mul {n : ℕ} {f g : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) (hg : HasLaurentDegreeLe n g) :
    (f * g).coeff (2 * (n : ℤ)) = f.coeff n * g.coeff n := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  by_cases hn : (n : ℤ) ∈ f.coeff.support
  · rw [Finsupp.sum, Finset.sum_eq_single (n : ℤ)]
    · ring_nf
    · intro a _ hane
      by_cases ha : (n : ℤ) < |a|
      · rw [hf.coeff_eq_zero ha, zero_mul]
      · push Not at ha
        have halt : a < (n : ℤ) := lt_of_le_of_ne (abs_le.mp ha).2 hane
        have hb : (n : ℤ) < |-a + 2 * (n : ℤ)| :=
          lt_of_lt_of_le (by linarith) (le_abs_self _)
        rw [hg.coeff_eq_zero hb, mul_zero]
    · intro hnot; exact absurd hn hnot
  · have hfn : f.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [hfn, zero_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hane : a ≠ (n : ℤ) := fun h ↦ hn (h ▸ ha)
    by_cases hgt : (n : ℤ) < |a|
    · rw [hf.coeff_eq_zero hgt, zero_mul]
    · push Not at hgt
      have halt : a < (n : ℤ) := lt_of_le_of_ne (abs_le.mp hgt).2 hane
      have hb : (n : ℤ) < |-a + 2 * (n : ℤ)| :=
        lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [hg.coeff_eq_zero hb, mul_zero]

/-- Bottom coefficient of a product of two scalar Laurent polynomials of degree $\le n$. -/
private theorem coeff_mul_neg_two_mul {n : ℕ} {f g : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) (hg : HasLaurentDegreeLe n g) :
    (f * g).coeff (-(2 * (n : ℤ))) = f.coeff (-(n : ℤ)) * g.coeff (-(n : ℤ)) := by
  have h := coeff_mul_two_mul (hasLaurentDegreeLe_invert hf) (hasLaurentDegreeLe_invert hg)
  rw [← map_mul, LaurentPolynomial.invert_apply, LaurentPolynomial.invert_apply,
    LaurentPolynomial.invert_apply] at h
  exact h

/-- Top coefficient of a product of two matrix Laurent polynomials of degree $\le n$. -/
theorem coeff_mat_mul_two_mul {n : ℕ}
    {F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : HasMatLaurentDegreeLe n F) (hG : HasMatLaurentDegreeLe n G) :
    (F * G).coeff (2 * (n : ℤ)) = F.coeff n * G.coeff n := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  by_cases hn : (n : ℤ) ∈ F.coeff.support
  · rw [Finsupp.sum, Finset.sum_eq_single (n : ℤ)]
    · ring_nf
    · intro a _ hane
      by_cases ha : (n : ℤ) < |a|
      · rw [hF.coeff_eq_zero ha, zero_mul]
      · push Not at ha
        have halt : a < (n : ℤ) := lt_of_le_of_ne (abs_le.mp ha).2 hane
        have hb : (n : ℤ) < |-a + 2 * (n : ℤ)| :=
          lt_of_lt_of_le (by linarith) (le_abs_self _)
        rw [hG.coeff_eq_zero hb, mul_zero]
    · intro hnot; exact absurd hn hnot
  · have hFn : F.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [hFn, zero_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hane : a ≠ (n : ℤ) := fun h ↦ hn (h ▸ ha)
    by_cases hgt : (n : ℤ) < |a|
    · rw [hF.coeff_eq_zero hgt, zero_mul]
    · push Not at hgt
      have halt : a < (n : ℤ) := lt_of_le_of_ne (abs_le.mp hgt).2 hane
      have hb : (n : ℤ) < |-a + 2 * (n : ℤ)| :=
        lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [hG.coeff_eq_zero hb, mul_zero]

/-- For $F \in \mathcal{P}_n$ with $n > 0$, $\det C_n = 0$ and $\det C_{-n} = 0$ (`main.tex:299`).
-/
theorem det_coeff_leading_eq_zero {n : ℕ} (hn : 0 < n)
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : memP n F) :
    (F.coeff n).det = 0 ∧ (F.coeff (-(n : ℤ))).det = 0 := by
  set D : ℂ[T;T⁻¹] :=
    entryLaurent F 0 0 * entryLaurent F 1 1 - entryLaurent F 0 1 * entryLaurent F 1 0
  have hD : D = 1 := by
    apply eq_of_evalC_eq_on_circle
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hdet1 : (evalMat η F).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (hF.eval_mem_su2 η hη)).2
    rw [evalC_one, ← hdet1, Matrix.det_fin_two, evalC_sub, evalC_mul hη0, evalC_mul hη0]
    simp only [evalMat_apply]
  have hdeg : ∀ i j : Fin 2, HasLaurentDegreeLe n (entryLaurent F i j) := by
    intro i j
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_entryLaurent, hF.degreeLe.coeff_eq_zero hk]
    rfl
  constructor
  · have h2n : D.coeff (2 * (n : ℤ)) = (1 : ℂ[T;T⁻¹]).coeff (2 * (n : ℤ)) :=
      congr_arg (fun p : ℂ[T;T⁻¹] ↦ p.coeff (2 * (n : ℤ))) hD
    have h1 : (1 : ℂ[T;T⁻¹]).coeff (2 * (n : ℤ)) = 0 := by
      have hne : 2 * (n : ℤ) ≠ 0 := by omega
      change (LaurentPolynomial.C (1 : ℂ)).coeff (2 * (n : ℤ)) = 0
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [h1] at h2n
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_mul_two_mul (hdeg 0 0) (hdeg 1 1), coeff_mul_two_mul (hdeg 0 1) (hdeg 1 0)] at h2n
    simpa [Matrix.det_fin_two] using h2n
  · have h2n : D.coeff (-(2 * (n : ℤ))) = (1 : ℂ[T;T⁻¹]).coeff (-(2 * (n : ℤ))) :=
      congr_arg (fun p : ℂ[T;T⁻¹] ↦ p.coeff (-(2 * (n : ℤ)))) hD
    have h1 : (1 : ℂ[T;T⁻¹]).coeff (-(2 * (n : ℤ))) = 0 := by
      have hne : -(2 * (n : ℤ)) ≠ 0 := by omega
      change (LaurentPolynomial.C (1 : ℂ)).coeff (-(2 * (n : ℤ))) = 0
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [h1] at h2n
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_mul_neg_two_mul (hdeg 0 0) (hdeg 1 1),
      coeff_mul_neg_two_mul (hdeg 0 1) (hdeg 1 0)] at h2n
    simpa [Matrix.det_fin_two] using h2n

/-- For $F \in \mathcal{P}_n$ with $n > 0$, $C_{-n}^\dagger C_n = 0$ and $C_n C_{-n}^\dagger = 0$
(`main.tex:305`). -/
theorem leading_coeff_ortho {n : ℕ} (hn : 0 < n)
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : memP n F) :
    (F.coeff (-(n : ℤ)))ᴴ * F.coeff n = 0 ∧ F.coeff n * (F.coeff (-(n : ℤ)))ᴴ = 0 := by
  have hGdeg := hasMatLaurentDegreeLe_invert_conjTranspose hF.degreeLe
  have hne : 2 * (n : ℤ) ≠ 0 := by omega
  have h1zero : (1 : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]).coeff (2 * (n : ℤ)) = 0 := by
    change (LaurentPolynomial.C (1 : Matrix (Fin 2) (Fin 2) ℂ)).coeff (2 * (n : ℤ)) = 0
    rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  constructor
  · have h := congr_arg (fun H : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] ↦ H.coeff (2 * (n : ℤ)))
      (matLaurentInvert_conjTranspose_mul_eq_one hF)
    rw [coeff_mat_mul_two_mul hGdeg hF.degreeLe, h1zero, coeff_matLaurentInvert,
      coeff_laurentConjTranspose] at h
    exact h
  · have h := congr_arg (fun H : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] ↦ H.coeff (2 * (n : ℤ)))
      (mul_matLaurentInvert_conjTranspose_eq_one hF)
    rw [coeff_mat_mul_two_mul hF.degreeLe hGdeg, h1zero, coeff_matLaurentInvert,
      coeff_laurentConjTranspose] at h
    exact h

/-! ### Rank-1 Projector Construction from a Singular $2 \times 2$ Matrix -/

/-- Trace of $C^\dagger C$ equals the squared Frobenius norm $\sum_{i,j} |C_{ij}|^2$. -/
theorem trace_conjTranspose_mul_self_eq_sum (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (Cᴴ * C).trace =
      ((‖C 0 0‖ ^ 2 + ‖C 0 1‖ ^ 2 + ‖C 1 0‖ ^ 2 + ‖C 1 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
  have hsq : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hsq, hsq, hsq]
  push_cast
  ring

/-- For any nonzero $2 \times 2$ matrix $C$, $\mathrm{Tr}(C^\dagger C) \neq 0$ and its real part
is strictly positive. -/
theorem trace_conjTranspose_mul_self_pos {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C ≠ 0) :
    0 < (Cᴴ * C).trace.re ∧ (Cᴴ * C).trace ≠ 0 := by
  have hsum := trace_conjTranspose_mul_self_eq_sum C
  have hpos : 0 < ‖C 0 0‖ ^ 2 + ‖C 0 1‖ ^ 2 + ‖C 1 0‖ ^ 2 + ‖C 1 1‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hs00 : 0 ≤ ‖C 0 0‖ ^ 2 := sq_nonneg _
    have hs01 : 0 ≤ ‖C 0 1‖ ^ 2 := sq_nonneg _
    have hs10 : 0 ≤ ‖C 1 0‖ ^ 2 := sq_nonneg _
    have hs11 : 0 ≤ ‖C 1 1‖ ^ 2 := sq_nonneg _
    have h00 : ‖C 0 0‖ = 0 := by nlinarith [norm_nonneg (C 0 0)]
    have h01 : ‖C 0 1‖ = 0 := by nlinarith [norm_nonneg (C 0 1)]
    have h10 : ‖C 1 0‖ = 0 := by nlinarith [norm_nonneg (C 1 0)]
    have h11 : ‖C 1 1‖ = 0 := by nlinarith [norm_nonneg (C 1 1)]
    apply hC
    ext i j
    fin_cases i <;> fin_cases j <;> simp [norm_eq_zero.mp h00, norm_eq_zero.mp h01,
      norm_eq_zero.mp h10, norm_eq_zero.mp h11]
  rw [hsum, Complex.ofReal_re]
  exact ⟨hpos, Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩

/-- If $A^\dagger A = 0$ for a $2 \times 2$ matrix $A$, then $A = 0$. -/
theorem eq_zero_of_conjTranspose_mul_self_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Aᴴ * A = 0) : A = 0 := by
  by_contra hne
  have hpos := (trace_conjTranspose_mul_self_pos hne).2
  rw [h, Matrix.trace_zero] at hpos
  exact hpos rfl

/-- The normalized projector $C^\dagger C / \mathrm{Tr}(C^\dagger C)$ (`main.tex:272`). -/
noncomputable def projOfRankOne (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Cᴴ * C).trace)⁻¹ • (Cᴴ * C)

/-- Scaling identity $\mathrm{Tr}(C^\dagger C) \cdot \mathrm{projOfRankOne}(C) = C^\dagger C$
for nonzero $C$. -/
theorem trace_smul_projOfRankOne {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C ≠ 0) :
    (Cᴴ * C).trace • projOfRankOne C = Cᴴ * C := by
  have htr : (Cᴴ * C).trace ≠ 0 := (trace_conjTranspose_mul_self_pos hC).2
  rw [projOfRankOne, smul_smul, mul_inv_cancel₀ htr, one_smul]

/-- If $C \neq 0$ and $\det C = 0$, then `projOfRankOne C` is a rank-1 orthogonal projector. -/
theorem isRankOneProj_projOfRankOne {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ≠ 0) (hdet : C.det = 0) : IsRankOneProj (projOfRankOne C) := by
  set M := Cᴴ * C
  have htr_ne : M.trace ≠ 0 := (trace_conjTranspose_mul_self_pos hC).2
  have htr_real : star M.trace = M.trace := by
    rw [trace_conjTranspose_mul_self_eq_sum C, Complex.star_def, Complex.conj_ofReal]
  have hdetM : M.det = 0 := by rw [Matrix.det_mul, hdet, mul_zero]
  have hCH : M * M = M.trace • M := by
    have hch : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b
      rw [Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    rw [hch, hdetM, zero_smul, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, projOfRankOne, Matrix.conjTranspose_smul, star_inv₀, htr_real,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [projOfRankOne, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCH, smul_smul]
    congr 1
    change M.trace⁻¹ * M.trace⁻¹ * M.trace = M.trace⁻¹
    field_simp [htr_ne]
  · rw [projOfRankOne, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- If $C \neq 0$ and $\det C = 0$, then $C (I - \mathrm{projOfRankOne}(C)) = 0$. -/
theorem mul_one_sub_projOfRankOne {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ≠ 0) (hdet : C.det = 0) : C * (1 - projOfRankOne C) = 0 := by
  set P := projOfRankOne C
  have hP : IsRankOneProj P := isRankOneProj_projOfRankOne hC hdet
  have hCC : Cᴴ * C = (Cᴴ * C).trace • P := (trace_smul_projOfRankOne hC).symm
  apply eq_zero_of_conjTranspose_mul_self_eq_zero
  calc
    (C * (1 - P))ᴴ * (C * (1 - P))
      = (1 - P)ᴴ * (Cᴴ * C) * (1 - P) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (1 - P) * ((Cᴴ * C).trace • P) * (1 - P) := by
          rw [(isRankOneProj_one_sub hP).isHermitian.eq]
          conv_lhs => rw [hCC]
    _ = (Cᴴ * C).trace • (((1 - P) * P) * (1 - P)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = 0 := by
          have h0 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.mul_self, sub_self]
          rw [h0, zero_mul, smul_zero]

/-- Two rank-1 orthogonal projectors on $\mathbb{C}^2$ whose product is zero are complementary. -/
theorem eq_one_sub_of_mul_eq_zero {P K : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsRankOneProj P) (hK : IsRankOneProj K) (hPK : P * K = 0) : K = 1 - P := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
  obtain ⟨v, hv, rfl⟩ := (isRankOneProj_iff_bloch K).mp hK
  have htr : (((2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli v))).trace =
      0 := by rw [hPK, Matrix.trace_zero]
  have htr2 : (((2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli v))).trace =
      (2⁻¹ : ℂ) * (1 + ((u ⬝ᵥ v : ℝ) : ℂ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, add_mul, mul_add, mul_add,
      one_mul, mul_one, one_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, TauCeti.trace_pauli, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
    simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, zero_add, smul_eq_mul]
    ring
  rw [htr2] at htr
  have huv : u ⬝ᵥ v = -1 := by
    have hre := congr_arg Complex.re htr
    have h2 : ((2⁻¹ : ℂ) * (1 + ((u ⬝ᵥ v : ℝ) : ℂ))).re = (1 + u ⬝ᵥ v) / 2 := by
      have h2r : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h2r, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      ring
    rw [h2, Complex.zero_re] at hre
    linarith
  have hvu : v = -u := by
    have hsum : (u + v) ⬝ᵥ (u + v) = 0 := by
      simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three] at hu hv huv ⊢
      linarith
    simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three] at hsum
    have h0 : u 0 + v 0 = 0 := by
      nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    have h1 : u 1 + v 1 = 0 := by
      nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    have h2 : u 2 + v 2 = 0 := by
      nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    ext i
    fin_cases i <;> simp <;> linarith
  rw [hvu, map_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- Uniqueness of the rank-1 orthogonal projector annihilating a nonzero singular $2 \times 2$
matrix (`main.tex:311`). -/
theorem eq_one_sub_projOfRankOne_of_mul_eq_zero {C K : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ≠ 0) (hdet : C.det = 0) (hK : IsRankOneProj K) (hCK : C * K = 0) :
    K = 1 - projOfRankOne C := by
  have hP := isRankOneProj_projOfRankOne hC hdet
  have hPK : projOfRankOne C * K = 0 := by
    rw [projOfRankOne, Matrix.smul_mul, Matrix.mul_assoc, hCK, Matrix.mul_zero, smul_zero]
  exact eq_one_sub_of_mul_eq_zero hP hK hPK

/-! ### Degree-Reduction Step and Theorem 2 -/

/-- Closure of $\mathcal{E}_n$ under right-multiplication by a primitive matrix. -/
theorem memE_mul_primitiveMatrix {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hF : memE n F) (hP : IsRankOneProj P) :
    memE (n + 1) (F * primitiveMatrix P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hasMatLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_mul_primitiveMatrix]
    have h1 : (n : ℤ) < |k - 1| := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have htri : |k| ≤ |k - 1| + 1 := by simpa using abs_add_le (k - 1) (1 : ℤ)
      linarith
    have h2 : (n : ℤ) < |k + 1| := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have htri : |k| ≤ |k + 1| + 1 := by simpa using abs_add_le (k + 1) (-1 : ℤ)
      linarith
    rw [hF.toMemP.degreeLe.coeff_eq_zero h1, hF.toMemP.degreeLe.coeff_eq_zero h2,
      zero_mul, zero_mul, add_zero]
  · intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    rw [evalMat_mul hη0]
    exact Submonoid.mul_mem _ (hF.toMemP.eval_mem_su2 η hη)
      ((primitiveMatrix_memE hP).toMemP.eval_mem_su2 η hη)
  · intro k hk
    rw [coeff_mul_primitiveMatrix]
    have h1 : -((n + 1 : ℕ) : ℤ) + k - 1 = -(n : ℤ) + (k - 2) := by omega
    have h2 : -((n + 1 : ℕ) : ℤ) + k + 1 = -(n : ℤ) + k := by omega
    have hodd : Odd (k - 2) := by
      obtain ⟨m, rfl⟩ := hk
      exact ⟨m - 1, by ring⟩
    rw [h1, h2, hF.coeff_odd_eq_zero (k - 2) hodd, hF.coeff_odd_eq_zero k hk,
      zero_mul, zero_mul, add_zero]

/-- Forward part of Theorem 2 (, `main.tex:269`): any product
$E_0 E_{P_1}(t) \cdots E_{P_n}(t)$ with $E_0 \in SU(2)$ and rank-1 orthogonal projectors $P_j$
belongs to $\mathcal{E}_n$. -/
theorem prodPrimitive_memE {n : ℕ} {E₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hE₀ : E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {P : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ i, IsRankOneProj (P i)) :
    memE n (prodPrimitive E₀ P) := by
  induction n with
  | zero =>
    rw [prodPrimitive_zero, memE_zero_iff]
    exact ⟨E₀, hE₀, rfl⟩
  | succ m ih =>
    rw [prodPrimitive_succ]
    exact memE_mul_primitiveMatrix (ih (fun i ↦ hP i.castSucc)) (hP (Fin.last m))

/-- Degree bound for any `prodPrimitive E₀ P`. -/
theorem hasMatLaurentDegreeLe_prodPrimitive (E₀ : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    HasMatLaurentDegreeLe n (prodPrimitive E₀ P) := by
  induction n with
  | zero =>
    rw [hasMatLaurentDegreeLe_iff]
    intro k hk
    rw [prodPrimitive_zero, LaurentPolynomial.C_apply]
    have hne : k ≠ 0 := by intro h; subst h; simp at hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  | succ r ihr =>
    rw [hasMatLaurentDegreeLe_iff]
    intro k hk
    rw [prodPrimitive_succ, coeff_mul_primitiveMatrix]
    have h1 : (r : ℤ) < |k - 1| := by
      have : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
      have htri : |k| ≤ |k - 1| + 1 := by simpa using abs_add_le (k - 1) (1 : ℤ)
      linarith
    have h2 : (r : ℤ) < |k + 1| := by
      have : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
      have htri : |k| ≤ |k + 1| + 1 := by simpa using abs_add_le (k + 1) (-1 : ℤ)
      linarith
    rw [(ihr (fun i ↦ P i.castSucc)).coeff_eq_zero h1,
      (ihr (fun i ↦ P i.castSucc)).coeff_eq_zero h2, zero_mul, zero_mul, add_zero]

/-- Leading coefficients of `prodPrimitive E₀ P`: $C_n = E_0 P_1 \cdots P_n$ and
$C_{-n} = E_0 (I-P_1) \cdots (I-P_n)$ (`main.tex:329, 332, 896`). -/
theorem coeff_leading_prodPrimitive (E₀ : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodPrimitive E₀ P).coeff n = E₀ * (List.ofFn P).prod ∧
      (prodPrimitive E₀ P).coeff (-(n : ℤ)) = E₀ * (List.ofFn (fun i ↦ 1 - P i)).prod := by
  induction n with
  | zero =>
    simp [prodPrimitive_zero]
  | succ m ih =>
    have hdeg := hasMatLaurentDegreeLe_prodPrimitive E₀ (fun i : Fin m ↦ P i.castSucc)
    obtain ⟨ihpos, ihneg⟩ := ih (fun i : Fin m ↦ P i.castSucc)
    constructor
    · rw [prodPrimitive_succ, coeff_mul_primitiveMatrix]
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hadd : (m : ℤ) < |((m + 1 : ℕ) : ℤ) + 1| := by
        rw [abs_of_nonneg (by omega)]; omega
      rw [hsub, hdeg.coeff_eq_zero hadd, zero_mul, add_zero, ihpos, List.ofFn_succ',
        List.prod_concat, Matrix.mul_assoc]
    · rw [prodPrimitive_succ, coeff_mul_primitiveMatrix]
      have hadd : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      have hsub : (m : ℤ) < |-((m + 1 : ℕ) : ℤ) - 1| := by
        rw [abs_of_neg (by omega)]; omega
      rw [hadd, hdeg.coeff_eq_zero hsub, zero_mul, zero_add, ihneg, List.ofFn_succ',
        List.prod_concat, Matrix.mul_assoc]

/-- Exact Frobenius-norm-squared formula for a product of rank-1 projectors. -/
private theorem prod_proj_conjTranspose_mul {n : ℕ}
    (P : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ i, IsRankOneProj (P i)) :
    ∃ s : ℂ, (List.ofFn P).prodᴴ * (List.ofFn P).prod = s • P (Fin.last n) ∧
      (List.ofFn (fun i ↦ 1 - P i)).prodᴴ * (List.ofFn (fun i ↦ 1 - P i)).prod =
        s • (1 - P (Fin.last n)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · simp [(hP 0).isHermitian.eq, (hP 0).mul_self]
    · simp [(isRankOneProj_one_sub (hP 0)).isHermitian.eq,
        (isRankOneProj_one_sub (hP 0)).mul_self]
  | succ m ih =>
    obtain ⟨s, hsP, hsQ⟩ := ih (fun i : Fin (m + 1) ↦ P i.castSucc) (fun i ↦ hP i.castSucc)
    set Pm := P (Fin.last m).castSucc
    set Plast := P (Fin.last (m + 1))
    have hPm : IsRankOneProj Pm := hP _
    have hPlast : IsRankOneProj Plast := hP _
    refine ⟨s * (Plast * Pm).trace, ?_, ?_⟩
    · rw [List.ofFn_succ', List.prod_concat, Matrix.conjTranspose_mul, hPlast.isHermitian.eq]
      calc
        Plast * (List.ofFn (fun i : Fin (m + 1) ↦ P i.castSucc)).prodᴴ *
            ((List.ofFn (fun i : Fin (m + 1) ↦ P i.castSucc)).prod * Plast)
          = Plast * ((List.ofFn (fun i : Fin (m + 1) ↦ P i.castSucc)).prodᴴ *
              (List.ofFn (fun i : Fin (m + 1) ↦ P i.castSucc)).prod) * Plast := by
                simp only [Matrix.mul_assoc]
        _ = Plast * (s • Pm) * Plast := by rw [hsP]
        _ = s • (Plast * Pm * Plast) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (s * (Plast * Pm).trace) • Plast := by
              rw [rankOneProj_mul_mul hPlast hPm, smul_smul]
    · rw [List.ofFn_succ', List.prod_concat, Matrix.conjTranspose_mul,
        (isRankOneProj_one_sub hPlast).isHermitian.eq]
      calc
        (1 - Plast) * (List.ofFn (fun i : Fin (m + 1) ↦ 1 - P i.castSucc)).prodᴴ *
            ((List.ofFn (fun i : Fin (m + 1) ↦ 1 - P i.castSucc)).prod * (1 - Plast))
          = (1 - Plast) * ((List.ofFn (fun i : Fin (m + 1) ↦ 1 - P i.castSucc)).prodᴴ *
              (List.ofFn (fun i : Fin (m + 1) ↦ 1 - P i.castSucc)).prod) * (1 - Plast) := by
                simp only [Matrix.mul_assoc]
        _ = (1 - Plast) * (s • (1 - Pm)) * (1 - Plast) := by rw [hsQ]
        _ = s • ((1 - Plast) * (1 - Pm) * (1 - Plast)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (s * (Plast * Pm).trace) • (1 - Plast) := by
              rw [rankOneProj_mul_mul (isRankOneProj_one_sub hPlast) (isRankOneProj_one_sub hPm),
                trace_one_sub_mul_one_sub hPlast hPm, smul_smul]

/-- Key induction step of Theorem 2 (`main.tex:286–325`): for every $F \in \mathcal{E}_{n+1}$ of
degree $n + 1$, there is a unique rank-1 orthogonal projector $K$ such that
$F(t) E_K(t) \in \mathcal{E}_n$. -/
theorem existsUnique_degree_reduction {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : memE (n + 1) F) (hdeg : HasMatLaurentDegree (n + 1) F) :
    ∃! K : Matrix (Fin 2) (Fin 2) ℂ,
      IsRankOneProj K ∧ memE n (F * primitiveMatrix K) := by
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨hdet_pos, hdet_neg⟩ := det_coeff_leading_eq_zero hn_pos hF.toMemP
  obtain ⟨_, hortho2⟩ := leading_coeff_ortho hn_pos hF.toMemP
  have hmem_of_ann : ∀ K : Matrix (Fin 2) (Fin 2) ℂ, IsRankOneProj K →
      F.coeff (n + 1 : ℕ) * K = 0 → F.coeff (-((n + 1 : ℕ) : ℤ)) * (1 - K) = 0 →
      memE n (F * primitiveMatrix K) := by
    intro K hK hpos hneg
    have hE2 := memE_mul_primitiveMatrix hF hK
    refine ⟨⟨?_, hE2.toMemP.eval_mem_su2⟩, ?_⟩
    · rw [hasMatLaurentDegreeLe_iff]
      intro k hk
      by_cases hgt : ((n + 2 : ℕ) : ℤ) < |k|
      · exact hE2.toMemP.degreeLe.coeff_eq_zero hgt
      · push Not at hgt
        by_cases hkn2 : k = ((n + 2 : ℕ) : ℤ)
        · subst hkn2
          rw [coeff_mul_primitiveMatrix]
          have hsub : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
          have hadd : ((n + 1 : ℕ) : ℤ) < |((n + 2 : ℕ) : ℤ) + 1| := by
            rw [abs_of_nonneg (by omega)]; omega
          rw [hsub, hpos, hF.toMemP.degreeLe.coeff_eq_zero hadd, zero_mul, add_zero]
        · by_cases hknm2 : k = -((n + 2 : ℕ) : ℤ)
          · subst hknm2
            rw [coeff_mul_primitiveMatrix]
            have hadd : -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by omega
            have hsub : ((n + 1 : ℕ) : ℤ) < |-((n + 2 : ℕ) : ℤ) - 1| := by
              rw [abs_of_neg (by omega)]; omega
            rw [hadd, hneg, hF.toMemP.degreeLe.coeff_eq_zero hsub, zero_mul, zero_add]
          · have habs : |k| = ((n + 1 : ℕ) : ℤ) := by
              rcases le_or_gt 0 k with h0 | h0
              · rw [abs_of_nonneg h0] at hk hgt ⊢; omega
              · rw [abs_of_neg h0] at hk hgt ⊢; omega
            have hpar : Odd (k + ((n + 2 : ℕ) : ℤ)) := by
              rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
              · exact ⟨n + 1, by omega⟩
              · exact ⟨0, by omega⟩
            have hk_eq : k = -((n + 2 : ℕ) : ℤ) + (k + ((n + 2 : ℕ) : ℤ)) := by ring
            rw [hk_eq]
            exact hE2.coeff_odd_eq_zero _ hpar
    · intro k hk
      have hshift : -(n : ℤ) + k = -((n + 2 : ℕ) : ℤ) + (k + 2) := by omega
      have hk2 : Odd (k + 2) := by
        obtain ⟨m, rfl⟩ := hk
        exact ⟨m + 1, by ring⟩
      rw [hshift]
      exact hE2.coeff_odd_eq_zero _ hk2
  have hiff : ∀ K : Matrix (Fin 2) (Fin 2) ℂ, IsRankOneProj K →
      (memE n (F * primitiveMatrix K) ↔
        F.coeff (n + 1 : ℕ) * K = 0 ∧ F.coeff (-((n + 1 : ℕ) : ℤ)) * (1 - K) = 0) := by
    intro K hK
    constructor
    · intro hred
      constructor
      · have h2 := hred.toMemP.degreeLe.coeff_eq_zero (k := ((n + 2 : ℕ) : ℤ))
          (by rw [abs_of_nonneg (by omega)]; omega)
        rw [coeff_mul_primitiveMatrix] at h2
        have hsub : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
        have hadd : ((n + 1 : ℕ) : ℤ) < |((n + 2 : ℕ) : ℤ) + 1| := by
          rw [abs_of_nonneg (by omega)]; omega
        rw [hsub, hF.toMemP.degreeLe.coeff_eq_zero hadd, zero_mul, add_zero] at h2
        exact h2
      · have h2 := hred.toMemP.degreeLe.coeff_eq_zero (k := -((n + 2 : ℕ) : ℤ))
          (by rw [abs_of_neg (by omega)]; omega)
        rw [coeff_mul_primitiveMatrix] at h2
        have hadd : -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by omega
        have hsub : ((n + 1 : ℕ) : ℤ) < |-((n + 2 : ℕ) : ℤ) - 1| := by
          rw [abs_of_neg (by omega)]; omega
        rw [hadd, hF.toMemP.degreeLe.coeff_eq_zero hsub, zero_mul, zero_add] at h2
        exact h2
    · rintro ⟨hp, hn⟩
      exact hmem_of_ann K hK hp hn
  rcases hdeg.leading_ne_zero with hpos_ne | hneg_ne
  · set P := projOfRankOne (F.coeff (n + 1 : ℕ))
    have hP : IsRankOneProj P := isRankOneProj_projOfRankOne hpos_ne hdet_pos
    have hK : IsRankOneProj (1 - P) := isRankOneProj_one_sub hP
    refine ⟨1 - P, ⟨hK, (hiff (1 - P) hK).mpr ⟨mul_one_sub_projOfRankOne hpos_ne hdet_pos, ?_⟩⟩, ?_⟩
    · rw [sub_sub_cancel]
      dsimp only [P]
      rw [projOfRankOne, Matrix.mul_smul, ← Matrix.mul_assoc]
      have hadj : F.coeff (-((n + 1 : ℕ) : ℤ)) * (F.coeff (n + 1 : ℕ))ᴴ = 0 := by
        have h := congr_arg Matrix.conjTranspose hortho2
        simpa [Matrix.conjTranspose_mul] using h
      rw [hadj, zero_mul, smul_zero]
    · rintro K' ⟨hK', hred'⟩
      exact eq_one_sub_projOfRankOne_of_mul_eq_zero hpos_ne hdet_pos hK'
        ((hiff K' hK').mp hred').1
  · set K := projOfRankOne (F.coeff (-((n + 1 : ℕ) : ℤ)))
    have hK : IsRankOneProj K := isRankOneProj_projOfRankOne hneg_ne hdet_neg
    refine ⟨K, ⟨hK, (hiff K hK).mpr ⟨?_, mul_one_sub_projOfRankOne hneg_ne hdet_neg⟩⟩, ?_⟩
    · dsimp only [K]
      rw [projOfRankOne, Matrix.mul_smul, ← Matrix.mul_assoc, hortho2, zero_mul, smul_zero]
    · rintro K' ⟨hK', hred'⟩
      have h1K' := eq_one_sub_projOfRankOne_of_mul_eq_zero hneg_ne hdet_neg
        (isRankOneProj_one_sub hK') ((hiff K' hK').mp hred').2
      have h := congr_arg (fun X ↦ 1 - X) h1K'
      simpa [K] using h

/-- After degree reduction of a degree-$(n+1)$ element of $\mathcal{E}_{n+1}$, the result
necessarily has exact degree $n$. -/
theorem hasMatLaurentDegree_of_degree_reduction {n : ℕ}
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} {K : Matrix (Fin 2) (Fin 2) ℂ}
    (hdeg : HasMatLaurentDegree (n + 1) F) (hK : IsRankOneProj K)
    (hred : memE n (F * primitiveMatrix K)) :
    HasMatLaurentDegree n (F * primitiveMatrix K) := by
  refine ⟨hred.toMemP.degreeLe, ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hpos0, hneg0⟩ := hboth
  have hGdeg : ∀ k : ℤ, (n : ℤ) - 1 < |k| → (F * primitiveMatrix K).coeff k = 0 := by
    intro k hk
    by_cases hgt : (n : ℤ) < |k|
    · exact hred.toMemP.degreeLe.coeff_eq_zero hgt
    · push Not at hgt
      have habs : |k| = (n : ℤ) := by omega
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · exact hpos0
      · exact hneg0
  have hF_eq : F = (F * primitiveMatrix K) * primitiveMatrix (1 - K) := by
    rw [mul_assoc, primitiveMatrix_mul_one_sub hK, mul_one]
  have hFpos : F.coeff ((n + 1 : ℕ) : ℤ) = 0 := by
    rw [hF_eq, coeff_mul_primitiveMatrix]
    have h1 : (n : ℤ) - 1 < |((n + 1 : ℕ) : ℤ) - 1| := by
      rw [abs_of_nonneg (by omega)]; omega
    have h2 : (n : ℤ) - 1 < |((n + 1 : ℕ) : ℤ) + 1| := by
      rw [abs_of_nonneg (by omega)]; omega
    rw [hGdeg _ h1, hGdeg _ h2, zero_mul, zero_mul, add_zero]
  have hFneg : F.coeff (-((n + 1 : ℕ) : ℤ)) = 0 := by
    rw [hF_eq, coeff_mul_primitiveMatrix]
    have h1 : (n : ℤ) - 1 < |-((n + 1 : ℕ) : ℤ) - 1| := by
      rw [abs_of_neg (by omega)]; omega
    have h2 : (n : ℤ) - 1 < |-((n + 1 : ℕ) : ℤ) + 1| := by
      rw [abs_of_nonpos (by omega)]; omega
    rw [hGdeg _ h1, hGdeg _ h2, zero_mul, zero_mul, add_zero]
  rcases hdeg.leading_ne_zero with h1 | h2
  · exact h1 hFpos
  · exact h2 hFneg

/-- **Theorem 2** (, `main.tex:268–273`): every $F \in \mathcal{E}_n$
of degree $n$ has a unique decomposition $F(t) = E_0 E_{P_1}(t) \cdots E_{P_n}(t)$ into a unitary
$E_0 \in SU(2)$ and rank-1 orthogonal projectors $P_1, \ldots, P_n$. -/
theorem composition_decomposition {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : memE n F) (hdeg : HasMatLaurentDegree n F) :
    ∃! x : { E₀ : Matrix (Fin 2) (Fin 2) ℂ // E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ } ×
        (Fin n → { P : Matrix (Fin 2) (Fin 2) ℂ // IsRankOneProj P }),
      prodPrimitive x.1.1 (fun i ↦ (x.2 i).1) = F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨U, hU, rfl⟩ := (memE_zero_iff F).mp hF
    refine ⟨(⟨U, hU⟩, Fin.elim0), by simp, ?_⟩
    rintro ⟨⟨E₀, hE₀⟩, P⟩ hEq
    simp only [prodPrimitive_zero] at hEq
    have hE : E₀ = U := by
      have := congr_arg (fun H : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] ↦ H.coeff 0) hEq
      simpa using this
    apply Prod.ext
    · exact Subtype.ext hE
    · funext i; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨K, ⟨hK, hred⟩, hKuniq⟩ := existsUnique_degree_reduction hF hdeg
    have hdegG : HasMatLaurentDegree m (F * primitiveMatrix K) :=
      hasMatLaurentDegree_of_degree_reduction hdeg hK hred
    obtain ⟨⟨E₀, Ps⟩, hGeq, hGuniq⟩ := ih hred hdegG
    let Pfull : Fin (m + 1) → { P : Matrix (Fin 2) (Fin 2) ℂ // IsRankOneProj P } :=
      Fin.snoc Ps ⟨1 - K, isRankOneProj_one_sub hK⟩
    refine ⟨(E₀, Pfull), ?_, ?_⟩
    · dsimp only
      rw [prodPrimitive_succ]
      have hcast : (fun i : Fin m ↦ (Pfull i.castSucc).1) = (fun i : Fin m ↦ (Ps i).1) := by
        funext i; simp [Pfull]
      have hlast : (Pfull (Fin.last m)).1 = 1 - K := by simp [Pfull]
      rw [hcast, hlast, hGeq, mul_assoc, primitiveMatrix_mul_one_sub hK, mul_one]
    · rintro ⟨E₀', P'⟩ hEq'
      dsimp only at hEq'
      have hK'_proj : IsRankOneProj (1 - (P' (Fin.last m)).1) :=
        isRankOneProj_one_sub (P' (Fin.last m)).2
      have hred' : memE m (F * primitiveMatrix (1 - (P' (Fin.last m)).1)) := by
        rw [← hEq', prodPrimitive_succ, mul_assoc,
          primitiveMatrix_mul_one_sub (P' (Fin.last m)).2, mul_one]
        exact prodPrimitive_memE E₀'.2 (fun i ↦ (P' i.castSucc).2)
      have hKe : 1 - (P' (Fin.last m)).1 = K := hKuniq _ ⟨hK'_proj, hred'⟩
      have hPlast : (P' (Fin.last m)).1 = 1 - K := by
        have := congr_arg (fun X ↦ 1 - X) hKe
        simpa using this
      have hmul1 : primitiveMatrix (1 - K) * primitiveMatrix K = 1 := by
        simpa using primitiveMatrix_mul_one_sub (isRankOneProj_one_sub hK)
      have hGeq' : prodPrimitive E₀'.1 (fun i : Fin m ↦ (P' i.castSucc).1) =
          F * primitiveMatrix K := by
        rw [← hEq', prodPrimitive_succ, mul_assoc, hPlast, hmul1, mul_one]
      have hpair := hGuniq (E₀', fun i : Fin m ↦ P' i.castSucc) hGeq'
      have hEeq : E₀' = E₀ := congr_arg Prod.fst hpair
      have hPeq : (fun i : Fin m ↦ P' i.castSucc) = Ps := congr_arg Prod.snd hpair
      apply Prod.ext hEeq
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact Subtype.ext (by simp [Pfull, hPlast])
      · intro j
        have := congr_fun hPeq j
        simpa [Pfull] using this

/-- For $F \in \mathcal{E}_n$ of degree $n$, the top and bottom leading coefficients satisfy
$\mathrm{Tr}(C_n^\dagger C_n) = \mathrm{Tr}(C_{-n}^\dagger C_{-n})$, and in particular
$C_n \neq 0 \iff C_{-n} \neq 0$ (`main.tex:326–332`). -/
theorem trace_leading_coeff_pos_eq_neg {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : memE n F) (hdeg : HasMatLaurentDegree n F) :
    ((F.coeff n)ᴴ * F.coeff n).trace = ((F.coeff (-(n : ℤ)))ᴴ * F.coeff (-(n : ℤ))).trace ∧
      F.coeff n ≠ 0 ∧ F.coeff (-(n : ℤ)) ≠ 0 := by
  obtain ⟨⟨⟨E₀, hE₀⟩, P⟩, hEq, _⟩ := composition_decomposition hF hdeg
  have hE₀U : E₀ᴴ * E₀ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hE₀)
  cases n with
  | zero =>
    have h0 : F.coeff 0 = E₀ := by
      have := congr_arg (fun H : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] ↦ H.coeff 0) hEq
      simpa using this.symm
    have hne : E₀ ≠ 0 := by
      intro h0'
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hE₀).2
      rw [h0', Matrix.det_zero] at hdet
      exact zero_ne_one hdet
    simp [h0, hne]
  | succ m =>
    obtain ⟨hpos, hneg⟩ := coeff_leading_prodPrimitive E₀ (fun i ↦ (P i).1)
    rw [hEq] at hpos hneg
    obtain ⟨s, hsP, hsQ⟩ := prod_proj_conjTranspose_mul (fun i ↦ (P i).1) (fun i ↦ (P i).2)
    have htr_eq : ((F.coeff (m + 1 : ℕ))ᴴ * F.coeff (m + 1 : ℕ)).trace =
        ((F.coeff (-((m + 1 : ℕ) : ℤ)))ᴴ * F.coeff (-((m + 1 : ℕ) : ℤ))).trace := by
      rw [hpos, hneg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc
        ((List.ofFn (fun i ↦ (P i).1)).prodᴴ * E₀ᴴ *
            (E₀ * (List.ofFn (fun i ↦ (P i).1)).prod)).trace
          = ((List.ofFn (fun i ↦ (P i).1)).prodᴴ * (E₀ᴴ * E₀) *
              (List.ofFn (fun i ↦ (P i).1)).prod).trace := by simp only [Matrix.mul_assoc]
        _ = (s • (P (Fin.last m)).1).trace := by rw [hE₀U, Matrix.mul_one, hsP]
        _ = s := by rw [Matrix.trace_smul, (P (Fin.last m)).2.trace_eq_one, smul_eq_mul, mul_one]
        _ = (s • (1 - (P (Fin.last m)).1)).trace := by
              rw [Matrix.trace_smul, (isRankOneProj_one_sub (P (Fin.last m)).2).trace_eq_one,
                smul_eq_mul, mul_one]
        _ = ((List.ofFn (fun i ↦ 1 - (P i).1)).prodᴴ * (E₀ᴴ * E₀) *
              (List.ofFn (fun i ↦ 1 - (P i).1)).prod).trace := by rw [hE₀U, Matrix.mul_one, hsQ]
        _ = ((List.ofFn (fun i ↦ 1 - (P i).1)).prodᴴ * E₀ᴴ *
              (E₀ * (List.ofFn (fun i ↦ 1 - (P i).1)).prod)).trace := by
                simp only [Matrix.mul_assoc]
    have hpos_ne : F.coeff (m + 1 : ℕ) ≠ 0 := by
      rcases hdeg.leading_ne_zero with h1 | h2
      · exact h1
      · intro h0
        have hpos_tr := (trace_conjTranspose_mul_self_pos h2).2
        rw [← htr_eq, h0, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero] at hpos_tr
        exact hpos_tr rfl
    have hneg_ne : F.coeff (-((m + 1 : ℕ) : ℤ)) ≠ 0 := by
      intro h0
      have hpos_tr := (trace_conjTranspose_mul_self_pos hpos_ne).2
      rw [htr_eq, h0, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero] at hpos_tr
      exact hpos_tr rfl
    exact ⟨htr_eq, hpos_ne, hneg_ne⟩

/-- Explicit formula for the last projector in Theorem 2 (`main.tex:272`):
$P_n = C_n^\dagger C_n / \mathrm{Tr}(C_n^\dagger C_n)$ and
$I - P_n = C_{-n}^\dagger C_{-n} / \mathrm{Tr}(C_{-n}^\dagger C_{-n})$. -/
theorem last_projector_eq_projOfRankOne {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : memE (n + 1) F) (hdeg : HasMatLaurentDegree (n + 1) F)
    {E₀ : Matrix (Fin 2) (Fin 2) ℂ} (hE₀ : E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {P : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ i, IsRankOneProj (P i))
    (hEq : prodPrimitive E₀ P = F) :
    P (Fin.last n) = projOfRankOne (F.coeff (n + 1 : ℕ)) ∧
      1 - P (Fin.last n) = projOfRankOne (F.coeff (-((n + 1 : ℕ) : ℤ))) := by
  obtain ⟨_, hpos_ne, hneg_ne⟩ := trace_leading_coeff_pos_eq_neg hF hdeg
  obtain ⟨hdet_pos, hdet_neg⟩ := det_coeff_leading_eq_zero (Nat.succ_pos n) hF.toMemP
  have hred : memE n (F * primitiveMatrix (1 - P (Fin.last n))) := by
    rw [← hEq, prodPrimitive_succ, mul_assoc, primitiveMatrix_mul_one_sub (hP (Fin.last n)),
      mul_one]
    exact prodPrimitive_memE hE₀ (fun i ↦ hP i.castSucc)
  have h1 : F.coeff (n + 1 : ℕ) * (1 - P (Fin.last n)) = 0 := by
    have h2 := hred.toMemP.degreeLe.coeff_eq_zero (k := ((n + 2 : ℕ) : ℤ))
      (by rw [abs_of_nonneg (by omega)]; omega)
    rw [coeff_mul_primitiveMatrix] at h2
    have hsub : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
    have hadd : ((n + 1 : ℕ) : ℤ) < |((n + 2 : ℕ) : ℤ) + 1| := by
      rw [abs_of_nonneg (by omega)]; omega
    rw [hsub, hF.toMemP.degreeLe.coeff_eq_zero hadd, zero_mul, add_zero] at h2
    exact h2
  have h2 : F.coeff (-((n + 1 : ℕ) : ℤ)) * P (Fin.last n) = 0 := by
    have h2' := hred.toMemP.degreeLe.coeff_eq_zero (k := -((n + 2 : ℕ) : ℤ))
      (by rw [abs_of_neg (by omega)]; omega)
    rw [coeff_mul_primitiveMatrix, sub_sub_cancel] at h2'
    have hadd : -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by omega
    have hsub : ((n + 1 : ℕ) : ℤ) < |-((n + 2 : ℕ) : ℤ) - 1| := by
      rw [abs_of_neg (by omega)]; omega
    rw [hadd, hF.toMemP.degreeLe.coeff_eq_zero hsub, zero_mul, zero_add] at h2'
    exact h2'
  have hK1 := eq_one_sub_projOfRankOne_of_mul_eq_zero hpos_ne hdet_pos
    (isRankOneProj_one_sub (hP (Fin.last n))) h1
  have hK2 := eq_one_sub_projOfRankOne_of_mul_eq_zero hneg_ne hdet_neg (hP (Fin.last n)) h2
  constructor
  · have := congr_arg (fun X ↦ 1 - X) hK1; simpa using this
  · have := congr_arg (fun X ↦ 1 - X) hK2; simpa using this

/-- Substitution $t \mapsto t^2$ on matrix Laurent polynomials (`main.tex:277`). -/
noncomputable def substSq (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (F.coeff.embDomain ⟨fun k : ℤ ↦ 2 * k, fun _ _ h ↦ by dsimp only at h; omega⟩)

/-- Coefficient formula for `substSq`. -/
theorem coeff_substSq (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (k : ℤ) :
    (substSq F).coeff k = if 2 ∣ k then F.coeff (k / 2) else 0 := by
  rw [substSq, AddMonoidAlgebra.coeff_ofCoeff]
  set emb : ℤ ↪ ℤ := ⟨fun k : ℤ ↦ 2 * k, fun _ _ h ↦ by dsimp only at h; omega⟩
  by_cases h2 : 2 ∣ k
  · obtain ⟨m, rfl⟩ := h2
    have hdiv : 2 * m / 2 = m := by omega
    have h2' : (2 : ℤ) ∣ 2 * m := ⟨m, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2' h), hdiv]
    exact Finsupp.embDomain_apply_self emb F.coeff m
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    exact Finsupp.embDomain_of_notMem_range emb F.coeff k (by rintro ⟨m, hm⟩; exact h2 ⟨m, hm.symm⟩)

/-- Evaluation of `substSq F` at $t \in \mathbb{C}$ equals `evalMat (t^2) F`. -/
theorem evalMat_substSq (t : ℂ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat t (substSq F) = evalMat (t ^ 2) F := by
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  ext i j
  rw [evalMat_apply, evalMat_apply]
  have hsub : (entryLaurent (substSq F) i j).coeff.support ⊆
      (F.coeff.support).image (fun m : ℤ ↦ 2 * m) := by
    intro k hk
    rw [Finsupp.mem_support_iff, coeff_entryLaurent, coeff_substSq] at hk
    by_cases h2 : 2 ∣ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hk
      obtain ⟨m, rfl⟩ := h2
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv] at hk
      exact Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr (fun h0 ↦ hk (by simp [h0])), rfl⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hk
      exact absurd rfl hk
  have hsubF : (entryLaurent F i j).coeff.support ⊆ F.coeff.support := by
    intro k hk
    rw [Finsupp.mem_support_iff, coeff_entryLaurent] at hk
    exact Finsupp.mem_support_iff.mpr fun h0 ↦ hk (by simp [h0])
  rw [evalC_eq_sum_of_support_subset hsub, evalC_eq_sum_of_support_subset hsubF,
    Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_entryLaurent, coeff_entryLaurent, coeff_substSq]
  have h2 : (2 : ℤ) ∣ 2 * m := ⟨m, rfl⟩
  have hdiv : 2 * m / 2 = m := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hdiv]
  have hpow : t ^ (2 * m) = (t ^ 2) ^ m := by
    calc
      t ^ (2 * m) = (t ^ (2 : ℤ)) ^ m := zpow_mul t 2 m
      _ = (t ^ 2) ^ m := by norm_cast
  rw [hpow]

/-- Remark after Theorem 2 (`main.tex:276–278`): if $F \in \mathcal{P}_n$, then
$t \mapsto F(t^2)$ belongs to $\mathcal{E}_{2n}$. -/
theorem substSq_memE {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : memP n F) :
    memE (2 * n) (substSq F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hasMatLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_substSq]
    split_ifs with h2
    · obtain ⟨m, rfl⟩ := h2
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]
      exact hF.degreeLe.coeff_eq_zero (by
        rcases le_or_gt 0 m with hm | hm
        · rw [abs_of_nonneg hm]
          rw [abs_of_nonneg (by omega)] at hk; omega
        · rw [abs_of_neg hm]
          rw [abs_of_neg (by omega)] at hk; omega)
    · rfl
  · intro η hη
    rw [evalMat_substSq]
    exact hF.eval_mem_su2 (η ^ 2) (by rw [norm_pow, hη, one_pow])
  · intro k hk
    rw [coeff_substSq]
    have hnot : ¬ (2 ∣ -((2 * n : ℕ) : ℤ) + k) := by
      obtain ⟨m, rfl⟩ := hk
      intro ⟨r, hr⟩
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

end Papers.arxiv_1806_10236
