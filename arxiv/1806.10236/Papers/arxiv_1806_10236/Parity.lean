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
public import Papers.arxiv_1806_10236.Composition
public import Papers.arxiv_1806_10236.Defs
public import Papers.arxiv_1806_10236.Laurent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# Pauli Representation and Parity Constraints (Section 3.1 of `arXiv:1806.10236`)

This module formalizes Section 3.1 (, `main.tex:335–403`) of Jeongwan Haah,
*Product Decomposition of Periodic Functions in Quantum Signal Processing* (`arXiv:1806.10236`):

- Unique Pauli/quaternion representation of $SU(2)$ (`existsUnique_pauli_of_mem_su2`, using
  `TauCeti.Algebra.Quaternion.ComplexMatrix`) and of $\mathcal{P}_n$ (`su2FromPauli_memP`,
  `existsUnique_pauli_of_memP`);
- Conjugation identity $Z = F(t) Z F^\dagger(t)$ (`parity_constraint_Z_eq`);
- $Z$-rotations `expZ` ($e^{i Z \theta}$) and equatorial Bloch characterization
  `exists_angle_of_trace_pauliZ_mul_eq_zero`;
- `parity_constraint_decomposition`: under reciprocal diagonal ($a, d$) and anti-reciprocal
  off-diagonal ($b, c$), every projector $P_j$ in the Theorem 2 decomposition has
  $\mathrm{Tr}(Z P_j) = 0$ and $P_j = e^{i Z \phi_j / 2} |+\rangle\langle +| e^{-i Z \phi_j / 2}$,
  while $E_0 = F(1) = e^{i Z \phi_0 / 2}$.
-/

public section

namespace Papers.arxiv_1806_10236

open scoped Matrix ComplexConjugate
open LaurentPolynomial

/-- Unique Pauli decomposition of $SU(2)$ (`main.tex:337–339`), connecting to
`TauCeti.Algebra.Quaternion.ComplexMatrix`. -/
theorem existsUnique_pauli_of_mem_su2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃! v : ℝ × ℝ × ℝ × ℝ,
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = 1 ∧
        U = (v.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((v.2.1 : ℂ) * Complex.I) • pauliX +
          ((v.2.2.1 : ℂ) * Complex.I) • pauliY +
          ((v.2.2.2 : ℂ) * Complex.I) • pauliZ := by
  obtain ⟨q, hq, hqU⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hU
  have hnorm : q.re ^ 2 + q.imK ^ 2 + q.imJ ^ 2 + q.imI ^ 2 = 1 := by
    have h1 : Quaternion.normSq q = 1 := by
      have hdet := Quaternion.det_toComplexMatrix q
      rw [hqU, (Matrix.mem_specialUnitaryGroup_iff.mp hU).2] at hdet
      exact_mod_cast hdet.symm
    rw [Quaternion.normSq_def'] at h1
    linarith
  have hform : Quaternion.toComplexMatrix q =
      (q.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((q.imK : ℂ) * Complex.I) • pauliX +
      ((q.imJ : ℂ) * Complex.I) • pauliY +
      ((q.imI : ℂ) * Complex.I) • pauliZ := by
    ext i j
    rw [Quaternion.toComplexMatrix_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (q.imJ : ℂ) * Complex.I_sq
    · linear_combination -(q.imJ : ℂ) * Complex.I_sq
    · ring
  refine ⟨(q.re, q.imK, q.imJ, q.imI), ⟨hnorm, hqU.symm.trans hform⟩, ?_⟩
  rintro ⟨a, b, c, d⟩ ⟨_, hEq⟩
  have hq' : Quaternion.toComplexMatrix (⟨a, d, c, b⟩ : Quaternion ℝ) = U := by
    rw [hEq]
    ext i j
    rw [Quaternion.toComplexMatrix_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (c : ℂ) * Complex.I_sq
    · linear_combination -(c : ℂ) * Complex.I_sq
    · ring
  have hqeq : (⟨a, d, c, b⟩ : Quaternion ℝ) = q :=
    Quaternion.toComplexMatrix_injective (hq'.trans hqU.symm)
  cases q
  cases hqeq
  rfl

/-- Converse: if $a, b, c, d$ are real-on-circle Laurent polynomials of degree $\le n$ satisfying
$a^2 + b^2 + c^2 + d^2 = 1$, then $a I + b i X + c i Y + d i Z \in \mathcal{P}_n$. -/
theorem su2FromPauli_memP {n : ℕ} {a b c d : ℂ[T;T⁻¹]}
    (ha_deg : HasLaurentDegreeLe n a) (hb_deg : HasLaurentDegreeLe n b)
    (hc_deg : HasLaurentDegreeLe n c) (hd_deg : HasLaurentDegreeLe n d)
    (ha : IsRealOnCircle a) (hb : IsRealOnCircle b)
    (hc : IsRealOnCircle c) (hd : IsRealOnCircle d)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    memP n (su2FromPauli a b c d) := by
  refine ⟨?_, ?_⟩
  · rw [hasMatLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_su2FromPauli, ha_deg.coeff_eq_zero hk, hb_deg.coeff_eq_zero hk,
      hc_deg.coeff_eq_zero hk, hd_deg.coeff_eq_zero hk]
    simp
  · intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    rw [evalMat_su2FromPauli hη0]
    set q : Quaternion ℝ := ⟨(evalC η a).re, (evalC η d).re, (evalC η c).re, (evalC η b).re⟩
    have haR : ((evalC η a).re : ℂ) = evalC η a := Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (ha.im_evalC hη))
    have hbR : ((evalC η b).re : ℂ) = evalC η b := Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (hb.im_evalC hη))
    have hcR : ((evalC η c).re : ℂ) = evalC η c := Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (hc.im_evalC hη))
    have hdR : ((evalC η d).re : ℂ) = evalC η d := Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (hd.im_evalC hη))
    have hmat : Quaternion.toComplexMatrix q =
        evalC η a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (evalC η b * Complex.I) • pauliX +
        (evalC η c * Complex.I) • pauliY +
        (evalC η d * Complex.I) • pauliZ := by
      rw [← haR, ← hbR, ← hcR, ← hdR]
      ext i j
      rw [Quaternion.toComplexMatrix_apply]
      simp only [q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply,
        pauliY_apply, pauliZ_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination ((evalC η c).re : ℂ) * Complex.I_sq
      · linear_combination -((evalC η c).re : ℂ) * Complex.I_sq
      · ring
    have hq_unit : q ∈ unitary (Quaternion ℝ) := by
      have hsq : evalC η a ^ 2 + evalC η b ^ 2 + evalC η c ^ 2 + evalC η d ^ 2 = 1 := by
        have h := congr_arg (evalC η) hsum
        simpa only [evalC_add, evalC_pow hη0, evalC_one] using h
      rw [← haR, ← hbR, ← hcR, ← hdR] at hsq
      have hre := congr_arg Complex.re hsq
      have hnorm : Quaternion.normSq q = 1 := by
        rw [Quaternion.normSq_def']
        simp only [q]
        have : (((evalC η a).re : ℂ) ^ 2 + ((evalC η b).re : ℂ) ^ 2 +
            ((evalC η c).re : ℂ) ^ 2 + ((evalC η d).re : ℂ) ^ 2).re =
            (evalC η a).re ^ 2 + (evalC η b).re ^ 2 + (evalC η c).re ^ 2 + (evalC η d).re ^ 2 := by
          norm_cast
        rw [this, Complex.one_re] at hre
        linarith
      rw [Unitary.mem_iff]
      rw [Quaternion.normSq_def'] at hnorm
      exact ⟨by ext <;> simp <;> nlinarith, by ext <;> simp <;> nlinarith⟩
    rw [← hmat]
    exact Quaternion.mem_specialUnitaryGroup_toComplexMatrix hq_unit

/-- Unique Pauli representation of $F \in \mathcal{P}_n$ (`main.tex:340–341`): every
$F \in \mathcal{P}_n$ is uniquely $a I + b i X + c i Y + d i Z$ with real-on-circle Laurent
polynomials $a, b, c, d$ of degree $\le n$ satisfying $a^2 + b^2 + c^2 + d^2 = 1$. -/
theorem existsUnique_pauli_of_memP {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : memP n F) :
    ∃! t : ℂ[T;T⁻¹] × ℂ[T;T⁻¹] × ℂ[T;T⁻¹] × ℂ[T;T⁻¹],
      HasLaurentDegreeLe n t.1 ∧ HasLaurentDegreeLe n t.2.1 ∧
      HasLaurentDegreeLe n t.2.2.1 ∧ HasLaurentDegreeLe n t.2.2.2 ∧
      IsRealOnCircle t.1 ∧ IsRealOnCircle t.2.1 ∧
      IsRealOnCircle t.2.2.1 ∧ IsRealOnCircle t.2.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 1 ∧
      su2FromPauli t.1 t.2.1 t.2.2.1 t.2.2.2 = F := by
  set a : ℂ[T;T⁻¹] := LaurentPolynomial.C (2⁻¹ : ℂ) * (entryLaurent F 0 0 + entryLaurent F 1 1)
  set d : ℂ[T;T⁻¹] :=
    LaurentPolynomial.C ((2 * Complex.I)⁻¹ : ℂ) * (entryLaurent F 0 0 - entryLaurent F 1 1)
  set b : ℂ[T;T⁻¹] :=
    LaurentPolynomial.C ((2 * Complex.I)⁻¹ : ℂ) * (entryLaurent F 0 1 + entryLaurent F 1 0)
  set c : ℂ[T;T⁻¹] := LaurentPolynomial.C (2⁻¹ : ℂ) * (entryLaurent F 0 1 - entryLaurent F 1 0)
  have hdeg_ent : ∀ i j : Fin 2, HasLaurentDegreeLe n (entryLaurent F i j) := by
    intro i j
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [coeff_entryLaurent, hF.degreeLe.coeff_eq_zero hk]
    rfl
  have hsu_at : ∀ η : ℂ, ‖η‖ = 1 →
      (evalC η a).im = 0 ∧ (evalC η b).im = 0 ∧ (evalC η c).im = 0 ∧ (evalC η d).im = 0 ∧
      evalC η a ^ 2 + evalC η b ^ 2 + evalC η c ^ 2 + evalC η d ^ 2 = 1 := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    obtain ⟨⟨ar, br, cr, dr⟩, ⟨hsq, hU⟩, _⟩ :=
      existsUnique_pauli_of_mem_su2 (hF.eval_mem_su2 η hη)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h00 : evalC η (entryLaurent F 0 0) = (ar : ℂ) + (dr : ℂ) * Complex.I := by
      rw [← evalMat_apply, hU]
      simp [pauliX_apply, pauliY_apply, pauliZ_apply]
    have h11 : evalC η (entryLaurent F 1 1) = (ar : ℂ) - (dr : ℂ) * Complex.I := by
      rw [← evalMat_apply, hU]
      simp [pauliX_apply, pauliY_apply, pauliZ_apply]; ring
    have h01 : evalC η (entryLaurent F 0 1) = (br : ℂ) * Complex.I + (cr : ℂ) := by
      rw [← evalMat_apply, hU]
      simp [pauliX_apply, pauliY_apply, pauliZ_apply]
      linear_combination -(cr : ℂ) * Complex.I_sq
    have h10 : evalC η (entryLaurent F 1 0) = (br : ℂ) * Complex.I - (cr : ℂ) := by
      rw [← evalMat_apply, hU]
      simp [pauliX_apply, pauliY_apply, pauliZ_apply]
      linear_combination (cr : ℂ) * Complex.I_sq
    have haE : evalC η a = (ar : ℂ) := by
      simp only [a, evalC_mul hη0, evalC_C, evalC_add, h00, h11]; ring
    have hbE : evalC η b = (br : ℂ) := by
      simp only [b, evalC_mul hη0, evalC_C, evalC_add, h01, h10]; field_simp [hI]; ring
    have hcE : evalC η c = (cr : ℂ) := by
      simp only [c, evalC_mul hη0, evalC_C, evalC_sub, h01, h10]; ring
    have hdE : evalC η d = (dr : ℂ) := by
      simp only [d, evalC_mul hη0, evalC_C, evalC_sub, h00, h11]; field_simp [hI]; ring
    rw [haE, hbE, hcE, hdE]
    refine ⟨Complex.ofReal_im _, Complex.ofReal_im _, Complex.ofReal_im _, Complex.ofReal_im _, ?_⟩
    exact_mod_cast hsq
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    apply eq_of_evalC_eq_on_circle
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    simp only [evalC_add, evalC_pow hη0, evalC_one]
    exact (hsu_at η hη).2.2.2.2
  have hEq : su2FromPauli a b c d = F := by
    apply eq_of_evalMat_eq_on_circle
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [evalMat_su2FromPauli hη0]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul, a, b, c, d, evalC_mul hη0, evalC_C, evalC_add, evalC_sub,
      ← evalMat_apply]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hI] <;> simp only [Complex.I_sq] <;> ring
  have ha_roc : IsRealOnCircle a := (isRealOnCircle_iff a).mpr fun η hη ↦ (hsu_at η hη).1
  have hb_roc : IsRealOnCircle b := (isRealOnCircle_iff b).mpr fun η hη ↦ (hsu_at η hη).2.1
  have hc_roc : IsRealOnCircle c := (isRealOnCircle_iff c).mpr fun η hη ↦ (hsu_at η hη).2.2.1
  have hd_roc : IsRealOnCircle d := (isRealOnCircle_iff d).mpr fun η hη ↦ (hsu_at η hη).2.2.2.1
  refine ⟨(a, b, c, d),
    ⟨hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_add (hdeg_ent 0 0) (hdeg_ent 1 1)),
     hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_add (hdeg_ent 0 1) (hdeg_ent 1 0)),
     hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_sub (hdeg_ent 0 1) (hdeg_ent 1 0)),
     hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_sub (hdeg_ent 0 0) (hdeg_ent 1 1)),
     ha_roc, hb_roc, hc_roc, hd_roc, hsum, hEq⟩, ?_⟩
  rintro ⟨a', b', c', d'⟩ ⟨_, _, _, _, _, _, _, _, _, hEq'⟩
  have hpoint : ∀ η : ℂ, ‖η‖ = 1 →
      evalC η a' = evalC η a ∧ evalC η b' = evalC η b ∧
      evalC η c' = evalC η c ∧ evalC η d' = evalC η d := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have heval : evalMat η (su2FromPauli a' b' c' d') = evalMat η (su2FromPauli a b c d) := by
      rw [hEq', hEq]
    rw [evalMat_su2FromPauli hη0, evalMat_su2FromPauli hη0] at heval
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heval
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) heval
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heval
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) heval
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add, mul_neg] at h00 h11 h01 h10
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have ha_eq : evalC η a' = evalC η a := by linear_combination (2⁻¹ : ℂ) * (h00 + h11)
    have hd_eq : evalC η d' = evalC η d := by
      have hdiff : (evalC η d' - evalC η d) * (2 * Complex.I) = 0 := by
        linear_combination h00 - h11
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero two_ne_zero hI))
    have hb_eq : evalC η b' = evalC η b := by
      have hsum' : (evalC η b' - evalC η b) * (2 * Complex.I) = 0 := by
        linear_combination h01 + h10
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsum').resolve_right (mul_ne_zero two_ne_zero hI))
    have hc_eq : evalC η c' = evalC η c := by
      have hdiff' : (evalC η c' - evalC η c) * (-(2 * Complex.I ^ 2)) = 0 := by
        linear_combination h01 - h10
      rw [Complex.I_sq] at hdiff'
      have h2ne : (-(2 * (-1 : ℂ))) ≠ 0 := by norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff').resolve_right h2ne)
    exact ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩
  refine Prod.ext (eq_of_evalC_eq_on_circle fun η hη ↦ (hpoint η hη).1)
    (Prod.ext (eq_of_evalC_eq_on_circle fun η hη ↦ (hpoint η hη).2.1)
      (Prod.ext (eq_of_evalC_eq_on_circle fun η hη ↦ (hpoint η hη).2.2.1)
        (eq_of_evalC_eq_on_circle fun η hη ↦ (hpoint η hη).2.2.2)))

/-- Key conjugation identity of Section 3.1 (`main.tex:361–368`): if
$F(t) = a(t) I + b(t) i X + c(t) i Y + d(t) i Z \in \mathcal{P}_n$ has reciprocal diagonal
($a, d$) and anti-reciprocal off-diagonal ($b, c$), then $Z = F(t) Z F^\dagger(t)$. -/
theorem parity_constraint_Z_eq {n : ℕ} {a b c d : ℂ[T;T⁻¹]}
    (ha : IsRealOnCircle a) (hb : IsRealOnCircle b)
    (hc : IsRealOnCircle c) (hd : IsRealOnCircle d)
    (ha_rec : IsReciprocal a) (hd_rec : IsReciprocal d)
    (hb_anti : IsAntiReciprocal b) (hc_anti : IsAntiReciprocal c)
    (hF : memP n (su2FromPauli a b c d)) :
    LaurentPolynomial.C pauliZ =
      su2FromPauli a b c d * LaurentPolynomial.C pauliZ *
        laurentConjTranspose (su2FromPauli a b c d) := by
  have hunit := mul_matLaurentInvert_conjTranspose_eq_one hF
  have hFdag : matLaurentInvert (laurentConjTranspose (su2FromPauli a b c d)) *
      LaurentPolynomial.C pauliZ =
      LaurentPolynomial.C pauliZ * laurentConjTranspose (su2FromPauli a b c d) := by
    apply eq_of_evalMat_eq_on_circle
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hη' : ‖η⁻¹‖ = 1 := by rw [norm_inv, hη, inv_one]
    rw [evalMat_mul hη0, evalMat_mul hη0, evalMat_C,
      evalMat_matLaurentInvert_conjTranspose_on_circle hη]
    have hFdag_eval : evalMat η (laurentConjTranspose (su2FromPauli a b c d)) =
        (evalMat η⁻¹ (su2FromPauli a b c d))ᴴ := by
      have h := evalMat_matLaurentInvert_conjTranspose_on_circle hη' (su2FromPauli a b c d)
      rw [evalMat_matLaurentInvert (inv_ne_zero hη0), inv_inv] at h
      exact h
    rw [hFdag_eval, evalMat_su2FromPauli hη0, evalMat_su2FromPauli (inv_ne_zero hη0)]
    have ha_inv : evalC η⁻¹ a = evalC η a := by rw [← evalC_invert hη0, ha_rec.invert_eq]
    have hd_inv : evalC η⁻¹ d = evalC η d := by rw [← evalC_invert hη0, hd_rec.invert_eq]
    have hb_inv : evalC η⁻¹ b = -evalC η b := by
      rw [← evalC_invert hη0, hb_anti.invert_eq, evalC_neg]
    have hc_inv : evalC η⁻¹ c = -evalC η c := by
      rw [← evalC_invert hη0, hc_anti.invert_eq, evalC_neg]
    have haS : star (evalC η a) = evalC η a := Complex.conj_eq_iff_im.mpr (ha.im_evalC hη)
    have hbS : star (evalC η b) = evalC η b := Complex.conj_eq_iff_im.mpr (hb.im_evalC hη)
    have hcS : star (evalC η c) = evalC η c := Complex.conj_eq_iff_im.mpr (hc.im_evalC hη)
    have hdS : star (evalC η d) = evalC η d := Complex.conj_eq_iff_im.mpr (hd.im_evalC hη)
    rw [ha_inv, hd_inv, hb_inv, hc_inv]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq, star_mul',
      star_neg, haS, hbS, hcS, hdS, Complex.star_def, Complex.conj_I]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      pauliX_apply, pauliY_apply, pauliZ_apply, Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  calc
    LaurentPolynomial.C pauliZ
      = (su2FromPauli a b c d * matLaurentInvert (laurentConjTranspose (su2FromPauli a b c d))) *
          LaurentPolynomial.C pauliZ := by rw [hunit, one_mul]
    _ = su2FromPauli a b c d *
          (matLaurentInvert (laurentConjTranspose (su2FromPauli a b c d)) *
            LaurentPolynomial.C pauliZ) := by rw [mul_assoc]
    _ = su2FromPauli a b c d * LaurentPolynomial.C pauliZ *
          laurentConjTranspose (su2FromPauli a b c d) := by rw [hFdag, mul_assoc]

/-- The $Z$-rotation matrix $e^{i Z \theta} = \cos\theta \cdot I + i \sin\theta \cdot Z$
(`main.tex:384, 396`). -/
noncomputable def expZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((Real.sin θ : ℂ) * Complex.I) • pauliZ

/-- `expZ θ` belongs to $SU(2)$. -/
theorem expZ_mem_su2 (θ : ℝ) : expZ θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  set q : Quaternion ℝ := ⟨Real.cos θ, Real.sin θ, 0, 0⟩
  have hnorm : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_def']
    simp [q, Real.cos_sq_add_sin_sq]
  have h := Quaternion.mem_specialUnitaryGroup_toComplexMatrix (q := q) (by
    rw [Unitary.mem_iff]
    rw [Quaternion.normSq_def'] at hnorm
    exact ⟨by ext <;> simp <;> nlinarith, by ext <;> simp <;> nlinarith⟩)
  have heq : Quaternion.toComplexMatrix q = expZ θ := by
    ext i j
    rw [Quaternion.toComplexMatrix_apply, expZ]
    simp only [q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
  rwa [heq] at h

/-- Any rank-1 orthogonal projector $P$ with $\mathrm{Tr}(Z P) = 0$ lies on the Bloch equator
and has the form $P = e^{i Z \phi / 2} |+\rangle\langle +| e^{-i Z \phi / 2}$
(`main.tex:384–389`). -/
theorem exists_angle_of_trace_pauliZ_mul_eq_zero {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsRankOneProj P) (htr : (pauliZ * P).trace = 0) :
    ∃ φ : ℝ, P = expZ (φ / 2) * projPlus * expZ (-(φ / 2)) := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
  have hu2 : u 2 = 0 := by
    have htr' : (pauliZ * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli u))).trace = (u 2 : ℂ) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, mul_add, mul_one, Matrix.trace_add, trace_pauliZ,
        zero_add, pauliZ_eq_pauli, TauCeti.trace_pauli_mul_pauli]
      simp [dotProduct, Fin.sum_univ_three]
    rw [htr'] at htr
    exact Complex.ofReal_eq_zero.mp htr
  have hcircle : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, hu2, mul_zero, add_zero] at hu
    nlinarith
  set z : ℂ := ⟨u 0, -u 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : z.re * z.re + z.im * z.im = 1 := by
      change u 0 * u 0 + (-u 1) * (-u 1) = 1; nlinarith
    rw [this, Real.sqrt_one]
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = u 0 := by
    have hre := Complex.norm_mul_cos_arg z
    rw [hznorm, one_mul] at hre
    exact hre
  have hsin : Real.sin (Complex.arg z) = -u 1 := by
    have him := Complex.norm_mul_sin_arg z
    rw [hznorm, one_mul] at him
    exact him
  have hcos2 : Real.cos (Complex.arg z / 2) ^ 2 - Real.sin (Complex.arg z / 2) ^ 2 = u 0 := by
    have := Real.cos_two_mul' (Complex.arg z / 2)
    have h2 : 2 * (Complex.arg z / 2) = Complex.arg z := by ring
    rw [h2, hcos] at this
    linarith
  have hsin2 : 2 * Real.sin (Complex.arg z / 2) * Real.cos (Complex.arg z / 2) = -u 1 := by
    have := Real.sin_two_mul (Complex.arg z / 2)
    have h2 : 2 * (Complex.arg z / 2) = Complex.arg z := by ring
    rw [h2, hsin] at this
    linarith
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    projPlus_apply, pauliZ_apply, Fin.sum_univ_two, smul_eq_mul, expZ, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  rw [TauCeti.pauli_apply]
  simp only [hu2, Complex.ofReal_zero]
  have hcos2C : Complex.cos ((Complex.arg z : ℂ) / 2) ^ 2 -
      Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 = (u 0 : ℂ) := by
    have h : (Real.cos (Complex.arg z / 2) : ℂ) ^ 2 - (Real.sin (Complex.arg z / 2) : ℂ) ^ 2 =
        (u 0 : ℂ) := by exact_mod_cast hcos2
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_div] using h
  have hsin2C : 2 * Complex.sin ((Complex.arg z : ℂ) / 2) *
      Complex.cos ((Complex.arg z : ℂ) / 2) = -(u 1 : ℂ) := by
    have h : 2 * (Real.sin (Complex.arg z / 2) : ℂ) * (Real.cos (Complex.arg z / 2) : ℂ) =
        -(u 1 : ℂ) := by exact_mod_cast hsin2
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_div] using h
  have hsqC : Complex.cos ((Complex.arg z : ℂ) / 2) ^ 2 +
      Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -(2⁻¹ : ℂ) * hsqC +
      (2⁻¹ : ℂ) * Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination -(2⁻¹ : ℂ) * hcos2C - (2⁻¹ : ℂ) * Complex.I * hsin2C -
      (2⁻¹ : ℂ) * Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination -(2⁻¹ : ℂ) * hcos2C + (2⁻¹ : ℂ) * Complex.I * hsin2C -
      (2⁻¹ : ℂ) * Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination -(2⁻¹ : ℂ) * hsqC +
      (2⁻¹ : ℂ) * Complex.sin ((Complex.arg z : ℂ) / 2) ^ 2 * Complex.I_sq

/-- **Section 3.1 Parity-Constraint Theorem** (`main.tex:345–398`): if
$F(t) = a(t) I + b(t) i X + c(t) i Y + d(t) i Z \in \mathcal{E}_n$ has degree $n$ with reciprocal
diagonal ($a, d$) and anti-reciprocal off-diagonal ($b, c$), then in its unique Theorem 2
decomposition $F(t) = E_0 E_{P_1}(t) \cdots E_{P_n}(t)$:
1. every projector $P_j$ satisfies $\mathrm{Tr}(Z P_j) = 0$ and hence
   $P_j = e^{i Z \phi_j / 2} |+\rangle\langle +| e^{-i Z \phi_j / 2}$ for some
   $\phi_j \in \mathbb{R}$;
2. the residual unitary satisfies $E_0 = F(1) = e^{i Z \phi_0 / 2}$ for some
   $\phi_0 \in \mathbb{R}$.
-/
theorem parity_constraint_decomposition {n : ℕ} {a b c d : ℂ[T;T⁻¹]}
    (ha : IsRealOnCircle a) (hb : IsRealOnCircle b)
    (hc : IsRealOnCircle c) (hd : IsRealOnCircle d)
    (ha_rec : IsReciprocal a) (hd_rec : IsReciprocal d)
    (hb_anti : IsAntiReciprocal b) (hc_anti : IsAntiReciprocal c)
    (hF : memE n (su2FromPauli a b c d))
    (hdeg : HasMatLaurentDegree n (su2FromPauli a b c d))
    {E₀ : Matrix (Fin 2) (Fin 2) ℂ} (hE₀ : E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {P : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ i, IsRankOneProj (P i))
    (hEq : prodPrimitive E₀ P = su2FromPauli a b c d) :
    (∀ i : Fin n, (pauliZ * P i).trace = 0 ∧
      ∃ φ : ℝ, P i = expZ (φ / 2) * projPlus * expZ (-(φ / 2))) ∧
    E₀ = evalMat 1 (su2FromPauli a b c d) ∧
    ∃ φ₀ : ℝ, E₀ = expZ (φ₀ / 2) := by
  have hE0_eq : E₀ = evalMat 1 (su2FromPauli a b c d) := by
    rw [← hEq]
    have hprod1 : ∀ m (Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
        evalMat 1 (prodPrimitive E₀ Q) = E₀ := by
      intro m Q
      induction m with
      | zero => simp [prodPrimitive_zero]
      | succ r ih =>
        rw [prodPrimitive_succ, evalMat_mul one_ne_zero, ih, evalMat_one_primitiveMatrix, mul_one]
    exact (hprod1 n P).symm
  have hE0_angle : ∃ φ₀ : ℝ, E₀ = expZ (φ₀ / 2) := by
    have hb1 : evalC 1 b = 0 := by
      have h := congr_arg (evalC 1) hb_anti.invert_eq
      rw [evalC_invert one_ne_zero, inv_one, evalC_neg] at h
      have : (2 : ℂ) * evalC 1 b = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hc1 : evalC 1 c = 0 := by
      have h := congr_arg (evalC 1) hc_anti.invert_eq
      rw [evalC_invert one_ne_zero, inv_one, evalC_neg] at h
      have : (2 : ℂ) * evalC 1 c = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hF1 : E₀ = evalC 1 a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (evalC 1 d * Complex.I) • pauliZ := by
      rw [hE0_eq, evalMat_su2FromPauli one_ne_zero, hb1, hc1]
      simp
    have ha1_im : (evalC 1 a).im = 0 := ha.im_evalC (by simp)
    have hd1_im : (evalC 1 d).im = 0 := hd.im_evalC (by simp)
    have ha1R : ((evalC 1 a).re : ℂ) = evalC 1 a :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ha1_im)
    have hd1R : ((evalC 1 d).re : ℂ) = evalC 1 d :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hd1_im)
    have hdet1 : E₀.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hE₀).2
    have hsq : (evalC 1 a).re ^ 2 + (evalC 1 d).re ^ 2 = 1 := by
      rw [hF1, ← ha1R, ← hd1R, Matrix.det_fin_two] at hdet1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ_apply,
        smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero,
        mul_neg] at hdet1
      have hre := congr_arg Complex.re hdet1
      have hcalc : (((evalC 1 a).re : ℂ) + (evalC 1 d).re * Complex.I) *
          (((evalC 1 a).re : ℂ) + -((evalC 1 d).re * Complex.I)) =
          (((evalC 1 a).re ^ 2 + (evalC 1 d).re ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -((evalC 1 d).re : ℂ) ^ 2 * Complex.I_sq
      rw [hcalc, sub_zero, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    set z : ℂ := ⟨(evalC 1 a).re, (evalC 1 d).re⟩
    have hznorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have : z.re * z.re + z.im * z.im = 1 := by
        change (evalC 1 a).re * (evalC 1 a).re + (evalC 1 d).re * (evalC 1 d).re = 1; nlinarith
      rw [this, Real.sqrt_one]
    refine ⟨2 * Complex.arg z, ?_⟩
    have hdiv : 2 * Complex.arg z / 2 = Complex.arg z := by ring
    rw [hdiv, expZ, hF1, ← ha1R, ← hd1R]
    have hcos : Real.cos (Complex.arg z) = (evalC 1 a).re := by
      have := Complex.norm_mul_cos_arg z; rwa [hznorm, one_mul] at this
    have hsin : Real.sin (Complex.arg z) = (evalC 1 d).re := by
      have := Complex.norm_mul_sin_arg z; rwa [hznorm, one_mul] at this
    rw [hcos, hsin]
  have htr_all : ∀ i : Fin n, (pauliZ * P i).trace = 0 := by
    clear hE0_eq hE0_angle
    induction n generalizing a b c d with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      have hZeq := parity_constraint_Z_eq ha hb hc hd ha_rec hd_rec hb_anti hc_anti hF.toMemP
      set F := su2FromPauli a b c d
      have hFZ_deg : HasMatLaurentDegreeLe (m + 1) (F * LaurentPolynomial.C pauliZ) := by
        rw [hasMatLaurentDegreeLe_iff]
        intro k hk
        rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero,
          add_zero, hF.toMemP.degreeLe.coeff_eq_zero hk, zero_mul]
      have hFdag_deg : HasMatLaurentDegreeLe (m + 1) (laurentConjTranspose F) := by
        rw [hasMatLaurentDegreeLe_iff]
        intro k hk
        rw [coeff_laurentConjTranspose, hF.toMemP.degreeLe.coeff_eq_zero hk,
          Matrix.conjTranspose_zero]
      have h2m : (LaurentPolynomial.C pauliZ).coeff (2 * ((m + 1 : ℕ) : ℤ)) =
          (F * LaurentPolynomial.C pauliZ * laurentConjTranspose F).coeff
            (2 * ((m + 1 : ℕ) : ℤ)) :=
        congr_arg (fun H : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] ↦
          H.coeff (2 * ((m + 1 : ℕ) : ℤ))) hZeq
      have hne : 2 * ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        coeff_mat_mul_two_mul hFZ_deg hFdag_deg, coeff_laurentConjTranspose,
        ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero,
        add_zero] at h2m
      have htr_top : ((F.coeff (m + 1 : ℕ))ᴴ * F.coeff (m + 1 : ℕ) * pauliZ).trace = 0 := by
        calc
          ((F.coeff (m + 1 : ℕ))ᴴ * F.coeff (m + 1 : ℕ) * pauliZ).trace
            = ((F.coeff (m + 1 : ℕ))ᴴ * (F.coeff (m + 1 : ℕ) * pauliZ)).trace := by
                rw [Matrix.mul_assoc]
          _ = (F.coeff (m + 1 : ℕ) * pauliZ * (F.coeff (m + 1 : ℕ))ᴴ).trace :=
                Matrix.trace_mul_comm _ _
          _ = 0 := by rw [← h2m, Matrix.trace_zero]
      have hPlast := (last_projector_eq_projOfRankOne hF hdeg hE₀ hP hEq).1
      have hpos_ne : F.coeff (m + 1 : ℕ) ≠ 0 :=
        (trace_leading_coeff_pos_eq_neg hF hdeg).2.1
      have htr_ne : ((F.coeff (m + 1 : ℕ))ᴴ * F.coeff (m + 1 : ℕ)).trace ≠ 0 :=
        (trace_conjTranspose_mul_self_pos hpos_ne).2
      have htr_last : (pauliZ * P (Fin.last m)).trace = 0 := by
        have hmul0 : ((F.coeff (m + 1 : ℕ))ᴴ * F.coeff (m + 1 : ℕ)).trace *
            (pauliZ * P (Fin.last m)).trace = 0 := by
          rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hPlast,
            trace_smul_projOfRankOne hpos_ne, Matrix.trace_mul_comm, htr_top]
        exact (mul_eq_zero.mp hmul0).resolve_left htr_ne
      set G := F * primitiveMatrix (1 - P (Fin.last m))
      have hG_eq : prodPrimitive E₀ (fun j : Fin m ↦ P j.castSucc) = G := by
        dsimp only [G]
        rw [← hEq, prodPrimitive_succ, mul_assoc,
          primitiveMatrix_mul_one_sub (hP (Fin.last m)), mul_one]
      have hG_memE : memE m G := by
        rw [← hG_eq]
        exact prodPrimitive_memE hE₀ (fun j ↦ hP j.castSucc)
      have hG_deg : HasMatLaurentDegree m G :=
        hasMatLaurentDegree_of_degree_reduction hdeg (isRankOneProj_one_sub (hP (Fin.last m)))
          hG_memE
      obtain ⟨⟨a', b', c', d'⟩, ⟨_, _, _, _, ha', hb', hc', hd', _, hG_pauli⟩, _⟩ :=
        existsUnique_pauli_of_memP hG_memE.toMemP
      obtain ⟨u, _, huP⟩ := (isRankOneProj_iff_bloch (P (Fin.last m))).mp (hP (Fin.last m))
      have hu2 : u 2 = 0 := by
        have h1 : (pauliZ * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli u))).trace = (u 2 : ℂ) := by
          rw [Matrix.mul_smul, Matrix.trace_smul, mul_add, mul_one, Matrix.trace_add, trace_pauliZ,
            zero_add, pauliZ_eq_pauli, TauCeti.trace_pauli_mul_pauli]
          simp [dotProduct, Fin.sum_univ_three]
        rw [huP, h1] at htr_last
        exact Complex.ofReal_eq_zero.mp htr_last
      have hG_Z : ∀ η : ℂ, ‖η‖ = 1 → evalMat η⁻¹ G = pauliZ * evalMat η G * pauliZ := by
        intro η hη
        have hη0 : η ≠ 0 := by intro h; simp [h] at hη
        have hF_Z : evalMat η⁻¹ F = pauliZ * evalMat η F * pauliZ := by
          rw [evalMat_su2FromPauli (inv_ne_zero hη0), evalMat_su2FromPauli hη0]
          have ha_inv : evalC η⁻¹ a = evalC η a := by rw [← evalC_invert hη0, ha_rec.invert_eq]
          have hd_inv : evalC η⁻¹ d = evalC η d := by rw [← evalC_invert hη0, hd_rec.invert_eq]
          have hb_inv : evalC η⁻¹ b = -evalC η b := by
            rw [← evalC_invert hη0, hb_anti.invert_eq, evalC_neg]
          have hc_inv : evalC η⁻¹ c = -evalC η c := by
            rw [← evalC_invert hη0, hc_anti.invert_eq, evalC_neg]
          rw [ha_inv, hd_inv, hb_inv, hc_inv]
          ext i j
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            pauliX_apply, pauliY_apply, pauliZ_apply, Fin.sum_univ_two, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp <;> ring
        have hE_Z : evalMat η⁻¹ (primitiveMatrix (1 - P (Fin.last m))) =
            pauliZ * evalMat η (primitiveMatrix (1 - P (Fin.last m))) * pauliZ := by
          rw [evalMat_primitiveMatrix (inv_ne_zero hη0), evalMat_primitiveMatrix hη0, inv_inv,
            sub_sub_cancel, huP]
          ext i j
          rw [TauCeti.pauli_apply]
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, pauliZ_apply, Fin.sum_univ_two, smul_eq_mul, hu2,
            Complex.ofReal_zero]
          fin_cases i <;> fin_cases j <;> simp <;> ring
        rw [evalMat_mul (inv_ne_zero hη0), hF_Z, hE_Z, evalMat_mul hη0]
        calc
          pauliZ * evalMat η F * pauliZ *
              (pauliZ * evalMat η (primitiveMatrix (1 - P (Fin.last m))) * pauliZ)
            = pauliZ * evalMat η F * (pauliZ * pauliZ) *
                evalMat η (primitiveMatrix (1 - P (Fin.last m))) * pauliZ := by
                  simp only [Matrix.mul_assoc]
          _ = pauliZ * (evalMat η F * evalMat η (primitiveMatrix (1 - P (Fin.last m)))) *
                pauliZ := by rw [pauliZ_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hpar' : IsReciprocal a' ∧ IsReciprocal d' ∧ IsAntiReciprocal b' ∧
          IsAntiReciprocal c' := by
        have hpt : ∀ η : ℂ, ‖η‖ = 1 →
            evalC η (LaurentPolynomial.invert a') = evalC η a' ∧
            evalC η (LaurentPolynomial.invert d') = evalC η d' ∧
            evalC η (LaurentPolynomial.invert b') = evalC η (-b') ∧
            evalC η (LaurentPolynomial.invert c') = evalC η (-c') := by
          intro η hη
          have hη0 : η ≠ 0 := by intro h; simp [h] at hη
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hZ := hG_Z η hη
          rw [← hG_pauli, evalMat_su2FromPauli (inv_ne_zero hη0),
            evalMat_su2FromPauli hη0] at hZ
          have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hZ
          have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hZ
          have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hZ
          have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hZ
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            pauliX_apply, pauliY_apply, pauliZ_apply, Fin.sum_univ_two, smul_eq_mul, ↓reduceIte,
            zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul]
            at h00 h11 h01 h10
          rw [evalC_invert hη0, evalC_invert hη0, evalC_invert hη0, evalC_invert hη0,
            evalC_neg, evalC_neg]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linear_combination (2⁻¹ : ℂ) * (h00 + h11)
          · have hdiff : (evalC η⁻¹ d' - evalC η d') * (2 * Complex.I) = 0 := by
              linear_combination h00 - h11
            exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero two_ne_zero hI))
          · have hsum' : (evalC η⁻¹ b' + evalC η b') * (2 * Complex.I) = 0 := by
              linear_combination h01 + h10
            exact eq_neg_of_add_eq_zero_left
              ((mul_eq_zero.mp hsum').resolve_right (mul_ne_zero two_ne_zero hI))
          · have hdiff' : (evalC η⁻¹ c' + evalC η c') * (-(2 * Complex.I ^ 2)) = 0 := by
              linear_combination h01 - h10
            rw [Complex.I_sq] at hdiff'
            have h2ne : (-(2 * (-1 : ℂ))) ≠ 0 := by norm_num
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff').resolve_right h2ne)
        exact ⟨(isReciprocal_iff a').mpr (eq_of_evalC_eq_on_circle fun η hη ↦ (hpt η hη).1),
          (isReciprocal_iff d').mpr (eq_of_evalC_eq_on_circle fun η hη ↦ (hpt η hη).2.1),
          (isAntiReciprocal_iff b').mpr (eq_of_evalC_eq_on_circle fun η hη ↦ (hpt η hη).2.2.1),
          (isAntiReciprocal_iff c').mpr (eq_of_evalC_eq_on_circle fun η hη ↦ (hpt η hη).2.2.2)⟩
      intro i
      refine Fin.lastCases htr_last ?_ i
      intro j
      exact ih ha' hb' hc' hd' hpar'.1 hpar'.2.1 hpar'.2.2.1 hpar'.2.2.2
        (hG_pauli ▸ hG_memE) (hG_pauli ▸ hG_deg) (fun l ↦ hP l.castSucc)
        (hG_eq.trans hG_pauli.symm) j
  refine ⟨fun i ↦ ⟨htr_all i, exists_angle_of_trace_pauliZ_mul_eq_zero (hP i) (htr_all i)⟩,
    hE0_eq, hE0_angle⟩

end Papers.arxiv_1806_10236
