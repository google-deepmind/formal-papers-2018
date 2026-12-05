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
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1806_10236.Laurent
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Laurent Polynomials and QSP Primitives (Sections 1–3 of `arXiv:1806.10236`)

This module defines the matrix and quantum signal processing objects from Sections 1–3 of
Jeongwan Haah, *Product Decomposition of Periodic Functions in Quantum Signal Processing*
(`arXiv:1806.10236`):

- Pauli matrices `pauliX`, `pauliY`, `pauliZ` via `TauCeti.pauli`, and the `|+⟩` state `ketPlus`,
  projector `projPlus`, and matrix element `braPlusKetPlus`;
- Rank-1 orthogonal projectors `IsRankOneProj` on $\mathbb{C}^2$ with Bloch-sphere and
  matrix-rank characterizations, plus the identity $P Q P = \mathrm{Tr}(P Q) P$;
- Matrix Laurent polynomials `evalMat`, `laurentConjTranspose`, `matLaurentInvert`,
  $\mathcal{P}_n$ (`memP`), $\mathcal{E}_n$ (`memE`), primitive matrices `primitiveMatrix`
  (`eq:primitive`), products `prodPrimitive` (`eq:FEE`), and `su2FromPauli`.
-/

public section

namespace Papers.arxiv_1806_10236

open scoped Matrix ComplexConjugate InnerProductSpace
open LaurentPolynomial

/-! ### Pauli Matrices and the `|+⟩` State (Section 1 & Section 2) -/

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli $Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Entrywise evaluation of `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by
  rw [pauliX, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise evaluation of `pauliY`. -/
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  rw [pauliY, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ` equals `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliZ_eq_pauli : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Entrywise evaluation of `pauliZ`. -/
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [pauliZ, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- `pauliZ` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- `pauliX` squares to the identity. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `pauliZ` squares to the identity. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `pauliX` has trace zero. -/
theorem trace_pauliX : pauliX.trace = 0 := TauCeti.trace_pauli _

/-- `pauliY` has trace zero. -/
theorem trace_pauliY : pauliY.trace = 0 := TauCeti.trace_pauli _

/-- `pauliZ` has trace zero. -/
theorem trace_pauliZ : pauliZ.trace = 0 := TauCeti.trace_pauli _

/-- `pauliZ` anticommutes with `pauliX`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ_apply, pauliX_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ` anticommutes with `pauliY`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, pauliZ_apply, pauliY_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `TauCeti.pauli` decomposes linearly in terms of `pauliX`, `pauliY`, `pauliZ`. -/
theorem pauli_eq_linComb (u : Fin 3 → ℝ) :
    TauCeti.pauli u = (u 0 : ℂ) • pauliX + (u 1 : ℂ) • pauliY + (u 2 : ℂ) • pauliZ := by
  ext i j
  rw [TauCeti.pauli_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliX_apply, pauliY_apply,
    pauliZ_apply]
  fin_cases i <;> fin_cases j <;> simp; ring

/-- The normalized state $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ in $\mathbb{C}^2$.
-/
noncomputable def ketPlus : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun _ ↦ ((Real.sqrt 2)⁻¹ : ℂ))

/-- The state `ketPlus` has unit norm. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h0 : ‖ketPlus.ofLp 0‖ = (Real.sqrt 2)⁻¹ := by simp [ketPlus]
  have h1 : ‖ketPlus.ofLp 1‖ = (Real.sqrt 2)⁻¹ := by simp [ketPlus]
  rw [Fin.sum_univ_two, h0, h1]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  norm_num

/-- The rank-1 orthogonal projector $|+\rangle\langle +|$. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun _ _ ↦ (2⁻¹ : ℂ))

/-- Entrywise evaluation of `projPlus`. -/
theorem projPlus_apply (i j : Fin 2) : projPlus i j = 2⁻¹ := by rfl

/-- The matrix element $\langle + | M | + \rangle$ of a $2 \times 2$ complex matrix $M$. -/
noncomputable def braPlusKetPlus (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ⟪ketPlus, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ketPlus⟫_ℂ

/-- Explicit formula for $\langle + | M | + \rangle$ as the average of the four entries of $M$. -/
theorem braPlusKetPlus_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    braPlusKetPlus M = (M 0 0 + M 0 1 + M 1 0 + M 1 1) / 2 := by
  rw [braPlusKetPlus, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Fin.sum_univ_two, ketPlus,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Pi.star_apply]
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [hstar]
  have hmul : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  calc
    (M 0 0 * ((Real.sqrt 2)⁻¹ : ℂ) + M 0 1 * ((Real.sqrt 2)⁻¹ : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) +
        (M 1 0 * ((Real.sqrt 2)⁻¹ : ℂ) + M 1 1 * ((Real.sqrt 2)⁻¹ : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ)
      = (M 0 0 + M 0 1 + M 1 0 + M 1 1) * (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
          ring
    _ = (M 0 0 + M 0 1 + M 1 0 + M 1 1) / 2 := by rw [hmul, div_eq_mul_inv]

/-- Cauchy-Schwarz bound $|\langle + | M | + \rangle| \le \|M\|_{\mathrm{op}}$. -/
theorem norm_braPlusKetPlus_le (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖braPlusKetPlus M‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ := by
  calc
    ‖braPlusKetPlus M‖ = ‖⟪ketPlus, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ketPlus⟫_ℂ‖ :=
      rfl
    _ ≤ ‖ketPlus‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ketPlus‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖ketPlus‖ * (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ * ‖ketPlus‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ := by rw [norm_ketPlus]; ring

/-- Matrix element $\langle + | (a I + b i X + c i Y + d i Z) | + \rangle = a + i b$. -/
theorem braPlusKetPlus_pauli_comb (a b c d : ℂ) :
    braPlusKetPlus (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b * Complex.I) • pauliX +
      (c * Complex.I) • pauliY + (d * Complex.I) • pauliZ) = a + Complex.I * b := by
  rw [braPlusKetPlus_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    pauliX_apply, pauliY_apply, pauliZ_apply]
  norm_num
  ring

/-! ### Rank-1 Orthogonal Projectors on $\mathbb{C}^2$ -/

/-- A $2 \times 2$ complex matrix $P$ is a rank-1 orthogonal projector iff it is Hermitian,
idempotent, and has trace $1$. -/
structure IsRankOneProj (P : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- Self-adjointness $P^\dagger = P$. -/
  isHermitian : P.IsHermitian
  /-- Idempotence $P^2 = P$. -/
  mul_self : P * P = P
  /-- Rank-1 normalization $\mathrm{Tr}(P) = 1$. -/
  trace_eq_one : P.trace = 1

/-- Bloch-sphere parameterization: a $2 \times 2$ matrix $P$ is a rank-1 orthogonal projector iff
$P = \frac{1}{2}(I + \vec{u} \cdot \vec{\sigma})$ for a unit vector $\vec{u} \in S^2 \subset
\mathbb{R}^3$ (`main.tex:353–354`). -/
theorem isRankOneProj_iff_bloch (P : Matrix (Fin 2) (Fin 2) ℂ) :
    IsRankOneProj P ↔
      ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ P = (2⁻¹ : ℂ) • (1 + TauCeti.pauli u) := by
  constructor
  · rintro ⟨hH, hPP, htr⟩
    set A : Matrix (Fin 2) (Fin 2) ℂ := P - (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hAH : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one]
      have : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
      rw [this]
    have hAtr : A.trace = 0 := by
      simp [A, Matrix.trace_sub, Matrix.trace_smul, htr, Matrix.trace_one]
    have hAeq : TauCeti.pauli (TauCeti.pauliCoord A) = A := TauCeti.pauli_pauliCoord hAH hAtr
    refine ⟨(2 : ℝ) • TauCeti.pauliCoord A, ?_, ?_⟩
    · have hsq : A * A = (4⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have h1 : A * A = P * P - P + (4⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [A, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            smul_smul]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          ring
        rw [h1, hPP, sub_self, zero_add]
      have hsq2 : A * A = ((TauCeti.pauliCoord A ⬝ᵥ TauCeti.pauliCoord A : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc
          A * A = TauCeti.pauli (TauCeti.pauliCoord A) * TauCeti.pauli (TauCeti.pauliCoord A) := by
            rw [hAeq]
          _ = ((TauCeti.pauliCoord A ⬝ᵥ TauCeti.pauliCoord A : ℝ) : ℂ) •
                (1 : Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.pauli_mul_self _
      have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hsq.symm.trans hsq2)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      have hre := congr_arg Complex.re h00
      simp only [Complex.ofReal_re] at hre
      have h4 : (4⁻¹ : ℂ).re = 4⁻¹ := by norm_num
      rw [h4] at hre
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hre ⊢
      linarith
    · have h2 : TauCeti.pauli ((2 : ℝ) • TauCeti.pauliCoord A) = (2 : ℂ) • A := by
        rw [map_smul, hAeq]
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat, smul_eq_mul]
      rw [h2]
      ext i j
      simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, (TauCeti.isHermitian_pauli u).eq]
      have : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
      rw [this]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
        one_mul, mul_one, TauCeti.pauli_mul_self, hu]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_one, one_mul]
      ring
    · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, TauCeti.trace_pauli]
      norm_num

/-- Complementary projector: if $P$ is a rank-1 orthogonal projector, so is $I - P$. -/
theorem isRankOneProj_one_sub {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsRankOneProj P) :
    IsRankOneProj (1 - P) := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
  rw [isRankOneProj_iff_bloch]
  refine ⟨-u, by simp [hu], ?_⟩
  rw [map_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- Every rank-1 orthogonal projector has determinant $0$. -/
theorem det_eq_zero_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsRankOneProj P) :
    P.det = 0 := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
  rw [Matrix.det_fin_two, TauCeti.pauli_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
  have huc : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
    have : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hu
    exact_mod_cast (by nlinarith : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1)
  linear_combination -(4⁻¹ : ℂ) * huc + (4⁻¹ : ℂ) * (u 1 : ℂ) ^ 2 * Complex.I_sq

/-- A rank-1 orthogonal projector is nonzero. -/
theorem ne_zero_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsRankOneProj P) :
    P ≠ 0 := by
  intro h0
  have := hP.trace_eq_one
  rw [h0, Matrix.trace_zero] at this
  exact zero_ne_one this

/-- `IsRankOneProj` is equivalent to being Hermitian, idempotent, and having `Matrix.rank = 1`. -/
theorem isRankOneProj_iff_rank (P : Matrix (Fin 2) (Fin 2) ℂ) :
    IsRankOneProj P ↔ P.IsHermitian ∧ P * P = P ∧ P.rank = 1 := by
  constructor
  · intro hP
    refine ⟨hP.isHermitian, hP.mul_self, ?_⟩
    have hne : P ≠ 0 := ne_zero_of_isRankOneProj hP
    have hdet : P.det = 0 := det_eq_zero_of_isRankOneProj hP
    have hle : P.rank ≤ 2 := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_width P
    have hpos : 0 < P.rank := by
      by_contra h0
      push Not at h0
      have hr0 : P.rank = 0 := Nat.eq_zero_of_le_zero h0
      have hlin : P.mulVecLin = 0 := by
        rw [Matrix.rank] at hr0
        exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)
      apply hne
      have : Matrix.toLin' P = Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa [Matrix.toLin'_apply'] using hlin
      exact Matrix.toLin'.injective this
    have hne2 : P.rank ≠ 2 := by
      intro hr2
      have htop : LinearMap.range P.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hr2)
      have hsurj : Function.Surjective P.mulVecLin := LinearMap.range_eq_top.mp htop
      have hbij : Function.Bijective P.mulVecLin :=
        ⟨(LinearMap.injective_iff_surjective (f := P.mulVecLin)).mpr hsurj, hsurj⟩
      let e := LinearEquiv.ofBijective P.mulVecLin hbij
      have hunit : IsUnit P.det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        refine ⟨⟨P, Matrix.toLin'.symm e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
        · apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
          apply LinearMap.ext; intro v
          exact e.apply_symm_apply v
        · apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
          apply LinearMap.ext; intro v
          exact e.symm_apply_apply v
      exact hunit.ne_zero hdet
    omega
  · rintro ⟨hH, hPP, hrank⟩
    refine ⟨hH, hPP, ?_⟩
    have hP_ne0 : P ≠ 0 := by
      intro h0
      rw [h0, Matrix.rank_zero] at hrank
      exact zero_ne_one hrank
    have hP_ne1 : P ≠ 1 := by
      intro h1
      rw [h1, Matrix.rank_one, Fintype.card_fin] at hrank
      exact (by decide : (2 : ℕ) ≠ 1) hrank
    have hdet : P.det = 0 := by
      by_contra hdet0
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet0)
      have h1 : P = 1 := by
        have hmul := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (u⁻¹ : _).1 * X) hPP
        simp only [← Matrix.mul_assoc, ← hu, Units.inv_mul, one_mul] at hmul
        rw [← hu]
        exact hmul
      exact hP_ne1 h1
    have hCH : P * P = P.trace • P - P.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hPP, hdet, zero_smul, sub_zero] at hCH
    have hdiff : (1 - P.trace) • P = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr hCH
    have htr : 1 - P.trace = 0 := by
      by_contra hne
      apply hP_ne0
      have := congr_arg ((1 - P.trace)⁻¹ • ·) hdiff
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    exact (sub_eq_zero.mp htr).symm

/-- Conjugating a rank-1 orthogonal projector by a unitary yields a rank-1 orthogonal projector. -/
theorem isRankOneProj_conj_unitary {U P : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hP : IsRankOneProj P) :
    IsRankOneProj (U * P * Uᴴ) := by
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq, Matrix.mul_assoc]
  · calc
      (U * P * Uᴴ) * (U * P * Uᴴ) = U * P * (Uᴴ * U) * P * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hP.mul_self]
  · rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, hP.trace_eq_one]

/-- `projPlus` is a rank-1 orthogonal projector. -/
theorem isRankOneProj_projPlus : IsRankOneProj projPlus := by
  rw [isRankOneProj_iff_bloch]
  refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
  ext i j
  rw [projPlus, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `P * Q * P = Tr(P * Q) • P` for any two rank-1 orthogonal projectors on $\mathbb{C}^2$. -/
theorem rankOneProj_mul_mul {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsRankOneProj P) (hQ : IsRankOneProj Q) :
    P * Q * P = (P * Q).trace • P := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
  obtain ⟨v, hv, rfl⟩ := (isRankOneProj_iff_bloch Q).mp hQ
  have htr : (((2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli v))).trace =
      (2⁻¹ : ℂ) * (1 + ((u ⬝ᵥ v : ℝ) : ℂ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, add_mul, mul_add, mul_add,
      one_mul, mul_one, one_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, TauCeti.trace_pauli, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
    simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, zero_add, smul_eq_mul]
    ring
  rw [htr]
  have hanti : TauCeti.pauli u * TauCeti.pauli v + TauCeti.pauli v * TauCeti.pauli u =
      (2 * ((u ⬝ᵥ v : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hcr : v ⨯₃ u = -(u ⨯₃ v) := neg_eq_iff_eq_neg.mp (cross_anticomm v u)
    rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm v u, hcr, map_neg,
      smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hmul : TauCeti.pauli u * TauCeti.pauli v * TauCeti.pauli u =
      (2 * ((u ⬝ᵥ v : ℝ) : ℂ)) • TauCeti.pauli u - ((u ⬝ᵥ u : ℝ) : ℂ) • TauCeti.pauli v := by
    have hmul' := congr_arg (· * TauCeti.pauli u) hanti
    simp only [add_mul, Matrix.smul_mul, one_mul] at hmul'
    rw [Matrix.mul_assoc (TauCeti.pauli v), TauCeti.pauli_mul_self, Matrix.mul_smul,
      Matrix.mul_one] at hmul'
    exact eq_sub_of_add_eq hmul'
  have h1 : (1 + TauCeti.pauli u) * (1 + TauCeti.pauli v) * (1 + TauCeti.pauli u) =
      (2 * (1 + ((u ⬝ᵥ v : ℝ) : ℂ))) • (1 + TauCeti.pauli u) := by
    calc
      (1 + TauCeti.pauli u) * (1 + TauCeti.pauli v) * (1 + TauCeti.pauli u)
        = (1 + TauCeti.pauli u + TauCeti.pauli v + TauCeti.pauli u * TauCeti.pauli v) *
            (1 + TauCeti.pauli u) := by noncomm_ring
      _ = 1 + TauCeti.pauli u + TauCeti.pauli v + TauCeti.pauli u * TauCeti.pauli v +
            TauCeti.pauli u + TauCeti.pauli u * TauCeti.pauli u +
            TauCeti.pauli v * TauCeti.pauli u +
            TauCeti.pauli u * TauCeti.pauli v * TauCeti.pauli u := by noncomm_ring
      _ = 1 + TauCeti.pauli u + TauCeti.pauli v +
            (TauCeti.pauli u * TauCeti.pauli v + TauCeti.pauli v * TauCeti.pauli u) +
            TauCeti.pauli u + TauCeti.pauli u * TauCeti.pauli u +
            TauCeti.pauli u * TauCeti.pauli v * TauCeti.pauli u := by abel
      _ = (2 * (1 + ((u ⬝ᵥ v : ℝ) : ℂ))) • (1 + TauCeti.pauli u) := by
            rw [hanti, TauCeti.pauli_mul_self, hmul, hu]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul, Complex.ofReal_one, one_mul]
            ring
  calc
    (2⁻¹ : ℂ) • (1 + TauCeti.pauli u) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli v)) *
        ((2⁻¹ : ℂ) • (1 + TauCeti.pauli u))
      = (8⁻¹ : ℂ) • ((1 + TauCeti.pauli u) * (1 + TauCeti.pauli v) * (1 + TauCeti.pauli u)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1; norm_num
    _ = (8⁻¹ : ℂ) • ((2 * (1 + ((u ⬝ᵥ v : ℝ) : ℂ))) • (1 + TauCeti.pauli u)) := by rw [h1]
    _ = ((2⁻¹ : ℂ) * (1 + ((u ⬝ᵥ v : ℝ) : ℂ))) • ((2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) := by
          rw [smul_smul, smul_smul]; congr 1; ring

/-- Trace symmetry for complementary rank-1 projectors: $\mathrm{Tr}((I-P)(I-Q)) = \mathrm{Tr}(PQ)$.
-/
theorem trace_one_sub_mul_one_sub {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsRankOneProj P) (hQ : IsRankOneProj Q) :
    ((1 - P) * (1 - Q)).trace = (P * Q).trace := by
  have h : (1 - P) * (1 - Q) = 1 - P - Q + P * Q := by noncomm_ring
  rw [h, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, hP.trace_eq_one,
    hQ.trace_eq_one]
  norm_num

/-! ### Matrix Laurent Polynomials, $\mathcal{P}_n$, and $\mathcal{E}_n$ (Definition 1) -/

/-- Lift a scalar Laurent polynomial $f \in \mathbb{C}[T, T^{-1}]$ to a scalar-matrix Laurent
polynomial in $\mathrm{Mat}_2(\mathbb{C})[T, T^{-1}]$. -/
noncomputable def liftScalar : ℂ[T;T⁻¹] →+* (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Matrix.scalar (Fin 2))

/-- Coefficient formula for `liftScalar`. -/
@[simp]
theorem coeff_liftScalar (f : ℂ[T;T⁻¹]) (k : ℤ) :
    (liftScalar f).coeff k = Matrix.scalar (Fin 2) (f.coeff k) := by
  rw [liftScalar, AddMonoidAlgebra.coeff_mapRingHom]

/-- Extract the $(i, j)$ matrix entry of $F \in \mathrm{Mat}_2(\mathbb{C})[T, T^{-1}]$ as a
scalar Laurent polynomial in $\mathbb{C}[T, T^{-1}]$. -/
noncomputable def entryLaurent (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (i j : Fin 2) :
    ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) rfl F.coeff)

/-- Coefficient formula for `entryLaurent`. -/
@[simp]
theorem coeff_entryLaurent (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (i j : Fin 2) (k : ℤ) :
    (entryLaurent F i j).coeff k = (F.coeff k) i j := by
  rw [entryLaurent, AddMonoidAlgebra.coeff_ofCoeff]
  exact Finsupp.mapRange_apply

/-- `entryLaurent` preserves subtraction. -/
theorem entryLaurent_sub (F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (i j : Fin 2) :
    entryLaurent (F - G) i j = entryLaurent F i j - entryLaurent G i j := by
  ext k
  simp [AddMonoidAlgebra.coeff_sub]

/-- Evaluation of a matrix Laurent polynomial $F \in \mathrm{Mat}_2(\mathbb{C})[T, T^{-1}]$ at
$z \in \mathbb{C}$. -/
noncomputable def evalMat (z : ℂ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  F.coeff.sum fun k Ck ↦ z ^ k • Ck

/-- Entrywise evaluation of `evalMat` equals `evalC` of `entryLaurent`. -/
theorem evalMat_apply (z : ℂ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (i j : Fin 2) :
    evalMat z F i j = evalC z (entryLaurent F i j) := by
  have hsub : (entryLaurent F i j).coeff.support ⊆ F.coeff.support := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk ⊢
    rw [coeff_entryLaurent] at hk
    intro h0
    exact hk (by simp [h0])
  rw [evalC_eq_sum_of_support_subset hsub, evalMat]
  change (∑ k ∈ F.coeff.support, z ^ k • F.coeff k) i j = _
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_entryLaurent, Matrix.smul_apply, smul_eq_mul, mul_comm]

@[simp]
theorem evalMat_zero (z : ℂ) : evalMat z 0 = 0 := by
  simp [evalMat]

@[simp]
theorem evalMat_C (z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMat z (LaurentPolynomial.C M) = M := by
  rw [evalMat, ← LaurentPolynomial.single_eq_C]
  have h : (AddMonoidAlgebra.single (0 : ℤ) M : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]).coeff =
      Finsupp.single 0 M := rfl
  rw [h, Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem evalMat_one (z : ℂ) : evalMat z 1 = 1 := by
  have h1 : (1 : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) = LaurentPolynomial.C 1 := rfl
  rw [h1, evalMat_C]

@[simp]
theorem evalMat_T (z : ℂ) (k : ℤ) :
    evalMat z (LaurentPolynomial.T k : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) = z ^ k • 1 := by
  rw [evalMat]
  have hT : (LaurentPolynomial.T k : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]).coeff =
      Finsupp.single k (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have : (LaurentPolynomial.T k : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) =
        AddMonoidAlgebra.single k 1 := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
    rw [this]; rfl
  rw [hT, Finsupp.sum_single_index (by simp)]

/-- `evalMat` is additive. -/
theorem evalMat_add (z : ℂ) (F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat z (F + G) = evalMat z F + evalMat z G := by
  unfold evalMat
  have h : (F + G).coeff = F.coeff + G.coeff := rfl
  rw [h]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ smul_add _ _ _)

/-- `evalMat` respects subtraction. -/
theorem evalMat_sub (z : ℂ) (F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat z (F - G) = evalMat z F - evalMat z G := by
  ext i j
  rw [Matrix.sub_apply, evalMat_apply, evalMat_apply, evalMat_apply, ← evalC_sub, entryLaurent_sub]

/-- `evalMat` respects multiplication at nonzero $z$. -/
theorem evalMat_mul {z : ℂ} (hz : z ≠ 0) (F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat z (F * G) = evalMat z F * evalMat z G := by
  ext i j
  rw [evalMat_apply, Matrix.mul_apply]
  have hent : entryLaurent (F * G) i j =
      ∑ l : Fin 2, entryLaurent F i l * entryLaurent G l j := by
    ext k
    rw [coeff_entryLaurent, AddMonoidAlgebra.coeff_mul_apply_left]
    have hcoeff : ∀ l : Fin 2,
        (entryLaurent F i l * entryLaurent G l j).coeff k =
          ∑ a ∈ F.coeff.support, (F.coeff a) i l * (G.coeff (-a + k)) l j := by
      intro l
      rw [AddMonoidAlgebra.coeff_mul_apply_left]
      have hsubF : (entryLaurent F i l).coeff.support ⊆ F.coeff.support := by
        intro a ha
        rw [Finsupp.mem_support_iff] at ha ⊢
        rw [coeff_entryLaurent] at ha
        intro h0; exact ha (by simp [h0])
      rw [Finsupp.sum_of_support_subset (entryLaurent F i l).coeff hsubF _ (by intro a _; simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [coeff_entryLaurent, coeff_entryLaurent]
    rw [Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff 0, hcoeff 1,
      ← Finset.sum_add_distrib]
    change (∑ a ∈ F.coeff.support, F.coeff a * G.coeff (-a + k)) i j = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hent, evalC_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [evalC_mul hz, ← evalMat_apply, ← evalMat_apply]

/-- `evalMat z (liftScalar f) = (evalC z f) • 1`. -/
theorem evalMat_liftScalar (z : ℂ) (f : ℂ[T;T⁻¹]) :
    evalMat z (liftScalar f) = evalC z f • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [evalMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    congr 1
    ext k
    simp [Matrix.scalar_apply]
  · simp only [hij, ↓reduceIte, mul_zero]
    have h0 : entryLaurent (liftScalar f) i j = 0 := by
      ext k
      simp [Matrix.scalar_apply, hij]
    rw [h0, evalC_zero]

/-- Two matrix Laurent polynomials that agree on $U(1)$ are equal (`main.tex:264–265`). -/
theorem eq_of_evalMat_eq_on_circle {F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → evalMat z F = evalMat z G) : F = G := by
  ext k i j
  have hij : entryLaurent F i j = entryLaurent G i j := by
    apply eq_of_evalC_eq_on_circle
    intro z hz
    rw [← evalMat_apply, ← evalMat_apply, h z hz]
  have hk := congr_arg (fun p : ℂ[T;T⁻¹] ↦ p.coeff k) hij
  simpa [coeff_entryLaurent] using hk

/-- Coefficient-wise Hermitian conjugate $F^\dagger(t) = \sum_j C_j^\dagger t^j$
(Definition 1, `main.tex:244`). -/
noncomputable def laurentConjTranspose (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange Matrix.conjTranspose Matrix.conjTranspose_zero F.coeff)

/-- Coefficient formula for `laurentConjTranspose`. -/
@[simp]
theorem coeff_laurentConjTranspose (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (k : ℤ) :
    (laurentConjTranspose F).coeff k = (F.coeff k)ᴴ := by
  simp [laurentConjTranspose, Finsupp.mapRange_apply]

/-- Substitution $t \mapsto t^{-1}$ on matrix Laurent polynomials. -/
noncomputable def matLaurentInvert (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (F.coeff.embDomain (Equiv.neg ℤ).toEmbedding)

/-- Coefficient formula for `matLaurentInvert`: $F(t^{-1})_k = F_{-k}$. -/
@[simp]
theorem coeff_matLaurentInvert (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) (k : ℤ) :
    (matLaurentInvert F).coeff k = F.coeff (-k) := by
  rw [matLaurentInvert, AddMonoidAlgebra.coeff_ofCoeff]
  have h : k = (Equiv.neg ℤ).toEmbedding (-k) := by simp
  conv_lhs => rw [h]
  exact Finsupp.embDomain_apply_self (Equiv.neg ℤ).toEmbedding F.coeff (-k)

/-- Evaluation of `matLaurentInvert F` at $z \neq 0$ equals `evalMat z⁻¹ F`. -/
theorem evalMat_matLaurentInvert {z : ℂ} (hz : z ≠ 0) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat z (matLaurentInvert F) = evalMat z⁻¹ F := by
  ext i j
  rw [evalMat_apply, evalMat_apply]
  have he : entryLaurent (matLaurentInvert F) i j =
      LaurentPolynomial.invert (entryLaurent F i j) := by
    ext k; simp [LaurentPolynomial.invert_apply]
  rw [he, evalC_invert hz]

/-- On the unit circle $U(1)$, $(F(\eta))^\dagger = F^\dagger(1/\eta)$ (`main.tex:249`). -/
theorem evalMat_matLaurentInvert_conjTranspose_on_circle {z : ℂ} (hz : ‖z‖ = 1)
    (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    evalMat z (matLaurentInvert (laurentConjTranspose F)) = (evalMat z F)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, evalMat_apply, evalMat_apply, star_evalC_on_circle hz]
  congr 1
  ext k
  simp [LaurentPolynomial.invert_apply, coeff_laurentConj]

/-- `laurentConjTranspose` reverses multiplication: $(F G)^\dagger = G^\dagger F^\dagger$. -/
theorem laurentConjTranspose_mul (F G : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    laurentConjTranspose (F * G) = laurentConjTranspose G * laurentConjTranspose F := by
  apply eq_of_evalMat_eq_on_circle
  intro z hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hz' : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have h1 := evalMat_matLaurentInvert_conjTranspose_on_circle hz' (F * G)
  have h2 := evalMat_matLaurentInvert_conjTranspose_on_circle hz' F
  have h3 := evalMat_matLaurentInvert_conjTranspose_on_circle hz' G
  rw [evalMat_matLaurentInvert (inv_ne_zero hz0), inv_inv] at h1 h2 h3
  rw [h1, evalMat_mul (inv_ne_zero hz0), Matrix.conjTranspose_mul, ← h2, ← h3, ← evalMat_mul hz0]

/-- `laurentConjTranspose` commutes with `matLaurentInvert`. -/
theorem laurentConjTranspose_matLaurentInvert (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    laurentConjTranspose (matLaurentInvert F) = matLaurentInvert (laurentConjTranspose F) := by
  ext k i j
  simp

/-- A matrix Laurent polynomial has degree at most $n$ if all coefficients with $|k| > n$ vanish. -/
def HasMatLaurentDegreeLe (n : ℕ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, (n : ℤ) < |k| → F.coeff k = 0

/-- Characterization of `HasMatLaurentDegreeLe`. -/
theorem hasMatLaurentDegreeLe_iff (n : ℕ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    HasMatLaurentDegreeLe n F ↔ ∀ k : ℤ, (n : ℤ) < |k| → F.coeff k = 0 := Iff.rfl

/-- Matrix Laurent coefficients beyond the degree bound vanish. -/
theorem HasMatLaurentDegreeLe.coeff_eq_zero {n : ℕ} {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]}
    (hF : HasMatLaurentDegreeLe n F) {k : ℤ} (hk : (n : ℤ) < |k|) : F.coeff k = 0 := hF k hk

/-- A matrix Laurent polynomial has exact degree $n$ (`main.tex:240`): degree $\le n$ with
$C_n \neq 0$ or $C_{-n} \neq 0$. -/
structure HasMatLaurentDegree (n : ℕ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) : Prop where
  /-- All coefficients with $|k| > n$ vanish. -/
  degreeLe : HasMatLaurentDegreeLe n F
  /-- At least one of $C_n$ or $C_{-n}$ is nonzero. -/
  leading_ne_zero : F.coeff n ≠ 0 ∨ F.coeff (-(n : ℤ)) ≠ 0

/-- The set $\mathcal{P}_n$ of matrix Laurent polynomials of degree $\le n$ mapping $U(1)$ into
$SU(2)$ (Definition 1, `main.tex:254–256`). -/
structure memP (n : ℕ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) : Prop where
  /-- All coefficients with $|k| > n$ vanish. -/
  degreeLe : HasMatLaurentDegreeLe n F
  /-- Evaluation on $U(1)$ takes values in $SU(2)$. -/
  eval_mem_su2 : ∀ η : ℂ, ‖η‖ = 1 → evalMat η F ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The parity-constrained subset $\mathcal{E}_n \subseteq \mathcal{P}_n$ whose nonzero exponents
all have the same parity as $n$ (Definition 1, `main.tex:257–259`). -/
structure memE (n : ℕ) (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) : Prop where
  /-- Membership in $\mathcal{P}_n$. -/
  toMemP : memP n F
  /-- Odd-offset coefficients $C_{-n + k}$ ($k$ odd) vanish. -/
  coeff_odd_eq_zero : ∀ k : ℤ, Odd k → F.coeff (-(n : ℤ) + k) = 0

/-- Primitive matrix $E_P(t) = t P + t^{-1} (I - P)$ (`eq:primitive`, `main.tex:209`). -/
noncomputable def primitiveMatrix (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  LaurentPolynomial.C P * LaurentPolynomial.T 1 +
    LaurentPolynomial.C (1 - P) * LaurentPolynomial.T (-1)

/-- Coefficient formula for `primitiveMatrix`. -/
theorem coeff_primitiveMatrix (P : Matrix (Fin 2) (Fin 2) ℂ) (k : ℤ) :
    (primitiveMatrix P).coeff k =
      (if k = 1 then P else 0) + (if k = -1 then 1 - P else 0) := by
  rw [primitiveMatrix, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single (1 : ℤ) P + Finsupp.single (-1 : ℤ) (1 - P)) k = _
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  congr 1 <;> simp [eq_comm]

/-- Right-multiplication by `primitiveMatrix P` shifts Laurent exponents by $\pm 1$:
$(F E_P)_k = F_{k-1} P + F_{k+1} (I - P)$ (`main.tex:317`). -/
theorem coeff_mul_primitiveMatrix (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹])
    (P : Matrix (Fin 2) (Fin 2) ℂ) (k : ℤ) :
    (F * primitiveMatrix P).coeff k =
      F.coeff (k - 1) * P + F.coeff (k + 1) * (1 - P) := by
  rw [primitiveMatrix, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp [sub_eq_add_neg]

/-- Evaluation of `primitiveMatrix P` at $z \neq 0$ is $z P + z^{-1} (I - P)$. -/
theorem evalMat_primitiveMatrix {z : ℂ} (hz : z ≠ 0) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMat z (primitiveMatrix P) = z • P + z⁻¹ • (1 - P) := by
  rw [primitiveMatrix, evalMat_add, evalMat_mul hz, evalMat_mul hz, evalMat_C, evalMat_C,
    evalMat_T, evalMat_T]
  simp

/-- `primitiveMatrix P` evaluated at $t = 1$ equals $I$ (`main.tex:393`). -/
theorem evalMat_one_primitiveMatrix (P : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMat 1 (primitiveMatrix P) = 1 := by
  rw [evalMat_primitiveMatrix one_ne_zero]
  simp

/-- Inverse of a primitive matrix: $E_P(t) E_{I-P}(t) = I$. -/
theorem primitiveMatrix_mul_one_sub {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsRankOneProj P) :
    primitiveMatrix P * primitiveMatrix (1 - P) = 1 := by
  apply eq_of_evalMat_eq_on_circle
  intro z hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [evalMat_mul hz0, evalMat_primitiveMatrix hz0, evalMat_primitiveMatrix hz0, evalMat_one,
    sub_sub_cancel]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.mul_self, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.mul_self, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := (isRankOneProj_one_sub hP).mul_self
  calc
    (z • P + z⁻¹ • (1 - P)) * (z • (1 - P) + z⁻¹ • P)
      = (z * z) • (P * (1 - P)) + (z * z⁻¹) • (P * P) +
          (z⁻¹ * z) • ((1 - P) * (1 - P)) + (z⁻¹ * z⁻¹) • ((1 - P) * P) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm z⁻¹ z]
            abel
    _ = 1 := by
          rw [hPQ, hQP, hP.mul_self, hQQ, mul_inv_cancel₀ hz0, inv_mul_cancel₀ hz0]
          simp

/-- Conjugating a primitive matrix by a unitary: $U E_P(t) U^\dagger = E_{U P U^\dagger}(t)$
(`main.tex:230`). -/
theorem conj_primitiveMatrix {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    LaurentPolynomial.C U * primitiveMatrix P * LaurentPolynomial.C Uᴴ =
      primitiveMatrix (U * P * Uᴴ) := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  apply eq_of_evalMat_eq_on_circle
  intro z hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [evalMat_mul hz0, evalMat_mul hz0, evalMat_C, evalMat_C,
    evalMat_primitiveMatrix hz0, evalMat_primitiveMatrix hz0]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, hUU]

/-- For any rank-1 orthogonal projector $P$, $E_P(t) \in \mathcal{E}_1$ (Definition 1,
`main.tex:243`). -/
theorem primitiveMatrix_memE {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsRankOneProj P) :
    memE 1 (primitiveMatrix P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk
    rw [coeff_primitiveMatrix]
    have h1 : k ≠ 1 := by intro h; subst h; simp at hk
    have h2 : k ≠ -1 := by intro h; subst h; simp at hk
    simp [h1, h2]
  · intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    rw [evalMat_primitiveMatrix hη0, Matrix.mem_specialUnitaryGroup_iff,
      Matrix.mem_unitaryGroup_iff]
    have hinv : η⁻¹ = star η := by
      have hmul : η * star η = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
      exact inv_eq_of_mul_eq_one_right hmul
    constructor
    · have hstar : star (η • P + η⁻¹ • (1 - P)) = η⁻¹ • P + η • (1 - P) := by
        change (η • P + η⁻¹ • (1 - P))ᴴ = _
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hP.isHermitian.eq, (isRankOneProj_one_sub hP).isHermitian.eq, hinv, star_star]
      rw [hstar]
      have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.mul_self, sub_self]
      have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.mul_self, sub_self]
      have hQQ : (1 - P) * (1 - P) = 1 - P := (isRankOneProj_one_sub hP).mul_self
      calc
        (η • P + η⁻¹ • (1 - P)) * (η⁻¹ • P + η • (1 - P))
          = (η * η⁻¹) • (P * P) + (η * η) • (P * (1 - P)) +
              (η⁻¹ * η⁻¹) • ((1 - P) * P) + (η⁻¹ * η) • ((1 - P) * (1 - P)) := by
                simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                  mul_comm η⁻¹ η]
                abel
        _ = 1 := by
              rw [hPQ, hQP, hP.mul_self, hQQ, mul_inv_cancel₀ hη0, inv_mul_cancel₀ hη0]
              simp
    · obtain ⟨u, hu, rfl⟩ := (isRankOneProj_iff_bloch P).mp hP
      have h1 : η • ((2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) +
          η⁻¹ • (1 - (2⁻¹ : ℂ) • (1 + TauCeti.pauli u)) =
          ((η + η⁻¹) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((η - η⁻¹) / 2) • TauCeti.pauli u := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
      rw [h1, Matrix.det_fin_two, TauCeti.pauli_apply]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      have huc : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
        have : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hu
        exact_mod_cast (by nlinarith : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1)
      have hmul : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0
      linear_combination -(((η - η⁻¹) / 2) ^ 2) * huc + hmul +
        (((η - η⁻¹) / 2) ^ 2 * (u 1 : ℂ) ^ 2) * Complex.I_sq
  · rintro k ⟨m, rfl⟩
    rw [coeff_primitiveMatrix]
    have h1 : -((1 : ℕ) : ℤ) + (2 * m + 1) ≠ 1 := by omega
    have h2 : -((1 : ℕ) : ℤ) + (2 * m + 1) ≠ -1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]

/-- Base case $\mathcal{P}_0 = SU(2)$ (Definition 1, `main.tex:243`). -/
theorem memP_zero_iff (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    memP 0 F ↔ ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, F = LaurentPolynomial.C U := by
  constructor
  · rintro ⟨hdeg, hsu⟩
    refine ⟨F.coeff 0, ?_, ?_⟩
    · have h1 := hsu 1 (by simp)
      have hF : F = LaurentPolynomial.C (F.coeff 0) := by
        ext k i j
        by_cases hk : k = 0
        · subst hk; simp
        · have habs : (0 : ℤ) < |k| := abs_pos.mpr hk
          simp [LaurentPolynomial.C_apply, hk, hdeg k habs]
      rwa [hF, evalMat_C] at h1
    · ext k i j
      by_cases hk : k = 0
      · subst hk; simp
      · have habs : (0 : ℤ) < |k| := abs_pos.mpr hk
        simp [LaurentPolynomial.C_apply, hk, hdeg k habs]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      have hne : k ≠ 0 := by intro h; subst h; simp at hk
      simp [LaurentPolynomial.C_apply, hne]
    · intro η _
      rwa [evalMat_C]

/-- Base case $\mathcal{E}_0 = SU(2)$ (Definition 1, `main.tex:243`). -/
theorem memE_zero_iff (F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]) :
    memE 0 F ↔ ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, F = LaurentPolynomial.C U := by
  constructor
  · exact fun h ↦ (memP_zero_iff F).mp h.toMemP
  · rintro ⟨U, hU, rfl⟩
    refine ⟨(memP_zero_iff _).mpr ⟨U, hU, rfl⟩, ?_⟩
    rintro k ⟨m, rfl⟩
    have hne : -((0 : ℕ) : ℤ) + (2 * m + 1) ≠ 0 := by omega
    rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- The product $E_0 E_{P_1}(t) \cdots E_{P_n}(t)$ (`eq:FEE`, `main.tex:215`). -/
noncomputable def prodPrimitive (E₀ : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  LaurentPolynomial.C E₀ * (List.ofFn (fun i ↦ primitiveMatrix (P i))).prod

/-- Unfolding `prodPrimitive` at $n = 0$. -/
@[simp]
theorem prodPrimitive_zero (E₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ) :
    prodPrimitive E₀ P = LaurentPolynomial.C E₀ := by
  simp [prodPrimitive]

/-- Right-splitting `prodPrimitive` at $n + 1$: $E_0 E_{P_1}\cdots E_{P_{n+1}} =
(E_0 E_{P_1}\cdots E_{P_n}) E_{P_{n+1}}$. -/
theorem prodPrimitive_succ (E₀ : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (P : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    prodPrimitive E₀ P =
      prodPrimitive E₀ (fun i : Fin n ↦ P i.castSucc) * primitiveMatrix (P (Fin.last n)) := by
  simp only [prodPrimitive, List.ofFn_succ', List.prod_concat, mul_assoc]

/-- Section 2 Equation (1) (`main.tex:196–198`): an alternating product of controlled-$W$ and
controlled-$W^\dagger$ in arbitrary orthonormal bases factors into two primitive matrices at
$t = e^{i\theta/2}$. -/
theorem alternating_control_eq_primitive_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    ((1 - P) + Complex.exp (θ * Complex.I) • P) *
      ((1 - Q) + Complex.exp (-(θ * Complex.I)) • Q) =
    evalMat (Complex.exp ((θ / 2 : ℝ) * Complex.I)) (primitiveMatrix P) *
      evalMat (Complex.exp ((θ / 2 : ℝ) * Complex.I)) (primitiveMatrix (1 - Q)) := by
  have ht0 : Complex.exp ((θ / 2 : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [evalMat_primitiveMatrix ht0, evalMat_primitiveMatrix ht0, sub_sub_cancel]
  have hinv : (Complex.exp ((θ / 2 : ℝ) * Complex.I))⁻¹ =
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) := (Complex.exp_neg _).symm
  rw [hinv]
  have hmul1 : Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp ((θ / 2 : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul2 : Complex.exp (-((θ / 2 : ℝ) * Complex.I)) *
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul3 : Complex.exp ((θ / 2 : ℝ) * Complex.I) *
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmul4 : Complex.exp (-((θ / 2 : ℝ) * Complex.I)) *
      Complex.exp ((θ / 2 : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hmul5 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hmul1, hmul2, hmul3, hmul4, hmul5, one_smul]
  abel

/-- Construct a matrix Laurent polynomial $a(z) I + b(z) i X + c(z) i Y + d(z) i Z$ from four
scalar Laurent polynomials (`main.tex:340`). -/
noncomputable def su2FromPauli (a b c d : ℂ[T;T⁻¹]) : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹] :=
  liftScalar a +
    liftScalar b * LaurentPolynomial.C (Complex.I • pauliX) +
    liftScalar c * LaurentPolynomial.C (Complex.I • pauliY) +
    liftScalar d * LaurentPolynomial.C (Complex.I • pauliZ)

/-- Coefficient formula for `su2FromPauli`. -/
theorem coeff_su2FromPauli (a b c d : ℂ[T;T⁻¹]) (k : ℤ) :
    (su2FromPauli a b c d).coeff k =
      a.coeff k • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (b.coeff k * Complex.I) • pauliX +
      (c.coeff k * Complex.I) • pauliY +
      (d.coeff k * Complex.I) • pauliZ := by
  have hterm : ∀ (f : ℂ[T;T⁻¹]) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (liftScalar f * LaurentPolynomial.C M).coeff k = f.coeff k • M := by
    intro f M
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero,
      add_zero, coeff_liftScalar, Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul]
    simp [smul_eq_mul]
  have h1 : Matrix.scalar (Fin 2) (a.coeff k) = a.coeff k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  simp only [su2FromPauli, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_liftScalar, hterm,
    h1, smul_smul]

/-- Evaluation of `su2FromPauli` at $z \neq 0$. -/
theorem evalMat_su2FromPauli {z : ℂ} (hz : z ≠ 0) (a b c d : ℂ[T;T⁻¹]) :
    evalMat z (su2FromPauli a b c d) =
      evalC z a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (evalC z b * Complex.I) • pauliX +
      (evalC z c * Complex.I) • pauliY +
      (evalC z d * Complex.I) • pauliZ := by
  simp only [su2FromPauli, evalMat_add, evalMat_mul hz, evalMat_liftScalar, evalMat_C,
    Matrix.smul_mul, one_mul, smul_smul]

/-- The $\langle + | \cdot | + \rangle$ matrix element of `su2FromPauli a b c d` at $z \neq 0$
equals $a(z) + i b(z)$. -/
theorem braPlusKetPlus_evalMat_su2FromPauli {z : ℂ} (hz : z ≠ 0) (a b c d : ℂ[T;T⁻¹]) :
    braPlusKetPlus (evalMat z (su2FromPauli a b c d)) = evalC z a + Complex.I * evalC z b := by
  rw [evalMat_su2FromPauli hz, braPlusKetPlus_pauli_comb]

end Papers.arxiv_1806_10236
