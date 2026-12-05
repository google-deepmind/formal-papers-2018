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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1806_10236.Composition
public import Papers.arxiv_1806_10236.RootSeparation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steps 4–6 Error Propagation and Bit-Precision Budget (Section 4.2 of `arXiv:1806.10236`)

This module formalizes Steps 4–6 of Section 4 (`main.tex:619–647, 832–988`) of Jeongwan Haah,
*Product Decomposition of Periodic Functions in Quantum Signal Processing* (`arXiv:1806.10236`):

- `step4_dft_exact` and `step4_dft_perturbation`: Step 4 matrix DFT recovery and perturbation;
- `l2_opNorm_sq_le_trace_re`, `l2_opNorm_unitary_eq_one`, `l2_opNorm_rankOneProj_eq_one`;
- `step5_leading_norm_ge`, `step5_projector_error`, `step5_coeff_recursion`,
  `step5_iterated_error`: Step 5 leading-coefficient norm monotonicity and exact constants
  `3, 6, 36, 76` (`main.tex:886–961`);
- `step6_product_telescoping`, `step6_end_to_end_accuracy`, `exists_bit_precision_bound`:
  Step 6 telescoping product error, $30\varepsilon$ end-to-end bound, and explicit
  $R = O(N \log(N/\varepsilon))$ bit budget satisfying `eq:Rest` (`main.tex:963–988`).
-/

public section

namespace Papers.arxiv_1806_10236

open LaurentPolynomial Matrix

/-- **Section 4, Step 4 Exact Matrix DFT** (`main.tex:621–625`):
for any matrix Laurent polynomial $F$ of degree $\le n$ and any $D \ge 2n + 1$, every
coefficient $F_j$ ($|j| \le n$) is recovered exactly by the $D$-point discrete Fourier
transform of $F(e^{2\pi i k / D})$. -/
theorem step4_dft_exact {n D : ℕ} (hD : 2 * n + 1 ≤ D)
    {F : (Matrix (Fin 2) (Fin 2) ℂ)[T;T⁻¹]} (hF : HasMatLaurentDegreeLe n F)
    {j : ℤ} (hj : |j| ≤ (n : ℤ)) :
    F.coeff j = (D : ℂ)⁻¹ • ∑ k ∈ Finset.range D,
      (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (-j)) •
        evalMat (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)) F := by
  ext r s
  have hdeg_rs : HasLaurentDegreeLe n (entryLaurent F r s) := by
    rw [hasLaurentDegreeLe_iff]
    intro m hm
    rw [coeff_entryLaurent, hF.coeff_eq_zero hm, Matrix.zero_apply]
  have hrec := discrete_fourier_coeff_eq hD hdeg_rs hj
  rw [coeff_entryLaurent] at hrec
  rw [hrec, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, evalMat_apply]

/-- **Section 4, Step 4 Matrix DFT Perturbation** (`main.tex:855–883`):
if the twiddle factors $w_k \in U(1)$ are approximated to accuracy $\eta_{\mathrm{tw}}$ and the
sample matrices $F_k$ ($\|F_k\| \le 1$) are approximated to operator-norm accuracy $\delta$,
then the approximate $D$-point DFT has operator-norm error at most
$\delta + \eta_{\mathrm{tw}}(1 + \delta)$. -/
theorem step4_dft_perturbation {D : ℕ} (hD : 0 < D)
    (w w' : ℕ → ℂ) (F F' : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    {η_tw δ : ℝ} (hη : 0 ≤ η_tw)
    (hw : ∀ k ∈ Finset.range D, ‖w k‖ = 1)
    (hdw : ∀ k ∈ Finset.range D, ‖w' k - w k‖ ≤ η_tw)
    (hF : ∀ k ∈ Finset.range D, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F k)‖ ≤ 1)
    (hdF : ∀ k ∈ Finset.range D,
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F' k - F k)‖ ≤ δ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      ((D : ℂ)⁻¹ • (∑ k ∈ Finset.range D, w' k • F' k) -
       (D : ℂ)⁻¹ • (∑ k ∈ Finset.range D, w k • F k))‖ ≤
      δ + η_tw * (1 + δ) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [← smul_sub, ← Finset.sum_sub_distrib, map_smul, norm_smul, norm_inv, Complex.norm_natCast,
    map_sum]
  have hsum : ‖∑ k ∈ Finset.range D,
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (w' k • F' k - w k • F k)‖ ≤
      (D : ℝ) * (δ + η_tw * (1 + δ)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range D,
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (w' k • F' k - w k • F k)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range D, (δ + η_tw * (1 + δ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsplit : w' k • F' k - w k • F k =
              w k • (F' k - F k) + (w' k - w k) • F' k := by module
          have hF'_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F' k)‖ ≤ 1 + δ := by
            have htri := norm_add_le
              (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F k))
              (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F' k - F k))
            rw [← map_add, add_sub_cancel] at htri
            linarith [hF k hk, hdF k hk]
          rw [hsplit, map_add, map_smul, map_smul]
          have htri := norm_add_le
            (w k • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F' k - F k))
            ((w' k - w k) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F' k))
          rw [norm_smul, norm_smul, hw k hk, one_mul] at htri
          have hmul := mul_le_mul (hdw k hk) hF'_le (norm_nonneg _) hη
          linarith [hdF k hk]
      _ = (D : ℝ) * (δ + η_tw * (1 + δ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    (D : ℝ)⁻¹ * ‖_‖ ≤ (D : ℝ)⁻¹ * ((D : ℝ) * (δ + η_tw * (1 + δ))) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD_pos.le)
    _ = δ + η_tw * (1 + δ) := by field_simp [ne_of_gt hD_pos]

/-! ## Section 4, Step 5: Peeling Loop Error Propagation -/

/-- Helper: Cauchy–Schwarz operator norm bound $\|C\|^2 \le \mathrm{Re}\,\mathrm{Tr}(C^\dagger C)$
for any $2 \times 2$ complex matrix (`main.tex:921`). -/
theorem l2_opNorm_sq_le_trace_re (C : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖ ^ 2 ≤ ((Cᴴ * C).trace).re := by
  have htr : ((Cᴴ * C).trace).re =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_eq_sum, Complex.ofReal_re]
    simp only [Fin.sum_univ_two]
    ring
  rw [htr]
  have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖ ≤
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C x‖ ^ 2 ≤
        (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖(C.mulVec x.ofLp) i‖ ^ 2 ≤ (∑ j : Fin 2, ‖C i j‖ ^ 2) * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2
      rw [Matrix.mulVec, dotProduct]
      have hcs : (∑ j : Fin 2, ‖C i j‖ * ‖x.ofLp j‖) ^ 2 ≤
          (∑ j : Fin 2, ‖C i j‖ ^ 2) * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖C i j‖) (fun j ↦ ‖x.ofLp j‖)
      have htri : ‖∑ j : Fin 2, C i j * x.ofLp j‖ ≤ ∑ j : Fin 2, ‖C i j‖ * ‖x.ofLp j‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun j : Fin 2 ↦ C i j * x.ofLp j)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hsq' : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C x‖ ^ 2 ≤
        (Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]
      exact hsq
    have hprod_nonneg : 0 ≤ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C x)]
  have hsq_final := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rwa [Real.sq_sqrt hnonneg] at hsq_final

/-- Helper: spectral norm of any $2 \times 2$ unitary matrix is $1$. -/
theorem l2_opNorm_unitary_eq_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U‖ = 1 := by
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hnorm_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Uᴴ * U)‖ =
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U‖ ^ 2 := by
    have h := CStarRing.norm_star_mul_self
      (x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U)
    rw [← map_star, ← map_mul] at h
    simpa [Matrix.star_eq_conjTranspose, sq] using h
  rw [hU_mul, map_one] at hnorm_sq
  change ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ = _ at hnorm_sq
  rw [ContinuousLinearMap.norm_id] at hnorm_sq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U)]

/-- Helper: spectral norm of any rank-1 orthogonal projector is $1$ (hence $\le 1$). -/
theorem l2_opNorm_rankOneProj_eq_one {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsRankOneProj P) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ = 1 := by
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ := by
    have h := CStarRing.norm_star_mul_self
      (x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P)
    rw [← map_star, ← map_mul] at h
    have hPhP : star P * P = P := by
      rw [Matrix.star_eq_conjTranspose, hP.isHermitian.eq, hP.mul_self]
    rw [hPhP] at h
    simpa [sq] using h.symm
  have hne : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ ≠ 0 := by
    intro h0
    have hP0 : P = 0 := by
      have hmap0 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = 0 := norm_eq_zero.mp h0
      exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective (by simpa using hmap0)
    have htr := hP.trace_eq_one
    rw [hP0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact mul_left_cancel₀ hne (by linarith [sq ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖])

/-- Helper: `‖toEuclideanCLM (A * B)‖ ≤ ‖toEuclideanCLM A‖ * ‖toEuclideanCLM B‖`. -/
private theorem l2_opNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A * B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B‖ := by
  rw [map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Helper: `‖toEuclideanCLM Aᴴ‖ = ‖toEuclideanCLM A‖`. -/
private theorem l2_opNorm_conjTranspose_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Aᴴ‖ =
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ := by
  have : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Aᴴ =
      star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) := by
    rw [← map_star, Matrix.star_eq_conjTranspose]
  rw [this, norm_star]

/-- Helper: `‖A.trace‖ ≤ 2 * ‖toEuclideanCLM A‖` for $2 \times 2$ complex matrices
(`main.tex:918–920`). -/
private theorem norm_trace_le_two_mul_l2_opNorm (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A.trace‖ ≤ 2 * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ := by
  have hdiag : ∀ i : Fin 2, ‖A i i‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ := by
    intro i
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have happly := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e
    rw [he_norm, mul_one] at happly
    have hcomp : ‖A i i‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e‖ := by
      have h1 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e) i
      have hval : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e).ofLp i = A i i := by
        change (A.mulVec e.ofLp) i = A i i
        simp [e, Matrix.mulVec, dotProduct]
      rwa [hval] at h1
    exact hcomp.trans happly
  rw [Matrix.trace_fin_two]
  exact (norm_add_le _ _).trans (by linarith [hdiag 0, hdiag 1])

/-- **Section 4, Step 5 Leading-Coefficient Norm Monotonicity** (`main.tex:888–902`):
in a product $F^{(n)}(t) = E_0 E_{P_1}(t) \cdots E_{P_n}(t)$, the leading coefficients satisfy
$\|C^{(m)}_{\pm m}\| \ge \|C^{(n)}_{\pm n}\|$ for every $m \le n$. -/
theorem step5_leading_norm_ge {n m : ℕ} (hmn : m ≤ n)
    (E₀ : Matrix (Fin 2) (Fin 2) ℂ) (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ i, IsRankOneProj (P i)) :
    let P_pref : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ P (Fin.castLE hmn i)
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((prodPrimitive E₀ P).coeff (n : ℤ))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((prodPrimitive E₀ P_pref).coeff (m : ℤ))‖ ∧
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((prodPrimitive E₀ P).coeff (-(n : ℤ)))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((prodPrimitive E₀ P_pref).coeff (-(m : ℤ)))‖ := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨le_rfl, le_rfl⟩
  | succ r ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have hmr : m ≤ r := Nat.lt_succ_iff.mp hlt
      let P_init : Fin r → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ P i.castSucc
      have hP_init : ∀ i, IsRankOneProj (P_init i) := fun i ↦ hP i.castSucc
      have hih := ih hmr P_init hP_init
      have hlead := coeff_leading_prodPrimitive E₀ P
      have hlead_init := coeff_leading_prodPrimitive E₀ P_init
      have hpos_step :
          (prodPrimitive E₀ P).coeff ((r + 1 : ℕ) : ℤ) =
            (prodPrimitive E₀ P_init).coeff (r : ℤ) * P (Fin.last r) := by
        rw [hlead.1, hlead_init.1, List.ofFn_succ', List.prod_concat, Matrix.mul_assoc]
      have hneg_step :
          (prodPrimitive E₀ P).coeff (-((r + 1 : ℕ) : ℤ)) =
            (prodPrimitive E₀ P_init).coeff (-(r : ℤ)) * (1 - P (Fin.last r)) := by
        rw [hlead.2, hlead_init.2, List.ofFn_succ', List.prod_concat, Matrix.mul_assoc]
      have hnormP : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P (Fin.last r))‖ = 1 :=
        l2_opNorm_rankOneProj_eq_one (hP (Fin.last r))
      have hnormQ : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 - P (Fin.last r))‖ = 1 :=
        l2_opNorm_rankOneProj_eq_one (isRankOneProj_one_sub (hP (Fin.last r)))
      have hle_pos :
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            ((prodPrimitive E₀ P).coeff ((r + 1 : ℕ) : ℤ))‖ ≤
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            ((prodPrimitive E₀ P_init).coeff (r : ℤ))‖ := by
        rw [hpos_step]
        exact (l2_opNorm_mul_le _ _).trans (by rw [hnormP, mul_one])
      have hle_neg :
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            ((prodPrimitive E₀ P).coeff (-((r + 1 : ℕ) : ℤ)))‖ ≤
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            ((prodPrimitive E₀ P_init).coeff (-(r : ℤ)))‖ := by
        rw [hneg_step]
        exact (l2_opNorm_mul_le _ _).trans (by rw [hnormQ, mul_one])
      exact ⟨hle_pos.trans hih.1, hle_neg.trans hih.2⟩

/-- **Section 4, Step 5 Projector Perturbation Bound** (`main.tex:910–939`):
if $\|C\| \ge \gamma > 0$ and $\|\tilde{C} - C\| \le \delta \le \gamma / 2$, then
1. $\|\tilde{C}^\dagger \tilde{C} - C^\dagger C\| \le 3 \|C\| \delta$,
2. $|\mathrm{Tr}(\tilde{C}^\dagger \tilde{C}) - \mathrm{Tr}(C^\dagger C)| \le 6 \|C\| \delta$,
3. $\|\mathrm{projOfRankOne}(\tilde{C}) - \mathrm{projOfRankOne}(C)\| \le 36 \gamma^{-1} \delta$. -/
theorem step5_projector_error {C C' : Matrix (Fin 2) (Fin 2) ℂ}
    {γ δ : ℝ} (hγ : 0 < γ) (hC : γ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖)
    (hδ : 0 ≤ δ) (hδ_half : δ ≤ γ / 2)
    (herr : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C' - C)‖ ≤ δ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * C' - Cᴴ * C)‖ ≤
      3 * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖ * δ ∧
    ‖(C'ᴴ * C').trace - (Cᴴ * C).trace‖ ≤
      6 * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖ * δ ∧
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (projOfRankOne C' - projOfRankOne C)‖ ≤
      36 * γ⁻¹ * δ := by
  set nC : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C‖
  set nC' : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C'‖
  have hnC_pos : 0 < nC := lt_of_lt_of_le hγ hC
  have hδ_le_half : δ ≤ nC / 2 := by linarith
  have hnC'_le : nC' ≤ 2 * nC := by
    have htri := norm_add_le
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C' - C))
    rw [← map_add, add_sub_cancel] at htri
    linarith
  have hnC'_ge : nC / 2 ≤ nC' := by
    have htri := norm_add_le
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C')
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C - C'))
    rw [← map_add, add_sub_cancel] at htri
    have hneg : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C - C')‖ =
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C' - C)‖ := by
      rw [show C - C' = -(C' - C) by abel, map_neg, norm_neg]
    rw [hneg] at htri
    linarith
  have hdiff_gram : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * C' - Cᴴ * C)‖ ≤
      3 * nC * δ := by
    have hsplit : C'ᴴ * C' - Cᴴ * C = C'ᴴ * (C' - C) + (C' - C)ᴴ * C := by
      rw [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul]
      abel
    rw [hsplit, map_add]
    have htri := norm_add_le
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * (C' - C)))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((C' - C)ᴴ * C))
    have h1 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * (C' - C))‖ ≤ 2 * nC * δ := by
      refine (l2_opNorm_mul_le C'ᴴ (C' - C)).trans ?_
      rw [l2_opNorm_conjTranspose_eq]
      exact mul_le_mul hnC'_le herr (norm_nonneg _) (by positivity)
    have h2 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((C' - C)ᴴ * C)‖ ≤ δ * nC := by
      refine (l2_opNorm_mul_le (C' - C)ᴴ C).trans ?_
      rw [l2_opNorm_conjTranspose_eq]
      exact mul_le_mul_of_nonneg_right herr hnC_pos.le
    linarith
  have hdiff_tr : ‖(C'ᴴ * C').trace - (Cᴴ * C).trace‖ ≤ 6 * nC * δ := by
    rw [← Matrix.trace_sub]
    exact (norm_trace_le_two_mul_l2_opNorm _).trans (by linarith)
  have htrC_re : nC ^ 2 ≤ ((Cᴴ * C).trace).re := l2_opNorm_sq_le_trace_re C
  have htrC'_re : nC ^ 2 / 4 ≤ ((C'ᴴ * C').trace).re := by
    have h1 := l2_opNorm_sq_le_trace_re C'
    have h2 : (nC / 2) ^ 2 ≤ nC' ^ 2 := pow_le_pow_left₀ (by positivity) hnC'_ge 2
    linarith
  have htrC_im : ((Cᴴ * C).trace).im = 0 := by
    rw [trace_conjTranspose_mul_self_eq_sum, Complex.ofReal_im]
  have htrC'_im : ((C'ᴴ * C').trace).im = 0 := by
    rw [trace_conjTranspose_mul_self_eq_sum, Complex.ofReal_im]
  have htrC_norm : nC ^ 2 ≤ ‖(Cᴴ * C).trace‖ := by
    have heq : (Cᴴ * C).trace = (((Cᴴ * C).trace).re : ℂ) := by
      apply Complex.ext <;> simp [htrC_im]
    rw [heq, Complex.norm_of_nonneg (by nlinarith)]
    exact htrC_re
  have htrC'_norm : nC ^ 2 / 4 ≤ ‖(C'ᴴ * C').trace‖ := by
    have heq : (C'ᴴ * C').trace = (((C'ᴴ * C').trace).re : ℂ) := by
      apply Complex.ext <;> simp [htrC'_im]
    rw [heq, Complex.norm_of_nonneg (by nlinarith)]
    exact htrC'_re
  have hC_ne : C ≠ 0 := by
    intro h0
    dsimp only [nC] at hnC_pos
    rw [h0, map_zero, norm_zero] at hnC_pos
    exact lt_irrefl 0 hnC_pos
  have hC'_ne : C' ≠ 0 := by
    intro h0
    have hnC'_pos : 0 < nC' := by linarith
    dsimp only [nC'] at hnC'_pos
    rw [h0, map_zero, norm_zero] at hnC'_pos
    exact lt_irrefl 0 hnC'_pos
  have htrC_ne : (Cᴴ * C).trace ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (sq_pos_of_pos hnC_pos) htrC_norm)
  have htrC'_ne : (C'ᴴ * C').trace ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) htrC'_norm)
  have hCgram_norm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Cᴴ * C)‖ = nC ^ 2 := by
    have h := CStarRing.norm_star_mul_self
      (x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C)
    rw [← map_star, ← map_mul] at h
    simpa [Matrix.star_eq_conjTranspose, sq] using h
  have hproj_diff :
      projOfRankOne C' - projOfRankOne C =
        ((C'ᴴ * C').trace)⁻¹ • (C'ᴴ * C' - Cᴴ * C) +
        (((Cᴴ * C).trace - (C'ᴴ * C').trace) /
          ((C'ᴴ * C').trace * (Cᴴ * C).trace)) • (Cᴴ * C) := by
    have hP : projOfRankOne C = ((Cᴴ * C).trace)⁻¹ • (Cᴴ * C) := by
      have h := trace_smul_projOfRankOne hC_ne
      have hmul := congr_arg (((Cᴴ * C).trace)⁻¹ • ·) h
      rwa [smul_smul, inv_mul_cancel₀ htrC_ne, one_smul] at hmul
    have hP' : projOfRankOne C' = ((C'ᴴ * C').trace)⁻¹ • (C'ᴴ * C') := by
      have h := trace_smul_projOfRankOne hC'_ne
      have hmul := congr_arg (((C'ᴴ * C').trace)⁻¹ • ·) h
      rwa [smul_smul, inv_mul_cancel₀ htrC'_ne, one_smul] at hmul
    rw [hP, hP', smul_sub]
    have hcoeff : ((C'ᴴ * C').trace)⁻¹ - ((Cᴴ * C).trace)⁻¹ =
        ((Cᴴ * C).trace - (C'ᴴ * C').trace) / ((C'ᴴ * C').trace * (Cᴴ * C).trace) := by
      field_simp [htrC_ne, htrC'_ne]
    rw [← hcoeff, sub_smul]
    abel
  refine ⟨hdiff_gram, hdiff_tr, ?_⟩
  rw [hproj_diff, map_add, map_smul, map_smul]
  have htri := norm_add_le
    (((C'ᴴ * C').trace)⁻¹ • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * C' - Cᴴ * C))
    ((((Cᴴ * C).trace - (C'ᴴ * C').trace) / ((C'ᴴ * C').trace * (Cᴴ * C).trace)) •
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Cᴴ * C))
  rw [norm_smul, norm_smul, norm_inv, norm_div, norm_mul, norm_sub_rev, hCgram_norm] at htri
  have hinv_trC' : ‖(C'ᴴ * C').trace‖⁻¹ ≤ 4 / nC ^ 2 := by
    have := inv_anti₀ (by positivity : (0 : ℝ) < nC ^ 2 / 4) htrC'_norm
    rwa [inv_div] at this
  have hinv_trC : ‖(Cᴴ * C).trace‖⁻¹ ≤ 1 / nC ^ 2 := by
    have := inv_anti₀ (sq_pos_of_pos hnC_pos) htrC_norm
    rwa [one_div]
  have hterm1 : ‖(C'ᴴ * C').trace‖⁻¹ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C'ᴴ * C' - Cᴴ * C)‖ ≤
      12 * nC⁻¹ * δ := by
    calc
      _ ≤ (4 / nC ^ 2) * (3 * nC * δ) :=
            mul_le_mul hinv_trC' hdiff_gram (norm_nonneg _) (by positivity)
      _ = 12 * nC⁻¹ * δ := by field_simp [ne_of_gt hnC_pos]; ring
  have hterm2 : ‖(C'ᴴ * C').trace - (Cᴴ * C).trace‖ /
      (‖(C'ᴴ * C').trace‖ * ‖(Cᴴ * C).trace‖) * nC ^ 2 ≤ 24 * nC⁻¹ * δ := by
    rw [div_eq_mul_inv, mul_inv]
    have hprod_inv : ‖(C'ᴴ * C').trace‖⁻¹ * ‖(Cᴴ * C).trace‖⁻¹ ≤ (4 / nC ^ 2) * (1 / nC ^ 2) :=
      mul_le_mul hinv_trC' hinv_trC (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    have hmid : ‖(C'ᴴ * C').trace - (Cᴴ * C).trace‖ *
        (‖(C'ᴴ * C').trace‖⁻¹ * ‖(Cᴴ * C).trace‖⁻¹) ≤
        (6 * nC * δ) * ((4 / nC ^ 2) * (1 / nC ^ 2)) :=
      mul_le_mul hdiff_tr hprod_inv (by positivity) (by positivity)
    calc
      _ ≤ (6 * nC * δ) * ((4 / nC ^ 2) * (1 / nC ^ 2)) * nC ^ 2 :=
            mul_le_mul_of_nonneg_right hmid (sq_nonneg nC)
      _ = 24 * nC⁻¹ * δ := by field_simp [ne_of_gt hnC_pos]; ring
  have hinv_le : nC⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ hC
  have h36 : 36 * nC⁻¹ * δ ≤ 36 * γ⁻¹ * δ := by
    have := mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 36)
    exact mul_le_mul_of_nonneg_right this hδ
  linarith

/-- **Section 4, Step 5 Coefficient Recursion Bound (`eq:deltaMminus1`, `main.tex:940–957`)**:
under $\|C_{k \pm 1}\| \le 1$, $\|P\| \le 1$, $\|Q\| \le 1$, $\|\tilde{C}_{k \pm 1} - C_{k \pm 1}\|
\le \delta$, $\|\tilde{P} - P\| \le \beta \le 1$, $\|\tilde{Q} - Q\| \le \beta \le 1$, with
$\beta \le 36 \gamma^{-1} \delta$ and $0 < \gamma \le 1$, the updated coefficient satisfies
$\|\tilde{C}_{k-1}\tilde{Q} + \tilde{C}_{k+1}\tilde{P} - (C_{k-1} Q + C_{k+1} P)\| \le
2(2\delta + \beta) \le 76 \gamma^{-1} \delta$. -/
theorem step5_coeff_recursion
    {C_lo C_hi C_lo' C_hi' P P' Q Q' : Matrix (Fin 2) (Fin 2) ℂ}
    {γ δ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hβ1 : β ≤ 1)
    (hβ_bound : β ≤ 36 * γ⁻¹ * δ)
    (hClo : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C_lo‖ ≤ 1)
    (hChi : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C_hi‖ ≤ 1)
    (hP : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ ≤ 1)
    (hQ : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q‖ ≤ 1)
    (hdClo : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C_lo' - C_lo)‖ ≤ δ)
    (hdChi : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (C_hi' - C_hi)‖ ≤ δ)
    (hdP : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P' - P)‖ ≤ β)
    (hdQ : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Q' - Q)‖ ≤ β) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      ((C_lo' * Q' + C_hi' * P') - (C_lo * Q + C_hi * P))‖ ≤ 76 * γ⁻¹ * δ := by
  have hpair : ∀ (A A' B B' : Matrix (Fin 2) (Fin 2) ℂ),
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ ≤ 1 →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B‖ ≤ 1 →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A' - A)‖ ≤ δ →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (B' - B)‖ ≤ β →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A' * B' - A * B)‖ ≤ 2 * δ + β := by
    intro A A' B B' hA hB hdA hdB
    have hB' : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B'‖ ≤ 2 := by
      have htri := norm_add_le
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (B' - B))
      rw [← map_add, add_sub_cancel] at htri
      linarith
    have hsplit : A' * B' - A * B = (A' - A) * B' + A * (B' - B) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit, map_add]
    have h1 := (l2_opNorm_mul_le (A' - A) B').trans
      (mul_le_mul hdA hB' (norm_nonneg _) hδ)
    have h2 := (l2_opNorm_mul_le A (B' - B)).trans
      (mul_le_mul hA hdB (norm_nonneg _) zero_le_one)
    exact (norm_add_le _ _).trans (by linarith)
  have hsplit : (C_lo' * Q' + C_hi' * P') - (C_lo * Q + C_hi * P) =
      (C_lo' * Q' - C_lo * Q) + (C_hi' * P' - C_hi * P) := by abel
  rw [hsplit, map_add]
  have h1 := hpair C_lo C_lo' Q Q' hClo hQ hdClo hdQ
  have h2 := hpair C_hi C_hi' P P' hChi hP hdChi hdP
  have hγinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).mpr hγ1
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  nlinarith

/-- **Section 4, Step 5 Iterated Error Bound** (`main.tex:958–961`):
if a decreasing sequence of errors satisfies $\delta_{m-1} \le K \delta_m$ ($K \ge 0$), then
$\delta_m \le K^{M - m} \delta_M$ for all $m \le M$. -/
theorem step5_iterated_error {M : ℕ} {K : ℝ} (hK : 0 ≤ K) {δ : ℕ → ℝ}
    (hstep : ∀ m < M, δ m ≤ K * δ (m + 1)) :
    ∀ m ≤ M, δ m ≤ K ^ (M - m) * δ M := by
  intro m hm
  have hdiff : ∀ k : ℕ, k ≤ M → δ (M - k) ≤ K ^ k * δ M := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ M := by omega
      have hlt : M - (k + 1) < M := by omega
      have hsucc : M - (k + 1) + 1 = M - k := by omega
      have h1 := hstep (M - (k + 1)) hlt
      rw [hsucc] at h1
      calc
        δ (M - (k + 1)) ≤ K * δ (M - k) := h1
        _ ≤ K * (K ^ k * δ M) := mul_le_mul_of_nonneg_left (ih hk_le) hK
        _ = K ^ (k + 1) * δ M := by rw [pow_succ']; ring
  have hsub : M - (M - m) = m := by omega
  simpa only [hsub] using hdiff (M - m) (Nat.sub_le M m)

/-! ## Section 4, Step 6: Telescoping Product Bound and Bit-Precision Budget -/

/-- Ordered matrix product $\prod_{i=0}^{m-1} E_i$ (left-to-right). -/
def matListProd : ∀ {m : ℕ}, (Fin m → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | _ + 1, E => matListProd (fun i ↦ E i.castSucc) * E (Fin.last _)

/-- **Section 4, Step 6 Telescoping Product Bound** (`main.tex:970–975`):
for matrices $E_0, \dots, E_{m-1}$ with $\|E_i\| \le 1$ and approximations $\tilde{E}_i$ with
$\|\tilde{E}_i - E_i\| \le \eta_i$ ($\eta_i \ge 0$),
$\|\tilde{E}_0 \cdots \tilde{E}_{m-1} - E_0 \cdots E_{m-1}\| \le
\sum_{i=0}^{m-1} \eta_i \prod_{j > i} (1 + \eta_j)$. -/
theorem step6_product_telescoping {m : ℕ} (E E' : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (η : Fin m → ℝ) (hη : ∀ i, 0 ≤ η i)
    (hE : ∀ i, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E i)‖ ≤ 1)
    (herr : ∀ i, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E' i - E i)‖ ≤ η i) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (matListProd E' - matListProd E)‖ ≤
      ∑ i : Fin m, η i * ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (1 + η j) := by
  induction m with
  | zero => simp [matListProd]
  | succ r ih =>
    let E_init : Fin r → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ E i.castSucc
    let E'_init : Fin r → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ E' i.castSucc
    let η_init : Fin r → ℝ := fun i ↦ η i.castSucc
    have hE_prod_le : ∀ {k : ℕ} (F : Fin k → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F i)‖ ≤ 1) →
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (matListProd F)‖ ≤ 1 := by
      intro k F hF
      induction k with
      | zero => simp [matListProd]
      | succ q ihq =>
        rw [matListProd]
        exact (l2_opNorm_mul_le _ _).trans
          ((mul_le_mul (ihq _ fun i ↦ hF i.castSucc) (hF (Fin.last q))
            (norm_nonneg _) zero_le_one).trans (by norm_num))
    have hih := ih E_init E'_init η_init (fun i ↦ hη i.castSucc) (fun i ↦ hE i.castSucc)
      (fun i ↦ herr i.castSucc)
    have hE'_last : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E' (Fin.last r))‖ ≤
        1 + η (Fin.last r) := by
      have htri := norm_add_le
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E (Fin.last r)))
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E' (Fin.last r) - E (Fin.last r)))
      rw [← map_add, add_sub_cancel] at htri
      linarith [hE (Fin.last r), herr (Fin.last r)]
    have hsplit : matListProd E' - matListProd E =
        (matListProd E'_init - matListProd E_init) * E' (Fin.last r) +
          matListProd E_init * (E' (Fin.last r) - E (Fin.last r)) := by
      simp only [matListProd, E_init, E'_init]
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have h1 := (l2_opNorm_mul_le (matListProd E'_init - matListProd E_init) (E' (Fin.last r))).trans
      (mul_le_mul hih hE'_last (norm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη i.castSucc)
          (Finset.prod_nonneg fun j _ ↦ by linarith [hη j.castSucc])))
    have h2 := (l2_opNorm_mul_le (matListProd E_init) (E' (Fin.last r) - E (Fin.last r))).trans
      (mul_le_mul (hE_prod_le E_init (fun i ↦ hE i.castSucc)) (herr (Fin.last r))
        (norm_nonneg _) zero_le_one)
    have hbound : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (matListProd E' - matListProd E)‖ ≤
        (∑ i : Fin r, η_init i *
          ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (1 + η_init j)) *
          (1 + η (Fin.last r)) + η (Fin.last r) := by
      rw [hsplit, map_add]
      exact (norm_add_le _ _).trans (by linarith)
    refine hbound.trans (le_of_eq ?_)
    rw [Fin.sum_univ_castSucc, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc]
      congr 1
      have hfilt : Finset.univ.filter (fun j : Fin (r + 1) ↦ i.castSucc < j) =
          insert (Fin.last r)
            ((Finset.univ.filter (fun j : Fin r ↦ i < j)).map
              ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
          constructor
          · intro hlt; exact ⟨k, hlt, rfl⟩
          · rintro ⟨k', hlt, hEq⟩
            have := Fin.castSucc_injective r hEq
            rwa [← this]
      have hnotmem : Fin.last r ∉
          (Finset.univ.filter (fun j : Fin r ↦ i < j)).map
            ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro k _ hEq
        exact Fin.castSucc_ne_last k hEq
      rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
      rfl
    · have hempty : Finset.univ.filter (fun j : Fin (r + 1) ↦ Fin.last r < j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Fin.le_last j
      rw [hempty, Finset.prod_empty, mul_one]

/-- Helper: relation between `evalMat t (prodPrimitive E₀ P)` and `matListProd`. -/
private theorem evalMat_prodPrimitive_eq_matListProd {m : ℕ}
    (E₀ : Matrix (Fin 2) (Fin 2) ℂ) (P : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    {t : ℂ} (ht : t ≠ 0) :
    evalMat t (prodPrimitive E₀ P) =
      E₀ * matListProd (fun i : Fin m ↦ evalMat t (primitiveMatrix (P i))) := by
  induction m with
  | zero => simp [prodPrimitive_zero, matListProd, evalMat_C]
  | succ r ih =>
    rw [prodPrimitive_succ, evalMat_mul ht, ih, matListProd, Matrix.mul_assoc]

/-- **Section 4, Step 6 End-to-End Accuracy Guarantee** (`main.tex:640–645, 963–988`):
given approximate $E_0'$ and $P_1', \dots, P_{2n}'$ ($n \le N$) with operator-norm errors at most
$\Gamma \ge 0$ satisfying `eq:Rest`,
$(2N + 1) \cdot 2\Gamma \cdot (1 + 2\Gamma)^{2N + 1} \le \varepsilon$,
and given that the exact product realizes $a(t^2) + i b(t^2)$ which is $26\varepsilon$-close to
$A(t^2) + i B(t^2)$ on $U(1)$ (Step 1 condition (ii)), the reconstructed QSP amplitude
$\langle + | \tilde{E}_0 \tilde{E}_1(t) \cdots \tilde{E}_{2n}(t) | + \rangle$
is $30\varepsilon$-close to $A(t^2) + i B(t^2)$ for every $t \in U(1)$. -/
theorem step6_end_to_end_accuracy {N n : ℕ} (hnN : n ≤ N) {ε Γ : ℝ}
    (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (hRest : (2 * (N : ℝ) + 1) * (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1) ≤ ε)
    {A B a b : ℂ[T;T⁻¹]}
    (hstep1 : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(evalC z a + Complex.I * evalC z b) - (evalC z A + Complex.I * evalC z B)‖ ≤ 26 * ε)
    {E₀ E₀' : Matrix (Fin 2) (Fin 2) ℂ}
    (hE₀ : E₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {P P' : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ∀ i, IsRankOneProj (P i))
    (hexact : ∀ t : ℂ, ‖t‖ = 1 →
      braPlusKetPlus (evalMat t (prodPrimitive E₀ P)) =
        evalC (t ^ 2) a + Complex.I * evalC (t ^ 2) b)
    (hdE₀ : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E₀' - E₀)‖ ≤ Γ)
    (hdP : ∀ i, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P' i - P i)‖ ≤ Γ)
    {t : ℂ} (ht : ‖t‖ = 1) :
    ‖braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
      (evalC (t ^ 2) A + Complex.I * evalC (t ^ 2) B)‖ ≤ 30 * ε := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ht2 : ‖t ^ 2‖ = 1 := by rw [norm_pow, ht, one_pow]
  -- Assemble the `2n + 1` factors `E_all` and `E'_all`
  let E_all : Fin (2 * n + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
    Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) E₀
      (fun i ↦ evalMat t (primitiveMatrix (P i)))
  let E'_all : Fin (2 * n + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
    Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) E₀'
      (fun i ↦ evalMat t (primitiveMatrix (P' i)))
  have hcons_prod : ∀ {k : ℕ} (M₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (Ms : Fin k → Matrix (Fin 2) (Fin 2) ℂ),
      matListProd (Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) M₀ Ms) =
        M₀ * matListProd Ms := by
    intro k M₀ Ms
    induction k with
    | zero =>
      simp only [matListProd, Matrix.mul_one, Fin.last_zero, Fin.cons_zero]
      exact Matrix.one_mul M₀
    | succ q ihq =>
      rw [matListProd]
      have hinit :
          (fun i : Fin (q + 1) ↦
            Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) M₀ Ms i.castSucc) =
          Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) M₀ (fun i : Fin q ↦ Ms i.castSucc) := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      have hlast :
          Fin.cons (α := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) M₀ Ms (Fin.last (q + 1)) =
            Ms (Fin.last q) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [hinit, hlast, ihq, matListProd, Matrix.mul_assoc]
  have hE_norm : ∀ i : Fin (2 * n + 1),
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E_all i)‖ ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [E_all]; rw [Fin.cons_zero]
      exact le_of_eq (l2_opNorm_unitary_eq_one (Matrix.mem_specialUnitaryGroup_iff.mp hE₀).1)
    · dsimp only [E_all]; rw [Fin.cons_succ]
      have hU := (primitiveMatrix_memE (hP j)).toMemP.eval_mem_su2 t ht
      exact le_of_eq (l2_opNorm_unitary_eq_one (Matrix.mem_specialUnitaryGroup_iff.mp hU).1)
  have hE_err : ∀ i : Fin (2 * n + 1),
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E'_all i - E_all i)‖ ≤ 2 * Γ := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [E'_all, E_all]; rw [Fin.cons_zero, Fin.cons_zero]
      linarith
    · dsimp only [E'_all, E_all]; rw [Fin.cons_succ, Fin.cons_succ]
      have hdiff : evalMat t (primitiveMatrix (P' j)) - evalMat t (primitiveMatrix (P j)) =
          (t - t⁻¹) • (P' j - P j) := by
        rw [evalMat_primitiveMatrix ht0, evalMat_primitiveMatrix ht0]
        ext r s
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
      rw [hdiff, map_smul, norm_smul]
      have htnorm : ‖t - t⁻¹‖ ≤ 2 := by
        calc
          ‖t - t⁻¹‖ ≤ ‖t‖ + ‖t⁻¹‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_inv, ht, inv_one]; norm_num
      exact mul_le_mul htnorm (hdP j) (norm_nonneg _) zero_le_two
  have htele := step6_product_telescoping E_all E'_all (fun _ ↦ 2 * Γ)
    (fun _ ↦ by linarith) hE_norm hE_err
  have htele_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (evalMat t (prodPrimitive E₀' P') - evalMat t (prodPrimitive E₀ P))‖ ≤ ε := by
    rw [evalMat_prodPrimitive_eq_matListProd E₀' P' ht0,
      evalMat_prodPrimitive_eq_matListProd E₀ P ht0,
      ← hcons_prod E₀', ← hcons_prod E₀]
    refine htele.trans ?_
    have h1g : (1 : ℝ) ≤ 1 + 2 * Γ := by linarith
    have hsum_le :
        (∑ i : Fin (2 * n + 1), (2 * Γ) *
          ∏ _j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ i < j), (1 + 2 * Γ)) ≤
        (2 * (N : ℝ) + 1) * (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1) := by
      have hterm_le : ∀ i : Fin (2 * n + 1),
          (2 * Γ) *
            (∏ _j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ i < j), (1 + 2 * Γ)) ≤
          (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1) := by
        intro i
        rw [Finset.prod_const]
        have hcard_le : (Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ i < j)).card ≤
            2 * N + 1 := by
          have h1 : (Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ i < j)).card ≤
              (Finset.univ : Finset (Fin (2 * n + 1))).card := Finset.card_filter_le _ _
          rw [Finset.card_fin] at h1
          omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1g hcard_le) (by linarith)
      calc
        _ ≤ ∑ _i : Fin (2 * n + 1), ((2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ((2 * n + 1 : ℕ) : ℝ) * ((2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (2 * (N : ℝ) + 1) * ((2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (2 * n + 1 : ℕ) ≤ 2 * N + 1 := by omega
              exact_mod_cast this
        _ = (2 * (N : ℝ) + 1) * (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1) := by ring
    exact hsum_le.trans hRest
  have hbra_diff :
      ‖braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
        braPlusKetPlus (evalMat t (prodPrimitive E₀ P))‖ ≤ ε := by
    have hlin : braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
        braPlusKetPlus (evalMat t (prodPrimitive E₀ P)) =
        braPlusKetPlus (evalMat t (prodPrimitive E₀' P') - evalMat t (prodPrimitive E₀ P)) := by
      rw [braPlusKetPlus_eq, braPlusKetPlus_eq, braPlusKetPlus_eq]
      simp only [Matrix.sub_apply]
      ring
    rw [hlin]
    exact (norm_braPlusKetPlus_le _).trans htele_le
  have hsplit_final :
      braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
        (evalC (t ^ 2) A + Complex.I * evalC (t ^ 2) B) =
      (braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
        braPlusKetPlus (evalMat t (prodPrimitive E₀ P))) +
      ((evalC (t ^ 2) a + Complex.I * evalC (t ^ 2) b) -
        (evalC (t ^ 2) A + Complex.I * evalC (t ^ 2) B)) := by
    rw [hexact t ht]; ring
  rw [hsplit_final]
  have htri := norm_add_le
    (braPlusKetPlus (evalMat t (prodPrimitive E₀' P')) -
      braPlusKetPlus (evalMat t (prodPrimitive E₀ P)))
    ((evalC (t ^ 2) a + Complex.I * evalC (t ^ 2) b) -
      (evalC (t ^ 2) A + Complex.I * evalC (t ^ 2) B))
  linarith [hbra_diff, hstep1 (t ^ 2) ht2]

/-- **Section 4, Step 6 Bit-Precision Budget (`eq:Rest`, `main.tex:980–981`)**:
for any $N \ge 1$ and $0 < \varepsilon \le 1/100$, there exists an integer bit precision
$R \le (2N + 5) \log_2(80 N / \varepsilon) + 13$ (i.e., $R = O(N \log(N/\varepsilon))$)
such that $\Gamma = 400 N^3 \varepsilon^{-1} (76 N \varepsilon^{-1})^{2N} 2^{-R}$ satisfies
$(2N + 1) \cdot 2\Gamma \cdot (1 + 2\Gamma)^{2N + 1} \le \varepsilon$. -/
theorem exists_bit_precision_bound {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ R : ℕ,
      (R : ℝ) ≤ (2 * (N : ℝ) + 5) * Real.logb 2 (80 * (N : ℝ) / ε) + 13 ∧
      let Γ : ℝ := 400 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) *
        (2 : ℝ) ^ (-(R : ℤ))
      (2 * (N : ℝ) + 1) * (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1) ≤ ε := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set X : ℝ := 80 * (N : ℝ) / ε
  have hX_ge : 8000 ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ hε]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.logb 2 X := Real.logb_pos one_lt_two (by linarith)
  set target : ℝ := (2 * (N : ℝ) + 5) * Real.logb 2 X + 12
  have htarget_pos : 0 < target := by positivity
  set R : ℕ := ⌈target⌉₊
  have hR_le : (R : ℝ) ≤ target + 1 := (Nat.ceil_lt_add_one htarget_pos.le).le
  have hR_ge : target ≤ (R : ℝ) := Nat.le_ceil target
  refine ⟨R, by dsimp only [target] at hR_le; linarith, ?_⟩
  dsimp only
  set Γ : ℝ := 400 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) * (2 : ℝ) ^ (-(R : ℤ))
  have hΓ_nonneg : 0 ≤ Γ := by positivity
  -- Bound `2 * Γ ≤ ε / (6 * (2 * N + 1))` so `(1 + 2 * Γ)^(2N + 1) ≤ exp(1/3) ≤ 3`
  have h2R_ge : 4096 * X ^ (2 * N + 5) ≤ (2 : ℝ) ^ R := by
    have h1 : (2 : ℝ) ^ target ≤ (2 : ℝ) ^ R := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hR_ge
    have h2 : (2 : ℝ) ^ target = 4096 * X ^ (2 * N + 5) := by
      dsimp only [target]
      rw [Real.rpow_add zero_lt_two, mul_comm (2 * (N : ℝ) + 5) (Real.logb 2 X),
        Real.rpow_mul zero_lt_two.le, Real.rpow_logb zero_lt_two (by norm_num) hX_pos,
        show (2 * (N : ℝ) + 5 : ℝ) = ((2 * N + 5 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (2 : ℝ) ^ (12 : ℝ) = (4096 : ℝ) by norm_num]
      ring
    linarith
  have h2Γ_le : 2 * Γ ≤ ε / (6 * (2 * (N : ℝ) + 1)) := by
    have hnum_le : 800 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) *
        (6 * (2 * (N : ℝ) + 1)) ≤ 4096 * X ^ (2 * N + 5) * ε := by
      have h76_le : 76 * (N : ℝ) * ε⁻¹ ≤ X := by
        dsimp only [X]; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hε]
      have hpow_le : (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) ≤ X ^ (2 * N) :=
        pow_le_pow_left₀ (by positivity) h76_le (2 * N)
      have hX5 : X ^ (2 * N + 5) = X ^ (2 * N) * X ^ 5 := pow_add X (2 * N) 5
      have hrem : 800 * (N : ℝ) ^ 3 * ε⁻¹ * (6 * (2 * (N : ℝ) + 1)) ≤ 4096 * X ^ 5 * ε := by
        have h2N1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
        have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr (by linarith)
        have hX_eq : X * ε = 80 * (N : ℝ) := by dsimp only [X]; field_simp [ne_of_gt hε]
        have hX4 : 8000 ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX_ge 4
        have hN4 : (N : ℝ) ^ 4 ≤ X ^ 4 := by
          have hNX : (N : ℝ) ≤ X := by
            dsimp only [X]; rw [le_div_iff₀ hε]; nlinarith
          exact pow_le_pow_left₀ hN_pos.le hNX 4
        have hLHS : 800 * (N : ℝ) ^ 3 * ε⁻¹ * (6 * (2 * (N : ℝ) + 1)) ≤
            14400 * (N : ℝ) ^ 4 * ε⁻¹ := by
          have hmul : 0 ≤ 800 * (N : ℝ) ^ 3 * ε⁻¹ := by positivity
          have h6 := mul_le_mul_of_nonneg_left
            (show 6 * (2 * (N : ℝ) + 1) ≤ 18 * (N : ℝ) by linarith) hmul
          linarith
        have hRHS : 14400 * (N : ℝ) ^ 4 * ε⁻¹ ≤ 4096 * (X ^ 4 * (80 * (N : ℝ))) := by
          have h1 : (N : ℝ) ^ 4 * ε⁻¹ ≤ (N : ℝ) * X ^ 4 := by
            have hNX3 : (N : ℝ) ^ 3 * ε⁻¹ ≤ X ^ 4 := by
              have hN_le_X : (N : ℝ) ≤ X := by dsimp only [X]; rw [le_div_iff₀ hε]; nlinarith
              have hε_le_X : ε⁻¹ ≤ X := by
                dsimp only [X]; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hε]
              calc
                (N : ℝ) ^ 3 * ε⁻¹ ≤ X ^ 3 * X :=
                  mul_le_mul (pow_le_pow_left₀ hN_pos.le hN_le_X 3) hε_le_X (by positivity)
                    (by positivity)
                _ = X ^ 4 := by ring
            nlinarith
          nlinarith
        have hX5ε : 4096 * X ^ 5 * ε = 4096 * (X ^ 4 * (80 * (N : ℝ))) := by
          calc
            4096 * X ^ 5 * ε = 4096 * (X ^ 4 * (X * ε)) := by ring
            _ = 4096 * (X ^ 4 * (80 * (N : ℝ))) := by rw [hX_eq]
        linarith
      rw [hX5]
      calc
        800 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) * (6 * (2 * (N : ℝ) + 1))
            = (800 * (N : ℝ) ^ 3 * ε⁻¹ * (6 * (2 * (N : ℝ) + 1))) *
              (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) := by ring
        _ ≤ (4096 * X ^ 5 * ε) * X ^ (2 * N) :=
              mul_le_mul hrem hpow_le (by positivity) (by positivity)
        _ = 4096 * (X ^ (2 * N) * X ^ 5) * ε := by ring
    dsimp only [Γ]
    rw [_root_.zpow_neg, zpow_natCast, le_div_iff₀ (by positivity)]
    have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
    calc
      2 * (400 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) * ((2 : ℝ) ^ R)⁻¹) *
          (6 * (2 * (N : ℝ) + 1))
          = (800 * (N : ℝ) ^ 3 * ε⁻¹ * (76 * (N : ℝ) * ε⁻¹) ^ (2 * N) *
              (6 * (2 * (N : ℝ) + 1))) / (2 : ℝ) ^ R := by ring
      _ ≤ (4096 * X ^ (2 * N + 5) * ε) / (2 : ℝ) ^ R :=
            div_le_div_of_nonneg_right hnum_le h2R_pos.le
      _ ≤ ((2 : ℝ) ^ R * ε) / (2 : ℝ) ^ R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2R_ge hε.le) h2R_pos.le
      _ = ε := by field_simp [ne_of_gt h2R_pos]
  -- Now `(1 + 2Γ)^(2N+1) ≤ exp((2N+1) * 2Γ) ≤ exp(ε/6) ≤ exp(1) ≤ 3 ≤ 6`
  have hpow_le6 : (1 + 2 * Γ) ^ (2 * N + 1) ≤ 6 := by
    have h1exp : 1 + 2 * Γ ≤ Real.exp (2 * Γ) := by linarith [Real.add_one_le_exp (2 * Γ)]
    have hexp_arg : ((2 * N + 1 : ℕ) : ℝ) * (2 * Γ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left h2Γ_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
      have hsimp : (2 * (N : ℝ) + 1) * (ε / (6 * (2 * (N : ℝ) + 1))) = ε / 6 := by
        field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]
      rw [hsimp] at hmul
      push_cast
      linarith
    have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc
      (1 + 2 * Γ) ^ (2 * N + 1) ≤ (Real.exp (2 * Γ)) ^ (2 * N + 1) :=
        pow_le_pow_left₀ (by linarith) h1exp (2 * N + 1)
      _ = Real.exp (((2 * N + 1 : ℕ) : ℝ) * (2 * Γ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_arg
      _ ≤ 6 := by linarith
  have hpref : (2 * (N : ℝ) + 1) * (2 * Γ) ≤ ε / 6 := by
    have hmul := mul_le_mul_of_nonneg_left h2Γ_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
    have hsimp : (2 * (N : ℝ) + 1) * (ε / (6 * (2 * (N : ℝ) + 1))) = ε / 6 := by
      field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]
    linarith
  calc
    (2 * (N : ℝ) + 1) * (2 * Γ) * (1 + 2 * Γ) ^ (2 * N + 1)
        ≤ (ε / 6) * 6 := mul_le_mul hpref hpow_le6 (by positivity) (by positivity)
    _ = ε := by ring

end Papers.arxiv_1806_10236
