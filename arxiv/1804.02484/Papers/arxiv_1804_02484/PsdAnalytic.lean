module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Rudi, Leonard Wossnig, Carlo
   Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini, "Approximating Hamiltonian
   dynamics with the Nyström method", arXiv:1804.02484, https://arxiv.org/abs/1804.02484, DOI:
   https://doi.org/10.22331/q-2020-02-20-234. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02484.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Section 4 Analytic Foundations: Unitary Perturbation, Horner Evaluation, and Lemmas 1–2

This module provides the deterministic and analytic ingredients for Section 4 (`sec:PSD`) of
`arXiv:1804.02484` completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Self-contained proofs of Nakamoto's unitary perturbation bound
  `‖exp(i H t) - exp(i H' t)‖ ≤ t ‖H - H'‖` (`norm_trueEvolutionOp_sub_le`) and the spectral
  Taylor truncation bound
  `‖exp(i H t) - ∑_{k=0}^K ((i t)^k / k!) H^k‖ ≤ (t ‖H‖)^{K+1} / (K+1)!`
  (`norm_trueEvolutionOp_sub_trunc_le`).
* Algebraic identities for the PSD Nyström approximation `Ĥ = A B⁺ Aᴴ`, Horner evaluation
  (`psdApproxState_eq_horner`), and block-sum Gram computation (lines 418–436, 470).
* **Lemma 1** (`lemma_base_decomposition`, `main.tex:498-519`).
* **Lemma 2** (`lemma_nystrom_analytic_bound`, `main.tex:525-562`), proved deterministically for
  every sample `s : Fin M → ι`.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

/-! ### Unitary evolution, Nakamoto perturbation bound, and spectral Taylor remainder -/

section ExponentialBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For Hermitian `H` and real `t`, `exp(i t H)` is unitary. -/
theorem trueEvolutionOp_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    trueEvolutionOp H t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', trueEvolutionOp_eq, star_eq_conjTranspose]
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  have hstar : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  rw [hstar, neg_smul]
  have hcomm : Commute (-((Complex.I * (t : ℂ)) • H)) ((Complex.I * (t : ℂ)) • H) :=
    (Commute.refl _).neg_left
  rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- For Hermitian `H` and real `t`, `‖exp(i t H)‖ ≤ 1`. -/
theorem norm_trueEvolutionOp_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖trueEvolutionOp H t‖ ≤ 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (trueEvolutionOp_mem_unitaryGroup hH t)
  have hsq : ‖trueEvolutionOp H t‖ * ‖trueEvolutionOp H t‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose, hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (trueEvolutionOp H t)]

/-- Expansion of the bilinear form `⟨y, (U diag(f) Uᴴ)(V diag(g) Vᴴ) x⟩` as a double sum over
eigenmodes. -/
theorem dotProduct_mul_diag_conj (U V : Matrix ι ι ℂ) (f g : ι → ℂ) (x y : ι → ℂ) :
    star y ⬝ᵥ ((U * diagonal f * Uᴴ * (V * diagonal g * Vᴴ)) *ᵥ x) =
      ∑ j : ι, ∑ k : ι,
        ((star y ᵥ* U) j * (Uᴴ * V) j k * (Vᴴ *ᵥ x) k) * (f j * g k) := by
  have h1 : (U * diagonal f * Uᴴ * (V * diagonal g * Vᴴ)) *ᵥ x =
      U *ᵥ (diagonal f *ᵥ ((Uᴴ * V) *ᵥ (diagonal g *ᵥ (Vᴴ *ᵥ x)))) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Matrix.dotProduct_mulVec]
  change ∑ j : ι, (star y ᵥ* U) j * (diagonal f *ᵥ ((Uᴴ * V) *ᵥ (diagonal g *ᵥ (Vᴴ *ᵥ x)))) j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  change (star y ᵥ* U) j * (f j * ∑ k : ι, (Uᴴ * V) j k * (diagonal g *ᵥ (Vᴴ *ᵥ x)) k) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Scalar derivative of the bilinear form `u ↦ ⟨y, (U diag(f u) Uᴴ)(V diag(g u) Vᴴ) x⟩` in `ℂ`. -/
theorem hasDerivAt_dotProduct_mul_diag_conj (U V : Matrix ι ι ℂ)
    (f f' g g' : ι → ℝ → ℂ) (x y : ι → ℂ) (s : ℝ)
    (hf : ∀ j, HasDerivAt (f j) (f' j s) s) (hg : ∀ k, HasDerivAt (g k) (g' k s) s) :
    HasDerivAt (fun u : ℝ =>
        star y ⬝ᵥ ((U * diagonal (fun j => f j u) * Uᴴ *
          (V * diagonal (fun k => g k u) * Vᴴ)) *ᵥ x))
      (star y ⬝ᵥ ((U * diagonal (fun j => f' j s) * Uᴴ *
          (V * diagonal (fun k => g k s) * Vᴴ) +
        U * diagonal (fun j => f j s) * Uᴴ *
          (V * diagonal (fun k => g' k s) * Vᴴ)) *ᵥ x)) s := by
  have hfun : (fun u : ℝ =>
      star y ⬝ᵥ ((U * diagonal (fun j => f j u) * Uᴴ *
        (V * diagonal (fun k => g k u) * Vᴴ)) *ᵥ x)) =
      fun u => ∑ j : ι, ∑ k : ι,
        ((star y ᵥ* U) j * (Uᴴ * V) j k * (Vᴴ *ᵥ x) k) * (f j u * g k u) :=
    funext fun u => dotProduct_mul_diag_conj U V _ _ x y
  rw [hfun, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mul_diag_conj U V _ _ x y, dotProduct_mul_diag_conj U V _ _ x y,
    ← Finset.sum_add_distrib]
  have hd : HasDerivAt (fun u : ℝ => ∑ j : ι, ∑ k : ι,
      ((star y ᵥ* U) j * (Uᴴ * V) j k * (Vᴴ *ᵥ x) k) * (f j u * g k u))
      (∑ j : ι, ∑ k : ι,
        ((star y ᵥ* U) j * (Uᴴ * V) j k * (Vᴴ *ᵥ x) k) *
          (f' j s * g k s + f j s * g' k s)) s := by
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
    exact ((hf j).mul (hg k)).const_mul _
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Bilinear Cauchy–Schwarz bound `‖⟨y, B x⟩‖ ≤ ‖B‖ * ‖x‖ * ‖y‖`. -/
theorem norm_dotProduct_mulVec_le (B : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ‖star y.ofLp ⬝ᵥ (B *ᵥ x.ofLp)‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  have h1 : star y.ofLp ⬝ᵥ (B *ᵥ x.ofLp) = inner ℂ y (matMulEuclidean B x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ofLp_matMulEuclidean]
  rw [h1]
  calc
    ‖inner ℂ y (matMulEuclidean B x)‖ ≤ ‖y‖ * ‖matMulEuclidean B x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_matMulEuclidean_le B x) (norm_nonneg y)
    _ = ‖B‖ * ‖x‖ * ‖y‖ := by ring

/-- Operator norm bound via bilinear forms: if `‖⟨y, A x⟩‖ ≤ C * ‖x‖ * ‖y‖` for all `x, y`,
then `‖A‖ ≤ C`. -/
theorem l2_opNorm_le_of_dotProduct_le (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : EuclideanSpace ℂ ι, ‖star y.ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖ * ‖y‖) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  let z : EuclideanSpace ℂ ι := matMulEuclidean A x
  have hz_eq : ((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A) x = z := by
    ext i; rw [ofLp_matMulEuclidean]; rfl
  rw [hz_eq]
  have hsq : ‖star z.ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ = ‖z‖ ^ 2 := by
    have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    have h2 : star z.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (‖z‖ : ℂ) ^ 2 := by
      simpa [z, ofLp_matMulEuclidean] using hinner
    rw [h2, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  have hle : ‖z‖ ^ 2 ≤ C * ‖x‖ * ‖z‖ := hsq ▸ h x z
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0]; exact mul_nonneg hC (norm_nonneg x)
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    nlinarith

/-- Spectral representation `exp(i u H) = U * diag(exp(i u λ_j)) * Uᴴ` for Hermitian `H`. -/
theorem trueEvolutionOp_eq_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ℝ) :
    trueEvolutionOp H u =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun j => Complex.exp (Complex.I * ((u * hH.eigenvalues j : ℝ) : ℂ))) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hUU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hUU'
  have hspec : H = U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  rw [trueEvolutionOp_eq]
  have hsmul : (Complex.I * (u : ℂ)) • H =
      U * diagonal (fun j => Complex.I * ((u * hH.eigenvalues j : ℝ) : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rhs; rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2
    congr 1
    ext j
    simp [Complex.ofReal_mul, mul_assoc]
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]
  · simp [Matrix.diagonal, h]

/-- **Nakamoto's unitary perturbation inequality** (`main.tex`, Lemma 1 proof, line 511):
for Hermitian matrices `H, H'` and `t ≥ 0`, `‖exp(i H t) - exp(i H' t)‖ ≤ t ‖H - H'‖`. -/
theorem norm_trueEvolutionOp_sub_le {H H' : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖trueEvolutionOp H t - trueEvolutionOp H' t‖ ≤ t * ‖H - H'‖ := by
  refine l2_opNorm_le_of_dotProduct_le _ (mul_nonneg ht (norm_nonneg _)) fun x y => ?_
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let V : Matrix ι ι ℂ := (hH'.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hVV' : Vᴴ * V = 1 := by
    simpa [V, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH'.eigenvectorUnitary
  have hH_spec : H = U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  have hH'_spec : H' = V * diagonal (fun k => (hH'.eigenvalues k : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH'.spectral_theorem
  let f : ι → ℝ → ℂ := fun j u => Complex.exp (Complex.I * ((u * hH.eigenvalues j : ℝ) : ℂ))
  let f' : ι → ℝ → ℂ := fun j u =>
    Complex.I * (hH.eigenvalues j : ℂ) * Complex.exp (Complex.I * ((u * hH.eigenvalues j : ℝ) : ℂ))
  let g : ι → ℝ → ℂ := fun k u =>
    Complex.exp (Complex.I * (((t - u) * hH'.eigenvalues k : ℝ) : ℂ))
  let g' : ι → ℝ → ℂ := fun k u =>
    -(Complex.I * (hH'.eigenvalues k : ℂ)) *
      Complex.exp (Complex.I * (((t - u) * hH'.eigenvalues k : ℝ) : ℂ))
  let φ : ℝ → ℂ := fun u =>
    star y.ofLp ⬝ᵥ ((trueEvolutionOp H u * trueEvolutionOp H' (t - u)) *ᵥ x.ofLp)
  have hφ_eq : φ = fun u => star y.ofLp ⬝ᵥ
      ((U * diagonal (fun j => f j u) * Uᴴ * (V * diagonal (fun k => g k u) * Vᴴ)) *ᵥ x.ofLp) := by
    funext u; simp only [φ, trueEvolutionOp_eq_spectral hH, trueEvolutionOp_eq_spectral hH', U, V,
      f, g]
  have hφ0 : φ 0 = star y.ofLp ⬝ᵥ (trueEvolutionOp H' t *ᵥ x.ofLp) := by
    simp [φ, trueEvolutionOp_eq, NormedSpace.exp_zero]
  have hφt : φ t = star y.ofLp ⬝ᵥ (trueEvolutionOp H t *ᵥ x.ofLp) := by
    simp [φ, trueEvolutionOp_eq, NormedSpace.exp_zero]
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (star y.ofLp ⬝ᵥ ((trueEvolutionOp H s * (Complex.I • (H - H')) *
        trueEvolutionOp H' (t - s)) *ᵥ x.ofLp)) s := by
    intro s
    have hf : ∀ j, HasDerivAt (f j) (f' j s) s := fun j => by
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((u * hH.eigenvalues j : ℝ) : ℂ))
          (Complex.I * (hH.eigenvalues j : ℂ)) s := by
        have hl : HasDerivAt (fun u : ℝ => u * hH.eigenvalues j) (hH.eigenvalues j) s := by
          simpa using (hasDerivAt_id s).mul_const (hH.eigenvalues j)
        have hc : HasDerivAt (fun u : ℝ => ((u * hH.eigenvalues j : ℝ) : ℂ))
            (hH.eigenvalues j : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hl
        simpa using hc.const_mul Complex.I
      simpa [f, f', mul_comm] using h1.cexp
    have hg : ∀ k, HasDerivAt (g k) (g' k s) s := fun k => by
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * (((t - u) * hH'.eigenvalues k : ℝ) : ℂ))
          (-(Complex.I * (hH'.eigenvalues k : ℂ))) s := by
        have hl : HasDerivAt (fun u : ℝ => (t - u) * hH'.eigenvalues k) (-hH'.eigenvalues k) s := by
          simpa using ((hasDerivAt_id s).const_sub t).mul_const (hH'.eigenvalues k)
        have hc : HasDerivAt (fun u : ℝ => (((t - u) * hH'.eigenvalues k : ℝ) : ℂ))
            ((-hH'.eigenvalues k : ℝ) : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hl
        simpa [Complex.ofReal_neg, mul_neg] using hc.const_mul Complex.I
      simpa [g, g', mul_comm] using h1.cexp
    have hd := hasDerivAt_dotProduct_mul_diag_conj U V f f' g g' x.ofLp y.ofLp s hf hg
    rw [← hφ_eq] at hd
    convert hd using 2
    congr 1
    have hleft : U * diagonal (fun j => f' j s) * Uᴴ =
        trueEvolutionOp H s * (Complex.I • H) := by
      rw [trueEvolutionOp_eq_spectral hH s]
      conv_rhs => rhs; rw [hH_spec]
      calc
        U * diagonal (fun j => f' j s) * Uᴴ
            = U * (diagonal (fun j => f j s) *
                diagonal (fun j => Complex.I * (hH.eigenvalues j : ℂ))) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; ext j; simp only [f, f']; ring
        _ = U * diagonal (fun j => f j s) * Uᴴ *
              (Complex.I • (U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ)) := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
              rfl
    have hright : V * diagonal (fun k => g' k s) * Vᴴ =
        -((Complex.I • H') * trueEvolutionOp H' (t - s)) := by
      rw [trueEvolutionOp_eq_spectral hH' (t - s)]
      conv_rhs => rhs; lhs; rw [hH'_spec]
      calc
        V * diagonal (fun k => g' k s) * Vᴴ
            = -(V * (diagonal (fun k => Complex.I * (hH'.eigenvalues k : ℂ)) *
                diagonal (fun k => g k s)) * Vᴴ) := by
              rw [Matrix.diagonal_mul_diagonal, ← Matrix.neg_mul, ← Matrix.mul_neg]
              congr 2; ext i j
              by_cases hij : i = j <;> simp [Matrix.diagonal, hij, g, g']
        _ = -(Complex.I • (V * diagonal (fun k => (hH'.eigenvalues k : ℂ)) * Vᴴ) *
              (V * diagonal (fun k => g k s) * Vᴴ)) := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Vᴴ V, hVV', Matrix.one_mul]
              rfl
    rw [hleft, hright, ← trueEvolutionOp_eq_spectral hH s,
      ← trueEvolutionOp_eq_spectral hH' (t - s)]
    simp only [Matrix.mul_neg, smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖star y.ofLp ⬝ᵥ ((trueEvolutionOp H s * (Complex.I • (H - H')) *
        trueEvolutionOp H' (t - s)) *ᵥ x.ofLp)‖ ≤ ‖H - H'‖ * ‖x‖ * ‖y‖ := by
    intro s _
    calc
      ‖star y.ofLp ⬝ᵥ ((trueEvolutionOp H s * (Complex.I • (H - H')) *
          trueEvolutionOp H' (t - s)) *ᵥ x.ofLp)‖
          ≤ ‖trueEvolutionOp H s * (Complex.I • (H - H')) * trueEvolutionOp H' (t - s)‖ *
              ‖x‖ * ‖y‖ := norm_dotProduct_mulVec_le _ x y
      _ ≤ ‖H - H'‖ * ‖x‖ * ‖y‖ := by
            have hnorm_op : ‖trueEvolutionOp H s * (Complex.I • (H - H')) *
                trueEvolutionOp H' (t - s)‖ ≤ ‖H - H'‖ := by
              calc
                ‖trueEvolutionOp H s * (Complex.I • (H - H')) * trueEvolutionOp H' (t - s)‖
                    ≤ ‖trueEvolutionOp H s * (Complex.I • (H - H'))‖ *
                        ‖trueEvolutionOp H' (t - s)‖ := Matrix.l2_opNorm_mul _ _
                _ ≤ (‖trueEvolutionOp H s‖ * ‖Complex.I • (H - H')‖) *
                      ‖trueEvolutionOp H' (t - s)‖ :=
                    mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
                _ ≤ (1 * (‖Complex.I‖ * ‖H - H'‖)) * 1 := by
                      have hsmul : ‖Complex.I • (H - H')‖ ≤ ‖Complex.I‖ * ‖H - H'‖ :=
                        norm_smul_le _ _
                      have h1 := norm_trueEvolutionOp_le_one hH s
                      have h2 := norm_trueEvolutionOp_le_one hH' (t - s)
                      gcongr
                _ = ‖H - H'‖ := by simp
            gcongr
  have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [hφt, hφ0, ← dotProduct_sub, ← Matrix.sub_mulVec, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg ht] at hmvt
  linarith

/-- Complex scalar Taylor remainder for `e^{i x}` (`x ∈ ℝ`):
`‖e^{i x} - ∑_{k=0}^K (i x)^k / k!‖ ≤ |x|^{K+1} / (K+1)!`. -/
theorem norm_cexp_I_mul_sub_sum_le :
    ∀ (K : ℕ) (x : ℝ),
      ‖Complex.exp (Complex.I * (x : ℂ)) -
          ∑ k ∈ Finset.range (K + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
        |x| ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  let R : ℕ → ℝ → ℂ := fun K x =>
    Complex.exp (Complex.I * (x : ℂ)) -
      ∑ k ∈ Finset.range (K + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)
  have hR_neg : ∀ K x, R K (-x) = star (R K x) := by
    intro K x
    simp only [R, map_sub, map_sum, map_div₀, map_pow, map_mul, Complex.star_def,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
      map_natCast]
    congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; ring
  have hnonneg : ∀ (K : ℕ) (x : ℝ), 0 ≤ x →
      ‖R K x‖ ≤ x ^ (K + 1) / ((K + 1).factorial : ℝ) := by
    intro K
    induction K with
    | zero =>
      intro x hx
      have hR0 : ∀ u : ℝ, R 0 u = Complex.exp (Complex.I * (u : ℂ)) - 1 := by
        intro u; simp [R]
      have hd : ∀ u : ℝ, HasDerivAt (R 0) (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
        intro u
        have hfun : R 0 = fun v : ℝ => Complex.exp (Complex.I * (v : ℂ)) - 1 := funext hR0
        rw [hfun]
        have h1 : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
          have := (hasDerivAt_id u).smul_const Complex.I
          simpa [Complex.real_smul, mul_comm] using this
        simpa [mul_comm] using h1.cexp.sub_const 1
      have hmvt := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hd u).hasDerivWithinAt)
        (fun u _ => by
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
        (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx)
      have h0 : R 0 0 = 0 := by simp [hR0]
      rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx, one_mul] at hmvt
      simpa using hmvt
    | succ K ih =>
      intro x hx
      have hderiv : ∀ u : ℝ, HasDerivAt (R (K + 1)) (Complex.I * R K u) u := by
        intro u
        have h1 : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
          have ha : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
            simpa [Complex.real_smul, mul_comm] using (hasDerivAt_id u).smul_const Complex.I
          simpa [mul_comm] using ha.cexp
        have h2 : HasDerivAt
            (fun v : ℝ => ∑ k ∈ Finset.range (K + 2),
              (Complex.I * (v : ℂ)) ^ k / (k.factorial : ℂ))
            (Complex.I * ∑ k ∈ Finset.range (K + 1),
              (Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) u := by
          have hfn_eq : (fun v : ℝ => ∑ k ∈ Finset.range (K + 2),
              (Complex.I * (v : ℂ)) ^ k / (k.factorial : ℂ)) =
              (fun v : ℝ =>
                (∑ k ∈ Finset.range (K + 1),
                  (Complex.I * (v : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ)) + 1) := by
            funext v
            rw [Finset.sum_range_succ']
            simp
          rw [hfn_eq]
          have hterm : ∀ k ∈ Finset.range (K + 1),
              HasDerivAt (fun v : ℝ => (Complex.I * (v : ℂ)) ^ (k + 1) /
                  (((k + 1).factorial : ℕ) : ℂ))
                (Complex.I * ((Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ))) u := by
            intro k _
            have ha : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
              simpa [Complex.real_smul, mul_comm] using (hasDerivAt_id u).smul_const Complex.I
            have hp := (ha.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℂ)
            convert hp using 1
            have hfac : (((k + 1).factorial : ℕ) : ℂ) =
                ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            rw [hfac, Nat.add_sub_cancel]
            field_simp [hne]
          have hsum := HasDerivAt.fun_sum hterm
          rw [Finset.mul_sum]
          exact hsum.add_const (1 : ℂ)
        have hsub := h1.sub h2
        convert hsub using 1
        dsimp only [R]
        ring
      have h0 : R (K + 1) 0 = 0 := by
        simp [R, Finset.sum_range_succ']
      have hcont : Continuous (fun u : ℝ => Complex.I * R K u) := by
        dsimp only [R]
        fun_prop
      have hftc : ∫ u in (0 : ℝ)..x, Complex.I * R K u = R (K + 1) x := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
          (hcont.intervalIntegrable 0 x)
        rwa [h0, sub_zero] at h
      rw [← hftc]
      calc
        ‖∫ u in (0 : ℝ)..x, Complex.I * R K u‖
            ≤ ∫ u in (0 : ℝ)..x, ‖Complex.I * R K u‖ :=
              intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ u in (0 : ℝ)..x, u ^ (K + 1) / ((K + 1).factorial : ℝ) := by
              refine intervalIntegral.integral_mono_on hx
                (hcont.norm.intervalIntegrable 0 x)
                (((continuous_pow (K + 1)).div_const _).intervalIntegrable 0 x)
                fun u hu => ?_
              rw [norm_mul, Complex.norm_I, one_mul]
              exact ih u hu.1
        _ = x ^ (K + 2) / ((K + 2).factorial : ℝ) := by
              rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _),
                sub_zero, div_div]
              congr 1
              push_cast [Nat.factorial_succ]
              ring
  intro K x
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg K x hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx]
    have hnorm : ‖R K x‖ = ‖R K (-x)‖ := by
      rw [hR_neg K x, Complex.star_def, RCLike.norm_conj]
    rw [hnorm]
    exact hnonneg K (-x) hnx

/-- Spectral Taylor truncation bound (`main.tex`, Lemma 1 proof, line 515):
for Hermitian `H`, `K : ℕ`, and `t ≥ 0`,
`‖exp(i H t) - ∑_{k=0}^K ((i t)^k / k!) H^k‖ ≤ (t ‖H‖)^{K+1} / (K+1)!`. -/
theorem norm_trueEvolutionOp_sub_trunc_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trueEvolutionOp H t -
        ∑ k ∈ Finset.range (K + 1), (((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) • H ^ k)‖ ≤
      (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem := hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hUU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hUU'
  let D : Matrix ι ι ℂ := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hspec : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  have hpow : ∀ k : ℕ, H ^ k = U * diagonal (fun i => (hH.eigenvalues i : ℂ) ^ k) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp [hUU]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hspec]
      calc
        U * diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * Uᴴ * (U * D * Uᴴ)
            = U * diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * (Uᴴ * U) * D * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * D) * Uᴴ := by
              rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (hH.eigenvalues i : ℂ) ^ (m + 1)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl
  have hexp : trueEvolutionOp H t =
      U * diagonal (fun i => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ := by
    rw [trueEvolutionOp_eq_spectral hH t]
    congr 2
    ext i
    simp [Complex.ofReal_mul, mul_assoc]
  have htrunc :
      ∑ k ∈ Finset.range (K + 1), (((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) • H ^ k) =
        U * diagonal (fun i =>
          ∑ k ∈ Finset.range (K + 1),
            (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * Uᴴ := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        (((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) • H ^ k) =
          U * diagonal (fun i =>
            (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * Uᴴ := by
      intro k _
      rw [hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2
      congr 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdiff :
      trueEvolutionOp H t -
          ∑ k ∈ Finset.range (K + 1), (((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) • H ^ k) =
        U * diagonal (fun i =>
          Complex.exp (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) -
            ∑ k ∈ Finset.range (K + 1),
              (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * Uᴴ := by
    rw [hexp, htrunc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul, mul_assoc]
    · simp [Matrix.diagonal, hij]
  rw [hdiff]
  have hnorm_conj :
      ‖U * diagonal (fun i =>
        Complex.exp (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range (K + 1),
            (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * Uᴴ‖ =
      ‖fun i =>
        Complex.exp (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range (K + 1),
            (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ := by
    have hUstar : Uᴴ = ((star hH.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) :=
      rfl
    rw [hUstar, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  rw [hnorm_conj]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  calc
    ‖Complex.exp (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range (K + 1),
          (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖
        ≤ |t * hH.eigenvalues i| ^ (K + 1) / ((K + 1).factorial : ℝ) :=
          norm_cexp_I_mul_sub_sum_le K (t * hH.eigenvalues i)
    _ ≤ (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
          rw [abs_mul, abs_of_nonneg ht, hH.l2_opNorm_eq_norm_eigenvalues]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm hH.eigenvalues i) ht

end ExponentialBounds

/-! ### Section 4 algebraic identities (Horner scheme, Nyström projection, block Gram sum) -/

section PsdAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First Penrose identity `X * X⁺ * X = X` for `matrixPinv`. -/
theorem mul_matrixPinv_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    X * matrixPinv X * X = X := by
  apply Matrix.toEuclideanLin.injective
  have h := (LinearMap.isMoorePenroseInverse_moorePenroseInverse X.toEuclideanLin).comp_comp_self
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixPinv, LinearMap.comp_assoc] using h

/-- Second Penrose identity `X⁺ * X * X⁺ = X⁺` for `matrixPinv`. -/
theorem matrixPinv_mul_self_mul_matrixPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    matrixPinv X * X * matrixPinv X = matrixPinv X := by
  apply Matrix.toEuclideanLin.injective
  have h := (LinearMap.isMoorePenroseInverse_moorePenroseInverse X.toEuclideanLin).comp_comp_self'
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixPinv, LinearMap.comp_assoc] using h

/-- Third Penrose identity `(X * X⁺)ᴴ = X * X⁺` for `matrixPinv`. -/
theorem isHermitian_mul_matrixPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    (X * matrixPinv X).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same, toEuclideanLin_matrixPinv]
  exact (LinearMap.isMoorePenroseInverse_moorePenroseInverse X.toEuclideanLin).isSymmetric_comp

/-- Fourth Penrose identity `(X⁺ * X)ᴴ = X⁺ * X` for `matrixPinv`. -/
theorem isHermitian_matrixPinv_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    (matrixPinv X * X).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same, toEuclideanLin_matrixPinv]
  exact (LinearMap.isMoorePenroseInverse_moorePenroseInverse X.toEuclideanLin).isSymmetric_comp'

/-- Uniqueness of the Moore–Penrose pseudoinverse `matrixPinv` from the four Penrose equations. -/
theorem matrixPinv_eq_of_penrose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {X : Matrix m n ℂ} {Y : Matrix n m ℂ}
    (h₁ : X * Y * X = X) (h₂ : Y * X * Y = Y)
    (h₃ : (X * Y).IsHermitian) (h₄ : (Y * X).IsHermitian) :
    matrixPinv X = Y := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_matrixPinv]
  exact ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse X.toEuclideanLin).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄)).symm

/-- Conjugate transpose commutes with `matrixPinv`: `(Xᴴ)⁺ = (X⁺)ᴴ`. -/
theorem matrixPinv_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    matrixPinv Xᴴ = (matrixPinv X)ᴴ := by
  have h1 := mul_matrixPinv_mul_self X
  have h2 := matrixPinv_mul_self_mul_matrixPinv X
  have h3 := isHermitian_mul_matrixPinv X
  have h4 := isHermitian_matrixPinv_mul X
  refine matrixPinv_eq_of_penrose ?_ ?_ ?_ ?_
  · simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
  · simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose h2
  · rw [← Matrix.conjTranspose_mul, h4.eq]; exact h4
  · rw [← Matrix.conjTranspose_mul, h3.eq]; exact h3

/-- Auxiliary Moore–Penrose identity: `(X * Xᴴ)⁺ = (X⁺)ᴴ * X⁺`. -/
theorem pinv_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    matrixPinv (X * Xᴴ) = (matrixPinv X)ᴴ * matrixPinv X := by
  have h1 := mul_matrixPinv_mul_self X
  have h2 := matrixPinv_mul_self_mul_matrixPinv X
  have h3 := (isHermitian_mul_matrixPinv X).eq
  have h4 := (isHermitian_matrixPinv_mul X).eq
  have h2' : (matrixPinv X)ᴴ * Xᴴ * (matrixPinv X)ᴴ = (matrixPinv X)ᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose h2
  have h3' : (matrixPinv X)ᴴ * Xᴴ = X * matrixPinv X := by
    simpa [Matrix.conjTranspose_mul] using h3
  have h4' : Xᴴ * (matrixPinv X)ᴴ = matrixPinv X * X := by
    simpa [Matrix.conjTranspose_mul] using h4
  refine matrixPinv_eq_of_penrose ?_ ?_ ?_ ?_
  · calc
      (X * Xᴴ) * ((matrixPinv X)ᴴ * matrixPinv X) * (X * Xᴴ)
          = X * (Xᴴ * (matrixPinv X)ᴴ) * (matrixPinv X * X) * Xᴴ := by
            simp only [Matrix.mul_assoc]
      _ = X * (matrixPinv X * X) * (matrixPinv X * X) * Xᴴ := by rw [h4']
      _ = (X * matrixPinv X * X) * (matrixPinv X * X) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = X * (matrixPinv X * X) * Xᴴ := by rw [h1]
      _ = (X * matrixPinv X * X) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = X * Xᴴ := by rw [h1]
  · calc
      ((matrixPinv X)ᴴ * matrixPinv X) * (X * Xᴴ) * ((matrixPinv X)ᴴ * matrixPinv X)
          = (matrixPinv X)ᴴ * (matrixPinv X * X) * (Xᴴ * (matrixPinv X)ᴴ) * matrixPinv X := by
            simp only [Matrix.mul_assoc]
      _ = (matrixPinv X)ᴴ * (matrixPinv X * X) * (matrixPinv X * X) * matrixPinv X := by rw [h4']
      _ = (matrixPinv X)ᴴ * (matrixPinv X * X * matrixPinv X) := by
            have : (matrixPinv X * X) * (matrixPinv X * X) * matrixPinv X =
                matrixPinv X * X * matrixPinv X := by
              calc
                (matrixPinv X * X) * (matrixPinv X * X) * matrixPinv X
                    = matrixPinv X * (X * matrixPinv X * X) * matrixPinv X := by
                      simp only [Matrix.mul_assoc]
                _ = matrixPinv X * X * matrixPinv X := by rw [h1]
            simpa only [Matrix.mul_assoc] using congrArg ((matrixPinv X)ᴴ * ·) this
      _ = (matrixPinv X)ᴴ * matrixPinv X := by rw [h2]
  · have heq : (X * Xᴴ) * ((matrixPinv X)ᴴ * matrixPinv X) = X * matrixPinv X := by
      calc
        (X * Xᴴ) * ((matrixPinv X)ᴴ * matrixPinv X) =
            X * (Xᴴ * (matrixPinv X)ᴴ) * matrixPinv X := by
          simp only [Matrix.mul_assoc]
        _ = (X * matrixPinv X * X) * matrixPinv X := by rw [h4']; simp only [Matrix.mul_assoc]
        _ = X * matrixPinv X := by rw [h1]
    rw [heq]
    exact isHermitian_mul_matrixPinv X
  · have heq : ((matrixPinv X)ᴴ * matrixPinv X) * (X * Xᴴ) = X * matrixPinv X := by
      calc
        ((matrixPinv X)ᴴ * matrixPinv X) * (X * Xᴴ) =
            (matrixPinv X)ᴴ * (matrixPinv X * X) * Xᴴ := by
          simp only [Matrix.mul_assoc]
        _ = (matrixPinv X)ᴴ * (Xᴴ * (matrixPinv X)ᴴ) * Xᴴ := by rw [← h4']
        _ = ((matrixPinv X)ᴴ * Xᴴ * (matrixPinv X)ᴴ) * Xᴴ := by simp only [Matrix.mul_assoc]
        _ = (matrixPinv X)ᴴ * Xᴴ := by rw [h2']
        _ = X * matrixPinv X := h3'
    rw [heq]
    exact isHermitian_mul_matrixPinv X

/-- Orthogonal projection identity: `Xᴴ * (X * Xᴴ)⁺ * X = X⁺ * X`. -/
theorem conjTranspose_mul_pinv_mul_self_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    Xᴴ * matrixPinv (X * Xᴴ) * X = matrixPinv X * X := by
  rw [pinv_mul_conjTranspose_self]
  have h4' : Xᴴ * (matrixPinv X)ᴴ = matrixPinv X * X := by
    simpa [Matrix.conjTranspose_mul] using (isHermitian_matrixPinv_mul X).eq
  calc
    Xᴴ * ((matrixPinv X)ᴴ * matrixPinv X) * X = (Xᴴ * (matrixPinv X)ᴴ) * (matrixPinv X * X) := by
      simp only [Matrix.mul_assoc]
    _ = (matrixPinv X * X) * (matrixPinv X * X) := by rw [h4']
    _ = (matrixPinv X * X * matrixPinv X) * X := by simp only [Matrix.mul_assoc]
    _ = matrixPinv X * X := by rw [matrixPinv_mul_self_mul_matrixPinv]

omit [Fintype ι] [DecidableEq ι] in
/-- For a Hermitian matrix `H`, its Nyström approximation `psdNystromH H s` is Hermitian. -/
theorem psdNystromH_isHermitian {M : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Fin M → ι) :
    (psdNystromH H s).IsHermitian := by
  have hB : (psdSampleB H s).IsHermitian := by
    ext i j
    have hij := congrArg (fun X : Matrix ι ι ℂ => X (s i) (s j)) hH.eq
    simpa [psdSampleB_apply, Matrix.conjTranspose_apply] using hij
  rw [Matrix.IsHermitian, psdNystromH_eq_mul_pinv]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← matrixPinv_conjTranspose, hB.eq]

/-- Column sampling `A = H Vᴴ` in terms of the selection matrix `V`. -/
theorem psdSampleA_eq_mul_selection {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    psdSampleA H t = H * (selectionMatrix t)ᴴ := by
  ext i j
  simp only [psdSampleA_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply]
  rw [Finset.sum_eq_single (t j)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Principal submatrix `B = V H Vᴴ` in terms of the selection matrix `V`. -/
theorem psdSampleB_eq_selection_mul {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    psdSampleB H t = selectionMatrix t * H * (selectionMatrix t)ᴴ := by
  ext i j
  simp only [psdSampleB_apply, Matrix.mul_apply, selectionMatrix_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (t j)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (t i)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Power identity for the Horner matrix `D = B⁺ Aᴴ A`:
`A * (B⁺ * (Aᴴ * A)) ^ r * B⁺ * Aᴴ = (A * B⁺ * Aᴴ) ^ (r + 1)`. -/
theorem psdSampleA_mul_horner_pow {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) (r : ℕ) :
    let A := psdSampleA H t
    let B := psdSampleB H t
    let D := matrixPinv B * (Aᴴ * A)
    A * D ^ r * matrixPinv B * Aᴴ = psdNystromH H t ^ (r + 1) := by
  intro A B D
  induction r with
  | zero =>
    simp [psdNystromH_eq_mul_pinv, A, B]
  | succ k ih =>
    calc
      A * D ^ (k + 1) * matrixPinv B * Aᴴ
          = (A * D ^ k * matrixPinv B * Aᴴ) * (A * matrixPinv B * Aᴴ) := by
            simp only [pow_succ, D, Matrix.mul_assoc]
      _ = psdNystromH H t ^ (k + 1) * psdNystromH H t := by
            rw [ih, ← psdNystromH_eq_mul_pinv]
      _ = psdNystromH H t ^ (k + 2) := by rw [← pow_succ]

/-- **Horner recurrence identity (`main.tex`, Section 4, lines 432–436, Eq. `eq:algo`)**:
for every `K ≥ 1`, `ψ + A *ᵥ b_{K-1} = ψ̂_{K,M}(t)`. -/
theorem psdApproxState_eq_horner {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι)
    {K : ℕ} (hK : 1 ≤ K) (time : ℝ) (ψ : EuclideanSpace ℂ ι) :
    let A := psdSampleA H t
    let B := psdSampleB H t
    let D := matrixPinv B * (Aᴴ * A)
    let v := matrixPinv B *ᵥ (Aᴴ *ᵥ ψ.ofLp)
    (psdApproxState H t K time ψ).ofLp =
      ψ.ofLp + A *ᵥ psdHornerVec D v K time (K - 1) := by
  intro A B D v
  have hhorner : ∀ j : ℕ, j < K →
      psdHornerVec D v K time j =
        ∑ r ∈ Finset.range (j + 1),
          (((Complex.I * (time : ℂ)) ^ (K - j + r) /
            ((K - j + r).factorial : ℂ)) • ((D ^ r) *ᵥ v)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [psdHornerVec_zero]
    | succ j ih =>
      intro hj
      have hj' : j < K := Nat.lt_of_succ_lt hj
      rw [psdHornerVec_succ, ih hj', Matrix.mulVec_sum]
      conv_rhs =>
        rw [Finset.sum_range_succ' (f := fun r =>
          (((Complex.I * (time : ℂ)) ^ (K - (j + 1) + r) /
            ((K - (j + 1) + r).factorial : ℂ)) • ((D ^ r) *ᵥ v)))]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hidx : K - (j + 1) + (r + 1) = K - j + r := by omega
        rw [hidx, Matrix.mulVec_smul, pow_succ', Matrix.mulVec_mulVec]
      · simp
  rw [hhorner (K - 1) (by omega)]
  have hKsub : ∀ r : ℕ, K - (K - 1) + r = r + 1 := fun r => by omega
  simp only [hKsub]
  rw [psdApproxState_eq, ofLp_matMulEuclidean, psdApproxOp_eq, Finset.sum_range_succ',
    Matrix.add_mulVec, Matrix.sum_mulVec, add_comm]
  congr 1
  · simp
  · rw [Matrix.mulVec_sum]
    have hKeq : K - 1 + 1 = K := by omega
    rw [hKeq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
    congr 1
    simp only [v, Matrix.mulVec_mulVec]
    rw [← psdSampleA_mul_horner_pow H t r]
    simp only [A, B, D, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Block-sum decomposition of `Aᴴ * A` across any partition of rows (`main.tex`, Section 4,
line 470). -/
theorem conjTranspose_mul_eq_sum_blocks {M b : ℕ} (A : Matrix ι (Fin M) ℂ)
    (block : ι → Fin b) :
    Aᴴ * A = ∑ k : Fin b,
      (Matrix.of fun i j => if block i = k then A i j else 0)ᴴ *
        (Matrix.of fun i j => if block i = k then A i j else 0) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (block i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

end PsdAlgebra

/-! ### Lemma 1 (`lemma:base-decomposition`) and Lemma 2 (`lemma:nystrom-analytic-bound`) -/

section LemmasOneAndTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 1 (`lemma:base-decomposition`, `main.tex:498-519`)**:
For any Hermitian (in particular PSD) `H`, unit state `‖ψ‖ = 1`, `K, M ∈ ℕ`, `t > 0`, and any
sample tuple `s : Fin M → ι`,
`‖ψ(t) - ψ̂_{K,M}(t)‖ ≤ t ‖H - Ĥ‖ + (t ‖Ĥ‖)^{K+1} / (K+1)!`. -/
theorem lemma_base_decomposition {M : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Fin M → ι) (K : ℕ) {t : ℝ} (ht : 0 < t)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖trueState H t ψ - psdApproxState H s K t ψ‖ ≤
      t * ‖H - psdNystromH H s‖ +
        (t * ‖psdNystromH H s‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  have hHhat : (psdNystromH H s).IsHermitian := psdNystromH_isHermitian hH s
  have hsub : trueState H t ψ - psdApproxState H s K t ψ =
      matMulEuclidean (trueEvolutionOp H t - psdApproxOp H s K t) ψ := by
    rw [trueState_eq, psdApproxState_eq]
    exact (matMulEuclidean_sub _ _ _).symm
  rw [hsub]
  calc
    ‖matMulEuclidean (trueEvolutionOp H t - psdApproxOp H s K t) ψ‖
        ≤ ‖trueEvolutionOp H t - psdApproxOp H s K t‖ * ‖ψ‖ := norm_matMulEuclidean_le _ _
    _ = ‖trueEvolutionOp H t - psdApproxOp H s K t‖ := by rw [hψ, mul_one]
    _ = ‖(trueEvolutionOp H t - trueEvolutionOp (psdNystromH H s) t) +
          (trueEvolutionOp (psdNystromH H s) t - psdApproxOp H s K t)‖ := by
          congr 1; abel
    _ ≤ ‖trueEvolutionOp H t - trueEvolutionOp (psdNystromH H s) t‖ +
          ‖trueEvolutionOp (psdNystromH H s) t - psdApproxOp H s K t‖ := norm_add_le _ _
    _ ≤ t * ‖H - psdNystromH H s‖ +
          (t * ‖psdNystromH H s‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
          rw [psdApproxOp_eq]
          exact add_le_add
            (norm_trueEvolutionOp_sub_le hH hHhat ht.le)
            (norm_trueEvolutionOp_sub_trunc_le hHhat K ht.le)

/-- Helper: orthogonal projection `P` (`Pᴴ = P` and `P * P = P`) satisfies `‖P‖ ≤ 1`. -/
theorem norm_le_one_of_isOrthogonalProj {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hidem : P * P = P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc
      ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P * P‖ := by rw [hH.eq]
      _ = ‖P‖ := by rw [hidem]
  nlinarith [norm_nonneg P]

/-- For `H = S * Sᴴ`, `psdNystromH H s = S * (matrixPinv (V * S) * (V * S)) * Sᴴ`. -/
theorem psdNystromH_eq_factor_proj {M : ℕ} {H S : Matrix ι ι ℂ} (hHS : H = S * Sᴴ)
    (s : Fin M → ι) :
    psdNystromH H s =
      S * (matrixPinv (selectionMatrix s * S) * (selectionMatrix s * S)) * Sᴴ := by
  rw [psdNystromH_eq_mul_pinv, psdSampleA_eq_mul_selection, psdSampleB_eq_selection_mul, hHS]
  set X : Matrix (Fin M) ι ℂ := selectionMatrix s * S
  have hX_eq1 : S * Sᴴ * (selectionMatrix s)ᴴ = S * Xᴴ := by
    simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hX_eq2 : selectionMatrix s * (S * Sᴴ) * (selectionMatrix s)ᴴ = X * Xᴴ := by
    simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hX_eq3 : (S * Sᴴ * (selectionMatrix s)ᴴ)ᴴ = X * Sᴴ := by
    simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hX_eq3, hX_eq1, hX_eq2]
  calc
    S * Xᴴ * matrixPinv (X * Xᴴ) * (X * Sᴴ)
        = S * (Xᴴ * matrixPinv (X * Xᴴ) * X) * Sᴴ := by simp only [Matrix.mul_assoc]
    _ = S * (matrixPinv X * X) * Sᴴ := by rw [conjTranspose_mul_pinv_mul_self_eq]

/-- `‖psdNystromH H s‖ ≤ ‖H‖` and `‖H - psdNystromH H s‖ ≤ ‖H‖` for any PSD `H`. -/
theorem norm_psdNystromH_le {M : ℕ} {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (s : Fin M → ι) :
    ‖psdNystromH H s‖ ≤ ‖H‖ ∧ ‖H - psdNystromH H s‖ ≤ ‖H‖ := by
  let S : Matrix ι ι ℂ := CFC.sqrt H
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hHS : H = S * Sᴴ := by
    rw [hS_psd.isHermitian.eq]
    exact (CFC.sqrt_mul_sqrt_self H hH.nonneg).symm
  let X : Matrix (Fin M) ι ℂ := selectionMatrix s * S
  let P : Matrix ι ι ℂ := matrixPinv X * X
  have hP_herm : P.IsHermitian := isHermitian_matrixPinv_mul X
  have hP_idem : P * P = P := by
    calc
      P * P = (matrixPinv X * X * matrixPinv X) * X := by simp only [P, Matrix.mul_assoc]
      _ = matrixPinv X * X := by rw [matrixPinv_mul_self_mul_matrixPinv]
  have hQ_herm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP_herm
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  have hS_norm_sq : ‖S‖ * ‖S‖ = ‖H‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hS_psd.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self H hH.nonneg]
  have h1 : ‖psdNystromH H s‖ ≤ ‖H‖ := by
    rw [psdNystromH_eq_factor_proj hHS s]
    calc
      ‖S * P * Sᴴ‖ ≤ ‖S * P‖ * ‖Sᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖P‖) * ‖Sᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖S‖ * 1) * ‖S‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            have hP1 := norm_le_one_of_isOrthogonalProj hP_herm hP_idem
            gcongr
      _ = ‖H‖ := by rw [mul_one, hS_norm_sq]
  have h2 : ‖H - psdNystromH H s‖ ≤ ‖H‖ := by
    have hdiff : H - psdNystromH H s = S * (1 - P) * Sᴴ := by
      rw [psdNystromH_eq_factor_proj hHS s]
      conv_lhs => lhs; rw [hHS]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hdiff]
    calc
      ‖S * (1 - P) * Sᴴ‖ ≤ ‖S * (1 - P)‖ * ‖Sᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖1 - P‖) * ‖Sᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖S‖ * 1) * ‖S‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            have hQ1 := norm_le_one_of_isOrthogonalProj hQ_herm hQ_idem
            gcongr
      _ = ‖H‖ := by rw [mul_one, hS_norm_sq]
  exact ⟨h1, h2⟩

/-- **Lemma 2 (`lemma:nystrom-analytic-bound`, `main.tex:525-562`)**:
For any PSD matrix `H = S * Sᴴ`, any sample `s : Fin M → ι`, and any `τ > 0`,
`β(τ) < 1`, `‖H - Ĥ‖ ≤ τ / (1 - β(τ))`, and `‖Ĥ‖ ≤ ‖H‖`.
(Holds deterministically for every sample, hence with probability `1`.) -/
theorem lemma_nystrom_analytic_bound [Nonempty ι] {M : ℕ} {H S : Matrix ι ι ℂ}
    (hH : H.PosSemidef) (hHS : H = S * Sᴴ) (s : Fin M → ι) {τ : ℝ} (hτ : 0 < τ) :
    nystromBeta hH S s τ < 1 ∧
      ‖H - psdNystromH H s‖ ≤ τ / (1 - nystromBeta hH S s τ) ∧
      ‖psdNystromH H s‖ ≤ ‖H‖ := by
  let C := psdFactorC S
  let Ctilde := psdEmpiricalC H S s
  let D := C + (τ : ℂ) • (1 : Matrix ι ι ℂ)
  have hD : D.PosDef := psdFactorC_add_tau_posDef S hτ
  let sqrtD := CFC.sqrt D
  have hsqrtD_psd : sqrtD.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hsqrtD_unit : IsUnit sqrtD.det := Matrix.PosDef.isUnit_det_sqrt hD
  have hsqrtD_mul_inv : sqrtD * sqrtD⁻¹ = 1 := Matrix.mul_nonsing_inv sqrtD hsqrtD_unit
  have hinv_mul_sqrtD : sqrtD⁻¹ * sqrtD = 1 := Matrix.nonsing_inv_mul sqrtD hsqrtD_unit
  have hsqrtD_sq : sqrtD * sqrtD = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  let β := nystromBeta hH S s τ
  -- Step 1: Show `β < 1` because `D - (C - Ctilde) = Ctilde + τ • 1 > 0`
  have hβ_lt_one : β < 1 := by
    have hdev_eq : nystromDeviation H S s τ = sqrtD⁻¹ * (C - Ctilde) * sqrtD⁻¹ :=
      nystromDeviation_eq H S s τ
    have hpos_diff : ((1 : ℝ) • (1 : Matrix ι ι ℂ) - nystromDeviation H S s τ).PosDef := by
      have heq : (1 : ℝ) • (1 : Matrix ι ι ℂ) - nystromDeviation H S s τ =
          sqrtD⁻¹ * (Ctilde + (τ : ℂ) • (1 : Matrix ι ι ℂ)) * sqrtD⁻¹ := by
        rw [one_smul, hdev_eq]
        have h1 : (1 : Matrix ι ι ℂ) = sqrtD⁻¹ * D * sqrtD⁻¹ := by
          rw [← hsqrtD_sq, ← Matrix.mul_assoc, hinv_mul_sqrtD, Matrix.one_mul, hsqrtD_mul_inv]
        conv_lhs => lhs; rw [h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        simp only [D]
        abel
      rw [heq]
      have hmid : (Ctilde + (τ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
        have hτ1 : ((τ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
          simpa [Complex.real_smul] using (Matrix.PosDef.one (n := ι) (R := ℂ)).smul hτ
        rw [add_comm]
        exact hτ1.add_posSemidef (psdEmpiricalC_posSemidef hH S s)
      have hinj : Function.Injective sqrtD⁻¹.mulVec := by
        intro x y hxy
        have h := congrArg (fun v => sqrtD *ᵥ v) hxy
        simpa [Matrix.mulVec_mulVec, hsqrtD_mul_inv] using h
      have hR_h : sqrtD⁻¹.IsHermitian := hsqrtD_psd.isHermitian.inv
      simpa [hR_h.eq, Matrix.mul_assoc] using hmid.conjTranspose_mul_mul_same hinj
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEig (nystromDeviation_isHermitian hH S s τ)
    let v := ((nystromDeviation_isHermitian hH S s τ).eigenvectorBasis i₀).ofLp
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hn := (nystromDeviation_isHermitian hH S s τ).eigenvectorBasis.norm_eq_one i₀
      have : ((nystromDeviation_isHermitian hH S s τ).eigenvectorBasis i₀) = 0 :=
        WithLp.ofLp_injective 2 hv0
      rw [this, norm_zero] at hn
      norm_num at hn
    have hpos_v := hpos_diff.re_dotProduct_pos hv_ne
    have hmul : ((1 : ℝ) • (1 : Matrix ι ι ℂ) - nystromDeviation H S s τ) *ᵥ v =
        (((1 - β : ℝ) : ℂ)) • v := by
      rw [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
        (nystromDeviation_isHermitian hH S s τ).mulVec_eigenvectorBasis i₀, hi₀,
        ← nystromBeta_eq hH S s τ]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_sub,
        Complex.ofReal_one, β]
      ring
    rw [hmul, dotProduct_smul, smul_eq_mul] at hpos_v
    have hvv : star v ⬝ᵥ v = 1 := by
      have h1 : inner ℂ ((nystromDeviation_isHermitian hH S s τ).eigenvectorBasis i₀)
          ((nystromDeviation_isHermitian hH S s τ).eigenvectorBasis i₀) = 1 := by
        simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    rw [hvv, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at hpos_v
    linarith
  -- Step 2: `(1 - β) • D ≤ Ctilde + τ • 1` by conjugating `nystromDeviation ≤ β • 1` with `sqrtD`
  have hloew : ((Ctilde + (τ : ℂ) • (1 : Matrix ι ι ℂ)) - (1 - β) • D).PosSemidef := by
    have hβ_le : (β • (1 : Matrix ι ι ℂ) - nystromDeviation H S s τ).PosSemidef :=
      (maxEig_le_iff_loewner (nystromDeviation_isHermitian hH S s τ)).mp
        (le_of_eq (nystromBeta_eq hH S s τ).symm)
    have hconj := hβ_le.conjTranspose_mul_mul_same sqrtD
    have hEq : sqrtDᴴ * (β • (1 : Matrix ι ι ℂ) - nystromDeviation H S s τ) * sqrtD =
        (Ctilde + (τ : ℂ) • (1 : Matrix ι ι ℂ)) - (1 - β) • D := by
      rw [hsqrtD_psd.isHermitian.eq, nystromDeviation_eq]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hsqrtD_sq]
      have hcancel : sqrtD * (sqrtD⁻¹ * (C - Ctilde) * sqrtD⁻¹) * sqrtD = C - Ctilde := by
        calc
          sqrtD * (sqrtD⁻¹ * (C - Ctilde) * sqrtD⁻¹) * sqrtD
              = (sqrtD * sqrtD⁻¹) * (C - Ctilde) * (sqrtD⁻¹ * sqrtD) := by
                simp only [Matrix.mul_assoc]
          _ = C - Ctilde := by
                rw [hsqrtD_mul_inv, hinv_mul_sqrtD, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel]
      simp only [D, sub_smul, one_smul]
      abel
    rwa [hEq] at hconj
  -- Step 3: Apply `(1 - β) • D ≤ Ctilde + τ • 1` on `v = (1 - P) *ᵥ x` where `Ctilde *ᵥ v = 0`!
  let X : Matrix (Fin M) ι ℂ := selectionMatrix s * S
  let P : Matrix ι ι ℂ := matrixPinv X * X
  have hP_herm : P.IsHermitian := isHermitian_matrixPinv_mul X
  have hP_idem : P * P = P := by
    calc
      P * P = (matrixPinv X * X * matrixPinv X) * X := by simp only [P, Matrix.mul_assoc]
      _ = matrixPinv X * X := by rw [matrixPinv_mul_self_mul_matrixPinv]
  have hQ_herm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP_herm
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  have hXQ : X * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [P, ← Matrix.mul_assoc, mul_matrixPinv_mul_self, sub_self]
  have hCtildeQ : Ctilde * (1 - P) = 0 := by
    rw [show Ctilde = psdEmpiricalC H S s from rfl, psdEmpiricalC_eq]
    let L : Matrix (Fin M) (Fin M) ℂ :=
      diagonal fun j => ((H.trace.re / ((M : ℝ) * (H (s j) (s j)).re) : ℝ) : ℂ)
    change Sᴴ * (selectionMatrix s)ᴴ * L * selectionMatrix s * S * (1 - P) = 0
    calc
      Sᴴ * (selectionMatrix s)ᴴ * L * selectionMatrix s * S * (1 - P)
          = Sᴴ * (selectionMatrix s)ᴴ * L * (X * (1 - P)) := by simp only [X, Matrix.mul_assoc]
      _ = 0 := by rw [hXQ, Matrix.mul_zero]
  have hdiff_eq : H - psdNystromH H s = (S * (1 - P)) * (S * (1 - P))ᴴ := by
    rw [psdNystromH_eq_factor_proj hHS s]
    conv_lhs => lhs; rw [hHS]
    change S * Sᴴ - S * P * Sᴴ = (S * (1 - P)) * (S * (1 - P))ᴴ
    rw [Matrix.conjTranspose_mul, hQ_herm.eq]
    calc
      S * Sᴴ - S * P * Sᴴ = S * (1 - P) * Sᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = S * ((1 - P) * (1 - P)) * Sᴴ := by rw [hQ_idem]
      _ = (S * (1 - P)) * ((1 - P) * Sᴴ) := by simp only [Matrix.mul_assoc]
  have hnorm_diff : ‖H - psdNystromH H s‖ = ‖S * (1 - P)‖ ^ 2 := by
    rw [hdiff_eq, sq]
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (S * (1 - P))ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h1
    exact h1
  have hnorm_SP_sq : ‖S * (1 - P)‖ ^ 2 ≤ τ / (1 - β) := by
    have hpos_den : 0 < 1 - β := sub_pos.mpr hβ_lt_one
    have hbound_op : ‖S * (1 - P)‖ ≤ Real.sqrt (τ / (1 - β)) := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      have heucl_eq :
          ((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap)
            (S * (1 - P))) x = matMulEuclidean (S * (1 - P)) x := by
        ext i; rw [ofLp_matMulEuclidean]; rfl
      rw [heucl_eq]
      have hsq_goal : ‖matMulEuclidean (S * (1 - P)) x‖ ^ 2 ≤ (τ / (1 - β)) * ‖x‖ ^ 2 := by
        let v : ι → ℂ := (1 - P) *ᵥ x.ofLp
        have hCtilde_v : Ctilde *ᵥ v = 0 := by
          dsimp only [v]
          rw [Matrix.mulVec_mulVec, hCtildeQ, Matrix.zero_mulVec]
        have hv_norm_le : (star v ⬝ᵥ v).re ≤ ‖x‖ ^ 2 := by
          have hv_eq : (star v ⬝ᵥ v).re = ‖matMulEuclidean (1 - P) x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [ofLp_matMulEuclidean, v, dotProduct, Pi.star_apply, Complex.re_sum,
              Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hv_eq]
          have h1 := norm_matMulEuclidean_le (1 - P) x
          have hQ1 := norm_le_one_of_isOrthogonalProj hQ_herm hQ_idem
          have h2 : ‖matMulEuclidean (1 - P) x‖ ≤ ‖x‖ := by
            calc
              ‖matMulEuclidean (1 - P) x‖ ≤ ‖1 - P‖ * ‖x‖ := h1
              _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hQ1 (norm_nonneg x)
              _ = ‖x‖ := one_mul _
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hSv_sq : ‖matMulEuclidean (S * (1 - P)) x‖ ^ 2 = (star v ⬝ᵥ (C *ᵥ v)).re := by
          have h1 : ‖matMulEuclidean (S * (1 - P)) x‖ ^ 2 =
              (star (S *ᵥ v) ⬝ᵥ (S *ᵥ v)).re := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [ofLp_matMulEuclidean, v, Matrix.mulVec_mulVec, dotProduct, Pi.star_apply,
              Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1]
          congr 1
          rw [show C = psdFactorC S from rfl, psdFactorC_eq]
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        have hquad := (Complex.nonneg_iff.mp (hloew.dotProduct_mulVec_nonneg v)).1
        have hexpand : (star v ⬝ᵥ
            (((Ctilde + (τ : ℂ) • (1 : Matrix ι ι ℂ)) - (1 - β) • D) *ᵥ v)).re =
            τ * (star v ⬝ᵥ v).re - (1 - β) * ((star v ⬝ᵥ (C *ᵥ v)).re + τ * (star v ⬝ᵥ v).re) := by
          rw [Matrix.sub_mulVec, Matrix.add_mulVec, hCtilde_v, zero_add,
            Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, Complex.sub_re,
            Complex.add_re, smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        rw [hexpand] at hquad
        have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
        have hβ_mul : β * τ * (star v ⬝ᵥ v).re ≤ τ * (star v ⬝ᵥ v).re := by
          have : 0 ≤ τ * (star v ⬝ᵥ v).re := mul_nonneg hτ.le hv_nn
          nlinarith
        have hkey : (1 - β) * ‖matMulEuclidean (S * (1 - P)) x‖ ^ 2 ≤ τ * ‖x‖ ^ 2 := by
          rw [hSv_sq]
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos_den]
        linarith
      have hsq_goal' : ‖matMulEuclidean (S * (1 - P)) x‖ ^ 2 ≤
          (Real.sqrt (τ / (1 - β)) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hτ.le hpos_den.le)]
        exact hsq_goal
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hsq_goal'
    calc
      ‖S * (1 - P)‖ ^ 2 ≤ (Real.sqrt (τ / (1 - β))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound_op 2
      _ = τ / (1 - β) := Real.sq_sqrt (div_nonneg hτ.le hpos_den.le)
  exact ⟨hβ_lt_one, hnorm_diff.symm ▸ hnorm_SP_sq, (norm_psdNystromH_le hH s).1⟩

end LemmasOneAndTwo

end Papers.arxiv_1804_02484
