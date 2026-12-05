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

public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_1804_02484.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1804_02484.MatrixBernstein
import Papers.arxiv_1804_02484.PsdAnalytic

/-!
# Section 5 Analytic & Concentration Foundations

This module provides the operator-Lipschitz, Taylor-truncation, and Matrix Bernstein concentration
ingredients for Section 5 (`sec:Hermitian`) of `arXiv:1804.02484` completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Exact operator-Lipschitz bounds for `l(X) = cos(√X) - I` (constant `1/2`,
  `norm_cfc_hermitianAuxL_sub_le`) and `m(X) = sinc(√X) - I` (constant `1/6`,
  `norm_cfc_hermitianAuxM_sub_le`) on positive semidefinite matrices `X, Y ≥ 0`, proved via
  second-order ODE variation of constants (sharpening and repairing `main.tex`, lines 754–765).
* Exact operator decomposition `exp(i H t) = I + i t H + l(t^2 H^2) + i t m(t^2 H^2) H`
  (`trueEvolutionOp_eq_hermitianAux`) and sharp Taylor truncation bounds for `Ẑ_K - Ẑ`
  (`norm_hermitianZTrunc_sub_exact_le`).
* Matrix Bernstein concentration for `‖A Aᴴ - H^2‖` (`prob_hermitian_gram_sub_sq_ge_le`) via
  `intrinsic_matrix_bernstein_norm`.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

/-! ### Elementary ODE operator-Lipschitz bounds for `l(X)` and `m(X)` on PSD matrices -/

section OperatorLipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cosine operator `C_X(s) = cos(s √X)` on a PSD matrix `X`. -/
private noncomputable def cosSqrtOp (X : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => Real.cos (s * Real.sqrt x)) X

/-- Sinc operator `S_X(s) = sin(s √X) / √X` (extended continuously by `s` at `0`) on a PSD matrix
`X`. -/
private noncomputable def sincSqrtOp (X : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x ≤ 0 then s else Real.sin (s * Real.sqrt x) / Real.sqrt x) X

private theorem cosSqrtOp_zero {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    cosSqrtOp X 0 = 1 := by
  unfold cosSqrtOp
  have hfn : (fun x : ℝ => Real.cos (0 * Real.sqrt x)) = fun _ => (1 : ℝ) := by
    funext x; simp
  rw [hfn, cfc_const (p := IsSelfAdjoint) (1 : ℝ) X hX.isHermitian.isSelfAdjoint, map_one]

private theorem sincSqrtOp_zero {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    sincSqrtOp X 0 = 0 := by
  unfold sincSqrtOp
  have hfn : (fun x : ℝ => if x ≤ 0 then (0 : ℝ) else Real.sin (0 * Real.sqrt x) / Real.sqrt x) =
      fun _ => (0 : ℝ) := by
    funext x; split_ifs <;> simp
  rw [hfn, cfc_const (p := IsSelfAdjoint) (0 : ℝ) X hX.isHermitian.isSelfAdjoint, map_zero]

private theorem cosSqrtOp_one {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    cosSqrtOp X 1 = 1 + cfc hermitianAuxL X := by
  unfold cosSqrtOp
  have hfn : (fun x : ℝ => Real.cos (1 * Real.sqrt x)) =
      fun x => (1 : ℝ) + hermitianAuxL x := by
    funext x; rw [hermitianAuxL_eq]; simp
  rw [hfn, cfc_add (a := X)
    (hf := X.finite_real_spectrum.continuousOn _)
    (hg := X.finite_real_spectrum.continuousOn _),
    cfc_const (p := IsSelfAdjoint) (1 : ℝ) X hX.isHermitian.isSelfAdjoint, map_one]

private theorem sincSqrtOp_one {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    sincSqrtOp X 1 = 1 + cfc hermitianAuxM X := by
  unfold sincSqrtOp
  have hfn : (fun x : ℝ => if x ≤ 0 then (1 : ℝ) else Real.sin (1 * Real.sqrt x) / Real.sqrt x) =
      fun x => (1 : ℝ) + hermitianAuxM x := by
    funext x
    by_cases hx : x ≤ 0
    · simp [hx, hermitianAuxM_of_nonpos hx]
    · push Not at hx
      simp [not_le.mpr hx, hermitianAuxM_of_pos hx]
  rw [hfn, cfc_add (a := X)
    (hf := X.finite_real_spectrum.continuousOn _)
    (hg := X.finite_real_spectrum.continuousOn _),
    cfc_const (p := IsSelfAdjoint) (1 : ℝ) X hX.isHermitian.isSelfAdjoint, map_one]

private theorem norm_cosSqrtOp_le_one {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (s : ℝ) :
    ‖cosSqrtOp X s‖ ≤ 1 := by
  unfold cosSqrtOp
  rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private theorem norm_sincSqrtOp_le {X : Matrix ι ι ℂ} (hX : X.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    ‖sincSqrtOp X s‖ ≤ s := by
  unfold sincSqrtOp
  rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hs).mpr fun i => ?_
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs]
  split_ifs with hle
  · rw [abs_of_nonneg hs]
  · push Not at hle
    have hsq_pos : 0 < Real.sqrt (hX.isHermitian.eigenvalues i) := Real.sqrt_pos.mpr hle
    rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    calc
      |Real.sin (s * Real.sqrt (hX.isHermitian.eigenvalues i))|
          ≤ |s * Real.sqrt (hX.isHermitian.eigenvalues i)| := Real.abs_sin_le_abs
      _ = s * Real.sqrt (hX.isHermitian.eigenvalues i) :=
          abs_of_nonneg (mul_nonneg hs hsq_pos.le)

private theorem continuous_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t => ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem hasDerivAt_cosSqrt_entry {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos (u * Real.sqrt x) : ℂ))
      ((-(x * (if x ≤ 0 then s else Real.sin (s * Real.sqrt x) / Real.sqrt x)) : ℝ) : ℂ) s := by
  have hreal : HasDerivAt (fun u : ℝ => Real.cos (u * Real.sqrt x))
      (-(x * (if x ≤ 0 then s else Real.sin (s * Real.sqrt x) / Real.sqrt x))) s := by
    have hlin : HasDerivAt (fun u : ℝ => u * Real.sqrt x) (Real.sqrt x) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.sqrt x)
    have hcos : HasDerivAt (fun u : ℝ => Real.cos (u * Real.sqrt x))
        (-Real.sin (s * Real.sqrt x) * Real.sqrt x) s :=
      (Real.hasDerivAt_cos _).comp s hlin
    convert hcos using 1
    split_ifs with hle
    · have h0 : x = 0 := le_antisymm hle hx
      simp [h0]
    · push Not at hle
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hle).ne'
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      field_simp [hsq_ne]
      rw [hsq]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal

private theorem hasDerivAt_sincSqrt_entry {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ => ((if x ≤ 0 then u else Real.sin (u * Real.sqrt x) / Real.sqrt x : ℝ) : ℂ))
      ((Real.cos (s * Real.sqrt x) : ℝ) : ℂ) s := by
  have hreal : HasDerivAt
      (fun u : ℝ => if x ≤ 0 then u else Real.sin (u * Real.sqrt x) / Real.sqrt x)
      (Real.cos (s * Real.sqrt x)) s := by
    split_ifs with hle
    · have h0 : x = 0 := le_antisymm hle hx
      simp only [h0, Real.sqrt_zero, mul_zero, Real.cos_zero]
      exact hasDerivAt_id s
    · push Not at hle
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hle).ne'
      have hlin : HasDerivAt (fun u : ℝ => u * Real.sqrt x) (Real.sqrt x) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.sqrt x)
      have hsin : HasDerivAt (fun u : ℝ => Real.sin (u * Real.sqrt x) / Real.sqrt x)
          (Real.cos (s * Real.sqrt x) * Real.sqrt x / Real.sqrt x) s :=
        ((Real.hasDerivAt_sin _).comp s hlin).div_const (Real.sqrt x)
      convert hsin using 1
      field_simp [hsq_ne]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal

private theorem mul_cfc_spectral {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (f : ℝ → ℝ) :
    X * cfc f X =
      (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => ((hX.isHermitian.eigenvalues i *
          f (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hX_spec : X = U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hX.isHermitian.spectral_theorem
  have hF_spec : cfc f X =
      U * diagonal (fun i => (f (hX.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
    rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  conv_lhs => arg 1; rw [hX_spec]
  conv_lhs => arg 2; rw [hF_spec]
  calc
    U * diagonal _ * Uᴴ * (U * diagonal _ * Uᴴ)
        = U * (diagonal _ * diagonal _) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
    _ = _ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; ext i; rw [← Complex.ofReal_mul]

private theorem mul_cfc_comm {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (f : ℝ → ℝ) :
    X * cfc f X = cfc f X * X := by
  have h1 := mul_cfc_spectral hX f
  have hF_herm : (cfc f X).IsHermitian := cfc_predicate f X
  have h2 : (X * cfc f X)ᴴ = cfc f X * X := by
    rw [Matrix.conjTranspose_mul, hF_herm.eq, hX.isHermitian.eq]
  rw [← h2, h1]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal, Complex.conj_ofReal]
  · simp [Matrix.diagonal, h]

private theorem mul_cosSqrtOp_spectral {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (s : ℝ) :
    X * cosSqrtOp X s =
      (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => ((hX.isHermitian.eigenvalues i *
          Real.cos (s * Real.sqrt (hX.isHermitian.eigenvalues i)) : ℝ) : ℂ)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
  mul_cfc_spectral hX (fun x => Real.cos (s * Real.sqrt x))

private theorem mul_sincSqrtOp_spectral {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (s : ℝ) :
    X * sincSqrtOp X s =
      (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => ((hX.isHermitian.eigenvalues i *
          (if hX.isHermitian.eigenvalues i ≤ 0 then s
           else Real.sin (s * Real.sqrt (hX.isHermitian.eigenvalues i)) /
             Real.sqrt (hX.isHermitian.eigenvalues i)) : ℝ) : ℂ)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
  mul_cfc_spectral hX (fun x => if x ≤ 0 then s else Real.sin (s * Real.sqrt x) / Real.sqrt x)

private theorem mul_sincSqrtOp_comm {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (s : ℝ) :
    X * sincSqrtOp X s = sincSqrtOp X s * X :=
  mul_cfc_comm hX (fun x => if x ≤ 0 then s else Real.sin (s * Real.sqrt x) / Real.sqrt x)

/-- **Sharp operator-Lipschitz bound for `l(X) = cos(√X) - I` on PSD matrices** (sharpening
`main.tex` line 765 from constant `2` to `1/2` via 2nd-order ODE variation of constants):
for all `X, Y ≥ 0`, `‖cfc hermitianAuxL X - cfc hermitianAuxL Y‖ ≤ (1 / 2) * ‖X - Y‖`. -/
theorem norm_cfc_hermitianAuxL_sub_le {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) :
    ‖cfc hermitianAuxL X - cfc hermitianAuxL Y‖ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := by
  refine l2_opNorm_le_of_dotProduct_le _ (by positivity) fun x y => ?_
  let U : Matrix ι ι ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let V : Matrix ι ι ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let cX : ι → ℝ → ℂ := fun i u =>
    (Real.cos ((1 - u) * Real.sqrt (hX.isHermitian.eigenvalues i)) : ℂ)
  let sX : ι → ℝ → ℂ := fun i u =>
    ((if hX.isHermitian.eigenvalues i ≤ 0 then 1 - u
      else Real.sin ((1 - u) * Real.sqrt (hX.isHermitian.eigenvalues i)) /
        Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)
  let cY : ι → ℝ → ℂ := fun k u =>
    (Real.cos (u * Real.sqrt (hY.isHermitian.eigenvalues k)) : ℂ)
  let sY : ι → ℝ → ℂ := fun k u =>
    ((if hY.isHermitian.eigenvalues k ≤ 0 then u
      else Real.sin (u * Real.sqrt (hY.isHermitian.eigenvalues k)) /
        Real.sqrt (hY.isHermitian.eigenvalues k) : ℝ) : ℂ)
  have hCX_eq : ∀ u : ℝ, cosSqrtOp X (1 - u) = U * diagonal (fun i => cX i u) * Uᴴ := fun u => by
    unfold cosSqrtOp
    rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hSX_eq : ∀ u : ℝ, sincSqrtOp X (1 - u) = U * diagonal (fun i => sX i u) * Uᴴ := fun u => by
    unfold sincSqrtOp
    rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hCY_eq : ∀ u : ℝ, cosSqrtOp Y u = V * diagonal (fun k => cY k u) * Vᴴ := fun u => by
    unfold cosSqrtOp
    rw [hY.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hYSY_eq : ∀ u : ℝ, Y * sincSqrtOp Y u =
      V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * sY k u) * Vᴴ := fun u => by
    rw [mul_sincSqrtOp_spectral hY u]
    congr 2; congr 1; ext k; simp only [sY, Complex.ofReal_mul]
  let F : ℝ → ℂ := fun s =>
    star y.ofLp ⬝ᵥ
      ((cosSqrtOp X (1 - s) * cosSqrtOp Y s - sincSqrtOp X (1 - s) * (Y * sincSqrtOp Y s)) *ᵥ
        x.ofLp)
  have hF0 : F 0 = star y.ofLp ⬝ᵥ (cosSqrtOp X 1 *ᵥ x.ofLp) := by
    simp [F, cosSqrtOp_zero hY, sincSqrtOp_zero hY]
  have hF1 : F 1 = star y.ofLp ⬝ᵥ (cosSqrtOp Y 1 *ᵥ x.ofLp) := by
    simp [F, cosSqrtOp_zero hX, sincSqrtOp_zero hX]
  have hderiv : ∀ s : ℝ, HasDerivAt F
      (star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)) s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
    have hcX : ∀ i, HasDerivAt (cX i) ((hX.isHermitian.eigenvalues i : ℂ) * sX i s) s := fun i => by
      have hd := (hasDerivAt_cosSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp s hsub
      have hder : (-1 : ℝ) •
          Complex.ofReal (-(hX.isHermitian.eigenvalues i *
            (if hX.isHermitian.eigenvalues i ≤ 0 then 1 - s
             else Real.sin ((1 - s) * Real.sqrt (hX.isHermitian.eigenvalues i)) /
               Real.sqrt (hX.isHermitian.eigenvalues i)))) =
          (hX.isHermitian.eigenvalues i : ℂ) * sX i s := by
        simp only [sX, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_one]
        ring
      rw [hder] at hd
      exact hd
    have hsX : ∀ i, HasDerivAt (sX i) (-cX i s) s := fun i => by
      have hd := (hasDerivAt_sincSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp s hsub
      have hder : (-1 : ℝ) •
          ((Real.cos ((1 - s) * Real.sqrt (hX.isHermitian.eigenvalues i)) : ℝ) : ℂ) =
          -cX i s := by
        simp only [cX, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
        ring
      rw [hder] at hd
      exact hd
    have hcY : ∀ k, HasDerivAt (cY k) (-((hY.isHermitian.eigenvalues k : ℂ) * sY k s)) s :=
      fun k => by
        convert hasDerivAt_cosSqrt_entry (hY.eigenvalues_nonneg k) s using 1
        simp only [sY, Complex.ofReal_neg, Complex.ofReal_mul]
    have hYsY : ∀ k, HasDerivAt (fun u => (hY.isHermitian.eigenvalues k : ℂ) * sY k u)
        ((hY.isHermitian.eigenvalues k : ℂ) * cY k s) s := fun k => by
      simpa [cY] using (hasDerivAt_sincSqrt_entry (hY.eigenvalues_nonneg k) s).const_mul
        (hY.isHermitian.eigenvalues k : ℂ)
    have hd1 := hasDerivAt_dotProduct_mul_diag_conj U V cX
      (fun i u => (hX.isHermitian.eigenvalues i : ℂ) * sX i u)
      cY (fun k u => -((hY.isHermitian.eigenvalues k : ℂ) * sY k u)) x.ofLp y.ofLp s hcX hcY
    have hd2 := hasDerivAt_dotProduct_mul_diag_conj U V sX (fun i u => -cX i u)
      (fun k u => (hY.isHermitian.eigenvalues k : ℂ) * sY k u)
      (fun k u => (hY.isHermitian.eigenvalues k : ℂ) * cY k u) x.ofLp y.ofLp s hsX hYsY
    have hd := hd1.fun_sub hd2
    have hF_fun : (fun u : ℝ =>
        star y.ofLp ⬝ᵥ ((U * diagonal (fun i => cX i u) * Uᴴ *
          (V * diagonal (fun k => cY k u) * Vᴴ)) *ᵥ x.ofLp) -
        star y.ofLp ⬝ᵥ ((U * diagonal (fun i => sX i u) * Uᴴ *
          (V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * sY k u) * Vᴴ)) *ᵥ x.ofLp)) =
        F := by
      funext u
      simp only [F, Matrix.sub_mulVec, dotProduct_sub, hCX_eq, hCY_eq, hSX_eq, hYSY_eq]
    rw [hF_fun] at hd
    convert hd using 1
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    congr 2
    have hXSX : U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ =
        X * sincSqrtOp X (1 - s) := by
      rw [mul_sincSqrtOp_spectral hX (1 - s)]
      congr 2; congr 1; ext i; simp only [sX, Complex.ofReal_mul]
    have hYCY : V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * cY k s) * Vᴴ =
        Y * cosSqrtOp Y s := by
      rw [mul_cosSqrtOp_spectral hY s]
      congr 2; congr 1; ext k; simp only [cY, Complex.ofReal_mul]
    have hneg1 : V * diagonal (fun k => -((hY.isHermitian.eigenvalues k : ℂ) * sY k s)) * Vᴴ =
        -(Y * sincSqrtOp Y s) := by
      rw [hYSY_eq s, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    have hneg2 : U * diagonal (fun i => -cX i s) * Uᴴ = -cosSqrtOp X (1 - s) := by
      rw [hCX_eq s, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hXSX, hYCY, hneg1, hneg2, ← hCX_eq s, ← hCY_eq s, ← hSX_eq s, ← hYSY_eq s,
      mul_sincSqrtOp_comm hX (1 - s)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous
      (fun s : ℝ =>
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)) := by
    have hsplit : (fun s : ℝ =>
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)) =
        fun s =>
          star y.ofLp ⬝ᵥ
            ((U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ *
            (V * diagonal (fun k => cY k s) * Vᴴ)) *ᵥ x.ofLp) -
          star y.ofLp ⬝ᵥ ((U * diagonal (fun i => sX i s) * Uᴴ *
            (V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * cY k s) * Vᴴ)) *ᵥ
              x.ofLp) := by
      funext s
      rw [← dotProduct_sub, ← Matrix.sub_mulVec]
      congr 2
      have hXSX : U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ =
          X * sincSqrtOp X (1 - s) := by
        rw [mul_sincSqrtOp_spectral hX (1 - s)]
        congr 2; congr 1; ext i; simp only [sX, Complex.ofReal_mul]
      have hYCY : V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * cY k s) * Vᴴ =
          Y * cosSqrtOp Y s := by
        rw [mul_cosSqrtOp_spectral hY s]
        congr 2; congr 1; ext k; simp only [cY, Complex.ofReal_mul]
      rw [hXSX, hYCY, ← hCY_eq s, ← hSX_eq s, mul_sincSqrtOp_comm hX (1 - s)]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsplit]
    simp only [dotProduct_mul_diag_conj]
    have hsX_cont : ∀ i, Continuous (sX i) := fun i => by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
      exact ((hasDerivAt_sincSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp
        s hsub).continuousAt
    have hcY_cont : ∀ k, Continuous (cY k) := fun k => by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      exact (hasDerivAt_cosSqrt_entry (hY.eigenvalues_nonneg k) s).continuousAt
    refine Continuous.sub ?_ ?_
    · refine continuous_finset_sum_aux _ _ fun j _ => continuous_finset_sum_aux _ _ fun k _ => ?_
      exact continuous_const.mul ((continuous_const.mul (hsX_cont j)).mul (hcY_cont k))
    · refine continuous_finset_sum_aux _ _ fun j _ => continuous_finset_sum_aux _ _ fun k _ => ?_
      exact continuous_const.mul ((hsX_cont j).mul (continuous_const.mul (hcY_cont k)))
  have hftc : ∫ s in (0 : ℝ)..1,
      star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp) =
      F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 1)
  have hdiff_eq : star y.ofLp ⬝ᵥ ((cfc hermitianAuxL X - cfc hermitianAuxL Y) *ᵥ x.ofLp) =
      -(F 1 - F 0) := by
    rw [hF1, hF0, cosSqrtOp_one hX, cosSqrtOp_one hY]
    have h1 : (1 + cfc hermitianAuxL Y) - (1 + cfc hermitianAuxL X) =
        -(cfc hermitianAuxL X - cfc hermitianAuxL Y) := by abel
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, h1, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  rw [hdiff_eq, norm_neg, ← hftc]
  calc
    ‖∫ s in (0 : ℝ)..1,
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)‖
        ≤ ∫ s in (0 : ℝ)..1,
            ‖star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (‖X - Y‖ * ‖x‖ * ‖y‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.norm.intervalIntegrable 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun s hs => ?_
          have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hop : ‖sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s‖ ≤ (1 - s) * ‖X - Y‖ := by
            calc
              ‖sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s‖
                  ≤ ‖sincSqrtOp X (1 - s) * (X - Y)‖ * ‖cosSqrtOp Y s‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖sincSqrtOp X (1 - s)‖ * ‖X - Y‖) * ‖cosSqrtOp Y s‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
              _ ≤ ((1 - s) * ‖X - Y‖) * 1 := by
                  have hS := norm_sincSqrtOp_le hX h1s
                  have hC := norm_cosSqrtOp_le_one hY s
                  gcongr
              _ = (1 - s) * ‖X - Y‖ := mul_one _
          calc
            ‖star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s) *ᵥ x.ofLp)‖
                ≤ ‖sincSqrtOp X (1 - s) * (X - Y) * cosSqrtOp Y s‖ * ‖x‖ * ‖y‖ :=
                  norm_dotProduct_mulVec_le _ x y
            _ ≤ ((1 - s) * ‖X - Y‖) * ‖x‖ * ‖y‖ := by gcongr
            _ = (1 - s) * (‖X - Y‖ * ‖x‖ * ‖y‖) := by ring
    _ = (1 / 2 : ℝ) * ‖X - Y‖ * ‖x‖ * ‖y‖ := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
              ((by fun_prop : Continuous (fun s : ℝ => s)).intervalIntegrable 0 1),
            intervalIntegral.integral_const, integral_id]
          norm_num; ring

/-- **Sharp operator-Lipschitz bound for `m(X) = sinc(√X) - I` on PSD matrices** (sharpening
`main.tex` line 765 from constant `2` to `1/6` via 2nd-order ODE variation of constants):
for all `X, Y ≥ 0`, `‖cfc hermitianAuxM X - cfc hermitianAuxM Y‖ ≤ (1 / 6) * ‖X - Y‖`. -/
theorem norm_cfc_hermitianAuxM_sub_le {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) :
    ‖cfc hermitianAuxM X - cfc hermitianAuxM Y‖ ≤ (1 / 6 : ℝ) * ‖X - Y‖ := by
  refine l2_opNorm_le_of_dotProduct_le _ (by positivity) fun x y => ?_
  let U : Matrix ι ι ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let V : Matrix ι ι ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let cX : ι → ℝ → ℂ := fun i u =>
    (Real.cos ((1 - u) * Real.sqrt (hX.isHermitian.eigenvalues i)) : ℂ)
  let sX : ι → ℝ → ℂ := fun i u =>
    ((if hX.isHermitian.eigenvalues i ≤ 0 then 1 - u
      else Real.sin ((1 - u) * Real.sqrt (hX.isHermitian.eigenvalues i)) /
        Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)
  let cY : ι → ℝ → ℂ := fun k u =>
    (Real.cos (u * Real.sqrt (hY.isHermitian.eigenvalues k)) : ℂ)
  let sY : ι → ℝ → ℂ := fun k u =>
    ((if hY.isHermitian.eigenvalues k ≤ 0 then u
      else Real.sin (u * Real.sqrt (hY.isHermitian.eigenvalues k)) /
        Real.sqrt (hY.isHermitian.eigenvalues k) : ℝ) : ℂ)
  have hCX_eq : ∀ u : ℝ, cosSqrtOp X (1 - u) = U * diagonal (fun i => cX i u) * Uᴴ := fun u => by
    unfold cosSqrtOp
    rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hSX_eq : ∀ u : ℝ, sincSqrtOp X (1 - u) = U * diagonal (fun i => sX i u) * Uᴴ := fun u => by
    unfold sincSqrtOp
    rw [hX.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hCY_eq : ∀ u : ℝ, cosSqrtOp Y u = V * diagonal (fun k => cY k u) * Vᴴ := fun u => by
    unfold cosSqrtOp
    rw [hY.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hSY_eq : ∀ u : ℝ, sincSqrtOp Y u = V * diagonal (fun k => sY k u) * Vᴴ := fun u => by
    unfold sincSqrtOp
    rw [hY.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  let G : ℝ → ℂ := fun s =>
    star y.ofLp ⬝ᵥ
      ((cosSqrtOp X (1 - s) * sincSqrtOp Y s + sincSqrtOp X (1 - s) * cosSqrtOp Y s) *ᵥ x.ofLp)
  have hG0 : G 0 = star y.ofLp ⬝ᵥ (sincSqrtOp X 1 *ᵥ x.ofLp) := by
    simp [G, cosSqrtOp_zero hY, sincSqrtOp_zero hY]
  have hG1 : G 1 = star y.ofLp ⬝ᵥ (sincSqrtOp Y 1 *ᵥ x.ofLp) := by
    simp [G, cosSqrtOp_zero hX, sincSqrtOp_zero hX]
  have hderiv : ∀ s : ℝ, HasDerivAt G
      (star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)) s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
    have hcX : ∀ i, HasDerivAt (cX i) ((hX.isHermitian.eigenvalues i : ℂ) * sX i s) s := fun i => by
      have hd := (hasDerivAt_cosSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp s hsub
      have hder : (-1 : ℝ) •
          Complex.ofReal (-(hX.isHermitian.eigenvalues i *
            (if hX.isHermitian.eigenvalues i ≤ 0 then 1 - s
             else Real.sin ((1 - s) * Real.sqrt (hX.isHermitian.eigenvalues i)) /
               Real.sqrt (hX.isHermitian.eigenvalues i)))) =
          (hX.isHermitian.eigenvalues i : ℂ) * sX i s := by
        simp only [sX, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_one]
        ring
      rw [hder] at hd
      exact hd
    have hsX : ∀ i, HasDerivAt (sX i) (-cX i s) s := fun i => by
      have hd := (hasDerivAt_sincSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp s hsub
      have hder : (-1 : ℝ) •
          ((Real.cos ((1 - s) * Real.sqrt (hX.isHermitian.eigenvalues i)) : ℝ) : ℂ) =
          -cX i s := by
        simp only [cX, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
        ring
      rw [hder] at hd
      exact hd
    have hcY : ∀ k, HasDerivAt (cY k) (-((hY.isHermitian.eigenvalues k : ℂ) * sY k s)) s :=
      fun k => by
        convert hasDerivAt_cosSqrt_entry (hY.eigenvalues_nonneg k) s using 1
        simp only [sY, Complex.ofReal_neg, Complex.ofReal_mul]
    have hsY : ∀ k, HasDerivAt (sY k) (cY k s) s := fun k => by
      simpa [cY] using hasDerivAt_sincSqrt_entry (hY.eigenvalues_nonneg k) s
    have hd1 := hasDerivAt_dotProduct_mul_diag_conj U V cX
      (fun i u => (hX.isHermitian.eigenvalues i : ℂ) * sX i u)
      sY cY x.ofLp y.ofLp s hcX hsY
    have hd2 := hasDerivAt_dotProduct_mul_diag_conj U V sX (fun i u => -cX i u)
      cY (fun k u => -((hY.isHermitian.eigenvalues k : ℂ) * sY k u)) x.ofLp y.ofLp s hsX hcY
    have hd := hd1.fun_add hd2
    have hG_fun : (fun u : ℝ =>
        star y.ofLp ⬝ᵥ ((U * diagonal (fun i => cX i u) * Uᴴ *
          (V * diagonal (fun k => sY k u) * Vᴴ)) *ᵥ x.ofLp) +
        star y.ofLp ⬝ᵥ ((U * diagonal (fun i => sX i u) * Uᴴ *
          (V * diagonal (fun k => cY k u) * Vᴴ)) *ᵥ x.ofLp)) = G := by
      funext u
      simp only [G, Matrix.add_mulVec, dotProduct_add, hCX_eq, hCY_eq, hSX_eq, hSY_eq]
    rw [hG_fun] at hd
    convert hd using 1
    rw [← dotProduct_add, ← Matrix.add_mulVec]
    congr 2
    have hXSX : U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ =
        X * sincSqrtOp X (1 - s) := by
      rw [mul_sincSqrtOp_spectral hX (1 - s)]
      congr 2; congr 1; ext i; simp only [sX, Complex.ofReal_mul]
    have hYSY : V * diagonal (fun k => -((hY.isHermitian.eigenvalues k : ℂ) * sY k s)) * Vᴴ =
        -(Y * sincSqrtOp Y s) := by
      rw [mul_sincSqrtOp_spectral hY s, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2
      ext a b
      by_cases h : a = b
      · subst h
        simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, neg_inj, sY]
        rw [← Complex.ofReal_mul]
      · simp [Matrix.diagonal, h]
    have hneg2 : U * diagonal (fun i => -cX i s) * Uᴴ = -cosSqrtOp X (1 - s) := by
      rw [hCX_eq s, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hXSX, hYSY, hneg2, ← hCX_eq s, ← hCY_eq s, ← hSX_eq s, ← hSY_eq s,
      mul_sincSqrtOp_comm hX (1 - s)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous
      (fun s : ℝ =>
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)) := by
    have hsplit : (fun s : ℝ =>
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)) =
        fun s =>
          star y.ofLp ⬝ᵥ
            ((U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ *
            (V * diagonal (fun k => sY k s) * Vᴴ)) *ᵥ x.ofLp) -
          star y.ofLp ⬝ᵥ ((U * diagonal (fun i => sX i s) * Uᴴ *
            (V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * sY k s) * Vᴴ)) *ᵥ
              x.ofLp) := by
      funext s
      rw [← dotProduct_sub, ← Matrix.sub_mulVec]
      congr 2
      have hXSX : U * diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ) * sX i s) * Uᴴ =
          X * sincSqrtOp X (1 - s) := by
        rw [mul_sincSqrtOp_spectral hX (1 - s)]
        congr 2; congr 1; ext i; simp only [sX, Complex.ofReal_mul]
      have hYSY : V * diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ) * sY k s) * Vᴴ =
          Y * sincSqrtOp Y s := by
        rw [mul_sincSqrtOp_spectral hY s]
        congr 2; congr 1; ext k; simp only [sY, Complex.ofReal_mul]
      rw [hXSX, hYSY, ← hSY_eq s, ← hSX_eq s, mul_sincSqrtOp_comm hX (1 - s)]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsplit]
    simp only [dotProduct_mul_diag_conj]
    have hsX_cont : ∀ i, Continuous (sX i) := fun i => by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
      exact ((hasDerivAt_sincSqrt_entry (hX.eigenvalues_nonneg i) (1 - s)).scomp
        s hsub).continuousAt
    have hsY_cont : ∀ k, Continuous (sY k) := fun k => by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      exact (hasDerivAt_sincSqrt_entry (hY.eigenvalues_nonneg k) s).continuousAt
    refine Continuous.sub ?_ ?_
    · refine continuous_finset_sum_aux _ _ fun j _ => continuous_finset_sum_aux _ _ fun k _ => ?_
      exact continuous_const.mul ((continuous_const.mul (hsX_cont j)).mul (hsY_cont k))
    · refine continuous_finset_sum_aux _ _ fun j _ => continuous_finset_sum_aux _ _ fun k _ => ?_
      exact continuous_const.mul ((hsX_cont j).mul (continuous_const.mul (hsY_cont k)))
  have hftc : ∫ s in (0 : ℝ)..1,
      star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp) =
      G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 1)
  have hdiff_eq : star y.ofLp ⬝ᵥ ((cfc hermitianAuxM X - cfc hermitianAuxM Y) *ᵥ x.ofLp) =
      -(G 1 - G 0) := by
    rw [hG1, hG0, sincSqrtOp_one hX, sincSqrtOp_one hY]
    have h1 : (1 + cfc hermitianAuxM Y) - (1 + cfc hermitianAuxM X) =
        -(cfc hermitianAuxM X - cfc hermitianAuxM Y) := by abel
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, h1, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  rw [hdiff_eq, norm_neg, ← hftc]
  calc
    ‖∫ s in (0 : ℝ)..1,
        star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)‖
        ≤ ∫ s in (0 : ℝ)..1,
            ‖star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * s * (‖X - Y‖ * ‖x‖ * ‖y‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.norm.intervalIntegrable 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun s hs => ?_
          have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hop : ‖sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s‖ ≤
              (1 - s) * s * ‖X - Y‖ := by
            calc
              ‖sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s‖
                  ≤ ‖sincSqrtOp X (1 - s) * (X - Y)‖ * ‖sincSqrtOp Y s‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖sincSqrtOp X (1 - s)‖ * ‖X - Y‖) * ‖sincSqrtOp Y s‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
              _ ≤ ((1 - s) * ‖X - Y‖) * s := by
                  have hS1 := norm_sincSqrtOp_le hX h1s
                  have hS2 := norm_sincSqrtOp_le hY hs.1
                  gcongr
              _ = (1 - s) * s * ‖X - Y‖ := by ring
          calc
            ‖star y.ofLp ⬝ᵥ ((sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s) *ᵥ x.ofLp)‖
                ≤ ‖sincSqrtOp X (1 - s) * (X - Y) * sincSqrtOp Y s‖ * ‖x‖ * ‖y‖ :=
                  norm_dotProduct_mulVec_le _ x y
            _ ≤ ((1 - s) * s * ‖X - Y‖) * ‖x‖ * ‖y‖ := by gcongr
            _ = (1 - s) * s * (‖X - Y‖ * ‖x‖ * ‖y‖) := by ring
    _ = (1 / 6 : ℝ) * ‖X - Y‖ * ‖x‖ * ‖y‖ := by
          rw [intervalIntegral.integral_mul_const]
          have hpoly : (fun s : ℝ => (1 - s) * s) = fun s => s - s ^ 2 := by
            funext s; ring
          rw [hpoly, intervalIntegral.integral_sub
            ((by fun_prop : Continuous (fun s : ℝ => s)).intervalIntegrable 0 1)
            ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
          norm_num; ring

end OperatorLipschitz

/-! ### Exact decomposition of `exp(i H t)` and truncation bounds for `Ẑ_K` -/

section HermitianDecomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar decomposition `e^{i x} = 1 + i x + l(x^2) + i m(x^2) x` (`main.tex`, lines 663, 749). -/
theorem cexp_I_mul_eq_aux (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) =
      1 + Complex.I * (x : ℂ) + (hermitianAuxL (x ^ 2) : ℂ) +
        Complex.I * ((hermitianAuxM (x ^ 2) : ℂ) * (x : ℂ)) := by
  rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, hermitianAuxL_eq, Real.sqrt_sq_eq_abs,
    Real.cos_abs]
  by_cases hx : x = 0
  · subst hx
    simp [hermitianAuxM_of_nonpos (le_refl (0 : ℝ))]
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    rw [hermitianAuxM_of_pos hx2, Real.sqrt_sq_eq_abs]
    have hsin : Real.sin |x| / |x| * x = Real.sin x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [abs_of_neg hlt, Real.sin_neg]
        field_simp [hlt.ne]
      · rw [abs_of_pos hgt]
        field_simp [hgt.ne']
    apply Complex.ext
    · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re]
      linarith

/-- Operator decomposition `exp(i H t) = I + i t H + l(t^2 H^2) + i t m(t^2 H^2) H`
(`main.tex`, line 749). -/
theorem trueEvolutionOp_eq_hermitianAux {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    trueEvolutionOp H t =
      (1 : Matrix ι ι ℂ) + (Complex.I * (t : ℂ)) • H +
        cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (H * H)) +
        (Complex.I * (t : ℂ)) • (cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H)) * H) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem := hH.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hspec : H = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  have hexp : trueEvolutionOp H t =
      U * diagonal (fun i => Complex.exp (Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ :=
    trueEvolutionOp_eq_spectral hH t
  have hH2 : ((t ^ 2 : ℝ) : ℂ) • (H * H) =
      U * diagonal (fun i => (((t * hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    calc
      ((t ^ 2 : ℝ) : ℂ) • (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
          (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ))
          = ((t ^ 2 : ℝ) : ℂ) • (U * (diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      _ = U * diagonal (fun i => (((t * hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul,
              ← Matrix.diagonal_smul]
            congr 2; congr 1; ext i; simp [sq]; ring
  have hcfc_sq : ∀ f : ℝ → ℝ, cfc f (((t ^ 2 : ℝ) : ℂ) • (H * H)) =
      U * diagonal (fun i => (f ((t * hH.eigenvalues i) ^ 2) : ℂ)) * Uᴴ := by
    intro f
    have h1 : ((t ^ 2 : ℝ) : ℂ) • (H * H) = cfc (fun x : ℝ => (t * x) ^ 2) H := by
      rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      simpa [U, Function.comp_def, star_eq_conjTranspose] using hH2
    rw [h1, ← cfc_comp f (fun x : ℝ => (t * x) ^ 2) H
      (hg := (H.finite_real_spectrum.image _).continuousOn f)
      (hf := H.finite_real_spectrum.continuousOn _) (ha := hH.isSelfAdjoint)]
    rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hexp, hcfc_sq hermitianAuxL, hcfc_sq hermitianAuxM]
  have h1_conj : (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    simp [Matrix.diagonal_one, hUU]
  have hH_conj : (Complex.I * (t : ℂ)) • H =
      U * diagonal (fun i => Complex.I * ((t * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2; congr 1; ext i; simp [Complex.ofReal_mul, mul_assoc]
  have hmH_conj :
      (Complex.I * (t : ℂ)) •
          (U * diagonal (fun i => (hermitianAuxM ((t * hH.eigenvalues i) ^ 2) : ℂ)) * Uᴴ * H) =
        U * diagonal (fun i => Complex.I *
          ((hermitianAuxM ((t * hH.eigenvalues i) ^ 2) : ℂ) *
            ((t * hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
    conv_lhs => rhs; rhs; rw [hspec]
    calc
      (Complex.I * (t : ℂ)) •
          (U * diagonal _ * Uᴴ * (U * diagonal _ * Uᴴ))
          = (Complex.I * (t : ℂ)) • (U * (diagonal _ * diagonal _) * Uᴴ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      _ = U * diagonal (fun i => Complex.I *
            ((hermitianAuxM ((t * hH.eigenvalues i) ^ 2) : ℂ) *
              ((t * hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul,
              ← Matrix.diagonal_smul]
            congr 2; congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
            ring
  rw [h1_conj, hH_conj, hmH_conj]
  simp only [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal] using cexp_I_mul_eq_aux (t * hH.eigenvalues i)
  · simp [Matrix.diagonal, hij]

/-- **Approximation error of `Ẑ(Ht, At)` vs. `exp(i H t)`** (`main.tex`, line 765, sharpened by a
factor of 4):
`‖Ẑ(Ht, At) - exp(i H t)‖ ≤ (1 / 2) * t^2 * (1 + t * ‖H‖) * ‖A * Aᴴ - H * H‖`. -/
theorem norm_hermitianZExact_sub_trueEvolutionOp_le {M : ℕ} {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (A : Matrix ι (Fin M) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖hermitianZExact H A t - trueEvolutionOp H t‖ ≤
      (1 / 2 : ℝ) * t ^ 2 * (1 + t * ‖H‖) * ‖A * Aᴴ - H * H‖ := by
  have hAA_psd : (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)).PosSemidef := by
    have h1 : (A * Aᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
    exact h1.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg t, rfl⟩)
  have hHH_psd : (((t ^ 2 : ℝ) : ℂ) • (H * H)).PosSemidef := by
    have h1 : (H * H).PosSemidef := by
      simpa [hH.eq] using Matrix.posSemidef_conjTranspose_mul_self H
    exact h1.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg t, rfl⟩)
  have hdiff : hermitianZExact H A t - trueEvolutionOp H t =
      (cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
        cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (H * H))) +
      (Complex.I * (t : ℂ)) •
        ((cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
          cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))) * H) := by
    rw [hermitianZExact_eq, trueEvolutionOp_eq_hermitianAux hH t, Matrix.sub_mul, smul_sub]
    abel
  rw [hdiff]
  have hnorm_scaled : ‖((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ) - ((t ^ 2 : ℝ) : ℂ) • (H * H)‖ ≤
      t ^ 2 * ‖A * Aᴴ - H * H‖ := by
    rw [← smul_sub]
    calc
      ‖((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ - H * H)‖ ≤ ‖((t ^ 2 : ℝ) : ℂ)‖ * ‖A * Aᴴ - H * H‖ :=
        norm_smul_le _ _
      _ = t ^ 2 * ‖A * Aᴴ - H * H‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
  have hL := (norm_cfc_hermitianAuxL_sub_le hAA_psd hHH_psd).trans
    (mul_le_mul_of_nonneg_left hnorm_scaled (by norm_num))
  have hM := (norm_cfc_hermitianAuxM_sub_le hAA_psd hHH_psd).trans
    (mul_le_mul_of_nonneg_left hnorm_scaled (by norm_num))
  have hterm2 :
      ‖(Complex.I * (t : ℂ)) •
          ((cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
            cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))) * H)‖ ≤
        t * ((1 / 6 : ℝ) * (t ^ 2 * ‖A * Aᴴ - H * H‖)) * ‖H‖ := by
    calc
      ‖(Complex.I * (t : ℂ)) •
          ((cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
            cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))) * H)‖
          ≤ ‖Complex.I * (t : ℂ)‖ *
              ‖(cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
                cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))) * H‖ := norm_smul_le _ _
      _ ≤ (t) * (‖cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
              cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))‖ * ‖H‖) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
            exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) ht
      _ ≤ t * (((1 / 6 : ℝ) * (t ^ 2 * ‖A * Aᴴ - H * H‖)) * ‖H‖) := by
            gcongr
      _ = t * ((1 / 6 : ℝ) * (t ^ 2 * ‖A * Aᴴ - H * H‖)) * ‖H‖ := by ring
  have htri := norm_add_le
    (cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
      cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (H * H)))
    ((Complex.I * (t : ℂ)) •
      ((cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) -
        cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (H * H))) * H))
  have hnn : 0 ≤ t ^ 2 * ‖A * Aᴴ - H * H‖ * (t * ‖H‖) := by positivity
  nlinarith

/-- Power shift identity `A * (Aᴴ * A)^j * Aᴴ = (A * Aᴴ)^(j + 1)`. -/
theorem mul_conjTranspose_pow_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℂ) (j : ℕ) :
    A * (Aᴴ * A) ^ j * Aᴴ = (A * Aᴴ) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ k ih =>
    calc
      A * (Aᴴ * A) ^ (k + 1) * Aᴴ = (A * (Aᴴ * A) ^ k * Aᴴ) * (A * Aᴴ) := by
        simp only [pow_succ, Matrix.mul_assoc]
      _ = (A * Aᴴ) ^ (k + 1) * (A * Aᴴ) := by rw [ih]
      _ = (A * Aᴴ) ^ (k + 2) := by rw [← pow_succ]

private theorem re_sum_cexp_even (K : ℕ) (y : ℝ) :
    (∑ k ∈ Finset.range (2 * K + 4), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).re =
      1 + ∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * (y ^ 2) ^ (j + 1) := by
  induction K with
  | zero =>
    simp [Finset.sum_range_succ, pow_succ]
    ring
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 4 = (2 * m + 4) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, Complex.add_re, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hodd :
        ((Complex.I * (y : ℂ)) ^ (2 * m + 5) / (((2 * m + 5).factorial : ℕ) : ℂ)).re = 0 := by
      have hpow : (Complex.I * (y : ℂ)) ^ (2 * m + 5) =
          Complex.I * ((((-1 : ℝ) ^ (m + 2) * y ^ (2 * m + 5) : ℝ) : ℂ)) := by
        rw [mul_pow, show 2 * m + 5 = 2 * (m + 2) + 1 by omega, pow_succ, pow_mul, Complex.I_sq]
        push_cast; ring
      rw [hpow, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.mul_re]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        mul_zero, sub_self]
    have heven : ((Complex.I * (y : ℂ)) ^ (2 * m + 4) / (((2 * m + 4).factorial : ℕ) : ℂ)).re =
        (-1 : ℝ) ^ (m + 2) / (((2 * m + 4).factorial : ℕ) : ℝ) * (y ^ 2) ^ (m + 2) := by
      have hpow : (Complex.I * (y : ℂ)) ^ (2 * m + 4) =
          ((((-1 : ℝ) ^ (m + 2) * (y ^ 2) ^ (m + 2) : ℝ) : ℂ)) := by
        rw [mul_pow, show 2 * m + 4 = 2 * (m + 2) by omega, pow_mul, pow_mul, Complex.I_sq]
        push_cast; ring
      rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      ring
    rw [show 2 * m + 4 + 1 = 2 * m + 5 by omega, hodd, heven]
    have hidx : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [hidx]
    ring

private theorem im_sum_cexp_odd (K : ℕ) (y : ℝ) :
    (∑ k ∈ Finset.range (2 * K + 5), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).im =
      y + ∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * (y ^ 2) ^ (j + 1) * y := by
  induction K with
  | zero =>
    simp [Finset.sum_range_succ, pow_succ]
    ring
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 5 = (2 * m + 5) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_im, Complex.add_im, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have heven :
        ((Complex.I * (y : ℂ)) ^ (2 * m + 6) / (((2 * m + 6).factorial : ℕ) : ℂ)).im = 0 := by
      have hpow : (Complex.I * (y : ℂ)) ^ (2 * m + 6) =
          ((((-1 : ℝ) ^ (m + 3) * (y ^ 2) ^ (m + 3) : ℝ) : ℂ)) := by
        rw [mul_pow, show 2 * m + 6 = 2 * (m + 3) by omega, pow_mul, pow_mul, Complex.I_sq]
        push_cast; ring
      rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have hodd : ((Complex.I * (y : ℂ)) ^ (2 * m + 5) / (((2 * m + 5).factorial : ℕ) : ℂ)).im =
        (-1 : ℝ) ^ (m + 2) / (((2 * m + 5).factorial : ℕ) : ℝ) * (y ^ 2) ^ (m + 2) * y := by
      have hpow : (Complex.I * (y : ℂ)) ^ (2 * m + 5) =
          Complex.I * ((((-1 : ℝ) ^ (m + 2) * (y ^ 2) ^ (m + 2) * y : ℝ) : ℂ)) := by
        rw [mul_pow, show 2 * m + 5 = 2 * (m + 2) + 1 by omega, pow_succ, pow_succ, pow_mul,
          pow_mul, Complex.I_sq]
        push_cast; ring
      rw [hpow, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        one_mul]
      ring
    rw [show 2 * m + 5 + 1 = 2 * m + 6 by omega, heven, hodd]
    have hidx : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
    rw [hidx]
    ring

/-- Sharp scalar Taylor remainder for `hermitianAuxL`: for `x ≥ 0`,
`|∑_{j=0}^K ((-1)^{j+1}/(2j+2)!) x^{j+1} - hermitianAuxL x| ≤ (√x)^{2K+4} / (2K+4)!`. -/
theorem abs_truncL_sub_hermitianAuxL_le (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * x ^ (j + 1)) -
      hermitianAuxL x| ≤
      (Real.sqrt x) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by
  let y := Real.sqrt x
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg x
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx
  have hcexp := norm_cexp_I_mul_sub_sum_le (2 * K + 3) y
  have hre_le : |(Complex.exp (Complex.I * (y : ℂ)) -
      ∑ k ∈ Finset.range (2 * K + 4), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).re| ≤
      y ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by
    have h1 := Complex.abs_re_le_norm (Complex.exp (Complex.I * (y : ℂ)) -
      ∑ k ∈ Finset.range (2 * K + 4), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))
    rw [abs_of_nonneg hy_nn] at hcexp
    exact h1.trans hcexp
  have hre_eq : (Complex.exp (Complex.I * (y : ℂ)) -
      ∑ k ∈ Finset.range (2 * K + 4), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).re =
      hermitianAuxL x - ∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * x ^ (j + 1) := by
    rw [Complex.sub_re, re_sum_cexp_even K y, hy2, mul_comm Complex.I (y : ℂ), Complex.exp_mul_I,
      hermitianAuxL_eq]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, y]
    ring
  rw [hre_eq, abs_sub_comm] at hre_le
  exact hre_le

/-- Sharp scalar Taylor remainder for `hermitianAuxM`: for `x ≥ 0`,
`|∑_{j=0}^K ((-1)^{j+1}/(2j+3)!) x^{j+1} - hermitianAuxM x| ≤ (√x)^{2K+4} / (2K+4)!`. -/
theorem abs_truncM_sub_hermitianAuxM_le (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1)) -
      hermitianAuxM x| ≤
      (Real.sqrt x) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hermitianAuxM_of_nonpos (le_refl (0 : ℝ))]
  · let y := Real.sqrt x
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hx_pos
    have hy2 : y ^ 2 = x := Real.sq_sqrt hx
    have hcexp := norm_cexp_I_mul_sub_sum_le (2 * K + 4) y
    have him_le : |(Complex.exp (Complex.I * (y : ℂ)) -
        ∑ k ∈ Finset.range (2 * K + 5), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).im| ≤
        y ^ (2 * K + 5) / ((2 * K + 5).factorial : ℝ) := by
      have h1 := Complex.abs_im_le_norm (Complex.exp (Complex.I * (y : ℂ)) -
        ∑ k ∈ Finset.range (2 * K + 5), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))
      rw [abs_of_pos hy_pos] at hcexp
      exact h1.trans hcexp
    have him_eq : (Complex.exp (Complex.I * (y : ℂ)) -
        ∑ k ∈ Finset.range (2 * K + 5), (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)).im =
        y * (hermitianAuxM x - ∑ j ∈ Finset.range (K + 1),
          (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1)) := by
      rw [Complex.sub_im, im_sum_cexp_odd K y, hy2, mul_comm Complex.I (y : ℂ), Complex.exp_mul_I,
        hermitianAuxM_of_pos hx_pos]
      simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, y]
      have hsum :
          Real.sqrt x * ∑ j ∈ Finset.range (K + 1),
              (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1) =
            ∑ j ∈ Finset.range (K + 1),
              (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1) * Real.sqrt x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy_pos.ne', mul_one, hsum]
      ring
    rw [him_eq, abs_mul, abs_of_pos hy_pos, abs_sub_comm] at him_le
    have hdiv : |(∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1)) -
        hermitianAuxM x| ≤
        y ^ (2 * K + 4) / ((2 * K + 5).factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have h1 := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp him_le
      have hpow : y ^ (2 * K + 5) = y * y ^ (2 * K + 4) := by rw [pow_succ']
      rw [hpow] at h1
      nlinarith
    have hfac : ((2 * K + 4).factorial : ℝ) ≤ ((2 * K + 5).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    exact hdiv.trans (div_le_div_of_nonneg_left (pow_nonneg hy_pos.le _)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac)

/-- **Sharp operator truncation bound for `Ẑ_K(Ht, At) - Ẑ(Ht, At)`** (`main.tex`, line 804):
`‖Ẑ_K(Ht, At) - Ẑ(Ht, At)‖ ≤ (1 + t * ‖H‖) * (t * ‖A‖)^{2K+4} / (2K+4)!`. -/
theorem norm_hermitianZTrunc_sub_exact_le {M : ℕ} (H : Matrix ι ι ℂ)
    (A : Matrix ι (Fin M) ℂ) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖hermitianZTrunc H A K t - hermitianZExact H A t‖ ≤
      (1 + t * ‖H‖) * (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by
  let X : Matrix ι ι ℂ := ((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)
  have hX_psd : X.PosSemidef := by
    have h1 : (A * Aᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
    exact h1.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg t, rfl⟩)
  have hX_norm : ‖X‖ ≤ (t * ‖A‖) ^ 2 := by
    calc
      ‖X‖ ≤ ‖((t ^ 2 : ℝ) : ℂ)‖ * ‖A * Aᴴ‖ := norm_smul_le _ _
      _ = t ^ 2 * (‖A‖ * ‖A‖) := by
            have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
            rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t), h]
      _ = (t * ‖A‖) ^ 2 := by ring
  let pL : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (K + 1),
    (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * x ^ (j + 1)
  let pM : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (K + 1),
    (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1)
  have hF_eq : ((t ^ 2 : ℝ) : ℂ) • (A * hermitianFTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) =
      cfc pL X := by
    have hpow : ∀ j : ℕ,
        ((t ^ 2 : ℝ) : ℂ) • (A * ((((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) ^ j) * Aᴴ) = X ^ (j + 1) := by
      intro j
      rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_conjTranspose_pow_mul,
        smul_pow, ← pow_succ']
    have hsum_eq :
        ((t ^ 2 : ℝ) : ℂ) • (A * hermitianFTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) =
          ∑ j ∈ Finset.range (K + 1),
            (((-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ)) : ℝ) • X ^ (j + 1) := by
      rw [hermitianFTrunc_eq, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm ((t ^ 2 : ℝ) : ℂ), hpow j]
      ext a b; simp [Complex.real_smul]
    rw [hsum_eq]
    have hcfc_pL : cfc pL X = ∑ j ∈ Finset.range (K + 1),
        (((-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ)) : ℝ) • X ^ (j + 1) := by
      have hpL_fun : pL = ∑ j ∈ Finset.range (K + 1),
          fun x : ℝ => (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * x ^ (j + 1) := by
        ext x; simp [pL]
      rw [hpL_fun, cfc_sum (a := X) (hf := fun j _ => X.finite_real_spectrum.continuousOn _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cfc_const_mul _ (fun x : ℝ => x ^ (j + 1)) X,
        cfc_pow_id (R := ℝ) X (j + 1) (ha := hX_psd.isHermitian.isSelfAdjoint)]
    exact hcfc_pL.symm
  have hG_eq :
      (Complex.I * ((t ^ 3 : ℝ) : ℂ)) •
          (A * hermitianGTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ * H) =
        (Complex.I * (t : ℂ)) • (cfc pM X * H) := by
    have hpow : ∀ j : ℕ,
        ((t ^ 2 : ℝ) : ℂ) • (A * ((((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) ^ j) * Aᴴ) = X ^ (j + 1) := by
      intro j
      rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_conjTranspose_pow_mul,
        smul_pow, ← pow_succ']
    have hsum_eq :
        ((t ^ 2 : ℝ) : ℂ) • (A * hermitianGTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) =
          cfc pM X := by
      have h1 :
          ((t ^ 2 : ℝ) : ℂ) • (A * hermitianGTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) =
            ∑ j ∈ Finset.range (K + 1),
              (((-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ)) : ℝ) • X ^ (j + 1) := by
        rw [hermitianGTrunc_eq, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm ((t ^ 2 : ℝ) : ℂ), hpow j]
        ext a b; simp [Complex.real_smul]
      rw [h1]
      have hpM_fun : pM = ∑ j ∈ Finset.range (K + 1),
          fun x : ℝ => (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * x ^ (j + 1) := by
        ext x; simp [pM]
      rw [hpM_fun, cfc_sum (a := X) (hf := fun j _ => X.finite_real_spectrum.continuousOn _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cfc_const_mul _ (fun x : ℝ => x ^ (j + 1)) X,
        cfc_pow_id (R := ℝ) X (j + 1) (ha := hX_psd.isHermitian.isSelfAdjoint)]
    rw [← hsum_eq, Matrix.smul_mul, smul_smul]
    congr 1
    push_cast; ring
  have hdiff : hermitianZTrunc H A K t - hermitianZExact H A t =
      (cfc pL X - cfc hermitianAuxL X) +
        (Complex.I * (t : ℂ)) • ((cfc pM X - cfc hermitianAuxM X) * H) := by
    rw [hermitianZTrunc_eq, hermitianZExact_eq, hF_eq, hG_eq, Matrix.sub_mul, smul_sub]
    abel
  have hcfc_bound : ∀ (f g : ℝ → ℝ),
      (∀ x : ℝ, 0 ≤ x → |f x - g x| ≤ (Real.sqrt x) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ)) →
      ‖cfc f X - cfc g X‖ ≤ (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by
    intro f g hfg
    rw [← cfc_sub (a := X)
      (hf := X.finite_real_spectrum.continuousOn f) (hg := X.finite_real_spectrum.continuousOn g),
      hX_psd.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
      Real.norm_eq_abs]
    have heig_nn := hX_psd.eigenvalues_nonneg i
    have heig_le : hX_psd.isHermitian.eigenvalues i ≤ (t * ‖A‖) ^ 2 := by
      have h1 : |hX_psd.isHermitian.eigenvalues i| ≤ ‖X‖ := by
        rw [hX_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
        exact norm_le_pi_norm hX_psd.isHermitian.eigenvalues i
      rw [abs_of_nonneg heig_nn] at h1
      exact h1.trans hX_norm
    have hsqrt_le : Real.sqrt (hX_psd.isHermitian.eigenvalues i) ≤ t * ‖A‖ := by
      calc
        Real.sqrt (hX_psd.isHermitian.eigenvalues i) ≤ Real.sqrt ((t * ‖A‖) ^ 2) :=
          Real.sqrt_le_sqrt heig_le
        _ = t * ‖A‖ := Real.sqrt_sq (mul_nonneg ht (norm_nonneg A))
    calc
      |f (hX_psd.isHermitian.eigenvalues i) - g (hX_psd.isHermitian.eigenvalues i)|
          ≤ (Real.sqrt (hX_psd.isHermitian.eigenvalues i)) ^ (2 * K + 4) /
              ((2 * K + 4).factorial : ℝ) := hfg _ heig_nn
      _ ≤ (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _) (by positivity)
  have h1 := hcfc_bound pL hermitianAuxL (fun _ hx => abs_truncL_sub_hermitianAuxL_le K hx)
  have h2 := hcfc_bound pM hermitianAuxM (fun _ hx => abs_truncM_sub_hermitianAuxM_le K hx)
  rw [hdiff]
  calc
    ‖(cfc pL X - cfc hermitianAuxL X) +
        (Complex.I * (t : ℂ)) • ((cfc pM X - cfc hermitianAuxM X) * H)‖
        ≤ ‖cfc pL X - cfc hermitianAuxL X‖ +
            ‖(Complex.I * (t : ℂ)) • ((cfc pM X - cfc hermitianAuxM X) * H)‖ := norm_add_le _ _
    _ ≤ (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) +
          t * (((t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ)) * ‖H‖) := by
          refine add_le_add h1 ?_
          calc
            ‖(Complex.I * (t : ℂ)) • ((cfc pM X - cfc hermitianAuxM X) * H)‖
                ≤ ‖Complex.I * (t : ℂ)‖ * ‖(cfc pM X - cfc hermitianAuxM X) * H‖ := norm_smul_le _ _
            _ ≤ t * (‖cfc pM X - cfc hermitianAuxM X‖ * ‖H‖) := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
                  exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) ht
            _ ≤ t * (((t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ)) * ‖H‖) := by gcongr
    _ = (1 + t * ‖H‖) * (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) := by ring

end HermitianDecomp

/-! ### Matrix Bernstein concentration for `A Aᴴ - H^2` -/

section HermitianConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Matrix Bernstein concentration for `A Aᴴ - H^2`** (`main.tex`, Section 5, lines 767–778):
For nonzero Hermitian `H`, `M ≥ 1`, and `η ≥ √(‖H‖_F^2 ‖H‖^2 / M) + ‖H‖_F^2 / (3 M)`,
`P(‖A Aᴴ - H^2‖ ≥ η) ≤ 8 (‖H‖_F^2 / ‖H‖^2) exp(-(M η^2 / 2) / (‖H‖_F^2 (‖H‖^2 + η / 3)))`. -/
theorem prob_hermitian_gram_sub_sq_ge_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHne : H ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {η : ℝ}
    (hη : Real.sqrt (frobeniusNormSq H * ‖H‖ ^ 2 / (M : ℝ)) +
      (frobeniusNormSq H / (M : ℝ)) / 3 ≤ η) :
    ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure
        {s | η ≤ ‖hermitianSampleA H hHne s * (hermitianSampleA H hHne s)ᴴ - H * H‖}).toReal ≤
      8 * (frobeniusNormSq H / ‖H‖ ^ 2) *
        Real.exp (-(η ^ 2 / 2) /
          (frobeniusNormSq H * ‖H‖ ^ 2 / (M : ℝ) + (frobeniusNormSq H / (M : ℝ)) * η / 3)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hHF2_pos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hHne
  have hnorm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hHne
  let p := hermitianRowSamplePMF H hHne
  let colMat : ι → Matrix ι ι ℂ := fun q =>
    Matrix.vecMulVec (fun r => H r q) (fun r => star (H r q))
  have hcolMat_eq : ∀ q : ι, colMat q =
      (Matrix.of fun r (_ : Unit) => H r q) * (Matrix.of fun r (_ : Unit) => H r q)ᴴ := by
    intro q; ext i j
    simp [colMat, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hcolMat_psd : ∀ q : ι, (colMat q).PosSemidef := fun q => by
    rw [hcolMat_eq q]
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.of fun r (_ : Unit) => H r q)ᴴ
  have hcolMat_sq : ∀ q : ι, colMat q * colMat q = (colNormSq H q : ℂ) • colMat q := by
    intro q
    ext i j
    simp only [colMat, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      colNormSq_eq, Complex.ofReal_sum]
    rw [Finset.sum_mul]
    have : ∀ r : ι, H i q * star (H r q) * (H r q * star (H j q)) =
        ((‖H r q‖ ^ 2 : ℝ) : ℂ) * (H i q * star (H j q)) := by
      intro r
      have hsq : star (H r q) * H r q = ((‖H r q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc
        H i q * star (H r q) * (H r q * star (H j q))
            = (star (H r q) * H r q) * (H i q * star (H j q)) := by ring
        _ = ((‖H r q‖ ^ 2 : ℝ) : ℂ) * (H i q * star (H j q)) := by rw [hsq]
    simp only [this, ← Finset.sum_mul]
  have hsum_colMat : ∑ q : ι, colMat q = H * H := by
    ext i j
    simp only [Matrix.sum_apply, colMat, Matrix.vecMulVec_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hqj : star (H j q) = H q j := by
      have := congrArg (fun M : Matrix ι ι ℂ => M q j) hH.eq
      simpa [Matrix.conjTranspose_apply] using this
    rw [hqj]
  let ζ : ι → Matrix ι ι ℂ := fun q => ((p q).toReal⁻¹ : ℂ) • colMat q
  let X1 : ι → Matrix ι ι ℂ := fun q => ((1 / (M : ℝ) : ℝ) : ℂ) • (ζ q - H * H)
  have hHH_psd : (H * H).PosSemidef := by
    simpa [hH.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have hX1_herm : ∀ q : ι, (X1 q).IsHermitian := fun q => by
    have hζ : (ζ q).IsHermitian := by
      have : ζ q = (p q).toReal⁻¹ • colMat q := by ext i j; simp [ζ, Complex.real_smul]
      rw [this]; exact isHermitian_smul_real (hcolMat_psd q).isHermitian _
    have : X1 q = (1 / (M : ℝ)) • (ζ q - H * H) := by ext i j; simp [X1, Complex.real_smul]
    rw [this]; exact isHermitian_smul_real (hζ.sub hHH_psd.isHermitian) _
  have hsum_X1 : ∀ s : Fin M → ι,
      ∑ j : Fin M, X1 (s j) =
        hermitianSampleA H hHne s * (hermitianSampleA H hHne s)ᴴ - H * H := by
    intro s
    have hAA : hermitianSampleA H hHne s * (hermitianSampleA H hHne s)ᴴ =
        ∑ j : Fin M, ((1 / (M : ℝ) : ℝ) : ℂ) • ζ (s j) := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hermitianSampleA_apply,
        Matrix.sum_apply, Matrix.smul_apply, ζ, colMat, Matrix.vecMulVec_apply, smul_eq_mul,
        map_mul, Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq_nn : 0 ≤ (M : ℝ) * (p (s j)).toReal := mul_nonneg hM_pos.le ENNReal.toReal_nonneg
      have hsqrt_sq : (1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal)) *
          (1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal)) =
          (1 / (M : ℝ)) * (p (s j)).toReal⁻¹ := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hsq_nn, one_div, mul_inv, one_div]
      calc
        ((1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal) : ℝ) : ℂ) * H i (s j) *
            (((1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal) : ℝ) : ℂ) * (starRingEnd ℂ) (H k (s j)))
            = ((((1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal)) *
                (1 / Real.sqrt ((M : ℝ) * (p (s j)).toReal)) : ℝ) : ℂ)) *
                (H i (s j) * (starRingEnd ℂ) (H k (s j))) := by
              push_cast; ring
        _ = ((1 / (M : ℝ) : ℝ) : ℂ) * (((p (s j)).toReal⁻¹ : ℂ) *
              (H i (s j) * (starRingEnd ℂ) (H k (s j)))) := by
              rw [hsqrt_sq, Complex.ofReal_mul, Complex.ofReal_inv]; ring
    rw [hAA]
    simp only [X1, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
  have hE_ζ : ∑ q : ι, (p q).toReal • ζ q = H * H := by
    rw [← hsum_colMat]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ p.support
    · have hp_pos : 0 < (p q).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff p q).mp hq) (p.apply_ne_top q)
      have h1 : (p q).toReal • ζ q = ((p q).toReal * (p q).toReal⁻¹) • colMat q := by
        ext i j
        simp only [ζ, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
          Complex.ofReal_inv]
        ring
      rw [h1, mul_inv_cancel₀ hp_pos.ne', one_smul]
    · have hp0 : (p q).toReal = 0 := by
        have : p q = 0 := by simpa [PMF.mem_support_iff] using hq
        simp [this]
      have hcol0 : colNormSq H q = 0 := by
        rw [hermitianRowSamplePMF_apply_toReal] at hp0
        exact (div_eq_zero_iff.mp hp0).resolve_right hHF2_pos.ne'
      have hHcol : ∀ r, H r q = 0 := colNormSq_eq_zero_iff.mp hcol0
      have hmat0 : colMat q = 0 := by ext i j; simp [colMat, Matrix.vecMulVec_apply, hHcol]
      simp [hp0, hmat0]
  have hmean : ∑ q : ι, (p q).toReal • X1 q = 0 := by
    have h1 : ∑ q : ι, (p q).toReal • X1 q =
        ((1 / (M : ℝ) : ℝ) : ℂ) • ((∑ q : ι, (p q).toReal • ζ q) -
          (∑ q : ι, (p q).toReal • (H * H))) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ext i j; simp [X1, Complex.real_smul]; ring
    rw [h1, hE_ζ, ← Finset.sum_smul, sum_pmf_toReal, one_smul, sub_self, smul_zero]
  have hζ_norm_le : ∀ q ∈ p.support, ζ q ≤ frobeniusNormSq H • (1 : Matrix ι ι ℂ) := by
    intro q hq
    have hcol_pos : 0 < colNormSq H q := (hermitianRowSamplePMF_support_iff H hHne q).mp hq
    have hp_eq : (p q).toReal = colNormSq H q / frobeniusNormSq H :=
      hermitianRowSamplePMF_apply_toReal H hHne q
    have hζ_sq : ζ q * ζ q = frobeniusNormSq H • ζ q := by
      simp only [ζ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcolMat_sq q]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, hp_eq]
      push_cast
      field_simp [hcol_pos.ne', hHF2_pos.ne']
    have hζ_psd : (ζ q).PosSemidef := by
      have : ζ q = (p q).toReal⁻¹ • colMat q := by ext i j; simp [ζ, Complex.real_smul]
      rw [this]; exact (hcolMat_psd q).smul (inv_nonneg.mpr ENNReal.toReal_nonneg)
    rw [Matrix.le_iff, ← maxEig_le_iff_loewner hζ_psd.isHermitian,
      maxEig_le_iff hζ_psd.isHermitian]
    intro i
    let v := (hζ_psd.isHermitian.eigenvectorBasis i).ofLp
    have hv_eig : ζ q *ᵥ v = (hζ_psd.isHermitian.eigenvalues i : ℂ) • v :=
      hζ_psd.isHermitian.mulVec_eigenvectorBasis i
    have hv2 : (ζ q * ζ q) *ᵥ v = ((hζ_psd.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig, smul_smul]
      simp [sq]
    rw [hζ_sq, Matrix.smul_mulVec, hv_eig] at hv2
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn := hζ_psd.isHermitian.eigenvectorBasis.norm_eq_one i
      have : hζ_psd.isHermitian.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hn; norm_num at hn
    obtain ⟨r, hr⟩ : ∃ r : ι, v r ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hcr := congrFun hv2 r
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hcr
    rw [← mul_assoc] at hcr
    have hsc := mul_right_cancel₀ hr hcr
    rw [← Complex.ofReal_mul] at hsc
    have hsc_r : frobeniusNormSq H * hζ_psd.isHermitian.eigenvalues i =
        hζ_psd.isHermitian.eigenvalues i ^ 2 := Complex.ofReal_injective hsc
    have heig_nn := hζ_psd.eigenvalues_nonneg i
    nlinarith
  have hbound : ∀ q ∈ p.support, ‖X1 q‖ ≤ frobeniusNormSq H / (M : ℝ) := by
    intro q hq
    have hζ_psd : (ζ q).PosSemidef := by
      have : ζ q = (p q).toReal⁻¹ • colMat q := by ext i j; simp [ζ, Complex.real_smul]
      rw [this]; exact (hcolMat_psd q).smul (inv_nonneg.mpr ENNReal.toReal_nonneg)
    have hHH_le : H * H ≤ frobeniusNormSq H • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.le_iff, ← maxEig_le_iff_loewner hHH_psd.isHermitian,
        maxEig_le_iff hHH_psd.isHermitian]
      intro i
      have h1 : hHH_psd.isHermitian.eigenvalues i ≤ ‖H * H‖ := by
        rw [hHH_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
        exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm _ i)
      have h2 : ‖H * H‖ = ‖H‖ ^ 2 := by
        rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq]
      exact h1.trans (h2 ▸ opNorm_sq_le_frobeniusNormSq H)
    have hdiff_norm : ‖ζ q - H * H‖ ≤ frobeniusNormSq H := by
      have hdiff_h : (ζ q - H * H).IsHermitian := hζ_psd.isHermitian.sub hHH_psd.isHermitian
      rw [hdiff_h.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg hHF2_pos.le).mpr fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hpos : (frobeniusNormSq H • (1 : Matrix ι ι ℂ) - (-(ζ q - H * H))).PosSemidef := by
          have heq : frobeniusNormSq H • (1 : Matrix ι ι ℂ) - (-(ζ q - H * H)) =
              ζ q + (frobeniusNormSq H • (1 : Matrix ι ι ℂ) - H * H) := by abel
          rw [heq]
          exact hζ_psd.add (Matrix.le_iff.mp hHH_le)
        have hquad := (Complex.nonneg_iff.mp
          (hpos.dotProduct_mulVec_nonneg (hdiff_h.eigenvectorBasis i).ofLp)).1
        have hmul : (frobeniusNormSq H • (1 : Matrix ι ι ℂ) - (-(ζ q - H * H))) *ᵥ
            (hdiff_h.eigenvectorBasis i).ofLp =
            (((frobeniusNormSq H + hdiff_h.eigenvalues i : ℝ) : ℂ)) •
              (hdiff_h.eigenvectorBasis i).ofLp := by
          rw [sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            hdiff_h.mulVec_eigenvectorBasis i]
          ext r; simp [Complex.real_smul]; ring
        rw [hmul, dotProduct_smul, smul_eq_mul] at hquad
        have hunit : star (hdiff_h.eigenvectorBasis i).ofLp ⬝ᵥ
            (hdiff_h.eigenvectorBasis i).ofLp = 1 := by
          have h1 : inner ℂ (hdiff_h.eigenvectorBasis i) (hdiff_h.eigenvectorBasis i) = 1 := by
            simp
          rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        rw [hunit, mul_one, Complex.ofReal_re] at hquad
        linarith
      · have hpos : (frobeniusNormSq H • (1 : Matrix ι ι ℂ) - (ζ q - H * H)).PosSemidef := by
          have heq : frobeniusNormSq H • (1 : Matrix ι ι ℂ) - (ζ q - H * H) =
              (frobeniusNormSq H • (1 : Matrix ι ι ℂ) - ζ q) + H * H := by abel
          rw [heq]
          exact (Matrix.le_iff.mp (hζ_norm_le q hq)).add hHH_psd
        exact (maxEig_le_iff hdiff_h).mp ((maxEig_le_iff_loewner hdiff_h).mpr hpos) i
    calc
      ‖X1 q‖ ≤ ‖((1 / (M : ℝ) : ℝ) : ℂ)‖ * ‖ζ q - H * H‖ := norm_smul_le _ _
      _ = (1 / (M : ℝ)) * ‖ζ q - H * H‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / (M : ℝ)) * frobeniusNormSq H :=
            mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
      _ = frobeniusNormSq H / (M : ℝ) := by ring
  let W : Matrix ι ι ℂ := (frobeniusNormSq H / (M : ℝ)) • (H * H)
  have hW_psd : W.PosSemidef := hHH_psd.smul (by positivity)
  have hvar_one : ∑ q : ι, (p q).toReal • (X1 q * X1 q) ≤
      (frobeniusNormSq H / (M : ℝ) ^ 2) • (H * H) := by
    have hE_ζ2 : ∑ q : ι, (p q).toReal • (ζ q * ζ q) = frobeniusNormSq H • (H * H) := by
      rw [← hE_ζ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ p.support
      · have hcol_pos : 0 < colNormSq H q := (hermitianRowSamplePMF_support_iff H hHne q).mp hq
        have hp_eq : (p q).toReal = colNormSq H q / frobeniusNormSq H :=
          hermitianRowSamplePMF_apply_toReal H hHne q
        have hζ_sq : ζ q * ζ q = frobeniusNormSq H • ζ q := by
          simp only [ζ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcolMat_sq q]
          ext i j
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, hp_eq]
          push_cast
          field_simp [hcol_pos.ne', hHF2_pos.ne']
        rw [hζ_sq, smul_comm]
      · have hp0 : (p q).toReal = 0 := by
          have : p q = 0 := by simpa [PMF.mem_support_iff] using hq
          simp [this]
        simp [hp0]
    have hexpand : ∑ q : ι, (p q).toReal • ((ζ q - H * H) * (ζ q - H * H)) =
        frobeniusNormSq H • (H * H) - (H * H) * (H * H) := by
      have hterm : ∀ q : ι, (ζ q - H * H) * (ζ q - H * H) =
          ζ q * ζ q - ζ q * (H * H) - (H * H) * ζ q + (H * H) * (H * H) := fun q => by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      simp only [hterm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sum_pmf_toReal, one_smul, hE_ζ2]
      have h1 : ∑ q : ι, (p q).toReal • (ζ q * (H * H)) = (H * H) * (H * H) := by
        rw [← hE_ζ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [← Matrix.smul_mul]
      have h2 : ∑ q : ι, (p q).toReal • ((H * H) * ζ q) = (H * H) * (H * H) := by
        rw [← hE_ζ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [← Matrix.mul_smul]
      rw [h1, h2]; abel
    have hX1_sq : ∑ q : ι, (p q).toReal • (X1 q * X1 q) =
        (1 / (M : ℝ) ^ 2) • ∑ q : ι, (p q).toReal • ((ζ q - H * H) * (ζ q - H * H)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hX1_r : X1 q = (1 / (M : ℝ)) • (ζ q - H * H) := by
        ext i j; simp [X1, Complex.real_smul]
      rw [hX1_r, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hX1_sq, hexpand, Matrix.le_iff]
    have h4_psd : ((H * H) * (H * H)).PosSemidef := by
      simpa [hHH_psd.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self (H * H)
    have hsub_eq : (frobeniusNormSq H / (M : ℝ) ^ 2) • (H * H) -
        (1 / (M : ℝ) ^ 2) • (frobeniusNormSq H • (H * H) - (H * H) * (H * H)) =
        (1 / (M : ℝ) ^ 2) • ((H * H) * (H * H)) := by
      rw [smul_sub, smul_smul]
      have : (1 / (M : ℝ) ^ 2) * frobeniusNormSq H = frobeniusNormSq H / (M : ℝ) ^ 2 := by ring
      rw [this]; abel
    rw [hsub_eq]
    exact h4_psd.smul (by positivity)
  have hvar : ∑ _j : Fin M, ∑ q : ι, (p q).toReal • (X1 q * X1 q) ≤ W := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      Matrix.le_iff]
    have hW_eq : W = (M : ℝ) • ((frobeniusNormSq H / (M : ℝ) ^ 2) • (H * H)) := by
      rw [smul_smul]; simp only [W]; congr 1; field_simp [hM_pos.ne']
    rw [hW_eq, ← smul_sub]
    exact (Matrix.le_iff.mp hvar_one).smul hM_pos.le
  let v : ℝ := frobeniusNormSq H * ‖H‖ ^ 2 / (M : ℝ)
  have hv_pos : 0 < v := by positivity
  have hWv : ‖W‖ ≤ v := by
    have hW_c : W = ((frobeniusNormSq H / (M : ℝ) : ℝ) : ℂ) • (H * H) := by
      ext i j; simp [W, Complex.real_smul]
    rw [hW_c]
    calc
      ‖((frobeniusNormSq H / (M : ℝ) : ℝ) : ℂ) • (H * H)‖
          ≤ ‖((frobeniusNormSq H / (M : ℝ) : ℝ) : ℂ)‖ * ‖H * H‖ := norm_smul_le _ _
      _ = (frobeniusNormSq H / (M : ℝ)) * ‖H‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), sq,
              ← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq]
      _ = v := by simp only [v]; ring
  have hW_tr_div : W.trace.re / v = frobeniusNormSq H / ‖H‖ ^ 2 := by
    have hWtr : W.trace.re = (frobeniusNormSq H / (M : ℝ)) * frobeniusNormSq H := by
      simp only [W, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [← frobeniusNormSq_eq_trace_sq_of_isHermitian hH]
    rw [hWtr]
    simp only [v]
    field_simp [hM_pos.ne', hHF2_pos.ne', hnorm_pos.ne']
  have hbern := intrinsic_matrix_bernstein_norm (fun _ : Fin M => p) (fun _ => X1)
    (fun _ => hX1_herm) (fun _ => hmean) (L := frobeniusNormSq H / (M : ℝ)) (by positivity)
    (fun _ => hbound) hW_psd hvar hv_pos hWv hη
  rw [hW_tr_div] at hbern
  have hset_eq : {s : Fin M → ι | η ≤ ‖∑ j : Fin M, X1 (s j)‖} =
      {s : Fin M → ι | η ≤ ‖hermitianSampleA H hHne s * (hermitianSampleA H hHne s)ᴴ - H * H‖} := by
    ext s; simp only [Set.mem_ofPred_eq, hsum_X1 s]
  rw [iidSamplePMF_eq]
  rwa [hset_eq] at hbern

end HermitianConcentration

end Papers.arxiv_1804_02484
