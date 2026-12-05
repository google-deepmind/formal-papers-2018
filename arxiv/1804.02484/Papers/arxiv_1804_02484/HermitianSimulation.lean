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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_1804_02484.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_1804_02484.HermitianAnalytic
import Papers.arxiv_1804_02484.MatrixBernstein
import Papers.arxiv_1804_02484.PsdAnalytic
import Papers.arxiv_1804_02484.PsdSimulation

/-!
# Section 5: Theorem 2 (`thm:main`), Counterexample, Trace Shift (Corollary 1), and Witnesses

This module completes Section 5 (`sec:Hermitian`, Theorem 2 `thm:main`, Eqs.
`eq:Mquation`–`eq:Kquation`, Eqs. `eq:Timquation`–`eq:Spquation`, Eqs. 710–715, Eq. `eq:new_bound`,
and Corollary 1 `co:maininformal`) of `arXiv:1804.02484` completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Theorem 2 (`thm:main`, `main.tex:689-703`)**:
  - Concrete symbolic Walsh–Hadamard counterexample (`theorem2_literal_counterexample`, `n = 32`,
    `t = 1`, `ε = 1`, `δ = 1/2`, `M = 1`, `K = 6`) showing that literal Eq. `eq:Mquation` (which
    omitted the linear Bernstein term from a dimensional typo on line 773) fails with probability 1
    in the small-`t‖H‖` / high-rank regime.
  - Sharp repair A (`theorem_main_hermitian_repaired`), restoring the missing linear Bernstein term
    `4 t^2 (1 + t ‖H‖) ‖H‖_F^2 / ε * log(4 ‖H‖_F^2 / (δ ‖H‖^2))` while leaving Eq. `eq:Kquation`
    completely unchanged.
  - Sharp repair B (`theorem_main_hermitian_of_scale`), proving the exact unmodified Eqs.
    `eq:Mquation` and `eq:Kquation` whenever `ε / 32 ≤ t^2 ‖H‖^2 (1 + t ‖H‖)`.
* Trace-shift Frobenius minimization (`frobeniusNormSq_sub_smul_one_eq`, `eq:new_bound`), phase
  recovery (`trace_shift_phase_eq`), Corollary 1 (`corollary_trace_shifted_simulation`), and
  runtime/memory bounds (Eqs. 673–674, 683–685, 710–715).
* Unconditional non-degenerate joint-hypothesis witnesses for all main theorems
  (`witness_psd_and_density_simulation`, `witness_hermitian_indefinite_simulation`).
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

/-! ### Theorem 2 (`thm:main`, Repairs A and B) -/

section MainHermitianTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Repaired Theorem 2 (`thm:main`, `main.tex:689-703`, Repair A)**:
Restores the missing linear Bernstein term `4 t^2 (1 + t ‖H‖) ‖H‖_F^2 / ε` in Eq. `eq:Mquation`
while keeping Eq. `eq:Kquation` completely unchanged. Holds unconditionally for all nonzero
Hermitian `H`, unit states `‖ψ‖ = 1`, `ε, δ ∈ (0, 1]`, and `t > 0`. -/
theorem theorem_main_hermitian_repaired {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHne : H ≠ 0)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ε δ t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    {K M : ℕ}
    (hM : max (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2)
        (4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε) *
        Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) ≤ (M : ℝ))
    (hK : 4 * t * Real.sqrt (‖H‖ ^ 2 + ε) + Real.log (4 * (1 + t * ‖H‖) / ε) ≤ (K : ℝ)) :
    1 - δ ≤ ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure
      {s | ‖hermitianApproxState H hHne s K t ψ - trueState H t ψ‖ ≤ ε}).toReal := by
  have hHF2_pos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hHne
  have hnorm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hHne
  let R : ℝ := frobeniusNormSq H / ‖H‖ ^ 2
  have hR_ge_one : 1 ≤ R :=
    (one_le_div (sq_pos_of_pos hnorm_pos)).mpr (opNorm_sq_le_frobeniusNormSq H)
  have h4R_ge_4 : 4 ≤ 4 * R / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog4R_ge_1 : (1 : ℝ) < Real.log (4 * R / δ) := by
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
      _ ≤ Real.log (4 * R / δ) := Real.log_le_log (by norm_num) h4R_ge_4
  have hlog_eq : Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) = Real.log (4 * R / δ) := by
    congr 1; simp only [R]; field_simp [hδ0.ne', hnorm_pos.ne']
  rw [hlog_eq] at hM
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by
    have hpos_max : 0 < max
        (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2)
        (4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have : 0 < max
        (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2)
        (4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε) * Real.log (4 * R / δ) :=
      mul_pos hpos_max (by linarith)
    linarith
  have hM_ge_one : 1 ≤ M := Nat.succ_le_of_lt (Nat.cast_pos.mp hM_pos_real)
  let x : ℝ := t * ‖H‖
  have hx_pos : 0 < x := mul_pos ht hnorm_pos
  let η : ℝ := ε / (t ^ 2 * (1 + x))
  have hη_pos : 0 < η := by positivity
  let L : ℝ := frobeniusNormSq H / (M : ℝ)
  let v : ℝ := frobeniusNormSq H * ‖H‖ ^ 2 / (M : ℝ)
  have hM1 : 128 * (frobeniusNormSq H * ‖H‖ ^ 2 / η ^ 2) * Real.log (4 * R / δ) ≤ (M : ℝ) := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith : 0 ≤ Real.log (4 * R / δ))).trans hM
    have hsq_ineq : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
    have hcmp : 128 * (frobeniusNormSq H * ‖H‖ ^ 2 / η ^ 2) ≤
        256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2 := by
      simp only [η, x]
      have hdiv : frobeniusNormSq H * ‖H‖ ^ 2 / (ε / (t ^ 2 * (1 + t * ‖H‖))) ^ 2 =
          t ^ 4 * (1 + t * ‖H‖) ^ 2 * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2 := by
        field_simp [hε0.ne']
      rw [hdiv]
      have hsq' : (1 + t * ‖H‖) ^ 2 ≤ 2 * (1 + t ^ 2 * ‖H‖ ^ 2) := by
        have := hsq_ineq; simp only [x] at this; linarith
      have hmul := mul_le_mul_of_nonneg_left hsq'
        (show 0 ≤ 128 * (t ^ 4 * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) by positivity)
      calc
        128 * (t ^ 4 * (1 + t * ‖H‖) ^ 2 * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2)
            = 128 * (t ^ 4 * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) * (1 + t * ‖H‖) ^ 2 := by ring
        _ ≤ 128 * (t ^ 4 * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) * (2 * (1 + t ^ 2 * ‖H‖ ^ 2)) :=
            hmul
        _ = 256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hcmp (by linarith)).trans h1
  have hM2 : 4 * (frobeniusNormSq H / η) * Real.log (4 * R / δ) ≤ (M : ℝ) := by
    have h2 := (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by linarith : 0 ≤ Real.log (4 * R / δ))).trans hM
    have heq : 4 * (frobeniusNormSq H / η) = 4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε := by
      simp only [η, x]; field_simp [hε0.ne']
    rwa [heq]
  have hv_le : v ≤ η ^ 2 / (128 * Real.log (4 * R / δ)) := by
    simp only [v]
    rw [div_le_div_iff₀ hM_pos_real (by positivity)]
    have hmul : 128 * (frobeniusNormSq H * ‖H‖ ^ 2) * Real.log (4 * R / δ) ≤ (M : ℝ) * η ^ 2 := by
      have h' := mul_le_mul_of_nonneg_right hM1 (sq_nonneg η)
      have hsimp : 128 * (frobeniusNormSq H * ‖H‖ ^ 2 / η ^ 2) * Real.log (4 * R / δ) * η ^ 2 =
          128 * (frobeniusNormSq H * ‖H‖ ^ 2) * Real.log (4 * R / δ) := by
        field_simp [hη_pos.ne']
      linarith
    linarith
  have hL_le : L ≤ η / (4 * Real.log (4 * R / δ)) := by
    simp only [L]
    rw [div_le_div_iff₀ hM_pos_real (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hM2 hη_pos.le
    have hsimp : 4 * (frobeniusNormSq H / η) * Real.log (4 * R / δ) * η =
        4 * frobeniusNormSq H * Real.log (4 * R / δ) := by
      field_simp [hη_pos.ne']
    linarith
  have hη_cond : Real.sqrt v + L / 3 ≤ η := by
    have hsqrt_v : Real.sqrt v ≤ η / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : v ≤ η ^ 2 / 128 := hv_le.trans (div_le_div_of_nonneg_left (sq_nonneg η)
        (by norm_num) (by linarith))
      linarith [show η ^ 2 / 128 ≤ (η / 4) ^ 2 by nlinarith]
    have hL3 : L / 3 ≤ η / 12 := by
      have h1 : L ≤ η / 4 := hL_le.trans (div_le_div_of_nonneg_left hη_pos.le
        (by norm_num) (by linarith))
      linarith
    linarith
  have hbern := prob_hermitian_gram_sub_sq_ge_le hH hHne hM_ge_one hη_cond
  have htail_le_δ :
      8 * R * Real.exp (-(η ^ 2 / 2) / (v + L * η / 3)) ≤ δ := by
    have hlog8R_le : Real.log (8 * R / δ) ≤ 2 * Real.log (4 * R / δ) := by
      have h1 : 8 * R / δ ≤ (4 * R / δ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ 4 * R / δ := by linarith
        have hpos : (0 : ℝ) ≤ 4 * R / δ := by positivity
        calc
          8 * R / δ = 2 * (4 * R / δ) := by ring
          _ ≤ (4 * R / δ) * (4 * R / δ) := mul_le_mul_of_nonneg_right h2 hpos
          _ = (4 * R / δ) ^ 2 := (sq _).symm
      calc
        Real.log (8 * R / δ) ≤ Real.log ((4 * R / δ) ^ 2) :=
          Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (4 * R / δ) := by rw [Real.log_pow]; norm_num
    have hden_le : v + L * η / 3 ≤ η ^ 2 / (4 * Real.log (4 * R / δ)) := by
      have h1 : L * η / 3 ≤ η ^ 2 / (12 * Real.log (4 * R / δ)) := by
        have hmul := mul_le_mul_of_nonneg_right hL_le hη_pos.le
        have : η / (4 * Real.log (4 * R / δ)) * η / 3 = η ^ 2 / (12 * Real.log (4 * R / δ)) := by
          ring
        linarith
      have hsum_eq : η ^ 2 / (128 * Real.log (4 * R / δ)) +
          η ^ 2 / (12 * Real.log (4 * R / δ)) =
          (35 / 384) * (η ^ 2 / Real.log (4 * R / δ)) := by
        field_simp [(by linarith : Real.log (4 * R / δ) ≠ 0)]; ring
      have hcmp : (35 / 384 : ℝ) * (η ^ 2 / Real.log (4 * R / δ)) ≤
          η ^ 2 / (4 * Real.log (4 * R / δ)) := by
        have hnn : 0 ≤ η ^ 2 / Real.log (4 * R / δ) := by positivity
        have : η ^ 2 / (4 * Real.log (4 * R / δ)) = (1 / 4) * (η ^ 2 / Real.log (4 * R / δ)) := by
          ring
        rw [this]
        nlinarith
      linarith
    have hexpo_ge : Real.log (8 * R / δ) ≤ (η ^ 2 / 2) / (v + L * η / 3) := by
      have hge2 : 2 * Real.log (4 * R / δ) ≤ (η ^ 2 / 2) / (v + L * η / 3) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hden_le (by linarith : 0 ≤ 2 * Real.log (4 * R / δ))
        have hrhs :
            2 * Real.log (4 * R / δ) * (η ^ 2 / (4 * Real.log (4 * R / δ))) = η ^ 2 / 2 := by
          field_simp [(by linarith : Real.log (4 * R / δ) ≠ 0)]; ring
        linarith
      exact hlog8R_le.trans hge2
    have hexp_le : Real.exp (-(η ^ 2 / 2) / (v + L * η / 3)) ≤ δ / (8 * R) := by
      have hneg : -(η ^ 2 / 2) / (v + L * η / 3) ≤ -Real.log (8 * R / δ) := by
        rw [neg_div]; linarith
      calc
        Real.exp (-(η ^ 2 / 2) / (v + L * η / 3))
            ≤ Real.exp (-Real.log (8 * R / δ)) := Real.exp_le_exp.mpr hneg
        _ = (8 * R / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (8 * R) := inv_div _ _
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 8 * R)
    have hrhs : 8 * R * (δ / (8 * R)) = δ := by field_simp [(by positivity : 8 * R ≠ 0)]
    linarith
  let bad := {s : Fin M → ι |
    η ≤ ‖hermitianSampleA H hHne s * (hermitianSampleA H hHne s)ᴴ - H * H‖}
  let good := {s : Fin M → ι | ‖hermitianApproxState H hHne s K t ψ - trueState H t ψ‖ ≤ ε}
  have hcompl_sub : goodᶜ ⊆ bad := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, good] at hs
    simp only [Set.mem_ofPred_eq, bad]
    by_contra hlt
    push Not at hlt
    let A := hermitianSampleA H hHne s
    have hE1 : ‖hermitianZExact H A t - trueEvolutionOp H t‖ ≤ ε / 2 := by
      have h1 := norm_hermitianZExact_sub_trueEvolutionOp_le hH A ht.le
      have h2 := mul_le_mul_of_nonneg_left hlt.le
        (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2 * (1 + t * ‖H‖))
      have hsimp : (1 / 2 : ℝ) * t ^ 2 * (1 + t * ‖H‖) * η = ε / 2 := by
        simp only [η, x]; field_simp [ht.ne', (by positivity : 1 + t * ‖H‖ ≠ 0)]
      linarith
    have htA_le : t * ‖A‖ ≤ x + 1 := by
      have hAA_norm : ‖A‖ ^ 2 ≤ ‖H‖ ^ 2 + η := by
        have h1 : ‖A * Aᴴ‖ - ‖H * H‖ ≤ ‖A * Aᴴ - H * H‖ := norm_sub_norm_le _ _
        have hA2 : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
          rw [sq]; simpa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
            Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
        have hH2 : ‖H * H‖ = ‖H‖ ^ 2 := by
          rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq]
        linarith
      have ht2_A2 : (t * ‖A‖) ^ 2 ≤ (x + 1) ^ 2 := by
        have ht2_η : t ^ 2 * η ≤ 1 := by
          simp only [η, x]
          have heq : t ^ 2 * (ε / (t ^ 2 * (1 + t * ‖H‖))) = ε / (1 + t * ‖H‖) := by
            field_simp [ht.ne']
          rw [heq, div_le_one (by positivity)]
          linarith
        have hmul : t ^ 2 * ‖A‖ ^ 2 ≤ t ^ 2 * (‖H‖ ^ 2 + η) :=
          mul_le_mul_of_nonneg_left hAA_norm (sq_nonneg t)
        have hx2 : t ^ 2 * ‖H‖ ^ 2 = x ^ 2 := (mul_pow t ‖H‖ 2).symm
        calc
          (t * ‖A‖) ^ 2 = t ^ 2 * ‖A‖ ^ 2 := mul_pow t ‖A‖ 2
          _ ≤ t ^ 2 * ‖H‖ ^ 2 + t ^ 2 * η := by linarith only [hmul]
          _ ≤ x ^ 2 + 1 := by linarith only [hx2, ht2_η]
          _ ≤ (x + 1) ^ 2 := by nlinarith only [hx_pos]
      exact (sq_le_sq₀ (mul_nonneg ht.le (norm_nonneg A)) (by positivity)).mp ht2_A2
    have hK_ge_x : 4 * x + Real.log (4 * (1 + x) / ε) ≤ (K : ℝ) := by
      have hsq : ‖H‖ ≤ Real.sqrt (‖H‖ ^ 2 + ε) := by
        calc
          ‖H‖ = Real.sqrt (‖H‖ ^ 2) := (Real.sqrt_sq (norm_nonneg H)).symm
          _ ≤ Real.sqrt (‖H‖ ^ 2 + ε) := Real.sqrt_le_sqrt (by linarith only [hε0])
      have h4x : 4 * x ≤ 4 * t * Real.sqrt (‖H‖ ^ 2 + ε) := by
        calc
          4 * x = 4 * t * ‖H‖ := by simp only [x]; ring
          _ ≤ 4 * t * Real.sqrt (‖H‖ ^ 2 + ε) := mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith only [h4x, hK]
    have hlog4_pos : 0 < Real.log (4 * (1 + x) / ε) :=
      Real.log_pos (by rw [one_lt_div hε0]; linarith only [hε1, hx_pos])
    have he_lt_3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_mul_le : Real.exp 1 * (t * ‖A‖) ≤ 3 * (x + 1) := by
      calc
        Real.exp 1 * (t * ‖A‖) ≤ Real.exp 1 * (x + 1) :=
          mul_le_mul_of_nonneg_left htA_le (Real.exp_pos 1).le
        _ ≤ 3 * (x + 1) := mul_le_mul_of_nonneg_right he_lt_3.le (by positivity)
    have h2K4_gt : Real.exp 1 * (t * ‖A‖) < ((2 * K + 4 : ℕ) : ℝ) := by
      push_cast
      linarith only [hexp_mul_le, hK_ge_x, hlog4_pos, hx_pos]
    have hpow_le := pow_div_factorial_le_exp (mul_nonneg ht.le (norm_nonneg A)) h2K4_gt
    have hlog2_le : Real.log (2 * (1 + x) / ε) ≤
        ((2 * K + 4 : ℕ) : ℝ) - Real.exp 1 * (t * ‖A‖) := by
      have h1 : Real.log (2 * (1 + x) / ε) ≤ Real.log (4 * (1 + x) / ε) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by linarith only [hx_pos]) hε0.le)
      push_cast
      linarith only [h1, hexp_mul_le, hK_ge_x, hx_pos]
    have hE2 : ‖hermitianZTrunc H A K t - hermitianZExact H A t‖ ≤ ε / 2 := by
      have htr := norm_hermitianZTrunc_sub_exact_le H A K ht.le
      have hexp_le : (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) ≤
          ε / (2 * (1 + x)) := by
        calc
          (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ)
              ≤ Real.exp (-(((2 * K + 4 : ℕ) : ℝ) - Real.exp 1 * (t * ‖A‖))) := hpow_le
          _ ≤ Real.exp (-Real.log (2 * (1 + x) / ε)) := Real.exp_le_exp.mpr (by linarith)
          _ = (2 * (1 + x) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = ε / (2 * (1 + x)) := inv_div _ _
      have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 + x)
      have hrhs : (1 + x) * (ε / (2 * (1 + x))) = ε / 2 := by
        field_simp [(by positivity : 1 + x ≠ 0)]
      have hlhs : (1 + t * ‖H‖) * (t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ) =
          (1 + x) * ((t * ‖A‖) ^ (2 * K + 4) / ((2 * K + 4).factorial : ℝ)) := by
        simp only [x]; ring
      linarith
    have hstate_le : ‖hermitianApproxState H hHne s K t ψ - trueState H t ψ‖ ≤ ε := by
      have hsub : hermitianApproxState H hHne s K t ψ - trueState H t ψ =
          matMulEuclidean (hermitianZTrunc H A K t - trueEvolutionOp H t) ψ := by
        rw [hermitianApproxState_eq, trueState_eq]
        exact (matMulEuclidean_sub _ _ _).symm
      rw [hsub]
      calc
        ‖matMulEuclidean (hermitianZTrunc H A K t - trueEvolutionOp H t) ψ‖
            ≤ ‖hermitianZTrunc H A K t - trueEvolutionOp H t‖ * ‖ψ‖ := norm_matMulEuclidean_le _ _
        _ = ‖(hermitianZTrunc H A K t - hermitianZExact H A t) +
              (hermitianZExact H A t - trueEvolutionOp H t)‖ := by
              rw [hψ, mul_one]; congr 1; abel
        _ ≤ ‖hermitianZTrunc H A K t - hermitianZExact H A t‖ +
              ‖hermitianZExact H A t - trueEvolutionOp H t‖ := norm_add_le _ _
        _ ≤ ε := by linarith
    linarith
  have hcompl_le : ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure goodᶜ).toReal ≤
      ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure bad).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure.mono hcompl_sub)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (iidSamplePMF M (hermitianRowSamplePMF H hHne)) good
  linarith

/-- **Repaired Theorem 2 (Repair B — exact unmodified Eqs. `eq:Mquation` and `eq:Kquation`)**:
Whenever the evolution scale satisfies `ε / 32 ≤ t^2 ‖H‖^2 (1 + t ‖H‖)` (in particular whenever
`t ‖H‖ ≥ 1`), the paper's exact unmodified sample and truncation bounds Eqs. `eq:Mquation` and
`eq:Kquation` imply `‖ψ̂_{K,M}(t) - ψ(t)‖ ≤ ε` with probability at least `1 - δ`. -/
theorem theorem_main_hermitian_of_scale {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHne : H ≠ 0)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ε δ t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    (hscale : ε / 32 ≤ t ^ 2 * ‖H‖ ^ 2 * (1 + t * ‖H‖))
    {K M : ℕ}
    (hM : (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) *
        Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) ≤ (M : ℝ))
    (hK : 4 * t * Real.sqrt (‖H‖ ^ 2 + ε) + Real.log (4 * (1 + t * ‖H‖) / ε) ≤ (K : ℝ)) :
    1 - δ ≤ ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure
      {s | ‖hermitianApproxState H hHne s K t ψ - trueState H t ψ‖ ≤ ε}).toReal := by
  have hHF2_pos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hHne
  have hlin_le_var :
      4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε ≤
        256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2 := by
    let x := t * ‖H‖
    have hsq : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
    have h1 : 4 * ε * (1 + x) ≤ 128 * x ^ 2 * (1 + x) ^ 2 := by
      have hsc : ε ≤ 32 * x ^ 2 * (1 + x) := by
        have : x ^ 2 = t ^ 2 * ‖H‖ ^ 2 := mul_pow t ‖H‖ 2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsc (by positivity : 0 ≤ 4 * (1 + x))
      linarith
    have h2 : 4 * ε * (1 + x) ≤ 256 * x ^ 2 * (1 + x ^ 2) := by
      have : 128 * x ^ 2 * (1 + x) ^ 2 ≤ 256 * x ^ 2 * (1 + x ^ 2) := by
        nlinarith [sq_nonneg x]
      linarith
    rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
    have hlhs : 4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H * ε ^ 2 =
        (4 * ε * (1 + x)) * (t ^ 2 * frobeniusNormSq H * ε) := by simp only [x]; ring
    have hrhs : 256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 * ε =
        (256 * x ^ 2 * (1 + x ^ 2)) * (t ^ 2 * frobeniusNormSq H * ε) := by
      simp only [x]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hM' : max (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2)
      (4 * t ^ 2 * (1 + t * ‖H‖) * frobeniusNormSq H / ε) *
      Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) ≤ (M : ℝ) := by
    rwa [max_eq_left hlin_le_var]
  exact theorem_main_hermitian_repaired hH hHne hψ hε0 hε1 hδ0 hδ1 ht hM' hK

end MainHermitianTheorem

/-! ### Concrete counterexample to literal Theorem 2 (`thm:main`, `main.tex:689-703`) -/

section TheoremTwoCounterexample

/-- Binary inner product parity `(∑_i (u_i && v_i))` on `QubitIdx n`. -/
def bitInnerCount {n : ℕ} (u v : QubitIdx n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i && v i).card

/-- Normalized Walsh–Hadamard matrix on `n` qubits with normalization `2^{-m}` (when `n = 2m`):
`W_{u, v} = 2^{-m} (-1)^{⟨u, v⟩}` (real symmetric, involutive `W^2 = I` for `n = 2m`). -/
noncomputable def walshHadamard (n m : ℕ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun u v => ((((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInnerCount u v : ℝ) : ℂ)

/-- The normalized Walsh–Hadamard matrix `walshHadamard n m` is Hermitian. -/
theorem walshHadamard_isHermitian (n m : ℕ) : (walshHadamard n m).IsHermitian := by
  ext u v
  simp only [walshHadamard, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  have hcomm : bitInnerCount v u = bitInnerCount u v := by
    unfold bitInnerCount; congr 1; ext i; simp [Bool.and_comm]
  rw [hcomm]

/-- The normalized Walsh–Hadamard matrix is involutive (`W * W = 1`) whenever `n = 2 * m`. -/
theorem walshHadamard_mul_self {n m : ℕ} (hnm : n = 2 * m) :
    walshHadamard n m * walshHadamard n m = 1 := by
  ext u w
  simp only [walshHadamard, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hprod : ∀ v : QubitIdx n,
      ((((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInnerCount u v : ℝ) : ℂ) *
        ((((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInnerCount v w : ℝ) : ℂ) =
      ((((2 : ℝ) ^ (2 * m))⁻¹ * (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v) : ℝ) : ℂ) := by
    intro v
    have hcomm : bitInnerCount v w = bitInnerCount w v := by
      unfold bitInnerCount; congr 1; ext i; simp [Bool.and_comm]
    rw [hcomm, ← Complex.ofReal_mul]
    congr 1
    have h2 : ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ (2 * m))⁻¹ := by
      rw [← mul_inv, ← pow_add, two_mul]
    calc
      ((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInnerCount u v *
          (((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInnerCount w v)
          = (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
            ((-1 : ℝ) ^ bitInnerCount u v * (-1 : ℝ) ^ bitInnerCount w v) := by ring
      _ = ((2 : ℝ) ^ (2 * m))⁻¹ * (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v) := by
            rw [h2, pow_add]
  simp only [hprod, ← Complex.ofReal_sum]
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte]
    have hsign : ∀ v : QubitIdx n,
        (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount u v) = 1 := fun v => by
      rw [← two_mul, pow_mul]; norm_num
    simp only [hsign, mul_one, Finset.sum_const, Finset.card_univ, card_qubitIdx, hnm, nsmul_eq_mul]
    have hne : ((2 : ℂ) ^ (2 * m)) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hne
  · simp only [huw, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, u i₀ ≠ w i₀ := by
      by_contra hall; push Not at hall; exact huw (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : QubitIdx n → QubitIdx n :=
      fun v i => if i = i₀ then !(v i) else v i
    have hflip_inv : Function.Involutive flip := by
      intro v; ext i; simp only [flip]; split_ifs <;> simp
    have hflip_sign : ∀ v : QubitIdx n,
        (-1 : ℝ) ^ (bitInnerCount u (flip v) + bitInnerCount w (flip v)) =
          -((-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v)) := by
      intro v
      have hcard_toggle : ∀ (x : QubitIdx n),
          (if x i₀ then
            (if v i₀ then bitInnerCount x (flip v) + 1 = bitInnerCount x v
             else bitInnerCount x (flip v) = bitInnerCount x v + 1)
          else bitInnerCount x (flip v) = bitInnerCount x v) := by
        intro x
        unfold bitInnerCount
        have hdiff : ∀ i : Fin n, i ≠ i₀ → (x i && flip v i) = (x i && v i) := by
          intro i hi; simp [flip, hi]
        cases hxi : x i₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i = i₀
          · subst hi; simp [hxi]
          · rw [hdiff i hi]
        · simp only [↓reduceIte]
          cases hvi : v i₀
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hset : (Finset.univ.filter fun i => x i && flip v i) =
                insert i₀ (Finset.univ.filter fun i => x i && v i) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = i₀
              · subst hi; simp [flip, hxi, hvi]
              · simp [hi, hdiff i hi]
            rw [hset, Finset.card_insert_of_notMem (by simp [hvi])]
          · simp only [↓reduceIte]
            have hset : (Finset.univ.filter fun i => x i && v i) =
                insert i₀ (Finset.univ.filter fun i => x i && flip v i) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = i₀
              · subst hi; simp [flip, hxi, hvi]
              · simp [hi, hdiff i hi]
            rw [hset, Finset.card_insert_of_notMem (by simp [flip, hvi])]
      have hu_t := hcard_toggle u
      have hw_t := hcard_toggle w
      cases hui : u i₀ <;> cases hwi : w i₀
      · exact absurd (hui.trans hwi.symm) hi₀
      · simp only [hui, hwi, Bool.false_eq_true, ↓reduceIte] at hu_t hw_t
        cases hvi : v i₀ <;> simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hw_t
        · rw [hu_t, hw_t, ← add_assoc, pow_succ]; ring
        · rw [hu_t, ← hw_t, ← add_assoc, pow_succ]; ring
      · simp only [hui, hwi, Bool.false_eq_true, ↓reduceIte] at hu_t hw_t
        cases hvi : v i₀ <;> simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hu_t
        · rw [hu_t, hw_t, add_right_comm, pow_succ]; ring
        · rw [← hu_t, hw_t, add_right_comm, pow_succ]; ring
      · exact absurd (hui.trans hwi.symm) hi₀
    have hsum_zero : ∑ v : QubitIdx n,
        ((2 : ℝ) ^ (2 * m))⁻¹ * (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v) = 0 := by
      have hself : ∑ v : QubitIdx n,
          ((2 : ℝ) ^ (2 * m))⁻¹ * (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v) =
          -(∑ v : QubitIdx n,
            ((2 : ℝ) ^ (2 * m))⁻¹ * (-1 : ℝ) ^ (bitInnerCount u v + bitInnerCount w v)) := by
        conv_lhs => rw [← Equiv.sum_comp hflip_inv.toPerm]
        simp only [Function.Involutive.coe_toPerm, hflip_sign, mul_neg, Finset.sum_neg_distrib]
      linarith
    rw [hsum_zero, Complex.ofReal_zero]

private noncomputable def walsh32H : Matrix (QubitIdx 32) (QubitIdx 32) ℂ :=
  (((2 : ℝ)⁻¹ ^ 12 : ℝ) : ℂ) • walshHadamard 32 16

private abbrev walsh32E0 : QubitIdx 32 := Function.const (Fin 32) false

private noncomputable def walsh32Psi : EuclideanSpace ℂ (QubitIdx 32) :=
  WithLp.toLp 2 (Pi.single walsh32E0 1)

private noncomputable def walsh32CF : ℝ :=
  ∑ j ∈ Finset.range 7, (-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ) * (256 : ℝ) ^ j

private theorem walsh32_cF_lt : walsh32CF < -1700 := by
  simp only [walsh32CF, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]

private theorem walsh32H_im_zero (r c : QubitIdx 32) : (walsh32H r c).im = 0 := by
  simp only [walsh32H, walshHadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private theorem im_mul_conjTranspose_mul_mulVec_zero {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin 1) ℂ) (H : Matrix ι ι ℂ) (v : ι → ℂ)
    (hA : ∀ x c, (A x c).im = 0) (hH : ∀ x y, (H x y).im = 0) (hv : ∀ x, (v x).im = 0)
    (r : ι) :
    (((A * Aᴴ * H) *ᵥ v) r).im = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Complex.mul_im, hv x, mul_zero, zero_add]
  suffices h1 : (∑ y : ι, (∑ z : Fin 1, A r z * star (A y z)) * H y x).im = 0 by
    rw [h1, zero_mul]
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Complex.mul_im, hH y x, mul_zero, zero_add]
  have h2 : (∑ z : Fin 1, A r z * star (A y z)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.mul_im, Complex.star_def, Complex.conj_im, hA r z, hA y z]
    ring
  rw [h2, zero_mul]

private theorem walsh32_true_re (hH : walsh32H.IsHermitian)
    (hH_sq : walsh32H * walsh32H =
      ((((2 : ℝ)⁻¹ ^ 12) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ))
    (r : QubitIdx 32) :
    ((trueState walsh32H 1 walsh32Psi).ofLp r).re =
      if r = walsh32E0 then Real.cos ((2 : ℝ)⁻¹ ^ 12) else 0 := by
  let a : ℝ := (2 : ℝ)⁻¹ ^ 12
  have ha_pos : 0 < a := by positivity
  have htrue_op : trueEvolutionOp walsh32H 1 =
      ((Real.cos a : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) +
        (Complex.I * ((Real.sin a / a : ℝ) : ℂ)) • walsh32H := by
    rw [trueEvolutionOp_eq_hermitianAux hH 1]
    have h1H2 : (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (walsh32H * walsh32H) =
        ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) := by
      rw [hH_sq]; simp only [one_pow, Complex.ofReal_one, one_smul]; rfl
    rw [h1H2]
    have hcfc_c : ∀ f : ℝ → ℝ,
        cfc f (((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ)) =
          (f (a ^ 2) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) := by
      intro f
      have hsm : ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) =
          algebraMap ℝ (Matrix (QubitIdx 32) (QubitIdx 32) ℂ) (a ^ 2) := by
        ext i j
        by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, h]
      rw [hsm, cfc_algebraMap]
      ext i j
      by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, h]
    rw [hcfc_c hermitianAuxL, hcfc_c hermitianAuxM, hermitianAuxL_eq,
      hermitianAuxM_of_pos (sq_pos_of_pos ha_pos), Real.sqrt_sq ha_pos.le,
      Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [trueState_eq, ofLp_matMulEuclidean, htrue_op, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    walsh32Psi, Pi.single_apply]
  have hHim : ((walsh32H *ᵥ Pi.single walsh32E0 (1 : ℂ)) r).im = 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, walsh32H_im_zero]
  rw [hHim]
  split_ifs <;> simp [a]

private theorem walsh32_sample_apply (hHne : walsh32H ≠ 0)
    (hHF2 : frobeniusNormSq walsh32H = 256)
    (hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = ((2 : ℝ)⁻¹ ^ 12) ^ 2)
    (s : Fin 1 → QubitIdx 32) (r : QubitIdx 32) :
    hermitianSampleA walsh32H hHne s r 0 =
      ((((2 : ℝ)⁻¹ ^ 12) * (-1 : ℝ) ^ bitInnerCount r (s 0) : ℝ) : ℂ) := by
  have hpq : (hermitianRowSamplePMF walsh32H hHne (s 0)).toReal = ((2 : ℝ) ^ 32)⁻¹ := by
    rw [hermitianRowSamplePMF_apply_toReal, hcol_eq (s 0), hHF2]
    norm_num
  rw [hermitianSampleA_apply, hpq]
  simp only [Nat.cast_one, one_mul, walsh32H, walshHadamard, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hsqrt : Real.sqrt (((2 : ℝ) ^ 32)⁻¹) = ((2 : ℝ) ^ 16)⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  rw [hsqrt]
  field_simp [(by positivity : (2 : ℝ) ^ 16 ≠ 0)]

private theorem walsh32_sample_AtA (hHne : walsh32H ≠ 0)
    (hHF2 : frobeniusNormSq walsh32H = 256)
    (hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = ((2 : ℝ)⁻¹ ^ 12) ^ 2)
    (s : Fin 1 → QubitIdx 32) :
    (hermitianSampleA walsh32H hHne s)ᴴ * hermitianSampleA walsh32H hHne s =
      ((256 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    walsh32_sample_apply hHne hHF2 hcol_eq s, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  apply congrArg Complex.ofReal
  have hterm : ∀ r : QubitIdx 32,
      ((2 : ℝ)⁻¹ ^ 12 * (-1 : ℝ) ^ bitInnerCount r (s 0)) *
        ((2 : ℝ)⁻¹ ^ 12 * (-1 : ℝ) ^ bitInnerCount r (s 0)) = ((2 : ℝ)⁻¹ ^ 12) ^ 2 := by
    intro r
    have h1 : (-1 : ℝ) ^ bitInnerCount r (s 0) * (-1 : ℝ) ^ bitInnerCount r (s 0) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_qubitIdx, nsmul_eq_mul]
  norm_num

private theorem walsh32_real_Gterm (hHne : walsh32H ≠ 0)
    (hHF2 : frobeniusNormSq walsh32H = 256)
    (hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = ((2 : ℝ)⁻¹ ^ 12) ^ 2)
    (s : Fin 1 → QubitIdx 32) (r : QubitIdx 32) :
    (((hermitianSampleA walsh32H hHne s *
      hermitianGTrunc 6 ((1 : ℂ) • ((hermitianSampleA walsh32H hHne s)ᴴ *
        hermitianSampleA walsh32H hHne s)) *
      (hermitianSampleA walsh32H hHne s)ᴴ * walsh32H) *ᵥ walsh32Psi.ofLp) r).im = 0 := by
  let A := hermitianSampleA walsh32H hHne s
  change (((A * hermitianGTrunc 6 ((1 : ℂ) • (Aᴴ * A)) * Aᴴ * walsh32H) *ᵥ
    walsh32Psi.ofLp) r).im = 0
  have hAtA := walsh32_sample_AtA hHne hHF2 hcol_eq s
  let cG : ℝ := ∑ j ∈ Finset.range 7,
    (-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ) * (256 : ℝ) ^ j
  have hG6 : hermitianGTrunc 6 ((1 : ℂ) • (Aᴴ * A)) =
      (cG : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hermitianGTrunc_eq, one_smul]
    have hpow : ∀ j : ℕ, (((256 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ j =
        (((256 : ℝ) ^ j : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      intro j; rw [smul_pow, one_pow]; congr 1; push_cast; rfl
    simp only [A, hAtA, hpow, smul_smul, ← Finset.sum_smul]
    congr 1; simp only [cG, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hG6]
  have hpull : (A * ((cG : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * Aᴴ * walsh32H) *ᵥ
      walsh32Psi.ofLp = (cG : ℂ) • ((A * Aᴴ * walsh32H) *ᵥ walsh32Psi.ofLp) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mulVec]
  rw [hpull, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  have hreal_A : ∀ x c, (A x c).im = 0 := fun x c => by
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc; rw [show A x 0 = hermitianSampleA walsh32H hHne s x 0 from rfl,
      walsh32_sample_apply hHne hHF2 hcol_eq s x, Complex.ofReal_im]
  have hreal_v : ∀ x, (walsh32Psi.ofLp x).im = 0 := fun x => by
    simp only [walsh32Psi, Pi.single_apply]; split_ifs <;> simp
  rw [im_mul_conjTranspose_mul_mulVec_zero A walsh32H walsh32Psi.ofLp hreal_A walsh32H_im_zero
    hreal_v r, mul_zero]

private theorem walsh32_approx_re (hHne : walsh32H ≠ 0)
    (hHF2 : frobeniusNormSq walsh32H = 256)
    (hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = ((2 : ℝ)⁻¹ ^ 12) ^ 2)
    (s : Fin 1 → QubitIdx 32) (r : QubitIdx 32) :
    ((hermitianApproxState walsh32H hHne s 6 1 walsh32Psi).ofLp r).re =
      (if r = walsh32E0 then (1 : ℝ) else 0) +
        walsh32CF * ((2 : ℝ)⁻¹ ^ 12) ^ 2 * (-1 : ℝ) ^ bitInnerCount r (s 0) := by
  let a : ℝ := (2 : ℝ)⁻¹ ^ 12
  let A := hermitianSampleA walsh32H hHne s
  have hAtA := walsh32_sample_AtA hHne hHF2 hcol_eq s
  have hF6 : hermitianFTrunc 6 ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) =
      (walsh32CF : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hermitianFTrunc_eq]
    have hX1 : (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (Aᴴ * A) =
        ((256 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp only [A, hAtA, one_pow, Complex.ofReal_one, one_smul]
    have hpow : ∀ j : ℕ, (((256 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ j =
        (((256 : ℝ) ^ j : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      intro j; rw [smul_pow, one_pow]; congr 1; push_cast; rfl
    simp only [hX1, hpow, smul_smul, ← Finset.sum_smul]
    congr 1; simp only [walsh32CF, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hermitianApproxState_eq, ofLp_matMulEuclidean, hermitianZTrunc_eq]
  change (((1 + (Complex.I * (1 : ℂ)) • walsh32H +
      (((1 : ℝ) ^ 2 : ℝ) : ℂ) •
        (A * hermitianFTrunc 6 ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) +
      (Complex.I * (((1 : ℝ) ^ 3 : ℝ) : ℂ)) •
        (A * hermitianGTrunc 6 ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ * walsh32H)) *ᵥ
        walsh32Psi.ofLp) r).re =
      (if r = walsh32E0 then (1 : ℝ) else 0) + walsh32CF * a ^ 2 * (-1 : ℝ) ^ bitInnerCount r (s 0)
  rw [hF6]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.add_re, one_pow, Complex.ofReal_one, one_mul, mul_one]
  have hterm2_re : (Complex.I * (walsh32H *ᵥ walsh32Psi.ofLp) r).re = 0 := by
    have hHim : ((walsh32H *ᵥ walsh32Psi.ofLp) r).im = 0 := by
      simp [walsh32Psi, Matrix.mulVec, dotProduct, walsh32H_im_zero]
    simp [Complex.mul_re, hHim]
  have hterm4_re :
      (Complex.I *
        (((A * hermitianGTrunc 6 ((1 : ℂ) • (Aᴴ * A)) * Aᴴ * walsh32H) *ᵥ
          walsh32Psi.ofLp) r)).re = 0 := by
    have hG0 := walsh32_real_Gterm hHne hHF2 hcol_eq s r
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hG0, neg_zero]
  have hAAe0 : (((A * Aᴴ) *ᵥ walsh32Psi.ofLp) r).re = a ^ 2 * (-1 : ℝ) ^ bitInnerCount r (s 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      walsh32Psi, Pi.single_apply]
    rw [Finset.sum_eq_single walsh32E0]
    · simp only [↓reduceIte, mul_one, Fin.sum_univ_one, A,
        walsh32_sample_apply hHne hHF2 hcol_eq s, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      have h0 : bitInnerCount walsh32E0 (s 0) = 0 := by unfold bitInnerCount; simp [walsh32E0]
      rw [h0]; simp only [a]; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hterm2_re, hterm4_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [hAAe0]
  simp only [walsh32Psi, Pi.single_apply]
  split_ifs <;> simp <;> ring

private theorem norm_sq_ge_of_off_diag_le {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (e0 : ι) (c : ℝ)
    (h : ∀ r : ι, r ≠ e0 → c ≤ ‖v.ofLp r‖ ^ 2) :
    ((Fintype.card ι - 1 : ℕ) : ℝ) * c ≤ ‖v‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hsub : ∑ _r ∈ Finset.univ.erase e0, c ≤ ∑ r : ι, ‖v.ofLp r‖ ^ 2 :=
    (Finset.sum_le_sum fun r hr => h r (Finset.ne_of_mem_erase hr)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => sq_nonneg _))
  rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_univ,
    nsmul_eq_mul] at hsub

private theorem walsh32_sample_err_gt_one (hH : walsh32H.IsHermitian) (hHne : walsh32H ≠ 0)
    (hH_sq : walsh32H * walsh32H =
      ((((2 : ℝ)⁻¹ ^ 12) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ))
    (hHF2 : frobeniusNormSq walsh32H = 256)
    (hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = ((2 : ℝ)⁻¹ ^ 12) ^ 2)
    (s : Fin 1 → QubitIdx 32) :
    1 < ‖hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
      trueState walsh32H 1 walsh32Psi‖ := by
  let a : ℝ := (2 : ℝ)⁻¹ ^ 12
  have hcF_lt : walsh32CF < -1700 := walsh32_cF_lt
  have hsq_gt : 1 < ‖hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
      trueState walsh32H 1 walsh32Psi‖ ^ 2 := by
    have hterm_ge : ∀ r : QubitIdx 32, r ≠ walsh32E0 →
        (walsh32CF * a ^ 2) ^ 2 ≤
          ‖(hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
            trueState walsh32H 1 walsh32Psi).ofLp r‖ ^ 2 := by
      intro r hr_ne
      have hre_r :
          ((hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
            trueState walsh32H 1 walsh32Psi).ofLp r).re =
            walsh32CF * a ^ 2 * (-1 : ℝ) ^ bitInnerCount r (s 0) := by
        change ((hermitianApproxState walsh32H hHne s 6 1 walsh32Psi).ofLp r -
            (trueState walsh32H 1 walsh32Psi).ofLp r).re = _
        rw [Complex.sub_re, walsh32_approx_re hHne hHF2 hcol_eq s r,
          walsh32_true_re hH hH_sq r]
        simp only [hr_ne, ↓reduceIte, zero_add, sub_zero, a]
      have hle1 :
          |((hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
            trueState walsh32H 1 walsh32Psi).ofLp r).re| ≤
            ‖(hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
              trueState walsh32H 1 walsh32Psi).ofLp r‖ :=
        Complex.abs_re_le_norm _
      have habs : |walsh32CF * a ^ 2 * (-1 : ℝ) ^ bitInnerCount r (s 0)| = |walsh32CF * a ^ 2| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rw [hre_r, habs] at hle1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle1 2
      rwa [sq_abs] at hsq
    have hsum_sub := norm_sq_ge_of_off_diag_le
      (hermitianApproxState walsh32H hHne s 6 1 walsh32Psi - trueState walsh32H 1 walsh32Psi)
      walsh32E0 ((walsh32CF * a ^ 2) ^ 2) hterm_ge
    rw [card_qubitIdx] at hsum_sub
    have hnum : (1 : ℝ) < ((2 ^ 32 - 1 : ℕ) : ℝ) * (walsh32CF * a ^ 2) ^ 2 := by
      have hcF2 : (1700 : ℝ) ^ 2 < walsh32CF ^ 2 := by nlinarith only [hcF_lt]
      have ha4 : (walsh32CF * a ^ 2) ^ 2 = walsh32CF ^ 2 * a ^ 4 := by ring
      rw [ha4]
      have h1 : (1700 : ℝ) ^ 2 * a ^ 4 < walsh32CF ^ 2 * a ^ 4 :=
        mul_lt_mul_of_pos_right hcF2 (by positivity)
      have h2 : (1 : ℝ) < ((2 ^ 32 - 1 : ℕ) : ℝ) * ((1700 : ℝ) ^ 2 * a ^ 4) := by
        have h231 : (2 : ℝ) ^ 31 ≤ ((2 ^ 32 - 1 : ℕ) : ℝ) := by
          have hle : 2 ^ 31 ≤ 2 ^ 32 - 1 := by omega
          exact_mod_cast hle
        have h1700 : (2 : ℝ) ^ 20 ≤ (1700 : ℝ) ^ 2 := by norm_num
        have ha4_eq : a ^ 4 = ((2 : ℝ) ^ 48)⁻¹ := by
          simp only [a, ← pow_mul, inv_pow]
        have hprod8 : (2 : ℝ) ^ 31 * ((2 : ℝ) ^ 20 * a ^ 4) = 8 := by
          rw [ha4_eq, show (2 : ℝ) ^ 31 * ((2 : ℝ) ^ 20 * ((2 : ℝ) ^ 48)⁻¹) =
            (2 : ℝ) ^ 3 * ((2 : ℝ) ^ 48 * ((2 : ℝ) ^ 48)⁻¹) by ring]
          rw [mul_inv_cancel₀ (by positivity), mul_one]
          norm_num
        have hge : (2 : ℝ) ^ 31 * ((2 : ℝ) ^ 20 * a ^ 4) ≤
            ((2 ^ 32 - 1 : ℕ) : ℝ) * ((1700 : ℝ) ^ 2 * a ^ 4) := by
          gcongr
        linarith only [hprod8, hge]
      have h3 : ((2 ^ 32 - 1 : ℕ) : ℝ) * ((1700 : ℝ) ^ 2 * a ^ 4) <
          ((2 ^ 32 - 1 : ℕ) : ℝ) * (walsh32CF ^ 2 * a ^ 4) :=
        mul_lt_mul_of_pos_left h1 (by norm_num)
      linarith only [h2, h3]
    linarith only [hnum, hsum_sub]
  nlinarith only [hsq_gt,
    norm_nonneg (hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
      trueState walsh32H 1 walsh32Psi)]

/-- **Counterexample to the literal statement of Theorem 2 (`thm:main`, `main.tex:689-703`)**:
Take `n = 32` (`m = 16`, `2^{32}` basis states), `H = 2^{-12} W_{32}` (nonsingular real symmetric
Walsh–Hadamard Hamiltonian with `‖H‖ = 2^{-12}`, `‖H‖_F^2 = 256`, and uniform positive row-norm
sampling distribution `p(q) = 2^{-32}`), `ψ = e_0` (`‖ψ‖ = 1`), `t = 1`, `ε = 1`, `δ = 1/2`,
`M = 1`, `K = 6`. Both literal Eqs. `eq:Mquation` and `eq:Kquation` hold strictly, yet for
**every** sample `s : Fin 1 → QubitIdx 32`, `‖ψ̂_{K,M}(t) - ψ(t)‖ > 1 = ε`, so the success
probability is `0 < 1 - δ = 1/2`. -/
theorem theorem2_literal_counterexample :
    ∃ (H : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) (hHne : H ≠ 0)
      (ψ : EuclideanSpace ℂ (QubitIdx 32)) (ε δ t : ℝ) (K M : ℕ),
      H.IsHermitian ∧ ‖ψ‖ = 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧ 1 ≤ M ∧
      (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) *
        Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) ≤ (M : ℝ) ∧
      4 * t * Real.sqrt (‖H‖ ^ 2 + ε) + Real.log (4 * (1 + t * ‖H‖) / ε) ≤ (K : ℝ) ∧
      ((iidSamplePMF M (hermitianRowSamplePMF H hHne)).toOuterMeasure
        {s | ‖hermitianApproxState H hHne s K t ψ - trueState H t ψ‖ ≤ ε}).toReal < 1 - δ := by
  let a : ℝ := (2 : ℝ)⁻¹ ^ 12
  have ha_pos : 0 < a := by positivity
  let W := walshHadamard 32 16
  have hW_herm : W.IsHermitian := walshHadamard_isHermitian 32 16
  have hW_sq : W * W = 1 := walshHadamard_mul_self (by norm_num)
  have hH : walsh32H.IsHermitian := by
    have : walsh32H = a • W := by ext i j; simp [walsh32H, W, a, Complex.real_smul]
    rw [this]; exact isHermitian_smul_real hW_herm a
  have hH_sq : walsh32H * walsh32H =
      ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ) := by
    simp only [walsh32H, Matrix.smul_mul, Matrix.mul_smul, show walshHadamard 32 16 *
      walshHadamard 32 16 = 1 from hW_sq, smul_smul, a]
    congr 1; push_cast; ring
  have hH_norm : ‖walsh32H‖ = a := by
    have hsq : ‖walsh32H‖ * ‖walsh32H‖ = a * a := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq, hH_sq]
      have h1 : ‖((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitIdx 32) (QubitIdx 32) ℂ)‖ = a ^ 2 := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.l2_opNorm_diagonal]
        refine le_antisymm ?_ ?_
        · refine (pi_norm_le_iff_of_nonneg (sq_nonneg a)).mpr fun i => ?_
          simp [Complex.norm_real]
        · have hle := norm_le_pi_norm
            (((a ^ 2 : ℝ) : ℂ) • (fun _ : QubitIdx 32 => (1 : ℂ))) (fun _ => false)
          simpa [Complex.norm_real] using hle
      rw [h1, sq]
    nlinarith [norm_nonneg walsh32H, ha_pos]
  have hHne : walsh32H ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hH_norm; linarith
  have hHF2 : frobeniusNormSq walsh32H = 256 := by
    rw [frobeniusNormSq_eq_trace_sq_of_isHermitian hH, hH_sq, Matrix.trace_smul, Matrix.trace_one,
      card_qubitIdx]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.natCast_re, a]
    norm_num
  have hcol_eq : ∀ q : QubitIdx 32, colNormSq walsh32H q = a ^ 2 := by
    intro q
    rw [colNormSq_eq]
    have hentry : ∀ r : QubitIdx 32, ‖walsh32H r q‖ ^ 2 = (a * ((2 : ℝ) ^ 16)⁻¹) ^ 2 := by
      intro r
      simp only [walsh32H, walshHadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, a,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 12),
        abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ 16)⁻¹),
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
    simp only [hentry, Finset.sum_const, Finset.card_univ, card_qubitIdx, nsmul_eq_mul]
    norm_num [a]
  have hψ : ‖walsh32Psi‖ = 1 := by
    have hsq : ‖walsh32Psi‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single walsh32E0]
      · simp [walsh32Psi]
      · intro b _ hb; simp [walsh32Psi, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg walsh32Psi]
  refine ⟨walsh32H, hHne, walsh32Psi, 1, 1 / 2, 1, 6, 1, hH, hψ, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, le_refl 1, ?_, ?_, ?_⟩
  · rw [hH_norm, hHF2]
    have harg : 4 * (256 : ℝ) / (1 / 2 * a ^ 2) = 2 ^ 35 := by norm_num [a]
    rw [harg]
    have hlog35 : Real.log ((2 : ℝ) ^ 35) ≤ 35 := by
      rw [Real.log_pow]
      push_cast
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      nlinarith
    have hcoeff : 256 * (1 : ℝ) ^ 4 * (1 + 1 ^ 2 * a ^ 2) * 256 * a ^ 2 / 1 ^ 2 ≤ 1 / 100 := by
      norm_num [a]
    have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ 35) := Real.log_nonneg (by norm_num)
    push_cast
    have hprod := mul_le_mul hcoeff hlog35 hlog_nn (by norm_num)
    linarith
  · rw [hH_norm]
    have hsqrt : Real.sqrt (a ^ 2 + 1) ≤ 1 + a ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg a]
    have hlog4 : Real.log (4 * (1 + 1 * a) / 1) ≤ 3 / 2 := by
      have he15 : 4 * (1 + 1 * a) / 1 ≤ Real.exp (3 / 2) := by
        have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : (4 * (1 + 1 * a) / 1) ^ 2 ≤ Real.exp 3 := by
          have he3 : (27 / 10 : ℝ) ^ 3 < Real.exp 3 := by
            calc
              (27 / 10 : ℝ) ^ 3 = (27 / 10) * (27 / 10) * (27 / 10) := by ring
              _ < Real.exp 1 * Real.exp 1 * Real.exp 1 := by
                have h2 : (27 / 10 : ℝ) * (27 / 10) < Real.exp 1 * Real.exp 1 :=
                  mul_lt_mul he1 he1.le (by norm_num) (Real.exp_pos 1).le
                exact mul_lt_mul h2 he1.le (by norm_num) (by positivity)
              _ = Real.exp 3 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
          have hnum : (4 * (1 + 1 * a) / 1) ^ 2 ≤ (27 / 10 : ℝ) ^ 3 := by norm_num [a]
          linarith
        have hexp_sq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
          rw [sq, ← Real.exp_add]; norm_num
        exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp (hexp_sq.symm ▸ hsq)
      calc
        Real.log (4 * (1 + 1 * a) / 1) ≤ Real.log (Real.exp (3 / 2)) :=
          Real.log_le_log (by positivity) he15
        _ = 3 / 2 := Real.log_exp _
    push_cast
    have ha2 : a ^ 2 ≤ 1 / 100 := by norm_num [a]
    have h4sqrt : 4 * (1 : ℝ) * Real.sqrt (a ^ 2 + 1) ≤ 4 * (1 + a ^ 2) := by
      calc
        4 * (1 : ℝ) * Real.sqrt (a ^ 2 + 1) = 4 * Real.sqrt (a ^ 2 + 1) := by ring
        _ ≤ 4 * (1 + a ^ 2) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    calc
      4 * (1 : ℝ) * Real.sqrt (a ^ 2 + 1) + Real.log (4 * (1 + 1 * a) / 1)
          ≤ 4 * (1 + a ^ 2) + 3 / 2 := add_le_add h4sqrt hlog4
      _ ≤ 4 * (1 + 1 / 100) + 3 / 2 := by linarith only [ha2]
      _ ≤ 6 := by norm_num
  · have hemp : {s : Fin 1 → QubitIdx 32 |
        ‖hermitianApproxState walsh32H hHne s 6 1 walsh32Psi -
          trueState walsh32H 1 walsh32Psi‖ ≤ 1} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact walsh32_sample_err_gt_one hH hHne hH_sq hHF2 hcol_eq s
    have h0 : (iidSamplePMF 1 (hermitianRowSamplePMF walsh32H hHne)).toOuterMeasure ∅ = 0 :=
      MeasureTheory.OuterMeasure.empty _
    rw [hemp, h0, ENNReal.toReal_zero]
    norm_num

end TheoremTwoCounterexample

/-! ### Trace shift minimization (Corollary 1 `co:maininformal`, Eq. `eq:new_bound`) -/

section TraceShiftAndComplexity

/-- **Logarithmic dimension bound (`main.tex`, line 715)**:
for any nonzero matrix `H` on `n` qubits (`2^n` basis states),
`log(‖H‖_F^2 / ‖H‖^2) ≤ n`. -/
theorem log_frobeniusNormSq_div_opNorm_sq_le {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hHne : H ≠ 0) :
    Real.log (frobeniusNormSq H / ‖H‖ ^ 2) ≤ (n : ℝ) := by
  have hnorm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hHne
  have hHF2_pos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hHne
  have hle : frobeniusNormSq H / ‖H‖ ^ 2 ≤ (2 : ℝ) ^ n := by
    rw [div_le_iff₀ (sq_pos_of_pos hnorm_pos)]
    have h := frobeniusNormSq_le_card_mul_opNorm_sq H
    rw [card_qubitIdx] at h
    simpa using h
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc
    Real.log (frobeniusNormSq H / ‖H‖ ^ 2) ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log (by positivity) hle
    _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

/-- **Phase-shift identity (`main.tex`, Section 5, line 719)**:
shifting `H` by a real multiple `α • 1` only multiplies `exp(i H t) ψ` by the global phase
`exp(i α t)`. -/
theorem trace_shift_phase_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (α t : ℝ) (ψ : EuclideanSpace ℂ ι) :
    trueState H t ψ =
      Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) •
        trueState (H - (α : ℂ) • (1 : Matrix ι ι ℂ)) t ψ := by
  rw [trueState_eq, trueState_eq, trueEvolutionOp_eq, trueEvolutionOp_eq]
  have hdecomp : (Complex.I * (t : ℂ)) • H =
      (Complex.I * ((α * t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) +
        (Complex.I * (t : ℂ)) • (H - (α : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [smul_sub, smul_smul]
    have : Complex.I * (t : ℂ) * (α : ℂ) = Complex.I * ((α * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]; abel
  have hcomm : Commute ((Complex.I * ((α * t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ))
      ((Complex.I * (t : ℂ)) • (H - (α : ℂ) • (1 : Matrix ι ι ℂ))) := by
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    exact smul_comm _ _ _
  have hexp_one : NormedSpace.exp ((Complex.I * ((α * t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ)) =
      Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]
    · simp [Matrix.diagonal, h]
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, hexp_one, Matrix.smul_mul, Matrix.one_mul,
    matMulEuclidean_smul]

/-- **Frobenius-norm variance identity & optimal trace shift (`main.tex`, lines 721–727,
Eq. `eq:new_bound`)**:
For any Hermitian `H` on `n` qubits (`N = 2^n`) and any `α : ℝ`,
`‖H - α I‖_F^2 = (‖H‖_F^2 - Tr(H)^2 / 2^n) + 2^n (α - Tr(H) / 2^n)^2`,
uniquely minimized at `α = Tr(H) / 2^n` with minimum value `‖H‖_F^2 - Tr(H)^2 / 2^n`. -/
theorem frobeniusNormSq_sub_smul_one_eq {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : H.IsHermitian) (α : ℝ) :
    frobeniusNormSq (H - (α : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)) =
      (frobeniusNormSq H - H.trace.re ^ 2 / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ n * (α - H.trace.re / (2 : ℝ) ^ n) ^ 2 := by
  have hsub_herm : (H - (α : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)).IsHermitian := by
    have : (α : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = α • 1 := by
      ext i j; simp [Complex.real_smul]
    rw [this]; exact hH.sub (isHermitian_smul_real Matrix.isHermitian_one α)
  rw [frobeniusNormSq_eq_trace_sq_of_isHermitian hsub_herm,
    frobeniusNormSq_eq_trace_sq_of_isHermitian hH]
  have hmul : (H - (α : ℂ) • 1) * (H - (α : ℂ) • 1) =
      H * H - ((2 * α : ℝ) : ℂ) • H + ((α ^ 2 : ℝ) : ℂ) • 1 := by
    ext i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, card_qubitIdx]
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  ring

/-- Global optimality of the trace shift `α = Tr(H) / 2^n` for minimizing `‖H - α I‖_F^2`. -/
theorem frobeniusNormSq_sub_optShift_le {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : H.IsHermitian) (α : ℝ) :
    frobeniusNormSq (H - ((H.trace.re / (2 : ℝ) ^ n : ℝ) : ℂ) • 1) ≤
      frobeniusNormSq (H - (α : ℂ) • 1) := by
  rw [frobeniusNormSq_sub_smul_one_eq hH, frobeniusNormSq_sub_smul_one_eq hH]
  have hnn : 0 ≤ (2 : ℝ) ^ n * (α - H.trace.re / (2 : ℝ) ^ n) ^ 2 := by positivity
  linarith [show (H.trace.re / (2 : ℝ) ^ n - H.trace.re / (2 : ℝ) ^ n) ^ 2 = 0 by ring]

/-- **Corollary 1 (`co:maininformal`, `main.tex:206-210`, lines 719–728)**:
Shifting a Hermitian Hamiltonian `H` on `n` qubits by `α = Tr(H) / 2^n` yields a traceless
Hamiltonian `H̃ = H - α I` with `‖H̃‖_F^2 = ‖H‖_F^2 - Tr(H)^2 / 2^n`. Multiplying the
approximate evolved state of `H̃` by the global phase `exp(i α t)` approximates `exp(i H t) ψ`
within error `ε` with probability at least `1 - δ`, under the sample budget governed by
`‖H̃‖_F^2 = ‖H‖_F^2 - Tr(H)^2 / 2^n`. -/
theorem corollary_trace_shifted_simulation {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : H.IsHermitian)
    (hHtilde_ne : H - ((H.trace.re / (2 : ℝ) ^ n : ℝ) : ℂ) • 1 ≠ 0)
    {ψ : EuclideanSpace ℂ (QubitIdx n)} (hψ : ‖ψ‖ = 1)
    {ε δ t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    {K M : ℕ}
    (hM : let α := H.trace.re / (2 : ℝ) ^ n
      let Htilde := H - (α : ℂ) • 1
      let F2 := frobeniusNormSq H - H.trace.re ^ 2 / (2 : ℝ) ^ n
      max (256 * t ^ 4 * (1 + t ^ 2 * ‖Htilde‖ ^ 2) * F2 * ‖Htilde‖ ^ 2 / ε ^ 2)
        (4 * t ^ 2 * (1 + t * ‖Htilde‖) * F2 / ε) *
        Real.log (4 * F2 / (δ * ‖Htilde‖ ^ 2)) ≤ (M : ℝ))
    (hK : let α := H.trace.re / (2 : ℝ) ^ n
      let Htilde := H - (α : ℂ) • 1
      4 * t * Real.sqrt (‖Htilde‖ ^ 2 + ε) + Real.log (4 * (1 + t * ‖Htilde‖) / ε) ≤ (K : ℝ)) :
    let α := H.trace.re / (2 : ℝ) ^ n
    let Htilde := H - (α : ℂ) • 1
    1 - δ ≤ ((iidSamplePMF M (hermitianRowSamplePMF Htilde hHtilde_ne)).toOuterMeasure
      {s | ‖Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) •
              hermitianApproxState Htilde hHtilde_ne s K t ψ -
            trueState H t ψ‖ ≤ ε}).toReal := by
  let α := H.trace.re / (2 : ℝ) ^ n
  let Htilde : Matrix (QubitIdx n) (QubitIdx n) ℂ := H - (α : ℂ) • 1
  have hHtilde_herm : Htilde.IsHermitian := by
    have : (α : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = α • 1 := by
      ext i j; simp [Complex.real_smul]
    simpa [Htilde, this] using hH.sub (isHermitian_smul_real Matrix.isHermitian_one α)
  have hF2_eq : frobeniusNormSq Htilde = frobeniusNormSq H - H.trace.re ^ 2 / (2 : ℝ) ^ n := by
    simpa [Htilde, α] using frobeniusNormSq_sub_smul_one_eq hH α
  have hM' :
      max (256 * t ^ 4 * (1 + t ^ 2 * ‖Htilde‖ ^ 2) * frobeniusNormSq Htilde * ‖Htilde‖ ^ 2 /
          ε ^ 2)
        (4 * t ^ 2 * (1 + t * ‖Htilde‖) * frobeniusNormSq Htilde / ε) *
        Real.log (4 * frobeniusNormSq Htilde / (δ * ‖Htilde‖ ^ 2)) ≤ (M : ℝ) := by
    rw [hF2_eq]
    exact hM
  have hthm := theorem_main_hermitian_repaired hHtilde_herm hHtilde_ne hψ hε0 hε1 hδ0 hδ1 ht hM' hK
  have hset : {s : Fin M → QubitIdx n |
      ‖Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) •
          hermitianApproxState Htilde hHtilde_ne s K t ψ -
        trueState H t ψ‖ ≤ ε} =
      {s : Fin M → QubitIdx n |
        ‖hermitianApproxState Htilde hHtilde_ne s K t ψ - trueState Htilde t ψ‖ ≤ ε} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    rw [trace_shift_phase_eq H α t ψ, ← smul_sub, norm_smul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  change 1 - δ ≤ ((iidSamplePMF M (hermitianRowSamplePMF Htilde hHtilde_ne)).toOuterMeasure
    {s | ‖Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) •
            hermitianApproxState Htilde hHtilde_ne s K t ψ -
          trueState H t ψ‖ ≤ ε}).toReal
  rw [hset]
  exact hthm

/-- General Hermitian time cost expression `s*q + M * min s q + M^2 * (s + K)`
(`main.tex`, Eq. `eq:Timquation`). -/
def hermitianTimeCost (s q K M : ℕ) : ℕ :=
  s * q + M * min s q + M ^ 2 * (s + K)

/-- General Hermitian memory cost expression `s*q + M^2` (`main.tex`, Eq. `eq:Spquation`). -/
def hermitianSpaceCost (s q M : ℕ) : ℕ :=
  s * q + M ^ 2

/-- Algebraic space-scaling bound matching Eq. 711 (`main.tex`, line 711):
if `M ≤ C * (t^4 * normHF2 * normH^3 / ε^2) * L`, then
`s*q + M^2 ≤ s*q + C^2 * (t^8 * normHF2^2 * normH^6 / ε^4) * L^2`. -/
theorem hermitianSpaceCost_le {s q M : ℕ} {C t normHF2 normH ε L : ℝ}
    (hM : (M : ℝ) ≤ C * (t ^ 4 * normHF2 * normH ^ 3 / ε ^ 2) * L) :
    (hermitianSpaceCost s q M : ℝ) ≤
      (s * q : ℝ) + C ^ 2 * (t ^ 8 * normHF2 ^ 2 * normH ^ 6 / ε ^ 4) * L ^ 2 := by
  unfold hermitianSpaceCost
  push_cast
  have hsq : (M : ℝ) ^ 2 ≤ (C * (t ^ 4 * normHF2 * normH ^ 3 / ε ^ 2) * L) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2
  calc
    (s : ℝ) * (q : ℝ) + (M : ℝ) ^ 2
        ≤ (s : ℝ) * (q : ℝ) + (C * (t ^ 4 * normHF2 * normH ^ 3 / ε ^ 2) * L) ^ 2 := by linarith
    _ = (s : ℝ) * (q : ℝ) + C ^ 2 * (t ^ 8 * normHF2 ^ 2 * normH ^ 6 / ε ^ 4) * L ^ 2 := by ring

end TraceShiftAndComplexity

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate non-diagonal `2 × 2` PSD density matrix `ρ = [[3/4, 1/4], [1/4, 1/4]]`
jointly satisfying all hypotheses of Theorem 1 (`theorem_main_psd`), Theorem 3
(`theorem_sample_based_hamiltonian_simulation`), and Lemma 3 (`1 ≤ Tr(ρ)`). -/
noncomputable def witnessDensityMatrix : Matrix (QubitIdx 1) (QubitIdx 1) ℂ :=
  Matrix.of fun i j =>
    match i 0, j 0 with
    | false, false => (3 / 4 : ℂ)
    | false, true => (1 / 4 : ℂ)
    | true, false => (1 / 4 : ℂ)
    | true, true => (1 / 4 : ℂ)

/-- `witnessDensityMatrix` is a valid quantum density matrix (`ρ ≥ 0` and `Tr(ρ) = 1`). -/
theorem witnessDensityMatrix_isDensityMatrix :
    Cslib.Quantum.IsDensityMatrix witnessDensityMatrix := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (QubitIdx 1) (Fin 2) ℂ := Matrix.of fun i k =>
      match i 0, k with
      | false, ⟨0, _⟩ => ((Real.sqrt (1 / 2) : ℝ) : ℂ)
      | true, ⟨0, _⟩ => 0
      | _, ⟨1, _⟩ => (1 / 2 : ℂ)
    have hEq : witnessDensityMatrix = A * Aᴴ := by
      ext i j
      simp only [witnessDensityMatrix, A, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fin.sum_univ_two]
      cases hi : i 0 <;> cases hj : j 0
      · simp only [Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      · simp only [Complex.star_def, map_div₀, map_one, map_ofNat]; norm_num
      · simp only [Complex.star_def, map_div₀, map_one, map_ofNat]; norm_num
      · simp only [Complex.star_def, map_div₀, map_one, map_ofNat]; norm_num
    rw [hEq]
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  · simp only [Matrix.trace, Matrix.diag, witnessDensityMatrix, Matrix.of_apply]
    have hsum : ∑ x : QubitIdx 1, (match x 0, x 0 with
        | false, false => (3 / 4 : ℂ)
        | false, true => 1 / 4
        | true, false => 1 / 4
        | true, true => 1 / 4) =
        (3 / 4 : ℂ) + (1 / 4 : ℂ) := by
      let e : Bool ≃ QubitIdx 1 :=
        { toFun := fun b _ => b
          invFun := fun x => x 0
          left_inv := fun _ => rfl
          right_inv := fun x => funext fun i => by rw [Subsingleton.elim i 0] }
      rw [← Equiv.sum_comp e]
      simp [e]; ring
    rw [hsum]
    norm_num

/-- Non-degenerate joint-hypothesis witness for Theorems 1 and 3 on the non-diagonal density matrix
`witnessDensityMatrix` and unit superposition state `ψ = (1/√2, 1/√2)`. -/
theorem witness_psd_and_density_simulation :
    ∃ (ρ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ)
      (ψ : EuclideanSpace ℂ (QubitIdx 1)) (ε δ t : ℝ) (K M : ℕ),
      Cslib.Quantum.IsDensityMatrix ρ ∧
      ρ (fun _ => false) (fun _ => true) ≠ 0 ∧
      ‖ψ‖ = 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧
      Real.exp 1 * t + Real.log (2 / ε) ≤ (K : ℝ) ∧
      max 405 ((72 * t / ε) * Real.log (36 * t / (ε * δ))) ≤ (M : ℝ) := by
  let ψ : EuclideanSpace ℂ (QubitIdx 1) :=
    WithLp.toLp 2 fun _ => ((Real.sqrt (1 / 2) : ℝ) : ℂ)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ψ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.sum_const, Finset.card_univ,
        card_qubitIdx, nsmul_eq_mul]
      norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨witnessDensityMatrix, ψ, 1, 1, 1, 10, 1000, witnessDensityMatrix_isDensityMatrix,
    by simp [witnessDensityMatrix], hψ, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    push_cast; linarith
  · rw [max_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hlog36 : Real.log 36 ≤ 4 := by
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4 : (36 : ℝ) ≤ Real.exp 4 := by
        have he2 : (25 / 4 : ℝ) < Real.exp 2 := by
          calc
            (25 / 4 : ℝ) = (5 / 2) * (5 / 2) := by norm_num
            _ < Real.exp 1 * Real.exp 1 := mul_lt_mul he1 he1.le (by norm_num) (Real.exp_pos 1).le
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have : (36 : ℝ) < Real.exp 2 * Real.exp 2 := by nlinarith
        rw [← Real.exp_add] at this; norm_num at this; exact this.le
      calc
        Real.log 36 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) he4
        _ = 4 := Real.log_exp 4
    push_cast; nlinarith

/-- Non-degenerate non-PSD indefinite Hermitian witness (`Pauli-X` matrix on 1 qubit: eigenvalues
`+1` and `-1`) jointly satisfying all hypotheses of `theorem_main_hermitian_of_scale` and
`theorem_main_hermitian_repaired`. -/
theorem witness_hermitian_indefinite_simulation :
    ∃ (H : Matrix (QubitIdx 1) (QubitIdx 1) ℂ)
      (ψ : EuclideanSpace ℂ (QubitIdx 1)) (ε δ t : ℝ) (K M : ℕ),
      H.IsHermitian ∧ H ≠ 0 ∧ ¬ H.PosSemidef ∧
      ‖ψ‖ = 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧
      ε / 32 ≤ t ^ 2 * ‖H‖ ^ 2 * (1 + t * ‖H‖) ∧
      (256 * t ^ 4 * (1 + t ^ 2 * ‖H‖ ^ 2) * frobeniusNormSq H * ‖H‖ ^ 2 / ε ^ 2) *
        Real.log (4 * frobeniusNormSq H / (δ * ‖H‖ ^ 2)) ≤ (M : ℝ) ∧
      4 * t * Real.sqrt (‖H‖ ^ 2 + ε) + Real.log (4 * (1 + t * ‖H‖) / ε) ≤ (K : ℝ) := by
  let H : Matrix (QubitIdx 1) (QubitIdx 1) ℂ :=
    Matrix.of fun i j => if i = j then 0 else 1
  have hH : H.IsHermitian := by
    ext i j; simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hH_sq : H * H = 1 := by
    ext i j
    simp only [H, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    let e : Bool ≃ QubitIdx 1 :=
      { toFun := fun b _ => b
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun k => by rw [Subsingleton.elim k 0] }
    rw [← Equiv.sum_comp e]
    cases hi : i 0 <;> cases hj : j 0 <;>
      have hne : e false ≠ e true := by intro h; exact Bool.false_ne_true (congrFun h 0)
    all_goals
      have hi_eq : i = e (i 0) := funext fun k => by simp [e, Subsingleton.elim k 0]
      have hj_eq : j = e (j 0) := funext fun k => by simp [e, Subsingleton.elim k 0]
      rw [hi_eq, hj_eq, hi, hj]
      simp [hne, hne.symm]
  have hH_norm : ‖H‖ = 1 := by
    have hsq : ‖H‖ * ‖H‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq, hH_sq]
      refine le_antisymm Matrix.l2_opNorm_one_le ?_
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    nlinarith [norm_nonneg H]
  have hHne : H ≠ 0 := by intro h0; rw [h0, norm_zero] at hH_norm; norm_num at hH_norm
  have hNotPsd : ¬ H.PosSemidef := by
    intro hpsd
    let v : QubitIdx 1 → ℂ := fun i => if i 0 then 1 else -1
    have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    let e : Bool ≃ QubitIdx 1 :=
      { toFun := fun b _ => b
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun k => by rw [Subsingleton.elim k 0] }
    have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
      intro h; exact Bool.false_ne_true (congrFun h 0).symm
    have hval : (star v ⬝ᵥ (H *ᵥ v)).re = -2 := by
      simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_bool]
      simp only [← Equiv.sum_comp e, Fintype.sum_bool, v, e]
      simp [htf, htf.symm]
      norm_num
    linarith
  have hHF2 : frobeniusNormSq H = 2 := by
    rw [frobeniusNormSq_eq_trace_sq_of_isHermitian hH, hH_sq, Matrix.trace_one, card_qubitIdx]
    norm_num
  let ψ : EuclideanSpace ℂ (QubitIdx 1) := WithLp.toLp 2 (Pi.single (fun _ => false) 1)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [ψ]
      · intro b _ hb; simp [ψ, Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg ψ]
  refine ⟨H, ψ, 1, 1, 1, 10, 4000, hH, hHne, hNotPsd, hψ, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hH_norm]; norm_num
  · rw [hH_norm, hHF2]
    have hlog8 : Real.log 8 ≤ 3 := by
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc
          (8 : ℝ) = 2 * 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by
            have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
            nlinarith [Real.exp_pos 1]
          _ = Real.exp 3 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc
        Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) he3
        _ = 3 := Real.log_exp 3
    push_cast; norm_num; linarith
  · rw [hH_norm]
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hlog8 : Real.log 8 ≤ 3 := by
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc
          (8 : ℝ) = 2 * 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_pos 1]
          _ = Real.exp 3 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc
        Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) he3
        _ = 3 := Real.log_exp 3
    push_cast; norm_num; linarith

end NonVacuityWitnesses

end Papers.arxiv_1804_02484
