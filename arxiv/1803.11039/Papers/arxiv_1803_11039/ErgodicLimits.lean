module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_11039.EstimatorStability
public import Papers.arxiv_1803_11039.SamplePathRegularity

public import Papers.arxiv_1803_11039.StationaryErgodicLimits
import PaperLib.Probability.Moments.Isserlis
import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Ergodic Limits of the fOU Gram Matrix and Limiting Covariance Identities

This module formalizes Proposition 4.3 and the accompanying limiting matrix
identities from Section 4.2.2 of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and
Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`,
`fOU_ActaMS.tex:1399–1437`), completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **$L^2$ kernel integrability and Gaussian fourth-moment identities (`0 < H ≤ 1 / 2`)**:
   square-integrability of `fouStationaryCov H σ lam` on `(0, ∞)` (combining the $O(t^{2H - 2})$
   tail for $H < 1 / 2$ with exponential decay at $H = 1 / 2$), the centered bivariate Gaussian
   fourth-moment identity via Isserlis–Wick (`integral_sq_mul_sq_of_centered_gaussian`), and mutual
   coordinate independence of `fouStationary1DCont`.
2. **$O(1 / t)$ mean-square ergodic rates**: $L^2(P)$ time-average variance bounds for diagonal and
   off-diagonal empirical Gram entries of stationary diagonal fOU processes.
3. **Almost-sure convergence via $t_n = n^2$ Borel–Cantelli and monotonicity sandwich**:
   passing from $t_n = n^2$ to continuous time $t \to \infty$ for diagonal and off-diagonal entries
   of `fouGramMatrix` on `fouStationaryCont`.
4. **General drift `Γ.PosDef` and arbitrary initial value `x₀`**:
   sub-polynomial pathwise growth transfer from `fouStationaryCont` to `fouProcess` and orthogonal
   diagonalization yielding `tendsto_inv_smul_fouGramMatrix_fouProcess` and its `x₀ = 0`
   specialization `tendsto_inv_smul_fouGramMatrix_fouProcess_zero`.
5. **Proof identities (`fOU_ActaMS.tex:1426–1436`)**: `fouLimitingGram_eq_integral_rpow` and
   `fouLimitingGram_eq_expectation_stationary_zero` ($\mathbb{E}(\overline{X}_0 \otimes
   \overline{X}_0) = C_1(H)$).

## Source correspondence

* `arXiv:1803.11039v3`, Section 4.2.2 (`fOU_ActaMS.tex:1399–1437`):
  * Proposition 4.3: `tendsto_inv_smul_fouGramMatrix_fouProcess`,
    `tendsto_inv_smul_fouGramMatrix_fouProcess_zero`,
    `tendsto_inv_smul_fouGramMatrix_fouStationaryCont`.
  * Proof identities (`fOU_ActaMS.tex:1426–1436`): `mul_integral_rpow_exp_eq`,
    `fouLimitingGram_eq_integral_rpow`, `fouLimitingGram_eq_expectation_stationary_zero`.

## Formalization notes

* Factor-of-2 cancellation in the proof of Proposition 4.3 (`fOU_ActaMS.tex:1430,1435` of
  `arXiv:1803.11039v3`): line 1430 drops a factor of `1 / 2` in writing
  $\mathbb{E}(\overline{X}_0 \otimes \overline{X}_0) = \sigma^2 \Gamma \int_0^\infty
  x^{2H} e^{-\Gamma x}\,\mathrm{d}x$ (the double integral on line 1429 actually equals
  $\tfrac{1}{2} \sigma^2 \Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x$), and line 1435
  drops the compensating factor of `2` in integrating by parts, writing $\Gamma \int_0^\infty x^{2H}
  e^{-\Gamma x}\,\mathrm{d}x = H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$ rather than
  $2 H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$. Because the two omissions cancel,
  Proposition 4.3 itself ($C_1(H) = \mathbb{E}(\overline{X}_0 \otimes \overline{X}_0)$) is sound.
  `fouLimitingGram_eq_integral_rpow` and `mul_integral_rpow_exp_eq` prove the sharp repaired
  identities, and `not_fouLimitingGram_eq_unscaled_integral_rpow` provides a concrete counterexample
  to the unscaled line-1430 identity at $d = 1$, $H = 1/2$, $\sigma = 1$, $\Gamma = 1$.
-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. L^2 Kernel Integrability, Gaussian 4th-Moment Identity, and Independence -/
section StationaryAlmostSure

private lemma exp_smul_diagonal_entry {d : ℕ} (lam : Fin d → ℝ) (r : ℝ) :
    NormedSpace.exp (r • Matrix.diagonal lam) = Matrix.diagonal (fun i ↦ Real.exp (r * lam i)) := by
  have hd : r • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ r * lam i) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite]
  rw [hd, Matrix.exp_diagonal]
  simp [Pi.exp_def, Real.exp_eq_exp_ℝ]

section OperatorIntegrals

open scoped Matrix.Norms.Operator

private noncomputable local instance instLinftyOpENormedAddCommMonoid {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.linftyOpNormedAddCommGroup

private noncomputable local instance (priority := low) instMatrixOperatorContinuousENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instLinftyOpENormedAddCommMonoid (d := d)).toContinuousENorm

private noncomputable local instance instMatrixPseudoMetrizableSpace' {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

private noncomputable def matEntryCLM {d : ℕ} (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma integrableOn_rpow_exp_neg_mul_Ioi {q c : ℝ} (hq : -1 < q) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * Real.exp (-(c * s))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1) hc).congr_fun
    (fun s _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi

private lemma diagonal_eq_sum_single' {d : ℕ} (c : Fin d → ℝ) :
    Matrix.diagonal c = ∑ k : Fin d, c k • Matrix.single k k (1 : ℝ) := by
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hij
  · subst hij; simp
  · exact (Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hij).symm

private lemma rpow_smul_exp_eq_spectral_sum' {d : ℕ} {Γ U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1)
    (hdiag : U * Γ * Uᵀ = Matrix.diagonal lam) (q s : ℝ) :
    s ^ q • NormedSpace.exp (-s • Γ) =
      ∑ k : Fin d, (s ^ q * Real.exp (-(lam k * s))) • (Uᵀ * Matrix.single k k 1 * U) := by
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ := ⟨Uᵀ, U, hUt, hU⟩
  have hΓ_eq : Γ = Uᵀ * Matrix.diagonal lam * U := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt, Matrix.one_mul,
      Matrix.mul_assoc, hUt, Matrix.mul_one]
  have hd : -s • Matrix.diagonal lam = Matrix.diagonal (fun k ↦ -(lam k * s)) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite, mul_comm]
  have hexp : NormedSpace.exp (-s • Γ) =
      Uᵀ * Matrix.diagonal (fun k ↦ Real.exp (-(lam k * s))) * U := by
    have hc := Matrix.exp_units_conj u (-s • Matrix.diagonal lam)
    change NormedSpace.exp (Uᵀ * (-s • Matrix.diagonal lam) * U) =
      Uᵀ * NormedSpace.exp (-s • Matrix.diagonal lam) * U at hc
    rwa [Matrix.mul_smul, Matrix.smul_mul, ← hΓ_eq, hd, Matrix.exp_diagonal,
      show NormedSpace.exp (fun k ↦ -(lam k * s)) = fun k ↦ Real.exp (-(lam k * s)) from
        funext fun k ↦ by simp [Real.exp_eq_exp_ℝ]] at hc
  have hsmul_mat : s ^ q • (Uᵀ * Matrix.diagonal (fun k ↦ Real.exp (-(lam k * s))) * U) =
      Uᵀ * Matrix.diagonal (fun k ↦ s ^ q * Real.exp (-(lam k * s))) * U := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
    simp [Matrix.diagonal_apply, mul_ite]
  rw [hexp, hsmul_mat, diagonal_eq_sum_single', Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma fouLimitingGram_eq_orthogonal_diagonal {d : ℕ} {H : ℝ} (hH : 0 < H) (σ : ℝ)
    {Γ U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1) (hdiag : U * Γ * Uᵀ = Matrix.diagonal lam)
    (hlam : ∀ i, 0 < lam i) :
    fouLimitingGram H σ Γ =
      Uᵀ * Matrix.diagonal (fun k ↦ fouStationaryCov H σ (lam k) 0) * U := by
  change (σ ^ 2 * H) • ∫ s in Ioi (0 : ℝ), s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ) = _
  rw [funext (rpow_smul_exp_eq_spectral_sum' hU hUt hdiag (2 * H - 1)),
    integral_finsetSum Finset.univ fun k _ ↦
      (integrableOn_rpow_exp_neg_mul_Ioi (by linarith) (hlam k)).smul_const _,
    Finset.smul_sum, diagonal_eq_sum_single', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_const, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [show (fun s : ℝ ↦ s ^ (2 * H - 1) * Real.exp (-(lam k * s))) =
      fun s : ℝ ↦ s ^ ((2 * H) - 1) * Real.exp (-(lam k * s)) by rfl,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (hlam k),
    fouStationaryCov_zero_eq_Gamma_two_mul hH σ (hlam k),
    show (-2 : ℝ) * H = -(2 * H) by ring, one_div, Real.inv_rpow (hlam k).le,
    Real.rpow_neg (hlam k).le]
  ring

private lemma fouLimitingGram_diagonal_eq {d : ℕ} {H : ℝ} (hH : 0 < H) (σ : ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    fouLimitingGram H σ (Matrix.diagonal lam) =
      Matrix.diagonal (fun i ↦ fouStationaryCov H σ (lam i) 0) := by
  simpa using fouLimitingGram_eq_orthogonal_diagonal hH σ (U := 1)
    (by simp) (by simp) (by simp) hlam

private lemma fouLimitingGram_orthogonal_conj {d : ℕ} {H : ℝ} (hH : 0 < H) (σ : ℝ)
    {Γ U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1) (hdiag : U * Γ * Uᵀ = Matrix.diagonal lam)
    (hlam : ∀ i, 0 < lam i) :
    Uᵀ * fouLimitingGram H σ (Matrix.diagonal lam) * U = fouLimitingGram H σ Γ := by
  rw [fouLimitingGram_diagonal_eq hH σ hlam,
    fouLimitingGram_eq_orthogonal_diagonal hH σ hU hUt hdiag hlam]

/-- **Sharp integration-by-parts identity** (correcting `fOU_ActaMS.tex:1435` of
`arXiv:1803.11039v3`):
$$\Gamma \int_0^\infty x^{2H} e^{-x \Gamma}\,\mathrm{d}x =
  2 H \int_0^\infty x^{2H - 1} e^{-x \Gamma}\,\mathrm{d}x.$$ -/
theorem mul_integral_rpow_exp_eq {d : ℕ} {H : ℝ} (hH : 0 < H)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    Γ * ∫ x in Ioi (0 : ℝ), x ^ (2 * H) • NormedSpace.exp (-x • Γ) =
      (2 * H) • ∫ x in Ioi (0 : ℝ), x ^ (2 * H - 1) • NormedSpace.exp (-x • Γ) := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  have hΓ_eq : Γ = Uᵀ * Matrix.diagonal lam * U := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt, Matrix.one_mul,
      Matrix.mul_assoc, hUt, Matrix.mul_one]
  have hint_eval (q : ℝ) (hq : -1 < q) :
      ∫ x in Ioi (0 : ℝ), x ^ q • NormedSpace.exp (-x • Γ) =
        ∑ k : Fin d, ((1 / lam k) ^ (q + 1) * Real.Gamma (q + 1)) •
          (Uᵀ * Matrix.single k k 1 * U) := by
    rw [funext (rpow_smul_exp_eq_spectral_sum' hU hUt hdiag q),
      integral_finsetSum Finset.univ fun k _ ↦
        (integrableOn_rpow_exp_neg_mul_Ioi hq (hlam k)).smul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const]
    congr 1
    simpa [add_sub_cancel_right] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (r := lam k) (by linarith) (hlam k)
  have hmul_proj (k : Fin d) :
      Γ * (Uᵀ * Matrix.single k k 1 * U) = lam k • (Uᵀ * Matrix.single k k 1 * U) := by
    calc Γ * (Uᵀ * Matrix.single k k 1 * U)
        = Uᵀ * (Matrix.diagonal lam * (U * Uᵀ) * Matrix.single k k 1) * U := by
          rw [hΓ_eq]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (Matrix.diagonal lam * Matrix.single k k 1) * U := by
          rw [hU, Matrix.mul_one]
      _ = lam k • (Uᵀ * Matrix.single k k 1 * U) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j
          simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          split_ifs with h
          · rw [h.1]
          · ring
  rw [hint_eval (2 * H) (by linarith), hint_eval (2 * H - 1) (by linarith),
    Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, hmul_proj k, smul_smul, smul_smul]
  congr 1
  have hlam_inv : 0 < 1 / lam k := one_div_pos.mpr (hlam k)
  rw [Real.rpow_add hlam_inv (2 * H) 1, Real.rpow_one, Real.Gamma_add_one (by positivity),
    show 2 * H - 1 + 1 = 2 * H by ring]
  field_simp [(hlam k).ne']

/-- **Sharp representation of `C_1(H)` via `x^{2H} e^{-x Γ}`** (repairing the missing factor of
`1 / 2` in `fOU_ActaMS.tex:1430` of `arXiv:1803.11039v3`):
$$C_1(H) = \frac{1}{2}\sigma^2 \Gamma \int_0^\infty x^{2H} e^{-x \Gamma}\,\mathrm{d}x.$$ -/
theorem fouLimitingGram_eq_integral_rpow {d : ℕ} {H : ℝ} (hH : 0 < H) (σ : ℝ)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    fouLimitingGram H σ Γ =
      ((1 / 2 : ℝ) * σ ^ 2) • (Γ * ∫ x in Ioi (0 : ℝ), x ^ (2 * H) • NormedSpace.exp (-x • Γ)) := by
  rw [mul_integral_rpow_exp_eq hH hΓ, smul_smul,
    show ((1 / 2 : ℝ) * σ ^ 2) * (2 * H) = σ ^ 2 * H by ring]
  rfl

/-- **Counterexample to the unscaled line-1481 identity**: at `d = 1`, `H = 1 / 2`, `σ = 1`, and
`Γ = 1`, `fouLimitingGram (1 / 2) 1 1` equals `1 / 2` whereas the unscaled integral formula without
the factor `1 / 2` equals `1`. -/
theorem not_fouLimitingGram_eq_unscaled_integral_rpow :
    fouLimitingGram (1 / 2) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠
      ((1 : ℝ) ^ 2) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
        ∫ x in Ioi (0 : ℝ), x ^ (2 * (1 / 2 : ℝ)) •
          NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  intro h
  have h1 := congrFun (congrFun (h.symm.trans
    (fouLimitingGram_eq_integral_rpow (by norm_num : (0 : ℝ) < 1 / 2) 1 Matrix.PosDef.one)) 0) 0
  have hval : (∫ x in Ioi (0 : ℝ), x ^ (2 * (1 / 2 : ℝ)) •
      NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = 1 := by
    have hsp : (fun x : ℝ ↦ x ^ (2 * (1 / 2 : ℝ)) •
        NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        fun x : ℝ ↦ (x ^ (1 : ℝ) * Real.exp (-(1 * x))) • Matrix.single 0 0 (1 : ℝ) := by
      ext x i j
      fin_cases i; fin_cases j
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.single_apply]
      have hexp : NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          Matrix.diagonal (fun _ ↦ Real.exp (-x)) := by
        simpa [Matrix.diagonal_one] using exp_smul_diagonal_entry (fun _ : Fin 1 ↦ (1 : ℝ)) (-x)
      rw [hexp, Matrix.diagonal_apply_eq]
      simp [smul_eq_mul, mul_comm]
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (2 * (1 / 2 : ℝ)) •
        NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) (Ioi 0) := by
      dsimp only [IntegrableOn]; rw [hsp]
      exact (integrableOn_rpow_exp_neg_mul_Ioi (by norm_num : (-1 : ℝ) < 1) one_pos).smul_const _
    have hcomp := (matEntryCLM (d := 1) 0 0).integral_comp_comm hint
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        matEntryCLM (d := 1) 0 0 (x ^ (2 * (1 / 2 : ℝ)) •
          NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
          x ^ ((2 : ℝ) - 1) * Real.exp (-(1 * x)) := fun x _ ↦ by
      change (x ^ (2 * (1 / 2 : ℝ)) • NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = _
      rw [congrFun (congrFun (congrFun hsp x) 0) 0]
      norm_num [Real.rpow_one]
    have hscal : ∫ x in Ioi (0 : ℝ), matEntryCLM (d := 1) 0 0 (x ^ (2 * (1 / 2 : ℝ)) •
        NormedSpace.exp (-x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hpt,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) one_pos]
      simp
    exact hcomp.symm.trans hscal
  simp only [Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, hval, one_pow, mul_one] at h1
  norm_num at h1

end OperatorIntegrals

/-- **Almost-sure ergodic limit for stationary diagonal fOU** (`0 < H ≤ 1 / 2`, `lam > 0`). -/
theorem tendsto_inv_smul_fouGramMatrix_fouStationaryCont_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ • fouGramMatrix (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) t)
      atTop (𝓝 (fouLimitingGram H σ (Matrix.diagonal lam))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hdiag : ∀ᵐ ω ∂P, ∀ i : Fin d, Tendsto (fun t : ℝ ↦
      t⁻¹ * ∫ s in (0 : ℝ)..t, fouStationary1DCont (hB.coord i) σ (hlam i) s ω ^ 2)
      atTop (𝓝 (fouStationaryCov H σ (lam i) 0)) :=
    ae_all_iff.mpr fun i ↦
      ae_tendsto_inv_mul_integral_sq_fouStationary1DCont hH0 hH1 (hB.coord i) σ (hlam i)
  have hoff : ∀ᵐ ω ∂P, ∀ p : {q : Fin d × Fin d // q.1 ≠ q.2}, Tendsto (fun t : ℝ ↦
      t⁻¹ * ∫ s in (0 : ℝ)..t,
        fouStationary1DCont (hB.coord p.1.1) σ (hlam p.1.1) s ω *
          fouStationary1DCont (hB.coord p.1.2) σ (hlam p.1.2) s ω)
      atTop (𝓝 0) :=
    ae_all_iff.mpr fun p ↦
      ae_tendsto_inv_mul_integral_mul_fouStationary1DCont hH0 hH1 hB σ hlam p.2
  filter_upwards [ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ, hdiag, hoff] with
    ω heq hdg hof
  rw [fouLimitingGram_diagonal_eq hH0 σ hlam]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcongr : (fun t : ℝ ↦
      (t⁻¹ • fouGramMatrix (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) t) i j) =
      fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t,
        fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
          fouStationary1DCont (hB.coord j) σ (hlam j) s ω := by
    ext t
    simp only [Matrix.smul_apply, smul_eq_mul, fouGramMatrix_apply]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [heq s i, heq s j]
  rw [hcongr]
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq, sq] using hdg i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using hof ⟨(i, j), hij⟩

end StationaryAlmostSure

/-! ### 4. Proposition 4.3: General `Γ.PosDef` and Arbitrary `x₀` -/

section OneSidedAndGeneral

private lemma ae_fouOneSided1D_eq_stationaryCont_add' {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s →
      fouOneSided1D σ lam x₀ B s ω = fouStationary1DCont hB σ hlam s ω +
        Real.exp (-lam * s) * (x₀ - fouStationary1DCont hB σ hlam 0 ω) := by
  filter_upwards [hB.ae_fouOneSided1D_zero_eq_stationary_sub σ hlam,
    ae_fouStationary1DCont_eq hB σ hlam] with ω hbr heq s hs
  have hdiff0 : fouOneSided1D σ lam x₀ B s ω - fouOneSided1D σ lam 0 B s ω =
      Real.exp (-lam * s) * x₀ := by simp only [fouOneSided1D_apply]; ring
  rw [hbr s hs, ← heq s, ← heq 0] at hdiff0; linarith

private lemma ae_tendsto_inv_mul_integral_fouOneSided1D_sub_stationary {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∀ i j : Fin d, Tendsto (fun t : ℝ ↦
      t⁻¹ * ∫ s in (0 : ℝ)..t,
        (fouOneSided1D σ (lam i) (x₀ i) (fun r ω' ↦ B r ω' i) s ω *
            fouOneSided1D σ (lam j) (x₀ j) (fun r ω' ↦ B r ω' j) s ω -
          fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
            fouStationary1DCont (hB.coord j) σ (hlam j) s ω)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hbr : ∀ᵐ ω ∂P, ∀ k : Fin d, ∀ s : ℝ, 0 ≤ s →
      fouOneSided1D σ (lam k) (x₀ k) (fun r ω' ↦ B r ω' k) s ω =
        fouStationary1DCont (hB.coord k) σ (hlam k) s ω +
          Real.exp (-lam k * s) * (x₀ k - fouStationary1DCont (hB.coord k) σ (hlam k) 0 ω) :=
    ae_all_iff.mpr fun k ↦ ae_fouOneSided1D_eq_stationaryCont_add' (hB.coord k) σ (hlam k) (x₀ k)
  have hgr : ∀ᵐ ω ∂P, ∀ k : Fin d,
      Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) *
        |fouStationary1DCont (hB.coord k) σ (hlam k) t ω|) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦
      tendsto_rpow_neg_mul_abs_fouStationary1DCont hH0 hH1 (hB.coord k) σ (hlam k)
        (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hbr, hgr] with ω hω_br hω_gr i j
  have hbound (k : Fin d) : ∃ M ≥ 0, ∀ s : ℝ, 0 ≤ s →
      |fouStationary1DCont (hB.coord k) σ (hlam k) s ω| ≤ M + s ^ (1 / 4 : ℝ) := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((hω_gr k).eventually (Iio_mem_nhds zero_lt_one))
    let R₁ : ℝ := max R 1
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R₁)
      (continuous_fouStationary1DCont (hB.coord k) σ (hlam k) ω).abs.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun s hs ↦ ?_⟩
    rcases le_or_gt s R₁ with hsR | hsR
    · have hle : |fouStationary1DCont (hB.coord k) σ (hlam k) s ω| ≤ M₀ := by
        simpa only [Real.norm_eq_abs, abs_abs] using hM₀ s ⟨hs, hsR⟩
      exact hle.trans (le_add_of_le_of_nonneg (le_max_left _ _) (Real.rpow_nonneg hs _))
    · have hs1 : 0 < s := lt_of_lt_of_le (by positivity) hsR.le
      have hlt : s ^ (-(1 / 4 : ℝ)) *
          |fouStationary1DCont (hB.coord k) σ (hlam k) s ω| < 1 :=
        hR s (le_trans (le_max_left R 1) hsR.le)
      have hmul := (mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hs1 (1 / 4))).le
      rw [← mul_assoc, ← Real.rpow_add hs1, add_neg_cancel, Real.rpow_zero, one_mul, mul_one]
        at hmul
      exact hmul.trans (le_add_of_nonneg_left (le_max_right _ _))
  obtain ⟨Mi, hMi0, hMi⟩ := hbound i
  obtain ⟨Mj, hMj0, hMj⟩ := hbound j
  let ci := |x₀ i - fouStationary1DCont (hB.coord i) σ (hlam i) 0 ω|
  let cj := |x₀ j - fouStationary1DCont (hB.coord j) σ (hlam j) 0 ω|
  let dom (s : ℝ) : ℝ :=
    ci * Real.exp (-lam i * s) * (Mj + s ^ (1 / 4 : ℝ)) +
      cj * Real.exp (-lam j * s) * (Mi + s ^ (1 / 4 : ℝ)) +
      ci * cj * (Real.exp (-lam i * s) * Real.exp (-lam j * s))
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have hexp_rpow (c : ℝ) (hc : 0 < c) :
        IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s) * s ^ (1 / 4 : ℝ)) (Ioi 0) :=
      (integrableOn_rpow_exp_neg_mul_Ioi (by norm_num : (-1 : ℝ) < 1 / 4) hc).congr_fun
        (fun s _ ↦ by dsimp only; rw [neg_mul, mul_comm]) measurableSet_Ioi
    have ht1 : IntegrableOn (fun s : ℝ ↦ ci * Real.exp (-lam i * s) * (Mj + s ^ (1 / 4 : ℝ)))
        (Ioi 0) := by
      have h : IntegrableOn
          (fun s : ℝ ↦ ci * (Mj * Real.exp (-lam i * s) + Real.exp (-lam i * s) * s ^ (1 / 4 : ℝ)))
          (Ioi 0) :=
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hlam i)) 0).const_mul Mj).add
          (hexp_rpow (lam i) (hlam i))).const_mul ci
      exact h.congr_fun (fun s _ ↦ by dsimp only; ring) measurableSet_Ioi
    have ht2 : IntegrableOn (fun s : ℝ ↦ cj * Real.exp (-lam j * s) * (Mi + s ^ (1 / 4 : ℝ)))
        (Ioi 0) := by
      have h : IntegrableOn
          (fun s : ℝ ↦ cj * (Mi * Real.exp (-lam j * s) + Real.exp (-lam j * s) * s ^ (1 / 4 : ℝ)))
          (Ioi 0) :=
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hlam j)) 0).const_mul Mi).add
          (hexp_rpow (lam j) (hlam j))).const_mul cj
      exact h.congr_fun (fun s _ ↦ by dsimp only; ring) measurableSet_Ioi
    have ht3 : IntegrableOn
        (fun s : ℝ ↦ ci * cj * (Real.exp (-lam i * s) * Real.exp (-lam j * s))) (Ioi 0) := by
      have h : IntegrableOn (fun s : ℝ ↦ ci * cj * Real.exp (-(lam i + lam j) * s)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith [hlam i, hlam j] : -(lam i + lam j) < 0)
          0).const_mul (ci * cj)
      exact h.congr_fun (fun s _ ↦ by dsimp only; rw [← Real.exp_add]; congr 2; ring)
        measurableSet_Ioi
    exact (ht1.add ht2).add ht3
  let K : ℝ := ∫ s in Ioi (0 : ℝ), dom s
  have hlim_zero : Tendsto (fun t : ℝ ↦ t⁻¹ * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const K
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let f (s : ℝ) : ℝ :=
    fouOneSided1D σ (lam i) (x₀ i) (fun r ω' ↦ B r ω' i) s ω *
      fouOneSided1D σ (lam j) (x₀ j) (fun r ω' ↦ B r ω' j) s ω -
    fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
      fouStationary1DCont (hB.coord j) σ (hlam j) s ω
  have hf_cont : Continuous f :=
    ((continuous_fouOneSided1D (hB.coord i) σ (lam i) (x₀ i) ω).mul
      (continuous_fouOneSided1D (hB.coord j) σ (lam j) (x₀ j) ω)).sub
      ((continuous_fouStationary1DCont (hB.coord i) σ (hlam i) ω).mul
        (continuous_fouStationary1DCont (hB.coord j) σ (hlam j) ω))
  have hf_le : ∀ s ∈ Set.Ioc 0 t, |f s| ≤ dom s := fun s hs ↦ by
    have hsi := hω_br i s hs.1.le
    have hsj := hω_br j s hs.1.le
    set ui := fouStationary1DCont (hB.coord i) σ (hlam i) s ω
    set uj := fouStationary1DCont (hB.coord j) σ (hlam j) s ω
    set ei := Real.exp (-lam i * s)
    set ej := Real.exp (-lam j * s)
    set di := x₀ i - fouStationary1DCont (hB.coord i) σ (hlam i) 0 ω
    set dj := x₀ j - fouStationary1DCont (hB.coord j) σ (hlam j) 0 ω
    have hf_eq : f s = ei * di * uj + ej * dj * ui + (ei * di) * (ej * dj) := by
      dsimp only [f]; rw [hsi, hsj]; ring
    rw [hf_eq]
    calc |ei * di * uj + ej * dj * ui + (ei * di) * (ej * dj)|
        ≤ |ei * di * uj + ej * dj * ui| + |(ei * di) * (ej * dj)| := abs_add_le _ _
      _ ≤ (|ei * di * uj| + |ej * dj * ui|) + |(ei * di) * (ej * dj)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = ci * ei * |uj| + cj * ej * |ui| + ci * cj * (ei * ej) := by
          simp only [abs_mul, abs_of_pos (Real.exp_pos _), ci, cj, ei, ej, di, dj]; ring
      _ ≤ ci * ei * (Mj + s ^ (1 / 4 : ℝ)) + cj * ej * (Mi + s ^ (1 / 4 : ℝ)) +
            ci * cj * (ei * ej) := by
          gcongr
          · exact hMj s hs.1.le
          · exact hMi s hs.1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
  calc |∫ s in (0 : ℝ)..t, f s|
      ≤ ∫ s in (0 : ℝ)..t, |f s| := intervalIntegral.abs_integral_le_integral_abs ht.le
    _ = ∫ s in Set.Ioc 0 t, |f s| := intervalIntegral.integral_of_le ht.le
    _ ≤ ∫ s in Set.Ioc 0 t, dom s :=
        setIntegral_mono_on (hf_cont.abs.continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self)
          (hdom_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hf_le
    _ ≤ ∫ s in Ioi 0, dom s := by
        refine setIntegral_mono_set hdom_int
          ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_)
          (Filter.Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioi_self h)
        dsimp only [dom]
        exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (add_nonneg hMj0 (Real.rpow_nonneg hs.le _)))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            (add_nonneg hMi0 (Real.rpow_nonneg hs.le _))))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

private lemma tendsto_conj_fouGramMatrix {d : ℕ} {U L : Matrix (Fin d) (Fin d) ℝ}
    {X Y : ℝ → (Fin d → ℝ)} (hY_cont : Continuous Y) (hUt : Uᵀ * U = 1)
    (hXY : ∀ r : ℝ, X r = Uᵀ.mulVec (Y r))
    (hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • fouGramMatrix Y t) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • fouGramMatrix X t) atTop (𝓝 (Uᵀ * L * U)) := by
  have hcont_conj : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Uᵀ * A * U) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun q _ ↦ (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((continuous_apply q).comp (continuous_apply p))).mul continuous_const
  have hgram_eq (t : ℝ) :
      t⁻¹ • fouGramMatrix X t = Uᵀ * (t⁻¹ • fouGramMatrix Y t) * U := by
    have heq : X = fun r ↦ Uᵀ.mulVec (Y r) := funext hXY
    rw [heq, fouGramMatrix_mulVec Uᵀ hY_cont.continuousOn, Matrix.transpose_transpose,
      Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hgram_eq]
  have _ := hUt
  exact (hcont_conj.tendsto _).comp hlim

/-- **Almost-sure ergodic limit for stationary fOU with arbitrary symmetric positive-definite
drift** (`0 < H ≤ 1 / 2`). -/
theorem tendsto_inv_smul_fouGramMatrix_fouStationaryCont {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ • fouGramMatrix (fun r ↦ fouStationaryCont hB Γ hΓ σ r ω) t)
      atTop (𝓝 (fouLimitingGram H σ Γ)) := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  have hdiag_pos : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  have hae_rot : ∀ᵐ ω ∂P, ∀ t : ℝ,
      U.mulVec (fouStationaryCont hB Γ hΓ σ t ω) =
        fouStationaryCont hB' (Matrix.diagonal lam) hdiag_pos σ t ω := by
    filter_upwards [ae_fouStationaryCont_eq hB Γ hΓ σ,
      ae_fouStationaryCont_eq hB' (Matrix.diagonal lam) hdiag_pos σ] with ω h1 h2 t
    rw [h1 t, mulVec_fouStationary_orthogonal Γ σ B hU t ω, hdiag, h2 t]
  filter_upwards [hae_rot,
    tendsto_inv_smul_fouGramMatrix_fouStationaryCont_diagonal hH0 hH1 hB' hlam hdiag_pos σ] with
    ω hω_rot hω_lim
  rw [← fouLimitingGram_orthogonal_conj hH0 σ hU hUt hdiag hlam]
  exact tendsto_conj_fouGramMatrix
    (continuous_fouStationaryCont hB' (Matrix.diagonal lam) hdiag_pos σ ω) hUt
    (fun r ↦ by rw [← hω_rot r, Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]) hω_lim

/-- **Proposition 4.3**: almost-sure ergodic limit of the empirical Gram
matrix for the one-sided fOU process `fouProcess Γ (σ • 1) x₀ B` across all `0 < H ≤ 1 / 2`,
arbitrary symmetric positive-definite drift `Γ`, and arbitrary initial value `x₀`. -/
theorem tendsto_inv_smul_fouGramMatrix_fouProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (σ : ℝ) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ • fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t)
      atTop (𝓝 (fouLimitingGram H σ Γ)) := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  have hdiag_pos : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  let y₀ : Fin d → ℝ := U.mulVec x₀
  have hdiag_tend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ • fouGramMatrix (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) y₀ B' r ω) t)
      atTop (𝓝 (fouLimitingGram H σ (Matrix.diagonal lam))) := by
    filter_upwards [tendsto_inv_smul_fouGramMatrix_fouStationaryCont_diagonal hH0 hH1 hB' hlam
        hdiag_pos σ,
      ae_fouStationaryCont_diagonal_apply hB' hlam hdiag_pos σ,
      ae_tendsto_inv_mul_integral_fouOneSided1D_sub_stationary hH0 hH1 hB' σ hlam y₀] with
      ω hstat hstat_diag hdiff
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hstat_ij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hstat i) j)
    have hsum := hstat_ij.add (hdiff i j)
    rw [add_zero] at hsum
    refine hsum.congr fun t ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, fouGramMatrix_apply]
    have heq1 : (∫ s in (0 : ℝ)..t,
        fouStationaryCont hB' (Matrix.diagonal lam) hdiag_pos σ s ω i *
          fouStationaryCont hB' (Matrix.diagonal lam) hdiag_pos σ s ω j) =
        ∫ s in (0 : ℝ)..t,
          fouStationary1DCont (hB'.coord i) σ (hlam i) s ω *
            fouStationary1DCont (hB'.coord j) σ (hlam j) s ω :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hstat_diag s i, hstat_diag s j]
    have heq2 : (∫ s in (0 : ℝ)..t,
        fouProcess (Matrix.diagonal lam) (σ • 1) y₀ B' s ω i *
          fouProcess (Matrix.diagonal lam) (σ • 1) y₀ B' s ω j) =
        ∫ s in (0 : ℝ)..t,
          fouOneSided1D σ (lam i) (y₀ i) (fun r ω' ↦ B' r ω' i) s ω *
            fouOneSided1D σ (lam j) (y₀ j) (fun r ω' ↦ B' r ω' j) s ω :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [fouProcess_diagonal_apply lam σ y₀ (hB'.continuous_paths ω) s i,
          fouProcess_diagonal_apply lam σ y₀ (hB'.continuous_paths ω) s j]
    rw [heq1, heq2, ← mul_add, ← intervalIntegral.integral_add]
    · congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
    · exact ((continuous_fouStationary1DCont (hB'.coord i) σ (hlam i) ω).mul
        (continuous_fouStationary1DCont (hB'.coord j) σ (hlam j) ω)).intervalIntegrable _ _
    · exact (((continuous_fouOneSided1D (hB'.coord i) σ (lam i) (y₀ i) ω).mul
        (continuous_fouOneSided1D (hB'.coord j) σ (lam j) (y₀ j) ω)).sub
        ((continuous_fouStationary1DCont (hB'.coord i) σ (hlam i) ω).mul
          (continuous_fouStationary1DCont (hB'.coord j) σ (hlam j) ω))).intervalIntegrable _ _
  filter_upwards [hdiag_tend] with ω hω_lim
  rw [← fouLimitingGram_orthogonal_conj hH0 σ hU hUt hdiag hlam]
  exact tendsto_conj_fouGramMatrix
    (continuous_fouProcess (Matrix.diagonal lam) (σ • 1) y₀ (hB'.continuous_paths ω)) hUt
    (fun r ↦ by
      have hm := mulVec_fouProcess_orthogonal Γ σ x₀ B hU r ω
      rw [hdiag] at hm
      rw [← hm, Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]) hω_lim

/-- **Proposition 4.3 specialized to zero initial state `x₀ = 0`**. -/
theorem tendsto_inv_smul_fouGramMatrix_fouProcess_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ • fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω) t)
      atTop (𝓝 (fouLimitingGram H σ Γ)) :=
  tendsto_inv_smul_fouGramMatrix_fouProcess hH0 hH1 hB hΓ σ 0

end OneSidedAndGeneral

/-! ### 5. Zero-Time Stationary Covariance Identity -/

section StationaryZeroExpectation

/-- **Zero-time covariance identity**: $\mathbb{E}[\overline{X}_0 \otimes \overline{X}_0] =
C_1(H)$ for every `d`-dimensional two-sided fBM (`0 < H ≤ 1`), symmetric positive-definite `Γ`,
and volatility `σ`. -/
theorem fouLimitingGram_eq_expectation_stationary_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) :
    fouLimitingGram H σ Γ = Matrix.of fun i j ↦
      ∫ ω, fouStationaryCont hB Γ hΓ σ 0 ω i * fouStationaryCont hB Γ hΓ σ 0 ω j ∂P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  have hdiag_pos : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  let Y : Ω → (Fin d → ℝ) := fun ω ↦ fouStationaryCont hB' (Matrix.diagonal lam) hdiag_pos σ 0 ω
  have hae_rot : (fun ω ↦ fouStationaryCont hB Γ hΓ σ 0 ω) =ᵐ[P] fun ω ↦ Uᵀ.mulVec (Y ω) := by
    filter_upwards [ae_fouStationaryCont_eq hB Γ hΓ σ,
      ae_fouStationaryCont_eq hB' (Matrix.diagonal lam) hdiag_pos σ] with ω h1 h2
    have hU0 : U.mulVec (fouStationaryCont hB Γ hΓ σ 0 ω) = Y ω := by
      dsimp only [Y]; rw [h1 0, mulVec_fouStationary_orthogonal Γ σ B hU 0 ω, hdiag, h2 0]
    rw [← hU0, Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]
  have hY_diag : ∀ᵐ ω ∂P, ∀ k : Fin d,
      Y ω k = fouStationary1DCont (hB'.coord k) σ (hlam k) 0 ω := by
    filter_upwards [ae_fouStationaryCont_diagonal_apply hB' hlam hdiag_pos σ] with ω hω k
    exact hω 0 k
  have hmemLp_zero (k : Fin d) :
      MemLp (fun ω ↦ fouStationary1DCont (hB'.coord k) σ (hlam k) 0 ω) 2 P :=
    ((isGaussianProcess_fouStationary1DCont (hB'.coord k) σ (hlam k)).hasGaussianLaw_eval 0).memLp
      ENNReal.ofNat_ne_top
  have hindep_zero {k l : Fin d} (hkl : k ≠ l) :
      IndepFun (fun ω ↦ fouStationary1DCont (hB'.coord k) σ (hlam k) 0 ω)
        (fun ω ↦ fouStationary1DCont (hB'.coord l) σ (hlam l) 0 ω) P := by
    let Yb : Fin d → Ω → (ℝ → ℝ) := fun m ω r ↦ B' r ω m
    have hYb_indep : iIndepFun Yb P := hB'.iIndepFun_coords
    let RS : ℕ → ℕ → Fin d → (ℝ → ℝ) → ℝ := fun M n m b ↦
      σ * b 0 - σ * lam m * ((((M : ℝ) + 1) / (n : ℝ)) *
        ∑ j ∈ Finset.range n,
          Real.exp (-lam m * (((M : ℝ) + 1) - (j : ℝ) * (((M : ℝ) + 1) / (n : ℝ)))) *
            b (0 - ((M : ℝ) + 1) + (j : ℝ) * (((M : ℝ) + 1) / (n : ℝ))))
    have hRS_meas : ∀ M n (m : Fin d), Measurable (RS M n m) := fun M n m ↦ by
      dsimp only [RS]; fun_prop
    let g : Fin d → (ℝ → ℝ) → ℝ := fun m b ↦
      Filter.liminf (fun M : ℕ ↦ Filter.liminf (fun n : ℕ ↦ RS M n m b) atTop) atTop
    have hg_meas : ∀ m : Fin d, Measurable (g m) := fun m ↦
      Measurable.liminf fun M ↦ Measurable.liminf fun n ↦ hRS_meas M n m
    have hcomp_indep : iIndepFun (fun m ↦ g m ∘ Yb m) P := hYb_indep.comp g hg_meas
    have hcongr_m : ∀ m : Fin d,
        (g m ∘ Yb m) =ᵐ[P] fun ω ↦ fouStationary1DCont (hB'.coord m) σ (hlam m) 0 ω := by
      intro m
      filter_upwards [ae_fouStationary1DCont_eq (hB'.coord m) σ (hlam m),
        (hB'.coord m).ae_integrableOn_exp_mul_Iic (hlam m)] with ω hcont hint
      have hRS_tend (M : ℕ) : Tendsto (fun n ↦ RS M n m (Yb m ω)) atTop
          (𝓝 (σ * B' 0 ω m - σ * lam m *
            ∫ s in (0 - ((M : ℝ) + 1))..(0 : ℝ), Real.exp (-lam m * (0 - s)) * B' s ω m)) := by
        have hc : Continuous (fun s ↦ Real.exp (-lam m * (0 - s)) * B' s ω m) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            ((hB'.coord m).continuous_paths ω)
        have hr := tendsto_riemannSum_left_Icc (by linarith : (0 : ℝ) - ((M : ℝ) + 1) ≤ 0)
          hc.continuousOn
        have hRS_eq : (fun n : ℕ ↦ RS M n m (Yb m ω)) = fun n : ℕ ↦
            σ * B' 0 ω m - σ * lam m *
              ((((0 : ℝ) - (0 - ((M : ℝ) + 1))) / (n : ℝ)) *
                ∑ j ∈ Finset.range n,
                  Real.exp (-lam m * (0 - ((0 - ((M : ℝ) + 1)) +
                    (j : ℝ) * (((0 : ℝ) - (0 - ((M : ℝ) + 1))) / (n : ℝ))))) *
                  B' ((0 - ((M : ℝ) + 1)) +
                    (j : ℝ) * (((0 : ℝ) - (0 - ((M : ℝ) + 1))) / (n : ℝ))) ω m) := by
          ext n; dsimp only [RS, Yb]
          rw [show (0 : ℝ) - (0 - ((M : ℝ) + 1)) = (M : ℝ) + 1 by ring]
          congr 2; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; congr 1; ring
        rw [hRS_eq]
        exact tendsto_const_nhds.sub (hr.const_mul (σ * lam m))
      have hM_tend : Tendsto (fun M : ℕ ↦ Filter.liminf (fun n ↦ RS M n m (Yb m ω)) atTop)
          atTop (𝓝 (fouStationary1DCont (hB'.coord m) σ (hlam m) 0 ω)) := by
        simp_rw [fun M ↦ (hRS_tend M).liminf_eq]
        rw [show fouStationary1DCont (hB'.coord m) σ (hlam m) 0 ω = σ * B' 0 ω m - σ * lam m *
            ∫ s in Iic (0 : ℝ), Real.exp (-lam m * (0 - s)) * B' s ω m from hcont 0]
        exact tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic 0 (hint 0)
          (tendsto_atTop_atBot.mpr fun b ↦ ⟨⌈0 - b⌉₊, fun M hM ↦ by
            linarith [Nat.le_ceil (0 - b), (Nat.cast_le (α := ℝ)).mpr hM]⟩)).const_mul
          (σ * lam m))
      exact hM_tend.liminf_eq
    exact (hcomp_indep.congr hcongr_m).indepFun hkl
  have hY_cov (k l : Fin d) :
      Integrable (fun ω ↦ Y ω k * Y ω l) P ∧
        ∫ ω, Y ω k * Y ω l ∂P =
          if k = l then fouStationaryCov H σ (lam k) 0 else 0 := by
    have hae_kl : (fun ω ↦ Y ω k * Y ω l) =ᵐ[P] fun ω ↦
        fouStationary1DCont (hB'.coord k) σ (hlam k) 0 ω *
          fouStationary1DCont (hB'.coord l) σ (hlam l) 0 ω :=
      hY_diag.mono fun ω hω ↦ by dsimp only; rw [hω k, hω l]
    have hint_kl : Integrable (fun ω ↦
        fouStationary1DCont (hB'.coord k) σ (hlam k) 0 ω *
          fouStationary1DCont (hB'.coord l) σ (hlam l) 0 ω) P :=
      (hmemLp_zero k).integrable_mul (hmemLp_zero l)
    refine ⟨hint_kl.congr hae_kl.symm, ?_⟩
    rw [integral_congr_ae hae_kl]
    by_cases hkl : k = l
    · subst hkl
      simpa only [↓reduceIte,
        sq] using integral_sq_fouStationary1DCont_eq (hB'.coord k) σ (hlam k) 0
    · simp only [hkl, ↓reduceIte]
      have hmk := (hmemLp_zero k).integrable one_le_two
      have hml := (hmemLp_zero l).integrable one_le_two
      rw [IndepFun.integral_fun_mul_eq_mul_integral (hindep_zero hkl) hmk.aestronglyMeasurable
          hml.aestronglyMeasurable,
        integral_fouStationary1DCont (hB'.coord k) σ (hlam k) 0,
        integral_fouStationary1DCont (hB'.coord l) σ (hlam l) 0, mul_zero]
  have hdiag_mat :
      (Matrix.of fun k l ↦ ∫ ω, Y ω k * Y ω l ∂P) =
        fouLimitingGram H σ (Matrix.diagonal lam) := by
    rw [fouLimitingGram_diagonal_eq hB.hurst_pos σ hlam]
    ext k l
    simp only [Matrix.of_apply, (hY_cov k l).2, Matrix.diagonal_apply]
  rw [← fouLimitingGram_orthogonal_conj hB.hurst_pos σ hU hUt hdiag hlam, ← hdiag_mat]
  ext i j
  have hae_ij : (fun ω ↦ fouStationaryCont hB Γ hΓ σ 0 ω i *
      fouStationaryCont hB Γ hΓ σ 0 ω j) =ᵐ[P]
      fun ω ↦ Uᵀ.mulVec (Y ω) i * Uᵀ.mulVec (Y ω) j :=
    hae_rot.mono fun ω hω ↦ by
      dsimp only
      have hω' : fouStationaryCont hB Γ hΓ σ 0 ω = Uᵀ.mulVec (Y ω) := hω
      rw [hω']
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [integral_congr_ae hae_ij]
  have hexp : (fun ω ↦ Uᵀ.mulVec (Y ω) i * Uᵀ.mulVec (Y ω) j) =
      fun ω ↦ ∑ l : Fin d, ∑ k : Fin d, (Uᵀ i k * U l j) * (Y ω k * Y ω l) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun k _ ↦ (hY_cov k l).1.const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hY_cov k l).1.const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.transpose_apply]; ring

end StationaryZeroExpectation

end Papers.arxiv_1803_11039
