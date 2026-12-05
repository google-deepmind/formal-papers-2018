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
5. **Supporting integral identities (`fOU_ActaMS.tex:1426–1436`)**:
`fouLimitingGram_eq_integral_rpow` and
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

* In the proof of Proposition 4.3 (`fOU_ActaMS.tex:1429–1436` of `arXiv:1803.11039v3`), two
  canceling factor-of-2 typos appear in the intermediate display equations: line 1430 omits a
  factor of `1 / 2` in writing $\mathbb{E}(\overline{X}_0 \otimes \overline{X}_0) = \sigma^2
  \Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x$ (the double integral on line 1429 equals
  $\tfrac{1}{2} \sigma^2 \Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x$), and line 1435
  omits the compensating factor of `2` in integrating by parts, writing $\Gamma \int_0^\infty
  x^{2H} e^{-\Gamma x}\,\mathrm{d}x = H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$ rather
  than $2 H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$. Because the two factors cancel,
  Proposition 4.3 itself ($C_1(H) = \mathbb{E}(\overline{X}_0 \otimes \overline{X}_0)$) is exact.
  `fouLimitingGram_eq_integral_rpow` and `mul_integral_rpow_exp_eq` formalize the exact
  intermediate identities, and `not_fouLimitingGram_eq_unscaled_integral_rpow` verifies that the
  unscaled line-1430 expression differs by a factor of `2` at $d = 1$, $H = 1/2$, $\sigma = 1$,
  $\Gamma = 1$.
-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. L^2 Kernel Integrability, Gaussian 4th-Moment Identity, and Independence -/

section KernelAndMoments

/-- Square-integrability `r ∈ L^2((0, ∞))` of the stationary fOU covariance kernel for all
`0 < H ≤ 1 / 2` and `lam > 0`. -/
theorem integrableOn_sq_fouStationaryCov_Ioi_of_le_half {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) (Ioi 0) := by
  rcases hH1.lt_or_eq with hHlt | rfl
  · exact integrableOn_sq_fouStationaryCov_Ici hH0 hHlt σ hlam
  · have hexp : IntegrableOn (fun t : ℝ ↦ (σ ^ 2 / (2 * lam)) ^ 2 * Real.exp (-(2 * lam) * t))
        (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : -(2 * lam) < 0) 0).const_mul _
    refine hexp.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [fouStationaryCov_one_half σ hlam t, abs_of_pos ht, mul_pow, sq (Real.exp (-lam * t)),
      ← Real.exp_add, show -lam * t + -lam * t = -(2 * lam) * t by ring]

private lemma integrable_sq_fouStationaryCov_real {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) ∧
      ∫ t : ℝ, fouStationaryCov H σ lam t ^ 2 =
        2 * ∫ t in Ioi (0 : ℝ), fouStationaryCov H σ lam t ^ 2 := by
  have hpos : IntegrableOn (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) (Ioi 0) :=
    integrableOn_sq_fouStationaryCov_Ioi_of_le_half hH0 hH1 σ hlam
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  have hneg : IntegrableOn (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) (Set.Iio 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr hpos
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun t _ ↦ by simp [fouStationaryCov_neg]) measurableSet_Iio
  have hint : Integrable (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) := by
    have hIci : IntegrableOn (fun t : ℝ ↦ fouStationaryCov H σ lam t ^ 2) (Ici 0) :=
      hpos.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← integrableOn_univ, ← Iio_union_Ici]
    exact hneg.union hIci
  have hneg_eq : ∫ t in Set.Iio (0 : ℝ), fouStationaryCov H σ lam t ^ 2 =
      ∫ t in Ioi (0 : ℝ), fouStationaryCov H σ lam t ^ 2 := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ fouStationaryCov H σ lam t ^ 2)
      (Ioi 0)
    rw [hpre] at hmp
    simpa [fouStationaryCov_neg] using hmp
  have hfull : ∫ t : ℝ, fouStationaryCov H σ lam t ^ 2 =
      (∫ t in Set.Iio (0 : ℝ), fouStationaryCov H σ lam t ^ 2) +
        ∫ t in Ioi (0 : ℝ), fouStationaryCov H σ lam t ^ 2 := by
    rw [← setIntegral_univ, ← Iio_union_Ici,
      setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hneg
        (hpos.congr_set_ae Ioi_ae_eq_Ici.symm),
      setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  exact ⟨hint, by linarith⟩

private lemma sum_isPairing_pairBlockWeight_fin_four (K : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ u v, K u v = K v u) :
    (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition (Finset.univ : Finset (Fin 4)) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, pairBlockWeight K B) =
      K 0 1 * K 2 3 + K 0 2 * K 1 3 + K 0 3 * K 1 2 := by
  have hempty (s : Finset (Fin 4)) (hs : s = ∅) :
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, pairBlockWeight K B) = 1 := by
    subst hs
    have huniq : Finset.univ.filter (fun Q : Finpartition (∅ : Finset (Fin 4)) ↦ Q.IsPairing) =
        {Finpartition.empty (Finset (Fin 4))} := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      obtain rfl : Q = Finpartition.empty (Finset (Fin 4)) := by
        ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      simp [Finpartition.isPairing_iff]
    simp [huniq]
  have htwo (s : Finset (Fin 4)) (a b : Fin 4) (hab : a ≠ b) (hs : s = {a, b}) :
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, pairBlockWeight K B) = K a b := by
    subst hs
    rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self a {b})
        (pairBlockWeight K),
      Finset.erase_insert (by simp [hab]), Finset.sum_singleton,
      hempty _ (Finset.erase_singleton b), mul_one, pairBlockWeight_pair hab (hsym a b)]
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 4))
      (pairBlockWeight K),
    (by decide : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3}),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 1) (hsym 0 1),
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 2) (hsym 0 2),
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 3) (hsym 0 3),
    htwo _ 2 3 (by decide) (by decide),
    htwo _ 1 3 (by decide) (by decide),
    htwo _ 1 2 (by decide) (by decide)]
  ring

/-- **Centered bivariate Gaussian fourth-moment identity** via Isserlis–Wick:
$\mathbb{E}[Z_1^2 Z_2^2] = \mathbb{E}[Z_1^2]\mathbb{E}[Z_2^2] + 2(\mathbb{E}[Z_1 Z_2])^2$. -/
theorem integral_sq_mul_sq_of_centered_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (hZ : HasGaussianLaw (fun ω ↦ (Z₁ ω, Z₂ ω)) P)
    (hZ₁ : ∫ ω, Z₁ ω ∂P = 0) (hZ₂ : ∫ ω, Z₂ ω ∂P = 0) :
    ∫ ω, Z₁ ω ^ 2 * Z₂ ω ^ 2 ∂P =
      (∫ ω, Z₁ ω ^ 2 ∂P) * (∫ ω, Z₂ ω ^ 2 ∂P) + 2 * (∫ ω, Z₁ ω * Z₂ ω ∂P) ^ 2 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Z : Ω → ℝ × ℝ := fun ω ↦ (Z₁ ω, Z₂ ω)
  let μ : Measure (ℝ × ℝ) := P.map Z
  have : IsGaussian μ := hZ.isGaussian_map
  let L₁ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : Fin 4 → StrongDual ℝ (ℝ × ℝ) := ![L₁, L₁, L₂, L₂]
  have hmap_int {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      ∫ x : ℝ × ℝ, f x ∂μ = ∫ ω, f (Z ω) ∂P :=
    integral_map hZ.aemeasurable hf.aestronglyMeasurable
  have hmean₁ : μ[L₁] = 0 := by
    change ∫ x : ℝ × ℝ, x.1 ∂μ = 0
    rw [hmap_int continuous_fst]; exact hZ₁
  have hmean₂ : μ[L₂] = 0 := by
    change ∫ x : ℝ × ℝ, x.2 ∂μ = 0
    rw [hmap_int continuous_snd]; exact hZ₂
  have hmeanL (u : Fin 4) : μ[L u] = 0 := by
    fin_cases u <;> simp [L, hmean₁, hmean₂]
  have hcov (u v : Fin 4) : cov[L u, L v; μ] = ∫ ω, L u (Z ω) * L v (Z ω) ∂P := by
    rw [covariance, hmeanL u, hmeanL v]
    simp only [sub_zero]
    exact hmap_int ((L u).continuous.mul (L v).continuous)
  have hprod : ∫ ω, Z₁ ω ^ 2 * Z₂ ω ^ 2 ∂P = ∫ x, (∏ u : Fin 4, (L u x - μ[L u])) ∂μ := by
    have hfn : (fun x : ℝ × ℝ ↦ ∏ u : Fin 4, (L u x - μ[L u])) =
        fun x : ℝ × ℝ ↦ x.1 ^ 2 * x.2 ^ 2 := by
      ext x; simp only [hmeanL, sub_zero, Fin.prod_univ_four]
      simp [L, L₁, L₂]; ring
    rw [hfn, hmap_int (by fun_prop : Continuous fun x : ℝ × ℝ ↦ x.1 ^ 2 * x.2 ^ 2)]
  have hcov01 : cov[L 0, L 1; μ] = ∫ ω, Z₁ ω ^ 2 ∂P := by
    rw [hcov]; simp [L, L₁, Z, sq]
  have hcov23 : cov[L 2, L 3; μ] = ∫ ω, Z₂ ω ^ 2 ∂P := by
    rw [hcov]; simp [L, L₂, Z, sq]
  have hcov02 : cov[L 0, L 2; μ] = ∫ ω, Z₁ ω * Z₂ ω ∂P := by
    rw [hcov]; simp [L, L₁, L₂, Z]
  have hcov13 : cov[L 1, L 3; μ] = ∫ ω, Z₁ ω * Z₂ ω ∂P := by
    rw [hcov]; simp [L, L₁, L₂, Z]
  have hcov03 : cov[L 0, L 3; μ] = ∫ ω, Z₁ ω * Z₂ ω ∂P := by
    rw [hcov]; simp [L, L₁, L₂, Z]
  have hcov12 : cov[L 1, L 2; μ] = ∫ ω, Z₁ ω * Z₂ ω ∂P := by
    rw [hcov]; simp [L, L₁, L₂, Z]
  rw [hprod, IsGaussian.integral_prod_sub_dual μ Finset.univ L,
    sum_isPairing_pairBlockWeight_fin_four _ (fun u v ↦ covariance_comm (L u) (L v)),
    hcov01, hcov23, hcov02, hcov13, hcov03, hcov12]
  ring

private lemma iIndepFun_fouStationary1DCont_fin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) {n : ℕ} (s : Fin n → ℝ) :
    iIndepFun (fun (i : Fin d) (ω : Ω) (k : Fin n) ↦
      fouStationary1DCont (hB.coord i) σ (hlam i) (s k) ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X : Fin d → Ω → (Fin n → ℝ) := fun i ω k ↦
    fouStationary1DCont (hB.coord i) σ (hlam i) (s k) ω
  let Y (M : ℕ) (i : Fin d) (ω : Ω) (k : Fin n) : ℝ :=
    σ * B (s k) ω i - σ * lam i *
      ∫ u in (s k - ((M : ℝ) + 1))..(s k), Real.exp (-lam i * (s k - u)) * B u ω i
  let f (M N : ℕ) (i : Fin d) (g : ℝ → ℝ) (k : Fin n) : ℝ :=
    σ * g (s k) - σ * lam i * ((((M : ℝ) + 1) / (N : ℝ)) * ∑ j ∈ Finset.range N,
      Real.exp (-lam i * (s k - ((s k - ((M : ℝ) + 1)) +
        (j : ℝ) * (((M : ℝ) + 1) / (N : ℝ))))) *
        g ((s k - ((M : ℝ) + 1)) + (j : ℝ) * (((M : ℝ) + 1) / (N : ℝ))))
  let R (M N : ℕ) (i : Fin d) (ω : Ω) (k : Fin n) : ℝ := f M N i (fun r ↦ B r ω i) k
  have hR_ind (M N : ℕ) : iIndepFun (R M N) P := hB.iIndepFun_coords.comp (f M N) fun i ↦
    measurable_pi_iff.mpr fun k ↦ (measurable_const.mul (measurable_pi_apply (s k))).sub
      (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _))))
  have hR_meas (M N : ℕ) (i : Fin d) : Measurable (R M N i) := measurable_pi_iff.mpr fun k ↦
    (measurable_const.mul ((hB.coord i).measurable_eval (s k))).sub
      (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
          ((hB.coord i).measurable_eval _))))
  have hlim_N (M : ℕ) (i : Fin d) (ω : Ω) :
      Tendsto (fun N ↦ R M N i ω) atTop (𝓝 (Y M i ω)) := by
    rw [tendsto_pi_nhds]; intro k
    have hc : Continuous fun u ↦ Real.exp (-lam i * (s k - u)) * B u ω i :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        ((hB.coord i).continuous_paths ω)
    have hr := (tendsto_riemannSum_left_Icc (a := s k - ((M : ℝ) + 1)) (b := s k)
      (by linarith) hc.continuousOn).const_mul (σ * lam i)
    rw [show s k - (s k - ((M : ℝ) + 1)) = (M : ℝ) + 1 by ring] at hr
    exact tendsto_const_nhds.sub hr
  have hY_meas (M : ℕ) (i : Fin d) : Measurable (Y M i) :=
    measurable_of_tendsto_metrizable (hR_meas M · i) (tendsto_pi_nhds.mpr (hlim_N M i))
  have hX_meas (i : Fin d) : Measurable (X i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_fouStationary1DCont (hB.coord i) σ (hlam i) (s k)
  have hcf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      {Z : ℕ → Ω → E} {Zlim : Ω → E} (hZm : ∀ N, Measurable (Z N)) (hZlm : Measurable Zlim)
      (hZlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Z N ω) atTop (𝓝 (Zlim ω))) (L : StrongDual ℝ E) :
      Tendsto (fun N ↦ charFunDual (P.map (Z N)) L) atTop (𝓝 (charFunDual (P.map Zlim) L)) := by
    have heq {W : Ω → E} (hW : Measurable W) :
        charFunDual (P.map W) L = ∫ ω, Complex.exp (((L (W ω) : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hW.aemeasurable (by fun_prop)]
    rw [heq hZlm]; simp_rw [fun N ↦ heq (hZm N)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by fun_prop : Measurable fun x : E ↦
        Complex.exp (((L x : ℝ) : ℂ) * Complex.I)).comp (hZm N) |>.aestronglyMeasurable)
      (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hZlim] with ω hω
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp ((L.continuous.tendsto _).comp hω)).mul_const _)
  have hY_ind (M : ℕ) : iIndepFun (Y M) P := by
    rw [iIndepFun_iff_charFunDual_pi fun i ↦ (hY_meas M i).aemeasurable]; intro L
    exact tendsto_nhds_unique (hcf (E := Fin d → Fin n → ℝ)
        (fun N ↦ measurable_pi_iff.mpr fun i ↦ hR_meas M N i)
        (measurable_pi_iff.mpr fun i ↦ hY_meas M i)
        (.of_forall fun ω ↦ tendsto_pi_nhds.mpr fun i ↦ hlim_N M i ω) L)
      ((tendsto_finsetProd _ fun i _ ↦ hcf (fun N ↦ hR_meas M N i) (hY_meas M i)
        (.of_forall (hlim_N M i)) (L.comp (.single ℝ (fun _ ↦ Fin n → ℝ) i))).congr fun N ↦
        ((iIndepFun_iff_charFunDual_pi fun i ↦ (hR_meas M N i).aemeasurable).mp
          (hR_ind M N) L).symm)
  have hlim_M (i : Fin d) : ∀ᵐ ω ∂P, Tendsto (fun M ↦ Y M i ω) atTop (𝓝 (X i ω)) := by
    filter_upwards [(hB.coord i).ae_integrableOn_exp_mul_Iic (hlam i),
      ae_fouStationary1DCont_eq (hB.coord i) σ (hlam i)] with ω hint heq
    rw [tendsto_pi_nhds]; intro k
    have hbot : Tendsto (fun M : ℕ ↦ s k - ((M : ℝ) + 1)) atTop atBot :=
      tendsto_atTop_atBot.mpr fun b ↦ ⟨⌈s k - b⌉₊, fun M hM ↦ by
        have hle : s k - b ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
        linarith⟩
    have hlim_int := intervalIntegral_tendsto_integral_Iic (s k) (hint (s k)) hbot
    simpa only [X, Y, heq (s k), fouStationary1D_apply] using
      tendsto_const_nhds.sub (hlim_int.const_mul (σ * lam i))
  rw [iIndepFun_iff_charFunDual_pi fun i ↦ (hX_meas i).aemeasurable]; intro L
  have hlim_all : ∀ᵐ ω ∂P, Tendsto (fun M i ↦ Y M i ω) atTop (𝓝 (fun i ↦ X i ω)) := by
    filter_upwards [ae_all_iff.mpr hlim_M] with ω hω
    exact tendsto_pi_nhds.mpr hω
  exact tendsto_nhds_unique (hcf (E := Fin d → Fin n → ℝ)
      (fun M ↦ measurable_pi_iff.mpr fun i ↦ hY_meas M i)
      (measurable_pi_iff.mpr hX_meas) hlim_all L)
    ((tendsto_finsetProd _ fun i _ ↦ hcf (fun M ↦ hY_meas M i) (hX_meas i) (hlim_M i)
      (L.comp (.single ℝ (fun _ ↦ Fin n → ℝ) i))).congr fun M ↦
      ((iIndepFun_iff_charFunDual_pi fun i ↦ (hY_meas M i).aemeasurable).mp
        (hY_ind M) L).symm)

private lemma indepFun_fouStationary1DCont_pair {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) {i j : Fin d} (hij : i ≠ j) (u v : ℝ) :
    IndepFun (fun ω ↦ (fouStationary1DCont (hB.coord i) σ (hlam i) u ω,
        fouStationary1DCont (hB.coord i) σ (hlam i) v ω))
      (fun ω ↦ (fouStationary1DCont (hB.coord j) σ (hlam j) u ω,
        fouStationary1DCont (hB.coord j) σ (hlam j) v ω)) P := by
  let φ : (Fin 2 → ℝ) → ℝ × ℝ := fun f ↦ (f 0, f 1)
  have hφ : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  exact ((iIndepFun_fouStationary1DCont_fin hB σ hlam ![u, v]).indepFun hij).comp hφ hφ

private lemma integral_fouStationary1DCont_mul {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u v : ℝ) :
    ∫ ω, fouStationary1DCont hB σ hlam u ω * fouStationary1DCont hB σ hlam v ω ∂P =
      fouStationaryCov H σ lam (v - u) := by
  have hae : (fun ω ↦ fouStationary1DCont hB σ hlam u ω * fouStationary1DCont hB σ hlam v ω) =ᵐ[P]
      fun ω ↦ fouStationary1D σ lam B u ω * fouStationary1D σ lam B v ω := by
    filter_upwards [ae_fouStationary1DCont_eq hB σ hlam] with ω hω
    rw [hω u, hω v]
  rw [integral_congr_ae hae]
  exact cov_fouStationary1D_eq hB σ hlam u v

private lemma hasGaussianLaw_fouStationary1DCont_pair {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u v : ℝ) :
    HasGaussianLaw (fun ω ↦ (fouStationary1DCont hB σ hlam u ω,
      fouStationary1DCont hB σ hlam v ω)) P := by
  classical
  let X := fouStationary1DCont hB σ hlam
  let S : Finset ℝ := {u, v}
  let L₁ : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨u, Finset.mem_insert_self u {v}⟩
  let L₂ : (S → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  have heq : (fun ω ↦ (X u ω, X v ω)) = (L₁.prod L₂) ∘ fun ω ↦ S.restrict (fun t ↦ X t ω) := rfl
  rw [heq]
  exact ((isGaussianProcess_fouStationary1DCont hB σ hlam).hasGaussianLaw S).map (L₁.prod L₂)

private lemma memLp_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fouStationary1DCont hB σ hlam t) p P :=
  ((isGaussianProcess_fouStationary1DCont hB σ hlam).hasGaussianLaw_eval t).memLp hp

private lemma memLp_sq_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    MemLp (fun ω ↦ fouStationary1DCont hB σ hlam t ω ^ 2) 2 P := by
  have h4 := memLp_fouStationary1DCont hB σ hlam t 4 ENNReal.ofNat_ne_top
  have h4sum : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact (h4.mul h4 (hpqr := ⟨h4sum⟩)).ae_eq (.of_forall fun ω ↦ by simp [sq])

private lemma integral_fouStationary1DCont_sq_mul_sq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u v : ℝ) :
    ∫ ω, fouStationary1DCont hB σ hlam u ω ^ 2 * fouStationary1DCont hB σ hlam v ω ^ 2 ∂P =
      fouStationaryCov H σ lam 0 ^ 2 + 2 * fouStationaryCov H σ lam (v - u) ^ 2 := by
  have hid := integral_sq_mul_sq_of_centered_gaussian
    (hasGaussianLaw_fouStationary1DCont_pair hB σ hlam u v)
    (integral_fouStationary1DCont hB σ hlam u) (integral_fouStationary1DCont hB σ hlam v)
  rw [integral_sq_fouStationary1DCont_eq hB σ hlam u,
    integral_sq_fouStationary1DCont_eq hB σ hlam v,
    integral_fouStationary1DCont_mul hB σ hlam u v] at hid
  linarith [hid]

end KernelAndMoments

/-! ### 2. O(1 / t) Mean-Square Ergodic Bounds -/

section MeanSquareBounds

private lemma measurable_uncurry_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    Measurable (Function.uncurry (fouStationary1DCont hB σ hlam)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ continuous_fouStationary1DCont hB σ hlam ω)
    (measurable_fouStationary1DCont hB σ hlam)

private lemma intervalIntegral_sq_eq_double {g : ℝ → ℝ} (_hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, g s) ^ 2 = ∫ u in Set.Ioc 0 t, ∫ v in Set.Ioc 0 t, g u * g v := by
  rw [intervalIntegral.integral_of_le ht, sq]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma sq_setIntegral_Ioc_le {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf1 : IntegrableOn f (Set.Ioc 0 T)) (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc 0 T)) :
    (∫ s in Set.Ioc 0 T, f s) ^ 2 ≤ T * ∫ s in Set.Ioc 0 T, f s ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  let μ := volume.restrict (Set.Ioc 0 T)
  let c : ℝ := ∫ s, f s ∂μ
  have h1 : Integrable (fun s ↦ T ^ 2 * f s ^ 2) μ := hf2.const_mul (T ^ 2)
  have h2 : Integrable (fun s ↦ 2 * T * c * f s) μ := hf1.const_mul (2 * T * c)
  have h3 : Integrable (fun _ : ℝ ↦ c ^ 2) μ := integrableOn_const (hs := by simp)
  have hnn : 0 ≤ ∫ s, ((T ^ 2 * f s ^ 2 - 2 * T * c * f s) + c ^ 2) ∂μ :=
    integral_nonneg fun s ↦ by
      dsimp only [Pi.zero_apply]
      have hsq : (0 : ℝ) ≤ (T * f s - c) ^ 2 := sq_nonneg _
      linarith [show (T * f s - c) ^ 2 = T ^ 2 * f s ^ 2 - 2 * T * c * f s + c ^ 2 by ring]
  have hadd1 := integral_add (h1.sub h2) h3
  have hsub1 := integral_sub h1 h2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hadd1 hsub1
  rw [hadd1, hsub1, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hnn
  have hμ : μ.real Set.univ = T := by
    simp [μ, Measure.real, Real.volume_Ioc, hT]
  rw [hμ] at hnn
  have hmain : T * c ^ 2 ≤ T ^ 2 * ∫ s, f s ^ 2 ∂μ := by
    have hc : ∫ s, f s ∂μ = c := rfl
    rw [hc] at hnn
    linarith
  nlinarith [sq_pos_of_pos hT_pos]

private lemma integral_inv_mul_integral_sq_le_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → Ω → ℝ}
    (hg_unc : Measurable (Function.uncurry g))
    (hg_cont : ∀ ω, Continuous (fun s ↦ g s ω))
    (hg_sq_int : ∀ s : ℝ, Integrable (fun ω ↦ g s ω ^ 2) P)
    {M : ℝ} (hM : ∀ s : ℝ, ∫ ω, g s ω ^ 2 ∂P ≤ M)
    {t K : ℝ} (ht : 0 < t)
    (hK_cont : ∀ u : ℝ, Continuous (fun v ↦ ∫ ω, g u ω * g v ω ∂P))
    (hK : ∀ u : ℝ, ∫ v in Set.Ioc 0 t, ∫ ω, g u ω * g v ω ∂P ≤ K) :
    ∫ ω, (t⁻¹ * ∫ s in (0 : ℝ)..t, g s ω) ^ 2 ∂P ≤ K / t := by
  let μ := (volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))
  let F : (ℝ × ℝ) × Ω → ℝ := fun ⟨⟨u, v⟩, ω⟩ ↦ g u ω * g v ω
  have hF_meas : Measurable F :=
    (hg_unc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg_unc.comp (measurable_fst.snd.prodMk measurable_snd))
  have hF_int : Integrable F (μ.prod P) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hslice (uv : ℝ × ℝ) : ∫⁻ ω, ‖F (uv, ω)‖ₑ ∂P ≤ ENNReal.ofReal M := by
      have hpt (ω : Ω) : ‖F (uv, ω)‖ₑ ≤ ENNReal.ofReal ((g uv.1 ω ^ 2 + g uv.2 ω ^ 2) / 2) := by
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (g uv.1 ω + g uv.2 ω), sq_nonneg (g uv.1 ω - g uv.2 ω)]
      refine (lintegral_mono hpt).trans ?_
      have hsum_int : Integrable (fun ω ↦ (g uv.1 ω ^ 2 + g uv.2 ω ^ 2) / 2) P :=
        ((hg_sq_int uv.1).add (hg_sq_int uv.2)).div_const 2
      rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (.of_forall fun _ ↦ by positivity),
        integral_div, integral_add (hg_sq_int uv.1) (hg_sq_int uv.2)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hM uv.1, hM uv.2])
    have hμ_fin : μ Set.univ < ⊤ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    calc ∫⁻ uv, ∫⁻ ω, ‖F (uv, ω)‖ₑ ∂P ∂μ
        ≤ ∫⁻ _uv, ENNReal.ofReal M ∂μ := lintegral_mono hslice
      _ = ENNReal.ofReal M * μ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_fin
  have hLHS_rew : (fun ω ↦ (t⁻¹ * ∫ s in (0 : ℝ)..t, g s ω) ^ 2) =
      fun ω ↦ t⁻¹ ^ 2 * ∫ uv, F (uv, ω) ∂μ := by
    ext ω
    rw [mul_pow, intervalIntegral_sq_eq_double (hg_cont ω) ht.le]
    congr 1
    have hc_prod : Integrable (fun uv : ℝ × ℝ ↦ g uv.1 ω * g uv.2 ω) μ := by
      have hon : IntegrableOn (fun uv : ℝ × ℝ ↦ g uv.1 ω * g uv.2 ω)
          (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) :=
        ((((hg_cont ω).comp continuous_fst).mul
          ((hg_cont ω).comp continuous_snd)).continuousOn.integrableOn_Icc
          (a := ((0 : ℝ), (0 : ℝ))) (b := (t, t))).mono_set
          ((Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self).trans_eq
            (Set.Icc_prod_eq ((0 : ℝ), (0 : ℝ)) (t, t)).symm)
      simpa [IntegrableOn, μ, ← Measure.prod_restrict, Measure.volume_eq_prod] using hon
    exact (integral_prod (fun uv : ℝ × ℝ ↦ g uv.1 ω * g uv.2 ω) hc_prod).symm
  have hFub := integral_integral_swap (f := fun uv ω ↦ F (uv, ω)) hF_int
  rw [hLHS_rew, integral_const_mul, ← hFub, integral_prod _ hF_int.integral_prod_left]
  have hinner_int : IntegrableOn (fun u : ℝ ↦ ∫ v in Set.Ioc 0 t, ∫ ω, F ((u, v), ω) ∂P)
      (Set.Ioc 0 t) := hF_int.integral_prod_left.integral_prod_left
  have _ := hK_cont
  have houter_le : ∫ u in Set.Ioc 0 t, ∫ v in Set.Ioc 0 t, ∫ ω, F ((u, v), ω) ∂P ≤ t * K := by
    calc ∫ u in Set.Ioc 0 t, ∫ v in Set.Ioc 0 t, ∫ ω, F ((u, v), ω) ∂P
        ≤ ∫ _u in Set.Ioc 0 t, K :=
          setIntegral_mono_on hinner_int (integrableOn_const (hs := by simp))
            measurableSet_Ioc fun u _ ↦ hK u
      _ = t * K := by simp [ht.le]
  calc t⁻¹ ^ 2 * ∫ u in Set.Ioc 0 t, ∫ v in Set.Ioc 0 t, ∫ ω, F ((u, v), ω) ∂P
      ≤ t⁻¹ ^ 2 * (t * K) := mul_le_mul_of_nonneg_left houter_le (sq_nonneg _)
    _ = K / t := by field_simp [ht.ne']

/-- **1D diagonal time-average $L^2$ ergodic rate**: for `0 < H ≤ 1 / 2`, `lam > 0`, and `t > 0`,
$$\mathbb{E}\left[\left(\frac{1}{t}\int_0^t \overline{X}_s^2\,\mathrm{d}s - r(0)\right)^2\right]
  \le \frac{4 \int_0^\infty r(x)^2\,\mathrm{d}x}{t}.$$ -/
theorem integral_inv_mul_integral_sq_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    ∫ ω, (t⁻¹ * (∫ s in (0 : ℝ)..t, fouStationary1DCont hB σ hlam s ω ^ 2) -
        fouStationaryCov H σ lam 0) ^ 2 ∂P ≤
      (4 * ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ lam x ^ 2) / t := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := fouStationary1DCont hB σ hlam
  let m : ℝ := fouStationaryCov H σ lam 0
  let g (s : ℝ) (ω : Ω) : ℝ := X s ω ^ 2 - m
  have hg_unc : Measurable (Function.uncurry g) :=
    ((measurable_uncurry_fouStationary1DCont hB σ hlam).pow_const 2).sub measurable_const
  have hg_cont (ω : Ω) : Continuous (fun s ↦ g s ω) :=
    ((continuous_fouStationary1DCont hB σ hlam ω).pow 2).sub continuous_const
  have hg_sq_int (s : ℝ) : Integrable (fun ω ↦ g s ω ^ 2) P :=
    ((memLp_sq_fouStationary1DCont hB σ hlam s).sub (memLp_const m)).integrable_sq
  have hinner (u v : ℝ) : ∫ ω, g u ω * g v ω ∂P = 2 * fouStationaryCov H σ lam (v - u) ^ 2 := by
    have h4 := integral_fouStationary1DCont_sq_mul_sq hB σ hlam u v
    have h2u := integral_sq_fouStationary1DCont_eq hB σ hlam u
    have h2v := integral_sq_fouStationary1DCont_eq hB σ hlam v
    have hi1 : Integrable (fun ω ↦ X u ω ^ 2 * X v ω ^ 2) P :=
      (memLp_sq_fouStationary1DCont hB σ hlam u).integrable_mul
        (memLp_sq_fouStationary1DCont hB σ hlam v)
    have hi2 : Integrable (fun ω ↦ m * X u ω ^ 2) P :=
      ((memLp_fouStationary1DCont hB σ hlam u 2 ENNReal.ofNat_ne_top).integrable_sq).const_mul _
    have hi3 : Integrable (fun ω ↦ m * X v ω ^ 2) P :=
      ((memLp_fouStationary1DCont hB σ hlam v 2 ENNReal.ofNat_ne_top).integrable_sq).const_mul _
    have had1 := integral_sub hi1 hi2
    have had2 := integral_sub (hi1.sub hi2) hi3
    have had3 := integral_add ((hi1.sub hi2).sub hi3) (integrable_const (m ^ 2))
    dsimp only [Pi.add_apply, Pi.sub_apply] at had1 had2 had3
    have hexp : (fun ω ↦ g u ω * g v ω) =
        fun ω ↦ X u ω ^ 2 * X v ω ^ 2 - m * X u ω ^ 2 - m * X v ω ^ 2 + m ^ 2 := by
      ext ω; dsimp only [g]; ring
    rw [hexp, had3, had2, had1, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      probReal_univ, one_mul, h4, h2u, h2v]
    ring
  have hM (s : ℝ) : ∫ ω, g s ω ^ 2 ∂P ≤ 2 * m ^ 2 := by
    have hs := hinner s s; rw [sub_self] at hs
    exact le_of_eq (by simpa only [sq] using hs)
  obtain ⟨hr_int, hr_eq⟩ := integrable_sq_fouStationaryCov_real hH0 hH1 σ hlam
  have hbd_v (u : ℝ) :
      ∫ v in Set.Ioc 0 t, ∫ ω, g u ω * g v ω ∂P ≤
        4 * ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ lam x ^ 2 := by
    simp_rw [hinner u, integral_const_mul]
    have htr : ∫ v in Set.Ioc 0 t, fouStationaryCov H σ lam (v - u) ^ 2 =
        ∫ w in Set.Ioc (-u) (t - u), fouStationaryCov H σ lam w ^ 2 := by
      rw [← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_comp_sub_right (fun w ↦ fouStationaryCov H σ lam w ^ 2) u,
        zero_sub, intervalIntegral.integral_of_le (by linarith)]
    rw [htr]
    have hle := setIntegral_le_integral hr_int (s := Set.Ioc (-u) (t - u))
      (.of_forall fun _ ↦ sq_nonneg _)
    linarith
  have hrew : (fun ω ↦ (t⁻¹ * (∫ s in (0 : ℝ)..t, X s ω ^ 2) - m) ^ 2) =
      fun ω ↦ (t⁻¹ * ∫ s in (0 : ℝ)..t, g s ω) ^ 2 := by
    ext ω
    have hm_eq : ∫ _s in (0 : ℝ)..t, m = t * m := by
      simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hcx : Continuous fun s ↦ X s ω ^ 2 := (continuous_fouStationary1DCont hB σ hlam ω).pow 2
    rw [intervalIntegral.integral_sub (hcx.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t), hm_eq]
    field_simp [ht.ne']
  rw [hrew]
  exact integral_inv_mul_integral_sq_le_of_bound hg_unc hg_cont hg_sq_int hM ht
    (fun u ↦ by
      simp_rw [hinner u]
      exact continuous_const.mul ((continuous_fouStationaryCov hH0 σ lam).comp
        (continuous_id.sub continuous_const) |>.pow 2)) hbd_v

/-- **Off-diagonal time-average $L^2$ ergodic rate**: for `0 < H ≤ 1 / 2`, `i ≠ j`, `lam > 0`,
and `t > 0`, the time-average covariance `(1/t) ∫_0^t X_s^i X_s^j ds` has second moment bounded by
`(∫_0^∞ (r_i(x)^2 + r_j(x)^2) dx) / t`. -/
theorem integral_inv_mul_integral_offDiag_sq_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k)
    {i j : Fin d} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    ∫ ω, (t⁻¹ * ∫ s in (0 : ℝ)..t,
        fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
          fouStationary1DCont (hB.coord j) σ (hlam j) s ω) ^ 2 ∂P ≤
      (∫ x in Ioi (0 : ℝ),
        fouStationaryCov H σ (lam i) x ^ 2 + fouStationaryCov H σ (lam j) x ^ 2) / t := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Xi := fouStationary1DCont (hB.coord i) σ (hlam i)
  let Xj := fouStationary1DCont (hB.coord j) σ (hlam j)
  let g (s : ℝ) (ω : Ω) : ℝ := Xi s ω * Xj s ω
  have hg_unc : Measurable (Function.uncurry g) :=
    (measurable_uncurry_fouStationary1DCont (hB.coord i) σ (hlam i)).mul
      (measurable_uncurry_fouStationary1DCont (hB.coord j) σ (hlam j))
  have hg_cont (ω : Ω) : Continuous (fun s ↦ g s ω) :=
    (continuous_fouStationary1DCont (hB.coord i) σ (hlam i) ω).mul
      (continuous_fouStationary1DCont (hB.coord j) σ (hlam j) ω)
  have hg_sq_int (s : ℝ) : Integrable (fun ω ↦ g s ω ^ 2) P :=
    (memLp_sq_fouStationary1DCont (hB.coord i) σ (hlam i) s).integrable_mul
      (memLp_sq_fouStationary1DCont (hB.coord j) σ (hlam j) s) |>.congr
      (.of_forall fun ω ↦ by simp only [g, Pi.mul_apply]; ring)
  have hinner (u v : ℝ) :
      ∫ ω, g u ω * g v ω ∂P =
        fouStationaryCov H σ (lam i) (v - u) * fouStationaryCov H σ (lam j) (v - u) := by
    have hind_uv : IndepFun (fun ω ↦ Xi u ω * Xi v ω) (fun ω ↦ Xj u ω * Xj v ω) P :=
      (indepFun_fouStationary1DCont_pair hB σ hlam hij u v).comp
        continuous_mul.measurable continuous_mul.measurable
    have hmi : Integrable (fun ω ↦ Xi u ω * Xi v ω) P :=
      (memLp_fouStationary1DCont (hB.coord i) σ (hlam i) u 2 ENNReal.ofNat_ne_top).integrable_mul
        (memLp_fouStationary1DCont (hB.coord i) σ (hlam i) v 2 ENNReal.ofNat_ne_top)
    have hmj : Integrable (fun ω ↦ Xj u ω * Xj v ω) P :=
      (memLp_fouStationary1DCont (hB.coord j) σ (hlam j) u 2 ENNReal.ofNat_ne_top).integrable_mul
        (memLp_fouStationary1DCont (hB.coord j) σ (hlam j) v 2 ENNReal.ofNat_ne_top)
    rw [show (fun ω ↦ g u ω * g v ω) = fun ω ↦ (Xi u ω * Xi v ω) * (Xj u ω * Xj v ω) by
        ext ω; dsimp only [g]; ring,
      IndepFun.integral_fun_mul_eq_mul_integral hind_uv hmi.aestronglyMeasurable
        hmj.aestronglyMeasurable,
      integral_fouStationary1DCont_mul (hB.coord i) σ (hlam i) u v,
      integral_fouStationary1DCont_mul (hB.coord j) σ (hlam j) u v]
  let m₂ : ℝ := fouStationaryCov H σ (lam i) 0 * fouStationaryCov H σ (lam j) 0
  have hM (s : ℝ) : ∫ ω, g s ω ^ 2 ∂P ≤ m₂ := by
    have hs := hinner s s; rw [sub_self] at hs
    exact le_of_eq (by simpa only [sq] using hs)
  obtain ⟨hri_int, hri_eq⟩ := integrable_sq_fouStationaryCov_real hH0 hH1 σ (hlam i)
  obtain ⟨hrj_int, hrj_eq⟩ := integrable_sq_fouStationaryCov_real hH0 hH1 σ (hlam j)
  have hbd_v (u : ℝ) :
      ∫ v in Set.Ioc 0 t, ∫ ω, g u ω * g v ω ∂P ≤
        ∫ x in Ioi (0 : ℝ),
          fouStationaryCov H σ (lam i) x ^ 2 + fouStationaryCov H σ (lam j) x ^ 2 := by
    simp_rw [hinner u]
    let phi (w : ℝ) : ℝ :=
      (fouStationaryCov H σ (lam i) w ^ 2 + fouStationaryCov H σ (lam j) w ^ 2) / 2
    have hphi_int : Integrable phi := (hri_int.add hrj_int).div_const 2
    have hphi_real : ∫ w : ℝ, phi w =
        ∫ x in Ioi (0 : ℝ),
          fouStationaryCov H σ (lam i) x ^ 2 + fouStationaryCov H σ (lam j) x ^ 2 := by
      simp only [phi]
      rw [integral_div, integral_add hri_int hrj_int, hri_eq, hrj_eq,
        show ((2 * ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ (lam i) x ^ 2) +
            2 * ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ (lam j) x ^ 2) / 2 =
          (∫ x in Ioi (0 : ℝ), fouStationaryCov H σ (lam i) x ^ 2) +
            ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ (lam j) x ^ 2 by ring,
        ← integral_add (integrableOn_sq_fouStationaryCov_Ioi_of_le_half hH0 hH1 σ (hlam i))
          (integrableOn_sq_fouStationaryCov_Ioi_of_le_half hH0 hH1 σ (hlam j))]
    have hle_phi :
        ∫ v in Set.Ioc 0 t,
            fouStationaryCov H σ (lam i) (v - u) * fouStationaryCov H σ (lam j) (v - u) ≤
          ∫ v in Set.Ioc 0 t, phi (v - u) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun v _ ↦ ?_
      · exact ((continuous_fouStationaryCov hH0 σ (lam i)).comp
          (continuous_id.sub continuous_const)).mul
          ((continuous_fouStationaryCov hH0 σ (lam j)).comp
            (continuous_id.sub continuous_const))
          |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · exact ((hphi_int.comp_sub_right u).integrableOn).mono_set (subset_univ _)
      · dsimp only [phi]
        linarith [sq_nonneg (fouStationaryCov H σ (lam i) (v - u) -
          fouStationaryCov H σ (lam j) (v - u))]
    have htr : ∫ v in Set.Ioc 0 t, phi (v - u) = ∫ w in Set.Ioc (-u) (t - u), phi w := by
      rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_comp_sub_right phi u,
        zero_sub, intervalIntegral.integral_of_le (by linarith)]
    refine hle_phi.trans ?_
    rw [htr, ← hphi_real]
    exact setIntegral_le_integral hphi_int (.of_forall fun w ↦ by dsimp [phi]; positivity)
  exact integral_inv_mul_integral_sq_le_of_bound hg_unc hg_cont hg_sq_int hM ht
    (fun u ↦ by
      simp_rw [hinner u]
      exact ((continuous_fouStationaryCov hH0 σ (lam i)).comp
        (continuous_id.sub continuous_const)).mul
        ((continuous_fouStationaryCov hH0 σ (lam j)).comp
          (continuous_id.sub continuous_const))) hbd_v

end MeanSquareBounds

/-! ### 3. Almost-Sure Convergence via n^2 Borel–Cantelli and Monotonicity Sandwich -/

section StationaryAlmostSure

private lemma measurable_intervalIntegral_prod {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (fun ω ↦ ∫ s in (0 : ℝ)..t, f s ω) := by
  rcases le_or_gt 0 t with ht | ht
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact hf.stronglyMeasurable.integral_prod_left.measurable
  · rw [show (fun ω ↦ ∫ s in (0 : ℝ)..t, f s ω) = fun ω ↦ -(∫ s in Set.Ioc t 0, f s ω) from
      funext fun ω ↦ by rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]]
    exact hf.stronglyMeasurable.integral_prod_left.measurable.neg

private lemma ae_tendsto_nat_sq_zero_of_l2_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℝ → Ω → ℝ} (hAm : ∀ t : ℝ, Measurable (A t))
    (hInt : ∀ n : ℕ, 0 < n → Integrable (fun ω ↦ A ((n : ℝ) ^ 2) ω ^ 2) P)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ n : ℕ, 0 < n → ∫ ω, A ((n : ℝ) ^ 2) ω ^ 2 ∂P ≤ C / ((n : ℝ) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ A ((n : ℝ) ^ 2) ω) atTop (𝓝 0) := by
  let g (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (A (((n + 1 : ℕ) : ℝ) ^ 2) ω ^ 2)
  have hg_m (n : ℕ) : Measurable (g n) :=
    ENNReal.continuous_ofReal.measurable.comp ((hAm _).pow_const 2)
  have hsum_real : Summable (fun n : ℕ ↦ C / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (hs.mul_left C).congr fun n ↦ by push_cast; ring
  have hlt : ∫⁻ ω, (∑' n : ℕ, g n ω) ∂P < ⊤ := by
    rw [lintegral_tsum (fun n ↦ (hg_m n).aemeasurable)]
    calc ∑' n : ℕ, ∫⁻ ω, g n ω ∂P
        ≤ ∑' n : ℕ, ENNReal.ofReal (C / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
          refine tsum_le_tsum fun n ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hInt (n + 1) (Nat.succ_pos n))
            (.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hbd (n + 1) (Nat.succ_pos n))
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
          exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg_m) hlt.ne] with ω hω
  have hlim_en : Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hlim_sq : Tendsto (fun n : ℕ ↦ A (((n + 1 : ℕ) : ℝ) ^ 2) ω ^ 2) atTop (𝓝 0) := by
    have htr := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim_en
    refine htr.congr' (.of_forall fun n ↦ ?_)
    simp [g, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hlim_abs : Tendsto (fun n : ℕ ↦ |A (((n + 1 : ℕ) : ℝ) ^ 2) ω|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hlim_0 : Tendsto (fun n : ℕ ↦ A (((n + 1 : ℕ) : ℝ) ^ 2) ω) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim_abs)
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_0

private lemma floor_sqrt_sq_bounds {t : ℝ} (ht : 1 ≤ t) :
    let n : ℕ := Nat.floor (Real.sqrt t)
    1 ≤ n ∧ ((n : ℝ) ^ 2 ≤ t ∧ t < ((n : ℝ) + 1) ^ 2) := by
  intro n
  have hs_pos : (1 : ℝ) ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hs_pos)
  have hn_le : (n : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
  have hlt_n1 : Real.sqrt t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq1 : (n : ℝ) ^ 2 ≤ t := by
    simpa [Real.sq_sqrt (by linarith : 0 ≤ t)] using
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
  have hsq2 : t < ((n : ℝ) + 1) ^ 2 := by
    simpa [Real.sq_sqrt (by linarith : 0 ≤ t)] using
      pow_lt_pow_left₀ hlt_n1 (Real.sqrt_nonneg t) (by norm_num : (2 : ℕ) ≠ 0)
  exact ⟨hn1, hsq1, hsq2⟩

private lemma tendsto_floor_sqrt_atTop :
    Tendsto (fun t : ℝ ↦ Nat.floor (Real.sqrt t)) atTop atTop :=
  tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop

/-- **1D diagonal almost-sure ergodic limit** for `fouStationary1DCont` (`0 < H ≤ 1 / 2`,
`lam > 0`). -/
theorem ae_tendsto_inv_mul_integral_sq_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ * ∫ s in (0 : ℝ)..t, fouStationary1DCont hB σ hlam s ω ^ 2)
      atTop (𝓝 (fouStationaryCov H σ lam 0)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := fouStationary1DCont hB σ hlam
  let m : ℝ := fouStationaryCov H σ lam 0
  let C : ℝ := 4 * ∫ x in Ioi (0 : ℝ), fouStationaryCov H σ lam x ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
  let A (t : ℝ) (ω : Ω) : ℝ := t⁻¹ * (∫ s in (0 : ℝ)..t, X s ω ^ 2) - m
  have hAm (t : ℝ) : Measurable (A t) :=
    ((measurable_intervalIntegral_prod
      ((measurable_uncurry_fouStationary1DCont hB σ hlam).pow_const 2) t).const_mul _).sub
      measurable_const
  have hInt (n : ℕ) (hn : 0 < n) : Integrable (fun ω ↦ A ((n : ℝ) ^ 2) ω ^ 2) P := by
    have ht : 0 < (n : ℝ) ^ 2 := by positivity
    let μ := volume.restrict (Set.Ioc 0 ((n : ℝ) ^ 2))
    have hunc : Measurable (Function.uncurry fun s ω ↦ X s ω ^ 2 - m) :=
      ((measurable_uncurry_fouStationary1DCont hB σ hlam).pow_const 2).sub measurable_const
    have hg_int : Integrable (Function.uncurry fun s ω ↦ X s ω ^ 2 - m) (μ.prod P) := by
      refine ⟨hunc.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hunc.eNorm.aemeasurable]
      have hbd_s (s : ℝ) : ∫⁻ ω, ‖X s ω ^ 2 - m‖ₑ ∂P ≤ ENNReal.ofReal (|m| + |m|) := by
        have h1 : Integrable (fun ω ↦ |X s ω ^ 2| + |m|) P :=
          ((memLp_fouStationary1DCont hB σ hlam s 2 ENNReal.ofNat_ne_top).integrable_sq.abs).add
            (integrable_const _)
        have hpt (ω : Ω) : ‖X s ω ^ 2 - m‖ₑ ≤ ENNReal.ofReal (|X s ω ^ 2| + |m|) := by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
        refine (lintegral_mono hpt).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ by positivity),
          integral_add (memLp_fouStationary1DCont hB σ hlam s 2
            ENNReal.ofNat_ne_top).integrable_sq.abs (integrable_const _)]
        have hsq : ∫ ω, |X s ω ^ 2| ∂P = m := by
          have hab : (fun ω ↦ |X s ω ^ 2|) = fun ω ↦ X s ω ^ 2 := funext fun ω ↦ abs_sq (X s ω)
          rw [hab]
          exact integral_sq_fouStationary1DCont_eq hB σ hlam s
        rw [hsq, integral_const, smul_eq_mul, probReal_univ, one_mul]
        exact ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self m) le_rfl)
      have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
      calc ∫⁻ s, ∫⁻ ω, ‖X s ω ^ 2 - m‖ₑ ∂P ∂μ
          ≤ ∫⁻ _s, ENNReal.ofReal (|m| + |m|) ∂μ := lintegral_mono hbd_s
        _ = ENNReal.ofReal (|m| + |m|) * μ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_fin
    have hL2 : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m)) 2 P := by
      have hsq_s (s : ℝ) : ∫ ω, (X s ω ^ 2 - m) ^ 2 ∂P = 2 * m ^ 2 := by
        have h4 := integral_fouStationary1DCont_sq_mul_sq hB σ hlam s s
        rw [sub_self] at h4
        have h4i : Integrable (fun ω ↦ X s ω ^ 4) P :=
          ((memLp_sq_fouStationary1DCont hB σ hlam s).integrable_sq).congr
            (.of_forall fun ω ↦ by ring)
        have h2i : Integrable (fun ω ↦ 2 * m * X s ω ^ 2) P :=
          ((memLp_fouStationary1DCont hB σ hlam s 2 ENNReal.ofNat_ne_top).integrable_sq).const_mul _
        have hrew : (fun ω ↦ (X s ω ^ 2 - m) ^ 2) =
            fun ω ↦ (X s ω ^ 4 - 2 * m * X s ω ^ 2) + m ^ 2 := by ext ω; ring
        have had := integral_add (h4i.sub h2i) (integrable_const (m ^ 2))
        have hsb := integral_sub h4i h2i
        dsimp only [Pi.add_apply, Pi.sub_apply] at had hsb
        have h4eq : ∫ ω, X s ω ^ 4 ∂P = ∫ ω, X s ω ^ 2 * X s ω ^ 2 ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by ring)
        rw [hrew, had, hsb, integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_sq_fouStationary1DCont_eq hB σ hlam s, h4eq, h4]
        ring
      have hsq_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 -
        m)) ^ 2) P := by
        refine ⟨(hunc.stronglyMeasurable.integral_prod_left.pow 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hle (ω : Ω) : ‖(∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m)) ^ 2‖ₑ ≤
            ENNReal.ofReal (((n : ℝ) ^ 2) * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 -
              m) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs, abs_sq]
          refine ENNReal.ofReal_le_ofReal ?_
          exact sq_setIntegral_Ioc_le ht.le
            ((((continuous_fouStationary1DCont hB σ hlam ω).pow 2).sub
              continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (((((continuous_fouStationary1DCont hB σ hlam ω).pow 2).sub continuous_const).pow 2)
              |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        have hton : ∫⁻ ω, ENNReal.ofReal (((n : ℝ) ^ 2) *
            ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m) ^ 2) ∂P < ⊤ := by
          have hm2 : Measurable (Function.uncurry fun s ω ↦ (X s ω ^ 2 - m) ^ 2) := hunc.pow_const 2
          have hint2 : Integrable (Function.uncurry fun s ω ↦ (X s ω ^ 2 - m) ^ 2) (μ.prod P) := by
            refine ⟨hm2.aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm2.eNorm.aemeasurable]
            have hslice (s : ℝ) : ∫⁻ ω, ‖(X s ω ^ 2 - m) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal (2 * m ^ 2) := by
              have hi : Integrable (fun ω ↦ (X s ω ^ 2 - m) ^ 2) P :=
                ((memLp_sq_fouStationary1DCont hB σ hlam s).sub (memLp_const m)).integrable_sq
              have hpt (ω : Ω) : ‖(X s ω ^ 2 - m) ^ 2‖ₑ = ENNReal.ofReal ((X s ω ^ 2 - m) ^ 2) := by
                rw [Real.eNorm_eq_ofReal_abs, abs_sq]
              simp_rw [hpt]
              rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _),
                hsq_s s]
            have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
            calc ∫⁻ s, ∫⁻ ω, ‖(X s ω ^ 2 - m) ^ 2‖ₑ ∂P ∂μ
                ≤ ∫⁻ _s, ENNReal.ofReal (2 * m ^ 2) ∂μ := lintegral_mono hslice
              _ = ENNReal.ofReal (2 * m ^ 2) * μ Set.univ := lintegral_const _
              _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_fin
          have hint_ω : Integrable (fun ω ↦ (n : ℝ) ^ 2 *
              ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m) ^ 2) P :=
            (hint2.integral_prod_right).const_mul ((n : ℝ) ^ 2)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_ω (.of_forall fun _ ↦
            mul_nonneg ht.le (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _))]
          exact ENNReal.ofReal_lt_top
        exact (lintegral_mono hle).trans_lt hton
      exact (memLp_two_iff_integrable_sq
        (hunc.stronglyMeasurable.integral_prod_left).aestronglyMeasurable).mpr hsq_int
    have hrew : (fun ω ↦ A ((n : ℝ) ^ 2) ω) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m) := by
      ext ω
      have hm_eq : ∫ _s in (0 : ℝ)..((n : ℝ) ^ 2), m = (n : ℝ) ^ 2 * m := by
        simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hcx : Continuous fun s ↦ X s ω ^ 2 := (continuous_fouStationary1DCont hB σ hlam ω).pow 2
      dsimp only [A]
      rw [← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_sub (hcx.intervalIntegrable 0 _)
          (continuous_const.intervalIntegrable 0 _), hm_eq]
      field_simp [ht.ne']
    have hA_eq : (fun ω ↦ A ((n : ℝ) ^ 2) ω ^ 2) =
        fun ω ↦ (((n : ℝ) ^ 2)⁻¹ * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (X s ω ^ 2 - m)) ^ 2 :=
      funext fun ω ↦ by rw [congrFun hrew ω]
    rw [hA_eq]
    exact (hL2.const_mul _).integrable_sq
  have hbd (n : ℕ) (_hn : 0 < n) : ∫ ω, A ((n : ℝ) ^ 2) ω ^ 2 ∂P ≤ C / ((n : ℝ) ^ 2) := by
    dsimp only [A, C, X, m]
    exact integral_inv_mul_integral_sq_sub_sq_le hH0 hH1 hB σ hlam (t :=
      (n : ℝ) ^ 2) (by positivity)
  filter_upwards [ae_tendsto_nat_sq_zero_of_l2_rate hAm hInt hC hbd] with ω hω
  have hsub : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(n : ℝ) ^ 2, X s ω ^ 2)
      atTop (𝓝 m) := by
    dsimp only [A] at hω
    simpa using hω.add_const m
  let F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, X s ω ^ 2
  have hc_sq : Continuous (fun s ↦ X s ω ^ 2) :=
    (continuous_fouStationary1DCont hB σ hlam ω).pow 2
  have hF_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → F a ≤ F b := by
    intro a b ha hab
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc_sq.intervalIntegrable (μ := volume) 0 a)
      (hc_sq.intervalIntegrable (μ := volume) a b)
    have hnonneg : 0 ≤ ∫ s in a..b, X s ω ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ sq_nonneg _
    change F a + ∫ s in a..b, X s ω ^ 2 = F b at hsplit
    linarith
  have hF_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ F a :=
    intervalIntegral.integral_nonneg (μ := volume) ha fun _ _ ↦ sq_nonneg _
  have hratio_lo : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
    have h : (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) =ᶠ[atTop]
        fun n : ℕ ↦ (1 / (1 + 1 / (n : ℝ))) ^ 2 :=
      eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ by
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    rw [tendsto_congr' h]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    simpa using hlim.pow 2
  have hratio_hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using (hratio_lo.inv₀ one_ne_zero).congr fun n ↦ by rw [inv_div]
  have hlo : Tendsto (fun t : ℝ ↦
      let n := Nat.floor (Real.sqrt t)
      ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) ^ 2)⁻¹ * F ((n : ℝ) ^ 2))) atTop (𝓝 m) := by
    simpa using ((hratio_lo.comp tendsto_floor_sqrt_atTop).mul
      (hsub.comp tendsto_floor_sqrt_atTop))
  have hhi : Tendsto (fun t : ℝ ↦
      let n := Nat.floor (Real.sqrt t)
      (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) *
        ((((n : ℝ) + 1) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2))) atTop (𝓝 m) := by
    have hsub1 : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + 1) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2)) atTop (𝓝 m) := by
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hsub
    simpa using ((hratio_hi.comp tendsto_floor_sqrt_atTop).mul
      (hsub1.comp tendsto_floor_sqrt_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨hn1, hsq1, hsq2⟩ := floor_sqrt_sq_bounds ht
    set n := Nat.floor (Real.sqrt t)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hn1_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have h1 : F ((n : ℝ) ^ 2) ≤ F t := hF_mono hn_pos.le hsq1
    have h2 : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) hsq2.le
    calc ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) ^ 2)⁻¹ * F ((n : ℝ) ^ 2))
        = (((n : ℝ) + 1) ^ 2)⁻¹ * F ((n : ℝ) ^ 2) := by field_simp [hn_pos.ne', hn1_pos.ne']
      _ ≤ t⁻¹ * F ((n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 (hF_nn hn_pos.le)
      _ ≤ t⁻¹ * F t := mul_le_mul_of_nonneg_left h1 (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨hn1, hsq1, hsq2⟩ := floor_sqrt_sq_bounds ht
    set n := Nat.floor (Real.sqrt t)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hn1_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have h1 : F t ≤ F (((n : ℝ) + 1) ^ 2) := hF_mono (by linarith) hsq2.le
    have h2 : t⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ hn_pos hsq1
    calc t⁻¹ * F t
        ≤ t⁻¹ * F (((n : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (hF_nn hn1_pos.le)
      _ = (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']

/-- **Off-diagonal almost-sure ergodic limit** for distinct coordinates of `fouStationary1DCont`
(`0 < H ≤ 1 / 2`, `lam > 0`). -/
theorem ae_tendsto_inv_mul_integral_mul_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k)
    {i j : Fin d} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
        t⁻¹ * ∫ s in (0 : ℝ)..t,
          fouStationary1DCont (hB.coord i) σ (hlam i) s ω *
            fouStationary1DCont (hB.coord j) σ (hlam j) s ω)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Xi := fouStationary1DCont (hB.coord i) σ (hlam i)
  let Xj := fouStationary1DCont (hB.coord j) σ (hlam j)
  let C : ℝ := ∫ x in Ioi (0 : ℝ),
    fouStationaryCov H σ (lam i) x ^ 2 + fouStationaryCov H σ (lam j) x ^ 2
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  let A (t : ℝ) (ω : Ω) : ℝ := t⁻¹ * ∫ s in (0 : ℝ)..t, Xi s ω * Xj s ω
  have hAm (t : ℝ) : Measurable (A t) :=
    (measurable_intervalIntegral_prod
      ((measurable_uncurry_fouStationary1DCont (hB.coord i) σ (hlam i)).mul
        (measurable_uncurry_fouStationary1DCont (hB.coord j) σ (hlam j))) t).const_mul _
  have hInt (n : ℕ) (hn : 0 < n) : Integrable (fun ω ↦ A ((n : ℝ) ^ 2) ω ^ 2) P := by
    have ht : 0 < (n : ℝ) ^ 2 := by positivity
    let μ := volume.restrict (Set.Ioc 0 ((n : ℝ) ^ 2))
    have hunc : Measurable (Function.uncurry fun s ω ↦ Xi s ω * Xj s ω) :=
      (measurable_uncurry_fouStationary1DCont (hB.coord i) σ (hlam i)).mul
        (measurable_uncurry_fouStationary1DCont (hB.coord j) σ (hlam j))
    have hind_pt (s : ℝ) : IndepFun (Xi s) (Xj s) P :=
      (indepFun_fouStationary1DCont_pair hB σ hlam hij s s).comp measurable_fst measurable_fst
    have hg_sq_int (s : ℝ) : Integrable (fun ω ↦ (Xi s ω * Xj s ω) ^ 2) P :=
      (memLp_sq_fouStationary1DCont (hB.coord i) σ (hlam i) s).integrable_mul
        (memLp_sq_fouStationary1DCont (hB.coord j) σ (hlam j) s) |>.congr
        (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
    have hsq_s (s : ℝ) :
        ∫ ω, (Xi s ω * Xj s ω) ^ 2 ∂P =
          fouStationaryCov H σ (lam i) 0 * fouStationaryCov H σ (lam j) 0 := by
      have hsq_ind : IndepFun (fun ω ↦ Xi s ω ^ 2) (fun ω ↦ Xj s ω ^ 2) P :=
        (hind_pt s).comp (continuous_pow 2).measurable (continuous_pow 2).measurable
      have hmi := (memLp_fouStationary1DCont (hB.coord i) σ (hlam i) s 2
        ENNReal.ofNat_ne_top).integrable_sq
      have hmj := (memLp_fouStationary1DCont (hB.coord j) σ (hlam j) s 2
        ENNReal.ofNat_ne_top).integrable_sq
      rw [show (fun ω ↦ (Xi s ω * Xj s ω) ^ 2) = fun ω ↦ Xi s ω ^ 2 * Xj s ω ^ 2 by ext ω; ring,
        IndepFun.integral_fun_mul_eq_mul_integral hsq_ind hmi.aestronglyMeasurable
          hmj.aestronglyMeasurable,
        integral_sq_fouStationary1DCont_eq (hB.coord i) σ (hlam i) s,
        integral_sq_fouStationary1DCont_eq (hB.coord j) σ (hlam j) s]
    have hm2 : Measurable (Function.uncurry fun s ω ↦ (Xi s ω * Xj s ω) ^ 2) := hunc.pow_const 2
    let M₂ := fouStationaryCov H σ (lam i) 0 * fouStationaryCov H σ (lam j) 0
    have hint2 : Integrable (Function.uncurry fun s ω ↦ (Xi s ω * Xj s ω) ^ 2) (μ.prod P) := by
      refine ⟨hm2.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm2.eNorm.aemeasurable]
      have hslice (s : ℝ) : ∫⁻ ω, ‖(Xi s ω * Xj s ω) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal M₂ := by
        have hi := hg_sq_int s
        have hpt (ω : Ω) : ‖(Xi s ω * Xj s ω) ^ 2‖ₑ = ENNReal.ofReal ((Xi s ω * Xj s ω) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs, abs_sq]
        simp_rw [hpt]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _), hsq_s s]
      have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
      calc ∫⁻ s, ∫⁻ ω, ‖(Xi s ω * Xj s ω) ^ 2‖ₑ ∂P ∂μ
          ≤ ∫⁻ _s, ENNReal.ofReal M₂ ∂μ := lintegral_mono hslice
        _ = ENNReal.ofReal M₂ * μ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_fin
    have hsq_int :
        Integrable (fun ω ↦ (∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), Xi s ω * Xj s ω) ^ 2) P := by
      refine ⟨(hunc.stronglyMeasurable.integral_prod_left.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle (ω : Ω) : ‖(∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), Xi s ω * Xj s ω) ^ 2‖ₑ ≤
          ENNReal.ofReal
            (((n : ℝ) ^ 2) * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (Xi s ω * Xj s ω) ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hc := ((continuous_fouStationary1DCont (hB.coord i) σ (hlam i) ω).mul
          (continuous_fouStationary1DCont (hB.coord j) σ (hlam j) ω))
        exact sq_setIntegral_Ioc_le ht.le
          (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          ((hc.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      have hint_ω : Integrable (fun ω ↦
          (n : ℝ) ^ 2 * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (Xi s ω * Xj s ω) ^ 2) P :=
        (hint2.integral_prod_right).const_mul ((n : ℝ) ^ 2)
      have hton : ∫⁻ ω, ENNReal.ofReal (((n : ℝ) ^ 2) *
          ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), (Xi s ω * Xj s ω) ^ 2) ∂P < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_ω (.of_forall fun _ ↦
          mul_nonneg ht.le (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _))]
        exact ENNReal.ofReal_lt_top
      exact (lintegral_mono hle).trans_lt hton
    have hrew : (fun ω ↦ A ((n : ℝ) ^ 2) ω) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), Xi s ω * Xj s ω := by
      ext ω; dsimp only [A]; rw [intervalIntegral.integral_of_le ht.le]
    have hA_eq : (fun ω ↦ A ((n : ℝ) ^ 2) ω ^ 2) =
        fun ω ↦ (((n : ℝ) ^ 2)⁻¹ * ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), Xi s ω * Xj s ω) ^ 2 :=
      funext fun ω ↦ by rw [congrFun hrew ω]
    rw [hA_eq]
    exact ((memLp_two_iff_integrable_sq
      (hunc.stronglyMeasurable.integral_prod_left).aestronglyMeasurable).mpr hsq_int
      |>.const_mul _).integrable_sq
  have hbd (n : ℕ) (_hn : 0 < n) : ∫ ω, A ((n : ℝ) ^ 2) ω ^ 2 ∂P ≤ C / ((n : ℝ) ^ 2) :=
    integral_inv_mul_integral_offDiag_sq_le hH0 hH1 hB σ hlam hij (by positivity)
  filter_upwards [ae_tendsto_nat_sq_zero_of_l2_rate hAm hInt hC hbd,
    ae_tendsto_inv_mul_integral_sq_fouStationary1DCont hH0 hH1 (hB.coord i) σ (hlam i),
    ae_tendsto_inv_mul_integral_sq_fouStationary1DCont hH0 hH1 (hB.coord j) σ (hlam j)]
    with ω hsub hlim_i hlim_j
  let G (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Xi s ω * Xj s ω
  let Fi (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Xi s ω ^ 2
  let Fj (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Xj s ω ^ 2
  have hci : Continuous (fun s ↦ Xi s ω) := continuous_fouStationary1DCont (hB.coord i) σ (hlam i) ω
  have hcj : Continuous (fun s ↦ Xj s ω) := continuous_fouStationary1DCont (hB.coord j) σ (hlam j) ω
  have hcg : Continuous (fun s ↦ Xi s ω * Xj s ω) := hci.mul hcj
  have hmi : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * Fi ((n : ℝ) ^ 2)) atTop
      (𝓝 (fouStationaryCov H σ (lam i) 0)) :=
    hlim_i.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
  have hmj : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * Fj ((n : ℝ) ^ 2)) atTop
      (𝓝 (fouStationaryCov H σ (lam j) 0)) :=
    hlim_j.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
  have hdiff_lim {F : ℝ → ℝ} {m : ℝ}
      (hF : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * F ((n : ℝ) ^ 2)) atTop (𝓝 m)) :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ 2)⁻¹ * (F (((n : ℝ) + 1) ^ 2) - F ((n : ℝ) ^ 2))) atTop (𝓝 0) := by
    have hF1 : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2)))
        atTop (𝓝 (1 * m)) := by
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
        have h : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) =ᶠ[atTop]
            fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ 2 :=
          eventually_ge_atTop (1 : ℕ) |>.mono fun k hk ↦ by
            field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]
        rw [tendsto_congr' h]
        have hlim : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa using hlim.pow 2
      have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ * F (((n : ℝ) + 1) ^ 2))
          atTop (𝓝 m) := by
        simpa [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hF
      exact hrat.mul h1
    have hsub_lim := hF1.sub hF
    rw [one_mul, sub_self] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hn1_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    field_simp [hn_pos.ne', hn1_pos.ne']
  have hbound_t : Tendsto (fun t : ℝ ↦
      ((Nat.floor (Real.sqrt t) : ℝ) ^ 2)⁻¹ * |G ((Nat.floor (Real.sqrt t) : ℝ) ^ 2)| +
        (2⁻¹ * (((Nat.floor (Real.sqrt t) : ℝ) ^ 2)⁻¹ *
          (Fi (((Nat.floor (Real.sqrt t) : ℝ) + 1) ^ 2) - Fi ((Nat.floor (Real.sqrt t) : ℝ) ^ 2)) +
          ((Nat.floor (Real.sqrt t) : ℝ) ^ 2)⁻¹ *
          (Fj (((Nat.floor (Real.sqrt t) : ℝ) + 1) ^ 2) - Fj ((Nat.floor (Real.sqrt t) : ℝ) ^ 2)))))
      atTop (𝓝 0) := by
    have hG_abs : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * |G ((n : ℝ) ^ 2)|) atTop (𝓝 0) := by
      have h := hsub.abs
      simpa only [abs_zero] using h.congr' (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ by
        dsimp only [A, G]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹)])
    have h0 := (hG_abs.add (((hdiff_lim hmi).add (hdiff_lim hmj)).const_mul 2⁻¹)).comp
      tendsto_floor_sqrt_atTop
    simpa only [Function.comp_def, add_zero, mul_zero] using h0
  refine squeeze_zero_norm' ?_ hbound_t
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  obtain ⟨hn1, hsq1, hsq2⟩ := floor_sqrt_sq_bounds ht
  set n := Nat.floor (Real.sqrt t)
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hG_split : G t - G ((n : ℝ) ^ 2) = ∫ s in (n : ℝ) ^ 2..t, Xi s ω * Xj s ω :=
    (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hcg.intervalIntegrable (μ := volume) 0 ((n : ℝ) ^ 2))
      (hcg.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) t))).symm
  have havg_cont : Continuous (fun s ↦ (Xi s ω ^ 2 + Xj s ω ^ 2) / 2) :=
    ((hci.pow 2).add (hcj.pow 2)).div_const 2
  have hdiff_bd : |G t - G ((n : ℝ) ^ 2)| ≤
      2⁻¹ * ((Fi (((n : ℝ) + 1) ^ 2) - Fi ((n : ℝ) ^ 2)) +
        (Fj (((n : ℝ) + 1) ^ 2) - Fj ((n : ℝ) ^ 2))) := by
    rw [hG_split]
    have habs_int : |∫ s in (n : ℝ) ^ 2..t, Xi s ω * Xj s ω| ≤
        ∫ s in (n : ℝ) ^ 2..t, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 := by
      calc |∫ s in (n : ℝ) ^ 2..t, Xi s ω * Xj s ω|
          ≤ ∫ s in (n : ℝ) ^ 2..t, |Xi s ω * Xj s ω| :=
            intervalIntegral.abs_integral_le_integral_abs hsq1
        _ ≤ ∫ s in (n : ℝ) ^ 2..t, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 := by
            refine intervalIntegral.integral_mono_on hsq1
              (hcg.abs.intervalIntegrable (μ := volume) _ _)
              (havg_cont.intervalIntegrable (μ := volume) _ _)
              fun s _ ↦ ?_
            rw [abs_le]; constructor <;>
              nlinarith [sq_nonneg (Xi s ω + Xj s ω), sq_nonneg (Xi s ω - Xj s ω)]
    have hmono : ∫ s in (n : ℝ) ^ 2..t, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 ≤
        ∫ s in (n : ℝ) ^ 2..((n : ℝ) + 1) ^ 2, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (havg_cont.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) t)
        (havg_cont.intervalIntegrable (μ := volume) t (((n : ℝ) + 1) ^ 2))
      have hnn : 0 ≤ ∫ s in t..((n : ℝ) + 1) ^ 2, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 :=
        intervalIntegral.integral_nonneg hsq2.le fun _ _ ↦ by positivity
      linarith
    have hsplit_sum :
        ∫ s in (n : ℝ) ^ 2..((n : ℝ) + 1) ^ 2, (Xi s ω ^ 2 + Xj s ω ^ 2) / 2 =
          2⁻¹ * ((Fi (((n : ℝ) + 1) ^ 2) - Fi ((n : ℝ) ^ 2)) +
            (Fj (((n : ℝ) + 1) ^ 2) - Fj ((n : ℝ) ^ 2))) := by
      have hci2 : Continuous fun s ↦ Xi s ω ^ 2 := hci.pow 2
      have hcj2 : Continuous fun s ↦ Xj s ω ^ 2 := hcj.pow 2
      have hFi : ∫ s in (n : ℝ) ^ 2..((n : ℝ) + 1) ^ 2, Xi s ω ^ 2 =
          Fi (((n : ℝ) + 1) ^ 2) - Fi ((n : ℝ) ^ 2) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hci2.intervalIntegrable (μ := volume) (0 : ℝ) ((n : ℝ) ^ 2))
          (hci2.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
        dsimp only [Fi]
        linarith
      have hFj : ∫ s in (n : ℝ) ^ 2..((n : ℝ) + 1) ^ 2, Xj s ω ^ 2 =
          Fj (((n : ℝ) + 1) ^ 2) - Fj ((n : ℝ) ^ 2) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hcj2.intervalIntegrable (μ := volume) (0 : ℝ) ((n : ℝ) ^ 2))
          (hcj2.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
        dsimp only [Fj]
        linarith
      have hadd_int := intervalIntegral.integral_add
        (hci2.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
        (hcj2.intervalIntegrable (μ := volume) ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
      rw [intervalIntegral.integral_div, hadd_int, hFi, hFj]
      ring
    exact habs_int.trans (hmono.trans_eq hsplit_sum)
  have hm := mul_le_mul_of_nonneg_left hdiff_bd (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < t))]
  calc t⁻¹ * |G t|
      ≤ ((n : ℝ) ^ 2)⁻¹ * |G t| :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hn_pos hsq1) (abs_nonneg _)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (|G ((n : ℝ) ^ 2)| + |G t - G ((n : ℝ) ^ 2)|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |G t| = |G ((n : ℝ) ^ 2) + (G t - G ((n : ℝ) ^ 2))| := by ring_nf
          _ ≤ |G ((n : ℝ) ^ 2)| + |G t - G ((n : ℝ) ^ 2)| := abs_add_le _ _
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * |G ((n : ℝ) ^ 2)| +
          (2⁻¹ * (((n : ℝ) ^ 2)⁻¹ * (Fi (((n : ℝ) + 1) ^ 2) - Fi ((n : ℝ) ^ 2)) +
            ((n : ℝ) ^ 2)⁻¹ * (Fj (((n : ℝ) + 1) ^ 2) - Fj ((n : ℝ) ^ 2)))) := by
        linarith

end StationaryAlmostSure

end Papers.arxiv_1803_11039
