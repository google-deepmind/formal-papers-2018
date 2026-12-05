module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Liming Wu, "Large deviations for
   empirical measures of mean-field Gibbs measures", arXiv:1804.02071,
   https://arxiv.org/abs/1804.02071, DOI: https://doi.org/10.1016/j.spa.2019.01.008. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1804_02071.EntropyIdentification
public import Papers.arxiv_1804_02071.WassersteinLDP

/-!
# Concrete Joint-Hypothesis Witnesses for Theorems 2.4 and 2.8

Unconditional, non-degenerate joint-hypothesis instantiations of Theorem 2.4 (including Eq. (2.13))
and Theorem 2.8 from Wei Liu and Liming Wu, *Large deviations for empirical measures of mean-field
Gibbs measures* (`arXiv:1804.02071v2`), proven under standard Lean axioms.

## Main declarations

- `hasLDP_rawGibbsEmpiricalLaw_coulomb3D`,
  `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_coulomb3D`: Theorem 2.4 (weak-topology LDP and
  Eq. (2.13)) for the 3D Coulomb gas under Gaussian confinement.
- `hasLDP_rawGibbsEmpiricalLaw_dysonLog2D`,
  `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_dysonLog2D`: Theorem 2.4 (weak-topology LDP
  and Eq. (2.13)) for the 2D Dyson logarithmic gas under Gaussian confinement.
- `threeBodyCoulombPotential`, `interactionHypothesisA1_threeBodyCoulomb3D`,
  `hasLDP_rawGibbsEmpiricalLaw_threeBodyCoulomb3D`,
  `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_threeBodyCoulomb3D`,
  `hasLDP_wassersteinGibbsEmpiricalLaw_threeBodyCoulomb3D`: genuine many-body (`N = 3`)
  instantiation on `EuclideanSpace ℝ (Fin 3)` combining the 3D Coulomb pair interaction with a
  strictly positive, bounded, permutation-symmetric 3-body interaction under Gaussian confinement,
  witnessing both Theorem 2.4 and Theorem 2.8 (`1 ≤ p < 2`).
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory.WassersteinSanov

/-! ### 1. Theorem 2.4 Witnesses: 3D Coulomb Gas and 2D Dyson Logarithmic Gas -/

/-- **3D Coulomb Gas (Theorem 2.4)**: joint non-vacuous instantiation of Theorem 2.4 for the
raw confining Gibbs measure on `EuclideanSpace ℝ (Fin 3)` with Gaussian confinement
`V(x) = ‖x‖^2 / 2` and Coulomb pair potential `W^{(2)}(x, y) = ‖x - y‖⁻¹`. -/
theorem hasLDP_rawGibbsEmpiricalLaw_coulomb3D :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
      if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
        (rawGibbsMeasure volume (gaussianConfinement 3) (rieszPairPotential 1 1) n).map
          empiricalMeasureOfFintype
      else 0)
      (gibbsRateFunction (gaussianConfiningProb 3) (rieszPairPotential 1 1)) ∧
      IsGoodRateFunction
        (gibbsRateFunction (gaussianConfiningProb 3) (rieszPairPotential 1 1)) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3))
      (rieszPairPotential 1 1) :=
    gaussianConfiningProb_def 3 ▸ interactionHypothesisA1_coulomb3D
  simpa only [← gaussianConfiningProb_def] using
    hasLDP_rawGibbsEmpiricalLaw_natInvSpeed volume (gaussianConfinement_ne_bot 3)
      (measurable_gaussianConfinement 3) (confiningNorm_gaussianConfinement_ne_zero 3)
      (confiningNorm_gaussianConfinement_ne_top 3) le_rfl hA1

/-- **3D Coulomb Gas (Eq. (2.13))**: relative-entropy identification of Theorem 2.4 for the raw
confining 3D Coulomb Gibbs measure evaluated at `ν = gaussianConfiningProb 3`. -/
theorem tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_coulomb3D :
    Tendsto (fun n : ℕ ↦ (natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦
          (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3))))
          (rawGibbsMeasure volume (gaussianConfinement 3) (rieszPairPotential 1 1) n))
      atTop
      (𝓝 (gibbsRateFunction (gaussianConfiningProb 3) (rieszPairPotential 1 1)
        (gaussianConfiningProb 3))) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3))
      (rieszPairPotential 1 1) :=
    gaussianConfiningProb_def 3 ▸ interactionHypothesisA1_coulomb3D
  have hac : (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3))) ≪
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3) : Measure (EuclideanSpace ℝ (Fin 3))) :=
    gaussianConfiningProb_def 3 ▸ Measure.AbsolutelyContinuous.rfl
  have hneg : HasIntegrableNegPart (rieszPairPotential 1 1) (gaussianConfiningProb 3) :=
    interactionHypothesisA1_coulomb3D.hasIntegrableNegPart_of_klDiv_lt_top (by simp)
  simpa only [← gaussianConfiningProb_def] using
    tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure volume (gaussianConfinement_ne_bot 3)
      (measurable_gaussianConfinement 3) (confiningNorm_gaussianConfinement_ne_zero 3)
      (confiningNorm_gaussianConfinement_ne_top 3) le_rfl hA1 hac hneg

/-- **2D Dyson Log Gas (Theorem 2.4)**: joint non-vacuous instantiation of Theorem 2.4 for the
raw confining Gibbs measure on `EuclideanSpace ℝ (Fin 2)` with Gaussian confinement
`V(x) = ‖x‖^2 / 2` and logarithmic pair potential `W^{(2)}(x, y) = -log ‖x - y‖`. -/
theorem hasLDP_rawGibbsEmpiricalLaw_dysonLog2D :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
      if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
        (rawGibbsMeasure volume (gaussianConfinement 2) (logPairPotential 1) n).map
          empiricalMeasureOfFintype
      else 0)
      (gibbsRateFunction (gaussianConfiningProb 2) (logPairPotential 1)) ∧
      IsGoodRateFunction
        (gibbsRateFunction (gaussianConfiningProb 2) (logPairPotential 1)) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 2)
        (confiningNorm_gaussianConfinement_ne_zero 2)
        (confiningNorm_gaussianConfinement_ne_top 2))
      (logPairPotential 1) :=
    gaussianConfiningProb_def 2 ▸ interactionHypothesisA1_dysonLog2D
  simpa only [← gaussianConfiningProb_def] using
    hasLDP_rawGibbsEmpiricalLaw_natInvSpeed volume (gaussianConfinement_ne_bot 2)
      (measurable_gaussianConfinement 2) (confiningNorm_gaussianConfinement_ne_zero 2)
      (confiningNorm_gaussianConfinement_ne_top 2) le_rfl hA1

/-- **2D Dyson Log Gas (Eq. (2.13))**: relative-entropy identification of Theorem 2.4 for the
raw confining 2D Dyson logarithmic Gibbs measure evaluated at `ν = gaussianConfiningProb 2`. -/
theorem tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_dysonLog2D :
    Tendsto (fun n : ℕ ↦ (natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦
          (gaussianConfiningProb 2 : Measure (EuclideanSpace ℝ (Fin 2))))
          (rawGibbsMeasure volume (gaussianConfinement 2) (logPairPotential 1) n))
      atTop
      (𝓝 (gibbsRateFunction (gaussianConfiningProb 2) (logPairPotential 1)
        (gaussianConfiningProb 2))) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 2)
        (confiningNorm_gaussianConfinement_ne_zero 2)
        (confiningNorm_gaussianConfinement_ne_top 2))
      (logPairPotential 1) :=
    gaussianConfiningProb_def 2 ▸ interactionHypothesisA1_dysonLog2D
  have hac : (gaussianConfiningProb 2 : Measure (EuclideanSpace ℝ (Fin 2))) ≪
      (confiningProbMeasure volume (gaussianConfinement 2)
        (confiningNorm_gaussianConfinement_ne_zero 2)
        (confiningNorm_gaussianConfinement_ne_top 2) : Measure (EuclideanSpace ℝ (Fin 2))) :=
    gaussianConfiningProb_def 2 ▸ Measure.AbsolutelyContinuous.rfl
  have hneg : HasIntegrableNegPart (logPairPotential 1) (gaussianConfiningProb 2) :=
    interactionHypothesisA1_dysonLog2D.hasIntegrableNegPart_of_klDiv_lt_top (by simp)
  simpa only [← gaussianConfiningProb_def] using
    tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure volume (gaussianConfinement_ne_bot 2)
      (measurable_gaussianConfinement 2) (confiningNorm_gaussianConfinement_ne_zero 2)
      (confiningNorm_gaussianConfinement_ne_top 2) le_rfl hA1 hac hneg

/-! ### 2. Genuine Many-Body (`N = 3`) Witness on `ℝ^3` for Theorems 2.4 and 2.8 -/

/-- Genuine `N = 3` interaction family on `EuclideanSpace ℝ (Fin 3)` combining the singular 3D
Coulomb pair potential (`k = 2`) with the symmetric, bounded, strictly positive 3-body potential
`(1 + ∑_{i, j} ‖y_i - y_j‖)⁻¹` (`k = 3`). -/
def threeBodyCoulombPotential : InteractionFamily (EuclideanSpace ℝ (Fin 3)) 3 :=
  fun k y ↦
    if k.1 = 2 then
      let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      if x₀ = x₁ then ⊤ else ((‖x₀ - x₁‖⁻¹ : ℝ) : EReal)
    else
      (((1 + ∑ i : Fin k.1, ∑ j : Fin k.1, ‖y i - y j‖)⁻¹ : ℝ) : EReal)

/-- Definitional formula for `threeBodyCoulombPotential`. -/
theorem threeBodyCoulombPotential_def :
    threeBodyCoulombPotential = fun k y ↦
      if k.1 = 2 then
        let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
        let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
        if x₀ = x₁ then ⊤ else ((‖x₀ - x₁‖⁻¹ : ℝ) : EReal)
      else
        (((1 + ∑ i : Fin k.1, ∑ j : Fin k.1, ‖y i - y j‖)⁻¹ : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `threeBodyCoulombPotential`. -/
@[simp] theorem threeBodyCoulombPotential_apply (k : Finset.Icc 2 3)
    (y : Fin k.1 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyCoulombPotential k y =
      if k.1 = 2 then
        if y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ =
            y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ then ⊤
        else ((‖y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ -
          y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩‖⁻¹ : ℝ) : EReal)
      else
        (((1 + ∑ i : Fin k.1, ∑ j : Fin k.1, ‖y i - y j‖)⁻¹ : ℝ) : EReal) := by rfl

private lemma threeBodyCoulombPotential_two_eq (hm : 2 ∈ Finset.Icc 2 3)
    (y : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyCoulombPotential ⟨2, hm⟩ y = rieszPairPotential 1 1 ⟨2, by simp⟩ y := by
  rw [threeBodyCoulombPotential_apply, rieszPairPotential_apply,
    ite_eq_left_iff.2 fun h ↦ (h rfl).elim,
    ite_eq_left_iff.2 fun h ↦ (h zero_lt_one).elim]
  split_ifs
  · rfl
  · rw [one_mul, Real.rpow_neg_one]

private lemma threeBodyCoulombPotential_three_eq (hm : 3 ∈ Finset.Icc 2 3)
    (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    threeBodyCoulombPotential ⟨3, hm⟩ y =
      (((1 + ∑ i : Fin 3, ∑ j : Fin 3, ‖y i - y j‖)⁻¹ : ℝ) : EReal) := by
  rw [threeBodyCoulombPotential_apply, ite_eq_right (by decide : ¬ (3 : ℕ) = 2)]

private lemma threeBodyTerm_nonneg {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (1 + ∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖)⁻¹ := by
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  positivity

private lemma threeBodyTerm_le_one {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (1 + ∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖)⁻¹ ≤ 1 := by
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact inv_le_one_of_one_le₀ (by linarith)

/-- **Assumption `(A1)` for `threeBodyCoulombPotential` (`N = 3`)** under Gaussian confinement on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem interactionHypothesisA1_threeBodyCoulomb3D :
    InteractionHypothesisA1 (gaussianConfiningProb 3) threeBodyCoulombPotential := by
  have hA2 := interactionHypothesisA1_coulomb3D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩ y
    rcases (by have := Finset.mem_Icc.1 hm; omega : m = 2 ∨ m = 3) with rfl | rfl
    · rw [threeBodyCoulombPotential_two_eq]
      exact hA2.ne_bot ⟨2, by simp⟩ y
    · rw [threeBodyCoulombPotential_three_eq]
      exact EReal.coe_ne_bot _
  · rintro ⟨m, hm⟩
    rcases (by have := Finset.mem_Icc.1 hm; omega : m = 2 ∨ m = 3) with rfl | rfl
    · rw [isSymmetricKernel_iff]
      intro σ y
      simp only [threeBodyCoulombPotential_two_eq]
      exact (isSymmetricKernel_iff.1 (hA2.symmetric ⟨2, by simp⟩)) σ y
    · rw [isSymmetricKernel_iff]
      intro σ y
      simp only [threeBodyCoulombPotential_three_eq, comp_apply]
      have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖y (σ i) - y (σ j)‖) =
          ∑ i : Fin 3, ∑ j : Fin 3, ‖y i - y j‖ := by
        rw [Equiv.sum_comp σ (fun i ↦ ∑ j : Fin 3, ‖y i - y (σ j)‖)]
        exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ ‖y i - y j‖)
      rw [hsum]
  · rintro ⟨m, hm⟩
    rcases (by have := Finset.mem_Icc.1 hm; omega : m = 2 ∨ m = 3) with rfl | rfl
    · have heq : threeBodyCoulombPotential ⟨2, hm⟩ = rieszPairPotential 1 1 ⟨2, by simp⟩ :=
        funext (threeBodyCoulombPotential_two_eq hm)
      rw [heq]
      exact hA2.measurable ⟨2, by simp⟩
    · have heq : threeBodyCoulombPotential ⟨3, hm⟩ = fun y ↦
          (((1 + ∑ i : Fin 3, ∑ j : Fin 3, ‖y i - y j‖)⁻¹ : ℝ) : EReal) :=
        funext (threeBodyCoulombPotential_three_eq hm)
      rw [heq]
      exact (measurable_const.add
        (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_norm.comp
              ((measurable_pi_apply i).sub (measurable_pi_apply j)))).inv.coe_real_ereal
  · obtain ⟨ν, hkl, hpos2⟩ := hA2.exists_finite_pos_entropy
    refine ⟨ν, hkl, ?_⟩
    rintro ⟨m, hm⟩
    rcases (by have := Finset.mem_Icc.1 hm; omega : m = 2 ∨ m = 3) with rfl | rfl
    · have heq : threeBodyCoulombPotential ⟨2, hm⟩ = rieszPairPotential 1 1 ⟨2, by simp⟩ :=
        funext (threeBodyCoulombPotential_two_eq hm)
      rw [heq]
      exact hpos2 ⟨2, by simp⟩
    · calc ∫⁻ y, potPos (threeBodyCoulombPotential ⟨3, hm⟩) y
              ∂(Measure.pi fun _ : Fin 3 ↦ (ν : Measure (EuclideanSpace ℝ (Fin 3))))
          ≤ ∫⁻ _ : Fin 3 → EuclideanSpace ℝ (Fin 3), (1 : ℝ≥0∞)
              ∂(Measure.pi fun _ : Fin 3 ↦ (ν : Measure (EuclideanSpace ℝ (Fin 3)))) := by
            refine lintegral_mono fun y ↦ ?_
            rw [potPos_of_eq_coe (threeBodyCoulombPotential_three_eq hm y),
              max_eq_left (threeBodyTerm_nonneg y), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (threeBodyTerm_le_one y)
        _ < ∞ := by simp
  · rintro ⟨m, hm⟩ lam hlam
    rcases (by have := Finset.mem_Icc.1 hm; omega : m = 2 ∨ m = 3) with rfl | rfl
    · have heq : threeBodyCoulombPotential ⟨2, hm⟩ = rieszPairPotential 1 1 ⟨2, by simp⟩ :=
        funext (threeBodyCoulombPotential_two_eq hm)
      rw [heq]
      exact hA2.exp_integrable_neg ⟨2, by simp⟩ lam hlam
    · have hneg0 (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
          potNeg (threeBodyCoulombPotential ⟨3, hm⟩) y = 0 := by
        rw [potNeg_of_eq_coe (threeBodyCoulombPotential_three_eq hm y),
          max_eq_right (neg_nonpos.2 (threeBodyTerm_nonneg y))]
      simp [hneg0]

/-- **3-Body Coulomb Gas (`N = 3`, Theorem 2.4)**: joint non-vacuous instantiation of Theorem
2.4 for the raw confining `N = 3` Gibbs measure on `EuclideanSpace ℝ (Fin 3)` under Gaussian
confinement. -/
theorem hasLDP_rawGibbsEmpiricalLaw_threeBodyCoulomb3D :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
      if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
        (rawGibbsMeasure volume (gaussianConfinement 3) threeBodyCoulombPotential n).map
          empiricalMeasureOfFintype
      else 0)
      (gibbsRateFunction (gaussianConfiningProb 3) threeBodyCoulombPotential) ∧
      IsGoodRateFunction
        (gibbsRateFunction (gaussianConfiningProb 3) threeBodyCoulombPotential) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3))
      threeBodyCoulombPotential :=
    gaussianConfiningProb_def 3 ▸ interactionHypothesisA1_threeBodyCoulomb3D
  simpa only [← gaussianConfiningProb_def] using
    hasLDP_rawGibbsEmpiricalLaw_natInvSpeed volume (gaussianConfinement_ne_bot 3)
      (measurable_gaussianConfinement 3) (confiningNorm_gaussianConfinement_ne_zero 3)
      (confiningNorm_gaussianConfinement_ne_top 3) (by decide : 2 ≤ 3) hA1

/-- **3-Body Coulomb Gas (`N = 3`, Eq. (2.13))**: relative-entropy identification of Theorem
2.4 for the raw confining `N = 3` Gibbs measure evaluated at `ν = gaussianConfiningProb 3`. -/
theorem tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_threeBodyCoulomb3D :
    Tendsto (fun n : ℕ ↦ (natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦
          (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3))))
          (rawGibbsMeasure volume (gaussianConfinement 3) threeBodyCoulombPotential n))
      atTop
      (𝓝 (gibbsRateFunction (gaussianConfiningProb 3) threeBodyCoulombPotential
        (gaussianConfiningProb 3))) := by
  have hA1 : InteractionHypothesisA1
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3))
      threeBodyCoulombPotential :=
    gaussianConfiningProb_def 3 ▸ interactionHypothesisA1_threeBodyCoulomb3D
  have hac : (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3))) ≪
      (confiningProbMeasure volume (gaussianConfinement 3)
        (confiningNorm_gaussianConfinement_ne_zero 3)
        (confiningNorm_gaussianConfinement_ne_top 3) : Measure (EuclideanSpace ℝ (Fin 3))) :=
    gaussianConfiningProb_def 3 ▸ Measure.AbsolutelyContinuous.rfl
  have hneg : HasIntegrableNegPart threeBodyCoulombPotential (gaussianConfiningProb 3) :=
    interactionHypothesisA1_threeBodyCoulomb3D.hasIntegrableNegPart_of_klDiv_lt_top (by simp)
  simpa only [← gaussianConfiningProb_def] using
    tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure volume (gaussianConfinement_ne_bot 3)
      (measurable_gaussianConfinement 3) (confiningNorm_gaussianConfinement_ne_zero 3)
      (confiningNorm_gaussianConfinement_ne_top 3) (by decide : 2 ≤ 3) hA1 hac hneg

/-- **3-Body Coulomb Gas in `W_p` (`N = 3`, `1 ≤ p < 2`, Theorem 2.8)**: joint non-vacuous
instantiation of Theorem 2.8 for `threeBodyCoulombPotential` under Gaussian confinement on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem hasLDP_wassersteinGibbsEmpiricalLaw_threeBodyCoulomb3D (p : ℝ) [Fact (1 ≤ p)]
    (hp2 : p < 2) :
    HasLDP atTop (gibbsSpeed 3)
        (wassersteinGibbsEmpiricalLaw (ENNReal.ofReal p) 3
          (gaussianConfiningProb 3 : Measure (EuclideanSpace ℝ (Fin 3)))
          threeBodyCoulombPotential)
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 3) threeBodyCoulombPotential) ∧
      IsGoodRateFunction
        (wassersteinGibbsRateFunction (ENNReal.ofReal p)
          (gaussianConfiningProb 3) threeBodyCoulombPotential) :=
  hasLDP_wassersteinGibbsEmpiricalLaw p (by decide : 2 ≤ 3) (gaussianConfiningProb 3)
    interactionHypothesisA1_threeBodyCoulomb3D
    ⟨0, fun _ hlam ↦ lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top
      (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)) hp2 0 hlam⟩

end Papers.arxiv_1804_02071
