module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04636.ConvolutionDecay
public import Papers.arxiv_1806_04636.KernelEquivalence

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Support

/-!
# Projection Ball Estimates (Lemma 4.3)

Formalization of Lemma 4.3 from Bilel Selmi, *Multifractal dimensions for projections of
measures* (`arXiv:1806.04636v2`, `main.tex`, lines 1139–1154),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 4.3 (1)** (`ae_rpow_radialConv_le_measure_projectedClosedBall`): for every `P ∈ G_{n,m}`,
  `μ`-a.e. `x`, and small `r > 0`, `r ^ ε * radialConv μ m r x ≤ μ_P(B(π_P x, r))`.
- **Counterexamples to literal Lemma 4.3 (2)** (`not_exists_lemma4_3_part2_dirac`,
  `dirac_counterexample_lemma4_3_part2`, `support_counterexample_lemma4_3_part2`): the literal
  `∀ᵐ V, ∀ x ∈ ℝⁿ` quantifier order fails already for `n = 2`, `m = 1`, `μ = δ₀`, `ε = 1/2`, and
  even when restricted to `x ∈ μ.support` (`μ = (1/2) δ₀ + (1/2) μ_B`).
- **Repaired Lemma 4.3 (2)** (`[FN, Lemma 2.1]`): fixed-`x`
  (`ae_measure_projectedClosedBall_le_rpow_radialConv`) and Fubini `(γ_{n,m} ⊗ ν)`-a.e.
  (`ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv`) versions.

## Source correspondence

- Lemma 4.3 (1) (`main.tex:1142-1147`):
  `ae_rpow_radialConv_le_measure_projectedClosedBall`.
- Lemma 4.3 (2) counterexamples (`main.tex:1148-1152`): `not_exists_lemma4_3_part2_dirac`,
  `dirac_counterexample_lemma4_3_part2`, `support_counterexample_lemma4_3_part2`.
- Lemma 4.3 (2) sharp repairs (`[FN, Lemma 2.1]`):
  `ae_measure_projectedClosedBall_le_rpow_radialConv`,
  `ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv`.

## Formalization notes

Lemma 4.3 (2) (`main.tex:1148-1152`) quantifies `∀ x ∈ ℝⁿ` inside `∀ᵐ V ∂γ_{n,m}`, which
fails for every `V` with `m < n` whenever `x ∈ Vᗮ \ {0}` and `0` carries point mass
(`dirac_counterexample_lemma4_3_part2`, and on `μ.support` in
`support_counterexample_lemma4_3_part2`). The sharp repairs place `∀ x` outside `∀ᵐ V`
(`ae_measure_projectedClosedBall_le_rpow_radialConv`) or apply Fubini
(`ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv`). See `README.md`
(`## Formalization Notes`, item 3).
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

section ProjectionBallEstimate

/-! ### 1. Auxiliary Kernel, Isometry, and Positivity Lemmas -/

private lemma radialKernel_antitone_norm {n₁ n₂ : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin n₁)} {y : EuclideanSpace ℝ (Fin n₂)} (h : ‖x‖ ≤ ‖y‖) :
    radialKernel m r y ≤ radialKernel m r x := by
  rw [radialKernel_def, radialKernel_def]
  by_cases hy : ‖y‖ ≤ r <;> by_cases hx : ‖x‖ ≤ r
  · simp [hy, hx]
  · exact False.elim (hx (h.trans hy))
  · have hny : 0 < ‖y‖ := lt_of_le_of_lt hr (lt_of_not_ge hy)
    simp only [hy, ↓reduceIte, hx]
    exact pow_le_one₀ (div_nonneg hr hny.le) ((div_le_one hny).mpr (lt_of_not_ge hy).le)
  · have hnx : 0 < ‖x‖ := lt_of_le_of_lt hr (lt_of_not_ge hx)
    simp only [hy, ↓reduceIte, hx]
    exact pow_le_pow_left₀ (div_nonneg hr (hnx.trans_le h).le)
      (div_le_div_of_nonneg_left hr hnx h) m

private noncomputable def subspaceIsometryEquiv {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    grassmannSubspace P ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((stdOrthonormalBasis ℝ (grassmannSubspace P)).reindex
    (finCongr (finrank_grassmannSubspace P))).repr

/-- Doubling inequality for the radial convolution kernel `\phi_{2r}^m ≤ 2^m \phi_r^m`. -/
theorem radialKernel_double_le {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialKernel m (2 * r) x ≤ 2 ^ m * radialKernel m r x := by
  rw [radialKernel_def, radialKernel_def]
  by_cases h2 : ‖x‖ ≤ 2 * r <;> by_cases h1 : ‖x‖ ≤ r
  · simp only [h2, ↓reduceIte, h1, mul_one]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  · have hnx : 0 < ‖x‖ := lt_of_le_of_lt hr (lt_of_not_ge h1)
    have h1le : 1 ≤ 2 * r / ‖x‖ := (one_le_div hnx).mpr h2
    simp only [h2, ↓reduceIte, h1]
    calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
      _ ≤ (2 * r / ‖x‖) ^ m := pow_le_pow_left₀ zero_le_one h1le m
      _ = 2 ^ m * (r / ‖x‖) ^ m := by rw [mul_div_assoc, mul_pow]
  · exact False.elim (h2 (h1.trans (by linarith)))
  · simp only [h2, ↓reduceIte, h1]
    rw [mul_div_assoc, mul_pow]

/-- Doubling inequality for the radial convolution `μ * \phi_{2r}^m ≤ 2^m (μ * \phi_r^m)`. -/
theorem radialConv_double_le {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    radialConv μ m (2 * r) x ≤ 2 ^ m * radialConv μ m r x := by
  rw [radialConv_def, radialConv_def, ← integral_const_mul]
  exact integral_mono (integrable_radialKernel_sub μ m (by linarith) x)
    ((integrable_radialKernel_sub μ m hr x).const_mul (2 ^ m))
    fun y ↦ radialKernel_double_le m hr (x - y)

/-- Strict positivity of `radialConv μ m r x` for any probability measure `μ` and `r > 0`. -/
theorem radialConv_pos {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (m : ℕ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    0 < radialConv μ m r x := by
  rw [radialConv_def, integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ radialKernel_nonneg m hr.le (x - y))
    (integrable_radialKernel_sub μ m hr.le x)]
  have hsupp : Function.support (fun y ↦ radialKernel m r (x - y)) = Set.univ := by
    refine eq_univ_of_forall fun y ↦ ne_of_gt ?_
    dsimp only; rw [radialKernel_def]; split_ifs with h
    · exact zero_lt_one
    · exact pow_pos (div_pos hr (lt_trans hr (lt_of_not_ge h))) m
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-! ### 2. Lemma 4.3(1): Lower Bound on Projected Ball Measures -/

/-- **Lemma 4.3 (1)** (`main.tex:1142-1147`): for every `P ∈ G_{n,m}`, `μ`-almost
every `x`, and sufficiently small `r > 0`,
`r ^ ε * radialConv μ m r x ≤ (projectedMeasure μ P).real (closedBall (orthProjMap P x) r)`. -/
theorem ae_rpow_radialConv_le_measure_projectedClosedBall {n m : ℕ} (hm1 : 1 ≤ m)
    (_hmn : m ≤ n) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) {ε : ℝ} (hε : 0 < ε)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ^ ε * radialConv μ m r x ≤
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) := by
  let e := subspaceIsometryEquiv P
  let μe : Measure (EuclideanSpace ℝ (Fin m)) := (projectedMeasure μ P).map e
  have hcomp_meas : Measurable (fun x ↦ e (orthProjMap P x)) :=
    e.continuous.measurable.comp (orthProjMap P).continuous.measurable
  have hμe_map : μe = μ.map (fun x ↦ e (orthProjMap P x)) := by
    dsimp [μe]; rw [projectedMeasure_def, Measure.map_map e.continuous.measurable
      (orthProjMap P).continuous.measurable]; rfl
  have : IsProbabilityMeasure μe :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 inferInstance
  have hKe_comp : IsCompact (Measure.support μe) := by
    dsimp [μe]
    rw [Measure.support_map_eq_closure_image (projectedMeasure μ P) Measure.support_mem_ae
      e.continuous, ((support_projectedMeasure μ hK P).2.image e.continuous).isClosed.closure_eq]
    exact (support_projectedMeasure μ hK P).2.image e.continuous
  have hdecay := ae_radialConv_le_rpow_mul_measure_closedBall hm1 le_rfl μe hKe_comp
    (Nat.cast_nonneg m) le_rfl ⟨Set.univ, subset_univ _, isAhlforsRegularSet_univ m⟩
    (half_pos hε)
  have hae : ∀ᵐ x ∂μ, ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      radialConv μe m r (e (orthProjMap P x)) ≤
        c * r ^ (-(ε / 2)) * μe.real (Metric.closedBall (e (orthProjMap P x)) r) := by
    refine ae_of_ae_map (p := fun z ↦ ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        radialConv μe m r z ≤ c * r ^ (-(ε / 2)) * μe.real (Metric.closedBall z r))
      hcomp_meas.aemeasurable ?_
    rwa [← hμe_map]
  filter_upwards [hae] with x ⟨c, hc_pos, hrc⟩
  let r₀ : ℝ := (c⁻¹) ^ (2 / ε)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (inv_pos.mpr hc_pos) (2 / ε)
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos, hrc] with r hr hrc_r
  have hr_pos : 0 < r := hr.1
  have hconv : radialConv μ m r x ≤ radialConv μe m r (e (orthProjMap P x)) := by
    have hmap_int : radialConv μe m r (e (orthProjMap P x)) =
        ∫ y, radialKernel m r (e (orthProjMap P x) - e (orthProjMap P y)) ∂μ := by
      rw [radialConv_def, hμe_map]
      exact integral_map hcomp_meas.aemeasurable ((measurable_radialKernel m r).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    rw [radialConv_def, hmap_int]
    have hint_e : Integrable (fun y ↦ radialKernel m r (e (orthProjMap P x) - e (orthProjMap P y)))
        μ := by
      refine Integrable.of_bound
        (((measurable_radialKernel m r).comp
          (measurable_const.sub hcomp_meas)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (radialKernel_nonneg m hr_pos.le _)]
      exact radialKernel_le_one m hr_pos.le _
    refine integral_mono (integrable_radialKernel_sub μ m hr_pos.le x) hint_e fun y ↦ ?_
    refine radialKernel_antitone_norm m hr_pos.le ?_
    have hdist : ‖e (orthProjMap P x) - e (orthProjMap P y)‖ = ‖P.1 (x - y)‖ := by
      rw [← dist_eq_norm, e.isometry.dist_eq, dist_orthProjMap]
    rw [hdist]
    exact (P.1.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_one_of_mem_projectionGrassmannian P.2))
  have hball_eq : μe.real (Metric.closedBall (e (orthProjMap P x)) r) =
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) := by
    dsimp [μe]
    rw [Measure.real, Measure.real,
      Measure.map_apply e.continuous.measurable measurableSet_closedBall]
    congr 2; ext u
    simp only [Set.mem_preimage, Metric.mem_closedBall, e.isometry.dist_eq]
  have hc_le : c * r ^ (ε / 2) ≤ 1 := by
    have hr₀_eq : r₀ ^ (ε / 2) = c⁻¹ := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hc_pos.le),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one]
    calc c * r ^ (ε / 2) ≤ c * r₀ ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr_pos.le hr.2.le (half_pos hε).le) hc_pos.le
      _ = 1 := by rw [hr₀_eq, mul_inv_cancel₀ hc_pos.ne']
  calc r ^ ε * radialConv μ m r x
      ≤ r ^ ε * radialConv μe m r (e (orthProjMap P x)) :=
        mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hr_pos.le ε)
    _ ≤ r ^ ε * (c * r ^ (-(ε / 2)) * μe.real (Metric.closedBall (e (orthProjMap P x)) r)) :=
        mul_le_mul_of_nonneg_left hrc_r (Real.rpow_nonneg hr_pos.le ε)
    _ = (c * r ^ (ε / 2)) * μe.real (Metric.closedBall (e (orthProjMap P x)) r) := by
        rw [← mul_assoc, mul_left_comm (r ^ ε), ← Real.rpow_add hr_pos,
          show ε + -(ε / 2) = ε / 2 by ring]
    _ ≤ 1 * μe.real (Metric.closedBall (e (orthProjMap P x)) r) :=
        mul_le_mul_of_nonneg_right hc_le measureReal_nonneg
    _ = (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) := by
        rw [one_mul, hball_eq]

/-! ### 3. Counterexamples to Literal Lemma 4.3(2) -/

private lemma exists_unit_mem_orthogonal_grassmannSubspace {n m : ℕ} (hmn : m < n)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ P.1 x = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (grassmannSubspace P)
  rw [finrank_grassmannSubspace P, finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ (grassmannSubspace P)ᗮ := by omega
  have : Nontrivial (grassmannSubspace P)ᗮ := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : (grassmannSubspace P)ᗮ)
  have hv_ne0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
  · rw [map_smul, ← starProjection_grassmannSubspace P, Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv_mem, Submodule.coe_zero,
      smul_zero]

private lemma radialConv_dirac_zero_unit {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    radialConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) m r x = r ^ m := by
  rw [radialConv_def, integral_dirac (fun y ↦ radialKernel m r (x - y)) 0, sub_zero,
    radialKernel_def]
  have hnot : ¬ ‖x‖ ≤ r := by rw [hx]; exact not_le.mpr hr.2
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hx, div_one]

/-- Counterexample showing no subspace `P ∈ G_{2,1}` satisfies the literal uniform-in-`x`
assertion of Lemma 4.3(2) (`main.tex:1148-1152`) for `μ = Measure.dirac 0` and
`ε = 1/2`. -/
theorem not_exists_lemma4_3_part2_dirac :
    ¬ ∃ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (projectedMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) P).real
            (Metric.closedBall (orthProjMap P x) r) ≤
          r ^ (-(1 / 2 : ℝ)) *
            radialConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 r x := by
  rintro ⟨P, hP⟩
  obtain ⟨x, hx_norm, hx_proj⟩ :=
    exists_unit_mem_orthogonal_grassmannSubspace (by decide : 1 < 2) P
  obtain ⟨r, hle, hr⟩ := ((hP x).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hLHS : (projectedMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) P).real
      (Metric.closedBall (orthProjMap P x) r) = 1 := by
    rw [projectedMeasure_real_closedBall, Measure.real]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {y | ‖P.1 (y - x)‖ ≤ r} := by
      simp [hx_proj, hr.1.le]
    rw [Measure.dirac_apply_of_mem h0]; simp
  have hRHS : r ^ (-(1 / 2 : ℝ)) *
      radialConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 r x = r ^ (1 / 2 : ℝ) := by
    rw [radialConv_dirac_zero_unit hx_norm hr, pow_one]
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr.1]; congr 1; norm_num
  rw [hLHS, hRHS] at hle
  exact (Real.rpow_lt_one hr.1.le hr.2 (by norm_num : (0 : ℝ) < 1 / 2)).not_ge hle

/-- Disproof of the literal `γ_{2,1}`-a.e. universal-in-`x` statement of Lemma 4.3(2)
(`main.tex:1148-1152`) for `μ = Measure.dirac 0` and `ε = 1/2`. -/
theorem dirac_counterexample_lemma4_3_part2 :
    ¬ ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (projectedMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) P).real
            (Metric.closedBall (orthProjMap P x) r) ≤
          r ^ (-(1 / 2 : ℝ)) *
            radialConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 r x :=
  fun h ↦ not_exists_lemma4_3_part2_dirac h.exists

/-- Even restricting `x` to `μ.support` does not rescue the `∀ᵐ V, ∀ x` quantifier order in
Lemma 4.3(2) (`main.tex:1148-1152`), as witnessed by `μ = (1/2) δ₀ + (1/2) μ_B` on
the closed unit disk `B ⊆ ℝ²`. -/
theorem support_counterexample_lemma4_3_part2 :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      (¬ ∃ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
        ∀ x ∈ μ.support, ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
            r ^ (-(1 / 2 : ℝ)) * radialConv μ 1 r x) ∧
      ¬ ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
        ∀ x ∈ μ.support, ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
            r ^ (-(1 / 2 : ℝ)) * radialConv μ 1 r x := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := (volume B)⁻¹ • volume.restrict B
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • μ₀
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 one_pos
  have hB_top : volume B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    dsimp [μ₀]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hB_pos.ne' hB_top.ne]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, hμ₀_univ, mul_one, ENNReal.add_halves 1]⟩
  have hsupp_eq : μ.support = B := by
    refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_closedBall ?_) ?_
    · rw [mem_ae_iff]; dsimp [μ, μ₀]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_closedBall.compl,
        Set.indicator_of_notMem (by simp), mul_zero, zero_add,
        smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall.compl,
        compl_inter_self, measure_empty, mul_zero, mul_zero]
    · intro x hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
      have hx_cl : x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
      obtain ⟨y, hyU₀, hyB⟩ := mem_closure_iff.mp hx_cl U₀ hU₀_open hxU₀
      have hvol_pos : 0 < volume (U₀ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (hU₀_open.inter isOpen_ball).measure_pos volume ⟨y, hyU₀, hyB⟩
      have hμ₀_pos : 0 < μ₀ U := by
        refine lt_of_lt_of_le ?_ (measure_mono hU₀_sub)
        dsimp [μ₀]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hU₀_open.measurableSet]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hB_top.ne) (hvol_pos.trans_le
          (measure_mono (inter_subset_inter_right U₀ ball_subset_closedBall))).ne'
      dsimp [μ]; rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hμ₀_pos.ne') le_add_self
  have hno : ¬ ∃ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x ∈ μ.support, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
          r ^ (-(1 / 2 : ℝ)) * radialConv μ 1 r x := by
    rintro ⟨P, hP⟩
    obtain ⟨x, hx_norm, hx_proj⟩ :=
      exists_unit_mem_orthogonal_grassmannSubspace (by decide : 1 < 2) P
    have hx_supp : x ∈ μ.support := by rw [hsupp_eq]; simp [B, hx_norm]
    obtain ⟨r, hle, hr⟩ :=
      ((hP x hx_supp).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 9))).exists
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    have hLHS : 1 / 2 ≤ (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) := by
      rw [projectedMeasure_real_closedBall, Measure.real]
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {y | ‖P.1 (y - x)‖ ≤ r} := by
        simp [hx_proj, hr.1.le]
      have hlow : (1 / 2 : ℝ≥0∞) ≤ μ {y | ‖P.1 (y - x)‖ ≤ r} := by
        dsimp [μ]; rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem h0, mul_one]
        exact le_self_add
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]] at hlow
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hlow
    have hμ₀_ball : ∀ {u : ℝ}, 0 ≤ u → μ₀.real (Metric.closedBall x u) ≤ u ^ 2 := fun {u} hu ↦ by
      rw [Measure.real]
      refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ₀ _) (sq_nonneg u)).mp ?_
      dsimp [μ₀]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall]
      calc (volume B)⁻¹ * volume (Metric.closedBall x u ∩ B)
          ≤ (volume B)⁻¹ * volume (Metric.closedBall x u) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
        _ = (volume B)⁻¹ * (ENNReal.ofReal (u ^ 2) * volume B) := by
            rw [Measure.addHaar_closedBall' volume x hu, finrank_euclideanSpace_fin]
        _ = ENNReal.ofReal (u ^ 2) := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel hB_pos.ne' hB_top.ne, mul_one]
    have hμ₀_conv : radialConv μ₀ 1 r x ≤ 2 * r := by
      rw [radialConv_eq_integral_Ioi μ₀ le_rfl hr.1 x, Nat.cast_one, one_mul, pow_one]
      let f : ℝ → ℝ := fun u ↦ u ^ (-((1 : ℝ) + 1)) * μ₀.real (closedBall x u)
      have hp : -((1 : ℝ) + 1) < -1 := by norm_num
      have hmeas_b : Measurable fun u : ℝ ↦ μ₀.real (Metric.closedBall x u) :=
        (measurable_measure_prodMk_left (ν := μ₀)
          (isClosed_le (continuous_snd.dist continuous_const)
            continuous_fst).measurableSet).ennreal_toReal
      have hint_main : IntegrableOn f (Set.Ioi r) := by
        refine ((integrableOn_Ioi_rpow_of_lt hp hr.1).mul_const (μ₀.real Set.univ)).mono'
          ((measurable_id.pow_const _).mul hmeas_b).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hr.1.trans hu).le _)
          measureReal_nonneg)]
        exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
          (Real.rpow_nonneg (hr.1.trans hu).le _)
      have hsplit : Set.Ioi r = Set.Ioc r 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi hr1.le).symm
      have hint1 : IntegrableOn f (Set.Ioc r 1) := hint_main.mono_set (hsplit ▸ subset_union_left)
      have hint2 : IntegrableOn f (Set.Ioi 1) := hint_main.mono_set (hsplit ▸ subset_union_right)
      have hIoc : ∫ u in Set.Ioc r 1, f u ≤ 1 := by
        calc ∫ u in Set.Ioc r 1, f u ≤ ∫ _ in Set.Ioc r 1, (1 : ℝ) := by
              refine setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun u hu ↦ ?_
              have hu0 : 0 < u := hr.1.trans hu.1
              calc f u ≤ u ^ (-((1 : ℝ) + 1)) * u ^ 2 :=
                    mul_le_mul_of_nonneg_left (hμ₀_ball hu0.le) (Real.rpow_nonneg hu0.le _)
                _ = 1 := by
                    rw [show -((1 : ℝ) + 1) = -2 by norm_num, Real.rpow_neg hu0.le,
                      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                    exact inv_mul_cancel₀ (pow_ne_zero 2 hu0.ne')
          _ = 1 - r := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hr1.le]
          _ ≤ 1 := by linarith [hr.1]
      have hIoi : ∫ u in Set.Ioi 1, f u ≤ 1 := by
        calc ∫ u in Set.Ioi 1, f u ≤ ∫ u in Set.Ioi 1, u ^ (-((1 : ℝ) + 1)) := by
              refine setIntegral_mono_on hint2 (integrableOn_Ioi_rpow_of_lt hp zero_lt_one)
                measurableSet_Ioi fun u hu ↦ mul_le_of_le_one_right
                  (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
                  ((measureReal_mono (subset_univ _)).trans_eq (by simp))
          _ = 1 := by rw [integral_Ioi_rpow_of_lt hp zero_lt_one]; norm_num
      have hsum_int : ∫ u in Set.Ioi r, f u ≤ 2 := by
        rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_int hr.1.le).trans_eq (mul_comm r 2)
    have hμ_conv : radialConv μ 1 r x ≤ (3 / 2 : ℝ) * r := by
      have hhalf_lt : (1 / 2 : ℝ≥0∞) < ⊤ := by
        rw [one_div]; exact ENNReal.inv_lt_top.mpr zero_lt_two
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) :=
        ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hhalf_lt⟩
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • μ₀) :=
        ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hhalf_lt⟩
      rw [radialConv_def]
      change ∫ y, radialKernel 1 r (x - y) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
          (1 / 2 : ℝ≥0∞) • μ₀) ≤ (3 / 2 : ℝ) * r
      rw [integral_add_measure (integrable_radialKernel_sub _ 1 hr.1.le x)
          (integrable_radialKernel_sub _ 1 hr.1.le x),
        integral_smul_measure, integral_smul_measure,
        show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, smul_eq_mul, smul_eq_mul,
        ← radialConv_def, ← radialConv_def, radialConv_dirac_zero_unit hx_norm ⟨hr.1, hr1⟩,
        pow_one]
      linarith
    have hRHS : r ^ (-(1 / 2 : ℝ)) * radialConv μ 1 r x < 1 / 2 := by
      have hsqrt : r ^ (1 / 2 : ℝ) < 1 / 3 := by
        rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hr.2])
      have hr_eq : r ^ (-(1 / 2 : ℝ)) * r = r ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr.1]; congr 1; norm_num
      calc r ^ (-(1 / 2 : ℝ)) * radialConv μ 1 r x
          ≤ r ^ (-(1 / 2 : ℝ)) * ((3 / 2 : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hμ_conv (Real.rpow_nonneg hr.1.le _)
        _ = (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by rw [← hr_eq]; ring
        _ < 1 / 2 := by linarith
    linarith
  exact ⟨μ, hμ_prob, hsupp_eq ▸ isCompact_closedBall 0 1, hno, fun h ↦ hno h.exists⟩

/-! ### 4. Repaired Lemma 4.3(2): Fixed-x and Fubini (γ_{n,m} ⊗ ν)-a.e. Bounds -/

private lemma measurable_projectedMeasure_real_closedBall {n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable fun q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ×
        EuclideanSpace ℝ (Fin n) ↦
      (projectedMeasure μ q.1).real (Metric.closedBall (orthProjMap q.1 q.2) r) := by
  let φ : (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m :=
    fun q ↦ (q.2 - q.1.2, q.1.1)
  have hS_closed : IsClosed (φ ⁻¹' {p | ‖p.2.1 p.1‖ ≤ r}) :=
    (isClosed_pair_norm_apply_le n m r).preimage
      ((continuous_snd.sub (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_fst))
  rw [show (fun q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ×
        EuclideanSpace ℝ (Fin n) ↦
        (projectedMeasure μ q.1).real (Metric.closedBall (orthProjMap q.1 q.2) r)) =
      fun q ↦ (μ (Prod.mk q ⁻¹' (φ ⁻¹' {p | ‖p.2.1 p.1‖ ≤ r}))).toReal from
    funext fun q ↦ by rw [projectedMeasure_real_closedBall, Measure.real]; rfl]
  exact (measurable_measure_prodMk_left (ν := μ) hS_closed.measurableSet).ennreal_toReal

private lemma measurable_radialConv {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] (m : ℕ) (r : ℝ) : Measurable (radialConv μ m r) := by
  have hint : StronglyMeasurable (fun x ↦ ∫ y, radialKernel m r (x - y) ∂μ) :=
    ((measurable_radialKernel m r).comp
      (continuous_fst.sub continuous_snd).measurable).stronglyMeasurable.integral_prod_right'
  rw [show radialConv μ m r = fun x ↦ ∫ y, radialKernel m r (x - y) ∂μ from
    funext fun x ↦ radialConv_def _ _ _ _]
  exact hint.measurable

private lemma lintegral_projectedClosedBall_div_radialConv_le {n m : ℕ} (hmn : m < n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {c₂ : ℝ} (hc₂ : ∀ r > 0, ∀ x, grassmannConv μ m hmn.le r x ≤ c₂ * radialConv μ m r x)
    {ε' : ℝ} {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ P, ENNReal.ofReal (r ^ ε' *
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) /
        radialConv μ m r x) ∂grassmannianMeasure n m hmn.le ≤
      ENNReal.ofReal (c₂ * r ^ ε') := by
  have hconv_pos : 0 < radialConv μ m r x := radialConv_pos μ m hr x
  have hmeas_b : Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) :=
    (measurable_projectedMeasure_real_closedBall μ r).comp (measurable_id.prodMk measurable_const)
  have hint_b : Integrable (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r))
      (grassmannianMeasure n m hmn.le) := by
    refine Integrable.of_bound hmeas_b.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun P ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  have hlint_eq : ∫⁻ P, ENNReal.ofReal
        ((projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r))
        ∂grassmannianMeasure n m hmn.le =
      ENNReal.ofReal (grassmannConv μ m hmn.le r x) := by
    rw [grassmannConv_eq_integral_projectedMeasure μ m hmn.le r x,
      ofReal_integral_eq_lintegral_ofReal hint_b
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  have hfac : (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
        ENNReal.ofReal (r ^ ε' *
          (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) /
          radialConv μ m r x)) =
      fun P ↦ ENNReal.ofReal (r ^ ε' / radialConv μ m r x) *
        ENNReal.ofReal ((projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r)) := by
    funext P
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) hconv_pos.le)]
    congr 1; ring
  rw [hfac, lintegral_const_mul _ hmeas_b.ennreal_ofReal, hlint_eq]
  calc ENNReal.ofReal (r ^ ε' / radialConv μ m r x) * ENNReal.ofReal (grassmannConv μ m hmn.le r x)
      ≤ ENNReal.ofReal (r ^ ε' / radialConv μ m r x) *
          ENNReal.ofReal (c₂ * radialConv μ m r x) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hc₂ r hr x))
    _ = ENNReal.ofReal ((r ^ ε' / radialConv μ m r x) * (c₂ * radialConv μ m r x)) :=
        (ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) hconv_pos.le)).symm
    _ = ENNReal.ofReal (c₂ * r ^ ε') := by
        congr 1; field_simp [hconv_pos.ne']

private lemma eventually_projectedClosedBall_le_of_tsum_lt_top {n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x : EuclideanSpace ℝ (Fin n))
    (hsum : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℝ))) ^ (ε / 2) *
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) ((2 : ℝ) ^ (-(k : ℝ)))) /
        radialConv μ m ((2 : ℝ) ^ (-(k : ℝ))) x) < ⊤) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
        r ^ (-ε) * radialConv μ m r x := by
  let r_ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ))
  let C : ℝ := (∑' k : ℕ, ENNReal.ofReal (r_ k ^ (ε / 2) *
    (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) /
    radialConv μ m (r_ k) x)).toReal + 1
  have hC1 : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  let r₀ : ℝ := min 1 ((C * 2 ^ m) ^ (-(2 / ε)))
  have hr₀_pos : 0 < r₀ :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (mul_pos hC_pos (pow_pos zero_lt_two m)) _)
  refine mem_of_superset (Ioo_mem_nhdsGT hr₀_pos) fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
  have hex : ∃ k : ℕ, r_ (k + 1) < r := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hpow).2 r hr_pos).exists
    refine ⟨k, lt_of_eq_of_lt ?_ hk⟩
    dsimp [r_]
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  classical
  let k := Nat.find hex
  have hk_low : r_ (k + 1) < r := Nat.find_spec hex
  have hk_up : r ≤ r_ k := by
    cases hk0 : k with
    | zero => simpa [r_] using hr1.le
    | succ k' => simpa using le_of_not_gt (Nat.find_min hex (show k' < k by omega))
  have hrk_pos : 0 < r_ k := Real.rpow_pos_of_pos zero_lt_two _
  have hconv_pos : 0 < radialConv μ m (r_ k) x := radialConv_pos μ m hrk_pos x
  have hterm : r_ k ^ (ε / 2) *
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) /
      radialConv μ m (r_ k) x ≤ C := by
    have hle_sum : ENNReal.ofReal (r_ k ^ (ε / 2) *
          (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) /
          radialConv μ m (r_ k) x) ≤ ENNReal.ofReal C := by
      refine (le_tsum (f := fun j : ℕ ↦ ENNReal.ofReal (r_ j ^ (ε / 2) *
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ j)) /
        radialConv μ m (r_ j) x)) k).trans ?_
      rw [← ENNReal.ofReal_toReal hsum.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
    exact (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp hle_sum
  have hball_k : (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) ≤
      C * r_ k ^ (-(ε / 2)) * radialConv μ m (r_ k) x := by
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hrk_pos (ε / 2))).mpr
      ((div_le_iff₀ hconv_pos).mp hterm)
    rwa [div_eq_inv_mul, ← Real.rpow_neg hrk_pos.le, ← mul_assoc, mul_comm _ C] at hdiv
  have hrk_eq : r_ k = 2 * r_ (k + 1) := by
    dsimp [r_]; push_cast
    rw [show -(k : ℝ) = 1 + -((k : ℝ) + 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hconv_up : radialConv μ m (r_ k) x ≤ 2 ^ m * radialConv μ m r x := by
    calc radialConv μ m (r_ k) x = radialConv μ m (2 * r_ (k + 1)) x := by rw [hrk_eq]
      _ ≤ 2 ^ m * radialConv μ m (r_ (k + 1)) x :=
          radialConv_double_le μ m (Real.rpow_pos_of_pos zero_lt_two _).le x
      _ ≤ 2 ^ m * radialConv μ m r x := mul_le_mul_of_nonneg_left
          (radialConv_mono μ m (Real.rpow_pos_of_pos zero_lt_two _).le hk_low.le x)
          (pow_nonneg zero_le_two m)
  have hrpow_rk : r_ k ^ (-(ε / 2)) ≤ r ^ (-(ε / 2)) :=
    Real.rpow_le_rpow_of_nonpos hr_pos hk_up (neg_nonpos.mpr (half_pos hε).le)
  have hC2m_le : C * 2 ^ m ≤ r ^ (-(ε / 2)) := by
    have hr_up : r ≤ (C * 2 ^ m) ^ (-(2 / ε)) := hr.2.le.trans (min_le_right _ _)
    have hrpow : r ^ (ε / 2) ≤ ((C * 2 ^ m) ^ (-(2 / ε))) ^ (ε / 2) :=
      Real.rpow_le_rpow hr_pos.le hr_up (half_pos hε).le
    rw [← Real.rpow_mul (mul_pos hC_pos (pow_pos zero_lt_two m)).le,
      show -(2 / ε) * (ε / 2) = -1 by field_simp [hε.ne'], Real.rpow_neg_one] at hrpow
    rw [Real.rpow_neg hr_pos.le]
    exact le_inv_of_le_inv₀ (Real.rpow_pos_of_pos hr_pos _) hrpow
  calc (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r)
      ≤ (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) :=
        measureReal_mono (closedBall_subset_closedBall hk_up)
    _ ≤ C * r_ k ^ (-(ε / 2)) * radialConv μ m (r_ k) x := hball_k
    _ ≤ C * r ^ (-(ε / 2)) * (2 ^ m * radialConv μ m r x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrpow_rk hC_pos.le) hconv_up
          (radialConv_nonneg μ m hrk_pos.le x)
          (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _))
    _ = (C * 2 ^ m) * r ^ (-(ε / 2)) * radialConv μ m r x := by ring
    _ ≤ (r ^ (-(ε / 2)) * r ^ (-(ε / 2))) * radialConv μ m r x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC2m_le (Real.rpow_nonneg hr_pos.le _))
          (radialConv_nonneg μ m hr_pos.le x)
    _ = r ^ (-ε) * radialConv μ m r x := by rw [← Real.rpow_add hr_pos]; congr 2; ring

private lemma eventually_projectedClosedBall_le_rpow_of_eq {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
        r ^ (-ε) * radialConv μ n r x := by
  have htop : grassmannSubspace P = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_grassmannSubspace P).trans (finrank_euclideanSpace_fin (n := n)).symm)
  have hPid : ∀ v : EuclideanSpace ℝ (Fin n), P.1 v = v := fun v ↦ by
    rw [← starProjection_grassmannSubspace P, htop]
    exact (Submodule.starProjection_eq_self_iff (K := (⊤ : Submodule ℝ _))).mpr Submodule.mem_top
  refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq, projectedMeasure_real_closedBall]
  have hball : μ.real {y | ‖P.1 (y - x)‖ ≤ r} = μ.real (Metric.closedBall x r) := by
    congr 1; ext y; simp [hPid, Metric.mem_closedBall, dist_eq_norm]
  have h1r : 1 ≤ r ^ (-ε) := by
    rw [Real.rpow_neg hr.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hr.1 ε)).mpr (Real.rpow_le_one hr.1.le hr.2.le hε.le)
  calc μ.real {y | ‖P.1 (y - x)‖ ≤ r} = μ.real (Metric.closedBall x r) := hball
    _ ≤ radialConv μ n r x := measure_closedBall_le_radialConv hn le_rfl μ x hr.1
    _ = 1 * radialConv μ n r x := (one_mul _).symm
    _ ≤ r ^ (-ε) * radialConv μ n r x :=
        mul_le_mul_of_nonneg_right h1r (radialConv_nonneg μ n hr.1.le x)

private lemma lintegral_projectedClosedBall_div_radialConv_le_q {n m : ℕ} (hmn : m < n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {c₂ : ℝ} (hc₂ : ∀ r > 0, ∀ x, grassmannConv μ m hmn.le r x ≤ c₂ * radialConv μ m r x)
    {ε : ℝ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ P, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℝ))) ^ (ε / 2) *
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) ((2 : ℝ) ^ (-(k : ℝ)))) /
        radialConv μ m ((2 : ℝ) ^ (-(k : ℝ))) x) ∂grassmannianMeasure n m hmn.le ≤
      ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-(ε / 2))) ^ k) := by
  have hexp : ((2 : ℝ) ^ (-(k : ℝ))) ^ (ε / 2) = ((2 : ℝ) ^ (-(ε / 2))) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le, ← Real.rpow_mul zero_lt_two.le]
    congr 1; ring
  rw [← hexp]
  exact lintegral_projectedClosedBall_div_radialConv_le hmn μ hc₂
    (Real.rpow_pos_of_pos zero_lt_two _) x

private lemma tsum_ofReal_mul_rpow_lt_top {c₂ ε : ℝ} (hc₂ : 0 < c₂) (hε : 0 < ε) :
    ∑' k : ℕ, ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-(ε / 2))) ^ k) < ⊤ := by
  let q : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (half_pos hε))
  have hsum : Summable (fun k : ℕ ↦ c₂ * q ^ k) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left c₂
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hc₂.le (pow_nonneg hq_pos.le k)) hsum]
  exact ENNReal.ofReal_lt_top

/-- **Repaired Lemma 4.3(2), fixed-`x` version (`[FN, Lemma 2.1]`)** (`main.tex:1148-1152`):
for any fixed `x ∈ ℝⁿ`, for `γ_{n,m}`-almost every `P ∈ G_{n,m}` and sufficiently small `r > 0`,
`(projectedMeasure μ P).real (closedBall (orthProjMap P x) r) ≤ r ^ (-ε) * radialConv μ m r x`. -/
theorem ae_measure_projectedClosedBall_le_rpow_radialConv {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
        r ^ (-ε) * radialConv μ m r x := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact Filter.Eventually.of_forall fun P ↦
      eventually_projectedClosedBall_le_rpow_of_eq hm1 μ hε P x
  · obtain ⟨_, _, c₂, hc₂_pos, hbounds⟩ := exists_bounds_grassmannConv n m hm1 hlt
    let r_ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ))
    let term : ℕ → projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞ := fun k P ↦
      ENNReal.ofReal (r_ k ^ (ε / 2) *
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) (r_ k)) /
        radialConv μ m (r_ k) x)
    have hmeas : ∀ k, Measurable (term k) := fun k ↦
      (((measurable_const.mul ((measurable_projectedMeasure_real_closedBall μ (r_ k)).comp
        (measurable_id.prodMk measurable_const))).div measurable_const).ennreal_ofReal)
    have htsum_lt : ∫⁻ P, ∑' k : ℕ, term k P ∂grassmannianMeasure n m hmn < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
      calc ∑' k : ℕ, ∫⁻ P, term k P ∂grassmannianMeasure n m hmn
          ≤ ∑' k : ℕ, ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-(ε / 2))) ^ k) :=
            tsum_le_tsum fun k ↦ lintegral_projectedClosedBall_div_radialConv_le_q hlt μ
              (fun r hr y ↦ (hbounds μ r hr y).2) k x
        _ < ⊤ := tsum_ofReal_mul_rpow_lt_top hc₂_pos hε
    filter_upwards [ae_lt_top (Measurable.tsum hmeas) htsum_lt.ne] with P hP
    exact eventually_projectedClosedBall_le_of_tsum_lt_top μ hε P x hP

/-- **Repaired Lemma 4.3(2), Fubini `(γ_{n,m} ⊗ ν)`-a.e. version** (`main.tex:1148-1152`):
for any finite Borel measure `ν` on `ℝⁿ`, for `γ_{n,m}`-almost every `P ∈ G_{n,m}` and `ν`-almost
every `x`, `(projectedMeasure μ P).real (closedBall (orthProjMap P x) r) ≤
r ^ (-ε) * radialConv μ m r x` for sufficiently small `r > 0`. -/
theorem ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv {n m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] :
    ∀ᵐ P ∂grassmannianMeasure n m hmn, ∀ᵐ x ∂ν, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
        r ^ (-ε) * radialConv μ m r x := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact Filter.Eventually.of_forall fun P ↦ Filter.Eventually.of_forall fun x ↦
      eventually_projectedClosedBall_le_rpow_of_eq hm1 μ hε P x
  · obtain ⟨_, _, c₂, hc₂_pos, hbounds⟩ := exists_bounds_grassmannConv n m hm1 hlt
    let r_ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ))
    let term : ℕ → projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ×
        EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k p ↦
      ENNReal.ofReal (r_ k ^ (ε / 2) *
        (projectedMeasure μ p.1).real (Metric.closedBall (orthProjMap p.1 p.2) (r_ k)) /
        radialConv μ m (r_ k) p.2)
    have hmeas : ∀ k, Measurable (term k) := fun k ↦
      (((measurable_const.mul (measurable_projectedMeasure_real_closedBall μ (r_ k))).div
        ((measurable_radialConv μ m (r_ k)).comp measurable_snd)).ennreal_ofReal)
    have htsum_lt : ∫⁻ p, ∑' k : ℕ, term k p ∂((grassmannianMeasure n m hmn).prod ν) < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
      calc ∑' k : ℕ, ∫⁻ p, term k p ∂((grassmannianMeasure n m hmn).prod ν)
          = ∑' k : ℕ, ∫⁻ x, ∫⁻ P, term k (P, x) ∂grassmannianMeasure n m hmn ∂ν :=
            tsum_congr fun k ↦ lintegral_prod_symm' (term k) (hmeas k)
        _ ≤ ∑' k : ℕ, ∫⁻ _, ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-(ε / 2))) ^ k) ∂ν :=
            tsum_le_tsum fun k ↦ lintegral_mono fun x ↦
              lintegral_projectedClosedBall_div_radialConv_le_q hlt μ
                (fun r hr y ↦ (hbounds μ r hr y).2) k x
        _ = (∑' k : ℕ, ENNReal.ofReal (c₂ * ((2 : ℝ) ^ (-(ε / 2))) ^ k)) * ν Set.univ := by
            simp_rw [lintegral_const, ENNReal.tsum_mul_right]
        _ < ⊤ := ENNReal.mul_lt_top (tsum_ofReal_mul_rpow_lt_top hc₂_pos hε)
            (measure_lt_top ν Set.univ)
    have hae_prod := Measure.ae_ae_of_ae_prod (ae_lt_top (Measurable.tsum hmeas) htsum_lt.ne)
    filter_upwards [hae_prod] with P hP
    filter_upwards [hP] with x hx
    exact eventually_projectedClosedBall_le_of_tsum_lt_top μ hε P x hx

end ProjectionBallEstimate

end Papers.arxiv_1806_04636

end
