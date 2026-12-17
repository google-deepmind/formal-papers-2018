/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.UniformToNormal

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Bikelis
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Berry–Esseen Many-to-One Uniform-to-Normal Transport (Section 4, Theorem 4.2)

This module formalizes Theorem 4.2 (`berryesseennonuniform`) of `arXiv:1810.11158v1`:
a single affine projection `x ↦ (√(12 / n)) * ∑_{i=1}^n (x_i - 1/2)` (an `n`-input, `0`-hidden-layer
ReLU network) pushes `U([0, 1]^n)` to within Wasserstein-1 distance `O(n^{-1/2})` of `N(0, 1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 4. Theorem 4.2 (`berryesseennonuniform`): CLT Projection of `U([0, 1]^n)` -/

/-- Normalized sum map `Z_n : ℝ^n → ℝ` sending `x ↦ √(12 / n) * ∑ i, (x i - 1 / 2)`
(a single linear layer of `n` inputs and `1` output). -/
def normalizedSumMap (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (12 / (n : ℝ)) * ∑ i : Fin n, (x i - 1 / 2)

/-- **Theorem 4.2 (`berryesseennonuniform`)**: Pushing the `n`-dimensional uniform hypercube
`U([0, 1]^n)` (`n ≥ 1`) through the normalized sum `x ↦ √(12 / n) * ∑ i, (x i - 1 / 2)` yields
a distribution within Wasserstein-1 distance `O(1 / √n)` of the standard normal `N(0, 1)`. -/
theorem berryesseennonuniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n →
        wasserstein1 ((uniformCube n).map (normalizedSumMap n)) stdNormal ≤
          ENNReal.ofReal (C / Real.sqrt n) := by
  -- Use `PaperLib`'s Bikelis non-uniform Berry–Esseen theorem (`δ = 1`) on `Measure.infinitePi`
  -- of `uniformUnit`, and relate the finite-dimensional projection to `uniformCube n`.
  refine ⟨10 ^ 8, by positivity, fun {n} hn ↦ ?_⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformUnit
  have : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hind : iIndepFun X P := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦ by
    have hmap : ∀ k : ℕ, P.map (X k) = uniformUnit := fun k ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformUnit) k).map_eq
    exact ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap j).trans (hmap 0).symm⟩
  -- Compute mean `1/2`, variance `1/12`, and third central moment `1/32` of `X 0` under `P`
  have hmap0 : P.map (X 0) = uniformUnit :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformUnit) 0).map_eq
  have hmean : ∫ ω, X 0 ω ∂P = 1 / 2 := by
    have h := integral_map (μ := P) (f := id) (measurable_pi_apply 0).aemeasurable
      (by rw [hmap0]; exact aestronglyMeasurable_id)
    simp only [id_eq] at h
    change ∫ y : ℝ, y ∂(P.map (X 0)) = ∫ ω, X 0 ω ∂P at h
    rw [hmap0] at h
    rw [← h, uniformUnit_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have hvar : Var[X 0; P] = 1 / 12 := by
    rw [ProbabilityTheory.variance_eq_integral (measurable_pi_apply 0).aemeasurable, hmean]
    have h := integral_map (μ := P) (f := fun x : ℝ ↦ (x - 1 / 2) ^ 2)
      (measurable_pi_apply 0).aemeasurable
      (by
        rw [hmap0]
        exact ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable)
    rw [hmap0] at h
    rw [← h, uniformUnit_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
      intro x
      have h1 := ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 3 |>.div_const 3
      convert h1 using 1
      · funext t; simp
      · simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun x _ ↦ hderiv x) (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hmom3_le : ∫ ω, |X 0 ω - ∫ ω', X 0 ω' ∂P| ^ (2 + (1 : ℝ)) ∂P ≤ 1 := by
    rw [hmean]
    have h := integral_map (μ := P) (f := fun x : ℝ ↦ |x - 1 / 2| ^ (2 + (1 : ℝ)))
      (measurable_pi_apply 0).aemeasurable
      (by
        rw [hmap0]
        exact (((continuous_id.sub continuous_const).abs).rpow_const
          (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable)
    rw [hmap0] at h
    rw [← h]
    calc ∫ x : ℝ, |x - 1 / 2| ^ (2 + (1 : ℝ)) ∂uniformUnit
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂uniformUnit := by
          refine integral_mono_ae ?_ (integrable_const 1) ?_
          · rw [uniformUnit_def]
            exact (((continuous_id.sub continuous_const).abs).rpow_const
              (fun _ ↦ Or.inr (by norm_num))).continuousOn.integrableOn_Icc
          · rw [uniformUnit_def]
            filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            have habs : |x - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact Real.rpow_le_one (abs_nonneg _) habs (by norm_num)
      _ = 1 := by simp
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 : ℝ))) P := by
    have h := integrable_map_measure (μ := P) (f := X 0)
      (g := fun x : ℝ ↦ |x| ^ (2 + (1 : ℝ)))
      (by
        rw [hmap0]
        exact (continuous_abs.rpow_const
          (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable
    rw [hmap0] at h
    exact h.mp (by
      rw [uniformUnit_def]
      exact (continuous_abs.rpow_const
        (fun _ ↦ Or.inr (by norm_num))).continuousOn.integrableOn_Icc)
  -- Show `(uniformCube n).map (normalizedSumMap n)` equals the Bikelis normalized sum law under `P`
  let Z_P : (ℕ → ℝ) → ℝ := fun ω ↦
    (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - ∫ ω', X 0 ω' ∂P)
  have hZ_P_eq : ∀ ω, Z_P ω = Real.sqrt (12 / (n : ℝ)) * ∑ i : Fin n, (ω i.val - 1 / 2) := by
    intro ω
    dsimp only [Z_P, X]
    rw [hvar, hmean, Fin.sum_univ_eq_sum_range (fun j ↦ ω j - 1 / 2) n]
    congr 1
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, one_div,
      mul_inv, inv_inv, div_eq_mul_inv]
  have hlaw_eq : (uniformCube n).map (normalizedSumMap n) = P.map Z_P := by
    -- Projection `proj : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n)` pushes `P` to `uniformCube n`
    let proj : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ ω i.val)
    have hproj_meas : Measurable proj :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    have hproj_push : P.map proj = uniformCube n := by
      let projPi : (ℕ → ℝ) → (Fin n → ℝ) := fun ω i ↦ ω i.val
      have hprojPi_meas : Measurable projPi :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
      have hpi_eq : P.map projPi = Measure.pi fun _ : Fin n ↦ uniformUnit := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hprojPi_meas (MeasurableSet.univ_pi hs)]
        have hpre : projPi ⁻¹' Set.univ.pi s =
            ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i.val ⁻¹' s i := by
          ext ω; simp [projPi, X]
        rw [hpre]
        have hind_fin : iIndepFun (fun i : Fin n ↦ X i.val) P :=
          hind.precomp (fun i j h ↦ Fin.ext h)
        have hmeas_inter := hind_fin.measure_inter_preimage_eq_mul Finset.univ
          (sets := s) (fun i _ ↦ hs i)
        rw [hmeas_inter]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmap_i : P.map (X i.val) = uniformUnit :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformUnit) i.val).map_eq
        rw [← hmap_i, Measure.map_apply (measurable_pi_apply i.val) (hs i)]
      have hcube_eq : (Measure.pi fun _ : Fin n ↦ uniformUnit).map
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)) = uniformCube n := by
        have hvol_pi : (Measure.pi fun _ : Fin n ↦ uniformUnit) =
            volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
          refine Measure.pi_eq fun s hs ↦ ?_
          rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
            MeasureTheory.volume_pi_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [uniformUnit_def, Measure.restrict_apply (hs i)]
        rw [hvol_pi, uniformCube_def]
        have hpres := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
        have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' unitCube n =
            Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
          ext x; simp [mem_unitCube, Pi.le_def, forall_and]
        rw [← hpre]
        exact (hpres.restrict_preimage (measurableSet_unitCube n)).map_eq
      have hcomp_proj : proj = (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ∘ projPi := rfl
      rw [hcomp_proj,
        ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hprojPi_meas,
        hpi_eq, hcube_eq]
    have hZ_comp : Z_P = normalizedSumMap n ∘ proj := by
      funext ω; rw [hZ_P_eq]; simp [normalizedSumMap, proj]
    have hnorm_meas : Measurable (normalizedSumMap n) := by
      unfold normalizedSumMap
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (EuclideanSpace.proj i).continuous.measurable.sub measurable_const)
    rw [← hproj_push, Measure.map_map hnorm_meas hproj_meas, ← hZ_comp]
  rw [hlaw_eq]
  have hZ_P_meas : Measurable Z_P := by
    have : Z_P = fun ω ↦ Real.sqrt (12 / (n : ℝ)) * ∑ i : Fin n, (ω i.val - 1 / 2) :=
      funext hZ_P_eq
    rw [this]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i.val).sub measurable_const)
  have : IsProbabilityMeasure (P.map Z_P) :=
    ⟨by rw [Measure.map_apply hZ_P_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Apply Prop. 3.7 (`cdfdifference`) and Bikelis's non-uniform Berry–Esseen theorem (`δ = 1`)
  rw [cdfdifference]
  have hbikelis : ∀ t : ℝ,
      |cdf (P.map Z_P) t - cdf stdNormal t| ≤
        (5 * 10 ^ 7 / Real.sqrt (n : ℝ)) * (1 + |t|) ^ (-(3 : ℝ)) := by
    intro t
    have hbe := ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_nonuniform
      (δ := 1) zero_lt_one le_rfl hind hident hint3 (by rw [hvar]; norm_num) hn t
    have hcdf_eq : cdf (P.map Z_P) t = P.real {ω | Z_P ω ≤ t} := by
      rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real,
        Measure.map_apply hZ_P_meas measurableSet_Iic]
      rfl
    rw [hcdf_eq, stdNormal_def]
    refine hbe.trans ?_
    have hnum : 1000000 * (∫ ω, |X 0 ω - ∫ ω', X 0 ω' ∂P| ^ (2 + (1 : ℝ)) ∂P) ≤ 1000000 := by
      linarith
    have hvar_r : (1 / 50 : ℝ) ≤ (Real.sqrt Var[X 0; P]) ^ (2 + (1 : ℝ)) := by
      rw [hvar, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : Real.sqrt (1 / 12 : ℝ) ^ 2 = 1 / 12 := Real.sq_sqrt (by norm_num)
      have hge : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 12 : ℝ) := by
        rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [pow_succ, hsq]; nlinarith
    have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hpow_n : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow _).symm
    have hpow3 : (1 + |t|) ^ (2 + (1 : ℝ)) = (1 + |t|) ^ (3 : ℝ) := by norm_num
    rw [hpow_n, hpow3]
    have hden_ge : (1 / 50 : ℝ) * Real.sqrt (n : ℝ) * (1 + |t|) ^ (3 : ℝ) ≤
        (Real.sqrt Var[X 0; P]) ^ (2 + (1 : ℝ)) * Real.sqrt (n : ℝ) * (1 + |t|) ^ (3 : ℝ) := by
      gcongr
    calc 1000000 * (∫ ω, |X 0 ω - ∫ ω', X 0 ω' ∂P| ^ (2 + (1 : ℝ)) ∂P) /
          ((Real.sqrt Var[X 0; P]) ^ (2 + (1 : ℝ)) * Real.sqrt (n : ℝ) * (1 + |t|) ^ (3 : ℝ))
        ≤ 1000000 / ((1 / 50 : ℝ) * Real.sqrt (n : ℝ) * (1 + |t|) ^ (3 : ℝ)) := by
          exact div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
      _ = (5 * 10 ^ 7 / Real.sqrt (n : ℝ)) * (1 + |t|) ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg (by positivity)]
          field_simp; ring
  -- Integrate `(1 + |t|)^(-3)` over `ℝ`: equals `1`, giving total `≤ 5 * 10^7 / √n ≤ 10^8 / √n`
  have hint_pos : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ (-(3 : ℝ))) =
      ENNReal.ofReal (1 / 2) := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (1 + x) ^ (-(2 : ℝ)))
          ((1 + t) ^ (-(3 : ℝ))) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have h2 := h1.rpow_const (p := -(2 : ℝ)) (Or.inl (by linarith [ht.out]))
      have h3 := h2.const_mul (-(1 / 2 : ℝ))
      convert h3 using 1; norm_num; ring
    have htend : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * (1 + x) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + x) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id
      have h2 : Filter.Tendsto (fun x : ℝ ↦ (1 + x) ^ (-(2 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
      simpa using h2.const_mul (-(1 / 2 : ℝ))
    have hint_f : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 : ℝ))) (Set.Ioi 0) volume :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (a := 0) hderiv
        (fun t ht ↦ Real.rpow_nonneg (by linarith [ht.out]) _) htend
    have hval : ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(3 : ℝ)) = 1 / 2 := by
      have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) hderiv
        (fun t ht ↦ Real.rpow_nonneg (by linarith [ht.out]) _) htend
      rw [show (1 : ℝ) + 0 = 1 by norm_num, Real.one_rpow, mul_one, zero_sub, neg_neg] at h
      exact h
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_f
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        Real.rpow_nonneg (by linarith [ht.out]) _),
      hval]
  have hint_all : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) = 1 := by
    have hsplit : (Set.univ : Set ℝ) = Set.Ioi 0 ∪ Set.Iic 0 :=
      ((Set.union_comm (Set.Ioi (0 : ℝ)) (Set.Iic 0)).trans Set.Iic_union_Ioi).symm
    have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic 0) := Set.Iic_disjoint_Ioi le_rfl |>.symm
    rw [← setLIntegral_univ, hsplit, Measure.restrict_union hdisj measurableSet_Iic,
      lintegral_add_measure]
    have hpos_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) =
        ENNReal.ofReal (1 / 2) := by
      rw [← hint_pos]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [abs_of_pos ht]
    have hneg_eq : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) =
        ENNReal.ofReal (1 / 2) := by
      have hIio : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) =
          ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      rw [hIio]
      have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext t; simp
      have hmap : (volume.restrict (Set.Iio (0 : ℝ))).map Neg.neg =
          volume.restrict (Set.Ioi 0) := by
        rw [← hpre]; exact (hpres.restrict_preimage measurableSet_Ioi).map_eq
      rw [← hpos_eq, ← hmap, lintegral_map (by fun_prop) measurable_neg]
      refine lintegral_congr fun t ↦ by rw [abs_neg]
    rw [hpos_eq, hneg_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc ∫⁻ t : ℝ, ‖cdf (P.map Z_P) t - cdf stdNormal t‖ₑ
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (5 * 10 ^ 7 / Real.sqrt (n : ℝ)) *
          ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) := by
        refine lintegral_mono fun t ↦ ?_
        rw [← edist_zero_right, edist_dist, dist_zero_right, Real.norm_eq_abs,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hbikelis t)
    _ = ENNReal.ofReal (5 * 10 ^ 7 / Real.sqrt (n : ℝ)) *
          ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(3 : ℝ))) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (5 * 10 ^ 7 / Real.sqrt (n : ℝ)) := by rw [hint_all, mul_one]
    _ ≤ ENNReal.ofReal (10 ^ 8 / Real.sqrt (n : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by
          have : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
          exact div_le_div_of_nonneg_right (by norm_num) this)

end Papers.arxiv_1810_11158
