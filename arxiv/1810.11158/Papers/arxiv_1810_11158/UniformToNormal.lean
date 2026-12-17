/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.InverseApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# CDF Representation of 1D Wasserstein-1 and Uniform-to-Normal Transport (Section 3.2)

This module formalizes Proposition 3.1 and Theorem 3.5 of `arXiv:1810.11158v1`:

- **Proposition 3.1 (`cdfdifference`)**: 1D Wasserstein-1 distance equals the `L¹` distance
  between CDFs (wrapping `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`).
- **Theorem 3.5 (`uniformtonormal`)**: `polylog(1/ε)`-node ReLU generative network pushing
  `U([0, 1])` to within Wasserstein-1 distance `ε` of `N(0, 1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 4. Proposition 3.1 (`cdfdifference`) and Theorem 3.5 (`uniformtonormal`) -/

/-- **Proposition 3.1 (`cdfdifference`)**: For any two probability distributions `μ, ν` on `ℝ`,
their Wasserstein-1 distance equals the `L¹` integral of the difference of their CDFs:
`W₁(μ, ν) = ∫⁻ t, ‖cdf μ t - cdf ν t‖ₑ`. -/
theorem cdfdifference (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein1 μ ν = ∫⁻ t : ℝ, ‖cdf μ t - cdf ν t‖ₑ :=
  TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν

/-- Inverse probability integral transform: pushing `U([0, 1])` forward through `Φ⁻¹` produces
the standard normal distribution `N(0, 1)`. -/
theorem map_stdNormalInvCDF_eq_stdNormal :
    uniformUnit.map stdNormalInvCDF = stdNormal := by
  rw [uniformUnit_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    show stdNormalInvCDF = (gaussianReal 0 1).quantile from funext stdNormalInvCDF_def,
    stdNormal_def]
  exact Measure.map_quantile_volume_Ioo (gaussianReal 0 1)

/-- **Theorem 3.5 (`uniformtonormal`)**: For any `ε > 0`, there exists a pure ReLU generative
network `Φ_net : ℝ → ℝ` with `polylog(1/ε)` total nodes pushing univariate uniform noise
`U([0, 1])` to a distribution within Wasserstein-1 distance `ε` of `N(0, 1)`. -/
theorem uniformtonormal {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ_net : NeuralNetwork.ANN,
      Φ_net.inDim = 1 ∧ Φ_net.outDim = 1 ∧
      (totalNodes Φ_net : ℝ) ≤ 10 ^ 17 * (Real.log (max (1 / ε) 2) + 4) ^ 14 ∧
      ∀ (hin : Φ_net.inDim = 1) (hout : Φ_net.outDim = 1),
        wasserstein1 (uniformUnit.map (realizeScalar Φ_net hin hout)) stdNormal ≤
          ENNReal.ofReal ε := by
  -- Choose `ε₁ = min (ε / 4) (1 / 64)` so `R := ln(1 / ε₁) ≥ ln 64 > 4` and tail ≤ ε₁
  set ε₁ : ℝ := min (ε / 4) (1 / 64)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le_eps : ε₁ ≤ ε / 4 := min_le_left _ _
  have hε₁_le_64 : ε₁ ≤ 1 / 64 := min_le_right _ _
  set R : ℝ := Real.log (1 / ε₁)
  have hR_ge4 : 4 ≤ R := by
    have h64 : (64 : ℝ) ≤ 1 / ε₁ := by
      rw [le_div_iff₀ hε₁_pos]; linarith
    have hexp4 : Real.exp 4 ≤ 64 := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      calc (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
        _ ≤ 64 := by norm_num
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (1 / ε₁) := Real.log_le_log (Real.exp_pos 4) (hexp4.trans h64)
  set ζ : ℝ := ε₁ / (4 * R)
  have hζ_pos : 0 < ζ := by positivity
  obtain ⟨Ψ, A, hA_meas, hA_vol, hΨ_in, hΨ_out, hΨ_nodes, hΨ_acc⟩ :=
    inversenormalcdfapprox hε₁_pos hζ_pos
  -- Clamp `Ψ` to `[-R, R]` via `ANN.clipRelu R`
  let clip := NeuralNetwork.ANN.clipRelu R
  let Φ_net : NeuralNetwork.ANN :=
    clip.comp Ψ (by rw [NeuralNetwork.ANN.inDim_clipRelu, hΨ_out])
  have hin_net : Φ_net.inDim = 1 := hΨ_in
  have hout_net : Φ_net.outDim = 1 := NeuralNetwork.ANN.outDim_clipRelu R
  refine ⟨Φ_net, hin_net, hout_net, ?_, ?_⟩
  · -- Polylog node bound `≤ 10^17 * (log(max(1/ε) 2) + 4)^14`
    have htot_net : totalNodes Φ_net ≤ totalNodes Ψ + 2 := by
      have hlen_net : Φ_net.length = Ψ.length + 1 := by
        dsimp only [Φ_net]
        rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_clipRelu]
        have := Ψ.one_le_length; omega
      have hhid_net : hiddenNodes Φ_net = hiddenNodes Ψ + 2 := by
        rw [hiddenNodes_def, hiddenNodes_def, hlen_net]
        rw [Finset.sum_Ico_succ_top Ψ.one_le_length]
        have hlt : ∀ j ∈ Finset.Ico 1 Ψ.length, Φ_net.dimAt j = Ψ.dimAt j := fun j hj ↦
          NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _ (Finset.mem_Ico.mp hj).2
        have htop : Φ_net.dimAt Ψ.length = 2 := by
          dsimp only [Φ_net]
          rw [NeuralNetwork.ANN.dimAt_comp_of_le _ _ _ le_rfl]
          simp [clip]
        rw [Finset.sum_congr rfl hlt, htop]
      rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
        totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
        hin_net, hout_net, hΨ_in, hΨ_out, hhid_net]
      omega
    have hlog_cmp : Real.log (max (1 / ε₁) 2) + 4 ≤ 3 * (Real.log (max (1 / ε) 2) + 4) := by
      have h1 : max (1 / ε₁) 2 ≤ 64 * max (1 / ε) 2 := by
        apply max_le
        · rcases le_total (ε / 4) (1 / 64) with h | h
          · have hε₁_eq : ε₁ = ε / 4 := min_eq_left h
            rw [hε₁_eq, show 1 / (ε / 4) = 4 * (1 / ε) by field_simp]
            have hle : 1 / ε ≤ max (1 / ε) 2 := le_max_left _ _
            nlinarith [le_max_right (1 / ε) 2]
          · have hε₁_eq : ε₁ = 1 / 64 := min_eq_right h
            have h2 : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
            rw [hε₁_eq]
            nlinarith
        · linarith [le_max_right (1 / ε) 2]
      have hlog64 : Real.log 64 ≤ 6 := by
        have h64e : (64 : ℝ) ≤ Real.exp 6 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) this 6
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
        calc Real.log 64 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h64e
          _ = 6 := Real.log_exp 6
      have hlog_le : Real.log (max (1 / ε₁) 2) ≤ Real.log 64 + Real.log (max (1 / ε) 2) := by
        calc Real.log (max (1 / ε₁) 2)
            ≤ Real.log (64 * max (1 / ε) 2) := Real.log_le_log (by positivity) h1
          _ = Real.log 64 + Real.log (max (1 / ε) 2) :=
              Real.log_mul (by norm_num) (by positivity)
      have hL_nn : 0 ≤ Real.log (max (1 / ε) 2) :=
        Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
      linarith
    have hpow : (Real.log (max (1 / ε₁) 2) + 4) ^ 14 ≤
        (3 * (Real.log (max (1 / ε) 2) + 4)) ^ 14 :=
      pow_le_pow_left₀ (by
        have := Real.log_nonneg (by linarith [le_max_right (1 / ε₁) 2] :
          (1 : ℝ) ≤ max (1 / ε₁) 2)
        linarith) hlog_cmp 14
    have htot_r : (totalNodes Φ_net : ℝ) ≤ (totalNodes Ψ : ℝ) + 2 := by exact_mod_cast htot_net
    have hL_nn : 0 ≤ Real.log (max (1 / ε) 2) :=
      Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
    have h1_le : (1 : ℝ) ≤ (Real.log (max (1 / ε) 2) + 4) ^ 14 := one_le_pow₀ (by linarith)
    have h3pow : (3 * (Real.log (max (1 / ε) 2) + 4)) ^ 14 =
        4782969 * (Real.log (max (1 / ε) 2) + 4) ^ 14 := by ring
    linarith [htot_r, hΨ_nodes, hpow, h3pow, h1_le]
  · -- Wasserstein-1 bound via Monge coupling on `stdNormal` (pushed through `Φ`)!
    intro hin hout
    let g : ℝ → ℝ := realizeScalar Φ_net hin hout
    have hg_cont : Continuous g := continuous_realizeScalar Φ_net hin hout
    have hg_eq : ∀ u : ℝ, g u = max (-R) (min R (realizeScalar Ψ hΨ_in hΨ_out u)) := fun u ↦ by
      dsimp only [g]
      rw [realizeScalar_def, realizeScalar_def]
      have hc := congrFun (NeuralNetwork.ANN.realizeAt_comp clip Ψ
        (by rw [NeuralNetwork.ANN.inDim_clipRelu, hΨ_out]) NeuralNetwork.relu
        hΨ_in hΨ_out (NeuralNetwork.ANN.inDim_clipRelu R)
        (NeuralNetwork.ANN.outDim_clipRelu R) ![u]) 0
      have hvec : Ψ.realizeAt NeuralNetwork.relu hΨ_in hΨ_out ![u] =
          ![Ψ.realizeAt NeuralNetwork.relu hΨ_in hΨ_out ![u] 0] := by
        funext i; fin_cases i; rfl
      rw [hvec] at hc
      rw [hc]
      exact NeuralNetwork.ANN.realizeAt_clipRelu (by linarith) _
    have hg_bd : ∀ u : ℝ, |g u| ≤ R := fun u ↦ by
      rw [hg_eq u, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    -- Use the Monge coupling `(g (Φ x), x)` for `x ~ stdNormal`!
    have hcont_cdf : Continuous stdNormalCDF := by
      rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have hmap_eq : uniformUnit.map g = stdNormal.map (g ∘ stdNormalCDF) := by
      rw [← map_stdNormalCDF_eq_uniformUnit,
        Measure.map_map hg_cont.measurable hcont_cdf.measurable]
    rw [hmap_eq]
    have hmonge : wasserstein1 (stdNormal.map (g ∘ stdNormalCDF)) stdNormal ≤
        ∫⁻ x : ℝ, edist ((g ∘ stdNormalCDF) x) (id x) ∂stdNormal := by
      have h := wasserstein1_map_le_lintegral stdNormal
        (hg_cont.comp hcont_cdf).aestronglyMeasurable aestronglyMeasurable_id
      rwa [Measure.map_id] at h
    refine hmonge.trans ?_
    -- Split `ℝ` into three disjoint measurable regions:
    -- `S_good` (`|x| ≤ R ∧ Φ x ∉ A`), `S_bad` (`|x| ≤ R ∧ Φ x ∈ A`), `S_tail` (`R < |x|`)
    let S_good : Set ℝ := {x | |x| ≤ R ∧ stdNormalCDF x ∉ A}
    let S_bad : Set ℝ := {x | |x| ≤ R ∧ stdNormalCDF x ∈ A}
    let S_tail : Set ℝ := {x | R < |x|}
    have hS_good_m : MeasurableSet S_good :=
      (measurableSet_le continuous_abs.measurable measurable_const).inter
        (hA_meas.compl.preimage hcont_cdf.measurable)
    have hS_bad_m : MeasurableSet S_bad :=
      (measurableSet_le continuous_abs.measurable measurable_const).inter
        (hA_meas.preimage hcont_cdf.measurable)
    have hS_tail_m : MeasurableSet S_tail :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hcov : S_good ∪ S_bad ∪ S_tail = Set.univ := by
      ext x; simp only [S_good, S_bad, S_tail, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
        iff_true]
      by_cases h1 : |x| ≤ R
      · by_cases h2 : stdNormalCDF x ∈ A
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h1)
    have hdisj1 : Disjoint S_good S_bad := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hdisj2 : Disjoint (S_good ∪ S_bad) S_tail :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [S_good, S_bad, S_tail, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
        rcases h1 with h | h <;> linarith [h.1, h2]
    have hsplit : ∫⁻ x, edist (g (stdNormalCDF x)) x ∂stdNormal =
        (∫⁻ x in S_good, edist (g (stdNormalCDF x)) x ∂stdNormal) +
        (∫⁻ x in S_bad, edist (g (stdNormalCDF x)) x ∂stdNormal) +
        (∫⁻ x in S_tail, edist (g (stdNormalCDF x)) x ∂stdNormal) := by
      rw [← setLIntegral_univ, ← hcov, Measure.restrict_union hdisj2 hS_tail_m,
        lintegral_add_measure, Measure.restrict_union hdisj1 hS_bad_m, lintegral_add_measure]
    simp only [Function.comp_apply, id_eq]
    rw [hsplit]
    -- Region 1 (`S_good`): pointwise `|g(Φ x) - x| ≤ ε₁`, integral ≤ `ε₁`
    have h1_bd : ∫⁻ x in S_good, edist (g (stdNormalCDF x)) x ∂stdNormal ≤ ENNReal.ofReal ε₁ := by
      calc ∫⁻ x in S_good, edist (g (stdNormalCDF x)) x ∂stdNormal
          ≤ ∫⁻ _ in S_good, ENNReal.ofReal ε₁ ∂stdNormal := by
            refine setLIntegral_mono' hS_good_m fun x hx ↦ ?_
            rw [edist_dist, Real.dist_eq]
            refine ENNReal.ofReal_le_ofReal ?_
            have hx_Icc : x ∈ Set.Icc (-R) R := abs_le.mp hx.1
            have hmono : Monotone stdNormalCDF := by
              rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_eq]
              exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
            have hΦ_mem : stdNormalCDF x ∈
                Set.Icc (stdNormalCDF (-R)) (stdNormalCDF R) :=
              ⟨hmono hx_Icc.1, hmono hx_Icc.2⟩
            have hinv_eq : stdNormalInvCDF (stdNormalCDF x) = x := by
              have h0 : 0 < stdNormalCDF x := by
                rw [stdNormalCDF_eq]
                exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
              have h1 : stdNormalCDF x < 1 := by
                rw [stdNormalCDF_eq]
                exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
              have hstrict : StrictMono (cdf (gaussianReal 0 1)) :=
                TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
              refine eq_of_forall_ge_iff fun y ↦ ?_
              rw [stdNormalInvCDF_def, Measure.quantile_le_iff _ h0 h1, stdNormalCDF_eq,
                hstrict.le_iff_le]
            have hacc := hΨ_acc hΨ_in hΨ_out (stdNormalCDF x) hΦ_mem hx.2
            rw [hinv_eq] at hacc
            -- Clamping to `[-R, R]` cannot increase distance to `x ∈ [-R, R]`
            have hclip_le : |g (stdNormalCDF x) - x| ≤
                |realizeScalar Ψ hΨ_in hΨ_out (stdNormalCDF x) - x| := by
              rw [hg_eq]
              set v := realizeScalar Ψ hΨ_in hΨ_out (stdNormalCDF x)
              rw [abs_le]
              constructor
              · rcases le_total v R with h1 | h1
                · rw [min_eq_right h1]
                  rcases le_total (-R) v with h2 | h2
                  · rw [max_eq_right h2]; linarith [neg_le_abs (v - x)]
                  · rw [max_eq_left h2]; linarith [hx_Icc.1, neg_le_abs (v - x)]
                · rw [min_eq_left h1, max_eq_right (by linarith)]
                  linarith [hx_Icc.2, abs_nonneg (v - x)]
              · rcases le_total v R with h1 | h1
                · rw [min_eq_right h1]
                  rcases le_total (-R) v with h2 | h2
                  · rw [max_eq_right h2]; exact le_abs_self _
                  · rw [max_eq_left h2]; linarith [hx_Icc.1, abs_nonneg (v - x)]
                · rw [min_eq_left h1, max_eq_right (by linarith)]
                  linarith [le_abs_self (v - x)]
            exact hclip_le.trans hacc
        _ = ENNReal.ofReal ε₁ * stdNormal S_good := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ε₁ * 1 := by
            gcongr; calc stdNormal S_good ≤ stdNormal Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
        _ = ENNReal.ofReal ε₁ := mul_one _
    -- Region 2 (`S_bad`): pointwise `≤ 2 R`, measure `≤ volume A < ζ = ε₁ / (4 R)`, so `≤ ε₁ / 2`
    have h2_bd : ∫⁻ x in S_bad, edist (g (stdNormalCDF x)) x ∂stdNormal ≤
        ENNReal.ofReal (ε₁ / 2) := by
      have hmeas_bad : stdNormal S_bad ≤ ENNReal.ofReal ζ := by
        have hsub : S_bad ⊆ stdNormalCDF ⁻¹' A := fun _ hx ↦ hx.2
        calc stdNormal S_bad ≤ stdNormal (stdNormalCDF ⁻¹' A) := measure_mono hsub
          _ = (stdNormal.map stdNormalCDF) A :=
              (Measure.map_apply hcont_cdf.measurable hA_meas).symm
          _ = uniformUnit A := by rw [map_stdNormalCDF_eq_uniformUnit]
          _ ≤ volume A := by rw [uniformUnit_def]; exact Measure.restrict_apply_le _ _
          _ ≤ ENNReal.ofReal ζ := hA_vol.le
      calc ∫⁻ x in S_bad, edist (g (stdNormalCDF x)) x ∂stdNormal
          ≤ ∫⁻ _ in S_bad, ENNReal.ofReal (2 * R) ∂stdNormal := by
            refine setLIntegral_mono' hS_bad_m fun x hx ↦ ?_
            rw [edist_dist, Real.dist_eq]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hg_bd (stdNormalCDF x)
            have h2 := hx.1
            have htri := abs_sub (g (stdNormalCDF x)) x
            linarith
        _ = ENNReal.ofReal (2 * R) * stdNormal S_bad := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal ζ := by gcongr
        _ = ENNReal.ofReal (2 * R * ζ) := (ENNReal.ofReal_mul (by linarith)).symm
        _ = ENNReal.ofReal (ε₁ / 2) := by
            congr 1; dsimp only [ζ]; field_simp; ring
    -- Region 3 (`S_tail`): `|g(Φ x) - x| ≤ 2 |x|`, integral `≤ 4 * exp (-R^2 / 2) ≤ ε₁`
    have h3_bd : ∫⁻ x in S_tail, edist (g (stdNormalCDF x)) x ∂stdNormal ≤
        ENNReal.ofReal ε₁ := by
      have hstd_eq : stdNormal = volume.withDensity (gaussianPDF 0 1) := by
        rw [stdNormal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      have htail_eval : ∫⁻ x in S_tail, ENNReal.ofReal (2 * |x|) ∂stdNormal ≤
          ENNReal.ofReal (4 * Real.exp (-(R ^ 2 / 2))) := by
        rw [hstd_eq, setLIntegral_withDensity_eq_setLIntegral_mul _
          (measurable_gaussianPDF 0 1) (by fun_prop) hS_tail_m]
        -- Split `S_tail = Ioi R ∪ Iio (-R)`
        have hsplit_t : S_tail = Set.Ioi R ∪ Set.Iio (-R) := by
          ext x
          simp only [S_tail, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
            lt_abs, lt_neg]
        have hdisj_t : Disjoint (Set.Ioi R) (Set.Iio (-R)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.out]
        rw [hsplit_t, Measure.restrict_union hdisj_t measurableSet_Iio, lintegral_add_measure]
        -- Each half is `≤ ENNReal.ofReal (2 * exp (-R^2 / 2))`
        have hpos_half : ∫⁻ x in Set.Ioi R,
            gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|) ≤
            ENNReal.ofReal (2 * Real.exp (-(R ^ 2 / 2))) := by
          have hderiv_t : ∀ t : ℝ, HasDerivAt (fun x ↦ -(2 * Real.exp (-(x ^ 2 / 2))))
              (2 * t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t := by
              have := ((hasDerivAt_pow 2 t).div_const 2).neg
              convert this using 1; ring
            have h2 := (h1.exp.const_mul 2).neg
            convert h2 using 1; ring
          have htend : Filter.Tendsto (fun x : ℝ ↦ -(2 * Real.exp (-(x ^ 2 / 2))))
              Filter.atTop (nhds 0) := by
            have hsq : Filter.Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) Filter.atTop Filter.atBot :=
              Filter.tendsto_neg_atTop_atBot.comp
                ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos)
            simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul 2).neg
          have hint_t : IntegrableOn (fun t : ℝ ↦ 2 * t * Real.exp (-(t ^ 2 / 2)))
              (Set.Ioi R) volume :=
            MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (a := R) (fun t _ ↦ hderiv_t t)
              (fun t ht ↦ by have : 0 ≤ t := (by linarith [ht.out]); positivity) htend
          have hval_t : ∫ t in Set.Ioi R, 2 * t * Real.exp (-(t ^ 2 / 2)) =
              2 * Real.exp (-(R ^ 2 / 2)) := by
            simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := R)
              (fun t _ ↦ hderiv_t t)
              (fun t ht ↦ by have : 0 ≤ t := (by linarith [ht.out]); positivity) htend
          calc ∫⁻ x in Set.Ioi R, gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|)
              ≤ ∫⁻ x in Set.Ioi R, ENNReal.ofReal (2 * x * Real.exp (-(x ^ 2 / 2))) := by
                refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
                have hx_pos : 0 < x := by linarith [hx.out]
                rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [abs_of_pos hx_pos]
                have hpdf : gaussianPDFReal 0 1 x =
                    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
                  simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
                rw [hpdf]
                have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
                have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
                calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * (2 * x)
                    ≤ 1 * Real.exp (-(x ^ 2 / 2)) * (2 * x) := by gcongr
                  _ = 2 * x * Real.exp (-(x ^ 2 / 2)) := by ring
            _ = ENNReal.ofReal (∫ x in Set.Ioi R, 2 * x * Real.exp (-(x ^ 2 / 2))) :=
                (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t
                  ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
                    have : 0 ≤ x := (by linarith [hx.out]); positivity)).symm
            _ = ENNReal.ofReal (2 * Real.exp (-(R ^ 2 / 2))) := by rw [hval_t]
        have hneg_half : ∫⁻ x in Set.Iio (-R),
            gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|) ≤
            ENNReal.ofReal (2 * Real.exp (-(R ^ 2 / 2))) := by
          -- Negation maps `Iio (-R)` to `Ioi R` and preserves `volume`, `|x|`, `gaussianPDF 0 1`
          have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hpre : Neg.neg ⁻¹' Set.Ioi R = Set.Iio (-R) := by
            ext x; simp [lt_neg]
          have hmap : (volume.restrict (Set.Iio (-R))).map Neg.neg =
              volume.restrict (Set.Ioi R) := by
            rw [← hpre]; exact (hpres.restrict_preimage measurableSet_Ioi).map_eq
          have hrew : ∫⁻ x in Set.Iio (-R), gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|) =
              ∫⁻ x in Set.Ioi R, gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|) := by
            rw [← hmap, lintegral_map (by fun_prop) measurable_neg]
            refine lintegral_congr fun x ↦ ?_
            have hpdf_neg : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
              simp [gaussianPDF, gaussianPDFReal]
            rw [hpdf_neg, abs_neg]
          rw [hrew]
          exact hpos_half
        calc (∫⁻ x in Set.Ioi R, gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|)) +
              (∫⁻ x in Set.Iio (-R), gaussianPDF 0 1 x * ENNReal.ofReal (2 * |x|))
            ≤ ENNReal.ofReal (2 * Real.exp (-(R ^ 2 / 2))) +
                ENNReal.ofReal (2 * Real.exp (-(R ^ 2 / 2))) := add_le_add hpos_half hneg_half
          _ = ENNReal.ofReal (4 * Real.exp (-(R ^ 2 / 2))) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have hexp_le : 4 * Real.exp (-(R ^ 2 / 2)) ≤ ε₁ := by
        have hR2 : 2 * R ≤ R ^ 2 / 2 := by nlinarith
        have h1 : Real.exp (-(R ^ 2 / 2)) ≤ Real.exp (-(2 * R)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(2 * R)) = ε₁ ^ 2 := by
          rw [show -(2 * R) = ((2 : ℕ) : ℝ) * (-R) by push_cast; ring, Real.exp_nat_mul]
          have he : Real.exp (-R) = ε₁ := by
            dsimp only [R]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
          rw [he]
        nlinarith
      calc ∫⁻ x in S_tail, edist (g (stdNormalCDF x)) x ∂stdNormal
          ≤ ∫⁻ x in S_tail, ENNReal.ofReal (2 * |x|) ∂stdNormal := by
            refine setLIntegral_mono' hS_tail_m fun x hx ↦ ?_
            rw [edist_dist, Real.dist_eq]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hg_bd (stdNormalCDF x)
            have h2 : R < |x| := hx
            have htri := abs_sub (g (stdNormalCDF x)) x
            linarith
        _ ≤ ENNReal.ofReal (4 * Real.exp (-(R ^ 2 / 2))) := htail_eval
        _ ≤ ENNReal.ofReal ε₁ := ENNReal.ofReal_le_ofReal hexp_le
    calc (∫⁻ x in S_good, edist (g (stdNormalCDF x)) x ∂stdNormal) +
          (∫⁻ x in S_bad, edist (g (stdNormalCDF x)) x ∂stdNormal) +
          (∫⁻ x in S_tail, edist (g (stdNormalCDF x)) x ∂stdNormal)
        ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal (ε₁ / 2) + ENNReal.ofReal ε₁ :=
          add_le_add (add_le_add h1_bd h2_bd) h3_bd
      _ = ENNReal.ofReal (ε₁ + ε₁ / 2 + ε₁) := by
          rw [← ENNReal.ofReal_add hε₁_pos.le (by positivity),
            ← ENNReal.ofReal_add (by positivity) hε₁_pos.le]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end Papers.arxiv_1810_11158

