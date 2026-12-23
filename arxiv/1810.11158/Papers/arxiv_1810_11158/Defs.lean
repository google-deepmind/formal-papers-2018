/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Core Definitions for "Size-Noise Tradeoffs in Generative Networks" (arXiv:1810.11158v1)

This module sets up the shared mathematical objects used throughout the formalization of
Bolton Bailey and Matus Telgarsky, *Size-Noise Tradeoffs in Generative Networks*
(`arXiv:1810.11158v1`):

- **Wasserstein-1 distance** (`wasserstein1`, Definition 1.1) and **Wasserstein distance to a set**
  (`wassersteinSet`, Definition A.2), reusing `TauCeti.wassersteinEDist 1`.
- **Uniform distributions** on `[0, 1]` (`uniformUnit`), `[0, 1]^d` (`uniformCube`), and bounded
  measurable sets `B ⊆ ℝ^d` (`uniformSet`), as well as the standard normal law (`stdNormal`) and
  its CDF (`stdNormalCDF`).
- **ReLU neural networks** built directly on `PaperLib`'s `NeuralNetwork.ANN`, together with node
  counters (`totalNodes`, `hiddenNodes`) and Euclidean/scalar realizations.
- **Piecewise affine functions** (`IsPiecewiseAffine`, `IsPiecewiseAffineEuclid`) and
  **ReLU/Step neural networks** (`ReluStepChain`, `ReluStepANN`) used in Section 3.2.
- **Composition approximation lemma** (`composition_approx`, Lemma B.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_1810_11158

/-! ### 1. Wasserstein-1 Distance (Definition 1.1 and Definition A.2) -/

/-- The 1-Wasserstein distance `W(μ, ν)` between distributions on an extended pseudometric space
(Definition 1.1), instantiated via `TauCeti.wassersteinEDist 1`. -/
abbrev wasserstein1 {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (μ ν : Measure E) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 μ ν

/-- Helper: for any a.e. measurable `f : α → ℝ≥0∞`, `eLpNorm f 1 μ = ∫⁻ x, f x ∂μ`. -/
lemma eLpNorm_one_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm f 1 μ = ∫⁻ x, f x ∂μ := by
  have h := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) one_ne_zero ENNReal.one_ne_top hf
  simpa using h

/-- Bridge to the primal `L¹` transport integral form of Definition 1.1:
`W(μ, ν) = ⨅ π ∈ Π(μ, ν), ∫⁻ (x, y), edist x y ∂π`. -/
theorem wasserstein1_eq_iInf_lintegral {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) (μ ν : Measure E) :
    wasserstein1 μ ν =
      ⨅ (π : Measure (E × E)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z, edist z.1 z.2 ∂π := by
  apply le_antisymm
  · refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    have hle := TauCeti.wassersteinEDist_le hπ 1
    rwa [eLpNorm_one_ennreal hd.aemeasurable] at hle
  · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [eLpNorm_one_ennreal hd.aemeasurable]
    exact iInf_le_of_le π (iInf_le_of_le hπ le_rfl)

/-- Coupling upper bound for the 1-Wasserstein distance between two pushforwards of a common
measure `μ` along measurable maps `f` and `g`. -/
theorem wasserstein1_map_le_lintegral {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    (μ : Measure Ω) {f g : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    wasserstein1 (μ.map f) (μ.map g) ≤ ∫⁻ ω, edist (f ω) (g ω) ∂μ := by
  have hdiag_meas : Measurable (fun ω : Ω ↦ (ω, ω)) := measurable_id.prodMk measurable_id
  have hdiag : TauCeti.IsCoupling (μ.map (fun ω ↦ (ω, ω))) μ μ := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
      exact Measure.map_id
    · rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
      exact Measure.map_id
  have hmeas : AEMeasurable (fun q : Ω × Ω ↦ edist (f q.1) (g q.2))
      (μ.map (fun ω ↦ (ω, ω))) := by
    have hq1 : QuasiMeasurePreserving Prod.fst (μ.map (fun ω ↦ (ω, ω))) μ :=
      ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, hdiag.fst_eq]⟩
    have hq2 : QuasiMeasurePreserving Prod.snd (μ.map (fun ω ↦ (ω, ω))) μ :=
      ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, hdiag.snd_eq]⟩
    exact (hf.comp_quasiMeasurePreserving hq1).edist
      (hg.comp_quasiMeasurePreserving hq2)
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ eLpNorm (fun q : Ω × Ω ↦ edist (f q.1) (g q.2)) 1 (μ.map (fun ω ↦ (ω, ω))) :=
        TauCeti.wassersteinEDist_map_le_eLpNorm hdiag hf hg
    _ = ∫⁻ q, edist (f q.1) (g q.2) ∂(μ.map (fun ω ↦ (ω, ω))) :=
        eLpNorm_one_ennreal hmeas
    _ = ∫⁻ ω, edist (f ω) (g ω) ∂μ :=
        lintegral_map' hmeas hdiag_meas.aemeasurable

/-- Pointwise a.e. bound on pushforward Wasserstein-1 distance under a probability measure. -/
theorem wasserstein1_map_le_of_ae_edist_le {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → E} {C : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ ω ∂μ, edist (f ω) (g ω) ≤ C) :
    wasserstein1 (μ.map f) (μ.map g) ≤ C := by
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ ∫⁻ ω, edist (f ω) (g ω) ∂μ := wasserstein1_map_le_lintegral μ hf hg
    _ ≤ ∫⁻ _, C ∂μ := lintegral_mono_ae hle
    _ = C := by simp

/-- Wasserstein-1 distance from a distribution `μ` to a set `S` (Definition A.2):
`W(μ, S) = inf { W(μ, ν) | ν probability measure supported on S }`. -/
def wassersteinSet {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (μ : Measure E) (S : Set E) : ℝ≥0∞ :=
  ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν) (_ : ν Sᶜ = 0), wasserstein1 μ ν

/-- Monotonicity of `wassersteinSet` in the target set: enlarging `S` can only decrease the
distance. -/
theorem wassersteinSet_anti {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (μ : Measure E) {S T : Set E} (hST : S ⊆ T) :
    wassersteinSet μ T ≤ wassersteinSet μ S := by
  refine le_iInf fun ν ↦ le_iInf fun hν ↦ le_iInf fun hS ↦ ?_
  have hT : ν Tᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hST) hS
  exact iInf_le_of_le ν (iInf_le_of_le hν (iInf_le_of_le hT le_rfl))

/-- For any probability measure `ν` supported on a measurable set `S`, the Wasserstein-1 distance
`W(μ, ν)` is bounded below by `∫⁻ x, infEDist x S ∂μ`. -/
theorem lintegral_infEDist_le_wasserstein1 {E : Type*} [MeasurableSpace E]
    [PseudoEMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) {S : Set E} (hS : MeasurableSet S) (hνS : ν Sᶜ = 0) :
    ∫⁻ x, Metric.infEDist x S ∂μ ≤ wasserstein1 μ ν := by
  rw [wasserstein1_eq_iInf_lintegral measurable_edist]
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
  have hnull : π ((Set.univ : Set E) ×ˢ Sᶜ) = 0 := by
    have hpre : (Set.univ : Set E) ×ˢ Sᶜ = Prod.snd ⁻¹' Sᶜ := by ext ⟨x, y⟩; simp
    have hsnd : π.map Prod.snd = ν := hπ.snd_eq
    rw [hpre, ← Measure.map_apply measurable_snd hS.compl, hsnd, hνS]
  have hae : ∀ᵐ z ∂π, z.2 ∈ S := by
    rw [ae_iff]
    have hsub : {z : E × E | ¬ z.2 ∈ S} = (Set.univ : Set E) ×ˢ Sᶜ := by ext ⟨x, y⟩; simp
    rw [hsub, hnull]
  have hinf_meas : Measurable (fun x : E ↦ Metric.infEDist x S) :=
    (Metric.continuous_infEDist (s := S)).measurable
  have hfst : π.map Prod.fst = μ := hπ.fst_eq
  calc ∫⁻ x, Metric.infEDist x S ∂μ
      = ∫⁻ x, Metric.infEDist x S ∂(π.map Prod.fst) := by rw [hfst]
    _ = ∫⁻ z, Metric.infEDist z.1 S ∂π := lintegral_map hinf_meas measurable_fst
    _ ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
        refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
        exact Metric.infEDist_le_edist_of_mem hz

/-- Lower bound `∫⁻ x, infEDist x S ∂μ ≤ W(μ, S)` for any measurable set `S`. -/
theorem lintegral_infEDist_le_wassersteinSet {E : Type*} [MeasurableSpace E]
    [PseudoEMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) {S : Set E} (hS : MeasurableSet S) :
    ∫⁻ x, Metric.infEDist x S ∂μ ≤ wassersteinSet μ S :=
  le_iInf fun ν ↦ le_iInf fun _ ↦ le_iInf fun hνS ↦
    lintegral_infEDist_le_wasserstein1 μ ν hS hνS

/-- Helper: `ENNReal.ofReal (Metric.infDist x S) = Metric.infEDist x S` when `S.Nonempty`. -/
lemma ofReal_infDist_eq_infEDist {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : S.Nonempty) (x : E) :
    ENNReal.ofReal (Metric.infDist x S) = Metric.infEDist x S := by
  rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)]

/-- For a nonempty closed convex set `S` in `EuclideanSpace ℝ (Fin d)`, the metric projection onto
`S` is 1-Lipschitz, yielding the exact identity `W(μ, S) = ∫⁻ x, infEDist x S ∂μ` (Definition A.2,
lines 656–668). -/
theorem wassersteinSet_eq_lintegral_infEDist {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    wassersteinSet μ S = ∫⁻ x, Metric.infEDist x S ∂μ := by
  apply le_antisymm _ (lintegral_infEDist_le_wassersteinSet μ hS_closed.measurableSet)
  have hex : ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ y ∈ S, Metric.infDist x S = ‖x - y‖ := fun x ↦ by
    obtain ⟨y, hyS, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete
      hS_conv x
    refine ⟨y, hyS, ?_⟩
    rw [Metric.infDist_eq_iInf]
    simpa [dist_eq_norm] using hmin.symm
  choose p hpS hpdist using hex
  have hvar : ∀ x, ∀ y ∈ S, ⟪x - p x, y - p x⟫ ≤ 0 := by
    intro x y hyS
    by_contra hlt
    push Not at hlt
    have hne : y - p x ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hlt
      exact lt_irrefl 0 hlt
    have hnorm_pos : 0 < ‖y - p x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set t : ℝ := min 1 (⟪x - p x, y - p x⟫ / ‖y - p x‖ ^ 2)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt hnorm_pos)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htle : t ≤ ⟪x - p x, y - p x⟫ / ‖y - p x‖ ^ 2 := min_le_right _ _
    set z : EuclideanSpace ℝ (Fin d) := (1 - t) • p x + t • y
    have hzS : z ∈ S := hS_conv (hpS x) hyS (by linarith) ht0.le (by ring)
    have hxz : x - z = (x - p x) - t • (y - p x) := by
      simp only [z]
      module
    have hsq : ‖x - z‖ ^ 2 < ‖x - p x‖ ^ 2 := by
      rw [hxz, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
        inner_smul_right]
      have h1 : t * ‖y - p x‖ ^ 2 ≤ ⟪x - p x, y - p x⟫ := (le_div_iff₀ hnorm_pos).mp htle
      nlinarith
    have hle : ‖x - p x‖ ≤ ‖x - z‖ := by
      rw [← hpdist x]
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hzS
    have hle_sq : ‖x - p x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      nlinarith [norm_nonneg (x - p x), norm_nonneg (x - z)]
    linarith
  have hp_lip : LipschitzWith 1 p := by
    intro x₁ x₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hvar x₁ (p x₂) (hpS x₂)
    have h2 := hvar x₂ (p x₁) (hpS x₁)
    have h3 : ‖p x₁ - p x₂‖ ^ 2 ≤ ⟪x₁ - x₂, p x₁ - p x₂⟫ := by
      have hsub : ⟪(x₁ - p x₁) - (x₂ - p x₂), p x₁ - p x₂⟫ ≥ 0 := by
        rw [inner_sub_left]
        have h1' : ⟪x₁ - p x₁, p x₁ - p x₂⟫ ≥ 0 := by
          have : p x₁ - p x₂ = -(p x₂ - p x₁) := by abel
          rw [this, inner_neg_right]
          linarith
        linarith
      have heq : (x₁ - p x₁) - (x₂ - p x₂) = (x₁ - x₂) - (p x₁ - p x₂) := by abel
      rw [heq, inner_sub_left, real_inner_self_eq_norm_sq] at hsub
      linarith
    have hcs := real_inner_le_norm (x₁ - x₂) (p x₁ - p x₂)
    have h4 : ‖p x₁ - p x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p x₁ - p x₂‖ := h3.trans hcs
    by_cases h0 : ‖p x₁ - p x₂‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖p x₁ - p x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hp_meas : Measurable p := hp_lip.continuous.measurable
  have hprob : IsProbabilityMeasure (μ.map p) :=
    ⟨by rw [Measure.map_apply hp_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp : (μ.map p) Sᶜ = 0 := by
    rw [Measure.map_apply hp_meas hS_closed.measurableSet.compl]
    have hempty : p ⁻¹' Sᶜ = ∅ := by
      ext x
      simp [hpS x]
    rw [hempty, measure_empty]
  refine iInf_le_of_le (μ.map p) (iInf_le_of_le hprob (iInf_le_of_le hsupp ?_))
  calc wasserstein1 μ (μ.map p)
      = wasserstein1 (μ.map id) (μ.map p) := by simp
    _ ≤ ∫⁻ x, edist x (p x) ∂μ :=
        wasserstein1_map_le_lintegral μ aestronglyMeasurable_id
          hp_lip.continuous.aestronglyMeasurable
    _ = ∫⁻ x, Metric.infEDist x S ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [edist_dist, dist_eq_norm, ← hpdist x, ofReal_infDist_eq_infEDist hS_ne]

/-! ### 2. Canonical Distributions: Uniform Hypercube, Uniform on a Set, Standard Normal -/

/-- The uniform probability distribution on `[0, 1] ⊆ ℝ`. -/
def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

lemma uniformUnit_def : uniformUnit = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnit := by
  constructor
  simp [uniformUnit, Real.volume_Icc]

/-- The unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Icc (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext x
    simp [unitCube, Pi.le_def, forall_and]
  rw [← hpre, hpres.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- The uniform probability distribution `U([0, 1]^d)` on the unit hypercube in `ℝ^d`. -/
def uniformCube (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitCube d)

lemma uniformCube_def (d : ℕ) : uniformCube d = volume.restrict (unitCube d) := by rfl

lemma ae_mem_unitCube (d : ℕ) : ∀ᵐ x ∂(uniformCube d), x ∈ unitCube d :=
  ae_restrict_mem (measurableSet_unitCube d)

instance isProbabilityMeasure_uniformCube (d : ℕ) : IsProbabilityMeasure (uniformCube d) := by
  constructor
  rw [uniformCube, Measure.restrict_apply_univ, volume_unitCube]

/-- The uniform probability distribution `U_B` on a measurable set `B ⊆ ℝ^d` of positive finite
Lebesgue measure. -/
def uniformSet {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume B)⁻¹ • volume.restrict B

lemma uniformSet_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) :
    uniformSet B = (volume B)⁻¹ • volume.restrict B := by rfl

lemma isProbabilityMeasure_uniformSet {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB0 : volume B ≠ 0) (hBtop : volume B ≠ ⊤) :
    IsProbabilityMeasure (uniformSet B) := by
  constructor
  simp [uniformSet, ENNReal.inv_mul_cancel hB0 hBtop]

/-- The standard univariate normal distribution `N(0, 1)`. -/
def stdNormal : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

lemma stdNormal_def : stdNormal = ProbabilityTheory.gaussianReal 0 1 := by rfl

instance isProbabilityMeasure_stdNormal : IsProbabilityMeasure stdNormal := by
  unfold stdNormal
  infer_instance

/-- The standard normal cumulative distribution function `Φ(x)`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf stdNormal x

lemma stdNormalCDF_eq (x : ℝ) : stdNormalCDF x = ProbabilityTheory.cdf (gaussianReal 0 1) x := by
  rfl

/-- The inverse standard normal CDF `Φ⁻¹(u)` (the quantile function of `N(0, 1)`). -/
def stdNormalInvCDF (u : ℝ) : ℝ :=
  stdNormal.quantile u

lemma stdNormalInvCDF_def (u : ℝ) : stdNormalInvCDF u = (gaussianReal 0 1).quantile u := by rfl

/-! ### 3. Neural Network Node Counts and Realizations -/

/-- Total number of nodes `N = ∑_{i=0}^L n_i` in an `ANN` (Section 1.2). -/
def totalNodes (Φ : NeuralNetwork.ANN) : ℕ :=
  ∑ i ∈ Finset.range (Φ.length + 1), Φ.dimAt i

lemma totalNodes_def (Φ : NeuralNetwork.ANN) :
    totalNodes Φ = ∑ i ∈ Finset.range (Φ.length + 1), Φ.dimAt i := by rfl

/-- Number of hidden nodes `∑_{i=1}^{L-1} n_i` in an `ANN`. -/
def hiddenNodes (Φ : NeuralNetwork.ANN) : ℕ :=
  ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i

lemma hiddenNodes_def (Φ : NeuralNetwork.ANN) :
    hiddenNodes Φ = ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i := by rfl

lemma hiddenNodes_le_totalNodes (Φ : NeuralNetwork.ANN) : hiddenNodes Φ ≤ totalNodes Φ := by
  unfold hiddenNodes totalNodes
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_range]
  omega

/-- Total node decomposition: `totalNodes Φ = Φ.inDim + hiddenNodes Φ + Φ.outDim`. -/
lemma totalNodes_eq_inDim_add_hiddenNodes_add_outDim (Φ : NeuralNetwork.ANN) :
    totalNodes Φ = Φ.inDim + hiddenNodes Φ + Φ.outDim := by
  unfold totalNodes hiddenNodes
  have hlen : 1 ≤ Φ.length := Φ.one_le_length
  rw [Finset.sum_range_succ, Φ.dimAt_length]
  have hsplit : Finset.range Φ.length = insert 0 (Finset.Ico 1 Φ.length) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Φ.dimAt_zero]

/-- ReLU realization of an `ANN` on Euclidean spaces `ℝ^{inDim} → ℝ^{outDim}`. -/
def realizeEuclid (Φ : NeuralNetwork.ANN) (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    EuclideanSpace ℝ (Fin Φ.outDim) :=
  (EuclideanSpace.equiv (Fin Φ.outDim) ℝ).symm
    (Φ.realize NeuralNetwork.relu (EuclideanSpace.equiv (Fin Φ.inDim) ℝ x))

lemma realizeEuclid_def (Φ : NeuralNetwork.ANN) (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    realizeEuclid Φ x = (EuclideanSpace.equiv (Fin Φ.outDim) ℝ).symm
      (Φ.realize NeuralNetwork.relu (EuclideanSpace.equiv (Fin Φ.inDim) ℝ x)) := by rfl

lemma continuous_realizeEuclid (Φ : NeuralNetwork.ANN) : Continuous (realizeEuclid Φ) :=
  (EuclideanSpace.equiv (Fin Φ.outDim) ℝ).symm.continuous.comp
    ((Φ.continuous_realize NeuralNetwork.continuous_relu).comp
      (EuclideanSpace.equiv (Fin Φ.inDim) ℝ).continuous)

/-- Scalar ReLU realization `ℝ → ℝ` of an `ANN` with `inDim = 1` and `outDim = 1`. -/
def realizeScalar (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : ℝ :=
  Φ.realizeAt NeuralNetwork.relu hin hout ![x] 0

lemma realizeScalar_def (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : realizeScalar Φ hin hout x = Φ.realizeAt NeuralNetwork.relu hin hout ![x] 0 := by rfl

lemma continuous_realizeScalar (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) : Continuous (realizeScalar Φ hin hout) := by
  unfold realizeScalar
  have h1 : Continuous (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id
  have h2 := Φ.continuous_realizeAt NeuralNetwork.continuous_relu hin hout
  exact (continuous_apply 0).comp (h2.comp h1)

/-! ### 4. Piecewise Affine Functions -/

/-- A function `f : ℝ^n → ℝ^d` is piecewise affine with at most `N_A` convex pieces if `ℝ^n` can
be covered by `k ≤ N_A` convex sets on each of which `f` agrees with an affine map. -/
@[expose] def IsPiecewiseAffine {n d : ℕ} (f : (Fin n → ℝ) → (Fin d → ℝ)) (N_A : ℕ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ N_A) (pieces : Fin k → Set (Fin n → ℝ)),
    (∀ i, Convex ℝ (pieces i)) ∧
    (⋃ i, pieces i) = Set.univ ∧
    ∀ i, ∃ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ),
      ∀ x ∈ pieces i, f x = A.mulVec x + b

/-- Euclidean-space version of `IsPiecewiseAffine`. -/
@[expose] def IsPiecewiseAffineEuclid {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (N_A : ℕ) : Prop :=
  IsPiecewiseAffine (fun x ↦ (f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)).ofLp) N_A

/-- A univariate function `f : ℝ → ℝ` is piecewise affine with at most `N_A` convex pieces on a set
`I ⊆ ℝ`. -/
@[expose] def IsPiecewiseAffine1D (f : ℝ → ℝ) (I : Set ℝ) (N_A : ℕ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ N_A) (pieces : Fin k → Set ℝ),
    (∀ i, Convex ℝ (pieces i)) ∧
    I ⊆ (⋃ i, pieces i) ∧
    ∀ i, ∃ (a b : ℝ), ∀ x ∈ pieces i, f x = a * x + b

/-! ### 5. ReLU/Step Neural Networks (Section 3.2) -/

/-- The Heaviside step activation `H(x) = 1[x > 0]` (Section 3.2, line 271). -/
@[expose] def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Coordinatewise mixed ReLU/Step activation determined by a Boolean mask `mask : Fin k → Bool`
(`true` selects `heaviside`, `false` selects `relu`). -/
@[expose] def mixedAct {k : ℕ} (mask : Fin k → Bool) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ if mask i then heaviside (x i) else NeuralNetwork.relu (x i)

/-- Inductive chain of affine layers interleaved with mixed ReLU/Step hidden activations. -/
inductive ReluStepChain : ℕ → ℕ → Type where
  | single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ReluStepChain m n
  | cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k) (mask : Fin k → Bool)
      (tail : ReluStepChain k n) : ReluStepChain m n

namespace ReluStepChain

/-- Number of affine layers in a `ReluStepChain`. -/
@[expose] def length : {m n : ℕ} → ReluStepChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ _ tail => tail.length + 1

/-- Total number of nodes `∑_{i=0}^L n_i` in a `ReluStepChain`. -/
@[expose] def totalNodes : {m n : ℕ} → ReluStepChain m n → ℕ
  | m, n, single _ => m + n
  | m, _, cons _ _ tail => m + tail.totalNodes

/-- Number of hidden nodes in a `ReluStepChain`. -/
@[expose] def hiddenNodes : {m n : ℕ} → ReluStepChain m n → ℕ
  | _, _, single _ => 0
  | _, _, cons (k := k) _ _ tail => k + tail.hiddenNodes

/-- Realization of a `ReluStepChain` using `relu` and `heaviside`. -/
@[expose] def realize : {m n : ℕ} → ReluStepChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, x => L.eval x
  | _, _, cons head mask tail, x => tail.realize (mixedAct mask (head.eval x))

/-- Lift a pure ReLU `ANNChain` to a `ReluStepChain` with all-`false` step masks. -/
@[expose] def ofANNChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → ReluStepChain m n
  | _, _, NeuralNetwork.ANNChain.single L => single L
  | _, _, NeuralNetwork.ANNChain.cons head tail =>
      cons head (fun _ ↦ false) (ofANNChain tail)

lemma realize_ofANNChain : ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (x : Fin m → ℝ),
    (ofANNChain c).realize x = c.realize NeuralNetwork.relu x
  | _, _, NeuralNetwork.ANNChain.single _, _ => rfl
  | _, _, NeuralNetwork.ANNChain.cons head tail, x => by
      simp only [ofANNChain, realize, NeuralNetwork.ANNChain.realize]
      exact realize_ofANNChain tail _

end ReluStepChain

/-- Bundled ReLU/Step neural network (Section 3.2). -/
structure ReluStepANN where
  /-- Input dimension of the network. -/
  inDim : ℕ
  /-- Output dimension of the network. -/
  outDim : ℕ
  /-- Underlying layer chain from `Fin inDim → ℝ` to `Fin outDim → ℝ`. -/
  chain : ReluStepChain inDim outDim

namespace ReluStepANN

/-- Number of affine layers in a ReLU/Step network. -/
def length (Φ : ReluStepANN) : ℕ := Φ.chain.length
/-- Total node count (input, hidden, and output nodes) of a ReLU/Step network. -/
def totalNodes (Φ : ReluStepANN) : ℕ := Φ.chain.totalNodes
/-- Total number of hidden nodes in a ReLU/Step network. -/
def hiddenNodes (Φ : ReluStepANN) : ℕ := Φ.chain.hiddenNodes
/-- Realization of a ReLU/Step network as a function `Fin Φ.inDim → ℝ → Fin Φ.outDim → ℝ`. -/
def realize (Φ : ReluStepANN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ := Φ.chain.realize x

lemma length_def (Φ : ReluStepANN) : Φ.length = Φ.chain.length := by rfl
lemma totalNodes_def (Φ : ReluStepANN) : Φ.totalNodes = Φ.chain.totalNodes := by rfl
lemma hiddenNodes_def (Φ : ReluStepANN) : Φ.hiddenNodes = Φ.chain.hiddenNodes := by rfl
lemma realize_def (Φ : ReluStepANN) (x : Fin Φ.inDim → ℝ) :
    Φ.realize x = Φ.chain.realize x := by rfl

end ReluStepANN

/-! ### 6. Composition Approximation Lemma (Lemma B.1) -/

/-- **Lemma B.1 (`compositionlemma`)**: If `f, f̃ : A → B` and `g, g̃ : B → C` satisfy
`‖f̃(x) - f(x)‖ ≤ ε / (2 L_g)` for all `x ∈ A` (where `g` is `L_g`-Lipschitz on `B`) and
`‖g̃(y) - g(y)‖ ≤ ε / 2` for all `y ∈ B`, then `‖g̃(f̃(x)) - g(f(x))‖ ≤ ε` for all `x ∈ A`.
(Note: the paper's statement line 1007 reverses the composition order to `f ∘ g`, whereas the
types and proof lines 1014–1018 use `g ∘ f`.) -/
theorem composition_approx {X Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {A : Set X} {B : Set Y}
    {f f_tilde : X → Y} {g g_tilde : Y → Z} {ε L_g : ℝ}
    (hL : 0 < L_g)
    (hf_maps : Set.MapsTo f A B) (hf_tilde_maps : Set.MapsTo f_tilde A B)
    (hg_lip : ∀ y₁ ∈ B, ∀ y₂ ∈ B, dist (g y₁) (g y₂) ≤ L_g * dist y₁ y₂)
    (hf_err : ∀ x ∈ A, dist (f_tilde x) (f x) ≤ ε / (2 * L_g))
    (hg_err : ∀ y ∈ B, dist (g_tilde y) (g y) ≤ ε / 2) :
    ∀ x ∈ A, dist (g_tilde (f_tilde x)) (g (f x)) ≤ ε := by
  intro x hx
  have h1 := hg_err (f_tilde x) (hf_tilde_maps hx)
  have h2 := hg_lip (f_tilde x) (hf_tilde_maps hx) (f x) (hf_maps hx)
  have h3 := hf_err x hx
  have hmul : L_g * dist (f_tilde x) (f x) ≤ ε / 2 := by
    have h4 : L_g * dist (f_tilde x) (f x) ≤ L_g * (ε / (2 * L_g)) :=
      mul_le_mul_of_nonneg_left h3 hL.le
    have h5 : L_g * (ε / (2 * L_g)) = ε / 2 := by field_simp
    linarith
  calc dist (g_tilde (f_tilde x)) (g (f x))
      ≤ dist (g_tilde (f_tilde x)) (g (f_tilde x)) + dist (g (f_tilde x)) (g (f x)) :=
        dist_triangle _ _ _
    _ ≤ ε / 2 + L_g * dist (f_tilde x) (f x) := add_le_add h1 h2
    _ ≤ ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### 7. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `IsPiecewiseAffine` and `IsPiecewiseAffine1D`. -/
theorem exists_isPiecewiseAffine_witness :
    IsPiecewiseAffine (fun x : Fin 1 → ℝ ↦ x) 1 ∧
    IsPiecewiseAffine1D (fun x : ℝ ↦ 2 * x + 1) Set.univ 1 := by
  refine ⟨⟨1, le_rfl, fun _ ↦ Set.univ, fun _ ↦ convex_univ, Set.iUnion_const _, fun _ ↦
    ⟨1, 0, fun x _ ↦ by simp⟩⟩,
    ⟨1, le_rfl, fun _ ↦ Set.univ, fun _ ↦ convex_univ, by rw [Set.iUnion_const], fun _ ↦
    ⟨2, 1, fun x _ ↦ rfl⟩⟩⟩

/-- Non-vacuity witness for `ReluStepChain`: a 1-hidden-node step network computing `H(x)`. -/
theorem exists_reluStepChain_witness :
    ∃ c : ReluStepChain 1 1, c.hiddenNodes = 1 ∧
      c.realize ![(-1 : ℝ)] 0 = 0 ∧ c.realize ![(1 : ℝ)] 0 = 1 := by
  let L₁ : NeuralNetwork.AffineLayer 1 1 := ⟨1, 0⟩
  let L₂ : NeuralNetwork.AffineLayer 1 1 := ⟨1, 0⟩
  refine ⟨ReluStepChain.cons L₁ (fun _ ↦ true) (ReluStepChain.single L₂), rfl, ?_, ?_⟩
  · simp [ReluStepChain.realize, mixedAct, heaviside, L₁, L₂, NeuralNetwork.AffineLayer.eval]
  · simp [ReluStepChain.realize, mixedAct, heaviside, L₁, L₂, NeuralNetwork.AffineLayer.eval]

end Papers.arxiv_1810_11158
