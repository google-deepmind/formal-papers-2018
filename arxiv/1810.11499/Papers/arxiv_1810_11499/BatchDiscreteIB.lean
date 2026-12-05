module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parinaz Farajiparvar, Ahmad Beirami,
   Matthew Nokleby, "Information Bottleneck Methods for Distributed Learning", arXiv:1810.11499
   (v1), https://arxiv.org/abs/1810.11499. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11499.BatchHistogram

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Iterative Histogram Information Bottleneck Algorithm and Variational Optimality

Formalization of the iterative histogram Information Bottleneck algorithm and variational
optimality (`results_batch.tex`, Section III.A) of Farajiparvar, Beirami, and Nokleby,
*Information Bottleneck Methods for Distributed Learning* (`arXiv:1810.11499v1`), proved under
standard Lean axioms.

## Main declarations

- **Histogram conditional entropy and variational IB functional**: `histogramCondEntropy`,
  `histogramCondEntropy_eq_sampleCondEntropy`, `histogramIBVariationalObj`,
  `histogramIBVariationalObj_self`, `histogramIBVariationalObj_sub_self_eq`.
- **Iterative histogram IB algorithm and monotone descent**: `histogramIBPartitionFn`,
  `histogramIBPartitionFn_pos`, `histogramIBGibbsStep`, `histogramIBStep`, `histogramIBIter`,
  `histogramIBLagrangian_histogramIBStep_le`, `antitone_histogramIBLagrangian_histogramIBIter`,
  `histogramIBLagrangian_minimizer_eq_gibbs`.
- **Counterexample to unnormalized literal updates**:
  `exists_counterexample_unnormalized_histogramIB_update`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

section SharedDiscreteHelpers

variable {A B : Type*}

/-- Nonnegativity of discrete KL divergence between PMFs when `p ≪ q`. -/
theorem discreteKLDiv_pmf_nonneg_bd [Fintype A] (p q : PMF A)
    (hsupp : ∀ a : A, (q a).toReal = 0 → (p a).toReal = 0) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one hsupp

/-- Zero discrete KL divergence characterizes equality of PMFs when `p ≪ q`. -/
theorem discreteKLDiv_pmf_eq_zero_iff_bd [Fintype A] (p q : PMF A)
    (hsupp : ∀ a : A, (q a).toReal = 0 → (p a).toReal = 0) :
    discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, by rintro rfl; exact discreteKLDiv_self _⟩
  have hsub : p.support ⊆ q.support := fun a ha ↦ (q.mem_support_iff a).mpr fun hq0 ↦
    (ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)).ne'
      (hsupp a (by simp [hq0]))
  have hce := pmfCrossEntropyReal_eq_pmfShannonEntropyReal_add_discreteKLDiv hsub
  rw [hkl, add_zero] at hce
  refine (pmfCrossEntropy_eq_pmfShannonEntropy_iff ?_).mp ?_
  · rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]; exact ENNReal.ofReal_ne_top
  · rw [pmfCrossEntropy_fintype hsub, ← pmfCrossEntropyReal_def, hce,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

/-- Fiberwise sum decomposition of a finite sum along `f : U → V`. -/
theorem sum_eq_sum_fiber_of_map {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (f : U → V) (g : U → M) :
    ∑ u : U, g u = ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u ↦ f u = v), g u :=
  (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) g).symm

/-- Input-entropy minus average posterior-entropy identity:
`I(U; V) = H(U) - ∑ v, p(v) H(U | V = v)`. -/
theorem channelMutualInfoNat_eq_input_sub_posterior {U V : Type*} [Fintype U] [Fintype V]
    (p : PMF U) (W : DiscreteChannel U V) :
    channelMutualInfoNat p W = pmfShannonEntropyReal p -
      ∑ v : V, if hv : channelOutputPMF p W v = 0 then 0 else
        (channelOutputPMF p W v).toReal * pmfShannonEntropyReal
          (((channelJointPMF p W).fiberCond Prod.snd v
            (by rwa [map_snd_channelJointPMF])).map Prod.fst) := by
  classical
  rw [channelMutualInfoNat_def, pmfShannonEntropyReal_def]
  have hpost_mul : ∀ (v : V) (hv : channelOutputPMF p W v ≠ 0) (u : U),
      (channelOutputPMF p W v).toReal * ((((channelJointPMF p W).fiberCond Prod.snd v
        (by rwa [map_snd_channelJointPMF])).map Prod.fst) u).toReal =
        (p u).toReal * (W u v).toReal := fun v hv u ↦ by
    have hpost : (((channelJointPMF p W).fiberCond Prod.snd v
        (by rwa [map_snd_channelJointPMF])).map Prod.fst) u =
        channelJointPMF p W (u, v) / channelOutputPMF p W v := by
      rw [PMF.map_apply, tsum_eq_single (u, v)]
      · simp [PMF.fiberCond_apply, map_snd_channelJointPMF, div_eq_mul_inv]
      · rintro ⟨u', v'⟩ hne; by_cases hu : u = u'
        · subst hu; simp [PMF.fiberCond_apply, show v' ≠ v from fun h ↦ hne (Prod.ext rfl h)]
        · simp [hu]
    rw [hpost, ENNReal.toReal_div,
      mul_div_cancel₀ _ (ENNReal.toReal_pos hv ((channelOutputPMF p W).apply_ne_top v)).ne',
      channelJointPMF_apply, ENNReal.toReal_mul]
  have hp_ent : ∑ u : U, Real.negMulLog (p u).toReal =
      ∑ u : U, ∑ v : V, (p u).toReal * (W u v).toReal * (-Real.log (p u).toReal) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [Real.negMulLog, ← Finset.sum_mul, ← Finset.mul_sum, (W u).sum_toReal_eq_one, mul_one]
      ring
  have hcond_ent : (∑ v : V, if hv : channelOutputPMF p W v = 0 then 0 else
        (channelOutputPMF p W v).toReal * pmfShannonEntropyReal
          (((channelJointPMF p W).fiberCond Prod.snd v
            (by rwa [map_snd_channelJointPMF])).map Prod.fst)) =
      ∑ u : U, ∑ v : V, (p u).toReal * (W u v).toReal *
        if hv : channelOutputPMF p W v = 0 then 0 else
          (-Real.log ((((channelJointPMF p W).fiberCond Prod.snd v
            (by rwa [map_snd_channelJointPMF])).map Prod.fst) u).toReal) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : channelOutputPMF p W v = 0
    · simp [hv]
    · simp only [hv, ↓reduceDIte, pmfShannonEntropyReal_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Real.negMulLog, mul_neg, neg_mul, mul_neg, ← mul_assoc, hpost_mul v hv u]
  rw [hp_ent, hcond_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h0 : (p u).toReal * (W u v).toReal = 0
  · rcases mul_eq_zero.mp h0 with hp0 | hw0 <;> [simp [hp0]; simp [hw0]]
  · have hq_ne : (channelOutputPMF p W v).toReal ≠ 0 := fun hq0 ↦ by
      have hle : channelJointPMF p W (u, v) ≤ channelOutputPMF p W v := by
        rw [← map_snd_channelJointPMF p W, PMF.map_apply]
        exact le_trans (by simp) (le_tsum (fun z : U × V ↦ if v = z.2 then channelJointPMF p W z
          else 0) (u, v))
      have hq0' : channelOutputPMF p W v = 0 := by
        by_contra hne
        exact (ENNReal.toReal_pos hne ((channelOutputPMF p W).apply_ne_top v)).ne' hq0
      have hj0 := le_antisymm (hle.trans hq0'.le) zero_le
      rw [channelJointPMF_apply] at hj0
      exact h0 (by rw [← ENNReal.toReal_mul, hj0, ENNReal.toReal_zero])
    have hv : channelOutputPMF p W v ≠ 0 := fun hv0 ↦ hq_ne (by simp [hv0])
    simp only [hv, ↓reduceDIte]
    have hpost_ne : ((((channelJointPMF p W).fiberCond Prod.snd v
        (by rwa [map_snd_channelJointPMF])).map Prod.fst) u).toReal ≠ 0 :=
      fun hp0 ↦ h0 (by rw [← hpost_mul v hv u, hp0, mul_zero])
    have hratio : (W u v).toReal / (channelOutputPMF p W v).toReal =
        ((((channelJointPMF p W).fiberCond Prod.snd v
          (by rwa [map_snd_channelJointPMF])).map Prod.fst) u).toReal / (p u).toReal := by
      rw [div_eq_div_iff hq_ne (left_ne_zero_of_mul h0)]; linarith [hpost_mul v hv u]
    rw [hratio, Real.log_div hpost_ne (left_ne_zero_of_mul h0)]; ring

end SharedDiscreteHelpers

section PrivateHelpers

variable {A B : Type*}

private lemma joint_le_map_fst_bd (q : PMF (A × B)) (a : A) (b : B) :
    q (a, b) ≤ q.map Prod.fst a := by
  classical
  rw [PMF.map_apply]
  exact le_trans (by simp) (le_tsum (fun z : A × B ↦ if a = z.1 then q z else 0) (a, b))

end PrivateHelpers

section IterativeHistogramIB

variable {Θ X T : Type*}

/-- Conditional entropy `H(X | H_k)` of `X` given the empirical histogram `H_k`. -/
def histogramCondEntropy [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    [Fintype (Sym X k)] : ℝ :=
  ∑ h : Sym X k, (histogramMarginalPMF prior likelihood k h).toReal *
    pmfShannonEntropyReal (histogramPredictivePMF prior likelihood k h)

/-- Definitional unfolding of `histogramCondEntropy`. -/
theorem histogramCondEntropy_def [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) [Fintype (Sym X k)] : histogramCondEntropy prior likelihood k =
      ∑ h : Sym X k, (histogramMarginalPMF prior likelihood k h).toReal *
        pmfShannonEntropyReal (histogramPredictivePMF prior likelihood k h) := by rfl

/-- Histogram conditional entropy equals sample conditional entropy: `H(X | H_k) = H(X | X^k)`. -/
theorem histogramCondEntropy_eq_sampleCondEntropy [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] :
    histogramCondEntropy prior likelihood k = sampleCondEntropy prior likelihood k := by
  classical
  rw [histogramCondEntropy_def, sampleCondEntropy_def, sum_eq_sum_fiber_of_map sampleHistogram]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [toReal_histogramMarginalPMF_eq_sum_fiber, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xs hxs ↦ ?_
  by_cases hsm : sampleMarginalPMF prior likelihood k xs = 0
  · simp [hsm]
  · rw [(samplePredictivePMF_eq_histogramPredictivePMF hsm).2, (Finset.mem_filter.mp hxs).2]

/-- Three-variable IB variational functional `F(q, r, s) = E[log(q(t|H_k)/r(t))] +
β E[D_KL(p(·|H_k) ‖ s(·|t))]` (Tishby–Pereira–Bialek alternating minimization objective). -/
def histogramIBVariationalObj [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) (r : PMF T) (s : T → PMF X) : ℝ :=
  baObjective (histogramMarginalPMF prior likelihood k)
    (fun h t ↦ discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
      (fun x ↦ (s t x).toReal)) β q r

/-- Definitional unfolding of `histogramIBVariationalObj`. -/
theorem histogramIBVariationalObj_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) (r : PMF T) (s : T → PMF X) :
    histogramIBVariationalObj prior likelihood k β q r s =
      baObjective (histogramMarginalPMF prior likelihood k)
        (fun h t ↦ discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
          (fun x ↦ (s t x).toReal)) β q r := by rfl

private lemma histogramFeatureCondEntropy_sub_histogramCondEntropy [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)]
    (q : DiscreteChannel (Sym X k) T) :
    histogramFeatureCondEntropy prior likelihood k q - histogramCondEntropy prior likelihood k =
      expectedDistortion (histogramMarginalPMF prior likelihood k) q
        (fun h t ↦ discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
          (fun x ↦ (histogramFeaturePredictivePMF prior likelihood k q t x).toReal)) := by
  classical
  have hL := featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv prior likelihood k
    (liftHistogramEncoder q)
  rw [featureCondEntropy_liftHistogramEncoder, ← histogramCondEntropy_eq_sampleCondEntropy,
    sum_eq_sum_fiber_of_map sampleHistogram] at hL
  rw [hL, expectedDistortion_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [toReal_histogramMarginalPMF_eq_sum_fiber, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xs hxs ↦ ?_
  by_cases hsm : sampleMarginalPMF prior likelihood k xs = 0
  · simp [hsm]
  · rw [liftHistogramEncoder_apply, featurePredictivePMF_liftHistogramEncoder,
      (samplePredictivePMF_eq_histogramPredictivePMF hsm).2, (Finset.mem_filter.mp hxs).2]

/-- Exact variational identity: when `r = p(t)` and `s = p(· | t)` are the induced marginals of
`q`, `histogramIBVariationalObj` differs from `histogramIBLagrangian` by
`β (H(X) - H(X | H_k))`. -/
theorem histogramIBVariationalObj_self [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) :
    histogramIBVariationalObj prior likelihood k β q
        (histogramFeatureMarginalPMF prior likelihood k q)
        (histogramFeaturePredictivePMF prior likelihood k q) =
      histogramIBLagrangian prior likelihood k β q +
        β * (testEntropy prior likelihood - histogramCondEntropy prior likelihood k) := by
  rw [histogramIBVariationalObj_def, histogramFeatureMarginalPMF_def,
    baObjective_channelOutputPMF_eq_rdLagrangian, rdLagrangian_def,
    ← histogramFeatureCondEntropy_sub_histogramCondEntropy, histogramIBLagrangian_def]; ring

/-- **Exact KL Decomposition of the Three-Variable IB Functional**: for any `q`, `r`, `s` with
compatible supports, `F(q, r, s) - F(q, p_T, p_{X|T}) = D_KL(p_T ‖ r) +
β ∑_t p(t) D_KL(p(· | t) ‖ s(· | t))`. -/
theorem histogramIBVariationalObj_sub_self_eq [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) (r : PMF T) (s : T → PMF X)
    (hr : ∀ t : T, histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 → r t ≠ 0)
    (hs : ∀ (t : T) (x : X), histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 →
      histogramFeaturePredictivePMF prior likelihood k q t x ≠ 0 → s t x ≠ 0) :
    histogramIBVariationalObj prior likelihood k β q r s -
        histogramIBVariationalObj prior likelihood k β q
          (histogramFeatureMarginalPMF prior likelihood k q)
          (histogramFeaturePredictivePMF prior likelihood k q) =
      discreteKLDiv (fun t ↦ (histogramFeatureMarginalPMF prior likelihood k q t).toReal)
          (fun t ↦ (r t).toReal) +
        β * ∑ t : T, (histogramFeatureMarginalPMF prior likelihood k q t).toReal *
          discreteKLDiv (fun x ↦ (histogramFeaturePredictivePMF prior likelihood k q t x).toReal)
            (fun x ↦ (s t x).toReal) := by
  let pH := histogramMarginalPMF prior likelihood k
  let pPred := histogramPredictivePMF prior likelihood k
  let mT := histogramFeatureMarginalPMF prior likelihood k q
  let fPred := histogramFeaturePredictivePMF prior likelihood k q
  have h1 := baObjective_sub_rdLagrangian_eq_discreteKLDiv pH
    (fun h t ↦ discreteKLDiv (fun x ↦ (pPred h x).toReal) (fun x ↦ (s t x).toReal)) β q r
    fun t ht ↦ hr t (by rwa [histogramFeatureMarginalPMF_def])
  rw [← histogramFeatureMarginalPMF_def] at h1
  have h2 : histogramIBVariationalObj prior likelihood k β q mT fPred =
      rdLagrangian pH (fun h t ↦ discreteKLDiv (fun x ↦ (pPred h x).toReal)
        (fun x ↦ (fPred t x).toReal)) β q := by
    dsimp only [mT]
    rw [histogramIBVariationalObj_def, histogramFeatureMarginalPMF_def,
      baObjective_channelOutputPMF_eq_rdLagrangian]
  have hdist : expectedDistortion pH q
      (fun h t ↦ discreteKLDiv (fun x ↦ (pPred h x).toReal) (fun x ↦ (s t x).toReal)) -
      expectedDistortion pH q
        (fun h t ↦ discreteKLDiv (fun x ↦ (pPred h x).toReal) (fun x ↦ (fPred t x).toReal)) =
      ∑ t : T, (mT t).toReal *
        discreteKLDiv (fun x ↦ (fPred t x).toReal) (fun x ↦ (s t x).toReal) := by
    rw [expectedDistortion_def, expectedDistortion_def, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    have hterm : ∀ h : Sym X k,
        (pH h).toReal * (q h t).toReal *
            discreteKLDiv (fun x ↦ (pPred h x).toReal) (fun x ↦ (s t x).toReal) -
          (pH h).toReal * (q h t).toReal *
            discreteKLDiv (fun x ↦ (pPred h x).toReal) (fun x ↦ (fPred t x).toReal) =
        ∑ x : X, (pH h).toReal * (q h t).toReal * (pPred h x).toReal *
          Real.log ((fPred t x).toReal / (s t x).toReal) := fun h ↦ by
      rw [← mul_sub, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hw : (pH h).toReal * (q h t).toReal = 0
      · simp [hw]
      · by_cases hpx : (pPred h x).toReal = 0
        · simp [hpx]
        · have hph_ne : pH h ≠ 0 := fun h0 ↦ hw (by simp [h0])
          have hq_ne : q h t ≠ 0 := fun h0 ↦ hw (by simp [h0])
          have hm_ne : mT t ≠ 0 := fun h0 ↦ by
            dsimp only [mT] at h0; rw [histogramFeatureMarginalPMF_def,
              channelOutputPMF_apply_fintype] at h0
            exact mul_ne_zero hph_ne hq_ne (Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h))
          have hjt_ne : histogramTestFeatureJointPMF prior likelihood k q (x, t) ≠ 0 :=
            fun h0 ↦ by
            rw [histogramTestFeatureJointPMF_apply] at h0
            have hhx_ne : histogramTestJointPMF prior likelihood k (h, x) ≠ 0 := fun hj0 ↦ by
              have := toReal_histogramTestJointPMF_eq_mul_predictive prior likelihood k h x
              rw [hj0, ENNReal.toReal_zero] at this
              exact mul_ne_zero (ENNReal.toReal_pos hph_ne (pH.apply_ne_top h)).ne' hpx this.symm
            exact mul_ne_zero hhx_ne hq_ne (Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h))
          have hf_ne : fPred t x ≠ 0 := by
            dsimp only [fPred]; rw [histogramFeaturePredictivePMF_apply,
              ite_eq_right_iff.mpr fun h0 ↦ False.elim (hm_ne h0)]
            exact ENNReal.div_ne_zero.mpr ⟨hjt_ne, mT.apply_ne_top t⟩
          have hfx_r := (ENNReal.toReal_pos hf_ne ((fPred t).apply_ne_top x)).ne'
          have hsx_r := (ENNReal.toReal_pos (hs t x hm_ne hf_ne) ((s t).apply_ne_top x)).ne'
          rw [Real.log_div hpx hsx_r, Real.log_div hpx hfx_r, Real.log_div hfx_r hsx_r]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul]
    have hmix : ∑ h : Sym X k, (pH h).toReal * (q h t).toReal * (pPred h x).toReal =
        (mT t).toReal * (fPred t x).toReal := by
      rw [← toReal_histogramTestFeatureJointPMF_eq_mul_predictive,
        histogramTestFeatureJointPMF_apply, ENNReal.toReal_sum fun h _ ↦
          ENNReal.mul_ne_top ((histogramTestJointPMF prior likelihood k).apply_ne_top (h, x))
            ((q h).apply_ne_top t)]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [ENNReal.toReal_mul, toReal_histogramTestJointPMF_eq_mul_predictive]; ring
    rw [hmix, mul_assoc]
  have hβdist := congr_arg (β * ·) hdist
  rw [mul_sub] at hβdist
  dsimp only [pH, pPred, mT, fPred] at h1 h2 hβdist
  rw [h2, histogramIBVariationalObj_def, rdLagrangian_def]
  rw [rdLagrangian_def] at h1
  linarith

/-- Partition function `Z(H_k, β) = ∑_t r(t) exp(-β D_KL(p(· | H_k) ‖ s(· | t)))` of the Gibbs
histogram IB update (`results_batch.tex:13, 36`). -/
def histogramIBPartitionFn [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (r : PMF T) (s : T → PMF X)
    (h : Sym X k) : ℝ :=
  baPartitionFn (fun h' t ↦ discreteKLDiv
    (fun x ↦ (histogramPredictivePMF prior likelihood k h' x).toReal)
    (fun x ↦ (s t x).toReal)) β r h

/-- Definitional unfolding of `histogramIBPartitionFn`. -/
theorem histogramIBPartitionFn_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (r : PMF T) (s : T → PMF X)
    (h : Sym X k) : histogramIBPartitionFn prior likelihood k β r s h =
      ∑ t : T, (r t).toReal * Real.exp (-β *
        discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
          (fun x ↦ (s t x).toReal)) := by rfl

/-- Positivity of the Gibbs partition function `Z(H_k, β) > 0`. -/
theorem histogramIBPartitionFn_pos [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (r : PMF T) (s : T → PMF X)
    (h : Sym X k) : 0 < histogramIBPartitionFn prior likelihood k β r s h :=
  baPartitionFn_pos _ β r h

/-- Gibbs encoder update `q(t | H_k) = (r(t) / Z(H_k, β)) exp(-β D_KL(p(· | H_k) ‖ s(· | t)))`
(`results_batch.tex:13, 36`). -/
def histogramIBGibbsStep [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (r : PMF T) (s : T → PMF X) :
    DiscreteChannel (Sym X k) T :=
  baChannelStep (fun h t ↦ discreteKLDiv
    (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
    (fun x ↦ (s t x).toReal)) β r

/-- Pointwise Gibbs formula for `histogramIBGibbsStep` (`results_batch.tex:13, 36`). -/
@[simp, grind =]
theorem toReal_histogramIBGibbsStep_apply [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (r : PMF T) (s : T → PMF X)
    (h : Sym X k) (t : T) : (histogramIBGibbsStep prior likelihood k β r s h t).toReal =
      (r t).toReal * Real.exp (-β *
          discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
            (fun x ↦ (s t x).toReal)) /
        histogramIBPartitionFn prior likelihood k β r s h :=
  toReal_baChannelStep_apply _ β r h t

/-- One full alternating-minimization step of the iterative histogram IB algorithm. -/
def histogramIBStep [Fintype X] [Fintype T] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (β : ℝ) (q : DiscreteChannel (Sym X k) T) : DiscreteChannel (Sym X k) T :=
  histogramIBGibbsStep prior likelihood k β
    (histogramFeatureMarginalPMF prior likelihood k q)
    (histogramFeaturePredictivePMF prior likelihood k q)

/-- Definitional unfolding of `histogramIBStep`. -/
theorem histogramIBStep_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (q : DiscreteChannel (Sym X k) T) :
    histogramIBStep prior likelihood k β q =
      histogramIBGibbsStep prior likelihood k β
        (histogramFeatureMarginalPMF prior likelihood k q)
        (histogramFeaturePredictivePMF prior likelihood k q) := by rfl

/-- `n`-th iterate of the iterative histogram IB algorithm starting from `q₀`. -/
def histogramIBIter [Fintype X] [Fintype T] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (β : ℝ) (q₀ : DiscreteChannel (Sym X k) T) : ℕ → DiscreteChannel (Sym X k) T
  | 0 => q₀
  | n + 1 => histogramIBStep prior likelihood k β (histogramIBIter prior likelihood k β q₀ n)

/-- Base case of `histogramIBIter`. -/
@[simp, grind =]
theorem histogramIBIter_zero [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (q₀ : DiscreteChannel (Sym X k) T) :
    histogramIBIter prior likelihood k β q₀ 0 = q₀ := by rfl

/-- Inductive step of `histogramIBIter`. -/
@[simp, grind =]
theorem histogramIBIter_succ [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (q₀ : DiscreteChannel (Sym X k) T)
    (n : ℕ) : histogramIBIter prior likelihood k β q₀ (n + 1) =
      histogramIBStep prior likelihood k β (histogramIBIter prior likelihood k β q₀ n) := by rfl

private lemma support_predictive_subset_of_gibbs [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ) (q : DiscreteChannel (Sym X k) T)
    (hfull : ∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 → q h t ≠ 0)
    (t : T) (x : X)
    (ht' : histogramFeatureMarginalPMF prior likelihood k
      (histogramIBStep prior likelihood k β q) t ≠ 0)
    (hx' : histogramFeaturePredictivePMF prior likelihood k
      (histogramIBStep prior likelihood k β q) t x ≠ 0) :
    histogramFeaturePredictivePMF prior likelihood k q t x ≠ 0 := by
  classical
  let q' := histogramIBStep prior likelihood k β q
  have hsupp_t : histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 := by
    let d : Sym X k → T → ℝ := fun h t ↦
      discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
        (fun x ↦ (histogramFeaturePredictivePMF prior likelihood k q t x).toReal)
    have hst := support_channelOutputPMF_baChannelStep (histogramMarginalPMF prior likelihood k)
      d β (histogramFeatureMarginalPMF prior likelihood k q)
    have hht : channelOutputPMF (histogramMarginalPMF prior likelihood k)
        (baChannelStep d β (histogramFeatureMarginalPMF prior likelihood k q)) t ≠ 0 := by
      dsimp only [q', histogramIBStep, histogramIBGibbsStep] at ht'
      rwa [histogramFeatureMarginalPMF_def] at ht'
    exact ((histogramFeatureMarginalPMF prior likelihood k q).mem_support_iff t).mp
      (hst ▸ (PMF.mem_support_iff _ t).mpr hht)
  rw [histogramFeaturePredictivePMF_apply,
    ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht' h0)] at hx'
  have hjt' : histogramTestFeatureJointPMF prior likelihood k q' (x, t) ≠ 0 :=
    (ENNReal.div_ne_zero.mp hx').1
  rw [histogramTestFeatureJointPMF_apply] at hjt'
  obtain ⟨h, _, hhne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjt'
  have hhx_ne : histogramTestJointPMF prior likelihood k (h, x) ≠ 0 := left_ne_zero_of_mul hhne
  have hph_ne : histogramMarginalPMF prior likelihood k h ≠ 0 := fun h0 ↦
    hhx_ne (le_antisymm ((joint_le_map_fst_bd _ h x).trans
      (by rw [map_fst_histogramTestJointPMF, h0])) zero_le)
  rw [histogramFeaturePredictivePMF_apply, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hsupp_t h0)]
  refine ENNReal.div_ne_zero.mpr ⟨fun h0 ↦ ?_,
    (histogramFeatureMarginalPMF prior likelihood k q).apply_ne_top t⟩
  rw [histogramTestFeatureJointPMF_apply] at h0
  exact mul_ne_zero hhx_ne (hfull h t hph_ne hsupp_t)
    (Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h))

private lemma histogramIBLagrangian_step_kl_bound [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] {β : ℝ} (hβ : 0 ≤ β)
    (q : DiscreteChannel (Sym X k) T)
    (hfull : ∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 → q h t ≠ 0) :
    let q' := histogramIBStep prior likelihood k β q
    (∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      (q' h t).toReal = 0 → (q h t).toReal = 0) ∧
    (∑ h : Sym X k, (histogramMarginalPMF prior likelihood k h).toReal *
        discreteKLDiv (fun t ↦ (q h t).toReal) (fun t ↦ (q' h t).toReal)) ≤
      histogramIBLagrangian prior likelihood k β q -
        histogramIBLagrangian prior likelihood k β q' := by
  let q' := histogramIBStep prior likelihood k β q
  let r := histogramFeatureMarginalPMF prior likelihood k q
  let s := histogramFeaturePredictivePMF prior likelihood k q
  let d : Sym X k → T → ℝ := fun h t ↦
    discreteKLDiv (fun x ↦ (histogramPredictivePMF prior likelihood k h x).toReal)
      (fun x ↦ (s t x).toReal)
  have h1 := baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv
    (histogramMarginalPMF prior likelihood k) d β q r fun h t hph hqht ↦ by
      dsimp only [r]; rw [histogramFeatureMarginalPMF_def, channelOutputPMF_apply_fintype]
      intro h0; exact mul_ne_zero hph hqht (Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h))
  have hr' : ∀ t : T, histogramFeatureMarginalPMF prior likelihood k q' t ≠ 0 → r t ≠ 0 :=
    fun t ht' ↦ by
      rw [histogramFeatureMarginalPMF_def] at ht'
      exact (r.mem_support_iff t).mp (support_channelOutputPMF_baChannelStep _ d β r ▸
        ((channelOutputPMF (histogramMarginalPMF prior likelihood k) q').mem_support_iff t).mpr
          ht')
  have hs' := support_predictive_subset_of_gibbs prior likelihood k β q hfull
  have h2 := histogramIBVariationalObj_sub_self_eq prior likelihood k β q' r s hr' hs'
  have hv0 := histogramIBVariationalObj_self prior likelihood k β q
  have hv1 := histogramIBVariationalObj_self prior likelihood k β q'
  simp_rw [histogramIBVariationalObj_def] at hv0 hv1 h2
  dsimp only [q', r, s, d, histogramIBStep, histogramIBGibbsStep] at h1 h2 hv0 hv1 ⊢
  have hnn2 : 0 ≤ discreteKLDiv
      (fun t ↦ (histogramFeatureMarginalPMF prior likelihood k q' t).toReal)
      (fun t ↦ (r t).toReal) :=
    discreteKLDiv_pmf_nonneg_bd _ _ fun t hrt ↦ by
      by_contra hmt
      exact (ENNReal.toReal_pos (hr' t fun h0 ↦ hmt (by rw [h0, ENNReal.toReal_zero]))
        (r.apply_ne_top t)).ne' hrt
  have hnn3 : 0 ≤ ∑ t : T, (histogramFeatureMarginalPMF prior likelihood k q' t).toReal *
      discreteKLDiv (fun x ↦ (histogramFeaturePredictivePMF prior likelihood k q' t x).toReal)
        (fun x ↦ (s t x).toReal) := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    by_cases ht' : histogramFeatureMarginalPMF prior likelihood k q' t = 0
    · simp [ht']
    · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_pmf_nonneg_bd _ _ fun x hsx ↦ ?_)
      by_contra hfx
      exact (ENNReal.toReal_pos (hs' t x ht' fun h0 ↦ hfx (by rw [h0, ENNReal.toReal_zero]))
        ((s t).apply_ne_top x)).ne' hsx
  dsimp only [q', r, s, histogramIBStep, histogramIBGibbsStep] at hnn2 hnn3
  refine ⟨fun h t hh hqt' ↦ ?_, by have hmul := mul_nonneg hβ hnn3; linarith⟩
  by_contra hqt; have hqht : q h t ≠ 0 := fun h0 ↦ hqt (by rw [h0, ENNReal.toReal_zero])
  have hrt : r t ≠ 0 := fun h0 ↦ by
    dsimp only [r] at h0
    rw [histogramFeatureMarginalPMF_def, channelOutputPMF_apply_fintype] at h0
    exact mul_ne_zero hh hqht (Finset.sum_eq_zero_iff.mp h0 h (Finset.mem_univ h))
  have hq'ne : q' h t ≠ 0 := ((q' h).mem_support_iff t).mp
    ((support_baChannelStep_eq_support d β r h).symm ▸ (r.mem_support_iff t).mpr hrt)
  exact (ENNReal.toReal_pos hq'ne ((q' h).apply_ne_top t)).ne' hqt'

/-- **Monotone Descent of the Iterative Histogram IB Algorithm**: for `β ≥ 0` and any encoder `q`
with full active support, one step of `histogramIBStep` never increases
`histogramIBLagrangian`. -/
theorem histogramIBLagrangian_histogramIBStep_le [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] {β : ℝ} (hβ : 0 ≤ β)
    (q : DiscreteChannel (Sym X k) T)
    (hfull : ∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 → q h t ≠ 0) :
    histogramIBLagrangian prior likelihood k β (histogramIBStep prior likelihood k β q) ≤
      histogramIBLagrangian prior likelihood k β q := by
  obtain ⟨hsupp, hbd⟩ := histogramIBLagrangian_step_kl_bound prior likelihood k hβ q hfull
  have hnn : 0 ≤ ∑ h : Sym X k, (histogramMarginalPMF prior likelihood k h).toReal *
      discreteKLDiv (fun t ↦ (q h t).toReal)
        (fun t ↦ (histogramIBStep prior likelihood k β q h t).toReal) := by
    refine Finset.sum_nonneg fun h _ ↦ ?_
    by_cases hh : histogramMarginalPMF prior likelihood k h = 0
    · simp [hh]
    · exact mul_nonneg ENNReal.toReal_nonneg
        (discreteKLDiv_pmf_nonneg_bd _ _ (hsupp h · hh))
  linarith

/-- **Antitonicity of the Iterative Histogram IB Algorithm**: starting from any positive-support
initial encoder `q₀` (with `β ≥ 0`), the IB Lagrangian sequence `n ↦ L(q^{(n)})` is antitone. -/
theorem antitone_histogramIBLagrangian_histogramIBIter [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] {β : ℝ} (hβ : 0 ≤ β)
    (q₀ : DiscreteChannel (Sym X k) T)
    (hfull₀ : ∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k q₀ t ≠ 0 → q₀ h t ≠ 0) :
    Antitone (fun n ↦ histogramIBLagrangian prior likelihood k β
      (histogramIBIter prior likelihood k β q₀ n)) := by
  have hfull_n : ∀ n h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k
        (histogramIBIter prior likelihood k β q₀ n) t ≠ 0 →
      histogramIBIter prior likelihood k β q₀ n h t ≠ 0 := by
    intro n; induction n with
    | zero => exact hfull₀
    | succ n _ =>
      intro h t _ ht
      let qn := histogramIBIter prior likelihood k β q₀ n
      let dn : Sym X k → T → ℝ := fun h' t' ↦ discreteKLDiv
        (fun x ↦ (histogramPredictivePMF prior likelihood k h' x).toReal)
        (fun x ↦ (histogramFeaturePredictivePMF prior likelihood k qn t' x).toReal)
      let rn := histogramFeatureMarginalPMF prior likelihood k qn
      have hst := support_channelOutputPMF_baChannelStep (histogramMarginalPMF prior likelihood k)
        dn β rn
      have hmem : t ∈ rn.support := by
        rw [← hst]
        rw [histogramFeatureMarginalPMF_def] at ht
        exact ((channelOutputPMF (histogramMarginalPMF prior likelihood k) _).mem_support_iff
          t).mpr ht
      exact (PMF.mem_support_iff _ t).mp
        ((support_baChannelStep_eq_support dn β rn h).symm ▸ hmem)
  exact antitone_nat_of_succ_le fun n ↦
    histogramIBLagrangian_histogramIBStep_le prior likelihood k hβ _ (hfull_n n)

/-- **Gibbs Fixed-Point Necessity for Minimizers (`results_batch.tex:13`)**: any global minimizer
`q` of `histogramIBLagrangian` (for `β ≥ 0`) with full active support satisfies the
self-consistent Gibbs equation
`q(t | H_k) = (q(t) / Z(H_k, β)) exp(-β D_KL(p(· | H_k) ‖ p(· | t)))` on every
positive-probability histogram `H_k`. -/
theorem histogramIBLagrangian_minimizer_eq_gibbs [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] {β : ℝ} (hβ : 0 ≤ β)
    {q : DiscreteChannel (Sym X k) T}
    (hfull : ∀ h t, histogramMarginalPMF prior likelihood k h ≠ 0 →
      histogramFeatureMarginalPMF prior likelihood k q t ≠ 0 → q h t ≠ 0)
    (hmin : ∀ q' : DiscreteChannel (Sym X k) T,
      histogramIBLagrangian prior likelihood k β q ≤
        histogramIBLagrangian prior likelihood k β q')
    {h : Sym X k} (hh : histogramMarginalPMF prior likelihood k h ≠ 0) :
    q h = histogramIBStep prior likelihood k β q h := by
  let q' := histogramIBStep prior likelihood k β q
  obtain ⟨hsupp, hbd⟩ := histogramIBLagrangian_step_kl_bound prior likelihood k hβ q hfull
  have hterm_nn : ∀ h' : Sym X k, 0 ≤ (histogramMarginalPMF prior likelihood k h').toReal *
      discreteKLDiv (fun t ↦ (q h' t).toReal) (fun t ↦ (q' h' t).toReal) := fun h' ↦ by
    by_cases hh' : histogramMarginalPMF prior likelihood k h' = 0
    · simp [hh']
    · exact mul_nonneg ENNReal.toReal_nonneg
        (discreteKLDiv_pmf_nonneg_bd (q h') (q' h') (hsupp h' · hh'))
  have hsum0 : ∑ h' : Sym X k, (histogramMarginalPMF prior likelihood k h').toReal *
      discreteKLDiv (fun t ↦ (q h' t).toReal) (fun t ↦ (q' h' t).toReal) = 0 :=
    le_antisymm (by linarith [hmin q']) (Finset.sum_nonneg fun h' _ ↦ hterm_nn h')
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun h' _ ↦ hterm_nn h').mp hsum0 h
    (Finset.mem_univ h)
  have hkl0 : discreteKLDiv (fun t ↦ (q h t).toReal) (fun t ↦ (q' h t).toReal) = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left
      (ENNReal.toReal_pos hh ((histogramMarginalPMF prior likelihood k).apply_ne_top h)).ne'
  exact (discreteKLDiv_pmf_eq_zero_iff_bd (q h) (q' h) (hsupp h · hh)).mp hkl0

/-- **Counterexample to Unnormalized Literal IB Update Equations (`results_batch.tex:36-38`)**:
with `q^{(n)} = qPrev` (satisfying `0 < β` and full active support) and the Gibbs encoder
update `qCur = histogramIBStep prior likelihood 1 β qPrev`:
(1) summing `qCur(t | H_k) p(H_k)` over `θ ∈ Bool` instead of `H_k` fails to sum to `1` over `t`
when `p(H_k) = 3/4`; and (2) summing over `H_k` and normalizing by `qPrev(t)` instead of
`qCur(t)` fails to sum to `1` over `x` (yielding `305 / 308 ≠ 1` at `β = 2`). -/
theorem exists_counterexample_unnormalized_histogramIB_update :
    ∃ (prior : PMF Bool) (likelihood : DiscreteChannel Bool Bool)
      (qPrev : DiscreteChannel (Sym Bool 1) Bool) (β : ℝ) (h₀ : Sym Bool 1) (t₀ : Bool),
      0 < β ∧
      (∀ h t, histogramMarginalPMF prior likelihood 1 h ≠ 0 →
        histogramFeatureMarginalPMF prior likelihood 1 qPrev t ≠ 0 → qPrev h t ≠ 0) ∧
      let qCur := histogramIBStep prior likelihood 1 β qPrev
      (∑ t : Bool, ∑ _θ : Bool,
        (qCur h₀ t).toReal * (histogramMarginalPMF prior likelihood 1 h₀).toReal) ≠ 1 ∧
      histogramFeatureMarginalPMF prior likelihood 1 qPrev t₀ ≠ 0 ∧
      (∑ x : Bool,
        (∑ h : Sym Bool 1, (qCur h t₀).toReal *
          (histogramTestJointPMF prior likelihood 1 (h, x)).toReal) /
          (histogramFeatureMarginalPMF prior likelihood 1 qPrev t₀).toReal) ≠ 1 := by
  let prior : PMF Bool := PMF.ofFintype
    (fun b ↦ ((if b then (3 / 4 : ℝ≥0) else 1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_num)
  let likelihood : DiscreteChannel Bool Bool := fun θ ↦ PMF.pure θ
  let h₀ : Sym Bool 1 := Sym.replicate 1 true
  let h₁ : Sym Bool 1 := Sym.replicate 1 false
  have hne_rep : h₁ ≠ h₀ := fun heq ↦ by
    have hmem : false ∈ h₀ := heq ▸ Sym.mem_replicate.mpr ⟨by omega, rfl⟩
    exact Bool.false_ne_true (Sym.mem_replicate.mp hmem).2
  have h_univ : ∀ h : Sym Bool 1, h = h₁ ∨ h = h₀ := fun h ↦ by
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp h.2
    cases b
    · left; exact Subtype.ext (by rw [hb]; simp [h₁, Sym.coe_replicate])
    · right; exact Subtype.ext (by rw [hb]; simp [h₀, Sym.coe_replicate])
  let q_h₀ : PMF Bool := PMF.ofFintype
    (fun t ↦ ((if t then (3 / 4 : ℝ≥0) else 1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_num)
  let qPrev : DiscreteChannel (Sym Bool 1) Bool :=
    fun h ↦ if h = h₀ then q_h₀ else PMF.uniformFintype Bool
  have hqPrev_ne : ∀ h t, qPrev h t ≠ 0 := fun h t ↦ by
    by_cases hh : h = h₀
    · cases t <;> simp [qPrev, hh, q_h₀]
    · simp [qPrev, hh, PMF.uniformFintype_apply]
  have hchan : ∀ b h, histogramChannel likelihood 1 b h =
      if h = Sym.replicate 1 b then 1 else 0 := fun b h ↦ by
    rw [histogramChannel_apply]
    have huniq : ∀ xs : Fin 1 → Bool, iidSampleChannel likelihood 1 b xs =
        if xs = fun _ ↦ b then 1 else 0 := fun xs ↦ by
      rw [iidSampleChannel_apply, Fin.prod_univ_one]
      by_cases hxs : xs = fun _ ↦ b
      · subst hxs; simp [likelihood]
      · have hne : xs 0 ≠ b := fun he ↦ hxs (funext fun i ↦ by fin_cases i; exact he)
        simp [likelihood, PMF.pure_apply, hne, hxs]
    simp_rw [huniq]; rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ b)]
    · have hrep : sampleHistogram (fun _ : Fin 1 ↦ b) = Sym.replicate 1 b := by
        ext; simp [sampleHistogram_def, Sym.coe_replicate]
      simp [hrep]
    · intro xs _ hne; simp [hne]
    · intro hf; exact False.elim (hf (Finset.mem_univ _))
  have hmarg_h₀ : histogramMarginalPMF prior likelihood 1 h₀ = (3 / 4 : ℝ≥0) := by
    rw [histogramMarginalPMF_def, channelOutputPMF_apply_fintype, Fintype.sum_bool,
      hchan true h₀, hchan false h₀]
    simp [prior, h₀, h₁, hne_rep.symm]
  have hmarg_h₁ : histogramMarginalPMF prior likelihood 1 h₁ = (1 / 4 : ℝ≥0) := by
    rw [histogramMarginalPMF_def, channelOutputPMF_apply_fintype, Fintype.sum_bool,
      hchan true h₁, hchan false h₁]
    simp [prior, h₀, h₁, hne_rep]
  have hjoint : ∀ h x, histogramTestJointPMF prior likelihood 1 (h, x) =
      if h = Sym.replicate 1 x then prior x else 0 := fun h x ↦ by
    rw [histogramTestJointPMF_apply]
    have huniq : ∀ xs : Fin 1 → Bool,
        (if h = sampleHistogram xs then sampleTestJointPMF prior likelihood 1 (xs, x) else 0) =
          if xs = fun _ ↦ x then
            (if h = Sym.replicate 1 x then prior x else 0) else 0 := fun xs ↦ by
      by_cases hxs : xs = fun _ ↦ x
      · subst hxs
        have hrep : sampleHistogram (fun _ : Fin 1 ↦ x) = Sym.replicate 1 x := by
          ext; simp [sampleHistogram_def, Sym.coe_replicate]
        have hsj : sampleTestJointPMF prior likelihood 1 ((fun _ ↦ x), x) = prior x := by
          rw [sampleTestJointPMF_apply, Fintype.sum_eq_single x]
          · simp [iidSampleChannel_apply, likelihood]
          · intro θ hθ; simp [iidSampleChannel_apply, likelihood, PMF.pure_apply, hθ.symm]
        simp [hrep, hsj]
      · have hne : xs 0 ≠ x := fun he ↦ hxs (funext fun i ↦ by fin_cases i; exact he)
        have hsj0 : sampleTestJointPMF prior likelihood 1 (xs, x) = 0 := by
          rw [sampleTestJointPMF_apply, Fintype.sum_bool]
          cases hx0 : xs 0 <;> cases x <;>
            simp_all [iidSampleChannel_apply, likelihood, PMF.pure_apply]
        simp [hxs, hsj0]
    simp_rw [huniq]; simp
  have hpred_h₀ : histogramPredictivePMF prior likelihood 1 h₀ = PMF.pure true := by
    ext x; rw [histogramPredictivePMF_apply_of_ne_zero (by rw [hmarg_h₀]; simp),
      hjoint h₀ x, hmarg_h₀]
    cases x
    · change (if h₀ = h₁ then _ else _) / _ = _
      simp [hne_rep.symm, PMF.pure_apply]
    · have hp : prior true = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
        simp only [prior, PMF.ofFintype_apply, ↓reduceIte]
      change (if h₀ = h₀ then prior true else 0) / (3 / 4 : ℝ≥0) = (PMF.pure true) true
      simp only [↓reduceIte, PMF.pure_apply, hp]
      exact ENNReal.div_self (by norm_num) ENNReal.coe_ne_top
  have hpred_h₁ : histogramPredictivePMF prior likelihood 1 h₁ = PMF.pure false := by
    ext x; rw [histogramPredictivePMF_apply_of_ne_zero (by rw [hmarg_h₁]; simp),
      hjoint h₁ x, hmarg_h₁]
    cases x
    · have hp : prior false = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
        simp only [prior, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      change (if h₁ = h₁ then prior false else 0) / (1 / 4 : ℝ≥0) = (PMF.pure false) false
      simp only [↓reduceIte, PMF.pure_apply, hp]
      exact ENNReal.div_self (by norm_num) ENNReal.coe_ne_top
    · change (if h₁ = h₀ then _ else _) / _ = _
      simp [hne_rep, PMF.pure_apply]
  have hsum_sym : ∀ f : Sym Bool 1 → ENNReal, (∑ h : Sym Bool 1, f h) = f h₁ + f h₀ := fun f ↦ by
    have h2 : ∑ h ∈ ({h₁, h₀} : Finset (Sym Bool 1)), f h = f h₁ + f h₀ :=
      Finset.sum_pair hne_rep
    rw [← h2]
    refine Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun h ↦ ?_).symm fun _ _ ↦ rfl
    rcases h_univ h with rfl | rfl <;> simp
  have hprev_marg_f : histogramFeatureMarginalPMF prior likelihood 1 qPrev false =
      (5 / 16 : ℝ≥0) := by
    rw [histogramFeatureMarginalPMF_def, channelOutputPMF_apply_fintype, hsum_sym,
      hmarg_h₁, hmarg_h₀]
    simp only [qPrev, hne_rep, ↓reduceIte, q_h₀, PMF.ofFintype_apply, Bool.false_eq_true,
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have hprev_marg_t : histogramFeatureMarginalPMF prior likelihood 1 qPrev true =
      (11 / 16 : ℝ≥0) := by
    rw [histogramFeatureMarginalPMF_def, channelOutputPMF_apply_fintype, hsum_sym,
      hmarg_h₁, hmarg_h₀]
    simp only [qPrev, hne_rep, ↓reduceIte, q_h₀, PMF.ofFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    rw [show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have hprev_pred_ff : (histogramFeaturePredictivePMF prior likelihood 1 qPrev false false).toReal =
      2 / 5 := by
    rw [histogramFeaturePredictivePMF_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by rw [hprev_marg_f]; simp),
      histogramTestFeatureJointPMF_apply, hsum_sym, hjoint h₁ false, hjoint h₀ false,
      hprev_marg_f, show Sym.replicate 1 false = h₁ from rfl]
    simp only [hne_rep.symm, ↓reduceIte, zero_mul, add_zero, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp [prior, qPrev, hne_rep, PMF.uniformFintype_apply]; norm_num
  have hprev_pred_ft : (histogramFeaturePredictivePMF prior likelihood 1 qPrev false true).toReal =
      3 / 5 := by
    rw [histogramFeaturePredictivePMF_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by rw [hprev_marg_f]; simp),
      histogramTestFeatureJointPMF_apply, hsum_sym, hjoint h₁ true, hjoint h₀ true,
      hprev_marg_f, show Sym.replicate 1 true = h₀ from rfl]
    simp only [hne_rep, ↓reduceIte, zero_mul, zero_add, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp [prior, qPrev, q_h₀]; norm_num
  have hprev_pred_tf : (histogramFeaturePredictivePMF prior likelihood 1 qPrev true false).toReal =
      2 / 11 := by
    rw [histogramFeaturePredictivePMF_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by rw [hprev_marg_t]; simp),
      histogramTestFeatureJointPMF_apply, hsum_sym, hjoint h₁ false, hjoint h₀ false,
      hprev_marg_t, show Sym.replicate 1 false = h₁ from rfl]
    simp only [hne_rep.symm, ↓reduceIte, zero_mul, add_zero, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp [prior, qPrev, hne_rep, PMF.uniformFintype_apply]; norm_num
  have hprev_pred_tt : (histogramFeaturePredictivePMF prior likelihood 1 qPrev true true).toReal =
      9 / 11 := by
    rw [histogramFeaturePredictivePMF_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by rw [hprev_marg_t]; simp),
      histogramTestFeatureJointPMF_apply, hsum_sym, hjoint h₁ true, hjoint h₀ true,
      hprev_marg_t, show Sym.replicate 1 true = h₀ from rfl]
    simp only [hne_rep, ↓reduceIte, zero_mul, zero_add, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp [prior, qPrev, q_h₀]; norm_num
  have hkl_exp : ∀ (b : Bool) (p : PMF Bool) (hp : 0 < (p b).toReal),
      Real.exp (-2 * discreteKLDiv (fun x ↦ (PMF.pure b x).toReal) (fun x ↦ (p x).toReal)) =
        ((p b).toReal) ^ 2 := fun b p hp ↦ by
    have hkl : discreteKLDiv (fun x ↦ (PMF.pure b x).toReal) (fun x ↦ (p x).toReal) =
        -Real.log (p b).toReal := by
      rw [discreteKLDiv_eq_sum]
      cases b <;> simp [PMF.pure_apply, Real.log_inv]
    rw [hkl, show -2 * -Real.log (p b).toReal = ((2 : ℕ) : ℝ) * Real.log (p b).toReal by
      ring, Real.exp_nat_mul, Real.exp_log hp]
  let qCur := histogramIBStep prior likelihood 1 2 qPrev
  have hcur_h₀ : (qCur h₀ true).toReal = 45 / 56 := by
    dsimp only [qCur]; rw [histogramIBStep_def, toReal_histogramIBGibbsStep_apply,
      histogramIBPartitionFn_def, Fintype.sum_bool, hpred_h₀]
    rw [hkl_exp true _ (by rw [hprev_pred_tt]; norm_num),
      hkl_exp true _ (by rw [hprev_pred_ft]; norm_num),
      hprev_marg_f, hprev_marg_t, hprev_pred_ft, hprev_pred_tt]
    norm_num
  have hcur_h₁ : (qCur h₁ true).toReal = 5 / 16 := by
    dsimp only [qCur]; rw [histogramIBStep_def, toReal_histogramIBGibbsStep_apply,
      histogramIBPartitionFn_def, Fintype.sum_bool, hpred_h₁]
    rw [hkl_exp false _ (by rw [hprev_pred_tf]; norm_num),
      hkl_exp false _ (by rw [hprev_pred_ff]; norm_num),
      hprev_marg_f, hprev_marg_t, hprev_pred_ff, hprev_pred_tf]
    norm_num
  refine ⟨prior, likelihood, qPrev, 2, h₀, true, by norm_num, fun h t _ _ ↦ hqPrev_ne h t,
    ?_, by rw [hprev_marg_t]; simp, ?_⟩
  · have hsum_t : (∑ t : Bool, (qCur h₀ t).toReal) = 1 := (qCur h₀).sum_toReal_eq_one
    have hm : (histogramMarginalPMF prior likelihood 1 h₀).toReal = 3 / 4 := by
      rw [hmarg_h₀]; norm_num
    rw [Fintype.sum_bool] at hsum_t ⊢
    simp only [Fintype.sum_bool, hm]
    nlinarith [hsum_t]
  · have hsum_sym_r : ∀ f : Sym Bool 1 → ℝ, (∑ h : Sym Bool 1, f h) = f h₁ + f h₀ := fun f ↦ by
      have h2 : ∑ h ∈ ({h₁, h₀} : Finset (Sym Bool 1)), f h = f h₁ + f h₀ :=
        Finset.sum_pair hne_rep
      rw [← h2]
      refine Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun h ↦ ?_).symm fun _ _ ↦ rfl
      rcases h_univ h with rfl | rfl <;> simp
    have hprev_t :
        (histogramFeatureMarginalPMF prior likelihood 1 qPrev true).toReal = 11 / 16 := by
      rw [hprev_marg_t]; norm_num
    rw [← Finset.sum_div, Fintype.sum_bool, hsum_sym_r, hsum_sym_r, hjoint h₁ false,
      hjoint h₀ false, hjoint h₁ true, hjoint h₀ true, hprev_t, hcur_h₁, hcur_h₀]
    simp [h₁, h₀, hne_rep, hne_rep.symm, prior]; norm_num

end IterativeHistogramIB

end Papers.arxiv_1810_11499

end
