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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.Duality
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Batch Unsupervised Learning Problem Setting, Cross-Entropy Bridge, and Outer Bounds

Formalization of the discrete batch problem formulation from `problem_setting.tex` (Section II.A,
Figures 1–2) of Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for
Distributed Learning* (`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Markov chain `X - Θ - X^k - T`**: `iidSampleChannel`, `sampleMarginalPMF`, `testMarginalPMF`,
  `sampleTestJointPMF`, `featureMarginalPMF`, `testFeatureJointPMF`, `featurePredictivePMF`,
  `samplePredictivePMF`.
- **Cross-entropy loss and conditional Shannon entropy**: `pmfCrossEntropyReal`,
  `pmfCrossEntropyReal_eq_pmfShannonEntropyReal_add_discreteKLDiv`, `expectedCrossEntropyLoss`,
  `featureCondEntropy`, `featureCondEntropy_eq_condEntropyReal`,
  `expectedCrossEntropyLoss_eq_featureCondEntropy`, `paramCondEntropy`, `sampleCondEntropy`,
  `testEntropy`, `testFeatureMutualInfo`, `testFeatureMutualInfo_eq_toReal_mutualInfo`.
- **Rate-distortion, IB Lagrangian, distortion chain, outer bounds, and counterexample**:
  `batchDistortionRate`, `batchRateDistortion`, `batchIBLagrangian`,
  `batchIBLagrangian_eq_rate_add_condEntropy_sub`, `batch_distortion_range_chain`,
  `testFeatureMutualInfo_le_channelMutualInfoNat`,
  `sub_le_channelMutualInfoNat_of_featureCondEntropy_le`, `sub_le_batchRateDistortion`,
  `directFeatureMarginalPMF`, `directTestFeatureJointPMF`, `directFeaturePredictivePMF`,
  `directFeatureCondEntropy`, `directParamRateDistortion`,
  `directParamRateDistortion_le_paramEntropy_add_log_sub`,
  `batchRateDistortion_le_sampleEntropy_add_log_sub`,
  `exists_counterexample_batchRateDistortion_gt_paramEntropy_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

section InternalHelpers

variable {A B C : Type*}

private lemma map_swap_apply (q : PMF (A × B)) (b : B) (a : A) :
    q.map Prod.swap (b, a) = q (a, b) := by
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · split_ifs with h <;> [rfl; exact False.elim (h rfl)]
  · rintro ⟨a', b'⟩ hne; split_ifs with h
    · exact False.elim (hne (Prod.ext (congr_arg Prod.snd h).symm (congr_arg Prod.fst h).symm))
    · rfl

private def condPMFSnd (q : PMF (A × B)) (fallback : PMF A) (b : B) : PMF A := by
  classical
  exact if hb : q.map Prod.snd b = 0 then fallback else (q.fiberCond Prod.snd b hb).map Prod.fst

private lemma condPMFSnd_apply (q : PMF (A × B)) (fallback : PMF A) (b : B) (a : A) :
    condPMFSnd q fallback b a =
      if q.map Prod.snd b = 0 then fallback a else q (a, b) / q.map Prod.snd b := by
  classical
  dsimp only [condPMFSnd]; split_ifs with hb
  · rfl
  · rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp [PMF.fiberCond_apply, div_eq_mul_inv]
    · rintro ⟨a', b'⟩ hne; by_cases ha : a = a'
      · subst ha; simp [PMF.fiberCond_apply, show b' ≠ b from fun h ↦ hne (Prod.ext rfl h)]
      · simp [ha]

private lemma toReal_joint_eq_mul_condPMFSnd (q : PMF (A × B)) (fallback : PMF A) (a : A)
    (b : B) :
    (q (a, b)).toReal = (q.map Prod.snd b).toReal * (condPMFSnd q fallback b a).toReal := by
  classical
  by_cases hb : q.map Prod.snd b = 0
  · have hle : q (a, b) ≤ q.map Prod.snd b := by
      rw [PMF.map_apply]
      exact le_trans (by simp) (le_tsum (fun z : A × B ↦ if b = z.2 then q z else 0) (a, b))
    rw [le_antisymm (hle.trans hb.le) zero_le, hb, ENNReal.toReal_zero, zero_mul]
  · rw [condPMFSnd_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hb h), ENNReal.toReal_div,
      mul_div_cancel₀ _ (ENNReal.toReal_pos hb ((q.map Prod.snd).apply_ne_top b)).ne']

private lemma sum_snd_eq_map_fst [Fintype B] (q : PMF (A × B)) (a : A) :
    (∑ b : B, q (a, b)) = q.map Prod.fst a := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
  · simp [tsum_fintype]
  · intro a' ha'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha'.symm]

private def markovPush (q : PMF (A × B)) (W : DiscreteChannel A C) : PMF (B × C) :=
  q.bind fun z ↦ (W z.1).map (Prod.mk z.2)

private lemma markovPush_apply [Fintype A] (q : PMF (A × B)) (W : DiscreteChannel A C) (b : B)
    (c : C) : markovPush q W (b, c) = ∑ a : A, q (a, b) * W a c := by
  classical
  rw [markovPush, PMF.bind_apply, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tsum_eq_single b]
  · rw [PMF.map_apply, tsum_eq_single c] <;> [simp; (intro c' hc'; simp [hc'.symm])]
  · intro b' hb'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hb'.symm], mul_zero]

private lemma map_fst_markovPush (q : PMF (A × B)) (W : DiscreteChannel A C) :
    (markovPush q W).map Prod.fst = q.map Prod.snd := by
  ext b; simp only [markovPush, PMF.map_bind, PMF.map_comp,
    show ∀ b' : B, Prod.fst ∘ Prod.mk b' = Function.const C b' from fun _ ↦ rfl,
    PMF.map_const, PMF.bind_apply, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]

private lemma map_snd_markovPush (q : PMF (A × B)) (W : DiscreteChannel A C) :
    (markovPush q W).map Prod.snd = channelOutputPMF (q.map Prod.fst) W := by
  rw [markovPush, PMF.map_bind, channelOutputPMF_def, PMF.bind_map]
  congr 1; funext z
  rw [PMF.map_comp, show Prod.snd ∘ Prod.mk z.2 = (id : C → C) from rfl, PMF.map_id,
    Function.comp_apply]

end InternalHelpers

section ParametricBatchModel

variable {Θ X T : Type*}

/-- Product channel mapping each `θ : Θ` to the `k`-fold i.i.d. distribution of `likelihood θ`. -/
def iidSampleChannel (likelihood : DiscreteChannel Θ X) (k : ℕ) : DiscreteChannel Θ (Fin k → X) :=
  fun θ ↦ PMF.pi fun _ : Fin k ↦ likelihood θ

/-- Definitional unfolding of `iidSampleChannel`. -/
theorem iidSampleChannel_def (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    iidSampleChannel likelihood k = fun θ ↦ PMF.pi fun _ : Fin k ↦ likelihood θ := by rfl

/-- Pointwise evaluation of `iidSampleChannel likelihood k θ` at `xs : Fin k → X`. -/
@[simp, grind =]
theorem iidSampleChannel_apply (likelihood : DiscreteChannel Θ X) (k : ℕ) (θ : Θ)
    (xs : Fin k → X) :
    iidSampleChannel likelihood k θ xs = ∏ i : Fin k, likelihood θ (xs i) :=
  PMF.pi_apply (fun _ : Fin k ↦ likelihood θ) xs

/-- Marginal distribution of the `k`-sample training vector `X^k`. -/
def sampleMarginalPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    PMF (Fin k → X) := channelOutputPMF prior (iidSampleChannel likelihood k)

/-- Definitional unfolding of `sampleMarginalPMF`. -/
theorem sampleMarginalPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    sampleMarginalPMF prior likelihood k =
      channelOutputPMF prior (iidSampleChannel likelihood k) := by rfl

/-- Finite-sum formula for `sampleMarginalPMF` over a finite parameter space `Θ`. -/
theorem sampleMarginalPMF_apply [Fintype Θ] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (xs : Fin k → X) : sampleMarginalPMF prior likelihood k xs =
      ∑ θ : Θ, prior θ * iidSampleChannel likelihood k θ xs :=
  channelOutputPMF_apply_fintype prior (iidSampleChannel likelihood k) xs

/-- Marginal distribution of a fresh test point `X` under `prior` and `likelihood`. -/
def testMarginalPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) : PMF X :=
  channelOutputPMF prior likelihood

/-- Definitional unfolding of `testMarginalPMF`. -/
theorem testMarginalPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) :
    testMarginalPMF prior likelihood = channelOutputPMF prior likelihood := by rfl

/-- Finite-sum formula for `testMarginalPMF` over a finite parameter space `Θ`. -/
theorem testMarginalPMF_apply [Fintype Θ] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (x : X) : testMarginalPMF prior likelihood x = ∑ θ : Θ, prior θ * likelihood θ x :=
  channelOutputPMF_apply_fintype prior likelihood x

/-- Joint distribution of `(X^k, X)` with `X^k` and `X` conditionally independent given `θ`. -/
def sampleTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    PMF ((Fin k → X) × X) :=
  prior.bind fun θ ↦ channelJointPMF (iidSampleChannel likelihood k θ) (fun _ ↦ likelihood θ)

/-- Definitional unfolding of `sampleTestJointPMF`. -/
theorem sampleTestJointPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    sampleTestJointPMF prior likelihood k = prior.bind fun θ ↦
      channelJointPMF (iidSampleChannel likelihood k θ) (fun _ ↦ likelihood θ) := by rfl

/-- Finite-sum evaluation of `sampleTestJointPMF` at `(xs, x)`. -/
theorem sampleTestJointPMF_apply [Fintype Θ] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (xs : Fin k → X) (x : X) : sampleTestJointPMF prior likelihood k (xs, x) =
      ∑ θ : Θ, prior θ * iidSampleChannel likelihood k θ xs * likelihood θ x := by
  rw [sampleTestJointPMF_def, PMF.bind_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [channelJointPMF_apply, mul_assoc]

private lemma toReal_sampleTestJointPMF [Fintype Θ] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (xs : Fin k → X) (x : X) :
    (sampleTestJointPMF prior likelihood k (xs, x)).toReal =
      ∑ θ : Θ, (prior θ).toReal * (iidSampleChannel likelihood k θ xs).toReal *
        (likelihood θ x).toReal := by
  rw [sampleTestJointPMF_apply, ENNReal.toReal_sum fun θ _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (prior.apply_ne_top θ)
      ((iidSampleChannel likelihood k θ).apply_ne_top xs)) ((likelihood θ).apply_ne_top x)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The first marginal of `sampleTestJointPMF` is `sampleMarginalPMF`. -/
@[simp, grind =]
theorem map_fst_sampleTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (sampleTestJointPMF prior likelihood k).map Prod.fst =
      sampleMarginalPMF prior likelihood k := by
  rw [sampleTestJointPMF_def, PMF.map_bind, sampleMarginalPMF_def, channelOutputPMF_def]
  congr 1; funext θ; exact map_fst_channelJointPMF _ _

/-- The second marginal of `sampleTestJointPMF` is `testMarginalPMF`. -/
@[simp, grind =]
theorem map_snd_sampleTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (sampleTestJointPMF prior likelihood k).map Prod.snd = testMarginalPMF prior likelihood := by
  rw [sampleTestJointPMF_def, PMF.map_bind, testMarginalPMF_def, channelOutputPMF_def]
  congr 1; funext θ; rw [map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]

/-- Marginal distribution of the compressed feature `T` produced by `encoder` on `X^k`. -/
def featureMarginalPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) : PMF T :=
  channelOutputPMF (sampleMarginalPMF prior likelihood k) encoder

/-- Definitional unfolding of `featureMarginalPMF`. -/
theorem featureMarginalPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) : featureMarginalPMF prior likelihood k encoder =
      channelOutputPMF (sampleMarginalPMF prior likelihood k) encoder := by rfl

/-- Finite-sum formula for `featureMarginalPMF` over `Fin k → X`. -/
theorem featureMarginalPMF_apply [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) (t : T) :
    featureMarginalPMF prior likelihood k encoder t =
      ∑ xs : Fin k → X, sampleMarginalPMF prior likelihood k xs * encoder xs t :=
  channelOutputPMF_apply_fintype (sampleMarginalPMF prior likelihood k) encoder t

/-- Joint distribution of `(X, T)` along the Markov chain `X - Θ - X^k - T`. -/
def testFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) : PMF (X × T) :=
  markovPush (sampleTestJointPMF prior likelihood k) encoder

/-- Definitional unfolding of `testFeatureJointPMF`. -/
theorem testFeatureJointPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) : testFeatureJointPMF prior likelihood k encoder =
      (sampleTestJointPMF prior likelihood k).bind fun z ↦
        (encoder z.1).map (Prod.mk z.2) := by rfl

/-- Finite-sum evaluation of `testFeatureJointPMF` over training samples `xs : Fin k → X`. -/
theorem testFeatureJointPMF_apply [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) (x : X) (t : T) :
    testFeatureJointPMF prior likelihood k encoder (x, t) =
      ∑ xs : Fin k → X, sampleTestJointPMF prior likelihood k (xs, x) * encoder xs t :=
  markovPush_apply (sampleTestJointPMF prior likelihood k) encoder x t

/-- Double-sum expansion of `testFeatureJointPMF` over `Θ` and `Fin k → X`. -/
theorem testFeatureJointPMF_eq_double_sum [Fintype Θ] [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T)
    (x : X) (t : T) : testFeatureJointPMF prior likelihood k encoder (x, t) =
      ∑ θ : Θ, ∑ xs : Fin k → X,
        prior θ * iidSampleChannel likelihood k θ xs * likelihood θ x * encoder xs t := by
  rw [testFeatureJointPMF_apply]; simp_rw [sampleTestJointPMF_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma toReal_testFeatureJointPMF [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T)
    (x : X) (t : T) : (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal =
      ∑ xs : Fin k → X,
        (sampleTestJointPMF prior likelihood k (xs, x)).toReal * (encoder xs t).toReal := by
  rw [testFeatureJointPMF_apply, ENNReal.toReal_sum fun xs _ ↦
    ENNReal.mul_ne_top ((sampleTestJointPMF prior likelihood k).apply_ne_top (xs, x))
      ((encoder xs).apply_ne_top t)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- The `X`-marginal of `testFeatureJointPMF` is `testMarginalPMF`. -/
@[simp, grind =]
theorem map_fst_testFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    (testFeatureJointPMF prior likelihood k encoder).map Prod.fst =
      testMarginalPMF prior likelihood :=
  (map_fst_markovPush _ _).trans (map_snd_sampleTestJointPMF prior likelihood k)

/-- The `T`-marginal of `testFeatureJointPMF` is `featureMarginalPMF`. -/
@[simp, grind =]
theorem map_snd_testFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    (testFeatureJointPMF prior likelihood k encoder).map Prod.snd =
      featureMarginalPMF prior likelihood k encoder := by
  rw [testFeatureJointPMF, map_snd_markovPush, map_fst_sampleTestJointPMF, featureMarginalPMF_def]

/-- Posterior predictive distribution `p(x | t)` on `X` given feature `t : T`, falling back to
`testMarginalPMF` when `p(t) = 0`. -/
def featurePredictivePMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) (t : T) : PMF X :=
  condPMFSnd (testFeatureJointPMF prior likelihood k encoder) (testMarginalPMF prior likelihood) t

/-- Pointwise evaluation of `featurePredictivePMF` at `x : X`. -/
@[simp, grind =]
theorem featurePredictivePMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) (t : T) (x : X) :
    featurePredictivePMF prior likelihood k encoder t x =
      if featureMarginalPMF prior likelihood k encoder t = 0 then
        testMarginalPMF prior likelihood x
      else testFeatureJointPMF prior likelihood k encoder (x, t) /
        featureMarginalPMF prior likelihood k encoder t := by
  rw [featurePredictivePMF, condPMFSnd_apply, map_snd_testFeatureJointPMF]

/-- Simplified formula for `featurePredictivePMF` when `p(t) ≠ 0`. -/
theorem featurePredictivePMF_apply_of_ne_zero {prior : PMF Θ} {likelihood : DiscreteChannel Θ X}
    {k : ℕ} {encoder : DiscreteChannel (Fin k → X) T} {t : T}
    (ht : featureMarginalPMF prior likelihood k encoder t ≠ 0) (x : X) :
    featurePredictivePMF prior likelihood k encoder t x =
      testFeatureJointPMF prior likelihood k encoder (x, t) /
        featureMarginalPMF prior likelihood k encoder t := by
  rw [featurePredictivePMF_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]

/-- Unconditional product rule `p(x, t) = p(t) * p(x | t)` in real-valued probabilities. -/
theorem toReal_testFeatureJointPMF_eq_mul_predictive (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T)
    (x : X) (t : T) : (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal =
      (featureMarginalPMF prior likelihood k encoder t).toReal *
        (featurePredictivePMF prior likelihood k encoder t x).toReal := by
  rw [featurePredictivePMF, ← map_snd_testFeatureJointPMF prior likelihood k encoder]
  exact toReal_joint_eq_mul_condPMFSnd _ _ x t

/-- Posterior predictive distribution `p(x | xs)` on `X` given training sample `xs : Fin k → X`,
falling back to `testMarginalPMF` when `p(xs) = 0`. -/
def samplePredictivePMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (xs : Fin k → X) : PMF X :=
  condPMFSnd ((sampleTestJointPMF prior likelihood k).map Prod.swap)
    (testMarginalPMF prior likelihood) xs

/-- Pointwise evaluation of `samplePredictivePMF` at `x : X`. -/
@[simp, grind =]
theorem samplePredictivePMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (xs : Fin k → X) (x : X) : samplePredictivePMF prior likelihood k xs x =
      if sampleMarginalPMF prior likelihood k xs = 0 then testMarginalPMF prior likelihood x
      else sampleTestJointPMF prior likelihood k (xs, x) /
        sampleMarginalPMF prior likelihood k xs := by
  have hswap : ((sampleTestJointPMF prior likelihood k).map Prod.swap).map Prod.snd =
      sampleMarginalPMF prior likelihood k := by
    rw [PMF.map_comp, show Prod.snd ∘ Prod.swap = (@Prod.fst (Fin k → X) X) from rfl,
      map_fst_sampleTestJointPMF]
  rw [samplePredictivePMF, condPMFSnd_apply, hswap, map_swap_apply]

/-- Simplified formula for `samplePredictivePMF` when `p(xs) ≠ 0`. -/
theorem samplePredictivePMF_apply_of_ne_zero {prior : PMF Θ} {likelihood : DiscreteChannel Θ X}
    {k : ℕ} {xs : Fin k → X} (hxs : sampleMarginalPMF prior likelihood k xs ≠ 0) (x : X) :
    samplePredictivePMF prior likelihood k xs x =
      sampleTestJointPMF prior likelihood k (xs, x) /
        sampleMarginalPMF prior likelihood k xs := by
  rw [samplePredictivePMF_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hxs h)]

/-- Unconditional product rule `p(xs, x) = p(xs) * p(x | xs)` in real-valued probabilities. -/
theorem toReal_sampleTestJointPMF_eq_mul_predictive (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (xs : Fin k → X) (x : X) :
    (sampleTestJointPMF prior likelihood k (xs, x)).toReal =
      (sampleMarginalPMF prior likelihood k xs).toReal *
        (samplePredictivePMF prior likelihood k xs x).toReal := by
  have hswap : ((sampleTestJointPMF prior likelihood k).map Prod.swap).map Prod.snd =
      sampleMarginalPMF prior likelihood k := by
    rw [PMF.map_comp, show Prod.snd ∘ Prod.swap = (@Prod.fst (Fin k → X) X) from rfl,
      map_fst_sampleTestJointPMF]
  have h := toReal_joint_eq_mul_condPMFSnd ((sampleTestJointPMF prior likelihood k).map Prod.swap)
    (testMarginalPMF prior likelihood) x xs
  rwa [map_swap_apply, hswap, ← samplePredictivePMF] at h

end ParametricBatchModel

section CrossEntropyAndConditionalEntropy

variable {Θ X T : Type*}

/-- Real-valued discrete cross-entropy `H(p || q) = ∑ x, -p(x) log q(x)` on a finite alphabet. -/
def pmfCrossEntropyReal [Fintype X] (p q : PMF X) : ℝ :=
  ∑ x : X, -(p x).toReal * Real.log (q x).toReal

/-- Definitional unfolding of `pmfCrossEntropyReal`. -/
theorem pmfCrossEntropyReal_def [Fintype X] (p q : PMF X) :
    pmfCrossEntropyReal p q = ∑ x : X, -(p x).toReal * Real.log (q x).toReal := by rfl

/-- Cross-entropy of a distribution with itself equals its Shannon entropy. -/
@[simp, grind =]
theorem pmfCrossEntropyReal_self [Fintype X] (p : PMF X) :
    pmfCrossEntropyReal p p = pmfShannonEntropyReal p := by
  rw [pmfCrossEntropyReal_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.negMulLog]

/-- When `p.support ⊆ q.support`, `H(p || q) = H(p) + D_KL(p || q)`. -/
theorem pmfCrossEntropyReal_eq_pmfShannonEntropyReal_add_discreteKLDiv [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) : pmfCrossEntropyReal p q =
      pmfShannonEntropyReal p +
        discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [pmfCrossEntropyReal_def, pmfShannonEntropyReal_def, discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hp : p x = 0
  · simp [hp]
  · have hq : q x ≠ 0 := (q.mem_support_iff x).mp (hsupp ((p.mem_support_iff x).mpr hp))
    rw [Real.negMulLog, Real.log_div (ENNReal.toReal_pos hp (p.apply_ne_top x)).ne'
      (ENNReal.toReal_pos hq (q.apply_ne_top x)).ne']; ring

/-- Expected cross-entropy loss `E_{θ, X^k, T}[H(p(· | θ) || p(· | T))]`. -/
def expectedCrossEntropyLoss [Fintype Θ] [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) : ℝ :=
  ∑ θ : Θ, ∑ xs : Fin k → X, ∑ t : T,
    (prior θ).toReal * (iidSampleChannel likelihood k θ xs).toReal * (encoder xs t).toReal *
      pmfCrossEntropyReal (likelihood θ) (featurePredictivePMF prior likelihood k encoder t)

/-- Definitional unfolding of `expectedCrossEntropyLoss`. -/
theorem expectedCrossEntropyLoss_def [Fintype Θ] [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    expectedCrossEntropyLoss prior likelihood k encoder =
      ∑ θ : Θ, ∑ xs : Fin k → X, ∑ t : T,
        (prior θ).toReal * (iidSampleChannel likelihood k θ xs).toReal * (encoder xs t).toReal *
          pmfCrossEntropyReal (likelihood θ)
            (featurePredictivePMF prior likelihood k encoder t) := by rfl

/-- Conditional Shannon entropy `H(X | T)` of the test point `X` given compressed feature `T`. -/
def featureCondEntropy [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) : ℝ :=
  ∑ t : T, (featureMarginalPMF prior likelihood k encoder t).toReal *
    pmfShannonEntropyReal (featurePredictivePMF prior likelihood k encoder t)

/-- Definitional unfolding of `featureCondEntropy`. -/
theorem featureCondEntropy_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    featureCondEntropy prior likelihood k encoder =
      ∑ t : T, (featureMarginalPMF prior likelihood k encoder t).toReal *
        pmfShannonEntropyReal (featurePredictivePMF prior likelihood k encoder t) := by rfl

/-- Bridge between `featureCondEntropy` and `condEntropyReal` on
`(testFeatureJointPMF prior likelihood k encoder).toMeasure`. -/
theorem featureCondEntropy_eq_condEntropyReal [Fintype X] [Fintype T]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    featureCondEntropy prior likelihood k encoder =
      condEntropyReal (testFeatureJointPMF prior likelihood k encoder).toMeasure := by
  rw [featureCondEntropy_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hj : (testFeatureJointPMF prior likelihood k encoder).toMeasure.real {(x, t)} =
      (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hm : (testFeatureJointPMF prior likelihood k encoder).toMeasure.snd.real {t} =
      (featureMarginalPMF prior likelihood k encoder t).toReal := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd _ measurable_snd, map_snd_testFeatureJointPMF,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hj, hm]
  by_cases ht : featureMarginalPMF prior likelihood k encoder t = 0
  · rw [toReal_testFeatureJointPMF_eq_mul_predictive, ht, ENNReal.toReal_zero, zero_mul, zero_mul,
      zero_mul]
  · have hm_pos :=
      (ENNReal.toReal_pos ht ((featureMarginalPMF prior likelihood k encoder).apply_ne_top t)).ne'
    rw [featurePredictivePMF_apply_of_ne_zero ht, ENNReal.toReal_div]
    by_cases hj0 : (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal = 0
    · rw [hj0, zero_div, Real.negMulLog_zero, mul_zero, zero_mul]
    · rw [Real.negMulLog, Real.log_div hj0 hm_pos, Real.log_div hm_pos hj0]
      field_simp [hm_pos]; ring

/-- **Expected Cross-Entropy Loss Equals Conditional Entropy**
(`E[H(p(·|θ) || p(·|T))] = H(X|T)`), holding unconditionally without support restrictions. -/
theorem expectedCrossEntropyLoss_eq_featureCondEntropy [Fintype Θ] [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    expectedCrossEntropyLoss prior likelihood k encoder =
      featureCondEntropy prior likelihood k encoder := by
  let pred := featurePredictivePMF prior likelihood k encoder
  rw [expectedCrossEntropyLoss_def, featureCondEntropy_def]
  simp_rw [pmfCrossEntropyReal_def, Finset.mul_sum]
  calc
    (∑ θ : Θ, ∑ xs : Fin k → X, ∑ t : T, ∑ x : X,
        (prior θ).toReal * (iidSampleChannel likelihood k θ xs).toReal * (encoder xs t).toReal *
          (-(likelihood θ x).toReal * Real.log (pred t x).toReal))
      = ∑ t : T, ∑ x : X,
          (∑ xs : Fin k → X, (sampleTestJointPMF prior likelihood k (xs, x)).toReal *
            (encoder xs t).toReal) * (-Real.log (pred t x).toReal) := by
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext xs; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext θ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [toReal_sampleTestJointPMF, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ t : T, (featureMarginalPMF prior likelihood k encoder t).toReal *
          pmfShannonEntropyReal (pred t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pmfShannonEntropyReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← toReal_testFeatureJointPMF, toReal_testFeatureJointPMF_eq_mul_predictive,
          Real.negMulLog]; ring

/-- Conditional Shannon entropy `H(X | Θ)` of `X` given direct access to `θ`. -/
def paramCondEntropy [Fintype Θ] [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) : ℝ :=
  ∑ θ : Θ, (prior θ).toReal * pmfShannonEntropyReal (likelihood θ)

/-- Definitional unfolding of `paramCondEntropy`. -/
theorem paramCondEntropy_def [Fintype Θ] [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) : paramCondEntropy prior likelihood =
      ∑ θ : Θ, (prior θ).toReal * pmfShannonEntropyReal (likelihood θ) := by rfl

/-- Conditional Shannon entropy `H(X | X^k)` of `X` given the `k`-sample training set `X^k`. -/
def sampleCondEntropy [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) : ℝ :=
  ∑ xs : Fin k → X, (sampleMarginalPMF prior likelihood k xs).toReal *
    pmfShannonEntropyReal (samplePredictivePMF prior likelihood k xs)

/-- Definitional unfolding of `sampleCondEntropy`. -/
theorem sampleCondEntropy_def [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) : sampleCondEntropy prior likelihood k =
      ∑ xs : Fin k → X, (sampleMarginalPMF prior likelihood k xs).toReal *
        pmfShannonEntropyReal (samplePredictivePMF prior likelihood k xs) := by rfl

/-- Marginal Shannon entropy `H(X)` of the test point `X`. -/
def testEntropy [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) : ℝ :=
  pmfShannonEntropyReal (testMarginalPMF prior likelihood)

/-- Definitional unfolding of `testEntropy`. -/
theorem testEntropy_def [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) :
    testEntropy prior likelihood = pmfShannonEntropyReal (testMarginalPMF prior likelihood) := by
  rfl

/-- Mutual information `I(X; T) = H(X) - H(X | T)` (in nats) between `X` and `T`. -/
def testFeatureMutualInfo [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) : ℝ :=
  testEntropy prior likelihood - featureCondEntropy prior likelihood k encoder

/-- Definitional unfolding of `testFeatureMutualInfo`. -/
theorem testFeatureMutualInfo_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    testFeatureMutualInfo prior likelihood k encoder =
      testEntropy prior likelihood - featureCondEntropy prior likelihood k encoder := by rfl

/-- Bridge between `testFeatureMutualInfo` and measure-theoretic `mutualInfo` on
`(testFeatureJointPMF prior likelihood k encoder).toMeasure`. -/
theorem testFeatureMutualInfo_eq_toReal_mutualInfo [Fintype X] [Fintype T]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    testFeatureMutualInfo prior likelihood k encoder =
      (mutualInfo (testFeatureJointPMF prior likelihood k encoder).toMeasure).toReal := by
  let ρ := (testFeatureJointPMF prior likelihood k encoder).toMeasure
  have hfst : ρ.fst = (testMarginalPMF prior likelihood).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_testFeatureJointPMF]
  rw [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ, hfst,
    shannonEntropyReal_toMeasure, ← testEntropy_def, ← featureCondEntropy_eq_condEntropyReal,
    testFeatureMutualInfo_def]; ring

end CrossEntropyAndConditionalEntropy

section BatchDistortionRateAndOuterBounds

variable {Θ X T : Type*}

/-- Batch distortion-rate function `D_B^k(R) = inf { H(X | T) : I(X^k; T) ≤ R }`. -/
def batchDistortionRate [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (T : Type*) [Fintype T] (R : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ encoder : DiscreteChannel (Fin k → X) T,
    channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R ∧
      featureCondEntropy prior likelihood k encoder = d}

/-- Definitional unfolding of `batchDistortionRate`. -/
theorem batchDistortionRate_def [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (T : Type*) [Fintype T] (R : ℝ) : batchDistortionRate prior likelihood k T R =
      sInf {d : ℝ | ∃ encoder : DiscreteChannel (Fin k → X) T,
        channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R ∧
          featureCondEntropy prior likelihood k encoder = d} := by rfl

/-- Every rate-`R`-feasible encoder bounds `batchDistortionRate` from above. -/
theorem batchDistortionRate_le_of_feasible [Fintype X] [Fintype T] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {R : ℝ}
    {encoder : DiscreteChannel (Fin k → X) T}
    (hR : channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R) :
    batchDistortionRate prior likelihood k T R ≤
      featureCondEntropy prior likelihood k encoder := by
  refine csInf_le ⟨0, ?_⟩ ⟨encoder, hR, rfl⟩; rintro _ ⟨enc, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)

/-- Greatest-lower-bound principle for `batchDistortionRate` on nonempty feasible sets. -/
theorem le_batchDistortionRate [Fintype X] [Fintype T] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {R B : ℝ}
    (hfeas : ∃ encoder : DiscreteChannel (Fin k → X) T,
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R)
    (hbound : ∀ encoder : DiscreteChannel (Fin k → X) T,
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R →
        B ≤ featureCondEntropy prior likelihood k encoder) :
    B ≤ batchDistortionRate prior likelihood k T R := by
  rcases hfeas with ⟨enc₀, henc₀⟩
  refine le_csInf ⟨_, enc₀, henc₀, rfl⟩ ?_; rintro _ ⟨enc, henc, rfl⟩; exact hbound enc henc

/-- Batch rate-distortion function `R_B^k(D) = inf { I(X^k; T) : H(X | T) ≤ D }`. -/
def batchRateDistortion [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (T : Type*) [Fintype T] (D : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ encoder : DiscreteChannel (Fin k → X) T,
    featureCondEntropy prior likelihood k encoder ≤ D ∧
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder = r}

/-- Definitional unfolding of `batchRateDistortion`. -/
theorem batchRateDistortion_def [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (T : Type*) [Fintype T] (D : ℝ) : batchRateDistortion prior likelihood k T D =
      sInf {r : ℝ | ∃ encoder : DiscreteChannel (Fin k → X) T,
        featureCondEntropy prior likelihood k encoder ≤ D ∧
          channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder = r} := by rfl

/-- Every distortion-`D`-feasible encoder bounds `batchRateDistortion` from above. -/
theorem batchRateDistortion_le_of_feasible [Fintype X] [Fintype T] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {D : ℝ}
    {encoder : DiscreteChannel (Fin k → X) T}
    (hD : featureCondEntropy prior likelihood k encoder ≤ D) :
    batchRateDistortion prior likelihood k T D ≤
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
  refine csInf_le ⟨0, ?_⟩ ⟨encoder, hD, rfl⟩; rintro _ ⟨enc, _, rfl⟩
  exact channelMutualInfoNat_nonneg (sampleMarginalPMF prior likelihood k) enc

/-- Greatest-lower-bound principle for `batchRateDistortion` on nonempty feasible sets. -/
theorem le_batchRateDistortion [Fintype X] [Fintype T] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {D B : ℝ}
    (hfeas : ∃ encoder : DiscreteChannel (Fin k → X) T,
      featureCondEntropy prior likelihood k encoder ≤ D)
    (hbound : ∀ encoder : DiscreteChannel (Fin k → X) T,
      featureCondEntropy prior likelihood k encoder ≤ D →
        B ≤ channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder) :
    B ≤ batchRateDistortion prior likelihood k T D := by
  rcases hfeas with ⟨enc₀, henc₀⟩
  refine le_csInf ⟨_, enc₀, henc₀, rfl⟩ ?_; rintro _ ⟨enc, henc, rfl⟩; exact hbound enc henc

/-- Batch information bottleneck Lagrangian `I(X^k; T) - β I(X; T)` (in nats). -/
def batchIBLagrangian [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ)
    (encoder : DiscreteChannel (Fin k → X) T) : ℝ :=
  channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder -
    β * testFeatureMutualInfo prior likelihood k encoder

/-- Definitional unfolding of `batchIBLagrangian`. -/
theorem batchIBLagrangian_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ)
    (encoder : DiscreteChannel (Fin k → X) T) : batchIBLagrangian prior likelihood k β encoder =
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder -
        β * testFeatureMutualInfo prior likelihood k encoder := by rfl

/-- Equivalence between the information bottleneck Lagrangian and distortion-rate Lagrangian up to
`-β H(X)`. -/
theorem batchIBLagrangian_eq_rate_add_condEntropy_sub [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (β : ℝ)
    (encoder : DiscreteChannel (Fin k → X) T) : batchIBLagrangian prior likelihood k β encoder =
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder +
        β * featureCondEntropy prior likelihood k encoder -
        β * testEntropy prior likelihood := by
  rw [batchIBLagrangian_def, testFeatureMutualInfo_def]; ring

private lemma discreteKLDiv_pmf_nonneg [Fintype X] (p q : PMF X)
    (hsupp : ∀ x : X, (q x).toReal = 0 → (p x).toReal = 0) :
    0 ≤ discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one hsupp

private lemma discreteKLDiv_pmf_eq_zero_iff [Fintype X] (p q : PMF X)
    (hsupp : ∀ x : X, (q x).toReal = 0 → (p x).toReal = 0) :
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, by rintro rfl; exact discreteKLDiv_self _⟩
  have hsub : p.support ⊆ q.support := fun x hx ↦ (q.mem_support_iff x).mpr fun hq0 ↦
    (ENNReal.toReal_pos ((p.mem_support_iff x).mp hx) (p.apply_ne_top x)).ne'
      (hsupp x (by simp [hq0]))
  have hce := pmfCrossEntropyReal_eq_pmfShannonEntropyReal_add_discreteKLDiv hsub
  rw [hkl, add_zero] at hce
  refine (pmfCrossEntropy_eq_pmfShannonEntropy_iff ?_).mp ?_
  · rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]; exact ENNReal.ofReal_ne_top
  · rw [pmfCrossEntropy_fintype hsub, ← pmfCrossEntropyReal_def, hce,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

private lemma mul_pmfShannonEntropyReal_sub_sum_eq_sum_discreteKLDiv {ι : Type*} [Fintype ι]
    [Fintype X] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ℝ} {q : ι → PMF X} {m : PMF X}
    (hm : ∀ x : X, s * (m x).toReal = ∑ i : ι, w i * (q i x).toReal) :
    s * pmfShannonEntropyReal m - ∑ i : ι, w i * pmfShannonEntropyReal (q i) =
      ∑ i : ι, w i * discreteKLDiv (fun x ↦ (q i x).toReal) (fun x ↦ (m x).toReal) := by
  by_cases hs : s ≤ 0
  · have hsum_w : ∑ i : ι, w i = s := by
      have h1 : ∑ x : X, s * (m x).toReal = ∑ x : X, ∑ i : ι, w i * (q i x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ hm x
      rw [← Finset.mul_sum, m.sum_toReal_eq_one, mul_one, Finset.sum_comm] at h1
      simpa only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one] using h1.symm
    have hw0 : ∀ i : ι, w i = 0 := fun i ↦
      le_antisymm (by linarith [Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)]) (hw i)
    simp [show s = 0 by rw [← hsum_w]; exact Finset.sum_eq_zero fun i _ ↦ hw0 i, hw0]
  · push Not at hs; rw [pmfShannonEntropyReal_def]
    have h1 : s * ∑ x : X, Real.negMulLog (m x).toReal =
        ∑ i : ι, ∑ x : X, w i * (q i x).toReal * (-Real.log (m x).toReal) := by
      rw [Finset.mul_sum, show (∑ x : X, s * Real.negMulLog (m x).toReal) =
        ∑ x : X, (∑ i : ι, w i * (q i x).toReal) * (-Real.log (m x).toReal) from
          Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog, ← hm x]; ring]
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [h1]; simp_rw [pmfShannonEntropyReal_def, discreteKLDiv_eq_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · by_cases hqi : (q i x).toReal = 0
      · simp [hqi]
      · have hwi_pos := lt_of_le_of_ne (hw i) (Ne.symm hwi)
        have hqi_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqi)
        have hle : w i * (q i x).toReal ≤ s * (m x).toReal := by
          rw [hm x]; exact Finset.single_le_sum (f := fun j : ι ↦ w j * (q j x).toReal)
            (fun j _ ↦ mul_nonneg (hw j) ENNReal.toReal_nonneg) (Finset.mem_univ i)
        have hmx_pos := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hwi_pos hqi_pos) hle) hs.le
        rw [Real.negMulLog, Real.log_div hqi_pos.ne' hmx_pos.ne']; ring

private lemma kl_term_nonneg_of_mixture {ι : Type*} [Fintype ι] [Fintype X]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ℝ} {q : ι → PMF X} {m : PMF X}
    (hm : ∀ x : X, s * (m x).toReal = ∑ i : ι, w i * (q i x).toReal) (i : ι) :
    0 ≤ w i * discreteKLDiv (fun x ↦ (q i x).toReal) (fun x ↦ (m x).toReal) := by
  by_cases hwi : w i = 0
  · rw [hwi, zero_mul]
  · refine mul_nonneg (hw i) (discreteKLDiv_pmf_nonneg (q i) m fun x hmx ↦ ?_)
    have h0 : ∑ j : ι, w j * (q j x).toReal = 0 := by rw [← hm x, hmx, mul_zero]
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw j) ENNReal.toReal_nonneg).mp h0 i (Finset.mem_univ i))).resolve_left hwi

private lemma sum_mul_pmfShannonEntropyReal_le_of_mixture {ι : Type*} [Fintype ι] [Fintype X]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ℝ} {q : ι → PMF X} {m : PMF X}
    (hm : ∀ x : X, s * (m x).toReal = ∑ i : ι, w i * (q i x).toReal) :
    ∑ i : ι, w i * pmfShannonEntropyReal (q i) ≤ s * pmfShannonEntropyReal m := by
  have h := mul_pmfShannonEntropyReal_sub_sum_eq_sum_discreteKLDiv hw hm
  have hnn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ kl_term_nonneg_of_mixture hw hm i
  linarith

/-- Exact KL decomposition of the distortion gap `H(X | T) - H(X | X^k)`. -/
theorem featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    featureCondEntropy prior likelihood k encoder - sampleCondEntropy prior likelihood k =
      ∑ xs : Fin k → X, ∑ t : T,
        (sampleMarginalPMF prior likelihood k xs).toReal * (encoder xs t).toReal *
          discreteKLDiv (fun x ↦ (samplePredictivePMF prior likelihood k xs x).toReal)
            (fun x ↦ (featurePredictivePMF prior likelihood k encoder t x).toReal) := by
  have hsample : sampleCondEntropy prior likelihood k = ∑ t : T, ∑ xs : Fin k → X,
      ((sampleMarginalPMF prior likelihood k xs).toReal * (encoder xs t).toReal) *
        pmfShannonEntropyReal (samplePredictivePMF prior likelihood k xs) := by
    rw [sampleCondEntropy_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun xs _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [featureCondEntropy_def, hsample, ← Finset.sum_sub_distrib, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ mul_pmfShannonEntropyReal_sub_sum_eq_sum_discreteKLDiv
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun x ↦ by
      rw [← toReal_testFeatureJointPMF_eq_mul_predictive, toReal_testFeatureJointPMF]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [toReal_sampleTestJointPMF_eq_mul_predictive]; ring

/-- Exact KL representation `I(X; T) = ∑ t, p(t) D_KL(p(· | t) || p_X)`. -/
theorem testFeatureMutualInfo_eq_sum_discreteKLDiv [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) :
    testFeatureMutualInfo prior likelihood k encoder =
      ∑ t : T, (featureMarginalPMF prior likelihood k encoder t).toReal *
        discreteKLDiv (fun x ↦ (featurePredictivePMF prior likelihood k encoder t x).toReal)
          (fun x ↦ (testMarginalPMF prior likelihood x).toReal) := by
  have h1 := mul_pmfShannonEntropyReal_sub_sum_eq_sum_discreteKLDiv
    (w := fun t : T ↦ (featureMarginalPMF prior likelihood k encoder t).toReal)
    (s := 1) (q := featurePredictivePMF prior likelihood k encoder)
    (m := testMarginalPMF prior likelihood) (fun _ ↦ ENNReal.toReal_nonneg) fun x ↦ by
      rw [one_mul, ← map_fst_testFeatureJointPMF prior likelihood k encoder, ← sum_snd_eq_map_fst,
        ENNReal.toReal_sum fun t _ ↦
          (testFeatureJointPMF prior likelihood k encoder).apply_ne_top (x, t)]
      exact Finset.sum_congr rfl fun t _ ↦
        toReal_testFeatureJointPMF_eq_mul_predictive prior likelihood k encoder x t
  rw [one_mul] at h1; rwa [testFeatureMutualInfo_def, testEntropy_def, featureCondEntropy_def]

/-- **Four-Term Distortion Chain**: `H(X | Θ) ≤ H(X | X^k) ≤ H(X | T) ≤ H(X)`. -/
theorem batch_distortion_range_chain [Fintype Θ] [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    paramCondEntropy prior likelihood ≤ sampleCondEntropy prior likelihood k ∧
      sampleCondEntropy prior likelihood k ≤ featureCondEntropy prior likelihood k encoder ∧
      featureCondEntropy prior likelihood k encoder ≤ testEntropy prior likelihood := by
  refine ⟨?_, ?_, ?_⟩
  · have hparam : paramCondEntropy prior likelihood = ∑ xs : Fin k → X, ∑ θ : Θ,
        ((prior θ).toReal * (iidSampleChannel likelihood k θ xs).toReal) *
          pmfShannonEntropyReal (likelihood θ) := by
      rw [paramCondEntropy_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hparam, sampleCondEntropy_def]
    exact Finset.sum_le_sum fun xs _ ↦ sum_mul_pmfShannonEntropyReal_le_of_mixture
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun x ↦ by
        rw [← toReal_sampleTestJointPMF_eq_mul_predictive, toReal_sampleTestJointPMF]
  · have hsample : sampleCondEntropy prior likelihood k = ∑ t : T, ∑ xs : Fin k → X,
        ((sampleMarginalPMF prior likelihood k xs).toReal * (encoder xs t).toReal) *
          pmfShannonEntropyReal (samplePredictivePMF prior likelihood k xs) := by
      rw [sampleCondEntropy_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun xs _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsample, featureCondEntropy_def]
    exact Finset.sum_le_sum fun t _ ↦ sum_mul_pmfShannonEntropyReal_le_of_mixture
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun x ↦ by
        rw [← toReal_testFeatureJointPMF_eq_mul_predictive, toReal_testFeatureJointPMF]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [toReal_sampleTestJointPMF_eq_mul_predictive]; ring
  · have h := sum_mul_pmfShannonEntropyReal_le_of_mixture
      (w := fun t : T ↦ (featureMarginalPMF prior likelihood k encoder t).toReal)
      (s := 1) (q := featurePredictivePMF prior likelihood k encoder)
      (m := testMarginalPMF prior likelihood) (fun _ ↦ ENNReal.toReal_nonneg) fun x ↦ by
        rw [one_mul, ← map_fst_testFeatureJointPMF prior likelihood k encoder,
          ← sum_snd_eq_map_fst, ENNReal.toReal_sum fun t _ ↦
            (testFeatureJointPMF prior likelihood k encoder).apply_ne_top (x, t)]
        exact Finset.sum_congr rfl fun t _ ↦
          toReal_testFeatureJointPMF_eq_mul_predictive prior likelihood k encoder x t
    rw [one_mul] at h; rwa [featureCondEntropy_def, testEntropy_def]

/-- **Data-Processing Inequality along `X - X^k - T`**: `I(X; T) ≤ I(X^k; T)`. -/
theorem testFeatureMutualInfo_le_channelMutualInfoNat [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    testFeatureMutualInfo prior likelihood k encoder ≤
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
  let qSX := sampleTestJointPMF prior likelihood k
  let pS := sampleMarginalPMF prior likelihood k
  let pX := testMarginalPMF prior likelihood
  let mT := featureMarginalPMF prior likelihood k encoder
  let px : X → PMF (Fin k → X) := condPMFSnd qSX pS
  have hpx_mul : ∀ x xs, (pX x).toReal * (px x xs).toReal = (qSX (xs, x)).toReal := fun x xs ↦ by
    have h := toReal_joint_eq_mul_condPMFSnd qSX pS xs x
    rw [map_snd_sampleTestJointPMF] at h; exact h.symm
  have hout_mul : ∀ x t, (pX x).toReal * (channelOutputPMF (px x) encoder t).toReal =
      (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal := fun x t ↦ by
    rw [toReal_channelOutputPMF_apply, Finset.mul_sum, toReal_testFeatureJointPMF]
    exact Finset.sum_congr rfl fun xs _ ↦ by rw [← mul_assoc, hpx_mul]
  have hstep : ∀ x : X, (pX x).toReal *
      discreteKLDiv (fun t ↦ (channelOutputPMF (px x) encoder t).toReal) (fun t ↦ (mT t).toReal) ≤
      ∑ xs : Fin k → X, (qSX (xs, x)).toReal *
        discreteKLDiv (fun t ↦ (encoder xs t).toReal) (fun t ↦ (mT t).toReal) := fun x ↦ by
    by_cases hx : pX x = 0
    · have h0 : ∀ xs, (qSX (xs, x)).toReal = 0 :=
        fun xs ↦ by rw [← hpx_mul, hx, ENNReal.toReal_zero, zero_mul]
      simp [hx, h0]
    · have hconst : ∀ t : T, channelOutputPMF (px x) (fun _ ↦ mT) t = mT t := fun t ↦ by
        rw [channelOutputPMF_def, PMF.bind_const]
      have hkl := klDiv_output_le_conditional (px x) (W₁ := encoder) (W₂ := fun _ ↦ mT)
        fun xs t hmt ↦ by
          rw [featureMarginalPMF_apply] at hmt
          rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hmt xs (Finset.mem_univ xs)) with
            hm | he
          · left
            have hle : qSX (xs, x) ≤ pS xs := by
              dsimp only [qSX, pS]
              rw [← map_fst_sampleTestJointPMF prior likelihood k, ← sum_snd_eq_map_fst]
              exact Finset.single_le_sum (fun x' _ ↦ (zero_le : 0 ≤ qSX (xs, x')))
                (Finset.mem_univ x)
            have hj0 := le_antisymm (hle.trans hm.le) (zero_le : (0 : ℝ≥0∞) ≤ _)
            have hx_eq : qSX.map Prod.snd x = pX x :=
              congr_fun (congr_arg DFunLike.coe (map_snd_sampleTestJointPMF prior likelihood k)) x
            dsimp only [px]; rw [condPMFSnd_apply, hx_eq,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hx h), hj0, ENNReal.zero_div]
          · exact Or.inr he
      simp_rw [hconst] at hkl
      have hmul := mul_le_mul_of_nonneg_left hkl (ENNReal.toReal_nonneg (a := pX x))
      rw [Finset.mul_sum] at hmul
      exact hmul.trans_eq (Finset.sum_congr rfl fun xs _ ↦ by rw [← mul_assoc, hpx_mul])
  have hrhs : (∑ x : X, ∑ xs : Fin k → X, (qSX (xs, x)).toReal *
      discreteKLDiv (fun t ↦ (encoder xs t).toReal) (fun t ↦ (mT t).toReal)) =
      channelMutualInfoNat pS encoder := by
    rw [Finset.sum_comm, channelMutualInfoNat_eq_sum_discreteKLDiv, ← featureMarginalPMF_def]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ qSX.apply_ne_top (xs, x),
      sum_snd_eq_map_fst, map_fst_sampleTestJointPMF]
  have hlhs : (∑ x : X, (pX x).toReal *
      discreteKLDiv (fun t ↦ (channelOutputPMF (px x) encoder t).toReal)
        (fun t ↦ (mT t).toReal)) = testFeatureMutualInfo prior likelihood k encoder := by
    rw [testFeatureMutualInfo_eq_sum_discreteKLDiv]
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 := hout_mul x t
    have h2 := toReal_testFeatureJointPMF_eq_mul_predictive prior likelihood k encoder x t
    by_cases hj0 : (testFeatureJointPMF prior likelihood k encoder (x, t)).toReal = 0
    · rw [← mul_assoc, h1, hj0, zero_mul, ← mul_assoc, ← h2, hj0, zero_mul]
    · have hj_eq := h1.trans h2
      have hx_ne : (pX x).toReal ≠ 0 := fun h ↦ hj0 (by rw [← h1, h, zero_mul])
      have hm_ne : (mT t).toReal ≠ 0 := fun h ↦ hj0 (by rw [h2, h, zero_mul])
      rw [← mul_assoc, h1, ← mul_assoc, ← h2, show
        (channelOutputPMF (px x) encoder t).toReal / (mT t).toReal =
          (featurePredictivePMF prior likelihood k encoder t x).toReal / (pX x).toReal by
        rw [div_eq_div_iff hm_ne hx_ne]; linarith]
  exact hlhs ▸ hrhs ▸ Finset.sum_le_sum fun x _ ↦ hstep x

/-- **Data-Processing Rate Lower Bound** (per-encoder): `H(X) - H(X | T) ≤ I(X^k; T)`. -/
theorem sub_le_channelMutualInfoNat_of_featureCondEntropy [Fintype X] [Fintype T]
    {prior : PMF Θ} {likelihood : DiscreteChannel Θ X} {k : ℕ}
    {encoder : DiscreteChannel (Fin k → X) T} :
    testEntropy prior likelihood - featureCondEntropy prior likelihood k encoder ≤
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
  have hdpi := testFeatureMutualInfo_le_channelMutualInfoNat prior likelihood k encoder
  rw [testFeatureMutualInfo_def] at hdpi; exact hdpi

/-- **Data-Processing Rate Lower Bound** (`H(X) - D ≤ R_B^k(D)` on the feasible domain). -/
theorem sub_le_batchRateDistortion [Fintype X] [Fintype T] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {D : ℝ}
    (hfeas : ∃ encoder : DiscreteChannel (Fin k → X) T,
      featureCondEntropy prior likelihood k encoder ≤ D) :
    testEntropy prior likelihood - D ≤ batchRateDistortion prior likelihood k T D :=
  le_batchRateDistortion hfeas fun _ henc ↦
    (sub_le_channelMutualInfoNat_of_featureCondEntropy.trans' (by linarith))

end BatchDistortionRateAndOuterBounds

section OuterUpperBoundsAndCounterexample

variable {Θ X T : Type*}

/-- Feature marginal `p(t)` under a direct parameter encoder `Θ → PMF T` along `X - Θ - T`. -/
def directFeatureMarginalPMF (prior : PMF Θ) (directEncoder : DiscreteChannel Θ T) : PMF T :=
  channelOutputPMF prior directEncoder

/-- Definitional unfolding of `directFeatureMarginalPMF`. -/
theorem directFeatureMarginalPMF_def (prior : PMF Θ) (directEncoder : DiscreteChannel Θ T) :
    directFeatureMarginalPMF prior directEncoder = channelOutputPMF prior directEncoder := by rfl

/-- Joint distribution of `(X, T)` along the direct-parameter Markov chain `X - Θ - T`. -/
def directTestFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (directEncoder : DiscreteChannel Θ T) : PMF (X × T) :=
  markovPush (channelJointPMF prior likelihood) directEncoder

/-- Definitional unfolding of `directTestFeatureJointPMF`. -/
theorem directTestFeatureJointPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (directEncoder : DiscreteChannel Θ T) :
    directTestFeatureJointPMF prior likelihood directEncoder =
      (channelJointPMF prior likelihood).bind fun z ↦ (directEncoder z.1).map (Prod.mk z.2) := by
  rfl

/-- Posterior predictive distribution `p(x | t)` in the direct-parameter Markov chain
`X - Θ - T`. -/
def directFeaturePredictivePMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (directEncoder : DiscreteChannel Θ T) (t : T) : PMF X :=
  condPMFSnd (directTestFeatureJointPMF prior likelihood directEncoder)
    (testMarginalPMF prior likelihood) t

/-- Pointwise evaluation of `directFeaturePredictivePMF` at `x : X`. -/
@[simp, grind =]
theorem directFeaturePredictivePMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (directEncoder : DiscreteChannel Θ T) (t : T) (x : X) :
    directFeaturePredictivePMF prior likelihood directEncoder t x =
      if directFeatureMarginalPMF prior directEncoder t = 0 then
        testMarginalPMF prior likelihood x
      else directTestFeatureJointPMF prior likelihood directEncoder (x, t) /
        directFeatureMarginalPMF prior directEncoder t := by
  have hsnd : (directTestFeatureJointPMF prior likelihood directEncoder).map Prod.snd =
      directFeatureMarginalPMF prior directEncoder := by
    rw [directTestFeatureJointPMF, map_snd_markovPush, map_fst_channelJointPMF,
      directFeatureMarginalPMF_def]
  rw [directFeaturePredictivePMF, condPMFSnd_apply, hsnd]

/-- Conditional Shannon entropy `H(X | T)` in the direct-parameter Markov chain `X - Θ - T`. -/
def directFeatureCondEntropy [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (directEncoder : DiscreteChannel Θ T) : ℝ :=
  ∑ t : T, (directFeatureMarginalPMF prior directEncoder t).toReal *
    pmfShannonEntropyReal (directFeaturePredictivePMF prior likelihood directEncoder t)

/-- Definitional unfolding of `directFeatureCondEntropy`. -/
theorem directFeatureCondEntropy_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (directEncoder : DiscreteChannel Θ T) :
    directFeatureCondEntropy prior likelihood directEncoder =
      ∑ t : T, (directFeatureMarginalPMF prior directEncoder t).toReal *
        pmfShannonEntropyReal (directFeaturePredictivePMF prior likelihood directEncoder t) := by
  rfl

/-- Direct-parameter rate-distortion function `inf { I(Θ; T) : H(X | T) ≤ D }` along
`X - Θ - T`. -/
def directParamRateDistortion [Fintype Θ] [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (T : Type*) [Fintype T] (D : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ directEncoder : DiscreteChannel Θ T,
    directFeatureCondEntropy prior likelihood directEncoder ≤ D ∧
      channelMutualInfoNat prior directEncoder = r}

/-- Definitional unfolding of `directParamRateDistortion`. -/
theorem directParamRateDistortion_def [Fintype Θ] [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (T : Type*) [Fintype T] (D : ℝ) :
    directParamRateDistortion prior likelihood T D =
      sInf {r : ℝ | ∃ directEncoder : DiscreteChannel Θ T,
        directFeatureCondEntropy prior likelihood directEncoder ≤ D ∧
          channelMutualInfoNat prior directEncoder = r} := by rfl

private lemma channelMutualInfoNat_injective_pure {U : Type*} [Fintype U] [Fintype T]
    (p : PMF U) {e : U → T} (he : Function.Injective e) :
    channelMutualInfoNat p (fun u ↦ PMF.pure (e u)) = pmfShannonEntropyReal p := by
  have hout : channelOutputPMF p (fun u ↦ PMF.pure (e u)) = p.map e := by
    ext t; simp [channelOutputPMF_def, PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
    pmfShannonEntropyReal_map_of_injective p he]; simp

private lemma exists_injective_of_card_le {U : Type*} [Fintype U] [Fintype T]
    (hcard : Fintype.card U ≤ Fintype.card T) : ∃ e : U → T, Function.Injective e :=
  ⟨fun u ↦ (Fintype.equivFin T).symm (Fin.castLE hcard (Fintype.equivFin U u)),
    (Fintype.equivFin T).symm.injective.comp
      ((Fin.castLE_injective hcard).comp (Fintype.equivFin U).injective)⟩

private lemma markovPush_injective_condEntropy {U : Type*} [Fintype U] [Fintype X] [Fintype T]
    (q : PMF (U × X)) (fallback : PMF X) {e : U → T} (he : Function.Injective e) :
    (∑ t : T, ((markovPush q (fun u ↦ PMF.pure (e u))).map Prod.snd t).toReal *
      pmfShannonEntropyReal (condPMFSnd (markovPush q (fun u ↦ PMF.pure (e u))) fallback t)) =
      ∑ u : U, (q.map Prod.fst u).toReal *
        pmfShannonEntropyReal (condPMFSnd (q.map Prod.swap) fallback u) := by
  classical
  let W : DiscreteChannel U T := fun u ↦ PMF.pure (e u)
  have hm_eq : ∀ u : U, (markovPush q W).map Prod.snd (e u) = q.map Prod.fst u := fun u ↦ by
    rw [map_snd_markovPush, channelOutputPMF_apply_fintype, Finset.sum_eq_single u]
    · simp [W]
    · intro u' _ hne; simp [W, PMF.pure_apply, he.ne hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ u))
  have hm_out : ∀ t : T, (∀ u : U, e u ≠ t) → (markovPush q W).map Prod.snd t = 0 := fun t ht ↦ by
    rw [map_snd_markovPush, channelOutputPMF_apply_fintype]
    exact Finset.sum_eq_zero fun u _ ↦ by simp [W, PMF.pure_apply, (ht u).symm]
  have hzero : ∑ t ∈ Finset.univ \ Finset.univ.image e,
      ((markovPush q W).map Prod.snd t).toReal *
        pmfShannonEntropyReal (condPMFSnd (markovPush q W) fallback t) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at ht
    rw [hm_out t ht, ENNReal.toReal_zero, zero_mul]
  rw [show (Finset.univ : Finset T) =
      Finset.univ.image e ∪ (Finset.univ \ Finset.univ.image e) by ext t; simp,
    Finset.sum_union Finset.disjoint_sdiff, Finset.sum_image fun _ _ _ _ h ↦ he h, hzero,
    add_zero]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : q.map Prod.fst u = 0
  · rw [hm_eq, hu, ENNReal.toReal_zero, zero_mul, zero_mul]
  · rw [hm_eq]; congr 2; ext x
    have hswap : (q.map Prod.swap).map Prod.snd u = q.map Prod.fst u := by rw [PMF.map_comp]; rfl
    have hj_eq : markovPush q W (x, e u) = q (u, x) := by
      rw [markovPush_apply, Finset.sum_eq_single u]
      · simp [W]
      · intro u' _ hne; simp [W, PMF.pure_apply, he.ne hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ u))
    rw [condPMFSnd_apply, condPMFSnd_apply, hm_eq, hswap,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h), hj_eq, map_swap_apply]

/-- **Direct-Parameter Outer Upper Bound**: along `X - Θ - T`, when `|Θ| ≤ |T|` and
`H(X | Θ) ≤ D ≤ log |X|`, `directParamRateDistortion ≤ H(Θ) + log |X| - D`. -/
theorem directParamRateDistortion_le_paramEntropy_add_log_sub [Fintype Θ] [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) {D : ℝ}
    (hcard : Fintype.card Θ ≤ Fintype.card T)
    (hD_lo : paramCondEntropy prior likelihood ≤ D)
    (hD_hi : D ≤ Real.log (Fintype.card X)) :
    directParamRateDistortion prior likelihood T D ≤
      pmfShannonEntropyReal prior + Real.log (Fintype.card X) - D := by
  obtain ⟨e, he⟩ := exists_injective_of_card_le hcard
  let W : DiscreteChannel Θ T := fun θ ↦ PMF.pure (e θ)
  have hcond_W : directFeatureCondEntropy prior likelihood W =
      paramCondEntropy prior likelihood := by
    have h1 := markovPush_injective_condEntropy (channelJointPMF prior likelihood)
      (testMarginalPMF prior likelihood) he
    have hsnd : (markovPush (channelJointPMF prior likelihood) W).map Prod.snd =
        directFeatureMarginalPMF prior W := by
      rw [map_snd_markovPush, map_fst_channelJointPMF, directFeatureMarginalPMF_def]
    rw [hsnd, map_fst_channelJointPMF] at h1
    change (∑ t : T, (directFeatureMarginalPMF prior W t).toReal *
      pmfShannonEntropyReal (directFeaturePredictivePMF prior likelihood W t)) = _ at h1
    rw [directFeatureCondEntropy_def, h1, paramCondEntropy_def]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : prior θ = 0
    · simp [hθ]
    · congr 2; ext x
      have hswap :
          ((channelJointPMF prior likelihood).map Prod.swap).map Prod.snd θ = prior θ := by
        rw [PMF.map_comp, show Prod.snd ∘ Prod.swap = (@Prod.fst Θ X) from rfl,
          map_fst_channelJointPMF]
      rw [condPMFSnd_apply, hswap, ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h), map_swap_apply,
        channelJointPMF_apply, mul_comm (prior θ),
        ENNReal.mul_div_cancel_right hθ (prior.apply_ne_top θ)]
  have hinf : directParamRateDistortion prior likelihood T D ≤ pmfShannonEntropyReal prior := by
    rw [← channelMutualInfoNat_injective_pure prior he]
    refine csInf_le ⟨0, ?_⟩ ⟨W, hcond_W.trans_le hD_lo, rfl⟩
    rintro _ ⟨enc, _, rfl⟩; exact channelMutualInfoNat_nonneg prior enc
  linarith

/-- **Indirect `k`-Sample Outer Upper Bound**: along `X - Θ - X^k - T`, when `|X|^k ≤ |T|` and
`H(X | X^k) ≤ D ≤ log |X|`, `R_B^k(D) ≤ H(X^k) + log |X| - D`. -/
theorem batchRateDistortion_le_sampleEntropy_add_log_sub [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) {D : ℝ}
    (hcard : Fintype.card X ^ k ≤ Fintype.card T)
    (hD_lo : sampleCondEntropy prior likelihood k ≤ D)
    (hD_hi : D ≤ Real.log (Fintype.card X)) :
    batchRateDistortion prior likelihood k T D ≤
      pmfShannonEntropyReal (sampleMarginalPMF prior likelihood k) +
        Real.log (Fintype.card X) - D := by
  obtain ⟨e, he⟩ := exists_injective_of_card_le (U := Fin k → X) (by simpa using hcard)
  let W : DiscreteChannel (Fin k → X) T := fun xs ↦ PMF.pure (e xs)
  have hcond_W : featureCondEntropy prior likelihood k W =
      sampleCondEntropy prior likelihood k := by
    have h1 := markovPush_injective_condEntropy (sampleTestJointPMF prior likelihood k)
      (testMarginalPMF prior likelihood) he
    have hsnd : (markovPush (sampleTestJointPMF prior likelihood k) W).map Prod.snd =
        featureMarginalPMF prior likelihood k W := map_snd_testFeatureJointPMF _ _ _ _
    rw [hsnd, map_fst_sampleTestJointPMF] at h1; exact h1
  have hinf := batchRateDistortion_le_of_feasible (T := T) (hcond_W.trans_le hD_lo)
  rw [channelMutualInfoNat_injective_pure _ he] at hinf; linarith

private def cePrior : PMF Bool := PMF.uniformFintype Bool

private def ceLikelihood : DiscreteChannel Bool Bool := fun θ ↦
  PMF.ofFintype (fun x ↦ ((if θ = x then (3 / 4 : ℝ≥0) else 1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    cases θ <;> (rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_num))

private def ceTrueCount (xs : Fin 2 → Bool) : Fin 3 :=
  ⟨(if xs 0 then 1 else 0) + (if xs 1 then 1 else 0), by split_ifs <;> omega⟩

private lemma ceSampleMarginal_toReal (xs : Fin 2 → Bool) :
    (sampleMarginalPMF cePrior ceLikelihood 2 xs).toReal =
      if (ceTrueCount xs).val = 1 then 3 / 16 else 5 / 16 := by
  rw [sampleMarginalPMF_def, toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp only [cePrior, PMF.uniformFintype_apply, Fintype.card_bool, iidSampleChannel_apply,
    Fin.prod_univ_two, ceLikelihood, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ceTrueCount]
  rcases Bool.eq_false_or_eq_true (xs 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (xs 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num

private lemma ceSampleMarginal_ne_zero (xs : Fin 2 → Bool) :
    sampleMarginalPMF cePrior ceLikelihood 2 xs ≠ 0 := fun h0 ↦ by
  have h := ceSampleMarginal_toReal xs; rw [h0, ENNReal.toReal_zero] at h
  split_ifs at h <;> norm_num at h

private lemma ceSamplePredictive_toReal_true (xs : Fin 2 → Bool) :
    (samplePredictivePMF cePrior ceLikelihood 2 xs true).toReal =
      match (ceTrueCount xs).val with | 0 => 3 / 10 | 1 => 1 / 2 | _ => 7 / 10 := by
  rw [samplePredictivePMF_apply_of_ne_zero (ceSampleMarginal_ne_zero xs), ENNReal.toReal_div,
    ceSampleMarginal_toReal, toReal_sampleTestJointPMF, Fintype.sum_bool]
  simp only [cePrior, PMF.uniformFintype_apply, Fintype.card_bool, iidSampleChannel_apply,
    Fin.prod_univ_two, ceLikelihood, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ceTrueCount]
  rcases Bool.eq_false_or_eq_true (xs 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (xs 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num

private lemma ceSamplePredictive_inj_count {xs₁ xs₂ : Fin 2 → Bool}
    (h : samplePredictivePMF cePrior ceLikelihood 2 xs₁ =
      samplePredictivePMF cePrior ceLikelihood 2 xs₂) :
    ceTrueCount xs₁ = ceTrueCount xs₂ := by
  have ht : (samplePredictivePMF cePrior ceLikelihood 2 xs₁ true).toReal =
      (samplePredictivePMF cePrior ceLikelihood 2 xs₂ true).toReal := by rw [h]
  rw [ceSamplePredictive_toReal_true, ceSamplePredictive_toReal_true] at ht
  rcases c1 : ceTrueCount xs₁ with ⟨v1, hv1⟩; rcases c2 : ceTrueCount xs₂ with ⟨v2, hv2⟩
  ext; interval_cases v1 <;> interval_cases v2 <;> simp_all <;> norm_num at ht

private lemma fin2_bool_sum {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ xs : Fin 2 → Bool, f xs =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p ↦ ![p.1, p.2], fun xs ↦ (xs 0, xs 1), fun _ ↦ rfl,
      fun xs ↦ by ext i; fin_cases i <;> rfl⟩
  have he : ∀ p, e p = ![p.1, p.2] := fun _ ↦ rfl
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, he]
  abel

private lemma ceCountMarginal_toReal (s : Fin 3) :
    (((sampleMarginalPMF cePrior ceLikelihood 2).map ceTrueCount) s).toReal =
      if s.val = 1 then 3 / 8 else 5 / 16 := by
  classical
  have hc00 : ceTrueCount ![false, false] = 0 := by decide
  have hc01 : ceTrueCount ![false, true] = 1 := by decide
  have hc10 : ceTrueCount ![true, false] = 1 := by decide
  have hc11 : ceTrueCount ![true, true] = 2 := by decide
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun xs _ ↦ by
    split_ifs <;> [exact (sampleMarginalPMF cePrior ceLikelihood 2).apply_ne_top xs; simp],
    fin2_bool_sum]
  fin_cases s <;> simp [hc00, hc01, hc10, hc11, ceSampleMarginal_toReal]; norm_num

private lemma ce_strict_entropy_gap :
    pmfShannonEntropyReal cePrior + Real.log (Fintype.card Bool) -
        sampleCondEntropy cePrior ceLikelihood 2 <
      pmfShannonEntropyReal ((sampleMarginalPMF cePrior ceLikelihood 2).map ceTrueCount) := by
  have hprior : pmfShannonEntropyReal cePrior = Real.log 2 := by
    rw [cePrior, pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp [Real.negMulLog, Real.log_inv]; ring
  have hfalse : ∀ xs : Fin 2 → Bool,
      (samplePredictivePMF cePrior ceLikelihood 2 xs false).toReal =
        1 - (samplePredictivePMF cePrior ceLikelihood 2 xs true).toReal := fun xs ↦ by
    have h := (samplePredictivePMF cePrior ceLikelihood 2 xs).sum_toReal_eq_one
    rw [Fintype.sum_bool] at h; linarith
  have hD : sampleCondEntropy cePrior ceLikelihood 2 =
      (5 / 8) * (Real.negMulLog (3 / 10) + Real.negMulLog (7 / 10)) + (3 / 8) * Real.log 2 := by
    rw [sampleCondEntropy_def, fin2_bool_sum]
    simp only [pmfShannonEntropyReal_def, Fintype.sum_bool, ceSampleMarginal_toReal, hfalse,
      ceSamplePredictive_toReal_true, ceTrueCount, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Real.negMulLog]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; ring
  have hHS : pmfShannonEntropyReal ((sampleMarginalPMF cePrior ceLikelihood 2).map ceTrueCount) =
      (5 / 8) * (-Real.log (5 / 16)) + (3 / 8) * (-Real.log (3 / 8)) := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_three]
    simp only [ceCountMarginal_toReal, Fin.val_zero, Fin.val_one, Fin.val_two, Real.negMulLog]
    norm_num; ring
  have hlog3_10 : Real.log (3 / 10 : ℝ) = Real.log 3 - Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have hlog7_10 : Real.log (7 / 10 : ℝ) = Real.log 7 - Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have hlog5_16 : Real.log (5 / 16 : ℝ) = Real.log 5 - 4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog3_8 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hpow : Real.log ((3 : ℝ) ^ 9 * 7 ^ 7) < Real.log ((2 : ℝ) ^ 42) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hpow
  norm_num at hpow
  rw [hprior, show Real.log (Fintype.card Bool) = Real.log 2 by simp, hD, hHS]
  simp only [Real.negMulLog, hlog3_10, hlog7_10, hlog5_16, hlog3_8]; linarith

/-- **Counterexample to the Indirect `k`-Sample Parameter-Entropy Bound**:
for `Θ = X = Bool`, `k = 2`, uniform prior, and symmetric Bernoulli likelihoods `1/4, 3/4`, at the
achievable minimum distortion `D = H(X | X^2)`, every encoder into any finite alphabet `T`
satisfying `H(X | T) ≤ D` obeys `H(Θ) + log |X| - D < I(X^2; T)`, and whenever `3 ≤ |T|`, `D` is
attained and `H(Θ) + log |X| - D < R_B^2(D)`. -/
theorem exists_counterexample_batchRateDistortion_gt_paramEntropy_bound
    (T : Type*) [Fintype T] :
    ∃ (prior : PMF Bool) (likelihood : DiscreteChannel Bool Bool),
      let D := sampleCondEntropy prior likelihood 2
      (3 ≤ Fintype.card T →
        (∃ encoder : DiscreteChannel (Fin 2 → Bool) T,
          featureCondEntropy prior likelihood 2 encoder = D) ∧
        pmfShannonEntropyReal prior + Real.log (Fintype.card Bool) - D <
          batchRateDistortion prior likelihood 2 T D) ∧
      ∀ encoder : DiscreteChannel (Fin 2 → Bool) T,
        featureCondEntropy prior likelihood 2 encoder ≤ D →
          pmfShannonEntropyReal prior + Real.log (Fintype.card Bool) - D <
            channelMutualInfoNat (sampleMarginalPMF prior likelihood 2) encoder := by
  classical
  refine ⟨cePrior, ceLikelihood, ?_⟩; dsimp only
  let p := sampleMarginalPMF cePrior ceLikelihood 2
  let sPred := samplePredictivePMF cePrior ceLikelihood 2
  let D := sampleCondEntropy cePrior ceLikelihood 2
  have hmix_eq : ∀ (encoder : DiscreteChannel (Fin 2 → Bool) T) (t : T) (x : Bool),
      (featureMarginalPMF cePrior ceLikelihood 2 encoder t).toReal *
        (featurePredictivePMF cePrior ceLikelihood 2 encoder t x).toReal =
        ∑ xs : Fin 2 → Bool, ((p xs).toReal * (encoder xs t).toReal) * (sPred xs x).toReal :=
    fun encoder t x ↦ by
      rw [← toReal_testFeatureJointPMF_eq_mul_predictive, toReal_testFeatureJointPMF]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [toReal_sampleTestJointPMF_eq_mul_predictive]; ring
  have hlower : ∀ encoder : DiscreteChannel (Fin 2 → Bool) T,
      featureCondEntropy cePrior ceLikelihood 2 encoder ≤ D →
        pmfShannonEntropyReal (p.map ceTrueCount) ≤ channelMutualInfoNat p encoder := by
    intro encoder henc
    let fPred := featurePredictivePMF cePrior ceLikelihood 2 encoder
    have hge := (batch_distortion_range_chain cePrior ceLikelihood 2 encoder).2.1
    have heq : featureCondEntropy cePrior ceLikelihood 2 encoder - D = 0 :=
      le_antisymm (by linarith) (by linarith)
    rw [featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv] at heq
    have hterm_nn : ∀ (xs : Fin 2 → Bool) (t : T), 0 ≤ ((p xs).toReal * (encoder xs t).toReal) *
        discreteKLDiv (fun x ↦ (sPred xs x).toReal) (fun x ↦ (fPred t x).toReal) := fun xs t ↦
      kl_term_nonneg_of_mixture (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (hmix_eq encoder t) xs
    have hall_xs := (Finset.sum_eq_zero_iff_of_nonneg fun xs _ ↦
      Finset.sum_nonneg fun t _ ↦ hterm_nn xs t).mp heq
    have hpred_eq : ∀ xs t, encoder xs t ≠ 0 → sPred xs = fPred t := fun xs t hxt ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦ hterm_nn xs t').mp
        (hall_xs xs (Finset.mem_univ xs)) t (Finset.mem_univ t)
      have hw : (p xs).toReal * (encoder xs t).toReal ≠ 0 :=
        mul_ne_zero (ENNReal.toReal_pos (ceSampleMarginal_ne_zero xs) (p.apply_ne_top xs)).ne'
          (ENNReal.toReal_pos hxt ((encoder xs).apply_ne_top t)).ne'
      refine (discreteKLDiv_pmf_eq_zero_iff _ _ fun x hmx ↦ ?_).mp
        ((mul_eq_zero.mp h0).resolve_left hw)
      have hsum0 : ∑ xs' : Fin 2 → Bool,
          ((p xs').toReal * (encoder xs' t).toReal) * (sPred xs' x).toReal = 0 := by
        rw [← hmix_eq encoder t x, hmx, mul_zero]
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).mp
          hsum0 xs (Finset.mem_univ xs))).resolve_left hw
    let dec : T → Fin 3 := fun t ↦
      if h : ∃ xs : Fin 2 → Bool, encoder xs t ≠ 0 then ceTrueCount h.choose else 0
    have hdec_eq : ∀ xs t, encoder xs t ≠ 0 → dec t = ceTrueCount xs := fun xs t hxt ↦ by
      dsimp only [dec]; split_ifs with h'
      · exact ceSamplePredictive_inj_count
          ((hpred_eq h'.choose t h'.choose_spec).trans (hpred_eq xs t hxt).symm)
      · exact False.elim (h' ⟨xs, hxt⟩)
    let q := channelOutputPMF p encoder
    have hq_map : q.map dec = p.map ceTrueCount := by
      ext s; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      dsimp only [q]; simp_rw [channelOutputPMF_apply_fintype]
      have hite : ∀ t : T, (if s = dec t then ∑ xs : Fin 2 → Bool, p xs * encoder xs t else 0) =
          ∑ xs : Fin 2 → Bool, if s = ceTrueCount xs then p xs * encoder xs t else 0 := fun t ↦ by
        split_ifs with hs
        · refine Finset.sum_congr rfl fun xs _ ↦ ?_
          by_cases hxt : encoder xs t = 0
          · simp [hxt]
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hs.trans (hdec_eq xs t hxt)))]
        · symm; refine Finset.sum_eq_zero fun xs _ ↦ ?_
          by_cases hxt : encoder xs t = 0
          · simp [hxt]
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs (h.trans (hdec_eq xs t hxt).symm))]
      simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xs _ ↦ ?_
      split_ifs with hs
      · rw [← Finset.mul_sum, show ∑ t : T, encoder xs t = 1 by
          have h1 := (encoder xs).tsum_coe; rwa [tsum_fintype] at h1, mul_one]
      · simp
    have hrow_kl : ∀ xs : Fin 2 → Bool, -Real.log ((q.map dec (ceTrueCount xs)).toReal) ≤
        discreteKLDiv (fun t ↦ (encoder xs t).toReal) (fun t ↦ (q t).toReal) := fun xs ↦ by
      let s := ceTrueCount xs
      have hqs_pos : 0 < (q.map dec s).toReal := by
        rw [hq_map, ceCountMarginal_toReal]; split_ifs <;> norm_num
      let r : T → ℝ := fun t ↦ if s = dec t then (q t).toReal / (q.map dec s).toReal else 0
      have hr_sum : ∑ t : T, r t = 1 := by
        dsimp only [r]
        have hdiv : (∑ t : T, if s = dec t then (q t).toReal / (q.map dec s).toReal else 0) =
            (∑ t : T, if s = dec t then (q t).toReal else 0) / (q.map dec s).toReal := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        have hfib : (∑ t : T, if s = dec t then (q t).toReal else 0) = (q.map dec s).toReal := by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun t _ ↦ by split_ifs <;> [exact q.apply_ne_top t; simp]]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        rw [hdiv, hfib, div_self hqs_pos.ne']
      have hqt_pos : ∀ t, encoder xs t ≠ 0 → 0 < (q t).toReal := fun t hxt ↦ by
        refine ENNReal.toReal_pos (fun hsum0 ↦ ?_) (q.apply_ne_top t)
        rw [channelOutputPMF_apply_fintype] at hsum0
        exact mul_ne_zero (ceSampleMarginal_ne_zero xs) hxt
          (Finset.sum_eq_zero_iff.mp hsum0 xs (Finset.mem_univ xs))
      have hkl_r : 0 ≤ discreteKLDiv (fun t ↦ (encoder xs t).toReal) r := by
        refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
          (fun t ↦ by dsimp only [r]; split_ifs <;> positivity)
          (encoder xs).sum_toReal_eq_one hr_sum fun t hrt ↦ ?_
        by_contra hxt_r; have hxt : encoder xs t ≠ 0 := fun h ↦ hxt_r (by simp [h])
        dsimp only [r] at hrt
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hdec_eq xs t hxt).symm)] at hrt
        exact (div_pos (hqt_pos t hxt) hqs_pos).ne' hrt
      have hkl_split : discreteKLDiv (fun t ↦ (encoder xs t).toReal) r =
          discreteKLDiv (fun t ↦ (encoder xs t).toReal) (fun t ↦ (q t).toReal) +
            Real.log ((q.map dec s).toReal) := by
        have h1 : Real.log ((q.map dec s).toReal) =
            ∑ t : T, (encoder xs t).toReal * Real.log ((q.map dec s).toReal) := by
          rw [← Finset.sum_mul, (encoder xs).sum_toReal_eq_one, one_mul]
        rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hxt_r : (encoder xs t).toReal = 0
        · simp [hxt_r]
        · have hxt : encoder xs t ≠ 0 := fun h ↦ hxt_r (by simp [h])
          dsimp only [r]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hdec_eq xs t hxt).symm),
            div_div_eq_mul_div, mul_div_right_comm,
            Real.log_mul (div_ne_zero hxt_r (hqt_pos t hxt).ne') hqs_pos.ne']; ring
      linarith
    have hHS_sum : pmfShannonEntropyReal (p.map ceTrueCount) =
        ∑ xs : Fin 2 → Bool, (p xs).toReal *
          (-Real.log ((q.map dec (ceTrueCount xs)).toReal)) := by
      rw [hq_map, pmfShannonEntropyReal_def]
      calc
        (∑ s : Fin 3, Real.negMulLog (((p.map ceTrueCount) s).toReal))
          = ∑ s : Fin 3, ∑ xs : Fin 2 → Bool,
              (if s = ceTrueCount xs then (p xs).toReal else 0) *
                (-Real.log (((p.map ceTrueCount) s).toReal)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hp_map : ((p.map ceTrueCount) s).toReal =
                ∑ xs : Fin 2 → Bool, if s = ceTrueCount xs then (p xs).toReal else 0 := by
              rw [PMF.map_apply, tsum_fintype,
                ENNReal.toReal_sum fun xs _ ↦ by split_ifs <;> [exact p.apply_ne_top xs; simp]]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            rw [Real.negMulLog, hp_map, neg_mul, ← mul_neg, Finset.sum_mul]
        _ = ∑ xs : Fin 2 → Bool, (p xs).toReal *
              (-Real.log (((p.map ceTrueCount) (ceTrueCount xs)).toReal)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xs _ ↦ ?_
            rw [Finset.sum_eq_single (ceTrueCount xs)]
            · simp
            · intro _ _ hs; simp [hs]
            · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hHS_sum, channelMutualInfoNat_eq_sum_discreteKLDiv]
    exact Finset.sum_le_sum fun xs _ ↦
      mul_le_mul_of_nonneg_left (hrow_kl xs) ENNReal.toReal_nonneg
  refine ⟨fun hcard ↦ ?_, fun encoder henc ↦
    lt_of_lt_of_le ce_strict_entropy_gap (hlower encoder henc)⟩
  obtain ⟨e, he⟩ := exists_injective_of_card_le (U := Fin 3) (by simpa using hcard)
  let enc₀ : DiscreteChannel (Fin 2 → Bool) T := fun xs ↦ PMF.pure (e (ceTrueCount xs))
  have henc₀_eq : featureCondEntropy cePrior ceLikelihood 2 enc₀ = D := by
    have hdiff := featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv
      cePrior ceLikelihood 2 enc₀
    have hsum0 : ∑ xs : Fin 2 → Bool, ∑ t : T, (p xs).toReal * (enc₀ xs t).toReal *
        discreteKLDiv (fun x ↦ (sPred xs x).toReal)
          (fun x ↦ (featurePredictivePMF cePrior ceLikelihood 2 enc₀ t x).toReal) = 0 := by
      refine Finset.sum_eq_zero fun xs _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t = e (ceTrueCount xs)
      · subst ht
        suffices hsame : sPred xs =
            featurePredictivePMF cePrior ceLikelihood 2 enc₀ (e (ceTrueCount xs)) by
          rw [← hsame, discreteKLDiv_self, mul_zero]
        have hm_pos : featureMarginalPMF cePrior ceLikelihood 2 enc₀ (e (ceTrueCount xs)) ≠ 0 :=
          fun h0 ↦ by
            rw [featureMarginalPMF_apply] at h0
            have hxs0 := Finset.sum_eq_zero_iff.mp h0 xs (Finset.mem_univ xs)
            simp [enc₀, ceSampleMarginal_ne_zero xs] at hxs0
        have hm_r := (ENNReal.toReal_pos hm_pos
          ((featureMarginalPMF cePrior ceLikelihood 2 enc₀).apply_ne_top _)).ne'
        have htrue : (featurePredictivePMF cePrior ceLikelihood 2 enc₀
            (e (ceTrueCount xs)) true).toReal = (sPred xs true).toReal := by
          have hmul := hmix_eq enc₀ (e (ceTrueCount xs)) true
          have hnum : ∑ xs' : Fin 2 → Bool, ((p xs').toReal *
              (enc₀ xs' (e (ceTrueCount xs))).toReal) * (sPred xs' true).toReal =
              (featureMarginalPMF cePrior ceLikelihood 2 enc₀ (e (ceTrueCount xs))).toReal *
                (sPred xs true).toReal := by
            rw [featureMarginalPMF_def, toReal_channelOutputPMF_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun xs' _ ↦ ?_
            by_cases hc : ceTrueCount xs' = ceTrueCount xs
            · have hp_same : (sPred xs' true).toReal = (sPred xs true).toReal := by
                dsimp only [sPred]
                rw [ceSamplePredictive_toReal_true, ceSamplePredictive_toReal_true, hc]
              rw [hp_same]
            · simp [enc₀, PMF.pure_apply, he.ne (Ne.symm hc)]
          exact mul_left_cancel₀ hm_r (hmul.trans hnum)
        ext b; refine (ENNReal.toReal_eq_toReal_iff' ((sPred xs).apply_ne_top b)
          ((featurePredictivePMF cePrior ceLikelihood 2 enc₀
            (e (ceTrueCount xs))).apply_ne_top b)).mp ?_
        cases b
        · have h1 := (sPred xs).sum_toReal_eq_one
          have h2 := (featurePredictivePMF cePrior ceLikelihood 2 enc₀
            (e (ceTrueCount xs))).sum_toReal_eq_one
          rw [Fintype.sum_bool] at h1 h2; linarith
        · exact htrue.symm
      · simp [enc₀, PMF.pure_apply, ht]
    linarith
  exact ⟨⟨enc₀, henc₀_eq⟩, lt_of_lt_of_le ce_strict_entropy_gap
    (le_batchRateDistortion ⟨enc₀, henc₀_eq.le⟩ hlower)⟩

end OuterUpperBoundsAndCounterexample

end Papers.arxiv_1810_11499

end
