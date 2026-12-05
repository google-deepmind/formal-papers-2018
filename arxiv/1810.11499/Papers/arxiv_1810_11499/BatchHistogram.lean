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

public import Mathlib.Data.Sym.Card
public import Papers.arxiv_1810_11499.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Histogram Sufficiency for Discrete Batch Information Bottleneck

Formalization of empirical histogram sufficiency (`results_batch.tex`, Section III.A) of
Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for Distributed Learning*
(`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Empirical histogram and sufficient-statistic channels**: `sampleHistogram`,
  `iidSampleChannel_eq_multiset_prod`, `iidSampleChannel_eq_of_sampleHistogram_eq`,
  `histogramChannel`, `histogramMarginalPMF`, `toReal_histogramMarginalPMF_eq_sum_fiber`,
  `histogramTestJointPMF`, `histogramPredictivePMF`,
  `samplePredictivePMF_eq_histogramPredictivePMF`.
- **Histogram encoders and lifted/projected equivalence**: `liftHistogramEncoder`,
  `histogramFeatureMarginalPMF`, `histogramTestFeatureJointPMF`, `histogramFeaturePredictivePMF`,
  `histogramFeatureCondEntropy`, `histogramIBLagrangian`, `projectToHistogramEncoder`,
  `channelMutualInfoNat_liftHistogramEncoder`, `featureCondEntropy_liftHistogramEncoder`,
  `batchIBLagrangian_liftHistogramEncoder`, `featureCondEntropy_projectToHistogramEncoder`,
  `channelMutualInfoNat_projectToHistogramEncoder_le`.
- **Sufficiency reductions**: `batchDistortionRate_eq_histogram`,
  `batchRateDistortion_eq_histogram`, `batchIBLagrangian_inf_eq_histogram`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

section PrivateHelpers

variable {A B : Type*}

private lemma map_swap_apply_bd (q : PMF (A × B)) (b : B) (a : A) :
    q.map Prod.swap (b, a) = q (a, b) := by
  rw [PMF.map_apply, tsum_eq_single (a, b)] <;>
    [simp; (rintro ⟨a', b'⟩ hne; simp [show (b, a) ≠ (b', a') from
      fun h ↦ hne (Prod.ext (congr_arg Prod.snd h).symm (congr_arg Prod.fst h).symm)])]

private def condPMFSndBD (q : PMF (A × B)) (fallback : PMF A) (b : B) : PMF A := by
  classical
  exact if hb : q.map Prod.snd b = 0 then fallback else (q.fiberCond Prod.snd b hb).map Prod.fst

private lemma condPMFSndBD_apply (q : PMF (A × B)) (fallback : PMF A) (b : B) (a : A) :
    condPMFSndBD q fallback b a =
      if q.map Prod.snd b = 0 then fallback a else q (a, b) / q.map Prod.snd b := by
  classical
  dsimp only [condPMFSndBD]; split_ifs with hb
  · rfl
  · rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp [PMF.fiberCond_apply, div_eq_mul_inv]
    · rintro ⟨a', b'⟩ hne; by_cases ha : a = a'
      · subst ha; simp [PMF.fiberCond_apply, show b' ≠ b from fun h ↦ hne (Prod.ext rfl h)]
      · simp [ha]

private lemma toReal_joint_eq_mul_condPMFSndBD (q : PMF (A × B)) (fallback : PMF A) (a : A)
    (b : B) :
    (q (a, b)).toReal = (q.map Prod.snd b).toReal * (condPMFSndBD q fallback b a).toReal := by
  classical
  by_cases hb : q.map Prod.snd b = 0
  · have hle : q (a, b) ≤ q.map Prod.snd b := by
      rw [PMF.map_apply]
      exact le_trans (by simp) (le_tsum (fun z : A × B ↦ if b = z.2 then q z else 0) (a, b))
    rw [le_antisymm (hle.trans hb.le) zero_le, hb, ENNReal.toReal_zero, zero_mul]
  · rw [condPMFSndBD_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hb h), ENNReal.toReal_div,
      mul_div_cancel₀ _ (ENNReal.toReal_pos hb ((q.map Prod.snd).apply_ne_top b)).ne']

private lemma discreteKLDiv_pmf_nonneg_bd [Fintype A] (p q : PMF A)
    (hsupp : ∀ a : A, (q a).toReal = 0 → (p a).toReal = 0) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one hsupp

private lemma sum_eq_sum_fiber_of_map {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (f : U → V) (g : U → M) :
    ∑ u : U, g u = ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u ↦ f u = v), g u :=
  (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) g).symm

private lemma joint_le_map_fst_bd (q : PMF (A × B)) (a : A) (b : B) :
    q (a, b) ≤ q.map Prod.fst a := by
  classical
  rw [PMF.map_apply]
  exact le_trans (by simp) (le_tsum (fun z : A × B ↦ if a = z.1 then q z else 0) (a, b))

end PrivateHelpers

section HistogramSufficiency

variable {Θ X T : Type*}

/-- Empirical histogram (unordered multiset of size `k`) of a `k`-sample training tuple `xs`. -/
def sampleHistogram {k : ℕ} (xs : Fin k → X) : Sym X k :=
  ⟨(Finset.univ : Finset (Fin k)).val.map xs, by simp⟩

/-- Definitional unfolding of `sampleHistogram`. -/
theorem sampleHistogram_def {k : ℕ} (xs : Fin k → X) :
    sampleHistogram xs = ⟨(Finset.univ : Finset (Fin k)).val.map xs, by simp⟩ := by rfl

/-- Underlying multiset of `sampleHistogram xs`. -/
@[simp, grind =]
theorem coe_sampleHistogram {k : ℕ} (xs : Fin k → X) :
    (sampleHistogram xs : Multiset X) = (Finset.univ : Finset (Fin k)).val.map xs := by rfl

/-- The `k`-fold i.i.d. likelihood depends on `xs : Fin k → X` strictly through its empirical
histogram `sampleHistogram xs`. -/
theorem iidSampleChannel_eq_multiset_prod (likelihood : DiscreteChannel Θ X) (k : ℕ) (θ : Θ)
    (xs : Fin k → X) : iidSampleChannel likelihood k θ xs =
      ((sampleHistogram xs : Multiset X).map (likelihood θ)).prod := by
  rw [iidSampleChannel_apply, coe_sampleHistogram, Multiset.map_map]; rfl

/-- Permutation / histogram invariance of the i.i.d. sample likelihood. -/
theorem iidSampleChannel_eq_of_sampleHistogram_eq (likelihood : DiscreteChannel Θ X) {k : ℕ}
    (θ : Θ) {xs₁ xs₂ : Fin k → X} (h : sampleHistogram xs₁ = sampleHistogram xs₂) :
    iidSampleChannel likelihood k θ xs₁ = iidSampleChannel likelihood k θ xs₂ := by
  rw [iidSampleChannel_eq_multiset_prod, iidSampleChannel_eq_multiset_prod, h]

/-- Histogram likelihood channel `p(H_k | θ)` pushed forward from `iidSampleChannel`. -/
def histogramChannel (likelihood : DiscreteChannel Θ X) (k : ℕ) : DiscreteChannel Θ (Sym X k) :=
  fun θ ↦ (iidSampleChannel likelihood k θ).map sampleHistogram

/-- Definitional unfolding of `histogramChannel`. -/
theorem histogramChannel_def (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    histogramChannel likelihood k =
      fun θ ↦ (iidSampleChannel likelihood k θ).map sampleHistogram := by rfl

/-- Pointwise evaluation of `histogramChannel` on a finite alphabet `X`. -/
@[simp, grind =]
theorem histogramChannel_apply [Fintype X] [DecidableEq X] (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (θ : Θ) (h : Sym X k) : histogramChannel likelihood k θ h =
      ∑ xs : Fin k → X,
        if h = sampleHistogram xs then iidSampleChannel likelihood k θ xs else 0 := by
  rw [histogramChannel_def, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun xs _ ↦ by by_cases he : h = sampleHistogram xs <;> simp [he]

/-- Marginal distribution `p(H_k)` of the empirical histogram `H_k`. -/
def histogramMarginalPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    PMF (Sym X k) :=
  channelOutputPMF prior (histogramChannel likelihood k)

/-- Definitional unfolding of `histogramMarginalPMF`. -/
theorem histogramMarginalPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    histogramMarginalPMF prior likelihood k =
      channelOutputPMF prior (histogramChannel likelihood k) := by rfl

/-- `histogramMarginalPMF` is the pushforward of `sampleMarginalPMF` along `sampleHistogram`. -/
@[simp, grind =]
theorem sampleMarginalPMF_map_sampleHistogram (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) : (sampleMarginalPMF prior likelihood k).map sampleHistogram =
      histogramMarginalPMF prior likelihood k := by
  rw [sampleMarginalPMF_def, histogramMarginalPMF_def, channelOutputPMF_def, channelOutputPMF_def,
    PMF.map_bind]; rfl

/-- Finite-sum formula for `histogramMarginalPMF` over `Fin k → X`. -/
theorem histogramMarginalPMF_apply_sum_samples [Fintype X] [DecidableEq X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (h : Sym X k) :
    histogramMarginalPMF prior likelihood k h =
      ∑ xs : Fin k → X, if h = sampleHistogram xs then
        sampleMarginalPMF prior likelihood k xs else 0 := by
  rw [← sampleMarginalPMF_map_sampleHistogram, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun xs _ ↦ by by_cases he : h = sampleHistogram xs <;> simp [he]

/-- Real-valued fiber-sum decomposition of `histogramMarginalPMF` over sample tuples. -/
theorem toReal_histogramMarginalPMF_eq_sum_fiber [Fintype X] [DecidableEq X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (h : Sym X k) :
    (histogramMarginalPMF prior likelihood k h).toReal =
      ∑ xs ∈ Finset.univ.filter (fun xs : Fin k → X ↦ sampleHistogram xs = h),
        (sampleMarginalPMF prior likelihood k xs).toReal := by
  rw [histogramMarginalPMF_apply_sum_samples, ENNReal.toReal_sum fun xs _ ↦ by
    split_ifs <;> [exact (sampleMarginalPMF prior likelihood k).apply_ne_top xs; simp]]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext xs; simp [eq_comm]) fun _ _ ↦ rfl

/-- Joint distribution `p(H_k, X)` of the empirical histogram and a fresh test point `X`. -/
def histogramTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    PMF (Sym X k × X) :=
  (sampleTestJointPMF prior likelihood k).map fun z ↦ (sampleHistogram z.1, z.2)

/-- Definitional unfolding of `histogramTestJointPMF`. -/
theorem histogramTestJointPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    histogramTestJointPMF prior likelihood k =
      (sampleTestJointPMF prior likelihood k).map fun z ↦ (sampleHistogram z.1, z.2) := by rfl

/-- Finite-sum evaluation of `histogramTestJointPMF` over `xs : Fin k → X`. -/
theorem histogramTestJointPMF_apply [Fintype X] [DecidableEq X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (h : Sym X k) (x : X) :
    histogramTestJointPMF prior likelihood k (h, x) =
      ∑ xs : Fin k → X, if h = sampleHistogram xs then
        sampleTestJointPMF prior likelihood k (xs, x) else 0 := by
  classical
  rw [histogramTestJointPMF_def, PMF.map_apply, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [tsum_eq_single x]
  · by_cases hh : h = sampleHistogram xs <;> simp [hh]
  · intro x' hx'; split_ifs with heq
    · exact False.elim (hx' (congr_arg Prod.snd heq).symm)
    · rfl

/-- The first marginal of `histogramTestJointPMF` is `histogramMarginalPMF`. -/
@[simp, grind =]
theorem map_fst_histogramTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (histogramTestJointPMF prior likelihood k).map Prod.fst =
      histogramMarginalPMF prior likelihood k := by
  rw [histogramTestJointPMF_def, PMF.map_comp,
    show Prod.fst ∘ (fun z : (Fin k → X) × X ↦ (sampleHistogram z.1, z.2)) =
      sampleHistogram ∘ Prod.fst from rfl,
    ← PMF.map_comp, map_fst_sampleTestJointPMF, sampleMarginalPMF_map_sampleHistogram]

/-- The second marginal of `histogramTestJointPMF` is `testMarginalPMF`. -/
@[simp, grind =]
theorem map_snd_histogramTestJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (histogramTestJointPMF prior likelihood k).map Prod.snd =
      testMarginalPMF prior likelihood := by
  rw [histogramTestJointPMF_def, PMF.map_comp,
    show Prod.snd ∘ (fun z : (Fin k → X) × X ↦ (sampleHistogram z.1, z.2)) = Prod.snd from rfl,
    map_snd_sampleTestJointPMF]

/-- Posterior predictive distribution `p(x | H_k)` given `H_k`, falling back to `testMarginalPMF`
when `p(H_k) = 0`. -/
def histogramPredictivePMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (h : Sym X k) : PMF X :=
  condPMFSndBD ((histogramTestJointPMF prior likelihood k).map Prod.swap)
    (testMarginalPMF prior likelihood) h

/-- Pointwise evaluation of `histogramPredictivePMF` at `x : X`. -/
@[simp, grind =]
theorem histogramPredictivePMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (h : Sym X k) (x : X) : histogramPredictivePMF prior likelihood k h x =
      if histogramMarginalPMF prior likelihood k h = 0 then testMarginalPMF prior likelihood x
      else histogramTestJointPMF prior likelihood k (h, x) /
        histogramMarginalPMF prior likelihood k h := by
  rw [histogramPredictivePMF, condPMFSndBD_apply, PMF.map_comp,
    show Prod.snd ∘ Prod.swap = (@Prod.fst (Sym X k) X) from rfl,
    map_fst_histogramTestJointPMF, map_swap_apply_bd]

/-- Simplified formula for `histogramPredictivePMF` when `p(H_k) ≠ 0`. -/
theorem histogramPredictivePMF_apply_of_ne_zero {prior : PMF Θ} {likelihood : DiscreteChannel Θ X}
    {k : ℕ} {h : Sym X k} (hh : histogramMarginalPMF prior likelihood k h ≠ 0) (x : X) :
    histogramPredictivePMF prior likelihood k h x =
      histogramTestJointPMF prior likelihood k (h, x) /
        histogramMarginalPMF prior likelihood k h := by
  rw [histogramPredictivePMF_apply, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hh h0)]

/-- Unconditional product rule `p(H_k, x) = p(H_k) * p(x | H_k)` in real probabilities. -/
theorem toReal_histogramTestJointPMF_eq_mul_predictive (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (h : Sym X k) (x : X) :
    (histogramTestJointPMF prior likelihood k (h, x)).toReal =
      (histogramMarginalPMF prior likelihood k h).toReal *
        (histogramPredictivePMF prior likelihood k h x).toReal := by
  have heq := toReal_joint_eq_mul_condPMFSndBD
    ((histogramTestJointPMF prior likelihood k).map Prod.swap)
    (testMarginalPMF prior likelihood) x h
  rwa [map_swap_apply_bd, PMF.map_comp,
    show Prod.snd ∘ Prod.swap = (@Prod.fst (Sym X k) X) from rfl,
    map_fst_histogramTestJointPMF, ← histogramPredictivePMF] at heq

private lemma sampleMarginalPMF_eq_of_sampleHistogram_eq (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) {k : ℕ} {xs₁ xs₂ : Fin k → X}
    (h : sampleHistogram xs₁ = sampleHistogram xs₂) :
    sampleMarginalPMF prior likelihood k xs₁ = sampleMarginalPMF prior likelihood k xs₂ := by
  rw [sampleMarginalPMF_def, channelOutputPMF_def, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun θ ↦ by rw [iidSampleChannel_eq_of_sampleHistogram_eq likelihood θ h]

private lemma sampleTestJointPMF_eq_of_sampleHistogram_eq (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) {k : ℕ} {xs₁ xs₂ : Fin k → X}
    (h : sampleHistogram xs₁ = sampleHistogram xs₂) (x : X) :
    sampleTestJointPMF prior likelihood k (xs₁, x) =
      sampleTestJointPMF prior likelihood k (xs₂, x) := by
  rw [sampleTestJointPMF_def, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun θ ↦ by
    rw [channelJointPMF_apply, channelJointPMF_apply,
      iidSampleChannel_eq_of_sampleHistogram_eq likelihood θ h]

/-- **Posterior Predictive Sufficiency of the Empirical Histogram**: whenever `p(xs) ≠ 0`,
`p(H_k(xs)) ≠ 0` and `p(x | xs) = p(x | H_k(xs))` for every test point `x`. -/
theorem samplePredictivePMF_eq_histogramPredictivePMF [Finite X] {prior : PMF Θ}
    {likelihood : DiscreteChannel Θ X} {k : ℕ} {xs : Fin k → X}
    (hxs : sampleMarginalPMF prior likelihood k xs ≠ 0) :
    histogramMarginalPMF prior likelihood k (sampleHistogram xs) ≠ 0 ∧
      samplePredictivePMF prior likelihood k xs =
        histogramPredictivePMF prior likelihood k (sampleHistogram xs) := by
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let _ : Fintype X := Fintype.ofFinite X
  let fiber := Finset.univ.filter fun xs' : Fin k → X ↦ sampleHistogram xs = sampleHistogram xs'
  have hcard_ne : (fiber.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨xs, by simp [fiber]⟩).ne'
  have hmarg : histogramMarginalPMF prior likelihood k (sampleHistogram xs) =
      (fiber.card : ℝ≥0∞) * sampleMarginalPMF prior likelihood k xs := by
    rw [histogramMarginalPMF_apply_sum_samples, ← Finset.sum_filter,
      Finset.sum_congr rfl fun _ h ↦ (sampleMarginalPMF_eq_of_sampleHistogram_eq prior likelihood
        (Finset.mem_filter.mp h).2).symm, Finset.sum_const, nsmul_eq_mul]
  have hh_ne : histogramMarginalPMF prior likelihood k (sampleHistogram xs) ≠ 0 := by
    rw [hmarg]; exact mul_ne_zero hcard_ne hxs
  refine ⟨hh_ne, ?_⟩; ext x
  have hjoint : histogramTestJointPMF prior likelihood k (sampleHistogram xs, x) =
      (fiber.card : ℝ≥0∞) * sampleTestJointPMF prior likelihood k (xs, x) := by
    rw [histogramTestJointPMF_apply, ← Finset.sum_filter, Finset.sum_congr rfl fun _ h ↦
        (sampleTestJointPMF_eq_of_sampleHistogram_eq prior likelihood
          (Finset.mem_filter.mp h).2 x).symm, Finset.sum_const, nsmul_eq_mul]
  rw [samplePredictivePMF_apply_of_ne_zero hxs, histogramPredictivePMF_apply_of_ne_zero hh_ne,
    hjoint, hmarg, ENNReal.mul_div_mul_left _ _ hcard_ne (ENNReal.natCast_ne_top _)]

/-- Lift a histogram encoder `q : DiscreteChannel (Sym X k) T` to a sequence encoder. -/
def liftHistogramEncoder {k : ℕ} (q : DiscreteChannel (Sym X k) T) :
    DiscreteChannel (Fin k → X) T := fun xs ↦ q (sampleHistogram xs)

/-- Definitional unfolding of `liftHistogramEncoder`. -/
theorem liftHistogramEncoder_def {k : ℕ} (q : DiscreteChannel (Sym X k) T) :
    liftHistogramEncoder q = fun xs ↦ q (sampleHistogram xs) := by rfl

/-- Pointwise evaluation of `liftHistogramEncoder`. -/
@[simp, grind =]
theorem liftHistogramEncoder_apply {k : ℕ} (q : DiscreteChannel (Sym X k) T) (xs : Fin k → X)
    (t : T) : liftHistogramEncoder q xs t = q (sampleHistogram xs) t := by rfl

/-- Marginal distribution of `T` under a histogram encoder `q`. -/
def histogramFeatureMarginalPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (q : DiscreteChannel (Sym X k) T) : PMF T :=
  channelOutputPMF (histogramMarginalPMF prior likelihood k) q

/-- Definitional unfolding of `histogramFeatureMarginalPMF`. -/
theorem histogramFeatureMarginalPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (q : DiscreteChannel (Sym X k) T) : histogramFeatureMarginalPMF prior likelihood k q =
      channelOutputPMF (histogramMarginalPMF prior likelihood k) q := by rfl

/-- Joint distribution of `(X, T)` under a histogram encoder `q`. -/
def histogramTestFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (q : DiscreteChannel (Sym X k) T) : PMF (X × T) :=
  (histogramTestJointPMF prior likelihood k).bind fun z ↦ (q z.1).map (Prod.mk z.2)

/-- Definitional unfolding of `histogramTestFeatureJointPMF`. -/
theorem histogramTestFeatureJointPMF_def (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    histogramTestFeatureJointPMF prior likelihood k q =
      (histogramTestJointPMF prior likelihood k).bind fun z ↦ (q z.1).map (Prod.mk z.2) := by rfl

/-- Finite-sum evaluation of `histogramTestFeatureJointPMF`. -/
theorem histogramTestFeatureJointPMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) [Fintype (Sym X k)] (q : DiscreteChannel (Sym X k) T) (x : X) (t : T) :
    histogramTestFeatureJointPMF prior likelihood k q (x, t) =
      ∑ h : Sym X k, histogramTestJointPMF prior likelihood k (h, x) * q h t := by
  classical
  rw [histogramTestFeatureJointPMF_def, PMF.bind_apply, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single t] <;> [simp; (intro t' ht'; simp [ht'.symm])]
  · intro x' hx'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx'.symm], mul_zero]

/-- The `X`-marginal of `histogramTestFeatureJointPMF` is `testMarginalPMF`. -/
@[simp, grind =]
theorem map_fst_histogramTestFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    (histogramTestFeatureJointPMF prior likelihood k q).map Prod.fst =
      testMarginalPMF prior likelihood := by
  rw [← map_snd_histogramTestJointPMF prior likelihood k]
  ext x; simp only [histogramTestFeatureJointPMF_def, PMF.map_bind, PMF.map_comp,
    show ∀ x' : X, Prod.fst ∘ Prod.mk x' = Function.const T x' from fun _ ↦ rfl,
    PMF.map_const, PMF.bind_apply, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]

/-- The `T`-marginal of `histogramTestFeatureJointPMF` is `histogramFeatureMarginalPMF`. -/
@[simp, grind =]
theorem map_snd_histogramTestFeatureJointPMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    (histogramTestFeatureJointPMF prior likelihood k q).map Prod.snd =
      histogramFeatureMarginalPMF prior likelihood k q := by
  rw [histogramTestFeatureJointPMF_def, PMF.map_bind, histogramFeatureMarginalPMF_def,
    channelOutputPMF_def, ← map_fst_histogramTestJointPMF prior likelihood k, PMF.bind_map]
  congr 1; funext z
  rw [PMF.map_comp, show Prod.snd ∘ Prod.mk z.2 = (id : T → T) from rfl, PMF.map_id,
    Function.comp_apply]

/-- Posterior predictive distribution `p(x | t)` under a histogram encoder `q`, falling back to
`testMarginalPMF` when `p(t) = 0`. -/
def histogramFeaturePredictivePMF (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (q : DiscreteChannel (Sym X k) T) (t : T) : PMF X :=
  condPMFSndBD (histogramTestFeatureJointPMF prior likelihood k q)
    (testMarginalPMF prior likelihood) t

/-- Pointwise evaluation of `histogramFeaturePredictivePMF`. -/
@[simp, grind =]
theorem histogramFeaturePredictivePMF_apply (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (q : DiscreteChannel (Sym X k) T) (t : T) (x : X) :
    histogramFeaturePredictivePMF prior likelihood k q t x =
      if histogramFeatureMarginalPMF prior likelihood k q t = 0 then
        testMarginalPMF prior likelihood x
      else histogramTestFeatureJointPMF prior likelihood k q (x, t) /
        histogramFeatureMarginalPMF prior likelihood k q t := by
  rw [histogramFeaturePredictivePMF, condPMFSndBD_apply, map_snd_histogramTestFeatureJointPMF]

/-- Unconditional product rule `p(x, t) = p(t) * p(x | t)` for a histogram encoder `q`. -/
theorem toReal_histogramTestFeatureJointPMF_eq_mul_predictive (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) (x : X)
    (t : T) : (histogramTestFeatureJointPMF prior likelihood k q (x, t)).toReal =
      (histogramFeatureMarginalPMF prior likelihood k q t).toReal *
        (histogramFeaturePredictivePMF prior likelihood k q t x).toReal := by
  rw [histogramFeaturePredictivePMF, ← map_snd_histogramTestFeatureJointPMF prior likelihood k q]
  exact toReal_joint_eq_mul_condPMFSndBD _ _ x t

/-- Conditional entropy `H(X | T)` under a histogram encoder `q`. -/
def histogramFeatureCondEntropy [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) : ℝ :=
  ∑ t : T, (histogramFeatureMarginalPMF prior likelihood k q t).toReal *
    pmfShannonEntropyReal (histogramFeaturePredictivePMF prior likelihood k q t)

/-- Definitional unfolding of `histogramFeatureCondEntropy`. -/
theorem histogramFeatureCondEntropy_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    histogramFeatureCondEntropy prior likelihood k q =
      ∑ t : T, (histogramFeatureMarginalPMF prior likelihood k q t).toReal *
        pmfShannonEntropyReal (histogramFeaturePredictivePMF prior likelihood k q t) := by rfl

/-- Histogram-level IB Lagrangian `I(H_k; T) - β (H(X) - H(X | T))`. -/
def histogramIBLagrangian [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) : ℝ :=
  channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q -
    β * (testEntropy prior likelihood - histogramFeatureCondEntropy prior likelihood k q)

/-- Definitional unfolding of `histogramIBLagrangian`. -/
theorem histogramIBLagrangian_def [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) : histogramIBLagrangian prior likelihood k β q =
      channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q -
        β * (testEntropy prior likelihood -
          histogramFeatureCondEntropy prior likelihood k q) := by rfl

/-- Lifting a histogram encoder preserves the feature marginal `p(t)`. -/
@[simp, grind =]
theorem featureMarginalPMF_liftHistogramEncoder (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    featureMarginalPMF prior likelihood k (liftHistogramEncoder q) =
      histogramFeatureMarginalPMF prior likelihood k q := by
  rw [featureMarginalPMF_def, histogramFeatureMarginalPMF_def,
    ← sampleMarginalPMF_map_sampleHistogram, channelOutputPMF_def, channelOutputPMF_def,
    PMF.bind_map]; rfl

/-- Lifting a histogram encoder preserves the `(X, T)` joint distribution. -/
@[simp, grind =]
theorem testFeatureJointPMF_liftHistogramEncoder (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    testFeatureJointPMF prior likelihood k (liftHistogramEncoder q) =
      histogramTestFeatureJointPMF prior likelihood k q := by
  rw [testFeatureJointPMF_def, histogramTestFeatureJointPMF_def, histogramTestJointPMF_def,
    PMF.bind_map]; rfl

/-- Lifting a histogram encoder preserves the posterior predictive distribution `p(x | t)`. -/
@[simp, grind =]
theorem featurePredictivePMF_liftHistogramEncoder (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) (t : T) :
    featurePredictivePMF prior likelihood k (liftHistogramEncoder q) t =
      histogramFeaturePredictivePMF prior likelihood k q t := by ext x; simp

/-- Lifting a histogram encoder preserves the compression rate: `I(X^k; T) = I(H_k; T)`. -/
theorem channelMutualInfoNat_liftHistogramEncoder [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)]
    (q : DiscreteChannel (Sym X k) T) :
    channelMutualInfoNat (sampleMarginalPMF prior likelihood k) (liftHistogramEncoder q) =
      channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q := by
  classical
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, ← featureMarginalPMF_def,
    featureMarginalPMF_liftHistogramEncoder, histogramFeatureMarginalPMF_def]
  congr 1; rw [sum_eq_sum_fiber_of_map sampleHistogram]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [toReal_histogramMarginalPMF_eq_sum_fiber, Finset.sum_mul]
  exact Finset.sum_congr rfl fun xs hxs ↦ by
    rw [liftHistogramEncoder_def]; dsimp only; rw [(Finset.mem_filter.mp hxs).2]

/-- Lifting a histogram encoder preserves the conditional entropy `H(X | T)`. -/
theorem featureCondEntropy_liftHistogramEncoder [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (q : DiscreteChannel (Sym X k) T) :
    featureCondEntropy prior likelihood k (liftHistogramEncoder q) =
      histogramFeatureCondEntropy prior likelihood k q := by
  rw [featureCondEntropy_def, histogramFeatureCondEntropy_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Lifting a histogram encoder preserves the IB Lagrangian. -/
theorem batchIBLagrangian_liftHistogramEncoder [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (β : ℝ)
    (q : DiscreteChannel (Sym X k) T) :
    batchIBLagrangian prior likelihood k β (liftHistogramEncoder q) =
      histogramIBLagrangian prior likelihood k β q := by
  rw [batchIBLagrangian_def, testFeatureMutualInfo_def, histogramIBLagrangian_def,
    channelMutualInfoNat_liftHistogramEncoder, featureCondEntropy_liftHistogramEncoder]

/-- Projection of an arbitrary sequence-level encoder onto a histogram encoder by conditional
averaging over each histogram fiber `sampleHistogram ⁻¹' {h}`. -/
def projectToHistogramEncoder (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (encoder : DiscreteChannel (Fin k → X) T) : DiscreteChannel (Sym X k) T := by
  classical
  exact fun h ↦ if hh : histogramMarginalPMF prior likelihood k h = 0 then
    featureMarginalPMF prior likelihood k encoder
  else channelOutputPMF ((sampleMarginalPMF prior likelihood k).fiberCond sampleHistogram h (by
    rwa [sampleMarginalPMF_map_sampleHistogram])) encoder

/-- Pointwise evaluation of `projectToHistogramEncoder` on a finite alphabet `X`. -/
theorem projectToHistogramEncoder_apply [Fintype X] [DecidableEq X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T)
    (h : Sym X k) (t : T) : projectToHistogramEncoder prior likelihood k encoder h t =
      if histogramMarginalPMF prior likelihood k h = 0 then
        featureMarginalPMF prior likelihood k encoder t
      else (∑ xs : Fin k → X, if sampleHistogram xs = h then
          sampleMarginalPMF prior likelihood k xs * encoder xs t else 0) /
        histogramMarginalPMF prior likelihood k h := by
  classical
  dsimp only [projectToHistogramEncoder]; split_ifs with hh
  · rfl
  · rw [channelOutputPMF_apply_fintype, ENNReal.sum_div]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [PMF.fiberCond_apply, sampleMarginalPMF_map_sampleHistogram, Set.indicator]
    by_cases hxs : sampleHistogram xs = h <;>
      simp [hxs, Set.mem_preimage, div_eq_mul_inv, mul_right_comm]

private lemma mul_projectToHistogramEncoder_apply [Fintype X] [DecidableEq X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T)
    (h : Sym X k) (t : T) :
    histogramMarginalPMF prior likelihood k h *
        projectToHistogramEncoder prior likelihood k encoder h t =
      ∑ xs : Fin k → X, if sampleHistogram xs = h then
        sampleMarginalPMF prior likelihood k xs * encoder xs t else 0 := by
  rw [projectToHistogramEncoder_apply]; split_ifs with hh
  · rw [hh, zero_mul]; symm; refine Finset.sum_eq_zero fun xs _ ↦ ?_
    split_ifs with hxs
    · have hle : sampleMarginalPMF prior likelihood k xs ≤
          histogramMarginalPMF prior likelihood k h := by
        rw [histogramMarginalPMF_apply_sum_samples]
        exact le_trans (by simp [hxs])
          (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ xs))
      rw [le_antisymm (hle.trans hh.le) zero_le, zero_mul]
    · rfl
  · rw [mul_comm,
      ENNReal.div_mul_cancel hh ((histogramMarginalPMF prior likelihood k).apply_ne_top h)]

/-- Projecting any sequence-level encoder onto histogram fibers preserves
`testFeatureJointPMF`. -/
theorem histogramTestFeatureJointPMF_projectToHistogramEncoder [Finite X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    histogramTestFeatureJointPMF prior likelihood k
        (projectToHistogramEncoder prior likelihood k encoder) =
      testFeatureJointPMF prior likelihood k encoder := by
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let _ : Fintype X := Fintype.ofFinite X
  ext ⟨x, t⟩
  rw [histogramTestFeatureJointPMF_apply, testFeatureJointPMF_apply,
    sum_eq_sum_fiber_of_map sampleHistogram]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hst0 : ∀ xs, sampleMarginalPMF prior likelihood k xs = 0 →
      sampleTestJointPMF prior likelihood k (xs, x) = 0 := fun xs hsm ↦
    le_antisymm ((joint_le_map_fst_bd _ xs x).trans (by rw [map_fst_sampleTestJointPMF, hsm]))
      zero_le
  by_cases hh : histogramMarginalPMF prior likelihood k h = 0
  · have hhj : histogramTestJointPMF prior likelihood k (h, x) = 0 := le_antisymm
      ((joint_le_map_fst_bd _ h x).trans (by rw [map_fst_histogramTestJointPMF, hh])) zero_le
    rw [hhj, zero_mul]; symm; refine Finset.sum_eq_zero fun xs hxs ↦ ?_
    have hle : sampleMarginalPMF prior likelihood k xs ≤
        histogramMarginalPMF prior likelihood k h := by
      rw [histogramMarginalPMF_apply_sum_samples]
      exact le_trans (by simp [(Finset.mem_filter.mp hxs).2])
        (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ xs))
    rw [hst0 xs (le_antisymm (hle.trans hh.le) zero_le), zero_mul]
  · have hpred : ∀ xs ∈ Finset.univ.filter (fun xs : Fin k → X ↦ sampleHistogram xs = h),
        sampleTestJointPMF prior likelihood k (xs, x) = sampleMarginalPMF prior likelihood k xs *
          histogramPredictivePMF prior likelihood k h x := fun xs hxs ↦ by
      by_cases hsm : sampleMarginalPMF prior likelihood k xs = 0
      · rw [hst0 xs hsm, hsm, zero_mul]
      · have hsuff := (samplePredictivePMF_eq_histogramPredictivePMF hsm).2
        rw [(Finset.mem_filter.mp hxs).2] at hsuff
        rw [← hsuff, samplePredictivePMF_apply_of_ne_zero hsm, mul_comm,
          ENNReal.div_mul_cancel hsm ((sampleMarginalPMF prior likelihood k).apply_ne_top xs)]
    have hmul_h : histogramTestJointPMF prior likelihood k (h, x) =
        histogramMarginalPMF prior likelihood k h *
          histogramPredictivePMF prior likelihood k h x := by
      rw [histogramPredictivePMF_apply_of_ne_zero hh, mul_comm,
        ENNReal.div_mul_cancel hh ((histogramMarginalPMF prior likelihood k).apply_ne_top h)]
    rw [hmul_h, mul_right_comm, mul_projectToHistogramEncoder_apply, ← Finset.sum_filter,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun xs hxs ↦ by rw [hpred xs hxs]; ring

/-- Projecting an encoder onto histogram fibers preserves `featureMarginalPMF`. -/
theorem histogramFeatureMarginalPMF_projectToHistogramEncoder [Finite X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    histogramFeatureMarginalPMF prior likelihood k
        (projectToHistogramEncoder prior likelihood k encoder) =
      featureMarginalPMF prior likelihood k encoder := by
  rw [← map_snd_histogramTestFeatureJointPMF,
    histogramTestFeatureJointPMF_projectToHistogramEncoder, map_snd_testFeatureJointPMF]

/-- Projecting any sequence-level encoder onto histogram fibers preserves `H(X | T)`. -/
theorem featureCondEntropy_projectToHistogramEncoder [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (encoder : DiscreteChannel (Fin k → X) T) :
    histogramFeatureCondEntropy prior likelihood k
        (projectToHistogramEncoder prior likelihood k encoder) =
      featureCondEntropy prior likelihood k encoder := by
  rw [histogramFeatureCondEntropy_def, featureCondEntropy_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [histogramFeatureMarginalPMF_projectToHistogramEncoder]
  congr 2; ext x
  rw [histogramFeaturePredictivePMF_apply, featurePredictivePMF_apply,
    histogramFeatureMarginalPMF_projectToHistogramEncoder,
    histogramTestFeatureJointPMF_projectToHistogramEncoder]

/-- **Data-Processing Compression Improvement of Histogram Projection**: averaging any encoder
over histogram fibers can only decrease or preserve the rate, `I(H_k; T') ≤ I(X^k; T)`. -/
theorem channelMutualInfoNat_projectToHistogramEncoder_le [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)]
    (encoder : DiscreteChannel (Fin k → X) T) :
    channelMutualInfoNat (histogramMarginalPMF prior likelihood k)
        (projectToHistogramEncoder prior likelihood k encoder) ≤
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
  classical
  let q := projectToHistogramEncoder prior likelihood k encoder
  let pH := histogramMarginalPMF prior likelihood k
  let pS := sampleMarginalPMF prior likelihood k
  let mT := featureMarginalPMF prior likelihood k encoder
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv, channelMutualInfoNat_eq_sum_discreteKLDiv,
    show channelOutputPMF pH q = mT from
      histogramFeatureMarginalPMF_projectToHistogramEncoder prior likelihood k encoder,
    show channelOutputPMF pS encoder = mT from
      (featureMarginalPMF_def prior likelihood k encoder).symm,
    sum_eq_sum_fiber_of_map sampleHistogram]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hh : pH h = 0
  · rw [hh, ENNReal.toReal_zero, zero_mul]
    refine Finset.sum_nonneg fun xs hxs ↦ ?_
    have hle : pS xs ≤ pH h := by
      dsimp only [pH, pS]; rw [histogramMarginalPMF_apply_sum_samples]
      exact le_trans (by simp [(Finset.mem_filter.mp hxs).2])
        (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ xs))
    rw [le_antisymm (hle.trans hh.le) zero_le, ENNReal.toReal_zero, zero_mul]
  · have hpf : pS.map sampleHistogram h ≠ 0 := by rwa [sampleMarginalPMF_map_sampleHistogram]
    let fib := pS.fiberCond sampleHistogram h hpf
    have hq_eq : q h = channelOutputPMF fib encoder := by
      dsimp only [q, projectToHistogramEncoder]; split_ifs with h0
      · exact False.elim (hh h0)
      · rfl
    have hconst : ∀ t : T, channelOutputPMF fib (fun _ ↦ mT) t = mT t := fun _ ↦ by
      rw [channelOutputPMF_def, PMF.bind_const]
    have hkl := klDiv_output_le_conditional fib (W₁ := encoder) (W₂ := fun _ ↦ mT)
      fun xs t hmt ↦ by
        rw [featureMarginalPMF_apply] at hmt
        rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hmt xs (Finset.mem_univ xs)) with hm | he
        · left; dsimp only [fib]; rw [PMF.fiberCond_apply, Set.indicator_apply]
          split_ifs <;> simp [pS, hm]
        · exact Or.inr he
    simp_rw [hconst, ← hq_eq] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl (ENNReal.toReal_nonneg (a := pH h))
    rw [Finset.mul_sum] at hmul; refine hmul.trans_eq ?_; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    by_cases hxs : sampleHistogram xs = h
    · have hfib_mul : (pH h).toReal * (fib xs).toReal = (pS xs).toReal := by
        rw [← ENNReal.toReal_mul]; congr 1; dsimp only [fib]
        rw [PMF.fiberCond_apply, sampleMarginalPMF_map_sampleHistogram,
          Set.indicator_of_mem (by simp [hxs]), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel hh (pH.apply_ne_top h), mul_one]
      simp only [hxs, ↓reduceIte, ← mul_assoc, hfib_mul, pS]
    · simp [hxs, show fib xs = 0 by dsimp only [fib]; rw [PMF.fiberCond_apply,
        Set.indicator_of_notMem (by simp [hxs]), zero_mul]]

/-- **Sufficient-Statistic Reduction of `batchDistortionRate`**: restricting encoders to depend
only on the empirical histogram `H_k` leaves `D_B^k(R)` unchanged. -/
theorem batchDistortionRate_eq_histogram [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (R : ℝ) :
    batchDistortionRate prior likelihood k T R =
      sInf {d : ℝ | ∃ q : DiscreteChannel (Sym X k) T,
        channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q ≤ R ∧
          histogramFeatureCondEntropy prior likelihood k q = d} := by
  rw [batchDistortionRate_def]; congr 1; ext d; refine ⟨?_, ?_⟩
  · rintro ⟨enc, hR, rfl⟩
    exact ⟨projectToHistogramEncoder prior likelihood k enc,
      (channelMutualInfoNat_projectToHistogramEncoder_le prior likelihood k enc).trans hR,
      featureCondEntropy_projectToHistogramEncoder prior likelihood k enc⟩
  · rintro ⟨q, hR, rfl⟩
    exact ⟨liftHistogramEncoder q, by rwa [channelMutualInfoNat_liftHistogramEncoder],
      featureCondEntropy_liftHistogramEncoder prior likelihood k q⟩

/-- **Sufficient-Statistic Reduction of `batchRateDistortion`**: restricting encoders to depend
only on the empirical histogram `H_k` leaves `R_B^k(D)` unchanged. -/
theorem batchRateDistortion_eq_histogram [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (D : ℝ) :
    batchRateDistortion prior likelihood k T D =
      sInf {r : ℝ | ∃ q : DiscreteChannel (Sym X k) T,
        histogramFeatureCondEntropy prior likelihood k q ≤ D ∧
          channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q = r} := by
  rw [batchRateDistortion_def]
  set S₁ := {r : ℝ | ∃ encoder : DiscreteChannel (Fin k → X) T,
    featureCondEntropy prior likelihood k encoder ≤ D ∧
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder = r}
  set S₂ := {r : ℝ | ∃ q : DiscreteChannel (Sym X k) T,
    histogramFeatureCondEntropy prior likelihood k q ≤ D ∧
      channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q = r}
  have hsub : S₂ ⊆ S₁ := by
    rintro r ⟨q, hD, rfl⟩
    exact ⟨liftHistogramEncoder q, by rwa [featureCondEntropy_liftHistogramEncoder],
      channelMutualInfoNat_liftHistogramEncoder prior likelihood k q⟩
  by_cases hne : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      rcases hne with ⟨_, enc, hD, rfl⟩
      exact ⟨_, projectToHistogramEncoder prior likelihood k enc,
        by rwa [featureCondEntropy_projectToHistogramEncoder], rfl⟩
    have hbdd₁ : BddBelow S₁ :=
      ⟨0, by rintro _ ⟨enc, _, rfl⟩; exact channelMutualInfoNat_nonneg _ _⟩
    refine le_antisymm (csInf_le_csInf hbdd₁ hne₂ hsub) (le_csInf hne ?_)
    rintro _ ⟨enc, hD, rfl⟩
    exact (csInf_le (hbdd₁.mono hsub) ⟨projectToHistogramEncoder prior likelihood k enc,
      by rwa [featureCondEntropy_projectToHistogramEncoder], rfl⟩).trans
      (channelMutualInfoNat_projectToHistogramEncoder_le prior likelihood k enc)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,
      Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (h.mono hsub)]

/-- **Sufficient-Statistic Reduction of the IB Lagrangian Infimum**: the infimum of
`batchIBLagrangian` over all sequence encoders equals the infimum of `histogramIBLagrangian` over
histogram encoders. -/
theorem batchIBLagrangian_inf_eq_histogram [Fintype X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)] (T : Type*) [Fintype T]
    (β : ℝ) :
    sInf (Set.range (batchIBLagrangian (T := T) prior likelihood k β)) =
      sInf (Set.range (histogramIBLagrangian (T := T) prior likelihood k β)) := by
  have hsub : Set.range (histogramIBLagrangian (T := T) prior likelihood k β) ⊆
      Set.range (batchIBLagrangian (T := T) prior likelihood k β) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨liftHistogramEncoder q, batchIBLagrangian_liftHistogramEncoder prior likelihood k β q⟩
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    have hne₂ : (Set.range (histogramIBLagrangian (T := T) prior likelihood k β)).Nonempty :=
      ⟨_, fun _ ↦ PMF.pure t₀, rfl⟩
    have hbdd₁ : BddBelow (Set.range (batchIBLagrangian (T := T) prior likelihood k β)) := by
      refine ⟨-|β| * Real.log (Fintype.card X), ?_⟩
      rintro _ ⟨enc, rfl⟩; rw [batchIBLagrangian_def]
      have h1 := channelMutualInfoNat_nonneg (sampleMarginalPMF prior likelihood k) enc
      have h2 : testFeatureMutualInfo prior likelihood k enc ≤ Real.log (Fintype.card X) := by
        rw [testFeatureMutualInfo_def, testEntropy_def]
        have hf : 0 ≤ featureCondEntropy prior likelihood k enc := by
          rw [featureCondEntropy_def]; exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
        linarith [pmfShannonEntropyReal_le_log_card (testMarginalPMF prior likelihood)]
      have h3 : 0 ≤ testFeatureMutualInfo prior likelihood k enc := by
        rw [testFeatureMutualInfo_eq_sum_discreteKLDiv]; refine Finset.sum_nonneg fun t _ ↦ ?_
        by_cases ht : featureMarginalPMF prior likelihood k enc t = 0
        · simp [ht]
        · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_pmf_nonneg_bd _ _ fun x hx ↦ ?_)
          have hfx0 : testMarginalPMF prior likelihood x = 0 := by
            by_contra hne; exact (ENNReal.toReal_pos hne
              ((testMarginalPMF prior likelihood).apply_ne_top x)).ne' hx
          rw [featurePredictivePMF_apply_of_ne_zero ht,
            le_antisymm ((joint_le_map_fst_bd _ x t).trans
              (by rw [map_fst_testFeatureJointPMF, hfx0])) zero_le, ENNReal.zero_div,
            ENNReal.toReal_zero]
      have h4 : β * testFeatureMutualInfo prior likelihood k enc ≤
          |β| * Real.log (Fintype.card X) := (mul_le_mul_of_nonneg_right (le_abs_self β) h3).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg β))
      linarith
    refine le_antisymm (csInf_le_csInf hbdd₁ hne₂ hsub) (le_csInf (hne₂.mono hsub) ?_)
    rintro _ ⟨enc, rfl⟩
    let q := projectToHistogramEncoder prior likelihood k enc
    have hle : histogramIBLagrangian prior likelihood k β q ≤
        batchIBLagrangian prior likelihood k β enc := by
      rw [histogramIBLagrangian_def, batchIBLagrangian_def, testFeatureMutualInfo_def,
        featureCondEntropy_projectToHistogramEncoder]
      linarith [channelMutualInfoNat_projectToHistogramEncoder_le prior likelihood k enc]
    exact (csInf_le (hbdd₁.mono hsub) ⟨q, rfl⟩).trans hle
  · have h1 : Set.range (batchIBLagrangian (T := T) prior likelihood k β) = ∅ := by
      ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro enc; obtain ⟨xs, _⟩ := (sampleMarginalPMF prior likelihood k).support_nonempty
      obtain ⟨t, _⟩ := (enc xs).support_nonempty; exact False.elim (hT ⟨t⟩)
    have h2 : Set.range (histogramIBLagrangian (T := T) prior likelihood k β) = ∅ :=
      Set.subset_empty_iff.mp (by rw [h1] at hsub; exact hsub)
    rw [h1, h2]

end HistogramSufficiency

end Papers.arxiv_1810_11499

end
