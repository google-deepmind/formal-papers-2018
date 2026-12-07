module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver J. Maclaren, "Is profile likelihood a
   true likelihood? An argument in favor", arXiv:1801.04369 (v4),
   https://arxiv.org/abs/1801.04369. Original paper copyright (c) 2018 Oliver J. Maclaren,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Possibility.CostDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preference Ordering, Likelihood Distance, and Tropical Bayes (`arXiv:1801.04369v4`)

Formalization of Section 6 (and companion log-space remarks in Sections 1 and 7) of Oliver J.
Maclaren, *"Is profile likelihood a true likelihood? An argument in favor"* (`arXiv:1801.04369v4`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) directly atop the
possibilistic pushforward and Maslov tropical-duality framework in
`PaperLib.Probability.Possibility`:

1. **Qualitative preference ordering induced by likelihood**: strict weak order
   `Papers.arxiv_1801_04369.LikelihoodPrefers` (`L θ₂ < L θ₁`), characterization of indifference as
   equal likelihood, positive-scaling invariance, preservation under profile likelihood pushforwards
   (`ProbabilityTheory.possPushforwardReal`) at fiber maximizers, and order-reversal by
   negative log-likelihood `Papers.arxiv_1801_04369.negLogCost`.
2. **Log-likelihood ratio and Tarantola likelihood distance**:
   `Papers.arxiv_1801_04369.logLikelihoodRatio` and `Papers.arxiv_1801_04369.likelihoodDist` (with
   the swapped ratio form `Papers.arxiv_1801_04369.likelihoodDistSwap`), symmetry,
   zero-iff-equal-likelihood, signed cocycle additivity over points and multiplicative likelihood
   factors, triangle inequality, Tarantola 1D quality-space segment additivity and exact betweenness
   characterization, induced `PseudoMetricSpace`
   (`Papers.arxiv_1801_04369.likelihoodPseudoMetricSpace`) and `MetricSpace`
   (`Papers.arxiv_1801_04369.likelihoodMetricSpace`), strict order-compatibility with
   `LikelihoodPrefers`, positive-scale invariance, base-change formula via
   `Papers.arxiv_1801_04369.likelihoodDistBase`, and minimum distance to a saturated submanifold
   (`Papers.arxiv_1801_04369.saturatedModelDist`).
3. **Tropical Bayes and Maslov negative-log-likelihood cost calculus**: normalized possibilistic
   Bayes posterior `Papers.arxiv_1801_04369.possBayesPosterior` (`IsRealPossibilityDist`, flat-prior
   distance invariance, and exact commutation of profiling and normalization), extended `WithTop ℝ`
   and real-valued Tropical Bayes cost posteriors (`Papers.arxiv_1801_04369.tropicalBayesCost`,
   `Papers.arxiv_1801_04369.tropicalBayesCostReal`), infimal profile cost
   (`Papers.arxiv_1801_04369.infCostProfileReal`), exact Maslov/log-space Tropical Bayes duality
   with `ProbabilityTheory.maslovCostVal`, `ProbabilityTheory.infCostPushforward`,
   `ProbabilityTheory.nnrealMulEquivMaxTropical`, and
   `ProbabilityTheory.nnrealMulEquivMinTropical`.
4. **Concrete continuous non-vacuity witness**: closed-form evaluation of 1D and 2D Gaussian
   Tropical Bayes posteriors, profile pushforwards, quadratic tropical costs attaining minimum `0`
   at the mode, and strictly positive likelihood distance separating distinct parameter values.

## Main declarations

* `Papers.arxiv_1801_04369.LikelihoodPrefers`,
  `Papers.arxiv_1801_04369.isStrictWeakOrder_likelihoodPrefers`,
  `Papers.arxiv_1801_04369.not_likelihoodPrefers_and_not_symm_iff`,
  `Papers.arxiv_1801_04369.likelihoodPrefers_const_mul_iff`,
  `Papers.arxiv_1801_04369.likelihoodPrefers_possPushforwardReal_iff_of_isMaxOn`,
  `Papers.arxiv_1801_04369.negLogCost`,
  `Papers.arxiv_1801_04369.likelihoodPrefers_iff_negLogCost_lt`:
  qualitative preference ordering induced by a likelihood or profile likelihood.
* `Papers.arxiv_1801_04369.logLikelihoodRatio`, `Papers.arxiv_1801_04369.likelihoodDist`,
  `Papers.arxiv_1801_04369.likelihoodDistSwap`, `Papers.arxiv_1801_04369.abs_log_div_swap`,
  `Papers.arxiv_1801_04369.likelihoodDist_eq_abs_log_div_swap`,
  `Papers.arxiv_1801_04369.likelihoodDist_eq_zero_iff`,
  `Papers.arxiv_1801_04369.logLikelihoodRatio_add`,
  `Papers.arxiv_1801_04369.logLikelihoodRatio_mul`,
  `Papers.arxiv_1801_04369.likelihoodDist_triangle`,
  `Papers.arxiv_1801_04369.likelihoodDist_add_iff_between`,
  `Papers.arxiv_1801_04369.likelihoodPseudoMetricSpace`,
  `Papers.arxiv_1801_04369.likelihoodMetricSpace`,
  `Papers.arxiv_1801_04369.likelihoodDistBase`, `Papers.arxiv_1801_04369.saturatedModelDist`:
  log-likelihood ratio, Tarantola quality-space metric, base change, and saturated-model distance.
* `Papers.arxiv_1801_04369.possBayesPosterior`,
  `Papers.arxiv_1801_04369.isRealPossibilityDist_possBayesPosterior`,
  `Papers.arxiv_1801_04369.possBayesPosterior_profile`,
  `Papers.arxiv_1801_04369.tropicalBayesCost`, `Papers.arxiv_1801_04369.tropicalBayesCostReal`,
  `Papers.arxiv_1801_04369.infCostProfileReal`,
  `Papers.arxiv_1801_04369.maslovCostVal_possBayesPosterior`,
  `Papers.arxiv_1801_04369.negLogCost_possBayesPosterior`,
  `Papers.arxiv_1801_04369.negLogCost_possPushforwardReal`,
  `Papers.arxiv_1801_04369.nnrealMulEquivMaxTropical_possBayesPosterior`,
  `Papers.arxiv_1801_04369.nnrealMulEquivMinTropical_possBayesPosterior`:
  Tropical Bayes posterior normalization, profiling commutation, and Maslov cost duality.
* `Papers.arxiv_1801_04369.gaussianPrior1D`, `Papers.arxiv_1801_04369.gaussianLik1D`,
  `Papers.arxiv_1801_04369.possBayesPosterior_gaussian1D`,
  `Papers.arxiv_1801_04369.tropicalBayesCostReal_gaussian1D`,
  `Papers.arxiv_1801_04369.likelihoodDist_gaussian1D_pos`,
  `Papers.arxiv_1801_04369.gaussianPrior2D`, `Papers.arxiv_1801_04369.gaussianLik2D`,
  `Papers.arxiv_1801_04369.possPushforwardReal_gaussian2D_fst`,
  `Papers.arxiv_1801_04369.infCostProfileReal_gaussian2D_fst`:
  concrete 1D and 2D continuous Gaussian Tropical Bayes witnesses.

## Source correspondence

Reference: `profile-likelihood-ojm-jstp.tex` (`arXiv:1801.04369v4`, Section 6, lines 174–195;
companion remarks in Section 1 line 71 and Section 7 lines 200–201).

* Equation (6.1) (line 181): `LikelihoodPrefers`, `likelihoodPrefers_def`, `likelihoodPrefers_iff`,
  `isStrictWeakOrder_likelihoodPrefers`, `not_likelihoodPrefers_and_not_symm_iff`,
  `likelihoodPrefers_const_mul_iff`, `possPushforwardReal_apply_eq_of_isMaxOn_fiber`,
  `likelihoodPrefers_possPushforwardReal_iff_of_isMaxOn`,
  `exists_likelihoodPrefers_of_likelihoodPrefers_possPushforwardReal`,
  `not_likelihoodPrefers_possPushforwardReal_of_isMaxOn`, `negLogCost`,
  `likelihoodPrefers_iff_negLogCost_lt`.
* Equation (6.2) and quality-space distance properties (lines 186–191):
  `logLikelihoodRatio`, `likelihoodDist`, `likelihoodDistSwap`, `abs_log_div_swap`,
  `likelihoodDist_eq_abs_log_div_swap`, `likelihoodDist_eq_likelihoodDistSwap`,
  `likelihoodDist_self`, `likelihoodDist_nonneg`, `likelihoodDist_comm`,
  `likelihoodDist_eq_zero_iff`, `logLikelihoodRatio_neg`, `logLikelihoodRatio_add`,
  `logLikelihoodRatio_mul`, `likelihoodDist_triangle`, `likelihoodDist_add_of_le`,
  `likelihoodDist_add_iff_between`, `likelihoodPseudoMetricSpace`,
  `likelihoodPseudoMetricSpace_dist`, `likelihoodMetricSpace`, `likelihoodMetricSpace_dist`,
  `likelihoodDist_lt_of_likelihoodPrefers`, `likelihoodDist_const_mul`, `likelihoodDistBase`,
  `likelihoodDistBase_eq_div`, `saturatedModelDist`, `saturatedModelDist_nonneg`,
  `saturatedModelDist_le_of_mem`, `le_saturatedModelDist_iff`,
  `saturatedModelDist_eq_zero_of_mem`, `saturatedModelDist_eq_zero_of_exists_eq`.
* Tropical Bayes and Maslov negative-log-likelihood cost calculus (line 192; Section 1 line 71;
  Section 7 lines 200–201): `possBayesPosterior`, `isRealPossibilityDist_possBayesPosterior`,
  `likelihoodDist_possBayesPosterior`, `likelihoodDist_possBayesPosterior_flat`,
  `possBayesPosterior_profile`, `isRealPossibilityDist_possPushforwardReal_possBayesPosterior`,
  `tropicalBayesCost`, `tropicalBayesCostReal`, `infCostProfileReal`,
  `maslovCostVal_possBayesPosterior`, `negLogCost_possBayesPosterior`,
  `negLogCost_possPushforwardReal`, `maslovCostVal_possPushforwardReal_possBayesPosterior`,
  `likelihoodDist_eq_abs_negLogCost_sub`,
  `likelihoodDist_possBayesPosterior_eq_abs_tropicalBayesCostReal_sub`,
  `nnrealMulEquivMaxTropical_possBayesPosterior`, `nnrealMulEquivMinTropical_possBayesPosterior`,
  `possSetReal_pair_nnrealMulEquivMaxTropical`, `possSetReal_pair_nnrealMulEquivMinTropical`,
  and the 1D/2D Gaussian Tropical Bayes non-vacuity witnesses (`possBayesPosterior_gaussian1D`,
  `isRealPossibilityDist_gaussian1D`, `tropicalBayesCostReal_gaussian1D`,
  `likelihoodDist_gaussian1D_pos`, `possPushforwardReal_gaussian2D_fst`,
  `infCostProfileReal_gaussian2D_fst`).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_1801_04369

/-! ### 1. Qualitative preference ordering induced by likelihood -/

section LikelihoodPreference

variable {Θ : Type*}

/-- Qualitative preference relation induced by a likelihood function `L : Θ → ℝ`: `θ₁` is
strictly preferred to `θ₂` if and only if `L θ₂ < L θ₁`. -/
def LikelihoodPrefers (L : Θ → ℝ) (θ₁ θ₂ : Θ) : Prop :=
  L θ₂ < L θ₁

/-- Definitional unfolding of `LikelihoodPrefers`. -/
theorem likelihoodPrefers_def (L : Θ → ℝ) (θ₁ θ₂ : Θ) :
    LikelihoodPrefers L θ₁ θ₂ = (L θ₂ < L θ₁) :=
  rfl

/-- Logical characterization of `LikelihoodPrefers L θ₁ θ₂` as `L θ₂ < L θ₁`. -/
@[simp, grind =]
theorem likelihoodPrefers_iff {L : Θ → ℝ} {θ₁ θ₂ : Θ} :
    LikelihoodPrefers L θ₁ θ₂ ↔ L θ₂ < L θ₁ :=
  Iff.rfl

/-- Irreflexivity of the qualitative preference relation `LikelihoodPrefers L`. -/
theorem likelihoodPrefers_irrefl (L : Θ → ℝ) (θ : Θ) : ¬ LikelihoodPrefers L θ θ :=
  lt_irrefl (L θ)

/-- Asymmetry of `LikelihoodPrefers L`. -/
theorem likelihoodPrefers_asymm {L : Θ → ℝ} {θ₁ θ₂ : Θ} (h : LikelihoodPrefers L θ₁ θ₂) :
    ¬ LikelihoodPrefers L θ₂ θ₁ :=
  lt_asymm h

/-- Transitivity of `LikelihoodPrefers L`. -/
theorem likelihoodPrefers_trans {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁₂ : LikelihoodPrefers L θ₁ θ₂) (h₂₃ : LikelihoodPrefers L θ₂ θ₃) :
    LikelihoodPrefers L θ₁ θ₃ :=
  lt_trans h₂₃ h₁₂

/-- Negative transitivity of `LikelihoodPrefers L`. -/
theorem not_likelihoodPrefers_trans {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁₂ : ¬ LikelihoodPrefers L θ₁ θ₂) (h₂₃ : ¬ LikelihoodPrefers L θ₂ θ₃) :
    ¬ LikelihoodPrefers L θ₁ θ₃ := by
  rw [likelihoodPrefers_iff, not_lt] at h₁₂ h₂₃ ⊢
  exact h₁₂.trans h₂₃

/-- The qualitative preference relation `LikelihoodPrefers L` is a strict weak order on `Θ`. -/
theorem isStrictWeakOrder_likelihoodPrefers (L : Θ → ℝ) :
    IsStrictWeakOrder Θ (LikelihoodPrefers L) where
  irrefl := likelihoodPrefers_irrefl L
  trans _ _ _ h₁₂ h₂₃ := likelihoodPrefers_trans h₁₂ h₂₃
  incomp_trans a b c hab hbc := by
    rw [likelihoodPrefers_iff, likelihoodPrefers_iff, not_lt, not_lt] at hab hbc
    rw [likelihoodPrefers_iff, likelihoodPrefers_iff, not_lt, not_lt]
    exact ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Incomparability under `LikelihoodPrefers L` holds if and only if the two parameter values
have identical likelihood. -/
theorem not_likelihoodPrefers_and_not_symm_iff {L : Θ → ℝ} {θ₁ θ₂ : Θ} :
    ¬ LikelihoodPrefers L θ₁ θ₂ ∧ ¬ LikelihoodPrefers L θ₂ θ₁ ↔ L θ₁ = L θ₂ := by
  simp only [likelihoodPrefers_iff, not_lt]
  exact (@le_antisymm_iff ℝ _ (L θ₁) (L θ₂)).symm

/-- Positive scalar rescaling of the likelihood leaves `LikelihoodPrefers` invariant. -/
theorem likelihoodPrefers_const_mul_iff {L : Θ → ℝ} {c : ℝ} (hc : 0 < c) (θ₁ θ₂ : Θ) :
    LikelihoodPrefers (fun θ ↦ c * L θ) θ₁ θ₂ ↔ LikelihoodPrefers L θ₁ θ₂ := by
  simp only [likelihoodPrefers_iff, mul_lt_mul_iff_of_pos_left hc]

/-- When `θ` maximizes a bounded nonnegative likelihood `L` on the fiber `T ⁻¹' {ψ}`, the
profiled possibility `possPushforwardReal T L ψ` equals `L θ`. -/
theorem possPushforwardReal_apply_eq_of_isMaxOn_fiber {Ψ : Type*} (T : Θ → Ψ)
    {L : Θ → ℝ} (h0 : ∀ θ, 0 ≤ L θ) (hbdd : BddAbove (Set.range L))
    {ψ : Ψ} {θ : Θ} (hT : T θ = ψ) (hmax : IsMaxOn L (T ⁻¹' {ψ}) θ) :
    possPushforwardReal T L ψ = L θ := by
  apply le_antisymm
  · rw [possPushforwardReal_def, possSetReal_le_iff hbdd (h0 θ)]
    intro x hx
    exact hmax hx
  · rw [possPushforwardReal_def]
    exact le_possSetReal hbdd (Set.mem_preimage.mpr (by simpa using hT))

/-- On fiber maximizers `θ₁` and `θ₂`, the preference induced by the profile likelihood
`possPushforwardReal T L` agrees exactly with the background preference `LikelihoodPrefers L`. -/
theorem likelihoodPrefers_possPushforwardReal_iff_of_isMaxOn {Ψ : Type*} (T : Θ → Ψ)
    {L : Θ → ℝ} (h0 : ∀ θ, 0 ≤ L θ) (hbdd : BddAbove (Set.range L))
    {θ₁ θ₂ : Θ} (h₁ : IsMaxOn L (T ⁻¹' {T θ₁}) θ₁) (h₂ : IsMaxOn L (T ⁻¹' {T θ₂}) θ₂) :
    LikelihoodPrefers (possPushforwardReal T L) (T θ₁) (T θ₂) ↔ LikelihoodPrefers L θ₁ θ₂ := by
  rw [likelihoodPrefers_iff, likelihoodPrefers_iff,
    possPushforwardReal_apply_eq_of_isMaxOn_fiber T h0 hbdd rfl h₁,
    possPushforwardReal_apply_eq_of_isMaxOn_fiber T h0 hbdd rfl h₂]

/-- If the profile likelihood strictly prefers `ψ₁` to `ψ₂`, there exists a parameter `θ₁` in
the `ψ₁`-fiber strictly preferred to every parameter `θ₂` in the `ψ₂`-fiber. -/
theorem exists_likelihoodPrefers_of_likelihoodPrefers_possPushforwardReal {Ψ : Type*} (T : Θ → Ψ)
    {L : Θ → ℝ} (h0 : ∀ θ, 0 ≤ L θ) (hbdd : BddAbove (Set.range L))
    {ψ₁ ψ₂ : Ψ} (hpref : LikelihoodPrefers (possPushforwardReal T L) ψ₁ ψ₂) :
    ∃ θ₁ : Θ, T θ₁ = ψ₁ ∧ ∀ θ₂ : Θ, T θ₂ = ψ₂ → LikelihoodPrefers L θ₁ θ₂ := by
  rw [likelihoodPrefers_iff] at hpref
  have hnonneg : 0 ≤ possPushforwardReal T L ψ₂ := possPushforwardReal_nonneg T h0 hbdd ψ₂
  have hpos₁ : 0 < possPushforwardReal T L ψ₁ := hnonneg.trans_lt hpref
  have hne : (T ⁻¹' {ψ₁}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hz : possPushforwardReal T L ψ₁ = 0 := by
      rw [possPushforwardReal_def]
      dsimp only
      rw [hemp, possSetReal_empty]
    linarith
  have himg : (L '' (T ⁻¹' {ψ₁})).Nonempty := hne.image L
  rw [possPushforwardReal_def] at hpref
  dsimp only at hpref
  rw [possSetReal_apply] at hpref
  obtain ⟨y, ⟨θ₁, hθ₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup himg hpref
  refine ⟨θ₁, hθ₁, fun θ₂ hθ₂ ↦ ?_⟩
  rw [likelihoodPrefers_iff]
  have hle₂ : L θ₂ ≤ possPushforwardReal T L ψ₂ := by
    rw [possPushforwardReal_def]
    exact le_possSetReal hbdd (Set.mem_preimage.mpr (by simpa using hθ₂))
  exact hle₂.trans_lt hy

/-- Global maximizer equivariance: if `θ₀` maximizes `L` globally, no parameter is preferred to
`θ₀` and no image value `ψ` is preferred to `T θ₀` under the profile likelihood. -/
theorem not_likelihoodPrefers_possPushforwardReal_of_isMaxOn {Ψ : Type*} (T : Θ → Ψ)
    {L : Θ → ℝ} (h0 : ∀ θ, 0 ≤ L θ) (hbdd : BddAbove (Set.range L))
    {θ₀ : Θ} (hmax : IsMaxOn L Set.univ θ₀) (ψ : Ψ) :
    ¬ LikelihoodPrefers (possPushforwardReal T L) ψ (T θ₀) := by
  rw [likelihoodPrefers_iff, not_lt]
  exact ProbabilityTheory.IsMaxOn.possPushforwardReal h0 hbdd hmax T (Set.mem_univ ψ)

/-- Negative log-likelihood cost function `θ ↦ -Real.log (L θ)` associated with a likelihood
`L : Θ → ℝ`. -/
noncomputable def negLogCost (L : Θ → ℝ) (θ : Θ) : ℝ :=
  -Real.log (L θ)

open Real in
/-- Function-level unfolding of `negLogCost`. -/
theorem negLogCost_def (L : Θ → ℝ) : negLogCost L = fun θ ↦ -log (L θ) :=
  rfl

open Real in
/-- Pointwise evaluation formula `negLogCost L θ = -log (L θ)`. -/
theorem negLogCost_apply (L : Θ → ℝ) (θ : Θ) : negLogCost L θ = -log (L θ) :=
  rfl

/-- On positive likelihood values `0 < L θ`, the extended Maslov cost `maslovCostVal (L θ)`
equals the coerced real negative log-likelihood `↑(negLogCost L θ)`. -/
theorem maslovCostVal_eq_negLogCost_of_pos {L : Θ → ℝ} {θ : Θ} (hθ : 0 < L θ) :
    maslovCostVal (L θ) = (negLogCost L θ : WithTop ℝ) := by
  rw [maslovCostVal_of_pos hθ, negLogCost_apply]

/-- Order-reversal by negative log-likelihood on positive likelihoods: `θ₁` is preferred to `θ₂`
if and only if `θ₁` has strictly smaller negative log-likelihood cost than `θ₂`. -/
theorem likelihoodPrefers_iff_negLogCost_lt {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    LikelihoodPrefers L θ₁ θ₂ ↔ negLogCost L θ₁ < negLogCost L θ₂ := by
  rw [likelihoodPrefers_iff, negLogCost_apply, negLogCost_apply, neg_lt_neg_iff,
    Real.log_lt_log_iff h₂ h₁]

end LikelihoodPreference

/-! ### 2. Log-likelihood ratio and Tarantola likelihood distance -/

section LikelihoodDistance

variable {Θ : Type*}

/-- Signed log-likelihood ratio `Real.log (L θ₁ / L θ₂)` comparing parameter values `θ₁` and
`θ₂`. -/
noncomputable def logLikelihoodRatio (L : Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  Real.log (L θ₁ / L θ₂)

open Real in
/-- Function-level unfolding of `logLikelihoodRatio`. -/
theorem logLikelihoodRatio_def (L : Θ → ℝ) :
    logLikelihoodRatio L = fun θ₁ θ₂ ↦ log (L θ₁ / L θ₂) :=
  rfl

open Real in
/-- Pointwise evaluation formula `logLikelihoodRatio L θ₁ θ₂ = log (L θ₁ / L θ₂)`. -/
theorem logLikelihoodRatio_apply (L : Θ → ℝ) (θ₁ θ₂ : Θ) :
    logLikelihoodRatio L θ₁ θ₂ = log (L θ₁ / L θ₂) :=
  rfl

/-- Tarantola likelihood distance `D_L(θ₁, θ₂) := |logLikelihoodRatio L θ₁ θ₂|`. -/
noncomputable def likelihoodDist (L : Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  |logLikelihoodRatio L θ₁ θ₂|

/-- Function-level unfolding of `likelihoodDist`. -/
theorem likelihoodDist_def (L : Θ → ℝ) :
    likelihoodDist L = fun θ₁ θ₂ ↦ |logLikelihoodRatio L θ₁ θ₂| :=
  rfl

/-- Pointwise evaluation formula `likelihoodDist L θ₁ θ₂ = |logLikelihoodRatio L θ₁ θ₂|`. -/
theorem likelihoodDist_apply (L : Θ → ℝ) (θ₁ θ₂ : Θ) :
    likelihoodDist L θ₁ θ₂ = |logLikelihoodRatio L θ₁ θ₂| :=
  rfl

/-- Swapped-ratio form `|Real.log (L θ₂ / L θ₁)|` of the likelihood distance. -/
noncomputable def likelihoodDistSwap (L : Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  |Real.log (L θ₂ / L θ₁)|

open Real in
/-- Function-level unfolding of `likelihoodDistSwap`. -/
theorem likelihoodDistSwap_def (L : Θ → ℝ) :
    likelihoodDistSwap L = fun θ₁ θ₂ ↦ |log (L θ₂ / L θ₁)| :=
  rfl

open Real in
/-- Pointwise evaluation formula `likelihoodDistSwap L θ₁ θ₂ = |log (L θ₂ / L θ₁)|`. -/
theorem likelihoodDistSwap_apply (L : Θ → ℝ) (θ₁ θ₂ : Θ) :
    likelihoodDistSwap L θ₁ θ₂ = |log (L θ₂ / L θ₁)| :=
  rfl

open Real in
/-- Swapping numerator and denominator inside `|log (L θ₂ / L θ₁)|` preserves value for
positive likelihoods `0 < L θ₁` and `0 < L θ₂`. -/
theorem abs_log_div_swap {L : Θ → ℝ} {θ₁ θ₂ : Θ} (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    |log (L θ₂ / L θ₁)| = |log (L θ₁ / L θ₂)| := by
  rw [log_div h₂.ne' h₁.ne', log_div h₁.ne' h₂.ne', abs_sub_comm]

open Real in
/-- Equality between `likelihoodDist` and the swapped-ratio expression `|log (L θ₂ / L θ₁)|`
for positive likelihoods. -/
theorem likelihoodDist_eq_abs_log_div_swap {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist L θ₁ θ₂ = |log (L θ₂ / L θ₁)| := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, abs_log_div_swap h₁ h₂]

/-- Equality between `likelihoodDist` and `likelihoodDistSwap` for positive likelihoods. -/
theorem likelihoodDist_eq_likelihoodDistSwap {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist L θ₁ θ₂ = likelihoodDistSwap L θ₁ θ₂ :=
  (likelihoodDist_eq_abs_log_div_swap h₁ h₂).trans (likelihoodDistSwap_apply L θ₁ θ₂).symm

/-- Zero self-distance `likelihoodDist L θ θ = 0` for positive likelihood `0 < L θ`. -/
theorem likelihoodDist_self {L : Θ → ℝ} {θ : Θ} (h : 0 < L θ) : likelihoodDist L θ θ = 0 := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, div_self h.ne', Real.log_one, abs_zero]

/-- Nonnegativity `0 ≤ likelihoodDist L θ₁ θ₂` for positive likelihoods. -/
theorem likelihoodDist_nonneg {L : Θ → ℝ} {θ₁ θ₂ : Θ} (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    0 ≤ likelihoodDist L θ₁ θ₂ := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, Real.log_div h₁.ne' h₂.ne']
  exact abs_nonneg _

/-- Symmetry `likelihoodDist L θ₁ θ₂ = likelihoodDist L θ₂ θ₁` for positive likelihoods. -/
theorem likelihoodDist_comm {L : Θ → ℝ} {θ₁ θ₂ : Θ} (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist L θ₁ θ₂ = likelihoodDist L θ₂ θ₁ := by
  rw [likelihoodDist_eq_likelihoodDistSwap h₁ h₂, likelihoodDistSwap_apply, likelihoodDist_apply,
    logLikelihoodRatio_apply]

/-- On positive likelihoods, `likelihoodDist L θ₁ θ₂ = 0` if and only if `L θ₁ = L θ₂`. -/
theorem likelihoodDist_eq_zero_iff {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist L θ₁ θ₂ = 0 ↔ L θ₁ = L θ₂ := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, abs_eq_zero, Real.log_eq_zero]
  have hpos : 0 < L θ₁ / L θ₂ := div_pos h₁ h₂
  constructor
  · rintro (h | h | h)
    · exact absurd h hpos.ne'
    · exact (div_eq_one_iff_eq h₂.ne').mp h
    · linarith
  · intro h
    exact Or.inr (Or.inl ((div_eq_one_iff_eq h₂.ne').mpr h))

/-- Antisymmetry of the signed log-likelihood ratio on positive likelihoods. -/
theorem logLikelihoodRatio_neg {L : Θ → ℝ} {θ₁ θ₂ : Θ} (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    logLikelihoodRatio L θ₁ θ₂ = -logLikelihoodRatio L θ₂ θ₁ := by
  rw [logLikelihoodRatio_apply, logLikelihoodRatio_apply, Real.log_div h₁.ne' h₂.ne',
    Real.log_div h₂.ne' h₁.ne', neg_sub]

/-- Signed additive cocycle identity for `logLikelihoodRatio` on positive likelihoods. -/
theorem logLikelihoodRatio_add {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) (h₃ : 0 < L θ₃) :
    logLikelihoodRatio L θ₁ θ₃ = logLikelihoodRatio L θ₁ θ₂ + logLikelihoodRatio L θ₂ θ₃ := by
  rw [logLikelihoodRatio_apply, logLikelihoodRatio_apply, logLikelihoodRatio_apply,
    Real.log_div h₁.ne' h₃.ne', Real.log_div h₁.ne' h₂.ne', Real.log_div h₂.ne' h₃.ne']
  ring

/-- Additivity of `logLikelihoodRatio` under pointwise products of positive likelihoods. -/
theorem logLikelihoodRatio_mul {L₁ L₂ : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁₁ : 0 < L₁ θ₁) (h₁₂ : 0 < L₁ θ₂) (h₂₁ : 0 < L₂ θ₁) (h₂₂ : 0 < L₂ θ₂) :
    logLikelihoodRatio (fun θ ↦ L₁ θ * L₂ θ) θ₁ θ₂ =
      logLikelihoodRatio L₁ θ₁ θ₂ + logLikelihoodRatio L₂ θ₁ θ₂ := by
  rw [logLikelihoodRatio_apply, logLikelihoodRatio_apply, logLikelihoodRatio_apply,
    Real.log_div (mul_pos h₁₁ h₂₁).ne' (mul_pos h₁₂ h₂₂).ne',
    Real.log_mul h₁₁.ne' h₂₁.ne', Real.log_mul h₁₂.ne' h₂₂.ne',
    Real.log_div h₁₁.ne' h₁₂.ne', Real.log_div h₂₁.ne' h₂₂.ne']
  ring

/-- Triangle inequality for `likelihoodDist` on positive likelihoods. -/
theorem likelihoodDist_triangle {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) (h₃ : 0 < L θ₃) :
    likelihoodDist L θ₁ θ₃ ≤ likelihoodDist L θ₁ θ₂ + likelihoodDist L θ₂ θ₃ := by
  rw [likelihoodDist_apply, likelihoodDist_apply, likelihoodDist_apply,
    logLikelihoodRatio_add h₁ h₂ h₃]
  exact abs_add_le _ _

private lemma abs_sub_add_abs_sub_eq_iff (a b c : ℝ) :
    |a - c| = |a - b| + |b - c| ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · have hac : a ≤ c := hab.trans hbc
    rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hbc)]
    constructor <;> intro _
    · exact Or.inl ⟨hab, hbc⟩
    · ring
  · rcases le_total a c with hac | hca
    · rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hcb)]
      constructor
      · intro h
        have hbc' : b ≤ c := by linarith
        exact Or.inl ⟨hab, hbc'⟩
      · rintro (⟨_, hbc⟩ | ⟨_, hba⟩)
        · linarith
        · linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hcb)]
      constructor
      · intro h
        have hba' : b ≤ a := by linarith
        exact Or.inr ⟨hcb, hba'⟩
      · rintro (⟨_, hbc⟩ | ⟨_, hba⟩)
        · linarith
        · linarith
  · rcases le_total a c with hac | hca
    · rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonpos (sub_nonpos.mpr hbc)]
      constructor
      · intro h
        have hab' : a ≤ b := by linarith
        exact Or.inl ⟨hab', hbc⟩
      · rintro (⟨hab, _⟩ | ⟨hcb, _⟩)
        · linarith
        · linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonpos (sub_nonpos.mpr hbc)]
      constructor
      · intro h
        have hcb' : c ≤ b := by linarith
        exact Or.inr ⟨hcb', hba⟩
      · rintro (⟨hab, _⟩ | ⟨hcb, _⟩)
        · linarith
        · linarith
  · have hca : c ≤ a := hcb.trans hba
    rw [abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hcb)]
    constructor <;> intro _
    · exact Or.inr ⟨hcb, hba⟩
    · ring

/-- Tarantola 1D quality-space exact betweenness characterization: `likelihoodDist` achieves
equality in the triangle inequality if and only if `L θ₂` lies monotonically between `L θ₁` and
`L θ₃`. -/
theorem likelihoodDist_add_iff_between {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) (h₃ : 0 < L θ₃) :
    likelihoodDist L θ₁ θ₃ = likelihoodDist L θ₁ θ₂ + likelihoodDist L θ₂ θ₃ ↔
      (L θ₁ ≤ L θ₂ ∧ L θ₂ ≤ L θ₃) ∨ (L θ₃ ≤ L θ₂ ∧ L θ₂ ≤ L θ₁) := by
  rw [likelihoodDist_apply, likelihoodDist_apply, likelihoodDist_apply,
    logLikelihoodRatio_apply, logLikelihoodRatio_apply, logLikelihoodRatio_apply,
    Real.log_div h₁.ne' h₃.ne', Real.log_div h₁.ne' h₂.ne', Real.log_div h₂.ne' h₃.ne',
    abs_sub_add_abs_sub_eq_iff, Real.log_le_log_iff h₁ h₂, Real.log_le_log_iff h₂ h₃,
    Real.log_le_log_iff h₃ h₂, Real.log_le_log_iff h₂ h₁]

/-- Tarantola 1D quality-space segment additivity along an increasing chain `0 < L θ₁ ≤ L θ₂ ≤
L θ₃`. -/
theorem likelihoodDist_add_of_le {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁ : 0 < L θ₁) (h₁₂ : L θ₁ ≤ L θ₂) (h₂₃ : L θ₂ ≤ L θ₃) :
    likelihoodDist L θ₁ θ₃ = likelihoodDist L θ₁ θ₂ + likelihoodDist L θ₂ θ₃ := by
  have h₂ : 0 < L θ₂ := h₁.trans_le h₁₂
  have h₃ : 0 < L θ₃ := h₂.trans_le h₂₃
  exact (likelihoodDist_add_iff_between h₁ h₂ h₃).mpr (Or.inl ⟨h₁₂, h₂₃⟩)

/-- Pseudometric space structure on `Θ` with distance `likelihoodDist L`, induced by pulling back
the Euclidean metric on `ℝ` along `θ ↦ Real.log (L θ)` for a strictly positive likelihood `L`. -/
@[instance_reducible]
noncomputable def likelihoodPseudoMetricSpace (L : Θ → ℝ)
    (hpos : ∀ θ, 0 < L θ) : PseudoMetricSpace Θ :=
  (PseudoMetricSpace.induced (fun θ ↦ Real.log (L θ)) Real.pseudoMetricSpace).replaceDist
    (likelihoodDist L) <| by
      ext θ₁ θ₂
      change likelihoodDist L θ₁ θ₂ = dist (Real.log (L θ₁)) (Real.log (L θ₂))
      rw [Real.dist_eq, ← Real.log_div (hpos θ₁).ne' (hpos θ₂).ne', likelihoodDist_apply,
        logLikelihoodRatio_apply]

/-- The distance of `likelihoodPseudoMetricSpace L hpos` is definitionally `likelihoodDist L`. -/
theorem likelihoodPseudoMetricSpace_dist (L : Θ → ℝ)
    (hpos : ∀ θ, 0 < L θ) (θ₁ θ₂ : Θ) :
    (likelihoodPseudoMetricSpace L hpos).dist θ₁ θ₂ = likelihoodDist L θ₁ θ₂ :=
  rfl

/-- Metric space structure on `Θ` with distance `likelihoodDist L`, induced by pulling back
`Real.metricSpace` along `θ ↦ Real.log (L θ)` when `L` is strictly positive and injective. -/
@[instance_reducible]
noncomputable def likelihoodMetricSpace (L : Θ → ℝ)
    (hpos : ∀ θ, 0 < L θ) (hinj : Function.Injective L) : MetricSpace Θ :=
  (MetricSpace.induced (fun θ ↦ Real.log (L θ))
    (fun θ₁ θ₂ h ↦ hinj <| by
      simpa [Real.exp_log (hpos θ₁), Real.exp_log (hpos θ₂)] using congrArg Real.exp h)
    Real.metricSpace).replaceDist (likelihoodDist L) <| by
      ext θ₁ θ₂
      change likelihoodDist L θ₁ θ₂ = dist (Real.log (L θ₁)) (Real.log (L θ₂))
      rw [Real.dist_eq, ← Real.log_div (hpos θ₁).ne' (hpos θ₂).ne', likelihoodDist_apply,
        logLikelihoodRatio_apply]

/-- The metric distance of `likelihoodMetricSpace L hpos hinj` is definitionally
`likelihoodDist L`. -/
theorem likelihoodMetricSpace_dist (L : Θ → ℝ)
    (hpos : ∀ θ, 0 < L θ) (hinj : Function.Injective L) (θ₁ θ₂ : Θ) :
    (likelihoodMetricSpace L hpos hinj).dist θ₁ θ₂ = likelihoodDist L θ₁ θ₂ :=
  rfl

/-- Strict order-compatibility with `LikelihoodPrefers`: along a strict preference chain
`0 < L θ₃ < L θ₂ < L θ₁`, each adjacent step distance is strictly smaller than the total
distance. -/
theorem likelihoodDist_lt_of_likelihoodPrefers {L : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₃ : 0 < L θ₃) (h₁₂ : LikelihoodPrefers L θ₁ θ₂) (h₂₃ : LikelihoodPrefers L θ₂ θ₃) :
    likelihoodDist L θ₁ θ₂ < likelihoodDist L θ₁ θ₃ ∧
      likelihoodDist L θ₂ θ₃ < likelihoodDist L θ₁ θ₃ := by
  rw [likelihoodPrefers_iff] at h₁₂ h₂₃
  have h₂ : 0 < L θ₂ := h₃.trans h₂₃
  have h₁ : 0 < L θ₁ := h₂.trans h₁₂
  have hadd : likelihoodDist L θ₁ θ₃ = likelihoodDist L θ₁ θ₂ + likelihoodDist L θ₂ θ₃ :=
    (likelihoodDist_add_iff_between h₁ h₂ h₃).mpr (Or.inr ⟨h₂₃.le, h₁₂.le⟩)
  have hd₁₂ : 0 < likelihoodDist L θ₁ θ₂ := by
    rw [likelihoodDist_apply, logLikelihoodRatio_apply, abs_pos]
    exact (Real.log_pos ((one_lt_div h₂).mpr h₁₂)).ne'
  have hd₂₃ : 0 < likelihoodDist L θ₂ θ₃ := by
    rw [likelihoodDist_apply, logLikelihoodRatio_apply, abs_pos]
    exact (Real.log_pos ((one_lt_div h₃).mpr h₂₃)).ne'
  constructor <;> linarith

/-- Positive scalar rescaling of the likelihood leaves `likelihoodDist` invariant. -/
theorem likelihoodDist_const_mul {L : Θ → ℝ} {c : ℝ} (hc : 0 < c) {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist (fun θ ↦ c * L θ) θ₁ θ₂ = likelihoodDist L θ₁ θ₂ := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, likelihoodDist_apply,
    logLikelihoodRatio_apply, Real.log_div (mul_pos hc h₁).ne' (mul_pos hc h₂).ne',
    Real.log_mul hc.ne' h₁.ne', Real.log_mul hc.ne' h₂.ne', Real.log_div h₁.ne' h₂.ne']
  ring_nf

/-- Base-`b` likelihood distance `|Real.logb b (L θ₁ / L θ₂)|` exhibiting the arbitrary logarithm
base / scale degree of freedom. -/
noncomputable def likelihoodDistBase (b : ℝ) (L : Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  |Real.logb b (L θ₁ / L θ₂)|

open Real in
/-- Function-level unfolding of `likelihoodDistBase`. -/
theorem likelihoodDistBase_def (b : ℝ) (L : Θ → ℝ) :
    likelihoodDistBase b L = fun θ₁ θ₂ ↦ |logb b (L θ₁ / L θ₂)| :=
  rfl

open Real in
/-- Pointwise evaluation formula `likelihoodDistBase b L θ₁ θ₂ = |logb b (L θ₁ / L θ₂)|`. -/
theorem likelihoodDistBase_apply (b : ℝ) (L : Θ → ℝ) (θ₁ θ₂ : Θ) :
    likelihoodDistBase b L θ₁ θ₂ = |logb b (L θ₁ / L θ₂)| :=
  rfl

open Real in
/-- Change-of-base scaling identity relating `likelihoodDistBase b` to the natural-log distance
`likelihoodDist` via division by `|log b|` for `0 < b`, `b ≠ 1`, and positive likelihoods. -/
theorem likelihoodDistBase_eq_div {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDistBase b L θ₁ θ₂ = likelihoodDist L θ₁ θ₂ / |log b| := by
  have hlog : log b ≠ 0 := log_ne_zero_of_pos_of_ne_one hb hb1
  have habs : |log b| ≠ 0 := abs_ne_zero.mpr hlog
  rw [eq_div_iff habs, likelihoodDistBase_apply, logb, likelihoodDist_apply,
    logLikelihoodRatio_apply, log_div h₁.ne' h₂.ne', ← abs_mul, div_mul_cancel₀ _ hlog]

/-- Minimum likelihood distance from a model subset `S : Set Θ` to a saturated reference
parameter `θSat : Θ`, defined as `sInf ((fun θ ↦ likelihoodDist L θ θSat) '' S)`. -/
noncomputable def saturatedModelDist (L : Θ → ℝ) (θSat : Θ) (S : Set Θ) : ℝ :=
  sInf ((fun θ ↦ likelihoodDist L θ θSat) '' S)

/-- Function-level unfolding of `saturatedModelDist`. -/
theorem saturatedModelDist_def (L : Θ → ℝ) (θSat : Θ) :
    saturatedModelDist L θSat = fun S ↦ sInf ((fun θ ↦ likelihoodDist L θ θSat) '' S) :=
  rfl

/-- Pointwise evaluation of `saturatedModelDist`. -/
theorem saturatedModelDist_apply (L : Θ → ℝ) (θSat : Θ) (S : Set Θ) :
    saturatedModelDist L θSat S = sInf ((fun θ ↦ likelihoodDist L θ θSat) '' S) :=
  rfl

/-- Nonnegativity `0 ≤ saturatedModelDist L θSat S` on a nonempty model subset `S` with positive
likelihoods. -/
theorem saturatedModelDist_nonneg {L : Θ → ℝ} {θSat : Θ} {S : Set Θ}
    (hSat : 0 < L θSat) (hS : S.Nonempty) (hpos : ∀ θ ∈ S, 0 < L θ) :
    0 ≤ saturatedModelDist L θSat S := by
  rw [saturatedModelDist_apply]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact likelihoodDist_nonneg (hpos θ hθ) hSat

/-- Every member `θ ∈ S` bounds `saturatedModelDist L θSat S` from above by
`likelihoodDist L θ θSat` when `0 < L θSat` and `L` is positive on `S`. -/
theorem saturatedModelDist_le_of_mem {L : Θ → ℝ} {θSat : Θ} {S : Set Θ} {θ : Θ}
    (hSat : 0 < L θSat) (hpos : ∀ x ∈ S, 0 < L x) (hθ : θ ∈ S) :
    saturatedModelDist L θSat S ≤ likelihoodDist L θ θSat := by
  rw [saturatedModelDist_apply]
  have hbdd : BddBelow ((fun x ↦ likelihoodDist L x θSat) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact likelihoodDist_nonneg (hpos x hx) hSat
  exact csInf_le hbdd (Set.mem_image_of_mem _ hθ)

/-- Greatest-lower-bound characterization of `saturatedModelDist` on any nonempty model subset
`S.Nonempty` with positive likelihoods. -/
theorem le_saturatedModelDist_iff {L : Θ → ℝ} {θSat : Θ} {S : Set Θ}
    (hSat : 0 < L θSat) (hS : S.Nonempty) (hpos : ∀ θ ∈ S, 0 < L θ) (c : ℝ) :
    c ≤ saturatedModelDist L θSat S ↔ ∀ θ ∈ S, c ≤ likelihoodDist L θ θSat := by
  rw [saturatedModelDist_apply, le_csInf_iff
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact likelihoodDist_nonneg (hpos x hx) hSat⟩ (hS.image _)]
  exact Set.forall_mem_image

/-- If `L` is positive on `S` and `θSat ∈ S`, then `saturatedModelDist L θSat S = 0`. -/
theorem saturatedModelDist_eq_zero_of_mem {L : Θ → ℝ} {θSat : Θ} {S : Set Θ}
    (hpos : ∀ θ ∈ S, 0 < L θ) (hmem : θSat ∈ S) :
    saturatedModelDist L θSat S = 0 := by
  have hSat : 0 < L θSat := hpos θSat hmem
  apply le_antisymm _ (saturatedModelDist_nonneg hSat ⟨θSat, hmem⟩ hpos)
  exact (saturatedModelDist_le_of_mem hSat hpos hmem).trans_eq (likelihoodDist_self hSat)

/-- If `L` is positive on `S` and `S` contains a parameter `θ` achieving the same positive
likelihood as `θSat`, then `saturatedModelDist L θSat S = 0`. -/
theorem saturatedModelDist_eq_zero_of_exists_eq {L : Θ → ℝ} {θSat : Θ} {S : Set Θ}
    (hSat : 0 < L θSat) (hpos : ∀ θ ∈ S, 0 < L θ) (hex : ∃ θ ∈ S, L θ = L θSat) :
    saturatedModelDist L θSat S = 0 := by
  obtain ⟨θ, hθS, hL⟩ := hex
  apply le_antisymm _ (saturatedModelDist_nonneg hSat ⟨θ, hθS⟩ hpos)
  exact (saturatedModelDist_le_of_mem hSat hpos hθS).trans_eq
    ((likelihoodDist_eq_zero_iff (hpos θ hθS) hSat).mpr hL)

end LikelihoodDistance

/-! ### 3. Tropical Bayes and Maslov negative-log-likelihood cost calculus -/

section TropicalBayes

variable {Θ : Type*}

/-- Normalized possibilistic (Tropical Bayes) posterior likelihood: the pointwise product of
`lik` and `prior` divided by its global supremum over `Θ`. -/
noncomputable def possBayesPosterior (prior lik : Θ → ℝ) (θ : Θ) : ℝ :=
  (lik θ * prior θ) / sSup (Set.range fun θ' ↦ lik θ' * prior θ')

/-- Function-level unfolding of `possBayesPosterior`. -/
theorem possBayesPosterior_def (prior lik : Θ → ℝ) :
    possBayesPosterior prior lik =
      fun θ ↦ (lik θ * prior θ) / sSup (Set.range fun θ' ↦ lik θ' * prior θ') :=
  rfl

/-- Pointwise evaluation formula for `possBayesPosterior`. -/
theorem possBayesPosterior_apply (prior lik : Θ → ℝ) (θ : Θ) :
    possBayesPosterior prior lik θ =
      (lik θ * prior θ) / sSup (Set.range fun θ' ↦ lik θ' * prior θ') :=
  rfl

/-- For any bounded nonnegative likelihood `lik` and prior `prior` with `∃ θ, 0 < lik θ *
prior θ`, `possBayesPosterior prior lik` is a normalized real possibility distribution. -/
theorem isRealPossibilityDist_possBayesPosterior {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    (hpos : ∃ θ, 0 < lik θ * prior θ) :
    IsRealPossibilityDist (possBayesPosterior prior lik) := by
  obtain ⟨θ₀, hθ₀⟩ := hpos
  set Z : ℝ := sSup (Set.range fun θ' ↦ lik θ' * prior θ')
  have hZ : 0 < Z := hθ₀.trans_le (le_csSup hbdd ⟨θ₀, rfl⟩)
  have hnonneg : ∀ θ, 0 ≤ possBayesPosterior prior lik θ := fun θ ↦ by
    rw [possBayesPosterior_apply]
    exact div_nonneg (mul_nonneg (hlik θ) (hprior θ)) hZ.le
  have hbddPost : BddAbove (Set.range (possBayesPosterior prior lik)) := by
    refine ⟨1, ?_⟩
    rintro y ⟨θ, rfl⟩
    rw [possBayesPosterior_apply]
    exact (div_le_one hZ).mpr (le_csSup hbdd ⟨θ, rfl⟩)
  rw [isRealPossibilityDist_iff]
  refine ⟨hnonneg, hbddPost, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
    rintro y ⟨θ, rfl⟩
    rw [possBayesPosterior_apply]
    exact (div_le_one hZ).mpr (le_csSup hbdd ⟨θ, rfl⟩)
  · have hZle : Z ≤ sSup (Set.range (possBayesPosterior prior lik)) * Z := by
      refine csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ ?_
      rintro y ⟨θ, rfl⟩
      exact (div_le_iff₀ hZ).mp (le_csSup hbddPost ⟨θ, rfl⟩)
    have h1 : 1 * Z ≤ sSup (Set.range (possBayesPosterior prior lik)) * Z := by
      simpa [one_mul] using hZle
    exact le_of_mul_le_mul_right h1 hZ

/-- Positive posterior points preserve the likelihood distance of the unnormalized product
`lik * prior`. -/
theorem likelihoodDist_possBayesPosterior {prior lik : Θ → ℝ}
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    {θ₁ θ₂ : Θ} (h₁ : 0 < lik θ₁ * prior θ₁) (h₂ : 0 < lik θ₂ * prior θ₂) :
    likelihoodDist (possBayesPosterior prior lik) θ₁ θ₂ =
      likelihoodDist (fun θ ↦ lik θ * prior θ) θ₁ θ₂ := by
  set Z : ℝ := sSup (Set.range fun θ' ↦ lik θ' * prior θ')
  have hZ : 0 < Z := h₁.trans_le (le_csSup hbdd ⟨θ₁, rfl⟩)
  have hfun : possBayesPosterior prior lik = fun θ ↦ Z⁻¹ * (lik θ * prior θ) := by
    ext θ
    rw [possBayesPosterior_apply, div_eq_inv_mul]
  rw [hfun]
  exact likelihoodDist_const_mul (inv_pos.mpr hZ) h₁ h₂

/-- Under a flat prior `fun _ ↦ 1`, normalizing `lik` into `possBayesPosterior` preserves
`likelihoodDist` on positive likelihoods. -/
theorem likelihoodDist_possBayesPosterior_flat {lik : Θ → ℝ}
    (hbdd : BddAbove (Set.range lik)) {θ₁ θ₂ : Θ} (h₁ : 0 < lik θ₁) (h₂ : 0 < lik θ₂) :
    likelihoodDist (possBayesPosterior (fun _ ↦ 1) lik) θ₁ θ₂ = likelihoodDist lik θ₁ θ₂ := by
  have hbdd1 : BddAbove (Set.range fun θ ↦ lik θ * 1) := by simpa using hbdd
  have h1 : 0 < lik θ₁ * 1 := by simpa using h₁
  have h2 : 0 < lik θ₂ * 1 := by simpa using h₂
  simpa using likelihoodDist_possBayesPosterior hbdd1 h1 h2

private lemma possSetReal_div_pos {g : Θ → ℝ} (hg0 : ∀ θ, 0 ≤ g θ)
    (hbdd : BddAbove (Set.range g)) {Z : ℝ} (hZ : 0 < Z) (A : Set Θ) :
    possSetReal (fun θ ↦ g θ / Z) A = possSetReal g A / Z := by
  have hgdiv0 : ∀ θ, 0 ≤ g θ / Z := fun θ ↦ div_nonneg (hg0 θ) hZ.le
  have hbddDiv : BddAbove (Set.range fun θ ↦ g θ / Z) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M / Z, ?_⟩
    rintro y ⟨θ, rfl⟩
    exact div_le_div_of_nonneg_right (hM ⟨θ, rfl⟩) hZ.le
  apply le_antisymm
  · rw [possSetReal_le_iff hbddDiv (div_nonneg (possSetReal_nonneg hg0 hbdd A) hZ.le)]
    intro θ hθ
    exact div_le_div_of_nonneg_right (le_possSetReal hbdd hθ) hZ.le
  · rw [div_le_iff₀ hZ,
      possSetReal_le_iff hbdd (mul_nonneg (possSetReal_nonneg hgdiv0 hbddDiv A) hZ.le)]
    intro θ hθ
    have hle : g θ / Z ≤ possSetReal (fun t ↦ g t / Z) A := le_possSetReal hbddDiv hθ
    exact (div_le_iff₀ hZ).mp hle

/-- Commutation of possibilistic profiling and Bayesian normalization: profiling
`possBayesPosterior prior lik` along `T : Θ → Ψ` equals normalizing the profiled unnormalized
posterior `possPushforwardReal T (fun θ ↦ lik θ * prior θ)` by its global supremum. -/
theorem possBayesPosterior_profile {Ψ : Type*} (T : Θ → Ψ) {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    (hpos : ∃ θ, 0 < lik θ * prior θ) :
    possPushforwardReal T (possBayesPosterior prior lik) =
      fun ψ ↦ possPushforwardReal T (fun θ ↦ lik θ * prior θ) ψ /
        sSup (Set.range (possPushforwardReal T (fun θ ↦ lik θ * prior θ))) := by
  obtain ⟨θ₀, hθ₀⟩ := hpos
  let f : Θ → ℝ := fun θ ↦ lik θ * prior θ
  have hf0 : ∀ θ, 0 ≤ f θ := fun θ ↦ mul_nonneg (hlik θ) (hprior θ)
  have hZ : 0 < sSup (Set.range f) := hθ₀.trans_le (le_csSup hbdd ⟨θ₀, rfl⟩)
  ext ψ
  rw [sSup_range_possPushforwardReal T hf0 hbdd, possPushforwardReal_def, possPushforwardReal_def,
    possBayesPosterior_def]
  exact possSetReal_div_pos hf0 hbdd hZ (T ⁻¹' {ψ})

/-- Profiling `possBayesPosterior prior lik` along any map `T : Θ → Ψ` yields a normalized real
possibility distribution. -/
theorem isRealPossibilityDist_possPushforwardReal_possBayesPosterior {Ψ : Type*} (T : Θ → Ψ)
    {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    (hpos : ∃ θ, 0 < lik θ * prior θ) :
    IsRealPossibilityDist (possPushforwardReal T (possBayesPosterior prior lik)) :=
  (isRealPossibilityDist_possBayesPosterior hprior hlik hbdd hpos).possPushforwardReal T

/-- Extended-cost Tropical Bayes posterior on `WithTop ℝ`, subtracting the global minimum total
cost `sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ')` while keeping `⊤` at `⊤`. -/
noncomputable def tropicalBayesCost (priorCost likCost : Θ → WithTop ℝ) (θ : Θ) : WithTop ℝ :=
  match likCost θ + priorCost θ, sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') with
  | (c : ℝ), (z : ℝ) => ((c - z : ℝ) : WithTop ℝ)
  | _, _ => ⊤

/-- Function-level unfolding of `tropicalBayesCost`. -/
theorem tropicalBayesCost_def (priorCost likCost : Θ → WithTop ℝ) :
    tropicalBayesCost priorCost likCost =
      fun θ ↦ match likCost θ + priorCost θ,
        sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') with
        | (c : ℝ), (z : ℝ) => ((c - z : ℝ) : WithTop ℝ)
        | _, _ => ⊤ :=
  rfl

/-- Pointwise evaluation formula for `tropicalBayesCost`. -/
theorem tropicalBayesCost_apply (priorCost likCost : Θ → WithTop ℝ) (θ : Θ) :
    tropicalBayesCost priorCost likCost θ =
      match likCost θ + priorCost θ, sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') with
      | (c : ℝ), (z : ℝ) => ((c - z : ℝ) : WithTop ℝ)
      | _, _ => ⊤ :=
  rfl

/-- Real-valued Tropical Bayes posterior cost
`(likCost θ + priorCost θ) - sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ')`. -/
noncomputable def tropicalBayesCostReal (priorCost likCost : Θ → ℝ) (θ : Θ) : ℝ :=
  (likCost θ + priorCost θ) - sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ')

/-- Function-level unfolding of `tropicalBayesCostReal`. -/
theorem tropicalBayesCostReal_def (priorCost likCost : Θ → ℝ) :
    tropicalBayesCostReal priorCost likCost =
      fun θ ↦ (likCost θ + priorCost θ) - sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') :=
  rfl

/-- Pointwise evaluation formula for `tropicalBayesCostReal`. -/
theorem tropicalBayesCostReal_apply (priorCost likCost : Θ → ℝ) (θ : Θ) :
    tropicalBayesCostReal priorCost likCost θ =
      (likCost θ + priorCost θ) - sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') :=
  rfl

/-- Every value of `tropicalBayesCostReal` is nonnegative when the total cost is bounded below. -/
theorem tropicalBayesCostReal_nonneg {priorCost likCost : Θ → ℝ}
    (hbdd : BddBelow (Set.range fun θ' ↦ likCost θ' + priorCost θ')) (θ : Θ) :
    0 ≤ tropicalBayesCostReal priorCost likCost θ := by
  rw [tropicalBayesCostReal_apply]
  exact sub_nonneg.mpr (csInf_le hbdd ⟨θ, rfl⟩)

/-- Under `[Nonempty Θ]` and boundedness below, the normalized tropical posterior cost
`tropicalBayesCostReal` has global infimum `0`. -/
theorem sInf_range_tropicalBayesCostReal_eq_zero [Nonempty Θ] {priorCost likCost : Θ → ℝ}
    (hbdd : BddBelow (Set.range fun θ' ↦ likCost θ' + priorCost θ')) :
    sInf (Set.range (tropicalBayesCostReal priorCost likCost)) = 0 := by
  set z : ℝ := sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ')
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  apply le_antisymm
  · rw [← sub_self z]
    refine le_sub_iff_add_le.mpr ?_
    refine le_csInf ⟨_, ⟨θ₀, rfl⟩⟩ ?_
    rintro y ⟨θ, rfl⟩
    have hle : sInf (Set.range (tropicalBayesCostReal priorCost likCost)) ≤
        tropicalBayesCostReal priorCost likCost θ := by
      refine csInf_le ⟨0, ?_⟩ ⟨θ, rfl⟩
      rintro w ⟨x, rfl⟩
      exact tropicalBayesCostReal_nonneg hbdd x
    rw [tropicalBayesCostReal_apply] at hle
    linarith
  · refine Real.sInf_nonneg ?_
    rintro y ⟨θ, rfl⟩
    exact tropicalBayesCostReal_nonneg hbdd θ

/-- Real-valued infimal-cost profile `sInf (c '' (T ⁻¹' {ψ}))` induced by `T : Θ → Ψ`. -/
noncomputable def infCostProfileReal {Ψ : Type*} (T : Θ → Ψ) (c : Θ → ℝ) (ψ : Ψ) : ℝ :=
  sInf (c '' (T ⁻¹' {ψ}))

/-- Function-level unfolding of `infCostProfileReal`. -/
theorem infCostProfileReal_def {Ψ : Type*} (T : Θ → Ψ) (c : Θ → ℝ) :
    infCostProfileReal T c = fun ψ ↦ sInf (c '' (T ⁻¹' {ψ})) :=
  rfl

/-- Pointwise evaluation formula for `infCostProfileReal`. -/
theorem infCostProfileReal_apply {Ψ : Type*} (T : Θ → Ψ) (c : Θ → ℝ) (ψ : Ψ) :
    infCostProfileReal T c ψ = sInf (c '' (T ⁻¹' {ψ})) :=
  rfl

private lemma coe_sInf_image_eq_sInf_coe {S : Set Θ} (hS : S.Nonempty)
    {f : Θ → ℝ} (hbdd : BddBelow (f '' S)) :
    ((sInf (f '' S) : ℝ) : WithTop ℝ) = sInf ((fun θ ↦ (f θ : WithTop ℝ)) '' S) := by
  obtain ⟨θ₀, hθ₀⟩ := hS
  have hbddTop : BddBelow ((fun θ ↦ (f θ : WithTop ℝ)) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨(m : WithTop ℝ), ?_⟩
    rintro y ⟨θ, hθ, rfl⟩
    exact WithTop.coe_le_coe.mpr (hm (Set.mem_image_of_mem f hθ))
  have hglb := WithTop.isGLB_sInf' hbddTop
  apply le_antisymm
  · rw [isGLB_iff_le_iff.mp hglb, mem_lowerBounds]
    rintro y ⟨θ, hθ, rfl⟩
    exact WithTop.coe_le_coe.mpr (csInf_le hbdd (Set.mem_image_of_mem f hθ))
  · cases hs : sInf ((fun θ ↦ (f θ : WithTop ℝ)) '' S) with
    | top =>
      exact absurd (hs ▸ hglb.1 (Set.mem_image_of_mem _ hθ₀))
        (not_le_of_gt (WithTop.coe_lt_top _))
    | coe r =>
      refine WithTop.coe_le_coe.mpr (le_csInf ⟨f θ₀, Set.mem_image_of_mem f hθ₀⟩ ?_)
      rintro y ⟨θ, hθ, rfl⟩
      exact WithTop.coe_le_coe.mp (hs ▸ hglb.1 (Set.mem_image_of_mem _ hθ))

/-- Every value of `tropicalBayesCost` is nonnegative in `WithTop ℝ` when the total cost is
bounded below. -/
theorem tropicalBayesCost_nonneg {priorCost likCost : Θ → WithTop ℝ}
    (hbdd : BddBelow (Set.range fun θ' ↦ likCost θ' + priorCost θ')) (θ : Θ) :
    0 ≤ tropicalBayesCost priorCost likCost θ := by
  rw [tropicalBayesCost_apply]
  have hglb := WithTop.isGLB_sInf' hbdd
  cases hc : likCost θ + priorCost θ with
  | top => simp
  | coe c =>
    cases hz : sInf (Set.range fun θ' ↦ likCost θ' + priorCost θ') with
    | top => simp
    | coe z =>
      have hle : (z : WithTop ℝ) ≤ (c : WithTop ℝ) := by
        rw [← hz, ← hc]
        exact hglb.1 ⟨θ, rfl⟩
      rw [← WithTop.coe_zero, WithTop.coe_le_coe]
      exact sub_nonneg.mpr (WithTop.coe_le_coe.mp hle)

/-- Extended Maslov Tropical Bayes duality for general nonnegative `prior` and `lik` (including
zero-likelihood parameters): `maslovCostVal (possBayesPosterior prior lik θ)` equals
`tropicalBayesCost` of the Maslov prior and likelihood costs. -/
theorem maslovCostVal_possBayesPosterior {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    (hpos : ∃ θ, 0 < lik θ * prior θ) (θ : Θ) :
    maslovCostVal (possBayesPosterior prior lik θ) =
      tropicalBayesCost (fun t ↦ maslovCostVal (prior t)) (fun t ↦ maslovCostVal (lik t)) θ := by
  obtain ⟨θ₀, hθ₀⟩ := hpos
  let f : Θ → ℝ := fun t ↦ lik t * prior t
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ mul_nonneg (hlik t) (hprior t)
  set Z : ℝ := sSup (Set.range f)
  have hZ : 0 < Z := hθ₀.trans_le (le_csSup hbdd ⟨θ₀, rfl⟩)
  have hinf : sInf (Set.range fun t ↦ maslovCostVal (lik t) + maslovCostVal (prior t)) =
      ((-Real.log Z : ℝ) : WithTop ℝ) := by
    have hfun : (fun t ↦ maslovCostVal (lik t) + maslovCostVal (prior t)) =
        fun t ↦ maslovCostVal (f t) := funext fun t ↦ (maslovCostVal_mul (hlik t) (hprior t)).symm
    rw [hfun, ← maslovSetCost_univ, ← maslovCostVal_possSetReal hf0 hbdd, possSetReal_univ,
      maslovCostVal_of_pos hZ]
  rw [tropicalBayesCost_apply, hinf, ← maslovCostVal_mul (hlik θ) (hprior θ),
    possBayesPosterior_apply]
  rcases (hf0 θ).eq_or_lt with hfzero | hfpos
  · have hfzero' : lik θ * prior θ = 0 := hfzero.symm
    rw [hfzero', zero_div, maslovCostVal_zero]
  · have hdivpos : 0 < f θ / Z := div_pos hfpos hZ
    rw [maslovCostVal_of_pos hdivpos, maslovCostVal_of_pos hfpos, WithTop.coe_inj,
      Real.log_div hfpos.ne' hZ.ne']
    ring

/-- Real-valued Tropical Bayes duality on positive models: `negLogCost` transforms
`possBayesPosterior prior lik` into `tropicalBayesCostReal (negLogCost prior) (negLogCost lik)`. -/
theorem negLogCost_possBayesPosterior [Nonempty Θ] {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 < prior θ) (hlik : ∀ θ, 0 < lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ)) (θ : Θ) :
    negLogCost (possBayesPosterior prior lik) θ =
      tropicalBayesCostReal (negLogCost prior) (negLogCost lik) θ := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hpos₀ : 0 < lik θ₀ * prior θ₀ := mul_pos (hlik θ₀) (hprior θ₀)
  have hm := maslovCostVal_possBayesPosterior (fun t ↦ (hprior t).le) (fun t ↦ (hlik t).le)
    hbdd ⟨θ₀, hpos₀⟩ θ
  have hpost : 0 < possBayesPosterior prior lik θ := by
    rw [possBayesPosterior_apply]
    exact div_pos (mul_pos (hlik θ) (hprior θ)) (hpos₀.trans_le (le_csSup hbdd ⟨θ₀, rfl⟩))
  rw [maslovCostVal_eq_negLogCost_of_pos hpost] at hm
  have hbddCost : BddBelow (Set.range fun t ↦ negLogCost lik t + negLogCost prior t) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-Real.log M, ?_⟩
    rintro y ⟨t, rfl⟩
    dsimp only
    rw [negLogCost_apply, negLogCost_apply, ← neg_add, ← Real.log_mul (hlik t).ne' (hprior t).ne']
    exact neg_le_neg (Real.log_le_log (mul_pos (hlik t) (hprior t)) (hM ⟨t, rfl⟩))
  have hcoe : ((sInf (Set.range fun t ↦ negLogCost lik t + negLogCost prior t) : ℝ) : WithTop ℝ) =
      sInf (Set.range fun t ↦ maslovCostVal (lik t) + maslovCostVal (prior t)) := by
    have h1 : (Set.range fun t ↦ negLogCost lik t + negLogCost prior t) =
        (fun t ↦ negLogCost lik t + negLogCost prior t) '' Set.univ := (Set.image_univ).symm
    have h2 : (Set.range fun t ↦ maslovCostVal (lik t) + maslovCostVal (prior t)) =
        (fun t ↦ ((negLogCost lik t + negLogCost prior t : ℝ) : WithTop ℝ)) '' Set.univ := by
      rw [Set.image_univ]
      congr 1
      ext t
      rw [maslovCostVal_eq_negLogCost_of_pos (hlik t),
        maslovCostVal_eq_negLogCost_of_pos (hprior t), ← WithTop.coe_add]
    rw [h1, h2]
    exact coe_sInf_image_eq_sInf_coe Set.univ_nonempty (by simpa [Set.image_univ] using hbddCost)
  rw [tropicalBayesCost_apply, maslovCostVal_eq_negLogCost_of_pos (hlik θ),
    maslovCostVal_eq_negLogCost_of_pos (hprior θ), ← WithTop.coe_add, ← hcoe] at hm
  exact WithTop.coe_inj.mp hm

/-- Profiled Tropical Bayes duality on positive models: for every `ψ ∈ Set.range T`,
`negLogCost (possPushforwardReal T L) ψ` equals the infimal-cost profile
`infCostProfileReal T (negLogCost L) ψ`. -/
theorem negLogCost_possPushforwardReal {Ψ : Type*} (T : Θ → Ψ) {L : Θ → ℝ}
    (hL : ∀ θ, 0 < L θ) (hbdd : BddAbove (Set.range L))
    {ψ : Ψ} (hmem : ψ ∈ Set.range T) :
    negLogCost (possPushforwardReal T L) ψ = infCostProfileReal T (negLogCost L) ψ := by
  obtain ⟨θ₀, rfl⟩ := hmem
  have hposPush : 0 < possPushforwardReal T L (T θ₀) := by
    rw [possPushforwardReal_def]
    exact (hL θ₀).trans_le (le_possSetReal hbdd rfl)
  have hm := maslovCostVal_possPushforwardReal T (fun θ ↦ (hL θ).le) hbdd (T θ₀)
  rw [maslovCostVal_eq_negLogCost_of_pos hposPush, infCostPushforward_apply] at hm
  have hbddCost : BddBelow (negLogCost L '' (T ⁻¹' {T θ₀})) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-Real.log M, ?_⟩
    rintro y ⟨θ, -, rfl⟩
    rw [negLogCost_apply]
    exact neg_le_neg (Real.log_le_log (hL θ) (hM ⟨θ, rfl⟩))
  have hfun : (fun θ ↦ maslovCostVal (L θ)) '' {x | T x = T θ₀} =
      (fun θ ↦ (negLogCost L θ : WithTop ℝ)) '' (T ⁻¹' {T θ₀}) := by
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ, hθ, (maslovCostVal_eq_negLogCost_of_pos (hL θ)).symm⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ, hθ, maslovCostVal_eq_negLogCost_of_pos (hL θ)⟩
  rw [hfun, ← coe_sInf_image_eq_sInf_coe ⟨θ₀, rfl⟩ hbddCost, ← infCostProfileReal_apply] at hm
  exact WithTop.coe_inj.mp hm

/-- Extended Maslov-cost duality for profiled Bayesian posteriors across all `ψ : Ψ` (including
empty fibers and zero-likelihood regions). -/
theorem maslovCostVal_possPushforwardReal_possBayesPosterior {Ψ : Type*} (T : Θ → Ψ)
    {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ))
    (hpos : ∃ θ, 0 < lik θ * prior θ) (ψ : Ψ) :
    maslovCostVal (possPushforwardReal T (possBayesPosterior prior lik) ψ) =
      infCostPushforward T (fun θ ↦
        tropicalBayesCost (fun t ↦ maslovCostVal (prior t)) (fun t ↦ maslovCostVal (lik t)) θ)
        ψ := by
  have hpost := isRealPossibilityDist_possBayesPosterior hprior hlik hbdd hpos
  rw [maslovCostVal_possPushforwardReal T hpost.nonneg hpost.bddAbove ψ]
  congr 1
  ext θ
  exact maslovCostVal_possBayesPosterior hprior hlik hbdd hpos θ

/-- On positive likelihoods, `likelihoodDist L θ₁ θ₂` equals the absolute difference of negative
log-likelihood costs `|negLogCost L θ₁ - negLogCost L θ₂|`. -/
theorem likelihoodDist_eq_abs_negLogCost_sub {L : Θ → ℝ} {θ₁ θ₂ : Θ}
    (h₁ : 0 < L θ₁) (h₂ : 0 < L θ₂) :
    likelihoodDist L θ₁ θ₂ = |negLogCost L θ₁ - negLogCost L θ₂| := by
  rw [likelihoodDist_apply, logLikelihoodRatio_apply, Real.log_div h₁.ne' h₂.ne',
    negLogCost_apply, negLogCost_apply, abs_sub_comm]
  congr 1
  ring

/-- On positive models, the likelihood distance of `possBayesPosterior prior lik` coincides with
the absolute difference of `tropicalBayesCostReal` posterior costs. -/
theorem likelihoodDist_possBayesPosterior_eq_abs_tropicalBayesCostReal_sub [Nonempty Θ]
    {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ) (hlik : ∀ θ, 0 < lik θ)
    (hbdd : BddAbove (Set.range fun θ ↦ lik θ * prior θ)) (θ₁ θ₂ : Θ) :
    likelihoodDist (possBayesPosterior prior lik) θ₁ θ₂ =
      |tropicalBayesCostReal (negLogCost prior) (negLogCost lik) θ₁ -
        tropicalBayesCostReal (negLogCost prior) (negLogCost lik) θ₂| := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hZ : 0 < sSup (Set.range fun θ ↦ lik θ * prior θ) :=
    (mul_pos (hlik θ₀) (hprior θ₀)).trans_le (le_csSup hbdd ⟨θ₀, rfl⟩)
  have h₁ : 0 < possBayesPosterior prior lik θ₁ := by
    rw [possBayesPosterior_apply]
    exact div_pos (mul_pos (hlik θ₁) (hprior θ₁)) hZ
  have h₂ : 0 < possBayesPosterior prior lik θ₂ := by
    rw [possBayesPosterior_apply]
    exact div_pos (mul_pos (hlik θ₂) (hprior θ₂)) hZ
  rw [likelihoodDist_eq_abs_negLogCost_sub h₁ h₂,
    negLogCost_possBayesPosterior hprior hlik hbdd θ₁,
    negLogCost_possBayesPosterior hprior hlik hbdd θ₂]

/-- Semifield isomorphism bridge in `(max, +)` tropical algebra (`MaxTropical (WithBot ℝ)`):
`nnrealMulEquivMaxTropical` turns Bayesian posterior normalization `(lik * prior) / Z` into
tropical multiplication (log addition) and tropical division (log subtraction). -/
theorem nnrealMulEquivMaxTropical_possBayesPosterior {prior lik : Θ → ℝ≥0}
    (hbdd : BddAbove (Set.range fun θ ↦ (lik θ : ℝ) * (prior θ : ℝ)))
    (hpos : ∃ θ, 0 < (lik θ : ℝ) * (prior θ : ℝ)) (θ : Θ) :
    let hdist := isRealPossibilityDist_possBayesPosterior
      (fun t ↦ (prior t).2) (fun t ↦ (lik t).2) hbdd hpos
    let p : ℝ≥0 := ⟨possBayesPosterior (fun t ↦ (prior t : ℝ)) (fun t ↦ (lik t : ℝ)) θ,
      hdist.nonneg θ⟩
    let Z : ℝ≥0 := ⟨sSup (Set.range fun t ↦ (lik t : ℝ) * (prior t : ℝ)), by
      obtain ⟨t₀, ht₀⟩ := hpos
      exact ht₀.le.trans (le_csSup hbdd ⟨t₀, rfl⟩)⟩
    nnrealMulEquivMaxTropical p =
      nnrealMulEquivMaxTropical (lik θ) * nnrealMulEquivMaxTropical (prior θ) /
        nnrealMulEquivMaxTropical Z := by
  intro hdist p Z
  have hp : p = (lik θ * prior θ) * Z⁻¹ := by
    apply NNReal.eq
    change possBayesPosterior (fun t ↦ (prior t : ℝ)) (fun t ↦ (lik t : ℝ)) θ =
      ((lik θ : ℝ) * (prior θ : ℝ)) * (sSup (Set.range fun t ↦ (lik t : ℝ) * (prior t : ℝ)))⁻¹
    rw [possBayesPosterior_apply, div_eq_mul_inv]
  rw [hp, map_mul, map_mul, nnrealMulEquivMaxTropical_apply Z⁻¹, nnrealToMaxTropical_inv,
    ← nnrealMulEquivMaxTropical_apply Z, div_eq_mul_inv]

/-- Semifield isomorphism bridge in `(min, +)` Maslov cost algebra (`MinTropical (WithTop ℝ)`):
`nnrealMulEquivMinTropical` turns Bayesian posterior normalization `(lik * prior) / Z` into
cost addition and cost-minimum subtraction. -/
theorem nnrealMulEquivMinTropical_possBayesPosterior {prior lik : Θ → ℝ≥0}
    (hbdd : BddAbove (Set.range fun θ ↦ (lik θ : ℝ) * (prior θ : ℝ)))
    (hpos : ∃ θ, 0 < (lik θ : ℝ) * (prior θ : ℝ)) (θ : Θ) :
    let hdist := isRealPossibilityDist_possBayesPosterior
      (fun t ↦ (prior t).2) (fun t ↦ (lik t).2) hbdd hpos
    let p : ℝ≥0 := ⟨possBayesPosterior (fun t ↦ (prior t : ℝ)) (fun t ↦ (lik t : ℝ)) θ,
      hdist.nonneg θ⟩
    let Z : ℝ≥0 := ⟨sSup (Set.range fun t ↦ (lik t : ℝ) * (prior t : ℝ)), by
      obtain ⟨t₀, ht₀⟩ := hpos
      exact ht₀.le.trans (le_csSup hbdd ⟨t₀, rfl⟩)⟩
    nnrealMulEquivMinTropical p =
      nnrealMulEquivMinTropical (lik θ) * nnrealMulEquivMinTropical (prior θ) /
        nnrealMulEquivMinTropical Z := by
  intro hdist p Z
  have hp : p = (lik θ * prior θ) * Z⁻¹ := by
    apply NNReal.eq
    change possBayesPosterior (fun t ↦ (prior t : ℝ)) (fun t ↦ (lik t : ℝ)) θ =
      ((lik θ : ℝ) * (prior θ : ℝ)) * (sSup (Set.range fun t ↦ (lik t : ℝ) * (prior t : ℝ)))⁻¹
    rw [possBayesPosterior_apply, div_eq_mul_inv]
  rw [hp, map_mul, map_mul, nnrealMulEquivMinTropical_apply Z⁻¹, nnrealToMinTropical_inv,
    ← nnrealMulEquivMinTropical_apply Z, div_eq_mul_inv]

/-- Two-point possibilistic set union maps under `nnrealMulEquivMaxTropical` to tropical addition
in `MaxTropical (WithBot ℝ)`. -/
theorem possSetReal_pair_nnrealMulEquivMaxTropical {lik : Θ → ℝ≥0}
    (hbdd : BddAbove (Set.range fun θ ↦ (lik θ : ℝ))) (θ₁ θ₂ : Θ) :
    nnrealMulEquivMaxTropical ⟨possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂},
        possSetReal_nonneg (fun θ ↦ (lik θ).2) hbdd _⟩ =
      nnrealMulEquivMaxTropical (lik θ₁) + nnrealMulEquivMaxTropical (lik θ₂) := by
  have heq : (⟨possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂},
      possSetReal_nonneg (fun θ ↦ (lik θ).2) hbdd _⟩ : ℝ≥0) = max (lik θ₁) (lik θ₂) := by
    apply NNReal.eq
    have h0 : ∀ θ, 0 ≤ (lik θ : ℝ) := fun θ ↦ (lik θ).2
    have huni := possSetReal_union h0 hbdd {θ₁} {θ₂}
    change possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂} = ↑(max (lik θ₁) (lik θ₂))
    rw [← Set.singleton_union, huni, possSetReal_singleton, possSetReal_singleton, NNReal.coe_max]
  rw [heq, nnrealMulEquivMaxTropical_apply, nnrealMulEquivMaxTropical_apply,
    nnrealMulEquivMaxTropical_apply, nnrealToMaxTropical_max]

/-- Two-point possibilistic set union maps under `nnrealMulEquivMinTropical` to tropical cost
addition in `MinTropical (WithTop ℝ)`. -/
theorem possSetReal_pair_nnrealMulEquivMinTropical {lik : Θ → ℝ≥0}
    (hbdd : BddAbove (Set.range fun θ ↦ (lik θ : ℝ))) (θ₁ θ₂ : Θ) :
    nnrealMulEquivMinTropical ⟨possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂},
        possSetReal_nonneg (fun θ ↦ (lik θ).2) hbdd _⟩ =
      nnrealMulEquivMinTropical (lik θ₁) + nnrealMulEquivMinTropical (lik θ₂) := by
  have heq : (⟨possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂},
      possSetReal_nonneg (fun θ ↦ (lik θ).2) hbdd _⟩ : ℝ≥0) = max (lik θ₁) (lik θ₂) := by
    apply NNReal.eq
    have h0 : ∀ θ, 0 ≤ (lik θ : ℝ) := fun θ ↦ (lik θ).2
    have huni := possSetReal_union h0 hbdd {θ₁} {θ₂}
    change possSetReal (fun θ ↦ (lik θ : ℝ)) {θ₁, θ₂} = ↑(max (lik θ₁) (lik θ₂))
    rw [← Set.singleton_union, huni, possSetReal_singleton, possSetReal_singleton, NNReal.coe_max]
  rw [heq, nnrealMulEquivMinTropical_apply, nnrealMulEquivMinTropical_apply,
    nnrealMulEquivMinTropical_apply, nnrealToMinTropical_max]

end TropicalBayes

/-! ### 4. Concrete continuous non-vacuity witness: 1D and 2D Gaussian Tropical Bayes -/

section GaussianWitness

/-- Standard normal prior likelihood `θ ↦ exp (-θ ^ 2 / 2)` on `ℝ`. -/
noncomputable def gaussianPrior1D (θ : ℝ) : ℝ :=
  Real.exp (-θ ^ 2 / 2)

/-- Standard normal data likelihood `θ ↦ exp (-(y - θ) ^ 2 / 2)` on `ℝ` for observation `y`. -/
noncomputable def gaussianLik1D (y θ : ℝ) : ℝ :=
  Real.exp (-(y - θ) ^ 2 / 2)

/-- Strict positivity of `gaussianPrior1D`. -/
theorem gaussianPrior1D_pos (θ : ℝ) : 0 < gaussianPrior1D θ :=
  Real.exp_pos _

/-- Strict positivity of `gaussianLik1D`. -/
theorem gaussianLik1D_pos (y θ : ℝ) : 0 < gaussianLik1D y θ :=
  Real.exp_pos _

/-- Exact algebraic factorization of the unnormalized 1D Gaussian posterior product. -/
theorem gaussianLik1D_mul_gaussianPrior1D (y θ : ℝ) :
    gaussianLik1D y θ * gaussianPrior1D θ =
      Real.exp (-y ^ 2 / 4) * Real.exp (-(θ - y / 2) ^ 2) := by
  rw [gaussianLik1D, gaussianPrior1D, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma exp_neg_sq_le_one (x : ℝ) : Real.exp (-x ^ 2) ≤ 1 := by
  rw [← Real.exp_zero, Real.exp_le_exp]
  nlinarith [sq_nonneg x]

/-- Upper boundedness of the unnormalized 1D Gaussian posterior product on `ℝ`. -/
theorem bddAbove_range_gaussian1D (y : ℝ) :
    BddAbove (Set.range fun θ ↦ gaussianLik1D y θ * gaussianPrior1D θ) := by
  refine ⟨Real.exp (-y ^ 2 / 4), ?_⟩
  rintro x ⟨θ, rfl⟩
  dsimp only
  rw [gaussianLik1D_mul_gaussianPrior1D]
  simpa using mul_le_mul_of_nonneg_left (exp_neg_sq_le_one (θ - y / 2)) (Real.exp_pos _).le

/-- Exact global supremum `Real.exp (-y ^ 2 / 4)` of the 1D Gaussian posterior product, attained
at `θ = y / 2`. -/
theorem sSup_range_gaussian1D (y : ℝ) :
    sSup (Set.range fun θ ↦ gaussianLik1D y θ * gaussianPrior1D θ) = Real.exp (-y ^ 2 / 4) := by
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨y / 2, rfl⟩⟩ ?_
    rintro x ⟨θ, rfl⟩
    dsimp only
    rw [gaussianLik1D_mul_gaussianPrior1D]
    simpa using mul_le_mul_of_nonneg_left (exp_neg_sq_le_one (θ - y / 2)) (Real.exp_pos _).le
  · have hval : gaussianLik1D y (y / 2) * gaussianPrior1D (y / 2) = Real.exp (-y ^ 2 / 4) := by
      rw [gaussianLik1D_mul_gaussianPrior1D]
      simp
    rw [← hval]
    exact le_csSup (bddAbove_range_gaussian1D y) ⟨y / 2, rfl⟩

/-- Closed-form normalized 1D Gaussian possibilistic Bayes posterior
`exp (-(θ - y / 2) ^ 2)`. -/
theorem possBayesPosterior_gaussian1D (y θ : ℝ) :
    possBayesPosterior gaussianPrior1D (gaussianLik1D y) θ = Real.exp (-(θ - y / 2) ^ 2) := by
  rw [possBayesPosterior_apply, sSup_range_gaussian1D, gaussianLik1D_mul_gaussianPrior1D,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The 1D Gaussian possibilistic Bayes posterior is a normalized real possibility
distribution on `ℝ`. -/
theorem isRealPossibilityDist_gaussian1D (y : ℝ) :
    IsRealPossibilityDist (possBayesPosterior gaussianPrior1D (gaussianLik1D y)) :=
  isRealPossibilityDist_possBayesPosterior
    (fun θ ↦ (gaussianPrior1D_pos θ).le)
    (fun θ ↦ (gaussianLik1D_pos y θ).le)
    (bddAbove_range_gaussian1D y)
    ⟨y / 2, mul_pos (gaussianLik1D_pos y (y / 2)) (gaussianPrior1D_pos (y / 2))⟩

/-- Closed-form negative log-likelihood cost `θ ^ 2 / 2` of the 1D Gaussian prior. -/
theorem negLogCost_gaussianPrior1D (θ : ℝ) : negLogCost gaussianPrior1D θ = θ ^ 2 / 2 := by
  rw [negLogCost_apply, gaussianPrior1D, Real.log_exp]
  ring

/-- Closed-form negative log-likelihood cost `(y - θ) ^ 2 / 2` of the 1D Gaussian likelihood. -/
theorem negLogCost_gaussianLik1D (y θ : ℝ) :
    negLogCost (gaussianLik1D y) θ = (y - θ) ^ 2 / 2 := by
  rw [negLogCost_apply, gaussianLik1D, Real.log_exp]
  ring

/-- Closed-form quadratic Tropical Bayes posterior cost `(θ - y / 2) ^ 2` for the 1D Gaussian
model. -/
theorem tropicalBayesCostReal_gaussian1D (y θ : ℝ) :
    tropicalBayesCostReal (negLogCost gaussianPrior1D) (negLogCost (gaussianLik1D y)) θ =
      (θ - y / 2) ^ 2 := by
  rw [← negLogCost_possBayesPosterior (gaussianPrior1D_pos) (gaussianLik1D_pos y)
      (bddAbove_range_gaussian1D y) θ,
    negLogCost_apply, possBayesPosterior_gaussian1D, Real.log_exp, neg_neg]

/-- The 1D Gaussian Tropical Bayes posterior cost attains its minimum `0` at the MAP/MLE mode
`θ = y / 2`. -/
theorem tropicalBayesCostReal_gaussian1D_min (y : ℝ) :
    tropicalBayesCostReal (negLogCost gaussianPrior1D) (negLogCost (gaussianLik1D y)) (y / 2) =
      0 := by
  rw [tropicalBayesCostReal_gaussian1D, sub_self, sq_eq_zero_iff]

/-- Exact unit likelihood distance `1` between the mode `y / 2` and `y / 2 + 1` in the 1D
Gaussian Tropical Bayes posterior. -/
theorem likelihoodDist_gaussian1D_unit (y : ℝ) :
    likelihoodDist (possBayesPosterior gaussianPrior1D (gaussianLik1D y)) (y / 2) (y / 2 + 1) =
      1 := by
  have hpos : ∀ θ, 0 < possBayesPosterior gaussianPrior1D (gaussianLik1D y) θ := fun θ ↦ by
    rw [possBayesPosterior_gaussian1D]
    exact Real.exp_pos _
  rw [likelihoodDist_eq_abs_negLogCost_sub (hpos (y / 2)) (hpos (y / 2 + 1)),
    negLogCost_possBayesPosterior gaussianPrior1D_pos (gaussianLik1D_pos y)
      (bddAbove_range_gaussian1D y) (y / 2),
    negLogCost_possBayesPosterior gaussianPrior1D_pos (gaussianLik1D_pos y)
      (bddAbove_range_gaussian1D y) (y / 2 + 1),
    tropicalBayesCostReal_gaussian1D, tropicalBayesCostReal_gaussian1D]
  norm_num

/-- Non-degeneracy witness: the 1D Gaussian posterior gives strictly positive likelihood distance
between `y / 2` and `y / 2 + 1`. -/
theorem likelihoodDist_gaussian1D_pos (y : ℝ) :
    0 < likelihoodDist (possBayesPosterior gaussianPrior1D (gaussianLik1D y)) (y / 2) (y / 2 + 1) :=
  by rw [likelihoodDist_gaussian1D_unit]; exact zero_lt_one

/-- Standard 2D Gaussian prior `(θ₁, θ₂) ↦ exp (-θ₁ ^ 2 / 2 - θ₂ ^ 2 / 2)` on `ℝ × ℝ`. -/
noncomputable def gaussianPrior2D (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2)

/-- Standard 2D Gaussian likelihood `(θ₁, θ₂) ↦ exp (-(y - θ₁) ^ 2 / 2 - θ₂ ^ 2 / 2)` with
nuisance coordinate `θ₂` centered at `0`. -/
noncomputable def gaussianLik2D (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(y - p.1) ^ 2 / 2 - p.2 ^ 2 / 2)

private lemma gaussianLik2D_mul_gaussianPrior2D (y : ℝ) (p : ℝ × ℝ) :
    gaussianLik2D y p * gaussianPrior2D p =
      Real.exp (-y ^ 2 / 4) * Real.exp (-(p.1 - y / 2) ^ 2 - p.2 ^ 2) := by
  rw [gaussianLik2D, gaussianPrior2D, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma bddAbove_range_gaussian2D (y : ℝ) :
    BddAbove (Set.range fun p ↦ gaussianLik2D y p * gaussianPrior2D p) := by
  refine ⟨Real.exp (-y ^ 2 / 4), ?_⟩
  rintro x ⟨p, rfl⟩
  dsimp only
  rw [gaussianLik2D_mul_gaussianPrior2D]
  have hle : Real.exp (-(p.1 - y / 2) ^ 2 - p.2 ^ 2) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    nlinarith [sq_nonneg (p.1 - y / 2), sq_nonneg p.2]
  simpa using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma sSup_range_gaussian2D (y : ℝ) :
    sSup (Set.range fun p ↦ gaussianLik2D y p * gaussianPrior2D p) = Real.exp (-y ^ 2 / 4) := by
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨(y / 2, 0), rfl⟩⟩ ?_
    rintro x ⟨p, rfl⟩
    dsimp only
    rw [gaussianLik2D_mul_gaussianPrior2D]
    have hle : Real.exp (-(p.1 - y / 2) ^ 2 - p.2 ^ 2) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      nlinarith [sq_nonneg (p.1 - y / 2), sq_nonneg p.2]
    simpa using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  · have hval : gaussianLik2D y (y / 2, 0) * gaussianPrior2D (y / 2, 0) =
        Real.exp (-y ^ 2 / 4) := by
      rw [gaussianLik2D_mul_gaussianPrior2D]
      simp
    rw [← hval]
    exact le_csSup (bddAbove_range_gaussian2D y) ⟨(y / 2, 0), rfl⟩

/-- Closed-form normalized 2D Gaussian possibilistic Bayes posterior on `ℝ × ℝ`. -/
theorem possBayesPosterior_gaussian2D (y : ℝ) (p : ℝ × ℝ) :
    possBayesPosterior gaussianPrior2D (gaussianLik2D y) p =
      Real.exp (-(p.1 - y / 2) ^ 2 - p.2 ^ 2) := by
  rw [possBayesPosterior_apply, sSup_range_gaussian2D, gaussianLik2D_mul_gaussianPrior2D,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The 2D Gaussian possibilistic Bayes posterior is a normalized real possibility
distribution on `ℝ × ℝ`. -/
theorem isRealPossibilityDist_gaussian2D (y : ℝ) :
    IsRealPossibilityDist (possBayesPosterior gaussianPrior2D (gaussianLik2D y)) :=
  isRealPossibilityDist_possBayesPosterior
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)
    (bddAbove_range_gaussian2D y)
    ⟨(y / 2, 0), mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩

/-- Profiling the 2D Gaussian posterior over the nuisance coordinate `Prod.snd` via
`possPushforwardReal Prod.fst` recovers the exact 1D Gaussian posterior
`exp (-(θ₁ - y / 2) ^ 2)`. -/
theorem possPushforwardReal_gaussian2D_fst (y θ₁ : ℝ) :
    possPushforwardReal Prod.fst (possBayesPosterior gaussianPrior2D (gaussianLik2D y)) θ₁ =
      Real.exp (-(θ₁ - y / 2) ^ 2) := by
  have hdist := isRealPossibilityDist_gaussian2D y
  have hmax : IsMaxOn (possBayesPosterior gaussianPrior2D (gaussianLik2D y))
      (Prod.fst ⁻¹' {θ₁}) (θ₁, 0) := by
    intro p hp
    have hp1 : p.1 = θ₁ := hp
    change possBayesPosterior gaussianPrior2D (gaussianLik2D y) p ≤
      possBayesPosterior gaussianPrior2D (gaussianLik2D y) (θ₁, 0)
    rw [possBayesPosterior_gaussian2D, possBayesPosterior_gaussian2D, hp1, Real.exp_le_exp]
    nlinarith [sq_nonneg p.2]
  rw [possPushforwardReal_apply_eq_of_isMaxOn_fiber Prod.fst hdist.nonneg hdist.bddAbove rfl hmax,
    possBayesPosterior_gaussian2D]
  simp

/-- Infimal profiling of the 2D Gaussian quadratic Tropical Bayes posterior cost along `Prod.fst`
recovers the exact 1D quadratic posterior cost `(θ₁ - y / 2) ^ 2`. -/
theorem infCostProfileReal_gaussian2D_fst (y θ₁ : ℝ) :
    infCostProfileReal Prod.fst
      (tropicalBayesCostReal (negLogCost gaussianPrior2D) (negLogCost (gaussianLik2D y))) θ₁ =
      (θ₁ - y / 2) ^ 2 := by
  have hpos : ∀ p, 0 < possBayesPosterior gaussianPrior2D (gaussianLik2D y) p := fun p ↦ by
    rw [possBayesPosterior_gaussian2D]
    exact Real.exp_pos _
  have hdist := isRealPossibilityDist_gaussian2D y
  have heq : tropicalBayesCostReal (negLogCost gaussianPrior2D) (negLogCost (gaussianLik2D y)) =
      negLogCost (possBayesPosterior gaussianPrior2D (gaussianLik2D y)) := by
    ext p
    exact (negLogCost_possBayesPosterior (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
      (bddAbove_range_gaussian2D y) p).symm
  rw [heq, ← negLogCost_possPushforwardReal Prod.fst hpos hdist.bddAbove (ψ := θ₁) ⟨(θ₁, 0), rfl⟩,
    negLogCost_apply, possPushforwardReal_gaussian2D_fst, Real.log_exp, neg_neg]

/-- Profiling the 2D Gaussian posterior along `Prod.fst` preserves `IsRealPossibilityDist` and
maintains strictly positive likelihood distance between `y / 2` and `y / 2 + 1`. -/
theorem isRealPossibilityDist_possPushforwardReal_gaussian2D_fst_and_pos (y : ℝ) :
    IsRealPossibilityDist
        (possPushforwardReal Prod.fst (possBayesPosterior gaussianPrior2D (gaussianLik2D y))) ∧
      0 < likelihoodDist
        (possPushforwardReal Prod.fst (possBayesPosterior gaussianPrior2D (gaussianLik2D y)))
        (y / 2) (y / 2 + 1) := by
  refine ⟨(isRealPossibilityDist_gaussian2D y).possPushforwardReal Prod.fst, ?_⟩
  have hfun : possPushforwardReal Prod.fst (possBayesPosterior gaussianPrior2D (gaussianLik2D y)) =
      possBayesPosterior gaussianPrior1D (gaussianLik1D y) := by
    ext θ₁
    rw [possPushforwardReal_gaussian2D_fst, possBayesPosterior_gaussian1D]
  rw [hfun]
  exact likelihoodDist_gaussian1D_pos y

end GaussianWitness

end Papers.arxiv_1801_04369
