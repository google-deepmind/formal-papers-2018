module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1810_01053.NonsmoothExtraction

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Nonsmooth Convergence Rates, Adaptive-Schedule Counterexample & Repair, and Non-Vacuity

Formalizes the fixed-horizon outer convergence rates and optimal communication/subgradient
complexities, a formal counterexample and sharp `1 + log K` repair for the horizon-free adaptive
inner-loop schedule, and a multi-agent intended-domain non-vacuity witness from `APM.tex` (Huan
Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With
Increasing Penalty Parameters*, arXiv:1810.01053) under standard Lean axioms. Counterexamples to
Theorem 3 and Corollary 1 under the uncoupled warm-start `IsAPMRawTrajectory` are formalized in
`NonsmoothRawCounterexamples.lean`.

## Main declarations

- **Fixed-horizon schedule, convergence rates & optimal complexities**:
  `apmFixedInnerSteps`, `apmFixedEta`, `apmFixedSchedule_of_eq_natCast`, `apm_fixed_rates`,
  `apm_fixed_trajectory_rates`, `apm_fixed_complexity`.
- **Horizon-free adaptive schedule counterexample & `1 + log K` repair**:
  `apm_corollary1_unrepaired_counterexample`, `apmAdaptiveInnerSteps`, `apmAdaptiveEta`,
  `apmAdaptiveSchedule_of_eq_natCast`, `apm_adaptive_rates`, `apm_adaptive_trajectory_rates`.
- **Intended-domain joint non-vacuity**:
  `apm_intended_domain_nonvacuity`.

## Source correspondence

Read against `APM.tex`:
- Theorem 3 (Eq. `(13)`, lines 812–827 and 1437–1486) and optimal communication/subgradient
  complexity achieving `(9)` (lines 829–830):
  `apmFixedInnerSteps`, `apmFixedEta`, `apmFixedSchedule_of_eq_natCast`, `apm_fixed_rates`,
  `apm_fixed_trajectory_rates`, `apm_fixed_complexity`.
- Corollary 1 (lines 832–842 and 1489–1499):
  `apm_corollary1_unrepaired_counterexample`, `apmAdaptiveInnerSteps`, `apmAdaptiveEta`,
  `apmAdaptiveSchedule_of_eq_natCast`, `apm_adaptive_rates`, `apm_adaptive_trajectory_rates`.

## Formalization notes

In Corollary 1 (`APM.tex` lines 835–841), the stated upper bounds multiply the rate by `\log K`,
whereas the proof (`APM.tex` line 1496) bounds the harmonic sum `\sum_{k=0}^{K-1} \frac{1}{k+1}`
by `\log K + 1` and drops the `+ 1` constant when forming the stated theorem display. At `K = 1`,
`\log 1 = 0`, causing both printed upper bounds to collapse to `0`;
`apm_corollary1_unrepaired_counterexample` exhibits a 2-agent uniform-network instance
(`σ₂(W) = 0`, where `T_k = (1 - σ₂(W)) / θ_k = k + 1` is an exact positive integer with zero
rounding) on which every valid trajectory strictly violates both printed `K = 1` bounds.
Replacing `\log K` with `1 + \log K` restores both bounds for all `K ≥ 1` with the exact constants
`31`, `8`, and `16` (`apm_adaptive_rates`, `apm_adaptive_trajectory_rates`). For the uncoupled
warm-start `IsAPMRawTrajectory`, see `apm_theorem3_raw_warmstart_counterexample` and
`apm_corollary1_raw_warmstart_counterexample` in `NonsmoothRawCounterexamples.lean`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped NNReal Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

section FixedHorizonRates

/-- Fixed-horizon inner subgradient-sliding iteration count `⌈K * (1 - σ₂)⌉₊`. -/
def apmFixedInnerSteps (K : ℕ) (σ₂ : ℝ) : ℕ :=
  Nat.ceil ((K : ℝ) * (1 - σ₂))

theorem apmFixedInnerSteps_def (K : ℕ) :
    apmFixedInnerSteps K = fun σ₂ ↦ Nat.ceil ((K : ℝ) * (1 - σ₂)) := by rfl

@[simp, grind =]
theorem apmFixedInnerSteps_apply (K : ℕ) (σ₂ : ℝ) :
    apmFixedInnerSteps K σ₂ = Nat.ceil ((K : ℝ) * (1 - σ₂)) := by rfl

/-- Fixed-horizon inner step size `θ_k √(1 - σ₂) / (M * apmFixedInnerSteps K σ₂)`. -/
def apmFixedEta (K : ℕ) (M σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  θ k * Real.sqrt (1 - σ₂) / (M * (apmFixedInnerSteps K σ₂ : ℝ))

theorem apmFixedEta_def (K : ℕ) (M σ₂ : ℝ) (θ : ℕ → ℝ) :
    apmFixedEta K M σ₂ θ =
      fun k ↦ θ k * Real.sqrt (1 - σ₂) / (M * (apmFixedInnerSteps K σ₂ : ℝ)) := by rfl

@[simp, grind =]
theorem apmFixedEta_apply (K : ℕ) (M σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    apmFixedEta K M σ₂ θ k =
      θ k * Real.sqrt (1 - σ₂) / (M * (apmFixedInnerSteps K σ₂ : ℝ)) := by rfl

/-- Whenever `K * (1 - σ₂)` equals an exact natural number `T₀`, `apmFixedInnerSteps K σ₂ = T₀`
and `apmFixedEta K M σ₂ θ k = θ k / (K * M * √(1 - σ₂))` without integer-ceiling rounding. -/
theorem apmFixedSchedule_of_eq_natCast {K T₀ : ℕ} (hK : 1 ≤ K) {M σ₂ : ℝ} (hσ₂ : σ₂ < 1)
    (θ : ℕ → ℝ) (hT₀ : (K : ℝ) * (1 - σ₂) = (T₀ : ℝ)) :
    apmFixedInnerSteps K σ₂ = T₀ ∧
      ∀ k, apmFixedEta K M σ₂ θ k = θ k / ((K : ℝ) * M * Real.sqrt (1 - σ₂)) := by
  have hceil : apmFixedInnerSteps K σ₂ = T₀ := by
    rw [apmFixedInnerSteps_apply, hT₀, Nat.ceil_natCast]
  refine ⟨hceil, fun k ↦ ?_⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hσ₂
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  rw [apmFixedEta_apply, hceil, ← hT₀]
  by_cases hM0 : M = 0
  · subst hM0; simp
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have hsq : Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂) = 1 - σ₂ := Real.mul_self_sqrt hgap_pos.le
    linear_combination θ k * (K : ℝ) * M * hsq

private lemma apm_fixed_rates_all {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ R₁ R₂ : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hβ₀ : β₀ = max M L / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    (hθ : ∀ k, θ k = (k + 1 : ℝ)⁻¹) (hϑ : ∀ k, ϑ k = θ k)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (htraj : IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh)
    (hx₀ : ∀ i, ‖agentRow (x 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2)
    (hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) =
      M / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    (hη_le : ∀ k < K, η k / θ k ≤
      1 / ((K : ℝ) * M * Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 / ((K : ℝ) ^ 2 * (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 := by
  dsimp only
  let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
  have hgap_pos : 0 < Real.sqrt (1 - σ₂) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hgossip.secondSingularValue_lt_one)
  have hβ₀_pos : 0 < β₀ := by
    rw [hβ₀]; exact div_pos (lt_of_lt_of_le hM (le_max_left M L)) hgap_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfeas : gossipSqrt W * consensusMat m xStar₀ = 0 :=
    gossipSqrt_mul_consensusMat hgossip.isNetworkWeightMatrix xStar₀
  have htel : ∀ lamStar : Matrix (Fin m) (Fin n) ℝ, ∀ k ≤ K,
      apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar k ≤
        apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar 0 +
          2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * 1 := by
    intro lamStar k hk
    have h1 := apmLyapunov_prefix_telescope hgossip hM hβ₀_pos hf hh hfeas lamStar hθ hϑ htraj
      hsched k hk
    have hsum_le : ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2 * η j / θ j) ≤
        2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * 1 := by
      calc ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2 * η j / θ j)
          = ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2) * (η j / θ j) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ _j ∈ Finset.range k,
              (2 * (m : ℝ) * M ^ 2) * (1 / ((K : ℝ) * M * Real.sqrt (1 - σ₂))) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (hη_le j ((Finset.mem_range.mp hj).trans_le hk)) (by positivity)
        _ = ((k : ℝ) / (K : ℝ)) * (2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hK_pos.ne', hM.ne', hgap_pos.ne']
        _ ≤ 1 * (2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂))) :=
            mul_le_mul_of_nonneg_right ((div_le_one hK_pos).mpr (Nat.cast_le.mpr hk))
              (by positivity)
        _ = 2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * 1 := by ring
    linarith
  have hall := apm_rates_of_lyapunov_factor hm hK hgossip hL hM hR₁ hR₂ le_rfl hβ₀ hf hh
    hmin hθ hϑ hx₀ hg₀ htel
  simpa only [mul_one] using hall

/-- Fixed-horizon outer convergence rate (Theorem 3, `APM.tex:817–827`) for any coupled
subgradient-sliding trajectory `IsAPMTrajectory` satisfying `θ_k / (η_k T_k) = M / √(1 - σ₂(W))`
and `η_k / θ_k ≤ 1 / (K M √(1 - σ₂(W)))` across the first `K` outer iterations. -/
theorem apm_fixed_rates {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ R₁ R₂ : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hβ₀ : β₀ = max M L / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hθ_rec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) = 1 / θ k)
    (hϑ : ∀ k, ϑ k = θ k)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (htraj : IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh)
    (hx₀ : ∀ i, ‖agentRow (x 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2)
    (hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) =
      M / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    (hη_le : ∀ k < K, η k / θ k ≤
      1 / ((K : ℝ) * M * Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 := by
  have hθ : ∀ k, θ k = (k + 1 : ℝ)⁻¹ := (apmTheta_recurrence_iff θ).mp ⟨hθ0, hθ_pos, hθ_rec⟩
  have hall := apm_fixed_rates_all hm hK hgossip hL hM hR₁ hR₂ hβ₀ hf hh hmin hθ hϑ htraj hx₀ hg₀
    hsched hη_le
  exact ⟨hall.1, hall.2.2⟩

/-- Closed-loop fixed-horizon convergence rates (Theorem 3, `APM.tex:817–827`) and inner
subgradient evaluation bound for the concrete trajectory `apmTrajectory` under `apmFixedInnerSteps`
and `apmFixedEta`. -/
theorem apm_fixed_trajectory_rates {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M R₁ R₂ : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    (hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {x₀ : Matrix (Fin m) (Fin n) ℝ}
    (hx₀ : ∀ i, ‖agentRow x₀ i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let β₀ := max M L / Real.sqrt (1 - σ₂)
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun _ ↦ apmFixedInnerSteps K σ₂
    let η : ℕ → ℝ := apmFixedEta K M σ₂ θ
    let x := (apmTrajectory g subgrad W L β₀ θ θ η T x₀).1
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 / ((K : ℝ) ^ 2 * (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 ∧
      ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 * (1 - σ₂) + (K : ℝ) := by
  let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
  let β₀ := max M L / Real.sqrt (1 - σ₂)
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  let T : ℕ → ℕ := fun _ ↦ apmFixedInnerSteps K σ₂
  let η : ℕ → ℝ := apmFixedEta K M σ₂ θ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hgossip.secondSingularValue_lt_one
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  have hT_pos_nat : 1 ≤ apmFixedInnerSteps K σ₂ := by
    rw [apmFixedInnerSteps_apply]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hK_pos hgap_pos)).ne'
  have hT_ge : (K : ℝ) * (1 - σ₂) ≤ (apmFixedInnerSteps K σ₂ : ℝ) := by
    rw [apmFixedInnerSteps_apply]; exact Nat.le_ceil _
  have hT_lt : (apmFixedInnerSteps K σ₂ : ℝ) ≤ (K : ℝ) * (1 - σ₂) + 1 := by
    rw [apmFixedInnerSteps_apply]; exact (Nat.ceil_lt_add_one (mul_pos hK_pos hgap_pos).le).le
  have hT_pos_real : (0 : ℝ) < apmFixedInnerSteps K σ₂ := Nat.cast_pos.mpr hT_pos_nat
  let traj := apmTrajectory g subgrad W L β₀ θ θ η T x₀
  have htraj : IsAPMTrajectory g h W L β₀ θ θ η T traj.1 traj.2.1 traj.2.2 :=
    isAPMTrajectory_apmTrajectory g subgrad h hsub W L β₀ θ θ η (fun _ ↦ hT_pos_nat) x₀
  have hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂) := fun k _ ↦ by
    have hθk_ne : θ k ≠ 0 := by dsimp [θ]; positivity
    dsimp [η, T]; rw [apmFixedEta_apply]
    field_simp [hθk_ne, hM.ne', hsqrt_pos.ne', hT_pos_real.ne']
  have hη_le : ∀ k < K, η k / θ k ≤ 1 / ((K : ℝ) * M * Real.sqrt (1 - σ₂)) := fun k _ ↦ by
    have hθk_ne : θ k ≠ 0 := by dsimp [θ]; positivity
    have hdiv : η k / θ k = Real.sqrt (1 - σ₂) / (M * (apmFixedInnerSteps K σ₂ : ℝ)) := by
      dsimp [η]; rw [apmFixedEta_apply]; field_simp [hθk_ne, hM.ne', hT_pos_real.ne']
    rw [hdiv]
    calc Real.sqrt (1 - σ₂) / (M * (apmFixedInnerSteps K σ₂ : ℝ))
        ≤ Real.sqrt (1 - σ₂) / (M * ((K : ℝ) * (1 - σ₂))) :=
          div_le_div_of_nonneg_left hsqrt_pos.le (mul_pos hM (mul_pos hK_pos hgap_pos))
            (mul_le_mul_of_nonneg_left hT_ge hM.le)
      _ = 1 / ((K : ℝ) * M * Real.sqrt (1 - σ₂)) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          have hsq : Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂) = 1 - σ₂ :=
            Real.mul_self_sqrt hgap_pos.le
          linear_combination (K : ℝ) * M * hsq
  have hx0_traj : ∀ i, ‖agentRow (traj.1 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2 := by
    simpa [traj, apmTrajectory_x_zero] using hx₀
  obtain ⟨r1, r2, r3⟩ := apm_fixed_rates_all hm hK hgossip hL hM hR₁ hR₂ rfl hf hh hmin
    (fun _ ↦ rfl) (fun _ ↦ rfl) htraj hx0_traj hg₀ hsched hη_le
  have hsubgrad_cnt : ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 * (1 - σ₂) + (K : ℝ) := by
    calc ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ)
        = (K : ℝ) * (apmFixedInnerSteps K σ₂ : ℝ) := by
          dsimp [T]; rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.cast_mul]
      _ ≤ (K : ℝ) * ((K : ℝ) * (1 - σ₂) + 1) := mul_le_mul_of_nonneg_left hT_lt hK_pos.le
      _ = (K : ℝ) ^ 2 * (1 - σ₂) + (K : ℝ) := by ring
  exact ⟨r1, r2, r3, hsubgrad_cnt⟩

/-- Explicit `ε`-accuracy communication and subgradient evaluation complexity for the nonsmooth
accelerated penalty method (Theorem 3, `APM.tex:817–827`): for any `0 < ε`, running `K` outer
communication rounds achieves both `distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤ ε` and
`(1 / m) ∑ i, ‖x_{(i)}^K - rowAvg (x K)‖^2 ≤ ε^2` with `O(max M L / (ε √(1 - σ₂(W))))`
communications and `O(max M L ^ 2 / ε ^ 2)` subgradient evaluations (independent of
`(1 - σ₂(W))⁻¹` in the `1 / ε^2` leading term). -/
theorem apm_fixed_complexity {m n : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M R₁ R₂ ε : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂) (hε : 0 < ε)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    (hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {x₀ : Matrix (Fin m) (Fin n) ℝ}
    (hx₀ : ∀ i, ‖agentRow x₀ i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let β₀ := max M L / Real.sqrt (1 - σ₂)
    let S := R₁ + R₂ / L
    let A := 39 * max M L * S ^ 2 + 4 * S
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let F := fun i u ↦ f i u + h i u
    ∃ K : ℕ, 1 ≤ K ∧
      let T : ℕ → ℕ := fun _ ↦ apmFixedInnerSteps K σ₂
      let η : ℕ → ℝ := apmFixedEta K M σ₂ θ
      let x := (apmTrajectory g subgrad W L β₀ θ θ η T x₀).1
      distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤ ε ∧
        (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤ ε ^ 2 ∧
        (K : ℝ) ≤ (A + ε) / (ε * Real.sqrt (1 - σ₂)) + 1 ∧
        ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ) ≤ (A / ε + 2) ^ 2 + (K : ℝ) := by
  dsimp only
  let hnet := hgossip.isNetworkWeightMatrix
  let σ₂ := secondSingularValue hnet.1 hm
  let β₀ := max M L / Real.sqrt (1 - σ₂)
  let S := R₁ + R₂ / L
  let A := 39 * max M L * S ^ 2 + 4 * S
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hgossip.secondSingularValue_lt_one
  have hgap_le1 : 1 - σ₂ ≤ 1 := by linarith [secondSingularValue_nonneg hnet hm]
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  have hsqrt_le1 : Real.sqrt (1 - σ₂) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hS_pos : 0 < S := by dsimp [S]; linarith [div_nonneg hR₂ hL.le]
  have hmax_pos : 0 < max M L := lt_of_lt_of_le hM (le_max_left M L)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let target : ℝ := max (1 / Real.sqrt (1 - σ₂)) (A / (ε * Real.sqrt (1 - σ₂)))
  let K : ℕ := Nat.ceil target
  have htarget_ge1 : 1 ≤ target := ((one_le_div hsqrt_pos).mpr hsqrt_le1).trans (le_max_left _ _)
  have hK_ge1 : 1 ≤ K :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one htarget_ge1)).ne'
  have hK_ge_target : target ≤ (K : ℝ) := Nat.le_ceil target
  have hK_lt_target : (K : ℝ) ≤ target + 1 :=
    (Nat.ceil_lt_add_one (lt_of_lt_of_le zero_lt_one htarget_ge1).le).le
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_ge1
  have hK_sqrt_ge1 : 1 ≤ (K : ℝ) * Real.sqrt (1 - σ₂) :=
    (div_le_iff₀ hsqrt_pos).mp ((le_max_left _ _).trans hK_ge_target)
  have hK_ge_A : A / (ε * Real.sqrt (1 - σ₂)) ≤ (K : ℝ) :=
    (le_max_right _ _).trans hK_ge_target
  obtain ⟨hobj_K, hcons_gap_K, _, hsubgrad_K⟩ :=
    apm_fixed_trajectory_rates hm hK_ge1 hgossip hL hM hR₁ hR₂ hf hh hsub hmin hx₀ hg₀
  have hobj_eps : (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2 ≤ ε := by
    have h8_le : 8 / ((K : ℝ) * Real.sqrt (1 - σ₂)) ≤ 8 := div_le_self (by norm_num) hK_sqrt_ge1
    have h39 : (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2 ≤
        39 * max M L * S ^ 2 / ((K : ℝ) * Real.sqrt (1 - σ₂)) := by
      calc (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2
          ≤ (β₀ / (K : ℝ)) * 39 * S ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by dsimp [β₀]; positivity)) (sq_nonneg _)
        _ = 39 * max M L * S ^ 2 / ((K : ℝ) * Real.sqrt (1 - σ₂)) := by
            dsimp [β₀]; field_simp [hK_pos.ne', hsqrt_pos.ne']
    have hA_ge39 : 39 * max M L * S ^ 2 ≤ A := by dsimp [A]; linarith
    refine h39.trans ((div_le_iff₀ (mul_pos hK_pos hsqrt_pos)).mpr ?_)
    have hm1 := (div_le_iff₀ (mul_pos hε hsqrt_pos)).mp hK_ge_A
    nlinarith
  have hcons_eps : (16 / ((K : ℝ) ^ 2 * (1 - σ₂))) * S ^ 2 ≤ ε ^ 2 := by
    have hA_ge4 : 4 * S ≤ A := by
      dsimp [A]
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 39) hmax_pos) (sq_pos_of_pos hS_pos)]
    have h4 : 4 * S ≤ ε * ((K : ℝ) * Real.sqrt (1 - σ₂)) := by
      linarith [(div_le_iff₀ (mul_pos hε hsqrt_pos)).mp hK_ge_A]
    have hsq := pow_le_pow_left₀ (by positivity) h4 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (pow_pos hK_pos 2) hgap_pos)]
    have hrhs : (ε * ((K : ℝ) * Real.sqrt (1 - σ₂))) ^ 2 =
        ε ^ 2 * ((K : ℝ) ^ 2 * (1 - σ₂)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hgap_pos.le]
    nlinarith
  have htarget_le_sum : target ≤ (A + ε) / (ε * Real.sqrt (1 - σ₂)) := by
    have h1 : 1 / Real.sqrt (1 - σ₂) = ε / (ε * Real.sqrt (1 - σ₂)) := by
      field_simp [hε.ne', hsqrt_pos.ne']
    dsimp [target]; rw [h1]
    exact max_le
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hK_ub : (K : ℝ) ≤ (A + ε) / (ε * Real.sqrt (1 - σ₂)) + 1 := by linarith
  have hK_sq_gap : (K : ℝ) ^ 2 * (1 - σ₂) ≤ (A / ε + 2) ^ 2 := by
    have hmul : (K : ℝ) * Real.sqrt (1 - σ₂) ≤ A / ε + 2 := by
      calc (K : ℝ) * Real.sqrt (1 - σ₂)
          ≤ ((A + ε) / (ε * Real.sqrt (1 - σ₂)) + 1) * Real.sqrt (1 - σ₂) :=
            mul_le_mul_of_nonneg_right hK_ub hsqrt_pos.le
        _ = A / ε + 1 + Real.sqrt (1 - σ₂) := by field_simp [hε.ne', hsqrt_pos.ne']
        _ ≤ A / ε + 2 := by linarith
    calc (K : ℝ) ^ 2 * (1 - σ₂)
        = ((K : ℝ) * Real.sqrt (1 - σ₂)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hgap_pos.le]
      _ ≤ (A / ε + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
  exact ⟨K, hK_ge1, hobj_K.trans hobj_eps, hcons_gap_K.trans hcons_eps, hK_ub, by linarith⟩

end FixedHorizonRates

/-! ### 2. Horizon-Free Adaptive Schedule Counterexample and `1 + log K` Repair -/

section AdaptiveScheduleRates

private lemma hilbertSubdiff_norm_pos_fin1 {u q : EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) u) (hu : 0 < u 0) :
    q = WithLp.toLp 2 ![1] := by
  rw [mem_hilbertSubdiff_iff] at hq
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hi : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪q, v - u⟫_ℝ = q 0 * (v 0 - u 0) := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; simp [mul_comm]
  have h0 := hq 0
  have h2 := hq ((2 : ℝ) • u)
  rw [hn, hn, hi] at h0 h2
  simp only [PiLp.zero_apply, abs_zero, zero_sub, PiLp.smul_apply, smul_eq_mul] at h0 h2
  rw [abs_of_pos hu] at h0
  rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < 2 * u 0)] at h2
  ext j; fin_cases j; simp; nlinarith

/-- Counterexample to the unrepaired `log K` factor in the horizon-free adaptive-schedule rate at
`K = 1`: on the 2-agent uniform network (`σ₂(W) = 0`, where `T_k = (1 - σ₂(W)) / θ_k = k + 1` is an
exact positive integer and `η_k = θ_k^2 / (M √(1 - σ₂(W)))` holds with zero rounding), `L = 1`,
`M = 1`, `f = 0`, `h_i(u) = ‖u‖`, `xStar₀ = 0`, `R₁ = 1`, `R₂ = 0`, and initial state `x₀` with
rows `1` and `1 / 2`, every valid trajectory (`IsAPMTrajectory` or `IsAPMRawTrajectory`) starting
at `x₀` strictly violates both printed `log K` upper bounds at `K = 1`. -/
theorem apm_corollary1_unrepaired_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
    let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ f i u + h i u
    let L : ℝ := 1
    let M : ℝ := 1
    let β₀ : ℝ := 1
    let R₁ : ℝ := 1
    let R₂ : ℝ := 0
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun k ↦ k + 1
    let η : ℕ → ℝ := fun k ↦ θ k ^ 2
    let x₀ : Matrix (Fin 2) (Fin 1) ℝ :=
      ofAgentRows fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![1 / 2]
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      β₀ = max M L / Real.sqrt (1 - σ₂) ∧
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily M h ∧
      IsMinOn (distAvgObj F) Set.univ 0 ∧
      1 ≤ R₁ ∧ 0 ≤ R₂ ∧
      (∀ i, ‖agentRow x₀ i - 0‖ ^ 2 ≤ R₁ ^ 2) ∧
      (∀ i, ‖g i 0‖ ^ 2 ≤ R₂ ^ 2) ∧
      (∀ k, (T k : ℝ) = (1 - σ₂) / θ k) ∧
      (∀ k, η k = θ k ^ 2 / (M * Real.sqrt (1 - σ₂))) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMTrajectory g h W L β₀ θ θ η T x z gh) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) ∧
      ∀ x z gh, x 0 = x₀ →
        (IsAPMTrajectory g h W L β₀ θ θ η T x z gh ∨
          IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) →
        (β₀ * Real.log (1 : ℕ) / (1 : ℕ)) *
            (31 + 8 / ((1 : ℕ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 <
          distAvgObj F (rowAvg (x 1)) - distAvgObj F 0 ∧
          (16 * β₀ ^ 2 * Real.log (1 : ℕ) / ((1 : ℕ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 <
            (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖agentRow (x 1) i - rowAvg (x 1)‖ ^ 2 := by
  dsimp only
  obtain ⟨hg, hσ₂⟩ := isGossipWeightMatrix_two_agent_uniform
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
  let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ f i u + h i u
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  let T : ℕ → ℕ := fun k ↦ k + 1
  let η : ℕ → ℝ := fun k ↦ θ k ^ 2
  let x₀ : Matrix (Fin 2) (Fin 1) ℝ :=
    ofAgentRows fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![1 / 2]
  have hn1d : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hf : IsSmoothStronglyConvexFamily 0 1 f g := by
    refine ⟨le_rfl, zero_le_one, fun _ ↦ ?_,
      fun _ ↦ ⟨zero_le_one, fun _ ↦ ?_, fun _ _ ↦ by simp [g]⟩⟩
    · rw [strongConvexOn_zero]; exact convexOn_const 0 convex_univ
    · simpa [f, g] using hasFDerivAt_const (0 : ℝ) _
  have hh : IsConvexLipschitzFamily 1 h :=
    ⟨zero_le_one, fun _ ↦ convexOn_norm convex_univ,
      fun _ u v ↦ by simpa [h] using abs_norm_sub_norm_le v u⟩
  have hmin : IsMinOn (distAvgObj F) Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro u; rw [distAvgObj_apply, distAvgObj_apply]
    simp only [F, f, h, zero_add, norm_zero, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hx₀_bd : ∀ i : Fin 2, ‖agentRow x₀ i - 0‖ ^ 2 ≤ 1 ^ 2 := fun i ↦ by
    fin_cases i <;> simp [x₀, hn1d]; norm_num
  have hg₀_bd : ∀ i : Fin 2, ‖g i 0‖ ^ 2 ≤ 0 ^ 2 := fun _ ↦ by simp [g]
  refine ⟨hg, by rw [hσ₂]; norm_num, hf, hh, hmin, le_rfl, le_rfl, hx₀_bd, hg₀_bd,
    fun k ↦ ?_, fun k ↦ ?_,
    exists_isAPMTrajectory g hh W 1 1 θ θ η (fun _ ↦ by omega) x₀,
    exists_isAPMRawTrajectory g hh W 1 1 θ θ η (fun _ ↦ by omega) x₀,
    fun x z gh hx₀_eq htr ↦ ?_⟩
  · rw [hσ₂]; simp
  · rw [hσ₂]; simp
  · change x 0 = x₀ at hx₀_eq
    have hstep : z 0 0 = x 0 ∧ (IsAggSubgrad h (z 0 0) (gh 0 0) ∧
        z 0 1 = apmInnerStep 1 1 (θ 0) (η 0) (apmExtrap θ x 0)
          (apmSmoothPenGrad 1 (θ 0) W g (apmExtrap θ x 0)) (z 0 0) (gh 0 0)) ∧
        x 1 = (T 0 : ℝ)⁻¹ • ∑ t ∈ Finset.range (T 0), z 0 (t + 1) := by
      rcases htr with h1 | h2
      · rw [isAPMTrajectory_iff] at h1
        exact ⟨h1.1, (h1.2 0).2.2.1 0 (by decide), (h1.2 0).2.2.2⟩
      · rw [isAPMRawTrajectory_iff] at h2
        exact ⟨h2.1, (h2.2 0).2.2.1 0 (by decide), (h2.2 0).2.2.2⟩
    rcases hstep with ⟨hz00, ⟨hsub0, hz01⟩, hx1⟩
    rw [isAggSubgrad_iff] at hsub0
    have hgh0 : gh 0 0 = consensusMat 2 (WithLp.toLp 2 ![1]) := by
      ext i j; fin_cases j
      have hpos : 0 < agentRow (z 0 0) i 0 := by
        rw [hz00, hx₀_eq]; fin_cases i <;> simp [x₀]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
        (hilbertSubdiff_norm_pos_fin1 (hsub0 i) hpos)
    have hs0 : apmSmoothPenGrad 1 (θ 0) W g (apmExtrap θ x 0) = (1 - W) * x₀ := by
      rw [apmExtrap_zero, hx₀_eq, apmSmoothPenGrad_eq_one_sub hg.isNetworkWeightMatrix]
      have hθ0 : (1 : ℝ) / θ 0 = 1 := by simp [θ]
      have hg0 : aggSmoothGrad g x₀ = 0 := by ext i j; simp [aggSmoothGrad_def, g]
      rw [hg0, hθ0, zero_add, one_smul]
    have hx1_eq : x 1 =
        ofAgentRows fun i ↦ if i = 0 then WithLp.toLp 2 ![7 / 12] else WithLp.toLp 2 ![1 / 4] := by
      rw [hx1]
      simp only [T, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one,
        one_smul]
      rw [hz01, hs0, apmExtrap_zero, hz00, hx₀_eq, hgh0, apmInnerStep_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [θ, η, W, x₀, ofAgentRows_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have havg1 : rowAvg (x 1) = WithLp.toLp 2 ![5 / 12] := by
      ext j; fin_cases j
      rw [rowAvg_apply, hx1_eq]
      simp [Fin.sum_univ_two, ofAgentRows_apply]; norm_num
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div]
    constructor
    · rw [havg1, distAvgObj_apply, distAvgObj_apply]
      simp [hn1d]
    · rw [havg1, hx1_eq]
      simp [Fin.sum_univ_two, hn1d]; norm_num

private lemma harmonic_sum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  induction m with
  | zero => simp
  | succ r ih =>
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hr2_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : (((r + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
        Real.log (((r + 1 : ℕ) : ℝ) + 1) - Real.log ((r + 1 : ℕ) : ℝ) := by
      let u : ℝ := (((r + 1 : ℕ) : ℝ) + 1)⁻¹
      have hexp := Real.add_one_le_exp (-u)
      rw [show -u + 1 = ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) by
        dsimp [u]; field_simp [hr2_pos.ne']; ring] at hexp
      have hlog := Real.log_le_log (div_pos hr1_pos hr2_pos) hexp
      rw [Real.log_exp, Real.log_div hr1_pos.ne' hr2_pos.ne'] at hlog
      dsimp [u] at hlog; linarith
    rw [Finset.sum_range_succ, show ((r + 1 + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by
      push_cast; ring]
    linarith [ih (Nat.succ_pos r)]

/-- Horizon-free adaptive inner subgradient-sliding iteration count `⌈(1 - σ₂) / θ_k⌉₊`. -/
def apmAdaptiveInnerSteps (σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((1 - σ₂) / θ k)

theorem apmAdaptiveInnerSteps_def (σ₂ : ℝ) (θ : ℕ → ℝ) :
    apmAdaptiveInnerSteps σ₂ θ = fun k ↦ Nat.ceil ((1 - σ₂) / θ k) := by rfl

@[simp, grind =]
theorem apmAdaptiveInnerSteps_apply (σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    apmAdaptiveInnerSteps σ₂ θ k = Nat.ceil ((1 - σ₂) / θ k) := by rfl

/-- Horizon-free adaptive inner step size
`θ_k √(1 - σ₂) / (M * apmAdaptiveInnerSteps σ₂ θ k)`. -/
def apmAdaptiveEta (M σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  θ k * Real.sqrt (1 - σ₂) / (M * (apmAdaptiveInnerSteps σ₂ θ k : ℝ))

theorem apmAdaptiveEta_def (M σ₂ : ℝ) (θ : ℕ → ℝ) :
    apmAdaptiveEta M σ₂ θ =
      fun k ↦ θ k * Real.sqrt (1 - σ₂) / (M * (apmAdaptiveInnerSteps σ₂ θ k : ℝ)) := by rfl

@[simp, grind =]
theorem apmAdaptiveEta_apply (M σ₂ : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    apmAdaptiveEta M σ₂ θ k =
      θ k * Real.sqrt (1 - σ₂) / (M * (apmAdaptiveInnerSteps σ₂ θ k : ℝ)) := by rfl

/-- Whenever `(1 - σ₂) / θ_k` equals an exact natural number `T_k` with `0 < θ_k` and `σ₂ < 1`,
`apmAdaptiveInnerSteps σ₂ θ k = T_k` and `apmAdaptiveEta M σ₂ θ k = θ_k^2 / (M √(1 - σ₂))`
without integer-ceiling rounding. -/
theorem apmAdaptiveSchedule_of_eq_natCast {T_k : ℕ} {M σ₂ : ℝ} (hσ₂ : σ₂ < 1)
    {θ : ℕ → ℝ} {k : ℕ} (hθk : 0 < θ k) (hTk : (1 - σ₂) / θ k = (T_k : ℝ)) :
    apmAdaptiveInnerSteps σ₂ θ k = T_k ∧
      apmAdaptiveEta M σ₂ θ k = θ k ^ 2 / (M * Real.sqrt (1 - σ₂)) := by
  have hceil : apmAdaptiveInnerSteps σ₂ θ k = T_k := by
    rw [apmAdaptiveInnerSteps_apply, hTk, Nat.ceil_natCast]
  refine ⟨hceil, ?_⟩
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hσ₂
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  rw [apmAdaptiveEta_apply, hceil, ← hTk]
  by_cases hM0 : M = 0
  · subst hM0; simp
  · have hd1 : M * ((1 - σ₂) / θ k) ≠ 0 := mul_ne_zero hM0 (div_pos hgap_pos hθk).ne'
    rw [div_eq_div_iff hd1 (mul_ne_zero hM0 hsqrt_pos.ne')]
    have hsq : Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂) = 1 - σ₂ := Real.mul_self_sqrt hgap_pos.le
    have hdiv : θ k * ((1 - σ₂) / θ k) = 1 - σ₂ := mul_div_cancel₀ _ hθk.ne'
    calc θ k * Real.sqrt (1 - σ₂) * (M * Real.sqrt (1 - σ₂))
        = θ k * M * (Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂)) := by ring
      _ = θ k * M * (1 - σ₂) := by rw [hsq]
      _ = θ k * M * (θ k * ((1 - σ₂) / θ k)) := by rw [hdiv]
      _ = θ k ^ 2 * (M * ((1 - σ₂) / θ k)) := by ring

/-- Repaired horizon-free adaptive outer convergence rate (`1 + log K` factor, Corollary 1,
`APM.tex:832–842`) for any coupled subgradient-sliding trajectory `IsAPMTrajectory` satisfying
`θ_k / (η_k T_k) = M / √(1 - σ₂(W))` and `(1 - σ₂(W)) / θ_k ≤ T_k` across the first `K` outer
iterations. -/
theorem apm_adaptive_rates {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ R₁ R₂ : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hβ₀ : β₀ = max M L / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hθ_rec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) = 1 / θ k)
    (hϑ : ∀ k, ϑ k = θ k)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (htraj : IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh)
    (hx₀ : ∀ i, ‖agentRow (x 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2)
    (hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) =
      M / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    (hT_ge : ∀ k < K,
      (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm) / θ k ≤ (T k : ℝ)) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ * (1 + Real.log (K : ℝ)) / (K : ℝ)) *
          (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 * (1 + Real.log (K : ℝ)) / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 := by
  dsimp only
  let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
  have hθ : ∀ k, θ k = (k + 1 : ℝ)⁻¹ := (apmTheta_recurrence_iff θ).mp ⟨hθ0, hθ_pos, hθ_rec⟩
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hgossip.secondSingularValue_lt_one
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  have hβ₀_pos : 0 < β₀ := by
    rw [hβ₀]; exact div_pos (lt_of_lt_of_le hM (le_max_left M L)) hsqrt_pos
  have hΛ_ge1 : 1 ≤ 1 + Real.log (K : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hK : (1 : ℝ) ≤ K)]
  have hfeas : gossipSqrt W * consensusMat m xStar₀ = 0 :=
    gossipSqrt_mul_consensusMat hgossip.isNetworkWeightMatrix xStar₀
  have hη_div_le : ∀ j < K, η j / θ j ≤ θ j / (M * Real.sqrt (1 - σ₂)) := fun j hj ↦ by
    have hθj_pos : 0 < θ j := hθ_pos j
    have hTj_pos : (0 : ℝ) < T j := lt_of_lt_of_le (div_pos hgap_pos hθj_pos) (hT_ge j hj)
    have hsch : θ j / (η j * (T j : ℝ)) = M / Real.sqrt (1 - σ₂) := hsched j hj
    have hη_pos : 0 < η j := by
      have hp : 0 < θ j / (η j * (T j : ℝ)) := by rw [hsch]; positivity
      have hden_pos : 0 < η j * (T j : ℝ) := by
        by_contra hle; push Not at hle
        linarith [div_nonpos_of_nonneg_of_nonpos hθj_pos.le hle]
      exact pos_of_mul_pos_left hden_pos hTj_pos.le
    have hcross := (div_eq_div_iff (mul_ne_zero hη_pos.ne' hTj_pos.ne') hsqrt_pos.ne').mp hsch
    have hη_eq : η j / θ j = Real.sqrt (1 - σ₂) / (M * (T j : ℝ)) :=
      (div_eq_div_iff hθj_pos.ne' (mul_ne_zero hM.ne' hTj_pos.ne')).mpr
        (by linear_combination -hcross)
    rw [hη_eq]
    calc Real.sqrt (1 - σ₂) / (M * (T j : ℝ))
        ≤ Real.sqrt (1 - σ₂) / (M * ((1 - σ₂) / θ j)) :=
          div_le_div_of_nonneg_left hsqrt_pos.le
            (mul_pos hM (div_pos hgap_pos hθj_pos))
            (mul_le_mul_of_nonneg_left (hT_ge j hj) hM.le)
      _ = θ j / (M * Real.sqrt (1 - σ₂)) := by
          rw [div_eq_div_iff (mul_ne_zero hM.ne' (div_pos hgap_pos hθj_pos).ne')
            (mul_ne_zero hM.ne' hsqrt_pos.ne')]
          have hsq : Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂) = 1 - σ₂ :=
            Real.mul_self_sqrt hgap_pos.le
          have hdiv : θ j * ((1 - σ₂) / θ j) = 1 - σ₂ := mul_div_cancel₀ _ hθj_pos.ne'
          calc Real.sqrt (1 - σ₂) * (M * Real.sqrt (1 - σ₂))
              = M * (Real.sqrt (1 - σ₂) * Real.sqrt (1 - σ₂)) := by ring
            _ = M * (1 - σ₂) := by rw [hsq]
            _ = M * (θ j * ((1 - σ₂) / θ j)) := by rw [hdiv]
            _ = θ j * (M * ((1 - σ₂) / θ j)) := by ring
  have htel : ∀ lamStar : Matrix (Fin m) (Fin n) ℝ, ∀ k ≤ K,
      apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar k ≤
        apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar 0 +
          2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * (1 + Real.log (K : ℝ)) := by
    intro lamStar k hk
    have h1 := apmLyapunov_prefix_telescope hgossip hM hβ₀_pos hf hh hfeas lamStar hθ hϑ htraj
      hsched k hk
    have hharm := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun _ _ _ ↦ by positivity).trans (harmonic_sum_le_one_add_log hK)
    have hsum_le : ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2 * η j / θ j) ≤
        2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * (1 + Real.log (K : ℝ)) := by
      calc ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2 * η j / θ j)
          = ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2) * (η j / θ j) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j ∈ Finset.range k,
              (2 * (m : ℝ) * M ^ 2) * (θ j / (M * Real.sqrt (1 - σ₂))) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (hη_div_le j ((Finset.mem_range.mp hj).trans_le hk)) (by positivity)
        _ = (2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂))) *
              ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hθ j]; field_simp [hM.ne', hsqrt_pos.ne']
        _ ≤ 2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * (1 + Real.log (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
    linarith
  have hrates := apm_rates_of_lyapunov_factor hm hK hgossip hL hM hR₁ hR₂ hΛ_ge1 hβ₀ hf hh hmin
    hθ hϑ hx₀ hg₀ htel
  exact ⟨hrates.1, hrates.2.2⟩

/-- Closed-loop adaptive-schedule convergence rates (`1 + log K` factor, Corollary 1,
`APM.tex:832–842`) and cumulative inner subgradient evaluation bound for `apmTrajectory` under
`apmAdaptiveInnerSteps` and `apmAdaptiveEta`. -/
theorem apm_adaptive_trajectory_rates {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M R₁ R₂ : ℝ} (hL : 0 < L) (hM : 0 < M) (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    (hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {x₀ : Matrix (Fin m) (Fin n) ℝ}
    (hx₀ : ∀ i, ‖agentRow x₀ i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let β₀ := max M L / Real.sqrt (1 - σ₂)
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := apmAdaptiveInnerSteps σ₂ θ
    let η : ℕ → ℝ := apmAdaptiveEta M σ₂ θ
    let x := (apmTrajectory g subgrad W L β₀ θ θ η T x₀).1
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ * (1 + Real.log (K : ℝ)) / (K : ℝ)) *
          (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 * (1 + Real.log (K : ℝ)) / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 ∧
      ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ) ≤
        (1 - σ₂) * ((K : ℝ) * ((K : ℝ) + 1) / 2) + (K : ℝ) := by
  dsimp only
  let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
  let β₀ := max M L / Real.sqrt (1 - σ₂)
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  let T : ℕ → ℕ := apmAdaptiveInnerSteps σ₂ θ
  let η : ℕ → ℝ := apmAdaptiveEta M σ₂ θ
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hgossip.secondSingularValue_lt_one
  have hsqrt_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by dsimp [θ]; positivity
  have hθ_rec_pair := (apmTheta_recurrence_iff θ).mpr (fun _ ↦ rfl)
  have hT_ge1 : ∀ k, 1 ≤ T k := fun k ↦ by
    dsimp [T]; rw [apmAdaptiveInnerSteps_apply]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hgap_pos (hθ_pos k))).ne'
  have hT_ge : ∀ k, (1 - σ₂) / θ k ≤ (T k : ℝ) := fun k ↦ by
    dsimp [T]; rw [apmAdaptiveInnerSteps_apply]; exact Nat.le_ceil _
  let traj := apmTrajectory g subgrad W L β₀ θ θ η T x₀
  have htraj : IsAPMTrajectory g h W L β₀ θ θ η T traj.1 traj.2.1 traj.2.2 :=
    isAPMTrajectory_apmTrajectory g subgrad h hsub W L β₀ θ θ η hT_ge1 x₀
  have hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂) := fun k _ ↦ by
    have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr (hT_ge1 k)
    have hθk_ne : θ k ≠ 0 := (hθ_pos k).ne'
    dsimp [η, T] at hTk_pos ⊢
    rw [apmAdaptiveEta_apply]
    field_simp [hθk_ne, hM.ne', hsqrt_pos.ne', hTk_pos.ne']
  have hx0_traj : ∀ i, ‖agentRow (traj.1 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2 := by
    simpa [traj, apmTrajectory_x_zero] using hx₀
  obtain ⟨hobj, hcons⟩ := apm_adaptive_rates hm hK hgossip hL hM hR₁ hR₂ rfl hf hh hmin
    hθ_rec_pair.1 hθ_pos hθ_rec_pair.2.2 (fun _ ↦ rfl) htraj hx0_traj hg₀ hsched
    (fun k _ ↦ hT_ge k)
  have harith : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsubgrad_cnt : ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ) ≤
      (1 - σ₂) * ((K : ℝ) * ((K : ℝ) + 1) / 2) + (K : ℝ) := by
    have htk_ub : ∀ k, (T k : ℝ) ≤ (1 - σ₂) * ((k : ℝ) + 1) + 1 := fun k ↦ by
      dsimp [T]; rw [apmAdaptiveInnerSteps_apply, show (1 - σ₂) / θ k = (1 - σ₂) * ((k : ℝ) + 1) by
        dsimp [θ]; rw [div_inv_eq_mul]]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    calc ((∑ k ∈ Finset.range K, T k : ℕ) : ℝ)
        = ∑ k ∈ Finset.range K, (T k : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ k ∈ Finset.range K, ((1 - σ₂) * ((k : ℝ) + 1) + 1) :=
          Finset.sum_le_sum fun k _ ↦ htk_ub k
      _ = (1 - σ₂) * (∑ k ∈ Finset.range K, ((k : ℝ) + 1)) + (K : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
      _ = (1 - σ₂) * ((K : ℝ) * ((K : ℝ) + 1) / 2) + (K : ℝ) := by rw [harith K]
  exact ⟨hobj, hcons, hsubgrad_cnt⟩

end AdaptiveScheduleRates

/-! ### 3. Multi-Agent Intended-Domain Joint Non-Vacuity -/

section IntendedDomainNonVacuity

private lemma hasGradientAt_half_norm_sq_add_inner {n : ℕ} (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪b, u⟫_ℝ)
      (x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x)).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪b, u⟫_ℝ) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have hsum := h1.add h2
  have hfn : ((fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u - 0‖ ^ 2) +
      fun u ↦ ⟪b, u⟫_ℝ) = fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪b, u⟫_ℝ := by
    ext u; simp
  have hclm : (1 / 2 : ℝ) • innerSL ℝ ((2 : ℝ) • (x - 0)) + innerSL ℝ b = innerSL ℝ (x + b) := by
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, sub_zero, inner_add_left,
      inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  change HasFDerivAt ((fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u - 0‖ ^ 2) +
    fun u ↦ ⟪b, u⟫_ℝ) _ x at hsum
  rwa [hfn, hclm] at hsum

/-- Joint intended-domain non-vacuity witness on `m = 3` agents in `EuclideanSpace ℝ (Fin 2)` over
the connected graph `⊤` with gossip weight matrix `W = (1 / 2) I + (1 / 6) 1 1^T`, exhibiting
`σ₂(W) = 1 / 2 ∈ (0, 1)`, curved smooth costs `f_i` with `0 < L`, `aggSmoothGrad g xStar ≠ 0`,
and `0 < R₂`, nonsmooth `2`-Lipschitz regularizer `h_i(u) = 2 ‖u‖` (`0 < M`), non-consensus
initial matrix `x₀` (`Π x₀ ≠ 0`, `1 ≤ R₁`), and explicit subgradient selector `subgrad` jointly
inhabiting both the fixed-horizon and repaired adaptive-schedule convergence theorems. -/
theorem apm_intended_domain_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let W : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1 + (1 / 6 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 0]
      else if i = 1 then WithLp.toLp 2 ![-1, 0]
      else 0
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i u ↦ u + b i
    let h : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ 2 * ‖u‖
    let subgrad : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ if u = 0 then 0 else (2 / ‖u‖) • u
    let F : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i u ↦ f i u + h i u
    let x₀ : Matrix (Fin 3) (Fin 2) ℝ := ofAgentRows fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 0]
      else if i = 1 then WithLp.toLp 2 ![0, 1]
      else 0
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      let β₀ := max (2 : ℝ) 1 / Real.sqrt (1 - σ₂)
      let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
      σ₂ = 1 / 2 ∧ 0 < σ₂ ∧ σ₂ < 1 ∧
      IsSmoothStronglyConvexFamily 0 1 f g ∧
      IsConvexLipschitzFamily 2 h ∧
      (∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u) ∧
      IsMinOn (distAvgObj F) Set.univ 0 ∧
      aggSmoothGrad g (consensusMat 3 0) ≠ 0 ∧
      Matrix.consensusProjMatrix (Fin 3) * x₀ ≠ 0 ∧
      (∀ i, ‖agentRow x₀ i - 0‖ ^ 2 ≤ (1 : ℝ) ^ 2) ∧
      (∀ i, ‖g i 0‖ ^ 2 ≤ (1 : ℝ) ^ 2) ∧
      ∀ K : ℕ, 1 ≤ K →
        let xFix := (apmTrajectory g subgrad W 1 β₀ θ θ
          (apmFixedEta K 2 σ₂ θ) (fun _ ↦ apmFixedInnerSteps K σ₂) x₀).1
        let xAdap := (apmTrajectory g subgrad W 1 β₀ θ θ
          (apmAdaptiveEta 2 σ₂ θ) (apmAdaptiveInnerSteps σ₂ θ) x₀).1
        distAvgObj F (rowAvg (xFix K)) - distAvgObj F 0 ≤
            (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (1 + 1 / 1) ^ 2 ∧
          distAvgObj F (rowAvg (xAdap K)) - distAvgObj F 0 ≤
            (β₀ * (1 + Real.log (K : ℝ)) / (K : ℝ)) *
              (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (1 + 1 / 1) ^ 2 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let W : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1 + (1 / 6 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then WithLp.toLp 2 ![1, 0]
    else if i = 1 then WithLp.toLp 2 ![-1, 0]
    else 0
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i u ↦ u + b i
  let h : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ 2 * ‖u‖
  let subgrad : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ u ↦ if u = 0 then 0 else (2 / ‖u‖) • u
  let F : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i u ↦ f i u + h i u
  let x₀ : Matrix (Fin 3) (Fin 2) ℝ := ofAgentRows fun i ↦
    if i = 0 then WithLp.toLp 2 ![1, 0]
    else if i = 1 then WithLp.toLp 2 ![0, 1]
    else 0
  have hsym : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hsupp : ∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [W, G] <;> norm_num
  have hpsd : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ W := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWh fun z ↦ ?_
    rw [star_trivial]
    have hq : z ⬝ᵥ (W *ᵥ z) =
        (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + (1 / 6 : ℝ) * (z 0 + z 1 + z 2) ^ 2 := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hq]; positivity
  have hle1 : W ≤ 1 := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub hWh) fun z ↦ ?_
    rw [star_trivial]
    have hq : z ⬝ᵥ ((1 - W) *ᵥ z) =
        (1 / 6 : ℝ) * ((z 0 - z 1) ^ 2 + (z 1 - z 2) ^ 2 + (z 2 - z 0) ^ 2) := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hq]; positivity
  have hone : W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hnet : IsNetworkWeightMatrix G W := ⟨hsym, hsupp, hpsd, hle1, hone⟩
  have hnonneg : ∀ i j, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hg : IsGossipWeightMatrix G W (by decide) :=
    isGossipWeightMatrix_of_nonneg (by decide) SimpleGraph.connected_top hnet hnonneg
  have hσ₂_eq : secondSingularValue hg.isNetworkWeightMatrix.1 (by decide) = 1 / 2 := by
    let hWh' := Matrix.isHermitian_iff_isSymm.mpr hg.isNetworkWeightMatrix.1
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    let v : Fin 3 → ℝ := ⇑(hWh'.eigenvectorBasis (e ⟨1, by simp⟩))
    let lam := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
    have heig : hWh'.eigenvalues (e ⟨1, by simp⟩) = lam := by
      dsimp [lam]; rw [secondSingularValue_def]
      exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh' ⟨1, by simp⟩
    have hWv : W *ᵥ v = lam • v := by rw [← heig]; exact hWh'.mulVec_eigenvectorBasis _
    have hvn : v ⬝ᵥ v = 1 := by
      have h1 := hWh'.eigenvectorBasis.inner_eq_one (e ⟨1, by simp⟩)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have hmin_poly : (W - 1) * (W - (1 / 2 : ℝ) • 1) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    have hzero_v : ((W - 1) * (W - (1 / 2 : ℝ) • 1)) *ᵥ v = 0 := by
      rw [hmin_poly, Matrix.zero_mulVec]
    have hw1 : (W - (1 / 2 : ℝ) • 1) *ᵥ v = (lam - 1 / 2) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, ← one_smul ℝ v,
        ← sub_smul]
    have hexp_v : ((W - 1) * (W - (1 / 2 : ℝ) • 1)) *ᵥ v =
        ((lam - 1) * (lam - 1 / 2)) • v := by
      rw [← Matrix.mulVec_mulVec, hw1, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
        hWv]
      ext k; simp; ring
    rw [hexp_v] at hzero_v
    have hdot := congrArg (v ⬝ᵥ ·) hzero_v
    simp only [dotProduct_smul, smul_eq_mul, hvn, mul_one, dotProduct_zero] at hdot
    have hlt1 : lam < 1 := hg.secondSingularValue_lt_one
    rcases mul_eq_zero.mp hdot with h1 | h2 <;> linarith
  have hf : IsSmoothStronglyConvexFamily 0 1 f g := by
    refine (isSmoothStronglyConvexFamily_iff_quadratic_bounds le_rfl zero_le_one
      (fun i x ↦ hasGradientAt_half_norm_sq_add_inner (b i) x)
      (fun i x y ↦ by rw [add_sub_add_right_eq_sub, one_mul])).mpr ⟨?_, ?_⟩
    · intro i x y
      have hid : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
        have h1 := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h1; linarith
      have hin : ⟪x + b i, y - x⟫_ℝ = ⟪x, y - x⟫_ℝ + ⟪b i, y - x⟫_ℝ := inner_add_left _ _ _
      have hb_lin : ⟪b i, x⟫_ℝ + ⟪b i, y - x⟫_ℝ = ⟪b i, y⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
      change (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ + ⟪x + b i, y - x⟫_ℝ + 0 / 2 * ‖y - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪b i, y⟫_ℝ
      linarith
    · intro i x y
      have hid : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
        have h1 := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h1; linarith
      have hin : ⟪x + b i, y - x⟫_ℝ = ⟪x, y - x⟫_ℝ + ⟪b i, y - x⟫_ℝ := inner_add_left _ _ _
      have hb_lin : ⟪b i, x⟫_ℝ + ⟪b i, y - x⟫_ℝ = ⟪b i, y⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      change (1 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪b i, y⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ + ⟪x + b i, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2
      linarith
  have hh : IsConvexLipschitzFamily 2 h := by
    refine ⟨by norm_num, fun _ ↦ (convexOn_norm convex_univ).smul (by norm_num), fun _ u v ↦ ?_⟩
    dsimp [h]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v u) (by norm_num)
  have hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u := by
    intro _ u
    rw [mem_hilbertSubdiff_iff]; intro v; dsimp [subgrad, h]
    split_ifs with hu
    · subst hu; simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [inner_sub_right, inner_smul_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq]
      have hself : 2 / ‖u‖ * ‖u‖ ^ 2 = 2 * ‖u‖ := by field_simp [hu_pos.ne']
      have hcs : 2 / ‖u‖ * ⟪u, v⟫_ℝ ≤ 2 * ‖v‖ := by
        calc 2 / ‖u‖ * ⟪u, v⟫_ℝ
            ≤ 2 / ‖u‖ * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (by positivity)
          _ = 2 * ‖v‖ := by field_simp [hu_pos.ne']
      linarith
  have hb_sum : ∑ i : Fin 3, b i = 0 := by
    ext j; fin_cases j <;> simp [b, Fin.sum_univ_three]
  have hmin : IsMinOn (distAvgObj F) Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro u; rw [distAvgObj_apply, distAvgObj_apply]
    have h0 : ∑ i : Fin 3, F i 0 = 0 := by simp [F, f, h]
    have hu_val : ∑ i : Fin 3, F i u = (3 / 2 : ℝ) * ‖u‖ ^ 2 + 6 * ‖u‖ := by
      simp only [F, f, h, Finset.sum_add_distrib, ← sum_inner, hb_sum, inner_zero_left, add_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [h0, hu_val, mul_zero]; positivity
  have hgStar_ne : aggSmoothGrad g (consensusMat 3 0) ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h0
    simp [aggSmoothGrad_def, g, b] at h00
  have hP_x0_ne : Matrix.consensusProjMatrix (Fin 3) * x₀ ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := (consensusProjMatrix_mul_eq_zero_iff (by decide) x₀).mp h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) hu
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 1 0) hu
    simp [x₀, ofAgentRows_apply, consensusMat_apply] at h00 h10
    linarith
  have hx₀_bd : ∀ i : Fin 3, ‖agentRow x₀ i - 0‖ ^ 2 ≤ (1 : ℝ) ^ 2 := fun i ↦ by
    rw [sub_zero, agentRow_ofAgentRows]
    fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2]
  have hg₀_bd : ∀ i : Fin 3, ‖g i 0‖ ^ 2 ≤ (1 : ℝ) ^ 2 := fun i ↦ by
    dsimp [g]; rw [zero_add]
    fin_cases i <;> simp [b, PiLp.norm_sq_eq_of_L2]
  refine ⟨hg, hσ₂_eq, by rw [hσ₂_eq]; norm_num, by rw [hσ₂_eq]; norm_num,
    hf, hh, hsub, hmin, hgStar_ne, hP_x0_ne, hx₀_bd, hg₀_bd, fun K hK ↦ ?_⟩
  have hfix := (apm_fixed_trajectory_rates (by decide) hK hg zero_lt_one (by norm_num)
    le_rfl zero_le_one hf hh hsub hmin hx₀_bd hg₀_bd).1
  have hadap := (apm_adaptive_trajectory_rates (by decide) hK hg zero_lt_one (by norm_num)
    le_rfl zero_le_one hf hh hsub hmin hx₀_bd hg₀_bd).1
  exact ⟨hfix, hadap⟩

end IntendedDomainNonVacuity

end Papers.arxiv_1810_01053
