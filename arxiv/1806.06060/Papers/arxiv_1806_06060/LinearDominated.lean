module

public import Papers.arxiv_1806_06060.LinearSumming

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Linear `(p, θ, q, ν)`-Dominated Operator Ideals

Formalizes Section 2 (`main.tex:181-211`, Eq. (7), Theorem 2) of
`main.tex` (`arXiv:1806.06060v1`) over a generic scalar field `𝕜` (`[RCLike 𝕜]`): López Molina
and Sánchez Pérez's $(p, \theta, q, \nu)$-dominated operators
$\mathcal{D}_{(p, \theta, q, \nu)}(E, F)$ (`IsLinearDominated`, `linearDominatedNorm`), their
four-way characterization and exact `sInf` norm identities (`linearDominated_tfae`,
`linearDominatedNorm_eq_sInf_measure`, `linearDominatedNorm_eq_sInf_seq`, plus infimum attainment),
the $\theta = \nu = 0$ specialization recovering $[\mathcal{D}_{(p, q)}, D_{(p, q)}]$
(`isLinearDominated_zero_iff`, `linearDominatedNorm_zero_eq`), and `linearDominatedOperatorIdeal`.

## Main declarations

- `IsLinearDominatedFactor`, `IsLinearDominated`, `linearDominatedValueSet`, `linearDominatedNorm`.
- `IsLinearDominatedMeasureWith`, `IsLinearDominatedSeqWith`, `IsLinearDominatedFactorization`.
- `linearDominated_tfae`, `linearDominatedNorm_eq_sInf_measure`, `linearDominatedNorm_eq_sInf_seq`,
  `isLinearDominatedSeqWith_linearDominatedNorm`,
  `isLinearDominatedMeasureWith_linearDominatedNorm`.
- `isLinearDominated_zero_iff`, `linearDominatedNorm_zero_eq`, `norm_le_linearDominatedNorm`,
  `linearDominatedOperatorIdeal`.

## Formalization notes

- In Theorem 2 item `(4)` (`main.tex:206`), the domain typos $A \in (\Pi_p)_\theta(X, G)$,
  $B \in \mathfrak{L}(E, F)$ and double-dual typo $B^* \in (\Pi_q)_\nu^{\mathrm{dual}}(F^*, G^*)$
  are formalized with the intended factorization $A \in (\Pi_p)_\theta(E, G)$,
  $B \in \mathfrak{L}(G, F)$, $B^* \in (\Pi_q)_\nu(F^*, G^*)$, and $T = B \circ A$ in
  `IsLinearDominatedFactorization`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Definitions and basic properties of $\mathcal{D}_{(p, \theta, q, \nu)}$ -/

/-- Admissible domination factor (Eq. (7) `main.tex:181-185`). -/
def IsLinearDominatedFactor (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) (G H : BanachSpace 𝕜) (S : E →L[𝕜] G) (R : F.dual →L[𝕜] H) (C : ℝ) : Prop :=
  S.summingENorm (expOfReal p) ≠ ∞ ∧ R.summingENorm (expOfReal q) ≠ ∞ ∧ 0 < C ∧
    ∀ (x : E) (b : F.dual),
      ‖b (T x)‖ ≤ C * ‖x‖ ^ θ * ‖S x‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν)

/-- Membership predicate for $\mathcal{D}_{(p, \theta, q, \nu)}(E, F)$ (`main.tex:181-187`,
Eq. (7)). -/
def IsLinearDominated (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  ∃ (G H : BanachSpace 𝕜) (S : E →L[𝕜] G) (R : F.dual →L[𝕜] H) (C : ℝ),
    IsLinearDominatedFactor p θ q ν T G H S R C

/-- Admissible factor values $C \pi_p(S)^{1-\theta} \pi_q(R)^{1-\nu}$ (`main.tex:187`). -/
def linearDominatedValueSet (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Set ℝ :=
  {v : ℝ | ∃ (G H : BanachSpace 𝕜) (S : E →L[𝕜] G) (R : F.dual →L[𝕜] H) (C : ℝ),
    IsLinearDominatedFactor p θ q ν T G H S R C ∧
      v = C * (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)}

/-- The $(p, \theta, q, \nu)$-dominated quasi-norm $D_{(p, \theta, q, \nu)}(T)$
(`main.tex:187`). -/
def linearDominatedNorm (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : ℝ :=
  sInf (linearDominatedValueSet p θ q ν T)

private lemma linearDominatedValueSet_bddBelow (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : BddBelow (linearDominatedValueSet p θ q ν T) := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, _, _, _, _, ⟨_, _, hC, -⟩, rfl⟩; positivity

/-- Nonnegativity `0 ≤ linearDominatedNorm p θ q ν T`. -/
theorem linearDominatedNorm_nonneg (p θ q ν : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : 0 ≤ linearDominatedNorm p θ q ν T :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, ⟨_, _, hC, _⟩, hv⟩ ↦ by rw [hv]; positivity

/-- Any admissible factor bounds `linearDominatedNorm p θ q ν T` from above. -/
theorem linearDominatedNorm_le_of_factor {p θ q ν C : ℝ} {𝕜 : Type} [RCLike 𝕜]
    {E F G H : BanachSpace 𝕜} {T : E →L[𝕜] F} {S : E →L[𝕜] G} {R : F.dual →L[𝕜] H}
    (hf : IsLinearDominatedFactor p θ q ν T G H S R C) :
    linearDominatedNorm p θ q ν T ≤
      C * (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) :=
  csInf_le (linearDominatedValueSet_bddBelow p θ q ν T) ⟨G, H, S, R, C, hf, rfl⟩

/-- Greatest-lower-bound characterization of `c ≤ linearDominatedNorm p θ q ν T` when `hT` holds. -/
theorem le_linearDominatedNorm_iff {p θ q ν c : ℝ} {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    {T : E →L[𝕜] F} (hT : IsLinearDominated p θ q ν T) :
    c ≤ linearDominatedNorm p θ q ν T ↔
      ∀ (G H : BanachSpace 𝕜) (S : E →L[𝕜] G) (R : F.dual →L[𝕜] H) (C : ℝ),
        IsLinearDominatedFactor p θ q ν T G H S R C →
          c ≤ C * (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
            (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) := by
  obtain ⟨G₀, H₀, S₀, R₀, C₀, hf₀⟩ := hT
  rw [linearDominatedNorm, le_csInf_iff (linearDominatedValueSet_bddBelow p θ q ν T)
    ⟨_, G₀, H₀, S₀, R₀, C₀, hf₀, rfl⟩]
  exact ⟨fun h G H S R C hf ↦ h _ ⟨G, H, S, R, C, hf, rfl⟩,
    fun h _ ⟨G, H, S, R, C, hf, hv⟩ ↦ hv ▸ h G H S R C hf⟩

/-- Condition `(2)` of Theorem 2 (`main.tex:197-200`) with constant `C ≥ 0`. -/
def IsLinearDominatedMeasureWith (p θ q ν C : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  0 ≤ C ∧ ∃ (μ : Measure (DualUnitBall E)) (τ : Measure (DualUnitBall F.dual)),
    IsProbabilityMeasure μ ∧ μ.Regular ∧ IsProbabilityMeasure τ ∧ τ.Regular ∧
    ∀ (x : E) (b : F.dual), ‖b (T x)‖ ≤ C *
      (∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) *
      (∫ bss : DualUnitBall F.dual,
        (‖bss b‖ ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ) ^ ((1 - ν) / q)

/-- Condition `(3)` of Theorem 2 (`main.tex:201-205`) with constant `C ≥ 0` and exponent `r'`. -/
def IsLinearDominatedSeqWith (p θ q ν r' C : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → E) (b : Fin m → F.dual),
    seqLpNorm (ENNReal.ofReal r') (fun j ↦ b j (T (x j))) ≤
      C * linearDeltaNorm p θ x * linearDeltaNorm q ν b

/-- Condition `(4)` of Theorem 2 (`main.tex:206`): $T = B \circ A$ with
$A \in (\Pi_p)_\theta(E, G)$ and $B^* \in (\Pi_q)_\nu(F^*, G^*)$. -/
def IsLinearDominatedFactorization (p θ q ν : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  ∃ (G : BanachSpace 𝕜) (A : E →L[𝕜] G) (B : G →L[𝕜] F),
    ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).mem A ∧
    ((pSummingLinearIdeal 𝕜 (expOfReal q)).interp ν hν0 hν1).mem
      (E := F.dual) (F := G.dual) (dualAdj B) ∧
    T = B.comp A

/-! ### 2. Four-way characterization and exact `sInf` norm identities (`main.tex:191-211`) -/

private def fromSeminormComplL {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (N₀ : Seminorm 𝕜 E)
    (T : E →L[𝕜] F) (hT : ∀ x : E, ‖T x‖ ≤ N₀ x) : seminormComplSpace N₀ →L[𝕜] F :=
  (LinearMap.mkContinuous
    ({ toFun := fun y : SeminormCopy N₀ ↦ T y.val
       map_add' := fun _ _ ↦ map_add T _ _
       map_smul' := fun _ _ ↦ map_smul T _ _ } : SeminormCopy N₀ →ₗ[𝕜] F)
    1 fun y ↦ by rw [one_mul]; exact hT y.val).fromCompletion

private lemma fromSeminormComplL_comp_toSeminormComplL {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (N₀ : Seminorm 𝕜 E) (T : E →L[𝕜] F) (hT : ∀ x : E, ‖T x‖ ≤ N₀ x) {M : ℝ}
    (hbound : ∀ x : E, N₀ x ≤ M * ‖x‖) :
    (fromSeminormComplL N₀ T hT).comp (toSeminormComplL N₀ hbound) = T := by
  ext x; unfold fromSeminormComplL
  change ((LinearMap.mkContinuous _ 1 _) : SeminormCopy N₀ →L[𝕜] F).fromCompletion
    (toSeminormComplL N₀ hbound x : UniformSpace.Completion (SeminormCopy N₀)) = T x
  rw [toSeminormComplL_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

private lemma norm_dualAdj_fromSeminormComplL_le {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (N₀ : Seminorm 𝕜 E) (T : E →L[𝕜] F) (hT : ∀ x : E, ‖T x‖ ≤ N₀ x) (b : F.dual) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x : E, ‖b (T x)‖ ≤ K * N₀ x) :
    ‖dualAdj (fromSeminormComplL N₀ T hT) b‖ ≤ K := by
  refine (dualAdj (fromSeminormComplL N₀ T hT) b).opNorm_le_bound hK fun g ↦ ?_
  change ‖b (fromSeminormComplL N₀ T hT g)‖ ≤ K * ‖g‖
  induction g using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih y =>
    unfold fromSeminormComplL
    change ‖b (((LinearMap.mkContinuous _ 1 _) : SeminormCopy N₀ →L[𝕜] F).fromCompletion
      (y : UniformSpace.Completion (SeminormCopy N₀)))‖ ≤
      K * ‖(y : UniformSpace.Completion (SeminormCopy N₀))‖
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact hb y.val

private lemma deltaIntegral_le_norm {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {p θ : ℝ}
    (hp : 1 ≤ p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (μ : Measure (DualUnitBall E))
    [IsProbabilityMeasure μ] (x : E) :
    (∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) ≤
      ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  rw [integral_evalDualDeltaRpow_eq hp hθ1 μ x]
  have hint : Integrable (fun a : DualUnitBall E ↦ ‖a x‖ ^ p) μ :=
    (evalDualRpow x hp0.le).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : ∫ a : DualUnitBall E, ‖a x‖ ^ p ∂μ ≤ ‖x‖ ^ p :=
    (integral_mono hint (integrable_const (‖x‖ ^ p)) fun a ↦
      Real.rpow_le_rpow (norm_nonneg _) (a.norm_apply_le x) hp0.le).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    hle (div_pos h1θ hp0).le) (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul (norm_nonneg x), show p * ((1 - θ) / p) = 1 - θ by field_simp,
        ← Real.rpow_add_of_nonneg (norm_nonneg x) h1θ.le hθ0, sub_add_cancel, Real.rpow_one]

private lemma measureWith_of_linearDominatedFactor {p θ q ν : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1) {𝕜 : Type} [RCLike 𝕜] {E F G H : BanachSpace 𝕜}
    {T : E →L[𝕜] F} {S : E →L[𝕜] G} {R : F.dual →L[𝕜] H} {C : ℝ}
    (hf : IsLinearDominatedFactor p θ q ν T G H S R C) :
    IsLinearDominatedMeasureWith p θ q ν
      (C * (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)) T := by
  obtain ⟨hS, hR, hC, hdom⟩ := hf
  obtain ⟨μ, hμ, hμr, hSμ⟩ := exists_dualUnitBall_measure_of_summingENorm_ne_top
    (expOfReal_ne_top p) hS
  obtain ⟨τ, hτ, hτr, hRτ⟩ := exists_dualUnitBall_measure_of_summingENorm_ne_top
    (expOfReal_ne_top q) hR
  refine ⟨by positivity, μ, τ, hμ, hμr, hτ, hτr, fun x b ↦ ?_⟩
  rw [integral_evalDualDeltaRpow_eq hp hθ1 μ x, integral_evalDualDeltaRpow_eq hq hν1 τ b]
  have hrpow {u K I s t : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (hI : 0 ≤ I) (ht : 0 ≤ t)
      (hle : u ≤ K * I ^ (1 / s)) : u ^ t ≤ K ^ t * I ^ (t / s) :=
    (Real.rpow_le_rpow hu hle ht).trans_eq <| by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hI _), ← Real.rpow_mul hI, one_div_mul_eq_div]
  have h1 := hrpow (norm_nonneg _) ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ by positivity)
    (sub_pos.2 hθ1).le (toReal_expOfReal hp ▸ hSμ x)
  have h2 := hrpow (norm_nonneg _) ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ by positivity)
    (sub_pos.2 hν1).le (toReal_expOfReal hq ▸ hRτ b)
  exact (hdom x b).trans <| (le_of_eq (by ring :
    C * ‖x‖ ^ θ * ‖S x‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) =
      C * ‖x‖ ^ θ * ‖b‖ ^ ν * (‖S x‖ ^ (1 - θ) * ‖R b‖ ^ (1 - ν)))).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
      (by positivity)).trans_eq (by ring)

private lemma exists_linearDominatedFactor_of_measureWith {p θ q ν C : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    {T : E →L[𝕜] F} (hm : IsLinearDominatedMeasureWith p θ q ν C T) :
    ∃ (G H : BanachSpace 𝕜) (S : E →L[𝕜] G) (R : F.dual →L[𝕜] H) (C' : ℝ),
      IsLinearDominatedFactor p θ q ν T G H S R C' ∧
      C' * (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) ≤ C := by
  obtain ⟨hC, μ, τ, hμ, -, hτ, -, hdom⟩ := hm
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  rcases hC.eq_or_lt with rfl | hC_pos
  · exact ⟨scalarBanach 𝕜, scalarBanach 𝕜, 0, 0, 1, ⟨by simp, by simp, one_pos, fun x b ↦
      (hdom x b).trans (by simp [Real.zero_rpow h1θ.ne'])⟩, by simp [Real.zero_rpow h1θ.ne']⟩
  · set pE := expOfReal p; set qE := expOfReal q
    let S := evalDualLp E pE μ; let R := evalDualLp F.dual qE τ
    have hSp_le : (S.summingENorm pE).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (summingENorm_evalDualLp_le_one E pE μ)
    have hRq_le : (R.summingENorm qE).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (summingENorm_evalDualLp_le_one F.dual qE τ)
    refine ⟨BanachSpace.of 𝕜 (Lp 𝕜 pE μ), BanachSpace.of 𝕜 (Lp 𝕜 qE τ), S, R, C,
      ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (summingENorm_evalDualLp_le_one E pE μ),
       ne_top_of_le_ne_top ENNReal.one_ne_top (summingENorm_evalDualLp_le_one F.dual qE τ),
       hC_pos, fun x b ↦ ?_⟩, ?_⟩
    · have h := hdom x b
      rw [integral_evalDualDeltaRpow_eq hp hθ1 μ x, integral_evalDualDeltaRpow_eq hq hν1 τ b] at h
      refine h.trans_eq ?_
      rw [show ‖S x‖ = (∫ a : DualUnitBall E, ‖a x‖ ^ p ∂μ) ^ (1 / p) by
            simpa [S, pE, toReal_expOfReal hp] using norm_evalDualLp_apply (expOfReal_ne_top p) μ x,
          show ‖R b‖ = (∫ bss : DualUnitBall F.dual, ‖bss b‖ ^ q ∂τ) ^ (1 / q) by
            simpa [R, qE, toReal_expOfReal hq] using
              norm_evalDualLp_apply (expOfReal_ne_top q) τ b,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          one_div_mul_eq_div, one_div_mul_eq_div]; ring
    · exact (mul_le_of_le_one_right (by positivity)
        ((Real.rpow_le_rpow ENNReal.toReal_nonneg hRq_le h1ν.le).trans_eq (Real.one_rpow _))).trans
        (mul_le_of_le_one_right hC_pos.le
          ((Real.rpow_le_rpow ENNReal.toReal_nonneg hSp_le h1θ.le).trans_eq (Real.one_rpow _)))

private lemma factorization_of_measureWith {p θ q ν C : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hm : IsLinearDominatedMeasureWith p θ q ν C T) :
    IsLinearDominatedFactorization p θ q ν hθ0 hθ1 hν0 hν1 T := by
  obtain ⟨hC, μ, τ, hμ, -, hτ, -, hdom⟩ := hm; rcases hC.eq_or_lt with rfl | hC_pos
  · have hT0 : T = 0 := by
      ext x; by_contra hTx
      obtain ⟨b, -, hb_app⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hTx)
      exact hTx (norm_le_zero_iff.1 (by
        simpa [hb_app, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using hdom x b))
    refine ⟨scalarBanach 𝕜, 0, 0,
      ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).zero_mem E _, ?_,
      by ext x; simp [hT0]⟩
    have hd0 : dualAdj (0 : scalarBanach 𝕜 →L[𝕜] F) = 0 :=
      ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun y ↦ by rw [dualAdj_apply]; simp
    rw [hd0]; exact ((pSummingLinearIdeal 𝕜 (expOfReal q)).interp ν hν0 hν1).zero_mem F.dual _
  let Φ (x : E) : ℝ :=
    (∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p)
  let Ψ (b : F.dual) : ℝ :=
    (∫ bss : DualUnitBall F.dual, (‖bss b‖ ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ) ^ ((1 - ν) / q)
  have hΦ_nn (x : E) : 0 ≤ Φ x := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hΨ_nn (b : F.dual) : 0 ≤ Ψ b := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hΦ_le_norm (x : E) : Φ x ≤ ‖x‖ := deltaIntegral_le_norm hp hθ0 hθ1 μ x
  have hΨ_le_norm (b : F.dual) : Ψ b ≤ ‖b‖ := deltaIntegral_le_norm (E := F.dual) hq hν0 hν1 τ b
  have hΦ0 : Φ 0 = 0 := le_antisymm (by simpa using hΦ_le_norm 0) (hΦ_nn 0)
  let pair : E →ₗ[𝕜] (F.dual → 𝕜) :=
    { toFun := fun x b ↦ b (T x), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let N₀ : Seminorm 𝕜 E := pairingSupSeminorm pair (fun x ↦ C * Φ x) Ψ
    (fun x ↦ mul_nonneg hC_pos.le (hΦ_nn x)) (by simp [hΦ0]) hdom
  have hN₀_le (x : E) : N₀ x ≤ C * Φ x := pairingSupSeminorm_le _ _ _ _ _ _ x
  have hpair (x : E) (b : F.dual) : ‖b (T x)‖ ≤ N₀ x * Ψ b :=
    norm_le_pairingSupSeminorm_mul pair (fun x ↦ C * Φ x) Ψ _ _ hΨ_nn hdom x b
  have hT_le_N₀ (x : E) : ‖T x‖ ≤ N₀ x := by
    by_cases hTx : T x = 0; · rw [hTx, norm_zero]; exact apply_nonneg N₀ x
    obtain ⟨b, hb_norm, hb_app⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hTx)
    have happ : ‖b (T x)‖ = ‖T x‖ := by
      rw [hb_app, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact (happ ▸ hpair x b).trans
      ((mul_le_mul_of_nonneg_left ((hΨ_le_norm b).trans_eq hb_norm)
        (apply_nonneg N₀ x)).trans_eq (mul_one _))
  have hN₀_norm (x : E) : N₀ x ≤ C * ‖x‖ :=
    (hN₀_le x).trans (mul_le_mul_of_nonneg_left (hΦ_le_norm x) hC_pos.le)
  let A := toSeminormComplL N₀ hN₀_norm
  let B := fromSeminormComplL N₀ T hT_le_N₀
  refine ⟨seminormComplSpace N₀, A, B, ?_, ?_,
    (fromSeminormComplL_comp_toSeminormComplL N₀ T hT_le_N₀ hN₀_norm).symm⟩
  · have hiff := (linearPThetaSumming_iff hp hθ0 hθ1 A).out 2 1
    refine hiff.1 ⟨C, hC_pos.le, μ, hμ, fun x ↦ ?_⟩
    rw [norm_toSeminormComplL]; exact hN₀_le x
  · have hiff := (linearPThetaSumming_iff hq hν0 hν1
      (E := F.dual) (F := (seminormComplSpace N₀).dual) (dualAdj B)).out 2 1
    refine hiff.1 ⟨1, zero_le_one, τ, hτ, fun b ↦ ?_⟩
    rw [one_mul]; exact norm_dualAdj_fromSeminormComplL_le N₀ T hT_le_N₀ b (hΨ_nn b)
      fun x ↦ (hpair x b).trans_eq (mul_comm _ _)

private lemma isLinearDominatedSeqWith_iff_measureWith_of_inv {p θ q ν r' C : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hr'_pos : 0 < r')
    (hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) :
    IsLinearDominatedSeqWith p θ q ν r' C T ↔ IsLinearDominatedMeasureWith p θ q ν C T := by
  refine and_congr_right fun hC ↦ ?_
  simp_rw [seqLpNorm_ofReal hr'_pos.le]
  exact linearDominated_seq_iff_measure (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
    hθ0 hθ1 hν0 hν1 hr'_pos hr'_inv hC T

private lemma isLinearDominatedSeqWith_iff_measureWith {p θ q ν r r' C : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hconj : 1 / r + 1 / r' = 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsLinearDominatedSeqWith p θ q ν r' C T ↔ IsLinearDominatedMeasureWith p θ q ν C T := by
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by linarith
  have hr'_pos : 0 < r' := one_div_pos.1 <| hr'_inv ▸ add_pos
    (div_pos (sub_pos.2 hθ1) (zero_lt_one.trans_le hp))
    (div_pos (sub_pos.2 hν1) (zero_lt_one.trans_le hq))
  exact isLinearDominatedSeqWith_iff_measureWith_of_inv hp hq hθ0 hθ1 hν0 hν1 hr'_pos hr'_inv T

/-- **Theorem 2** (`main.tex:191-211`): López Molina–Sánchez Pérez characterization of
$(p, \theta, q, \nu)$-dominated operators. -/
theorem linearDominated_tfae {p θ q ν r r' : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hconj : 1 / r + 1 / r' = 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    List.TFAE
      [ IsLinearDominated p θ q ν T, ∃ C, IsLinearDominatedMeasureWith p θ q ν C T,
        ∃ C, IsLinearDominatedSeqWith p θ q ν r' C T,
        IsLinearDominatedFactorization p θ q ν hθ0 hθ1 hν0 hν1 T ] := by
  have hseq_eq (C : ℝ) :=
    isLinearDominatedSeqWith_iff_measureWith hp hq hθ0 hθ1 hν0 hν1 hrel hconj T (C := C)
  tfae_have 1 → 2 := fun ⟨_, _, _, _, _, hf⟩ ↦
    ⟨_, measureWith_of_linearDominatedFactor hp hq hθ1 hν1 hf⟩
  tfae_have 2 → 3 := fun ⟨C, hm⟩ ↦ ⟨C, (hseq_eq C).2 hm⟩
  tfae_have 3 → 2 := fun ⟨C, hs⟩ ↦ ⟨C, (hseq_eq C).1 hs⟩
  tfae_have 2 → 4 := fun ⟨_, hm⟩ ↦ factorization_of_measureWith hp hq hθ0 hθ1 hν0 hν1 hm
  tfae_have 4 → 1 := by
    rintro ⟨G, A, B, ⟨G₁, S, hS, hA_dom⟩, ⟨H₁, R, hR, hB_dom⟩, rfl⟩
    refine ⟨G₁, H₁, S, R, 1, hS, hR, one_pos, fun x b ↦ ?_⟩
    calc ‖b (B.comp A x)‖ = ‖(dualAdj B b) (A x)‖ := rfl
      _ ≤ ‖dualAdj B b‖ * ‖A x‖ := (dualAdj B b).le_opNorm (A x)
      _ ≤ (‖R b‖ ^ (1 - ν) * ‖b‖ ^ ν) * (‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ) :=
          mul_le_mul (hB_dom b) (hA_dom x) (norm_nonneg _) (by positivity)
      _ = 1 * ‖x‖ ^ θ * ‖S x‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) := by ring
  tfae_finish

/-- Exact norm equality between $D_{(p, \theta, q, \nu)}(T)$ and the infimum of two-measure
domination constants in condition `(2)` (`Theorem 2`, `main.tex:208`). -/
theorem linearDominatedNorm_eq_sInf_measure {p θ q ν : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : IsLinearDominated p θ q ν T) :
    linearDominatedNorm p θ q ν T =
      sInf {C : ℝ | IsLinearDominatedMeasureWith p θ q ν C T} := by
  obtain ⟨G₀, H₀, S₀, R₀, C₀, hf₀⟩ := hT
  refine le_antisymm
    (le_csInf ⟨_, measureWith_of_linearDominatedFactor hp hq hθ1 hν1 hf₀⟩ fun C hm ↦ ?_)
    (le_csInf ⟨_, G₀, H₀, S₀, R₀, C₀, hf₀, rfl⟩ ?_)
  · obtain ⟨G, H, S, R, C', hf, hle⟩ := exists_linearDominatedFactor_of_measureWith hp hq hθ1 hν1 hm
    exact (linearDominatedNorm_le_of_factor hf).trans hle
  · rintro _ ⟨G, H, S, R, C, hf, rfl⟩
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ (measureWith_of_linearDominatedFactor hp hq hθ1 hν1 hf)

/-- Exact norm equality between $D_{(p, \theta, q, \nu)}(T)$ and the infimum of sequence
domination constants in condition `(3)` (`Theorem 2`, `main.tex:208`). -/
theorem linearDominatedNorm_eq_sInf_seq {p θ q ν r r' : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hconj : 1 / r + 1 / r' = 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : IsLinearDominated p θ q ν T) :
    linearDominatedNorm p θ q ν T =
      sInf {C : ℝ | IsLinearDominatedSeqWith p θ q ν r' C T} := by
  rw [linearDominatedNorm_eq_sInf_measure hp hq hθ1 hν1 hT]
  congr 1; ext C
  exact (isLinearDominatedSeqWith_iff_measureWith hp hq hθ0 hθ1 hν0 hν1 hrel hconj T).symm

/-- Attainment of the sequence-domination infimum at `C = linearDominatedNorm p θ q ν T` in
condition `(3)` of `linearDominated_tfae` (`Theorem 2`, `main.tex:208`). -/
theorem isLinearDominatedSeqWith_linearDominatedNorm {p θ q ν r r' : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hconj : 1 / r + 1 / r' = 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : IsLinearDominated p θ q ν T) :
    IsLinearDominatedSeqWith p θ q ν r' (linearDominatedNorm p θ q ν T) T := by
  obtain ⟨C₀, hC₀⟩ := ((linearDominated_tfae hp hq hθ0 hθ1 hν0 hν1 hrel hconj T).out 1 3).1 hT
  have hne : {C : ℝ | IsLinearDominatedSeqWith p θ q ν r' C T}.Nonempty := ⟨C₀, hC₀⟩
  rw [linearDominatedNorm_eq_sInf_seq hp hq hθ0 hθ1 hν0 hν1 hrel hconj hT]
  refine ⟨Real.sInf_nonneg fun _ hC ↦ hC.1, fun m x b ↦ ?_⟩
  set W := linearDeltaNorm p θ x * linearDeltaNorm q ν b
  have hW : 0 ≤ W := mul_nonneg (linearDeltaNorm_nonneg p θ x) (linearDeltaNorm_nonneg q ν b)
  rcases hW.eq_or_lt with hW0 | hWpos
  · have h := hC₀.2 m x b; rw [mul_assoc] at h ⊢
    change seqLpNorm _ _ ≤ C₀ * W at h; change seqLpNorm _ _ ≤ sInf _ * W
    rw [← hW0, mul_zero] at h ⊢; exact h
  · rw [mul_assoc, ← div_le_iff₀ hWpos]
    exact le_csInf hne fun _ hC ↦ (div_le_iff₀ hWpos).2 (by simpa [mul_assoc] using hC.2 m x b)

/-- Attainment of the two-measure domination infimum at `C = linearDominatedNorm p θ q ν T` in
condition `(2)` of `linearDominated_tfae` (`Theorem 2`, `main.tex:208`). -/
theorem isLinearDominatedMeasureWith_linearDominatedNorm {p θ q ν : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : IsLinearDominated p θ q ν T) :
    IsLinearDominatedMeasureWith p θ q ν (linearDominatedNorm p θ q ν T) T := by
  set u := (1 - θ) / p + (1 - ν) / q
  have hu_pos : 0 < u := add_pos (div_pos (sub_pos.2 hθ1) (zero_lt_one.trans_le hp))
    (div_pos (sub_pos.2 hν1) (zero_lt_one.trans_le hq))
  let r' := u⁻¹; have hr'_pos : 0 < r' := inv_pos.2 hu_pos
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by simp [r', u]
  have hseq_eq (C : ℝ) :=
    isLinearDominatedSeqWith_iff_measureWith_of_inv hp hq hθ0 hθ1 hν0 hν1 hr'_pos hr'_inv T (C := C)
  have ⟨G₀, H₀, S₀, R₀, C₀, hf₀⟩ := hT
  have hne : {C : ℝ | IsLinearDominatedSeqWith p θ q ν r' C T}.Nonempty :=
    ⟨_, (hseq_eq _).2 (measureWith_of_linearDominatedFactor hp hq hθ1 hν1 hf₀)⟩
  have heq :
      linearDominatedNorm p θ q ν T = sInf {C : ℝ | IsLinearDominatedSeqWith p θ q ν r' C T} := by
    rw [linearDominatedNorm_eq_sInf_measure hp hq hθ1 hν1 hT]
    congr 1; ext C; exact (hseq_eq C).symm
  refine (hseq_eq _).1 ⟨linearDominatedNorm_nonneg p θ q ν T, fun m x b ↦ ?_⟩
  rw [heq]; set W := linearDeltaNorm p θ x * linearDeltaNorm q ν b
  have hW : 0 ≤ W := mul_nonneg (linearDeltaNorm_nonneg p θ x) (linearDeltaNorm_nonneg q ν b)
  rcases hW.eq_or_lt with hW0 | hWpos
  · obtain ⟨C₁, hC₁⟩ := hne; have h := hC₁.2 m x b; rw [mul_assoc] at h ⊢
    change seqLpNorm _ _ ≤ C₁ * W at h; change seqLpNorm _ _ ≤ sInf _ * W
    rw [← hW0, mul_zero] at h ⊢; exact h
  · rw [mul_assoc, ← div_le_iff₀ hWpos]
    exact le_csInf hne fun _ hC ↦ (div_le_iff₀ hWpos).2 (by simpa [mul_assoc] using hC.2 m x b)

/-! ### 3. Specialization $\theta = \nu = 0$ and normed operator ideal structure -/

/-- At $\theta = \nu = 0$ ($1 \le p, q < \infty$), $\mathcal{D}_{(p, 0, q, 0)}(E, F)$ coincides
with Pietsch's $(p, q)$-dominated class $\mathcal{D}_{(p, q)}(E, F)$ (`main.tex:181`). -/
theorem isLinearDominated_zero_iff {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsLinearDominated p 0 q 0 T ↔ IsPQDominated (ENNReal.ofReal p) (ENNReal.ofReal q) T := by
  let pE := ENNReal.ofReal p; let qE := ENNReal.ofReal q
  have : Fact (1 ≤ pE) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have : Fact (1 ≤ qE) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hp0 : 0 < pE := zero_lt_one.trans_le Fact.out
  have hq0 : 0 < qE := zero_lt_one.trans_le Fact.out
  rw [pqDominated_iff_factor hp0 hq0 T]
  refine exists₅_congr fun G H S R C ↦ ?_
  simp only [IsLinearDominatedFactor, expOfReal_eq_ofReal hp, expOfReal_eq_ofReal hq,
    isPSummingLinear_iff_summingENorm pE S, isPSummingLinear_iff_summingENorm qE R,
    sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]; rfl

/-- At $\theta = \nu = 0$ ($1 \le p, q < \infty$), $D_{(p, 0, q, 0)}(T)$ equals Pietsch's
$(p, q)$-dominated quasi-norm $D_{(p, q)}(T)$ (`main.tex:181, 187`). -/
theorem linearDominatedNorm_zero_eq {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    linearDominatedNorm p 0 q 0 T = pqDominatedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) T := by
  let pE := ENNReal.ofReal p; let qE := ENNReal.ofReal q; let sE := (pE⁻¹ + qE⁻¹)⁻¹
  by_cases hT : IsLinearDominated p 0 q 0 T
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hq_pos : 0 < q := zero_lt_one.trans_le hq
    have hpE_pos : 0 < pE := ENNReal.ofReal_pos.2 hp_pos
    have hqE_pos : 0 < qE := ENNReal.ofReal_pos.2 hq_pos
    have hp_inv : pE⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpE_pos.ne'
    have hq_inv : qE⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hqE_pos.ne'
    have hs_zero : sE ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hp_inv, hq_inv⟩)
    have hs_top : sE ≠ ∞ := ENNReal.inv_ne_top.2
      (lt_of_lt_of_le (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top) le_self_add).ne'
    have hs : 0 < sE.toReal := ENNReal.toReal_pos hs_zero hs_top
    have hrel : 1 / sE.toReal = (1 - 0) / p + (1 - 0) / q := by
      have h1 : sE⁻¹.toReal = pE⁻¹.toReal + qE⁻¹.toReal := by
        rw [show sE⁻¹ = pE⁻¹ + qE⁻¹ by simp [sE], ENNReal.toReal_add hp_inv hq_inv]
      simpa [ENNReal.toReal_inv, one_div, pE, qE, ENNReal.toReal_ofReal hp_pos.le,
        ENNReal.toReal_ofReal hq_pos.le] using h1
    rw [linearDominatedNorm_eq_sInf_measure hp hq zero_lt_one zero_lt_one hT, pqDominatedNorm_def,
      rpqSummingNorm_def]
    congr 1; ext C; refine (and_congr_right fun hC ↦ ?_).symm
    have hiff := linearDominated_seq_iff_measure hp_pos hq_pos le_rfl zero_lt_one le_rfl
      zero_lt_one hs hrel hC T
    refine (forall₃_congr fun m x b ↦ ?_).trans hiff
    rw [seqLpNorm_of_ne_top hs_top,
      weakSeqLpNorm_eq_linearDeltaNorm_zero hpE_pos ENNReal.ofReal_ne_top,
      weakSeqLpNorm_eq_linearDeltaNorm_zero (E := F.dual) hqE_pos ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]
  · have hPQ : ¬ IsPQDominated pE qE T := mt (isLinearDominated_zero_iff hp hq T).2 hT
    have hemp₁ : linearDominatedValueSet p 0 q 0 T = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨G, H, S, R, C, hf, _⟩ ↦ hT ⟨G, H, S, R, C, hf⟩
    have hemp₂ : {C : ℝ | IsRPQSummingWith sE pE qE C T} = ∅ :=
      Set.eq_empty_of_forall_notMem fun C hC ↦ hPQ ⟨C, hC⟩
    dsimp only [pE, qE, sE] at hemp₂
    simp [linearDominatedNorm, pqDominatedNorm_def, rpqSummingNorm_def, hemp₁, hemp₂]

private lemma linearDeltaNorm_single_le {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x₀ : E) :
    linearDeltaNorm p θ (fun _ : Fin 1 ↦ x₀) ≤ ‖x₀‖ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  refine (linearDeltaNorm_le_iff hp0.le hθ1.le _).2 fun ξ ↦ ?_
  rw [Fin.sum_univ_one, ← Real.rpow_mul (by positivity),
    show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (ξ.norm_apply_le x₀) h1θ.le)
    (by positivity)).trans_eq
    (by rw [← Real.rpow_add_of_nonneg (norm_nonneg x₀) h1θ.le hθ0, sub_add_cancel, Real.rpow_one])

private lemma seqLpNorm_eval_le_linearDeltaNorm {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E)
    (a : StrongDual 𝕜 E) :
    seqLpNorm (ENNReal.ofReal (p / (1 - θ))) (fun j ↦ a (x j)) ≤ ‖a‖ * linearDeltaNorm p θ x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; set p₀ := p / (1 - θ); have hp₀ : 0 < p₀ := div_pos hp0 h1θ
  have hp₀_pos : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.2 hp₀
  rcases (norm_nonneg a).eq_or_lt with ha0 | hapos
  · rw [norm_le_zero_iff.1 ha0.ge, norm_zero, zero_mul]
    exact (seqLpNorm_zero hp₀_pos m).le
  · let ξ : DualUnitBall E := DualUnitBall.ofStrongDual ((RCLike.ofReal ‖a‖⁻¹ : 𝕜) • a)
      (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hapos),
        inv_mul_cancel₀ hapos.ne'])
    have hξ : seqLpNorm (ENNReal.ofReal p₀) (fun j ↦ ξ (x j)) ≤ linearDeltaNorm p θ x := by
      rw [seqLpNorm_ofReal hp₀.le]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp₀.le)
        (one_div_pos.2 hp₀).le).trans
        (by simpa [p₀, one_div_div] using le_linearDeltaNorm hp0.le hθ1.le x ξ)
      calc ‖ξ (x j)‖ = ‖ξ (x j)‖ ^ (1 - θ) * ‖ξ (x j)‖ ^ θ := by
            rw [← Real.rpow_add_of_nonneg (norm_nonneg _) h1θ.le hθ0, sub_add_cancel, Real.rpow_one]
        _ ≤ ‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (ξ.norm_apply_le (x j))
              hθ0) (by positivity)
    have hsmul : seqLpNorm (ENNReal.ofReal p₀) (fun j ↦ ξ (x j)) =
        ‖a‖⁻¹ * seqLpNorm (ENNReal.ofReal p₀) (fun j ↦ a (x j)) := by
      simpa [ξ, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hapos)] using
        seqLpNorm_smul hp₀_pos (RCLike.ofReal ‖a‖⁻¹ : 𝕜) (fun j ↦ a (x j))
    rwa [hsmul, inv_mul_le_iff₀ hapos] at hξ

private lemma linearDeltaNorm_comp_le {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {𝕜 : Type} [RCLike 𝕜] {E₀ E : BanachSpace 𝕜} (A : E₀ →L[𝕜] E) {m : ℕ} (x : Fin m → E₀) :
    linearDeltaNorm p θ (A ∘ x) ≤ ‖A‖ * linearDeltaNorm p θ x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; set p₀ := p / (1 - θ); have hp₀ : 0 < p₀ := div_pos hp0 h1θ
  rcases (norm_nonneg A).eq_or_lt with hA0 | hApos
  · rw [norm_le_zero_iff.1 hA0.ge, norm_zero, zero_mul]
    refine (linearDeltaNorm_le_iff hp0.le hθ1.le _).2 fun ξ ↦ ?_
    simp [ξ.map_zero, Real.zero_rpow h1θ.ne', Real.zero_rpow (div_pos hp0 h1θ).ne',
      Real.zero_rpow (div_pos h1θ hp0).ne']
  · refine (linearDeltaNorm_le_iff hp0.le hθ1.le _).2 fun ξ ↦ ?_
    let ξ₀ : DualUnitBall E₀ :=
      DualUnitBall.ofStrongDual ((RCLike.ofReal ‖A‖⁻¹ : 𝕜) • (ξ.toStrongDual.comp A)) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hApos)]
      exact (inv_mul_le_iff₀ hApos).2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right ξ.norm_le_one (norm_nonneg A))))
    have hterm (j : Fin m) : (‖ξ (A (x j))‖ ^ (1 - θ) * ‖A (x j)‖ ^ θ) ^ p₀ ≤
        ‖A‖ ^ p₀ * (‖ξ₀ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ := by
      have hξ_eq : ‖ξ (A (x j))‖ = ‖A‖ * ‖ξ₀ (x j)‖ := by
        simp [ξ₀, norm_mul, mul_inv_cancel_left₀ hApos.ne']
      have hle : ‖ξ (A (x j))‖ ^ (1 - θ) * ‖A (x j)‖ ^ θ ≤
          ‖A‖ * (‖ξ₀ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) := by
        rw [hξ_eq, Real.mul_rpow hApos.le (norm_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (A.le_opNorm (x j))
          hθ0) (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hApos.le (norm_nonneg _), mul_mul_mul_comm,
          ← Real.rpow_add_of_nonneg hApos.le h1θ.le hθ0, sub_add_cancel, Real.rpow_one]
      exact (Real.rpow_le_rpow (by positivity) hle hp₀.le).trans_eq
        (Real.mul_rpow hApos.le (by positivity))
    calc (∑ j : Fin m, (‖ξ (A (x j))‖ ^ (1 - θ) * ‖A (x j)‖ ^ θ) ^ p₀) ^ ((1 - θ) / p)
        ≤ (‖A‖ ^ p₀ * ∑ j : Fin m, (‖ξ₀ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀) ^ ((1 - θ) / p) := by
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
            (div_pos h1θ hp0).le
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ‖A‖ * (∑ j : Fin m, (‖ξ₀ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀) ^ ((1 - θ) / p) := by
          rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul hApos.le, show p₀ * ((1 - θ) / p) = 1 by dsimp [p₀]; field_simp,
            Real.rpow_one]
      _ ≤ ‖A‖ * linearDeltaNorm p θ x :=
          mul_le_mul_of_nonneg_left (le_linearDeltaNorm hp0.le hθ1.le x ξ₀) hApos.le

/-- Operator-norm domination `‖T‖ ≤ linearDominatedNorm p θ q ν T`. -/
theorem norm_le_linearDominatedNorm {p θ q ν : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : IsLinearDominated p θ q ν T) : ‖T‖ ≤ linearDominatedNorm p θ q ν T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hq0 : 0 < q := zero_lt_one.trans_le hq
  set u := (1 - θ) / p + (1 - ν) / q
  have hu_pos : 0 < u := add_pos (div_pos (sub_pos.2 hθ1) hp0) (div_pos (sub_pos.2 hν1) hq0)
  let r' := u⁻¹; have hr'_pos : 0 < r' := inv_pos.2 hu_pos
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by simp [r', u]
  have hw := (isLinearDominatedSeqWith_iff_measureWith_of_inv hp hq hθ0 hθ1 hν0 hν1 hr'_pos
    hr'_inv T).2 (isLinearDominatedMeasureWith_linearDominatedNorm hp hq hθ0 hθ1 hν0 hν1 hT)
  refine T.opNorm_le_bound hw.1 fun x ↦ ?_
  by_cases hTx : T x = 0; · rw [hTx, norm_zero]; exact mul_nonneg hw.1 (norm_nonneg x)
  obtain ⟨b, hb_norm, hb_app⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hTx)
  have h1 := hw.2 1 (fun _ ↦ x) (fun _ ↦ b)
  rw [seqLpNorm_single (ENNReal.ofReal_pos.2 hr'_pos), hb_app, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans <| (mul_le_mul
    (mul_le_mul_of_nonneg_left (linearDeltaNorm_single_le hp0 hθ0 hθ1 x) hw.1)
    ((linearDeltaNorm_single_le (E := F.dual) hq0 hν0 hν1 b).trans_eq hb_norm)
    (linearDeltaNorm_nonneg q ν _) (mul_nonneg hw.1 (norm_nonneg x))).trans_eq (mul_one _)

/-- **López Molina–Sánchez Pérez $(p, \theta, q, \nu)$-dominated normed operator ideal**
$[\mathcal{D}_{(p, \theta, q, \nu)}, D_{(p, \theta, q, \nu)}]$ (`main.tex:181-188`, Eq. (7))
for $1 \le p, q < \infty$, $0 \le \theta, \nu < 1$, $1 \le r < \infty$ with
$\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$. -/
def linearDominatedOperatorIdeal (𝕜 : Type) [RCLike 𝕜] (p θ q ν r : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hr1 : 1 ≤ r)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) : NormedOperatorIdeal 𝕜 :=
  let u := (1 - θ) / p + (1 - ν) / q
  have hp0 := zero_lt_one.trans_le hp; have hq0 := zero_lt_one.trans_le hq
  have hu_pos : 0 < u := add_pos (div_pos (sub_pos.2 hθ1) hp0) (div_pos (sub_pos.2 hν1) hq0)
  have hu_le : u ≤ 1 := by linarith [one_div_nonneg.2 (zero_le_one.trans hr1)]
  let r' := u⁻¹; have hr'_pos : 0 < r' := inv_pos.2 hu_pos
  have hr'1 : 1 ≤ ENNReal.ofReal r' := ENNReal.one_le_ofReal.2 (one_le_inv₀ hu_pos |>.2 hu_le)
  have hconj : 1 / r + 1 / r' = 1 := by rw [show 1 / r' = u by simp [r']]; linarith
  have hmem_iff {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
      IsLinearDominated p θ q ν T ↔ ∃ C, IsLinearDominatedSeqWith p θ q ν r' C T :=
    (linearDominated_tfae hp hq hθ0 hθ1 hν0 hν1 hrel hconj T).out 1 3
  have hle_of_seq {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} {C : ℝ}
      (hs : IsLinearDominatedSeqWith p θ q ν r' C T) : linearDominatedNorm p θ q ν T ≤ C := by
    rw [linearDominatedNorm_eq_sInf_seq hp hq hθ0 hθ1 hν0 hν1 hrel hconj ((hmem_iff T).2 ⟨C, hs⟩)]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ hs
  have hrank {E F : BanachSpace 𝕜} (a : StrongDual 𝕜 E) (e : F) :
      IsLinearDominatedSeqWith p θ q ν r' (‖a‖ * ‖e‖) (a.smulRight e) := by
    let ê : StrongDual 𝕜 F.dual := NormedSpace.inclusionInDoubleDualLi 𝕜 e
    set p₀ := p / (1 - θ); set q₀ := q / (1 - ν)
    have hp₀ := div_pos hp0 (sub_pos.2 hθ1); have hq₀ := div_pos hq0 (sub_pos.2 hν1)
    have hexp : (ENNReal.ofReal r')⁻¹ ≤ (ENNReal.ofReal p₀)⁻¹ + (ENNReal.ofReal q₀)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hr'_pos, ← ENNReal.ofReal_inv_of_pos hp₀,
        ← ENNReal.ofReal_inv_of_pos hq₀,
        ← ENNReal.ofReal_add (inv_nonneg.2 hp₀.le) (inv_nonneg.2 hq₀.le)]
      exact ENNReal.ofReal_le_ofReal (by simp [r', u, inv_div])
    refine ⟨by positivity, fun m x b ↦ ?_⟩
    rw [show (fun j : Fin m ↦ b j (a.smulRight e (x j))) = fun j ↦ a (x j) * ê (b j) by
      ext j; simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]; rfl]
    exact (seqLpNorm_mul_le (ENNReal.ofReal_pos.2 hp₀) (ENNReal.ofReal_pos.2 hq₀) hexp _ _).trans <|
      (mul_le_mul (seqLpNorm_eval_le_linearDeltaNorm hp0 hθ0 hθ1 x a)
        (seqLpNorm_eval_le_linearDeltaNorm (E := F.dual) hq0 hν0 hν1 b ê)
        (seqLpNorm_nonneg _ _) (mul_nonneg (norm_nonneg a) (linearDeltaNorm_nonneg p θ x))).trans_eq
        (by rw [(NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map e]; ring)
  have hadd {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F} {CS CT : ℝ}
      (hCS : IsLinearDominatedSeqWith p θ q ν r' CS S)
      (hCT : IsLinearDominatedSeqWith p θ q ν r' CT T) :
      IsLinearDominatedSeqWith p θ q ν r' (CS + CT) (S + T) :=
    ⟨add_nonneg hCS.1 hCT.1, fun m x b ↦ by
      rw [show (fun j ↦ b j ((S + T) (x j))) =
        (fun j ↦ b j (S (x j))) + (fun j ↦ b j (T (x j))) by ext j; simp]
      exact (seqLpNorm_add_le hr'1 _ _).trans ((add_le_add (hCS.2 m x b) (hCT.2 m x b)).trans_eq
        (by ring))⟩
  have hcomp {E₀ E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F} (A : E₀ →L[𝕜] E)
      {C : ℝ} (hC : IsLinearDominatedSeqWith p θ q ν r' C T) :
      IsLinearDominatedSeqWith p θ q ν r' (‖B‖ * C * ‖A‖) (B.comp (T.comp A)) :=
    ⟨mul_nonneg (mul_nonneg (norm_nonneg B) hC.1) (norm_nonneg A), fun m x b ↦ by
      have hdual : ‖dualAdj B‖ ≤ ‖B‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
      exact (hC.2 m (A ∘ x) (dualAdj B ∘ b)).trans <| (mul_le_mul
        (mul_le_mul_of_nonneg_left (linearDeltaNorm_comp_le hp0 hθ0 hθ1 A x) hC.1)
        ((linearDeltaNorm_comp_le (E₀ := F₀.dual) (E := F.dual) hq0 hν0 hν1 (dualAdj B) b).trans
          (mul_le_mul_of_nonneg_right hdual (linearDeltaNorm_nonneg q ν b)))
        (linearDeltaNorm_nonneg q ν _)
        (mul_nonneg hC.1 (mul_nonneg (norm_nonneg A) (linearDeltaNorm_nonneg p θ x)))).trans_eq
        (by ring)⟩
  { memSet := {T | IsLinearDominated p θ q ν T}
    rankOne_mem := fun a e ↦ (hmem_iff _).2 ⟨_, hrank a e⟩
    add_mem := fun {_ _ S T} hS hT ↦ (hmem_iff _).2
      ⟨_, hadd ((hmem_iff S).1 hS).choose_spec ((hmem_iff T).1 hT).choose_spec⟩
    comp_mem := fun {_ _ _ _} B {T} A hT ↦ (hmem_iff _).2
      ⟨_, hcomp B A ((hmem_iff T).1 hT).choose_spec⟩
    inorm := fun T ↦ linearDominatedNorm p θ q ν T
    inorm_nonneg := fun _ ↦ linearDominatedNorm_nonneg p θ q ν _
    inorm_rankOne := fun a e ↦ le_antisymm (hle_of_seq (hrank a e))
      (ContinuousLinearMap.norm_smulRight_apply a e ▸
        norm_le_linearDominatedNorm hp hq hθ0 hθ1 hν0 hν1 ((hmem_iff _).2 ⟨_, hrank a e⟩))
    inorm_add_le := fun hS hT ↦ hle_of_seq (hadd
      (isLinearDominatedSeqWith_linearDominatedNorm hp hq hθ0 hθ1 hν0 hν1 hrel hconj hS)
      (isLinearDominatedSeqWith_linearDominatedNorm hp hq hθ0 hθ1 hν0 hν1 hrel hconj hT))
    inorm_comp_le := fun B T A hT ↦ hle_of_seq (hcomp B A
      (isLinearDominatedSeqWith_linearDominatedNorm hp hq hθ0 hθ1 hν0 hν1 hrel hconj hT)) }

end Papers.arxiv_1806_06060
