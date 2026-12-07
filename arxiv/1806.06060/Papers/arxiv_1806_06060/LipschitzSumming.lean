module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_1806_06060.InjectiveHull
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Pietsch

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Lipschitz Summing Operators and Pietsch Domination

Weak-* compact dual unit ball `DualUnitBall` (over a generic scalar field `𝕜` with `[RCLike 𝕜]`),
Section 1 sequence norms, Farmer–Johnson Lipschitz $p$-summing maps $\Pi_p^L(X, Y)$, and the
general Lipschitz $(p, \theta)$-summing Pietsch domination theorem with its $\theta = 0$
Farmer–Johnson corollary.

## Main declarations

- `DualUnitBall`, `evalDualCont`, `evalDualRpow`,
  `evalDualLp`,
  `exists_dualUnitBall_measure_of_summingENorm_le_ofReal`,
  `exists_dualUnitBall_measure_of_summingENorm_ne_top`: weak-* compact Borel dual unit ball
  $B_{E^*}$, $L^p(\tau)$ evaluation operator, and TauCeti Pietsch bridge over `[RCLike 𝕜]`.
- `lipLpNorm`, `lipWeakLpNorm`, `linearDeltaNorm`,
  `lipDeltaNorm`: Section 1 finite-family norms with attainment and composition
  bounds.
- `IsLipPSummingWith`, `IsLipPSumming`,
  `lipPSummingNorm`, `lipPSummingNorm_lpSumPTwo_le`,
  `lipUnitBallEvalLp`: Farmer–Johnson Lipschitz $p$-summing maps, binary
  $\ell_p$-sum bound, and $L^p(\mu)$ evaluation on $B_{X^\#}$.
- `lipPThetaSumming_le_iff_exists_measure`,
  `isLipPSummingWith_iff_exists_measure`,
  `exists_measure_of_isLipPSumming`: general Lipschitz $(p, \theta)$-summing
  Pietsch domination ($1 \le p$, $0 \le \theta < 1$) and its $\theta = 0$ specialization.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`):
  Section 1 (lines 53–120) and Section 4 (lines 1270–1350, Eqs. (32)–(33), Remark 8,
  and Theorem 4).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Weak-* compact Borel dual unit ball `DualUnitBall E` -/

/-- Closed unit ball $B_{E^*}$ of the continuous dual of a `𝕜`-Banach space (`[RCLike 𝕜]`),
equipped with the weak-* topology and Borel measurable structure (`main.tex:56`). -/
structure DualUnitBall {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) where
  /-- Underlying point of the weak-* closed unit ball of `E^*`. -/
  val : (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1 : Set (WeakDual 𝕜 E))

namespace DualUnitBall

variable {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜}

instance instFunLike : FunLike (DualUnitBall E) E 𝕜 where
  coe φ x := (φ.val : WeakDual 𝕜 E) x
  coe_injective φ ψ h := by cases φ; cases ψ; congr 1; exact Subtype.ext (DFunLike.coe_injective h)

@[ext] theorem ext {φ ψ : DualUnitBall E} (h : ∀ x : E, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

@[simp] theorem coe_mk
    (v : (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1 : Set (WeakDual 𝕜 E)))
    (x : E) : (⟨v⟩ : DualUnitBall E) x = (v : WeakDual 𝕜 E) x := rfl

/-- Underlying bounded linear functional in `StrongDual 𝕜 E`. -/
@[expose]
def toStrongDual (φ : DualUnitBall E) : StrongDual 𝕜 E :=
  WeakDual.toStrongDual (φ.val : WeakDual 𝕜 E)

@[simp] theorem toStrongDual_apply (φ : DualUnitBall E) (x : E) : φ.toStrongDual x = φ x := rfl

/-- Every element of `DualUnitBall E` has dual norm at most `1`. -/
theorem norm_le_one (φ : DualUnitBall E) : ‖φ.toStrongDual‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp φ.val.2

/-- Pointwise evaluation bound `‖φ x‖ ≤ ‖x‖` on `DualUnitBall E`. -/
theorem norm_apply_le (φ : DualUnitBall E) (x : E) : ‖φ x‖ ≤ ‖x‖ := by
  simpa only [toStrongDual_apply, one_mul] using φ.toStrongDual.le_of_opNorm_le φ.norm_le_one x

/-- Pointwise evaluation bound `|φ x| ≤ ‖x‖` on real `DualUnitBall E`. -/
theorem abs_apply_le {E : RealBanachSpace} (φ : DualUnitBall E) (x : E) : |φ x| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using φ.norm_apply_le x

theorem map_zero (φ : DualUnitBall E) : φ 0 = 0 := φ.toStrongDual.map_zero
theorem map_add (φ : DualUnitBall E) (x y : E) : φ (x + y) = φ x + φ y :=
  φ.toStrongDual.map_add x y
theorem map_smul (φ : DualUnitBall E) (c : 𝕜) (x : E) : φ (c • x) = c * φ x :=
  φ.toStrongDual.map_smul c x

/-- Construct an element of `DualUnitBall E` from a bounded functional of norm at most `1`. -/
@[expose]
def ofStrongDual (ξ : StrongDual 𝕜 E) (hξ : ‖ξ‖ ≤ 1) : DualUnitBall E :=
  ⟨⟨StrongDual.toWeakDual ξ, by simpa using hξ⟩⟩

@[simp] theorem ofStrongDual_apply (ξ : StrongDual 𝕜 E) (hξ : ‖ξ‖ ≤ 1) (x : E) :
    ofStrongDual ξ hξ x = ξ x := rfl

instance instTopologicalSpace : TopologicalSpace (DualUnitBall E) :=
  TopologicalSpace.induced DualUnitBall.val inferInstance

theorem isEmbedding_val : Topology.IsEmbedding (DualUnitBall.val (E := E)) where
  eq_induced := rfl
  injective φ ψ h := by cases φ; cases ψ; congr

instance instT2Space : T2Space (DualUnitBall E) := isEmbedding_val.t2Space

private def homeomorphBall (E : BanachSpace 𝕜) :
    DualUnitBall E ≃ₜ
      (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1 : Set (WeakDual 𝕜 E)) where
  toFun := DualUnitBall.val
  invFun v := ⟨v⟩
  left_inv φ := by cases φ; rfl
  right_inv _ := rfl
  continuous_toFun := isEmbedding_val.continuous
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance instCompactSpace : CompactSpace (DualUnitBall E) :=
  (homeomorphBall E).symm.compactSpace

/-- The zero functional in `DualUnitBall E`. -/
instance instZero : Zero (DualUnitBall E) := ⟨⟨0, by simp⟩⟩

@[simp] theorem zero_apply (x : E) : (0 : DualUnitBall E) x = 0 := rfl

instance instNonempty : Nonempty (DualUnitBall E) := ⟨0⟩
instance instMeasurableSpace : MeasurableSpace (DualUnitBall E) := borel (DualUnitBall E)
instance instBorelSpace : BorelSpace (DualUnitBall E) := ⟨rfl⟩

end DualUnitBall

/-- Continuous evaluation functional `φ ↦ φ x` on `DualUnitBall E`. -/
@[expose]
def evalDualCont {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E) : C(DualUnitBall E, 𝕜) where
  toFun φ := φ x
  continuous_toFun := (WeakDual.eval_continuous x).comp
    (continuous_subtype_val.comp DualUnitBall.isEmbedding_val.continuous)

@[simp] theorem evalDualCont_apply {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E)
    (φ : DualUnitBall E) : evalDualCont x φ = φ x := rfl

/-- Continuous evaluation power `φ ↦ ‖φ x‖ ^ p` on `DualUnitBall E` for `0 ≤ p`. -/
@[expose]
def evalDualRpow {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E) {p : ℝ} (hp : 0 ≤ p) :
    C(DualUnitBall E, ℝ) where
  toFun φ := ‖φ x‖ ^ p
  continuous_toFun := ((evalDualCont x).continuous.norm).rpow_const fun _ ↦ Or.inr hp

@[simp] theorem evalDualRpow_apply {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E) {p : ℝ}
    (hp : 0 ≤ p) (φ : DualUnitBall E) : evalDualRpow x hp φ = ‖φ x‖ ^ p := rfl

private lemma continuousMap_integrable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℝ)) :
    Integrable h μ :=
  Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)

private lemma norm_toLp_apply_le_of_prob {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {𝕜 : Type} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure K) [IsProbabilityMeasure μ] (h : C(K, 𝕜)) :
    ‖(ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ) h‖ ≤ ‖h‖ := by
  have h1 : measureUnivNNReal μ = 1 :=
    NNReal.coe_inj.1 (by change (μ Set.univ).toReal = 1; rw [measure_univ, ENNReal.toReal_one])
  have hle := ContinuousMap.toLp_norm_le (E := 𝕜) (p := p) (𝕜 := 𝕜) μ
  rw [h1, NNReal.coe_one, Real.one_rpow] at hle
  exact ((ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ).le_opNorm h).trans
    (mul_le_of_le_one_left (norm_nonneg h) hle)

/-- Bounded linear evaluation map `E →L[𝕜] C(DualUnitBall E, 𝕜)`. -/
@[expose]
def evalDualContL {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) : E →L[𝕜] C(DualUnitBall E, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x : E ↦ evalDualCont x
      map_add' := fun x y ↦ by ext φ; exact φ.map_add x y
      map_smul' := fun c x ↦ by ext φ; exact φ.map_smul c x }
    1 fun x ↦ (ContinuousMap.norm_le (evalDualCont x)
      (mul_nonneg zero_le_one (norm_nonneg x))).2 fun φ ↦ by
        rw [one_mul, evalDualCont_apply]; exact φ.norm_apply_le x

@[simp] theorem evalDualContL_apply {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) (x : E) :
    evalDualContL E x = evalDualCont x := rfl

/-- Canonical evaluation operator `E →L[𝕜] Lp 𝕜 p τ` sending `x` to `φ ↦ φ x`. -/
@[expose]
def evalDualLp {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (τ : Measure (DualUnitBall E)) [IsProbabilityMeasure τ] : E →L[𝕜] Lp 𝕜 p τ :=
  (ContinuousMap.toLp p τ 𝕜).comp (evalDualContL E)

@[simp] theorem evalDualLp_apply {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (τ : Measure (DualUnitBall E)) [IsProbabilityMeasure τ] (x : E) :
    evalDualLp E p τ x = ContinuousMap.toLp p τ 𝕜 (evalDualCont x) := rfl

private theorem coeFn_evalDualLp {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (τ : Measure (DualUnitBall E)) [IsProbabilityMeasure τ] (x : E) :
    evalDualLp E p τ x =ᵐ[τ] fun φ : DualUnitBall E ↦ φ x := by
  rw [evalDualLp_apply]; exact (ContinuousMap.coeFn_toLp τ _).trans (.of_eq rfl)

/-- The `Lᵖ` norm of `evalDualLp E p τ x` equals `(∫ φ, ‖φ x‖ ^ p.toReal ∂τ) ^ (1 / p.toReal)`. -/
theorem norm_evalDualLp_apply {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (τ : Measure (DualUnitBall E)) [IsProbabilityMeasure τ]
    (x : E) :
    ‖evalDualLp E p τ x‖ = (∫ φ : DualUnitBall E, ‖φ x‖ ^ p.toReal ∂τ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hmem : MemLp (fun φ : DualUnitBall E ↦ φ x) p τ :=
    (Lp.memLp (evalDualLp E p τ x)).ae_eq (coeFn_evalDualLp E p τ x)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_evalDualLp E p τ x),
    hmem.eLpNorm_eq_integral_rpow_norm hp0 hp, ENNReal.toReal_ofReal (by positivity), one_div]

/-- For any probability measure `τ` on `DualUnitBall E`, `evalDualLp E p τ` has `p`-summing gauge
at most `1`. -/
theorem summingENorm_evalDualLp_le_one {𝕜 : Type} [RCLike 𝕜] (E : BanachSpace 𝕜) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (τ : Measure (DualUnitBall E)) [IsProbabilityMeasure τ] :
    (evalDualLp E p τ).summingENorm p ≤ 1 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [ContinuousLinearMap.summingENorm_top]
    have hnorm : ‖evalDualLp E ∞ τ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, evalDualLp_apply]
      have heval : ‖evalDualCont x‖ ≤ ‖x‖ := (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun φ ↦
        by simpa [evalDualCont_apply] using φ.norm_apply_le x
      exact (norm_toLp_apply_le_of_prob ∞ τ (evalDualCont x)).trans heval
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hnorm
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    rw [← ENNReal.ofReal_one, ContinuousLinearMap.summingENorm_le_ofReal_iff zero_le_one]
    intro n x
    set W := TauCeti.weakLpNorm (𝕜 := 𝕜) p x; have hW : 0 ≤ W := apply_nonneg _ _
    have hint (i : Fin n) : Integrable (fun φ : DualUnitBall E ↦ ‖φ (x i)‖ ^ p.toReal) τ :=
      continuousMap_integrable τ (evalDualRpow (x i) hq.le)
    have hsum : ∑ i : Fin n, ‖evalDualLp E p τ (x i)‖ ^ p.toReal ≤ (1 * W) ^ p.toReal :=
      calc
        ∑ i : Fin n, ‖evalDualLp E p τ (x i)‖ ^ p.toReal
            = ∑ i : Fin n, ∫ φ : DualUnitBall E, ‖φ (x i)‖ ^ p.toReal ∂τ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_evalDualLp_apply hp τ (x i),
              ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
              one_div_mul_cancel hq.ne', Real.rpow_one]
        _ = ∫ φ : DualUnitBall E, ∑ i : Fin n, ‖φ (x i)‖ ^ p.toReal ∂τ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
        _ ≤ ∫ _ : DualUnitBall E, W ^ p.toReal ∂τ :=
          integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i) (integrable_const _)
            fun φ ↦ by
              have hφ := TauCeti.sum_norm_eval_rpow_le_weakLpNorm p hp x φ.toStrongDual
              have hWφ := Real.rpow_le_rpow (mul_nonneg hW (norm_nonneg _))
                (mul_le_of_le_one_right hW φ.norm_le_one) hq.le
              simpa using hφ.trans hWφ
        _ = (1 * W) ^ p.toReal := by simp
    rw [PiLp.norm_eq_sum hq, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq]
    simpa [one_mul] using hsum

/-- Bridge from TauCeti Pietsch domination on `WeakDual` to a regular Borel probability measure on
`DualUnitBall E`. -/
theorem exists_dualUnitBall_measure_of_summingENorm_le_ofReal {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {R : E →L[𝕜] H} {C : ℝ} (hC : 0 ≤ C)
    (hR : R.summingENorm p ≤ ENNReal.ofReal C) :
    ∃ τ : Measure (DualUnitBall E), IsProbabilityMeasure τ ∧ τ.Regular ∧
      ∀ x : E, ‖R x‖ ≤ C * (∫ φ : DualUnitBall E, ‖φ x‖ ^ p.toReal ∂τ) ^ (1 / p.toReal) := by
  let mWD : MeasurableSpace (WeakDual 𝕜 E) := borel (WeakDual 𝕜 E)
  have hBorel : BorelSpace (WeakDual 𝕜 E) := ⟨rfl⟩
  obtain ⟨ν, _, _, hRν⟩ := R.exists_isProbabilityMeasure_of_summingENorm_le_ofReal hp hC hR
  have hint (h : C(DualUnitBall E, ℝ)) :
      Integrable (fun φ : (WeakDual.toStrongDual ⁻¹'
        closedBall (0 : StrongDual 𝕜 E) 1 : Set (WeakDual 𝕜 E)) ↦ h ⟨φ⟩) ν :=
    Integrable.of_bound
      (h.continuous.comp (DualUnitBall.homeomorphBall E).symm.continuous).aestronglyMeasurable
      ‖h‖ (ae_of_all _ fun φ ↦ h.norm_coe_le_norm ⟨φ⟩)
  let L : C(DualUnitBall E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∫ φ, h ⟨φ⟩ ∂ν
      map_add' := fun h₁ h₂ ↦ integral_add (hint h₁) (hint h₂)
      map_smul' := fun c h ↦ integral_const_mul c fun φ ↦ h ⟨φ⟩ }
  obtain ⟨τ, hτ_prob, hτ_reg, hτL⟩ := L.exists_isProbabilityMeasure_integral_eq_div
    (by simp [L]) fun h hh ↦ integral_nonneg fun φ ↦ hh ⟨φ⟩
  refine ⟨τ, hτ_prob, hτ_reg, fun x ↦ ?_⟩
  have h1 := hτL (evalDualRpow x (ENNReal.toReal_nonneg (a := p)))
  rw [show L 1 = 1 by simp [L], div_one] at h1
  have heq : ∫ ψ : DualUnitBall E, ‖ψ x‖ ^ p.toReal ∂τ =
      ∫ φ, ‖(φ : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν := by simpa [L] using h1
  rw [heq]; exact hRν x

/-- Every absolutely `p`-summing operator (`1 ≤ p < ∞`) on `E` is dominated by a regular Borel
probability measure on `DualUnitBall E` with constant `(R.summingENorm p).toReal`. -/
theorem exists_dualUnitBall_measure_of_summingENorm_ne_top {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {R : E →L[𝕜] H}
    (hR : R.summingENorm p ≠ ∞) :
    ∃ τ : Measure (DualUnitBall E), IsProbabilityMeasure τ ∧ τ.Regular ∧
      ∀ x : E, ‖R x‖ ≤ (R.summingENorm p).toReal *
        (∫ φ : DualUnitBall E, ‖φ x‖ ^ p.toReal ∂τ) ^ (1 / p.toReal) :=
  exists_dualUnitBall_measure_of_summingENorm_le_ofReal hp ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hR).ge

/-! ### 2. Section 1 sequence norms -/

/-- Strong weighted $\ell_p$-norm $\left(\sum_{j=1}^m |\sigma_j|^p d(x'_j, x''_j)^p\right)^{1/p}$
of a finite sequence triple $(\sigma, x', x'')$. -/
@[expose]
def lipLpNorm (p : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : ℝ :=
  (∑ j : Fin m, |σ j| ^ p * dist (x' j) (x'' j) ^ p) ^ (1 / p)

/-- Weak Lipschitz $\ell_p$-norm $\sup_{f \in B_{X^\#}}
\left(\sum_{j=1}^m |\sigma_j|^p |f(x'_j) - f(x''_j)|^p\right)^{1/p}$. -/
@[expose]
def lipWeakLpNorm (p : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : ℝ :=
  sSup {v : ℝ | ∃ f : LipUnitBall X,
    v = (∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p)}

/-- Linear $\delta_{p,\theta}$-norm $\sup_{\xi \in B_{E^*}}
\left(\sum_{j=1}^m \bigl(|\xi(x_j)|^{1-\theta} \|x_j\|^\theta\bigr)^{p/(1-\theta)}
\right)^{(1-\theta)/p}$ of a finite sequence in a `𝕜`-Banach space (`main.tex:76`). -/
@[expose]
def linearDeltaNorm {𝕜 : Type} [RCLike 𝕜] (p θ : ℝ) {E : BanachSpace 𝕜} {m : ℕ}
    (x : Fin m → E) : ℝ :=
  sSup {v : ℝ | ∃ ξ : DualUnitBall E,
    v = (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p)}

/-- Lipschitz $\delta_{p,\theta}^L$-norm $\sup_{f \in B_{X^\#}}
\left(\sum_{j=1}^m \bigl(|\sigma_j| |f(x'_j) - f(x''_j)|^{1-\theta} d(x'_j, x''_j)^\theta
\bigr)^{p/(1-\theta)}\right)^{(1-\theta)/p}$. -/
@[expose]
def lipDeltaNorm (p θ : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : ℝ :=
  sSup {v : ℝ | ∃ f : LipUnitBall X,
    v = (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
      dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p)}

theorem lipLpNorm_nonneg (p : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : 0 ≤ lipLpNorm p σ x' x'' :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

theorem lipWeakLpNorm_nonneg (p : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : 0 ≤ lipWeakLpNorm p σ x' x'' :=
  Real.sSup_nonneg fun _ ⟨_, hv⟩ ↦
    hv ▸ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

theorem linearDeltaNorm_nonneg {𝕜 : Type} [RCLike 𝕜] (p θ : ℝ) {E : BanachSpace 𝕜} {m : ℕ}
    (x : Fin m → E) : 0 ≤ linearDeltaNorm p θ x :=
  Real.sSup_nonneg fun _ ⟨_, hv⟩ ↦
    hv ▸ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

theorem lipDeltaNorm_nonneg (p θ : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) : 0 ≤ lipDeltaNorm p θ σ x' x'' :=
  Real.sSup_nonneg fun _ ⟨_, hv⟩ ↦
    hv ▸ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

private lemma continuous_finset_sum' {K ι : Type*} [TopologicalSpace K] (s : Finset ι)
    (g : ι → K → ℝ) (hg : ∀ j ∈ s, Continuous (g j)) : Continuous fun k ↦ ∑ j ∈ s, g j k := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma exists_sSup_eq_of_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {g : K → ℝ} (hg : Continuous g) :
    (∃ k₀ : K, sSup {v : ℝ | ∃ k : K, v = g k} = g k₀) ∧
      ∀ k : K, g k ≤ sSup {v : ℝ | ∃ k : K, v = g k} := by
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  have hb : BddAbove {v : ℝ | ∃ k : K, v = g k} := ⟨g k₀, fun _ ⟨k, hk⟩ ↦ hk ▸ hk₀ (Set.mem_univ k)⟩
  exact ⟨⟨k₀, le_antisymm (csSup_le ⟨g k₀, k₀, rfl⟩ fun _ ⟨k, hk⟩ ↦ hk ▸ hk₀ (Set.mem_univ k))
    (le_csSup hb ⟨k₀, rfl⟩)⟩, fun k ↦ le_csSup hb ⟨k, rfl⟩⟩

private lemma continuous_lipWeakLpTerm {p : ℝ} (hp : 0 ≤ p) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    Continuous fun f : LipUnitBall X ↦
      (∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p) :=
  (continuous_finset_sum' Finset.univ _ fun j _ ↦ continuous_const.mul
    ((((LipUnitBall.evalCont (x' j)).continuous.sub
      (LipUnitBall.evalCont (x'' j)).continuous).abs).rpow_const fun _ ↦ Or.inr hp)).rpow_const
    fun _ ↦ Or.inr (by positivity)

private lemma continuous_lipDeltaTerm {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {X : PointedMetricSpace} {m : ℕ} (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    Continuous fun f : LipUnitBall X ↦
      (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
        dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) :=
  (continuous_finset_sum' Finset.univ _ fun j _ ↦
    ((continuous_const.mul ((((LipUnitBall.evalCont (x' j)).continuous.sub
      (LipUnitBall.evalCont (x'' j)).continuous).abs).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.2 hθ))).mul continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg hp (sub_nonneg.2 hθ))).rpow_const
    fun _ ↦ Or.inr (div_nonneg (sub_nonneg.2 hθ) hp)

private lemma continuous_linearDeltaTerm {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) :
    Continuous fun ξ : DualUnitBall E ↦
      (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) :=
  (continuous_finset_sum' Finset.univ _ fun j _ ↦
    ((((evalDualCont (x j)).continuous.norm).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.2 hθ)).mul continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg hp (sub_nonneg.2 hθ))).rpow_const
    fun _ ↦ Or.inr (div_nonneg (sub_nonneg.2 hθ) hp)

theorem le_lipWeakLpNorm {p : ℝ} (hp : 0 ≤ p) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) (f : LipUnitBall X) :
    (∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p) ≤ lipWeakLpNorm p σ x' x'' :=
  (exists_sSup_eq_of_continuous (continuous_lipWeakLpTerm hp σ x' x'')).2 f

theorem lipWeakLpNorm_le_iff {p : ℝ} (hp : 0 ≤ p) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) {C : ℝ} :
    lipWeakLpNorm p σ x' x'' ≤ C ↔
      ∀ f : LipUnitBall X, (∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p) ≤ C :=
  ⟨fun h f ↦ (le_lipWeakLpNorm hp σ x' x'' f).trans h,
   fun h ↦ csSup_le ⟨_, 0, rfl⟩ fun _ ⟨f, hf⟩ ↦ hf ▸ h f⟩

theorem le_lipDeltaNorm {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) (f : LipUnitBall X) :
    (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
      dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤ lipDeltaNorm p θ σ x' x'' :=
  (exists_sSup_eq_of_continuous (continuous_lipDeltaTerm hp hθ σ x' x'')).2 f

theorem lipDeltaNorm_le_iff {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) {C : ℝ} :
    lipDeltaNorm p θ σ x' x'' ≤ C ↔
      ∀ f : LipUnitBall X, (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
        dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤ C :=
  ⟨fun h f ↦ (le_lipDeltaNorm hp hθ σ x' x'' f).trans h,
   fun h ↦ csSup_le ⟨_, 0, rfl⟩ fun _ ⟨f, hf⟩ ↦ hf ▸ h f⟩

/-- Attainment of `lipDeltaNorm` by compactness of `LipUnitBall X`. -/
theorem exists_attaining_lipDeltaNorm {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {X : PointedMetricSpace} {m : ℕ} (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    ∃ f : LipUnitBall X, lipDeltaNorm p θ σ x' x'' =
      (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
        dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) :=
  (exists_sSup_eq_of_continuous (continuous_lipDeltaTerm hp hθ σ x' x'')).1

theorem le_linearDeltaNorm {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) (ξ : DualUnitBall E) :
    (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤
      linearDeltaNorm p θ x :=
  (exists_sSup_eq_of_continuous (continuous_linearDeltaTerm hp hθ x)).2 ξ

theorem linearDeltaNorm_le_iff {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) {C : ℝ} :
    linearDeltaNorm p θ x ≤ C ↔
      ∀ ξ : DualUnitBall E,
        (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤ C :=
  ⟨fun h ξ ↦ (le_linearDeltaNorm hp hθ x ξ).trans h,
   fun h ↦ csSup_le ⟨_, 0, rfl⟩ fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ h ξ⟩

/-- Attainment of `linearDeltaNorm` by weak-* compactness of `DualUnitBall E`. -/
theorem exists_attaining_linearDeltaNorm {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) :
    ∃ ξ : DualUnitBall E, linearDeltaNorm p θ x =
      (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) :=
  (exists_sSup_eq_of_continuous (continuous_linearDeltaTerm hp hθ x)).1

/-- At `θ = 0`, `lipDeltaNorm p 0` agrees with `lipWeakLpNorm p`. -/
theorem lipDeltaNorm_zero_eq_lipWeakLpNorm (p : ℝ) {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    lipDeltaNorm p 0 σ x' x'' = lipWeakLpNorm p σ x' x'' := by
  simp only [lipDeltaNorm, lipWeakLpNorm, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
    div_one]
  congr 1; ext v; simp_rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem lipDeltaNorm_smul {p θ : ℝ} (hp : 0 < p) (hθ : θ < 1) {X : PointedMetricSpace} {m : ℕ}
    (c : ℝ) (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    lipDeltaNorm p θ (fun j ↦ c * σ j) x' x'' = |c| * lipDeltaNorm p θ σ x' x'' := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ
  have hterm (f : LipUnitBall X) :
      (∑ j : Fin m, (|c * σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
        dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) =
      |c| * (∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
        dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) := by
    have hsum : ∑ j : Fin m, (|c * σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) =
        |c| ^ (p / (1 - θ)) * ∑ j : Fin m, (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, mul_assoc, mul_assoc, Real.mul_rpow (abs_nonneg _) (by positivity), mul_assoc]
    rw [hsum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (abs_nonneg _), show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp,
      Real.rpow_one]
  refine le_antisymm ?_ ?_
  · rw [lipDeltaNorm_le_iff hp.le hθ.le]
    exact fun f ↦ (hterm f).le.trans
      (mul_le_mul_of_nonneg_left (le_lipDeltaNorm hp.le hθ.le σ x' x'' f) (abs_nonneg c))
  · obtain ⟨f₀, hf₀⟩ := exists_attaining_lipDeltaNorm hp.le hθ.le σ x' x''
    rw [hf₀, ← hterm f₀]
    exact le_lipDeltaNorm hp.le hθ.le (fun j ↦ c * σ j) x' x'' f₀

/-- Precomposition with a pointed Lipschitz map `A : LipMap X₀ X` multiplies `lipDeltaNorm` by at
most `A.lipConst`. -/
theorem lipDeltaNorm_comp_le {p θ : ℝ} (hp : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X₀ X : PointedMetricSpace} (A : LipMap X₀ X) {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X₀) :
    lipDeltaNorm p θ σ (A ∘ x') (A ∘ x'') ≤ A.lipConst * lipDeltaNorm p θ σ x' x'' := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hq : 0 < p / (1 - θ) := div_pos hp h1θ
  rcases A.lipConst_nonneg.eq_or_lt with hA0 | hApos
  · have hA_eq : ∀ x : X₀, A x = X.basepoint := (A.lipConst_eq_zero_iff).1 hA0.symm
    rw [← hA0, zero_mul, lipDeltaNorm_le_iff hp.le hθ1.le]; intro f
    simp [hA_eq, Real.zero_rpow h1θ.ne', Real.zero_rpow hq.ne', Real.zero_rpow (div_pos h1θ hp).ne']
  · rw [lipDeltaNorm_le_iff hp.le hθ1.le]; intro f
    let g : LipUnitBall X₀ :=
      ⟨fun x ↦ A.lipConst⁻¹ * f (A x), by simp, fun x y ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 A.lipConst_nonneg)]
        exact (mul_le_mul_of_nonneg_left ((f.abs_sub_le_dist _ _).trans
          (A.dist_le_lipConst_mul_dist x y)) (inv_nonneg.2 A.lipConst_nonneg)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hApos.ne', one_mul])⟩
    have hpow :
        ∑ j : Fin m, (|σ j| * |f (A (x' j)) - f (A (x'' j))| ^ (1 - θ) *
          dist (A (x' j)) (A (x'' j)) ^ θ) ^ (p / (1 - θ)) ≤
        A.lipConst ^ (p / (1 - θ)) * ∑ j : Fin m, (|σ j| * |g (x' j) - g (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Real.mul_rpow hApos.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hq.le
      have hfg : |f (A (x' j)) - f (A (x'' j))| = A.lipConst * |g (x' j) - g (x'' j)| := by
        simp only [g, LipUnitBall.coe_mk, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.2 A.lipConst_nonneg), ← mul_assoc,
          mul_inv_cancel₀ hApos.ne', one_mul]
      calc
        |σ j| * |f (A (x' j)) - f (A (x'' j))| ^ (1 - θ) * dist (A (x' j)) (A (x'' j)) ^ θ
            ≤ |σ j| * (A.lipConst * |g (x' j) - g (x'' j)|) ^ (1 - θ) *
              (A.lipConst * dist (x' j) (x'' j)) ^ θ := by
          rw [hfg]; exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (A.dist_le_lipConst_mul_dist _ _) hθ0) (by positivity)
        _ = (A.lipConst ^ (1 - θ) * A.lipConst ^ θ) *
              (|σ j| * |g (x' j) - g (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) := by
          rw [Real.mul_rpow hApos.le (abs_nonneg _), Real.mul_rpow hApos.le dist_nonneg]; ring
        _ = A.lipConst * (|σ j| * |g (x' j) - g (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) := by
          rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
    calc
      (∑ j : Fin m, (|σ j| * |f ((A ∘ x') j) - f ((A ∘ x'') j)| ^ (1 - θ) *
          dist ((A ∘ x') j) ((A ∘ x'') j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p)
          ≤ (A.lipConst ^ (p / (1 - θ)) * ∑ j : Fin m, (|σ j| * |g (x' j) - g (x'' j)| ^ (1 - θ) *
              dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hpow (div_pos h1θ hp).le
      _ = A.lipConst * (∑ j : Fin m, (|σ j| * |g (x' j) - g (x'' j)| ^ (1 - θ) *
            dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) := by
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ← Real.rpow_mul hApos.le, show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp,
          Real.rpow_one]
      _ ≤ A.lipConst * lipDeltaNorm p θ σ x' x'' :=
        mul_le_mul_of_nonneg_left (le_lipDeltaNorm hp.le hθ1.le σ x' x'' g) hApos.le

theorem lipWeakLpNorm_comp_le {p : ℝ} (hp : 0 < p) {X₀ X : PointedMetricSpace}
    (A : LipMap X₀ X) {m : ℕ} (σ : Fin m → ℝ) (x' x'' : Fin m → X₀) :
    lipWeakLpNorm p σ (A ∘ x') (A ∘ x'') ≤ A.lipConst * lipWeakLpNorm p σ x' x'' := by
  simpa only [lipDeltaNorm_zero_eq_lipWeakLpNorm] using
    lipDeltaNorm_comp_le hp le_rfl zero_lt_one A σ x' x''

theorem lipLpNorm_comp_le {p : ℝ} (hp : 0 < p) {Y Z : PointedMetricSpace}
    (B : LipMap Y Z) {m : ℕ} (σ : Fin m → ℝ) (y' y'' : Fin m → Y) :
    lipLpNorm p σ (B ∘ y') (B ∘ y'') ≤ B.lipConst * lipLpNorm p σ y' y'' := by
  have hsum : ∑ j : Fin m, |σ j| ^ p * dist (B (y' j)) (B (y'' j)) ^ p ≤
      B.lipConst ^ p * ∑ j : Fin m, |σ j| ^ p * dist (y' j) (y'' j) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (B.dist_le_lipConst_mul_dist (y' j) (y'' j)) hp.le)
      (Real.rpow_nonneg (abs_nonneg (σ j)) p)
    rwa [Real.mul_rpow B.lipConst_nonneg dist_nonneg, mul_left_comm] at h
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg B.lipConst_nonneg p) (Finset.sum_nonneg fun _ _ ↦ by
    positivity), ← Real.rpow_mul B.lipConst_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
    lipLpNorm]

/-! ### 3. Farmer–Johnson Lipschitz `p`-summing maps -/

/-- Predicate expressing that `T : LipMap X Y` is Lipschitz `p`-summing with constant `C`. -/
@[expose]
def IsLipPSummingWith (p C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
    lipLpNorm p σ (T ∘ x') (T ∘ x'') ≤ C * lipWeakLpNorm p σ x' x''

/-- Equivalence between signed scalar weights and nonnegative weights in `IsLipPSummingWith`. -/
theorem isLipPSummingWith_iff_nonneg (p C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSummingWith p C T ↔
      0 ≤ C ∧ ∀ (m : ℕ) (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) → ∀ (x' x'' : Fin m → X),
        lipLpNorm p lam (T ∘ x') (T ∘ x'') ≤ C * lipWeakLpNorm p lam x' x'' := by
  refine ⟨fun h ↦ ⟨h.1, fun m lam _ x' x'' ↦ h.2 m lam x' x''⟩, fun h ↦ ⟨h.1, fun m σ x' x'' ↦ ?_⟩⟩
  simpa only [lipLpNorm, lipWeakLpNorm, abs_abs] using
    h.2 m (fun j ↦ |σ j|) (fun j ↦ abs_nonneg (σ j)) x' x''

/-- Predicate expressing that `T : LipMap X Y` is Lipschitz `p`-summing. -/
@[expose]
def IsLipPSumming (p : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  ∃ C, IsLipPSummingWith p C T

/-- The Lipschitz `p`-summing norm $\pi_p^L(T)$ of a pointed Lipschitz map. -/
@[expose]
def lipPSummingNorm (p : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : ℝ :=
  sInf {C : ℝ | IsLipPSummingWith p C T}

theorem lipPSummingNorm_nonneg (p : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    0 ≤ lipPSummingNorm p T := Real.sInf_nonneg fun _ (hC : IsLipPSummingWith p _ T) ↦ hC.1

theorem isLipPSummingWith_lipPSummingNorm {p : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipPSumming p T) : IsLipPSummingWith p (lipPSummingNorm p T) T := by
  refine ⟨lipPSummingNorm_nonneg p T, fun m σ x' x'' ↦ ?_⟩
  rcases (lipWeakLpNorm_nonneg p σ x' x'').eq_or_lt with hw0 | hwpos
  · obtain ⟨_, hC₀⟩ := hT
    have hle := hC₀.2 m σ x' x''; rw [← hw0, mul_zero] at hle ⊢; exact hle
  · rw [← div_le_iff₀ hwpos]; exact le_csInf hT fun _ hC ↦ (div_le_iff₀ hwpos).2 (hC.2 m σ x' x'')

theorem lipPSummingNorm_le_iff {p C : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipPSumming p T) : lipPSummingNorm p T ≤ C ↔ IsLipPSummingWith p C T :=
  ⟨fun h ↦ let hw := isLipPSummingWith_lipPSummingNorm hT
    ⟨hw.1.trans h, fun m σ x' x'' ↦ (hw.2 m σ x' x'').trans
      (mul_le_mul_of_nonneg_right h (lipWeakLpNorm_nonneg p σ x' x''))⟩,
   fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.1⟩ h⟩

theorem isLipPSummingWith_imp_lipConst_le {p C : ℝ} (hp : 0 < p) {X Y : PointedMetricSpace}
    {T : LipMap X Y} (hT : IsLipPSummingWith p C T) : T.lipConst ≤ C := by
  refine (T.lipConst_le_iff hT.1).2 fun x' x'' ↦ ?_
  have h := hT.2 1 (fun _ ↦ 1) (fun _ ↦ x') (fun _ ↦ x'')
  rw [lipLpNorm, Fin.sum_univ_one, Function.comp_apply, Function.comp_apply, abs_one,
    Real.one_rpow, one_mul, ← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp.ne',
    Real.rpow_one] at h
  have hW : lipWeakLpNorm p (fun _ : Fin 1 ↦ 1) (fun _ ↦ x') (fun _ ↦ x'') ≤ dist x' x'' := by
    rw [lipWeakLpNorm_le_iff hp.le]; intro f
    rw [Fin.sum_univ_one, abs_one, Real.one_rpow, one_mul, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hp.ne', Real.rpow_one]
    exact f.abs_sub_le_dist x' x''
  exact h.trans (mul_le_mul_of_nonneg_left hW hT.1)

/-- For `0 < p`, the Lipschitz `p`-summing norm dominates the Lipschitz constant. -/
theorem lipConst_le_lipPSummingNorm {p : ℝ} (hp : 0 < p) {X Y : PointedMetricSpace}
    {T : LipMap X Y} (hT : IsLipPSumming p T) : T.lipConst ≤ lipPSummingNorm p T :=
  isLipPSummingWith_imp_lipConst_le hp (isLipPSummingWith_lipPSummingNorm hT)

theorem isLipPSummingWith_comp {p C : ℝ} (hp : 0 < p) {X₀ X Y Z : PointedMetricSpace}
    (B : LipMap Y Z) {T : LipMap X Y} (A : LipMap X₀ X) (hT : IsLipPSummingWith p C T) :
    IsLipPSummingWith p (B.lipConst * C * A.lipConst) (B.comp (T.comp A)) := by
  refine ⟨mul_nonneg (mul_nonneg B.lipConst_nonneg hT.1) A.lipConst_nonneg, fun m σ x' x'' ↦ ?_⟩
  calc
    lipLpNorm p σ ((B.comp (T.comp A)) ∘ x') ((B.comp (T.comp A)) ∘ x'')
        ≤ B.lipConst * lipLpNorm p σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x'')) :=
      lipLpNorm_comp_le hp B σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x''))
    _ ≤ B.lipConst * (C * lipWeakLpNorm p σ (A ∘ x') (A ∘ x'')) :=
      mul_le_mul_of_nonneg_left (hT.2 m σ (A ∘ x') (A ∘ x'')) B.lipConst_nonneg
    _ ≤ B.lipConst * (C * (A.lipConst * lipWeakLpNorm p σ x' x'')) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (lipWeakLpNorm_comp_le hp A σ x' x'') hT.1) B.lipConst_nonneg
    _ = B.lipConst * C * A.lipConst * lipWeakLpNorm p σ x' x'' := by ring

theorem isLipPSumming_comp {p : ℝ} (hp : 0 < p) {X₀ X Y Z : PointedMetricSpace}
    (B : LipMap Y Z) {T : LipMap X Y} (A : LipMap X₀ X) (hT : IsLipPSumming p T) :
    IsLipPSumming p (B.comp (T.comp A)) :=
  let ⟨_, hC⟩ := hT; ⟨_, isLipPSummingWith_comp hp B A hC⟩

/-- Ideal inequality for Lipschitz `p`-summing norms under two-sided composition. -/
theorem lipPSummingNorm_comp_le {p : ℝ} (hp : 0 < p) {X₀ X Y Z : PointedMetricSpace}
    (B : LipMap Y Z) {T : LipMap X Y} (A : LipMap X₀ X) (hT : IsLipPSumming p T) :
    lipPSummingNorm p (B.comp (T.comp A)) ≤ B.lipConst * lipPSummingNorm p T * A.lipConst :=
  (lipPSummingNorm_le_iff (isLipPSumming_comp hp B A hT)).2
    (isLipPSummingWith_comp hp B A (isLipPSummingWith_lipPSummingNorm hT))

private lemma isLipPSummingWith_zero {p : ℝ} (hp : 0 < p) (X : PointedMetricSpace)
    (F : RealBanachSpace) : IsLipPSummingWith p 0 (0 : LipOp X F).toLipMap :=
  ⟨le_rfl, fun m σ x' x'' ↦ by
    simp only [lipLpNorm, Function.comp_apply, LipOp.toLipMap_apply_eq, LipOp.zero_apply,
      dist_self, Real.zero_rpow hp.ne', mul_zero, Finset.sum_const_zero]
    rw [Real.zero_rpow (one_div_pos.2 hp).ne', zero_mul]⟩

@[simp]
theorem lipPSummingNorm_zero {p : ℝ} (hp : 0 < p) (X : PointedMetricSpace) (F : RealBanachSpace) :
    lipPSummingNorm p (0 : LipOp X F).toLipMap = 0 :=
  le_antisymm
    ((lipPSummingNorm_le_iff ⟨0, isLipPSummingWith_zero hp X F⟩).2 (isLipPSummingWith_zero hp X F))
    (lipPSummingNorm_nonneg p _)

private lemma lipLpNorm_smul_lipOp {p : ℝ} (hp : 0 < p) {X : PointedMetricSpace}
    {F : RealBanachSpace} (c : ℝ) (T : LipOp X F) {m : ℕ} (σ : Fin m → ℝ)
    (x' x'' : Fin m → X) :
    lipLpNorm p σ ((c • T).toLipMap ∘ x') ((c • T).toLipMap ∘ x'') =
      |c| * lipLpNorm p σ (T.toLipMap ∘ x') (T.toLipMap ∘ x'') := by
  have hsum : ∑ j : Fin m, |σ j| ^ p *
      dist ((c • T).toLipMap (x' j)) ((c • T).toLipMap (x'' j)) ^ p =
      |c| ^ p * ∑ j : Fin m, |σ j| ^ p * dist (T.toLipMap (x' j)) (T.toLipMap (x'' j)) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : dist ((c • T).toLipMap (x' j)) ((c • T).toLipMap (x'' j)) =
        |c| * dist (T.toLipMap (x' j)) (T.toLipMap (x'' j)) := by
      change dist ((c • T) (x' j)) ((c • T) (x'' j)) = |c| * dist (T (x' j)) (T (x'' j))
      rw [dist_eq_norm, dist_eq_norm, LipOp.smul_apply, LipOp.smul_apply, ← smul_sub,
        norm_smul, Real.norm_eq_abs]
    rw [hd, Real.mul_rpow (abs_nonneg c) dist_nonneg]; ring
  rw [lipLpNorm]; dsimp only [Function.comp_def]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun _ _ ↦ by positivity), ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one, lipLpNorm]

/-- Absolute homogeneity of the Lipschitz `p`-summing norm for `0 < p`. -/
theorem lipPSummingNorm_smul {p : ℝ} (hp : 0 < p) {X : PointedMetricSpace}
    {F : RealBanachSpace} (c : ℝ) (T : LipOp X F) :
    lipPSummingNorm p (c • T).toLipMap = |c| * lipPSummingNorm p T.toLipMap := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul, lipPSummingNorm_zero hp]
  have hpos : 0 < |c| := abs_pos.2 hc
  have hiff (C : ℝ) : IsLipPSummingWith p C (c • T).toLipMap ↔
      IsLipPSummingWith p (C / |c|) T.toLipMap := by
    refine ⟨fun h ↦ ⟨div_nonneg h.1 hpos.le, fun m σ x' x'' ↦ ?_⟩,
      fun h ↦ ⟨(mul_nonneg h.1 hpos.le).trans_eq (div_mul_cancel₀ C hpos.ne'),
        fun m σ x' x'' ↦ ?_⟩⟩
    · have h1 := h.2 m σ x' x''; rw [lipLpNorm_smul_lipOp hp] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ |c|]; exact h1
    · rw [lipLpNorm_smul_lipOp hp]
      have h1 := mul_le_mul_of_nonneg_left (h.2 m σ x' x'') hpos.le
      rwa [← mul_assoc, mul_div_cancel₀ C hpos.ne'] at h1
  by_cases hT : IsLipPSumming p T.toLipMap
  · have hcT : IsLipPSumming p (c • T).toLipMap :=
      let ⟨C, hC⟩ := hT
      ⟨|c| * C, (hiff (|c| * C)).2 (by simpa [mul_div_cancel_left₀ _ hpos.ne'] using hC)⟩
    refine le_antisymm ?_ ?_
    · rw [lipPSummingNorm_le_iff hcT, hiff, mul_div_cancel_left₀ _ hpos.ne']
      exact isLipPSummingWith_lipPSummingNorm hT
    · rw [← le_div_iff₀' hpos, lipPSummingNorm_le_iff hT, ← hiff]
      exact isLipPSummingWith_lipPSummingNorm hcT
  · have hncT : ¬ IsLipPSumming p (c • T).toLipMap := fun ⟨C, hC⟩ ↦ hT ⟨C / |c|, (hiff C).1 hC⟩
    have h1 : {C : ℝ | IsLipPSummingWith p C (c • T).toLipMap} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun C hC ↦ hncT ⟨C, hC⟩
    have h2 : {C : ℝ | IsLipPSummingWith p C T.toLipMap} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun C hC ↦ hT ⟨C, hC⟩
    simp [lipPSummingNorm, h1, h2]

private lemma isLipPSummingWith_lipDual {p : ℝ} (hp : 0 < p) {X : PointedMetricSpace}
    (g : LipDual X) : IsLipPSummingWith p ‖g‖ g.toLipMap := by
  refine ⟨norm_nonneg g, fun m σ x' x'' ↦ ?_⟩
  rcases (norm_nonneg g).eq_or_lt with hg0 | hgpos
  · have hg_zero : g = 0 := LipOp.eq_zero_of_lipConst_eq_zero hg0.symm
    subst hg_zero; simpa [← hg0] using (isLipPSummingWith_zero hp X realBanach).2 m σ x' x''
  · have hle : ‖‖g‖⁻¹ • g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hgpos.le),
        inv_mul_cancel₀ hgpos.ne']
    let f : LipUnitBall X := LipUnitBall.ofLipDual (‖g‖⁻¹ • g) hle
    have hsum : ∑ j : Fin m, |σ j| ^ p * dist (g (x' j)) (g (x'' j)) ^ p =
        ‖g‖ ^ p * ∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : dist (g (x' j)) (g (x'' j)) = ‖g‖ * |f (x' j) - f (x'' j)| := by
        simp only [f, LipUnitBall.ofLipDual_apply, LipOp.smul_apply, smul_eq_mul, Real.dist_eq,
          ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hgpos.le), ← mul_assoc,
          mul_inv_cancel₀ hgpos.ne', one_mul]
      rw [hd, Real.mul_rpow hgpos.le (abs_nonneg _)]; ring
    calc
      lipLpNorm p σ (g.toLipMap ∘ x') (g.toLipMap ∘ x'')
          = (‖g‖ ^ p * ∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p) := by
        rw [lipLpNorm]; dsimp only [Function.comp_def]; rw [← hsum]; rfl
      _ = ‖g‖ * (∑ j : Fin m, |σ j| ^ p * |f (x' j) - f (x'' j)| ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hgpos.le p) (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ← Real.rpow_mul hgpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ‖g‖ * lipWeakLpNorm p σ x' x'' :=
        mul_le_mul_of_nonneg_left (le_lipWeakLpNorm hp.le σ x' x'' f) hgpos.le

/-- Every scalar Lipschitz functional `g : LipDual X` is Lipschitz `p`-summing with norm `‖g‖`. -/
theorem isLipPSumming_lipDual {p : ℝ} (hp : 0 < p) {X : PointedMetricSpace} (g : LipDual X) :
    IsLipPSumming p g.toLipMap := ⟨‖g‖, isLipPSummingWith_lipDual hp g⟩

@[simp]
theorem lipPSummingNorm_lipDual {p : ℝ} (hp : 0 < p) {X : PointedMetricSpace} (g : LipDual X) :
    lipPSummingNorm p g.toLipMap = ‖g‖ := by
  refine le_antisymm
    ((lipPSummingNorm_le_iff (isLipPSumming_lipDual hp g)).2 (isLipPSummingWith_lipDual hp g)) ?_
  simpa [LipOp.lipConst_eq_norm] using lipConst_le_lipPSummingNorm hp (isLipPSumming_lipDual hp g)

/-- Pairing of two Lipschitz operators `S₁ : LipOp X G₁` and `S₂ : LipOp X G₂` into the binary
$\ell_p$-direct sum `lpSumPTwo p G₁ G₂`. -/
@[expose]
def lpSumPTwoPair (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {X : PointedMetricSpace}
    {G₁ G₂ : RealBanachSpace} (S₁ : LipOp X G₁) (S₂ : LipOp X G₂) :
    LipOp X (lpSumPTwo p G₁ G₂) :=
  LipOp.mkOfFun (fun x ↦ lpSumPTwoMk p (S₁ x) (S₂ x))
    (by
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      refine ⟨⟨‖S₁‖ + ‖S₂‖, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, lpSumPTwoMk_sub]
      have hlp := Real.Lp_add_le (Finset.univ : Finset (Fin 2))
        ![‖S₁ x - S₁ y‖, 0] ![0, ‖S₂ x - S₂ y‖] hp1
      have hL : (∑ i : Fin 2, |![‖S₁ x - S₁ y‖, 0] i + ![0, ‖S₂ x - S₂ y‖] i| ^ p.toReal) ^
          (1 / p.toReal) = ‖lpSumPTwoMk p (S₁ x - S₁ y) (S₂ x - S₂ y)‖ := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero,
          zero_add, abs_of_nonneg (norm_nonneg _), ← norm_lpSumPTwoMk_rpow hp,
          ← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
      have hR₁ : (∑ i : Fin 2, |![‖S₁ x - S₁ y‖, 0] i| ^ p.toReal) ^ (1 / p.toReal) =
          ‖S₁ x - S₁ y‖ := by
        rw [Fin.sum_univ_two]; simp [Real.zero_rpow hp0.ne', ← Real.rpow_mul (norm_nonneg _),
          one_div, mul_inv_cancel₀ hp0.ne']
      have hR₂ : (∑ i : Fin 2, |![0, ‖S₂ x - S₂ y‖] i| ^ p.toReal) ^ (1 / p.toReal) =
          ‖S₂ x - S₂ y‖ := by
        rw [Fin.sum_univ_two]; simp [Real.zero_rpow hp0.ne', ← Real.rpow_mul (norm_nonneg _),
          one_div, mul_inv_cancel₀ hp0.ne']
      rw [hL, hR₁, hR₂] at hlp
      exact hlp.trans ((add_le_add (S₁.norm_sub_le_norm_mul_dist x y)
        (S₂.norm_sub_le_norm_mul_dist x y)).trans_eq (add_mul _ _ _).symm))
    (by simp)

@[simp]
theorem lpSumPTwoPair_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {X : PointedMetricSpace}
    {G₁ G₂ : RealBanachSpace} (S₁ : LipOp X G₁) (S₂ : LipOp X G₂) (x : X) :
    lpSumPTwoPair p hp S₁ S₂ x = lpSumPTwoMk p (S₁ x) (S₂ x) := rfl

/-- The pairing `x ↦ lpSumPTwoMk p (S₁ x) (S₂ x)` is Lipschitz `p.toReal`-summing whenever `S₁` and
`S₂` are, with `π_p^L(S₁, S₂) ≤ (π_p^L(S₁)^p + π_p^L(S₂)^p)^(1/p)`. -/
theorem lipPSummingNorm_lpSumPTwo_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : PointedMetricSpace} {G₁ G₂ : RealBanachSpace}
    {S₁ : LipOp X G₁} {S₂ : LipOp X G₂}
    (hS₁ : IsLipPSumming p.toReal S₁.toLipMap) (hS₂ : IsLipPSumming p.toReal S₂.toLipMap) :
    IsLipPSumming p.toReal (lpSumPTwoPair p hp S₁ S₂).toLipMap ∧
      lipPSummingNorm p.toReal (lpSumPTwoPair p hp S₁ S₂).toLipMap ≤
        (lipPSummingNorm p.toReal S₁.toLipMap ^ p.toReal +
          lipPSummingNorm p.toReal S₂.toLipMap ^ p.toReal) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  set q := p.toReal
  set C₁ := lipPSummingNorm q S₁.toLipMap
  set C₂ := lipPSummingNorm q S₂.toLipMap
  have hw₁ := isLipPSummingWith_lipPSummingNorm hS₁
  have hw₂ := isLipPSummingWith_lipPSummingNorm hS₂
  have hC₁ : 0 ≤ C₁ ^ q := Real.rpow_nonneg hw₁.1 q
  have hC₂ : 0 ≤ C₂ ^ q := Real.rpow_nonneg hw₂.1 q
  have hpair : IsLipPSummingWith q ((C₁ ^ q + C₂ ^ q) ^ (1 / q))
      (lpSumPTwoPair p hp S₁ S₂).toLipMap := by
    refine ⟨Real.rpow_nonneg (add_nonneg hC₁ hC₂) _, fun m σ x' x'' ↦ ?_⟩
    set W := lipWeakLpNorm q σ x' x''; have hW : 0 ≤ W := lipWeakLpNorm_nonneg q σ x' x''
    have hb₁ : ∑ j : Fin m, |σ j| ^ q * dist (S₁ (x' j)) (S₁ (x'' j)) ^ q ≤ (C₁ * W) ^ q := by
      have h := hw₁.2 m σ x' x''
      rwa [lipLpNorm, one_div, Real.rpow_inv_le_iff_of_pos
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hw₁.1 hW) hq] at h
    have hb₂ : ∑ j : Fin m, |σ j| ^ q * dist (S₂ (x' j)) (S₂ (x'' j)) ^ q ≤ (C₂ * W) ^ q := by
      have h := hw₂.2 m σ x' x''
      rwa [lipLpNorm, one_div, Real.rpow_inv_le_iff_of_pos
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hw₂.1 hW) hq] at h
    have hsum : ∑ j : Fin m, |σ j| ^ q *
          dist ((lpSumPTwoPair p hp S₁ S₂).toLipMap (x' j))
            ((lpSumPTwoPair p hp S₁ S₂).toLipMap (x'' j)) ^ q ≤
        ((C₁ ^ q + C₂ ^ q) ^ q⁻¹ * W) ^ q :=
      calc
        ∑ j : Fin m, |σ j| ^ q *
            dist ((lpSumPTwoPair p hp S₁ S₂).toLipMap (x' j))
              ((lpSumPTwoPair p hp S₁ S₂).toLipMap (x'' j)) ^ q
            = ∑ j : Fin m, |σ j| ^ q *
                (dist (S₁ (x' j)) (S₁ (x'' j)) ^ q + dist (S₂ (x' j)) (S₂ (x'' j)) ^ q) :=
          Finset.sum_congr rfl fun j _ ↦ by
            congr 1; change dist (lpSumPTwoMk p (S₁ (x' j)) (S₂ (x' j)))
              (lpSumPTwoMk p (S₁ (x'' j)) (S₂ (x'' j))) ^ q = _
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, lpSumPTwoMk_sub, norm_lpSumPTwoMk_rpow hp]
        _ = (∑ j : Fin m, |σ j| ^ q * dist (S₁ (x' j)) (S₁ (x'' j)) ^ q) +
            (∑ j : Fin m, |σ j| ^ q * dist (S₂ (x' j)) (S₂ (x'' j)) ^ q) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ (C₁ * W) ^ q + (C₂ * W) ^ q := add_le_add hb₁ hb₂
        _ = ((C₁ ^ q + C₂ ^ q) ^ q⁻¹ * W) ^ q := by
          rw [Real.mul_rpow hw₁.1 hW, Real.mul_rpow hw₂.1 hW, ← add_mul,
            Real.mul_rpow (Real.rpow_nonneg (add_nonneg hC₁ hC₂) _) hW,
            ← Real.rpow_mul (add_nonneg hC₁ hC₂), inv_mul_cancel₀ hq.ne', Real.rpow_one]
    rw [lipLpNorm, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (Real.rpow_nonneg (add_nonneg hC₁ hC₂) _) hW) hq]
    exact hsum
  have hmem : IsLipPSumming q (lpSumPTwoPair p hp S₁ S₂).toLipMap := ⟨_, hpair⟩
  exact ⟨hmem, (lipPSummingNorm_le_iff hmem).2 hpair⟩

lemma lipUnitBallEvalLp_lipschitz (X : PointedMetricSpace) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x : X ↦ ContinuousMap.toLp p μ ℝ (LipUnitBall.evalCont x)) := by
  refine ⟨1, LipschitzWith.of_dist_le_mul fun x' x'' ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  have heval : ‖LipUnitBall.evalCont x' - LipUnitBall.evalCont x''‖ ≤ dist x' x'' :=
    (ContinuousMap.norm_le _ dist_nonneg).2 fun f ↦ by
      simpa [Real.norm_eq_abs] using f.abs_sub_le_dist x' x''
  exact (norm_toLp_apply_le_of_prob p μ (LipUnitBall.evalCont x' - LipUnitBall.evalCont x'')).trans
    heval

/-- Canonical pointed Lipschitz evaluation operator `X → L^p(μ)` for a probability measure `μ` on
`LipUnitBall X`. -/
@[expose]
def lipUnitBallEvalLp (X : PointedMetricSpace) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] :
    LipOp X (RealBanachSpace.of (Lp ℝ p μ)) :=
  LipOp.mkOfFun (fun x ↦ ContinuousMap.toLp p μ ℝ (LipUnitBall.evalCont x))
    (lipUnitBallEvalLp_lipschitz X p μ)
    (by have hev : LipUnitBall.evalCont X.basepoint = 0 := by ext f; simp
        rw [hev, map_zero])

@[simp] theorem lipUnitBallEvalLp_apply (X : PointedMetricSpace) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] (x : X) :
    lipUnitBallEvalLp X p μ x = ContinuousMap.toLp p μ ℝ (LipUnitBall.evalCont x) := rfl

private theorem coeFn_lipUnitBallEvalLp_sub (X : PointedMetricSpace) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] (x' x'' : X) :
    lipUnitBallEvalLp X p μ x' - lipUnitBallEvalLp X p μ x'' =ᵐ[μ]
      fun f : LipUnitBall X ↦ f x' - f x'' := by
  rw [lipUnitBallEvalLp_apply, lipUnitBallEvalLp_apply, ← map_sub]
  exact (ContinuousMap.coeFn_toLp μ _).trans (.of_eq rfl)

/-- Norm of a difference under `lipUnitBallEvalLp` for finite `p ≥ 1`. -/
theorem norm_lipUnitBallEvalLp_sub {X : PointedMetricSpace} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] (x' x'' : X) :
    ‖lipUnitBallEvalLp X p μ x' - lipUnitBallEvalLp X p μ x''‖ =
      (∫ f : LipUnitBall X, |f x' - f x''| ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hae := coeFn_lipUnitBallEvalLp_sub X p μ x' x''
  have hmem : MemLp (fun f : LipUnitBall X ↦ f x' - f x'') p μ :=
    (Lp.memLp (lipUnitBallEvalLp X p μ x' - lipUnitBallEvalLp X p μ x'')).ae_eq hae
  rw [Lp.norm_def, eLpNorm_congr_ae hae, hmem.eLpNorm_eq_integral_rpow_norm hp0 hp,
    ENNReal.toReal_ofReal (by positivity), one_div]
  simp_rw [Real.norm_eq_abs]

/-- For finite `p ≥ 1`, `lipUnitBallEvalLp X p μ` is Lipschitz `p.toReal`-summing with
constant `1`. -/
theorem isLipPSummingWith_lipUnitBallEvalLp_one {X : PointedMetricSpace} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] :
    IsLipPSummingWith p.toReal 1 (lipUnitBallEvalLp X p μ).toLipMap := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  refine ⟨zero_le_one, fun m σ x' x'' ↦ ?_⟩
  set W := lipWeakLpNorm p.toReal σ x' x''
  have hW : 0 ≤ W := lipWeakLpNorm_nonneg p.toReal σ x' x''
  have hint (j : Fin m) :
      Integrable (fun f : LipUnitBall X ↦ |f (x' j) - f (x'' j)| ^ p.toReal) μ :=
    continuousMap_integrable μ (LipUnitBall.evalDiffRpow (x' j) (x'' j) hq.le)
  have hsum : ∑ j : Fin m, |σ j| ^ p.toReal *
        dist ((lipUnitBallEvalLp X p μ).toLipMap (x' j))
          ((lipUnitBallEvalLp X p μ).toLipMap (x'' j)) ^ p.toReal ≤ (1 * W) ^ p.toReal :=
    calc
      ∑ j : Fin m, |σ j| ^ p.toReal *
          dist ((lipUnitBallEvalLp X p μ).toLipMap (x' j))
            ((lipUnitBallEvalLp X p μ).toLipMap (x'' j)) ^ p.toReal
          = ∑ j : Fin m, |σ j| ^ p.toReal *
              ∫ f : LipUnitBall X, |f (x' j) - f (x'' j)| ^ p.toReal ∂μ :=
        Finset.sum_congr rfl fun j _ ↦ by
          congr 1; change dist (lipUnitBallEvalLp X p μ (x' j))
            (lipUnitBallEvalLp X p μ (x'' j)) ^ p.toReal = _
          rw [dist_eq_norm, norm_lipUnitBallEvalLp_sub hp μ,
            ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
            one_div_mul_cancel hq.ne', Real.rpow_one]
      _ = ∫ f : LipUnitBall X, ∑ j : Fin m,
            |σ j| ^ p.toReal * |f (x' j) - f (x'' j)| ^ p.toReal ∂μ := by
        simp_rw [← integral_const_mul]
        exact (integral_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul _).symm
      _ ≤ ∫ _ : LipUnitBall X, W ^ p.toReal ∂μ :=
        integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul _)
          (integrable_const _) fun f ↦ by
            have hf := le_lipWeakLpNorm hq.le σ x' x'' f
            rwa [one_div, Real.rpow_inv_le_iff_of_pos
              (Finset.sum_nonneg fun _ _ ↦ by positivity) hW hq] at hf
      _ = (1 * W) ^ p.toReal := by simp
  rw [lipLpNorm, one_div, Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq]
  exact hsum

theorem lipPSummingNorm_lipUnitBallEvalLp_le_one {X : PointedMetricSpace} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] :
    lipPSummingNorm p.toReal (lipUnitBallEvalLp X p μ).toLipMap ≤ 1 :=
  (lipPSummingNorm_le_iff ⟨1, isLipPSummingWith_lipUnitBallEvalLp_one hp μ⟩).2
    (isLipPSummingWith_lipUnitBallEvalLp_one hp μ)

/-! ### 4. General Lipschitz `(p, θ)`-summing Pietsch domination theorem -/

/-- Continuous interpolative integrand
$f \mapsto (|f(x') - f(x'')|^{1-\theta} d_X(x', x'')^\theta)^{p/(1-\theta)}$ on $B_{X^\#}$. -/
@[expose]
def evalDeltaRpow {X : PointedMetricSpace} (x' x'' : X) {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1) :
    C(LipUnitBall X, ℝ) where
  toFun f := (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ))
  continuous_toFun :=
    ((LipUnitBall.evalDiffRpow x' x'' (sub_nonneg.2 hθ)).continuous.mul
      continuous_const).rpow_const fun _ ↦ Or.inr (div_nonneg hp (sub_nonneg.2 hθ))

@[simp] theorem evalDeltaRpow_apply {X : PointedMetricSpace} (x' x'' : X) {p θ : ℝ} (hp : 0 ≤ p)
    (hθ : θ ≤ 1) (f : LipUnitBall X) :
    evalDeltaRpow x' x'' hp hθ f =
      (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) := rfl

private theorem exists_sum_lt_of_lipPThetaSumming {p θ C : ℝ} (hp : 1 ≤ p)
    (hθ1 : θ < 1) (hC : 0 ≤ C) {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
      lipLpNorm (p / (1 - θ)) σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm p θ σ x' x'')
    (w : (X × X) →₀ ℝ) (hw : ∀ z, 0 ≤ w z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : LipUnitBall X, ∑ z ∈ w.support, w z * (dist (T z.1) (T z.2) ^ (p / (1 - θ)) -
      C ^ (p / (1 - θ)) * (|f z.1 - f z.2| ^ (1 - θ) * dist z.1 z.2 ^ θ) ^ (p / (1 - θ))) < δ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set q := p / (1 - θ); have hq : 0 < q := div_pos hp0 h1θ
  have hq_inv : 1 / q = (1 - θ) / p := one_div_div p (1 - θ)
  by_contra! hge
  set s := w.support; set m := Fintype.card s; let e := Fintype.equivFin s
  let z : Fin m → X × X := fun j ↦ (e.symm j).1
  let x' : Fin m → X := fun j ↦ (z j).1; let x'' : Fin m → X := fun j ↦ (z j).2
  let σ : Fin m → ℝ := fun j ↦ w (z j) ^ ((1 - θ) / p)
  have hσ_pow (j : Fin m) : |σ j| ^ q = w (z j) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hw (z j)) _), ← Real.rpow_mul (hw (z j)),
      show ((1 - θ) / p) * q = 1 by dsimp [q]; field_simp, Real.rpow_one]
  set A := ∑ u ∈ s, w u * dist (T u.1) (T u.2) ^ q
  have hA : lipLpNorm q σ (T ∘ x') (T ∘ x'') = A ^ ((1 - θ) / p) := by
    rw [lipLpNorm, hq_inv]; congr 1; dsimp only [Function.comp_def]
    calc
      ∑ j : Fin m, |σ j| ^ q * dist (T (x' j)) (T (x'' j)) ^ q
          = ∑ j : Fin m, w (z j) * dist (T (z j).1) (T (z j).2) ^ q :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hσ_pow j]
      _ = ∑ u : s, w u.1 * dist (T u.1.1) (T u.1.2) ^ q :=
        Equiv.sum_comp e.symm fun u : s ↦ w u.1 * dist (T u.1.1) (T u.1.2) ^ q
      _ = A := Finset.sum_coe_sort s fun u ↦ w u * dist (T u.1) (T u.2) ^ q
  have hge' (f : LipUnitBall X) :
      C ^ q * ∑ u ∈ s, w u * (|f u.1 - f u.2| ^ (1 - θ) * dist u.1 u.2 ^ θ) ^ q ≤ A - δ := by
    have hf := hge f; simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hf ⊢
    simp only [mul_left_comm (C ^ q)]; linarith
  have hAδ : 0 ≤ A - δ := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (by positivity))).trans (hge' 0)
  have hdelta : lipDeltaNorm p θ (fun j ↦ C * σ j) x' x'' ≤ (A - δ) ^ ((1 - θ) / p) := by
    rw [lipDeltaNorm_le_iff hp0.le hθ1.le]; intro f
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (div_pos h1θ hp0).le
    calc
      ∑ j : Fin m, (|C * σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q
          = C ^ q * ∑ j : Fin m, w (z j) *
              (|f (z j).1 - f (z j).2| ^ (1 - θ) * dist (z j).1 (z j).2 ^ θ) ^ q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg hC, mul_assoc, mul_assoc,
          Real.mul_rpow hC (mul_nonneg (abs_nonneg _) (by positivity)),
          Real.mul_rpow (abs_nonneg _) (by positivity), hσ_pow j]
      _ = C ^ q * ∑ u : s, w u.1 * (|f u.1.1 - f u.1.2| ^ (1 - θ) * dist u.1.1 u.1.2 ^ θ) ^ q :=
        congrArg (C ^ q * ·) (Equiv.sum_comp e.symm fun u : s ↦
          w u.1 * (|f u.1.1 - f u.1.2| ^ (1 - θ) * dist u.1.1 u.1.2 ^ θ) ^ q)
      _ = C ^ q * ∑ u ∈ s, w u * (|f u.1 - f u.2| ^ (1 - θ) * dist u.1 u.2 ^ θ) ^ q := by
        rw [Finset.sum_coe_sort s fun u ↦ w u * (|f u.1 - f u.2| ^ (1 - θ) * dist u.1 u.2 ^ θ) ^ q]
      _ ≤ A - δ := hge' f
  have hmain : A ^ ((1 - θ) / p) ≤ (A - δ) ^ ((1 - θ) / p) :=
    calc
      A ^ ((1 - θ) / p) = lipLpNorm q σ (T ∘ x') (T ∘ x'') := hA.symm
      _ ≤ C * lipDeltaNorm p θ σ x' x'' := hT m σ x' x''
      _ = lipDeltaNorm p θ (fun j ↦ C * σ j) x' x'' := by
        rw [lipDeltaNorm_smul hp0 hθ1 C σ, abs_of_nonneg hC]
      _ ≤ (A - δ) ^ ((1 - θ) / p) := hdelta
  rw [Real.rpow_le_rpow_iff (hAδ.trans (by linarith)) hAδ (div_pos h1θ hp0)] at hmain
  linarith

private theorem exists_separating_functional_lip {p θ C : ℝ} (hp : 1 ≤ p)
    (hθ1 : θ < 1) (hC : 0 ≤ C) {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
      lipLpNorm (p / (1 - θ)) σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm p θ σ x' x'') :
    ∃ L : StrongDual ℝ C(LipUnitBall X, ℝ), L 1 < 0 ∧ (∀ h, 0 ≤ h → L h ≤ 0) ∧
      ∀ x' x'' : X, C ^ (p / (1 - θ)) * L (evalDeltaRpow x' x'' (zero_le_one.trans hp) hθ1.le) ≤
        dist (T x') (T x'') ^ (p / (1 - θ)) * L 1 := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let g : (X × X) → C(LipUnitBall X, ℝ) := fun z ↦
    dist (T z.1) (T z.2) ^ (p / (1 - θ)) • 1 -
      C ^ (p / (1 - θ)) • evalDeltaRpow z.1 z.2 hp0 hθ1.le
  let Φ : ((X × X) →₀ ℝ) →ₗ[ℝ] C(LipUnitBall X, ℝ) := Finsupp.linearCombination ℝ g
  have hΦ (w : (X × X) →₀ ℝ) (f : LipUnitBall X) : Φ w f = ∑ z ∈ w.support,
      w z * (dist (T z.1) (T z.2) ^ (p / (1 - θ)) - C ^ (p / (1 - θ)) *
        (|f z.1 - f z.2| ^ (1 - θ) * dist z.1 z.2 ^ θ) ^ (p / (1 - θ))) := by
    simp only [Φ, g, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, ContinuousMap.coe_sub, ContinuousMap.coe_one, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, evalDeltaRpow_apply]
  have hdisj : Disjoint {h : C(LipUnitBall X, ℝ) | ∃ δ > 0, ∀ f, δ ≤ h f} (Φ '' Set.Ici 0) := by
    rw [Set.disjoint_left]; rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
    obtain ⟨f, hf⟩ := exists_sum_lt_of_lipPThetaSumming hp hθ1 hC hT w (Finsupp.le_def.1 hw) hδ
    exact (hhδ f).not_gt (hΦ w f ▸ hf)
  obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
    ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
  have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
  refine ⟨L, (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu,
    fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh, fun x' x'' ↦ ?_⟩
  have hgx := LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
    (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single (x', x'') 1)
    (Finsupp.single_nonneg.2 zero_le_one)
  have hgx' : 0 ≤ L (g (x', x'')) := by simpa [Φ] using hgx
  simpa [g, sub_nonneg] using hgx'

/-- **Lipschitz `(p, θ)`-summing Pietsch domination theorem** (`1 ≤ p`, `0 ≤ θ < 1`): `T` satisfies
the $\delta_{p,\theta}^L$-summing inequality with constant `C ≥ 0` if and only if there is a regular
Borel probability measure `μ` on `LipUnitBall X` dominating `dist (T x') (T x'')` by `C` times the
interpolated $L^{p/(1-\theta)}(\mu)$ norm. -/
theorem lipPThetaSumming_le_iff_exists_measure {p θ C : ℝ} (hp : 1 ≤ p) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hC : 0 ≤ C) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
      lipLpNorm (p / (1 - θ)) σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm p θ σ x' x'') ↔
      ∃ μ : Measure (LipUnitBall X), IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ x' x'' : X, dist (T x') (T x'') ≤ C *
          (∫ f : LipUnitBall X, (|f x' - f x''| ^ (1 - θ) *
            dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; set q := p / (1 - θ)
  have hq1 : 1 ≤ q := (one_le_div h1θ).2 (by linarith)
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hp0 : 0 < p := (mul_pos hq h1θ).trans_eq (div_mul_cancel₀ p h1θ.ne')
  have hq_inv : 1 / q = (1 - θ) / p := one_div_div p (1 - θ)
  constructor
  · intro hT
    obtain ⟨L, hL1, hLpos, hLx⟩ := exists_separating_functional_lip hp hθ1 hC hT
    obtain ⟨μ, hμ, hreg, hμL⟩ := (-L.toLinearMap).exists_isProbabilityMeasure_integral_eq_div
      (neg_pos.2 hL1) fun h hh ↦ neg_nonneg.2 (hLpos h hh)
    refine ⟨μ, hμ, hreg, fun x' x'' ↦ ?_⟩
    have hI : ∫ f : LipUnitBall X, (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ q ∂μ =
        L (evalDeltaRpow x' x'' hp0.le hθ1.le) / L 1 := by
      simpa [neg_div_neg_eq] using hμL (evalDeltaRpow x' x'' hp0.le hθ1.le)
    rw [← hq_inv, Real.le_mul_rpow_one_div_iff dist_nonneg hC
      (integral_nonneg fun _ ↦ by positivity) hq, hI, mul_div_assoc', le_div_iff_of_neg hL1]
    exact hLx x' x''
  · rintro ⟨μ, hμ, _, hT⟩ m σ x' x''
    set W := lipDeltaNorm p θ σ x' x''; have hW : 0 ≤ W := lipDeltaNorm_nonneg p θ σ x' x''
    have hcont (j : Fin m) : Continuous fun f : LipUnitBall X ↦
        (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q :=
      ((continuous_const.mul (LipUnitBall.evalDiffRpow (x' j) (x'' j) h1θ.le).continuous).mul
        continuous_const).rpow_const fun _ ↦ Or.inr hq.le
    have hint (j : Fin m) : Integrable (fun f : LipUnitBall X ↦
        (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q) μ :=
      continuousMap_integrable μ ⟨_, hcont j⟩
    have hsum : ∑ j : Fin m, |σ j| ^ q * dist (T (x' j)) (T (x'' j)) ^ q ≤ (C * W) ^ q :=
      calc
        ∑ j : Fin m, |σ j| ^ q * dist (T (x' j)) (T (x'' j)) ^ q
            ≤ ∑ j : Fin m, |σ j| ^ q * (C ^ q * ∫ f : LipUnitBall X,
                (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q ∂μ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((Real.le_mul_rpow_one_div_iff dist_nonneg hC
              (integral_nonneg fun _ ↦ by positivity) hq).1 (hq_inv ▸ hT (x' j) (x'' j)))
            (by positivity)
        _ = ∑ j : Fin m, C ^ q * ∫ f : LipUnitBall X,
              (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q ∂μ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_left_comm, ← integral_const_mul]; congr 1
            exact integral_congr_ae (.of_eq (funext fun f ↦ by
              rw [mul_assoc (|σ j|), Real.mul_rpow (abs_nonneg _) (by positivity)]))
        _ = C ^ q * ∫ f : LipUnitBall X, ∑ j : Fin m,
              (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ q ∂μ := by
          rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hint j]
        _ ≤ C ^ q * ∫ _ : LipUnitBall X, W ^ q ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono
            (integrable_finsetSum Finset.univ fun j _ ↦ hint j) (integrable_const _) fun f ↦ by
              have hf := le_lipDeltaNorm hp0.le hθ1.le σ x' x'' f
              rwa [← hq_inv, one_div, Real.rpow_inv_le_iff_of_pos
                (Finset.sum_nonneg fun _ _ ↦ by positivity) hW hq] at hf) (by positivity)
        _ = (C * W) ^ q := by simp [Real.mul_rpow hC hW]
    rw [lipLpNorm, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hC hW) hq]
    exact hsum

/-- **Farmer–Johnson Pietsch domination theorem** (`1 ≤ p`): `T : LipMap X Y` is Lipschitz
`p`-summing with constant `C ≥ 0` if and only if there is a regular Borel probability measure `μ` on
`LipUnitBall X` with `dist (T x') (T x'') ≤ C * (∫ f, |f x' - f x''|^p ∂μ)^(1/p)` for all
`x', x'' : X`. -/
theorem isLipPSummingWith_iff_exists_measure {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSummingWith p C T ↔
      ∃ μ : Measure (LipUnitBall X), IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ x' x'' : X, dist (T x') (T x'') ≤ C *
          (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p) := by
  have hiff := lipPThetaSumming_le_iff_exists_measure hp le_rfl zero_lt_one hC T
  simp only [sub_zero, div_one, Real.rpow_one, Real.rpow_zero, mul_one,
    lipDeltaNorm_zero_eq_lipWeakLpNorm] at hiff
  refine ⟨fun h ↦ hiff.1 h.2, fun h ↦ ⟨hC, hiff.2 h⟩⟩

/-- Every Lipschitz `p`-summing map (`1 ≤ p`) admits a dominating regular Borel probability measure
on `LipUnitBall X` with constant `lipPSummingNorm p T`. -/
theorem exists_measure_of_isLipPSumming {p : ℝ} (hp : 1 ≤ p) {X Y : PointedMetricSpace}
    {T : LipMap X Y} (hT : IsLipPSumming p T) :
    ∃ μ : Measure (LipUnitBall X), IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ x' x'' : X, dist (T x') (T x'') ≤ lipPSummingNorm p T *
        (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p) :=
  (isLipPSummingWith_iff_exists_measure hp (lipPSummingNorm_nonneg p T) T).1
    (isLipPSummingWith_lipPSummingNorm hT)

/-- Clamped extended-real exponent `max 1 (ENNReal.ofReal p)`, agreeing with `ENNReal.ofReal p`
for all `1 ≤ p` while unconditionally satisfying `1 ≤ expOfReal p`. -/
@[expose]
def expOfReal (p : ℝ) : ℝ≥0∞ := max 1 (ENNReal.ofReal p)

/-- Unconditional `Fact (1 ≤ expOfReal p)` instance for the clamped exponent `expOfReal p`. -/
instance instFactOneLeExpOfReal (p : ℝ) : Fact (1 ≤ expOfReal p) := ⟨le_max_left _ _⟩

/-- Whenever `1 ≤ p`, `expOfReal p` coincides with `ENNReal.ofReal p`. -/
@[simp] theorem expOfReal_eq_ofReal {p : ℝ} (hp : 1 ≤ p) : expOfReal p = ENNReal.ofReal p :=
  max_eq_right (by simpa using ENNReal.ofReal_le_ofReal hp)

/-- The clamped exponent `expOfReal p` is strictly finite for every `p : ℝ`. -/
theorem expOfReal_ne_top (p : ℝ) : expOfReal p ≠ ∞ :=
  (max_lt_iff.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩).ne

/-- Whenever `1 ≤ p`, `(expOfReal p).toReal = p`. -/
theorem toReal_expOfReal {p : ℝ} (hp : 1 ≤ p) : (expOfReal p).toReal = p := by
  rw [expOfReal_eq_ofReal hp, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

end Papers.arxiv_1806_06060
