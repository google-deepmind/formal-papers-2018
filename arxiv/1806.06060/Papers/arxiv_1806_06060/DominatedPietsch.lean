module

public import Papers.arxiv_1806_06060.Dominated

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Lipschitz `(p, θ, q, ν)`-Dominated Operators: Pietsch Characterization and Completeness

Pietsch-type two-measure and $\ell_{r'}$ sequence-norm characterizations, completeness, and
Banach nonlinear ideal structure for Lipschitz $(p, \theta, q, \nu)$-dominated operators
$\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ ($1 \le p, q < \infty$, $0 \le \theta, \nu < 1$, and
$1 \le r < \infty$ with $\frac{1}{r} + \frac{1 - \theta}{p} + \frac{1 - \nu}{q} = 1$ and
$\frac{1}{r} + \frac{1}{r'} = 1$):
- equivalence between factor domination, two-measure Pietsch-type domination on $B_{X^\#}$ and
  $B_{F^{**}}$, and the $\ell_{r'}$ sequence-norm bound against $\delta^L_{p,\theta}$ and
  $\delta_{q,\nu}$, together with exact equality of the infima and attainment at
  $D^L_{(p, \theta, q, \nu)}(T)$;
- completeness of $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ and the Banach nonlinear ideal
  $[\mathcal{D}^L_{(p, \theta, q, \nu)}, D^L_{(p, \theta, q, \nu)}]$.

## Main declarations

- `IsLipDominatedMeasureWith`, `IsLipDominatedSeqWith`, `lipDominated_iff_measure_iff_seq`,
  `lipDominatedNorm_eq_sInf_measure`, `lipDominatedNorm_eq_sInf_seq`,
  `isLipDominatedSeqWith_lipDominatedNorm`, `isLipDominatedMeasureWith_lipDominatedNorm`.
- `isComplete_lipDominated`, `instCompleteSpaceLipDominatedSpace`, `lipDominatedIdeal`.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Subsection 3.4
  (lines 996–1138):
  - Theorem 3 (lines 996–1095):
    `IsLipDominatedMeasureWith`, `IsLipDominatedSeqWith`, `lipDominated_iff_measure_iff_seq`,
    `isLipDominatedSeqWith_lipDominatedNorm`, `isLipDominatedMeasureWith_lipDominatedNorm`,
    `lipDominatedNorm_eq_sInf_measure`, `lipDominatedNorm_eq_sInf_seq`.
  - Corollary 1 (lines 1099–1130, Eq. (26)):
    `isComplete_lipDominated`, `instCompleteSpaceLipDominatedSpace`.
  - Proposition 23 (lines 1135–1137):
    `lipDominatedIdeal`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Integral power and two-term weighted Hölder helpers -/

private lemma sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) {A B : ι → ℝ}
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i) :
    ∑ i ∈ s, A i ^ w₁ * B i ^ w₂ ≤ (∑ i ∈ s, A i) ^ w₁ * (∑ i ∈ s, B i) ^ w₂ := by
  set SA := ∑ i ∈ s, A i
  set SB := ∑ i ∈ s, B i
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg hA
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg hB
  rcases hSA0.eq_or_lt with hSA | hSA
  · have hzero : ∀ i ∈ s, A i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hA).1 hSA.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hw₁.ne', zero_mul]]
    positivity
  rcases hSB0.eq_or_lt with hSB | hSB
  · have hzero : ∀ i ∈ s, B i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hB).1 hSB.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hw₂.ne', mul_zero]]
    positivity
  have hprod : 0 < SA ^ w₁ * SB ^ w₂ := by positivity
  rw [← div_le_one hprod, Finset.sum_div]
  have hbound : ∑ i ∈ s, A i ^ w₁ * B i ^ w₂ / (SA ^ w₁ * SB ^ w₂) ≤
      ∑ i ∈ s, (w₁ * (A i / SA) + w₂ * (B i / SB)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hrewrite : A i ^ w₁ * B i ^ w₂ / (SA ^ w₁ * SB ^ w₂) =
        (A i / SA) ^ w₁ * (B i / SB) ^ w₂ := by
      rw [Real.div_rpow (hA i hi) hSA.le, Real.div_rpow (hB i hi) hSB.le, div_mul_div_comm]
    rw [hrewrite]
    exact Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (div_nonneg (hA i hi) hSA.le) (div_nonneg (hB i hi) hSB.le) hw
  refine hbound.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_div, div_self hSA.ne', div_self hSB.ne', mul_one, mul_one, hw]

private lemma rpow_integral_lip_eq {p θ : ℝ} (hp0 : 0 < p) (hθ1 : θ < 1)
    {X : PointedMetricSpace} (μ : Measure (LipUnitBall X)) (x' x'' : X) :
    (∫ f : LipUnitBall X, (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ) ^
        ((1 - θ) / p) =
      dist x' x'' ^ θ * (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hintegrand (f : LipUnitBall X) :
      (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) =
        dist x' x'' ^ (θ * (p / (1 - θ))) * |f x' - f x''| ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul dist_nonneg,
      mul_div_cancel₀ _ h1θ.ne', mul_comm]
  simp_rw [hintegrand, integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg dist_nonneg _) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul dist_nonneg]
  congr 2
  rw [mul_assoc, div_mul_div_cancel₀ h1θ.ne', div_self hp0.ne', mul_one]

private lemma rpow_integral_dual_eq {q ν : ℝ} (hq0 : 0 < q) (hν1 : ν < 1)
    {F : RealBanachSpace} (τ : Measure (DualUnitBall F.dual)) (b : StrongDual ℝ F) :
    (∫ ψ : DualUnitBall F.dual, (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ) ^
        ((1 - ν) / q) =
      ‖b‖ ^ ν * (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q) := by
  have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  have hintegrand (ψ : DualUnitBall F.dual) :
      (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) =
        ‖b‖ ^ (ν * (q / (1 - ν))) * |ψ b| ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ h1ν.ne', mul_comm]
  simp_rw [hintegrand, integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  rw [mul_assoc, div_mul_div_cancel₀ h1ν.ne', div_self hq0.ne', mul_one]

/-! ### 2. Pietsch-type measure and sequence-norm characterizations (Theorem 3) -/

/-- Pietsch-type two-measure domination condition (Theorem 3 `(2)`,
`main.tex:1001-1005`) with constant $C \ge 0$: regular Borel probability measures $\mu$ on
$B_{X^\#}$ and $\tau$ on $B_{F^{**}}$ satisfying the interpolated integral bound. -/
def IsLipDominatedMeasureWith (p θ q ν C : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  0 ≤ C ∧
    ∃ (μ : Measure (LipUnitBall X)) (τ : Measure (DualUnitBall F.dual)),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ IsProbabilityMeasure τ ∧ τ.Regular ∧
        ∀ (x' x'' : X) (b : StrongDual ℝ F),
          |b (T x' - T x'')| ≤ C *
            (∫ f : LipUnitBall X,
              (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) *
            (∫ ψ : DualUnitBall F.dual,
              (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ) ^ ((1 - ν) / q)

/-- Sequence-norm characterization condition (Theorem 3 `(3)`,
`main.tex:1006-1010`) with constant $C \ge 0$: $\ell_{r'}$ norm bound against $\delta^L_{p,\theta}$
and $\delta_{q,\nu}$. -/
def IsLipDominatedSeqWith (p θ q ν r' C : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X) (b : Fin m → StrongDual ℝ F),
    (∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r') ^ (1 / r') ≤
      C * lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b

private lemma lipDominated_imp_measure_const {p θ q ν : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G H : RealBanachSpace} {S : LipOp X G} {R : StrongDual ℝ F →L[ℝ] H} {C : ℝ}
    (hw : IsLipDominatedFactor p θ q ν T G H S R C) :
    IsLipDominatedMeasureWith p θ q ν
      (C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)) T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨hS, hR, hC, hdom⟩ := hw
  let qE : ℝ≥0∞ := expOfReal q
  have hqE_eq : qE = ENNReal.ofReal q := expOfReal_eq_ofReal hq1
  have hqE_ne : qE ≠ ∞ := hqE_eq ▸ ENNReal.ofReal_ne_top
  have hqE_toReal : qE.toReal = q := by rw [hqE_eq, ENNReal.toReal_ofReal hq0.le]
  obtain ⟨μ, hμ_prob, hμ_reg, hμ⟩ := exists_measure_of_isLipPSumming hp1 hS
  obtain ⟨τ, hτ_prob, hτ_reg, hτ⟩ :=
    exists_dualUnitBall_measure_of_summingENorm_ne_top (E := F.dual) hqE_ne hR
  rw [hqE_toReal] at hτ
  refine ⟨mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (lipPSummingNorm_nonneg p S.toLipMap) _))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _), μ, τ, hμ_prob, hμ_reg, hτ_prob, hτ_reg,
    fun x' x'' b ↦ ?_⟩
  have hS_meas : ‖S x' - S x''‖ ≤ lipPSummingNorm p S.toLipMap *
      (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p) := by
    simpa [dist_eq_norm] using hμ x' x''
  have hR_meas : ‖R b‖ ≤ (R.summingENorm qE).toReal *
      (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ (1 / q) := by
    simpa [Real.norm_eq_abs] using hτ b
  have hpowS : ‖S x' - S x''‖ ^ (1 - θ) ≤ lipPSummingNorm p S.toLipMap ^ (1 - θ) *
      (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p) := by
    calc
      ‖S x' - S x''‖ ^ (1 - θ)
          ≤ (lipPSummingNorm p S.toLipMap *
              (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p)) ^ (1 - θ) :=
        Real.rpow_le_rpow (norm_nonneg _) hS_meas (sub_nonneg.2 hθ1.le)
      _ = lipPSummingNorm p S.toLipMap ^ (1 - θ) *
            ((∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p)) ^ (1 - θ) :=
        Real.mul_rpow (lipPSummingNorm_nonneg p S.toLipMap) (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ by positivity) _)
      _ = lipPSummingNorm p S.toLipMap ^ (1 - θ) *
            (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p) := by
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div]
  have hpowR : ‖R b‖ ^ (1 - ν) ≤ (R.summingENorm qE).toReal ^ (1 - ν) *
      (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q) := by
    calc
      ‖R b‖ ^ (1 - ν)
          ≤ ((R.summingENorm qE).toReal *
              (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ (1 / q)) ^ (1 - ν) :=
        Real.rpow_le_rpow (norm_nonneg _) hR_meas (sub_nonneg.2 hν1.le)
      _ = (R.summingENorm qE).toReal ^ (1 - ν) *
            ((∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ (1 / q)) ^ (1 - ν) :=
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ by positivity) _)
      _ = (R.summingENorm qE).toReal ^ (1 - ν) *
            (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q) := by
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div]
  rw [rpow_integral_lip_eq hp0 hθ1 μ x' x'', rpow_integral_dual_eq hq0 hν1 τ b]
  have hpS0 : 0 ≤ lipPSummingNorm p S.toLipMap := lipPSummingNorm_nonneg p S.toLipMap
  have hS_int0 : 0 ≤ ∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  calc
    |b (T x' - T x'')|
        ≤ C * dist x' x'' ^ θ * ‖S x' - S x''‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) :=
      hdom x' x'' b
    _ ≤ C * dist x' x'' ^ θ * (lipPSummingNorm p S.toLipMap ^ (1 - θ) *
            (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p)) * ‖b‖ ^ ν *
          ((R.summingENorm qE).toReal ^ (1 - ν) *
            (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q)) := by
      gcongr
    _ = (C * lipPSummingNorm p S.toLipMap ^ (1 - θ) * (R.summingENorm qE).toReal ^ (1 - ν)) *
          (dist x' x'' ^ θ * (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p)) *
          (‖b‖ ^ ν * (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q)) := by ring

private lemma measure_imp_lipDominated_const {p θ q ν C : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hmeas : IsLipDominatedMeasureWith p θ q ν C T) :
    IsLipDominated p θ q ν T ∧ lipDominatedNorm p θ q ν T ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨hC, μ, τ, hμ_prob, _, hτ_prob, _, hdom⟩ := hmeas
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hzero : T = 0 := by
      refine norm_le_zero_iff.1 (norm_le_of_forall_dual_apply_le le_rfl fun x' x'' b ↦ ?_)
      simpa using hdom x' x'' b
    subst hzero
    exact ⟨isLipDominated_zero hp0 X F, (lipDominatedNorm_zero hp0 hθ1 X F).le⟩
  let pE : ℝ≥0∞ := expOfReal p
  let qE : ℝ≥0∞ := expOfReal q
  have hpE_eq : pE = ENNReal.ofReal p := expOfReal_eq_ofReal hp1
  have hqE_eq : qE = ENNReal.ofReal q := expOfReal_eq_ofReal hq1
  have hpE_ne : pE ≠ ∞ := hpE_eq ▸ ENNReal.ofReal_ne_top
  have hqE_ne : qE ≠ ∞ := hqE_eq ▸ ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := by rw [hpE_eq, ENNReal.toReal_ofReal hp0.le]
  have hqE_toReal : qE.toReal = q := by rw [hqE_eq, ENNReal.toReal_ofReal hq0.le]
  let G : RealBanachSpace := RealBanachSpace.of (Lp ℝ pE μ)
  let H : RealBanachSpace := RealBanachSpace.of (Lp ℝ qE τ)
  let S : LipOp X G := lipUnitBallEvalLp X pE μ
  let R : StrongDual ℝ F →L[ℝ] H := evalDualLp F.dual qE τ
  have hS_one := isLipPSummingWith_lipUnitBallEvalLp_one (X := X) hpE_ne μ
  rw [hpE_toReal] at hS_one
  have hS_mem : IsLipPSumming p S.toLipMap := ⟨1, hS_one⟩
  have hS_norm : lipPSummingNorm p S.toLipMap ≤ 1 := (lipPSummingNorm_le_iff hS_mem).2 hS_one
  have hR_le : R.summingENorm qE ≤ 1 := summingENorm_evalDualLp_le_one F.dual qE τ
  have hR_ne : R.summingENorm qE ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hR_le
  have hR_norm : (R.summingENorm qE).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hR_le
    simpa using h
  have hw : IsLipDominatedFactor p θ q ν T G H S R C := by
    refine ⟨hS_mem, hR_ne, hC_pos, fun x' x'' b ↦ ?_⟩
    have hS_eq : ‖S x' - S x''‖ =
        (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ (1 / p) := by
      change ‖lipUnitBallEvalLp X pE μ x' - lipUnitBallEvalLp X pE μ x''‖ = _
      simpa [hpE_toReal] using norm_lipUnitBallEvalLp_sub (X := X) hpE_ne μ x' x''
    have hR_eq : ‖R b‖ = (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ (1 / q) := by
      change ‖evalDualLp F.dual qE τ b‖ = _
      simpa [hqE_toReal, Real.norm_eq_abs] using norm_evalDualLp_apply (E := F.dual) hqE_ne τ b
    have hS_pow : ‖S x' - S x''‖ ^ (1 - θ) =
        (∫ f : LipUnitBall X, |f x' - f x''| ^ p ∂μ) ^ ((1 - θ) / p) := by
      rw [hS_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div]
    have hR_pow : ‖R b‖ ^ (1 - ν) =
        (∫ ψ : DualUnitBall F.dual, |ψ b| ^ q ∂τ) ^ ((1 - ν) / q) := by
      rw [hR_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div]
    have h1 := hdom x' x'' b
    rw [rpow_integral_lip_eq hp0 hθ1 μ x' x'',
      rpow_integral_dual_eq hq0 hν1 τ b, ← hS_pow, ← hR_pow] at h1
    exact h1.trans_eq (by ring)
  refine ⟨⟨G, H, S, R, C, hw⟩, ?_⟩
  calc
    lipDominatedNorm p θ q ν T
        ≤ C * lipPSummingNorm p S.toLipMap ^ (1 - θ) * (R.summingENorm qE).toReal ^ (1 - ν) :=
      lipDominatedNorm_le_of_factor hw
    _ ≤ C * 1 ^ (1 - θ) * 1 ^ (1 - ν) := by
      have h1 := Real.rpow_le_rpow (lipPSummingNorm_nonneg p S.toLipMap) hS_norm
        (sub_nonneg.2 hθ1.le)
      have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg hR_norm (sub_nonneg.2 hν1.le)
      gcongr
    _ = C := by simp

private lemma continuousMap_integrable' {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℝ)) :
    Integrable h μ :=
  Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)

private lemma measure_imp_seq_const {p θ q ν r r' C : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hmeas : IsLipDominatedMeasureWith p θ q ν C T) :
    IsLipDominatedSeqWith p θ q ν r' C T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  have hp₁ : 0 < p / (1 - θ) := div_pos hp0 h1θ
  have hq₁ : 0 < q / (1 - ν) := div_pos hq0 h1ν
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by linarith
  have hr'_pos : 0 < r' := one_div_pos.1 (by rw [hr'_inv]; positivity)
  have hwr'_pos : 0 < (1 - θ) / p * r' := mul_pos (div_pos h1θ hp0) hr'_pos
  have hws'_pos : 0 < (1 - ν) / q * r' := mul_pos (div_pos h1ν hq0) hr'_pos
  have hweights : (1 - θ) / p * r' + (1 - ν) / q * r' = 1 := by
    calc (1 - θ) / p * r' + (1 - ν) / q * r' = ((1 - θ) / p + (1 - ν) / q) * r' := by ring
      _ = (1 / r') * r' := by rw [← hr'_inv]
      _ = 1 := one_div_mul_cancel hr'_pos.ne'
  obtain ⟨hC, μ, τ, _, _, _, _, hdom⟩ := hmeas
  refine ⟨hC, fun m σ x' x'' b ↦ ?_⟩
  let hcontL (j : Fin m) : C(LipUnitBall X, ℝ) :=
    ⟨fun f ↦ (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^
        (p / (1 - θ)),
      ((continuous_const.mul ((LipUnitBall.evalDiffRpow (x' j) (x'' j) h1θ.le).continuous)).mul
        continuous_const).rpow_const fun _ ↦ Or.inr hp₁.le⟩
  let hcontR (j : Fin m) : C(DualUnitBall F.dual, ℝ) :=
    ⟨fun ψ ↦ (|ψ (b j)| ^ (1 - ν) * ‖b j‖ ^ ν) ^ (q / (1 - ν)),
      (Continuous.mul (by
        convert (evalDualRpow (E := F.dual) (b j) h1ν.le).continuous using 1
        ext ψ; simp [Real.norm_eq_abs])
        continuous_const).rpow_const fun _ ↦ Or.inr hq₁.le⟩
  let I (j : Fin m) : ℝ := ∫ f : LipUnitBall X, hcontL j f ∂μ
  let J (j : Fin m) : ℝ := ∫ ψ : DualUnitBall F.dual, hcontR j ψ ∂τ
  have hI0 (j : Fin m) : 0 ≤ I j :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hJ0 (j : Fin m) : 0 ≤ J j :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hterm (j : Fin m) :
      |σ j * b j (T (x' j) - T (x'' j))| ^ r' ≤
        C ^ r' * (I j ^ ((1 - θ) / p * r') * J j ^ ((1 - ν) / q * r')) := by
    have hI_eq : I j = |σ j| ^ (p / (1 - θ)) * ∫ f : LipUnitBall X,
        (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) ∂μ := by
      have hconst (f : LipUnitBall X) : hcontL j f = |σ j| ^ (p / (1 - θ)) *
          (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) := by
        change (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^
            (p / (1 - θ)) = _
        rw [mul_assoc (|σ j|), Real.mul_rpow (abs_nonneg _) (by positivity)]
      simp_rw [I, hconst, integral_const_mul]
    have hmul : |σ j * b j (T (x' j) - T (x'' j))| ≤
        C * I j ^ ((1 - θ) / p) * J j ^ ((1 - ν) / q) := by
      rw [hI_eq, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
          (integral_nonneg fun _ ↦ by positivity),
        ← Real.rpow_mul (abs_nonneg _),
        show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp, Real.rpow_one, abs_mul]
      calc
        |σ j| * |b j (T (x' j) - T (x'' j))|
            ≤ |σ j| * (C * (∫ f : LipUnitBall X, (|f (x' j) - f (x'' j)| ^ (1 - θ) *
                  dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) *
                J j ^ ((1 - ν) / q)) :=
          mul_le_mul_of_nonneg_left (hdom (x' j) (x'' j) (b j)) (abs_nonneg _)
        _ = _ := by ring
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hmul hr'_pos.le
    rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg (hI0 j) _)) (Real.rpow_nonneg (hJ0 j) _),
      Real.mul_rpow hC (Real.rpow_nonneg (hI0 j) _),
      ← Real.rpow_mul (hI0 j), ← Real.rpow_mul (hJ0 j)] at hpow
    exact hpow.trans_eq (by ring)
  have hsumI : ∑ j : Fin m, I j ≤ lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) := by
    change ∑ j : Fin m, ∫ f : LipUnitBall X, hcontL j f ∂μ ≤ _
    rw [← integral_finsetSum Finset.univ fun j _ ↦ continuousMap_integrable' μ (hcontL j)]
    have hmono := integral_mono (integrable_finsetSum Finset.univ fun j _ ↦
      continuousMap_integrable' μ (hcontL j))
      (integrable_const (lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)))) fun f ↦ by
        have hf := le_lipDeltaNorm hp0.le hθ1.le σ x' x'' f
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          by positivity) _) hf hp₁.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp, Real.rpow_one] at hpow
        exact hpow
    simpa using hmono
  have hsumJ : ∑ j : Fin m, J j ≤ linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)) := by
    change ∑ j : Fin m, ∫ ψ : DualUnitBall F.dual, hcontR j ψ ∂τ ≤ _
    rw [← integral_finsetSum Finset.univ fun j _ ↦ continuousMap_integrable' τ (hcontR j)]
    have hmono := integral_mono (integrable_finsetSum Finset.univ fun j _ ↦
      continuousMap_integrable' τ (hcontR j))
      (integrable_const (linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)))) fun ψ ↦ by
        have hψ := le_linearDeltaNorm (E := F.dual) hq0.le hν1.le b ψ
        simp only [Real.norm_eq_abs] at hψ
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          by positivity) _) hψ hq₁.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          show ((1 - ν) / q) * (q / (1 - ν)) = 1 by field_simp, Real.rpow_one] at hpow
        exact hpow
    simpa using hmono
  have hholder := sum_rpow_mul_rpow_le (Finset.univ : Finset (Fin m))
    hwr'_pos hws'_pos hweights (fun j _ ↦ hI0 j) (fun j _ ↦ hJ0 j)
  have hpow_sum : ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' ≤
      (C * lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b) ^ r' :=
    calc
      ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r'
          ≤ ∑ j : Fin m, C ^ r' * (I j ^ ((1 - θ) / p * r') * J j ^ ((1 - ν) / q * r')) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = C ^ r' * ∑ j : Fin m, I j ^ ((1 - θ) / p * r') * J j ^ ((1 - ν) / q * r') := by
        rw [← Finset.mul_sum]
      _ ≤ C ^ r' * ((∑ j : Fin m, I j) ^ ((1 - θ) / p * r') *
            (∑ j : Fin m, J j) ^ ((1 - ν) / q * r')) :=
        mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hC r')
      _ ≤ C ^ r' * ((lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ))) ^ ((1 - θ) / p * r') *
            (linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν))) ^ ((1 - ν) / q * r')) := by
        have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ hI0 j) hsumI hwr'_pos.le
        have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ hJ0 j) hsumJ hws'_pos.le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ hJ0 j) _)
            (Real.rpow_nonneg (Real.rpow_nonneg (lipDeltaNorm_nonneg _ _ _ _ _) _) _))
          (Real.rpow_nonneg hC r')
      _ = (C * lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b) ^ r' := by
        rw [← Real.rpow_mul (lipDeltaNorm_nonneg p θ σ x' x''),
          ← Real.rpow_mul (linearDeltaNorm_nonneg (E := F.dual) q ν b),
          show (p / (1 - θ)) * ((1 - θ) / p * r') = r' by field_simp,
          show (q / (1 - ν)) * ((1 - ν) / q * r') = r' by field_simp,
          Real.mul_rpow (mul_nonneg hC (lipDeltaNorm_nonneg p θ σ x' x''))
            (linearDeltaNorm_nonneg (E := F.dual) q ν b),
          Real.mul_rpow hC (lipDeltaNorm_nonneg p θ σ x' x'')]
        ring
  rw [one_div]
  exact (Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (mul_nonneg hC (lipDeltaNorm_nonneg p θ σ x' x''))
      (linearDeltaNorm_nonneg (E := F.dual) q ν b)) hr'_pos).2 hpow_sum

private def evalDualDeltaRpow {E : RealBanachSpace} (b : E) {q ν : ℝ} (hq : 0 ≤ q) (hν : ν ≤ 1) :
    C(DualUnitBall E, ℝ) where
  toFun ψ := (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν))
  continuous_toFun :=
    (Continuous.mul (by
      convert (evalDualRpow b (sub_nonneg.2 hν)).continuous using 1
      ext ψ; simp [Real.norm_eq_abs]) continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg hq (sub_nonneg.2 hν))

@[simp]
private lemma evalDualDeltaRpow_apply {E : RealBanachSpace} (b : E) {q ν : ℝ} (hq : 0 ≤ q)
    (hν : ν ≤ 1) (ψ : DualUnitBall E) :
    evalDualDeltaRpow b hq hν ψ = (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) := rfl

private lemma exists_domProd_lt_of_seq {p θ q ν r r' C : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1) (hC : 0 ≤ C)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hseq : IsLipDominatedSeqWith p θ q ν r' C T)
    (w : (ℝ × X × X × StrongDual ℝ F) →₀ ℝ) (hw : ∀ z, 0 ≤ w z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ : LipUnitBall X × DualUnitBall F.dual,
      ∑ u ∈ w.support, w u *
        ((1 / r') * |u.1 * u.2.2.2 (T u.2.1 - T u.2.2.1)| ^ r' - C ^ r' *
          ((1 - θ) / p * (|u.1| * |z₀.1 u.2.1 - z₀.1 u.2.2.1| ^ (1 - θ) *
            dist u.2.1 u.2.2.1 ^ θ) ^ (p / (1 - θ)) +
          (1 - ν) / q * (|z₀.2 (u.2.2.2)| ^ (1 - ν) * ‖u.2.2.2‖ ^ ν) ^ (q / (1 - ν)))) < δ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  have hp₁ : 0 < p / (1 - θ) := div_pos hp0 h1θ
  have hq₁ : 0 < q / (1 - ν) := div_pos hq0 h1ν
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by linarith
  have hr'_pos : 0 < r' := one_div_pos.1 (by rw [hr'_inv]; positivity)
  have hw_sum : r' / (p / (1 - θ)) + r' / (q / (1 - ν)) = 1 := by
    calc
      r' / (p / (1 - θ)) + r' / (q / (1 - ν)) = r' * ((1 - θ) / p + (1 - ν) / q) := by field_simp
      _ = r' * (1 / r') := by rw [← hr'_inv]
      _ = 1 := mul_one_div_cancel hr'_pos.ne'
  let s := w.support
  let m := Fintype.card s
  let e := Fintype.equivFin s
  let u : Fin m → ℝ × X × X × StrongDual ℝ F := fun j ↦ (e.symm j).1
  have hw_pos (j : Fin m) : 0 < w (u j) :=
    lt_of_le_of_ne (hw (u j)) (Finsupp.mem_support_iff.1 (e.symm j).2).symm
  let σ : Fin m → ℝ := fun j ↦ w (u j) ^ ((1 - θ) / p) * (u j).1
  let x' : Fin m → X := fun j ↦ (u j).2.1
  let x'' : Fin m → X := fun j ↦ (u j).2.2.1
  let b : Fin m → StrongDual ℝ F := fun j ↦ w (u j) ^ ((1 - ν) / q) • (u j).2.2.2
  obtain ⟨f₀, hf₀⟩ := exists_attaining_lipDeltaNorm hp0.le hθ1.le σ x' x''
  obtain ⟨ψ₀, hψ₀⟩ := exists_attaining_linearDeltaNorm (E := F.dual) hq0.le hν1.le b
  simp only [Real.norm_eq_abs] at hψ₀
  refine ⟨(f₀, ψ₀), lt_of_le_of_lt ?_ hδ⟩
  have hζ0 : 0 ≤ lipDeltaNorm p θ σ x' x'' := lipDeltaNorm_nonneg p θ σ x' x''
  have hβ0 : 0 ≤ linearDeltaNorm (E := F.dual) q ν b :=
    linearDeltaNorm_nonneg (E := F.dual) q ν b
  have hterm₁ (j : Fin m) :
      w (u j) * |(u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)| ^ r' =
        |σ j * b j (T (x' j) - T (x'' j))| ^ r' := by
    have hb_app : b j (T (x' j) - T (x'' j)) =
        w (u j) ^ ((1 - ν) / q) * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1) := by
      simp [b, x', x'']
    have hmul : σ j * (w (u j) ^ ((1 - ν) / q) * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)) =
        w (u j) ^ (1 / r') * ((u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)) := by
      dsimp [σ]
      calc
        w (u j) ^ ((1 - θ) / p) * (u j).1 *
            (w (u j) ^ ((1 - ν) / q) * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1))
            = (w (u j) ^ ((1 - θ) / p) * w (u j) ^ ((1 - ν) / q)) *
                ((u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)) := by ring
        _ = w (u j) ^ (1 / r') * ((u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)) := by
          rw [← Real.rpow_add (hw_pos j), ← hr'_inv]
    symm
    rw [hb_app, hmul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos (hw_pos j) _), ← Real.rpow_mul (hw (u j)),
      one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
  have hterm₂ (j : Fin m) :
      w (u j) * (|(u j).1| * |f₀ (u j).2.1 - f₀ (u j).2.2.1| ^ (1 - θ) *
          dist (u j).2.1 (u j).2.2.1 ^ θ) ^ (p / (1 - θ)) =
        (|σ j| * |f₀ (x' j) - f₀ (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) := by
    have hσ : |σ j| = w (u j) ^ ((1 - θ) / p) * |(u j).1| := by
      dsimp [σ]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw (u j)) _)]
    rw [hσ, mul_assoc (w (u j) ^ ((1 - θ) / p)), mul_assoc (w (u j) ^ ((1 - θ) / p)),
      Real.mul_rpow (Real.rpow_nonneg (hw (u j)) _) (by positivity),
      ← Real.rpow_mul (hw (u j)), show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp,
      Real.rpow_one]
  have hterm₃ (j : Fin m) :
      w (u j) * (|ψ₀ (u j).2.2.2| ^ (1 - ν) * ‖(u j).2.2.2‖ ^ ν) ^ (q / (1 - ν)) =
        (|ψ₀ (b j)| ^ (1 - ν) * ‖b j‖ ^ ν) ^ (q / (1 - ν)) := by
    have hψb : |ψ₀ (b j)| = w (u j) ^ ((1 - ν) / q) * |ψ₀ (u j).2.2.2| := by
      dsimp [b]; rw [ψ₀.map_smul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw (u j)) _)]
    have hnb : ‖b j‖ = w (u j) ^ ((1 - ν) / q) * ‖(u j).2.2.2‖ := by
      dsimp [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hw (u j)) _)]
    rw [hψb, hnb, Real.mul_rpow (Real.rpow_nonneg (hw (u j)) _) (abs_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (hw (u j)) _) (norm_nonneg _),
      mul_mul_mul_comm, ← Real.rpow_add (Real.rpow_pos_of_pos (hw_pos j) _),
      sub_add_cancel, Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg (hw (u j)) _) (by positivity),
      ← Real.rpow_mul (hw (u j)), show ((1 - ν) / q) * (q / (1 - ν)) = 1 by field_simp,
      Real.rpow_one]
  have hsum_eq :
      ∑ v ∈ s, w v *
          ((1 / r') * |v.1 * v.2.2.2 (T v.2.1 - T v.2.2.1)| ^ r' - C ^ r' *
            ((1 - θ) / p * (|v.1| * |f₀ v.2.1 - f₀ v.2.2.1| ^ (1 - θ) *
              dist v.2.1 v.2.2.1 ^ θ) ^ (p / (1 - θ)) +
            (1 - ν) / q * (|ψ₀ v.2.2.2| ^ (1 - ν) * ‖v.2.2.2‖ ^ ν) ^ (q / (1 - ν)))) =
        (1 / r') * ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' -
          C ^ r' * (((1 - θ) / p) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
            ((1 - ν) / q) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν))) := by
    have hbij : ∑ v ∈ s, w v *
          ((1 / r') * |v.1 * v.2.2.2 (T v.2.1 - T v.2.2.1)| ^ r' - C ^ r' *
            ((1 - θ) / p * (|v.1| * |f₀ v.2.1 - f₀ v.2.2.1| ^ (1 - θ) *
              dist v.2.1 v.2.2.1 ^ θ) ^ (p / (1 - θ)) +
            (1 - ν) / q * (|ψ₀ v.2.2.2| ^ (1 - ν) * ‖v.2.2.2‖ ^ ν) ^ (q / (1 - ν)))) =
        ∑ j : Fin m, w (u j) *
          ((1 / r') * |(u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)| ^ r' - C ^ r' *
            ((1 - θ) / p * (|(u j).1| * |f₀ (u j).2.1 - f₀ (u j).2.2.1| ^ (1 - θ) *
              dist (u j).2.1 (u j).2.2.1 ^ θ) ^ (p / (1 - θ)) +
            (1 - ν) / q *
              (|ψ₀ (u j).2.2.2| ^ (1 - ν) * ‖(u j).2.2.2‖ ^ ν) ^ (q / (1 - ν)))) := by
      rw [← Finset.sum_coe_sort s]; exact (Equiv.sum_comp e.symm _).symm
    rw [hbij]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS1 : ∑ j : Fin m, w (u j) *
        |(u j).1 * (u j).2.2.2 (T (u j).2.1 - T (u j).2.2.1)| ^ r' =
        ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' :=
      Finset.sum_congr rfl fun j _ ↦ hterm₁ j
    have hS2 : ∑ j : Fin m, w (u j) * (|(u j).1| * |f₀ (u j).2.1 - f₀ (u j).2.2.1| ^ (1 - θ) *
        dist (u j).2.1 (u j).2.2.1 ^ θ) ^ (p / (1 - θ)) =
        lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) := by
      calc
        _ = ∑ j : Fin m, (|σ j| * |f₀ (x' j) - f₀ (x'' j)| ^ (1 - θ) *
            dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ)) := Finset.sum_congr rfl fun j _ ↦ hterm₂ j
        _ = _ := by
          rw [hf₀, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp, Real.rpow_one]
    have hS3 : ∑ j : Fin m, w (u j) *
        (|ψ₀ (u j).2.2.2| ^ (1 - ν) * ‖(u j).2.2.2‖ ^ ν) ^ (q / (1 - ν)) =
        linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)) := by
      calc
        _ = ∑ j : Fin m, (|ψ₀ (b j)| ^ (1 - ν) * ‖b j‖ ^ ν) ^ (q / (1 - ν)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm₃ j
        _ = _ := by
          rw [hψ₀, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            show ((1 - ν) / q) * (q / (1 - ν)) = 1 by field_simp, Real.rpow_one]
    simp_rw [mul_left_comm (w _) (1 / r'), mul_left_comm (w _) (C ^ r'),
      mul_left_comm (w _) ((1 - θ) / p), mul_left_comm (w _) ((1 - ν) / q), ← Finset.mul_sum,
      hS1, hS2, hS3]
  have hyoung : (1 / r') *
        (lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b) ^ r' ≤
      ((1 - θ) / p) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
        ((1 - ν) / q) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hr'_pos.le hp₁.le)
      (div_nonneg hr'_pos.le hq₁.le) (Real.rpow_nonneg hζ0 (p / (1 - θ)))
      (Real.rpow_nonneg hβ0 (q / (1 - ν))) hw_sum
    have hgm' := mul_le_mul_of_nonneg_left hgm (one_div_pos.2 hr'_pos).le
    have hL : (1 / r') * ((lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ))) ^ (r' / (p / (1 - θ))) *
        (linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν))) ^ (r' / (q / (1 - ν)))) =
        (1 / r') * (lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b) ^ r' := by
      rw [← Real.rpow_mul hζ0, ← Real.rpow_mul hβ0, mul_div_cancel₀ _ hp₁.ne',
        mul_div_cancel₀ _ hq₁.ne', Real.mul_rpow hζ0 hβ0]
    have hR : (1 / r') * ((r' / (p / (1 - θ))) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
        (r' / (q / (1 - ν))) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν))) =
        ((1 - θ) / p) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
          ((1 - ν) / q) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)) := by
      rw [mul_add]; congr 1 <;> [field_simp; field_simp]
    linarith
  have hseq_pow : ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' ≤
      (C * lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b) ^ r' := by
    have h := hseq.2 m σ x' x'' b
    rwa [one_div, Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (mul_nonneg hC hζ0) hβ0) hr'_pos] at h
  rw [hsum_eq]
  calc
    (1 / r') * ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' -
        C ^ r' * (((1 - θ) / p) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
          ((1 - ν) / q) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν)))
        ≤ (1 / r') * (C * lipDeltaNorm p θ σ x' x'' *
              linearDeltaNorm (E := F.dual) q ν b) ^ r' -
          C ^ r' * ((1 / r') * (lipDeltaNorm p θ σ x' x'' *
            linearDeltaNorm (E := F.dual) q ν b) ^ r') := by
      have h1 : (1 / r') * ∑ j : Fin m, |σ j * b j (T (x' j) - T (x'' j))| ^ r' ≤
          (1 / r') * (C * lipDeltaNorm p θ σ x' x'' *
            linearDeltaNorm (E := F.dual) q ν b) ^ r' :=
        mul_le_mul_of_nonneg_left hseq_pow (one_div_pos.2 hr'_pos).le
      have h2 : C ^ r' * ((1 / r') * (lipDeltaNorm p θ σ x' x'' *
            linearDeltaNorm (E := F.dual) q ν b) ^ r') ≤
          C ^ r' * (((1 - θ) / p) * lipDeltaNorm p θ σ x' x'' ^ (p / (1 - θ)) +
            ((1 - ν) / q) * linearDeltaNorm (E := F.dual) q ν b ^ (q / (1 - ν))) :=
        mul_le_mul_of_nonneg_left hyoung (Real.rpow_nonneg hC r')
      linarith
    _ = 0 := by
      rw [mul_assoc C, Real.mul_rpow hC (mul_nonneg hζ0 hβ0)]
      ring

private lemma seq_imp_measure_const {p θ q ν r r' C : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hseq : IsLipDominatedSeqWith p θ q ν r' C T) :
    IsLipDominatedMeasureWith p θ q ν C T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by linarith
  have hr'_pos : 0 < r' := one_div_pos.1 (by rw [hr'_inv]; positivity)
  let fstC : C(LipUnitBall X × DualUnitBall F.dual, LipUnitBall X) := ContinuousMap.fst
  let sndC : C(LipUnitBall X × DualUnitBall F.dual, DualUnitBall F.dual) := ContinuousMap.snd
  let g : (ℝ × X × X × StrongDual ℝ F) → C(LipUnitBall X × DualUnitBall F.dual, ℝ) := fun u ↦
    ((1 / r') * |u.1 * u.2.2.2 (T u.2.1 - T u.2.2.1)| ^ r') • 1 -
      C ^ r' • (((1 - θ) / p) • ((|u.1| ^ (p / (1 - θ))) •
          (evalDeltaRpow u.2.1 u.2.2.1 hp0.le hθ1.le).comp fstC) +
        ((1 - ν) / q) • ((evalDualDeltaRpow u.2.2.2 hq0.le hν1.le).comp sndC))
  let Φ : ((ℝ × X × X × StrongDual ℝ F) →₀ ℝ) →ₗ[ℝ]
      C(LipUnitBall X × DualUnitBall F.dual, ℝ) := Finsupp.linearCombination ℝ g
  have hΦ (w : (ℝ × X × X × StrongDual ℝ F) →₀ ℝ) (z : LipUnitBall X × DualUnitBall F.dual) :
      Φ w z = ∑ u ∈ w.support, w u *
        ((1 / r') * |u.1 * u.2.2.2 (T u.2.1 - T u.2.2.1)| ^ r' - C ^ r' *
          ((1 - θ) / p * (|u.1| * |z.1 u.2.1 - z.1 u.2.2.1| ^ (1 - θ) *
            dist u.2.1 u.2.2.1 ^ θ) ^ (p / (1 - θ)) +
          (1 - ν) / q * (|z.2 (u.2.2.2)| ^ (1 - ν) * ‖u.2.2.2‖ ^ ν) ^ (q / (1 - ν)))) := by
    simp only [Φ, g, fstC, sndC, Finsupp.linearCombination_apply, Finsupp.sum,
      ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_sub, ContinuousMap.coe_add,
      ContinuousMap.coe_one, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Pi.one_apply, smul_eq_mul, mul_one, evalDeltaRpow_apply, evalDualDeltaRpow_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_assoc (|u.1|), Real.mul_rpow (abs_nonneg _) (by positivity)]
  have hdisj : Disjoint {h : C(LipUnitBall X × DualUnitBall F.dual, ℝ) | ∃ δ > 0, ∀ z, δ ≤ h z}
      (Φ '' Set.Ici 0) := by
    rw [Set.disjoint_left]; rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
    obtain ⟨z₀, hz₀⟩ := exists_domProd_lt_of_seq hp1 hq1 hθ1 hν1 hrel hrr' hseq.1 hseq w
      (Finsupp.le_def.1 hw) hδ
    exact (hhδ z₀).not_gt (hΦ w z₀ ▸ hz₀)
  obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
    ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
  have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
  have hL1 : L 1 < 0 := (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu
  have hLnonpos : ∀ h : C(LipUnitBall X × DualUnitBall F.dual, ℝ), 0 ≤ h → L h ≤ 0 :=
    fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh
  let Λ : C(LipUnitBall X × DualUnitBall F.dual, ℝ) →ₗ[ℝ] ℝ := (-L 1)⁻¹ • (-L.toLinearMap)
  have hΛ1 : Λ 1 = 1 := by
    change (-L 1)⁻¹ * (-L 1) = 1
    exact inv_mul_cancel₀ (neg_ne_zero.2 hL1.ne)
  have hΛ_pos : ∀ h : C(LipUnitBall X × DualUnitBall F.dual, ℝ), 0 ≤ h → 0 ≤ Λ h := fun h hh ↦ by
    simp only [Λ, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (neg_nonneg.2 hL1.le)) (neg_nonneg.2 (hLnonpos h hh))
  have hΛ_g : ∀ (σ₀ : ℝ) (x' x'' : X) (b : StrongDual ℝ F),
      Λ (g (σ₀, x', x'', b)) ≤ 0 := fun σ₀ x' x'' b ↦ by
    have hnonneg := LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
      (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single (σ₀, x', x'', b) 1)
      (Finsupp.single_nonneg.2 zero_le_one)
    have hg0 : 0 ≤ L (g (σ₀, x', x'', b)) := by simpa [Φ] using hnonneg
    simp only [Λ, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (neg_nonneg.2 hL1.le)) (neg_nonpos.2 hg0)
  let Λ₁ : C(LipUnitBall X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h₁ ↦ Λ (h₁.comp fstC)
      map_add' := fun h₁ h₂ ↦ by rw [ContinuousMap.add_comp, map_add]
      map_smul' := fun c h₁ ↦ by rw [ContinuousMap.smul_comp, map_smul]; rfl }
  let Λ₂ : C(DualUnitBall F.dual, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h₂ ↦ Λ (h₂.comp sndC)
      map_add' := fun h₁ h₂ ↦ by rw [ContinuousMap.add_comp, map_add]
      map_smul' := fun c h₂ ↦ by rw [ContinuousMap.smul_comp, map_smul]; rfl }
  have h1_fst : (1 : C(LipUnitBall X, ℝ)).comp fstC = 1 := by ext z; rfl
  have h1_snd : (1 : C(DualUnitBall F.dual, ℝ)).comp sndC = 1 := by ext z; rfl
  have hΛ₁_1 : 0 < Λ₁ 1 := by
    change 0 < Λ ((1 : C(LipUnitBall X, ℝ)).comp fstC)
    rw [h1_fst, hΛ1]; exact zero_lt_one
  have hΛ₂_1 : 0 < Λ₂ 1 := by
    change 0 < Λ ((1 : C(DualUnitBall F.dual, ℝ)).comp sndC)
    rw [h1_snd, hΛ1]; exact zero_lt_one
  obtain ⟨μ, hμ_prob, hμ_reg, hμ⟩ := Λ₁.exists_isProbabilityMeasure_integral_eq_div hΛ₁_1
    fun h₁ hh₁ ↦ hΛ_pos _ fun z ↦ hh₁ z.1
  obtain ⟨τ, hτ_prob, hτ_reg, hτ⟩ := Λ₂.exists_isProbabilityMeasure_integral_eq_div hΛ₂_1
    fun h₂ hh₂ ↦ hΛ_pos _ fun z ↦ hh₂ z.2
  have hμ_eq (h₁ : C(LipUnitBall X, ℝ)) : ∫ f, h₁ f ∂μ = Λ (h₁.comp fstC) := by
    have hL1' : Λ₁ 1 = 1 := by
      change Λ ((1 : C(LipUnitBall X, ℝ)).comp fstC) = 1; rw [h1_fst, hΛ1]
    simpa [Λ₁, hL1'] using hμ h₁
  have hτ_eq (h₂ : C(DualUnitBall F.dual, ℝ)) : ∫ ψ, h₂ ψ ∂τ = Λ (h₂.comp sndC) := by
    have hL2' : Λ₂ 1 = 1 := by
      change Λ ((1 : C(DualUnitBall F.dual, ℝ)).comp sndC) = 1; rw [h1_snd, hΛ1]
    simpa [Λ₂, hL2'] using hτ h₂
  refine ⟨hseq.1, μ, τ, hμ_prob, hμ_reg, hτ_prob, hτ_reg, fun x' x'' b ↦ ?_⟩
  have hsingle (σ₀ : ℝ) (b₀ : StrongDual ℝ F) :
      (1 / r') * |σ₀ * b₀ (T x' - T x'')| ^ r' ≤ C ^ r' *
        ((1 - θ) / p * |σ₀| ^ (p / (1 - θ)) *
            ∫ f : LipUnitBall X,
              (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ +
          (1 - ν) / q *
            ∫ ψ : DualUnitBall F.dual,
              (|ψ b₀| ^ (1 - ν) * ‖b₀‖ ^ ν) ^ (q / (1 - ν)) ∂τ) := by
    have hle := hΛ_g σ₀ x' x'' b₀
    have hg_eq : Λ (g (σ₀, x', x'', b₀)) =
        (1 / r') * |σ₀ * b₀ (T x' - T x'')| ^ r' - C ^ r' *
          ((1 - θ) / p * |σ₀| ^ (p / (1 - θ)) *
              ∫ f : LipUnitBall X,
                (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ +
            (1 - ν) / q *
              ∫ ψ : DualUnitBall F.dual,
                (|ψ b₀| ^ (1 - ν) * ‖b₀‖ ^ ν) ^ (q / (1 - ν)) ∂τ) := by
      dsimp only [g]
      rw [map_sub, map_smul, hΛ1, map_smul, map_add, map_smul, map_smul, map_smul,
        ← hμ_eq (evalDeltaRpow x' x'' hp0.le hθ1.le),
        ← hτ_eq (evalDualDeltaRpow b₀ hq0.le hν1.le)]
      simp only [smul_eq_mul, evalDeltaRpow_apply, evalDualDeltaRpow_apply]
      ring
    linarith
  set I₁ := ∫ f : LipUnitBall X,
    (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ
  set I₂ := ∫ ψ : DualUnitBall F.dual,
    (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  set s₁ := I₁ ^ ((1 - θ) / p)
  set s₂ := I₂ ^ ((1 - ν) / q)
  have hs₁ : 0 ≤ s₁ := Real.rpow_nonneg hI₁ _
  have hs₂ : 0 ≤ s₂ := Real.rpow_nonneg hI₂ _
  have hmain (δ : ℝ) (hδ : 0 < δ) : |b (T x' - T x'')| ≤ C * (s₁ + δ) * (s₂ + δ) := by
    set a₁ := s₁ + δ
    set a₂ := s₂ + δ
    have ha₁ : 0 < a₁ := by positivity
    have ha₂ : 0 < a₂ := by positivity
    have htest := hsingle a₁⁻¹ (a₂⁻¹ • b)
    have hI₁_bound : |a₁⁻¹| ^ (p / (1 - θ)) * I₁ ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 ha₁), Real.inv_rpow ha₁.le, inv_mul_le_iff₀
        (Real.rpow_pos_of_pos ha₁ _)]
      have h1 : I₁ = s₁ ^ (p / (1 - θ)) := by
        dsimp [s₁]
        rw [← Real.rpow_mul hI₁, show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp,
          Real.rpow_one]
      rw [h1, mul_one]
      exact Real.rpow_le_rpow hs₁ (by linarith) (div_nonneg hp0.le h1θ.le)
    have hI₂_bound : ∫ ψ : DualUnitBall F.dual,
        (|ψ (a₂⁻¹ • b)| ^ (1 - ν) * ‖a₂⁻¹ • b‖ ^ ν) ^ (q / (1 - ν)) ∂τ ≤ 1 := by
      have hintegrand (ψ : DualUnitBall F.dual) :
          (|ψ (a₂⁻¹ • b)| ^ (1 - ν) * ‖a₂⁻¹ • b‖ ^ ν) ^ (q / (1 - ν)) =
            a₂⁻¹ ^ (q / (1 - ν)) * (|ψ b| ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) := by
        rw [ψ.map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha₂),
          Real.mul_rpow (inv_pos.2 ha₂).le (abs_nonneg _),
          Real.mul_rpow (inv_pos.2 ha₂).le (norm_nonneg b),
          mul_mul_mul_comm, ← Real.rpow_add (inv_pos.2 ha₂), sub_add_cancel, Real.rpow_one,
          Real.mul_rpow (inv_pos.2 ha₂).le (by positivity)]
      simp_rw [hintegrand, integral_const_mul]
      rw [Real.inv_rpow ha₂.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos ha₂ _)]
      have h2 : I₂ = s₂ ^ (q / (1 - ν)) := by
        dsimp [s₂]
        rw [← Real.rpow_mul hI₂, show ((1 - ν) / q) * (q / (1 - ν)) = 1 by field_simp,
          Real.rpow_one]
      change I₂ ≤ a₂ ^ (q / (1 - ν)) * 1
      rw [h2, mul_one]
      exact Real.rpow_le_rpow hs₂ (by linarith) (div_nonneg hq0.le h1ν.le)
    have hrhs : (1 - θ) / p * (|a₁⁻¹| ^ (p / (1 - θ)) * I₁) +
        (1 - ν) / q * ∫ ψ : DualUnitBall F.dual,
          (|ψ (a₂⁻¹ • b)| ^ (1 - ν) * ‖a₂⁻¹ • b‖ ^ ν) ^ (q / (1 - ν)) ∂τ ≤ 1 / r' := by
      have h1 := mul_le_mul_of_nonneg_left hI₁_bound (div_nonneg h1θ.le hp0.le)
      have h2 := mul_le_mul_of_nonneg_left hI₂_bound (div_nonneg h1ν.le hq0.le)
      linarith
    have hpow : |a₁⁻¹ * (a₂⁻¹ • b) (T x' - T x'')| ^ r' ≤ C ^ r' := by
      have hle' : (1 / r') * |a₁⁻¹ * (a₂⁻¹ • b) (T x' - T x'')| ^ r' ≤ C ^ r' * (1 / r') := by
        refine htest.trans ?_
        rw [mul_assoc ((1 - θ) / p)]
        exact mul_le_mul_of_nonneg_left hrhs (Real.rpow_nonneg hseq.1 r')
      rw [mul_comm (C ^ r') (1 / r')] at hle'
      exact le_of_mul_le_mul_left hle' (one_div_pos.2 hr'_pos)
    have hval : |a₁⁻¹ * (a₂⁻¹ • b) (T x' - T x'')| ≤ C := by
      rw [← Real.rpow_le_rpow_iff (abs_nonneg _) hseq.1 hr'_pos]
      exact hpow
    have hscale : |b (T x' - T x'')| = a₁ * a₂ * |a₁⁻¹ * (a₂⁻¹ • b) (T x' - T x'')| := by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, abs_mul,
        abs_of_pos (mul_pos (inv_pos.2 ha₁) (inv_pos.2 ha₂)), ← mul_assoc,
        mul_comm a₁ a₂, mul_assoc a₂ a₁ (a₁⁻¹ * a₂⁻¹), mul_inv_cancel_left₀ ha₁.ne',
        mul_inv_cancel₀ ha₂.ne', one_mul]
    rw [hscale]
    calc
      a₁ * a₂ * |a₁⁻¹ * (a₂⁻¹ • b) (T x' - T x'')| ≤ a₁ * a₂ * C :=
        mul_le_mul_of_nonneg_left hval (mul_pos ha₁ ha₂).le
      _ = C * (s₁ + δ) * (s₂ + δ) := by ring
  have hlim : Tendsto (fun n : ℕ ↦ C * (s₁ + (1 : ℝ) / ((n : ℝ) + 1)) *
      (s₂ + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (C * s₁ * s₂)) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using ((tendsto_const_nhds.mul (tendsto_const_nhds.add h0)).mul
      (tendsto_const_nhds.add h0))
  exact ge_of_tendsto hlim
    (eventually_atTop.2 ⟨0, fun n _ ↦ hmain ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)⟩)

/-- **Theorem 3** (`main.tex:996-1010`): characterization of Lipschitz
$(p, \theta, q, \nu)$-dominated operators:
factor domination `(1)`, two-measure Pietsch-type domination on $B_{X^\#}$ and $B_{F^{**}}$ with
regular Borel probability measures `(2)`, and the $\ell_{r'}$ sequence-norm inequality against
$\delta^L_{p,\theta}$ and $\delta_{q,\nu}$ `(3)` are pairwise equivalent. -/
theorem lipDominated_iff_measure_iff_seq {p θ q ν r r' : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    (IsLipDominated p θ q ν T ↔ ∃ C : ℝ, IsLipDominatedMeasureWith p θ q ν C T) ∧
      ((∃ C : ℝ, IsLipDominatedMeasureWith p θ q ν C T) ↔
        ∃ C : ℝ, IsLipDominatedSeqWith p θ q ν r' C T) := by
  refine ⟨⟨fun ⟨G, H, S, R, C, hw⟩ ↦ ⟨_, lipDominated_imp_measure_const hp1 hq1 hθ1 hν1 hw⟩,
      fun ⟨C, hmeas⟩ ↦ (measure_imp_lipDominated_const hp1 hq1 hθ1 hν1 hmeas).1⟩,
    ⟨fun ⟨C, hmeas⟩ ↦ ⟨C, measure_imp_seq_const hp1 hq1 hθ1 hν1 hrel hrr' hmeas⟩,
      fun ⟨C, hseq⟩ ↦ ⟨C, seq_imp_measure_const hp1 hq1 hθ1 hν1 hrel hrr' hseq⟩⟩⟩

/-- Exact equality of `lipDominatedNorm p θ q ν T` and the infimum of admissible constants in the
two-measure Pietsch-type domination condition (Theorem 3, `main.tex:996-1010`). -/
theorem lipDominatedNorm_eq_sInf_measure {p θ q ν : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    lipDominatedNorm p θ q ν T = sInf {C : ℝ | IsLipDominatedMeasureWith p θ q ν C T} := by
  by_cases hT : IsLipDominated p θ q ν T
  · refine le_antisymm ?_ ?_
    · refine le_csInf (let ⟨G, H, S, R, C, hw⟩ := hT
        ⟨_, lipDominated_imp_measure_const hp1 hq1 hθ1 hν1 hw⟩) ?_
      intro C hC
      exact (measure_imp_lipDominated_const hp1 hq1 hθ1 hν1 hC).2
    · refine (le_lipDominatedNorm_iff hT).2 fun G H S R C hw ↦ ?_
      exact csInf_le ⟨0, fun _ hC ↦ hC.1⟩
        (lipDominated_imp_measure_const hp1 hq1 hθ1 hν1 hw)
  · have hemp₂ : {C : ℝ | IsLipDominatedMeasureWith p θ q ν C T} = ∅ := by
      ext C
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hC
      exact hT (measure_imp_lipDominated_const hp1 hq1 hθ1 hν1 hC).1
    rw [lipDominatedNorm_eq_zero_of_not hT, hemp₂, Real.sInf_empty]

/-- Exact equality of `lipDominatedNorm p θ q ν T` and the infimum of admissible constants in the
$\ell_{r'}$ sequence-norm characterization (Theorem 3, `main.tex:996-1010`). -/
theorem lipDominatedNorm_eq_sInf_seq {p θ q ν r r' : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    lipDominatedNorm p θ q ν T = sInf {C : ℝ | IsLipDominatedSeqWith p θ q ν r' C T} := by
  rw [lipDominatedNorm_eq_sInf_measure hp1 hq1 hθ1 hν1 T]
  congr 1
  ext C
  exact ⟨fun h ↦ measure_imp_seq_const hp1 hq1 hθ1 hν1 hrel hrr' h,
    fun h ↦ seq_imp_measure_const hp1 hq1 hθ1 hν1 hrel hrr' h⟩

/-- Attainment of the $\ell_{r'}$ sequence-norm inequality at `lipDominatedNorm p θ q ν T` whenever
$T \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ (Theorem 3,
`main.tex:996-1010`). -/
theorem isLipDominatedSeqWith_lipDominatedNorm {p θ q ν r r' : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) :
    IsLipDominatedSeqWith p θ q ν r' (lipDominatedNorm p θ q ν T) T := by
  have hnonempty : {C : ℝ | IsLipDominatedSeqWith p θ q ν r' C T}.Nonempty :=
    ((lipDominated_iff_measure_iff_seq hp1 hq1 hθ1 hν1 hrel hrr' T).2.1
      ((lipDominated_iff_measure_iff_seq hp1 hq1 hθ1 hν1 hrel hrr' T).1.1 hT))
  refine ⟨lipDominatedNorm_nonneg p θ q ν T, fun m σ x' x'' b ↦ ?_⟩
  rw [lipDominatedNorm_eq_sInf_seq hp1 hq1 hθ1 hν1 hrel hrr' T]
  have hL : 0 ≤ lipDeltaNorm p θ σ x' x'' := lipDeltaNorm_nonneg p θ σ x' x''
  have hB : 0 ≤ linearDeltaNorm (E := F.dual) q ν b :=
    linearDeltaNorm_nonneg (E := F.dual) q ν b
  rcases (mul_nonneg hL hB).eq_or_lt with h0 | hpos
  · obtain ⟨C, hC⟩ := hnonempty
    have hle := hC.2 m σ x' x'' b
    rw [mul_assoc, ← h0, mul_zero] at hle ⊢
    exact hle
  · rw [mul_assoc, ← div_le_iff₀ hpos]
    exact le_csInf hnonempty fun C hC ↦ (div_le_iff₀ hpos).2 <| by
      simpa [mul_assoc] using hC.2 m σ x' x'' b

/-- Attainment of the two-measure Pietsch-type domination condition at `lipDominatedNorm p θ q ν T`
whenever $T \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ and
$\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$ with $\frac{1}{r} + \frac{1}{r'} = 1$
(Theorem 3, `main.tex:996-1010`). -/
theorem isLipDominatedMeasureWith_lipDominatedNorm {p θ q ν r r' : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) :
    IsLipDominatedMeasureWith p θ q ν (lipDominatedNorm p θ q ν T) T :=
  seq_imp_measure_const hp1 hq1 hθ1 hν1 hrel hrr'
    (isLipDominatedSeqWith_lipDominatedNorm hp1 hq1 hθ1 hν1 hrel hrr' hT)

/-! ### 3. Completeness and Banach nonlinear ideal -/

private lemma lipOp_tendsto_pointwise {X : PointedMetricSpace} {F : RealBanachSpace}
    {u : ℕ → LipOp X F} {T : LipOp X F} (hT_lim : Tendsto u atTop (𝓝 T)) (n : ℕ) (x : X) :
    Tendsto (fun k ↦ (u k - u n) x) atTop (𝓝 ((T - u n) x)) := by
  refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
  rcases (dist_nonneg (x := x) (y := X.basepoint)).eq_or_lt with hd0 | hdpos
  · have hxb : x = X.basepoint := dist_eq_zero.1 hd0.symm
    exact ⟨0, fun k _ ↦ by simpa [hxb, LipOp.sub_apply, LipOp.apply_basepoint] using hδ⟩
  · rw [Metric.tendsto_atTop] at hT_lim
    obtain ⟨K, hK⟩ := hT_lim (δ / dist x X.basepoint) (div_pos hδ hdpos)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff : (u k - u n) x - (T - u n) x = (u k - T) x := by simp only [LipOp.sub_apply]; abel
    rw [hdiff]
    calc
      ‖(u k - T) x‖ ≤ ‖u k - T‖ * dist x X.basepoint :=
        (u k - T).norm_apply_le_norm_mul_dist x
      _ < (δ / dist x X.basepoint) * dist x X.basepoint :=
        mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hK k hk) hdpos
      _ = δ := div_mul_cancel₀ δ hdpos.ne'

private lemma lipDominatedSeqWith_tail_of_cauchy {p θ q ν r r' : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hr1 : 1 ≤ r)
    (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) (hrr' : 1 / r + 1 / r' = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace}
    {u : ℕ → LipOp X F} {T : LipOp X F}
    (hu_mem : ∀ n, IsLipDominated p θ q ν (u n))
    (hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, lipDominatedNorm p θ q ν (u m - u n) < ε)
    (hT_lim : Tendsto u atTop (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, IsLipDominatedSeqWith p θ q ν r' ε (T - u n) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by linarith
  have hr'_pos : 0 < r' := one_div_pos.1 (by rw [hr'_inv]; positivity)
  let I := lipDominatedNormedIdeal p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 hr0 hrel
  obtain ⟨N, hN⟩ := hu_cauchy ε hε
  refine ⟨N, fun n hn ↦ ⟨hε.le, fun m σ x' x'' b ↦ ?_⟩⟩
  have hpt_lim : Tendsto
      (fun k ↦ (∑ j : Fin m, |σ j * b j ((u k - u n) (x' j) - (u k - u n) (x'' j))| ^ r') ^
        (1 / r'))
      atTop
      (𝓝 ((∑ j : Fin m, |σ j * b j ((T - u n) (x' j) - (T - u n) (x'' j))| ^ r') ^
        (1 / r'))) := by
    refine (tendsto_finsetSum Finset.univ fun j _ ↦ ?_).rpow_const
      (Or.inr (one_div_pos.2 hr'_pos).le)
    have hj := (lipOp_tendsto_pointwise hT_lim n (x' j)).sub
      (lipOp_tendsto_pointwise hT_lim n (x'' j))
    exact ((tendsto_const_nhds.mul ((b j).continuous.tendsto _ |>.comp hj)).abs).rpow_const
      (Or.inr hr'_pos.le)
  refine le_of_tendsto hpt_lim (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
  have hseq_kn := isLipDominatedSeqWith_lipDominatedNorm hp1 hq1 hθ1 hν1 hrel hrr'
    (I.sub_mem (hu_mem k) (hu_mem n))
  have hkn_lt : lipDominatedNorm p θ q ν (u k - u n) < ε := hN k hk n hn
  have h1 : 0 ≤ lipDeltaNorm p θ σ x' x'' := lipDeltaNorm_nonneg p θ σ x' x''
  have h2 : 0 ≤ linearDeltaNorm (E := F.dual) q ν b :=
    linearDeltaNorm_nonneg (E := F.dual) q ν b
  calc
    (∑ j : Fin m, |σ j * b j ((u k - u n) (x' j) - (u k - u n) (x'' j))| ^ r') ^ (1 / r')
        ≤ lipDominatedNorm p θ q ν (u k - u n) * lipDeltaNorm p θ σ x' x'' *
            linearDeltaNorm (E := F.dual) q ν b := hseq_kn.2 m σ x' x'' b
    _ ≤ ε * lipDeltaNorm p θ σ x' x'' * linearDeltaNorm (E := F.dual) q ν b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn_lt.le h1) h2

/-- Corollary 1 (Eq. (26) `main.tex:1099-1130`):
completeness of $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ under $D^L_{(p, \theta, q, \nu)}$
for $1 \le p, q$, $0 \le \theta, \nu < 1$, and $1 \le r$ with
$\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$. -/
theorem isComplete_lipDominated (p θ q ν r : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hr1 : 1 ≤ r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) :
    (lipDominatedNormedIdeal p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1
      (zero_lt_one.trans_le hr1) hrel).IsComplete := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let r' : ℝ := ((1 - θ) / p + (1 - ν) / q)⁻¹
  have hr'_inv : 1 / r' = (1 - θ) / p + (1 - ν) / q := by dsimp [r']; simp
  have hrr' : 1 / r + 1 / r' = 1 := by linarith
  let I := lipDominatedNormedIdeal p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 hr0 hrel
  intro X F u hu_mem hu_cauchy
  have hu_lipCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_le_lipDominatedNorm hp0 hθ1 hν1
      (I.sub_mem (hu_mem m) (hu_mem n))).trans_lt (hN m hm n hn)
  obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hu_lipCauchy
  obtain ⟨N₁, hN₁⟩ := lipDominatedSeqWith_tail_of_cauchy hp1 hq1 hθ0 hθ1 hν0 hν1 hr1 hrel hrr'
    hu_mem hu_cauchy hT_lim zero_lt_one
  have hdiff_mem : IsLipDominated p θ q ν (T - u N₁) :=
    ((lipDominated_iff_measure_iff_seq hp1 hq1 hθ1 hν1 hrel hrr' (T - u N₁)).1.2
      ((lipDominated_iff_measure_iff_seq hp1 hq1 hθ1 hν1 hrel hrr' (T - u N₁)).2.2
        ⟨1, hN₁ N₁ le_rfl⟩))
  have hT_mem : IsLipDominated p θ q ν T := by
    have hsum : T = (T - u N₁) + u N₁ := by abel
    rw [hsum]; exact I.add_mem hdiff_mem (hu_mem N₁)
  refine ⟨T, hT_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := lipDominatedSeqWith_tail_of_cauchy hp1 hq1 hθ0 hθ1 hν0 hν1 hr1 hrel hrr'
    hu_mem hu_cauchy hT_lim (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : lipDominatedNorm p θ q ν (T - u n) ≤ ε / 2 := by
    rw [lipDominatedNorm_eq_sInf_seq hp1 hq1 hθ1 hν1 hrel hrr' (T - u n)]
    exact csInf_le ⟨0, fun _ hC ↦ hC.1⟩ (hN n hn)
  rw [Real.dist_eq, sub_zero]
  change |lipDominatedNorm p θ q ν (T - u n)| < ε
  rw [abs_of_nonneg (lipDominatedNorm_nonneg p θ q ν _)]
  linarith

/-- Completeness instance on `LipDominatedSpace` (Corollary 1,
`main.tex:1099-1130`). -/
instance instCompleteSpaceLipDominatedSpace (p θ q ν r : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hr1 : 1 ≤ r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    (X : PointedMetricSpace) (F : RealBanachSpace) :
    CompleteSpace (LipDominatedSpace p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 (zero_lt_one.trans_le hr1)
      hrel X F) :=
  NormedNonlinearIdeal.Component.completeSpace_of_isComplete
    (isComplete_lipDominated p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 hr1 hrel)

/-- Proposition 23 (`main.tex:1135-1137`): the Banach nonlinear ideal
$[\mathcal{D}^L_{(p, \theta, q, \nu)}, D^L_{(p, \theta, q, \nu)}]$ for $1 \le p, q$,
$0 \le \theta, \nu < 1$, and $1 \le r$ satisfying
$\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$. -/
def lipDominatedIdeal (p θ q ν r : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hr1 : 1 ≤ r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) : BanachNonlinearIdeal where
  toPNormedNonlinearIdeal :=
    lipDominatedNormedIdeal p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 (zero_lt_one.trans_le hr1) hrel
  isComplete := isComplete_lipDominated p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 hr1 hrel

end Papers.arxiv_1806_06060
