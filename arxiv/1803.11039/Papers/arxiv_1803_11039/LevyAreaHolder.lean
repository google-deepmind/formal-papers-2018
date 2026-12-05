module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.GaussianLift
public import Papers.arxiv_1803_11039.StationaryLevyArea

import PaperLib.Probability.RoughPath.GaussianModification
import PaperLib.Probability.RoughPath.TwoDimVariation
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.GarsiaRodemichRumsey
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second-Moment Bounds and Pathwise Hölder Growth for Stationary fOU Lévy Area

This module formalizes Section 3.1.3 (Eq. (3.23), Proposition 3.10,
and the $H = 1 / 2$ linear bound) and Section 3.2 (`fOU_ActaMS.tex:1083–1085`) of Zhongmin Qian
and Xingcheng Xu, *"Lévy Area Analysis and Parameter
Estimation for fOU Processes via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`),
proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 3.1.3 (Eq. (3.23)):
  `inWienerChaos_fouRoughIntegralX_stationary`,
  `tendsto_dyadicTwoDimFullTrapSum_sub_fullSum`,
  `integral_sq_fouRoughIntegralX_stationary_le`,
  `integral_sq_fouRoughIntegralX_stationary_half_le`.
* `arXiv:1803.11039v3`, Section 3.2 (`fOU_ActaMS.tex:1083–1085`):
  `integral_sq_fouRoughIntegralX_stationary_ge_one_le`.
* `arXiv:1803.11039v3`, Section 3.1.3, Proposition 3.10:
  `exists_holder_fouRoughIntegralX_fouStepTwo_offDiag`,
  `exists_holder_fouRoughIntegralX_stationary_offDiag`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Second Wiener Chaos Membership and Covariance Variation Helpers -/

section ChaosAndCovariance

/-- Second inhomogeneous Wiener chaos membership for the stationary fOU rough integral
`fouRoughIntegralX (fun r ↦ Xbar r ω) (fouStepTwo ...) s t i j` (`0 ≤ s ≤ t`). -/
theorem inWienerChaos_fouRoughIntegralX_stationary {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin d) :
    InWienerChaos P 2 (fun ω ↦ fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      s t i j) := by
  let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  have hXbar := isGaussianRoughProcess_fouStationaryCont_diagonal hH3 hH1 hB hlam hΓ σ
  have hW := isGaussianProcess_coord hXbar.isGaussianProcess
  have hbase : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ Xbar ti.1 ω ti.2) P 2
      (fun ω ↦ Xbar s ω i * (Xbar t ω j - Xbar s ω j)) :=
    ((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
      (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).congr_ae
      (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hstep2 : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ Xbar ti.1 ω ti.2) P 2
      (fun ω ↦ fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω) (s, t) i j) :=
    InProcessWienerChaos.of_tendsto_eLpNorm_two
      (Eventually.of_forall fun N ↦
        inProcessWienerChaos_dyadicAnchoredStratMatrix hXbar.isGaussianProcess s t N i j)
      (tendsto_dyadicAnchoredStratMatrix_fouStationaryCont_L2 hH3 hH1 hB h𝔹 hlam hΓ σ hs hst i j)
  exact ((hbase.add hstep2).congr_ae (.of_forall fun ω ↦ by
    dsimp only [Xbar]
    simp only [Pi.add_apply, fouRoughIntegralX_apply, Matrix.add_apply, matrixOuterProd_apply,
      Pi.sub_apply])).inWienerChaos

private lemma cov_fouStationaryCont_diagonal_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) (q : Fin d) :
    (fun uv : ℝ × ℝ ↦
      ∫ ω, fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.1 ω q *
        fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.2 ω q ∂P) =
      fun uv : ℝ × ℝ ↦ fouStationaryCov H σ (lam q) (uv.2 - uv.1) := by
  ext uv
  have hae : (fun ω ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.1 ω q *
      fouStationaryCont hB (Matrix.diagonal lam) hΓ σ uv.2 ω q) =ᵐ[P]
      fun ω ↦ fouStationary1D σ (lam q) (fun r ω' ↦ B r ω' q) uv.1 ω *
        fouStationary1D σ (lam q) (fun r ω' ↦ B r ω' q) uv.2 ω := by
    filter_upwards [ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ,
      ae_fouStationary1DCont_eq (hB.coord q) σ (hlam q)] with ω h1 h2
    rw [h1 uv.1 q, h1 uv.2 q, h2 uv.1, h2 uv.2]
  rw [integral_congr_ae hae]
  exact cov_fouStationary1D_eq (hB.coord q) σ (hlam q) uv.1 uv.2

private lemma holder_fouStationaryCov_real_of_le_half {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_H ≥ 0, ∀ a b : ℝ,
      |fouStationaryCov H σ lam b - fouStationaryCov H σ lam a| ≤ C_H * |b - a| ^ (2 * H) := by
  rcases hH1.lt_or_eq with hlt | rfl
  · exact holder_fouStationaryCov_real hH0 hlt σ hlam
  · refine ⟨σ ^ 2 / 2, by positivity, fun a b ↦ ?_⟩
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      fouStationaryCov_one_half σ hlam b, fouStationaryCov_one_half σ hlam a,
      ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg σ) (by positivity))]
    have hexp : |Real.exp (-lam * |b|) - Real.exp (-lam * |a|)| ≤ lam * |(|b| - |a|)| := by
      have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
        (f' := Real.exp) (s := Iic 0) (x := -lam * |a|) (y := -lam * |b|)
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]; exact Real.exp_le_one_iff.mpr hx)
        (convex_Iic 0)
        (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (abs_nonneg a)))
        (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (abs_nonneg b)))
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show -lam * |b| - -lam * |a| = -(lam * (|b| - |a|)) by ring,
        abs_neg, abs_mul, abs_of_pos hlam] at hl
    calc σ ^ 2 / (2 * lam) * |Real.exp (-lam * |b|) - Real.exp (-lam * |a|)|
        ≤ σ ^ 2 / (2 * lam) * (lam * |b - a|) := mul_le_mul_of_nonneg_left
            (hexp.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub b a) hlam.le))
            (by positivity)
      _ = σ ^ 2 / 2 * |b - a| := by field_simp [hlam.ne']

private lemma fouCov_eq_cov_fouStationary1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} {B : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1)) =
      fun uv : ℝ × ℝ ↦
        ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P :=
  funext fun uv ↦ (cov_fouStationary1D_eq hB σ hlam uv.1 uv.2).symm

private lemma hasFiniteTwoDimPVar_fouCov_of_le_half {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    HasFiniteTwoDimPVar (1 / (2 * H))
      (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1)) s t s t := by
  obtain ⟨_, _, P, _, B, hB⟩ := exists_isTwoSidedFBM hH0 (by linarith : H ≤ 1)
  rw [fouCov_eq_cov_fouStationary1D hB σ hlam]
  rcases hH1.lt_or_eq with hlt | rfl
  · exact hasFiniteTwoDimPVar_fouStationary1D hH0 hlt hB σ hlam s t
  · simpa only [show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num] using
      hasFiniteTwoDimPVar_fouStationary1D_half hB σ hlam s t

private lemma twoDimPVar_fouCov_rpow_le_of_le_half {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C ≥ 0, ∀ {s t : ℝ}, s ≤ t →
      twoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
        s t s t ^ (1 / (2 * H)) ≤ C * (t - s) := by
  obtain ⟨_, _, P, _, B, hB⟩ := exists_isTwoSidedFBM hH0 (by linarith : H ≤ 1)
  have hcov := fouCov_eq_cov_fouStationary1D hB σ hlam
  rcases hH1.lt_or_eq with hlt | rfl
  · obtain ⟨C, hC0, hC⟩ := twoDimPVar_fouStationary1D_rpow_le hH0 hlt σ hlam
    exact ⟨C, hC0, fun {s t} hst ↦ by rw [hcov]; exact hC hB hst⟩
  · refine ⟨6 * σ ^ 2, by positivity, fun {s t} hst ↦ ?_⟩
    rw [hcov, show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact twoDimPVar_fouStationary1D_half_le hB σ hlam hst

private lemma abs_rectIncrement_fouCov_le_of_le_half {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C ≥ 0, ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
        (u₁, u₂) (v₁, v₂)| ≤ C * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) := by
  obtain ⟨_, _, P, _, B, hB⟩ := exists_isTwoSidedFBM hH0 (by linarith : H ≤ 1)
  have hcov := fouCov_eq_cov_fouStationary1D hB σ hlam
  rcases hH1.lt_or_eq with hlt | rfl
  · obtain ⟨C, hC0, hC⟩ := abs_rectIncrement_fouStationaryCov_le hH0 hlt σ hlam
    exact ⟨C, hC0, fun hu hv ↦ by rw [hcov]; exact hC hB hu hv⟩
  · refine ⟨σ ^ 2, sq_nonneg σ, fun hu hv ↦ ?_⟩
    rw [hcov, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact abs_rectIncrement_fouStationaryCov_half_le hB σ hlam hu hv

end ChaosAndCovariance

/-! ### 2. Eq. (3.23), `H = 1/2` Bound, and Section 3.2 (`fOU_ActaMS.tex:1083–1085`) -/

section SecondMomentBounds

/-- Convergence to `0` of the difference between unanchored trapezoidal and left-point 2D dyadic
sums of the stationary fOU covariance kernels (`1 / 3 < H ≤ 1 / 2`, `s ≤ t`). -/
theorem tendsto_dyadicTwoDimFullTrapSum_sub_fullSum {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    (σ lam₁ lam₂ : ℝ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun N : ℕ ↦
      dyadicTwoDimFullTrapSum (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam₁ (uv.2 - uv.1))
        (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam₂ (uv.2 - uv.1)) s t N -
      dyadicTwoDimFullSum (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam₁ (uv.2 - uv.1))
        (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam₂ (uv.2 - uv.1)) s t N)
      atTop (𝓝 0) := by
  have hH0 : 0 < H := by linarith
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  let R₁ : ℝ × ℝ → ℝ := fun uv ↦ fouStationaryCov H σ lam₁ (uv.2 - uv.1)
  let R₂ : ℝ × ℝ → ℝ := fun uv ↦ fouStationaryCov H σ lam₂ (uv.2 - uv.1)
  obtain ⟨C_r, hCr0, hCr⟩ := holder_fouStationaryCov_real_of_le_half hH0 hH1 σ hlam₁
  have hR₂_fin : HasFiniteTwoDimPVar (1 / (2 * H)) R₂ s t s t :=
    hasFiniteTwoDimPVar_fouCov_of_le_half hH0 hH1 σ hlam₂ s t
  let V : ℝ := twoDimPVar (1 / (2 * H)) R₂ s t s t
  have hV0 : 0 ≤ V := twoDimPVar_nonneg (1 / (2 * H)) R₂ s t s t
  let r : ℝ := (2 : ℝ) ^ (2 - 6 * H)
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) * C_r * V * (t - s) ^ (2 * H)) * r ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul _
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  let u : ℕ → ℝ := dyadicPt s t N
  let δ : ℝ := (t - s) / (2 : ℝ) ^ N
  have hδ0 : 0 ≤ δ := div_nonneg hts (by positivity)
  have hcell₁ : ∀ a b : ℕ,
      |(1 / 4 : ℝ) * (R₁ (u a, u b) + R₁ (u (a + 1), u b) +
        R₁ (u a, u (b + 1)) + R₁ (u (a + 1), u (b + 1))) - R₁ (u a, u b)| ≤
      (1 / 2 : ℝ) * C_r * δ ^ (2 * H) := fun a b ↦ by
    have hdiag : R₁ (u (a + 1), u (b + 1)) = R₁ (u a, u b) := by
      dsimp only [R₁]; congr 1
      have ha := dyadicPt_succ_sub s t N a; have hb := dyadicPt_succ_sub s t N b
      dsimp only [u]; linarith
    have h1 : |R₁ (u (a + 1), u b) - R₁ (u a, u b)| ≤ C_r * δ ^ (2 * H) := by
      refine (hCr (u b - u a) (u b - u (a + 1))).trans_eq ?_
      rw [show (u b - u (a + 1)) - (u b - u a) = -(u (a + 1) - u a) by ring, abs_neg,
        dyadicPt_succ_sub, abs_of_nonneg hδ0]
    have h2 : |R₁ (u a, u (b + 1)) - R₁ (u a, u b)| ≤ C_r * δ ^ (2 * H) := by
      refine (hCr (u b - u a) (u (b + 1) - u a)).trans_eq ?_
      rw [show (u (b + 1) - u a) - (u b - u a) = u (b + 1) - u b by ring,
        dyadicPt_succ_sub, abs_of_nonneg hδ0]
    rw [show (1 / 4 : ℝ) * (R₁ (u a, u b) + R₁ (u (a + 1), u b) +
        R₁ (u a, u (b + 1)) + R₁ (u (a + 1), u (b + 1))) - R₁ (u a, u b) =
      (1 / 4 : ℝ) * ((R₁ (u (a + 1), u b) - R₁ (u a, u b)) +
        (R₁ (u a, u (b + 1)) - R₁ (u a, u b))) by rw [hdiag]; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith [abs_add_le (R₁ (u (a + 1), u b) - R₁ (u a, u b))
      (R₁ (u a, u (b + 1)) - R₁ (u a, u b))]
  have hsum_diff :
      |dyadicTwoDimFullTrapSum R₁ R₂ s t N - dyadicTwoDimFullSum R₁ R₂ s t N| ≤
        ((1 / 2 : ℝ) * C_r * δ ^ (2 * H)) *
          ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N),
            |rectIncrement R₂ (u a, u (a + 1)) (u b, u (b + 1))| := by
    rw [dyadicTwoDimFullTrapSum_def, dyadicTwoDimFullSum_def, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hcell₁ a b) (abs_nonneg _)
  let S : Finset (ℕ × ℕ) := Finset.range (2 ^ N) ×ˢ Finset.range (2 ^ N)
  have hS_card : (S.card : ℝ) = ((2 : ℝ) ^ N) ^ 2 := by
    simp only [S, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, sq]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by rw [hS_card]; positivity
  let z : ℕ × ℕ → ℝ := fun ab ↦ |rectIncrement R₂ (u ab.1, u (ab.1 + 1)) (u ab.2, u (ab.2 + 1))|
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow S (fun _ ↦ 1 / (S.card : ℝ)) z
    (fun _ _ ↦ by positivity)
    (by simp only [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hS_pos.ne'])
    (fun _ _ ↦ abs_nonneg _)
    ((one_le_div (by positivity)).mpr (by linarith) : 1 ≤ 1 / (2 * H))
  have hvar_sum : ∑ ab ∈ S, z ab ^ (1 / (2 * H)) ≤ V ^ (1 / (2 * H)) := by
    simpa only [S, Finset.sum_product, z, Real.norm_eq_abs] using
      hR₂_fin.sum_norm_rectIncrement_rpow_le (by positivity)
        ((monotone_dyadicPt hst N).monotoneOn _) (fun k hk ↦ dyadicPt_mem_Icc hst N hk)
        ((monotone_dyadicPt hst N).monotoneOn _) (fun k hk ↦ dyadicPt_mem_Icc hst N hk)
  have hrhs_pow : ((1 / (S.card : ℝ)) * ∑ ab ∈ S, z ab) ^ (1 / (2 * H)) ≤
      (1 / (S.card : ℝ)) * V ^ (1 / (2 * H)) := by
    rw [Finset.mul_sum]
    refine hmean.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hvar_sum (by positivity)
  have hsum_z_le : ∑ ab ∈ S, z ab ≤ (S.card : ℝ) ^ (1 - 2 * H) * V := by
    have hpow := Real.rpow_le_rpow (by positivity) hrhs_pow (by positivity : 0 ≤ 2 * H)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * H ≠ 0),
      Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg hV0 _),
      ← Real.rpow_mul hV0, one_div_mul_cancel (by positivity : 2 * H ≠ 0), Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hS_pos.le
    rw [← mul_assoc, mul_one_div_cancel hS_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, one_div, Real.inv_rpow hS_pos.le, ← Real.rpow_neg hS_pos.le]
    nth_rw 1 [← Real.rpow_one (S.card : ℝ)]
    rw [← Real.rpow_add hS_pos]; ring_nf
  have hsum_z_eq : ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N),
      |rectIncrement R₂ (u a, u (a + 1)) (u b, u (b + 1))| = ∑ ab ∈ S, z ab := by
    simp [S, Finset.sum_product, z]
  have hpow_alg : δ ^ (2 * H) * (S.card : ℝ) ^ (1 - 2 * H) = (t - s) ^ (2 * H) * r ^ N := by
    have h1 : δ ^ (2 * H) = (t - s) ^ (2 * H) * (2 : ℝ) ^ (-(2 * H) * (N : ℝ)) := by
      dsimp only [δ]
      rw [Real.div_rpow hts (by positivity), div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) N,
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by norm_num)]; ring_nf
    have h2 : (S.card : ℝ) ^ (1 - 2 * H) = (2 : ℝ) ^ ((2 - 4 * H) * (N : ℝ)) := by
      rw [hS_card, ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ (N : ℝ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have h3 : r ^ N = (2 : ℝ) ^ ((2 - 6 * H) * (N : ℝ)) := by
      dsimp only [r]; rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2, h3, mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  calc |dyadicTwoDimFullTrapSum R₁ R₂ s t N - dyadicTwoDimFullSum R₁ R₂ s t N|
      ≤ ((1 / 2 : ℝ) * C_r * δ ^ (2 * H)) * ((S.card : ℝ) ^ (1 - 2 * H) * V) :=
        hsum_diff.trans (mul_le_mul_of_nonneg_left (hsum_z_eq ▸ hsum_z_le) (by positivity))
    _ = ((1 / 2 : ℝ) * C_r * V * (t - s) ^ (2 * H)) * r ^ N := by
        rw [show ((1 / 2 : ℝ) * C_r * δ ^ (2 * H)) * ((S.card : ℝ) ^ (1 - 2 * H) * V) =
            (1 / 2 : ℝ) * C_r * V * (δ ^ (2 * H) * (S.card : ℝ) ^ (1 - 2 * H)) by ring,
          hpow_alg]; ring

/-- **Eq. (3.23) (`fOU_ActaMS.tex:920–922`)**: for `1 / 3 < H ≤ 1 / 2` and `i ≠ j`, there exists a
constant `C ≥ 0` independent of `s, t` such that for all `0 ≤ s ≤ t`,
`𝔼[(∫_s^t X̄^i_u ∘ dX̄^j_u)^2] ≤ C (t - s)^{4H} + C (t - s)^{2H}`. -/
theorem integral_sq_fouRoughIntegralX_stationary_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    ∃ C ≥ 0, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ∫ ω, (fouRoughIntegralX
        (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
        s t i j) ^ 2 ∂P ≤ C * (t - s) ^ (4 * H) + C * (t - s) ^ (2 * H) := by
  have hH0 : 0 < H := by linarith
  have hH4 : 1 / 4 < H := by linarith
  let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  let R_cov (q : Fin d) (uv : ℝ × ℝ) : ℝ := fouStationaryCov H σ (lam q) (uv.2 - uv.1)
  obtain ⟨𝕏bar, h𝕏bar⟩ := exists_isGaussianRoughPathLift
    (isGaussianRoughProcess_fouStationaryCont_diagonal hH3 hH1 hB hlam hΓ σ)
  obtain ⟨C_bdy, hCbdy, hCbdy_bd⟩ := holder_fouStationaryCov_real_of_le_half hH0 hH1 σ (hlam i)
  obtain ⟨C_hol_i, hCholi0, hCholi_bd⟩ := abs_rectIncrement_fouCov_le_of_le_half hH0 hH1 σ (hlam i)
  obtain ⟨C_hol_j, hCholj0, hCholj_bd⟩ := abs_rectIncrement_fouCov_le_of_le_half hH0 hH1 σ (hlam j)
  obtain ⟨C_var_i, hCvari0, hCvari_bd⟩ := twoDimPVar_fouCov_rpow_le_of_le_half hH0 hH1 σ (hlam i)
  obtain ⟨C_var_j, hCvarj0, hCvarj_bd⟩ := twoDimPVar_fouCov_rpow_le_of_le_half hH0 hH1 σ (hlam j)
  let C_hol : ℝ := max C_hol_i C_hol_j
  let C_var : ℝ := max C_var_i C_var_j
  have hChol0 : 0 ≤ C_hol := le_max_of_le_left hCholi0
  have hCvar0 : 0 ≤ C_var := le_max_of_le_left hCvari0
  let K₁ : ℝ :=
    (2 * (2 : ℝ) ^ (-(4 * H - 1)) / (1 - (2 : ℝ) ^ (-(4 * H - 1))) ^ 2) *
      C_hol ^ (2 - 1 / (2 * H)) * C_var +
    2 * C_bdy * C_hol * ((2 : ℝ) ^ (-(4 * H)) / (1 - (2 : ℝ) ^ (1 - 4 * H)))
  let K₂ : ℝ := |fouStationaryCov H σ (lam i) 0| * C_hol
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (abs_nonneg _) hChol0
  refine ⟨max K₁ K₂, le_max_of_le_right hK₂0, fun {s t} hs hst ↦ ?_⟩
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have htrap := h𝕏bar.integral_unanchored_offDiag_sq hs hst hij
  rw [cov_fouStationaryCont_diagonal_eq hB hlam hΓ σ i,
    cov_fouStationaryCont_diagonal_eq hB hlam hΓ σ j] at htrap
  have hae_sq : (fun ω ↦ (Xbar s ω i * (Xbar t ω j - Xbar s ω j) + 𝕏bar (s, t) ω i j) ^ 2) =ᵐ[P]
      fun ω ↦ (fouRoughIntegralX (fun r ↦ Xbar r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) s t i j) ^ 2 := by
    filter_upwards [ae_fouRoughIntegralX_fouStepTwo_eq hH3 hH1 hB h𝔹 hlam hΓ σ h𝕏bar] with ω hω
    have hij_eq := congrFun (congrFun (hω s t hs hst) i) j
    simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply] at hij_eq
    rw [hij_eq]
  rw [integral_congr_ae hae_sq] at htrap
  have hfull_tend : Tendsto (fun N ↦ dyadicTwoDimFullSum (R_cov i) (R_cov j) s t N) atTop
      (𝓝 (∫ ω, (fouRoughIntegralX (fun r ↦ Xbar r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) s t i j) ^ 2 ∂P))
          := by
    have hsub := tendsto_dyadicTwoDimFullTrapSum_sub_fullSum hH3 hH1 σ (lam i) (lam j)
      (hlam i) (hlam j) hst
    simpa only [sub_sub_cancel, sub_zero] using htrap.sub hsub
  have hfull_bd : ∀ N : ℕ,
      dyadicTwoDimFullSum (R_cov i) (R_cov j) s t N ≤
        max K₁ K₂ * (t - s) ^ (4 * H) + max K₁ K₂ * (t - s) ^ (2 * H) := fun N ↦ by
    have hRi_hol : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
        ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
        |rectIncrement (R_cov i) (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) :=
      fun _ _ _ _ hu _ _ _ _ hv ↦ (hCholi_bd hu hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
          (le_min (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)) _))
    have hRj_hol : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
        ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
        |rectIncrement (R_cov j) (u₁, u₂) (v₁, v₂)| ≤ C_hol * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) :=
      fun _ _ _ _ hu _ _ _ _ hv ↦ (hCholj_bd hu hv).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg
          (le_min (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)) _))
    have hbd := abs_dyadicTwoDimFullSum_le hst hH4 hCvar0 hChol0
      (hasFiniteTwoDimPVar_fouCov_of_le_half hH0 hH1 σ (hlam i) s t)
      (hasFiniteTwoDimPVar_fouCov_of_le_half hH0 hH1 σ (hlam j) s t)
      ((hCvari_bd hst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hts))
      ((hCvarj_bd hst).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hts))
      hRi_hol hRj_hol hCbdy
      (fun u₁ _ u₂ _ hu ↦ (hCbdy_bd (s - u₁) (s - u₂)).trans_eq (by
        rw [show (s - u₂) - (s - u₁) = -(u₂ - u₁) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hu)]))
      (fun v₁ _ v₂ _ hv ↦ (hCbdy_bd (v₁ - s) (v₂ - s)).trans_eq (by
        rw [show (v₂ - s) - (v₁ - s) = v₂ - v₁ by ring, abs_of_nonneg (sub_nonneg.mpr hv)]))
      N
    have hrem_le : |R_cov i (s, s)| * |rectIncrement (R_cov j) (s, t) (s, t)| ≤
        K₂ * (t - s) ^ (2 * H) := by
      have h1 : R_cov i (s, s) = fouStationaryCov H σ (lam i) 0 := by
        dsimp only [R_cov]; rw [sub_self]
      have h2 := hRj_hol s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
        s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
      rw [min_self] at h2
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by dsimp only [K₂]; ring)
    exact (le_abs_self _).trans (hbd.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (Real.rpow_nonneg hts _))
      (hrem_le.trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂)
        (Real.rpow_nonneg hts _)))))
  exact le_of_tendsto hfull_tend (Eventually.of_forall hfull_bd)

private lemma convexOn_fouStationaryCov_half_local {σ lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ (Ici 0) (fouStationaryCov (1 / 2) σ lam) := by
  have h1 : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ Real.exp (-lam * t)) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) (by fun_prop)
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop) fun t _ ↦ ?_
    have hd1 : deriv (fun x : ℝ ↦ Real.exp (-lam * x)) = fun x : ℝ ↦ -lam * Real.exp (-lam * x) :=
      funext fun x ↦ (((hasDerivAt_id x).const_mul (-lam)).exp.congr_deriv
        (by dsimp only [id_eq]; ring)).deriv
    have hd2 : deriv (fun x : ℝ ↦ -lam * Real.exp (-lam * x)) t =
        lam ^ 2 * Real.exp (-lam * t) :=
      (((((hasDerivAt_id t).const_mul (-lam)).exp).const_mul (-lam)).congr_deriv
        (by dsimp only [id_eq]; ring)).deriv
    change 0 ≤ deriv (deriv (fun x : ℝ ↦ Real.exp (-lam * x))) t; rw [hd1, hd2]; positivity
  exact (h1.smul (by positivity : 0 ≤ σ ^ 2 / (2 * lam))).congr fun t ht ↦ by
    change (σ ^ 2 / (2 * lam)) • Real.exp (-lam * t) = fouStationaryCov (1 / 2) σ lam t
    rw [fouStationaryCov_one_half σ hlam t, abs_of_nonneg ht, smul_eq_mul]

private lemma convexOn_rectIncrement_nonpos_local {σ lam : ℝ} (hlam : 0 < lam)
    {t₁ t₂ t₃ t₄ : ℝ} (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄) :
    rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov (1 / 2) σ lam (uv.2 - uv.1))
      (t₁, t₂) (t₃, t₄) ≤ 0 := by
  have hconv := convexOn_fouStationaryCov_half_local (σ := σ) hlam
  let a := t₃ - t₂; let b := t₄ - t₂; let c := t₃ - t₁; let d := t₄ - t₁
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hL : 0 ≤ d - a := by dsimp [a, d]; linarith
  rw [rectIncrement_apply]
  rcases hL.eq_or_lt with h0 | hpos
  · have hb : b = a := by dsimp [a, b, d] at h0 ⊢; linarith
    have hc : c = a := by dsimp [a, c, d] at h0 ⊢; linarith
    have hd' : d = a := by linarith
    change fouStationaryCov (1 / 2) σ lam b - fouStationaryCov (1 / 2) σ lam d -
      fouStationaryCov (1 / 2) σ lam a + fouStationaryCov (1 / 2) σ lam c ≤ 0
    rw [hb, hc, hd']; ring_nf; exact le_rfl
  · let θ : ℝ := (d - b) / (d - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [b, d]; linarith) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one hpos]; dsimp [a, b, d]; linarith
    have hA := hconv.2 ha0 hd0 hθ0 hθ1 (by ring)
    have hB := hconv.2 ha0 hd0 hθ1 hθ0 (by ring)
    simp only [smul_eq_mul] at hA hB
    have hp1 : θ * a + (1 - θ) * d = b := by
      dsimp only [θ]; field_simp [hpos.ne']; dsimp [a, b, d]; ring
    have hp2 : (1 - θ) * a + θ * d = c := by
      dsimp only [θ]; field_simp [hpos.ne']; dsimp [a, c, d]; ring
    rw [hp1] at hA; rw [hp2] at hB
    change fouStationaryCov (1 / 2) σ lam b - fouStationaryCov (1 / 2) σ lam d -
      fouStationaryCov (1 / 2) σ lam a + fouStationaryCov (1 / 2) σ lam c ≤ 0
    linarith

/-- **Tighter `H = 1 / 2` linear second-moment bound**: for `H = 1 / 2`, `i ≠ j`, and all
`0 ≤ s ≤ t`,
`𝔼[(∫_s^t X̄^i_u ∘ dX̄^j_u)^2] ≤ 2 * fouStationaryCov (1 / 2) σ (lam i) 0 * σ ^ 2 * (t - s)`. -/
theorem integral_sq_fouRoughIntegralX_stationary_half_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d (1 / 2) B P)
    (h𝔹 : IsGaussianRoughPathLift d (1 / 2) B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {i j : Fin d} (hij : i ≠ j) :
    ∫ ω, (fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      s t i j) ^ 2 ∂P ≤
      2 * fouStationaryCov (1 / 2) σ (lam i) 0 * σ ^ 2 * (t - s) := by
  have hH3 : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  have hH1 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  let R_cov (q : Fin d) (uv : ℝ × ℝ) : ℝ := fouStationaryCov (1 / 2) σ (lam q) (uv.2 - uv.1)
  obtain ⟨𝕏bar, h𝕏bar⟩ := exists_isGaussianRoughPathLift
    (isGaussianRoughProcess_fouStationaryCont_diagonal hH3 hH1 hB hlam hΓ σ)
  have htrap := h𝕏bar.integral_unanchored_offDiag_sq hs hst hij
  rw [cov_fouStationaryCont_diagonal_eq hB hlam hΓ σ i,
    cov_fouStationaryCont_diagonal_eq hB hlam hΓ σ j] at htrap
  have hae_sq : (fun ω ↦ (Xbar s ω i * (Xbar t ω j - Xbar s ω j) + 𝕏bar (s, t) ω i j) ^ 2) =ᵐ[P]
      fun ω ↦ (fouRoughIntegralX (fun r ↦ Xbar r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) s t i j) ^ 2 := by
    filter_upwards [ae_fouRoughIntegralX_fouStepTwo_eq hH3 hH1 hB h𝔹 hlam hΓ σ h𝕏bar] with ω hω
    have hij_eq := congrFun (congrFun (hω s t hs hst) i) j
    simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply] at hij_eq
    rw [hij_eq]
  rw [integral_congr_ae hae_sq] at htrap
  have hRi0 : 0 ≤ fouStationaryCov (1 / 2) σ (lam i) 0 := by
    have hi := hlam i; rw [fouStationaryCov_one_half σ hi 0]; positivity
  have hRi_bd : ∀ τ : ℝ, |fouStationaryCov (1 / 2) σ (lam i) τ| ≤
      fouStationaryCov (1 / 2) σ (lam i) 0 := fun τ ↦ by
    rw [fouStationaryCov_one_half σ (hlam i) τ, fouStationaryCov_one_half σ (hlam i) 0,
      abs_zero, mul_zero, Real.exp_zero, mul_one, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg σ) (by linarith [hlam i])),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (div_nonneg (sq_nonneg σ) (by linarith [hlam i]))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlam i).le)
        (abs_nonneg τ)))
  have htrap_bd : ∀ N : ℕ,
      dyadicTwoDimFullTrapSum (R_cov i) (R_cov j) s t N ≤
        2 * fouStationaryCov (1 / 2) σ (lam i) 0 * σ ^ 2 * (t - s) := fun N ↦ by
    let u := dyadicPt s t N
    let S : ℕ → ℕ → ℝ := fun a b ↦ rectIncrement (R_cov j) (u a, u (a + 1)) (u b, u (b + 1))
    have hdiag_val : ∀ x y : ℝ, x ≤ y →
        rectIncrement (R_cov j) (x, y) (x, y) =
          (σ ^ 2 / lam j) * (1 - Real.exp (-lam j * (y - x))) := fun x y hxy ↦ by
      simp only [rectIncrement_apply, R_cov, sub_self, fouStationaryCov_one_half σ (hlam j),
        abs_zero, mul_zero, Real.exp_zero, mul_one, abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      field_simp [(hlam j).ne']; ring
    have hdiag_nn : ∀ x y : ℝ, x ≤ y → 0 ≤ rectIncrement (R_cov j) (x, y) (x, y) :=
      fun x y hxy ↦ by
        rw [hdiag_val x y hxy]
        exact mul_nonneg (div_nonneg (sq_nonneg σ) (hlam j).le)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlam j).le) (sub_nonneg.mpr hxy))))
    have hdiag_le : ∀ x y : ℝ, x ≤ y →
        rectIncrement (R_cov j) (x, y) (x, y) ≤ σ ^ 2 * (y - x) := fun x y hxy ↦ by
      rw [hdiag_val x y hxy]
      have hexp : 1 - Real.exp (-lam j * (y - x)) ≤ lam j * (y - x) := by
        linarith [Real.add_one_le_exp (-lam j * (y - x))]
      calc (σ ^ 2 / lam j) * (1 - Real.exp (-lam j * (y - x)))
          ≤ (σ ^ 2 / lam j) * (lam j * (y - x)) :=
            mul_le_mul_of_nonneg_left hexp (div_nonneg (sq_nonneg σ) (hlam j).le)
        _ = σ ^ 2 * (y - x) := by field_simp [(hlam j).ne']
    have hoff_nonpos : ∀ a b : ℕ, a ≠ b → S a b ≤ 0 := fun a b hab ↦ by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact convexOn_rectIncrement_nonpos_local (hlam j)
          (monotone_dyadicPt hst N (Nat.le_succ a))
          (monotone_dyadicPt hst N (Nat.succ_le_of_lt hlt))
          (monotone_dyadicPt hst N (Nat.le_succ b))
      · rw [show S a b = S b a from rectIncrement_symm (fun x y ↦ by
          dsimp only [R_cov]; rw [← neg_sub x y, fouStationaryCov_neg]) _ _]
        exact convexOn_rectIncrement_nonpos_local (hlam j)
          (monotone_dyadicPt hst N (Nat.le_succ b))
          (monotone_dyadicPt hst N (Nat.succ_le_of_lt hgt))
          (monotone_dyadicPt hst N (Nat.le_succ a))
    have hcell_abs : ∀ a b : ℕ, |S a b| = (if a = b then 2 * S a a else 0) - S a b := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        rw [abs_of_nonneg (hdiag_nn _ _ (monotone_dyadicPt hst N (Nat.le_succ a)))]; ring
      · simp only [hab, ↓reduceIte, zero_sub]
        exact abs_of_nonpos (hoff_nonpos a b hab)
    have hsum_abs_le : ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N), |S a b| ≤
        2 * σ ^ 2 * (t - s) := by
      simp_rw [hcell_abs, Finset.sum_sub_distrib]
      have hdiag_sum : (∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N),
            if a = b then 2 * S a a else 0) = 2 * ∑ a ∈ Finset.range (2 ^ N), S a a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp [Finset.sum_ite_eq, ha]
      have htot_nn : 0 ≤ ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N), S a b := by
        change 0 ≤ ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N),
          rectIncrement (R_cov j) (u a, u (a + 1)) (u b, u (b + 1))
        rw [sum_rectIncrement_grid]
        simpa only [u, dyadicPt_zero, dyadicPt_two_pow] using hdiag_nn s t hst
      have hdiag_le_sum : ∑ a ∈ Finset.range (2 ^ N), S a a ≤ σ ^ 2 * (t - s) := by
        calc ∑ a ∈ Finset.range (2 ^ N), S a a
            ≤ ∑ a ∈ Finset.range (2 ^ N), σ ^ 2 * (u (a + 1) - u a) :=
              Finset.sum_le_sum fun a _ ↦
                hdiag_le _ _ (monotone_dyadicPt hst N (Nat.le_succ a))
          _ = σ ^ 2 * (t - s) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub]
              dsimp only [u]; rw [dyadicPt_two_pow, dyadicPt_zero]
      linarith
    have hcoeff_bd : ∀ a b : ℕ,
        |(1 / 4 : ℝ) * (R_cov i (u a, u b) + R_cov i (u (a + 1), u b) +
          R_cov i (u a, u (b + 1)) + R_cov i (u (a + 1), u (b + 1)))| ≤
          fouStationaryCov (1 / 2) σ (lam i) 0 := fun a b ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h1 := hRi_bd (u b - u a); have h2 := hRi_bd (u b - u (a + 1))
      have h3 := hRi_bd (u (b + 1) - u a); have h4 := hRi_bd (u (b + 1) - u (a + 1))
      have htri : |R_cov i (u a, u b) + R_cov i (u (a + 1), u b) +
            R_cov i (u a, u (b + 1)) + R_cov i (u (a + 1), u (b + 1))| ≤
          4 * fouStationaryCov (1 / 2) σ (lam i) 0 := by
        have ht1 := abs_add_le (R_cov i (u a, u b) + R_cov i (u (a + 1), u b) +
          R_cov i (u a, u (b + 1))) (R_cov i (u (a + 1), u (b + 1)))
        have ht2 := abs_add_le (R_cov i (u a, u b) + R_cov i (u (a + 1), u b))
          (R_cov i (u a, u (b + 1)))
        have ht3 := abs_add_le (R_cov i (u a, u b)) (R_cov i (u (a + 1), u b))
        dsimp only [R_cov] at ht1 ht2 ht3 ⊢; linarith
      linarith
    calc dyadicTwoDimFullTrapSum (R_cov i) (R_cov j) s t N
        ≤ |dyadicTwoDimFullTrapSum (R_cov i) (R_cov j) s t N| := le_abs_self _
      _ ≤ ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N),
            fouStationaryCov (1 / 2) σ (lam i) 0 * |S a b| := by
          rw [dyadicTwoDimFullTrapSum_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoeff_bd a b) (abs_nonneg _)
      _ = fouStationaryCov (1 / 2) σ (lam i) 0 *
            ∑ a ∈ Finset.range (2 ^ N), ∑ b ∈ Finset.range (2 ^ N), |S a b| := by
          simp_rw [← Finset.mul_sum]
      _ ≤ fouStationaryCov (1 / 2) σ (lam i) 0 * (2 * σ ^ 2 * (t - s)) :=
          mul_le_mul_of_nonneg_left hsum_abs_le hRi0
      _ = 2 * fouStationaryCov (1 / 2) σ (lam i) 0 * σ ^ 2 * (t - s) := by ring
  exact le_of_tendsto htrap (Eventually.of_forall htrap_bd)

/-- **Section 3.2 (`fOU_ActaMS.tex:1083–1085`)**: for `1 / 3 < H ≤ 1 / 2` and `i ≠ j`, there
exists `C ≥ 0`
such that for all `t ≥ 1`, `𝔼[(∫_0^t X̄^i_s ∘ dX̄^j_s)^2] ≤ C t^{4H}`. -/
theorem integral_sq_fouRoughIntegralX_stationary_ge_one_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    ∃ C ≥ 0, ∀ {t : ℝ}, 1 ≤ t →
      ∫ ω, (fouRoughIntegralX
        (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
        0 t i j) ^ 2 ∂P ≤ C * t ^ (4 * H) := by
  obtain ⟨C₀, hC₀, hbd⟩ := integral_sq_fouRoughIntegralX_stationary_le hH3 hH1 hB h𝔹 hlam hΓ σ hij
  refine ⟨2 * C₀, by positivity, fun {t} ht1 ↦ ?_⟩
  have h1 := hbd (s := 0) (t := t) le_rfl (by linarith)
  rw [sub_zero] at h1
  have hpow : t ^ (2 * H) ≤ t ^ (4 * H) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  linarith [mul_le_mul_of_nonneg_left hpow hC₀]

end SecondMomentBounds

/-! ### 3. Proposition 3.10: Pathwise Unit-Interval Growth of Lévy Area -/

section LevyAreaHolderProp

private lemma tsum_ennreal_inv_add_one_sq_le_two_local :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) ≤ ENNReal.ofReal 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  have hle (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_sub_div 1 1 h1.ne' h2.ne']; field_simp [h1.ne', h2.ne']; nlinarith
  have htel : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at h
    convert h using 2; ring
  have hreal : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
    (Finset.sum_le_sum fun k _ ↦ hle k).trans (by
      rw [← Finset.mul_sum, htel]
      exact mul_le_of_le_one_right zero_le_two (sub_le_self _ (by positivity)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measurable_rpow_div_rpow_ennreal_local {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX_unc : Measurable (Function.uncurry X)) {p γ : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    Measurable (fun z : (ℝ × ℝ) × Ω ↦
      ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * γ))) :=
  (((Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp
    ((hX_unc.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (hX_unc.comp (measurable_fst.snd.prodMk measurable_snd))))).div
    ((Real.continuous_rpow_const (mul_nonneg hp hγ)).measurable.comp
      (continuous_abs.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)))).ennreal_ofReal

private lemma lintegral_double_setLIntegral_rpow_le_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_unc : Measurable (Function.uncurry X)) {H p C_p : ℝ} (hp : 0 < p) (hH0 : 0 ≤ H) (k : ℕ)
    (hint : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      Integrable (fun ω ↦ |X t ω - X s ω| ^ p) P)
    (hbd : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C_p * |t - s| ^ (p * H)) :
    ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1),
      ENNReal.ofReal (|X t ω - X s ω| ^ p / |t - s| ^ (p * H))) ∂P ≤ ENNReal.ofReal C_p := by
  let Φ : (ℝ × ℝ) × Ω → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * H))
  have hΦ_m : Measurable Φ := measurable_rpow_div_rpow_ennreal_local hX_unc hp.le hH0
  have hinner_m : Measurable (fun tω : ℝ × Ω ↦
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((tω.1, s), tω.2)) :=
    (hΦ_m.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right'
  have hswap1 : ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
        ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω,
        (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω t ↦ ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω))
      (hinner_m.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  have hswap2 (t : ℝ) : ∫⁻ ω, (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω, Φ ((t, s), ω) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω s ↦ Φ ((t, s), ω))
      (hΦ_m.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hpt {t s : ℝ} (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1))
      (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) : ∫⁻ ω, Φ ((t, s), ω) ∂P ≤ ENNReal.ofReal C_p := by
    by_cases hts : t = s
    · subst hts; simp [Φ, Real.zero_rpow hp.ne']
    · have hdist_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
      have hden_pos : 0 < |t - s| ^ (p * H) := Real.rpow_pos_of_pos hdist_pos _
      have hfact : (fun ω ↦ Φ ((t, s), ω)) = fun ω ↦
          ENNReal.ofReal (|t - s| ^ (p * H))⁻¹ * ENNReal.ofReal (|X t ω - X s ω| ^ p) :=
        funext fun ω ↦ by
          dsimp only [Φ]; rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      have hmx : Measurable (fun ω ↦ ENNReal.ofReal (|X t ω - X s ω| ^ p)) :=
        ((Real.continuous_rpow_const hp.le).measurable.comp
          (continuous_abs.measurable.comp ((hX_meas t).sub (hX_meas s)))).ennreal_ofReal
      rw [hfact, lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ |X t ω - X s ω| ^ p) (hint s hs t ht)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm := mul_le_mul_of_nonneg_left (hbd s hs t ht) (inv_nonneg.mpr hden_pos.le)
      rw [mul_left_comm, inv_mul_cancel₀ hden_pos.ne', mul_one] at hm
      exact hm
  rw [hswap1, setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ hswap2 t]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    setLIntegral_mono' measurableSet_Icc fun s hs ↦ hpt ht hs).trans_eq ?_
  simp [Real.volume_Icc]

/-- **Proposition 3.10 (`[k, k + 1]` form)**: for `1 / 3 < H ≤ 1 / 2` and
`i ≠ j`, there exist `0 < β < 1` (`β = 1 / 3`) and a measurable nonnegative `C_tilde : Ω → ℝ` such
that `P`-almost surely, for every `k : ℕ` and all `s, t ∈ [k, k + 1]`,
`|A_ij t ω - A_ij s ω| ≤ C_tilde ω * ((k : ℝ) + 1) ^ β`. -/
theorem exists_holder_fouRoughIntegralX_fouStepTwo_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
    let A_ij : ℝ → Ω → ℝ := fun r ω ↦
      fouRoughIntegralX (fun u ↦ Xbar u ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) 0 r i j
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C_tilde : Ω → ℝ, Measurable C_tilde ∧ (∀ ω, 0 ≤ C_tilde ω) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        |A_ij t ω - A_ij s ω| ≤ C_tilde ω * ((k : ℝ) + 1) ^ β := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hH0 : 0 < H := by linarith
  intro Xbar A_ij
  obtain ⟨𝕏bar, h𝕏bar⟩ := exists_isGaussianRoughPathLift
    (isGaussianRoughProcess_fouStationaryCont_diagonal hH3 hH1 hB hlam hΓ σ)
  let A_tilde : ℝ → Ω → ℝ := fun r ω ↦ Xbar 0 ω i * (Xbar r ω j - Xbar 0 ω j) + 𝕏bar (0, r) ω i j
  have hAt_meas : ∀ r : ℝ, Measurable (A_tilde r) := fun r ↦ by
    have hXm : ∀ u q, Measurable (fun ω ↦ Xbar u ω q) := fun u q ↦
      (measurable_pi_apply q).comp (measurable_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u)
    have h𝕏m : Measurable (fun ω ↦ 𝕏bar (0, r) ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h𝕏bar.measurable_eval (0, r)))
    exact ((hXm 0 i).mul ((hXm r j).sub (hXm 0 j))).add h𝕏m
  have hAt_cont : ∀ ω : Ω, Continuous (fun r ↦ A_tilde r ω) := fun ω ↦ by
    have hXc : ∀ q, Continuous (fun r ↦ Xbar r ω q) := fun q ↦
      (continuous_apply q).comp (continuous_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ ω)
    have h𝕏c : Continuous (fun r ↦ 𝕏bar (0, r) ω i j) :=
      ((continuous_apply j).comp ((continuous_apply i).comp (h𝕏bar.continuous_eval ω))).comp
        (continuous_const.prodMk continuous_id)
    exact (continuous_const.mul ((hXc j).sub continuous_const)).add h𝕏c
  have hAt_unc : Measurable (Function.uncurry A_tilde) :=
    measurable_uncurry_of_continuous_of_measurable hAt_cont hAt_meas
  have hAt_chen : ∀ (ω : Ω) (s t : ℝ),
      A_tilde t ω - A_tilde s ω = Xbar s ω i * (Xbar t ω j - Xbar s ω j) + 𝕏bar (s, t) ω i j :=
    fun ω s t ↦ by
      have hc := (h𝕏bar.isChen ω).snd_eq (mem_univ 0) (mem_univ s) (mem_univ t)
      have hcij := congrFun (congrFun hc i) j
      simp only [Matrix.add_apply, matrixOuterProd_apply, chordalIncrement_apply, Pi.sub_apply]
        at hcij
      dsimp only [A_tilde]; linarith
  obtain ⟨C₂, hC₂0, hbd₂⟩ :=
    integral_sq_fouRoughIntegralX_stationary_le hH3 hH1 hB h𝔹 hlam hΓ σ hij
  let C₆ : ℝ := (15 * Real.sqrt (2 * C₂)) ^ (6 : ℝ)
  have hae_A := ae_fouRoughIntegralX_fouStepTwo_eq hH3 hH1 hB h𝔹 hlam hΓ σ h𝕏bar
  have hmom6_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b - a ≤ 1 →
      Integrable (fun ω ↦ |A_tilde b ω - A_tilde a ω| ^ (6 : ℝ)) P ∧
      ∫ ω, |A_tilde b ω - A_tilde a ω| ^ (6 : ℝ) ∂P ≤ C₆ * |b - a| ^ ((6 : ℝ) * H) :=
    fun {a b} ha hab hab1 ↦ by
      have hae_sub : (fun ω ↦ A_tilde b ω - A_tilde a ω) =ᵐ[P]
          fun ω ↦ fouRoughIntegralX (fun u ↦ Xbar u ω)
            (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) a b i j := by
        filter_upwards [hae_A] with ω hω
        rw [hAt_chen ω a b]
        have hij_eq := congrFun (congrFun (hω a b ha hab) i) j
        simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply] at hij_eq
        exact hij_eq.symm
      have hchaos : InWienerChaos P 2 (fun ω ↦ A_tilde b ω - A_tilde a ω) :=
        (inWienerChaos_fouRoughIntegralX_stationary hH3 hH1 hB h𝔹 hlam hΓ σ ha hab i j).congr_ae
          hae_sub.symm
      have hsq_eq : ∫ ω, (A_tilde b ω - A_tilde a ω) ^ 2 ∂P =
          ∫ ω, (fouRoughIntegralX (fun u ↦ Xbar u ω)
            (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) a b i j) ^ 2 ∂P :=
        integral_congr_ae (hae_sub.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])
      have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have hpow_le : (b - a) ^ (4 * H) ≤ (b - a) ^ (2 * H) := by
        rcases hba0.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hab1 (by linarith)
      have hsq_le : ∫ ω, (A_tilde b ω - A_tilde a ω) ^ 2 ∂P ≤
          (Real.sqrt (2 * C₂) * |b - a| ^ H) ^ 2 := by
        have h2 := hbd₂ ha hab
        rw [← hsq_eq] at h2
        calc ∫ ω, (A_tilde b ω - A_tilde a ω) ^ 2 ∂P
            ≤ C₂ * (b - a) ^ (4 * H) + C₂ * (b - a) ^ (2 * H) := h2
          _ ≤ C₂ * (b - a) ^ (2 * H) + C₂ * (b - a) ^ (2 * H) := by
              linarith [mul_le_mul_of_nonneg_left hpow_le hC₂0]
          _ = (Real.sqrt (2 * C₂) * |b - a| ^ H) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
                abs_of_nonneg hba0, show H * (2 : ℝ) = 2 * H by ring]; ring
      refine ⟨hchaos.integrable_abs_rpow (by norm_num), ?_⟩
      have hc :=
        integral_abs_rpow_le_of_chaos_sq hchaos (q := 6) (by norm_num) (by positivity) hsq_le
      refine hc.trans_eq ?_
      have h15 : ((2 : ℕ) + (1 : ℝ)) * ((6 : ℝ) - 1) ^ ((2 : ℕ) / (2 : ℝ)) = 15 := by norm_num
      dsimp only [C₆]
      rw [h15, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
        ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (abs_nonneg _), mul_comm H 6]
  have hmom6_Icc : ∀ k : ℕ, ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      Integrable (fun ω ↦ |A_tilde t ω - A_tilde s ω| ^ (6 : ℝ)) P ∧
      ∫ ω, |A_tilde t ω - A_tilde s ω| ^ (6 : ℝ) ∂P ≤ C₆ * |t - s| ^ ((6 : ℝ) * H) :=
    fun k s hs t ht ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rcases le_total s t with hst | hts
      · exact hmom6_le (by linarith [hs.1, hk0]) hst (by linarith [hs.1, ht.2])
      · have h := hmom6_le (by linarith [ht.1, hk0]) hts (by linarith [ht.1, hs.2])
        simpa only [abs_sub_comm (A_tilde t _) (A_tilde s _), abs_sub_comm t s] using h
  let J (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
    ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1),
      ENNReal.ofReal (|A_tilde t ω - A_tilde s ω| ^ (6 : ℝ) / |t - s| ^ ((6 : ℝ) * H))
  have hJ_m (k : ℕ) : Measurable (J k) :=
    ((((measurable_rpow_div_rpow_ennreal_local hAt_unc (by norm_num) hH0.le).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).lintegral_prod_right').comp
      (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  have hJ_int (k : ℕ) : ∫⁻ ω, J k ω ∂P ≤ ENNReal.ofReal C₆ :=
    lintegral_double_setLIntegral_rpow_le_Icc hAt_meas hAt_unc (by norm_num) hH0.le k
      (fun s hs t ht ↦ (hmom6_Icc k s hs t ht).1) (fun s hs t ht ↦ (hmom6_Icc k s hs t ht).2)
  let S (ω : Ω) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * J k ω
  have hS_m : Measurable S := Measurable.tsum fun k ↦ (hJ_m k).const_mul _
  have hS_int : ∫⁻ ω, S ω ∂P < ⊤ := by
    have hsum_eq : ∫⁻ ω, S ω ∂P =
        ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * ∫⁻ ω, J k ω ∂P := by
      dsimp only [S]
      rw [lintegral_tsum (f := fun (k : ℕ) ω ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * J k ω)
        fun k ↦ ((hJ_m k).const_mul _).aemeasurable]
      exact tsum_congr fun k ↦ lintegral_const_mul _ (hJ_m k)
    have hle : ∫⁻ ω, S ω ∂P ≤ (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) *
        ENNReal.ofReal C₆ := by
      rw [hsum_eq, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun k ↦ mul_le_mul_right (hJ_int k) _
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (lt_of_le_of_lt tsum_ennreal_inv_add_one_sq_le_two_local ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
  let K_grr : ℝ := (8 * H / (H - 2 / 6)) * (4 : ℝ) ^ (1 / 6 : ℝ)
  let C_tilde : Ω → ℝ := fun ω ↦ K_grr * (S ω).toReal ^ (1 / 6 : ℝ)
  have hH_gt : 0 < H - 2 / 6 := by linarith
  have hK_nn : 0 ≤ K_grr := by dsimp only [K_grr]; positivity
  refine ⟨1 / 3, by norm_num, by norm_num, C_tilde,
    ((Real.continuous_rpow_const (by norm_num)).measurable.comp hS_m.ennreal_toReal).const_mul _,
    fun ω ↦ mul_nonneg hK_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _), ?_⟩
  filter_upwards [ae_lt_top hS_m hS_int.ne, hae_A] with ω hω hAeq k s hs t ht
  have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have hinv_le : ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * J k ω ≤ ENNReal.ofReal (S ω).toReal := by
    rw [ENNReal.ofReal_toReal hω.ne]
    exact le_tsum (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) * J j ω) k
  have hJ_le : J k ω ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ 2 * (S ω).toReal) := by
    have hmul := mul_le_mul_right hinv_le (ENNReal.ofReal (((k : ℝ) + 1) ^ 2))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hk_pos.le, mul_one_div_cancel hk_pos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hk_pos.le] at hmul
  have hpγ : 2 / H < 6 := (div_lt_iff₀ hH0).mpr (by linarith)
  have hgrr := garsia_rodemich_rumsey_rpow_of_lintegral hH0 hpγ
    (mul_nonneg hk_pos.le ENNReal.toReal_nonneg) (hAt_cont ω).continuousOn hJ_le hs ht
  rw [Real.norm_eq_abs, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (mul_nonneg hk_pos.le ENNReal.toReal_nonneg),
    Real.mul_rpow hk_pos.le ENNReal.toReal_nonneg,
    ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) + 1),
    show (2 : ℕ) * (1 / 6 : ℝ) = 1 / 3 by norm_num] at hgrr
  have hts_le : |t - s| ^ (H - 2 / 6 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _)
    (abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩) hH_gt.le
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg k) hs.1
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
  have hAt_eq (r : ℝ) (hr : 0 ≤ r) : A_ij r ω = A_tilde r ω := by
    have hr_ij := congrFun (congrFun (hAeq 0 r le_rfl hr) i) j
    simpa only [A_ij, A_tilde, Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply] using hr_ij
  rw [hAt_eq t ht0, hAt_eq s hs0]
  calc |A_tilde t ω - A_tilde s ω|
      ≤ (8 * H / (H - 2 / 6)) *
          ((4 : ℝ) ^ (1 / 6 : ℝ) * (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * (S ω).toReal ^ (1 / 6 : ℝ))) *
          |t - s| ^ (H - 2 / 6 : ℝ) := hgrr
    _ ≤ (8 * H / (H - 2 / 6)) *
          ((4 : ℝ) ^ (1 / 6 : ℝ) * (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * (S ω).toReal ^ (1 / 6 : ℝ))) *
          1 := mul_le_mul_of_nonneg_left hts_le (by positivity)
    _ = C_tilde ω * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) := by dsimp only [C_tilde, K_grr]; ring

/-- **Proposition 3.10**: for `1 / 3 < H ≤ 1 / 2` and `i ≠ j`, there exist
`0 < β < 1` (`β = 1 / 3`) and a measurable nonnegative `C_tilde : Ω → ℝ` such that `P`-almost
surely, for every integer `n ≥ 1` and all `s, t ∈ [n - 1, n]`,
`|A_ij t ω - A_ij s ω| ≤ C_tilde ω * (n : ℝ) ^ β`. -/
theorem exists_holder_fouRoughIntegralX_stationary_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
    let A_ij : ℝ → Ω → ℝ := fun r ω ↦
      fouRoughIntegralX (fun u ↦ Xbar u ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) (Xbar 0 ω) (B · ω) (𝔹 · ω)) 0 r i j
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C_tilde : Ω → ℝ, Measurable C_tilde ∧ (∀ ω, 0 ≤ C_tilde ω) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
        ∀ s ∈ Icc ((n : ℝ) - 1) (n : ℝ), ∀ t ∈ Icc ((n : ℝ) - 1) (n : ℝ),
        |A_ij t ω - A_ij s ω| ≤ C_tilde ω * (n : ℝ) ^ β := by
  obtain ⟨β, hβ0, hβ1, C_tilde, hCm, hC0, hae⟩ :=
    exists_holder_fouRoughIntegralX_fouStepTwo_offDiag hH3 hH1 hB h𝔹 hlam hΓ σ hij
  refine ⟨β, hβ0, hβ1, C_tilde, hCm, hC0, ?_⟩
  filter_upwards [hae] with ω hω n hn s hs t ht
  have hk1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; push_cast; ring
  have hk0 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
  have hs' : s ∈ Icc ((n - 1 : ℕ) : ℝ) (((n - 1 : ℕ) : ℝ) + 1) := by
    rw [hk1, hk0]; exact hs
  have ht' : t ∈ Icc ((n - 1 : ℕ) : ℝ) (((n - 1 : ℕ) : ℝ) + 1) := by
    rw [hk1, hk0]; exact ht
  simpa only [hk1] using hω (n - 1) s hs' t ht'

end LevyAreaHolderProp

end Papers.arxiv_1803_11039
