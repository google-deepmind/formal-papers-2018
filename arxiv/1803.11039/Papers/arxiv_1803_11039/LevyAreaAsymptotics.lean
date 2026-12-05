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
public import Papers.arxiv_1803_11039.LevyAreaHolder
public import Papers.arxiv_1803_11039.LevyAreaOnDiagonal

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Long-Time Stratonovich Lévy Area Asymptotics for Multi-Dimensional fOU Processes

This module formalizes the long-time almost-sure Stratonovich Lévy area asymptotics from Section 3.2
of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes
via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`, `fOU_ActaMS.tex:1095–1207`), proved
under
standard Lean axioms for all $1 / 3 < H \le 1 / 2$:

1. **Proposition 3.12**: discrete-time almost-sure convergence
   $n^{-1} A_{ij}(n) \to 0$ for the stationary decoupled fOU process ($i \ne j$), via Wiener chaos
   hypercontractivity, Chebyshev–Markov inequality, $p$-series summability, and Borel–Cantelli.
2. **Continuous-time stationary and zero-initialized diagonal asymptotics**: combining the
   on-diagonal growth estimate (`LevyAreaOnDiagonal`) with Proposition 3.12, Proposition 3.10
   (`LevyAreaHolder`), and the four-term bridge (`LevyAreaOnDiagonal`).
3. **Theorem 3.13**: full matrix asymptotic $t^{-1} A(t) \to 0$
   $P$-almost surely for general symmetric positive-definite drift $\Gamma$ and arbitrary initial
   value $x_0 \in \mathbb{R}^d$ via orthogonal diagonalization and equivariance.

## Source correspondence

* `arXiv:1803.11039v3`, Section 3.2, Proposition 3.12:
  `ae_tendsto_inv_nat_mul_fouRoughIntegralX_stationary_offDiag`.
* `arXiv:1803.11039v3`, Section 3.2 (stationary and `x₀ = 0` diagonal steps of Theorem 3.13):
  `ae_tendsto_inv_smul_fouRoughIntegralX_stationary_diagonal`,
  `ae_tendsto_inv_smul_fouRoughIntegralX_zero_diagonal`.
* `arXiv:1803.11039v3`, Section 3.2, Theorem 3.13:
  `ae_tendsto_inv_smul_fouRoughIntegralX_strat_zero`,
  `ae_tendsto_inv_smul_fouRoughIntegralX_strat`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Proposition 3.12: Discrete-Time Asymptotics -/

section DiscreteAsymptotics

private lemma ae_tendsto_inv_nat_mul_of_chaos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hchaos : ∀ n : ℕ, 1 ≤ n → InWienerChaos P 2 (X n))
    {γ C : ℝ} (hγ1 : γ < 1) (hC0 : 0 ≤ C)
    (hsq : ∀ n : ℕ, 1 ≤ n → ∫ ω, (X n ω) ^ 2 ∂P ≤ C * (n : ℝ) ^ (2 * γ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * X n ω) atTop (𝓝 0) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let p_nat : ℕ := ⌈1 / (1 - γ)⌉₊ + 2
  let p : ℝ := (p_nat : ℝ)
  have hp2 : 2 ≤ p := by dsimp only [p, p_nat]; exact_mod_cast Nat.le_add_left 2 _
  have hp0 : 0 < p := by linarith
  have hpγ : 1 < p * (1 - γ) := by
    have hceil : 1 / (1 - γ) < p :=
      lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [p, p_nat]; push_cast; linarith)
    exact (div_lt_iff₀ h1γ).mp hceil
  let K : ℝ := (3 * (p - 1) * Real.sqrt C) ^ p
  have hK_base : 0 ≤ 3 * (p - 1) * Real.sqrt C :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have hae_rat : ∀ q : {q : ℚ // 0 < q},
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |(n : ℝ)⁻¹ * X n ω| < (q.1 : ℝ) := by
    intro q
    let ε : ℝ := (q.1 : ℝ)
    have hε : 0 < ε := Rat.cast_pos.mpr q.2
    let E : ℕ → Set Ω := fun n ↦ if n = 0 then ∅ else {ω | ε ≤ (n : ℝ)⁻¹ * |X n ω|}
    let g : ℕ → ℝ := fun n ↦ (K / ε ^ p) * ((n : ℝ) ^ (p * (1 - γ)))⁻¹
    have hg_sum : Summable g := (Real.summable_nat_rpow_inv.mpr hpγ).mul_left (K / ε ^ p)
    have hPE_le (n : ℕ) : P (E n) ≤ ENNReal.ofReal (g n) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [E]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hB0 : 0 ≤ Real.sqrt C * (n : ℝ) ^ γ := by positivity
        have hsq_n : ∫ ω, (X n ω) ^ 2 ∂P ≤ (Real.sqrt C * (n : ℝ) ^ γ) ^ 2 := by
          refine (hsq n hn1).trans_eq ?_
          rw [mul_pow, Real.sq_sqrt hC0, ← Real.rpow_natCast ((n : ℝ) ^ γ) 2, Nat.cast_ofNat,
            ← Real.rpow_mul hn_pos.le, mul_comm γ 2]
        have hp_bd := integral_abs_rpow_le_of_chaos_sq (hchaos n hn1) hp2 hB0 hsq_n
        have hK_eq : (((2 : ℕ) + (1 : ℝ)) * (p - 1) ^ ((2 : ℕ) / (2 : ℝ)) *
            (Real.sqrt C * (n : ℝ) ^ γ)) ^ p = K * (n : ℝ) ^ (p * γ) := by
          have h21 : ((2 : ℕ) + (1 : ℝ)) = 3 := by norm_num
          have h22 : ((2 : ℕ) / (2 : ℝ)) = 1 := by norm_num
          rw [h21, h22, Real.rpow_one, ← mul_assoc,
            Real.mul_rpow hK_base (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le, mul_comm γ p]
        rw [hK_eq] at hp_bd
        have hint : Integrable (fun ω ↦ |X n ω| ^ p) P :=
          (hchaos n hn1).integrable_abs_rpow hp0.le
        let c : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) * ε) ^ p)
        have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
        have hsub : E n ⊆ {ω | c ≤ ENNReal.ofReal (|X n ω| ^ p)} := fun ω hω ↦ by
          simp only [E, hn, ↓reduceIte, Set.mem_ofPred_eq] at hω ⊢
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp0.le)
          exact (le_inv_mul_iff₀ hn_pos).mp hω
        have hmarkov := (measure_mono hsub).trans
          (meas_ge_le_lintegral_div hint.aemeasurable.ennreal_ofReal hc0 hc_top)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hmarkov
        refine hmarkov.trans ?_
        have hdiv_le : (∫ ω, |X n ω| ^ p ∂P) / (((n : ℝ) * ε) ^ p) ≤ g n := by
          rw [div_le_iff₀ (by positivity)]
          refine hp_bd.trans_eq ?_
          dsimp only [g]
          rw [Real.mul_rpow hn_pos.le hε.le]
          have hrp : (n : ℝ) ^ (p * γ) = ((n : ℝ) ^ (p * (1 - γ)))⁻¹ * (n : ℝ) ^ p := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
          have hεp : ε ^ p ≠ 0 := (Real.rpow_pos_of_pos hε p).ne'
          rw [hrp]; field_simp [hεp]
        rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < ((n : ℝ) * ε) ^ p)]
        exact ENNReal.ofReal_le_ofReal hdiv_le
    have hsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ∞ :=
      ne_top_of_le_ne_top hg_sum.tsum_ofReal_ne_top (tsum_le_tsum hPE_le)
    have hlim_zero : P (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
    have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hlim_zero
    filter_upwards [hae_not] with ω hω
    have hnot_freq : ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
      simpa only [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] using hω
    filter_upwards [hnot_freq, eventually_ge_atTop (1 : ℕ)] with n hnE hn1
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
    simp only [E, hn0, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnE
    rwa [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω ⟨q, Rat.cast_pos.mp hq0⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN n hn).trans hqδ

/-- Almost-sure convergence `n⁻¹ * A_{ij}(n) → 0` for the stationary diagonal fOU process when
`i ≠ j` and `1 / 3 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_nat_mul_fouRoughIntegralX_stationary_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      0 (n : ℝ) i j) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let A_ij : ℕ → Ω → ℝ := fun n ω ↦ fouRoughIntegralX
    (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
    (fouStepTwo (Matrix.diagonal lam) (σ • 1)
      (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 (n : ℝ) i j
  have hchaos : ∀ n : ℕ, 1 ≤ n → InWienerChaos P 2 (A_ij n) := fun n _ ↦
    inWienerChaos_fouRoughIntegralX_stationary hH3 hH1 hB h𝔹 hlam hΓ σ le_rfl
      (Nat.cast_nonneg n) i j
  rcases hH1.lt_or_eq with hHlt | rfl
  · obtain ⟨C, hC0, hbd⟩ :=
      integral_sq_fouRoughIntegralX_stationary_ge_one_le hH3 hHlt.le hB h𝔹 hlam hΓ σ hij
    refine ae_tendsto_inv_nat_mul_of_chaos hchaos (γ := 2 * H) (by linarith) hC0
      fun n hn ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa only [show 2 * (2 * H) = 4 * H by ring] using hbd hn1
  · let C : ℝ := 2 * fouStationaryCov (1 / 2) σ (lam i) 0 * σ ^ 2
    have hbd_gen : ∀ n : ℕ, 1 ≤ n → ∫ ω, (A_ij n ω) ^ 2 ∂P ≤ C * (n : ℝ) := fun n _ ↦ by
      have h := integral_sq_fouRoughIntegralX_stationary_half_le hB h𝔹 hlam hΓ σ
        (s := 0) (t := (n : ℝ)) le_rfl (Nat.cast_nonneg n) hij
      simpa only [sub_zero] using h
    have hC0 : 0 ≤ C := by
      have h1 := hbd_gen 1 le_rfl
      simp only [Nat.cast_one, mul_one] at h1
      exact (integral_nonneg fun _ ↦ sq_nonneg _).trans h1
    refine ae_tendsto_inv_nat_mul_of_chaos hchaos (γ := 1 / 2) (by norm_num) hC0
      fun n hn ↦ ?_
    simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hbd_gen n hn

end DiscreteAsymptotics

/-! ### 2. Continuous-Time Stationary and Zero-Initialized Diagonal Asymptotics -/

section DiagonalAsymptotics

private lemma ae_tendsto_inv_mul_fouRoughIntegralX_stationary_offDiag {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      0 t i j) atTop (𝓝 0) := by
  let A_ij : ℝ → Ω → ℝ := fun r ω ↦ fouRoughIntegralX
    (fun u ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω)
    (fouStepTwo (Matrix.diagonal lam) (σ • 1)
      (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 r i j
  obtain ⟨β, hβ0, hβ1, C_tilde, _, hC0, hhold⟩ :=
    exists_holder_fouRoughIntegralX_fouStepTwo_offDiag hH3 hH1 hB h𝔹 hlam hΓ σ hij
  have hdisc := ae_tendsto_inv_nat_mul_fouRoughIntegralX_stationary_offDiag hH3 hH1 hB h𝔹 hlam
    hΓ σ hij
  filter_upwards [hhold, hdisc] with ω hω_hold hω_disc
  have hfl_tend : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ ht ↦ Nat.le_floor ht⟩
  have hterm1 : Tendsto (fun t : ℝ ↦ (C_tilde ω * (2 : ℝ) ^ β) * t ^ (β - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (-(1 - β))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)
    simpa only [mul_zero, show -(1 - β) = β - 1 by ring] using
      hpow.const_mul (C_tilde ω * (2 : ℝ) ^ β)
  have hterm2 : Tendsto (fun t : ℝ ↦ |((⌊t⌋₊ : ℝ)⁻¹ * A_ij (⌊t⌋₊ : ℝ) ω)|) atTop (𝓝 0) := by
    have h := hω_disc.abs.comp hfl_tend
    rw [abs_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using hterm1.add hterm2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := by linarith
  let k : ℕ := ⌊t⌋₊
  have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using ht1)
  have hkt : (k : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htk1 : t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hinc : |A_ij t ω - A_ij (k : ℝ) ω| ≤ C_tilde ω * ((k : ℝ) + 1) ^ β :=
    hω_hold k (k : ℝ) ⟨le_rfl, by linarith⟩ t ⟨hkt, htk1⟩
  have hk1_le : ((k : ℝ) + 1) ^ β ≤ (2 : ℝ) ^ β * t ^ β :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hβ0.le).trans_eq
      (Real.mul_rpow zero_le_two ht_pos.le)
  have h1 : t⁻¹ * |A_ij t ω - A_ij (k : ℝ) ω| ≤ (C_tilde ω * (2 : ℝ) ^ β) * t ^ (β - 1) := by
    have hpow : t⁻¹ * t ^ β = t ^ (β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    calc t⁻¹ * |A_ij t ω - A_ij (k : ℝ) ω|
        ≤ t⁻¹ * (C_tilde ω * ((k : ℝ) + 1) ^ β) :=
          mul_le_mul_of_nonneg_left hinc (inv_nonneg.mpr ht_pos.le)
      _ ≤ t⁻¹ * (C_tilde ω * ((2 : ℝ) ^ β * t ^ β)) := by gcongr; exact hC0 ω
      _ = (C_tilde ω * (2 : ℝ) ^ β) * (t⁻¹ * t ^ β) := by ring
      _ = (C_tilde ω * (2 : ℝ) ^ β) * t ^ (β - 1) := by rw [hpow]
  have h2 : ((k : ℝ) / t) * |((k : ℝ)⁻¹ * A_ij (k : ℝ) ω)| ≤
      |((k : ℝ)⁻¹ * A_ij (k : ℝ) ω)| :=
    mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ht_pos).mpr hkt)
  have hsplit : t⁻¹ * A_ij t ω =
      t⁻¹ * (A_ij t ω - A_ij (k : ℝ) ω) + ((k : ℝ) / t) * ((k : ℝ)⁻¹ * A_ij (k : ℝ) ω) := by
    field_simp [ht_pos.ne', (by linarith : (k : ℝ) ≠ 0)]
    ring
  rw [Real.norm_eq_abs]
  calc |t⁻¹ * A_ij t ω|
      ≤ |t⁻¹ * (A_ij t ω - A_ij (k : ℝ) ω)| + |((k : ℝ) / t) * ((k : ℝ)⁻¹ * A_ij (k : ℝ) ω)| :=
        hsplit ▸ abs_add_le _ _
    _ = t⁻¹ * |A_ij t ω - A_ij (k : ℝ) ω| + ((k : ℝ) / t) * |((k : ℝ)⁻¹ * A_ij (k : ℝ) ω)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht_pos.le),
          abs_of_nonneg (div_nonneg (by linarith) ht_pos.le)]
    _ ≤ (C_tilde ω * (2 : ℝ) ^ β) * t ^ (β - 1) + |((k : ℝ)⁻¹ * A_ij (k : ℝ) ω)| :=
        add_le_add h1 h2

/-- Almost-sure convergence `t⁻¹ • A(t) → 0` for the stationary diagonal fOU process when
`1 / 3 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_stationary_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      0 t) atTop (𝓝 0) := by
  have hentry : ∀ i j : Fin d, ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ (t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω))
      0 t) i j) atTop (𝓝 0) := fun i j ↦ by
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      exact ae_tendsto_inv_smul_fouRoughIntegralX_stationary_diag
        (by linarith) hH1 hB h𝔹 hlam hΓ σ i
    · exact ae_tendsto_inv_mul_fouRoughIntegralX_stationary_offDiag
        hH3 hH1 hB h𝔹 hlam hΓ σ hij
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with ω hω
  exact ((continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).tendsto
    (fun _ _ ↦ (0 : ℝ))).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j)

/-- Almost-sure convergence `t⁻¹ • A(t) → 0` for the zero-initialized diagonal fOU process when
`1 / 3 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_zero_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 (B · ω) (𝔹 · ω))
      0 t) atTop (𝓝 0) := by
  have hΓ : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam
  filter_upwards [ae_tendsto_inv_smul_fouRoughIntegralX_stationary_diagonal hH3 hH1 hB h𝔹 hlam
    hΓ σ, ae_tendsto_inv_smul_fouRoughIntegralX_zero_sub_stationary (by linarith) hH1 hB hlam
    hΓ σ 𝔹] with ω hstat hsub
  have hadd := hsub.add hstat
  rw [add_zero] at hadd
  refine hadd.congr fun t ↦ ?_
  rw [← smul_add, sub_add_cancel]

end DiagonalAsymptotics

/-! ### 3. Theorem 3.13: General Symmetric Positive-Definite Drift -/

section TheoremThreeThirteen

/-- Almost-sure convergence `t⁻¹ • ∫_0^t X_s ⊗ ∘ dX_s → 0` for the zero-initialized fOU process
with general symmetric positive-definite drift `Γ` and `1 / 3 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_strat_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
      (fouStepTwo Γ (σ • 1) 0 (B · ω) (𝔹 · ω))
      0 t) atTop (𝓝 0) := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  let 𝔹' : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ := fun pq ω ↦ U * 𝔹 pq ω * Uᵀ
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  have hProc : IsGaussianRoughProcess d H B P :=
    isGaussianRoughProcess_of_isMultiDimTwoSidedFBM hH3 hH1 hB
  have h𝔹' : IsGaussianRoughPathLift d H B' 𝔹' P :=
    h𝔹.mulVec_orthogonal hProc hU (R := fun uv : ℝ × ℝ ↦ twoSidedFBMCov H uv.1 uv.2)
      fun s t i j ↦ hB.cov_eval s t i j
  have hconj_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Uᵀ * A * U) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun q _ ↦ (continuous_finsetSum _ fun p _ ↦
        continuous_const.mul ((continuous_apply q).comp (continuous_apply p))).mul continuous_const
  filter_upwards [ae_tendsto_inv_smul_fouRoughIntegralX_zero_diagonal hH3 hH1 hB' h𝔹' hlam σ]
    with ω hω
  have hrot := (hconj_cont.tendsto 0).comp hω
  rw [Matrix.mul_zero, Matrix.zero_mul] at hrot
  refine hrot.congr fun t ↦ ?_
  have hpe (Γ' : Matrix (Fin d) (Fin d) ℝ) (z₀ : Fin d → ℝ) (W : ℝ → Ω → Fin d → ℝ) :
      (fun r ↦ fouProcess Γ' (σ • 1) z₀ (fun u _ ↦ W u ω) r ()) =
        fun r ↦ fouProcess Γ' (σ • 1) z₀ W r ω :=
    funext fun r ↦ by simp only [fouProcess_apply]
  have hort := fouRoughIntegralX_fouStepTwo_orthogonal Γ σ 0 (hB.continuous_paths ω) (𝔹 · ω) hU
    0 t
  rw [hdiag, Matrix.mulVec_zero, hpe Γ 0 B, hpe (Matrix.diagonal lam) 0 B'] at hort
  dsimp only [Function.comp_def]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  change t⁻¹ • (Uᵀ * fouRoughIntegralX (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B' r ω)
    (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 (B' · ω) (𝔹' · ω)) 0 t * U) = _
  rw [hort, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt,
    Matrix.one_mul, Matrix.mul_assoc, hUt, Matrix.mul_one]

/-- Almost-sure convergence `t⁻¹ • ∫_0^t X_s ⊗ ∘ dX_s → 0` for the fOU process with general
symmetric positive-definite drift `Γ`, arbitrary initial state `x₀ : Fin d → ℝ`, and
`1 / 3 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_strat {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.PosDef) (σ : ℝ) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (𝔹 · ω))
      0 t) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_inv_smul_fouRoughIntegralX_strat_zero hH3 hH1 hB h𝔹 hΓ σ,
    ae_tendsto_inv_smul_fouRoughIntegralX_sub_zero (by linarith) hH1 hB hΓ σ x₀ 𝔹]
    with ω hzero hsub
  have hadd := hsub.add hzero
  rw [add_zero] at hadd
  refine hadd.congr fun t ↦ ?_
  rw [← smul_add, sub_add_cancel]

end TheoremThreeThirteen

end Papers.arxiv_1803_11039
