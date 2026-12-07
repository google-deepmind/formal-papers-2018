module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.FrequencyExamples

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Montel's Theorem and Completeness of $\mathcal{D}_\infty^{ext}(\lambda)$ and
$\mathcal{D}_\infty(\lambda)$

Formalization of Theorem 4.10 (`main.tex:708–719`) and Theorem 5.1 (`main.tex:731–753`) of Ingo
Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v2`).

## Main declarations

- `montel_theorem`
- `completeSpace_dInftyExt_of_bohrExponent_lt_top`
- `completeSpace_dInfty_of_linearIndependent`,
  `completeSpace_dInfty_of_abscissaConv_le_abscissaBoundedExt`,
  `completeSpace_dInfty_of_abscissaBoundedExt_eq_abscissaConv`,
  `completeSpace_dInfty_of_hasBohrProperty`, `completeSpace_dInfty_of_bohrExponent_eq_zero`,
  `completeSpace_dInfty_of_satisfiesBohrCondition`,
  `completeSpace_dInfty_of_satisfiesLandauCondition`
- `completeSpace_dInfty_lamLog_and_bohrExponent_ne_zero`,
  `completeSpace_dInfty_lamLCNotBC_and_not_bohrCondition`,
  `completeSpace_dInfty_lamFinNotLC_and_not_landauCondition`,
  `not_linearIndependent_lamLog_and_completeSpace_dInfty`,
  `exists_completeSpace_dInfty_bohrExponent_eq_top`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 4.4 (Theorem 4.10, lines 706–719) and Section 5
  (Theorem 5.1, lines 723–753).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

private lemma abscissaConv_eq (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    abscissaConv lam a =
      sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧ ConvergesOnRightHalfPlane lam a σ} := rfl

private lemma abscissaBoundedExt_eq (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    abscissaBoundedExt lam a =
      sInf {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
        ∃ f : ℂ → ℂ, HasBoundedHolomorphicExtOn lam a σ f} := rfl

private lemma extFun_sub {lam : ℕ → ℝ} (D₁ D₂ : DInftyExt lam) {s : ℂ}
    (hs : s ∈ rightHalfPlane) :
    (D₁ - D₂).extFun s = D₁.extFun s - D₂.extFun s := by
  have hsub : D₁ - D₂ = D₁ + (-1 : ℂ) • D₂ := by
    rw [sub_eq_add_neg, neg_one_smul]
  rw [hsub, DInftyExt.extFun_add D₁ ((-1 : ℂ) • D₂) hs, Pi.add_apply,
    DInftyExt.extFun_smul (-1 : ℂ) D₂ hs]
  ring

/-! ### Montel's theorem (`main.tex:708–719`) -/

/-- **Theorem 4.10 (`main.tex:708–719`)**:
Let $\lambda$ be a frequency satisfying $(LC)$, $L(\lambda) = 0$, or $\mathbb{Q}$-linear
independence, and let $(D_j) \subset \mathcal{D}_\infty(\lambda)$ be a bounded sequence with
coefficients $(a_n^j)$. Then there exists a subsequence $(j_k)$ and
$D \in \mathcal{D}_\infty(\lambda)$ with $a_n = \lim_{k \to \infty} a_n^{j_k}$ such that
$(D_{j_k})$ converges uniformly to $D$ on $[\mathrm{Re} > \varepsilon]$ for every
$\varepsilon > 0$. -/
theorem montel_theorem {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hcond : SatisfiesLandauCondition lam ∨ bohrExponent lam = 0 ∨ LinearIndependent ℚ lam)
    (D : ℕ → DInfty lam) (hbdd : ∃ C₁ : ℝ, ∀ j : ℕ, DInfty.norm hlam (D j) ≤ C₁) :
    ∃ (φ : ℕ → ℕ) (D_lim : DInfty lam),
      StrictMono φ ∧
      (∀ n : ℕ, Tendsto (fun k : ℕ ↦ (D (φ k)).1 n) atTop (𝓝 (D_lim.1 n))) ∧
      (∀ ε : ℝ, 0 < ε → TendstoUniformlyOn
        (fun k s ↦ ((D (φ k)).toDInftyExt hlam).extFun s)
        ((D_lim.toDInftyExt hlam).extFun) atTop (shiftedRightHalfPlane ε)) := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C₁ : ℝ := max C₀ 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right C₀ 0
  have hC₁ : ∀ j : ℕ, DInfty.norm hlam (D j) ≤ C₁ := fun j ↦ (hC₀ j).trans (le_max_left C₀ 0)
  have hcoeff_le : ∀ j n : ℕ, ‖(D j).1 n‖ ≤ C₁ := fun j n ↦
    (norm_coeff_le_norm hlam ((D j).toDInftyExt hlam) n).trans
      ((DInfty.norm_def hlam (D j)).symm.le.trans (hC₁ j))
  let seqBall : ℕ → (ℕ → Metric.closedBall (0 : ℂ) C₁) := fun j n ↦
    ⟨(D j).1 n, by simpa [Metric.mem_closedBall, dist_zero_right] using hcoeff_le j n⟩
  have hcomp : IsCompact (Set.univ : Set (ℕ → Metric.closedBall (0 : ℂ) C₁)) :=
    isCompact_univ
  obtain ⟨a_ball, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact fun j ↦ Set.mem_univ (seqBall j)
  let a : ℕ → ℂ := fun n ↦ (a_ball n).1
  have hlim_a : ∀ n : ℕ, Tendsto (fun k : ℕ ↦ (D (φ k)).1 n) atTop (𝓝 (a n)) := fun n ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply n).tendsto a_ball |>.comp
      hφ_tendsto)
  have hps_unif_growth : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ k N : ℕ,
      verticalLineSupNorm lam (D (φ k)).1 N ≤ K * Real.exp (δ * lam N) := by
    intro δ hδ
    rcases hcond with hlc | hL0 | hli
    · obtain ⟨C_δ, hCδ_pos, hlandau⟩ := norm_partialSumOp_le_exp_of_landau hlam hlc hδ
      refine ⟨C_δ * C₁ + 1, by positivity, fun k N ↦ ?_⟩
      calc verticalLineSupNorm lam (D (φ k)).1 N
          ≤ (partialSumOp hlam N ((D (φ k)).toDInftyExt hlam)).norm :=
            verticalLineSupNorm_le_partialSumOp_norm hlam ((D (φ k)).toDInftyExt hlam) N
        _ ≤ C_δ * Real.exp (δ * lam N) * ((D (φ k)).toDInftyExt hlam).norm :=
            hlandau ((D (φ k)).toDInftyExt hlam) N
        _ = C_δ * Real.exp (δ * lam N) * DInfty.norm hlam (D (φ k)) := by
            rw [DInfty.norm_def]
        _ ≤ C_δ * Real.exp (δ * lam N) * C₁ :=
            mul_le_mul_of_nonneg_left (hC₁ (φ k)) (by positivity)
        _ ≤ (C_δ * C₁ + 1) * Real.exp (δ * lam N) := by
            have : 0 ≤ Real.exp (δ * lam N) := (Real.exp_pos _).le
            nlinarith
    · have hsum_δ : Summable (fun n : ℕ ↦ Real.exp (-δ * lam n)) :=
        summable_exp_neg_mul_of_bohrExponent_lt hlam (by rw [hL0]; exact EReal.coe_pos.mpr hδ)
      refine ⟨C₁ * (∑' n : ℕ, Real.exp (-δ * lam n)) + 1, by positivity, fun k N ↦ ?_⟩
      rw [verticalLineSupNorm_def]
      refine ciSup_le fun t ↦ ?_
      calc ‖partialSum lam (D (φ k)).1 N ((t : ℂ) * Complex.I)‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖(D (φ k)).1 n‖ := by
            rw [partialSum_def]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
            rw [← dirichletTerm_def, norm_dirichletTerm]
            simp
        _ ≤ ∑ n ∈ Finset.range (N + 1),
              C₁ * (Real.exp (δ * lam N) * Real.exp (-δ * lam n)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hle_lam : lam n ≤ lam N :=
              hlam.strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            have hexp1 : 1 ≤ Real.exp (δ * lam N) * Real.exp (-δ * lam n) := by
              rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
            calc ‖(D (φ k)).1 n‖ ≤ C₁ * 1 := by rw [mul_one]; exact hcoeff_le (φ k) n
              _ ≤ C₁ * (Real.exp (δ * lam N) * Real.exp (-δ * lam n)) :=
                  mul_le_mul_of_nonneg_left hexp1 hC₁_nonneg
        _ = C₁ * Real.exp (δ * lam N) * ∑ n ∈ Finset.range (N + 1), Real.exp (-δ * lam n) := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
        _ ≤ C₁ * Real.exp (δ * lam N) * ∑' n : ℕ, Real.exp (-δ * lam n) :=
            mul_le_mul_of_nonneg_left
              (hsum_δ.sum_le_tsum _ (fun _ _ ↦ Real.exp_nonneg _)) (by positivity)
        _ ≤ (C₁ * (∑' n : ℕ, Real.exp (-δ * lam n)) + 1) * Real.exp (δ * lam N) := by
            have := (Real.exp_pos (δ * lam N)).le; nlinarith
    · refine ⟨C₁ + 1, by positivity, fun k N ↦ ?_⟩
      have hsum_k := summable_norm_of_linearIndependent hlam hli ((D (φ k)).toDInftyExt hlam)
      have htsum_k := tsum_norm_eq_norm_of_linearIndependent hlam hli ((D (φ k)).toDInftyExt hlam)
      rw [verticalLineSupNorm_eq_sum_abs_of_linearIndependent hli (D (φ k)).1 N]
      calc ∑ n ∈ Finset.range (N + 1), ‖(D (φ k)).1 n‖
          ≤ ∑' n : ℕ, ‖((D (φ k)).toDInftyExt hlam).1 n‖ :=
            hsum_k.1.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
        _ = ((D (φ k)).toDInftyExt hlam).norm := htsum_k
        _ = DInfty.norm hlam (D (φ k)) := (DInfty.norm_def hlam (D (φ k))).symm
        _ ≤ C₁ * 1 := by rw [mul_one]; exact hC₁ (φ k)
        _ ≤ (C₁ + 1) * Real.exp (δ * lam N) :=
            mul_le_mul (by linarith) (Real.one_le_exp (mul_nonneg hδ.le (hlam.nonneg N)))
              zero_le_one (by positivity)
  have hDelta : bohrCahenSeqExponent lam (fun k ↦ (D (φ k)).1) ≤ 0 := by
    rw [bohrCahenSeqExponent_def]
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    induction r using EReal.rec with
    | bot => exact absurd hr (by simp)
    | top => exact le_top
    | coe r₀ =>
    have hr0 : 0 < r₀ := EReal.coe_pos.mp hr
    obtain ⟨K, hK_pos, hK_bound⟩ := hps_unif_growth (r₀ / 2) (half_pos hr0)
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop
      (max 1 (Real.log (max K 1) / (r₀ / 2) + 1))
    refine limsup_le_of_le (hf := ⟨⊥, fun _ _ ↦ bot_le⟩) ?_
    filter_upwards [eventually_ge_atTop (N₁, (0 : ℕ))] with p hp
    have hlam_ge : max 1 (Real.log (max K 1) / (r₀ / 2) + 1) ≤ lam p.1 := hN₁ p.1 hp.1
    have hlam_pos : 0 < lam p.1 := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam_ge)
    rw [bohrCahenSeqTerm_def]
    split_ifs with hguard
    · exact bot_le
    · push Not at hguard
      have hv_pos : 0 < verticalLineSupNorm lam (D (φ p.2)).1 p.1 :=
        lt_of_le_of_ne (verticalLineSupNorm_nonneg _ _ _) (Ne.symm hguard.2)
      rw [EReal.coe_le_coe_iff, div_le_iff₀ hlam_pos]
      have hlog1 := Real.log_le_log hv_pos (hK_bound p.2 p.1)
      rw [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
      have hlogK : Real.log K ≤ (r₀ / 2) * lam p.1 := by
        have h1 : Real.log (max K 1) / (r₀ / 2) ≤ lam p.1 := by
          linarith [(le_max_right _ _).trans hlam_ge]
        exact (Real.log_le_log hK_pos (le_max_left K 1)).trans
          (((div_le_iff₀ (half_pos hr0)).mp h1).trans_eq (mul_comm _ _))
      linarith
  have hunif_all : ∀ ε : ℝ, 0 < ε →
      UniformlyConvergesOnRightHalfPlane lam a ε ∧
        TendstoUniformlyOn (fun k s ↦ seriesSum lam (D (φ k)).1 s)
          (seriesSum lam a) atTop (shiftedRightHalfPlane ε) := by
    intro ε hε
    have hbc := bohrCahen_uniform_conv hlam (fun k ↦ (D (φ k)).1) a hlim_a
      (hDelta.trans_lt (EReal.coe_pos.mpr hε))
    exact ⟨hbc.2.1, hbc.2.2⟩
  have hconv_rhp : ConvergesOnRightHalfPlane lam a 0 := by
    intro s hs
    rw [mem_shiftedRightHalfPlane] at hs
    have hσ : 0 < s.re / 2 := half_pos hs
    obtain ⟨g, hg⟩ := (hunif_all (s.re / 2) hσ).1
    exact ⟨g s, hg.tendsto_at (mem_shiftedRightHalfPlane.mpr (by linarith))⟩
  have hbdd_rhp : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ shiftedRightHalfPlane 0, ‖seriesSum lam a s‖ ≤ M := by
    refine ⟨C₁, hC₁_nonneg, fun s hs ↦ ?_⟩
    rw [mem_shiftedRightHalfPlane] at hs
    have hσ : 0 < s.re / 2 := half_pos hs
    have ht : Tendsto (fun k ↦ seriesSum lam (D (φ k)).1 s) atTop
        (𝓝 (seriesSum lam a s)) :=
      (hunif_all (s.re / 2) hσ).2.tendsto_at (mem_shiftedRightHalfPlane.mpr (by linarith))
    refine le_of_tendsto ht.norm (Filter.Eventually.of_forall fun k ↦ ?_)
    have hs_rhp : s ∈ rightHalfPlane := mem_rightHalfPlane.mpr hs
    rw [← DInfty.toDInftyExt_eqOn_seriesSum hlam (D (φ k)) hs_rhp]
    exact (((D (φ k)).toDInftyExt hlam).norm_extFun_apply_le hs_rhp).trans
      ((DInfty.norm_def hlam (D (φ k))).symm.le.trans (hC₁ (φ k)))
  let D_lim : DInfty lam := ⟨a, hconv_rhp, hbdd_rhp⟩
  refine ⟨φ, D_lim, hφ_mono, hlim_a, fun ε hε ↦ ?_⟩
  have hu := (hunif_all ε hε).2
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro δ hδ
  filter_upwards [hu δ hδ] with k hk s hs
  have hs0 : s ∈ rightHalfPlane :=
    mem_rightHalfPlane.mpr (lt_trans hε (mem_shiftedRightHalfPlane.mp hs))
  rw [DInfty.toDInftyExt_eqOn_seriesSum hlam (D (φ k)) hs0,
    DInfty.toDInftyExt_eqOn_seriesSum hlam D_lim hs0]
  exact hk s hs

/-! ### Completeness of $\mathcal{D}_\infty^{ext}(\lambda)$ and $\mathcal{D}_\infty(\lambda)$
(`main.tex:731–753`) -/

/-- **Theorem 5.1, Part 1 (`main.tex:732`)**:
If $L(\lambda) < \infty$, then $\mathcal{D}_\infty^{ext}(\lambda)$ is a Banach space. -/
theorem completeSpace_dInftyExt_of_bohrExponent_lt_top {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL_fin : bohrExponent lam < ⊤) :
    let := normedAddCommGroupDInftyExt hlam
    CompleteSpace (DInftyExt lam) := by
  let := normedAddCommGroupDInftyExt hlam
  refine Metric.complete_of_cauchySeq_tendsto fun D hD_cauchy ↦ ?_
  have hD_bdd : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ j : ℕ, (D j).norm ≤ C₁ := by
    obtain ⟨M, hM⟩ := hD_cauchy.isBounded_range.subset_closedBall 0
    refine ⟨max M 1, by positivity, fun j ↦ ?_⟩
    have h1 : dist (D j) 0 ≤ M := by
      simpa [Metric.mem_closedBall] using hM (Set.mem_range_self j)
    rw [dist_zero_right, DInftyExt.norm_eq] at h1
    exact h1.trans (le_max_left M 1)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hD_bdd
  have hcoeff_cauchy : ∀ n : ℕ, CauchySeq (fun j : ℕ ↦ (D j).1 n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hD_cauchy ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hD_cauchy ε hε
    refine ⟨J, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : (D j).1 n - (D k).1 n = (D j - D k).1 n := rfl
    rw [hsub]
    exact (norm_coeff_le_norm hlam (D j - D k) n).trans_lt
      (by simpa [dist_eq_norm, DInftyExt.norm_eq] using hJ j hj k hk)
  let a : ℕ → ℂ := fun n ↦ limUnder atTop (fun j : ℕ ↦ (D j).1 n)
  have hlim_a : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ (D j).1 n) atTop (𝓝 (a n)) := fun n ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcoeff_cauchy n))
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ C₁ := fun n ↦
    le_of_tendsto (hlim_a n).norm
      (Filter.Eventually.of_forall fun j ↦ (norm_coeff_le_norm hlam (D j) n).trans (hC₁ j))
  have hf_cauchy : ∀ s ∈ rightHalfPlane, CauchySeq (fun j : ℕ ↦ (D j).extFun s) := by
    intro s hs
    rw [Metric.cauchySeq_iff] at hD_cauchy ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hD_cauchy ε hε
    refine ⟨J, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm, ← extFun_sub (D j) (D k) hs]
    exact ((D j - D k).norm_extFun_apply_le hs).trans_lt
      (by simpa [dist_eq_norm, DInftyExt.norm_eq] using hJ j hj k hk)
  let f : ℂ → ℂ := fun s ↦ limUnder atTop (fun j : ℕ ↦ (D j).extFun s)
  have hlim_f : ∀ s ∈ rightHalfPlane,
      Tendsto (fun j : ℕ ↦ (D j).extFun s) atTop (𝓝 (f s)) := fun s hs ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hf_cauchy s hs))
  have hf_unif : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ s ∈ rightHalfPlane,
      ‖(D j).extFun s - f s‖ ≤ ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.mp hD_cauchy ε hε
    refine ⟨J, fun j hj s hs ↦ ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (hlim_f s hs)).norm)
      (Filter.eventually_atTop.mpr ⟨J, fun k hk ↦ ?_⟩)
    rw [← extFun_sub (D j) (D k) hs]
    exact ((D j - D k).norm_extFun_apply_le hs).trans
      (by simpa [dist_eq_norm, DInftyExt.norm_eq] using (hJ j hj k hk).le)
  have hf_tendsto_unif :
      TendstoUniformlyOn (fun j s ↦ (D j).extFun s) f atTop rightHalfPlane := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := hf_unif (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨J, fun j hj s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (hJ j hj s hs).trans_lt (half_lt_self hε)
  have hf_diff : DifferentiableOn ℂ f rightHalfPlane :=
    hf_tendsto_unif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun j ↦ (D j).isBoundedHolomorphicOn_extFun.1)
      isOpen_rightHalfPlane
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ rightHalfPlane, ‖f s‖ ≤ M := by
    refine ⟨C₁, hC₁_pos.le, fun s hs ↦ ?_⟩
    exact le_of_tendsto (hlim_f s hs).norm
      (Filter.Eventually.of_forall fun j ↦ ((D j).norm_extFun_apply_le hs).trans (hC₁ j))
  have hf_bh : IsBoundedHolomorphicOn rightHalfPlane f := ⟨hf_diff, hf_bdd⟩
  obtain ⟨r_fin, hr_gt, _⟩ := EReal.exists_between_coe_real hL_fin
  let σ₀ : ℝ := max r_fin 1
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_lt_σ₀ : bohrExponent lam < (σ₀ : EReal) :=
    hr_gt.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have hsum_exp : Summable (fun n : ℕ ↦ Real.exp (-σ₀ * lam n)) :=
    summable_exp_neg_mul_of_bohrExponent_lt hlam hL_lt_σ₀
  have hsum_a : ∀ s ∈ shiftedRightHalfPlane σ₀,
      Tendsto (fun N ↦ partialSum lam a N s) atTop (𝓝 (f s)) := by
    intro s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [mem_shiftedRightHalfPlane] at hs
    have hs_rhp : s ∈ rightHalfPlane := mem_rightHalfPlane.mpr (lt_trans hσ₀_pos hs)
    have hsum_s : Summable (fun n : ℕ ↦ Real.exp (-lam n * s.re)) :=
      hsum_exp.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun n ↦
        Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg n])
    let S_sum : ℝ := ∑' m : ℕ, Real.exp (-lam m * s.re) + 1
    have hS_pos : 0 < S_sum := by
      have : 0 ≤ ∑' m : ℕ, Real.exp (-lam m * s.re) := tsum_nonneg fun _ ↦ Real.exp_nonneg _
      linarith
    obtain ⟨J₁, hJ₁⟩ := hf_unif (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (hsum_s.hasSum.tendsto_sum_nat) (ε / (8 * C₁)) (by positivity)
    have hcoeff_J : ∃ J ≥ J₁, ∀ n ∈ Finset.range N₀,
        ‖a n - (D J).1 n‖ * S_sum ≤ ε / 4 := by
      have hfin : ∀ n ∈ Finset.range N₀, ∃ Jn : ℕ, ∀ j ≥ Jn,
          ‖a n - (D j).1 n‖ * S_sum ≤ ε / 4 := by
        intro n _
        have ht : Tendsto (fun j ↦ ‖a n - (D j).1 n‖ * S_sum) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_const_nhds (x := a n)).sub (hlim_a n)).norm.mul_const
            S_sum
        obtain ⟨Jn, hJn⟩ := Metric.tendsto_atTop.mp ht (ε / 4) (by positivity)
        refine ⟨Jn, fun j hj ↦ ?_⟩
        have hdist := (hJn j hj).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) hS_pos.le)] at hdist
        exact hdist
      choose Jn hJn using hfin
      refine ⟨max J₁
          ((Finset.range N₀).sup fun n ↦ if hn : n ∈ Finset.range N₀ then Jn n hn else 0),
        le_max_left _ _, fun n hn ↦ hJn n hn _ ((Finset.le_sup (f := fun n ↦
          if hn : n ∈ Finset.range N₀ then Jn n hn else 0) hn).trans' (by simp [hn]) |>.trans
            (le_max_right _ _))⟩
    obtain ⟨J, hJJ₁, hJ_coeff⟩ := hcoeff_J
    obtain ⟨⟨_, _, _, _⟩, σ_J, _, hsum_J⟩ := (D J).hasBoundedHolomorphicExtOn_extFun
    have hDJ_conv : Tendsto (fun N ↦ partialSum lam (D J).1 N s) atTop (𝓝 ((D J).extFun s)) := by
      let b_shift : ℕ → ℂ := fun n ↦ (D J).1 n * Complex.exp (-(lam n : ℂ) * (σ₀ : ℂ))
      have hb_sum : Summable (fun n ↦ ‖b_shift n‖) :=
        (hsum_exp.mul_left C₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          dsimp [b_shift]
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(lam n : ℂ) * (σ₀ : ℂ)).re = -σ₀ * lam n := by simp [mul_comm]
          rw [hre]
          exact mul_le_mul_of_nonneg_right
            ((norm_coeff_le_norm hlam (D J) n).trans (hC₁ J)) (Real.exp_nonneg _)
      have hb_in : InDInfty lam b_shift := inDInfty_of_summable_norm hlam hb_sum
      let D_shift : DInfty lam := ⟨b_shift, hb_in⟩
      let f_shift : ℂ → ℂ := fun w ↦ (D_shift.toDInftyExt hlam).extFun (w - (σ₀ : ℂ))
      have hconv_all_s0 : ∀ w ∈ shiftedRightHalfPlane σ₀,
          Tendsto (fun N ↦ partialSum lam (D J).1 N w) atTop (𝓝 (f_shift w)) := by
        intro w hw
        have hw_rhp : w - (σ₀ : ℂ) ∈ rightHalfPlane := by
          rw [mem_rightHalfPlane, sub_re, ofReal_re]
          linarith [mem_shiftedRightHalfPlane.mp hw]
        have h_ps_eq : ∀ N, partialSum lam (D J).1 N w =
            partialSum lam b_shift N (w - (σ₀ : ℂ)) := fun N ↦ by
          simp only [partialSum_def, b_shift]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
        simp_rw [h_ps_eq]
        have heq_f : f_shift w = seriesSum lam b_shift (w - (σ₀ : ℂ)) := by
          dsimp [f_shift]
          exact DInfty.toDInftyExt_eqOn_seriesSum hlam D_shift hw_rhp
        rw [heq_f]
        exact (hb_in.1 (w - (σ₀ : ℂ)) hw_rhp).tendsto_partialSum
      have hdiff_s0 : DifferentiableOn ℂ f_shift (shiftedRightHalfPlane σ₀) :=
        (D_shift.toDInftyExt hlam).isBoundedHolomorphicOn_extFun.1.comp
          (differentiableOn_id.sub (differentiableOn_const _))
          fun w hw ↦ by
            rw [mem_rightHalfPlane, sub_re, ofReal_re]
            linarith [mem_shiftedRightHalfPlane.mp hw]
      have heq_sub : EqOn (D J).extFun f_shift (shiftedRightHalfPlane (max σ₀ σ_J)) := by
        intro w hw
        rw [mem_shiftedRightHalfPlane] at hw
        exact tendsto_nhds_unique
          (hsum_J w (mem_shiftedRightHalfPlane.mpr (lt_of_le_of_lt (le_max_right _ _) hw)))
          (hconv_all_s0 w (mem_shiftedRightHalfPlane.mpr (lt_of_le_of_lt (le_max_left _ _) hw)))
      obtain ⟨w₀, hw₀⟩ : (shiftedRightHalfPlane (max σ₀ σ_J)).Nonempty :=
        ⟨((max σ₀ σ_J + 1 : ℝ) : ℂ), mem_shiftedRightHalfPlane.mpr (by simp)⟩
      have hfreq : ∃ᶠ w in 𝓝[≠] w₀, (D J).extFun w = f_shift w :=
        (Filter.Eventually.frequently
          (nhdsWithin_le_nhds ((isOpen_shiftedRightHalfPlane _).mem_nhds hw₀))).mono
          fun w hw ↦ heq_sub hw
      have h_eq_s : (D J).extFun s = f_shift s :=
        (((D J).isBoundedHolomorphicOn_extFun.1.mono fun w hw ↦
          mem_rightHalfPlane.mpr (lt_trans hσ₀_pos (mem_shiftedRightHalfPlane.mp hw))).analyticOnNhd
            (isOpen_shiftedRightHalfPlane σ₀)).eqOn_of_preconnected_of_frequently_eq
          (hdiff_s0.analyticOnNhd (isOpen_shiftedRightHalfPlane σ₀))
          (isPreconnected_shiftedRightHalfPlane σ₀)
          (mem_shiftedRightHalfPlane.mpr
            (lt_of_le_of_lt (le_max_left _ _) (mem_shiftedRightHalfPlane.mp hw₀)))
          hfreq (mem_shiftedRightHalfPlane.mpr hs)
      rw [h_eq_s]
      exact hconv_all_s0 s (mem_shiftedRightHalfPlane.mpr hs)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hDJ_conv (ε / 4) (by positivity)
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    have h_diff_ps : ‖partialSum lam a N s - partialSum lam (D J).1 N s‖ ≤ ε / 2 := by
      have hsum_sub : partialSum lam a N s - partialSum lam (D J).1 N s =
          (∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
            (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)) +
          (∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
            (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)) := by
        rw [partialSum_def, partialSum_def, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun n ↦ n < N₀)]
        simp [sub_mul]
      have hhead : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
          (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖ ≤ ε / 4 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
              ‖(a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖
            ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
                ‖a n - (D J).1 n‖ * Real.exp (-lam n * s.re) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [norm_mul, Complex.norm_exp]; simp
          _ ≤ ∑ n ∈ Finset.range N₀, ‖a n - (D J).1 n‖ * Real.exp (-lam n * s.re) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
                (fun _ _ _ ↦ by positivity)
          _ ≤ ∑ n ∈ Finset.range N₀, (ε / (4 * S_sum)) * Real.exp (-lam n * s.re) := by
              refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              exact (le_div_iff₀ (by positivity)).mpr (by linarith [hJ_coeff n hn])
          _ = (ε / (4 * S_sum)) * ∑ n ∈ Finset.range N₀, Real.exp (-lam n * s.re) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (ε / (4 * S_sum)) * S_sum :=
              mul_le_mul_of_nonneg_left
                ((hsum_s.sum_le_tsum _ (fun _ _ ↦ Real.exp_nonneg _)).trans (by
                  dsimp [S_sum]; linarith))
                (by positivity)
          _ = ε / 4 := by
              rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero four_ne_zero hS_pos.ne')]
              ring
      have htail : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
          (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖ ≤ ε / 4 := by
        refine (norm_sum_le _ _).trans ?_
        have htail_sum : (∑' m : ℕ, Real.exp (-lam m * s.re)) -
            ∑ m ∈ Finset.range N₀, Real.exp (-lam m * s.re) < ε / (8 * C₁) := by
          have h1 := hN₀ N₀ le_rfl
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg
            (sub_nonneg.mpr (hsum_s.sum_le_tsum _ (fun _ _ ↦ Real.exp_nonneg _)))] at h1
          exact h1
        have hsub_eq : ∑' k : ℕ, Real.exp (-lam (k + N₀) * s.re) =
            (∑' m : ℕ, Real.exp (-lam m * s.re)) -
              ∑ m ∈ Finset.range N₀, Real.exp (-lam m * s.re) :=
          eq_sub_of_add_eq' (hsum_s.sum_add_tsum_nat_add N₀)
        calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
              ‖(a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖
            ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
                (2 * C₁) * Real.exp (-lam n * s.re) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [norm_mul, Complex.norm_exp,
                show (-(lam n : ℂ) * s).re = -lam n * s.re by simp]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              calc ‖a n - (D J).1 n‖ ≤ ‖a n‖ + ‖(D J).1 n‖ := norm_sub_le _ _
                _ ≤ C₁ + C₁ :=
                    add_le_add (ha_le n) ((norm_coeff_le_norm hlam (D J) n).trans (hC₁ J))
                _ = 2 * C₁ := by ring
          _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
                (2 * C₁) * Real.exp (-lam ((n - N₀) + N₀) * s.re) :=
              Finset.sum_congr rfl fun n hn ↦ by
                rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hn).2)]
          _ = ∑ k ∈ ((Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀)).image
                (fun n ↦ n - N₀), (2 * C₁) * Real.exp (-lam (k + N₀) * s.re) := by
              rw [Finset.sum_image]
              intro n₁ hn₁ n₂ hn₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, not_lt] at hn₁ hn₂
              dsimp at heq
              omega
          _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * C₁) * Real.exp (-lam (k + N₀) * s.re) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
                obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
                simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega)
                (fun _ _ _ ↦ by positivity)
          _ = (2 * C₁) * ∑ k ∈ Finset.range (N + 1), Real.exp (-lam (k + N₀) * s.re) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * C₁) * ∑' k : ℕ, Real.exp (-lam (k + N₀) * s.re) :=
              mul_le_mul_of_nonneg_left
                ((hsum_s.comp_injective (add_left_injective N₀)).sum_le_tsum _
                  (fun _ _ ↦ Real.exp_nonneg _)) (by positivity)
          _ ≤ (2 * C₁) * (ε / (8 * C₁)) := by
              rw [hsub_eq]; exact mul_le_mul_of_nonneg_left htail_sum.le (by positivity)
          _ = ε / 4 := by field_simp [hC₁_pos.ne']; ring
      rw [hsum_sub]
      calc ‖(∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
              (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)) +
            (∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
              (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s))‖
          ≤ ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n < N₀),
              (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖ +
            ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n < N₀),
              (a n - (D J).1 n) * Complex.exp (-(lam n : ℂ) * s)‖ := norm_add_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add hhead htail
        _ = ε / 2 := by ring
    have h_dj_ps : ‖partialSum lam (D J).1 N s - (D J).extFun s‖ < ε / 4 := by
      simpa [dist_eq_norm] using hN₁ N ((le_max_right N₀ N₁).trans hN)
    have h_dj_f : ‖(D J).extFun s - f s‖ ≤ ε / 4 := hJ₁ J hJJ₁ s hs_rhp
    have h_split : partialSum lam a N s - f s =
        (partialSum lam a N s - partialSum lam (D J).1 N s) +
        ((partialSum lam (D J).1 N s - (D J).extFun s) + ((D J).extFun s - f s)) := by ring
    rw [h_split]
    have h1 := norm_add_le (partialSum lam a N s - partialSum lam (D J).1 N s)
      ((partialSum lam (D J).1 N s - (D J).extFun s) + ((D J).extFun s - f s))
    have h2 := norm_add_le (partialSum lam (D J).1 N s - (D J).extFun s) ((D J).extFun s - f s)
    linarith
  have h_ext : HasBoundedHolomorphicExtOn lam a 0 f := ⟨hf_bh, σ₀, hσ₀_pos.le, hsum_a⟩
  let D_lim : DInftyExt lam := ⟨a, ⟨⟨((σ₀ + 1 : ℝ) : ℂ), ⟨f ((σ₀ + 1 : ℝ) : ℂ),
    hsum_a ((σ₀ + 1 : ℝ) : ℂ) (mem_shiftedRightHalfPlane.mpr (by simp))⟩⟩, ⟨f, h_ext⟩⟩⟩
  refine ⟨D_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := hf_unif (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, DInftyExt.norm_eq]
  have hnorm_le : (D j - D_lim).norm ≤ ε / 2 := by
    refine (D j - D_lim).norm_le_of_forall_norm_le (half_pos hε).le fun s hs ↦ ?_
    rw [extFun_sub (D j) D_lim hs, ← D_lim.eqOn_extFun h_ext hs]
    exact hJ j hj s hs
  exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

/-- **Theorem 5.1, Part 1 (`main.tex:734`)**:
If $\lambda$ is $\mathbb{Q}$-linearly independent, then $\mathcal{D}_\infty(\lambda)$ is a Banach
space (isometrically isomorphic to $\ell_1$). -/
theorem completeSpace_dInfty_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) := by
  let := normedAddCommGroupDInfty hlam
  let := normedSpaceDInfty hlam
  exact (dInftyLinearIsometryEquivLpOne hlam hli).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

/-- **Theorem 5.1, Part 3 (general form, `main.tex:736`)**:
If $L(\lambda) < \infty$ and $\sigma_c(D) \le \sigma_b^{ext}(D)$ for every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$, then $\mathcal{D}_\infty(\lambda)$ is a Banach
space. -/
theorem completeSpace_dInfty_of_abscissaConv_le_abscissaBoundedExt {lam : ℕ → ℝ}
    (hlam : IsFrequency lam) (hL_fin : bohrExponent lam < ⊤)
    (hsig : ∀ D : DInftyExt lam, abscissaConv lam D.1 ≤ abscissaBoundedExt lam D.1) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) := by
  let := normedAddCommGroupDInftyExt hlam
  let := normedAddCommGroupDInfty hlam
  have : CompleteSpace (DInftyExt lam) :=
    completeSpace_dInftyExt_of_bohrExponent_lt_top hlam hL_fin
  refine Metric.complete_of_cauchySeq_tendsto fun D hD_cauchy ↦ ?_
  have hExt_cauchy : CauchySeq (fun j ↦ (D j).toDInftyExt hlam) := by
    rw [Metric.cauchySeq_iff] at hD_cauchy ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hD_cauchy ε hε
    refine ⟨J, fun j hj k hk ↦ ?_⟩
    have hdist : dist ((D j).toDInftyExt hlam) ((D k).toDInftyExt hlam) = dist (D j) (D k) := by
      rw [dist_eq_norm, dist_eq_norm, DInftyExt.norm_eq, dInfty_norm_eq, DInfty.norm_def,
        show (D j).toDInftyExt hlam - (D k).toDInftyExt hlam = (D j - D k).toDInftyExt hlam from
          Subtype.ext rfl]
    rw [hdist]
    exact hJ j hj k hk
  obtain ⟨D_ext, hExt_tendsto⟩ := cauchySeq_tendsto_of_complete hExt_cauchy
  have h_ext_le0 : abscissaBoundedExt lam D_ext.1 ≤ 0 := by
    rw [abscissaBoundedExt_eq]
    exact sInf_le ⟨0, rfl, D_ext.extFun, D_ext.hasBoundedHolomorphicExtOn_extFun⟩
  have h_conv_le0 : abscissaConv lam D_ext.1 ≤ 0 := (hsig D_ext).trans h_ext_le0
  have hconv_rhp : ConvergesOnRightHalfPlane lam D_ext.1 0 := by
    intro s hs
    rw [mem_shiftedRightHalfPlane] at hs
    have hlt : abscissaConv lam D_ext.1 < ((s.re / 2 : ℝ) : EReal) :=
      h_conv_le0.trans_lt (EReal.coe_pos.mpr (half_pos hs))
    rw [abscissaConv_eq] at hlt
    obtain ⟨x, ⟨σ, rfl, hconv_σ⟩, hx_lt⟩ := sInf_lt_iff.mp hlt
    have hσ_lt : σ < s.re / 2 := EReal.coe_lt_coe_iff.mp hx_lt
    exact hconv_σ s (mem_shiftedRightHalfPlane.mpr (by linarith))
  obtain ⟨⟨_, M_ext, hM_ext0, hM_ext⟩, σ_ext, hσ_ext0, hsum_ext⟩ :=
    D_ext.hasBoundedHolomorphicExtOn_extFun
  have heq_ext : EqOn D_ext.extFun (seriesSum lam D_ext.1) rightHalfPlane := by
    have hdiff_ser : DifferentiableOn ℂ (seriesSum lam D_ext.1) rightHalfPlane :=
      differentiableOn_seriesSum_of_convergesOnRightHalfPlane hlam hconv_rhp
    have heq_sub : EqOn D_ext.extFun (seriesSum lam D_ext.1) (shiftedRightHalfPlane σ_ext) :=
      fun w hw ↦ tendsto_nhds_unique (hsum_ext w hw)
        (hconv_rhp w (mem_shiftedRightHalfPlane.mpr
          (lt_of_le_of_lt hσ_ext0 (mem_shiftedRightHalfPlane.mp hw)))).tendsto_partialSum
    obtain ⟨w₀, hw₀⟩ : (shiftedRightHalfPlane σ_ext).Nonempty :=
      ⟨((σ_ext + 1 : ℝ) : ℂ), mem_shiftedRightHalfPlane.mpr (by simp)⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] w₀, D_ext.extFun w = seriesSum lam D_ext.1 w :=
      (Filter.Eventually.frequently
        (nhdsWithin_le_nhds ((isOpen_shiftedRightHalfPlane σ_ext).mem_nhds hw₀))).mono
        fun w hw ↦ heq_sub hw
    exact (D_ext.isBoundedHolomorphicOn_extFun.1.analyticOnNhd isOpen_rightHalfPlane)
      |>.eqOn_of_preconnected_of_frequently_eq
      (hdiff_ser.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
      (mem_rightHalfPlane.mpr
        (lt_of_le_of_lt hσ_ext0 (mem_shiftedRightHalfPlane.mp hw₀)))
      hfreq
  have hbdd_rhp : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ rightHalfPlane, ‖seriesSum lam D_ext.1 s‖ ≤ M :=
    ⟨M_ext, hM_ext0, fun s hs ↦ by rw [← heq_ext hs]; exact hM_ext s hs⟩
  let D_lim : DInfty lam := ⟨D_ext.1, hconv_rhp, hbdd_rhp⟩
  have htoExt : D_lim.toDInftyExt hlam = D_ext := Subtype.ext rfl
  refine ⟨D_lim, ?_⟩
  rw [Metric.tendsto_atTop] at hExt_tendsto ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := hExt_tendsto ε hε
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1 := hJ j hj
  rwa [← htoExt] at h1

/-- **Theorem 5.1, Part 3 (`main.tex:736`)**:
If $L(\lambda) < \infty$ and $\sigma_b^{ext}(D) = \sigma_c(D)$ on
$\mathcal{D}_\infty^{ext}(\lambda)$, then $\mathcal{D}_\infty(\lambda)$ is a Banach space. -/
theorem completeSpace_dInfty_of_abscissaBoundedExt_eq_abscissaConv {lam : ℕ → ℝ}
    (hlam : IsFrequency lam) (hL_fin : bohrExponent lam < ⊤)
    (hsig : ∀ D : DInftyExt lam, abscissaBoundedExt lam D.1 = abscissaConv lam D.1) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) :=
  completeSpace_dInfty_of_abscissaConv_le_abscissaBoundedExt hlam hL_fin fun D ↦ (hsig D).ge

/-- **Theorem 5.1, Part 3 (via Bohr's theorem, `main.tex:736`)**:
If $L(\lambda) < \infty$ and $\lambda$ satisfies Bohr's theorem (`HasBohrProperty lam`), then
$\mathcal{D}_\infty(\lambda)$ is a Banach space. -/
theorem completeSpace_dInfty_of_hasBohrProperty {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL_fin : bohrExponent lam < ⊤) (hbohr : HasBohrProperty lam) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) := by
  refine completeSpace_dInfty_of_abscissaConv_le_abscissaBoundedExt hlam hL_fin fun D ↦ ?_
  have heq := (hasBohrProperty_iff_abscissaBoundedExt_eq_abscissaUnifConv hlam).mp hbohr D.1 D.2.1
  exact (abscissaConv_le_abscissaBounded lam D.1).trans
    ((abscissaBounded_le_abscissaUnifConv hlam D.1).trans heq.ge)

/-- **Theorem 5.1, Part 2 (`main.tex:735`)**:
If $L(\lambda) = 0$, then $\mathcal{D}_\infty(\lambda)$ is a Banach space. -/
theorem completeSpace_dInfty_of_bohrExponent_eq_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL0 : bohrExponent lam = 0) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) :=
  completeSpace_dInfty_of_hasBohrProperty hlam (by rw [hL0]; exact EReal.zero_lt_top)
    (hasBohrProperty_of_bohrExponent_zero hlam hL0)

/-- **Theorem 5.1, Part 3.1 (`main.tex:738`)**:
If $\lambda$ satisfies Bohr's gap condition $(BC)$, then $\mathcal{D}_\infty(\lambda)$ is a Banach
space. -/
theorem completeSpace_dInfty_of_satisfiesBohrCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hbc : SatisfiesBohrCondition lam) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) :=
  completeSpace_dInfty_of_hasBohrProperty hlam
    (bohrExponent_lt_top_of_satisfiesBohrCondition hlam hbc)
    (hasBohrProperty_of_satisfiesLandauCondition hlam
      (satisfiesLandauCondition_of_satisfiesBohrCondition hlam hbc))

/-- **Theorem 5.1, Part 3.2 (`main.tex:739`)**:
If $\lambda$ satisfies Landau's gap condition $(LC)$ and $L(\lambda) < \infty$, then
$\mathcal{D}_\infty(\lambda)$ is a Banach space. -/
theorem completeSpace_dInfty_of_satisfiesLandauCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hlc : SatisfiesLandauCondition lam) (hL_fin : bohrExponent lam < ⊤) :
    let := normedAddCommGroupDInfty hlam
    CompleteSpace (DInfty lam) :=
  completeSpace_dInfty_of_hasBohrProperty hlam hL_fin
    (hasBohrProperty_of_satisfiesLandauCondition hlam hlc)

/-! ### Non-necessity of completeness conditions (`main.tex:742, 752`) -/

/-- **Theorem 5.1, 'Moreover' Part 1 (`main.tex:742, 752`)**:
$L(\lambda) = 0$ is not necessary for completeness: $\lambda_n = \log(n+1)$ has
$L(\lambda) = 1 \ne 0$ while $\mathcal{D}_\infty(\lambda)$ is complete. -/
theorem completeSpace_dInfty_lamLog_and_bohrExponent_ne_zero :
    let := normedAddCommGroupDInfty isFrequency_lamLog
    CompleteSpace (DInfty lamLog) ∧ bohrExponent lamLog ≠ 0 :=
  ⟨completeSpace_dInfty_of_satisfiesBohrCondition isFrequency_lamLog satisfiesBohrCondition_lamLog,
    by rw [bohrExponent_lamLog]; simp⟩

/-- **Theorem 5.1, 'Moreover' Part 2 (`main.tex:742, 752`)**:
$(BC)$ is not necessary for completeness: `lamLCNotBC` fails $(BC)$ while
$\mathcal{D}_\infty(\mathrm{lamLCNotBC})$ is complete. -/
theorem completeSpace_dInfty_lamLCNotBC_and_not_bohrCondition :
    let := normedAddCommGroupDInfty isFrequency_lamLCNotBC
    CompleteSpace (DInfty lamLCNotBC) ∧ ¬ SatisfiesBohrCondition lamLCNotBC :=
  ⟨completeSpace_dInfty_of_bohrExponent_eq_zero isFrequency_lamLCNotBC bohrExponent_lamLCNotBC,
    not_satisfiesBohrCondition_lamLCNotBC⟩

/-- **Theorem 5.1, 'Moreover' Part 3 (`main.tex:742, 752`)**:
$(LC)$ is not necessary for completeness: `lamFinNotLC` fails $(LC)$ while
$\mathcal{D}_\infty(\mathrm{lamFinNotLC})$ is complete. -/
theorem completeSpace_dInfty_lamFinNotLC_and_not_landauCondition :
    let := normedAddCommGroupDInfty isFrequency_lamFinNotLC
    CompleteSpace (DInfty lamFinNotLC) ∧ ¬ SatisfiesLandauCondition lamFinNotLC :=
  ⟨completeSpace_dInfty_of_bohrExponent_eq_zero isFrequency_lamFinNotLC bohrExponent_lamFinNotLC,
    not_satisfiesLandauCondition_lamFinNotLC⟩

/-- **Theorem 5.1, 'Moreover' ($\mathbb{Q}$-linear independence not necessary,
`main.tex:752`)**: $\mathbb{Q}$-linear independence of $\lambda$ is not necessary for
completeness: $\lambda_n = \log(n + 1)$ gives a complete space $\mathcal{D}_\infty(\lambda)$
while $\lambda_3 = \log 4 = 2 \log 2 = 2 \lambda_1$ violates $\mathbb{Q}$-linear independence. -/
theorem not_linearIndependent_lamLog_and_completeSpace_dInfty :
    let := normedAddCommGroupDInfty isFrequency_lamLog
    CompleteSpace (DInfty lamLog) ∧ ¬ LinearIndependent ℚ lamLog := by
  refine ⟨completeSpace_dInfty_lamLog_and_bohrExponent_ne_zero.1, fun hli ↦ ?_⟩
  let g : ℕ → ℚ := fun n ↦ if n = 1 then -2 else if n = 3 then 1 else 0
  have hsum : ∑ n ∈ ({1, 3} : Finset ℕ), g n • lamLog n = 0 := by
    rw [Finset.sum_pair (by decide)]
    have h1 : g 1 = (-2 : ℚ) := by simp [g]
    have h3 : g 3 = (1 : ℚ) := by simp [g]
    rw [h1, h3, one_smul, Rat.smul_def]
    have hlog4 : lamLog 3 = 2 * lamLog 1 := by
      rw [lamLog_def, lamLog_def]
      norm_num
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    push_cast
    ring
  have hzero := (linearIndependent_iff'.mp hli) {1, 3} g hsum 3 (by simp)
  simp [g] at hzero

/-- **Theorem 5.1, 'Moreover' Part 4 (`main.tex:742, 752`)**:
$L(\lambda) < \infty$ is not necessary for completeness: there exists a frequency $\lambda$ with
$L(\lambda) = \infty$ such that $\mathcal{D}_\infty(\lambda)$ is complete. -/
theorem exists_completeSpace_dInfty_bohrExponent_eq_top :
    ∃ (lam : ℕ → ℝ) (hlam : IsFrequency lam),
      bohrExponent lam = ⊤ ∧
      let := normedAddCommGroupDInfty hlam
      CompleteSpace (DInfty lam) := by
  obtain ⟨lam, hlam, hli, htop⟩ := exists_linearIndependent_bohrExponent_eq_top
  exact ⟨lam, hlam, htop, completeSpace_dInfty_of_linearIndependent hlam hli⟩

end Papers.arxiv_1812_04925
