module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Liming Wu, "Large deviations for
   empirical measures of mean-field Gibbs measures", arXiv:1804.02071,
   https://arxiv.org/abs/1804.02071, DOI: https://doi.org/10.1016/j.spa.2019.01.008. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1804_02071.Defs
public import Papers.arxiv_1804_02071.LowerBound
public import Papers.arxiv_1804_02071.UStatLDP
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import PaperLib.Probability.LargeDeviations.Tilted
import PaperLib.Statistics.Resampling.Subsampling
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Inv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.LargeDeviations.Contraction

/-!
# Weak-Topology Large Deviation Principle for Mean-Field Gibbs Empirical Measures (Theorem 2.4)

Formalization of Theorem 2.4 (weak-topology LDP, Eqs. (2.11) and (2.12)) and Section 3.4 Steps 1–2
(Eqs. (3.28), (3.29), and (3.30)) of Wei Liu and Liming Wu, *Large deviations for empirical
measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`, `main.tex:322–327`, `663–715`;
entropy identification Eq. (2.13) and Remark 2.7 appear in
`Papers.arxiv_1804_02071.EntropyIdentification`):

1. **Multi-body `U`-statistic exponential-moment bound & partition finiteness**: for every `n ≥ N`,
   `gibbsPartitionFun (α : Measure S) W n < ∞` under Assumption `(A1)` via the `U`-statistic
   Laplace bound (`UStatisticLaplace`).
2. **Upper-bounded case (Step 1)**: applying Lemma 3.7 (`UStatLDP`) and Ellis's tilted LDP
   (`Tilted`) with superlinear exponential moments (`γ = 2`), followed by contraction via `Prod.fst`
   (`Contraction`), yields inf-compactness of `freeEnergy α W`, finiteness Eq. (2.11), and the
   weak-topology LDP when `W^{(k)} ≤ C`.
3. **General unbounded case (Step 2)**: upper truncation `W_L^{(k)} := W^{(k)} ∧ L` gives monotone
   convergence `freeEnergy α W_L ↑ freeEnergy α W`, establishing inf-compactness of
   `freeEnergy α W`, Eq. (2.11), Eq. (3.29), Eq. (3.30) (`lim n⁻¹ log Z_n`), and Theorem 2.4
   (`HasLDP` + `IsGoodRateFunction`, for both reduced and raw confining Gibbs laws).

## Main declarations

- `gibbsPartitionFun_ne_top_of_le`: finiteness of `\widetilde{Z}_n` for all `n ≥ N`.
- `isInfCompact_freeEnergy`, `sInf_freeEnergy_ne_bot_ne_top`: lower semicontinuity, compact
  sublevels of `freeEnergy α W`, and `-∞ < inf H_W < +∞` (Eq. (2.11)).
- `limsup_gibbsUnnormalizedEmpiricalLaw_closed_le`: closed-set unnormalized upper bound
  Eq. (3.29).
- `tendsto_gibbsPartitionFun`, `tendsto_gibbsPartitionFun_natInvSpeed`,
  `tendsto_inv_mul_log_toReal_gibbsPartitionFun`: partition-function asymptotic Eq. (3.30).
- `isGoodRateFunction_gibbsRateFunction`, `hasLDP_gibbsEmpiricalLaw`,
  `hasLDP_gibbsEmpiricalLaw_natInvSpeed`, `hasLDP_rawGibbsEmpiricalLaw_natInvSpeed`:
  **Theorem 2.4**.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Sections 2.2 & 3.4):
- Theorem 2.4 (Eqs. (2.11)–(2.12), `main.tex:322–327`):
  `isInfCompact_freeEnergy`, `sInf_freeEnergy_ne_bot_ne_top`, `hasLDP_gibbsEmpiricalLaw`,
  `hasLDP_gibbsEmpiricalLaw_natInvSpeed`, `hasLDP_rawGibbsEmpiricalLaw_natInvSpeed`.
- Section 3.4 Steps 1–2 (Eqs. (3.28)–(3.30), `main.tex:665–715`):
  `limsup_gibbsUnnormalizedEmpiricalLaw_closed_le`, `tendsto_gibbsPartitionFun`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Multi-Body `U`-Statistic Exponential Moment Bound & Partition Finiteness -/

section ExpMomentAndPartition

private lemma measurable_orderedUStatistic {S : Type*} [MeasurableSpace S] {k n : ℕ}
    {f : (Fin k → S) → ℝ} (hf : Measurable f) :
    Measurable (fun x : Fin n → S ↦ orderedUStatistic f x) := by
  simp_rw [orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
    hf.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))

private lemma lintegral_exp_sum_orderedUStatistic_le_and_lt_top {S : Type*} [MeasurableSpace S]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    (W_k : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W_k k))
    (hexp : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam →
      ∫⁻ y : Fin k.1 → S, ENNReal.ofReal (Real.exp (lam * |W_k k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ n : ℕ, N ≤ n →
      let I := ∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
          ∑ k : Finset.Icc 2 N, orderedUStatistic (W_k k) x))
        ∂(Measure.pi fun _ : Fin n ↦ (α : Measure S))
      I < ∞ ∧ ((n : ℝ) : EReal)⁻¹ * ENNReal.log I ≤ (C : EReal) := by
  have hk2 (k : Finset.Icc 2 N) : 2 ≤ k.1 := (Finset.mem_Icc.1 k.2).1
  have hkN (k : Finset.Icc 2 N) : k.1 ≤ N := (Finset.mem_Icc.1 k.2).2
  have hne : (Finset.univ : Finset (Finset.Icc 2 N)).Nonempty :=
    ⟨⟨2, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩, Finset.mem_univ _⟩
  let M : ℕ := Fintype.card (Finset.Icc 2 N)
  have hM_pos : 0 < M := Fintype.card_pos_iff.2 ⟨hne.choose⟩
  have hM_ge : 1 ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hW_int (k : Finset.Icc 2 N) :
      Integrable (W_k k) (Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) :=
    integrable_of_exp_abs_lintegral_lt_top (hW_meas k)
      (by simpa only [one_mul] using hexp k 1 zero_lt_one)
  let lam' : ℝ := (M : ℝ) * lam
  have hlam' : 0 < lam' := mul_pos (Nat.cast_pos.2 hM_pos) hlam
  let B_k : Finset.Icc 2 N → ℝ := fun k ↦
    (k.1 : ℝ)⁻¹ * Real.log (∫ y : Fin k.1 → S,
      Real.exp ((k.1 : ℝ) * (deLaPenaConst k.1 : ℝ) * lam' * |W_k k y|)
      ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)))
  let C₀ : ℝ := Finset.univ.sup' hne B_k
  refine ⟨C₀ + Real.log (M : ℝ), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let μn := Measure.pi fun _ : Fin n ↦ (α : Measure S)
  let a : Finset.Icc 2 N → ℝ≥0∞ := fun k ↦
    ∫⁻ x : Fin n → S,
      ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * orderedUStatistic (W_k k) x)) ∂μn
  have hpoint (x : Fin n → S) :
      ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
          ∑ k : Finset.Icc 2 N, orderedUStatistic (W_k k) x)) ≤
        ∑ k : Finset.Icc 2 N,
          ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * orderedUStatistic (W_k k) x)) := by
    let g : Finset.Icc 2 N → ℝ := fun k ↦ orderedUStatistic (W_k k) x
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset.Icc 2 N)) g hne
    have hsum_le_mul : (∑ k : Finset.Icc 2 N, g k) ≤ (M : ℝ) * g k₀ := by
      calc ∑ k : Finset.Icc 2 N, g k
          ≤ ∑ _ : Finset.Icc 2 N, g k₀ :=
            Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
        _ = (M : ℝ) * g k₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlin : lam * (n : ℝ) * (∑ k : Finset.Icc 2 N, g k) ≤ lam' * (n : ℝ) * g k₀ := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le_mul (mul_nonneg hlam.le hn_pos.le)
      refine hmul.trans_eq ?_
      dsimp only [lam']; ring
    have hsingle : ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * g k₀)) ≤
        ∑ k : Finset.Icc 2 N, ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * g k)) :=
      Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * g k)))
        (fun _ _ ↦ bot_le) (Finset.mem_univ k₀)
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hlin)).trans hsingle
  have hm_a (k : Finset.Icc 2 N) :
      Measurable (fun x : Fin n → S ↦
        ENNReal.ofReal (Real.exp (lam' * (n : ℝ) * orderedUStatistic (W_k k) x))) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_orderedUStatistic (hW_meas k)).const_mul _)).ennreal_ofReal
  have hI_le_sum : ∫⁻ x : Fin n → S,
      ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
        ∑ k : Finset.Icc 2 N, orderedUStatistic (W_k k) x)) ∂μn ≤ ∑ k : Finset.Icc 2 N, a k := by
    refine (lintegral_mono hpoint).trans_eq ?_
    exact lintegral_finsetSum _ fun k _ ↦ hm_a k
  have ha_le (k : Finset.Icc 2 N) :
      a k ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * C₀)) := by
    let μk := Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)
    have hlap := ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le (hk2 k) ((hkN k).trans hn)
      (α : Measure S) (hW_meas k) (hW_int k) hlam'
    have hlam_k : 0 < (k.1 : ℝ) * (deLaPenaConst k.1 : ℝ) * lam' :=
      mul_pos (mul_pos (Nat.cast_pos.2 (by have := hk2 k; omega))
        (Nat.cast_pos.2 (deLaPenaConst_pos k.1))) hlam'
    have hexp_k_int : Integrable (fun y ↦ Real.exp
        ((k.1 : ℝ) * (deLaPenaConst k.1 : ℝ) * lam' * |W_k k y|)) μk :=
      ⟨(Real.continuous_exp.measurable.comp ((continuous_abs.measurable.comp (hW_meas k)
          ).const_mul _)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
          (hexp k _ hlam_k)⟩
    have hB_eq : ((k.1 : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k.1 → S,
        ENNReal.ofReal (Real.exp ((k.1 : ℝ) * (deLaPenaConst k.1 : ℝ) * lam' * |W_k k y|)) ∂μk) =
        (B_k k : EReal) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_k_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.log_ofReal_of_pos (integral_exp_pos hexp_k_int), ← EReal.coe_inv (k.1 : ℝ),
        ← EReal.coe_mul]
    have hlog_le : ((n : ℝ) : EReal)⁻¹ * ENNReal.log (a k) ≤ (C₀ : EReal) :=
      hlap.trans (hB_eq ▸ EReal.coe_le_coe_iff.2 (Finset.le_sup' B_k (Finset.mem_univ k)))
    rcases eq_or_ne (a k) 0 with ha0 | ha0
    · rw [ha0]; exact bot_le
    have ha_top : a k ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.log_top, ← EReal.coe_inv (n : ℝ),
        EReal.coe_mul_top_of_pos (inv_pos.2 hn_pos)] at hlog_le
      exact not_top_lt (hlog_le.trans_lt (EReal.coe_lt_top C₀))
    have hlog_real : (n : ℝ)⁻¹ * Real.log (a k).toReal ≤ C₀ := by
      rwa [ENNReal.log_pos_real ha0 ha_top, ← EReal.coe_inv (n : ℝ), ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at hlog_le
    have ha_real_le : (a k).toReal ≤ Real.exp ((n : ℝ) * C₀) := by
      have hlog' : Real.log (a k).toReal ≤ (n : ℝ) * C₀ := by
        rwa [inv_mul_le_iff₀ hn_pos] at hlog_real
      exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos ha0 ha_top)).1 hlog'
    rw [← ENNReal.ofReal_toReal ha_top]
    exact ENNReal.ofReal_le_ofReal ha_real_le
  have hsum_le : (∑ k : Finset.Icc 2 N, a k) ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) * C₀)) := by
    calc ∑ k : Finset.Icc 2 N, a k
        ≤ ∑ _ : Finset.Icc 2 N, ENNReal.ofReal (Real.exp ((n : ℝ) * C₀)) :=
          Finset.sum_le_sum fun k _ ↦ ha_le k
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) * C₀)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hI_le_M : ∫⁻ x : Fin n → S, ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
      ∑ k : Finset.Icc 2 N, orderedUStatistic (W_k k) x)) ∂μn ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) * C₀)) := hI_le_sum.trans hsum_le
  refine ⟨hI_le_M.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) ENNReal.ofReal_lt_top),
    ?_⟩
  have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hI_le_M)
    (EReal.coe_nonneg.2 (inv_nonneg.2 hn_pos.le))
  rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2
      (inv_nonneg.2 hn_pos.le)) (EReal.coe_ne_top _),
    show (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) from (ENNReal.ofReal_natCast M).symm,
    ENNReal.log_ofReal_of_pos (Nat.cast_pos.2 hM_pos),
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hmono
  refine hmono.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [inv_mul_cancel_left₀ hn_pos.ne']
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge
  linarith [mul_le_of_le_one_left hlog_nn ((inv_le_one₀ hn_pos).2 hn_ge)]

private lemma interactionUStatSum_ge_neg_potNeg {S : Type*} {N : ℕ}
    {W : InteractionFamily S N} (hW_bot : ∀ k y, W k y ≠ ⊥) {n : ℕ} (x : Fin n → S) :
    -(((∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x : ℝ)) : EReal) ≤
      interactionUStatSum W x := by
  have hpt (k : Finset.Icc 2 N) :
      -((orderedUStatistic (potNeg (W k)) x : ℝ) : EReal) ≤ erealUStat (W k) x := by
    have hneg_u : -orderedUStatistic (potNeg (W k)) x =
        orderedUStatistic (fun y ↦ -potNeg (W k) y) x := by
      simpa only [neg_one_smul] using (orderedUStatistic_smul (-1 : ℝ) (potNeg (W k)) x).symm
    rw [← EReal.coe_neg, hneg_u, ← erealUStat_eq_orderedUStatistic
      (Φ := fun y ↦ -((potNeg (W k) y : ℝ) : EReal)) (fun _ ↦ by rw [EReal.coe_neg])]
    rw [erealUStat_def, erealUStat_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_)
      (EReal.coe_nonneg.2 (by positivity))
    have hde := eq_potPos_sub_potNeg (hW_bot k (x ∘ e))
    rw [hde, sub_eq_add_neg]
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
  have hsum_coe : -(((∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x : ℝ)) : EReal) =
      ∑ k : Finset.Icc 2 N, -((orderedUStatistic (potNeg (W k)) x : ℝ) : EReal) := by
    rw [← EReal.coe_neg, ← Finset.sum_neg_distrib, EReal.coe_finsetSum]
    simp_rw [EReal.coe_neg]
  rw [hsum_coe, interactionUStatSum_def]
  exact Finset.sum_le_sum fun k _ ↦ hpt k

/-- **Finiteness of `\widetilde{Z}_n` for all `n ≥ N`** under Assumption `(A1)`. -/
theorem gibbsPartitionFun_ne_top_of_le {S : Type*} [MeasurableSpace S] {N : ℕ} (hN : 2 ≤ N)
    {α : ProbabilityMeasure S} {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    {n : ℕ} (hn : N ≤ n) : gibbsPartitionFun (α : Measure S) W n ≠ ∞ := by
  obtain ⟨_, hlt⟩ := lintegral_exp_sum_orderedUStatistic_le_and_lt_top hN α
    (fun k ↦ potNeg (W k)) (fun k ↦ measurable_potNeg (hA1.measurable k))
    (fun k lam hlam ↦ by
      simpa only [abs_of_nonneg (potNeg_nonneg (W k) _)] using hA1.exp_integrable_neg k lam hlam)
    zero_lt_one
  have hbd := (hlt n hn).1
  rw [gibbsPartitionFun_eq_lintegral]
  refine (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hbd).ne
  have hle : -((n : ℝ) : EReal) * interactionUStatSum W x ≤
      ((1 * (n : ℝ) * ∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x : ℝ) : EReal) := by
    rw [neg_mul, EReal.neg_le]
    have hmul := mul_le_mul_of_nonneg_left (interactionUStatSum_ge_neg_potNeg hA1.ne_bot x)
      (EReal.coe_nonneg.2 (Nat.cast_nonneg n))
    have hneg_eq :
        -(((1 * (n : ℝ) * ∑ k : Finset.Icc 2 N,
          orderedUStatistic (potNeg (W k)) x : ℝ)) : EReal) =
        ((n : ℝ) : EReal) *
          -(((∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x : ℝ)) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]; congr 1; ring
    exact hneg_eq.trans_le hmul
  simpa only [← EReal.exp_coe] using EReal.exp_monotone hle

end ExpMomentAndPartition

/-! ### 2. Step 1: Upper-Bounded Interaction Case -/

section Step1UpperBounded

private lemma measurable_jointEmpiricalUStatMap' {S : Type*} [MeasurableSpace S] (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (hW_meas : ∀ k, Measurable (W k)) (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    Measurable (jointEmpiricalUStatMap N W n) := by
  have heq : jointEmpiricalUStatMap N W n =
      fun x ↦ (empiricalMeasureOfFintype x, fun k ↦ orderedUStatistic (W k) x) :=
    funext (jointEmpiricalUStatMap_def N W n)
  rw [heq]
  exact measurable_empiricalMeasureOfFintype.prodMk
    (measurable_pi_iff.2 fun k ↦ measurable_orderedUStatistic (hW_meas k))

private lemma varadhanDualOn_jointUStat_eq {S : Type*} [MeasurableSpace S] {N : ℕ}
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 α W) {W_real : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ}
    (hW_eq : ∀ k y, W k y = (W_real k y : EReal))
    (hexp : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam →
      ∫⁻ y : Fin k.1 → S, ENNReal.ofReal (Real.exp (lam * |W_real k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞)
    (F : Set (ProbabilityMeasure S)) :
    varadhanDualOn (F ×ˢ (Set.univ : Set (Finset.Icc 2 N → ℝ)))
        (jointUStatRate α W_real) (fun p ↦ -∑ k : Finset.Icc 2 N, p.2 k) =
      -(⨅ ν ∈ F, freeEnergy α W ν) := by
  let φ : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) → ℝ := fun p ↦ -∑ k, p.2 k
  rw [varadhanDualOn_eq_neg_sInf_image, sInf_image]
  congr 1
  refine le_antisymm (le_iInf₂ fun ν hνF ↦ ?_) (le_iInf₂ fun p hp ↦ ?_)
  · rcases eq_top_or_lt_top (klDiv (ν : Measure S) (α : Measure S)) with htop | hkl
    · have hfe : freeEnergy α W ν = ⊤ :=
        freeEnergy_of_not fun h ↦ by rw [htop] at h; exact lt_irrefl ∞ h.1
      rw [hfe]; exact le_top
    · let z₀ : Finset.Icc 2 N → ℝ := fun k ↦
        ∫ y : Fin k.1 → S, W_real k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
      have hz₀_int (k : Finset.Icc 2 N) :
          Integrable (W_real k) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) :=
        (integral_abs_sub_le_klDiv_add_log α ν
          (by simpa [hW_eq k] using (hA1.measurable k).ereal_toReal)
          zero_lt_one (hexp k 1 zero_lt_one) hkl).1
      have hrate : jointUStatRate α W_real (ν, z₀) = sanovRate α ν :=
        jointUStatRate_of_eq α W_real (fun _ ↦ rfl)
      have hfe_eq : ((jointUStatRate α W_real (ν, z₀) : EReal) - (φ (ν, z₀) : EReal)) =
          freeEnergy α W ν := by
        rw [hrate, sanovRate_def,
          freeEnergy_of_lt_top hkl (hA1.hasIntegrableNegPart_of_klDiv_lt_top hkl)]
        dsimp only [φ]
        rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
        congr 1
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)),
            W k y ≠ ⊥ ∧ W k y ≠ ⊤ := ae_of_all _ fun y ↦ by rw [hW_eq k y]; simp
        have htoReal : (fun y ↦ (W k y).toReal) = W_real k := funext fun y ↦ by
          rw [hW_eq k y, EReal.toReal_coe]
        rw [macroscopicInteraction_eq_coe_integral_toReal hfin (htoReal ▸ hz₀_int k), htoReal]
      exact hfe_eq ▸ iInf₂_le (ν, z₀) ⟨hνF, mem_univ _⟩
  · rcases p with ⟨ν, z⟩
    by_cases htop : jointUStatRate α W_real (ν, z) = ∞
    · rw [htop, EReal.coe_ennreal_top]
      rw [show (⊤ : EReal) - (φ (ν, z) : EReal) = ⊤ from EReal.top_sub_coe _]
      exact le_top
    · have hz : ∀ k : Finset.Icc 2 N,
          z k = ∫ y, W_real k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := by
        by_contra hz_not
        rw [jointUStatRate_of_ne α W_real hz_not] at htop
        exact htop rfl
      have hkl : klDiv (ν : Measure S) (α : Measure S) < ∞ := by
        rw [jointUStatRate_of_eq α W_real hz, sanovRate_def] at htop
        exact lt_top_iff_ne_top.2 htop
      have h_int (k : Finset.Icc 2 N) :
          Integrable (W_real k) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) :=
        (integral_abs_sub_le_klDiv_add_log α ν
          (by simpa [hW_eq k] using (hA1.measurable k).ereal_toReal)
          zero_lt_one (hexp k 1 zero_lt_one) hkl).1
      have hfe_eq : ((jointUStatRate α W_real (ν, z) : EReal) - (φ (ν, z) : EReal)) =
          freeEnergy α W ν := by
        rw [jointUStatRate_of_eq α W_real hz, sanovRate_def,
          freeEnergy_of_lt_top hkl (hA1.hasIntegrableNegPart_of_klDiv_lt_top hkl)]
        dsimp only [φ]
        rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
        congr 1
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)),
            W k y ≠ ⊥ ∧ W k y ≠ ⊤ := ae_of_all _ fun y ↦ by rw [hW_eq k y]; simp
        have htoReal : (fun y ↦ (W k y).toReal) = W_real k := funext fun y ↦ by
          rw [hW_eq k y, EReal.toReal_coe]
        rw [macroscopicInteraction_eq_coe_integral_toReal hfin (htoReal ▸ h_int k), htoReal, hz k]
      exact hfe_eq ▸ iInf₂_le ν hp.1

private lemma gibbsUnnormalizedEmpiricalLaw_eq_setLIntegral_joint {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {N : ℕ}
    (hN : 2 ≤ N) (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    {W_real : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ}
    (hW_eq : ∀ k y, W k y = (W_real k y : EReal))
    {C : Set (ProbabilityMeasure S)} (hC : IsClosed C) (n : {n : ℕ // N ≤ n}) :
    gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n C =
      ∫⁻ p in C ×ˢ (Set.univ : Set (Finset.Icc 2 N → ℝ)),
        ENNReal.ofReal (Real.exp ((-∑ k : Finset.Icc 2 N, p.2 k) / (gibbsSpeed N n : ℝ)))
          ∂(jointEmpiricalUStatLaw α N W_real n) := by
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  have hW_real_meas (k : Finset.Icc 2 N) : Measurable (W_real k) := by
    simpa only [show (fun y ↦ (W k y).toReal) = W_real k from
      funext fun y ↦ by rw [hW_eq k y, EReal.toReal_coe]] using (hW_meas k).ereal_toReal
  have hm_map : Measurable (jointEmpiricalUStatMap N W_real n) :=
    measurable_jointEmpiricalUStatMap' N W_real hW_real_meas n
  have hF_meas : MeasurableSet (C ×ˢ (Set.univ : Set (Finset.Icc 2 N → ℝ))) :=
    hC.measurableSet.prod MeasurableSet.univ
  have hg_meas : Measurable (fun p : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) ↦
      ENNReal.ofReal (Real.exp ((-∑ k : Finset.Icc 2 N, p.2 k) / (gibbsSpeed N n : ℝ)))) :=
    (Real.continuous_exp.measurable.comp
      ((continuous_finsetSum _ fun k _ ↦ continuous_apply k).comp continuous_snd
        |>.neg.div_const _ |>.measurable)).ennreal_ofReal
  rw [gibbsUnnormalizedEmpiricalLaw_eq_map,
    Measure.map_apply measurable_empiricalMeasureOfFintype hC.measurableSet,
    gibbsUnnormalizedMeasure_def, withDensity_apply _
      (measurable_empiricalMeasureOfFintype hC.measurableSet),
    jointEmpiricalUStatLaw_eq_map, setLIntegral_map hF_meas hg_meas hm_map]
  have hpre : jointEmpiricalUStatMap N W_real n ⁻¹' (C ×ˢ Set.univ) =
      empiricalMeasureOfFintype ⁻¹' C := by
    ext x; simp [jointEmpiricalUStatMap_def]
  rw [hpre]
  refine setLIntegral_congr_fun (measurable_empiricalMeasureOfFintype hC.measurableSet)
    (fun x _ ↦ ?_)
  have hsum_eq : interactionUStatSum W x =
      ((∑ k : Finset.Icc 2 N, orderedUStatistic (W_real k) x : ℝ) : EReal) := by
    rw [interactionUStatSum_def, EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ erealUStat_eq_orderedUStatistic (hW_eq k) x
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (by have := n.2; omega)
  rw [jointEmpiricalUStatMap_def, hsum_eq, ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
  congr 2
  rw [gibbsSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
  ring

private lemma step1_upperBounded {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) (C : ℝ)
    (hW_ub : ∀ (k : Finset.Icc 2 N) (y : Fin k.1 → S), W k y ≤ (C : EReal)) :
    (sInf (Set.range (freeEnergy α W)) ≠ ⊥ ∧ sInf (Set.range (freeEnergy α W)) ≠ ⊤) ∧
      IsGoodRateFunction (gibbsRateFunction α W) ∧
      (LowerSemicontinuous (freeEnergy α W) ∧
        ∀ b : EReal, b ≠ ⊤ → IsCompact {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b}) ∧
      (∀ F : Set (ProbabilityMeasure S), IsClosed F →
        limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n F)) atTop ≤
          -(⨅ ν ∈ F, freeEnergy α W ν)) := by
  let W_real : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ := fun k y ↦ (W k y).toReal
  have hW_eq (k : Finset.Icc 2 N) (y : Fin k.1 → S) : W k y = (W_real k y : EReal) :=
    (EReal.coe_toReal ((hW_ub k y).trans_lt (EReal.coe_lt_top C)).ne (hA1.ne_bot k y)).symm
  have hW_meas (k : Finset.Icc 2 N) : Measurable (W_real k) := by
    simpa only [W_real] using (hA1.measurable k).ereal_toReal
  have hexp (k : Finset.Icc 2 N) (lam : ℝ) (hlam : 0 < lam) :
      ∫⁻ y : Fin k.1 → S, ENNReal.ofReal (Real.exp (lam * |W_real k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞ := by
    have hbd (y : Fin k.1 → S) :
        ENNReal.ofReal (Real.exp (lam * |W_real k y|)) ≤
          ENNReal.ofReal (Real.exp (lam * max C 0)) *
            ENNReal.ofReal (Real.exp (lam * potNeg (W k) y)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hle_C : W_real k y ≤ max C 0 :=
        (EReal.coe_le_coe_iff.1 (hW_eq k y ▸ hW_ub k y)).trans (le_max_left C 0)
      have hneg_eq : potNeg (W k) y = max (-W_real k y) 0 := potNeg_of_eq_coe (hW_eq k y)
      have habs_le : |W_real k y| ≤ max C 0 + potNeg (W k) y := by
        rcases le_total 0 (W_real k y) with hnn | hnp
        · rw [abs_of_nonneg hnn]
          linarith [potNeg_nonneg (W k) y]
        · rw [abs_of_nonpos hnp, hneg_eq, max_eq_left (neg_nonneg.2 hnp)]
          linarith [le_max_right C 0]
      nlinarith
    refine (lintegral_mono hbd).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA1.exp_integrable_neg k lam hlam)
  obtain ⟨hI_good, hLDP_joint⟩ := hasLDP_jointEmpiricalUStat α hN W_real hW_meas hexp
  let φ : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) → ℝ := fun p ↦ -∑ k : Finset.Icc 2 N, p.2 k
  have hφ_cont : Continuous φ :=
    (continuous_finsetSum _ fun k _ ↦ continuous_apply k).comp continuous_snd |>.neg
  have hexp_mom_two : limsup (fun n : {n : ℕ // N ≤ n} ↦
      ((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log (∫⁻ p,
        ENNReal.ofReal (Real.exp ((2 * φ p) / (gibbsSpeed N n : ℝ)))
          ∂(jointEmpiricalUStatLaw α N W_real n))) atTop < ⊤ := by
    obtain ⟨C_bd, hC_bd⟩ := lintegral_exp_sum_orderedUStatistic_le_and_lt_top hN α
      (fun k y ↦ -W_real k y) (fun k ↦ (hW_meas k).neg)
      (fun k lam hlam ↦ by simpa only [abs_neg] using hexp k lam hlam)
      (show (0 : ℝ) < 2 by norm_num)
    have hpt : ∀ n : {n : ℕ // N ≤ n},
        ((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log (∫⁻ p,
          ENNReal.ofReal (Real.exp ((2 * φ p) / (gibbsSpeed N n : ℝ)))
            ∂(jointEmpiricalUStatLaw α N W_real n)) ≤ (C_bd : EReal) := fun n ↦ by
      let : NeZero n.1 := ⟨by have := n.2; omega⟩
      have hm_map : Measurable (jointEmpiricalUStatMap N W_real n) :=
        measurable_jointEmpiricalUStatMap' N W_real hW_meas n
      have heq_lint : ∫⁻ p, ENNReal.ofReal (Real.exp ((2 * φ p) / (gibbsSpeed N n : ℝ)))
          ∂(jointEmpiricalUStatLaw α N W_real n) =
          ∫⁻ x : Fin n.1 → S, ENNReal.ofReal (Real.exp (2 * (n.1 : ℝ) *
            ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ -W_real k y) x))
            ∂(Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)) := by
        rw [jointEmpiricalUStatLaw_eq_map, lintegral_map (hφ_cont.measurable.const_mul 2
          |>.div_const _ |>.exp.ennreal_ofReal) hm_map]
        refine lintegral_congr fun x ↦ ?_
        have hneg_u (k : Finset.Icc 2 N) :
            orderedUStatistic (fun y ↦ -W_real k y) x = -orderedUStatistic (W_real k) x := by
          simpa only [neg_one_smul] using orderedUStatistic_smul (-1 : ℝ) (W_real k) x
        rw [jointEmpiricalUStatMap_def]
        dsimp only [φ]
        congr 2
        simp_rw [hneg_u, Finset.sum_neg_distrib, gibbsSpeed_apply, NNReal.coe_inv,
          NNReal.coe_natCast, div_inv_eq_mul]
        ring
      rw [heq_lint, gibbsSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, EReal.coe_inv (n.1 : ℝ)]
      exact (hC_bd n.1 n.2).2
    exact ((limsup_le_limsup (Eventually.of_forall hpt)).trans_eq (limsup_const _)).trans_lt
      (EReal.coe_lt_top C_bd)
  have hexp_mom : ∃ γ : ℝ, 1 < γ ∧ limsup (fun n : {n : ℕ // N ≤ n} ↦
      ((gibbsSpeed N n : ℝ) : EReal) * ENNReal.log (∫⁻ p,
        ENNReal.ofReal (Real.exp ((γ * φ p) / (gibbsSpeed N n : ℝ)))
          ∂(jointEmpiricalUStatLaw α N W_real n))) atTop < ⊤ := ⟨2, by norm_num, hexp_mom_two⟩
  have hε_lim : Tendsto (gibbsSpeed N) atTop (𝓝 0) := tendsto_gibbsSpeed_zero N
  have hε_pos : ∀ᶠ n in atTop, 0 < gibbsSpeed N n :=
    Eventually.of_forall fun n ↦ gibbsSpeed_pos (by omega) n
  have hμ_prob : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
      IsProbabilityMeasure (jointEmpiricalUStatLaw α N W_real n) :=
    Eventually.of_forall fun n ↦ by
      let : NeZero n.1 := ⟨by have := n.2; omega⟩
      rw [jointEmpiricalUStatLaw_eq_map]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_jointEmpiricalUStatMap' N W_real hW_meas n).aemeasurable).2 inferInstance
  have hdual_eq : varadhanDual (jointUStatRate α W_real) φ =
      -sInf (Set.range (freeEnergy α W)) := by
    rw [varadhanDual_def, show (Set.univ : Set (ProbabilityMeasure S × (Finset.Icc 2 N → ℝ))) =
        Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
      varadhanDualOn_jointUStat_eq α hA1 hW_eq hexp Set.univ, sInf_range]
    simp
  obtain ⟨⟨hdual_bot, hdual_top⟩, _, _, htilted_good⟩ :=
    hasLDP_ldpTiltedMeasure_of_exp_moment hε_lim hε_pos hμ_prob hLDP_joint hI_good hφ_cont hexp_mom
  have hsInf_fin : sInf (Set.range (freeEnergy α W)) ≠ ⊥ ∧
      sInf (Set.range (freeEnergy α W)) ≠ ⊤ :=
    ⟨EReal.neg_eq_top_iff.not.1 (hdual_eq ▸ hdual_top),
      EReal.neg_eq_bot_iff.not.1 (hdual_eq ▸ hdual_bot)⟩
  have hrate_eq : contractedRate Prod.fst (ldpTiltedRate (jointUStatRate α W_real) φ) =
      gibbsRateFunction α W := by
    ext ν
    rw [contractedRate_apply]
    rcases eq_top_or_lt_top (klDiv (ν : Measure S) (α : Measure S)) with hkl_top | hkl_lt
    · have hfe_top : freeEnergy α W ν = ⊤ :=
        freeEnergy_of_not fun h ↦ by rw [hkl_top] at h; exact lt_irrefl ∞ h.1
      have hgibbs_top : gibbsRateFunction α W ν = ∞ := by
        have hbot := hsInf_fin.1
        have htop := hsInf_fin.2
        lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
        rw [gibbsRateFunction_def, hfe_top, ← hc, EReal.top_sub_coe, EReal.toENNReal_top]
      have hinf_top : (⨅ p ∈ (Prod.fst ⁻¹' {ν}),
          ldpTiltedRate (jointUStatRate α W_real) φ p) = ∞ := by
        refine le_antisymm le_top (le_iInf₂ fun p hp ↦ ?_)
        rcases p with ⟨ν', z⟩
        have hν' : ν' = ν := hp
        rw [hν']
        have hjoint_top : jointUStatRate α W_real (ν, z) = ∞ := by
          by_cases hz : ∀ k : Finset.Icc 2 N,
              z k = ∫ y, W_real k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
          · rw [jointUStatRate_of_eq α W_real hz, sanovRate_def, hkl_top]
          · exact jointUStatRate_of_ne α W_real hz
        rw [ldpTiltedRate_of_eq_top φ hjoint_top]
      rw [hinf_top, hgibbs_top]
    · let z₀ : Finset.Icc 2 N → ℝ := fun k ↦
        ∫ y : Fin k.1 → S, W_real k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
      have hz₀_int (k : Finset.Icc 2 N) :
          Integrable (W_real k) (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) :=
        (integral_abs_sub_le_klDiv_add_log α ν
          (by simpa [hW_eq k] using (hA1.measurable k).ereal_toReal)
          zero_lt_one (hexp k 1 zero_lt_one) hkl_lt).1
      have hinf_eq : (⨅ p ∈ (Prod.fst ⁻¹' {ν}),
          ldpTiltedRate (jointUStatRate α W_real) φ p) =
          ldpTiltedRate (jointUStatRate α W_real) φ (ν, z₀) := by
        refine le_antisymm (iInf₂_le (ν, z₀) (mem_preimage.2 rfl)) (le_iInf₂ fun p hp ↦ ?_)
        rcases p with ⟨ν', z⟩
        have hν' : ν' = ν := hp
        rw [hν']
        by_cases hz : ∀ k, z k = z₀ k
        · obtain rfl : z = z₀ := funext hz
          exact le_rfl
        · rw [ldpTiltedRate_of_eq_top φ (jointUStatRate_of_ne α W_real hz)]
          exact le_top
      rw [hinf_eq]
      apply EReal.coe_ennreal_injective
      rw [coe_gibbsRateFunction hsInf_fin.1 hsInf_fin.2 ν,
        coe_ldpTiltedRate hdual_bot (ν, z₀), hdual_eq,
        jointUStatRate_of_eq α W_real (fun _ ↦ rfl), sanovRate_def,
        freeEnergy_of_lt_top hkl_lt (hA1.hasIntegrableNegPart_of_klDiv_lt_top hkl_lt)]
      dsimp only [φ]
      rw [EReal.coe_neg, sub_eq_add_neg, neg_neg, sub_eq_add_neg]
      congr 1; congr 1
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfin : ∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)),
          W k y ≠ ⊥ ∧ W k y ≠ ⊤ := ae_of_all _ fun y ↦ by rw [hW_eq k y]; simp
      have htoReal : (fun y ↦ (W k y).toReal) = W_real k := funext fun y ↦ by
        rw [hW_eq k y, EReal.toReal_coe]
      rw [macroscopicInteraction_eq_coe_integral_toReal hfin (htoReal ▸ hz₀_int k), htoReal]
  let : PseudoMetricSpace S := TopologicalSpace.pseudoMetrizableSpacePseudoMetric S
  let : PseudoMetricSpace (ProbabilityMeasure S) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)).isEmbedding.comapPseudoMetricSpace
  have hg_good : IsGoodRateFunction (gibbsRateFunction α W) := by
    rw [← hrate_eq]
    exact htilted_good.contractedRate continuous_fst
  have hfe_sub (b : EReal) (hb : b ≠ ⊤) :
      IsClosed {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} ∧
        IsCompact {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} := by
    rcases eq_or_ne b ⊥ with rfl | hb_bot
    · have hem : {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ ⊥} = ∅ := by
        ext ν; simp [freeEnergy_ne_bot α W ν]
      rw [hem]; exact ⟨isClosed_empty, isCompact_empty⟩
    · have hbot := hsInf_fin.1
      have htop := hsInf_fin.2
      have hcoe (ν : ProbabilityMeasure S) :
          (gibbsRateFunction α W ν : EReal) =
            freeEnergy α W ν - sInf (Set.range (freeEnergy α W)) :=
        coe_gibbsRateFunction hbot htop ν
      lift b to ℝ using ⟨hb, hb_bot⟩ with r hr
      lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
      rcases lt_or_ge r c with hlt | hle
      · have hem : {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ (r : EReal)} = ∅ := by
          ext ν; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          have hc_le : (c : EReal) ≤ freeEnergy α W ν := hc ▸ sInf_le ⟨ν, rfl⟩
          exact (EReal.coe_lt_coe_iff.2 hlt).trans_le hc_le
        rw [hem]; exact ⟨isClosed_empty, isCompact_empty⟩
      · have hset : {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ (r : EReal)} =
            {ν : ProbabilityMeasure S | gibbsRateFunction α W ν ≤ ENNReal.ofReal (r - c)} := by
          ext ν
          simp only [mem_ofPred_eq]
          rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
            hcoe ν, EReal.coe_ennreal_ofReal,
            max_eq_left (sub_nonneg.2 hle), EReal.coe_sub]
          exact ⟨fun h ↦ EReal.sub_le_sub h le_rfl, fun h ↦ by
            have h' := add_le_add h (le_refl (c : EReal))
            rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h'⟩
        rw [hset]
        exact ⟨hg_good.lowerSemicontinuous.isClosed_preimage _,
          hg_good.isCompact_sublevel _ ENNReal.ofReal_ne_top⟩
  have hfe_lsc : LowerSemicontinuous (freeEnergy α W) :=
    lowerSemicontinuous_iff_isClosed_preimage.2 fun b ↦ by
      rcases eq_or_ne b ⊤ with rfl | hb
      · simp
      · exact (hfe_sub b hb).1
  have hμ_univ : limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (jointEmpiricalUStatLaw α N W_real n Set.univ)) atTop ≤ 0 :=
    ((limsup_congr (hμ_prob.mono fun n hn ↦ by
      rw [@measure_univ _ _ _ hn, ENNReal.log_one, mul_zero])).trans (limsup_const 0)).le
  refine ⟨hsInf_fin, hg_good, ⟨hfe_lsc, fun b hb ↦ (hfe_sub b hb).2⟩, fun F hF ↦ ?_⟩
  have hsub := varadhan_upper_bound_closed_of_exp_moment hε_lim hε_pos hLDP_joint hμ_univ
    hφ_cont (show (1 : ℝ) < 2 by norm_num) hexp_mom_two (hF.prod isClosed_univ)
  simpa only [φ, gibbsUnnormalizedEmpiricalLaw_eq_setLIntegral_joint hN α hA1.measurable hW_eq hF,
    varadhanDualOn_jointUStat_eq α hA1 hW_eq hexp F] using hsub

end Step1UpperBounded

/-! ### 3. Step 2: General Unbounded Interaction Case, Partition Asymptotic, and Theorem 2.4 -/

section Step2General

private def truncInteraction {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ) :
    InteractionFamily S N :=
  fun k y ↦ min (W k y) ((L : ℝ) : EReal)

private lemma truncInteraction_le {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    truncInteraction W L k y ≤ W k y :=
  min_le_left _ _

private lemma truncInteraction_le_coe {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    truncInteraction W L k y ≤ ((L : ℝ) : EReal) :=
  min_le_right _ _

private lemma truncInteraction_mono {S : Type*} {N : ℕ} (W : InteractionFamily S N) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    truncInteraction W L₁ k y ≤ truncInteraction W L₂ k y :=
  min_le_min le_rfl (EReal.coe_le_coe_iff.2 (Nat.cast_le.2 hL))

private lemma truncInteraction_ne_bot {S : Type*} {N : ℕ} {W : InteractionFamily S N}
    (hW_bot : ∀ k y, W k y ≠ ⊥) (L : ℕ) (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    truncInteraction W L k y ≠ ⊥ := by
  dsimp only [truncInteraction]
  rcases le_total (W k y) ((L : ℝ) : EReal) with h | h
  · rw [min_eq_left h]; exact hW_bot k y
  · rw [min_eq_right h]; exact EReal.coe_ne_bot _

private lemma potNeg_truncInteraction {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    potNeg (truncInteraction W L k) y = potNeg (W k) y := by
  rw [potNeg_def, potNeg_def]
  dsimp only [truncInteraction]
  rcases le_total (W k y) ((L : ℝ) : EReal) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hL_nonpos : -((L : ℝ) : EReal) ≤ 0 := by
      rw [← EReal.coe_neg, EReal.coe_nonpos]; exact neg_nonpos.2 (Nat.cast_nonneg L)
    have hW_nonpos : -W k y ≤ 0 := (EReal.neg_le_neg_iff.2 h).trans hL_nonpos
    rw [max_eq_right hL_nonpos, max_eq_right hW_nonpos]

private lemma potNeg_truncInteraction_eq {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ)
    (k : Finset.Icc 2 N) :
    potNeg (truncInteraction W L k) = potNeg (W k) :=
  funext (potNeg_truncInteraction W L k)

private lemma potPos_truncInteraction_le {S : Type*} {N : ℕ} (W : InteractionFamily S N) (L : ℕ)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    potPos (truncInteraction W L k) y ≤ potPos (W k) y := by
  rw [potPos_eq_toENNReal, potPos_eq_toENNReal]
  exact EReal.toENNReal_le_toENNReal (truncInteraction_le W L k y)

private lemma potPos_truncInteraction_mono {S : Type*} {N : ℕ} (W : InteractionFamily S N)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    potPos (truncInteraction W L₁ k) y ≤ potPos (truncInteraction W L₂ k) y := by
  rw [potPos_eq_toENNReal, potPos_eq_toENNReal]
  exact EReal.toENNReal_le_toENNReal (truncInteraction_mono W hL k y)

private lemma iSup_potPos_truncInteraction {S : Type*} {N : ℕ} (W : InteractionFamily S N)
    (k : Finset.Icc 2 N) (y : Fin k.1 → S) :
    ⨆ L : ℕ, potPos (truncInteraction W L k) y = potPos (W k) y := by
  refine le_antisymm (iSup_le fun L ↦ potPos_truncInteraction_le W L k y) ?_
  rcases eq_or_ne (W k y) ⊤ with htop | htop
  · rw [potPos_eq_toENNReal, htop, EReal.toENNReal_top]
    refine le_of_forall_lt fun c hc ↦ ?_
    lift c to ℝ≥0 using hc.ne
    obtain ⟨L, hL⟩ := exists_nat_gt (c : ℝ)
    have hval : potPos (truncInteraction W L k) y = ENNReal.ofReal (L : ℝ) := by
      rw [potPos_eq_toENNReal, truncInteraction, htop, min_eq_right le_top,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have hlt : c < (L : ℝ≥0) := NNReal.coe_lt_coe.1 hL
    have hlt' : (c : ℝ≥0∞) < potPos (truncInteraction W L k) y := by
      rw [hval, ENNReal.ofReal_natCast]; exact_mod_cast hlt
    exact hlt'.trans_le (le_iSup (fun L ↦ potPos (truncInteraction W L k) y) L)
  · rcases eq_or_ne (W k y) ⊥ with hbot | hbot
    · simp [potPos_eq_toENNReal, hbot]
    · lift W k y to ℝ using ⟨htop, hbot⟩ with r hr
      obtain ⟨L, hL⟩ := exists_nat_ge r
      have hmin : truncInteraction W L k y = W k y := by
        dsimp only [truncInteraction]; rw [← hr, min_eq_left (EReal.coe_le_coe_iff.2 hL)]
      have heq : potPos (truncInteraction W L k) y = potPos (W k) y := by
        rw [potPos_eq_toENNReal, potPos_eq_toENNReal, hmin]
      exact heq ▸ le_iSup (fun L ↦ potPos (truncInteraction W L k) y) L

private lemma measurable_truncInteraction {S : Type*} [MeasurableSpace S] {N : ℕ}
    {W : InteractionFamily S N} (hW_meas : ∀ k, Measurable (W k)) (L : ℕ)
    (k : Finset.Icc 2 N) :
    Measurable (truncInteraction W L k) :=
  (hW_meas k).min measurable_const

private lemma interactionHypothesisA1_truncInteraction {S : Type*} [MeasurableSpace S] {N : ℕ}
    {α : ProbabilityMeasure S} {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    (L : ℕ) : InteractionHypothesisA1 α (truncInteraction W L) where
  ne_bot := truncInteraction_ne_bot hA1.ne_bot L
  symmetric := fun k ↦ isSymmetricKernel_iff.2 fun σ y ↦ by
    dsimp only [truncInteraction]
    rw [isSymmetricKernel_iff.1 (hA1.symmetric k) σ y]
  measurable := measurable_truncInteraction hA1.measurable L
  exists_finite_pos_entropy := by
    obtain ⟨ν, hkl, hpos⟩ := hA1.exists_finite_pos_entropy
    exact ⟨ν, hkl, fun k ↦ (lintegral_mono (potPos_truncInteraction_le W L k)).trans_lt (hpos k)⟩
  exp_integrable_neg := fun k lam hlam ↦ by
    simp_rw [potNeg_truncInteraction]; exact hA1.exp_integrable_neg k lam hlam

private lemma hasIntegrableNegPart_truncInteraction_iff {S : Type*} [MeasurableSpace S] {N : ℕ}
    (W : InteractionFamily S N) (L : ℕ) (ν : ProbabilityMeasure S) :
    HasIntegrableNegPart (truncInteraction W L) ν ↔ HasIntegrableNegPart W ν := by
  simp_rw [hasIntegrableNegPart_iff, potNeg_truncInteraction_eq]

private lemma macroscopicInteraction_truncInteraction_mono {S : Type*} [MeasurableSpace S] {N : ℕ}
    (W : InteractionFamily S N) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (k : Finset.Icc 2 N)
    (ν : ProbabilityMeasure S) :
    macroscopicInteraction (truncInteraction W L₁ k) ν ≤
      macroscopicInteraction (truncInteraction W L₂ k) ν := by
  rw [macroscopicInteraction_def, macroscopicInteraction_def]
  simp_rw [potNeg_truncInteraction]
  exact EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono (potPos_truncInteraction_mono W hL k))) le_rfl

private lemma iSup_macroscopicInteraction_truncInteraction {S : Type*} [MeasurableSpace S] {N : ℕ}
    {W : InteractionFamily S N} (hW_meas : ∀ k, Measurable (W k)) (k : Finset.Icc 2 N)
    (ν : ProbabilityMeasure S) :
    ⨆ L : ℕ, macroscopicInteraction (truncInteraction W L k) ν =
      macroscopicInteraction (W k) ν := by
  let μ := Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)
  let c : ℝ := ∫ y, potNeg (W k) y ∂μ
  have hsub (L : ℕ) : macroscopicInteraction (truncInteraction W L k) ν =
      EReal.subRightCoeOrderIso c
        ((∫⁻ y, potPos (truncInteraction W L k) y ∂μ : ℝ≥0∞) : EReal) := by
    rw [EReal.subRightCoeOrderIso_apply, macroscopicInteraction_def]
    simp_rw [potNeg_truncInteraction]
    rfl
  have hsubW : macroscopicInteraction (W k) ν =
      EReal.subRightCoeOrderIso c ((∫⁻ y, potPos (W k) y ∂μ : ℝ≥0∞) : EReal) := by
    rw [EReal.subRightCoeOrderIso_apply, macroscopicInteraction_def]
  have hL : (⨆ L : ℕ, ∫⁻ y, potPos (truncInteraction W L k) y ∂μ) =
      ∫⁻ y, potPos (W k) y ∂μ := by
    rw [← lintegral_iSup (fun L ↦ measurable_potPos (measurable_truncInteraction hW_meas L k))
      (fun _ _ hL y ↦ potPos_truncInteraction_mono W hL k y)]
    exact lintegral_congr (fun y ↦ iSup_potPos_truncInteraction W k y)
  simp_rw [hsub]
  rw [← (EReal.subRightCoeOrderIso c).map_iSup, ← EReal.coe_ennreal_iSup, hL]
  exact hsubW.symm

private lemma iSup_add_monotone_ereal {f g : ℕ → EReal} (hf_mono : Monotone f)
    (hg_mono : Monotone g) (hf_bot : ∀ n, f n ≠ ⊥) (hg_bot : ∀ n, g n ≠ ⊥) :
    ⨆ n : ℕ, (f n + g n) = (⨆ n : ℕ, f n) + (⨆ n : ℕ, g n) := by
  refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n)) ?_
  set L : EReal := ⨆ n : ℕ, (f n + g n)
  rcases eq_or_ne L ⊤ with hL_top | hL_top
  · rw [hL_top]; exact le_top
  have hL_bot : L ≠ ⊥ := by
    intro hbot
    have h0 : f 0 + g 0 ≤ ⊥ := hbot ▸ le_iSup (fun n ↦ f n + g n) 0
    exact (EReal.add_ne_bot_iff.2 ⟨hf_bot 0, hg_bot 0⟩) (le_bot_iff.1 h0)
  have h_le_of {a b : ℕ → EReal} (hb_mono : Monotone b) (hb_bot : ∀ n, b n ≠ ⊥)
      (ha_bot : ∀ n, a n ≠ ⊥) (hL_ab : ∀ n, a n + b n ≤ L) : (⨆ n : ℕ, a n) ≠ ⊤ := by
    intro ha_top
    rcases eq_or_ne (b 0) ⊤ with hb0 | hb0
    · have h0 := hL_ab 0
      rw [hb0, add_comm, EReal.top_add_of_ne_bot (ha_bot 0)] at h0
      exact hL_top (top_le_iff.1 h0)
    · lift b 0 to ℝ using ⟨hb0, hb_bot 0⟩ with cb hcb
      have hbd : ∀ n, a n + (cb : EReal) ≤ L := fun n ↦
        (add_le_add le_rfl (hcb ▸ hb_mono (Nat.zero_le n))).trans (hL_ab n)
      have hsup_le : (⨆ n : ℕ, a n) + (cb : EReal) ≤ L := by
        rw [EReal.iSup_add_coe]; exact iSup_le hbd
      rw [ha_top, EReal.top_add_coe] at hsup_le
      exact hL_top (top_le_iff.1 hsup_le)
  have hf_top : (⨆ n : ℕ, f n) ≠ ⊤ :=
    h_le_of hg_mono hg_bot hf_bot fun n ↦ le_iSup (fun m ↦ f m + g m) n
  have hg_top : (⨆ n : ℕ, g n) ≠ ⊤ :=
    h_le_of hf_mono hf_bot hg_bot fun n ↦ (add_comm (g n) (f n)) ▸ le_iSup (fun m ↦ f m + g m) n
  have hf_sup_bot : (⨆ n : ℕ, f n) ≠ ⊥ := fun h ↦
    hf_bot 0 (le_bot_iff.1 (h ▸ le_iSup f 0))
  have hg_sup_bot : (⨆ n : ℕ, g n) ≠ ⊥ := fun h ↦
    hg_bot 0 (le_bot_iff.1 (h ▸ le_iSup g 0))
  lift ⨆ n : ℕ, f n to ℝ using ⟨hf_top, hf_sup_bot⟩ with a ha
  lift ⨆ n : ℕ, g n to ℝ using ⟨hg_top, hg_sup_bot⟩ with b hb
  lift L to ℝ using ⟨hL_top, hL_bot⟩ with r hr
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfa : ((a - ε / 2 : ℝ) : EReal) < ⨆ n : ℕ, f n := by
    rw [← ha, EReal.coe_lt_coe_iff]; linarith
  have hgb : ((b - ε / 2 : ℝ) : EReal) < ⨆ n : ℕ, g n := by
    rw [← hb, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨n₁, hn₁⟩ := lt_iSup_iff.1 hfa
  obtain ⟨n₂, hn₂⟩ := lt_iSup_iff.1 hgb
  let n : ℕ := max n₁ n₂
  have hfn : ((a - ε / 2 : ℝ) : EReal) ≤ f n := hn₁.le.trans (hf_mono (le_max_left _ _))
  have hgn : ((b - ε / 2 : ℝ) : EReal) ≤ g n := hn₂.le.trans (hg_mono (le_max_right _ _))
  have hsum : ((a - ε / 2 + (b - ε / 2) : ℝ) : EReal) ≤ (r : EReal) := by
    rw [EReal.coe_add]
    exact (add_le_add hfn hgn).trans ((le_iSup (fun m ↦ f m + g m) n).trans_eq hr.symm)
  rw [EReal.coe_le_coe_iff] at hsum
  linarith

private lemma finset_sum_ne_bot_ereal {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b u hb ih =>
    rw [Finset.sum_insert hb]
    exact EReal.add_ne_bot_iff.2 ⟨hf b (Finset.mem_insert_self b u),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma iSup_finsetSum_monotone_ereal {ι : Type*} (s : Finset ι) (h : ι → ℕ → EReal)
    (hmono : ∀ i ∈ s, Monotone (h i)) (hbot : ∀ i ∈ s, ∀ n, h i n ≠ ⊥) :
    ⨆ n : ℕ, ∑ i ∈ s, h i n = ∑ i ∈ s, ⨆ n : ℕ, h i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hmon_a : Monotone (h a) := hmono a (Finset.mem_insert_self a t)
    have hmon_t : Monotone (fun n ↦ ∑ i ∈ t, h i n) := fun m n hmn ↦
      Finset.sum_le_sum fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi) hmn
    have hbot_a : ∀ n, h a n ≠ ⊥ := hbot a (Finset.mem_insert_self a t)
    have hbot_t : ∀ n, (∑ i ∈ t, h i n) ≠ ⊥ := fun n ↦
      finset_sum_ne_bot_ereal t fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) n
    rw [iSup_add_monotone_ereal hmon_a hmon_t hbot_a hbot_t,
      ih (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))]

private lemma freeEnergy_truncInteraction_le {S : Type*} [MeasurableSpace S] {N : ℕ}
    (α : ProbabilityMeasure S) (W : InteractionFamily S N) (L : ℕ)
    (ν : ProbabilityMeasure S) :
    freeEnergy α (truncInteraction W L) ν ≤ freeEnergy α W ν := by
  by_cases hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν
  · have hdom' : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L) ν :=
      ⟨hdom.1, (hasIntegrableNegPart_truncInteraction_iff W L ν).2 hdom.2⟩
    rw [freeEnergy_of_lt_top hdom'.1 hdom'.2, freeEnergy_of_lt_top hdom.1 hdom.2]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [macroscopicInteraction_def, macroscopicInteraction_def]
    simp_rw [potNeg_truncInteraction]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono (potPos_truncInteraction_le W L k))) le_rfl
  · rw [freeEnergy_of_not hdom]; exact le_top

private lemma freeEnergy_truncInteraction_mono {S : Type*} [MeasurableSpace S] {N : ℕ}
    (α : ProbabilityMeasure S) (W : InteractionFamily S N) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (ν : ProbabilityMeasure S) :
    freeEnergy α (truncInteraction W L₁) ν ≤ freeEnergy α (truncInteraction W L₂) ν := by
  by_cases hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν
  · have h1 : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L₁) ν :=
      ⟨hdom.1, (hasIntegrableNegPart_truncInteraction_iff W L₁ ν).2 hdom.2⟩
    have h2 : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L₂) ν :=
      ⟨hdom.1, (hasIntegrableNegPart_truncInteraction_iff W L₂ ν).2 hdom.2⟩
    rw [freeEnergy_of_lt_top h1.1 h1.2, freeEnergy_of_lt_top h2.1 h2.2]
    exact add_le_add le_rfl
      (Finset.sum_le_sum fun k _ ↦ macroscopicInteraction_truncInteraction_mono W hL k ν)
  · have h1 : ¬(klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L₁) ν) := by
      simpa only [hasIntegrableNegPart_truncInteraction_iff] using hdom
    have h2 : ¬(klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L₂) ν) := by
      simpa only [hasIntegrableNegPart_truncInteraction_iff] using hdom
    rw [freeEnergy_of_not h1, freeEnergy_of_not h2]

private lemma iSup_freeEnergy_truncInteraction {S : Type*} [MeasurableSpace S] {N : ℕ}
    (α : ProbabilityMeasure S) {W : InteractionFamily S N}
    (hW_meas : ∀ k, Measurable (W k)) (ν : ProbabilityMeasure S) :
    ⨆ L : ℕ, freeEnergy α (truncInteraction W L) ν = freeEnergy α W ν := by
  by_cases hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν
  · have hdomL (L : ℕ) : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L) ν :=
      ⟨hdom.1, (hasIntegrableNegPart_truncInteraction_iff W L ν).2 hdom.2⟩
    simp_rw [fun L ↦ freeEnergy_of_lt_top (hdomL L).1 (hdomL L).2,
      freeEnergy_of_lt_top hdom.1 hdom.2]
    have hadd : (⨆ L : ℕ, ((klDiv (ν : Measure S) (α : Measure S) : EReal) +
          ∑ k : Finset.Icc 2 N, macroscopicInteraction (truncInteraction W L k) ν)) =
        (klDiv (ν : Measure S) (α : Measure S) : EReal) +
          ⨆ L : ℕ, ∑ k : Finset.Icc 2 N, macroscopicInteraction (truncInteraction W L k) ν := by
      lift klDiv (ν : Measure S) (α : Measure S) to ℝ≥0 using hdom.1.ne with d
      rw [EReal.coe_nnreal_eq_coe_real, EReal.add_iSup_coe]
    rw [hadd, iSup_finsetSum_monotone_ereal _
      (fun k L ↦ macroscopicInteraction (truncInteraction W L k) ν)
      (fun k _ _ _ hL ↦ macroscopicInteraction_truncInteraction_mono W hL k ν)
      (fun k _ L ↦ macroscopicInteraction_ne_bot _ ν)]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ iSup_macroscopicInteraction_truncInteraction hW_meas k ν
  · have hnotL (L : ℕ) : ¬(klDiv (ν : Measure S) (α : Measure S) < ∞ ∧
        HasIntegrableNegPart (truncInteraction W L) ν) := by
      simpa only [hasIntegrableNegPart_truncInteraction_iff] using hdom
    simp_rw [fun L ↦ freeEnergy_of_not (hnotL L), freeEnergy_of_not hdom]
    simp

/-- **Inf-compactness of the free energy `H_W`** (Theorem 2.4, `main.tex:322`, `689`): under
Assumption `(A1)`, `freeEnergy α W` is lower semicontinuous and has compact sublevel sets
`{ν | freeEnergy α W ν ≤ b}` for every `b ≠ ⊤` in `ProbabilityMeasure S`. -/
theorem isInfCompact_freeEnergy {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    LowerSemicontinuous (freeEnergy α W) ∧
      ∀ b : EReal, b ≠ ⊤ → IsCompact {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} := by
  have hsub (b : EReal) (hb : b ≠ ⊤) :
      IsClosed {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} ∧
        IsCompact {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} := by
    have heq : {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} =
        ⋂ L : ℕ, {ν : ProbabilityMeasure S | freeEnergy α (truncInteraction W L) ν ≤ b} := by
      ext ν
      simp only [mem_ofPred_eq, mem_iInter, ← iSup_freeEnergy_truncInteraction α hA1.measurable ν,
        iSup_le_iff]
    have hstep (L : ℕ) := step1_upperBounded hN α (interactionHypothesisA1_truncInteraction hA1 L)
      (L : ℝ) (truncInteraction_le_coe W L)
    have hclosed : IsClosed {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} := by
      rw [heq]
      exact isClosed_iInter fun L ↦ (hstep L).2.2.1.1.isClosed_preimage b
    have hcomp0 :
        IsCompact {ν : ProbabilityMeasure S | freeEnergy α (truncInteraction W 0) ν ≤ b} :=
      (hstep 0).2.2.1.2 b hb
    have hsub0 : {ν : ProbabilityMeasure S | freeEnergy α W ν ≤ b} ⊆
        {ν : ProbabilityMeasure S | freeEnergy α (truncInteraction W 0) ν ≤ b} := by
      rw [heq]; exact iInter_subset _ 0
    exact ⟨hclosed, hcomp0.of_isClosed_subset hclosed hsub0⟩
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun b ↦ ?_, fun b hb ↦ (hsub b hb).2⟩
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  · exact (hsub b hb).1

/-- **Finiteness of the minimal free energy Eq. (2.11)** (`main.tex:323–325`): under
Assumption `(A1)`, `-∞ < inf_{μ ∈ M_1(S)} H_W(μ) < +∞`. -/
theorem sInf_freeEnergy_ne_bot_ne_top {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    sInf (Set.range (freeEnergy α W)) ≠ ⊥ ∧ sInf (Set.range (freeEnergy α W)) ≠ ⊤ := by
  have hbot0 : sInf (Set.range (freeEnergy α (truncInteraction W 0))) ≠ ⊥ :=
    (step1_upperBounded hN α (interactionHypothesisA1_truncInteraction hA1 0) ((0 : ℕ) : ℝ)
      (truncInteraction_le_coe W 0)).1.1
  have hle : sInf (Set.range (freeEnergy α (truncInteraction W 0))) ≤
      sInf (Set.range (freeEnergy α W)) :=
    le_sInf fun _ ⟨ν, hν⟩ ↦ hν ▸ (sInf_le (Set.mem_range_self ν)).trans
      (freeEnergy_truncInteraction_le α W 0 ν)
  exact ⟨fun hbot ↦ hbot0 (le_bot_iff.1 (hle.trans_eq hbot)), (sInf_freeEnergy_lt_top hA1).ne⟩

private lemma iSup_biInf_freeEnergy_truncInteraction {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    {F : Set (ProbabilityMeasure S)} (hF : IsClosed F) :
    ⨆ L : ℕ, (⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν) = ⨅ ν ∈ F, freeEnergy α W ν := by
  refine le_antisymm (iSup_le fun L ↦ iInf₂_mono fun ν _ ↦
    freeEnergy_truncInteraction_le α W L ν) ?_
  let S_inf : EReal := ⨆ L : ℕ, (⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν)
  rcases eq_or_ne S_inf ⊤ with hS_top | hS_top
  · rw [show (⨆ L : ℕ, ⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν) = ⊤ from hS_top]
    exact le_top
  have hS_bot : S_inf ≠ ⊥ := by
    have hbot0 : sInf (Set.range (freeEnergy α (truncInteraction W 0))) ≠ ⊥ :=
      (step1_upperBounded hN α (interactionHypothesisA1_truncInteraction hA1 0) ((0 : ℕ) : ℝ)
        (truncInteraction_le_coe W 0)).1.1
    have hle : sInf (Set.range (freeEnergy α (truncInteraction W 0))) ≤ S_inf :=
      (le_iInf₂ fun ν _ ↦ sInf_le (Set.mem_range_self ν)).trans
        (le_iSup (fun L ↦ ⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν) 0)
    intro hbot
    exact hbot0 (le_bot_iff.1 (hle.trans_eq hbot))
  lift S_inf to ℝ using ⟨hS_top, hS_bot⟩ with s hs
  have hs' : (s : EReal) = ⨆ L : ℕ, ⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν := hs
  have hle_coe : ∀ r : ℝ, s < r → (⨅ ν ∈ F, freeEnergy α W ν) ≤ (r : EReal) := fun r hr ↦ by
    let K : ℕ → Set (ProbabilityMeasure S) := fun L ↦
      F ∩ {ν : ProbabilityMeasure S | freeEnergy α (truncInteraction W L) ν ≤ (r : EReal)}
    have hstep (L : ℕ) := step1_upperBounded hN α (interactionHypothesisA1_truncInteraction hA1 L)
      (L : ℝ) (truncInteraction_le_coe W L)
    have hK_anti : ∀ L : ℕ, K (L + 1) ⊆ K L := fun L ν ⟨hνF, hνle⟩ ↦
      ⟨hνF, (freeEnergy_truncInteraction_mono α W (Nat.le_succ L) ν).trans hνle⟩
    have hK_ne : ∀ L : ℕ, (K L).Nonempty := fun L ↦ by
      have hlt : (⨅ ν ∈ F, freeEnergy α (truncInteraction W L) ν) < (r : EReal) :=
        (le_iSup (fun M ↦ ⨅ ν ∈ F, freeEnergy α (truncInteraction W M) ν) L).trans_lt
          (by rw [← hs']; exact EReal.coe_lt_coe_iff.2 hr)
      rw [iInf_lt_iff] at hlt
      obtain ⟨ν, hν⟩ := hlt
      rw [iInf_lt_iff] at hν
      obtain ⟨hνF, hν_lt⟩ := hν
      exact ⟨ν, hνF, hν_lt.le⟩
    have hK0_comp : IsCompact (K 0) :=
      ((hstep 0).2.2.1.2 (r : EReal) (EReal.coe_ne_top r)).inter_left hF
    have hK_closed : ∀ L : ℕ, IsClosed (K L) := fun L ↦
      hF.inter ((hstep L).2.2.1.1.isClosed_preimage (r : EReal))
    obtain ⟨ν₀, hν₀⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti hK_ne
        hK0_comp hK_closed
    have hν₀F : ν₀ ∈ F := (mem_iInter.1 hν₀ 0).1
    have hν₀_le : freeEnergy α W ν₀ ≤ (r : EReal) := by
      rw [← iSup_freeEnergy_truncInteraction α hA1.measurable ν₀]
      exact iSup_le fun L ↦ (mem_iInter.1 hν₀ L).2
    exact (iInf₂_le ν₀ hν₀F).trans hν₀_le
  rcases eq_or_ne (⨅ ν ∈ F, freeEnergy α W ν) ⊤ with htop | htop
  · exfalso
    have h1 := hle_coe (s + 1) (by linarith)
    rw [htop] at h1
    exact not_top_lt (h1.trans_lt (EReal.coe_lt_top (s + 1)))
  · have hbot : (⨅ ν ∈ F, freeEnergy α W ν) ≠ ⊥ := fun hbot ↦ by
      have h0 : sInf (Set.range (freeEnergy α W)) ≤ ⨅ ν ∈ F, freeEnergy α W ν :=
        le_iInf₂ fun ν _ ↦ sInf_le (Set.mem_range_self ν)
      exact (sInf_freeEnergy_ne_bot_ne_top hN α hA1).1 (le_bot_iff.1 (h0.trans_eq hbot))
    lift ⨅ ν ∈ F, freeEnergy α W ν to ℝ using ⟨htop, hbot⟩ with u hu
    rw [← hs', EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hle_coe (s + ε) (by linarith)
    rw [EReal.coe_le_coe_iff] at h
    exact h.trans (by linarith)

/-- **Closed-set unnormalized Gibbs upper bound Eq. (3.29)** (`main.tex:702`): for every
closed set `F ⊆ ProbabilityMeasure S`, the scaled logarithmic `limsup` of
`gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n F` is at most `-⨅ ν ∈ F, freeEnergy α W ν`. -/
theorem limsup_gibbsUnnormalizedEmpiricalLaw_closed_le {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    {F : Set (ProbabilityMeasure S)} (hF : IsClosed F) :
    limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n F)) atTop ≤
      -(⨅ ν ∈ F, freeEnergy α W ν) := by
  rw [← iSup_biInf_freeEnergy_truncInteraction hN α hA1 hF, EReal.neg_iSup]
  refine le_iInf fun L ↦ ?_
  have hstepL := (step1_upperBounded hN α (interactionHypothesisA1_truncInteraction hA1 L)
    (L : ℝ) (truncInteraction_le_coe W L)).2.2.2 F hF
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)) hstepL
  refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
    (EReal.coe_nonneg.2 (gibbsSpeed N n).coe_nonneg)
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  rw [gibbsUnnormalizedEmpiricalLaw_eq_map, gibbsUnnormalizedEmpiricalLaw_eq_map,
    Measure.map_apply measurable_empiricalMeasureOfFintype hF.measurableSet,
    Measure.map_apply measurable_empiricalMeasureOfFintype hF.measurableSet,
    gibbsUnnormalizedMeasure_def, gibbsUnnormalizedMeasure_def,
    withDensity_apply _ (measurable_empiricalMeasureOfFintype hF.measurableSet),
    withDensity_apply _ (measurable_empiricalMeasureOfFintype hF.measurableSet)]
  refine setLIntegral_mono' (measurable_empiricalMeasureOfFintype hF.measurableSet) fun x _ ↦ ?_
  refine EReal.exp_monotone ?_
  rw [neg_mul, neg_mul, EReal.neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (Nat.cast_nonneg n.1))
  rw [interactionUStatSum_def, interactionUStatSum_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [erealUStat_def, erealUStat_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
    truncInteraction_le W L k (x ∘ e)) (EReal.coe_nonneg.2 (by positivity))

/-- **Partition-function logarithmic asymptotic Eq. (3.30)** (`main.tex:710–713`,
`{n : ℕ // N ≤ n}`-indexed form): `n⁻¹ log \widetilde{Z}_n → -inf_{μ ∈ M_1(S)} H_W(μ)` in `EReal`
under Assumption `(A1)`. -/
theorem tendsto_gibbsPartitionFun {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    Tendsto (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop
      (𝓝 (-sInf (Set.range (freeEnergy α W)))) := by
  have hlaw : ∀ n : {n : ℕ // N ≤ n},
      gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n Set.univ =
        gibbsPartitionFun (α : Measure S) W n.1 := fun n ↦ by
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    rw [gibbsUnnormalizedEmpiricalLaw_eq_map,
      Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ,
      Set.preimage_univ, gibbsPartitionFun_def]
  have hbi : (⨅ ν ∈ (Set.univ : Set (ProbabilityMeasure S)), freeEnergy α W ν) =
      sInf (Set.range (freeEnergy α W)) := by simp [sInf_range]
  have hsup : limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop ≤
      -sInf (Set.range (freeEnergy α W)) := by
    have hu := limsup_gibbsUnnormalizedEmpiricalLaw_closed_le hN α hA1 isClosed_univ
    simp_rw [hlaw] at hu
    rwa [hbi] at hu
  have hinf := liminf_gibbsPartitionFun_ge_sInf_range hN α hA1.ne_bot hA1.measurable
  have hle : liminf (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop ≤
      limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
        ENNReal.log (gibbsPartitionFun (α : Measure S) W n.1)) atTop := liminf_le_limsup
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hle.trans hsup) hinf)
    (le_antisymm hsup (hinf.trans hle))

/-- **`ℕ`-indexed form of Eq. (3.30)** at speed `natInvSpeed`. -/
theorem tendsto_gibbsPartitionFun_natInvSpeed {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    Tendsto (fun n : ℕ ↦ ((natInvSpeed n : ℝ) : EReal) *
      ENNReal.log (gibbsPartitionFun (α : Measure S) W n)) atTop
      (𝓝 (-sInf (Set.range (freeEnergy α W)))) := by
  have hsub := tendsto_gibbsPartitionFun hN α hA1
  rw [← map_val_atTop_subtype N, tendsto_map'_iff]
  refine hsub.congr fun n ↦ ?_
  simp only [Function.comp_apply, natInvSpeed_apply, gibbsSpeed_apply]

/-- **Real-valued form of Eq. (3.30)**:
`((n : ℝ)⁻¹ * Real.log (gibbsPartitionFun (α : Measure S) W n).toReal) → -(sInf ...).toReal`. -/
theorem tendsto_inv_mul_log_toReal_gibbsPartitionFun {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (gibbsPartitionFun (α : Measure S) W n).toReal)
      atTop (𝓝 (-(sInf (Set.range (freeEnergy α W))).toReal)) := by
  obtain ⟨hbot, htop⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  have ht := tendsto_gibbsPartitionFun_natInvSpeed hN α hA1
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg] at ht
  refine EReal.tendsto_coe.1 (ht.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_))
  have hZ0 := gibbsPartitionFun_ne_zero hA1 n
  have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 hn
  rw [natInvSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, ENNReal.log_pos_real hZ0 hZtop,
    ← EReal.coe_mul]

/-- **Goodness of `I_W`** (Theorem 2.4, Eq. (2.12), `main.tex:326–327`): under Assumption
`(A1)`, `gibbsRateFunction α W` is a good rate function on `ProbabilityMeasure S`. -/
theorem isGoodRateFunction_gibbsRateFunction {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    IsGoodRateFunction (gibbsRateFunction α W) := by
  obtain ⟨hbot, htop⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  obtain ⟨_, hcomp⟩ := isInfCompact_freeEnergy hN α hA1
  have hsub (b : ℝ≥0∞) (hb : b ≠ ∞) :
      {ν : ProbabilityMeasure S | gibbsRateFunction α W ν ≤ b} =
        {ν : ProbabilityMeasure S | freeEnergy α W ν ≤
          ((b.toReal + (sInf (Set.range (freeEnergy α W))).toReal : ℝ) : EReal)} := by
    have hcoe (ν : ProbabilityMeasure S) :
        (gibbsRateFunction α W ν : EReal) =
          freeEnergy α W ν - sInf (Set.range (freeEnergy α W)) :=
      coe_gibbsRateFunction hbot htop ν
    lift b to ℝ≥0 using hb with r
    lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
    ext ν
    simp only [mem_ofPred_eq, EReal.toReal_coe]
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hcoe ν, EReal.coe_nnreal_eq_coe_real,
      ENNReal.coe_toReal]
    constructor
    · intro h
      have h' := add_le_add h (le_refl (c : EReal))
      rwa [EReal.sub_add_cancel, ← EReal.coe_add] at h'
    · intro h
      rw [EReal.coe_add] at h
      have h' := EReal.sub_le_sub h (le_refl (c : EReal))
      rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right] at h'
      exact h'
  have hsub_comp (b : ℝ≥0∞) (hb : b ≠ ∞) :
      IsCompact {ν : ProbabilityMeasure S | gibbsRateFunction α W ν ≤ b} := by
    rw [hsub b hb]
    exact hcomp _ (EReal.coe_ne_top _)
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun b ↦ ?_, hsub_comp⟩
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  · exact (hsub_comp b hb).isClosed

private lemma liminf_sub_tendsto_coe {ι : Type*} {l : Filter ι} {u : ι → EReal}
    {v : ι → ℝ} {a : ℝ} (hv : Tendsto v l (𝓝 a)) :
    liminf (fun i ↦ u i - (v i : EReal)) l = liminf u l - (a : EReal) := by
  have h1 : ∀ ε : ℝ, 0 < ε → liminf u l - ((a + ε : ℝ) : EReal) ≤
      liminf (fun i ↦ u i - (v i : EReal)) l := fun ε hε ↦ by
    have hev : ∀ᶠ i in l, u i - ((a + ε : ℝ) : EReal) ≤ u i - (v i : EReal) :=
      (hv.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))).mono fun i hi ↦
        EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 hi.le)
    have hiso : liminf u l - ((a + ε : ℝ) : EReal) =
        liminf (fun i ↦ u i - ((a + ε : ℝ) : EReal)) l := by
      simpa only [EReal.subRightCoeOrderIso_apply] using
        OrderIso.liminf_apply (EReal.subRightCoeOrderIso (a + ε)) (u := u) (f := l)
    exact hiso.trans_le (liminf_le_liminf hev)
  have h2 : ∀ ε : ℝ, 0 < ε → liminf (fun i ↦ u i - (v i : EReal)) l ≤
      liminf u l - ((a - ε : ℝ) : EReal) := fun ε hε ↦ by
    have hev : ∀ᶠ i in l, u i - (v i : EReal) ≤ u i - ((a - ε : ℝ) : EReal) :=
      (hv.eventually (lt_mem_nhds (sub_lt_self a hε))).mono fun i hi ↦
        EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 hi.le)
    have hiso : liminf (fun i ↦ u i - ((a - ε : ℝ) : EReal)) l =
        liminf u l - ((a - ε : ℝ) : EReal) := by
      simpa only [EReal.subRightCoeOrderIso_apply] using
        (OrderIso.liminf_apply (EReal.subRightCoeOrderIso (a - ε)) (u := u) (f := l)).symm
    exact (liminf_le_liminf hev).trans_eq hiso
  rcases eq_or_ne (liminf u l) ⊤ with hu_top | hu_top
  · have h := h1 1 zero_lt_one
    rw [hu_top, EReal.top_sub_coe] at h ⊢
    exact le_antisymm le_top h
  · rcases eq_or_ne (liminf u l) ⊥ with hu_bot | hu_bot
    · have h := h2 1 zero_lt_one
      rw [hu_bot, EReal.bot_sub] at h
      rw [hu_bot, EReal.bot_sub]
      exact le_bot_iff.1 h
    · lift liminf u l to ℝ using ⟨hu_top, hu_bot⟩ with r hr
      have hy_top : liminf (fun i ↦ u i - (v i : EReal)) l ≠ ⊤ := fun ht ↦ by
        have h := h2 1 zero_lt_one
        rw [ht, ← EReal.coe_sub] at h
        exact not_top_lt (h.trans_lt (EReal.coe_lt_top _))
      have hy_bot : liminf (fun i ↦ u i - (v i : EReal)) l ≠ ⊥ := fun hb ↦ by
        have h := h1 1 zero_lt_one
        rw [hb, ← EReal.coe_sub] at h
        exact not_lt_bot ((EReal.bot_lt_coe _).trans_le h)
      lift liminf (fun i ↦ u i - (v i : EReal)) l to ℝ using ⟨hy_top, hy_bot⟩ with y hy
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
      have hy1 : y ≤ r - a := le_of_forall_pos_le_add fun ε hε ↦ by
        have h := h2 ε hε
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        linarith
      have hy2 : r - a ≤ y := le_of_forall_pos_le_add fun ε hε ↦ by
        have h := h1 ε hε
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        linarith
      exact le_antisymm hy1 hy2

private lemma limsup_sub_tendsto_coe {ι : Type*} {l : Filter ι} {u : ι → EReal}
    {v : ι → ℝ} {a : ℝ} (hv : Tendsto v l (𝓝 a)) :
    limsup (fun i ↦ u i - (v i : EReal)) l = limsup u l - (a : EReal) := by
  have h1 : ∀ ε : ℝ, 0 < ε → limsup u l - ((a + ε : ℝ) : EReal) ≤
      limsup (fun i ↦ u i - (v i : EReal)) l := fun ε hε ↦ by
    have hev : ∀ᶠ i in l, u i - ((a + ε : ℝ) : EReal) ≤ u i - (v i : EReal) :=
      (hv.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))).mono fun i hi ↦
        EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 hi.le)
    have hiso : limsup u l - ((a + ε : ℝ) : EReal) =
        limsup (fun i ↦ u i - ((a + ε : ℝ) : EReal)) l := by
      simpa only [EReal.subRightCoeOrderIso_apply] using
        OrderIso.limsup_apply (EReal.subRightCoeOrderIso (a + ε)) (u := u) (f := l)
    exact hiso.trans_le (limsup_le_limsup hev)
  have h2 : ∀ ε : ℝ, 0 < ε → limsup (fun i ↦ u i - (v i : EReal)) l ≤
      limsup u l - ((a - ε : ℝ) : EReal) := fun ε hε ↦ by
    have hev : ∀ᶠ i in l, u i - (v i : EReal) ≤ u i - ((a - ε : ℝ) : EReal) :=
      (hv.eventually (lt_mem_nhds (sub_lt_self a hε))).mono fun i hi ↦
        EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 hi.le)
    have hiso : limsup (fun i ↦ u i - ((a - ε : ℝ) : EReal)) l =
        limsup u l - ((a - ε : ℝ) : EReal) := by
      simpa only [EReal.subRightCoeOrderIso_apply] using
        (OrderIso.limsup_apply (EReal.subRightCoeOrderIso (a - ε)) (u := u) (f := l)).symm
    exact (limsup_le_limsup hev).trans_eq hiso
  rcases eq_or_ne (limsup u l) ⊤ with hu_top | hu_top
  · have h := h1 1 zero_lt_one
    rw [hu_top, EReal.top_sub_coe] at h ⊢
    exact le_antisymm le_top h
  · rcases eq_or_ne (limsup u l) ⊥ with hu_bot | hu_bot
    · have h := h2 1 zero_lt_one
      rw [hu_bot, EReal.bot_sub] at h
      rw [hu_bot, EReal.bot_sub]
      exact le_bot_iff.1 h
    · lift limsup u l to ℝ using ⟨hu_top, hu_bot⟩ with r hr
      have hy_top : limsup (fun i ↦ u i - (v i : EReal)) l ≠ ⊤ := fun ht ↦ by
        have h := h2 1 zero_lt_one
        rw [ht, ← EReal.coe_sub] at h
        exact not_top_lt (h.trans_lt (EReal.coe_lt_top _))
      have hy_bot : limsup (fun i ↦ u i - (v i : EReal)) l ≠ ⊥ := fun hb ↦ by
        have h := h1 1 zero_lt_one
        rw [hb, ← EReal.coe_sub] at h
        exact not_lt_bot ((EReal.bot_lt_coe _).trans_le h)
      lift limsup (fun i ↦ u i - (v i : EReal)) l to ℝ using ⟨hy_top, hy_bot⟩ with y hy
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
      have hy1 : y ≤ r - a := le_of_forall_pos_le_add fun ε hε ↦ by
        have h := h2 ε hε
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        linarith
      have hy2 : r - a ≤ y := le_of_forall_pos_le_add fun ε hε ↦ by
        have h := h1 ε hε
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        linarith
      exact le_antisymm hy1 hy2

private lemma hasLDP_congr_measure' {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ₁ μ₂ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : ∀ᶠ i in l, μ₁ i = μ₂ i) (hLDP : HasLDP l ε μ₁ I) : HasLDP l ε μ₂ I := by
  rw [hasLDP_iff_sInf_image] at hLDP ⊢
  refine ⟨hLDP.1, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₁ i G)) =ᶠ[l]
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₂ i G) :=
      h.mono fun i hi ↦ by dsimp only; rw [hi]
    exact (hLDP.2.1 G hG).trans_eq (liminf_congr hEq)
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₁ i F)) =ᶠ[l]
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ₂ i F) :=
      h.mono fun i hi ↦ by dsimp only; rw [hi]
    exact (limsup_congr hEq).symm.trans_le (hLDP.2.2 F hF)

/-- **Theorem 2.4 (`main.tex:322–327`, `{n : ℕ // N ≤ n}`-indexed form)**:
under Assumption `(A1)`, `gibbsEmpiricalLaw (α : Measure S) W` satisfies the weak-topology LDP on
`ProbabilityMeasure S` at speed `gibbsSpeed N` with good rate function `gibbsRateFunction α W`. -/
theorem hasLDP_gibbsEmpiricalLaw {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    HasLDP atTop (gibbsSpeed N) (gibbsEmpiricalLaw (α : Measure S) W) (gibbsRateFunction α W) ∧
      IsGoodRateFunction (gibbsRateFunction α W) := by
  have hgood := isGoodRateFunction_gibbsRateFunction hN α hA1
  obtain ⟨hbot, htop⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  have hcoe_raw (ν : ProbabilityMeasure S) :
      (gibbsRateFunction α W ν : EReal) =
        freeEnergy α W ν - sInf (Set.range (freeEnergy α W)) :=
    coe_gibbsRateFunction hbot htop ν
  lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
  have hcoe (ν : ProbabilityMeasure S) :
      (gibbsRateFunction α W ν : EReal) = freeEnergy α W ν - (c : EReal) := hcoe_raw ν
  have hZ_lim : Tendsto (fun n : {n : ℕ // N ≤ n} ↦
      (n.1 : ℝ)⁻¹ * Real.log (gibbsPartitionFun (α : Measure S) W n.1).toReal) atTop (𝓝 (-c)) := by
    have h1 := (tendsto_inv_mul_log_toReal_gibbsPartitionFun hN α hA1).comp
      (map_val_atTop_subtype N).le
    simpa only [← hc, EReal.toReal_coe, Function.comp_def] using h1
  have hdecomp (A : Set (ProbabilityMeasure S)) :
      (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (gibbsEmpiricalLaw (α : Measure S) W n A)) =
        fun n : {n : ℕ // N ≤ n} ↦
          ((gibbsSpeed N n : ℝ) : EReal) *
            ENNReal.log (gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n A) -
          (((n.1 : ℝ)⁻¹ * Real.log (gibbsPartitionFun (α : Measure S) W n.1).toReal : ℝ) :
            EReal) := by
    ext n
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    have hZ0 := gibbsPartitionFun_ne_zero hA1 n.1
    have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 n.2
    have hlaw : gibbsEmpiricalLaw (α : Measure S) W n A =
        (gibbsPartitionFun (α : Measure S) W n.1)⁻¹ *
          gibbsUnnormalizedEmpiricalLaw (α : Measure S) W n A := by
      rw [gibbsEmpiricalLaw_eq_map, gibbsUnnormalizedEmpiricalLaw_eq_map,
        gibbsMeasure_eq_inv_smul hZ0 hZtop,
        Measure.map_smul _ measurable_empiricalMeasureOfFintype.aemeasurable,
        smul_apply, smul_eq_mul]
    rw [hlaw, ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_pos_real hZ0 hZtop,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (gibbsSpeed N n).coe_nonneg)
        (EReal.coe_ne_top _),
      gibbsSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, mul_neg, ← EReal.coe_mul,
      add_comm, ← sub_eq_add_neg]
  have hsInf_eq (A : Set (ProbabilityMeasure S)) :
      -(↑(sInf (gibbsRateFunction α W '' A)) : EReal) = -(⨅ ν ∈ A, freeEnergy α W ν) - (-c) := by
    rw [sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf, hcoe, sub_eq_add_neg, ← EReal.coe_neg,
      ← EReal.iInf_add_coe _ (-c)]
    rw [EReal.neg_add (.inr (EReal.coe_ne_top (-c))) (.inr (EReal.coe_ne_bot (-c))),
      sub_eq_add_neg, ← EReal.coe_neg]
  rw [hasLDP_and_isGoodRateFunction_iff, hasLDPLowerBound_def, hasLDPUpperBound_def]
  refine ⟨fun G hG ↦ ?_, fun F hF ↦ ?_, hgood⟩
  · rw [hsInf_eq G, hdecomp G, liminf_sub_tendsto_coe hZ_lim]
    exact EReal.sub_le_sub (liminf_gibbsUnnormalizedEmpiricalLaw_open_ge_biInf hN α hA1.ne_bot
      hA1.measurable hG) le_rfl
  · rw [hsInf_eq F, hdecomp F, limsup_sub_tendsto_coe hZ_lim]
    exact EReal.sub_le_sub (limsup_gibbsUnnormalizedEmpiricalLaw_closed_le hN α hA1 hF) le_rfl

/-- **Theorem 2.4 (`ℕ`-indexed form)** at speed `natInvSpeed`. -/
theorem hasLDP_gibbsEmpiricalLaw_natInvSpeed {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
      if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
        (gibbsMeasure (α : Measure S) W n).map empiricalMeasureOfFintype
      else 0) (gibbsRateFunction α W) ∧
      IsGoodRateFunction (gibbsRateFunction α W) := by
  obtain ⟨hldp, hgood⟩ := hasLDP_gibbsEmpiricalLaw hN α hA1
  refine ⟨?_, hgood⟩
  rw [← hasLDP_gibbsSpeed_iff_natInvSpeed]
  · exact hldp
  · intro n hn
    have hpos : 0 < n := (by omega : 0 < N).trans_le hn
    let : NeZero n := ⟨hpos.ne'⟩
    simp [hpos]

/-- **Theorem 2.4** in terms of the raw confining Gibbs measure Eq. (1.3):
for a `σ`-finite measure `m`, measurable confinement `V : S → EReal` with `∀ x, V x ≠ ⊥` and
`0 < C < ∞`, and `α = confiningProbMeasure m V hC0 hCtop` satisfying `(A1)`, the empirical
measure under `rawGibbsMeasure m V W n` satisfies the weak-topology LDP with good rate
`gibbsRateFunction α W`. -/
theorem hasLDP_rawGibbsEmpiricalLaw_natInvSpeed {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : Measure S) [SigmaFinite m] {V : S → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞)
    {N : ℕ} (hN : 2 ≤ N) {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 (confiningProbMeasure m V hC0 hCtop) W) :
    HasLDP atTop natInvSpeed (fun n : ℕ ↦
      if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
        (rawGibbsMeasure m V W n).map empiricalMeasureOfFintype
      else 0) (gibbsRateFunction (confiningProbMeasure m V hC0 hCtop) W) ∧
      IsGoodRateFunction (gibbsRateFunction (confiningProbMeasure m V hC0 hCtop) W) := by
  obtain ⟨hldp, hgood⟩ := hasLDP_gibbsEmpiricalLaw_natInvSpeed hN _ hA1
  refine ⟨hasLDP_congr_measure' ((eventually_ge_atTop N).mono fun n hn ↦ ?_) hldp, hgood⟩
  have hpos : 0 < n := (by omega : 0 < N).trans_le hn
  let : NeZero n := ⟨hpos.ne'⟩
  simp only [hpos, ↓reduceDIte]
  rw [rawGibbsMeasure_eq_gibbsMeasure m hV_bot hV_meas hA1.ne_bot hA1.measurable hC0 hCtop
    (gibbsPartitionFun_ne_zero hA1 n) (gibbsPartitionFun_ne_top_of_le hN hA1 hn)]

end Step2General

end Papers.arxiv_1804_02071
