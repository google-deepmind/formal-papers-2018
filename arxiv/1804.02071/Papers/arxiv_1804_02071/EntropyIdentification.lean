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
public import Papers.arxiv_1804_02071.MainTheorem
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.Resampling.Subsampling
import Mathlib.Data.EReal.BigOperators
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Relative-Entropy Identification Eq. (2.13) and Free-Energy Minimizer Attainment

Formalization of the relative-entropy rate-function identification Eq. (2.13) of Theorem 2.4
(`main.tex:328–331`), Section 3.4 Step 3 (`main.tex:716–725`), and the minimizer-existence
observation of Remark 2.7 (`main.tex:350`) for Wei Liu and Liming Wu,
*Large deviations for empirical measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`).

## Main declarations

- `inv_mul_klDiv_pi_gibbsMeasure_eq`: for any `ν ≪ α` with `HasIntegrableNegPart W ν` and every
  `n ≥ N`, exact `EReal` identity `n⁻¹ * klDiv ν^{⊗ n} P_n = freeEnergy α W ν + n⁻¹ * log Z_n`
  (holding both when `freeEnergy α W ν < ⊤` and as `⊤ = ⊤` when `freeEnergy α W ν = ⊤`).
- `tendsto_inv_mul_klDiv_pi_gibbsMeasure`, `tendsto_ennreal_inv_mul_klDiv_pi_gibbsMeasure`,
  `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure`: convergence
  `n⁻¹ H(ν^{⊗ n} | P_n) → I_W(ν)` (Eq. (2.13)).
- `exists_isMin_freeEnergy`: existence of a minimizer `ν_*` of `freeEnergy α W` with
  `gibbsRateFunction α W ν_* = 0` (Remark 2.7).

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Sections 2.2 & 3.4):
- Theorem 2.4 (Eq. (2.13), `main.tex:328–331`) and Section 3.4 Step 3 (`main.tex:716–725`):
  `inv_mul_klDiv_pi_gibbsMeasure_eq`, `tendsto_inv_mul_klDiv_pi_gibbsMeasure`,
  `tendsto_ennreal_inv_mul_klDiv_pi_gibbsMeasure`,
  `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure`.
- Remark 2.7 (`main.tex:350`): `exists_isMin_freeEnergy`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal

private lemma integrable_max_neg_llr_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    Integrable (fun x ↦ max (-llr μ ν x) 0) μ := by
  have hm : Measurable (fun x ↦ max (-llr μ ν x) 0) :=
    (measurable_llr μ ν).neg.max measurable_const
  have hlt : ∫⁻ x, ENNReal.ofReal (max (-llr μ ν x) 0) ∂μ < ∞ := by
    have hpt (x : Ω) : (μ.rnDeriv ν x).toReal * max (-llr μ ν x) 0 ≤ 1 := by
      set r : ℝ := (μ.rnDeriv ν x).toReal
      have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
      rcases le_or_gt r 1 with hr1 | hr1
      · rcases eq_or_lt_of_le hr_nn with hr0 | hr0
        · simp [← hr0]
        · have hkl : 0 ≤ klFun r := klFun_nonneg hr_nn
          rw [klFun_apply] at hkl
          have hlog_np : Real.log r ≤ 0 := Real.log_nonpos hr_nn hr1
          rw [llr_def, max_eq_left (neg_nonneg.2 hlog_np)]
          change r * (-Real.log r) ≤ 1
          linarith
      · have hlog_pos : 0 < Real.log r := Real.log_pos hr1
        have hmax0 : max (-llr μ ν x) 0 = 0 := max_eq_right (neg_nonpos.2 hlog_pos.le)
        rw [hmax0, mul_zero]
        norm_num
    have hrew : ∫⁻ x, ENNReal.ofReal (max (-llr μ ν x) 0) ∂μ =
        ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (max (-llr μ ν x) 0) ∂ν := by
      nth_rw 1 [← Measure.withDensity_rnDeriv_eq μ ν hμν]
      exact lintegral_withDensity_eq_lintegral_mul ν (Measure.measurable_rnDeriv μ ν)
        hm.ennreal_ofReal
    rw [hrew]
    calc ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (max (-llr μ ν x) 0) ∂ν
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂ν := by
          refine lintegral_mono_ae ((Measure.rnDeriv_lt_top μ ν).mono fun x hx ↦ ?_)
          rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hpt x)
      _ < ∞ := by simp
  exact ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).2 hlt⟩

private lemma ae_rnDeriv_ne_zero_and_ne_top' {S : Type*} [MeasurableSpace S]
    {α ν : ProbabilityMeasure S} (hac : (ν : Measure S) ≪ (α : Measure S)) :
    ∀ᵐ y ∂(ν : Measure S),
      (ν : Measure S).rnDeriv (α : Measure S) y ≠ 0 ∧
      (ν : Measure S).rnDeriv (α : Measure S) y ≠ ∞ := by
  let f : S → ℝ≥0∞ := (ν : Measure S).rnDeriv (α : Measure S)
  have hne0 : ∀ᵐ y ∂(ν : Measure S), f y ≠ 0 := by
    rw [ae_iff]; push Not
    have h0 : MeasurableSet {y : S | f y = 0} :=
      (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ h0,
      setLIntegral_congr_fun h0 fun _ hy ↦ hy]; simp
  filter_upwards [hac (Measure.rnDeriv_lt_top (ν : Measure S) (α : Measure S)), hne0]
    with _ h1 h2 using ⟨h2, h1.ne⟩

private lemma smul_withDensity_eq' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ≥0∞)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    c • μ.withDensity f = μ.withDensity (fun x ↦ c * f x) := by
  ext s hs
  simp [smul_apply, withDensity_apply _ hs, lintegral_const_mul c hf]

private lemma ereal_exp_neg_mul_ne_top {N n : ℕ} {S : Type*} {W : InteractionFamily S N}
    (hW_bot : ∀ k y, W k y ≠ ⊥) (x : Fin n → S) :
    EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) ≠ ∞ := by
  rw [Ne, EReal.exp_eq_top_iff]
  have hnbot : ((n : ℝ) : EReal) * interactionUStatSum W x ≠ ⊥ := by
    have hu := interactionUStatSum_ne_bot hW_bot x
    cases hval : interactionUStatSum W x with
    | bot => exact (hu hval).elim
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [EReal.coe_mul_top_of_pos (Nat.cast_pos.2 hn)]; simp
  rw [neg_mul]
  intro htop
  exact hnbot (EReal.neg_eq_top_iff.1 htop)

private lemma ereal_exp_neg_mul_eq_zero_iff {N n : ℕ} (hn_pos : 0 < n) {S : Type*}
    {W : InteractionFamily S N} (x : Fin n → S) :
    EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) = 0 ↔
      interactionUStatSum W x = ⊤ := by
  rw [EReal.exp_eq_zero_iff, neg_mul, EReal.neg_eq_bot_iff]
  cases hval : interactionUStatSum W x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (Nat.cast_pos.2 hn_pos)]
  | coe r =>
    rw [← EReal.coe_mul]
    exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  | top =>
    rw [EReal.coe_mul_top_of_pos (Nat.cast_pos.2 hn_pos)]

private lemma interactionUStatSum_ne_top_iff {N n : ℕ} (hn : N ≤ n) {S : Type*}
    {W : InteractionFamily S N} (hW_bot : ∀ k y, W k y ≠ ⊥) (x : Fin n → S) :
    interactionUStatSum W x ≠ ⊤ ↔
      ∀ (k : Finset.Icc 2 N) (e : Fin k.1 ↪ Fin n), W k (x ∘ e) ≠ ⊤ := by
  constructor
  · intro htop k e hWtop
    have hkN : k.1 ≤ N := (Finset.mem_Icc.1 k.2).2
    have he_card : 0 < Fintype.card (Fin k.1 ↪ Fin n) :=
      Fintype.card_pos_iff.2 ⟨Fin.castLEEmb (hkN.trans hn)⟩
    have hsum_top : (∑ e' : Fin k.1 ↪ Fin n, W k (x ∘ e')) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ (fun e' : Fin k.1 ↪ Fin n ↦ W k (x ∘ e'))
        (Finset.mem_univ e), hWtop]
      refine EReal.top_add_of_ne_bot ?_
      clear htop hWtop
      induction (Finset.univ.erase e) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.2 ⟨hW_bot k (x ∘ a), ih⟩
    have hu_top : erealUStat (W k) x = ⊤ := by
      rw [erealUStat_def, hsum_top, EReal.coe_mul_top_of_pos (inv_pos.2 (Nat.cast_pos.2 he_card))]
    have hall_top : interactionUStatSum W x = ⊤ := by
      rw [interactionUStatSum_def,
        ← Finset.add_sum_erase Finset.univ (fun j : Finset.Icc 2 N ↦ erealUStat (W j) x)
          (Finset.mem_univ k),
        hu_top]
      refine EReal.top_add_of_ne_bot ?_
      clear htop hWtop hsum_top hu_top
      induction (Finset.univ.erase k) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.2 ⟨erealUStat_ne_bot (hW_bot a) x, ih⟩
    exact htop hall_top
  · intro hfin
    have hfin_u (k : Finset.Icc 2 N) : erealUStat (W k) x ≠ ⊤ := by
      have hsum_ne_top : (∑ e : Fin k.1 ↪ Fin n, W k (x ∘ e)) ≠ ⊤ := by
        induction (Finset.univ : Finset (Fin k.1 ↪ Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact EReal.add_ne_top (hfin k a) ih
      have hsum_ne_bot : (∑ e : Fin k.1 ↪ Fin n, W k (x ∘ e)) ≠ ⊥ := by
        induction (Finset.univ : Finset (Fin k.1 ↪ Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact EReal.add_ne_bot_iff.2 ⟨hW_bot k (x ∘ a), ih⟩
      lift (∑ e : Fin k.1 ↪ Fin n, W k (x ∘ e)) to ℝ using ⟨hsum_ne_top, hsum_ne_bot⟩ with r hr
      rw [erealUStat_def, ← hr, ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    rw [interactionUStatSum_def]
    induction (Finset.univ : Finset (Finset.Icc 2 N)) using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_top (hfin_u a) ih

private lemma interactionUStatSum_eq_coe_sum_toReal {N n : ℕ} (hn : N ≤ n) {S : Type*}
    {W : InteractionFamily S N} (hW_bot : ∀ k y, W k y ≠ ⊥) {x : Fin n → S}
    (hx : interactionUStatSum W x ≠ ⊤) :
    interactionUStatSum W x =
      ((∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x : ℝ) : EReal) := by
  have hfin := (interactionUStatSum_ne_top_iff hn hW_bot x).1 hx
  rw [interactionUStatSum_def, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (∑ e : Fin k.1 ↪ Fin n, W k (x ∘ e)) =
      ((∑ e : Fin k.1 ↪ Fin n, (W k (x ∘ e)).toReal : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl fun e _ ↦ (EReal.coe_toReal (hfin k e) (hW_bot k (x ∘ e))).symm,
      EReal.coe_finsetSum]
  rw [erealUStat_def, orderedUStatistic_def, smul_eq_mul, EReal.coe_mul, hsum]

private lemma pi_gibbsMeasure_rnDeriv_and_llr {S : Type*} [MeasurableSpace S]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) {ν : ProbabilityMeasure S}
    (hac : (ν : Measure S) ≪ (α : Measure S)) {n : ℕ} (hn : N ≤ n)
    (hac_n : (Measure.pi fun _ : Fin n ↦ (ν : Measure S)) ≪ gibbsMeasure (α : Measure S) W n) :
    let ν_n : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (ν : Measure S)
    let α_n : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (α : Measure S)
    let P_n : Measure (Fin n → S) := gibbsMeasure (α : Measure S) W n
    (∀ᵐ x ∂ν_n, interactionUStatSum W x ≠ ⊤) ∧
      (llr ν_n P_n =ᵐ[ν_n] fun x ↦
        llr ν_n α_n x +
          Real.log (gibbsPartitionFun (α : Measure S) W n).toReal +
          (n : ℝ) * ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x) ∧
      (llr ν_n α_n =ᵐ[ν_n] fun x ↦ ∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i)) := by
  intro ν_n α_n P_n
  have hn_pos : 0 < n := (by omega : 0 < N).trans_le hn
  have hZ0 := gibbsPartitionFun_ne_zero hA1 n
  have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 hn
  let Z : ℝ≥0∞ := gibbsPartitionFun (α : Measure S) W n
  let f : (Fin n → S) → ℝ≥0∞ :=
    fun x ↦ Z⁻¹ * EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x)
  have hf_meas : Measurable f :=
    ((measurable_const.mul (measurable_interactionUStatSum hA1.measurable)).ereal_exp).const_mul _
  have hf_top (x : Fin n → S) : f x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hZ0) (ereal_exp_neg_mul_ne_top hA1.ne_bot x)
  have hP_eq : P_n = α_n.withDensity f := by
    rw [show P_n = gibbsMeasure (α : Measure S) W n from rfl, gibbsMeasure_eq_inv_smul hZ0 hZtop,
      gibbsUnnormalizedMeasure_def, smul_withDensity_eq']
    exact (measurable_const.mul (measurable_interactionUStatSum hA1.measurable)).ereal_exp
  let g : S → ℝ≥0∞ := (ν : Measure S).rnDeriv (α : Measure S)
  let g_n : (Fin n → S) → ℝ≥0∞ := fun x ↦ ∏ i : Fin n, g (x i)
  have hg_meas : Measurable g := Measure.measurable_rnDeriv _ _
  have hgn_meas : Measurable g_n :=
    Finset.measurable_prod _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  have hν_eq : ν_n = α_n.withDensity g_n := by
    have hfactor : (fun _ : Fin n ↦ (α : Measure S).withDensity g) =
        fun _ ↦ (ν : Measure S) := funext fun _ ↦ Measure.withDensity_rnDeriv_eq _ _ hac
    have : ∀ _ : Fin n, SigmaFinite ((α : Measure S).withDensity g) := fun _ ↦ by
      rw [Measure.withDensity_rnDeriv_eq _ _ hac]; infer_instance
    simpa only [ν_n, α_n, g_n, hfactor] using
      TauCeti.pi_withDensity (fun _ : Fin n ↦ (α : Measure S)) (f := fun _ ↦ g) fun _ ↦ hg_meas
  have hf0_set : MeasurableSet {x : Fin n → S | f x = 0} :=
    hf_meas (measurableSet_singleton 0)
  have hP_zero : P_n {x : Fin n → S | f x = 0} = 0 := by
    rw [hP_eq, withDensity_apply _ hf0_set, setLIntegral_congr_fun hf0_set fun _ hx ↦ hx]
    simp
  have hν_zero : ν_n {x : Fin n → S | f x = 0} = 0 := hac_n hP_zero
  have hae_f_ne0 : ∀ᵐ x ∂ν_n, f x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hν_zero
  have hae_U : ∀ᵐ x ∂ν_n, interactionUStatSum W x ≠ ⊤ := by
    filter_upwards [hae_f_ne0] with x hx
    intro htop
    apply hx
    have hexp0 : EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) = 0 :=
      (ereal_exp_neg_mul_eq_zero_iff hn_pos x).2 htop
    dsimp only [f]
    rw [hexp0, mul_zero]
  have hae_fg : ∀ᵐ x ∂α_n, f x = 0 → g_n x = 0 := by
    rw [hν_eq, withDensity_apply _ hf0_set] at hν_zero
    exact (setLIntegral_eq_zero_iff hf0_set hgn_meas).1 hν_zero
  have hP_with : P_n.withDensity (fun x ↦ (f x)⁻¹ * g_n x) = ν_n := by
    have hmul : (α_n.withDensity f).withDensity (fun x ↦ (f x)⁻¹ * g_n x) =
        α_n.withDensity (fun x ↦ f x * ((f x)⁻¹ * g_n x)) :=
      (withDensity_mul α_n hf_meas (hf_meas.inv.mul hgn_meas)).symm
    rw [hP_eq, hmul, hν_eq]
    refine withDensity_congr_ae (hae_fg.mono fun x hx ↦ ?_)
    by_cases hf0 : f x = 0
    · simp [hf0, hx hf0]
    · dsimp only
      rw [← mul_assoc, ENNReal.mul_inv_cancel hf0 (hf_top x), one_mul]
  have hrn_P : ν_n.rnDeriv P_n =ᵐ[ν_n] fun x ↦ (f x)⁻¹ * g_n x := by
    have hP_rn := Measure.rnDeriv_withDensity P_n (hf_meas.inv.mul hgn_meas)
    rw [show P_n.withDensity (f⁻¹ * g_n) = ν_n from hP_with] at hP_rn
    exact hac_n.ae_eq hP_rn
  have hac_pi : ν_n ≪ α_n := Measure.AbsolutelyContinuous.pi fun _ ↦ hac
  have hrn_α : ν_n.rnDeriv α_n =ᵐ[ν_n] g_n := by
    have hα_rn := Measure.rnDeriv_withDensity α_n hgn_meas
    rw [← hν_eq] at hα_rn
    exact hac_pi.ae_eq hα_rn
  have hg_ae : ∀ᵐ x ∂ν_n, ∀ i : Fin n, g (x i) ≠ 0 ∧ g (x i) ≠ ∞ :=
    ae_all_iff.2 fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ (ν : Measure S)) i).quasiMeasurePreserving.ae
        (ae_rnDeriv_ne_zero_and_ne_top' hac)
  have hllr_pi : llr ν_n α_n =ᵐ[ν_n] fun x ↦
      ∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i) := by
    filter_upwards [hrn_α, hg_ae] with x hrx hxg
    rw [llr_def]; dsimp only
    rw [hrx, show g_n x = ∏ i : Fin n, g (x i) from rfl, ENNReal.toReal_prod,
      Real.log_prod fun i _ ↦ (ENNReal.toReal_pos (hxg i).1 (hxg i).2).ne']
    rfl
  refine ⟨hae_U, ?_, hllr_pi⟩
  filter_upwards [hrn_P, hae_U, hg_ae, hllr_pi] with x hrx hxU hxg hxllr
  rw [llr_def]; dsimp only
  rw [hrx, hxllr]
  have hU_eq := interactionUStatSum_eq_coe_sum_toReal hn hA1.ne_bot hxU
  set U : ℝ := ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x
  have hf_eq : f x = Z⁻¹ * ENNReal.ofReal (Real.exp (-(n : ℝ) * U)) := by
    dsimp only [f]
    rw [hU_eq, ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe, neg_mul]
  have hf_inv : (f x)⁻¹ = Z * ENNReal.ofReal (Real.exp ((n : ℝ) * U)) := by
    rw [hf_eq,
      ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 hZtop)) (.inl (ENNReal.inv_ne_top.2 hZ0)),
      inv_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul, neg_neg,
      mul_comm]
  have hg_pos (i : Fin n) : 0 < (g (x i)).toReal := ENNReal.toReal_pos (hxg i).1 (hxg i).2
  have hprod_toReal : ((f x)⁻¹ * g_n x).toReal =
      Z.toReal * Real.exp ((n : ℝ) * U) * ∏ i : Fin n, (g (x i)).toReal := by
    rw [hf_inv, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_prod]
  rw [hprod_toReal, Real.log_mul (mul_pos (ENNReal.toReal_pos hZ0 hZtop) (Real.exp_pos _)).ne'
      (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hg_pos i).ne'),
    Real.log_mul (ENNReal.toReal_pos hZ0 hZtop).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_prod fun i _ ↦ (hg_pos i).ne']
  simp_rw [llr_def]
  ring

private lemma orderedUStatistic_pi_nonneg_integrable_imp {S : Type*} [MeasurableSpace S]
    {N n : ℕ} (hn : N ≤ n) (ν : ProbabilityMeasure S) (W : InteractionFamily S N)
    (hW_meas : ∀ k, Measurable (W k)) (hW_bot : ∀ k y, W k y ≠ ⊥)
    (hneg : HasIntegrableNegPart W ν)
    (hfin : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ (ν : Measure S)), interactionUStatSum W x ≠ ⊤)
    (hint : Integrable (fun x : Fin n → S ↦ ∑ k : Finset.Icc 2 N,
      orderedUStatistic (fun y ↦ max (W k y).toReal 0) x)
        (Measure.pi fun _ : Fin n ↦ (ν : Measure S))) :
    HasIntegrablePotentials W ν := by
  let ν_n := Measure.pi fun _ : Fin n ↦ (ν : Measure S)
  rw [hasIntegrablePotentials_iff]
  intro k
  refine ⟨?_, hasIntegrableNegPart_iff.1 hneg k⟩
  have hkN : k.1 ≤ N := (Finset.mem_Icc.1 k.2).2
  let e₀ : Fin k.1 ↪ Fin n := Fin.castLEEmb (hkN.trans hn)
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ (ν : Measure S)) e₀
  have hm_e₀ : Measurable (fun x : Fin n → S ↦ x ∘ e₀) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e₀ i)
  have hfin_k : ∀ᵐ y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)), W k y ≠ ⊤ := by
    have h1 : ∀ᵐ x ∂ν_n, W k (x ∘ e₀) ≠ ⊤ :=
      hfin.mono fun x hx ↦ (interactionUStatSum_ne_top_iff hn hW_bot x).1 hx k e₀
    have hm_set : MeasurableSet {y : Fin k.1 → S | W k y ≠ ⊤} :=
      ((hW_meas k) (measurableSet_singleton ⊤)).compl
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hm_set]
    exact h1
  have hm_pos : Measurable (fun y : Fin k.1 → S ↦ max (W k y).toReal 0) :=
    (hW_meas k).ereal_toReal.max measurable_const
  have hm_u : Measurable (fun x : Fin n → S ↦
      orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) := by
    simp_rw [orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      hm_pos.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  have hle_sum (x : Fin n → S) :
      ‖orderedUStatistic (fun y ↦ max (W k y).toReal 0) x‖ ≤
        ‖∑ j : Finset.Icc 2 N, orderedUStatistic (fun y ↦ max (W j y).toReal 0) x‖ := by
    have hnn (j : Finset.Icc 2 N) : 0 ≤ orderedUStatistic (fun y ↦ max (W j y).toReal 0) x := by
      rw [orderedUStatistic_def, smul_eq_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    rw [Real.norm_of_nonneg (hnn k),
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)
  have hint_u : Integrable (fun x : Fin n → S ↦
      orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) ν_n :=
    hint.mono hm_u.aestronglyMeasurable (ae_of_all _ hle_sum)
  let c : ℝ := ((Fintype.card (Fin k.1 ↪ Fin n) : ℕ) : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e₀⟩))
  have hle_u (x : Fin n → S) : ‖c * max (W k (x ∘ e₀)).toReal 0‖ ≤
      ‖orderedUStatistic (fun y ↦ max (W k y).toReal 0) x‖ := by
    have hu_nn : 0 ≤ orderedUStatistic (fun y ↦ max (W k y).toReal 0) x := by
      rw [orderedUStatistic_def, smul_eq_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    have h0 : 0 ≤ c * max (W k (x ∘ e₀)).toReal 0 := mul_nonneg hc_pos.le (le_max_right _ _)
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hu_nn, orderedUStatistic_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun e : Fin k.1 ↪ Fin n ↦ max (W k (x ∘ e)).toReal 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ e₀))
      hc_pos.le
  have hint_ce₀ : Integrable (fun x : Fin n → S ↦ c * max (W k (x ∘ e₀)).toReal 0) ν_n :=
    hint_u.mono (measurable_const.mul (hm_pos.comp hm_e₀)).aestronglyMeasurable
      (ae_of_all _ hle_u)
  have hint_e₀ : Integrable (fun x : Fin n → S ↦ max (W k (x ∘ e₀)).toReal 0) ν_n := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using hint_ce₀.const_mul c⁻¹
  have hint_k : Integrable (fun y : Fin k.1 → S ↦ max (W k y).toReal 0)
      (Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) :=
    (hmp.integrable_comp hm_pos.aestronglyMeasurable).1 hint_e₀
  rw [lintegral_congr_ae (hfin_k.mono fun y hy ↦
    potPos_of_eq_coe (EReal.coe_toReal hy (hW_bot k y)).symm)]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).1
    hint_k.hasFiniteIntegral

/-- **Finite-`n` relative-entropy identity (`main.tex:720–722`)**: for any `ν ≪ α` with
`HasIntegrableNegPart W ν` and every `n ≥ N`,
`n⁻¹ H(ν^{⊗ n} | P_n) = H_W(ν) + n⁻¹ log \widetilde{Z}_n` in `EReal` (holding both when
`H_W(ν) < +∞` and as `⊤ = ⊤` when `H_W(ν) = ⊤`). -/
theorem inv_mul_klDiv_pi_gibbsMeasure_eq {S : Type*} [MeasurableSpace S]
    {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) {ν : ProbabilityMeasure S}
    (hac : (ν : Measure S) ≪ (α : Measure S)) (hneg : HasIntegrableNegPart W ν) {n : ℕ}
    (hn : N ≤ n) :
    ((natInvSpeed n : ℝ) : EReal) *
        (klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S))
          (gibbsMeasure (α : Measure S) W n) : EReal) =
      freeEnergy α W ν +
        ((natInvSpeed n : ℝ) : EReal) * ENNReal.log (gibbsPartitionFun (α : Measure S) W n) := by
  let ν_n : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (ν : Measure S)
  let α_n : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ (α : Measure S)
  let P_n : Measure (Fin n → S) := gibbsMeasure (α : Measure S) W n
  have hn_pos : 0 < n := (by omega : 0 < N).trans_le hn
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hZ0 := gibbsPartitionFun_ne_zero hA1 n
  have hZtop := gibbsPartitionFun_ne_top_of_le hN hA1 hn
  rcases eq_top_or_lt_top (freeEnergy α W ν) with hfe_top | hfe_lt
  · have hkl_top : klDiv ν_n P_n = ∞ := by
      by_contra hkl_ne
      obtain ⟨hac_n, hllr_int⟩ := klDiv_ne_top_iff.1 hkl_ne
      obtain ⟨hae_U, hllr_P, hllr_pi⟩ :=
        pi_gibbsMeasure_rnDeriv_and_llr hN α hA1 hac hn hac_n
      have hac_pi : ν_n ≪ α_n := Measure.AbsolutelyContinuous.pi fun _ ↦ hac
      have hm_neg_part (k : Finset.Icc 2 N) :
          Integrable (fun x : Fin n → S ↦ orderedUStatistic (potNeg (W k)) x) ν_n :=
        integrable_orderedUStatistic_pi (ν : Measure S) (hasIntegrableNegPart_iff.1 hneg k)
      have hC_int : Integrable (fun x : Fin n → S ↦
          (n : ℝ) * (∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x) -
            Real.log (gibbsPartitionFun (α : Measure S) W n).toReal) ν_n :=
        ((integrable_finsetSum Finset.univ fun k _ ↦ hm_neg_part k).const_mul (n : ℝ)).sub
          (integrable_const _)
      have hmax_neg_int : Integrable (fun x ↦ max (-llr ν_n α_n x) 0) ν_n :=
        integrable_max_neg_llr_zero ν_n α_n hac_pi
      have hrhs_eq :
          (fun x ↦ max (llr ν_n α_n x) 0 +
            (n : ℝ) * ∑ k : Finset.Icc 2 N,
              orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) =ᵐ[ν_n]
          fun x ↦ (llr ν_n P_n x +
            ((n : ℝ) * ∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x -
              Real.log (gibbsPartitionFun (α : Measure S) W n).toReal)) +
            max (-llr ν_n α_n x) 0 := by
        filter_upwards [hae_U, hllr_P] with x hxU hxP
        have hsplit : (∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x) =
            (∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) -
              ∑ k : Finset.Icc 2 N, orderedUStatistic (potNeg (W k)) x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfin_k := (interactionUStatSum_ne_top_iff hn hA1.ne_bot x).1 hxU k
          rw [orderedUStatistic_def, orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hpe := potNeg_of_eq_coe (EReal.coe_toReal (hfin_k e) (hA1.ne_bot k (x ∘ e))).symm
          rw [hpe]
          rcases le_total 0 ((W k (x ∘ e)).toReal) with hr | hr
          · rw [max_eq_left hr, max_eq_right (neg_nonpos.2 hr), sub_zero]
          · rw [max_eq_right hr, max_eq_left (neg_nonneg.2 hr), zero_sub, neg_neg]
        have hl : llr ν_n α_n x + max (-llr ν_n α_n x) 0 = max (llr ν_n α_n x) 0 := by
          rcases le_total 0 (llr ν_n α_n x) with ht | ht
          · rw [max_eq_right (neg_nonpos.2 ht), add_zero, max_eq_left ht]
          · rw [max_eq_left (neg_nonneg.2 ht), add_neg_cancel, max_eq_right ht]
        rw [hxP, hsplit]
        linarith
      have hrhs_int : Integrable (fun x : Fin n → S ↦ max (llr ν_n α_n x) 0 +
          (n : ℝ) * ∑ k : Finset.Icc 2 N,
            orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) ν_n :=
        ((hllr_int.add hC_int).add hmax_neg_int).congr hrhs_eq.symm
      have hm_u_pos (k : Finset.Icc 2 N) : Measurable (fun x : Fin n → S ↦
          orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) := by
        simp_rw [orderedUStatistic_def, smul_eq_mul]
        exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
          ((hA1.measurable k).ereal_toReal.max measurable_const).comp
            (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
      have hm_sum_pos : Measurable (fun x : Fin n → S ↦
          ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) :=
        Finset.measurable_sum _ fun k _ ↦ hm_u_pos k
      have hpos_nn (x : Fin n → S) : 0 ≤ ∑ k : Finset.Icc 2 N,
          orderedUStatistic (fun y ↦ max (W k y).toReal 0) x := by
        refine Finset.sum_nonneg fun k _ ↦ ?_
        rw [orderedUStatistic_def, smul_eq_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      have hmax_pos_int : Integrable (fun x ↦ max (llr ν_n α_n x) 0) ν_n := by
        refine hrhs_int.mono ((measurable_llr ν_n α_n).max measurable_const).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        have h1 : 0 ≤ max (llr ν_n α_n x) 0 := le_max_right _ _
        have h2 : 0 ≤ (n : ℝ) * ∑ k : Finset.Icc 2 N,
            orderedUStatistic (fun y ↦ max (W k y).toReal 0) x :=
          mul_nonneg hn_real.le (hpos_nn x)
        rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (add_nonneg h1 h2)]
        linarith
      have hllr_α_int : Integrable (llr ν_n α_n) ν_n := by
        refine (hmax_pos_int.sub hmax_neg_int).congr (ae_of_all _ fun x ↦ ?_)
        rw [Pi.sub_apply]
        rcases le_total 0 (llr ν_n α_n x) with ht | ht
        · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht), sub_zero]
        · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht), zero_sub, neg_neg]
      have hkl_pi_lt : klDiv ν_n α_n < ∞ := (klDiv_ne_top_iff.2 ⟨hac_pi, hllr_α_int⟩).lt_top
      have hkl_lt : klDiv (ν : Measure S) (α : Measure S) < ∞ := by
        have hconst : klDiv ν_n α_n = (n : ℝ≥0∞) * klDiv (ν : Measure S) (α : Measure S) := by
          simpa [ν_n, α_n] using klDiv_pi_const (ι := Fin n) (ν : Measure S) (α : Measure S)
        rw [hconst] at hkl_pi_lt
        exact lt_top_iff_ne_top.2 fun htop ↦ by
          rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.2 hn_pos.ne')] at hkl_pi_lt
          exact lt_irrefl ∞ hkl_pi_lt
      have hsum_pos_int : Integrable (fun x : Fin n → S ↦
          ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) ν_n := by
        have hmul_int : Integrable (fun x : Fin n → S ↦
            (n : ℝ) * ∑ k : Finset.Icc 2 N,
              orderedUStatistic (fun y ↦ max (W k y).toReal 0) x) ν_n := by
          refine hrhs_int.mono (hm_sum_pos.const_mul (n : ℝ)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          have h1 : 0 ≤ max (llr ν_n α_n x) 0 := le_max_right _ _
          have h2 : 0 ≤ (n : ℝ) * ∑ k : Finset.Icc 2 N,
              orderedUStatistic (fun y ↦ max (W k y).toReal 0) x :=
            mul_nonneg hn_real.le (hpos_nn x)
          rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (add_nonneg h1 h2)]
          linarith
        simpa only [inv_mul_cancel_left₀ hn_real.ne'] using hmul_int.const_mul (n : ℝ)⁻¹
      have hpot := orderedUStatistic_pi_nonneg_integrable_imp hn ν W hA1.measurable hA1.ne_bot
        hneg hae_U hsum_pos_int
      have hpot' := (hasIntegrablePotentials_iff.1 hpot)
      have hfe_lt : freeEnergy α W ν < ⊤ := by
        rw [freeEnergy_of_lt_top hkl_lt hneg]
        refine (EReal.add_ne_top (by simp [hkl_lt.ne]) ?_).lt_top
        clear hpot hac_n hllr_int hae_U hllr_P hllr_pi hC_int hrhs_eq hrhs_int hmax_pos_int
          hllr_α_int hkl_pi_lt hsum_pos_int
        have hne_top (k : Finset.Icc 2 N) : macroscopicInteraction (W k) ν ≠ ⊤ := by
          rw [macroscopicInteraction_def, sub_eq_add_neg]
          exact EReal.add_ne_top (by simp [(hpot' k).1.ne]) (EReal.coe_ne_top _)
        induction (Finset.univ : Finset (Finset.Icc 2 N)) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact EReal.add_ne_top (hne_top a) ih
      exact absurd hfe_top hfe_lt.ne
    rw [hkl_top, hfe_top, EReal.coe_ennreal_top, natInvSpeed_apply, NNReal.coe_inv,
      NNReal.coe_natCast, EReal.coe_mul_top_of_pos (inv_pos.2 hn_real),
      ENNReal.log_pos_real hZ0 hZtop, ← EReal.coe_mul, EReal.top_add_coe]
  · have hdom : klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ HasIntegrableNegPart W ν := by
      by_contra hnot
      rw [freeEnergy_of_not hnot] at hfe_lt
      exact lt_irrefl ⊤ hfe_lt
    have hpot := hasIntegrablePotentials_of_freeEnergy_lt_top hfe_lt
    have hW_int := (hasIntegrablePotentials_iff_ae_ne_top_and_integrable_toReal
      hA1.ne_bot hA1.measurable ν).1 hpot
    have hae_fin_n : ∀ᵐ x ∂ν_n, interactionUStatSum W x ≠ ⊤ := by
      simp_rw [interactionUStatSum_ne_top_iff hn hA1.ne_bot]
      rw [ae_all_iff]; intro k
      rw [ae_all_iff]; intro e
      exact (TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin n ↦ (ν : Measure S)) e).quasiMeasurePreserving.ae (hW_int k).1
    have hac_pi : ν_n ≪ α_n := Measure.AbsolutelyContinuous.pi fun _ ↦ hac
    have hac_n : ν_n ≪ P_n := by
      let Z : ℝ≥0∞ := gibbsPartitionFun (α : Measure S) W n
      let f : (Fin n → S) → ℝ≥0∞ :=
        fun x ↦ Z⁻¹ * EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x)
      have hf_meas : Measurable f :=
        ((measurable_const.mul
          (measurable_interactionUStatSum hA1.measurable)).ereal_exp).const_mul _
      have hP_eq : P_n = α_n.withDensity f := by
        rw [show P_n = gibbsMeasure (α : Measure S) W n from rfl,
          gibbsMeasure_eq_inv_smul hZ0 hZtop, gibbsUnnormalizedMeasure_def, smul_withDensity_eq']
        exact (measurable_const.mul (measurable_interactionUStatSum hA1.measurable)).ereal_exp
      refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
      rw [hP_eq, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hf_meas] at hPs
      have hae_f0 : ∀ᵐ x ∂ν_n, f x ≠ 0 := by
        filter_upwards [hae_fin_n] with x hx
        have hexp_ne0 : EReal.exp (-((n : ℝ) : EReal) * interactionUStatSum W x) ≠ 0 :=
          (ereal_exp_neg_mul_eq_zero_iff hn_pos x).not.2 hx
        exact mul_ne_zero (ENNReal.inv_ne_zero.2 hZtop) hexp_ne0
      have hnot_mem : ∀ᵐ x ∂ν_n, x ∉ s := by
        filter_upwards [hac_pi hPs, hae_f0] with x hx1 hx2 hxs
        exact hx2 (hx1 hxs)
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.1 hnot_mem
    obtain ⟨_, hllr_P, _⟩ := pi_gibbsMeasure_rnDeriv_and_llr hN α hA1 hac hn hac_n
    have hllr_int_ν : Integrable (llr (ν : Measure S) (α : Measure S)) (ν : Measure S) :=
      (klDiv_ne_top_iff.1 hdom.1.ne).2
    have hm_llr_n (i : Fin n) :
        Integrable (fun x : Fin n → S ↦ llr (ν : Measure S) (α : Measure S) (x i)) ν_n :=
      integrable_comp_eval hllr_int_ν
    have hm_u_n (k : Finset.Icc 2 N) :
        Integrable (fun x : Fin n → S ↦ orderedUStatistic (fun y ↦ (W k y).toReal) x) ν_n :=
      integrable_orderedUStatistic_pi (ν : Measure S) (hW_int k).2
    have hllr_eq_n := (pi_gibbsMeasure_rnDeriv_and_llr hN α hA1 hac hn hac_n).2.2
    have hae_sum : llr ν_n P_n =ᵐ[ν_n] fun x ↦
        (∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i)) +
          Real.log (gibbsPartitionFun (α : Measure S) W n).toReal +
          (n : ℝ) * ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x := by
      filter_upwards [hllr_P, hllr_eq_n] with x h1 h2
      rw [h1, h2]
    have hi_sum_llr : Integrable
        (fun x : Fin n → S ↦ ∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i)) ν_n :=
      integrable_finsetSum Finset.univ fun i _ ↦ hm_llr_n i
    have hi_12 : Integrable (fun x : Fin n → S ↦
        (∑ i : Fin n, llr (ν : Measure S) (α : Measure S) (x i)) +
          Real.log (gibbsPartitionFun (α : Measure S) W n).toReal) ν_n :=
      hi_sum_llr.add (integrable_const _)
    have hi_u_sum : Integrable (fun x : Fin n → S ↦
        ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x) ν_n :=
      integrable_finsetSum Finset.univ fun k _ ↦ hm_u_n k
    have hi_3 : Integrable (fun x : Fin n → S ↦
        (n : ℝ) * ∑ k : Finset.Icc 2 N, orderedUStatistic (fun y ↦ (W k y).toReal) x) ν_n :=
      hi_u_sum.const_mul (n : ℝ)
    have hllr_int_n : Integrable (llr ν_n P_n) ν_n := (hi_12.add hi_3).congr hae_sum.symm
    have hkl_n_ne : klDiv ν_n P_n ≠ ∞ := klDiv_ne_top_iff.2 ⟨hac_n, hllr_int_n⟩
    have hint_P : ∫ x, llr ν_n P_n x ∂ν_n =
        (n : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
          Real.log (gibbsPartitionFun (α : Measure S) W n).toReal +
          (n : ℝ) * ∑ k : Finset.Icc 2 N,
            ∫ y, (W k y).toReal ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) := by
      rw [integral_congr_ae hae_sum, integral_add hi_12 hi_3,
        integral_add hi_sum_llr (integrable_const _),
        integral_finsetSum Finset.univ fun i _ ↦ hm_llr_n i,
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hm_u_n k]
      have hcoord (i : Fin n) :
          ∫ x : Fin n → S, llr (ν : Measure S) (α : Measure S) (x i) ∂ν_n =
            (klDiv (ν : Measure S) (α : Measure S)).toReal := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ (ν : Measure S)) i
        have hi : ∫ x : Fin n → S, llr (ν : Measure S) (α : Measure S) (x i) ∂ν_n =
            ∫ y, llr (ν : Measure S) (α : Measure S) y ∂(ν : Measure S) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hllr_int_ν.aestronglyMeasurable)]
        rw [hi, ← toReal_klDiv_of_measure_eq hac (by simp)]
      have hu_int (k : Finset.Icc 2 N) :
          ∫ x : Fin n → S, orderedUStatistic (fun y ↦ (W k y).toReal) x ∂ν_n =
            ∫ y, (W k y).toReal ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) :=
        integral_orderedUStatistic_pi
          ⟨Fin.castLEEmb ((Finset.mem_Icc.1 k.2).2.trans hn)⟩ (ν : Measure S) (hW_int k).2
      simp_rw [hcoord, hu_int, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hkl_toReal : (klDiv ν_n P_n).toReal = ∫ x, llr ν_n P_n x ∂ν_n :=
      toReal_klDiv_of_measure_eq hac_n (by simp)
    have hfe_eq : freeEnergy α W ν =
        (((klDiv (ν : Measure S) (α : Measure S)).toReal +
          ∑ k : Finset.Icc 2 N,
            ∫ y, (W k y).toReal ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) : ℝ) : EReal) := by
      rw [freeEnergy_of_lt_top hdom.1 hneg, ← EReal.coe_ennreal_toReal hdom.1.ne, EReal.coe_add,
        EReal.coe_finsetSum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact macroscopicInteraction_eq_coe_integral_toReal
        ((hW_int k).1.mono fun y hy ↦ ⟨hA1.ne_bot k y, hy⟩) (hW_int k).2
    rw [natInvSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, ← EReal.coe_ennreal_toReal hkl_n_ne,
      ENNReal.log_pos_real hZ0 hZtop, ← EReal.coe_mul, ← EReal.coe_mul, hfe_eq, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, hkl_toReal, hint_P]
    field_simp [hn_real.ne']
    ring

/-- **Theorem 2.4 (Eq. (2.13), `main.tex:328–331`, `EReal` form)**: for any `ν ≪ α` with
`HasIntegrableNegPart W ν`, `n⁻¹ H(ν^{⊗ n} | P_n) → I_W(ν)` in `EReal`. -/
theorem tendsto_inv_mul_klDiv_pi_gibbsMeasure {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) {ν : ProbabilityMeasure S}
    (hac : (ν : Measure S) ≪ (α : Measure S)) (hneg : HasIntegrableNegPart W ν) :
    Tendsto (fun n : ℕ ↦ ((natInvSpeed n : ℝ) : EReal) *
        (klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S))
          (gibbsMeasure (α : Measure S) W n) : EReal))
      atTop (𝓝 (gibbsRateFunction α W ν : EReal)) := by
  obtain ⟨hbot, htop⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  have hev : ∀ᶠ n : ℕ in atTop,
      ((natInvSpeed n : ℝ) : EReal) *
        (klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S))
          (gibbsMeasure (α : Measure S) W n) : EReal) =
      freeEnergy α W ν +
        ((natInvSpeed n : ℝ) : EReal) * ENNReal.log (gibbsPartitionFun (α : Measure S) W n) :=
    (eventually_ge_atTop N).mono fun _ hn ↦ inv_mul_klDiv_pi_gibbsMeasure_eq hN α hA1 hac hneg hn
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [coe_gibbsRateFunction hbot htop ν, sub_eq_add_neg]
  rcases eq_top_or_lt_top (freeEnergy α W ν) with hfe_top | hfe_lt
  · rw [hfe_top]
    lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
    rw [← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have hZ_fin : ∀ᶠ n : ℕ in atTop,
        ((natInvSpeed n : ℝ) : EReal) * ENNReal.log (gibbsPartitionFun (α : Measure S) W n) ≠ ⊥ :=
      (eventually_ge_atTop N).mono fun n hn ↦ by
        rw [natInvSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast,
          ENNReal.log_pos_real (gibbsPartitionFun_ne_zero hA1 n)
            (gibbsPartitionFun_ne_top_of_le hN hA1 hn),
          ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
    refine tendsto_const_nhds.congr' (hZ_fin.mono fun n hn ↦ ?_)
    dsimp only
    rw [EReal.top_add_of_ne_bot hn]
  · lift freeEnergy α W ν to ℝ using ⟨hfe_lt.ne, freeEnergy_ne_bot α W ν⟩ with f hf
    lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
    have hZ_real := tendsto_inv_mul_log_toReal_gibbsPartitionFun hN α hA1
    rw [← hc, EReal.toReal_coe] at hZ_real
    have ht_real := hZ_real.const_add f
    rw [← EReal.coe_neg, ← EReal.coe_add]
    refine (EReal.tendsto_coe.2 ht_real).congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only
    rw [natInvSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast,
      ENNReal.log_pos_real (gibbsPartitionFun_ne_zero hA1 n)
        (gibbsPartitionFun_ne_top_of_le hN hA1 hn),
      ← EReal.coe_mul, ← EReal.coe_add]

/-- **Theorem 2.4 (Eq. (2.13), `main.tex:328–331`, `ℝ≥0∞` form)**: for any `ν ≪ α` with
`HasIntegrableNegPart W ν`, `n⁻¹ H(ν^{⊗ n} | P_n) → I_W(ν)` in `ℝ≥0∞`. -/
theorem tendsto_ennreal_inv_mul_klDiv_pi_gibbsMeasure {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N)
    (α : ProbabilityMeasure S) {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W)
    {ν : ProbabilityMeasure S} (hac : (ν : Measure S) ≪ (α : Measure S))
    (hneg : HasIntegrableNegPart W ν) :
    Tendsto (fun n : ℕ ↦ (natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S)) (gibbsMeasure (α : Measure S) W n))
      atTop (𝓝 (gibbsRateFunction α W ν)) := by
  have ht := (EReal.continuous_toENNReal.tendsto _).comp
    (tendsto_inv_mul_klDiv_pi_gibbsMeasure hN α hA1 hac hneg)
  refine (ht.congr fun n ↦ ?_).trans_eq (by rw [EReal.toENNReal_coe])
  simp only [Function.comp_apply]
  have heq : ((natInvSpeed n : ℝ) : EReal) *
      (klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S))
        (gibbsMeasure (α : Measure S) W n) : EReal) =
      (((natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S))
          (gibbsMeasure (α : Measure S) W n) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_mul]
    rfl
  rw [heq, EReal.toENNReal_coe]

/-- **Theorem 2.4 (Eq. (2.13)) for the raw confining Gibbs measure Eq. (1.3)**. -/
theorem tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (m : Measure S) [SigmaFinite m]
    {V : S → EReal} (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞) {N : ℕ} (hN : 2 ≤ N)
    {W : InteractionFamily S N}
    (hA1 : InteractionHypothesisA1 (confiningProbMeasure m V hC0 hCtop) W)
    {ν : ProbabilityMeasure S}
    (hac : (ν : Measure S) ≪ (confiningProbMeasure m V hC0 hCtop : Measure S))
    (hneg : HasIntegrableNegPart W ν) :
    Tendsto (fun n : ℕ ↦ (natInvSpeed n : ℝ≥0∞) *
        klDiv (Measure.pi fun _ : Fin n ↦ (ν : Measure S)) (rawGibbsMeasure m V W n))
      atTop (𝓝 (gibbsRateFunction (confiningProbMeasure m V hC0 hCtop) W ν)) := by
  refine (tendsto_ennreal_inv_mul_klDiv_pi_gibbsMeasure hN _ hA1 hac hneg).congr'
    ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
  dsimp only
  rw [rawGibbsMeasure_eq_gibbsMeasure m hV_bot hV_meas hA1.ne_bot hA1.measurable hC0 hCtop
    (gibbsPartitionFun_ne_zero hA1 n) (gibbsPartitionFun_ne_top_of_le hN hA1 hn)]

/-- **Remark 2.7 (`main.tex:350`)**: since `freeEnergy α W` is inf-compact
(`isInfCompact_freeEnergy`), it attains its global infimum at some probability measure `ν_*`,
where `gibbsRateFunction α W ν_* = 0`. -/
theorem exists_isMin_freeEnergy {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {N : ℕ} (hN : 2 ≤ N) (α : ProbabilityMeasure S)
    {W : InteractionFamily S N} (hA1 : InteractionHypothesisA1 α W) :
    ∃ ν_star : ProbabilityMeasure S,
      IsMinOn (freeEnergy α W) Set.univ ν_star ∧
        (∀ ν : ProbabilityMeasure S, freeEnergy α W ν_star ≤ freeEnergy α W ν) ∧
        freeEnergy α W ν_star = sInf (Set.range (freeEnergy α W)) ∧
        gibbsRateFunction α W ν_star = 0 := by
  have hgood := isGoodRateFunction_gibbsRateFunction hN α hA1
  obtain ⟨hbot, htop⟩ := sInf_freeEnergy_ne_bot_ne_top hN α hA1
  obtain ⟨ν_star, -, hmin_rate⟩ :=
    exists_isMinOn_of_isGoodRateFunction hgood isClosed_univ ⟨α, Set.mem_univ α⟩
  have hle_all : ∀ ν : ProbabilityMeasure S,
      gibbsRateFunction α W ν_star ≤ gibbsRateFunction α W ν :=
    fun ν ↦ hmin_rate (Set.mem_univ ν)
  have hsInf_zero : sInf (Set.range (gibbsRateFunction α W)) = 0 :=
    sInf_range_gibbsRateFunction hbot htop
  have hrate_zero : gibbsRateFunction α W ν_star = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← hsInf_zero]
    exact le_sInf fun _ ⟨ν, hν⟩ ↦ hν ▸ hle_all ν
  have hcoe := coe_gibbsRateFunction hbot htop ν_star
  lift sInf (Set.range (freeEnergy α W)) to ℝ using ⟨htop, hbot⟩ with c hc
  have hfe_eq : freeEnergy α W ν_star = (c : EReal) := by
    rw [hrate_zero, EReal.coe_ennreal_zero] at hcoe
    have h1 := congrArg (· + (c : EReal)) hcoe.symm
    rwa [EReal.sub_add_cancel, zero_add] at h1
  have hmin_all : ∀ ν : ProbabilityMeasure S, freeEnergy α W ν_star ≤ freeEnergy α W ν := by
    intro ν
    rw [hfe_eq]
    exact sInf_le (Set.mem_range_self ν) |>.trans_eq' hc.symm
  exact ⟨ν_star, fun ν _ ↦ hmin_all ν, hmin_all, hfe_eq, hrate_zero⟩

end Papers.arxiv_1804_02071
