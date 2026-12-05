module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros-Apostolos A. Boulogeorgos,
   Nestor D. Chatzidiamantis, George K. Karagiannidis, "Spectrum Sensing with Multiple Primary
   Users over Fading Channels", arXiv:1803.09085 (v1), https://arxiv.org/abs/1803.09085, DOI:
   https://doi.org/10.1109/LCOMM.2016.2554545. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09085.UnconditionalCDF

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Grouped-Scale Unconditional Energy CDF, Bounds, and Equal-Scale Coalescing

This module removes the distinct-scale hypothesis `Pairwise (fun i j ↦ b i ≠ b j)` from the
shifted Nakagami-$m$ sum PDF and Theorem 1 closed-form energy CDF by coalescing tied Gamma scales
`s ∈ Finset.univ.image b` with combined shape `groupedNakagamiShape a b s` via
`TauCeti.Probability.hypoexponentialCoeff`, proves strict tail-probability and `[0, 1]` bounds for
both multi-PU and single-PU probabilities, proves the end-to-end Rayleigh CDF directly on
`receivedEnergyTestStatistic`, and isolates the degenerate behavior of ungrouped Footnote 1
coefficients at equal scales (such as $b_0 = b_1 = 1/2$ in Section IV Fig. 2). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_09085.groupedNakagamiShape`,
  `Papers.arxiv_1803_09085.groupedNakagamiWeight`,
  `Papers.arxiv_1803_09085.nakagamiSumGroupedPDF`:
  distinct-scale multiplicity, coalesced partial-fraction weight, and shifted hypoexponential
  density $f_{\sigma^2}(y)$ valid for arbitrary positive scales `0 < b i` (with or without ties).
* `Papers.arxiv_1803_09085.unconditionalEnergyCDFGrouped`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDFGroupedClosedForm`,
  `Papers.arxiv_1803_09085.cdf_unconditionalEnergyMeasure_eq_groupedClosedForm`,
  `Papers.arxiv_1803_09085.cdf_receivedEnergyTestStatistic_unconditional_eq_groupedClosedForm`:
  Theorem 1 generalized to arbitrary positive scales without distinctness hypotheses, agreeing
  identically with `unconditionalEnergyCDF` and `unconditionalEnergyCDFClosedForm` when scales are
  pairwise distinct (`unconditionalEnergyCDFGroupedClosedForm_eq_closedForm`).
* `Papers.arxiv_1803_09085.cdf_receivedEnergyTestStatistic_rayleigh_eq_closedForm`:
  end-to-end Special Case 1 (Rayleigh fading, Eq. (14)) directly on `receivedEnergyTestStatistic`.
* `Papers.arxiv_1803_09085.cdf_unconditionalEnergyMeasure_lt_one`,
  `Papers.arxiv_1803_09085.singlePUDetectionProb_pos`,
  `Papers.arxiv_1803_09085.singlePUDetectionProb_le_one`:
  strict sub-unity CDF bound and positivity/`[0, 1]` bounds for single-PU detection probability.
* `Papers.arxiv_1803_09085.rayleighEnergyCDFClosedForm_degenerate_eq_one_at_equal_scales`,
  `Papers.arxiv_1803_09085.cdf_unconditionalEnergyMeasure_lt_rayleigh_equal_scales`:
  separation at equal scales ($b_0 = b_1 = s$) showing why ungrouped Footnote 1 weights fail
  under division-by-zero totalization while the grouped closed form remains exact.

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Section III (Theorem 1 Eq. (6), Footnote 1, Eq. (7), lines 176–236):
    `groupedNakagamiShape`, `groupedNakagamiWeight`, `nakagamiSumGroupedPDF`,
    `unconditionalEnergyCDFGrouped`, `unconditionalEnergyCDFGroupedClosedForm`,
    `cdf_unconditionalEnergyMeasure_eq_groupedClosedForm`,
    `cdf_receivedEnergyTestStatistic_unconditional_eq_groupedClosedForm`.
  - Section III (Special Case 1 Eq. (14) & Special Case 2 Eq. (16), lines 272–316):
    `cdf_receivedEnergyTestStatistic_rayleigh_eq_closedForm`, `singlePUDetectionProb_pos`,
    `singlePUDetectionProb_le_one`.
  - Section IV (Fig. 2 equal-scale regime $\mathrm{SNR}_1 = \mathrm{INR}_2 = 0\text{ dB}$,
    line 355): `rayleighEnergyCDFClosedForm_degenerate_eq_one_at_equal_scales`,
    `cdf_unconditionalEnergyMeasure_lt_rayleigh_equal_scales`.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Section 1: Grouped-Scale Multiplicities, Weights, and Shifted Density -/

/-- Total integer Nakagami shape multiplicity $\sum_{b_i = s} a_i$ attached to a distinct Gamma
scale value `s`. -/
def groupedNakagamiShape {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (s : ℝ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ b i = s), a i

/-- Unfolding lemma for `groupedNakagamiShape`. -/
theorem groupedNakagamiShape_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (s : ℝ) :
    groupedNakagamiShape a b s = ∑ i ∈ Finset.univ.filter (fun i ↦ b i = s), a i := by
  rfl

/-- Every scale `s ∈ Finset.univ.image b` has combined shape at least `1` whenever
`∀ i, 1 ≤ a i`. -/
theorem one_le_groupedNakagamiShape {L : ℕ} {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i)
    {b : Fin L → ℝ} {s : ℝ} (hs : s ∈ Finset.univ.image b) :
    1 ≤ groupedNakagamiShape a b s := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  have hmem : i ∈ Finset.univ.filter (fun q ↦ b q = s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  calc
    1 ≤ a i := ha i
    _ ≤ ∑ q ∈ Finset.univ.filter (fun q ↦ b q = s), a q :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem

/-- Under pairwise distinct scales `b`, `groupedNakagamiShape a b (b i) = a i`. -/
theorem groupedNakagamiShape_of_pairwise {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L) :
    groupedNakagamiShape a b (b i) = a i := by
  have hfilter : Finset.univ.filter (fun q ↦ b q = b i) = {i} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hEq ↦ ?_, fun hq ↦ hq ▸ rfl⟩
    by_contra hne
    exact hdist hne hEq
  rw [groupedNakagamiShape_def, hfilter, Finset.sum_singleton]

private lemma card_filter_nakagamiHypoRate_eq_grouped {L : ℕ} (a : Fin L → ℕ)
    (b : Fin L → ℝ) (s : ℝ) :
    (Finset.univ.filter fun p : Σ q : Fin L, Fin (a q) ↦
      nakagamiHypoRate a b p = s⁻¹).card = groupedNakagamiShape a b s := by
  have hset :
      (Finset.univ.filter fun p : Σ q : Fin L, Fin (a q) ↦
        nakagamiHypoRate a b p = s⁻¹) =
        (Finset.univ.filter fun q : Fin L ↦ b q = s).sigma fun _ ↦ Finset.univ := by
    ext ⟨q, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nakagamiHypoRate_def,
      Finset.mem_sigma, and_true]
    exact inv_inj
  rw [hset, Finset.card_sigma, groupedNakagamiShape_def]
  simp only [Finset.card_univ, Fintype.card_fin]

private lemma image_nakagamiHypoRate_eq_image_inv {L : ℕ} {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) (b : Fin L → ℝ) :
    Finset.univ.image (nakagamiHypoRate a b) = (Finset.univ.image b).image Inv.inv := by
  ext ρ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, nakagamiHypoRate_def]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨b p.1, ⟨p.1, rfl⟩, hp⟩, ?_⟩
  rintro ⟨s, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨i, ⟨0, ha i⟩⟩, rfl⟩

/-- Coalesced partial-fraction weight for distinct scale `s` and Erlang order `k`. -/
def groupedNakagamiWeight {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  TauCeti.Probability.hypoexponentialCoeff (nakagamiHypoRate a b) s⁻¹ k / (s⁻¹) ^ k

/-- Unfolding lemma for `groupedNakagamiWeight`. -/
theorem groupedNakagamiWeight_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (s : ℝ) (k : ℕ) :
    groupedNakagamiWeight a b s k =
      TauCeti.Probability.hypoexponentialCoeff (nakagamiHypoRate a b) s⁻¹ k / (s⁻¹) ^ k := by
  rfl

/-- Under pairwise distinct scales `b`, `groupedNakagamiWeight` coincides with `nakagamiSumWeight`.
-/
theorem groupedNakagamiWeight_of_pairwise {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L) {k : ℕ}
    (hk1 : 1 ≤ k) (hka : k ≤ a i) :
    groupedNakagamiWeight a b (b i) k = nakagamiSumWeight a b i k := by
  rw [groupedNakagamiWeight_def,
    ← nakagamiSumWeight_eq_hypoexponentialCoeff_div_pow a hb hdist i hk1 hka]

/-- Without any distinctness assumption on `b`, the grouped partial-fraction weights sum to `1`. -/
theorem sum_groupedNakagamiWeight_eq_one {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) :
    (∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
      groupedNakagamiWeight a b s k) = 1 := by
  have : Nonempty (Σ q : Fin L, Fin (a q)) := ⟨⟨⟨0, hL⟩, ⟨0, ha ⟨0, hL⟩⟩⟩⟩
  have hr_ne : ∀ p : Σ q : Fin L, Fin (a q), nakagamiHypoRate a b p ≠ 0 := by
    intro p
    rw [nakagamiHypoRate_def]
    exact inv_ne_zero (hb p.1).ne'
  have hsum := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow hr_ne
  rw [image_nakagamiHypoRate_eq_image_inv ha b,
    Finset.sum_image (fun _ _ _ _ hij ↦ inv_injective hij)] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  rw [card_filter_nakagamiHypoRate_eq_grouped a b (b i)]
  rfl

/-- Grouped shifted sum-of-squared-Nakagami probability density function $f_{\sigma^2}(y)$, valid
for arbitrary positive Gamma scales `0 < b i` (including tied scales). -/
def nakagamiSumGroupedPDF {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c y : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
    groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y

/-- Unfolding lemma for `nakagamiSumGroupedPDF`. -/
theorem nakagamiSumGroupedPDF_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c y : ℝ) :
    nakagamiSumGroupedPDF a b c y =
      ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
        groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y := by
  rfl

/-- On `(c, ∞)`, `nakagamiSumGroupedPDF a b c y` equals
`TauCeti.Probability.hypoexponentialPDFReal (nakagamiHypoRate a b) (y - c)` without any
distinctness hypothesis on `b`. -/
theorem nakagamiSumGroupedPDF_eq_hypoexponentialPDFReal {L : ℕ} {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c y : ℝ} (hy : c < y) :
    nakagamiSumGroupedPDF a b c y =
      TauCeti.Probability.hypoexponentialPDFReal (nakagamiHypoRate a b) (y - c) := by
  have hr : ∀ p : Σ q : Fin L, Fin (a q), 0 < nakagamiHypoRate a b p := by
    intro p
    rw [nakagamiHypoRate_def]
    exact inv_pos.mpr (hb p.1)
  rw [TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal hr (sub_pos.mpr hy),
    image_nakagamiHypoRate_eq_image_inv ha b,
    Finset.sum_image (fun _ _ _ _ hij ↦ inv_injective hij),
    nakagamiSumGroupedPDF_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  rw [card_filter_nakagamiHypoRate_eq_grouped a b (b i)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [groupedNakagamiWeight_def, shiftedGammaModePDF_eq_gammaPDFReal (Finset.mem_Icc.mp hk).1 hy.le]

/-- Without any distinctness assumption on `b`, `nakagamiSumGroupedPDF a b c y` is nonnegative on
`Set.Ici c`. -/
theorem nakagamiSumGroupedPDF_nonneg {L : ℕ} {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c y : ℝ} (hy : c ≤ y) :
    0 ≤ nakagamiSumGroupedPDF a b c y := by
  have hcont : Continuous (nakagamiSumGroupedPDF a b c) := by
    rw [show nakagamiSumGroupedPDF a b c = fun y ↦ nakagamiSumGroupedPDF a b c y from rfl]
    simp_rw [nakagamiSumGroupedPDF_def, shiftedGammaModePDF_def]
    fun_prop
  have hsub : Ici c ⊆ {u : ℝ | 0 ≤ nakagamiSumGroupedPDF a b c u} := by
    rw [← closure_Ioi]
    refine closure_minimal (fun u (hu : c < u) ↦ ?_) (isClosed_le continuous_const hcont)
    rw [mem_ofPred_eq, nakagamiSumGroupedPDF_eq_hypoexponentialPDFReal ha hb hu]
    exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _
  exact hsub hy

/-- **General Lebesgue `withDensity` presentation of `nakagamiSumShiftedMeasure`** without
requiring distinctness of `b`. -/
theorem nakagamiSumShiftedMeasure_eq_withDensity_grouped {L : ℕ} (hL : 0 < L)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) :
    nakagamiSumShiftedMeasure a b c =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal ((Ioi c).indicator (nakagamiSumGroupedPDF a b c) y)) := by
  have : Nonempty (Σ q : Fin L, Fin (a q)) := ⟨⟨⟨0, hL⟩, ⟨0, ha ⟨0, hL⟩⟩⟩⟩
  rw [nakagamiSumShiftedMeasure_def, TauCeti.Probability.hypoexponentialMeasure_eq_withDensity _]
  change (volume.withDensity _).map (MeasurableEquiv.addRight c) = _
  rw [(MeasurableEquiv.addRight c).map_withDensity,
    show (⇑(MeasurableEquiv.addRight c) : ℝ → ℝ) = (· + c) from rfl,
    (measurePreserving_add_right volume c).map_eq]
  congr 1
  funext y
  have hsymm : (MeasurableEquiv.addRight c).symm y = y - c :=
    ((MeasurableEquiv.addRight c).symm_apply_eq).mpr (sub_add_cancel y c).symm
  rw [hsymm, TauCeti.Probability.hypoexponentialPDF_eq_ofReal]
  congr 1
  by_cases hy : c < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy),
      nakagamiSumGroupedPDF_eq_hypoexponentialPDFReal ha hb hy]
  · rw [indicator_of_notMem (show y ∉ Ioi c from hy),
      TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ (sub_nonpos.mpr (not_lt.mp hy))]

/-- Integrability of `nakagamiSumGroupedPDF a b c` on `Set.Ioi c`. -/
theorem integrableOn_nakagamiSumGroupedPDF {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (c : ℝ) :
    IntegrableOn (nakagamiSumGroupedPDF a b c) (Ioi c) := by
  have hfun :
      nakagamiSumGroupedPDF a b c =
        fun y ↦ ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y := rfl
  rw [hfun]
  refine integrable_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun k hk ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  exact (integrableOn_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i)).const_mul _

/-- Total integral of `nakagamiSumGroupedPDF a b c` on `Set.Ioi c` equals `1` without any
distinctness assumption on `b`. -/
theorem integral_Ioi_nakagamiSumGroupedPDF {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumGroupedPDF a b c y) = 1 := by
  have hfun :
      nakagamiSumGroupedPDF a b c =
        fun y ↦ ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y := rfl
  have hint_s : ∀ s ∈ Finset.univ.image b,
      IntegrableOn (fun y : ℝ ↦ ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
        groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y) (Ioi c) := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact integrable_finsetSum _ fun k hk ↦
      (integrableOn_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i)).const_mul _
  rw [hfun, integral_finsetSum _ hint_s]
  calc
    (∑ s ∈ Finset.univ.image b,
        ∫ y in Ioi c, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y) =
        ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          groupedNakagamiWeight a b s k * ∫ y in Ioi c, shiftedGammaModePDF s c k y := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rw [integral_finsetSum _ fun k hk ↦
        (integrableOn_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i)).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          groupedNakagamiWeight a b s k := by
      refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rw [integral_Ioi_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i), mul_one]
    _ = 1 := sum_groupedNakagamiWeight_eq_one hL ha hb

/-- Under pairwise distinct scales `b`, `nakagamiSumGroupedPDF` equals `nakagamiSumShiftedPDF`. -/
theorem nakagamiSumGroupedPDF_eq_nakagamiSumShiftedPDF {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c y : ℝ) :
    nakagamiSumGroupedPDF a b c y = nakagamiSumShiftedPDF a b c y := by
  rw [nakagamiSumGroupedPDF_def, nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF,
    Finset.sum_image (fun i _ j _ hEq ↦ by by_contra hne; exact hdist hne hEq)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [groupedNakagamiShape_of_pairwise a hdist i]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [groupedNakagamiWeight_of_pairwise a hb hdist i
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

/-! ### Section 2: Grouped-Scale Unconditional Energy CDF and Closed Form -/

/-- Grouped-scale unconditional energy CDF
$F_T(x \mid \Theta) = \int_c^\infty F_T(x \mid \sigma^2 = y) f_{\sigma^2}(y)\,\mathrm{d}y$
valid for arbitrary positive Gamma scales `0 < b i`. -/
def unconditionalEnergyCDFGrouped {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c x : ℝ) : ℝ :=
  ∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y

/-- Unfolding lemma for `unconditionalEnergyCDFGrouped`. -/
theorem unconditionalEnergyCDFGrouped_def {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c x : ℝ) :
    unconditionalEnergyCDFGrouped N_s a b c x =
      ∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y := by
  rfl

/-- Below support (`x ≤ 0`), `unconditionalEnergyCDF N_s a b c x = 0` when `0 < c`. -/
theorem unconditionalEnergyCDF_of_nonpos {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    {c x : ℝ} (hc : 0 < c) (hx : x ≤ 0) :
    unconditionalEnergyCDF N_s a b c x = 0 := by
  rw [unconditionalEnergyCDF_def,
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦ by
      rw [condEnergyCDF_of_nonpos N_s (hc.trans hy) hx, zero_mul],
    integral_zero]

/-- Below support (`x ≤ 0`), `unconditionalEnergyCDFGrouped N_s a b c x = 0` when `0 < c`. -/
theorem unconditionalEnergyCDFGrouped_of_nonpos {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    (b : Fin L → ℝ) {c x : ℝ} (hc : 0 < c) (hx : x ≤ 0) :
    unconditionalEnergyCDFGrouped N_s a b c x = 0 := by
  rw [unconditionalEnergyCDFGrouped_def,
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦ by
      rw [condEnergyCDF_of_nonpos N_s (hc.trans hy) hx, zero_mul],
    integral_zero]

/-- Measure-theoretic identification of `unconditionalEnergyCDFGrouped` without any distinctness
assumption on `b`. -/
theorem cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDFGrouped {L : ℕ} (hL : 0 < L)
    {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (unconditionalEnergyMeasure N_s a b c) x =
      unconditionalEnergyCDFGrouped N_s a b c x := by
  have : IsProbabilityMeasure (nakagamiSumShiftedMeasure a b c) :=
    isProbabilityMeasure_nakagamiSumShiftedMeasure a hb c
  rw [unconditionalEnergyMeasure_def,
    Measure.cdf_bind (nakagamiSumShiftedMeasure a b c) (condEnergyMeasure N_s)
      (measurable_condEnergyMeasure N_s).aemeasurable
      (Eventually.of_forall fun y ↦ isProbabilityMeasure_condEnergyMeasure N_s y) x,
    nakagamiSumShiftedMeasure_eq_withDensity_grouped hL ha hb c]
  have hmeas_ind :
      Measurable
        (fun y : ℝ ↦ ENNReal.ofReal ((Ioi c).indicator (nakagamiSumGroupedPDF a b c) y)) := by
    have hpdf : Measurable (nakagamiSumGroupedPDF a b c) := by
      rw [show nakagamiSumGroupedPDF a b c = fun y ↦ nakagamiSumGroupedPDF a b c y from rfl]
      simp_rw [nakagamiSumGroupedPDF_def, shiftedGammaModePDF_def]
      fun_prop
    exact (hpdf.indicator measurableSet_Ioi).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_ind
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hset :
      (∫ y : ℝ,
        (ENNReal.ofReal ((Ioi c).indicator (nakagamiSumGroupedPDF a b c) y)).toReal •
          cdf (condEnergyMeasure N_s y) x) =
      ∫ y in Ioi c,
        (ENNReal.ofReal ((Ioi c).indicator (nakagamiSumGroupedPDF a b c) y)).toReal •
          cdf (condEnergyMeasure N_s y) x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp [indicator_of_notMem hy]
  rw [hset, unconditionalEnergyCDFGrouped_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦ ?_
  have hnonneg : 0 ≤ nakagamiSumGroupedPDF a b c y :=
    nakagamiSumGroupedPDF_nonneg ha hb hy.le
  rw [indicator_of_mem hy, ENNReal.toReal_ofReal hnonneg, smul_eq_mul,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN (hc.trans hy) x, mul_comm]

/-- Strict-tail probability `(Ioi γ)` of `unconditionalEnergyMeasure` expressed via
`unconditionalEnergyCDFGrouped` without requiring distinct scales. -/
theorem unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDFGrouped {L : ℕ}
    (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    (unconditionalEnergyMeasure N_s a b c).real (Ioi γ) =
      1 - unconditionalEnergyCDFGrouped N_s a b c γ := by
  have : IsProbabilityMeasure (unconditionalEnergyMeasure N_s a b c) :=
    isProbabilityMeasure_unconditionalEnergyMeasure N_s a hb c
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDFGrouped hL hN ha hb hc γ]

/-- Under pairwise distinct scales `b`, `unconditionalEnergyCDFGrouped` coincides with
`unconditionalEnergyCDF`. -/
theorem unconditionalEnergyCDFGrouped_eq_unconditionalEnergyCDF {L : ℕ} (N_s : ℕ)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c x : ℝ) :
    unconditionalEnergyCDFGrouped N_s a b c x = unconditionalEnergyCDF N_s a b c x := by
  rw [unconditionalEnergyCDFGrouped_def, unconditionalEnergyCDF_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [nakagamiSumGroupedPDF_eq_nakagamiSumShiftedPDF a hb hdist c y]

/-- Closed-form expression for the unconditional CDF of the energy test statistic grouped over the
distinct active-PU Gamma scales `s ∈ Finset.univ.image b` with coalesced integer shapes
`groupedNakagamiShape a b s` (valid even when distinct active primary users share equal scales). -/
def unconditionalEnergyCDFGroupedClosedForm {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    (b : Fin L → ℝ) (c x : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.range N_s, ∑ s ∈ Finset.univ.image b,
    ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s), ∑ j ∈ Finset.range k,
      ((-c) ^ (k - 1 - j) * groupedNakagamiWeight a b s k /
        ((n.factorial : ℝ) * s ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
        ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / s) *
        Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
          (c / s) ((N_s : ℝ) * x / (2 * s)) 1

/-- Unfolding lemma for `unconditionalEnergyCDFGroupedClosedForm`. -/
theorem unconditionalEnergyCDFGroupedClosedForm_def {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    (b : Fin L → ℝ) (c x : ℝ) :
    unconditionalEnergyCDFGroupedClosedForm N_s a b c x =
      1 - ∑ n ∈ Finset.range N_s, ∑ s ∈ Finset.univ.image b,
        ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s), ∑ j ∈ Finset.range k,
          ((-c) ^ (k - 1 - j) * groupedNakagamiWeight a b s k /
            ((n.factorial : ℝ) * s ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
            ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / s) *
            Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
              (c / s) ((N_s : ℝ) * x / (2 * s)) 1 := by
  rfl

private lemma inv_pow_mul_exp_mul_shiftedGammaModePDF_eq' (n : ℕ) (s c A y : ℝ) (k : ℕ) :
    (y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF s c k y =
      (s ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)) := by
  rw [shiftedGammaModePDF_def]
  have hexp :
      Real.exp (-A / y) * Real.exp (-(y - c) / s) =
        Real.exp (-(y - c) / s - A / y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (y ^ n)⁻¹ * Real.exp (-A / y) *
        ((y - c) ^ (k - 1) / (s ^ k * ((k - 1).factorial : ℝ)) * Real.exp (-(y - c) / s)) =
      (s ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * (Real.exp (-A / y) * Real.exp (-(y - c) / s))) := by
      ring
    _ = (s ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)) := by
      rw [hexp]

private lemma integrableOn_inv_pow_mul_exp_mul_nakagamiSumGroupedPDF {L : ℕ} (n : ℕ)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    IntegrableOn
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y)
      (Ioi c) := by
  have hfun :
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y) =
        fun y : ℝ ↦
          ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
            groupedNakagamiWeight a b s k *
              ((y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF s c k y) := by
    ext y
    rw [nakagamiSumGroupedPDF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  refine integrable_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun k hk ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  exact (integrableOn_inv_pow_mul_exp_mul_shiftedGammaModePDF n (Finset.mem_Icc.mp hk).1
    hc (hb i) hA).const_mul _

private lemma condEnergyCDF_mul_nakagamiSumGroupedPDF_eq {L : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (a : Fin L → ℕ) (b : Fin L → ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : c < y) :
    condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y =
      nakagamiSumGroupedPDF a b c y -
        ∑ n ∈ Finset.range N_s,
          ((n.factorial : ℝ)⁻¹ * ((N_s : ℝ) * x / 2) ^ n) *
            ((y ^ n)⁻¹ * Real.exp (-((N_s : ℝ) * x / 2) / y) *
              nakagamiSumGroupedPDF a b c y) := by
  have hy_pos : 0 < y := hc.trans hy
  rw [condEnergyCDF_eq_one_sub_sum hN hy_pos hx, sub_mul, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiv : (N_s : ℝ) * x / (2 * y) = ((N_s : ℝ) * x / 2) / y := by ring
  have hpow : (((N_s : ℝ) * x / 2) / y) ^ n = ((N_s : ℝ) * x / 2) ^ n * (y ^ n)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  have hexp : -(((N_s : ℝ) * x / 2) / y) = -((N_s : ℝ) * x / 2) / y := by ring
  rw [hdiv, hpow, hexp]
  ring

private lemma zpow_div_pow_eq_inv_pow' {s : ℝ} (hs : s ≠ 0) (n : ℕ) {k j : ℕ} (hj : j < k) :
    s ^ (-(n : ℤ) + (j : ℤ) + 1) / s ^ k = (s ^ (k + n - 1 - j))⁻¹ := by
  have hexp :
      (-(n : ℤ) + (j : ℤ) + 1) - (k : ℤ) = -((k + n - 1 - j : ℕ) : ℤ) := by
    omega
  rw [← zpow_natCast s k, ← zpow_sub₀ hs, hexp, zpow_neg, zpow_natCast]

/-- **Generalized Theorem 1 without distinctness hypotheses**: for `0 < L`, `1 ≤ N_s`,
`∀ i, 1 ≤ a i`, arbitrary positive Gamma scales `∀ i, 0 < b i` (including ties), `0 < c`, and
`0 ≤ x`, `unconditionalEnergyCDFGrouped N_s a b c x` equals
`unconditionalEnergyCDFGroupedClosedForm N_s a b c x`. -/
theorem unconditionalEnergyCDFGrouped_eq_closedForm {L : ℕ} (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDFGrouped N_s a b c x =
      unconditionalEnergyCDFGroupedClosedForm N_s a b c x := by
  let A : ℝ := (N_s : ℝ) * x / 2
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) zero_le_two
  have hint_pdf : IntegrableOn (nakagamiSumGroupedPDF a b c) (Ioi c) :=
    integrableOn_nakagamiSumGroupedPDF a hb c
  have hint_sum :
      IntegrableOn
        (fun y : ℝ ↦ ∑ n ∈ Finset.range N_s,
          ((n.factorial : ℝ)⁻¹ * A ^ n) *
            ((y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y))
        (Ioi c) :=
    integrable_finsetSum _ fun n _ ↦
      (integrableOn_inv_pow_mul_exp_mul_nakagamiSumGroupedPDF n a hb hc hA).const_mul _
  have hcongr :
      unconditionalEnergyCDFGrouped N_s a b c x =
        (∫ y in Ioi c, nakagamiSumGroupedPDF a b c y) -
          ∑ n ∈ Finset.range N_s,
            (n.factorial : ℝ)⁻¹ * A ^ n *
              ∫ y in Ioi c,
                (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y := by
    rw [unconditionalEnergyCDFGrouped_def]
    have h1 :
        (∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y) =
          ∫ y in Ioi c,
            (nakagamiSumGroupedPDF a b c y -
              ∑ n ∈ Finset.range N_s,
                ((n.factorial : ℝ)⁻¹ * A ^ n) *
                  ((y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦
        condEnergyCDF_mul_nakagamiSumGroupedPDF_eq hN a b hc hx hy
    rw [h1, integral_sub hint_pdf hint_sum, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, mul_assoc]
    · intro n _
      exact (integrableOn_inv_pow_mul_exp_mul_nakagamiSumGroupedPDF n a hb hc hA).const_mul _
  rw [hcongr, integral_Ioi_nakagamiSumGroupedPDF hL ha hb c,
    unconditionalEnergyCDFGroupedClosedForm_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm :
      (∫ y in Ioi c, (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y) =
        ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
          (groupedNakagamiWeight a b s k / (s ^ k * ((k - 1).factorial : ℝ))) *
            ∫ y in Ioi c, (y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y) := by
    have hfun :
        (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumGroupedPDF a b c y) =
          fun y : ℝ ↦
            ∑ s ∈ Finset.univ.image b, ∑ k ∈ Finset.Icc 1 (groupedNakagamiShape a b s),
              (groupedNakagamiWeight a b s k / (s ^ k * ((k - 1).factorial : ℝ))) *
                ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)) := by
      ext y
      rw [nakagamiSumGroupedPDF_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmode := inv_pow_mul_exp_mul_shiftedGammaModePDF_eq' n s c A y k
      calc
        (y ^ n)⁻¹ * Real.exp (-A / y) *
            (groupedNakagamiWeight a b s k * shiftedGammaModePDF s c k y) =
          groupedNakagamiWeight a b s k *
            ((y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF s c k y) := by ring
        _ = (groupedNakagamiWeight a b s k / (s ^ k * ((k - 1).factorial : ℝ))) *
            ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / s - A / y)) := by
          rw [hmode]; ring
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      · intro k hk
        exact (Real.integrableOn_inv_pow_mul_sub_pow_exp n (Finset.mem_Icc.mp hk).1 hc
          (hb i) hA).const_mul _
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      refine integrable_finsetSum _ fun k hk ↦ ?_
      exact (Real.integrableOn_inv_pow_mul_sub_pow_exp n (Finset.mem_Icc.mp hk).1 hc
        (hb i) hA).const_mul _
  rw [hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  have hsi : 0 < b i := hb i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Real.integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_extendedIncompleteGamma n
    (Finset.mem_Icc.mp hk).1 hc hsi hA, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hdiv : A / b i = (N_s : ℝ) * x / (2 * b i) := by dsimp only [A]; ring
  have hbpow := zpow_div_pow_eq_inv_pow' hsi.ne' n hjk
  rw [hdiv]
  calc
    (n.factorial : ℝ)⁻¹ * A ^ n *
        ((groupedNakagamiWeight a b (b i) k / ((b i) ^ k * ((k - 1).factorial : ℝ))) *
          (((k - 1).choose j : ℝ) * (-c) ^ (k - 1 - j) *
            (b i) ^ (-(n : ℤ) + (j : ℤ) + 1) * Real.exp (c / b i) *
            Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
              (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1)) =
      ((-c) ^ (k - 1 - j) * groupedNakagamiWeight a b (b i) k *
        ((b i) ^ (-(n : ℤ) + (j : ℤ) + 1) / (b i) ^ k) /
          ((n.factorial : ℝ) * ((k - 1).factorial : ℝ))) *
        ((k - 1).choose j : ℝ) * A ^ n * Real.exp (c / b i) *
        Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
          (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1 := by ring
    _ = ((-c) ^ (k - 1 - j) * groupedNakagamiWeight a b (b i) k /
          ((n.factorial : ℝ) * (b i) ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
          ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
          Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
            (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1 := by
      rw [hbpow]
      dsimp only [A]
      ring

/-- Measure-theoretic form of Theorem 1 without distinctness hypotheses: for arbitrary positive
scales `0 < b i`, `cdf (unconditionalEnergyMeasure N_s a b c) x` equals
`unconditionalEnergyCDFGroupedClosedForm N_s a b c x`. -/
theorem cdf_unconditionalEnergyMeasure_eq_groupedClosedForm {L : ℕ} (hL : 0 < L) {N_s : ℕ}
    (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    cdf (unconditionalEnergyMeasure N_s a b c) x =
      unconditionalEnergyCDFGroupedClosedForm N_s a b c x := by
  rw [cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDFGrouped hL hN ha hb hc x,
    unconditionalEnergyCDFGrouped_eq_closedForm hL hN ha hb hc hx]

/-- Strict-tail probability `(Ioi γ)` of `unconditionalEnergyMeasure` in grouped closed form
without distinctness hypotheses. -/
theorem unconditionalEnergyMeasure_real_Ioi_eq_one_sub_groupedClosedForm {L : ℕ} (hL : 0 < L)
    {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) :
    (unconditionalEnergyMeasure N_s a b c).real (Ioi γ) =
      1 - unconditionalEnergyCDFGroupedClosedForm N_s a b c γ := by
  rw [unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDFGrouped
      hL hN ha hb hc γ,
    unconditionalEnergyCDFGrouped_eq_closedForm hL hN ha hb hc hγ]

/-- **End-to-end Theorem 1 on `receivedEnergyTestStatistic` without distinctness hypotheses**
(handling tied scales such as $b_0 = b_1 = 1/2$ in Section IV Fig. 2). -/
theorem cdf_receivedEnergyTestStatistic_unconditional_eq_groupedClosedForm {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    {Θ : OccupancyConfig M} (hΘ : Θ ≠ allIdleConfig M) {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin M → ℝ} (ξ : Fin M → ℝ)
    {σ_h_sq σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin M → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin M ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
        (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
        (noiseHalfVariance σ_w_sq) x := by
  rw [(hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure Θ hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw).map_eq,
    cdf_unconditionalEnergyMeasure_eq_groupedClosedForm (activePUCount_pos_iff.mpr hΘ) hN
      (one_le_activePUParam Θ hm) (activePUParam_pos Θ (puChannelScale_pos hm ξ hd hσh hσs))
      (noiseHalfVariance_pos hσw) hx]

/-- Under pairwise distinct scales `b`, `unconditionalEnergyCDFGroupedClosedForm` coincides with
`unconditionalEnergyCDFClosedForm`. -/
theorem unconditionalEnergyCDFGroupedClosedForm_eq_closedForm {L : ℕ} (N_s : ℕ)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c x : ℝ) :
    unconditionalEnergyCDFGroupedClosedForm N_s a b c x =
      unconditionalEnergyCDFClosedForm N_s a b c x := by
  rw [unconditionalEnergyCDFGroupedClosedForm_def, unconditionalEnergyCDFClosedForm_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_image (fun i _ j _ hEq ↦ by by_contra hne; exact hdist hne hEq)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [groupedNakagamiShape_of_pairwise a hdist i]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [groupedNakagamiWeight_of_pairwise a hb hdist i
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

/-! ### Section 3: Rayleigh End-to-End CDF, Strict Bounds, and Equal-Scale Witness -/

/-- **End-to-end Special Case 1 (Rayleigh fading, Eq. (14))** directly on the composed test
statistic `receivedEnergyTestStatistic`. -/
theorem cdf_receivedEnergyTestStatistic_rayleigh_eq_closedForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {Θ : OccupancyConfig M}
    (hΘ : Θ ≠ allIdleConfig M) {N_s : ℕ} (hN : 1 ≤ N_s)
    {d : Fin M → ℝ} (ξ : Fin M → ℝ) {σ_h_sq σ_s_sq : Fin M → ℝ}
    (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i) (hσs : ∀ i, 0 < σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    (hdist : Pairwise (fun i j ↦
      activePUParam Θ (puChannelScale (fun _ ↦ 1) d ξ σ_h_sq σ_s_sq) i ≠
        activePUParam Θ (puChannelScale (fun _ ↦ 1) d ξ σ_h_sq σ_s_sq) j))
    {h : Fin M → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure ((1 : ℕ) : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin M ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      rayleighEnergyCDFClosedForm N_s
        (activePUParam Θ (puChannelScale (fun _ ↦ 1) d ξ σ_h_sq σ_s_sq))
        (noiseHalfVariance σ_w_sq) x := by
  rw [cdf_receivedEnergyTestStatistic_unconditional_eq_closedForm hΘ hN
      (fun _ ↦ le_rfl) ξ hd hσh hσs hσw hdist hh_meas hh_indep hh_law hsw_indep hs_law
      hw_law h_indep_sw hx,
    activePUParam_const, unconditionalEnergyCDFClosedForm_rayleigh]

private lemma one_sub_condEnergyCDF_pos {N_s : ℕ} (hN : 1 ≤ N_s) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    0 < 1 - condEnergyCDF N_s y x := by
  by_cases hx : 0 ≤ x
  · have hfa := singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN (show 0 < 2 * y by positivity) hx
    rw [noiseHalfVariance_def, show 2 * y / 2 = y by ring] at hfa
    rw [← hfa]
    exact singlePUFalseAlarmProb_pos hN (by positivity) hx
  · rw [condEnergyCDF_of_nonpos N_s hy (not_le.mp hx).le, sub_zero]
    exact zero_lt_one

/-- For `0 < L`, `1 ≤ N_s`, `∀ i, 1 ≤ a i`, `∀ i, 0 < b i`, and `0 < c`, the unconditional energy
CDF is strictly less than `1` at every threshold `x : ℝ`. -/
theorem cdf_unconditionalEnergyMeasure_lt_one {L : ℕ} (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (unconditionalEnergyMeasure N_s a b c) x < 1 := by
  rw [cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDFGrouped hL hN ha hb hc x]
  have hint1 : IntegrableOn (nakagamiSumGroupedPDF a b c) (Ioi c) :=
    integrableOn_nakagamiSumGroupedPDF a hb c
  have hint2 :
      IntegrableOn (fun y : ℝ ↦ condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y) (Ioi c) := by
    refine hint1.mono' ?_ ?_
    · have hmeas_cdf : Measurable (fun y : ℝ ↦ condEnergyCDF N_s y x) := by
        simp_rw [condEnergyCDF_def]
        exact (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk
            (measurable_const.div (measurable_const.mul measurable_id)))).div_const _
      have hmeas_pdf : Measurable (nakagamiSumGroupedPDF a b c) := by
        rw [show nakagamiSumGroupedPDF a b c = fun y ↦ nakagamiSumGroupedPDF a b c y from rfl]
        simp_rw [nakagamiSumGroupedPDF_def, shiftedGammaModePDF_def]
        fun_prop
      exact (hmeas_cdf.mul hmeas_pdf).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : c < y)
      have hpdf : 0 ≤ nakagamiSumGroupedPDF a b c y := nakagamiSumGroupedPDF_nonneg ha hb hy.le
      rw [Real.norm_of_nonneg (mul_nonneg (condEnergyCDF_nonneg N_s y x) hpdf)]
      calc
        condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y ≤
            1 * nakagamiSumGroupedPDF a b c y :=
          mul_le_mul_of_nonneg_right (condEnergyCDF_le_one N_s y x) hpdf
        _ = nakagamiSumGroupedPDF a b c y := one_mul _
  have hdiff_nonneg :
      ∀ y ∈ Ioi c,
        0 ≤ nakagamiSumGroupedPDF a b c y -
          condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y := by
    intro y (hy : c < y)
    have hpdf : 0 ≤ nakagamiSumGroupedPDF a b c y := nakagamiSumGroupedPDF_nonneg ha hb hy.le
    rw [show nakagamiSumGroupedPDF a b c y -
        condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y =
      (1 - condEnergyCDF N_s y x) * nakagamiSumGroupedPDF a b c y by ring]
    exact mul_nonneg (one_sub_condEnergyCDF_pos hN (hc.trans hy) x).le hpdf
  have hsub_nonneg :
      0 ≤ (∫ y in Ioi c, nakagamiSumGroupedPDF a b c y) -
        unconditionalEnergyCDFGrouped N_s a b c x := by
    rw [unconditionalEnergyCDFGrouped_def, ← integral_sub hint1 hint2]
    exact setIntegral_nonneg measurableSet_Ioi hdiff_nonneg
  have hne :
      (∫ y in Ioi c, nakagamiSumGroupedPDF a b c y) -
        unconditionalEnergyCDFGrouped N_s a b c x ≠ 0 := by
    intro h0
    rw [unconditionalEnergyCDFGrouped_def, ← integral_sub hint1 hint2,
      integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nonneg) (hint1.sub hint2)] at h0
    have hpdf_ae : ∀ᵐ y ∂volume.restrict (Ioi c), nakagamiSumGroupedPDF a b c y = 0 := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with y hy_eq (hy_mem : c < y)
      simp only [Pi.zero_apply] at hy_eq
      have hpos := one_sub_condEnergyCDF_pos hN (hc.trans hy_mem) x
      have hmul : (1 - condEnergyCDF N_s y x) * nakagamiSumGroupedPDF a b c y = 0 := by
        linarith [hy_eq]
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    have h1 := integral_Ioi_nakagamiSumGroupedPDF hL ha hb c
    rw [integral_eq_zero_of_ae hpdf_ae] at h1
    norm_num at h1
  have hdiff_pos := lt_of_le_of_ne hsub_nonneg hne.symm
  rw [integral_Ioi_nakagamiSumGroupedPDF hL ha hb c] at hdiff_pos
  linarith

/-- For `1 ≤ N_s`, `1 ≤ m`, `0 < d`, `0 < σ_h_sq`, `0 < σ_s_sq`, `0 < σ_w_sq`, and `0 ≤ γ`,
`singlePUDetectionProb` is strictly positive. -/
theorem singlePUDetectionProb_pos {N_s : ℕ} (hN : 1 ≤ N_s) {m : ℕ} (hm : 1 ≤ m)
    {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq σ_w_sq γ : ℝ} (hd : 0 < d) (hσh : 0 < σ_h_sq)
    (hσs : 0 < σ_s_sq) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    0 < singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ := by
  let a : Fin 1 → ℕ := fun _ ↦ m
  let b : Fin 1 → ℝ := fun _ ↦ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq
  have ha : ∀ i, 1 ≤ a i := fun _ ↦ hm
  have hb : ∀ i, 0 < b i :=
    fun _ ↦ activePUScale_pos ξ (Nat.cast_pos.mpr hm) hd hσh hσs
  have hdist : Pairwise (fun i j : Fin 1 ↦ b i ≠ b j) :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hlt := cdf_unconditionalEnergyMeasure_lt_one (a := a) (b := b) zero_lt_one hN ha hb
    (noiseHalfVariance_pos hσw) γ
  rw [cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF zero_lt_one hN ha hb hdist
      (noiseHalfVariance_pos hσw) γ] at hlt
  rw [singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF hN hm ξ hd hσh hσs hσw hγ]
  linarith

/-- For `1 ≤ N_s`, `1 ≤ m`, `0 < d`, `0 < σ_h_sq`, `0 < σ_s_sq`, `0 < σ_w_sq`, and `0 ≤ γ`,
`singlePUDetectionProb` is at most `1`. -/
theorem singlePUDetectionProb_le_one {N_s : ℕ} (hN : 1 ≤ N_s) {m : ℕ} (hm : 1 ≤ m)
    {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq σ_w_sq γ : ℝ} (hd : 0 < d) (hσh : 0 < σ_h_sq)
    (hσs : 0 < σ_s_sq) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ ≤ 1 := by
  let a : Fin 1 → ℕ := fun _ ↦ m
  let b : Fin 1 → ℝ := fun _ ↦ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq
  have ha : ∀ i, 1 ≤ a i := fun _ ↦ hm
  have hb : ∀ i, 0 < b i :=
    fun _ ↦ activePUScale_pos ξ (Nat.cast_pos.mpr hm) hd hσh hσs
  have hdist : Pairwise (fun i j : Fin 1 ↦ b i ≠ b j) :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have _ : IsProbabilityMeasure (unconditionalEnergyMeasure N_s a b (noiseHalfVariance σ_w_sq)) :=
    isProbabilityMeasure_unconditionalEnergyMeasure N_s a hb _
  have hcdf_nonneg := cdf_nonneg (unconditionalEnergyMeasure N_s a b (noiseHalfVariance σ_w_sq)) γ
  rw [cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF zero_lt_one hN ha hb hdist
      (noiseHalfVariance_pos hσw) γ] at hcdf_nonneg
  rw [singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF hN hm ξ hd hσh hσs hσw hγ]
  linarith

/-- Equal-scale separation (Part 1): for two Rayleigh links with identical nonzero scale `s ≠ 0`,
the ungrouped closed form `rayleighEnergyCDFClosedForm N_s ![s, s] c γ` collapses to `1` under
division-by-zero totalization because each factor `(1 - s / s)⁻¹ = 0⁻¹ = 0`. -/
theorem rayleighEnergyCDFClosedForm_degenerate_eq_one_at_equal_scales
    (N_s : ℕ) {s : ℝ} (hs : s ≠ 0) (c γ : ℝ) :
    rayleighEnergyCDFClosedForm N_s ![s, s] c γ = 1 := by
  have hwt (i : Fin 2) : nakagamiSumWeight (fun _ ↦ 1) ![s, s] i 1 = 0 := by
    rw [nakagamiSumWeight_rayleigh]
    fin_cases i <;> dsimp
    · have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [h0, Finset.prod_singleton]
      simp [div_self hs]
    · have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [h1, Finset.prod_singleton]
      simp [div_self hs]
  simp [rayleighEnergyCDFClosedForm_def, hwt]

/-- Equal-scale separation (Part 2): at any positive scale `0 < s`, `1 ≤ N_s`, `0 < c`, `0 ≤ γ`,
the true Rayleigh two-PU energy CDF equals `unconditionalEnergyCDFGroupedClosedForm` and is
strictly below the ungrouped degenerate value `rayleighEnergyCDFClosedForm N_s ![s, s] c γ = 1`.
-/
theorem cdf_unconditionalEnergyMeasure_lt_rayleigh_equal_scales
    {N_s : ℕ} (hN : 1 ≤ N_s) {s c γ : ℝ} (hs : 0 < s) (hc : 0 < c) (hγ : 0 ≤ γ) :
    cdf (unconditionalEnergyMeasure N_s ![1, 1] ![s, s] c) γ =
        unconditionalEnergyCDFGroupedClosedForm N_s ![1, 1] ![s, s] c γ ∧
      unconditionalEnergyCDFGroupedClosedForm N_s ![1, 1] ![s, s] c γ <
        rayleighEnergyCDFClosedForm N_s ![s, s] c γ := by
  have ha : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hb : ∀ i : Fin 2, 0 < (![s, s] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> exact hs
  have hcdf := cdf_unconditionalEnergyMeasure_eq_groupedClosedForm (L := 2)
    zero_lt_two hN ha hb hc hγ
  have hlt := cdf_unconditionalEnergyMeasure_lt_one (L := 2) zero_lt_two hN ha hb hc γ
  rw [hcdf] at hlt
  rw [rayleighEnergyCDFClosedForm_degenerate_eq_one_at_equal_scales N_s hs.ne']
  exact ⟨hcdf, hlt⟩

end Papers.arxiv_1803_09085

end
