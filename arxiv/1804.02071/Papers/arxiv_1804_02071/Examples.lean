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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1804_02071.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Remark 2.3 Examples, `N = 3` Quantifier Counterexample, and Gaussian Confinement

Complete formalization of Remark 2.3(1), Remark 2.3(3)(a)–(b) (Coulomb/Riesz and logarithmic pair
potentials on `ℝ^d`), the `N = 2` vs `N = 3` quantifier analysis for Assumption `(A1)`, and
concrete Gaussian confinement instantiations for Wei Liu and Liming Wu, *Large deviations for
empirical measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`).

## Main declarations

- `interactionHypothesisA1_iff_perOrder_of_eq_two`: for pair interactions (`N = 2`),
  `InteractionHypothesisA1` and `InteractionHypothesisA1PerOrder` coincide.
- `exists_finite_pos_entropy_of_set_integrable`: Remark 2.3(1) sufficient condition for Eq. (2.9)
  via normalized restriction of `α` to a positive-measure measurable subset `F`.
- `exists_perOrder_counterexample_three_body`,
  `exists_confining_perOrder_counterexample_three_body`: on `Bool` for `N = 3`,
  `InteractionHypothesisA1PerOrder` holds under all standing confining-measure assumptions while
  `freeEnergy = ⊤` identically, `sInf (range freeEnergy) = ⊤`, and `\widetilde{Z}_n = Z_n = 0` for
  all `n ≥ 4`.
- `rieszPairPotential`, `interactionHypothesisA1_rieszPairPotential`: Remark 2.3(3)(a) Coulomb /
  Riesz pair interaction `b |x - y|^{-β}` (`0 < b`, `β < d`, `1 ≤ d`).
- `logPairPotential`, `interactionHypothesisA1_logPairPotential`: Remark 2.3(3)(b)
  logarithmic pair interaction `-b log |x - y|` (`0 < b`, `1 ≤ d`) under polynomial confinement
  moments.
- `gaussianConfinement`, `gaussianConfiningProb`,
  `lintegral_norm_rpow_mul_exp_neg_gaussianConfinement_lt_top`,
  `lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top`,
  `interactionHypothesisA1_coulomb3D`, `interactionHypothesisA1_dysonLog2D`: non-vacuous Gaussian
  confinement `V(x) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin d)` satisfying polynomial and
  sub-Gaussian Wasserstein (`0 < p < 2`) exponential moments, 3D Coulomb, and 2D Dyson log gas.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Section 2.2):
- Assumption `(A1)` (Eqs. (2.9)–(2.10), `main.tex:282–288`):
  `interactionHypothesisA1_iff_perOrder_of_eq_two`, `exists_perOrder_counterexample_three_body`.
- Remark 2.3(1) (`main.tex:295`): `exists_finite_pos_entropy_of_set_integrable`.
- Remark 2.3(3)(a) (`main.tex:304–308`, `314`): `rieszPairPotential`,
  `interactionHypothesisA1_rieszPairPotential`, `interactionHypothesisA1_coulomb3D`.
- Remark 2.3(3)(b) (`main.tex:310–315`): `logPairPotential`,
  `interactionHypothesisA1_logPairPotential`, `interactionHypothesisA1_dysonLog2D`.
- Theorem 2.8 exponential moment hypothesis (Eq. (2.17), `main.tex:375`):
  `lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open scoped ENNReal NNReal

/-! ### 1. Pair-Interaction Quantifier Equivalence and Remark 2.3(1) -/

/-- For pair interactions (`N = 2`), `InteractionHypothesisA1` and
`InteractionHypothesisA1PerOrder` coincide because `Finset.Icc 2 2` is a singleton. -/
theorem interactionHypothesisA1_iff_perOrder_of_eq_two {S : Type*} [MeasurableSpace S]
    {α : ProbabilityMeasure S} {W : InteractionFamily S 2} :
    InteractionHypothesisA1 α W ↔ InteractionHypothesisA1PerOrder α W := by
  refine ⟨fun h ↦ ⟨h.ne_bot, h.symmetric, h.measurable,
      fun k ↦ let ⟨ν, hkl, hp⟩ := h.exists_finite_pos_entropy; ⟨ν, hkl, hp k⟩,
      h.exp_integrable_neg⟩, fun h ↦ ?_⟩
  let k₂ : Finset.Icc 2 2 := ⟨2, by simp⟩
  obtain ⟨ν, hkl, hpos⟩ := h.forall_exists_finite_pos_entropy k₂
  refine ⟨h.ne_bot, h.symmetric, h.measurable, ⟨ν, hkl, fun k ↦ ?_⟩, h.exp_integrable_neg⟩
  have hk : k = k₂ := Subtype.ext (by
    have hk2 := Finset.mem_Icc.1 k.2
    change k.1 = 2
    omega)
  exact hk ▸ hpos

/-- **Remark 2.3(1)** (`main.tex:295`): if `F` is measurable with `α(F) > 0` and
`1_{F^k} W^{(k),+}` is `α^{⊗ k}`-integrable for every `2 ≤ k ≤ N`, then `ν = α(F)⁻¹ α|_F`
satisfies `H(ν | α) < +∞` and `∫ W^{(k),+} dν^{⊗ k} < +∞` for all `2 ≤ k ≤ N`. -/
theorem exists_finite_pos_entropy_of_set_integrable {S : Type*} [MeasurableSpace S] {N : ℕ}
    (α : ProbabilityMeasure S) {F : Set S} (hF_meas : MeasurableSet F)
    (hF_pos : 0 < (α : Measure S) F) {W : InteractionFamily S N}
    (hW_int : ∀ k : Finset.Icc 2 N, ∫⁻ y in Set.pi Set.univ (fun _ : Fin k.1 ↦ F),
      potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞) :
    ∃ ν : ProbabilityMeasure S, klDiv (ν : Measure S) (α : Measure S) < ∞ ∧ ∀ k : Finset.Icc 2 N,
      ∫⁻ y, potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) < ∞ := by
  set c : ℝ≥0∞ := ((α : Measure S) F)⁻¹
  have hF0 : (α : Measure S) F ≠ 0 := hF_pos.ne'
  let g : S → ℝ≥0∞ := F.indicator fun _ ↦ c
  let μ_ν : Measure S := (α : Measure S).withDensity g
  have hg_meas : Measurable g := measurable_const.indicator hF_meas
  have : IsProbabilityMeasure μ_ν := ⟨by
    simp only [μ_ν, g, withDensity_apply _ .univ, Measure.restrict_univ,
      lintegral_indicator hF_meas, setLIntegral_const]
    exact ENNReal.inv_mul_cancel hF0 (measure_ne_top _ _)⟩
  refine ⟨μ_ν.toProbabilityMeasure, ?_, fun k ↦ ?_⟩
  · rw [Measure.coe_toProbabilityMeasure, lt_top_iff_ne_top, klDiv_ne_top_iff]
    have hac : μ_ν ≪ (α : Measure S) := withDensity_absolutelyContinuous _ _
    have hF_ae : ∀ᵐ x ∂μ_ν, x ∈ F := by
      rw [ae_iff, show {x : S | x ∉ F} = Fᶜ from rfl, withDensity_apply _ hF_meas.compl,
        setLIntegral_congr_fun hF_meas.compl fun _ hx ↦ indicator_of_notMem hx _]
      simp
    refine ⟨hac, (integrable_const (Real.log c.toReal)).congr ?_⟩
    filter_upwards [hac (Measure.rnDeriv_withDensity _ hg_meas), hF_ae] with x hrx hxF
    simp only [llr_def, μ_ν, g] at hrx ⊢
    rw [hrx, indicator_of_mem hxF]
  · let B : Set (Fin k.1 → S) := Set.pi Set.univ fun _ : Fin k.1 ↦ F
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ hF_meas
    have hpi : Measure.pi (fun _ : Fin k.1 ↦ (μ_ν.toProbabilityMeasure : Measure S)) =
        (c ^ k.1) • (Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)).restrict B := by
      simp only [Measure.coe_toProbabilityMeasure]
      rw [TauCeti.pi_withDensity (fun _ : Fin k.1 ↦ (α : Measure S)) fun _ ↦ hg_meas]
      ext E hE
      rw [withDensity_apply _ hE, smul_apply, smul_eq_mul, Measure.restrict_apply hE]
      have hprod (y : Fin k.1 → S) : (∏ i, g (y i)) = B.indicator (fun _ ↦ c ^ k.1) y := by
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]
          exact (Finset.prod_congr rfl fun i _ ↦
            indicator_of_mem (mem_univ_pi.1 hy i) _).trans (by simp)
        · obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hy (mem_univ_pi.2 h)
          rw [indicator_of_notMem hy]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, indicator_of_notMem hi])
      simp_rw [hprod]
      rw [lintegral_indicator hB_meas, setLIntegral_const, Measure.restrict_apply hB_meas,
        inter_comm]
    rw [hpi, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_ne_top.2 hF0).lt_top) (hW_int k)

/-! ### 2. `N = 3` Per-Order Quantifier Counterexample on `Bool` -/

private lemma confiningNorm_count_zero_bool :
    confiningNorm (Measure.count : Measure Bool) (fun _ ↦ (0 : EReal)) = 2 := by
  rw [confiningNorm_def, lintegral_fintype]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.sum_pair Bool.false_ne_true]
  simp
  norm_num

private lemma confiningNorm_count_zero_bool_ne_zero :
    confiningNorm (Measure.count : Measure Bool) (fun _ ↦ (0 : EReal)) ≠ 0 := by
  rw [confiningNorm_count_zero_bool]; norm_num

private lemma confiningNorm_count_zero_bool_ne_top :
    confiningNorm (Measure.count : Measure Bool) (fun _ ↦ (0 : EReal)) ≠ ∞ := by
  rw [confiningNorm_count_zero_bool]; simp

private def uniformBoolProb : ProbabilityMeasure Bool :=
  confiningProbMeasure (Measure.count : Measure Bool) (fun _ ↦ (0 : EReal))
    confiningNorm_count_zero_bool_ne_zero confiningNorm_count_zero_bool_ne_top

private lemma uniformBoolProb_singleton (b : Bool) :
    (uniformBoolProb : Measure Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolProb, confiningProbMeasure_toMeasure, confiningNorm_count_zero_bool, smul_apply,
    smul_eq_mul, withDensity_apply _ (measurableSet_singleton b)]
  simp

private def threeBodyCounterPot (k : Finset.Icc 2 3) (y : Fin k.1 → Bool) : EReal :=
  if ∀ i : Fin k.1, y i = !decide (k.1 = 2) then ⊤ else 0

private lemma threeBodyCounterPot_ne_bot (k : Finset.Icc 2 3) (y : Fin k.1 → Bool) :
    threeBodyCounterPot k y ≠ ⊥ := by
  simp only [threeBodyCounterPot]
  split_ifs <;> simp

private lemma threeBodyCounterPot_props :
    InteractionHypothesisA1PerOrder uniformBoolProb threeBodyCounterPot ∧
      (∀ μ : ProbabilityMeasure Bool, freeEnergy uniformBoolProb threeBodyCounterPot μ = ⊤) ∧
      sInf (Set.range (freeEnergy uniformBoolProb threeBodyCounterPot)) = ⊤ ∧
      ∀ n ≥ 4, gibbsPartitionFun (uniformBoolProb : Measure Bool) threeBodyCounterPot n = 0 := by
  have hneg0 (k : Finset.Icc 2 3) (y : Fin k.1 → Bool) :
      potNeg (threeBodyCounterPot k) y = 0 := by
    rw [potNeg_def]
    simp only [threeBodyCounterPot]
    split_ifs <;> simp
  have hpot_nn (k : Finset.Icc 2 3) (y : Fin k.1 → Bool) : 0 ≤ threeBodyCounterPot k y := by
    simp only [threeBodyCounterPot]
    split_ifs <;> simp
  have hfe_top (μ : ProbabilityMeasure Bool) :
      freeEnergy uniformBoolProb threeBodyCounterPot μ = ⊤ := by
    by_cases hdom : klDiv (μ : Measure Bool) (uniformBoolProb : Measure Bool) < ∞ ∧
        HasIntegrableNegPart threeBodyCounterPot μ
    · rw [freeEnergy_of_lt_top hdom.1 hdom.2]
      have hltop_of (k : Finset.Icc 2 3) (hb0 : (μ : Measure Bool) {!decide (k.1 = 2)} ≠ 0) :
          (∑ j : Finset.Icc 2 3, macroscopicInteraction (threeBodyCounterPot j) μ) = ⊤ := by
        let y₀ : Fin k.1 → Bool := fun _ ↦ !decide (k.1 = 2)
        have hmpos : (Measure.pi fun _ : Fin k.1 ↦ (μ : Measure Bool)) {y₀} ≠ 0 := by
          rw [show ({y₀} : Set (Fin k.1 → Bool)) = Set.pi Set.univ fun _ ↦ {!decide (k.1 = 2)} by
            ext y; simp [y₀, funext_iff], Measure.pi_pi]
          simp [pow_ne_zero _ hb0]
        have hl : ∫⁻ y, potPos (threeBodyCounterPot k) y
            ∂(Measure.pi fun _ : Fin k.1 ↦ (μ : Measure Bool)) = ∞ := by
          rw [lintegral_fintype]
          refine top_unique (le_trans ?_ (Finset.single_le_sum (f := fun x ↦
            potPos (threeBodyCounterPot k) x * (Measure.pi fun _ ↦ (μ : Measure Bool)) {x})
            (fun _ _ ↦ bot_le) (Finset.mem_univ y₀)))
          have hp : potPos (threeBodyCounterPot k) y₀ = ∞ := by
            rw [potPos_def]; simp [threeBodyCounterPot, y₀]
          rw [hp, ENNReal.top_mul hmpos]
        have hmk : macroscopicInteraction (threeBodyCounterPot k) μ = ⊤ := by
          rw [macroscopicInteraction_def]; simp [hneg0 k, hl]
        exact top_unique <| hmk ▸ Finset.single_le_sum
          (f := fun j ↦ macroscopicInteraction (threeBodyCounterPot j) μ)
          (fun j _ ↦ by
            rw [macroscopicInteraction_def]
            simp [hneg0 j, EReal.coe_ennreal_nonneg])
          (Finset.mem_univ k)
      have hne : (μ : Measure Bool) {false} ≠ 0 ∨ (μ : Measure Bool) {true} ≠ 0 := by
        by_contra! h0
        have h1 := measure_univ (μ := (μ : Measure Bool))
        rw [← show ({false} ∪ {true} : Set Bool) = Set.univ by ext b; cases b <;> simp,
          measure_union (by simp) (measurableSet_singleton _), h0.1, h0.2, add_zero] at h1
        exact one_ne_zero h1.symm
      rw [hne.elim (fun hf ↦ hltop_of ⟨2, by simp⟩ (by simpa))
        (fun ht ↦ hltop_of ⟨3, by simp⟩ (by simpa)),
        EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    · exact freeEnergy_of_not hdom
  refine ⟨?_, hfe_top, sInf_eq_top.2 fun _ ⟨μ, hμ⟩ ↦ hμ ▸ hfe_top μ, fun n hn ↦ ?_⟩
  · refine ⟨threeBodyCounterPot_ne_bot, fun k σ y ↦ by
      simp only [threeBodyCounterPot, comp_apply]
      exact if_congr ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ h (σ i)⟩ rfl rfl,
      fun _ ↦ measurable_of_countable _, fun k ↦ ?_, fun k lam _ ↦ by simp [hneg0 k]⟩
    let b : Bool := decide (k.1 = 2)
    let i₀ : Fin k.1 := ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
    refine ⟨(Measure.dirac b).toProbabilityMeasure, ?_, ?_⟩
    · rw [Measure.coe_toProbabilityMeasure, lt_top_iff_ne_top, klDiv_ne_top_iff]
      refine ⟨fun s hs ↦ ?_, integrable_dirac (by simp)⟩
      by_cases hbs : b ∈ s
      · have hle : (uniformBoolProb : Measure Bool) {b} ≤ (uniformBoolProb : Measure Bool) s :=
          measure_mono (singleton_subset_iff.2 hbs)
        rw [uniformBoolProb_singleton b, hs, nonpos_iff_eq_zero] at hle
        exact absurd hle (by norm_num)
      · rw [Measure.dirac_apply, indicator_of_notMem hbs]
    · rw [Measure.coe_toProbabilityMeasure, lintegral_fintype, Finset.sum_eq_zero fun y _ ↦ ?_]
      · exact ENNReal.zero_lt_top
      · by_cases hy : ∀ i : Fin k.1, y i = !b
        · rw [show ({y} : Set (Fin k.1 → Bool)) = Set.pi Set.univ fun i ↦ {y i} by
            ext z; simp [funext_iff], Measure.pi_pi,
            Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
          rw [hy i₀]; cases b <;> simp
        · rw [potPos_def]; simp [threeBodyCounterPot, b, hy]
  · have hf0 (x : Fin n → Bool) :
        EReal.exp (-(((n : ℝ) : EReal) * interactionUStatSum threeBodyCounterPot x)) = 0 := by
      have hu_nn (k : Finset.Icc 2 3) : 0 ≤ erealUStat (threeBodyCounterPot k) x := by
        rw [erealUStat_def]
        exact mul_nonneg (EReal.coe_nonneg.2 (by positivity))
          (Finset.sum_nonneg fun e _ ↦ hpot_nn k (x ∘ e))
      have htop_of (k : Finset.Icc 2 3)
          (hc : k.1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i = !decide (k.1 = 2)).card) :
          interactionUStatSum threeBodyCounterPot x = ⊤ := by
        set S_b := Finset.univ.filter fun i : Fin n ↦ x i = !decide (k.1 = 2)
        let e₀ : Fin k.1 ↪ Fin n := (Fin.castLEEmb hc).trans (S_b.orderEmbOfFin rfl).toEmbedding
        have : Nonempty (Fin k.1 ↪ Fin n) := ⟨e₀⟩
        have hall (i : Fin k.1) : x (e₀ i) = !decide (k.1 = 2) :=
          (Finset.mem_filter.1 (S_b.orderEmbOfFin_mem rfl (Fin.castLE hc i))).2
        have hs_top : (∑ e : Fin k.1 ↪ Fin n, threeBodyCounterPot k (x ∘ e)) = ⊤ :=
          top_unique <| (show threeBodyCounterPot k (x ∘ e₀) = ⊤ by
            simp [threeBodyCounterPot, hall]) ▸ Finset.single_le_sum
              (f := fun e : Fin k.1 ↪ Fin n ↦ threeBodyCounterPot k (x ∘ e))
              (fun e _ ↦ hpot_nn k (x ∘ e)) (Finset.mem_univ e₀)
        have hu_top : erealUStat (threeBodyCounterPot k) x = ⊤ := by
          rw [erealUStat_def, hs_top, EReal.coe_mul_top_of_pos
            (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))]
        rw [interactionUStatSum_def]
        exact top_unique <| hu_top ▸
          Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ k)
      let F := Finset.univ.filter fun i : Fin n ↦ x i = false
      let T := Finset.univ.filter fun i : Fin n ↦ x i = true
      have hcard : F.card + T.card = n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by
          simp [h1] at h2), show F ∪ T = .univ by ext i; cases hi : x i <;> simp [F, T, hi]]
        simp
      rw [(by omega : 2 ≤ F.card ∨ 3 ≤ T.card).elim (fun hF ↦ htop_of ⟨2, by simp⟩ (by simpa))
        (fun hT ↦ htop_of ⟨3, by simp⟩ (by simpa)),
        EReal.coe_mul_top_of_pos (Nat.cast_pos.2 (by omega)), EReal.neg_top, EReal.exp_bot]
    rw [gibbsPartitionFun_eq_lintegral]
    simp_rw [neg_mul, hf0, lintegral_const, zero_mul]

/-- **Per-order vs. common-witness separation (`N = 3`, `main.tex:282–288` & Eq. (2.11))**: on the
Polish Borel space `Bool`, `InteractionHypothesisA1PerOrder α W` holds while `freeEnergy α W = ⊤`
identically, `sInf (Set.range (freeEnergy α W)) = ⊤` (violating Eq. (2.11)), and
`gibbsPartitionFun α W n = 0` for all `n ≥ 4`. -/
theorem exists_perOrder_counterexample_three_body :
    ∃ (α : ProbabilityMeasure Bool) (W : InteractionFamily Bool 3),
      InteractionHypothesisA1PerOrder α W ∧
        (∀ μ : ProbabilityMeasure Bool, freeEnergy α W μ = ⊤) ∧
        sInf (Set.range (freeEnergy α W)) = ⊤ ∧
        ∀ n ≥ 4, gibbsPartitionFun (α : Measure Bool) W n = 0 :=
  ⟨uniformBoolProb, threeBodyCounterPot, threeBodyCounterPot_props⟩

/-- Confining-measure form of the `N = 3` counterexample: on the Polish Borel space `Bool` with
`σ`-finite reference measure `m = Measure.count` and measurable confinement `V = 0` (`C = 2`), all
standing assumptions of Section 2.2 hold alongside `InteractionHypothesisA1PerOrder`, while both
`rawPartitionFun` and `gibbsPartitionFun` vanish for `n ≥ 4` and `sInf (range freeEnergy) = ⊤`. -/
theorem exists_confining_perOrder_counterexample_three_body :
    PolishSpace Bool ∧ BorelSpace Bool ∧
      ∃ (m : Measure Bool) (_ : SigmaFinite m) (V : Bool → EReal)
        (hC0 : confiningNorm m V ≠ 0) (hCtop : confiningNorm m V ≠ ∞)
        (W : InteractionFamily Bool 3),
        (∀ x, V x ≠ ⊥) ∧ Measurable V ∧
          InteractionHypothesisA1PerOrder (confiningProbMeasure m V hC0 hCtop) W ∧
          (∀ μ, freeEnergy (confiningProbMeasure m V hC0 hCtop) W μ = ⊤) ∧
          sInf (Set.range (freeEnergy (confiningProbMeasure m V hC0 hCtop) W)) = ⊤ ∧
          ∀ n ≥ 4, rawPartitionFun m V W n = 0 ∧
            gibbsPartitionFun (confiningProbMeasure m V hC0 hCtop : Measure Bool) W n = 0 := by
  rcases threeBodyCounterPot_props with ⟨hA1, hfe, hinf, hZ⟩
  refine ⟨inferInstance, inferInstance, Measure.count, inferInstance, fun _ ↦ 0,
    confiningNorm_count_zero_bool_ne_zero, confiningNorm_count_zero_bool_ne_top,
    threeBodyCounterPot, fun _ ↦ by simp, measurable_const, hA1, hfe, hinf, fun n hn ↦ ?_⟩
  have hZ0 := hZ n hn
  refine ⟨?_, hZ0⟩
  rw [rawPartitionFun_eq_pow_mul_gibbsPartitionFun (Measure.count : Measure Bool)
    (fun _ ↦ by simp) measurable_const threeBodyCounterPot_ne_bot
    (fun _ ↦ measurable_of_countable _)
    confiningNorm_count_zero_bool_ne_zero confiningNorm_count_zero_bool_ne_top n]
  have hmul := congrArg (confiningNorm (Measure.count : Measure Bool) (fun _ ↦ 0) ^ n * ·) hZ0
  simpa [uniformBoolProb] using hmul.trans (mul_zero _)

/-! ### 3. Remark 2.3(3)(a)–(b): Coulomb / Riesz and Logarithmic Pair Potentials on `ℝ^d` -/

/-- **Remark 2.3(3)(a)** (`main.tex:308`): Riesz / Coulomb pair interaction
`W^{(2)}(x, y) = b |x - y|^{-β}` on `EuclideanSpace ℝ (Fin d)` (taking value `+∞` on the diagonal
when `0 < β`, `b` when `β = 0`, and `0` when `β < 0`). -/
def rieszPairPotential {d : ℕ} (b β : ℝ) :
    InteractionFamily (EuclideanSpace ℝ (Fin d)) 2 :=
  fun k y ↦
    let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
    let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
    if x₀ = x₁ then
      if 0 < β then ⊤ else if β = 0 then (b : EReal) else 0
    else ((b * ‖x₀ - x₁‖ ^ (-β) : ℝ) : EReal)

/-- Definitional formula for `rieszPairPotential`. -/
theorem rieszPairPotential_def {d : ℕ} (b β : ℝ) :
    rieszPairPotential (d := d) b β = fun k y ↦
      let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      if x₀ = x₁ then
        if 0 < β then ⊤ else if β = 0 then (b : EReal) else 0
      else ((b * ‖x₀ - x₁‖ ^ (-β) : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `rieszPairPotential`. -/
@[simp] theorem rieszPairPotential_apply {d : ℕ} (b β : ℝ) (k : Finset.Icc 2 2)
    (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) :
    rieszPairPotential b β k y =
      if y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ =
          y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ then
        if 0 < β then ⊤ else if β = 0 then (b : EReal) else 0
      else ((b * ‖y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ -
        y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩‖ ^ (-β) : ℝ) : EReal) := by rfl

/-- **Remark 2.3(3)(b)** (`main.tex:310`): logarithmic pair interaction
`W^{(2)}(x, y) = -b log |x - y|` on `EuclideanSpace ℝ (Fin d)` (`+∞` on the diagonal `x = y`). -/
def logPairPotential {d : ℕ} (b : ℝ) :
    InteractionFamily (EuclideanSpace ℝ (Fin d)) 2 :=
  fun k y ↦
    let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
    let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
    if x₀ = x₁ then ⊤ else ((-b * Real.log ‖x₀ - x₁‖ : ℝ) : EReal)

/-- Definitional formula for `logPairPotential`. -/
theorem logPairPotential_def {d : ℕ} (b : ℝ) :
    logPairPotential (d := d) b = fun k y ↦
      let x₀ := y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      let x₁ := y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩
      if x₀ = x₁ then ⊤ else ((-b * Real.log ‖x₀ - x₁‖ : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `logPairPotential`. -/
@[simp] theorem logPairPotential_apply {d : ℕ} (b : ℝ) (k : Finset.Icc 2 2)
    (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) :
    logPairPotential b k y =
      if y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ =
          y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ then ⊤
      else ((-b * Real.log ‖y ⟨0, by have := (Finset.mem_Icc.1 k.2).1; omega⟩ -
        y ⟨1, by have := (Finset.mem_Icc.1 k.2).1; omega⟩‖ : ℝ) : EReal) := by rfl

private lemma fin_icc_two_eq (k : Finset.Icc 2 2) : k.1 = 2 := by
  have hk := Finset.mem_Icc.1 k.2
  omega

private lemma perm_fin_two_pair {S : Type*} {k : Finset.Icc 2 2} (σ : Equiv.Perm (Fin k.1))
    (y : Fin k.1 → S) :
    let i₀ : Fin k.1 := ⟨0, by have := fin_icc_two_eq k; omega⟩
    let i₁ : Fin k.1 := ⟨1, by have := fin_icc_two_eq k; omega⟩
    (y (σ i₀) = y i₀ ∧ y (σ i₁) = y i₁) ∨ (y (σ i₀) = y i₁ ∧ y (σ i₁) = y i₀) := by
  intro i₀ i₁
  have hk := fin_icc_two_eq k
  have hne : σ i₀ ≠ σ i₁ := σ.injective.ne (by simp [Fin.ext_iff, i₀, i₁])
  have hc0 : (σ i₀).1 = 0 ∨ (σ i₀).1 = 1 := by omega
  have hc1 : (σ i₁).1 = 0 ∨ (σ i₁).1 = 1 := by omega
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · exact absurd (Fin.ext (h0.trans h1.symm)) hne
  · left
    exact ⟨congrArg y (Fin.ext h0), congrArg y (Fin.ext h1)⟩
  · right
    exact ⟨congrArg y (Fin.ext h0), congrArg y (Fin.ext h1)⟩
  · exact absurd (Fin.ext (h0.trans h1.symm)) hne

private def piTwoEquiv {S : Type*} [MeasurableSpace S] (k : Finset.Icc 2 2) :
    (Fin k.1 → S) ≃ᵐ S × S :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ S) (finCongr (fin_icc_two_eq k))).trans
    MeasurableEquiv.finTwoArrow

private lemma piTwoEquiv_measurePreserving {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] (k : Finset.Icc 2 2) :
    MeasurePreserving (piTwoEquiv k) (Measure.pi fun _ : Fin k.1 ↦ μ) (μ.prod μ) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ S) (finCongr (fin_icc_two_eq k)))
      (Measure.pi fun _ : Fin k.1 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ μ) (finCongr (fin_icc_two_eq k))
  have h2 : MeasurePreserving MeasurableEquiv.finTwoArrow
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  exact h2.comp h1

private lemma piTwoEquiv_preimage_prod {S : Type*} [MeasurableSpace S]
    (k : Finset.Icc 2 2) (F : Set S) :
    piTwoEquiv k ⁻¹' (F ×ˢ F) = Set.pi Set.univ (fun _ : Fin k.1 ↦ F) := by
  ext y
  have hk := fin_icc_two_eq k
  simp only [piTwoEquiv, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    forall_true_left, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply,
    MeasurableEquiv.coe_piCongrLeft]
  constructor
  · rintro ⟨h0, h1⟩ i
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi with h | h
    · have h' : (finCongr hk) i = 0 := Fin.ext (by simp [h])
      have h'' := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) y i
      rw [h'] at h''
      exact h'' ▸ h0
    · have h' : (finCongr hk) i = 1 := Fin.ext (by simp [h])
      have h'' := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) y i
      rw [h'] at h''
      exact h'' ▸ h1
  · intro hy
    have h0' : Equiv.piCongrLeft (fun _ : Fin 2 ↦ S) (finCongr hk) y 0 =
        y ⟨0, by omega⟩ := by
      have h' : (finCongr hk) ⟨0, by omega⟩ = 0 := Fin.ext (by simp)
      rw [← h']
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) y ⟨0, by omega⟩
    have h1' : Equiv.piCongrLeft (fun _ : Fin 2 ↦ S) (finCongr hk) y 1 =
        y ⟨1, by omega⟩ := by
      have h' : (finCongr hk) ⟨1, by omega⟩ = 1 := Fin.ext (by simp)
      rw [← h']
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) y ⟨1, by omega⟩
    exact ⟨h0'.symm ▸ hy _, h1'.symm ▸ hy _⟩

private lemma piTwoEquiv_symm_fst_snd {S : Type*} [MeasurableSpace S]
    (k : Finset.Icc 2 2) (p : S × S) :
    (piTwoEquiv k).symm p ⟨0, by have := fin_icc_two_eq k; omega⟩ = p.1 ∧
      (piTwoEquiv k).symm p ⟨1, by have := fin_icc_two_eq k; omega⟩ = p.2 := by
  have hk := fin_icc_two_eq k
  have hpk : piTwoEquiv k ((piTwoEquiv k).symm p) = p := (piTwoEquiv k).apply_symm_apply p
  have h0' : (piTwoEquiv k ((piTwoEquiv k).symm p)).1 =
      (piTwoEquiv k).symm p ⟨0, by omega⟩ := by
    simp only [piTwoEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply,
      MeasurableEquiv.coe_piCongrLeft]
    have h' : (finCongr hk) ⟨0, by omega⟩ = 0 := Fin.ext (by simp)
    rw [← h']
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) _ _
  have h1' : (piTwoEquiv k ((piTwoEquiv k).symm p)).2 =
      (piTwoEquiv k).symm p ⟨1, by omega⟩ := by
    simp only [piTwoEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply,
      MeasurableEquiv.coe_piCongrLeft]
    have h' : (finCongr hk) ⟨1, by omega⟩ = 1 := Fin.ext (by simp)
    rw [← h']
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ S) (finCongr hk) _ _
  exact ⟨h0'.symm.trans (congrArg Prod.fst hpk), h1'.symm.trans (congrArg Prod.snd hpk)⟩

private lemma exists_pos_measure_ball_lower_bound {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm volume V ≠ 0) (hCtop : confiningNorm volume V ≠ ∞) :
    ∃ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let L : ℝ := (n : ℝ) + 1
      let F : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ R ∧ ((-L : ℝ) : EReal) ≤ V x}
      MeasurableSet F ∧
        0 < (confiningProbMeasure volume V hC0 hCtop :
          Measure (EuclideanSpace ℝ (Fin d))) F := by
  let α := confiningProbMeasure volume V hC0 hCtop
  let F : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x | ‖x‖ ≤ (n : ℝ) + 1 ∧ ((-((n : ℝ) + 1) : ℝ) : EReal) ≤ V x}
  have hF_meas (n : ℕ) : MeasurableSet (F n) :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le measurable_const hV_meas)
  have hmono : Monotone F := by
    intro m n hmn x hx
    have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    refine ⟨hx.1.trans (by linarith), le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hx.2⟩
  have huniv : (⋃ n : ℕ, F n) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ?_
    rcases eq_or_ne (V x) ⊤ with htop | htop
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact ⟨n, by linarith, htop ▸ le_top⟩
    · lift V x to ℝ using ⟨htop, hV_bot x⟩ with r hr
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ (-r))
      have h1 : ‖x‖ ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hn.trans (by linarith))
      have h2 : ((-((n : ℝ) + 1) : ℝ) : EReal) ≤ V x :=
        hr ▸ EReal.coe_le_coe_iff.2 (by have := (le_max_right ‖x‖ (-r)).trans hn; linarith)
      exact ⟨n, h1, h2⟩
  have hsup : (⨆ n : ℕ, (α : Measure (EuclideanSpace ℝ (Fin d))) (F n)) = 1 := by
    rw [← hmono.measure_iUnion, huniv, measure_univ]
  have hex : ∃ n : ℕ, (0 : ℝ≥0∞) < (α : Measure (EuclideanSpace ℝ (Fin d))) (F n) :=
    lt_iSup_iff.1 (hsup ▸ zero_lt_one)
  rcases hex with ⟨n, hn⟩
  exact ⟨n, hF_meas n, hn⟩

private lemma restricting_confining_le_smul_volume {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    (hV_meas : Measurable V)
    (hC0 : confiningNorm volume V ≠ 0) (hCtop : confiningNorm volume V ≠ ∞)
    (R L : ℝ) :
    let α := confiningProbMeasure volume V hC0 hCtop
    let F : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ R ∧ ((-L : ℝ) : EReal) ≤ V x}
    (α : Measure (EuclideanSpace ℝ (Fin d))).restrict F ≤
      ((confiningNorm volume V)⁻¹ * ENNReal.ofReal (Real.exp L)) •
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict F := by
  intro α F
  let C := confiningNorm (volume : Measure (EuclideanSpace ℝ (Fin d))) V
  have hF_meas : MeasurableSet F :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le measurable_const hV_meas)
  have h1 : (α : Measure (EuclideanSpace ℝ (Fin d))).restrict F =
      C⁻¹ • ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict F).withDensity
        (fun x ↦ EReal.exp (-V x)) := by
    rw [confiningProbMeasure_toMeasure, Measure.restrict_smul,
      restrict_withDensity hF_meas (fun x ↦ EReal.exp (-V x))]
  have h2 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict F).withDensity
      (fun x ↦ EReal.exp (-V x)) ≤
      ENNReal.ofReal (Real.exp L) • (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict F := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    refine ae_restrict_of_forall_mem hF_meas fun x hx ↦ ?_
    have hx_le : -V x ≤ (L : EReal) := by
      have hneg := EReal.neg_le_neg_iff.2 hx.2
      rwa [← EReal.coe_neg, neg_neg] at hneg
    calc EReal.exp (-V x) ≤ EReal.exp (L : EReal) := EReal.exp_monotone hx_le
      _ = ENNReal.ofReal (Real.exp L) := EReal.exp_coe L
  rw [h1, mul_smul]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.le_iff.1 h2 s hs) (by simp)

private lemma setLIntegral_prod_potPos_lt_top_of_rpow_bound {d : ℕ} (hd : 1 ≤ d)
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm volume V ≠ 0) (hCtop : confiningNorm volume V ≠ ∞)
    {W : InteractionFamily (EuclideanSpace ℝ (Fin d)) 2}
    (hW_meas : ∀ k, Measurable (W k))
    {s M : ℝ} (hs : -(d : ℝ) < s)
    (hbound : ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      ∀ k : Finset.Icc 2 2, potPos (W k) ((piTwoEquiv k).symm (x, y)) ≤
        ENNReal.ofReal M * ‖x - y‖ₑ ^ s) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      klDiv (ν : Measure (EuclideanSpace ℝ (Fin d)))
          (confiningProbMeasure volume V hC0 hCtop :
            Measure (EuclideanSpace ℝ (Fin d))) < ∞ ∧
        ∀ k : Finset.Icc 2 2,
          ∫⁻ y, potPos (W k) y
            ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure (EuclideanSpace ℝ (Fin d)))) < ∞ := by
  let α := confiningProbMeasure volume V hC0 hCtop
  obtain ⟨n, hF_meas, hF_pos⟩ := exists_pos_measure_ball_lower_bound hV_bot hV_meas hC0 hCtop
  let R : ℝ := (n : ℝ) + 1
  let L : ℝ := (n : ℝ) + 1
  let F : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ R ∧ ((-L : ℝ) : EReal) ≤ V x}
  refine exists_finite_pos_entropy_of_set_integrable α hF_meas hF_pos fun k ↦ ?_
  have hpi :
      ∫⁻ y in Set.pi Set.univ (fun _ : Fin k.1 ↦ F),
          potPos (W k) y ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure _)) =
        ∫⁻ p in F ×ˢ F, potPos (W k) ((piTwoEquiv k).symm p)
          ∂((α : Measure _).prod (α : Measure _)) := by
    have hmp := piTwoEquiv_measurePreserving (α : Measure (EuclideanSpace ℝ (Fin d))) k
    rw [← piTwoEquiv_preimage_prod k F,
      ← hmp.setLIntegral_comp_preimage_emb (piTwoEquiv k).measurableEmbedding
        (fun p ↦ potPos (W k) ((piTwoEquiv k).symm p)) (F ×ˢ F)]
    refine setLIntegral_congr_fun ((hF_meas.prod hF_meas).preimage (piTwoEquiv k).measurable) ?_
    intro y _
    simp
  rw [hpi]
  let c : ℝ≥0∞ := (confiningNorm (volume : Measure (EuclideanSpace ℝ (Fin d))) V)⁻¹ *
    ENNReal.ofReal (Real.exp L)
  have hc_top : c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hC0) ENNReal.ofReal_ne_top
  have hα_le : (α : Measure (EuclideanSpace ℝ (Fin d))).restrict F ≤
      c • (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict F :=
    restricting_confining_le_smul_volume hV_meas hC0 hCtop R L
  have hprod_le : ((α : Measure _).prod (α : Measure _)).restrict (F ×ˢ F) ≤
      (c * c) • ((volume : Measure _).prod (volume : Measure _)).restrict (F ×ˢ F) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    calc ((α : Measure _).restrict F).prod ((α : Measure _).restrict F)
        ≤ (c • (volume : Measure _).restrict F).prod (c • (volume : Measure _).restrict F) :=
          Measure.prod_mono hα_le hα_le
      _ = (c * c) • ((volume : Measure _).restrict F).prod ((volume : Measure _).restrict F) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hvol_bound :
      ∫⁻ p in F ×ˢ F, potPos (W k) ((piTwoEquiv k).symm p)
          ∂((volume : Measure _).prod (volume : Measure _)) < ∞ := by
    have hae_meas : AEMeasurable (fun p ↦ potPos (W k) ((piTwoEquiv k).symm p))
        (((volume : Measure _).prod (volume : Measure _)).restrict (F ×ˢ F)) :=
      ((measurable_potPos (hW_meas k)).comp (piTwoEquiv k).symm.measurable).aemeasurable
    rw [setLIntegral_prod _ hae_meas]
    have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < s := by
      simpa [finrank_euclideanSpace_fin] using hs
    have hR0 : 0 ≤ 2 * R := by dsimp [R]; positivity
    have hE_nontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hnull : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      have : (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot :=
        Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin d)) 0
      infer_instance
    let K : ℝ≥0∞ := ENNReal.ofReal M *
      ENNReal.ofReal ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ((2 * R) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s)))
    have hinner (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ F) :
        ∫⁻ y in F, potPos (W k) ((piTwoEquiv k).symm (x, y)) ∂volume ≤ K := by
      have h1 : ∫⁻ y in F, potPos (W k) ((piTwoEquiv k).symm (x, y)) ∂volume ≤
          ∫⁻ y in F, ENNReal.ofReal M * ‖x - y‖ₑ ^ s ∂volume :=
        setLIntegral_mono_ae' hF_meas <|
          (Measure.ae_ne volume x).mono fun y hy _ ↦ hbound x y hy.symm k
      have hsub : F ⊆ Metric.closedBall x (2 * R) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + R := add_le_add hy.1 hx.1
          _ = 2 * R := by ring
      have hcm : ∫⁻ y in Metric.closedBall x (2 * R), ENNReal.ofReal M * ‖x - y‖ₑ ^ s ∂volume =
          ENNReal.ofReal M * ∫⁻ y in Metric.closedBall x (2 * R), ‖x - y‖ₑ ^ s ∂volume :=
        lintegral_const_mul _
          ((measurable_eNorm.comp (measurable_const.sub measurable_id)).pow_const s)
      calc ∫⁻ y in F, potPos (W k) ((piTwoEquiv k).symm (x, y)) ∂volume
          ≤ ∫⁻ y in F, ENNReal.ofReal M * ‖x - y‖ₑ ^ s ∂volume := h1
        _ ≤ ∫⁻ y in Metric.closedBall x (2 * R), ENNReal.ofReal M * ‖x - y‖ₑ ^ s ∂volume :=
            lintegral_mono_set hsub
        _ = ENNReal.ofReal M * ∫⁻ y in Metric.closedBall x (2 * R), ‖x - y‖ₑ ^ s ∂volume := hcm
        _ = K := by
            rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow hdim hR0 x]
    have hK_top : K < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hF_sub : F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hF_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))) F < ∞ :=
      (measure_mono hF_sub).trans_lt measure_closedBall_lt_top
    calc ∫⁻ x in F, ∫⁻ y in F, potPos (W k) ((piTwoEquiv k).symm (x, y)) ∂volume ∂volume
        ≤ ∫⁻ _ in F, K ∂volume := setLIntegral_mono' hF_meas hinner
      _ = K * (volume : Measure (EuclideanSpace ℝ (Fin d))) F := setLIntegral_const F K
      _ < ∞ := ENNReal.mul_lt_top hK_top hF_vol
  calc ∫⁻ p in F ×ˢ F, potPos (W k) ((piTwoEquiv k).symm p)
          ∂((α : Measure _).prod (α : Measure _))
      ≤ ∫⁻ p, potPos (W k) ((piTwoEquiv k).symm p)
          ∂((c * c) • ((volume : Measure _).prod (volume : Measure _)).restrict (F ×ˢ F)) :=
        lintegral_mono' hprod_le le_rfl
    _ = (c * c) * ∫⁻ p in F ×ˢ F, potPos (W k) ((piTwoEquiv k).symm p)
          ∂((volume : Measure _).prod (volume : Measure _)) := lintegral_smul_measure _ _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hc_top.lt_top hc_top.lt_top) hvol_bound

private lemma rieszPairPotential_ne_bot {d : ℕ} (b β : ℝ) (k : Finset.Icc 2 2)
    (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) : rieszPairPotential b β k y ≠ ⊥ := by
  rw [rieszPairPotential_apply]
  split_ifs
  · simp
  · exact EReal.coe_ne_bot b
  · exact EReal.coe_ne_bot 0
  · exact EReal.coe_ne_bot _

private lemma rieszPairPotential_symmetric {d : ℕ} (b β : ℝ) (k : Finset.Icc 2 2) :
    IsSymmetricKernel (rieszPairPotential b β k :
      (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) := by
  rw [isSymmetricKernel_iff]
  intro σ y
  rcases perm_fin_two_pair σ y with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [rieszPairPotential_apply, comp_apply, h0, h1]
  · simp only [rieszPairPotential_apply, comp_apply, h0, h1]
    have heq : (y ⟨1, by have := fin_icc_two_eq k; omega⟩ =
        y ⟨0, by have := fin_icc_two_eq k; omega⟩) ↔
        (y ⟨0, by have := fin_icc_two_eq k; omega⟩ =
        y ⟨1, by have := fin_icc_two_eq k; omega⟩) := eq_comm
    simp only [heq, norm_sub_rev]

private lemma rieszPairPotential_measurable {d : ℕ} (b β : ℝ) (k : Finset.Icc 2 2) :
    Measurable (rieszPairPotential b β k :
      (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) := by
  have hk := fin_icc_two_eq k
  let i₀ : Fin k.1 := ⟨0, by omega⟩
  let i₁ : Fin k.1 := ⟨1, by omega⟩
  have hdiag : MeasurableSet {y : Fin k.1 → EuclideanSpace ℝ (Fin d) | y i₀ = y i₁} :=
    (isClosed_eq (continuous_apply i₀) (continuous_apply i₁)).measurableSet
  have hfun : (rieszPairPotential b β k : (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) =
      fun y ↦ if y i₀ = y i₁ then
        (if 0 < β then ⊤ else if β = 0 then (b : EReal) else 0)
      else ((b * ‖y i₀ - y i₁‖ ^ (-β) : ℝ) : EReal) := rfl
  rw [hfun]
  refine Measurable.ite hdiag measurable_const ?_
  have hnorm : Measurable fun y : Fin k.1 → EuclideanSpace ℝ (Fin d) ↦ ‖y i₀ - y i₁‖ :=
    measurable_norm.comp ((measurable_pi_apply i₀).sub (measurable_pi_apply i₁))
  exact (measurable_const.mul (hnorm.pow_const (-β))).coe_real_ereal

/-- **Remark 2.3(3)(a)** (`main.tex:304–308`): on `ℝ^d` (`d ≥ 1`), the Riesz /
Coulomb pair potential `W^{(2)}(x, y) = b |x - y|^{-β}` with `b > 0` and `β < d` satisfies
Assumption `(A1)` for any confining probability measure `α = C⁻¹ e^{-V} dx`. -/
theorem interactionHypothesisA1_rieszPairPotential {d : ℕ} (hd : 1 ≤ d) {b β : ℝ}
    (hb : 0 < b) (hβ : β < d) {V : EuclideanSpace ℝ (Fin d) → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm volume V ≠ 0) (hCtop : confiningNorm volume V ≠ ∞) :
    InteractionHypothesisA1 (confiningProbMeasure volume V hC0 hCtop)
      (rieszPairPotential b β) := by
  have hnn (k : Finset.Icc 2 2) (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) :
      0 ≤ rieszPairPotential b β k y := by
    rw [rieszPairPotential_apply]
    split_ifs with hxy hβp hβ0
    · exact le_top
    · exact EReal.coe_nonneg.2 hb.le
    · exact le_rfl
    · exact EReal.coe_nonneg.2 (mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _))
  have hneg0 (k : Finset.Icc 2 2) (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) :
      potNeg (rieszPairPotential b β k) y = 0 := by
    have hneg_le : -rieszPairPotential b β k y ≤ 0 := by
      simpa using EReal.neg_le_neg_iff.2 (hnn k y)
    rw [potNeg_def, max_eq_right hneg_le, EReal.toReal_zero]
  refine ⟨rieszPairPotential_ne_bot b β, rieszPairPotential_symmetric b β,
    rieszPairPotential_measurable b β, ?_, ?_⟩
  · refine setLIntegral_prod_potPos_lt_top_of_rpow_bound hd hV_bot hV_meas hC0 hCtop
      (rieszPairPotential_measurable b β) (s := -β) (M := b) (by linarith) ?_
    intro x y hxy k
    have hfst := piTwoEquiv_symm_fst_snd k (x, y)
    have hval : rieszPairPotential b β k ((piTwoEquiv k).symm (x, y)) =
        ((b * ‖x - y‖ ^ (-β) : ℝ) : EReal) := by
      rw [rieszPairPotential_apply, ite_eq_right_iff.2 fun heq ↦
        absurd (hfst.1.symm.trans (heq.trans hfst.2)) hxy, hfst.1, hfst.2]
    rw [potPos_of_eq_coe hval,
      max_eq_left (mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_mul hb.le, ← ofReal_norm (x - y),
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))]
  · intro k lam _
    simp_rw [hneg0 k, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
      mul_one]
    exact ENNReal.one_lt_top

private lemma logPairPotential_ne_bot {d : ℕ} (b : ℝ) (k : Finset.Icc 2 2)
    (y : Fin k.1 → EuclideanSpace ℝ (Fin d)) : logPairPotential b k y ≠ ⊥ := by
  rw [logPairPotential_apply]
  split_ifs
  · simp
  · exact EReal.coe_ne_bot _

private lemma logPairPotential_symmetric {d : ℕ} (b : ℝ) (k : Finset.Icc 2 2) :
    IsSymmetricKernel (logPairPotential b k :
      (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) := by
  rw [isSymmetricKernel_iff]
  intro σ y
  rcases perm_fin_two_pair σ y with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [logPairPotential_apply, comp_apply, h0, h1]
  · simp only [logPairPotential_apply, comp_apply, h0, h1]
    have heq : (y ⟨1, by have := fin_icc_two_eq k; omega⟩ =
        y ⟨0, by have := fin_icc_two_eq k; omega⟩) ↔
        (y ⟨0, by have := fin_icc_two_eq k; omega⟩ =
        y ⟨1, by have := fin_icc_two_eq k; omega⟩) := eq_comm
    simp only [heq, norm_sub_rev]

private lemma logPairPotential_measurable {d : ℕ} (b : ℝ) (k : Finset.Icc 2 2) :
    Measurable (logPairPotential b k :
      (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) := by
  have hk := fin_icc_two_eq k
  let i₀ : Fin k.1 := ⟨0, by omega⟩
  let i₁ : Fin k.1 := ⟨1, by omega⟩
  have hdiag : MeasurableSet {y : Fin k.1 → EuclideanSpace ℝ (Fin d) | y i₀ = y i₁} :=
    (isClosed_eq (continuous_apply i₀) (continuous_apply i₁)).measurableSet
  have hfun : (logPairPotential b k : (Fin k.1 → EuclideanSpace ℝ (Fin d)) → EReal) =
      fun y ↦ if y i₀ = y i₁ then ⊤ else ((-b * Real.log ‖y i₀ - y i₁‖ : ℝ) : EReal) := rfl
  rw [hfun]
  refine Measurable.ite hdiag measurable_const ?_
  have hnorm : Measurable fun y : Fin k.1 → EuclideanSpace ℝ (Fin d) ↦ ‖y i₀ - y i₁‖ :=
    measurable_norm.comp ((measurable_pi_apply i₀).sub (measurable_pi_apply i₁))
  exact (measurable_const.mul (Real.measurable_log.comp hnorm)).coe_real_ereal

private lemma neg_log_le_two_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    max (-Real.log t) 0 ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [max_eq_right (neg_nonpos.2 (Real.log_nonneg ht1))]
    positivity
  · have ht_inv : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    have hlog : -Real.log t = 2 * Real.log (t ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow ht]
      ring
    have hlin : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) :=
      (Real.log_le_sub_one_of_pos ht_inv).trans (by linarith)
    rw [max_eq_left (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le)), hlog]
    linarith

/-- **Remark 2.3(3)(b)** (`main.tex:310–315`): on `ℝ^d` (`d ≥ 1`), the logarithmic
pair potential `W^{(2)}(x, y) = -b log |x - y|` with `b > 0` satisfies Assumption `(A1)` whenever
`∫_{\mathbb{R}^d} |x|^p e^{-V(x)} dx < +∞` for all `p > 0`. -/
theorem interactionHypothesisA1_logPairPotential {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b)
    {V : EuclideanSpace ℝ (Fin d) → EReal}
    (hV_bot : ∀ x, V x ≠ ⊥) (hV_meas : Measurable V)
    (hC0 : confiningNorm volume V ≠ 0) (hCtop : confiningNorm volume V ≠ ∞)
    (hmom : ∀ p : ℝ, 0 < p →
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖x‖ ^ p) * EReal.exp (-V x) ∂volume < ∞) :
    InteractionHypothesisA1 (confiningProbMeasure volume V hC0 hCtop)
      (logPairPotential b) := by
  let α := confiningProbMeasure volume V hC0 hCtop
  refine ⟨logPairPotential_ne_bot b, logPairPotential_symmetric b,
    logPairPotential_measurable b, ?_, ?_⟩
  · refine setLIntegral_prod_potPos_lt_top_of_rpow_bound hd hV_bot hV_meas hC0 hCtop
      (logPairPotential_measurable b) (s := -(1 / 2 : ℝ)) (M := 2 * b)
      (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd; linarith) ?_
    intro x y hxy k
    have hfst := piTwoEquiv_symm_fst_snd k (x, y)
    have hval : logPairPotential b k ((piTwoEquiv k).symm (x, y)) =
        ((-b * Real.log ‖x - y‖ : ℝ) : EReal) := by
      rw [logPairPotential_apply, ite_eq_right_iff.2 fun heq ↦
        absurd (hfst.1.symm.trans (heq.trans hfst.2)) hxy, hfst.1, hfst.2]
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hmax : max (-b * Real.log ‖x - y‖) 0 ≤ (2 * b) * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
      have h1 : max (-b * Real.log ‖x - y‖) 0 = b * max (-Real.log ‖x - y‖) 0 := by
        rw [show -b * Real.log ‖x - y‖ = b * (-Real.log ‖x - y‖) by ring,
          mul_max_of_nonneg _ _ hb.le, mul_zero]
      rw [h1]
      calc b * max (-Real.log ‖x - y‖) 0
          ≤ b * (2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (neg_log_le_two_rpow_neg_half hxy_pos) hb.le
        _ = (2 * b) * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by ring
    rw [potPos_of_eq_coe hval]
    calc ENNReal.ofReal (max (-b * Real.log ‖x - y‖) 0)
        ≤ ENNReal.ofReal ((2 * b) * ‖x - y‖ ^ (-(1 / 2 : ℝ))) := ENNReal.ofReal_le_ofReal hmax
      _ = ENNReal.ofReal (2 * b) * ENNReal.ofReal (‖x - y‖ ^ (-(1 / 2 : ℝ))) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 * b) * ‖x - y‖ₑ ^ (-(1 / 2 : ℝ)) := by
          rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hxy_pos]
  · intro k lam hlam
    let q : ℝ := lam * b
    have hq : 0 < q := mul_pos hlam hb
    have hmp := piTwoEquiv_measurePreserving (α : Measure (EuclideanSpace ℝ (Fin d))) k
    have hrew :
        ∫⁻ y, ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k) y))
            ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure (EuclideanSpace ℝ (Fin d)))) =
          ∫⁻ p, ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k)
              ((piTwoEquiv k).symm p)))
            ∂((α : Measure (EuclideanSpace ℝ (Fin d))).prod
              (α : Measure (EuclideanSpace ℝ (Fin d)))) := by
      have hm : Measurable (fun y : Fin k.1 → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k) y))) :=
        (Real.continuous_exp.measurable.comp
          ((measurable_potNeg (logPairPotential_measurable b k)).const_mul lam)).ennreal_ofReal
      rw [← hmp.symm.lintegral_comp hm]
    rw [hrew]
    have hpt (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k) ((piTwoEquiv k).symm p))) ≤
          1 + ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.1‖ ^ q) +
            ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.2‖ ^ q) := by
      have hfst := piTwoEquiv_symm_fst_snd k p
      by_cases hxy : p.1 = p.2
      · have hval : logPairPotential b k ((piTwoEquiv k).symm p) = ⊤ := by
          rw [logPairPotential_apply, ite_eq_left_iff.2 fun hne ↦
            absurd (hfst.1.trans (hxy.trans hfst.2.symm)) hne]
        have hpn : potNeg (logPairPotential b k) ((piTwoEquiv k).symm p) = 0 := by
          rw [potNeg_def, hval]; simp
        rw [hpn, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity))
          (by positivity)
      · have hval : logPairPotential b k ((piTwoEquiv k).symm p) =
            ((-b * Real.log ‖p.1 - p.2‖ : ℝ) : EReal) := by
          rw [logPairPotential_apply, ite_eq_right_iff.2 fun heq ↦
            absurd (hfst.1.symm.trans (heq.trans hfst.2)) hxy, hfst.1, hfst.2]
        have hpn : potNeg (logPairPotential b k) ((piTwoEquiv k).symm p) =
            max (b * Real.log ‖p.1 - p.2‖) 0 := by
          rw [potNeg_of_eq_coe hval]
          simp [neg_mul]
        have hlam_eq : lam * max (b * Real.log ‖p.1 - p.2‖) 0 =
            max (q * Real.log ‖p.1 - p.2‖) 0 := by
          rw [mul_max_of_nonneg _ _ hlam.le, mul_zero, mul_assoc]
        have hnorm_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hexp_le : Real.exp (lam * potNeg (logPairPotential b k) ((piTwoEquiv k).symm p)) ≤
            1 + 2 ^ q * ‖p.1‖ ^ q + 2 ^ q * ‖p.2‖ ^ q := by
          rw [hpn, hlam_eq]
          have hpow : Real.exp (q * Real.log ‖p.1 - p.2‖) = ‖p.1 - p.2‖ ^ q := by
            rw [← Real.log_rpow hnorm_pos, Real.exp_log (Real.rpow_pos_of_pos hnorm_pos _)]
          have hm1 : ‖p.1 - p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
            calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
              _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ :=
                  add_le_add (le_max_left _ _) (le_max_right _ _)
              _ = 2 * max ‖p.1‖ ‖p.2‖ := by ring
          have hm2 : ‖p.1 - p.2‖ ^ q ≤ 2 ^ q * (‖p.1‖ ^ q + ‖p.2‖ ^ q) := by
            calc ‖p.1 - p.2‖ ^ q
                ≤ (2 * max ‖p.1‖ ‖p.2‖) ^ q :=
                  Real.rpow_le_rpow (norm_nonneg _) hm1 hq.le
              _ = 2 ^ q * (max ‖p.1‖ ‖p.2‖) ^ q :=
                  Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
              _ ≤ 2 ^ q * (‖p.1‖ ^ q + ‖p.2‖ ^ q) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
                  rcases le_total ‖p.1‖ ‖p.2‖ with h12 | h21
                  · rw [max_eq_right h12]
                    exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _) le_rfl
                  · rw [max_eq_left h21]
                    exact le_add_of_le_of_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) _)
          have hcase : Real.exp (max (q * Real.log ‖p.1 - p.2‖) 0) ≤ 1 + ‖p.1 - p.2‖ ^ q := by
            rcases le_total 0 (q * Real.log ‖p.1 - p.2‖) with hpos | hnonpos
            · rw [max_eq_left hpos, hpow]
              linarith
            · rw [max_eq_right hnonpos, Real.exp_zero]
              exact le_add_of_le_of_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) _)
          linarith
        calc ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k)
                ((piTwoEquiv k).symm p)))
            ≤ ENNReal.ofReal (1 + 2 ^ q * ‖p.1‖ ^ q + 2 ^ q * ‖p.2‖ ^ q) :=
              ENNReal.ofReal_le_ofReal hexp_le
          _ ≤ 1 + ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.1‖ ^ q) +
                ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.2‖ ^ q) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
                ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    have hα_mom :
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖x‖ ^ q) ∂(α : Measure _) < ∞ := by
      have hev : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ EReal.exp (-V x)) :=
        (measurable_neg.comp hV_meas).ereal_exp
      rw [show (α : Measure _) = (confiningNorm volume V)⁻¹ •
          volume.withDensity (fun x ↦ EReal.exp (-V x)) from
            confiningProbMeasure_toMeasure _ _ _ _,
        lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hev
          ((measurable_norm.pow_const q).ennreal_ofReal)]
      simp only [Pi.mul_apply]
      have hmul : ∫⁻ x : EuclideanSpace ℝ (Fin d),
            EReal.exp (-V x) * ENNReal.ofReal (‖x‖ ^ q) ∂volume =
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (‖x‖ ^ q) * EReal.exp (-V x) ∂volume :=
        lintegral_congr fun x ↦ mul_comm _ _
      rw [hmul]
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hC0).lt_top (hmom q hq)
    have hmeas_norm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖x‖ ^ q) :=
      (measurable_norm.pow_const q).ennreal_ofReal
    have hprod_1 :
        ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖p.1‖ ^ q)
            ∂((α : Measure _).prod (α : Measure _)) < ∞ := by
      rw [lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖p.1‖ ^ q)) (hmeas_norm.comp measurable_fst).aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
      exact hα_mom
    have hprod_2 :
        ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖p.2‖ ^ q)
            ∂((α : Measure _).prod (α : Measure _)) < ∞ := by
      rw [lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖p.2‖ ^ q)) (hmeas_norm.comp measurable_snd).aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
      exact hα_mom
    have hsum_meas1 : Measurable fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ≥0∞) := measurable_const
    have hsum_meas12 :
        Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ≥0∞) + ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.1‖ ^ q) :=
      hsum_meas1.add (measurable_const.mul (hmeas_norm.comp measurable_fst))
    have hmeas_norm_fst :
        Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖p.1‖ ^ q) :=
      hmeas_norm.comp measurable_fst
    have hmeas_norm_snd :
        Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖p.2‖ ^ q) :=
      hmeas_norm.comp measurable_snd
    have hadd_eq :
        ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.1‖ ^ q) +
              ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.2‖ ^ q))
            ∂((α : Measure _).prod (α : Measure _)) =
          (∫⁻ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (1 : ℝ≥0∞)
              ∂((α : Measure _).prod (α : Measure _))) +
            ENNReal.ofReal (2 ^ q) * ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (‖p.1‖ ^ q) ∂((α : Measure _).prod (α : Measure _)) +
            ENNReal.ofReal (2 ^ q) * ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (‖p.2‖ ^ q) ∂((α : Measure _).prod (α : Measure _)) := by
      rw [lintegral_add_left hsum_meas12, lintegral_add_left hsum_meas1,
        lintegral_const_mul _ hmeas_norm_fst, lintegral_const_mul _ hmeas_norm_snd]
    have h1 : ∫⁻ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (1 : ℝ≥0∞)
        ∂((α : Measure _).prod (α : Measure _)) < ∞ := by
      rw [lintegral_const, measure_univ, one_mul]
      exact ENNReal.one_lt_top
    calc ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Real.exp (lam * potNeg (logPairPotential b k)
              ((piTwoEquiv k).symm p)))
            ∂((α : Measure (EuclideanSpace ℝ (Fin d))).prod
              (α : Measure (EuclideanSpace ℝ (Fin d))))
        ≤ ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              (1 + ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.1‖ ^ q) +
                ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (‖p.2‖ ^ q))
            ∂((α : Measure _).prod (α : Measure _)) := lintegral_mono hpt
      _ = (∫⁻ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (1 : ℝ≥0∞)
              ∂((α : Measure _).prod (α : Measure _))) +
            ENNReal.ofReal (2 ^ q) * ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (‖p.1‖ ^ q) ∂((α : Measure _).prod (α : Measure _)) +
            ENNReal.ofReal (2 ^ q) * ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (‖p.2‖ ^ q) ∂((α : Measure _).prod (α : Measure _)) := hadd_eq
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprod_1⟩,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprod_2⟩

/-! ### 4. Gaussian Confinement on `ℝ^d`, Wasserstein Moments, 3D Coulomb, and 2D Dyson Gas -/

/-- Standard quadratic Gaussian confinement `V(x) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianConfinement (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((‖x‖ ^ 2 / 2 : ℝ) : EReal)

/-- Definitional formula for `gaussianConfinement`. -/
theorem gaussianConfinement_def (d : ℕ) :
    gaussianConfinement d = fun x : EuclideanSpace ℝ (Fin d) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `gaussianConfinement`. -/
@[simp] theorem gaussianConfinement_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConfinement d x = ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by rfl

/-- Measurability of `gaussianConfinement d`. -/
theorem measurable_gaussianConfinement (d : ℕ) : Measurable (gaussianConfinement d) :=
  ((measurable_norm.pow_const 2).div_const 2).coe_real_ereal

/-- `gaussianConfinement d` never takes the value `⊥`. -/
theorem gaussianConfinement_ne_bot (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConfinement d x ≠ ⊥ := EReal.coe_ne_bot _

private lemma integrable_exp_neg_mul_sq_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  have hc := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (show 0 < (b : ℂ).re from hb) 0 0).norm
  refine hc.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero,
    show -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

/-- The normalizing constant `confiningNorm volume (gaussianConfinement d)` is nonzero and
finite (`(2π)^{d/2}`). -/
theorem confiningNorm_gaussianConfinement_eq (d : ℕ) :
    confiningNorm volume (gaussianConfinement d) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) := by
  rw [confiningNorm_def]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ EReal.exp (-gaussianConfinement d x)) =
      fun x ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    ext x
    rw [gaussianConfinement_apply, ← EReal.coe_neg, EReal.exp_coe,
      show -(‖x‖ ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * ‖x‖ ^ 2 by ring]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq_norm d (by norm_num))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) (by norm_num),
    finrank_euclideanSpace_fin]
  congr 2
  ring

/-- Nonzeroness of `confiningNorm volume (gaussianConfinement d)`. -/
theorem confiningNorm_gaussianConfinement_ne_zero (d : ℕ) :
    confiningNorm volume (gaussianConfinement d) ≠ 0 := by
  rw [confiningNorm_gaussianConfinement_eq]
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)).ne'

/-- Finiteness of `confiningNorm volume (gaussianConfinement d)`. -/
theorem confiningNorm_gaussianConfinement_ne_top (d : ℕ) :
    confiningNorm volume (gaussianConfinement d) ≠ ∞ := by
  rw [confiningNorm_gaussianConfinement_eq]
  exact ENNReal.ofReal_ne_top

/-- Standard Gaussian confining probability measure `α(dx) = (2π)^{-d/2} e^{-‖x‖^2 / 2} dx` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianConfiningProb (d : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  confiningProbMeasure volume (gaussianConfinement d)
    (confiningNorm_gaussianConfinement_ne_zero d) (confiningNorm_gaussianConfinement_ne_top d)

/-- Definitional formula for `gaussianConfiningProb`. -/
theorem gaussianConfiningProb_def (d : ℕ) :
    gaussianConfiningProb d = confiningProbMeasure volume (gaussianConfinement d)
      (confiningNorm_gaussianConfinement_ne_zero d)
      (confiningNorm_gaussianConfinement_ne_top d) := by rfl

/-- Polynomial moment finiteness `∫ |x|^p e^{-‖x‖^2 / 2} dx < ∞` for all `p > 0`
(`main.tex:311`). -/
theorem lintegral_norm_rpow_mul_exp_neg_gaussianConfinement_lt_top (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖x‖ ^ p) * EReal.exp (-gaussianConfinement d x) ∂volume < ∞ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero (x : EuclideanSpace ℝ (Fin 0)) : ENNReal.ofReal (‖x‖ ^ p) = 0 := by
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    simp_rw [hzero, zero_mul, lintegral_zero]
    exact ENNReal.zero_lt_top
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hd)
    have hint_rad : IntegrableOn
        (fun y : ℝ ↦ y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
          (y ^ p * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) (Set.Ioi 0) := by
      have hs : -1 < ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - 1 + p) := by
        rw [finrank_euclideanSpace_fin]
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        linarith
      refine (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hs).congr_fun
        (fun y hy ↦ ?_) measurableSet_Ioi
      have hy0 : 0 < y := hy
      rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, Nat.cast_sub
        (by rw [finrank_euclideanSpace_fin]; exact hd), Nat.cast_one, ← Real.rpow_add hy0]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ p * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
      (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (f := fun y : ℝ ↦ y ^ p * Real.exp (-(1 / 2 : ℝ) * y ^ 2))).2 hint_rad
    have hle : ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖x‖ ^ p) * EReal.exp (-gaussianConfinement d x) ∂volume =
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖x‖ ^ p * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      rw [gaussianConfinement_apply, ← EReal.coe_neg, EReal.exp_coe,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        show -(‖x‖ ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * ‖x‖ ^ 2 by ring]
    rw [hle, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top

/-- **Theorem 2.8 exponential moment condition** (Eq. (2.17), `main.tex:375`) for the
Gaussian confining measure `gaussianConfiningProb d` and every Wasserstein order `0 < p < 2`. -/
theorem lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top {d : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (x₀ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p))
        ∂(gaussianConfiningProb d : Measure (EuclideanSpace ℝ (Fin d))) < ∞ := by
  let R : ℝ := max ‖x₀‖ ((4 * lam * 2 ^ p) ^ (1 / (2 - p)))
  let M : ℝ := lam * (2 * R) ^ p
  have hR_nn : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  have hlam_bound (x : EuclideanSpace ℝ (Fin d)) :
      lam * dist x x₀ ^ p ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 + M := by
    by_cases hx : ‖x‖ ≤ R
    · have hdist : dist x x₀ ≤ 2 * R := by
        rw [dist_eq_norm]
        calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
          _ ≤ R + R := add_le_add hx (le_max_left _ _)
          _ = 2 * R := by ring
      have hpow : lam * dist x x₀ ^ p ≤ M :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hp0.le) hlam.le
      linarith [sq_nonneg ‖x‖]
    · have hxR : R < ‖x‖ := lt_of_not_ge hx
      have hx_x0 : ‖x₀‖ ≤ ‖x‖ := (le_max_left _ _).trans hxR.le
      have hdist : dist x x₀ ≤ 2 * ‖x‖ := by
        rw [dist_eq_norm]
        calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
          _ ≤ ‖x‖ + ‖x‖ := add_le_add le_rfl hx_x0
          _ = 2 * ‖x‖ := by ring
      have hx2 : (4 * lam * 2 ^ p) ^ (1 / (2 - p)) ≤ ‖x‖ := (le_max_right _ _).trans hxR.le
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR_nn hxR
      have hp2_pos : 0 < 2 - p := sub_pos.2 hp2
      have hx_pow_ge : 4 * lam * 2 ^ p ≤ ‖x‖ ^ (2 - p) := by
        calc 4 * lam * 2 ^ p
            = ((4 * lam * 2 ^ p) ^ (1 / (2 - p))) ^ (2 - p) := by
              rw [one_div, Real.rpow_inv_rpow (by positivity) hp2_pos.ne']
          _ ≤ ‖x‖ ^ (2 - p) := Real.rpow_le_rpow (by positivity) hx2 hp2_pos.le
      have hx_p_le : ‖x‖ ^ p * (4 * lam * 2 ^ p) ≤ ‖x‖ ^ 2 := by
        calc ‖x‖ ^ p * (4 * lam * 2 ^ p)
            ≤ ‖x‖ ^ p * ‖x‖ ^ (2 - p) :=
              mul_le_mul_of_nonneg_left hx_pow_ge (Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖x‖ ^ (p + (2 - p)) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖x‖ ^ 2 := by rw [add_sub_cancel, Real.rpow_two]
      have hpow : lam * dist x x₀ ^ p ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
        calc lam * dist x x₀ ^ p
            ≤ lam * (2 * ‖x‖) ^ p :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hp0.le) hlam.le
          _ = (1 / 4 : ℝ) * (‖x‖ ^ p * (4 * lam * 2 ^ p)) := by
              rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring
          _ ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hx_p_le (by norm_num)
      have hM_nn : 0 ≤ M := mul_nonneg hlam.le (Real.rpow_nonneg (by positivity) _)
      linarith
  have hmeas_g : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) :=
    (Real.continuous_exp.measurable.comp
      (((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const
        p).const_mul lam)).ennreal_ofReal
  have heV : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ EReal.exp (-gaussianConfinement d x) :=
    (measurable_neg.comp (measurable_gaussianConfinement d)).ereal_exp
  rw [gaussianConfiningProb, confiningProbMeasure_toMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ heV hmeas_g]
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      EReal.exp (-gaussianConfinement d x) * ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ≤
        ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) := by
    rw [gaussianConfinement_apply, ← EReal.coe_neg, EReal.exp_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hlam_bound x]))
  have hint_q : ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) ∂volume < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq_norm d (by norm_num))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hlin_lt : ∫⁻ x : EuclideanSpace ℝ (Fin d),
      EReal.exp (-gaussianConfinement d x) * ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p))
      ∂volume < ∞ := by
    calc ∫⁻ x, EReal.exp (-gaussianConfinement d x) *
            ENNReal.ofReal (Real.exp (lam * dist x x₀ ^ p)) ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp M) *
            ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) ∂volume :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (Real.exp M) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) ∂volume :=
          lintegral_const_mul _ (by fun_prop)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_q
  exact ENNReal.mul_lt_top
    (ENNReal.inv_ne_top.2 (confiningNorm_gaussianConfinement_ne_zero d)).lt_top hlin_lt

/-- **3D Coulomb Gas** (`d = 3`, `β = 1`, `b = 1`, Gaussian confinement): non-vacuous
instantiation of Assumption `(A1)` (`main.tex:308`, `314`). -/
theorem interactionHypothesisA1_coulomb3D :
    InteractionHypothesisA1 (gaussianConfiningProb 3) (rieszPairPotential 1 1) :=
  interactionHypothesisA1_rieszPairPotential (d := 3) (by decide) (b := 1) (β := 1)
    one_pos (by norm_num) (gaussianConfinement_ne_bot 3) (measurable_gaussianConfinement 3)
    (confiningNorm_gaussianConfinement_ne_zero 3) (confiningNorm_gaussianConfinement_ne_top 3)

/-- **2D Dyson Log Gas** (`d = 2`, `b = 1`, Gaussian confinement): non-vacuous instantiation of
Assumption `(A1)` (`main.tex:310–315`). -/
theorem interactionHypothesisA1_dysonLog2D :
    InteractionHypothesisA1 (gaussianConfiningProb 2) (logPairPotential 1) :=
  interactionHypothesisA1_logPairPotential (d := 2) (by decide) (b := 1) one_pos
    (gaussianConfinement_ne_bot 2) (measurable_gaussianConfinement 2)
    (confiningNorm_gaussianConfinement_ne_zero 2) (confiningNorm_gaussianConfinement_ne_top 2)
    fun _ hp ↦ lintegral_norm_rpow_mul_exp_neg_gaussianConfinement_lt_top 2 hp

end Papers.arxiv_1804_02071
