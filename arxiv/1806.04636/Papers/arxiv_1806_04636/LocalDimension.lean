module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04636.Defs
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Local Multifractal Dimension Characterizations (Theorem 3.2 and Corollary 3.1)

Formalization of Theorem 3.2 (parts (1) and (2) for both multifractal Hausdorff
and multifractal packing dimensions) and Corollary 3.1 from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 522–680), proved directly under standard Lean
axioms without external axioms.

## Source correspondence

- `main.tex:522-539, 550-654` (Theorem 3.2 (1)):
  `lowerMultifractalHausdorffDim_eq_essInf`, `upperMultifractalHausdorffDim_eq_essSup`.
- `main.tex:541-547` (Theorem 3.2 (2)):
  `lowerMultifractalPackingDim_eq_essInf`, `upperMultifractalPackingDim_eq_essSup`.
- `main.tex:656-680` (Corollary 3.1):
  `le_lowerMultifractalHausdorffDim_iff_ae`, `upperMultifractalHausdorffDim_le_iff_ae`,
  `le_lowerMultifractalPackingDim_iff_ae`, `upperMultifractalPackingDim_le_iff_ae`.

## Formalization notes

None.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1806_04636

/-! ### 1. Private Helpers for Weights, Covering Sums, and Right-Continuity -/

section Helpers

private lemma ofReal_two_rpow_mul_eq_multifractalWeight {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q t : ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 ^ t) * (μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t)) =
      multifractalWeight μ q t x r := by
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two t).le,
    ← Real.mul_rpow zero_lt_two.le hr.le, ← ENNReal.ofReal_rpow_of_pos (by positivity),
    multifractalWeight_def]

private lemma tsum_iUnion_natPair_fin_eq {N : ℕ} (I : Fin N → Set ℕ) (f : Fin N → ℕ → ℝ≥0∞)
    (g : ℕ → ℝ≥0∞) (hg : ∀ (i : Fin N) (k : ℕ), k ∈ I i → g (Nat.pair i.1 k) = f i k) :
    (∑' m : ↥(⋃ i : Fin N, Nat.pair i.1 '' I i), g m.1) =
      ∑' i : Fin N, ∑' k : I i, f i k.1 := by
  have hdisj : Set.univ.PairwiseDisjoint (fun i : Fin N ↦ Nat.pair i.1 '' I i) :=
    fun _ _ _ _ hab ↦ disjoint_left.mpr fun _ ⟨_, _, ha⟩ ⟨_, _, hb⟩ ↦ hab (Fin.ext <| by
      simpa using congrArg (Prod.fst ∘ Nat.unpair) (ha.trans hb.symm))
  rw [tsum_iUnion (f := g) hdisj]
  refine tsum_congr fun i ↦ ?_
  let e : ↥(I i) ≃ ↥(Nat.pair i.1 '' I i) :=
    { toFun := fun k ↦ ⟨Nat.pair i.1 k.1, k.1, k.2, rfl⟩
      invFun := fun m ↦ ⟨(Nat.unpair m.1).2, by
        obtain ⟨k, hk, hm⟩ := m.2; rwa [← hm, Nat.unpair_pair]⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by obtain ⟨k, _, rfl⟩ := hm; simp) }
  rw [← e.tsum_eq]; exact tsum_congr fun k ↦ hg i k.1 k.2

private lemma pos_measure_inter_support_of_essInf_lt {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {ν : Measure X} {f : X → EReal} {t : ℝ}
    (h : essInf f ν < (t : EReal)) :
    0 < ν {x ∈ ν.support | f x < (t : EReal)} := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ h.not_ge (le_essInf_of_ae_le (t : EReal) ?_)
  have hae : ∀ᵐ x ∂ν, x ∉ {y ∈ ν.support | f y < (t : EReal)} := ae_iff.mpr (by simpa using h0)
  filter_upwards [Measure.support_mem_ae (μ := ν), hae] with x hs hx
  exact not_lt.mp fun hlt ↦ hx ⟨hs, hlt⟩

private lemma pos_measure_inter_support_of_lt_essSup {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {ν : Measure X} {f : X → EReal} {t : ℝ}
    (h : (t : EReal) < essSup f ν) :
    0 < ν {x ∈ ν.support | (t : EReal) < f x} := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ h.not_ge (essSup_le_of_ae_le (t : EReal) ?_)
  have hae : ∀ᵐ x ∂ν, x ∉ {y ∈ ν.support | (t : EReal) < f y} := ae_iff.mpr (by simpa using h0)
  filter_upwards [Measure.support_mem_ae (μ := ν), hae] with x hs hx
  exact not_lt.mp fun hlt ↦ hx ⟨hs, hlt⟩

private lemma tendsto_measure_closedBall_nhdsGT {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (x : X) (r₀ : ℝ) :
    Tendsto (fun r : ℝ ↦ μ (Metric.closedBall x r)) (𝓝[>] r₀)
      (𝓝 (μ (Metric.closedBall x r₀))) := by
  have hiInter : (⋂ n : ℕ, Metric.closedBall x (r₀ + 1 / (n + 1 : ℝ))) =
      Metric.closedBall x r₀ := by
    ext z; simp only [Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun h ↦ ?_, fun h n ↦ h.trans (le_add_of_nonneg_right (by positivity))⟩
    have htend : Tendsto (fun n : ℕ ↦ r₀ + 1 / (n + 1 : ℝ)) atTop (𝓝 r₀) := by
      simpa using (tendsto_const_nhds (x := r₀)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend h
  have hseq : Tendsto (fun n : ℕ ↦ μ (Metric.closedBall x (r₀ + 1 / (n + 1 : ℝ)))) atTop
      (𝓝 (μ (Metric.closedBall x r₀))) := by
    rw [← hiInter]
    exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (by gcongr))
      ⟨0, measure_closedBall_lt_top.ne⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (measure_mono (Metric.closedBall_subset_closedBall hr.le))
  · obtain ⟨n, hn⟩ := (hseq.eventually (gt_mem_nhds hb)).exists
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r₀ Nat.one_div_pos_of_nat)] with r hr
    exact (measure_mono (Metric.closedBall_subset_closedBall hr.2.le)).trans_lt hn

private lemma tendsto_rpow_ofReal_nhdsGT {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (q t : ℝ) (x : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun r : ℝ ↦ μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t)) (𝓝[>] r₀)
      (𝓝 (μ (Metric.closedBall x r₀) ^ q * ENNReal.ofReal (r₀ ^ t))) :=
  ENNReal.Tendsto.mul ((tendsto_measure_closedBall_nhdsGT μ x r₀).ennrpow_const q)
    (Or.inr ENNReal.ofReal_ne_top)
    ((ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl hr₀.ne'))).tendsto.mono_left nhdsWithin_le_nhds)
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr₀ t)).ne')

private lemma pos_inter_of_compl_null {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {E F : Set X} (hνE : 0 < ν E) (hFc : ν Fᶜ = 0) : 0 < ν (E ∩ F) := by
  classical
  refine pos_iff_ne_zero.mpr fun h0 ↦ hνE.ne' (le_antisymm ?_ zero_le)
  have hsub : E ⊆ (E ∩ F) ∪ Fᶜ := fun x hx ↦
    if hxF : x ∈ F then Or.inl ⟨hx, hxF⟩ else Or.inr hxF
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [h0, hFc]))

private lemma exists_pos_of_subset_iUnion {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : Set X} {F : ℕ → Set X} (hνS : 0 < ν S) (hsub : S ⊆ ⋃ n, F n) :
    ∃ n : ℕ, 0 < ν (F n) := by
  by_contra hnone; simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hnone
  exact hνS.ne' (measure_mono_null hsub (measure_iUnion_null hnone))

end Helpers

/-! ### 2. Theorem 3.2(1): Local Multifractal Dimension for Hausdorff Dimensions -/

section MultifractalHausdorffTheorem

private abbrev subBallSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (q α : ℝ) (n : ℕ) : Set X :=
  {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)),
    ν (Metric.closedBall x r) < μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ α)}

private lemma measure_inter_le_multifractalHausdorffMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) (q α : ℝ) (S : Set X) (n : ℕ) :
    ENNReal.ofReal (2 ^ α) * ν (S ∩ subBallSet μ ν q α n) ≤
      multifractalHausdorffMeasure μ q α S := by
  let δ : ℝ := 1 / (n + 2 : ℝ)
  have hδ : 0 < δ := by positivity
  have haux : ENNReal.ofReal (2 ^ α) * ν (S ∩ subBallSet μ ν q α n) ≤
      multifractalHausdorffPreMeasureAux μ q α δ (S ∩ subBallSet μ ν q α n) := by
    rcases (S ∩ subBallSet μ ν q α n).eq_empty_or_nonempty with h_emp | h_ne
    · simp [h_emp]
    rw [multifractalHausdorffPreMeasureAux_def, iSup_pos h_ne]
    refine le_iInf₂ fun I x ↦ le_iInf₂ fun r hc ↦ ?_
    have hcov : S ∩ subBallSet μ ν q α n ⊆ ⋃ i : I, Metric.closedBall (x i.1) (r i.1) :=
      fun _ hz ↦ let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.subset_iUnion hz)
        mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    calc
      ENNReal.ofReal (2 ^ α) * ν (S ∩ subBallSet μ ν q α n)
        ≤ ENNReal.ofReal (2 ^ α) * ∑' i : I, ν (Metric.closedBall (x i.1) (r i.1)) :=
          mul_le_mul' le_rfl ((measure_mono hcov).trans (measure_iUnion_le _))
      _ = ∑' i : I, ENNReal.ofReal (2 ^ α) * ν (Metric.closedBall (x i.1) (r i.1)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i : I, multifractalWeight μ q α (x i.1) (r i.1) := tsum_le_tsum fun i ↦ by
          have hri : r i.1 ∈ Set.Ioo (0 : ℝ) δ := ⟨hc.radius_pos i.2, hc.radius_lt i.2⟩
          exact (mul_le_mul' le_rfl ((hc.center_mem i.2).2 (r i.1) hri).le).trans_eq
            (ofReal_two_rpow_mul_eq_multifractalWeight μ q α (x i.1) hri.1)
  exact haux.trans ((multifractalHausdorffPreMeasureAux_le_preMeasure μ q α hδ _).trans
    ((multifractalHausdorffPreMeasure_le_outerMeasure μ q α _).trans
      ((multifractalHausdorffOuterMeasure_le_multifractalHausdorffMeasure μ q α _).trans
        (measure_mono inter_subset_left))))

private lemma subset_iUnion_of_lt_lowerLocalMultifractalDim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure ν] (q α : ℝ) {x : X}
    (hx : x ∈ ν.support) (hα : (α : EReal) < lowerLocalMultifractalDim μ ν q x) :
    x ∈ ⋃ n : ℕ, subBallSet μ ν q α n := by
  obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim hx hα)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨n, fun r hr ↦ hIoo ⟨hr.1, hr.2.trans_le ?_⟩⟩
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le

private lemma absurd_multifractalHausdorffMeasure_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) (q α : ℝ) {B : Set X}
    (hνBF : 0 < ν (B ∩ ⋃ n : ℕ, subBallSet μ ν q α n))
    (hMB0 : multifractalHausdorffMeasure μ q α B = 0) : False := by
  have hsub : B ∩ ⋃ n, subBallSet μ ν q α n ⊆ ⋃ n, B ∩ subBallSet μ ν q α n :=
    fun _ ⟨hxB, hxU⟩ ↦ let ⟨n, hn⟩ := mem_iUnion.mp hxU; mem_iUnion.mpr ⟨n, hxB, hn⟩
  obtain ⟨n, hn⟩ := exists_pos_of_subset_iUnion hνBF hsub
  have hpos : 0 < multifractalHausdorffMeasure μ q α B :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two α)).ne'
      hn.ne').trans_le (measure_inter_le_multifractalHausdorffMeasure μ ν q α B n)
  exact hpos.ne' hMB0

private lemma essInf_le_lowerMultifractalHausdorffDim {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasure ν] (q : ℝ) :
    essInf (lowerLocalMultifractalDim μ ν q) ν ≤ lowerMultifractalHausdorffDim μ ν q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨α, hdim_lt, hα_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rw [lowerMultifractalHausdorffDim_def] at hdim_lt
  simp only [iInf_lt_iff, exists_prop] at hdim_lt
  obtain ⟨E, hνE, hE_lt⟩ := hdim_lt
  have hU_compl : ν (⋃ n : ℕ, subBallSet μ ν q α n)ᶜ = 0 := ae_iff.mp (by
    filter_upwards [Measure.support_mem_ae (μ := ν), ae_lt_of_lt_essInf hα_lt] with x hx hα
    exact subset_iUnion_of_lt_lowerLocalMultifractalDim μ ν q α hx hα)
  exact absurd_multifractalHausdorffMeasure_eq_zero μ ν q α
    (pos_inter_of_compl_null hνE hU_compl)
    (multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt hE_lt)

private lemma essSup_le_upperMultifractalHausdorffDim {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure ν] (q : ℝ) :
    essSup (lowerLocalMultifractalDim μ ν q) ν ≤ upperMultifractalHausdorffDim μ ν q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨α, hdim_lt, hα_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rw [upperMultifractalHausdorffDim_def] at hdim_lt
  simp only [iInf_lt_iff, exists_prop] at hdim_lt
  obtain ⟨E, hνE, hE_lt⟩ := hdim_lt
  obtain ⟨B, hEB, hBm, hMB0⟩ := exists_measurable_superset_of_null
    (multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt hE_lt)
  have hνB : ν B = 1 := le_antisymm prob_le_one (hνE ▸ measure_mono hEB)
  have hνSB : 0 < ν ({x ∈ ν.support | (α : EReal) < lowerLocalMultifractalDim μ ν q x} ∩ B) :=
    pos_inter_of_compl_null (pos_measure_inter_support_of_lt_essSup hα_lt)
      ((prob_compl_eq_zero_iff hBm).mpr hνB)
  have hsub : {x ∈ ν.support | (α : EReal) < lowerLocalMultifractalDim μ ν q x} ∩ B ⊆
      B ∩ ⋃ n : ℕ, subBallSet μ ν q α n :=
    fun _ hx ↦ ⟨hx.2, subset_iUnion_of_lt_lowerLocalMultifractalDim μ ν q α hx.1.1 hx.1.2⟩
  exact absurd_multifractalHausdorffMeasure_eq_zero μ ν q α
    (hνSB.trans_le (measure_mono hsub)) hMB0

private lemma multifractalHausdorffDim_le_of_lowerLocal_lt {X : Type*} [MetricSpace X]
    [ProperSpace X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q t : ℝ) :
    multifractalHausdorffDim μ q
        {x ∈ ν.support | lowerLocalMultifractalDim μ ν q x < (t : EReal)} ≤ (t : EReal) := by
  let A : Set X := {x ∈ ν.support | lowerLocalMultifractalDim μ ν q x < (t : EReal)}
  have hAm : MeasurableSet A := Measure.isClosed_support.measurableSet.inter
    (measurable_lowerLocalMultifractalDim μ ν q measurableSet_Iio)
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  let ξ : ℕ := max N 1
  have hpre_le : ∀ F : Set X, F ⊆ A → multifractalHausdorffPreMeasure μ q t F ≤
      ENNReal.ofReal (2 ^ t) * (ξ : ℝ≥0∞) * ν Set.univ := fun F hFA ↦ by
    rw [multifractalHausdorffPreMeasure_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀F⟩
    · simp
    let δ' : ℝ := min (δ / 2) (1 / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
    have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hrad : ∀ x : F, ∃ r ∈ Set.Ioo (0 : ℝ) δ',
        μ (Metric.closedBall x.1 r) ^ q * ENNReal.ofReal (r ^ t) < ν (Metric.closedBall x.1 r) :=
      fun x ↦ exists_lt_measure_closedBall_of_lowerLocalMultifractalDim_lt
        (hFA x.2).1 (hFA x.2).2 hδ'
    choose r hr_mem hr_lt using hrad
    let pkg : Besicovitch.BallPackage F X :=
      { c := Subtype.val, r := r, rpos := fun x ↦ (hr_mem x).1,
        r_bound := δ', r_le := fun x ↦ (hr_mem x).2.le }
    obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families hτ hN pkg
    have hs_cnt : ∀ i : Fin N, (s i).Countable := fun i ↦
      (hs_disj i).countable_of_nonempty_interior fun j _ ↦
        (Metric.nonempty_ball.2 (pkg.rpos j)).mono Metric.ball_subset_interior_closedBall
    let enc : ∀ i : Fin N, Encodable ↥(s i) := fun i ↦ (hs_cnt i).toEncodable
    let Ii : Fin N → Set ℕ := fun i ↦ Set.range (@Encodable.encode _ (enc i))
    let dec : Fin N → ℕ → F := fun i k ↦
      ((@Encodable.decode _ (enc i) k).map Subtype.val).getD ⟨x₀, hx₀F⟩
    have hdec (i : Fin N) (y : ↥(s i)) : dec i (@Encodable.encode _ (enc i) y) = y.1 := by
      dsimp [dec]; rw [@Encodable.encodek _ (enc i) y]; rfl
    let x : ℕ → X := fun m ↦ if hi : (Nat.unpair m).1 < N then
      (dec ⟨(Nat.unpair m).1, hi⟩ (Nat.unpair m).2).1 else x₀
    let rad : ℕ → ℝ := fun m ↦ if hi : (Nat.unpair m).1 < N then
      r (dec ⟨(Nat.unpair m).1, hi⟩ (Nat.unpair m).2) else δ' / 2
    have hcov : IsCenteredBallCover δ F (⋃ i : Fin N, Nat.pair i.1 '' Ii i) x rad := by
      rw [isCenteredBallCover_iff]
      refine ⟨fun m hm ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨i, k, ⟨y, rfl⟩, rfl⟩ := by simpa using hm
        dsimp [x, rad]; rw [Nat.unpair_pair]; simp only [i.isLt, ↓reduceDIte, hdec]
        exact ⟨y.1.2, (hr_mem y.1).1, (hr_mem y.1).2.trans hδ'_lt⟩
      · obtain ⟨i, y, hys, hzy⟩ := by
          simpa only [mem_iUnion, exists_prop] using hs_cov (by simpa [pkg] using hz)
        let k : ℕ := @Encodable.encode _ (enc i) ⟨y, hys⟩
        refine mem_iUnion₂.mpr ⟨Nat.pair i.1 k,
          mem_iUnion.mpr ⟨i, k, Set.mem_range_self _, rfl⟩, ?_⟩
        dsimp [x, rad]; rw [Nat.unpair_pair]; simp only [i.isLt, ↓reduceDIte, Fin.eta]
        rw [hdec i ⟨y, hys⟩]; exact Metric.ball_subset_closedBall hzy
    have hfamily : ∀ i : Fin N,
        (∑' k : Ii i, multifractalWeight μ q t (dec i k.1).1 (r (dec i k.1))) ≤
          ENNReal.ofReal (2 ^ t) * ν Set.univ := fun i ↦ by
      have hpair : Pairwise (Function.onFun Disjoint
          fun k : Ii i ↦ Metric.closedBall (dec i k.1).1 (r (dec i k.1))) := by
        rintro ⟨k₁, ⟨y₁, rfl⟩⟩ ⟨k₂, ⟨y₂, rfl⟩⟩ hk
        dsimp [Function.onFun]; rw [hdec, hdec]
        exact (hs_disj i) y₁.2 y₂.2
          fun heq ↦ hk (Subtype.ext (congrArg (@Encodable.encode _ (enc i)) (Subtype.ext heq)))
      calc
        (∑' k : Ii i, multifractalWeight μ q t (dec i k.1).1 (r (dec i k.1)))
          ≤ ∑' k : Ii i, ENNReal.ofReal (2 ^ t) *
              ν (Metric.closedBall (dec i k.1).1 (r (dec i k.1))) :=
            tsum_le_tsum fun ⟨k, ⟨y, hy⟩⟩ ↦ by
              subst hy; rw [hdec, ← ofReal_two_rpow_mul_eq_multifractalWeight μ q t y.1.1
                (hr_mem y.1).1]
              exact mul_le_mul' le_rfl (hr_lt y.1).le
        _ = ENNReal.ofReal (2 ^ t) *
              ∑' k : Ii i, ν (Metric.closedBall (dec i k.1).1 (r (dec i k.1))) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (2 ^ t) *
              ν (⋃ k : Ii i, Metric.closedBall (dec i k.1).1 (r (dec i k.1))) := by
            rw [measure_iUnion hpair (fun _ ↦ measurableSet_closedBall)]
        _ ≤ ENNReal.ofReal (2 ^ t) * ν Set.univ :=
            mul_le_mul' le_rfl (measure_mono (subset_univ _))
    calc
      multifractalHausdorffPreMeasureAux μ q t δ F
        ≤ ∑' m : ↥(⋃ i : Fin N, Nat.pair i.1 '' Ii i),
            multifractalWeight μ q t (x m.1) (rad m.1) :=
          multifractalHausdorffPreMeasureAux_le hcov
      _ = ∑' i : Fin N, ∑' k : Ii i, multifractalWeight μ q t (dec i k.1).1 (r (dec i k.1)) :=
          tsum_iUnion_natPair_fin_eq Ii
            (fun i k ↦ multifractalWeight μ q t (dec i k).1 (r (dec i k)))
            (fun m ↦ multifractalWeight μ q t (x m) (rad m))
            (fun i k _ ↦ by simp [x, rad, i.isLt])
      _ ≤ ∑ _i : Fin N, (ENNReal.ofReal (2 ^ t) * ν Set.univ) :=
          (tsum_eq_sum fun i hi ↦ (hi (Finset.mem_univ i)).elim).trans_le
            (Finset.sum_le_sum fun i _ ↦ hfamily i)
      _ ≤ ENNReal.ofReal (2 ^ t) * (ξ : ℝ≥0∞) * ν Set.univ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm (N : ℝ≥0∞), mul_right_comm (ENNReal.ofReal (2 ^ t))]
          exact mul_le_mul' (mul_le_mul' le_rfl (Nat.cast_le.mpr (le_max_left N 1))) le_rfl
  have houter : multifractalHausdorffOuterMeasure μ q t A ≤
      ENNReal.ofReal (2 ^ t) * (ξ : ℝ≥0∞) * ν Set.univ :=
    (multifractalHausdorffOuterMeasure_apply μ q t A).le.trans (iSup₂_le hpre_le)
  have hne_top : multifractalHausdorffMeasure μ q t A ≠ ⊤ := by
    rw [multifractalHausdorffMeasure_apply μ q t hAm]
    exact (houter.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.natCast_lt_top ξ)) (measure_lt_top ν Set.univ))).ne
  exact multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_ne_top hne_top

private lemma lowerMultifractalHausdorffDim_le_essInf {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q ≤ essInf (lowerLocalMultifractalDim μ ν q) ν := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, hinf_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact ht_lt.not_ge ((lowerMultifractalHausdorffDim_le_of_pos
    (pos_measure_inter_support_of_essInf_lt hinf_lt)).trans
    (multifractalHausdorffDim_le_of_lowerLocal_lt μ ν q t))

private lemma upperMultifractalHausdorffDim_le_essSup {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalHausdorffDim μ ν q ≤ essSup (lowerLocalMultifractalDim μ ν q) ν := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, hsup_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hAm : MeasurableSet {x ∈ ν.support | lowerLocalMultifractalDim μ ν q x < (t : EReal)} :=
    Measure.isClosed_support.measurableSet.inter
      (measurable_lowerLocalMultifractalDim μ ν q measurableSet_Iio)
  have hνAc : ν {x ∈ ν.support | lowerLocalMultifractalDim μ ν q x < (t : EReal)}ᶜ = 0 :=
    ae_iff.mp (by
      filter_upwards [Measure.support_mem_ae (μ := ν), ae_lt_of_essSup_lt hsup_lt] with x hx ht
      exact ⟨hx, ht⟩)
  exact ht_lt.not_ge ((upperMultifractalHausdorffDim_le_of_eq_one
    ((prob_compl_eq_zero_iff hAm).mp hνAc)).trans
    (multifractalHausdorffDim_le_of_lowerLocal_lt μ ν q t))

/-- **Theorem 3.2 (1)** (`main.tex:533-538`): the lower $q$-multifractal Hausdorff
dimension of $\nu$ equals the $\nu$-essential infimum of $\underline{\alpha}_{\mu,\nu}^q$. -/
theorem lowerMultifractalHausdorffDim_eq_essInf {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q : ℝ) :
    lowerMultifractalHausdorffDim μ ν q = essInf (lowerLocalMultifractalDim μ ν q) ν :=
  le_antisymm (lowerMultifractalHausdorffDim_le_essInf μ ν q)
    (essInf_le_lowerMultifractalHausdorffDim μ ν q)

/-- **Theorem 3.2 (1)** (`main.tex:533-538`): for a Borel probability measure $\nu$,
the upper $q$-multifractal Hausdorff dimension of $\nu$ equals the $\nu$-essential supremum of
$\underline{\alpha}_{\mu,\nu}^q$. -/
theorem upperMultifractalHausdorffDim_eq_essSup {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalHausdorffDim μ ν q = essSup (lowerLocalMultifractalDim μ ν q) ν :=
  le_antisymm (upperMultifractalHausdorffDim_le_essSup μ ν q)
    (essSup_le_upperMultifractalHausdorffDim μ ν q)

end MultifractalHausdorffTheorem

/-! ### 3. Theorem 3.2(2): Local Multifractal Dimension for Packing Dimensions -/

section MultifractalPackingTheorem

private abbrev ratLeBallSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (q t : ℝ) (n : ℕ) : Set X :=
  {x ∈ ν.support | ∀ s : ℚ, (s : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)) →
    localMultifractalRatio μ ν q x s ≤ (t : EReal)}

private lemma measure_inter_le_multifractalPackingPreMeasure {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure ν] (q α : ℝ) (U : Set X) :
    ENNReal.ofReal (2 ^ α) *
        ν (U ∩ {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}) ≤
      multifractalPackingPreMeasure μ q α U := by
  let s : Set X := U ∩ {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}
  let f : X → Set ℝ := fun x ↦
    {r : ℝ | 0 < r ∧ ν (Metric.closedBall x r) <
      μ (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ α)}
  have hf : ∀ x ∈ s, ∀ δ' > 0, (f x ∩ Set.Ioo (0 : ℝ) δ').Nonempty := fun _ hx δ' hδ' ↦
    let ⟨r, hr, hlt⟩ := exists_measure_closedBall_lt_of_lt_upperLocalMultifractalDim
      hx.2.1 hx.2.2 hδ'
    ⟨r, ⟨hr.1, hlt⟩, hr⟩
  rw [multifractalPackingPreMeasure_def]
  refine le_iInf₂ fun δ hδ ↦ ?_
  obtain ⟨t, r, ht_cnt, ht_sub, hr, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae ν f s hf (fun _ ↦ δ) (fun _ _ ↦ hδ)
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀t⟩
  · have hs0 : ν s = 0 := by simpa using hnull
    simp [s, hs0]
  let enc : Encodable ↥t := ht_cnt.toEncodable
  let I : Set ℕ := Set.range (@Encodable.encode _ enc)
  let dec : ℕ → ↥t := fun k ↦ (@Encodable.decode _ enc k).getD ⟨x₀, hx₀t⟩
  have hdec (y : ↥t) : dec (@Encodable.encode _ enc y) = y := by
    dsimp [dec]; rw [@Encodable.encodek _ enc y]; rfl
  let xi : ℕ → X := fun k ↦ (dec k).1
  let ri : ℕ → ℝ := fun k ↦ r (dec k).1
  have hp : IsCenteredBallPacking δ U I xi ri := by
    rw [isCenteredBallPacking_iff]
    refine ⟨fun k ⟨y, hy⟩ ↦ ?_, fun k₁ ⟨y₁, hy₁⟩ k₂ ⟨y₂, hy₂⟩ hk ↦ ?_⟩
    · subst hy; dsimp [xi, ri]; rw [hdec]
      exact ⟨(ht_sub y.2).1, (hr y.1 y.2).2.1, (hr y.1 y.2).2.2⟩
    · subst hy₁; subst hy₂; dsimp [Function.onFun, xi, ri]; rw [hdec, hdec]
      exact hdisj y₁.2 y₂.2 fun heq ↦ hk (congrArg (@Encodable.encode _ enc) (Subtype.ext heq))
  have hpair : Pairwise
      (Function.onFun Disjoint fun k : I ↦ Metric.closedBall (xi k.1) (ri k.1)) :=
    fun a b hab ↦ hp.pairwise_disjoint a.2 b.2 (Subtype.coe_injective.ne hab)
  have hsub_cov : s ⊆ (⋃ k : I, Metric.closedBall (xi k.1) (ri k.1)) ∪
      (s \ ⋃ y ∈ t, Metric.closedBall y (r y)) := fun z hz ↦ by
    by_cases hzc : z ∈ ⋃ y ∈ t, Metric.closedBall y (r y)
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hzc
      refine Or.inl (mem_iUnion.mpr ⟨⟨@Encodable.encode _ enc ⟨y, hy⟩, Set.mem_range_self _⟩, ?_⟩)
      simpa [xi, ri, hdec] using hzy
    · exact Or.inr ⟨hz, hzc⟩
  calc
    ENNReal.ofReal (2 ^ α) * ν s
      ≤ ENNReal.ofReal (2 ^ α) * ν (⋃ k : I, Metric.closedBall (xi k.1) (ri k.1)) :=
        mul_le_mul' le_rfl ((measure_mono hsub_cov).trans
          ((measure_union_le _ _).trans (by simp [hnull])))
    _ = ∑' k : I, ENNReal.ofReal (2 ^ α) * ν (Metric.closedBall (xi k.1) (ri k.1)) := by
        rw [measure_iUnion hpair (fun _ ↦ measurableSet_closedBall), ENNReal.tsum_mul_left]
    _ ≤ ∑' k : I, multifractalWeight μ q α (xi k.1) (ri k.1) := tsum_le_tsum fun ⟨k, ⟨y, hy⟩⟩ ↦ by
        subst hy; dsimp [xi, ri]; rw [hdec]
        exact (mul_le_mul' le_rfl (hr y.1 y.2).1.2.le).trans_eq
          (ofReal_two_rpow_mul_eq_multifractalWeight μ q α y.1 (hr y.1 y.2).2.1)
    _ ≤ multifractalPackingPreMeasureAux μ q α δ U := le_multifractalPackingPreMeasureAux hp

private lemma measure_inter_le_multifractalPackingMeasure {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure ν] (q α : ℝ) (E : Set X) :
    ENNReal.ofReal (2 ^ α) *
        ν (E ∩ {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}) ≤
      multifractalPackingMeasure μ q α E := by
  let F : Set X := {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}
  refine le_trans ?_ (multifractalPackingOuterMeasure_le_multifractalPackingMeasure μ q α E)
  rw [multifractalPackingOuterMeasure_apply]
  refine le_iInf₂ fun u hu ↦ ?_
  have hcov : E ∩ F ⊆ ⋃ n, u n ∩ F := fun _ ⟨hxE, hxF⟩ ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hu hxE); mem_iUnion.mpr ⟨n, hn, hxF⟩
  calc
    ENNReal.ofReal (2 ^ α) * ν (E ∩ F)
      ≤ ENNReal.ofReal (2 ^ α) * ∑' n, ν (u n ∩ F) :=
        mul_le_mul' le_rfl ((measure_mono hcov).trans (measure_iUnion_le _))
    _ = ∑' n, ENNReal.ofReal (2 ^ α) * ν (u n ∩ F) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, multifractalPackingPreMeasure μ q α (u n) :=
        tsum_le_tsum fun n ↦ measure_inter_le_multifractalPackingPreMeasure μ ν q α (u n)

private lemma essInf_le_lowerMultifractalPackingDim {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure ν] (q : ℝ) :
    essInf (upperLocalMultifractalDim μ ν q) ν ≤ lowerMultifractalPackingDim μ ν q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨α, hdim_lt, hα_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rw [lowerMultifractalPackingDim_def] at hdim_lt
  simp only [iInf_lt_iff, exists_prop] at hdim_lt
  obtain ⟨E, hνE, hE_lt⟩ := hdim_lt
  have hF_compl : ν {x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x}ᶜ = 0 :=
    ae_iff.mp (by
      filter_upwards [Measure.support_mem_ae (μ := ν), ae_lt_of_lt_essInf hα_lt] with x hx hα
      exact ⟨hx, hα⟩)
  have hpos : 0 < multifractalPackingMeasure μ q α E :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two α)).ne'
      (pos_inter_of_compl_null hνE hF_compl).ne').trans_le
      (measure_inter_le_multifractalPackingMeasure μ ν q α E)
  exact hpos.ne' (multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt hE_lt)

private lemma essSup_le_upperMultifractalPackingDim {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure ν] (q : ℝ) :
    essSup (upperLocalMultifractalDim μ ν q) ν ≤ upperMultifractalPackingDim μ ν q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨α, hdim_lt, hα_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rw [upperMultifractalPackingDim_def] at hdim_lt
  simp only [iInf_lt_iff, exists_prop] at hdim_lt
  obtain ⟨E, hνE, hE_lt⟩ := hdim_lt
  obtain ⟨B, hEB, hBm, hMB0⟩ := exists_measurable_superset_of_null
    (multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt hE_lt)
  have hνB : ν B = 1 := le_antisymm prob_le_one (hνE ▸ measure_mono hEB)
  have hνFB : 0 < ν ({x ∈ ν.support | (α : EReal) < upperLocalMultifractalDim μ ν q x} ∩ B) :=
    pos_inter_of_compl_null (pos_measure_inter_support_of_lt_essSup hα_lt)
      ((prob_compl_eq_zero_iff hBm).mpr hνB)
  have hpos : 0 < multifractalPackingMeasure μ q α B :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two α)).ne'
      (by rw [inter_comm]; exact hνFB.ne')).trans_le
      (measure_inter_le_multifractalPackingMeasure μ ν q α B)
  exact hpos.ne' hMB0

private lemma packingSet_measurableSet {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasure ν] (q t : ℝ) (n : ℕ) :
    MeasurableSet (ratLeBallSet μ ν q t n) := by
  have heq : ratLeBallSet μ ν q t n =
      ν.support ∩ ⋂ (s : ℚ) (_ : (s : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ))),
        (fun x ↦ localMultifractalRatio μ ν q x s) ⁻¹' Set.Iic (t : EReal) := by ext x; simp
  rw [heq]
  exact Measure.isClosed_support.measurableSet.inter (MeasurableSet.iInter fun s ↦
    MeasurableSet.iInter fun _ ↦ measurable_localMultifractalRatio μ ν q s measurableSet_Iic)

private lemma multifractalPackingDim_packingSet_le {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasure ν] (q t : ℝ) (n : ℕ) :
    multifractalPackingDim μ q (ratLeBallSet μ ν q t n) ≤ (t : EReal) := by
  have hHm : MeasurableSet (ratLeBallSet μ ν q t n) := packingSet_measurableSet μ ν q t n
  let δ₀ : ℝ := 1 / (n + 2 : ℝ)
  have hδ₀ : 0 < δ₀ := by positivity
  have hδ₀_lt1 : δ₀ < 1 := by dsimp [δ₀]; rw [div_lt_one (by positivity)]; linarith
  have hball_le : ∀ x ∈ ratLeBallSet μ ν q t n, ∀ r₀ ∈ Set.Ioo (0 : ℝ) δ₀,
      μ (Metric.closedBall x r₀) ^ q * ENNReal.ofReal (r₀ ^ t) ≤
        ν (Metric.closedBall x r₀) := fun x hx r₀ hr₀ ↦ le_of_not_gt fun hlt ↦ by
    have hev := (tendsto_measure_closedBall_nhdsGT ν x r₀).eventually_lt
      (tendsto_rpow_ofReal_nhdsGT μ q t x hr₀.1) hlt
    obtain ⟨b, hrb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn (lt_min hrb hr₀.2)
    have hs_mem : (s : ℝ) ∈ Set.Ioo (0 : ℝ) δ₀ :=
      ⟨hr₀.1.trans hrs, hsb.trans_le (min_le_right _ _)⟩
    have hν0 : 0 < ν (Metric.closedBall x s) :=
      ((Measure.mem_support_iff_forall x).mp hx.1 (Metric.ball x s)
        (Metric.ball_mem_nhds x hs_mem.1)).trans_le (measure_mono Metric.ball_subset_closedBall)
    exact ((lt_localMultifractalRatio_iff hs_mem.1 (hs_mem.2.trans hδ₀_lt1) hν0
      (measure_ne_top ν _)).mpr (hb ⟨hrs, hsb.trans_le (min_le_left _ _)⟩)).not_ge (hx.2 s hs_mem)
  have haux : multifractalPackingPreMeasureAux μ q t δ₀ (ratLeBallSet μ ν q t n) ≤
      ENNReal.ofReal (2 ^ t) * ν Set.univ := by
    refine multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_
    have hpair : Pairwise (Function.onFun Disjoint
        fun i : ↥I ↦ Metric.closedBall (x i.1) (r i.1)) :=
      fun a b hab ↦ hp.pairwise_disjoint a.2 b.2 (Subtype.coe_injective.ne hab)
    calc
      (∑' i : I, multifractalWeight μ q t (x i.1) (r i.1))
        ≤ ∑' i : I, ENNReal.ofReal (2 ^ t) * ν (Metric.closedBall (x i.1) (r i.1)) :=
          tsum_le_tsum fun i ↦ by
            have hri : r i.1 ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨hp.radius_pos i.2, hp.radius_lt i.2⟩
            rw [← ofReal_two_rpow_mul_eq_multifractalWeight μ q t (x i.1) hri.1]
            exact mul_le_mul' le_rfl (hball_le (x i.1) (hp.center_mem i.2) (r i.1) hri)
      _ = ENNReal.ofReal (2 ^ t) * ∑' i : I, ν (Metric.closedBall (x i.1) (r i.1)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 ^ t) * ν (⋃ i : I, Metric.closedBall (x i.1) (r i.1)) := by
          rw [measure_iUnion hpair (fun _ ↦ measurableSet_closedBall)]
      _ ≤ ENNReal.ofReal (2 ^ t) * ν Set.univ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
  have hne_top : multifractalPackingMeasure μ q t (ratLeBallSet μ ν q t n) ≠ ⊤ :=
    (((multifractalPackingMeasure_le_preMeasure μ q t hHm).trans
      ((multifractalPackingPreMeasure_le_aux μ q t hδ₀ _).trans haux)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ))).ne
  exact multifractalPackingDim_le_of_multifractalPackingMeasure_ne_top hne_top

private lemma subset_iUnion_packingSet_of_upperLocal_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) (q t : ℝ) {x : X}
    (hx : x ∈ ν.support) (ht : upperLocalMultifractalDim μ ν q x < (t : EReal)) :
    x ∈ ⋃ n : ℕ, ratLeBallSet μ ν q t n := by
  rw [upperLocalMultifractalDim_def] at ht
  obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.eventually_lt_of_limsup_lt ht)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨n, hx, fun s hs ↦ (hIoo ⟨hs.1, hs.2.trans_le ?_⟩).le⟩
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le

private lemma lowerMultifractalPackingDim_le_essInf {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasure ν] (q : ℝ) :
    lowerMultifractalPackingDim μ ν q ≤ essInf (upperLocalMultifractalDim μ ν q) ν := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, hinf_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨n, hn⟩ := exists_pos_of_subset_iUnion (pos_measure_inter_support_of_essInf_lt hinf_lt)
    (fun _ hx ↦ subset_iUnion_packingSet_of_upperLocal_lt μ ν q t hx.1 hx.2)
  exact ht_lt.not_ge ((lowerMultifractalPackingDim_le_of_pos hn).trans
    (multifractalPackingDim_packingSet_le μ ν q t n))

private lemma upperMultifractalPackingDim_le_essSup {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalPackingDim μ ν q ≤ essSup (upperLocalMultifractalDim μ ν q) ν := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, hsup_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hUm : MeasurableSet (⋃ n, ratLeBallSet μ ν q t n) :=
    MeasurableSet.iUnion fun n ↦ packingSet_measurableSet μ ν q t n
  have hνUc : ν (⋃ n, ratLeBallSet μ ν q t n)ᶜ = 0 := ae_iff.mp (by
    filter_upwards [Measure.support_mem_ae (μ := ν), ae_lt_of_essSup_lt hsup_lt] with x hx ht
    exact subset_iUnion_packingSet_of_upperLocal_lt μ ν q t hx ht)
  have hdimU : multifractalPackingDim μ q (⋃ n, ratLeBallSet μ ν q t n) ≤ (t : EReal) := by
    rw [multifractalPackingDim_iUnion]
    exact iSup_le fun n ↦ multifractalPackingDim_packingSet_le μ ν q t n
  exact ht_lt.not_ge ((upperMultifractalPackingDim_le_of_eq_one
    ((prob_compl_eq_zero_iff hUm).mp hνUc)).trans hdimU)

/-- **Theorem 3.2 (2)** (`main.tex:541-547`): the lower $q$-multifractal packing
dimension of $\nu$ equals the $\nu$-essential infimum of $\overline{\alpha}_{\mu,\nu}^q$. -/
theorem lowerMultifractalPackingDim_eq_essInf {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q : ℝ) :
    lowerMultifractalPackingDim μ ν q = essInf (upperLocalMultifractalDim μ ν q) ν :=
  le_antisymm (lowerMultifractalPackingDim_le_essInf μ ν q)
    (essInf_le_lowerMultifractalPackingDim μ ν q)

/-- **Theorem 3.2 (2)** (`main.tex:541-547`): for a Borel probability measure $\nu$,
the upper $q$-multifractal packing dimension of $\nu$ equals the $\nu$-essential supremum of
$\overline{\alpha}_{\mu,\nu}^q$. -/
theorem upperMultifractalPackingDim_eq_essSup {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q : ℝ) :
    upperMultifractalPackingDim μ ν q = essSup (upperLocalMultifractalDim μ ν q) ν :=
  le_antisymm (upperMultifractalPackingDim_le_essSup μ ν q)
    (essSup_le_upperMultifractalPackingDim μ ν q)

end MultifractalPackingTheorem

/-! ### 4. Corollary 3.1: Almost-Everywhere Local Dimension Threshold Equivalences -/

section Corollary31

variable {X : Type*} [MetricSpace X] [ProperSpace X] [HasBesicovitchCovering X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Corollary 3.1 (1)** (`main.tex:661-663`):
$\underline{\dim}_\mu^q(\nu) \ge \alpha$ iff $\underline{\alpha}_{\mu,\nu}^q(x) \ge \alpha$
for $\nu$-a.e. $x$. -/
theorem le_lowerMultifractalHausdorffDim_iff_ae (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q α : ℝ) :
    (α : EReal) ≤ lowerMultifractalHausdorffDim μ ν q ↔
      ∀ᵐ x ∂ν, (α : EReal) ≤ lowerLocalMultifractalDim μ ν q x := by
  rw [lowerMultifractalHausdorffDim_eq_essInf]
  exact ⟨fun h ↦ Filter.Eventually.mono ae_essInf_le fun _ hx ↦ h.trans hx,
    fun h ↦ le_essInf_of_ae_le _ h⟩

/-- **Corollary 3.1 (2)** (`main.tex:666-668`):
$\overline{\dim}_\mu^q(\nu) \le \alpha$ iff $\underline{\alpha}_{\mu,\nu}^q(x) \le \alpha$
for $\nu$-a.e. $x$. -/
theorem upperMultifractalHausdorffDim_le_iff_ae (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q α : ℝ) :
    upperMultifractalHausdorffDim μ ν q ≤ (α : EReal) ↔
      ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x ≤ (α : EReal) := by
  rw [upperMultifractalHausdorffDim_eq_essSup]
  exact ⟨fun h ↦ Filter.Eventually.mono ae_le_essSup fun _ hx ↦ hx.trans h,
    fun h ↦ essSup_le_of_ae_le _ h⟩

/-- **Corollary 3.1 (3)** (`main.tex:671-672`):
$\underline{\mathrm{Dim}}_\mu^q(\nu) \ge \alpha$ iff
$\overline{\alpha}_{\mu,\nu}^q(x) \ge \alpha$ for $\nu$-a.e. $x$. -/
theorem le_lowerMultifractalPackingDim_iff_ae (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q α : ℝ) :
    (α : EReal) ≤ lowerMultifractalPackingDim μ ν q ↔
      ∀ᵐ x ∂ν, (α : EReal) ≤ upperLocalMultifractalDim μ ν q x := by
  rw [lowerMultifractalPackingDim_eq_essInf]
  exact ⟨fun h ↦ Filter.Eventually.mono ae_essInf_le fun _ hx ↦ h.trans hx,
    fun h ↦ le_essInf_of_ae_le _ h⟩

/-- **Corollary 3.1 (4)** (`main.tex:675-676`):
$\overline{\mathrm{Dim}}_\mu^q(\nu) \le \alpha$ iff
$\overline{\alpha}_{\mu,\nu}^q(x) \le \alpha$ for $\nu$-a.e. $x$. -/
theorem upperMultifractalPackingDim_le_iff_ae (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q α : ℝ) :
    upperMultifractalPackingDim μ ν q ≤ (α : EReal) ↔
      ∀ᵐ x ∂ν, upperLocalMultifractalDim μ ν q x ≤ (α : EReal) := by
  rw [upperMultifractalPackingDim_eq_essSup]
  exact ⟨fun h ↦ Filter.Eventually.mono ae_le_essSup fun _ hx ↦ hx.trans h,
    fun h ↦ essSup_le_of_ae_le _ h⟩

end Corollary31

end Papers.arxiv_1806_04636

end
