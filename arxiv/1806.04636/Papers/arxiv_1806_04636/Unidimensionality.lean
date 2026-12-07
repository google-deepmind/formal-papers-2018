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

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_1806_04636.LocalDimension

import PaperLib.MeasureTheory.Geometric.SubspaceBall

/-!
# Unidimensionality, Ergodicity, and Classical $q = 0$ Specializations

Formalization of Section 3 unidimensionality criteria, ergodicity, and Remark 3.3 from Bilel
Selmi, *Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 773–964), under standard Lean axioms.

## Source correspondence

- `main.tex:773-820` (Lemma 3.1 & Theorem 3.3):
  `multifractalHausdorff_support_iff_ac_singular[']`, `isMultifractalUnidimensional_tfae`,
  `isMultifractalUnidimensional_iff_{support_null,support_null',ac_singular}`.
- `main.tex:823-895` (Theorem 3.4): `isExactMultifractalPackingDim_tfae`,
  `isExactMultifractalPackingDim_iff_{support_null,support_null',ac_singular}`.
- `main.tex:896-955` (Proposition 3.1): `tendsto_log_volume_closedBall_div_log`,
  `{lower,upper}LocalMultifractalDim_volume_eq`,
  `isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_{lipschitzOn,lipschitz,support}`.
- `main.tex:956-964` (Remark 3.3): `dim_eq_of_ae_localMultifractalDim_eq` and `q = 0` bridges
  (`{lower,upper}LocalMultifractalDim_zero_eq_{lower,upper}PointwiseDim`,
  `{lower,upper}Multifractal{Hausdorff,Packing}Dim_zero_eq`,
  `{absolutelyContinuous,mutuallySingular}_multifractal{Hausdorff,Packing}Measure_zero_iff`,
  `{lower,upper}{Hausdorff,Packing}Dim_eq_{essInf,essSup}_{lower,upper}PointwiseDim`).

## Formalization notes

None.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1806_04636

/-! ### 1. Abstract Unidimensionality Equivalences, Lemma 3.1, and Theorems 3.3 & 3.4 -/

section UnidimensionalityCriteria

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ s : ℝ, (s : EReal) < a → (s : EReal) ≤ b) : a ≤ b := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hbs, hsa⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact hbs.not_ge (h s hsa)

private lemma ereal_le_of_forall_add_one_div {d : EReal} {a : ℝ}
    (h : ∀ k : ℕ, d ≤ ((a + 1 / (k + 1 : ℝ) : ℝ) : EReal)) : d ≤ (a : EReal) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨b, hab, hbd⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab))
  exact (hbd.trans_le (h k)).not_gt (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma abstract_dim_eq_iff_ac_singular {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (lo hi : EReal) (M : ℝ → Measure X) (hlo_le : lo ≤ hi)
    (hlo_eq : lo = ⨆ (t : ℝ) (_ : ν ≪ M t), (t : EReal))
    (hhi_eq : hi = ⨅ (t : ℝ) (_ : ν ⟂ₘ M t), (t : EReal))
    (hanti : ∀ {s t : ℝ} {E : Set X}, s ≤ t → M t E ≤ M s E) (α : ℝ) :
    (hi = lo ∧ lo = (α : EReal)) ↔
      (∀ ε : ℝ, 0 < ε → ν ≪ M (α - ε)) ∧ (∀ ε : ℝ, 0 < ε → ν ⟂ₘ M (α + ε)) := by
  constructor
  · rintro ⟨h_eq, hlo_α⟩
    have hhi_α : hi = (α : EReal) := h_eq.trans hlo_α
    refine ⟨fun ε hε A hMA ↦ ?_, fun ε hε ↦ ?_⟩
    · have hlt : ((α - ε : ℝ) : EReal) < lo :=
        hlo_α.symm ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self α hε)
      rw [hlo_eq, lt_iSup_iff] at hlt; simp only [lt_iSup_iff, exists_prop] at hlt
      obtain ⟨t, hac, hαt⟩ := hlt
      exact hac (le_antisymm ((hanti (EReal.coe_lt_coe_iff.mp hαt).le).trans_eq hMA) zero_le)
    · have hlt : hi < ((α + ε : ℝ) : EReal) :=
        hhi_α.symm ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hε)
      rw [hhi_eq, iInf_lt_iff] at hlt; simp only [iInf_lt_iff, exists_prop] at hlt
      obtain ⟨t, ⟨A, _, hνA, hMAc⟩, htα⟩ := hlt
      exact Measure.MutuallySingular.mk hνA
        (le_antisymm ((hanti (EReal.coe_lt_coe_iff.mp htα).le).trans_eq hMAc) zero_le)
        (Set.union_compl_self A).superset
  · rintro ⟨hac, hsing⟩
    have hα_le : (α : EReal) ≤ lo := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨t, hlo_t, htα⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have ht_ac : ν ≪ M t := by
        simpa [sub_sub_cancel] using hac (α - t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp htα))
      exact hlo_t.not_ge (hlo_eq ▸ le_iSup₂_of_le t ht_ac le_rfl)
    have hhi_le : hi ≤ (α : EReal) := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨t, hαt, ht_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have ht_sing : ν ⟂ₘ M t := by
        simpa [add_sub_cancel] using hsing (t - α) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hαt))
      exact ht_hi.not_ge (hhi_eq ▸ iInf₂_le t ht_sing)
    have hlo_α : lo = (α : EReal) := le_antisymm (hlo_le.trans hhi_le) hα_le
    exact ⟨(le_antisymm hhi_le (hα_le.trans hlo_le)).trans hlo_α.symm, hlo_α⟩

private lemma abstract_support_tfae {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (D : Set X → EReal) (M : ℝ → Measure X)
    (h_mono : ∀ {E F : Set X}, E ⊆ F → D E ≤ D F)
    (h_le : ∀ {t : ℝ} {E : Set X}, M t E = 0 → D E ≤ (t : EReal))
    (h_lt : ∀ {t : ℝ} {E : Set X}, D E < (t : EReal) → M t E = 0) (α : ℝ) :
    List.TFAE
      [ (∃ E : Set X, MeasurableSet E ∧ D E = (α : EReal) ∧ ν E = 1) ∧
          (∀ E : Set X, MeasurableSet E → D E < (α : EReal) → ν E = 0),
        (∃ E : Set X, D E = (α : EReal) ∧ ν E = 1) ∧
          (∀ E : Set X, MeasurableSet E → D E < (α : EReal) → ν E = 0),
        (∃ E : Set X, D E = (α : EReal) ∧ ν E = 1) ∧ (∀ E : Set X, D E < (α : EReal) → ν E = 0),
        (∀ ε : ℝ, 0 < ε → ν ≪ M (α - ε)) ∧ (∀ ε : ℝ, 0 < ε → ν ⟂ₘ M (α + ε)) ] := by
  tfae_have 1 → 3 := fun ⟨⟨E₁, _, hD₁, hν₁⟩, hnull⟩ ↦ ⟨⟨E₁, hD₁, hν₁⟩, fun E hDE ↦ by
    obtain ⟨u, hDEu, huα⟩ := EReal.lt_iff_exists_real_btwn.mp hDE
    obtain ⟨B, hEB, hBm, hMB⟩ := exists_measurable_superset_of_null (h_lt hDEu)
    exact measure_mono_null hEB (hnull B hBm ((h_le hMB).trans_lt huα))⟩
  tfae_have 3 → 2 := fun ⟨ha, hb⟩ ↦ ⟨ha, fun E _ ↦ hb E⟩
  tfae_have 2 → 4 := by
    rintro ⟨⟨E₁, hE₁_dim, hE₁_nu⟩, hnull⟩
    refine ⟨fun ε hε A hMA ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨B, hAB, hBm, hMB⟩ := exists_measurable_superset_of_null hMA
      exact measure_mono_null hAB
        (hnull B hBm ((h_le hMB).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_lt_self α hε))))
    · obtain ⟨B, hEB, hBm, hMB⟩ := exists_measurable_superset_of_null
        (h_lt (hE₁_dim ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hε)))
      exact ⟨Bᶜ, hBm.compl, (prob_compl_eq_zero_iff hBm).mpr
        (le_antisymm prob_le_one (hE₁_nu ▸ measure_mono hEB)), by simpa using hMB⟩
  tfae_have 4 → 1 := by
    rintro ⟨hac, hsing⟩
    have hB_ex : ∀ k : ℕ, ∃ B : Set X,
        MeasurableSet B ∧ M (α + 1 / (k + 1 : ℝ)) B = 0 ∧ ν Bᶜ = 0 := fun k ↦ by
      obtain ⟨A, hAm, hνA, hMAc⟩ := hsing (1 / (k + 1 : ℝ)) Nat.one_div_pos_of_nat
      exact ⟨Aᶜ, hAm.compl, hMAc, by simpa using hνA⟩
    choose B hBm hMB hνBc using hB_ex
    let F : Set X := ⋂ k : ℕ, B k
    have hFm : MeasurableSet F := MeasurableSet.iInter hBm
    have hνF : ν F = 1 :=
      (prob_compl_eq_zero_iff hFm).mp (by rw [Set.compl_iInter]; exact measure_iUnion_null hνBc)
    have hDF_le : D F ≤ (α : EReal) := ereal_le_of_forall_add_one_div fun k ↦
      (h_mono (Set.iInter_subset B k)).trans (h_le (hMB k))
    have hα_le_DF : (α : EReal) ≤ D F := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨u, hDFu, huα⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have huα' : u < α := EReal.coe_lt_coe_iff.mp huα
      have hνF0 : ν F = 0 := hac ((α - u) / 2) (by linarith)
        (h_lt (hDFu.trans (EReal.coe_lt_coe_iff.mpr (by linarith))))
      exact zero_ne_one (hνF0.symm.trans hνF)
    refine ⟨⟨F, hFm, le_antisymm hDF_le hα_le_DF, hνF⟩, fun E _ hDE ↦ ?_⟩
    obtain ⟨u, hDEu, huα⟩ := EReal.lt_iff_exists_real_btwn.mp hDE
    have huα' : u < α := EReal.coe_lt_coe_iff.mp huα
    exact hac ((α - u) / 2) (by linarith)
      (h_lt (hDEu.trans (EReal.coe_lt_coe_iff.mpr (by linarith))))
  tfae_finish

section HausdorffCriteria

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lemma 3.1** (`main.tex:798-816`): equivalence between the support/null-set condition and
$\nu \ll \mathcal{H}_\mu^{q,\alpha-\varepsilon}$ and
$\nu \perp \mathcal{H}_\mu^{q,\alpha+\varepsilon}$. -/
theorem multifractalHausdorff_support_iff_ac_singular (μ ν : Measure X)
    [IsProbabilityMeasure ν] (q α : ℝ) :
    ((∃ E : Set X, MeasurableSet E ∧ multifractalHausdorffDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, MeasurableSet E → multifractalHausdorffDim μ q E < (α : EReal) → ν E = 0)) ↔
      (∀ ε : ℝ, 0 < ε → ν ≪ multifractalHausdorffMeasure μ q (α - ε)) ∧
        (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalHausdorffMeasure μ q (α + ε)) :=
  (abstract_support_tfae ν (multifractalHausdorffDim μ q) (multifractalHausdorffMeasure μ q)
    (fun h ↦ multifractalHausdorffDim_mono h)
    multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
    multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt α).out 1 4

/-- **Lemma 3.1** (`main.tex:798-816`, literal form without `MeasurableSet` on the witness). -/
theorem multifractalHausdorff_support_iff_ac_singular' (μ ν : Measure X)
    [IsProbabilityMeasure ν] (q α : ℝ) :
    ((∃ E : Set X, multifractalHausdorffDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, MeasurableSet E → multifractalHausdorffDim μ q E < (α : EReal) → ν E = 0)) ↔
      (∀ ε : ℝ, 0 < ε → ν ≪ multifractalHausdorffMeasure μ q (α - ε)) ∧
        (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalHausdorffMeasure μ q (α + ε)) :=
  (abstract_support_tfae ν (multifractalHausdorffDim μ q) (multifractalHausdorffMeasure μ q)
    (fun h ↦ multifractalHausdorffDim_mono h)
    multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
    multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt α).out 2 4

/-- **Theorem 3.3** (`main.tex:773-820`): TFAE characterization of
$(q, \mu)$-unidimensionality of $\nu$ with common dimension $\alpha$. -/
theorem isMultifractalUnidimensional_tfae (μ ν : Measure X) [IsProbabilityMeasure ν] (q α : ℝ) :
    List.TFAE
      [ IsMultifractalUnidimensional μ ν q ∧ lowerMultifractalHausdorffDim μ ν q = (α : EReal),
        (∃ E : Set X, MeasurableSet E ∧ multifractalHausdorffDim μ q E = (α : EReal) ∧ ν E = 1) ∧
          (∀ E : Set X, MeasurableSet E → multifractalHausdorffDim μ q E < (α : EReal) → ν E = 0),
        (∀ ε : ℝ, 0 < ε → ν ≪ multifractalHausdorffMeasure μ q (α - ε)) ∧
          (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalHausdorffMeasure μ q (α + ε)) ] := by
  tfae_have 1 ↔ 3 := by
    rw [isMultifractalUnidimensional_iff]
    exact abstract_dim_eq_iff_ac_singular ν _ _ (multifractalHausdorffMeasure μ q)
      (lowerMultifractalHausdorffDim_le_upper μ ν q)
      (lowerMultifractalHausdorffDim_eq_iSup_ac μ ν q)
      (upperMultifractalHausdorffDim_eq_iInf_mutuallySingular μ ν q)
      (fun h ↦ multifractalHausdorffMeasure_anti_exp μ q h _) α
  tfae_have 2 ↔ 3 := multifractalHausdorff_support_iff_ac_singular μ ν q α
  tfae_finish

/-- Equivalence between (1) and (2) in Theorem 3.3 (`main.tex:773-783`). -/
theorem isMultifractalUnidimensional_iff_support_null (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsMultifractalUnidimensional μ ν q ∧ lowerMultifractalHausdorffDim μ ν q = (α : EReal)) ↔
      (∃ E : Set X, MeasurableSet E ∧ multifractalHausdorffDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, MeasurableSet E →
          multifractalHausdorffDim μ q E < (α : EReal) → ν E = 0) :=
  (isMultifractalUnidimensional_tfae μ ν q α).out 1 2

/-- Literal `main.tex:773-783` form of Theorem 3.3, without `MeasurableSet` on the
full-measure witness in (1). -/
theorem isMultifractalUnidimensional_iff_support_null' (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsMultifractalUnidimensional μ ν q ∧ lowerMultifractalHausdorffDim μ ν q = (α : EReal)) ↔
      (∃ E : Set X, multifractalHausdorffDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, MeasurableSet E →
          multifractalHausdorffDim μ q E < (α : EReal) → ν E = 0) :=
  ((isMultifractalUnidimensional_tfae μ ν q α).out 1 3).trans
    (multifractalHausdorff_support_iff_ac_singular' μ ν q α).symm

/-- Equivalence between (1) and (3) in Theorem 3.3 (`main.tex:785-795`). -/
theorem isMultifractalUnidimensional_iff_ac_singular (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsMultifractalUnidimensional μ ν q ∧ lowerMultifractalHausdorffDim μ ν q = (α : EReal)) ↔
      (∀ ε : ℝ, 0 < ε → ν ≪ multifractalHausdorffMeasure μ q (α - ε)) ∧
        (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalHausdorffMeasure μ q (α + ε)) :=
  (isMultifractalUnidimensional_tfae μ ν q α).out 1 3

end HausdorffCriteria

section PackingCriteria

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 3.4** (`main.tex:823-895`): TFAE characterization of exact
multifractal packing dimension $\overline{\mathrm{Dim}}_\mu^q(\nu) =
\underline{\mathrm{Dim}}_\mu^q(\nu) = \alpha$. -/
theorem isExactMultifractalPackingDim_tfae (μ ν : Measure X) [IsProbabilityMeasure ν] (q α : ℝ) :
    List.TFAE
      [ IsExactMultifractalPackingDim μ ν q ∧ lowerMultifractalPackingDim μ ν q = (α : EReal),
        (∃ E : Set X, MeasurableSet E ∧ multifractalPackingDim μ q E = (α : EReal) ∧ ν E = 1) ∧
          (∀ E : Set X, MeasurableSet E → multifractalPackingDim μ q E < (α : EReal) → ν E = 0),
        (∀ ε : ℝ, 0 < ε → ν ≪ multifractalPackingMeasure μ q (α - ε)) ∧
          (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalPackingMeasure μ q (α + ε)) ] := by
  tfae_have 1 ↔ 3 := by
    rw [isExactMultifractalPackingDim_iff]
    exact abstract_dim_eq_iff_ac_singular ν _ _ (multifractalPackingMeasure μ q)
      (lowerMultifractalPackingDim_le_upper μ ν q)
      (lowerMultifractalPackingDim_eq_iSup_ac μ ν q)
      (upperMultifractalPackingDim_eq_iInf_mutuallySingular μ ν q)
      (fun h ↦ multifractalPackingMeasure_anti_exp μ q h _) α
  tfae_have 2 ↔ 3 := (abstract_support_tfae ν (multifractalPackingDim μ q)
    (multifractalPackingMeasure μ q) (fun h ↦ multifractalPackingDim_mono h)
    multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
    multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt α).out 1 4
  tfae_finish

/-- Equivalence between (1) and (2) in Theorem 3.4 (`main.tex:823-835`). -/
theorem isExactMultifractalPackingDim_iff_support_null (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsExactMultifractalPackingDim μ ν q ∧ lowerMultifractalPackingDim μ ν q = (α : EReal)) ↔
      (∃ E : Set X, MeasurableSet E ∧ multifractalPackingDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, MeasurableSet E → multifractalPackingDim μ q E < (α : EReal) → ν E = 0) :=
  (isExactMultifractalPackingDim_tfae μ ν q α).out 1 2

/-- Literal `main.tex:823-843` form of Theorem 3.4, without `MeasurableSet`. -/
theorem isExactMultifractalPackingDim_iff_support_null' (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsExactMultifractalPackingDim μ ν q ∧ lowerMultifractalPackingDim μ ν q = (α : EReal)) ↔
      (∃ E : Set X, multifractalPackingDim μ q E = (α : EReal) ∧ ν E = 1) ∧
        (∀ E : Set X, multifractalPackingDim μ q E < (α : EReal) → ν E = 0) :=
  ((isExactMultifractalPackingDim_tfae μ ν q α).out 1 3).trans
    ((abstract_support_tfae ν (multifractalPackingDim μ q) (multifractalPackingMeasure μ q)
      (fun h ↦ multifractalPackingDim_mono h)
      multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
      multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt α).out 3 4).symm

/-- Equivalence between (1) and (3) in Theorem 3.4 (`main.tex:835-842`). -/
theorem isExactMultifractalPackingDim_iff_ac_singular (μ ν : Measure X) [IsProbabilityMeasure ν]
    (q α : ℝ) :
    (IsExactMultifractalPackingDim μ ν q ∧ lowerMultifractalPackingDim μ ν q = (α : EReal)) ↔
      (∀ ε : ℝ, 0 < ε → ν ≪ multifractalPackingMeasure μ q (α - ε)) ∧
        (∀ ε : ℝ, 0 < ε → ν ⟂ₘ multifractalPackingMeasure μ q (α + ε)) :=
  (isExactMultifractalPackingDim_tfae μ ν q α).out 1 3

end PackingCriteria

end UnidimensionalityCriteria

/-! ### 2. Euclidean Ball Volume Asymptotics and Local Dimension Shift -/

section EuclideanVolumeShift

private lemma volume_closedBall_eq_ofReal_center {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) :
    volume (Metric.closedBall x R) = ENNReal.ofReal (EuclideanSpace.unitBallVolume n * R ^ n) := by
  have hv : Metric.closedBall x R = x +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  rw [hv, measure_vadd, EuclideanSpace.volume_closedBall_eq_ofReal n hR]

/-- The logarithmic volume ratio `Real.log (volume.real (closedBall x r)) / Real.log r` converges
to `n` as `r → 0⁺` in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_log_volume_closedBall_div_log (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r : ℝ ↦ Real.log (volume.real (Metric.closedBall x r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have hlim : Tendsto
      (fun r : ℝ ↦ Real.log (EuclideanSpace.unitBallVolume n) / Real.log r + (n : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := Real.log (EuclideanSpace.unitBallVolume n))).div_atBot
      Real.tendsto_log_nhdsGT_zero).add_const (n : ℝ)
  refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦ ?_)
  have hV : 0 < EuclideanSpace.unitBallVolume n := EuclideanSpace.unitBallVolume_pos n
  have hvol : volume.real (Metric.closedBall x r) = EuclideanSpace.unitBallVolume n * r ^ n := by
    rw [Measure.real, volume_closedBall_eq_ofReal_center x hr.1.le,
      ENNReal.toReal_ofReal (mul_nonneg hV.le (pow_nonneg hr.1.le n))]
  dsimp only
  rw [hvol, Real.log_mul hV.ne' (pow_pos hr.1 n).ne', Real.log_pow, add_div, mul_div_assoc,
    div_self (Real.log_neg hr.1 hr.2).ne, mul_one]

private lemma lt_sub_coe_iff {a : EReal} {s c : ℝ} :
    (s : EReal) < a - (c : EReal) ↔ ((s + c : ℝ) : EReal) < a := by
  induction a with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; exact lt_sub_iff_add_lt
  | top => simp only [EReal.top_sub_coe, EReal.coe_lt_top]

private lemma le_sub_coe_iff {a : EReal} {s c : ℝ} :
    (s : EReal) ≤ a - (c : EReal) ↔ ((s + c : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact le_sub_iff_add_le
  | top => simp

private lemma eventually_rpow_le_const {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ^ p ≤ C := by
  filter_upwards [Ioo_mem_nhdsGT (Real.rpow_pos_of_pos hC p⁻¹)] with r hr
  calc r ^ p ≤ (C ^ p⁻¹) ^ p := Real.rpow_le_rpow hr.1.le hr.2.le hp.le
    _ = C := Real.rpow_inv_rpow hC.le hp.ne'

private lemma volume_closedBall_rpow_mul_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (q t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) =
      ENNReal.ofReal (EuclideanSpace.unitBallVolume n ^ q * r ^ (t + q * n)) := by
  have hV : 0 < EuclideanSpace.unitBallVolume n := EuclideanSpace.unitBallVolume_pos n
  have hVn : 0 < EuclideanSpace.unitBallVolume n * r ^ n := mul_pos hV (pow_pos hr n)
  rw [volume_closedBall_eq_ofReal_center x hr.le, ENNReal.ofReal_rpow_of_pos hVn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hVn.le q), Real.mul_rpow hV.le (pow_nonneg hr.le n),
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_assoc, ← Real.rpow_add hr,
    mul_comm (n : ℝ) q, add_comm (q * n) t]

private lemma eventually_volume_rpow_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    {s t : ℝ} (hst : s < t) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      volume (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ t) ≤
        ENNReal.ofReal (r ^ (s + q * n)) := by
  have hC : 0 < EuclideanSpace.unitBallVolume n ^ q :=
    Real.rpow_pos_of_pos (EuclideanSpace.unitBallVolume_pos n) q
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le_const (inv_pos.mpr hC) (sub_pos.mpr hst)]
    with r (hr : 0 < r) hrp
  rw [volume_closedBall_rpow_mul_rpow x q t hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : EuclideanSpace.unitBallVolume n ^ q * r ^ (t - s) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrp hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  rw [show t + q * n = (t - s) + (s + q * n) by ring, Real.rpow_add hr, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hr _).le h1

private lemma eventually_rpow_le_volume_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    {s t : ℝ} (hst : s < t) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (r ^ (t + q * n)) ≤
        volume (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ s) := by
  have hC : 0 < EuclideanSpace.unitBallVolume n ^ q :=
    Real.rpow_pos_of_pos (EuclideanSpace.unitBallVolume_pos n) q
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le_const hC (sub_pos.mpr hst)]
    with r (hr : 0 < r) hrp
  rw [volume_closedBall_rpow_mul_rpow x q s hr]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show t + q * n = (t - s) + (s + q * n) by ring, Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_right hrp (Real.rpow_pos_of_pos hr _).le

/-- Lower local multifractal dimension relative to `volume` on `EuclideanSpace ℝ (Fin n)` shifts
the classical local dimension by `-q * n`. -/
theorem lowerLocalMultifractalDim_volume_eq {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support) :
    lowerLocalMultifractalDim volume ν q x =
      lowerLocalMultifractalDim volume ν 0 x - ((q * n : ℝ) : EReal) := by
  refine le_antisymm (ereal_le_of_forall_coe_lt fun s hs ↦ ?_)
      (ereal_le_of_forall_coe_lt fun s hs ↦ ?_)
  · obtain ⟨t, hst, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    rw [le_sub_coe_iff]
    refine le_lowerLocalMultifractalDim_of_eventually_measure_closedBall_le hx ?_
    filter_upwards [eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim hx ht_lt,
      eventually_volume_rpow_le x q (EReal.coe_lt_coe_iff.mp hst)] with r hr1 hr2
    simpa only [ENNReal.rpow_zero, one_mul] using hr1.le.trans hr2
  · rw [lt_sub_coe_iff] at hs
    obtain ⟨u, hsu, hu_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    have hst : s < u - q * n := by linarith [EReal.coe_lt_coe_iff.mp hsu]
    have hu_eq : (u : EReal) = (((u - q * n) + q * n : ℝ) : EReal) := by simp
    refine le_lowerLocalMultifractalDim_of_eventually_measure_closedBall_le hx ?_
    filter_upwards [eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim hx
      (hu_eq ▸ hu_lt), eventually_rpow_le_volume_rpow x q hst] with r hr1 hr2
    exact (by simpa only [ENNReal.rpow_zero, one_mul] using hr1.le :
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ ((u - q * n) + q * n))).trans hr2

/-- Upper local multifractal dimension relative to `volume` on `EuclideanSpace ℝ (Fin n)` shifts
the classical local dimension by `-q * n`. -/
theorem upperLocalMultifractalDim_volume_eq {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support) :
    upperLocalMultifractalDim volume ν q x =
      upperLocalMultifractalDim volume ν 0 x - ((q * n : ℝ) : EReal) := by
  refine le_antisymm (ereal_le_of_forall_coe_lt fun s hs ↦ ?_)
      (ereal_le_of_forall_coe_lt fun s hs ↦ ?_)
  · obtain ⟨t, hst, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    rw [le_sub_coe_iff]
    refine le_upperLocalMultifractalDim_of_frequently_measure_closedBall_le hx ?_
    have hfreq := (frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim hx
      ht_lt).and_eventually (eventually_volume_rpow_le x q (EReal.coe_lt_coe_iff.mp hst))
    refine hfreq.mono fun r ⟨hr1, hr2⟩ ↦ ?_
    simpa only [ENNReal.rpow_zero, one_mul] using hr1.le.trans hr2
  · rw [lt_sub_coe_iff] at hs
    obtain ⟨u, hsu, hu_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    have hst : s < u - q * n := by linarith [EReal.coe_lt_coe_iff.mp hsu]
    have hu_eq : (u : EReal) = (((u - q * n) + q * n : ℝ) : EReal) := by simp
    refine le_upperLocalMultifractalDim_of_frequently_measure_closedBall_le hx ?_
    have hfreq := (frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim hx
      (hu_eq ▸ hu_lt)).and_eventually (eventually_rpow_le_volume_rpow x q hst)
    refine hfreq.mono fun r ⟨hr1, hr2⟩ ↦ ?_
    exact (by simpa only [ENNReal.rpow_zero, one_mul] using hr1.le :
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ ((u - q * n) + q * n))).trans hr2

end EuclideanVolumeShift

/-! ### 3. Proposition 3.1: Ergodicity and Lipschitz Invariance Imply Unidimensionality -/

section ErgodicityUnidimensionality

private lemma ae_eq_of_ae_comp_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {T : α → α} (hT : MeasurePreserving T ν ν)
    {g : α → EReal} (hg : Measurable g) (hle : ∀ᵐ x ∂ν, g (T x) ≤ g x) :
    g ∘ T =ᵐ[ν] g := by
  have hrat : ∀ r : ℚ, T ⁻¹' {x | ((r : ℝ) : EReal) < g x} =ᵐ[ν]
      {x | ((r : ℝ) : EReal) < g x} := fun r ↦ by
    have hAm : MeasurableSet {x | ((r : ℝ) : EReal) < g x} := hg measurableSet_Ioi
    exact ae_eq_of_ae_subset_of_measure_ge (hle.mono fun x hx hTx ↦ lt_of_lt_of_le hTx hx)
      (hT.measure_preimage hAm.nullMeasurableSet).ge
      (hAm.nullMeasurableSet.preimage hT.quasiMeasurePreserving) (measure_ne_top ν _)
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hlt; exact h1.not_gt ((hx r).mpr h2)
  · obtain ⟨r, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hgt; exact h1.not_gt ((hx r).mp h2)

private lemma essInf_eq_essSup_of_ergodic_ae_comp_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {T : α → α} (hE : Ergodic T ν)
    {g : α → EReal} (hg : Measurable g) (hle : ∀ᵐ x ∂ν, g (T x) ≤ g x) :
    essInf g ν = essSup g ν := by
  obtain ⟨c, hc⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable
    (ae_eq_of_ae_comp_le hE.toMeasurePreserving hg hle)
  have hc' : g =ᵐ[ν] fun _ ↦ c := hc
  rw [essInf_congr_ae hc', essSup_congr_ae hc', essInf_const' c, essSup_const' c]

private lemma measure_closedBall_le_image_of_lipschitzOn {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : MeasurePreserving T ν ν) (hLip : LipschitzOnWith K T ν.support)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support) (r : ℝ) :
    ν (Metric.closedBall x r) ≤ ν (Metric.closedBall (T x) ((K : ℝ) * r)) := by
  have hsub : ν.support ∩ Metric.closedBall x r ⊆ T ⁻¹' Metric.closedBall (T x) ((K : ℝ) * r) :=
    fun y ⟨hys, hyb⟩ ↦ (hLip.dist_le_mul y hys x hx).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hyb) K.2)
  have hsplit : Metric.closedBall x r ⊆ (ν.support ∩ Metric.closedBall x r) ∪ ν.supportᶜ := by
    intro y hy
    by_cases hys : y ∈ ν.support
    · exact Or.inl ⟨hys, hy⟩
    · exact Or.inr hys
  have h_eq : ν (Metric.closedBall x r) = ν (ν.support ∩ Metric.closedBall x r) :=
    le_antisymm ((measure_mono hsplit).trans ((measure_union_le _ _).trans (by simp)))
      (measure_mono Set.inter_subset_right)
  calc ν (Metric.closedBall x r) = ν (ν.support ∩ Metric.closedBall x r) := h_eq
    _ ≤ ν (T ⁻¹' Metric.closedBall (T x) ((K : ℝ) * r)) := measure_mono hsub
    _ = ν (Metric.closedBall (T x) ((K : ℝ) * r)) :=
        hT.measure_preimage measurableSet_closedBall.nullMeasurableSet

private lemma tendsto_const_mul_nhdsGT_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (fun r : ℝ ↦ K * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul K).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ mul_pos hK hr)

private lemma frequently_mul_of_frequently {K : ℝ} (hK : 0 < K) {P : ℝ → Prop}
    (h : ∃ᶠ u : ℝ in 𝓝[>] (0 : ℝ), P u) : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ), P (K * r) :=
  (tendsto_const_mul_nhdsGT_zero (inv_pos.mpr hK)).frequently
    (h.mono fun u hu ↦ by simpa [mul_inv_cancel_left₀ hK.ne'] using hu)

private lemma scaling_weight_eventually_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hK : 0 < K) {q s t : ℝ} (hst : s < t) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      volume (Metric.closedBall y (K * r)) ^ q * ENNReal.ofReal ((K * r) ^ t) ≤
        volume (Metric.closedBall x r) ^ q * ENNReal.ofReal (r ^ s) := by
  have hV : 0 < EuclideanSpace.unitBallVolume n := EuclideanSpace.unitBallVolume_pos n
  have hC : 0 < K ^ (t + q * n) := Real.rpow_pos_of_pos hK _
  filter_upwards [self_mem_nhdsWithin, eventually_rpow_le_const (inv_pos.mpr hC) (sub_pos.mpr hst)]
    with r (hr : 0 < r) hrp
  rw [volume_closedBall_rpow_mul_rpow y q t (mul_pos hK hr),
    volume_closedBall_rpow_mul_rpow x q s hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K ^ (t + q * n) * r ^ (t - s) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrp hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  rw [Real.mul_rpow hK.le hr.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV.le q)
  calc K ^ (t + q * n) * r ^ (t + q * n)
      = (K ^ (t + q * n) * r ^ (t - s)) * r ^ (s + q * n) := by
          rw [mul_assoc, ← Real.rpow_add hr]; ring_nf
    _ ≤ 1 * r ^ (s + q * n) := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hr _).le
    _ = r ^ (s + q * n) := one_mul _

private lemma localMultifractalDim_comp_le_of_support {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (q : ℝ) {K : ℝ≥0}
    (hK : 0 < K) {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : MeasurePreserving T ν ν) (hLip : LipschitzOnWith K T ν.support)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support) (hTx : T x ∈ ν.support) :
    lowerLocalMultifractalDim volume ν q (T x) ≤ lowerLocalMultifractalDim volume ν q x ∧
      upperLocalMultifractalDim volume ν q (T x) ≤ upperLocalMultifractalDim volume ν q x := by
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  refine ⟨ereal_le_of_forall_coe_lt fun s hs ↦ ?_, ereal_le_of_forall_coe_lt fun s hs ↦ ?_⟩
  · obtain ⟨t, hst, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    have hev1 := (tendsto_const_mul_nhdsGT_zero hK').eventually
      (eventually_measure_closedBall_lt_of_lt_lowerLocalMultifractalDim hTx ht_lt)
    refine le_lowerLocalMultifractalDim_of_eventually_measure_closedBall_le hx ?_
    filter_upwards [hpos, hev1, scaling_weight_eventually_le (x := x) (y := T x) hK'
      (q := q) (EReal.coe_lt_coe_iff.mp hst)] with r hr hr1 hr2
    exact (measure_closedBall_le_image_of_lipschitzOn hT hLip hx r).trans (hr1.le.trans hr2)
  · obtain ⟨t, hst, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs
    have hfreq1 := frequently_mul_of_frequently hK'
      (frequently_measure_closedBall_lt_of_lt_upperLocalMultifractalDim hTx ht_lt)
    refine le_upperLocalMultifractalDim_of_frequently_measure_closedBall_le hx ?_
    refine (hfreq1.and_eventually (hpos.and (scaling_weight_eventually_le (x := x) (y := T x) hK'
      (q := q) (EReal.coe_lt_coe_iff.mp hst)))).mono fun r ⟨hr1, hr, hr2⟩ ↦ ?_
    exact (measure_closedBall_le_image_of_lipschitzOn hT hLip hx r).trans (hr1.le.trans hr2)

/-- **Proposition 3.1** (`main.tex:896-955`, ambient `ℝⁿ → ℝⁿ` form with `LipschitzOnWith` on
`ν.support`): if `ν` is a Borel probability measure on `EuclideanSpace ℝ (Fin n)` and `T` is
`ν`-ergodic and `K`-Lipschitz on `ν.support`, then `ν` is `(q, volume)`-unidimensional and has
exact multifractal packing dimension for every `q : ℝ`.

Note: generalizes Proposition 3.1 by omitting the compact-support hypothesis on `ν`. -/
theorem isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_lipschitzOn {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] (q : ℝ) {K : ℝ≥0}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hE : Ergodic T ν)
    (hLip : LipschitzOnWith K T ν.support) :
    IsMultifractalUnidimensional volume ν q ∧ IsExactMultifractalPackingDim volume ν q := by
  have h_eq : essInf (lowerLocalMultifractalDim volume ν q) ν =
        essSup (lowerLocalMultifractalDim volume ν q) ν ∧
      essInf (upperLocalMultifractalDim volume ν q) ν =
        essSup (upperLocalMultifractalDim volume ν q) ν := by
    by_cases hK0 : K = 0
    · obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
      have hsub : ν.support ⊆ T ⁻¹' {T x₀} := fun x hx ↦
        dist_le_zero.mp (by simpa [hK0] using hLip.dist_le_mul x hx x₀ hx₀)
      have hsing : ν {T x₀} = 1 := by
        rw [← hE.toMeasurePreserving.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
        exact le_antisymm prob_le_one (le_trans ((prob_compl_eq_zero_iff
          Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support).symm.le
          (measure_mono hsub))
      have hae : ∀ᵐ x ∂ν, x = T x₀ := by
        rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr hsing
      have h1 : lowerLocalMultifractalDim volume ν q =ᵐ[ν]
          fun _ ↦ lowerLocalMultifractalDim volume ν q (T x₀) := hae.mono fun _ h ↦ by simp [h]
      have h2 : upperLocalMultifractalDim volume ν q =ᵐ[ν]
          fun _ ↦ upperLocalMultifractalDim volume ν q (T x₀) := hae.mono fun _ h ↦ by simp [h]
      exact ⟨by rw [essInf_congr_ae h1, essSup_congr_ae h1, essInf_const', essSup_const'],
        by rw [essInf_congr_ae h2, essSup_congr_ae h2, essInf_const', essSup_const']⟩
    · have hK_pos : 0 < K := pos_iff_ne_zero.mpr hK0
      have hcomp_supp : ∀ᵐ x ∂ν, T x ∈ ν.support := by
        change ν (T ⁻¹' ν.supportᶜ) = 0
        rw [hE.toMeasurePreserving.measure_preimage
          Measure.isClosed_support.measurableSet.compl.nullMeasurableSet]
        exact Measure.measure_compl_support
      have hsupp : ∀ᵐ x ∂ν, x ∈ ν.support ∧ T x ∈ ν.support :=
        Filter.Eventually.and Measure.support_mem_ae hcomp_supp
      exact ⟨essInf_eq_essSup_of_ergodic_ae_comp_le hE
          (measurable_lowerLocalMultifractalDim volume ν q) (hsupp.mono fun x ⟨hx, hTx⟩ ↦
            (localMultifractalDim_comp_le_of_support q hK_pos hE.toMeasurePreserving
              hLip hx hTx).1),
        essInf_eq_essSup_of_ergodic_ae_comp_le hE
          (measurable_upperLocalMultifractalDim volume ν q) (hsupp.mono fun x ⟨hx, hTx⟩ ↦
            (localMultifractalDim_comp_le_of_support q hK_pos hE.toMeasurePreserving
              hLip hx hTx).2)⟩
  refine ⟨?_, ?_⟩
  · rw [isMultifractalUnidimensional_iff, upperMultifractalHausdorffDim_eq_essSup,
      lowerMultifractalHausdorffDim_eq_essInf, h_eq.1]
  · rw [isExactMultifractalPackingDim_iff, upperMultifractalPackingDim_eq_essSup,
      lowerMultifractalPackingDim_eq_essInf, h_eq.2]

/-- **Proposition 3.1** (`main.tex:896-955`, globally Lipschitz ambient `ℝⁿ → ℝⁿ` form). -/
theorem isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_lipschitz {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] (q : ℝ) {K : ℝ≥0}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hE : Ergodic T ν)
    (hLip : LipschitzWith K T) :
    IsMultifractalUnidimensional volume ν q ∧ IsExactMultifractalPackingDim volume ν q :=
  isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_lipschitzOn ν q hE
    (hLip.lipschitzOnWith (s := ν.support))

/-- **Proposition 3.1** (`main.tex:896-955`, support-subtype form `T : ↥ν.support → ↥ν.support`).
-/
theorem isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_support {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] (q : ℝ) {K : ℝ≥0}
    {T : ↥ν.support → ↥ν.support} (hE : Ergodic T (ν.comap Subtype.val))
    (hLip : LipschitzWith K T) :
    IsMultifractalUnidimensional volume ν q ∧ IsExactMultifractalPackingDim volume ν q := by
  classical
  let Text : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if hx : x ∈ ν.support then (T ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) else x
  have hText_meas : Measurable Text := fun U hU ↦ by
    have heq : Text ⁻¹' U = (Subtype.val '' (T ⁻¹' (Subtype.val ⁻¹' U))) ∪ (ν.supportᶜ ∩ U) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
        Set.mem_compl_iff]
      by_cases hx : x ∈ ν.support <;> simp [Text, hx]
    rw [heq]
    have h_emb := MeasurableEmbedding.subtype_coe (α := EuclideanSpace ℝ (Fin n))
      (s := ν.support) Measure.isClosed_support.measurableSet
    exact (h_emb.measurableSet_image.mpr
      (hLip.continuous.measurable (measurable_subtype_coe hU))).union
      (Measure.isClosed_support.measurableSet.compl.inter hU)
  have h_mp : MeasurePreserving (Subtype.val : ↥ν.support → EuclideanSpace ℝ (Fin n))
      (ν.comap Subtype.val) ν := by
    have hmp := measurePreserving_subtype_coe (μa := ν) (s := ν.support)
      Measure.isClosed_support.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (s := ν.support) Measure.support_mem_ae] at hmp
  have hE_ext : Ergodic Text ν :=
    h_mp.ergodic_of_ergodic_semiconj hE hText_meas fun ⟨x, hx⟩ ↦ by simp [Text, hx]
  have hLip_ext : LipschitzOnWith K Text ν.support := fun x hx y hy ↦ by
    have h1 : Text x = (T ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) := by simp [Text, hx]
    have h2 : Text y = (T ⟨y, hy⟩ : EuclideanSpace ℝ (Fin n)) := by simp [Text, hy]
    rw [h1, h2]
    simpa only [Subtype.edist_eq] using hLip.edist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  exact isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_lipschitzOn ν q hE_ext hLip_ext

end ErgodicityUnidimensionality

/-! ### 4. Remark 3.3: Constant Local Dimensions and Classical $q = 0$ Specializations -/

section Remark33

/-- **Remark 3.3 (1)** (`main.tex:956-960`): if $\underline{\alpha}_{\mu,\nu}^q(x) =
\overline{\alpha}_{\mu,\nu}^q(x) = \alpha$ for $\nu$-a.e. $x$, then $\nu$ is
$(q, \mu)$-unidimensional, has exact multifractal packing dimension, and all four multifractal
dimensions of $\nu$ equal $\alpha$. -/
theorem dim_eq_of_ae_localMultifractalDim_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsProbabilityMeasure ν] (q : ℝ) (α : EReal)
    (h : ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x = α ∧
      upperLocalMultifractalDim μ ν q x = α) :
    IsMultifractalUnidimensional μ ν q ∧ IsExactMultifractalPackingDim μ ν q ∧
      lowerMultifractalHausdorffDim μ ν q = α ∧ upperMultifractalHausdorffDim μ ν q = α ∧
      lowerMultifractalPackingDim μ ν q = α ∧ upperMultifractalPackingDim μ ν q = α := by
  have h1 : lowerLocalMultifractalDim μ ν q =ᵐ[ν] fun _ ↦ α := h.mono fun _ hx ↦ hx.1
  have h2 : upperLocalMultifractalDim μ ν q =ᵐ[ν] fun _ ↦ α := h.mono fun _ hx ↦ hx.2
  have hloH : lowerMultifractalHausdorffDim μ ν q = α := by
    rw [lowerMultifractalHausdorffDim_eq_essInf, essInf_congr_ae h1, essInf_const']
  have hhiH : upperMultifractalHausdorffDim μ ν q = α := by
    rw [upperMultifractalHausdorffDim_eq_essSup, essSup_congr_ae h1, essSup_const']
  have hloP : lowerMultifractalPackingDim μ ν q = α := by
    rw [lowerMultifractalPackingDim_eq_essInf, essInf_congr_ae h2, essInf_const']
  have hhiP : upperMultifractalPackingDim μ ν q = α := by
    rw [upperMultifractalPackingDim_eq_essSup, essSup_congr_ae h2, essSup_const']
  rw [isMultifractalUnidimensional_iff, isExactMultifractalPackingDim_iff]
  exact ⟨hhiH.trans hloH.symm, hhiP.trans hloP.symm, hloH, hhiH, hloP, hhiP⟩

private lemma ereal_le_of_forall_coe_gt {a : EReal} {b : ℝ≥0∞}
    (h : ∀ t : ℝ, (b : EReal) < (t : EReal) → a ≤ (t : EReal)) : a ≤ (b : EReal) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact hta.not_ge (h t hbt)

private lemma coe_ennreal_lt_coe_iff {x : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    (x : EReal) < (t : EReal) ↔ x < ENNReal.ofReal t := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left ht]

private lemma coe_lt_coe_ennreal_iff {x : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    (t : EReal) < (x : EReal) ↔ ENNReal.ofReal t < x := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left ht]

private lemma coe_ennreal_liminf {ι : Type*} {l : Filter ι} (f : ι → ℝ≥0∞) :
    Filter.liminf (fun i ↦ (f i : EReal)) l = ((Filter.liminf f l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ (ereal_le_of_forall_coe_lt fun t ht ↦ ?_)
  · refine ereal_le_of_forall_coe_gt fun t ht ↦ Filter.liminf_le_of_frequently_le' ?_
    have ht0 : 0 ≤ t := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans_lt ht).le
    exact (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      ((coe_ennreal_lt_coe_iff ht0).mp ht)).mono fun _ hi ↦ ((coe_ennreal_lt_coe_iff ht0).mpr hi).le
  · rcases lt_or_ge t 0 with ht0 | ht0
    · exact (EReal.coe_lt_coe_iff.mpr ht0).le.trans (Filter.le_liminf_of_le (h :=
        Filter.Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _))
    · exact Filter.le_liminf_of_le (h := (Filter.eventually_lt_of_lt_liminf
        ((coe_lt_coe_ennreal_iff ht0).mp ht)).mono fun _ hi ↦
          ((coe_lt_coe_ennreal_iff ht0).mpr hi).le)

private lemma coe_ennreal_limsup {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ (f i : EReal)) l = ((Filter.limsup f l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ (ereal_le_of_forall_coe_lt fun t ht ↦ ?_)
  · refine ereal_le_of_forall_coe_gt fun t ht ↦ Filter.limsup_le_of_le (h := ?_)
    have ht0 : 0 ≤ t := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans_lt ht).le
    exact (Filter.eventually_lt_of_limsup_lt ((coe_ennreal_lt_coe_iff ht0).mp ht)).mono
      fun _ hi ↦ ((coe_ennreal_lt_coe_iff ht0).mpr hi).le
  · rcases lt_or_ge t 0 with ht0 | ht0
    · exact (EReal.coe_lt_coe_iff.mpr ht0).le.trans (Filter.le_limsup_of_frequently_le
        (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _).frequently)
    · exact Filter.le_limsup_of_frequently_le' ((Filter.frequently_lt_of_lt_limsup
        (by isBoundedDefault) ((coe_lt_coe_ennreal_iff ht0).mp ht)).mono fun _ hi ↦
          ((coe_lt_coe_ennreal_iff ht0).mpr hi).le)

private lemma eventually_localMultifractalRatio_zero_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure ν] (x : X) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν 0 x r =
      ((if ν (Metric.closedBall x r) = 0 then (⊤ : ℝ≥0∞)
        else if ν (Metric.closedBall x r) = ⊤ then 0
        else ENNReal.ofReal (Real.log (ν.real (Metric.closedBall x r)) / Real.log r) : ℝ≥0∞) :
          EReal) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  by_cases h0 : ν (Metric.closedBall x r) = 0
  · simp [localMultifractalRatio_of_measure_nu_eq_zero μ 0 h0, h0]
  · have htop : ν (Metric.closedBall x r) ≠ ⊤ := measure_ne_top ν _
    have hle1 : ν.real (Metric.closedBall x r) ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hdiv : 0 ≤ Real.log (ν.real (Metric.closedBall x r)) / Real.log r :=
      div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg hle1) (Real.log_neg hr.1 hr.2).le
    rw [localMultifractalRatio_zero_of_pos_ne_top μ (pos_iff_ne_zero.mpr h0) htop]
    simp [h0, htop, EReal.coe_ennreal_ofReal, max_eq_left hdiv]

/-- At $q = 0$, the lower local multifractal dimension agrees with `lowerPointwiseDim`. -/
theorem lowerLocalMultifractalDim_zero_eq_lowerPointwiseDim {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure ν] (x : X) :
    lowerLocalMultifractalDim μ ν 0 x = (lowerPointwiseDim ν x : EReal) := by
  rw [lowerLocalMultifractalDim_def, lowerPointwiseDim_eq_closedBall,
    Filter.liminf_congr (eventually_localMultifractalRatio_zero_eq μ ν x), coe_ennreal_liminf]

/-- At $q = 0$, the upper local multifractal dimension agrees with `upperPointwiseDim`. -/
theorem upperLocalMultifractalDim_zero_eq_upperPointwiseDim {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure ν] (x : X) :
    upperLocalMultifractalDim μ ν 0 x = (upperPointwiseDim ν x : EReal) := by
  rw [upperLocalMultifractalDim_def, upperPointwiseDim_eq_closedBall,
    Filter.limsup_congr (eventually_localMultifractalRatio_zero_eq μ ν x), coe_ennreal_limsup]

section QZeroMeasureDims

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At $q = 0$, $\underline{\dim}_\mu^0(\nu) = \inf\{\dim_{\mathrm{H}}(E) : \nu(E) > 0\}$. -/
theorem lowerMultifractalHausdorffDim_zero_eq (μ ν : Measure X) :
    lowerMultifractalHausdorffDim μ ν 0 =
      ⨅ (E : Set X) (_ : 0 < ν E), (dimH E : EReal) := by
  rw [lowerMultifractalHausdorffDim_def]
  exact iInf_congr fun E ↦ iInf_congr fun hE ↦ multifractalHausdorffDim_zero_eq_dimH μ
    (Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hE)

/-- At $q = 0$, $\overline{\dim}_\mu^0(\nu) = \inf\{\dim_{\mathrm{H}}(E) : \nu(E) = 1\}$. -/
theorem upperMultifractalHausdorffDim_zero_eq (μ ν : Measure X) :
    upperMultifractalHausdorffDim μ ν 0 =
      ⨅ (E : Set X) (_ : ν E = 1), (dimH E : EReal) := by
  rw [upperMultifractalHausdorffDim_def]
  exact iInf_congr fun E ↦ iInf_congr fun hE ↦ multifractalHausdorffDim_zero_eq_dimH μ
    (Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hE)

/-- At $q = 0$, $\underline{\mathrm{Dim}}_\mu^0(\nu) =
\inf\{\dim_{\mathrm{P}}(E) : \nu(E) > 0\}$. -/
theorem lowerMultifractalPackingDim_zero_eq (μ ν : Measure X) :
    lowerMultifractalPackingDim μ ν 0 =
      ⨅ (E : Set X) (_ : 0 < ν E), (Metric.packingDim E : EReal) := by
  rw [lowerMultifractalPackingDim_def]
  exact iInf_congr fun E ↦ iInf_congr fun hE ↦ multifractalPackingDim_zero_eq_packingDim μ
    (Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hE)

/-- At $q = 0$, $\overline{\mathrm{Dim}}_\mu^0(\nu) =
\inf\{\dim_{\mathrm{P}}(E) : \nu(E) = 1\}$. -/
theorem upperMultifractalPackingDim_zero_eq (μ ν : Measure X) :
    upperMultifractalPackingDim μ ν 0 =
      ⨅ (E : Set X) (_ : ν E = 1), (Metric.packingDim E : EReal) := by
  rw [upperMultifractalPackingDim_def]
  exact iInf_congr fun E ↦ iInf_congr fun hE ↦ multifractalPackingDim_zero_eq_packingDim μ
    (Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hE)

/-- For $t \ge 0$, $\nu \ll \mathcal{H}_\mu^{0,t}$ if and only if $\nu \ll \mathcal{H}^t$. -/
theorem absolutelyContinuous_multifractalHausdorffMeasure_zero_iff (μ ν : Measure X) {t : ℝ}
    (ht : 0 ≤ t) : ν ≪ multifractalHausdorffMeasure μ 0 t ↔ ν ≪ μH[t] := by
  have hne0 : ENNReal.ofReal (2 ^ (-t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two (-t))).ne'
  have hnull : ∀ A : Set X, multifractalHausdorffMeasure μ 0 t A = 0 ↔ μH[t] A = 0 := fun A ↦
    ⟨fun h ↦ le_antisymm ((hausdorffMeasure_le_multifractalHausdorffMeasure_zero μ ht A).trans_eq h)
        zero_le,
      fun h ↦ (mul_eq_zero.mp (le_antisymm
        ((mul_multifractalHausdorffMeasure_zero_le_hausdorffMeasure μ ht A).trans_eq h)
        zero_le)).resolve_left hne0⟩
  exact ⟨fun hac A hA ↦ hac ((hnull A).mpr hA), fun hac A hA ↦ hac ((hnull A).mp hA)⟩

/-- For $t \ge 0$, $\nu \perp \mathcal{H}_\mu^{0,t}$ if and only if $\nu \perp \mathcal{H}^t$. -/
theorem mutuallySingular_multifractalHausdorffMeasure_zero_iff (μ ν : Measure X) {t : ℝ}
    (ht : 0 ≤ t) : ν ⟂ₘ multifractalHausdorffMeasure μ 0 t ↔ ν ⟂ₘ μH[t] := by
  have hne0 : ENNReal.ofReal (2 ^ (-t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two (-t))).ne'
  exact ⟨fun ⟨A, hAm, hνA, hMAc⟩ ↦ ⟨A, hAm, hνA, le_antisymm
      ((hausdorffMeasure_le_multifractalHausdorffMeasure_zero μ ht Aᶜ).trans_eq hMAc) zero_le⟩,
    fun ⟨A, hAm, hνA, hHAc⟩ ↦ ⟨A, hAm, hνA, (mul_eq_zero.mp (le_antisymm
      ((mul_multifractalHausdorffMeasure_zero_le_hausdorffMeasure μ ht Aᶜ).trans_eq hHAc)
      zero_le)).resolve_left hne0⟩⟩

/-- For every $t \in \mathbb{R}$, $\nu \ll \mathcal{P}_\mu^{0,t}$ iff
$\nu \ll \mathcal{P}^t$. -/
theorem absolutelyContinuous_multifractalPackingMeasure_zero_iff (μ ν : Measure X) (t : ℝ) :
    ν ≪ multifractalPackingMeasure μ 0 t ↔ ν ≪ packingMeasure t := by
  have heq : multifractalPackingMeasure μ 0 t = packingMeasure t := by
    ext A _; exact multifractalPackingMeasure_zero_eq μ t A
  rw [heq]

/-- For every $t \in \mathbb{R}$, $\nu \perp \mathcal{P}_\mu^{0,t}$ iff
$\nu \perp \mathcal{P}^t$. -/
theorem mutuallySingular_multifractalPackingMeasure_zero_iff (μ ν : Measure X) (t : ℝ) :
    ν ⟂ₘ multifractalPackingMeasure μ 0 t ↔ ν ⟂ₘ packingMeasure t := by
  have heq : multifractalPackingMeasure μ 0 t = packingMeasure t := by
    ext A _; exact multifractalPackingMeasure_zero_eq μ t A
  rw [heq]

variable [ProperSpace X] [HasBesicovitchCovering X]

/-- **Remark 3.3 (2)** (`main.tex:960-963`, Fan / Heurteaux $q = 0$ specialization):
$\underline{\dim}(\nu) = \mathrm{ess\,inf}_\nu \underline{d}_\nu$. -/
theorem lowerHausdorffDim_eq_essInf_lowerPointwiseDim (ν : Measure X) [IsProbabilityMeasure ν] :
    (⨅ (E : Set X) (_ : 0 < ν E), (dimH E : EReal)) =
      essInf (fun x ↦ (lowerPointwiseDim ν x : EReal)) ν := by
  rw [← lowerMultifractalHausdorffDim_zero_eq ν ν, lowerMultifractalHausdorffDim_eq_essInf]
  congr 1; funext x; exact lowerLocalMultifractalDim_zero_eq_lowerPointwiseDim ν ν x

/-- **Remark 3.3 (2)** (`main.tex:960-963`, Fan / Heurteaux $q = 0$ specialization):
$\overline{\dim}(\nu) = \mathrm{ess\,sup}_\nu \underline{d}_\nu$. -/
theorem upperHausdorffDim_eq_essSup_lowerPointwiseDim (ν : Measure X) [IsProbabilityMeasure ν] :
    (⨅ (E : Set X) (_ : ν E = 1), (dimH E : EReal)) =
      essSup (fun x ↦ (lowerPointwiseDim ν x : EReal)) ν := by
  rw [← upperMultifractalHausdorffDim_zero_eq ν ν, upperMultifractalHausdorffDim_eq_essSup]
  congr 1; funext x; exact lowerLocalMultifractalDim_zero_eq_lowerPointwiseDim ν ν x

/-- **Remark 3.3 (2)** (`main.tex:960-963`, Tamashiro / Heurteaux $q = 0$ specialization):
$\underline{\mathrm{Dim}}(\nu) = \mathrm{ess\,inf}_\nu \overline{d}_\nu$. -/
theorem lowerPackingDim_eq_essInf_upperPointwiseDim (ν : Measure X) [IsProbabilityMeasure ν] :
    (⨅ (E : Set X) (_ : 0 < ν E), (Metric.packingDim E : EReal)) =
      essInf (fun x ↦ (upperPointwiseDim ν x : EReal)) ν := by
  rw [← lowerMultifractalPackingDim_zero_eq ν ν, lowerMultifractalPackingDim_eq_essInf]
  congr 1; funext x; exact upperLocalMultifractalDim_zero_eq_upperPointwiseDim ν ν x

/-- **Remark 3.3 (2)** (`main.tex:960-963`, Tamashiro / Heurteaux $q = 0$ specialization):
$\overline{\mathrm{Dim}}(\nu) = \mathrm{ess\,sup}_\nu \overline{d}_\nu$. -/
theorem upperPackingDim_eq_essSup_upperPointwiseDim (ν : Measure X) [IsProbabilityMeasure ν] :
    (⨅ (E : Set X) (_ : ν E = 1), (Metric.packingDim E : EReal)) =
      essSup (fun x ↦ (upperPointwiseDim ν x : EReal)) ν := by
  rw [← upperMultifractalPackingDim_zero_eq ν ν, upperMultifractalPackingDim_eq_essSup]
  congr 1; funext x; exact upperLocalMultifractalDim_zero_eq_upperPointwiseDim ν ν x

end QZeroMeasureDims

end Remark33

end Papers.arxiv_1806_04636

end
