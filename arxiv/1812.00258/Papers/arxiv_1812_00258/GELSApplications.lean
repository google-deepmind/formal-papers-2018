module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenge Guo, Gavin Lynch, Joseph P. Romano,
   "A New Approach for Large Scale Multiple Testing with Application to FDR Control for
   Graphically Structured Hypotheses", arXiv:1812.00258 (v1), https://arxiv.org/abs/1812.00258.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00258.BaseProcedures
public import Papers.arxiv_1812_00258.GELSControl

import Mathlib.Data.Nat.Choose.Basic

/-!
# Applications of the GELS Framework: Adaptive, Weighted, and Oracle BH

Formalization of Examples 3.2 and 3.3 of Wenge Guo, Gavin Lynch, and Joseph P. Romano,
*"A New Approach for Large Scale Multiple Testing with Application to FDR Control for Graphically
Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **Example 3.2 (`\label{EXMP_ADAPT_FDR}`, Adaptive GELS and Storey's Adaptive BH)**:
   `adaptiveBHCount`, `adaptiveBHRejectionSet`, step-up equivalence with GELS using
   `adaptiveBonferroniRejectionSet` (`gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH`),
   Conditions C1 and C2 for the leave-one-out adaptive indicator (`adaptiveBonferroni_c1`,
   `adaptiveBonferroni_c2`), and unconditional FDR control under independence (`adaptiveBH_fdr_le`,
   `gels_adaptiveBonferroni_fdr_le`) under standard Lean axioms.
2. **Example 3.3 (`\label{EXMP_WEIGHTED_FDR}`, Weighted BH and Oracle BH)**:
   `weightedBHCount`, `weightedBHRejectionSet`, `oracleBHCount`, `oracleBHRejectionSet`, their
   GELS reductions (`gelsRejectionSet_weightedBonferroni_eq_weightedBH`,
   `gelsRejectionSet_oracleBonferroni_eq_oracleBH`), and FDR control under PRDS
   (`weightedBH_gels_fdr_le_of_isPRDS`, `weightedBH_fdr_le_of_isPRDS`,
   `weightedBH_fdr_le_of_isPRDS_of_sum_eq_one`, `oracleBH_fdr_le_of_isPRDS`).
3. **Joint non-vacuity witness**: `gelsApplications_nonvacuity_witness` on
   `Statistics.bhUniformWitnessMeasure` (`Fin 2 → ℝ`).

Example 3.4 and Section 9.3 (`k`-FDR) are formalized in
`Papers.arxiv_1812_00258.GeneralizedFDR`.

## Main declarations

- `Papers.arxiv_1812_00258.adaptiveBHCount`, `Papers.arxiv_1812_00258.adaptiveBHRejectionSet`
- `Papers.arxiv_1812_00258.gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH`,
  `Papers.arxiv_1812_00258.adaptiveBH_fdr_le`,
  `Papers.arxiv_1812_00258.gels_adaptiveBonferroni_fdr_le`
- `Papers.arxiv_1812_00258.weightedBHCount`, `Papers.arxiv_1812_00258.weightedBHRejectionSet`,
  `Papers.arxiv_1812_00258.weightedBH_fdr_le_of_isPRDS`
- `Papers.arxiv_1812_00258.oracleBHCount`, `Papers.arxiv_1812_00258.oracleBHRejectionSet`,
  `Papers.arxiv_1812_00258.oracleBH_fdr_le_of_isPRDS`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- Example 3.2 (`\label{EXMP_ADAPT_FDR}`): `adaptiveBHRejectionSet`,
  `gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH`, `adaptiveBonferroni_c1`,
  `adaptiveBonferroni_c2`, `adaptiveBH_fdr_le`, `gels_adaptiveBonferroni_fdr_le`.
  Note: because Condition C3 fails for the leave-one-out adaptive Bonferroni indicator (see
  `GELSCounterexamples.lean` and `README.md#formalization-notes`), `adaptiveBH_fdr_le` and
  `gels_adaptiveBonferroni_fdr_le` are proved directly under independence and marginal
  super-uniformity via leave-one-out conditioning and `integral_inv_storeyLeaveOneOutNullCount_le`.
- Example 3.3 (`\label{EXMP_WEIGHTED_FDR}`): `weightedBHRejectionSet`, `oracleBHRejectionSet`,
  `gelsRejectionSet_weightedBonferroni_eq_weightedBH`, `weightedBH_gels_fdr_le_of_isPRDS`,
  `weightedBH_fdr_le_of_isPRDS`, `gelsRejectionSet_oracleBonferroni_eq_oracleBH`,
  `oracleBH_fdr_le_of_isPRDS`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

section SharedHelpers

private theorem measurable_finset_sup_nat {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (s : Finset κ) (f : κ → 𝒳 → ℕ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable fun x ↦ s.sup (f · x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have h_eq : (fun x ↦ (insert a s).sup (f · x)) =
        fun x ↦ if f a x ≤ s.sup (f · x) then s.sup (f · x) else f a x := by
      ext x; rw [Finset.sup_insert]; change max (f a x) (s.sup (f · x)) = _; split_ifs <;> omega
    rw [h_eq]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact Measurable.ite (measurableSet_le ha hs) hs ha

private theorem measurable_of_finset_domain {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem stepUpCount_congr_Icc {ι : Type*} [Fintype ι] {τ₁ τ₂ : ℕ → ℝ}
    (hτ : ∀ r ∈ Finset.Icc 1 (Fintype.card ι), τ₁ r = τ₂ r) (p : ι → ℝ) :
    Statistics.stepUpCount τ₁ p = Statistics.stepUpCount τ₂ p := by
  classical
  rw [Statistics.stepUpCount_def, Statistics.stepUpCount_def]
  refine Finset.sup_congr rfl fun r hr ↦ ?_
  have hcard : @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ τ₁ r)
        (Classical.decPred _) Finset.univ) =
      @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ τ₂ r)
        (Classical.decPred _) Finset.univ) := by
    congr 1; ext i; rw [hτ r hr]
  simp only [hcard]

private theorem stepUpSet_congr_Icc {ι : Type*} [Fintype ι] {τ₁ τ₂ : ℕ → ℝ}
    (hτ : ∀ r ∈ Finset.Icc 1 (Fintype.card ι), τ₁ r = τ₂ r) (p : ι → ℝ) :
    Statistics.stepUpSet τ₁ p = Statistics.stepUpSet τ₂ p := by
  classical
  have hcnt : Statistics.stepUpCount τ₁ p = Statistics.stepUpCount τ₂ p :=
    stepUpCount_congr_Icc hτ p
  ext i
  rw [Statistics.mem_stepUpSet_iff, Statistics.mem_stepUpSet_iff, hcnt]
  by_cases h0 : Statistics.stepUpCount τ₂ p = 0
  · simp [h0]
  · have hpos : 0 < Statistics.stepUpCount τ₂ p := Nat.pos_of_ne_zero h0
    have hmem : Statistics.stepUpCount τ₂ p ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.mpr ⟨hpos, Statistics.stepUpCount_le_card τ₂ p⟩
    rw [hτ _ hmem]

private theorem monotoneOn_div_one_div_max (m : ℕ) {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    MonotoneOn (fun r : ℕ ↦ α / (1 / max (r : ℝ) c)) (Set.Icc 0 m) := by
  intro _ _ _ _ hr
  simp only [one_div, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_left (max_le_max (Nat.cast_le.mpr hr) le_rfl) hα

private theorem gelsRejectionSet_threshold_eq_stepUpSet {ι : Type*} [Fintype ι]
    {S_base : ℝ → (ι → ℝ) → Finset ι} {t : ℝ → ℝ} (ht_mono : Monotone t)
    {W : ℕ → ℝ} {α : ℝ} (hβ_mono : MonotoneOn (fun r ↦ α / W r) (Set.Icc 0 (Fintype.card ι)))
    {τ : ℕ → ℝ} (hτ_eq : ∀ r ∈ Finset.Icc 1 (Fintype.card ι), t (α / W r) = τ r)
    (p : ι → ℝ) (hS : ∀ β, S_base β p =
      @Finset.filter ι (fun i ↦ p i ≤ t β) (Classical.decPred _) Finset.univ) :
    gelsRejectionSet S_base W α p = Statistics.stepUpSet τ p := by
  classical
  let S' : ℝ → (ι → ℝ) → Finset ι := fun β q ↦
    @Finset.filter ι (fun i ↦ q i ≤ t β) (Classical.decPred _) Finset.univ
  have hgels_eq : gelsRejectionSet S_base W α p = gelsRejectionSet S' W α p := by
    rw [gelsRejectionSet_def, gelsRejectionSet_def]
    have hcnt : (fun β ↦ #(S_base β p)) = fun β ↦ #(S' β p) := funext fun β ↦ by rw [hS β]
    rw [hcnt, hS]
  rw [hgels_eq, gelsRejectionSet_singleStep_eq_stepUpSet ht_mono hβ_mono p]
  exact stepUpSet_congr_Icc hτ_eq p

private theorem ae_trueNull_pvalues_pos {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    ∀ᵐ x ∂μ, ∀ i ∈ Statistics.trueNulls H μ, ¬ (P i x ≤ 0) := by
  have hN_null : μ (⋃ i ∈ Statistics.trueNulls H μ, {x | P i x ≤ 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq ?_) bot_le
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hr0 : μ.real {x | P i x ≤ 0} = 0 := le_antisymm
      ((hP_unif i hi).measureReal_le_of_nonneg le_rfl) MeasureTheory.measureReal_nonneg
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at hr0
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx i hi hle
  exact hx (Set.mem_biUnion hi hle)

end SharedHelpers

/-! ### Example 3.2: Adaptive GELS and Storey's Adaptive BH -/

section AdaptiveBH

variable {ι 𝒳 : Type*}

/-- Rejection count of Storey's adaptive Benjamini--Hochberg procedure with tuning parameter
`γ` at level `α`. -/
noncomputable def adaptiveBHCount [Fintype ι] (γ α : ℝ) (p : ι → ℝ) : ℕ :=
  Statistics.stepUpCount (fun r ↦ (r : ℝ) * α / storeyNullCount γ p) p

/-- Definitional unfolding of `adaptiveBHCount`. -/
theorem adaptiveBHCount_def [Fintype ι] (γ α : ℝ) (p : ι → ℝ) :
    adaptiveBHCount γ α p =
      Statistics.stepUpCount (fun r ↦ (r : ℝ) * α / storeyNullCount γ p) p := by rfl

/-- Rejection set of Storey's adaptive Benjamini--Hochberg procedure with tuning parameter
`γ` at level `α`. -/
noncomputable def adaptiveBHRejectionSet [Fintype ι] (γ α : ℝ) (p : ι → ℝ) : Finset ι :=
  Statistics.stepUpSet (fun r ↦ (r : ℝ) * α / storeyNullCount γ p) p

/-- Definitional unfolding of `adaptiveBHRejectionSet`. -/
theorem adaptiveBHRejectionSet_def [Fintype ι] (γ α : ℝ) (p : ι → ℝ) :
    adaptiveBHRejectionSet γ α p =
      Statistics.stepUpSet (fun r ↦ (r : ℝ) * α / storeyNullCount γ p) p := by rfl

/-- Self-consistency of `adaptiveBHRejectionSet`: for `γ < 1` and `0 ≤ α`, its cardinality
equals `adaptiveBHCount γ α p`. -/
theorem card_adaptiveBHRejectionSet [Fintype ι] {γ α : ℝ} (hγ : γ < 1) (hα : 0 ≤ α)
    (p : ι → ℝ) : #(adaptiveBHRejectionSet γ α p) = adaptiveBHCount γ α p := by
  rw [adaptiveBHRejectionSet_def, adaptiveBHCount_def]
  refine Statistics.card_stepUpSet (fun _ _ _ _ hab ↦ ?_) p
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hα)
    (storeyNullCount_nonneg hγ p)

/-- Membership characterization for `adaptiveBHRejectionSet`. -/
@[simp, grind =]
theorem mem_adaptiveBHRejectionSet_iff [Fintype ι] (γ α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ adaptiveBHRejectionSet γ α p ↔
      0 < adaptiveBHCount γ α p ∧ p i ≤ (adaptiveBHCount γ α p : ℝ) * α / storeyNullCount γ p := by
  rw [adaptiveBHRejectionSet_def, adaptiveBHCount_def, Statistics.mem_stepUpSet_iff]

/-- Measurability of `adaptiveBHCount`. -/
theorem measurable_adaptiveBHCount [Fintype ι] [MeasurableSpace 𝒳] (γ α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ adaptiveBHCount γ α (fun i ↦ P i x) := by
  classical
  have hm_est := measurable_storeyNullCount γ hP
  have h_eq : (fun x ↦ adaptiveBHCount γ α (fun i ↦ P i x)) =
      fun x ↦ (Finset.Icc 1 (Fintype.card ι)).sup fun r ↦
        if r ≤ ∑ i : ι, (if P i x ≤ (r : ℝ) * α / storeyNullCount γ (fun j ↦ P j x)
          then (1 : ℕ) else 0)
        then r else 0 := by
    ext x
    rw [adaptiveBHCount_def, Statistics.stepUpCount_def]
    refine Finset.sup_congr rfl fun r _ ↦ ?_
    have hcard : @Finset.card ι (@Finset.filter ι
        (fun i ↦ P i x ≤ (r : ℝ) * α / storeyNullCount γ (fun j ↦ P j x))
        (Classical.decPred _) Finset.univ) =
        ∑ i : ι, if P i x ≤ (r : ℝ) * α / storeyNullCount γ (fun j ↦ P j x)
          then (1 : ℕ) else 0 := by rw [Finset.card_filter]
    simp only [hcard]
  rw [h_eq]
  refine measurable_finset_sup_nat _ _ fun r _ ↦ ?_
  have hsum : Measurable fun x ↦
      ∑ i : ι, if P i x ≤ (r : ℝ) * α / storeyNullCount γ (fun j ↦ P j x) then (1 : ℕ) else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_le (hP i) (measurable_const.div hm_est)) measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const

/-- Measurability of `adaptiveBHRejectionSet`. -/
theorem measurable_adaptiveBHRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (γ α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ adaptiveBHRejectionSet γ α (fun i ↦ P i x) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have hm_cnt := measurable_adaptiveBHCount γ α hP
  have hm_est := measurable_storeyNullCount γ hP
  have h_eq : {x | i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)} =
      ⋃ r ∈ Finset.Icc 1 (Fintype.card ι),
        ({x | adaptiveBHCount γ α (fun j ↦ P j x) = r} ∩
          {x | P i x ≤ (r : ℝ) * α / storeyNullCount γ (fun j ↦ P j x)}) := by
    ext x
    simp only [mem_adaptiveBHRejectionSet_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨fun ⟨hpos, hle⟩ ↦ ⟨adaptiveBHCount γ α (fun j ↦ P j x), ?_, rfl, hle⟩, ?_⟩
    · exact ⟨hpos, by rw [adaptiveBHCount_def]; exact Statistics.stepUpCount_le_card _ _⟩
    · rintro ⟨r, ⟨hr1, _⟩, hreq, hle⟩; exact ⟨hreq ▸ hr1, hreq ▸ hle⟩
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun r _ ↦
    (measurableSet_eq_fun hm_cnt measurable_const).inter
      (measurableSet_le (hP i) (measurable_const.div hm_est))

/-- Step-up equivalence for adaptive GELS: for `γ < 1` and `0 ≤ α`, the GELS procedure with
adaptive Bonferroni base procedure and `W(r) = 1 / max(r, 1)` coincides with
`adaptiveBHRejectionSet γ α p`. -/
theorem gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH [Fintype ι]
    {γ α : ℝ} (hγ : γ < 1) (hα : 0 ≤ α) (p : ι → ℝ) :
    gelsRejectionSet (adaptiveBonferroniRejectionSet γ) (fun r ↦ 1 / max (r : ℝ) 1) α p =
      adaptiveBHRejectionSet γ α p := by
  rw [adaptiveBHRejectionSet_def]
  refine gelsRejectionSet_threshold_eq_stepUpSet
    (fun _ _ hab ↦ div_le_div_of_nonneg_right hab (storeyNullCount_nonneg hγ p))
    (monotoneOn_div_one_div_max (Fintype.card ι) hα 1) (fun r hr ↦ ?_) p
    (fun β ↦ adaptiveBonferroniRejectionSet_def γ β p)
  have hrmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast (Finset.mem_Icc.mp hr).1)
  simp only [one_div, div_inv_eq_mul, hrmax]; ring

/-- **Condition C1** for the leave-one-out adaptive Bonferroni decomposition:
`V(β) ≤ ∑_{i ∈ trueNulls} I{P_i ≤ β / \widehat{m}_0^{(-i)}}` for `γ < 1` and `0 ≤ β`. -/
theorem adaptiveBonferroni_c1 [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {γ β : ℝ} (hγ : γ < 1) (hβ : 0 ≤ β)
    (P : ι → 𝒳 → ℝ) (x : 𝒳) :
    (Statistics.falseDiscoveries H μ
        (adaptiveBonferroniRejectionSet γ β (fun j ↦ P j x)) : ℝ) ≤
      ∑ i : ι,
        {y | i ∈ Statistics.trueNulls H μ ∧
          P i y ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j y)}.indicator
          (fun _ ↦ (1 : ℝ)) x := by
  rw [Statistics.falseDiscoveries_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_filter, Nat.cast_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans' (Finset.sum_le_sum fun i hi ↦ ?_)
  by_cases hmem : i ∈ adaptiveBonferroniRejectionSet γ β (fun j ↦ P j x)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, Nat.cast_one]
    have hmem' := (mem_adaptiveBonferroniRejectionSet_iff γ β _ i).mp hmem
    have hloo : P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x) :=
      hmem'.trans (div_le_div_of_nonneg_left hβ (storeyLeaveOneOutNullCount_pos hγ i _)
        (storeyLeaveOneOutNullCount_le_storeyNullCount hγ i _))
    exact (Set.indicator_of_mem (show x ∈ {y | i ∈ Statistics.trueNulls H μ ∧
      P i y ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j y)} from ⟨hi, hloo⟩)
      (fun _ ↦ (1 : ℝ))).ge
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hmem, Nat.cast_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- **Condition C2** for the leave-one-out adaptive Bonferroni decomposition: for each `i : ι`,
`E[I{i ∈ trueNulls ∧ P_i ≤ β / \widehat{m}_0^{(-i)}}] ≤ c_i β` with
`c_i = 1 / #(trueNulls H μ)` on `trueNulls H μ` and `0` otherwise (`∑ c_i ≤ 1`). -/
theorem adaptiveBonferroni_c2 [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ β : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) (i : ι) :
    ∫ x, {y | i ∈ Statistics.trueNulls H μ ∧
        P i y ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j y)}.indicator
        (fun _ ↦ (1 : ℝ)) x ∂μ ≤
      (if i ∈ Statistics.trueNulls H μ then 1 / (#(Statistics.trueNulls H μ) : ℝ) else 0) * β := by
  by_cases hi : i ∈ Statistics.trueNulls H μ
  · simp only [hi, true_and, ↓reduceIte, one_div, inv_mul_eq_div]
    exact integral_indicator_le_div_storeyLeaveOneOut H hγ hβ hP_meas hP_indep hP_unif hi
  · simp [hi]

private theorem adaptive_single_null_integral_le [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j))
    {i : ι} (hi : i ∈ Statistics.trueNulls H μ) :
    ∫ x, (if i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
      then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) : ℝ) else 0) ∂μ ≤
      α / (#(Statistics.trueNulls H μ) : ℝ) := by
  classical
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  let qOf : (ι → ℝ) → {j : ι // j ≠ i} → ℝ := fun p j ↦ p j.1
  let extendLoo : ({j : ι // j ≠ i} → ℝ) → ι → ℝ := fun q j ↦
    if h : j = i then 0 else q ⟨j, h⟩
  let looNat : ({j : ι // j ≠ i} → ℝ) → ℕ := fun q ↦
    ∑ j : {j : ι // j ≠ i}, if γ < q j then 1 else 0
  let m₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (1 - γ)
  let m₁ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / (1 - γ)
  let rLooAt : ℝ → ({j : ι // j ≠ i} → ℝ) → ℕ := fun den q ↦
    Statistics.stepUpLeaveOneOutCount (fun r ↦ (r : ℝ) * α / den) (extendLoo q) i
  let r₀ : ({j : ι // j ≠ i} → ℝ) → ℕ := fun q ↦ rLooAt (m₀ (looNat q)) q
  let r₁ : ({j : ι // j ≠ i} → ℝ) → ℕ := fun q ↦ rLooAt (m₁ (looNat q)) q
  let thresh : ℕ × ℕ × ℕ → ℝ := fun v ↦
    if (v.2.2 : ℝ) * α / m₁ v.1 ≤ γ
    then (v.2.1 : ℝ) * α / m₀ v.1
    else (v.2.2 : ℝ) * α / m₁ v.1
  let denom : ℕ × ℕ × ℕ → ℝ := fun v ↦
    if (v.2.2 : ℝ) * α / m₁ v.1 ≤ γ then (v.2.1 : ℝ) else (v.2.2 : ℝ)
  let Z : 𝒳 → ℕ × ℕ × ℕ := fun x ↦
    let q := qOf (fun j ↦ P j x)
    (looNat q, r₀ q, r₁ q)
  have hm₀_pos (n : ℕ) : 0 < m₀ n := by dsimp [m₀]; positivity
  have hm₁_pos (n : ℕ) : 0 < m₁ n := by dsimp [m₁]; positivity
  have hm₀_le_m₁ (n : ℕ) : m₀ n ≤ m₁ n := by
    dsimp [m₀, m₁]; exact div_le_div_of_nonneg_right (by linarith) h1γ_pos.le
  have hlooNat_le (q : {j : ι // j ≠ i} → ℝ) : looNat q ≤ Fintype.card ι := by
    have h1 : looNat q ≤ ∑ _ : {j : ι // j ≠ i}, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ by by_cases h : γ < q j <;> simp [h]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1.trans (Fintype.card_subtype_le fun j : ι ↦ j ≠ i)
  have hr₀_bounds (q : {j : ι // j ≠ i} → ℝ) : 1 ≤ r₀ q ∧ r₀ q ≤ Fintype.card ι :=
    ⟨Statistics.one_le_stepUpLeaveOneOutCount _ _ i,
     Statistics.stepUpLeaveOneOutCount_le_card _ _ i⟩
  have hr₁_bounds (q : {j : ι // j ≠ i} → ℝ) : 1 ≤ r₁ q ∧ r₁ q ≤ Fintype.card ι :=
    ⟨Statistics.one_le_stepUpLeaveOneOutCount _ _ i,
     Statistics.stepUpLeaveOneOutCount_le_card _ _ i⟩
  have hr₁_le_r₀ (q : {j : ι // j ≠ i} → ℝ) : r₁ q ≤ r₀ q := by
    have hle := Statistics.stepUpLeaveOneOutCount_le_one_add_card_filter
      (fun r ↦ (r : ℝ) * α / m₁ (looNat q)) (extendLoo q) i
    refine Statistics.le_stepUpLeaveOneOutCount_of_le _ _ i (hr₁_bounds q).1 (hr₁_bounds q).2 ?_
    refine hle.trans (Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1)
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, hj.2.trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hα)
      (hm₀_pos _) (hm₀_le_m₁ _))⟩
  have hcast_sum (p : ι → ℝ) :
      ((looNat (qOf p) : ℕ) : ℝ) = ∑ j ∈ Finset.univ.erase i, if γ < p j then (1 : ℝ) else 0 := by
    dsimp [looNat, qOf]; rw [Nat.cast_sum]
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ by split_ifs <;> simp
  have hstorey_le (p : ι → ℝ) (hp : p i ≤ γ) :
      storeyNullCount γ p = m₀ (looNat (qOf p)) := by
    rw [storeyNullCount_def,
      ← Finset.add_sum_erase Finset.univ (fun j : ι ↦ if γ < p j then (1 : ℝ) else 0)
        (Finset.mem_univ i),
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hp), zero_add, ← hcast_sum]
  have hstorey_gt (p : ι → ℝ) (hp : γ < p i) :
      storeyNullCount γ p = m₁ (looNat (qOf p)) := by
    rw [storeyNullCount_def,
      ← Finset.add_sum_erase Finset.univ (fun j : ι ↦ if γ < p j then (1 : ℝ) else 0)
        (Finset.mem_univ i),
      ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot, ← hcast_sum]
    dsimp [m₁]; ring
  have hloo_eq (p : ι → ℝ) : storeyLeaveOneOutNullCount γ i p = m₀ (looNat (qOf p)) := by
    rw [storeyLeaveOneOutNullCount_def, ← hcast_sum]
  have hstep_mem_eq {p : ι → ℝ} {den : ℝ} (hden : 0 < den)
      (hst : storeyNullCount γ p = den)
      (hmem : i ∈ adaptiveBHRejectionSet γ α p) :
      p i ≤ (rLooAt den (qOf p) : ℝ) * α / den ∧
        #(adaptiveBHRejectionSet γ α p) = rLooAt den (qOf p) := by
    let τ : ℕ → ℝ := fun r ↦ (r : ℝ) * α / den
    have hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)) := fun _ _ _ _ hab ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hα) hden.le
    have hset : adaptiveBHRejectionSet γ α p = Statistics.stepUpSet τ p := by
      rw [adaptiveBHRejectionSet_def, hst]
    have hr_congr : Statistics.stepUpLeaveOneOutCount τ p i = rLooAt den (qOf p) :=
      Statistics.stepUpLeaveOneOutCount_congr τ fun j hji ↦ by simp [extendLoo, qOf, hji]
    rw [hset] at hmem ⊢
    set k := #(Statistics.stepUpSet τ p)
    have hiff := (Statistics.mem_stepUpSet_and_card_eq_iff hτ p
      (Finset.card_pos.mpr ⟨i, hmem⟩) (Finset.card_le_univ _)).mp ⟨hmem, rfl⟩
    rw [hr_congr] at hiff
    exact ⟨hiff.2 ▸ hiff.1, hiff.2.symm⟩
  have hpt_le (x : 𝒳) :
      (if i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
        then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) : ℝ) else 0) ≤
      (if P i x ≤ thresh (Z x) then (1 : ℝ) / denom (Z x) else 0) := by
    let p : ι → ℝ := fun j ↦ P j x
    let q := qOf p
    change (if i ∈ adaptiveBHRejectionSet γ α p
        then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α p) : ℝ) else 0) ≤
      (if p i ≤ thresh (looNat q, r₀ q, r₁ q)
        then (1 : ℝ) / denom (looNat q, r₀ q, r₁ q) else 0)
    by_cases hmem : i ∈ adaptiveBHRejectionSet γ α p
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn]
      by_cases hbranch : (r₁ q : ℝ) * α / m₁ (looNat q) ≤ γ
      · have hthresh : thresh (looNat q, r₀ q, r₁ q) = (r₀ q : ℝ) * α / m₀ (looNat q) :=
          ite_eq_left_iff.mpr fun hn ↦ absurd hbranch hn
        have hdenom : denom (looNat q, r₀ q, r₁ q) = (r₀ q : ℝ) :=
          ite_eq_left_iff.mpr fun hn ↦ absurd hbranch hn
        have hpi_le : p i ≤ γ := by
          by_contra hpi_gt
          push Not at hpi_gt
          have hpair := hstep_mem_eq (hm₁_pos (looNat q)) (hstorey_gt p hpi_gt) hmem
          linarith [hpair.1]
        have hpair := hstep_mem_eq (hm₀_pos (looNat q)) (hstorey_le p hpi_le) hmem
        rw [hthresh, hdenom, ite_eq_left_iff.mpr fun hn ↦ absurd hpair.1 hn, hpair.2]
      · have hthresh : thresh (looNat q, r₀ q, r₁ q) = (r₁ q : ℝ) * α / m₁ (looNat q) :=
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hbranch
        have hdenom : denom (looNat q, r₀ q, r₁ q) = (r₁ q : ℝ) :=
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hbranch
        rw [hthresh, hdenom]
        by_cases hpi_le : p i ≤ γ
        · have hpi_t1 : p i ≤ (r₁ q : ℝ) * α / m₁ (looNat q) := hpi_le.trans (le_of_not_ge hbranch)
          have hpair := hstep_mem_eq (hm₀_pos (looNat q)) (hstorey_le p hpi_le) hmem
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpi_t1 hn, hpair.2]
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hr₁_bounds q).1)
            (Nat.cast_le.mpr (hr₁_le_r₀ q))
        · push Not at hpi_le
          have hpair := hstep_mem_eq (hm₁_pos (looNat q)) (hstorey_gt p hpi_le) hmem
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpair.1 hn, hpair.2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hmem]
      split_ifs <;> positivity
  have hm_rLooAt (den : ℝ) : Measurable (rLooAt den) := by
    have h_eq : rLooAt den = fun q ↦ (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
        if k ≤ 1 + ∑ j ∈ Finset.univ.erase i,
          (if extendLoo q j ≤ (k : ℝ) * α / den then (1 : ℕ) else 0)
        then k else 0 := by
      ext q
      simp only [rLooAt, Statistics.stepUpLeaveOneOutCount_def]
      refine Finset.sup_congr rfl fun k _ ↦ ?_
      rw [← Finset.card_filter]
    rw [h_eq]
    refine measurable_finset_sup_nat _ _ fun k _ ↦ ?_
    have hsum : Measurable fun q ↦ ∑ j ∈ Finset.univ.erase i,
        (if extendLoo q j ≤ (k : ℝ) * α / den then (1 : ℕ) else 0) :=
      Finset.measurable_fun_sum _ fun j _ ↦ by
        by_cases hji : j = i
        · simp [extendLoo, hji, measurable_const]
        · have hm_ext : Measurable fun q : {j : ι // j ≠ i} → ℝ ↦ extendLoo q j := by
            simpa [extendLoo, hji] using measurable_pi_apply (⟨j, hji⟩ : {j : ι // j ≠ i})
          exact Measurable.ite (measurableSet_le hm_ext measurable_const)
            measurable_const measurable_const
    exact Measurable.ite (measurableSet_le measurable_const (measurable_const.add hsum))
      measurable_const measurable_const
  have hm_looNat : Measurable looNat := Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const
  have hm_compose (f : ℕ → ℝ) : Measurable fun q ↦ rLooAt (f (looNat q)) q := by
    intro s _
    have h_pre : (fun q ↦ rLooAt (f (looNat q)) q) ⁻¹' s =
        ⋃ n : ℕ, ({q | looNat q = n} ∩ (rLooAt (f n)) ⁻¹' s) := by ext q; simp
    rw [h_pre]
    exact MeasurableSet.iUnion fun n ↦
      (measurableSet_eq_fun hm_looNat measurable_const).inter
        (hm_rLooAt (f n) (MeasurableSet.of_discrete))
  have hm_Z_fun : Measurable fun q : {j : ι // j ≠ i} → ℝ ↦ (looNat q, r₀ q, r₁ q) :=
    hm_looNat.prodMk ((hm_compose m₀).prodMk (hm_compose m₁))
  have hm_Z : Measurable Z := hm_Z_fun.comp (Measurable.of_eval fun j ↦ hP_meas j.1)
  have hind_Pq : IndepFun (P i) (fun x ↦ qOf (fun j ↦ P j x)) μ := by
    have hind := hP_indep.indepFun_set {i} {j | j ≠ i}
      (Set.disjoint_singleton_left.mpr fun h ↦ h rfl) hP_meas
    exact hind.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
      (Measurable.of_eval fun (j : {j : ι // j ≠ i}) ↦
        measurable_pi_apply (⟨j.1, j.2⟩ : ↥({j : ι | j ≠ i})))
  have hind_PZ : IndepFun (P i) Z μ := hind_Pq.comp measurable_id hm_Z_fun
  let S_vals : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (Fintype.card ι + 1)) ×ˢ
      (Finset.Icc 1 (Fintype.card ι)) ×ˢ (Finset.Icc 1 (Fintype.card ι))
  have hZ_mem (x : 𝒳) : Z x ∈ S_vals :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlooNat_le _)),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hr₀_bounds _), Finset.mem_Icc.mpr (hr₁_bounds _)⟩⟩
  have h_sum_rhs : (fun x ↦ if P i x ≤ thresh (Z x) then (1 : ℝ) / denom (Z x) else 0) =
      fun x ↦ ∑ v ∈ S_vals,
        ({y | P i y ≤ thresh v} ∩ {y | Z y = v}).indicator (fun _ ↦ (1 : ℝ) / denom v) x := by
    ext x
    rw [eq_comm, Finset.sum_eq_single (Z x)]
    · by_cases hle : P i x ≤ thresh (Z x)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn,
          Set.indicator_of_mem (show x ∈ {y | P i y ≤ thresh (Z x)} ∩ {y | Z y = Z x}
            from ⟨hle, rfl⟩)]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hle,
          Set.indicator_of_notMem (show x ∉ {y | P i y ≤ thresh (Z x)} ∩ {y | Z y = Z x}
            from fun h ↦ hle h.1)]
    · intro v _ hv; simp [Set.indicator, hv.symm]
    · intro hnot; exact absurd (hZ_mem x) hnot
  have hint_lhs : Integrable (fun x ↦ if i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
      then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) : ℝ) else 0) μ := by
    have hm : Measurable fun x ↦ if i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
        then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) : ℝ) else 0 :=
      (measurable_of_finset_domain fun T : Finset ι ↦
        if i ∈ T then (1 : ℝ) / (#T : ℝ) else 0).comp
        (measurable_adaptiveBHRejectionSet γ α hP_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
    by_cases hmem : i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
    · have h1 : (1 : ℝ) ≤ #(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, Real.norm_of_nonneg (by positivity), one_div]
      exact inv_le_one_of_one_le₀ h1
    · simp [hmem]
  have h_piece_meas (v : ℕ × ℕ × ℕ) :
      MeasurableSet ({y | P i y ≤ thresh v} ∩ {y | Z y = v}) :=
    (measurableSet_le (hP_meas i) measurable_const).inter
      (measurableSet_eq_fun hm_Z measurable_const)
  have hint_rhs : Integrable (fun x ↦ if P i x ≤ thresh (Z x)
      then (1 : ℝ) / denom (Z x) else 0) μ := by
    rw [h_sum_rhs]
    exact MeasureTheory.integrable_finsetSum _ fun v _ ↦
      (integrable_const ((1 : ℝ) / denom v)).indicator (h_piece_meas v)
  have h_term_le (v : ℕ × ℕ × ℕ) (hv : v ∈ S_vals) :
      (1 / denom v) * μ.real {y | P i y ≤ thresh v} ≤ α / m₀ v.1 := by
    have hv' := Finset.mem_product.mp (Finset.mem_product.mp hv).2
    have hv1_pos : (0 : ℝ) < v.2.1 := Nat.cast_pos.mpr (Finset.mem_Icc.mp hv'.1).1
    have hv2_pos : (0 : ℝ) < v.2.2 := Nat.cast_pos.mpr (Finset.mem_Icc.mp hv'.2).1
    have hthresh_nonneg : 0 ≤ thresh v := by
      dsimp [thresh]; split_ifs <;> exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα)
        (by first | exact (hm₀_pos v.1).le | exact (hm₁_pos v.1).le)
    have hprob_le := (hP_unif i hi).measureReal_le_of_nonneg hthresh_nonneg
    by_cases hbr : (v.2.2 : ℝ) * α / m₁ v.1 ≤ γ
    · have hden_pos : 0 ≤ 1 / denom v := by simp [denom, hbr, hv1_pos.le]
      refine (mul_le_mul_of_nonneg_left hprob_le hden_pos).trans_eq ?_
      dsimp [denom, thresh]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hbr hn, ite_eq_left_iff.mpr fun hn ↦ absurd hbr hn]
      field_simp [hv1_pos.ne']
    · have hden_pos : 0 ≤ 1 / denom v := by simp [denom, hbr, hv2_pos.le]
      refine (mul_le_mul_of_nonneg_left hprob_le hden_pos).trans ?_
      dsimp [denom, thresh]
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hbr,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hbr]
      have heq : 1 / (v.2.2 : ℝ) * ((v.2.2 : ℝ) * α / m₁ v.1) = α / m₁ v.1 := by
        field_simp [hv2_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left hα (hm₀_pos v.1) (hm₀_le_m₁ v.1)
  have h_sum_inv : ∑ v ∈ S_vals, (m₀ v.1)⁻¹ * μ.real {y | Z y = v} =
      ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ := by
    have h_pt : (fun x ↦ (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹) =
        fun x ↦ ∑ v ∈ S_vals, {y | Z y = v}.indicator (fun _ ↦ (m₀ v.1)⁻¹) x := by
      ext x
      rw [hloo_eq, eq_comm, Finset.sum_eq_single (Z x)]
      · simp [Set.indicator, Z]
      · intro v _ hv; simp [Set.indicator, hv.symm]
      · intro hnot; exact absurd (hZ_mem x) hnot
    rw [h_pt, MeasureTheory.integral_finsetSum _ fun v _ ↦
      (integrable_const (m₀ v.1)⁻¹).indicator (measurableSet_eq_fun hm_Z measurable_const)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [integral_indicator (measurableSet_eq_fun hm_Z measurable_const), setIntegral_const,
        smul_eq_mul, mul_comm]
  calc
    ∫ x, (if i ∈ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
        then (1 : ℝ) / (#(adaptiveBHRejectionSet γ α (fun j ↦ P j x)) : ℝ) else 0) ∂μ
      ≤ ∫ x, (if P i x ≤ thresh (Z x) then (1 : ℝ) / denom (Z x) else 0) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt_le
    _ = ∑ v ∈ S_vals, (1 / denom v) * μ.real ({y | P i y ≤ thresh v} ∩ {y | Z y = v}) := by
          rw [h_sum_rhs, MeasureTheory.integral_finsetSum _ fun v _ ↦
            (integrable_const ((1 : ℝ) / denom v)).indicator (h_piece_meas v)]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [integral_indicator (h_piece_meas v), setIntegral_const, smul_eq_mul, mul_comm]
    _ = ∑ v ∈ S_vals, (1 / denom v) * μ.real {y | P i y ≤ thresh v} * μ.real {y | Z y = v} := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hAB := hind_PZ.measure_inter_preimage_eq_mul (Set.Iic (thresh v)) {v}
            measurableSet_Iic (measurableSet_singleton v)
          change μ ({y | P i y ≤ thresh v} ∩ {y | Z y = v}) =
              μ {y | P i y ≤ thresh v} * μ {y | Z y = v} at hAB
          simp only [Measure.real, hAB, ENNReal.toReal_mul]; ring
    _ ≤ ∑ v ∈ S_vals, (α / m₀ v.1) * μ.real {y | Z y = v} :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_right (h_term_le v hv) MeasureTheory.measureReal_nonneg
    _ = α * ∑ v ∈ S_vals, (m₀ v.1)⁻¹ * μ.real {y | Z y = v} := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ = α * ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ := by rw [h_sum_inv]
    _ ≤ α * (1 / (#(Statistics.trueNulls H μ) : ℝ)) := mul_le_mul_of_nonneg_left
          (integral_inv_storeyLeaveOneOutNullCount_le H hγ hP_meas hP_indep hP_unif hi) hα
    _ = α / (#(Statistics.trueNulls H μ) : ℝ) := by ring

/-- **Storey adaptive BH FDR control** (`\label{EXMP_ADAPT_FDR}`): for `γ ∈ (0, 1)`, `0 ≤ α`,
mutually independent measurable `p`-values that are marginally super-uniform on
`Statistics.trueNulls H μ`, Storey's adaptive Benjamini--Hochberg procedure controls the FDR
at level `α` unconditionally under standard Lean axioms. -/
theorem adaptiveBH_fdr_le [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) :
    Statistics.fdr H μ (fun x ↦ adaptiveBHRejectionSet γ α (fun j ↦ P j x)) ≤ α := by
  classical
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  let S : 𝒳 → Finset ι := fun x ↦ adaptiveBHRejectionSet γ α (fun j ↦ P j x)
  have hS_meas : Measurable S := measurable_adaptiveBHRejectionSet γ α hP_meas
  have h_pt : (fun x ↦ Statistics.fdp H μ (S x)) =
      fun x ↦ ∑ i ∈ Statistics.trueNulls H μ,
        if i ∈ S x then (1 : ℝ) / (#(S x) : ℝ) else 0 := by
    ext x
    rw [Statistics.fdp_def, Statistics.falseDiscoveries_def]
    by_cases hem : S x = ∅
    · simp [hem]
    · have hne : (S x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
      have hmax : max (#(S x) : ℝ) 1 = (#(S x) : ℝ) :=
        max_eq_left (by exact_mod_cast Finset.Nonempty.card_pos hne)
      have hinter : #(S x ∩ Statistics.trueNulls H μ) =
          ∑ i ∈ Statistics.trueNulls H μ, if i ∈ S x then (1 : ℕ) else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      rw [hmax, hinter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
  have hint_term (i : ι) : Integrable
      (fun x ↦ if i ∈ S x then (1 : ℝ) / (#(S x) : ℝ) else 0) μ := by
    have hm : Measurable fun x ↦ if i ∈ S x then (1 : ℝ) / (#(S x) : ℝ) else 0 :=
      (measurable_of_finset_domain fun T : Finset ι ↦
        if i ∈ T then (1 : ℝ) / (#T : ℝ) else 0).comp hS_meas
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
    by_cases hmem : i ∈ S x
    · have h1 : (1 : ℝ) ≤ #(S x) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, Real.norm_of_nonneg (by positivity), one_div]
      exact inv_le_one_of_one_le₀ h1
    · simp [hmem]
  rw [Statistics.fdr_def, h_pt, MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_term i]
  by_cases hm0 : #(Statistics.trueNulls H μ) = 0
  · simp [Finset.card_eq_zero.mp hm0, hα]
  · have hm0_pos : (0 : ℝ) < (#(Statistics.trueNulls H μ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    calc
      ∑ i ∈ Statistics.trueNulls H μ,
          ∫ x, (if i ∈ S x then (1 : ℝ) / (#(S x) : ℝ) else 0) ∂μ
        ≤ ∑ _ ∈ Statistics.trueNulls H μ, α / (#(Statistics.trueNulls H μ) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦
            adaptive_single_null_integral_le H hγ hα hP_meas hP_indep hP_unif hi
      _ = α := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm0_pos.ne']

/-- **Adaptive GELS FDR control** (`\label{EXMP_ADAPT_FDR}`): the GELS procedure based on
`adaptiveBonferroniRejectionSet γ` with `W(r) = 1 / max(r, 1)` controls the FDR at level `α`
under independence and marginal super-uniformity. -/
theorem gels_adaptiveBonferroni_fdr_le [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) :
    Statistics.fdr H μ (fun x ↦ gelsRejectionSet (adaptiveBonferroniRejectionSet γ)
        (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x)) ≤ α := by
  have h_eq : (fun x ↦ gelsRejectionSet (adaptiveBonferroniRejectionSet γ)
        (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x)) =
      fun x ↦ adaptiveBHRejectionSet γ α (fun j ↦ P j x) :=
    funext fun x ↦ gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH hγ.2 hα _
  rw [h_eq]
  exact adaptiveBH_fdr_le H hγ hα hP_meas hP_indep hP_unif

end AdaptiveBH

/-! ### Example 3.3: Weighted BH and Oracle BH -/

section WeightedAndOracleBH

variable {ι 𝒳 : Type*}

/-- Rejection count of the weighted Benjamini--Hochberg procedure with weights `w` at level `α`. -/
noncomputable def weightedBHCount [Fintype ι] (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) : ℕ :=
  Statistics.stepUpCount (Statistics.bhThreshold ι α) (fun i ↦ p i / w i)

/-- Definitional unfolding of `weightedBHCount`. -/
theorem weightedBHCount_def [Fintype ι] (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    weightedBHCount w α p =
      Statistics.stepUpCount (Statistics.bhThreshold ι α) (fun i ↦ p i / w i) := by rfl

/-- Rejection set of the weighted Benjamini--Hochberg procedure with weights `w` at level `α`. -/
noncomputable def weightedBHRejectionSet [Fintype ι] (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    Finset ι :=
  Statistics.stepUpSet (Statistics.bhThreshold ι α) (fun i ↦ p i / w i)

/-- Definitional unfolding of `weightedBHRejectionSet`. -/
theorem weightedBHRejectionSet_def [Fintype ι] (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    weightedBHRejectionSet w α p =
      Statistics.stepUpSet (Statistics.bhThreshold ι α) (fun i ↦ p i / w i) := by rfl

/-- Self-consistency of `weightedBHRejectionSet` for `0 ≤ α`. -/
theorem card_weightedBHRejectionSet [Fintype ι] (w : ι → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) : #(weightedBHRejectionSet w α p) = weightedBHCount w α p :=
  Statistics.card_stepUpSet ((Statistics.monotone_bhThreshold ι hα).monotoneOn _) _

/-- Membership characterization for `weightedBHRejectionSet`. -/
@[simp, grind =]
theorem mem_weightedBHRejectionSet_iff [Fintype ι] (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ weightedBHRejectionSet w α p ↔
      0 < weightedBHCount w α p ∧
        p i / w i ≤ Statistics.bhThreshold ι α (weightedBHCount w α p) := by
  rw [weightedBHRejectionSet_def, weightedBHCount_def, Statistics.mem_stepUpSet_iff]

/-- Measurability of `weightedBHRejectionSet`. -/
theorem measurable_weightedBHRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (w : ι → ℝ)
    (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ weightedBHRejectionSet w α (fun i ↦ P i x) :=
  Statistics.measurable_stepUpSet (Statistics.bhThreshold ι α) fun i ↦ (hP i).div_const (w i)

/-- Step-up equivalence for weighted GELS: when `∀ i, 0 < w i` and `0 ≤ α`, GELS with
`weightedBonferroniRejectionSet w` and `W(r) = 1 / max(r, 1)` equals
`weightedBHRejectionSet w α p`. -/
theorem gelsRejectionSet_weightedBonferroni_eq_weightedBH [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    gelsRejectionSet (weightedBonferroniRejectionSet w) (fun r ↦ 1 / max (r : ℝ) 1) α p =
      weightedBHRejectionSet w α p := by
  classical
  let bonf : ℝ → (ι → ℝ) → Finset ι := fun β q ↦
    @Finset.filter ι (fun i ↦ q i ≤ β / (Fintype.card ι : ℝ)) (Classical.decPred _) Finset.univ
  have hS_eq : ∀ β, weightedBonferroniRejectionSet w β p = bonf β (fun i ↦ p i / w i) := by
    intro β
    ext i
    rw [mem_weightedBonferroniRejectionSet_iff]
    simp only [bonf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [div_le_iff₀ (hw i)]
    ring_nf
  have hgels_eq :
      gelsRejectionSet (weightedBonferroniRejectionSet w) (fun r ↦ 1 / max (r : ℝ) 1) α p =
        gelsRejectionSet bonf (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ p i / w i) := by
    rw [gelsRejectionSet_def, gelsRejectionSet_def]
    have hcnt : (fun β ↦ #(weightedBonferroniRejectionSet w β p)) =
        fun β ↦ #(bonf β (fun i ↦ p i / w i)) := by
      ext β; rw [hS_eq β]
    rw [hcnt, hS_eq]
  rw [hgels_eq, gelsRejectionSet_bonferroni_eq_bh hα (fun i ↦ p i / w i),
    Statistics.bhRejectionSet_def, weightedBHRejectionSet_def]

private theorem thresholdBonferroni_gels_fdr_le_of_isPRDS [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {S_base : ℝ → (ι → ℝ) → Finset ι} {w : ι → ℝ} {D : ℝ}
    (hD_pos : 0 < D) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Statistics.trueNulls H μ, w i ≤ D)
    (hS_mem : ∀ β p i, i ∈ S_base β p ↔ p i ≤ w i * β / D)
    (hS_mono_lvl : ∀ β₁ β₂ p, β₁ ≤ β₂ → S_base β₁ p ⊆ S_base β₂ p)
    (hS_meas : ∀ β > 0, Measurable (S_base β))
    (hS_anti_p : ∀ β > 0, ∀ p q, (∀ i, p i ≤ q i) → S_base β q ⊆ S_base β p)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ
        (fun x ↦ gelsRejectionSet S_base (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ P i x)) ≤ α := by
  classical
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have h_ae : ∀ᵐ x ∂μ, Statistics.fdp H μ
        (gelsRejectionSet S_base (fun r ↦ 1 / max (r : ℝ) 1) 0 (fun i ↦ P i x)) = 0 := by
      filter_upwards [ae_trueNull_pvalues_pos H hP_unif] with x hx
      have hmem_empty : gelsRejectionSet S_base (fun r ↦ 1 / max (r : ℝ) 1) 0 (fun i ↦ P i x) ∩
          Statistics.trueNulls H μ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_inter, gelsRejectionSet_def, hS_mem, zero_div, mul_zero, zero_div] at hi
        exact hx i hi.2 hi.1
      rw [Statistics.fdp_def, Statistics.falseDiscoveries_def, hmem_empty]
      simp
    rw [Statistics.fdr_def, integral_eq_zero_of_ae h_ae]
  · have hS_mono : ∀ x, MonotoneOn (fun β ↦ #(S_base β (fun j ↦ P j x))) (Set.Ici 0) :=
      fun x _ _ _ _ hβ ↦ Finset.card_le_card (hS_mono_lvl _ _ _ hβ)
    have hS_anti : ∀ β > 0, Antitone (fun p ↦ #(S_base β p)) := fun β hβ p q hpq ↦
      Finset.card_le_card (hS_anti_p β hβ p q hpq)
    have decomp : GELSDecomposition μ P
        (fun β x ↦ (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ)) :=
      { κ := ↥(Statistics.trueNulls H μ)
        fintypeKappa := inferInstance
        w := fun _ ↦ 1
        hw_nonneg := fun _ ↦ zero_le_one
        E := fun i β ↦ {x | P i.1 x ≤ w i.1 * β / D}
        hE_meas := fun i _ _ ↦ measurableSet_le (hP_meas i.1) measurable_const
        hE_mono := fun i _ _ _ hβ _ hx ↦ hx.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ (hw_nonneg i.1)) hD_pos.le)
        c := fun i ↦ w i.1 / D
        hc_nonneg := fun i ↦ div_nonneg (hw_nonneg i.1) hD_pos.le
        hc_sum := by
          rw [Finset.sum_coe_sort (Statistics.trueNulls H μ) (fun j ↦ w j / D)]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hD_pos]
          exact hw_sum
        c1 := fun β _ x ↦ by
          rw [Statistics.falseDiscoveries_def, Finset.inter_comm,
            ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum,
            ← Finset.sum_coe_sort (Statistics.trueNulls H μ)]
          refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          by_cases hpi : P i.1 x ≤ w i.1 * β / D
          · have hmem : i.1 ∈ S_base β (fun j ↦ P j x) := (hS_mem β _ i.1).mpr hpi
            simp [hpi, hmem]
          · have hnmem : i.1 ∉ S_base β (fun j ↦ P j x) := mt (hS_mem β _ i.1).mp hpi
            simp [hpi, hnmem]
        c2 := fun i β hβ ↦ by
          rw [one_mul, div_mul_eq_mul_div, mul_comm (w i.1) β]
          exact (hP_unif i.1 i.2).measureReal_le_of_nonneg
            (div_nonneg (mul_nonneg hβ.le (hw_nonneg i.1)) hD_pos.le)
        c3 := fun i ψ hψ_meas hψ_mono hψ_bdd β₁ β₂ hβ₁ hβ₁₂ hm₁ ↦ by
          rcases eq_or_lt_of_le (hw_nonneg i.1) with hwi0 | hwi_pos
          · simp [← hwi0]
          · exact (isPRDS_iff_forall_isPositiveDependentError H μ P).mp hP_prds i.1 i.2
              ψ hψ_meas hψ_mono hψ_bdd
              (div_pos (mul_pos hwi_pos hβ₁) hD_pos)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ₁₂ hwi_pos.le) hD_pos.le)
              hm₁ }
    exact gels_fdr_le H hP_meas hα_pos S_base hS_mono hS_meas hS_anti decomp

/-- **Weighted GELS FDR control under PRDS** (`\label{EXMP_WEIGHTED_FDR}`): for `0 ≤ α`,
nonnegative weights `w` with `∑ i, w i ≤ #ι`, measurable `p`-values satisfying `isPRDS H μ P`,
and marginal super-uniformity on `Statistics.trueNulls H μ`, the weighted Bonferroni GELS
procedure controls the FDR at level `α`. -/
theorem weightedBH_gels_fdr_le_of_isPRDS [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i ≤ (Fintype.card ι : ℝ))
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ
        (fun x ↦ gelsRejectionSet (weightedBonferroniRejectionSet w)
          (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ P i x)) ≤ α := by
  by_cases hι : IsEmpty ι
  · have hfd0 (x : 𝒳) : Statistics.fdp H μ
        (gelsRejectionSet (weightedBonferroniRejectionSet w)
          (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ P i x)) = 0 := by
      have hem : gelsRejectionSet (weightedBonferroniRejectionSet w)
          (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ P i x) = ∅ := Finset.eq_empty_of_isEmpty _
      rw [Statistics.fdp_def, Statistics.falseDiscoveries_def, hem]
      simp
    rw [Statistics.fdr_def, integral_eq_zero_of_ae (Filter.Eventually.of_forall hfd0)]
    exact hα
  · rw [not_isEmpty_iff] at hι
    exact thresholdBonferroni_gels_fdr_le_of_isPRDS H (Nat.cast_pos.mpr Fintype.card_pos)
      hw_nonneg ((Finset.sum_le_univ_sum_of_nonneg hw_nonneg).trans hw_sum)
      (fun β p i ↦ mem_weightedBonferroniRejectionSet_iff w β p i)
      (fun _ _ _ hβ ↦ weightedBonferroniRejectionSet_mono_level hw_nonneg hβ _)
      (fun β _ ↦ measurable_weightedBonferroniRejectionSet w β measurable_pi_apply)
      (fun β _ _ _ hpq ↦ weightedBonferroniRejectionSet_anti_pvalues w β hpq)
      hα hP_meas hP_prds hP_unif

/-- **Weighted BH FDR control under PRDS** (`\label{EXMP_WEIGHTED_FDR}`): when `∀ i, 0 < w i`,
`∑ i, w i ≤ #ι`, `0 ≤ α`, `p`-values are measurable and satisfy `isPRDS H μ P`, and true-null
`p`-values are marginally super-uniform, `weightedBHRejectionSet w α` controls the FDR at `α`. -/
theorem weightedBH_fdr_le_of_isPRDS [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : ι, w i ≤ (Fintype.card ι : ℝ))
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ (fun x ↦ weightedBHRejectionSet w α (fun i ↦ P i x)) ≤ α := by
  have h_eq : (fun x ↦ weightedBHRejectionSet w α (fun i ↦ P i x)) =
      fun x ↦ gelsRejectionSet (weightedBonferroniRejectionSet w)
        (fun r ↦ 1 / max (r : ℝ) 1) α (fun i ↦ P i x) :=
    funext fun x ↦ (gelsRejectionSet_weightedBonferroni_eq_weightedBH hw_pos hα _).symm
  rw [h_eq]
  exact weightedBH_gels_fdr_le_of_isPRDS H (fun i ↦ (hw_pos i).le) hw_sum hα hP_meas
    hP_prds hP_unif

/-- Specialization of `weightedBH_fdr_le_of_isPRDS` to normalized weights `∑ i, w i = 1`. -/
theorem weightedBH_fdr_le_of_isPRDS_of_sum_eq_one [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : ι, w i = 1)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ (fun x ↦ weightedBHRejectionSet w α (fun i ↦ P i x)) ≤ α := by
  have hm_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    by_cases hι : IsEmpty ι
    · simp at hw_sum
    · rw [not_isEmpty_iff] at hι; exact_mod_cast Fintype.card_pos
  exact weightedBH_fdr_le_of_isPRDS H hw_pos (hw_sum.symm ▸ hm_ge) hα hP_meas hP_prds hP_unif

/-- Rejection count of the oracle Benjamini--Hochberg procedure with true-null count `m₀`. -/
noncomputable def oracleBHCount [Fintype ι] (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) : ℕ :=
  Statistics.stepUpCount (fun r ↦ (r : ℝ) * α / (m₀ : ℝ)) p

/-- Definitional unfolding of `oracleBHCount`. -/
theorem oracleBHCount_def [Fintype ι] (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) :
    oracleBHCount m₀ α p = Statistics.stepUpCount (fun r ↦ (r : ℝ) * α / (m₀ : ℝ)) p := by rfl

/-- Rejection set of the oracle Benjamini--Hochberg procedure with true-null count `m₀`. -/
noncomputable def oracleBHRejectionSet [Fintype ι] (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) : Finset ι :=
  Statistics.stepUpSet (fun r ↦ (r : ℝ) * α / (m₀ : ℝ)) p

/-- Definitional unfolding of `oracleBHRejectionSet`. -/
theorem oracleBHRejectionSet_def [Fintype ι] (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) :
    oracleBHRejectionSet m₀ α p =
      Statistics.stepUpSet (fun r ↦ (r : ℝ) * α / (m₀ : ℝ)) p := by rfl

/-- Self-consistency of `oracleBHRejectionSet` for `0 ≤ α`. -/
theorem card_oracleBHRejectionSet [Fintype ι] (m₀ : ℕ) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(oracleBHRejectionSet m₀ α p) = oracleBHCount m₀ α p := by
  rw [oracleBHRejectionSet_def, oracleBHCount_def]
  refine Statistics.card_stepUpSet ?_ p
  intro _ _ _ _ hab
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hα)
    (Nat.cast_nonneg _)

/-- Membership characterization for `oracleBHRejectionSet`. -/
@[simp, grind =]
theorem mem_oracleBHRejectionSet_iff [Fintype ι] (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ oracleBHRejectionSet m₀ α p ↔
      0 < oracleBHCount m₀ α p ∧ p i ≤ (oracleBHCount m₀ α p : ℝ) * α / (m₀ : ℝ) := by
  rw [oracleBHRejectionSet_def, oracleBHCount_def, Statistics.mem_stepUpSet_iff]

/-- Measurability of `oracleBHRejectionSet`. -/
theorem measurable_oracleBHRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (m₀ : ℕ) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ oracleBHRejectionSet m₀ α (fun i ↦ P i x) :=
  Statistics.measurable_stepUpSet (fun r ↦ (r : ℝ) * α / (m₀ : ℝ)) hP

/-- Step-up equivalence for oracle GELS: for `0 ≤ α`, GELS with
`oracleBonferroniRejectionSet m₀` and `W(r) = 1 / max(r, 1)` coincides with
`oracleBHRejectionSet m₀ α p`. -/
theorem gelsRejectionSet_oracleBonferroni_eq_oracleBH [Fintype ι] (m₀ : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (p : ι → ℝ) :
    gelsRejectionSet (oracleBonferroniRejectionSet m₀) (fun r ↦ 1 / max (r : ℝ) 1) α p =
      oracleBHRejectionSet m₀ α p := by
  rw [oracleBHRejectionSet_def]
  refine gelsRejectionSet_threshold_eq_stepUpSet
    (fun _ _ hab ↦ div_le_div_of_nonneg_right hab (Nat.cast_nonneg _))
    (monotoneOn_div_one_div_max (Fintype.card ι) hα 1)
    (fun r hr ↦ ?_) p (fun β ↦ oracleBonferroniRejectionSet_def m₀ β p)
  have hrmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast (Finset.mem_Icc.mp hr).1)
  simp only [one_div, div_inv_eq_mul, hrmax]
  ring

/-- **Oracle BH FDR control under PRDS** (`\label{EXMP_WEIGHTED_FDR}`): for `0 ≤ α`, measurable
`p`-values satisfying `isPRDS H μ P`, and marginal super-uniformity on `Statistics.trueNulls H
μ`, the oracle BH procedure with `m₀ = #(Statistics.trueNulls H μ)` controls the FDR at level
`α`. -/
theorem oracleBH_fdr_le_of_isPRDS [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ
        (fun x ↦ oracleBHRejectionSet #(Statistics.trueNulls H μ) α (fun i ↦ P i x)) ≤ α := by
  by_cases hm0 : #(Statistics.trueNulls H μ) = 0
  · have h_empty : Statistics.trueNulls H μ = ∅ := Finset.card_eq_zero.mp hm0
    have h_zero (x : 𝒳) : Statistics.fdp H μ
        (oracleBHRejectionSet #(Statistics.trueNulls H μ) α (fun i ↦ P i x)) = 0 := by
      simp [Statistics.fdp_def, Statistics.falseDiscoveries_def, h_empty]
    simp [Statistics.fdr_def, h_zero, hα]
  · rw [funext fun x ↦ (gelsRejectionSet_oracleBonferroni_eq_oracleBH
        #(Statistics.trueNulls H μ) hα _).symm]
    exact thresholdBonferroni_gels_fdr_le_of_isPRDS H
      (S_base := oracleBonferroniRejectionSet #(Statistics.trueNulls H μ))
      (w := fun _ ↦ 1) (D := (#(Statistics.trueNulls H μ) : ℝ))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
      (fun _ ↦ zero_le_one) (by simp)
      (fun β p i ↦ by rw [mem_oracleBonferroniRejectionSet_iff, one_mul])
      (fun _ _ _ hβ ↦ oracleBonferroniRejectionSet_mono_level #(Statistics.trueNulls H μ) hβ _)
      (fun β _ ↦ measurable_oracleBonferroniRejectionSet
        #(Statistics.trueNulls H μ) β measurable_pi_apply)
      (fun β _ _ _ hpq ↦ oracleBonferroniRejectionSet_anti_pvalues
        #(Statistics.trueNulls H μ) β hpq)
      hα hP_meas hP_prds hP_unif

end WeightedAndOracleBH

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Statistics.bhUniformWitnessMeasure`
(`Fin 2 → ℝ`) verifying that all hypotheses of `adaptiveBH_fdr_le`, `weightedBH_fdr_le_of_isPRDS`,
and `oracleBH_fdr_le_of_isPRDS` are simultaneously satisfied. -/
theorem gelsApplications_nonvacuity_witness :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦
      if i = 0 then {Statistics.bhUniformWitnessMeasure} else ∅
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
    Nontrivial (Fin 2) ∧
      (∀ i, Measurable (P i)) ∧
      iIndepFun P Statistics.bhUniformWitnessMeasure ∧
      isPRDS H Statistics.bhUniformWitnessMeasure P ∧
      (∀ i ∈ Statistics.trueNulls H Statistics.bhUniformWitnessMeasure,
        IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i)) ∧
      Statistics.fdr H Statistics.bhUniformWitnessMeasure
          (fun x ↦ adaptiveBHRejectionSet (1 / 2 : ℝ) (1 / 4 : ℝ) (fun i ↦ P i x)) ≤
        (1 / 4 : ℝ) ∧
      Statistics.fdr H Statistics.bhUniformWitnessMeasure
          (fun x ↦ weightedBHRejectionSet w (1 / 4 : ℝ) (fun i ↦ P i x)) ≤
        (1 / 4 : ℝ) ∧
      Statistics.fdr H Statistics.bhUniformWitnessMeasure
          (fun x ↦ oracleBHRejectionSet #(Statistics.trueNulls H Statistics.bhUniformWitnessMeasure)
            (1 / 4 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) := by
  intro H P w
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun P Statistics.bhUniformWitnessMeasure :=
    Statistics.bhUniformWitness_iIndepFun
  have hprds : isPRDS H Statistics.bhUniformWitnessMeasure P :=
    isPRDS_of_iIndepFun H hmeas hind
  have hunif : ∀ i ∈ Statistics.trueNulls H Statistics.bhUniformWitnessMeasure,
      IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i) :=
    fun i _ u hu ↦ (Statistics.bhUniformWitness_marginal i ⟨hu.1.le, hu.2.le⟩).le
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  exact ⟨inferInstance, hmeas, hind, hprds, hunif,
    adaptiveBH_fdr_le H (γ := 1 / 2) (α := 1 / 4)
      ⟨by norm_num, by norm_num⟩ (by norm_num) hmeas hind hunif,
    weightedBH_fdr_le_of_isPRDS_of_sum_eq_one H hw_pos hw_sum (α := 1 / 4)
      (by norm_num) hmeas hprds hunif,
    oracleBH_fdr_le_of_isPRDS H (α := 1 / 4) (by norm_num) hmeas hprds hunif⟩

end Witness

end Papers.arxiv_1812_00258
