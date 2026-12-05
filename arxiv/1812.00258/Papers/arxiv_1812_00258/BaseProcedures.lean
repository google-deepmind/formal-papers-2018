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

public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import Papers.arxiv_1812_00258.PositiveDependence

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Independence.Integration

/-!
# Error Rates and Base PFER-Controlling Procedures

Formalization of Section 2 of Wenge Guo, Gavin Lynch, and Joseph P. Romano, *"A New Approach for
Large Scale Multiple Testing with Application to FDR Control for Graphically Structured
Hypotheses"* (`arXiv:1812.00258v1`):

1. **Error rates (`pfer`, `fwer`)**: definitions, basic bounds, and `fwer_le_pfer` (Section 2).
2. **Bonferroni procedures (Example 2.1, `\label{Bonf}`)**: standard, weighted, and oracle
   Bonferroni rejection sets with monotonicity/measurability APIs and PFER control under arbitrary
   dependence (`bonferroni_pfer_le`, `weightedBonferroni_pfer_le`, `oracleBonferroni_pfer_le`).
3. **Adaptive Bonferroni procedure (Example 2.2, `\label{adaptive Bonf}`)**: Storey's null-count
   estimator (`storeyNullCount`), its leave-one-out variant (`storeyLeaveOneOutNullCount`),
   `adaptiveBonferroniRejectionSet`, Guo's (2009) binomial inverse-moment inequality
   (`integral_inv_one_add_sum_indicator_le`), and PFER control under independence
   (`adaptiveBonferroni_pfer_le`).
4. **Non-vacuity witness**: simultaneous satisfaction of hypotheses of `bonferroni_pfer_le` and
   `adaptiveBonferroni_pfer_le` on `Statistics.bhUniformWitnessMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

/-! ### Per-family error rate (`pfer`) and familywise error rate (`fwer`) -/

section ErrorRates

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- Per-family error rate (`PFER = E[V]`) of a rejection procedure `Shat` under `μ`. -/
noncomputable def pfer (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ :=
  ∫ x, (Statistics.falseDiscoveries H μ (Shat x) : ℝ) ∂μ

/-- Definitional unfolding of `pfer`. -/
theorem pfer_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    pfer H μ Shat = ∫ x, (Statistics.falseDiscoveries H μ (Shat x) : ℝ) ∂μ := by rfl

/-- The per-family error rate is nonnegative. -/
theorem pfer_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ pfer H μ Shat := integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Under a finite measure, `pfer` equals the sum of true-null rejection probabilities when each
true-null rejection event is measurable. -/
theorem pfer_eq_sum_measureReal (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (Shat : 𝒳 → Finset ι)
    (hS : ∀ i ∈ Statistics.trueNulls H μ, MeasurableSet {x | i ∈ Shat x}) :
    pfer H μ Shat = ∑ i ∈ Statistics.trueNulls H μ, μ.real {x | i ∈ Shat x} := by
  have h_pt : (fun x ↦ (Statistics.falseDiscoveries H μ (Shat x) : ℝ)) =
      fun x ↦ ∑ i ∈ Statistics.trueNulls H μ,
        {y | i ∈ Shat y}.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    rw [Statistics.falseDiscoveries_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator]
  rw [pfer_def, h_pt, MeasureTheory.integral_finsetSum _ fun i hi ↦
    (integrable_const (1 : ℝ)).indicator (hS i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_indicator (hS i hi), setIntegral_const, smul_eq_mul, mul_one]

/-- Familywise error rate (`FWER = Pr(V > 0)`) of a rejection procedure `Shat` under `μ`. -/
noncomputable def fwer (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ :=
  μ.real {x | 0 < Statistics.falseDiscoveries H μ (Shat x)}

/-- Definitional unfolding of `fwer`. -/
theorem fwer_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    fwer H μ Shat = μ.real {x | 0 < Statistics.falseDiscoveries H μ (Shat x)} := by rfl

/-- The familywise error rate is nonnegative. -/
theorem fwer_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ fwer H μ Shat := MeasureTheory.measureReal_nonneg

/-- Under a probability measure, the familywise error rate is at most `1`. -/
theorem fwer_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) : fwer H μ Shat ≤ 1 := MeasureTheory.measureReal_le_one

/-- PFER control implies FWER control: `fwer H μ Shat ≤ pfer H μ Shat`. -/
theorem fwer_le_pfer (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) :
    fwer H μ Shat ≤ pfer H μ Shat := by
  let V : 𝒳 → ℕ := fun x ↦ Statistics.falseDiscoveries H μ (Shat x)
  have hm_fd : Measurable V :=
    Measurable.comp (g := Statistics.falseDiscoveries H μ)
      (fun _ _ ↦ (Set.toFinite _).measurableSet) hS
  have hA : MeasurableSet {x | 0 < V x} := measurableSet_lt measurable_const hm_fd
  have hf_int : Integrable (fun x ↦ (V x : ℝ)) μ := by
    have hm_real : Measurable fun x ↦ (V x : ℝ) :=
      Measurable.comp (g := fun n : ℕ ↦ (n : ℝ)) measurable_from_top hm_fd
    refine Integrable.of_bound hm_real.aestronglyMeasurable (Fintype.card ι : ℝ)
      (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast
      (Statistics.falseDiscoveries_le_card H μ (Shat x)).trans (Finset.card_le_univ _)
  have h_le : ∀ x, {y | 0 < V y}.indicator (fun _ ↦ (1 : ℝ)) x ≤ (V x : ℝ) := fun x ↦ by
    by_cases hx : 0 < V x
    · rw [Set.indicator_of_mem (show 0 < V x from hx)]; exact_mod_cast hx
    · rw [Set.indicator_of_notMem (show ¬ 0 < V x from hx)]; exact Nat.cast_nonneg _
  rw [fwer_def, pfer_def, ← show (∫ x, {y | 0 < V y}.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) =
      μ.real {x | 0 < V x} by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hA) hf_int h_le

end ErrorRates

/-! ### Example 2.1: Bonferroni, weighted Bonferroni, and oracle Bonferroni -/

section Bonferroni

variable {ι 𝒳 : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem measurable_thresholdFilter [MeasurableSpace 𝒳] {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) {S : 𝒳 → Finset ι} {t : ι → 𝒳 → ℝ}
    (ht : ∀ i, Measurable (t i)) (hmem : ∀ x i, i ∈ S x ↔ P i x ≤ t i x) :
    Measurable S := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ S x} = {x | P i x ≤ t i x} := by ext x; exact hmem x i
  rw [h_eq]; exact measurableSet_le (hP i) (ht i)

/-- Unweighted Bonferroni rejection set at level `α`: rejects `i` when `p i ≤ α / #ι`. -/
noncomputable def bonferroniRejectionSet (α : ℝ) (p : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ p i ≤ α / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `bonferroniRejectionSet`. -/
theorem bonferroniRejectionSet_def (α : ℝ) (p : ι → ℝ) :
    bonferroniRejectionSet α p =
      @Finset.filter ι (fun i ↦ p i ≤ α / (Fintype.card ι : ℝ))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `bonferroniRejectionSet`. -/
@[simp, grind =]
theorem mem_bonferroniRejectionSet_iff (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ bonferroniRejectionSet α p ↔ p i ≤ α / (Fintype.card ι : ℝ) := by
  classical simp [bonferroniRejectionSet_def]

/-- Monotonicity of `bonferroniRejectionSet` in the significance level `α`. -/
theorem bonferroniRejectionSet_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    bonferroniRejectionSet α₁ p ⊆ bonferroniRejectionSet α₂ p := fun _ hi ↦
  (mem_bonferroniRejectionSet_iff _ _ _).mpr <|
    ((mem_bonferroniRejectionSet_iff _ _ _).mp hi).trans
      (div_le_div_of_nonneg_right hα (Nat.cast_nonneg _))

/-- Antitonicity of `bonferroniRejectionSet` in the `p`-values. -/
theorem bonferroniRejectionSet_anti_pvalues (α : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    bonferroniRejectionSet α q ⊆ bonferroniRejectionSet α p := fun i hi ↦
  (mem_bonferroniRejectionSet_iff _ _ _).mpr <|
    (hpq i).trans ((mem_bonferroniRejectionSet_iff _ _ _).mp hi)

/-- Measurability of `bonferroniRejectionSet`. -/
theorem measurable_bonferroniRejectionSet [MeasurableSpace 𝒳] (α : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x) :=
  measurable_thresholdFilter hP (fun _ ↦ measurable_const)
    fun _ i ↦ mem_bonferroniRejectionSet_iff α _ i

/-- Weighted Bonferroni rejection set with weights `w`: rejects `i` when
`p i ≤ w i * α / #ι`. -/
noncomputable def weightedBonferroniRejectionSet (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    Finset ι := by
  classical exact Finset.univ.filter fun i ↦ p i ≤ w i * α / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `weightedBonferroniRejectionSet`. -/
theorem weightedBonferroniRejectionSet_def (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    weightedBonferroniRejectionSet w α p =
      @Finset.filter ι (fun i ↦ p i ≤ w i * α / (Fintype.card ι : ℝ))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `weightedBonferroniRejectionSet`. -/
@[simp, grind =]
theorem mem_weightedBonferroniRejectionSet_iff (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ weightedBonferroniRejectionSet w α p ↔ p i ≤ w i * α / (Fintype.card ι : ℝ) := by
  classical simp [weightedBonferroniRejectionSet_def]

/-- Monotonicity of `weightedBonferroniRejectionSet` in `α` for nonnegative weights. -/
theorem weightedBonferroniRejectionSet_mono_level {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    weightedBonferroniRejectionSet w α₁ p ⊆ weightedBonferroniRejectionSet w α₂ p := fun i hi ↦
  (mem_weightedBonferroniRejectionSet_iff _ _ _ _).mpr <|
    ((mem_weightedBonferroniRejectionSet_iff _ _ _ _).mp hi).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα (hw i)) (Nat.cast_nonneg _))

/-- Antitonicity of `weightedBonferroniRejectionSet` in the `p`-values. -/
theorem weightedBonferroniRejectionSet_anti_pvalues (w : ι → ℝ) (α : ℝ) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    weightedBonferroniRejectionSet w α q ⊆ weightedBonferroniRejectionSet w α p := fun i hi ↦
  (mem_weightedBonferroniRejectionSet_iff _ _ _ _).mpr <|
    (hpq i).trans ((mem_weightedBonferroniRejectionSet_iff _ _ _ _).mp hi)

/-- Measurability of `weightedBonferroniRejectionSet`. -/
theorem measurable_weightedBonferroniRejectionSet [MeasurableSpace 𝒳] (w : ι → ℝ) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ weightedBonferroniRejectionSet w α (fun i ↦ P i x) :=
  measurable_thresholdFilter hP (fun _ ↦ measurable_const)
    fun _ i ↦ mem_weightedBonferroniRejectionSet_iff w α _ i

/-- Oracle Bonferroni rejection set with true-null count `m₀`: rejects `i` when
`p i ≤ α / m₀`. -/
noncomputable def oracleBonferroniRejectionSet (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ p i ≤ α / (m₀ : ℝ)

/-- Definitional unfolding of `oracleBonferroniRejectionSet`. -/
theorem oracleBonferroniRejectionSet_def (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) :
    oracleBonferroniRejectionSet m₀ α p =
      @Finset.filter ι (fun i ↦ p i ≤ α / (m₀ : ℝ)) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `oracleBonferroniRejectionSet`. -/
@[simp, grind =]
theorem mem_oracleBonferroniRejectionSet_iff (m₀ : ℕ) (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ oracleBonferroniRejectionSet m₀ α p ↔ p i ≤ α / (m₀ : ℝ) := by
  classical simp [oracleBonferroniRejectionSet_def]

/-- Monotonicity of `oracleBonferroniRejectionSet` in the significance level `α`. -/
theorem oracleBonferroniRejectionSet_mono_level (m₀ : ℕ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (p : ι → ℝ) :
    oracleBonferroniRejectionSet m₀ α₁ p ⊆ oracleBonferroniRejectionSet m₀ α₂ p := fun _ hi ↦
  (mem_oracleBonferroniRejectionSet_iff _ _ _ _).mpr <|
    ((mem_oracleBonferroniRejectionSet_iff _ _ _ _).mp hi).trans
      (div_le_div_of_nonneg_right hα (Nat.cast_nonneg _))

/-- Antitonicity of `oracleBonferroniRejectionSet` in the `p`-values. -/
theorem oracleBonferroniRejectionSet_anti_pvalues (m₀ : ℕ) (α : ℝ) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    oracleBonferroniRejectionSet m₀ α q ⊆ oracleBonferroniRejectionSet m₀ α p := fun i hi ↦
  (mem_oracleBonferroniRejectionSet_iff _ _ _ _).mpr <|
    (hpq i).trans ((mem_oracleBonferroniRejectionSet_iff _ _ _ _).mp hi)

/-- Measurability of `oracleBonferroniRejectionSet`. -/
theorem measurable_oracleBonferroniRejectionSet [MeasurableSpace 𝒳] (m₀ : ℕ) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ oracleBonferroniRejectionSet m₀ α (fun i ↦ P i x) :=
  measurable_thresholdFilter hP (fun _ ↦ measurable_const)
    fun _ i ↦ mem_oracleBonferroniRejectionSet_iff m₀ α _ i

private theorem pfer_threshold_le_sum [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) (c : ι → ℝ) (P : ι → 𝒳 → ℝ)
    (hc_nonneg : ∀ i ∈ Statistics.trueNulls H μ, 0 ≤ c i)
    (hmem : ∀ x, ∀ i ∈ Statistics.trueNulls H μ, i ∈ Shat x ↔ P i x ≤ c i)
    (hP_meas : ∀ i ∈ Statistics.trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ Shat ≤ ∑ i ∈ Statistics.trueNulls H μ, c i := by
  have hS_meas : ∀ i ∈ Statistics.trueNulls H μ, MeasurableSet {x | i ∈ Shat x} := fun i hi ↦ by
    have h_eq : {x | i ∈ Shat x} = {x | P i x ≤ c i} := by ext x; exact hmem x i hi
    rw [h_eq]; exact measurableSet_le (hP_meas i hi) measurable_const
  rw [pfer_eq_sum_measureReal H _ hS_meas]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h_eq : {x | i ∈ Shat x} = {x | P i x ≤ c i} := by ext x; exact hmem x i hi
  rw [h_eq]; exact (hP_unif i hi).measureReal_le_of_nonneg (hc_nonneg i hi)

/-- **Weighted Bonferroni PFER control**: under arbitrary dependence, if `0 ≤ α`,
`0 ≤ w i`, `∑ i, w i ≤ #ι`, and each true-null `p`-value is measurable and super-uniform, then
weighted Bonferroni controls `pfer` at level `α`. -/
theorem weightedBonferroni_pfer_le [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i ≤ (Fintype.card ι : ℝ))
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i ∈ Statistics.trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ weightedBonferroniRejectionSet w α (fun i ↦ P i x)) ≤ α := by
  have hc_nonneg : ∀ i, 0 ≤ w i * α / (Fintype.card ι : ℝ) := fun i ↦
    div_nonneg (mul_nonneg (hw_nonneg i) hα) (Nat.cast_nonneg _)
  have hle := pfer_threshold_le_sum H _ (fun i ↦ w i * α / (Fintype.card ι : ℝ)) P
    (fun i _ ↦ hc_nonneg i) (fun _ i _ ↦ mem_weightedBonferroniRejectionSet_iff w α _ i)
    hP_meas hP_unif
  by_cases hι : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    rw [Finset.eq_empty_of_isEmpty (Statistics.trueNulls H μ), Finset.sum_empty] at hle
    exact hle.trans hα
  · have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hι)
    refine hle.trans ((Finset.sum_le_univ_sum_of_nonneg hc_nonneg).trans ?_)
    simp_rw [mul_div_assoc, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hw_sum (div_nonneg hα hm_pos.le)).trans_eq
      (by field_simp [hm_pos.ne'])

/-- Specialization of weighted Bonferroni PFER control to normalized weights `∑ i, w i = 1`
(`∑ i, w i = 1`). -/
theorem weightedBonferroni_pfer_le_of_sum_eq_one [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i ∈ Statistics.trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ weightedBonferroniRejectionSet w α (fun i ↦ P i x)) ≤ α := by
  have hm_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    by_cases hι : IsEmpty ι
    · simp at hw_sum
    · rw [not_isEmpty_iff] at hι; exact_mod_cast Fintype.card_pos
  exact weightedBonferroni_pfer_le H hw_nonneg (hw_sum.symm ▸ hm_ge) hα hP_meas hP_unif

/-- **Bonferroni PFER control**: under arbitrary dependence, Bonferroni controls
`pfer` at level `α` whenever `0 ≤ α` and true-null `p`-values are measurable and super-uniform. -/
theorem bonferroni_pfer_le [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i ∈ Statistics.trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) ≤ α := by
  have h_eq : (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) =
      fun x ↦ weightedBonferroniRejectionSet (fun _ ↦ 1) α (fun i ↦ P i x) := by ext x i; simp
  rw [h_eq]
  exact weightedBonferroni_pfer_le H (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (by simp) hα hP_meas hP_unif

/-- **Oracle Bonferroni PFER control**: under arbitrary dependence, oracle
Bonferroni with true-null count `#(Statistics.trueNulls H μ)` controls `pfer` at level `α`. -/
theorem oracleBonferroni_pfer_le [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i ∈ Statistics.trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ oracleBonferroniRejectionSet #(Statistics.trueNulls H μ) α
        (fun i ↦ P i x)) ≤
      α := by
  have hle := pfer_threshold_le_sum H _ (fun _ ↦ α / (#(Statistics.trueNulls H μ) : ℝ)) P
    (fun _ _ ↦ div_nonneg hα (Nat.cast_nonneg _))
    (fun _ i _ ↦ mem_oracleBonferroniRejectionSet_iff _ α _ i) hP_meas hP_unif
  by_cases hm0 : #(Statistics.trueNulls H μ) = 0
  · refine hle.trans ?_
    rw [Finset.card_eq_zero.mp hm0, Finset.sum_empty]; exact hα
  · have hm0_pos : (0 : ℝ) < (#(Statistics.trueNulls H μ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    exact hle.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm0_pos.ne'])

end Bonferroni

/-! ### Example 2.2: Adaptive Bonferroni procedure and Guo's (2009) inverse-moment bound -/

section AdaptiveBonferroni

variable {ι 𝒳 : Type*}

/-- Storey's true-null count estimator `\widehat{m}_0 = (∑ i, I{p i > γ} + 1) / (1 - γ)`
(`\label{adaptive Bonf}`). -/
noncomputable def storeyNullCount [Fintype ι] (γ : ℝ) (p : ι → ℝ) : ℝ :=
  ((∑ i : ι, if γ < p i then (1 : ℝ) else 0) + 1) / (1 - γ)

/-- Definitional unfolding of `storeyNullCount`. -/
theorem storeyNullCount_def [Fintype ι] (γ : ℝ) (p : ι → ℝ) :
    storeyNullCount γ p = ((∑ i : ι, if γ < p i then (1 : ℝ) else 0) + 1) / (1 - γ) := by rfl

/-- `storeyNullCount γ p` is strictly positive whenever `γ < 1`. -/
theorem storeyNullCount_pos [Fintype ι] {γ : ℝ} (hγ : γ < 1) (p : ι → ℝ) :
    0 < storeyNullCount γ p := by
  rw [storeyNullCount_def]
  exact div_pos (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) zero_lt_one) (sub_pos.mpr hγ)

/-- `storeyNullCount γ p` is nonnegative whenever `γ < 1`. -/
theorem storeyNullCount_nonneg [Fintype ι] {γ : ℝ} (hγ : γ < 1) (p : ι → ℝ) :
    0 ≤ storeyNullCount γ p := (storeyNullCount_pos hγ p).le

/-- Monotonicity of `storeyNullCount` in the `p`-values when `γ < 1`. -/
theorem storeyNullCount_mono_pvalues [Fintype ι] {γ : ℝ} (hγ : γ < 1) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) : storeyNullCount γ p ≤ storeyNullCount γ q := by
  rw [storeyNullCount_def, storeyNullCount_def]
  refine div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl)
    (sub_pos.mpr hγ).le
  split_ifs with hp hq hq <;>
    first | exact le_rfl | exact zero_le_one | exact absurd (hp.trans_le (hpq i)) hq

private theorem measurable_gt_ite_real [MeasurableSpace 𝒳] (γ : ℝ) {f : 𝒳 → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ if γ < f x then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

private theorem measurable_gt_ite_nat [MeasurableSpace 𝒳] (γ : ℝ) {f : 𝒳 → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ if γ < f x then (1 : ℕ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

/-- Measurability of `storeyNullCount`. -/
theorem measurable_storeyNullCount [Fintype ι] [MeasurableSpace 𝒳] (γ : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ storeyNullCount γ (fun i ↦ P i x) := by
  simp_rw [storeyNullCount_def]
  exact (Measurable.add (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_gt_ite_real γ (hP i)) measurable_const).div_const _

/-- Leave-one-out variant `\widehat{m}_0^{(-i)}` of Storey's true-null count estimator. -/
noncomputable def storeyLeaveOneOutNullCount [Fintype ι] [DecidableEq ι] (γ : ℝ) (i : ι)
    (p : ι → ℝ) : ℝ :=
  ((∑ j ∈ Finset.univ.erase i, if γ < p j then (1 : ℝ) else 0) + 1) / (1 - γ)

/-- Definitional unfolding of `storeyLeaveOneOutNullCount`. -/
theorem storeyLeaveOneOutNullCount_def [Fintype ι] [DecidableEq ι] (γ : ℝ) (i : ι) (p : ι → ℝ) :
    storeyLeaveOneOutNullCount γ i p =
      ((∑ j ∈ Finset.univ.erase i, if γ < p j then (1 : ℝ) else 0) + 1) / (1 - γ) := by rfl

/-- `storeyLeaveOneOutNullCount γ i p` is strictly positive whenever `γ < 1`. -/
theorem storeyLeaveOneOutNullCount_pos [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : γ < 1)
    (i : ι) (p : ι → ℝ) : 0 < storeyLeaveOneOutNullCount γ i p := by
  rw [storeyLeaveOneOutNullCount_def]
  exact div_pos (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) zero_lt_one) (sub_pos.mpr hγ)

/-- For `γ < 1`, `storeyLeaveOneOutNullCount γ i p ≤ storeyNullCount γ p`. -/
theorem storeyLeaveOneOutNullCount_le_storeyNullCount [Fintype ι] [DecidableEq ι] {γ : ℝ}
    (hγ : γ < 1) (i : ι) (p : ι → ℝ) :
    storeyLeaveOneOutNullCount γ i p ≤ storeyNullCount γ p := by
  rw [storeyLeaveOneOutNullCount_def, storeyNullCount_def]
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (sub_pos.mpr hγ).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
    split_ifs <;> norm_num

/-- `storeyLeaveOneOutNullCount γ i` depends only on coordinates `j ≠ i`. -/
theorem storeyLeaveOneOutNullCount_congr [Fintype ι] [DecidableEq ι] (γ : ℝ) {i : ι}
    {p q : ι → ℝ} (hpq : ∀ j ≠ i, p j = q j) :
    storeyLeaveOneOutNullCount γ i p = storeyLeaveOneOutNullCount γ i q := by
  rw [storeyLeaveOneOutNullCount_def, storeyLeaveOneOutNullCount_def]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [hpq j (Finset.mem_erase.mp hj).1]

/-- Measurability of `storeyLeaveOneOutNullCount`. -/
theorem measurable_storeyLeaveOneOutNullCount [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (γ : ℝ) (i : ι) {P : ι → 𝒳 → ℝ} (hP : ∀ j, Measurable (P j)) :
    Measurable fun x ↦ storeyLeaveOneOutNullCount γ i (fun j ↦ P j x) := by
  simp_rw [storeyLeaveOneOutNullCount_def]
  exact (Measurable.add (Finset.measurable_fun_sum _ fun j _ ↦
    measurable_gt_ite_real γ (hP j)) measurable_const).div_const _

/-- Adaptive Bonferroni rejection set (`\label{adaptive Bonf}`): rejects `i` when
`p i ≤ α / storeyNullCount γ p`. -/
noncomputable def adaptiveBonferroniRejectionSet [Fintype ι] (γ α : ℝ) (p : ι → ℝ) :
    Finset ι := by
  classical exact Finset.univ.filter fun i ↦ p i ≤ α / storeyNullCount γ p

/-- Definitional unfolding of `adaptiveBonferroniRejectionSet`. -/
theorem adaptiveBonferroniRejectionSet_def [Fintype ι] (γ α : ℝ) (p : ι → ℝ) :
    adaptiveBonferroniRejectionSet γ α p =
      @Finset.filter ι (fun i ↦ p i ≤ α / storeyNullCount γ p)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `adaptiveBonferroniRejectionSet`. -/
@[simp, grind =]
theorem mem_adaptiveBonferroniRejectionSet_iff [Fintype ι] (γ α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ adaptiveBonferroniRejectionSet γ α p ↔ p i ≤ α / storeyNullCount γ p := by
  classical simp [adaptiveBonferroniRejectionSet_def]

/-- Monotonicity of `adaptiveBonferroniRejectionSet` in `α` when `γ < 1`. -/
theorem adaptiveBonferroniRejectionSet_mono_level [Fintype ι] {γ : ℝ} (hγ : γ < 1)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    adaptiveBonferroniRejectionSet γ α₁ p ⊆ adaptiveBonferroniRejectionSet γ α₂ p := fun _ hi ↦
  (mem_adaptiveBonferroniRejectionSet_iff _ _ _ _).mpr <|
    ((mem_adaptiveBonferroniRejectionSet_iff _ _ _ _).mp hi).trans
      (div_le_div_of_nonneg_right hα (storeyNullCount_nonneg hγ p))

/-- Antitonicity of `adaptiveBonferroniRejectionSet` in the `p`-values when `γ < 1` and
`0 ≤ α`. -/
theorem adaptiveBonferroniRejectionSet_anti_pvalues [Fintype ι] {γ α : ℝ} (hγ : γ < 1)
    (hα : 0 ≤ α) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    adaptiveBonferroniRejectionSet γ α q ⊆ adaptiveBonferroniRejectionSet γ α p := fun i hi ↦
  (mem_adaptiveBonferroniRejectionSet_iff _ _ _ _).mpr <| (hpq i).trans <|
    ((mem_adaptiveBonferroniRejectionSet_iff _ _ _ _).mp hi).trans
      (div_le_div_of_nonneg_left hα (storeyNullCount_pos hγ p)
        (storeyNullCount_mono_pvalues hγ hpq))

/-- Measurability of `adaptiveBonferroniRejectionSet`. -/
theorem measurable_adaptiveBonferroniRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (γ α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ adaptiveBonferroniRejectionSet γ α (fun i ↦ P i x) :=
  measurable_thresholdFilter hP (fun _ ↦ measurable_const.div (measurable_storeyNullCount γ hP))
    fun _ i ↦ mem_adaptiveBonferroniRejectionSet_iff γ α _ i

/-! #### Guo (2009) binomial inverse-moment inequality -/

private noncomputable def binomInvSum (m n : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((m : ℝ) + 1 + (k : ℝ))

private theorem binomInvSum_succ (m n : ℕ) (q : ℝ) :
    binomInvSum m (n + 1) q = q * binomInvSum (m + 1) n q + (1 - q) * binomInvSum m n q := by
  let f : ℕ → ℕ → ℕ → ℝ := fun a b k ↦
    (Nat.choose b k : ℝ) * q ^ k * (1 - q) ^ (b - k) / ((a : ℝ) + 1 + (k : ℝ))
  change (∑ k ∈ Finset.range (n + 2), f m (n + 1) k) =
    q * (∑ k ∈ Finset.range (n + 1), f (m + 1) n k) +
    (1 - q) * (∑ k ∈ Finset.range (n + 1), f m n k)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ' (fun k ↦ f m (n + 1) k),
    Finset.sum_range_succ (fun k ↦ f m (n + 1) (k + 1)),
    Finset.sum_range_succ (fun k ↦ q * f (m + 1) n k),
    Finset.sum_range_succ' (fun k ↦ (1 - q) * f m n k)]
  have h_mid : (∑ k ∈ Finset.range n, f m (n + 1) (k + 1)) =
      (∑ k ∈ Finset.range n, q * f (m + 1) n k) +
        (∑ k ∈ Finset.range n, (1 - q) * f m n (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hchoose : (Nat.choose (n + 1) (k + 1) : ℝ) =
        (Nat.choose n (k + 1) : ℝ) + (Nat.choose n k : ℝ) := by
      exact_mod_cast (Nat.choose_succ_succ n k).trans (add_comm _ _)
    have hpow : (1 - q) ^ (n - k) = (1 - q) * (1 - q) ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    dsimp [f]; rw [show n + 1 - (k + 1) = n - k by omega, hchoose]; push_cast; rw [hpow]; ring
  have h0 : f m (n + 1) 0 = (1 - q) * f m n 0 := by dsimp [f]; simp [pow_succ']; ring
  have htop : f m (n + 1) (n + 1) = q * f (m + 1) n n := by dsimp [f]; simp [pow_succ']; ring
  rw [h_mid, h0, htop]; ring

private theorem binomInvSum_zero_eq (n : ℕ) {q : ℝ} (hq : q ≠ 0) :
    binomInvSum 0 n q = (1 - (1 - q) ^ (n + 1)) / ((n + 1 : ℝ) * q) := by
  have hmul : (n + 1 : ℝ) * q * binomInvSum 0 n q = 1 - (1 - q) ^ (n + 1) := by
    dsimp [binomInvSum]; rw [Finset.mul_sum]
    have h_term : ∀ k ∈ Finset.range (n + 1), (n + 1 : ℝ) * q *
          ((Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / (((0 : ℕ) : ℝ) + 1 + (k : ℝ))) =
        (Nat.choose (n + 1) (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ ((n + 1) - (k + 1)) := by
      intro k _
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hchoose : (n + 1 : ℝ) * (Nat.choose n k : ℝ) =
          (Nat.choose (n + 1) (k + 1) : ℝ) * (k + 1 : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_zero, zero_add]
      calc (n + 1 : ℝ) * q * ((Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / (1 + k))
          = ((n + 1 : ℝ) * (Nat.choose n k : ℝ)) / ((k : ℝ) + 1) * (q * q ^ k) *
              (1 - q) ^ (n - k) := by ring
        _ = _ := by rw [hchoose, mul_div_cancel_right₀ _ hk1, ← pow_succ']
    rw [Finset.sum_congr rfl h_term]
    have hbin : (q + (1 - q)) ^ (n + 1) = ∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : ℝ) * q ^ k * (1 - q) ^ ((n + 1) - k) := by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_range_succ' (fun k ↦
      (Nat.choose (n + 1) k : ℝ) * q ^ k * (1 - q) ^ (n + 1 - k))] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      add_sub_cancel, one_pow] at hbin
    linarith
  exact (eq_div_iff (mul_ne_zero (by positivity) hq)).mpr (by rw [mul_comm]; exact hmul)

private theorem integral_inv_add_sum_indicator_le_binomInvSum {κ 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {X : κ → 𝒳 → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (s : Finset κ) (hX_bin : ∀ k ∈ s, ∀ x, X k x = 0 ∨ X k x = 1)
    (hX_prob : ∀ k ∈ s, q ≤ μ.real {x | X k x = 1}) :
    ∀ m : ℕ, ∫ x, ((m : ℝ) + 1 + ∑ k ∈ s, X k x)⁻¹ ∂μ ≤ binomInvSum m (#s) q := by
  classical
  have hprob : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  induction s using Finset.induction with
  | empty => intro m; simp [binomInvSum]
  | insert a s ha ih =>
    intro m
    have hS_nonneg : ∀ x, 0 ≤ ∑ k ∈ s, X k x := fun x ↦ Finset.sum_nonneg fun k hk ↦ by
      rcases hX_bin k (Finset.mem_insert_of_mem hk) x with h0 | h1 <;> linarith
    have hS_meas : Measurable (fun x ↦ ∑ k ∈ s, X k x) :=
      Finset.measurable_fun_sum _ fun k _ ↦ hX_meas k
    have hind_aS : IndepFun (X a) (fun x ↦ ∑ k ∈ s, X k x) μ := by
      have hind := hX_indep.indepFun_set {a} (s : Set κ)
        (Set.disjoint_singleton_left.mpr ha) hX_meas
      rw [show (fun x ↦ ∑ k ∈ s, X k x) =
          (fun g : (↥(s : Set κ) → ℝ) ↦ ∑ j ∈ s.attach, g ⟨j.1, j.2⟩) ∘
            (fun x (j : ↥(s : Set κ)) ↦ X j.1 x) by
        ext x; exact (Finset.sum_attach s fun k ↦ X k x).symm]
      exact hind.comp (measurable_pi_apply (⟨a, Set.mem_singleton a⟩ : ↥({a} : Set κ)))
        (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply (⟨j.1, j.2⟩ : ↥(s : Set κ)))
    let I₁ : 𝒳 → ℝ := fun x ↦ if X a x = 1 then 1 else 0
    let F : ℕ → 𝒳 → ℝ := fun c x ↦ ((c : ℝ) + 1 + ∑ k ∈ s, X k x)⁻¹
    have hI₁_meas : Measurable I₁ := Measurable.ite
      (measurableSet_eq_fun (hX_meas a) measurable_const) measurable_const measurable_const
    have hF_meas (c : ℕ) : Measurable (F c) := (measurable_const.add hS_meas).inv
    have hI₁_int : Integrable I₁ μ := Integrable.of_bound hI₁_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp [I₁]; split_ifs <;> norm_num)
    have hF_int (c : ℕ) : Integrable (F c) μ := Integrable.of_bound
      (hF_meas c).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        have h1 : (1 : ℝ) ≤ (c : ℝ) + 1 + ∑ k ∈ s, X k x := by
          linarith [hS_nonneg x, Nat.cast_nonneg (α := ℝ) c]
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ h1)
    have hind_diff : IndepFun I₁ (fun x ↦ F (m + 1) x - F m x) μ :=
      hind_aS.comp (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const)
        ((measurable_const.add measurable_id).inv.sub (measurable_const.add measurable_id).inv)
    have h_pt : (fun x ↦ ((m : ℝ) + 1 + ∑ k ∈ insert a s, X k x)⁻¹) =
        fun x ↦ I₁ x * (F (m + 1) x - F m x) + F m x := by
      ext x; rw [Finset.sum_insert ha]
      rcases hX_bin a (Finset.mem_insert_self a s) x with ha0 | ha1
      · simp [I₁, F, ha0]
      · simp only [I₁, F, ha1, ↓reduceIte, one_mul, sub_add_cancel]; push_cast; ring
    have h_int_prod : Integrable (fun x ↦ I₁ x * (F (m + 1) x - F m x)) μ :=
      hind_diff.integrable_mul hI₁_int ((hF_int (m + 1)).sub (hF_int m))
    rw [h_pt, integral_add h_int_prod (hF_int m),
      hind_diff.integral_fun_mul_eq_mul_integral hI₁_int.aestronglyMeasurable
        ((hF_meas (m + 1)).sub (hF_meas m)).aestronglyMeasurable,
      integral_sub (hF_int (m + 1)) (hF_int m)]
    have hI₁_eq : ∫ x, I₁ x ∂μ = μ.real {x | X a x = 1} := by
      have h_ind : I₁ = {x | X a x = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [I₁, Set.indicator]
      rw [h_ind, integral_indicator (measurableSet_eq_fun (hX_meas a) measurable_const),
        setIntegral_const, smul_eq_mul, mul_one]
    have hF_mono : ∫ x, F (m + 1) x ∂μ ≤ ∫ x, F m x ∂μ := integral_mono (hF_int (m + 1))
      (hF_int m) fun x ↦ inv_anti₀ (by linarith [hS_nonneg x, Nat.cast_nonneg (α := ℝ) m])
        (by push_cast; linarith)
    have h_swap : (∫ x, I₁ x ∂μ) * (∫ x, F (m + 1) x ∂μ - ∫ x, F m x ∂μ) + ∫ x, F m x ∂μ ≤
        q * (∫ x, F (m + 1) x ∂μ) + (1 - q) * (∫ x, F m x ∂μ) := by
      rw [hI₁_eq]; nlinarith [hX_prob a (Finset.mem_insert_self a s), hF_mono]
    rw [Finset.card_insert_of_notMem ha, binomInvSum_succ]
    exact h_swap.trans (add_le_add
      (mul_le_mul_of_nonneg_left
        (ih (fun k hk ↦ hX_bin k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ hX_prob k (Finset.mem_insert_of_mem hk)) (m + 1)) hq_pos.le)
      (mul_le_mul_of_nonneg_left
        (ih (fun k hk ↦ hX_bin k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ hX_prob k (Finset.mem_insert_of_mem hk)) m) (sub_nonneg.mpr hq_le)))

/-- **Guo (2009) binomial inverse-moment inequality**: for independent `{0, 1}`-valued random
variables `X k` with `q ≤ μ.real {x | X k x = 1}` for all `k ∈ s` (`0 < q ≤ 1`),
`∫ x, (1 + ∑ k ∈ s, X k x)⁻¹ ∂μ ≤ (1 - (1 - q) ^ (#s + 1)) / ((#s + 1 : ℝ) * q)`. -/
theorem integral_inv_one_add_sum_indicator_le {κ 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {X : κ → 𝒳 → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (s : Finset κ) (hX_bin : ∀ k ∈ s, ∀ x, X k x = 0 ∨ X k x = 1)
    (hX_prob : ∀ k ∈ s, q ≤ μ.real {x | X k x = 1}) :
    ∫ x, (1 + ∑ k ∈ s, X k x)⁻¹ ∂μ ≤ (1 - (1 - q) ^ (#s + 1)) / ((#s + 1 : ℝ) * q) := by
  have h := integral_inv_add_sum_indicator_le_binomInvSum hX_meas hX_indep hq_pos hq_le s
    hX_bin hX_prob 0
  simp only [Nat.cast_zero, zero_add] at h
  exact h.trans_eq (binomInvSum_zero_eq (#s) hq_pos.ne')

/-- Upper bound `∫ x, (1 + ∑ k ∈ s, X k x)⁻¹ ∂μ ≤ 1 / ((#s + 1 : ℝ) * q)`. -/
theorem integral_inv_one_add_sum_indicator_le_div {κ 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {X : κ → 𝒳 → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (s : Finset κ) (hX_bin : ∀ k ∈ s, ∀ x, X k x = 0 ∨ X k x = 1)
    (hX_prob : ∀ k ∈ s, q ≤ μ.real {x | X k x = 1}) :
    ∫ x, (1 + ∑ k ∈ s, X k x)⁻¹ ∂μ ≤ 1 / ((#s + 1 : ℝ) * q) := by
  refine (integral_inv_one_add_sum_indicator_le hX_meas hX_indep hq_pos hq_le s hX_bin
    hX_prob).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith [pow_nonneg (sub_nonneg.mpr hq_le) (#s + 1)]

/-- Expected inverse leave-one-out Storey null-count bound:
`E[(storeyLeaveOneOutNullCount γ i P)⁻¹] ≤ 1 / #(Statistics.trueNulls H μ)`. -/
theorem integral_inv_storeyLeaveOneOutNullCount_le [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ j, Measurable (P j))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j))
    {i : ι} (hi : i ∈ Statistics.trueNulls H μ) :
    ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ ≤
      1 / (#(Statistics.trueNulls H μ) : ℝ) := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  let s : Finset ι := (Statistics.trueNulls H μ).erase i
  let X : ι → 𝒳 → ℝ := fun j x ↦ if γ < P j x then 1 else 0
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ measurable_gt_ite_real γ (hP_meas j)
  have hX_indep : iIndepFun X μ := hP_indep.comp (fun _ u ↦ if γ < u then (1 : ℝ) else 0)
    fun _ ↦ measurable_gt_ite_real γ measurable_id
  have hX_bin : ∀ j ∈ s, ∀ x, X j x = 0 ∨ X j x = 1 := fun j _ x ↦ by
    simp only [X]; split_ifs <;> simp
  have hX_prob : ∀ j ∈ s, 1 - γ ≤ μ.real {x | X j x = 1} := fun j hj ↦ by
    have hset : {x | X j x = 1} = {x | P j x ≤ γ}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, X]
      split_ifs with hlt <;> [simp [hlt]; simp [not_lt.mp hlt]]
    rw [hset, measureReal_compl (measurableSet_le (hP_meas j) measurable_const), probReal_univ]
    linarith [(hP_unif j (Finset.erase_subset _ _ hj)).measureReal_le_of_nonneg hγ.1.le]
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h_guo := integral_inv_one_add_sum_indicator_le_div hX_meas hX_indep h1γ_pos
    (by linarith [hγ.1]) s hX_bin hX_prob
  have hs_sub : s ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ _)
  have h_pt_le : ∀ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ≤
      (1 - γ) * (1 + ∑ j ∈ s, X j x)⁻¹ := fun x ↦ by
    rw [storeyLeaveOneOutNullCount_def, inv_div, ← div_eq_mul_inv]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ X j x) hs_sub
      fun _ _ _ ↦ by dsimp [X]; split_ifs <;> norm_num
    have hden_pos : 0 < 1 + ∑ j ∈ s, X j x := by
      linarith [Finset.sum_nonneg fun j hj ↦ show 0 ≤ X j x by
        rcases hX_bin j hj x with h0 | h1 <;> linarith]
    exact div_le_div_of_nonneg_left h1γ_pos.le hden_pos (by linarith)
  have h_int_lhs : Integrable (fun x ↦ (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹) μ := by
    refine Integrable.of_bound
      (measurable_storeyLeaveOneOutNullCount γ i hP_meas).inv.aestronglyMeasurable
      (1 - γ) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (storeyLeaveOneOutNullCount_pos hγ.2 i _).le),
      storeyLeaveOneOutNullCount_def, inv_div]
    have h0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, if γ < P j x then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    exact div_le_self h1γ_pos.le (by linarith)
  have h_int_rhs : Integrable (fun x ↦ (1 + ∑ j ∈ s, X j x)⁻¹) μ := by
    have hm : Measurable fun x ↦ (1 + ∑ j ∈ s, X j x)⁻¹ :=
      (measurable_const.add (Finset.measurable_fun_sum _ fun j _ ↦ hX_meas j)).inv
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    have hden : (1 : ℝ) ≤ 1 + ∑ j ∈ s, X j x := by
      linarith [Finset.sum_nonneg fun j hj ↦ show 0 ≤ X j x by
        rcases hX_bin j hj x with h0 | h1 <;> linarith]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]; exact inv_le_one_of_one_le₀ hden
  have hcard : (#s + 1 : ℝ) = (#(Statistics.trueNulls H μ) : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hi
  have hm0_pos : (0 : ℝ) < (#(Statistics.trueNulls H μ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  calc ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ
      ≤ ∫ x, (1 - γ) * (1 + ∑ j ∈ s, X j x)⁻¹ ∂μ :=
          integral_mono h_int_lhs (h_int_rhs.const_mul _) h_pt_le
    _ = (1 - γ) * ∫ x, (1 + ∑ j ∈ s, X j x)⁻¹ ∂μ := integral_const_mul _ _
    _ ≤ (1 - γ) * (1 / ((#s + 1 : ℝ) * (1 - γ))) := mul_le_mul_of_nonneg_left h_guo h1γ_pos.le
    _ = 1 / (#(Statistics.trueNulls H μ) : ℝ) := by
          rw [hcard]; field_simp [h1γ_pos.ne', hm0_pos.ne']

/-- Expected rejection indicator bound against the leave-one-out Storey null-count estimator:
`E[I{P_i ≤ β / \widehat{m}_0^{(-i)}}] ≤ β / #(trueNulls H μ)` for `β ≥ 0` and
`i ∈ trueNulls H μ`. -/
theorem integral_indicator_le_div_storeyLeaveOneOut [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ β : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j))
    {i : ι} (hi : i ∈ Statistics.trueNulls H μ) :
    ∫ x, {y | P i y ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j y)}.indicator
        (fun _ ↦ (1 : ℝ)) x ∂μ ≤
      β / (#(Statistics.trueNulls H μ) : ℝ) := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  let N : 𝒳 → ℕ := fun x ↦ ∑ j ∈ Finset.univ.erase i, if γ < P j x then 1 else 0
  let c : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (1 - γ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have h_loo_eq : ∀ x, storeyLeaveOneOutNullCount γ i (fun j ↦ P j x) = c (N x) := fun x ↦ by
    rw [storeyLeaveOneOutNullCount_def]; congr 2; dsimp [N]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hN_le : ∀ x, N x ≤ Fintype.card ι := fun x ↦
    (Finset.sum_le_sum fun _ _ ↦ show (if γ < P _ x then 1 else 0) ≤ 1 by
      split_ifs <;> omega).trans (by simp)
  have hN_meas : Measurable N :=
    Finset.measurable_fun_sum _ fun j _ ↦ measurable_gt_ite_nat γ (hP_meas j)
  have hind_PN : IndepFun (P i) N μ := by
    have hind := hP_indep.indepFun_set {i} {j | j ≠ i}
      (Set.disjoint_singleton_left.mpr fun h ↦ h rfl) hP_meas
    rw [show N = (fun q : ({j : ι | j ≠ i} → ℝ) ↦
          ∑ j ∈ (Finset.univ.erase i).attach,
            if γ < q ⟨j.1, (Finset.mem_erase.mp j.2).1⟩ then (1 : ℕ) else 0) ∘
        (fun x (j : {j : ι | j ≠ i}) ↦ P j.1 x) by
      ext x; exact (Finset.sum_attach (Finset.univ.erase i) _).symm]
    exact hind.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
      (Finset.measurable_fun_sum _ fun j _ ↦ measurable_gt_ite_nat γ (measurable_pi_apply _))
  have hE_meas : MeasurableSet
      {x | P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} :=
    measurableSet_le (hP_meas i)
      (measurable_const.div (measurable_storeyLeaveOneOutNullCount γ i hP_meas))
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have h_part : {x | P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} =
      ⋃ k ∈ Finset.range (Fintype.card ι + 1), ({x | P i x ≤ β / c k} ∩ {x | N x = k}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨N x, Nat.lt_succ_of_le (hN_le x), by rwa [← h_loo_eq x], rfl⟩,
      fun ⟨k, _, hle, hk⟩ ↦ by rw [h_loo_eq x, hk]; exact hle⟩
  have h_disj : (Finset.range (Fintype.card ι + 1) : Set ℕ).PairwiseDisjoint
      fun k ↦ {x | P i x ≤ β / c k} ∩ {x | N x = k} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ hne (hx1.symm.trans hx2)
  rw [h_part, measureReal_biUnion_finset h_disj fun k _ ↦
    (measurableSet_le (hP_meas i) measurable_const).inter
      (measurableSet_eq_fun hN_meas measurable_const)]
  have h_term_le : ∀ k ∈ Finset.range (Fintype.card ι + 1),
      μ.real ({x | P i x ≤ β / c k} ∩ {x | N x = k}) ≤
        β * (c k)⁻¹ * μ.real {x | N x = k} := fun k _ ↦ by
    have hind_meas : μ ({x | P i x ≤ β / c k} ∩ {x | N x = k}) =
        μ {x | P i x ≤ β / c k} * μ {x | N x = k} :=
      hind_PN.measure_inter_preimage_eq_mul (Set.Iic (β / c k)) ({k} : Set ℕ)
        measurableSet_Iic (measurableSet_singleton k)
    rw [Measure.real, hind_meas, ENNReal.toReal_mul]
    have h_su : μ.real {x | P i x ≤ β / c k} ≤ β * (c k)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (hP_unif i hi).measureReal_le_of_nonneg (div_nonneg hβ (hc_pos k).le)
    exact mul_le_mul_of_nonneg_right h_su MeasureTheory.measureReal_nonneg
  have h_sum_inv : ∑ k ∈ Finset.range (Fintype.card ι + 1), (c k)⁻¹ * μ.real {x | N x = k} =
      ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ := by
    have h_pt : (fun x ↦ (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹) =
        fun x ↦ ∑ k ∈ Finset.range (Fintype.card ι + 1),
          {y | N y = k}.indicator (fun _ ↦ (c k)⁻¹) x := by
      ext x; rw [h_loo_eq x, Finset.sum_eq_single (N x)]
      · simp [Set.indicator]
      · intro k _ hkne; simp [Set.indicator, hkne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN_le x))) hnot
    rw [h_pt, MeasureTheory.integral_finsetSum _ fun k _ ↦
      (integrable_const (c k)⁻¹).indicator (measurableSet_eq_fun hN_meas measurable_const)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator (measurableSet_eq_fun hN_meas measurable_const), setIntegral_const,
        smul_eq_mul, mul_comm]
  calc ∑ k ∈ Finset.range (Fintype.card ι + 1), μ.real ({x | P i x ≤ β / c k} ∩ {x | N x = k})
      ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1), β * (c k)⁻¹ * μ.real {x | N x = k} :=
          Finset.sum_le_sum h_term_le
    _ = β * ∑ k ∈ Finset.range (Fintype.card ι + 1), (c k)⁻¹ * μ.real {x | N x = k} := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = β * ∫ x, (storeyLeaveOneOutNullCount γ i (fun j ↦ P j x))⁻¹ ∂μ := by rw [h_sum_inv]
    _ ≤ β * (1 / (#(Statistics.trueNulls H μ) : ℝ)) := mul_le_mul_of_nonneg_left
          (integral_inv_storeyLeaveOneOutNullCount_le H hγ hP_meas hP_indep hP_unif hi) hβ
    _ = β / (#(Statistics.trueNulls H μ) : ℝ) := by ring

/-- Measure-theoretic version of `integral_indicator_le_div_storeyLeaveOneOut`:
`μ.real {x | P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} ≤ β / #trueNulls`. -/
theorem measureReal_le_div_storeyLeaveOneOut [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ β : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j))
    {i : ι} (hi : i ∈ Statistics.trueNulls H μ) :
    μ.real {x | P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} ≤
      β / (#(Statistics.trueNulls H μ) : ℝ) := by
  have hE_meas : MeasurableSet
      {x | P i x ≤ β / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} :=
    measurableSet_le (hP_meas i)
      (measurable_const.div (measurable_storeyLeaveOneOutNullCount γ i hP_meas))
  have h := integral_indicator_le_div_storeyLeaveOneOut H hγ hβ hP_meas hP_indep hP_unif hi
  rwa [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one] at h

/-- **Adaptive Bonferroni PFER control**: for `γ ∈ (0, 1)`, `0 ≤ α`, mutually
independent measurable `p`-values that are super-uniform on `Statistics.trueNulls H μ`, the
adaptive Bonferroni procedure controls `pfer` at level `α`. -/
theorem adaptiveBonferroni_pfer_le [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {γ α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) :
    pfer H μ (fun x ↦ adaptiveBonferroniRejectionSet γ α (fun j ↦ P j x)) ≤ α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  have hS_meas : ∀ i ∈ Statistics.trueNulls H μ,
      MeasurableSet {x | i ∈ adaptiveBonferroniRejectionSet γ α (fun j ↦ P j x)} := fun i _ ↦ by
    rw [show {x | i ∈ adaptiveBonferroniRejectionSet γ α (fun j ↦ P j x)} =
        {x | P i x ≤ α / storeyNullCount γ (fun j ↦ P j x)} by ext x; simp]
    exact measurableSet_le (hP_meas i)
      (measurable_const.div (measurable_storeyNullCount γ hP_meas))
  rw [pfer_eq_sum_measureReal H _ hS_meas]
  by_cases hm0 : #(Statistics.trueNulls H μ) = 0
  · simp [Finset.card_eq_zero.mp hm0, hα]
  · have hm0_pos : (0 : ℝ) < (#(Statistics.trueNulls H μ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    calc ∑ i ∈ Statistics.trueNulls H μ,
          μ.real {x | i ∈ adaptiveBonferroniRejectionSet γ α (fun j ↦ P j x)}
        ≤ ∑ i ∈ Statistics.trueNulls H μ,
            μ.real {x | P i x ≤ α / storeyLeaveOneOutNullCount γ i (fun j ↦ P j x)} :=
          Finset.sum_le_sum fun i _ ↦ measureReal_mono fun x hx ↦ by
            simp only [Set.mem_ofPred_eq, mem_adaptiveBonferroniRejectionSet_iff] at hx ⊢
            exact hx.trans (div_le_div_of_nonneg_left hα
              (storeyLeaveOneOutNullCount_pos hγ.2 i _)
              (storeyLeaveOneOutNullCount_le_storeyNullCount hγ.2 i _))
      _ ≤ ∑ _ ∈ Statistics.trueNulls H μ, α / (#(Statistics.trueNulls H μ) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦
            measureReal_le_div_storeyLeaveOneOut H hγ hα hP_meas hP_indep hP_unif hi
      _ = α := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm0_pos.ne']

end AdaptiveBonferroni

/-! ### Non-vacuity witness on `Statistics.bhUniformWitnessMeasure` -/

section Witness

/-- Concrete `[Nontrivial]` witness on `Statistics.bhUniformWitnessMeasure` (`Fin 2 → ℝ`)
verifying that the hypotheses of `bonferroni_pfer_le` and `adaptiveBonferroni_pfer_le` hold
simultaneously (with one true null and one false null, `γ = 1 / 2`, `α = 1 / 4`). -/
theorem baseProcedures_nonvacuity_witness :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦
      if i = 0 then {Statistics.bhUniformWitnessMeasure} else ∅
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    (Nontrivial (Fin 2)) ∧ (∀ i, Measurable (P i)) ∧
      iIndepFun P Statistics.bhUniformWitnessMeasure ∧
      (∀ i ∈ Statistics.trueNulls H Statistics.bhUniformWitnessMeasure,
        IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i)) ∧
      pfer H Statistics.bhUniformWitnessMeasure
          (fun x ↦ bonferroniRejectionSet (1 / 4 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) ∧
      pfer H Statistics.bhUniformWitnessMeasure
          (fun x ↦ adaptiveBonferroniRejectionSet (1 / 2 : ℝ) (1 / 4 : ℝ) (fun i ↦ P i x)) ≤
        (1 / 4 : ℝ) := by
  intro H P
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind := Statistics.bhUniformWitness_iIndepFun
  have hunif : ∀ i ∈ Statistics.trueNulls H Statistics.bhUniformWitnessMeasure,
      IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i) :=
    fun i _ u hu ↦ (Statistics.bhUniformWitness_marginal i ⟨hu.1.le, hu.2.le⟩).le
  exact ⟨inferInstance, hmeas, hind, hunif,
    bonferroni_pfer_le H (α := 1 / 4) (by norm_num) (fun i _ ↦ hmeas i) hunif,
    adaptiveBonferroni_pfer_le H (γ := 1 / 2) (α := 1 / 4)
      ⟨by norm_num, by norm_num⟩ (by norm_num) hmeas hind hunif⟩

end Witness

end Papers.arxiv_1812_00258
