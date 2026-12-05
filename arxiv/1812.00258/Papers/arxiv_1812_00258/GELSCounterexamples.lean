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

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Remark 3.6 (`\label{REM_LOSE_FDR}`) and Counterexamples for Examples 3.2 and 3.4

This module formalizes Remark 3.6 (`\label{REM_LOSE_FDR}`) and counterexamples documenting three
statement discrepancies in Section 3 and Section 9.3 of Wenge Guo, Gavin Lynch, and Joseph P.
Romano, *"A New Approach for Large Scale Multiple Testing with Application to FDR Control for
Graphically Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **Remark 3.6 (`\label{REM_LOSE_FDR}`, Necessity of Condition C2)**:
   - `remLoseFdrBase`, `remLoseFdrBase_pfer_le`, `remLoseFdrBase_pfer_eq_of_le_one`: the base
     two-hypothesis sequential procedure controls PFER at every `α ≥ 0` (with equality for
     `0 ≤ α ≤ 1`).
   - `remLoseFdr_c1_c3`: the binary decomposition `remLoseFdrL1`, `remLoseFdrL2` satisfies
     Conditions C1 and C3.
   - `remLoseFdr_fdr_eq`: for `0 < α < 1 / 2`, the resulting GELS procedure with
     `W(r) = 1 / max r 1` has `FDR = α * (4 * α + 1) / ((1 + 2 * α) * (1 + α)) > α`.
   - `remLoseFdr_c2_erratum` and `remLoseFdr_no_gelsDecomposition`: shows that
     `E[L₂(α)] = α / (1 + α) * min α 1 ≤ α / 2` for all `α > 0` (with `E[L₂(2)] = 2 / 3 ≠ 4 / 3`),
     while every valid pair still obeys `1 ≤ c₁`, `1 / 2 ≤ c₂`, `3 / 2 ≤ c₁ + c₂`, and rules out
     any `GELSDecomposition` altogether.
2. **Example 3.2 Condition C3 counterexamples**:
   - `example32_c3_counterexample`: on a concrete `Fin 2` super-uniform independent product
     measure `ex32Measure`, Condition C3 fails for `E(β) = {x | x 0 ≤ β / m̂₀^{(-0)}(x)}`
     within `(0, 1)` (`β₁ = 2 / 5` to `β₂ = 4 / 5`, conditional expectation drops from `1 / 2`
     to `1 / 4`).
   - `example32_c3_uniform_counterexample`: on i.i.d. uniform `[0, 1]` `p`-values
     (`Statistics.bhUniformWitnessMeasure`), Condition C3 fails across `β₁ = 2`, `β₂ = 101 / 50`
     (conditional expectation drops from `1 / 150` to `2 / 301`).
3. **Example 3.4 Eq. (7) and Eq. (8) counterexamples**:
   - `example34_eq7_counterexample`: Eq. (7) (`∑ L_J ≥ V I{V ≥ k}`) fails for `k ≥ 2`
     since `1 / (k - 1)! < k` (at `k = 2, m = 2`, `1 < 2`).
   - `example34_eq8_kfdr_counterexample`: the unadjusted Eq. (8) critical constants yield
     `2`-FDR equal to `2 * α > α` on `Statistics.bhUniformWitnessMeasure` for `0 < α < 1 / 2`.

## Main declarations

- `Papers.arxiv_1812_00258.remLoseFdrBase`, `Papers.arxiv_1812_00258.remLoseFdr_c1_c3`,
  `Papers.arxiv_1812_00258.remLoseFdr_fdr_eq`,
  `Papers.arxiv_1812_00258.remLoseFdr_c2_erratum`,
  `Papers.arxiv_1812_00258.remLoseFdr_no_gelsDecomposition`
- `Papers.arxiv_1812_00258.ex32Measure`,
  `Papers.arxiv_1812_00258.example32_c3_counterexample`,
  `Papers.arxiv_1812_00258.example32_c3_uniform_counterexample`
- `Papers.arxiv_1812_00258.example34_eq7_counterexample`,
  `Papers.arxiv_1812_00258.example34_eq8_kfdr_counterexample`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- Remark 3.6 (`\label{REM_LOSE_FDR}`): `remLoseFdrBase`, `remLoseFdr_c1_c3`, `remLoseFdr_fdr_eq`,
  `remLoseFdr_c2_erratum`, `remLoseFdr_no_gelsDecomposition`.
- Example 3.2 (`\label{EXMP_ADAPT_FDR}`) & Example 3.4 (`\label{EXMP_GENERALIZED_FDR}`,
  Eq. (7) `\label{EQN_KFDR}`, Eq. (8)): counterexamples `example32_c3_counterexample`,
  `example32_c3_uniform_counterexample`, `example34_eq7_counterexample`,
  `example34_eq8_kfdr_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_1812_00258

section Helpers

private lemma indepFun_fin2_zero_one {ν : Fin 2 → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] :
    IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) (Measure.pi ν) :=
  (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
    (show (0 : Fin 2) ≠ 1 by decide)

private lemma pi_fin2_marginal {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin 2) {s : Set ℝ} :
    (Measure.pi ν).real {x : Fin 2 → ℝ | x i ∈ s} = (ν i).real s := by
  let f : Fin 2 → Set ℝ := fun j ↦ if j = i then s else Set.univ
  have hpre : {x : Fin 2 → ℝ | x i ∈ s} = Set.univ.pi f := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    exact ⟨fun hx j ↦ by split_ifs with hji <;> [exact hji ▸ hx; trivial],
      fun hx ↦ by simpa using hx i⟩
  rw [hpre, Measure.real, Measure.real, Measure.pi_pi]
  have hprod : ∏ j : Fin 2, ν j (f j) = ν i s := by
    fin_cases i <;> simp [Fin.prod_univ_two, f, measure_univ]
  rw [hprod]

private lemma pi_fin2_inter_real {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi ν).real {x : Fin 2 → ℝ | x 0 ∈ A ∧ x 1 ∈ B} =
      (ν 0).real A * (ν 1).real B := by
  have hind := indepFun_fin2_zero_one (ν := ν)
  have hset : {x : Fin 2 → ℝ | x 0 ∈ A ∧ x 1 ∈ B} =
      ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' A) ∩ ((fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' B) := rfl
  rw [hset, Measure.real, hind.measure_inter_preimage_eq_mul A B hA hB, ENNReal.toReal_mul]
  have h0 : ((Measure.pi ν) ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' A)).toReal = (ν 0).real A :=
    pi_fin2_marginal (ν := ν) 0 (s := A)
  have h1 : ((Measure.pi ν) ((fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' B)).toReal = (ν 1).real B :=
    pi_fin2_marginal (ν := ν) 1 (s := B)
  rw [h0, h1]

private lemma bhUniform_real_Iic_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Statistics.uniformUnitIntervalMeasure.real (Set.Iic u) = min u 1 := by
  by_cases hu1 : u ≤ 1
  · rw [min_eq_left hu1]
    exact Statistics.uniformUnitIntervalMeasure_real_Iic ⟨hu, hu1⟩
  · push Not at hu1
    rw [min_eq_right hu1.le]
    have h1 : (1 : ℝ) ≤ Statistics.uniformUnitIntervalMeasure.real (Set.Iic u) := by
      rw [← Statistics.uniformUnitIntervalMeasure_real_Iic ⟨zero_le_one, le_rfl⟩]
      exact measureReal_mono (Set.Iic_subset_Iic.mpr hu1.le)
    exact le_antisymm measureReal_le_one h1

private lemma bhUniform_real_Ioi {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Statistics.uniformUnitIntervalMeasure.real (Set.Ioi u) = 1 - u := by
  have hcomp : Set.Ioi u = (Set.Iic u)ᶜ := by ext x; simp
  rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ,
    Statistics.uniformUnitIntervalMeasure_real_Iic hu]

private lemma bhUniform_real_Ioc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    Statistics.uniformUnitIntervalMeasure.real (Set.Ioc a b) = min b 1 - a := by
  have hdiff : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, not_le.mpr h1⟩, fun ⟨h2, h1⟩ ↦ ⟨lt_of_not_ge h1, h2⟩⟩
  rw [hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic,
    bhUniform_real_Iic_of_nonneg (ha.1.trans hab),
    Statistics.uniformUnitIntervalMeasure_real_Iic ha]

private lemma bhUniformWitness_inter_real {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Statistics.bhUniformWitnessMeasure.real {x : Fin 2 → ℝ | x 0 ∈ A ∧ x 1 ∈ B} =
      Statistics.uniformUnitIntervalMeasure.real A *
        Statistics.uniformUnitIntervalMeasure.real B := by
  rw [Statistics.bhUniformWitnessMeasure_def]
  exact pi_fin2_inter_real hA hB

private lemma integral_ite_one {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {P : 𝒳 → Prop} {dec : ∀ x, Decidable (P x)} (hP : MeasurableSet {x | P x}) :
    ∫ x, (@ite _ (P x) (dec x) (1 : ℝ) 0) ∂μ = μ.real {x | P x} := by
  have h_eq : (fun x ↦ @ite _ (P x) (dec x) (1 : ℝ) 0) = {x | P x}.indicator (fun _ ↦ 1) := by
    ext x
    by_cases h : P x
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem h]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, Set.indicator_of_notMem h]
  rw [h_eq, integral_indicator hP, setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_ite_one_eq_measureReal {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {E A : Set 𝒳} {P : 𝒳 → Prop} {dec : ∀ x, Decidable (P x)}
    (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hiff : ∀ x, (x ∈ E ∧ P x) ↔ x ∈ A) :
    (∫ x in E, (@ite _ (P x) (dec x) (1 : ℝ) 0) ∂μ) = μ.real A := by
  have h_ind : E.indicator (fun x ↦ @ite _ (P x) (dec x) (1 : ℝ) 0) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hA_mem : x ∈ A
    · obtain ⟨hxE, hP⟩ := (hiff x).mpr hA_mem
      rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hA_mem]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd hP hn
    · rw [Set.indicator_of_notMem hA_mem]
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE]
        exact ite_eq_right_iff.mpr fun hP ↦ absurd ((hiff x).mp ⟨hxE, hP⟩) hA_mem
      · rw [Set.indicator_of_notMem hxE]
  rw [← integral_indicator hE, h_ind, integral_indicator hA, setIntegral_const, smul_eq_mul,
    mul_one]

end Helpers

/-! ### 1. Remark 3.6: Necessity of Condition C2 -/

section Remark36

/-- Base two-hypothesis sequential rejection set (`\label{REM_LOSE_FDR}`):
for `β ≥ 0`, rejects `0` iff `p 0 ≤ β / (1 + β)` and rejects `1` iff
`p 0 ≤ β / (1 + β) ∧ p 1 ≤ β`; for `β < 0`, rejects `∅`. -/
noncomputable def remLoseFdrBase (β : ℝ) (p : Fin 2 → ℝ) : Finset (Fin 2) :=
  @ite _ (β < 0) (Classical.propDecidable _) ∅
    (@Finset.filter (Fin 2) (fun i ↦ p 0 ≤ β / (1 + β) ∧ (i = 1 → p 1 ≤ β))
      (Classical.decPred _) Finset.univ)

/-- Definitional unfolding of `remLoseFdrBase`. -/
theorem remLoseFdrBase_def (β : ℝ) (p : Fin 2 → ℝ) :
    remLoseFdrBase β p =
      @ite _ (β < 0) (Classical.propDecidable _) ∅
        (@Finset.filter (Fin 2) (fun i ↦ p 0 ≤ β / (1 + β) ∧ (i = 1 → p 1 ≤ β))
          (Classical.decPred _) Finset.univ) := by
  rfl

/-- Membership characterization of `remLoseFdrBase`. -/
@[simp, grind =]
theorem mem_remLoseFdrBase_iff (β : ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    i ∈ remLoseFdrBase β p ↔
      0 ≤ β ∧ p 0 ≤ β / (1 + β) ∧ (i = 1 → p 1 ≤ β) := by
  rw [remLoseFdrBase_def]
  by_cases hβ : β < 0
  · simp [hβ, not_le.mpr hβ]
  · simp only [hβ, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_lt.mp hβ]

private lemma div_one_add_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma remLoseFdrBase_mono_level {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (p : Fin 2 → ℝ) :
    remLoseFdrBase β₁ p ⊆ remLoseFdrBase β₂ p := by
  intro i hi
  rw [mem_remLoseFdrBase_iff] at hi ⊢
  refine ⟨hi.1.trans hβ, hi.2.1.trans (div_one_add_mono_nonneg hi.1 hβ),
    fun hi1 ↦ (hi.2.2 hi1).trans hβ⟩

private lemma remLoseFdrBase_anti_pvalues (β : ℝ) {p q : Fin 2 → ℝ} (hpq : p ≤ q) :
    remLoseFdrBase β q ⊆ remLoseFdrBase β p := by
  intro i hi
  rw [mem_remLoseFdrBase_iff] at hi ⊢
  exact ⟨hi.1, (hpq 0).trans hi.2.1, fun hi1 ↦ (hpq 1).trans (hi.2.2 hi1)⟩

private lemma measurable_remLoseFdrBase (β : ℝ) : Measurable (remLoseFdrBase β) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  by_cases hβ : 0 ≤ β
  · fin_cases i
    · change MeasurableSet {p : Fin 2 → ℝ | (0 : Fin 2) ∈ remLoseFdrBase β p}
      rw [show {p : Fin 2 → ℝ | (0 : Fin 2) ∈ remLoseFdrBase β p} =
          {p : Fin 2 → ℝ | p 0 ≤ β / (1 + β)} from by ext p; simp [hβ]]
      exact measurableSet_le (measurable_pi_apply 0) measurable_const
    · change MeasurableSet {p : Fin 2 → ℝ | (1 : Fin 2) ∈ remLoseFdrBase β p}
      rw [show {p : Fin 2 → ℝ | (1 : Fin 2) ∈ remLoseFdrBase β p} =
          {p : Fin 2 → ℝ | p 0 ≤ β / (1 + β)} ∩ {p : Fin 2 → ℝ | p 1 ≤ β} from by
        ext p; simp [hβ]]
      exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_le (measurable_pi_apply 1) measurable_const)
  · rw [show {p : Fin 2 → ℝ | i ∈ remLoseFdrBase β p} = ∅ from by ext p; simp [hβ]]
    exact MeasurableSet.empty

private lemma measurableSet_mem_remLoseFdrBase (β : ℝ) (i : Fin 2) :
    MeasurableSet {x : Fin 2 → ℝ | i ∈ remLoseFdrBase β x} :=
  measurableSet_setOfPred.mpr ((measurable_finset_iff.mp (measurable_remLoseFdrBase β)) i)

private lemma trueNulls_all_bhUniform :
    Statistics.trueNulls (fun _ : Fin 2 ↦ {Statistics.bhUniformWitnessMeasure})
      Statistics.bhUniformWitnessMeasure = Finset.univ := by
  ext i; simp [Statistics.mem_trueNulls_iff]

/-- Exact PFER formula for `remLoseFdrBase` under `Statistics.bhUniformWitnessMeasure`:
`pfer = α / (1 + α) * (1 + min α 1)` for all `α ≥ 0`. -/
theorem remLoseFdrBase_pfer_eq {α : ℝ} (hα : 0 ≤ α) :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    pfer H Statistics.bhUniformWitnessMeasure (fun x ↦ remLoseFdrBase α x) =
      α / (1 + α) * (1 + min α 1) := by
  intro H
  let μ := Statistics.bhUniformWitnessMeasure
  rw [pfer_eq_sum_measureReal H _ fun i _ ↦ measurableSet_mem_remLoseFdrBase α i,
    show Statistics.trueNulls H μ = Finset.univ from trueNulls_all_bhUniform, Fin.sum_univ_two]
  have hfrac_mem : α / (1 + α) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hm0 : μ.real {x : Fin 2 → ℝ | (0 : Fin 2) ∈ remLoseFdrBase α x} = α / (1 + α) := by
    rw [show {x : Fin 2 → ℝ | (0 : Fin 2) ∈ remLoseFdrBase α x} =
        {x : Fin 2 → ℝ | x 0 ≤ α / (1 + α)} from by ext x; simp [hα]]
    exact Statistics.bhUniformWitness_marginal 0 hfrac_mem
  have hm1 : μ.real {x : Fin 2 → ℝ | (1 : Fin 2) ∈ remLoseFdrBase α x} =
      (α / (1 + α)) * min α 1 := by
    rw [show {x : Fin 2 → ℝ | (1 : Fin 2) ∈ remLoseFdrBase α x} =
        {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (α / (1 + α)) ∧ x 1 ∈ Set.Iic α} from by
      ext x; simp [hα],
      bhUniformWitness_inter_real measurableSet_Iic measurableSet_Iic,
      Statistics.uniformUnitIntervalMeasure_real_Iic hfrac_mem, bhUniform_real_Iic_of_nonneg hα]
  rw [hm0, hm1]
  ring

/-- The base procedure `remLoseFdrBase` controls PFER at level `α` for every `α ≥ 0`. -/
theorem remLoseFdrBase_pfer_le {α : ℝ} (hα : 0 ≤ α) :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    pfer H Statistics.bhUniformWitnessMeasure (fun x ↦ remLoseFdrBase α x) ≤ α := by
  intro H
  rw [remLoseFdrBase_pfer_eq hα]
  by_cases hα1 : α ≤ 1
  · rw [min_eq_left hα1, div_mul_cancel₀ _ (by positivity)]
  · push Not at hα1
    rw [min_eq_right hα1.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- For `0 ≤ α ≤ 1`, `remLoseFdrBase` achieves exact PFER `α` under
`Statistics.bhUniformWitnessMeasure`. -/
theorem remLoseFdrBase_pfer_eq_of_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    pfer H Statistics.bhUniformWitnessMeasure (fun x ↦ remLoseFdrBase α x) = α := by
  intro H
  rw [remLoseFdrBase_pfer_eq hα₀, min_eq_left hα₁, div_mul_cancel₀ _ (by positivity)]

/-- First binary error component `L₁(β) = I{P₁ ≤ β / (1 + max β 0)}` (`\label{REM_LOSE_FDR}`). -/
noncomputable def remLoseFdrL1 (β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  @ite _ (x 0 ≤ β / (1 + max β 0)) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `remLoseFdrL1`. -/
theorem remLoseFdrL1_def (β : ℝ) (x : Fin 2 → ℝ) :
    remLoseFdrL1 β x = @ite _ (x 0 ≤ β / (1 + max β 0)) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Second binary error component `L₂(β) = I{P₁ ≤ β / (1 + max β 0), P₂ ≤ β}`
(`\label{REM_LOSE_FDR}`). -/
noncomputable def remLoseFdrL2 (β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  @ite _ (x 0 ≤ β / (1 + max β 0) ∧ x 1 ≤ β) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `remLoseFdrL2`. -/
theorem remLoseFdrL2_def (β : ℝ) (x : Fin 2 → ℝ) :
    remLoseFdrL2 β x =
      @ite _ (x 0 ≤ β / (1 + max β 0) ∧ x 1 ≤ β) (Classical.propDecidable _) 1 0 := by
  rfl

/-- **Sequential base Conditions C1 and C3** (`\label{REM_LOSE_FDR}`): `remLoseFdrL1` and
`remLoseFdrL2` satisfy Condition C1 (`falseDiscoveries ≤ L₁ + L₂`) and Condition C3
(`IsPositiveDependentError`). -/
theorem remLoseFdr_c1_c3 :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    let μ := Statistics.bhUniformWitnessMeasure
    (∀ β > (0 : ℝ), ∀ x : Fin 2 → ℝ,
      (Statistics.falseDiscoveries H μ (remLoseFdrBase β x) : ℝ) ≤
        remLoseFdrL1 β x + remLoseFdrL2 β x) ∧
    IsPositiveDependentError μ (fun i x ↦ x i)
      (fun β ↦ {x : Fin 2 → ℝ | x 0 ≤ β / (1 + max β 0)}) ∧
    IsPositiveDependentError μ (fun i x ↦ x i)
      (fun β ↦ {x : Fin 2 → ℝ | x 0 ≤ β / (1 + max β 0) ∧ x 1 ≤ β}) := by
  intro H μ
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ x
    have hfd : Statistics.falseDiscoveries H μ (remLoseFdrBase β x) =
        #(remLoseFdrBase β x) := by
      rw [Statistics.falseDiscoveries_def, trueNulls_all_bhUniform, Finset.inter_univ]
    have hcard : #(remLoseFdrBase β x) =
        (if (0 : Fin 2) ∈ remLoseFdrBase β x then 1 else 0) +
          (if (1 : Fin 2) ∈ remLoseFdrBase β x then 1 else 0) := by
      classical
      have hsum : ∑ i : Fin 2, (if i ∈ remLoseFdrBase β x then 1 else 0) =
          #(remLoseFdrBase β x) := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← hsum, Fin.sum_univ_two]
    rw [hfd, hcard, Nat.cast_add]
    have hmax : max β 0 = β := max_eq_left hβ.le
    simp only [remLoseFdrL1_def, remLoseFdrL2_def, hmax, mem_remLoseFdrBase_iff, hβ.le, true_and]
    by_cases h0 : x 0 ≤ β / (1 + β) <;> by_cases h1 : x 1 ≤ β <;> simp [h0, h1]
  · have ht_mono : ∀ i ∈ ({0} : Set (Fin 2)),
        MonotoneOn (fun β : ℝ ↦ β / (1 + max β 0)) (Set.Ioi 0) := by
      intro _ _ a ha b hb hab
      dsimp only
      rw [max_eq_left (Set.mem_Ioi.mp ha).le, max_eq_left (Set.mem_Ioi.mp hb).le]
      exact div_one_add_mono_nonneg (Set.mem_Ioi.mp ha).le hab
    rw [show (fun β ↦ {x : Fin 2 → ℝ | x 0 ≤ β / (1 + max β 0)}) =
        fun β ↦ {x : Fin 2 → ℝ | ∀ i ∈ ({0} : Set (Fin 2)), x i ≤ β / (1 + max β 0)} from by
      ext β x; simp]
    exact isPositiveDependentError_iInter_of_iIndepFun (fun i ↦ measurable_pi_apply i)
      Statistics.bhUniformWitness_iIndepFun ({0} : Set (Fin 2)) ht_mono
  · have ht_mono : ∀ i ∈ (Set.univ : Set (Fin 2)),
        MonotoneOn (fun β : ℝ ↦ if i = 0 then β / (1 + max β 0) else β) (Set.Ioi 0) := by
      intro i _ a ha b hb hab
      fin_cases i
      · dsimp only
        rw [max_eq_left (Set.mem_Ioi.mp ha).le, max_eq_left (Set.mem_Ioi.mp hb).le]
        exact div_one_add_mono_nonneg (Set.mem_Ioi.mp ha).le hab
      · dsimp only
        exact hab
    rw [show (fun β ↦ {x : Fin 2 → ℝ | x 0 ≤ β / (1 + max β 0) ∧ x 1 ≤ β}) =
        fun β ↦ {x : Fin 2 → ℝ | ∀ i ∈ (Set.univ : Set (Fin 2)),
          x i ≤ (if i = 0 then β / (1 + max β 0) else β)} from by
      ext β x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
      exact ⟨fun hx i ↦ by fin_cases i <;> simp [hx.1, hx.2],
        fun hx ↦ ⟨by simpa using hx 0, by simpa using hx 1⟩⟩]
    exact isPositiveDependentError_iInter_of_iIndepFun (fun i ↦ measurable_pi_apply i)
      Statistics.bhUniformWitness_iIndepFun Set.univ ht_mono

private lemma remLoseFdr_gelsCount_eq_two_iff {α : ℝ} (hα : 0 < α) (x : Fin 2 → ℝ) :
    gelsCount 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α = 2 ↔
      x 0 ≤ 2 * α / (1 + 2 * α) ∧ x 1 ≤ 2 * α := by
  have hW2 : α / (1 / max ((2 : ℕ) : ℝ) 1) = 2 * α := by
    rw [Nat.cast_ofNat, max_eq_left (by norm_num : (1 : ℝ) ≤ 2), one_div, div_inv_eq_mul,
      mul_comm]
  constructor
  · intro hR
    have hle := gelsCount_le_base 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α
    rw [hR, hW2] at hle
    have huniv : remLoseFdrBase (2 * α) x = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hle)
    have h1mem : (1 : Fin 2) ∈ remLoseFdrBase (2 * α) x := huniv ▸ Finset.mem_univ 1
    rw [mem_remLoseFdrBase_iff] at h1mem
    exact ⟨h1mem.2.1, h1mem.2.2 rfl⟩
  · rintro ⟨hx0, hx1⟩
    refine le_antisymm (gelsCount_le _ _ _ _) (le_gelsCount_of_le _ _ _ _ le_rfl ?_)
    rw [hW2, show remLoseFdrBase (2 * α) x = Finset.univ from by
      ext i; fin_cases i <;> simp [mem_remLoseFdrBase_iff, hα.le, hx0, hx1]]
    simp

private lemma remLoseFdr_gelsCount_eq_one_iff {α : ℝ} (hα : 0 < α) (x : Fin 2 → ℝ) :
    gelsCount 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α = 1 ↔
      x 0 ≤ α / (1 + α) ∧ 2 * α < x 1 := by
  have hW1 : α / (1 / max ((1 : ℕ) : ℝ) 1) = α := by simp
  have hle_frac : α / (1 + α) ≤ 2 * α / (1 + 2 * α) :=
    div_one_add_mono_nonneg hα.le (by linarith)
  constructor
  · intro hR
    have hle := gelsCount_le_base 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α
    rw [hR, hW1] at hle
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hle
    rw [mem_remLoseFdrBase_iff] at hi
    have hne2 :
        gelsCount 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α ≠ 2 := by
      omega
    rw [ne_eq, remLoseFdr_gelsCount_eq_two_iff hα] at hne2
    exact ⟨hi.2.1, not_le.mp fun hx1 ↦ hne2 ⟨hi.2.1.trans hle_frac, hx1⟩⟩
  · rintro ⟨hx0, hx1⟩
    have h1_le :
        1 ≤ gelsCount 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α := by
      refine le_gelsCount_of_le _ _ _ _ (by decide) ?_
      rw [hW1]
      exact Finset.card_pos.mpr ⟨0, (mem_remLoseFdrBase_iff _ _ _).mpr
        ⟨hα.le, hx0, fun h ↦ by cases h⟩⟩
    have hle2 := gelsCount_le 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α
    have hne2 :
        gelsCount 2 (fun r ↦ 1 / max (r : ℝ) 1) (fun β ↦ #(remLoseFdrBase β x)) α ≠ 2 := by
      rw [ne_eq, remLoseFdr_gelsCount_eq_two_iff hα]
      exact fun h ↦ not_le.mpr hx1 h.2
    omega

/-- **Loss of FDR control without Condition C2** (`\label{REM_LOSE_FDR}`): for `0 < α < 1 / 2`,
the GELS procedure with `W(r) = 1 / max r 1` and base procedure `remLoseFdrBase` fails to
control the FDR: `FDR = α * (4 * α + 1) / ((1 + 2 * α) * (1 + α)) > α`. -/
theorem remLoseFdr_fdr_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    let W : ℕ → ℝ := fun r ↦ 1 / max (r : ℝ) 1
    let S := fun x ↦ gelsRejectionSet remLoseFdrBase W α x
    Statistics.fdr H Statistics.bhUniformWitnessMeasure S =
        α * (4 * α + 1) / ((1 + 2 * α) * (1 + α)) ∧
      α < Statistics.fdr H Statistics.bhUniformWitnessMeasure S := by
  intro H W S
  let μ := Statistics.bhUniformWitnessMeasure
  let R : (Fin 2 → ℝ) → ℕ := fun x ↦ gelsCount 2 W (fun β ↦ #(remLoseFdrBase β x)) α
  have hW_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card (Fin 2)), 0 < W r := fun r _ ↦ by
    dsimp [W]; positivity
  have hW_anti : AntitoneOn W (Set.Icc 0 (Fintype.card (Fin 2))) := fun _ _ _ _ hr ↦
    one_div_le_one_div_of_le (by positivity) (max_le_max_right 1 (Nat.cast_le.mpr hr))
  have hR_card (x : Fin 2 → ℝ) : #(S x) = R x :=
    card_gelsRejectionSet_eq_gelsCount remLoseFdrBase hα₀.le hW_pos hW_anti
      fun _ _ _ _ hβ ↦ Finset.card_le_card (remLoseFdrBase_mono_level hβ x)
  have hfdp_pt (x : Fin 2 → ℝ) :
      Statistics.fdp H μ (S x) = if R x = 1 ∨ R x = 2 then (1 : ℝ) else 0 := by
    rw [Statistics.fdp_def, Statistics.falseDiscoveries_def, trueNulls_all_bhUniform,
      Finset.inter_univ, hR_card x]
    have hRle : R x ≤ 2 := gelsCount_le 2 W (fun β ↦ #(remLoseFdrBase β x)) α
    rcases Nat.eq_zero_or_pos (R x) with h0 | hpos
    · simp [h0]
    · have hcase : R x = 1 ∨ R x = 2 := by omega
      have hmax : max (R x : ℝ) 1 = (R x : ℝ) := max_eq_left (by exact_mod_cast hpos)
      simp [hcase, hmax, hpos.ne']
  have h1_set : {x : Fin 2 → ℝ | R x = 1} =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (α / (1 + α)) ∧ x 1 ∈ Set.Ioi (2 * α)} := by
    ext x; exact remLoseFdr_gelsCount_eq_one_iff hα₀ x
  have h2_set : {x : Fin 2 → ℝ | R x = 2} =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (2 * α / (1 + 2 * α)) ∧ x 1 ∈ Set.Iic (2 * α)} := by
    ext x; exact remLoseFdr_gelsCount_eq_two_iff hα₀ x
  have h1_meas : MeasurableSet {x : Fin 2 → ℝ | R x = 1} := by
    rw [h1_set]
    exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have h2_meas : MeasurableSet {x : Fin 2 → ℝ | R x = 2} := by
    rw [h2_set]
    exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le (measurable_pi_apply 1) measurable_const)
  have hfdr_eq : Statistics.fdr H μ S = μ.real {x | R x = 1} + μ.real {x | R x = 2} := by
    rw [Statistics.fdr_def]
    simp_rw [hfdp_pt]
    have hset : {x : Fin 2 → ℝ | R x = 1 ∨ R x = 2} =
        {x : Fin 2 → ℝ | R x = 1} ∪ {x : Fin 2 → ℝ | R x = 2} := rfl
    have hdisj : Disjoint {x : Fin 2 → ℝ | R x = 1} {x : Fin 2 → ℝ | R x = 2} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    rw [integral_ite_one (hset ▸ h1_meas.union h2_meas), hset, measureReal_union hdisj h2_meas]
  have hf1_mem : α / (1 + α) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα₀.le (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hf2_mem : 2 * α / (1 + 2 * α) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have h2a_mem : 2 * α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm1 : μ.real {x : Fin 2 → ℝ | R x = 1} = α / (1 + α) * (1 - 2 * α) := by
    rw [h1_set, bhUniformWitness_inter_real measurableSet_Iic measurableSet_Ioi,
      Statistics.uniformUnitIntervalMeasure_real_Iic hf1_mem, bhUniform_real_Ioi h2a_mem]
  have hm2 : μ.real {x : Fin 2 → ℝ | R x = 2} = 2 * α / (1 + 2 * α) * (2 * α) := by
    rw [h2_set, bhUniformWitness_inter_real measurableSet_Iic measurableSet_Iic,
      Statistics.uniformUnitIntervalMeasure_real_Iic hf2_mem,
      Statistics.uniformUnitIntervalMeasure_real_Iic h2a_mem]
  have hval : Statistics.fdr H μ S = α * (4 * α + 1) / ((1 + 2 * α) * (1 + α)) := by
    rw [hfdr_eq, hm1, hm2]
    field_simp [show (1 + α : ℝ) ≠ 0 by positivity, show (1 + 2 * α : ℝ) ≠ 0 by positivity]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, lt_div_iff₀ (by positivity)]
  have hcub : 0 < α * (α * (1 - 2 * α)) := mul_pos hα₀ (mul_pos hα₀ (by linarith))
  linarith

private lemma remLoseFdrL1_integral {α : ℝ} (hα : 0 < α) :
    ∫ x, remLoseFdrL1 α x ∂Statistics.bhUniformWitnessMeasure = α / (1 + α) := by
  have hmeas : MeasurableSet {x : Fin 2 → ℝ | x 0 ≤ α / (1 + max α 0)} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  simp_rw [remLoseFdrL1_def]
  rw [integral_ite_one (dec := fun _ ↦ Classical.propDecidable _) hmeas, max_eq_left hα.le]
  exact Statistics.bhUniformWitness_marginal 0
    ⟨div_nonneg hα.le (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma remLoseFdrL2_integral {α : ℝ} (hα : 0 < α) :
    ∫ x, remLoseFdrL2 α x ∂Statistics.bhUniformWitnessMeasure = α / (1 + α) * min α 1 := by
  have hmeas : MeasurableSet {x : Fin 2 → ℝ | x 0 ≤ α / (1 + max α 0) ∧ x 1 ≤ α} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le (measurable_pi_apply 1) measurable_const)
  simp_rw [remLoseFdrL2_def]
  rw [integral_ite_one (dec := fun _ ↦ Classical.propDecidable _) hmeas, max_eq_left hα.le,
    show {x : Fin 2 → ℝ | x 0 ≤ α / (1 + α) ∧ x 1 ≤ α} =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (α / (1 + α)) ∧ x 1 ∈ Set.Iic α} from rfl,
    bhUniformWitness_inter_real measurableSet_Iic measurableSet_Iic,
    Statistics.uniformUnitIntervalMeasure_real_Iic
      ⟨div_nonneg hα.le (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩,
    bhUniform_real_Iic_of_nonneg hα.le]

/-- **Sharp Condition C2 analysis for `remLoseFdrBase`** (`\label{REM_LOSE_FDR}`): shows that it is
not the case that `E[L₂(α)] = α^2 / (1 + α)` for all `α > 0` or that `c₁ = c₂ = 1` are the unique
valid constants: in fact `E[L₂(α)] ≤ (1 / 2) * α` for all `α > 0` (so `(c₁, c₂) = (1, 1 / 2)`
works, and `E[L₂(2)] = 2 / 3 ≠ 4 / 3`), while every valid pair `(c₁, c₂)` still must satisfy
`1 ≤ c₁`, `1 / 2 ≤ c₂`, and `3 / 2 ≤ c₁ + c₂` (so `¬ c₁ + c₂ ≤ 1`). -/
theorem remLoseFdr_c2_erratum :
    (∀ α > (0 : ℝ), ∫ x, remLoseFdrL1 α x ∂Statistics.bhUniformWitnessMeasure ≤ 1 * α) ∧
    (∀ α > (0 : ℝ), ∫ x, remLoseFdrL2 α x ∂Statistics.bhUniformWitnessMeasure ≤ (1 / 2) * α) ∧
    (∫ x, remLoseFdrL2 2 x ∂Statistics.bhUniformWitnessMeasure = 2 / 3 ∧
      (2 : ℝ) ^ 2 / (1 + 2) = 4 / 3 ∧ (2 / 3 : ℝ) ≠ 4 / 3) ∧
    (∀ c₁ c₂ : ℝ,
      (∀ α > (0 : ℝ), ∫ x, remLoseFdrL1 α x ∂Statistics.bhUniformWitnessMeasure ≤ c₁ * α) →
      (∀ α > (0 : ℝ), ∫ x, remLoseFdrL2 α x ∂Statistics.bhUniformWitnessMeasure ≤ c₂ * α) →
      1 ≤ c₁ ∧ 1 / 2 ≤ c₂ ∧ 3 / 2 ≤ c₁ + c₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    rw [remLoseFdrL1_integral hα, one_mul]
    exact div_le_self hα.le (by linarith)
  · intro α hα
    rw [remLoseFdrL2_integral hα]
    by_cases hα1 : α ≤ 1
    · rw [min_eq_left hα1, div_mul_eq_mul_div, mul_comm α α, div_le_iff₀ (by positivity)]
      nlinarith
    · push Not at hα1
      rw [min_eq_right hα1.le, mul_one, div_le_iff₀ (by positivity)]
      nlinarith
  · rw [remLoseFdrL2_integral (by norm_num)]; norm_num
  · intro c₁ c₂ hc₁ hc₂
    have h2 : 1 / 2 ≤ c₂ := by
      have h1 := hc₂ 1 zero_lt_one
      rw [remLoseFdrL2_integral zero_lt_one] at h1
      norm_num at h1; exact h1
    have h1 : 1 ≤ c₁ := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < c₁ := by
        have h1' := hc₁ 1 zero_lt_one
        rw [remLoseFdrL1_integral zero_lt_one] at h1'; linarith
      let α : ℝ := (1 - c₁) / (2 * c₁)
      have hα : 0 < α := div_pos (sub_pos.mpr hlt) (by positivity)
      have hα_bd := hc₁ α hα
      rw [remLoseFdrL1_integral hα, div_le_iff₀ (by positivity)] at hα_bd
      have hcα : c₁ * α = (1 - c₁) / 2 := by dsimp [α]; field_simp [hpos.ne']
      nlinarith
    exact ⟨h1, h2, by linarith⟩

/-- No `GELSDecomposition` (Conditions C1--C3) can exist for `remLoseFdrBase`
(`\label{REM_LOSE_FDR}`). -/
theorem remLoseFdr_no_gelsDecomposition :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    IsEmpty (GELSDecomposition Statistics.bhUniformWitnessMeasure (fun i x ↦ x i)
      (fun β x ↦ (Statistics.falseDiscoveries H Statistics.bhUniformWitnessMeasure
        (remLoseFdrBase β x) : ℝ))) := by
  intro H
  refine ⟨fun decomp ↦ ?_⟩
  let α : ℝ := 1 / 4
  have hα₀ : 0 < α := by norm_num
  have hα₁ : α < 1 / 2 := by norm_num
  have hle : Statistics.fdr H Statistics.bhUniformWitnessMeasure
      (fun x ↦ gelsRejectionSet remLoseFdrBase (fun r ↦ 1 / max (r : ℝ) 1) α x) ≤ α :=
    gels_fdr_le H (fun i ↦ measurable_pi_apply i) hα₀ remLoseFdrBase
      (fun x _ _ _ _ hβ ↦ Finset.card_le_card (remLoseFdrBase_mono_level hβ x))
      (fun β _ ↦ measurable_remLoseFdrBase β)
      (fun β _ _ _ hpq ↦ Finset.card_le_card (remLoseFdrBase_anti_pvalues β hpq)) decomp
  linarith [(remLoseFdr_fdr_eq hα₀ hα₁).2]

end Remark36

/-! ### 2. Example 3.2 Condition C3 Counterexamples -/

section Example32

/-- Discrete super-uniform probability measure on `ℝ`:
`0.1 δ_{0.1} + 0.2 δ_{0.3} + 0.7 δ_{1}`. -/
noncomputable def ex32Marginal₀ : Measure ℝ :=
  ENNReal.ofReal (1 / 10) • Measure.dirac (1 / 10 : ℝ) +
    ENNReal.ofReal (1 / 5) • Measure.dirac (3 / 10 : ℝ) +
    ENNReal.ofReal (7 / 10) • Measure.dirac (1 : ℝ)

private lemma ex32Marginal₀_def :
    ex32Marginal₀ =
      ENNReal.ofReal (1 / 10) • Measure.dirac (1 / 10 : ℝ) +
        ENNReal.ofReal (1 / 5) • Measure.dirac (3 / 10 : ℝ) +
        ENNReal.ofReal (7 / 10) • Measure.dirac (1 : ℝ) := by
  rfl

private lemma ex32Marginal₀_apply (s : Set ℝ) :
    ex32Marginal₀ s =
      ENNReal.ofReal (1 / 10) * s.indicator (fun _ ↦ 1) (1 / 10 : ℝ) +
        ENNReal.ofReal (1 / 5) * s.indicator (fun _ ↦ 1) (3 / 10 : ℝ) +
        ENNReal.ofReal (7 / 10) * s.indicator (fun _ ↦ 1) (1 : ℝ) := by
  rw [ex32Marginal₀_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply, smul_eq_mul]
  rfl

/-- `ex32Marginal₀` is a probability measure. -/
instance instIsProbabilityMeasureEx32Marginal₀ : IsProbabilityMeasure ex32Marginal₀ := by
  refine ⟨?_⟩
  rw [ex32Marginal₀_apply]
  simp only [Set.indicator_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma ex32Marginal₀_real_Iic (u : ℝ) :
    ex32Marginal₀.real (Set.Iic u) =
      (if (1 / 10 : ℝ) ≤ u then (1 / 10 : ℝ) else 0) +
        (if (3 / 10 : ℝ) ≤ u then (1 / 5 : ℝ) else 0) +
        (if (1 : ℝ) ≤ u then (7 / 10 : ℝ) else 0) := by
  rw [Measure.real, ex32Marginal₀_apply]
  have hne : ∀ a : ℝ, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≠ ⊤ := fun a ↦ by
    by_cases h : a ∈ Set.Iic u <;> simp [Set.indicator, h]
  have hmul : ∀ (c a : ℝ), ENNReal.ofReal c * (Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≠ ⊤ :=
    fun c a ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne a)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmul _ _, hmul _ _⟩) (hmul _ _),
    ENNReal.toReal_add (hmul _ _) (hmul _ _)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 10),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 10)]
  have hterm : ∀ (c a : ℝ), c * ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ≥0∞)) a).toReal =
      if a ≤ u then c else 0 := fun c a ↦ by
    by_cases ha : a ≤ u
    · rw [Set.indicator_of_mem ha, ENNReal.toReal_one, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    · rw [Set.indicator_of_notMem ha, ENNReal.toReal_zero, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  rw [hterm, hterm, hterm]

/-- Concrete independent super-uniform product measure on `Fin 2 → ℝ` witnessing non-monotonicity
of Condition C3 for leave-one-out adaptive Bonferroni within `(0, 1)`. -/
noncomputable def ex32Measure : Measure (Fin 2 → ℝ) :=
  Measure.pi ![ex32Marginal₀, Statistics.uniformUnitIntervalMeasure]

/-- Definitional unfolding of `ex32Measure`. -/
theorem ex32Measure_def :
    ex32Measure = Measure.pi ![ex32Marginal₀, Statistics.uniformUnitIntervalMeasure] := by
  rfl

private lemma ex32_components_prob (i : Fin 2) :
    IsProbabilityMeasure (![ex32Marginal₀, Statistics.uniformUnitIntervalMeasure] i) := by
  fin_cases i <;> dsimp <;> infer_instance

/-- `ex32Measure` is a probability measure. -/
instance instIsProbabilityMeasureEx32Measure : IsProbabilityMeasure ex32Measure := by
  have := ex32_components_prob
  rw [ex32Measure_def]; infer_instance

/-- The coordinates `x ↦ x i` are mutually independent under `ex32Measure`. -/
theorem ex32Measure_iIndepFun :
    iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) ex32Measure := by
  have := ex32_components_prob
  rw [ex32Measure_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Each coordinate `x ↦ x i` is marginally super-uniform under `ex32Measure`. -/
theorem ex32Measure_superUniform :
    ∀ i : Fin 2, IsSuperUniformOn ex32Measure (fun x ↦ x i) := by
  intro i u hu
  have := ex32_components_prob
  rw [ex32Measure_def,
    show {x : Fin 2 → ℝ | x i ≤ u} = {x : Fin 2 → ℝ | x i ∈ Set.Iic u} from rfl,
    pi_fin2_marginal (ν := ![ex32Marginal₀, Statistics.uniformUnitIntervalMeasure]) i]
  fin_cases i
  · dsimp; rw [ex32Marginal₀_real_Iic u, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu.2),
      add_zero]
    split_ifs <;> linarith [hu.1, hu.2]
  · dsimp; exact (Statistics.uniformUnitIntervalMeasure_real_Iic ⟨hu.1.le, hu.2.le⟩).le

private lemma ex32_event_mem_iff (β : ℝ) (x : Fin 2 → ℝ) :
    x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x ↔
      (x 1 ≤ 1 / 2 → x 0 ≤ β / 2) ∧ (1 / 2 < x 1 → x 0 ≤ β / 4) := by
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hloo : storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x =
      if 1 / 2 < x 1 then 4 else 2 := by
    rw [storeyLeaveOneOutNullCount_def, herase, Finset.sum_singleton]
    split_ifs <;> norm_num
  rw [hloo]
  by_cases h1 : (1 / 2 : ℝ) < x 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    exact ⟨fun h ↦ ⟨fun hle ↦ absurd h1 (not_lt.mpr hle), fun _ ↦ h⟩, fun h ↦ h.2 h1⟩
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun hgt ↦ absurd hgt h1⟩, fun h ↦ h.1 (not_lt.mp h1)⟩

private lemma ex32_event_split (β : ℝ) :
    {x : Fin 2 → ℝ | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x} =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 2) ∧ x 1 ∈ Set.Iic (1 / 2 : ℝ)} ∪
        {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 4) ∧ x 1 ∈ Set.Ioi (1 / 2 : ℝ)} := by
  ext x
  rw [Set.mem_ofPred_eq, ex32_event_mem_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_Ioi]
  by_cases h1 : (1 / 2 : ℝ) < x 1
  · exact ⟨fun h ↦ Or.inr ⟨h.2 h1, h1⟩,
      by rintro (⟨_, hle⟩ | ⟨h0, _⟩)
         · exact absurd h1 (not_lt.mpr hle)
         · exact ⟨fun hle ↦ absurd h1 (not_lt.mpr hle), fun _ ↦ h0⟩⟩
  · exact ⟨fun h ↦ Or.inl ⟨h.1 (not_lt.mp h1), not_lt.mp h1⟩,
      by rintro (⟨h0, _⟩ | ⟨_, hgt⟩)
         · exact ⟨fun _ ↦ h0, fun hlt ↦ absurd hlt h1⟩
         · exact absurd hgt h1⟩

private lemma ex32_event_measurable (β : ℝ) :
    MeasurableSet {x : Fin 2 → ℝ | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x} := by
  rw [ex32_event_split β]
  exact ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1) measurable_const)).union
    ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1)))

private lemma ex32_event_measure_pi {ν : Fin 2 → Measure ℝ}
    (hprob : ∀ j, IsProbabilityMeasure (ν j))
    (h1_half : (ν 1).real (Set.Iic (1 / 2 : ℝ)) = 1 / 2)
    (h1_gt : (ν 1).real (Set.Ioi (1 / 2 : ℝ)) = 1 / 2) (β : ℝ) :
    (Measure.pi ν).real {x : Fin 2 → ℝ | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x} =
      (ν 0).real (Set.Iic (β / 2)) * (1 / 2) + (ν 0).real (Set.Iic (β / 4)) * (1 / 2) := by
  rw [ex32_event_split β]
  have hdisj : Disjoint
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 2) ∧ x 1 ∈ Set.Iic (1 / 2 : ℝ)}
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 4) ∧ x 1 ∈ Set.Ioi (1 / 2 : ℝ)} :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ not_le.mpr h2 h1
  have hms₂ : MeasurableSet
      {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 4) ∧ x 1 ∈ Set.Ioi (1 / 2 : ℝ)} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  rw [measureReal_union hdisj hms₂,
    pi_fin2_inter_real measurableSet_Iic measurableSet_Iic,
    pi_fin2_inter_real measurableSet_Iic measurableSet_Ioi, h1_half, h1_gt]

private lemma measurable_monotone_indicator (k : Fin 2) (c : ℝ) :
    let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ if c < y k then 1 else 0
    Measurable ψ ∧ Monotone ψ ∧ (∃ C : ℝ, ∀ y, |ψ y| ≤ C) := by
  intro ψ
  refine ⟨Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply k))
    measurable_const measurable_const, fun y₁ y₂ hy ↦ ?_,
    ⟨1, fun y ↦ by dsimp only [ψ]; split_ifs <;> norm_num⟩⟩
  dsimp only [ψ]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans_le (hy k)) h2
  · exact zero_le_one
  · exact le_rfl

private lemma ex32_condExp_drop :
    let E : ℝ → Set (Fin 2 → ℝ) := fun β ↦
      {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x}
    let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ if 1 / 2 < y 1 then 1 else 0
    0 < ex32Measure.real (E (2 / 5)) ∧
      condExpEvent ex32Measure (E (2 / 5)) (fun x ↦ ψ (fun j ↦ x j)) = 1 / 2 ∧
      condExpEvent ex32Measure (E (4 / 5)) (fun x ↦ ψ (fun j ↦ x j)) = 1 / 4 := by
  intro E ψ
  have := ex32_components_prob
  have h_meas (β : ℝ) :
      ex32Measure.real (E β) =
        ex32Marginal₀.real (Set.Iic (β / 2)) * (1 / 2) +
          ex32Marginal₀.real (Set.Iic (β / 4)) * (1 / 2) := by
    rw [ex32Measure_def]
    exact ex32_event_measure_pi ex32_components_prob
      (by dsimp; exact Statistics.uniformUnitIntervalMeasure_real_Iic ⟨by norm_num, by norm_num⟩)
      (by dsimp; rw [bhUniform_real_Ioi (u := 1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num) β
  have h_int (β : ℝ) :
      (∫ x in E β, ψ (fun j ↦ x j) ∂ex32Measure) =
        ex32Marginal₀.real (Set.Iic (β / 4)) * (1 / 2) := by
    let A := {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (β / 4) ∧ x 1 ∈ Set.Ioi (1 / 2 : ℝ)}
    have hA_meas : MeasurableSet A :=
      (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_pi_apply 1))
    rw [setIntegral_ite_one_eq_measureReal (ex32_event_measurable β) hA_meas fun x ↦ ?_,
      ex32Measure_def, pi_fin2_inter_real measurableSet_Iic measurableSet_Ioi]
    · dsimp; rw [bhUniform_real_Ioi (u := 1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    · change (x ∈ E β ∧ (1 / 2 : ℝ) < x 1) ↔ x 0 ≤ β / 4 ∧ (1 / 2 : ℝ) < x 1
      rw [Set.mem_ofPred_eq, ex32_event_mem_iff]
      exact ⟨fun ⟨h, h1⟩ ↦ ⟨h.2 h1, h1⟩,
        fun ⟨h0, h1⟩ ↦ ⟨⟨fun hle ↦ absurd h1 (not_lt.mpr hle), fun _ ↦ h0⟩, h1⟩⟩
  have hm_1_5 : ex32Marginal₀.real (Set.Iic (1 / 5 : ℝ)) = 1 / 10 := by
    rw [ex32Marginal₀_real_Iic]; norm_num
  have hm_1_10 : ex32Marginal₀.real (Set.Iic (1 / 10 : ℝ)) = 1 / 10 := by
    rw [ex32Marginal₀_real_Iic]; norm_num
  have hm_2_5 : ex32Marginal₀.real (Set.Iic (2 / 5 : ℝ)) = 3 / 10 := by
    rw [ex32Marginal₀_real_Iic]; norm_num
  have hE1 : ex32Measure.real (E (2 / 5)) = 1 / 10 := by
    rw [h_meas, show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num,
      show (2 / 5 : ℝ) / 4 = 1 / 10 by norm_num, hm_1_5, hm_1_10]; norm_num
  have hE2 : ex32Measure.real (E (4 / 5)) = 1 / 5 := by
    rw [h_meas, show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num,
      show (4 / 5 : ℝ) / 4 = 1 / 5 by norm_num, hm_2_5, hm_1_5]; norm_num
  have hI1 : (∫ x in E (2 / 5), ψ (fun j ↦ x j) ∂ex32Measure) = 1 / 20 := by
    rw [h_int, show (2 / 5 : ℝ) / 4 = 1 / 10 by norm_num, hm_1_10]; norm_num
  have hI2 : (∫ x in E (4 / 5), ψ (fun j ↦ x j) ∂ex32Measure) = 1 / 20 := by
    rw [h_int, show (4 / 5 : ℝ) / 4 = 1 / 5 by norm_num, hm_1_5]; norm_num
  refine ⟨by rw [hE1]; norm_num, ?_, ?_⟩
  · rw [condExpEvent_def, hI1, hE1]; norm_num
  · rw [condExpEvent_def, hI2, hE2]; norm_num

/-- **Leave-one-out adaptive Bonferroni Condition C3 counterexample** (`\label{EXMP_ADAPT_FDR}`):
on the concrete independent super-uniform probability measure `ex32Measure` (`Fin 2 → ℝ`),
Condition C3 fails for `E(β) = {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2) 0 x}` within
`(0, 1)` (specifically between `β₁ = 2 / 5` and `β₂ = 4 / 5`, where conditional expectation
drops from `1 / 2` to `1 / 4`). -/
theorem example32_c3_counterexample :
    IsProbabilityMeasure ex32Measure ∧
      iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) ex32Measure ∧
      (∀ i : Fin 2, IsSuperUniformOn ex32Measure (fun x ↦ x i)) ∧
      ¬ IsPositiveDependentError ex32Measure (fun i x ↦ x i)
          (fun β ↦ {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x}) := by
  refine ⟨instIsProbabilityMeasureEx32Measure, ex32Measure_iIndepFun, ex32Measure_superUniform,
    fun hpos ↦ ?_⟩
  obtain ⟨hψ_meas, hψ_mono, hψ_bdd⟩ := measurable_monotone_indicator 1 (1 / 2)
  obtain ⟨hm_pos, hc1, hc2⟩ := ex32_condExp_drop
  have hle := hpos (fun y ↦ if 1 / 2 < y 1 then 1 else 0) hψ_meas hψ_mono hψ_bdd
    (β₁ := 2 / 5) (β₂ := 4 / 5) (by norm_num) (by norm_num) hm_pos
  rw [hc1, hc2] at hle
  norm_num at hle

private lemma bhUniform_c3_condExp_drop :
    let μ := Statistics.bhUniformWitnessMeasure
    let E : ℝ → Set (Fin 2 → ℝ) := fun β ↦
      {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x}
    let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ if 99 / 100 < y 0 then 1 else 0
    0 < μ.real (E 2) ∧
      condExpEvent μ (E 2) (fun x ↦ ψ (fun j ↦ x j)) = 1 / 150 ∧
      condExpEvent μ (E (101 / 50)) (fun x ↦ ψ (fun j ↦ x j)) = 2 / 301 := by
  intro μ E ψ
  have h_meas (β : ℝ) (hβ : 0 ≤ β) :
      μ.real (E β) = min (β / 2) 1 * (1 / 2) + min (β / 4) 1 * (1 / 2) := by
    dsimp [E, μ]
    rw [Statistics.bhUniformWitnessMeasure_def, ex32_event_measure_pi (fun _ ↦ inferInstance)
        (Statistics.uniformUnitIntervalMeasure_real_Iic (u := 1 / 2) ⟨by norm_num, by norm_num⟩)
        (by rw [bhUniform_real_Ioi (u := 1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num) β,
      bhUniform_real_Iic_of_nonneg (u := β / 2) (by linarith),
      bhUniform_real_Iic_of_nonneg (u := β / 4) (by linarith)]
  have h_int (β : ℝ) (hβ_lo : 99 / 100 ≤ β / 2) (hβ_hi : β / 4 < 99 / 100) :
      (∫ x in E β, ψ (fun j ↦ x j) ∂μ) = (min (β / 2) 1 - 99 / 100) * (1 / 2) := by
    let A := {x : Fin 2 → ℝ | x 0 ∈ Set.Ioc (99 / 100 : ℝ) (β / 2) ∧ x 1 ∈ Set.Iic (1 / 2 : ℝ)}
    have hA_meas : MeasurableSet A :=
      (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 1) measurable_const)
    rw [setIntegral_ite_one_eq_measureReal (ex32_event_measurable β) hA_meas fun x ↦ ?_,
      bhUniformWitness_inter_real measurableSet_Ioc measurableSet_Iic,
      bhUniform_real_Ioc (a := 99 / 100) ⟨by norm_num, by norm_num⟩ hβ_lo,
      Statistics.uniformUnitIntervalMeasure_real_Iic (u := 1 / 2) ⟨by norm_num, by norm_num⟩]
    change (x ∈ E β ∧ (99 / 100 : ℝ) < x 0) ↔
      ((99 / 100 : ℝ) < x 0 ∧ x 0 ≤ β / 2) ∧ x 1 ≤ 1 / 2
    rw [Set.mem_ofPred_eq, ex32_event_mem_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hgt⟩
      have hle1 : x 1 ≤ 1 / 2 := not_lt.mp fun hlt ↦ by linarith [h2 hlt]
      exact ⟨⟨hgt, h1 hle1⟩, hle1⟩
    · rintro ⟨⟨hgt, hle0⟩, hle1⟩
      exact ⟨⟨fun _ ↦ hle0, fun hlt ↦ absurd hlt (not_lt.mpr hle1)⟩, hgt⟩
  have hE1 : μ.real (E 2) = 3 / 4 := by rw [h_meas 2 (by norm_num)]; norm_num
  have hE2 : μ.real (E (101 / 50)) = 301 / 400 := by
    rw [h_meas (101 / 50) (by norm_num)]; norm_num
  have hI1 : (∫ x in E 2, ψ (fun j ↦ x j) ∂μ) = 1 / 200 := by
    rw [h_int 2 (by norm_num) (by norm_num)]; norm_num
  have hI2 : (∫ x in E (101 / 50), ψ (fun j ↦ x j) ∂μ) = 1 / 200 := by
    rw [h_int (101 / 50) (by norm_num) (by norm_num)]; norm_num
  refine ⟨by rw [hE1]; norm_num, ?_, ?_⟩
  · rw [condExpEvent_def, hI1, hE1]; norm_num
  · rw [condExpEvent_def, hI2, hE2]; norm_num

/-- **Uniform `[0, 1]` Condition C3 counterexample** (`\label{EXMP_ADAPT_FDR}`): even for i.i.d.
uniform `[0, 1]` `p`-values (`Statistics.bhUniformWitnessMeasure`), Condition C3 fails for
`E(β) = {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2) 0 x}` across `β₁ = 2` and
`β₂ = 101 / 50` (conditional expectation drops from `1 / 150` to `2 / 301`). -/
theorem example32_c3_uniform_counterexample :
    ¬ IsPositiveDependentError Statistics.bhUniformWitnessMeasure
      (fun i (x : Fin 2 → ℝ) ↦ x i)
      (fun β ↦ {x | x 0 ≤ β / storeyLeaveOneOutNullCount (1 / 2 : ℝ) 0 x}) := by
  intro hpos
  obtain ⟨hψ_meas, hψ_mono, hψ_bdd⟩ := measurable_monotone_indicator 0 (99 / 100)
  obtain ⟨hm_pos, hc1, hc2⟩ := bhUniform_c3_condExp_drop
  have hle := hpos (fun y ↦ if 99 / 100 < y 0 then 1 else 0) hψ_meas hψ_mono hψ_bdd
    (β₁ := 2) (β₂ := 101 / 50) (by norm_num) (by norm_num) hm_pos
  rw [hc1, hc2] at hle
  norm_num at hle

end Example32

/-! ### 3. Example 3.4 Eq. (7) and Eq. (8) Counterexamples -/

section Example34

/-- **Unadjusted `k`-FDR indicator-sum counterexample** (Eq. (7), `\label{EQN_KFDR}`): for
`k = 2, m = 2` at `p = (0, 0)` (with any `t ≥ 0`), the paper's
`L_J = I{max_{j ∈ J} P_j ≤ t} / (k - 1)!` sums to `1` while `V * I{V ≥ 2} = 2`, refuting
`∑_{J ∈ C_k^0} L_J ≥ L`. More generally, `1 / (k - 1)! < k` for every `k ≥ 2`, so the unadjusted
`L_J` sum bound fails at `V = k` for every `k ≥ 2`. -/
theorem example34_eq7_counterexample :
    (∀ t : ℝ, 0 ≤ t →
      let I₀ : Finset (Fin 2) := Finset.univ
      let p : Fin 2 → ℝ := fun _ ↦ 0
      let V : ℕ := #(I₀.filter fun i ↦ p i ≤ t)
      let L : ℝ := if 2 ≤ V then (V : ℝ) else 0
      let L_J : Finset (Fin 2) → ℝ := fun J ↦
        (if ∀ j ∈ J, p j ≤ t then (1 : ℝ) else 0) / (Nat.factorial (2 - 1) : ℝ)
      ∑ J ∈ I₀.powersetCard 2, L_J J = 1 ∧ L = 2 ∧ ∑ J ∈ I₀.powersetCard 2, L_J J < L) ∧
    (∀ k : ℕ, 2 ≤ k → 1 / (Nat.factorial (k - 1) : ℝ) < (k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro t ht I₀ p V L L_J
    have hpow : I₀.powersetCard 2 = {Finset.univ} := by decide
    have hV : V = 2 := by
      dsimp [V, I₀, p]; simp [ht]
    have hL : L = 2 := by
      dsimp [L]
      rw [ite_eq_left_iff.mpr (by omega), hV]
      norm_num
    have hsum : ∑ J ∈ I₀.powersetCard 2, L_J J = 1 := by
      rw [hpow, Finset.sum_singleton]
      dsimp [L_J, p]
      simp [ht]
    exact ⟨hsum, hL, by rw [hsum, hL]; norm_num⟩
  · intro k hk
    have hfac : (1 : ℝ) ≤ (Nat.factorial (k - 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - 1)
    have hdiv : 1 / (Nat.factorial (k - 1) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hfac (Nat.cast_nonneg _)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

/-- **Unadjusted step-up `2`-FDR counterexample** (Example 3.4 Eq. (8),
`\label{EXMP_GENERALIZED_FDR}`): on `Statistics.bhUniformWitnessMeasure` (`Fin 2 → ℝ`) with both
hypotheses true nulls and any `α ∈ (0, 1 / 2)`, the unadjusted critical constants
`τ(r) = [(2 - 1)! * max(2, r) * α / C(2, 2)]^(1/2) = √(2α)` yield `2`-FDR equal to
`2 * α > α`. -/
theorem example34_eq8_kfdr_counterexample {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦ {Statistics.bhUniformWitnessMeasure}
    let μ := Statistics.bhUniformWitnessMeasure
    let τ : ℕ → ℝ := fun r ↦
      (((Nat.factorial (2 - 1) : ℝ) * max (2 : ℝ) (r : ℝ) * α) /
        (Nat.choose 2 2 : ℝ)) ^ ((1 : ℝ) / 2)
    let kFdr : ℝ := ∫ x,
      (if 2 ≤ Statistics.falseDiscoveries H μ (Statistics.stepUpSet τ x)
        then (Statistics.falseDiscoveries H μ (Statistics.stepUpSet τ x) : ℝ) else 0) /
        max (#(Statistics.stepUpSet τ x) : ℝ) (2 : ℝ) ∂μ
    kFdr = 2 * α ∧ α < kFdr := by
  intro H μ τ kFdr
  have hτ1 : τ 1 = Real.sqrt (2 * α) := by
    dsimp [τ]
    rw [Nat.cast_one, one_mul, max_eq_left (by norm_num : (1 : ℝ) ≤ 2),
      Nat.choose_self, Nat.cast_one, div_one, Real.sqrt_eq_rpow]
  have hτ2 : τ 2 = Real.sqrt (2 * α) := by
    dsimp [τ]
    rw [Nat.cast_one, one_mul, max_eq_left le_rfl,
      Nat.choose_self, Nat.cast_one, div_one, Real.sqrt_eq_rpow]
  have hτ_mono : MonotoneOn τ (Set.Icc 1 (Fintype.card (Fin 2))) := by
    intro a ha b hb _
    simp only [Fintype.card_fin, Set.mem_Icc] at ha hb
    rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;>
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl <;>
      simp only [hτ1, hτ2, le_rfl]
  have h_pt (x : Fin 2 → ℝ) :
      (if 2 ≤ Statistics.falseDiscoveries H μ (Statistics.stepUpSet τ x)
        then (Statistics.falseDiscoveries H μ (Statistics.stepUpSet τ x) : ℝ) else 0) /
        max (#(Statistics.stepUpSet τ x) : ℝ) (2 : ℝ) =
      if x 0 ≤ Real.sqrt (2 * α) ∧ x 1 ≤ Real.sqrt (2 * α) then 1 else 0 := by
    have hfd : Statistics.falseDiscoveries H μ (Statistics.stepUpSet τ x) =
        #(Statistics.stepUpSet τ x) := by
      rw [Statistics.falseDiscoveries_def, trueNulls_all_bhUniform, Finset.inter_univ]
    have hcard_eq : #(Statistics.stepUpSet τ x) = Statistics.stepUpCount τ x :=
      Statistics.card_stepUpSet hτ_mono x
    have h2_iff : 2 ≤ Statistics.stepUpCount τ x ↔
        x 0 ≤ Real.sqrt (2 * α) ∧ x 1 ≤ Real.sqrt (2 * α) := by
      constructor
      · intro hge
        have hpos : 0 < Statistics.stepUpCount τ x := by omega
        have hle := Statistics.stepUpCount_le_card_filter_of_pos τ x hpos
        have heq2 : Statistics.stepUpCount τ x = 2 :=
          le_antisymm (Statistics.stepUpCount_le_card τ x) hge
        rw [heq2, hτ2] at hle
        have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≤ Real.sqrt (2 * α)) =
            Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _) hle)
        have h0 : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≤ Real.sqrt (2 * α) := by
          rw [huniv]; exact Finset.mem_univ 0
        have h1 : (1 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≤ Real.sqrt (2 * α) := by
          rw [huniv]; exact Finset.mem_univ 1
        exact ⟨(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2⟩
      · rintro ⟨hx0, hx1⟩
        refine Statistics.le_stepUpCount_of_le_card_filter τ x (by decide) (by decide) ?_
        rw [hτ2]
        have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≤ Real.sqrt (2 * α)) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases i <;> assumption
        rw [huniv]; simp
    rw [hfd, hcard_eq]
    by_cases hx : x 0 ≤ Real.sqrt (2 * α) ∧ x 1 ≤ Real.sqrt (2 * α)
    · have hc2 : Statistics.stepUpCount τ x = 2 :=
        le_antisymm (Statistics.stepUpCount_le_card τ x) (h2_iff.mpr hx)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (by omega : 2 ≤ Statistics.stepUpCount τ x) hn, hc2]
      norm_num
    · have hlt2 : ¬ 2 ≤ Statistics.stepUpCount τ x := fun h ↦ hx (h2_iff.mp h)
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hx,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hlt2, zero_div]
  have hmeas :
      MeasurableSet {x : Fin 2 → ℝ | x 0 ≤ Real.sqrt (2 * α) ∧ x 1 ≤ Real.sqrt (2 * α)} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le (measurable_pi_apply 1) measurable_const)
  have hsqrt_mem : Real.sqrt (2 * α) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_le_one]; linarith
  have hkFdr_eq : kFdr = 2 * α := by
    dsimp [kFdr]
    simp_rw [h_pt]
    rw [integral_ite_one hmeas,
      show {x : Fin 2 → ℝ | x 0 ≤ Real.sqrt (2 * α) ∧ x 1 ≤ Real.sqrt (2 * α)} =
        {x : Fin 2 → ℝ | x 0 ∈ Set.Iic (Real.sqrt (2 * α)) ∧
          x 1 ∈ Set.Iic (Real.sqrt (2 * α))} from rfl,
      bhUniformWitness_inter_real measurableSet_Iic measurableSet_Iic,
      Statistics.uniformUnitIntervalMeasure_real_Iic hsqrt_mem,
      Real.mul_self_sqrt (by linarith)]
  exact ⟨hkFdr_eq, by rw [hkFdr_eq]; linarith⟩

end Example34

end Papers.arxiv_1812_00258
