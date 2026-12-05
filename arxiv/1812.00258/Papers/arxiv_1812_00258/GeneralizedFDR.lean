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

public import Papers.arxiv_1812_00258.GELSApplications

import Mathlib.Data.Nat.Choose.Basic

/-!
# Generalized False Discovery Rate (`k`-FDR) via the GELS Framework

Formalization of Example 3.4 and Section 9.3 (`\label{EXMP_GENERALIZED_FDR}`, `\label{EQN_KFDR}`)
of Wenge Guo, Gavin Lynch, and Joseph P. Romano, *"A New Approach for Large Scale Multiple Testing
with Application to FDR Control for Graphically Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **Generalized false discovery rate (`kFdr`) and single-step / step-up procedures**:
   `kFdr`, `kFdrBaseThreshold`, `kFdrSingleStepRejectionSet`, `kFdrStepUpThreshold`, and
   `kFdrStepUpRejectionSet`, together with the step-up reduction
   `gelsRejectionSet_kFdrSingleStep_eq_stepUpSet`.
2. **Repaired Eq. (7) (`repaired_kfdr_c1`, `repaired_kfdr_c2`), `kFdr_gelsDecomposition`, and
   `k`-FDR control under independence (`kFdr_le`)**:
   proves the sharp repaired scaling factor `k` (correcting `1 / (k - 1)!` in Eq. (7)--(8) via
   `k * C(V, k) = V * C(V - 1, k - 1)`), instantiates `GELSDecomposition`, and establishes
   `kFdr ≤ α` under standard Lean axioms.
3. **Intended-domain non-vacuity witness**: `generalizedFDR_nonvacuity_witness` on
   `Statistics.bhUniformWitnessMeasure` (`Fin 2 → ℝ`).

## Main declarations

- `Papers.arxiv_1812_00258.kFdr`
- `Papers.arxiv_1812_00258.kFdrBaseThreshold`, `Papers.arxiv_1812_00258.kFdrStepUpThreshold`
- `Papers.arxiv_1812_00258.kFdrSingleStepRejectionSet`,
  `Papers.arxiv_1812_00258.kFdrStepUpRejectionSet`
- `Papers.arxiv_1812_00258.gelsRejectionSet_kFdrSingleStep_eq_stepUpSet`
- `Papers.arxiv_1812_00258.repaired_kfdr_c1`, `Papers.arxiv_1812_00258.repaired_kfdr_c2`
- `Papers.arxiv_1812_00258.kFdr_gelsDecomposition`, `Papers.arxiv_1812_00258.kFdr_le`
- `Papers.arxiv_1812_00258.generalizedFDR_nonvacuity_witness`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- Example 3.4 and Section 9.3 (`\label{EXMP_GENERALIZED_FDR}`, Eq. (7) `\label{EQN_KFDR}`, Eq. (8)):
  `kFdr`, `kFdrBaseThreshold`, `kFdrSingleStepRejectionSet`, `kFdrStepUpThreshold`,
  `kFdrStepUpRejectionSet`, `gelsRejectionSet_kFdrSingleStep_eq_stepUpSet`,
  `repaired_kfdr_c1`, `repaired_kfdr_c2`, `kFdr_gelsDecomposition`, `kFdr_le`.
  Note: replacing `1 / (k - 1)!` in Eq. (7)--(8) with `k` yields the sharp identity
  `k \binom{V}{k} = V \binom{V - 1}{k - 1} \ge V` for `V \ge k \ge 1` (see
  `GELSCounterexamples.lean` and `README.md#formalization-notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

section Helpers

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

end Helpers

section GeneralizedFDR

variable {ι 𝒳 : Type*}

/-- Generalized false discovery rate (`k`-FDR) of a rejection rule `Shat : 𝒳 → Finset ι`:
`E[V * I{V ≥ k} / max(#Shat, k)]`. -/
noncomputable def kFdr [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (Shat : 𝒳 → Finset ι) : ℝ :=
  ∫ x, (if k ≤ Statistics.falseDiscoveries H μ (Shat x)
    then (Statistics.falseDiscoveries H μ (Shat x) : ℝ) / max (#(Shat x) : ℝ) (k : ℝ)
    else 0) ∂μ

/-- Definitional unfolding of `kFdr`. -/
theorem kFdr_def [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (Shat : 𝒳 → Finset ι) :
    kFdr H μ k Shat =
      ∫ x, (if k ≤ Statistics.falseDiscoveries H μ (Shat x)
        then (Statistics.falseDiscoveries H μ (Shat x) : ℝ) / max (#(Shat x) : ℝ) (k : ℝ)
        else 0) ∂μ := by rfl

/-- The generalized false discovery rate `kFdr` is nonnegative. -/
theorem kFdr_nonneg [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (Shat : 𝒳 → Finset ι) :
    0 ≤ kFdr H μ k Shat := by
  rw [kFdr_def]
  refine integral_nonneg fun x ↦ ?_
  by_cases hle : k ≤ Statistics.falseDiscoveries H μ (Shat x)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]
    exact div_nonneg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    exact le_rfl

/-- Repaired single-step `k`-FDR critical threshold `(max β 0 / (k * C(m, k))) ^ (1 / k)`. -/
noncomputable def kFdrBaseThreshold (m k : ℕ) (β : ℝ) : ℝ :=
  (max β 0 / ((k : ℝ) * (Nat.choose m k : ℝ))) ^ ((1 : ℝ) / (k : ℝ))

/-- Definitional unfolding of `kFdrBaseThreshold`. -/
theorem kFdrBaseThreshold_def (m k : ℕ) (β : ℝ) :
    kFdrBaseThreshold m k β =
      (max β 0 / ((k : ℝ) * (Nat.choose m k : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-- `kFdrBaseThreshold` is always nonnegative. -/
theorem kFdrBaseThreshold_nonneg (m k : ℕ) (β : ℝ) : 0 ≤ kFdrBaseThreshold m k β := by
  rw [kFdrBaseThreshold_def]
  exact Real.rpow_nonneg (div_nonneg (le_max_right _ _) (by positivity)) _

/-- At level `0`, `kFdrBaseThreshold m k 0 = 0` for `1 ≤ k`. -/
theorem kFdrBaseThreshold_zero (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    kFdrBaseThreshold m k 0 = 0 := by
  rw [kFdrBaseThreshold_def, max_self, zero_div]
  have hk_ne : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact Real.zero_rpow hk_ne

/-- `kFdrBaseThreshold m k` is monotone on `ℝ`. -/
theorem monotone_kFdrBaseThreshold (m k : ℕ) : Monotone (kFdrBaseThreshold m k) := by
  intro β₁ β₂ hβ
  rw [kFdrBaseThreshold_def, kFdrBaseThreshold_def]
  exact Real.rpow_le_rpow (div_nonneg (le_max_right _ _) (by positivity))
    (div_le_div_of_nonneg_right (max_le_max hβ le_rfl) (by positivity)) (by positivity)

/-- Power identity for the repaired `k`-FDR threshold: when `1 ≤ k ≤ m` and `0 ≤ β`,
`(kFdrBaseThreshold m k β) ^ k = β / (k * C(m, k))`. -/
theorem kFdrBaseThreshold_pow {m k : ℕ} (hk₁ : 1 ≤ k) (hk_le : k ≤ m) {β : ℝ} (hβ : 0 ≤ β) :
    (kFdrBaseThreshold m k β) ^ k = β / ((k : ℝ) * (Nat.choose m k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
  have hc_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have hbase_nonneg : 0 ≤ β / ((k : ℝ) * (Nat.choose m k : ℝ)) := by positivity
  rw [kFdrBaseThreshold_def, max_eq_left hβ, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hk_pos.ne', Real.rpow_one]

/-- Single-step `k`-FDR base rejection set at level `β`. -/
noncomputable def kFdrSingleStepRejectionSet [Fintype ι] (k : ℕ) (β : ℝ) (p : ι → ℝ) :
    Finset ι := by
  classical exact Finset.univ.filter fun i ↦ p i ≤ kFdrBaseThreshold (Fintype.card ι) k β

/-- Definitional unfolding of `kFdrSingleStepRejectionSet`. -/
theorem kFdrSingleStepRejectionSet_def [Fintype ι] (k : ℕ) (β : ℝ) (p : ι → ℝ) :
    kFdrSingleStepRejectionSet k β p =
      @Finset.filter ι (fun i ↦ p i ≤ kFdrBaseThreshold (Fintype.card ι) k β)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `kFdrSingleStepRejectionSet`. -/
@[simp, grind =]
theorem mem_kFdrSingleStepRejectionSet_iff [Fintype ι] (k : ℕ) (β : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ kFdrSingleStepRejectionSet k β p ↔ p i ≤ kFdrBaseThreshold (Fintype.card ι) k β := by
  classical simp [kFdrSingleStepRejectionSet_def]

/-- Monotonicity of `kFdrSingleStepRejectionSet` in the level `β`. -/
theorem kFdrSingleStepRejectionSet_mono_level [Fintype ι] (k : ℕ) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (p : ι → ℝ) :
    kFdrSingleStepRejectionSet k β₁ p ⊆ kFdrSingleStepRejectionSet k β₂ p := fun _ hi ↦
  (mem_kFdrSingleStepRejectionSet_iff _ _ _ _).mpr <|
    ((mem_kFdrSingleStepRejectionSet_iff _ _ _ _).mp hi).trans
      (monotone_kFdrBaseThreshold (Fintype.card ι) k hβ)

/-- Antitonicity of `kFdrSingleStepRejectionSet` in the `p`-values. -/
theorem kFdrSingleStepRejectionSet_anti_pvalues [Fintype ι] (k : ℕ) (β : ℝ) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    kFdrSingleStepRejectionSet k β q ⊆ kFdrSingleStepRejectionSet k β p := fun i hi ↦
  (mem_kFdrSingleStepRejectionSet_iff _ _ _ _).mpr <|
    (hpq i).trans ((mem_kFdrSingleStepRejectionSet_iff _ _ _ _).mp hi)

/-- Measurability of `kFdrSingleStepRejectionSet`. -/
theorem measurable_kFdrSingleStepRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (k : ℕ) (β : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ kFdrSingleStepRejectionSet k β (fun i ↦ P i x) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ kFdrSingleStepRejectionSet k β (fun j ↦ P j x)} =
      {x | P i x ≤ kFdrBaseThreshold (Fintype.card ι) k β} := by
    ext x; exact mem_kFdrSingleStepRejectionSet_iff k β _ i
  rw [h_eq]
  exact measurableSet_le (hP i) measurable_const

/-- Repaired step-up `k`-FDR critical threshold `kFdrBaseThreshold m k (max r k * α)`. -/
noncomputable def kFdrStepUpThreshold (m k : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  kFdrBaseThreshold m k ((max r k : ℝ) * α)

/-- Definitional unfolding of `kFdrStepUpThreshold`. -/
theorem kFdrStepUpThreshold_def (m k : ℕ) (α : ℝ) (r : ℕ) :
    kFdrStepUpThreshold m k α r = kFdrBaseThreshold m k ((max r k : ℝ) * α) := by rfl

/-- Step-up `k`-FDR rejection set `Statistics.stepUpSet (kFdrStepUpThreshold (#ι) k α) p`. -/
noncomputable def kFdrStepUpRejectionSet [Fintype ι] (k : ℕ) (α : ℝ) (p : ι → ℝ) : Finset ι :=
  Statistics.stepUpSet (kFdrStepUpThreshold (Fintype.card ι) k α) p

/-- Definitional unfolding of `kFdrStepUpRejectionSet`. -/
theorem kFdrStepUpRejectionSet_def [Fintype ι] (k : ℕ) (α : ℝ) (p : ι → ℝ) :
    kFdrStepUpRejectionSet k α p =
      Statistics.stepUpSet (kFdrStepUpThreshold (Fintype.card ι) k α) p := by rfl

/-- Membership characterization for `kFdrStepUpRejectionSet`. -/
@[simp, grind =]
theorem mem_kFdrStepUpRejectionSet_iff [Fintype ι] (k : ℕ) (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ kFdrStepUpRejectionSet k α p ↔
      0 < Statistics.stepUpCount (kFdrStepUpThreshold (Fintype.card ι) k α) p ∧
        p i ≤ kFdrStepUpThreshold (Fintype.card ι) k α
          (Statistics.stepUpCount (kFdrStepUpThreshold (Fintype.card ι) k α) p) := by
  rw [kFdrStepUpRejectionSet_def, Statistics.mem_stepUpSet_iff]

/-- Measurability of `kFdrStepUpRejectionSet`. -/
theorem measurable_kFdrStepUpRejectionSet [Fintype ι] [MeasurableSpace 𝒳] (k : ℕ) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ kFdrStepUpRejectionSet k α (fun i ↦ P i x) :=
  Statistics.measurable_stepUpSet (kFdrStepUpThreshold (Fintype.card ι) k α) hP

/-- Step-up equivalence for `k`-FDR: for `1 ≤ k` and `0 ≤ α`, GELS with
`kFdrSingleStepRejectionSet k` and `W(r) = 1 / max(r, k)` equals
`kFdrStepUpRejectionSet k α p`. -/
theorem gelsRejectionSet_kFdrSingleStep_eq_stepUpSet [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    gelsRejectionSet (kFdrSingleStepRejectionSet k) (fun r ↦ 1 / max (r : ℝ) (k : ℝ)) α p =
      kFdrStepUpRejectionSet k α p := by
  have _ := hk
  rw [kFdrStepUpRejectionSet_def]
  refine gelsRejectionSet_threshold_eq_stepUpSet
    (monotone_kFdrBaseThreshold (Fintype.card ι) k)
    (monotoneOn_div_one_div_max (Fintype.card ι) hα (k : ℝ))
    (fun r _ ↦ ?_) p (fun β ↦ kFdrSingleStepRejectionSet_def k β p)
  simp only [kFdrStepUpThreshold_def, one_div, div_inv_eq_mul]
  congr 1
  ring

/-- **Repaired `k`-FDR Condition C1** (`\label{EQN_KFDR}`): for `1 ≤ k`,
`V * I{V ≥ k} ≤ ∑_{J ∈ C_k^0} k * I{∀ j ∈ J, P_j ≤ t}` via `k * C(V, k) = V * C(V - 1, k - 1)`. -/
theorem repaired_kfdr_c1 [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {k : ℕ} (hk : 1 ≤ k)
    (β : ℝ) (P : ι → 𝒳 → ℝ) (x : 𝒳) :
    (if k ≤ Statistics.falseDiscoveries H μ
        (kFdrSingleStepRejectionSet k β (fun j ↦ P j x))
      then (Statistics.falseDiscoveries H μ
        (kFdrSingleStepRejectionSet k β (fun j ↦ P j x)) : ℝ)
      else 0) ≤
      ∑ J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k},
        (k : ℝ) * {y | ∀ j ∈ J.1,
          P j y ≤ kFdrBaseThreshold (Fintype.card ι) k β}.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [Statistics.falseDiscoveries_def]
  set R₀ : Finset ι :=
    kFdrSingleStepRejectionSet k β (fun j ↦ P j x) ∩ Statistics.trueNulls H μ
  by_cases hkR : k ≤ #R₀
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hkR hn]
    have hmem_iff (J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k}) :
        (∀ j ∈ J.1, P j x ≤ kFdrBaseThreshold (Fintype.card ι) k β) ↔ J.1 ⊆ R₀ :=
      ⟨fun hPx j hj ↦ Finset.mem_inter.mpr
        ⟨(mem_kFdrSingleStepRejectionSet_iff k β (fun j ↦ P j x) j).mpr (hPx j hj), J.2.1 hj⟩,
       fun hsub j hj ↦ (mem_kFdrSingleStepRejectionSet_iff k β (fun j ↦ P j x) j).mp
         (Finset.mem_inter.mp (hsub hj)).1⟩
    have hcard_bij :
        #{J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k} | J.1 ⊆ R₀} =
          Fintype.card {J : Finset ι // J ⊆ R₀ ∧ #J = k} := by
      refine Finset.card_bij
        (fun J hJ ↦ ⟨J.1, (Finset.mem_filter.mp hJ).2, J.2.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun J _ ↦ ⟨⟨J.1, J.2.1.trans Finset.inter_subset_right, J.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2.1⟩, Subtype.ext rfl⟩)
    have hcard_R₀ : Fintype.card {J : Finset ι // J ⊆ R₀ ∧ #J = k} = Nat.choose (#R₀) k := by
      rw [← Finset.card_powersetCard]
      exact Fintype.card_of_subtype _ fun _ ↦ Finset.mem_powersetCard
    have hsum_eq :
        (∑ J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k},
            (k : ℝ) * {y | ∀ j ∈ J.1,
              P j y ≤ kFdrBaseThreshold (Fintype.card ι) k β}.indicator (fun _ ↦ (1 : ℝ)) x) =
          (k : ℝ) * (Nat.choose (#R₀) k : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      have h_ind :
          (∑ J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k},
              {y | ∀ j ∈ J.1,
                P j y ≤ kFdrBaseThreshold (Fintype.card ι) k β}.indicator (fun _ ↦ (1 : ℝ)) x) =
            ∑ J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k},
              if J.1 ⊆ R₀ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        by_cases hsub : J.1 ⊆ R₀
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsub hn]
          exact Set.indicator_of_mem ((hmem_iff J).mpr hsub) (fun _ ↦ (1 : ℝ))
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hsub]
          exact Set.indicator_of_notMem (mt (hmem_iff J).mp hsub) (fun _ ↦ (1 : ℝ))
      rw [h_ind, Finset.sum_boole, hcard_bij, hcard_R₀]
    rw [hsum_eq]
    have hchoose_id : (#R₀) * Nat.choose (#R₀ - 1) (k - 1) = Nat.choose (#R₀) k * k := by
      have h := Nat.add_one_mul_choose_eq (#R₀ - 1) (k - 1)
      rwa [Nat.sub_add_cancel (hk.trans hkR), Nat.sub_add_cancel hk] at h
    have hnat_le : #R₀ ≤ k * Nat.choose (#R₀) k := by
      calc #R₀ ≤ #R₀ * Nat.choose (#R₀ - 1) (k - 1) :=
            Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le_sub_right hkR 1))
        _ = k * Nat.choose (#R₀) k := by rw [hchoose_id, mul_comm]
    exact_mod_cast hnat_le
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkR]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **Repaired `k`-FDR Condition C2** (`\label{EQN_KFDR}`): for `1 ≤ k ≤ #ι`, `0 ≤ β`, and every
`J ∈ C_k^0`, `k * Pr(∀ j ∈ J, P_j ≤ t(β)) ≤ β / C(#ι, k)`. -/
theorem repaired_kfdr_c2 [Fintype ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk_le : k ≤ Fintype.card ι) {β : ℝ} (hβ : 0 ≤ β)
    {P : ι → 𝒳 → ℝ} (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j))
    (J : {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k}) :
    (k : ℝ) * μ.real {x | ∀ j ∈ J.1, P j x ≤ kFdrBaseThreshold (Fintype.card ι) k β} ≤
      (1 / (Nat.choose (Fintype.card ι) k : ℝ)) * β := by
  classical
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  let t : ℝ := kFdrBaseThreshold (Fintype.card ι) k β
  have ht_nonneg : 0 ≤ t := kFdrBaseThreshold_nonneg (Fintype.card ι) k β
  have h_inter_eq : {x | ∀ j ∈ J.1, P j x ≤ t} = ⋂ j ∈ J.1, P j ⁻¹' Set.Iic t := by
    ext x; simp
  have h_meas_eq : μ.real {x | ∀ j ∈ J.1, P j x ≤ t} = ∏ j ∈ J.1, μ.real {x | P j x ≤ t} := by
    have hprod := hP_indep.measure_inter_preimage_eq_mul J.1 (sets := fun _ ↦ Set.Iic t)
      (fun _ _ ↦ measurableSet_Iic)
    rw [h_inter_eq, Measure.real, hprod, ENNReal.toReal_prod]
    rfl
  have h_prod_le : ∏ j ∈ J.1, μ.real {x | P j x ≤ t} ≤ t ^ k := by
    suffices h : ∀ s : Finset ι, s ⊆ Statistics.trueNulls H μ →
        ∏ j ∈ s, μ.real {x | P j x ≤ t} ≤ t ^ #s by
      simpa [J.2.2] using h J.1 J.2.1
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul ((hP_unif a (hs (Finset.mem_insert_self a s))).measureReal_le_of_nonneg
          ht_nonneg)
        (ih ((Finset.subset_insert a s).trans hs))
        (Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) ht_nonneg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
  have hc_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  calc
    (k : ℝ) * μ.real {x | ∀ j ∈ J.1, P j x ≤ t}
      = (k : ℝ) * ∏ j ∈ J.1, μ.real {x | P j x ≤ t} := by rw [h_meas_eq]
    _ ≤ (k : ℝ) * t ^ k := mul_le_mul_of_nonneg_left h_prod_le hk_pos.le
    _ = (k : ℝ) * (β / ((k : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ))) := by
          rw [kFdrBaseThreshold_pow hk₁ hk_le hβ]
    _ = (1 / (Nat.choose (Fintype.card ι) k : ℝ)) * β := by
          field_simp [hk_pos.ne', hc_pos.ne']

/-- **GELS decomposition for repaired `k`-FDR**: instantiates `GELSDecomposition` for
`L(β) = V(β) * I{V(β) ≥ k}` under independence and marginal super-uniformity. -/
noncomputable def kFdr_gelsDecomposition [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) :
    GELSDecomposition μ P (fun β x ↦
      if k ≤ Statistics.falseDiscoveries H μ
          (kFdrSingleStepRejectionSet k β (fun j ↦ P j x))
      then (Statistics.falseDiscoveries H μ
        (kFdrSingleStepRejectionSet k β (fun j ↦ P j x)) : ℝ)
      else 0) where
  κ := {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k}
  fintypeKappa := inferInstance
  w := fun _ ↦ (k : ℝ)
  hw_nonneg := fun _ ↦ Nat.cast_nonneg k
  E := fun J β ↦ {x | ∀ j ∈ J.1, P j x ≤ kFdrBaseThreshold (Fintype.card ι) k β}
  hE_meas := fun J β _ ↦ by
    have h_eq : {x | ∀ j ∈ J.1, P j x ≤ kFdrBaseThreshold (Fintype.card ι) k β} =
        ⋂ j ∈ J.1, {x | P j x ≤ kFdrBaseThreshold (Fintype.card ι) k β} := by
      ext x; simp
    rw [h_eq]
    exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hP_meas j) measurable_const
  hE_mono := fun J _ _ _ hβ _ hx j hj ↦
    (hx j hj).trans (monotone_kFdrBaseThreshold (Fintype.card ι) k hβ)
  c := fun _ ↦ 1 / (Nat.choose (Fintype.card ι) k : ℝ)
  hc_nonneg := fun _ ↦ by positivity
  hc_sum := by
    have hc_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk_le)
    have hcard_κ : Fintype.card {J : Finset ι // J ⊆ Statistics.trueNulls H μ ∧ #J = k} =
        Nat.choose #(Statistics.trueNulls H μ) k := by
      rw [← Finset.card_powersetCard]
      exact Fintype.card_of_subtype _ fun _ ↦ Finset.mem_powersetCard
    simp only [Finset.sum_const, Finset.card_univ, hcard_κ, nsmul_eq_mul, mul_one_div,
      div_le_one hc_pos]
    exact_mod_cast Nat.choose_le_choose k (Finset.card_le_univ (Statistics.trueNulls H μ))
  c1 := fun β _ x ↦ repaired_kfdr_c1 H μ hk₁ β P x
  c2 := fun J β hβ ↦ repaired_kfdr_c2 H hk₁ hk_le hβ.le hP_indep hP_unif J
  c3 := fun J ↦ isPositiveDependentError_iInter_of_iIndepFun hP_meas hP_indep (J.1 : Set ι)
    fun _ _ ↦ (monotone_kFdrBaseThreshold (Fintype.card ι) k).monotoneOn _

/-- **Repaired `k`-FDR control under independence** (`\label{EXMP_GENERALIZED_FDR}`): for `1 ≤ k ≤
#ι`, `0 ≤ α`, mutually independent measurable `p`-values, and marginal super-uniformity on
`Statistics.trueNulls H μ`, the repaired step-up `k`-FDR procedure controls `kFdr` at `α`. -/
theorem kFdr_le [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk_le : k ≤ Fintype.card ι) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ j, Measurable (P j)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ j ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P j)) :
    kFdr H μ k (fun x ↦ kFdrStepUpRejectionSet k α (fun j ↦ P j x)) ≤ α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have h_ae : ∀ᵐ x ∂μ, (if k ≤ Statistics.falseDiscoveries H μ
        (kFdrStepUpRejectionSet k 0 (fun j ↦ P j x))
      then (Statistics.falseDiscoveries H μ
        (kFdrStepUpRejectionSet k 0 (fun j ↦ P j x)) : ℝ) /
          max (#(kFdrStepUpRejectionSet k 0 (fun j ↦ P j x)) : ℝ) (k : ℝ)
      else 0) = 0 := by
      filter_upwards [ae_trueNull_pvalues_pos H hP_unif] with x hx
      have hfd0 : Statistics.falseDiscoveries H μ
          (kFdrStepUpRejectionSet k 0 (fun j ↦ P j x)) = 0 := by
        rw [Statistics.falseDiscoveries_def, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_inter, mem_kFdrStepUpRejectionSet_iff, kFdrStepUpThreshold_def,
          mul_zero, kFdrBaseThreshold_zero (Fintype.card ι) hk₁] at hi
        exact hx i hi.2 hi.1.2
      have hnot : ¬ (k ≤ 0) := by omega
      simp [hfd0, hnot]
    rw [kFdr_def, integral_eq_zero_of_ae h_ae]
  · let W : ℕ → ℝ := fun r ↦ 1 / max (r : ℝ) (k : ℝ)
    let S_base : ℝ → (ι → ℝ) → Finset ι := kFdrSingleStepRejectionSet k
    let R : 𝒳 → ℕ := fun x ↦
      gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β (fun j ↦ P j x))) α
    let L : ℝ → 𝒳 → ℝ := fun β x ↦
      if k ≤ Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x))
      then (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ)
      else 0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
    have hW_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), 0 < W r := fun r _ ↦ by
      dsimp [W]; positivity
    have hW_anti : AntitoneOn W (Set.Icc 0 (Fintype.card ι)) := fun r₁ _ r₂ _ hr ↦
      one_div_le_one_div_of_le (by positivity) (max_le_max (Nat.cast_le.mpr hr) le_rfl)
    have hS_mono : ∀ x, MonotoneOn (fun β ↦ #(S_base β (fun j ↦ P j x))) (Set.Ici 0) :=
      fun x _ _ _ _ hβ ↦ Finset.card_le_card (kFdrSingleStepRejectionSet_mono_level k hβ _)
    have h_eq_step (x : 𝒳) :
        gelsRejectionSet S_base W α (fun j ↦ P j x) =
          kFdrStepUpRejectionSet k α (fun j ↦ P j x) :=
      gelsRejectionSet_kFdrSingleStep_eq_stepUpSet hk₁ hα _
    have h_card (x : 𝒳) : #(kFdrStepUpRejectionSet k α (fun j ↦ P j x)) = R x := by
      rw [← h_eq_step x]
      exact card_gelsRejectionSet_eq_gelsCount S_base hα hW_pos hW_anti (hS_mono x)
    have h_int_eq :
        (fun x ↦ if k ≤ Statistics.falseDiscoveries H μ
            (kFdrStepUpRejectionSet k α (fun j ↦ P j x))
          then (Statistics.falseDiscoveries H μ
            (kFdrStepUpRejectionSet k α (fun j ↦ P j x)) : ℝ) /
              max (#(kFdrStepUpRejectionSet k α (fun j ↦ P j x)) : ℝ) (k : ℝ)
          else 0) =
        fun x ↦ W (R x) * L (α / W (R x)) x := by
      ext x
      have hset : kFdrStepUpRejectionSet k α (fun j ↦ P j x) =
          S_base (α / W (R x)) (fun j ↦ P j x) := by
        rw [← h_eq_step x, gelsRejectionSet_def]
      have hcard_R : #(S_base (α / W (R x)) (fun j ↦ P j x)) = R x := by
        rw [← hset, h_card x]
      rw [hset]
      dsimp [W, L]
      by_cases hle : k ≤ Statistics.falseDiscoveries H μ
          (S_base (α / (1 / max (R x : ℝ) (k : ℝ))) (fun j ↦ P j x))
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, hcard_R]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
          ite_eq_right_iff.mpr fun h ↦ absurd h hle, mul_zero]
    have h_integrable : Integrable (fun x ↦ W (R x) * L (α / W (R x)) x) μ := by
      rw [← h_int_eq]
      have hm_step : Measurable fun x ↦ kFdrStepUpRejectionSet k α (fun j ↦ P j x) :=
        measurable_kFdrStepUpRejectionSet k α hP_meas
      have hm_fdp : Measurable fun T : Finset ι ↦
          if k ≤ Statistics.falseDiscoveries H μ T
          then (Statistics.falseDiscoveries H μ T : ℝ) / max (#T : ℝ) (k : ℝ)
          else 0 := measurable_of_finset_domain _
      refine Integrable.of_bound (hm_fdp.comp hm_step).aestronglyMeasurable 1
        (ae_of_all μ fun x ↦ ?_)
      set T := kFdrStepUpRejectionSet k α (fun j ↦ P j x)
      by_cases hle : k ≤ Statistics.falseDiscoveries H μ T
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, Real.norm_of_nonneg (by positivity),
          div_le_one (by positivity)]
        exact (Nat.cast_le.mpr (Statistics.falseDiscoveries_le_card H μ T)).trans
          (le_max_left _ _)
      · simp [hle]
    have hL_zero : ∀ x, R x = 0 → L (α / W (R x)) x = 0 := fun x hx ↦ by
      have hcard0 : #(S_base (α / W (R x)) (fun j ↦ P j x)) = 0 := by
        rw [← gelsRejectionSet_def S_base W α, h_eq_step x, h_card x, hx]
      have hem : S_base (α / W (R x)) (fun j ↦ P j x) = ∅ := Finset.card_eq_zero.mp hcard0
      have hnot : ¬ (k ≤ 0) := by omega
      simp [L, hem, hnot]
    have hcard_meas : Measurable (Finset.card : Finset ι → ℕ) := measurable_of_finset_domain _
    have hR_meas : ∀ r ∈ Finset.Icc 0 (Fintype.card ι),
        Measurable fun p : ι → ℝ ↦ #(S_base (α / W r) p) := fun r _ ↦
      hcard_meas.comp (measurable_kFdrSingleStepRejectionSet k (α / W r) measurable_pi_apply)
    have hR_anti : ∀ r ∈ Finset.Icc 0 (Fintype.card ι),
        Antitone fun p : ι → ℝ ↦ #(S_base (α / W r) p) := fun r _ _ _ hpq ↦
      Finset.card_le_card (kFdrSingleStepRejectionSet_anti_pvalues k _ hpq)
    rw [kFdr_def, h_int_eq]
    exact gels_error_control hP_meas (Fintype.card ι) hα_pos hW_pos hW_anti
      (fun β p ↦ #(S_base β p)) hR_meas hR_anti hL_zero h_integrable
      (kFdr_gelsDecomposition H hk₁ hk_le hP_meas hP_indep hP_unif)

end GeneralizedFDR

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Statistics.bhUniformWitnessMeasure`
(`Fin 2 → ℝ`) verifying that `kFdr_le` holds simultaneously for `k = 1` and `k = 2`. -/
theorem generalizedFDR_nonvacuity_witness :
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦
      if i = 0 then {Statistics.bhUniformWitnessMeasure} else ∅
    let H_all : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun _ ↦
      {Statistics.bhUniformWitnessMeasure}
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    Nontrivial (Fin 2) ∧
      kFdr H Statistics.bhUniformWitnessMeasure 1
          (fun x ↦ kFdrStepUpRejectionSet 1 (1 / 4 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) ∧
      kFdr H_all Statistics.bhUniformWitnessMeasure 2
          (fun x ↦ kFdrStepUpRejectionSet 2 (1 / 4 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) := by
  intro H H_all P
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun P Statistics.bhUniformWitnessMeasure :=
    Statistics.bhUniformWitness_iIndepFun
  have hunif : ∀ i ∈ Statistics.trueNulls H Statistics.bhUniformWitnessMeasure,
      IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i) :=
    fun i _ u hu ↦ (Statistics.bhUniformWitness_marginal i ⟨hu.1.le, hu.2.le⟩).le
  have hunif_all : ∀ i ∈ Statistics.trueNulls H_all Statistics.bhUniformWitnessMeasure,
      IsSuperUniformOn Statistics.bhUniformWitnessMeasure (P i) :=
    fun i _ u hu ↦ (Statistics.bhUniformWitness_marginal i ⟨hu.1.le, hu.2.le⟩).le
  exact ⟨inferInstance,
    kFdr_le H (k := 1) le_rfl (by simp) (α := 1 / 4) (by norm_num) hmeas hind hunif,
    kFdr_le H_all (k := 2) (by decide) (by simp) (α := 1 / 4) (by norm_num)
      hmeas hind hunif_all⟩

end Witness

end Papers.arxiv_1812_00258
