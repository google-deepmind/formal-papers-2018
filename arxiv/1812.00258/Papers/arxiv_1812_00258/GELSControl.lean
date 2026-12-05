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

public import Papers.arxiv_1812_00258.GELS
public import Papers.arxiv_1812_00258.PositiveDependence

/-!
# Conditions C1--C3, the GELS Error Control Theorem, and FDR Control

Formalizes Conditions C1--C3 (`GELSDecomposition`), Remark 3.5 (`gelsBase_error_control`),
Theorem 3.1 (`\label{THM_COMPOSITE}`, Section 9.2 proofs: `gels_error_control_of_count`,
`gels_error_control`), Remark 3.7 (`gels_penalized_fdr_le`), `gels_fdr_le`, and BH FDR control
under PRDS (`bh_fdr_le_of_isPRDS`) from Section 3 of Guo, Lynch, and Romano
(`arXiv:1812.00258v1`).

## Main declarations

- `Papers.arxiv_1812_00258.GELSDecomposition`,
  `Papers.arxiv_1812_00258.gelsBase_error_control`
- `Papers.arxiv_1812_00258.gels_error_control_of_count`,
  `Papers.arxiv_1812_00258.gels_error_control`
- `Papers.arxiv_1812_00258.gels_penalized_fdr_le`, `Papers.arxiv_1812_00258.gels_fdr_le`,
  `Papers.arxiv_1812_00258.bh_fdr_le_of_isPRDS`
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

section CompositeTheorem

/-- Decomposition data verifying **Conditions C1, C2, and C3** for a base error
measure `L : ℝ → 𝒳 → ℝ` under measure `μ` and `p`-values `P : ι → 𝒳 → ℝ`. -/
structure GELSDecomposition {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (P : ι → 𝒳 → ℝ) (L : ℝ → 𝒳 → ℝ) where
  /-- Index type of binary error components. -/
  κ : Type*
  [fintypeKappa : Fintype κ]
  /-- Nonnegative scaling weights `w_i` on binary indicators. -/
  w : κ → ℝ
  hw_nonneg : ∀ i, 0 ≤ w i
  /-- Binary error events `E_i(β) = {x | L_i(β, x) > 0}`. -/
  E : κ → ℝ → Set 𝒳
  hE_meas : ∀ i, ∀ β > 0, MeasurableSet (E i β)
  hE_mono : ∀ i, ∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ → E i β₁ ⊆ E i β₂
  /-- Local error rate constants `c_i ≥ 0` with `∑ i, c_i ≤ 1`. -/
  c : κ → ℝ
  hc_nonneg : ∀ i, 0 ≤ c i
  hc_sum : ∑ i : κ, c i ≤ 1
  /-- **Condition C1**: `L(β) ≤ ∑_i w_i I(E_i(β))` for every `β > 0`. -/
  c1 : ∀ β > 0, ∀ x, L β x ≤ ∑ i : κ, w i * (E i β).indicator (fun _ ↦ (1 : ℝ)) x
  /-- **Condition C2**: `E[L_i(β)] ≤ c_i β` for every `β > 0`. -/
  c2 : ∀ i, ∀ β > 0, w i * μ.real (E i β) ≤ c i * β
  /-- **Condition C3**: positive dependence `IsPositiveDependentError μ P (E_i)` for each `i`. -/
  c3 : ∀ i, IsPositiveDependentError μ P (E i)

attribute [local instance] GELSDecomposition.fintypeKappa

/-- **Base error control under Conditions C1--C2**: if Conditions C1 and C2 hold
(`GELSDecomposition`), then `E[L(β)] ≤ β` for every `β > 0`. -/
theorem gelsBase_error_control {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {P : ι → 𝒳 → ℝ} {L : ℝ → 𝒳 → ℝ}
    {β : ℝ} (hβ : 0 < β) (hL_int : Integrable (L β) μ)
    (decomp : GELSDecomposition μ P L) :
    ∫ x, L β x ∂μ ≤ β := by
  let _ := decomp.fintypeKappa
  have h_term_int (i : decomp.κ) :
      Integrable (fun x ↦ decomp.w i * (decomp.E i β).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    ((integrable_const (1 : ℝ)).indicator (decomp.hE_meas i β hβ)).const_mul _
  calc
    ∫ x, L β x ∂μ
      ≤ ∫ x, ∑ i : decomp.κ, decomp.w i * (decomp.E i β).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        integral_mono hL_int
          (MeasureTheory.integrable_finsetSum _ fun i _ ↦ h_term_int i) (decomp.c1 β hβ)
    _ = ∑ i : decomp.κ, ∫ x, decomp.w i * (decomp.E i β).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        MeasureTheory.integral_finsetSum _ fun i _ ↦ h_term_int i
    _ = ∑ i : decomp.κ, decomp.w i * μ.real (decomp.E i β) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, integral_indicator (decomp.hE_meas i β hβ),
            setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i : decomp.κ, decomp.c i * β := Finset.sum_le_sum fun i _ ↦ decomp.c2 i β hβ
    _ = (∑ i : decomp.κ, decomp.c i) * β := (Finset.sum_mul _ _ _).symm
    _ ≤ β := mul_le_of_le_one_left hβ.le decomp.hc_sum

private theorem abel_summation_Icc {r₀ m : ℕ} {q a : ℕ → ℝ}
    (hq_le_one : q r₀ ≤ 1)
    (hq_anti : ∀ r ∈ Finset.Icc r₀ (m - 1), q (r + 1) ≤ q r)
    (ha_le : ∀ r ∈ Finset.Icc r₀ m, a r ≤ q r - (if r < m then q (r + 1) else 0)) :
    ∑ r ∈ Finset.Icc r₀ m, a r ≤ 1 := by
  by_cases hrm : r₀ ≤ m
  · have h_tele : ∀ d ≤ m - r₀,
        ∑ r ∈ Finset.Icc r₀ (r₀ + d), (q r - (if r < m then q (r + 1) else 0)) ≤
          q r₀ - (if r₀ + d < m then q (r₀ + d + 1) else 0) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : r₀ + d < m := by omega
        rw [show r₀ + (d + 1) = (r₀ + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
        have hih := ih (by omega)
        simp only [hlt, ↓reduceIte] at hih
        have hanti := hq_anti (r₀ + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        linarith
    have htot := h_tele (m - r₀) le_rfl
    rw [Nat.add_sub_of_le hrm] at htot
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero] at htot
    linarith [Finset.sum_le_sum ha_le]
  · simp [Finset.Icc_eq_empty hrm]

private lemma condExpEvent_sub_indicator {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {P : ι → 𝒳 → ℝ}
    {R : 𝒳 → ℕ} (hR_meas : Measurable R) (r : ℕ)
    {E : Set 𝒳} (hE_pos : 0 < μ.real E) {φ : (ι → ℝ) → ℝ}
    (hφ_eq : ∀ x, (if r + 1 ≤ R x then (0 : ℝ) else 1) = φ (fun j ↦ P j x)) :
    condExpEvent μ E (fun x ↦ φ (fun j ↦ P j x)) =
      1 - μ.real ({x | r + 1 ≤ R x} ∩ E) / μ.real E := by
  rw [condExpEvent_def]
  have h_fun : (fun x ↦ φ (fun j ↦ P j x)) =
      fun x ↦ 1 - (if r + 1 ≤ R x then (1 : ℝ) else 0) := by
    ext x; have hx := hφ_eq x; split_ifs at hx ⊢ <;> linarith
  have h_ind_meas : MeasurableSet {x | r + 1 ≤ R x} := measurableSet_le measurable_const hR_meas
  have h_ind_eq : (fun x ↦ if r + 1 ≤ R x then (1 : ℝ) else 0) =
      {x | r + 1 ≤ R x}.indicator (fun _ ↦ (1 : ℝ)) := by ext x; simp [Set.indicator]
  have h_int_ind : IntegrableOn (fun x ↦ if r + 1 ≤ R x then (1 : ℝ) else 0) E μ := by
    rw [h_ind_eq]; exact ((integrable_const (1 : ℝ)).indicator h_ind_meas).integrableOn
  rw [h_fun, integral_sub (integrableOn_const (hs := measure_ne_top μ _)) h_int_ind,
    setIntegral_const, smul_eq_mul, mul_one, h_ind_eq,
    setIntegral_indicator h_ind_meas, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm, sub_div, div_self hE_pos.ne']

/-- Count-level Abel summation engine for composite GELS error control (`\label{THM_COMPOSITE}`). -/
theorem gels_error_control_of_count {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} (m : ℕ) {W : ℕ → ℝ} {α : ℝ}
    (hα : 0 < α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    {R : 𝒳 → ℕ} (hR_le : ∀ x, R x ≤ m) (hR_meas : Measurable R)
    (hR_anti : ∀ r : ℕ, 1 ≤ r →
      ∃ (φ : (ι → ℝ) → ℝ), Measurable φ ∧ Monotone φ ∧ (∃ C : ℝ, ∀ y, |φ y| ≤ C) ∧
        ∀ x, (if r ≤ R x then (0 : ℝ) else 1) = φ (fun j ↦ P j x))
    {L : ℝ → 𝒳 → ℝ} (hL_zero : ∀ x, R x = 0 → L (α / W (R x)) x = 0)
    (hL_int : Integrable (fun x ↦ W (R x) * L (α / W (R x)) x) μ)
    (decomp : GELSDecomposition μ P L) :
    ∫ x, W (R x) * L (α / W (R x)) x ∂μ ≤ α := by
  classical
  let _ := decomp.fintypeKappa
  have h_ptwise : ∀ x, W (R x) * L (α / W (R x)) x ≤
      ∑ i : decomp.κ, decomp.w i *
        (if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) := by
    intro x
    rcases Nat.eq_zero_or_pos (R x) with h0 | h1
    · rw [hL_zero x h0, mul_zero]; simp [h0]
    · have hWR_pos := hW_pos (R x) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hR_le x⟩)
      refine (mul_le_mul_of_nonneg_left
        (decomp.c1 (α / W (R x)) (div_pos hα hWR_pos) x) hWR_pos.le).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : x ∈ decomp.E i (α / W (R x))
      · rw [Set.indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, hx⟩ h]; ring
      · rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx]; ring
  have h_piece_meas (i : decomp.κ) (r : ℕ) (hr : r ∈ Finset.Icc 1 m) :
      MeasurableSet ({y | R y = r} ∩ decomp.E i (α / W r)) :=
    (measurableSet_eq_fun hR_meas measurable_const).inter
      (decomp.hE_meas i (α / W r) (div_pos hα
        (hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, (Finset.mem_Icc.mp hr).2⟩))))
  have h_term_eq (i : decomp.κ) :
      (fun x ↦ if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) =
        fun x ↦ ∑ r ∈ Finset.Icc 1 m,
          ({y | R y = r} ∩ decomp.E i (α / W r)).indicator (fun _ ↦ W r) x := by
    ext x
    rcases Nat.eq_zero_or_pos (R x) with h0 | h1
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      exact (Finset.sum_eq_zero fun r hr ↦ by
        have hne : R x ≠ r := by have := (Finset.mem_Icc.mp hr).1; omega
        simp [Set.indicator, hne]).symm
    · rw [eq_comm, Finset.sum_eq_single (R x)]
      · by_cases hx : x ∈ decomp.E i (α / W (R x))
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, hx⟩ h, Set.indicator_of_mem
            (show x ∈ {y | R y = R x} ∩ decomp.E i (α / W (R x)) from ⟨rfl, hx⟩)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx, Set.indicator_of_notMem
            (show x ∉ {y | R y = R x} ∩ decomp.E i (α / W (R x)) from fun h ↦ hx h.2)]
      · intro r _ hne; simp [Set.indicator, hne.symm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨h1, hR_le x⟩) hnot
  have h_term_int (i : decomp.κ) :
      Integrable (fun x ↦ if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) μ := by
    rw [h_term_eq i]
    exact MeasureTheory.integrable_finsetSum _ fun r hr ↦
      (integrable_const (W r)).indicator (h_piece_meas i r hr)
  have h_int_le : ∫ x, W (R x) * L (α / W (R x)) x ∂μ ≤
      ∑ i : decomp.κ, decomp.w i *
        ∫ x, (if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) ∂μ := by
    refine (integral_mono hL_int (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      (h_term_int i).const_mul _) h_ptwise).trans_eq ?_
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ (h_term_int i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have h_each_i : ∀ i : decomp.κ,
      decomp.w i * ∫ x, (if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) ∂μ ≤
        decomp.c i * α := by
    intro i
    let β : ℕ → ℝ := fun r ↦ α / W r
    have hβ_pos : ∀ r ∈ Finset.Icc 1 m, 0 < β r := fun r hr ↦
      div_pos hα (hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, (Finset.mem_Icc.mp hr).2⟩))
    have h_decomp_int :
        (∫ x, (if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) ∂μ) =
          ∑ r ∈ Finset.Icc 1 m, W r * μ.real ({x | R x = r} ∩ decomp.E i (β r)) := by
      rw [h_term_eq i, MeasureTheory.integral_finsetSum _ fun r hr ↦
        (integrable_const (W r)).indicator (h_piece_meas i r hr)]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [integral_indicator (h_piece_meas i r hr), setIntegral_const, smul_eq_mul, mul_comm]
    rw [h_decomp_int, Finset.mul_sum]
    by_cases hci0 : decomp.c i = 0
    · rw [hci0, zero_mul]
      refine Finset.sum_nonpos fun r hr ↦ ?_
      have hWr_pos := hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, (Finset.mem_Icc.mp hr).2⟩)
      have hwi_zero : decomp.w i * μ.real (decomp.E i (β r)) = 0 :=
        le_antisymm ((decomp.c2 i (β r) (hβ_pos r hr)).trans (by simp [hci0]))
          (mul_nonneg (decomp.hw_nonneg i) MeasureTheory.measureReal_nonneg)
      have hsub : decomp.w i * μ.real ({x | R x = r} ∩ decomp.E i (β r)) ≤ 0 :=
        (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right)
          (decomp.hw_nonneg i)).trans_eq hwi_zero
      nlinarith
    · have hci_pos : 0 < decomp.c i := lt_of_le_of_ne (decomp.hc_nonneg i) (Ne.symm hci0)
      have h_term_zero : ∀ r, ¬ (0 < μ.real (decomp.E i (β r))) →
          decomp.w i * (W r * μ.real ({x | R x = r} ∩ decomp.E i (β r))) = 0 := fun r hnot ↦ by
        have hm0 : μ.real (decomp.E i (β r)) = 0 :=
          le_antisymm (not_lt.mp hnot) MeasureTheory.measureReal_nonneg
        have hsub0 : μ.real ({x | R x = r} ∩ decomp.E i (β r)) = 0 :=
          le_antisymm ((measureReal_mono Set.inter_subset_right).trans hm0.le)
            MeasureTheory.measureReal_nonneg
        simp [hsub0]
      let posSet : Finset ℕ := (Finset.Icc 1 m).filter fun r ↦ 0 < μ.real (decomp.E i (β r))
      by_cases hpos_empty : posSet = ∅
      · rw [Finset.sum_eq_zero fun r hr ↦ h_term_zero r fun hlt ↦
          Finset.notMem_empty r (hpos_empty ▸ Finset.mem_filter.mpr ⟨hr, hlt⟩)]
        exact mul_nonneg hci_pos.le hα.le
      · have hpos_ne : posSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpos_empty
        set r₀ := posSet.min' hpos_ne
        have hr₀_mem : r₀ ∈ posSet := Finset.min'_mem posSet hpos_ne
        have hr₀_icc : r₀ ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hr₀_mem).1
        have hr₀_bounds := Finset.mem_Icc.mp hr₀_icc
        have hr₀_pos : 0 < μ.real (decomp.E i (β r₀)) := (Finset.mem_filter.mp hr₀_mem).2
        have h_all_pos : ∀ r ∈ Finset.Icc r₀ m, 0 < μ.real (decomp.E i (β r)) := fun r hr ↦ by
          rw [Finset.mem_Icc] at hr
          have hW_le := hW_anti ⟨Nat.zero_le r₀, hr₀_bounds.2⟩ ⟨Nat.zero_le r, hr.2⟩ hr.1
          have hWr_pos := hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr.2⟩)
          exact lt_of_lt_of_le hr₀_pos (measureReal_mono (decomp.hE_mono i (hβ_pos r₀ hr₀_icc)
            (div_le_div_of_nonneg_left hα.le hWr_pos hW_le)))
        have h_sum_split :
            ∑ r ∈ Finset.Icc 1 m, decomp.w i * (W r * μ.real ({x | R x = r} ∩ decomp.E i (β r))) =
              ∑ r ∈ Finset.Icc r₀ m,
                decomp.w i * (W r * μ.real ({x | R x = r} ∩ decomp.E i (β r))) := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_left hr₀_bounds.1) fun r hr hnot ↦ ?_
          have hlt : r < r₀ := by rw [Finset.mem_Icc] at hr hnot; omega
          exact h_term_zero r fun hpos ↦
            not_lt.mpr (Finset.min'_le posSet r (Finset.mem_filter.mpr ⟨hr, hpos⟩)) hlt
        have h_cond_step : ∀ r ∈ Finset.Icc r₀ (m - 1),
            μ.real ({x | r + 1 ≤ R x} ∩ decomp.E i (β (r + 1))) /
                μ.real (decomp.E i (β (r + 1))) ≤
              μ.real ({x | r + 1 ≤ R x} ∩ decomp.E i (β r)) / μ.real (decomp.E i (β r)) := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          have hm_r := h_all_pos r (Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)
          have hm_r1 := h_all_pos (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hW_le := hW_anti ⟨Nat.zero_le r, by omega⟩ ⟨Nat.zero_le _, by omega⟩
            (by omega : r ≤ r + 1)
          have hWr1_pos := hW_pos (r + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
          have hβr_pos := hβ_pos r (Finset.mem_Icc.mpr ⟨hr₀_bounds.1.trans hr.1, by omega⟩)
          obtain ⟨φ, hφ_meas, hφ_mono, hφ_bdd, hφ_eq⟩ := hR_anti (r + 1) (by omega)
          have h_cond_le := decomp.c3 i φ hφ_meas hφ_mono hφ_bdd hβr_pos
            (div_le_div_of_nonneg_left hα.le hWr1_pos hW_le) hm_r
          rw [condExpEvent_sub_indicator hR_meas r hm_r hφ_eq,
            condExpEvent_sub_indicator hR_meas r hm_r1 hφ_eq] at h_cond_le
          exact (sub_le_sub_iff_left 1).mp h_cond_le
        rw [h_sum_split, ← div_le_one (mul_pos hci_pos hα), div_eq_mul_inv, Finset.sum_mul]
        let q : ℕ → ℝ := fun r ↦
          μ.real ({x | r ≤ R x} ∩ decomp.E i (β r)) / μ.real (decomp.E i (β r))
        refine abel_summation_Icc (q := q)
          (by rw [div_le_one hr₀_pos]; exact measureReal_mono Set.inter_subset_right)
          (fun r hr ↦ (h_cond_step r hr).trans (div_le_div_of_nonneg_right
            (measureReal_mono fun _ hx ↦ ⟨Nat.le_of_succ_le hx.1, hx.2⟩)
            (h_all_pos r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
              by have := (Finset.mem_Icc.mp hr).2; omega⟩)).le))
          fun r hr ↦ ?_
        rcases Finset.mem_Icc.mp hr with ⟨hr_ge, hr_le⟩
        have hr_icc : r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hr₀_bounds.1.trans hr_ge, hr_le⟩
        have hm_r := h_all_pos r hr
        have hWr_pos := hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr_le⟩)
        have hE_meas := decomp.hE_meas i (β r) (hβ_pos r hr_icc)
        have h_eq_split : μ.real ({x | R x = r} ∩ decomp.E i (β r)) =
            μ.real ({x | r ≤ R x} ∩ decomp.E i (β r)) -
              (if r < m then μ.real ({x | r + 1 ≤ R x} ∩ decomp.E i (β r)) else 0) := by
          by_cases hlt : r < m
          · simp only [hlt, ↓reduceIte]
            have hunion : ({x | r ≤ R x} ∩ decomp.E i (β r)) =
                ({x | R x = r} ∩ decomp.E i (β r)) ∪
                  ({x | r + 1 ≤ R x} ∩ decomp.E i (β r)) := by
              ext x; by_cases hx : x ∈ decomp.E i (β r) <;> simp [hx]; omega
            have hdisj : Disjoint ({x | R x = r} ∩ decomp.E i (β r))
                ({x | r + 1 ≤ R x} ∩ decomp.E i (β r)) :=
              Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hx₁ hx₂; omega
            rw [hunion, measureReal_union hdisj
              ((measurableSet_le measurable_const hR_meas).inter hE_meas), add_sub_cancel_right]
          · simp only [hlt, ↓reduceIte, sub_zero]
            congr 1; ext x; have hx_le := hR_le x
            by_cases hx : x ∈ decomp.E i (β r) <;> simp [hx]; omega
        have h_le_q_diff :
            μ.real ({x | R x = r} ∩ decomp.E i (β r)) / μ.real (decomp.E i (β r)) ≤
              q r - (if r < m then q (r + 1) else 0) := by
          rw [h_eq_split, sub_div]; dsimp [q]
          refine sub_le_sub_left ?_ _
          by_cases hlt : r < m
          · simp only [hlt, ↓reduceIte]
            exact h_cond_step r (Finset.mem_Icc.mpr ⟨hr_ge, by omega⟩)
          · simp [hlt]
        have h_id : decomp.w i * (W r * μ.real ({x | R x = r} ∩ decomp.E i (β r))) *
              (decomp.c i * α)⁻¹ =
            (decomp.w i * μ.real (decomp.E i (β r)) * (decomp.c i * β r)⁻¹) *
              (μ.real ({x | R x = r} ∩ decomp.E i (β r)) / μ.real (decomp.E i (β r))) := by
          dsimp [β] at hm_r ⊢; field_simp [hm_r.ne', hWr_pos.ne', hci_pos.ne', hα.ne']
        have h_ratio_le : decomp.w i * μ.real (decomp.E i (β r)) * (decomp.c i * β r)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (mul_pos hci_pos (hβ_pos r hr_icc)), one_mul]
          exact decomp.c2 i (β r) (hβ_pos r hr_icc)
        calc
          decomp.w i * (W r * μ.real ({x | R x = r} ∩ decomp.E i (β r))) * (decomp.c i * α)⁻¹
            = _ := h_id
          _ ≤ μ.real ({x | R x = r} ∩ decomp.E i (β r)) / μ.real (decomp.E i (β r)) :=
              mul_le_of_le_one_left (div_nonneg MeasureTheory.measureReal_nonneg hm_r.le)
                h_ratio_le
          _ ≤ q r - (if r < m then q (r + 1) else 0) := h_le_q_diff
  calc
    ∫ x, W (R x) * L (α / W (R x)) x ∂μ
      ≤ ∑ i : decomp.κ, decomp.w i *
          ∫ x, (if 1 ≤ R x ∧ x ∈ decomp.E i (α / W (R x)) then W (R x) else 0) ∂μ := h_int_le
    _ ≤ ∑ i : decomp.κ, decomp.c i * α := Finset.sum_le_sum fun i _ ↦ h_each_i i
    _ = (∑ i : decomp.κ, decomp.c i) * α := (Finset.sum_mul _ _ _).symm
    _ ≤ α := mul_le_of_le_one_left hα.le decomp.hc_sum

/-- **Composite GELS error control** (`\label{THM_COMPOSITE}`): if `0 < α`, `W` is positive and
non-increasing on `{0, ..., m}`, `R_base (α / W r)` is measurable and antitone in `p` for `r ∈
{0, ..., m}`, `L` vanishes when `gelsCount = 0`, and `GELSDecomposition μ P L` holds, then
`E[W(R) L(α / W(R))] ≤ α`. -/
theorem gels_error_control {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (m : ℕ) {W : ℕ → ℝ} {α : ℝ}
    (hα : 0 < α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (R_base : ℝ → (ι → ℝ) → ℕ)
    (hR_meas : ∀ r ∈ Finset.Icc 0 m, Measurable (R_base (α / W r)))
    (hR_anti : ∀ r ∈ Finset.Icc 0 m, Antitone (R_base (α / W r)))
    {L : ℝ → 𝒳 → ℝ}
    (hL_zero : ∀ x, gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α = 0 →
      L (α / W (gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α)) x = 0)
    (hL_int : Integrable (fun x ↦
      W (gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α) *
        L (α / W (gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α)) x) μ)
    (decomp : GELSDecomposition μ P L) :
    ∫ x, W (gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α) *
      L (α / W (gelsCount m W (fun β ↦ R_base β (fun j ↦ P j x)) α)) x ∂μ ≤ α := by
  let R_p : (ι → ℝ) → ℕ := fun p ↦ gelsCount m W (fun β ↦ R_base β p) α
  have hRp_meas : Measurable R_p := measurable_gelsCount_pvalues m W α hR_meas
  have hRp_anti : Antitone R_p := gelsCount_anti_pvalues_on m W α hR_anti
  have hR_anti' : ∀ r : ℕ, 1 ≤ r →
      ∃ (φ : (ι → ℝ) → ℝ), Measurable φ ∧ Monotone φ ∧ (∃ C : ℝ, ∀ y, |φ y| ≤ C) ∧
        ∀ x, (if r ≤ R_p (fun j ↦ P j x) then (0 : ℝ) else 1) = φ (fun j ↦ P j x) := by
    intro r _
    refine ⟨fun p ↦ if r ≤ R_p p then (0 : ℝ) else 1,
      Measurable.ite (measurableSet_le measurable_const hRp_meas)
        measurable_const measurable_const,
      fun p q hpq ↦ ?_, ⟨1, fun y ↦ by by_cases h : r ≤ R_p y <;> simp [h]⟩, fun _ ↦ rfl⟩
    dsimp only; have hle := hRp_anti hpq
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  exact gels_error_control_of_count m hα hW_pos hW_anti (fun _ ↦ gelsCount_le _ _ _ _)
    (measurable_gelsCount m W α hR_meas hP_meas) hR_anti' hL_zero hL_int decomp

/-- **Penalized FDR control**: penalized false discovery rate control `E[W(R) V] ≤ α` under
Conditions C1--C3 (`GELSDecomposition`) for any positive non-increasing `W` on `{0, ..., #ι}`. -/
theorem gels_penalized_fdr_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    {W : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hW_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 (Fintype.card ι)))
    (S_base : ℝ → (ι → ℝ) → Finset ι)
    (hS_mono : ∀ x, MonotoneOn (fun β ↦ #(S_base β (fun j ↦ P j x))) (Set.Ici 0))
    (hS_meas : ∀ β > 0, Measurable (S_base β))
    (hS_anti : ∀ β > 0, Antitone (fun p ↦ #(S_base β p)))
    (decomp : GELSDecomposition μ P
      (fun β x ↦ (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ))) :
    ∫ x, W (#(gelsRejectionSet S_base W α (fun j ↦ P j x))) *
      (Statistics.falseDiscoveries H μ
        (gelsRejectionSet S_base W α (fun j ↦ P j x)) : ℝ) ∂μ ≤ α := by
  let R : 𝒳 → ℕ := fun x ↦ gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β (fun j ↦ P j x))) α
  let L : ℝ → 𝒳 → ℝ := fun β x ↦
    (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ)
  have hβ_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), 0 < α / W r := fun r hr ↦
    div_pos hα (hW_pos r hr)
  have hcard_meas : Measurable (Finset.card : Finset ι → ℕ) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hS_card : ∀ x, #(gelsRejectionSet S_base W α (fun j ↦ P j x)) = R x := fun x ↦
    card_gelsRejectionSet_eq_gelsCount S_base hα.le hW_pos hW_anti (hS_mono x)
  have h_eq : (fun x ↦ W (#(gelsRejectionSet S_base W α (fun j ↦ P j x))) *
      (Statistics.falseDiscoveries H μ (gelsRejectionSet S_base W α (fun j ↦ P j x)) : ℝ)) =
      fun x ↦ W (R x) * L (α / W (R x)) x := by
    ext x; rw [hS_card x, gelsRejectionSet_def]
  have hL_zero : ∀ x, R x = 0 → L (α / W (R x)) x = 0 := fun x h0 ↦ by
    have hcard0 : #(S_base (α / W (R x)) (fun j ↦ P j x)) = 0 := by
      rw [← gelsRejectionSet_def S_base W α, hS_card x]; exact h0
    simp [L, Finset.card_eq_zero.mp hcard0]
  have h_int : Integrable (fun x ↦ W (R x) * L (α / W (R x)) x) μ := by
    rw [← h_eq]
    have hS_meas_rej := measurable_gelsRejectionSet S_base W α
      (fun r hr ↦ hS_meas (α / W r) (hβ_pos r hr)) hP_meas
    have h_dom_meas : Measurable (fun S : Finset ι ↦
        W (#S) * (Statistics.falseDiscoveries H μ S : ℝ)) :=
      fun _ _ ↦ (Set.toFinite _).measurableSet
    refine Integrable.of_bound (h_dom_meas.comp hS_meas_rej).aestronglyMeasurable
      (W 0 * (Fintype.card ι : ℝ)) (ae_of_all μ fun x ↦ ?_)
    set S := gelsRejectionSet S_base W α (fun j ↦ P j x)
    have hS_le : #S ≤ Fintype.card ι := Finset.card_le_univ S
    rw [Real.norm_of_nonneg (mul_nonneg
      (hW_pos (#S) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hS_le⟩)).le (Nat.cast_nonneg _))]
    exact mul_le_mul (hW_anti ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hS_le⟩ (Nat.zero_le _))
      (by exact_mod_cast (Statistics.falseDiscoveries_le_card H μ S).trans hS_le)
      (Nat.cast_nonneg _) (hW_pos 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).le
  rw [h_eq]
  exact gels_error_control hP_meas (Fintype.card ι) hα hW_pos hW_anti (fun β p ↦ #(S_base β p))
    (fun r hr ↦ hcard_meas.comp (hS_meas (α / W r) (hβ_pos r hr)))
    (fun r hr ↦ hS_anti (α / W r) (hβ_pos r hr)) hL_zero h_int decomp

/-- Specialization of `gels_error_control` (`\label{THM_COMPOSITE}`) to the False Discovery Rate
(`Statistics.fdr H μ S_GELS ≤ α`) with `W(r) = 1 / max(r, 1)` and
`L = Statistics.falseDiscoveries H μ`. -/
theorem gels_fdr_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    {α : ℝ} (hα : 0 < α)
    (S_base : ℝ → (ι → ℝ) → Finset ι)
    (hS_mono : ∀ x, MonotoneOn (fun β ↦ #(S_base β (fun j ↦ P j x))) (Set.Ici 0))
    (hS_meas : ∀ β > 0, Measurable (S_base β))
    (hS_anti : ∀ β > 0, Antitone (fun p ↦ #(S_base β p)))
    (decomp : GELSDecomposition μ P
      (fun β x ↦ (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ))) :
    Statistics.fdr H μ
        (fun x ↦ gelsRejectionSet S_base (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x)) ≤
      α := by
  let W : ℕ → ℝ := fun r ↦ 1 / max (r : ℝ) 1
  have h_fdp_eq : (fun x ↦ Statistics.fdp H μ
      (gelsRejectionSet S_base W α (fun j ↦ P j x))) =
      fun x ↦ W (#(gelsRejectionSet S_base W α (fun j ↦ P j x))) *
        (Statistics.falseDiscoveries H μ
          (gelsRejectionSet S_base W α (fun j ↦ P j x)) : ℝ) := by
    ext x; rw [Statistics.fdp_def]; dsimp [W]; ring
  rw [Statistics.fdr_def, h_fdp_eq]
  exact gels_penalized_fdr_le H hP_meas hα (fun r _ ↦ by positivity)
    (fun _ _ _ _ hr ↦ one_div_le_one_div_of_le (by positivity)
      (max_le_max_right 1 (Nat.cast_le.mpr hr)))
    S_base hS_mono hS_meas hS_anti decomp

/-- Benjamini--Hochberg FDR control under **PRDS** (`isPRDS`): for `0 ≤ α`, if all
`p`-values are measurable, satisfy `isPRDS H μ P`, and true-null `p`-values are marginally
super-uniform (`IsSuperUniformOn`), then
`Statistics.fdr H μ (fun x ↦ Statistics.bhRejectionSet α (fun j ↦ P j x)) ≤ α`. -/
theorem bh_fdr_le_of_isPRDS {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : ι → 𝒳 → ℝ} {α : ℝ} (hα : 0 ≤ α) (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ (fun x ↦ Statistics.bhRejectionSet α (fun j ↦ P j x)) ≤ α := by
  classical
  by_cases hι : IsEmpty ι
  · have hem (x : 𝒳) : Statistics.bhRejectionSet α (fun j ↦ P j x) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    simp [Statistics.fdr_def, hem, hα]
  · rw [not_isEmpty_iff] at hι
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hN_null : μ (⋃ i ∈ Statistics.trueNulls H μ, {x | P i x ≤ 0}) = 0 := by
        refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq ?_) bot_le
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hr0 : μ.real {x | P i x ≤ 0} = 0 := le_antisymm
          ((hP_unif i hi).measureReal_le_of_nonneg le_rfl) MeasureTheory.measureReal_nonneg
        rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at hr0
      have h_ae : ∀ᵐ x ∂μ,
          Statistics.fdp H μ (Statistics.bhRejectionSet 0 (fun j ↦ P j x)) = 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
        have hmem_empty : Statistics.bhRejectionSet 0 (fun j ↦ P j x) ∩
            Statistics.trueNulls H μ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rw [Finset.mem_inter, Statistics.bhRejectionSet_def, Statistics.mem_stepUpSet_iff] at hi
          exact hx (Set.mem_biUnion hi.2 (by simpa [Statistics.bhThreshold_def] using hi.1.2))
        simp [Statistics.fdp_def, Statistics.falseDiscoveries_def, hmem_empty]
      rw [Statistics.fdr_def, integral_eq_zero_of_ae h_ae]
    · let S_base : ℝ → (ι → ℝ) → Finset ι := fun β q ↦
        @Finset.filter ι (fun i ↦ q i ≤ β / (Fintype.card ι : ℝ))
          (Classical.decPred _) Finset.univ
      have h_eq_gels : (fun x ↦ Statistics.bhRejectionSet α (fun j ↦ P j x)) =
          fun x ↦ gelsRejectionSet S_base (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x) :=
        funext fun x ↦ (gelsRejectionSet_bonferroni_eq_bh hα (fun j ↦ P j x)).symm
      rw [h_eq_gels]
      have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hS_mono : ∀ x, MonotoneOn (fun β ↦ #(S_base β (fun j ↦ P j x))) (Set.Ici 0) :=
        fun x _ _ _ _ hβ ↦ Finset.card_le_card fun i hi ↦ by
          simp only [S_base, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.trans (div_le_div_of_nonneg_right hβ hm_pos.le)
      have hS_meas : ∀ β > 0, Measurable (S_base β) := fun β _ ↦ by
        rw [measurable_finset_iff]
        intro i
        refine measurableSet_setOfPred.mp ?_
        have hset : {q : ι → ℝ | i ∈ S_base β q} =
            {q : ι → ℝ | q i ≤ β / (Fintype.card ι : ℝ)} := by ext q; simp [S_base]
        rw [hset]
        exact measurableSet_le (measurable_pi_apply i) measurable_const
      have hS_anti : ∀ β > 0, Antitone (fun p ↦ #(S_base β p)) := fun β _ p q hpq ↦
        Finset.card_le_card fun i hi ↦ by
          simp only [S_base, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hpq i).trans hi
      have decomp : GELSDecomposition μ P
          (fun β x ↦ (Statistics.falseDiscoveries H μ (S_base β (fun j ↦ P j x)) : ℝ)) :=
        { κ := ↥(Statistics.trueNulls H μ)
          fintypeKappa := inferInstance
          w := fun _ ↦ 1
          hw_nonneg := fun _ ↦ zero_le_one
          E := fun i β ↦ {x | P i.1 x ≤ β / (Fintype.card ι : ℝ)}
          hE_meas := fun i _ _ ↦ measurableSet_le (hP_meas i.1) measurable_const
          hE_mono := fun i _ _ _ hβ _ hx ↦ hx.trans (div_le_div_of_nonneg_right hβ hm_pos.le)
          c := fun _ ↦ 1 / (Fintype.card ι : ℝ)
          hc_nonneg := fun _ ↦ by positivity
          hc_sum := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              mul_one_div, div_le_one hm_pos]
            exact_mod_cast Finset.card_le_univ (Statistics.trueNulls H μ)
          c1 := fun β _ x ↦ by
            rw [Statistics.falseDiscoveries_def, Finset.inter_comm,
              ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum,
              ← Finset.sum_coe_sort (Statistics.trueNulls H μ)]
            refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            by_cases hpi : P i.1 x ≤ β / (Fintype.card ι : ℝ) <;> simp [S_base, hpi]
          c2 := fun i β hβ ↦ by
            rw [one_mul, one_div_mul_eq_div]
            exact (hP_unif i.1 i.2).measureReal_le_of_nonneg (div_nonneg hβ.le hm_pos.le)
          c3 := fun i ψ hψ_meas hψ_mono hψ_bdd β₁ β₂ hβ₁ hβ₁₂ hm₁ ↦
            (isPRDS_iff_forall_isPositiveDependentError H μ P).mp hP_prds i.1 i.2
              ψ hψ_meas hψ_mono hψ_bdd (div_pos hβ₁ hm_pos)
              (div_le_div_of_nonneg_right hβ₁₂ hm_pos.le) hm₁ }
      exact gels_fdr_le H hP_meas hα_pos S_base hS_mono hS_meas hS_anti decomp

end CompositeTheorem

end Papers.arxiv_1812_00258
