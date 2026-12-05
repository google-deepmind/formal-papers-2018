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

public import Papers.arxiv_1812_00258.DAGFlow
public import Papers.arxiv_1812_00258.BaseProcedures
public import Papers.arxiv_1812_00258.GELSControl

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# DAG Testing, PFER/FDR Control, Specializations, and Figure 1 Witness

Formalization of Sections 4--5 and Sections 9.5--9.7 of Wenge Guo, Gavin Lynch, and Joseph P.
Romano, *"A New Approach for Large Scale Multiple Testing with Application to FDR Control for
Graphically Structured Hypotheses"* (`arXiv:1812.00258v1`):

1. **DAG testing procedure (Definition 4.1)**: ancestor-intersection rejection set
   `dagRejectionSet`, operational layer-by-layer testing rounds `dagTestingRound`, their
   equivalence `dagTestingRound_eq_dagRejectionSet`, and ancestor closure.
2. **DAG critical constants (`dagThreshold`)**: thresholds of Theorems 4.1 and 5.1, self-tuned
   thresholds (`dagThreshold_self_tuned`, Corollary 4.1), and Remark 5.1 non-leaf upper bound.
3. **Constants `c_i` and Conditions C1--C3 (Section 9.6)**: `dagC`, descendant flow inequality
   `sum_descendants_dagFlowWeight_mul_dagC_le`, `sum_dagC_le_one`, and `dagGELSDecomposition`.
4. **Main DAG error control and specializations**: Theorem 5.1 (`dagGELS_error_control`,
   `dagGELS_fdr_le`), Theorem 4.1 (`dagTesting_pfer_le`), Corollary 4.1
   (`dagTesting_pfer_le_self_tuned`), DAG Bonferroni (`dagTesting_bonferroni_pfer_le`),
   fixed-sequence (`fixedSequenceDigraph`), unstructured `(⊥ : Digraph ι)` reduction to BH
   (`dagGELS_bot_eq_bh`), and Proposition 5.1 (`dagBHRejectionSet`, `dagBH_fdr_le_of_isPRDS`).
5. **Non-vacuity witness**: joint witness on Figure 1 (`fig1Digraph`) with `fig1WitnessMeasure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Relation
open scoped Finset

namespace Papers.arxiv_1812_00258

section DAGTestingDef

variable {ι 𝒳 : Type*} [Fintype ι]

/-- **DAG Testing Procedure rejection set**: hypothesis `i` is rejected iff
every ancestor `j ∈ dagAncestors D i` satisfies `p j ≤ α_vec j`. -/
noncomputable def dagRejectionSet (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ j ∈ dagAncestors D i, p j ≤ α_vec j

/-- Definitional unfolding of `dagRejectionSet`. -/
theorem dagRejectionSet_def (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) :
    dagRejectionSet D α_vec p =
      @Finset.filter ι (fun i ↦ ∀ j ∈ dagAncestors D i, p j ≤ α_vec j)
        (Classical.decPred _) Finset.univ := by
  classical
  ext i
  unfold dagRejectionSet
  simp

/-- Membership characterization for `dagRejectionSet`. -/
@[simp, grind =]
theorem mem_dagRejectionSet_iff (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ dagRejectionSet D α_vec p ↔ ∀ j ∈ dagAncestors D i, p j ≤ α_vec j := by
  classical
  simp [dagRejectionSet_def]

/-- Rejection sets of the DAG testing procedure are closed upward under ancestors: if `i` is
rejected and `j ∈ dagAncestors D i`, then `j` is rejected. -/
theorem dagRejectionSet_ancestor_closed (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) {i j : ι}
    (hi : i ∈ dagRejectionSet D α_vec p) (hj : j ∈ dagAncestors D i) :
    j ∈ dagRejectionSet D α_vec p := by
  rw [mem_dagRejectionSet_iff] at hi ⊢
  intro k hk
  rw [mem_dagAncestors_iff] at hj hk
  exact hi k ((mem_dagAncestors_iff D i k).mpr (hk.trans hj))

/-- Monotonicity of `dagRejectionSet` in the critical threshold vector `α_vec`. -/
theorem dagRejectionSet_mono_thresholds (D : Digraph ι) {α₁ α₂ : ι → ℝ}
    (hα : ∀ i, α₁ i ≤ α₂ i) (p : ι → ℝ) :
    dagRejectionSet D α₁ p ⊆ dagRejectionSet D α₂ p := by
  intro i hi
  rw [mem_dagRejectionSet_iff] at hi ⊢
  exact fun j hj ↦ (hi j hj).trans (hα j)

/-- Antitonicity of `dagRejectionSet` in the `p`-value vector. -/
theorem dagRejectionSet_anti_pvalues (D : Digraph ι) (α_vec : ι → ℝ) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    dagRejectionSet D α_vec q ⊆ dagRejectionSet D α_vec p := by
  intro i hi
  rw [mem_dagRejectionSet_iff] at hi ⊢
  exact fun j hj ↦ (hpq j).trans (hi j hj)

/-- Measurability of `dagRejectionSet` composed with measurable `p`-values `P : ι → 𝒳 → ℝ`. -/
theorem measurable_dagRejectionSet [MeasurableSpace 𝒳] (D : Digraph ι) (α_vec : ι → ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ dagRejectionSet D α_vec (fun i ↦ P i x) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ dagRejectionSet D α_vec (fun j ↦ P j x)} =
      ⋂ j ∈ dagAncestors D i, {x | P j x ≤ α_vec j} := by
    ext x
    simp [mem_dagRejectionSet_iff]
  rw [h_eq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hP j) measurable_const

/-- Operational step-by-step DAG testing round (`dagTestingRound`):
step `0` rejects root hypotheses `i ∈ dagRoots D` with `p i ≤ α_vec i`, and step `n + 1` adds
hypotheses in `dagLayer D (n + 1)` whose parents were all rejected by round `n` and whose
`p`-value satisfies `p i ≤ α_vec i`. -/
noncomputable def dagTestingRound (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) : ℕ → Finset ι
  | 0 => by
    classical
    exact (dagRoots D).filter fun i ↦ p i ≤ α_vec i
  | n + 1 => by
    classical
    let prev := dagTestingRound D α_vec p n
    exact prev ∪ (dagLayer D (n + 1)).filter fun i ↦ dagParents D i ⊆ prev ∧ p i ≤ α_vec i

/-- Definitional unfolding of `dagTestingRound` at round `0`. -/
theorem dagTestingRound_zero (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) :
    dagTestingRound D α_vec p 0 =
      @Finset.filter ι (fun i ↦ p i ≤ α_vec i) (Classical.decPred _) (dagRoots D) := by
  classical
  ext i
  unfold dagTestingRound
  simp

/-- Membership characterization of `dagTestingRound` at a successor round. -/
theorem mem_dagTestingRound_succ (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) (n : ℕ) (i : ι) :
    i ∈ dagTestingRound D α_vec p (n + 1) ↔
      i ∈ dagTestingRound D α_vec p n ∨
        i ∈ dagLayer D (n + 1) ∧ dagParents D i ⊆ dagTestingRound D α_vec p n ∧ p i ≤ α_vec i := by
  classical
  simp [dagTestingRound]

private theorem dagTestingRound_eq_cumLayer_inter (D : Digraph ι) (α_vec : ι → ℝ) (p : ι → ℝ) :
    ∀ n : ℕ, dagTestingRound D α_vec p n =
      @Finset.filter ι (fun i ↦ i ∈ dagRejectionSet D α_vec p)
        (Classical.decPred _) (dagCumLayer D n)
  | 0 => by
    classical
    rw [dagTestingRound_zero, dagCumLayer_zero]
    ext i
    simp only [Finset.mem_filter, mem_dagRoots_iff, mem_dagRejectionSet_iff]
    constructor
    · rintro ⟨hi_src, hpi⟩
      refine ⟨hi_src, fun j hj ↦ ?_⟩
      rw [mem_dagAncestors_iff] at hj
      rwa [hi_src.eq_of_reflTransGen hj]
    · rintro ⟨hi_src, hanc⟩
      exact ⟨hi_src, hanc i (self_mem_dagAncestors D i)⟩
  | n + 1 => by
    classical
    have ih := dagTestingRound_eq_cumLayer_inter D α_vec p n
    ext i
    rw [mem_dagTestingRound_succ, ih]
    simp only [Finset.mem_filter, mem_dagLayer_succ_iff,
      mem_dagCumLayer_succ_iff, mem_dagRejectionSet_iff]
    constructor
    · rintro (⟨hic, hanc⟩ | ⟨⟨_, hpar_cum⟩, hpar_sub, hpi⟩)
      · exact ⟨Or.inl hic, hanc⟩
      · refine ⟨Or.inr hpar_cum, fun j hj ↦ ?_⟩
        rw [mem_dagAncestors_iff] at hj
        rcases reflTransGen_iff_eq_or_transGen.mp hj with rfl | hj_tg
        · exact hpi
        · obtain ⟨k, hjk, hki⟩ := TransGen.tail'_iff.mp hj_tg
          have hk_par : k ∈ dagParents D i := (mem_dagParents_iff D i k).mpr hki
          have hk_mem := Finset.mem_filter.mp (hpar_sub hk_par)
          exact hk_mem.2 j ((mem_dagAncestors_iff D k j).mpr hjk)
    · rintro ⟨hic | hpar_cum, hanc⟩
      · exact Or.inl ⟨hic, hanc⟩
      · by_cases hic : i ∈ dagCumLayer D n
        · exact Or.inl ⟨hic, hanc⟩
        · refine Or.inr ⟨⟨hic, hpar_cum⟩, fun k hk ↦ Finset.mem_filter.mpr
            ⟨hpar_cum hk, fun j hj ↦ ?_⟩, hanc i (self_mem_dagAncestors D i)⟩
          have hki : D.Adj k i := (mem_dagParents_iff D i k).mp hk
          exact hanc j (dagAncestors_subset_of_adj hki hj)

/-- **Operational DAG testing equivalence**: on any finite acyclic digraph `D`, running
`dagTestingRound` for `#ι` rounds produces precisely `dagRejectionSet D α_vec p`. -/
theorem dagTestingRound_eq_dagRejectionSet {D : Digraph ι} (hD : D.IsAcyclic) (α_vec : ι → ℝ)
    (p : ι → ℝ) :
    dagTestingRound D α_vec p (Fintype.card ι) = dagRejectionSet D α_vec p := by
  classical
  rw [dagTestingRound_eq_cumLayer_inter]
  ext i
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro _
  obtain ⟨t, ht_lt, ht_mem⟩ := exists_mem_dagLayer_of_isAcyclic hD i
  exact dagCumLayer_mono D ht_lt.le (dagLayer_subset_dagCumLayer D t ht_mem)

end DAGTestingDef

section DAGThresholds

variable {ι : Type*} [Fintype ι]

/-- DAG critical constants (Theorems 4.1 and 5.1):
`min lam (β / ℓ) * ℓ_i / (1 + lam * ℓ_i * I{|M_i| > 1})`. -/
noncomputable def dagThreshold (D : Digraph ι) (hD : D.IsAcyclic) (lam β : ℝ) (i : ι) : ℝ := by
  classical
  exact min lam (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i /
    (1 + lam * dagNodeWeight hD i * if 1 < #(dagDescendants D i) then 1 else 0)

/-- Definitional unfolding of `dagThreshold`. -/
theorem dagThreshold_def (D : Digraph ι) (hD : D.IsAcyclic) (lam β : ℝ) (i : ι) :
    dagThreshold D hD lam β i =
      min lam (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i /
        (1 + lam * dagNodeWeight hD i *
          @ite ℝ (1 < #(dagDescendants D i)) (Classical.propDecidable _) 1 0) := by
  unfold dagThreshold
  split_ifs <;> rfl

theorem one_lt_card_dagDescendants_iff_not_isSink {D : Digraph ι} (hD : D.IsAcyclic)
    (i : ι) : 1 < #(dagDescendants D i) ↔ ¬ D.IsSink i := by
  rw [isSink_iff_dagDescendants_eq_singleton hD i]
  constructor
  · intro hlt heq
    rw [heq, Finset.card_singleton] at hlt
    omega
  · intro hne
    have hsub : {i} ⊂ dagDescendants D i :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (self_mem_dagDescendants D i), Ne.symm hne⟩
    have hlt := Finset.card_lt_card hsub
    simpa using hlt

/-- At any leaf hypothesis `i` (`D.IsSink i`), `dagThreshold` simplifies to
`min lam (β / dagLeafCount D)`. -/
theorem dagThreshold_isSink {D : Digraph ι} (hD : D.IsAcyclic) (lam β : ℝ) {i : ι}
    (hi : D.IsSink i) :
    dagThreshold D hD lam β i = min lam (β / (dagLeafCount D : ℝ)) := by
  rw [dagThreshold_def]
  have hnot : ¬ (1 < #(dagDescendants D i)) :=
    (one_lt_card_dagDescendants_iff_not_isSink hD i).not.mpr (not_not.mpr hi)
  simp [hnot, dagNodeWeight_of_isSink hD hi]

/-- At any non-leaf hypothesis `i` (`¬ D.IsSink i`), `dagThreshold` equals
`min lam (β / dagLeafCount D) * ℓ_i / (1 + lam * ℓ_i)`. -/
theorem dagThreshold_not_isSink {D : Digraph ι} (hD : D.IsAcyclic) (lam β : ℝ) {i : ι}
    (hi : ¬ D.IsSink i) :
    dagThreshold D hD lam β i =
      min lam (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i /
        (1 + lam * dagNodeWeight hD i) := by
  rw [dagThreshold_def]
  have hgt : 1 < #(dagDescendants D i) :=
    (one_lt_card_dagDescendants_iff_not_isSink hD i).mpr hi
  simp [hgt]

/-- For `0 ≤ lam` and `0 ≤ β`, every `dagThreshold` is nonnegative. -/
theorem dagThreshold_nonneg {D : Digraph ι} (hD : D.IsAcyclic) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (i : ι) :
    0 ≤ dagThreshold D hD lam β i := by
  rw [dagThreshold_def]
  have hℓ := (dagNodeWeight_pos hD i).le
  have hmin : 0 ≤ min lam (β / (dagLeafCount D : ℝ)) :=
    le_min hlam (div_nonneg hβ (Nat.cast_nonneg _))
  have hden : 0 ≤ 1 + lam * dagNodeWeight hD i *
      @ite ℝ (1 < #(dagDescendants D i)) (Classical.propDecidable _) 1 0 := by
    split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> positivity
  exact div_nonneg (mul_nonneg hmin hℓ) hden

/-- For `0 ≤ lam`, `β ↦ dagThreshold D hD lam β i` is monotone on `[0, ∞)`. -/
theorem dagThreshold_mono_level {D : Digraph ι} (hD : D.IsAcyclic) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : ι) :
    MonotoneOn (fun β ↦ dagThreshold D hD lam β i) (Set.Ici 0) := by
  intro β₁ _ β₂ _ hβ
  dsimp only
  rw [dagThreshold_def, dagThreshold_def]
  have hℓ := (dagNodeWeight_pos hD i).le
  have hden : 0 ≤ 1 + lam * dagNodeWeight hD i *
      @ite ℝ (1 < #(dagDescendants D i)) (Classical.propDecidable _) 1 0 := by
    split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> positivity
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_min_left lam
      (div_le_div_of_nonneg_right hβ (Nat.cast_nonneg _))) hℓ) hden

/-- **Non-leaf DAG threshold bound**: for any non-leaf hypothesis `i` and `0 ≤ lam`,
`dagThreshold` never exceeds `lam * ℓ_i / (1 + lam * ℓ_i)`. -/
theorem dagThreshold_non_sink_le {D : Digraph ι} (hD : D.IsAcyclic) {lam : ℝ}
    (hlam : 0 ≤ lam) (β : ℝ) {i : ι} (hi : ¬ D.IsSink i) :
    dagThreshold D hD lam β i ≤
      lam * dagNodeWeight hD i / (1 + lam * dagNodeWeight hD i) := by
  rw [dagThreshold_not_isSink hD lam β hi]
  have hℓ := (dagNodeWeight_pos hD i).le
  have hden : 0 ≤ 1 + lam * dagNodeWeight hD i := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ) hden

/-- **Self-tuned DAG thresholds**: with self-tuned parameter `lam = α / dagLeafCount D`,
`dagThreshold` equals `α / ℓ` at leaf hypotheses and `(α / ℓ) * ℓ_i / (1 + (α / ℓ) * ℓ_i)` at
non-leaf hypotheses. -/
theorem dagThreshold_self_tuned {D : Digraph ι} (hD : D.IsAcyclic) (α : ℝ) (i : ι) :
    dagThreshold D hD (α / (dagLeafCount D : ℝ)) α i =
      @ite ℝ (D.IsSink i) (Classical.propDecidable _)
        (α / (dagLeafCount D : ℝ))
        ((α / (dagLeafCount D : ℝ)) * dagNodeWeight hD i /
          (1 + (α / (dagLeafCount D : ℝ)) * dagNodeWeight hD i)) := by
  classical
  split_ifs with hi
  · rw [dagThreshold_isSink hD _ α hi, min_self]
  · rw [dagThreshold_not_isSink hD _ α hi, min_self]

end DAGThresholds

section DAGConstants

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- Local error constants `c_i` for DAG testing:
`0` if `i` is a false null, and `(ℓ_i / (ℓ * (1 + lam * ℓ_i)^I{¬ D.IsSink i}))` times
`∏ j ∈ (D_i).erase i, (lam * ℓ_j / (1 + lam * ℓ_j))^I{j true null}` otherwise. -/
noncomputable def dagC (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (D : Digraph ι)
    (hD : D.IsAcyclic) (lam : ℝ) (i : ι) : ℝ := by
  classical
  exact if i ∈ Statistics.trueNulls H μ then
    (dagNodeWeight hD i / ((dagLeafCount D : ℝ) *
      (1 + lam * dagNodeWeight hD i * if D.IsSink i then 0 else 1))) *
      ∏ j ∈ (dagAncestors D i).erase i,
        if j ∈ Statistics.trueNulls H μ then
          lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)
        else 1
  else 0

/-- Definitional unfolding of `dagC`. -/
theorem dagC_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (D : Digraph ι)
    (hD : D.IsAcyclic) (lam : ℝ) (i : ι) :
    dagC H μ D hD lam i =
      @ite ℝ (i ∈ Statistics.trueNulls H μ) (Classical.propDecidable _)
        ((dagNodeWeight hD i / ((dagLeafCount D : ℝ) *
          (1 + lam * dagNodeWeight hD i *
            @ite ℝ (D.IsSink i) (Classical.propDecidable _) 0 1))) *
          ∏ j ∈ @Finset.erase ι (Classical.decEq ι) (dagAncestors D i) i,
            @ite ℝ (j ∈ Statistics.trueNulls H μ) (Classical.propDecidable _)
              (lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)) 1)
        0 := by
  classical
  unfold dagC
  by_cases hi : i ∈ Statistics.trueNulls H μ
  · simp only [hi, ↓reduceIte]
    congr 2
    by_cases hs : D.IsSink i <;> simp
  · simp [hi]

/-- For `0 ≤ lam`, every `dagC` constant is nonnegative. -/
theorem dagC_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (D : Digraph ι)
    (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 ≤ lam) (i : ι) :
    0 ≤ dagC H μ D hD lam i := by
  classical
  rw [dagC_def]
  by_cases hi : i ∈ Statistics.trueNulls H μ
  · simp only [hi, ↓reduceIte]
    refine mul_nonneg (div_nonneg (dagNodeWeight_pos hD i).le ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
    · have hℓ := (dagNodeWeight_pos hD i).le
      split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> positivity
    · have hℓ := (dagNodeWeight_pos hD j).le
      split_ifs <;> positivity
  · simp [hi]

theorem prod_le_one_of_nonneg_le_one {κ : Type*} (s : Finset κ) {f : κ → ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    ∏ j ∈ s, f j ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc f a * ∏ j ∈ s, f j ≤ 1 * 1 :=
          mul_le_mul (hf1 a) ih (Finset.prod_nonneg fun j _ ↦ hf0 j) zero_le_one
      _ = 1 := one_mul 1

theorem prod_subset_le_of_nonneg_le_one {κ : Type*} {s t : Finset κ} (hst : s ⊆ t)
    {f : κ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    ∏ j ∈ t, f j ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ hf0 j)
    (prod_le_one_of_nonneg_le_one (t \ s) hf0 hf1)

theorem prod_le_prod_of_nonneg {κ : Type*} (s : Finset κ) {f g : κ → ℝ}
    (hf0 : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Descendant flow-constant bound**: for every vertex `i` and `0 ≤ lam`,
`∑ j ∈ dagDescendants D i, s_{i, j} * c_j` is bounded by
`(ℓ_i / ℓ) * ∏_{j ∈ D_i \ {i}} (lam ℓ_j / (1 + lam ℓ_j))^I{H_j true}`. -/
theorem sum_descendants_dagFlowWeight_mul_dagC_le (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (D : Digraph ι) (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 ≤ lam) (i : ι) :
    ∑ j ∈ dagDescendants D i, dagFlowWeight hD i j * dagC H μ D hD lam j ≤
      (dagNodeWeight hD i / (dagLeafCount D : ℝ)) *
        ∏ j ∈ @Finset.erase ι (Classical.decEq ι) (dagAncestors D i) i,
          @ite ℝ (j ∈ Statistics.trueNulls H μ) (Classical.propDecidable _)
            (lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)) 1 := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  let f : ι → ℝ := fun j ↦
    if j ∈ Statistics.trueNulls H μ then
      lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)
    else 1
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ by
    have hℓ := (dagNodeWeight_pos hD j).le
    dsimp [f]; split_ifs <;> positivity
  have hf1 : ∀ j, f j ≤ 1 := fun j ↦ by
    dsimp [f]; split_ifs
    · have hℓ := (dagNodeWeight_pos hD j).le
      rw [div_le_one (by positivity)]; linarith
    · exact le_rfl
  suffices h_goal : ∑ j ∈ dagDescendants D i, dagFlowWeight hD i j * dagC H μ D hD lam j ≤
      (dagNodeWeight hD i / (dagLeafCount D : ℝ)) * ∏ j ∈ (dagAncestors D i).erase i, f j by
    convert h_goal
  induction i using (wfTransGen hD.reverse).induction with
  | h i ih =>
    by_cases hs : D.IsSink i
    · have hdesc : dagDescendants D i = {i} :=
        (isSink_iff_dagDescendants_eq_singleton hD i).mp hs
      rw [hdesc, Finset.sum_singleton, dagFlowWeight_self, dagC_def]
      by_cases hi : i ∈ Statistics.trueNulls H μ
      · simp only [hi, hs, ↓reduceIte, mul_zero, add_zero, mul_one, one_mul, f]
        convert le_rfl
      · simp only [hi, ↓reduceIte, one_mul]
        exact mul_nonneg (div_nonneg (dagNodeWeight_pos hD i).le (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun j _ ↦ hf0 j)
    · have hi_mem : i ∈ dagDescendants D i := self_mem_dagDescendants D i
      rw [← Finset.add_sum_erase _ _ hi_mem, dagFlowWeight_self, one_mul]
      have h_children_sum :
          ∑ j ∈ (dagDescendants D i).erase i,
              dagFlowWeight hD i j * dagC H μ D hD lam j =
            ∑ k ∈ dagChildren D i, (1 / (#(dagParents D k) : ℝ)) *
              ∑ j ∈ dagDescendants D k, dagFlowWeight hD k j * dagC H μ D hD lam j := by
        have h1 : ∑ j ∈ (dagDescendants D i).erase i,
              dagFlowWeight hD i j * dagC H μ D hD lam j =
            ∑ j ∈ (dagDescendants D i).erase i, ∑ k ∈ dagChildren D i,
              (1 / (#(dagParents D k) : ℝ)) *
                (dagFlowWeight hD k j * dagC H μ D hD lam j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj
          rw [dagFlowWeight_eq_sum_children hD hj.1.symm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hk_adj : D.Adj i k := (mem_dagChildren_iff D i k).mp hk
        have hsub : dagDescendants D k ⊆ (dagDescendants D i).erase i := by
          intro j hj
          rw [mem_dagDescendants_iff] at hj
          refine Finset.mem_erase.mpr
            ⟨fun hji ↦ hD j (TransGen.head' (hji ▸ hk_adj) hj),
              (mem_dagDescendants_iff D i j).mpr (hj.head hk_adj)⟩
        symm
        refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
        rw [mem_dagDescendants_iff] at hj_not
        rw [dagFlowWeight_eq_zero_of_not_reflTransGen hD hj_not, zero_mul]
      have h_bound_children :
          ∑ k ∈ dagChildren D i, (1 / (#(dagParents D k) : ℝ)) *
              ∑ j ∈ dagDescendants D k, dagFlowWeight hD k j * dagC H μ D hD lam j ≤
            (dagNodeWeight hD i / (dagLeafCount D : ℝ)) *
              (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) := by
        have h_each_k : ∀ k ∈ dagChildren D i,
            (1 / (#(dagParents D k) : ℝ)) *
                ∑ j ∈ dagDescendants D k, dagFlowWeight hD k j * dagC H μ D hD lam j ≤
              (dagNodeWeight hD k / (#(dagParents D k) : ℝ)) / (dagLeafCount D : ℝ) *
                (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) := by
          intro k hk
          have hk_adj : D.Adj i k := (mem_dagChildren_iff D i k).mp hk
          have hih := ih k (.single hk_adj)
          have hsub_anc : dagAncestors D i ⊆ (dagAncestors D k).erase k := by
            intro j hj
            refine Finset.mem_erase.mpr
              ⟨fun hjk ↦ hD j (TransGen.tail' ((mem_dagAncestors_iff D i j).mp hj)
                (hjk ▸ hk_adj)), dagAncestors_subset_of_adj hk_adj hj⟩
          have hprod_le : ∏ j ∈ (dagAncestors D k).erase k, f j ≤
              f i * ∏ j ∈ (dagAncestors D i).erase i, f j := by
            have h_eq : f i * ∏ j ∈ (dagAncestors D i).erase i, f j =
                ∏ j ∈ dagAncestors D i, f j :=
              Finset.mul_prod_erase (dagAncestors D i) f (self_mem_dagAncestors D i)
            rw [h_eq]
            exact prod_subset_le_of_nonneg_le_one hsub_anc hf0 hf1
          have h_comb : (dagNodeWeight hD k / (dagLeafCount D : ℝ)) *
                ∏ j ∈ (dagAncestors D k).erase k, f j ≤
              (dagNodeWeight hD k / (dagLeafCount D : ℝ)) *
                (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) :=
            mul_le_mul_of_nonneg_left hprod_le
              (div_nonneg (dagNodeWeight_pos hD k).le (Nat.cast_nonneg _))
          calc (1 / (#(dagParents D k) : ℝ)) *
                ∑ j ∈ dagDescendants D k, dagFlowWeight hD k j * dagC H μ D hD lam j
              ≤ (1 / (#(dagParents D k) : ℝ)) *
                  ((dagNodeWeight hD k / (dagLeafCount D : ℝ)) *
                    ∏ j ∈ (dagAncestors D k).erase k, f j) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ (1 / (#(dagParents D k) : ℝ)) *
                  ((dagNodeWeight hD k / (dagLeafCount D : ℝ)) *
                    (f i * ∏ j ∈ (dagAncestors D i).erase i, f j)) :=
                mul_le_mul_of_nonneg_left h_comb (by positivity)
            _ = (dagNodeWeight hD k / (#(dagParents D k) : ℝ)) / (dagLeafCount D : ℝ) *
                  (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) := by ring
        calc ∑ k ∈ dagChildren D i, (1 / (#(dagParents D k) : ℝ)) *
                ∑ j ∈ dagDescendants D k, dagFlowWeight hD k j * dagC H μ D hD lam j
            ≤ ∑ k ∈ dagChildren D i,
                (dagNodeWeight hD k / (#(dagParents D k) : ℝ)) / (dagLeafCount D : ℝ) *
                  (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) :=
              Finset.sum_le_sum h_each_k
          _ = ((∑ k ∈ dagChildren D i, dagNodeWeight hD k / (#(dagParents D k) : ℝ)) /
                (dagLeafCount D : ℝ)) * (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
          _ = (dagNodeWeight hD i / (dagLeafCount D : ℝ)) *
                (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) := by
              rw [sum_children_dagNodeWeight_div_eq hD hs]
      have h_le_sum : dagC H μ D hD lam i +
            ∑ j ∈ (dagDescendants D i).erase i, dagFlowWeight hD i j * dagC H μ D hD lam j ≤
          dagC H μ D hD lam i + (dagNodeWeight hD i / (dagLeafCount D : ℝ)) *
            (f i * ∏ j ∈ (dagAncestors D i).erase i, f j) :=
        add_le_add_right (h_children_sum ▸ h_bound_children) (dagC H μ D hD lam i)
      refine h_le_sum.trans_eq ?_
      rw [dagC_def]
      by_cases hi : i ∈ Statistics.trueNulls H μ
      · simp only [hi, hs, ↓reduceIte, mul_one, f]
        have hℓ_pos : 0 < (dagLeafCount D : ℝ) := Nat.cast_pos.mpr (dagLeafCount_pos hD)
        have hℓi_pos : 0 < dagNodeWeight hD i := dagNodeWeight_pos hD i
        have hden_pos : 0 < 1 + lam * dagNodeWeight hD i := by positivity
        field_simp [hℓ_pos.ne', hden_pos.ne']
      · simp only [hi, ↓reduceIte, zero_add, f, one_mul]

/-- **Total local error constant bound**: `∑ i : ι, dagC H μ D hD lam i ≤ 1` for `0 ≤ lam`. -/
theorem sum_dagC_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (D : Digraph ι)
    (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ i : ι, dagC H μ D hD lam i ≤ 1 := by
  classical
  by_cases hι : IsEmpty ι
  · simp [Finset.univ_eq_empty]
  · rw [not_isEmpty_iff] at hι
    have h1 : ∑ j : ι, dagC H μ D hD lam j =
        ∑ i ∈ dagRoots D, ∑ j ∈ dagDescendants D i,
          dagFlowWeight hD i j * dagC H μ D hD lam j := by
      calc ∑ j : ι, dagC H μ D hD lam j
          = ∑ j : ι, (∑ i ∈ dagRoots D, dagFlowWeight hD i j) * dagC H μ D hD lam j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sum_roots_dagFlowWeight_eq_one hD j, one_mul]
        _ = ∑ i ∈ dagRoots D, ∑ j : ι, dagFlowWeight hD i j * dagC H μ D hD lam j := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ i ∈ dagRoots D, ∑ j ∈ dagDescendants D i,
              dagFlowWeight hD i j * dagC H μ D hD lam j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
            rw [mem_dagDescendants_iff] at hj_not
            rw [dagFlowWeight_eq_zero_of_not_reflTransGen hD hj_not, zero_mul]
    have h2 : ∑ i ∈ dagRoots D, ∑ j ∈ dagDescendants D i,
          dagFlowWeight hD i j * dagC H μ D hD lam j ≤
        ∑ i ∈ dagRoots D, dagNodeWeight hD i / (dagLeafCount D : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_src : D.IsSource i := (mem_dagRoots_iff D i).mp hi
      have hanc : (dagAncestors D i).erase i = ∅ := by
        ext j
        simp only [Finset.mem_erase, mem_dagAncestors_iff, Finset.notMem_empty, iff_false,
          not_and]
        exact fun hne hreach ↦ hne (hi_src.eq_of_reflTransGen hreach)
      have hle := sum_descendants_dagFlowWeight_mul_dagC_le H μ D hD hlam i
      simpa [hanc] using hle
    have h3 : ∑ i ∈ dagRoots D, dagNodeWeight hD i / (dagLeafCount D : ℝ) = 1 := by
      simp_rw [dagNodeWeight_def, div_eq_mul_inv, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h_each : ∀ k ∈ dagLeaves D,
          ∑ i ∈ dagRoots D, dagFlowWeight hD i k * (dagLeafCount D : ℝ)⁻¹ =
            (dagLeafCount D : ℝ)⁻¹ := fun k _ ↦ by
        rw [← Finset.sum_mul, sum_roots_dagFlowWeight_eq_one hD k, one_mul]
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul, ← dagLeafCount_def]
      exact mul_inv_cancel₀ (Nat.cast_pos.mpr (dagLeafCount_pos hD)).ne'
    exact (h1 ▸ h2).trans_eq h3

/-- Conditions C1--C3 (`GELSDecomposition`) for the DAG testing base
procedure with `dagThreshold` under mutual independence `iIndepFun P μ` and marginal
super-uniformity on `Statistics.trueNulls H μ`. -/
noncomputable def dagGELSDecomposition [DecidableEq ι] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} (D : Digraph ι) (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 < lam)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    GELSDecomposition μ P (fun β x ↦
      (Statistics.falseDiscoveries H μ
        (dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) (fun i ↦ P i x)) : ℝ)) := by
  classical
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  refine
    { κ := ↥(Statistics.trueNulls H μ)
      fintypeKappa := inferInstance
      w := fun _ ↦ 1
      hw_nonneg := fun _ ↦ zero_le_one
      E := fun i β ↦ {x | ∀ j ∈ dagAncestors D i.1, P j x ≤ dagThreshold D hD lam β j}
      hE_meas := fun i β _ ↦ by
        have h_eq : {x | ∀ j ∈ dagAncestors D i.1, P j x ≤ dagThreshold D hD lam β j} =
            ⋂ j ∈ dagAncestors D i.1, {x | P j x ≤ dagThreshold D hD lam β j} := by
          ext x; simp
        rw [h_eq]
        exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hP_meas j) measurable_const
      hE_mono := fun i _ _ hβ₁ hβ₁₂ x hx j hj ↦
        (hx j hj).trans (dagThreshold_mono_level hD hlam.le j hβ₁.le (hβ₁.le.trans hβ₁₂) hβ₁₂)
      c := fun i ↦ dagC H μ D hD lam i.1
      hc_nonneg := fun i ↦ dagC_nonneg H μ D hD hlam.le i.1
      hc_sum := by
        rw [Finset.sum_coe_sort (Statistics.trueNulls H μ)]
        exact (Finset.sum_le_univ_sum_of_nonneg (dagC_nonneg H μ D hD hlam.le)).trans
          (sum_dagC_le_one H μ D hD hlam.le)
      c1 := fun β _ x ↦ by
        rw [Statistics.falseDiscoveries_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
          Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort (Statistics.trueNulls H μ)]
        refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        by_cases hx : ∀ j ∈ dagAncestors D i.1, P j x ≤ dagThreshold D hD lam β j
        · simp [Set.indicator]
        · simp [Set.indicator]
      c2 := fun i β hβ ↦ ?_
      c3 := fun i ↦ ?_ }
  · have h_inter_eq :
        {x | ∀ j ∈ dagAncestors D i.1, P j x ≤ dagThreshold D hD lam β j} =
          ⋂ j ∈ dagAncestors D i.1, P j ⁻¹' Set.Iic (dagThreshold D hD lam β j) := by
      ext x; simp
    have h_meas_prod :
        μ.real {x | ∀ j ∈ dagAncestors D i.1, P j x ≤ dagThreshold D hD lam β j} =
          ∏ j ∈ dagAncestors D i.1, μ.real {x | P j x ≤ dagThreshold D hD lam β j} := by
      rw [h_inter_eq, Measure.real,
        hP_indep.meas_biInter (fun j _ ↦ ⟨Set.Iic _, measurableSet_Iic, rfl⟩),
        ENNReal.toReal_prod]
      rfl
    have h_split :
        ∏ j ∈ dagAncestors D i.1, μ.real {x | P j x ≤ dagThreshold D hD lam β j} =
          μ.real {x | P i.1 x ≤ dagThreshold D hD lam β i.1} *
            ∏ j ∈ (dagAncestors D i.1).erase i.1,
              μ.real {x | P j x ≤ dagThreshold D hD lam β j} :=
      (Finset.mul_prod_erase (dagAncestors D i.1) _ (self_mem_dagAncestors D i.1)).symm
    have h_head : μ.real {x | P i.1 x ≤ dagThreshold D hD lam β i.1} ≤
        (dagNodeWeight hD i.1 / ((dagLeafCount D : ℝ) *
          (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1))) * β := by
      have h_su := (hP_unif i.1 i.2).measureReal_le_of_nonneg
        (dagThreshold_nonneg hD hlam.le hβ.le i.1)
      refine h_su.trans ?_
      have hℓi := (dagNodeWeight_pos hD i.1).le
      have hℓ_pos : 0 < (dagLeafCount D : ℝ) :=
        Nat.cast_pos.mpr (@dagLeafCount_pos ι _ ⟨i.1⟩ D hD)
      have hden_pos : 0 < 1 + lam * dagNodeWeight hD i.1 *
          if D.IsSink i.1 then 0 else 1 := by
        split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> positivity
      have hthresh : dagThreshold D hD lam β i.1 =
          min lam (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i.1 /
            (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1) := by
        rw [dagThreshold_def]
        by_cases hs : D.IsSink i.1
        · have hnot : ¬ (1 < #(dagDescendants D i.1)) :=
            (one_lt_card_dagDescendants_iff_not_isSink hD i.1).not.mpr (not_not.mpr hs)
          simp [hs, hnot]
        · have hgt : 1 < #(dagDescendants D i.1) :=
            (one_lt_card_dagDescendants_iff_not_isSink hD i.1).mpr hs
          simp [hs, hgt]
      rw [hthresh]
      have hmin_le : min lam (β / (dagLeafCount D : ℝ)) ≤ β / (dagLeafCount D : ℝ) :=
        min_le_right _ _
      calc min lam (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i.1 /
            (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1)
          ≤ (β / (dagLeafCount D : ℝ)) * dagNodeWeight hD i.1 /
              (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_le hℓi) hden_pos.le
        _ = (dagNodeWeight hD i.1 / ((dagLeafCount D : ℝ) *
              (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1))) * β := by
            field_simp [hℓ_pos.ne', hden_pos.ne']
    have h_tail :
        ∏ j ∈ (dagAncestors D i.1).erase i.1,
            μ.real {x | P j x ≤ dagThreshold D hD lam β j} ≤
          ∏ j ∈ (dagAncestors D i.1).erase i.1,
            if j ∈ Statistics.trueNulls H μ then
              lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)
            else 1 := by
      refine prod_le_prod_of_nonneg _ (fun _ _ ↦ MeasureTheory.measureReal_nonneg) fun j hj ↦ ?_
      rw [Finset.mem_erase, mem_dagAncestors_iff] at hj
      have hj_ns : ¬ D.IsSink j := fun hs ↦ hj.1 (hs.eq_of_reflTransGen hj.2).symm
      by_cases hj_true : j ∈ Statistics.trueNulls H μ
      · simp only [hj_true, ↓reduceIte]
        exact ((hP_unif j hj_true).measureReal_le_of_nonneg
          (dagThreshold_nonneg hD hlam.le hβ.le j)).trans
          (dagThreshold_non_sink_le hD hlam.le β hj_ns)
      · simp only [hj_true, ↓reduceIte]
        exact measureReal_le_one
    rw [one_mul, h_meas_prod, h_split, dagC_def]
    simp only [i.2, ↓reduceIte]
    have h_head_nonneg : 0 ≤ (dagNodeWeight hD i.1 / ((dagLeafCount D : ℝ) *
        (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1))) * β := by
      have hℓi := (dagNodeWeight_pos hD i.1).le
      refine mul_nonneg (div_nonneg hℓi ?_) hβ.le
      split_ifs <;> simp only [mul_zero, mul_one, add_zero] <;> positivity
    calc μ.real {x | P i.1 x ≤ dagThreshold D hD lam β i.1} *
          ∏ j ∈ (dagAncestors D i.1).erase i.1,
            μ.real {x | P j x ≤ dagThreshold D hD lam β j}
        ≤ ((dagNodeWeight hD i.1 / ((dagLeafCount D : ℝ) *
            (1 + lam * dagNodeWeight hD i.1 * if D.IsSink i.1 then 0 else 1))) * β) *
          ∏ j ∈ (dagAncestors D i.1).erase i.1,
            if j ∈ Statistics.trueNulls H μ then
              lam * dagNodeWeight hD j / (1 + lam * dagNodeWeight hD j)
            else 1 :=
          mul_le_mul h_head h_tail (Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg)
            h_head_nonneg
      _ = _ := by convert mul_right_comm _ _ _
  · refine isPositiveDependentError_iInter_of_iIndepFun hP_meas hP_indep
      (dagAncestors D i.1 : Set ι) fun j _ ↦ ?_
    exact (dagThreshold_mono_level hD hlam.le j).mono Set.Ioi_subset_Ici_self

end DAGConstants

section DAGErrorControl

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

private theorem integrable_falseDiscoveries_of_measurable (H : ι → Set (Measure 𝒳))
    (μ : Measure 𝒳) [IsFiniteMeasure μ] {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) :
    Integrable (fun x ↦ (Statistics.falseDiscoveries H μ (Shat x) : ℝ)) μ := by
  have hm : Measurable (fun x ↦ (Statistics.falseDiscoveries H μ (Shat x) : ℝ)) :=
    (Measurable.of_discrete (f := fun S : Finset ι ↦
      (Statistics.falseDiscoveries H μ S : ℝ))).comp hS
  refine Integrable.of_bound hm.aestronglyMeasurable (Fintype.card ι : ℝ)
    (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Statistics.falseDiscoveries_le_card H μ (Shat x)).trans (Finset.card_le_univ _)

/-- **DAG GELS error control** (`\label{THM_DAG_TESTING_PROC}`, general weight `W`): under mutual
independence and true-null super-uniformity, the DAG GELS procedure with positive non-increasing
`W` controls `E[W(R) V] ≤ α` for `0 < α` and `0 < lam`. -/
theorem dagGELS_error_control (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    (D : Digraph ι) (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 < lam)
    {W : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hW_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 (Fintype.card ι)))
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    ∫ x, W (#(gelsRejectionSet
          (fun β q ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) q) W α
          (fun j ↦ P j x))) *
        (Statistics.falseDiscoveries H μ
          (gelsRejectionSet
            (fun β q ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) q) W α
            (fun j ↦ P j x)) : ℝ) ∂μ ≤ α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact gels_penalized_fdr_le H hP_meas hα hW_pos hW_anti
    (fun β q ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) q)
    (fun x _ _ _ _ hβ ↦ Finset.card_le_card (dagRejectionSet_mono_thresholds D
      (fun i ↦ dagThreshold_mono_level hD hlam.le i ‹_› ‹_› hβ) _))
    (fun β _ ↦ measurable_dagRejectionSet D _ measurable_pi_apply)
    (fun β _ p q hpq ↦ Finset.card_le_card (dagRejectionSet_anti_pvalues D _ hpq))
    (dagGELSDecomposition H D hD hlam hP_meas hP_indep hP_unif)

/-- **DAG GELS FDR control** (`\label{THM_DAG_TESTING_PROC}`): with `W(r) = 1 / max(r, 1)`,
the DAG GELS procedure controls `Statistics.fdr` at level `α` under independence. -/
theorem dagGELS_fdr_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    (D : Digraph ι) (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : 0 < α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ
        (fun x ↦ gelsRejectionSet
          (fun β q ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) q)
          (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x)) ≤
      α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  exact gels_fdr_le H hP_meas hα
    (fun β q ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam β i) q)
    (fun x _ _ _ _ hβ ↦ Finset.card_le_card (dagRejectionSet_mono_thresholds D
      (fun i ↦ dagThreshold_mono_level hD hlam.le i ‹_› ‹_› hβ) _))
    (fun β _ ↦ measurable_dagRejectionSet D _ measurable_pi_apply)
    (fun β _ p q hpq ↦ Finset.card_le_card (dagRejectionSet_anti_pvalues D _ hpq))
    (dagGELSDecomposition H D hD hlam hP_meas hP_indep hP_unif)

omit [DecidableEq ι] in
/-- **Non-leaf DAG threshold bound**: any non-leaf hypothesis `i` rejected by the DAG GELS
procedure necessarily satisfies `p i ≤ lam * ℓ_i / (1 + lam * ℓ_i)`, regardless of the number
of rejections `R`. -/
theorem dagGELS_non_sink_pvalue_le (D : Digraph ι) (hD : D.IsAcyclic) {lam : ℝ} (hlam : 0 ≤ lam)
    (W : ℕ → ℝ) (α : ℝ) (p : ι → ℝ) {i : ι}
    (hi : i ∈ gelsRejectionSet
      (fun β q ↦ dagRejectionSet D (fun j ↦ dagThreshold D hD lam β j) q) W α p)
    (hns : ¬ D.IsSink i) :
    p i ≤ lam * dagNodeWeight hD i / (1 + lam * dagNodeWeight hD i) := by
  rw [gelsRejectionSet_def, mem_dagRejectionSet_iff] at hi
  exact (hi i (self_mem_dagAncestors D i)).trans (dagThreshold_non_sink_le hD hlam _ hns)

/-- **DAG PFER control** (`\label{THM_PFER_TESTING_PROC}`): for `0 < lam` and `0 ≤ α`, the DAG
testing procedure with critical constants `dagThreshold D hD lam α` controls `pfer` at level `α`
under independence. -/
theorem dagTesting_pfer_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    (D : Digraph ι) (hD : D.IsAcyclic) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ dagRejectionSet D (fun i ↦ dagThreshold D hD lam α i) (fun i ↦ P i x)) ≤
      α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hS_meas : ∀ i ∈ Statistics.trueNulls H μ,
        MeasurableSet {x | i ∈ dagRejectionSet D (fun j ↦ dagThreshold D hD lam 0 j)
          (fun j ↦ P j x)} := fun i _ ↦
      measurableSet_setOfPred.mpr
        ((measurable_finset_iff.mp (measurable_dagRejectionSet D _ hP_meas)) i)
    rw [pfer_eq_sum_measureReal H _ hS_meas]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_const_zero)
    have hsub : {x | i ∈ dagRejectionSet D (fun j ↦ dagThreshold D hD lam 0 j) (fun j ↦ P j x)} ⊆
        {x | P i x ≤ 0} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, mem_dagRejectionSet_iff] at hx
      have h0 := hx i (self_mem_dagAncestors D i)
      have hth0 : dagThreshold D hD lam 0 i = 0 := by
        rw [dagThreshold_def, zero_div, min_eq_right hlam.le, zero_mul, zero_div]
      rwa [hth0] at h0
    exact (measureReal_mono hsub).trans ((hP_unif i hi).measureReal_le_of_nonneg le_rfl)
  · rw [pfer_def]
    exact gelsBase_error_control hα_pos
      (integrable_falseDiscoveries_of_measurable H μ (measurable_dagRejectionSet D _ hP_meas))
      (dagGELSDecomposition H D hD hlam hP_meas hP_indep hP_unif)

/-- **Self-tuned DAG PFER control** (`\label{THM_PFER_TESTING_PROC2}`): setting `lam = α /
dagLeafCount D` in `dagThreshold` controls `pfer` at level `α` for all `0 ≤ α` under
independence. -/
theorem dagTesting_pfer_le_self_tuned (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    (D : Digraph ι) (hD : D.IsAcyclic) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ dagRejectionSet D
      (fun i ↦ dagThreshold D hD (α / (dagLeafCount D : ℝ)) α i) (fun i ↦ P i x)) ≤ α := by
  have hprob : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  by_cases hι : IsEmpty ι
  · have hem (x : 𝒳) : dagRejectionSet D
        (fun i ↦ dagThreshold D hD (α / (dagLeafCount D : ℝ)) α i) (fun i ↦ P i x) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    simp [pfer_def, hem, hα]
  · rw [not_isEmpty_iff] at hι
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hS_meas : ∀ i ∈ Statistics.trueNulls H μ,
          MeasurableSet {x | i ∈ dagRejectionSet D
            (fun j ↦ dagThreshold D hD ((0 : ℝ) / (dagLeafCount D : ℝ)) 0 j)
            (fun j ↦ P j x)} := fun i _ ↦
        measurableSet_setOfPred.mpr
          ((measurable_finset_iff.mp (measurable_dagRejectionSet D _ hP_meas)) i)
      rw [pfer_eq_sum_measureReal H _ hS_meas]
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_const_zero)
      have hsub : {x | i ∈ dagRejectionSet D
            (fun j ↦ dagThreshold D hD ((0 : ℝ) / (dagLeafCount D : ℝ)) 0 j)
            (fun j ↦ P j x)} ⊆ {x | P i x ≤ 0} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq, mem_dagRejectionSet_iff] at hx
        have h0 := hx i (self_mem_dagAncestors D i)
        have hth0 : dagThreshold D hD ((0 : ℝ) / (dagLeafCount D : ℝ)) 0 i = 0 := by
          rw [dagThreshold_def, zero_div, min_self, zero_mul, zero_div]
        rwa [hth0] at h0
      exact (measureReal_mono hsub).trans ((hP_unif i hi).measureReal_le_of_nonneg le_rfl)
    · have hlam_pos : 0 < α / (dagLeafCount D : ℝ) :=
        div_pos hα_pos (Nat.cast_pos.mpr (dagLeafCount_pos hD))
      exact dagTesting_pfer_le H D hD hlam_pos hα hP_meas hP_indep hP_unif

/-- **Bonferroni DAG PFER control**: testing along any digraph `D` with uniform Bonferroni
critical constants `α / #ι` controls `pfer` at level `α` under arbitrary dependence. -/
theorem dagTesting_bonferroni_pfer_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (D : Digraph ι) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    pfer H μ (fun x ↦ dagRejectionSet D (fun _ ↦ α / (Fintype.card ι : ℝ)) (fun i ↦ P i x)) ≤
      α := by
  have hsub : ∀ x, dagRejectionSet D (fun _ ↦ α / (Fintype.card ι : ℝ)) (fun i ↦ P i x) ⊆
      bonferroniRejectionSet α (fun i ↦ P i x) := fun x i hi ↦ by
    rw [mem_dagRejectionSet_iff] at hi
    exact (mem_bonferroniRejectionSet_iff α _ i).mpr (hi i (self_mem_dagAncestors D i))
  have hint_dag := integrable_falseDiscoveries_of_measurable H μ
    (measurable_dagRejectionSet D (fun _ ↦ α / (Fintype.card ι : ℝ)) hP_meas)
  have hint_bonf := integrable_falseDiscoveries_of_measurable H μ
    (measurable_bonferroniRejectionSet α hP_meas)
  calc pfer H μ (fun x ↦ dagRejectionSet D (fun _ ↦ α / (Fintype.card ι : ℝ)) (fun i ↦ P i x))
      ≤ pfer H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) := by
        rw [pfer_def, pfer_def]
        exact integral_mono hint_dag hint_bonf fun x ↦
          Nat.cast_le.mpr (Statistics.falseDiscoveries_mono H μ (hsub x))
    _ ≤ α := bonferroni_pfer_le H hα (fun i _ ↦ hP_meas i) hP_unif

end DAGErrorControl

section Specializations

/-- The fixed-sequence digraph on `Fin n` with directed edges `u → v` whenever `u + 1 = v`. -/
def fixedSequenceDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 + 1 = v.1

/-- `fixedSequenceDigraph n` is acyclic for every `n : ℕ`. -/
theorem isAcyclic_fixedSequenceDigraph (n : ℕ) : (fixedSequenceDigraph n).IsAcyclic := by
  have hlt : ∀ u v : Fin n, TransGen (fixedSequenceDigraph n).Adj u v → u.1 < v.1 := by
    intro u v huv
    induction huv with
    | single h => dsimp [fixedSequenceDigraph] at h; omega
    | tail _ h ih => dsimp [fixedSequenceDigraph] at h; omega
  exact fun v hv ↦ Nat.lt_irrefl _ (hlt v v hv)

private theorem isSink_fixedSequenceDigraph_iff {n : ℕ} (i : Fin n) :
    (fixedSequenceDigraph n).IsSink i ↔ i.1 + 1 = n := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hs
    by_contra hne
    have hlt : i.1 + 1 < n := by omega
    exact hs ⟨i.1 + 1, hlt⟩ rfl
  · intro heq w hadj
    dsimp [fixedSequenceDigraph] at hadj
    omega

/-- For `0 < n`, `fixedSequenceDigraph n` has a single leaf hypothesis (`dagLeafCount = 1`). -/
theorem dagLeafCount_fixedSequenceDigraph {n : ℕ} (hn : 0 < n) :
    dagLeafCount (fixedSequenceDigraph n) = 1 := by
  have hleaves : dagLeaves (fixedSequenceDigraph n) = {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
    ext i
    rw [mem_dagLeaves_iff, isSink_fixedSequenceDigraph_iff, Finset.mem_singleton, Fin.ext_iff]
    dsimp only
    omega
  rw [dagLeafCount_def, hleaves, Finset.card_singleton]

/-- Every vertex in `fixedSequenceDigraph n` has at most one parent. -/
theorem card_dagParents_fixedSequenceDigraph_le_one (n : ℕ) (v : Fin n) :
    #(dagParents (fixedSequenceDigraph n) v) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [mem_dagParents_iff] at hu₁ hu₂
  dsimp [fixedSequenceDigraph] at hu₁ hu₂
  exact Fin.ext (by omega)

/-- Every vertex in `fixedSequenceDigraph n` has leaf weight `\ell_i = 1`. -/
theorem dagNodeWeight_fixedSequenceDigraph {n : ℕ} (i : Fin n) :
    dagNodeWeight (isAcyclic_fixedSequenceDigraph n) i = 1 := by
  classical
  have hn : 0 < n := Fin.pos i
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hleaves : dagLeaves (fixedSequenceDigraph n) = {last} := by
    ext v
    rw [mem_dagLeaves_iff, isSink_fixedSequenceDigraph_iff, Finset.mem_singleton, Fin.ext_iff]
    dsimp only [last]
    omega
  have hreach : ∀ k : ℕ, ∀ u : Fin n, u.1 + k = n - 1 →
      ReflTransGen (fixedSequenceDigraph n).Adj u last := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hul : u = last := Fin.ext (by dsimp [last]; omega)
      subst hul; exact .refl
    | succ k ih =>
      intro u hu
      have hu1_lt : u.1 + 1 < n := by omega
      let u1 : Fin n := ⟨u.1 + 1, hu1_lt⟩
      have hadj : (fixedSequenceDigraph n).Adj u u1 := rfl
      exact .head hadj (ih u1 (by dsimp [u1]; omega))
  have hmem_desc : last ∈ dagDescendants (fixedSequenceDigraph n) i :=
    (mem_dagDescendants_iff _ _ _).mpr (hreach ((n - 1) - i.1) i (by omega))
  rw [dagNodeWeight_of_card_parents_le_one (isAcyclic_fixedSequenceDigraph n)
    (card_dagParents_fixedSequenceDigraph_le_one n) i, hleaves]
  have hinter : ({last} : Finset (Fin n)) ∩ dagDescendants (fixedSequenceDigraph n) i = {last} :=
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem_desc)
  rw [hinter, Finset.card_singleton, Nat.cast_one]

/-- **Fixed-sequence DAG threshold**: on `fixedSequenceDigraph n`, `dagThreshold` simplifies to
`min lam β / (1 + lam * I{i + 1 ≠ n})`. -/
theorem dagThreshold_fixedSequenceDigraph {n : ℕ} (lam β : ℝ) (i : Fin n) :
    dagThreshold (fixedSequenceDigraph n) (isAcyclic_fixedSequenceDigraph n) lam β i =
      min lam β / (1 + lam * @ite ℝ (i.1 + 1 = n) (Classical.propDecidable _) 0 1) := by
  classical
  have hn : 0 < n := Fin.pos i
  by_cases hs : (fixedSequenceDigraph n).IsSink i
  · have heq : i.1 + 1 = n := (isSink_fixedSequenceDigraph_iff i).mp hs
    rw [dagThreshold_isSink (isAcyclic_fixedSequenceDigraph n) lam β hs,
      dagLeafCount_fixedSequenceDigraph hn, Nat.cast_one, div_one]
    simp [heq]
  · have hne : i.1 + 1 ≠ n := mt (isSink_fixedSequenceDigraph_iff i).mpr hs
    rw [dagThreshold_not_isSink (isAcyclic_fixedSequenceDigraph n) lam β hs,
      dagLeafCount_fixedSequenceDigraph hn, dagNodeWeight_fixedSequenceDigraph i,
      Nat.cast_one, div_one]
    simp [hne]

/-- In the unstructured digraph `(⊥ : Digraph ι)`, every vertex has `dagAncestors (⊥) i = {i}`. -/
theorem dagAncestors_bot {ι : Type*} [Fintype ι] (i : ι) :
    dagAncestors (⊥ : Digraph ι) i = {i} := by
  ext j
  rw [mem_dagAncestors_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ (Digraph.isSource_bot i).eq_of_reflTransGen h, fun h ↦ h ▸ .refl⟩

/-- In the unstructured digraph `(⊥ : Digraph ι)`, `dagLeafCount (⊥ : Digraph ι) = #ι`. -/
theorem dagLeafCount_bot (ι : Type*) [Fintype ι] :
    dagLeafCount (⊥ : Digraph ι) = Fintype.card ι := by
  have hleaves : dagLeaves (⊥ : Digraph ι) = Finset.univ := by
    ext i; simp [mem_dagLeaves_iff]
  rw [dagLeafCount_def, hleaves, Finset.card_univ]

/-- In the unstructured digraph `(⊥ : Digraph ι)`, `dagThreshold` reduces to
`min lam (β / #ι)`. -/
theorem dagThreshold_bot_eq {ι : Type*} [Fintype ι] (lam β : ℝ) (i : ι) :
    dagThreshold (⊥ : Digraph ι) Digraph.isAcyclic_bot lam β i =
      min lam (β / (Fintype.card ι : ℝ)) := by
  rw [dagThreshold_isSink Digraph.isAcyclic_bot lam β (Digraph.isSink_bot i),
    dagLeafCount_bot]

/-- **Unstructured DAG GELS specialization to BH**: when `0 ≤ α ≤ lam`, the DAG GELS
procedure on the unstructured digraph `(⊥ : Digraph ι)` coincides identically with the
Benjamini--Hochberg procedure `Statistics.bhRejectionSet α p`. -/
theorem dagGELS_bot_eq_bh {ι : Type*} [Fintype ι] {lam α : ℝ} (hα : 0 ≤ α) (hlam : α ≤ lam)
    (p : ι → ℝ) :
    gelsRejectionSet
        (fun β q ↦ dagRejectionSet (⊥ : Digraph ι)
          (fun i ↦ dagThreshold (⊥ : Digraph ι) Digraph.isAcyclic_bot lam β i) q)
        (fun r ↦ 1 / max (r : ℝ) 1) α p =
      Statistics.bhRejectionSet α p := by
  classical
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  · rw [not_isEmpty_iff] at hι
    let W : ℕ → ℝ := fun r ↦ 1 / max (r : ℝ) 1
    let S_dag : ℝ → (ι → ℝ) → Finset ι := fun β q ↦
      dagRejectionSet (⊥ : Digraph ι)
        (fun i ↦ dagThreshold (⊥ : Digraph ι) Digraph.isAcyclic_bot lam β i) q
    let S_bonf : ℝ → (ι → ℝ) → Finset ι := fun β q ↦
      @Finset.filter ι (fun i ↦ q i ≤ β / (Fintype.card ι : ℝ))
        (Classical.decPred _) Finset.univ
    have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hm_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hS_eq : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), ∀ q : ι → ℝ,
        S_dag (α / W r) q = S_bonf (α / W r) q := by
      intro r hr q
      have hr_le : (r : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hr).2
      have hβ_eq : α / W r = α * max (r : ℝ) 1 := by
        dsimp [W]; rw [one_div, div_inv_eq_mul]
      have hdiv_le : (α / W r) / (Fintype.card ι : ℝ) ≤ lam := by
        rw [hβ_eq]
        calc α * max (r : ℝ) 1 / (Fintype.card ι : ℝ)
            ≤ α * (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (max_le hr_le hm_ge_one) hα) hm_pos.le
          _ = α := mul_div_cancel_right₀ α hm_pos.ne'
          _ ≤ lam := hlam
      ext i
      simp only [S_dag, S_bonf, mem_dagRejectionSet_iff, dagAncestors_bot, Finset.mem_singleton,
        forall_eq, dagThreshold_bot_eq, min_eq_right hdiv_le, Finset.mem_filter,
        Finset.mem_univ, true_and]
    have hcnt : gelsCount (Fintype.card ι) W (fun β ↦ #(S_dag β p)) α =
        gelsCount (Fintype.card ι) W (fun β ↦ #(S_bonf β p)) α := by
      rw [gelsCount_def, gelsCount_def]
      refine Finset.sup_congr rfl fun r hr ↦ ?_
      rw [hS_eq r hr p]
    have hcnt_mem : gelsCount (Fintype.card ι) W (fun β ↦ #(S_bonf β p)) α ∈
        Finset.Icc 0 (Fintype.card ι) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, gelsCount_le _ _ _ _⟩
    calc gelsRejectionSet S_dag W α p
        = S_dag (α / W (gelsCount (Fintype.card ι) W (fun β ↦ #(S_dag β p)) α)) p := rfl
      _ = S_dag (α / W (gelsCount (Fintype.card ι) W (fun β ↦ #(S_bonf β p)) α)) p := by
          rw [hcnt]
      _ = S_bonf (α / W (gelsCount (Fintype.card ι) W (fun β ↦ #(S_bonf β p)) α)) p :=
          hS_eq _ hcnt_mem p
      _ = gelsRejectionSet S_bonf W α p := rfl
      _ = Statistics.bhRejectionSet α p := gelsRejectionSet_bonferroni_eq_bh hα p

end Specializations

section DAGBH

variable {ι 𝒳 : Type*} [Fintype ι]

/-- **DAG Benjamini--Hochberg procedure** (`\label{PROP_DAG_BH}`): the GELS
procedure with `W(r) = 1 / max(r, 1)` applied to the DAG testing procedure with Bonferroni
critical constants `β / #ι`. -/
noncomputable def dagBHRejectionSet (D : Digraph ι) (α : ℝ) (p : ι → ℝ) : Finset ι :=
  gelsRejectionSet
    (fun β q ↦ dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) q)
    (fun r ↦ 1 / max (r : ℝ) 1) α p

/-- Definitional unfolding of `dagBHRejectionSet`. -/
theorem dagBHRejectionSet_def (D : Digraph ι) (α : ℝ) (p : ι → ℝ) :
    dagBHRejectionSet D α p =
      gelsRejectionSet
        (fun β q ↦ dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) q)
        (fun r ↦ 1 / max (r : ℝ) 1) α p :=
  rfl

/-- Rejection sets of `dagBHRejectionSet` are closed upward under ancestors. -/
theorem dagBHRejectionSet_ancestor_closed (D : Digraph ι) (α : ℝ) (p : ι → ℝ) {i j : ι}
    (hi : i ∈ dagBHRejectionSet D α p) (hj : j ∈ dagAncestors D i) :
    j ∈ dagBHRejectionSet D α p :=
  dagRejectionSet_ancestor_closed D _ p hi hj

/-- for `0 ≤ α`, `dagBHRejectionSet D α p` is always a subset of the
unstructured Benjamini--Hochberg rejection set `Statistics.bhRejectionSet α p`. -/
theorem dagBHRejectionSet_subset_bhRejectionSet (D : Digraph ι) {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) :
    dagBHRejectionSet D α p ⊆ Statistics.bhRejectionSet α p := by
  classical
  have hsub_base : ∀ β q,
      dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) q ⊆
        @Finset.filter ι (fun i ↦ q i ≤ β / (Fintype.card ι : ℝ))
          (Classical.decPred _) Finset.univ := fun β q i hi ↦ by
    rw [mem_dagRejectionSet_iff] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi i (self_mem_dagAncestors D i)⟩
  have hcnt_le :
      gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
          (fun β ↦ #(dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) p)) α ≤
        gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
          (fun β ↦ #(@Finset.filter ι (fun i ↦ p i ≤ β / (Fintype.card ι : ℝ))
            (Classical.decPred _) Finset.univ)) α :=
    gelsCount_mono_base (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
      (fun β ↦ Finset.card_le_card (hsub_base β p)) α
  have hcnt_cast :
      (gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
        (fun β ↦ #(dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) p)) α : ℝ) ≤
      (gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
        (fun β ↦ #(@Finset.filter ι (fun i ↦ p i ≤ β / (Fintype.card ι : ℝ))
          (Classical.decPred _) Finset.univ)) α : ℝ) :=
    Nat.cast_le.mpr hcnt_le
  have hβ_le :
      α / (1 / max ((gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
        (fun β ↦ #(dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) p)) α : ℕ) : ℝ) 1) ≤
      α / (1 / max ((gelsCount (Fintype.card ι) (fun r ↦ 1 / max (r : ℝ) 1)
        (fun β ↦ #(@Finset.filter ι (fun i ↦ p i ≤ β / (Fintype.card ι : ℝ))
          (Classical.decPred _) Finset.univ)) α : ℕ) : ℝ) 1) :=
    div_le_div_of_nonneg_left hα
      (one_div_pos.mpr (zero_lt_one.trans_le (le_max_right _ _)))
      (one_div_le_one_div_of_le (zero_lt_one.trans_le (le_max_right _ _))
        (max_le_max hcnt_cast le_rfl))
  rw [← gelsRejectionSet_bonferroni_eq_bh hα p]
  intro i hi
  have hi' := hsub_base _ p hi
  simp only [gelsRejectionSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
  exact hi'.trans (div_le_div_of_nonneg_right hβ_le (Nat.cast_nonneg _))

/-- **DAG Benjamini--Hochberg FDR control under PRDS** (`\label{PROP_DAG_BH}`): for `0 ≤ α`, if all
`p`-values are measurable, satisfy `isPRDS H μ P`, and true-null `p`-values are super-uniform,
then `Statistics.fdr H μ (fun x ↦ dagBHRejectionSet D α (fun j ↦ P j x)) ≤ α`. -/
theorem dagBH_fdr_le_of_isPRDS [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (D : Digraph ι) {P : ι → 𝒳 → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hP_meas : ∀ i, Measurable (P i)) (hP_prds : isPRDS H μ P)
    (hP_unif : ∀ i ∈ Statistics.trueNulls H μ, IsSuperUniformOn μ (P i)) :
    Statistics.fdr H μ (fun x ↦ dagBHRejectionSet D α (fun j ↦ P j x)) ≤ α := by
  by_cases hι : IsEmpty ι
  · have hem (x : 𝒳) : dagBHRejectionSet D α (fun j ↦ P j x) = ∅ := Finset.eq_empty_of_isEmpty _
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
          Statistics.fdp H μ (dagBHRejectionSet D 0 (fun j ↦ P j x)) = 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
        have hmem_empty : dagBHRejectionSet D 0 (fun j ↦ P j x) ∩
            Statistics.trueNulls H μ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rw [Finset.mem_inter] at hi
          have hpi : P i x ≤ 0 := by
            have hi' := (mem_dagRejectionSet_iff D _ _ i).mp hi.1 i (self_mem_dagAncestors D i)
            simpa using hi'
          exact hx (Set.mem_biUnion hi.2 hpi)
        simp [Statistics.fdp_def, Statistics.falseDiscoveries_def, hmem_empty]
      rw [Statistics.fdr_def, integral_eq_zero_of_ae h_ae]
    · have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hc_sum : ∑ _ : ↥(Statistics.trueNulls H μ), (1 / (Fintype.card ι : ℝ)) ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_one_div, div_le_one hm_pos]
        exact_mod_cast Finset.card_le_univ (Statistics.trueNulls H μ)
      have hc1 : ∀ β > 0, ∀ x,
          (Statistics.falseDiscoveries H μ
            (dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) (fun j ↦ P j x)) : ℝ) ≤
          ∑ i : ↥(Statistics.trueNulls H μ),
            (1 : ℝ) * {x | P i.1 x ≤ β / (Fintype.card ι : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) x := by
        intro β _ x
        rw [Statistics.falseDiscoveries_def, Finset.inter_comm,
          ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum,
          ← Finset.sum_coe_sort (Statistics.trueNulls H μ)]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i.1 ∈ dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ))
            (fun j ↦ P j x)
        · have hpi : P i.1 x ≤ β / (Fintype.card ι : ℝ) :=
            (mem_dagRejectionSet_iff D _ _ i.1).mp hi i.1 (self_mem_dagAncestors D i.1)
          simp [hi, Set.indicator, hpi]
        · simp only [hi, ↓reduceIte, one_mul]
          unfold Set.indicator
          split_ifs <;> norm_num
      have decomp : GELSDecomposition μ P
          (fun β x ↦ (Statistics.falseDiscoveries H μ
            (dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) (fun j ↦ P j x)) : ℝ)) :=
        { κ := ↥(Statistics.trueNulls H μ)
          fintypeKappa := inferInstance
          w := fun _ ↦ 1
          hw_nonneg := fun _ ↦ zero_le_one
          E := fun i β ↦ {x | P i.1 x ≤ β / (Fintype.card ι : ℝ)}
          hE_meas := fun i _ _ ↦ measurableSet_le (hP_meas i.1) measurable_const
          hE_mono := fun i _ _ _ hβ _ hx ↦ hx.trans (div_le_div_of_nonneg_right hβ hm_pos.le)
          c := fun _ ↦ 1 / (Fintype.card ι : ℝ)
          hc_nonneg := fun _ ↦ by positivity
          hc_sum := hc_sum
          c1 := hc1
          c2 := fun i β hβ ↦ by
            rw [one_mul, one_div_mul_eq_div]
            exact (hP_unif i.1 i.2).measureReal_le_of_nonneg (div_nonneg hβ.le hm_pos.le)
          c3 := fun i ψ hψ_meas hψ_mono hψ_bdd β₁ β₂ hβ₁ hβ₁₂ hm₁ ↦
            (isPRDS_iff_forall_isPositiveDependentError H μ P).mp hP_prds i.1 i.2
              ψ hψ_meas hψ_mono hψ_bdd (div_pos hβ₁ hm_pos)
              (div_le_div_of_nonneg_right hβ₁₂ hm_pos.le) hm₁ }
      exact gels_fdr_le H hP_meas hα_pos
        (fun β q ↦ dagRejectionSet D (fun _ ↦ β / (Fintype.card ι : ℝ)) q)
        (fun x _ _ _ _ hβ ↦ Finset.card_le_card (dagRejectionSet_mono_thresholds D
          (fun _ ↦ div_le_div_of_nonneg_right hβ hm_pos.le) _))
        (fun β _ ↦ measurable_dagRejectionSet D _ measurable_pi_apply)
        (fun β _ p q hpq ↦ Finset.card_le_card (dagRejectionSet_anti_pvalues D _ hpq))
        decomp

end DAGBH

section Witness

/-- Product uniform `[0, 1]^9` probability measure on `Fin 9 → ℝ` for the Figure 1 benchmark
DAG (`fig1Digraph`). -/
noncomputable def fig1WitnessMeasure : Measure (Fin 9 → ℝ) :=
  Measure.pi fun _ : Fin 9 ↦ Statistics.uniformUnitIntervalMeasure

/-- Definitional unfolding of `fig1WitnessMeasure`. -/
theorem fig1WitnessMeasure_def :
    fig1WitnessMeasure = Measure.pi fun _ : Fin 9 ↦ Statistics.uniformUnitIntervalMeasure :=
  rfl

/-- `fig1WitnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFig1WitnessMeasure :
    IsProbabilityMeasure fig1WitnessMeasure := by
  rw [fig1WitnessMeasure]; infer_instance

/-- The coordinate projections on `Fin 9 → ℝ` are mutually independent under
`fig1WitnessMeasure`. -/
theorem fig1Witness_iIndepFun :
    iIndepFun (fun (i : Fin 9) (x : Fin 9 → ℝ) ↦ x i) fig1WitnessMeasure :=
  iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Under `fig1WitnessMeasure`, each coordinate projection `x ↦ x i` has uniform `[0, 1]`
marginal CDF on `Set.Icc 0 1`. -/
theorem fig1Witness_marginal (i : Fin 9) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    fig1WitnessMeasure.real {x : Fin 9 → ℝ | x i ≤ u} = u := by
  let s : Fin 9 → Set ℝ := fun j ↦ if j = i then Set.Iic u else Set.univ
  have hpre : {x : Fin 9 → ℝ | x i ≤ u} = Set.univ.pi s := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    exact ⟨fun hx j ↦ by split_ifs with hji <;> [exact hji ▸ hx; trivial],
      fun hx ↦ by simpa using hx i⟩
  rw [hpre, fig1WitnessMeasure, Measure.real, Measure.pi_pi]
  have hprod : ∏ j : Fin 9, Statistics.uniformUnitIntervalMeasure (s j) =
      Statistics.uniformUnitIntervalMeasure (Set.Iic u) := by
    rw [Finset.prod_eq_single i]
    · simp [s]
    · intro j _ hji; simp [s, hji, measure_univ]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hprod]
  exact Statistics.uniformUnitIntervalMeasure_real_Iic hu

private noncomputable def fig1NullFamily : Fin 9 → Set (Measure (Fin 9 → ℝ)) := fun i ↦
  if i.1 < 5 then {fig1WitnessMeasure} else ∅

/-- Joint intended-domain non-vacuity witness on Figure 1 (`fig1Digraph`, `Fin 9`, with 5 true
nulls `H_1..H_5` and 4 false nulls `H_6..H_9`): verifies `IsProbabilityMeasure`, `iIndepFun`,
`isPRDS`, `IsSuperUniformOn`, and simultaneous PFER/FDR control for `dagTesting_pfer_le`,
`dagGELS_fdr_le`, and `dagBH_fdr_le_of_isPRDS`. -/
theorem fig1_nonvacuity_witness :
    let H : Fin 9 → Set (Measure (Fin 9 → ℝ)) := fun i ↦
      if i.1 < 5 then {fig1WitnessMeasure} else ∅
    let P : Fin 9 → (Fin 9 → ℝ) → ℝ := fun i x ↦ x i
    IsProbabilityMeasure fig1WitnessMeasure ∧
      (Statistics.trueNulls H fig1WitnessMeasure).Nonempty ∧
      (Statistics.falseNulls H fig1WitnessMeasure).Nonempty ∧
      (∀ i, Measurable (P i)) ∧
      iIndepFun P fig1WitnessMeasure ∧
      isPRDS H fig1WitnessMeasure P ∧
      (∀ i ∈ Statistics.trueNulls H fig1WitnessMeasure,
        IsSuperUniformOn fig1WitnessMeasure (P i)) ∧
      (∀ {α lam : ℝ}, 0 < α → 0 < lam →
        pfer H fig1WitnessMeasure
            (fun x ↦ dagRejectionSet fig1Digraph
              (fun i ↦ dagThreshold fig1Digraph isAcyclic_fig1Digraph lam α i) (fun i ↦ P i x)) ≤
          α) ∧
      (∀ {α lam : ℝ}, 0 < α → 0 < lam →
        Statistics.fdr H fig1WitnessMeasure
            (fun x ↦ gelsRejectionSet
              (fun β q ↦ dagRejectionSet fig1Digraph
                (fun i ↦ dagThreshold fig1Digraph isAcyclic_fig1Digraph lam β i) q)
              (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ P j x)) ≤ α) ∧
      (∀ {α : ℝ}, 0 ≤ α →
        Statistics.fdr H fig1WitnessMeasure
            (fun x ↦ dagBHRejectionSet fig1Digraph α (fun j ↦ P j x)) ≤ α) := by
  change IsProbabilityMeasure fig1WitnessMeasure ∧
    (Statistics.trueNulls fig1NullFamily fig1WitnessMeasure).Nonempty ∧
    (Statistics.falseNulls fig1NullFamily fig1WitnessMeasure).Nonempty ∧
    (∀ i : Fin 9, Measurable (fun x : Fin 9 → ℝ ↦ x i)) ∧
    iIndepFun (fun (i : Fin 9) (x : Fin 9 → ℝ) ↦ x i) fig1WitnessMeasure ∧
    isPRDS fig1NullFamily fig1WitnessMeasure (fun (i : Fin 9) (x : Fin 9 → ℝ) ↦ x i) ∧
    (∀ i ∈ Statistics.trueNulls fig1NullFamily fig1WitnessMeasure,
      IsSuperUniformOn fig1WitnessMeasure (fun x : Fin 9 → ℝ ↦ x i)) ∧
    (∀ {α lam : ℝ}, 0 < α → 0 < lam →
      pfer fig1NullFamily fig1WitnessMeasure
          (fun x ↦ dagRejectionSet fig1Digraph
            (fun i ↦ dagThreshold fig1Digraph isAcyclic_fig1Digraph lam α i) (fun i ↦ x i)) ≤
        α) ∧
    (∀ {α lam : ℝ}, 0 < α → 0 < lam →
      Statistics.fdr fig1NullFamily fig1WitnessMeasure
          (fun x ↦ gelsRejectionSet
            (fun β q ↦ dagRejectionSet fig1Digraph
              (fun i ↦ dagThreshold fig1Digraph isAcyclic_fig1Digraph lam β i) q)
            (fun r ↦ 1 / max (r : ℝ) 1) α (fun j ↦ x j)) ≤ α) ∧
    (∀ {α : ℝ}, 0 ≤ α →
      Statistics.fdr fig1NullFamily fig1WitnessMeasure
          (fun x ↦ dagBHRejectionSet fig1Digraph α (fun j ↦ x j)) ≤ α)
  have hprob : IsProbabilityMeasure fig1WitnessMeasure := inferInstance
  have hmeas : ∀ i : Fin 9, Measurable (fun x : Fin 9 → ℝ ↦ x i) := fun i ↦ measurable_pi_apply i
  have hind := fig1Witness_iIndepFun
  have hprds := isPRDS_of_iIndepFun fig1NullFamily hmeas hind
  have hunif : ∀ i ∈ Statistics.trueNulls fig1NullFamily fig1WitnessMeasure,
      IsSuperUniformOn fig1WitnessMeasure (fun x : Fin 9 → ℝ ↦ x i) :=
    fun i _ u hu ↦ (fig1Witness_marginal i ⟨hu.1.le, hu.2.le⟩).le
  have htrue : (Statistics.trueNulls fig1NullFamily fig1WitnessMeasure).Nonempty :=
    ⟨0, (Statistics.mem_trueNulls_iff fig1NullFamily fig1WitnessMeasure 0).mpr
      (by simp [fig1NullFamily])⟩
  have hfalse : (Statistics.falseNulls fig1NullFamily fig1WitnessMeasure).Nonempty :=
    ⟨5, (Statistics.mem_falseNulls_iff fig1NullFamily fig1WitnessMeasure 5).mpr
      (by simp [fig1NullFamily])⟩
  exact ⟨hprob, htrue, hfalse, hmeas, hind, hprds, hunif,
    fun hα hlam ↦ dagTesting_pfer_le fig1NullFamily fig1Digraph isAcyclic_fig1Digraph hlam hα.le
      hmeas hind hunif,
    fun hα hlam ↦ dagGELS_fdr_le fig1NullFamily fig1Digraph isAcyclic_fig1Digraph hlam hα
      hmeas hind hunif,
    fun hα ↦ dagBH_fdr_le_of_isPRDS fig1NullFamily fig1Digraph hα hmeas hprds hunif⟩

end Witness

end Papers.arxiv_1812_00258
