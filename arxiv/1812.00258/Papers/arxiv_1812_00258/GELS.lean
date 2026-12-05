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

/-!
# The General Large-Scale Testing (GELS) Procedure and Step-Up Equivalence

This module formalizes the GELS rejection procedure, its monotonicity/measurability/cardinality
API, step-up reduction, Benjamini--Hochberg specialization, and fixed-point iteration algorithm
from Section 3 of Wenge Guo, Gavin Lynch, and Joseph P. Romano, *"A New Approach for Large Scale
Multiple Testing with Application to FDR Control for Graphically Structured Hypotheses"*
(`arXiv:1812.00258v1`):

1. **The GELS procedure (`\label{GELS procedure}`, `\label{EQN_SINGLE_FAMILY_R}`)**:
   `gelsCount` and `gelsRejectionSet`, together with monotonicity in `p`-values
   (`gelsCount_anti_pvalues_on`, `gelsCount_anti_pvalues`), measurability (`measurable_gelsCount`,
   `measurable_gelsRejectionSet`), self-consistency (`gelsCount_self_consistent`, Remark 3.1
   `\label{REMARK_SELF_CONSISTENCY}`), and rejection-set cardinality
   (`card_gelsRejectionSet_eq_gelsCount`).
2. **Step-up and Benjamini--Hochberg reductions**:
   reduction of single-step base procedures to step-up procedures
   (`gelsCount_singleStep_eq_stepUpCount`, `gelsRejectionSet_singleStep_eq_stepUpSet`, Remark 3.2
   `\label{REMARK_STEPUP}`) and equivalence of GELS with Bonferroni base procedure and
   `W(r) = 1 / max r 1` to Benjamini--Hochberg (`gelsRejectionSet_bonferroni_eq_bh`, Example 3.1
   `\label{EQN_BH}`).
3. **Descending fixed-point iteration algorithm (Remark 3.3)**:
   `gelsIter`, `gelsIter_antitone`, `gelsIter_fixed_eq_gelsCount`, and `gelsIter_converges`.

Conditions C1--C3 (`GELSDecomposition`), Theorem 3.1 (`gels_error_control`), and FDR control
(`gels_fdr_le`, `gels_penalized_fdr_le`, `bh_fdr_le_of_isPRDS`) live in
`Papers.arxiv_1812_00258.GELSControl`.

## Main declarations

- `Papers.arxiv_1812_00258.gelsCount`, `Papers.arxiv_1812_00258.gelsRejectionSet`
- `Papers.arxiv_1812_00258.gelsCount_anti_pvalues_on`,
  `Papers.arxiv_1812_00258.gelsCount_anti_pvalues`
- `Papers.arxiv_1812_00258.gelsCount_self_consistent`,
  `Papers.arxiv_1812_00258.card_gelsRejectionSet_eq_gelsCount`
- `Papers.arxiv_1812_00258.measurable_gelsCount_pvalues`,
  `Papers.arxiv_1812_00258.measurable_gelsCount`,
  `Papers.arxiv_1812_00258.measurable_gelsRejectionSet`
- `Papers.arxiv_1812_00258.gelsCount_singleStep_eq_stepUpCount`,
  `Papers.arxiv_1812_00258.gelsRejectionSet_singleStep_eq_stepUpSet`,
  `Papers.arxiv_1812_00258.gelsRejectionSet_bonferroni_eq_bh`
- `Papers.arxiv_1812_00258.gelsIter`, `Papers.arxiv_1812_00258.gelsIter_converges`

## Source correspondence

From `Lynch_Guo_Romano_2017_rev1.tex` (`arXiv:1812.00258v1`):
- Example 3.1 (`\label{EQN_BH}`): `gelsRejectionSet_bonferroni_eq_bh`.
- Definition 3.1 (`\label{GELS procedure}`, `\label{EQN_SINGLE_FAMILY_R}`): `gelsCount`,
  `gelsRejectionSet`.
- Remark 3.1 (`\label{REMARK_SELF_CONSISTENCY}`): `gelsCount_self_consistent`,
  `card_gelsRejectionSet_eq_gelsCount`.
- Remark 3.2 (`\label{REMARK_STEPUP}`): `gelsCount_singleStep_eq_stepUpCount`,
  `gelsRejectionSet_singleStep_eq_stepUpSet`.
- Remark 3.3: `gelsIter`, `gelsIter_antitone`, `gelsIter_fixed_eq_gelsCount`,
  `gelsIter_converges`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_1812_00258

section GELSProcedure

/-- The GELS rejection count (`\label{EQN_SINGLE_FAMILY_R}`):
`R = max {r ∈ {0, ..., m} : r ≤ R_base(α / W(r))}`. -/
noncomputable def gelsCount (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) : ℕ :=
  (Finset.Icc 0 m).sup fun r ↦ if r ≤ R_base (α / W r) then r else 0

/-- Definitional unfolding of `gelsCount`. -/
lemma gelsCount_def (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) :
    gelsCount m W R_base α =
      (Finset.Icc 0 m).sup fun r ↦ if r ≤ R_base (α / W r) then r else 0 :=
  rfl

/-- The GELS rejection count is bounded above by `m`. -/
theorem gelsCount_le (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) :
    gelsCount m W R_base α ≤ m := by
  rw [gelsCount_def]
  refine Finset.sup_le fun r hr ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hr).2
  · exact Nat.zero_le _

/-- Any `r ≤ m` with `r ≤ R_base (α / W r)` is a lower bound on `gelsCount m W R_base α`. -/
theorem le_gelsCount_of_le (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) {r : ℕ}
    (hr : r ≤ m) (hcond : r ≤ R_base (α / W r)) :
    r ≤ gelsCount m W R_base α := by
  rw [gelsCount_def]
  have hle := Finset.le_sup (f := fun k ↦ if k ≤ R_base (α / W k) then k else 0)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩)
  split_ifs at hle
  exact hle

/-- The GELS rejection count satisfies `R ≤ R_base (α / W R)`. -/
theorem gelsCount_le_base (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) :
    gelsCount m W R_base α ≤ R_base (α / W (gelsCount m W R_base α)) := by
  by_cases h0 : gelsCount m W R_base α = 0
  · simp [h0]
  · have hne : (Finset.Icc 0 m).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩
    rw [gelsCount_def] at h0 ⊢
    obtain ⟨r, _, hreq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 m) hne
      fun k ↦ if k ≤ R_base (α / W k) then k else 0
    change _ = _ at hreq
    split_ifs at hreq with hcond
    · rw [hreq]; exact hcond
    · omega

/-- If `R₁ β ≤ R₂ β` for all `β`, then `gelsCount m W R₁ α ≤ gelsCount m W R₂ α`. -/
theorem gelsCount_mono_base (m : ℕ) (W : ℕ → ℝ) {R₁ R₂ : ℝ → ℕ}
    (hR : ∀ β, R₁ β ≤ R₂ β) (α : ℝ) :
    gelsCount m W R₁ α ≤ gelsCount m W R₂ α :=
  le_gelsCount_of_le m W R₂ α (gelsCount_le m W R₁ α)
    ((gelsCount_le_base m W R₁ α).trans (hR _))

/-- If `R_base (α / W r)` is antitone in the `p`-value vector for every `r ∈ {0, ..., m}`, then
`p ↦ gelsCount m W (fun β ↦ R_base β p) α` is antitone in `p`. -/
theorem gelsCount_anti_pvalues_on {ι : Type*} (m : ℕ) (W : ℕ → ℝ)
    {R_base : ℝ → (ι → ℝ) → ℕ} (α : ℝ)
    (hR : ∀ r ∈ Finset.Icc 0 m, Antitone (R_base (α / W r))) :
    Antitone fun p : ι → ℝ ↦ gelsCount m W (fun β ↦ R_base β p) α := by
  intro p q hpq
  dsimp only
  rw [gelsCount_def]
  refine Finset.sup_le fun r hr ↦ ?_
  split_ifs with hq
  · exact le_gelsCount_of_le m W (fun β ↦ R_base β p) α (Finset.mem_Icc.mp hr).2
      (hq.trans (hR r hr hpq))
  · exact Nat.zero_le _

/-- If `R_base β` is antitone in the `p`-value vector for every `β`, then
`p ↦ gelsCount m W (fun β ↦ R_base β p) α` is antitone in `p`. -/
theorem gelsCount_anti_pvalues {ι : Type*} (m : ℕ) (W : ℕ → ℝ)
    {R_base : ℝ → (ι → ℝ) → ℕ} (α : ℝ)
    (hR : ∀ β, Antitone (fun p : ι → ℝ ↦ R_base β p)) :
    Antitone fun p : ι → ℝ ↦ gelsCount m W (fun β ↦ R_base β p) α :=
  gelsCount_anti_pvalues_on m W α fun r _ ↦ hR (α / W r)

/-- **GELS self-consistency** (`\label{REMARK_SELF_CONSISTENCY}`): when `0 ≤ α`, `W` is
positive and non-increasing on `{0, ..., m}`, and `R_base` is monotone on `[0, ∞)` and bounded by
`m`, `gelsCount m W R_base α = R_base (α / W (gelsCount m W R_base α))`. -/
theorem gelsCount_self_consistent {m : ℕ} {W : ℕ → ℝ} {R_base : ℝ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (hR_mono : MonotoneOn R_base (Set.Ici 0))
    (hR_bound : ∀ β ≥ 0, R_base β ≤ m) :
    gelsCount m W R_base α = R_base (α / W (gelsCount m W R_base α)) := by
  set R := gelsCount m W R_base α
  have hle_base : R ≤ R_base (α / W R) := gelsCount_le_base m W R_base α
  have hR_le_m : R ≤ m := gelsCount_le m W R_base α
  have hWR_pos : 0 < W R := hW_pos R (Finset.mem_Icc.mpr ⟨Nat.zero_le R, hR_le_m⟩)
  have hβR_nonneg : 0 ≤ α / W R := div_nonneg hα hWR_pos.le
  by_cases hRm : R = m
  · exact le_antisymm hle_base (hRm ▸ hR_bound (α / W R) hβR_nonneg)
  · have hlt : R < m := lt_of_le_of_ne hR_le_m hRm
    have hR1_mem : R + 1 ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hWR1_pos : 0 < W (R + 1) := hW_pos (R + 1) hR1_mem
    have hnot : ¬ (R + 1 ≤ R_base (α / W (R + 1))) := fun hcond ↦ by
      have hge := le_gelsCount_of_le m W R_base α (by omega) hcond
      change R + 1 ≤ R at hge
      omega
    have hbase_le : R_base (α / W (R + 1)) ≤ R := by omega
    have hW_le : W (R + 1) ≤ W R :=
      hW_anti ⟨Nat.zero_le R, hR_le_m⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.le_succ R)
    have hβ_le : α / W R ≤ α / W (R + 1) :=
      div_le_div_of_nonneg_left hα hWR1_pos hW_le
    have hβR1_nonneg : 0 ≤ α / W (R + 1) := div_nonneg hα hWR1_pos.le
    exact le_antisymm hle_base ((hR_mono hβR_nonneg hβR1_nonneg hβ_le).trans hbase_le)

/-- The GELS rejection set (`\label{GELS procedure}`):
applies the base rejection rule `S_base` at level `α / W R` where
`R = gelsCount (#ι) W (fun β ↦ #(S_base β p)) α`. -/
noncomputable def gelsRejectionSet {ι : Type*} [Fintype ι]
    (S_base : ℝ → (ι → ℝ) → Finset ι) (W : ℕ → ℝ) (α : ℝ) (p : ι → ℝ) : Finset ι :=
  S_base (α / W (gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β p)) α)) p

/-- Definitional unfolding of `gelsRejectionSet`. -/
lemma gelsRejectionSet_def {ι : Type*} [Fintype ι]
    (S_base : ℝ → (ι → ℝ) → Finset ι) (W : ℕ → ℝ) (α : ℝ) (p : ι → ℝ) :
    gelsRejectionSet S_base W α p =
      S_base (α / W (gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β p)) α)) p :=
  rfl

/-- By self-consistency (`\label{REMARK_SELF_CONSISTENCY}`), when `0 ≤ α`, `W` is positive and
non-increasing on `{0, ..., #ι}`, and `β ↦ #(S_base β p)` is monotone on `[0, ∞)`, the
cardinality of `gelsRejectionSet S_base W α p` equals
`gelsCount (#ι) W (fun β ↦ #(S_base β p)) α`. -/
theorem card_gelsRejectionSet_eq_gelsCount {ι : Type*} [Fintype ι]
    (S_base : ℝ → (ι → ℝ) → Finset ι) {W : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 (Fintype.card ι))) {p : ι → ℝ}
    (hS_mono : MonotoneOn (fun β ↦ #(S_base β p)) (Set.Ici 0)) :
    #(gelsRejectionSet S_base W α p) =
      gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β p)) α := by
  rw [gelsRejectionSet_def]
  exact (gelsCount_self_consistent hα hW_pos hW_anti hS_mono
    fun _ _ ↦ Finset.card_le_univ _).symm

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

private theorem measurable_finset_card {ι : Type*} [Finite ι] :
    Measurable (Finset.card : Finset ι → ℕ) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Measurability of `p ↦ gelsCount m W (fun β ↦ R_base β p) α` on `ι → ℝ`. -/
theorem measurable_gelsCount_pvalues {ι : Type*} (m : ℕ) (W : ℕ → ℝ)
    {R_base : ℝ → (ι → ℝ) → ℕ} (α : ℝ)
    (hR : ∀ r ∈ Finset.Icc 0 m, Measurable (R_base (α / W r))) :
    Measurable fun p : ι → ℝ ↦ gelsCount m W (fun β ↦ R_base β p) α := by
  have h_eq : (fun p : ι → ℝ ↦ gelsCount m W (fun β ↦ R_base β p) α) =
      fun p ↦ (Finset.Icc 0 m).sup fun r ↦ if r ≤ R_base (α / W r) p then r else 0 := by
    ext p; rw [gelsCount_def]
  rw [h_eq]
  refine measurable_finset_sup_nat _ _ fun r hr ↦ ?_
  exact Measurable.ite (measurableSet_le measurable_const (hR r hr))
    measurable_const measurable_const

/-- Measurability of the GELS rejection count composed with measurable `p`-values
`P : ι → 𝒳 → ℝ`. -/
theorem measurable_gelsCount {ι 𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℕ) (W : ℕ → ℝ)
    {R_base : ℝ → (ι → ℝ) → ℕ} (α : ℝ)
    (hR : ∀ r ∈ Finset.Icc 0 m, Measurable (R_base (α / W r)))
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ gelsCount m W (fun β ↦ R_base β (fun i ↦ P i x)) α :=
  (measurable_gelsCount_pvalues m W α hR).comp (Measurable.of_eval hP)

/-- Measurability of the GELS rejection set composed with measurable `p`-values
`P : ι → 𝒳 → ℝ`. -/
theorem measurable_gelsRejectionSet {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (S_base : ℝ → (ι → ℝ) → Finset ι) (W : ℕ → ℝ) (α : ℝ)
    (hS : ∀ r ∈ Finset.Icc 0 (Fintype.card ι), Measurable (S_base (α / W r)))
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ gelsRejectionSet S_base W α (fun i ↦ P i x) := by
  have hp : Measurable (gelsRejectionSet S_base W α) := by
    rw [measurable_finset_iff]
    intro i
    refine measurableSet_setOfPred.mp ?_
    have h_eq : {p : ι → ℝ | i ∈ gelsRejectionSet S_base W α p} =
        ⋃ r ∈ Finset.Icc 0 (Fintype.card ι),
          ({p | gelsCount (Fintype.card ι) W (fun β ↦ #(S_base β p)) α = r} ∩
            {p | i ∈ S_base (α / W r) p}) := by
      ext p
      simp only [gelsRejectionSet_def, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨fun hi ↦ ⟨_, ⟨Nat.zero_le _, gelsCount_le _ _ _ _⟩, rfl, hi⟩,
        fun ⟨_, _, hreq, hi⟩ ↦ hreq ▸ hi⟩
    rw [h_eq]
    have hR_meas := measurable_gelsCount_pvalues (R_base := fun β p ↦ #(S_base β p))
      (Fintype.card ι) W α fun r hr ↦ measurable_finset_card.comp (hS r hr)
    refine Finset.measurableSet_biUnion _ fun r hr ↦ ?_
    exact (measurableSet_eq_fun hR_meas measurable_const).inter
      (measurableSet_setOfPred.mpr ((measurable_finset_iff.mp (hS r hr)) i))
  exact hp.comp (Measurable.of_eval hP)

/-- **Single-step GELS step-up reduction** (`\label{REMARK_STEPUP}`): when the base procedure is a
single-step test rejecting `H_i` iff `P_i ≤ t(β)`, the GELS rejection count coincides with
`Statistics.stepUpCount` with critical constants `r ↦ t(α / W(r))`. -/
theorem gelsCount_singleStep_eq_stepUpCount {ι : Type*} [Fintype ι]
    (t : ℝ → ℝ) (W : ℕ → ℝ) (α : ℝ) (p : ι → ℝ) :
    gelsCount (Fintype.card ι) W
        (fun β ↦ @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ t β)
          (Classical.decPred _) Finset.univ)) α =
      Statistics.stepUpCount (fun r ↦ t (α / W r)) p := by
  classical
  refine le_antisymm ?_ ?_
  · rw [gelsCount_def]
    refine Finset.sup_le fun r hr ↦ ?_
    split_ifs with hcond
    · by_cases hr0 : r = 0
      · simp [hr0]
      · refine Statistics.le_stepUpCount_of_le_card_filter _ _ (Nat.pos_of_ne_zero hr0)
          (Finset.mem_Icc.mp hr).2 ?_
        convert hcond
    · exact Nat.zero_le _
  · by_cases h0 : Statistics.stepUpCount (fun r ↦ t (α / W r)) p = 0
    · simp [h0]
    · set k := Statistics.stepUpCount (fun r ↦ t (α / W r)) p
      have hk_pos : 0 < k := Nat.pos_of_ne_zero h0
      have hk_le : k ≤ Fintype.card ι := Statistics.stepUpCount_le_card _ _
      have hcard := Statistics.stepUpCount_le_card_filter_of_pos (fun r ↦ t (α / W r)) p hk_pos
      refine le_gelsCount_of_le (Fintype.card ι) W _ α hk_le ?_
      convert hcard

/-- **Single-step GELS step-up reduction** (`\label{REMARK_STEPUP}`): when the base procedure is a
single-step test rejecting `H_i` iff `P_i ≤ t(β)` with `t` monotone and `r ↦ α / W(r)`
monotone on `{0, ..., #ι}`, the GELS rejection set coincides with `Statistics.stepUpSet (fun r
↦ t (α / W r)) p`. -/
theorem gelsRejectionSet_singleStep_eq_stepUpSet {ι : Type*} [Fintype ι]
    {t : ℝ → ℝ} (ht_mono : Monotone t) {W : ℕ → ℝ} {α : ℝ}
    (hβ_mono : MonotoneOn (fun r ↦ α / W r) (Set.Icc 0 (Fintype.card ι))) (p : ι → ℝ) :
    gelsRejectionSet (fun β q ↦ @Finset.filter ι (fun i ↦ q i ≤ t β)
        (Classical.decPred _) Finset.univ) W α p =
      Statistics.stepUpSet (fun r ↦ t (α / W r)) p := by
  classical
  rw [gelsRejectionSet_def, Statistics.stepUpSet_def]
  have hcount : gelsCount (Fintype.card ι) W
      (fun β ↦ @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ t β)
        (Classical.decPred _) Finset.univ)) α =
      Statistics.stepUpCount (fun r ↦ t (α / W r)) p :=
    gelsCount_singleStep_eq_stepUpCount t W α p
  rw [hcount]
  set k := Statistics.stepUpCount (fun r ↦ t (α / W r)) p
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hpi
    have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have h01 : t (α / W 0) ≤ t (α / W 1) :=
      ht_mono (hβ_mono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hcard_pos⟩ zero_le_one)
    have hk1 : 1 ≤ Statistics.stepUpCount (fun r ↦ t (α / W r)) p :=
      Statistics.le_stepUpCount_of_le_card_filter _ _ le_rfl hcard_pos
        (Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi.trans h01⟩⟩)
    omega
  · simp only [hk0, ↓reduceIte]

/-- **Benjamini--Hochberg GELS reduction** (`\label{EQN_BH}`): for `0 ≤ α`, the GELS procedure
with Bonferroni base procedure `P_i ≤ β / m` and weight function `W(r) = 1 / max(r, 1)`
coincides with the Benjamini--Hochberg procedure (`Statistics.bhRejectionSet α p`). -/
theorem gelsRejectionSet_bonferroni_eq_bh {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) :
    gelsRejectionSet
      (fun β q ↦ @Finset.filter ι (fun i ↦ q i ≤ β / (Fintype.card ι : ℝ))
        (Classical.decPred _) Finset.univ)
      (fun r ↦ 1 / max (r : ℝ) 1) α p =
      Statistics.bhRejectionSet α p := by
  classical
  have ht_mono : Monotone (fun β : ℝ ↦ β / (Fintype.card ι : ℝ)) := fun _ _ hab ↦
    div_le_div_of_nonneg_right hab (Nat.cast_nonneg _)
  have hβ_mono : MonotoneOn (fun r : ℕ ↦ α / (1 / max (r : ℝ) 1))
      (Set.Icc 0 (Fintype.card ι)) := by
    intro r₁ _ r₂ _ hr
    simp only [one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left (max_le_max (Nat.cast_le.mpr hr) le_rfl) hα
  rw [gelsRejectionSet_singleStep_eq_stepUpSet ht_mono hβ_mono p, Statistics.bhRejectionSet_def]
  have hcnt : Statistics.stepUpCount (fun r ↦ α / (1 / max (r : ℝ) 1) / (Fintype.card ι : ℝ)) p =
      Statistics.bhCount α p := by
    rw [Statistics.stepUpCount_def, Statistics.bhCount_def, Statistics.stepUpCount_def]
    refine Finset.sup_congr rfl fun k hk ↦ ?_
    have hk_max : max (k : ℝ) 1 = (k : ℝ) :=
      max_eq_left (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
    simp only [one_div, div_inv_eq_mul, hk_max, Statistics.bhThreshold_def]
    congr! 2
  ext i
  rw [Statistics.mem_stepUpSet_iff, Statistics.mem_stepUpSet_iff, hcnt, ← Statistics.bhCount_def]
  simp only [Statistics.bhThreshold_def, one_div, div_inv_eq_mul]
  by_cases h0 : Statistics.bhCount α p = 0
  · simp [h0]
  · have hpos : 1 ≤ Statistics.bhCount α p := Nat.pos_of_ne_zero h0
    have hmax : max ((Statistics.bhCount α p : ℕ) : ℝ) 1 = (Statistics.bhCount α p : ℝ) :=
      max_eq_left (by exact_mod_cast hpos)
    simp [hmax]

/-! ### Remark 3.3: Descending Fixed-Point Iteration Algorithm -/

/-- The descending fixed-point sequence:
`r_0 = m`, `r_{k+1} = R_base(α / W(r_k))`. -/
noncomputable def gelsIter (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) : ℕ → ℕ
  | 0 => m
  | k + 1 => R_base (α / W (gelsIter m W R_base α k))

@[simp]
theorem gelsIter_zero (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) :
    gelsIter m W R_base α 0 = m :=
  rfl

@[simp]
theorem gelsIter_succ (m : ℕ) (W : ℕ → ℝ) (R_base : ℝ → ℕ) (α : ℝ) (k : ℕ) :
    gelsIter m W R_base α (k + 1) = R_base (α / W (gelsIter m W R_base α k)) :=
  rfl

/-- Every iterate `gelsIter m W R_base α k` is bounded below by `gelsCount m W R_base α` and
above by `m`. -/
theorem gelsCount_le_gelsIter_and_le_m {m : ℕ} {W : ℕ → ℝ} {R_base : ℝ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (hR_mono : MonotoneOn R_base (Set.Ici 0))
    (hR_bound : ∀ β ≥ 0, R_base β ≤ m) (k : ℕ) :
    gelsCount m W R_base α ≤ gelsIter m W R_base α k ∧ gelsIter m W R_base α k ≤ m := by
  induction k with
  | zero => exact ⟨gelsCount_le m W R_base α, le_rfl⟩
  | succ k ih =>
    set r := gelsIter m W R_base α k
    set R := gelsCount m W R_base α
    have hWr_pos : 0 < W r := hW_pos r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, ih.2⟩)
    have hWR_pos : 0 < W R := hW_pos R (Finset.mem_Icc.mpr ⟨Nat.zero_le R, gelsCount_le _ _ _ _⟩)
    have hW_le : W r ≤ W R :=
      hW_anti ⟨Nat.zero_le R, gelsCount_le _ _ _ _⟩ ⟨Nat.zero_le r, ih.2⟩ ih.1
    have hβ_le : α / W R ≤ α / W r := div_le_div_of_nonneg_left hα hWr_pos hW_le
    refine ⟨?_, hR_bound _ (div_nonneg hα hWr_pos.le)⟩
    have h1 := gelsCount_le_base m W R_base α
    have h2 := hR_mono (div_nonneg hα hWR_pos.le) (div_nonneg hα hWr_pos.le) hβ_le
    exact h1.trans h2

/-- The fixed-point sequence `gelsIter m W R_base α` is antitone in the step index `k`. -/
theorem gelsIter_antitone {m : ℕ} {W : ℕ → ℝ} {R_base : ℝ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (hR_mono : MonotoneOn R_base (Set.Ici 0))
    (hR_bound : ∀ β ≥ 0, R_base β ≤ m) :
    Antitone (gelsIter m W R_base α) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    simp only [gelsIter]
    have hWm_pos : 0 < W m := hW_pos m (Finset.mem_Icc.mpr ⟨Nat.zero_le m, le_rfl⟩)
    exact hR_bound _ (div_nonneg hα hWm_pos.le)
  | succ k ih =>
    set r₀ := gelsIter m W R_base α k
    set r₁ := gelsIter m W R_base α (k + 1)
    have hr₀_le : r₀ ≤ m :=
      (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound k).2
    have hr₁_le : r₁ ≤ m :=
      (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound (k + 1)).2
    have hWr₀_pos : 0 < W r₀ := hW_pos r₀ (Finset.mem_Icc.mpr ⟨Nat.zero_le r₀, hr₀_le⟩)
    have hWr₁_pos : 0 < W r₁ := hW_pos r₁ (Finset.mem_Icc.mpr ⟨Nat.zero_le r₁, hr₁_le⟩)
    have hW_le : W r₀ ≤ W r₁ :=
      hW_anti ⟨Nat.zero_le r₁, hr₁_le⟩ ⟨Nat.zero_le r₀, hr₀_le⟩ ih
    have hβ_le : α / W r₁ ≤ α / W r₀ := div_le_div_of_nonneg_left hα hWr₀_pos hW_le
    exact hR_mono (div_nonneg hα hWr₁_pos.le) (div_nonneg hα hWr₀_pos.le) hβ_le

/-- Whenever the fixed-point sequence stabilizes (`r_{k+1} = r_k`), the common value equals
`gelsCount m W R_base α`. -/
theorem gelsIter_fixed_eq_gelsCount {m : ℕ} {W : ℕ → ℝ} {R_base : ℝ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (hR_mono : MonotoneOn R_base (Set.Ici 0))
    (hR_bound : ∀ β ≥ 0, R_base β ≤ m) {k : ℕ}
    (hfix : gelsIter m W R_base α (k + 1) = gelsIter m W R_base α k) :
    gelsIter m W R_base α k = gelsCount m W R_base α := by
  have hge := (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound k).1
  have hle_m := (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound k).2
  have hle : gelsIter m W R_base α k ≤ gelsCount m W R_base α :=
    le_gelsCount_of_le m W R_base α hle_m (by simpa [gelsIter] using hfix.ge)
  exact le_antisymm hle hge

/-- **Finite-step GELS convergence**: the descending iteration `gelsIter m W R_base α` reaches
`gelsCount m W R_base α` in at most `m` steps:
`gelsIter m W R_base α m = gelsCount m W R_base α`. -/
theorem gelsIter_converges {m : ℕ} {W : ℕ → ℝ} {R_base : ℝ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hW_pos : ∀ r ∈ Finset.Icc 0 m, 0 < W r)
    (hW_anti : AntitoneOn W (Set.Icc 0 m))
    (hR_mono : MonotoneOn R_base (Set.Ici 0))
    (hR_bound : ∀ β ≥ 0, R_base β ≤ m) :
    gelsIter m W R_base α m = gelsCount m W R_base α := by
  have h_bound : ∀ k ≤ m, gelsIter m W R_base α k ≤ m - k ∨
      gelsIter m W R_base α k = gelsCount m W R_base α := by
    intro k hk
    induction k with
    | zero => left; simp [gelsIter]
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hstep | hdone
      · have hanti : gelsIter m W R_base α (k + 1) ≤ gelsIter m W R_base α k :=
          gelsIter_antitone hα hW_pos hW_anti hR_mono hR_bound (Nat.le_succ k)
        rcases eq_or_lt_of_le hanti with heq | hlt
        · right
          exact heq.trans (gelsIter_fixed_eq_gelsCount hα hW_pos hW_anti hR_mono hR_bound heq)
        · left
          omega
      · right
        have hanti : gelsIter m W R_base α (k + 1) ≤ gelsIter m W R_base α k :=
          gelsIter_antitone hα hW_pos hW_anti hR_mono hR_bound (Nat.le_succ k)
        have hge := (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound (k + 1)).1
        omega
  rcases h_bound m le_rfl with hle0 | heq
  · have hge0 := (gelsCount_le_gelsIter_and_le_m hα hW_pos hW_anti hR_mono hR_bound m).1
    omega
  · exact heq

end GELSProcedure

end Papers.arxiv_1812_00258
