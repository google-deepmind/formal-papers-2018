module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Pre-Commitment Best-Choice Problem: Definitions, Events, and Exact Algebraic Formulas

Foundational definitions, measurability results, combinatorial event decompositions, and
closed-form algebraic formulas for the pre-commitment full-information best-choice problem
(`arXiv:1805.11556v2`, selecting the maximum of `n` independent draws with pre-committed round
thresholds `k₁, ..., kₙ`).

## Main declarations

* **Sample and remaining maxima**: `Papers.arxiv_1805_11556.sampleMax` and
  `Papers.arxiv_1805_11556.remMax`, with order characterizations, monotonicity, permutation
  invariance, order-statistic bridge (`sampleMax_eq_orderStatistic_last`), and measurability.
* **Pre-commitment 4-outcome events and operational stopping time**:
  `Papers.arxiv_1805_11556.continueBefore`, `Papers.arxiv_1805_11556.winAt`,
  `Papers.arxiv_1805_11556.falsePosAt`, `Papers.arxiv_1805_11556.falseNegAt`,
  `Papers.arxiv_1805_11556.continueAfter`, their measurability, deterministic 4-way
  partition at each round, last-round collapse (`winAt_last_iff`), and the operational stopping
  index `Papers.arxiv_1805_11556.precommitStopIdx` with its equivalence to `winAt` on
  injective samples.
* **Exact closed-form algebraic formulas**: `Papers.arxiv_1805_11556.expF`,
  `Papers.arxiv_1805_11556.sum_expF`, `Papers.arxiv_1805_11556.coeffG`,
  `Papers.arxiv_1805_11556.sum_coeffG_eq`, `Papers.arxiv_1805_11556.pcFormula`,
  `Papers.arxiv_1805_11556.pfnFormula`, `Papers.arxiv_1805_11556.pwFormula`,
  `Papers.arxiv_1805_11556.pwFormula_eq_rec`, `Papers.arxiv_1805_11556.pfpFormula`, and
  `Papers.arxiv_1805_11556.pwTotalFormula`.
* **Identical thresholds and digamma identity**:
  `Papers.arxiv_1805_11556.pwIdentical`, `Papers.arxiv_1805_11556.pwIdenticalFactor`,
  `Papers.arxiv_1805_11556.pwIdenticalTotal`,
  `Papers.arxiv_1805_11556.pwFormula_const_eq_pwIdentical`,
  `Papers.arxiv_1805_11556.pwIdentical_eq_factor`,
  `Papers.arxiv_1805_11556.digamma_nat_add_eulerMascheroniConstant` (with explicit values for
  `n = 2..6`), and `Papers.arxiv_1805_11556.pwIdenticalTotal_eq_digamma`.
* **Threshold strategies and 1-based / `Fin` adapters**:
  `Papers.arxiv_1805_11556.threshOfVec`, `Papers.arxiv_1805_11556.vecOfThresh`,
  `Papers.arxiv_1805_11556.kNaive`, `Papers.arxiv_1805_11556.kNaiveVec`,
  `Papers.arxiv_1805_11556.kApp1`, and `Papers.arxiv_1805_11556.kApp1Vec`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 2 (lines 126–148): 4-outcome round decomposition (`continueBefore`, `winAt`,
  `falsePosAt`, `falseNegAt`, `continueAfter`) and operational stopping rule (`precommitStopIdx`).
* Section 4, Eqs. (4)–(10) (lines 200–254): `pfnFormula`, `pwFormula_eq_rec`, `pfpFormula`,
  `pcFormula`, `expF`, `coeffG`, `sum_expF`, `pwFormula`, and `pwTotalFormula`.
* Section 5, Eqs. (11)–(13) (lines 255–277): `pwIdentical`, `pwIdenticalFactor`,
  `pwIdenticalTotal`, `digamma_nat_add_eulerMascheroniConstant`, and `pwIdenticalTotal_eq_digamma`.
* Section 6, Eq. (14) (lines 278–298): `kNaive`, `kApp1`.
-/

public section

noncomputable section

open Finset MeasureTheory

namespace Papers.arxiv_1805_11556

/-! ### Sample maximum and remaining maximum -/

/-- The maximum value of a nonempty finite tuple `x : Fin n → ℝ`. -/
def sampleMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem sampleMax_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    sampleMax x = Finset.univ.sup' Finset.univ_nonempty x := by rfl

/-- Every entry of a tuple is at most its sample maximum. -/
theorem le_sampleMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) : x i ≤ sampleMax x := by
  rw [sampleMax_def]; exact Finset.le_sup' x (Finset.mem_univ i)

@[simp, grind =]
theorem sampleMax_le_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    sampleMax x ≤ t ↔ ∀ i : Fin n, x i ≤ t := by simp [sampleMax_def]

@[simp, grind =]
theorem sampleMax_lt_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    sampleMax x < t ↔ ∀ i : Fin n, x i < t := by simp [sampleMax_def, Finset.sup'_lt_iff]

/-- Some index attains the sample maximum. -/
theorem exists_eq_sampleMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax x := by
  rw [sampleMax_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

/-- The sample maximum is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_sampleMax {n : ℕ} [NeZero n] : Measurable (sampleMax (n := n)) := by
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
    (f := fun i (x : Fin n → ℝ) ↦ x i) (fun i _ ↦ measurable_pi_apply i)
  ext x; simp [sampleMax_def]

/-- On a tuple of length `m + 1`, `sampleMax` coincides with the greatest order statistic. -/
theorem sampleMax_eq_orderStatistic_last {m : ℕ} (x : Fin (m + 1) → ℝ) :
    sampleMax x = TauCeti.orderStatistic (Fin.last m) x := by
  rw [sampleMax_def, TauCeti.orderStatistic_last]

/-- The sample maximum is invariant under permuting coordinates. -/
@[simp]
theorem sampleMax_comp_perm {n : ℕ} [NeZero n] (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleMax (x ∘ σ) = sampleMax x := by
  refine le_antisymm ?_ ?_
  · rw [sampleMax_le_iff]; exact fun i ↦ le_sampleMax x (σ i)
  · rw [sampleMax_le_iff]; intro i; simpa using le_sampleMax (x ∘ σ) (σ.symm i)

/-- The maximum of the remaining entries `{j : Fin n | r ≤ (j : ℕ)}` starting at round `r`. -/
def remMax {n : ℕ} (r : ℕ) (hr : r < n) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)).sup'
    ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x

theorem remMax_def {n : ℕ} (r : ℕ) (hr : r < n) (x : Fin n → ℝ) :
    remMax r hr x =
      (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)).sup'
        ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x := by rfl

/-- Every entry at index `j ≥ r` is bounded above by `remMax r hr x`. -/
theorem le_remMax {n : ℕ} {r : ℕ} (hr : r < n) (x : Fin n → ℝ) {j : Fin n} (hj : r ≤ (j : ℕ)) :
    x j ≤ remMax r hr x := by
  rw [remMax_def]; exact Finset.le_sup' x (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

@[simp, grind =]
theorem remMax_le_iff {n : ℕ} {r : ℕ} (hr : r < n) (x : Fin n → ℝ) (t : ℝ) :
    remMax r hr x ≤ t ↔ ∀ j : Fin n, r ≤ (j : ℕ) → x j ≤ t := by
  simpa [remMax_def] using Finset.sup'_le_iff
    (s := Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ))
    ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x (a := t)

@[simp, grind =]
theorem remMax_lt_iff {n : ℕ} {r : ℕ} (hr : r < n) (x : Fin n → ℝ) (t : ℝ) :
    remMax r hr x < t ↔ ∀ j : Fin n, r ≤ (j : ℕ) → x j < t := by
  simpa [remMax_def] using Finset.sup'_lt_iff
    (s := Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ))
    (H := ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) (f := x) (a := t)

/-- Some index `j ≥ r` attains `remMax r hr x`. -/
theorem exists_eq_remMax {n : ℕ} {r : ℕ} (hr : r < n) (x : Fin n → ℝ) :
    ∃ j : Fin n, r ≤ (j : ℕ) ∧ x j = remMax r hr x := by
  rw [remMax_def]
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_sup'
    ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ x
  exact ⟨j, (Finset.mem_filter.mp hj).2, hEq.symm⟩

/-- The remaining maximum never exceeds the overall sample maximum. -/
theorem remMax_le_sampleMax {n : ℕ} [NeZero n] {r : ℕ} (hr : r < n) (x : Fin n → ℝ) :
    remMax r hr x ≤ sampleMax x := by rw [remMax_le_iff]; exact fun j _ ↦ le_sampleMax x j

@[simp]
theorem remMax_zero {n : ℕ} [NeZero n] (h0 : 0 < n) (x : Fin n → ℝ) :
    remMax 0 h0 x = sampleMax x := by
  refine le_antisymm (remMax_le_sampleMax h0 x) ?_
  rw [sampleMax_le_iff]; exact fun j ↦ le_remMax h0 x (Nat.zero_le _)

/-- The remaining maximum is antitone in the starting round `r`. -/
theorem remMax_anti {n : ℕ} {r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n) (h : r₁ ≤ r₂)
    (x : Fin n → ℝ) : remMax r₂ hr₂ x ≤ remMax r₁ hr₁ x := by
  rw [remMax_le_iff]; exact fun j hj ↦ le_remMax hr₁ x (h.trans hj)

@[simp]
theorem remMax_last {m : ℕ} (hm : m < m + 1) (x : Fin (m + 1) → ℝ) :
    remMax m hm x = x (Fin.last m) := by
  refine le_antisymm ?_ (le_remMax hm x (by simp))
  rw [remMax_le_iff]; intro j hj; rw [show j = Fin.last m from Fin.ext (by simp; omega)]

/-- The remaining maximum from round `r` is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_remMax {n : ℕ} (r : ℕ) (hr : r < n) : Measurable (remMax r hr) := by
  have h : (remMax r hr : (Fin n → ℝ) → ℝ) =
      (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)).sup'
        (⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ :
          (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)).Nonempty)
        (fun j (x : Fin n → ℝ) ↦ x j) := by
    funext x; rw [remMax_def]
    exact (Finset.sup'_apply _ (fun j (x : Fin n → ℝ) ↦ x j) x).symm
  rw [h]; exact Finset.measurable_sup' _ fun i _ ↦ measurable_pi_apply i

/-! ### Pre-commitment 4-outcome events and operational stopping time -/

/-- The game reaches round `r` without acceptance and without having discarded the sample maximum
(neither win, false positive, nor false negative occurred in any prior round `i < r`). -/
def continueBefore {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < r → x i < k i ∧ x i ≠ sampleMax x

/-- Win at round `r`: the game continues to round `r`, `k r ≤ x r`, and `x r = sampleMax x`. -/
def winAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) : Prop :=
  continueBefore k r x ∧ k r ≤ x r ∧ x r = sampleMax x

/-- False positive loss at round `r`: the game continues to round `r`, `k r ≤ x r`, and
`x r ≠ sampleMax x`. -/
def falsePosAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) : Prop :=
  continueBefore k r x ∧ k r ≤ x r ∧ x r ≠ sampleMax x

/-- False negative loss at round `r`: the game continues to round `r`, `x r < k r`, and
`x r = sampleMax x`. -/
def falseNegAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) : Prop :=
  continueBefore k r x ∧ x r < k r ∧ x r = sampleMax x

/-- Continuation after round `r`: the game continues past round `r` to round `r + 1`. -/
def continueAfter {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) : Prop :=
  continueBefore k ((r : ℕ) + 1) x

theorem continueBefore_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    continueBefore k r x ↔ ∀ i : Fin n, (i : ℕ) < r → x i < k i ∧ x i ≠ sampleMax x := by rfl

theorem winAt_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    winAt k r x ↔ continueBefore k r x ∧ k r ≤ x r ∧ x r = sampleMax x := by rfl

theorem falsePosAt_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    falsePosAt k r x ↔ continueBefore k r x ∧ k r ≤ x r ∧ x r ≠ sampleMax x := by rfl

theorem falseNegAt_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    falseNegAt k r x ↔ continueBefore k r x ∧ x r < k r ∧ x r = sampleMax x := by rfl

theorem continueAfter_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    continueAfter k r x ↔ continueBefore k ((r : ℕ) + 1) x := by rfl

@[simp]
theorem continueBefore_zero {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) :
    continueBefore k 0 x := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Continuation up to a later round implies continuation up to an earlier round. -/
theorem continueBefore_mono {n : ℕ} [NeZero n] {k : Fin n → ℝ} {r₁ r₂ : ℕ} {x : Fin n → ℝ}
    (hr : r₁ ≤ r₂) (h : continueBefore k r₂ x) : continueBefore k r₁ x :=
  fun i hi ↦ h i (lt_of_lt_of_le hi hr)

theorem continueBefore_succ_iff {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    continueBefore k (r + 1) x ↔
      continueBefore k r x ∧ ∀ hr : r < n, x ⟨r, hr⟩ < k ⟨r, hr⟩ ∧ x ⟨r, hr⟩ ≠ sampleMax x := by
  refine ⟨fun h ↦ ⟨continueBefore_mono (Nat.le_succ r) h, fun hr ↦ h ⟨r, hr⟩ (Nat.lt_succ_self r)⟩,
    fun ⟨hprev, hcur⟩ i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
  · exact hprev i hilt
  · have hi' : i = ⟨r, hieq ▸ i.isLt⟩ := Fin.ext hieq; simpa [hi'] using hcur (hieq ▸ i.isLt)

theorem continueAfter_iff {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    continueAfter k r x ↔ continueBefore k r x ∧ x r < k r ∧ x r ≠ sampleMax x := by
  rw [continueAfter_def, continueBefore_succ_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 r.isLt⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ ↦ ⟨h2, h3⟩⟩⟩

/-- The continuation event `continueBefore k r` is measurable. -/
theorem measurableSet_continueBefore {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : ℕ) :
    MeasurableSet {x : Fin n → ℝ | continueBefore k r x} := by
  rw [show {x : Fin n → ℝ | continueBefore k r x} = ⋂ i : Fin n, ⋂ (_ : (i : ℕ) < r),
      ({x : Fin n → ℝ | x i < k i} ∩ {x : Fin n → ℝ | x i ≠ sampleMax x}) by
    ext x; simp [continueBefore_def]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_sampleMax).compl

/-- The round-`r` win event `winAt k r` is measurable. -/
theorem measurableSet_winAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | winAt k r x} := by
  simpa only [winAt_def, Set.ofPred_and] using (measurableSet_continueBefore k r).inter
    ((measurableSet_le measurable_const (measurable_pi_apply r)).inter
      (measurableSet_eq_fun (measurable_pi_apply r) measurable_sampleMax))

/-- The round-`r` false-positive event `falsePosAt k r` is measurable. -/
theorem measurableSet_falsePosAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | falsePosAt k r x} := by
  simpa only [falsePosAt_def, Set.ofPred_and, ne_eq, Set.compl_ofPred] using
    (measurableSet_continueBefore k r).inter
      ((measurableSet_le measurable_const (measurable_pi_apply r)).inter
        (measurableSet_eq_fun (measurable_pi_apply r) measurable_sampleMax).compl)

/-- The round-`r` false-negative event `falseNegAt k r` is measurable. -/
theorem measurableSet_falseNegAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | falseNegAt k r x} := by
  simpa only [falseNegAt_def, Set.ofPred_and] using (measurableSet_continueBefore k r).inter
    ((measurableSet_lt (measurable_pi_apply r) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply r) measurable_sampleMax))

/-- The round-`r` continuation event `continueAfter k r` is measurable. -/
theorem measurableSet_continueAfter {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | continueAfter k r x} := by
  simpa only [continueAfter_def] using measurableSet_continueBefore k ((r : ℕ) + 1)

theorem disjoint_winAt_falsePosAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | winAt k r x} {x | falsePosAt k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2.2

theorem disjoint_winAt_falseNegAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | winAt k r x} {x | falseNegAt k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2.1

theorem disjoint_winAt_continueAfter {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | winAt k r x} {x | continueAfter k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt ((continueAfter_iff k r _).mp h2).2.1 h1.2.1

theorem disjoint_falsePosAt_falseNegAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | falsePosAt k r x} {x | falseNegAt k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2.1

theorem disjoint_falsePosAt_continueAfter {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | falsePosAt k r x} {x | continueAfter k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt ((continueAfter_iff k r _).mp h2).2.1 h1.2.1

theorem disjoint_falseNegAt_continueAfter {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    Disjoint {x | falseNegAt k r x} {x | continueAfter k r x} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ ((continueAfter_iff k r _).mp h2).2.2 h1.2.2

/-- **Four-way partition at round `r`**: `continueBefore k r x` splits into `winAt`,
`falsePosAt`, `falseNegAt`, and `continueAfter`. -/
theorem winAt_or_falsePosAt_or_falseNegAt_or_continueAfter_iff {n : ℕ} [NeZero n]
    (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    winAt k r x ∨ falsePosAt k r x ∨ falseNegAt k r x ∨ continueAfter k r x ↔
      continueBefore k r x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact h.1
    · exact h.1
    · exact h.1
    · exact ((continueAfter_iff k r x).mp h).1
  · by_cases hk : k r ≤ x r <;> by_cases hm : x r = sampleMax x
    · exact Or.inl ⟨h, hk, hm⟩
    · exact Or.inr (Or.inl ⟨h, hk, hm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, lt_of_not_ge hk, hm⟩))
    · exact Or.inr (Or.inr (Or.inr ((continueAfter_iff k r x).mpr ⟨h, lt_of_not_ge hk, hm⟩)))

/-- Set-level 4-way partition of `{x | continueBefore k r x}` at round `r`. -/
theorem winAt_union_falsePosAt_union_falseNegAt_union_continueAfter {n : ℕ} [NeZero n]
    (k : Fin n → ℝ) (r : Fin n) :
    {x | winAt k r x} ∪ {x | falsePosAt k r x} ∪ {x | falseNegAt k r x} ∪
        {x | continueAfter k r x} = {x | continueBefore k r x} := by
  ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, or_assoc]
  exact winAt_or_falsePosAt_or_falseNegAt_or_continueAfter_iff k r x

private lemma eq_sampleMax_last_of_continueBefore {m : ℕ} (k : Fin (m + 1) → ℝ)
    {x : Fin (m + 1) → ℝ} (h : continueBefore k m x) : x (Fin.last m) = sampleMax x := by
  obtain ⟨j, hj⟩ := exists_eq_sampleMax x
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
  · exact absurd hj (h j hlt).2
  · have hj' : j = Fin.last m := Fin.ext (by simpa using heq); simpa [hj'] using hj

/-- In the last round, false positives are impossible because no earlier entry attained the
maximum. -/
@[simp]
theorem not_falsePosAt_last {m : ℕ} (k : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) :
    ¬ falsePosAt k (Fin.last m) x := by
  rintro ⟨hprev, -, hne⟩
  exact hne (eq_sampleMax_last_of_continueBefore k (by simpa using hprev))

/-- In the last round, continuing further is impossible because some entry attains the maximum. -/
@[simp]
theorem not_continueAfter_last {m : ℕ} (k : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) :
    ¬ continueAfter k (Fin.last m) x := by
  intro h; rw [continueAfter_iff] at h
  exact h.2.2 (eq_sampleMax_last_of_continueBefore k (by simpa using h.1))

/-- With a zero last-round threshold and nonnegative last draw, false negatives cannot occur in
the last round. -/
theorem not_falseNegAt_last {m : ℕ} (k : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ)
    (hk : k (Fin.last m) = 0) (hx : 0 ≤ x (Fin.last m)) : ¬ falseNegAt k (Fin.last m) x := by
  rintro ⟨-, hlt, -⟩; linarith

/-- **Last-round collapse**: when `k (Fin.last m) = 0` and `0 ≤ x (Fin.last m)`, winning at the
last round is equivalent to continuing up to the last round. -/
theorem winAt_last_iff {m : ℕ} (k : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ)
    (hk : k (Fin.last m) = 0) (hx : 0 ≤ x (Fin.last m)) :
    winAt k (Fin.last m) x ↔ continueBefore k m x := by
  refine ⟨fun h ↦ by simpa using h.1, fun hprev ↦ ?_⟩
  exact ⟨by simpa using hprev, by linarith, eq_sampleMax_last_of_continueBefore k hprev⟩

/-- The operational pre-commitment stopping index: the least round `r : Fin n` with `k r ≤ x r`,
defaulting to `⟨n - 1, _⟩` if no such round exists. -/
def precommitStopIdx {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) : Fin n :=
  let s := Finset.univ.filter fun r : Fin n ↦ k r ≤ x r
  if hs : s.Nonempty then s.min' hs else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

theorem precommitStopIdx_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) :
    precommitStopIdx k x = let s := Finset.univ.filter fun r : Fin n ↦ k r ≤ x r
      if hs : s.Nonempty then s.min' hs else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by rfl

theorem precommitStopIdx_eq_iff {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) (r : Fin n) :
    precommitStopIdx k x = r ↔
      (∀ i : Fin n, i < r → x i < k i) ∧ ((r : ℕ) + 1 < n → k r ≤ x r) := by
  let s := Finset.univ.filter fun j : Fin n ↦ k j ≤ x j
  have hmem : ∀ j : Fin n, j ∈ s ↔ k j ≤ x j := by simp [s]
  rw [precommitStopIdx_def]; change (if hs : s.Nonempty then s.min' hs else _) = r ↔ _
  split_ifs with hs
  · refine ⟨fun heq ↦ ?_, fun ⟨hlt, hr⟩ ↦ le_antisymm ?_ ?_⟩
    · subst heq; refine ⟨fun i hi ↦ ?_, fun _ ↦ (hmem _).mp (s.min'_mem hs)⟩
      by_contra hle; exact not_lt_of_ge (s.min'_le i ((hmem i).mpr (not_lt.mp hle))) hi
    · by_cases hkr : k r ≤ x r
      · exact s.min'_le r ((hmem r).mpr hkr)
      · have hrl : (r : ℕ) = n - 1 := by by_contra hne; exact hkr (hr (by omega))
        change (s.min' hs : ℕ) ≤ (r : ℕ); have := (s.min' hs).isLt; omega
    · by_contra hlt'
      exact not_le_of_gt (hlt (s.min' hs) (not_le.mp hlt')) ((hmem _).mp (s.min'_mem hs))
  · have hall : ∀ i : Fin n, x i < k i := fun i ↦ by
      by_contra hle; exact hs ⟨i, (hmem i).mpr (not_lt.mp hle)⟩
    refine ⟨fun heq ↦ ?_, fun ⟨_, hr⟩ ↦ ?_⟩
    · subst heq; exact ⟨fun i _ ↦ hall i, fun hlt ↦ absurd hlt (by simp; omega)⟩
    · refine Fin.ext ?_; by_contra hne; exact not_le_of_gt (hall r) (hr (by dsimp at hne; omega))

/-- The operational stopping index is measurable in the sample tuple `x`. -/
@[fun_prop]
theorem measurable_precommitStopIdx {n : ℕ} [NeZero n] (k : Fin n → ℝ) :
    Measurable (precommitStopIdx k) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ ↦ ?_
  rw [show precommitStopIdx k ⁻¹' {r} =
      (⋂ i : Fin n, ⋂ (_ : i < r), {x : Fin n → ℝ | x i < k i}) ∩
        (⋂ (_ : (r : ℕ) + 1 < n), {x : Fin n → ℝ | k r ≤ x r}) by
    ext x; simp [precommitStopIdx_eq_iff]]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) measurable_const).inter
    (MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply r))

/-- On an injective sample with `k_n = 0` and `0 ≤ x_n`, stopping at round `r` on the sample
maximum is equivalent to the round-`r` win event `winAt k r x`. -/
theorem precommitStopIdx_eq_and_eq_sampleMax_iff_winAt {n : ℕ} [NeZero n]
    {k : Fin n → ℝ} {x : Fin n → ℝ} (hinj : Function.Injective x)
    (hk : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0)
    (hx : 0 ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) (r : Fin n) :
    precommitStopIdx k x = r ∧ x r = sampleMax x ↔ winAt k r x := by
  constructor
  · rintro ⟨hstop, hmax⟩; rw [precommitStopIdx_eq_iff] at hstop
    refine ⟨fun i hi ↦ ⟨hstop.1 i hi, fun hEq ↦ ?_⟩, ?_, hmax⟩
    · have hir : i = r := hinj (hEq.trans hmax.symm); subst hir; exact (lt_irrefl (i : ℕ) hi).elim
    · by_cases hlt : (r : ℕ) + 1 < n
      · exact hstop.2 hlt
      · have hr_last : r = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := Fin.ext (by simp; omega)
        subst hr_last; linarith
  · rintro ⟨hprev, hkr, hmax⟩
    exact ⟨(precommitStopIdx_eq_iff k x r).mpr ⟨fun i hi ↦ (hprev i hi).1, fun _ ↦ hkr⟩, hmax⟩

/-- On an injective sample with `k_n = 0` and `0 ≤ x_n`, the stopped draw equals the sample
maximum if and only if a win event occurs at some round. -/
theorem apply_precommitStopIdx_eq_sampleMax_iff {n : ℕ} [NeZero n]
    {k : Fin n → ℝ} {x : Fin n → ℝ} (hinj : Function.Injective x)
    (hk : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0)
    (hx : 0 ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) :
    x (precommitStopIdx k x) = sampleMax x ↔ ∃ r : Fin n, winAt k r x := by
  refine ⟨fun hmax ↦ ⟨precommitStopIdx k x,
    (precommitStopIdx_eq_and_eq_sampleMax_iff_winAt hinj hk hx _).mp ⟨rfl, hmax⟩⟩, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨hstop, hmax⟩ := (precommitStopIdx_eq_and_eq_sampleMax_iff_winAt hinj hk hx r).mpr hr
  rwa [hstop]

/-- Win events at distinct rounds are mutually exclusive. -/
theorem eq_of_winAt_of_winAt {n : ℕ} [NeZero n] {k : Fin n → ℝ} {x : Fin n → ℝ}
    {r₁ r₂ : Fin n} (h₁ : winAt k r₁ x) (h₂ : winAt k r₂ x) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (not_le_of_gt (h₂.1 r₁ hlt).1)
  · rfl
  · exact absurd h₂.2.1 (not_le_of_gt (h₁.1 r₂ hgt).1)

/-- Win events at distinct rounds are disjoint as sets of samples. -/
theorem disjoint_winAt_of_ne {n : ℕ} [NeZero n] (k : Fin n → ℝ) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Disjoint {x : Fin n → ℝ | winAt k r₁ x} {x : Fin n → ℝ | winAt k r₂ x} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_winAt_of_winAt h₁ h₂)

/-! ### Closed-form algebraic formulas -/

/-- The monomial exponent `f(i, j, n, r)` in the continuation probability decomposition. -/
def expF (i j n r : ℕ) : ℕ := if i = j then n - r + i else if i < j then 1 else 0

theorem expF_def (i j n r : ℕ) :
    expF i j n r = if i = j then n - r + i else if i < j then 1 else 0 := by rfl

@[simp]
theorem expF_self (i n r : ℕ) : expF i i n r = n - r + i := by simp [expF_def]

theorem expF_of_lt {i j : ℕ} (n r : ℕ) (h : i < j) : expF i j n r = 1 := by
  simp [expF_def, h.ne, h]

theorem expF_of_gt {i j : ℕ} (n r : ℕ) (h : j < i) : expF i j n r = 0 := by
  simp [expF_def, h.ne', not_lt_of_gt h]

/-- Degree identity for the continuation probability monomials: for `1 ≤ i ≤ r ≤ n`, the
exponents `expF i j n r` over `j ∈ [1, r]` sum to `n`. -/
theorem sum_expF {i n r : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) (hrn : r ≤ n) :
    ∑ j ∈ Finset.Icc 1 r, expF i j n r = n := by
  have hsplit : Finset.Icc 1 r = (Finset.Icc 1 (i - 1) ∪ {i}) ∪ Finset.Icc (i + 1) r := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj hj' ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj hj'; omega),
    Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp only [Finset.mem_Icc]; omega)),
    Finset.sum_singleton, expF_self,
    Finset.sum_eq_zero fun j hj ↦ expF_of_gt n r (by have := (Finset.mem_Icc.mp hj).2; omega),
    Finset.sum_congr rfl fun j hj ↦
      expF_of_lt n r (by have := (Finset.mem_Icc.mp hj).1; omega)]
  simp; omega

/-- The coefficient `g(i, n, r) = (n - r) / ((n - r + i - 1)(n - r + i))` in the continuation
probability formula. -/
def coeffG (i n r : ℕ) : ℝ :=
  ((n - r : ℕ) : ℝ) / (((n - r + i - 1 : ℕ) : ℝ) * ((n - r + i : ℕ) : ℝ))

theorem coeffG_def (i n r : ℕ) :
    coeffG i n r =
      ((n - r : ℕ) : ℝ) / (((n - r + i - 1 : ℕ) : ℝ) * ((n - r + i : ℕ) : ℝ)) := by rfl

private theorem sum_inv_mul_succ_Icc (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (((d + i - 1 : ℕ) : ℝ) * ((d + i : ℕ) : ℝ)) =
      1 / (d : ℝ) - 1 / ((d + m : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    simp [show d + 1 - 1 = d by omega]; field_simp; ring
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, show d + (m + 1) - 1 = d + m by omega,
      show ((d + (m + 1) : ℕ) : ℝ) = ((d + m : ℕ) : ℝ) + 1 by push_cast; ring]
    have hdm_ne : ((d + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdm1_ne : ((d + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

/-- Telescoping sum of `coeffG i n r` over `i ∈ [1, r]` for `1 ≤ r < n`. -/
theorem sum_coeffG_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    ∑ i ∈ Finset.Icc 1 r, coeffG i n r = 1 - (n - r : ℝ) / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast_d : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn.le
  rw [show ∑ i ∈ Finset.Icc 1 r, coeffG i n r = ((n - r : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 r,
      (1 : ℝ) / (((n - r + i - 1 : ℕ) : ℝ) * ((n - r + i : ℕ) : ℝ)) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [coeffG_def]; ring,
    sum_inv_mul_succ_Icc (n - r) r (by omega) hr1, show n - r + r = n by omega]
  have hnr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by rw [← hcast_d]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [hcast_d]; field_simp

/-- Closed-form continuation probability `PC(n, r)` after `r` rounds under thresholds `k`. -/
def pcFormula (n r : ℕ) (k : ℕ → ℝ) : ℝ :=
  if r = 0 then 1 else if n ≤ r then 0 else (∏ j ∈ Finset.Icc 1 r, k j) -
    ∑ i ∈ Finset.Icc 1 r, coeffG i n r * (∏ j ∈ Finset.Icc 1 r, k j ^ expF i j n r)

theorem pcFormula_def (n r : ℕ) (k : ℕ → ℝ) : pcFormula n r k =
    if r = 0 then 1 else if n ≤ r then 0 else (∏ j ∈ Finset.Icc 1 r, k j) -
      ∑ i ∈ Finset.Icc 1 r, coeffG i n r * (∏ j ∈ Finset.Icc 1 r, k j ^ expF i j n r) := by rfl

@[simp]
theorem pcFormula_zero (n : ℕ) (k : ℕ → ℝ) : pcFormula n 0 k = 1 := by simp [pcFormula_def]

theorem pcFormula_of_ge {n r : ℕ} (hr : 1 ≤ r) (hnr : n ≤ r) (k : ℕ → ℝ) :
    pcFormula n r k = 0 := by simp [pcFormula_def, show r ≠ 0 by omega, hnr]

theorem pcFormula_apply {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ → ℝ) : pcFormula n r k =
    (∏ j ∈ Finset.Icc 1 r, k j) -
      ∑ i ∈ Finset.Icc 1 r, coeffG i n r * (∏ j ∈ Finset.Icc 1 r, k j ^ expF i j n r) := by
  simp [pcFormula_def, show r ≠ 0 by omega, show ¬ n ≤ r by omega]

/-- Closed-form false-negative probability `PFN(n, r) = k_r ^ n / n` at round `r`. -/
def pfnFormula (n r : ℕ) (k : ℕ → ℝ) : ℝ := if 1 ≤ r ∧ r ≤ n then k r ^ n / n else 0

theorem pfnFormula_def (n r : ℕ) (k : ℕ → ℝ) :
    pfnFormula n r k = if 1 ≤ r ∧ r ≤ n then k r ^ n / n else 0 := by rfl

theorem pfnFormula_apply {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (k : ℕ → ℝ) :
    pfnFormula n r k = k r ^ n / n := by simp [pfnFormula_def, hr1, hrn]

/-- Closed-form win probability `PW(n, r)` at round `r`, obtained from
`PC(n, r - 1) / (n - r + 1) - PFN(n, r)`. -/
def pwFormula (n r : ℕ) (k : ℕ → ℝ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n then 1 / (n - r + 1 : ℝ) * (∏ j ∈ Finset.Icc 1 (r - 1), k j) -
    ∑ i ∈ Finset.Icc 1 (r - 1), (1 / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) *
      ∏ j ∈ Finset.Icc 1 (r - 1), k j ^ expF i j n (r - 1)) - k r ^ n / n
  else 0

theorem pwFormula_def (n r : ℕ) (k : ℕ → ℝ) : pwFormula n r k =
    if 1 ≤ r ∧ r ≤ n then 1 / (n - r + 1 : ℝ) * (∏ j ∈ Finset.Icc 1 (r - 1), k j) -
      ∑ i ∈ Finset.Icc 1 (r - 1), (1 / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) *
        ∏ j ∈ Finset.Icc 1 (r - 1), k j ^ expF i j n (r - 1)) - k r ^ n / n
    else 0 := by rfl

/-- Recurrence relating `pwFormula n r k` to `pcFormula n (r - 1) k` and `pfnFormula n r k`. -/
theorem pwFormula_eq_rec {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (k : ℕ → ℝ) :
    pwFormula n r k = pcFormula n (r - 1) k / (n - r + 1 : ℝ) - pfnFormula n r k := by
  have hcond : 1 ≤ r ∧ r ≤ n := ⟨hr1, hrn⟩
  simp only [pwFormula_def, hcond, and_self, ↓reduceIte, pfnFormula_apply hr1 hrn]
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · simp [pcFormula_zero]
  · rw [pcFormula_apply (by omega) (by omega)]
    have hden_eq : (n : ℝ) - (r : ℝ) + 1 = ((n - (r - 1) : ℕ) : ℝ) := by
      rw [show n - (r - 1) = n - r + 1 by omega, Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]
    have hden_ne : (n : ℝ) - (r : ℝ) + 1 ≠ 0 := by
      rw [hden_eq]; exact Nat.cast_ne_zero.mpr (by omega)
    rw [sub_div, Finset.sum_div]; congr 1; congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeffG_def, show n - (r - 1) + i - 1 = n - r + i by omega,
        show n - (r - 1) + i = n - r + i + 1 by omega, ← hden_eq]; field_simp

/-- Closed-form false-positive probability `PFP(n, r)` defined by the round conservation
identity `PC(n, r - 1) = PW(n, r) + PFP(n, r) + PFN(n, r) + PC(n, r)` (Eq. (6)). -/
def pfpFormula (n r : ℕ) (k : ℕ → ℝ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n then (pcFormula n (r - 1) k - (pwFormula n r k + pfnFormula n r k)) -
    pcFormula n r k else 0

theorem pfpFormula_def (n r : ℕ) (k : ℕ → ℝ) : pfpFormula n r k =
    if 1 ≤ r ∧ r ≤ n then (pcFormula n (r - 1) k - (pwFormula n r k + pfnFormula n r k)) -
      pcFormula n r k else 0 := by rfl

/-- Four-outcome conservation law at round `r`: `PW + PFP + PFN + PC` equals the previous
continuation probability `PC(n, r - 1)`. -/
theorem pw_add_pfp_add_pfn_add_pc_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (k : ℕ → ℝ) :
    pwFormula n r k + pfpFormula n r k + pfnFormula n r k + pcFormula n r k =
      pcFormula n (r - 1) k := by
  have hcond : 1 ≤ r ∧ r ≤ n := ⟨hr1, hrn⟩
  simp only [pfpFormula_def, hcond, and_self, ↓reduceIte]; ring

/-- Total closed-form win probability `PW(n) = ∑_{r=1}^n PW(n, r)`. -/
def pwTotalFormula (n : ℕ) (k : ℕ → ℝ) : ℝ := ∑ r ∈ Finset.Icc 1 n, pwFormula n r k

theorem pwTotalFormula_def (n : ℕ) (k : ℕ → ℝ) :
    pwTotalFormula n k = ∑ r ∈ Finset.Icc 1 n, pwFormula n r k := by rfl

/-! ### Identical decision numbers and the digamma formula -/

/-- Round-`r` win probability `PW_k(n, r)` for an identical threshold `k` in rounds `1 .. n - 1`
and `0` in round `n`. -/
def pwIdentical (n r : ℕ) (k : ℝ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n then
    k ^ (r - 1) / (n - r + 1 : ℝ) - k ^ n / (n - r + 1 : ℝ) + (if r = n then k ^ n / n else 0)
  else 0

theorem pwIdentical_def (n r : ℕ) (k : ℝ) : pwIdentical n r k =
    if 1 ≤ r ∧ r ≤ n then k ^ (r - 1) / (n - r + 1 : ℝ) - k ^ n / (n - r + 1 : ℝ) +
      (if r = n then k ^ n / n else 0) else 0 := by rfl

/-- Factored form of `PW_k(n, r)` with `k ^ n` pulled out. -/
def pwIdenticalFactor (n r : ℕ) (k : ℝ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n then k ^ n * (1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
    1 / (n - r + 1 : ℝ) + if r = n then 1 / (n : ℝ) else 0) else 0

theorem pwIdenticalFactor_def (n r : ℕ) (k : ℝ) : pwIdenticalFactor n r k =
    if 1 ≤ r ∧ r ≤ n then k ^ n * (1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
      1 / (n - r + 1 : ℝ) + if r = n then 1 / (n : ℝ) else 0) else 0 := by rfl

/-- Total win probability `PW_k(n) = ∑_{r=1}^n PW_k(n, r)` for identical decision thresholds. -/
def pwIdenticalTotal (n : ℕ) (k : ℝ) : ℝ := ∑ r ∈ Finset.Icc 1 n, pwIdentical n r k

theorem pwIdenticalTotal_def (n : ℕ) (k : ℝ) :
    pwIdenticalTotal n k = ∑ r ∈ Finset.Icc 1 n, pwIdentical n r k := by rfl

/-- Specializing `pwFormula` to `{k, k, ..., k, 0}` yields `pwIdentical`. -/
theorem pwFormula_const_eq_pwIdentical {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (k : ℝ) :
    pwFormula n r (fun j ↦ if j = n then 0 else k) = pwIdentical n r k := by
  have hk_lt : ∀ j ∈ Finset.Icc 1 (r - 1), (if j = n then (0 : ℝ) else k) = k := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hprod₁ : ∏ j ∈ Finset.Icc 1 (r - 1), (if j = n then (0 : ℝ) else k) = k ^ (r - 1) := by
    rw [Finset.prod_congr rfl hk_lt, Finset.prod_const, Nat.card_Icc]; simp
  have hprod₂ : ∀ i ∈ Finset.Icc 1 (r - 1),
      ∏ j ∈ Finset.Icc 1 (r - 1), (if j = n then (0 : ℝ) else k) ^ expF i j n (r - 1) = k ^ n :=
    fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [hk_lt j hj],
        Finset.prod_pow_eq_pow_sum, sum_expF hi'.1 hi'.2 (by omega)]
  have hsum : ∑ i ∈ Finset.Icc 1 (r - 1),
      (1 / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) *
        ∏ j ∈ Finset.Icc 1 (r - 1), (if j = n then (0 : ℝ) else k) ^ expF i j n (r - 1)) =
      k ^ n * (1 / (n - r + 1 : ℝ) - 1 / (n : ℝ)) := by
    rw [show (∑ i ∈ Finset.Icc 1 (r - 1),
        1 / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) *
          ∏ j ∈ Finset.Icc 1 (r - 1), (if j = n then (0 : ℝ) else k) ^ expF i j n (r - 1)) =
      k ^ n * ∑ i ∈ Finset.Icc 1 (r - 1),
        (1 : ℝ) / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hprod₂ i hi]; ring]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp [sub_self, show (n : ℝ) - 1 + 1 = n by ring]
    · have hcast_sum : ∑ i ∈ Finset.Icc 1 (r - 1),
          (1 : ℝ) / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.Icc 1 (r - 1),
            (1 : ℝ) / (((n - r + 1 + i - 1 : ℕ) : ℝ) * ((n - r + 1 + i : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          rw [show n - r + 1 + i - 1 = n - r + i by omega,
            show n - r + 1 + i = n - r + i + 1 by omega]
      rw [hcast_sum, sum_inv_mul_succ_Icc (n - r + 1) (r - 1) (by omega) (by omega),
        show n - r + 1 + (r - 1) = n by omega, show ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - r + 1 by
          rw [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]]
  have hcond : 1 ≤ r ∧ r ≤ n := ⟨hr1, hrn⟩
  simp only [pwFormula_def, pwIdentical_def, hcond, and_self, ↓reduceIte]; rw [hprod₁, hsum]
  by_cases hr_eq : r = n
  · subst hr_eq; simp [zero_pow (by omega : r ≠ 0)]; ring
  · simp [hr_eq]; ring

/-- For nonzero `k`, `pwIdentical n r k` equals its factored form `pwIdenticalFactor n r k`. -/
theorem pwIdentical_eq_factor {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {k : ℝ} (hk : k ≠ 0) :
    pwIdentical n r k = pwIdenticalFactor n r k := by
  have hcond : 1 ≤ r ∧ r ≤ n := ⟨hr1, hrn⟩
  simp only [pwIdentical_def, pwIdenticalFactor_def, hcond, and_self, ↓reduceIte]
  have hpow : k ^ n / k ^ (n - r + 1) = k ^ (r - 1) := by
    rw [div_eq_iff (pow_ne_zero _ hk), ← pow_add, show r - 1 + (n - r + 1) = n by omega]
  have hden : (n : ℝ) - (r : ℝ) + 1 ≠ 0 := by
    have : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn; linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hpow]; split_ifs with h <;> [field_simp; (field_simp; ring)]

/-- Harmonic sum representation of `Real.digamma n + Real.eulerMascheroniConstant` for `1 ≤ n`. -/
theorem digamma_nat_add_eulerMascheroniConstant (n : ℕ) (hn : 1 ≤ n) :
    Real.digamma n + Real.eulerMascheroniConstant = ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j := by
  have hreg : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (n : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    Real.digamma_apply_add_nat hreg (n - 1), Real.digamma_one,
    show -Real.eulerMascheroniConstant + ∑ k ∈ Finset.range (n - 1), (1 + (k : ℝ))⁻¹ +
      Real.eulerMascheroniConstant = ∑ k ∈ Finset.range (n - 1), (1 + (k : ℝ))⁻¹ by ring]
  exact Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun k _ ↦ by push_cast; rw [one_div, add_comm])

private lemma digamma_add_euler_eval {n : ℕ} (hn : 1 ≤ n) {v : ℝ}
    (hv : ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j = v) :
    Real.digamma (n : ℝ) + Real.eulerMascheroniConstant = v :=
  (digamma_nat_add_eulerMascheroniConstant n hn).trans hv

/-- Explicit value `ψ(2) + γ = 1` from the harmonic sum table. -/
theorem digamma_two_add_eulerMascheroniConstant :
    Real.digamma 2 + Real.eulerMascheroniConstant = 1 := by
  simpa using digamma_add_euler_eval (n := 2) (by norm_num) (by norm_num)

/-- Explicit value `ψ(3) + γ = 3 / 2` from the harmonic sum table. -/
theorem digamma_three_add_eulerMascheroniConstant :
    Real.digamma 3 + Real.eulerMascheroniConstant = 3 / 2 := by
  simpa using digamma_add_euler_eval (n := 3) (by norm_num) (by norm_num [Finset.sum_Icc_succ_top])

/-- Explicit value `ψ(4) + γ = 11 / 6` from the harmonic sum table. -/
theorem digamma_four_add_eulerMascheroniConstant :
    Real.digamma 4 + Real.eulerMascheroniConstant = 11 / 6 := by
  simpa using digamma_add_euler_eval (n := 4) (by norm_num) (by norm_num [Finset.sum_Icc_succ_top])

/-- Explicit value `ψ(5) + γ = 25 / 12` from the harmonic sum table. -/
theorem digamma_five_add_eulerMascheroniConstant :
    Real.digamma 5 + Real.eulerMascheroniConstant = 25 / 12 := by
  simpa using digamma_add_euler_eval (n := 5) (by norm_num) (by norm_num [Finset.sum_Icc_succ_top])

/-- Explicit value `ψ(6) + γ = 137 / 60` from the harmonic sum table. -/
theorem digamma_six_add_eulerMascheroniConstant :
    Real.digamma 6 + Real.eulerMascheroniConstant = 137 / 60 := by
  simpa using digamma_add_euler_eval (n := 6) (by norm_num) (by norm_num [Finset.sum_Icc_succ_top])

/-- Closed form for the total identical-threshold win probability in terms of the digamma
function and the Euler–Mascheroni constant (Eq. (13)). -/
theorem pwIdenticalTotal_eq_digamma {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    pwIdenticalTotal n k =
      k ^ n * (∑ r ∈ Finset.Icc 1 n, 1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
        (Real.digamma n + Real.eulerMascheroniConstant)) := by
  have hsum : pwIdenticalTotal n k = k ^ n *
      (∑ r ∈ Finset.Icc 1 n, 1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
        ∑ r ∈ Finset.Icc 1 n, 1 / (n - r + 1 : ℝ) + 1 / (n : ℝ)) := by
    calc ∑ r ∈ Finset.Icc 1 n, pwIdentical n r k
        = ∑ r ∈ Finset.Icc 1 n, k ^ n * (1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
            1 / (n - r + 1 : ℝ) + if r = n then 1 / (n : ℝ) else 0) :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hmem := Finset.mem_Icc.mp hr
            rw [pwIdentical_eq_factor hmem.1 hmem.2 hk, pwIdenticalFactor_def]
            simp only [hmem, and_self, ↓reduceIte]
      _ = k ^ n * (∑ r ∈ Finset.Icc 1 n, 1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
            ∑ r ∈ Finset.Icc 1 n, 1 / (n - r + 1 : ℝ) + 1 / (n : ℝ)) := by
          rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          congr 2; rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc, hn]
  have hflip : ∑ r ∈ Finset.Icc 1 n, 1 / (n - r + 1 : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j :=
    Finset.sum_bij (fun r _ ↦ n - r + 1) (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun j hj ↦ ⟨n - j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun r hr ↦ by rw [Nat.cast_add, Nat.cast_sub (Finset.mem_Icc.mp hr).2, Nat.cast_one])
  have hsplit : ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j =
      (∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j) + 1 / (n : ℝ) := by
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hsum, hflip, hsplit, digamma_nat_add_eulerMascheroniConstant n hn]; ring

/-- Total win probability for constant thresholds `{k, ..., k, 0}` equals `pwIdenticalTotal`. -/
theorem pwTotalFormula_const_eq_pwIdenticalTotal (n : ℕ) (k : ℝ) :
    pwTotalFormula n (fun j ↦ if j = n then 0 else k) = pwIdenticalTotal n k := by
  rw [pwTotalFormula_def, pwIdenticalTotal_def]
  exact Finset.sum_congr rfl fun r hr ↦
    pwFormula_const_eq_pwIdentical (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 k

/-! ### 1-based / `Fin` adapters and threshold strategies -/

/-- Convert a `0`-indexed `Fin n → ℝ` threshold vector to a `1`-indexed `ℕ → ℝ` sequence
(returning `0` outside `1 ≤ r ≤ n`). -/
def threshOfVec {n : ℕ} (k : Fin n → ℝ) : ℕ → ℝ :=
  fun r ↦ if h : 1 ≤ r ∧ r ≤ n then k ⟨r - 1, by omega⟩ else 0

theorem threshOfVec_def {n : ℕ} (k : Fin n → ℝ) (r : ℕ) :
    threshOfVec k r = if h : 1 ≤ r ∧ r ≤ n then k ⟨r - 1, by omega⟩ else 0 := by rfl

/-- Convert a `1`-indexed `ℕ → ℝ` threshold sequence to a `0`-indexed `Fin n → ℝ` vector. -/
def vecOfThresh (n : ℕ) (k : ℕ → ℝ) : Fin n → ℝ := fun i : Fin n ↦ k ((i : ℕ) + 1)

theorem vecOfThresh_def (n : ℕ) (k : ℕ → ℝ) :
    vecOfThresh n k = fun i : Fin n ↦ k ((i : ℕ) + 1) := by rfl

@[simp]
theorem vecOfThresh_apply (n : ℕ) (k : ℕ → ℝ) (i : Fin n) :
    vecOfThresh n k i = k ((i : ℕ) + 1) := by rfl

@[simp]
theorem threshOfVec_apply_succ {n : ℕ} (k : Fin n → ℝ) (i : Fin n) :
    threshOfVec k ((i : ℕ) + 1) = k i := by
  have hi : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
  simp [threshOfVec_def, hi]

@[simp]
theorem threshOfVec_apply_zero {n : ℕ} (k : Fin n → ℝ) : threshOfVec k 0 = 0 := by
  simp [threshOfVec_def]

@[simp]
theorem threshOfVec_apply_of_gt {n : ℕ} (k : Fin n → ℝ) {r : ℕ} (hr : n < r) :
    threshOfVec k r = 0 := by simp [threshOfVec_def, show ¬ (1 ≤ r ∧ r ≤ n) by omega]

theorem threshOfVec_apply_of_mem {n : ℕ} (k : Fin n → ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    threshOfVec k r = k ⟨r - 1, by omega⟩ := by simp [threshOfVec_def, hr1, hrn]

@[simp]
theorem vecOfThresh_threshOfVec {n : ℕ} (k : Fin n → ℝ) : vecOfThresh n (threshOfVec k) = k := by
  ext i; simp

theorem threshOfVec_vecOfThresh {n : ℕ} (k : ℕ → ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    threshOfVec (vecOfThresh n k) r = k r := by
  rw [threshOfVec_apply_of_mem _ hr1 hrn, vecOfThresh_apply]; congr 1; simp; omega

/-- The naive decreasing decision-number strategy `k_{n, r} = 1 - 1 / (n - r + 1)`. -/
def kNaive (n r : ℕ) : ℝ := if 1 ≤ r ∧ r ≤ n then 1 - 1 / ((n - r + 1 : ℕ) : ℝ) else 0

theorem kNaive_def (n r : ℕ) :
    kNaive n r = if 1 ≤ r ∧ r ≤ n then 1 - 1 / ((n - r + 1 : ℕ) : ℝ) else 0 := by rfl

/-- `Fin n`-indexed wrapper for the naive decision-number strategy. -/
def kNaiveVec (n : ℕ) : Fin n → ℝ := vecOfThresh n (kNaive n)

theorem kNaiveVec_def (n : ℕ) : kNaiveVec n = vecOfThresh n (kNaive n) := by rfl

@[simp]
theorem kNaiveVec_apply (n : ℕ) (i : Fin n) : kNaiveVec n i = kNaive n ((i : ℕ) + 1) := by rfl

@[simp]
theorem kNaive_last (n : ℕ) : kNaive n n = 0 := by by_cases hn : 1 ≤ n <;> simp [kNaive_def, hn]

theorem kNaiveVec_last (m : ℕ) : kNaiveVec (m + 1) (Fin.last m) = 0 := by simp [kNaiveVec_apply]

/-- For `1 ≤ r ≤ n`, the naive threshold lies in `[0, 1)`. -/
theorem kNaive_mem_Ico {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) : kNaive n r ∈ Set.Ico 0 1 := by
  simp only [kNaive_def, hr1, hrn, and_self, ↓reduceIte, Set.mem_Ico]
  have hpos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hle : 1 / ((n - r + 1 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos _) hpos.le
  have hlt := one_div_pos.mpr hpos; exact ⟨by linarith, by linarith⟩

/-- The naive thresholds are nonincreasing in the round index `r ∈ [1, n]`. -/
theorem kNaive_antitone {n r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ n) :
    kNaive n r₂ ≤ kNaive n r₁ := by
  have h2 : 1 ≤ r₂ ∧ r₂ ≤ n := ⟨hr1.trans hr12, hr2⟩
  have h1 : 1 ≤ r₁ ∧ r₁ ≤ n := ⟨hr1, hr12.trans hr2⟩
  simp only [kNaive_def, h2, h1, and_self, ↓reduceIte]
  have hdiv : 1 / ((n - r₁ + 1 : ℕ) : ℝ) ≤ 1 / ((n - r₂ + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast show n - r₂ + 1 ≤ n - r₁ + 1 by omega)
  linarith

/-- The `Fin n`-indexed naive threshold vector is antitone. -/
theorem kNaiveVec_antitone (n : ℕ) : Antitone (kNaiveVec n) :=
  fun _ j hij ↦ kNaive_antitone (Nat.succ_pos _) (Nat.succ_le_succ hij) j.isLt

/-- First-order logarithmic approximation `k_{app1}(n, r) = (1 - 1/n) + (1/n) * log ((n - r)/n)`
for `1 ≤ r < n`, and `0` at `r = n`. -/
def kApp1 (n r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r < n then (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.log (((n - r : ℕ) : ℝ) / n)
  else 0

theorem kApp1_def (n r : ℕ) :
    kApp1 n r = if 1 ≤ r ∧ r < n then
      (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.log (((n - r : ℕ) : ℝ) / n) else 0 := by rfl

/-- `Fin n`-indexed wrapper for the approximate threshold strategy `kApp1`. -/
def kApp1Vec (n : ℕ) : Fin n → ℝ := vecOfThresh n (kApp1 n)

theorem kApp1Vec_def (n : ℕ) : kApp1Vec n = vecOfThresh n (kApp1 n) := by rfl

@[simp]
theorem kApp1Vec_apply (n : ℕ) (i : Fin n) : kApp1Vec n i = kApp1 n ((i : ℕ) + 1) := by rfl

@[simp]
theorem kApp1_last (n : ℕ) : kApp1 n n = 0 := by simp [kApp1_def]

theorem kApp1Vec_last (m : ℕ) : kApp1Vec (m + 1) (Fin.last m) = 0 := by simp [kApp1Vec_apply]

/-- Closed expression for the first-round approximate threshold `k_{app1}(n, 1)` when `2 ≤ n`. -/
theorem kApp1_one {n : ℕ} (hn : 2 ≤ n) :
    kApp1 n 1 = (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.log (((n - 1 : ℕ) : ℝ) / n) := by
  have h : 1 ≤ 1 ∧ 1 < n := ⟨le_rfl, by omega⟩
  simp only [kApp1_def, h, and_self, ↓reduceIte]

/-- For `1 ≤ r < n`, the approximate threshold `kApp1 n r` lies in `[0, 1)`. -/
theorem kApp1_mem_Ico {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) : kApp1 n r ∈ Set.Ico 0 1 := by
  have hcond : 1 ≤ r ∧ r < n := ⟨hr1, hrn⟩
  simp only [kApp1_def, hcond, and_self, ↓reduceIte, Set.mem_Ico]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne1 : (n : ℝ) ≠ 1 := ((by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)).ne'
  have hlog_n : Real.log (n : ℝ) < (n : ℝ) - 1 := Real.log_lt_sub_one_of_pos hn_pos hne1
  have hlog_ge : -Real.log (n : ℝ) ≤ Real.log (((n - r : ℕ) : ℝ) / n) := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (one_div_pos.mpr hn_pos)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ n - r)) hn_pos.le)
  have hpos_arg : 0 < ((n - r : ℕ) : ℝ) / n :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrn)) hn_pos
  have hlog_neg : Real.log (((n - r : ℕ) : ℝ) / n) < 0 :=
    Real.log_neg hpos_arg ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : n - r < n)))
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlog_ge (one_div_pos.mpr hn_pos).le
    have hnonneg : 0 ≤ (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * (-Real.log (n : ℝ)) := by
      rw [show (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * (-Real.log (n : ℝ)) =
        ((n : ℝ) - 1 - Real.log (n : ℝ)) / (n : ℝ) by field_simp; ring]
      exact div_nonneg (by linarith) hn_pos.le
    linarith
  · have := mul_neg_of_pos_of_neg (one_div_pos.mpr hn_pos) hlog_neg
    have := one_div_pos.mpr hn_pos; linarith

/-- The approximate thresholds are nonincreasing in `r ∈ [1, n)`. -/
theorem kApp1_antitone {n r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ < n) :
    kApp1 n r₂ ≤ kApp1 n r₁ := by
  have h2 : 1 ≤ r₂ ∧ r₂ < n := ⟨hr1.trans hr12, hr2⟩
  have h1 : 1 ≤ r₁ ∧ r₁ < n := ⟨hr1, hr12.trans_lt hr2⟩
  simp only [kApp1_def, h2, h1, and_self, ↓reduceIte]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpos₂ : 0 < ((n - r₂ : ℕ) : ℝ) / n :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr2)) hn_pos
  have hle : ((n - r₂ : ℕ) : ℝ) ≤ ((n - r₁ : ℕ) : ℝ) := by
    exact_mod_cast show n - r₂ ≤ n - r₁ by omega
  have hlog := Real.log_le_log hpos₂ (div_le_div_of_nonneg_right hle hn_pos.le)
  have := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hn_pos).le; linarith

/-- The `Fin n`-indexed approximate threshold vector is antitone. -/
theorem kApp1Vec_antitone (n : ℕ) : Antitone (kApp1Vec n) := by
  intro i j hij
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hj_eq | hj_lt
  · have hj_last : (j : ℕ) + 1 = n := hj_eq
    rw [kApp1Vec_apply, kApp1Vec_apply, hj_last, kApp1_last]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hi_eq | hi_lt
    · have hi_last : (i : ℕ) + 1 = n := hi_eq; rw [hi_last, kApp1_last]
    · exact (kApp1_mem_Ico (Nat.succ_pos _) hi_lt).1
  · exact kApp1_antitone (Nat.succ_pos _) (Nat.succ_le_succ hij) hj_lt

end Papers.arxiv_1805_11556
