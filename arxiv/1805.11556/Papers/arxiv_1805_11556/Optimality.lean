module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.Defs
public import Papers.arxiv_1805_11556.Indifference

/-!
# Optimal Pre-Commitment Thresholds, Small-$n$ Analysis, and Single-Threshold Poisson Limit

This module develops optimization theory on the decreasing threshold simplex, exact small-$n$
optimality analyses, certified numerical comparisons against Gilbert–Mosteller thresholds, and the
single-threshold Poisson asymptotic limit (Eq. (3)) for the pre-commitment full-information
best-choice problem (`arXiv:1805.11556v2`, `PreCommitment.tex`, Sections 1, 4–6).

## Main declarations

* **Threshold simplex & attainment of maxima**:
  `Papers.arxiv_1805_11556.thresholdSimplex`, `isClosed_thresholdSimplex`,
  `isCompact_thresholdSimplex`, `nonempty_thresholdSimplex`,
  `gmDecisionNumbers_mem_thresholdSimplex`, `continuous_pwTotalFormula_vec`,
  `exists_max_pwTotalFormula`, `continuous_pwIdenticalTotal`, `exists_max_pwIdenticalTotal`.
* **Exact `n = 2` optimization**:
  `Papers.arxiv_1805_11556.pwTotalFormula_two`,
  `pwTotalFormula_two_le_three_fourths`, `pwTotalFormula_two_eq_three_fourths_iff`,
  `eq_of_max_pwTotalFormula_two`.
* **Exact `n = 3` optimization & Gilbert–Mosteller comparison**:
  `Papers.arxiv_1805_11556.pwin3`, `pwin3_def`, `pwTotalFormula_three_vec`,
  `pwTotalFormula_three_of_mem`, `max_pwTotalFormula_three_interior`,
  `max_pwTotalFormula_three_critical`, `pwin3_critical_unique`,
  `existsUnique_max_pwTotalFormula_three`, `abs_max_pwTotalFormula_three_zero_sub`,
  `abs_max_pwTotalFormula_three_one_sub`, `abs_max_pwTotalFormula_three_val_sub`,
  `abs_pwin3_gm_sub`, `pwin3_gm_lt_opt`.
* **Identical-threshold `n = 2, 3` & `n = 4` checks**:
  `Papers.arxiv_1805_11556.pwIdenticalTotal_two`,
  `pwIdenticalTotal_two_le_three_fourths`, `pwIdenticalTotal_two_eq_three_fourths_iff`,
  `pwIdenticalTotal_three`, `eq_of_max_pwIdenticalTotal_three`,
  `abs_max_pwIdenticalTotal_three_sub`, `abs_max_pwIdenticalTotal_three_val_sub`,
  `pwTotalFormula_four`, `optFourBenchVec_mem_thresholdSimplex`,
  `abs_pwTotalFormula_four_bench_sub`, `lt_max_pwTotalFormula_four`.
* **Asymptotic single-threshold Poisson limit (Eq. (3))**:
  `Papers.arxiv_1805_11556.pwIdenticalTotal_eq_integral`,
  `tendsto_pwIdenticalTotal_one_sub_div`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 4, Eq. (10) (lines 245–254) & Section 6 (lines 278–298): `thresholdSimplex`,
  `isCompact_thresholdSimplex`, `exists_max_pwTotalFormula`, and exact small-`n` (`n = 2, 3, 4`)
  optimizations.
* Section 5, Eqs. (11)–(13) (lines 255–277): `pwIdenticalTotal_two`, `pwIdenticalTotal_three`,
  `exists_max_pwIdenticalTotal`, `eq_of_max_pwIdenticalTotal_three`.
* Section 1, Eq. (3) (lines 84–87) & Section 5 (lines 273–276): `pwIdenticalTotal_eq_integral`,
  `tendsto_pwIdenticalTotal_one_sub_div`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Filter Topology
open scoped Interval

namespace Papers.arxiv_1805_11556

/-! ### Compactness and attainment on the threshold simplex -/

/-- The compact simplex of nonincreasing decision-threshold vectors `k : Fin n → ℝ` with
entries in `[0, 1]` and final-round threshold `0` when `0 < n`. -/
def thresholdSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {k | (∀ i, k i ∈ Set.Icc 0 1) ∧ Antitone k ∧
    ∀ h : 0 < n, k ⟨n - 1, Nat.sub_lt h one_pos⟩ = 0}

theorem thresholdSimplex_def (n : ℕ) :
    thresholdSimplex n =
      {k | (∀ i, k i ∈ Set.Icc 0 1) ∧ Antitone k ∧
        ∀ h : 0 < n, k ⟨n - 1, Nat.sub_lt h one_pos⟩ = 0} := by rfl

@[simp, grind =]
theorem mem_thresholdSimplex_iff {n : ℕ} {k : Fin n → ℝ} :
    k ∈ thresholdSimplex n ↔
      (∀ i, k i ∈ Set.Icc 0 1) ∧ Antitone k ∧
        ∀ h : 0 < n, k ⟨n - 1, Nat.sub_lt h one_pos⟩ = 0 := by rfl

/-- The threshold simplex `thresholdSimplex n` is closed in `Fin n → ℝ`. -/
theorem isClosed_thresholdSimplex (n : ℕ) : IsClosed (thresholdSimplex n) := by
  have hEq : thresholdSimplex n =
      (⋂ i : Fin n, (fun k : Fin n → ℝ ↦ k i) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {k : Fin n → ℝ | k j ≤ k i}) ∩
      (⋂ h : 0 < n, (fun k : Fin n → ℝ ↦ k ⟨n - 1, Nat.sub_lt h one_pos⟩) ⁻¹' {0}) := by
    ext k
    simp only [mem_thresholdSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun i j hij ↦ h2 hij⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun i j hij ↦ h2 i j hij, h3⟩
  rw [hEq]
  refine ((isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i))).inter
    (isClosed_iInter fun h ↦ isClosed_singleton.preimage
      (continuous_apply (⟨n - 1, Nat.sub_lt h one_pos⟩ : Fin n)))

/-- The threshold simplex `thresholdSimplex n` is compact in `Fin n → ℝ`. -/
theorem isCompact_thresholdSimplex (n : ℕ) : IsCompact (thresholdSimplex n) := by
  have hsub : thresholdSimplex n ⊆ Set.pi Set.univ fun (_ : Fin n) ↦ Set.Icc (0 : ℝ) 1 :=
    fun k hk i _ ↦ ((mem_thresholdSimplex_iff).mp hk).1 i
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_thresholdSimplex n) hsub

/-- The threshold simplex `thresholdSimplex n` is nonempty (containing the zero vector). -/
theorem nonempty_thresholdSimplex (n : ℕ) : (thresholdSimplex n).Nonempty :=
  ⟨0, (mem_thresholdSimplex_iff).mpr
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ rfl⟩⟩

/-- The Gilbert–Mosteller decision-number vector belongs to `thresholdSimplex n`. -/
theorem gmDecisionNumbers_mem_thresholdSimplex (n : ℕ) :
    gmDecisionNumbers n ∈ thresholdSimplex n := by
  rw [mem_thresholdSimplex_iff]
  refine ⟨fun i ↦ ⟨gmDecisionNumbers_nonneg n i, (gmDecisionNumbers_lt_one n i).le⟩,
    (strictAnti_gmDecisionNumbers n).antitone, fun hn ↦ ?_⟩
  rw [gmDecisionNumbers_apply]
  have hsub : n - (n - 1) = 1 := by omega
  simp [hsub]

private lemma continuous_threshOfVec_apply (n r : ℕ) :
    Continuous (fun k : Fin n → ℝ ↦ threshOfVec k r) := by
  by_cases h : 1 ≤ r ∧ r ≤ n
  · have hEq : (fun k : Fin n → ℝ ↦ threshOfVec k r) =
        fun k ↦ k ⟨r - 1, by omega⟩ := funext fun k ↦ by simp [threshOfVec_def, h]
    rw [hEq]; exact continuous_apply _
  · have hEq : (fun k : Fin n → ℝ ↦ threshOfVec k r) = fun _ ↦ 0 :=
      funext fun k ↦ by simp [threshOfVec_def, h]
    rw [hEq]; exact continuous_const

/-- Continuity of the total closed-form win probability `pwTotalFormula n (threshOfVec k)` in
the finite threshold vector `k : Fin n → ℝ`. -/
theorem continuous_pwTotalFormula_vec (n : ℕ) :
    Continuous (fun k : Fin n → ℝ ↦ pwTotalFormula n (threshOfVec k)) := by
  simp_rw [pwTotalFormula_def]
  refine continuous_finsetSum _ fun r _ ↦ ?_
  by_cases h : 1 ≤ r ∧ r ≤ n
  · have hEq : (fun k : Fin n → ℝ ↦ pwFormula n r (threshOfVec k)) =
        fun k ↦ 1 / (n - r + 1 : ℝ) * (∏ j ∈ Finset.Icc 1 (r - 1), threshOfVec k j) -
          ∑ i ∈ Finset.Icc 1 (r - 1),
            (1 / (((n - r + i : ℕ) : ℝ) * ((n - r + i + 1 : ℕ) : ℝ)) *
              ∏ j ∈ Finset.Icc 1 (r - 1), threshOfVec k j ^ expF i j n (r - 1)) -
          threshOfVec k r ^ n / n :=
      funext fun k ↦ by simp [pwFormula_def, h]
    rw [hEq]
    refine ((continuous_const.mul (continuous_finsetProd _ fun j _ ↦
      continuous_threshOfVec_apply n j)).sub (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦
        (continuous_threshOfVec_apply n j).pow _))).sub
      ((continuous_threshOfVec_apply n r).pow _ |>.div_const _)
  · have hEq : (fun k : Fin n → ℝ ↦ pwFormula n r (threshOfVec k)) = fun _ ↦ 0 :=
      funext fun k ↦ by simp [pwFormula_def, h]
    rw [hEq]; exact continuous_const

/-- Existence of a maximizer of `pwTotalFormula n (threshOfVec k)` on `thresholdSimplex n`. -/
theorem exists_max_pwTotalFormula (n : ℕ) :
    ∃ k ∈ thresholdSimplex n, ∀ k' ∈ thresholdSimplex n,
      pwTotalFormula n (threshOfVec k') ≤ pwTotalFormula n (threshOfVec k) :=
  (isCompact_thresholdSimplex n).exists_isMaxOn (nonempty_thresholdSimplex n)
    (continuous_pwTotalFormula_vec n).continuousOn

/-- Continuity of the identical-threshold total win probability `pwIdenticalTotal n`. -/
theorem continuous_pwIdenticalTotal (n : ℕ) : Continuous (pwIdenticalTotal n) := by
  have hEq : pwIdenticalTotal n = fun k ↦ ∑ r ∈ Finset.Icc 1 n, pwIdentical n r k :=
    funext fun k ↦ pwIdenticalTotal_def n k
  rw [hEq]
  refine continuous_finsetSum _ fun r _ ↦ ?_
  by_cases h : 1 ≤ r ∧ r ≤ n
  · have hTerm : pwIdentical n r =
        fun k : ℝ ↦ k ^ (r - 1) / (n - r + 1 : ℝ) - k ^ n / (n - r + 1 : ℝ) +
          (if r = n then k ^ n / n else 0) :=
      funext fun k ↦ by simp [pwIdentical_def, h]
    rw [hTerm]
    refine (((continuous_pow _).div_const _).sub ((continuous_pow _).div_const _)).add ?_
    split_ifs
    · exact (continuous_pow _).div_const _
    · exact continuous_const
  · have hTerm : pwIdentical n r = fun _ : ℝ ↦ 0 :=
      funext fun k ↦ by simp [pwIdentical_def, h]
    rw [hTerm]; exact continuous_const

/-- Existence of a maximizer of the identical-threshold win probability `pwIdenticalTotal n` on
the closed unit interval `[0, 1]`. -/
theorem exists_max_pwIdenticalTotal (n : ℕ) :
    ∃ k ∈ Set.Icc (0 : ℝ) 1, ∀ k' ∈ Set.Icc (0 : ℝ) 1,
      pwIdenticalTotal n k' ≤ pwIdenticalTotal n k :=
  isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    (continuous_pwIdenticalTotal n).continuousOn

/-! ### Exact `n = 2` optimization -/

private lemma threshOfVec_two_eval (k₁ k₂ : ℝ) :
    threshOfVec ![k₁, k₂] 1 = k₁ ∧ threshOfVec ![k₁, k₂] 2 = k₂ := by
  refine ⟨?_, ?_⟩
  · simpa using threshOfVec_apply_succ ![k₁, k₂] 0
  · simpa using threshOfVec_apply_succ ![k₁, k₂] 1

/-- Closed-form total win probability for `n = 2` and thresholds `(k₁, 0)`. -/
theorem pwTotalFormula_two (k₁ : ℝ) :
    pwTotalFormula 2 (threshOfVec ![k₁, 0]) = 1 / 2 + k₁ - k₁ ^ 2 := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
  obtain ⟨h1, h2⟩ := threshOfVec_two_eval k₁ 0
  rw [pwTotalFormula_def, hIcc2, Finset.sum_pair (by decide)]
  simp only [pwFormula_def, hIcc0, hIcc1, Nat.reduceSub, Nat.reduceLeDiff, and_self, ↓reduceIte,
    Finset.prod_empty, Finset.sum_empty, Finset.prod_singleton, Finset.sum_singleton, h1, h2,
    expF_self]
  norm_num; ring

/-- Every `n = 2` threshold choice `(k₁, 0)` has total win probability at most `3 / 4`. -/
theorem pwTotalFormula_two_le_three_fourths (k₁ : ℝ) :
    pwTotalFormula 2 (threshOfVec ![k₁, 0]) ≤ 3 / 4 := by
  rw [pwTotalFormula_two]
  nlinarith [sq_nonneg (k₁ - 1 / 2)]

/-- The `n = 2` total win probability equals `3 / 4` if and only if `k₁ = 1 / 2`. -/
theorem pwTotalFormula_two_eq_three_fourths_iff (k₁ : ℝ) :
    pwTotalFormula 2 (threshOfVec ![k₁, 0]) = 3 / 4 ↔ k₁ = 1 / 2 := by
  rw [pwTotalFormula_two]
  constructor <;> intro h <;> nlinarith [sq_nonneg (k₁ - 1 / 2)]

/-- Any maximizer of `pwTotalFormula 2 (threshOfVec ·)` on `thresholdSimplex 2` equals
`![1 / 2, 0]`. -/
theorem eq_of_max_pwTotalFormula_two {k : Fin 2 → ℝ} (hk : k ∈ thresholdSimplex 2)
    (hmax : ∀ k' ∈ thresholdSimplex 2,
      pwTotalFormula 2 (threshOfVec k') ≤ pwTotalFormula 2 (threshOfVec k)) :
    k = ![1 / 2, 0] := by
  have hk_last : k 1 = 0 := ((mem_thresholdSimplex_iff).mp hk).2.2 (by decide)
  have hk_eq : k = ![k 0, 0] := by
    ext i; fin_cases i <;> simp [hk_last]
  have hmem : (![1 / 2, 0] : Fin 2 → ℝ) ∈ thresholdSimplex 2 := by
    rw [mem_thresholdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢, fun _ ↦ by rfl⟩
  have hge := hmax ![1 / 2, 0] hmem
  have hle := pwTotalFormula_two_le_three_fourths (k 0)
  rw [hk_eq] at hge ⊢
  have h34 : pwTotalFormula 2 (threshOfVec ![1 / 2, 0]) = 3 / 4 := by
    rw [pwTotalFormula_two]; norm_num
  have h0 : k 0 = 1 / 2 := (pwTotalFormula_two_eq_three_fourths_iff (k 0)).mp (by linarith)
  simp [h0]

/-! ### Exact `n = 3` optimization analysis -/

/-- Exact total win probability polynomial for `n = 3` (Eq. (10)) as a function of the
first two thresholds `(k₁, k₂)` (with `k₃ = 0`). -/
def pwin3 (k₁ k₂ : ℝ) : ℝ :=
  1 / 3 + k₁ / 2 - k₁ ^ 3 / 2 + k₁ * k₂ - k₁ ^ 2 * k₂ / 2 - k₂ ^ 3 / 2

theorem pwin3_def (k₁ k₂ : ℝ) :
    pwin3 k₁ k₂ = 1 / 3 + k₁ / 2 - k₁ ^ 3 / 2 + k₁ * k₂ - k₁ ^ 2 * k₂ / 2 - k₂ ^ 3 / 2 := by
  rfl

private lemma threshOfVec_three_eval (k₁ k₂ k₃ : ℝ) :
    threshOfVec ![k₁, k₂, k₃] 1 = k₁ ∧ threshOfVec ![k₁, k₂, k₃] 2 = k₂ ∧
      threshOfVec ![k₁, k₂, k₃] 3 = k₃ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using threshOfVec_apply_succ ![k₁, k₂, k₃] 0
  · simpa using threshOfVec_apply_succ ![k₁, k₂, k₃] 1
  · simpa using threshOfVec_apply_succ ![k₁, k₂, k₃] 2

/-- Specialization of `pwTotalFormula 3` to `![k₁, k₂, 0]` equals `pwin3 k₁ k₂`. -/
theorem pwTotalFormula_three_vec (k₁ k₂ : ℝ) :
    pwTotalFormula 3 (threshOfVec ![k₁, k₂, 0]) = pwin3 k₁ k₂ := by
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
  obtain ⟨h1, h2, h3⟩ := threshOfVec_three_eval k₁ k₂ 0
  rw [pwTotalFormula_def, hIcc3]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), pwFormula_def, Nat.reduceLeDiff, and_self,
    ↓reduceIte, Nat.reduceSub, hIcc0, hIcc1, hIcc2, Finset.prod_empty, Finset.sum_empty,
    Finset.prod_singleton, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), h1, h2, h3]
  norm_num [expF_def, pwin3_def]
  ring

/-- On `thresholdSimplex 3`, `pwTotalFormula 3 (threshOfVec k)` reduces to `pwin3 (k 0) (k 1)`. -/
theorem pwTotalFormula_three_of_mem {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3) :
    pwTotalFormula 3 (threshOfVec k) = pwin3 (k 0) (k 1) := by
  have hk_last : k 2 = 0 := ((mem_thresholdSimplex_iff).mp hk).2.2 (by decide)
  have hk_eq : k = ![k 0, k 1, 0] := by ext i; fin_cases i <;> simp [hk_last]
  conv_lhs => rw [hk_eq, pwTotalFormula_three_vec]

private lemma vec3_mem_thresholdSimplex {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    (![a, b, 0] : Fin 3 → ℝ) ∈ thresholdSimplex 3 := by
  rw [mem_thresholdSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> constructor <;> linarith, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith, fun _ ↦ by rfl⟩

private lemma pwin3_edge_le {t : ℝ} (ht : 0 ≤ t) :
    1 / 3 + t / 2 - t ^ 3 / 2 ≤ 206 / 375 := by
  nlinarith [sq_nonneg (t - 3 / 5)]

private lemma pwin3_diag_le {t : ℝ} (ht : 0 ≤ t) : pwin3 t t ≤ 1037 / 1536 := by
  rw [pwin3_def]
  nlinarith [sq_nonneg (t - 5 / 8)]

/-- Any maximizer `k ∈ thresholdSimplex 3` of `pwTotalFormula 3 (threshOfVec ·)` lies in the
strict interior `0 < k 1 < k 0 < 1`. -/
theorem max_pwTotalFormula_three_interior {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    0 < k 1 ∧ k 1 < k 0 ∧ k 0 < 1 := by
  have hk_mem := (mem_thresholdSimplex_iff).mp hk
  have hk1_ge0 : 0 ≤ k 1 := (hk_mem.1 1).1
  have hk0_le1 : k 0 ≤ 1 := (hk_mem.1 0).2
  have hanti : k 1 ≤ k 0 := hk_mem.2.1 (by decide : (0 : Fin 3) ≤ 1)
  have hbench : (293 : ℝ) / 432 ≤ pwin3 (k 0) (k 1) := by
    have htest := hmax ![2 / 3, 1 / 2, 0] (vec3_mem_thresholdSimplex (by norm_num) (by norm_num)
      (by norm_num))
    rw [pwTotalFormula_three_vec, pwTotalFormula_three_of_mem hk, pwin3_def] at htest
    norm_num at htest
    exact htest
  have hk1_pos : 0 < k 1 := by
    refine lt_of_le_of_ne hk1_ge0 fun h0 ↦ ?_
    have h0' : k 1 = 0 := h0.symm
    have hbd := pwin3_edge_le (hk_mem.1 0).1
    rw [pwin3_def, h0'] at hbench
    linarith
  have hk0_lt1 : k 0 < 1 := by
    refine lt_of_le_of_ne hk0_le1 fun h1 ↦ ?_
    have hbd := pwin3_edge_le hk1_ge0
    rw [pwin3_def, h1] at hbench
    linarith
  have hlt : k 1 < k 0 := by
    refine lt_of_le_of_ne hanti fun heq ↦ ?_
    have hbd := pwin3_diag_le hk1_ge0
    rw [← heq] at hbench
    linarith
  exact ⟨hk1_pos, hlt, hk0_lt1⟩

/-- First-order partial-derivative vanishing equations satisfied by any maximizer
`k ∈ thresholdSimplex 3` of `pwTotalFormula 3 (threshOfVec ·)`. -/
theorem max_pwTotalFormula_three_critical {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    (k 0 - k 0 ^ 2 / 2 - 3 / 2 * k 1 ^ 2 = 0) ∧
      (1 / 2 - 3 / 2 * k 0 ^ 2 + k 1 - k 0 * k 1 = 0) := by
  obtain ⟨hk1_pos, hlt, hk0_lt1⟩ := max_pwTotalFormula_three_interior hk hmax
  have hk_val := pwTotalFormula_three_of_mem hk
  have hmax_s : IsLocalMax (fun s ↦ pwin3 (k 0) s) (k 1) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hk1_pos hlt) fun s hs ↦ ?_
    have hle := hmax ![k 0, s, 0] (vec3_mem_thresholdSimplex hs.1.le hs.2.le hk0_lt1.le)
    rwa [pwTotalFormula_three_vec, hk_val] at hle
  have hderiv_s :
      HasDerivAt (fun s ↦ pwin3 (k 0) s) (k 0 - k 0 ^ 2 / 2 - 3 / 2 * k 1 ^ 2) (k 1) := by
    have hs := (((hasDerivAt_const (k 1) (1 / 3 + k 0 / 2 - k 0 ^ 3 / 2)).add
      ((hasDerivAt_id' (k 1)).const_mul (k 0))).sub
      ((hasDerivAt_id' (k 1)).const_mul (k 0 ^ 2 / 2))).sub
      ((hasDerivAt_pow 3 (k 1)).div_const 2)
    have hfun : (fun s ↦ pwin3 (k 0) s) =
        (((fun _ ↦ 1 / 3 + k 0 / 2 - k 0 ^ 3 / 2) + (fun y ↦ k 0 * y)) -
          (fun y ↦ k 0 ^ 2 / 2 * y)) - (fun x ↦ x ^ 3 / 2) := by
      ext s; simp [pwin3_def]; ring
    have hder : k 0 - k 0 ^ 2 / 2 - 3 / 2 * k 1 ^ 2 =
        0 + k 0 * 1 - k 0 ^ 2 / 2 * 1 - ↑3 * k 1 ^ (3 - 1) / 2 := by
      norm_num; ring
    rw [hfun, hder]
    exact hs
  have hmax_t : IsLocalMax (fun t ↦ pwin3 t (k 1)) (k 0) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hlt hk0_lt1) fun t ht ↦ ?_
    have hle := hmax ![t, k 1, 0] (vec3_mem_thresholdSimplex hk1_pos.le ht.1.le ht.2.le)
    rwa [pwTotalFormula_three_vec, hk_val] at hle
  have hderiv_t :
      HasDerivAt (fun t ↦ pwin3 t (k 1)) (1 / 2 - 3 / 2 * k 0 ^ 2 + k 1 - k 0 * k 1) (k 0) := by
    have ht := (((((hasDerivAt_const (k 0) (1 / 3)).add
      ((hasDerivAt_id' (k 0)).div_const 2)).sub
      ((hasDerivAt_pow 3 (k 0)).div_const 2)).add
      ((hasDerivAt_id' (k 0)).mul_const (k 1))).sub
      (((hasDerivAt_pow 2 (k 0)).mul_const (k 1)).div_const 2)).sub
      (hasDerivAt_const (k 0) (k 1 ^ 3 / 2))
    have hfun : (fun t ↦ pwin3 t (k 1)) =
        (((((fun _ ↦ 1 / 3) + (fun x ↦ x / 2)) - (fun x ↦ x ^ 3 / 2)) +
          (fun y ↦ y * k 1)) - (fun x ↦ x ^ 2 * k 1 / 2)) - (fun _ ↦ k 1 ^ 3 / 2) := by
      ext t; simp [pwin3_def]
    have hder : 1 / 2 - 3 / 2 * k 0 ^ 2 + k 1 - k 0 * k 1 =
        0 + 1 / 2 - ↑3 * k 0 ^ (3 - 1) / 2 + 1 * k 1 - ↑2 * k 0 ^ (2 - 1) * k 1 / 2 - 0 := by
      norm_num; ring
    rw [hfun, hder]
    exact ht
  exact ⟨hmax_s.hasDerivAt_eq_zero hderiv_s, hmax_t.hasDerivAt_eq_zero hderiv_t⟩

private lemma pwin3_critical_bounds {k₁ k₂ : ℝ} (hk : 0 ≤ k₂ ∧ k₂ ≤ k₁ ∧ k₁ ≤ 1)
    (h1 : k₁ - k₁ ^ 2 / 2 - 3 / 2 * k₂ ^ 2 = 0)
    (h2 : 1 / 2 - 3 / 2 * k₁ ^ 2 + k₂ - k₁ * k₂ = 0) :
    1 / 2 < k₁ ∧ k₁ < 1 ∧ 0 < k₂ ∧ 3 * k₁ ^ 2 - 1 ≥ 0 ∧
      3 * (3 * k₁ ^ 2 - 1) ^ 2 - 4 * (1 - k₁) ^ 2 * (2 * k₁ - k₁ ^ 2) = 0 := by
  have hk1_lt1 : k₁ < 1 := by
    refine lt_of_le_of_ne hk.2.2 fun hEq ↦ ?_
    rw [hEq] at h2; norm_num at h2
  have h3k1 : 0 ≤ 3 * k₁ ^ 2 - 1 := by nlinarith only [hk.1, hk1_lt1, h2]
  have hk1_gt : 1 / 2 < k₁ := by nlinarith only [h3k1, hk.1, hk.2.1]
  have hk2_pos : 0 < k₂ := by
    refine lt_of_le_of_ne hk.1 fun h0 ↦ ?_
    rw [← h0] at h1
    nlinarith only [hk1_gt, hk1_lt1, h1]
  have hquart : 3 * (3 * k₁ ^ 2 - 1) ^ 2 - 4 * (1 - k₁) ^ 2 * (2 * k₁ - k₁ ^ 2) = 0 := by
    have ha : 3 * k₂ ^ 2 = 2 * k₁ - k₁ ^ 2 := by linarith
    have hb : 2 * (1 - k₁) * k₂ = 3 * k₁ ^ 2 - 1 := by linarith
    calc 3 * (3 * k₁ ^ 2 - 1) ^ 2 - 4 * (1 - k₁) ^ 2 * (2 * k₁ - k₁ ^ 2)
        = 3 * (2 * (1 - k₁) * k₂) ^ 2 - 4 * (1 - k₁) ^ 2 * (3 * k₂ ^ 2) := by rw [ha, hb]
      _ = 0 := by ring
  exact ⟨hk1_gt, hk1_lt1, hk2_pos, h3k1, hquart⟩

private lemma pwin3_quartic_mono_right {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) (hb1 : b < 1)
    (ha3 : 0 ≤ 3 * a ^ 2 - 1) :
    3 * (3 * a ^ 2 - 1) ^ 2 - 4 * (1 - a) ^ 2 * (2 * a - a ^ 2) ≤
      3 * (3 * b ^ 2 - 1) ^ 2 - 4 * (1 - b) ^ 2 * (2 * b - b ^ 2) := by
  have h1a : 0 ≤ 3 * a ^ 2 - 1 := ha3
  have h1b : 3 * a ^ 2 - 1 ≤ 3 * b ^ 2 - 1 := by nlinarith only [ha, hab]
  have h1 : (3 * a ^ 2 - 1) ^ 2 ≤ (3 * b ^ 2 - 1) ^ 2 := by nlinarith only [h1a, h1b]
  have hta : 1 - b ≤ 1 - a := by linarith
  have htb : 0 < 1 - b := by linarith
  have hta_lt : 1 - a < 1 / 2 := by linarith
  have hid : (1 - a) ^ 2 * (2 * a - a ^ 2) - (1 - b) ^ 2 * (2 * b - b ^ 2) =
      ((1 - a) ^ 2 - (1 - b) ^ 2) * (1 - (1 - a) ^ 2 - (1 - b) ^ 2) := by ring
  have hf1 : 0 ≤ (1 - a) ^ 2 - (1 - b) ^ 2 := by nlinarith only [hta, htb]
  have hf2 : 0 ≤ 1 - (1 - a) ^ 2 - (1 - b) ^ 2 := by nlinarith only [hta, htb, hta_lt]
  have h2 : (1 - b) ^ 2 * (2 * b - b ^ 2) ≤ (1 - a) ^ 2 * (2 * a - a ^ 2) := by
    linarith [mul_nonneg hf1 hf2]
  linarith

private lemma pwin3_critical_lt_absurd {k₁ k₂ k₁' k₂' : ℝ}
    (h1 : k₁ - k₁ ^ 2 / 2 - 3 / 2 * k₂ ^ 2 = 0)
    (h2 : 1 / 2 - 3 / 2 * k₁ ^ 2 + k₂ - k₁ * k₂ = 0)
    (h1' : k₁' - k₁' ^ 2 / 2 - 3 / 2 * k₂' ^ 2 = 0)
    (h2' : 1 / 2 - 3 / 2 * k₁' ^ 2 + k₂' - k₁' * k₂' = 0)
    (hk1 : 1 / 2 < k₁) (hk1' : k₁' < 1) (hk2 : 0 < k₂) (hk2' : 0 < k₂')
    (hlt : k₁ < k₁') : False := by
  have hk1_lt1 : k₁ < 1 := hlt.trans hk1'
  have hprod_lt : (1 - k₁) * k₂ < (1 - k₁') * k₂' := by
    have : 3 * k₁ ^ 2 < 3 * k₁' ^ 2 := by nlinarith only [hk1, hlt]
    linarith
  have hdiff_sq : ((1 - k₁) * k₂) ^ 2 - ((1 - k₁') * k₂') ^ 2 =
      ((1 - k₁) ^ 2 - (1 - k₁') ^ 2) * (1 - (1 - k₁) ^ 2 - (1 - k₁') ^ 2) / 3 := by
    have e1 : 3 * k₂ ^ 2 = 2 * k₁ - k₁ ^ 2 := by linarith
    have e2 : 3 * k₂' ^ 2 = 2 * k₁' - k₁' ^ 2 := by linarith
    calc ((1 - k₁) * k₂) ^ 2 - ((1 - k₁') * k₂') ^ 2
        = ((1 - k₁) ^ 2 * (3 * k₂ ^ 2) - (1 - k₁') ^ 2 * (3 * k₂' ^ 2)) / 3 := by ring
      _ = ((1 - k₁) ^ 2 * (2 * k₁ - k₁ ^ 2) - (1 - k₁') ^ 2 * (2 * k₁' - k₁' ^ 2)) / 3 := by
          rw [e1, e2]
      _ = ((1 - k₁) ^ 2 - (1 - k₁') ^ 2) * (1 - (1 - k₁) ^ 2 - (1 - k₁') ^ 2) / 3 := by ring
  have hta_pos : 0 < 1 - k₁' := sub_pos.mpr hk1'
  have htb_lt : 1 - k₁ < 1 / 2 := by linarith
  have hta_lt : 1 - k₁' < 1 - k₁ := by linarith
  have hf1 : 0 < (1 - k₁) ^ 2 - (1 - k₁') ^ 2 := by nlinarith only [hta_pos, hta_lt]
  have hf2 : 0 < 1 - (1 - k₁) ^ 2 - (1 - k₁') ^ 2 := by nlinarith only [hta_pos, hta_lt, htb_lt]
  have hsq_pos : 0 < ((1 - k₁) * k₂) ^ 2 - ((1 - k₁') * k₂') ^ 2 := by
    rw [hdiff_sq]; positivity
  have hp1 : 0 < (1 - k₁) * k₂ := mul_pos (sub_pos.mpr hk1_lt1) hk2
  have hp2 : 0 < (1 - k₁') * k₂' := mul_pos hta_pos hk2'
  nlinarith only [hprod_lt, hsq_pos, hp1, hp2]

/-- Uniqueness of the first-order critical point of `pwin3` in the simplex `0 ≤ k₂ ≤ k₁ ≤ 1`. -/
theorem pwin3_critical_unique {k₁ k₂ k₁' k₂' : ℝ}
    (hk : 0 ≤ k₂ ∧ k₂ ≤ k₁ ∧ k₁ ≤ 1) (hk' : 0 ≤ k₂' ∧ k₂' ≤ k₁' ∧ k₁' ≤ 1)
    (h1 : k₁ - k₁ ^ 2 / 2 - 3 / 2 * k₂ ^ 2 = 0)
    (h2 : 1 / 2 - 3 / 2 * k₁ ^ 2 + k₂ - k₁ * k₂ = 0)
    (h1' : k₁' - k₁' ^ 2 / 2 - 3 / 2 * k₂' ^ 2 = 0)
    (h2' : 1 / 2 - 3 / 2 * k₁' ^ 2 + k₂' - k₁' * k₂' = 0) :
    k₁ = k₁' ∧ k₂ = k₂' := by
  obtain ⟨ha0, ha1, hka_pos, _, _⟩ := pwin3_critical_bounds hk h1 h2
  obtain ⟨hb0, hb1, hkb_pos, _, _⟩ := pwin3_critical_bounds hk' h1' h2'
  have hk1_eq : k₁ = k₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact pwin3_critical_lt_absurd h1 h2 h1' h2' ha0 hb1 hka_pos hkb_pos hlt
    · exact pwin3_critical_lt_absurd h1' h2' h1 h2 hb0 ha1 hkb_pos hka_pos hgt
  subst hk1_eq
  refine ⟨rfl, ?_⟩
  have hmul : (1 - k₁) * (k₂ - k₂') = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha1.ne'))

/-- Existence and uniqueness of the optimal threshold vector in `thresholdSimplex 3`. -/
theorem existsUnique_max_pwTotalFormula_three :
    ∃! k ∈ thresholdSimplex 3, ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k) := by
  obtain ⟨k, hk, hmax⟩ := exists_max_pwTotalFormula 3
  refine ⟨k, ⟨hk, hmax⟩, fun k' ⟨hk', hmax'⟩ ↦ ?_⟩
  have hi := max_pwTotalFormula_three_interior hk hmax
  have hc := max_pwTotalFormula_three_critical hk hmax
  have hi' := max_pwTotalFormula_three_interior hk' hmax'
  have hc' := max_pwTotalFormula_three_critical hk' hmax'
  have huniq := pwin3_critical_unique ⟨hi.1.le, hi.2.1.le, hi.2.2.le⟩
    ⟨hi'.1.le, hi'.2.1.le, hi'.2.2.le⟩ hc.1 hc.2 hc'.1 hc'.2
  have hl : k 2 = 0 := ((mem_thresholdSimplex_iff).mp hk).2.2 (by decide)
  have hl' : k' 2 = 0 := ((mem_thresholdSimplex_iff).mp hk').2.2 (by decide)
  ext i; fin_cases i
  · exact huniq.1.symm
  · exact huniq.2.symm
  · exact hl'.trans hl.symm

private lemma pwin3_critical_enclosure {k₁ k₂ : ℝ} (hk : 0 ≤ k₂ ∧ k₂ ≤ k₁ ∧ k₁ ≤ 1)
    (h1 : k₁ - k₁ ^ 2 / 2 - 3 / 2 * k₂ ^ 2 = 0)
    (h2 : 1 / 2 - 3 / 2 * k₁ ^ 2 + k₂ - k₁ * k₂ = 0) :
    |k₁ - 0.672608| < 1e-5 ∧ |k₂ - 0.545532| < 1e-5 ∧ |pwin3 k₁ k₂ - 0.679846| < 1e-5 := by
  obtain ⟨hk1_gt, hk1_lt1, hk2_pos, hk3, hquart⟩ := pwin3_critical_bounds hk h1 h2
  have hPa : 3 * (3 * (0.672608 : ℝ) ^ 2 - 1) ^ 2 -
      4 * (1 - 0.672608) ^ 2 * (2 * 0.672608 - 0.672608 ^ 2) < 0 := by norm_num
  have hPb : 0 < 3 * (3 * (0.672609 : ℝ) ^ 2 - 1) ^ 2 -
      4 * (1 - 0.672609) ^ 2 * (2 * 0.672609 - 0.672609 ^ 2) := by norm_num
  have hk1_lo : 0.672608 < k₁ := by
    by_contra hle; push Not at hle
    have hmono := pwin3_quartic_mono_right hk1_gt hle (by norm_num) hk3
    linarith
  have hk1_hi : k₁ < 0.672609 := by
    by_contra hle; push Not at hle
    have hmono := pwin3_quartic_mono_right (by norm_num) hle hk1_lt1 (by norm_num)
    linarith
  have hk2_sq : 3 * k₂ ^ 2 = 2 * k₁ - k₁ ^ 2 := by linarith
  have hk2_lo : 0.545531 < k₂ := by
    have hstep : 3 * (0.545531 : ℝ) ^ 2 < 2 * 0.672608 - 0.672608 ^ 2 := by norm_num
    have hinc : 2 * 0.672608 - 0.672608 ^ 2 < 2 * k₁ - k₁ ^ 2 := by nlinarith only [hk1_lo, hk1_lt1]
    nlinarith only [hk2_sq, hstep, hinc, hk2_pos]
  have hk2_hi : k₂ < 0.545533 := by
    have hstep : 2 * (0.672609 : ℝ) - 0.672609 ^ 2 < 3 * 0.545533 ^ 2 := by norm_num
    have hinc : 2 * k₁ - k₁ ^ 2 < 2 * 0.672609 - 0.672609 ^ 2 := by nlinarith only [hk1_hi, hk1_gt]
    nlinarith only [hk2_sq, hstep, hinc, hk2_pos]
  have h1p_lo : (0.672608 : ℝ) ^ 3 < k₁ ^ 3 := pow_lt_pow_left₀ hk1_lo (by norm_num) (by decide)
  have h1p_hi : k₁ ^ 3 < (0.672609 : ℝ) ^ 3 := pow_lt_pow_left₀ hk1_hi (by linarith) (by decide)
  have h2p_lo : (0.545531 : ℝ) ^ 3 < k₂ ^ 3 := pow_lt_pow_left₀ hk2_lo (by norm_num) (by decide)
  have h2p_hi : k₂ ^ 3 < (0.545533 : ℝ) ^ 3 := pow_lt_pow_left₀ hk2_hi (by linarith) (by decide)
  have h12_lo : (0.672608 : ℝ) * 0.545531 < k₁ * k₂ :=
    mul_lt_mul'' hk1_lo hk2_lo (by norm_num) (by norm_num)
  have h12_hi : k₁ * k₂ < (0.672609 : ℝ) * 0.545533 :=
    mul_lt_mul'' hk1_hi hk2_hi (by linarith) (by linarith)
  have h1sq_lo : (0.672608 : ℝ) ^ 2 < k₁ ^ 2 := pow_lt_pow_left₀ hk1_lo (by norm_num) (by decide)
  have h1sq_hi : k₁ ^ 2 < (0.672609 : ℝ) ^ 2 := pow_lt_pow_left₀ hk1_hi (by linarith) (by decide)
  have h112_lo : (0.672608 : ℝ) ^ 2 * 0.545531 < k₁ ^ 2 * k₂ :=
    mul_lt_mul'' h1sq_lo hk2_lo (by norm_num) (by norm_num)
  have h112_hi : k₁ ^ 2 * k₂ < (0.672609 : ℝ) ^ 2 * 0.545533 :=
    mul_lt_mul'' h1sq_hi hk2_hi (by positivity) (by linarith)
  norm_num at h1p_lo h1p_hi h2p_lo h2p_hi h12_lo h12_hi h112_lo h112_hi
  have hp_lo : 0.679843 < pwin3 k₁ k₂ := by rw [pwin3_def]; linarith
  have hp_hi : pwin3 k₁ k₂ < 0.679849 := by rw [pwin3_def]; linarith
  refine ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- Certified enclosure `|k 0 - 0.672608| < 1e-5` for any `n = 3` maximizer `k`. -/
theorem abs_max_pwTotalFormula_three_zero_sub {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    |k 0 - 0.672608| < 1e-5 := by
  have hi := max_pwTotalFormula_three_interior hk hmax
  have hc := max_pwTotalFormula_three_critical hk hmax
  exact (pwin3_critical_enclosure ⟨hi.1.le, hi.2.1.le, hi.2.2.le⟩ hc.1 hc.2).1

/-- Certified enclosure `|k 1 - 0.545532| < 1e-5` for any `n = 3` maximizer `k`. -/
theorem abs_max_pwTotalFormula_three_one_sub {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    |k 1 - 0.545532| < 1e-5 := by
  have hi := max_pwTotalFormula_three_interior hk hmax
  have hc := max_pwTotalFormula_three_critical hk hmax
  exact (pwin3_critical_enclosure ⟨hi.1.le, hi.2.1.le, hi.2.2.le⟩ hc.1 hc.2).2.1

/-- Certified enclosure `|pwin3 (k 0) (k 1) - 0.679846| < 1e-5` for any `n = 3` maximizer `k`. -/
theorem abs_max_pwTotalFormula_three_val_sub {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    |pwin3 (k 0) (k 1) - 0.679846| < 1e-5 := by
  have hi := max_pwTotalFormula_three_interior hk hmax
  have hc := max_pwTotalFormula_three_critical hk hmax
  exact (pwin3_critical_enclosure ⟨hi.1.le, hi.2.1.le, hi.2.2.le⟩ hc.1 hc.2).2.2

/-- Certified evaluation of `pwin3` at the Gilbert–Mosteller `n = 3` decision numbers
`(gmIndiffNumber 3, gmIndiffNumber 2)`: within `1e-5` of `0.677560`. -/
theorem abs_pwin3_gm_sub :
    |pwin3 (gmIndiffNumber 3) (gmIndiffNumber 2) - 0.677560| < 1e-5 := by
  have hgm2 : gmIndiffNumber 2 = 1 / 2 := gmIndiffNumber_two
  have hgm3 := abs_gmIndiffNumber_three_sub
  obtain ⟨h3_lo, h3_hi⟩ := abs_sub_lt_iff.mp hgm3
  have hk1_lo : 0.68989785 < gmIndiffNumber 3 := by linarith
  have hk1_hi : gmIndiffNumber 3 < 0.68989805 := by linarith
  set k1 := gmIndiffNumber 3
  have hpow_lo : (0.68989785 : ℝ) ^ 3 < k1 ^ 3 :=
    pow_lt_pow_left₀ hk1_lo (by norm_num) (by decide)
  have hpow_hi : k1 ^ 3 < (0.68989805 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hk1_hi (by linarith) (by decide)
  have hsq_lo : (0.68989785 : ℝ) ^ 2 < k1 ^ 2 :=
    pow_lt_pow_left₀ hk1_lo (by norm_num) (by decide)
  have hsq_hi : k1 ^ 2 < (0.68989805 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hk1_hi (by linarith) (by decide)
  norm_num at hpow_lo hpow_hi hsq_lo hsq_hi
  have hlo : 0.677558 < pwin3 k1 (1 / 2) := by rw [pwin3_def]; linarith
  have hhi : pwin3 k1 (1 / 2) < 0.677562 := by rw [pwin3_def]; linarith
  rw [hgm2]
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Strict suboptimality of the Gilbert–Mosteller `n = 3` decision numbers relative to any
maximizer `k ∈ thresholdSimplex 3`. -/
theorem pwin3_gm_lt_opt {k : Fin 3 → ℝ} (hk : k ∈ thresholdSimplex 3)
    (hmax : ∀ k' ∈ thresholdSimplex 3,
      pwTotalFormula 3 (threshOfVec k') ≤ pwTotalFormula 3 (threshOfVec k)) :
    pwin3 (gmIndiffNumber 3) (gmIndiffNumber 2) < pwin3 (k 0) (k 1) := by
  have hgm := (abs_sub_lt_iff.mp abs_pwin3_gm_sub).1
  have hopt := (abs_sub_lt_iff.mp (abs_max_pwTotalFormula_three_val_sub hk hmax)).2
  linarith

/-! ### Identical-threshold `n = 2, 3` and `n = 4` evaluations -/

/-- Closed-form identical-threshold win probability for `n = 2`. -/
theorem pwIdenticalTotal_two (k : ℝ) : pwIdenticalTotal 2 k = 1 / 2 + k - k ^ 2 := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [pwIdenticalTotal_def, hIcc2, Finset.sum_pair (by decide)]
  simp [pwIdentical_def]; ring

/-- Every identical threshold `k` for `n = 2` has win probability at most `3 / 4`. -/
theorem pwIdenticalTotal_two_le_three_fourths (k : ℝ) : pwIdenticalTotal 2 k ≤ 3 / 4 := by
  rw [pwIdenticalTotal_two]
  nlinarith [sq_nonneg (k - 1 / 2)]

/-- The `n = 2` identical-threshold win probability equals `3 / 4` iff `k = 1 / 2`. -/
theorem pwIdenticalTotal_two_eq_three_fourths_iff (k : ℝ) :
    pwIdenticalTotal 2 k = 3 / 4 ↔ k = 1 / 2 := by
  rw [pwIdenticalTotal_two]
  constructor <;> intro h <;> nlinarith [sq_nonneg (k - 1 / 2)]

/-- Closed-form identical-threshold win probability for `n = 3` (Eq. (11)). -/
theorem pwIdenticalTotal_three (k : ℝ) :
    pwIdenticalTotal 3 k = 1 / 3 + k / 2 + k ^ 2 - 3 / 2 * k ^ 3 := by
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [pwIdenticalTotal_def, hIcc3]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), pwIdentical_def, Nat.reduceLeDiff, and_self,
    ↓reduceIte, Nat.reduceSub]
  norm_num; ring

/-- Exact formula `k = (2 + √13) / 9` for any maximizer of `pwIdenticalTotal 3` on `[0, 1]`. -/
theorem eq_of_max_pwIdenticalTotal_three {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ k' ∈ Set.Icc (0 : ℝ) 1, pwIdenticalTotal 3 k' ≤ pwIdenticalTotal 3 k) :
    k = (2 + Real.sqrt 13) / 9 := by
  have hbench : (0.67 : ℝ) < pwIdenticalTotal 3 k := by
    have hle := hmax (5 / 8) (by constructor <;> norm_num)
    rw [pwIdenticalTotal_three] at hle
    linarith
  have hk_pos : 0 < k := by
    refine lt_of_le_of_ne hk.1 fun h0 ↦ ?_
    rw [← h0, pwIdenticalTotal_three] at hbench
    norm_num at hbench
  have hk_lt1 : k < 1 := by
    refine lt_of_le_of_ne hk.2 fun h1 ↦ ?_
    rw [h1, pwIdenticalTotal_three] at hbench
    norm_num at hbench
  have hloc : IsLocalMax (pwIdenticalTotal 3) k := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hk_pos hk_lt1) fun t ht ↦
      hmax t (Set.Ioo_subset_Icc_self ht)
  have hderiv : HasDerivAt (pwIdenticalTotal 3) (1 / 2 + 2 * k - 9 / 2 * k ^ 2) k := by
    have hd := (((hasDerivAt_const k (1 / 3)).add ((hasDerivAt_id' k).div_const 2)).add
      (hasDerivAt_pow 2 k)).sub ((hasDerivAt_pow 3 k).const_mul (3 / 2))
    have hEq : pwIdenticalTotal 3 =
        (((fun _ ↦ 1 / 3) + (fun t ↦ t / 2)) + (fun t ↦ t ^ 2)) - (fun t ↦ 3 / 2 * t ^ 3) := by
      ext t; simp [pwIdenticalTotal_three]
    have hder : 1 / 2 + 2 * k - 9 / 2 * k ^ 2 =
        0 + 1 / 2 + ↑2 * k ^ (2 - 1) - 3 / 2 * (↑3 * k ^ (3 - 1)) := by
      norm_num; ring
    rw [hEq, hder]
    exact hd
  have hcrit : 1 / 2 + 2 * k - 9 / 2 * k ^ 2 = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hsq : (9 * k - 2) ^ 2 = 13 := by linarith
  have hnonneg : 0 ≤ 9 * k - 2 := by
    by_contra hlt; push Not at hlt
    have hgt : -2 ≤ 9 * k - 2 := by linarith
    nlinarith
  have hroot : 9 * k - 2 = Real.sqrt 13 := by
    rw [← Real.sqrt_sq hnonneg, hsq]
  linarith

/-- Certified enclosure `|k - 0.622839| < 1e-5` for the `n = 3` single-threshold maximizer `k`. -/
theorem abs_max_pwIdenticalTotal_three_sub {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ k' ∈ Set.Icc (0 : ℝ) 1, pwIdenticalTotal 3 k' ≤ pwIdenticalTotal 3 k) :
    |k - 0.622839| < 1e-5 := by
  have heq := eq_of_max_pwIdenticalTotal_three hk hmax
  have hlo : (3.605551 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 13 < (3.605552 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [heq]
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Certified enclosure `|pwIdenticalTotal 3 k - 0.670256| < 1e-5` for the `n = 3`
single-threshold maximum value. -/
theorem abs_max_pwIdenticalTotal_three_val_sub {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ k' ∈ Set.Icc (0 : ℝ) 1, pwIdenticalTotal 3 k' ≤ pwIdenticalTotal 3 k) :
    |pwIdenticalTotal 3 k - 0.670256| < 1e-5 := by
  have heq := eq_of_max_pwIdenticalTotal_three hk hmax
  have hlo : (3.605551 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 13 < (3.605552 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk_lo : (0.6228390 : ℝ) < k := by rw [heq]; linarith
  have hk_hi : k < (0.6228392 : ℝ) := by rw [heq]; linarith
  rw [pwIdenticalTotal_three]
  have h2_lo : (0.6228390 : ℝ) ^ 2 < k ^ 2 := pow_lt_pow_left₀ hk_lo (by norm_num) (by decide)
  have h2_hi : k ^ 2 < (0.6228392 : ℝ) ^ 2 := pow_lt_pow_left₀ hk_hi (by linarith) (by decide)
  have h3_lo : (0.6228390 : ℝ) ^ 3 < k ^ 3 := pow_lt_pow_left₀ hk_lo (by norm_num) (by decide)
  have h3_hi : k ^ 3 < (0.6228392 : ℝ) ^ 3 := pow_lt_pow_left₀ hk_hi (by linarith) (by decide)
  norm_num at h2_lo h2_hi h3_lo h3_hi
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Closed-form total win probability for `n = 4` and thresholds `(k₁, k₂, k₃, 0)` (Eq. (10)). -/
theorem pwTotalFormula_four (k₁ k₂ k₃ : ℝ) :
    pwTotalFormula 4 (threshOfVec ![k₁, k₂, k₃, 0]) =
      1 / 4 + k₁ / 3 - k₁ ^ 4 / 3 + k₁ * k₂ / 2 - k₁ ^ 3 * k₂ / 6 - k₂ ^ 4 / 3 +
        k₁ * k₂ * k₃ - k₁ ^ 2 * k₂ * k₃ / 2 - k₂ ^ 3 * k₃ / 6 - k₃ ^ 4 / 3 := by
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
  have h1 : threshOfVec ![k₁, k₂, k₃, 0] 1 = k₁ := by
    simpa using threshOfVec_apply_succ ![k₁, k₂, k₃, 0] 0
  have h2 : threshOfVec ![k₁, k₂, k₃, 0] 2 = k₂ := by
    simpa using threshOfVec_apply_succ ![k₁, k₂, k₃, 0] 1
  have h3 : threshOfVec ![k₁, k₂, k₃, 0] 3 = k₃ := by
    simpa using threshOfVec_apply_succ ![k₁, k₂, k₃, 0] 2
  have h4 : threshOfVec ![k₁, k₂, k₃, 0] 4 = 0 := by
    simpa using threshOfVec_apply_succ ![k₁, k₂, k₃, 0] 3
  rw [pwTotalFormula_def, hIcc4]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), pwFormula_def, Nat.reduceLeDiff, and_self,
    ↓reduceIte, Nat.reduceSub, hIcc0, hIcc1, hIcc2, hIcc3, Finset.prod_empty, Finset.sum_empty,
    Finset.prod_singleton, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.prod_pair (by decide : (2 : ℕ) ≠ 3),
    h1, h2, h3, h4]
  norm_num [expF_def]
  ring

/-- The benchmark threshold vector `![0.7575, 0.6921, 0.5876, 0]` belongs to
`thresholdSimplex 4`. -/
theorem optFourBenchVec_mem_thresholdSimplex :
    (![0.7575, 0.6921, 0.5876, 0] : Fin 4 → ℝ) ∈ thresholdSimplex 4 := by
  rw [mem_thresholdSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num, fun _ ↦ by rfl⟩

/-- Certified evaluation for `n = 4`: `pwTotalFormula 4` at `![0.7575, 0.6921, 0.5876, 0]` is
within `1e-4` of `0.6474`. -/
theorem abs_pwTotalFormula_four_bench_sub :
    |pwTotalFormula 4 (threshOfVec ![0.7575, 0.6921, 0.5876, 0]) - 0.6474| < 1e-4 := by
  rw [pwTotalFormula_four]
  norm_num

/-- Strict lower bound `0.6474 < pwTotalFormula 4 (threshOfVec k)` for any `n = 4`
maximizer `k ∈ thresholdSimplex 4`. -/
theorem lt_max_pwTotalFormula_four {k : Fin 4 → ℝ}
    (hmax : ∀ k' ∈ thresholdSimplex 4,
      pwTotalFormula 4 (threshOfVec k') ≤ pwTotalFormula 4 (threshOfVec k)) :
    0.6474 < pwTotalFormula 4 (threshOfVec k) := by
  have hval : (0.6474 : ℝ) < pwTotalFormula 4 (threshOfVec ![0.7575, 0.6921, 0.5876, 0]) := by
    rw [pwTotalFormula_four]; norm_num
  exact lt_of_lt_of_le hval (hmax _ optFourBenchVec_mem_thresholdSimplex)

/-! ### Asymptotic Poisson limit for identical thresholds -/

private lemma pwIdenticalTotal_eq_gmIndiffPoly_add {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    pwIdenticalTotal n k = gmIndiffPoly n k + k ^ n / n := by
  rw [pwIdenticalTotal_def, gmIndiffPoly_eq_sum_sub]
  have hsum :
      (∑ r ∈ Finset.Icc 1 n, pwIdentical n r k) =
        (∑ r ∈ Finset.Icc 1 n, (k ^ (r - 1) - k ^ n) / (n - r + 1 : ℝ)) + k ^ n / n := by
    calc ∑ r ∈ Finset.Icc 1 n, pwIdentical n r k
        = ∑ r ∈ Finset.Icc 1 n,
            ((k ^ (r - 1) - k ^ n) / (n - r + 1 : ℝ) + if r = n then k ^ n / n else 0) :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hmem := Finset.mem_Icc.mp hr
            simp only [pwIdentical_def, hmem, and_self, ↓reduceIte]
            ring
      _ = (∑ r ∈ Finset.Icc 1 n, (k ^ (r - 1) - k ^ n) / (n - r + 1 : ℝ)) +
            ∑ r ∈ Finset.Icc 1 n, (if r = n then k ^ n / n else 0) := Finset.sum_add_distrib
      _ = (∑ r ∈ Finset.Icc 1 n, (k ^ (r - 1) - k ^ n) / (n - r + 1 : ℝ)) + k ^ n / n := by
          congr 1; rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc, hn]
  have hbij :
      (∑ r ∈ Finset.Icc 1 n, (k ^ (r - 1) - k ^ n) / (n - r + 1 : ℝ)) =
        ∑ l ∈ Finset.Icc 1 n, (k ^ (n - l) - k ^ n) / l :=
    Finset.sum_bij (fun r _ ↦ n - r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun a ha b hb hab ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun l hl ↦ ⟨n - l + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hl; omega),
        by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun r hr ↦ by
        have hmem := Finset.mem_Icc.mp hr
        rw [show n - (n - r + 1) = r - 1 by omega,
          show ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - r + 1 by
            rw [Nat.cast_add, Nat.cast_sub hmem.2, Nat.cast_one] ])
  rw [hsum, hbij]

/-- Exact integral representation of `pwIdenticalTotal n k` for `n ≥ 1` and all `k : ℝ`:
`pwIdenticalTotal n k = (∫ t in k..1, (t ^ n - k ^ n) / (t - k)) + k ^ n / n`. -/
theorem pwIdenticalTotal_eq_integral {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    pwIdenticalTotal n k = (∫ t in k..1, (t ^ n - k ^ n) / (t - k)) + k ^ n / n := by
  rw [pwIdenticalTotal_eq_gmIndiffPoly_add hn k, gmIndiffPoly_eq_sum_sub]
  congr 1
  have hsum :
      (∑ l ∈ Finset.Icc 1 n, (k ^ (n - l) - k ^ n) / l) =
        ∫ t in k..1, ∑ l ∈ Finset.Icc 1 n, k ^ (n - l) * t ^ (l - 1) := by
    rw [intervalIntegral.integral_finsetSum
      fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
    have hl_cast : (↑(l - 1) : ℝ) + 1 = l := by exact_mod_cast Nat.sub_add_cancel hl1
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hl1, hl_cast,
      one_pow, mul_div_assoc', mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hln]
  rw [hsum]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ k := compl_mem_ae_iff.mpr (measure_singleton k)
  filter_upwards [hne] with t ht _
  have htk : t - k ≠ 0 := sub_ne_zero.mpr ht
  apply mul_right_cancel₀ htk
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext l; simp
  rw [hIco, Finset.sum_mul, div_mul_cancel₀ _ htk]
  have hshift :
      (∑ l ∈ Finset.Ico 1 (n + 1), k ^ (n - l) * t ^ (l - 1) * (t - k)) =
        ∑ r ∈ Finset.range n, t ^ r * k ^ (n - 1 - r) * (t - k) := by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : 1 + r - 1 = r := by omega
    have h2 : n - (1 + r) = n - 1 - r := by omega
    rw [h1, h2, mul_comm (k ^ (n - 1 - r)) (t ^ r)]
  rw [hshift, ← Finset.sum_mul, geom_sum₂_mul]

private lemma integrable_sub_pow_div_sub {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hμn : μ ≤ n) (hμ : 0 < μ) :
    ∀ x ∈ Ι (0 : ℝ) μ, ‖((1 - x / n) ^ n - (1 - μ / n) ^ n) / (μ - x)‖ ≤ 1 := by
  intro x hx
  rw [Set.uIoc_of_le hμ.le] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have hxμ : x ≤ μ := hx.2
  rcases eq_or_lt_of_le hxμ with rfl | hx_lt
  · simp
  · have hpos : 0 < μ - x := sub_pos.mpr hx_lt
    let φ : ℝ → ℝ := fun t ↦ (1 - t / n) ^ n
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hderiv : ∀ t ∈ Set.Icc x μ,
        HasDerivWithinAt φ (-(1 - t / n) ^ (n - 1)) (Set.Icc x μ) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s / n) (-(1 / n)) t := by
        have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const (n : ℝ))
        have hfun : (fun s : ℝ ↦ 1 - s / n) = (fun _ ↦ (1 : ℝ)) - (fun s ↦ s / (n : ℝ)) := rfl
        have hder : -(1 / (n : ℝ)) = 0 - 1 / (n : ℝ) := by ring
        rw [hfun, hder]
        exact hd
      have hd2 : HasDerivAt φ ((n : ℝ) * (1 - t / n) ^ (n - 1) * (-(1 / n))) t :=
        hd1.pow n
      have hcoef : (n : ℝ) * (1 - t / n) ^ (n - 1) * (-(1 / n)) = -(1 - t / n) ^ (n - 1) := by
        field_simp
      rw [hcoef] at hd2
      exact hd2.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico x μ, ‖-(1 - t / n) ^ (n - 1)‖ ≤ (1 : ℝ) := by
      intro t ht
      have ht0 : 0 ≤ t := hx0.trans ht.1
      have htn : t / n ≤ 1 := (div_le_one hn_pos).mpr (ht.2.le.trans hμn)
      have ht_nonneg : 0 ≤ 1 - t / n := sub_nonneg.mpr htn
      have ht_le1 : 1 - t / n ≤ 1 := sub_le_self 1 (div_nonneg ht0 hn_pos.le)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg ht_nonneg _)]
      exact pow_le_one₀ ht_nonneg ht_le1
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound μ
      (Set.right_mem_Icc.mpr hx_lt.le)
    rw [norm_sub_rev] at hmvt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos]
    simpa [φ, Real.norm_eq_abs] using hmvt

/-- Single-threshold Poisson asymptotic limit (Eq. (3)): as `n → ∞`, the win probability under
the scaled identical threshold `1 - μ / n` converges to `gmSingleKAsymp μ`. -/
theorem tendsto_pwIdenticalTotal_one_sub_div {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦ pwIdenticalTotal n (1 - μ / n)) atTop (𝓝 (gmSingleKAsymp μ)) := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ ((1 - u / n) ^ n - (1 - μ / n) ^ n) / (μ - u)
  let f : ℝ → ℝ := fun u ↦ (Real.exp (-u) - Real.exp (-μ)) / (μ - u)
  have hInt_eq : ∀ᶠ n : ℕ in atTop,
      pwIdenticalTotal n (1 - μ / n) = (∫ u in (0 : ℝ)..μ, F n u) + (1 - μ / n) ^ n / n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pwIdenticalTotal_eq_integral hn]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_div
      (f := fun t ↦ (t ^ n - (1 - μ / n) ^ n) / (t - (1 - μ / n))) hn0 (1 : ℝ)
      (a := (0 : ℝ)) (b := μ)
    rw [zero_div, sub_zero, smul_eq_mul] at hcomp
    have hinv := congrArg (fun x ↦ (n : ℝ)⁻¹ * x) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul, ← smul_eq_mul,
      ← intervalIntegral.integral_smul] at hinv
    rw [← hinv]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    by_cases hu : u = μ
    · subst hu; simp [F]
    · have hmu : μ - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
      have hden : (1 - u / (n : ℝ)) - (1 - μ / (n : ℝ)) = (μ - u) / n := by ring
      dsimp only [F]
      rw [smul_eq_mul, hden]
      field_simp
  have hTendsto_int : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..μ, F n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..μ, f u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hmeas : Measurable (F n) := by
        dsimp only [F]
        exact (((measurable_const.sub (measurable_id.div_const _)).pow_const n).sub
          measurable_const).div (measurable_const.sub measurable_id)
      exact hmeas.aestronglyMeasurable
    · obtain ⟨N, hN⟩ := exists_nat_ge μ
      filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
      have hμn : μ ≤ (n : ℝ) := hN.trans (by exact_mod_cast le_trans (le_max_right 1 N) hn)
      exact Filter.Eventually.of_forall fun u hu ↦ integrable_sub_pow_div_sub hn1 hμn hμ u hu
    · refine Filter.Eventually.of_forall fun u _ ↦ ?_
      by_cases hu : u = μ
      · subst hu; simp [F, f]
      · have h1 : Tendsto (fun n : ℕ ↦ (1 - u / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-u))) := by
          simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-u)
        have h2 : Tendsto (fun n : ℕ ↦ (1 - μ / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-μ))) := by
          simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-μ)
        exact (h1.sub h2).div_const (μ - u)
  have hTendsto_tail : Tendsto (fun n : ℕ ↦ (1 - μ / (n : ℝ)) ^ n / n) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 - μ / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-μ))) := by
      simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-μ)
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using hnum.mul hden
  have hsum := hTendsto_int.add hTendsto_tail
  rw [add_zero, ← gmSingleKAsymp_eq_integral_sub μ] at hsum
  exact hsum.congr' (hInt_eq.mono fun n hn ↦ hn.symm)

end Papers.arxiv_1805_11556
