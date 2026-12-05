module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.Indifference
public import Papers.arxiv_1805_11556.UniformOrder

/-!
# Gilbert–Mosteller Adaptive Stopping Rule and Comparison with Pre-Commitment

Formalization of Gilbert and Mosteller's adaptive (running-record) stopping rule, exact
round-by-round and total win-probability formulas, and comparisons against the pre-commitment
formulation and naive thresholds (`arXiv:1805.11556v2`, `PreCommitment.tex`, Sections 1, 3, 7, 8).

## Main declarations

* **Adaptive (running-record) stopping rule**: `Papers.arxiv_1805_11556.isRunningMax`,
  `Papers.arxiv_1805_11556.gmContinueBefore`, `Papers.arxiv_1805_11556.gmWinAt`,
  `Papers.arxiv_1805_11556.gmStopIdx`, measurability (`measurableSet_gmWinAt`,
  `measurable_gmStopIdx`), disjointness (`disjoint_gmWinAt_of_ne`), and operational equivalence
  (`gmStopIdx_eq_and_eq_sampleMax_iff_gmWinAt`, `apply_gmStopIdx_eq_sampleMax_iff`).
* **Exact Gilbert–Mosteller win probabilities**: `Papers.arxiv_1805_11556.gmProbRound`,
  `Papers.arxiv_1805_11556.gmTotalProb`, `measureReal_gmWinAt_zero`,
  `measureReal_gmWinAt_succ`, `measureReal_gmWinAt`,
  `measureReal_gmStopIdx_win_eq_gmTotalProb`, and `measureReal_gmStopIdx_win_iid`.
* **Small-`n` closed forms (`n = 1..3`)**: `gmTotalProb_one`, `gmTotalProb_two`,
  `gmTotalProb_three`, and `abs_gmTotalProb_three_opt_sub`.
* **Comparison with pre-commitment and naive strategies**:
  `measureReal_winAt_eq_gmWinAt_zero`, `measureReal_winAt_eq_gmWinAt_one`,
  `measureReal_gmWinAt_two_sub_winAt`, `measureReal_gmWinAt_two_sub_winAt_eq`,
  `measureReal_gmWinAt_two_sub_winAt_pos`, `measureReal_gmWinAt_const_eq_winAt`,
  `kNaiveVec_lt_gmDecisionNumbers`, and `kNaiveVec_le_gmDecisionNumbers`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 1 (lines 53–76) & Section 8 (lines 387–400): `isRunningMax`, `gmContinueBefore`,
  `gmWinAt`, `gmStopIdx`, `gmProbRound`, `gmTotalProb`, `measureReal_gmStopIdx_win_eq_gmTotalProb`.
* Section 3 (lines 189–198) & Section 7 (lines 337–367): `measureReal_winAt_eq_gmWinAt_zero`,
  `measureReal_winAt_eq_gmWinAt_one`, `measureReal_gmWinAt_two_sub_winAt`,
  `measureReal_gmWinAt_two_sub_winAt_pos`, `measureReal_gmWinAt_const_eq_winAt`.
* Section 6 (lines 286–292): `kNaiveVec_lt_gmDecisionNumbers`, `kNaiveVec_le_gmDecisionNumbers`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1805_11556

/-! ### Adaptive (running-record) stopping rule -/

/-- Round `r` is a running maximum (candidate/record) of `x` if `x r` strictly exceeds every
earlier draw `x i` (`i < r`). -/
def isRunningMax {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : Prop := ∀ i : Fin n, i < r → x i < x r

theorem isRunningMax_def {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    isRunningMax x r ↔ ∀ i : Fin n, i < r → x i < x r := by rfl

/-- Decidability of `isRunningMax x r` inherited from the linear order on `ℝ`. -/
instance instDecidableIsRunningMax {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    Decidable (isRunningMax x r) :=
  decidable_of_iff (∀ i : Fin n, i < r → x i < x r) (isRunningMax_def x r).symm

@[simp]
theorem isRunningMax_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    isRunningMax x 0 := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- On an injective tuple, any index attaining `sampleMax` is a running maximum. -/
theorem isRunningMax_of_eq_sampleMax {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hinj : Function.Injective x) {r : Fin n} (hr : x r = sampleMax x) : isRunningMax x r :=
  fun i hi ↦ lt_of_le_of_ne (hr ▸ le_sampleMax x i) fun hEq ↦ Fin.ne_of_lt hi (hinj hEq)

/-- Being a running maximum at round `r` is a measurable event. -/
theorem measurableSet_isRunningMax {n : ℕ} (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | isRunningMax x r} := by
  rw [show {x : Fin n → ℝ | isRunningMax x r} =
      ⋂ i : Fin n, ⋂ (_ : i < r), {x : Fin n → ℝ | x i < x r} by ext x; simp [isRunningMax_def]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply r)

/-- Under Gilbert and Mosteller's adaptive stopping rule, the game reaches round `r` if every
earlier running maximum `x i` (`i < r`) falls strictly below its threshold `k i`. -/
def gmContinueBefore {n : ℕ} (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < r → isRunningMax x i → x i < k i

theorem gmContinueBefore_def {n : ℕ} (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    gmContinueBefore k r x ↔ ∀ i : Fin n, (i : ℕ) < r → isRunningMax x i → x i < k i := by rfl

@[simp]
theorem gmContinueBefore_zero {n : ℕ} (k : Fin n → ℝ) (x : Fin n → ℝ) :
    gmContinueBefore k 0 x := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Adaptive continuation up to a later round implies continuation up to an earlier round. -/
theorem gmContinueBefore_mono {n : ℕ} {k : Fin n → ℝ} {r₁ r₂ : ℕ} {x : Fin n → ℝ}
    (hr : r₁ ≤ r₂) (h : gmContinueBefore k r₂ x) : gmContinueBefore k r₁ x :=
  fun i hi ↦ h i (lt_of_lt_of_le hi hr)

theorem gmContinueBefore_succ_iff {n : ℕ} (k : Fin n → ℝ) (r : ℕ) (x : Fin n → ℝ) :
    gmContinueBefore k (r + 1) x ↔ gmContinueBefore k r x ∧
      ∀ hr : r < n, isRunningMax x ⟨r, hr⟩ → x ⟨r, hr⟩ < k ⟨r, hr⟩ := by
  refine ⟨fun h ↦ ⟨gmContinueBefore_mono (Nat.le_succ r) h,
      fun hr ↦ h ⟨r, hr⟩ (Nat.lt_succ_self r)⟩, fun ⟨hprev, hcur⟩ i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
  · exact hprev i hilt
  · have hi' : i = ⟨r, hieq ▸ i.isLt⟩ := Fin.ext hieq; simpa [hi'] using hcur (hieq ▸ i.isLt)

/-- The adaptive continuation event `gmContinueBefore k r` is measurable. -/
theorem measurableSet_gmContinueBefore {n : ℕ} (k : Fin n → ℝ) (r : ℕ) :
    MeasurableSet {x : Fin n → ℝ | gmContinueBefore k r x} := by
  rw [show {x : Fin n → ℝ | gmContinueBefore k r x} = ⋂ i : Fin n, ⋂ (_ : (i : ℕ) < r),
      ({x : Fin n → ℝ | isRunningMax x i}ᶜ ∪ {x : Fin n → ℝ | x i < k i}) by
    ext x; simp only [Set.mem_ofPred_eq, gmContinueBefore_def, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff]; exact forall₂_congr fun _ _ ↦ imp_iff_not_or]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_isRunningMax i).compl.union (measurableSet_lt (measurable_pi_apply i)
      measurable_const)

/-- Winning at round `r` under Gilbert and Mosteller's adaptive rule: the game reaches round `r`,
`x r` meets `k r`, `x r` is a running maximum, and `x r = sampleMax x`. -/
def gmWinAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) : Prop :=
  gmContinueBefore k r x ∧ k r ≤ x r ∧ isRunningMax x r ∧ x r = sampleMax x

theorem gmWinAt_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    gmWinAt k r x ↔ gmContinueBefore k r x ∧ k r ≤ x r ∧ isRunningMax x r ∧ x r = sampleMax x := by
  rfl

/-- The round-`r` adaptive win event `gmWinAt k r` is measurable. -/
theorem measurableSet_gmWinAt {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    MeasurableSet {x : Fin n → ℝ | gmWinAt k r x} := by
  simpa only [gmWinAt_def, Set.ofPred_and] using (measurableSet_gmContinueBefore k r).inter
    ((measurableSet_le measurable_const (measurable_pi_apply r)).inter
      ((measurableSet_isRunningMax r).inter
        (measurableSet_eq_fun (measurable_pi_apply r) measurable_sampleMax)))

/-- Adaptive win events at distinct rounds are mutually exclusive. -/
theorem eq_of_gmWinAt_of_gmWinAt {n : ℕ} [NeZero n] {k : Fin n → ℝ} {x : Fin n → ℝ}
    {r₁ r₂ : Fin n} (h₁ : gmWinAt k r₁ x) (h₂ : gmWinAt k r₂ x) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (not_le_of_gt (h₂.1 r₁ hlt h₁.2.2.1))
  · rfl
  · exact absurd h₂.2.1 (not_le_of_gt (h₁.1 r₂ hgt h₂.2.2.1))

/-- Adaptive win events at distinct rounds are disjoint as sets of samples. -/
theorem disjoint_gmWinAt_of_ne {n : ℕ} [NeZero n] (k : Fin n → ℝ) {r₁ r₂ : Fin n}
    (hne : r₁ ≠ r₂) :
    Disjoint {x : Fin n → ℝ | gmWinAt k r₁ x} {x : Fin n → ℝ | gmWinAt k r₂ x} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_gmWinAt_of_gmWinAt h₁ h₂)

/-- On an injective sample, winning at round `r` under pre-commitment implies winning at round `r`
under Gilbert and Mosteller's adaptive rule. -/
theorem winAt_imp_gmWinAt {n : ℕ} [NeZero n] {k : Fin n → ℝ} {r : Fin n} {x : Fin n → ℝ}
    (hinj : Function.Injective x) (hw : winAt k r x) : gmWinAt k r x := by
  rw [winAt_def, continueBefore_def] at hw
  exact ⟨fun i hi _ ↦ (hw.1 i hi).1, hw.2.1, isRunningMax_of_eq_sampleMax hinj hw.2.2, hw.2.2⟩

/-- The operational adaptive stopping index: the least round `r : Fin n` at which `k r ≤ x r`
and `isRunningMax x r`, defaulting to `⟨n - 1, _⟩` if no such round exists. -/
def gmStopIdx {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) : Fin n :=
  let s := Finset.univ.filter fun r : Fin n ↦ k r ≤ x r ∧ isRunningMax x r
  if hs : s.Nonempty then s.min' hs else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

theorem gmStopIdx_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) :
    gmStopIdx k x = let s := Finset.univ.filter fun r : Fin n ↦ k r ≤ x r ∧ isRunningMax x r
      if hs : s.Nonempty then s.min' hs else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by rfl

theorem gmStopIdx_eq_iff {n : ℕ} [NeZero n] (k : Fin n → ℝ) (x : Fin n → ℝ) (r : Fin n) :
    gmStopIdx k x = r ↔
      gmContinueBefore k r x ∧ ((r : ℕ) + 1 < n → k r ≤ x r ∧ isRunningMax x r) := by
  let s := Finset.univ.filter fun j : Fin n ↦ k j ≤ x j ∧ isRunningMax x j
  have hmem : ∀ j : Fin n, j ∈ s ↔ k j ≤ x j ∧ isRunningMax x j := by simp [s]
  rw [gmStopIdx_def]; change (if hs : s.Nonempty then s.min' hs else _) = r ↔ _
  split_ifs with hs
  · refine ⟨fun heq ↦ ?_, fun ⟨hlt, hr⟩ ↦ le_antisymm ?_ ?_⟩
    · subst heq; refine ⟨fun i hi hrm ↦ ?_, fun _ ↦ (hmem _).mp (s.min'_mem hs)⟩
      by_contra hle; exact not_lt_of_ge (s.min'_le i ((hmem i).mpr ⟨not_lt.mp hle, hrm⟩)) hi
    · by_cases hkr : k r ≤ x r ∧ isRunningMax x r
      · exact s.min'_le r ((hmem r).mpr hkr)
      · have hrl : (r : ℕ) = n - 1 := by by_contra hne; exact hkr (hr (by omega))
        change (s.min' hs : ℕ) ≤ (r : ℕ); have := (s.min' hs).isLt; omega
    · by_contra hlt'; have hmin := (hmem (s.min' hs)).mp (s.min'_mem hs)
      exact not_le_of_gt (hlt (s.min' hs) (not_le.mp hlt') hmin.2) hmin.1
  · have hall : ∀ i : Fin n, isRunningMax x i → x i < k i := fun i hrm ↦ by
      by_contra hle; exact hs ⟨i, (hmem i).mpr ⟨not_lt.mp hle, hrm⟩⟩
    refine ⟨fun heq ↦ ?_, fun ⟨_, hr⟩ ↦ Fin.ext (by
      by_contra hne
      have hrm := hr (by dsimp at hne; omega)
      exact not_le_of_gt (hall r hrm.2) hrm.1)⟩
    subst heq; exact ⟨fun i _ ↦ hall i, fun hlt ↦ absurd hlt (by simp; omega)⟩

/-- The operational adaptive stopping index is measurable in the sample tuple `x`. -/
@[fun_prop]
theorem measurable_gmStopIdx {n : ℕ} [NeZero n] (k : Fin n → ℝ) :
    Measurable (gmStopIdx k) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ ↦ ?_
  rw [show gmStopIdx k ⁻¹' {r} = {x : Fin n → ℝ | gmContinueBefore k r x} ∩
      (⋂ (_ : (r : ℕ) + 1 < n),
        ({x : Fin n → ℝ | k r ≤ x r} ∩ {x : Fin n → ℝ | isRunningMax x r})) by
    ext x; simp [gmStopIdx_eq_iff]]
  exact (measurableSet_gmContinueBefore k r).inter (MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply r)).inter
      (measurableSet_isRunningMax r))

/-- On an injective sample with `k_n = 0` and `0 ≤ x_n`, stopping at round `r` under the adaptive
rule on the sample maximum is equivalent to `gmWinAt k r x`. -/
theorem gmStopIdx_eq_and_eq_sampleMax_iff_gmWinAt {n : ℕ} [NeZero n]
    {k : Fin n → ℝ} {x : Fin n → ℝ} (hinj : Function.Injective x)
    (hk : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0)
    (hx : 0 ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) (r : Fin n) :
    gmStopIdx k x = r ∧ x r = sampleMax x ↔ gmWinAt k r x := by
  refine ⟨fun ⟨hstop, hmax⟩ ↦ ?_, fun ⟨hprev, hkr, hrm, hmax⟩ ↦
    ⟨(gmStopIdx_eq_iff k x r).mpr ⟨hprev, fun _ ↦ ⟨hkr, hrm⟩⟩, hmax⟩⟩
  rw [gmStopIdx_eq_iff] at hstop; refine ⟨hstop.1, ?_, isRunningMax_of_eq_sampleMax hinj hmax, hmax⟩
  by_cases hlt : (r : ℕ) + 1 < n
  · exact (hstop.2 hlt).1
  · have hr_last : r = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := Fin.ext (by simp; omega)
    subst hr_last; linarith

/-- On an injective sample with `k_n = 0` and `0 ≤ x_n`, the adaptively stopped draw equals the
sample maximum if and only if an adaptive win event occurs at some round. -/
theorem apply_gmStopIdx_eq_sampleMax_iff {n : ℕ} [NeZero n]
    {k : Fin n → ℝ} {x : Fin n → ℝ} (hinj : Function.Injective x)
    (hk : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0)
    (hx : 0 ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) :
    x (gmStopIdx k x) = sampleMax x ↔ ∃ r : Fin n, gmWinAt k r x := by
  refine ⟨fun hmax ↦ ⟨gmStopIdx k x, (gmStopIdx_eq_and_eq_sampleMax_iff_gmWinAt
    hinj hk hx _).mp ⟨rfl, hmax⟩⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨hstop, hmax⟩ := (gmStopIdx_eq_and_eq_sampleMax_iff_gmWinAt hinj hk hx r).mpr hr
  rwa [hstop]

/-! ### Exact Gilbert–Mosteller win-probability formulas -/

/-- Exact Gilbert–Mosteller win probability at 0-indexed round `r` in an `n`-draw game with
thresholds `k`, returning `0` when `n ≤ r`. -/
def gmProbRound (n r : ℕ) (k : Fin n → ℝ) : ℝ :=
  if h : r < n then
    if r = 0 then 1 / (n : ℝ) - k ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le r) h⟩ ^ n / n
    else (∑ j : Fin r, k ⟨j.1, lt_trans j.2 h⟩ ^ r) / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) -
      (∑ j : Fin r, k ⟨j.1, lt_trans j.2 h⟩ ^ n) / ((n : ℝ) * ((n : ℝ) - (r : ℝ))) -
      k ⟨r, h⟩ ^ n / n
  else 0

theorem gmProbRound_def (n r : ℕ) (k : Fin n → ℝ) : gmProbRound n r k = if h : r < n then
    if r = 0 then 1 / (n : ℝ) - k ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le r) h⟩ ^ n / n
    else (∑ j : Fin r, k ⟨j.1, lt_trans j.2 h⟩ ^ r) / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) -
      (∑ j : Fin r, k ⟨j.1, lt_trans j.2 h⟩ ^ n) / ((n : ℝ) * ((n : ℝ) - (r : ℝ))) -
      k ⟨r, h⟩ ^ n / n
  else 0 := by rfl

theorem gmProbRound_zero {n : ℕ} (hn : 0 < n) (k : Fin n → ℝ) :
    gmProbRound n 0 k = 1 / (n : ℝ) - k ⟨0, hn⟩ ^ n / n := by simp [gmProbRound_def, hn]

theorem gmProbRound_apply {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (k : Fin n → ℝ) :
    gmProbRound n r k = (∑ j : Fin r, k ⟨j.1, lt_trans j.2 hrn⟩ ^ r) /
        ((r : ℝ) * ((n : ℝ) - (r : ℝ))) - (∑ j : Fin r, k ⟨j.1, lt_trans j.2 hrn⟩ ^ n) /
        ((n : ℝ) * ((n : ℝ) - (r : ℝ))) - k ⟨r, hrn⟩ ^ n / n := by
  simp [gmProbRound_def, hrn, show r ≠ 0 by omega]

theorem gmProbRound_of_le {n r : ℕ} (hnr : n ≤ r) (k : Fin n → ℝ) :
    gmProbRound n r k = 0 := by simp [gmProbRound_def, show ¬ r < n by omega]

/-- Total Gilbert–Mosteller win probability `∑ r : Fin n, gmProbRound n r.1 k`. -/
def gmTotalProb (n : ℕ) (k : Fin n → ℝ) : ℝ := ∑ r : Fin n, gmProbRound n r.1 k

theorem gmTotalProb_def (n : ℕ) (k : Fin n → ℝ) :
    gmTotalProb n k = ∑ r : Fin n, gmProbRound n r.1 k := by rfl

/-- Exact round-0 Gilbert–Mosteller win probability `1 / n - k 0 ^ n / n`. -/
theorem measureReal_gmWinAt_zero {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi n).real {x | gmWinAt k ⟨0, NeZero.pos n⟩ x} = gmProbRound n 0 k := by
  have hset : {x : Fin n → ℝ | gmWinAt k ⟨0, NeZero.pos n⟩ x} =
      {x : Fin n → ℝ | winAt k ⟨0, NeZero.pos n⟩ x} := by ext x; simp [gmWinAt_def, winAt_def]
  have hadd := measureReal_winAt_add_falseNegAt_eq k ⟨0, NeZero.pos n⟩
  have hfn := measureReal_falseNegAt_eq hk_anti hk_mem ⟨0, NeZero.pos n⟩
  have hcont : (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k 0 x} = 1 := by
    rw [show {x : Fin n → ℝ | continueBefore k 0 x} = Set.univ by ext x; simp]; simp [Measure.real]
  rw [hset, gmProbRound_zero (NeZero.pos n)]; simp only [Nat.sub_zero] at hadd
  rw [hcont, hfn] at hadd; linarith

private lemma intervalIntegral_eq_zero_of_ae {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a b → f t = 0) : ∫ t in a..b, f t = 0 :=
  Eq.trans (intervalIntegral.integral_congr_ae h) intervalIntegral.integral_zero

private lemma measureReal_prefixMaxLt {r : ℕ} (hr1 : 1 ≤ r) (j : Fin r)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi r).real
      {u : Fin r → ℝ | (∀ i : Fin r, i ≠ j → u i < u j) ∧ u j < c} = c ^ r / r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let E : Fin (r' + 1) → Set (Fin (r' + 1) → ℝ) :=
    fun i ↦ {u | (∀ m : Fin (r' + 1), m ≠ i → u m < u i) ∧ u i < c}
  have hEm : ∀ i : Fin (r' + 1), MeasurableSet (E i) := fun i ↦ by
    rw [show E i = (⋂ m : Fin (r' + 1), ⋂ (_ : m ≠ i), {u : Fin (r' + 1) → ℝ | u m < u i}) ∩
        {u : Fin (r' + 1) → ℝ | u i < c} by ext u; simp [E]]
    exact (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply m) (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (E i₁) (E i₂) := fun i₁ i₂ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ absurd (h₁.1 i₂ hne.symm) (not_lt_of_gt (h₂.1 i₁ hne))
  have hsymm : ∀ i : Fin (r' + 1),
      (stdUniformPi (r' + 1)).real (E i) = (stdUniformPi (r' + 1)).real (E j) := fun i ↦ by
    let σ : Equiv.Perm (Fin (r' + 1)) := Equiv.swap i j
    have hpre : (fun u : Fin (r' + 1) → ℝ ↦ u ∘ σ) ⁻¹' E i = E j := by
      ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, E, σ,
        Equiv.swap_apply_left]
      refine and_congr ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩ Iff.rfl
      · simpa [σ] using h (σ m) (fun hEq ↦ hm (by simpa [σ] using congrArg σ hEq))
      · simpa [σ] using h (σ m) (fun hEq ↦ hm (by simpa [σ] using congrArg σ hEq))
    rw [← hpre, Measure.real, Measure.real,
      (stdUniformPi_measurePreserving_perm σ).measure_preimage (hEm i).nullMeasurableSet]
  have hcover : (stdUniformPi (r' + 1)).real (⋃ i : Fin (r' + 1), E i) =
      (stdUniformPi (r' + 1)).real {u : Fin (r' + 1) → ℝ | sampleMax u < c} := by
    refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi (r' + 1)] with u hu
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    refine ⟨fun ⟨i, hi, hlt⟩ ↦ (sampleMax_lt_iff u c).mpr fun m ↦ ?_, fun hlt ↦ ?_⟩
    · rcases eq_or_ne m i with rfl | hne
      · exact hlt
      · exact (hi m hne).trans hlt
    · obtain ⟨i, hi⟩ := exists_eq_sampleMax u
      exact ⟨i, fun m hne ↦ lt_of_le_of_ne (by rw [hi]; exact le_sampleMax u m)
        fun hEq ↦ hne (hu hEq), by rw [hi]; exact hlt⟩
  have hsum_eq : ∑ i : Fin (r' + 1), (stdUniformPi (r' + 1)).real (E i) =
      ((r' + 1 : ℕ) : ℝ) * (stdUniformPi (r' + 1)).real (E j) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hsymm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hr_ne : ((r' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r')
  rw [eq_div_iff hr_ne, mul_comm, ← hsum_eq, ← measureReal_iUnion_fintype hdisj hEm, hcover,
    measureReal_sampleMax_lt_stdUniformPi (m := r') hc.1 hc.2]

private lemma measureReal_pi_Iio_all {m : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi m).real (Set.univ.pi fun _ : Fin m ↦ Set.Iio t) = t ^ m := by
  rw [Measure.real, stdUniformPi_def, Measure.pi_pi,
    TauCeti.Probability.uniformMeasure_Iio zero_lt_one ht.2]
  simp [ENNReal.toReal_ofReal ht.1]

private def gmWinBranch {n r : ℕ} (hrn : r < n) (k : Fin n → ℝ) (j : Fin r) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin r, i ≠ j → x ⟨i.1, lt_trans i.2 hrn⟩ < x ⟨j.1, lt_trans j.2 hrn⟩) ∧
    x ⟨j.1, lt_trans j.2 hrn⟩ < min (k ⟨j.1, lt_trans j.2 hrn⟩) (x ⟨r, hrn⟩) ∧
    k ⟨r, hrn⟩ ≤ x ⟨r, hrn⟩ ∧ ∀ l : Fin n, r < (l : ℕ) → x l < x ⟨r, hrn⟩}

private lemma measurableSet_gmWinBranch {n r : ℕ} (hrn : r < n) (k : Fin n → ℝ) (j : Fin r) :
    MeasurableSet (gmWinBranch hrn k j) := by
  have h1 : MeasurableSet {x : Fin n → ℝ | ∀ i : Fin r, i ≠ j →
      x ⟨i.1, lt_trans i.2 hrn⟩ < x ⟨j.1, lt_trans j.2 hrn⟩} := by
    rw [show {x : Fin n → ℝ | ∀ i : Fin r, i ≠ j →
        x ⟨i.1, lt_trans i.2 hrn⟩ < x ⟨j.1, lt_trans j.2 hrn⟩} = ⋂ i : Fin r, ⋂ (_ : i ≠ j),
        {x : Fin n → ℝ | x ⟨i.1, lt_trans i.2 hrn⟩ < x ⟨j.1, lt_trans j.2 hrn⟩} by ext x; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have h4 : MeasurableSet {x : Fin n → ℝ | ∀ l : Fin n, r < (l : ℕ) → x l < x ⟨r, hrn⟩} := by
    rw [show {x : Fin n → ℝ | ∀ l : Fin n, r < (l : ℕ) → x l < x ⟨r, hrn⟩} =
        ⋂ l : Fin n, ⋂ (_ : r < (l : ℕ)), {x : Fin n → ℝ | x l < x ⟨r, hrn⟩} by ext x; simp]
    exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply _)
  simpa only [gmWinBranch, Set.ofPred_and] using h1.inter
    ((measurableSet_lt (measurable_pi_apply ⟨j.1, lt_trans j.2 hrn⟩)
      (measurable_const.min (measurable_pi_apply ⟨r, hrn⟩))).inter
      ((measurableSet_le measurable_const (measurable_pi_apply ⟨r, hrn⟩)).inter h4))

private lemma gmWinAt_iff_exists_gmWinBranch {n r : ℕ} [NeZero n] (hr1 : 1 ≤ r) (hrn : r < n)
    {k : Fin n → ℝ} (hk_anti : Antitone k) {x : Fin n → ℝ} (hinj : Function.Injective x) :
    gmWinAt k ⟨r, hrn⟩ x ↔ ∃ j : Fin r, x ∈ gmWinBranch hrn k j := by
  constructor
  · rintro ⟨hcb, hkr, hrm, hmax⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hr1⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin r)).Nonempty) (fun i : Fin r ↦ x ⟨i.1, lt_trans i.2 hrn⟩)
    refine ⟨j, fun i hij ↦ lt_of_le_of_ne (hj ▸ Finset.le_sup' (fun i : Fin r ↦
        x ⟨i.1, lt_trans i.2 hrn⟩) (Finset.mem_univ i)) fun hEq ↦ hij (Fin.ext (Fin.mk.inj
        (hinj hEq))), lt_min ?_ (hrm ⟨j.1, lt_trans j.2 hrn⟩ j.2), hkr, fun l hl ↦
      lt_of_le_of_ne (hmax ▸ le_sampleMax x l) fun hEq ↦ (by omega : (l : ℕ) ≠ r)
        (congrArg Fin.val (hinj hEq))⟩
    refine hcb ⟨j.1, lt_trans j.2 hrn⟩ j.2 fun m hm ↦ ?_
    have hm_val : (m : ℕ) < j.1 := Fin.lt_def.mp hm
    have hmr : (m : ℕ) < r := lt_trans hm_val j.2
    exact lt_of_le_of_ne (hj ▸ Finset.le_sup' (fun i : Fin r ↦ x ⟨i.1, lt_trans i.2 hrn⟩)
      (Finset.mem_univ ⟨m.1, hmr⟩)) fun hEq ↦ (fun hEq' : (⟨m.1, hmr⟩ : Fin r) = j ↦
        Nat.lt_irrefl (m : ℕ) ((congrArg Fin.val hEq') ▸ hm_val))
        (Fin.ext (congrArg (Fin.val (n := n)) (hinj hEq)))
  · rintro ⟨j, hmax_j, hlt_min, hkr, hgt⟩
    have hle_j : ∀ (i : Fin n) (hi : (i : ℕ) < r), x i ≤ x ⟨j.1, lt_trans j.2 hrn⟩ := fun i hi ↦ by
      by_cases heq : (⟨i.1, hi⟩ : Fin r) = j
      · have hi' : i = ⟨j.1, lt_trans j.2 hrn⟩ := Fin.ext (congrArg (Fin.val (n := r)) heq)
        rw [hi']
      · exact (hmax_j ⟨i.1, hi⟩ heq).le
    refine ⟨fun i hi hrm_i ↦ ?_, hkr, fun i hi ↦
        lt_of_le_of_lt (hle_j i hi) (lt_of_lt_of_le hlt_min (min_le_right _ _)),
      le_antisymm (le_sampleMax x _) ((sampleMax_le_iff x _).mpr fun l ↦ ?_)⟩
    · have hij_le : (i : ℕ) ≤ j.1 := by
        by_contra hlt
        exact absurd (hmax_j ⟨i.1, hi⟩ fun hEq ↦ by
          have : (i : ℕ) = j.1 := congrArg Fin.val hEq; omega)
          (not_lt_of_gt (hrm_i _ (Nat.lt_of_not_ge hlt)))
      exact lt_of_le_of_lt (hle_j i hi)
        (lt_of_lt_of_le (lt_of_lt_of_le hlt_min (min_le_left _ _)) (hk_anti hij_le))
    · rcases lt_trichotomy (l : ℕ) r with hlt | heq | hgt_l
      · exact (lt_of_le_of_lt (hle_j l hlt) (lt_of_lt_of_le hlt_min (min_le_right _ _))).le
      · have hl_eq : l = ⟨r, hrn⟩ := Fin.ext heq; rw [hl_eq]
      · exact (hgt l hgt_l).le

private def ltFinEquiv {m r : ℕ} (hrm : r ≤ m) : Fin r ≃ {i : Fin m // (i : ℕ) < r} where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 hrm⟩, i.2⟩; invFun i := ⟨i.1.1, i.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private def geFinEquiv {m r : ℕ} (hrm : r ≤ m) : Fin (m - r) ≃ {i : Fin m // ¬((i : ℕ) < r)} where
  toFun l := ⟨⟨r + l.1, by have := l.2; omega⟩, by dsimp; omega⟩
  invFun i := ⟨i.1.1 - r, by have := i.1.2; have := i.2; omega⟩
  left_inv l := by ext; dsimp; omega
  right_inv i := by ext; dsimp; have := i.2; omega

private lemma integral_gmWinBranch_piece {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    (∫ t in (0 : ℝ)..1, if b ≤ t then (min a t ^ r / (r : ℝ)) * t ^ (m - r) else 0) =
      a ^ r / ((r : ℝ) * ((m - r + 1 : ℕ) : ℝ)) -
        a ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m - r + 1 : ℕ) : ℝ)) -
        b ^ (m + 1) / ((r : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦ if b ≤ t then (min a t ^ r / (r : ℝ)) * t ^ (m - r) else 0
  have hf_int : ∀ c d : ℝ, IntervalIntegrable f volume c d := fun c d ↦ by
    rw [show f = (Set.Ici b).indicator fun t ↦ (min a t ^ r / (r : ℝ)) * t ^ (m - r) by
      ext t; simp [f, Set.indicator_apply]]
    exact intervalIntegrable_iff.mpr (((by fun_prop : Continuous fun t : ℝ ↦
      (min a t ^ r / (r : ℝ)) * t ^ (m - r)).intervalIntegrable c d).def'.indicator
        measurableSet_Ici)
  have h0b : (∫ t in (0 : ℝ)..b, f t) = 0 := intervalIntegral_eq_zero_of_ae (by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t ht hmem
    rw [Set.uIoc_of_le hb0] at hmem; simp [f, (lt_of_le_of_ne hmem.2 ht).not_ge])
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmr1_ne : ((m - r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hba_int : (∫ t in b..a, f t) = (a ^ (m + 1) - b ^ (m + 1)) /
      ((r : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have h1 : (∫ t in b..a, f t) = ∫ t in b..a, (1 / (r : ℝ)) * t ^ m := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le hba] at ht
      have hpow : t ^ r * t ^ (m - r) = t ^ m := by rw [← pow_add, show r + (m - r) = m by omega]
      simp only [f, ht.1, ↓reduceIte, min_eq_right ht.2]
      rw [div_eq_mul_inv, one_div, mul_comm (t ^ r), mul_assoc, hpow]
    rw [h1, intervalIntegral.integral_const_mul, integral_pow, Nat.cast_add, Nat.cast_one]
    have h1m_ne : (1 : ℝ) + (m : ℝ) ≠ 0 := by positivity
    field_simp
  have ha1_int : (∫ t in a..1, f t) = (a ^ r - a ^ (m + 1)) /
      ((r : ℝ) * ((m - r + 1 : ℕ) : ℝ)) := by
    have h1 : (∫ t in a..1, f t) = ∫ t in a..1, (a ^ r / (r : ℝ)) * t ^ (m - r) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha1] at ht; simp only [f, hba.trans ht.1, ↓reduceIte, min_eq_left ht.1]
    have hpow : a ^ r * a ^ (m - r + 1) = a ^ (m + 1) := by
      rw [← pow_add, show r + (m - r + 1) = m + 1 by omega]
    rw [h1, intervalIntegral.integral_const_mul, integral_pow, one_pow,
      Nat.cast_add, Nat.cast_sub hrm, Nat.cast_one]
    have h1mr_ne : (1 : ℝ) - (r : ℝ) + (m : ℝ) ≠ 0 := by
      have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm; linarith
    field_simp; rw [← hpow]; ring
  have hcast : ((m - r + 1 : ℕ) : ℝ) + (r : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - r + 1 + r = m + 1)
  rw [show ∫ t in (0 : ℝ)..1, f t = (∫ t in b..a, f t) + ∫ t in a..1, f t by
    linarith [h0b, intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a 1),
      intervalIntegral.integral_add_adjacent_intervals (hf_int 0 b) (hf_int b a)],
    hba_int, ha1_int]; field_simp; rw [← hcast]; ring

private lemma measureReal_gmWinBranch {m r : ℕ} (hr1 : 1 ≤ r) (hrn : r < m + 1)
    {k : Fin (m + 1) → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin r) :
    (stdUniformPi (m + 1)).real (gmWinBranch hrn k j) =
      k ⟨j.1, lt_trans j.2 hrn⟩ ^ r / ((r : ℝ) * (((m + 1 : ℕ) : ℝ) - (r : ℝ))) -
        k ⟨j.1, lt_trans j.2 hrn⟩ ^ (m + 1) /
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - (r : ℝ))) -
        k ⟨r, hrn⟩ ^ (m + 1) / ((r : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  classical
  have hrm : r ≤ m := Nat.lt_succ_iff.mp hrn
  let U := TauCeti.Probability.uniformMeasure 0 1
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) ⟨r, hrn⟩
  let p : Fin m → Prop := fun i ↦ (i : ℕ) < r
  let e₂ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  let f₁ := ltFinEquiv hrm; let f₂ := geFinEquiv hrm
  let e₃ := MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₁.symm)
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₂.symm)
  let e := e₁.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (e₂.trans e₃))
  have hmp_symm : MeasurePreserving e.symm
      (U.prod ((stdUniformPi r).prod (stdUniformPi (m - r)))) (stdUniformPi (m + 1)) := by
    have h1 : MeasurePreserving e₁ (stdUniformPi (m + 1)) (U.prod (stdUniformPi m)) := by
      rw [stdUniformPi_def, stdUniformPi_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) ⟨r, hrn⟩
    have h2 : MeasurePreserving e₂ (stdUniformPi m)
        ((Measure.pi fun _ : {i : Fin m // p i} ↦ U).prod
          (Measure.pi fun _ : {i : Fin m // ¬p i} ↦ U)) := by
      rw [stdUniformPi_def]; exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ U) p
    have h3 : MeasurePreserving e₃ ((Measure.pi fun _ : {i : Fin m // p i} ↦ U).prod
        (Measure.pi fun _ : {i : Fin m // ¬p i} ↦ U))
        ((stdUniformPi r).prod (stdUniformPi (m - r))) := by
      rw [stdUniformPi_def, stdUniformPi_def]
      exact (measurePreserving_piCongrLeft (fun _ : Fin r ↦ U) f₁.symm).prod
        (measurePreserving_piCongrLeft (fun _ : Fin (m - r) ↦ U) f₂.symm)
    exact ((MeasurePreserving.id U |>.prod (h3.comp h2)).comp h1).symm e
  let S := gmWinBranch hrn k j
  have hSm : MeasurableSet S := measurableSet_gmWinBranch hrn k j
  have he_r : ∀ t u v, e.symm (t, (u, v)) ⟨r, hrn⟩ = t := fun t u v ↦ by
    change e₁.symm (t, e₂.symm (e₃.symm (u, v))) ⟨r, hrn⟩ = t
    simp [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have he_lt : ∀ t u v (i : Fin r), e.symm (t, (u, v)) ⟨i.1, lt_trans i.2 hrn⟩ = u i :=
    fun t u v i ↦ by
      let idx : Fin m := ⟨i.1, lt_of_lt_of_le i.2 hrm⟩
      rw [show (⟨i.1, lt_trans i.2 hrn⟩ : Fin (m + 1)) = (⟨r, hrn⟩ : Fin (m + 1)).succAbove idx
        from by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, idx, i.2])]; rfl]
      change e₁.symm (t, e₂.symm (e₃.symm (u, v))) ((⟨r, hrn⟩ : Fin (m + 1)).succAbove idx) = u i
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; dsimp [Fin.insertNthEquiv]
      rw [Fin.insertNth_apply_succAbove]
      change e₂.symm ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₁.symm).symm u,
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₂.symm).symm v) idx = u i
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      simp only [p, idx, i.2, ↓reduceDIte]; rfl
  have he_gt : ∀ t u v (q : Fin (m - r)),
      e.symm (t, (u, v)) ⟨r + q.1 + 1, by have := q.2; omega⟩ = v q := fun t u v q ↦ by
    let idx : Fin m := ⟨r + q.1, by have := q.2; omega⟩
    rw [show (⟨r + q.1 + 1, by have := q.2; omega⟩ : Fin (m + 1)) =
        (⟨r, hrn⟩ : Fin (m + 1)).succAbove idx from by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, idx])]; rfl]
    change e₁.symm (t, e₂.symm (e₃.symm (u, v))) ((⟨r, hrn⟩ : Fin (m + 1)).succAbove idx) = v q
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; dsimp [Fin.insertNthEquiv]
    rw [Fin.insertNth_apply_succAbove]; have hnot : ¬p idx := by simp [p, idx]
    change e₂.symm ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₁.symm).symm u,
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f₂.symm).symm v) idx = v q
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; simp only [hnot, ↓reduceDIte]
    change v (f₂.symm ⟨idx, hnot⟩) = v q; congr 1; ext; simp [f₂, geFinEquiv, idx]
  have hmem_e : ∀ t u v, e.symm (t, (u, v)) ∈ S ↔ k ⟨r, hrn⟩ ≤ t ∧
      ((∀ i : Fin r, i ≠ j → u i < u j) ∧ u j < min (k ⟨j.1, lt_trans j.2 hrn⟩) t) ∧
      (∀ q : Fin (m - r), v q < t) := fun t u v ↦ by
    simp only [S, gmWinBranch, Set.mem_ofPred_eq, he_r, he_lt]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, ⟨h1, h2⟩, fun q ↦ ?_⟩,
      fun ⟨h3, ⟨h1, h2⟩, h4⟩ ↦ ⟨h1, h2, h3, fun l hl ↦ ?_⟩⟩
    · simpa [he_gt] using h4 ⟨r + q.1 + 1, by have := q.2; omega⟩ (by dsimp; omega)
    · let q : Fin (m - r) := ⟨l.1 - r - 1, by have := l.2; omega⟩
      rw [show l = ⟨r + q.1 + 1, by have := q.2; omega⟩ from Fin.ext (by dsimp [q]; omega), he_gt]
      exact h4 q
  let φ : (Fin (m + 1) → ℝ) → ℝ := S.indicator fun _ ↦ 1
  have hφ_comp_int : Integrable (fun q ↦ φ (e.symm q))
      (U.prod ((stdUniformPi r).prod (stdUniformPi (m - r)))) :=
    (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).2
      ((integrable_const (1 : ℝ)).indicator hSm)
  have hinner : ∫ t, ∫ w, φ (e.symm (t, w)) ∂((stdUniformPi r).prod (stdUniformPi (m - r))) ∂U =
      ∫ t, (if k ⟨r, hrn⟩ ≤ t then
        (min (k ⟨j.1, lt_trans j.2 hrn⟩) t ^ r / (r : ℝ)) * t ^ (m - r) else 0) ∂U := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    by_cases hkr : k ⟨r, hrn⟩ ≤ t
    · let A : Set (Fin r → ℝ) :=
        {u | (∀ i : Fin r, i ≠ j → u i < u j) ∧ u j < min (k ⟨j.1, lt_trans j.2 hrn⟩) t}
      let B : Set (Fin (m - r) → ℝ) := Set.univ.pi fun _ : Fin (m - r) ↦ Set.Iio t
      have hAm : MeasurableSet A := by
        rw [show A = (⋂ i : Fin r, ⋂ (_ : i ≠ j), {u : Fin r → ℝ | u i < u j}) ∩
            {u : Fin r → ℝ | u j < min (k ⟨j.1, lt_trans j.2 hrn⟩) t} by ext u; simp [A]]
        exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
          (measurableSet_lt (measurable_pi_apply j) measurable_const)
      have hind : (fun w ↦ φ (e.symm (t, w))) = (A ×ˢ B).indicator fun _ ↦ 1 := by
        ext ⟨u, v⟩; simp only [φ, Set.indicator_apply]; refine if_congr ?_ rfl rfl
        rw [hmem_e]; simp [A, B, hkr]
      rw [hind, integral_indicator (hAm.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)),
        setIntegral_one_eq_measureReal, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      change (stdUniformPi r).real A * (stdUniformPi (m - r)).real B = _
      rw [measureReal_prefixMaxLt hr1 j ⟨le_min (hk_mem _).1 ht_icc.1,
        (min_le_right _ _).trans ht_icc.2⟩, measureReal_pi_Iio_all ht_icc]
      simp only [hkr, ↓reduceIte]
    · have hind : (fun w ↦ φ (e.symm (t, w))) = 0 := by ext ⟨u, v⟩; simp [φ, hmem_e, hkr]
      rw [hind, Pi.zero_def, integral_zero]; simp only [hkr, ↓reduceIte]
  rw [show (stdUniformPi (m + 1)).real S = ∫ x, φ x ∂stdUniformPi (m + 1) by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hSm],
    ← hmp_symm.integral_comp' φ, integral_prod _ hφ_comp_int, hinner,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [integral_gmWinBranch_piece hr1 hrm (hk_mem ⟨r, hrn⟩).1 (hk_anti (Fin.le_of_lt j.2))
    (hk_mem ⟨j.1, lt_trans j.2 hrn⟩).2, show ((m - r + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (r : ℝ)
      by rw [show m - r + 1 = m + 1 - r by omega, Nat.cast_sub hrn.le]]

/-- Exact Gilbert–Mosteller win probability at 0-indexed round `r ≥ 1`. -/
theorem measureReal_gmWinAt_succ {n r : ℕ} [NeZero n] (hr1 : 1 ≤ r) (hrn : r < n)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi n).real {x | gmWinAt k ⟨r, hrn⟩ x} = gmProbRound n r k := by
  have hcover : (stdUniformPi n).real {x | gmWinAt k ⟨r, hrn⟩ x} =
      (stdUniformPi n).real (⋃ j : Fin r, gmWinBranch hrn k j) := by
    refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi n] with x hx
    simp only [Set.mem_iUnion]
    exact gmWinAt_iff_exists_gmWinBranch hr1 hrn hk_anti hx
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (gmWinBranch hrn k j₁) (gmWinBranch hrn k j₂) :=
    fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      absurd (hx₁.1 j₂ hne.symm) (not_lt_of_gt (hx₂.1 j₁ hne))
  rw [hcover, measureReal_iUnion_fintype hdisj (fun j ↦ measurableSet_gmWinBranch hrn k j)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp_rw [measureReal_gmWinBranch hr1 hrn hk_anti hk_mem]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  rw [gmProbRound_apply hr1 hrn]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmr_ne : ((m + 1 : ℕ) : ℝ) - (r : ℝ) ≠ 0 := by
    have : (r : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hrn; linarith
  field_simp

/-- Exact Gilbert–Mosteller win probability at any round `r : Fin n`. -/
theorem measureReal_gmWinAt {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | gmWinAt k r x} = gmProbRound n r.1 k := by
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · rw [show r = ⟨0, NeZero.pos n⟩ from Fin.ext hr0]; exact measureReal_gmWinAt_zero hk_anti hk_mem
  · exact measureReal_gmWinAt_succ hrpos r.isLt hk_anti hk_mem

/-- Total win probability of the operational adaptive stopping rule `gmStopIdx k` under
`stdUniformPi n`. -/
theorem measureReal_gmStopIdx_win_eq_gmTotalProb {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (hk_last : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0) :
    (stdUniformPi n).real {x | x (gmStopIdx k x) = sampleMax x} = gmTotalProb n k := by
  have hcover : (stdUniformPi n).real {x | x (gmStopIdx k x) = sampleMax x} =
      (stdUniformPi n).real (⋃ r : Fin n, {x | gmWinAt k r x}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_injective_stdUniformPi n, ae_mem_Ioc_stdUniformPi n] with x hinj hx_ioc
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact apply_gmStopIdx_eq_sampleMax_iff hinj hk_last
      (hx_ioc ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩).1.le
  rw [hcover, measureReal_iUnion_fintype (fun _ _ hne ↦ disjoint_gmWinAt_of_ne k hne)
    (fun r ↦ measurableSet_gmWinAt k r), gmTotalProb_def]
  exact Finset.sum_congr rfl fun r _ ↦ measureReal_gmWinAt hk_anti hk_mem r

/-- Transfer of `measureReal_gmStopIdx_win_eq_gmTotalProb` to any `n` i.i.d. `Uniform(0, 1)` random
variables `a : Fin n → Ω → ℝ` on `(Ω, P)`. -/
theorem measureReal_gmStopIdx_win_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (hk_last : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0) :
    P.real {ω | a (gmStopIdx k (fun i ↦ a i ω)) ω = sampleMax (fun i ↦ a i ω)} =
      gmTotalProb n k := by
  let X : Ω → Fin n → ℝ := fun ω i ↦ a i ω
  let E : Set (Fin n → ℝ) := {x | x (gmStopIdx k x) = sampleMax x}
  have hEm : MeasurableSet E := by
    rw [show E = ⋃ r : Fin n, ({x | gmStopIdx k x = r} ∩ {x | x r = sampleMax x}) by
      ext x; simp [E]]
    exact MeasurableSet.iUnion fun r ↦ ((measurable_gmStopIdx k) (MeasurableSet.singleton r)).inter
      (measurableSet_eq_fun (measurable_pi_apply r) measurable_sampleMax)
  have hlaw := hasLaw_eval_stdUniformPi ha_indep ha_law
  have hpre : X ⁻¹' E = {ω | a (gmStopIdx k (fun i ↦ a i ω)) ω = sampleMax (fun i ↦ a i ω)} := rfl
  rw [← hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hEm, hlaw.map_eq]
  exact measureReal_gmStopIdx_win_eq_gmTotalProb hk_anti hk_mem hk_last

/-! ### Small-`n` closed forms (`n = 1, 2, 3`) -/

/-- Exact total Gilbert–Mosteller win probability for `n = 1` at `gmDecisionNumbers 1`. -/
theorem gmTotalProb_one : gmTotalProb 1 (gmDecisionNumbers 1) = 1 := by
  rw [gmTotalProb_def, Fin.sum_univ_one]; simp only [Fin.val_zero]
  rw [gmProbRound_zero one_pos]; simp [gmDecisionNumbers_apply, gmIndiffNumber_one]

/-- Exact total Gilbert–Mosteller win probability for `n = 2` at `gmDecisionNumbers 2`. -/
theorem gmTotalProb_two : gmTotalProb 2 (gmDecisionNumbers 2) = 3 / 4 := by
  rw [gmTotalProb_def, Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  rw [gmProbRound_zero (by decide), gmProbRound_apply (by decide) (by decide)]
  simp [gmDecisionNumbers_apply, gmIndiffNumber_one, gmIndiffNumber_two]; norm_num

/-- Exact closed-form Gilbert–Mosteller win probability for `n = 3` with thresholds
`![k₁, k₂, 0]`. -/
theorem gmTotalProb_three (k₁ k₂ : ℝ) :
    gmTotalProb 3 ![k₁, k₂, 0] =
      1 / 3 + k₁ / 2 + k₁ ^ 2 / 2 - 5 / 6 * k₁ ^ 3 + k₂ ^ 2 / 2 - 2 / 3 * k₂ ^ 3 := by
  rw [gmTotalProb_def, Fin.sum_univ_three]
  change gmProbRound 3 0 ![k₁, k₂, 0] + gmProbRound 3 1 ![k₁, k₂, 0] +
    gmProbRound 3 2 ![k₁, k₂, 0] = _
  rw [gmProbRound_zero (by decide), gmProbRound_apply (by decide) (by decide),
    gmProbRound_apply (by decide) (by decide), Fin.sum_univ_one, Fin.sum_univ_two]
  have h0 : (![k₁, k₂, 0] : Fin 3 → ℝ) ⟨0, by decide⟩ = k₁ := rfl
  have h1 : (![k₁, k₂, 0] : Fin 3 → ℝ) ⟨1, by decide⟩ = k₂ := rfl
  have h2 : (![k₁, k₂, 0] : Fin 3 → ℝ) ⟨2, by decide⟩ = 0 := rfl
  simp only [Fin.val_zero, Fin.val_one, h0, h1, h2]; norm_num; ring

/-- Certified numerical enclosure for the optimal adaptive win probability at `n = 3`:
`|gmTotalProb 3 (gmDecisionNumbers 3) - 0.684293| < 1e-5`. -/
theorem abs_gmTotalProb_three_opt_sub :
    |gmTotalProb 3 (gmDecisionNumbers 3) - 0.684293| < 1e-5 := by
  have hk_vec : gmDecisionNumbers 3 = ![gmIndiffNumber 3, 1 / 2, 0] := by
    ext i; fin_cases i <;> simp [gmDecisionNumbers_apply, gmIndiffNumber_two, gmIndiffNumber_one]
  rw [hk_vec, gmTotalProb_three]
  obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp abs_gmIndiffNumber_three_sub
  set k₁ := gmIndiffNumber 3
  have hpoly_lo : 0.684292 < 1 / 3 + k₁ / 2 + k₁ ^ 2 / 2 - 5 / 6 * k₁ ^ 3 +
      (1 / 2 : ℝ) ^ 2 / 2 - 2 / 3 * (1 / 2 : ℝ) ^ 3 := by nlinarith [sq_nonneg (k₁ - 0.6898978)]
  have hpoly_hi : 1 / 3 + k₁ / 2 + k₁ ^ 2 / 2 - 5 / 6 * k₁ ^ 3 +
      (1 / 2 : ℝ) ^ 2 / 2 - 2 / 3 * (1 / 2 : ℝ) ^ 3 < 0.684294 := by
    nlinarith [sq_nonneg (0.6898981 - k₁)]
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-! ### Comparison between Adaptive GM, Pre-Commitment, and Naive Strategies -/

/-- Round 1 (`r = 0`) win probabilities coincide between pre-commitment and adaptive GM. -/
theorem measureReal_winAt_eq_gmWinAt_zero {n : ℕ} [NeZero n] (k : Fin n → ℝ) :
    (stdUniformPi n).real {x | winAt k ⟨0, NeZero.pos n⟩ x} =
      (stdUniformPi n).real {x | gmWinAt k ⟨0, NeZero.pos n⟩ x} := by
  rw [show {x : Fin n → ℝ | winAt k ⟨0, NeZero.pos n⟩ x} =
    {x : Fin n → ℝ | gmWinAt k ⟨0, NeZero.pos n⟩ x} by ext x; simp [winAt_def, gmWinAt_def]]

/-- Round 2 (`r = 1`) win probabilities coincide between pre-commitment and adaptive GM. -/
theorem measureReal_winAt_eq_gmWinAt_one {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n → ℝ) :
    (stdUniformPi n).real {x | winAt k ⟨1, hn⟩ x} =
      (stdUniformPi n).real {x | gmWinAt k ⟨1, hn⟩ x} := by
  refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi n] with x hinj
  refine ⟨winAt_imp_gmWinAt hinj, ?_⟩
  rintro ⟨hcb, hkr, -, hmax⟩; rw [winAt_def, continueBefore_def]; refine ⟨fun i hi ↦ ?_, hkr, hmax⟩
  have hi0 : i = 0 := Fin.ext (by have hlt := Fin.lt_def.mp hi; dsimp at hlt ⊢; omega)
  subst hi0; refine ⟨hcb 0 (by simp) (isRunningMax_zero x), fun hEq ↦ ?_⟩
  have h01 : (0 : ℕ) = 1 := by simpa using congrArg Fin.val (hinj (hEq.trans hmax.symm))
  omega

/-- Set-level difference between adaptive GM and pre-commitment at round 3 (`r = 2`) for `n = 3`. -/
theorem measureReal_gmWinAt_two_sub_winAt {k : Fin 3 → ℝ} (hk_anti : Antitone k) :
    (stdUniformPi 3).real {x | gmWinAt k 2 x} - (stdUniformPi 3).real {x | winAt k 2 x} =
      (stdUniformPi 3).real {x : Fin 3 → ℝ | k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2} := by
  let A : Set (Fin 3 → ℝ) := {x | gmWinAt k 2 x}
  let B : Set (Fin 3 → ℝ) := {x | winAt k 2 x}
  let D : Set (Fin 3 → ℝ) := {x | k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2}
  have hAB : (stdUniformPi 3).real (A ∩ B) = (stdUniformPi 3).real B := by
    refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi 3] with x hinj
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨winAt_imp_gmWinAt hinj h, h⟩⟩
  have hAB_diff : (stdUniformPi 3).real (A \ B) = (stdUniformPi 3).real D := by
    refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi 3] with x hinj
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hcb, hkr, -, hmax⟩, hnwin⟩
      have hx0 : x 0 < k 0 := hcb 0 (by decide) (isRunningMax_zero x)
      have hx1 : k 1 ≤ x 1 := by
        by_contra hlt; push Not at hlt
        refine hnwin ((winAt_def k 2 x).mpr
          ⟨(continueBefore_def k 2 x).mpr fun i hi ↦ ?_, hkr, hmax⟩)
        fin_cases i
        · exact ⟨hx0, fun hEq ↦ by
            have : (0 : Fin 3) = 2 := hinj (hEq.trans hmax.symm); simp at this⟩
        · exact ⟨hlt, fun hEq ↦ by
            have : (1 : Fin 3) = 2 := hinj (hEq.trans hmax.symm); simp at this⟩
        · exact absurd hi (by decide)
      have hx10 : x 1 < x 0 := by
        by_contra hle; push Not at hle
        have hx01 : x 0 < x 1 := lt_of_le_of_ne hle fun hEq ↦ by
          have : (0 : Fin 3) = 1 := hinj hEq; simp at this
        exact absurd (hcb 1 (by decide) fun i hi ↦ by
          have hi0 : i = 0 := Fin.ext (by have := Fin.lt_def.mp hi; dsimp at this; omega)
          subst hi0; exact hx01) (not_lt_of_ge hx1)
      exact ⟨hx1, hx10, hx0, lt_of_le_of_ne (hmax ▸ le_sampleMax x 0) fun hEq ↦ by
        have : (0 : Fin 3) = 2 := hinj hEq; simp at this⟩
    · rintro ⟨hx1, hx10, hx0, hx02⟩
      refine ⟨⟨fun i hi hrm ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩, fun hwin ↦ ?_⟩
      · fin_cases i <;> [exact hx0; exact absurd (hrm 0 (by decide)) (not_lt_of_gt hx10);
          exact absurd hi (by decide)]
      · exact (hk_anti (by decide : (1 : Fin 3) ≤ 2)).trans (hx1.trans (hx10.trans hx02).le)
      · fin_cases i <;> [exact hx02; exact hx10.trans hx02; exact absurd hi (by decide)]
      · refine le_antisymm (le_sampleMax x _) ((sampleMax_le_iff x _).mpr fun l ↦ ?_)
        fin_cases l <;> [exact hx02.le; exact (hx10.trans hx02).le; exact le_rfl]
      · exact absurd (((continueBefore_def k 2 x).mp ((winAt_def k 2 x).mp hwin).1) 1 (by decide)).1
          (not_lt_of_ge hx1)
  have hsub := measureReal_sdiff_add_inter (measurableSet_winAt k 2) (μ := stdUniformPi 3) (s := A)
    (measure_ne_top (stdUniformPi 3) A)
  linarith [hAB, hAB_diff]

private lemma uniformMeasure_real_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ico a b) = b - a := by
  have hvol : volume (Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) := by
    refine le_antisymm ?_ ?_
    · calc volume (Set.Ico a b ∩ Set.Ioc 0 1) ≤ volume (Set.Icc a b) :=
          measure_mono fun y hy ↦ ⟨hy.1.1, hy.1.2.le⟩
        _ = ENNReal.ofReal (b - a) := Real.volume_Icc
    · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := Real.volume_Ioo.symm
        _ ≤ volume (Set.Ico a b ∩ Set.Ioc 0 1) := measure_mono fun y hy ↦
          ⟨⟨hy.1.le, hy.2⟩, ha0.trans_lt hy.1, hy.2.le.trans hb1⟩
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma uniformMeasure_real_Ioi {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioi t) = 1 - t := by
  have huniv : (TauCeti.Probability.uniformMeasure 0 1).real Set.univ = 1 := by simp [Measure.real]
  rw [show Set.Ioi t = (Set.Iic t)ᶜ by ext y; simp, measureReal_compl measurableSet_Iic, huniv,
    ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  by_cases ht1 : 1 ≤ t
  · have hteq : t = 1 := le_antisymm ht.2 ht1; subst hteq; simp [ht.1.not_ge]
  · simp [ht.1.not_ge, ht1]

/-- Exact polynomial value of the round-3 discrepancy between adaptive GM and pre-commitment for
`n = 3`. -/
theorem measureReal_gmWinAt_two_sub_winAt_eq {k : Fin 3 → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi 3).real {x | gmWinAt k 2 x} - (stdUniformPi 3).real {x | winAt k 2 x} =
      k 0 ^ 2 / 2 - k 0 ^ 3 / 3 + k 1 ^ 2 / 2 - k 1 ^ 3 / 6 - k 0 * k 1 + k 0 ^ 2 * k 1 / 2 := by
  rw [measureReal_gmWinAt_two_sub_winAt hk_anti]
  let D : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2}
  have hDm : MeasurableSet D := (measurableSet_le measurable_const (measurable_pi_apply 1)).inter
    ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 2))))
  let U := TauCeti.Probability.uniformMeasure 0 1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  let E_all := e.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e₂)
  have hmp_all_symm : MeasurePreserving E_all.symm (U.prod (U.prod U)) (stdUniformPi 3) := by
    have h1 : MeasurePreserving e (stdUniformPi 3) (U.prod (stdUniformPi 2)) := by
      rw [stdUniformPi_def, stdUniformPi_def]; exact measurePreserving_piFinSuccAbove _ 0
    have h2 : MeasurePreserving e₂ (stdUniformPi 2) (U.prod U) := by
      rw [stdUniformPi_def]; exact measurePreserving_piFinTwo _
    exact (((MeasurePreserving.id U).prod h2).comp h1).symm E_all
  let φ : (Fin 3 → ℝ) → ℝ := D.indicator fun _ ↦ 1
  have hφ_comp : Integrable (fun q ↦ φ (E_all.symm q)) (U.prod (U.prod U)) :=
    (hmp_all_symm.integrable_comp_emb E_all.symm.measurableEmbedding).2
      ((integrable_const (1 : ℝ)).indicator hDm)
  have he0 : ∀ t x₁ x₂, E_all.symm (t, (x₁, x₂)) 0 = t := fun t x₁ x₂ ↦ by
    change e.symm (t, e₂.symm (x₁, x₂)) 0 = t; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have he1 : ∀ t x₁ x₂, E_all.symm (t, (x₁, x₂)) 1 = x₁ := fun t x₁ x₂ ↦ by
    change e.symm (t, e₂.symm (x₁, x₂)) ((0 : Fin 3).succAbove 0) = x₁
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; dsimp [Fin.insertNthEquiv]
    change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) 0 t (e₂.symm (x₁, x₂))
      ((0 : Fin 3).succAbove 0) = x₁; rw [Fin.insertNth_apply_succAbove]; rfl
  have he2 : ∀ t x₁ x₂, E_all.symm (t, (x₁, x₂)) 2 = x₂ := fun t x₁ x₂ ↦ by
    change e.symm (t, e₂.symm (x₁, x₂)) ((0 : Fin 3).succAbove 1) = x₂
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; dsimp [Fin.insertNthEquiv]
    change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) 0 t (e₂.symm (x₁, x₂))
      ((0 : Fin 3).succAbove 1) = x₂; rw [Fin.insertNth_apply_succAbove]; rfl
  have hinner : ∫ t, ∫ w, φ (E_all.symm (t, w)) ∂(U.prod U) ∂U =
      ∫ t, (if k 1 ≤ t ∧ t < k 0 then (t - k 1) * (1 - t) else 0) ∂U := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with t ht
    by_cases hcond : k 1 ≤ t ∧ t < k 0
    · have hind : (fun w ↦ φ (E_all.symm (t, w))) =
          (Set.Ico (k 1) t ×ˢ Set.Ioi t).indicator fun _ ↦ 1 := by
        ext ⟨x₁, x₂⟩; simp only [φ, Set.indicator_apply]; refine if_congr ?_ rfl rfl
        simp [D, he0, he1, he2, hcond.2, and_assoc]
      rw [hind, integral_indicator (measurableSet_Ico.prod measurableSet_Ioi),
        setIntegral_one_eq_measureReal, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      change U.real (Set.Ico (k 1) t) * U.real (Set.Ioi t) = _
      rw [uniformMeasure_real_Ico (hk_mem 1).1 hcond.1 ht.2, uniformMeasure_real_Ioi ht]
      simp [hcond]
    · have hind : (fun w ↦ φ (E_all.symm (t, w))) = 0 := by
        ext ⟨x₁, x₂⟩; simp only [φ, Set.indicator_apply, D, Set.mem_ofPred_eq, he0, he1, he2,
          Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨hx1, hx10, hx0, -⟩; exact hcond ⟨hx1.trans hx10.le, hx0⟩
      rw [hind, Pi.zero_def, integral_zero]; simp only [hcond, ↓reduceIte]
  rw [show (stdUniformPi 3).real D = ∫ x, φ x ∂stdUniformPi 3 by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hDm],
    ← hmp_all_symm.integral_comp' φ, integral_prod _ hφ_comp, hinner,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  let g : ℝ → ℝ := fun t ↦ if k 1 ≤ t ∧ t < k 0 then (t - k 1) * (1 - t) else 0
  have hg_int : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦ by
    rw [show g = (Set.Ico (k 1) (k 0)).indicator fun t ↦ (t - k 1) * (1 - t) by
      ext t; simp [g, Set.indicator_apply]]
    exact intervalIntegrable_iff.mpr (((by fun_prop : Continuous fun t : ℝ ↦
      (t - k 1) * (1 - t)).intervalIntegrable c d).def'.indicator measurableSet_Ico)
  have h0_k1 : (∫ t in (0 : ℝ)..k 1, g t) = 0 := intervalIntegral_eq_zero_of_ae (by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (k 1))] with t ht hmem
    rw [Set.uIoc_of_le (hk_mem 1).1] at hmem; simp [g, (lt_of_le_of_ne hmem.2 ht).not_ge])
  have hk0_1 : (∫ t in k 0..1, g t) = 0 := intervalIntegral_eq_zero_of_ae (by
    filter_upwards with t hmem; rw [Set.uIoc_of_le (hk_mem 0).2] at hmem; simp [g, hmem.1.not_gt])
  have hk1_k0 : (∫ t in k 1..k 0, g t) =
      k 0 ^ 2 / 2 - k 0 ^ 3 / 3 + k 1 ^ 2 / 2 - k 1 ^ 3 / 6 - k 0 * k 1 + k 0 ^ 2 * k 1 / 2 := by
    have h1 : (∫ t in k 1..k 0, g t) = ∫ t in k 1..k 0, ((1 + k 1) * t - t ^ 2 - k 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (k 0))] with t ht hmem
      rw [Set.uIoc_of_le (hk_anti (by decide : (0 : Fin 3) ≤ 1))] at hmem
      simp only [g, hmem.1.le, lt_of_le_of_ne hmem.2 ht, and_self, ↓reduceIte]; ring
    rw [h1, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [integral_id, integral_pow, smul_eq_mul]; ring
    all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
  linarith [h0_k1, hk0_1, hk1_k0,
    intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (k 0)) (hg_int (k 0) 1),
    intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (k 1)) (hg_int (k 1) (k 0))]

/-- Whenever `k 1 < k 0` (for antitone `k` in `[0, 1]`), adaptive GM strictly outperforms
pre-commitment in round 3 for `n = 3`. -/
theorem measureReal_gmWinAt_two_sub_winAt_pos {k : Fin 3 → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (hk01 : k 1 < k 0) :
    0 < (stdUniformPi 3).real {x | gmWinAt k 2 x} - (stdUniformPi 3).real {x | winAt k 2 x} := by
  rw [measureReal_gmWinAt_two_sub_winAt_eq hk_anti hk_mem,
    show k 0 ^ 2 / 2 - k 0 ^ 3 / 3 + k 1 ^ 2 / 2 - k 1 ^ 3 / 6 - k 0 * k 1 +
      k 0 ^ 2 * k 1 / 2 = (k 0 - k 1) ^ 2 * (3 - 2 * k 0 - k 1) / 6 by ring]
  exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hk01)) (by linarith [(hk_mem 0).2]))
    (by norm_num : (0 : ℝ) < 6)

/-- For constant thresholds `{c, ..., c, 0}`, Gilbert and Mosteller's adaptive win probability
equals the pre-commitment win probability in every round `r : Fin n`. -/
theorem measureReal_gmWinAt_const_eq_winAt {n : ℕ} [NeZero n] (c : ℝ) (r : Fin n) :
    (stdUniformPi n).real
        {x | gmWinAt (fun i : Fin n ↦ if (i : ℕ) + 1 = n then 0 else c) r x} =
      (stdUniformPi n).real
        {x | winAt (fun i : Fin n ↦ if (i : ℕ) + 1 = n then 0 else c) r x} := by
  let k : Fin n → ℝ := fun i ↦ if (i : ℕ) + 1 = n then 0 else c
  refine measureReal_congr ?_; filter_upwards [ae_injective_stdUniformPi n] with x hinj
  refine ⟨?_, winAt_imp_gmWinAt hinj⟩
  rintro ⟨hcb, hkr, -, hmax⟩; rw [winAt_def, continueBefore_def]
  refine ⟨fun i hi ↦ ⟨?_, fun hEq ↦ (Fin.ne_of_lt hi) (hinj (hEq.trans hmax.symm))⟩, hkr, hmax⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' (⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi⟩⟩ : (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < r).Nonempty) x
  have hj_lt : (j : ℕ) < r := (Finset.mem_filter.mp hj_mem).2
  have hrm_j : isRunningMax x j := fun m hm ↦ lt_of_le_of_ne (hj_eq ▸ Finset.le_sup' x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Nat.lt_trans (Fin.lt_def.mp hm) hj_lt⟩))
    fun hEq ↦ (Fin.ne_of_lt hm) (hinj hEq)
  have hkj_eq : k j = k i := by
    have hi_ne : (i : ℕ) + 1 ≠ n := by have := r.isLt; have := hi; omega
    have hj_ne : (j : ℕ) + 1 ≠ n := by have := r.isLt; omega
    simp [k, hi_ne, hj_ne]
  change x i < k i; exact lt_of_le_of_lt (hj_eq ▸ Finset.le_sup' x (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, hi⟩)) (hkj_eq ▸ hcb j hj_lt hrm_j)

private lemma one_sub_inv_lt_gmIndiffNumber {m : ℕ} (hm : 3 ≤ m) :
    1 - 1 / (m : ℝ) < gmIndiffNumber m := by
  let a : ℝ := 1 - 1 / (m : ℝ)
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have ha_pos : 0 < a := by
    have : 1 / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr hm_gt; linarith
  have ha_inv : a⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'; simp only [a]; field_simp; ring
  refine lt_gmIndiffNumber_of_gmIndiffDiff_pos (by omega : 2 ≤ m) ha_pos ?_
  rw [gmIndiffDiff_pos_iff_scaledDiff ha_pos, gmIndiffScaledDiff_def, sub_pos]
  have hx_nonneg : 0 ≤ 1 / ((m : ℝ) - 1) := div_nonneg zero_le_one hm1_pos.le
  have hterm_ge : ∀ l ∈ Finset.Icc 1 (m - 1), 1 / ((m : ℝ) - 1) ≤ (a⁻¹ ^ l - 1) / (l : ℝ) :=
    fun l hl ↦ by
      rw [ha_inv, le_div_iff₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hl).1)]
      linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / ((m : ℝ) - 1)) l]
  have hterm_2_gt : 1 / ((m : ℝ) - 1) < (a⁻¹ ^ 2 - 1) / ((2 : ℕ) : ℝ) := by
    rw [ha_inv]; have hsq : 0 < ((m : ℝ) - 1)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hm1_pos)
    have hid : (1 + ((m : ℝ) - 1)⁻¹) ^ 2 - 1 = 2 * ((m : ℝ) - 1)⁻¹ + ((m : ℝ) - 1)⁻¹ ^ 2 := by
      ring
    norm_num; nlinarith [hid, hsq]
  have hsum_gt := Finset.sum_lt_sum hterm_ge ⟨2, Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
    hterm_2_gt⟩
  have hconst_sum : ∑ _l ∈ Finset.Icc 1 (m - 1), 1 / ((m : ℝ) - 1) = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'; field_simp
  linarith

/-- For any `n` and any round `i : Fin n` with at least 3 rounds remaining (`i + 2 < n`), the
naive decision number is strictly smaller than the Gilbert–Mosteller decision number. -/
theorem kNaiveVec_lt_gmDecisionNumbers {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 2 < n) :
    kNaiveVec n i < gmDecisionNumbers n i := by
  rw [kNaiveVec_apply, kNaive_def, gmDecisionNumbers_apply]
  have hcond : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [show ((n - ((i : ℕ) + 1) + 1 : ℕ) : ℝ) = ((n - (i : ℕ) : ℕ) : ℝ) by congr 1; omega]
  exact one_sub_inv_lt_gmIndiffNumber (by omega : 3 ≤ n - (i : ℕ))

/-- For all `n` and all rounds `i : Fin n`, the naive decision number is at most the
Gilbert–Mosteller decision number. -/
theorem kNaiveVec_le_gmDecisionNumbers (n : ℕ) (i : Fin n) :
    kNaiveVec n i ≤ gmDecisionNumbers n i := by
  have hcond : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
  rcases lt_trichotomy ((i : ℕ) + 2) n with hlt | heq | hgt
  · exact (kNaiveVec_lt_gmDecisionNumbers hlt).le
  · rw [kNaiveVec_apply, kNaive_def, gmDecisionNumbers_apply]
    simp only [hcond, and_self, ↓reduceIte, show n - ((i : ℕ) + 1) + 1 = 2 by omega,
      show n - (i : ℕ) = 2 by omega, gmIndiffNumber_two]; norm_num
  · have hlast : (i : ℕ) + 1 = n := by have := i.isLt; omega
    rw [kNaiveVec_apply, kNaive_def, gmDecisionNumbers_apply]
    simp only [hcond, and_self, ↓reduceIte, show n - ((i : ℕ) + 1) + 1 = 1 by omega,
      show n - (i : ℕ) = 1 by omega, gmIndiffNumber_one]; norm_num

/-- Comparison at `n = 3, i = 0`: `kNaiveVec 3 0 < gmDecisionNumbers 3 0`
(`2 / 3 < (1 + √6) / 5`). -/
theorem kNaiveVec_three_zero_lt : kNaiveVec 3 0 < gmDecisionNumbers 3 0 :=
  kNaiveVec_lt_gmDecisionNumbers (by decide)

/-- Comparison at `n = 4, i = 0`: `kNaiveVec 4 0 < gmDecisionNumbers 4 0`. -/
theorem kNaiveVec_four_zero_lt : kNaiveVec 4 0 < gmDecisionNumbers 4 0 :=
  kNaiveVec_lt_gmDecisionNumbers (by decide)

/-- Comparison at `n = 4, i = 1`: `kNaiveVec 4 1 < gmDecisionNumbers 4 1`. -/
theorem kNaiveVec_four_one_lt : kNaiveVec 4 1 < gmDecisionNumbers 4 1 :=
  kNaiveVec_lt_gmDecisionNumbers (by decide)

/-- Comparison at `n = 4, i = 2` (two rounds remaining): both equal `1 / 2`. -/
theorem kNaiveVec_four_two_eq : kNaiveVec 4 2 = gmDecisionNumbers 4 2 := by
  rw [kNaiveVec_apply, kNaive_def, gmDecisionNumbers_apply]; norm_num [gmIndiffNumber_two]

end Papers.arxiv_1805_11556
