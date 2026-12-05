module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros-Apostolos A. Boulogeorgos,
   Nestor D. Chatzidiamantis, George K. Karagiannidis, "Spectrum Sensing with Multiple Primary
   Users over Fading Channels", arXiv:1803.09085 (v1), https://arxiv.org/abs/1803.09085, DOI:
   https://doi.org/10.1109/LCOMM.2016.2554545. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primary-User Occupancy Configurations and Active Subsets

This module formalizes the primary-user (PU) busy/idle occupancy model, active-PU subsets, the
exhaustive regime partition into all-idle ($\Theta_0$), first-PU-active ($\Theta_1$), and
interferer-only ($\Theta_{0,1}$) configurations, their exact cardinalities, and canonical
order-preserving active-PU parameter restrictions from `arXiv:1803.09085v1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1803_09085.OccupancyConfig`: primary-user activity vector $\Theta \in \{0, 1\}^M$.
* `Papers.arxiv_1803_09085.puIndicator`: real activity indicator $\theta_i \in \{0, 1\}$ with
  `puIndicator_of_true`, `puIndicator_of_false`, `puIndicator_sq_eq_self`, `puIndicator_nonneg`.
* `Papers.arxiv_1803_09085.activePUs`, `Papers.arxiv_1803_09085.activePUCount`: active primary
  user subset $\tilde{\Theta} \subseteq \Theta$ and cardinality $L \le M$ (`activePUCount_le`).
* `Papers.arxiv_1803_09085.allIdleConfig`, `Papers.arxiv_1803_09085.firstPUActiveConfigs`,
  `Papers.arxiv_1803_09085.interfererOnlyConfigs`: the all-idle state $\Theta_0$, first-PU-active
  set $\Theta_1$, and interferer-only active set $\Theta_{0,1}$, together with their nonemptiness,
  pairwise disjointness, exhaustive partition of $\{0, 1\}^{M+1}$, and exact cardinalities $2^M$
  and $2^M - 1$.
* `Papers.arxiv_1803_09085.activePUIndex`, `Papers.arxiv_1803_09085.activePUParam`: canonical
  order-preserving bijection `Fin (activePUCount Θ) ≃o activePUs Θ` and active-PU parameter
  restriction $\tilde{v} : \mathrm{Fin}(L) \to \alpha$.
* `Papers.arxiv_1803_09085.onlyFirstPUActiveConfig`: benchmark configuration $[1, 0, \dots, 0]$
  in which only the first primary user is active.

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Section II (`\label{sec:SSM}`, lines 126–140): `OccupancyConfig`, `puIndicator`, `activePUs`,
    `activePUCount`, `allIdleConfig`, `firstPUActiveConfigs`, `interfererOnlyConfigs`,
    `card_firstPUActiveConfigs`, `card_interfererOnlyConfigs`, `activePUIndex`, `activePUParam`.
  - Section IV (`\label{sec:Numerical_Results}`, line 358): `onlyFirstPUActiveConfig`,
    `activePUs_onlyFirstPUActiveConfig`, `activePUCount_onlyFirstPUActiveConfig`,
    `activePUParam_onlyFirstPUActiveConfig`.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open scoped BigOperators

/-! ### Primary-user occupancy configurations and active subsets -/

/-- An occupancy configuration of `M` primary users, assigning each user `i : Fin M` its busy
(`true`) or idle (`false`) state. -/
abbrev OccupancyConfig (M : ℕ) := Fin M → Bool

/-- The real-valued busy/idle indicator $\theta_i \in \{0, 1\}$ of primary user `i` under occupancy
configuration `Θ`. -/
def puIndicator {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) : ℝ :=
  if Θ i then 1 else 0

/-- Unfolding lemma for `puIndicator`. -/
theorem puIndicator_def {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) :
    puIndicator Θ i = if Θ i then 1 else 0 := by rfl

@[simp, grind =]
theorem puIndicator_of_true {M : ℕ} {Θ : OccupancyConfig M} {i : Fin M} (h : Θ i = true) :
    puIndicator Θ i = 1 := by
  simp [puIndicator, h]

@[simp, grind =]
theorem puIndicator_of_false {M : ℕ} {Θ : OccupancyConfig M} {i : Fin M} (h : Θ i = false) :
    puIndicator Θ i = 0 := by
  simp [puIndicator, h]

/-- Because $\theta_i \in \{0, 1\}$, the indicator is idempotent under squaring. -/
@[simp, grind =]
theorem puIndicator_sq_eq_self {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) :
    puIndicator Θ i ^ 2 = puIndicator Θ i := by
  unfold puIndicator
  cases Θ i <;> simp

/-- Because $\theta_i \in \{0, 1\}$, the indicator is idempotent under multiplication. -/
@[simp, grind =]
theorem puIndicator_mul_self {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) :
    puIndicator Θ i * puIndicator Θ i = puIndicator Θ i := by
  rw [← sq, puIndicator_sq_eq_self]

/-- The primary-user activity indicator is nonnegative. -/
@[simp]
theorem puIndicator_nonneg {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) :
    0 ≤ puIndicator Θ i := by
  unfold puIndicator
  cases Θ i <;> norm_num

/-- The primary-user activity indicator is bounded above by `1`. -/
theorem puIndicator_le_one {M : ℕ} (Θ : OccupancyConfig M) (i : Fin M) :
    puIndicator Θ i ≤ 1 := by
  unfold puIndicator
  cases Θ i <;> norm_num

/-- The finite subset $\tilde{\Theta} \subseteq \{0, \dots, M - 1\}$ of active primary users under
occupancy configuration `Θ`. -/
def activePUs {M : ℕ} (Θ : OccupancyConfig M) : Finset (Fin M) :=
  Finset.univ.filter (fun i ↦ Θ i = true)

/-- Unfolding lemma for `activePUs`. -/
theorem activePUs_def {M : ℕ} (Θ : OccupancyConfig M) :
    activePUs Θ = Finset.univ.filter (fun i ↦ Θ i = true) := by rfl

/-- The number $L = \lvert\tilde{\Theta}\rvert$ of active primary users under occupancy
configuration `Θ`. -/
def activePUCount {M : ℕ} (Θ : OccupancyConfig M) : ℕ :=
  (activePUs Θ).card

/-- Unfolding lemma for `activePUCount`. -/
theorem activePUCount_def {M : ℕ} (Θ : OccupancyConfig M) :
    activePUCount Θ = (activePUs Θ).card := by rfl

@[simp, grind =]
theorem mem_activePUs {M : ℕ} {Θ : OccupancyConfig M} {i : Fin M} :
    i ∈ activePUs Θ ↔ Θ i = true := by
  simp [activePUs]

theorem notMem_activePUs {M : ℕ} {Θ : OccupancyConfig M} {i : Fin M} :
    i ∉ activePUs Θ ↔ Θ i = false := by
  simp [activePUs]

/-- The number of active primary users is at most the total number `M` of primary users. -/
@[simp]
theorem activePUCount_le {M : ℕ} (Θ : OccupancyConfig M) :
    activePUCount Θ ≤ M := by
  simpa [activePUCount, activePUs] using (Finset.card_le_univ (activePUs Θ))

/-- Summing a quantity weighted by `puIndicator Θ i` over all `M` primary users restricts the sum
to the active subset `activePUs Θ`. -/
theorem sum_puIndicator_mul {M : ℕ} (Θ : OccupancyConfig M) (f : Fin M → ℝ) :
    ∑ i : Fin M, puIndicator Θ i * f i = ∑ i ∈ activePUs Θ, f i := by
  rw [activePUs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold puIndicator
  cases Θ i <;> simp

/-- The sum of all primary-user indicators equals the number of active primary users. -/
theorem sum_puIndicator {M : ℕ} (Θ : OccupancyConfig M) :
    ∑ i : Fin M, puIndicator Θ i = (activePUCount Θ : ℝ) := by
  have h := sum_puIndicator_mul Θ (fun _ ↦ (1 : ℝ))
  simpa [activePUCount] using h

/-! ### All-idle, first-PU-active, and interferer-only occupancy configurations -/

/-- The all-idle primary-user occupancy configuration $\Theta_0 = [0, 0, \dots, 0]$. -/
def allIdleConfig (M : ℕ) : OccupancyConfig M := fun _ ↦ false

/-- Unfolding lemma for `allIdleConfig`. -/
@[simp, grind =]
theorem allIdleConfig_apply (M : ℕ) (i : Fin M) :
    allIdleConfig M i = false := by rfl

theorem puIndicator_allIdleConfig (M : ℕ) (i : Fin M) :
    puIndicator (allIdleConfig M) i = 0 := by
  simp [puIndicator]

/-- Under the all-idle configuration $\Theta_0$, the set of active primary users is empty. -/
@[simp, grind =]
theorem activePUs_allIdleConfig (M : ℕ) :
    activePUs (allIdleConfig M) = ∅ := by
  ext i
  simp [activePUs]

/-- Under the all-idle configuration $\Theta_0$, the number of active primary users is zero. -/
@[simp, grind =]
theorem activePUCount_allIdleConfig (M : ℕ) :
    activePUCount (allIdleConfig M) = 0 := by
  simp [activePUCount]

/-- An occupancy configuration has no active primary users if and only if it is the all-idle
configuration. -/
theorem activePUs_eq_empty_iff {M : ℕ} {Θ : OccupancyConfig M} :
    activePUs Θ = ∅ ↔ Θ = allIdleConfig M := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun i ↦ notMem_activePUs.mp (h i), fun h i ↦ by simp [h]⟩

/-- An occupancy configuration has at least one active primary user if and only if it differs from
the all-idle configuration. -/
theorem activePUs_nonempty_iff {M : ℕ} {Θ : OccupancyConfig M} :
    (activePUs Θ).Nonempty ↔ Θ ≠ allIdleConfig M := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, activePUs_eq_empty_iff]

/-- Exact positive cardinality criterion: `0 < activePUCount Θ` iff `Θ ≠ allIdleConfig M`. -/
theorem activePUCount_pos_iff {M : ℕ} {Θ : OccupancyConfig M} :
    0 < activePUCount Θ ↔ Θ ≠ allIdleConfig M := by
  rw [activePUCount_def, Finset.card_pos, activePUs_nonempty_iff]

/-- The set $\Theta_1$ of occupancy configurations of `M + 1` primary users in which the first
primary user (`0 : Fin (M + 1)`, in whose cell the secondary user resides) is active. -/
def firstPUActiveConfigs (M : ℕ) : Finset (OccupancyConfig (M + 1)) :=
  Finset.univ.filter (fun Θ ↦ Θ 0 = true)

/-- Unfolding lemma for `firstPUActiveConfigs`. -/
theorem firstPUActiveConfigs_def (M : ℕ) :
    firstPUActiveConfigs M = Finset.univ.filter (fun Θ ↦ Θ 0 = true) := by rfl

@[simp, grind =]
theorem mem_firstPUActiveConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)} :
    Θ ∈ firstPUActiveConfigs M ↔ Θ 0 = true := by
  simp [firstPUActiveConfigs]

/-- Every configuration in `firstPUActiveConfigs M` has a nonempty active primary-user set,
witnessed by `0 : Fin (M + 1)`. -/
theorem activePUs_nonempty_of_mem_firstPUActiveConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)}
    (hΘ : Θ ∈ firstPUActiveConfigs M) :
    (activePUs Θ).Nonempty :=
  ⟨0, mem_activePUs.mpr (mem_firstPUActiveConfigs.mp hΘ)⟩

/-- Every configuration in `firstPUActiveConfigs M` has at least one active primary user. -/
theorem one_le_activePUCount_of_mem_firstPUActiveConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)}
    (hΘ : Θ ∈ firstPUActiveConfigs M) :
    1 ≤ activePUCount Θ :=
  Finset.card_pos.mpr (activePUs_nonempty_of_mem_firstPUActiveConfigs hΘ)

/-- The set $\Theta_{0,1}$ of occupancy configurations of `M + 1` primary users in which the first
primary user (`0 : Fin (M + 1)`) is idle and at least one other primary user is active. -/
def interfererOnlyConfigs (M : ℕ) : Finset (OccupancyConfig (M + 1)) :=
  Finset.univ.filter (fun Θ ↦ Θ 0 = false ∧ (activePUs Θ).Nonempty)

/-- Unfolding lemma for `interfererOnlyConfigs`. -/
theorem interfererOnlyConfigs_def (M : ℕ) :
    interfererOnlyConfigs M =
      Finset.univ.filter (fun Θ ↦ Θ 0 = false ∧ (activePUs Θ).Nonempty) := by rfl

@[simp, grind =]
theorem mem_interfererOnlyConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)} :
    Θ ∈ interfererOnlyConfigs M ↔ Θ 0 = false ∧ (activePUs Θ).Nonempty := by
  simp [interfererOnlyConfigs]

/-- Every configuration in `interfererOnlyConfigs M` has a nonempty active primary-user set. -/
theorem activePUs_nonempty_of_mem_interfererOnlyConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)}
    (hΘ : Θ ∈ interfererOnlyConfigs M) :
    (activePUs Θ).Nonempty :=
  (mem_interfererOnlyConfigs.mp hΘ).2

/-- Every configuration in `interfererOnlyConfigs M` has at least one active primary user. -/
theorem one_le_activePUCount_of_mem_interfererOnlyConfigs {M : ℕ} {Θ : OccupancyConfig (M + 1)}
    (hΘ : Θ ∈ interfererOnlyConfigs M) :
    1 ≤ activePUCount Θ :=
  Finset.card_pos.mpr (activePUs_nonempty_of_mem_interfererOnlyConfigs hΘ)

/-- A configuration belongs to `interfererOnlyConfigs M` if and only if the first primary user is
idle and some interfering primary user `l ≠ 0` is active. -/
theorem mem_interfererOnlyConfigs_iff_exists {M : ℕ} {Θ : OccupancyConfig (M + 1)} :
    Θ ∈ interfererOnlyConfigs M ↔
      Θ 0 = false ∧ ∃ l : Fin (M + 1), l ≠ 0 ∧ Θ l = true := by
  rw [mem_interfererOnlyConfigs]
  refine and_congr_right fun h0 ↦ ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨l, _, hl⟩ ↦ ⟨l, mem_activePUs.mpr hl⟩⟩
  have hlt : Θ l = true := mem_activePUs.mp hl
  refine ⟨l, ?_, hlt⟩
  rintro rfl
  rw [h0] at hlt
  exact Bool.false_ne_true hlt

/-- The first-PU-active set $\Theta_1$ and the interferer-only set $\Theta_{0,1}$ are disjoint. -/
theorem disjoint_firstPUActiveConfigs_interfererOnlyConfigs (M : ℕ) :
    Disjoint (firstPUActiveConfigs M) (interfererOnlyConfigs M) := by
  rw [Finset.disjoint_left]
  intro Θ h1 h2
  have htrue := mem_firstPUActiveConfigs.mp h1
  have hfalse := (mem_interfererOnlyConfigs.mp h2).1
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- The all-idle configuration does not belong to `firstPUActiveConfigs M`. -/
theorem allIdleConfig_notMem_firstPUActiveConfigs (M : ℕ) :
    allIdleConfig (M + 1) ∉ firstPUActiveConfigs M := by
  simp [firstPUActiveConfigs]

/-- The all-idle configuration does not belong to `interfererOnlyConfigs M`. -/
theorem allIdleConfig_notMem_interfererOnlyConfigs (M : ℕ) :
    allIdleConfig (M + 1) ∉ interfererOnlyConfigs M := by
  simp [interfererOnlyConfigs]

/-- The interferer-only configurations and the all-idle configuration partition the configurations
in which the first primary user is idle. -/
theorem union_interfererOnlyConfigs_singleton_allIdleConfig (M : ℕ) :
    interfererOnlyConfigs M ∪ {allIdleConfig (M + 1)} =
      Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false) := by
  ext Θ
  simp only [Finset.mem_union, mem_interfererOnlyConfigs, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, activePUs_nonempty_iff]
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rintro (⟨h0, _⟩ | rfl)
    · exact h0
    · rfl
  · by_cases hΘ : Θ = allIdleConfig (M + 1)
    · exact Or.inr hΘ
    · exact Or.inl ⟨h0, hΘ⟩

/-- The three occupancy regimes $\Theta_1$, $\Theta_{0,1}$, and $\{\Theta_0\}$ exhaust all $2^{M+1}$
occupancy configurations of `M + 1` primary users. -/
theorem firstPUActiveConfigs_union_interfererOnlyConfigs_union_allIdleConfig (M : ℕ) :
    firstPUActiveConfigs M ∪ interfererOnlyConfigs M ∪ {allIdleConfig (M + 1)} =
      (Finset.univ : Finset (OccupancyConfig (M + 1))) := by
  rw [Finset.union_assoc, union_interfererOnlyConfigs_singleton_allIdleConfig]
  ext Θ
  simp only [Finset.mem_union, mem_firstPUActiveConfigs, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  cases Θ 0 <;> simp

/-- There are $2^M$ occupancy configurations of `M + 1` primary users in which the first primary
user is active. -/
@[simp, grind =]
theorem card_firstPUActiveConfigs (M : ℕ) :
    (firstPUActiveConfigs M).card = 2 ^ M := by
  let idleFirst : Finset (OccupancyConfig (M + 1)) :=
    Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have hbij : (firstPUActiveConfigs M).card = idleFirst.card := by
    refine Finset.card_bij (fun Θ _ ↦ Function.update Θ 0 false)
      (fun Θ _ ↦ by simp [idleFirst]) ?_ ?_
    · intro Θ₁ h₁ Θ₂ h₂ hEq
      ext i
      by_cases hi : i = 0
      · subst hi
        rw [mem_firstPUActiveConfigs.mp h₁, mem_firstPUActiveConfigs.mp h₂]
      · simpa [Function.update_of_ne hi] using congrFun hEq i
    · intro Θ hΘ
      have h0 : Θ 0 = false := (Finset.mem_filter.mp hΘ).2
      refine ⟨Function.update Θ 0 true, by simp [firstPUActiveConfigs], ?_⟩
      ext i
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · simp [Function.update_of_ne hi]
  have hdisj : Disjoint (firstPUActiveConfigs M) idleFirst := by
    rw [Finset.disjoint_left]
    intro Θ h1 h2
    have htrue := mem_firstPUActiveConfigs.mp h1
    have hfalse := (Finset.mem_filter.mp h2).2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hunion : firstPUActiveConfigs M ∪ idleFirst = Finset.univ := by
    dsimp only [idleFirst]
    rw [← union_interfererOnlyConfigs_singleton_allIdleConfig, ← Finset.union_assoc,
      firstPUActiveConfigs_union_interfererOnlyConfigs_union_allIdleConfig]
  have hsum : (firstPUActiveConfigs M).card + idleFirst.card = 2 ^ (M + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hbij, pow_succ'] at hsum
  omega

/-- There are $2^M - 1$ occupancy configurations of `M + 1` primary users in which the first
primary user is idle and at least one interfering primary user is active. -/
@[simp, grind =]
theorem card_interfererOnlyConfigs (M : ℕ) :
    (interfererOnlyConfigs M).card = 2 ^ M - 1 := by
  let idleFirst : Finset (OccupancyConfig (M + 1)) :=
    Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have hdisj : Disjoint (firstPUActiveConfigs M) idleFirst := by
    rw [Finset.disjoint_left]
    intro Θ h1 h2
    have htrue := mem_firstPUActiveConfigs.mp h1
    have hfalse := (Finset.mem_filter.mp h2).2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hunion : firstPUActiveConfigs M ∪ idleFirst = Finset.univ := by
    dsimp only [idleFirst]
    rw [← union_interfererOnlyConfigs_singleton_allIdleConfig, ← Finset.union_assoc,
      firstPUActiveConfigs_union_interfererOnlyConfigs_union_allIdleConfig]
  have hsum : (firstPUActiveConfigs M).card + idleFirst.card = 2 ^ (M + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hidle : idleFirst.card = (interfererOnlyConfigs M).card + 1 := by
    have h := congrArg Finset.card (union_interfererOnlyConfigs_singleton_allIdleConfig M)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      (allIdleConfig_notMem_interfererOnlyConfigs M)), Finset.card_singleton] at h
    exact h.symm
  rw [card_firstPUActiveConfigs, hidle, pow_succ'] at hsum
  omega

/-! ### Canonical active-PU indexing and parameter restriction -/

/-- Canonical order-preserving bijection between `Fin (activePUCount Θ)` and the active primary-user
subset `activePUs Θ` of an occupancy configuration `Θ : OccupancyConfig M`. -/
def activePUIndex {M : ℕ} (Θ : OccupancyConfig M) :
    Fin (activePUCount Θ) ≃o activePUs Θ :=
  (activePUs Θ).orderIsoOfFin (activePUCount_def Θ).symm

/-- Restriction of a per-PU parameter vector `v : Fin M → α` to the active primary-user vector
$\tilde{v} : \mathrm{Fin}(L) \to \alpha$ under occupancy configuration `Θ`. -/
def activePUParam {M : ℕ} {α : Type*} (Θ : OccupancyConfig M) (v : Fin M → α)
    (i : Fin (activePUCount Θ)) : α :=
  v (activePUIndex Θ i)

/-- Unfolding lemma for `activePUParam`. -/
theorem activePUParam_def {M : ℕ} {α : Type*} (Θ : OccupancyConfig M) (v : Fin M → α)
    (i : Fin (activePUCount Θ)) :
    activePUParam Θ v i = v (activePUIndex Θ i) := by
  rfl

/-- Restricting a constant parameter vector to `activePUs Θ` produces a constant vector. -/
@[simp]
theorem activePUParam_const {M : ℕ} {α : Type*} (Θ : OccupancyConfig M) (c : α) :
    activePUParam Θ (fun _ ↦ c) = fun _ ↦ c := by
  rfl

/-- If an integer parameter vector `m : Fin M → ℕ` satisfies `1 ≤ m i` entrywise, so does its
active-PU restriction `activePUParam Θ m`. -/
theorem one_le_activePUParam {M : ℕ} (Θ : OccupancyConfig M) {m : Fin M → ℕ}
    (hm : ∀ i, 1 ≤ m i) (i : Fin (activePUCount Θ)) :
    1 ≤ activePUParam Θ m i :=
  hm (activePUIndex Θ i)

/-- If a real parameter vector `b : Fin M → ℝ` is entrywise strictly positive, so is its active-PU
restriction `activePUParam Θ b`. -/
theorem activePUParam_pos {M : ℕ} (Θ : OccupancyConfig M) {b : Fin M → ℝ}
    (hb : ∀ i, 0 < b i) (i : Fin (activePUCount Θ)) :
    0 < activePUParam Θ b i :=
  hb (activePUIndex Θ i)

/-- If a parameter vector `b : Fin M → α` has pairwise distinct entries, so does its active-PU
restriction `activePUParam Θ b`. -/
theorem activePUParam_pairwise_ne {M : ℕ} {α : Type*} (Θ : OccupancyConfig M) {b : Fin M → α}
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) :
    Pairwise (fun i j ↦ activePUParam Θ b i ≠ activePUParam Θ b j) := by
  intro i j hij
  refine hdist ?_
  intro hEq
  exact hij ((activePUIndex Θ).injective (Subtype.ext hEq))

/-- Summing over `Fin (activePUCount Θ)` via `activePUParam Θ f` equals summing `f` over
`activePUs Θ`. -/
theorem sum_activePUParam {M : ℕ} {α : Type*} [AddCommMonoid α] (Θ : OccupancyConfig M)
    (f : Fin M → α) :
    ∑ i : Fin (activePUCount Θ), activePUParam Θ f i = ∑ j ∈ activePUs Θ, f j := by
  rw [← Finset.sum_coe_sort (activePUs Θ)]
  exact Equiv.sum_comp (activePUIndex Θ).toEquiv (fun j : activePUs Θ ↦ f j.1)

/-! ### Only-first-PU-active benchmark configuration -/

/-- The occupancy configuration $[1, 0, \dots, 0]$ of `M + 1` primary users in which only the first
primary user (`0 : Fin (M + 1)`) is active and all `M` interfering primary users are idle. -/
def onlyFirstPUActiveConfig (M : ℕ) : OccupancyConfig (M + 1) :=
  fun i ↦ i == 0

/-- Unfolding lemma for `onlyFirstPUActiveConfig`. -/
theorem onlyFirstPUActiveConfig_apply (M : ℕ) (i : Fin (M + 1)) :
    onlyFirstPUActiveConfig M i = (i == 0) := by
  rfl

@[simp]
theorem onlyFirstPUActiveConfig_zero (M : ℕ) :
    onlyFirstPUActiveConfig M 0 = true := by
  simp [onlyFirstPUActiveConfig]

/-- `onlyFirstPUActiveConfig M` belongs to `firstPUActiveConfigs M`. -/
theorem onlyFirstPUActiveConfig_mem_firstPUActiveConfigs (M : ℕ) :
    onlyFirstPUActiveConfig M ∈ firstPUActiveConfigs M := by
  simp [mem_firstPUActiveConfigs]

/-- The active primary-user set of `onlyFirstPUActiveConfig M` is the singleton `{0}`. -/
@[simp]
theorem activePUs_onlyFirstPUActiveConfig (M : ℕ) :
    activePUs (onlyFirstPUActiveConfig M) = {0} := by
  ext i
  simp [mem_activePUs, onlyFirstPUActiveConfig]

/-- The number of active primary users under `onlyFirstPUActiveConfig M` is `1`. -/
@[simp]
theorem activePUCount_onlyFirstPUActiveConfig (M : ℕ) :
    activePUCount (onlyFirstPUActiveConfig M) = 1 := by
  rw [activePUCount_def, activePUs_onlyFirstPUActiveConfig, Finset.card_singleton]

/-- Under `onlyFirstPUActiveConfig M`, the unique active primary user index is `0 : Fin (M + 1)`. -/
@[simp]
theorem activePUIndex_onlyFirstPUActiveConfig_coe (M : ℕ)
    (i : Fin (activePUCount (onlyFirstPUActiveConfig M))) :
    ((activePUIndex (onlyFirstPUActiveConfig M) i : activePUs (onlyFirstPUActiveConfig M)) :
      Fin (M + 1)) = 0 := by
  let j : Fin (M + 1) :=
    (activePUIndex (onlyFirstPUActiveConfig M) i : activePUs (onlyFirstPUActiveConfig M)).1
  have hmem : j ∈ activePUs (onlyFirstPUActiveConfig M) :=
    (activePUIndex (onlyFirstPUActiveConfig M) i).2
  rw [activePUs_onlyFirstPUActiveConfig, Finset.mem_singleton] at hmem
  exact hmem

/-- Restricting any per-PU parameter vector `v : Fin (M + 1) → α` to `onlyFirstPUActiveConfig M`
selects `v 0`. -/
@[simp]
theorem activePUParam_onlyFirstPUActiveConfig {M : ℕ} {α : Type*} (v : Fin (M + 1) → α)
    (i : Fin (activePUCount (onlyFirstPUActiveConfig M))) :
    activePUParam (onlyFirstPUActiveConfig M) v i = v 0 := by
  rw [activePUParam_def, activePUIndex_onlyFirstPUActiveConfig_coe]

/-! ### Bernoulli-$p$ interferer occupancy and joint occupancy probabilities -/

/-- Number of active interfering primary users (`j : Fin M`, corresponding to indices `j.succ`)
under occupancy configuration `Θ : OccupancyConfig (M + 1)`. -/
def activeInterfererCount {M : ℕ} (Θ : OccupancyConfig (M + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin M ↦ Θ j.succ = true)).card

/-- Unfolding lemma for `activeInterfererCount`. -/
theorem activeInterfererCount_def {M : ℕ} (Θ : OccupancyConfig (M + 1)) :
    activeInterfererCount Θ = (Finset.univ.filter (fun j : Fin M ↦ Θ j.succ = true)).card := by
  rfl

/-- `activeInterfererCount Θ` is at most the number `M` of interfering primary users. -/
theorem activeInterfererCount_le {M : ℕ} (Θ : OccupancyConfig (M + 1)) :
    activeInterfererCount Θ ≤ M := by
  simpa [activeInterfererCount] using
    (Finset.card_le_univ (Finset.univ.filter (fun j : Fin M ↦ Θ j.succ = true)))

/-- Under `onlyFirstPUActiveConfig M`, zero interfering primary users are active. -/
@[simp]
theorem activeInterfererCount_onlyFirstPUActiveConfig (M : ℕ) :
    activeInterfererCount (onlyFirstPUActiveConfig M) = 0 := by
  rw [activeInterfererCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp [onlyFirstPUActiveConfig, Fin.succ_ne_zero]

/-- Under `allIdleConfig (M + 1)`, zero interfering primary users are active. -/
@[simp]
theorem activeInterfererCount_allIdleConfig (M : ℕ) :
    activeInterfererCount (allIdleConfig (M + 1)) = 0 := by
  rw [activeInterfererCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp

/-- `activeInterfererCount Θ = 0` iff every interfering primary user `j.succ` is idle. -/
theorem activeInterfererCount_eq_zero_iff {M : ℕ} {Θ : OccupancyConfig (M + 1)} :
    activeInterfererCount Θ = 0 ↔ ∀ j : Fin M, Θ j.succ = false := by
  rw [activeInterfererCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- A first-PU-active configuration `Θ ∈ firstPUActiveConfigs M` has at least one active interferer
if and only if `Θ ≠ onlyFirstPUActiveConfig M`. -/
theorem activeInterfererCount_pos_iff_mem_firstPUActiveConfigs {M : ℕ}
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ firstPUActiveConfigs M) :
    0 < activeInterfererCount Θ ↔ Θ ≠ onlyFirstPUActiveConfig M := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, activeInterfererCount_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h j ↦ ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [mem_firstPUActiveConfigs.mp hΘ, onlyFirstPUActiveConfig]
    · simp [h j, onlyFirstPUActiveConfig, Fin.succ_ne_zero]
  · rw [h]
    simp [onlyFirstPUActiveConfig, Fin.succ_ne_zero]

/-- Every interferer-only configuration `Θ ∈ interfererOnlyConfigs M` has at least one active
interfering primary user. -/
theorem activeInterfererCount_pos_of_mem_interfererOnlyConfigs {M : ℕ}
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ interfererOnlyConfigs M) :
    0 < activeInterfererCount Θ := by
  obtain ⟨h0, l, hl_ne, hl_true⟩ := mem_interfererOnlyConfigs_iff_exists.mp hΘ
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hl_ne
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl_true⟩⟩

/-- Conditional probability $P_r(\Theta \mid \theta_0)$ when the $M$ interfering primary users are
mutually independent Bernoulli($p$) random variables:
`p ^ activeInterfererCount Θ * (1 - p) ^ (M - activeInterfererCount Θ)`. -/
def bernoulliInterfererProb (M : ℕ) (p : ℝ) (Θ : OccupancyConfig (M + 1)) : ℝ :=
  p ^ activeInterfererCount Θ * (1 - p) ^ (M - activeInterfererCount Θ)

/-- Unfolding lemma for `bernoulliInterfererProb`. -/
theorem bernoulliInterfererProb_def (M : ℕ) (p : ℝ) (Θ : OccupancyConfig (M + 1)) :
    bernoulliInterfererProb M p Θ =
      p ^ activeInterfererCount Θ * (1 - p) ^ (M - activeInterfererCount Θ) := by
  rfl

/-- Product expansion of `bernoulliInterfererProb` across the `M` interfering primary users. -/
theorem bernoulliInterfererProb_eq_prod (M : ℕ) (p : ℝ) (Θ : OccupancyConfig (M + 1)) :
    bernoulliInterfererProb M p Θ =
      ∏ j : Fin M, (if Θ j.succ = true then p else 1 - p) := by
  rw [bernoulliInterfererProb_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    activeInterfererCount_def]
  congr 2
  have hcard :
      (Finset.univ.filter (fun j : Fin M ↦ Θ j.succ = true)).card +
        (Finset.univ.filter (fun j : Fin M ↦ ¬ Θ j.succ = true)).card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- For `0 ≤ p ≤ 1`, `bernoulliInterfererProb M p Θ` is nonnegative. -/
theorem bernoulliInterfererProb_nonneg (M : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Θ : OccupancyConfig (M + 1)) :
    0 ≤ bernoulliInterfererProb M p Θ :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- For `0 ≤ p ≤ 1`, `bernoulliInterfererProb M p Θ` is at most `1`. -/
theorem bernoulliInterfererProb_le_one (M : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Θ : OccupancyConfig (M + 1)) :
    bernoulliInterfererProb M p Θ ≤ 1 := by
  have hp_pow : p ^ activeInterfererCount Θ ≤ 1 := pow_le_one₀ hp0 hp1
  have hq_nonneg : 0 ≤ (1 - p) ^ (M - activeInterfererCount Θ) :=
    pow_nonneg (sub_nonneg.mpr hp1) _
  have hq_pow : (1 - p) ^ (M - activeInterfererCount Θ) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
  calc
    bernoulliInterfererProb M p Θ =
        p ^ activeInterfererCount Θ * (1 - p) ^ (M - activeInterfererCount Θ) := rfl
    _ ≤ 1 * (1 - p) ^ (M - activeInterfererCount Θ) :=
        mul_le_mul_of_nonneg_right hp_pow hq_nonneg
    _ = (1 - p) ^ (M - activeInterfererCount Θ) := one_mul _
    _ ≤ 1 := hq_pow

private lemma sum_tail_prod_bernoulli (M : ℕ) (p : ℝ) :
    ∑ t : Fin M → Bool, ∏ j : Fin M, (if t j = true then p else 1 - p) = 1 := by
  have hprod :
      (∏ j : Fin M, ∑ b : Bool, (if b = true then p else 1 - p)) =
        ∑ t : Fin M → Bool, ∏ j : Fin M, (if t j = true then p else 1 - p) :=
    Fintype.prod_sum (fun (_ : Fin M) (b : Bool) ↦ if b = true then p else 1 - p)
  rw [← hprod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- For every `p : ℝ`, the Bernoulli interferer weights sum to `1` over the first-PU-active
configurations `firstPUActiveConfigs M` ($\Theta_1$). -/
theorem sum_firstPUActiveConfigs_bernoulliInterfererProb (M : ℕ) (p : ℝ) :
    ∑ Θ ∈ firstPUActiveConfigs M, bernoulliInterfererProb M p Θ = 1 := by
  have heq :
      (∑ Θ ∈ firstPUActiveConfigs M, bernoulliInterfererProb M p Θ) =
        ∑ t : Fin M → Bool, ∏ j : Fin M, (if t j = true then p else 1 - p) := by
    refine Finset.sum_bij (fun Θ _ ↦ fun j : Fin M ↦ Θ j.succ) ?_ ?_ ?_ ?_
    · intro Θ _
      exact Finset.mem_univ _
    · intro Θ₁ h₁ Θ₂ h₂ hEq
      ext i
      refine Fin.cases ?_ (fun j ↦ congrFun hEq j) i
      rw [mem_firstPUActiveConfigs.mp h₁, mem_firstPUActiveConfigs.mp h₂]
    · intro t _
      refine ⟨Fin.cons true t, mem_firstPUActiveConfigs.mpr rfl, ?_⟩
      ext j
      simp
    · intro Θ _
      exact bernoulliInterfererProb_eq_prod M p Θ
  rw [heq, sum_tail_prod_bernoulli]

/-- For every `p : ℝ`, the Bernoulli interferer weights sum to `1` over all configurations in which
the first primary user is idle (`Θ 0 = false`, i.e., $\Theta_{0,1} \cup \{\Theta_0\}$). -/
theorem sum_idleFirst_bernoulliInterfererProb (M : ℕ) (p : ℝ) :
    ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
      bernoulliInterfererProb M p Θ = 1 := by
  have heq :
      (∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
        bernoulliInterfererProb M p Θ) =
        ∑ t : Fin M → Bool, ∏ j : Fin M, (if t j = true then p else 1 - p) := by
    refine Finset.sum_bij (fun Θ _ ↦ fun j : Fin M ↦ Θ j.succ) ?_ ?_ ?_ ?_
    · intro Θ _
      exact Finset.mem_univ _
    · intro Θ₁ h₁ Θ₂ h₂ hEq
      ext i
      refine Fin.cases ?_ (fun j ↦ congrFun hEq j) i
      rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
    · intro t _
      refine ⟨Fin.cons false t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      ext j
      simp
    · intro Θ _
      exact bernoulliInterfererProb_eq_prod M p Θ
  rw [heq, sum_tail_prod_bernoulli]

/-- At `p = 0`, `bernoulliInterfererProb M 0 (onlyFirstPUActiveConfig M) = 1`. -/
@[simp]
theorem bernoulliInterfererProb_zero_onlyFirstPUActiveConfig (M : ℕ) :
    bernoulliInterfererProb M 0 (onlyFirstPUActiveConfig M) = 1 := by
  simp [bernoulliInterfererProb_def]

/-- At `p = 0`, `bernoulliInterfererProb M 0 Θ = 0` for every configuration
`Θ ∈ firstPUActiveConfigs M` with `Θ ≠ onlyFirstPUActiveConfig M`. -/
theorem bernoulliInterfererProb_zero_of_mem_firstPUActiveConfigs_ne {M : ℕ}
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ firstPUActiveConfigs M)
    (hne : Θ ≠ onlyFirstPUActiveConfig M) :
    bernoulliInterfererProb M 0 Θ = 0 := by
  have hpos := (activeInterfererCount_pos_iff_mem_firstPUActiveConfigs hΘ).mpr hne
  rw [bernoulliInterfererProb_def, zero_pow hpos.ne', zero_mul]

/-- At `p = 0`, `bernoulliInterfererProb M 0 (allIdleConfig (M + 1)) = 1`. -/
@[simp]
theorem bernoulliInterfererProb_zero_allIdleConfig (M : ℕ) :
    bernoulliInterfererProb M 0 (allIdleConfig (M + 1)) = 1 := by
  simp [bernoulliInterfererProb_def]

/-- At `p = 0`, `bernoulliInterfererProb M 0 Θ = 0` for every interferer-only configuration
`Θ ∈ interfererOnlyConfigs M`. -/
theorem bernoulliInterfererProb_zero_of_mem_interfererOnlyConfigs {M : ℕ}
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ interfererOnlyConfigs M) :
    bernoulliInterfererProb M 0 Θ = 0 := by
  have hpos := activeInterfererCount_pos_of_mem_interfererOnlyConfigs hΘ
  rw [bernoulliInterfererProb_def, zero_pow hpos.ne', zero_mul]

/-- Joint occupancy probability mass function on `OccupancyConfig (M + 1)` with home-PU active
prior `q` and independent Bernoulli-`p` interfering primary users. -/
def jointOccupancyProb (M : ℕ) (q p : ℝ) (Θ : OccupancyConfig (M + 1)) : ℝ :=
  (if Θ 0 then q else 1 - q) * bernoulliInterfererProb M p Θ

/-- Unfolding lemma for `jointOccupancyProb`. -/
theorem jointOccupancyProb_def (M : ℕ) (q p : ℝ) (Θ : OccupancyConfig (M + 1)) :
    jointOccupancyProb M q p Θ = (if Θ 0 then q else 1 - q) * bernoulliInterfererProb M p Θ := by
  rfl

/-- For `0 ≤ q ≤ 1` and `0 ≤ p ≤ 1`, `jointOccupancyProb M q p Θ` is nonnegative. -/
theorem jointOccupancyProb_nonneg (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Θ : OccupancyConfig (M + 1)) :
    0 ≤ jointOccupancyProb M q p Θ := by
  rw [jointOccupancyProb_def]
  refine mul_nonneg ?_ (bernoulliInterfererProb_nonneg M hp0 hp1 Θ)
  cases Θ 0 <;> simp [hq0, sub_nonneg.mpr hq1]

/-- For `0 ≤ q ≤ 1` and `0 ≤ p ≤ 1`, `jointOccupancyProb M q p Θ` is at most `1`. -/
theorem jointOccupancyProb_le_one (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Θ : OccupancyConfig (M + 1)) :
    jointOccupancyProb M q p Θ ≤ 1 := by
  have h0_le : (if Θ 0 then q else 1 - q) ≤ 1 := by
    cases Θ 0 <;> simp <;> linarith
  have hB_nonneg := bernoulliInterfererProb_nonneg M hp0 hp1 Θ
  have hB_le := bernoulliInterfererProb_le_one M hp0 hp1 Θ
  calc
    jointOccupancyProb M q p Θ = (if Θ 0 then q else 1 - q) * bernoulliInterfererProb M p Θ := rfl
    _ ≤ 1 * bernoulliInterfererProb M p Θ := mul_le_mul_of_nonneg_right h0_le hB_nonneg
    _ = bernoulliInterfererProb M p Θ := one_mul _
    _ ≤ 1 := hB_le

/-- Sum of `jointOccupancyProb M q p` over `firstPUActiveConfigs M` equals `q`. -/
theorem sum_firstPUActiveConfigs_jointOccupancyProb (M : ℕ) (q p : ℝ) :
    ∑ Θ ∈ firstPUActiveConfigs M, jointOccupancyProb M q p Θ = q := by
  calc
    (∑ Θ ∈ firstPUActiveConfigs M, jointOccupancyProb M q p Θ) =
        ∑ Θ ∈ firstPUActiveConfigs M, q * bernoulliInterfererProb M p Θ := by
      refine Finset.sum_congr rfl fun Θ hΘ ↦ ?_
      simp [jointOccupancyProb_def, mem_firstPUActiveConfigs.mp hΘ]
    _ = q * ∑ Θ ∈ firstPUActiveConfigs M, bernoulliInterfererProb M p Θ := by
      rw [Finset.mul_sum]
    _ = q := by rw [sum_firstPUActiveConfigs_bernoulliInterfererProb, mul_one]

/-- Sum of `jointOccupancyProb M q p` over `{Θ | Θ 0 = false}` equals `1 - q`. -/
theorem sum_idleFirst_jointOccupancyProb (M : ℕ) (q p : ℝ) :
    ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
      jointOccupancyProb M q p Θ = 1 - q := by
  calc
    (∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
        jointOccupancyProb M q p Θ) =
      ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
        (1 - q) * bernoulliInterfererProb M p Θ := by
      refine Finset.sum_congr rfl fun Θ hΘ ↦ ?_
      rw [jointOccupancyProb_def, (Finset.mem_filter.mp hΘ).2]
      simp
    _ = (1 - q) *
        ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
          bernoulliInterfererProb M p Θ := by
      rw [Finset.mul_sum]
    _ = 1 - q := by rw [sum_idleFirst_bernoulliInterfererProb, mul_one]

/-- Total sum of `jointOccupancyProb M q p` over all `2 ^ (M + 1)` occupancy configurations
equals `1`. -/
theorem sum_univ_jointOccupancyProb (M : ℕ) (q p : ℝ) :
    ∑ Θ : OccupancyConfig (M + 1), jointOccupancyProb M q p Θ = 1 := by
  let idleFirst : Finset (OccupancyConfig (M + 1)) :=
    Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have hdisj : Disjoint (firstPUActiveConfigs M) idleFirst := by
    rw [Finset.disjoint_left]
    intro Θ h1 h2
    have ht := mem_firstPUActiveConfigs.mp h1
    have hf := (Finset.mem_filter.mp h2).2
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hunion : firstPUActiveConfigs M ∪ idleFirst = Finset.univ := by
    dsimp only [idleFirst]
    rw [← union_interfererOnlyConfigs_singleton_allIdleConfig M, ← Finset.union_assoc,
      firstPUActiveConfigs_union_interfererOnlyConfigs_union_allIdleConfig]
  rw [← hunion, Finset.sum_union hdisj, sum_firstPUActiveConfigs_jointOccupancyProb,
    sum_idleFirst_jointOccupancyProb]
  ring

/-- Conditional recovery given `Θ 0 = true` and `q ≠ 0`:
`jointOccupancyProb M q p Θ / q = bernoulliInterfererProb M p Θ`. -/
theorem jointOccupancyProb_div_eq_bernoulliInterfererProb_of_true (M : ℕ) {q : ℝ} (hq : q ≠ 0)
    (p : ℝ) {Θ : OccupancyConfig (M + 1)} (h0 : Θ 0 = true) :
    jointOccupancyProb M q p Θ / q = bernoulliInterfererProb M p Θ := by
  simp [jointOccupancyProb_def, h0, mul_div_cancel_left₀ _ hq]

/-- Conditional recovery given `Θ 0 = false` and `1 - q ≠ 0`:
`jointOccupancyProb M q p Θ / (1 - q) = bernoulliInterfererProb M p Θ`. -/
theorem jointOccupancyProb_div_eq_bernoulliInterfererProb_of_false (M : ℕ) {q : ℝ}
    (hq : 1 - q ≠ 0) (p : ℝ) {Θ : OccupancyConfig (M + 1)} (h0 : Θ 0 = false) :
    jointOccupancyProb M q p Θ / (1 - q) = bernoulliInterfererProb M p Θ := by
  rw [jointOccupancyProb_def, h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mul_comm, mul_div_cancel_right₀ _ hq]

end Papers.arxiv_1803_09085

end
