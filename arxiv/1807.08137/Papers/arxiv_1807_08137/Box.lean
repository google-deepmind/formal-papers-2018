module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonho Kong, Armando Solar-Lezama, Sicun
   Gao, "Delta-Decision Procedures for Exists-Forall Problems over the Reals", arXiv:1807.08137,
   https://arxiv.org/abs/1807.08137. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IsLUB

/-!
# Closed Boxes in `ℝ^n`, Box Hulls, Norms, Compactness, and Bisection

This module builds the box operations used by Branch-and-Prune (Algorithm 1) and
`∀`-Clause Pruning (Algorithm 2) in Soonho Kong, Armando Solar-Lezama, and Sicun Gao,
*"Delta-Decision Procedures for Exists-Forall Problems over the Reals"* (`arXiv:1807.08137`),
on top of Mathlib's canonical closed-interval carrier `Interval (Fin n → ℝ)`.

## Main definitions

* `Papers.arxiv_1807_08137.boxInter`: exact intersection of closed boxes in `ℝ^n`.
* `Papers.arxiv_1807_08137.boxProd`, `boxProjX`, `boxProjY`: Cartesian product and coordinate
  projections between `Interval (Fin nx → ℝ)`, `Interval (Fin ny → ℝ)`, and
  `Interval (Fin (nx + ny) → ℝ)`.
* `Papers.arxiv_1807_08137.boxNorm`: `ℓ∞` box width `‖B‖ = ‖s.snd - s.fst‖` (matching
  `Metric.diam` on `Fin n → ℝ`).
* `Papers.arxiv_1807_08137.boxMid`: midpoint of a nonempty closed box.
* `Papers.arxiv_1807_08137.branchBox`: coordinate-halving bisection operator.
* `Papers.arxiv_1807_08137.boxMeasure` and `stackMeasure`: exact natural-number termination
  measures proving finite termination of Algorithm 1's worklist loop.

## Main results

* `Papers.arxiv_1807_08137.isCompact_box`: every closed box `B : Interval (Fin n → ℝ)` is
  compact.
* `Papers.arxiv_1807_08137.boxNorm_eq_diam`: for nonempty boxes, `boxNorm B = Metric.diam B`.
* `Papers.arxiv_1807_08137.stackMeasure_branch_lt`: branching a box exceeding width `η > 0`
  strictly decreases `stackMeasure η`.
-/

public section

namespace Papers.arxiv_1807_08137

/-! ### Basic membership and nonemptiness API for `Interval (Fin n → ℝ)` -/

theorem not_mem_bot_interval {n : ℕ} (x : Fin n → ℝ) :
    x ∉ (⊥ : Interval (Fin n → ℝ)) := by
  rw [← SetLike.mem_coe, Interval.coe_bot]
  exact Set.notMem_empty x

/-- A box `B : Interval (Fin n → ℝ)` is non-bottom iff its underlying set is nonempty. -/
theorem interval_ne_bot_iff_nonempty {n : ℕ} (B : Interval (Fin n → ℝ)) :
    B ≠ ⊥ ↔ (B : Set (Fin n → ℝ)).Nonempty := by
  cases B with
  | bot => simp
  | coe s =>
    constructor
    · intro _; exact s.coe_nonempty
    · intro _; exact WithBot.coe_ne_bot

/-- Every closed box `B : Interval (Fin n → ℝ)` is compact. -/
theorem isCompact_box {n : ℕ} (B : Interval (Fin n → ℝ)) :
    IsCompact (B : Set (Fin n → ℝ)) := by
  cases B with
  | bot => exact isCompact_empty
  | coe s =>
    have hEq : ((s : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) =
        Set.pi Set.univ fun i ↦ Set.Icc (s.fst i) (s.snd i) := by
      ext x
      simp only [Interval.coe_coe, NonemptyInterval.coe_def, Set.mem_Icc, Set.mem_pi,
        Set.mem_univ, forall_const, Pi.le_def]
      exact forall_and.symm
    rw [hEq]
    exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- A box-hull `List.foldr (· ⊔ ·) ⊥ l` is a subset of `C` iff every element of `l` is `≤ C`. -/
theorem foldr_sup_le_iff {α : Type*} [SemilatticeSup α] [OrderBot α]
    (l : List α) (C : α) :
    l.foldr (· ⊔ ·) ⊥ ≤ C ↔ ∀ x ∈ l, x ≤ C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, sup_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Every element of a list lies below its box-hull `List.foldr (· ⊔ ·) ⊥ l`. -/
theorem le_foldr_sup {α : Type*} [SemilatticeSup α] [OrderBot α]
    {l : List α} {x : α} (hx : x ∈ l) :
    x ≤ l.foldr (· ⊔ ·) ⊥ :=
  (foldr_sup_le_iff l (l.foldr (· ⊔ ·) ⊥)).mp le_rfl x hx

/-- A box-hull `List.foldr (· ⊔ ·) ⊥ l` is `⊥` iff every element of `l` is `⊥`. -/
theorem foldr_sup_eq_bot_iff {α : Type*} [SemilatticeSup α] [OrderBot α]
    (l : List α) :
    l.foldr (· ⊔ ·) ⊥ = ⊥ ↔ ∀ x ∈ l, x = ⊥ := by
  rw [← le_bot_iff, foldr_sup_le_iff]
  simp only [le_bot_iff]

/-! ### Exact intersection of boxes -/

/-- Exact intersection of two closed boxes in `ℝ^n`. -/
noncomputable def boxInter {n : ℕ} (B₁ B₂ : Interval (Fin n → ℝ)) : Interval (Fin n → ℝ) := by
  classical exact B₁ ⊓ B₂

@[simp]
theorem coe_boxInter {n : ℕ} (B₁ B₂ : Interval (Fin n → ℝ)) :
    (boxInter B₁ B₂ : Set (Fin n → ℝ)) = (B₁ : Set (Fin n → ℝ)) ∩ (B₂ : Set (Fin n → ℝ)) := by
  classical
  change ((B₁ ⊓ B₂ : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) = _
  exact Interval.coe_inf B₁ B₂

theorem mem_boxInter {n : ℕ} {B₁ B₂ : Interval (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ boxInter B₁ B₂ ↔ x ∈ B₁ ∧ x ∈ B₂ := by
  rw [← SetLike.mem_coe, coe_boxInter, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe]

theorem boxInter_le_left {n : ℕ} (B₁ B₂ : Interval (Fin n → ℝ)) :
    boxInter B₁ B₂ ≤ B₁ := by
  rw [← Interval.coe_subset_coe, coe_boxInter]
  exact Set.inter_subset_left

theorem boxInter_le_right {n : ℕ} (B₁ B₂ : Interval (Fin n → ℝ)) :
    boxInter B₁ B₂ ≤ B₂ := by
  rw [← Interval.coe_subset_coe, coe_boxInter]
  exact Set.inter_subset_right

theorem le_boxInter {n : ℕ} {B B₁ B₂ : Interval (Fin n → ℝ)} (h₁ : B ≤ B₁) (h₂ : B ≤ B₂) :
    B ≤ boxInter B₁ B₂ := by
  rw [← Interval.coe_subset_coe, coe_boxInter]
  exact Set.subset_inter (Interval.coe_subset_coe.mpr h₁) (Interval.coe_subset_coe.mpr h₂)

theorem boxInter_eq_left_of_le {n : ℕ} {B₁ B₂ : Interval (Fin n → ℝ)} (h : B₁ ≤ B₂) :
    boxInter B₁ B₂ = B₁ :=
  le_antisymm (boxInter_le_left B₁ B₂) (le_boxInter le_rfl h)

theorem boxInter_eq_right_of_le {n : ℕ} {B₁ B₂ : Interval (Fin n → ℝ)} (h : B₂ ≤ B₁) :
    boxInter B₁ B₂ = B₂ :=
  le_antisymm (boxInter_le_right B₁ B₂) (le_boxInter h le_rfl)

@[simp]
theorem boxInter_bot_left {n : ℕ} (B : Interval (Fin n → ℝ)) :
    boxInter ⊥ B = ⊥ :=
  le_bot_iff.mp (boxInter_le_left ⊥ B)

@[simp]
theorem boxInter_bot_right {n : ℕ} (B : Interval (Fin n → ℝ)) :
    boxInter B ⊥ = ⊥ :=
  le_bot_iff.mp (boxInter_le_right B ⊥)

/-! ### Cartesian product and coordinate projections of boxes -/

/-- Left coordinate projection `Fin (nx + ny) → ℝ` to `Fin nx → ℝ`. -/
def vecProjX {nx ny : ℕ} (z : Fin (nx + ny) → ℝ) : Fin nx → ℝ :=
  fun i ↦ z (Fin.castAdd ny i)

/-- Right coordinate projection `Fin (nx + ny) → ℝ` to `Fin ny → ℝ`. -/
def vecProjY {nx ny : ℕ} (z : Fin (nx + ny) → ℝ) : Fin ny → ℝ :=
  fun j ↦ z (Fin.natAdd nx j)

theorem vecProjX_apply {nx ny : ℕ} (z : Fin (nx + ny) → ℝ) (i : Fin nx) :
    vecProjX z i = z (Fin.castAdd ny i) := by
  rfl

theorem vecProjY_apply {nx ny : ℕ} (z : Fin (nx + ny) → ℝ) (j : Fin ny) :
    vecProjY z j = z (Fin.natAdd nx j) := by
  rfl

@[simp]
theorem vecProjX_append {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    vecProjX (Fin.append x y) = x := by
  ext i; exact Fin.append_left x y i

@[simp]
theorem vecProjY_append {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    vecProjY (Fin.append x y) = y := by
  ext j; exact Fin.append_right x y j

@[simp]
theorem append_vecProjX_vecProjY {nx ny : ℕ} (z : Fin (nx + ny) → ℝ) :
    Fin.append (vecProjX z) (vecProjY z) = z := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j; exact Fin.append_left _ _ j
  · intro j; exact Fin.append_right _ _ j

/-- Cartesian product of two nonempty closed boxes. -/
def nonemptyBoxProd {nx ny : ℕ} (s : NonemptyInterval (Fin nx → ℝ))
    (t : NonemptyInterval (Fin ny → ℝ)) : NonemptyInterval (Fin (nx + ny) → ℝ) :=
  ⟨(Fin.append s.fst t.fst, Fin.append s.snd t.snd), by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change Fin.append s.fst t.fst (Fin.castAdd ny j) ≤
        Fin.append s.snd t.snd (Fin.castAdd ny j)
      rw [Fin.append_left, Fin.append_left]
      exact s.fst_le_snd j
    · intro j
      change Fin.append s.fst t.fst (Fin.natAdd nx j) ≤
        Fin.append s.snd t.snd (Fin.natAdd nx j)
      rw [Fin.append_right, Fin.append_right]
      exact t.fst_le_snd j⟩

/-- Cartesian product `B_x × B_y` of two closed boxes in `ℝ^{nx + ny}`. -/
def boxProd {nx ny : ℕ} (B_x : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ)) :
    Interval (Fin (nx + ny) → ℝ) :=
  B_x.recBotCoe ⊥ fun s ↦ B_y.recBotCoe ⊥ fun t ↦ (nonemptyBoxProd s t : Interval _)

@[simp]
theorem boxProd_bot_left {nx ny : ℕ} (B_y : Interval (Fin ny → ℝ)) :
    boxProd (nx := nx) ⊥ B_y = ⊥ := by
  rfl

@[simp]
theorem boxProd_bot_right {nx ny : ℕ} (B_x : Interval (Fin nx → ℝ)) :
    boxProd (ny := ny) B_x ⊥ = ⊥ := by
  cases B_x <;> rfl

theorem boxProd_coe_coe {nx ny : ℕ} (s : NonemptyInterval (Fin nx → ℝ))
    (t : NonemptyInterval (Fin ny → ℝ)) :
    boxProd (s : Interval (Fin nx → ℝ)) (t : Interval (Fin ny → ℝ)) =
      (nonemptyBoxProd s t : Interval (Fin (nx + ny) → ℝ)) := by
  rfl

theorem mem_boxProd {nx ny : ℕ} {B_x : Interval (Fin nx → ℝ)} {B_y : Interval (Fin ny → ℝ)}
    {z : Fin (nx + ny) → ℝ} :
    z ∈ boxProd B_x B_y ↔ vecProjX z ∈ B_x ∧ vecProjY z ∈ B_y := by
  cases B_x with
  | bot =>
    rw [boxProd_bot_left]
    exact ⟨fun h ↦ absurd h (not_mem_bot_interval z),
      fun h ↦ absurd h.1 (not_mem_bot_interval _)⟩
  | coe s =>
    cases B_y with
    | bot =>
      rw [boxProd_bot_right]
      exact ⟨fun h ↦ absurd h (not_mem_bot_interval z),
        fun h ↦ absurd h.2 (not_mem_bot_interval _)⟩
    | coe t =>
      rw [boxProd_coe_coe]
      simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
        · have h := hlo (Fin.castAdd ny i)
          simpa only [nonemptyBoxProd, Fin.append_left] using (show _ ≤ vecProjX z i from h)
        · have h := hhi (Fin.castAdd ny i)
          simpa only [nonemptyBoxProd, Fin.append_left] using (show vecProjX z i ≤ _ from h)
        · have h := hlo (Fin.natAdd nx j)
          simpa only [nonemptyBoxProd, Fin.append_right] using (show _ ≤ vecProjY z j from h)
        · have h := hhi (Fin.natAdd nx j)
          simpa only [nonemptyBoxProd, Fin.append_right] using (show vecProjY z j ≤ _ from h)
      · rintro ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · refine Fin.addCases ?_ ?_ i
          · intro j
            change Fin.append s.fst t.fst (Fin.castAdd ny j) ≤ z (Fin.castAdd ny j)
            rw [Fin.append_left]
            exact hxlo j
          · intro j
            change Fin.append s.fst t.fst (Fin.natAdd nx j) ≤ z (Fin.natAdd nx j)
            rw [Fin.append_right]
            exact hylo j
        · refine Fin.addCases ?_ ?_ i
          · intro j
            change z (Fin.castAdd ny j) ≤ Fin.append s.snd t.snd (Fin.castAdd ny j)
            rw [Fin.append_left]
            exact hxhi j
          · intro j
            change z (Fin.natAdd nx j) ≤ Fin.append s.snd t.snd (Fin.natAdd nx j)
            rw [Fin.append_right]
            exact hyhi j

theorem mem_boxProd_append {nx ny : ℕ} {B_x : Interval (Fin nx → ℝ)}
    {B_y : Interval (Fin ny → ℝ)} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    Fin.append x y ∈ boxProd B_x B_y ↔ x ∈ B_x ∧ y ∈ B_y := by
  rw [mem_boxProd, vecProjX_append, vecProjY_append]

theorem boxProd_mono {nx ny : ℕ} {B_x₁ B_x₂ : Interval (Fin nx → ℝ)}
    {B_y₁ B_y₂ : Interval (Fin ny → ℝ)} (hx : B_x₁ ≤ B_x₂) (hy : B_y₁ ≤ B_y₂) :
    boxProd B_x₁ B_y₁ ≤ boxProd B_x₂ B_y₂ := by
  rw [← Interval.coe_subset_coe]
  intro z hz
  rw [SetLike.mem_coe, mem_boxProd] at hz ⊢
  exact ⟨Interval.coe_subset_coe.mpr hx hz.1, Interval.coe_subset_coe.mpr hy hz.2⟩

/-- Projection of a nonempty box in `ℝ^{nx + ny}` onto the first `nx` coordinates. -/
def nonemptyBoxProjX {nx ny : ℕ} (s : NonemptyInterval (Fin (nx + ny) → ℝ)) :
    NonemptyInterval (Fin nx → ℝ) :=
  ⟨(vecProjX s.fst, vecProjX s.snd), fun i ↦ s.fst_le_snd (Fin.castAdd ny i)⟩

/-- Projection of a nonempty box in `ℝ^{nx + ny}` onto the last `ny` coordinates. -/
def nonemptyBoxProjY {nx ny : ℕ} (s : NonemptyInterval (Fin (nx + ny) → ℝ)) :
    NonemptyInterval (Fin ny → ℝ) :=
  ⟨(vecProjY s.fst, vecProjY s.snd), fun j ↦ s.fst_le_snd (Fin.natAdd nx j)⟩

/-- Projection of a box in `ℝ^{nx + ny}` onto the first `nx` coordinates. -/
def boxProjX {nx ny : ℕ} (B : Interval (Fin (nx + ny) → ℝ)) : Interval (Fin nx → ℝ) :=
  B.recBotCoe ⊥ fun s ↦ (nonemptyBoxProjX s : Interval (Fin nx → ℝ))

/-- Projection of a box in `ℝ^{nx + ny}` onto the last `ny` coordinates. -/
def boxProjY {nx ny : ℕ} (B : Interval (Fin (nx + ny) → ℝ)) : Interval (Fin ny → ℝ) :=
  B.recBotCoe ⊥ fun s ↦ (nonemptyBoxProjY s : Interval (Fin ny → ℝ))

@[simp]
theorem boxProjX_bot {nx ny : ℕ} : boxProjX (nx := nx) (ny := ny) ⊥ = ⊥ := by
  rfl

@[simp]
theorem boxProjY_bot {nx ny : ℕ} : boxProjY (nx := nx) (ny := ny) ⊥ = ⊥ := by
  rfl

theorem boxProjX_coe {nx ny : ℕ} (s : NonemptyInterval (Fin (nx + ny) → ℝ)) :
    boxProjX (s : Interval (Fin (nx + ny) → ℝ)) =
      (nonemptyBoxProjX s : Interval (Fin nx → ℝ)) := by
  rfl

theorem boxProjY_coe {nx ny : ℕ} (s : NonemptyInterval (Fin (nx + ny) → ℝ)) :
    boxProjY (s : Interval (Fin (nx + ny) → ℝ)) =
      (nonemptyBoxProjY s : Interval (Fin ny → ℝ)) := by
  rfl

theorem vecProjX_mem_boxProjX {nx ny : ℕ} {B : Interval (Fin (nx + ny) → ℝ)}
    {z : Fin (nx + ny) → ℝ} (hz : z ∈ B) : vecProjX z ∈ boxProjX B := by
  cases B with
  | bot => exact absurd hz (not_mem_bot_interval z)
  | coe s =>
    rw [boxProjX_coe]
    simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hz ⊢
    exact ⟨fun i ↦ hz.1 (Fin.castAdd ny i), fun i ↦ hz.2 (Fin.castAdd ny i)⟩

theorem vecProjY_mem_boxProjY {nx ny : ℕ} {B : Interval (Fin (nx + ny) → ℝ)}
    {z : Fin (nx + ny) → ℝ} (hz : z ∈ B) : vecProjY z ∈ boxProjY B := by
  cases B with
  | bot => exact absurd hz (not_mem_bot_interval z)
  | coe s =>
    rw [boxProjY_coe]
    simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hz ⊢
    exact ⟨fun j ↦ hz.1 (Fin.natAdd nx j), fun j ↦ hz.2 (Fin.natAdd nx j)⟩

theorem boxProjX_mono {nx ny : ℕ} {B₁ B₂ : Interval (Fin (nx + ny) → ℝ)} (h : B₁ ≤ B₂) :
    boxProjX B₁ ≤ boxProjX B₂ := by
  cases B₁ with
  | bot => rw [boxProjX_bot]; exact bot_le
  | coe s₁ =>
    cases B₂ with
    | bot => exact absurd h (WithBot.not_coe_le_bot _)
    | coe s₂ =>
      rw [boxProjX_coe, boxProjX_coe]
      simp only [Interval.coe_le_coe, NonemptyInterval.le_def, Pi.le_def] at h ⊢
      exact ⟨fun i ↦ h.1 (Fin.castAdd ny i), fun i ↦ h.2 (Fin.castAdd ny i)⟩

theorem boxProjX_boxProd_pure {nx ny : ℕ} (B_x : Interval (Fin nx → ℝ)) (b : Fin ny → ℝ) :
    boxProjX (boxProd B_x (Interval.pure b)) = B_x := by
  cases B_x with
  | bot => rfl
  | coe s =>
    change ((nonemptyBoxProjX (nonemptyBoxProd s (NonemptyInterval.pure b))) :
      Interval (Fin nx → ℝ)) = (s : Interval (Fin nx → ℝ))
    apply Interval.coe_inj.mpr
    ext i <;> exact Fin.append_left _ _ i

/-- Any subbox `B ≤ B_x × {b}` equals `(boxProjX B) × {b}`. -/
theorem eq_boxProd_pure_of_le {nx ny : ℕ} {B : Interval (Fin (nx + ny) → ℝ)}
    {B_x : Interval (Fin nx → ℝ)} {b : Fin ny → ℝ}
    (hle : B ≤ boxProd B_x (Interval.pure b)) :
    B = boxProd (boxProjX B) (Interval.pure b) := by
  apply SetLike.coe_injective
  ext z
  simp only [SetLike.mem_coe]
  constructor
  · intro hz
    have hzprod := Interval.coe_subset_coe.mpr hle hz
    rw [SetLike.mem_coe, mem_boxProd, Interval.mem_pure] at hzprod
    rw [mem_boxProd, Interval.mem_pure]
    exact ⟨vecProjX_mem_boxProjX hz, hzprod.2⟩
  · intro hz
    rw [mem_boxProd, Interval.mem_pure] at hz
    cases B with
    | bot =>
      rw [boxProjX_bot] at hz
      exact absurd hz.1 (not_mem_bot_interval _)
    | coe s =>
      have hs : s.fst ≤ s.snd := s.fst_le_snd
      have hlo : vecProjY s.fst = b := by
        have hmem : s.fst ∈ (s : Interval (Fin (nx + ny) → ℝ)) := ⟨le_rfl, hs⟩
        have hp := Interval.coe_subset_coe.mpr hle hmem
        rw [SetLike.mem_coe, mem_boxProd, Interval.mem_pure] at hp
        exact hp.2
      have hhi : vecProjY s.snd = b := by
        have hmem : s.snd ∈ (s : Interval (Fin (nx + ny) → ℝ)) := ⟨hs, le_rfl⟩
        have hp := Interval.coe_subset_coe.mpr hle hmem
        rw [SetLike.mem_coe, mem_boxProd, Interval.mem_pure] at hp
        exact hp.2
      rw [boxProjX_coe] at hz
      simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hz ⊢
      constructor
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; exact hz.1.1 j
        · intro j
          have h1 : s.fst (Fin.natAdd nx j) = b j := congrFun hlo j
          have h2 : z (Fin.natAdd nx j) = b j := congrFun hz.2 j
          change s.fst (Fin.natAdd nx j) ≤ z (Fin.natAdd nx j)
          rw [h1, h2]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; exact hz.1.2 j
        · intro j
          have h1 : s.snd (Fin.natAdd nx j) = b j := congrFun hhi j
          have h2 : z (Fin.natAdd nx j) = b j := congrFun hz.2 j
          change z (Fin.natAdd nx j) ≤ s.snd (Fin.natAdd nx j)
          rw [h1, h2]

/-! ### Box width / `ℓ∞` norm `‖B‖` and midpoint -/

/-- Maximum coordinate width (`ℓ∞` diameter) `‖B‖` of a closed box `B : Interval (Fin n → ℝ)`. -/
noncomputable def boxNorm {n : ℕ} (B : Interval (Fin n → ℝ)) : ℝ :=
  B.recBotCoe 0 fun s ↦ ‖s.snd - s.fst‖

@[simp]
theorem boxNorm_bot {n : ℕ} : boxNorm (⊥ : Interval (Fin n → ℝ)) = 0 := by
  rfl

theorem boxNorm_coe {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) :
    boxNorm (s : Interval (Fin n → ℝ)) = ‖s.snd - s.fst‖ := by
  rfl

@[simp]
theorem boxNorm_pure {n : ℕ} (a : Fin n → ℝ) : boxNorm (Interval.pure a) = 0 := by
  change ‖a - a‖ = 0
  simp

theorem boxNorm_nonneg {n : ℕ} (B : Interval (Fin n → ℝ)) : 0 ≤ boxNorm B := by
  cases B with
  | bot => exact le_rfl
  | coe s => rw [boxNorm_coe]; exact norm_nonneg _

theorem coord_sub_le_boxNorm {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (i : Fin n) :
    s.snd i - s.fst i ≤ boxNorm (s : Interval (Fin n → ℝ)) := by
  rw [boxNorm_coe]
  have h1 : ‖(s.snd - s.fst) i‖ ≤ ‖s.snd - s.fst‖ := norm_le_pi_norm (s.snd - s.fst) i
  have hnonneg : 0 ≤ s.snd i - s.fst i := sub_nonneg.mpr (s.fst_le_snd i)
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg] using h1

theorem boxNorm_le_iff {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    boxNorm (s : Interval (Fin n → ℝ)) ≤ r ↔ ∀ i : Fin n, s.snd i - s.fst i ≤ r := by
  rw [boxNorm_coe, pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun i ↦ ?_
  have hnonneg : 0 ≤ s.snd i - s.fst i := sub_nonneg.mpr (s.fst_le_snd i)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg]

theorem boxNorm_mono {n : ℕ} {B₁ B₂ : Interval (Fin n → ℝ)} (h : B₁ ≤ B₂) :
    boxNorm B₁ ≤ boxNorm B₂ := by
  cases B₁ with
  | bot => rw [boxNorm_bot]; exact boxNorm_nonneg B₂
  | coe s₁ =>
    cases B₂ with
    | bot => exact absurd h (WithBot.not_coe_le_bot _)
    | coe s₂ =>
      simp only [Interval.coe_le_coe, NonemptyInterval.le_def, Pi.le_def] at h
      rw [boxNorm_le_iff s₁ (boxNorm_nonneg (s₂ : Interval (Fin n → ℝ)))]
      intro i
      have hi := coord_sub_le_boxNorm s₂ i
      linarith [h.1 i, h.2 i]

theorem norm_sub_le_boxNorm {n : ℕ} {B : Interval (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ B) (hy : y ∈ B) :
    ‖x - y‖ ≤ boxNorm B := by
  cases B with
  | bot => exact absurd hx (not_mem_bot_interval x)
  | coe s =>
    simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hx hy
    rw [pi_norm_le_iff_of_nonneg (boxNorm_nonneg (s : Interval (Fin n → ℝ)))]
    intro i
    have hi := coord_sub_le_boxNorm s i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1 i, hx.2 i, hy.1 i, hy.2 i]

theorem dist_le_boxNorm {n : ℕ} {B : Interval (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ B) (hy : y ∈ B) :
    dist x y ≤ boxNorm B := by
  rw [dist_eq_norm]
  exact norm_sub_le_boxNorm hx hy

/-- For every closed box `B`, `boxNorm B` equals the `ℓ∞` metric diameter `Metric.diam B`. -/
theorem boxNorm_eq_diam {n : ℕ} (B : Interval (Fin n → ℝ)) :
    boxNorm B = Metric.diam (B : Set (Fin n → ℝ)) := by
  cases B with
  | bot => simp [boxNorm_bot]
  | coe s =>
    apply le_antisymm
    · have hlo : s.fst ∈ ((s : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) := ⟨le_rfl, s.fst_le_snd⟩
      have hhi : s.snd ∈ ((s : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) := ⟨s.fst_le_snd, le_rfl⟩
      have hbd : Bornology.IsBounded ((s : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
        (isCompact_box (s : Interval (Fin n → ℝ))).isBounded
      have hd : dist s.snd s.fst ≤ Metric.diam ((s : Interval (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
        Metric.dist_le_diam_of_mem hbd hhi hlo
      rw [boxNorm_coe, ← dist_eq_norm]
      exact hd
    · refine Metric.diam_le_of_forall_dist_le (boxNorm_nonneg (s : Interval (Fin n → ℝ)))
        fun x hx y hy ↦ ?_
      exact dist_le_boxNorm hx hy

theorem boxNorm_boxProd_pure {nx ny : ℕ} (B_x : Interval (Fin nx → ℝ)) (b : Fin ny → ℝ) :
    boxNorm (boxProd B_x (Interval.pure b)) = boxNorm B_x := by
  cases B_x with
  | bot => simp only [boxProd_bot_left, boxNorm_bot]
  | coe s =>
    change boxNorm (nonemptyBoxProd s (NonemptyInterval.pure b) :
      Interval (Fin (nx + ny) → ℝ)) = boxNorm (s : Interval (Fin nx → ℝ))
    apply le_antisymm
    · rw [boxNorm_le_iff _ (boxNorm_nonneg (s : Interval (Fin nx → ℝ)))]
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        change Fin.append s.snd b (Fin.castAdd ny j) - Fin.append s.fst b (Fin.castAdd ny j) ≤ _
        rw [Fin.append_left, Fin.append_left]
        exact coord_sub_le_boxNorm s j
      · intro j
        change Fin.append s.snd b (Fin.natAdd nx j) - Fin.append s.fst b (Fin.natAdd nx j) ≤ _
        rw [Fin.append_right, Fin.append_right, sub_self]
        exact boxNorm_nonneg (s : Interval (Fin nx → ℝ))
    · rw [boxNorm_le_iff s (boxNorm_nonneg _)]
      intro j
      have h := coord_sub_le_boxNorm (nonemptyBoxProd s (NonemptyInterval.pure b))
        (Fin.castAdd ny j)
      simpa only [nonemptyBoxProd, Fin.append_left] using h

/-- Midpoint of a nonempty closed box `s`. -/
noncomputable def boxMid {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ (s.fst i + s.snd i) / 2

theorem boxMid_mem {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) :
    boxMid s ∈ (s : Interval (Fin n → ℝ)) := by
  simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def, boxMid]
  exact ⟨fun i ↦ by linarith [s.fst_le_snd i], fun i ↦ by linarith [s.fst_le_snd i]⟩

theorem norm_sub_boxMid_le {n : ℕ} (s : NonemptyInterval (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ (s : Interval (Fin n → ℝ))) :
    ‖x - boxMid s‖ ≤ boxNorm (s : Interval (Fin n → ℝ)) / 2 := by
  simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hx
  have hnonneg : 0 ≤ boxNorm (s : Interval (Fin n → ℝ)) / 2 := by
    linarith [boxNorm_nonneg (s : Interval (Fin n → ℝ))]
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro i
  have hi := coord_sub_le_boxNorm s i
  rw [Pi.sub_apply, boxMid, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1 i, hx.2 i]

theorem dist_boxMid_le {n : ℕ} (s : NonemptyInterval (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ (s : Interval (Fin n → ℝ))) :
    dist x (boxMid s) ≤ boxNorm (s : Interval (Fin n → ℝ)) / 2 := by
  rw [dist_eq_norm]
  exact norm_sub_boxMid_le s hx

/-! ### Coordinate bisection (`Branch`) and exact termination measure for Algorithm 1 -/

/-- Left half of a nonempty box `s` after bisecting coordinate `k` at its midpoint. -/
noncomputable def bisectLeft {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (k : Fin n) :
    NonemptyInterval (Fin n → ℝ) :=
  ⟨(s.fst, Function.update s.snd k ((s.fst k + s.snd k) / 2)), by
    intro i
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; linarith [s.fst_le_snd i]
    · simp only [Function.update_of_ne hi]; exact s.fst_le_snd i⟩

/-- Right half of a nonempty box `s` after bisecting coordinate `k` at its midpoint. -/
noncomputable def bisectRight {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (k : Fin n) :
    NonemptyInterval (Fin n → ℝ) :=
  ⟨(Function.update s.fst k ((s.fst k + s.snd k) / 2), s.snd), by
    intro i
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; linarith [s.fst_le_snd i]
    · simp only [Function.update_of_ne hi]; exact s.fst_le_snd i⟩

theorem bisectLeft_le {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (k : Fin n) :
    bisectLeft s k ≤ s := by
  refine ⟨le_rfl, fun i ↦ ?_⟩
  by_cases hi : i = k
  · subst hi; simp only [bisectLeft, Function.update_self]; linarith [s.fst_le_snd i]
  · simp only [bisectLeft, Function.update_of_ne hi, le_rfl]

theorem bisectRight_le {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (k : Fin n) :
    bisectRight s k ≤ s := by
  refine ⟨fun i ↦ ?_, le_rfl⟩
  by_cases hi : i = k
  · subst hi; simp only [bisectRight, Function.update_self]; linarith [s.fst_le_snd i]
  · simp only [bisectRight, Function.update_of_ne hi, le_rfl]

theorem mem_bisect_left_or_right {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) (k : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ (s : Interval (Fin n → ℝ))) :
    x ∈ (bisectLeft s k : Interval (Fin n → ℝ)) ∨
      x ∈ (bisectRight s k : Interval (Fin n → ℝ)) := by
  simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def, Pi.le_def] at hx ⊢
  rcases le_total (x k) ((s.fst k + s.snd k) / 2) with hle | hge
  · left
    refine ⟨hx.1, fun i ↦ ?_⟩
    by_cases hi : i = k
    · subst hi; simpa only [bisectLeft, Function.update_self] using hle
    · simp only [bisectLeft, Function.update_of_ne hi]; exact hx.2 i
  · right
    refine ⟨fun i ↦ ?_, hx.2⟩
    by_cases hi : i = k
    · subst hi; simpa only [bisectRight, Function.update_self] using hge
    · simp only [bisectRight, Function.update_of_ne hi]; exact hx.1 i

/-- If `boxNorm s > η` for `η > 0`, some coordinate of `s` has width strictly greater than `η`. -/
theorem exists_coord_width_gt {n : ℕ} (s : NonemptyInterval (Fin n → ℝ)) {η : ℝ}
    (hη : 0 < η) (hgt : η < boxNorm (s : Interval (Fin n → ℝ))) :
    ∃ k : Fin n, η < s.snd k - s.fst k := by
  by_contra h
  push Not at h
  have hle : boxNorm (s : Interval (Fin n → ℝ)) ≤ η := (boxNorm_le_iff s (le_of_lt hη)).mpr h
  linarith

/-- Branching operator (`Branch` in Algorithm 1, `main.tex:272, 294-296`): picks a coordinate
whose width exceeds `η` and splits its interval in half, returning two subboxes. -/
noncomputable def branchBox {n : ℕ} (B : Interval (Fin n → ℝ)) (η : ℝ) :
    Interval (Fin n → ℝ) × Interval (Fin n → ℝ) := by
  classical
  exact B.recBotCoe (⊥, ⊥) fun s ↦
    if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
      let k := (exists_coord_width_gt s h.1 h.2).choose
      ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
    else
      (s, ⊥)

theorem branchBox_fst_le {n : ℕ} (B : Interval (Fin n → ℝ)) (η : ℝ) :
    (branchBox B η).1 ≤ B := by
  classical
  cases B with
  | bot => exact le_rfl
  | coe s =>
    change (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
      let k := (exists_coord_width_gt s h.1 h.2).choose
      ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
    else (s, ⊥)).1 ≤ (s : Interval (Fin n → ℝ))
    split_ifs with h
    · exact Interval.coe_le_coe.mpr (bisectLeft_le s _)
    · exact le_rfl

theorem branchBox_snd_le {n : ℕ} (B : Interval (Fin n → ℝ)) (η : ℝ) :
    (branchBox B η).2 ≤ B := by
  classical
  cases B with
  | bot => exact le_rfl
  | coe s =>
    change (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
      let k := (exists_coord_width_gt s h.1 h.2).choose
      ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
    else (s, ⊥)).2 ≤ (s : Interval (Fin n → ℝ))
    split_ifs with h
    · exact Interval.coe_le_coe.mpr (bisectRight_le s _)
    · exact bot_le

theorem mem_branchBox {n : ℕ} {B : Interval (Fin n → ℝ)} {η : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ B) :
    x ∈ (branchBox B η).1 ∨ x ∈ (branchBox B η).2 := by
  classical
  cases B with
  | bot => exact absurd hx (not_mem_bot_interval x)
  | coe s =>
    change x ∈ (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
      let k := (exists_coord_width_gt s h.1 h.2).choose
      ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
    else (s, ⊥)).1 ∨
      x ∈ (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
      let k := (exists_coord_width_gt s h.1 h.2).choose
      ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
    else (s, ⊥)).2
    split_ifs with h
    · exact mem_bisect_left_or_right s _ hx
    · exact Or.inl hx

private theorem exists_pow_two_mul_ge (w : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, w ≤ (2 : ℝ) ^ k * η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (w / η)
  refine ⟨m, ?_⟩
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h1 : w / η ≤ (2 : ℝ) ^ m := le_trans (le_of_lt hm) hpow
  exact (div_le_iff₀ hη).mp h1

/-- Minimum number of coordinate halvings needed for a width `w` to fall to `≤ η`. -/
noncomputable def coordHalvings (w η : ℝ) : ℕ := by
  classical
  exact if h : 0 < η then Nat.find (exists_pow_two_mul_ge w h) else 0

private theorem coordHalvings_spec {w η : ℝ} (hη : 0 < η) :
    w ≤ (2 : ℝ) ^ coordHalvings w η * η := by
  classical
  simp only [coordHalvings, dite_eq_left hη]
  exact Nat.find_spec (exists_pow_two_mul_ge w hη)

private theorem coordHalvings_le {w η : ℝ} (hη : 0 < η) {k : ℕ} (hk : w ≤ (2 : ℝ) ^ k * η) :
    coordHalvings w η ≤ k := by
  classical
  simp only [coordHalvings, dite_eq_left hη]
  exact Nat.find_min' (exists_pow_two_mul_ge w hη) hk

private theorem coordHalvings_mono {w₁ w₂ η : ℝ} (hle : w₁ ≤ w₂) :
    coordHalvings w₁ η ≤ coordHalvings w₂ η := by
  by_cases hη : 0 < η
  · exact coordHalvings_le hη (le_trans hle (coordHalvings_spec hη))
  · classical simp [coordHalvings, dite_eq_right hη]

private theorem coordHalvings_half_lt {w η : ℝ} (hη : 0 < η) (hgt : η < w) :
    coordHalvings (w / 2) η < coordHalvings w η := by
  have hpos : 0 < coordHalvings w η := by
    by_contra h0
    have hz : coordHalvings w η = 0 := Nat.eq_zero_of_not_pos h0
    have hsp := coordHalvings_spec (w := w) hη
    rw [hz, pow_zero, one_mul] at hsp
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hsp := coordHalvings_spec (w := w) hη
  rw [hm, pow_succ] at hsp
  have hhalf : w / 2 ≤ (2 : ℝ) ^ m * η := by linarith
  have hle := coordHalvings_le hη hhalf
  omega

/-- Total remaining coordinate halvings for a box `B` relative to precision threshold `η`. -/
noncomputable def boxMeasure {n : ℕ} (η : ℝ) (B : Interval (Fin n → ℝ)) : ℕ :=
  B.recBotCoe 0 fun s ↦ ∑ i : Fin n, coordHalvings (s.snd i - s.fst i) η

theorem boxMeasure_coe {n : ℕ} (η : ℝ) (s : NonemptyInterval (Fin n → ℝ)) :
    boxMeasure η (s : Interval (Fin n → ℝ)) =
      ∑ i : Fin n, coordHalvings (s.snd i - s.fst i) η := by
  rfl

theorem boxMeasure_mono {n : ℕ} {η : ℝ} {B₁ B₂ : Interval (Fin n → ℝ)} (h : B₁ ≤ B₂) :
    boxMeasure η B₁ ≤ boxMeasure η B₂ := by
  cases B₁ with
  | bot => exact Nat.zero_le _
  | coe s₁ =>
    cases B₂ with
    | bot => exact absurd h (WithBot.not_coe_le_bot _)
    | coe s₂ =>
      rw [boxMeasure_coe, boxMeasure_coe]
      simp only [Interval.coe_le_coe, NonemptyInterval.le_def, Pi.le_def] at h
      refine Finset.sum_le_sum fun i _ ↦ coordHalvings_mono ?_
      linarith [h.1 i, h.2 i]

private theorem boxMeasure_bisectLeft_lt {n : ℕ} (s : NonemptyInterval (Fin n → ℝ))
    {η : ℝ} (hη : 0 < η) {k : Fin n} (hk : η < s.snd k - s.fst k) :
    boxMeasure η (bisectLeft s k : Interval (Fin n → ℝ)) <
      boxMeasure η (s : Interval (Fin n → ℝ)) := by
  rw [boxMeasure_coe, boxMeasure_coe]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · by_cases hi : i = k
    · subst hi
      simp only [bisectLeft, Function.update_self]
      have hw : (s.fst i + s.snd i) / 2 - s.fst i = (s.snd i - s.fst i) / 2 := by ring
      rw [hw]
      exact le_of_lt (coordHalvings_half_lt hη hk)
    · simp only [bisectLeft, Function.update_of_ne hi, le_rfl]
  · simp only [bisectLeft, Function.update_self]
    have hw : (s.fst k + s.snd k) / 2 - s.fst k = (s.snd k - s.fst k) / 2 := by ring
    rw [hw]
    exact coordHalvings_half_lt hη hk

private theorem boxMeasure_bisectRight_lt {n : ℕ} (s : NonemptyInterval (Fin n → ℝ))
    {η : ℝ} (hη : 0 < η) {k : Fin n} (hk : η < s.snd k - s.fst k) :
    boxMeasure η (bisectRight s k : Interval (Fin n → ℝ)) <
      boxMeasure η (s : Interval (Fin n → ℝ)) := by
  rw [boxMeasure_coe, boxMeasure_coe]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · by_cases hi : i = k
    · subst hi
      simp only [bisectRight, Function.update_self]
      have hw : s.snd i - (s.fst i + s.snd i) / 2 = (s.snd i - s.fst i) / 2 := by ring
      rw [hw]
      exact le_of_lt (coordHalvings_half_lt hη hk)
    · simp only [bisectRight, Function.update_of_ne hi, le_rfl]
  · simp only [bisectRight, Function.update_self]
    have hw : s.snd k - (s.fst k + s.snd k) / 2 = (s.snd k - s.fst k) / 2 := by ring
    rw [hw]
    exact coordHalvings_half_lt hη hk

theorem boxMeasure_branch_fst_lt {n : ℕ} {B : Interval (Fin n → ℝ)} {η : ℝ}
    (hη : 0 < η) (hgt : η < boxNorm B) :
    boxMeasure η (branchBox B η).1 < boxMeasure η B := by
  classical
  cases B with
  | bot => rw [boxNorm_bot] at hgt; linarith
  | coe s =>
    have hcond : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) := ⟨hη, hgt⟩
    have hbr : (branchBox (s : Interval (Fin n → ℝ)) η).1 =
        (bisectLeft s (exists_coord_width_gt s hη hgt).choose : Interval (Fin n → ℝ)) := by
      change (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
        let k := (exists_coord_width_gt s h.1 h.2).choose
        ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
      else (s, ⊥)).1 = _
      rw [dite_eq_left hcond]
    rw [hbr]
    exact boxMeasure_bisectLeft_lt s hη (exists_coord_width_gt s hη hgt).choose_spec

theorem boxMeasure_branch_snd_lt {n : ℕ} {B : Interval (Fin n → ℝ)} {η : ℝ}
    (hη : 0 < η) (hgt : η < boxNorm B) :
    boxMeasure η (branchBox B η).2 < boxMeasure η B := by
  classical
  cases B with
  | bot => rw [boxNorm_bot] at hgt; linarith
  | coe s =>
    have hcond : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) := ⟨hη, hgt⟩
    have hbr : (branchBox (s : Interval (Fin n → ℝ)) η).2 =
        (bisectRight s (exists_coord_width_gt s hη hgt).choose : Interval (Fin n → ℝ)) := by
      change (if h : 0 < η ∧ η < boxNorm (s : Interval (Fin n → ℝ)) then
        let k := (exists_coord_width_gt s h.1 h.2).choose
        ((bisectLeft s k : Interval (Fin n → ℝ)), (bisectRight s k : Interval (Fin n → ℝ)))
      else (s, ⊥)).2 = _
      rw [dite_eq_left hcond]
    rw [hbr]
    exact boxMeasure_bisectRight_lt s hη (exists_coord_width_gt s hη hgt).choose_spec

/-- Exact natural-number termination measure `∑_{B ∈ S} 3^{boxMeasure η B}` for Algorithm 1's
branch-and-prune stack `S`. -/
noncomputable def stackMeasure {n : ℕ} (η : ℝ) (S : List (Interval (Fin n → ℝ))) : ℕ :=
  (S.map fun B ↦ 3 ^ boxMeasure η B).sum

/-- Dropping the head box from the stack strictly decreases `stackMeasure`. -/
theorem stackMeasure_tail_lt {n : ℕ} (η : ℝ) (B : Interval (Fin n → ℝ))
    (S : List (Interval (Fin n → ℝ))) :
    stackMeasure η S < stackMeasure η (B :: S) := by
  simp only [stackMeasure, List.map_cons, List.sum_cons]
  have hpos : 0 < 3 ^ boxMeasure η B := Nat.pow_pos (by decide : 0 < 3)
  omega

/-- Replacing `B` on the stack with the two branches of `B' ≤ B` (with `boxNorm B' > η > 0`)
strictly decreases `stackMeasure`. -/
theorem stackMeasure_branch_lt {n : ℕ} {η : ℝ} (hη : 0 < η)
    {B B' : Interval (Fin n → ℝ)} (hle : B' ≤ B) (hgt : η < boxNorm B')
    (S : List (Interval (Fin n → ℝ))) :
    stackMeasure η ((branchBox B' η).1 :: (branchBox B' η).2 :: S) <
      stackMeasure η (B :: S) := by
  simp only [stackMeasure, List.map_cons, List.sum_cons]
  have hm : boxMeasure η B' ≤ boxMeasure η B := boxMeasure_mono hle
  have h1 : boxMeasure η (branchBox B' η).1 < boxMeasure η B :=
    lt_of_lt_of_le (boxMeasure_branch_fst_lt hη hgt) hm
  have h2 : boxMeasure η (branchBox B' η).2 < boxMeasure η B :=
    lt_of_lt_of_le (boxMeasure_branch_snd_lt hη hgt) hm
  have hp1 : 3 ^ boxMeasure η (branchBox B' η).1 ≤ 3 ^ (boxMeasure η B - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_sub_one_of_lt h1)
  have hp2 : 3 ^ boxMeasure η (branchBox B' η).2 ≤ 3 ^ (boxMeasure η B - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_sub_one_of_lt h2)
  have hpos : 0 < boxMeasure η B := Nat.pos_of_ne_zero (by omega)
  have hpow : 3 ^ boxMeasure η B = 3 ^ (boxMeasure η B - 1) * 3 := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
  have hpos3 : 0 < 3 ^ (boxMeasure η B - 1) := Nat.pow_pos (by decide : 0 < 3)
  omega

end Papers.arxiv_1807_08137
