module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.PyramidStatistics
public import Papers.arxiv_1810_03699.Transform

import Mathlib.Tactic.FinCases

/-!
# Infinite Two-Ended Row Pyramid $R_\infty$ (Section 3.3)

This module formalizes the genuine stone-subset combinatorial model of the two-ended infinite row
pyramid $R_\infty$ from Section 3.3 (`lines 398–458`) of Grace Zhang, *"Stable Cluster Variables"*
(`arXiv:1810.03699v1`), together with simple partitions, the end-count bijection `simpleEquiv`,
Example 3.12, the line 426 counterexample witness, and the limit partition generating series
`kroneckerLimitS` ($S$).

## Main declarations

- `Papers.arxiv_1810_03699.InfRowPyramidPartition`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.HasNoExposedBlack`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.IsConsecutiveWhite`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.IsSimple`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.remainingWhite`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.remainingBlack`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.ofEnds`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.simpleEquiv`,
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.infRowOfFin`, and
  `Papers.arxiv_1810_03699.InfRowPyramidPartition.infRowOfFin_spec`
- `Papers.arxiv_1810_03699.nonSimpleInfRowExposed` and
  `Papers.arxiv_1810_03699.nonSimpleInfRowExposed_properties`
- `Papers.arxiv_1810_03699.exampleInfRow12`,
  `Papers.arxiv_1810_03699.exampleInfRow12_weight`,
  `Papers.arxiv_1810_03699.infRowSimpleDeg`,
  `Papers.arxiv_1810_03699.kroneckerLimitS`, and
  `Papers.arxiv_1810_03699.coeff_kroneckerLimitS`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 3.3 (`lines 398–458`, $R_\infty$, Example 3.12, and Definition 3.13 of $S$):
    `Papers.arxiv_1810_03699.InfRowPyramidPartition`,
    `Papers.arxiv_1810_03699.InfRowPyramidPartition.simpleEquiv`,
    `Papers.arxiv_1810_03699.exampleInfRow12`,
    `Papers.arxiv_1810_03699.kroneckerLimitS`,
    `Papers.arxiv_1810_03699.coeff_kroneckerLimitS`.

## Formalization notes

- Section 3.3 (`line 426`) remarks for a general partition $P$ of $R_\infty$ that the count of
  non-removed white stones equals the count of non-removed black stones; this equality holds if and
  only if $P$ is simple, as witnessed by `Papers.arxiv_1810_03699.nonSimpleInfRowExposed`.
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

/-- A stable partition of the two-ended infinite row pyramid `R_∞` (`Bool × ℕ`, where `(false, n)`
is distance `n` from the left end and `(true, n)` is distance `n` from the right end), removing
infinitely many stones so that only finitely many white and black stones remain. -/
@[ext]
structure InfRowPyramidPartition where
  /-- Removed white stones on the top layer `Bool × ℕ`. -/
  whiteRemoved : Set (Bool × ℕ)
  /-- Removed black stones on the bottom layer `Bool × ℕ`. -/
  blackRemoved : Set (Bool × ℕ)
  /-- Downward stability: removing black stone `(b, n)` requires supporting white stones `(b, n)`
  and `(b, n + 1)` to be removed. -/
  is_stable : ∀ p ∈ blackRemoved, p ∈ whiteRemoved ∧ (p.1, p.2 + 1) ∈ whiteRemoved
  /-- Only finitely many white stones remain unremoved. -/
  finite_whiteRemaining : whiteRemovedᶜ.Finite
  /-- Only finitely many black stones remain unremoved. -/
  finite_blackRemaining : blackRemovedᶜ.Finite

namespace InfRowPyramidPartition

/-- Every partition of `R_∞` removes infinitely many white stones. -/
theorem whiteRemoved_infinite (P : InfRowPyramidPartition) : P.whiteRemoved.Infinite := by
  intro h
  exact Set.infinite_univ (by
    simpa only [Set.union_compl_self] using h.union P.finite_whiteRemaining)

/-- Every partition of `R_∞` removes infinitely many black stones. -/
theorem blackRemoved_infinite (P : InfRowPyramidPartition) : P.blackRemoved.Infinite := by
  intro h
  exact Set.infinite_univ (by
    simpa only [Set.union_compl_self] using h.union P.finite_blackRemaining)

/-- A partition of `R_∞` has **no exposed black stones** if every black stone whose two supporting
white stones are removed is itself removed. -/
def HasNoExposedBlack (P : InfRowPyramidPartition) : Prop :=
  ∀ p : Bool × ℕ, p ∈ P.whiteRemoved → (p.1, p.2 + 1) ∈ P.whiteRemoved → p ∈ P.blackRemoved

theorem hasNoExposedBlack_def (P : InfRowPyramidPartition) :
    P.HasNoExposedBlack =
      (∀ p : Bool × ℕ, p ∈ P.whiteRemoved → (p.1, p.2 + 1) ∈ P.whiteRemoved →
        p ∈ P.blackRemoved) := by rfl

@[simp, grind =] theorem hasNoExposedBlack_iff (P : InfRowPyramidPartition) :
    P.HasNoExposedBlack ↔
      ∀ p : Bool × ℕ, p ∈ P.whiteRemoved → (p.1, p.2 + 1) ∈ P.whiteRemoved →
        p ∈ P.blackRemoved := Iff.rfl

/-- A partition of `R_∞` has **consecutive removed white stones** if `whiteRemoved` consists of a
single central infinite block leaving `[0, l)` on the left and `[0, r)` on the right. -/
def IsConsecutiveWhite (P : InfRowPyramidPartition) : Prop :=
  ∃ l r : ℕ, ∀ b n, (b, n) ∈ P.whiteRemoved ↔ (if b then r else l) ≤ n

theorem isConsecutiveWhite_def (P : InfRowPyramidPartition) :
    P.IsConsecutiveWhite =
      ∃ l r : ℕ, ∀ b n, (b, n) ∈ P.whiteRemoved ↔ (if b then r else l) ≤ n := by rfl

@[simp, grind =] theorem isConsecutiveWhite_iff (P : InfRowPyramidPartition) :
    P.IsConsecutiveWhite ↔
      ∃ l r : ℕ, ∀ b n, (b, n) ∈ P.whiteRemoved ↔ (if b then r else l) ≤ n := Iff.rfl

/-- A partition of `R_∞` is **simple** if its removed white stones form one consecutive central
block and no exposed black stones remain. -/
def IsSimple (P : InfRowPyramidPartition) : Prop :=
  P.IsConsecutiveWhite ∧ P.HasNoExposedBlack

theorem isSimple_def (P : InfRowPyramidPartition) :
    P.IsSimple = (P.IsConsecutiveWhite ∧ P.HasNoExposedBlack) := by rfl

@[simp, grind =] theorem isSimple_iff (P : InfRowPyramidPartition) :
    P.IsSimple ↔ P.IsConsecutiveWhite ∧ P.HasNoExposedBlack := Iff.rfl

/-- Number of non-removed white stones remaining in `P`. -/
noncomputable def remainingWhite (P : InfRowPyramidPartition) : ℕ :=
  P.finite_whiteRemaining.toFinset.card

theorem remainingWhite_def (P : InfRowPyramidPartition) :
    P.remainingWhite = P.finite_whiteRemaining.toFinset.card := by rfl

/-- Number of non-removed black stones remaining in `P`. -/
noncomputable def remainingBlack (P : InfRowPyramidPartition) : ℕ :=
  P.finite_blackRemaining.toFinset.card

theorem remainingBlack_def (P : InfRowPyramidPartition) :
    P.remainingBlack = P.finite_blackRemaining.toFinset.card := by rfl

/-- Number of non-removed white stones remaining on the left end (`b = false`). -/
noncomputable def leftRemaining (P : InfRowPyramidPartition) : ℕ :=
  (P.finite_whiteRemaining.toFinset.filter fun p ↦ p.1 = false).card

theorem leftRemaining_def (P : InfRowPyramidPartition) :
    P.leftRemaining = (P.finite_whiteRemaining.toFinset.filter fun p ↦ p.1 = false).card := by rfl

/-- Number of non-removed white stones remaining on the right end (`b = true`). -/
noncomputable def rightRemaining (P : InfRowPyramidPartition) : ℕ :=
  (P.finite_whiteRemaining.toFinset.filter fun p ↦ p.1 = true).card

theorem rightRemaining_def (P : InfRowPyramidPartition) :
    P.rightRemaining = (P.finite_whiteRemaining.toFinset.filter fun p ↦ p.1 = true).card := by rfl

/-- Left and right remaining white stone counts sum to `remainingWhite`. -/
theorem leftRemaining_add_rightRemaining (P : InfRowPyramidPartition) :
    P.leftRemaining + P.rightRemaining = P.remainingWhite := by
  have hfilter : P.finite_whiteRemaining.toFinset.filter (fun p ↦ p.1 = true) =
      P.finite_whiteRemaining.toFinset.filter (fun p ↦ ¬ p.1 = false) := by
    ext p; cases p.1 <;> simp
  rw [leftRemaining_def, rightRemaining_def, remainingWhite_def, hfilter]
  exact Finset.card_filter_add_card_filter_not _

/-- Weight `y₀ ^ (remainingWhite + 1) * y₁ ^ remainingBlack` of a partition of `R_∞`. -/
noncomputable def weight {R : Type*} [CommSemiring R] (P : InfRowPyramidPartition)
    (y₀ y₁ : R) : R :=
  y₀ ^ (P.remainingWhite + 1) * y₁ ^ P.remainingBlack

theorem weight_def {R : Type*} [CommSemiring R] (P : InfRowPyramidPartition) (y₀ y₁ : R) :
    P.weight y₀ y₁ = y₀ ^ (P.remainingWhite + 1) * y₁ ^ P.remainingBlack := by rfl

private lemma whiteRemaining_subset_blackRemaining (P : InfRowPyramidPartition) :
    P.finite_whiteRemaining.toFinset ⊆ P.finite_blackRemaining.toFinset := by
  intro p hp
  rw [Set.Finite.mem_toFinset, Set.mem_compl_iff] at hp ⊢
  exact fun hb ↦ hp (P.is_stable p hb).1

/-- In every partition of `R_∞`, at most as many white stones remain as black stones. -/
theorem remainingWhite_le_remainingBlack (P : InfRowPyramidPartition) :
    P.remainingWhite ≤ P.remainingBlack :=
  Finset.card_le_card (whiteRemaining_subset_blackRemaining P)

private def mkFalseEmb : ℕ ↪ Bool × ℕ :=
  ⟨fun n ↦ (false, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private def mkTrueEmb : ℕ ↪ Bool × ℕ :=
  ⟨fun n ↦ (true, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩

@[simp] private lemma mkFalseEmb_apply (n : ℕ) : mkFalseEmb n = (false, n) := rfl
@[simp] private lemma mkTrueEmb_apply (n : ℕ) : mkTrueEmb n = (true, n) := rfl

private def endsFinset (l r : ℕ) : Finset (Bool × ℕ) :=
  (Finset.range l).map mkFalseEmb ∪ (Finset.range r).map mkTrueEmb

private lemma mem_endsFinset_iff (l r : ℕ) (p : Bool × ℕ) :
    p ∈ endsFinset l r ↔ p.2 < if p.1 then r else l := by
  rcases p with ⟨b, n⟩
  simp only [endsFinset, Finset.mem_union, Finset.mem_map, Finset.mem_range, mkFalseEmb_apply,
    mkTrueEmb_apply, Prod.mk.injEq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨?_, fun hn ↦ Or.inl ⟨n, hn, rfl⟩⟩
    rintro (⟨a, ha, h⟩ | ⟨_, _, h, _⟩)
    · exact h ▸ ha
    · exact Bool.noConfusion h
  · simp only [↓reduceIte, true_and]
    refine ⟨?_, fun hn ↦ Or.inr ⟨n, hn, rfl⟩⟩
    rintro (⟨_, _, h, _⟩ | ⟨a, ha, h⟩)
    · exact Bool.noConfusion h
    · exact h ▸ ha

private lemma card_endsFinset (l r : ℕ) : (endsFinset l r).card = l + r := by
  rw [endsFinset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    Finset.card_range, Finset.card_range]
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨b, n⟩ h₁ h₂
  simp only [Finset.mem_map, mkFalseEmb_apply, mkTrueEmb_apply, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨_, _, rfl, _⟩
  rcases h₂ with ⟨_, _, hfalse, _⟩
  exact Bool.noConfusion hfalse

private lemma ends_compl_eq (l r : ℕ) :
    { p : Bool × ℕ | (if p.1 then r else l) ≤ p.2 }ᶜ = (endsFinset l r : Set (Bool × ℕ)) := by
  ext ⟨b, n⟩; simp [mem_endsFinset_iff]

/-- Explicit simple partition of `R_∞` leaving `[0, l)` on the left and `[0, r)` on the right. -/
def ofEnds (l r : ℕ) : InfRowPyramidPartition where
  whiteRemoved := { p | (if p.1 then r else l) ≤ p.2 }
  blackRemoved := { p | (if p.1 then r else l) ≤ p.2 }
  is_stable _ hp := ⟨hp, Nat.le_succ_of_le hp⟩
  finite_whiteRemaining := by rw [ends_compl_eq]; exact (endsFinset l r).finite_toSet
  finite_blackRemaining := by rw [ends_compl_eq]; exact (endsFinset l r).finite_toSet

@[simp, grind =] theorem mem_ofEnds_whiteRemoved (l r : ℕ) (p : Bool × ℕ) :
    p ∈ (ofEnds l r).whiteRemoved ↔ (if p.1 then r else l) ≤ p.2 := Iff.rfl

@[simp, grind =] theorem mem_ofEnds_blackRemoved (l r : ℕ) (p : Bool × ℕ) :
    p ∈ (ofEnds l r).blackRemoved ↔ (if p.1 then r else l) ≤ p.2 := Iff.rfl

/-- Every `ofEnds l r` is simple. -/
theorem isSimple_ofEnds (l r : ℕ) : (ofEnds l r).IsSimple :=
  ⟨⟨l, r, fun _ _ ↦ Iff.rfl⟩, fun _ hp _ ↦ hp⟩

private lemma ofEnds_whiteToFinset (l r : ℕ) :
    (ofEnds l r).finite_whiteRemaining.toFinset = endsFinset l r := by
  ext p; simp [mem_endsFinset_iff]

@[simp, grind =] theorem ofEnds_remainingWhite (l r : ℕ) :
    (ofEnds l r).remainingWhite = l + r := by
  rw [remainingWhite_def, ofEnds_whiteToFinset, card_endsFinset]

@[simp, grind =] theorem ofEnds_remainingBlack (l r : ℕ) :
    (ofEnds l r).remainingBlack = l + r := by
  have heq : (ofEnds l r).finite_blackRemaining.toFinset = endsFinset l r := by
    ext p; simp [mem_endsFinset_iff]
  rw [remainingBlack_def, heq, card_endsFinset]

@[simp, grind =] theorem ofEnds_leftRemaining (l r : ℕ) :
    (ofEnds l r).leftRemaining = l := by
  have hfilt : (endsFinset l r).filter (fun p ↦ p.1 = false) =
      (Finset.range l).map mkFalseEmb := by
    ext ⟨b, n⟩
    simp only [Finset.mem_filter, mem_endsFinset_iff, Finset.mem_map, Finset.mem_range,
      mkFalseEmb_apply, Prod.mk.injEq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, and_true, true_and]
      exact ⟨fun hn ↦ ⟨n, hn, rfl⟩, fun ⟨a, ha, heq⟩ ↦ heq ▸ ha⟩
    · simp
  rw [leftRemaining_def, ofEnds_whiteToFinset, hfilt, Finset.card_map, Finset.card_range]

@[simp, grind =] theorem ofEnds_rightRemaining (l r : ℕ) :
    (ofEnds l r).rightRemaining = r := by
  have h := leftRemaining_add_rightRemaining (ofEnds l r)
  rw [ofEnds_leftRemaining, ofEnds_remainingWhite] at h
  omega

/-- Two partitions `ofEnds l₁ r₁` and `ofEnds l₂ r₂` coincide iff their end counts coincide. -/
theorem ofEnds_eq_iff {l₁ r₁ l₂ r₂ : ℕ} :
    ofEnds l₁ r₁ = ofEnds l₂ r₂ ↔ l₁ = l₂ ∧ r₁ = r₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg leftRemaining h, by simpa using congrArg rightRemaining h⟩,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- Every simple partition of `R_∞` equals `ofEnds P.leftRemaining P.rightRemaining`. -/
theorem eq_ofEnds_of_isSimple {P : InfRowPyramidPartition} (hP : P.IsSimple) :
    P = ofEnds P.leftRemaining P.rightRemaining := by
  rcases hP with ⟨⟨l, r, hW⟩, hB⟩
  have heq : P = ofEnds l r := by
    ext ⟨b, n⟩
    · exact hW b n
    · refine ⟨fun hb ↦ (hW b n).mp (P.is_stable _ hb).1, fun hn ↦ ?_⟩
      exact hB (b, n) ((hW b n).mpr hn) ((hW b (n + 1)).mpr (Nat.le_succ_of_le hn))
  have hl : P.leftRemaining = l := by rw [heq, ofEnds_leftRemaining]
  have hr : P.rightRemaining = r := by rw [heq, ofEnds_rightRemaining]
  rwa [hl, hr]

/-- Equivalence between simple partitions of `R_∞` and end-count pairs `(l, r) : ℕ × ℕ`. -/
noncomputable def simpleEquiv : { P : InfRowPyramidPartition // P.IsSimple } ≃ ℕ × ℕ where
  toFun P := (P.1.leftRemaining, P.1.rightRemaining)
  invFun p := ⟨ofEnds p.1 p.2, isSimple_ofEnds p.1 p.2⟩
  left_inv P := Subtype.ext (eq_ofEnds_of_isSimple P.2).symm
  right_inv p := Prod.ext (ofEnds_leftRemaining p.1 p.2) (ofEnds_rightRemaining p.1 p.2)

@[simp, grind =] theorem simpleEquiv_apply (P : { P : InfRowPyramidPartition // P.IsSimple }) :
    simpleEquiv P = (P.1.leftRemaining, P.1.rightRemaining) := by rfl

@[simp, grind =] theorem simpleEquiv_symm_apply (p : ℕ × ℕ) :
    (simpleEquiv.symm p).1 = ofEnds p.1 p.2 := by rfl

/-- For every simple partition of `R_∞`, remaining white and black stone counts coincide. -/
theorem remainingWhite_eq_remainingBlack_of_isSimple {P : InfRowPyramidPartition}
    (hP : P.IsSimple) : P.remainingWhite = P.remainingBlack := by
  rw [eq_ofEnds_of_isSimple hP, ofEnds_remainingWhite, ofEnds_remainingBlack]

/-- Remaining white and black stone counts in `P : InfRowPyramidPartition` coincide if and only if
`P` is simple. -/
theorem remainingWhite_eq_remainingBlack_iff (P : InfRowPyramidPartition) :
    P.remainingWhite = P.remainingBlack ↔ P.IsSimple := by
  refine ⟨fun hcard ↦ ?_, remainingWhite_eq_remainingBlack_of_isSimple⟩
  have hfinEq := Finset.eq_of_subset_of_card_le (whiteRemaining_subset_blackRemaining P)
    (le_of_eq hcard.symm)
  have hWB : P.whiteRemoved = P.blackRemoved := by
    ext p
    have hm := iff_of_eq (congrArg (p ∈ ·) hfinEq)
    simpa only [Set.Finite.mem_toFinset, Set.mem_compl_iff, not_iff_not] using hm
  have hup : ∀ b n d, (b, n) ∈ P.whiteRemoved → (b, n + d) ∈ P.whiteRemoved := by
    intro b n d hn
    induction d with
    | zero => exact hn
    | succ d ih => exact (P.is_stable (b, n + d) (hWB ▸ ih)).2
  have hex : ∀ b : Bool, ∃ n : ℕ, (b, n) ∈ P.whiteRemoved := by
    intro b
    by_contra! hnone
    have hinf : (Set.range fun n : ℕ ↦ (b, n)).Infinite :=
      Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).2
    exact hinf (P.finite_whiteRemaining.subset fun p ⟨n, hp⟩ ↦ hp ▸ hnone n)
  classical
  refine ⟨⟨Nat.find (hex false), Nat.find (hex true), fun b n ↦ ?_⟩, fun p hp _ ↦ hWB ▸ hp⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hn ↦ Nat.find_min' (hex false) hn, fun hle ↦ ?_⟩
    have hm := hup false (Nat.find (hex false)) (n - Nat.find (hex false))
      (Nat.find_spec (hex false))
    rwa [Nat.add_sub_of_le hle] at hm
  · simp only [↓reduceIte]
    refine ⟨fun hn ↦ Nat.find_min' (hex true) hn, fun hle ↦ ?_⟩
    have hm := hup true (Nat.find (hex true)) (n - Nat.find (hex true))
      (Nat.find_spec (hex true))
    rwa [Nat.add_sub_of_le hle] at hm

/-- Recover an infinite simple row partition from a finite `RowPyramidPartition L` having at least
two white stones removed. -/
noncomputable def infRowOfFin {L : ℕ} (Q : RowPyramidPartition L)
    (h2 : 2 ≤ Q.whiteRemoved.card) : InfRowPyramidPartition :=
  let hne : (Q.whiteRemoved.image Fin.val).Nonempty :=
    Finset.Nonempty.image (Finset.card_pos.mp (by omega)) _
  let l := (Q.whiteRemoved.image Fin.val).min' hne
  ofEnds l (Q.remainingWhite - l)

theorem infRowOfFin_spec {L : ℕ} {Q : RowPyramidPartition L} (hs : Q.IsSimple)
    (h2 : 2 ≤ Q.whiteRemoved.card) :
    let R := infRowOfFin Q h2
    R.IsSimple ∧ R.leftRemaining + R.rightRemaining + 2 ≤ L ∧ R.remainingWhite = Q.remainingWhite ∧
      ∃ (hlr : R.leftRemaining < L - R.rightRemaining) (hrL : L - R.rightRemaining ≤ L),
        Q = RowPyramidPartition.ofInterval L R.leftRemaining (L - R.rightRemaining) hlr hrL := by
  have ha : Q.IsAltered := (RowPyramidPartition.isAltered_iff Q).mpr (Finset.card_pos.mp (by omega))
  rcases RowPyramidPartition.exists_ofInterval_of_isSimple_of_isAltered hs ha with
    ⟨l0, b0, hlb0, hbL0, rfl⟩
  rw [RowPyramidPartition.ofInterval_whiteRemoved_card] at h2
  have hne : ((RowPyramidPartition.ofInterval L l0 b0 hlb0 hbL0).whiteRemoved.image
      Fin.val).Nonempty :=
    Finset.Nonempty.image (Finset.card_pos.mp
      (by rw [RowPyramidPartition.ofInterval_whiteRemoved_card]; omega)) _
  have hmin : ((RowPyramidPartition.ofInterval L l0 b0 hlb0 hbL0).whiteRemoved.image
      Fin.val).min' hne = l0 := by
    apply le_antisymm
    · exact Finset.min'_le _ l0 (Finset.mem_image.mpr ⟨⟨l0, by omega⟩,
        (RowPyramidPartition.mem_ofInterval_whiteRemoved _ _ _ _ _
          ⟨l0, by omega⟩).mpr ⟨le_rfl, hlb0⟩, rfl⟩)
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ((RowPyramidPartition.mem_ofInterval_whiteRemoved _ _ _ _ _ _).mp hx).1
  dsimp only [infRowOfFin]
  rw [hmin, RowPyramidPartition.ofInterval_remainingWhite,
    show l0 + (L - b0) - l0 = L - b0 by omega]
  have hl := ofEnds_leftRemaining l0 (L - b0)
  have hr := ofEnds_rightRemaining l0 (L - b0)
  refine ⟨isSimple_ofEnds _ _, ?_, ?_, ⟨by omega, by omega, ?_⟩⟩
  · rw [hl, hr]; omega
  · rw [ofEnds_remainingWhite]
  · have hb_eq : L - (ofEnds l0 (L - b0)).rightRemaining = b0 := by rw [hr]; omega
    exact (RowPyramidPartition.ofInterval_eq_iff hlb0 hbL0 _ _).mpr ⟨hl.symm, hb_eq.symm⟩

end InfRowPyramidPartition

/-- Non-simple partition of `R_∞` removing all white stones and all black stones except
`(false, 0)`, witnessing failure of white-black count equality without simplicity. -/
def nonSimpleInfRowExposed : InfRowPyramidPartition where
  whiteRemoved := Set.univ
  blackRemoved := {(false, 0)}ᶜ
  is_stable _ _ := ⟨trivial, trivial⟩
  finite_whiteRemaining := by simp
  finite_blackRemaining := by simp

@[simp] theorem mem_nonSimpleInfRowExposed_whiteRemoved (p : Bool × ℕ) :
    p ∈ nonSimpleInfRowExposed.whiteRemoved := trivial

@[simp, grind =] theorem mem_nonSimpleInfRowExposed_blackRemoved (p : Bool × ℕ) :
    p ∈ nonSimpleInfRowExposed.blackRemoved ↔ p ≠ (false, 0) := Iff.rfl

/-- `nonSimpleInfRowExposed` fails `IsSimple` and has `0` remaining white stones vs. `1` remaining
black stone. -/
theorem nonSimpleInfRowExposed_properties :
    nonSimpleInfRowExposed.IsConsecutiveWhite ∧
      ¬ nonSimpleInfRowExposed.HasNoExposedBlack ∧
      ¬ nonSimpleInfRowExposed.IsSimple ∧
      nonSimpleInfRowExposed.remainingWhite = 0 ∧
      nonSimpleInfRowExposed.remainingBlack = 1 ∧
      nonSimpleInfRowExposed.remainingWhite ≠ nonSimpleInfRowExposed.remainingBlack := by
  have hne : ¬ nonSimpleInfRowExposed.HasNoExposedBlack := fun h ↦
    (h (false, 0) trivial trivial) rfl
  have hW : nonSimpleInfRowExposed.remainingWhite = 0 := by
    simp [InfRowPyramidPartition.remainingWhite_def, nonSimpleInfRowExposed]
  have hB : nonSimpleInfRowExposed.remainingBlack = 1 := by
    simp [InfRowPyramidPartition.remainingBlack_def, nonSimpleInfRowExposed]
  exact ⟨⟨0, 0, fun _ _ ↦ by simp [nonSimpleInfRowExposed]⟩, hne, fun hs ↦ hne hs.2, hW, hB,
    by omega⟩

/-- Simple partition of `R_∞` leaving `1` stone of each color on the left and `2` stones of each
color on the right. -/
def exampleInfRow12 : InfRowPyramidPartition :=
  InfRowPyramidPartition.ofEnds 1 2

theorem exampleInfRow12_def : exampleInfRow12 = InfRowPyramidPartition.ofEnds 1 2 := by rfl

/-- `exampleInfRow12` is simple, leaves `3` white and `3` black stones, and has weight
`y₀ ^ 4 * y₁ ^ 3`. -/
theorem exampleInfRow12_weight {R : Type*} [CommSemiring R] (y₀ y₁ : R) :
    exampleInfRow12.IsSimple ∧
      exampleInfRow12.remainingWhite = 3 ∧
      exampleInfRow12.remainingBlack = 3 ∧
      exampleInfRow12.weight y₀ y₁ = y₀ ^ 4 * y₁ ^ 3 := by
  refine ⟨InfRowPyramidPartition.isSimple_ofEnds 1 2, ?_, ?_, ?_⟩
  · simp [exampleInfRow12_def]
  · simp [exampleInfRow12_def]
  · simp [InfRowPyramidPartition.weight_def, exampleInfRow12_def]

/-- Exponent vector `(remainingWhite + 1, remainingBlack) : Fin 2 →₀ ℕ` of a simple partition of
`R_∞`. -/
noncomputable def infRowSimpleDeg (P : { P : InfRowPyramidPartition // P.IsSimple }) :
    Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![P.1.remainingWhite + 1, P.1.remainingBlack]

@[simp, grind =] theorem infRowSimpleDeg_zero
    (P : { P : InfRowPyramidPartition // P.IsSimple }) :
    infRowSimpleDeg P 0 = P.1.remainingWhite + 1 := by rfl

@[simp, grind =] theorem infRowSimpleDeg_one
    (P : { P : InfRowPyramidPartition // P.IsSimple }) :
    infRowSimpleDeg P 1 = P.1.remainingBlack := by rfl

/-- Every degree `d : Fin 2 →₀ ℕ` has only finitely many simple partitions of `R_∞` of degree
`d`. -/
theorem infRowSimpleDeg_finite_fibers (d : Fin 2 →₀ ℕ) : (infRowSimpleDeg ⁻¹' {d}).Finite := by
  let B : Finset (ℕ × ℕ) := Finset.range (d 0) ×ˢ Finset.range (d 0)
  refine Set.Finite.of_finite_image (f := InfRowPyramidPartition.simpleEquiv)
    (B.finite_toSet.subset ?_) InfRowPyramidPartition.simpleEquiv.injective.injOn
  rintro _ ⟨P, hPd, rfl⟩
  have hd0 : P.1.remainingWhite + 1 = d 0 := congrArg (· 0) hPd
  have hsum := P.1.leftRemaining_add_rightRemaining
  simp only [B, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
    InfRowPyramidPartition.simpleEquiv_apply]
  exact ⟨by omega, by omega⟩

/-- Limit partition generating series `S` summing `y₀^(remainingWhite + 1) * y₁^remainingBlack`
over all simple partitions of `R_∞`. -/
noncomputable def kroneckerLimitS (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  partitionGenSeries R infRowSimpleDeg infRowSimpleDeg_finite_fibers

theorem kroneckerLimitS_def (R : Type*) [Semiring R] :
    kroneckerLimitS R = partitionGenSeries R infRowSimpleDeg infRowSimpleDeg_finite_fibers := by
  rfl

/-- Topological infinite-sum representation of `kroneckerLimitS R`. -/
theorem hasSum_kroneckerLimitS (R : Type*) [Semiring R] :
    @HasSum (MvPowerSeries (Fin 2) R) { P : InfRowPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 2) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infRowSimpleDeg P) (1 : R)) (kroneckerLimitS R)
      (SummationFilter.unconditional _) :=
  hasSum_partitionGenSeries R infRowSimpleDeg infRowSimpleDeg_finite_fibers

/-- Topological `tsum` formula for `kroneckerLimitS R`. -/
theorem tsum_kroneckerLimitS (R : Type*) [Semiring R] :
    @tsum (MvPowerSeries (Fin 2) R) { P : InfRowPyramidPartition // P.IsSimple } _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 2) R ⊥)
      (fun P ↦ MvPowerSeries.monomial (infRowSimpleDeg P) (1 : R))
      (SummationFilter.unconditional _) = kroneckerLimitS R :=
  tsum_monomial_eq_partitionGenSeries R infRowSimpleDeg infRowSimpleDeg_finite_fibers

/-- Exact coefficient formula for `kroneckerLimitS R`: the coefficient of `y₀ ^ (d 0) * y₁ ^ (d 1)`
equals `d 0` when `d 0 = d 1 + 1` and `0` otherwise. -/
theorem coeff_kroneckerLimitS (R : Type*) [Semiring R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (kroneckerLimitS R) = if d 0 = d 1 + 1 then (d 0 : R) else 0 := by
  rw [kroneckerLimitS_def, coeff_partitionGenSeries]
  split_ifs with hd
  · have hcard : (infRowSimpleDeg_finite_fibers d).toFinset.card =
        (Finset.range (d 1 + 1)).card := by
      symm
      refine Finset.card_bij
        (fun l hl ↦ InfRowPyramidPartition.simpleEquiv.symm (l, d 1 - l)) ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_range] at hl
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
        ext i; fin_cases i <;> simp <;> omega
      · intro l₁ _ l₂ _ heq
        exact (Prod.mk.inj (InfRowPyramidPartition.simpleEquiv.symm.injective heq)).1
      · intro P hP
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hP
        have hd1 : P.1.remainingBlack = d 1 := congrArg (· 1) hP
        have hrem := InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple P.2
        have hsum := P.1.leftRemaining_add_rightRemaining
        refine ⟨P.1.leftRemaining, Finset.mem_range.mpr (by omega), ?_⟩
        apply InfRowPyramidPartition.simpleEquiv.injective
        rw [Equiv.apply_symm_apply, InfRowPyramidPartition.simpleEquiv_apply]
        exact Prod.ext rfl (by omega)
    rw [hcard, Finset.card_range, ← hd]
  · suffices hempty : (infRowSimpleDeg_finite_fibers d).toFinset = ∅ by simp [hempty]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hP
    have hd0 : P.1.remainingWhite + 1 = d 0 := congrArg (· 0) hP
    have hd1 : P.1.remainingBlack = d 1 := congrArg (· 1) hP
    have hrem := InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple P.2
    exact hd (by omega)

@[simp] theorem constantCoeff_kroneckerLimitS (R : Type*) [Semiring R] :
    MvPowerSeries.constantCoeff (kroneckerLimitS R) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kroneckerLimitS]
  simp

end Papers.arxiv_1810_03699

end
