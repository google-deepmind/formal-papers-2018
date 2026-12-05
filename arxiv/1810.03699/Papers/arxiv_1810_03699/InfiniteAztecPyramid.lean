module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1810_03699.InfiniteRowPyramid

import Mathlib.Tactic.FinCases

/-!
# Infinite Aztec Diamond Pyramids $AD_\infty$ and $AD_\infty^{(4)}$ (Sections 4.3 & 5.2)

This module formalizes the genuine stone-subset combinatorial model `InfAztecPyramidPartition`
for the infinite 2-color and 4-color Aztec diamond pyramids $AD_\infty$ and $AD_\infty^{(4)}$
from Sections 4.3 (`lines 766–861`) and 5.2 (`lines 1036–1101`) of Grace Zhang, *"Stable Cluster
Variables"* (`arXiv:1810.03699v1`), together with parity-refined statistics, the top-row
bijections `topRowSimpleEquiv` and `heightZeroSimpleEquiv` underlying Remarks 4.12–4.13, finite
truncation helpers `IsTruncatableAt` and `truncRow`, and the lines 833–834 counterexample witness.
The finite-to-infinite bijection `truncEquiv`, limit generating series `conifoldLimitT` and
`f0LimitSeries`, variable folding, and series-level embedding of `1 + kroneckerLimitS` inside
`conifoldLimitT` are formalized in `Papers.arxiv_1810_03699.InfinitePyramids`.

## Main declarations

- `Papers.arxiv_1810_03699.InfAztecRowIndex`,
  `Papers.arxiv_1810_03699.aztecRowToInf`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.empty`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.alteredRows`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.rowInfPartition`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.IsSimple`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.height`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingWhiteInAltered`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingBlackInAltered`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.alteredRowsEven`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.alteredRowsOdd`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightEven`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightOdd`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingWhiteEven`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingBlackEven`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingYellowOdd`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingBlueOdd`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.ofAlteredRows`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.ofTopRow`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.topRowSimpleEquiv`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightZeroSimpleEquiv`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.IsTruncatableAt`,
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.HasMinTwoWhiteRemoved`, and
  `Papers.arxiv_1810_03699.InfAztecPyramidPartition.truncRow`
- `Papers.arxiv_1810_03699.nonSimpleInfAztecExposed` and
  `Papers.arxiv_1810_03699.nonSimpleInfAztecExposed_properties`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 4.3 (`lines 766–861`, $AD_\infty$ partitions, statistics, Remarks 4.12–4.13):
    `Papers.arxiv_1810_03699.InfAztecRowIndex`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.topRowSimpleEquiv`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightZeroSimpleEquiv`.
  - Section 5.2 (`lines 1036–1101`, $AD_\infty^{(4)}$ parity-refined statistics):
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.alteredRowsEven`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.alteredRowsOdd`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightEven`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.heightOdd`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingWhiteEven`,
    `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingYellowOdd`.

## Formalization notes

- Section 4.3 (`lines 833–834`) writes for any partition $P$ of $AD_\infty$ that
  $x(P) = \sum_{r} \#\text{non-removed white stones} = \sum_{r} \#\text{non-removed black stones}$;
  as proved in `remainingWhiteInAltered_eq_remainingBlackInAltered_iff`, equality holds iff $P$
  is simple, and `Papers.arxiv_1810_03699.nonSimpleInfAztecExposed` witnesses failure otherwise.
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

/-- Row index `(h, j)` of `AD_∞`: distance `h : ℕ` from the top row (`0` = top row) and row index
`j : Fin (h + 1)` within layer `h`. -/
abbrev InfAztecRowIndex : Type :=
  Σ h : ℕ, Fin (h + 1)

/-- Canonical embedding of finite row indices `AztecRowIndex k` into `InfAztecRowIndex`. -/
def aztecRowToInf (k : ℕ) : AztecRowIndex k ↪ InfAztecRowIndex where
  toFun r := ⟨r.1.1, r.2⟩
  inj' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl

@[simp, grind =] theorem aztecRowToInf_fst (k : ℕ) (r : AztecRowIndex k) :
    (aztecRowToInf k r).1 = r.1.1 := by rfl

theorem aztecRowToInf_snd (k : ℕ) (r : AztecRowIndex k) :
    (aztecRowToInf k r).2 = (Fin.cast (by rw [aztecRowToInf_fst]) r.2) := by rfl

@[simp] theorem aztecRowToInf_mk (k : ℕ) (h : Fin k) (j : Fin (h.1 + 1)) :
    aztecRowToInf k ⟨h, j⟩ = ⟨h.1, j⟩ := by
  unfold aztecRowToInf
  rfl

/-- A stable partition of the infinite Aztec diamond pyramid `AD_∞` (and 4-color `AD_∞^(4)`),
satisfying intra-row and inter-row downward stability, the row dichotomy (every row is either
unaltered or has finitely many remaining stones), and finiteness of the set of altered rows. -/
@[ext]
structure InfAztecPyramidPartition where
  /-- Removed even-layer stones (`white` in 2-color; `white`/`yellow` in 4-color). -/
  evenRemoved : Set (InfAztecRowIndex × (Bool × ℕ))
  /-- Removed odd-layer stones (`black` in 2-color; `black`/`blue` in 4-color). -/
  oddRemoved : Set (InfAztecRowIndex × (Bool × ℕ))
  /-- Intra-row downward stability within each row `r`. -/
  is_intra_stable : ∀ r p, (r, p) ∈ oddRemoved →
    (r, p) ∈ evenRemoved ∧ (r, (p.1, p.2 + 1)) ∈ evenRemoved
  /-- Inter-row downward stability between height `h + 1` and height `h`. -/
  is_inter_stable : ∀ (h : ℕ) (j : Fin (h + 2)) (p : Bool × ℕ),
    (⟨h + 1, j⟩, p) ∈ evenRemoved →
    (1 ≤ j.1 → (⟨h, ⟨j.1 - 1, by omega⟩⟩, p) ∈ oddRemoved) ∧
    (∀ hj : j.1 ≤ h, (⟨h, ⟨j.1, by omega⟩⟩, p) ∈ oddRemoved)
  /-- Row dichotomy: each row either has no stones removed or has only finitely many remaining
  even and odd stones. -/
  row_dichotomy : ∀ r : InfAztecRowIndex,
    (∀ p, (r, p) ∉ evenRemoved) ∨
      ({ p | (r, p) ∉ evenRemoved }.Finite ∧ { p | (r, p) ∉ oddRemoved }.Finite)
  /-- Only finitely many rows of `AD_∞` are altered. -/
  finite_alteredRows : { r : InfAztecRowIndex | ∃ p, (r, p) ∈ evenRemoved }.Finite

namespace InfAztecPyramidPartition

/-- Finite set of altered rows of `P : InfAztecPyramidPartition`. -/
noncomputable def alteredRows (P : InfAztecPyramidPartition) : Finset InfAztecRowIndex :=
  P.finite_alteredRows.toFinset

theorem alteredRows_def (P : InfAztecPyramidPartition) :
    P.alteredRows = P.finite_alteredRows.toFinset := by rfl

@[simp, grind =] theorem mem_alteredRows_iff (P : InfAztecPyramidPartition)
    (r : InfAztecRowIndex) : r ∈ P.alteredRows ↔ ∃ p, (r, p) ∈ P.evenRemoved := by
  simp [alteredRows_def]

/-- Unaltered (trivial) partition of `AD_∞` removing no stones. -/
def empty : InfAztecPyramidPartition where
  evenRemoved := ∅
  oddRemoved := ∅
  is_intra_stable _ _ h := False.elim h
  is_inter_stable _ _ _ h := False.elim h
  row_dichotomy _ := Or.inl fun _ h ↦ h
  finite_alteredRows := by simp

@[simp, grind =] theorem empty_evenRemoved : empty.evenRemoved = ∅ := by rfl
@[simp, grind =] theorem empty_oddRemoved : empty.oddRemoved = ∅ := by rfl

@[simp, grind =] theorem empty_alteredRows : empty.alteredRows = ∅ := by
  ext r; simp

@[simp] theorem eq_empty_iff_alteredRows_eq_empty (P : InfAztecPyramidPartition) :
    P = empty ↔ P.alteredRows = ∅ := by
  refine ⟨fun h ↦ h ▸ empty_alteredRows, fun hA ↦ ?_⟩
  have hno : ∀ r p, (r, p) ∉ P.evenRemoved := fun r p hp ↦
    Finset.notMem_empty r (hA ▸ (mem_alteredRows_iff P r).mpr ⟨p, hp⟩)
  ext ⟨r, p⟩
  · exact iff_of_false (hno r p) id
  · exact iff_of_false (fun ho ↦ hno r p (P.is_intra_stable r p ho).1) id

/-- Restriction of `P : InfAztecPyramidPartition` to an altered row `r ∈ P.alteredRows` as an
`InfRowPyramidPartition`. -/
def rowInfPartition (P : InfAztecPyramidPartition) {r : InfAztecRowIndex}
    (hr : r ∈ P.alteredRows) : InfRowPyramidPartition where
  whiteRemoved := { p | (r, p) ∈ P.evenRemoved }
  blackRemoved := { p | (r, p) ∈ P.oddRemoved }
  is_stable p hp := P.is_intra_stable r p hp
  finite_whiteRemaining :=
    ((P.row_dichotomy r).resolve_left fun hno ↦
      let ⟨p, hp⟩ := (mem_alteredRows_iff P r).mp hr; hno p hp).1
  finite_blackRemaining :=
    ((P.row_dichotomy r).resolve_left fun hno ↦
      let ⟨p, hp⟩ := (mem_alteredRows_iff P r).mp hr; hno p hp).2

@[simp, grind =] theorem mem_rowInfPartition_whiteRemoved (P : InfAztecPyramidPartition)
    {r : InfAztecRowIndex} (hr : r ∈ P.alteredRows) (p : Bool × ℕ) :
    p ∈ (P.rowInfPartition hr).whiteRemoved ↔ (r, p) ∈ P.evenRemoved := Iff.rfl

@[simp, grind =] theorem mem_rowInfPartition_blackRemoved (P : InfAztecPyramidPartition)
    {r : InfAztecRowIndex} (hr : r ∈ P.alteredRows) (p : Bool × ℕ) :
    p ∈ (P.rowInfPartition hr).blackRemoved ↔ (r, p) ∈ P.oddRemoved := Iff.rfl

theorem rowInfPartition_congr (P : InfAztecPyramidPartition) {r₁ r₂ : InfAztecRowIndex}
    (hr₁ : r₁ ∈ P.alteredRows) (hr₂ : r₂ ∈ P.alteredRows) (h : r₁ = r₂) :
    P.rowInfPartition hr₁ = P.rowInfPartition hr₂ := by
  subst h; rfl

/-- Two partitions of `AD_∞` are equal if they have the same `alteredRows` and the same
`rowInfPartition` on every altered row. -/
theorem ext_rowInfPartition {P Q : InfAztecPyramidPartition} (hA : P.alteredRows = Q.alteredRows)
    (hR : ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
      P.rowInfPartition hr = Q.rowInfPartition (hA ▸ hr)) : P = Q := by
  ext ⟨r, p⟩
  · by_cases hr : r ∈ P.alteredRows
    · exact iff_of_eq (congrArg (p ∈ ·.whiteRemoved) (hR r hr))
    · have hrQ : r ∉ Q.alteredRows := hA ▸ hr
      exact iff_of_false (fun hp ↦ hr ((mem_alteredRows_iff P r).mpr ⟨p, hp⟩))
        (fun hq ↦ hrQ ((mem_alteredRows_iff Q r).mpr ⟨p, hq⟩))
  · by_cases hr : r ∈ P.alteredRows
    · exact iff_of_eq (congrArg (p ∈ ·.blackRemoved) (hR r hr))
    · have hrQ : r ∉ Q.alteredRows := hA ▸ hr
      exact iff_of_false
        (fun hp ↦ hr ((mem_alteredRows_iff P r).mpr ⟨p, (P.is_intra_stable r p hp).1⟩))
        (fun hq ↦ hrQ ((mem_alteredRows_iff Q r).mpr ⟨p, (Q.is_intra_stable r p hq).1⟩))

/-- Assemble an `InfAztecPyramidPartition` from an altered row set `S` and an inter-row-stable
family of `InfRowPyramidPartition`s on `S`. -/
def ofAlteredRows (S : Finset InfAztecRowIndex)
    (F : ∀ r ∈ S, InfRowPyramidPartition)
    (hinter : ∀ (h : ℕ) (j : Fin (h + 2)) (hr' : (⟨h + 1, j⟩ : InfAztecRowIndex) ∈ S),
      (1 ≤ j.1 → ∃ hr₁ : (⟨h, ⟨j.1 - 1, by omega⟩⟩ : InfAztecRowIndex) ∈ S,
        (F ⟨h + 1, j⟩ hr').whiteRemoved ⊆ (F _ hr₁).blackRemoved) ∧
      (∀ hj : j.1 ≤ h, ∃ hr₂ : (⟨h, ⟨j.1, by omega⟩⟩ : InfAztecRowIndex) ∈ S,
        (F ⟨h + 1, j⟩ hr').whiteRemoved ⊆ (F _ hr₂).blackRemoved)) :
    InfAztecPyramidPartition where
  evenRemoved := { s | ∃ hr : s.1 ∈ S, s.2 ∈ (F s.1 hr).whiteRemoved }
  oddRemoved := { s | ∃ hr : s.1 ∈ S, s.2 ∈ (F s.1 hr).blackRemoved }
  is_intra_stable r p := fun ⟨hr, hp⟩ ↦
    ⟨⟨hr, ((F r hr).is_stable p hp).1⟩, ⟨hr, ((F r hr).is_stable p hp).2⟩⟩
  is_inter_stable h j p := fun ⟨hr', hp⟩ ↦
    ⟨fun hj1 ↦ let ⟨hr₁, hsub⟩ := (hinter h j hr').1 hj1; ⟨hr₁, hsub hp⟩,
     fun hj2 ↦ let ⟨hr₂, hsub⟩ := (hinter h j hr').2 hj2; ⟨hr₂, hsub hp⟩⟩
  row_dichotomy r := by
    by_cases hr : r ∈ S
    · refine Or.inr ⟨(F r hr).finite_whiteRemaining.subset fun p hp hpW ↦ hp ⟨hr, hpW⟩,
        (F r hr).finite_blackRemaining.subset fun p hp hpB ↦ hp ⟨hr, hpB⟩⟩
    · exact Or.inl fun _ ⟨hr', _⟩ ↦ hr hr'
  finite_alteredRows := S.finite_toSet.subset fun _ ⟨_, hr, _⟩ ↦ hr

/-- Altered row set of `ofAlteredRows S F hinter` equals `S`. -/
theorem alteredRows_ofAlteredRows (S : Finset InfAztecRowIndex)
    (F : ∀ r ∈ S, InfRowPyramidPartition) (hinter) :
    (ofAlteredRows S F hinter).alteredRows = S := by
  ext r
  rw [mem_alteredRows_iff]
  refine ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ?_⟩
  rcases (F r hr).whiteRemoved_infinite.nonempty with ⟨p, hp⟩
  exact ⟨p, hr, hp⟩

/-- Row restriction of `ofAlteredRows S F hinter` at `r` recovers `F r _`. -/
theorem rowInfPartition_ofAlteredRows (S : Finset InfAztecRowIndex)
    (F : ∀ r ∈ S, InfRowPyramidPartition) (hinter) {r : InfAztecRowIndex}
    (hr : r ∈ (ofAlteredRows S F hinter).alteredRows) :
    (ofAlteredRows S F hinter).rowInfPartition hr =
      F r (alteredRows_ofAlteredRows S F hinter ▸ hr) := by
  have hrS : r ∈ S := alteredRows_ofAlteredRows S F hinter ▸ hr
  ext p
  · exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hrS, hp⟩⟩
  · exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hrS, hp⟩⟩

/-- A partition `P` of `AD_∞` is **simple** if its restriction to every altered row is simple. -/
def IsSimple (P : InfAztecPyramidPartition) : Prop :=
  ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows), (P.rowInfPartition hr).IsSimple

theorem isSimple_def (P : InfAztecPyramidPartition) :
    P.IsSimple = ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
      (P.rowInfPartition hr).IsSimple := by rfl

@[simp, grind =] theorem isSimple_iff (P : InfAztecPyramidPartition) :
    P.IsSimple ↔ ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
      (P.rowInfPartition hr).IsSimple := Iff.rfl

/-- The trivial partition `empty` of `AD_∞` is simple. -/
theorem isSimple_empty : empty.IsSimple := by simp

/-- Height `h(P) = ∑_{r ∈ alteredRows} h(r)` of `P : InfAztecPyramidPartition`. -/
noncomputable def height (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ P.alteredRows, r.1

theorem height_def (P : InfAztecPyramidPartition) : P.height = ∑ r ∈ P.alteredRows, r.1 := by rfl

/-- Total remaining even-layer stones across altered rows (written `x(P)`). -/
noncomputable def remainingWhiteInAltered (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ P.alteredRows.attach, (P.rowInfPartition r.2).remainingWhite

theorem remainingWhiteInAltered_def (P : InfAztecPyramidPartition) :
    P.remainingWhiteInAltered =
      ∑ r ∈ P.alteredRows.attach, (P.rowInfPartition r.2).remainingWhite := by rfl

/-- Total remaining odd-layer stones across altered rows. -/
noncomputable def remainingBlackInAltered (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ P.alteredRows.attach, (P.rowInfPartition r.2).remainingBlack

theorem remainingBlackInAltered_def (P : InfAztecPyramidPartition) :
    P.remainingBlackInAltered =
      ∑ r ∈ P.alteredRows.attach, (P.rowInfPartition r.2).remainingBlack := by rfl

/-- Altered even-height rows `R₁(P)` (black/white rows in `AD_∞^(4)`). -/
noncomputable def alteredRowsEven (P : InfAztecPyramidPartition) : Finset InfAztecRowIndex :=
  P.alteredRows.filter fun r ↦ Even r.1

theorem alteredRowsEven_def (P : InfAztecPyramidPartition) :
    P.alteredRowsEven = P.alteredRows.filter fun r ↦ Even r.1 := by rfl

/-- Altered odd-height rows `R₂(P)` (blue/yellow rows in `AD_∞^(4)`). -/
noncomputable def alteredRowsOdd (P : InfAztecPyramidPartition) : Finset InfAztecRowIndex :=
  P.alteredRows.filter fun r ↦ Odd r.1

theorem alteredRowsOdd_def (P : InfAztecPyramidPartition) :
    P.alteredRowsOdd = P.alteredRows.filter fun r ↦ Odd r.1 := by rfl

/-- Even-height row height `h₁(P) = ∑_{r ∈ R₁(P)} h(r)`. -/
noncomputable def heightEven (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ P.alteredRowsEven, r.1

theorem heightEven_def (P : InfAztecPyramidPartition) :
    P.heightEven = ∑ r ∈ P.alteredRowsEven, r.1 := by rfl

/-- Odd-height row height `h₂(P) = ∑_{r ∈ R₂(P)} h(r)`. -/
noncomputable def heightOdd (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ P.alteredRowsOdd, r.1

theorem heightOdd_def (P : InfAztecPyramidPartition) :
    P.heightOdd = ∑ r ∈ P.alteredRowsOdd, r.1 := by rfl

/-- Remaining white stones across altered even-height rows `R₁(P)` (written `x₁(P)`). -/
noncomputable def remainingWhiteEven (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ (P.alteredRows.filter fun r ↦ Even r.1).attach,
    (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingWhite

theorem remainingWhiteEven_def (P : InfAztecPyramidPartition) :
    P.remainingWhiteEven = ∑ r ∈ (P.alteredRows.filter fun r ↦ Even r.1).attach,
      (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingWhite := by rfl

/-- Remaining black stones across altered even-height rows `R₁(P)`. -/
noncomputable def remainingBlackEven (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ (P.alteredRows.filter fun r ↦ Even r.1).attach,
    (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingBlack

theorem remainingBlackEven_def (P : InfAztecPyramidPartition) :
    P.remainingBlackEven = ∑ r ∈ (P.alteredRows.filter fun r ↦ Even r.1).attach,
      (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingBlack := by rfl

/-- Remaining yellow stones across altered odd-height rows `R₂(P)` (written `x₂(P)`). -/
noncomputable def remainingYellowOdd (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ (P.alteredRows.filter fun r ↦ Odd r.1).attach,
    (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingWhite

theorem remainingYellowOdd_def (P : InfAztecPyramidPartition) :
    P.remainingYellowOdd = ∑ r ∈ (P.alteredRows.filter fun r ↦ Odd r.1).attach,
      (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingWhite := by rfl

/-- Remaining blue stones across altered odd-height rows `R₂(P)`. -/
noncomputable def remainingBlueOdd (P : InfAztecPyramidPartition) : ℕ :=
  ∑ r ∈ (P.alteredRows.filter fun r ↦ Odd r.1).attach,
    (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingBlack

theorem remainingBlueOdd_def (P : InfAztecPyramidPartition) :
    P.remainingBlueOdd = ∑ r ∈ (P.alteredRows.filter fun r ↦ Odd r.1).attach,
      (P.rowInfPartition (Finset.mem_filter.mp r.2).1).remainingBlack := by rfl

@[simp] theorem empty_height : empty.height = 0 := by simp [height_def]
@[simp] theorem empty_remainingWhiteInAltered : empty.remainingWhiteInAltered = 0 := by
  simp [remainingWhiteInAltered_def]
@[simp] theorem empty_alteredRowsEven : empty.alteredRowsEven = ∅ := by simp [alteredRowsEven_def]
@[simp] theorem empty_alteredRowsOdd : empty.alteredRowsOdd = ∅ := by simp [alteredRowsOdd_def]
@[simp] theorem empty_heightEven : empty.heightEven = 0 := by simp [heightEven_def]
@[simp] theorem empty_heightOdd : empty.heightOdd = 0 := by simp [heightOdd_def]
@[simp] theorem empty_remainingWhiteEven : empty.remainingWhiteEven = 0 := by
  simp [remainingWhiteEven_def]
@[simp] theorem empty_remainingYellowOdd : empty.remainingYellowOdd = 0 := by
  simp [remainingYellowOdd_def]

/-- Even-height and odd-height altered row counts sum to `alteredRows.card`. -/
theorem alteredRowsEven_card_add_alteredRowsOdd_card (P : InfAztecPyramidPartition) :
    P.alteredRowsEven.card + P.alteredRowsOdd.card = P.alteredRows.card := by
  simp only [alteredRowsEven_def, alteredRowsOdd_def, ← Nat.not_even_iff_odd]
  exact Finset.card_filter_add_card_filter_not _

/-- `heightEven` and `heightOdd` sum to `height`. -/
theorem heightEven_add_heightOdd (P : InfAztecPyramidPartition) :
    P.heightEven + P.heightOdd = P.height := by
  simp only [heightEven_def, heightOdd_def, height_def, alteredRowsEven_def, alteredRowsOdd_def,
    ← Nat.not_even_iff_odd]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma sum_attach_filter {α : Type*} (A : Finset α)
    (q : α → Prop) [DecidablePred q] (f : ∀ a ∈ A, ℕ) :
    (∑ x ∈ (A.filter q).attach, f x.1 (Finset.mem_filter.mp x.2).1) =
      ∑ x ∈ A.attach.filter (fun x ↦ q x.1), f x.1 x.2 := by
  classical
  exact Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp x.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h))
    (fun y hy ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- `remainingWhiteEven` and `remainingYellowOdd` sum to `remainingWhiteInAltered`. -/
theorem remainingWhiteEven_add_remainingYellowOdd (P : InfAztecPyramidPartition) :
    P.remainingWhiteEven + P.remainingYellowOdd = P.remainingWhiteInAltered := by
  rw [remainingWhiteEven_def, remainingYellowOdd_def, remainingWhiteInAltered_def,
    sum_attach_filter P.alteredRows (fun r ↦ Even r.1)
      (fun r hr ↦ (P.rowInfPartition hr).remainingWhite),
    sum_attach_filter P.alteredRows (fun r ↦ Odd r.1)
      (fun r hr ↦ (P.rowInfPartition hr).remainingWhite)]
  simp only [← Nat.not_even_iff_odd]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- `remainingBlackEven` and `remainingBlueOdd` sum to `remainingBlackInAltered`. -/
theorem remainingBlackEven_add_remainingBlueOdd (P : InfAztecPyramidPartition) :
    P.remainingBlackEven + P.remainingBlueOdd = P.remainingBlackInAltered := by
  rw [remainingBlackEven_def, remainingBlueOdd_def, remainingBlackInAltered_def,
    sum_attach_filter P.alteredRows (fun r ↦ Even r.1)
      (fun r hr ↦ (P.rowInfPartition hr).remainingBlack),
    sum_attach_filter P.alteredRows (fun r ↦ Odd r.1)
      (fun r hr ↦ (P.rowInfPartition hr).remainingBlack)]
  simp only [← Nat.not_even_iff_odd]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Remaining even-layer stones in altered rows are at most remaining odd-layer stones. -/
theorem remainingWhiteInAltered_le_remainingBlackInAltered (P : InfAztecPyramidPartition) :
    P.remainingWhiteInAltered ≤ P.remainingBlackInAltered :=
  Finset.sum_le_sum fun r _ ↦ (P.rowInfPartition r.2).remainingWhite_le_remainingBlack

/-- Remaining even- and odd-layer stone counts across altered rows coincide iff `P` is simple. -/
theorem remainingWhiteInAltered_eq_remainingBlackInAltered_iff (P : InfAztecPyramidPartition) :
    P.remainingWhiteInAltered = P.remainingBlackInAltered ↔ P.IsSimple := by
  rw [remainingWhiteInAltered_def, remainingBlackInAltered_def,
    Finset.sum_eq_sum_iff_of_le fun r _ ↦ (P.rowInfPartition r.2).remainingWhite_le_remainingBlack,
    isSimple_iff]
  exact ⟨fun h r hr ↦ ((P.rowInfPartition hr).remainingWhite_eq_remainingBlack_iff).mp
      (h ⟨r, hr⟩ (Finset.mem_attach _ _)),
    fun hs r _ ↦ ((P.rowInfPartition r.2).remainingWhite_eq_remainingBlack_iff).mpr (hs r.1 r.2)⟩

/-- On simple partitions of `AD_∞`, `remainingWhiteInAltered = remainingBlackInAltered`,
`remainingWhiteEven = remainingBlackEven`, and `remainingYellowOdd = remainingBlueOdd`. -/
theorem remaining_eq_of_isSimple {P : InfAztecPyramidPartition} (hP : P.IsSimple) :
    P.remainingWhiteInAltered = P.remainingBlackInAltered ∧
      P.remainingWhiteEven = P.remainingBlackEven ∧
      P.remainingYellowOdd = P.remainingBlueOdd :=
  ⟨(remainingWhiteInAltered_eq_remainingBlackInAltered_iff P).mpr hP,
   Finset.sum_congr rfl fun r _ ↦
     InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple (hP r.1 _),
   Finset.sum_congr rfl fun r _ ↦
     InfRowPyramidPartition.remainingWhite_eq_remainingBlack_of_isSimple (hP r.1 _)⟩

/-- Row-wise upper bound `r.1 + remainingWhite ≤ remainingWhiteInAltered + height` on every altered
row `r` of `P`. -/
theorem row_height_add_remainingWhite_le (P : InfAztecPyramidPartition) {r : InfAztecRowIndex}
    (hr : r ∈ P.alteredRows) :
    r.1 + (P.rowInfPartition hr).remainingWhite ≤ P.remainingWhiteInAltered + P.height := by
  have hh : r.1 ≤ P.height := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
  have hw : (P.rowInfPartition hr).remainingWhite ≤ P.remainingWhiteInAltered :=
    Finset.single_le_sum
      (f := fun x : { x // x ∈ P.alteredRows } ↦ (P.rowInfPartition x.2).remainingWhite)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)
  omega

/-- Embed a partition `R : InfRowPyramidPartition` into the top row `⟨0, 0⟩` of `AD_∞`. -/
def ofTopRow (R : InfRowPyramidPartition) : InfAztecPyramidPartition :=
  ofAlteredRows {⟨0, 0⟩} (fun _ _ ↦ R)
    (fun h _ hr' ↦ False.elim (Nat.succ_ne_zero h
      (congrArg Sigma.fst (Finset.mem_singleton.mp hr'))))

@[simp] theorem alteredRows_ofTopRow (R : InfRowPyramidPartition) :
    (ofTopRow R).alteredRows = {⟨0, 0⟩} :=
  alteredRows_ofAlteredRows _ _ _

theorem rowInfPartition_ofTopRow (R : InfRowPyramidPartition)
    (hr : (⟨0, 0⟩ : InfAztecRowIndex) ∈ (ofTopRow R).alteredRows) :
    (ofTopRow R).rowInfPartition hr = R :=
  rowInfPartition_ofAlteredRows _ _ _ hr

@[simp] theorem height_ofTopRow (R : InfRowPyramidPartition) : (ofTopRow R).height = 0 := by
  simp [height_def]

@[simp] theorem remainingWhiteInAltered_ofTopRow (R : InfRowPyramidPartition) :
    (ofTopRow R).remainingWhiteInAltered = R.remainingWhite := by
  have hr₀ : (⟨0, 0⟩ : InfAztecRowIndex) ∈ (ofTopRow R).alteredRows := by simp
  have hattach : (ofTopRow R).alteredRows.attach = {⟨⟨0, 0⟩, hr₀⟩} := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (alteredRows_ofTopRow R ▸ hr)
  rw [remainingWhiteInAltered_def, hattach, Finset.sum_singleton, rowInfPartition_ofTopRow]

/-- `ofTopRow R` is simple iff `R` is simple. -/
theorem isSimple_ofTopRow (R : InfRowPyramidPartition) :
    (ofTopRow R).IsSimple ↔ R.IsSimple := by
  rw [isSimple_iff]
  refine ⟨fun h ↦ ?_, fun hR r hr ↦ ?_⟩
  · have hr₀ : (⟨0, 0⟩ : InfAztecRowIndex) ∈ (ofTopRow R).alteredRows := by simp
    exact rowInfPartition_ofTopRow R hr₀ ▸ h ⟨0, 0⟩ hr₀
  · obtain rfl : r = ⟨0, 0⟩ := Finset.mem_singleton.mp (alteredRows_ofTopRow R ▸ hr)
    exact (rowInfPartition_ofTopRow R hr).symm ▸ hR

/-- `P.height = 0` iff `P.alteredRows ⊆ {⟨0, 0⟩}` (hence `P.alteredRows.card ≤ 1` automatically). -/
theorem height_eq_zero_iff_alteredRows_subset (P : InfAztecPyramidPartition) :
    P.height = 0 ↔ P.alteredRows ⊆ {⟨0, 0⟩} := by
  rw [height_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h r hr ↦ ?_, fun hsub r hr ↦ by rw [Finset.mem_singleton.mp (hsub hr)]⟩
  rcases r with ⟨h₀, j₀⟩
  obtain rfl : h₀ = 0 := h ⟨h₀, j₀⟩ hr
  fin_cases j₀
  exact Finset.mem_singleton_self _

/-- Simple partitions of `AD_∞` with `height = 0` and `alteredRows.card = 1` correspond
bijectively to simple partitions of `R_∞`. -/
noncomputable def topRowSimpleEquiv :
    { P : InfAztecPyramidPartition // P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card = 1 } ≃
      { R : InfRowPyramidPartition // R.IsSimple } where
  toFun P :=
    have hsub := (height_eq_zero_iff_alteredRows_subset P.1).mp P.2.2.1
    have hA : P.1.alteredRows = {⟨0, 0⟩} := Finset.eq_of_subset_of_card_le hsub (by simp [P.2.2.2])
    have hr₀ : (⟨0, 0⟩ : InfAztecRowIndex) ∈ P.1.alteredRows := hA ▸ Finset.mem_singleton_self _
    ⟨P.1.rowInfPartition hr₀, P.2.1 ⟨0, 0⟩ hr₀⟩
  invFun R := ⟨ofTopRow R.1, (isSimple_ofTopRow R.1).mpr R.2, height_ofTopRow R.1, by simp⟩
  left_inv P := by
    have hsub := (height_eq_zero_iff_alteredRows_subset P.1).mp P.2.2.1
    have hA : P.1.alteredRows = {⟨0, 0⟩} := Finset.eq_of_subset_of_card_le hsub (by simp [P.2.2.2])
    ext1
    refine ext_rowInfPartition (by simp [hA]) fun r hr ↦ ?_
    obtain rfl : r = ⟨0, 0⟩ := Finset.mem_singleton.mp (alteredRows_ofTopRow _ ▸ hr)
    exact rowInfPartition_ofTopRow _ hr
  right_inv R :=
    Subtype.ext (rowInfPartition_ofTopRow R.1 ((alteredRows_ofTopRow R.1).symm ▸
      Finset.mem_singleton_self _))

@[simp, grind =] theorem topRowSimpleEquiv_symm_apply_coe
    (R : { R : InfRowPyramidPartition // R.IsSimple }) :
    (topRowSimpleEquiv.symm R).1 = ofTopRow R.1 := by
  unfold topRowSimpleEquiv
  rfl

theorem remainingWhite_of_topRowSimpleEquiv
    (P : { P : InfAztecPyramidPartition // P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card = 1 }) :
    (topRowSimpleEquiv P).1.remainingWhite = P.1.remainingWhiteInAltered := by
  have hsymm : (topRowSimpleEquiv.symm (topRowSimpleEquiv P)).1 = P.1 :=
    congrArg (fun x ↦ x.1) (topRowSimpleEquiv.symm_apply_apply P)
  calc (topRowSimpleEquiv P).1.remainingWhite
      = (ofTopRow (topRowSimpleEquiv P).1).remainingWhiteInAltered :=
        (remainingWhiteInAltered_ofTopRow _).symm
    _ = (topRowSimpleEquiv.symm (topRowSimpleEquiv P)).1.remainingWhiteInAltered := by
        rw [topRowSimpleEquiv_symm_apply_coe]
    _ = P.1.remainingWhiteInAltered := by rw [hsymm]

/-- Simple partitions of `AD_∞` with `height = 0` and `alteredRows.card ≤ 1` correspond
bijectively to `Option { R : InfRowPyramidPartition // R.IsSimple }`, mapping `none` to
`empty`. -/
noncomputable def heightZeroSimpleEquiv :
    { P : InfAztecPyramidPartition // P.IsSimple ∧ P.height = 0 ∧ P.alteredRows.card ≤ 1 } ≃
      Option { R : InfRowPyramidPartition // R.IsSimple } where
  toFun P := by
    classical
    exact if h0 : P.1.alteredRows = ∅ then none
    else some (topRowSimpleEquiv ⟨P.1, P.2.1, P.2.2.1, by
      have hpos : 0 < P.1.alteredRows.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hle := P.2.2.2
      omega⟩)
  invFun
    | none => ⟨empty, isSimple_empty, empty_height, by simp⟩
    | some R =>
      let P := topRowSimpleEquiv.symm R
      ⟨P.1, P.2.1, P.2.2.1, le_of_eq P.2.2.2⟩
  left_inv P := by
    classical
    by_cases h0 : P.1.alteredRows = ∅
    · simp only [h0, ↓reduceDIte]
      exact Subtype.ext ((eq_empty_iff_alteredRows_eq_empty P.1).mpr h0).symm
    · simp only [h0, ↓reduceDIte]
      have h1 : P.1.alteredRows.card = 1 := by
        have hpos : 0 < P.1.alteredRows.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        have hle := P.2.2.2
        omega
      have hinv := topRowSimpleEquiv.symm_apply_apply ⟨P.1, P.2.1, P.2.2.1, h1⟩
      exact Subtype.ext (congrArg (fun x ↦ x.1) hinv)
  right_inv
    | none => by simp
    | some R => by
      classical
      have hne : (topRowSimpleEquiv.symm R).1.alteredRows ≠ ∅ := by
        rw [topRowSimpleEquiv_symm_apply_coe, alteredRows_ofTopRow]
        exact Finset.singleton_ne_empty _
      simp only [hne, ↓reduceDIte]
      exact congrArg some (topRowSimpleEquiv.apply_symm_apply R)

/-- Truncation-boundedness condition on `P : InfAztecPyramidPartition` ensuring every altered row
fits inside `AD_k` with at least two white stones removed upon truncation. -/
def IsTruncatableAt (k : ℕ) (P : InfAztecPyramidPartition) : Prop :=
  ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
    r.1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k

theorem isTruncatableAt_def (k : ℕ) (P : InfAztecPyramidPartition) :
    P.IsTruncatableAt k = ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
      r.1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k := by rfl

@[simp, grind =] theorem isTruncatableAt_iff (k : ℕ) (P : InfAztecPyramidPartition) :
    P.IsTruncatableAt k ↔ ∀ (r : InfAztecRowIndex) (hr : r ∈ P.alteredRows),
      r.1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k := Iff.rfl

theorem isTruncatableAt_mp {k : ℕ} {P : InfAztecPyramidPartition} (h : P.IsTruncatableAt k)
    {r : InfAztecRowIndex} (hr : r ∈ P.alteredRows) :
    r.1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k :=
  (isTruncatableAt_iff k P).mp h r hr

/-- Condition on `Pk : AztecPyramidPartition k` requiring every altered row to have at least two
white stones removed. -/
def HasMinTwoWhiteRemoved {k : ℕ} (Pk : AztecPyramidPartition k) : Prop :=
  ∀ r ∈ Pk.alteredRows, 2 ≤ (Pk.rowRestriction r).whiteRemoved.card

theorem hasMinTwoWhiteRemoved_def {k : ℕ} (Pk : AztecPyramidPartition k) :
    HasMinTwoWhiteRemoved Pk =
      ∀ r ∈ Pk.alteredRows, 2 ≤ (Pk.rowRestriction r).whiteRemoved.card := by rfl

@[simp, grind =] theorem hasMinTwoWhiteRemoved_iff {k : ℕ} (Pk : AztecPyramidPartition k) :
    HasMinTwoWhiteRemoved Pk ↔
      ∀ r ∈ Pk.alteredRows, 2 ≤ (Pk.rowRestriction r).whiteRemoved.card := Iff.rfl

theorem hasMinTwoWhiteRemoved_mp {k : ℕ} {Pk : AztecPyramidPartition k}
    (h : HasMinTwoWhiteRemoved Pk) {r : AztecRowIndex k} (hr : r ∈ Pk.alteredRows) :
    2 ≤ (Pk.rowRestriction r).whiteRemoved.card :=
  (hasMinTwoWhiteRemoved_iff Pk).mp h r hr

instance instDecidablePredHasMinTwoWhiteRemoved (k : ℕ) :
    DecidablePred (@HasMinTwoWhiteRemoved k) :=
  fun Pk ↦ decidable_of_iff
    (∀ r ∈ Pk.alteredRows, 2 ≤ (Pk.rowRestriction r).whiteRemoved.card)
    (hasMinTwoWhiteRemoved_iff Pk).symm

theorem mem_map_aztecRowToInf_iff {k : ℕ} {S : Finset (AztecRowIndex k)}
    {rInf : InfAztecRowIndex} :
    rInf ∈ S.map (aztecRowToInf k) ↔
      ∃ hlt : rInf.1 < k, (⟨⟨rInf.1, hlt⟩, rInf.2⟩ : AztecRowIndex k) ∈ S := by
  simp only [Finset.mem_map]
  refine ⟨fun ⟨r, hr, heq⟩ ↦ ?_, fun ⟨hlt, hr⟩ ↦ ⟨⟨⟨rInf.1, hlt⟩, rInf.2⟩, hr,
    aztecRowToInf_mk k ⟨rInf.1, hlt⟩ rInf.2⟩⟩
  rcases r with ⟨⟨h, hlt⟩, j⟩
  rw [aztecRowToInf_mk] at heq
  subst heq
  exact ⟨hlt, hr⟩

/-- Row-wise finite truncation of a `k`-truncatable infinite Aztec pyramid partition. -/
noncomputable def truncRow {k : ℕ} (P : InfAztecPyramidPartition)
    (hb : P.IsTruncatableAt k) (r : AztecRowIndex k) : RowPyramidPartition (k - r.1.1) := by
  classical
  exact if hr : aztecRowToInf k r ∈ P.alteredRows then
    have hsum := (P.rowInfPartition hr).leftRemaining_add_rightRemaining
    have hbk : (aztecRowToInf k r).1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k := hb _ hr
    have hfst := aztecRowToInf_fst k r
    RowPyramidPartition.ofInterval (k - r.1.1) (P.rowInfPartition hr).leftRemaining
      (k - r.1.1 - (P.rowInfPartition hr).rightRemaining) (by omega) (by omega)
  else RowPyramidPartition.empty (k - r.1.1)

theorem truncRow_pos {k : ℕ} (P : InfAztecPyramidPartition) (hb : P.IsTruncatableAt k)
    {r : AztecRowIndex k} (hr : aztecRowToInf k r ∈ P.alteredRows) :
    truncRow P hb r =
      RowPyramidPartition.ofInterval (k - r.1.1) (P.rowInfPartition hr).leftRemaining
        (k - r.1.1 - (P.rowInfPartition hr).rightRemaining)
        (by
          have hsum := (P.rowInfPartition hr).leftRemaining_add_rightRemaining
          have hbk : (aztecRowToInf k r).1 + (P.rowInfPartition hr).remainingWhite + 2 ≤ k :=
            hb _ hr
          have hfst := aztecRowToInf_fst k r; omega)
        (by omega) := by
  classical dsimp only [truncRow]; split_ifs; rfl

theorem truncRow_neg {k : ℕ} (P : InfAztecPyramidPartition) (hb : P.IsTruncatableAt k)
    {r : AztecRowIndex k} (hr : aztecRowToInf k r ∉ P.alteredRows) :
    truncRow P hb r = RowPyramidPartition.empty (k - r.1.1) := by
  classical dsimp only [truncRow]; split_ifs; rfl

theorem ends_le_of_inter_inf {P : InfAztecPyramidPartition} (hs : P.IsSimple)
    {r' r0 : InfAztecRowIndex} (hr' : r' ∈ P.alteredRows)
    (himp : ∀ p, (r', p) ∈ P.evenRemoved → (r0, p) ∈ P.oddRemoved) :
    ∃ hr0 : r0 ∈ P.alteredRows,
      (P.rowInfPartition hr0).leftRemaining ≤ (P.rowInfPartition hr').leftRemaining ∧
        (P.rowInfPartition hr0).rightRemaining ≤ (P.rowInfPartition hr').rightRemaining := by
  let R' := P.rowInfPartition hr'
  have hR' := InfRowPyramidPartition.eq_ofEnds_of_isSimple ((isSimple_iff P).mp hs r' hr')
  have hl' : (r', (false, R'.leftRemaining)) ∈ P.evenRemoved := by
    rw [← mem_rowInfPartition_whiteRemoved P hr', hR',
      InfRowPyramidPartition.mem_ofEnds_whiteRemoved]
    exact le_rfl
  have hu' : (r', (true, R'.rightRemaining)) ∈ P.evenRemoved := by
    rw [← mem_rowInfPartition_whiteRemoved P hr', hR',
      InfRowPyramidPartition.mem_ofEnds_whiteRemoved]
    exact le_rfl
  have hr0 : r0 ∈ P.alteredRows :=
    (mem_alteredRows_iff P r0).mpr ⟨_, (P.is_intra_stable r0 _ (himp _ hl')).1⟩
  have hR0 := InfRowPyramidPartition.eq_ofEnds_of_isSimple ((isSimple_iff P).mp hs r0 hr0)
  have hl0 : (false, R'.leftRemaining) ∈ (P.rowInfPartition hr0).blackRemoved :=
    (mem_rowInfPartition_blackRemoved P hr0 _).mpr (himp _ hl')
  have hu0 : (true, R'.rightRemaining) ∈ (P.rowInfPartition hr0).blackRemoved :=
    (mem_rowInfPartition_blackRemoved P hr0 _).mpr (himp _ hu')
  rw [hR0, InfRowPyramidPartition.mem_ofEnds_blackRemoved] at hl0 hu0
  exact ⟨hr0, hl0, hu0⟩

end InfAztecPyramidPartition

/-- Non-simple partition of `AD_∞` altering only the top row `⟨0, 0⟩` via
`nonSimpleInfRowExposed`, witnessing `remainingWhiteInAltered ≠ remainingBlackInAltered`. -/
def nonSimpleInfAztecExposed : InfAztecPyramidPartition where
  evenRemoved := { s | s.1 = ⟨0, 0⟩ }
  oddRemoved := { s | s.1 = ⟨0, 0⟩ ∧ s.2 ≠ (false, 0) }
  is_intra_stable _ _ h := ⟨h.1, h.1⟩
  is_inter_stable h _ _ hp := False.elim (Nat.succ_ne_zero h (congrArg Sigma.fst hp))
  row_dichotomy r := by
    by_cases hr : r = ⟨0, 0⟩
    · subst hr
      exact Or.inr ⟨by simp, Set.Finite.subset (Set.finite_singleton (false, 0)) fun p hp ↦ by
        simpa using hp⟩
    · exact Or.inl fun _ hp ↦ hr hp
  finite_alteredRows := (Set.finite_singleton (⟨0, 0⟩ : InfAztecRowIndex)).subset
    fun _ ⟨_, hp⟩ ↦ hp

@[simp, grind =] theorem mem_nonSimpleInfAztecExposed_evenRemoved
    (s : InfAztecRowIndex × (Bool × ℕ)) :
    s ∈ nonSimpleInfAztecExposed.evenRemoved ↔ s.1 = ⟨0, 0⟩ := Iff.rfl

@[simp, grind =] theorem mem_nonSimpleInfAztecExposed_oddRemoved
    (s : InfAztecRowIndex × (Bool × ℕ)) :
    s ∈ nonSimpleInfAztecExposed.oddRemoved ↔ s.1 = ⟨0, 0⟩ ∧ s.2 ≠ (false, 0) := Iff.rfl

/-- `nonSimpleInfAztecExposed` fails `IsSimple` and has `remainingWhiteInAltered = 0` vs.
`remainingBlackInAltered = 1`. -/
theorem nonSimpleInfAztecExposed_properties :
    ¬ nonSimpleInfAztecExposed.IsSimple ∧
      nonSimpleInfAztecExposed.remainingWhiteInAltered = 0 ∧
      nonSimpleInfAztecExposed.remainingBlackInAltered = 1 ∧
      nonSimpleInfAztecExposed.remainingWhiteInAltered ≠
        nonSimpleInfAztecExposed.remainingBlackInAltered := by
  have hA : nonSimpleInfAztecExposed.alteredRows = {⟨0, 0⟩} := by
    ext r; simp [InfAztecPyramidPartition.mem_alteredRows_iff]
  have hr₀ : (⟨0, 0⟩ : InfAztecRowIndex) ∈ nonSimpleInfAztecExposed.alteredRows := by simp [hA]
  have hrow : nonSimpleInfAztecExposed.rowInfPartition hr₀ = nonSimpleInfRowExposed := by
    ext p <;> simp only [InfAztecPyramidPartition.mem_rowInfPartition_whiteRemoved,
      InfAztecPyramidPartition.mem_rowInfPartition_blackRemoved,
      mem_nonSimpleInfAztecExposed_evenRemoved, mem_nonSimpleInfAztecExposed_oddRemoved,
      mem_nonSimpleInfRowExposed_whiteRemoved, mem_nonSimpleInfRowExposed_blackRemoved, true_and]
  have hns : ¬ nonSimpleInfAztecExposed.IsSimple := fun hs ↦
    nonSimpleInfRowExposed_properties.2.2.1 (hrow ▸ hs ⟨0, 0⟩ hr₀)
  have hattach : nonSimpleInfAztecExposed.alteredRows.attach = {⟨⟨0, 0⟩, hr₀⟩} := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (hA ▸ hr)
  have hW : nonSimpleInfAztecExposed.remainingWhiteInAltered = 0 := by
    rw [InfAztecPyramidPartition.remainingWhiteInAltered_def, hattach, Finset.sum_singleton, hrow,
      nonSimpleInfRowExposed_properties.2.2.2.1]
  have hB : nonSimpleInfAztecExposed.remainingBlackInAltered = 1 := by
    rw [InfAztecPyramidPartition.remainingBlackInAltered_def, hattach, Finset.sum_singleton, hrow,
      nonSimpleInfRowExposed_properties.2.2.2.2.1]
  exact ⟨hns, hW, hB, by omega⟩

end Papers.arxiv_1810_03699

end
