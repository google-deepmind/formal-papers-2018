module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jochen Burghardt,
"Simple Laws about Nonprominent Properties of Binary Relations",
arXiv:1806.05036 (v2), https://arxiv.org/abs/1806.05036v2. Original paper
copyright (c) 2018 Jochen Burghardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1806_05036.Defs

/-!
# Laws on Co-reflexivity, Reflexivity, Irreflexivity, Asymmetry, Symmetry, and Anti-transitivity

This module formalizes the relational laws of Subsections 4.1–4.5 and 4.7 together with the empty
and universal relation property catalogs of Section 5 of Jochen Burghardt, *Simple Laws about
Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`), working directly on
`SetRel X X`:

- Co-reflexivity laws: preservation of transitivity under union with a co-reflexive relation,
  characterizations of the identity relation `SetRel.id` via co-reflexivity combined with
  reflexivity or seriality, failure of the first semi-order property on nontrivial carriers,
  sufficient conditions forcing a co-reflexive relation to be empty, sufficient conditions for
  co-reflexivity, and necessary consequences of co-reflexivity.
- Reflexivity and irreflexivity laws: quasi-reflexivity of reflexive relations, incompatibilities
  of irreflexive, anti-transitive, and asymmetric relations with reflexivity and connexity on
  nonempty carriers, and sufficient conditions forcing an irreflexive, anti-transitive, or
  asymmetric relation to be empty.
- Asymmetry, symmetry, and anti-transitivity laws: sufficient and necessary conditions for
  asymmetry, incompatibility of asymmetry and transitivity with left or right seriality on finite
  nonempty carriers contrasted with the strict order `intLtRel` on `ℤ`, left-right
  equivalences for symmetric relations, emptiness of symmetric asymmetric relations, and
  implications and incompatibilities for anti-transitive relations.
- Complete property and negated-property profiles of the empty relation `(∅ : SetRel X X)` and the
  universal relation `(Set.univ : SetRel X X)`.

## Main declarations

- Co-reflexivity: `isTrans_union_of_isCorefl_left`,
  `isTrans_union_of_isCorefl_right`, `eq_id_iff_isCorefl_and_isRefl`,
  `eq_id_iff_isCorefl_and_isLeftSerial`, `eq_id_iff_isCorefl_and_isSerial`,
  `not_isSemiOrd1_id`, `not_isSemiOrd1_of_isCorefl_of_isRefl`,
  `not_isSemiOrd1_of_isCorefl_of_isLeftSerial`,
  `not_isSemiOrd1_of_isCorefl_of_isSerial`, `eq_empty_of_isCorefl_of_isSemiOrd2`,
  `eq_empty_of_isCorefl_of_isIncompTrans`,
  `isCorefl_of_isRightQuasiRefl_of_isLeftUnique`,
  `isCorefl_of_isLeftQuasiRefl_of_isRightUnique`,
  `isCorefl_of_isEuclidean_of_isLeftUnique`,
  `isCorefl_of_isLeftEuclidean_of_isRightUnique`,
  `isCorefl_of_isRefl_of_isLeftUnique`, `isCorefl_of_isRefl_of_isRightUnique`,
  `isCorefl_of_isSymm_of_isAntisymm`, `IsCorefl.isLeftEuclidean`,
  `IsCorefl.isEuclidean`, `IsCorefl.isLeftUnique`, `IsCorefl.isRightUnique`,
  `IsCorefl.isSymm`, `IsCorefl.isAntisymm`, `IsCorefl.isTrans`,
  `IsCorefl.isQuasiTrans`, `IsCorefl.not_isSemiConnex`,
  `IsCorefl.not_isConnex`, `IsCorefl.isLeftQuasiRefl`,
  `IsCorefl.isRightQuasiRefl`, `IsCorefl.isQuasiRefl`, `IsCorefl.isDense`.
- Reflexivity and irreflexivity: `isLeftQuasiRefl_of_isRefl`,
  `isRightQuasiRefl_of_isRefl`, `isQuasiRefl_of_isRefl`,
  `not_isRefl_of_isIrrefl`, `not_isRefl_of_isAntiTrans`,
  `not_isRefl_of_isAsymm`, `not_isConnex_of_isIrrefl`,
  `not_isConnex_of_isAntiTrans`, `not_isConnex_of_isAsymm`,
  `eq_empty_of_isIrrefl_of_isCorefl`, `eq_empty_of_isIrrefl_of_isLeftQuasiRefl`,
  `eq_empty_of_isIrrefl_of_isRightQuasiRefl`, `eq_empty_of_isIrrefl_of_isQuasiRefl`,
  `eq_empty_of_isIrrefl_of_isLeftEuclidean`, `eq_empty_of_isIrrefl_of_isEuclidean`,
  `eq_empty_of_isAntiTrans_of_isCorefl`,
  `eq_empty_of_isAntiTrans_of_isLeftQuasiRefl`,
  `eq_empty_of_isAntiTrans_of_isRightQuasiRefl`,
  `eq_empty_of_isAntiTrans_of_isQuasiRefl`,
  `eq_empty_of_isAntiTrans_of_isLeftEuclidean`,
  `eq_empty_of_isAntiTrans_of_isEuclidean`, `eq_empty_of_isAsymm_of_isCorefl`,
  `eq_empty_of_isAsymm_of_isLeftQuasiRefl`,
  `eq_empty_of_isAsymm_of_isRightQuasiRefl`, `eq_empty_of_isAsymm_of_isQuasiRefl`,
  `eq_empty_of_isAsymm_of_isLeftEuclidean`, `eq_empty_of_isAsymm_of_isEuclidean`.
- Asymmetry, symmetry, and anti-transitivity: `isAsymm_of_isIrrefl_of_isAntisymm`,
  `isAsymm_of_isIrrefl_of_isTrans`, `isAsymm_of_isIrrefl_of_isSemiOrd1`,
  `isAsymm_of_isAntiTrans_of_isAntisymm`, `isAsymm_of_isAntiTrans_of_isTrans`,
  `isAsymm_of_isAntiTrans_of_isSemiOrd1`, `IsAsymm.isIrrefl`,
  `IsAsymm.isAntisymm`, `not_isLeftSerial_of_isAsymm_of_isTrans`,
  `not_isSerial_of_isAsymm_of_isTrans`, `intLtRel`, `intLtRel_def`,
  `mem_intLtRel_iff`, `intLtRel_isAsymm_isTrans_isLeftSerial_isSerial`,
  `isLeftQuasiRefl_iff_isRightQuasiRefl_of_isSymm`,
  `isLeftEuclidean_iff_isEuclidean_of_isSymm`,
  `isLeftSerial_iff_isSerial_of_isSymm`, `isLeftUnique_iff_isRightUnique_of_isSymm`,
  `eq_empty_of_isSymm_of_isAsymm`, `IsAntiTrans.isIrrefl`,
  `isAntiTrans_of_isIrrefl_of_isLeftUnique`,
  `isAntiTrans_of_isIrrefl_of_isRightUnique`,
  `isAntiTrans_of_isAsymm_of_isLeftUnique`,
  `isAntiTrans_of_isAsymm_of_isRightUnique`,
  `not_isLeftSerial_of_isTrans_of_isAntiTrans`,
  `not_isSerial_of_isTrans_of_isAntiTrans`, `isSemiOrd2_of_isTrans_of_isAntiTrans`.
- Empty and universal relations: `isCorefl_empty`, `isLeftQuasiRefl_empty`,
  `isRightQuasiRefl_empty`, `isQuasiRefl_empty`, `isLeftEuclidean_empty`,
  `isEuclidean_empty`, `isLeftUnique_empty`, `isRightUnique_empty`,
  `isAntiTrans_empty`, `isAsymm_empty`, `isAntisymm_empty`,
  `isIrrefl_empty`, `isQuasiTrans_empty`, `isSemiOrd1_empty`,
  `isSemiOrd2_empty`, `isIncompTrans_empty`, `isDense_empty`,
  `empty_ne_univ`, `not_isLeftSerial_empty`, `not_isSerial_empty`,
  `not_isRefl_empty`, `not_isSemiConnex_empty`, `not_isConnex_empty`,
  `isLeftEuclidean_univ`, `isEuclidean_univ`, `isConnex_univ`,
  `isSemiConnex_univ`, `isQuasiTrans_univ`, `isSemiOrd1_univ`,
  `isSemiOrd2_univ`, `isLeftQuasiRefl_univ`, `isRightQuasiRefl_univ`,
  `isQuasiRefl_univ`, `isLeftSerial_univ`, `isSerial_univ`,
  `isDense_univ`, `isIncompTrans_univ`, `univ_ne_empty`,
  `not_isIrrefl_univ`, `not_isAntiTrans_univ`, `not_isAsymm_univ`,
  `not_isCorefl_univ`, `not_isAntisymm_univ`, `not_isLeftUnique_univ`,
  `not_isRightUnique_univ`.

## Source correspondence

- Subsection 4.1 (`\label{Co-reflexivity}`):
  - `\label{corefl 1}`: `isTrans_union_of_isCorefl_left`,
    `isTrans_union_of_isCorefl_right`.
  - `\label{corefl 2}`: `eq_id_iff_isCorefl_and_isRefl`,
    `eq_id_iff_isCorefl_and_isLeftSerial`, `eq_id_iff_isCorefl_and_isSerial`,
    `not_isSemiOrd1_id`, `not_isSemiOrd1_of_isCorefl_of_isRefl`,
    `not_isSemiOrd1_of_isCorefl_of_isLeftSerial`,
    `not_isSemiOrd1_of_isCorefl_of_isSerial`.
  - `\label{corefl 3}`: `eq_empty_of_isCorefl_of_isSemiOrd2`,
    `eq_empty_of_isCorefl_of_isIncompTrans`.
  - `\label{corefl 6}`: `isCorefl_of_isRightQuasiRefl_of_isLeftUnique`,
    `isCorefl_of_isLeftQuasiRefl_of_isRightUnique`,
    `isCorefl_of_isEuclidean_of_isLeftUnique`,
    `isCorefl_of_isLeftEuclidean_of_isRightUnique`,
    `isCorefl_of_isRefl_of_isLeftUnique`, `isCorefl_of_isRefl_of_isRightUnique`,
    `isCorefl_of_isSymm_of_isAntisymm`.
  - `\label{corefl 5}`: `IsCorefl.isLeftEuclidean`, `IsCorefl.isEuclidean`,
    `IsCorefl.isLeftUnique`, `IsCorefl.isRightUnique`, `IsCorefl.isSymm`,
    `IsCorefl.isAntisymm`, `IsCorefl.isTrans`, `IsCorefl.isQuasiTrans`,
    `IsCorefl.not_isSemiConnex`, `IsCorefl.not_isConnex`,
    `IsCorefl.isLeftQuasiRefl`, `IsCorefl.isRightQuasiRefl`,
    `IsCorefl.isQuasiRefl`, `IsCorefl.isDense`.
- Subsection 4.2 (`\label{Reflexivity}`):
  - `\label{quasiRefl 2}`: `isLeftQuasiRefl_of_isRefl`,
    `isRightQuasiRefl_of_isRefl`, `isQuasiRefl_of_isRefl`.
  - `\label{irrefl 2}`: `not_isRefl_of_isIrrefl`, `not_isRefl_of_isAntiTrans`,
    `not_isRefl_of_isAsymm`, `not_isConnex_of_isIrrefl`,
    `not_isConnex_of_isAntiTrans`, `not_isConnex_of_isAsymm`.
- Subsection 4.3 (`\label{Irreflexivity}`):
  - `\label{irrefl 1}`: `eq_empty_of_isIrrefl_of_isCorefl`,
    `eq_empty_of_isIrrefl_of_isLeftQuasiRefl`,
    `eq_empty_of_isIrrefl_of_isRightQuasiRefl`,
    `eq_empty_of_isIrrefl_of_isQuasiRefl`,
    `eq_empty_of_isIrrefl_of_isLeftEuclidean`, `eq_empty_of_isIrrefl_of_isEuclidean`,
    `eq_empty_of_isAntiTrans_of_isCorefl`,
    `eq_empty_of_isAntiTrans_of_isLeftQuasiRefl`,
    `eq_empty_of_isAntiTrans_of_isRightQuasiRefl`,
    `eq_empty_of_isAntiTrans_of_isQuasiRefl`,
    `eq_empty_of_isAntiTrans_of_isLeftEuclidean`,
    `eq_empty_of_isAntiTrans_of_isEuclidean`, `eq_empty_of_isAsymm_of_isCorefl`,
    `eq_empty_of_isAsymm_of_isLeftQuasiRefl`,
    `eq_empty_of_isAsymm_of_isRightQuasiRefl`, `eq_empty_of_isAsymm_of_isQuasiRefl`,
    `eq_empty_of_isAsymm_of_isLeftEuclidean`, `eq_empty_of_isAsymm_of_isEuclidean`.
- Subsection 4.4–4.5 & 4.7 (`\label{Asymmetry}`, `\label{Symmetry}`, `\label{Anti-transitivity}`):
  - `\label{asym 1a}`: `isAsymm_of_isIrrefl_of_isAntisymm`,
    `isAsymm_of_isIrrefl_of_isTrans`, `isAsymm_of_isIrrefl_of_isSemiOrd1`,
    `isAsymm_of_isAntiTrans_of_isAntisymm`, `isAsymm_of_isAntiTrans_of_isTrans`,
    `isAsymm_of_isAntiTrans_of_isSemiOrd1`.
  - `\label{asym 1b}`: `IsAsymm.isIrrefl`, `IsAsymm.isAntisymm`.
  - `\label{asym 3}`: `not_isLeftSerial_of_isAsymm_of_isTrans`,
    `not_isSerial_of_isAsymm_of_isTrans`, `intLtRel`, `intLtRel_def`,
    `mem_intLtRel_iff`, `intLtRel_isAsymm_isTrans_isLeftSerial_isSerial`.
  - `\label{sym 1}`, `\label{sym 2}`: `isLeftQuasiRefl_iff_isRightQuasiRefl_of_isSymm`,
    `isLeftEuclidean_iff_isEuclidean_of_isSymm`,
    `isLeftSerial_iff_isSerial_of_isSymm`,
    `isLeftUnique_iff_isRightUnique_of_isSymm`, `eq_empty_of_isSymm_of_isAsymm`.
  - `\label{antitrans 1}`, `\label{antitrans 3}`, `\label{antitrans 4}`:
    `IsAntiTrans.isIrrefl`, `isAntiTrans_of_isIrrefl_of_isLeftUnique`,
    `isAntiTrans_of_isIrrefl_of_isRightUnique`,
    `isAntiTrans_of_isAsymm_of_isLeftUnique`,
    `isAntiTrans_of_isAsymm_of_isRightUnique`,
    `not_isLeftSerial_of_isTrans_of_isAntiTrans`,
    `not_isSerial_of_isTrans_of_isAntiTrans`, `isAsymm_of_isAntiTrans_of_isTrans`,
    `isSemiOrd2_of_isTrans_of_isAntiTrans`.
- Section 5 (`\label{Examples}`):
  - `\label{empty}`: `isCorefl_empty`, `isLeftQuasiRefl_empty`,
    `isRightQuasiRefl_empty`, `isQuasiRefl_empty`, `isLeftEuclidean_empty`,
    `isEuclidean_empty`, `isLeftUnique_empty`, `isRightUnique_empty`,
    `SetRel.isSymm_empty` (`Mathlib.Basic.Rel`), `isAntiTrans_empty`,
    `isAsymm_empty`, `isAntisymm_empty`, `isIrrefl_empty`,
    `SetRel.isTrans_empty` (`Mathlib.Basic.Rel`), `isQuasiTrans_empty`,
    `isSemiOrd1_empty`, `isSemiOrd2_empty`, `isIncompTrans_empty`,
    `isDense_empty`, `empty_ne_univ`, `not_isLeftSerial_empty`,
    `not_isSerial_empty`, `not_isRefl_empty`, `not_isSemiConnex_empty`,
    `not_isConnex_empty`.
  - `\label{univ}`: `isLeftEuclidean_univ`, `isEuclidean_univ`,
    `SetRel.isSymm_univ` (`Mathlib.Basic.Rel`), `isConnex_univ`,
    `isSemiConnex_univ`, `SetRel.isTrans_univ` (`Mathlib.Basic.Rel`),
    `isQuasiTrans_univ`, `isSemiOrd1_univ`, `isSemiOrd2_univ`,
    `SetRel.isRefl_univ` (`Mathlib.Basic.Rel`), `isLeftQuasiRefl_univ`,
    `isRightQuasiRefl_univ`, `isQuasiRefl_univ`, `isLeftSerial_univ`,
    `isSerial_univ`, `isDense_univ`, `isIncompTrans_univ`,
    `univ_ne_empty`, `not_isIrrefl_univ`, `not_isAntiTrans_univ`,
    `not_isAsymm_univ`, `not_isCorefl_univ`, `not_isAntisymm_univ`,
    `not_isLeftUnique_univ`, `not_isRightUnique_univ`.

## Formalization Notes

- Subsection 4.4, Lemma 14 (`arXiv:1806.05036v2`): on the empty carrier `X = Empty`,
  the empty relation is asymmetric, transitive, left serial, and right serial. The
  formalized statements `not_isSerial_of_isAsymm_of_isTrans` and
  `not_isLeftSerial_of_isAsymm_of_isTrans` include the explicit boundary guard
  `[Nonempty X]` alongside `[Finite X]`, matching Lemma 57.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

/-! ### Co-reflexivity -/

section Coreflexivity

variable {X : Type*}

/-- The union `C ∪ T` of a co-reflexive relation `C` and a transitive relation `T` is transitive.
-/
theorem isTrans_union_of_isCorefl_left {C T : SetRel X X} (hC : IsCorefl C) (hT : T.IsTrans) :
    (C ∪ T).IsTrans := by
  refine isTrans_iff.mpr fun x y z hxy hyz ↦ ?_
  rcases hxy with hxyC | hxyT <;> rcases hyz with hyzC | hyzT
  · obtain rfl := isCorefl_iff.mp hC hxyC; exact .inl hyzC
  · obtain rfl := isCorefl_iff.mp hC hxyC; exact .inr hyzT
  · obtain rfl := isCorefl_iff.mp hC hyzC; exact .inr hxyT
  · exact .inr (isTrans_iff.mp hT hxyT hyzT)

/-- The union `T ∪ C` of a transitive relation `T` and a co-reflexive relation `C` is transitive.
-/
theorem isTrans_union_of_isCorefl_right {T C : SetRel X X} (hT : T.IsTrans) (hC : IsCorefl C) :
    (T ∪ C).IsTrans :=
  Set.union_comm C T ▸ isTrans_union_of_isCorefl_left hC hT

/-- A relation `R : SetRel X X` equals the identity relation `SetRel.id` if and only if `R` is both
co-reflexive and reflexive. -/
theorem eq_id_iff_isCorefl_and_isRefl {R : SetRel X X} :
    R = SetRel.id ↔ IsCorefl R ∧ R.IsRefl := by
  refine ⟨?_, fun ⟨hC, hR⟩ ↦ Set.ext fun ⟨x, y⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isCorefl_iff.mpr fun _ _ h ↦ mem_id.mp h, isRefl_iff.mpr fun _ ↦ mem_id.mpr rfl⟩
  · refine ⟨fun hxy ↦ mem_id.mpr (isCorefl_iff.mp hC hxy), fun hxy ↦ ?_⟩
    obtain rfl := mem_id.mp hxy; exact isRefl_iff.mp hR x

/-- A relation `R : SetRel X X` equals the identity relation `SetRel.id` if and only if `R` is both
co-reflexive and left serial. -/
theorem eq_id_iff_isCorefl_and_isLeftSerial {R : SetRel X X} :
    R = SetRel.id ↔ IsCorefl R ∧ IsLeftSerial R := by
  refine ⟨?_, fun ⟨hC, hLS⟩ ↦ eq_id_iff_isCorefl_and_isRefl.mpr ⟨hC, isRefl_iff.mpr fun x ↦ ?_⟩⟩
  · rintro rfl
    exact ⟨isCorefl_iff.mpr fun _ _ h ↦ mem_id.mp h,
      isLeftSerial_iff.mpr fun y ↦ ⟨y, mem_id.mpr rfl⟩⟩
  · obtain ⟨x', hx'⟩ := isLeftSerial_iff.mp hLS x
    obtain rfl := isCorefl_iff.mp hC hx'; exact hx'

/-- A relation `R : SetRel X X` equals the identity relation `SetRel.id` if and only if `R` is both
co-reflexive and right serial. -/
theorem eq_id_iff_isCorefl_and_isSerial {R : SetRel X X} :
    R = SetRel.id ↔ IsCorefl R ∧ R.IsSerial := by
  refine ⟨?_, fun ⟨hC, hS⟩ ↦ eq_id_iff_isCorefl_and_isRefl.mpr ⟨hC, isRefl_iff.mpr fun x ↦ ?_⟩⟩
  · rintro rfl
    exact ⟨isCorefl_iff.mpr fun _ _ h ↦ mem_id.mp h,
      isSerial_iff.mpr fun x ↦ ⟨x, mem_id.mpr rfl⟩⟩
  · obtain ⟨y, hy⟩ := isSerial_iff.mp hS x
    obtain rfl := isCorefl_iff.mp hC hy
    exact hy

/-- On a nontrivial carrier `X`, the identity relation `SetRel.id` does not satisfy the first
semi-order property. -/
theorem not_isSemiOrd1_id [Nontrivial X] : ¬ IsSemiOrd1 (SetRel.id : SetRel X X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  intro h
  exact hxy (mem_id.mp (isSemiOrd1_iff.mp h (mem_id.mpr rfl)
    (fun h' ↦ hxy (mem_id.mp h')) (fun h' ↦ hxy (mem_id.mp h').symm) (mem_id.mpr rfl)))

/-- On a nontrivial carrier `X`, no relation can be simultaneously co-reflexive, reflexive, and a
model of the first semi-order property. -/
theorem not_isSemiOrd1_of_isCorefl_of_isRefl [Nontrivial X] {R : SetRel X X}
    (hC : IsCorefl R) (hR : R.IsRefl) : ¬ IsSemiOrd1 R :=
  (eq_id_iff_isCorefl_and_isRefl.mpr ⟨hC, hR⟩).symm ▸ not_isSemiOrd1_id

/-- On a nontrivial carrier `X`, no relation can be simultaneously co-reflexive, left serial, and a
model of the first semi-order property. -/
theorem not_isSemiOrd1_of_isCorefl_of_isLeftSerial [Nontrivial X] {R : SetRel X X}
    (hC : IsCorefl R) (hLS : IsLeftSerial R) : ¬ IsSemiOrd1 R :=
  (eq_id_iff_isCorefl_and_isLeftSerial.mpr ⟨hC, hLS⟩).symm ▸ not_isSemiOrd1_id

/-- On a nontrivial carrier `X`, no relation can be simultaneously co-reflexive, right serial, and
a model of the first semi-order property. -/
theorem not_isSemiOrd1_of_isCorefl_of_isSerial [Nontrivial X] {R : SetRel X X}
    (hC : IsCorefl R) (hS : R.IsSerial) : ¬ IsSemiOrd1 R :=
  (eq_id_iff_isCorefl_and_isSerial.mpr ⟨hC, hS⟩).symm ▸ not_isSemiOrd1_id

/-- On a nontrivial carrier `X`, every co-reflexive relation satisfying the second semi-order
property is empty. -/
theorem eq_empty_of_isCorefl_of_isSemiOrd2 [Nontrivial X] {R : SetRel X X}
    (hC : IsCorefl R) (hS2 : IsSemiOrd2 R) : R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl := isCorefl_iff.mp hC hxy
  obtain ⟨w, hw⟩ := exists_ne x
  rcases isSemiOrd2_iff.mp hS2 (w := w) hxy hxy with h | h | h | h | h | h
  · exact hw (isCorefl_iff.mp hC h)
  · exact hw (isCorefl_iff.mp hC h).symm
  · exact hw (isCorefl_iff.mp hC h)
  · exact hw (isCorefl_iff.mp hC h).symm
  · exact hw (isCorefl_iff.mp hC h)
  · exact hw (isCorefl_iff.mp hC h).symm

/-- On a nontrivial carrier `X`, every co-reflexive and incomparability-transitive relation is
empty. -/
theorem eq_empty_of_isCorefl_of_isIncompTrans [Nontrivial X] {R : SetRel X X}
    (hC : IsCorefl R) (hIT : IsIncompTrans R) : R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl := isCorefl_iff.mp hC hxy
  obtain ⟨w, hw⟩ := exists_ne x
  have hwx : (w, x) ∉ R := fun h ↦ hw (isCorefl_iff.mp hC h)
  have hxw : (x, w) ∉ R := fun h ↦ hw (isCorefl_iff.mp hC h).symm
  exact (isIncompTrans_iff.mp hIT hxw hwx hwx hxw).1 hxy

/-- Every right quasi-reflexive and left unique relation is co-reflexive. -/
theorem isCorefl_of_isRightQuasiRefl_of_isLeftUnique {R : SetRel X X}
    (hRQ : IsRightQuasiRefl R) (hLU : IsLeftUnique R) : IsCorefl R :=
  isCorefl_iff.mpr fun _ _ hxy ↦ isLeftUnique_iff.mp hLU hxy (isRightQuasiRefl_iff.mp hRQ hxy)

/-- Every left quasi-reflexive and right unique relation is co-reflexive. -/
theorem isCorefl_of_isLeftQuasiRefl_of_isRightUnique {R : SetRel X X}
    (hLQ : IsLeftQuasiRefl R) (hRU : IsRightUnique R) : IsCorefl R :=
  isCorefl_iff.mpr fun _ _ hxy ↦ isRightUnique_iff.mp hRU (isLeftQuasiRefl_iff.mp hLQ hxy) hxy

/-- Every right Euclidean and left unique relation is co-reflexive. -/
theorem isCorefl_of_isEuclidean_of_isLeftUnique {R : SetRel X X}
    (hE : R.IsEuclidean) (hLU : IsLeftUnique R) : IsCorefl R :=
  isCorefl_of_isRightQuasiRefl_of_isLeftUnique
    (isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp hE hxy hxy) hLU

/-- Every left Euclidean and right unique relation is co-reflexive. -/
theorem isCorefl_of_isLeftEuclidean_of_isRightUnique {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hRU : IsRightUnique R) : IsCorefl R :=
  isCorefl_of_isLeftQuasiRefl_of_isRightUnique
    (isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hLE hxy hxy) hRU

/-- Every reflexive and left unique relation is co-reflexive. -/
theorem isCorefl_of_isRefl_of_isLeftUnique {R : SetRel X X}
    (hR : R.IsRefl) (hLU : IsLeftUnique R) : IsCorefl R :=
  isCorefl_of_isRightQuasiRefl_of_isLeftUnique
    (isRightQuasiRefl_iff.mpr fun _ y _ ↦ isRefl_iff.mp hR y) hLU

/-- Every reflexive and right unique relation is co-reflexive. -/
theorem isCorefl_of_isRefl_of_isRightUnique {R : SetRel X X}
    (hR : R.IsRefl) (hRU : IsRightUnique R) : IsCorefl R :=
  isCorefl_of_isLeftQuasiRefl_of_isRightUnique
    (isLeftQuasiRefl_iff.mpr fun x _ _ ↦ isRefl_iff.mp hR x) hRU

/-- Every symmetric and anti-symmetric relation is co-reflexive. -/
theorem isCorefl_of_isSymm_of_isAntisymm {R : SetRel X X}
    (hS : R.IsSymm) (hAS : IsAntisymm R) : IsCorefl R :=
  isCorefl_iff.mpr fun _ _ hxy ↦ isAntisymm_iff_eq.mp hAS hxy (isSymm_iff.mp hS hxy)

/-- Every co-reflexive relation is left Euclidean. -/
theorem IsCorefl.isLeftEuclidean {R : SetRel X X} (h : IsCorefl R) : IsLeftEuclidean R :=
  isLeftEuclidean_iff.mpr fun _ _ _ hyx hzx ↦ by
    obtain rfl := isCorefl_iff.mp h hyx
    obtain rfl := isCorefl_iff.mp h hzx
    exact hyx

/-- Every co-reflexive relation is right Euclidean. -/
theorem IsCorefl.isEuclidean {R : SetRel X X} (h : IsCorefl R) : R.IsEuclidean :=
  isEuclidean_iff.mpr fun _ _ _ hxy hxz ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact hxz

/-- Every co-reflexive relation is left unique. -/
theorem IsCorefl.isLeftUnique {R : SetRel X X} (h : IsCorefl R) : IsLeftUnique R :=
  isLeftUnique_iff.mpr fun _ _ _ hx₁ hx₂ ↦
    (isCorefl_iff.mp h hx₁).trans (isCorefl_iff.mp h hx₂).symm

/-- Every co-reflexive relation is right unique. -/
theorem IsCorefl.isRightUnique {R : SetRel X X} (h : IsCorefl R) : IsRightUnique R :=
  isRightUnique_iff.mpr fun _ _ _ hy₁ hy₂ ↦
    (isCorefl_iff.mp h hy₁).symm.trans (isCorefl_iff.mp h hy₂)

/-- Every co-reflexive relation is symmetric. -/
theorem IsCorefl.isSymm {R : SetRel X X} (h : IsCorefl R) : R.IsSymm :=
  isSymm_iff.mpr fun _ _ hxy ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact hxy

/-- Every co-reflexive relation is anti-symmetric. -/
theorem IsCorefl.isAntisymm {R : SetRel X X} (h : IsCorefl R) : IsAntisymm R :=
  isAntisymm_iff_eq.mpr fun _ _ hxy _ ↦ isCorefl_iff.mp h hxy

/-- Every co-reflexive relation is transitive. -/
theorem IsCorefl.isTrans {R : SetRel X X} (h : IsCorefl R) : R.IsTrans :=
  isTrans_iff.mpr fun _ _ _ hxy hyz ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact hyz

/-- Every co-reflexive relation is quasi-transitive. -/
theorem IsCorefl.isQuasiTrans {R : SetRel X X} (h : IsCorefl R) : IsQuasiTrans R :=
  isQuasiTrans_iff.mpr fun _ _ _ hxy hyx _ _ ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact absurd hxy hyx

/-- On a nontrivial carrier `X`, no co-reflexive relation is semi-connex. -/
theorem IsCorefl.not_isSemiConnex [Nontrivial X] {R : SetRel X X} (h : IsCorefl R) :
    ¬ IsSemiConnex R := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  intro hsc
  rcases isSemiConnex_iff.mp hsc x y with h' | h' | h'
  · exact hxy (isCorefl_iff.mp h h')
  · exact hxy (isCorefl_iff.mp h h').symm
  · exact hxy h'

/-- On a nontrivial carrier `X`, no co-reflexive relation is connex. -/
theorem IsCorefl.not_isConnex [Nontrivial X] {R : SetRel X X} (h : IsCorefl R) : ¬ IsConnex R :=
  fun hc ↦ h.not_isSemiConnex (isSemiConnex_iff.mpr fun x y ↦ (isConnex_iff.mp hc x y).imp id .inl)

/-- Every co-reflexive relation is left quasi-reflexive. -/
theorem IsCorefl.isLeftQuasiRefl {R : SetRel X X} (h : IsCorefl R) : IsLeftQuasiRefl R :=
  isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact hxy

/-- Every co-reflexive relation is right quasi-reflexive. -/
theorem IsCorefl.isRightQuasiRefl {R : SetRel X X} (h : IsCorefl R) : IsRightQuasiRefl R :=
  isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ by
    obtain rfl := isCorefl_iff.mp h hxy
    exact hxy

/-- Every co-reflexive relation is quasi-reflexive. -/
theorem IsCorefl.isQuasiRefl {R : SetRel X X} (h : IsCorefl R) : IsQuasiRefl R :=
  isQuasiRefl_iff.mpr ⟨h.isLeftQuasiRefl, h.isRightQuasiRefl⟩

/-- Every co-reflexive relation is dense. -/
theorem IsCorefl.isDense {R : SetRel X X} (h : IsCorefl R) : IsDense R :=
  isDense_iff.mpr fun x _ ↦ ⟨x, fun hxz ↦ by
    obtain rfl := isCorefl_iff.mp h hxz
    exact ⟨hxz, hxz⟩⟩

end Coreflexivity

/-! ### Reflexivity -/

section Reflexivity

variable {X : Type*}

/-- Every reflexive relation is left quasi-reflexive. -/
theorem isLeftQuasiRefl_of_isRefl {R : SetRel X X} (h : R.IsRefl) : IsLeftQuasiRefl R :=
  isLeftQuasiRefl_iff.mpr fun x _ _ ↦ isRefl_iff.mp h x

/-- Every reflexive relation is right quasi-reflexive. -/
theorem isRightQuasiRefl_of_isRefl {R : SetRel X X} (h : R.IsRefl) : IsRightQuasiRefl R :=
  isRightQuasiRefl_iff.mpr fun _ y _ ↦ isRefl_iff.mp h y

/-- Every reflexive relation is quasi-reflexive. -/
theorem isQuasiRefl_of_isRefl {R : SetRel X X} (h : R.IsRefl) : IsQuasiRefl R :=
  isQuasiRefl_iff.mpr ⟨isLeftQuasiRefl_of_isRefl h, isRightQuasiRefl_of_isRefl h⟩

/-- On a nonempty carrier `X`, no irreflexive relation is reflexive. -/
theorem not_isRefl_of_isIrrefl [Nonempty X] {R : SetRel X X} (h : R.IsIrrefl) : ¬ R.IsRefl := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact fun hR ↦ isIrrefl_iff.mp h x (isRefl_iff.mp hR x)

/-- On a nonempty carrier `X`, no anti-transitive relation is reflexive. -/
theorem not_isRefl_of_isAntiTrans [Nonempty X] {R : SetRel X X} (h : IsAntiTrans R) :
    ¬ R.IsRefl :=
  not_isRefl_of_isIrrefl (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp h hxx hxx hxx)

/-- On a nonempty carrier `X`, no asymmetric relation is reflexive. -/
theorem not_isRefl_of_isAsymm [Nonempty X] {R : SetRel X X} (h : IsAsymm R) : ¬ R.IsRefl :=
  not_isRefl_of_isIrrefl (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp h hxx hxx)

/-- On a nonempty carrier `X`, no irreflexive relation is connex. -/
theorem not_isConnex_of_isIrrefl [Nonempty X] {R : SetRel X X} (h : R.IsIrrefl) : ¬ IsConnex R :=
  fun hc ↦ not_isRefl_of_isIrrefl h
    (isRefl_iff.mpr fun x ↦ (isConnex_iff.mp hc x x).elim id id)

/-- On a nonempty carrier `X`, no anti-transitive relation is connex. -/
theorem not_isConnex_of_isAntiTrans [Nonempty X] {R : SetRel X X} (h : IsAntiTrans R) :
    ¬ IsConnex R :=
  not_isConnex_of_isIrrefl (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp h hxx hxx hxx)

/-- On a nonempty carrier `X`, no asymmetric relation is connex. -/
theorem not_isConnex_of_isAsymm [Nonempty X] {R : SetRel X X} (h : IsAsymm R) : ¬ IsConnex R :=
  not_isConnex_of_isIrrefl (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp h hxx hxx)

end Reflexivity

/-! ### Irreflexivity -/

section Irreflexivity

variable {X : Type*}

/-- Every irreflexive and co-reflexive relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isCorefl {R : SetRel X X}
    (hI : R.IsIrrefl) (hC : IsCorefl R) : R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl := isCorefl_iff.mp hC hxy
  exact isIrrefl_iff.mp hI x hxy

/-- Every irreflexive and left quasi-reflexive relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isLeftQuasiRefl {R : SetRel X X}
    (hI : R.IsIrrefl) (hLQ : IsLeftQuasiRefl R) : R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, _⟩ hxy ↦
    isIrrefl_iff.mp hI x (isLeftQuasiRefl_iff.mp hLQ hxy)

/-- Every irreflexive and right quasi-reflexive relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isRightQuasiRefl {R : SetRel X X}
    (hI : R.IsIrrefl) (hRQ : IsRightQuasiRefl R) : R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, y⟩ hxy ↦
    isIrrefl_iff.mp hI y (isRightQuasiRefl_iff.mp hRQ hxy)

/-- Every irreflexive and quasi-reflexive relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isQuasiRefl {R : SetRel X X}
    (hI : R.IsIrrefl) (hQ : IsQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftQuasiRefl hI (isQuasiRefl_iff.mp hQ).1

/-- Every irreflexive and left Euclidean relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isLeftEuclidean {R : SetRel X X}
    (hI : R.IsIrrefl) (hLE : IsLeftEuclidean R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftQuasiRefl hI
    (isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hLE hxy hxy)

/-- Every irreflexive and right Euclidean relation is empty. -/
theorem eq_empty_of_isIrrefl_of_isEuclidean {R : SetRel X X}
    (hI : R.IsIrrefl) (hE : R.IsEuclidean) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isRightQuasiRefl hI
    (isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp hE hxy hxy)

/-- Every anti-transitive and co-reflexive relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isCorefl {R : SetRel X X}
    (hAT : IsAntiTrans R) (hC : IsCorefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isCorefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hC

/-- Every anti-transitive and left quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isLeftQuasiRefl {R : SetRel X X}
    (hAT : IsAntiTrans R) (hLQ : IsLeftQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftQuasiRefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hLQ

/-- Every anti-transitive and right quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isRightQuasiRefl {R : SetRel X X}
    (hAT : IsAntiTrans R) (hRQ : IsRightQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isRightQuasiRefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hRQ

/-- Every anti-transitive and quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isQuasiRefl {R : SetRel X X}
    (hAT : IsAntiTrans R) (hQ : IsQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isQuasiRefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hQ

/-- Every anti-transitive and left Euclidean relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isLeftEuclidean {R : SetRel X X}
    (hAT : IsAntiTrans R) (hLE : IsLeftEuclidean R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftEuclidean
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hLE

/-- Every anti-transitive and right Euclidean relation is empty. -/
theorem eq_empty_of_isAntiTrans_of_isEuclidean {R : SetRel X X}
    (hAT : IsAntiTrans R) (hE : R.IsEuclidean) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isEuclidean
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hE

/-- Every asymmetric and co-reflexive relation is empty. -/
theorem eq_empty_of_isAsymm_of_isCorefl {R : SetRel X X}
    (hA : IsAsymm R) (hC : IsCorefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isCorefl (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hC

/-- Every asymmetric and left quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAsymm_of_isLeftQuasiRefl {R : SetRel X X}
    (hA : IsAsymm R) (hLQ : IsLeftQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftQuasiRefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hLQ

/-- Every asymmetric and right quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAsymm_of_isRightQuasiRefl {R : SetRel X X}
    (hA : IsAsymm R) (hRQ : IsRightQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isRightQuasiRefl
    (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hRQ

/-- Every asymmetric and quasi-reflexive relation is empty. -/
theorem eq_empty_of_isAsymm_of_isQuasiRefl {R : SetRel X X}
    (hA : IsAsymm R) (hQ : IsQuasiRefl R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isQuasiRefl (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hQ

/-- Every asymmetric and left Euclidean relation is empty. -/
theorem eq_empty_of_isAsymm_of_isLeftEuclidean {R : SetRel X X}
    (hA : IsAsymm R) (hLE : IsLeftEuclidean R) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isLeftEuclidean
    (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hLE

/-- Every asymmetric and right Euclidean relation is empty. -/
theorem eq_empty_of_isAsymm_of_isEuclidean {R : SetRel X X}
    (hA : IsAsymm R) (hE : R.IsEuclidean) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isEuclidean
    (isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp hA hxx hxx) hE

end Irreflexivity

/-! ### Asymmetry -/

section Asymmetry

variable {X : Type*}

/-- Every irreflexive and anti-symmetric relation is asymmetric. -/
theorem isAsymm_of_isIrrefl_of_isAntisymm {R : SetRel X X}
    (hI : R.IsIrrefl) (hAS : IsAntisymm R) : IsAsymm R :=
  isAsymm_iff.mpr fun x _ hxy hyx ↦
    isIrrefl_iff.mp hI x (isAntisymm_iff_eq.mp hAS hxy hyx ▸ hyx)

/-- Every irreflexive and transitive relation is asymmetric. -/
theorem isAsymm_of_isIrrefl_of_isTrans {R : SetRel X X}
    (hI : R.IsIrrefl) (hT : R.IsTrans) : IsAsymm R :=
  isAsymm_iff.mpr fun x _ hxy hyx ↦ isIrrefl_iff.mp hI x (isTrans_iff.mp hT hxy hyx)

/-- Every irreflexive relation satisfying the first semi-order property is asymmetric. -/
theorem isAsymm_of_isIrrefl_of_isSemiOrd1 {R : SetRel X X}
    (hI : R.IsIrrefl) (hS1 : IsSemiOrd1 R) : IsAsymm R :=
  isAsymm_iff.mpr fun x y hxy hyx ↦ isIrrefl_iff.mp hI x
    (isSemiOrd1_iff.mp hS1 hxy (isIrrefl_iff.mp hI y) (isIrrefl_iff.mp hI y) hyx)

/-- Every anti-transitive and anti-symmetric relation is asymmetric. -/
theorem isAsymm_of_isAntiTrans_of_isAntisymm {R : SetRel X X}
    (hAT : IsAntiTrans R) (hAS : IsAntisymm R) : IsAsymm R :=
  isAsymm_of_isIrrefl_of_isAntisymm
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hAS

/-- Every anti-transitive and transitive relation is asymmetric. -/
theorem isAsymm_of_isAntiTrans_of_isTrans {R : SetRel X X}
    (hAT : IsAntiTrans R) (hT : R.IsTrans) : IsAsymm R :=
  isAsymm_of_isIrrefl_of_isTrans
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hT

/-- Every anti-transitive relation satisfying the first semi-order property is asymmetric. -/
theorem isAsymm_of_isAntiTrans_of_isSemiOrd1 {R : SetRel X X}
    (hAT : IsAntiTrans R) (hS1 : IsSemiOrd1 R) : IsAsymm R :=
  isAsymm_of_isIrrefl_of_isSemiOrd1
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hAT hxx hxx hxx) hS1

/-- Every asymmetric relation is irreflexive. -/
theorem IsAsymm.isIrrefl {R : SetRel X X} (h : IsAsymm R) : R.IsIrrefl :=
  isIrrefl_iff.mpr fun _ hxx ↦ isAsymm_iff.mp h hxx hxx

/-- Every asymmetric relation is anti-symmetric. -/
theorem IsAsymm.isAntisymm {R : SetRel X X} (h : IsAsymm R) : IsAntisymm R :=
  isAntisymm_iff.mpr fun _ _ hxy _ ↦ isAsymm_iff.mp h hxy

private lemma iterate_succ_mem_of_isTrans {R : SetRel X X} (hT : R.IsTrans) {f : X → X}
    (hf : ∀ x : X, (x, f x) ∈ R) : ∀ (n : ℕ) (x : X), (x, f^[n + 1] x) ∈ R
  | 0, x => hf x
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact isTrans_iff.mp hT (iterate_succ_mem_of_isTrans hT hf n x) (hf (f^[n + 1] x))

/-- On a finite nonempty carrier `X`, no asymmetric and transitive relation is right serial. -/
theorem not_isSerial_of_isAsymm_of_isTrans [Nonempty X] [Finite X] {R : SetRel X X}
    (hA : IsAsymm R) (hT : R.IsTrans) : ¬ R.IsSerial := by
  intro hS
  choose f hf using isSerial_iff.mp hS
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ f^[n] x₀) :=
    not_injective_infinite_finite (fun n : ℕ ↦ f^[n] x₀)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨m, n, heq, hmn⟩ := hnotinj
  have hstep : ∀ {a b : ℕ}, a < b → f^[a] x₀ = f^[b] x₀ → False := by
    intro a b hab hfab
    have hadd : (b - a - 1 + 1) + a = b := by omega
    have hmem : (f^[a] x₀, f^[b] x₀) ∈ R := by
      rw [← hadd, Function.iterate_add_apply]
      exact iterate_succ_mem_of_isTrans hT hf (b - a - 1) (f^[a] x₀)
    rw [hfab] at hmem
    exact isIrrefl_iff.mp hA.isIrrefl (f^[b] x₀) hmem
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · exact hstep hlt heq
  · exact hstep hgt heq.symm

/-- On a finite nonempty carrier `X`, no asymmetric and transitive relation is left serial. -/
theorem not_isLeftSerial_of_isAsymm_of_isTrans [Nonempty X] [Finite X] {R : SetRel X X}
    (hA : IsAsymm R) (hT : R.IsTrans) : ¬ IsLeftSerial R :=
  fun hLS ↦ not_isSerial_of_isAsymm_of_isTrans (isAsymm_inv.mpr hA) (isTrans_inv.mpr hT)
    (isSerial_inv.mpr hLS)

/-- The usual strict order `<` on `ℤ` packaged as a homogeneous binary relation `SetRel ℤ ℤ`. -/
def intLtRel : SetRel ℤ ℤ := {p : ℤ × ℤ | p.1 < p.2}

/-- Definitional expansion of `intLtRel`. -/
lemma intLtRel_def : intLtRel = {p : ℤ × ℤ | p.1 < p.2} := rfl

/-- Membership characterization for `intLtRel`: `(x, y) ∈ intLtRel` iff `x < y`. -/
@[scoped simp, grind =] theorem mem_intLtRel_iff {x y : ℤ} : (x, y) ∈ intLtRel ↔ x < y := Iff.rfl

/-- On the infinite carrier `ℤ`, the strict order `intLtRel` is simultaneously asymmetric,
transitive, left serial, and right serial. -/
theorem intLtRel_isAsymm_isTrans_isLeftSerial_isSerial :
    IsAsymm intLtRel ∧ intLtRel.IsTrans ∧ IsLeftSerial intLtRel ∧ intLtRel.IsSerial :=
  ⟨isAsymm_iff.mpr fun _ _ hxy hyx ↦ Int.lt_asymm hxy hyx,
    isTrans_iff.mpr fun _ _ _ hxy hyz ↦ Int.lt_trans hxy hyz,
    isLeftSerial_iff.mpr fun y ↦ ⟨y - 1, mem_intLtRel_iff.mpr (by omega)⟩,
    isSerial_iff.mpr fun x ↦ ⟨x + 1, mem_intLtRel_iff.mpr (by omega)⟩⟩

end Asymmetry

/-! ### Symmetry -/

section Symmetry

variable {X : Type*}

/-- A symmetric relation is left quasi-reflexive if and only if it is right quasi-reflexive. -/
theorem isLeftQuasiRefl_iff_isRightQuasiRefl_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    IsLeftQuasiRefl R ↔ IsRightQuasiRefl R :=
  ⟨fun h ↦ isRightQuasiRefl_iff.mpr fun _ _ hxy ↦
      isLeftQuasiRefl_iff.mp h (isSymm_iff.mp hS hxy),
    fun h ↦ isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦
      isRightQuasiRefl_iff.mp h (isSymm_iff.mp hS hxy)⟩

/-- A symmetric relation is left Euclidean if and only if it is right Euclidean. -/
theorem isLeftEuclidean_iff_isEuclidean_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    IsLeftEuclidean R ↔ R.IsEuclidean :=
  ⟨fun h ↦ isEuclidean_iff.mpr fun _ _ _ hxy hxz ↦
      isLeftEuclidean_iff.mp h (isSymm_iff.mp hS hxy) (isSymm_iff.mp hS hxz),
    fun h ↦ isLeftEuclidean_iff.mpr fun _ _ _ hyx hzx ↦
      isEuclidean_iff.mp h (isSymm_iff.mp hS hyx) (isSymm_iff.mp hS hzx)⟩

/-- A symmetric relation is left serial if and only if it is right serial. -/
theorem isLeftSerial_iff_isSerial_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    IsLeftSerial R ↔ R.IsSerial :=
  ⟨fun h ↦ isSerial_iff.mpr fun x ↦
      let ⟨y, hyx⟩ := isLeftSerial_iff.mp h x; ⟨y, isSymm_iff.mp hS hyx⟩,
    fun h ↦ isLeftSerial_iff.mpr fun y ↦
      let ⟨x, hyx⟩ := isSerial_iff.mp h y; ⟨x, isSymm_iff.mp hS hyx⟩⟩

/-- A symmetric relation is left unique if and only if it is right unique. -/
theorem isLeftUnique_iff_isRightUnique_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    IsLeftUnique R ↔ IsRightUnique R :=
  ⟨fun h ↦ isRightUnique_iff.mpr fun _ _ _ hy₁ hy₂ ↦
      isLeftUnique_iff.mp h (isSymm_iff.mp hS hy₁) (isSymm_iff.mp hS hy₂),
    fun h ↦ isLeftUnique_iff.mpr fun _ _ _ hx₁ hx₂ ↦
      isRightUnique_iff.mp h (isSymm_iff.mp hS hx₁) (isSymm_iff.mp hS hx₂)⟩

/-- Every symmetric and asymmetric relation is empty. -/
theorem eq_empty_of_isSymm_of_isAsymm {R : SetRel X X}
    (hS : R.IsSymm) (hA : IsAsymm R) : R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hxy ↦
    isAsymm_iff.mp hA hxy (isSymm_iff.mp hS hxy)

end Symmetry

/-! ### Anti-transitivity -/

section AntiTransitivity

variable {X : Type*}

/-- Every anti-transitive relation is irreflexive. -/
theorem IsAntiTrans.isIrrefl {R : SetRel X X} (h : IsAntiTrans R) : R.IsIrrefl :=
  isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp h hxx hxx hxx

/-- Every irreflexive and left unique relation is anti-transitive. -/
theorem isAntiTrans_of_isIrrefl_of_isLeftUnique {R : SetRel X X}
    (hI : R.IsIrrefl) (hLU : IsLeftUnique R) : IsAntiTrans R :=
  isAntiTrans_iff.mpr fun x _ _ hxy hyz hxz ↦
    isIrrefl_iff.mp hI x (isLeftUnique_iff.mp hLU hxz hyz ▸ hxy)

/-- Every irreflexive and right unique relation is anti-transitive. -/
theorem isAntiTrans_of_isIrrefl_of_isRightUnique {R : SetRel X X}
    (hI : R.IsIrrefl) (hRU : IsRightUnique R) : IsAntiTrans R :=
  isAntiTrans_iff.mpr fun _ _ z hxy hyz hxz ↦
    isIrrefl_iff.mp hI z (isRightUnique_iff.mp hRU hxy hxz ▸ hyz)

/-- Every asymmetric and left unique relation is anti-transitive. -/
theorem isAntiTrans_of_isAsymm_of_isLeftUnique {R : SetRel X X}
    (hA : IsAsymm R) (hLU : IsLeftUnique R) : IsAntiTrans R :=
  isAntiTrans_of_isIrrefl_of_isLeftUnique hA.isIrrefl hLU

/-- Every asymmetric and right unique relation is anti-transitive. -/
theorem isAntiTrans_of_isAsymm_of_isRightUnique {R : SetRel X X}
    (hA : IsAsymm R) (hRU : IsRightUnique R) : IsAntiTrans R :=
  isAntiTrans_of_isIrrefl_of_isRightUnique hA.isIrrefl hRU

/-- On a nonempty carrier `X`, no relation that is both transitive and anti-transitive is left
serial. -/
theorem not_isLeftSerial_of_isTrans_of_isAntiTrans [Nonempty X] {R : SetRel X X}
    (hT : R.IsTrans) (hAT : IsAntiTrans R) : ¬ IsLeftSerial R := by
  obtain ⟨z⟩ := ‹Nonempty X›
  intro hLS
  obtain ⟨y, hyz⟩ := isLeftSerial_iff.mp hLS z
  obtain ⟨x, hxy⟩ := isLeftSerial_iff.mp hLS y
  exact isAntiTrans_iff.mp hAT hxy hyz (isTrans_iff.mp hT hxy hyz)

/-- On a nonempty carrier `X`, no relation that is both transitive and anti-transitive is right
serial. -/
theorem not_isSerial_of_isTrans_of_isAntiTrans [Nonempty X] {R : SetRel X X}
    (hT : R.IsTrans) (hAT : IsAntiTrans R) : ¬ R.IsSerial := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro hS
  obtain ⟨y, hxy⟩ := isSerial_iff.mp hS x
  obtain ⟨z, hyz⟩ := isSerial_iff.mp hS y
  exact isAntiTrans_iff.mp hAT hxy hyz (isTrans_iff.mp hT hxy hyz)

/-- Every relation that is both transitive and anti-transitive satisfies the second semi-order
property. -/
theorem isSemiOrd2_of_isTrans_of_isAntiTrans {R : SetRel X X}
    (hT : R.IsTrans) (hAT : IsAntiTrans R) : IsSemiOrd2 R :=
  isSemiOrd2_iff.mpr fun _ _ _ _ hxy hyz ↦
    False.elim (isAntiTrans_iff.mp hAT hxy hyz (isTrans_iff.mp hT hxy hyz))

end AntiTransitivity

/-! ### Empty relation -/

section EmptyRelation

variable {X : Type*}

/-- The empty relation on `X` is co-reflexive. -/
theorem isCorefl_empty : IsCorefl (∅ : SetRel X X) := isCorefl_iff.mpr fun _ _ h ↦ False.elim h

/-- The empty relation on `X` is left quasi-reflexive. -/
theorem isLeftQuasiRefl_empty : IsLeftQuasiRefl (∅ : SetRel X X) := isCorefl_empty.isLeftQuasiRefl

/-- The empty relation on `X` is right quasi-reflexive. -/
theorem isRightQuasiRefl_empty : IsRightQuasiRefl (∅ : SetRel X X) :=
  isCorefl_empty.isRightQuasiRefl

/-- The empty relation on `X` is quasi-reflexive. -/
theorem isQuasiRefl_empty : IsQuasiRefl (∅ : SetRel X X) := isCorefl_empty.isQuasiRefl

/-- The empty relation on `X` is left Euclidean. -/
theorem isLeftEuclidean_empty : IsLeftEuclidean (∅ : SetRel X X) := isCorefl_empty.isLeftEuclidean

/-- The empty relation on `X` is right Euclidean. -/
theorem isEuclidean_empty : (∅ : SetRel X X).IsEuclidean := isCorefl_empty.isEuclidean

/-- The empty relation on `X` is left unique. -/
theorem isLeftUnique_empty : IsLeftUnique (∅ : SetRel X X) := isCorefl_empty.isLeftUnique

/-- The empty relation on `X` is right unique. -/
theorem isRightUnique_empty : IsRightUnique (∅ : SetRel X X) := isCorefl_empty.isRightUnique

/-- The empty relation on `X` is anti-transitive. -/
theorem isAntiTrans_empty : IsAntiTrans (∅ : SetRel X X) :=
  isAntiTrans_iff.mpr fun _ _ _ h _ ↦ False.elim h

/-- The empty relation on `X` is asymmetric. -/
theorem isAsymm_empty : IsAsymm (∅ : SetRel X X) := isAsymm_iff.mpr fun _ _ h ↦ False.elim h

/-- The empty relation on `X` is anti-symmetric. -/
theorem isAntisymm_empty : IsAntisymm (∅ : SetRel X X) := isAsymm_empty.isAntisymm

/-- The empty relation on `X` is irreflexive. -/
theorem isIrrefl_empty : (∅ : SetRel X X).IsIrrefl := isAsymm_empty.isIrrefl

/-- The empty relation on `X` is quasi-transitive. -/
theorem isQuasiTrans_empty : IsQuasiTrans (∅ : SetRel X X) := isCorefl_empty.isQuasiTrans

/-- The empty relation on `X` satisfies the first semi-order property. -/
theorem isSemiOrd1_empty : IsSemiOrd1 (∅ : SetRel X X) :=
  isSemiOrd1_iff.mpr fun _ _ _ _ h _ _ _ ↦ False.elim h

/-- The empty relation on `X` satisfies the second semi-order property. -/
theorem isSemiOrd2_empty : IsSemiOrd2 (∅ : SetRel X X) :=
  isSemiOrd2_iff.mpr fun _ _ _ _ h _ ↦ False.elim h

/-- The empty relation on `X` is incomparability-transitive. -/
theorem isIncompTrans_empty : IsIncompTrans (∅ : SetRel X X) :=
  isIncompTrans_iff.mpr fun _ _ _ _ _ _ _ ↦ ⟨Set.notMem_empty _, Set.notMem_empty _⟩

/-- The empty relation on `X` is dense. -/
theorem isDense_empty : IsDense (∅ : SetRel X X) := isCorefl_empty.isDense

/-- On a nonempty carrier `X`, the empty relation is distinct from the universal relation. -/
theorem empty_ne_univ [Nonempty X] : (∅ : SetRel X X) ≠ Set.univ := Set.empty_ne_univ

/-- On a nonempty carrier `X`, the empty relation is not left serial. -/
theorem not_isLeftSerial_empty [Nonempty X] : ¬ IsLeftSerial (∅ : SetRel X X) := by
  obtain ⟨y⟩ := ‹Nonempty X›
  exact fun h ↦ let ⟨_, hx⟩ := isLeftSerial_iff.mp h y; hx

/-- On a nonempty carrier `X`, the empty relation is not right serial. -/
theorem not_isSerial_empty [Nonempty X] : ¬ (∅ : SetRel X X).IsSerial := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact fun h ↦ let ⟨_, hy⟩ := isSerial_iff.mp h x; hy

/-- On a nonempty carrier `X`, the empty relation is not reflexive. -/
theorem not_isRefl_empty [Nonempty X] : ¬ (∅ : SetRel X X).IsRefl :=
  not_isRefl_of_isIrrefl isIrrefl_empty

/-- On a nontrivial carrier `X`, the empty relation is not semi-connex. -/
theorem not_isSemiConnex_empty [Nontrivial X] : ¬ IsSemiConnex (∅ : SetRel X X) :=
  isCorefl_empty.not_isSemiConnex

/-- On a nontrivial carrier `X`, the empty relation is not connex. -/
theorem not_isConnex_empty [Nontrivial X] : ¬ IsConnex (∅ : SetRel X X) :=
  isCorefl_empty.not_isConnex

end EmptyRelation

/-! ### Universal relation -/

section UniversalRelation

variable {X : Type*}

/-- The universal relation `Set.univ : SetRel X X` is left Euclidean. -/
theorem isLeftEuclidean_univ : IsLeftEuclidean (Set.univ : SetRel X X) :=
  isLeftEuclidean_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _

/-- The universal relation `Set.univ : SetRel X X` is right Euclidean. -/
theorem isEuclidean_univ : IsEuclidean (Set.univ : SetRel X X) :=
  isEuclidean_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _

/-- The universal relation `Set.univ : SetRel X X` is connex. -/
theorem isConnex_univ : IsConnex (Set.univ : SetRel X X) :=
  isConnex_iff.mpr fun x y ↦ .inl (Set.mem_univ (x, y))

/-- The universal relation `Set.univ : SetRel X X` is semi-connex. -/
theorem isSemiConnex_univ : IsSemiConnex (Set.univ : SetRel X X) :=
  isSemiConnex_iff.mpr fun x y ↦ .inl (Set.mem_univ (x, y))

/-- The universal relation `Set.univ : SetRel X X` is quasi-transitive. -/
theorem isQuasiTrans_univ : IsQuasiTrans (Set.univ : SetRel X X) :=
  isQuasiTrans_iff.mpr fun x y _ _ hyx _ _ ↦ False.elim (hyx (Set.mem_univ (y, x)))

/-- The universal relation `Set.univ : SetRel X X` satisfies the first semi-order property. -/
theorem isSemiOrd1_univ : IsSemiOrd1 (Set.univ : SetRel X X) :=
  isSemiOrd1_iff.mpr fun w _ _ z _ _ _ _ ↦ Set.mem_univ (w, z)

/-- The universal relation `Set.univ : SetRel X X` satisfies the second semi-order property. -/
theorem isSemiOrd2_univ : IsSemiOrd2 (Set.univ : SetRel X X) :=
  isSemiOrd2_iff.mpr fun w x _ _ _ _ ↦ .inl (Set.mem_univ (w, x))

/-- The universal relation `Set.univ : SetRel X X` is left quasi-reflexive. -/
theorem isLeftQuasiRefl_univ : IsLeftQuasiRefl (Set.univ : SetRel X X) :=
  isLeftQuasiRefl_of_isRefl isRefl_univ

/-- The universal relation `Set.univ : SetRel X X` is right quasi-reflexive. -/
theorem isRightQuasiRefl_univ : IsRightQuasiRefl (Set.univ : SetRel X X) :=
  isRightQuasiRefl_of_isRefl isRefl_univ

/-- The universal relation `Set.univ : SetRel X X` is quasi-reflexive. -/
theorem isQuasiRefl_univ : IsQuasiRefl (Set.univ : SetRel X X) := isQuasiRefl_of_isRefl isRefl_univ

/-- The universal relation `Set.univ : SetRel X X` is left serial. -/
theorem isLeftSerial_univ : IsLeftSerial (Set.univ : SetRel X X) :=
  isLeftSerial_iff.mpr fun y ↦ ⟨y, Set.mem_univ (y, y)⟩

/-- The universal relation `Set.univ : SetRel X X` is right serial. -/
theorem isSerial_univ : IsSerial (Set.univ : SetRel X X) := isSerial_of_isRefl Set.univ

/-- The universal relation `Set.univ : SetRel X X` is dense. -/
theorem isDense_univ : IsDense (Set.univ : SetRel X X) :=
  isDense_iff.mpr fun x z ↦ ⟨x, fun _ ↦ ⟨Set.mem_univ (x, x), Set.mem_univ (x, z)⟩⟩

/-- The universal relation `Set.univ : SetRel X X` is incomparability-transitive. -/
theorem isIncompTrans_univ : IsIncompTrans (Set.univ : SetRel X X) :=
  isIncompTrans_iff.mpr fun x y _ hxy _ _ _ ↦ False.elim (hxy (Set.mem_univ (x, y)))

/-- On a nonempty carrier `X`, the universal relation is distinct from the empty relation. -/
theorem univ_ne_empty [Nonempty X] : (Set.univ : SetRel X X) ≠ ∅ := Set.univ_nonempty.ne_empty

/-- On a nonempty carrier `X`, the universal relation is not irreflexive. -/
theorem not_isIrrefl_univ [Nonempty X] : ¬ SetRel.IsIrrefl (Set.univ : SetRel X X) := by
  obtain ⟨x⟩ := ‹Nonempty X›; exact fun h ↦ isIrrefl_iff.mp h x (Set.mem_univ (x, x))

/-- On a nonempty carrier `X`, the universal relation is not anti-transitive. -/
theorem not_isAntiTrans_univ [Nonempty X] : ¬ IsAntiTrans (Set.univ : SetRel X X) :=
  fun h ↦ not_isIrrefl_univ h.isIrrefl

/-- On a nonempty carrier `X`, the universal relation is not asymmetric. -/
theorem not_isAsymm_univ [Nonempty X] : ¬ IsAsymm (Set.univ : SetRel X X) :=
  fun h ↦ not_isIrrefl_univ h.isIrrefl

/-- On a nontrivial carrier `X`, the universal relation is not co-reflexive. -/
theorem not_isCorefl_univ [Nontrivial X] : ¬ IsCorefl (Set.univ : SetRel X X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact fun h ↦ hxy (isCorefl_iff.mp h (Set.mem_univ (x, y)))

/-- On a nontrivial carrier `X`, the universal relation is not anti-symmetric. -/
theorem not_isAntisymm_univ [Nontrivial X] : ¬ IsAntisymm (Set.univ : SetRel X X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact fun h ↦ isAntisymm_iff.mp h (Set.mem_univ (x, y)) hxy (Set.mem_univ (y, x))

/-- On a nontrivial carrier `X`, the universal relation is not left unique. -/
theorem not_isLeftUnique_univ [Nontrivial X] : ¬ IsLeftUnique (Set.univ : SetRel X X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact fun h ↦ hxy (isLeftUnique_iff.mp h (Set.mem_univ (x, x)) (Set.mem_univ (y, x)))

/-- On a nontrivial carrier `X`, the universal relation is not right unique. -/
theorem not_isRightUnique_univ [Nontrivial X] : ¬ IsRightUnique (Set.univ : SetRel X X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact fun h ↦ hxy (isRightUnique_iff.mp h (Set.mem_univ (x, x)) (Set.mem_univ (x, y)))

end UniversalRelation

end Papers.arxiv_1806_05036
