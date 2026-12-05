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

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_1806_05036.Euclidean

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Laws on Semi-Order Properties 1 and 2

This module formalizes Subsections 4.14 and 4.15 of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`),
working on Mathlib's homogeneous binary relation carrier `SetRel X X`, together with an
intended-domain Scott–Suppes unit-interval semi-order witness on `ℚ`:

- **Semi-order property 1** (Subsection 4.14): six sufficient conditions for `IsSemiOrd1`,
  five conditions promoting `IsSemiOrd1` to transitivity alongside all four delimiting
  examples on `Fin 4`, symmetric quasi-reflexive promotion to left and right Euclideanness,
  uniqueness-plus-seriality promotions to `IsIncompTrans`, nontriviality obstructions to
  pairing `IsSemiOrd1` with uniqueness and seriality (contrasted on `Unit`), and the
  four-way `List.TFAE` equivalence characterizing `IsConnex` via reflexivity paired with
  `IsSemiOrd1`, `IsSemiOrd2`, or `IsSemiConnex`.
- **Semi-order property 2** (Subsection 4.15): equivalence of reflexivity and quasi-reflexivity
  for nonempty `IsSemiOrd2` relations, transitivity and `IsSemiOrd1` /
  `IsIncompTrans` consequences under left or right Euclideanness (with the `Fin 2` witness
  `eucl6Fin2Rel`), the five-element cardinality disjunction between transitivity and
  left/right seriality under left-and-right uniqueness (sharpened by the four-element path
  `semiOrd2Fin4PathRel`), eight necessary dichotomy laws under left or right uniqueness and
  `IsSemiOrd2`, the three-element asymmetry law under bi-uniqueness and `IsSemiOrd2`,
  and quasi-reflexive promotion of `IsSemiOrd2` to `IsSemiOrd1`.
- **Unit-interval semi-order witness**: `unitIntervalSemiOrder` on `ℚ` (`x + 1 < y`),
  demonstrating a non-weak-order `IsSemiOrder` on an infinite domain.

## Main declarations

- Semi-order property 1 sufficient conditions: `isSemiOrd1_of_isTrans_of_isIncompTrans`,
  `isSemiOrd1_of_isSemiConnex_of_isTrans`,
  `isSemiOrd1_of_isSemiConnex_of_isLeftEuclidean`,
  `isSemiOrd1_of_isSemiConnex_of_isEuclidean`,
  `isSemiOrd1_of_isDense_of_isTrans_of_isSemiOrd2`,
  `isSemiOrd1_of_isQuasiRefl_of_isIncompTrans`.
- Transitivity from semi-order property 1 and `Fin 4` delimiting witnesses:
  `isTrans_of_isSemiOrd1_of_isIrrefl`, `isTrans_of_isSemiOrd1_of_isLeftUnique`,
  `isTrans_of_isSemiOrd1_of_isRightUnique`, `isTrans_of_isSemiOrd1_of_isAsymm`,
  `isTrans_of_isSemiOrd1_of_isAntiTrans`, `univ_fin4_isTrans_isSemiOrd1_delimiting`,
  `semiOrd1LeftRowFin4Rel`, `semiOrd1LeftRowFin4Rel_def`,
  `mem_semiOrd1LeftRowFin4Rel_iff`,
  `semiOrd1LeftRowFin4Rel_isTrans_isSemiOrd1_isLeftUnique_not_isIrrefl`,
  `semiOrd1RightColFin4Rel`, `semiOrd1RightColFin4Rel_def`,
  `mem_semiOrd1RightColFin4Rel_iff`,
  `semiOrd1RightColFin4Rel_isTrans_isSemiOrd1_isRightUnique_not_isIrrefl`,
  `semiOrd1StrictLtFin4Rel`, `semiOrd1StrictLtFin4Rel_def`,
  `mem_semiOrd1StrictLtFin4Rel_iff`,
  `semiOrd1StrictLtFin4Rel_isTrans_isSemiOrd1_isIrrefl_not_unique`.
- Symmetry, uniqueness, seriality, and connexity characterizations for semi-order property 1:
  `isLeftEuclidean_of_isSymm_of_isSemiOrd1_of_isLeftQuasiRefl`,
  `isEuclidean_of_isSymm_of_isSemiOrd1_of_isRightQuasiRefl`,
  `isIncompTrans_of_isSemiOrd1_of_isLeftUnique_of_isLeftSerial`,
  `isIncompTrans_of_isSemiOrd1_of_isRightUnique_of_isSerial`,
  `not_isSemiOrd1_and_isLeftUnique_and_isSerial`,
  `not_isSemiOrd1_and_isRightUnique_and_isLeftSerial`,
  `unit_univ_isSemiOrd1_isLeftUnique_isRightUnique_isSerial_isLeftSerial`,
  `isConnex_iff_isRefl_and_isSemiOrd1`, `isConnex_iff_isRefl_and_isSemiOrd2`,
  `isConnex_iff_isRefl_and_isSemiConnex`, `tfae_isConnex_isSemiOrd`.
- Semi-order property 2 laws and witnesses:
  `isRefl_iff_isQuasiRefl_of_nonempty_of_isSemiOrd2`,
  `isTrans_of_isLeftEuclidean_of_isSemiOrd2`, `isTrans_of_isEuclidean_of_isSemiOrd2`,
  `eucl6Fin2Rel_isSemiOrd2_isLeftEuclidean_isTrans_not_isRefl`,
  `isSemiOrd1_of_isEuclidean_of_isSemiOrd2`,
  `isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2`,
  `isIncompTrans_and_isSemiOrd1_of_isEuclidean_of_isSemiOrd2`,
  `isIncompTrans_and_isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2`,
  `isTrans_or_isLeftSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`,
  `isTrans_or_isSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`,
  `semiOrd2Fin4PathRel`, `semiOrd2Fin4PathRel_def`,
  `mem_semiOrd2Fin4PathRel_iff`,
  `semiOrd2Fin4PathRel_isLeftUnique_isRightUnique_isSemiOrd2_not_trans_serial`,
  `isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2`,
  `isLeftQuasiRefl_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2`,
  `isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isSemiOrd2`,
  `isAsymm_or_isLeftSerial_of_isLeftUnique_of_isSemiOrd2`,
  `isEuclidean_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2`,
  `isRightQuasiRefl_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2`,
  `isAsymm_or_isQuasiTrans_of_isRightUnique_of_isSemiOrd2`,
  `isAsymm_or_isSerial_of_isRightUnique_of_isSemiOrd2`,
  `isAsymm_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`,
  `isSemiOrd1_of_isLeftQuasiRefl_of_isSemiOrd2`,
  `isSemiOrd1_of_isRightQuasiRefl_of_isSemiOrd2`,
  `isSemiOrd1_of_isQuasiRefl_of_isSemiOrd2`.
- Scott–Suppes unit-interval semi-order on `ℚ`: `unitIntervalSemiOrder`,
  `unitIntervalSemiOrder_def`, `mem_unitIntervalSemiOrder_iff`,
  `unitIntervalSemiOrder_isSemiOrder_and_not_isIncompTrans`.

## Source correspondence

- Subsection 4.14 (`\label{Semi-order property 1}`):
  - `\label{semiOrd1 3a}` (`\label{semiOrd1 3a 6}`, `\label{semiOrd1 3a 1}`,
    `\label{semiOrd1 3a 2}`, `\label{semiOrd1 3a 3}`, `\label{semiOrd1 3a 4}`,
    `\label{semiOrd1 3a 5}`; laws 166, 158, 156, 157, 233, 168):
    `isSemiOrd1_of_isTrans_of_isIncompTrans`,
    `isSemiOrd1_of_isSemiConnex_of_isTrans`,
    `isSemiOrd1_of_isSemiConnex_of_isLeftEuclidean`,
    `isSemiOrd1_of_isSemiConnex_of_isEuclidean`,
    `isSemiOrd1_of_isDense_of_isTrans_of_isSemiOrd2`,
    `isSemiOrd1_of_isQuasiRefl_of_isIncompTrans`.
  - `\label{semiOrd1 12}` (`\label{semiOrd1 12 3}`, `\label{semiOrd1 12 1}`,
    `\label{semiOrd1 12 2}`, `\label{semiOrd1 12 5}`, `\label{semiOrd1 12 4}`; laws 120, 121, 123,
    122, and the four delimiting examples on `Fin 4`): `isTrans_of_isSemiOrd1_of_isIrrefl`,
    `isTrans_of_isSemiOrd1_of_isLeftUnique`,
    `isTrans_of_isSemiOrd1_of_isRightUnique`, `isTrans_of_isSemiOrd1_of_isAsymm`,
    `isTrans_of_isSemiOrd1_of_isAntiTrans`,
    `univ_fin4_isTrans_isSemiOrd1_delimiting`, `semiOrd1LeftRowFin4Rel`,
    `semiOrd1LeftRowFin4Rel_def`, `mem_semiOrd1LeftRowFin4Rel_iff`,
    `semiOrd1LeftRowFin4Rel_isTrans_isSemiOrd1_isLeftUnique_not_isIrrefl`,
    `semiOrd1RightColFin4Rel`, `semiOrd1RightColFin4Rel_def`,
    `mem_semiOrd1RightColFin4Rel_iff`,
    `semiOrd1RightColFin4Rel_isTrans_isSemiOrd1_isRightUnique_not_isIrrefl`,
    `semiOrd1StrictLtFin4Rel`, `semiOrd1StrictLtFin4Rel_def`,
    `mem_semiOrd1StrictLtFin4Rel_iff`,
    `semiOrd1StrictLtFin4Rel_isTrans_isSemiOrd1_isIrrefl_not_unique`.
  - `\label{semiOrd1 4}` (`\label{semiOrd1 4 1}`, `\label{semiOrd1 4 2}`; law 219):
    `isLeftEuclidean_of_isSymm_of_isSemiOrd1_of_isLeftQuasiRefl`,
    `isEuclidean_of_isSymm_of_isSemiOrd1_of_isRightQuasiRefl`.
  - `\label{semiOrd1 6}` (`\label{semiOrd1 6 1}`, `\label{semiOrd1 6 4}`; laws 241, 249):
    `isIncompTrans_of_isSemiOrd1_of_isLeftUnique_of_isLeftSerial`,
    `isIncompTrans_of_isSemiOrd1_of_isRightUnique_of_isSerial`.
  - `\label{semiOrd1 7}` (`\label{semiOrd1 7 1}`, `\label{semiOrd1 7 2}`; laws 206, 194, and
    singleton counterexample): `not_isSemiOrd1_and_isLeftUnique_and_isSerial`,
    `not_isSemiOrd1_and_isRightUnique_and_isLeftSerial`,
    `unit_univ_isSemiOrd1_isLeftUnique_isRightUnique_isSerial_isLeftSerial`.
  - `\label{semiOrd1 1a}` (laws 035, 136, 069, 175, 045, 062, 159):
    `isConnex_iff_isRefl_and_isSemiOrd1`, `isConnex_iff_isRefl_and_isSemiOrd2`,
    `isConnex_iff_isRefl_and_isSemiConnex`, `tfae_isConnex_isSemiOrd`.
- Subsection 4.15 (`\label{Semi-order property 2}`):
  - `\label{semiOrd2 2}`: `isRefl_iff_isQuasiRefl_of_nonempty_of_isSemiOrd2`.
  - `\label{semiOrd2 4}` (laws 170, 171, and `Fin 2` witness):
    `isTrans_of_isLeftEuclidean_of_isSemiOrd2`,
    `isTrans_of_isEuclidean_of_isSemiOrd2`,
    `eucl6Fin2Rel_isSemiOrd2_isLeftEuclidean_isTrans_not_isRefl`.
  - `\label{semiOrd2 5}` (laws 174, 173, 178, 177):
    `isSemiOrd1_of_isEuclidean_of_isSemiOrd2`,
    `isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2`,
    `isIncompTrans_and_isSemiOrd1_of_isEuclidean_of_isSemiOrd2`,
    `isIncompTrans_and_isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2`.
  - `\label{semiOrd2 6}` (law 254 and 4-element path witness):
    `isTrans_or_isLeftSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`,
    `isTrans_or_isSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`,
    `semiOrd2Fin4PathRel`, `semiOrd2Fin4PathRel_def`,
    `mem_semiOrd2Fin4PathRel_iff`,
    `semiOrd2Fin4PathRel_isLeftUnique_isRightUnique_isSemiOrd2_not_trans_serial`.
  - `\label{semiOrd2 7b}` (`\label{semiOrd2 7b 2}`, `\label{semiOrd2 7b 2b}`,
    `\label{semiOrd2 7b 3}`, `\label{semiOrd2 7b 4}`; laws 224, 230, 242, 225, 231, 250):
    `isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2`,
    `isLeftQuasiRefl_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2`,
    `isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isSemiOrd2`,
    `isAsymm_or_isLeftSerial_of_isLeftUnique_of_isSemiOrd2`,
    `isEuclidean_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2`,
    `isRightQuasiRefl_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2`,
    `isAsymm_or_isQuasiTrans_of_isRightUnique_of_isSemiOrd2`,
    `isAsymm_or_isSerial_of_isRightUnique_of_isSemiOrd2`.
  - `\label{semiOrd2 8}` (law 226):
    `isAsymm_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`.
  - `\label{semiOrd2 10}` (law 176):
    `isSemiOrd1_of_isLeftQuasiRefl_of_isSemiOrd2`,
    `isSemiOrd1_of_isRightQuasiRefl_of_isSemiOrd2`,
    `isSemiOrd1_of_isQuasiRefl_of_isSemiOrd2`.
- Scott–Suppes unit-interval semi-order on `ℚ` (relating `IsSemiOrder` from Definition 2,
  `\label{semi-order}`): `unitIntervalSemiOrder`, `unitIntervalSemiOrder_def`,
  `mem_unitIntervalSemiOrder_iff`,
  `unitIntervalSemiOrder_isSemiOrder_and_not_isIncompTrans`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

/-! ### Subsection 4.14: Semi-order property 1 -/

section SemiOrder1

variable {X : Type*}

/-- Every transitive and incomparability-transitive homogeneous binary relation satisfies the first
semi-order property. -/
theorem isSemiOrd1_of_isTrans_of_isIncompTrans {R : SetRel X X}
    (hT : R.IsTrans) (hIT : IsIncompTrans R) : IsSemiOrd1 R := by
  classical
  refine isSemiOrd1_iff.mpr fun w x y z hwx hxy hyx hyz ↦ ?_
  by_cases hwy : (w, y) ∈ R
  · exact isTrans_iff.mp hT hwy hyz
  · by_cases hyw : (y, w) ∈ R
    · exact False.elim (hyx (isTrans_iff.mp hT hyw hwx))
    · exact False.elim ((isIncompTrans_iff.mp hIT hwy hyw hyx hxy).1 hwx)

/-- Every semi-connex and transitive homogeneous binary relation satisfies the first semi-order
property. -/
theorem isSemiOrd1_of_isSemiConnex_of_isTrans {R : SetRel X X}
    (hSC : IsSemiConnex R) (hT : R.IsTrans) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ x y _ hwx hxy hyx hyz ↦ by
    rcases isSemiConnex_iff.mp hSC x y with h | h | rfl
    · exact absurd h hxy
    · exact absurd h hyx
    · exact isTrans_iff.mp hT hwx hyz

/-- Every semi-connex and left Euclidean homogeneous binary relation satisfies the first semi-order
property. -/
theorem isSemiOrd1_of_isSemiConnex_of_isLeftEuclidean {R : SetRel X X}
    (hSC : IsSemiConnex R) (hLE : IsLeftEuclidean R) : IsSemiOrd1 R :=
  isSemiOrd1_of_isSemiConnex_of_isTrans hSC (isTrans_of_isSemiConnex_of_isLeftEuclidean hSC hLE)

/-- Every semi-connex and right Euclidean homogeneous binary relation satisfies the first semi-order
property. -/
theorem isSemiOrd1_of_isSemiConnex_of_isEuclidean {R : SetRel X X}
    (hSC : IsSemiConnex R) (hE : R.IsEuclidean) : IsSemiOrd1 R :=
  isSemiOrd1_of_isSemiConnex_of_isTrans hSC (isTrans_of_isSemiConnex_of_isEuclidean hSC hE)

/-- Every dense transitive homogeneous binary relation satisfying the second semi-order property
also satisfies the first semi-order property. -/
theorem isSemiOrd1_of_isDense_of_isTrans_of_isSemiOrd2 {R : SetRel X X}
    (hD : IsDense R) (hT : R.IsTrans) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ x y _ hwx hxy hyx hyz ↦ by
    obtain ⟨y', hyy', hy'z⟩ := isDense_iff_exists.mp hD hyz
    rcases isSemiOrd2_iff.mp hS2 (w := x) hyy' hy'z with h | h | h | h | h | h
    · exact absurd h hxy
    · exact absurd h hyx
    · exact isTrans_iff.mp hT (isTrans_iff.mp hT hwx h) hy'z
    · exact absurd (isTrans_iff.mp hT hyy' h) hyx
    · exact isTrans_iff.mp hT hwx h
    · exact absurd (isTrans_iff.mp hT hyz h) hyx

/-- Every quasi-reflexive and incomparability-transitive homogeneous binary relation satisfies the
first semi-order property. -/
theorem isSemiOrd1_of_isQuasiRefl_of_isIncompTrans {R : SetRel X X}
    (hQR : IsQuasiRefl R) (hIT : IsIncompTrans R) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ _ _ _ hwx hxy hyx _ ↦
    False.elim ((isIncompTrans_iff.mp hIT hxy hyx hyx hxy).1
      (isRightQuasiRefl_iff.mp (isQuasiRefl_iff.mp hQR).2 hwx))

/-- Every irreflexive homogeneous binary relation satisfying the first semi-order property is
transitive. -/
theorem isTrans_of_isSemiOrd1_of_isIrrefl {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hI : R.IsIrrefl) : R.IsTrans :=
  isTrans_iff.mpr fun _ y _ hxy hyz ↦
    isSemiOrd1_iff.mp hS1 hxy (isIrrefl_iff.mp hI y) (isIrrefl_iff.mp hI y) hyz

/-- Every left unique homogeneous binary relation satisfying the first semi-order property is
transitive. -/
theorem isTrans_of_isSemiOrd1_of_isLeftUnique {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hLU : IsLeftUnique R) : R.IsTrans := by
  classical
  refine isTrans_iff.mpr fun a b c hab hbc ↦ ?_
  by_cases hbb : (b, b) ∈ R
  · exact isLeftUnique_iff.mp hLU hab hbb ▸ hbc
  · have hac : (a, c) ∈ R := isSemiOrd1_iff.mp hS1 hab hbb hbb hbc
    have heq : a = b := isLeftUnique_iff.mp hLU hac hbc
    exact False.elim (hbb (heq ▸ hab))

/-- Every right unique homogeneous binary relation satisfying the first semi-order property is
transitive. -/
theorem isTrans_of_isSemiOrd1_of_isRightUnique {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hRU : IsRightUnique R) : R.IsTrans :=
  isTrans_inv.mp
    (isTrans_of_isSemiOrd1_of_isLeftUnique (isSemiOrd1_inv.mpr hS1) (isLeftUnique_inv.mpr hRU))

/-- Every asymmetric homogeneous binary relation satisfying the first semi-order property is
transitive. -/
theorem isTrans_of_isSemiOrd1_of_isAsymm {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hA : IsAsymm R) : R.IsTrans :=
  isTrans_of_isSemiOrd1_of_isIrrefl hS1 hA.isIrrefl

/-- Every anti-transitive homogeneous binary relation satisfying the first semi-order property is
transitive. -/
theorem isTrans_of_isSemiOrd1_of_isAntiTrans {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hAT : IsAntiTrans R) : R.IsTrans :=
  isTrans_of_isSemiOrd1_of_isIrrefl hS1 hAT.isIrrefl

/-- On `Fin 4`, the universal relation is transitive and satisfies the first semi-order property,
yet is neither irreflexive, left unique, nor right unique. -/
theorem univ_fin4_isTrans_isSemiOrd1_delimiting :
    SetRel.IsTrans (Set.univ : SetRel (Fin 4) (Fin 4)) ∧
      IsSemiOrd1 (Set.univ : SetRel (Fin 4) (Fin 4)) ∧
      ¬ SetRel.IsIrrefl (Set.univ : SetRel (Fin 4) (Fin 4)) ∧
      ¬ IsLeftUnique (Set.univ : SetRel (Fin 4) (Fin 4)) ∧
      ¬ IsRightUnique (Set.univ : SetRel (Fin 4) (Fin 4)) :=
  ⟨isTrans_univ, isSemiOrd1_univ, not_isIrrefl_univ,
    not_isLeftUnique_univ, not_isRightUnique_univ⟩

/-- The top-row relation `{(x, y) | x = 0}` on `Fin 4`, serving as a left-unique, non-irreflexive
delimiting example of a transitive relation satisfying the first semi-order property. -/
def semiOrd1LeftRowFin4Rel : SetRel (Fin 4) (Fin 4) := {p | p.1 = 0}

/-- Definitional expansion of `semiOrd1LeftRowFin4Rel`. -/
lemma semiOrd1LeftRowFin4Rel_def :
    semiOrd1LeftRowFin4Rel = ({p : Fin 4 × Fin 4 | p.1 = 0} : SetRel (Fin 4) (Fin 4)) := rfl

/-- Membership characterization for `semiOrd1LeftRowFin4Rel`. -/
@[scoped simp, grind =] theorem mem_semiOrd1LeftRowFin4Rel_iff {p : Fin 4 × Fin 4} :
    p ∈ semiOrd1LeftRowFin4Rel ↔ p.1 = 0 := Iff.rfl

/-- On `Fin 4`, `semiOrd1LeftRowFin4Rel` is transitive, satisfies the first semi-order
property, and is left unique, yet is not irreflexive. -/
theorem semiOrd1LeftRowFin4Rel_isTrans_isSemiOrd1_isLeftUnique_not_isIrrefl :
    semiOrd1LeftRowFin4Rel.IsTrans ∧
      IsSemiOrd1 semiOrd1LeftRowFin4Rel ∧
      IsLeftUnique semiOrd1LeftRowFin4Rel ∧
      ¬ semiOrd1LeftRowFin4Rel.IsIrrefl := by
  refine ⟨isTrans_iff.mpr fun _ _ _ hxy _ ↦ hxy,
    isSemiOrd1_iff.mpr fun _ _ _ _ hwx _ _ _ ↦ hwx,
    isLeftUnique_iff.mpr fun _ _ _ hx₁ hx₂ ↦ ?_,
    fun hI ↦ ?_⟩
  · simp only [mem_semiOrd1LeftRowFin4Rel_iff] at hx₁ hx₂
    exact hx₁.trans hx₂.symm
  · have h0 := isIrrefl_iff.mp hI 0
    simp at h0

/-- The first-column relation `{(x, y) | y = 0}` on `Fin 4`, serving as a right-unique,
non-irreflexive delimiting example of a transitive relation satisfying the first semi-order
property. -/
def semiOrd1RightColFin4Rel : SetRel (Fin 4) (Fin 4) := {p | p.2 = 0}

/-- Definitional expansion of `semiOrd1RightColFin4Rel`. -/
lemma semiOrd1RightColFin4Rel_def :
    semiOrd1RightColFin4Rel = ({p : Fin 4 × Fin 4 | p.2 = 0} : SetRel (Fin 4) (Fin 4)) := rfl

/-- Membership characterization for `semiOrd1RightColFin4Rel`. -/
@[scoped simp, grind =] theorem mem_semiOrd1RightColFin4Rel_iff {p : Fin 4 × Fin 4} :
    p ∈ semiOrd1RightColFin4Rel ↔ p.2 = 0 := Iff.rfl

private lemma semiOrd1RightColFin4Rel_eq_inv :
    semiOrd1RightColFin4Rel = semiOrd1LeftRowFin4Rel.inv := rfl

/-- On `Fin 4`, `semiOrd1RightColFin4Rel` is transitive, satisfies the first semi-order
property, and is right unique, yet is not irreflexive. -/
theorem semiOrd1RightColFin4Rel_isTrans_isSemiOrd1_isRightUnique_not_isIrrefl :
    semiOrd1RightColFin4Rel.IsTrans ∧
      IsSemiOrd1 semiOrd1RightColFin4Rel ∧
      IsRightUnique semiOrd1RightColFin4Rel ∧
      ¬ semiOrd1RightColFin4Rel.IsIrrefl := by
  obtain ⟨hT, hS1, hLU, hNI⟩ :=
    semiOrd1LeftRowFin4Rel_isTrans_isSemiOrd1_isLeftUnique_not_isIrrefl
  rw [semiOrd1RightColFin4Rel_eq_inv]
  exact ⟨isTrans_inv.mpr hT, isSemiOrd1_inv.mpr hS1, isRightUnique_inv.mpr hLU,
    fun hI ↦ hNI (isIrrefl_inv.mp hI)⟩

/-- The strict order `{(x, y) | x < y}` on `Fin 4`, serving as an irreflexive, non-unique
delimiting example of a transitive relation satisfying the first semi-order property. -/
def semiOrd1StrictLtFin4Rel : SetRel (Fin 4) (Fin 4) := {p | p.1 < p.2}

/-- Definitional expansion of `semiOrd1StrictLtFin4Rel`. -/
lemma semiOrd1StrictLtFin4Rel_def :
    semiOrd1StrictLtFin4Rel = ({p : Fin 4 × Fin 4 | p.1 < p.2} : SetRel (Fin 4) (Fin 4)) := rfl

/-- Membership characterization for `semiOrd1StrictLtFin4Rel`. -/
@[scoped simp, grind =] theorem mem_semiOrd1StrictLtFin4Rel_iff {p : Fin 4 × Fin 4} :
    p ∈ semiOrd1StrictLtFin4Rel ↔ p.1 < p.2 := Iff.rfl

/-- On `Fin 4`, `semiOrd1StrictLtFin4Rel` is transitive, satisfies the first semi-order
property, and is irreflexive, yet is neither left unique nor right unique. -/
theorem semiOrd1StrictLtFin4Rel_isTrans_isSemiOrd1_isIrrefl_not_unique :
    semiOrd1StrictLtFin4Rel.IsTrans ∧
      IsSemiOrd1 semiOrd1StrictLtFin4Rel ∧
      semiOrd1StrictLtFin4Rel.IsIrrefl ∧
      ¬ IsLeftUnique semiOrd1StrictLtFin4Rel ∧
      ¬ IsRightUnique semiOrd1StrictLtFin4Rel := by
  refine ⟨isTrans_iff.mpr fun _ y _ hxy hyz ↦ mem_semiOrd1StrictLtFin4Rel_iff.mpr
      (lt_trans (b := y)
        (mem_semiOrd1StrictLtFin4Rel_iff.mp hxy) (mem_semiOrd1StrictLtFin4Rel_iff.mp hyz)),
    isSemiOrd1_iff.mpr fun _ x y _ hwx hxy hyx hyz ↦ ?_,
    isIrrefl_iff.mpr fun x hxx ↦ lt_irrefl x (mem_semiOrd1StrictLtFin4Rel_iff.mp hxx),
    fun hLU ↦ ?_, fun hRU ↦ ?_⟩
  · simp only [mem_semiOrd1StrictLtFin4Rel_iff] at hwx hxy hyx hyz ⊢
    exact lt_trans hwx (le_antisymm (not_lt.mp hyx) (not_lt.mp hxy) ▸ hyz)
  · have h01 : (0 : Fin 4) = 1 :=
      isLeftUnique_iff.mp hLU (x₁ := 0) (x₂ := 1) (y := 2)
        (mem_semiOrd1StrictLtFin4Rel_iff.mpr (by decide))
        (mem_semiOrd1StrictLtFin4Rel_iff.mpr (by decide))
    exact absurd h01 (by decide)
  · have h12 : (1 : Fin 4) = 2 :=
      isRightUnique_iff.mp hRU (x := 0) (y₁ := 1) (y₂ := 2)
        (mem_semiOrd1StrictLtFin4Rel_iff.mpr (by decide))
        (mem_semiOrd1StrictLtFin4Rel_iff.mpr (by decide))
    exact absurd h12 (by decide)

/-- Every symmetric, left quasi-reflexive relation satisfying the first semi-order property is
left Euclidean. -/
theorem isLeftEuclidean_of_isSymm_of_isSemiOrd1_of_isLeftQuasiRefl {R : SetRel X X}
    (hS : R.IsSymm) (hS1 : IsSemiOrd1 R) (hLQ : IsLeftQuasiRefl R) : IsLeftEuclidean R := by
  classical
  refine isLeftEuclidean_iff.mpr fun _ y z hyx hzx ↦ ?_
  have hyy : (y, y) ∈ R := isLeftQuasiRefl_iff.mp hLQ hyx
  have hzz : (z, z) ∈ R := isLeftQuasiRefl_iff.mp hLQ hzx
  by_contra hyz
  exact hyz (isSemiOrd1_iff.mp hS1 hyy hyz (fun hzy ↦ hyz (isSymm_iff.mp hS hzy)) hzz)

/-- Every symmetric, right quasi-reflexive relation satisfying the first semi-order property is
right Euclidean. -/
theorem isEuclidean_of_isSymm_of_isSemiOrd1_of_isRightQuasiRefl {R : SetRel X X}
    (hS : R.IsSymm) (hS1 : IsSemiOrd1 R) (hRQ : IsRightQuasiRefl R) : R.IsEuclidean :=
  isLeftEuclidean_inv.mp
    (isLeftEuclidean_of_isSymm_of_isSemiOrd1_of_isLeftQuasiRefl
      (isSymm_inv.mpr hS) (isSemiOrd1_inv.mpr hS1) (isLeftQuasiRefl_inv.mpr hRQ))

/-- Every right unique, right serial relation satisfying the first semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd1_of_isRightUnique_of_isSerial {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hRU : IsRightUnique R) (hS : R.IsSerial) : IsIncompTrans R := by
  classical
  refine isIncompTrans_iff_incomp.mpr fun x y z hxy hyz ↦ ?_
  by_contra hxz
  obtain ⟨y', hyy'⟩ := isSerial_iff.mp hS y
  rw [incomp_iff, not_and_or, not_not, not_not] at hxz
  rcases hxz with hxz | hzx
  · have hxy' : (x, y') ∈ R := isSemiOrd1_iff_incomp.mp hS1 hxz hyz.symm hyy'
    have hzy' : z = y' := isRightUnique_iff.mp hRU hxz hxy'
    exact (incomp_iff.mp hyz).1 (hzy' ▸ hyy')
  · have hzy' : (z, y') ∈ R := isSemiOrd1_iff_incomp.mp hS1 hzx hxy hyy'
    have hxy' : x = y' := isRightUnique_iff.mp hRU hzx hzy'
    exact (incomp_iff.mp hxy).2 (hxy' ▸ hyy')

/-- Every left unique, left serial relation satisfying the first semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd1_of_isLeftUnique_of_isLeftSerial {R : SetRel X X}
    (hS1 : IsSemiOrd1 R) (hLU : IsLeftUnique R) (hLS : IsLeftSerial R) : IsIncompTrans R :=
  isIncompTrans_inv.mp
    (isIncompTrans_of_isSemiOrd1_of_isRightUnique_of_isSerial
      (isSemiOrd1_inv.mpr hS1) (isRightUnique_inv.mpr hLU) (isSerial_inv.mpr hLS))

/-- On a nontrivial carrier `X`, no relation can satisfy the first semi-order property while being
both left unique and right serial. -/
theorem not_isSemiOrd1_and_isLeftUnique_and_isSerial [Nontrivial X] {R : SetRel X X} :
    ¬ (IsSemiOrd1 R ∧ IsLeftUnique R ∧ R.IsSerial) := by
  classical
  rintro ⟨hS1, hLU, hS⟩
  have hstep : ∀ {w x y : X}, (w, x) ∈ R → y ≠ w → (x, y) ∈ R := by
    intro w x y hwx hyw
    by_contra hxy
    have hyx : (y, x) ∉ R := fun h ↦ hyw (isLeftUnique_iff.mp hLU h hwx)
    obtain ⟨y', hyy'⟩ := isSerial_iff.mp hS y
    have hwy' : (w, y') ∈ R := isSemiOrd1_iff.mp hS1 hwx hxy hyx hyy'
    exact hyw (isLeftUnique_iff.mp hLU hwy' hyy').symm
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨x, hax⟩ := isSerial_iff.mp hS a
  by_cases hxa : x = a
  · rw [hxa] at hax
    obtain ⟨xb, hbxb⟩ := isSerial_iff.mp hS b
    have hxba : (xb, a) ∈ R := hstep hbxb hab
    have haxb : a = xb := isLeftUnique_iff.mp hLU hax hxba
    have hba : (b, a) ∈ R := haxb ▸ hbxb
    exact hab (isLeftUnique_iff.mp hLU hax hba)
  · have hxx : (x, x) ∈ R := hstep hax hxa
    exact hxa (isLeftUnique_iff.mp hLU hax hxx).symm

/-- On a nontrivial carrier `X`, no relation can satisfy the first semi-order property while being
both right unique and left serial. -/
theorem not_isSemiOrd1_and_isRightUnique_and_isLeftSerial [Nontrivial X] {R : SetRel X X} :
    ¬ (IsSemiOrd1 R ∧ IsRightUnique R ∧ IsLeftSerial R) := by
  rintro ⟨hS1, hRU, hLS⟩
  exact not_isSemiOrd1_and_isLeftUnique_and_isSerial
    ⟨isSemiOrd1_inv.mpr hS1, isLeftUnique_inv.mpr hRU, isSerial_inv.mpr hLS⟩

/-- On the singleton carrier `Unit`, the universal relation satisfies the first semi-order
property alongside left uniqueness, right uniqueness, right seriality, and left seriality. -/
theorem unit_univ_isSemiOrd1_isLeftUnique_isRightUnique_isSerial_isLeftSerial :
    IsSemiOrd1 (Set.univ : SetRel Unit Unit) ∧
      IsLeftUnique (Set.univ : SetRel Unit Unit) ∧
      IsRightUnique (Set.univ : SetRel Unit Unit) ∧
      IsSerial (Set.univ : SetRel Unit Unit) ∧
      IsLeftSerial (Set.univ : SetRel Unit Unit) :=
  ⟨isSemiOrd1_univ,
    isLeftUnique_iff.mpr fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
    isRightUnique_iff.mpr fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
    isSerial_univ,
    isLeftSerial_univ⟩

/-- A homogeneous binary relation is connex if and only if it is reflexive and satisfies the first
semi-order property. -/
theorem isConnex_iff_isRefl_and_isSemiOrd1 {R : SetRel X X} :
    IsConnex R ↔ R.IsRefl ∧ IsSemiOrd1 R := by
  classical
  refine ⟨fun hc ↦ ⟨isRefl_iff.mpr fun x ↦ (isConnex_iff.mp hc x x).elim id id,
      isSemiOrd1_iff.mpr fun _ x y _ _ hxy hyx _ ↦
        (isConnex_iff.mp hc x y).elim (fun h ↦ False.elim (hxy h))
          (fun h ↦ False.elim (hyx h))⟩,
    fun ⟨hr, hS1⟩ ↦ isConnex_iff.mpr fun x y ↦ ?_⟩
  by_cases hxy : (x, y) ∈ R
  · exact .inl hxy
  · by_cases hyx : (y, x) ∈ R
    · exact .inr hyx
    · exact .inl (isSemiOrd1_iff.mp hS1 (isRefl_iff.mp hr x) hxy hyx (isRefl_iff.mp hr y))

/-- A homogeneous binary relation is connex if and only if it is reflexive and satisfies the second
semi-order property. -/
theorem isConnex_iff_isRefl_and_isSemiOrd2 {R : SetRel X X} :
    IsConnex R ↔ R.IsRefl ∧ IsSemiOrd2 R := by
  refine ⟨fun hc ↦ ⟨isRefl_iff.mpr fun x ↦ (isConnex_iff.mp hc x x).elim id id,
      isSemiOrd2_iff.mpr fun w x _ _ _ _ ↦
        (isConnex_iff.mp hc w x).imp id (fun h ↦ .inl h)⟩,
    fun ⟨hr, hS2⟩ ↦ isConnex_iff.mpr fun w x ↦ ?_⟩
  rcases isSemiOrd2_iff.mp hS2 (w := w) (isRefl_iff.mp hr x) (isRefl_iff.mp hr x) with
    h | h | h | h | h | h
  exacts [.inl h, .inr h, .inl h, .inr h, .inl h, .inr h]

/-- A homogeneous binary relation is connex if and only if it is reflexive and semi-connex. -/
theorem isConnex_iff_isRefl_and_isSemiConnex {R : SetRel X X} :
    IsConnex R ↔ R.IsRefl ∧ IsSemiConnex R :=
  isConnex_iff_isSemiConnex_and_isRefl.trans and_comm

/-- Four-way equivalence between connexity and reflexivity paired with each of the first
semi-order property, the second semi-order property, and semi-connexity. -/
theorem tfae_isConnex_isSemiOrd {R : SetRel X X} :
    List.TFAE
      [IsConnex R, R.IsRefl ∧ IsSemiOrd1 R, R.IsRefl ∧ IsSemiOrd2 R, R.IsRefl ∧ IsSemiConnex R] :=
  List.tfae_of_forall (b := IsConnex R) fun a ha ↦ by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Iff.rfl
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact isConnex_iff_isRefl_and_isSemiOrd1.symm
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact isConnex_iff_isRefl_and_isSemiOrd2.symm
        · obtain rfl := List.mem_singleton.mp ha
          exact isConnex_iff_isRefl_and_isSemiConnex.symm

end SemiOrder1

/-! ### Subsection 4.15: Semi-order property 2 -/

section SemiOrder2

variable {X : Type*}

/-- For a nonempty homogeneous binary relation satisfying the second semi-order property,
reflexivity is equivalent to quasi-reflexivity. -/
theorem isRefl_iff_isQuasiRefl_of_nonempty_of_isSemiOrd2 {R : SetRel X X}
    (hne : R.Nonempty) (hS2 : IsSemiOrd2 R) : R.IsRefl ↔ IsQuasiRefl R := by
  refine ⟨isQuasiRefl_of_isRefl, fun hQR ↦ isRefl_iff.mpr fun w ↦ ?_⟩
  obtain ⟨hlq, hrq⟩ := isQuasiRefl_iff.mp hQR
  obtain ⟨⟨x, _⟩, hxy⟩ := hne
  have hxx : (x, x) ∈ R := isLeftQuasiRefl_iff.mp hlq hxy
  rcases isSemiOrd2_iff.mp hS2 (w := w) hxx hxx with h | h | h | h | h | h
  · exact isLeftQuasiRefl_iff.mp hlq h
  · exact isRightQuasiRefl_iff.mp hrq h
  · exact isLeftQuasiRefl_iff.mp hlq h
  · exact isRightQuasiRefl_iff.mp hrq h
  · exact isLeftQuasiRefl_iff.mp hlq h
  · exact isRightQuasiRefl_iff.mp hrq h

/-- Every left Euclidean relation satisfying the second semi-order property is transitive. -/
theorem isTrans_of_isLeftEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hS2 : IsSemiOrd2 R) : R.IsTrans :=
  isTrans_iff.mpr fun _ _ z hxy _ ↦ by
    have hxx : ( _ , _ ) ∈ R := isLeftEuclidean_iff.mp hLE hxy hxy
    rcases isSemiOrd2_iff.mp hS2 (w := z) hxx hxx with
      hzx | hxz | hzx | hxz | hzx | hxz
    · exact isLeftEuclidean_iff.mp hLE hxx hzx
    · exact hxz
    · exact isLeftEuclidean_iff.mp hLE hxx hzx
    · exact hxz
    · exact isLeftEuclidean_iff.mp hLE hxx hzx
    · exact hxz

/-- Every right Euclidean relation satisfying the second semi-order property is transitive. -/
theorem isTrans_of_isEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hE : R.IsEuclidean) (hS2 : IsSemiOrd2 R) : R.IsTrans :=
  isTrans_inv.mp
    (isTrans_of_isLeftEuclidean_of_isSemiOrd2
      (isLeftEuclidean_inv.mpr hE) (isSemiOrd2_inv.mpr hS2))

/-- On `Fin 2`, `eucl6Fin2Rel` satisfies the second semi-order property and is left
Euclidean and transitive, yet not reflexive. -/
theorem eucl6Fin2Rel_isSemiOrd2_isLeftEuclidean_isTrans_not_isRefl :
    IsSemiOrd2 eucl6Fin2Rel ∧
      IsLeftEuclidean eucl6Fin2Rel ∧
      eucl6Fin2Rel.IsTrans ∧
      ¬ eucl6Fin2Rel.IsRefl := by
  obtain ⟨hSC, hLE, _⟩ := eucl6Fin2Rel_isSemiConnex_and_isLeftEuclidean_and_not_isSymm
  have hS2 : IsSemiOrd2 eucl6Fin2Rel := isSemiOrd2_iff.mpr fun w x _ _ _ _ ↦ by
    rcases isSemiConnex_iff.mp hSC w x with hwx | hxw | rfl
    · exact .inl hwx
    · exact .inr (.inl hxw)
    · have h1 := isLeftQuasiRefl_iff.mp hLE.isLeftQuasiRefl (x := w)
      simp only [mem_eucl6Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
        Fin.val_one] at *
      have hw := w.isLt
      omega
  refine ⟨hS2, hLE, isTrans_of_isLeftEuclidean_of_isSemiOrd2 hLE hS2, fun hR ↦ ?_⟩
  have h1 := isRefl_iff.mp hR 1
  simp at h1

/-- Every right Euclidean relation satisfying the second semi-order property also satisfies the
first semi-order property. -/
theorem isSemiOrd1_of_isEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hE : R.IsEuclidean) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ x y _ hwx hxy hyx hyz ↦ by
    have hxx : (x, x) ∈ R := isEuclidean_iff.mp hE hwx hwx
    rcases isSemiOrd2_iff.mp hS2 (w := y) hwx hxx with hyw | hwy | hyx' | hxy' | hyx' | hxy'
    · exact isEuclidean_iff.mp hE hyw hyz
    · exact False.elim (hxy (isEuclidean_iff.mp hE hwx hwy))
    · exact False.elim (hyx hyx')
    · exact False.elim (hxy hxy')
    · exact False.elim (hyx hyx')
    · exact False.elim (hxy hxy')

/-- Every left Euclidean relation satisfying the second semi-order property also satisfies the
first semi-order property. -/
theorem isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_inv.mp
    (isSemiOrd1_of_isEuclidean_of_isSemiOrd2 (isEuclidean_inv.mpr hLE) (isSemiOrd2_inv.mpr hS2))

private lemma isIncompTrans_of_isSemiOrd2_of_isEuclidean_aux {R : SetRel X X}
    (hE : R.IsEuclidean) (hS2 : IsSemiOrd2 R) : IsIncompTrans R := by
  classical
  refine isIncompTrans_iff_incomp.mpr fun a b c hab hbc ↦ ?_
  by_contra hac
  rw [incomp_iff, not_and_or, not_not, not_not] at hac
  rcases hac with hac | hca
  · have hcc : (c, c) ∈ R := isEuclidean_iff.mp hE hac hac
    rcases isSemiOrd2_iff_not_incomp.mp hS2 (w := b) hac hcc with hba | hbc' | hbc'
    · exact hba hab.symm
    · exact hbc' hbc
    · exact hbc' hbc
  · have haa : (a, a) ∈ R := isEuclidean_iff.mp hE hca hca
    rcases isSemiOrd2_iff_not_incomp.mp hS2 (w := b) hca haa with hbc' | hba | hba
    · exact hbc' hbc
    · exact hba hab.symm
    · exact hba hab.symm

/-- Every right Euclidean relation satisfying the second semi-order property is both
incomparability-transitive and satisfies the first semi-order property. -/
theorem isIncompTrans_and_isSemiOrd1_of_isEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hE : R.IsEuclidean) (hS2 : IsSemiOrd2 R) : IsIncompTrans R ∧ IsSemiOrd1 R :=
  ⟨isIncompTrans_of_isSemiOrd2_of_isEuclidean_aux hE hS2,
    isSemiOrd1_of_isEuclidean_of_isSemiOrd2 hE hS2⟩

/-- Every left Euclidean relation satisfying the second semi-order property is both
incomparability-transitive and satisfies the first semi-order property. -/
theorem isIncompTrans_and_isSemiOrd1_of_isLeftEuclidean_of_isSemiOrd2 {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hS2 : IsSemiOrd2 R) : IsIncompTrans R ∧ IsSemiOrd1 R := by
  obtain ⟨hIT, hS1⟩ := isIncompTrans_and_isSemiOrd1_of_isEuclidean_of_isSemiOrd2
    (isEuclidean_inv.mpr hLE) (isSemiOrd2_inv.mpr hS2)
  exact ⟨isIncompTrans_inv.mp hIT, isSemiOrd1_inv.mp hS1⟩

private lemma exists_two_ne_triple_of_five_le_card (hcard : (5 : ℕ∞) ≤ ENat.card X)
    (u v w : X) :
    ∃ y z : X, y ≠ z ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w := by
  classical
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  let s : Finset X := Finset.univ.image f \ {u, v, w}
  have hs_card : 1 < s.card := by
    have himg : (Finset.univ.image f).card = 5 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    have hsub : ({u, v, w} : Finset X).card ≤ 3 :=
      (Finset.card_insert_le u {v, w}).trans (Nat.succ_le_succ (Finset.card_le_two))
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ.image f) ({u, v, w} : Finset X)
    have hinter : (Finset.univ.image f ∩ ({u, v, w} : Finset X)).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hsub
    change 1 < s.card
    dsimp only [s]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hs_card
  have hy_not : y ∉ ({u, v, w} : Finset X) := (Finset.mem_sdiff.mp hy).2
  have hz_not : z ∉ ({u, v, w} : Finset X) := (Finset.mem_sdiff.mp hz).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not hz_not
  exact ⟨y, z, hyz, hy_not.1, hy_not.2.1, hy_not.2.2, hz_not.1, hz_not.2.1, hz_not.2.2⟩

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, every left unique, right unique relation
satisfying the second semi-order property is either transitive or left serial. -/
theorem isTrans_or_isLeftSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hRU : IsRightUnique R)
    (hS2 : IsSemiOrd2 R) : R.IsTrans ∨ IsLeftSerial R := by
  classical
  by_contra h
  rw [not_or, isTrans_iff, isLeftSerial_iff] at h
  push Not at h
  obtain ⟨⟨a, b, c, hab, hbc, hnac⟩, ⟨d, hd⟩⟩ := h
  have hchain : ∃ x₁ x₂ : X, (d, x₁) ∈ R ∧ (x₁, x₂) ∈ R := by
    rcases isSemiOrd2_iff.mp hS2 (w := d) hab hbc with hda | had | hdb | hbd | hdc | hcd
    · exact ⟨a, b, hda, hab⟩
    · exact False.elim (hd a had)
    · obtain rfl : d = a := isLeftUnique_iff.mp hLU hdb hab
      exact ⟨b, c, hdb, hbc⟩
    · exact False.elim (hd b hbd)
    · obtain rfl : d = b := isLeftUnique_iff.mp hLU hdc hbc
      exact False.elim (hd a hab)
    · exact False.elim (hd c hcd)
  obtain ⟨x₁, x₂, hdx₁, hx₁x₂⟩ := hchain
  obtain ⟨y, z, hyz, hyd, hyx₁, hyx₂, hzd, hzx₁, hzx₂⟩ :=
    exists_two_ne_triple_of_five_le_card hcard d x₁ x₂
  have hstep : ∀ w : X, w ≠ d → w ≠ x₁ → w ≠ x₂ → (x₂, w) ∈ R := by
    intro w hwd hwx₁ hwx₂
    rcases isSemiOrd2_iff.mp hS2 (w := w) hdx₁ hx₁x₂ with h' | h' | h' | h' | h' | h'
    · exact False.elim (hd w h')
    · exact False.elim (hwx₁ (isRightUnique_iff.mp hRU h' hdx₁))
    · exact False.elim (hwd (isLeftUnique_iff.mp hLU h' hdx₁))
    · exact False.elim (hwx₂ (isRightUnique_iff.mp hRU h' hx₁x₂))
    · exact False.elim (hwx₁ (isLeftUnique_iff.mp hLU h' hx₁x₂))
    · exact h'
  exact hyz (isRightUnique_iff.mp hRU (hstep y hyd hyx₁ hyx₂) (hstep z hzd hzx₁ hzx₂))

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, every left unique, right unique relation
satisfying the second semi-order property is either transitive or right serial. -/
theorem isTrans_or_isSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hRU : IsRightUnique R)
    (hS2 : IsSemiOrd2 R) : R.IsTrans ∨ R.IsSerial := by
  rcases isTrans_or_isLeftSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2 (R := R.inv) hcard
      (isLeftUnique_inv.mpr hRU) (isRightUnique_inv.mpr hLU) (isSemiOrd2_inv.mpr hS2) with
    hT | hLS
  · exact .inl (isTrans_inv.mp hT)
  · exact .inr (isLeftSerial_inv.mp hLS)

/-- Four-element directed path `{(0, 1), (1, 2), (2, 3)}` on `Fin 4`, witnessing sharpness of the
cardinality bound `(5 : ℕ∞) ≤ ENat.card X` in
`isTrans_or_isLeftSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2` and
`isTrans_or_isSerial_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2`. -/
def semiOrd2Fin4PathRel : SetRel (Fin 4) (Fin 4) := {(0, 1), (1, 2), (2, 3)}

/-- Definitional expansion of `semiOrd2Fin4PathRel`. -/
lemma semiOrd2Fin4PathRel_def :
    semiOrd2Fin4PathRel =
      ({(0, 1), (1, 2), (2, 3)} : SetRel (Fin 4) (Fin 4)) := rfl

/-- Membership characterization for `semiOrd2Fin4PathRel`. -/
@[scoped simp, grind =] theorem mem_semiOrd2Fin4PathRel_iff {p : Fin 4 × Fin 4} :
    p ∈ semiOrd2Fin4PathRel ↔ p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 3) := by
  simp [semiOrd2Fin4PathRel_def]

/-- On `Fin 4`, `semiOrd2Fin4PathRel` is left unique, right unique, and satisfies the second
semi-order property, yet is neither transitive, left serial, nor right serial. -/
theorem semiOrd2Fin4PathRel_isLeftUnique_isRightUnique_isSemiOrd2_not_trans_serial :
    IsLeftUnique semiOrd2Fin4PathRel ∧
      IsRightUnique semiOrd2Fin4PathRel ∧
      IsSemiOrd2 semiOrd2Fin4PathRel ∧
      ¬ semiOrd2Fin4PathRel.IsTrans ∧
      ¬ IsLeftSerial semiOrd2Fin4PathRel ∧
      ¬ semiOrd2Fin4PathRel.IsSerial := by
  refine ⟨isLeftUnique_iff.mpr fun x₁ x₂ y h₁ h₂ ↦ ?_,
    isRightUnique_iff.mpr fun x y₁ y₂ h₁ h₂ ↦ ?_,
    isSemiOrd2_iff.mpr fun w x y z hxy hyz ↦ ?_,
    fun hT ↦ ?_, fun hLS ↦ ?_, fun hS ↦ ?_⟩
  · rcases mem_semiOrd2Fin4PathRel_iff.mp h₁ with h₁ | h₁ | h₁ <;>
      rcases mem_semiOrd2Fin4PathRel_iff.mp h₂ with h₂ | h₂ | h₂ <;>
      simp only [Prod.mk.injEq] at h₁ h₂ <;>
      rcases h₁ with ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h₂a, h₂b⟩ <;>
      simp_all
  · rcases mem_semiOrd2Fin4PathRel_iff.mp h₁ with h₁ | h₁ | h₁ <;>
      rcases mem_semiOrd2Fin4PathRel_iff.mp h₂ with h₂ | h₂ | h₂ <;>
      simp only [Prod.mk.injEq] at h₁ h₂ <;>
      rcases h₁ with ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h₂a, h₂b⟩ <;>
      simp_all
  · rcases mem_semiOrd2Fin4PathRel_iff.mp hxy with hxy' | hxy' | hxy' <;>
      rcases mem_semiOrd2Fin4PathRel_iff.mp hyz with hyz' | hyz' | hyz' <;>
      simp only [Prod.mk.injEq] at hxy' hyz' <;>
      rcases hxy' with ⟨rfl, rfl⟩ <;>
      rcases hyz' with ⟨hyz1, rfl⟩ <;>
      (simp at hyz1) <;>
      fin_cases w <;> simp
  · have h02 := isTrans_iff.mp hT (x := 0) (y := 1) (z := 2) (by simp) (by simp)
    simp at h02
  · obtain ⟨x, hx⟩ := isLeftSerial_iff.mp hLS 0
    simp at hx
  · obtain ⟨y, hy⟩ := isSerial_iff.mp hS 3
    simp at hy

/-- Every left unique relation satisfying the second semi-order property is either left Euclidean
or anti-transitive. -/
theorem isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2 {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS2 : IsSemiOrd2 R) : IsLeftEuclidean R ∨ IsAntiTrans R := by
  classical
  by_cases hAT : IsAntiTrans R
  · exact .inr hAT
  · exact .inl (isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans hLU hS2 hAT)

/-- Every left unique relation satisfying the second semi-order property is either left
quasi-reflexive or anti-transitive. -/
theorem isLeftQuasiRefl_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2 {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS2 : IsSemiOrd2 R) : IsLeftQuasiRefl R ∨ IsAntiTrans R :=
  (isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2 hLU hS2).imp
    IsLeftEuclidean.isLeftQuasiRefl id

/-- Every left unique relation satisfying the second semi-order property is either asymmetric or
vacuously quasi-transitive. -/
theorem isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isSemiOrd2 {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS2 : IsSemiOrd2 R) : IsAsymm R ∨ IsQuasiTrans R := by
  classical
  by_contra h
  rw [not_or, isAsymm_iff, isQuasiTrans_iff] at h
  push Not at h
  obtain ⟨⟨a, b, hab, hba⟩, ⟨c, d, e, hcd, hndc, hde, hned, -⟩⟩ := h
  have hstep : ∀ {u v : X}, (u, v) ∈ R → (v, u) ∈ R → (e, u) ∈ R ∨ (u, e) ∈ R → False := by
    intro u v huv hvu he
    rcases he with heu | hue
    · obtain rfl : e = v := isLeftUnique_iff.mp hLU heu hvu
      obtain rfl : u = d := isLeftUnique_iff.mp hLU huv hde
      exact hned heu
    · obtain rfl : u = d := isLeftUnique_iff.mp hLU hue hde
      obtain rfl : c = v := isLeftUnique_iff.mp hLU hcd hvu
      exact hndc huv
  rcases isSemiOrd2_iff.mp hS2 (w := e) hab hba with h' | h' | h' | h' | h' | h'
  · exact hstep hab hba (.inl h')
  · exact hstep hab hba (.inr h')
  · exact hstep hba hab (.inl h')
  · exact hstep hba hab (.inr h')
  · exact hstep hab hba (.inl h')
  · exact hstep hab hba (.inr h')

/-- Every left unique relation satisfying the second semi-order property is either asymmetric or
left serial. -/
theorem isAsymm_or_isLeftSerial_of_isLeftUnique_of_isSemiOrd2 {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS2 : IsSemiOrd2 R) : IsAsymm R ∨ IsLeftSerial R := by
  classical
  by_contra h
  rw [not_or, isAsymm_iff, isLeftSerial_iff] at h
  push Not at h
  obtain ⟨⟨a, b, hab, hba⟩, ⟨c, hc⟩⟩ := h
  rcases isSemiOrd2_iff.mp hS2 (w := c) hab hba with hca | hac | hcb | hbc | hca | hac
  · obtain rfl : c = b := isLeftUnique_iff.mp hLU hca hba
    exact hc a hab
  · exact hc a hac
  · obtain rfl : c = a := isLeftUnique_iff.mp hLU hcb hab
    exact hc b hba
  · exact hc b hbc
  · obtain rfl : c = b := isLeftUnique_iff.mp hLU hca hba
    exact hc a hab
  · exact hc a hac

/-- Every right unique relation satisfying the second semi-order property is either right Euclidean
or anti-transitive. -/
theorem isEuclidean_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hRU : IsRightUnique R) (hS2 : IsSemiOrd2 R) : R.IsEuclidean ∨ IsAntiTrans R :=
  (isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2
      (isLeftUnique_inv.mpr hRU) (isSemiOrd2_inv.mpr hS2)).imp
    isLeftEuclidean_inv.mp isAntiTrans_inv.mp

/-- Every right unique relation satisfying the second semi-order property is either right
quasi-reflexive or anti-transitive. -/
theorem isRightQuasiRefl_or_isAntiTrans_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hRU : IsRightUnique R) (hS2 : IsSemiOrd2 R) : IsRightQuasiRefl R ∨ IsAntiTrans R :=
  (isLeftQuasiRefl_or_isAntiTrans_of_isLeftUnique_of_isSemiOrd2
      (isLeftUnique_inv.mpr hRU) (isSemiOrd2_inv.mpr hS2)).imp
    isLeftQuasiRefl_inv.mp isAntiTrans_inv.mp

/-- Every right unique relation satisfying the second semi-order property is either asymmetric or
vacuously quasi-transitive. -/
theorem isAsymm_or_isQuasiTrans_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hRU : IsRightUnique R) (hS2 : IsSemiOrd2 R) : IsAsymm R ∨ IsQuasiTrans R :=
  (isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isSemiOrd2
      (isLeftUnique_inv.mpr hRU) (isSemiOrd2_inv.mpr hS2)).imp
    isAsymm_inv.mp isQuasiTrans_inv.mp

/-- Every right unique relation satisfying the second semi-order property is either asymmetric or
right serial. -/
theorem isAsymm_or_isSerial_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hRU : IsRightUnique R) (hS2 : IsSemiOrd2 R) : IsAsymm R ∨ R.IsSerial :=
  (isAsymm_or_isLeftSerial_of_isLeftUnique_of_isSemiOrd2
      (isLeftUnique_inv.mpr hRU) (isSemiOrd2_inv.mpr hS2)).imp
    isAsymm_inv.mp isLeftSerial_inv.mp

private lemma exists_ne_pair_of_three_le_card (hcard : (3 : ℕ∞) ≤ ENat.card X) (a b : X) :
    ∃ c : X, c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  by_cases h0 : f 0 ≠ a ∧ f 0 ≠ b
  · exact ⟨f 0, h0.1, h0.2⟩
  · by_cases h1 : f 1 ≠ a ∧ f 1 ≠ b
    · exact ⟨f 1, h1.1, h1.2⟩
    · rw [not_and_or, not_not, not_not] at h0 h1
      refine ⟨f 2, ?_, ?_⟩
      · rcases h0 with h0a | h0b
        · exact h0a ▸ h02.symm
        · rcases h1 with h1a | h1b
          · exact h1a ▸ h12.symm
          · exact absurd (h0b.trans h1b.symm) h01
      · rcases h0 with h0a | h0b
        · rcases h1 with h1a | h1b
          · exact absurd (h0a.trans h1a.symm) h01
          · exact h1b ▸ h12.symm
        · exact h0b ▸ h02.symm

/-- On a carrier `X` with `(3 : ℕ∞) ≤ ENat.card X`, every left unique, right unique relation
satisfying the second semi-order property is asymmetric. -/
theorem isAsymm_of_isLeftUnique_of_isRightUnique_of_isSemiOrd2 {R : SetRel X X}
    (hcard : (3 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hRU : IsRightUnique R)
    (hS2 : IsSemiOrd2 R) : IsAsymm R :=
  isAsymm_iff.mpr fun a b hab hba ↦ by
    obtain ⟨c, hca, hcb⟩ := exists_ne_pair_of_three_le_card hcard a b
    rcases isSemiOrd2_iff.mp hS2 (w := c) hab hba with h' | h' | h' | h' | h' | h'
    · exact hcb (isLeftUnique_iff.mp hLU h' hba)
    · exact hcb (isRightUnique_iff.mp hRU hab h').symm
    · exact hca (isLeftUnique_iff.mp hLU h' hab)
    · exact hca (isRightUnique_iff.mp hRU hba h').symm
    · exact hcb (isLeftUnique_iff.mp hLU h' hba)
    · exact hcb (isRightUnique_iff.mp hRU hab h').symm

/-- Every left quasi-reflexive relation satisfying the second semi-order property also satisfies
the first semi-order property. -/
theorem isSemiOrd1_of_isLeftQuasiRefl_of_isSemiOrd2 {R : SetRel X X}
    (hLQ : IsLeftQuasiRefl R) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ x y _ _ hxy hyx hyz ↦ by
    have hyy : (y, y) ∈ R := isLeftQuasiRefl_iff.mp hLQ hyz
    rcases isSemiOrd2_iff.mp hS2 (w := x) hyy hyy with h | h | h | h | h | h
    exacts [absurd h hxy, absurd h hyx, absurd h hxy, absurd h hyx, absurd h hxy, absurd h hyx]

/-- Every right quasi-reflexive relation satisfying the second semi-order property also satisfies
the first semi-order property. -/
theorem isSemiOrd1_of_isRightQuasiRefl_of_isSemiOrd2 {R : SetRel X X}
    (hRQ : IsRightQuasiRefl R) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_inv.mp
    (isSemiOrd1_of_isLeftQuasiRefl_of_isSemiOrd2
      (isLeftQuasiRefl_inv.mpr hRQ) (isSemiOrd2_inv.mpr hS2))

/-- Every quasi-reflexive relation satisfying the second semi-order property also satisfies the
first semi-order property. -/
theorem isSemiOrd1_of_isQuasiRefl_of_isSemiOrd2 {R : SetRel X X}
    (hQR : IsQuasiRefl R) (hS2 : IsSemiOrd2 R) : IsSemiOrd1 R :=
  isSemiOrd1_of_isLeftQuasiRefl_of_isSemiOrd2 (isQuasiRefl_iff.mp hQR).1 hS2

end SemiOrder2

/-! ### Scott–Suppes unit-interval semi-order witness on `ℚ` -/

section UnitIntervalSemiOrder

/-- The Scott–Suppes unit-interval semi-order `{(x, y) : ℚ × ℚ | x + 1 < y}` on `ℚ`. -/
def unitIntervalSemiOrder : SetRel ℚ ℚ := {p | p.1 + 1 < p.2}

/-- Definitional expansion of `unitIntervalSemiOrder`. -/
lemma unitIntervalSemiOrder_def :
    unitIntervalSemiOrder = {p : ℚ × ℚ | p.1 + 1 < p.2} := rfl

/-- Membership characterization for `unitIntervalSemiOrder`. -/
@[scoped simp, grind =] theorem mem_unitIntervalSemiOrder_iff {p : ℚ × ℚ} :
    p ∈ unitIntervalSemiOrder ↔ p.1 + 1 < p.2 := Iff.rfl

/-- On `ℚ`, `unitIntervalSemiOrder` is a semi-order (`IsSemiOrder`) that fails
incomparability-transitivity (`IsIncompTrans`), as witnessed by `0`, `1 / 2`, and `3 / 2`.
-/
theorem unitIntervalSemiOrder_isSemiOrder_and_not_isIncompTrans :
    IsSemiOrder unitIntervalSemiOrder ∧ ¬ IsIncompTrans unitIntervalSemiOrder := by
  refine ⟨isSemiOrder_iff.mpr ⟨isAsymm_iff.mpr fun x y hxy hyx ↦ ?_,
      isSemiOrd1_iff.mpr fun w x y z hwx hxy hyx hyz ↦ ?_,
      isSemiOrd2_iff.mpr fun w x y z hxy hyz ↦ ?_⟩, fun hIT ↦ ?_⟩
  · simp only [mem_unitIntervalSemiOrder_iff] at hxy hyx
    linarith
  · simp only [mem_unitIntervalSemiOrder_iff] at hwx hxy hyx hyz ⊢
    linarith
  · simp only [mem_unitIntervalSemiOrder_iff] at hxy hyz ⊢
    rcases le_or_gt w y with hwy | hyw
    · exact .inr (.inr (.inr (.inr (.inl (by linarith)))))
    · exact .inr (.inl (by linarith))
  · have h01 : ((0 : ℚ), (1 / 2 : ℚ)) ∉ unitIntervalSemiOrder := by
      simp only [mem_unitIntervalSemiOrder_iff]; norm_num
    have h10 : ((1 / 2 : ℚ), (0 : ℚ)) ∉ unitIntervalSemiOrder := by
      simp only [mem_unitIntervalSemiOrder_iff]; norm_num
    have h12 : ((1 / 2 : ℚ), (3 / 2 : ℚ)) ∉ unitIntervalSemiOrder := by
      simp only [mem_unitIntervalSemiOrder_iff]; norm_num
    have h21 : ((3 / 2 : ℚ), (1 / 2 : ℚ)) ∉ unitIntervalSemiOrder := by
      simp only [mem_unitIntervalSemiOrder_iff]; norm_num
    have h02 : ((0 : ℚ), (3 / 2 : ℚ)) ∈ unitIntervalSemiOrder := by
      simp only [mem_unitIntervalSemiOrder_iff]; norm_num
    exact (isIncompTrans_iff.mp hIT h01 h10 h12 h21).1 h02

end UnitIntervalSemiOrder

end Papers.arxiv_1806_05036
