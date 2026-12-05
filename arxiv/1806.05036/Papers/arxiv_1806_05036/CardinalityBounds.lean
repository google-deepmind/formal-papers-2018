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
public import Papers.arxiv_1806_05036.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Sharp Finite Cardinality Bounds and Separating Examples

This module formalizes the finite-cardinality threshold laws and minimal separating counterexamples
of Section 5 (Laws 186, 227, 243, 251, 252, 255, 257, and 258) of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`):

- **Nonempty dense asymmetric relations (Law 186)**: Every nonempty dense asymmetric binary
  relation on `X` forces `(7 : ℕ∞) ≤ ENat.card X`, so any dense asymmetric relation on a carrier of
  at most `6` elements is empty; conversely, the regular tournament `exm186Fin7Rel` on
  `Fin 7` pushes forward along embeddings to yield the exact threshold characterization
  `exists_nonempty_isDense_isAsymm_iff`, while `ratLtRel` provides the standard
  infinite witness on `ℚ`.
- **Transitive relations with the second semi-order property (Law 227)**: On carriers with
  `ENat.card X ≤ 5`, transitivity and the second semi-order property imply anti-symmetry or the
  first semi-order property; `exm227Fin6Rel` witnesses sharpness on `Fin 6`.
- **Asymmetric serial relations and the second semi-order property (Laws 243 and 251)**: On
  carriers with `ENat.card X ≤ 5`, asymmetry and left seriality together with either right
  seriality or right uniqueness imply the second semi-order property; the disjoint union of two
  directed `3`-cycles `exm251Fin6Rel` witnesses sharpness of both laws simultaneously on
  `Fin 6`.
- **Uniqueness, non-seriality, and generalized transitivity/anti-symmetry (Laws 252, 255, 257)**:
  On carriers with `ENat.card X ≤ 5`, a binary relation must be anti-transitive, anti-symmetric, or
  quasi-transitive whenever it is (1) left and right unique, (2) left unique and not left serial,
  or (3) right unique and not right serial; `exm252Fin6Rel1`, `exm255Fin6Rel2`, and
  `exm257Fin6Rel3` witness sharpness on `Fin 6`.
- **Transitive left-and-right serial relations with the second semi-order property (Law 258)**: On
  carriers with `ENat.card X ≤ 5`, transitivity, the second semi-order property, left seriality,
  and right seriality imply the first semi-order property; `exm258Fin6Rel` witnesses
  sharpness on `Fin 6`.

## Main declarations

- Law 186 (threshold `7`, Paley tournament on `Fin 7`, and strict order on `ℚ`):
  `seven_le_enatCard_of_nonempty_of_isDense_of_isAsymm`,
  `not_nonempty_and_isDense_and_isAsymm_of_enatCard_le_six`,
  `eq_empty_of_isDense_of_isAsymm_of_enatCard_le_six`,
  `exm186Fin7Rel`, `exm186Fin7Rel_def`, `mem_exm186Fin7Rel_iff`,
  `exm186Fin7Rel_nonempty`, `exm186Fin7Rel_isDense`, `exm186Fin7Rel_isAsymm`,
  `exm186Fin7Rel_props`, `exists_nonempty_isDense_isAsymm_iff`,
  `ratLtRel`, `ratLtRel_def`, `mem_ratLtRel_iff`, `ratLtRel_nonempty`,
  `ratLtRel_isDense`, `ratLtRel_isAsymm`, `ratLtRel_props`.
- Law 227 (threshold `6` and `Fin 6` counterexample):
  `exm227Fin6Rel`, `exm227Fin6Rel_def`, `mem_exm227Fin6Rel_iff`,
  `exm227Fin6Rel_isTrans`, `not_isAntisymm_exm227Fin6Rel`,
  `exm227Fin6Rel_isSemiOrd2`, `not_isSemiOrd1_exm227Fin6Rel`,
  `exm227Fin6Rel_props`,
  `isAntisymm_or_isSemiOrd1_of_isTrans_of_isSemiOrd2_of_enatCard_le_five`.
- Laws 243 and 251 (threshold `6` and two-cycle counterexample on `Fin 6`):
  `exm251Fin6Rel`, `exm251Fin6Rel_def`, `mem_exm251Fin6Rel_iff`,
  `exm251Fin6Rel_isRightUnique`, `exm251Fin6Rel_isLeftUnique`,
  `exm251Fin6Rel_isLeftSerial`, `exm251Fin6Rel_isSerial`,
  `exm251Fin6Rel_isAsymm`, `not_isSemiOrd2_exm251Fin6Rel`,
  `exm251Fin6Rel_props`,
  `isSemiOrd2_of_isAsymm_of_isLeftSerial_of_isSerial_of_enatCard_le_five`,
  `isSemiOrd2_of_isRightUnique_of_isAsymm_of_isLeftSerial_of_enatCard_le_five`.
- Laws 252, 255, and 257 (threshold `6` and three `Fin 6` counterexamples):
  `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_isRightUnique_le_five`,
  `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_not_isLeftSerial_le_five`,
  `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isRightUnique_not_isSerial_le_five`,
  `exm252Fin6Rel1`, `exm252Fin6Rel1_def`, `mem_exm252Fin6Rel1_iff`,
  `exm252Fin6Rel1_isLeftUnique`, `exm252Fin6Rel1_isRightUnique`,
  `not_isLeftSerial_exm252Fin6Rel1`, `not_isSerial_exm252Fin6Rel1`,
  `not_isAntiTrans_exm252Fin6Rel1`, `not_isAntisymm_exm252Fin6Rel1`,
  `not_isQuasiTrans_exm252Fin6Rel1`, `exm252Fin6Rel1_props`,
  `exm255Fin6Rel2`, `exm255Fin6Rel2_def`, `mem_exm255Fin6Rel2_iff`,
  `exm255Fin6Rel2_isLeftUnique`, `not_isRightUnique_exm255Fin6Rel2`,
  `not_isLeftSerial_exm255Fin6Rel2`, `not_isAntiTrans_exm255Fin6Rel2`,
  `not_isAntisymm_exm255Fin6Rel2`, `not_isQuasiTrans_exm255Fin6Rel2`,
  `exm255Fin6Rel2_props`,
  `exm257Fin6Rel3`, `exm257Fin6Rel3_def`, `mem_exm257Fin6Rel3_iff`,
  `exm257Fin6Rel3_eq_inv`, `exm257Fin6Rel3_isRightUnique`,
  `not_isLeftUnique_exm257Fin6Rel3`, `not_isSerial_exm257Fin6Rel3`,
  `not_isAntiTrans_exm257Fin6Rel3`, `not_isAntisymm_exm257Fin6Rel3`,
  `not_isQuasiTrans_exm257Fin6Rel3`, `exm257Fin6Rel3_props`.
- Law 258 (threshold `6` and `Fin 6` counterexample):
  `exm258Fin6Rel`, `exm258Fin6Rel_def`, `mem_exm258Fin6Rel_iff`,
  `exm258Fin6Rel_isTrans`, `exm258Fin6Rel_isLeftSerial`,
  `exm258Fin6Rel_isSerial`, `exm258Fin6Rel_isSemiOrd2`,
  `not_isSemiOrd1_exm258Fin6Rel`, `exm258Fin6Rel_props`,
  `isSemiOrd1_of_isTrans_of_isSemiOrd2_of_isLeftSerial_of_isSerial_of_card_le_five`.

## Source correspondence

- Section 5 (`\label{Examples}`):
  - `\label{exm 186}`, `\label{asymmetric dense minimum count}`,
    `\label{asymmetric dense 7-element example}` (`\QRef{186}`):
    `seven_le_enatCard_of_nonempty_of_isDense_of_isAsymm`,
    `not_nonempty_and_isDense_and_isAsymm_of_enatCard_le_six`,
    `eq_empty_of_isDense_of_isAsymm_of_enatCard_le_six`,
    `exm186Fin7Rel`, `exm186Fin7Rel_def`, `mem_exm186Fin7Rel_iff`,
    `exm186Fin7Rel_nonempty`, `exm186Fin7Rel_isDense`,
    `exm186Fin7Rel_isAsymm`, `exm186Fin7Rel_props`,
    `exists_nonempty_isDense_isAsymm_iff`, `ratLtRel`, `ratLtRel_def`,
    `mem_ratLtRel_iff`, `ratLtRel_nonempty`, `ratLtRel_isDense`,
    `ratLtRel_isAsymm`, `ratLtRel_props`.
  - `\label{exm 227}`, `\label{Counter-example 227}` (`\QRef{227}`):
    `exm227Fin6Rel`, `exm227Fin6Rel_def`, `mem_exm227Fin6Rel_iff`,
    `exm227Fin6Rel_isTrans`, `not_isAntisymm_exm227Fin6Rel`,
    `exm227Fin6Rel_isSemiOrd2`, `not_isSemiOrd1_exm227Fin6Rel`,
    `exm227Fin6Rel_props`,
    `isAntisymm_or_isSemiOrd1_of_isTrans_of_isSemiOrd2_of_enatCard_le_five`.
  - `\label{exm 243,251}`, `\label{Counter-example 251}` (`\QRef{243}`, `\QRef{251}`):
    `exm251Fin6Rel`, `exm251Fin6Rel_def`, `mem_exm251Fin6Rel_iff`,
    `exm251Fin6Rel_isRightUnique`, `exm251Fin6Rel_isLeftUnique`,
    `exm251Fin6Rel_isLeftSerial`, `exm251Fin6Rel_isSerial`,
    `exm251Fin6Rel_isAsymm`, `not_isSemiOrd2_exm251Fin6Rel`,
    `exm251Fin6Rel_props`,
    `isSemiOrd2_of_isAsymm_of_isLeftSerial_of_isSerial_of_enatCard_le_five`,
    `isSemiOrd2_of_isRightUnique_of_isAsymm_of_isLeftSerial_of_enatCard_le_five`.
  - `\label{exm 252,255,257}` (`\QRef{252}`, `\QRef{255}`, `\QRef{257}`):
    `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_isRightUnique_le_five`,
    `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_not_isLeftSerial_le_five`,
    `isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isRightUnique_not_isSerial_le_five`,
    `exm252Fin6Rel1`, `exm252Fin6Rel1_def`, `mem_exm252Fin6Rel1_iff`,
    `exm252Fin6Rel1_isLeftUnique`, `exm252Fin6Rel1_isRightUnique`,
    `not_isLeftSerial_exm252Fin6Rel1`, `not_isSerial_exm252Fin6Rel1`,
    `not_isAntiTrans_exm252Fin6Rel1`, `not_isAntisymm_exm252Fin6Rel1`,
    `not_isQuasiTrans_exm252Fin6Rel1`, `exm252Fin6Rel1_props`,
    `exm255Fin6Rel2`, `exm255Fin6Rel2_def`, `mem_exm255Fin6Rel2_iff`,
    `exm255Fin6Rel2_isLeftUnique`, `not_isRightUnique_exm255Fin6Rel2`,
    `not_isLeftSerial_exm255Fin6Rel2`, `not_isAntiTrans_exm255Fin6Rel2`,
    `not_isAntisymm_exm255Fin6Rel2`, `not_isQuasiTrans_exm255Fin6Rel2`,
    `exm255Fin6Rel2_props`,
    `exm257Fin6Rel3`, `exm257Fin6Rel3_def`, `mem_exm257Fin6Rel3_iff`,
    `exm257Fin6Rel3_eq_inv`, `exm257Fin6Rel3_isRightUnique`,
    `not_isLeftUnique_exm257Fin6Rel3`, `not_isSerial_exm257Fin6Rel3`,
    `not_isAntiTrans_exm257Fin6Rel3`, `not_isAntisymm_exm257Fin6Rel3`,
    `not_isQuasiTrans_exm257Fin6Rel3`, `exm257Fin6Rel3_props`.
  - `\label{exm 258}`, `\label{Counter-example 258}` (`\QRef{258}`):
    `exm258Fin6Rel`, `exm258Fin6Rel_def`, `mem_exm258Fin6Rel_iff`,
    `exm258Fin6Rel_isTrans`, `exm258Fin6Rel_isLeftSerial`,
    `exm258Fin6Rel_isSerial`, `exm258Fin6Rel_isSemiOrd2`,
    `not_isSemiOrd1_exm258Fin6Rel`, `exm258Fin6Rel_props`,
    `isSemiOrd1_of_isTrans_of_isSemiOrd2_of_isLeftSerial_of_isSerial_of_card_le_five`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

section TupleInjectivityHelpers

private def vec6 {X : Type*} (a b c d e f : X) (i : Fin 6) : X :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private lemma injective_vec6 {X : Type*} {a b c d e f : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective (vec6 a b c d e f) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

private def vec7 {X : Type*} (x₀ x₁ x₂ y z₀ z₁ z₂ : X) (i : Fin 7) : X :=
  match i.val with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => y | 4 => z₀ | 5 => z₁ | _ => z₂

private lemma injective_vec7 {X : Type*} {x₀ x₁ x₂ y z₀ z₁ z₂ : X}
    (hx₀x₁ : x₀ ≠ x₁) (hx₀x₂ : x₀ ≠ x₂) (hx₀y : x₀ ≠ y)
    (hx₀z₀ : x₀ ≠ z₀) (hx₀z₁ : x₀ ≠ z₁) (hx₀z₂ : x₀ ≠ z₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y : x₁ ≠ y)
    (hx₁z₀ : x₁ ≠ z₀) (hx₁z₁ : x₁ ≠ z₁) (hx₁z₂ : x₁ ≠ z₂)
    (hx₂y : x₂ ≠ y) (hx₂z₀ : x₂ ≠ z₀) (hx₂z₁ : x₂ ≠ z₁) (hx₂z₂ : x₂ ≠ z₂)
    (hyz₀ : y ≠ z₀) (hyz₁ : y ≠ z₁) (hyz₂ : y ≠ z₂)
    (hz₀z₁ : z₀ ≠ z₁) (hz₀z₂ : z₀ ≠ z₂) (hz₁z₂ : z₁ ≠ z₂) :
    Function.Injective (vec7 x₀ x₁ x₂ y z₀ z₁ z₂) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

end TupleInjectivityHelpers

section NonemptyDenseAsymm

/-! ### Nonempty dense asymmetric relations: 7-element threshold, Paley witness, and rationals -/

/-- Any nonempty, dense, asymmetric homogeneous binary relation `R : SetRel X X` forces the carrier
`X` to have extended cardinality at least `7`. -/
theorem seven_le_enatCard_of_nonempty_of_isDense_of_isAsymm {X : Type*} {R : SetRel X X}
    (hne : R.Nonempty) (hd : IsDense R) (ha : IsAsymm R) :
    (7 : ℕ∞) ≤ ENat.card X := by
  have asym := isAsymm_iff.mp ha
  have dense := isDense_iff_exists.mp hd
  have ne_of_mem : ∀ {u v : X}, (u, v) ∈ R → u ≠ v := by rintro u v huv rfl; exact asym huv huv
  have ne_of_path2 : ∀ {u w v : X}, (u, w) ∈ R → (w, v) ∈ R → u ≠ v := by
    rintro u w v huw hwv rfl; exact asym huw hwv
  obtain ⟨⟨x₀, z₀⟩, hx₀z₀⟩ := hne
  obtain ⟨y, hx₀y, hyz₀⟩ := dense hx₀z₀
  obtain ⟨x₁, hx₀x₁, hx₁y⟩ := dense hx₀y
  obtain ⟨x₂, hx₁x₂, hx₂y⟩ := dense hx₁y
  obtain ⟨z₁, hyz₁, hz₁z₀⟩ := dense hyz₀
  obtain ⟨z₂, hyz₂, hz₂z₁⟩ := dense hyz₁
  have hinj : Function.Injective (vec7 x₀ x₁ x₂ y z₀ z₁ z₂) :=
    injective_vec7
      (ne_of_mem hx₀x₁) (ne_of_path2 hx₀x₁ hx₁x₂) (ne_of_mem hx₀y)
      (ne_of_path2 hx₀y hyz₀) (ne_of_path2 hx₀y hyz₁) (ne_of_path2 hx₀y hyz₂)
      (ne_of_mem hx₁x₂) (ne_of_mem hx₁y)
      (ne_of_path2 hx₁y hyz₀) (ne_of_path2 hx₁y hyz₁) (ne_of_path2 hx₁y hyz₂)
      (ne_of_mem hx₂y) (ne_of_path2 hx₂y hyz₀) (ne_of_path2 hx₂y hyz₁) (ne_of_path2 hx₂y hyz₂)
      (ne_of_mem hyz₀) (ne_of_mem hyz₁) (ne_of_mem hyz₂)
      (ne_of_mem hz₁z₀).symm (ne_of_path2 hz₂z₁ hz₁z₀).symm (ne_of_mem hz₂z₁).symm
  exact natCast_le_enatCard_iff.mpr ⟨⟨vec7 x₀ x₁ x₂ y z₀ z₁ z₂, hinj⟩⟩

/-- On a carrier `X` of extended cardinality at most `6`, no binary relation `R : SetRel X X` can
be simultaneously nonempty, dense, and asymmetric. -/
theorem not_nonempty_and_isDense_and_isAsymm_of_enatCard_le_six {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 6) :
    ¬ (R.Nonempty ∧ IsDense R ∧ IsAsymm R) := by
  rintro ⟨hne, hd, ha⟩
  have h7 := seven_le_enatCard_of_nonempty_of_isDense_of_isAsymm hne hd ha
  have hle : (7 : ℕ) ≤ 6 := Nat.cast_le.mp (h7.trans hcard)
  omega

/-- Any dense, asymmetric binary relation `R : SetRel X X` on a carrier with `ENat.card X ≤ 6` is
empty. -/
theorem eq_empty_of_isDense_of_isAsymm_of_enatCard_le_six {X : Type*} {R : SetRel X X}
    (hcard : ENat.card X ≤ 6) (hd : IsDense R) (ha : IsAsymm R) :
    R = ∅ := by
  by_contra hne
  exact not_nonempty_and_isDense_and_isAsymm_of_enatCard_le_six hcard
    ⟨Set.nonempty_iff_ne_empty.mpr hne, hd, ha⟩

/-- The regular quadratic-residue tournament on `Fin 7` in which `(x, z)` is an edge whenever
`z - x ∈ {1, 2, 4}`, so every vertex has `3`-cycle out-neighborhood and `3`-cycle in-neighborhood.
-/
def exm186Fin7Rel : SetRel (Fin 7) (Fin 7) :=
  {p | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2 ∨ p.2 - p.1 = 4}

/-- Definitional expansion of `exm186Fin7Rel`. -/
lemma exm186Fin7Rel_def :
    exm186Fin7Rel = {p : Fin 7 × Fin 7 | p.2 - p.1 = 1 ∨ p.2 - p.1 = 2 ∨ p.2 - p.1 = 4} := rfl

/-- Pointwise membership characterization of `exm186Fin7Rel`. -/
@[scoped simp, grind =] theorem mem_exm186Fin7Rel_iff {x z : Fin 7} :
    (x, z) ∈ exm186Fin7Rel ↔ z - x = 1 ∨ z - x = 2 ∨ z - x = 4 := Iff.rfl

/-- `exm186Fin7Rel` is nonempty. -/
theorem exm186Fin7Rel_nonempty : exm186Fin7Rel.Nonempty :=
  ⟨(0, 1), by simp⟩

/-- `exm186Fin7Rel` is dense: every edge `(x, z)` factors through `x + 4 * (z - x)`. -/
theorem exm186Fin7Rel_isDense : IsDense exm186Fin7Rel := by
  rw [isDense_iff_exists]
  intro x z hxz
  have hstep : ∀ d : Fin 7, d = 1 ∨ d = 2 ∨ d = 4 →
      (4 * d = 1 ∨ 4 * d = 2 ∨ 4 * d = 4) ∧
        (d - 4 * d = 1 ∨ d - 4 * d = 2 ∨ d - 4 * d = 4) := by
    decide
  refine ⟨x + 4 * (z - x), ?_⟩
  have h1 : (x + 4 * (z - x)) - x = 4 * (z - x) := add_sub_cancel_left x (4 * (z - x))
  have hsub : z - (x + 4 * (z - x)) = (z - x) - 4 * (z - x) :=
    sub_add_eq_sub_sub z x (4 * (z - x))
  obtain ⟨hl, hr⟩ := hstep (z - x) (mem_exm186Fin7Rel_iff.mp hxz)
  exact ⟨mem_exm186Fin7Rel_iff.mpr (h1.symm ▸ hl), mem_exm186Fin7Rel_iff.mpr (hsub.symm ▸ hr)⟩

/-- `exm186Fin7Rel` is asymmetric because `{1, 2, 4}` is disjoint from `{-1, -2, -4}` in
`Fin 7`. -/
theorem exm186Fin7Rel_isAsymm : IsAsymm exm186Fin7Rel := by
  rw [isAsymm_iff]
  intro x z hxz hzx
  have hdisj : ∀ d : Fin 7, d = 1 ∨ d = 2 ∨ d = 4 → ¬ (-d = 1 ∨ -d = 2 ∨ -d = 4) := by
    decide
  exact hdisj (z - x) (mem_exm186Fin7Rel_iff.mp hxz)
    (by simpa only [neg_sub] using mem_exm186Fin7Rel_iff.mp hzx)

/-- `exm186Fin7Rel` simultaneously satisfies nonemptiness, density, and asymmetry on `Fin 7`.
-/
theorem exm186Fin7Rel_props :
    exm186Fin7Rel.Nonempty ∧ IsDense exm186Fin7Rel ∧ IsAsymm exm186Fin7Rel :=
  ⟨exm186Fin7Rel_nonempty, exm186Fin7Rel_isDense, exm186Fin7Rel_isAsymm⟩

/-- A carrier `X` admits a nonempty, dense, asymmetric binary relation if and only if
`(7 : ℕ∞) ≤ ENat.card X`. -/
theorem exists_nonempty_isDense_isAsymm_iff {X : Type*} :
    (∃ R : SetRel X X, R.Nonempty ∧ IsDense R ∧ IsAsymm R) ↔ (7 : ℕ∞) ≤ ENat.card X := by
  refine ⟨fun ⟨R, hne, hd, ha⟩ ↦ seven_le_enatCard_of_nonempty_of_isDense_of_isAsymm hne hd ha,
    fun h7 ↦ ?_⟩
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp h7
  let R : SetRel X X := {p | ∃ i j : Fin 7, (i, j) ∈ exm186Fin7Rel ∧ f i = p.1 ∧ f j = p.2}
  refine ⟨R, ?_, ?_, ?_⟩
  · obtain ⟨⟨i, j⟩, hij⟩ := exm186Fin7Rel_nonempty
    exact ⟨(f i, f j), i, j, hij, rfl, rfl⟩
  · rw [isDense_iff_exists]
    rintro x z ⟨i, j, hij, rfl, rfl⟩
    obtain ⟨k, hik, hkj⟩ := isDense_iff_exists.mp exm186Fin7Rel_isDense hij
    exact ⟨f k, ⟨i, k, hik, rfl, rfl⟩, ⟨k, j, hkj, rfl, rfl⟩⟩
  · rw [isAsymm_iff]
    rintro x z ⟨i, j, hij, rfl, rfl⟩ ⟨i', j', hi'j', hij', hji'⟩
    have h1 : j = i' := f.injective hij'.symm
    have h2 : i = j' := f.injective hji'.symm
    subst h1 h2
    exact isAsymm_iff.mp exm186Fin7Rel_isAsymm hij hi'j'

/-- The usual strict ordering `<` on the rational numbers `ℚ`, viewed as a homogeneous binary
relation `SetRel ℚ ℚ`. -/
def ratLtRel : SetRel ℚ ℚ :=
  {p | p.1 < p.2}

/-- Definitional expansion of `ratLtRel`. -/
lemma ratLtRel_def : ratLtRel = {p : ℚ × ℚ | p.1 < p.2} := rfl

/-- Pointwise membership characterization of `ratLtRel`. -/
@[scoped simp, grind =] theorem mem_ratLtRel_iff {x y : ℚ} : (x, y) ∈ ratLtRel ↔ x < y := Iff.rfl

/-- `ratLtRel` is nonempty. -/
theorem ratLtRel_nonempty : ratLtRel.Nonempty :=
  ⟨(0, 1), by simp⟩

/-- `ratLtRel` is dense on `ℚ`. -/
theorem ratLtRel_isDense : IsDense ratLtRel :=
  isDense_iff_exists.mpr fun {_ _} hxz ↦ exists_between (mem_ratLtRel_iff.mp hxz)

/-- `ratLtRel` is asymmetric on `ℚ`. -/
theorem ratLtRel_isAsymm : IsAsymm ratLtRel :=
  isAsymm_iff.mpr fun {_ _} hxz hzx ↦ lt_asymm (mem_ratLtRel_iff.mp hxz) (mem_ratLtRel_iff.mp hzx)

/-- The strict ordering `ratLtRel` on `ℚ` is nonempty, dense, and asymmetric. -/
theorem ratLtRel_props : ratLtRel.Nonempty ∧ IsDense ratLtRel ∧ IsAsymm ratLtRel :=
  ⟨ratLtRel_nonempty, ratLtRel_isDense, ratLtRel_isAsymm⟩

end NonemptyDenseAsymm

section TransSemiOrd2Threshold

/-! ### Transitive relations with the second semi-order property: 5-element law and `Fin 6` witness
-/

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0, b = 1, c = 2, d = 3, e = 4, f = 5`)
consisting of `(0, 2)`, `(1, 3)`, and all pairs `(x, y)` with `4 ≤ y`. -/
def exm227Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 3) ∨ 4 ≤ p.2}

/-- Definitional expansion of `exm227Fin6Rel`. -/
lemma exm227Fin6Rel_def :
    exm227Fin6Rel = {p : Fin 6 × Fin 6 | (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 3) ∨ 4 ≤ p.2} :=
  rfl

/-- Pointwise membership characterization of `exm227Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm227Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm227Fin6Rel ↔ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ 4 ≤ y := Iff.rfl

/-- `exm227Fin6Rel` is transitive. -/
theorem exm227Fin6Rel_isTrans : exm227Fin6Rel.IsTrans := by
  rw [isTrans_iff]
  intro x y z hxy hyz
  rcases mem_exm227Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
  · simp at hxy
  · simp at hxy
  · exact mem_exm227Fin6Rel_iff.mpr (.inr (.inr hz))

/-- `exm227Fin6Rel` is not anti-symmetric, witnessed by `(4, 5)` and `(5, 4)`. -/
theorem not_isAntisymm_exm227Fin6Rel : ¬ IsAntisymm exm227Fin6Rel := by
  rw [isAntisymm_iff]
  intro h
  exact h (x := 4) (y := 5) (by simp) (by decide) (by simp)

/-- `exm227Fin6Rel` satisfies the second semi-order property because every two-step chain
terminates in `{4, 5}`, which receives an edge from every vertex. -/
theorem exm227Fin6Rel_isSemiOrd2 : IsSemiOrd2 exm227Fin6Rel := by
  rw [isSemiOrd2_iff]
  intro w x y z hxy hyz
  rcases mem_exm227Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
  · simp at hxy
  · simp at hxy
  · exact .inr (.inr (.inr (.inr (.inl (mem_exm227Fin6Rel_iff.mpr (.inr (.inr hz)))))))

/-- `exm227Fin6Rel` violates the first semi-order property, witnessed by `(0, 2)` and
`(1, 3)` with `1, 2` incomparable and `(0, 3) ∉ exm227Fin6Rel`. -/
theorem not_isSemiOrd1_exm227Fin6Rel : ¬ IsSemiOrd1 exm227Fin6Rel := by
  rw [isSemiOrd1_iff]
  intro h
  have h03 := h (w := 0) (x := 2) (y := 1) (z := 3) (by simp) (by simp) (by simp) (by simp)
  simp at h03

/-- `exm227Fin6Rel` is transitive and satisfies the second semi-order property, yet is
neither anti-symmetric nor satisfies the first semi-order property. -/
theorem exm227Fin6Rel_props :
    exm227Fin6Rel.IsTrans ∧ ¬ IsAntisymm exm227Fin6Rel ∧
      IsSemiOrd2 exm227Fin6Rel ∧ ¬ IsSemiOrd1 exm227Fin6Rel :=
  ⟨exm227Fin6Rel_isTrans, not_isAntisymm_exm227Fin6Rel,
    exm227Fin6Rel_isSemiOrd2, not_isSemiOrd1_exm227Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive binary relation satisfying the
second semi-order property is either anti-symmetric or satisfies the first semi-order property. -/
theorem isAntisymm_or_isSemiOrd1_of_isTrans_of_isSemiOrd2_of_enatCard_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (htr : R.IsTrans) (hs2 : IsSemiOrd2 R) :
    IsAntisymm R ∨ IsSemiOrd1 R := by
  by_contra hnot
  obtain ⟨hnas, hns1⟩ := not_or.mp hnot
  have tr := isTrans_iff.mp htr
  have s2 := isSemiOrd2_iff.mp hs2
  rw [isAntisymm_iff] at hnas
  push Not at hnas
  obtain ⟨e, f, hef_mem, hef, hfe_mem⟩ := hnas
  rw [isSemiOrd1_iff] at hns1
  push Not at hns1
  obtain ⟨a, c, b, d, hac, hcb, hbc, hbd, hnad⟩ := hns1
  have hnda : (d, a) ∉ R := fun hda ↦ hbc (tr hbd (tr hda hac))
  have comp_pair : ∀ {u v : X}, (u, v) ∈ R → (v, u) ∈ R → ∀ w : X, (w, u) ∈ R ∨ (u, w) ∈ R := by
    intro u v huv hvu w
    rcases s2 (w := w) huv hvu with h | h | h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact .inl (tr h hvu)
    · exact .inr (tr huv h)
    · exact .inl h
    · exact .inr h
  have comp_e := comp_pair hef_mem hfe_mem
  have comp_f := comp_pair hfe_mem hef_mem
  have no_loop_of_incomp : ∀ {u v : X}, (u, v) ∉ R → (v, u) ∉ R → (u, u) ∉ R := by
    intro u v huv hvu huu
    rcases s2 (w := v) huu huu with h | h | h | h | h | h <;> exact absurd h ‹_›
  have not_all_comp_a : ¬ ∀ w : X, (w, a) ∈ R ∨ (a, w) ∈ R := fun h ↦ (h d).elim hnda hnad
  have not_all_comp_b : ¬ ∀ w : X, (w, b) ∈ R ∨ (b, w) ∈ R := fun h ↦ (h c).elim hcb hbc
  have not_all_comp_c : ¬ ∀ w : X, (w, c) ∈ R ∨ (c, w) ∈ R := fun h ↦ (h b).elim hbc hcb
  have not_all_comp_d : ¬ ∀ w : X, (w, d) ∈ R ∨ (d, w) ∈ R := fun h ↦ (h a).elim hnad hnda
  have hinj : Function.Injective (vec6 a b c d e f) :=
    injective_vec6
      (by rintro rfl; exact hnad hbd) (by rintro rfl; exact no_loop_of_incomp hcb hbc hac)
      (by rintro rfl; exact hbc (tr hbd hac))
      (by rintro rfl; exact not_all_comp_a comp_e) (by rintro rfl; exact not_all_comp_a comp_f)
      (by rintro rfl; exact hnad (tr hac hbd)) (by rintro rfl; exact no_loop_of_incomp hbc hcb hbd)
      (by rintro rfl; exact not_all_comp_b comp_e) (by rintro rfl; exact not_all_comp_b comp_f)
      (by rintro rfl; exact hbc hbd)
      (by rintro rfl; exact not_all_comp_c comp_e) (by rintro rfl; exact not_all_comp_c comp_f)
      (by rintro rfl; exact not_all_comp_d comp_e) (by rintro rfl; exact not_all_comp_d comp_f) hef
  exact not_enatCard_le_of_injective hinj hcard

end TransSemiOrd2Threshold

section AsymmSerialSemiOrd2Threshold

/-! ### Asymmetric serial relations and the second semi-order property (Laws 243 and 251) -/

/-- Disjoint union of two directed `3`-cycles `0 → 1 → 2 → 0` and `3 → 4 → 5 → 3` on `Fin 6`. -/
def exm251Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
    (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 3)}

/-- Definitional expansion of `exm251Fin6Rel`. -/
lemma exm251Fin6Rel_def :
    exm251Fin6Rel = {p : Fin 6 × Fin 6 |
      (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
        (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 3)} := rfl

/-- Pointwise membership characterization of `exm251Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm251Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm251Fin6Rel ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
        (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 3) := Iff.rfl

/-- `exm251Fin6Rel` is right unique. -/
theorem exm251Fin6Rel_isRightUnique : IsRightUnique exm251Fin6Rel := by
  rw [isRightUnique_iff]
  intro x y₁ y₂ hy₁ hy₂
  rcases mem_exm251Fin6Rel_iff.mp hy₁ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_exm251Fin6Rel_iff.mp hy₂ with
    ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
  first | rfl | cases h

/-- `exm251Fin6Rel` is left unique. -/
theorem exm251Fin6Rel_isLeftUnique : IsLeftUnique exm251Fin6Rel := by
  rw [isLeftUnique_iff]
  intro x₁ x₂ y hx₁ hx₂
  rcases mem_exm251Fin6Rel_iff.mp hx₁ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_exm251Fin6Rel_iff.mp hx₂ with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  first | rfl | cases h

/-- `exm251Fin6Rel` is left serial. -/
theorem exm251Fin6Rel_isLeftSerial : IsLeftSerial exm251Fin6Rel := by
  rw [isLeftSerial_iff]
  rintro ⟨y, hy⟩
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨5, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩]

/-- `exm251Fin6Rel` is right serial. -/
theorem exm251Fin6Rel_isSerial : exm251Fin6Rel.IsSerial := by
  rw [isSerial_iff]
  rintro ⟨x, hx⟩
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨1, by simp⟩, ⟨2, by simp⟩, ⟨0, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨3, by simp⟩]

/-- `exm251Fin6Rel` is asymmetric. -/
theorem exm251Fin6Rel_isAsymm : IsAsymm exm251Fin6Rel := by
  rw [isAsymm_iff]
  intro x y hxy
  rcases mem_exm251Fin6Rel_iff.mp hxy with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- `exm251Fin6Rel` violates the second semi-order property, since `0 → 1 → 2` is a
two-step chain while `3` is incomparable to each of `0, 1, 2`. -/
theorem not_isSemiOrd2_exm251Fin6Rel : ¬ IsSemiOrd2 exm251Fin6Rel := by
  rw [isSemiOrd2_iff]
  intro h
  have h3 := h (w := 3) (x := 0) (y := 1) (z := 2) (by simp) (by simp)
  simp at h3

/-- `exm251Fin6Rel` is right unique, left unique, left serial, right serial, and asymmetric,
yet violates the second semi-order property. -/
theorem exm251Fin6Rel_props :
    IsRightUnique exm251Fin6Rel ∧ IsLeftUnique exm251Fin6Rel ∧
      IsLeftSerial exm251Fin6Rel ∧ exm251Fin6Rel.IsSerial ∧
      IsAsymm exm251Fin6Rel ∧ ¬ IsSemiOrd2 exm251Fin6Rel :=
  ⟨exm251Fin6Rel_isRightUnique, exm251Fin6Rel_isLeftUnique, exm251Fin6Rel_isLeftSerial,
    exm251Fin6Rel_isSerial, exm251Fin6Rel_isAsymm, not_isSemiOrd2_exm251Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every asymmetric, left serial, and right serial
binary relation satisfies the second semi-order property. -/
theorem isSemiOrd2_of_isAsymm_of_isLeftSerial_of_isSerial_of_enatCard_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (ha : IsAsymm R) (hls : IsLeftSerial R) (hrs : R.IsSerial) :
    IsSemiOrd2 R := by
  rw [isSemiOrd2_iff]
  intro w x y z hxy hyz
  by_contra hnot
  rcases not_or.mp hnot with ⟨hwx, hnot⟩
  rcases not_or.mp hnot with ⟨hxw, hnot⟩
  rcases not_or.mp hnot with ⟨hwy, hnot⟩
  rcases not_or.mp hnot with ⟨hyw, hnot⟩
  rcases not_or.mp hnot with ⟨hwz, hzw⟩
  have asym := isAsymm_iff.mp ha
  obtain ⟨u, huw⟩ := isLeftSerial_iff.mp hls w
  obtain ⟨v, hwv⟩ := isSerial_iff.mp hrs w
  have hinj : Function.Injective (vec6 x y z w u v) :=
    injective_vec6
      (by rintro rfl; exact asym hxy hxy) (by rintro rfl; exact asym hxy hyz)
      (by rintro rfl; exact hwy hxy) (by rintro rfl; exact hxw huw) (by rintro rfl; exact hwx hwv)
      (by rintro rfl; exact asym hyz hyz) (by rintro rfl; exact hxw hxy)
      (by rintro rfl; exact hyw huw) (by rintro rfl; exact hwy hwv)
      (by rintro rfl; exact hyw hyz) (by rintro rfl; exact hzw huw) (by rintro rfl; exact hwz hwv)
      (by rintro rfl; exact asym huw huw) (by rintro rfl; exact asym hwv hwv)
      (by rintro rfl; exact asym huw hwv)
  exact not_enatCard_le_of_injective hinj hcard

/-- On any carrier `X` with `ENat.card X ≤ 5`, every right unique, asymmetric, left serial binary
relation satisfies the second semi-order property. -/
theorem isSemiOrd2_of_isRightUnique_of_isAsymm_of_isLeftSerial_of_enatCard_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hru : IsRightUnique R) (ha : IsAsymm R) (hls : IsLeftSerial R) :
    IsSemiOrd2 R := by
  have : Finite X := finite_of_enatCard_le_natCast hcard
  have hrs : R.IsSerial := by
    rw [isSerial_iff]
    let g : X → X := fun y ↦ (isLeftSerial_iff.mp hls y).choose
    have hg : ∀ y : X, (g y, y) ∈ R := fun y ↦ (isLeftSerial_iff.mp hls y).choose_spec
    have hginj : Function.Injective g := fun y₁ y₂ hgy ↦
      isRightUnique_iff.mp hru (hg y₁) (hgy ▸ hg y₂)
    intro x
    obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hginj x
    exact ⟨y, hg y⟩
  exact isSemiOrd2_of_isAsymm_of_isLeftSerial_of_isSerial_of_enatCard_le_five hcard ha hls hrs

end AsymmSerialSemiOrd2Threshold

section UniquenessGeneralizedTransThreshold

/-! ### Uniqueness, non-seriality, and generalized transitivity/anti-symmetry (Laws 252, 255, 257)
-/

private lemma exists_witnesses_of_isLeftUnique_of_negated {X : Type*} {R : SetRel X X}
    (hlu : IsLeftUnique R) (hnat : ¬ IsAntiTrans R) (hnas : ¬ IsAntisymm R)
    (hnqt : ¬ IsQuasiTrans R) :
    ∃ a b c d e f : X,
      (a, a) ∈ R ∧ (b, c) ∈ R ∧ (c, b) ∈ R ∧ b ≠ c ∧
        (d, e) ∈ R ∧ (e, d) ∉ R ∧ (e, f) ∈ R ∧ (f, e) ∉ R ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ a ≠ f ∧
        b ≠ e ∧ b ≠ f ∧ c ≠ e ∧ c ≠ f ∧
        d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  have lu := isLeftUnique_iff.mp hlu
  rw [isAntiTrans_iff] at hnat
  push Not at hnat
  obtain ⟨a, a₂, a₃, haa₂, ha₂a₃, haa₃⟩ := hnat
  have ha₂ : a₂ = a := lu ha₂a₃ haa₃
  have haa : (a, a) ∈ R := ha₂ ▸ haa₂
  rw [isAntisymm_iff] at hnas
  push Not at hnas
  obtain ⟨b, c, hbc_mem, hbc, hcb_mem⟩ := hnas
  rw [isQuasiTrans_iff] at hnqt
  push Not at hnqt
  obtain ⟨d, e, f, hde_mem, hned, hef_mem, hnfe, -⟩ := hnqt
  have hab : a ≠ b := by rintro rfl; exact hbc (lu haa hcb_mem)
  have hac : a ≠ c := by rintro rfl; exact hbc (lu hbc_mem haa)
  have hae : a ≠ e := by rintro rfl; exact hned (lu hde_mem haa ▸ haa)
  have haf : a ≠ f := by rintro rfl; exact hnfe (lu hef_mem haa ▸ haa)
  have hbe : b ≠ e := by rintro rfl; exact hned (lu hde_mem hcb_mem ▸ hbc_mem)
  have hbf : b ≠ f := by rintro rfl; exact hnfe (lu hef_mem hcb_mem ▸ hbc_mem)
  have hce : c ≠ e := by rintro rfl; exact hned (lu hde_mem hbc_mem ▸ hcb_mem)
  have hcf : c ≠ f := by rintro rfl; exact hnfe (lu hef_mem hbc_mem ▸ hcb_mem)
  have hde : d ≠ e := by rintro rfl; exact hned hde_mem
  have hdf : d ≠ f := by rintro rfl; exact hned hef_mem
  have hef : e ≠ f := by rintro rfl; exact hnfe hef_mem
  exact ⟨a, b, c, d, e, f, haa, hbc_mem, hcb_mem, hbc, hde_mem, hned, hef_mem, hnfe,
    hab, hac, hae, haf, hbe, hbf, hce, hcf, hde, hdf, hef⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every left unique and right unique binary relation
is anti-transitive, anti-symmetric, or quasi-transitive. -/
theorem isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_isRightUnique_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hlu : IsLeftUnique R) (hru : IsRightUnique R) :
    IsAntiTrans R ∨ IsAntisymm R ∨ IsQuasiTrans R := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnat, hnot⟩
  rcases not_or.mp hnot with ⟨hnas, hnqt⟩
  have ru := isRightUnique_iff.mp hru
  obtain ⟨a, b, c, d, e, f, haa, hbc_mem, hcb_mem, hbc, hde_mem, -, -, -,
    hab, hac, hae, haf, hbe, hbf, hce, hcf, hde, hdf, hef⟩ :=
    exists_witnesses_of_isLeftUnique_of_negated hlu hnat hnas hnqt
  have had : a ≠ d := by rintro rfl; exact hae (ru haa hde_mem)
  have hbd : b ≠ d := by rintro rfl; exact hce (ru hbc_mem hde_mem)
  have hcd : c ≠ d := by rintro rfl; exact hbe (ru hcb_mem hde_mem)
  have hinj : Function.Injective (vec6 a b c d e f) :=
    injective_vec6 hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  exact not_enatCard_le_of_injective hinj hcard

/-- On any carrier `X` with `ENat.card X ≤ 5`, every left unique binary relation that is not left
serial is anti-transitive, anti-symmetric, or quasi-transitive. -/
theorem isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_not_isLeftSerial_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hlu : IsLeftUnique R) (hnls : ¬ IsLeftSerial R) :
    IsAntiTrans R ∨ IsAntisymm R ∨ IsQuasiTrans R := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnat, hnot⟩
  rcases not_or.mp hnot with ⟨hnas, hnqt⟩
  rw [isLeftSerial_iff] at hnls
  push Not at hnls
  obtain ⟨g, hg⟩ := hnls
  obtain ⟨a, b, c, d, e, f, haa, hbc_mem, hcb_mem, hbc, hde_mem, -, hef_mem, -,
    hab, hac, hae, haf, hbe, hbf, hce, hcf, -, -, hef⟩ :=
    exists_witnesses_of_isLeftUnique_of_negated hlu hnat hnas hnqt
  have hinj : Function.Injective (vec6 a b c e f g) :=
    injective_vec6
      hab hac hae haf (by rintro rfl; exact hg a haa)
      hbc hbe hbf (by rintro rfl; exact hg c hcb_mem)
      hce hcf (by rintro rfl; exact hg b hbc_mem)
      hef (by rintro rfl; exact hg d hde_mem) (by rintro rfl; exact hg e hef_mem)
  exact not_enatCard_le_of_injective hinj hcard

/-- On any carrier `X` with `ENat.card X ≤ 5`, every right unique binary relation that is not right
serial is anti-transitive, anti-symmetric, or quasi-transitive. -/
theorem isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isRightUnique_not_isSerial_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (hru : IsRightUnique R) (hnrs : ¬ R.IsSerial) :
    IsAntiTrans R ∨ IsAntisymm R ∨ IsQuasiTrans R := by
  have hinv := isAntiTrans_or_isAntisymm_or_isQuasiTrans_of_isLeftUnique_not_isLeftSerial_le_five
    (R := R.inv) hcard (isLeftUnique_inv.mpr hru) (mt isLeftSerial_inv.mp hnrs)
  simpa only [isAntiTrans_inv, isAntisymm_inv, isQuasiTrans_inv] using hinv

/-- First `6`-element separating relation `R₁` on `Fin 6` (`a = 0..f = 5`):
`{(0, 0), (1, 2), (2, 1), (3, 4), (4, 5)}`. -/
def exm252Fin6Rel1 : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
    (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 5)}

/-- Definitional expansion of `exm252Fin6Rel1`. -/
lemma exm252Fin6Rel1_def :
    exm252Fin6Rel1 = {p : Fin 6 × Fin 6 |
      (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
        (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 5)} := rfl

/-- Pointwise membership characterization of `exm252Fin6Rel1`. -/
@[scoped simp, grind =] theorem mem_exm252Fin6Rel1_iff {x y : Fin 6} :
    (x, y) ∈ exm252Fin6Rel1 ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
        (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 5) := Iff.rfl

/-- `exm252Fin6Rel1` is left unique. -/
theorem exm252Fin6Rel1_isLeftUnique : IsLeftUnique exm252Fin6Rel1 := by
  rw [isLeftUnique_iff]
  intro x₁ x₂ y hx₁ hx₂
  rcases mem_exm252Fin6Rel1_iff.mp hx₁ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_exm252Fin6Rel1_iff.mp hx₂ with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  first | rfl | cases h

/-- `exm252Fin6Rel1` is right unique. -/
theorem exm252Fin6Rel1_isRightUnique : IsRightUnique exm252Fin6Rel1 := by
  rw [isRightUnique_iff]
  intro x y₁ y₂ hy₁ hy₂
  rcases mem_exm252Fin6Rel1_iff.mp hy₁ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_exm252Fin6Rel1_iff.mp hy₂ with
    ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
  first | rfl | cases h

/-- `exm252Fin6Rel1` is not left serial, since `3` has no incoming edge. -/
theorem not_isLeftSerial_exm252Fin6Rel1 : ¬ IsLeftSerial exm252Fin6Rel1 := by
  rw [isLeftSerial_iff]; rintro h; obtain ⟨x, hx⟩ := h 3; simp at hx

/-- `exm252Fin6Rel1` is not right serial, since `5` has no outgoing edge. -/
theorem not_isSerial_exm252Fin6Rel1 : ¬ exm252Fin6Rel1.IsSerial := by
  rw [isSerial_iff]; rintro h; obtain ⟨y, hy⟩ := h 5; simp at hy

/-- `exm252Fin6Rel1` is not anti-transitive, witnessed by `(0, 0)`. -/
theorem not_isAntiTrans_exm252Fin6Rel1 : ¬ IsAntiTrans exm252Fin6Rel1 :=
  fun h ↦ isAntiTrans_iff.mp h (x := 0) (y := 0) (z := 0) (by simp) (by simp) (by simp)

/-- `exm252Fin6Rel1` is not anti-symmetric, witnessed by `(1, 2)` and `(2, 1)`. -/
theorem not_isAntisymm_exm252Fin6Rel1 : ¬ IsAntisymm exm252Fin6Rel1 :=
  fun h ↦ isAntisymm_iff.mp h (x := 1) (y := 2) (by simp) (by decide) (by simp)

/-- `exm252Fin6Rel1` is not quasi-transitive, witnessed by `3 → 4 → 5` without `3 → 5`. -/
theorem not_isQuasiTrans_exm252Fin6Rel1 : ¬ IsQuasiTrans exm252Fin6Rel1 := by
  intro h
  have h35 := (isQuasiTrans_iff.mp h (x := 3) (y := 4) (z := 5) (by simp) (by simp) (by simp)
    (by simp)).1
  simp at h35

/-- `exm252Fin6Rel1` simultaneously witnesses all three `6`-element counterexample regimes:
left-and-right uniqueness, left uniqueness without left seriality, and right uniqueness without
right seriality, while failing anti-transitivity, anti-symmetry, and quasi-transitivity. -/
theorem exm252Fin6Rel1_props :
    IsLeftUnique exm252Fin6Rel1 ∧ IsRightUnique exm252Fin6Rel1 ∧
      ¬ IsLeftSerial exm252Fin6Rel1 ∧ ¬ exm252Fin6Rel1.IsSerial ∧
      ¬ IsAntiTrans exm252Fin6Rel1 ∧ ¬ IsAntisymm exm252Fin6Rel1 ∧
      ¬ IsQuasiTrans exm252Fin6Rel1 :=
  ⟨exm252Fin6Rel1_isLeftUnique, exm252Fin6Rel1_isRightUnique,
    not_isLeftSerial_exm252Fin6Rel1, not_isSerial_exm252Fin6Rel1,
    not_isAntiTrans_exm252Fin6Rel1, not_isAntisymm_exm252Fin6Rel1,
    not_isQuasiTrans_exm252Fin6Rel1⟩

/-- Second `6`-element separating relation `R₂` on `Fin 6` (`a = 0..f = 5`):
`{(0, 0), (1, 2), (2, 1), (2, 3), (3, 4)}`. -/
def exm255Fin6Rel2 : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
    (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4)}

/-- Definitional expansion of `exm255Fin6Rel2`. -/
lemma exm255Fin6Rel2_def :
    exm255Fin6Rel2 = {p : Fin 6 × Fin 6 |
      (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
        (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4)} := rfl

/-- Pointwise membership characterization of `exm255Fin6Rel2`. -/
@[scoped simp, grind =] theorem mem_exm255Fin6Rel2_iff {x y : Fin 6} :
    (x, y) ∈ exm255Fin6Rel2 ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
        (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 4) := Iff.rfl

/-- `exm255Fin6Rel2` is left unique. -/
theorem exm255Fin6Rel2_isLeftUnique : IsLeftUnique exm255Fin6Rel2 := by
  rw [isLeftUnique_iff]
  intro x₁ x₂ y hx₁ hx₂
  rcases mem_exm255Fin6Rel2_iff.mp hx₁ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_exm255Fin6Rel2_iff.mp hx₂ with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  first | rfl | cases h

/-- `exm255Fin6Rel2` is not right unique, witnessed by `(2, 1)` and `(2, 3)`. -/
theorem not_isRightUnique_exm255Fin6Rel2 : ¬ IsRightUnique exm255Fin6Rel2 :=
  fun h ↦ nomatch isRightUnique_iff.mp h (x := 2) (y₁ := 1) (y₂ := 3) (by simp) (by simp)

/-- `exm255Fin6Rel2` is not left serial, since `5` has no incoming edge. -/
theorem not_isLeftSerial_exm255Fin6Rel2 : ¬ IsLeftSerial exm255Fin6Rel2 := by
  rw [isLeftSerial_iff]; rintro h; obtain ⟨x, hx⟩ := h 5; simp at hx

/-- `exm255Fin6Rel2` is not anti-transitive, witnessed by `(0, 0)`. -/
theorem not_isAntiTrans_exm255Fin6Rel2 : ¬ IsAntiTrans exm255Fin6Rel2 :=
  fun h ↦ isAntiTrans_iff.mp h (x := 0) (y := 0) (z := 0) (by simp) (by simp) (by simp)

/-- `exm255Fin6Rel2` is not anti-symmetric, witnessed by `(1, 2)` and `(2, 1)`. -/
theorem not_isAntisymm_exm255Fin6Rel2 : ¬ IsAntisymm exm255Fin6Rel2 :=
  fun h ↦ isAntisymm_iff.mp h (x := 1) (y := 2) (by simp) (by decide) (by simp)

/-- `exm255Fin6Rel2` is not quasi-transitive, witnessed by `2 → 3 → 4` without `2 → 4`. -/
theorem not_isQuasiTrans_exm255Fin6Rel2 : ¬ IsQuasiTrans exm255Fin6Rel2 := by
  intro h
  have h24 := (isQuasiTrans_iff.mp h (x := 2) (y := 3) (z := 4) (by simp) (by simp) (by simp)
    (by simp)).1
  simp at h24

/-- `exm255Fin6Rel2` is left unique and not left serial (and not right unique), while
failing anti-transitivity, anti-symmetry, and quasi-transitivity. -/
theorem exm255Fin6Rel2_props :
    IsLeftUnique exm255Fin6Rel2 ∧ ¬ IsRightUnique exm255Fin6Rel2 ∧
      ¬ IsLeftSerial exm255Fin6Rel2 ∧ ¬ IsAntiTrans exm255Fin6Rel2 ∧
      ¬ IsAntisymm exm255Fin6Rel2 ∧ ¬ IsQuasiTrans exm255Fin6Rel2 :=
  ⟨exm255Fin6Rel2_isLeftUnique, not_isRightUnique_exm255Fin6Rel2,
    not_isLeftSerial_exm255Fin6Rel2, not_isAntiTrans_exm255Fin6Rel2,
    not_isAntisymm_exm255Fin6Rel2, not_isQuasiTrans_exm255Fin6Rel2⟩

/-- Third `6`-element separating relation `R₃` on `Fin 6` (`a = 0..f = 5`):
`{(0, 0), (1, 2), (2, 1), (3, 2), (4, 3)}`. -/
def exm257Fin6Rel3 : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
    (p.1 = 3 ∧ p.2 = 2) ∨ (p.1 = 4 ∧ p.2 = 3)}

/-- Definitional expansion of `exm257Fin6Rel3`. -/
lemma exm257Fin6Rel3_def :
    exm257Fin6Rel3 = {p : Fin 6 × Fin 6 |
      (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
        (p.1 = 3 ∧ p.2 = 2) ∨ (p.1 = 4 ∧ p.2 = 3)} := rfl

/-- Pointwise membership characterization of `exm257Fin6Rel3`. -/
@[scoped simp, grind =] theorem mem_exm257Fin6Rel3_iff {x y : Fin 6} :
    (x, y) ∈ exm257Fin6Rel3 ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
        (x = 3 ∧ y = 2) ∨ (x = 4 ∧ y = 3) := Iff.rfl

/-- `exm257Fin6Rel3` is the relational converse of `exm255Fin6Rel2`. -/
theorem exm257Fin6Rel3_eq_inv : exm257Fin6Rel3 = exm255Fin6Rel2.inv := by
  ext ⟨x, y⟩
  change (x, y) ∈ exm257Fin6Rel3 ↔ (y, x) ∈ exm255Fin6Rel2
  simp only [mem_exm257Fin6Rel3_iff, mem_exm255Fin6Rel2_iff, and_comm]
  tauto

/-- `exm257Fin6Rel3` is right unique. -/
theorem exm257Fin6Rel3_isRightUnique : IsRightUnique exm257Fin6Rel3 :=
  exm257Fin6Rel3_eq_inv ▸ isRightUnique_inv.mpr exm255Fin6Rel2_isLeftUnique

/-- `exm257Fin6Rel3` is not left unique, witnessed by `(1, 2)` and `(3, 2)`. -/
theorem not_isLeftUnique_exm257Fin6Rel3 : ¬ IsLeftUnique exm257Fin6Rel3 :=
  exm257Fin6Rel3_eq_inv ▸ mt isLeftUnique_inv.mp not_isRightUnique_exm255Fin6Rel2

/-- `exm257Fin6Rel3` is not right serial, since `5` has no outgoing edge. -/
theorem not_isSerial_exm257Fin6Rel3 : ¬ exm257Fin6Rel3.IsSerial :=
  exm257Fin6Rel3_eq_inv ▸ mt isSerial_inv.mp not_isLeftSerial_exm255Fin6Rel2

/-- `exm257Fin6Rel3` is not anti-transitive. -/
theorem not_isAntiTrans_exm257Fin6Rel3 : ¬ IsAntiTrans exm257Fin6Rel3 :=
  exm257Fin6Rel3_eq_inv ▸ mt isAntiTrans_inv.mp not_isAntiTrans_exm255Fin6Rel2

/-- `exm257Fin6Rel3` is not anti-symmetric. -/
theorem not_isAntisymm_exm257Fin6Rel3 : ¬ IsAntisymm exm257Fin6Rel3 :=
  exm257Fin6Rel3_eq_inv ▸ mt isAntisymm_inv.mp not_isAntisymm_exm255Fin6Rel2

/-- `exm257Fin6Rel3` is not quasi-transitive. -/
theorem not_isQuasiTrans_exm257Fin6Rel3 : ¬ IsQuasiTrans exm257Fin6Rel3 :=
  exm257Fin6Rel3_eq_inv ▸ mt isQuasiTrans_inv.mp not_isQuasiTrans_exm255Fin6Rel2

/-- `exm257Fin6Rel3` is right unique and not right serial (and not left unique), while
failing anti-transitivity, anti-symmetry, and quasi-transitivity. -/
theorem exm257Fin6Rel3_props :
    IsRightUnique exm257Fin6Rel3 ∧ ¬ IsLeftUnique exm257Fin6Rel3 ∧
      ¬ exm257Fin6Rel3.IsSerial ∧ ¬ IsAntiTrans exm257Fin6Rel3 ∧
      ¬ IsAntisymm exm257Fin6Rel3 ∧ ¬ IsQuasiTrans exm257Fin6Rel3 :=
  ⟨exm257Fin6Rel3_isRightUnique, not_isLeftUnique_exm257Fin6Rel3,
    not_isSerial_exm257Fin6Rel3, not_isAntiTrans_exm257Fin6Rel3,
    not_isAntisymm_exm257Fin6Rel3, not_isQuasiTrans_exm257Fin6Rel3⟩

end UniquenessGeneralizedTransThreshold

section TransSerialSemiOrd2Threshold

/-! ### Transitive left-and-right serial relations with the second semi-order property (Law 258) -/

/-- Explicit `6`-element binary relation on `Fin 6` (`a = 0..f = 5`) consisting of `(2, 1)`,
`(3, 0)`, all outgoing edges `(4, y)` from `4`, and all incoming edges `(x, 5)` into `5`. -/
def exm258Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {p | (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ p.2 = 0) ∨ p.1 = 4 ∨ p.2 = 5}

/-- Definitional expansion of `exm258Fin6Rel`. -/
lemma exm258Fin6Rel_def :
    exm258Fin6Rel =
      {p : Fin 6 × Fin 6 | (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ p.2 = 0) ∨ p.1 = 4 ∨ p.2 = 5} :=
  rfl

/-- Pointwise membership characterization of `exm258Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_exm258Fin6Rel_iff {x y : Fin 6} :
    (x, y) ∈ exm258Fin6Rel ↔ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 0) ∨ x = 4 ∨ y = 5 := Iff.rfl

private lemma chain2_exm258Fin6Rel {x y z : Fin 6}
    (hxy : (x, y) ∈ exm258Fin6Rel) (hyz : (y, z) ∈ exm258Fin6Rel) :
    x = 4 ∨ y = 4 ∨ z = 5 := by
  rcases mem_exm258Fin6Rel_iff.mp hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
  · rcases mem_exm258Fin6Rel_iff.mp hxy with ⟨-, h⟩ | ⟨-, h⟩ | rfl | h <;>
      first | exact .inl rfl | cases h
  · rcases mem_exm258Fin6Rel_iff.mp hxy with ⟨-, h⟩ | ⟨-, h⟩ | rfl | h <;>
      first | exact .inl rfl | cases h
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- `exm258Fin6Rel` is transitive. -/
theorem exm258Fin6Rel_isTrans : exm258Fin6Rel.IsTrans := by
  rw [isTrans_iff]
  intro x y z hxy hyz
  rcases chain2_exm258Fin6Rel hxy hyz with rfl | rfl | rfl
  · exact mem_exm258Fin6Rel_iff.mpr (.inr (.inr (.inl rfl)))
  · rcases mem_exm258Fin6Rel_iff.mp hxy with ⟨-, h⟩ | ⟨-, h⟩ | rfl | h <;>
      first | exact mem_exm258Fin6Rel_iff.mpr (.inr (.inr (.inl rfl))) | cases h
  · exact mem_exm258Fin6Rel_iff.mpr (.inr (.inr (.inr rfl)))

/-- `exm258Fin6Rel` is left serial, since `(4, y) ∈ exm258Fin6Rel` for every `y`. -/
theorem exm258Fin6Rel_isLeftSerial : IsLeftSerial exm258Fin6Rel :=
  isLeftSerial_iff.mpr fun y ↦ ⟨4, by simp⟩

/-- `exm258Fin6Rel` is right serial, since `(x, 5) ∈ exm258Fin6Rel` for every `x`. -/
theorem exm258Fin6Rel_isSerial : exm258Fin6Rel.IsSerial :=
  isSerial_iff.mpr fun x ↦ ⟨5, by simp⟩

/-- `exm258Fin6Rel` satisfies the second semi-order property. -/
theorem exm258Fin6Rel_isSemiOrd2 : IsSemiOrd2 exm258Fin6Rel := by
  rw [isSemiOrd2_iff]
  intro w x y z hxy hyz
  rcases chain2_exm258Fin6Rel hxy hyz with rfl | rfl | rfl
  · exact .inr (.inl (by simp))
  · exact .inr (.inr (.inr (.inl (by simp))))
  · exact .inr (.inr (.inr (.inr (.inl (by simp)))))

/-- `exm258Fin6Rel` violates the first semi-order property, witnessed by `(3, 0)` and
`(2, 1)` with `0, 2` incomparable and `(3, 1) ∉ exm258Fin6Rel`. -/
theorem not_isSemiOrd1_exm258Fin6Rel : ¬ IsSemiOrd1 exm258Fin6Rel := by
  rw [isSemiOrd1_iff]
  intro h
  have h31 := h (w := 3) (x := 0) (y := 2) (z := 1) (by simp) (by simp) (by simp) (by simp)
  simp at h31

/-- `exm258Fin6Rel` is transitive, left serial, right serial, and satisfies the second
semi-order property, yet violates the first semi-order property. -/
theorem exm258Fin6Rel_props :
    exm258Fin6Rel.IsTrans ∧ IsLeftSerial exm258Fin6Rel ∧
      exm258Fin6Rel.IsSerial ∧ IsSemiOrd2 exm258Fin6Rel ∧
      ¬ IsSemiOrd1 exm258Fin6Rel :=
  ⟨exm258Fin6Rel_isTrans, exm258Fin6Rel_isLeftSerial, exm258Fin6Rel_isSerial,
    exm258Fin6Rel_isSemiOrd2, not_isSemiOrd1_exm258Fin6Rel⟩

/-- On any carrier `X` with `ENat.card X ≤ 5`, every transitive, left serial, and right serial
binary relation satisfying the second semi-order property also satisfies the first semi-order
property. -/
theorem isSemiOrd1_of_isTrans_of_isSemiOrd2_of_isLeftSerial_of_isSerial_of_card_le_five
    {X : Type*} {R : SetRel X X} (hcard : ENat.card X ≤ 5)
    (htr : R.IsTrans) (hs2 : IsSemiOrd2 R) (hls : IsLeftSerial R) (hrs : R.IsSerial) :
    IsSemiOrd1 R := by
  rw [isSemiOrd1_iff]
  intro a c b d hac hcb hbc hbd
  by_contra hnad
  have tr := isTrans_iff.mp htr
  have s2 := isSemiOrd2_iff.mp hs2
  have hnab : (a, b) ∉ R := fun hab ↦ hnad (tr hab hbd)
  have hnba : (b, a) ∉ R := fun hba ↦ hbc (tr hba hac)
  have hncd : (c, d) ∉ R := fun hcd ↦ hnad (tr hac hcd)
  have hndc : (d, c) ∉ R := fun hdc ↦ hbc (tr hbd hdc)
  have hnda : (d, a) ∉ R := fun hda ↦ hbc (tr hbd (tr hda hac))
  have hnca : (c, a) ∉ R := by
    intro hca
    rcases s2 (w := b) hac hca with h | h | h | h | h | h <;> exact absurd h ‹_›
  have no_loop_of_incomp : ∀ {u v : X}, (u, v) ∉ R → (v, u) ∉ R → (u, u) ∉ R := by
    intro u v huv hvu huu
    rcases s2 (w := v) huu huu with h | h | h | h | h | h <;> exact absurd h ‹_›
  have hnaa : (a, a) ∉ R := no_loop_of_incomp hnab hnba
  have hnbb : (b, b) ∉ R := no_loop_of_incomp hnba hnab
  have hncc : (c, c) ∉ R := no_loop_of_incomp hcb hbc
  obtain ⟨u, hua⟩ := isLeftSerial_iff.mp hls a
  obtain ⟨v, hcv⟩ := isSerial_iff.mp hrs c
  have hinj : Function.Injective (vec6 a b c d u v) :=
    injective_vec6
      (by rintro rfl; exact hbc hac) (by rintro rfl; exact hnaa hac)
      (by rintro rfl; exact hndc hac) (by rintro rfl; exact hnaa hua)
      (by rintro rfl; exact hnca hcv) (by rintro rfl; exact hncd hbd)
      (by rintro rfl; exact hnbb hbd) (by rintro rfl; exact hnba hua)
      (by rintro rfl; exact hcb hcv) (by rintro rfl; exact hnad hac)
      (by rintro rfl; exact hnca hua) (by rintro rfl; exact hncc hcv)
      (by rintro rfl; exact hnda hua) (by rintro rfl; exact hncd hcv)
      (by rintro rfl; exact hnca (tr hcv hua))
  exact not_enatCard_le_of_injective hinj hcard

end TransSerialSemiOrd2Threshold

end Papers.arxiv_1806_05036
