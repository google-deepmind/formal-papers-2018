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
# Laws on Density, Connexity, Seriality, and Uniqueness

This module formalizes Subsections 4.10–4.13 of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`),
working on Mathlib's homogeneous binary relation carrier `SetRel X X`:

- **Density** (Subsection 4.10): nine sufficient conditions for `IsDense` (including the
  three-element cardinality threshold for symmetric semi-connex relations), finite witnesses for
  threshold sharpness (`den1Fin2Rel`) and non-necessity (`den1Fin3Rel`), and
  incompatibility of nonempty dense relations with `IsAntiTrans`.
- **Connex and semi-connex relations** (Subsection 4.11): characterizations of `IsConnex`
  via `IsSemiConnex` paired with reflexivity or (on nontrivial carriers) quasi-reflexivity,
  four-element cardinality obstructions to anti-transitivity and left/right uniqueness, codomain
  and domain complement bounds of size at most `1`, and sufficient conditions forcing a connex
  relation to equal `Set.univ`.
- **Seriality** (Subsection 4.12): seriality consequences of reflexivity and connexity, sufficient
  conditions promoting seriality to reflexivity, seriality of semi-connex Euclidean or symmetric
  relations on nontrivial carriers, and impossibility of serial strict partial orders on nonempty
  finite carriers.
- **Uniqueness** (Subsection 4.13): anti-symmetry of left- or right-unique transitive relations,
  equivalence between surjective partial functions and total injective relations on finite carriers
  (contrasted with truncating division by `2` on `ℕ`, `natHalfRel`), and parity obstructions
  for symmetric left-unique left-serial irreflexive or anti-transitive relations on finite carriers
  of odd cardinality (contrasted with the six-element matching `uniq3Fin6Rel`).

## Main declarations

- Density laws and witnesses: `isDense_of_isRefl`, `isDense_of_isCorefl`,
  `isDense_of_isLeftQuasiRefl`, `isDense_of_isRightQuasiRefl`,
  `isDense_of_isLeftEuclidean`, `isDense_of_isEuclidean`,
  `isDense_of_isSymm_of_isSemiOrd1`, `isDense_of_isConnex`,
  `isDense_of_isSymm_of_isSemiConnex`, `den1Fin2Rel`, `den1Fin2Rel_def`,
  `mem_den1Fin2Rel_iff`, `den1Fin2Rel_isSymm_and_isSemiConnex_and_not_isDense`,
  `den1Fin3Rel`, `den1Fin3Rel_def`, `mem_den1Fin3Rel_iff`,
  `den1Fin3Rel_isDense_and_not_sufficient_conditions`,
  `not_isAntiTrans_of_nonempty_of_isDense`.
- Connex and semi-connex laws: `isConnex_iff_isSemiConnex_and_isRefl`,
  `isConnex_iff_isSemiConnex_and_isQuasiRefl`,
  `unit_empty_isSemiConnex_and_isQuasiRefl_and_not_isConnex`,
  `not_isAntiTrans_of_isSemiConnex`, `not_isLeftUnique_of_isSemiConnex`,
  `not_isRightUnique_of_isSemiConnex`,
  `not_isAntiTrans_of_isConnex_of_four_le_card`,
  `not_isLeftUnique_of_isConnex_of_four_le_card`,
  `not_isRightUnique_of_isConnex_of_four_le_card`,
  `subsingleton_compl_cod_of_isSemiConnex`,
  `encard_compl_cod_le_one_of_isSemiConnex`,
  `subsingleton_compl_dom_of_isSemiConnex`,
  `encard_compl_dom_le_one_of_isSemiConnex`,
  `eq_univ_of_isConnex_of_isSymm`, `eq_univ_of_isConnex_of_isLeftEuclidean`,
  `eq_univ_of_isConnex_of_isEuclidean`.
- Seriality laws: `isLeftSerial_of_isRefl`, `isSerial_and_isLeftSerial_of_isRefl`,
  `isSerial_of_isConnex`, `isLeftSerial_of_isConnex`,
  `isRefl_of_isSerial_of_isCorefl`, `isRefl_of_isSerial_of_isLeftQuasiRefl`,
  `isRefl_of_isSerial_of_isLeftEuclidean`, `isRefl_of_isLeftSerial_of_isCorefl`,
  `isRefl_of_isLeftSerial_of_isRightQuasiRefl`,
  `isRefl_of_isLeftSerial_of_isEuclidean`,
  `isSerial_of_isSemiConnex_of_isEuclidean`, `isSerial_of_isSemiConnex_of_isSymm`,
  `isLeftSerial_of_isSemiConnex_of_isLeftEuclidean`,
  `isLeftSerial_of_isSemiConnex_of_isSymm`,
  `unit_empty_isSymm_isSemiConnex_isEucl_not_serial`,
  `not_isSerial_of_isIrrefl_of_isTrans`, `not_isLeftSerial_of_isIrrefl_of_isTrans`.
- Uniqueness laws and witnesses: `isAntisymm_of_isLeftUnique_of_isTrans`,
  `isAntisymm_of_isRightUnique_of_isTrans`,
  `isRightUnique_and_isLeftSerial_iff_isLeftUnique_and_isSerial`,
  `natHalfRel`, `natHalfRel_def`, `mem_natHalfRel_iff`,
  `natHalfRel_counterexample`, `natHalfRel_inv_counterexample`,
  `not_isIrrefl_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card`,
  `not_isAntiTrans_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card`,
  `uniq3Fin6Rel`, `uniq3Fin6Rel_def`, `mem_uniq3Fin6Rel_iff`,
  `uniq3Fin6Rel_isLeftUnique_isSymm_isLeftSerial_isIrrefl_isAntiTrans`.

## Source correspondence

- Subsection 4.10 (`\label{Density}`):
  - `\label{den 1}`:
    - `\label{den 1 1}` (law 085): `isDense_of_isRefl`.
    - `\label{den 1 2}` (law 081): `isDense_of_isCorefl`.
    - `\label{den 1 3}` (law 086): `isDense_of_isLeftQuasiRefl`.
    - `\label{den 1 4}` (law 086): `isDense_of_isRightQuasiRefl`.
    - `\label{den 1 5}` (law 082): `isDense_of_isLeftEuclidean`.
    - `\label{den 1 6}` (law 083): `isDense_of_isEuclidean`.
    - `\label{den 1 7}` (law 187): `isDense_of_isSymm_of_isSemiOrd1`.
    - `\label{den 1 8}` (law 084): `isDense_of_isConnex`.
    - `\label{den 1 9}` (law 188): `isDense_of_isSymm_of_isSemiConnex`,
      `den1Fin2Rel`, `den1Fin2Rel_def`, `mem_den1Fin2Rel_iff`,
      `den1Fin2Rel_isSymm_and_isSemiConnex_and_not_isDense`.
    - Non-necessity witness: `den1Fin3Rel`, `den1Fin3Rel_def`,
      `mem_den1Fin3Rel_iff`, `den1Fin3Rel_isDense_and_not_sufficient_conditions`.
  - `\label{den 3}` (law 185): `not_isAntiTrans_of_nonempty_of_isDense`.
- Subsection 4.11 (`\label{Connex and semi-connex relations}`):
  - `\label{conn 1}` (laws 045, 050, 062, 159, 160):
    `isConnex_iff_isSemiConnex_and_isRefl`,
    `isConnex_iff_isSemiConnex_and_isQuasiRefl`,
    `unit_empty_isSemiConnex_and_isQuasiRefl_and_not_isConnex`.
  - `\label{conn 2}` (laws 026, 027, 028, 059, 060, 061):
    `not_isAntiTrans_of_isSemiConnex`, `not_isLeftUnique_of_isSemiConnex`,
    `not_isRightUnique_of_isSemiConnex`,
    `not_isAntiTrans_of_isConnex_of_four_le_card`,
    `not_isLeftUnique_of_isConnex_of_four_le_card`,
    `not_isRightUnique_of_isConnex_of_four_le_card`.
  - `\label{conn 3}`: `subsingleton_compl_cod_of_isSemiConnex`,
    `encard_compl_cod_le_one_of_isSemiConnex`,
    `subsingleton_compl_dom_of_isSemiConnex`,
    `encard_compl_dom_le_one_of_isSemiConnex`.
  - `\label{conn 4}`:
    - `\label{conn 4 1}` (law 113): `eq_univ_of_isConnex_of_isSymm`.
    - `\label{conn 4 2}` (law 111): `eq_univ_of_isConnex_of_isLeftEuclidean`.
    - `\label{conn 4 3}` (law 112): `eq_univ_of_isConnex_of_isEuclidean`.
- Subsection 4.12 (`\label{Seriality}`):
  - `\label{ser 1}` (laws 089, 090, 093, 094): `SetRel.isSerial_of_isRefl` (from
    `PaperLib.Logic.Modal.Correspondence`), `isLeftSerial_of_isRefl`,
    `isSerial_and_isLeftSerial_of_isRefl`, `isSerial_of_isConnex`,
    `isLeftSerial_of_isConnex`.
  - `\label{ser 3}` (laws 195, 196, 197, 207, 208, 209):
    `isRefl_of_isSerial_of_isCorefl`, `isRefl_of_isSerial_of_isLeftQuasiRefl`,
    `isRefl_of_isSerial_of_isLeftEuclidean`, `isRefl_of_isLeftSerial_of_isCorefl`,
    `isRefl_of_isLeftSerial_of_isRightQuasiRefl`,
    `isRefl_of_isLeftSerial_of_isEuclidean`.
  - `\label{ser 4}` (laws 198, 199, 210, 211):
    `isSerial_of_isSemiConnex_of_isEuclidean`, `isSerial_of_isSemiConnex_of_isSymm`,
    `isLeftSerial_of_isSemiConnex_of_isLeftEuclidean`,
    `isLeftSerial_of_isSemiConnex_of_isSymm`,
    `unit_empty_isSymm_isSemiConnex_isEucl_not_serial`.
  - `\label{ser 5}`: `not_isSerial_of_isIrrefl_of_isTrans`,
    `not_isLeftSerial_of_isIrrefl_of_isTrans`.
- Subsection 4.13 (`\label{Uniqueness}`):
  - `\label{uniq 1}` (laws 151, 152): `isAntisymm_of_isLeftUnique_of_isTrans`,
    `isAntisymm_of_isRightUnique_of_isTrans`.
  - `\label{uniq 2}` (laws 190, 202, 213, 214, `\label{Counter-example in Lem.uniq 2}`):
    `isRightUnique_and_isLeftSerial_iff_isLeftUnique_and_isSerial`,
    `natHalfRel`, `natHalfRel_def`, `mem_natHalfRel_iff`,
    `natHalfRel_counterexample`, `natHalfRel_inv_counterexample`.
  - `\label{uniq 3}` (law 235):
    `not_isIrrefl_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card`,
    `not_isAntiTrans_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card`,
    `uniq3Fin6Rel`, `uniq3Fin6Rel_def`, `mem_uniq3Fin6Rel_iff`,
    `uniq3Fin6Rel_isLeftUnique_isSymm_isLeftSerial_isIrrefl_isAntiTrans`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

/-! ### Subsection 4.10: Density -/

section Density

variable {X : Type*}

/-- Every reflexive homogeneous binary relation is dense. -/
theorem isDense_of_isRefl {R : SetRel X X} (h : R.IsRefl) : IsDense R :=
  isDense_iff_exists.mpr fun x _ hxz ↦ ⟨x, isRefl_iff.mp h x, hxz⟩

/-- Every co-reflexive homogeneous binary relation is dense. -/
theorem isDense_of_isCorefl {R : SetRel X X} (h : IsCorefl R) : IsDense R :=
  isDense_iff_exists.mpr fun x _ hxz ↦ by
    obtain rfl := isCorefl_iff.mp h hxz
    exact ⟨x, hxz, hxz⟩

/-- Every left quasi-reflexive homogeneous binary relation is dense. -/
theorem isDense_of_isLeftQuasiRefl {R : SetRel X X} (h : IsLeftQuasiRefl R) : IsDense R :=
  isDense_iff_exists.mpr fun x _ hxz ↦ ⟨x, isLeftQuasiRefl_iff.mp h hxz, hxz⟩

/-- Every right quasi-reflexive homogeneous binary relation is dense. -/
theorem isDense_of_isRightQuasiRefl {R : SetRel X X} (h : IsRightQuasiRefl R) : IsDense R :=
  isDense_iff_exists.mpr fun _ z hxz ↦ ⟨z, hxz, isRightQuasiRefl_iff.mp h hxz⟩

/-- Every left Euclidean homogeneous binary relation is dense. -/
theorem isDense_of_isLeftEuclidean {R : SetRel X X} (h : IsLeftEuclidean R) : IsDense R :=
  isDense_of_isLeftQuasiRefl
    (isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp h hxy hxy)

/-- Every right Euclidean homogeneous binary relation is dense. -/
theorem isDense_of_isEuclidean {R : SetRel X X} (h : R.IsEuclidean) : IsDense R :=
  isDense_of_isRightQuasiRefl
    (isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp h hxy hxy)

/-- Every symmetric homogeneous binary relation satisfying the first semi-order property is dense.
-/
theorem isDense_of_isSymm_of_isSemiOrd1 {R : SetRel X X} (hsymm : R.IsSymm)
    (hso : IsSemiOrd1 R) : IsDense R := by
  classical
  refine isDense_iff_exists.mpr fun x z hxz ↦ ?_
  by_cases hzz : (z, z) ∈ R
  · exact ⟨z, hxz, hzz⟩
  · exact ⟨x, isSemiOrd1_iff.mp hso hxz hzz hzz (isSymm_iff.mp hsymm hxz), hxz⟩

/-- Every connex homogeneous binary relation is dense. -/
theorem isDense_of_isConnex {R : SetRel X X} (h : IsConnex R) : IsDense R :=
  isDense_of_isRefl (isRefl_iff.mpr fun x ↦ (isConnex_iff.mp h x x).elim id id)

/-- On a carrier `X` with `(3 : ℕ∞) ≤ ENat.card X`, every symmetric semi-connex relation is dense.
-/
theorem isDense_of_isSymm_of_isSemiConnex {R : SetRel X X} (hcard : (3 : ℕ∞) ≤ ENat.card X)
    (hsymm : R.IsSymm) (hsc : IsSemiConnex R) : IsDense R := by
  classical
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  refine isDense_iff_exists.mpr fun x z _ ↦ ?_
  have ⟨y, hyx, hyz⟩ : ∃ y : X, y ≠ x ∧ y ≠ z := by
    by_cases h0 : f 0 ≠ x ∧ f 0 ≠ z
    · exact ⟨f 0, h0.1, h0.2⟩
    · by_cases h1 : f 1 ≠ x ∧ f 1 ≠ z
      · exact ⟨f 1, h1.1, h1.2⟩
      · rw [not_and_or, not_not, not_not] at h0 h1
        refine ⟨f 2, ?_, ?_⟩
        · rcases h0 with h0x | h0z
          · exact h0x ▸ h02.symm
          · rcases h1 with h1x | h1z
            · exact h1x ▸ h12.symm
            · exact absurd (h0z.trans h1z.symm) h01
        · rcases h0 with h0x | h0z
          · rcases h1 with h1x | h1z
            · exact absurd (h0x.trans h1x.symm) h01
            · exact h1z ▸ h12.symm
          · exact h0z ▸ h02.symm
  have hxy : (x, y) ∈ R := by
    rcases isSemiConnex_iff.mp hsc x y with h | h | rfl
    · exact h
    · exact isSymm_iff.mp hsymm h
    · exact absurd rfl hyx
  have hyz' : (y, z) ∈ R := by
    rcases isSemiConnex_iff.mp hsc y z with h | h | rfl
    · exact h
    · exact isSymm_iff.mp hsymm h
    · exact absurd rfl hyz
  exact ⟨y, hxy, hyz'⟩

/-- Two-element off-diagonal relation `{(0, 1), (1, 0)}` on `Fin 2`, witnessing sharpness of the
cardinality bound `(3 : ℕ∞) ≤ ENat.card X` in `isDense_of_isSymm_of_isSemiConnex`. -/
def den1Fin2Rel : SetRel (Fin 2) (Fin 2) := {(0, 1), (1, 0)}

/-- Definitional expansion of `den1Fin2Rel`. -/
lemma den1Fin2Rel_def : den1Fin2Rel = ({(0, 1), (1, 0)} : SetRel (Fin 2) (Fin 2)) := rfl

/-- Membership characterization for `den1Fin2Rel`. -/
@[scoped simp, grind =] theorem mem_den1Fin2Rel_iff {p : Fin 2 × Fin 2} :
    p ∈ den1Fin2Rel ↔ p = (0, 1) ∨ p = (1, 0) := by
  simp [den1Fin2Rel_def]

/-- On `Fin 2`, `den1Fin2Rel` is symmetric and semi-connex, yet not dense. -/
theorem den1Fin2Rel_isSymm_and_isSemiConnex_and_not_isDense :
    den1Fin2Rel.IsSymm ∧ IsSemiConnex den1Fin2Rel ∧ ¬ IsDense den1Fin2Rel := by
  refine ⟨isSymm_iff.mpr fun x y hxy ↦ ?_, isSemiConnex_iff.mpr fun x y ↦ ?_, fun hd ↦ ?_⟩
  · simp only [mem_den1Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one] at hxy ⊢
    omega
  · simp only [mem_den1Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    have := x.isLt; have := y.isLt
    omega
  · obtain ⟨y, hy0, hy1⟩ := isDense_iff_exists.mp hd (x := 0) (z := 1) (by simp)
    simp only [mem_den1Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
      Fin.val_one] at hy0 hy1
    omega

/-- Three-element relation `{(0, 0), (0, 1), (1, 2), (2, 2)}` on `Fin 3`, witnessing that none of
the sufficient conditions for density is necessary. -/
def den1Fin3Rel : SetRel (Fin 3) (Fin 3) := {(0, 0), (0, 1), (1, 2), (2, 2)}

/-- Definitional expansion of `den1Fin3Rel`. -/
lemma den1Fin3Rel_def :
    den1Fin3Rel = ({(0, 0), (0, 1), (1, 2), (2, 2)} : SetRel (Fin 3) (Fin 3)) := rfl

/-- Membership characterization for `den1Fin3Rel`. -/
@[scoped simp, grind =] theorem mem_den1Fin3Rel_iff {p : Fin 3 × Fin 3} :
    p ∈ den1Fin3Rel ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 2) := by
  simp [den1Fin3Rel_def]

/-- On `Fin 3`, `den1Fin3Rel` is dense while satisfying none of reflexivity,
co-reflexivity, left or right quasi-reflexivity, left or right Euclideanness, symmetry, the first
semi-order property, semi-connexity, or connexity. -/
theorem den1Fin3Rel_isDense_and_not_sufficient_conditions :
    IsDense den1Fin3Rel ∧
      ¬ den1Fin3Rel.IsRefl ∧
      ¬ IsCorefl den1Fin3Rel ∧
      ¬ IsLeftQuasiRefl den1Fin3Rel ∧
      ¬ IsRightQuasiRefl den1Fin3Rel ∧
      ¬ IsLeftEuclidean den1Fin3Rel ∧
      ¬ den1Fin3Rel.IsEuclidean ∧
      ¬ den1Fin3Rel.IsSymm ∧
      ¬ IsSemiOrd1 den1Fin3Rel ∧
      ¬ IsSemiConnex den1Fin3Rel ∧
      ¬ IsConnex den1Fin3Rel := by
  refine ⟨isDense_iff_exists.mpr ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z hxz
    simp only [mem_den1Fin3Rel_iff, Prod.mk.injEq] at hxz
    rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
  · intro h; have h1 := isRefl_iff.mp h 1; simp at h1
  · intro h; have h01 := isCorefl_iff.mp h (x := 0) (y := 1) (by simp); exact absurd h01 (by decide)
  · intro h; have h12 := isLeftQuasiRefl_iff.mp h (x := 1) (y := 2) (by simp); simp at h12
  · intro h; have h01 := isRightQuasiRefl_iff.mp h (x := 0) (y := 1) (by simp); simp at h01
  · intro h
    have h11 := isLeftEuclidean_iff.mp h (x := 2) (y := 1) (z := 1) (by simp) (by simp)
    simp at h11
  · intro h
    have h11 := isEuclidean_iff.mp h (w := 0) (v := 1) (u := 1) (by simp) (by simp)
    simp at h11
  · intro h; have h10 := isSymm_iff.mp h (x := 0) (y := 1) (by simp); simp at h10
  · intro h
    have h02 := isSemiOrd1_iff.mp h (w := 0) (x := 1) (y := 1) (z := 2)
      (by simp) (by simp) (by simp) (by simp)
    simp at h02
  · intro h; have h02 := isSemiConnex_iff.mp h 0 2; simp at h02
  · intro h; have h11 := isConnex_iff.mp h 1 1; simp at h11

/-- No nonempty dense homogeneous binary relation is anti-transitive. -/
theorem not_isAntiTrans_of_nonempty_of_isDense {R : SetRel X X} (hne : R.Nonempty)
    (hd : IsDense R) : ¬ IsAntiTrans R := fun hat ↦ by
  obtain ⟨⟨x, z⟩, hxz⟩ := hne
  obtain ⟨y, hxy, hyz⟩ := isDense_iff_exists.mp hd hxz
  exact isAntiTrans_iff.mp hat hxy hyz hxz

end Density

/-! ### Subsection 4.11: Connex and semi-connex relations -/

section ConnexAndSemiConnex

variable {X : Type*}

/-- A homogeneous binary relation is connex if and only if it is both semi-connex and reflexive. -/
theorem isConnex_iff_isSemiConnex_and_isRefl {R : SetRel X X} :
    IsConnex R ↔ IsSemiConnex R ∧ R.IsRefl := by
  rw [isConnex_iff, isSemiConnex_iff, isRefl_iff]
  refine ⟨fun hc ↦ ⟨fun x y ↦ (hc x y).imp id .inl, fun x ↦ (hc x x).elim id id⟩,
    fun ⟨hsc, hr⟩ x y ↦ ?_⟩
  rcases hsc x y with hxy | hyx | rfl
  · exact .inl hxy
  · exact .inr hyx
  · exact .inl (hr x)

/-- On a nontrivial carrier `X`, a homogeneous binary relation is connex if and only if it is
semi-connex and quasi-reflexive. -/
theorem isConnex_iff_isSemiConnex_and_isQuasiRefl [Nontrivial X] {R : SetRel X X} :
    IsConnex R ↔ IsSemiConnex R ∧ IsQuasiRefl R := by
  rw [isConnex_iff_isSemiConnex_and_isRefl, isQuasiRefl_iff, isLeftQuasiRefl_iff,
    isRightQuasiRefl_iff, isRefl_iff]
  refine ⟨fun ⟨hsc, hr⟩ ↦ ⟨hsc, fun x _ _ ↦ hr x, fun _ y _ ↦ hr y⟩,
    fun ⟨hsc, hlq, hrq⟩ ↦ ⟨hsc, fun x ↦ ?_⟩⟩
  obtain ⟨z, hzx⟩ := exists_ne x
  rcases isSemiConnex_iff.mp hsc x z with hxz | hzx_mem | rfl
  · exact hlq hxz
  · exact hrq hzx_mem
  · exact absurd rfl hzx

/-- On `Unit`, the empty relation is semi-connex and quasi-reflexive, yet not connex. -/
theorem unit_empty_isSemiConnex_and_isQuasiRefl_and_not_isConnex :
    IsSemiConnex (∅ : SetRel Unit Unit) ∧
      IsQuasiRefl (∅ : SetRel Unit Unit) ∧
      ¬ IsConnex (∅ : SetRel Unit Unit) :=
  ⟨isSemiConnex_iff.mpr fun () () ↦ .inr (.inr rfl),
    isQuasiRefl_iff.mpr ⟨isLeftQuasiRefl_iff.mpr fun _ _ h ↦ h.elim,
      isRightQuasiRefl_iff.mpr fun _ _ h ↦ h.elim⟩,
    fun hc ↦ (isConnex_iff.mp hc () ()).elim id id⟩

/-- Every semi-connex relation on `Fin 4` admits a vertex with two distinct off-diagonal
out-neighbors. -/
private lemma exists_two_succ_of_fin4_tournament {S : Fin 4 → Fin 4 → Prop}
    (hconn : ∀ i j : Fin 4, i ≠ j → S i j ∨ S j i) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S i j ∧ S i k := by
  classical
  by_contra hno
  push Not at hno
  have step : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      S a b → False := by
    intro a b c d hab hac had hbc hbd hcd hsab
    have hnca : ¬ S a c := hno a b c hab hac hbc hsab
    have hsca : S c a := (hconn a c hac).resolve_left hnca
    have hnda : ¬ S a d := hno a b d hab had hbd hsab
    have hsda : S d a := (hconn a d had).resolve_left hnda
    have hncd : ¬ S c d := hno c a d hac.symm hcd had hsca
    have hndc : ¬ S d c := hno d a c had.symm hcd.symm hac hsda
    exact (hconn c d hcd).elim hncd hndc
  rcases hconn 0 1 (by decide) with h01 | h10
  · exact step 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01
  · exact step 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h10

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no semi-connex relation is right unique. -/
theorem not_isRightUnique_of_isSemiConnex {R : SetRel X X} (hcard : (4 : ℕ∞) ≤ ENat.card X)
    (hsc : IsSemiConnex R) : ¬ IsRightUnique R := by
  intro hru
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  obtain ⟨i, j, k, -, -, hjk, hij, hik⟩ := exists_two_succ_of_fin4_tournament
    (S := fun a b ↦ (f a, f b) ∈ R) fun a b hab ↦
      (isSemiConnex_iff.mp hsc (f a) (f b)).imp id
        fun h ↦ h.elim id fun heq ↦ absurd (f.injective heq) hab
  exact hjk (f.injective (isRightUnique_iff.mp hru hij hik))

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no semi-connex relation is left unique. -/
theorem not_isLeftUnique_of_isSemiConnex {R : SetRel X X} (hcard : (4 : ℕ∞) ≤ ENat.card X)
    (hsc : IsSemiConnex R) : ¬ IsLeftUnique R := by
  rw [← isRightUnique_inv]
  exact not_isRightUnique_of_isSemiConnex hcard (isSemiConnex_inv.mpr hsc)

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no semi-connex relation is anti-transitive. -/
theorem not_isAntiTrans_of_isSemiConnex {R : SetRel X X} (hcard : (4 : ℕ∞) ≤ ENat.card X)
    (hsc : IsSemiConnex R) : ¬ IsAntiTrans R := by
  intro hat
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  obtain ⟨i, j, k, -, -, hjk, hij, hik⟩ := exists_two_succ_of_fin4_tournament
    (S := fun a b ↦ (f a, f b) ∈ R) fun a b hab ↦
      (isSemiConnex_iff.mp hsc (f a) (f b)).imp id
        fun h ↦ h.elim id fun heq ↦ absurd (f.injective heq) hab
  rcases isSemiConnex_iff.mp hsc (f j) (f k) with hjk_mem | hkj_mem | heq
  · exact isAntiTrans_iff.mp hat hij hjk_mem hik
  · exact isAntiTrans_iff.mp hat hik hkj_mem hij
  · exact hjk (f.injective heq)

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no connex relation is anti-transitive. -/
theorem not_isAntiTrans_of_isConnex_of_four_le_card {R : SetRel X X}
    (hcard : (4 : ℕ∞) ≤ ENat.card X) (hc : IsConnex R) : ¬ IsAntiTrans R :=
  not_isAntiTrans_of_isSemiConnex hcard (isConnex_iff_isSemiConnex_and_isRefl.mp hc).1

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no connex relation is left unique. -/
theorem not_isLeftUnique_of_isConnex_of_four_le_card {R : SetRel X X}
    (hcard : (4 : ℕ∞) ≤ ENat.card X) (hc : IsConnex R) : ¬ IsLeftUnique R :=
  not_isLeftUnique_of_isSemiConnex hcard (isConnex_iff_isSemiConnex_and_isRefl.mp hc).1

/-- On a carrier `X` with `(4 : ℕ∞) ≤ ENat.card X`, no connex relation is right unique. -/
theorem not_isRightUnique_of_isConnex_of_four_le_card {R : SetRel X X}
    (hcard : (4 : ℕ∞) ≤ ENat.card X) (hc : IsConnex R) : ¬ IsRightUnique R :=
  not_isRightUnique_of_isSemiConnex hcard (isConnex_iff_isSemiConnex_and_isRefl.mp hc).1

/-- For any semi-connex relation `R` on `X`, the complement `(R.cod)ᶜ` of its codomain is a
subsingleton. -/
theorem subsingleton_compl_cod_of_isSemiConnex {R : SetRel X X} (hsc : IsSemiConnex R) :
    (R.cod)ᶜ.Subsingleton := by
  intro x hx y hy
  rcases isSemiConnex_iff.mp hsc x y with hxy | hyx | heq
  · exact absurd ⟨x, hxy⟩ hy
  · exact absurd ⟨y, hyx⟩ hx
  · exact heq

/-- For any semi-connex relation `R` on `X`, the complement `(R.cod)ᶜ` of its codomain has extended
cardinality at most `1`. -/
theorem encard_compl_cod_le_one_of_isSemiConnex {R : SetRel X X} (hsc : IsSemiConnex R) :
    (R.cod)ᶜ.encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (subsingleton_compl_cod_of_isSemiConnex hsc)

/-- For any semi-connex relation `R` on `X`, the complement `(R.dom)ᶜ` of its domain is a
subsingleton. -/
theorem subsingleton_compl_dom_of_isSemiConnex {R : SetRel X X} (hsc : IsSemiConnex R) :
    (R.dom)ᶜ.Subsingleton := by
  rw [← cod_inv]
  exact subsingleton_compl_cod_of_isSemiConnex (isSemiConnex_inv.mpr hsc)

/-- For any semi-connex relation `R` on `X`, the complement `(R.dom)ᶜ` of its domain has extended
cardinality at most `1`. -/
theorem encard_compl_dom_le_one_of_isSemiConnex {R : SetRel X X} (hsc : IsSemiConnex R) :
    (R.dom)ᶜ.encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (subsingleton_compl_dom_of_isSemiConnex hsc)

/-- Every connex symmetric relation on `X` equals the universal relation `Set.univ`. -/
theorem eq_univ_of_isConnex_of_isSymm {R : SetRel X X} (hc : IsConnex R) (hs : R.IsSymm) :
    R = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦
    (isConnex_iff.mp hc x y).elim id fun hyx ↦ isSymm_iff.mp hs hyx

/-- Every connex left Euclidean relation on `X` equals the universal relation `Set.univ`. -/
theorem eq_univ_of_isConnex_of_isLeftEuclidean {R : SetRel X X} (hc : IsConnex R)
    (hle : IsLeftEuclidean R) : R = Set.univ := by
  have hrefl := isRefl_iff.mp (isConnex_iff_isSemiConnex_and_isRefl.mp hc).2
  exact eq_univ_of_isConnex_of_isSymm hc
    (isSymm_iff.mpr fun _ y hxy ↦ isLeftEuclidean_iff.mp hle (hrefl y) hxy)

/-- Every connex right Euclidean relation on `X` equals the universal relation `Set.univ`. -/
theorem eq_univ_of_isConnex_of_isEuclidean {R : SetRel X X} (hc : IsConnex R)
    (he : R.IsEuclidean) : R = Set.univ := by
  have hrefl := isRefl_iff.mp (isConnex_iff_isSemiConnex_and_isRefl.mp hc).2
  exact eq_univ_of_isConnex_of_isSymm hc
    (isSymm_iff.mpr fun x _ hxy ↦ isEuclidean_iff.mp he hxy (hrefl x))

end ConnexAndSemiConnex

/-! ### Subsection 4.12: Seriality -/

section Seriality

variable {X : Type*}

/-- Every reflexive homogeneous binary relation is left serial. -/
theorem isLeftSerial_of_isRefl {R : SetRel X X} (h : R.IsRefl) : IsLeftSerial R :=
  isLeftSerial_iff.mpr fun y ↦ ⟨y, isRefl_iff.mp h y⟩

/-- Every reflexive homogeneous binary relation is both right serial and left serial. -/
theorem isSerial_and_isLeftSerial_of_isRefl {R : SetRel X X} (h : R.IsRefl) :
    R.IsSerial ∧ IsLeftSerial R := by
  have : R.IsRefl := h
  exact ⟨R.isSerial_of_isRefl, isLeftSerial_of_isRefl h⟩

/-- Every connex homogeneous binary relation is right serial. -/
theorem isSerial_of_isConnex {R : SetRel X X} (h : IsConnex R) : R.IsSerial :=
  (isSerial_and_isLeftSerial_of_isRefl (isConnex_iff_isSemiConnex_and_isRefl.mp h).2).1

/-- Every connex homogeneous binary relation is left serial. -/
theorem isLeftSerial_of_isConnex {R : SetRel X X} (h : IsConnex R) : IsLeftSerial R :=
  (isSerial_and_isLeftSerial_of_isRefl (isConnex_iff_isSemiConnex_and_isRefl.mp h).2).2

/-- Every right serial co-reflexive relation is reflexive. -/
theorem isRefl_of_isSerial_of_isCorefl {R : SetRel X X} (hs : R.IsSerial) (hc : IsCorefl R) :
    R.IsRefl :=
  isRefl_iff.mpr fun x ↦ by
    obtain ⟨y, hxy⟩ := isSerial_iff.mp hs x
    obtain rfl := isCorefl_iff.mp hc hxy
    exact hxy

/-- Every right serial left quasi-reflexive relation is reflexive. -/
theorem isRefl_of_isSerial_of_isLeftQuasiRefl {R : SetRel X X} (hs : R.IsSerial)
    (hlq : IsLeftQuasiRefl R) : R.IsRefl :=
  isRefl_iff.mpr fun x ↦ by
    obtain ⟨_, hxy⟩ := isSerial_iff.mp hs x
    exact isLeftQuasiRefl_iff.mp hlq hxy

/-- Every right serial left Euclidean relation is reflexive. -/
theorem isRefl_of_isSerial_of_isLeftEuclidean {R : SetRel X X} (hs : R.IsSerial)
    (hle : IsLeftEuclidean R) : R.IsRefl :=
  isRefl_of_isSerial_of_isLeftQuasiRefl hs
    (isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hle hxy hxy)

/-- Every left serial co-reflexive relation is reflexive. -/
theorem isRefl_of_isLeftSerial_of_isCorefl {R : SetRel X X} (hls : IsLeftSerial R)
    (hc : IsCorefl R) : R.IsRefl :=
  isRefl_inv.mp (isRefl_of_isSerial_of_isCorefl (isSerial_inv.mpr hls) (isCorefl_inv.mpr hc))

/-- Every left serial right quasi-reflexive relation is reflexive. -/
theorem isRefl_of_isLeftSerial_of_isRightQuasiRefl {R : SetRel X X} (hls : IsLeftSerial R)
    (hrq : IsRightQuasiRefl R) : R.IsRefl :=
  isRefl_inv.mp
    (isRefl_of_isSerial_of_isLeftQuasiRefl (isSerial_inv.mpr hls) (isLeftQuasiRefl_inv.mpr hrq))

/-- Every left serial right Euclidean relation is reflexive. -/
theorem isRefl_of_isLeftSerial_of_isEuclidean {R : SetRel X X} (hls : IsLeftSerial R)
    (he : R.IsEuclidean) : R.IsRefl :=
  isRefl_inv.mp
    (isRefl_of_isSerial_of_isLeftEuclidean (isSerial_inv.mpr hls) (isLeftEuclidean_inv.mpr he))

/-- On a nontrivial carrier `X`, every semi-connex right Euclidean relation is right serial. -/
theorem isSerial_of_isSemiConnex_of_isEuclidean [Nontrivial X] {R : SetRel X X}
    (hsc : IsSemiConnex R) (he : R.IsEuclidean) : R.IsSerial :=
  isSerial_iff.mpr fun x ↦ by
    obtain ⟨y, hyx⟩ := exists_ne x
    rcases isSemiConnex_iff.mp hsc x y with hxy | hyx_mem | rfl
    · exact ⟨y, hxy⟩
    · exact ⟨x, isEuclidean_iff.mp he hyx_mem hyx_mem⟩
    · exact absurd rfl hyx

/-- On a nontrivial carrier `X`, every semi-connex symmetric relation is right serial. -/
theorem isSerial_of_isSemiConnex_of_isSymm [Nontrivial X] {R : SetRel X X}
    (hsc : IsSemiConnex R) (hs : R.IsSymm) : R.IsSerial :=
  isSerial_iff.mpr fun x ↦ by
    obtain ⟨y, hyx⟩ := exists_ne x
    rcases isSemiConnex_iff.mp hsc x y with hxy | hyx_mem | rfl
    · exact ⟨y, hxy⟩
    · exact ⟨y, isSymm_iff.mp hs hyx_mem⟩
    · exact absurd rfl hyx

/-- On a nontrivial carrier `X`, every semi-connex left Euclidean relation is left serial. -/
theorem isLeftSerial_of_isSemiConnex_of_isLeftEuclidean [Nontrivial X] {R : SetRel X X}
    (hsc : IsSemiConnex R) (hle : IsLeftEuclidean R) : IsLeftSerial R :=
  isSerial_inv.mp
    (isSerial_of_isSemiConnex_of_isEuclidean (isSemiConnex_inv.mpr hsc) (isEuclidean_inv.mpr hle))

/-- On a nontrivial carrier `X`, every semi-connex symmetric relation is left serial. -/
theorem isLeftSerial_of_isSemiConnex_of_isSymm [Nontrivial X] {R : SetRel X X}
    (hsc : IsSemiConnex R) (hs : R.IsSymm) : IsLeftSerial R :=
  isSerial_inv.mp
    (isSerial_of_isSemiConnex_of_isSymm (isSemiConnex_inv.mpr hsc) (isSymm_inv.mpr hs))

/-- On `Unit`, the empty relation is symmetric, semi-connex, and both left and right Euclidean,
yet neither right serial nor left serial. -/
theorem unit_empty_isSymm_isSemiConnex_isEucl_not_serial :
    (∅ : SetRel Unit Unit).IsSymm ∧
      IsSemiConnex (∅ : SetRel Unit Unit) ∧
      IsLeftEuclidean (∅ : SetRel Unit Unit) ∧
      (∅ : SetRel Unit Unit).IsEuclidean ∧
      ¬ (∅ : SetRel Unit Unit).IsSerial ∧
      ¬ IsLeftSerial (∅ : SetRel Unit Unit) :=
  ⟨isSymm_iff.mpr fun _ _ h ↦ h.elim,
    isSemiConnex_iff.mpr fun () () ↦ .inr (.inr rfl),
    isLeftEuclidean_iff.mpr fun _ _ _ h _ ↦ h.elim,
    isEuclidean_iff.mpr fun _ _ _ h _ ↦ h.elim,
    fun hs ↦ let ⟨_, h⟩ := isSerial_iff.mp hs (); h,
    fun hls ↦ let ⟨_, h⟩ := isLeftSerial_iff.mp hls (); h⟩

/-- On a nonempty finite carrier `X`, no irreflexive transitive relation is right serial. -/
theorem not_isSerial_of_isIrrefl_of_isTrans [Nonempty X] [Finite X] {R : SetRel X X}
    (hirr : R.IsIrrefl) (htr : R.IsTrans) : ¬ R.IsSerial := by
  classical
  intro hs
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hser := isSerial_iff.mp hs
  let step : X → X := fun x ↦ (hser x).choose
  have hstep : ∀ x : X, (x, step x) ∈ R := fun x ↦ (hser x).choose_spec
  let chain : ℕ → X := fun n ↦ step^[n] x₀
  have hchain_lt : ∀ {i j : ℕ}, i < j → (chain i, chain j) ∈ R := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hsucc : chain (j + 1) = step (chain j) := Function.iterate_succ_apply' step j x₀
      rw [hsucc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact isTrans_iff.mp htr (ih hlt) (hstep (chain j))
      · exact hstep (chain i)
  have hinj : Function.Injective chain := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hself : (chain i, chain i) ∈ R := by
        have h := hchain_lt hij
        rwa [← heq] at h
      exact absurd hself (isIrrefl_iff.mp hirr (chain i))
    · rfl
    · have hself : (chain j, chain j) ∈ R := by
        have h := hchain_lt hji
        rwa [heq] at h
      exact absurd hself (isIrrefl_iff.mp hirr (chain j))
  have : Infinite X := Infinite.of_injective chain hinj
  exact not_finite X

/-- On a nonempty finite carrier `X`, no irreflexive transitive relation is left serial. -/
theorem not_isLeftSerial_of_isIrrefl_of_isTrans [Nonempty X] [Finite X] {R : SetRel X X}
    (hirr : R.IsIrrefl) (htr : R.IsTrans) : ¬ IsLeftSerial R := fun hls ↦
  not_isSerial_of_isIrrefl_of_isTrans (isIrrefl_inv.mpr hirr) (isTrans_inv.mpr htr)
    (isSerial_inv.mpr hls)

end Seriality

/-! ### Subsection 4.13: Uniqueness -/

section Uniqueness

variable {X : Type*}

/-- Every left-unique transitive homogeneous binary relation is anti-symmetric. -/
theorem isAntisymm_of_isLeftUnique_of_isTrans {R : SetRel X X} (hlu : IsLeftUnique R)
    (htr : R.IsTrans) : IsAntisymm R :=
  isAntisymm_iff_eq.mpr fun _ _ hxy hyx ↦
    isLeftUnique_iff.mp hlu (isTrans_iff.mp htr hxy hyx) hyx

/-- Every right-unique transitive homogeneous binary relation is anti-symmetric. -/
theorem isAntisymm_of_isRightUnique_of_isTrans {R : SetRel X X} (hru : IsRightUnique R)
    (htr : R.IsTrans) : IsAntisymm R :=
  isAntisymm_inv.mp
    (isAntisymm_of_isLeftUnique_of_isTrans (isLeftUnique_inv.mpr hru) (isTrans_inv.mpr htr))

/-- On a finite carrier `X`, every right-unique left-serial relation is left-unique and right
serial. -/
private lemma isLeftUnique_and_isSerial_of_isRightUnique_of_isLeftSerial [Finite X]
    {R : SetRel X X} (hru : IsRightUnique R) (hls : IsLeftSerial R) :
    IsLeftUnique R ∧ R.IsSerial := by
  classical
  have hls' := isLeftSerial_iff.mp hls
  let g : X → X := fun y ↦ (hls' y).choose
  have hg : ∀ y : X, (g y, y) ∈ R := fun y ↦ (hls' y).choose_spec
  have hginj : Function.Injective g := fun y₁ y₂ heq ↦
    isRightUnique_iff.mp hru (hg y₁) (heq ▸ hg y₂)
  have hgsurj : Function.Surjective g := Finite.surjective_of_injective hginj
  refine ⟨isLeftUnique_iff.mpr fun x₁ x₂ y hx₁ hx₂ ↦ ?_, isSerial_iff.mpr fun x ↦ ?_⟩
  · obtain ⟨z₁, rfl⟩ := hgsurj x₁
    obtain ⟨z₂, rfl⟩ := hgsurj x₂
    have hz₁ : z₁ = y := isRightUnique_iff.mp hru (hg z₁) hx₁
    have hz₂ : z₂ = y := isRightUnique_iff.mp hru (hg z₂) hx₂
    rw [hz₁, hz₂]
  · obtain ⟨y, rfl⟩ := hgsurj x
    exact ⟨y, hg y⟩

/-- On a finite carrier `X`, a homogeneous binary relation is right unique and left serial if and
only if it is left unique and right serial. -/
theorem isRightUnique_and_isLeftSerial_iff_isLeftUnique_and_isSerial [Finite X]
    {R : SetRel X X} : IsRightUnique R ∧ IsLeftSerial R ↔ IsLeftUnique R ∧ R.IsSerial :=
  ⟨fun ⟨hru, hls⟩ ↦ isLeftUnique_and_isSerial_of_isRightUnique_of_isLeftSerial hru hls,
    fun ⟨hlu, hs⟩ ↦ by
      have ⟨hlu', hs'⟩ := isLeftUnique_and_isSerial_of_isRightUnique_of_isLeftSerial
        (R := R.inv) (isRightUnique_inv.mpr hlu) (isLeftSerial_inv.mpr hs)
      exact ⟨isLeftUnique_inv.mp hlu', isSerial_inv.mp hs'⟩⟩

/-- Truncating integer division by `2` restricted to positive inputs on `ℕ`:
`{(x, y) | y = x / 2 ∧ 0 < x}`, witnessing that finiteness cannot be dropped in
`isRightUnique_and_isLeftSerial_iff_isLeftUnique_and_isSerial`. -/
def natHalfRel : SetRel ℕ ℕ := {p | p.2 = p.1 / 2 ∧ 0 < p.1}

/-- Definitional expansion of `natHalfRel`. -/
lemma natHalfRel_def : natHalfRel = {p : ℕ × ℕ | p.2 = p.1 / 2 ∧ 0 < p.1} := rfl

/-- Membership characterization for `natHalfRel`. -/
@[scoped simp, grind =] theorem mem_natHalfRel_iff {p : ℕ × ℕ} :
    p ∈ natHalfRel ↔ p.2 = p.1 / 2 ∧ 0 < p.1 := Iff.rfl

/-- On `ℕ`, `natHalfRel` is right unique and left serial, yet neither left unique nor right
serial. -/
theorem natHalfRel_counterexample :
    IsRightUnique natHalfRel ∧
      IsLeftSerial natHalfRel ∧
      ¬ IsLeftUnique natHalfRel ∧
      ¬ natHalfRel.IsSerial := by
  refine ⟨isRightUnique_iff.mpr fun _ _ _ h₁ h₂ ↦ ?_,
    isLeftSerial_iff.mpr fun y ↦ ⟨2 * y + 1, ?_⟩,
    fun hlu ↦ ?_, fun hs ↦ ?_⟩
  · exact h₁.1.trans h₂.1.symm
  · simp only [mem_natHalfRel_iff]; omega
  · have h23 := isLeftUnique_iff.mp hlu (x₁ := 2) (x₂ := 3) (y := 1) (by simp) (by simp)
    omega
  · obtain ⟨y, hy⟩ := isSerial_iff.mp hs 0
    simp at hy

/-- On `ℕ`, the converse `natHalfRel.inv` is left unique and right serial, yet neither right
unique nor left serial. -/
theorem natHalfRel_inv_counterexample :
    IsLeftUnique natHalfRel.inv ∧
      natHalfRel.inv.IsSerial ∧
      ¬ IsRightUnique natHalfRel.inv ∧
      ¬ IsLeftSerial natHalfRel.inv := by
  obtain ⟨hru, hls, hnlu, hns⟩ := natHalfRel_counterexample
  exact ⟨isLeftUnique_inv.mpr hru, isSerial_inv.mpr hls,
    fun h ↦ hnlu (isRightUnique_inv.mp h), fun h ↦ hns (isLeftSerial_inv.mp h)⟩

/-- Any finite set stable under a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_involutive_ne {α : Type*} {f : α → α}
    (hinv : Function.Involutive f) (hne : ∀ x : α, f x ≠ x) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → Even n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hcard; exact Even.zero
    · have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x, hclosed x hx⟩
      let s' : Finset α := (s.erase x).erase (f x)
      have hs'_closed : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x ∧ y ∈ s.erase x := Finset.mem_erase.mp hy
        have hy2 : y ≠ x ∧ y ∈ s := Finset.mem_erase.mp hy1.2
        have hne1 : f y ≠ f x := fun hfy ↦ hy2.1 (by simpa [hinv y, hinv x] using congrArg f hfy)
        have hne2 : f y ≠ x := fun hfy ↦ hy1.1 (by simpa [hinv y] using congrArg f hfy)
        exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne2, hclosed y hy2.2⟩⟩
      have hcard_erase1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hcard_erase2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
      have hlt : s'.card < n := by omega
      have heven' : Even s'.card := ih s'.card hlt s' rfl hs'_closed
      have hn : n = s'.card + 2 := by omega
      rw [hn]
      exact heven'.add ⟨1, rfl⟩

/-- On a finite carrier `X` of odd cardinality, no left-unique symmetric left-serial relation is
irreflexive. -/
theorem not_isIrrefl_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card [Finite X]
    {R : SetRel X X} (hodd : Odd (Nat.card X)) (hlu : IsLeftUnique R) (hs : R.IsSymm)
    (hls : IsLeftSerial R) : ¬ R.IsIrrefl := by
  classical
  intro hirr
  let _ : Fintype X := Fintype.ofFinite X
  have hls' := isLeftSerial_iff.mp hls
  let f : X → X := fun x ↦ (hls' x).choose
  have hf_in : ∀ x : X, (f x, x) ∈ R := fun x ↦ (hls' x).choose_spec
  have hf_out : ∀ x : X, (x, f x) ∈ R := fun x ↦ isSymm_iff.mp hs (hf_in x)
  have hinv : Function.Involutive f := fun x ↦
    isLeftUnique_iff.mp hlu (hf_in (f x)) (hf_out x)
  have hne : ∀ x : X, f x ≠ x := fun x heq ↦ by
    have hxx : (x, x) ∈ R := by
      have h := hf_in x
      rwa [heq] at h
    exact isIrrefl_iff.mp hirr x hxx
  have heven : Even (Fintype.card X) :=
    even_card_of_involutive_ne hinv hne (Fintype.card X) Finset.univ rfl fun _ _ ↦ Finset.mem_univ _
  rw [Nat.card_eq_fintype_card] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- On a finite carrier `X` of odd cardinality, no left-unique symmetric left-serial relation is
anti-transitive. -/
theorem not_isAntiTrans_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card [Finite X]
    {R : SetRel X X} (hodd : Odd (Nat.card X)) (hlu : IsLeftUnique R) (hs : R.IsSymm)
    (hls : IsLeftSerial R) : ¬ IsAntiTrans R := fun hat ↦
  not_isIrrefl_of_isLeftUnique_of_isSymm_of_isLeftSerial_of_odd_card hodd hlu hs hls
    (isIrrefl_iff.mpr fun _ hxx ↦ isAntiTrans_iff.mp hat hxx hxx hxx)

/-- Six-element fixed-point-free matching `{(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)}` on
`Fin 6`, witnessing joint satisfiability of left uniqueness, symmetry, left seriality,
irreflexivity, and anti-transitivity on an even-cardinality carrier. -/
def uniq3Fin6Rel : SetRel (Fin 6) (Fin 6) :=
  {(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)}

/-- Definitional expansion of `uniq3Fin6Rel`. -/
lemma uniq3Fin6Rel_def :
    uniq3Fin6Rel = ({(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)} : SetRel (Fin 6) (Fin 6)) :=
  rfl

/-- Membership characterization for `uniq3Fin6Rel`. -/
@[scoped simp, grind =] theorem mem_uniq3Fin6Rel_iff {p : Fin 6 × Fin 6} :
    p ∈ uniq3Fin6Rel ↔
      p = (0, 1) ∨ p = (1, 0) ∨ p = (2, 3) ∨ p = (3, 2) ∨ p = (4, 5) ∨ p = (5, 4) := by
  simp [uniq3Fin6Rel_def]

private lemma mem_uniq3Fin6Rel_iff_div {x y : Fin 6} :
    (x, y) ∈ uniq3Fin6Rel ↔ x.val / 2 = y.val / 2 ∧ x.val ≠ y.val := by
  simp only [mem_uniq3Fin6Rel_iff, Prod.mk.injEq, Fin.ext_iff]
  change (x.val = 0 ∧ y.val = 1 ∨ x.val = 1 ∧ y.val = 0 ∨ x.val = 2 ∧ y.val = 3 ∨
      x.val = 3 ∧ y.val = 2 ∨ x.val = 4 ∧ y.val = 5 ∨ x.val = 5 ∧ y.val = 4) ↔
    x.val / 2 = y.val / 2 ∧ x.val ≠ y.val
  have := x.isLt; have := y.isLt
  omega

/-- On `Fin 6`, `uniq3Fin6Rel` is simultaneously left unique, symmetric, left serial,
irreflexive, and anti-transitive. -/
theorem uniq3Fin6Rel_isLeftUnique_isSymm_isLeftSerial_isIrrefl_isAntiTrans :
    IsLeftUnique uniq3Fin6Rel ∧
      uniq3Fin6Rel.IsSymm ∧
      IsLeftSerial uniq3Fin6Rel ∧
      uniq3Fin6Rel.IsIrrefl ∧
      IsAntiTrans uniq3Fin6Rel := by
  refine ⟨isLeftUnique_iff.mpr fun x₁ x₂ y h₁ h₂ ↦ ?_,
    isSymm_iff.mpr fun x y hxy ↦ ?_,
    isLeftSerial_iff.mpr fun y ↦ ?_,
    isIrrefl_iff.mpr fun x hxx ↦ ?_,
    isAntiTrans_iff.mpr fun x y z hxy hyz hxz ↦ ?_⟩
  · rw [mem_uniq3Fin6Rel_iff_div] at h₁ h₂
    have := x₁.isLt; have := x₂.isLt; have := y.isLt
    exact Fin.ext (by omega)
  · rw [mem_uniq3Fin6Rel_iff_div] at hxy ⊢
    exact ⟨hxy.1.symm, hxy.2.symm⟩
  · have hy := y.isLt
    refine ⟨⟨if y.val % 2 = 0 then y.val + 1 else y.val - 1, by split_ifs <;> omega⟩, ?_⟩
    rw [mem_uniq3Fin6Rel_iff_div]
    dsimp only
    split_ifs <;> omega
  · rw [mem_uniq3Fin6Rel_iff_div] at hxx
    exact hxx.2 rfl
  · rw [mem_uniq3Fin6Rel_iff_div] at hxy hyz hxz
    omega

end Uniqueness

end Papers.arxiv_1806_05036
