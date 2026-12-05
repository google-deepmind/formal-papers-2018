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

public import Papers.arxiv_1806_05036.ConnexSerialUnique
public import Papers.arxiv_1806_05036.Coreflexive

/-!
# Laws on Left and Right Euclidean Binary Relations

This module formalizes Subsection 4.9 of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`),
working directly on Mathlib's homogeneous binary relation carrier `SetRel X X`:

- Equivalence of transitivity, right Euclideanness, and left Euclideanness for symmetric relations,
  and left/right Euclideanness of equivalence relations.
- Promotion of right or left Euclidean relations to symmetry, transitivity, quasi-reflexivity, and
  equivalences under quasi-reflexivity or reflexivity, contrasted with the two-element singleton
  loop witness `eucl2Fin2Rel`.
- Domain/codomain inclusions, induced equivalences on `SetRel.cod` and `SetRel.dom`, equivalence
  promotions under left or right seriality, and the characterization of simultaneously left and
  right Euclidean relations.
- Vacuous quasi-transitivity of right and left Euclidean relations, transitivity of semi-connex
  Euclidean relations (contrasted with `eucl6Fin2Rel`), and failure of anti-symmetry for
  semi-connex Euclidean relations on carriers with at least three elements.
- Decomposition of right and left Euclidean relations into an equivalence on `SetRel.cod` (dually
  `SetRel.dom`) together with single-class inclusion of post-sets (dually pre-sets), including the
  empty-relation boundary counterexamples on `Fin 5` alongside unconditional and nonempty-guarded
  characterizations.
- Transitivity and absence of non-degenerate two-step chains under paired Euclideanness and
  uniqueness, equivalence of uniqueness and anti-symmetry under Euclideanness, quasi-reflexivity
  consequences and uniqueness converses, and five dual pairs of sufficient conditions promoting
  uniqueness to Euclideanness.

## Main declarations

- Symmetric, quasi-reflexive, and reflexive Euclidean laws:
  `isTrans_iff_isEuclidean_of_isSymm`, `isTrans_iff_isLeftEuclidean_of_isSymm`,
  `IsEquivalenceRel.isEuclidean`, `IsEquivalenceRel.isLeftEuclidean`,
  `isSymm_of_isEuclidean_of_isLeftQuasiRefl`,
  `isTrans_of_isEuclidean_of_isLeftQuasiRefl`,
  `isLeftEuclidean_of_isEuclidean_of_isLeftQuasiRefl`,
  `isSymm_of_isLeftEuclidean_of_isRightQuasiRefl`,
  `isTrans_of_isLeftEuclidean_of_isRightQuasiRefl`,
  `isEuclidean_of_isLeftEuclidean_of_isRightQuasiRefl`,
  `isSymm_of_isLeftEuclidean_of_isEuclidean`,
  `isTrans_of_isLeftEuclidean_of_isEuclidean`,
  `isQuasiRefl_of_isLeftEuclidean_of_isEuclidean`,
  `isEquivalenceRel_of_isRefl_of_isEuclidean`,
  `isLeftEuclidean_of_isRefl_of_isEuclidean`,
  `isEquivalenceRel_of_isRefl_of_isLeftEuclidean`,
  `isEuclidean_of_isRefl_of_isLeftEuclidean`,
  `isEquivalenceRel_and_eucl_of_isRefl_of_eucl`, `eucl2Fin2Rel`,
  `eucl2Fin2Rel_def`, `mem_eucl2Fin2Rel_iff`,
  `eucl2Fin2Rel_isQuasiRefl_isEucl_not_isRefl`.
- Domain/codomain restrictions, quasi-transitivity, and semi-connex Euclidean laws:
  `cod_subset_dom_of_isEuclidean`, `isEquivalenceRel_induce_cod_of_isEuclidean`,
  `dom_subset_cod_of_isLeftEuclidean`,
  `isEquivalenceRel_induce_dom_of_isLeftEuclidean`,
  `isEquivalenceRel_of_isLeftSerial_of_isEuclidean`,
  `isEquivalenceRel_of_isSerial_of_isLeftEuclidean`,
  `isLeftEuclidean_and_isEuclidean_iff`, `not_strict_step_chain_of_isEuclidean`,
  `not_strict_step_chain_of_isLeftEuclidean`, `isQuasiTrans_of_isEuclidean`,
  `isQuasiTrans_of_isLeftEuclidean`, `isTrans_of_isSemiConnex_of_isEuclidean`,
  `isTrans_of_isSemiConnex_of_isLeftEuclidean`, `eucl6Fin2Rel`,
  `eucl6Fin2Rel_def`, `mem_eucl6Fin2Rel_iff`,
  `eucl6Fin2Rel_isSemiConnex_and_isLeftEuclidean_and_not_isSymm`,
  `not_isAntisymm_of_isSemiConnex_of_isEuclidean`,
  `not_isAntisymm_of_isSemiConnex_of_isLeftEuclidean`.
- Equivalence-class decompositions and boundary witnesses:
  `empty_fin5_isEuclidean_and_not_eucl8_unguarded`,
  `empty_fin5_isLeftEuclidean_and_not_leftEucl8_unguarded`,
  `isEuclidean_iff_induce_cod_and_succ_subset`,
  `isLeftEuclidean_iff_induce_dom_and_ball_subset`,
  `isEuclidean_iff_induce_cod_of_nonempty`,
  `isLeftEuclidean_iff_induce_dom_of_nonempty`.
- Uniqueness, anti-symmetry, quasi-reflexivity, and sufficient conditions for Euclideanness:
  `not_ne_and_ne_of_isLeftEuclidean_of_isLeftUnique`,
  `not_ne_and_ne_of_isEuclidean_of_isRightUnique`,
  `isTrans_of_isLeftEuclidean_of_isLeftUnique`,
  `isTrans_of_isEuclidean_of_isRightUnique`,
  `isLeftUnique_iff_isAntisymm_of_isLeftEuclidean`,
  `isRightUnique_iff_isAntisymm_of_isEuclidean`, `IsLeftEuclidean.isLeftQuasiRefl`,
  `isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique`,
  `IsEuclidean.isRightQuasiRefl`, `isEuclidean_iff_isRightQuasiRefl_of_isRightUnique`,
  `isLeftEuclidean_of_isLeftUnique_of_isDense`,
  `isLeftEuclidean_of_isLeftUnique_of_isTrans_of_isLeftSerial`,
  `isLeftEuclidean_of_isLeftUnique_of_isSemiOrd1_of_not_isAntiTrans`,
  `isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans`,
  `isLeftEuclidean_of_isLeftUnique_of_isIncompTrans_of_not_isAntiTrans`,
  `isEuclidean_of_isRightUnique_of_isDense`,
  `isEuclidean_of_isRightUnique_of_isTrans_of_isSerial`,
  `isEuclidean_of_isRightUnique_of_isSemiOrd1_of_not_isAntiTrans`,
  `isEuclidean_of_isRightUnique_of_isSemiOrd2_of_not_isAntiTrans`,
  `isEuclidean_of_isRightUnique_of_isIncompTrans_of_not_isAntiTrans`.

## Source correspondence

- Subsection 4.9 (`\label{Euclideanness}`):
  - `\label{eucl 1}` (laws 098, 099, 117): `isLeftEuclidean_iff_isEuclidean_of_isSymm` (from
    `Papers.arxiv_1806_05036.Coreflexive`), `SetRel.isEuclidean_of_isSymm_of_isTrans` (from
    `PaperLib.Logic.Modal.Correspondence`), `isTrans_iff_isEuclidean_of_isSymm`,
    `isTrans_iff_isLeftEuclidean_of_isSymm`, `IsEquivalenceRel.isEuclidean`,
    `IsEquivalenceRel.isLeftEuclidean`.
  - `\label{eucl 2}` (laws 097, 114, 131, 132, 137, 138, 139):
    `isSymm_of_isEuclidean_of_isLeftQuasiRefl`,
    `isTrans_of_isEuclidean_of_isLeftQuasiRefl`,
    `isLeftEuclidean_of_isEuclidean_of_isLeftQuasiRefl`,
    `isSymm_of_isLeftEuclidean_of_isRightQuasiRefl`,
    `isTrans_of_isLeftEuclidean_of_isRightQuasiRefl`,
    `isEuclidean_of_isLeftEuclidean_of_isRightQuasiRefl`,
    `isSymm_of_isLeftEuclidean_of_isEuclidean`,
    `isTrans_of_isLeftEuclidean_of_isEuclidean`,
    `isQuasiRefl_of_isLeftEuclidean_of_isEuclidean`,
    `isEquivalenceRel_of_isRefl_of_isEuclidean`,
    `isLeftEuclidean_of_isRefl_of_isEuclidean`,
    `isEquivalenceRel_of_isRefl_of_isLeftEuclidean`,
    `isEuclidean_of_isRefl_of_isLeftEuclidean`,
    `isEquivalenceRel_and_eucl_of_isRefl_of_eucl`, `eucl2Fin2Rel`,
    `eucl2Fin2Rel_def`, `mem_eucl2Fin2Rel_iff`,
    `eucl2Fin2Rel_isQuasiRefl_isEucl_not_isRefl`.
  - `\label{eucl 3}` (laws 189, 201): `cod_subset_dom_of_isEuclidean`,
    `isEquivalenceRel_induce_cod_of_isEuclidean`, `dom_subset_cod_of_isLeftEuclidean`,
    `isEquivalenceRel_induce_dom_of_isLeftEuclidean`,
    `isEquivalenceRel_of_isLeftSerial_of_isEuclidean`,
    `isEquivalenceRel_of_isSerial_of_isLeftEuclidean`.
  - `\label{eucl 4}` (laws 097, 114): `isLeftEuclidean_and_isEuclidean_iff`.
  - `\label{eucl 5}` (laws 075, 076): `not_strict_step_chain_of_isEuclidean`,
    `not_strict_step_chain_of_isLeftEuclidean`, `isQuasiTrans_of_isEuclidean`,
    `isQuasiTrans_of_isLeftEuclidean`.
  - `\label{eucl 6}` (laws 154, 155): `isTrans_of_isSemiConnex_of_isEuclidean`,
    `isTrans_of_isSemiConnex_of_isLeftEuclidean`, `eucl6Fin2Rel`,
    `eucl6Fin2Rel_def`, `mem_eucl6Fin2Rel_iff`,
    `eucl6Fin2Rel_isSemiConnex_and_isLeftEuclidean_and_not_isSymm`.
  - `\label{eucl 7}`: `not_isAntisymm_of_isSemiConnex_of_isEuclidean`,
    `not_isAntisymm_of_isSemiConnex_of_isLeftEuclidean`.
  - `\label{eucl 8}`: `empty_fin5_isEuclidean_and_not_eucl8_unguarded`,
    `empty_fin5_isLeftEuclidean_and_not_leftEucl8_unguarded`,
    `isEuclidean_iff_induce_cod_and_succ_subset`,
    `isLeftEuclidean_iff_induce_dom_and_ball_subset`,
    `isEuclidean_iff_induce_cod_of_nonempty`,
    `isLeftEuclidean_iff_induce_dom_of_nonempty`.
  - `\label{eucl 9}` (laws 115, 116): `not_ne_and_ne_of_isLeftEuclidean_of_isLeftUnique`,
    `not_ne_and_ne_of_isEuclidean_of_isRightUnique`,
    `isTrans_of_isLeftEuclidean_of_isLeftUnique`,
    `isTrans_of_isEuclidean_of_isRightUnique`.
  - `\label{eucl 10}` (laws 145, 146, 147, 148):
    `isLeftUnique_iff_isAntisymm_of_isLeftEuclidean`,
    `isRightUnique_iff_isAntisymm_of_isEuclidean`.
  - `\label{eucl 11}`: `IsLeftEuclidean.isLeftQuasiRefl`,
    `isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique`,
    `IsEuclidean.isRightQuasiRefl`,
    `isEuclidean_iff_isRightQuasiRefl_of_isRightUnique`.
  - `\label{eucl 11b}`:
    - `\label{eucl 11b 1}` (laws 183, 184): `isLeftEuclidean_of_isLeftUnique_of_isDense`,
      `isEuclidean_of_isRightUnique_of_isDense`.
    - `\label{eucl 11b 2}` (laws 236, 245):
      `isLeftEuclidean_of_isLeftUnique_of_isTrans_of_isLeftSerial`,
      `isEuclidean_of_isRightUnique_of_isTrans_of_isSerial`.
    - `\label{eucl 11b 4}` (laws 217, 218):
      `isLeftEuclidean_of_isLeftUnique_of_isSemiOrd1_of_not_isAntiTrans`,
      `isEuclidean_of_isRightUnique_of_isSemiOrd1_of_not_isAntiTrans`.
    - `\label{eucl 11b 5}` (laws 224, 225):
      `isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans`,
      `isEuclidean_of_isRightUnique_of_isSemiOrd2_of_not_isAntiTrans`.
    - `\label{eucl 11b 3}` (laws 221, 222):
      `isLeftEuclidean_of_isLeftUnique_of_isIncompTrans_of_not_isAntiTrans`,
      `isEuclidean_of_isRightUnique_of_isIncompTrans_of_not_isAntiTrans`.

## Formalization Notes

- Subsection 4.9, Lemma 43 (`arXiv:1806.05036v2`): the stated characterization
  asserts that `R` on `X` is right Euclidean if and only if `R' := R|_ran(R)` is an equivalence and
  `∀ x ∈ X \ ran(R), ∃ y ∈ ran(R), xR ⊆ [y]_{R'}` (and dually for left Euclidean relations with
  `dom(R)` and `Ry ⊆ [x]_{R'}`). At the boundary `R = ∅` on a nonempty carrier `X`, `R` is both
  right and left Euclidean, whereas `ran(R) = dom(R) = ∅` and `X \ ran(R) = X` is nonempty, so no
  witness `y ∈ ran(R)` exists (`empty_fin5_isEuclidean_and_not_eucl8_unguarded`,
  `empty_fin5_isLeftEuclidean_and_not_leftEucl8_unguarded`). Restricting the outer
  quantification to `R.dom \ R.cod` (dually `R.cod \ R.dom`) gives an unconditional characterization
  for all relations on arbitrary carriers (`isEuclidean_iff_induce_cod_and_succ_subset`,
  `isLeftEuclidean_iff_induce_dom_and_ball_subset`), while assuming `R.Nonempty` validates
  the literal quantification over `Set.univ \ R.cod` and `Set.univ \ R.dom`
  (`isEuclidean_iff_induce_cod_of_nonempty`,
  `isLeftEuclidean_iff_induce_dom_of_nonempty`).
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

section SymmetryQuasiReflAndEquivalence

variable {X : Type*}

/-! ### Symmetry, quasi-reflexivity, and equivalence relations -/

/-- A symmetric homogeneous binary relation is transitive if and only if it is right Euclidean. -/
theorem isTrans_iff_isEuclidean_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    R.IsTrans ↔ R.IsEuclidean :=
  ⟨fun hT ↦ by
      have : R.IsSymm := hS
      have : R.IsTrans := hT
      exact R.isEuclidean_of_isSymm_of_isTrans,
    fun hE ↦ isTrans_iff.mpr fun _ _ _ hxy hyz ↦
      isEuclidean_iff.mp hE (isSymm_iff.mp hS hxy) hyz⟩

/-- A symmetric homogeneous binary relation is transitive if and only if it is left Euclidean. -/
theorem isTrans_iff_isLeftEuclidean_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    R.IsTrans ↔ IsLeftEuclidean R :=
  (isTrans_iff_isEuclidean_of_isSymm hS).trans (isLeftEuclidean_iff_isEuclidean_of_isSymm hS).symm

/-- Every equivalence relation on `X` is right Euclidean. -/
theorem IsEquivalenceRel.isEuclidean {R : SetRel X X} (h : IsEquivalenceRel R) : R.IsEuclidean :=
  let ⟨_, hS, hT⟩ := isEquivalenceRel_iff.mp h
  (isTrans_iff_isEuclidean_of_isSymm hS).mp hT

/-- Every equivalence relation on `X` is left Euclidean. -/
theorem IsEquivalenceRel.isLeftEuclidean {R : SetRel X X} (h : IsEquivalenceRel R) :
    IsLeftEuclidean R :=
  let ⟨_, hS, hT⟩ := isEquivalenceRel_iff.mp h
  (isTrans_iff_isLeftEuclidean_of_isSymm hS).mp hT

/-- Every right Euclidean and left quasi-reflexive relation is symmetric. -/
theorem isSymm_of_isEuclidean_of_isLeftQuasiRefl {R : SetRel X X}
    (hE : R.IsEuclidean) (hLQ : IsLeftQuasiRefl R) : R.IsSymm :=
  isSymm_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp hE hxy (isLeftQuasiRefl_iff.mp hLQ hxy)

/-- Every right Euclidean and left quasi-reflexive relation is transitive. -/
theorem isTrans_of_isEuclidean_of_isLeftQuasiRefl {R : SetRel X X}
    (hE : R.IsEuclidean) (hLQ : IsLeftQuasiRefl R) : R.IsTrans :=
  (isTrans_iff_isEuclidean_of_isSymm (isSymm_of_isEuclidean_of_isLeftQuasiRefl hE hLQ)).mpr hE

/-- Every right Euclidean and left quasi-reflexive relation is left Euclidean. -/
theorem isLeftEuclidean_of_isEuclidean_of_isLeftQuasiRefl {R : SetRel X X}
    (hE : R.IsEuclidean) (hLQ : IsLeftQuasiRefl R) : IsLeftEuclidean R :=
  (isLeftEuclidean_iff_isEuclidean_of_isSymm
    (isSymm_of_isEuclidean_of_isLeftQuasiRefl hE hLQ)).mpr hE

/-- Every left Euclidean and right quasi-reflexive relation is symmetric. -/
theorem isSymm_of_isLeftEuclidean_of_isRightQuasiRefl {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hRQ : IsRightQuasiRefl R) : R.IsSymm :=
  isSymm_inv.mp (isSymm_of_isEuclidean_of_isLeftQuasiRefl
    (isEuclidean_inv.mpr hLE) (isLeftQuasiRefl_inv.mpr hRQ))

/-- Every left Euclidean and right quasi-reflexive relation is transitive. -/
theorem isTrans_of_isLeftEuclidean_of_isRightQuasiRefl {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hRQ : IsRightQuasiRefl R) : R.IsTrans :=
  (isTrans_iff_isLeftEuclidean_of_isSymm
    (isSymm_of_isLeftEuclidean_of_isRightQuasiRefl hLE hRQ)).mpr hLE

/-- Every left Euclidean and right quasi-reflexive relation is right Euclidean. -/
theorem isEuclidean_of_isLeftEuclidean_of_isRightQuasiRefl {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hRQ : IsRightQuasiRefl R) : R.IsEuclidean :=
  (isLeftEuclidean_iff_isEuclidean_of_isSymm
    (isSymm_of_isLeftEuclidean_of_isRightQuasiRefl hLE hRQ)).mp hLE

/-- Every relation that is both left Euclidean and right Euclidean is symmetric. -/
theorem isSymm_of_isLeftEuclidean_of_isEuclidean {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hE : R.IsEuclidean) : R.IsSymm :=
  isSymm_of_isEuclidean_of_isLeftQuasiRefl hE
    (isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hLE hxy hxy)

/-- Every relation that is both left Euclidean and right Euclidean is transitive. -/
theorem isTrans_of_isLeftEuclidean_of_isEuclidean {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hE : R.IsEuclidean) : R.IsTrans :=
  (isTrans_iff_isEuclidean_of_isSymm (isSymm_of_isLeftEuclidean_of_isEuclidean hLE hE)).mpr hE

/-- Every relation that is both left Euclidean and right Euclidean is quasi-reflexive. -/
theorem isQuasiRefl_of_isLeftEuclidean_of_isEuclidean {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hE : R.IsEuclidean) : IsQuasiRefl R :=
  isQuasiRefl_iff.mpr
    ⟨isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hLE hxy hxy,
      isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp hE hxy hxy⟩

/-- Every reflexive and right Euclidean relation is an equivalence relation. -/
theorem isEquivalenceRel_of_isRefl_of_isEuclidean {R : SetRel X X}
    (hR : R.IsRefl) (hE : R.IsEuclidean) : IsEquivalenceRel R :=
  let hLQ := isLeftQuasiRefl_of_isRefl hR
  isEquivalenceRel_iff.mpr
    ⟨hR, isSymm_of_isEuclidean_of_isLeftQuasiRefl hE hLQ,
      isTrans_of_isEuclidean_of_isLeftQuasiRefl hE hLQ⟩

/-- Every reflexive and right Euclidean relation is left Euclidean. -/
theorem isLeftEuclidean_of_isRefl_of_isEuclidean {R : SetRel X X}
    (hR : R.IsRefl) (hE : R.IsEuclidean) : IsLeftEuclidean R :=
  (isEquivalenceRel_of_isRefl_of_isEuclidean hR hE).isLeftEuclidean

/-- Every reflexive and left Euclidean relation is an equivalence relation. -/
theorem isEquivalenceRel_of_isRefl_of_isLeftEuclidean {R : SetRel X X}
    (hR : R.IsRefl) (hLE : IsLeftEuclidean R) : IsEquivalenceRel R :=
  let hRQ := isRightQuasiRefl_of_isRefl hR
  isEquivalenceRel_iff.mpr
    ⟨hR, isSymm_of_isLeftEuclidean_of_isRightQuasiRefl hLE hRQ,
      isTrans_of_isLeftEuclidean_of_isRightQuasiRefl hLE hRQ⟩

/-- Every reflexive and left Euclidean relation is right Euclidean. -/
theorem isEuclidean_of_isRefl_of_isLeftEuclidean {R : SetRel X X}
    (hR : R.IsRefl) (hLE : IsLeftEuclidean R) : R.IsEuclidean :=
  (isEquivalenceRel_of_isRefl_of_isLeftEuclidean hR hLE).isEuclidean

/-- Every reflexive relation that is right or left Euclidean is an equivalence relation and is both
left and right Euclidean. -/
theorem isEquivalenceRel_and_eucl_of_isRefl_of_eucl {R : SetRel X X}
    (hR : R.IsRefl) (hE : R.IsEuclidean ∨ IsLeftEuclidean R) :
    IsEquivalenceRel R ∧ IsLeftEuclidean R ∧ R.IsEuclidean := by
  rcases hE with hRE | hLE
  · exact ⟨isEquivalenceRel_of_isRefl_of_isEuclidean hR hRE,
      isLeftEuclidean_of_isRefl_of_isEuclidean hR hRE, hRE⟩
  · exact ⟨isEquivalenceRel_of_isRefl_of_isLeftEuclidean hR hLE,
      hLE, isEuclidean_of_isRefl_of_isLeftEuclidean hR hLE⟩

/-- Single-loop relation `{(0, 0)}` on `Fin 2`, witnessing a partial equivalence that is left and
right quasi-reflexive and left and right Euclidean without being reflexive. -/
def eucl2Fin2Rel : SetRel (Fin 2) (Fin 2) := {(0, 0)}

/-- Definitional expansion of `eucl2Fin2Rel`. -/
lemma eucl2Fin2Rel_def : eucl2Fin2Rel = ({(0, 0)} : SetRel (Fin 2) (Fin 2)) := rfl

/-- Membership characterization for `eucl2Fin2Rel`. -/
@[scoped simp, grind =] theorem mem_eucl2Fin2Rel_iff {p : Fin 2 × Fin 2} :
    p ∈ eucl2Fin2Rel ↔ p = (0, 0) := by
  simp [eucl2Fin2Rel_def]

/-- On `Fin 2`, `eucl2Fin2Rel` is left and right quasi-reflexive, left and right Euclidean,
symmetric, and transitive, yet neither reflexive nor an equivalence relation. -/
theorem eucl2Fin2Rel_isQuasiRefl_isEucl_not_isRefl :
    IsLeftQuasiRefl eucl2Fin2Rel ∧
      IsRightQuasiRefl eucl2Fin2Rel ∧
      IsLeftEuclidean eucl2Fin2Rel ∧
      eucl2Fin2Rel.IsEuclidean ∧
      eucl2Fin2Rel.IsSymm ∧
      eucl2Fin2Rel.IsTrans ∧
      ¬ eucl2Fin2Rel.IsRefl ∧
      ¬ IsEquivalenceRel eucl2Fin2Rel := by
  have hC : IsCorefl eucl2Fin2Rel := isCorefl_iff.mpr fun x y hxy ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_eucl2Fin2Rel_iff.mp hxy)
    rfl
  have hNR : ¬ eucl2Fin2Rel.IsRefl := fun hR ↦ by
    have h1 := isRefl_iff.mp hR 1
    simp at h1
  exact ⟨hC.isLeftQuasiRefl, hC.isRightQuasiRefl, hC.isLeftEuclidean, hC.isEuclidean,
    hC.isSymm, hC.isTrans, hNR, fun hEq ↦ hNR (isEquivalenceRel_iff.mp hEq).1⟩

end SymmetryQuasiReflAndEquivalence

section RestrictionsQuasiTransAndSemiConnex

variable {X : Type*}

/-! ### Domain/codomain restrictions, quasi-transitivity, and semi-connexity -/

/-- The codomain `R.cod` of a right Euclidean relation `R` is contained in its domain `R.dom`. -/
theorem cod_subset_dom_of_isEuclidean {R : SetRel X X} (hE : R.IsEuclidean) :
    R.cod ⊆ R.dom := fun y hy ↦ by
  obtain ⟨x, hxy⟩ := mem_cod.mp hy
  exact mem_dom.mpr ⟨y, isEuclidean_iff.mp hE hxy hxy⟩

/-- Restricting a right Euclidean relation `R` to its codomain `R.cod` yields an equivalence
relation. -/
theorem isEquivalenceRel_induce_cod_of_isEuclidean {R : SetRel X X} (hE : R.IsEuclidean) :
    IsEquivalenceRel (R.induce R.cod) := by
  refine isEquivalenceRel_of_isRefl_of_isEuclidean (isRefl_iff.mpr fun ⟨y, hy⟩ ↦ ?_)
    (isEuclidean_iff.mpr fun _ _ _ hwv hwu ↦
      mem_induce_iff.mpr (isEuclidean_iff.mp hE (mem_induce_iff.mp hwv) (mem_induce_iff.mp hwu)))
  obtain ⟨x, hxy⟩ := mem_cod.mp hy
  exact mem_induce_iff.mpr (isEuclidean_iff.mp hE hxy hxy)

/-- The domain `R.dom` of a left Euclidean relation `R` is contained in its codomain `R.cod`. -/
theorem dom_subset_cod_of_isLeftEuclidean {R : SetRel X X} (hLE : IsLeftEuclidean R) :
    R.dom ⊆ R.cod := fun x hx ↦ by
  obtain ⟨y, hxy⟩ := mem_dom.mp hx
  exact mem_cod.mpr ⟨x, isLeftEuclidean_iff.mp hLE hxy hxy⟩

/-- Restricting a left Euclidean relation `R` to its domain `R.dom` yields an equivalence
relation. -/
theorem isEquivalenceRel_induce_dom_of_isLeftEuclidean {R : SetRel X X} (hLE : IsLeftEuclidean R) :
    IsEquivalenceRel (R.induce R.dom) := by
  refine isEquivalenceRel_of_isRefl_of_isLeftEuclidean (isRefl_iff.mpr fun ⟨x, hx⟩ ↦ ?_)
    (isLeftEuclidean_iff.mpr fun _ _ _ hyx hzx ↦
      mem_induce_iff.mpr
        (isLeftEuclidean_iff.mp hLE (mem_induce_iff.mp hyx) (mem_induce_iff.mp hzx)))
  obtain ⟨y, hxy⟩ := mem_dom.mp hx
  exact mem_induce_iff.mpr (isLeftEuclidean_iff.mp hLE hxy hxy)

/-- Every left serial and right Euclidean relation is an equivalence relation. -/
theorem isEquivalenceRel_of_isLeftSerial_of_isEuclidean {R : SetRel X X}
    (hLS : IsLeftSerial R) (hE : R.IsEuclidean) : IsEquivalenceRel R :=
  isEquivalenceRel_of_isRefl_of_isEuclidean (isRefl_of_isLeftSerial_of_isEuclidean hLS hE) hE

/-- Every right serial and left Euclidean relation is an equivalence relation. -/
theorem isEquivalenceRel_of_isSerial_of_isLeftEuclidean {R : SetRel X X}
    (hS : R.IsSerial) (hLE : IsLeftEuclidean R) : IsEquivalenceRel R :=
  isEquivalenceRel_of_isRefl_of_isLeftEuclidean (isRefl_of_isSerial_of_isLeftEuclidean hS hLE) hLE

/-- A homogeneous binary relation `R` is both left and right Euclidean if and only if `R.dom =
R.cod` and `R` restricts to an equivalence relation on `R.dom`. -/
theorem isLeftEuclidean_and_isEuclidean_iff {R : SetRel X X} :
    IsLeftEuclidean R ∧ R.IsEuclidean ↔ R.dom = R.cod ∧ IsEquivalenceRel (R.induce R.dom) := by
  refine ⟨fun ⟨hLE, hE⟩ ↦ ⟨Set.Subset.antisymm (dom_subset_cod_of_isLeftEuclidean hLE)
      (cod_subset_dom_of_isEuclidean hE), isEquivalenceRel_induce_dom_of_isLeftEuclidean hLE⟩,
    fun ⟨hdom, heq⟩ ↦ ?_⟩
  obtain ⟨-, hS, hT⟩ := isEquivalenceRel_iff.mp heq
  refine ⟨isLeftEuclidean_iff.mpr fun x y z hyx hzx ↦ ?_,
    isEuclidean_iff.mpr fun x y z hxy hxz ↦ ?_⟩
  · have hx : x ∈ R.dom := hdom ▸ mem_cod.mpr ⟨y, hyx⟩
    have hy : y ∈ R.dom := mem_dom.mpr ⟨x, hyx⟩
    have hz : z ∈ R.dom := mem_dom.mpr ⟨x, hzx⟩
    have hzx' : (⟨z, hz⟩, ⟨x, hx⟩) ∈ R.induce R.dom := mem_induce_iff.mpr hzx
    exact mem_induce_iff.mp
      (isTrans_iff.mp hT (x := ⟨y, hy⟩) (mem_induce_iff.mpr hyx) (isSymm_iff.mp hS hzx'))
  · have hx : x ∈ R.dom := mem_dom.mpr ⟨y, hxy⟩
    have hy : y ∈ R.dom := hdom ▸ mem_cod.mpr ⟨x, hxy⟩
    have hz : z ∈ R.dom := hdom ▸ mem_cod.mpr ⟨x, hxz⟩
    have hxy' : (⟨x, hx⟩, ⟨y, hy⟩) ∈ R.induce R.dom := mem_induce_iff.mpr hxy
    exact mem_induce_iff.mp
      (isTrans_iff.mp hT (z := ⟨z, hz⟩) (isSymm_iff.mp hS hxy') (mem_induce_iff.mpr hxz))

/-- For any right Euclidean relation `R`, no triple `x, y, z` satisfies the strict two-step
antecedent `(x, y) ∈ R ∧ (y, x) ∉ R ∧ (y, z) ∈ R ∧ (z, y) ∉ R`. -/
theorem not_strict_step_chain_of_isEuclidean {R : SetRel X X} (hE : R.IsEuclidean) {x y z : X} :
    ¬ ((x, y) ∈ R ∧ (y, x) ∉ R ∧ (y, z) ∈ R ∧ (z, y) ∉ R) := by
  rintro ⟨hxy, -, hyz, hzy⟩
  have hy : y ∈ R.cod := mem_cod.mpr ⟨x, hxy⟩
  have hz : z ∈ R.cod := mem_cod.mpr ⟨y, hyz⟩
  have hS := (isEquivalenceRel_iff.mp (isEquivalenceRel_induce_cod_of_isEuclidean hE)).2.1
  exact hzy (mem_induce_iff.mp
    (isSymm_iff.mp hS (x := ⟨y, hy⟩) (y := ⟨z, hz⟩) (mem_induce_iff.mpr hyz)))

/-- For any left Euclidean relation `R`, no triple `x, y, z` satisfies the strict two-step
antecedent `(x, y) ∈ R ∧ (y, x) ∉ R ∧ (y, z) ∈ R ∧ (z, y) ∉ R`. -/
theorem not_strict_step_chain_of_isLeftEuclidean {R : SetRel X X} (hLE : IsLeftEuclidean R)
    {x y z : X} : ¬ ((x, y) ∈ R ∧ (y, x) ∉ R ∧ (y, z) ∈ R ∧ (z, y) ∉ R) := by
  rintro ⟨hxy, hyx, hyz, -⟩
  have hx : x ∈ R.dom := mem_dom.mpr ⟨y, hxy⟩
  have hy : y ∈ R.dom := mem_dom.mpr ⟨z, hyz⟩
  have hS := (isEquivalenceRel_iff.mp (isEquivalenceRel_induce_dom_of_isLeftEuclidean hLE)).2.1
  exact hyx (mem_induce_iff.mp
    (isSymm_iff.mp hS (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (mem_induce_iff.mpr hxy)))

/-- Every right Euclidean relation is vacuously quasi-transitive. -/
theorem isQuasiTrans_of_isEuclidean {R : SetRel X X} (hE : R.IsEuclidean) : IsQuasiTrans R :=
  isQuasiTrans_iff.mpr fun _ _ _ hxy hyx hyz hzy ↦
    False.elim (not_strict_step_chain_of_isEuclidean hE ⟨hxy, hyx, hyz, hzy⟩)

/-- Every left Euclidean relation is vacuously quasi-transitive. -/
theorem isQuasiTrans_of_isLeftEuclidean {R : SetRel X X} (hLE : IsLeftEuclidean R) :
    IsQuasiTrans R :=
  isQuasiTrans_iff.mpr fun _ _ _ hxy hyx hyz hzy ↦
    False.elim (not_strict_step_chain_of_isLeftEuclidean hLE ⟨hxy, hyx, hyz, hzy⟩)

/-- Every semi-connex right Euclidean relation is transitive. -/
theorem isTrans_of_isSemiConnex_of_isEuclidean {R : SetRel X X}
    (hSC : IsSemiConnex R) (hE : R.IsEuclidean) : R.IsTrans := by
  obtain ⟨hR, hS, -⟩ := isEquivalenceRel_iff.mp (isEquivalenceRel_induce_cod_of_isEuclidean hE)
  refine isTrans_iff.mpr fun x y z _ hyz ↦ ?_
  have hz : z ∈ R.cod := mem_cod.mpr ⟨y, hyz⟩
  rcases isSemiConnex_iff.mp hSC x z with hxz | hzx | rfl
  · exact hxz
  · have hx : x ∈ R.cod := mem_cod.mpr ⟨z, hzx⟩
    exact mem_induce_iff.mp
      (isSymm_iff.mp hS (x := ⟨z, hz⟩) (y := ⟨x, hx⟩) (mem_induce_iff.mpr hzx))
  · exact mem_induce_iff.mp (isRefl_iff.mp hR ⟨x, hz⟩)

/-- Every semi-connex left Euclidean relation is transitive. -/
theorem isTrans_of_isSemiConnex_of_isLeftEuclidean {R : SetRel X X}
    (hSC : IsSemiConnex R) (hLE : IsLeftEuclidean R) : R.IsTrans :=
  isTrans_inv.mp
    (isTrans_of_isSemiConnex_of_isEuclidean (isSemiConnex_inv.mpr hSC) (isEuclidean_inv.mpr hLE))

/-- Two-element relation `{(0, 0), (0, 1)}` on `Fin 2`, witnessing a semi-connex left Euclidean
relation that is not symmetric. -/
def eucl6Fin2Rel : SetRel (Fin 2) (Fin 2) := {(0, 0), (0, 1)}

/-- Definitional expansion of `eucl6Fin2Rel`. -/
lemma eucl6Fin2Rel_def : eucl6Fin2Rel = ({(0, 0), (0, 1)} : SetRel (Fin 2) (Fin 2)) := rfl

/-- Membership characterization for `eucl6Fin2Rel`. -/
@[scoped simp, grind =] theorem mem_eucl6Fin2Rel_iff {p : Fin 2 × Fin 2} :
    p ∈ eucl6Fin2Rel ↔ p = (0, 0) ∨ p = (0, 1) := by
  simp [eucl6Fin2Rel_def]

/-- On `Fin 2`, `eucl6Fin2Rel` is semi-connex and left Euclidean, yet not symmetric. -/
theorem eucl6Fin2Rel_isSemiConnex_and_isLeftEuclidean_and_not_isSymm :
    IsSemiConnex eucl6Fin2Rel ∧ IsLeftEuclidean eucl6Fin2Rel ∧ ¬ eucl6Fin2Rel.IsSymm := by
  refine ⟨isSemiConnex_iff.mpr fun x y ↦ ?_,
    isLeftEuclidean_iff.mpr fun x y z hyx hzx ↦ ?_, fun hS ↦ ?_⟩
  · simp only [mem_eucl6Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    have := x.isLt; have := y.isLt
    omega
  · simp only [mem_eucl6Fin2Rel_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
      Fin.val_one] at hyx hzx ⊢
    omega
  · have h10 := isSymm_iff.mp hS (x := 0) (y := 1) (by simp)
    simp at h10

/-- On a carrier `X` with `(3 : ℕ∞) ≤ ENat.card X`, no semi-connex right Euclidean relation is
anti-symmetric. -/
theorem not_isAntisymm_of_isSemiConnex_of_isEuclidean {R : SetRel X X}
    (hcard : (3 : ℕ∞) ≤ ENat.card X) (hSC : IsSemiConnex R) (hE : R.IsEuclidean) :
    ¬ IsAntisymm R := by
  classical
  intro hAS
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have hsub : (R.cod)ᶜ.Subsingleton := subsingleton_compl_cod_of_isSemiConnex hSC
  have ⟨x, hx, y, hy, hne⟩ : ∃ x ∈ R.cod, ∃ y ∈ R.cod, x ≠ y := by
    by_cases hf0 : f 0 ∈ R.cod
    · by_cases hf1 : f 1 ∈ R.cod
      · exact ⟨f 0, hf0, f 1, hf1, h01⟩
      · have hf2 : f 2 ∈ R.cod := by_contra fun hf2 ↦ h12 (hsub hf1 hf2)
        exact ⟨f 0, hf0, f 2, hf2, h02⟩
    · have hf1 : f 1 ∈ R.cod := by_contra fun hf1 ↦ h01 (hsub hf0 hf1)
      have hf2 : f 2 ∈ R.cod := by_contra fun hf2 ↦ h02 (hsub hf0 hf2)
      exact ⟨f 1, hf1, f 2, hf2, h12⟩
  have hS := (isEquivalenceRel_iff.mp (isEquivalenceRel_induce_cod_of_isEuclidean hE)).2.1
  rcases isSemiConnex_iff.mp hSC x y with hxy | hyx | heq
  · have hyx : (y, x) ∈ R :=
      mem_induce_iff.mp (isSymm_iff.mp hS (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (mem_induce_iff.mpr hxy))
    exact hne (isAntisymm_iff_eq.mp hAS hxy hyx)
  · have hxy : (x, y) ∈ R :=
      mem_induce_iff.mp (isSymm_iff.mp hS (x := ⟨y, hy⟩) (y := ⟨x, hx⟩) (mem_induce_iff.mpr hyx))
    exact hne (isAntisymm_iff_eq.mp hAS hxy hyx)
  · exact hne heq

/-- On a carrier `X` with `(3 : ℕ∞) ≤ ENat.card X`, no semi-connex left Euclidean relation is
anti-symmetric. -/
theorem not_isAntisymm_of_isSemiConnex_of_isLeftEuclidean {R : SetRel X X}
    (hcard : (3 : ℕ∞) ≤ ENat.card X) (hSC : IsSemiConnex R) (hLE : IsLeftEuclidean R) :
    ¬ IsAntisymm R := by
  rw [← isAntisymm_inv]
  exact not_isAntisymm_of_isSemiConnex_of_isEuclidean hcard
    (isSemiConnex_inv.mpr hSC) (isEuclidean_inv.mpr hLE)

end RestrictionsQuasiTransAndSemiConnex

section EquivalenceClassDecomposition

variable {X : Type*}

/-! ### Equivalence-class decomposition of Euclidean relations -/

/-- On `Fin 5`, the empty relation is right Euclidean, yet the unguarded characterization
quantifying over all `x ∈ Set.univ \ R.cod` fails because `R.cod` is empty while `Set.univ \ R.cod`
is inhabited by `0`. -/
theorem empty_fin5_isEuclidean_and_not_eucl8_unguarded :
    let R : SetRel (Fin 5) (Fin 5) := ∅
    R.IsEuclidean ∧
      ¬ (IsEquivalenceRel (R.induce R.cod) ∧
        ∀ x ∈ (Set.univ : Set (Fin 5)) \ R.cod,
          ∃ y : R.cod, R.succ x ⊆ Subtype.val '' (R.induce R.cod).succ y) := by
  refine ⟨isEuclidean_empty, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨⟨y, hy⟩, -⟩ := h 0 ⟨Set.mem_univ 0, by simp⟩
  simp at hy

/-- On `Fin 5`, the empty relation is left Euclidean, yet the unguarded characterization
quantifying over all `y ∈ Set.univ \ R.dom` fails because `R.dom` is empty while `Set.univ \ R.dom`
is inhabited by `0`. -/
theorem empty_fin5_isLeftEuclidean_and_not_leftEucl8_unguarded :
    let R : SetRel (Fin 5) (Fin 5) := ∅
    IsLeftEuclidean R ∧
      ¬ (IsEquivalenceRel (R.induce R.dom) ∧
        ∀ y ∈ (Set.univ : Set (Fin 5)) \ R.dom,
          ∃ x : R.dom, R.ball y ⊆ Subtype.val '' (R.induce R.dom).succ x) := by
  refine ⟨isLeftEuclidean_empty, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨⟨x, hx⟩, -⟩ := h 0 ⟨Set.mem_univ 0, by simp⟩
  simp at hx

/-- Unconditional equivalence-class characterization of right Euclidean relations: `R` is right
Euclidean if and only if `R.induce R.cod` is an equivalence relation and for every `x ∈ R.dom \
R.cod` the post-set `R.succ x` is contained in a single `R.induce R.cod`-equivalence class. -/
theorem isEuclidean_iff_induce_cod_and_succ_subset {R : SetRel X X} :
    R.IsEuclidean ↔
      IsEquivalenceRel (R.induce R.cod) ∧
        ∀ x ∈ R.dom \ R.cod,
          ∃ y : R.cod, R.succ x ⊆ Subtype.val '' (R.induce R.cod).succ y := by
  refine ⟨fun hE ↦ ⟨isEquivalenceRel_induce_cod_of_isEuclidean hE, fun x hx ↦ ?_⟩,
    fun ⟨hEq, hSucc⟩ ↦ isEuclidean_iff.mpr fun x y z hxy hxz ↦ ?_⟩
  · obtain ⟨y₀, hxy₀⟩ := mem_dom.mp hx.1
    refine ⟨⟨y₀, mem_cod.mpr ⟨x, hxy₀⟩⟩, fun z hxz ↦ ?_⟩
    have hxz' : (x, z) ∈ R := mem_succ_iff.mp hxz
    exact ⟨⟨z, mem_cod.mpr ⟨x, hxz'⟩⟩,
      mem_succ_iff.mpr (mem_induce_iff.mpr (isEuclidean_iff.mp hE hxy₀ hxz')), rfl⟩
  · classical
    obtain ⟨-, hS, hT⟩ := isEquivalenceRel_iff.mp hEq
    have hy : y ∈ R.cod := mem_cod.mpr ⟨x, hxy⟩
    have hz : z ∈ R.cod := mem_cod.mpr ⟨x, hxz⟩
    by_cases hx_cod : x ∈ R.cod
    · have hxy' : (⟨x, hx_cod⟩, ⟨y, hy⟩) ∈ R.induce R.cod := mem_induce_iff.mpr hxy
      exact mem_induce_iff.mp
        (isTrans_iff.mp hT (z := ⟨z, hz⟩) (isSymm_iff.mp hS hxy') (mem_induce_iff.mpr hxz))
    · obtain ⟨w, hw⟩ := hSucc x ⟨mem_dom.mpr ⟨y, hxy⟩, hx_cod⟩
      obtain ⟨y', hy', rfl⟩ := hw (mem_succ_iff.mpr hxy)
      obtain ⟨z', hz', rfl⟩ := hw (mem_succ_iff.mpr hxz)
      have hwy : (w, y') ∈ R.induce R.cod := mem_succ_iff.mp hy'
      have hwz : (w, z') ∈ R.induce R.cod := mem_succ_iff.mp hz'
      exact mem_induce_iff.mp (isTrans_iff.mp hT (isSymm_iff.mp hS hwy) hwz)

/-- Unconditional equivalence-class characterization of left Euclidean relations: `R` is left
Euclidean if and only if `R.induce R.dom` is an equivalence relation and for every `y ∈ R.cod \
R.dom` the pre-set `R.ball y` is contained in a single `R.induce R.dom`-equivalence class. -/
theorem isLeftEuclidean_iff_induce_dom_and_ball_subset {R : SetRel X X} :
    IsLeftEuclidean R ↔
      IsEquivalenceRel (R.induce R.dom) ∧
        ∀ y ∈ R.cod \ R.dom,
          ∃ x : R.dom, R.ball y ⊆ Subtype.val '' (R.induce R.dom).succ x := by
  refine ⟨fun hLE ↦ ⟨isEquivalenceRel_induce_dom_of_isLeftEuclidean hLE, fun y hy ↦ ?_⟩,
    fun ⟨hEq, hBall⟩ ↦ isLeftEuclidean_iff.mpr fun x y z hyx hzx ↦ ?_⟩
  · obtain ⟨x₀, hx₀y⟩ := mem_cod.mp hy.1
    refine ⟨⟨x₀, mem_dom.mpr ⟨y, hx₀y⟩⟩, fun z hzy ↦ ?_⟩
    have hzy' : (z, y) ∈ R := mem_ball.mp hzy
    exact ⟨⟨z, mem_dom.mpr ⟨y, hzy'⟩⟩,
      mem_succ_iff.mpr (mem_induce_iff.mpr (isLeftEuclidean_iff.mp hLE hx₀y hzy')), rfl⟩
  · classical
    obtain ⟨-, hS, hT⟩ := isEquivalenceRel_iff.mp hEq
    have hy : y ∈ R.dom := mem_dom.mpr ⟨x, hyx⟩
    have hz : z ∈ R.dom := mem_dom.mpr ⟨x, hzx⟩
    by_cases hx_dom : x ∈ R.dom
    · have hzx' : (⟨z, hz⟩, ⟨x, hx_dom⟩) ∈ R.induce R.dom := mem_induce_iff.mpr hzx
      exact mem_induce_iff.mp
        (isTrans_iff.mp hT (x := ⟨y, hy⟩) (mem_induce_iff.mpr hyx) (isSymm_iff.mp hS hzx'))
    · obtain ⟨w, hw⟩ := hBall x ⟨mem_cod.mpr ⟨y, hyx⟩, hx_dom⟩
      obtain ⟨y', hy', rfl⟩ := hw (mem_ball.mpr hyx)
      obtain ⟨z', hz', rfl⟩ := hw (mem_ball.mpr hzx)
      have hwy : (w, y') ∈ R.induce R.dom := mem_succ_iff.mp hy'
      have hwz : (w, z') ∈ R.induce R.dom := mem_succ_iff.mp hz'
      exact mem_induce_iff.mp (isTrans_iff.mp hT (isSymm_iff.mp hS hwy) hwz)

/-- For a nonempty relation `R`, `R` is right Euclidean if and only if `R.induce R.cod` is an
equivalence relation and every `x ∈ Set.univ \ R.cod` has `R.succ x` contained in an
`R.induce R.cod`-equivalence class. -/
theorem isEuclidean_iff_induce_cod_of_nonempty {R : SetRel X X} (hR : R.Nonempty) :
    R.IsEuclidean ↔
      IsEquivalenceRel (R.induce R.cod) ∧
        ∀ x ∈ (Set.univ : Set X) \ R.cod,
          ∃ y : R.cod, R.succ x ⊆ Subtype.val '' (R.induce R.cod).succ y := by
  rw [isEuclidean_iff_induce_cod_and_succ_subset]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ h x ⟨Set.mem_univ x, hx.2⟩⟩
  classical
  by_cases hx_dom : x ∈ R.dom
  · exact h x ⟨hx_dom, hx.2⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := hR
    exact ⟨⟨b, mem_cod.mpr ⟨a, hab⟩⟩,
      fun z hxz ↦ False.elim (hx_dom (mem_dom.mpr ⟨z, mem_succ_iff.mp hxz⟩))⟩

/-- For a nonempty relation `R`, `R` is left Euclidean if and only if `R.induce R.dom` is an
equivalence relation and every `y ∈ Set.univ \ R.dom` has `R.ball y` contained in an
`R.induce R.dom`-equivalence class. -/
theorem isLeftEuclidean_iff_induce_dom_of_nonempty {R : SetRel X X} (hR : R.Nonempty) :
    IsLeftEuclidean R ↔
      IsEquivalenceRel (R.induce R.dom) ∧
        ∀ y ∈ (Set.univ : Set X) \ R.dom,
          ∃ x : R.dom, R.ball y ⊆ Subtype.val '' (R.induce R.dom).succ x := by
  rw [isLeftEuclidean_iff_induce_dom_and_ball_subset]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ h y ⟨Set.mem_univ y, hy.2⟩⟩
  classical
  by_cases hy_cod : y ∈ R.cod
  · exact h y ⟨hy_cod, hy.2⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := hR
    exact ⟨⟨a, mem_dom.mpr ⟨b, hab⟩⟩,
      fun z hzy ↦ False.elim (hy_cod (mem_cod.mpr ⟨z, mem_ball.mp hzy⟩))⟩

end EquivalenceClassDecomposition

section UniquenessAndQuasiRefl

variable {X : Type*}

/-! ### Uniqueness, anti-symmetry, quasi-reflexivity, and sufficient conditions -/

/-- A left Euclidean and left unique relation admits no two-step chain `(x, y) ∈ R` and
`(y, z) ∈ R` with `x ≠ y` and `y ≠ z`. -/
theorem not_ne_and_ne_of_isLeftEuclidean_of_isLeftUnique {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hLU : IsLeftUnique R) {x y z : X}
    (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) : ¬ (x ≠ y ∧ y ≠ z) := fun ⟨hxy_ne, _⟩ ↦
  hxy_ne (isLeftUnique_iff.mp hLU hxy (isLeftEuclidean_iff.mp hLE hyz hyz))

/-- A right Euclidean and right unique relation admits no two-step chain `(x, y) ∈ R` and
`(y, z) ∈ R` with `x ≠ y` and `y ≠ z`. -/
theorem not_ne_and_ne_of_isEuclidean_of_isRightUnique {R : SetRel X X}
    (hE : R.IsEuclidean) (hRU : IsRightUnique R) {x y z : X}
    (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) : ¬ (x ≠ y ∧ y ≠ z) := fun ⟨_, hyz_ne⟩ ↦
  hyz_ne (isRightUnique_iff.mp hRU (isEuclidean_iff.mp hE hxy hxy) hyz)

/-- Every left Euclidean and left unique relation is transitive. -/
theorem isTrans_of_isLeftEuclidean_of_isLeftUnique {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hLU : IsLeftUnique R) : R.IsTrans :=
  isTrans_iff.mpr fun _ _ _ hxy hyz ↦
    isLeftUnique_iff.mp hLU hxy (isLeftEuclidean_iff.mp hLE hyz hyz) ▸ hyz

/-- Every right Euclidean and right unique relation is transitive. -/
theorem isTrans_of_isEuclidean_of_isRightUnique {R : SetRel X X}
    (hE : R.IsEuclidean) (hRU : IsRightUnique R) : R.IsTrans :=
  isTrans_iff.mpr fun _ _ _ hxy hyz ↦
    isRightUnique_iff.mp hRU (isEuclidean_iff.mp hE hxy hxy) hyz ▸ hxy

/-- A left Euclidean relation is left unique if and only if it is anti-symmetric. -/
theorem isLeftUnique_iff_isAntisymm_of_isLeftEuclidean {R : SetRel X X}
    (hLE : IsLeftEuclidean R) : IsLeftUnique R ↔ IsAntisymm R :=
  ⟨fun hLU ↦ isAntisymm_iff_eq.mpr fun _ _ hxy hyx ↦
      isLeftUnique_iff.mp hLU (isLeftEuclidean_iff.mp hLE hxy hxy) hyx,
    fun hAS ↦ isLeftUnique_iff.mpr fun _ _ _ hx₁ hx₂ ↦
      isAntisymm_iff_eq.mp hAS (isLeftEuclidean_iff.mp hLE hx₁ hx₂)
        (isLeftEuclidean_iff.mp hLE hx₂ hx₁)⟩

/-- A right Euclidean relation is right unique if and only if it is anti-symmetric. -/
theorem isRightUnique_iff_isAntisymm_of_isEuclidean {R : SetRel X X}
    (hE : R.IsEuclidean) : IsRightUnique R ↔ IsAntisymm R := by
  rw [← isLeftUnique_inv, ← isAntisymm_inv]
  exact isLeftUnique_iff_isAntisymm_of_isLeftEuclidean (isLeftEuclidean_inv.mpr hE)

/-- Every left Euclidean relation is left quasi-reflexive. -/
theorem IsLeftEuclidean.isLeftQuasiRefl {R : SetRel X X} (hLE : IsLeftEuclidean R) :
    IsLeftQuasiRefl R :=
  isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ isLeftEuclidean_iff.mp hLE hxy hxy

/-- A left unique relation is left Euclidean if and only if it is left quasi-reflexive. -/
theorem isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique {R : SetRel X X}
    (hLU : IsLeftUnique R) : IsLeftEuclidean R ↔ IsLeftQuasiRefl R :=
  ⟨IsLeftEuclidean.isLeftQuasiRefl,
    fun hLQ ↦ isLeftEuclidean_iff.mpr fun _ _ _ hyx hzx ↦
      isLeftUnique_iff.mp hLU hyx hzx ▸ isLeftQuasiRefl_iff.mp hLQ hyx⟩

/-- Every right Euclidean relation is right quasi-reflexive. -/
theorem IsEuclidean.isRightQuasiRefl {R : SetRel X X} (hE : R.IsEuclidean) :
    IsRightQuasiRefl R :=
  isRightQuasiRefl_iff.mpr fun _ _ hxy ↦ isEuclidean_iff.mp hE hxy hxy

/-- A right unique relation is right Euclidean if and only if it is right quasi-reflexive. -/
theorem isEuclidean_iff_isRightQuasiRefl_of_isRightUnique {R : SetRel X X}
    (hRU : IsRightUnique R) : R.IsEuclidean ↔ IsRightQuasiRefl R := by
  rw [← isLeftEuclidean_inv, ← isLeftQuasiRefl_inv]
  exact isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique (isLeftUnique_inv.mpr hRU)

/-- Every left unique and dense relation is left Euclidean. -/
theorem isLeftEuclidean_of_isLeftUnique_of_isDense {R : SetRel X X}
    (hLU : IsLeftUnique R) (hD : IsDense R) : IsLeftEuclidean R :=
  (isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique hLU).mpr <|
    isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦ by
      obtain ⟨w, hxw, hwy⟩ := isDense_iff_exists.mp hD hxy
      exact isLeftUnique_iff.mp hLU hxy hwy ▸ hxw

/-- Every left unique, transitive, and left serial relation is left Euclidean. -/
theorem isLeftEuclidean_of_isLeftUnique_of_isTrans_of_isLeftSerial {R : SetRel X X}
    (hLU : IsLeftUnique R) (hT : R.IsTrans) (hLS : IsLeftSerial R) : IsLeftEuclidean R :=
  (isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique hLU).mpr <|
    isLeftQuasiRefl_iff.mpr fun x _ hxy ↦ by
      obtain ⟨x', hx'x⟩ := isLeftSerial_iff.mp hLS x
      exact isLeftUnique_iff.mp hLU (isTrans_iff.mp hT hx'x hxy) hxy ▸ hx'x

/-- Every left unique relation satisfying the first semi-order property that is not anti-transitive
is left Euclidean. -/
theorem isLeftEuclidean_of_isLeftUnique_of_isSemiOrd1_of_not_isAntiTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS1 : IsSemiOrd1 R) (hNAT : ¬ IsAntiTrans R) :
    IsLeftEuclidean R := by
  classical
  rw [isAntiTrans_iff] at hNAT
  push Not at hNAT
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hNAT
  obtain rfl : a = b := isLeftUnique_iff.mp hLU hac hbc
  refine (isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique hLU).mpr
    (isLeftQuasiRefl_iff.mpr fun x y hxy ↦ ?_)
  by_cases hyb : (y, a) ∈ R
  · obtain rfl : y = a := isLeftUnique_iff.mp hLU hyb hab
    obtain rfl : x = y := isLeftUnique_iff.mp hLU hxy hab
    exact hab
  · by_cases hby : (a, y) ∈ R
    · obtain rfl : x = a := isLeftUnique_iff.mp hLU hxy hby
      exact hab
    · have hxc : (x, c) ∈ R := isSemiOrd1_iff.mp hS1 hxy hyb hby hbc
      obtain rfl : x = a := isLeftUnique_iff.mp hLU hxc hbc
      exact hab

/-- Every left unique relation satisfying the second semi-order property that is not anti-transitive
is left Euclidean. -/
theorem isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hS2 : IsSemiOrd2 R) (hNAT : ¬ IsAntiTrans R) :
    IsLeftEuclidean R := by
  rw [isAntiTrans_iff] at hNAT
  push Not at hNAT
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hNAT
  obtain rfl : a = b := isLeftUnique_iff.mp hLU hac hbc
  refine (isLeftEuclidean_iff_isLeftQuasiRefl_of_isLeftUnique hLU).mpr
    (isLeftQuasiRefl_iff.mpr fun x y hxy ↦ ?_)
  have hy : (y, a) ∈ R ∨ (a, y) ∈ R := by
    rcases isSemiOrd2_iff.mp hS2 (w := y) hab hab with h | h | h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact .inl h
    · exact .inr h
    · exact .inl h
    · exact .inr h
  rcases hy with hyb | hby
  · obtain rfl : y = a := isLeftUnique_iff.mp hLU hyb hab
    obtain rfl : x = y := isLeftUnique_iff.mp hLU hxy hab
    exact hab
  · obtain rfl : x = a := isLeftUnique_iff.mp hLU hxy hby
    exact hab

private lemma isSemiOrd2_of_isIncompTrans_aux {R : SetRel X X} (hIT : IsIncompTrans R) :
    IsSemiOrd2 R := by
  classical
  refine isSemiOrd2_iff_not_incomp.mpr fun w x y _ hxy _ ↦ ?_
  by_cases hwx : Incomp R w x
  · refine .inr (.inl fun hwy ↦ ?_)
    exact (incomp_iff.mp (isIncompTrans_iff_incomp.mp hIT hwx.symm hwy)).1 hxy
  · exact .inl hwx

/-- Every left unique and incomparability-transitive relation that is not anti-transitive is left
Euclidean. -/
theorem isLeftEuclidean_of_isLeftUnique_of_isIncompTrans_of_not_isAntiTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) (hNAT : ¬ IsAntiTrans R) :
    IsLeftEuclidean R :=
  isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans hLU
    (isSemiOrd2_of_isIncompTrans_aux hIT) hNAT

/-- Every right unique and dense relation is right Euclidean. -/
theorem isEuclidean_of_isRightUnique_of_isDense {R : SetRel X X}
    (hRU : IsRightUnique R) (hD : IsDense R) : R.IsEuclidean :=
  isLeftEuclidean_inv.mp
    (isLeftEuclidean_of_isLeftUnique_of_isDense (isLeftUnique_inv.mpr hRU) (isDense_inv.mpr hD))

/-- Every right unique, transitive, and right serial relation is right Euclidean. -/
theorem isEuclidean_of_isRightUnique_of_isTrans_of_isSerial {R : SetRel X X}
    (hRU : IsRightUnique R) (hT : R.IsTrans) (hS : R.IsSerial) : R.IsEuclidean :=
  isLeftEuclidean_inv.mp (isLeftEuclidean_of_isLeftUnique_of_isTrans_of_isLeftSerial
    (isLeftUnique_inv.mpr hRU) (isTrans_inv.mpr hT) (isLeftSerial_inv.mpr hS))

/-- Every right unique relation satisfying the first semi-order property that is not anti-transitive
is right Euclidean. -/
theorem isEuclidean_of_isRightUnique_of_isSemiOrd1_of_not_isAntiTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hS1 : IsSemiOrd1 R) (hNAT : ¬ IsAntiTrans R) :
    R.IsEuclidean :=
  isLeftEuclidean_inv.mp (isLeftEuclidean_of_isLeftUnique_of_isSemiOrd1_of_not_isAntiTrans
    (isLeftUnique_inv.mpr hRU) (isSemiOrd1_inv.mpr hS1) (mt isAntiTrans_inv.mp hNAT))

/-- Every right unique relation satisfying the second semi-order property that is not
anti-transitive is right Euclidean. -/
theorem isEuclidean_of_isRightUnique_of_isSemiOrd2_of_not_isAntiTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hS2 : IsSemiOrd2 R) (hNAT : ¬ IsAntiTrans R) :
    R.IsEuclidean :=
  isLeftEuclidean_inv.mp (isLeftEuclidean_of_isLeftUnique_of_isSemiOrd2_of_not_isAntiTrans
    (isLeftUnique_inv.mpr hRU) (isSemiOrd2_inv.mpr hS2) (mt isAntiTrans_inv.mp hNAT))

/-- Every right unique and incomparability-transitive relation that is not anti-transitive is right
Euclidean. -/
theorem isEuclidean_of_isRightUnique_of_isIncompTrans_of_not_isAntiTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hIT : IsIncompTrans R) (hNAT : ¬ IsAntiTrans R) :
    R.IsEuclidean :=
  isLeftEuclidean_inv.mp (isLeftEuclidean_of_isLeftUnique_of_isIncompTrans_of_not_isAntiTrans
    (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT) (mt isAntiTrans_inv.mp hNAT))

end UniquenessAndQuasiRefl

end Papers.arxiv_1806_05036
