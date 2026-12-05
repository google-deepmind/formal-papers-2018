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

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1806_05036.Defs

/-!
# Permutation Invariance and Lexicographic Row-Profile Normal Forms

This module formalizes Section 6.1 of Jochen Burghardt, *Simple Laws about Nonprominent Properties
of Binary Relations* (`arXiv:1806.05036v2`), establishing the permutation-invariance and
normal-form reduction underlying pruned finite relation enumeration on `SetRel`:

- Simultaneous row-and-column relabeling `relabel` along a permutation `π : Equiv.Perm X`,
  its monoid/action laws, compatibility with relational converse `SetRel.inv` and incomparability
  `Incomp`, and simultaneous-permutation invariance for all twenty-four elementary relation
  properties (`isRefl_relabel` through `isRightUnique_relabel`) as well as emptiness,
  nonemptiness, and universality.
- For finite carriers `[Finite X]`, the off-diagonal out-degree `offDiagOutDeg`, the
  diagonal indicator bit `diagBit`, and the lexicographic row-profile pair
  `rowProfile` (`ℕ ×ₗ Bool`), together with computable `Finset.filter` characterizations on
  `[Fintype X]` and equivariance under `relabel`.
- The lexicographic normal-form predicate `IsNormalForm` on `SetRel (Fin n) (Fin n)`,
  normalizability of every finite binary relation via the stable row-sorting permutation
  `Tuple.sort` (`isNormalForm_relabel_sort`, `exists_perm_isNormalForm`), and pruning
  completeness for universal laws and counterexample searches
  (`forall_iff_forall_isNormalForm`, `exists_iff_exists_isNormalForm`,
  `exists_isEuclidean_not_isTrans_iff_isNormalForm`).
- Complete verification of the worked $4 \times 4$ relation example on `Fin 4`
  (`fourElemExampleRel`), its four row profiles, its cyclic sorting permutation
  `fourElemSortPerm`, and its normal form `fourElemNormalRel`.

## Main declarations

- Simultaneous permutation action: `relabel`, `relabel_def`,
  `mem_relabel_iff`, `relabel_refl`, `relabel_one`, `relabel_trans`,
  `relabel_mul`, `relabel_symm_relabel`, `relabel_relabel_symm`,
  `relabel_injective`, `relabel_inv`, `relabel_empty`, `relabel_univ`,
  `relabel_eq_empty_iff`, `relabel_eq_univ_iff`, `nonempty_relabel`,
  `incomp_relabel`.
- Permutation invariance of the twenty-four elementary properties: `isRefl_relabel`,
  `isIrrefl_relabel`, `isCorefl_relabel`, `isLeftQuasiRefl_relabel`,
  `isRightQuasiRefl_relabel`, `isQuasiRefl_relabel`, `isSymm_relabel`,
  `isAsymm_relabel`, `isAntisymm_relabel`, `isSemiConnex_relabel`,
  `isConnex_relabel`, `isTrans_relabel`, `isAntiTrans_relabel`,
  `isQuasiTrans_relabel`, `isEuclidean_relabel`, `isLeftEuclidean_relabel`,
  `isSemiOrd1_relabel`, `isSemiOrd2_relabel`, `isSerial_relabel`,
  `isLeftSerial_relabel`, `isDense_relabel`, `isIncompTrans_relabel`,
  `isLeftUnique_relabel`, `isRightUnique_relabel`.
- Row profiles and lexicographic normal form: `offDiagOutDeg`, `offDiagOutDeg_def`,
  `offDiagOutDeg_eq_card_filter`, `offDiagOutDeg_lt_card`, `diagBit`,
  `diagBit_def`, `diagBit_eq_true_iff`, `diagBit_eq_false_iff`,
  `diagBit_eq_decide`, `rowProfile`, `rowProfile_def`,
  `ofLex_rowProfile`, `rowProfile_eq_toLex_filter`,
  `rowProfile_le_rowProfile_iff`, `offDiagOutDeg_relabel`, `diagBit_relabel`,
  `rowProfile_relabel`, `rowProfile_relabel_eq_comp`, `IsNormalForm`,
  `isNormalForm_def`, `isNormalForm_iff`,
  `isNormalForm_iff_castSucc_le_succ`, `isNormalForm_of_subsingleton`,
  `isNormalForm_empty`, `isNormalForm_univ`, `isNormalForm_relabel_sort`,
  `exists_perm_isNormalForm`, `forall_iff_forall_isNormalForm`,
  `exists_iff_exists_isNormalForm`,
  `exists_isEuclidean_not_isTrans_iff_isNormalForm`.
- Worked four-element example: `fourElemExampleArray`, `fourElemExampleRel`,
  `instDecidableRelFourElemExampleRel`, `fourElemExampleRel_rowProfile`,
  `not_isNormalForm_fourElemExampleRel`, `fourElemSortPerm`,
  `sort_rowProfile_fourElemExampleRel`, `fourElemNormalArray`,
  `fourElemNormalRel`, `instDecidableRelFourElemNormalRel`,
  `relabel_fourElemExampleRel`, `fourElemNormalRel_rowProfile`,
  `isNormalForm_fourElemNormalRel`.

## Source correspondence

- Section 6.1 (`\label{Improved relation enumeration}`):
  - Simultaneous row/column permutation $x R' y :\Leftrightarrow \pi_x R \pi_y$ and property
    invariance: `relabel`, `relabel_def`, `mem_relabel_iff`,
    `relabel_refl`, `relabel_one`, `relabel_trans`, `relabel_mul`,
    `relabel_symm_relabel`, `relabel_relabel_symm`, `relabel_injective`,
    `relabel_inv`, `relabel_empty`, `relabel_univ`,
    `relabel_eq_empty_iff`, `relabel_eq_univ_iff`, `nonempty_relabel`,
    `incomp_relabel`, `isRefl_relabel`, `isIrrefl_relabel`,
    `isCorefl_relabel`, `isLeftQuasiRefl_relabel`,
    `isRightQuasiRefl_relabel`, `isQuasiRefl_relabel`, `isSymm_relabel`,
    `isAsymm_relabel`, `isAntisymm_relabel`, `isSemiConnex_relabel`,
    `isConnex_relabel`, `isTrans_relabel`, `isAntiTrans_relabel`,
    `isQuasiTrans_relabel`, `isEuclidean_relabel`, `isLeftEuclidean_relabel`,
    `isSemiOrd1_relabel`, `isSemiOrd2_relabel`, `isSerial_relabel`,
    `isLeftSerial_relabel`, `isDense_relabel`, `isIncompTrans_relabel`,
    `isLeftUnique_relabel`, `isRightUnique_relabel`.
  - Row pairs $\langle c_i, d_i \rangle$, permutation equivariance, lexicographic normal form,
    normalizability, and pruned search completeness (`\label{Improved code to search for right
    Euclidean non-transitive relations}`, `\label{Number of relations vs. carrier set
    cardinality}`): `offDiagOutDeg`, `offDiagOutDeg_def`,
    `offDiagOutDeg_eq_card_filter`, `offDiagOutDeg_lt_card`, `diagBit`,
    `diagBit_def`, `diagBit_eq_true_iff`, `diagBit_eq_false_iff`,
    `diagBit_eq_decide`, `rowProfile`, `rowProfile_def`,
    `ofLex_rowProfile`, `rowProfile_eq_toLex_filter`,
    `rowProfile_le_rowProfile_iff`, `offDiagOutDeg_relabel`,
    `diagBit_relabel`, `rowProfile_relabel`, `rowProfile_relabel_eq_comp`,
    `IsNormalForm`, `isNormalForm_def`, `isNormalForm_iff`,
    `isNormalForm_iff_castSucc_le_succ`, `isNormalForm_of_subsingleton`,
    `isNormalForm_empty`, `isNormalForm_univ`, `isNormalForm_relabel_sort`,
    `exists_perm_isNormalForm`, `forall_iff_forall_isNormalForm`,
    `exists_iff_exists_isNormalForm`,
    `exists_isEuclidean_not_isTrans_iff_isNormalForm`.
  - Worked $4 \times 4$ relation and its normal form
    (`\label{Example relation (left) and its normal form (right)}`): `fourElemExampleArray`,
    `fourElemExampleRel`, `instDecidableRelFourElemExampleRel`,
    `fourElemExampleRel_rowProfile`, `not_isNormalForm_fourElemExampleRel`,
    `fourElemSortPerm`, `sort_rowProfile_fourElemExampleRel`,
    `fourElemNormalArray`, `fourElemNormalRel`,
    `instDecidableRelFourElemNormalRel`, `relabel_fourElemExampleRel`,
    `fourElemNormalRel_rowProfile`, `isNormalForm_fourElemNormalRel`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

section Relabel

variable {X : Type*}

/-! ### Simultaneous row-and-column relabeling -/

/-- Simultaneous relabeling of rows and columns of a homogeneous binary relation `R : SetRel X X`
along a permutation `π : Equiv.Perm X`, defined by `(x, y) ∈ R.relabel π ↔ (π x, π y) ∈ R`. -/
def relabel (π : Equiv.Perm X) (R : SetRel X X) : SetRel X X :=
  {p | (π p.1, π p.2) ∈ R}

/-- Definitional expansion of `relabel`. -/
lemma relabel_def (π : Equiv.Perm X) (R : SetRel X X) :
    relabel π R = {p | (π p.1, π p.2) ∈ R} := rfl

/-- Pointwise membership characterization of `relabel`. -/
@[scoped simp, grind =] theorem mem_relabel_iff {π : Equiv.Perm X} {R : SetRel X X} {x y : X} :
    (x, y) ∈ relabel π R ↔ (π x, π y) ∈ R := Iff.rfl

/-- Relabeling along the identity equivalence `Equiv.refl X` leaves `R` unchanged. -/
@[scoped simp] theorem relabel_refl (R : SetRel X X) : relabel (Equiv.refl X) R = R := rfl

/-- Relabeling along `1 : Equiv.Perm X` leaves `R` unchanged. -/
@[scoped simp] theorem relabel_one (R : SetRel X X) : relabel 1 R = R := rfl

/-- Iterated relabeling along `π₁` then `π₂` equals relabeling along `π₂.trans π₁`. -/
theorem relabel_trans (π₁ π₂ : Equiv.Perm X) (R : SetRel X X) :
    relabel π₂ (relabel π₁ R) = relabel (π₂.trans π₁) R := rfl

/-- Iterated relabeling along `π₁` then `π₂` equals relabeling along `π₁ * π₂`. -/
theorem relabel_mul (π₁ π₂ : Equiv.Perm X) (R : SetRel X X) :
    relabel π₂ (relabel π₁ R) = relabel (π₁ * π₂) R := rfl

/-- Relabeling along `π.symm` followed by `π` cancels to the original relation `R`. -/
@[scoped simp] theorem relabel_symm_relabel (π : Equiv.Perm X) (R : SetRel X X) :
    relabel π (relabel π.symm R) = R := by
  ext ⟨x, y⟩
  simp

/-- Relabeling along `π` followed by `π.symm` cancels to the original relation `R`. -/
@[scoped simp] theorem relabel_relabel_symm (π : Equiv.Perm X) (R : SetRel X X) :
    relabel π.symm (relabel π R) = R := by
  ext ⟨x, y⟩
  simp

/-- Simultaneous relabeling along a permutation `π` is injective on `SetRel X X`. -/
theorem relabel_injective (π : Equiv.Perm X) : Function.Injective (relabel π) :=
  Function.LeftInverse.injective (relabel_relabel_symm π)

/-- Simultaneous relabeling commutes with relational converse `SetRel.inv`. -/
@[scoped simp] theorem relabel_inv (π : Equiv.Perm X) (R : SetRel X X) :
    (relabel π R).inv = relabel π R.inv := rfl

/-- Simultaneous relabeling preserves the empty relation. -/
@[scoped simp] theorem relabel_empty (π : Equiv.Perm X) : relabel π (∅ : SetRel X X) = ∅ := rfl

/-- Simultaneous relabeling preserves the universal relation. -/
@[scoped simp] theorem relabel_univ (π : Equiv.Perm X) :
    relabel π (.univ : SetRel X X) = Set.univ := rfl

/-- A relabeled relation is empty if and only if the original relation is empty. -/
@[scoped simp] theorem relabel_eq_empty_iff {π : Equiv.Perm X} {R : SetRel X X} :
    relabel π R = ∅ ↔ R = ∅ := by
  rw [← relabel_empty π]
  exact (relabel_injective π).eq_iff

/-- A relabeled relation equals `Set.univ` if and only if the original relation equals `Set.univ`.
-/
@[scoped simp] theorem relabel_eq_univ_iff {π : Equiv.Perm X} {R : SetRel X X} :
    relabel π R = Set.univ ↔ R = Set.univ := by
  rw [← relabel_univ π]
  exact (relabel_injective π).eq_iff

/-- Simultaneous relabeling preserves nonemptiness of a binary relation. -/
@[scoped simp] theorem nonempty_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).Nonempty ↔ R.Nonempty := by
  simp only [Set.nonempty_iff_ne_empty, ne_eq, relabel_eq_empty_iff]

/-- Incomparability in `R.relabel π` at `(x, y)` coincides with incomparability in `R` at
`(π x, π y)`. -/
@[scoped simp high] theorem incomp_relabel {π : Equiv.Perm X} {R : SetRel X X} {x y : X} :
    Incomp (relabel π R) x y ↔ Incomp R (π x) (π y) := by
  simp only [incomp_iff, mem_relabel_iff]

/-! ### Simultaneous-permutation invariance of the twenty-four elementary properties -/

private lemma iff_of_relabel_imp {P : SetRel X X → Prop}
    (h : ∀ {σ : Equiv.Perm X} {S : SetRel X X}, P S → P (relabel σ S))
    {π : Equiv.Perm X} {R : SetRel X X} :
    P (relabel π R) ↔ P R :=
  ⟨fun hπ ↦ relabel_relabel_symm π R ▸ h (σ := π.symm) hπ, h (σ := π)⟩

/-- `R.relabel π` is reflexive if and only if `R` is reflexive. -/
@[scoped simp high] theorem isRefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsRefl ↔ R.IsRefl :=
  iff_of_relabel_imp fun {σ} {_} h ↦
    isRefl_iff.mpr fun x ↦ mem_relabel_iff.mpr (isRefl_iff.mp h (σ x))

/-- `R.relabel π` is irreflexive if and only if `R` is irreflexive. -/
@[scoped simp high] theorem isIrrefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsIrrefl ↔ R.IsIrrefl :=
  iff_of_relabel_imp fun {σ} {_} h ↦
    isIrrefl_iff.mpr fun x hx ↦ isIrrefl_iff.mp h (σ x) (mem_relabel_iff.mp hx)

/-- `R.relabel π` is co-reflexive if and only if `R` is co-reflexive. -/
@[scoped simp high] theorem isCorefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsCorefl (relabel π R) ↔ IsCorefl R :=
  iff_of_relabel_imp fun {σ} {_} h ↦
    isCorefl_iff.mpr fun _ _ hxy ↦ σ.injective (isCorefl_iff.mp h (mem_relabel_iff.mp hxy))

/-- `R.relabel π` is left quasi-reflexive if and only if `R` is left quasi-reflexive. -/
@[scoped simp high] theorem isLeftQuasiRefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsLeftQuasiRefl (relabel π R) ↔ IsLeftQuasiRefl R :=
  iff_of_relabel_imp fun h ↦ isLeftQuasiRefl_iff.mpr fun _ _ hxy ↦
    mem_relabel_iff.mpr (isLeftQuasiRefl_iff.mp h (mem_relabel_iff.mp hxy))

/-- `R.relabel π` is right quasi-reflexive if and only if `R` is right quasi-reflexive. -/
@[scoped simp high] theorem isRightQuasiRefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsRightQuasiRefl (relabel π R) ↔ IsRightQuasiRefl R :=
  iff_of_relabel_imp fun h ↦ isRightQuasiRefl_iff.mpr fun _ _ hxy ↦
    mem_relabel_iff.mpr (isRightQuasiRefl_iff.mp h (mem_relabel_iff.mp hxy))

/-- `R.relabel π` is quasi-reflexive if and only if `R` is quasi-reflexive. -/
@[scoped simp high] theorem isQuasiRefl_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsQuasiRefl (relabel π R) ↔ IsQuasiRefl R := by
  rw [isQuasiRefl_iff, isQuasiRefl_iff, isLeftQuasiRefl_relabel, isRightQuasiRefl_relabel]

/-- `R.relabel π` is symmetric if and only if `R` is symmetric. -/
@[scoped simp high] theorem isSymm_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsSymm ↔ R.IsSymm :=
  iff_of_relabel_imp fun h ↦
    isSymm_iff.mpr fun _ _ hxy ↦ mem_relabel_iff.mpr (isSymm_iff.mp h (mem_relabel_iff.mp hxy))

/-- `R.relabel π` is asymmetric if and only if `R` is asymmetric. -/
@[scoped simp high] theorem isAsymm_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsAsymm (relabel π R) ↔ IsAsymm R :=
  iff_of_relabel_imp fun h ↦ isAsymm_iff.mpr fun _ _ hxy hyx ↦
    isAsymm_iff.mp h (mem_relabel_iff.mp hxy) (mem_relabel_iff.mp hyx)

/-- `R.relabel π` is anti-symmetric if and only if `R` is anti-symmetric. -/
@[scoped simp high] theorem isAntisymm_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsAntisymm (relabel π R) ↔ IsAntisymm R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isAntisymm_iff_eq.mpr fun _ _ hxy hyx ↦
    σ.injective (isAntisymm_iff_eq.mp h (mem_relabel_iff.mp hxy) (mem_relabel_iff.mp hyx))

/-- `R.relabel π` is semi-connex if and only if `R` is semi-connex. -/
@[scoped simp high] theorem isSemiConnex_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsSemiConnex (relabel π R) ↔ IsSemiConnex R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isSemiConnex_iff.mpr fun x y ↦
    (isSemiConnex_iff.mp h (σ x) (σ y)).imp mem_relabel_iff.mpr
      (Or.imp mem_relabel_iff.mpr fun hxy ↦ σ.injective hxy)

/-- `R.relabel π` is connex if and only if `R` is connex. -/
@[scoped simp high] theorem isConnex_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsConnex (relabel π R) ↔ IsConnex R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isConnex_iff.mpr fun x y ↦
    (isConnex_iff.mp h (σ x) (σ y)).imp mem_relabel_iff.mpr mem_relabel_iff.mpr

/-- `R.relabel π` is transitive if and only if `R` is transitive. -/
@[scoped simp high] theorem isTrans_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsTrans ↔ R.IsTrans :=
  iff_of_relabel_imp fun h ↦ isTrans_iff.mpr fun _ _ _ hxy hyz ↦
    mem_relabel_iff.mpr (isTrans_iff.mp h (mem_relabel_iff.mp hxy) (mem_relabel_iff.mp hyz))

/-- `R.relabel π` is anti-transitive if and only if `R` is anti-transitive. -/
@[scoped simp high] theorem isAntiTrans_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsAntiTrans (relabel π R) ↔ IsAntiTrans R :=
  iff_of_relabel_imp fun h ↦ isAntiTrans_iff.mpr fun _ _ _ hxy hyz hxz ↦
    isAntiTrans_iff.mp h (mem_relabel_iff.mp hxy) (mem_relabel_iff.mp hyz) (mem_relabel_iff.mp hxz)

/-- `R.relabel π` is quasi-transitive if and only if `R` is quasi-transitive. -/
@[scoped simp high] theorem isQuasiTrans_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsQuasiTrans (relabel π R) ↔ IsQuasiTrans R :=
  iff_of_relabel_imp fun h ↦ isQuasiTrans_iff.mpr fun _ _ _ hxy hyx hyz hzy ↦
    let ⟨hxz, hzx⟩ := isQuasiTrans_iff.mp h
      (mem_relabel_iff.mp hxy) (mt mem_relabel_iff.mpr hyx)
      (mem_relabel_iff.mp hyz) (mt mem_relabel_iff.mpr hzy)
    ⟨mem_relabel_iff.mpr hxz, mt mem_relabel_iff.mp hzx⟩

/-- `R.relabel π` is right Euclidean if and only if `R` is right Euclidean. -/
@[scoped simp high] theorem isEuclidean_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsEuclidean ↔ R.IsEuclidean :=
  iff_of_relabel_imp fun h ↦ isEuclidean_iff.mpr fun _ _ _ hwv hwu ↦
    mem_relabel_iff.mpr (isEuclidean_iff.mp h (mem_relabel_iff.mp hwv) (mem_relabel_iff.mp hwu))

/-- `R.relabel π` is left Euclidean if and only if `R` is left Euclidean. -/
@[scoped simp high] theorem isLeftEuclidean_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsLeftEuclidean (relabel π R) ↔ IsLeftEuclidean R := by
  rw [← isEuclidean_inv, relabel_inv, isEuclidean_relabel, isEuclidean_inv]

/-- `R.relabel π` satisfies the first semi-order property if and only if `R` does. -/
@[scoped simp high] theorem isSemiOrd1_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsSemiOrd1 (relabel π R) ↔ IsSemiOrd1 R :=
  iff_of_relabel_imp fun h ↦ isSemiOrd1_iff_incomp.mpr fun _ _ _ _ hwx hxy hyz ↦
    mem_relabel_iff.mpr (isSemiOrd1_iff_incomp.mp h
      (mem_relabel_iff.mp hwx) (incomp_relabel.mp hxy) (mem_relabel_iff.mp hyz))

/-- `R.relabel π` satisfies the second semi-order property if and only if `R` does. -/
@[scoped simp high] theorem isSemiOrd2_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsSemiOrd2 (relabel π R) ↔ IsSemiOrd2 R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isSemiOrd2_iff_not_incomp.mpr fun w _ _ _ hxy hyz ↦ by
    simpa only [incomp_relabel] using
      isSemiOrd2_iff_not_incomp.mp h (w := σ w) (mem_relabel_iff.mp hxy) (mem_relabel_iff.mp hyz)

/-- `R.relabel π` is right serial if and only if `R` is right serial. -/
@[scoped simp high] theorem isSerial_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    (relabel π R).IsSerial ↔ R.IsSerial :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isSerial_iff.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := isSerial_iff.mp h (σ x)
    exact ⟨σ.symm y, by simpa only [mem_relabel_iff, Equiv.apply_symm_apply] using hy⟩

/-- `R.relabel π` is left serial if and only if `R` is left serial. -/
@[scoped simp high] theorem isLeftSerial_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsLeftSerial (relabel π R) ↔ IsLeftSerial R := by
  rw [← isSerial_inv, relabel_inv, isSerial_relabel, isSerial_inv]

/-- `R.relabel π` is dense if and only if `R` is dense. -/
@[scoped simp high] theorem isDense_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsDense (relabel π R) ↔ IsDense R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isDense_iff_exists.mpr fun x z hxz ↦ by
    obtain ⟨y, hxy, hyz⟩ := isDense_iff_exists.mp h (mem_relabel_iff.mp hxz)
    exact ⟨σ.symm y, by simpa only [mem_relabel_iff, Equiv.apply_symm_apply] using hxy,
      by simpa only [mem_relabel_iff, Equiv.apply_symm_apply] using hyz⟩

/-- `R.relabel π` is incomparability-transitive if and only if `R` is incomparability-transitive. -/
@[scoped simp high] theorem isIncompTrans_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsIncompTrans (relabel π R) ↔ IsIncompTrans R :=
  iff_of_relabel_imp fun h ↦ isIncompTrans_iff_incomp.mpr fun _ _ _ hxy hyz ↦
    incomp_relabel.mpr (isIncompTrans_iff_incomp.mp h
      (incomp_relabel.mp hxy) (incomp_relabel.mp hyz))

/-- `R.relabel π` is left unique if and only if `R` is left unique. -/
@[scoped simp high] theorem isLeftUnique_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsLeftUnique (relabel π R) ↔ IsLeftUnique R :=
  iff_of_relabel_imp fun {σ} {_} h ↦ isLeftUnique_iff.mpr fun _ _ _ hx₁ hx₂ ↦
    σ.injective (isLeftUnique_iff.mp h (mem_relabel_iff.mp hx₁) (mem_relabel_iff.mp hx₂))

/-- `R.relabel π` is right unique if and only if `R` is right unique. -/
@[scoped simp high] theorem isRightUnique_relabel {π : Equiv.Perm X} {R : SetRel X X} :
    IsRightUnique (relabel π R) ↔ IsRightUnique R := by
  rw [← isLeftUnique_inv, relabel_inv, isLeftUnique_relabel, isLeftUnique_inv]

end Relabel

section RowProfile

/-! ### Off-diagonal out-degree, diagonal bit, and lexicographic row profile -/

section DiagBit

variable {X : Type*}

/-- Diagonal membership indicator $d_i \in \{\mathrm{false}, \mathrm{true}\}$ of row `i` in
`R : SetRel X X`, equal to `true` if and only if `(i, i) ∈ R`. -/
noncomputable def diagBit (R : SetRel X X) (i : X) : Bool :=
  @decide ((i, i) ∈ R) (Classical.propDecidable _)

/-- Definitional expansion of `diagBit`. -/
lemma diagBit_def (R : SetRel X X) (i : X) :
    diagBit R i = @decide ((i, i) ∈ R) (Classical.propDecidable _) := rfl

/-- `R.diagBit i` equals `true` if and only if `(i, i) ∈ R`. -/
@[scoped simp, grind =] theorem diagBit_eq_true_iff {R : SetRel X X} {i : X} :
    diagBit R i = true ↔ (i, i) ∈ R :=
  @decide_eq_true_iff ((i, i) ∈ R) (Classical.propDecidable _)

/-- `R.diagBit i` equals `false` if and only if `(i, i) ∉ R`. -/
@[scoped simp, grind =] theorem diagBit_eq_false_iff {R : SetRel X X} {i : X} :
    diagBit R i = false ↔ (i, i) ∉ R :=
  @decide_eq_false_iff_not ((i, i) ∈ R) (Classical.propDecidable _)

/-- Computable formula for `diagBit` when membership in `R` is decidable. -/
theorem diagBit_eq_decide (R : SetRel X X) [DecidableRel (· ~[R] ·)] (i : X) :
    diagBit R i = decide ((i, i) ∈ R) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- Equivariance of `diagBit` under simultaneous row-and-column relabeling. -/
@[scoped simp] theorem diagBit_relabel (π : Equiv.Perm X) (R : SetRel X X) (i : X) :
    diagBit (relabel π R) i = diagBit R (π i) :=
  Bool.eq_iff_iff.mpr (by simp)

end DiagBit

section FiniteProfile

/-- Off-diagonal out-degree $c_i = |\{j \in X \mid j \neq i \land (i, j) \in R\}|$ of row `i` in a
binary relation `R : SetRel X X` on a finite carrier `X`. -/
noncomputable def offDiagOutDeg {X : Type*} [Finite X] (R : SetRel X X) (i : X) : ℕ :=
  (Set.toFinite {j : X | j ≠ i ∧ (i, j) ∈ R}).toFinset.card

/-- Definitional expansion of `offDiagOutDeg`. -/
lemma offDiagOutDeg_def {X : Type*} [Finite X] (R : SetRel X X) (i : X) :
    offDiagOutDeg R i = (Set.toFinite {j : X | j ≠ i ∧ (i, j) ∈ R}).toFinset.card := rfl

/-- `Set.ncard` characterization of `offDiagOutDeg` on a finite carrier. -/
lemma offDiagOutDeg_eq_ncard {X : Type*} [Finite X] (R : SetRel X X) (i : X) :
    offDiagOutDeg R i = {j : X | j ≠ i ∧ (i, j) ∈ R}.ncard :=
  (Set.ncard_eq_toFinset_card {j : X | j ≠ i ∧ (i, j) ∈ R}
    (Set.toFinite {j : X | j ≠ i ∧ (i, j) ∈ R})).symm

/-- Equivariance of `offDiagOutDeg` under simultaneous row-and-column relabeling. -/
@[scoped simp] theorem offDiagOutDeg_relabel {X : Type*} [Finite X] (π : Equiv.Perm X)
    (R : SetRel X X) (i : X) :
    offDiagOutDeg (relabel π R) i = offDiagOutDeg R (π i) := by
  rw [offDiagOutDeg_eq_ncard, offDiagOutDeg_eq_ncard, ← Set.ncard_image_of_injective _ π.injective]
  congr 1
  ext k
  refine ⟨fun ⟨j, ⟨hne, hmem⟩, hπ⟩ ↦ ?_, fun ⟨hne, hmem⟩ ↦ ?_⟩
  · subst hπ
    exact ⟨π.injective.ne hne, hmem⟩
  · exact ⟨π.symm k, ⟨fun h ↦ hne (by simp [← h]), by simpa using hmem⟩, π.apply_symm_apply k⟩

/-- Lexicographic row profile $\langle c_i, d_i \rangle \in \mathbb{N} \times_{\mathrm{lex}}
\mathrm{Bool}$ of row `i` in `R : SetRel X X`, combining `R.offDiagOutDeg i` and `R.diagBit i`. -/
noncomputable def rowProfile {X : Type*} [Finite X] (R : SetRel X X) (i : X) : ℕ ×ₗ Bool :=
  toLex (offDiagOutDeg R i, diagBit R i)

/-- Definitional expansion of `rowProfile`. -/
lemma rowProfile_def {X : Type*} [Finite X] (R : SetRel X X) (i : X) :
    rowProfile R i = toLex (offDiagOutDeg R i, diagBit R i) := rfl

/-- Underlying pair of `rowProfile` under `ofLex`. -/
@[scoped simp, grind =] theorem ofLex_rowProfile {X : Type*} [Finite X] (R : SetRel X X) (i : X) :
    ofLex (rowProfile R i) = (offDiagOutDeg R i, diagBit R i) := rfl

/-- Explicit lexicographic comparison of two row profiles in `R : SetRel X X`. -/
theorem rowProfile_le_rowProfile_iff {X : Type*} [Finite X] {R : SetRel X X} {i j : X} :
    rowProfile R i ≤ rowProfile R j ↔
      offDiagOutDeg R i < offDiagOutDeg R j ∨
        offDiagOutDeg R i = offDiagOutDeg R j ∧ ((i, i) ∈ R → (j, j) ∈ R) := by
  rw [rowProfile_def, rowProfile_def, Prod.Lex.toLex_le_toLex]
  simp only [Bool.le_iff_imp, diagBit_eq_true_iff]

/-- Simultaneous row-and-column relabeling permutes row profiles by precomposition with `π`. -/
@[scoped simp] theorem rowProfile_relabel {X : Type*} [Finite X] (π : Equiv.Perm X) (R : SetRel X X)
    (i : X) :
    rowProfile (relabel π R) i = rowProfile R (π i) := by
  rw [rowProfile_def, rowProfile_def, offDiagOutDeg_relabel, diagBit_relabel]

/-- Function-level equivariance of `rowProfile` under `relabel`. -/
theorem rowProfile_relabel_eq_comp {X : Type*} [Finite X] (π : Equiv.Perm X) (R : SetRel X X) :
    rowProfile (relabel π R) = rowProfile R ∘ π :=
  funext (rowProfile_relabel π R)

end FiniteProfile

section FintypeProfile

variable {X : Type*} [Fintype X]

/-- Computable `Finset.filter` formula for `offDiagOutDeg` when equality on `X` and
membership in `R` are decidable. -/
theorem offDiagOutDeg_eq_card_filter (R : SetRel X X) [DecidableEq X] [DecidableRel (· ~[R] ·)]
    (i : X) :
    offDiagOutDeg R i = (Finset.univ.filter fun j : X ↦ j ≠ i ∧ (i, j) ∈ R).card := by
  rw [offDiagOutDeg_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- Every row's off-diagonal out-degree is strictly bounded above by `Fintype.card X`. -/
theorem offDiagOutDeg_lt_card (R : SetRel X X) (i : X) :
    offDiagOutDeg R i < Fintype.card X := by
  classical
  rw [offDiagOutDeg_eq_card_filter, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, fun h ↦ h.1 rfl⟩)

/-- Computable formula for `rowProfile` when equality on `X` and membership in `R` are
decidable. -/
theorem rowProfile_eq_toLex_filter (R : SetRel X X) [DecidableEq X] [DecidableRel (· ~[R] ·)]
    (i : X) :
    rowProfile R i =
      toLex ((Finset.univ.filter fun j : X ↦ j ≠ i ∧ (i, j) ∈ R).card, decide ((i, i) ∈ R)) := by
  rw [rowProfile_def, offDiagOutDeg_eq_card_filter, diagBit_eq_decide]

end FintypeProfile

end RowProfile

section NormalForm

/-! ### Lexicographic normal form on `Fin n` and pruning completeness -/

/-- A binary relation `R : SetRel (Fin n) (Fin n)` is in *normal form* if its row profiles
`R.rowProfile : Fin n → ℕ ×ₗ Bool` are monotone (lexicographically non-decreasing):
`i ≤ j → R.rowProfile i ≤ R.rowProfile j`. -/
def IsNormalForm {n : ℕ} (R : SetRel (Fin n) (Fin n)) : Prop :=
  Monotone (rowProfile R)

/-- Definitional expansion of `IsNormalForm`. -/
lemma isNormalForm_def {n : ℕ} (R : SetRel (Fin n) (Fin n)) :
    IsNormalForm R = Monotone (rowProfile R) := rfl

/-- Unfolding characterization of `IsNormalForm`: row profiles satisfy
$\langle c_i, d_i \rangle \le_{\mathrm{lex}} \langle c_j, d_j \rangle$ whenever $i \le j$. -/
@[scoped simp, grind =] theorem isNormalForm_iff {n : ℕ} {R : SetRel (Fin n) (Fin n)} :
    IsNormalForm R ↔ ∀ ⦃i j : Fin n⦄, i ≤ j → rowProfile R i ≤ rowProfile R j := Iff.rfl

/-- Successive-row chain characterization $\langle c_0, d_0 \rangle \le_{\mathrm{lex}} \dots
\le_{\mathrm{lex}} \langle c_n, d_n \rangle$ of `IsNormalForm` on `Fin (n + 1)`. -/
theorem isNormalForm_iff_castSucc_le_succ {n : ℕ} {R : SetRel (Fin (n + 1)) (Fin (n + 1))} :
    IsNormalForm R ↔ ∀ k : Fin n, rowProfile R k.castSucc ≤ rowProfile R k.succ := by
  rw [isNormalForm_def, Fin.monotone_iff_le_succ]

/-- Every binary relation on a subsingleton `Fin n` (`n ≤ 1`) is automatically in normal form. -/
theorem isNormalForm_of_subsingleton {n : ℕ} [Subsingleton (Fin n)] (R : SetRel (Fin n) (Fin n)) :
    IsNormalForm R :=
  Subsingleton.monotone (rowProfile R)

/-- The empty binary relation on `Fin n` is in normal form. -/
theorem isNormalForm_empty (n : ℕ) : IsNormalForm (∅ : SetRel (Fin n) (Fin n)) := by
  intro i j _
  have hdeg (k : Fin n) : offDiagOutDeg (∅ : SetRel (Fin n) (Fin n)) k = 0 := by
    simp [offDiagOutDeg_def]
  have hbit (k : Fin n) : diagBit (∅ : SetRel (Fin n) (Fin n)) k = false := by
    simp
  simp [rowProfile_def, hdeg, hbit]

/-- The universal binary relation on `Fin n` is in normal form. -/
theorem isNormalForm_univ (n : ℕ) : IsNormalForm (.univ : SetRel (Fin n) (Fin n)) := by
  intro i j _
  have hdeg (k : Fin n) : offDiagOutDeg (.univ : SetRel (Fin n) (Fin n)) k = n - 1 := by
    rw [offDiagOutDeg_eq_card_filter]
    simp [Finset.filter_ne']
  have hbit (k : Fin n) : diagBit (.univ : SetRel (Fin n) (Fin n)) k = true := by
    simp
  simp [rowProfile_def, hdeg, hbit]

/-- Simultaneously permuting rows and columns of `R : SetRel (Fin n) (Fin n)` by the stable
row-sorting permutation `Tuple.sort R.rowProfile` converts `R` into normal form. -/
theorem isNormalForm_relabel_sort {n : ℕ} (R : SetRel (Fin n) (Fin n)) :
    IsNormalForm (relabel (Tuple.sort (rowProfile R)) R) := by
  rw [isNormalForm_def, rowProfile_relabel_eq_comp]
  exact Tuple.monotone_sort (rowProfile R)

/-- Every binary relation on `Fin n` can be converted into normal form by applying a permutation
simultaneously to its rows and columns. -/
theorem exists_perm_isNormalForm {n : ℕ} (R : SetRel (Fin n) (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), IsNormalForm (relabel π R) :=
  ⟨Tuple.sort (rowProfile R), isNormalForm_relabel_sort R⟩

/-- Pruning completeness for universal relation laws: any predicate
`P : SetRel (Fin n) (Fin n) → Prop` invariant under simultaneous row-and-column relabeling holds
for all binary relations on `Fin n` if and only if it holds for all relations in normal form. -/
theorem forall_iff_forall_isNormalForm {n : ℕ} {P : SetRel (Fin n) (Fin n) → Prop}
    (hP : ∀ (π : Equiv.Perm (Fin n)) (R : SetRel (Fin n) (Fin n)), P (relabel π R) ↔ P R) :
    (∀ R : SetRel (Fin n) (Fin n), P R) ↔
      ∀ R : SetRel (Fin n) (Fin n), IsNormalForm R → P R := by
  refine ⟨fun h R ↦ imp_intro (h R), fun h R ↦ ?_⟩
  obtain ⟨π, hπ⟩ := exists_perm_isNormalForm R
  exact (hP π R).mp (h (relabel π R) hπ)

/-- Pruning completeness for existential relation searches: any predicate
`P : SetRel (Fin n) (Fin n) → Prop` invariant under simultaneous row-and-column relabeling is
satisfiable on `Fin n` if and only if it is satisfied by some relation in normal form. -/
theorem exists_iff_exists_isNormalForm {n : ℕ} {P : SetRel (Fin n) (Fin n) → Prop}
    (hP : ∀ (π : Equiv.Perm (Fin n)) (R : SetRel (Fin n) (Fin n)), P (relabel π R) ↔ P R) :
    (∃ R : SetRel (Fin n) (Fin n), P R) ↔
      ∃ R : SetRel (Fin n) (Fin n), IsNormalForm R ∧ P R := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_perm_isNormalForm R
    exact ⟨relabel π R, hπ, (hP π R).mpr hR⟩
  · rintro ⟨R, -, hR⟩
    exact ⟨R, hR⟩

/-- Searching for right Euclidean non-transitive binary relations on `Fin n` reduces completely to
relations in normal form. -/
theorem exists_isEuclidean_not_isTrans_iff_isNormalForm {n : ℕ} :
    (∃ R : SetRel (Fin n) (Fin n), R.IsEuclidean ∧ ¬ R.IsTrans) ↔
      ∃ R : SetRel (Fin n) (Fin n), IsNormalForm R ∧ R.IsEuclidean ∧ ¬ R.IsTrans := by
  simpa only [and_assoc] using exists_iff_exists_isNormalForm (n := n)
    (P := fun R ↦ R.IsEuclidean ∧ ¬ R.IsTrans) (fun π R ↦ by simp)

end NormalForm

section FourElementExample

/-! ### Worked four-element example and its normal form -/

/-- Boolean $4 \times 4$ adjacency array of the example binary relation on `Fin 4`
($a = 0$, $b = 1$, $c = 2$, $d = 3$): row $0$ is $(1, 1, 1, 1)$, row $1$ is $(0, 1, 1, 0)$, row $2$
is $(1, 0, 0, 1)$, and row $3$ is $(1, 0, 1, 0)$. -/
def fourElemExampleArray (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, _ => true
  | 1, 1 | 1, 2 => true
  | 2, 0 | 2, 3 => true
  | 3, 0 | 3, 2 => true
  | _, _ => false

/-- The worked $4$-element example binary relation on `Fin 4` ($a = 0$, $b = 1$, $c = 2$, $d = 3$)
determined by `fourElemExampleArray`. -/
def fourElemExampleRel : SetRel (Fin 4) (Fin 4) :=
  {p | fourElemExampleArray p.1 p.2 = true}

/-- Decidability of membership in `fourElemExampleRel`. -/
scoped instance instDecidableRelFourElemExampleRel : DecidableRel (· ~[fourElemExampleRel] ·) :=
  fun i j ↦ inferInstanceAs (Decidable (fourElemExampleArray i j = true))

/-- Exact evaluation of the four row profiles of `fourElemExampleRel`:
$\langle 3, \mathrm{true} \rangle$, $\langle 1, \mathrm{true} \rangle$,
$\langle 2, \mathrm{false} \rangle$, and $\langle 2, \mathrm{false} \rangle$. -/
theorem fourElemExampleRel_rowProfile :
    rowProfile fourElemExampleRel =
      ![toLex (3, true), toLex (1, true), toLex (2, false), toLex (2, false)] := by
  have h : ∀ i : Fin 4,
      toLex ((Finset.univ.filter fun j : Fin 4 ↦ j ≠ i ∧ (i, j) ∈ fourElemExampleRel).card,
        decide ((i, i) ∈ fourElemExampleRel)) =
        ![toLex (3, true), toLex (1, true), toLex (2, false), toLex (2, false)] i := by
    decide
  exact funext fun i ↦ (rowProfile_eq_toLex_filter fourElemExampleRel i).trans (h i)

/-- `fourElemExampleRel` is not in normal form prior to sorting, since row $0$ has profile
$\langle 3, \mathrm{true} \rangle$ while row $1$ has strictly smaller profile
$\langle 1, \mathrm{true} \rangle$. -/
theorem not_isNormalForm_fourElemExampleRel : ¬ IsNormalForm fourElemExampleRel := by
  intro h
  have h01 : rowProfile fourElemExampleRel 0 ≤ rowProfile fourElemExampleRel 1 :=
    h (Fin.zero_le 1)
  rw [fourElemExampleRel_rowProfile] at h01
  exact absurd h01 (by decide)

/-- The cyclic permutation $(0, 1, 2, 3) \mapsto (1, 2, 3, 0)$ reordering $(a, b, c, d)$ into
$(b, c, d, a)$. -/
def fourElemSortPerm : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- The canonical stable row-sorting permutation `Tuple.sort` of `fourElemExampleRel` is
precisely `fourElemSortPerm`. -/
theorem sort_rowProfile_fourElemExampleRel :
    Tuple.sort (rowProfile fourElemExampleRel) = fourElemSortPerm := by
  have hstab : ∀ ⦃i j : Fin 4⦄, i ≤ j →
      ![toLex (3, true), toLex (1, true), toLex (2, false), toLex (2, false)]
        (fourElemSortPerm i) =
      ![toLex (3, true), toLex (1, true), toLex (2, false), toLex (2, false)]
        (fourElemSortPerm j) →
      fourElemSortPerm i ≤ fourElemSortPerm j := by
    decide
  symm
  rw [Tuple.eq_sort_iff, fourElemExampleRel_rowProfile]
  exact ⟨by decide, hstab⟩

/-- Boolean $4 \times 4$ adjacency array of the normal-form relation on `Fin 4` (rows ordered as
$b, c, d, a$): row $0$ is $(1, 1, 0, 0)$, row $1$ is $(0, 0, 1, 1)$, row $2$ is $(0, 1, 0, 1)$, and
row $3$ is $(1, 1, 1, 1)$. -/
def fourElemNormalArray (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 0 | 0, 1 => true
  | 1, 2 | 1, 3 => true
  | 2, 1 | 2, 3 => true
  | 3, _ => true
  | _, _ => false

/-- The normal-form binary relation on `Fin 4` determined by `fourElemNormalArray`. -/
def fourElemNormalRel : SetRel (Fin 4) (Fin 4) :=
  {p | fourElemNormalArray p.1 p.2 = true}

/-- Decidability of membership in `fourElemNormalRel`. -/
scoped instance instDecidableRelFourElemNormalRel : DecidableRel (· ~[fourElemNormalRel] ·) :=
  fun i j ↦ inferInstanceAs (Decidable (fourElemNormalArray i j = true))

/-- Simultaneously permuting rows and columns of `fourElemExampleRel` by
`fourElemSortPerm` yields `fourElemNormalRel`. -/
theorem relabel_fourElemExampleRel :
    relabel fourElemSortPerm fourElemExampleRel = fourElemNormalRel := by
  have h : ∀ i j : Fin 4,
      fourElemExampleArray (fourElemSortPerm i) (fourElemSortPerm j) = true ↔
        fourElemNormalArray i j = true := by
    decide
  ext ⟨i, j⟩
  exact h i j

/-- Exact evaluation of the four sorted row profiles of `fourElemNormalRel`:
$\langle 1, \mathrm{true} \rangle$, $\langle 2, \mathrm{false} \rangle$,
$\langle 2, \mathrm{false} \rangle$, and $\langle 3, \mathrm{true} \rangle$. -/
theorem fourElemNormalRel_rowProfile :
    rowProfile fourElemNormalRel =
      ![toLex (1, true), toLex (2, false), toLex (2, false), toLex (3, true)] := by
  have h : ∀ i : Fin 4,
      ![toLex (3, true), toLex (1, true), toLex (2, false), toLex (2, false)]
        (fourElemSortPerm i) =
        ![toLex (1, true), toLex (2, false), toLex (2, false), toLex (3, true)] i := by
    decide
  funext i
  rw [← relabel_fourElemExampleRel, rowProfile_relabel, fourElemExampleRel_rowProfile]
  exact h i

/-- The relabeled relation `fourElemNormalRel` is in lexicographic normal form. -/
theorem isNormalForm_fourElemNormalRel : IsNormalForm fourElemNormalRel := by
  rw [← relabel_fourElemExampleRel, ← sort_rowProfile_fourElemExampleRel]
  exact isNormalForm_relabel_sort fourElemExampleRel

end FourElementExample

end Papers.arxiv_1806_05036
