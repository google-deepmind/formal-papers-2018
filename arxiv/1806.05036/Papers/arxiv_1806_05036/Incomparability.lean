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

public import Papers.arxiv_1806_05036.Euclidean

/-!
# Laws on Quasi-Transitivity and Incomparability-Transitivity

This module formalizes Subsections 4.6 and 4.8 of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`),
working directly on Mathlib's homogeneous binary relation carrier `SetRel X X`:

- **Quasi-transitivity** (Subsection 4.6): Sen's decomposition of a homogeneous binary relation into
  its symmetric part `SetRel.symmetrize` and strict part `strictPart`, the characterization
  of `IsQuasiTrans` as a disjoint union of a symmetric relation and a transitive relation,
  non-uniqueness of the symmetric-transitive decomposition on nonempty equivalence relations,
  minimality (`IsLeast`) of `strictPart` among transitive parts of disjoint decompositions,
  quasi-transitivity of symmetric and transitive relations, promotion of anti-symmetric or
  asymmetric quasi-transitive relations to `SetRel.IsTrans`, transitivity and quasi-transitivity of
  semi-orders together with quasi-transitivity of the induced weak preference
  `weakPrefOfSemiOrder`, and promotion of quasi-transitivity to symmetry under paired
  uniqueness and seriality.
- **Incomparability-transitivity** (Subsection 4.8): implication from `IsIncompTrans` to
  `IsSemiOrd2`, incomparability-transitivity and the second semi-order property for
  semi-connex and connex relations, sufficiency of paired Euclideanness, seriality, transitivity,
  and the first semi-order property for `IsIncompTrans`, universal comparability of looped
  elements and equivalence with `IsConnex` under `SetRel.IsRefl`, consequences of paired
  Euclideanness and incomparability-transitivity, promotion of nonempty quasi-reflexive
  incomparability-transitive relations to reflexivity and connexity, dichotomy between
  anti-transitivity and density and left/right seriality for symmetric incomparability-transitive
  relations, necessary consequences and five-element cardinality obstructions under left or right
  uniqueness (contrasted with the four-cycle `fourCycleFin4Rel`), five-element impossibility
  under `IsLeftUnique ∧ SetRel.IsSerial` and its converse dual, and seven sufficient
  conditions promoting `IsSemiOrd2` to `IsIncompTrans` together with the corresponding
  equivalences and the three-element counterexample `incTrans14Fin3Rel`.

## Main declarations

- Quasi-transitivity decompositions and laws: `mem_symmetrize_iff`, `strictPart`,
  `strictPart_def`, `mem_strictPart_iff`, `disjoint_symmetrize_strictPart`,
  `symmetrize_union_strictPart`, `isQuasiTrans_iff_exists_disjoint_union`,
  `exists_ne_disjoint_symm_trans_decomp_of_nonempty_isEquivalenceRel`,
  `exists_ne_disjoint_symm_trans_decomp_univ`, `strictPart_subset_of_union_isSymm`,
  `isLeast_strictPart`, `isQuasiTrans_of_isSymm`, `isQuasiTrans_of_isTrans`,
  `isTrans_of_isQuasiTrans_of_isAntisymm`, `isTrans_of_isQuasiTrans_of_isAsymm`,
  `IsSemiOrder.isTrans`, `IsSemiOrder.isQuasiTrans`, `weakPrefOfSemiOrder`,
  `weakPrefOfSemiOrder_def`, `mem_weakPrefOfSemiOrder_iff`,
  `isQuasiTrans_weakPrefOfSemiOrder`,
  `isSymm_of_isQuasiTrans_of_isRightUnique_of_isLeftSerial`,
  `isSymm_of_isQuasiTrans_of_isLeftUnique_of_isSerial`.
- Incomparability-transitivity basic, Euclidean, reflexive, and symmetric laws:
  `isSemiOrd2_of_isIncompTrans`, `isIncompTrans_of_isSemiConnex`,
  `isSemiOrd2_of_isSemiConnex`, `isIncompTrans_of_isConnex`,
  `isSemiOrd2_of_isConnex`,
  `isIncompTrans_of_isLeftEuclidean_of_isLeftSerial_of_isTrans_of_isSemiOrd1`,
  `isIncompTrans_of_isEuclidean_of_isSerial_of_isTrans_of_isSemiOrd1`,
  `comparable_of_isIncompTrans_of_mem_diag`, `isIncompTrans_iff_isConnex_of_isRefl`,
  `isTrans_of_isLeftEuclidean_of_isIncompTrans`,
  `isSemiOrd1_of_isLeftEuclidean_of_isIncompTrans`,
  `isLeftSerial_or_eq_empty_of_isLeftEuclidean_of_isIncompTrans`,
  `isTrans_of_isEuclidean_of_isIncompTrans`,
  `isSemiOrd1_of_isEuclidean_of_isIncompTrans`,
  `isSerial_or_eq_empty_of_isEuclidean_of_isIncompTrans`,
  `isRefl_and_isConnex_of_nonempty_of_isQuasiRefl_of_isIncompTrans`,
  `eq_empty_or_isConnex_of_isQuasiRefl_of_isIncompTrans`,
  `isAntiTrans_or_isDense_of_isSymm_of_isIncompTrans`,
  `isLeftSerial_and_isSerial_of_nonempty_of_isSymm_of_isIncompTrans`.
- Uniqueness obstructions, five-element thresholds, and four-cycle sharpness witness:
  `isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isIncompTrans`,
  `isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isIncompTrans`,
  `isAsymm_or_isLeftSerial_of_isLeftUnique_of_isIncompTrans`,
  `eq_empty_or_not_isRightUnique_of_isLeftUnique_of_isIncompTrans`,
  `not_isAsymm_and_isLeftSerial_of_isLeftUnique_of_isIncompTrans`,
  `isEuclidean_or_isAntiTrans_of_isRightUnique_of_isIncompTrans`,
  `isAsymm_or_isQuasiTrans_of_isRightUnique_of_isIncompTrans`,
  `isAsymm_or_isSerial_of_isRightUnique_of_isIncompTrans`,
  `eq_empty_or_not_isLeftUnique_of_isRightUnique_of_isIncompTrans`,
  `not_isAsymm_and_isSerial_of_isRightUnique_of_isIncompTrans`,
  `fourCycleFin4Rel`, `fourCycleFin4Rel_def`, `mem_fourCycleFin4Rel_iff`,
  `fourCycleFin4Rel_counterexample`,
  `not_isIncompTrans_of_isLeftUnique_of_isSerial`,
  `not_isIncompTrans_of_isRightUnique_of_isLeftSerial`.
- Sufficient conditions promoting `IsSemiOrd2` to `IsIncompTrans` and counterexample:
  `isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl`,
  `isIncompTrans_of_isSemiOrd2_of_isRightQuasiRefl`,
  `isIncompTrans_of_isSemiOrd2_of_isQuasiRefl`,
  `isIncompTrans_of_isSemiOrd2_of_isSymm`,
  `isIncompTrans_of_isSemiOrd2_of_isTrans_of_isDense`,
  `isIncompTrans_of_isSemiOrd2_of_isLeftEuclidean`,
  `isIncompTrans_of_isSemiOrd2_of_isEuclidean`,
  `isIncompTrans_of_isSemiOrd2_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial`,
  `isSemiOrd2_iff_isIncompTrans_of_isLeftQuasiRefl`,
  `isSemiOrd2_iff_isIncompTrans_of_isRightQuasiRefl`,
  `isSemiOrd2_iff_isIncompTrans_of_isQuasiRefl`,
  `isSemiOrd2_iff_isIncompTrans_of_isSymm`,
  `isSemiOrd2_iff_isIncompTrans_of_isTrans_of_isDense`,
  `isSemiOrd2_iff_isIncompTrans_of_isLeftEuclidean`,
  `isSemiOrd2_iff_isIncompTrans_of_isEuclidean`,
  `isSemiOrd2_iff_isIncompTrans_of_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial`,
  `incTrans14Fin3Rel`, `incTrans14Fin3Rel_def`, `mem_incTrans14Fin3Rel_iff`,
  `incTrans14Fin3Rel_isSemiOrd2_and_not_isIncompTrans`.

## Source correspondence

- Subsection 4.6 (`\label{Quasi-transitivity}`):
  - `\label{quasiTrans 1}` (`\label{quasiTrans 1 1}`, `\label{quasiTrans 1 2}`,
    `\label{quasiTrans 1 3}`): `mem_symmetrize_iff`, `strictPart`,
    `strictPart_def`, `mem_strictPart_iff`, `disjoint_symmetrize_strictPart`,
    `symmetrize_union_strictPart`, `isQuasiTrans_iff_exists_disjoint_union`,
    `exists_ne_disjoint_symm_trans_decomp_of_nonempty_isEquivalenceRel`,
    `exists_ne_disjoint_symm_trans_decomp_univ`, `strictPart_subset_of_union_isSymm`,
    `isLeast_strictPart`.
  - `\label{quasiTrans 4}` (laws 077, 078), `\label{quasiTrans 5}` (laws 181, 182),
    `\label{quasiTrans 6}`, `\label{quasiTrans 8}` (`\label{quasiTrans 8 1}`,
    `\label{quasiTrans 8 2}`, law 244): `isQuasiTrans_of_isSymm`,
    `isQuasiTrans_of_isTrans`, `isTrans_of_isQuasiTrans_of_isAntisymm`,
    `isTrans_of_isQuasiTrans_of_isAsymm`, `IsSemiOrder.isTrans`,
    `IsSemiOrder.isQuasiTrans`, `weakPrefOfSemiOrder`,
    `weakPrefOfSemiOrder_def`, `mem_weakPrefOfSemiOrder_iff`,
    `isQuasiTrans_weakPrefOfSemiOrder`,
    `isSymm_of_isQuasiTrans_of_isRightUnique_of_isLeftSerial`,
    `isSymm_of_isQuasiTrans_of_isLeftUnique_of_isSerial`.
- Subsection 4.8 (`\label{Incomparability-transitivity}`):
  - `\label{incTrans 13}` (law 071), `\label{incTrans 1}` (laws 065, 066, 069, 070),
    `\label{incTrans 11}` (laws 253, 256), `\label{incTrans 2}` (law 167):
    `isSemiOrd2_of_isIncompTrans`, `isIncompTrans_of_isSemiConnex`,
    `isSemiOrd2_of_isSemiConnex`, `isIncompTrans_of_isConnex`,
    `isSemiOrd2_of_isConnex`,
    `isIncompTrans_of_isLeftEuclidean_of_isLeftSerial_of_isTrans_of_isSemiOrd1`,
    `isIncompTrans_of_isEuclidean_of_isSerial_of_isTrans_of_isSemiOrd1`,
    `comparable_of_isIncompTrans_of_mem_diag`, `isIncompTrans_iff_isConnex_of_isRefl`.
  - `\label{incTrans 3}` (laws 162–165, 237, 246), `\label{incTrans 6}` (law 223),
    `\label{incTrans 7}` (law 232), `\label{incTrans 8}` (law 238):
    `isTrans_of_isLeftEuclidean_of_isIncompTrans`,
    `isSemiOrd1_of_isLeftEuclidean_of_isIncompTrans`,
    `isLeftSerial_or_eq_empty_of_isLeftEuclidean_of_isIncompTrans`,
    `isTrans_of_isEuclidean_of_isIncompTrans`,
    `isSemiOrd1_of_isEuclidean_of_isIncompTrans`,
    `isSerial_or_eq_empty_of_isEuclidean_of_isIncompTrans`,
    `isRefl_and_isConnex_of_nonempty_of_isQuasiRefl_of_isIncompTrans`,
    `eq_empty_or_isConnex_of_isQuasiRefl_of_isIncompTrans`,
    `isAntiTrans_or_isDense_of_isSymm_of_isIncompTrans`,
    `isLeftSerial_and_isSerial_of_nonempty_of_isSymm_of_isIncompTrans`.
  - `\label{incTrans 9}` (laws 220–222, 228, 229, 239, 240, 247, 248) and `\label{incTrans 12}`
    (laws 200, 212): `isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isIncompTrans`,
    `isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isIncompTrans`,
    `isAsymm_or_isLeftSerial_of_isLeftUnique_of_isIncompTrans`,
    `eq_empty_or_not_isRightUnique_of_isLeftUnique_of_isIncompTrans`,
    `not_isAsymm_and_isLeftSerial_of_isLeftUnique_of_isIncompTrans`,
    `isEuclidean_or_isAntiTrans_of_isRightUnique_of_isIncompTrans`,
    `isAsymm_or_isQuasiTrans_of_isRightUnique_of_isIncompTrans`,
    `isAsymm_or_isSerial_of_isRightUnique_of_isIncompTrans`,
    `eq_empty_or_not_isLeftUnique_of_isRightUnique_of_isIncompTrans`,
    `not_isAsymm_and_isSerial_of_isRightUnique_of_isIncompTrans`,
    `not_isIncompTrans_of_isLeftUnique_of_isSerial`,
    `not_isIncompTrans_of_isRightUnique_of_isLeftSerial`,
    `fourCycleFin4Rel`, `fourCycleFin4Rel_def`, `mem_fourCycleFin4Rel_iff`,
    `fourCycleFin4Rel_counterexample`.
  - `\label{incTrans 14}` (laws 177–180, 234, 265):
    `isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl`,
    `isIncompTrans_of_isSemiOrd2_of_isRightQuasiRefl`,
    `isIncompTrans_of_isSemiOrd2_of_isQuasiRefl`,
    `isIncompTrans_of_isSemiOrd2_of_isSymm`,
    `isIncompTrans_of_isSemiOrd2_of_isTrans_of_isDense`,
    `isIncompTrans_of_isSemiOrd2_of_isLeftEuclidean`,
    `isIncompTrans_of_isSemiOrd2_of_isEuclidean`,
    `isIncompTrans_of_isSemiOrd2_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial`,
    `isSemiOrd2_iff_isIncompTrans_of_isLeftQuasiRefl`,
    `isSemiOrd2_iff_isIncompTrans_of_isRightQuasiRefl`,
    `isSemiOrd2_iff_isIncompTrans_of_isQuasiRefl`,
    `isSemiOrd2_iff_isIncompTrans_of_isSymm`,
    `isSemiOrd2_iff_isIncompTrans_of_isTrans_of_isDense`,
    `isSemiOrd2_iff_isIncompTrans_of_isLeftEuclidean`,
    `isSemiOrd2_iff_isIncompTrans_of_isEuclidean`,
    `isSemiOrd2_iff_isIncompTrans_of_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial`,
    `incTrans14Fin3Rel`, `incTrans14Fin3Rel_def`, `mem_incTrans14Fin3Rel_iff`,
    `incTrans14Fin3Rel_isSemiOrd2_and_not_isIncompTrans`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

/-! ### Subsection 4.6: Quasi-transitivity -/

section QuasiTransitivity

variable {X : Type*}

/-- Pointwise membership characterization for the symmetric part `R.symmetrize` (`R ∩ R.inv`):
`(x, y) ∈ R.symmetrize` if and only if `(x, y) ∈ R` and `(y, x) ∈ R`. -/
@[scoped simp, grind =] theorem mem_symmetrize_iff {R : SetRel X X} {x y : X} :
    (x, y) ∈ R.symmetrize ↔ (x, y) ∈ R ∧ (y, x) ∈ R := Iff.rfl

/-- Sen's asymmetric (strict preference) part `R \ R.inv` of a homogeneous binary relation
`R : SetRel X X`, consisting of all pairs `(x, y) ∈ R` with `(y, x) ∉ R`. -/
def strictPart (R : SetRel X X) : SetRel X X := R \ R.inv

/-- Definitional expansion of `strictPart`. -/
lemma strictPart_def (R : SetRel X X) : strictPart R = R \ R.inv := rfl

/-- Membership characterization for `strictPart`: `(x, y) ∈ R.strictPart` if and only if
`(x, y) ∈ R` and `(y, x) ∉ R`. -/
@[scoped simp, grind =] theorem mem_strictPart_iff {R : SetRel X X} {x y : X} :
    (x, y) ∈ strictPart R ↔ (x, y) ∈ R ∧ (y, x) ∉ R := Iff.rfl

/-- The symmetric part `R.symmetrize` and strict part `R.strictPart` of `R` are disjoint. -/
theorem disjoint_symmetrize_strictPart (R : SetRel X X) :
    Disjoint R.symmetrize (strictPart R) :=
  Set.disjoint_left.mpr fun ⟨_, _⟩ hI hP ↦ (mem_strictPart_iff.mp hP).2 (mem_symmetrize_iff.mp hI).2

/-- Every homogeneous binary relation `R` decomposes as the union `R.symmetrize ∪ R.strictPart`. -/
theorem symmetrize_union_strictPart (R : SetRel X X) :
    R.symmetrize ∪ strictPart R = R := by
  classical
  ext ⟨x, y⟩
  simp only [Set.mem_union, mem_symmetrize_iff, mem_strictPart_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hxy ↦
    if hyx : (y, x) ∈ R then .inl ⟨hxy, hyx⟩ else .inr ⟨hxy, hyx⟩⟩

private lemma isTrans_strictPart_of_isQuasiTrans {R : SetRel X X} (hQT : IsQuasiTrans R) :
    (strictPart R).IsTrans :=
  isTrans_iff.mpr fun _ _ _ hxy hyz ↦ by
    obtain ⟨hxyR, hyxR⟩ := mem_strictPart_iff.mp hxy
    obtain ⟨hyzR, hzyR⟩ := mem_strictPart_iff.mp hyz
    exact mem_strictPart_iff.mpr (isQuasiTrans_iff.mp hQT hxyR hyxR hyzR hzyR)

/-- A homogeneous binary relation `R : SetRel X X` is quasi-transitive if and only if `R` can be
written as the disjoint union `I ∪ P` of a symmetric relation `I` and a transitive relation `P`. -/
theorem isQuasiTrans_iff_exists_disjoint_union {R : SetRel X X} :
    IsQuasiTrans R ↔
      ∃ I P : SetRel X X, Disjoint I P ∧ R = I ∪ P ∧ I.IsSymm ∧ P.IsTrans := by
  refine ⟨fun hQT ↦ ⟨R.symmetrize, strictPart R, disjoint_symmetrize_strictPart R,
      (symmetrize_union_strictPart R).symm, inferInstance, isTrans_strictPart_of_isQuasiTrans hQT⟩,
    ?_⟩
  rintro ⟨I, P, hdisj, rfl, hI, hP⟩
  refine isQuasiTrans_iff.mpr fun x y z hxy hyx hyz hzy ↦ ?_
  have hnxyI : (x, y) ∉ I := fun h ↦ hyx (.inl (isSymm_iff.mp hI h))
  have hxyP : (x, y) ∈ P := hxy.resolve_left hnxyI
  have hnyzI : (y, z) ∉ I := fun h ↦ hzy (.inl (isSymm_iff.mp hI h))
  have hyzP : (y, z) ∈ P := hyz.resolve_left hnyzI
  have hxzP : (x, z) ∈ P := isTrans_iff.mp hP hxyP hyzP
  have hnxzI : (x, z) ∉ I := Set.disjoint_right.mp hdisj hxzP
  have hnzxI : (z, x) ∉ I := fun h ↦ hnxzI (isSymm_iff.mp hI h)
  have hnzx : (z, x) ∉ I ∪ P := by
    rintro (hzxI | hzxP)
    · exact hnzxI hzxI
    · exact hzy (.inr (isTrans_iff.mp hP hzxP hxyP))
  exact ⟨.inr hxzP, hnzx⟩

/-- For any nonempty equivalence relation `R : SetRel X X`, both `(R, ∅)` and `(∅, R)` are valid
disjoint decompositions of `R` into a symmetric part and a transitive part, and `(R, ∅) ≠ (∅, R)`,
witnessing that `(I, P)` in `isQuasiTrans_iff_exists_disjoint_union` is not uniquely
determined by `R`. -/
theorem exists_ne_disjoint_symm_trans_decomp_of_nonempty_isEquivalenceRel {R : SetRel X X}
    (hne : R.Nonempty) (hEq : IsEquivalenceRel R) :
    ∃ I₁ P₁ I₂ P₂ : SetRel X X,
      (I₁, P₁) ≠ (I₂, P₂) ∧
        (Disjoint I₁ P₁ ∧ R = I₁ ∪ P₁ ∧ I₁.IsSymm ∧ P₁.IsTrans) ∧
        (Disjoint I₂ P₂ ∧ R = I₂ ∪ P₂ ∧ I₂.IsSymm ∧ P₂.IsTrans) := by
  obtain ⟨-, hS, hT⟩ := isEquivalenceRel_iff.mp hEq
  refine ⟨R, ∅, ∅, R, fun h ↦ hne.ne_empty (Prod.mk.inj h).1, ?_, ?_⟩
  · exact ⟨Set.disjoint_empty R, (Set.union_empty R).symm, hS, isTrans_empty⟩
  · exact ⟨Set.empty_disjoint R, (Set.empty_union R).symm, isSymm_empty, hT⟩

/-- On any nonempty carrier `X`, the universal equivalence relation `(Set.univ : SetRel X X)` is
quasi-transitive and admits two distinct disjoint symmetric-transitive decompositions. -/
theorem exists_ne_disjoint_symm_trans_decomp_univ [Nonempty X] :
    ∃ R I₁ P₁ I₂ P₂ : SetRel X X,
      IsQuasiTrans R ∧
        (I₁, P₁) ≠ (I₂, P₂) ∧
        (Disjoint I₁ P₁ ∧ R = I₁ ∪ P₁ ∧ I₁.IsSymm ∧ P₁.IsTrans) ∧
        (Disjoint I₂ P₂ ∧ R = I₂ ∪ P₂ ∧ I₂.IsSymm ∧ P₂.IsTrans) := by
  have hEq : IsEquivalenceRel (Set.univ : SetRel X X) :=
    isEquivalenceRel_iff.mpr ⟨isRefl_univ, isSymm_univ, isTrans_univ⟩
  obtain ⟨I₁, P₁, I₂, P₂, hne, hd₁, hd₂⟩ :=
    exists_ne_disjoint_symm_trans_decomp_of_nonempty_isEquivalenceRel Set.univ_nonempty hEq
  exact ⟨Set.univ, I₁, P₁, I₂, P₂, isQuasiTrans_univ, hne, hd₁, hd₂⟩

/-- Whenever `R = I ∪ P` with `I` symmetric, the strict part `R.strictPart` is contained in `P`. -/
theorem strictPart_subset_of_union_isSymm {R I P : SetRel X X}
    (hR : R = I ∪ P) (hI : I.IsSymm) : strictPart R ⊆ P := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hxyR, hyxR⟩ := mem_strictPart_iff.mp hxy
  rw [hR] at hxyR hyxR
  exact hxyR.resolve_left fun hxyI ↦ hyxR (.inl (isSymm_iff.mp hI hxyI))

/-- For any quasi-transitive relation `R : SetRel X X`, `strictPart R` is the least (`IsLeast`)
transitive part among all disjoint decompositions `R = I ∪ P` with `I` symmetric and `P`
transitive. -/
theorem isLeast_strictPart {R : SetRel X X} (hQT : IsQuasiTrans R) :
    IsLeast {P : SetRel X X | ∃ I : SetRel X X, Disjoint I P ∧ R = I ∪ P ∧ I.IsSymm ∧ P.IsTrans}
      (strictPart R) :=
  ⟨⟨R.symmetrize, disjoint_symmetrize_strictPart R, (symmetrize_union_strictPart R).symm,
      inferInstance, isTrans_strictPart_of_isQuasiTrans hQT⟩,
    fun _ ⟨_, _, hR, hI, _⟩ ↦ strictPart_subset_of_union_isSymm hR hI⟩

/-- Every symmetric homogeneous binary relation is quasi-transitive. -/
theorem isQuasiTrans_of_isSymm {R : SetRel X X} (hS : R.IsSymm) : IsQuasiTrans R :=
  isQuasiTrans_iff_exists_disjoint_union.mpr
    ⟨R, ∅, Set.disjoint_empty R, (Set.union_empty R).symm, hS, isTrans_empty⟩

/-- Every transitive homogeneous binary relation is quasi-transitive. -/
theorem isQuasiTrans_of_isTrans {R : SetRel X X} (hT : R.IsTrans) : IsQuasiTrans R :=
  isQuasiTrans_iff_exists_disjoint_union.mpr
    ⟨∅, R, Set.empty_disjoint R, (Set.empty_union R).symm, isSymm_empty, hT⟩

/-- Every quasi-transitive and anti-symmetric relation is transitive. -/
theorem isTrans_of_isQuasiTrans_of_isAntisymm {R : SetRel X X}
    (hQT : IsQuasiTrans R) (hAS : IsAntisymm R) : R.IsTrans := by
  have hCorefl : IsCorefl R.symmetrize := isCorefl_iff.mpr fun _ _ h ↦ by
    obtain ⟨hxy, hyx⟩ := mem_symmetrize_iff.mp h
    exact isAntisymm_iff_eq.mp hAS hxy hyx
  rw [← symmetrize_union_strictPart R]
  exact isTrans_union_of_isCorefl_left hCorefl (isTrans_strictPart_of_isQuasiTrans hQT)

/-- Every quasi-transitive and asymmetric relation is transitive. -/
theorem isTrans_of_isQuasiTrans_of_isAsymm {R : SetRel X X}
    (hQT : IsQuasiTrans R) (hA : IsAsymm R) : R.IsTrans :=
  isTrans_of_isQuasiTrans_of_isAntisymm hQT hA.isAntisymm

private lemma isTrans_of_isIrrefl_of_isSemiOrd1_aux {R : SetRel X X}
    (hI : R.IsIrrefl) (hS1 : IsSemiOrd1 R) : R.IsTrans :=
  isTrans_iff.mpr fun _ y _ hxy hyz ↦
    isSemiOrd1_iff.mp hS1 hxy (isIrrefl_iff.mp hI y) (isIrrefl_iff.mp hI y) hyz

/-- Every semi-order is transitive. -/
theorem IsSemiOrder.isTrans {P : SetRel X X} (hP : IsSemiOrder P) : P.IsTrans := by
  obtain ⟨hA, hS1, -⟩ := isSemiOrder_iff.mp hP
  exact isTrans_of_isIrrefl_of_isSemiOrd1_aux hA.isIrrefl hS1

/-- Every semi-order is quasi-transitive. -/
theorem IsSemiOrder.isQuasiTrans {P : SetRel X X} (hP : IsSemiOrder P) : IsQuasiTrans P :=
  isQuasiTrans_of_isTrans hP.isTrans

/-- Weak preference relation `{(x, y) | (x, y) ∈ P ∨ P.Incomp x y}` associated to a strict
preference relation `P : SetRel X X`. -/
def weakPrefOfSemiOrder (P : SetRel X X) : SetRel X X :=
  {p : X × X | (p.1, p.2) ∈ P ∨ Incomp P p.1 p.2}

/-- Definitional expansion of `weakPrefOfSemiOrder`. -/
lemma weakPrefOfSemiOrder_def (P : SetRel X X) :
    weakPrefOfSemiOrder P = {p : X × X | (p.1, p.2) ∈ P ∨ Incomp P p.1 p.2} := rfl

/-- Membership characterization for `weakPrefOfSemiOrder`. -/
@[scoped simp, grind =] theorem mem_weakPrefOfSemiOrder_iff {P : SetRel X X} {x y : X} :
    (x, y) ∈ weakPrefOfSemiOrder P ↔ (x, y) ∈ P ∨ Incomp P x y := Iff.rfl

/-- If `P : SetRel X X` is a semi-order, then the weak preference relation
`weakPrefOfSemiOrder P` (`(x, y) ∈ P ∨ P.Incomp x y`) is quasi-transitive. -/
theorem isQuasiTrans_weakPrefOfSemiOrder {P : SetRel X X} (hP : IsSemiOrder P) :
    IsQuasiTrans (weakPrefOfSemiOrder P) := by
  let I : SetRel X X := {p : X × X | Incomp P p.1 p.2}
  refine isQuasiTrans_iff_exists_disjoint_union.mpr ⟨I, P, ?_, ?_, ?_, hP.isTrans⟩
  · exact Set.disjoint_left.mpr fun ⟨_, _⟩ hI hPmem ↦ (incomp_iff.mp hI).1 hPmem
  · ext ⟨x, y⟩
    exact mem_weakPrefOfSemiOrder_iff.trans Or.comm
  · exact isSymm_iff.mpr fun _ _ h ↦ h.symm

/-- Every quasi-transitive, right-unique, and left-serial relation is symmetric. -/
theorem isSymm_of_isQuasiTrans_of_isRightUnique_of_isLeftSerial {R : SetRel X X}
    (hQT : IsQuasiTrans R) (hRU : IsRightUnique R) (hLS : IsLeftSerial R) : R.IsSymm := by
  classical
  refine isSymm_iff.mpr fun y z hyz ↦ by_contra fun hzy ↦ ?_
  obtain ⟨x, hxy⟩ := isLeftSerial_iff.mp hLS y
  by_cases hyx : (y, x) ∈ R
  · obtain rfl : x = z := isRightUnique_iff.mp hRU hyx hyz
    exact hzy hxy
  · have hxz : (x, z) ∈ R := (isQuasiTrans_iff.mp hQT hxy hyx hyz hzy).1
    obtain rfl : y = z := isRightUnique_iff.mp hRU hxy hxz
    exact hzy hyz

/-- Every quasi-transitive, left-unique, and right-serial relation is symmetric. -/
theorem isSymm_of_isQuasiTrans_of_isLeftUnique_of_isSerial {R : SetRel X X}
    (hQT : IsQuasiTrans R) (hLU : IsLeftUnique R) (hS : R.IsSerial) : R.IsSymm :=
  isSymm_inv.mp (isSymm_of_isQuasiTrans_of_isRightUnique_of_isLeftSerial
    (isQuasiTrans_inv.mpr hQT) (isRightUnique_inv.mpr hLU) (isLeftSerial_inv.mpr hS))

end QuasiTransitivity

/-! ### Subsection 4.8: Incomparability-transitivity -/

section IncomparabilityBasicAndEuclidean

variable {X : Type*}

private lemma isIncompTrans_iff_forall_not_mem {R : SetRel X X} :
    IsIncompTrans R ↔ ∀ ⦃a b c : X⦄, Incomp R c a → Incomp R c b → (a, b) ∉ R := by
  rw [isIncompTrans_iff_incomp]
  refine ⟨fun h a b c hca hcb hab ↦ (incomp_iff.mp (h hca.symm hcb)).1 hab,
    fun h x y z hxy hyz ↦ incomp_iff.mpr ⟨h hxy.symm hyz, h hyz hxy.symm⟩⟩

/-- Every incomparability-transitive homogeneous binary relation satisfies the second semi-order
property. -/
theorem isSemiOrd2_of_isIncompTrans {R : SetRel X X} (hIT : IsIncompTrans R) : IsSemiOrd2 R := by
  classical
  refine isSemiOrd2_iff_not_incomp.mpr fun w x y _ hxy _ ↦ ?_
  by_cases hwx : Incomp R w x
  · exact .inr (.inl fun hwy ↦ isIncompTrans_iff_forall_not_mem.mp hIT hwx hwy hxy)
  · exact .inl hwx

/-- Every semi-connex homogeneous binary relation is incomparability-transitive. -/
theorem isIncompTrans_of_isSemiConnex {R : SetRel X X} (hSC : IsSemiConnex R) : IsIncompTrans R :=
  isIncompTrans_iff_incomp.mpr fun x y z hxy hyz ↦ by
    obtain ⟨hnxy, hnyx⟩ := incomp_iff.mp hxy
    obtain ⟨hnyz, hnzy⟩ := incomp_iff.mp hyz
    obtain rfl : x = y := ((isSemiConnex_iff.mp hSC x y).resolve_left hnxy).resolve_left hnyx
    obtain rfl : x = z := ((isSemiConnex_iff.mp hSC x z).resolve_left hnyz).resolve_left hnzy
    exact hxy

/-- Every semi-connex homogeneous binary relation satisfies the second semi-order property. -/
theorem isSemiOrd2_of_isSemiConnex {R : SetRel X X} (hSC : IsSemiConnex R) : IsSemiOrd2 R :=
  isSemiOrd2_of_isIncompTrans (isIncompTrans_of_isSemiConnex hSC)

/-- Every connex homogeneous binary relation is incomparability-transitive. -/
theorem isIncompTrans_of_isConnex {R : SetRel X X} (hC : IsConnex R) : IsIncompTrans R :=
  isIncompTrans_of_isSemiConnex (isConnex_iff_isSemiConnex_and_isRefl.mp hC).1

/-- Every connex homogeneous binary relation satisfies the second semi-order property. -/
theorem isSemiOrd2_of_isConnex {R : SetRel X X} (hC : IsConnex R) : IsSemiOrd2 R :=
  isSemiOrd2_of_isIncompTrans (isIncompTrans_of_isConnex hC)

/-- Every left Euclidean, left serial, and transitive relation satisfying the first semi-order
property is incomparability-transitive. -/
theorem isIncompTrans_of_isLeftEuclidean_of_isLeftSerial_of_isTrans_of_isSemiOrd1 {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hLS : IsLeftSerial R) (hT : R.IsTrans) (hS1 : IsSemiOrd1 R) :
    IsIncompTrans R :=
  isIncompTrans_iff_forall_not_mem.mpr fun a b c hca hcb hab ↦ by
    obtain ⟨c', hc'c⟩ := isLeftSerial_iff.mp hLS c
    have hc'b : (c', b) ∈ R := isSemiOrd1_iff_incomp.mp hS1 hc'c hca hab
    have hac' : (a, c') ∈ R := isLeftEuclidean_iff.mp hLE hab hc'b
    exact (incomp_iff.mp hca).2 (isTrans_iff.mp hT hac' hc'c)

/-- Every right Euclidean, right serial, and transitive relation satisfying the first semi-order
property is incomparability-transitive. -/
theorem isIncompTrans_of_isEuclidean_of_isSerial_of_isTrans_of_isSemiOrd1 {R : SetRel X X}
    (hE : R.IsEuclidean) (hS : R.IsSerial) (hT : R.IsTrans) (hS1 : IsSemiOrd1 R) :
    IsIncompTrans R :=
  isIncompTrans_inv.mp
    (isIncompTrans_of_isLeftEuclidean_of_isLeftSerial_of_isTrans_of_isSemiOrd1
      (isLeftEuclidean_inv.mpr hE) (isLeftSerial_inv.mpr hS) (isTrans_inv.mpr hT)
      (isSemiOrd1_inv.mpr hS1))

/-- In an incomparability-transitive relation `R`, any looped element `x` (`(x, x) ∈ R`) is
comparable to every `y : X`. -/
theorem comparable_of_isIncompTrans_of_mem_diag {R : SetRel X X} (hIT : IsIncompTrans R)
    {x : X} (hxx : (x, x) ∈ R) (y : X) : (x, y) ∈ R ∨ (y, x) ∈ R := by
  classical
  by_contra h
  rw [not_or] at h
  exact (incomp_iff.mp (isIncompTrans_iff_incomp.mp hIT (incomp_iff.mpr h)
    (incomp_iff.mpr h).symm)).1 hxx

/-- A reflexive homogeneous binary relation is incomparability-transitive if and only if it is
connex. -/
theorem isIncompTrans_iff_isConnex_of_isRefl {R : SetRel X X} (hR : R.IsRefl) :
    IsIncompTrans R ↔ IsConnex R :=
  ⟨fun hIT ↦ isConnex_iff.mpr fun x y ↦
      comparable_of_isIncompTrans_of_mem_diag hIT (isRefl_iff.mp hR x) y,
    isIncompTrans_of_isConnex⟩

/-- Every left Euclidean and incomparability-transitive relation is transitive. -/
theorem isTrans_of_isLeftEuclidean_of_isIncompTrans {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hIT : IsIncompTrans R) : R.IsTrans :=
  isTrans_iff.mpr fun x _ z hxy _ ↦ by
    have hxx : (x, x) ∈ R := isLeftEuclidean_iff.mp hLE hxy hxy
    rcases comparable_of_isIncompTrans_of_mem_diag hIT hxx z with hxz | hzx
    · exact hxz
    · exact isLeftEuclidean_iff.mp hLE hxx hzx

/-- Every left Euclidean and incomparability-transitive relation vacuously satisfies the first
semi-order property. -/
theorem isSemiOrd1_of_isLeftEuclidean_of_isIncompTrans {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hIT : IsIncompTrans R) : IsSemiOrd1 R :=
  isSemiOrd1_iff.mpr fun _ x y _ _ hxy hyx hyz ↦ by
    have hyy : (y, y) ∈ R := isLeftEuclidean_iff.mp hLE hyz hyz
    exact (comparable_of_isIncompTrans_of_mem_diag hIT hyy x).elim
      (fun h ↦ False.elim (hyx h)) (fun h ↦ False.elim (hxy h))

/-- Every left Euclidean and incomparability-transitive relation is either left serial or empty. -/
theorem isLeftSerial_or_eq_empty_of_isLeftEuclidean_of_isIncompTrans {R : SetRel X X}
    (hLE : IsLeftEuclidean R) (hIT : IsIncompTrans R) : IsLeftSerial R ∨ R = ∅ := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨⟨a, b⟩, hab⟩
  · exact .inr rfl
  · refine .inl (isLeftSerial_iff.mpr fun y ↦ ?_)
    have hcomp : ¬ (Incomp R y a ∧ Incomp R y b) :=
      fun ⟨hya, hyb⟩ ↦ isIncompTrans_iff_forall_not_mem.mp hIT hya hyb hab
    rw [incomp_iff, incomp_iff] at hcomp
    by_cases hay : (a, y) ∈ R
    · exact ⟨a, hay⟩
    · by_cases hby : (b, y) ∈ R
      · exact ⟨b, hby⟩
      · by_cases hya : (y, a) ∈ R
        · exact ⟨y, isLeftEuclidean_iff.mp hLE hya hya⟩
        · have hyb : (y, b) ∈ R := by_contra fun hyb ↦ hcomp ⟨⟨hya, hay⟩, ⟨hyb, hby⟩⟩
          exact ⟨y, isLeftEuclidean_iff.mp hLE hyb hyb⟩

/-- Every right Euclidean and incomparability-transitive relation is transitive. -/
theorem isTrans_of_isEuclidean_of_isIncompTrans {R : SetRel X X}
    (hE : R.IsEuclidean) (hIT : IsIncompTrans R) : R.IsTrans :=
  isTrans_inv.mp (isTrans_of_isLeftEuclidean_of_isIncompTrans
    (isLeftEuclidean_inv.mpr hE) (isIncompTrans_inv.mpr hIT))

/-- Every right Euclidean and incomparability-transitive relation vacuously satisfies the first
semi-order property. -/
theorem isSemiOrd1_of_isEuclidean_of_isIncompTrans {R : SetRel X X}
    (hE : R.IsEuclidean) (hIT : IsIncompTrans R) : IsSemiOrd1 R :=
  isSemiOrd1_inv.mp (isSemiOrd1_of_isLeftEuclidean_of_isIncompTrans
    (isLeftEuclidean_inv.mpr hE) (isIncompTrans_inv.mpr hIT))

/-- Every right Euclidean and incomparability-transitive relation is either right serial or
empty. -/
theorem isSerial_or_eq_empty_of_isEuclidean_of_isIncompTrans {R : SetRel X X}
    (hE : R.IsEuclidean) (hIT : IsIncompTrans R) : R.IsSerial ∨ R = ∅ := by
  rcases isLeftSerial_or_eq_empty_of_isLeftEuclidean_of_isIncompTrans
      (isLeftEuclidean_inv.mpr hE) (isIncompTrans_inv.mpr hIT) with hLS | hemp
  · exact .inl (isLeftSerial_inv.mp hLS)
  · refine .inr (Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ ?_)
    have hyx : (y, x) ∈ R.inv := hxy
    rw [hemp] at hyx
    exact hyx

/-- Every nonempty, quasi-reflexive, and incomparability-transitive relation is both reflexive and
connex. -/
theorem isRefl_and_isConnex_of_nonempty_of_isQuasiRefl_of_isIncompTrans {R : SetRel X X}
    (hne : R.Nonempty) (hQR : IsQuasiRefl R) (hIT : IsIncompTrans R) : R.IsRefl ∧ IsConnex R := by
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  obtain ⟨hLQ, hRQ⟩ := isQuasiRefl_iff.mp hQR
  have haa : (a, a) ∈ R := isLeftQuasiRefl_iff.mp hLQ hab
  have hRefl : R.IsRefl := isRefl_iff.mpr fun x ↦ by
    rcases comparable_of_isIncompTrans_of_mem_diag hIT haa x with hax | hxa
    · exact isRightQuasiRefl_iff.mp hRQ hax
    · exact isLeftQuasiRefl_iff.mp hLQ hxa
  exact ⟨hRefl, (isIncompTrans_iff_isConnex_of_isRefl hRefl).mp hIT⟩

/-- Every quasi-reflexive and incomparability-transitive relation is either empty or connex. -/
theorem eq_empty_or_isConnex_of_isQuasiRefl_of_isIncompTrans {R : SetRel X X}
    (hQR : IsQuasiRefl R) (hIT : IsIncompTrans R) : R = ∅ ∨ IsConnex R :=
  R.eq_empty_or_nonempty.imp_right
    fun hne ↦ (isRefl_and_isConnex_of_nonempty_of_isQuasiRefl_of_isIncompTrans hne hQR hIT).2

/-- Every symmetric and incomparability-transitive relation is either anti-transitive or dense. -/
theorem isAntiTrans_or_isDense_of_isSymm_of_isIncompTrans {R : SetRel X X}
    (hS : R.IsSymm) (hIT : IsIncompTrans R) : IsAntiTrans R ∨ IsDense R := by
  classical
  by_cases hAT : IsAntiTrans R
  · exact .inl hAT
  · rw [isAntiTrans_iff] at hAT; push Not at hAT
    obtain ⟨a, b, c, hab, hbc, hac⟩ := hAT
    refine .inr (isDense_iff_exists.mpr fun x z _ ↦ ?_)
    have hp : ∀ (w : X) {u v : X}, (u, v) ∈ R → ¬ (Incomp R w u ∧ Incomp R w v) :=
      fun _ {_ _} huv ⟨h₁, h₂⟩ ↦ isIncompTrans_iff_forall_not_mem.mp hIT h₁ h₂ huv
    have := hp x hab; have := hp x hac; have := hp x hbc
    have := hp z hab; have := hp z hac; have := hp z hbc
    have hmem_of_not_incomp : ∀ {u v : X}, ¬ Incomp R u v → (u, v) ∈ R := fun {u v} h ↦
      by_contra fun huv ↦ h (incomp_iff.mpr ⟨huv, fun hvu ↦ huv (isSymm_iff.mp hS hvu)⟩)
    have hex : (¬ Incomp R x a ∧ ¬ Incomp R z a) ∨ (¬ Incomp R x b ∧ ¬ Incomp R z b) ∨
        (¬ Incomp R x c ∧ ¬ Incomp R z c) := by tauto
    rcases hex with ⟨hx, hz⟩ | ⟨hx, hz⟩ | ⟨hx, hz⟩
    · exact ⟨a, hmem_of_not_incomp hx, isSymm_iff.mp hS (hmem_of_not_incomp hz)⟩
    · exact ⟨b, hmem_of_not_incomp hx, isSymm_iff.mp hS (hmem_of_not_incomp hz)⟩
    · exact ⟨c, hmem_of_not_incomp hx, isSymm_iff.mp hS (hmem_of_not_incomp hz)⟩

/-- Every nonempty, symmetric, and incomparability-transitive relation is both left serial and
right serial. -/
theorem isLeftSerial_and_isSerial_of_nonempty_of_isSymm_of_isIncompTrans {R : SetRel X X}
    (hne : R.Nonempty) (hS : R.IsSymm) (hIT : IsIncompTrans R) :
    IsLeftSerial R ∧ R.IsSerial := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  have hLS : IsLeftSerial R := isLeftSerial_iff.mpr fun y ↦ by
    by_cases hya : Incomp R y a
    · have hyb : ¬ Incomp R y b := fun hyb ↦ isIncompTrans_iff_forall_not_mem.mp hIT hya hyb hab
      rw [incomp_iff, not_and_or, not_not, not_not] at hyb
      exact ⟨b, hyb.elim (fun h ↦ isSymm_iff.mp hS h) id⟩
    · rw [incomp_iff, not_and_or, not_not, not_not] at hya
      exact ⟨a, hya.elim (fun h ↦ isSymm_iff.mp hS h) id⟩
  exact ⟨hLS, (isLeftSerial_iff_isSerial_of_isSymm hS).mp hLS⟩

end IncomparabilityBasicAndEuclidean

/-! ### Uniqueness, five-element thresholds, and four-cycle sharpness -/

section UniquenessAndCardinalityObstructions

variable {X : Type*}

/-- Every left-unique and incomparability-transitive relation is either left Euclidean or
anti-transitive. -/
theorem isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isIncompTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) : IsLeftEuclidean R ∨ IsAntiTrans R := by
  classical
  exact if hAT : IsAntiTrans R then .inr hAT
    else .inl (isLeftEuclidean_of_isLeftUnique_of_isIncompTrans_of_not_isAntiTrans hLU hIT hAT)

/-- Every left-unique and incomparability-transitive relation is either asymmetric or vacuously
quasi-transitive. -/
theorem isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isIncompTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) : IsAsymm R ∨ IsQuasiTrans R := by
  classical
  by_cases hA : IsAsymm R
  · exact .inl hA
  · rw [isAsymm_iff] at hA; push Not at hA
    obtain ⟨a, b, hab, hba⟩ := hA
    refine .inr (isQuasiTrans_iff.mpr fun c d e hcd hdc hde hed ↦ False.elim ?_)
    have hstep : ∀ {u v : X}, (u, v) ∈ R → (v, u) ∈ R → ¬ Incomp R e u → False := by
      intro u v huv hvu hnc; rw [incomp_iff, not_and_or, not_not, not_not] at hnc
      rcases hnc with heu | hue
      · obtain rfl : e = v := isLeftUnique_iff.mp hLU heu hvu
        obtain rfl : u = d := isLeftUnique_iff.mp hLU huv hde
        exact hed hvu
      · obtain rfl : u = d := isLeftUnique_iff.mp hLU hue hde
        obtain rfl : v = c := isLeftUnique_iff.mp hLU hvu hcd
        exact hdc huv
    by_cases hea : Incomp R e a
    · exact hstep hba hab (fun heb ↦ isIncompTrans_iff_forall_not_mem.mp hIT hea heb hab)
    · exact hstep hab hba hea

/-- Every left-unique and incomparability-transitive relation is either asymmetric or left
serial. -/
theorem isAsymm_or_isLeftSerial_of_isLeftUnique_of_isIncompTrans {R : SetRel X X}
    (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) : IsAsymm R ∨ IsLeftSerial R := by
  classical
  by_cases hA : IsAsymm R
  · exact .inl hA
  · rw [isAsymm_iff] at hA
    push Not at hA
    obtain ⟨a, b, hab, hba⟩ := hA
    refine .inr (isLeftSerial_iff.mpr fun c ↦ ?_)
    have hstep : ∀ {u v : X}, (u, v) ∈ R → (v, u) ∈ R → ¬ Incomp R c u → ∃ x : X, (x, c) ∈ R := by
      intro u v huv hvu hnc
      rw [incomp_iff, not_and_or, not_not, not_not] at hnc
      rcases hnc with hcu | huc
      · obtain rfl : c = v := isLeftUnique_iff.mp hLU hcu hvu
        exact ⟨u, huv⟩
      · exact ⟨u, huc⟩
    by_cases hca : Incomp R c a
    · exact hstep hba hab (fun hcb ↦ isIncompTrans_iff_forall_not_mem.mp hIT hca hcb hab)
    · exact hstep hab hba hca

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, every left-unique and
incomparability-transitive relation is either empty or not right unique. -/
theorem eq_empty_or_not_isRightUnique_of_isLeftUnique_of_isIncompTrans {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) :
    R = ∅ ∨ ¬ IsRightUnique R := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨⟨a, b⟩, hab⟩
  · exact .inl rfl
  · refine .inr fun hRU ↦ ?_
    obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
    have hcov : ∀ i : Fin 5,
        (f i, a) ∈ R ∨ (a, f i) ∈ R ∨ (f i, b) ∈ R ∨ (b, f i) ∈ R := fun i ↦ by
      by_contra h
      push Not at h
      exact isIncompTrans_iff_forall_not_mem.mp hIT
        (incomp_iff.mpr ⟨h.1, h.2.1⟩) (incomp_iff.mpr ⟨h.2.2.1, h.2.2.2⟩) hab
    let slot : Fin 5 → Fin 4 := fun i ↦
      if (f i, a) ∈ R then 0
      else if (a, f i) ∈ R then 1
      else if (f i, b) ∈ R then 2
      else 3
    have hs0 : ∀ i, slot i = 0 → (f i, a) ∈ R := fun i h ↦ by
      dsimp only [slot] at h
      split_ifs at h with h0 <;> first | exact h0 | exact absurd h (by decide)
    have hs1 : ∀ i, slot i = 1 → (a, f i) ∈ R := fun i h ↦ by
      dsimp only [slot] at h
      split_ifs at h with h0 h1 <;> first | exact h1 | exact absurd h (by decide)
    have hs2 : ∀ i, slot i = 2 → (f i, b) ∈ R := fun i h ↦ by
      dsimp only [slot] at h
      split_ifs at h with h0 h1 h2 <;> first | exact h2 | exact absurd h (by decide)
    have hs3 : ∀ i, slot i = 3 → (b, f i) ∈ R := fun i h ↦ by
      dsimp only [slot] at h; split_ifs at h with h0 h1 h2
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact (((hcov i).resolve_left h0).resolve_left h1).resolve_left h2
    have hinj : Function.Injective slot := fun i j hij ↦ by
      match hsi : slot i with
      | 0 => exact f.injective (isLeftUnique_iff.mp hLU (hs0 i hsi) (hs0 j (hij.symm.trans hsi)))
      | 1 => exact f.injective (isRightUnique_iff.mp hRU (hs1 i hsi) (hs1 j (hij.symm.trans hsi)))
      | 2 => exact f.injective (isLeftUnique_iff.mp hLU (hs2 i hsi) (hs2 j (hij.symm.trans hsi)))
      | 3 => exact f.injective (isRightUnique_iff.mp hRU (hs3 i hsi) (hs3 j (hij.symm.trans hsi)))
    exact absurd (Fintype.card_le_of_injective slot hinj) (by decide)

private lemma exists_not_mem_finset_of_card_lt_five {C : Finset X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hC : C.card < 5) : ∃ y : X, y ∉ C := by
  classical
  obtain ⟨f⟩ := natCast_le_enatCard_iff.mp hcard
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show C.card < (Finset.univ.map f).card by simpa using hC)
  exact ⟨y, hy⟩

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, no left-unique and incomparability-transitive
relation is simultaneously asymmetric and left serial. -/
theorem not_isAsymm_and_isLeftSerial_of_isLeftUnique_of_isIncompTrans {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hIT : IsIncompTrans R) :
    ¬ (IsAsymm R ∧ IsLeftSerial R) := by
  classical
  rintro ⟨hA, hLS⟩
  have hirr : R.IsIrrefl := hA.isIrrefl
  obtain ⟨emb⟩ := natCast_le_enatCard_iff.mp hcard
  obtain ⟨x₃, hx₃₄⟩ := isLeftSerial_iff.mp hLS (emb 0)
  obtain ⟨x₂, hx₂₃⟩ := isLeftSerial_iff.mp hLS x₃
  obtain ⟨x₁, hx₁₂⟩ := isLeftSerial_iff.mp hLS x₂
  have hedge : ∀ {y u v : X}, (u, v) ∈ R → (y, u) ∉ R → (y, v) ∉ R → (u, y) ∈ R ∨ (v, y) ∈ R := by
    intro y u v huv hyu hyv
    by_contra h; rw [not_or] at h
    exact isIncompTrans_iff_forall_not_mem.mp hIT
      (incomp_iff.mpr ⟨hyu, h.1⟩) (incomp_iff.mpr ⟨hyv, h.2⟩) huv
  have hnx₁₃ : (x₁, x₃) ∉ R := fun hx₁₃ ↦
    isIrrefl_iff.mp hirr x₂ (isLeftUnique_iff.mp hLU hx₁₃ hx₂₃ ▸ hx₁₂)
  by_cases hx₃₁ : (x₃, x₁) ∈ R
  · let C : Finset X := {x₁, x₂, x₃}
    have hC : C.card < 5 := by
      have hle : C.card ≤ 3 := (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    obtain ⟨y, hyC⟩ := exists_not_mem_finset_of_card_lt_five hcard hC
    have hny₁ : (y, x₁) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₃₁])
    have hny₂ : (y, x₂) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₁₂])
    have hny₃ : (y, x₃) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₂₃])
    rcases hedge hx₁₂ hny₁ hny₂ with hx₁y | hx₂y
    · rcases hedge hx₂₃ hny₂ hny₃ with hx₂y | hx₃y
      · exact isIrrefl_iff.mp hirr x₂ (isLeftUnique_iff.mp hLU hx₁y hx₂y ▸ hx₁₂)
      · exact isIrrefl_iff.mp hirr x₁ (isLeftUnique_iff.mp hLU hx₃y hx₁y ▸ hx₃₁)
    · rcases hedge hx₃₁ hny₃ hny₁ with hx₃y | hx₁y
      · exact isIrrefl_iff.mp hirr x₃ (isLeftUnique_iff.mp hLU hx₂y hx₃y ▸ hx₂₃)
      · exact isIrrefl_iff.mp hirr x₂ (isLeftUnique_iff.mp hLU hx₁y hx₂y ▸ hx₁₂)
  · have hninc₁₄ : ¬ Incomp R x₁ (emb 0) := fun hinc₁₄ ↦
      isIncompTrans_iff_forall_not_mem.mp hIT (incomp_iff.mpr ⟨hnx₁₃, hx₃₁⟩) hinc₁₄ hx₃₄
    have hnx₁₄ : (x₁, emb 0) ∉ R := fun hx₁₄ ↦
      isAsymm_iff.mp hA (isLeftUnique_iff.mp hLU hx₁₄ hx₃₄ ▸ hx₁₂) hx₂₃
    rw [incomp_iff, not_and_or, not_not, not_not] at hninc₁₄
    have hx₄₁ : (emb 0, x₁) ∈ R := hninc₁₄.resolve_left hnx₁₄
    let C : Finset X := {x₁, x₂, x₃, emb 0}
    have hC : C.card < 5 := by
      have hle : C.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      omega
    obtain ⟨y, hyC⟩ := exists_not_mem_finset_of_card_lt_five hcard hC
    have hny₁ : (y, x₁) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₄₁])
    have hny₂ : (y, x₂) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₁₂])
    have hny₃ : (y, x₃) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₂₃])
    have hny₄ : (y, emb 0) ∉ R := fun h ↦ hyC (by simp [C, isLeftUnique_iff.mp hLU h hx₃₄])
    rcases hedge hx₁₂ hny₁ hny₂ with hx₁y | hx₂y <;> rcases hedge hx₃₄ hny₃ hny₄ with hx₃y | hx₄y
    · exact isAsymm_iff.mp hA (isLeftUnique_iff.mp hLU hx₁y hx₃y ▸ hx₁₂) hx₂₃
    · exact isIrrefl_iff.mp hirr (emb 0) (isLeftUnique_iff.mp hLU hx₁y hx₄y ▸ hx₄₁)
    · exact isIrrefl_iff.mp hirr x₃ (isLeftUnique_iff.mp hLU hx₂y hx₃y ▸ hx₂₃)
    · exact isAsymm_iff.mp hA hx₁₂ (isLeftUnique_iff.mp hLU hx₂y hx₄y ▸ hx₄₁)

/-- Every right-unique and incomparability-transitive relation is either right Euclidean or
anti-transitive. -/
theorem isEuclidean_or_isAntiTrans_of_isRightUnique_of_isIncompTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hIT : IsIncompTrans R) : R.IsEuclidean ∨ IsAntiTrans R :=
  (isLeftEuclidean_or_isAntiTrans_of_isLeftUnique_of_isIncompTrans
    (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT)).imp
    isLeftEuclidean_inv.mp isAntiTrans_inv.mp

/-- Every right-unique and incomparability-transitive relation is either asymmetric or vacuously
quasi-transitive. -/
theorem isAsymm_or_isQuasiTrans_of_isRightUnique_of_isIncompTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hIT : IsIncompTrans R) : IsAsymm R ∨ IsQuasiTrans R :=
  (isAsymm_or_isQuasiTrans_of_isLeftUnique_of_isIncompTrans
    (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT)).imp
    isAsymm_inv.mp isQuasiTrans_inv.mp

/-- Every right-unique and incomparability-transitive relation is either asymmetric or right
serial. -/
theorem isAsymm_or_isSerial_of_isRightUnique_of_isIncompTrans {R : SetRel X X}
    (hRU : IsRightUnique R) (hIT : IsIncompTrans R) : IsAsymm R ∨ R.IsSerial :=
  (isAsymm_or_isLeftSerial_of_isLeftUnique_of_isIncompTrans
    (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT)).imp
    isAsymm_inv.mp isLeftSerial_inv.mp

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, every right-unique and
incomparability-transitive relation is either empty or not left unique. -/
theorem eq_empty_or_not_isLeftUnique_of_isRightUnique_of_isIncompTrans {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hRU : IsRightUnique R) (hIT : IsIncompTrans R) :
    R = ∅ ∨ ¬ IsLeftUnique R := by
  rcases eq_empty_or_not_isRightUnique_of_isLeftUnique_of_isIncompTrans hcard
      (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT) with hemp | hnru
  · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ ?_)
    have hyx : (y, x) ∈ R.inv := hxy
    rw [hemp] at hyx
    exact hyx
  · exact .inr fun hLU ↦ hnru (isRightUnique_inv.mpr hLU)

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, no right-unique and incomparability-transitive
relation is simultaneously asymmetric and right serial. -/
theorem not_isAsymm_and_isSerial_of_isRightUnique_of_isIncompTrans {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hRU : IsRightUnique R) (hIT : IsIncompTrans R) :
    ¬ (IsAsymm R ∧ R.IsSerial) := fun ⟨hA, hS⟩ ↦
  not_isAsymm_and_isLeftSerial_of_isLeftUnique_of_isIncompTrans hcard
    (isLeftUnique_inv.mpr hRU) (isIncompTrans_inv.mpr hIT)
    ⟨isAsymm_inv.mpr hA, isLeftSerial_inv.mpr hS⟩

/-- Four-element directed cycle `{(0, 1), (1, 2), (2, 3), (3, 0)}` on `Fin 4`, witnessing sharpness
of the five-element cardinality bound `(5 : ℕ∞) ≤ ENat.card X`. -/
def fourCycleFin4Rel : SetRel (Fin 4) (Fin 4) := {(0, 1), (1, 2), (2, 3), (3, 0)}

/-- Definitional expansion of `fourCycleFin4Rel`. -/
lemma fourCycleFin4Rel_def :
    fourCycleFin4Rel = ({(0, 1), (1, 2), (2, 3), (3, 0)} : SetRel (Fin 4) (Fin 4)) := rfl

/-- Membership characterization for `fourCycleFin4Rel`. -/
@[scoped simp, grind =] theorem mem_fourCycleFin4Rel_iff {p : Fin 4 × Fin 4} :
    p ∈ fourCycleFin4Rel ↔ p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 3) ∨ p = (3, 0) := by
  simp [fourCycleFin4Rel_def]

private lemma mem_fourCycleFin4Rel_iff_mod {x y : Fin 4} :
    (x, y) ∈ fourCycleFin4Rel ↔ (x.val + 1) % 4 = y.val := by
  simp only [mem_fourCycleFin4Rel_iff, Prod.mk.injEq, Fin.ext_iff]
  change (x.val = 0 ∧ y.val = 1 ∨ x.val = 1 ∧ y.val = 2 ∨
      x.val = 2 ∧ y.val = 3 ∨ x.val = 3 ∧ y.val = 0) ↔ (x.val + 1) % 4 = y.val
  have := x.isLt; have := y.isLt
  omega

private lemma incomp_fourCycleFin4Rel_iff_parity {x y : Fin 4} :
    Incomp fourCycleFin4Rel x y ↔ x.val % 2 = y.val % 2 := by
  rw [incomp_iff, mem_fourCycleFin4Rel_iff_mod, mem_fourCycleFin4Rel_iff_mod]
  have := x.isLt; have := y.isLt
  omega

/-- On `Fin 4`, `fourCycleFin4Rel` is nonempty, left unique, right unique, left serial, right
serial, asymmetric, and incomparability-transitive. -/
theorem fourCycleFin4Rel_counterexample :
    fourCycleFin4Rel.Nonempty ∧ IsLeftUnique fourCycleFin4Rel ∧ IsRightUnique fourCycleFin4Rel ∧
      IsLeftSerial fourCycleFin4Rel ∧ fourCycleFin4Rel.IsSerial ∧ IsAsymm fourCycleFin4Rel ∧
      IsIncompTrans fourCycleFin4Rel := by
  refine ⟨⟨(0, 1), by simp⟩, isLeftUnique_iff.mpr fun x₁ x₂ _ h₁ h₂ ↦ ?_,
    isRightUnique_iff.mpr fun _ y₁ y₂ h₁ h₂ ↦ ?_,
    isLeftSerial_iff.mpr fun y ↦ ⟨⟨(y.val + 3) % 4, by omega⟩, ?_⟩,
    isSerial_iff.mpr fun x ↦ ⟨⟨(x.val + 1) % 4, by omega⟩, ?_⟩,
    isAsymm_iff.mpr fun x y hxy hyx ↦ ?_, isIncompTrans_iff_incomp.mpr fun _ _ _ hxy hyz ↦ ?_⟩
  · rw [mem_fourCycleFin4Rel_iff_mod] at h₁ h₂; have := x₁.isLt; have := x₂.isLt
    exact Fin.ext (by omega)
  · rw [mem_fourCycleFin4Rel_iff_mod] at h₁ h₂; exact Fin.ext (h₁.symm.trans h₂)
  · rw [mem_fourCycleFin4Rel_iff_mod]; have := y.isLt; dsimp only; omega
  · rw [mem_fourCycleFin4Rel_iff_mod]
  · rw [mem_fourCycleFin4Rel_iff_mod] at hxy hyx; have := x.isLt; have := y.isLt; omega
  · rw [incomp_fourCycleFin4Rel_iff_parity] at hxy hyz ⊢; exact hxy.trans hyz

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, no left-unique and right-serial relation is
incomparability-transitive. -/
theorem not_isIncompTrans_of_isLeftUnique_of_isSerial {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hLU : IsLeftUnique R) (hS : R.IsSerial) :
    ¬ IsIncompTrans R := by
  classical
  intro hIT
  choose g hg using isSerial_iff.mp hS
  have hginj : Function.Injective g := fun u v huv ↦
    isLeftUnique_iff.mp hLU (hg u) (huv ▸ hg v)
  obtain ⟨emb⟩ := natCast_le_enatCard_iff.mp hcard
  have hirr : ∀ x : X, (x, x) ∉ R := by
    intro x hxx
    have hall : ∀ y : X, y ≠ x → (x, y) ∈ R := fun y hyx ↦
      (comparable_of_isIncompTrans_of_mem_diag hIT hxx y).resolve_right
        fun hyxR ↦ hyx (isLeftUnique_iff.mp hLU hyxR hxx)
    have hgx : ∀ y : X, y ≠ x → g y = x := fun y hyx ↦
      by_contra fun hgyx ↦ hyx (isLeftUnique_iff.mp hLU (hg y) (hall (g y) hgyx))
    have h01 : emb 0 ≠ emb 1 := fun h ↦ absurd (emb.injective h) (by decide)
    have h02 : emb 0 ≠ emb 2 := fun h ↦ absurd (emb.injective h) (by decide)
    have h12 : emb 1 ≠ emb 2 := fun h ↦ absurd (emb.injective h) (by decide)
    by_cases h0 : emb 0 = x
    · exact h12 (hginj ((hgx (emb 1) (h0 ▸ h01.symm)).trans (hgx (emb 2) (h0 ▸ h02.symm)).symm))
    · by_cases h1 : emb 1 = x
      · exact h02 (hginj ((hgx (emb 0) h0).trans (hgx (emb 2) (h1 ▸ h12.symm)).symm))
      · exact h01 (hginj ((hgx (emb 0) h0).trans (hgx (emb 1) h1).symm))
  have hiter_succ : ∀ (k : ℕ) (u : X), (g^[k] u, g^[k + 1] u) ∈ R := fun k u ↦ by
    rw [Function.iterate_succ_apply']
    exact hg (g^[k] u)
  have hcycle : ∀ u : X, ∃ m : ℕ, 2 ≤ m ∧ m ≤ 4 ∧ g^[m] u = u := by
    intro u
    have hnotinj : ¬ Function.Injective (fun i : Fin 5 ↦ g^[i.val] u) := by
      intro hinj
      have hne : ∀ i j : Fin 5, i ≠ j → g^[i.val] u ≠ g^[j.val] u :=
        fun _ _ hij heq ↦ hij (hinj heq)
      have h13 : (g^[1] u, g^[3] u) ∉ R := fun h ↦
        hne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          (isLeftUnique_iff.mp hLU h (hiter_succ 2 u))
      have h31 : (g^[3] u, g^[1] u) ∉ R := fun h ↦
        hne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
          (isLeftUnique_iff.mp hLU h (hiter_succ 0 u))
      have h14 : (g^[1] u, g^[4] u) ∉ R := fun h ↦
        hne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
          (isLeftUnique_iff.mp hLU h (hiter_succ 3 u))
      have h41 : (g^[4] u, g^[1] u) ∉ R := fun h ↦
        hne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
          (isLeftUnique_iff.mp hLU h (hiter_succ 0 u))
      exact isIncompTrans_iff_forall_not_mem.mp hIT
        (incomp_iff.mpr ⟨h13, h31⟩) (incomp_iff.mpr ⟨h14, h41⟩) (hiter_succ 3 u)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, heq, hij⟩ := hnotinj
    have hwlog : ∀ a b : Fin 5, a.val < b.val → g^[a.val] u = g^[b.val] u →
        ∃ m : ℕ, 2 ≤ m ∧ m ≤ 4 ∧ g^[m] u = u := by
      intro a b hab hgab
      let m := b.val - a.val
      have hb : a.val + m = b.val := by omega
      have hgm : g^[m] u = u := by
        apply hginj.iterate a.val
        rw [← Function.iterate_add_apply, hb, hgab]
      have hm_ne_one : m ≠ 1 := fun hm1 ↦ by
        have hgu : g u = u := by simpa [hm1] using hgm
        have huu : (u, u) ∈ R := by
          have h := hg u
          rwa [hgu] at h
        exact hirr u huu
      have ha_lt := a.isLt; have hb_lt := b.isLt
      exact ⟨m, by omega, by omega, hgm⟩
    rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
    · exact hwlog i j hlt heq
    · exact absurd (Fin.ext heqv) hij
    · exact hwlog j i hgt heq.symm
  let x₀ : X := emb 0
  obtain ⟨m, hm2, hm4, hgm⟩ := hcycle x₀
  let C : Finset X := Finset.univ.image (fun k : Fin m ↦ g^[k.val] x₀)
  have hx₀_mem : x₀ ∈ C := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hgx₀_mem : g x₀ ∈ C := Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hC_closed : ∀ u ∈ C, g u ∈ C := by
    intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu
    by_cases hk : k.val + 1 < m
    · refine Finset.mem_image.mpr ⟨⟨k.val + 1, hk⟩, Finset.mem_univ _, ?_⟩
      exact Function.iterate_succ_apply' g k.val x₀
    · have hkeq : k.val + 1 = m := by have := k.isLt; omega
      have hgx : g (g^[k.val] x₀) = x₀ := by
        rw [← Function.iterate_succ_apply' g k.val x₀, Nat.succ_eq_add_one, hkeq, hgm]
      rwa [hgx]
  have hC_pred : ∀ u ∈ C, ∃ u' ∈ C, (u', u) ∈ R := by
    intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu
    by_cases hk0 : k.val = 0
    · refine ⟨g^[m - 1] x₀, Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hsucc : g (g^[m - 1] x₀) = g^[k.val] x₀ := by
        rw [← Function.iterate_succ_apply' g (m - 1) x₀, Nat.succ_eq_add_one,
          show m - 1 + 1 = m by omega, hgm, hk0]
        rfl
      have h := hg (g^[m - 1] x₀)
      rwa [hsucc] at h
    · refine ⟨g^[k.val - 1] x₀,
        Finset.mem_image.mpr ⟨⟨k.val - 1, by have := k.isLt; omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hsucc : g (g^[k.val - 1] x₀) = g^[k.val] x₀ := by
        rw [← Function.iterate_succ_apply' g (k.val - 1) x₀, Nat.succ_eq_add_one,
          show k.val - 1 + 1 = k.val by omega]
      have h := hg (g^[k.val - 1] x₀)
      rwa [hsucc] at h
  have hC_card : C.card < 5 := by
    have hle : C.card ≤ m := Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨y, hyC⟩ := exists_not_mem_finset_of_card_lt_five hcard hC_card
  obtain ⟨n, hn2, -, hgn⟩ := hcycle y
  let y' : X := g^[n - 1] y
  have hgy' : g y' = y := by
    dsimp only [y']
    rw [← Function.iterate_succ_apply' g (n - 1) y, Nat.succ_eq_add_one,
      show n - 1 + 1 = n by omega, hgn]
  have hy'y : (y', y) ∈ R := by
    have h := hg y'
    rwa [hgy'] at h
  have hy'C : y' ∉ C := fun hy' ↦ hyC (by have h := hC_closed y' hy'; rwa [hgy'] at h)
  have hincomp_C : ∀ u ∈ C, Incomp R y u := fun u hu ↦ by
    refine incomp_iff.mpr ⟨fun hyu ↦ ?_, fun huy ↦ ?_⟩
    · obtain ⟨u', hu'C, hu'u⟩ := hC_pred u hu
      exact hyC (isLeftUnique_iff.mp hLU hyu hu'u ▸ hu'C)
    · exact hy'C (isLeftUnique_iff.mp hLU huy hy'y ▸ hu)
  exact isIncompTrans_iff_forall_not_mem.mp hIT
    (hincomp_C x₀ hx₀_mem) (hincomp_C (g x₀) hgx₀_mem) (hg x₀)

/-- On a carrier `X` with `(5 : ℕ∞) ≤ ENat.card X`, no right-unique and left-serial relation is
incomparability-transitive. -/
theorem not_isIncompTrans_of_isRightUnique_of_isLeftSerial {R : SetRel X X}
    (hcard : (5 : ℕ∞) ≤ ENat.card X) (hRU : IsRightUnique R) (hLS : IsLeftSerial R) :
    ¬ IsIncompTrans R := fun hIT ↦
  not_isIncompTrans_of_isLeftUnique_of_isSerial hcard
    (isLeftUnique_inv.mpr hRU) (isSerial_inv.mpr hLS) (isIncompTrans_inv.mpr hIT)

end UniquenessAndCardinalityObstructions

/-! ### Sufficient conditions promoting `IsSemiOrd2` to `IsIncompTrans` -/

section SemiOrd2ToIncompTrans

variable {X : Type*}

private lemma not_incomp_chain_of_isSemiOrd2 {R : SetRel X X} (hS2 : IsSemiOrd2 R)
    {c x y z : X} (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R)
    (hcx : Incomp R c x) (hcy : Incomp R c y) (hcz : Incomp R c z) : False := by
  rcases isSemiOrd2_iff_not_incomp.mp hS2 (w := c) hxy hyz with h | h | h
  · exact h hcx
  · exact h hcy
  · exact h hcz

/-- Every left quasi-reflexive relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hLQ : IsLeftQuasiRefl R) : IsIncompTrans R :=
  isIncompTrans_iff_forall_not_mem.mpr fun _ _ _ hca hcb hab ↦
    not_incomp_chain_of_isSemiOrd2 hS2 (isLeftQuasiRefl_iff.mp hLQ hab) hab hca hca hcb

/-- Every right quasi-reflexive relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isRightQuasiRefl {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hRQ : IsRightQuasiRefl R) : IsIncompTrans R :=
  isIncompTrans_iff_forall_not_mem.mpr fun _ _ _ hca hcb hab ↦
    not_incomp_chain_of_isSemiOrd2 hS2 hab (isRightQuasiRefl_iff.mp hRQ hab) hca hcb hcb

/-- Every quasi-reflexive relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isQuasiRefl {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hQR : IsQuasiRefl R) : IsIncompTrans R :=
  isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl hS2 (isQuasiRefl_iff.mp hQR).1

/-- Every symmetric relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isSymm {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hS : R.IsSymm) : IsIncompTrans R :=
  isIncompTrans_iff_forall_not_mem.mpr fun _ _ _ hca hcb hab ↦
    not_incomp_chain_of_isSemiOrd2 hS2 hab (isSymm_iff.mp hS hab) hca hcb hca

/-- Every transitive and dense relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isTrans_of_isDense {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hT : R.IsTrans) (hD : IsDense R) : IsIncompTrans R :=
  isIncompTrans_iff_forall_not_mem.mpr fun _ _ c hca hcb hab ↦ by
    obtain ⟨a', haa', ha'b⟩ := isDense_iff_exists.mp hD hab
    have hnca' : ¬ Incomp R c a' :=
      fun hca' ↦ not_incomp_chain_of_isSemiOrd2 hS2 haa' ha'b hca hca' hcb
    rw [incomp_iff, not_and_or, not_not, not_not] at hnca'
    rcases hnca' with hca' | ha'c
    · exact (incomp_iff.mp hcb).1 (isTrans_iff.mp hT hca' ha'b)
    · exact (incomp_iff.mp hca).2 (isTrans_iff.mp hT haa' ha'c)

/-- Every left Euclidean relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isLeftEuclidean {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hLE : IsLeftEuclidean R) : IsIncompTrans R :=
  isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl hS2 hLE.isLeftQuasiRefl

/-- Every right Euclidean relation satisfying the second semi-order property is
incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_of_isEuclidean {R : SetRel X X}
    (hS2 : IsSemiOrd2 R) (hE : R.IsEuclidean) : IsIncompTrans R :=
  isIncompTrans_of_isSemiOrd2_of_isRightQuasiRefl hS2 (IsEuclidean.isRightQuasiRefl hE)

private lemma step_of_isAntiTrans_of_isQuasiTrans {R : SetRel X X}
    (hAT : IsAntiTrans R) (hQT : IsQuasiTrans R) {x y z : X}
    (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) :
    ((y, x) ∈ R ∨ (z, y) ∈ R) ∧ Incomp R x z := by
  classical
  have hor : (y, x) ∈ R ∨ (z, y) ∈ R := by
    by_contra h
    rw [not_or] at h
    exact isAntiTrans_iff.mp hAT hxy hyz (isQuasiTrans_iff.mp hQT hxy h.1 hyz h.2).1
  refine ⟨hor, incomp_iff.mpr ⟨isAntiTrans_iff.mp hAT hxy hyz, fun hzx ↦ ?_⟩⟩
  rcases hor with hyx | hzy
  · exact isAntiTrans_iff.mp hAT hyz hzx hyx
  · exact isAntiTrans_iff.mp hAT hzx hxy hzy

/-- Every anti-transitive, quasi-transitive, left-serial, and right-serial relation satisfying the
second semi-order property is incomparability-transitive. -/
theorem isIncompTrans_of_isSemiOrd2_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial
    {R : SetRel X X} (hS2 : IsSemiOrd2 R) (hAT : IsAntiTrans R) (hQT : IsQuasiTrans R)
    (hLS : IsLeftSerial R) (hS : R.IsSerial) : IsIncompTrans R := by
  classical
  refine isIncompTrans_iff_forall_not_mem.mpr fun a b c hca hcb hab ↦ ?_
  have hnba : (b, a) ∉ R :=
    fun hba ↦ not_incomp_chain_of_isSemiOrd2 hS2 hab hba hca hcb hca
  obtain ⟨a', ha'a⟩ := isLeftSerial_iff.mp hLS a
  obtain ⟨b', hbb'⟩ := isSerial_iff.mp hS b
  obtain ⟨ha'a_or, ha'b⟩ := step_of_isAntiTrans_of_isQuasiTrans hAT hQT ha'a hab
  have haa' : (a, a') ∈ R := ha'a_or.resolve_right hnba
  obtain ⟨hb'b_or, hab'⟩ := step_of_isAntiTrans_of_isQuasiTrans hAT hQT hab hbb'
  have hb'b : (b', b) ∈ R := hb'b_or.resolve_left hnba
  have hcomp_a'b' : (a', b') ∈ R ∨ (b', a') ∈ R := by
    by_contra h
    rw [not_or] at h
    exact not_incomp_chain_of_isSemiOrd2 hS2 ha'a haa'
      (incomp_iff.mpr ⟨h.2, h.1⟩) hab'.symm (incomp_iff.mpr ⟨h.2, h.1⟩)
  have hcomp_a'c : (a', c) ∈ R ∨ (c, a') ∈ R := by
    by_contra h
    rw [not_or] at h
    exact not_incomp_chain_of_isSemiOrd2 hS2 ha'a haa'
      (incomp_iff.mpr ⟨h.2, h.1⟩) hca (incomp_iff.mpr ⟨h.2, h.1⟩)
  have hcomp_b'c : (b', c) ∈ R ∨ (c, b') ∈ R := by
    by_contra h
    rw [not_or] at h
    exact not_incomp_chain_of_isSemiOrd2 hS2 hb'b hbb'
      (incomp_iff.mpr ⟨h.2, h.1⟩) hcb (incomp_iff.mpr ⟨h.2, h.1⟩)
  rcases hcomp_a'c with ha'c | hca' <;> rcases hcomp_b'c with hb'c | hcb'
  · rcases hcomp_a'b' with ha'b' | hb'a'
    · exact isAntiTrans_iff.mp hAT ha'b' hb'c ha'c
    · exact isAntiTrans_iff.mp hAT hb'a' ha'c hb'c
  · obtain ⟨-, ha'b'_inc⟩ := step_of_isAntiTrans_of_isQuasiTrans hAT hQT ha'c hcb'
    exact hcomp_a'b'.elim (incomp_iff.mp ha'b'_inc).1 (incomp_iff.mp ha'b'_inc).2
  · obtain ⟨-, hb'a'_inc⟩ := step_of_isAntiTrans_of_isQuasiTrans hAT hQT hb'c hca'
    exact hcomp_a'b'.elim (incomp_iff.mp hb'a'_inc).2 (incomp_iff.mp hb'a'_inc).1
  · rcases hcomp_a'b' with ha'b' | hb'a'
    · exact isAntiTrans_iff.mp hAT hca' ha'b' hcb'
    · exact isAntiTrans_iff.mp hAT hcb' hb'a' hca'

/-- For a left quasi-reflexive relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isLeftQuasiRefl {R : SetRel X X}
    (hLQ : IsLeftQuasiRefl R) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isLeftQuasiRefl hS2 hLQ, isSemiOrd2_of_isIncompTrans⟩

/-- For a right quasi-reflexive relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isRightQuasiRefl {R : SetRel X X}
    (hRQ : IsRightQuasiRefl R) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isRightQuasiRefl hS2 hRQ, isSemiOrd2_of_isIncompTrans⟩

/-- For a quasi-reflexive relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isQuasiRefl {R : SetRel X X}
    (hQR : IsQuasiRefl R) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isQuasiRefl hS2 hQR, isSemiOrd2_of_isIncompTrans⟩

/-- For a symmetric relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isSymm {R : SetRel X X} (hS : R.IsSymm) :
    IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isSymm hS2 hS, isSemiOrd2_of_isIncompTrans⟩

/-- For a transitive and dense relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isTrans_of_isDense {R : SetRel X X}
    (hT : R.IsTrans) (hD : IsDense R) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isTrans_of_isDense hS2 hT hD,
    isSemiOrd2_of_isIncompTrans⟩

/-- For a left Euclidean relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isLeftEuclidean {R : SetRel X X}
    (hLE : IsLeftEuclidean R) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isLeftEuclidean hS2 hLE, isSemiOrd2_of_isIncompTrans⟩

/-- For a right Euclidean relation, the second semi-order property is equivalent to
incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isEuclidean {R : SetRel X X} (hE : R.IsEuclidean) :
    IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_of_isEuclidean hS2 hE, isSemiOrd2_of_isIncompTrans⟩

/-- For an anti-transitive, quasi-transitive, left-serial, and right-serial relation, the second
semi-order property is equivalent to incomparability-transitivity. -/
theorem isSemiOrd2_iff_isIncompTrans_of_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial
    {R : SetRel X X} (hAT : IsAntiTrans R) (hQT : IsQuasiTrans R)
    (hLS : IsLeftSerial R) (hS : R.IsSerial) : IsSemiOrd2 R ↔ IsIncompTrans R :=
  ⟨fun hS2 ↦ isIncompTrans_of_isSemiOrd2_isAntiTrans_isQuasiTrans_isLeftSerial_isSerial
      hS2 hAT hQT hLS hS,
    isSemiOrd2_of_isIncompTrans⟩

/-- Singleton relation `{(0, 2)}` on `Fin 3`, witnessing that the second semi-order property does
not imply incomparability-transitivity without an additional hypothesis. -/
def incTrans14Fin3Rel : SetRel (Fin 3) (Fin 3) := {(0, 2)}

/-- Definitional expansion of `incTrans14Fin3Rel`. -/
lemma incTrans14Fin3Rel_def : incTrans14Fin3Rel = ({(0, 2)} : SetRel (Fin 3) (Fin 3)) := rfl

/-- Membership characterization for `incTrans14Fin3Rel`. -/
@[scoped simp, grind =] theorem mem_incTrans14Fin3Rel_iff {p : Fin 3 × Fin 3} :
    p ∈ incTrans14Fin3Rel ↔ p = (0, 2) := by
  simp [incTrans14Fin3Rel_def]

/-- On `Fin 3`, `incTrans14Fin3Rel` satisfies the second semi-order property, yet is not
incomparability-transitive. -/
theorem incTrans14Fin3Rel_isSemiOrd2_and_not_isIncompTrans :
    IsSemiOrd2 incTrans14Fin3Rel ∧ ¬ IsIncompTrans incTrans14Fin3Rel := by
  refine ⟨isSemiOrd2_iff.mpr fun _ x y z hxy hyz ↦ ?_, fun hIT ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_incTrans14Fin3Rel_iff.mp hxy)
    obtain ⟨h20, -⟩ := Prod.mk.inj (mem_incTrans14Fin3Rel_iff.mp hyz)
    exact absurd h20 (by decide)
  · have h := isIncompTrans_iff.mp hIT (x := 0) (y := 1) (z := 2)
      (by simp) (by simp) (by simp) (by simp)
    exact h.1 (by simp)

end SemiOrd2ToIncompTrans

end Papers.arxiv_1806_05036
