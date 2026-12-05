module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatien Gaparayi, Sylvain Attan, A. Nourou
   Issa, "On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras", arXiv:1805.04998v1,
   https://arxiv.org/abs/1805.04998. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.HomSuperalgebra.Basic

/-!
# Preliminaries on Hom-Superalgebras, Hom-Leibniz, Hom-Akivis, and Hom-Lie-Yamaguti Superalgebras

Formalization of Sections 1 and 2 of Donatien Gaparayi, Sylvain Attan, and A. Nourou Issa,
*On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras* (`arXiv:1805.04998v1`), stated directly on
canonical `TauCeti`, `Superalgebra`, and `HomSuperalgebra` carriers.

## Main declarations

- `Papers.arxiv_1805_04998.evenGradedMap_iff`,
  `Papers.arxiv_1805_04998.oddGradedMap_iff`: componentwise criteria for even (`q = 0`) and odd
  (`q = 1`) linear maps between `ZMod 2`-graded modules (Definition 2.1 `(i)`).
- `Papers.arxiv_1805_04998.multiplicativeBinaryHomSuperalgebra_iff_nary`,
  `Papers.arxiv_1805_04998.multiplicativeTernaryHomSuperalgebra_iff_nary`: binary (`n = 2`) and
  ternary (`n = 3`) multiplicative Hom-superalgebras as specializations of `IsNaryHomSuperalgebra`
  (Definition 2.1 `(ii)`).
- `Papers.arxiv_1805_04998.homAssociativeSuper_id_iff`,
  `Papers.arxiv_1805_04998.homLieSuperalgebra_id_iff`: untwisted (`α = LinearMap.id`)
  specializations of Hom-associative and Hom-Lie superalgebras (Definition 2.2, Eqs. (3)–(4)).
- `Papers.arxiv_1805_04998.leftToRightHomLeibniz_iff`,
  `Papers.arxiv_1805_04998.leftHomLeibniz_homAssociator_eq`,
  `Papers.arxiv_1805_04998.leftHomLeibniz_purelyEven_id_iff`: flip duality between left and
  right Hom-Leibniz superalgebras, the Hom-associator identity (Eq. (7)), and recovery
  of ordinary left Leibniz algebras (Definition 2.3, Eq. (5) and Remark 2.4, Eq. (6)).
- `Papers.arxiv_1805_04998.superCommHomAssociator_isHomAkivisSuperalgebra`: the
  supercommutator-Hom-associator superalgebra of a multiplicative non-Hom-associative
  superalgebra is a Hom-Akivis superalgebra (Definition 2.5, unnumbered line 180 display and
  Eq. (8); Proposition 2.6).
- `Papers.arxiv_1805_04998.homLieYamagutiSuperalgebra_zero_tern_iff`,
  `Papers.arxiv_1805_04998.homLieYamagutiSuperalgebra_purelyEven_iff`: reductions of
  Hom-Lie-Yamaguti superalgebras `(SHLY1)`–`(SHLY8)` to Hom-Lie superalgebras and ordinary
  Hom-Lie-Yamaguti algebras (Definition 2.7 and Section 1).

## Source correspondence

- `main.tex` (`arXiv:1805.04998v1`):
  Section 1 (Eqs. (1)–(2), `(HLY1)`–`(HLY8)`) and Section 2 (Definition 2.1, Definition 2.2 with
  Eqs. (3)–(4), Definition 2.3 with Eq. (5), Remark 2.4 with Eq. (6), Eq. (7), Definition 2.5 with
  unnumbered line 180 display and Eq. (8), Proposition 2.6, Definition 2.7).

## Formalization Notes

- Definition 2.5 (`main.tex:180-182`, unnumbered first display and Eq. (8)) omits the minus sign in
  graded skew-symmetry `[x, y] = -(-1)^{|x||y|}[y, x]` and the `(-1)^{|x||z|}` factor on
  `J_\alpha(x, y, z)` in the Hom-super Akivis identity; see `Papers/arxiv_1805_04998/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1805_04998

open _root_.Superalgebra PaperLib.Superalgebra PaperLib.HomSuperalgebra

/-! ### 1. Graded linear maps and multiplicative `n`-ary Hom-superalgebras (Definition 2.1) -/

section GradedMaps
variable {R A A' : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A']

/-- Characterization of an even linear map `f : A →ₗ[R] A'` between `ZMod 2`-graded modules:
`f(A_i) ⊆ A'_i` for `i : ZMod 2` (Definition 2.1 `(i)`). -/
theorem evenGradedMap_iff (𝒜 : ZMod 2 → Submodule R A) (𝒜' : ZMod 2 → Submodule R A')
    (f : A →ₗ[R] A') :
    TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜' 0 ↔ ∀ (i : ZMod 2) (x : A), x ∈ 𝒜 i → f x ∈ 𝒜' i := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  simp only [add_zero]

/-- Characterization of an odd linear map `f : A →ₗ[R] A'` between `ZMod 2`-graded modules:
`f(A_i) ⊆ A'_{i + 1}` for `i : ZMod 2` (Definition 2.1 `(i)`). -/
theorem oddGradedMap_iff (𝒜 : ZMod 2 → Submodule R A) (𝒜' : ZMod 2 → Submodule R A')
    (f : A →ₗ[R] A') :
    TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜' 1 ↔
      ∀ (i : ZMod 2) (x : A), x ∈ 𝒜 i → f x ∈ 𝒜' (i + 1) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]

end GradedMaps

section NaryHomSuperalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Multiplicative binary Hom-superalgebras coincide with `2`-ary multiplicative
Hom-superalgebras (Definition 2.1 `(ii)`, `n = 2`). -/
theorem multiplicativeBinaryHomSuperalgebra_iff_nary (𝒜 : ZMod 2 → Submodule R A)
    (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomSuperalgebra 𝒜 mul α ↔ IsNaryHomSuperalgebra 𝒜 (bilinToMultilinear mul) α :=
  isHomSuperalgebra_iff_isNaryHomSuperalgebra 𝒜 mul α

/-- Multiplicative ternary Hom-superalgebras coincide with `3`-ary multiplicative
Hom-superalgebras (Definition 2.1 `(ii)`, `n = 3`). -/
theorem multiplicativeTernaryHomSuperalgebra_iff_nary (𝒜 : ZMod 2 → Submodule R A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsTernaryHomSuperalgebra 𝒜 tern α ↔
      IsNaryHomSuperalgebra 𝒜 (trilinToMultilinear tern) α :=
  isTernaryHomSuperalgebra_iff_isNaryHomSuperalgebra 𝒜 tern α

end NaryHomSuperalgebra

/-! ### 2. Hom-associative and Hom-Lie superalgebras (Definition 2.2, Eqs. (3)–(4)) -/

section HomAssociativeAndLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- At `α = LinearMap.id`, Hom-associative superalgebras reduce to associative superalgebras
(Definition 2.2 `(ii)`). -/
theorem homAssociativeSuper_id_iff (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (mul : A →ₗ[R] A →ₗ[R] A) :
    IsHomAssociativeSuper 𝒜 mul LinearMap.id ↔ IsAssociativeSuper 𝒜 mul :=
  isHomAssociativeSuper_id_iff 𝒜 mul

/-- At `α = LinearMap.id`, Hom-Lie superalgebras reduce to Lie superalgebras
(Definition 2.2 `(iv)`). -/
theorem homLieSuperalgebra_id_iff (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (mul : A →ₗ[R] A →ₗ[R] A) :
    IsHomLieSuperalgebra 𝒜 mul LinearMap.id ↔
      ∃ inst : LieSuperalgebra R 𝒜, inst.bracket = mul :=
  isHomLieSuperalgebra_id_iff 𝒜 mul

end HomAssociativeAndLie

/-! ### 3. Left and right Hom-Leibniz superalgebras (Definition 2.3 and Remark 2.4) -/

section HomLeibniz
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Dual correspondence between left and right Hom-Leibniz superalgebras via `x · y = y * x`
(Definition 2.3, Eq. (5) and Remark 2.4, Eq. (6)). -/
theorem leftToRightHomLeibniz_iff (𝒜 : ZMod 2 → Submodule R L)
    (mul : L →ₗ[R] L →ₗ[R] L) (α : L →ₗ[R] L) :
    IsLeftHomLeibnizSuperalgebra 𝒜 mul α ↔ IsRightHomLeibnizSuperalgebra 𝒜 mul.flip α :=
  isRightHomLeibnizSuperalgebra_flip_iff 𝒜 mul α

/-- In a left Hom-Leibniz superalgebra, the Hom-associator satisfies
`as_α(x, y, z) = -(-1)^{|x||y|} α(y) * (x * z)` (Eq. (7)). -/
theorem leftHomLeibniz_homAssociator_eq {𝒜 : ZMod 2 → Submodule R L}
    {mul : L →ₗ[R] L →ₗ[R] L} {α : L →ₗ[R] L}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : L) :
    homAssociator mul α x y z = -(koszulSign i j • mul (α y) (mul x z)) :=
  h.homAssociator_eq hx hy z

/-- At `α = LinearMap.id` on `purelyEvenGrading R L`, `IsLeftHomLeibnizSuperalgebra` recovers
ordinary left Leibniz algebras (Section 1, Equation `(1)`). -/
theorem leftHomLeibniz_purelyEven_id_iff (mul : L →ₗ[R] L →ₗ[R] L) :
    IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R L) mul LinearMap.id ↔
      ∃ (instR : LeftLeibnizRing L) (_ : @LeftLeibnizAlgebra R L _ instR),
        instR.toAddCommGroup = ‹AddCommGroup L› ∧
          (∀ x y : L, @Bracket.bracket L L instR.toBracket x y = mul x y) :=
  isLeftHomLeibnizSuperalgebra_purelyEvenGrading_id_iff mul

end HomLeibniz

/-! ### 4. Hom-Akivis and Hom-Lie-Yamaguti superalgebras (Definitions 2.5, 2.7, Prop. 2.6) -/

section HomAkivisAndYamaguti
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Proposition 2.6**: the supercommutator-Hom-associator superalgebra
`(A, 𝒜, unnormSuperComm 𝒜 mul, homAssociator mul α, α)` of any multiplicative
non-Hom-associative superalgebra `(A, 𝒜, mul, α)` is a Hom-Akivis superalgebra
(Definition 2.5, unnumbered line 180 display and Eq. (8)). -/
theorem superCommHomAssociator_isHomAkivisSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsHomSuperalgebra 𝒜 mul α) :
    IsHomAkivisSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (homAssociator mul α) α :=
  h.isHomAkivisSuperalgebra_unnormSuperComm_homAssociator 𝒜

/-- When the ternary bracket vanishes (`tern = 0`), a Hom-Lie-Yamaguti superalgebra reduces to a
Hom-Lie superalgebra (Definition 2.7 and Section 1). -/
theorem homLieYamagutiSuperalgebra_zero_tern_iff (𝒜 : ZMod 2 → Submodule R A)
    (br : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieYamagutiSuperalgebra 𝒜 br 0 α ↔ IsHomLieSuperalgebra 𝒜 br α :=
  isHomLieYamagutiSuperalgebra_zero_tern_iff 𝒜 br α

/-- On `purelyEvenGrading R A`, `IsHomLieYamagutiSuperalgebra` reduces to the defining identities
`(HLY1)`–`(HLY8)` of an ordinary Hom-Lie-Yamaguti algebra (Section 1). -/
theorem homLieYamagutiSuperalgebra_purelyEven_iff (br : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieYamagutiSuperalgebra (purelyEvenGrading R A) br tern α ↔
      (∀ x y : A, α (br x y) = br (α x) (α y)) ∧
      (∀ x y z : A, α (tern x y z) = tern (α x) (α y) (α z)) ∧
      (∀ x y : A, br x y = -br y x) ∧
      (∀ x y z : A, tern x y z = -tern y x z) ∧
      (∀ x y z : A, (br (br x y) (α z) + tern x y z) +
        (br (br y z) (α x) + tern y z x) + (br (br z x) (α y) + tern z x y) = 0) ∧
      (∀ x y z u : A, tern (br x y) (α z) (α u) + tern (br y z) (α x) (α u) +
        tern (br z x) (α y) (α u) = 0) ∧
      (∀ x y u v : A, tern (α x) (α y) (br u v) =
        br (tern x y u) (α (α v)) + br (α (α u)) (tern x y v)) ∧
      (∀ x y u v w : A, tern (α (α x)) (α (α y)) (tern u v w) =
        tern (tern x y u) (α (α v)) (α (α w)) +
          tern (α (α u)) (tern x y v) (α (α w)) +
          tern (α (α u)) (α (α v)) (tern x y w)) :=
  isHomLieYamagutiSuperalgebra_purelyEvenGrading_iff br tern α

end HomAkivisAndYamaguti

end Papers.arxiv_1805_04998
