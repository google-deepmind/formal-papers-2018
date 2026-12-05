module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sylvain Attan, "Bimodules over Hom-Jordan and Hom-alternative algebras", arXiv:1804.00835 (v1),
https://arxiv.org/abs/1804.00835. Original paper copyright (c) 2018 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.HomAlgebra.Bimodule

/-!
# Bimodules over Hom-Alternative Algebras

Formalization of Section 3 of Sylvain Attan, *Bimodules over Hom-Jordan and Hom-alternative
algebras* (`arXiv:1804.00835v1`): left and right modules over Hom-alternative algebras
(Definition 3.1), bimodules over Hom-alternative algebras (Definition 3.2), their
characteristic-not-two characterization (Remark 3.3), the regular and untwisted examples
(Example 3.4), the twisted bimodule sequence $V^{(n)}$ (Proposition 3.5), Yau twisting of
bimodules over ordinary alternative algebras (Theorem 3.6 and Corollary 3.7), the diagonal
right-associator lemma $\mathrm{as}_{A,V}(v, a, a) = 0$ (Lemma 3.8), and the split null extension
theorem $A \oplus V$ (Theorem 3.9).

## Main declarations

- `Papers.arxiv_1804_00835.IsHomAltLeftModule`, `Papers.arxiv_1804_00835.IsHomAltRightModule`:
  left and right modules over a Hom-alternative algebra.
- `Papers.arxiv_1804_00835.IsHomAltBimodule`,
  `Papers.arxiv_1804_00835.isHomAltBimodule_iff_skew_and_diag`: bimodules over a Hom-alternative
  algebra and their equivalent characterization when `2` is invertible.
- `Papers.arxiv_1804_00835.isHomAltBimodule_regular`,
  `Papers.arxiv_1804_00835.isHomAltBimodule_ofOrdinary`: regular bimodule on $(A, \alpha_A)$ and
  untwisted bimodule $(M, \mathrm{id}_M)$ over an ordinary alternative algebra.
- `Papers.arxiv_1804_00835.isHomAltBimodule_twistPow`: twisted bimodule sequence $V^{(n)}$ with
  $\rho_l^{(n)} = \rho_l \circ (\alpha_A^n \otimes \mathrm{id}_V)$ and
  $\rho_r^{(n)} = \rho_r \circ (\mathrm{id}_V \otimes \alpha_A^n)$.
- `Papers.arxiv_1804_00835.yauTwistBimodule`,
  `Papers.arxiv_1804_00835.isHomAltBimodule_yauTwistBimodule`,
  `Papers.arxiv_1804_00835.isHomAltBimodule_yauTwistBimodule_twistPow`: Yau deformation of a
  bimodule over an ordinary alternative algebra into a bimodule over $A_{\alpha_A}$ and its
  $n$-fold twisted family.
- `Papers.arxiv_1804_00835.IsHomAltBimodule.modAssocR_swap`,
  `Papers.arxiv_1804_00835.IsHomAltBimodule.modAssocR_diag`,
  `Papers.arxiv_1804_00835.IsHomAltBimodule.modAssocL_diag`: right-alternating associator
  identities.
- `Papers.arxiv_1804_00835.isHomAlternative_splitNullExt`: the split null extension $A \oplus V$
  of a Hom-alternative algebra by a Hom-alternative bimodule is Hom-alternative.

## Source correspondence

- `main.tex` (Section 3, `arXiv:1804.00835v1`):
  - Definition 3.1 (lines 193–207) — `IsHomAltLeftModule`, `IsHomAltRightModule`
  - Definition 3.2 (lines 209–226) — `IsHomAltBimodule`, `HomAlgebra.BimoduleAction.Hom`
  - Remark 3.3 (lines 227–236) — `isHomAltBimodule_iff_skew_and_diag`
  - Example 3.4 (lines 237–240) — `isHomAltBimodule_regular`, `isHomAltBimodule_ofOrdinary`
  - Proposition 3.5 (lines 243–267) — `isHomAltBimodule_twistPow`
  - Theorem 3.6 (lines 271–284) — `yauTwistBimodule`, `isHomAltBimodule_yauTwistBimodule`
  - Corollary 3.7 (lines 285–297) — `isHomAltBimodule_yauTwistBimodule_twistPow`,
    `yauTwistBimodule_twistPow_left_act`, `yauTwistBimodule_twistPow_right_act`
  - Lemma 3.8 (lines 299–309) — `IsHomAltBimodule.modAssocR_swap`,
    `IsHomAltBimodule.modAssocR_diag`
  - Theorem 3.9 (lines 313–348) — `isHomAlternative_splitNullExt`
-/

public section

universe u v w

namespace Papers.arxiv_1804_00835

open HomAlgebra
open scoped Papers.arxiv_1804_00835

section HomAlternativeModules

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- A *left module over a Hom-alternative algebra* `H` is a left structure map `ρ` on a
Hom-module `M` satisfying `as_{A,V}(x, y, v) = -as_{A,V}(y, x, v)` for all `x, y : A` and
`v : V`. -/
class IsHomAltLeftModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    Prop where
  /-- Skew-symmetry in the two algebra arguments: `as_{A,V}(x, y, v) = -as_{A,V}(y, x, v)`. -/
  modAssocL_swap : ∀ (x y : A) (v : V),
    BimoduleAction.modAssocL ρ x y v = -BimoduleAction.modAssocL ρ y x v

/-- Characterization of `IsHomAltLeftModule`. -/
theorem isHomAltLeftModule_iff {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    IsHomAltLeftModule ρ ↔
      ∀ (x y : A) (v : V), BimoduleAction.modAssocL ρ x y v = -BimoduleAction.modAssocL ρ y x v :=
  ⟨fun h ↦ h.modAssocL_swap, fun h ↦ ⟨h⟩⟩

/-- A *right module over a Hom-alternative algebra* `H` is a right structure map `ρ` on a
Hom-module `M` satisfying `as_{A,V}(v, x, y) = -as_{A,V}(v, y, x)` for all `x, y : A` and
`v : V`. -/
class IsHomAltRightModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    Prop where
  /-- Skew-symmetry in the two algebra arguments: `as_{A,V}(v, x, y) = -as_{A,V}(v, y, x)`. -/
  modAssocR_swap : ∀ (v : V) (x y : A),
    BimoduleAction.modAssocR ρ v x y = -BimoduleAction.modAssocR ρ v y x

/-- Characterization of `IsHomAltRightModule`. -/
theorem isHomAltRightModule_iff {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    IsHomAltRightModule ρ ↔
      ∀ (v : V) (x y : A), BimoduleAction.modAssocR ρ v x y = -BimoduleAction.modAssocR ρ v y x :=
  ⟨fun h ↦ h.modAssocR_swap, fun h ↦ ⟨h⟩⟩

/-- Every left module over a Hom-associative algebra is a left Hom-alternative module. -/
instance (priority := 100) isHomAltLeftModule_of_homAssoc
    {H : HomAlgebra R A} {M : HomModule R V} {ρ : LeftAction H M} [IsHomAssocLeftModule ρ] :
    IsHomAltLeftModule ρ where
  modAssocL_swap x y v := by
    simp only [IsHomAssocLeftModule.modAssocL_eq_zero, neg_zero]

/-- Every right module over a Hom-associative algebra is a right Hom-alternative module. -/
instance (priority := 100) isHomAltRightModule_of_homAssoc
    {H : HomAlgebra R A} {M : HomModule R V} {ρ : RightAction H M} [IsHomAssocRightModule ρ] :
    IsHomAltRightModule ρ where
  modAssocR_swap v x y := by
    simp only [IsHomAssocRightModule.modAssocR_eq_zero, neg_zero]

/-- A *bimodule over a Hom-alternative algebra* `H` is a bimodule action `B = (ρ_l, ρ_r)` on a
Hom-module `M = (V, α_V)` satisfying
`as_{A,V}(a, v, b) = -as_{A,V}(v, a, b) = as_{A,V}(b, a, v) = -as_{A,V}(a, b, v)`
for all `a, b : A` and `v : V`. -/
class IsHomAltBimodule {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    Prop where
  /-- `as_{A,V}(a, v, b) = -as_{A,V}(v, a, b)`. -/
  modAssocM_eq_neg_modAssocR : ∀ (a b : A) (v : V),
    BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocR B.right v a b
  /-- `-as_{A,V}(v, a, b) = as_{A,V}(b, a, v)`. -/
  neg_modAssocR_eq_modAssocL_swap : ∀ (a b : A) (v : V),
    -BimoduleAction.modAssocR B.right v a b = BimoduleAction.modAssocL B.left b a v
  /-- `as_{A,V}(b, a, v) = -as_{A,V}(a, b, v)`. -/
  modAssocL_swap : ∀ (a b : A) (v : V),
    BimoduleAction.modAssocL B.left b a v = -BimoduleAction.modAssocL B.left a b v

/-- Characterization of `IsHomAltBimodule`. -/
theorem isHomAltBimodule_iff {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    IsHomAltBimodule B ↔
      (∀ (a b : A) (v : V),
        BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocR B.right v a b) ∧
      (∀ (a b : A) (v : V),
        -BimoduleAction.modAssocR B.right v a b = BimoduleAction.modAssocL B.left b a v) ∧
      (∀ (a b : A) (v : V),
        BimoduleAction.modAssocL B.left b a v = -BimoduleAction.modAssocL B.left a b v) :=
  ⟨fun h ↦ ⟨h.modAssocM_eq_neg_modAssocR, h.neg_modAssocR_eq_modAssocL_swap, h.modAssocL_swap⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- In a Hom-alternative bimodule, the left structure map is a left Hom-alternative module. -/
instance (priority := 100) IsHomAltBimodule.toIsHomAltLeftModule
    {H : HomAlgebra R A} {M : HomModule R V} {B : BimoduleAction H M} [IsHomAltBimodule B] :
    IsHomAltLeftModule B.left where
  modAssocL_swap x y v := IsHomAltBimodule.modAssocL_swap y x v

/-- In a Hom-alternative bimodule, `as_{A,V}(a, v, b) = -as_{A,V}(a, b, v)`. -/
theorem IsHomAltBimodule.modAssocM_eq_neg_modAssocL {H : HomAlgebra R A} {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomAltBimodule B] (a b : A) (v : V) :
    BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocL B.left a b v := by
  rw [IsHomAltBimodule.modAssocM_eq_neg_modAssocR,
    IsHomAltBimodule.neg_modAssocR_eq_modAssocL_swap,
    IsHomAltBimodule.modAssocL_swap]

/-- In a Hom-alternative bimodule, the right module Hom-associator is alternating in its two
algebra arguments: `as_{A,V}(v, a, b) = -as_{A,V}(v, b, a)`. -/
theorem IsHomAltBimodule.modAssocR_swap {H : HomAlgebra R A} {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomAltBimodule B] (v : V) (a b : A) :
    BimoduleAction.modAssocR B.right v a b = -BimoduleAction.modAssocR B.right v b a := by
  have h1 : -BimoduleAction.modAssocR B.right v a b = BimoduleAction.modAssocM B a v b :=
    (IsHomAltBimodule.modAssocM_eq_neg_modAssocR a b v).symm
  have h2 : BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocL B.left a b v :=
    IsHomAltBimodule.modAssocM_eq_neg_modAssocL a b v
  have h3 : -BimoduleAction.modAssocR B.right v b a = BimoduleAction.modAssocL B.left a b v :=
    IsHomAltBimodule.neg_modAssocR_eq_modAssocL_swap b a v
  have h4 : -BimoduleAction.modAssocR B.right v a b = BimoduleAction.modAssocR B.right v b a := by
    rw [h1, h2, ← h3, neg_neg]
  exact neg_eq_iff_eq_neg.mp h4

/-- In a Hom-alternative bimodule, the right structure map is a right Hom-alternative module. -/
instance (priority := 100) IsHomAltBimodule.toIsHomAltRightModule
    {H : HomAlgebra R A} {M : HomModule R V} {B : BimoduleAction H M} [IsHomAltBimodule B] :
    IsHomAltRightModule B.right where
  modAssocR_swap := IsHomAltBimodule.modAssocR_swap

/-- In a Hom-alternative bimodule, `as_{A,V}(a, v, b) = -as_{A,V}(b, v, a)`. -/
theorem IsHomAltBimodule.modAssocM_swap {H : HomAlgebra R A} {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomAltBimodule B] (a b : A) (v : V) :
    BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocM B b v a := by
  rw [IsHomAltBimodule.modAssocM_eq_neg_modAssocR, IsHomAltBimodule.modAssocM_eq_neg_modAssocR,
    IsHomAltBimodule.modAssocR_swap v a b, neg_neg]

end HomAlternativeModules

private lemma eq_zero_of_eq_neg_of_invertible_two (R : Type u) [CommRing R] [Invertible (2 : R)]
    {M : Type w} [AddCommGroup M] [Module R M] {x : M} (hx : x = -x) :
    x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hx
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2

section HomAlternativeDiag

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- When `2` is invertible in `R` (in particular over any field of characteristic `0`),
the diagonal left module Hom-associator vanishes: `as_{A,V}(a, a, v) = 0`. -/
theorem IsHomAltBimodule.modAssocL_diag [Invertible (2 : R)]
    {H : HomAlgebra R A} {M : HomModule R V} {B : BimoduleAction H M} [IsHomAltBimodule B]
    (a : A) (v : V) :
    BimoduleAction.modAssocL B.left a a v = 0 :=
  eq_zero_of_eq_neg_of_invertible_two R (IsHomAltBimodule.modAssocL_swap (B := B) a a v)

/-- When `2` is invertible in `R`, the diagonal right module Hom-associator of a Hom-alternative
bimodule vanishes: `as_{A,V}(v, a, a) = 0`. -/
theorem IsHomAltBimodule.modAssocR_diag [Invertible (2 : R)]
    {H : HomAlgebra R A} {M : HomModule R V} {B : BimoduleAction H M} [IsHomAltBimodule B]
    (v : V) (a : A) :
    BimoduleAction.modAssocR B.right v a a = 0 :=
  eq_zero_of_eq_neg_of_invertible_two R (IsHomAltBimodule.modAssocR_swap (B := B) v a a)

/-- When `2` is invertible in `R`, the Hom-alternative bimodule relations are equivalent to
`as_{A,V}(a, v, b) = -as_{A,V}(v, a, b) = as_{A,V}(b, a, v)` together with
`as_{A,V}(a, a, v) = 0`. -/
theorem isHomAltBimodule_iff_skew_and_diag [Invertible (2 : R)]
    {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    IsHomAltBimodule B ↔
      (∀ (a b : A) (v : V),
        BimoduleAction.modAssocM B a v b = -BimoduleAction.modAssocR B.right v a b) ∧
      (∀ (a b : A) (v : V),
        -BimoduleAction.modAssocR B.right v a b = BimoduleAction.modAssocL B.left b a v) ∧
      (∀ (a : A) (v : V), BimoduleAction.modAssocL B.left a a v = 0) := by
  constructor
  · intro h
    exact ⟨h.modAssocM_eq_neg_modAssocR, h.neg_modAssocR_eq_modAssocL_swap,
      fun a v ↦ IsHomAltBimodule.modAssocL_diag a v⟩
  · rintro ⟨h1, h2, hdiag⟩
    refine ⟨h1, h2, fun a b v ↦ ?_⟩
    have hsum := hdiag (a + b) v
    rw [BimoduleAction.modAssocL_add_left, BimoduleAction.modAssocL_add_mid,
      BimoduleAction.modAssocL_add_mid, hdiag a v, hdiag b v, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum

/-- Every Hom-alternative algebra `H` is an `H`-bimodule over itself via the regular actions
`ρ_l = ρ_r = μ`. -/
instance isHomAltBimodule_regular (H : HomAlgebra R A) [H.IsHomAlternative] :
    IsHomAltBimodule (BimoduleAction.regular H) where
  modAssocM_eq_neg_modAssocR a b v :=
    IsLeftHomAlternative.homAssociator_swap_left (H := H) a v b
  neg_modAssocR_eq_modAssocL_swap a b v := by
    change -H.homAssociator v a b = H.homAssociator b a v
    rw [IsHomAlternative.homAssociator_swap_outer (H := H) v a b, neg_neg]
  modAssocL_swap a b v :=
    IsLeftHomAlternative.homAssociator_swap_left (H := H) b a v

/-- Twisting any Hom-alternative bimodule `B` over `H` by `α_A^n` via
`ρ_l^(n) = ρ_l ∘ (α_A^n ⊗ id_V)` and `ρ_r^(n) = ρ_r ∘ (id_V ⊗ α_A^n)` yields an `H`-bimodule
`V^(n)` for every `n : ℕ`. -/
instance isHomAltBimodule_twistPow {H : HomAlgebra R A} {M : HomModule R V}
    (B : BimoduleAction H M) [IsHomAltBimodule B] (n : ℕ) :
    IsHomAltBimodule (B.twistPow n) where
  modAssocM_eq_neg_modAssocR a b v := by
    rw [BimoduleAction.modAssocM_twistPow]
    change BimoduleAction.modAssocM B (H.twistPow n a) v (H.twistPow n b) =
      -BimoduleAction.modAssocR (B.right.twistPowRight n) v a b
    rw [BimoduleAction.modAssocR_twistPowRight]
    exact IsHomAltBimodule.modAssocM_eq_neg_modAssocR (B := B)
      (H.twistPow n a) (H.twistPow n b) v
  neg_modAssocR_eq_modAssocL_swap a b v := by
    change -BimoduleAction.modAssocR (B.right.twistPowRight n) v a b =
      BimoduleAction.modAssocL (B.left.twistPowLeft n) b a v
    rw [BimoduleAction.modAssocR_twistPowRight, BimoduleAction.modAssocL_twistPowLeft]
    exact IsHomAltBimodule.neg_modAssocR_eq_modAssocL_swap (B := B)
      (H.twistPow n a) (H.twistPow n b) v
  modAssocL_swap a b v := by
    change BimoduleAction.modAssocL (B.left.twistPowLeft n) b a v =
      -BimoduleAction.modAssocL (B.left.twistPowLeft n) a b v
    rw [BimoduleAction.modAssocL_twistPowLeft, BimoduleAction.modAssocL_twistPowLeft]
    exact IsHomAltBimodule.modAssocL_swap (B := B) (H.twistPow n a) (H.twistPow n b) v

/-- When `2` is invertible in `R`, the split null extension `E = (A ⊕ V, μ̃, α̃)` of a
Hom-alternative algebra `H` by a Hom-alternative bimodule `B` is a Hom-alternative algebra. -/
scoped instance isHomAlternative_splitNullExt [Invertible (2 : R)]
    {H : HomAlgebra R A} [H.IsHomAlternative]
    {M : HomModule R V} {B : BimoduleAction H M} [IsHomAltBimodule B] :
    B.splitNullExt.IsHomAlternative where
  left_hom_alt x y := by
    ext
    · exact IsLeftHomAlternative.left_hom_alt (H := H) x.1 y.1
    · simp only [BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_zero,
        IsHomAltBimodule.modAssocL_diag (B := B) x.1 y.2, zero_add,
        IsHomAltBimodule.modAssocM_eq_neg_modAssocR (B := B) x.1 y.1 x.2, neg_add_cancel]
  right_hom_alt x y := by
    ext
    · exact IsRightHomAlternative.right_hom_alt (H := H) x.1 y.1
    · simp only [BimoduleAction.splitNullExt_homAssociator_snd, Prod.snd_zero,
        IsHomAltBimodule.modAssocR_diag (B := B) x.2 y.1, add_zero,
        IsHomAltBimodule.modAssocM_eq_neg_modAssocL (B := B) x.1 y.1 y.2, add_neg_cancel]

end HomAlternativeDiag

section OrdinaryAndYauTwist

variable {R : Type u} [CommRing R]
variable {A : Type v} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- An ordinary alternative bimodule `(V, l, r)` over a non-unital non-associative `R`-algebra `A`
forms a Hom-alternative bimodule `(V, id_V)` over the untwisted Hom-algebra `(A, μ, id_A)`. -/
theorem isHomAltBimodule_ofOrdinary
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (h1 : ∀ (a b : A) (v : V),
      r (l a v) b - l a (r v b) = -(r (r v a) b - r v (a * b)))
    (h2 : ∀ (a b : A) (v : V),
      -(r (r v a) b - r v (a * b)) = l (b * a) v - l b (l a v))
    (h3 : ∀ (a b : A) (v : V),
      l (b * a) v - l b (l a v) = -(l (a * b) v - l a (l b v))) :
    IsHomAltBimodule
      (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩ :=
  ⟨h1, h2, h3⟩

/-- Yau-twisted bimodule action on `V_{α_V} = (V, α_V)` over the Yau-twisted Hom-algebra
`A_{α_A} = (A, α_A ∘ μ, α_A)` induced by an ordinary bimodule `(l, r)` over an ordinary
algebra `A`, an algebra endomorphism `α_A : A →ₙₐ[R] A`, and a compatible `R`-linear endomorphism
`α_V : V →ₗ[R] V`: `ρ̃_l = α_V ∘ l` and `ρ̃_r = α_V ∘ r`. -/
@[expose, nolint defsWithUnderscore] def yauTwistBimodule
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) :
    BimoduleAction (ofNonUnitalAlgTwist αA) ⟨αV⟩ where
  left :=
    { act :=
        { toFun := fun a ↦ αV.comp (l a)
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ by simp
          map_smul' := fun c a ↦ LinearMap.ext fun v ↦ by simp }
      map_twist' := fun a v ↦ by
        change αV (αV (l a v)) = αV (l (αA a) (αV v))
        rw [hl] }
  right :=
    { act :=
        { toFun := fun v ↦ αV.comp (r v)
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun a ↦ by simp
          map_smul' := fun c v ↦ LinearMap.ext fun a ↦ by simp }
      map_twist' := fun v a ↦ by
        change αV (αV (r v a)) = αV (r (αV v) (αA a))
        rw [hr] }

/-- Evaluation of the left action of `yauTwistBimodule`. -/
@[simp, grind =]
theorem yauTwistBimodule_left_act
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (a : A) (v : V) :
    (yauTwistBimodule αA αV l r hl hr).left.act a v = αV (l a v) := rfl

/-- Evaluation of the right action of `yauTwistBimodule`. -/
@[simp, grind =]
theorem yauTwistBimodule_right_act
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (v : V) (a : A) :
    (yauTwistBimodule αA αV l r hl hr).right.act v a = αV (r v a) := rfl

/-- The left module Hom-associator of `yauTwistBimodule` equals `α_V² ∘ as_{A,V}`. -/
theorem yauTwistBimodule_modAssocL
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (a b : A) (v : V) :
    BimoduleAction.modAssocL (yauTwistBimodule αA αV l r hl hr).left a b v =
      αV (αV (l (a * b) v - l a (l b v))) := by
  simp only [BimoduleAction.modAssocL_def, yauTwistBimodule_left_act, ofNonUnitalAlgTwist_mul,
    map_sub]
  change αV (l (αA (a * b)) (αV v)) - αV (l (αA a) (αV (l b v))) = _
  rw [← hl, ← hl]

/-- The middle module Hom-associator of `yauTwistBimodule` equals `α_V² ∘ as_{A,V}`. -/
theorem yauTwistBimodule_modAssocM
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (a : A) (v : V) (b : A) :
    BimoduleAction.modAssocM (yauTwistBimodule αA αV l r hl hr) a v b =
      αV (αV (r (l a v) b - l a (r v b))) := by
  simp only [BimoduleAction.modAssocM_def, yauTwistBimodule_left_act, yauTwistBimodule_right_act,
    ofNonUnitalAlgTwist_twist, map_sub]
  rw [← hr, ← hl]

/-- The right module Hom-associator of `yauTwistBimodule` equals `α_V² ∘ as_{A,V}`. -/
theorem yauTwistBimodule_modAssocR
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (v : V) (a b : A) :
    BimoduleAction.modAssocR (yauTwistBimodule αA αV l r hl hr).right v a b =
      αV (αV (r (r v a) b - r v (a * b))) := by
  simp only [BimoduleAction.modAssocR_def, yauTwistBimodule_right_act, ofNonUnitalAlgTwist_twist,
    ofNonUnitalAlgTwist_mul, map_sub]
  rw [← hr, ← hr]

/-- Yau twisting deforms any alternative bimodule `(V, l, r)` over a non-unital non-associative
`R`-algebra `A` along compatible endomorphisms `(α_A, α_V)` into a Hom-alternative
`A_{α_A}`-bimodule on `V_{α_V}` with actions `ρ̃_l = α_V ∘ l` and `ρ̃_r = α_V ∘ r`. -/
theorem isHomAltBimodule_yauTwistBimodule
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a))
    [IsHomAltBimodule (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩] :
    IsHomAltBimodule (yauTwistBimodule αA αV l r hl hr) where
  modAssocM_eq_neg_modAssocR a b v := by
    let B0 : BimoduleAction (ofNonUnitalAlg R A) (HomModule.id R V) :=
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩
    rw [yauTwistBimodule_modAssocM, yauTwistBimodule_modAssocR]
    have h : r (l a v) b - l a (r v b) = -(r (r v a) b - r v (a * b)) :=
      IsHomAltBimodule.modAssocM_eq_neg_modAssocR (B := B0) a b v
    rw [h, map_neg, map_neg]
  neg_modAssocR_eq_modAssocL_swap a b v := by
    let B0 : BimoduleAction (ofNonUnitalAlg R A) (HomModule.id R V) :=
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩
    rw [yauTwistBimodule_modAssocR, yauTwistBimodule_modAssocL]
    have h : -(r (r v a) b - r v (a * b)) = l (b * a) v - l b (l a v) :=
      IsHomAltBimodule.neg_modAssocR_eq_modAssocL_swap (B := B0) a b v
    rw [← map_neg, ← map_neg, h]
  modAssocL_swap a b v := by
    let B0 : BimoduleAction (ofNonUnitalAlg R A) (HomModule.id R V) :=
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩
    rw [yauTwistBimodule_modAssocL, yauTwistBimodule_modAssocL]
    have h : l (b * a) v - l b (l a v) = -(l (a * b) v - l a (l b v)) :=
      IsHomAltBimodule.modAssocL_swap (B := B0) a b v
    rw [h, map_neg, map_neg]

/-- Combining Yau twisting of an ordinary alternative bimodule with `twistPow n` yields a
Hom-alternative `A_{α_A}`-bimodule on `V_{α_V}` for every `n : ℕ`, with actions
`ρ̃_l^(n)(a, v) = l(α_A^(n+1)(a), α_V(v))` and `ρ̃_r^(n)(v, a) = r(α_V(v), α_A^(n+1)(a))`. -/
theorem isHomAltBimodule_yauTwistBimodule_twistPow
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a))
    [IsHomAltBimodule (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩] (n : ℕ) :
    IsHomAltBimodule ((yauTwistBimodule αA αV l r hl hr).twistPow n) := by
  have := isHomAltBimodule_yauTwistBimodule αA αV l r hl hr
  infer_instance

/-- Explicit formula for the left action of `(yauTwistBimodule ...).twistPow n`:
`l (α_A^(n+1)(a), α_V(v))`. -/
theorem yauTwistBimodule_twistPow_left_act
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (n : ℕ) (a : A) (v : V) :
    ((yauTwistBimodule αA αV l r hl hr).twistPow n).left.act a v =
      l ((ofNonUnitalAlgTwist αA).twistPow (n + 1) a) (αV v) := by
  rw [BimoduleAction.twistPow_left_act, yauTwistBimodule_left_act, hl,
    HomModule.twistPow_succ_apply, ofNonUnitalAlgTwist_twist]

/-- Explicit formula for the right action of `(yauTwistBimodule ...).twistPow n`:
`r (α_V(v), α_A^(n+1)(a))`. -/
theorem yauTwistBimodule_twistPow_right_act
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a)) (n : ℕ) (v : V) (a : A) :
    ((yauTwistBimodule αA αV l r hl hr).twistPow n).right.act v a =
      r (αV v) ((ofNonUnitalAlgTwist αA).twistPow (n + 1) a) := by
  rw [BimoduleAction.twistPow_right_act, yauTwistBimodule_right_act, hr,
    HomModule.twistPow_succ_apply, ofNonUnitalAlgTwist_twist]

end OrdinaryAndYauTwist

end Papers.arxiv_1804_00835
