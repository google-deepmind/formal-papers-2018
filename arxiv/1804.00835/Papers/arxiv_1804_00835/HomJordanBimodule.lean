module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sylvain Attan, "Bimodules over Hom-Jordan and Hom-alternative algebras", arXiv:1804.00835 (v1),
https://arxiv.org/abs/1804.00835. Original paper copyright (c) 2018 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1804_00835.HomAlternativeBimodule
import Mathlib.Tactic.NormNum

/-!
# Bimodules over Hom-Jordan Algebras

Formalization of Section 4 of Sylvain Attan, *Bimodules over Hom-Jordan and Hom-alternative
algebras* (`arXiv:1804.00835v1`): right and left modules over Hom-Jordan algebras (Definition 4.1),
right and left special modules (Theorems 4.2 and 4.3), passage from left/right modules over a
Hom-alternative algebra to special modules over $A^+$ (Proposition 4.4), bimodules over Hom-Jordan
algebras and their module Hom-associator reformulations (Definition 4.5 and Remark 4.6), regular
and untwisted examples (Example 4.7), symmetrization of paired special modules under operator
commutativity (Theorem 4.8), passage from Hom-associative modules and bimodules to $A^+$-bimodules
(Lemma 4.9 and Proposition 4.10), naturality of the middle module Hom-associator (Lemma 4.11), the
twist-iterate sequence $V^{(n)}$ when $\alpha_V^n = \mathrm{id}_V$ (Proposition 4.12 and
Corollary 4.13), Yau twisting of bimodules over ordinary Jordan algebras (Theorem 4.14 and
Corollary 4.15), and the split null extension theorem $A \oplus V$ for Hom-Jordan algebras
(Theorem 4.16).

## Main declarations

- `Papers.arxiv_1804_00835.IsHomJordanRightModule`,
  `Papers.arxiv_1804_00835.IsHomJordanLeftModule`: right and left modules over a Hom-Jordan
  algebra (Definition 4.1).
- `Papers.arxiv_1804_00835.IsHomJordanRightSpecial`,
  `Papers.arxiv_1804_00835.IsHomJordanLeftSpecial`,
  `Papers.arxiv_1804_00835.IsHomJordanRightSpecial.toIsHomJordanRightModule`,
  `Papers.arxiv_1804_00835.IsHomJordanLeftSpecial.toIsHomJordanLeftModule`: right and left special
  modules over a Hom-Jordan algebra (Theorems 4.2 and 4.3).
- `Papers.arxiv_1804_00835.IsHomAltRightModule.toPlusRightSpecial`,
  `Papers.arxiv_1804_00835.IsHomAltLeftModule.toPlusLeftSpecial`: every right (resp. left) module
  over a Hom-alternative algebra is a right (resp. left) special $A^+$-module (Proposition 4.4).
- `Papers.arxiv_1804_00835.IsHomJordanBimodule`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_iff_modAssoc`,
  `Papers.arxiv_1804_00835.IsHomJordanBimodule.modAssocM_sq_eq_zero`: bimodules over Hom-Jordan
  algebras, their module Hom-associator characterization (Definition 4.5), and the diagonal
  consequence $\mathrm{as}_{A,V}(\alpha_A(a), \alpha_V(v), a^2) = 0$ (Remark 4.6).
- `Papers.arxiv_1804_00835.isHomJordanBimodule_regular`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_ofOrdinary`: regular bimodule on $(A, \alpha_A)$
  (when `2` is invertible) and untwisted bimodule over an ordinary Jordan algebra (Example 4.7).
- `Papers.arxiv_1804_00835.isHomJordanBimodule_symmetrize`: symmetrization of paired left and
  right special modules satisfying operator commutativity into a Hom-Jordan bimodule
  (Theorem 4.8).
- `Papers.arxiv_1804_00835.isHomAssocRightModule_toPlusRightSpecial`,
  `Papers.arxiv_1804_00835.isHomAssocLeftModule_toPlusLeftSpecial`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_symmetrize_of_homAssoc`: special $A^+$-modules and
  $A^+$-bimodules from Hom-associative modules and bimodules (Lemma 4.9 and Proposition 4.10).
- `Papers.arxiv_1804_00835.isHomJordanBimodule_twistPow`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_twistPow_two_of_involution`: twisted bimodule
  $V^{(n)}$ when $\alpha_V^n = \mathrm{id}_V$ (Proposition 4.12) and the involution corollary
  ($n = 2$, Corollary 4.13).
- `Papers.arxiv_1804_00835.isHomJordanBimodule_yauTwistBimodule`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_yauTwistBimodule_twistPow`: Yau twisting of a
  bimodule over an ordinary Jordan algebra (Theorem 4.14) and its unconditional $n$-fold twisted
  family for all $n \in \mathbb{N}$ (Corollary 4.15).
- `Papers.arxiv_1804_00835.isHomJordan_splitNullExt`: the split null extension $A \oplus V$ of a
  Hom-Jordan algebra by a Hom-Jordan bimodule is Hom-Jordan (Theorem 4.16).

## Source correspondence

- `main.tex` (Section 4, `arXiv:1804.00835v1`):
  - Definition 4.1 (lines 354–400) — `IsHomJordanRightModule`, `IsHomJordanLeftModule`
  - Theorem 4.2 (lines 402–452) — `IsHomJordanRightSpecial`,
    `IsHomJordanRightSpecial.toIsHomJordanRightModule`
  - Theorem 4.3 (lines 455–463) — `IsHomJordanLeftSpecial`,
    `IsHomJordanLeftSpecial.toIsHomJordanLeftModule`
  - Proposition 4.4 (lines 467–489) — `IsHomAltRightModule.toPlusRightSpecial`,
    `IsHomAltLeftModule.toPlusLeftSpecial`
  - Definition 4.5 (lines 491–524) — `IsHomJordanBimodule`, `isHomJordanBimodule_iff_modAssoc`
  - Remark 4.6 (lines 525–529) — `IsHomJordanBimodule.modAssocM_sq_eq_zero`
  - Example 4.7 (lines 530–533) — `isHomJordanBimodule_regular`, `isHomJordanBimodule_ofOrdinary`
  - Theorem 4.8 (lines 536–644) — `isHomJordanBimodule_symmetrize`
  - Lemma 4.9 (lines 648–667) — `isHomAssocRightModule_toPlusRightSpecial`,
    `isHomAssocLeftModule_toPlusLeftSpecial`
  - Proposition 4.10 (lines 669–674) — `isHomJordanBimodule_symmetrize_of_homAssoc`
  - Lemma 4.11 (lines 678–700) — `HomAlgebra.BimoduleAction.map_twistPow_modAssocM`
  - Proposition 4.12 (lines 704–769) — `isHomJordanBimodule_twistPow`
  - Corollary 4.13 (lines 770–774) — `isHomJordanBimodule_twistPow_two_of_involution`
  - Theorem 4.14 (lines 776–814) — `isHomJordanBimodule_yauTwistBimodule`
  - Corollary 4.15 (lines 815–832) — `isHomJordanBimodule_yauTwistBimodule_twistPow`,
    `yauTwistBimodule_twistPow_left_act`, `yauTwistBimodule_twistPow_right_act`
  - Theorem 4.16 (lines 836–873) — `isHomJordan_splitNullExt`
-/

public section

universe u v w

namespace Papers.arxiv_1804_00835

open HomAlgebra
open scoped Papers.arxiv_1804_00835

section HomJordanModules

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-! ### 1. Right and Left Modules over Hom-Jordan Algebras -/

/-- A *right module over a Hom-Jordan algebra* `H` is a right structure map `ρ` on a Hom-module
`M = (V, α_V)` satisfying the cyclic right-operator commutation identity `rc2` and the five-term
right Jordan module identity `rc3`. -/
class IsHomJordanRightModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    Prop where
  /-- Cyclic commutation of twisted right multiplications:
  `∑_{cyc(a,b,c)} α_V(v · a) · α_A(bc) = ∑_{cyc(a,b,c)} (α_V(v) · bc) · α_A²(a)`. -/
  rc2 : ∀ (a b c : A) (v : V),
    ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) +
      ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) +
      ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
    ρ.act (ρ.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
      ρ.act (ρ.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
      ρ.act (ρ.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))
  /-- Five-term right Hom-Jordan module relation:
  `∑_{cyc(a,b,c)} α_V(v · a) · α_A(bc) =
    ((v · a) · α_A(b)) · α_A²(c) + ((v · c) · α_A(b)) · α_A²(a) + α_V²(v) · ((ac) α_A(b))`. -/
  rc3 : ∀ (a b c : A) (v : V),
    ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) +
      ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) +
      ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
    ρ.act (ρ.act (ρ.act v a) (H.twist b)) (H.twist (H.twist c)) +
      ρ.act (ρ.act (ρ.act v c) (H.twist b)) (H.twist (H.twist a)) +
      ρ.act (M.twist (M.twist v)) (H.mul (H.mul a c) (H.twist b))

/-- Characterization of `IsHomJordanRightModule` by its two defining identities. -/
theorem isHomJordanRightModule_iff {H : HomAlgebra R A} {M : HomModule R V}
    (ρ : RightAction H M) :
    IsHomJordanRightModule ρ ↔
      (∀ (a b c : A) (v : V),
        ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) +
          ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) +
          ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
        ρ.act (ρ.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
          ρ.act (ρ.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))) ∧
      (∀ (a b c : A) (v : V),
        ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) +
          ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) +
          ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
        ρ.act (ρ.act (ρ.act v a) (H.twist b)) (H.twist (H.twist c)) +
          ρ.act (ρ.act (ρ.act v c) (H.twist b)) (H.twist (H.twist a)) +
          ρ.act (M.twist (M.twist v)) (H.mul (H.mul a c) (H.twist b))) :=
  ⟨fun h ↦ ⟨h.rc2, h.rc3⟩, fun ⟨h2, h3⟩ ↦ ⟨h2, h3⟩⟩

/-- A *left module over a Hom-Jordan algebra* `H` is a left structure map `ρ` on a Hom-module
`M = (V, α_V)` satisfying the cyclic left-operator commutation identity `lc2` and the five-term
left Jordan module identity `lc3`. -/
class IsHomJordanLeftModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    Prop where
  /-- Cyclic commutation of twisted left multiplications:
  `∑_{cyc(a,b,c)} α_A(bc) · α_V(a · v) = ∑_{cyc(a,b,c)} α_A²(a) · (bc · α_V(v))`. -/
  lc2 : ∀ (a b c : A) (v : V),
    ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) +
      ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) +
      ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
    ρ.act (H.twist (H.twist a)) (ρ.act (H.mul b c) (M.twist v)) +
      ρ.act (H.twist (H.twist b)) (ρ.act (H.mul c a) (M.twist v)) +
      ρ.act (H.twist (H.twist c)) (ρ.act (H.mul a b) (M.twist v))
  /-- Five-term left Hom-Jordan module relation:
  `∑_{cyc(a,b,c)} α_A(bc) · α_V(a · v) =
    α_A²(c) · (α_A(b) · (a · v)) + α_A²(a) · (α_A(b) · (c · v)) + ((ac) α_A(b)) · α_V²(v)`. -/
  lc3 : ∀ (a b c : A) (v : V),
    ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) +
      ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) +
      ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
    ρ.act (H.twist (H.twist c)) (ρ.act (H.twist b) (ρ.act a v)) +
      ρ.act (H.twist (H.twist a)) (ρ.act (H.twist b) (ρ.act c v)) +
      ρ.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))

/-- Characterization of `IsHomJordanLeftModule` by its two defining identities. -/
theorem isHomJordanLeftModule_iff {H : HomAlgebra R A} {M : HomModule R V}
    (ρ : LeftAction H M) :
    IsHomJordanLeftModule ρ ↔
      (∀ (a b c : A) (v : V),
        ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) +
          ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) +
          ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
        ρ.act (H.twist (H.twist a)) (ρ.act (H.mul b c) (M.twist v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.mul c a) (M.twist v)) +
          ρ.act (H.twist (H.twist c)) (ρ.act (H.mul a b) (M.twist v))) ∧
      (∀ (a b c : A) (v : V),
        ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) +
          ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) +
          ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
        ρ.act (H.twist (H.twist c)) (ρ.act (H.twist b) (ρ.act a v)) +
          ρ.act (H.twist (H.twist a)) (ρ.act (H.twist b) (ρ.act c v)) +
          ρ.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))) :=
  ⟨fun h ↦ ⟨h.lc2, h.lc3⟩, fun ⟨h2, h3⟩ ↦ ⟨h2, h3⟩⟩

/-! ### 2. Right and Left Special Modules -/

/-- A *right special module* over a Hom-Jordan algebra `H` is a right structure map `ρ` on `M`
satisfying `α_V(v) · (a * b) = (v · a) · α_A(b) + (v · b) · α_A(a)`. -/
class IsHomJordanRightSpecial {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    Prop where
  /-- Special right Jordan module identity
  `α_V(v) · (a * b) = (v · a) · α_A(b) + (v · b) · α_A(a)`. -/
  right_special : ∀ (a b : A) (v : V),
    ρ.act (M.twist v) (H.mul a b) =
      ρ.act (ρ.act v a) (H.twist b) + ρ.act (ρ.act v b) (H.twist a)

/-- Characterization of `IsHomJordanRightSpecial`. -/
theorem isHomJordanRightSpecial_iff {H : HomAlgebra R A} {M : HomModule R V}
    (ρ : RightAction H M) :
    IsHomJordanRightSpecial ρ ↔
      ∀ (a b : A) (v : V),
        ρ.act (M.twist v) (H.mul a b) =
          ρ.act (ρ.act v a) (H.twist b) + ρ.act (ρ.act v b) (H.twist a) :=
  ⟨fun h ↦ h.right_special, fun h ↦ ⟨h⟩⟩

/-- Every right special module over a multiplicative Hom-algebra `H` (in particular any
Hom-Jordan algebra) is a right `H`-module. -/
instance (priority := 100) IsHomJordanRightSpecial.toIsHomJordanRightModule
    {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : RightAction H M} [IsHomJordanRightSpecial ρ] :
    IsHomJordanRightModule ρ where
  rc2 a b c v := by
    have hspec := IsHomJordanRightSpecial.right_special (ρ := ρ)
    have h1 : ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) =
        ρ.act (ρ.act (ρ.act v a) (H.twist b)) (H.twist (H.twist c)) +
          ρ.act (ρ.act (ρ.act v a) (H.twist c)) (H.twist (H.twist b)) := by
      rw [H.map_mul, hspec (H.twist b) (H.twist c) (ρ.act v a)]
    have h2 : ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) =
        ρ.act (ρ.act (ρ.act v b) (H.twist c)) (H.twist (H.twist a)) +
          ρ.act (ρ.act (ρ.act v b) (H.twist a)) (H.twist (H.twist c)) := by
      rw [H.map_mul, hspec (H.twist c) (H.twist a) (ρ.act v b)]
    have h3 : ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
        ρ.act (ρ.act (ρ.act v c) (H.twist a)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (ρ.act v c) (H.twist b)) (H.twist (H.twist a)) := by
      rw [H.map_mul, hspec (H.twist a) (H.twist b) (ρ.act v c)]
    have hab : ρ.act (ρ.act (M.twist v) (H.mul a b)) (H.twist (H.twist c)) =
        ρ.act (ρ.act (ρ.act v a) (H.twist b)) (H.twist (H.twist c)) +
          ρ.act (ρ.act (ρ.act v b) (H.twist a)) (H.twist (H.twist c)) := by
      rw [hspec a b v, map_add, LinearMap.add_apply]
    have hbc : ρ.act (ρ.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) =
        ρ.act (ρ.act (ρ.act v b) (H.twist c)) (H.twist (H.twist a)) +
          ρ.act (ρ.act (ρ.act v c) (H.twist b)) (H.twist (H.twist a)) := by
      rw [hspec b c v, map_add, LinearMap.add_apply]
    have hca : ρ.act (ρ.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) =
        ρ.act (ρ.act (ρ.act v c) (H.twist a)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (ρ.act v a) (H.twist c)) (H.twist (H.twist b)) := by
      rw [hspec c a v, map_add, LinearMap.add_apply]
    rw [h1, h2, h3, hab, hbc, hca]
    abel
  rc3 a b c v := by
    have hspec := IsHomJordanRightSpecial.right_special (ρ := ρ)
    have h1 : ρ.act (M.twist (ρ.act v a)) (H.twist (H.mul b c)) =
        ρ.act (ρ.act (ρ.act v a) (H.twist b)) (H.twist (H.twist c)) +
          ρ.act (ρ.act (ρ.act v a) (H.twist c)) (H.twist (H.twist b)) := by
      rw [H.map_mul, hspec (H.twist b) (H.twist c) (ρ.act v a)]
    have h2 : ρ.act (M.twist (ρ.act v b)) (H.twist (H.mul c a)) =
        ρ.act (ρ.act (ρ.act v b) (H.twist c)) (H.twist (H.twist a)) +
          ρ.act (ρ.act (ρ.act v b) (H.twist a)) (H.twist (H.twist c)) := by
      rw [H.map_mul, hspec (H.twist c) (H.twist a) (ρ.act v b)]
    have h3 : ρ.act (M.twist (ρ.act v c)) (H.twist (H.mul a b)) =
        ρ.act (ρ.act (ρ.act v c) (H.twist a)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (ρ.act v c) (H.twist b)) (H.twist (H.twist a)) := by
      rw [H.map_mul, hspec (H.twist a) (H.twist b) (ρ.act v c)]
    have hca : ρ.act (ρ.act (M.twist v) (H.mul a c)) (H.twist (H.twist b)) =
        ρ.act (ρ.act (ρ.act v a) (H.twist c)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (ρ.act v c) (H.twist a)) (H.twist (H.twist b)) := by
      rw [hspec a c v, map_add, LinearMap.add_apply]
    have hacb : ρ.act (M.twist (M.twist v)) (H.mul (H.mul a c) (H.twist b)) =
        ρ.act (ρ.act (M.twist v) (H.mul a c)) (H.twist (H.twist b)) +
          ρ.act (ρ.act (M.twist v) (H.twist b)) (H.twist (H.mul a c)) :=
      hspec (H.mul a c) (H.twist b) (M.twist v)
    have hvb : ρ.act (ρ.act (M.twist v) (H.twist b)) (H.twist (H.mul a c)) =
        ρ.act (ρ.act (ρ.act v b) (H.twist a)) (H.twist (H.twist c)) +
          ρ.act (ρ.act (ρ.act v b) (H.twist c)) (H.twist (H.twist a)) := by
      rw [← ρ.map_twist, H.map_mul, hspec (H.twist a) (H.twist c) (ρ.act v b)]
    rw [h1, h2, h3, hacb, hca, hvb]
    abel

/-- A *left special module* over a Hom-Jordan algebra `H` is a left structure map `ρ` on `M`
satisfying `(a * b) · α_V(v) = α_A(a) · (b · v) + α_A(b) · (a · v)`. -/
class IsHomJordanLeftSpecial {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    Prop where
  /-- Special left Jordan module identity
  `(a * b) · α_V(v) = α_A(a) · (b · v) + α_A(b) · (a · v)`. -/
  left_special : ∀ (a b : A) (v : V),
    ρ.act (H.mul a b) (M.twist v) =
      ρ.act (H.twist a) (ρ.act b v) + ρ.act (H.twist b) (ρ.act a v)

/-- Characterization of `IsHomJordanLeftSpecial`. -/
theorem isHomJordanLeftSpecial_iff {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    IsHomJordanLeftSpecial ρ ↔
      ∀ (a b : A) (v : V),
        ρ.act (H.mul a b) (M.twist v) =
          ρ.act (H.twist a) (ρ.act b v) + ρ.act (H.twist b) (ρ.act a v) :=
  ⟨fun h ↦ h.left_special, fun h ↦ ⟨h⟩⟩

/-- Every left special module over a multiplicative Hom-algebra `H` (in particular any
Hom-Jordan algebra) is a left `H`-module. -/
instance (priority := 100) IsHomJordanLeftSpecial.toIsHomJordanLeftModule
    {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : LeftAction H M} [IsHomJordanLeftSpecial ρ] :
    IsHomJordanLeftModule ρ where
  lc2 a b c v := by
    have hspec := IsHomJordanLeftSpecial.left_special (ρ := ρ)
    have h1 : ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) =
        ρ.act (H.twist (H.twist b)) (ρ.act (H.twist c) (ρ.act a v)) +
          ρ.act (H.twist (H.twist c)) (ρ.act (H.twist b) (ρ.act a v)) := by
      rw [H.map_mul, hspec (H.twist b) (H.twist c) (ρ.act a v)]
    have h2 : ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) =
        ρ.act (H.twist (H.twist c)) (ρ.act (H.twist a) (ρ.act b v)) +
          ρ.act (H.twist (H.twist a)) (ρ.act (H.twist c) (ρ.act b v)) := by
      rw [H.map_mul, hspec (H.twist c) (H.twist a) (ρ.act b v)]
    have h3 : ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
        ρ.act (H.twist (H.twist a)) (ρ.act (H.twist b) (ρ.act c v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.twist a) (ρ.act c v)) := by
      rw [H.map_mul, hspec (H.twist a) (H.twist b) (ρ.act c v)]
    have hab : ρ.act (H.twist (H.twist c)) (ρ.act (H.mul a b) (M.twist v)) =
        ρ.act (H.twist (H.twist c)) (ρ.act (H.twist a) (ρ.act b v)) +
          ρ.act (H.twist (H.twist c)) (ρ.act (H.twist b) (ρ.act a v)) := by
      rw [hspec a b v, map_add]
    have hbc : ρ.act (H.twist (H.twist a)) (ρ.act (H.mul b c) (M.twist v)) =
        ρ.act (H.twist (H.twist a)) (ρ.act (H.twist b) (ρ.act c v)) +
          ρ.act (H.twist (H.twist a)) (ρ.act (H.twist c) (ρ.act b v)) := by
      rw [hspec b c v, map_add]
    have hca : ρ.act (H.twist (H.twist b)) (ρ.act (H.mul c a) (M.twist v)) =
        ρ.act (H.twist (H.twist b)) (ρ.act (H.twist c) (ρ.act a v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.twist a) (ρ.act c v)) := by
      rw [hspec c a v, map_add]
    rw [h1, h2, h3, hab, hbc, hca]
    abel
  lc3 a b c v := by
    have hspec := IsHomJordanLeftSpecial.left_special (ρ := ρ)
    have h1 : ρ.act (H.twist (H.mul b c)) (M.twist (ρ.act a v)) =
        ρ.act (H.twist (H.twist b)) (ρ.act (H.twist c) (ρ.act a v)) +
          ρ.act (H.twist (H.twist c)) (ρ.act (H.twist b) (ρ.act a v)) := by
      rw [H.map_mul, hspec (H.twist b) (H.twist c) (ρ.act a v)]
    have h2 : ρ.act (H.twist (H.mul c a)) (M.twist (ρ.act b v)) =
        ρ.act (H.twist (H.twist c)) (ρ.act (H.twist a) (ρ.act b v)) +
          ρ.act (H.twist (H.twist a)) (ρ.act (H.twist c) (ρ.act b v)) := by
      rw [H.map_mul, hspec (H.twist c) (H.twist a) (ρ.act b v)]
    have h3 : ρ.act (H.twist (H.mul a b)) (M.twist (ρ.act c v)) =
        ρ.act (H.twist (H.twist a)) (ρ.act (H.twist b) (ρ.act c v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.twist a) (ρ.act c v)) := by
      rw [H.map_mul, hspec (H.twist a) (H.twist b) (ρ.act c v)]
    have hca : ρ.act (H.twist (H.twist b)) (ρ.act (H.mul a c) (M.twist v)) =
        ρ.act (H.twist (H.twist b)) (ρ.act (H.twist a) (ρ.act c v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.twist c) (ρ.act a v)) := by
      rw [hspec a c v, map_add]
    have hacb : ρ.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v)) =
        ρ.act (H.twist (H.mul a c)) (ρ.act (H.twist b) (M.twist v)) +
          ρ.act (H.twist (H.twist b)) (ρ.act (H.mul a c) (M.twist v)) :=
      hspec (H.mul a c) (H.twist b) (M.twist v)
    have hbv : ρ.act (H.twist (H.mul a c)) (ρ.act (H.twist b) (M.twist v)) =
        ρ.act (H.twist (H.twist a)) (ρ.act (H.twist c) (ρ.act b v)) +
          ρ.act (H.twist (H.twist c)) (ρ.act (H.twist a) (ρ.act b v)) := by
      rw [← ρ.map_twist, H.map_mul, hspec (H.twist a) (H.twist c) (ρ.act b v)]
    rw [h1, h2, h3, hacb, hca, hbv]
    abel

/-! ### 3. Modules over Hom-Alternative and Hom-Associative Algebras Yield Special `A⁺`-Modules -/

/-- Reindexing a left structure map over `H` as a left structure map over `H.plus` (same map,
since `H.plus.twist = H.twist`). -/
@[expose, nolint defsWithUnderscore]
def toPlusLeft {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    LeftAction H.plus M where
  act := ρ.act
  map_twist' := ρ.map_twist'

/-- Evaluation of `toPlusLeft`. -/
@[simp, grind =]
theorem toPlusLeft_act {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M)
    (a : A) (v : V) : (toPlusLeft ρ).act a v = ρ.act a v := rfl

/-- Reindexing a right structure map over `H` as a right structure map over `H.plus`. -/
@[expose, nolint defsWithUnderscore]
def toPlusRight {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    RightAction H.plus M where
  act := ρ.act
  map_twist' := ρ.map_twist'

/-- Evaluation of `toPlusRight`. -/
@[simp, grind =]
theorem toPlusRight_act {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M)
    (v : V) (a : A) : (toPlusRight ρ).act v a = ρ.act v a := rfl

/-- Reindexing a bimodule action over `H` as a bimodule action over `H.plus`. -/
@[expose, nolint defsWithUnderscore]
def toPlusBimodule {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    BimoduleAction H.plus M where
  left := toPlusLeft B.left
  right := toPlusRight B.right

/-- Evaluation of the left action of `toPlusBimodule`. -/
@[simp, grind =]
theorem toPlusBimodule_left_act {H : HomAlgebra R A} {M : HomModule R V}
    (B : BimoduleAction H M) (a : A) (v : V) : (toPlusBimodule B).left.act a v = B.left.act a v :=
  rfl

/-- Evaluation of the right action of `toPlusBimodule`. -/
@[simp, grind =]
theorem toPlusBimodule_right_act {H : HomAlgebra R A} {M : HomModule R V}
    (B : BimoduleAction H M) (v : V) (a : A) :
    (toPlusBimodule B).right.act v a = B.right.act v a := rfl

/-- Every right module over a Hom-alternative algebra `H` is a right special `H.plus`-module with
the same structure map. -/
instance IsHomAltRightModule.toPlusRightSpecial {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : RightAction H M} [IsHomAltRightModule ρ] :
    IsHomJordanRightSpecial (toPlusRight ρ) where
  right_special a b v := by
    have h := IsHomAltRightModule.modAssocR_swap (ρ := ρ) v a b
    simp only [BimoduleAction.modAssocR_def] at h
    simp only [toPlusRight_act, plus_mul_apply, plus_twist, map_add]
    exact eq_of_sub_eq_zero (by
      have h' : ρ.act (ρ.act v a) (H.twist b) - ρ.act (M.twist v) (H.mul a b) +
          (ρ.act (ρ.act v b) (H.twist a) - ρ.act (M.twist v) (H.mul b a)) = 0 :=
        add_eq_zero_iff_eq_neg.mpr h
      calc
        ρ.act (M.twist v) (H.mul a b) + ρ.act (M.twist v) (H.mul b a) -
            (ρ.act (ρ.act v a) (H.twist b) + ρ.act (ρ.act v b) (H.twist a))
          = -(ρ.act (ρ.act v a) (H.twist b) - ρ.act (M.twist v) (H.mul a b) +
              (ρ.act (ρ.act v b) (H.twist a) - ρ.act (M.twist v) (H.mul b a))) := by abel
        _ = 0 := by rw [h', neg_zero])

/-- Every left module over a Hom-alternative algebra `H` is a left special `H.plus`-module with
the same structure map. -/
instance IsHomAltLeftModule.toPlusLeftSpecial {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : LeftAction H M} [IsHomAltLeftModule ρ] :
    IsHomJordanLeftSpecial (toPlusLeft ρ) where
  left_special a b v := by
    have h := IsHomAltLeftModule.modAssocL_swap (ρ := ρ) a b v
    simp only [BimoduleAction.modAssocL_def] at h
    simp only [toPlusLeft_act, plus_mul_apply, plus_twist, map_add, LinearMap.add_apply]
    exact eq_of_sub_eq_zero (by
      have h' : ρ.act (H.mul a b) (M.twist v) - ρ.act (H.twist a) (ρ.act b v) +
          (ρ.act (H.mul b a) (M.twist v) - ρ.act (H.twist b) (ρ.act a v)) = 0 :=
        add_eq_zero_iff_eq_neg.mpr h
      calc
        ρ.act (H.mul a b) (M.twist v) + ρ.act (H.mul b a) (M.twist v) -
            (ρ.act (H.twist a) (ρ.act b v) + ρ.act (H.twist b) (ρ.act a v))
          = ρ.act (H.mul a b) (M.twist v) - ρ.act (H.twist a) (ρ.act b v) +
              (ρ.act (H.mul b a) (M.twist v) - ρ.act (H.twist b) (ρ.act a v)) := by abel
        _ = 0 := h')

/-- Every right module over a Hom-associative algebra `H` is a right special `H.plus`-module. -/
theorem isHomAssocRightModule_toPlusRightSpecial {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : RightAction H M} [IsHomAssocRightModule ρ] :
    IsHomJordanRightSpecial (toPlusRight ρ) :=
  inferInstance

/-- Every left module over a Hom-associative algebra `H` is a left special `H.plus`-module. -/
theorem isHomAssocLeftModule_toPlusLeftSpecial {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : LeftAction H M} [IsHomAssocLeftModule ρ] :
    IsHomJordanLeftSpecial (toPlusLeft ρ) :=
  inferInstance

/-! ### 4. Bimodules over Hom-Jordan Algebras -/

/-- A *bimodule over a Hom-Jordan algebra* `H` is a bimodule action `B = (ρ_l, ρ_r)` on a
Hom-module `M = (V, α_V)` such that `ρ_r(v, a) = ρ_l(a, v)` and the cyclic commutation and
five-term Hom-Jordan bimodule relations hold for all `a, b, c : A` and `v : V`. -/
class IsHomJordanBimodule {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    Prop where
  /-- Symmetry `ρ_r ∘ τ_1 = ρ_l`, i.e. `v · a = a · v` for all `a : A` and `v : V`. -/
  right_eq_left : ∀ (a : A) (v : V), B.right.act v a = B.left.act a v
  /-- Cyclic commutation of twisted right actions:
  `∑_{cyc(a,b,c)} α_V(v · a) · α_A(bc) = ∑_{cyc(a,b,c)} (α_V(v) · bc) · α_A²(a)`. -/
  r4 : ∀ (a b c : A) (v : V),
    B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
      B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
      B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) =
    B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
      B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
      B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))
  /-- Five-term Hom-Jordan bimodule relation:
  `∑_{cyc(a,b,c)} α_V(v · a) · α_A(bc) =
    ((v · a) · α_A(b)) · α_A²(c) + ((v · c) · α_A(b)) · α_A²(a) + ((ac) α_A(b)) · α_V²(v)`. -/
  r5 : ∀ (a b c : A) (v : V),
    B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
      B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
      B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) =
    B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) +
      B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) +
      B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))

/-- Direct characterization of `IsHomJordanBimodule` by its three defining axioms. -/
theorem isHomJordanBimodule_iff {H : HomAlgebra R A} {M : HomModule R V}
    (B : BimoduleAction H M) :
    IsHomJordanBimodule B ↔
      (∀ (a : A) (v : V), B.right.act v a = B.left.act a v) ∧
      (∀ (a b c : A) (v : V),
        B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
          B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
          B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) =
        B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
          B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
          B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))) ∧
      (∀ (a b c : A) (v : V),
        B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
          B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
          B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) =
        B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) +
          B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) +
          B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))) :=
  ⟨fun h ↦ ⟨h.right_eq_left, h.r4, h.r5⟩, fun ⟨hs, h4, h5⟩ ↦ ⟨hs, h4, h5⟩⟩

/-- Module Hom-associator characterization of a Hom-Jordan bimodule over a commutative
Hom-algebra `H`: under `ρ_r(v, a) = ρ_l(a, v)`, the defining Hom-Jordan bimodule identities are
equivalent to
`as_{A,V}(α_A(a), α_V(v), bc) + as_{A,V}(α_A(b), α_V(v), ca) + as_{A,V}(α_A(c), α_V(v), ab) = 0`
and
`as_{A,V}(v · a, α_A(b), α_A(c)) + as_{A,V}(v · c, α_A(b), α_A(a)) +
  as_{A,V}(ac, α_A(b), α_V(v)) = 0`. -/
theorem isHomJordanBimodule_iff_modAssoc {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} (B : BimoduleAction H M) :
    IsHomJordanBimodule B ↔
      (∀ (a : A) (v : V), B.right.act v a = B.left.act a v) ∧
      (∀ (a b c : A) (v : V),
        BimoduleAction.modAssocM B (H.twist a) (M.twist v) (H.mul b c) +
          BimoduleAction.modAssocM B (H.twist b) (M.twist v) (H.mul c a) +
          BimoduleAction.modAssocM B (H.twist c) (M.twist v) (H.mul a b) = 0) ∧
      (∀ (a b c : A) (v : V),
        BimoduleAction.modAssocR B.right (B.right.act v a) (H.twist b) (H.twist c) +
          BimoduleAction.modAssocR B.right (B.right.act v c) (H.twist b) (H.twist a) +
          BimoduleAction.modAssocL B.left (H.mul a c) (H.twist b) (M.twist v) = 0) := by
  constructor
  · intro h
    refine ⟨h.right_eq_left, fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
    · have hr4 := h.r4 a b c v
      simp only [BimoduleAction.modAssocM_def, ← h.right_eq_left]
      rw [← B.right.map_twist v a, ← B.right.map_twist v b, ← B.right.map_twist v c]
      calc
        B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) -
            B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
          (B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) -
            B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b))) +
          (B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) -
            B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c)))
          = (B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
              B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
              B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) -
            (B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
              B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
              B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))) := by abel
        _ = 0 := by rw [hr4, sub_self]
    · have hr5 := h.r5 a b c v
      have hcomm1 : H.mul (H.twist b) (H.twist a) = H.twist (H.mul a b) := by
        rw [← H.map_mul, IsCommutative.mul_comm]
      have hcomm2 : H.mul (H.twist b) (H.twist c) = H.twist (H.mul b c) := by
        rw [← H.map_mul]
      have hcomm3 : B.left.act (H.twist (H.mul a c)) (B.left.act (H.twist b) (M.twist v)) =
          B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) := by
        rw [IsCommutative.mul_comm (H := H) a c, ← h.right_eq_left, B.right.map_twist,
          ← h.right_eq_left]
      simp only [BimoduleAction.modAssocR_def, BimoduleAction.modAssocL_def]
      rw [hcomm1, hcomm2, hcomm3]
      calc
        B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) -
            B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
          (B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) -
            B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) +
          (B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v)) -
            B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)))
          = (B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) +
              B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) +
              B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))) -
            (B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
              B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
              B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) := by abel
        _ = 0 := by rw [hr5, sub_self]
  · rintro ⟨hsym, hnr4, hnr5⟩
    refine ⟨hsym, fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
    · have h4 := hnr4 a b c v
      simp only [BimoduleAction.modAssocM_def, ← hsym] at h4
      rw [← B.right.map_twist v a, ← B.right.map_twist v b, ← B.right.map_twist v c] at h4
      exact eq_of_sub_eq_zero (by
        calc
          B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
              B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
              B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) -
            (B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
              B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
              B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c)))
            = B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) -
                B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
              (B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) -
                B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b))) +
              (B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) -
                B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))) := by abel
          _ = 0 := h4)
    · have h5 := hnr5 a b c v
      simp only [BimoduleAction.modAssocR_def, BimoduleAction.modAssocL_def] at h5
      have hcomm1 : H.mul (H.twist b) (H.twist a) = H.twist (H.mul a b) := by
        rw [← H.map_mul, IsCommutative.mul_comm]
      have hcomm2 : H.mul (H.twist b) (H.twist c) = H.twist (H.mul b c) := by
        rw [← H.map_mul]
      have hcomm3 : B.left.act (H.twist (H.mul a c)) (B.left.act (H.twist b) (M.twist v)) =
          B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) := by
        rw [IsCommutative.mul_comm (H := H) a c, ← hsym, ← hsym, B.right.map_twist]
      rw [hcomm1, hcomm2, hcomm3] at h5
      exact eq_of_sub_eq_zero (by
        calc
          B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
              B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
              B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b)) -
            (B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) +
              B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) +
              B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v)))
            = -(B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) -
                B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
              (B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) -
                B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) +
              (B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v)) -
                B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)))) := by abel
          _ = 0 := by rw [h5, neg_zero])

/-- Cyclic middle module Hom-associator identity
`as_{A,V}(α_A(a), α_V(v), bc) + as_{A,V}(α_A(b), α_V(v), ca) + as_{A,V}(α_A(c), α_V(v), ab) = 0`
in a Hom-Jordan bimodule over a commutative Hom-algebra. -/
theorem IsHomJordanBimodule.nr4 {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} {B : BimoduleAction H M} [IsHomJordanBimodule B]
    (a b c : A) (v : V) :
    BimoduleAction.modAssocM B (H.twist a) (M.twist v) (H.mul b c) +
      BimoduleAction.modAssocM B (H.twist b) (M.twist v) (H.mul c a) +
      BimoduleAction.modAssocM B (H.twist c) (M.twist v) (H.mul a b) = 0 :=
  ((isHomJordanBimodule_iff_modAssoc B).mp inferInstance).2.1 a b c v

/-- Three-term mixed module Hom-associator identity
`as_{A,V}(v · a, α_A(b), α_A(c)) + as_{A,V}(v · c, α_A(b), α_A(a)) +
  as_{A,V}(ac, α_A(b), α_V(v)) = 0`
in a Hom-Jordan bimodule over a commutative Hom-algebra. -/
theorem IsHomJordanBimodule.nr5 {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} {B : BimoduleAction H M} [IsHomJordanBimodule B]
    (a b c : A) (v : V) :
    BimoduleAction.modAssocR B.right (B.right.act v a) (H.twist b) (H.twist c) +
      BimoduleAction.modAssocR B.right (B.right.act v c) (H.twist b) (H.twist a) +
      BimoduleAction.modAssocL B.left (H.mul a c) (H.twist b) (M.twist v) = 0 :=
  ((isHomJordanBimodule_iff_modAssoc B).mp inferInstance).2.2 a b c v

/-- When `3` is invertible in `R` (in particular in characteristic `0`), setting `a = b = c` in
the cyclic middle module Hom-associator identity gives `as_{A,V}(α_A(a), α_V(v), a²) = 0`. -/
theorem IsHomJordanBimodule.modAssocM_sq_eq_zero [Invertible (3 : R)]
    {H : HomAlgebra R A} [H.IsCommutative] {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomJordanBimodule B] (a : A) (v : V) :
    BimoduleAction.modAssocM B (H.twist a) (M.twist v) (H.mul a a) = 0 := by
  have h := IsHomJordanBimodule.nr4 (B := B) a a a v
  have h3 : (3 : R) • BimoduleAction.modAssocM B (H.twist a) (M.twist v) (H.mul a a) = 0 := by
    simpa [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul] using h
  simpa [smul_smul] using congrArg (⅟(3 : R) • ·) h3

/-- In a Hom-Jordan bimodule over a commutative Hom-algebra, `as_{A,V}(a², α_V(v), α_A(a)) = 0`
whenever `3` is invertible in `R`. -/
theorem IsHomJordanBimodule.modAssocM_sq_left_eq_zero [Invertible (3 : R)]
    {H : HomAlgebra R A} [H.IsCommutative] {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomJordanBimodule B] (a : A) (v : V) :
    BimoduleAction.modAssocM B (H.mul a a) (M.twist v) (H.twist a) = 0 := by
  have h := IsHomJordanBimodule.modAssocM_sq_eq_zero (B := B) a v
  have hsym := IsHomJordanBimodule.right_eq_left (B := B)
  have hneg : BimoduleAction.modAssocM B (H.mul a a) (M.twist v) (H.twist a) =
      -BimoduleAction.modAssocM B (H.twist a) (M.twist v) (H.mul a a) := by
    simp only [BimoduleAction.modAssocM_def, ← hsym]
    abel
  rw [hneg, h, neg_zero]

/-- A right structure map `ρ` makes `M` a right Hom-Jordan `H`-module if and only if
`(ρ.flip, ρ)` is a Hom-Jordan `H`-bimodule. -/
theorem isHomJordanBimodule_flip_right_iff {H : HomAlgebra R A} {M : HomModule R V}
    (ρ : RightAction H M) :
    IsHomJordanBimodule ⟨ρ.flip, ρ⟩ ↔ IsHomJordanRightModule ρ := by
  constructor
  · intro h
    exact ⟨h.r4, h.r5⟩
  · intro h
    exact ⟨fun _ _ ↦ rfl, h.rc2, h.rc3⟩

/-- A left structure map `ρ` makes `M` a left Hom-Jordan `H`-module if and only if `(ρ, ρ.flip)`
is a Hom-Jordan `H`-bimodule. -/
theorem isHomJordanBimodule_flip_left_iff {H : HomAlgebra R A} {M : HomModule R V}
    (ρ : LeftAction H M) :
    IsHomJordanBimodule ⟨ρ, ρ.flip⟩ ↔ IsHomJordanLeftModule ρ := by
  constructor
  · intro h
    exact ⟨h.r4, h.r5⟩
  · intro h
    exact ⟨fun _ _ ↦ rfl, h.lc2, h.lc3⟩

/-! ### 5. Examples of Hom-Jordan Bimodules -/

/-- Polarized Hom-Jordan identity for a Hom-Jordan algebra `H` when `2` is invertible in `R`:
linearizing `as_H(x², α(y), α(x)) = 0` gives
`as_H(a * b, α(y), α(c)) + as_H(b * c, α(y), α(a)) + as_H(c * a, α(y), α(b)) = 0`. -/
theorem linearized_hom_jordan [Invertible (2 : R)]
    {H : HomAlgebra R A} [H.IsHomJordan] (a b c y : A) :
    H.homAssociator (H.mul a b) (H.twist y) (H.twist c) +
      H.homAssociator (H.mul b c) (H.twist y) (H.twist a) +
      H.homAssociator (H.mul c a) (H.twist y) (H.twist b) = 0 := by
  have hf : ∀ x : A, H.homAssociator (H.mul x x) (H.twist y) (H.twist x) = 0 :=
    fun x ↦ IsHomJordan.hom_jordan x y
  have hexp : ∀ u v w : A,
      H.homAssociator (H.mul (u + v) (u + v)) (H.twist y) (H.twist w) =
        H.homAssociator (H.mul u u) (H.twist y) (H.twist w) +
          2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist w) +
          H.homAssociator (H.mul v v) (H.twist y) (H.twist w) := by
    intro u v w
    simp only [map_add, LinearMap.add_apply, homAssociator_add_left,
      IsCommutative.mul_comm (H := H) v u, two_nsmul]
    abel
  have h2var : ∀ u v : A,
      2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
        H.homAssociator (H.mul u u) (H.twist y) (H.twist v) +
        2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist v) +
        H.homAssociator (H.mul v v) (H.twist y) (H.twist u) = 0 := by
    intro u v
    have huv := hf (u + v)
    rw [H.twist.map_add u v, homAssociator_add_right, hexp u v u, hexp u v v, hf u, hf v,
      zero_add, add_zero] at huv
    calc
      2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
          H.homAssociator (H.mul u u) (H.twist y) (H.twist v) +
          2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist v) +
          H.homAssociator (H.mul v v) (H.twist y) (H.twist u)
        = 2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
            H.homAssociator (H.mul v v) (H.twist y) (H.twist u) +
            (H.homAssociator (H.mul u u) (H.twist y) (H.twist v) +
              2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist v)) := by abel
      _ = 0 := huv
  have hneg1 : ∀ p q r : A, H.homAssociator (-p) q r = -H.homAssociator p q r := by
    intro p q r; simp only [homAssociator_def, map_neg, LinearMap.neg_apply]; abel
  have hneg3 : ∀ p q r : A, H.homAssociator p q (-r) = -H.homAssociator p q r := by
    intro p q r; simp only [homAssociator_def, map_neg]; abel
  have hQ : ∀ u v : A,
      2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
        H.homAssociator (H.mul u u) (H.twist y) (H.twist v) = 0 := by
    intro u v
    have hpos := h2var u v
    have hneg := h2var u (-v)
    simp only [map_neg, LinearMap.neg_apply, hneg1, hneg3, neg_neg, smul_neg] at hneg
    have hdiff : 2 • (2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
        H.homAssociator (H.mul u u) (H.twist y) (H.twist v)) = 0 := by
      calc
        2 • (2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
            H.homAssociator (H.mul u u) (H.twist y) (H.twist v))
          = (2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
              H.homAssociator (H.mul u u) (H.twist y) (H.twist v) +
              2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist v) +
              H.homAssociator (H.mul v v) (H.twist y) (H.twist u)) -
            (-(2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u)) +
              -H.homAssociator (H.mul u u) (H.twist y) (H.twist v) +
              2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist v) +
              H.homAssociator (H.mul v v) (H.twist y) (H.twist u)) := by
            simp only [two_nsmul]; abel
        _ = 0 - 0 := by rw [hpos, hneg]
        _ = 0 := sub_self 0
    have h2R : (2 : R) • (2 • H.homAssociator (H.mul u v) (H.twist y) (H.twist u) +
        H.homAssociator (H.mul u u) (H.twist y) (H.twist v)) = 0 := by
      simpa [two_smul, two_nsmul] using hdiff
    simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2R
  have hQab := hQ (a + b) c
  rw [hexp a b c] at hQab
  simp only [map_add, LinearMap.add_apply, homAssociator_add_left, homAssociator_add_right,
    smul_add] at hQab
  have hQa := hQ a c
  have hQb := hQ b c
  have h2sum : (2 : R) • (H.homAssociator (H.mul a b) (H.twist y) (H.twist c) +
      H.homAssociator (H.mul b c) (H.twist y) (H.twist a) +
      H.homAssociator (H.mul c a) (H.twist y) (H.twist b)) = 0 := by
    rw [two_smul]
    calc
      (H.homAssociator (H.mul a b) (H.twist y) (H.twist c) +
          H.homAssociator (H.mul b c) (H.twist y) (H.twist a) +
          H.homAssociator (H.mul c a) (H.twist y) (H.twist b)) +
        (H.homAssociator (H.mul a b) (H.twist y) (H.twist c) +
          H.homAssociator (H.mul b c) (H.twist y) (H.twist a) +
          H.homAssociator (H.mul c a) (H.twist y) (H.twist b))
        = (2 • H.homAssociator (H.mul a c) (H.twist y) (H.twist a) +
            2 • H.homAssociator (H.mul b c) (H.twist y) (H.twist a) +
            (2 • H.homAssociator (H.mul a c) (H.twist y) (H.twist b) +
              2 • H.homAssociator (H.mul b c) (H.twist y) (H.twist b)) +
            (H.homAssociator (H.mul a a) (H.twist y) (H.twist c) +
              2 • H.homAssociator (H.mul a b) (H.twist y) (H.twist c) +
              H.homAssociator (H.mul b b) (H.twist y) (H.twist c))) -
          (2 • H.homAssociator (H.mul a c) (H.twist y) (H.twist a) +
            H.homAssociator (H.mul a a) (H.twist y) (H.twist c)) -
          (2 • H.homAssociator (H.mul b c) (H.twist y) (H.twist b) +
            H.homAssociator (H.mul b b) (H.twist y) (H.twist c)) := by
          simp only [two_nsmul, IsCommutative.mul_comm (H := H) c a]; abel
      _ = 0 - 0 - 0 := by rw [hQab, hQa, hQb]
      _ = 0 := by simp
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2sum

/-- Over a commutative ring with `2` invertible (in particular any field of characteristic `0`),
every Hom-Jordan algebra `H = (A, μ, α_A)` is an `H`-bimodule over itself via the regular actions
`ρ_l = ρ_r = μ`. -/
instance isHomJordanBimodule_regular [Invertible (2 : R)]
    (H : HomAlgebra R A) [H.IsHomJordan] :
    IsHomJordanBimodule (BimoduleAction.regular H) := by
  rw [isHomJordanBimodule_iff_modAssoc]
  refine ⟨fun a v ↦ IsCommutative.mul_comm v a, fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
  · have hanti : ∀ x y z : A, H.homAssociator x y z = -H.homAssociator z y x := by
      intro x y z
      simp only [homAssociator_def, IsCommutative.mul_comm (H := H) x y,
        IsCommutative.mul_comm (H := H) (H.mul y x) (H.twist z),
        IsCommutative.mul_comm (H := H) y z,
        IsCommutative.mul_comm (H := H) (H.twist x) (H.mul z y)]
      abel
    have hlin := linearized_hom_jordan (H := H) b c a v
    simp only [BimoduleAction.regular_modAssocM]
    rw [hanti (H.twist a) (H.twist v) (H.mul b c),
      hanti (H.twist b) (H.twist v) (H.mul c a),
      hanti (H.twist c) (H.twist v) (H.mul a b)]
    calc
      -H.homAssociator (H.mul b c) (H.twist v) (H.twist a) +
          -H.homAssociator (H.mul c a) (H.twist v) (H.twist b) +
          -H.homAssociator (H.mul a b) (H.twist v) (H.twist c)
        = -(H.homAssociator (H.mul b c) (H.twist v) (H.twist a) +
            H.homAssociator (H.mul c a) (H.twist v) (H.twist b) +
            H.homAssociator (H.mul a b) (H.twist v) (H.twist c)) := by abel
      _ = 0 := by rw [hlin, neg_zero]
  · change H.homAssociator (H.mul v a) (H.twist b) (H.twist c) +
      H.homAssociator (H.mul v c) (H.twist b) (H.twist a) +
      H.homAssociator (H.mul a c) (H.twist b) (H.twist v) = 0
    have hlin := linearized_hom_jordan (H := H) a c v b
    rw [IsCommutative.mul_comm (H := H) c v] at hlin
    calc
      H.homAssociator (H.mul v a) (H.twist b) (H.twist c) +
          H.homAssociator (H.mul v c) (H.twist b) (H.twist a) +
          H.homAssociator (H.mul a c) (H.twist b) (H.twist v)
        = H.homAssociator (H.mul a c) (H.twist b) (H.twist v) +
            H.homAssociator (H.mul v c) (H.twist b) (H.twist a) +
            H.homAssociator (H.mul v a) (H.twist b) (H.twist c) := by abel
      _ = 0 := hlin

/-! ### 6. Symmetrization of Paired Special Modules and `A⁺`-Bimodules -/

/-- Let `H` be a multiplicative Hom-algebra (in particular any Hom-Jordan algebra) and
`B = (ρ₁, ρ₂)` a bimodule action on `M = (V, α_V)` such that `ρ₁` is a left special `H`-module,
`ρ₂` is a right special `H`-module, and the operator commutativity (middle Hom-associativity)
condition `ρ₂(ρ₁(a, v), α_A(b)) = ρ₁(α_A(a), ρ₂(v, b))` holds. Then the symmetrized action
`ρ_l = ρ₁ + ρ₂ ∘ τ₁`, `ρ_r = ρ₁ ∘ τ₂ + ρ₂` makes `(V, α_V)` a Hom-Jordan `H`-bimodule. -/
theorem isHomJordanBimodule_symmetrize {H : HomAlgebra R A}
    {M : HomModule R V} (B : BimoduleAction H M)
    [IsHomJordanLeftSpecial B.left] [IsHomJordanRightSpecial B.right]
    (hassoc : ∀ (a : A) (v : V) (b : A),
      B.right.act (B.left.act a v) (H.twist b) = B.left.act (H.twist a) (B.right.act v b)) :
    IsHomJordanBimodule B.symmetrize where
  right_eq_left a v := rfl
  r4 a b c v := by
    have hrc2 := IsHomJordanRightModule.rc2 (ρ := B.right) a b c v
    have hlc2 := IsHomJordanLeftModule.lc2 (ρ := B.left) a b c v
    have hswapL : ∀ x y z : A,
        B.left.act (H.twist (H.mul y z)) (M.twist (B.right.act v x)) =
          B.right.act (B.left.act (H.mul y z) (M.twist v)) (H.twist (H.twist x)) := fun x y z ↦ by
      rw [B.right.map_twist, ← hassoc (H.mul y z) (M.twist v) (H.twist x)]
    have hswapR : ∀ x y z : A,
        B.right.act (M.twist (B.left.act x v)) (H.twist (H.mul y z)) =
          B.left.act (H.twist (H.twist x)) (B.right.act (M.twist v) (H.mul y z)) := fun x y z ↦ by
      rw [B.left.map_twist, hassoc (H.twist x) (M.twist v) (H.mul y z)]
    simp only [BimoduleAction.symmetrize_right_act, map_add, LinearMap.add_apply, hswapL, hswapR]
    calc
      (B.left.act (H.twist (H.mul b c)) (M.twist (B.left.act a v)) +
          B.left.act (H.twist (H.twist a)) (B.right.act (M.twist v) (H.mul b c)) +
          (B.right.act (B.left.act (H.mul b c) (M.twist v)) (H.twist (H.twist a)) +
            B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)))) +
        (B.left.act (H.twist (H.mul c a)) (M.twist (B.left.act b v)) +
          B.left.act (H.twist (H.twist b)) (B.right.act (M.twist v) (H.mul c a)) +
          (B.right.act (B.left.act (H.mul c a) (M.twist v)) (H.twist (H.twist b)) +
            B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)))) +
        (B.left.act (H.twist (H.mul a b)) (M.twist (B.left.act c v)) +
          B.left.act (H.twist (H.twist c)) (B.right.act (M.twist v) (H.mul a b)) +
          (B.right.act (B.left.act (H.mul a b) (M.twist v)) (H.twist (H.twist c)) +
            B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))))
        = (B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
            B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
            B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) +
          (B.left.act (H.twist (H.mul b c)) (M.twist (B.left.act a v)) +
            B.left.act (H.twist (H.mul c a)) (M.twist (B.left.act b v)) +
            B.left.act (H.twist (H.mul a b)) (M.twist (B.left.act c v))) +
          (B.right.act (B.left.act (H.mul b c) (M.twist v)) (H.twist (H.twist a)) +
            B.right.act (B.left.act (H.mul c a) (M.twist v)) (H.twist (H.twist b)) +
            B.right.act (B.left.act (H.mul a b) (M.twist v)) (H.twist (H.twist c))) +
          (B.left.act (H.twist (H.twist a)) (B.right.act (M.twist v) (H.mul b c)) +
            B.left.act (H.twist (H.twist b)) (B.right.act (M.twist v) (H.mul c a)) +
            B.left.act (H.twist (H.twist c)) (B.right.act (M.twist v) (H.mul a b))) := by abel
      _ = (B.right.act (B.right.act (M.twist v) (H.mul b c)) (H.twist (H.twist a)) +
            B.right.act (B.right.act (M.twist v) (H.mul c a)) (H.twist (H.twist b)) +
            B.right.act (B.right.act (M.twist v) (H.mul a b)) (H.twist (H.twist c))) +
          (B.left.act (H.twist (H.twist a)) (B.left.act (H.mul b c) (M.twist v)) +
            B.left.act (H.twist (H.twist b)) (B.left.act (H.mul c a) (M.twist v)) +
            B.left.act (H.twist (H.twist c)) (B.left.act (H.mul a b) (M.twist v))) +
          (B.right.act (B.left.act (H.mul b c) (M.twist v)) (H.twist (H.twist a)) +
            B.right.act (B.left.act (H.mul c a) (M.twist v)) (H.twist (H.twist b)) +
            B.right.act (B.left.act (H.mul a b) (M.twist v)) (H.twist (H.twist c))) +
          (B.left.act (H.twist (H.twist a)) (B.right.act (M.twist v) (H.mul b c)) +
            B.left.act (H.twist (H.twist b)) (B.right.act (M.twist v) (H.mul c a)) +
            B.left.act (H.twist (H.twist c)) (B.right.act (M.twist v) (H.mul a b))) := by
          rw [hrc2, hlc2]
      _ = _ := by abel
  r5 a b c v := by
    have hrc3 := IsHomJordanRightModule.rc3 (ρ := B.right) a b c v
    have hlc3 := IsHomJordanLeftModule.lc3 (ρ := B.left) a b c v
    have hspecL := IsHomJordanLeftSpecial.left_special (ρ := B.left)
    have hspecR := IsHomJordanRightSpecial.right_special (ρ := B.right)
    have eR1 : B.right.act (M.twist (B.left.act a v)) (H.twist (H.mul b c)) =
        B.right.act (B.right.act (B.left.act a v) (H.twist b)) (H.twist (H.twist c)) +
          B.right.act (B.right.act (B.left.act a v) (H.twist c)) (H.twist (H.twist b)) := by
      rw [H.map_mul, hspecR (H.twist b) (H.twist c) (B.left.act a v)]
    have eR2 : B.right.act (M.twist (B.left.act b v)) (H.twist (H.mul c a)) =
        B.right.act (B.right.act (B.left.act b v) (H.twist c)) (H.twist (H.twist a)) +
          B.right.act (B.right.act (B.left.act b v) (H.twist a)) (H.twist (H.twist c)) := by
      rw [H.map_mul, hspecR (H.twist c) (H.twist a) (B.left.act b v)]
    have eR3 : B.right.act (M.twist (B.left.act c v)) (H.twist (H.mul a b)) =
        B.right.act (B.right.act (B.left.act c v) (H.twist a)) (H.twist (H.twist b)) +
          B.right.act (B.right.act (B.left.act c v) (H.twist b)) (H.twist (H.twist a)) := by
      rw [H.map_mul, hspecR (H.twist a) (H.twist b) (B.left.act c v)]
    have eL1 : B.left.act (H.twist (H.mul b c)) (M.twist (B.right.act v a)) =
        B.left.act (H.twist (H.twist b)) (B.left.act (H.twist c) (B.right.act v a)) +
          B.left.act (H.twist (H.twist c)) (B.left.act (H.twist b) (B.right.act v a)) := by
      rw [H.map_mul, hspecL (H.twist b) (H.twist c) (B.right.act v a)]
    have eL2 : B.left.act (H.twist (H.mul c a)) (M.twist (B.right.act v b)) =
        B.left.act (H.twist (H.twist c)) (B.left.act (H.twist a) (B.right.act v b)) +
          B.left.act (H.twist (H.twist a)) (B.left.act (H.twist c) (B.right.act v b)) := by
      rw [H.map_mul, hspecL (H.twist c) (H.twist a) (B.right.act v b)]
    have eL3 : B.left.act (H.twist (H.mul a b)) (M.twist (B.right.act v c)) =
        B.left.act (H.twist (H.twist a)) (B.left.act (H.twist b) (B.right.act v c)) +
          B.left.act (H.twist (H.twist b)) (B.left.act (H.twist a) (B.right.act v c)) := by
      rw [H.map_mul, hspecL (H.twist a) (H.twist b) (B.right.act v c)]
    have c1 : B.right.act (B.right.act (B.left.act a v) (H.twist c)) (H.twist (H.twist b)) =
        B.left.act (H.twist (H.twist a)) (B.right.act (B.right.act v c) (H.twist b)) := by
      rw [hassoc a v c, hassoc (H.twist a) (B.right.act v c) (H.twist b)]
    have c2 : B.right.act (B.right.act (B.left.act b v) (H.twist c)) (H.twist (H.twist a)) =
        B.right.act (B.left.act (H.twist b) (B.right.act v c)) (H.twist (H.twist a)) := by
      rw [hassoc b v c]
    have c3 : B.right.act (B.right.act (B.left.act b v) (H.twist a)) (H.twist (H.twist c)) =
        B.right.act (B.left.act (H.twist b) (B.right.act v a)) (H.twist (H.twist c)) := by
      rw [hassoc b v a]
    have c4 : B.right.act (B.right.act (B.left.act c v) (H.twist a)) (H.twist (H.twist b)) =
        B.left.act (H.twist (H.twist c)) (B.right.act (B.right.act v a) (H.twist b)) := by
      rw [hassoc c v a, hassoc (H.twist c) (B.right.act v a) (H.twist b)]
    have c5 : B.left.act (H.twist (H.twist b)) (B.left.act (H.twist c) (B.right.act v a)) =
        B.right.act (B.left.act (H.twist b) (B.left.act c v)) (H.twist (H.twist a)) := by
      rw [← hassoc c v a, ← hassoc (H.twist b) (B.left.act c v) (H.twist a)]
    have c6 : B.left.act (H.twist (H.twist a)) (B.left.act (H.twist c) (B.right.act v b)) =
        B.left.act (H.twist (H.twist a)) (B.right.act (B.left.act c v) (H.twist b)) := by
      rw [← hassoc c v b]
    have c7 : B.left.act (H.twist (H.twist c)) (B.left.act (H.twist a) (B.right.act v b)) =
        B.left.act (H.twist (H.twist c)) (B.right.act (B.left.act a v) (H.twist b)) := by
      rw [← hassoc a v b]
    have c8 : B.left.act (H.twist (H.twist b)) (B.left.act (H.twist a) (B.right.act v c)) =
        B.right.act (B.left.act (H.twist b) (B.left.act a v)) (H.twist (H.twist c)) := by
      rw [← hassoc a v c, ← hassoc (H.twist b) (B.left.act a v) (H.twist c)]
    simp only [BimoduleAction.symmetrize_right_act, BimoduleAction.symmetrize_left_act, map_add,
      LinearMap.add_apply]
    calc
      (B.left.act (H.twist (H.mul b c)) (M.twist (B.left.act a v)) +
          B.right.act (M.twist (B.left.act a v)) (H.twist (H.mul b c)) +
          (B.left.act (H.twist (H.mul b c)) (M.twist (B.right.act v a)) +
            B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)))) +
        (B.left.act (H.twist (H.mul c a)) (M.twist (B.left.act b v)) +
          B.right.act (M.twist (B.left.act b v)) (H.twist (H.mul c a)) +
          (B.left.act (H.twist (H.mul c a)) (M.twist (B.right.act v b)) +
            B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)))) +
        (B.left.act (H.twist (H.mul a b)) (M.twist (B.left.act c v)) +
          B.right.act (M.twist (B.left.act c v)) (H.twist (H.mul a b)) +
          (B.left.act (H.twist (H.mul a b)) (M.twist (B.right.act v c)) +
            B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))))
        = (B.right.act (M.twist (B.right.act v a)) (H.twist (H.mul b c)) +
            B.right.act (M.twist (B.right.act v b)) (H.twist (H.mul c a)) +
            B.right.act (M.twist (B.right.act v c)) (H.twist (H.mul a b))) +
          (B.left.act (H.twist (H.mul b c)) (M.twist (B.left.act a v)) +
            B.left.act (H.twist (H.mul c a)) (M.twist (B.left.act b v)) +
            B.left.act (H.twist (H.mul a b)) (M.twist (B.left.act c v))) +
          (B.right.act (M.twist (B.left.act a v)) (H.twist (H.mul b c)) +
            B.right.act (M.twist (B.left.act b v)) (H.twist (H.mul c a)) +
            B.right.act (M.twist (B.left.act c v)) (H.twist (H.mul a b))) +
          (B.left.act (H.twist (H.mul b c)) (M.twist (B.right.act v a)) +
            B.left.act (H.twist (H.mul c a)) (M.twist (B.right.act v b)) +
            B.left.act (H.twist (H.mul a b)) (M.twist (B.right.act v c))) := by abel
      _ = (B.right.act (B.right.act (B.right.act v a) (H.twist b)) (H.twist (H.twist c)) +
            B.right.act (B.right.act (B.right.act v c) (H.twist b)) (H.twist (H.twist a)) +
            B.right.act (M.twist (M.twist v)) (H.mul (H.mul a c) (H.twist b))) +
          (B.left.act (H.twist (H.twist c)) (B.left.act (H.twist b) (B.left.act a v)) +
            B.left.act (H.twist (H.twist a)) (B.left.act (H.twist b) (B.left.act c v)) +
            B.left.act (H.mul (H.mul a c) (H.twist b)) (M.twist (M.twist v))) +
          ((B.right.act (B.right.act (B.left.act a v) (H.twist b)) (H.twist (H.twist c)) +
              B.right.act (B.right.act (B.left.act a v) (H.twist c)) (H.twist (H.twist b))) +
            (B.right.act (B.right.act (B.left.act b v) (H.twist c)) (H.twist (H.twist a)) +
              B.right.act (B.right.act (B.left.act b v) (H.twist a)) (H.twist (H.twist c))) +
            (B.right.act (B.right.act (B.left.act c v) (H.twist a)) (H.twist (H.twist b)) +
              B.right.act (B.right.act (B.left.act c v) (H.twist b)) (H.twist (H.twist a)))) +
          ((B.left.act (H.twist (H.twist b)) (B.left.act (H.twist c) (B.right.act v a)) +
              B.left.act (H.twist (H.twist c)) (B.left.act (H.twist b) (B.right.act v a))) +
            (B.left.act (H.twist (H.twist c)) (B.left.act (H.twist a) (B.right.act v b)) +
              B.left.act (H.twist (H.twist a)) (B.left.act (H.twist c) (B.right.act v b))) +
            (B.left.act (H.twist (H.twist a)) (B.left.act (H.twist b) (B.right.act v c)) +
              B.left.act (H.twist (H.twist b)) (B.left.act (H.twist a) (B.right.act v c)))) := by
          rw [hrc3, hlc3, eR1, eR2, eR3, eL1, eL2, eL3]
      _ = _ := by
          rw [c1, c2, c3, c4, c5, c6, c7, c8]
          abel

/-- Every Hom-associative bimodule `(V, ρ₁, ρ₂, α_V)` over `H` gives rise to a Hom-Jordan
`H.plus`-bimodule via the symmetrized structure maps `ρ_l = ρ₁ + ρ₂ ∘ τ₁` and
`ρ_r = ρ₁ ∘ τ₂ + ρ₂`. -/
theorem isHomJordanBimodule_symmetrize_of_homAssoc {H : HomAlgebra R A}
    {M : HomModule R V} (B : BimoduleAction H M) [IsHomAssocBimodule B] :
    IsHomJordanBimodule (toPlusBimodule B).symmetrize := by
  have : IsHomJordanLeftSpecial (toPlusBimodule B).left :=
    isHomAssocLeftModule_toPlusLeftSpecial
  have : IsHomJordanRightSpecial (toPlusBimodule B).right :=
    isHomAssocRightModule_toPlusRightSpecial
  exact isHomJordanBimodule_symmetrize (toPlusBimodule B) (fun a v b ↦
    IsHomAssocBimodule.act_left_right_eq (B := B) a v b)

/-! ### 7. Twisted Sequence `V^{(n)}` and Split Null Extension -/

/-- Let `B` be a bimodule over a commutative Hom-algebra (in particular any Hom-Jordan algebra)
`H`, and let `n : ℕ` satisfy `α_V^n = id_V`. Then the twisted actions
`ρ_l^(n) = ρ_l ∘ (α_A^n ⊗ id_V)` and `ρ_r^(n) = ρ_r ∘ (id_V ⊗ α_A^n)` make `(V, α_V)` a
Hom-Jordan `H`-bimodule `V^(n)`. -/
theorem isHomJordanBimodule_twistPow {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} (B : BimoduleAction H M) [IsHomJordanBimodule B]
    (n : ℕ) (hn : ∀ v : V, M.twistPow n v = v) :
    IsHomJordanBimodule (B.twistPow n) := by
  rw [isHomJordanBimodule_iff_modAssoc]
  refine ⟨fun a v ↦ IsHomJordanBimodule.right_eq_left (B := B) (H.twistPow n a) v,
    fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
  · have hstep : ∀ x y z : A,
        BimoduleAction.modAssocM (B.twistPow n) (H.twist x) (M.twist v) (H.mul y z) =
          M.twistPow n (BimoduleAction.modAssocM B (H.twist x) (M.twist v) (H.mul y z)) := by
      intro x y z
      rw [BimoduleAction.modAssocM_twistPow, BimoduleAction.map_twistPow_modAssocM,
        hn (M.twist v)]
    rw [hstep a b c, hstep b c a, hstep c a b, ← map_add, ← map_add,
      IsHomJordanBimodule.nr4 (B := B) a b c v, map_zero]
  · have h1 : BimoduleAction.modAssocR (B.twistPow n).right
        ((B.twistPow n).right.act v a) (H.twist b) (H.twist c) =
        BimoduleAction.modAssocR B.right (B.right.act v (H.twistPow n a))
          (H.twist (H.twistPow n b)) (H.twist (H.twistPow n c)) := by
      change BimoduleAction.modAssocR (B.right.twistPowRight n)
        (B.right.act v (H.twistPow n a)) (H.twist b) (H.twist c) = _
      rw [BimoduleAction.modAssocR_twistPowRight]
      congr 1 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    have h2 : BimoduleAction.modAssocR (B.twistPow n).right
        ((B.twistPow n).right.act v c) (H.twist b) (H.twist a) =
        BimoduleAction.modAssocR B.right (B.right.act v (H.twistPow n c))
          (H.twist (H.twistPow n b)) (H.twist (H.twistPow n a)) := by
      change BimoduleAction.modAssocR (B.right.twistPowRight n)
        (B.right.act v (H.twistPow n c)) (H.twist b) (H.twist a) = _
      rw [BimoduleAction.modAssocR_twistPowRight]
      congr 1 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    have h3 : BimoduleAction.modAssocL (B.twistPow n).left (H.mul a c) (H.twist b) (M.twist v) =
        BimoduleAction.modAssocL B.left (H.mul (H.twistPow n a) (H.twistPow n c))
          (H.twist (H.twistPow n b)) (M.twist v) := by
      change BimoduleAction.modAssocL (B.left.twistPowLeft n)
        (H.mul a c) (H.twist b) (M.twist v) = _
      rw [BimoduleAction.modAssocL_twistPowLeft, H.map_twistPow_mul]
      congr 1
      rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    rw [h1, h2, h3]
    exact IsHomJordanBimodule.nr5 (B := B) (H.twistPow n a) (H.twistPow n b) (H.twistPow n c) v

/-- If `α_V` is an involution (`α_V (α_V v) = v`) on a Hom-Jordan bimodule `B` over a commutative
Hom-algebra `H`, then twisting by `α_A²` yields a Hom-Jordan `H`-bimodule `V^{(2)}`. -/
theorem isHomJordanBimodule_twistPow_two_of_involution {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} (B : BimoduleAction H M) [IsHomJordanBimodule B]
    (hinv : ∀ v : V, M.twist (M.twist v) = v) :
    IsHomJordanBimodule (B.twistPow 2) :=
  isHomJordanBimodule_twistPow B 2 (fun v ↦ by simpa [HomModule.twistPow_succ_apply] using hinv v)

/-- When `3` is invertible in `R` (in particular over any field of characteristic `0`), the split
null extension `E = (A ⊕ V, μ̃, α̃)` of a Hom-Jordan algebra `H` by a Hom-Jordan bimodule `B` is a
Hom-Jordan algebra. -/
scoped instance isHomJordan_splitNullExt [Invertible (3 : R)]
    {H : HomAlgebra R A} [H.IsHomJordan]
    {M : HomModule R V} {B : BimoduleAction H M} [IsHomJordanBimodule B] :
    B.splitNullExt.IsHomJordan where
  mul_comm x y := by
    ext
    · exact IsCommutative.mul_comm x.1 y.1
    · simp only [BimoduleAction.splitNullExt_mul_snd,
        IsHomJordanBimodule.right_eq_left (B := B), add_comm]
  hom_jordan x y := by
    ext
    · exact IsHomJordan.hom_jordan x.1 y.1
    · simp only [BimoduleAction.splitNullExt_homAssociator_snd,
        BimoduleAction.splitNullExt_mul_fst, BimoduleAction.splitNullExt_mul_snd,
        BimoduleAction.splitNullExt_twist_fst, BimoduleAction.splitNullExt_twist_snd,
        Prod.snd_zero]
      have hsym := IsHomJordanBimodule.right_eq_left (B := B)
      have hmid : BimoduleAction.modAssocM B (H.mul x.1 x.1) (M.twist y.2) (H.twist x.1) = 0 :=
        IsHomJordanBimodule.modAssocM_sq_left_eq_zero (B := B) x.1 y.2
      have hnr5 := IsHomJordanBimodule.nr5 (B := B) x.1 y.1 x.1 x.2
      have haddR : BimoduleAction.modAssocR B.right
          (B.right.act x.2 x.1 + B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) =
          BimoduleAction.modAssocR B.right (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) +
            BimoduleAction.modAssocR B.right
              (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) := by
        simp only [BimoduleAction.modAssocR_def, map_add, LinearMap.add_apply]
        abel
      rw [← hsym x.1 x.2, haddR]
      calc
        BimoduleAction.modAssocL B.left (H.mul x.1 x.1) (H.twist y.1) (M.twist x.2) +
            BimoduleAction.modAssocM B (H.mul x.1 x.1) (M.twist y.2) (H.twist x.1) +
            (BimoduleAction.modAssocR B.right (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) +
              BimoduleAction.modAssocR B.right (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1))
          = (BimoduleAction.modAssocR B.right (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) +
              BimoduleAction.modAssocR B.right (B.right.act x.2 x.1) (H.twist y.1) (H.twist x.1) +
              BimoduleAction.modAssocL B.left (H.mul x.1 x.1) (H.twist y.1) (M.twist x.2)) +
            BimoduleAction.modAssocM B (H.mul x.1 x.1) (M.twist y.2) (H.twist x.1) := by abel
        _ = 0 + 0 := by rw [hnr5, hmid]
        _ = 0 := add_zero 0

end HomJordanModules

/-! ### 8. Ordinary Jordan Bimodules and Yau Twisting -/

section OrdinaryJordanYauTwist

variable {R : Type u} [CommRing R]
variable {A : Type v} [NonUnitalNonAssocCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- An ordinary Jordan bimodule `(V, l, r)` over a commutative non-unital non-associative
`R`-algebra `A` forms a Hom-Jordan bimodule `(V, id_V)` over the untwisted Hom-algebra
`(A, μ, id_A)`. -/
theorem isHomJordanBimodule_ofOrdinary
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hsym : ∀ (a : A) (v : V), r v a = l a v)
    (hr4 : ∀ (a b c : A) (v : V),
      r (r v a) (b * c) + r (r v b) (c * a) + r (r v c) (a * b) =
        r (r v (b * c)) a + r (r v (c * a)) b + r (r v (a * b)) c)
    (hr5 : ∀ (a b c : A) (v : V),
      r (r v a) (b * c) + r (r v b) (c * a) + r (r v c) (a * b) =
        r (r (r v a) b) c + r (r (r v c) b) a + l (a * c * b) v) :
    IsHomJordanBimodule
      (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩ :=
  ⟨hsym, hr4, hr5⟩

/-- Yau twisting deforms any Jordan bimodule `(V, l, r)` over a commutative non-unital
non-associative `R`-algebra `A` along compatible endomorphisms `(α_A, α_V)` into a Hom-Jordan
`A_{α_A}`-bimodule on `V_{α_V}` with actions `ρ̃_l = α_V ∘ l` and `ρ̃_r = α_V ∘ r`. -/
theorem isHomJordanBimodule_yauTwistBimodule
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a))
    [IsHomJordanBimodule (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩] :
    IsHomJordanBimodule (yauTwistBimodule αA αV l r hl hr) := by
  let B0 : BimoduleAction (ofNonUnitalAlg R A) (HomModule.id R V) :=
    ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩
  rw [isHomJordanBimodule_iff_modAssoc]
  have hmapM : ∀ (a : A) (v : V) (b : A),
      r (l (αA a) (αV v)) (αA b) - l (αA a) (r (αV v) (αA b)) =
        αV (BimoduleAction.modAssocM B0 a v b) := by
    intro a v b
    simp only [B0, BimoduleAction.modAssocM_def, ofNonUnitalAlg_twist, map_sub]
    rw [← hl, ← hr, ← hr, ← hl]
  have hmapR : ∀ (v : V) (a b : A),
      r (r (αV v) (αA a)) (αA b) - r (αV v) (αA a * αA b) =
        αV (BimoduleAction.modAssocR B0.right v a b) := by
    intro v a b
    simp only [B0, BimoduleAction.modAssocR_def, ofNonUnitalAlg_twist, ofNonUnitalAlg_mul,
      HomModule.id_twist, map_sub]
    rw [← hr, ← hr, ← _root_.map_mul αA, ← hr]
  have hmapL : ∀ (a b : A) (v : V),
      l (αA a * αA b) (αV v) - l (αA a) (l (αA b) (αV v)) =
        αV (BimoduleAction.modAssocL B0.left a b v) := by
    intro a b v
    simp only [B0, BimoduleAction.modAssocL_def, ofNonUnitalAlg_twist, ofNonUnitalAlg_mul,
      HomModule.id_twist, map_sub]
    rw [← _root_.map_mul αA, ← hl, ← hl, ← hl]
  refine ⟨fun a v ↦ ?_, fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
  · simp only [yauTwistBimodule_right_act, yauTwistBimodule_left_act]
    exact congrArg αV (IsHomJordanBimodule.right_eq_left (B := B0) a v)
  · rw [yauTwistBimodule_modAssocM, yauTwistBimodule_modAssocM, yauTwistBimodule_modAssocM]
    change αV (αV (r (l (αA a) (αV v)) (αA (b * c)) - l (αA a) (r (αV v) (αA (b * c))))) +
      αV (αV (r (l (αA b) (αV v)) (αA (c * a)) - l (αA b) (r (αV v) (αA (c * a))))) +
      αV (αV (r (l (αA c) (αV v)) (αA (a * b)) - l (αA c) (r (αV v) (αA (a * b))))) = 0
    rw [hmapM a v (b * c), hmapM b v (c * a), hmapM c v (a * b),
      ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
    have h4 := IsHomJordanBimodule.nr4 (B := B0) a b c v
    change αV (αV (αV (BimoduleAction.modAssocM B0 a v (b * c) +
      BimoduleAction.modAssocM B0 b v (c * a) + BimoduleAction.modAssocM B0 c v (a * b)))) = 0
    rw [show BimoduleAction.modAssocM B0 a v (b * c) + BimoduleAction.modAssocM B0 b v (c * a) +
      BimoduleAction.modAssocM B0 c v (a * b) = 0 from h4, map_zero, map_zero, map_zero]
  · rw [yauTwistBimodule_modAssocR, yauTwistBimodule_modAssocR, yauTwistBimodule_modAssocL]
    change αV (αV (r (r (αV (r v a)) (αA b)) (αA c) - r (αV (r v a)) (αA b * αA c))) +
      αV (αV (r (r (αV (r v c)) (αA b)) (αA a) - r (αV (r v c)) (αA b * αA a))) +
      αV (αV (l (αA (a * c) * αA b) (αV v) - l (αA (a * c)) (l (αA b) (αV v)))) = 0
    rw [hmapR (r v a) b c, hmapR (r v c) b a, hmapL (a * c) b v,
      ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
    have h5 := IsHomJordanBimodule.nr5 (B := B0) a b c v
    change αV (αV (αV (BimoduleAction.modAssocR B0.right (r v a) b c +
      BimoduleAction.modAssocR B0.right (r v c) b a +
      BimoduleAction.modAssocL B0.left (a * c) b v))) = 0
    rw [show BimoduleAction.modAssocR B0.right (r v a) b c +
      BimoduleAction.modAssocR B0.right (r v c) b a +
      BimoduleAction.modAssocL B0.left (a * c) b v = 0 from h5, map_zero, map_zero, map_zero]

/-- Given a Jordan bimodule `(V, l, r)` over a commutative non-unital non-associative `R`-algebra
`A` and compatible endomorphisms `(α_A, α_V)`, the twisted actions
`ρ̃_l^(n) = l ∘ (α_A^(n+1) ⊗ α_V)` and `ρ̃_r^(n) = r ∘ (α_V ⊗ α_A^(n+1))` make `V_{α_V}` a
Hom-Jordan `A_{α_A}`-bimodule for every `n : ℕ` (without needing any periodicity assumption on
`α_V`). -/
theorem isHomJordanBimodule_yauTwistBimodule_twistPow
    (αA : A →ₙₐ[R] A) (αV : V →ₗ[R] V)
    (l : A →ₗ[R] V →ₗ[R] V) (r : V →ₗ[R] A →ₗ[R] V)
    (hl : ∀ (a : A) (v : V), αV (l a v) = l (αA a) (αV v))
    (hr : ∀ (v : V) (a : A), αV (r v a) = r (αV v) (αA a))
    [IsHomJordanBimodule (H := ofNonUnitalAlg R A) (M := HomModule.id R V)
      ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩]
    (n : ℕ) :
    IsHomJordanBimodule ((yauTwistBimodule αA αV l r hl hr).twistPow n) := by
  let B0 : BimoduleAction (ofNonUnitalAlg R A) (HomModule.id R V) :=
    ⟨⟨l, fun _ _ ↦ rfl⟩, ⟨r, fun _ _ ↦ rfl⟩⟩
  let B := yauTwistBimodule αA αV l r hl hr
  have : IsHomJordanBimodule B := isHomJordanBimodule_yauTwistBimodule αA αV l r hl hr
  have hpowMul : ∀ (k : ℕ) (x y : A),
      (ofNonUnitalAlgTwist αA).twistPow k (x * y) =
        (ofNonUnitalAlgTwist αA).twistPow k x * (ofNonUnitalAlgTwist αA).twistPow k y := by
    intro k x y
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [HomModule.twistPow_succ_apply, ofNonUnitalAlgTwist_twist, ih,
          _root_.map_mul αA]
  rw [isHomJordanBimodule_iff_modAssoc]
  refine ⟨fun a v ↦ IsHomJordanBimodule.right_eq_left (B := B)
      ((ofNonUnitalAlgTwist αA).twistPow n a) v,
    fun a b c v ↦ ?_, fun a b c v ↦ ?_⟩
  · have hterm : ∀ x y z : A,
        BimoduleAction.modAssocM (B.twistPow n)
          ((ofNonUnitalAlgTwist αA).twist x) ((⟨αV⟩ : HomModule R V).twist v)
          ((ofNonUnitalAlgTwist αA).mul y z) =
        αV (αV (BimoduleAction.modAssocM B0
          ((ofNonUnitalAlgTwist αA).twistPow (n + 1) x) (αV v)
          ((ofNonUnitalAlgTwist αA).twistPow (n + 1) y *
            (ofNonUnitalAlgTwist αA).twistPow (n + 1) z))) := by
      intro x y z
      rw [BimoduleAction.modAssocM_twistPow]
      change BimoduleAction.modAssocM B
        ((ofNonUnitalAlgTwist αA).twistPow n ((ofNonUnitalAlgTwist αA).twist x)) (αV v)
        ((ofNonUnitalAlgTwist αA).twistPow n ((ofNonUnitalAlgTwist αA).twist (y * z))) = _
      rw [← HomModule.twistPow_succ_apply', ← HomModule.twistPow_succ_apply',
        hpowMul (n + 1) y z, yauTwistBimodule_modAssocM]
      rfl
    rw [hterm a b c, hterm b c a, hterm c a b, ← map_add, ← map_add, ← map_add, ← map_add]
    have h4 := IsHomJordanBimodule.nr4 (B := B0)
      ((ofNonUnitalAlgTwist αA).twistPow (n + 1) a)
      ((ofNonUnitalAlgTwist αA).twistPow (n + 1) b)
      ((ofNonUnitalAlgTwist αA).twistPow (n + 1) c) (αV v)
    simp only [ofNonUnitalAlg_twist, ofNonUnitalAlg_mul, HomModule.id_twist] at h4
    rw [h4, map_zero, map_zero]
  · let H := ofNonUnitalAlgTwist αA
    have h1 : BimoduleAction.modAssocR (B.twistPow n).right
        ((B.twistPow n).right.act v a) (H.twist b) (H.twist c) =
        BimoduleAction.modAssocR B.right (B.right.act v (H.twistPow n a))
          (H.twist (H.twistPow n b)) (H.twist (H.twistPow n c)) := by
      change BimoduleAction.modAssocR (B.right.twistPowRight n)
        (B.right.act v (H.twistPow n a)) (H.twist b) (H.twist c) = _
      rw [BimoduleAction.modAssocR_twistPowRight]
      congr 1 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    have h2 : BimoduleAction.modAssocR (B.twistPow n).right
        ((B.twistPow n).right.act v c) (H.twist b) (H.twist a) =
        BimoduleAction.modAssocR B.right (B.right.act v (H.twistPow n c))
          (H.twist (H.twistPow n b)) (H.twist (H.twistPow n a)) := by
      change BimoduleAction.modAssocR (B.right.twistPowRight n)
        (B.right.act v (H.twistPow n c)) (H.twist b) (H.twist a) = _
      rw [BimoduleAction.modAssocR_twistPowRight]
      congr 1 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    have h3 : BimoduleAction.modAssocL (B.twistPow n).left
        (H.mul a c) (H.twist b) ((⟨αV⟩ : HomModule R V).twist v) =
        BimoduleAction.modAssocL B.left (H.mul (H.twistPow n a) (H.twistPow n c))
          (H.twist (H.twistPow n b)) ((⟨αV⟩ : HomModule R V).twist v) := by
      change BimoduleAction.modAssocL (B.left.twistPowLeft n)
        (H.mul a c) (H.twist b) ((⟨αV⟩ : HomModule R V).twist v) = _
      rw [BimoduleAction.modAssocL_twistPowLeft, H.map_twistPow_mul]
      congr 1
      rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']
    rw [h1, h2, h3]
    exact IsHomJordanBimodule.nr5 (B := B) (H.twistPow n a) (H.twistPow n b) (H.twistPow n c) v

end OrdinaryJordanYauTwist

end Papers.arxiv_1804_00835
