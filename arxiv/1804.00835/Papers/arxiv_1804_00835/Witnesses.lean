module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sylvain Attan, "Bimodules over Hom-Jordan and Hom-alternative algebras", arXiv:1804.00835 (v1),
https://arxiv.org/abs/1804.00835. Original paper copyright (c) 2018 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1804_00835.HomJordanBimodule
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:1804.00835v1`)

Concrete non-degenerate models over the characteristic-zero field $\mathbb{Q}$ instantiating all
classes, constructions, and theorems of `arXiv:1804.00835v1`:

1. **Yau-twisted Zorn split octonions (`octonionFlipTwist`)**: on $\mathrm{Octonion}\,\mathbb{Q}$
   with the nontrivial order-$2$ algebra automorphism $\alpha$ negating the second and third vector
   coordinates, $(\mathrm{Octonion}\,\mathbb{Q})_\alpha$ is a genuinely Hom-alternative,
   non-Hom-associative algebra, its regular bimodule and twisted sequence $V^{(n)}$ are
   non-degenerate Hom-alternative bimodules, its plus Hom-algebra
   $(\mathrm{Octonion}\,\mathbb{Q})_\alpha^+$ is Hom-Jordan, and its split null extensions are
   Hom-alternative.
2. **Yau-twisted $2 \times 2$ rational matrices (`mat2ConjTwist`)**: conjugation by
   $\mathrm{diag}(1, -1)$ on $M_2(\mathbb{Q})$ yields a Hom-associative algebra with
   $\alpha \neq \mathrm{id}$, non-commutative multiplication, Hom-associative regular bimodule, and
   non-trivial symmetrized Hom-Jordan $A^+$-bimodule and split null extension.
3. **Yau-twisted non-associative Jordan matrix algebra (`antiCommMat2ConjHom`)**: on the
   $4$-dimensional commutative Jordan algebra $J = M_2(\mathbb{Q})^+$ (`AntiCommutator (Matrix
   (Fin 2) (Fin 2) ℚ)`), which is genuinely non-associative, conjugation by $\mathrm{diag}(1, -1)$
   gives a non-identity Jordan automorphism and involution $\alpha_V^2 = \mathrm{id}_V$,
   instantiating the regular Hom-Jordan bimodule, Yau-twisted Hom-Jordan bimodules (Theorem 4.14),
   the unconditional $n$-fold twisted family (Corollary 4.15), the involution twist
   (Corollary 4.13), and the Hom-Jordan split null extension (Theorem 4.16).

## Main declarations

- `Papers.arxiv_1804_00835.octonionFlipHom`, `Papers.arxiv_1804_00835.octonionFlipTwist`,
  `Papers.arxiv_1804_00835.isHomAlternative_octonionFlipTwist`
- `Papers.arxiv_1804_00835.mat2DiagConjHom`, `Papers.arxiv_1804_00835.mat2ConjTwist`,
  `Papers.arxiv_1804_00835.isHomAssociative_mat2ConjTwist`
- `Papers.arxiv_1804_00835.antiCommMat2ConjHom`,
  `Papers.arxiv_1804_00835.antiCommMat2ConjHom_involution`,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_antiCommMat2_regular`

## Source correspondence

- `main.tex` (`arXiv:1804.00835v1`):
  - Intended-domain non-vacuity across Sections 2, 3, and 4: `octonionFlipTwist`, `mat2ConjTwist`,
    `antiCommMat2ConjHom`.
-/

public section

namespace Papers.arxiv_1804_00835

open HomAlgebra PaperLib
open scoped Papers.arxiv_1804_00835

private instance instInvertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
private instance instInvertibleThreeRat : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)

/-! ### 1. Non-Associative Hom-Alternative Witness: Yau-Twisted Split Octonions over `ℚ` -/

/-- Sign-flip `diag(1, -1, -1)` on `Fin 3 → ℚ` preserving the 3D dot product and cross product:
`(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)`. -/
@[expose, nolint defsWithUnderscore] def vec3SignFlip (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i ↦ if i = 0 then v 0 else -v i

@[simp]
private theorem vec3SignFlip_zero (v : Fin 3 → ℚ) : vec3SignFlip v 0 = v 0 := rfl

@[simp]
private theorem vec3SignFlip_one (v : Fin 3 → ℚ) : vec3SignFlip v 1 = -v 1 := rfl

@[simp]
private theorem vec3SignFlip_two (v : Fin 3 → ℚ) : vec3SignFlip v 2 = -v 2 := rfl

/-- Nontrivial order-2 algebra automorphism of Zorn's split octonion algebra `TauCeti.Octonion ℚ`
acting as `(x₀, -x₁, -x₂)` on both vector entries. -/
@[expose, nolint defsWithUnderscore]
def octonionFlipHom : TauCeti.Octonion ℚ →ₙₐ[ℚ] TauCeti.Octonion ℚ where
  toFun x := ⟨x.a, x.b, vec3SignFlip x.v, vec3SignFlip x.w⟩
  map_zero' := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;>
    · funext i; fin_cases i <;> simp [vec3SignFlip]
  map_add' x y := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;>
    · funext i; fin_cases i <;> simp [vec3SignFlip, add_comm]
  map_smul' r x := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;>
    · funext i; fin_cases i <;> simp [vec3SignFlip]
  map_mul' x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp only [TauCeti.Octonion.mul_a, Matrix.vec3_dotProduct, Fin.isValue,
        vec3SignFlip_zero, vec3SignFlip_one, vec3SignFlip_two]
      ring
    · simp only [TauCeti.Octonion.mul_b, Matrix.vec3_dotProduct, Fin.isValue,
        vec3SignFlip_zero, vec3SignFlip_one, vec3SignFlip_two]
      ring
    · funext i
      fin_cases i <;>
        simp [TauCeti.Octonion.mul_v, vec3SignFlip, cross_apply, smul_eq_mul] <;> ring
    · funext i
      fin_cases i <;>
        simp [TauCeti.Octonion.mul_w, vec3SignFlip, cross_apply, smul_eq_mul] <;> ring

/-- Yau-twisted Hom-alternative algebra `(Octonion ℚ)_{octonionFlipHom}` over `ℚ`. -/
@[expose, nolint defsWithUnderscore] def octonionFlipTwist : HomAlgebra ℚ (TauCeti.Octonion ℚ) :=
  HomAlgebra.ofNonUnitalAlgTwist octonionFlipHom

/-- `octonionFlipTwist` is a Hom-alternative algebra over `ℚ`. -/
scoped instance isHomAlternative_octonionFlipTwist : octonionFlipTwist.IsHomAlternative := by
  unfold octonionFlipTwist
  infer_instance

example : octonionFlipTwist.twist ≠ LinearMap.id := by
  intro h
  let e : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
  have he := congrArg (fun u : TauCeti.Octonion ℚ ↦ u.v 1) (LinearMap.congr_fun h e)
  simp [octonionFlipTwist, octonionFlipHom, e] at he
  norm_num at he

example : ¬ octonionFlipTwist.IsHomAssociative := by
  intro h
  let x : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
  let y : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
  have hz := congrArg (fun u : TauCeti.Octonion ℚ ↦ u.v 1)
    (h.homAssociator_eq_zero x y z)
  simp only [octonionFlipTwist, HomAlgebra.ofNonUnitalAlgTwist_homAssociator] at hz
  simp [octonionFlipHom, vec3SignFlip, TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_a,
    TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_w, cross_apply, x, y, z] at hz

example (n : ℕ) :
    ((BimoduleAction.regular octonionFlipTwist).twistPow n).splitNullExt.IsHomAlternative :=
  inferInstance

/-! ### 2. Non-Trivial Hom-Associative & Hom-Jordan Symmetrized Witness (`M₂(ℚ)`) -/

/-- Conjugation by `diag(1, -1)` as a `ℚ`-algebra automorphism of `2 × 2` matrices:
`[[a, b], [c, d]] ↦ [[a, -b], [-c, d]]`. -/
@[expose, nolint defsWithUnderscore]
def mat2DiagConjHom : Matrix (Fin 2) (Fin 2) ℚ →ₙₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun M := Matrix.of fun i j ↦ if i = j then M i j else -M i j
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' M N := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r M := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' M N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Yau-twisted `2 × 2` matrix Hom-associative algebra over `ℚ`. -/
@[expose, nolint defsWithUnderscore] def mat2ConjTwist : HomAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  HomAlgebra.ofNonUnitalAlgTwist mat2DiagConjHom

/-- `mat2ConjTwist` is a Hom-associative algebra over `ℚ`. -/
scoped instance isHomAssociative_mat2ConjTwist : mat2ConjTwist.IsHomAssociative := by
  unfold mat2ConjTwist
  infer_instance

example : IsHomJordanBimodule (toPlusBimodule (BimoduleAction.regular mat2ConjTwist)).symmetrize :=
  isHomJordanBimodule_symmetrize_of_homAssoc (BimoduleAction.regular mat2ConjTwist)

example :
    (toPlusBimodule (BimoduleAction.regular mat2ConjTwist)).symmetrize.splitNullExt.IsHomJordan :=
  by
  have := isHomJordanBimodule_symmetrize_of_homAssoc (BimoduleAction.regular mat2ConjTwist)
  exact isHomJordan_splitNullExt

/-! ### 3. Non-Associative Jordan Algebra & Yau-Twisted Jordan Bimodule Witness (`M₂(ℚ)⁺`) -/

example :
    ¬ Std.Associative
      (· * · : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) →
        AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) →
        AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro ⟨hassoc⟩
  let x : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) :=
    AntiCommutator.toAntiComm (Matrix.single 0 0 1)
  let y : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) :=
    AntiCommutator.toAntiComm (Matrix.single 0 1 1)
  let z : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) :=
    AntiCommutator.toAntiComm (Matrix.single 1 0 1)
  have h := congrArg (fun u ↦ (AntiCommutator.ofAntiComm u) 1 1) (hassoc x y z)
  simp [x, y, z, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne] at h

/-- Conjugation by `diag(1, -1)` as a non-identity Jordan algebra automorphism of the
non-associative commutative Jordan algebra `AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)`. -/
@[expose, nolint defsWithUnderscore] def antiCommMat2ConjHom :
    AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) →ₙₐ[ℚ]
      AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) where
  toFun x := AntiCommutator.toAntiComm (mat2DiagConjHom (AntiCommutator.ofAntiComm x))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  map_mul' x y := by ext; simp [map_add]

/-- `antiCommMat2ConjHom` is a linear involution (`α² = id`) that is not the identity (`α ≠ id`). -/
theorem antiCommMat2ConjHom_involution (x : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)) :
    antiCommMat2ConjHom (antiCommMat2ConjHom x) = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiCommMat2ConjHom, mat2DiagConjHom]

example :
    antiCommMat2ConjHom ≠ NonUnitalAlgHom.id ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro h
  let y : AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ) :=
    AntiCommutator.toAntiComm (Matrix.single 0 1 1)
  have hy := congrArg (fun u ↦ (AntiCommutator.ofAntiComm u) 0 1) (DFunLike.congr_fun h y)
  simp [y, antiCommMat2ConjHom, mat2DiagConjHom] at hy
  norm_num at hy

/-- Regular ordinary Jordan bimodule instance on `AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)`. -/
instance isHomJordanBimodule_antiCommMat2_regular :
    IsHomJordanBimodule
      (H := HomAlgebra.ofNonUnitalAlg ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
      (M := HomModule.id ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
      ⟨⟨LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)), fun _ _ ↦ rfl⟩,
       ⟨LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)), fun _ _ ↦ rfl⟩⟩ :=
  isHomJordanBimodule_regular
    (HomAlgebra.ofNonUnitalAlg ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))

example :
    IsHomJordanBimodule
      (yauTwistBimodule antiCommMat2ConjHom (antiCommMat2ConjHom : _ →ₗ[ℚ] _)
        (LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
        (LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
        (fun x y ↦ _root_.map_mul antiCommMat2ConjHom x y)
        (fun x y ↦ _root_.map_mul antiCommMat2ConjHom x y)) :=
  isHomJordanBimodule_yauTwistBimodule _ _ _ _ _ _

example (n : ℕ) :
    IsHomJordanBimodule
      ((yauTwistBimodule antiCommMat2ConjHom (antiCommMat2ConjHom : _ →ₗ[ℚ] _)
        (LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
        (LinearMap.mul ℚ (AntiCommutator (Matrix (Fin 2) (Fin 2) ℚ)))
        (fun x y ↦ _root_.map_mul antiCommMat2ConjHom x y)
        (fun x y ↦ _root_.map_mul antiCommMat2ConjHom x y)).twistPow n) :=
  isHomJordanBimodule_yauTwistBimodule_twistPow _ _ _ _ _ _ n

example :
    IsHomJordanBimodule
      ((BimoduleAction.regular
        (HomAlgebra.ofNonUnitalAlgTwist antiCommMat2ConjHom)).twistPow 2) :=
  isHomJordanBimodule_twistPow_two_of_involution
    (BimoduleAction.regular (HomAlgebra.ofNonUnitalAlgTwist antiCommMat2ConjHom))
    antiCommMat2ConjHom_involution

example :
    (BimoduleAction.regular
      (HomAlgebra.ofNonUnitalAlgTwist antiCommMat2ConjHom)).splitNullExt.IsHomJordan :=
  inferInstance

end Papers.arxiv_1804_00835
