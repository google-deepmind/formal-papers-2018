module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hales, "Walter Talbot's thesis",
   arXiv:1805.06890 (v1), https://arxiv.org/abs/1805.06890. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.RealForm

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Hermitian Forms and Real-Form Decomposition

This module formalizes the general representation-theoretic setup of Section 1 of Thomas Hales's
synopsis of Walter Talbot's 1934 thesis (`arXiv:1805.06890v1`, `talbot.tex:22-71`):

* `hermitianForms V`: the real vector space $\mathrm{Herm}(V)$ of sesquilinear forms
  $h : V \times V \to \mathbb{C}$ satisfying $\overline{h(u, v)} = h(v, u)$ and
  $h(u, \mu v) = \mu\, h(u, v)$.
* `glActionHermitian` and `hermitianRepresentation`: the action $(g \cdot h)(u, v) =
  h(g^{-1} u, g^{-1} v)$ of $GL(V)$ on $\mathrm{Herm}(V)$ and its restriction to any group
  representation $\rho : \mathrm{Representation}\ \mathbb{C}\ W\ V$.
* `hermitianEquivSymProdAlt` and `hermitianRepEquivSymProdAlt`: breaking $\mathrm{Herm}(V)$ into
  real and imaginary parts on a real form $V_{\mathbb{R}}$, yielding the $W$-equivariant
  isomorphism $\mathrm{Herm}(V) \cong \mathrm{Sym}^2(V_{\mathbb{R}}) \oplus
  \Lambda^2(V_{\mathbb{R}}) \cong \mathrm{Bilin}(V_{\mathbb{R}})$ and the corresponding
  character formulas.
* `stdComplexSubmodule`, `stdRealSubmodule`, `stdComplexRep`, and `stdRealRep`: the standard
  $(n - 1)$-dimensional representation $V = \{z \in \mathbb{C}^n \mid \sum_i z_i = 0\}$ of $S_n$
  and its real form $V_{\mathbb{R}} = \{x \in \mathbb{R}^n \mid \sum_i x_i = 0\}$.

## Main declarations

* `Papers.arxiv_1805_06890.hermitianForms`: the $\mathbb{R}$-submodule of Hermitian forms on $V$.
* `Papers.arxiv_1805_06890.glActionHermitian`: the $\mathbb{R}$-linear action of $GL(V)$ on
  $\mathrm{Herm}(V)$.
* `Papers.arxiv_1805_06890.hermitianRepresentation` and `hermitianFDRep`: the induced real
  representation of a group $W$ on $\mathrm{Herm}(V)$.
* `Papers.arxiv_1805_06890.symBilinSubmodule` and `altBilinSubmodule`: symmetric and alternating
  $\mathbb{R}$-bilinear forms on a real vector space $U$.
* `Papers.arxiv_1805_06890.hermitianRepEquivSymProdAlt` and `symProdAltRepEquivBilin`:
  equivariant decomposition $\mathrm{Herm}(\mathbb{C} \otimes_{\mathbb{R}} U) \cong
  \mathrm{Sym}^2(U) \oplus \Lambda^2(U) \cong \mathrm{Bilin}(U)$.
* `Papers.arxiv_1805_06890.char_hermitianRepresentation_of_isRealForm`: character identity
  $\chi_{\mathrm{Herm}(V)}(g) = \chi_{V_{\mathbb{R}}}(g)^2 = \chi_{V_{\mathbb{R}} \otimes
  V_{\mathbb{R}}}(g)$ for finite groups.
* `Papers.arxiv_1805_06890.stdComplexSubmodule`, `stdRealSubmodule`, `stdComplexRep`, and
  `stdRealRep`: canonical carriers for the standard representation of $S_n$ and its real form.

## Source correspondence

* `talbot.tex:28-35`: `hermitianForms`, `mem_hermitianForms_iff`, `hermitianForms_conj_symm`,
  `hermitianForms_map_smul_left`, `hermitianForms_map_smul_right`.
* `talbot.tex:36-41`: `glActionHermitian`, `hermitianRepresentation`, `hermitianFDRep`.
* `talbot.tex:44-53`: `stdComplexSubmodule`, `stdRealSubmodule`, `stdComplexRep`, `stdRealRep`,
  `isRealForm_stdComplexRep`.
* `talbot.tex:61-68`: `symBilinSubmodule`, `altBilinSubmodule`, `hermitianEquivSymProdAlt`,
  `hermitianRepEquivSymProdAlt`, `symProdAltRepEquivBilin`, `char_symBilinRep`,
  `char_altBilinRep`, `char_hermitianRepresentation_of_isRealForm`.
-/

public section

namespace Papers.arxiv_1805_06890

open scoped TensorProduct Matrix
open CategoryTheory Module

/-! ### Hermitian Forms and the $GL(V)$-Action -/

section HermitianSpace

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- Sesquilinear forms $h : V \times V \to \mathbb{C}$ that are conjugate-linear in the first
argument and $\mathbb{C}$-linear in the second argument. -/
abbrev SesqFormC := V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ

/-- The real vector space $\mathrm{Herm}(V)$ of Hermitian forms on a complex vector space `V`,
consisting of sesquilinear forms $h : V \times V \to \mathbb{C}$ satisfying
$\overline{h(u, v)} = h(v, u)$ and $h(u, \mu v) = \mu\, h(u, v)$. -/
def hermitianForms : Submodule ℝ (SesqFormC V) where
  carrier := {h : SesqFormC V | h.IsSymm}
  zero_mem' := LinearMap.isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c {h} hh := by
    rw [Set.mem_ofPred_eq, LinearMap.isSymm_def] at hh ⊢
    intro u v
    simp [Complex.conj_ofReal, hh u v]

variable {V}

/-- Membership in `hermitianForms V` is characterized by Hermitian symmetry `LinearMap.IsSymm`. -/
@[simp]
theorem mem_hermitianForms_iff {h : SesqFormC V} : h ∈ hermitianForms V ↔ h.IsSymm :=
  Iff.rfl

/-- Conjugate symmetry $\overline{h(u, v)} = h(v, u)$ for $h \in \mathrm{Herm}(V)$. -/
theorem hermitianForms_conj_symm (h : hermitianForms V) (u v : V) :
    starRingEnd ℂ (h.1 u v) = h.1 v u :=
  h.2.eq u v

/-- Conjugate-linearity in the first argument: $h(\mu u, v) = \overline{\mu}\, h(u, v)$. -/
theorem hermitianForms_map_smul_left (h : hermitianForms V) (μ : ℂ) (u v : V) :
    h.1 (μ • u) v = starRingEnd ℂ μ * h.1 u v := by
  simp

/-- $\mathbb{C}$-linearity in the second argument: $h(u, \mu v) = \mu\, h(u, v)$. -/
theorem hermitianForms_map_smul_right (h : hermitianForms V) (μ : ℂ) (u v : V) :
    h.1 u (μ • v) = μ * h.1 u v := by
  simp

/-- The diagonal value $h(u, u)$ of a Hermitian form has zero imaginary part. -/
@[simp]
theorem hermitianForms_self_im (h : hermitianForms V) (u : V) : (h.1 u u).im = 0 := by
  have hconj := hermitianForms_conj_symm h u u
  have him := congrArg Complex.im hconj
  simp at him
  linarith

/-- The diagonal value $h(u, u)$ of a Hermitian form equals the cast of its real part. -/
theorem hermitianForms_self_eq_ofReal (h : hermitianForms V) (u : V) :
    h.1 u u = ((h.1 u u).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp

/-- Polarization identity: a Hermitian form vanishing on the diagonal is identically zero. -/
theorem hermitianForms_eq_zero_of_forall_self_eq_zero {h : hermitianForms V}
    (hz : ∀ u : V, h.1 u u = 0) : h = 0 := by
  ext u v
  have h1 := hz (u + v)
  have h2 := hz (u - v)
  have h3 := hz (u + Complex.I • v)
  have h4 := hz (u - Complex.I • v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hz, zero_add, add_zero,
    sub_zero, zero_sub, hermitianForms_map_smul_left, hermitianForms_map_smul_right,
    Complex.conj_I] at h1 h2 h3 h4
  have hreal : h.1 u v + h.1 v u = 0 := by linear_combination (h1 - h2) / 2
  have himag : Complex.I * (h.1 u v - h.1 v u) = 0 := by linear_combination (h3 - h4) / 2
  have hdiff : h.1 u v - h.1 v u = 0 := by
    have hmul := congrArg (Complex.I * ·) himag
    simp only [mul_zero, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_eq_zero] at hmul
    exact hmul
  simp only [Submodule.coe_zero, LinearMap.zero_apply]
  linear_combination (hreal + hdiff) / 2

/-- Raw sesquilinear pullback of `h` along a `ℂ`-linear equivalence `g : V ≃ₗ[ℂ] V`. -/
private def glPullbackSesq (g : V ≃ₗ[ℂ] V) (h : SesqFormC V) : SesqFormC V where
  toFun u :=
    { toFun := fun v ↦ h (g.symm u) (g.symm v)
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun μ v ↦ by simp }
  map_add' u₁ u₂ := by ext v; simp
  map_smul' μ u := by ext v; simp

/-- The $\mathbb{R}$-linear action $(g \cdot h)(u, v) = h(g^{-1} u, g^{-1} v)$ of
$g \in GL(V)$ on $\mathrm{Herm}(V)$. -/
def glActionHermitian (g : V ≃ₗ[ℂ] V) : hermitianForms V ≃ₗ[ℝ] hermitianForms V where
  toFun h :=
    ⟨glPullbackSesq g h.1, by
      rw [mem_hermitianForms_iff, LinearMap.isSymm_def]
      intro u v
      exact hermitianForms_conj_symm h (g.symm u) (g.symm v)⟩
  map_add' h₁ h₂ := by ext u v; rfl
  map_smul' c h := by ext u v; rfl
  invFun h :=
    ⟨glPullbackSesq g.symm h.1, by
      rw [mem_hermitianForms_iff, LinearMap.isSymm_def]
      intro u v
      exact hermitianForms_conj_symm h (g u) (g v)⟩
  left_inv h := by ext u v; simp [glPullbackSesq]
  right_inv h := by ext u v; simp [glPullbackSesq]

/-- Evaluation formula for the $GL(V)$-action on $\mathrm{Herm}(V)$. -/
@[simp]
theorem glActionHermitian_apply (g : V ≃ₗ[ℂ] V) (h : hermitianForms V) (u v : V) :
    (glActionHermitian g h).1 u v = h.1 (g.symm u) (g.symm v) := by
  simp [glActionHermitian, glPullbackSesq]

/-- Inverse evaluation formula for the $GL(V)$-action on $\mathrm{Herm}(V)$. -/
@[simp]
theorem glActionHermitian_symm_apply (g : V ≃ₗ[ℂ] V) (h : hermitianForms V) (u v : V) :
    ((glActionHermitian g).symm h).1 u v = h.1 (g u) (g v) := by
  simp [glActionHermitian, glPullbackSesq]

/-- The identity element of $GL(V)$ acts trivially on $\mathrm{Herm}(V)$. -/
theorem glActionHermitian_refl :
    glActionHermitian (LinearEquiv.refl ℂ V) = LinearEquiv.refl ℝ (hermitianForms V) := by
  ext h u v
  simp

/-- Composition law for the $GL(V)$-action on $\mathrm{Herm}(V)$. -/
theorem glActionHermitian_trans (g₁ g₂ : V ≃ₗ[ℂ] V) :
    glActionHermitian (g₁.trans g₂) = (glActionHermitian g₁).trans (glActionHermitian g₂) := by
  ext h u v
  simp

/-- Linear equivalence `V ≃ₗ[ℂ] V` induced by `ρ w` for a group representation `ρ`. -/
private def repToLinearEquiv {W : Type*} [Group W] (ρ : Representation ℂ W V) (w : W) :
    V ≃ₗ[ℂ] V where
  toLinearMap := ρ w
  invFun := ρ w⁻¹
  left_inv v := by
    change (ρ w⁻¹ * ρ w) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    simp
  right_inv v := by
    change (ρ w * ρ w⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    simp

/-- Given a complex representation `ρ : Representation ℂ W V`, the induced real representation of
`W` on $\mathrm{Herm}(V)$ given by $(w \cdot h)(u, v) = h(\rho(w^{-1}) u, \rho(w^{-1}) v)$. -/
def hermitianRepresentation {W : Type*} [Group W] (ρ : Representation ℂ W V) :
    Representation ℝ W (hermitianForms V) where
  toFun w := (glActionHermitian (repToLinearEquiv ρ w)).toLinearMap
  map_one' := by
    ext h u v
    simp [repToLinearEquiv]
  map_mul' w₁ w₂ := by
    ext h u v
    simp [repToLinearEquiv, mul_inv_rev]

/-- Evaluation formula for `hermitianRepresentation`. -/
@[simp]
theorem hermitianRepresentation_apply {W : Type*} [Group W] (ρ : Representation ℂ W V)
    (w : W) (h : hermitianForms V) (u v : V) :
    (hermitianRepresentation ρ w h).1 u v = h.1 (ρ w⁻¹ u) (ρ w⁻¹ v) := by
  simp [hermitianRepresentation, repToLinearEquiv]

end HermitianSpace

/-! ### Breaking $\mathrm{Herm}(V)$ into Real and Imaginary Parts -/

section RealImaginarySplit

variable (U : Type*) [AddCommGroup U] [Module ℝ U]

/-- The $\mathbb{R}$-submodule of symmetric $\mathbb{R}$-bilinear forms on `U`, modeling
$\mathrm{Sym}^2(U)^* \cong \mathrm{Sym}^2(U)$. -/
def symBilinSubmodule : Submodule ℝ (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) where
  carrier := {B | B.IsSymm}
  zero_mem' := LinearMap.isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c {B} hB := by
    rw [Set.mem_ofPred_eq, LinearMap.isSymm_def] at hB ⊢
    intro x y
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at hB ⊢
    rw [hB x y]

/-- The $\mathbb{R}$-submodule of alternating (skew-symmetric) $\mathbb{R}$-bilinear forms on `U`,
modeling $\Lambda^2(U)^* \cong \Lambda^2(U)$. -/
def altBilinSubmodule : Submodule ℝ (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) where
  carrier := {B | B.IsAlt}
  zero_mem' := fun x ↦ rfl
  add_mem' ha hb := fun x ↦ by simp [ha x, hb x]
  smul_mem' c {B} hB := fun x ↦ by simp [hB x]

variable {U}

/-- Membership in `symBilinSubmodule U` is characterized by `LinearMap.IsSymm`. -/
@[simp]
theorem mem_symBilinSubmodule_iff {B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ} :
    B ∈ symBilinSubmodule U ↔ B.IsSymm :=
  Iff.rfl

/-- Membership in `altBilinSubmodule U` is characterized by `LinearMap.IsAlt`. -/
@[simp]
theorem mem_altBilinSubmodule_iff {B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ} :
    B ∈ altBilinSubmodule U ↔ B.IsAlt :=
  Iff.rfl

/-- The real representation of `W` on `U →ₗ[ℝ] U →ₗ[ℝ] ℝ` given by
$(w \cdot B)(x, y) = B(\sigma(w^{-1}) x, \sigma(w^{-1}) y)$. -/
def bilinFormRep {W : Type*} [Group W] (σ : Representation ℝ W U) :
    Representation ℝ W (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) where
  toFun w :=
    { toFun := fun B ↦
        { toFun := fun x ↦
            { toFun := fun y ↦ B (σ w⁻¹ x) (σ w⁻¹ y)
              map_add' := fun y₁ y₂ ↦ by simp
              map_smul' := fun r y ↦ by simp }
          map_add' := fun x₁ x₂ ↦ by ext y; simp
          map_smul' := fun r x ↦ by ext y; simp }
      map_add' := fun B₁ B₂ ↦ by ext x y; rfl
      map_smul' := fun c B ↦ by ext x y; rfl }
  map_one' := by ext B x y; simp
  map_mul' w₁ w₂ := by ext B x y; simp [mul_inv_rev]

/-- Evaluation formula for `bilinFormRep`. -/
@[simp]
theorem bilinFormRep_apply {W : Type*} [Group W] (σ : Representation ℝ W U)
    (w : W) (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (x y : U) :
    (bilinFormRep σ w B) x y = B (σ w⁻¹ x) (σ w⁻¹ y) := by
  simp [bilinFormRep]

/-- The real representation of `W` on `symBilinSubmodule U` induced by
$(w \cdot B)(x, y) = B(\sigma(w^{-1}) x, \sigma(w^{-1}) y)$. -/
def symBilinRep {W : Type*} [Group W] (σ : Representation ℝ W U) :
    Representation ℝ W (symBilinSubmodule U) where
  toFun w :=
    { toFun := fun S ↦
        ⟨bilinFormRep σ w S.1, by
          rw [mem_symBilinSubmodule_iff, LinearMap.isSymm_def]
          intro x y
          simpa using S.2.eq (σ w⁻¹ x) (σ w⁻¹ y)⟩
      map_add' := fun S₁ S₂ ↦ by ext x y; rfl
      map_smul' := fun c S ↦ by ext x y; rfl }
  map_one' := by ext S x y; simp
  map_mul' w₁ w₂ := by ext S x y; simp

/-- Evaluation formula for `symBilinRep`. -/
@[simp]
theorem symBilinRep_apply {W : Type*} [Group W] (σ : Representation ℝ W U)
    (w : W) (S : symBilinSubmodule U) (x y : U) :
    (symBilinRep σ w S).1 x y = S.1 (σ w⁻¹ x) (σ w⁻¹ y) := by
  simp [symBilinRep]

/-- The real representation of `W` on `altBilinSubmodule U` induced by
$(w \cdot B)(x, y) = B(\sigma(w^{-1}) x, \sigma(w^{-1}) y)$. -/
def altBilinRep {W : Type*} [Group W] (σ : Representation ℝ W U) :
    Representation ℝ W (altBilinSubmodule U) where
  toFun w :=
    { toFun := fun A ↦
        ⟨bilinFormRep σ w A.1, fun x ↦ by
          simpa using A.2 (σ w⁻¹ x)⟩
      map_add' := fun A₁ A₂ ↦ by ext x y; rfl
      map_smul' := fun c A ↦ by ext x y; rfl }
  map_one' := by ext A x y; simp
  map_mul' w₁ w₂ := by ext A x y; simp

/-- Evaluation formula for `altBilinRep`. -/
@[simp]
theorem altBilinRep_apply {W : Type*} [Group W] (σ : Representation ℝ W U)
    (w : W) (A : altBilinSubmodule U) (x y : U) :
    (altBilinRep σ w A).1 x y = A.1 (σ w⁻¹ x) (σ w⁻¹ y) := by
  simp [altBilinRep]

/-- Splitting any $\mathbb{R}$-bilinear form $B$ into symmetric part $\frac{1}{2}(B + B^T)$ and
alternating part $\frac{1}{2}(B - B^T)$ gives an $\mathbb{R}$-linear equivalence
$\mathrm{SymBilin}(U) \times \mathrm{AltBilin}(U) \simeqₗ[\mathbb{R}] \mathrm{Bilin}(U)$. -/
noncomputable def symProdAltEquivBilin :
    (symBilinSubmodule U × altBilinSubmodule U) ≃ₗ[ℝ] (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) where
  toFun p := p.1.1 + p.2.1
  map_add' p₁ p₂ := by ext x y; simp [add_add_add_comm]
  map_smul' c p := by ext x y; simp [smul_add]
  invFun B :=
    (⟨(1 / 2 : ℝ) • (B + B.flip), by
        rw [mem_symBilinSubmodule_iff, LinearMap.isSymm_def]
        intro x y
        simp [add_comm]⟩,
     ⟨(1 / 2 : ℝ) • (B - B.flip), fun x ↦ by simp⟩)
  left_inv p := by
    ext x y
    · have hS := p.1.2.eq x y
      have hA := p.2.2.neg x y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        smul_eq_mul, RingHom.id_apply] at hS hA ⊢
      linarith
    · have hS := p.1.2.eq x y
      have hA := p.2.2.neg x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.flip_apply, smul_eq_mul, RingHom.id_apply] at hS hA ⊢
      linarith
  right_inv B := by
    ext x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, smul_eq_mul]
    linarith

/-- `symProdAltEquivBilin` is $W$-equivariant for every real representation `σ`. -/
noncomputable def symProdAltRepEquivBilin {W : Type*} [Group W] (σ : Representation ℝ W U) :
    ((symBilinRep σ).prod (altBilinRep σ)).Equiv (bilinFormRep σ) where
  toLinearEquiv := symProdAltEquivBilin
  isIntertwining' w := by
    refine LinearMap.ext fun p ↦ ?_
    ext x y
    simp [symProdAltEquivBilin]

/-- Helper identity: `(1 : ℂ) ⊗ₜ[ℝ] (r • y) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y)`. -/
private theorem one_tmul_real_smul (r : ℝ) (y : U) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • y) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
  simp [TensorProduct.smul_tmul', Algebra.smul_def]

/-- Real part of a Hermitian form $h \in \mathrm{Herm}(\mathbb{C} \otimes_{\mathbb{R}} U)$
restricted to $U \times U$. -/
private noncomputable def hermitianRePart (h : hermitianForms (ℂ ⊗[ℝ] U)) :
    symBilinSubmodule U :=
  ⟨{ toFun := fun x ↦
      { toFun := fun y ↦ (h.1 (1 ⊗ₜ x) (1 ⊗ₜ y)).re
        map_add' := fun y₁ y₂ ↦ by simp [TensorProduct.tmul_add]
        map_smul' := fun r y ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
          rw [one_tmul_real_smul, hermitianForms_map_smul_right]
          simp }
     map_add' := fun x₁ x₂ ↦ by ext y; simp [TensorProduct.tmul_add]
     map_smul' := fun r x ↦ by
       ext y
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
         RingHom.id_apply, smul_eq_mul]
       rw [one_tmul_real_smul, hermitianForms_map_smul_left]
       simp },
   by
     rw [mem_symBilinSubmodule_iff, LinearMap.isSymm_def]
     intro x y
     have hconj := hermitianForms_conj_symm h (1 ⊗ₜ x) (1 ⊗ₜ y)
     simpa using congrArg Complex.re hconj⟩

/-- Imaginary part of a Hermitian form $h \in \mathrm{Herm}(\mathbb{C} \otimes_{\mathbb{R}} U)$
restricted to $U \times U$. -/
private noncomputable def hermitianImPart (h : hermitianForms (ℂ ⊗[ℝ] U)) :
    altBilinSubmodule U :=
  ⟨{ toFun := fun x ↦
      { toFun := fun y ↦ (h.1 (1 ⊗ₜ x) (1 ⊗ₜ y)).im
        map_add' := fun y₁ y₂ ↦ by simp [TensorProduct.tmul_add]
        map_smul' := fun r y ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
          rw [one_tmul_real_smul, hermitianForms_map_smul_right]
          simp }
     map_add' := fun x₁ x₂ ↦ by ext y; simp [TensorProduct.tmul_add]
     map_smul' := fun r x ↦ by
       ext y
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
         RingHom.id_apply, smul_eq_mul]
       rw [one_tmul_real_smul, hermitianForms_map_smul_left]
       simp },
   fun x ↦ hermitianForms_self_im h (1 ⊗ₜ x)⟩

/-- Helper `ℝ`-bilinear form `(x, y) ↦ S(x, y) + I * A(x, y)` on `U`. -/
private def symAltComplexBilin (S : symBilinSubmodule U) (A : altBilinSubmodule U) :
    U →ₗ[ℝ] U →ₗ[ℝ] ℂ where
  toFun x :=
    { toFun := fun y ↦ (S.1 x y : ℂ) + Complex.I * (A.1 x y : ℂ)
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp [smul_eq_mul]; ring }
  map_add' x₁ x₂ := by ext y; simp; ring
  map_smul' r x := by ext y; simp [smul_eq_mul]; ring

/-- Right-`ℂ`-linear form on `ℂ ⊗[ℝ] U` induced by `(μ, x)` via
`(ν ⊗ₜ y) ↦ (conj μ * ν) * (S(x, y) + I * A(x, y))`. -/
private noncomputable def symAltRightLinear (S : symBilinSubmodule U) (A : altBilinSubmodule U)
    (μ : ℂ) (x : U) : (ℂ ⊗[ℝ] U) →ₗ[ℂ] ℂ :=
  let fℝ : (ℂ ⊗[ℝ] U) →ₗ[ℝ] ℂ :=
    TensorProduct.lift
      { toFun := fun ν : ℂ ↦
          { toFun := fun y : U ↦ (starRingEnd ℂ μ * ν) * symAltComplexBilin S A x y
            map_add' := fun y₁ y₂ ↦ by simp [mul_add]
            map_smul' := fun r y ↦ by
              simp only [map_smul, Complex.real_smul, RingHom.id_apply]
              ring }
        map_add' := fun ν₁ ν₂ ↦ by ext y; simp [mul_add, add_mul]
        map_smul' := fun r ν ↦ by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul, RingHom.id_apply,
            LinearMap.smul_apply]
          ring }
  { toFun := fℝ
    map_add' := fℝ.map_add
    map_smul' := fun α t ↦ by
      refine TensorProduct.inductionOn
        (motive := fun (z : ℂ ⊗[ℝ] U) ↦ fℝ (α • z) = RingHom.id ℂ α • fℝ z) t ?_ ?_
      · intro ν y
        have hsmul : α • (ν ⊗ₜ[ℝ] y) = (α * ν) ⊗ₜ[ℝ] y := TensorProduct.smul_tmul' α ν y
        rw [hsmul]
        simp only [fℝ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_eq_mul]
        ring
      · intro a b ha hb
        simp [map_add, ha, hb, mul_add] }

@[simp]
private theorem symAltRightLinear_tmul (S : symBilinSubmodule U) (A : altBilinSubmodule U)
    (μ ν : ℂ) (x y : U) :
    symAltRightLinear S A μ x (ν ⊗ₜ[ℝ] y) =
      (starRingEnd ℂ μ * ν) * ((S.1 x y : ℂ) + Complex.I * (A.1 x y : ℂ)) := by
  simp [symAltRightLinear, symAltComplexBilin]

/-- `ℝ`-bilinear form `(t₁, t₂) ↦ symAltToSesq S A t₁ t₂` constructed via `TensorProduct.lift`. -/
private noncomputable def symAltRealBilin (S : symBilinSubmodule U) (A : altBilinSubmodule U) :
    (ℂ ⊗[ℝ] U) →ₗ[ℝ] (ℂ ⊗[ℝ] U) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun μ ↦
        { toFun := fun x ↦ symAltRightLinear S A μ x
          map_add' := fun x₁ x₂ ↦ by
            refine LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_
            refine TensorProduct.inductionOn (motive := fun (z : ℂ ⊗[ℝ] U) ↦
              symAltRightLinear S A μ (x₁ + x₂) z =
                (symAltRightLinear S A μ x₁ + symAltRightLinear S A μ x₂) z) t₂ ?_ ?_
            · intro ν y; simp [mul_add]; ring
            · intro a b ha hb; simp [ha, hb, add_add_add_comm]
          map_smul' := fun r x ↦ by
            refine LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_
            refine TensorProduct.inductionOn (motive := fun (z : ℂ ⊗[ℝ] U) ↦
              symAltRightLinear S A μ (r • x) z =
                (RingHom.id ℝ r • symAltRightLinear S A μ x) z) t₂ ?_ ?_
            · intro ν y
              simp only [symAltRightLinear_tmul, map_smul, smul_eq_mul, Complex.ofReal_mul,
                LinearMap.smul_apply, RingHom.id_apply, Complex.real_smul]
              ring
            · intro a b ha hb; simp [ha, hb] }
      map_add' := fun μ₁ μ₂ ↦ by
        refine LinearMap.ext fun (x : U) ↦ LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_
        refine TensorProduct.inductionOn (motive := fun (z : ℂ ⊗[ℝ] U) ↦
          symAltRightLinear S A (μ₁ + μ₂) x z =
            (symAltRightLinear S A μ₁ x + symAltRightLinear S A μ₂ x) z) t₂ ?_ ?_
        · intro ν y; simp [add_mul]
        · intro a b ha hb; simp [ha, hb, add_add_add_comm]
      map_smul' := fun μ₁ μ₂ ↦ by
        refine LinearMap.ext fun (x : U) ↦ LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_
        refine TensorProduct.inductionOn (motive := fun (z : ℂ ⊗[ℝ] U) ↦
          symAltRightLinear S A (μ₁ • μ₂) x z =
            (RingHom.id ℝ μ₁ • symAltRightLinear S A μ₂ x) z) t₂ ?_ ?_
        · intro ν y
          simp only [symAltRightLinear_tmul, map_mul, LinearMap.smul_apply,
            RingHom.id_apply, Complex.real_smul, Complex.conj_ofReal]
          ring
        · intro a b ha hb
          simp only [LinearMap.smul_apply, RingHom.id_apply, Complex.real_smul] at ha hb
          simp only [map_add, LinearMap.smul_apply, RingHom.id_apply, Complex.real_smul,
            ha, hb] }

/-- Sesquilinear extension of `(S, A) ∈ SymBilin(U) × AltBilin(U)` to `ℂ ⊗[ℝ] U`,
sending `(μ ⊗ₜ x, ν ⊗ₜ y)` to `conj(μ) * ν * (S(x, y) + I * A(x, y))`. -/
private noncomputable def symAltToSesq (S : symBilinSubmodule U) (A : altBilinSubmodule U) :
    SesqFormC (ℂ ⊗[ℝ] U) where
  toFun := symAltRealBilin S A
  map_add' a b := map_add (symAltRealBilin S A) a b
  map_smul' α a := by
    refine LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_
    refine TensorProduct.inductionOn (motive := fun (z : ℂ ⊗[ℝ] U) ↦
      symAltRealBilin S A (α • z) t₂ = (starRingEnd ℂ α • symAltRealBilin S A z) t₂) a ?_ ?_
    · intro μ x
      have hsmul : α • (μ ⊗ₜ[ℝ] x) = (α * μ) ⊗ₜ[ℝ] x := TensorProduct.smul_tmul' α μ x
      rw [hsmul]
      refine TensorProduct.inductionOn (motive := fun (w : ℂ ⊗[ℝ] U) ↦
        symAltRealBilin S A ((α * μ) ⊗ₜ[ℝ] x) w =
          (starRingEnd ℂ α • symAltRealBilin S A (μ ⊗ₜ[ℝ] x)) w) t₂ ?_ ?_
      · intro ν y
        simp only [symAltRealBilin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          symAltRightLinear_tmul, map_mul, LinearMap.smul_apply, smul_eq_mul]
        ring
      · intro u v hu hv
        simp [hu, hv, mul_add]
    · intro u v hu hv
      simp [map_add, hu, hv]

@[simp]
private theorem symAltToSesq_tmul (S : symBilinSubmodule U) (A : altBilinSubmodule U)
    (μ ν : ℂ) (x y : U) :
    symAltToSesq S A (μ ⊗ₜ x) (ν ⊗ₜ y) =
      (starRingEnd ℂ μ * ν) * ((S.1 x y : ℂ) + Complex.I * (A.1 x y : ℂ)) := by
  simp [symAltToSesq, symAltRealBilin]

private theorem symAltToSesq_isSymm (S : symBilinSubmodule U) (A : altBilinSubmodule U) :
    (symAltToSesq S A).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro t₁ t₂
  refine TensorProduct.inductionOn (motive := fun (z₁ : ℂ ⊗[ℝ] U) ↦
    starRingEnd ℂ (symAltToSesq S A z₁ t₂) = symAltToSesq S A t₂ z₁) t₁ ?_ ?_
  · intro μ x
    refine TensorProduct.inductionOn (motive := fun (z₂ : ℂ ⊗[ℝ] U) ↦
      starRingEnd ℂ (symAltToSesq S A (μ ⊗ₜ x) z₂) = symAltToSesq S A z₂ (μ ⊗ₜ x)) t₂ ?_ ?_
    · intro ν y
      have hS : S.1 x y = S.1 y x := S.2.eq x y
      simp only [symAltToSesq_tmul, map_mul, map_add, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal, Complex.conj_I, ← A.2.neg x y, Complex.ofReal_neg,
        hS]
      ring
    · intro a b ha hb
      simp [ha, hb]
  · intro a b ha hb
    simp [ha, hb]

/-- Breaking $\mathrm{Herm}(\mathbb{C} \otimes_{\mathbb{R}} U)$ into real and imaginary parts
yields an $\mathbb{R}$-linear equivalence
$\mathrm{Herm}(\mathbb{C} \otimes_{\mathbb{R}} U) \simeqₗ[\mathbb{R}]
\mathrm{SymBilin}(U) \times \mathrm{AltBilin}(U)$. -/
noncomputable def hermitianEquivSymProdAlt :
    hermitianForms (ℂ ⊗[ℝ] U) ≃ₗ[ℝ] (symBilinSubmodule U × altBilinSubmodule U) where
  toFun h := (hermitianRePart h, hermitianImPart h)
  map_add' h₁ h₂ := by ext x y <;> rfl
  map_smul' c h := by
    ext x y <;> simp [hermitianRePart, hermitianImPart]
  invFun p := ⟨symAltToSesq p.1 p.2, symAltToSesq_isSymm p.1 p.2⟩
  left_inv h := by
    refine Subtype.ext (LinearMap.ext fun (t₁ : ℂ ⊗[ℝ] U) ↦ LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_)
    refine TensorProduct.inductionOn (motive := fun (z₁ : ℂ ⊗[ℝ] U) ↦
      symAltToSesq (hermitianRePart h) (hermitianImPart h) z₁ t₂ = h.1 z₁ t₂) t₁ ?_ ?_
    · intro μ x
      refine TensorProduct.inductionOn (motive := fun (z₂ : ℂ ⊗[ℝ] U) ↦
        symAltToSesq (hermitianRePart h) (hermitianImPart h) (μ ⊗ₜ x) z₂ = h.1 (μ ⊗ₜ x) z₂)
        t₂ ?_ ?_
      · intro ν y
        have hμ : μ ⊗ₜ[ℝ] x = μ • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hν : ν ⊗ₜ[ℝ] y = ν • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        conv_rhs => rw [hμ, hν]
        rw [hermitianForms_map_smul_left, hermitianForms_map_smul_right]
        simp only [symAltToSesq_tmul]
        dsimp only [hermitianRePart, hermitianImPart, LinearMap.coe_mk, AddHom.coe_mk]
        have hreim : ((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).re : ℂ) +
            ((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).im : ℂ) * Complex.I =
            h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) := Complex.re_add_im _
        calc
          (starRingEnd ℂ μ * ν) * (((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).re : ℂ) +
              Complex.I * ((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).im : ℂ)) =
            (starRingEnd ℂ μ * ν) * (((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).re : ℂ) +
              ((h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).im : ℂ) * Complex.I) := by ring
          _ = (starRingEnd ℂ μ * ν) * h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) := by rw [hreim]
          _ = starRingEnd ℂ μ * (ν * h.1 ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)) := by ring
      · intro a b ha hb
        simp [ha, hb]
    · intro a b ha hb
      simp [ha, hb]
  right_inv p := by
    ext x y
    · simp [hermitianRePart, symAltToSesq_tmul]
    · simp [hermitianImPart, symAltToSesq_tmul]

/-- `hermitianEquivSymProdAlt` is $W$-equivariant for every real representation `σ` of `W` on `U`
and its complexification `Representation.baseChange ℂ σ`. -/
noncomputable def hermitianRepEquivSymProdAlt {W : Type*} [Group W] (σ : Representation ℝ W U) :
    (hermitianRepresentation (Representation.baseChange ℂ σ)).Equiv
      ((symBilinRep σ).prod (altBilinRep σ)) where
  toLinearEquiv := hermitianEquivSymProdAlt
  isIntertwining' w := by
    ext h x y <;> simp [hermitianEquivSymProdAlt, hermitianRePart, hermitianImPart]

/-- Pullback of a Hermitian form along a `ℂ`-linear equivalence `e : V₁ ≃ₗ[ℂ] V₂`. -/
private def pullbackHermitianEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (e : V₁ ≃ₗ[ℂ] V₂) :
    hermitianForms V₂ ≃ₗ[ℝ] hermitianForms V₁ where
  toFun h :=
    ⟨{ toFun := fun u ↦
        { toFun := fun v ↦ h.1 (e u) (e v)
          map_add' := fun v₁ v₂ ↦ by simp
          map_smul' := fun μ v ↦ by simp }
       map_add' := fun u₁ u₂ ↦ by ext v; simp
       map_smul' := fun μ u ↦ by ext v; simp },
     by
       rw [mem_hermitianForms_iff, LinearMap.isSymm_def]
       intro u v
       exact hermitianForms_conj_symm h (e u) (e v)⟩
  map_add' h₁ h₂ := by ext u v; rfl
  map_smul' c h := by ext u v; rfl
  invFun h :=
    ⟨{ toFun := fun u ↦
        { toFun := fun v ↦ h.1 (e.symm u) (e.symm v)
          map_add' := fun v₁ v₂ ↦ by simp
          map_smul' := fun μ v ↦ by simp }
       map_add' := fun u₁ u₂ ↦ by ext v; simp
       map_smul' := fun μ u ↦ by ext v; simp },
     by
       rw [mem_hermitianForms_iff, LinearMap.isSymm_def]
       intro u v
       exact hermitianForms_conj_symm h (e.symm u) (e.symm v)⟩
  left_inv h := by ext u v; simp
  right_inv h := by ext u v; simp

/-- Given a complex representation `ρ : Representation ℂ W V` with a real form
`σ : Representation ℝ W U`, $\mathrm{Herm}(V)$ is $W$-equivariantly isomorphic to
$\mathrm{SymBilin}(U) \times \mathrm{AltBilin}(U)$ and to $\mathrm{Bilin}(U)$. -/
theorem nonempty_equiv_bilin_of_isRealForm {W : Type*} [Group W]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {σ : Representation ℝ W U} (hReal : ρ.IsRealForm σ) :
    Nonempty ((hermitianRepresentation ρ).Equiv (bilinFormRep σ)) := by
  rcases Representation.isRealForm_iff_nonempty_equiv.mp hReal with ⟨e⟩
  let eHerm : (hermitianRepresentation ρ).Equiv
      (hermitianRepresentation (Representation.baseChange ℂ σ)) :=
    { toLinearEquiv := pullbackHermitianEquiv e.toLinearEquiv
      isIntertwining' := fun w ↦ by
        refine LinearMap.ext fun h ↦
          Subtype.ext (LinearMap.ext fun (t₁ : ℂ ⊗[ℝ] U) ↦ LinearMap.ext fun (t₂ : ℂ ⊗[ℝ] U) ↦ ?_)
        have hw1 := LinearMap.congr_fun (e.isIntertwining' w⁻¹) t₁
        have hw2 := LinearMap.congr_fun (e.isIntertwining' w⁻¹) t₂
        simp only [LinearMap.coe_comp, Function.comp_apply] at hw1 hw2
        dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          pullbackHermitianEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [hermitianRepresentation_apply]
        rw [← hw1, ← hw2]
        rfl }
  exact ⟨(eHerm.trans (hermitianRepEquivSymProdAlt σ)).trans (symProdAltRepEquivBilin σ)⟩

/-! ### Character Formulas for $\mathrm{Sym}^2(U)$, $\Lambda^2(U)$, and $\mathrm{Herm}(V)$ -/

section CharacterFormulas

variable [FiniteDimensional ℝ U]

/-- Finite-dimensionality of `symBilinSubmodule U`. -/
instance instFiniteDimensionalSymBilinSubmodule :
    FiniteDimensional ℝ (symBilinSubmodule U) :=
  inferInstance

/-- Finite-dimensionality of `altBilinSubmodule U`. -/
instance instFiniteDimensionalAltBilinSubmodule :
    FiniteDimensional ℝ (altBilinSubmodule U) :=
  inferInstance

/-- Finite-dimensionality of `hermitianForms V` when `V` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalHermitianForms {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℝ (hermitianForms V) := by
  let bV := Module.finBasis ℂ V
  let evalMap : hermitianForms V →ₗ[ℝ]
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) → ℝ × ℝ) :=
    { toFun := fun h p ↦ ((h.1 (bV p.1) (bV p.2)).re, (h.1 (bV p.1) (bV p.2)).im)
      map_add' := fun h₁ h₂ ↦ by ext p <;> simp
      map_smul' := fun c h ↦ by ext p <;> simp }
  refine FiniteDimensional.of_injective evalMap ?_
  intro h₁ h₂ heq
  ext u v
  rw [← bV.sum_repr u, ← bV.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, hermitianForms_map_smul_left,
    hermitianForms_map_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun heq (j, i)
  dsimp [evalMap] at hij
  have hre : (h₁.1 (bV j) (bV i)).re = (h₂.1 (bV j) (bV i)).re := congrArg Prod.fst hij
  have him : (h₁.1 (bV j) (bV i)).im = (h₂.1 (bV j) (bV i)).im := congrArg Prod.snd hij
  have hceq : h₁.1 (bV j) (bV i) = h₂.1 (bV j) (bV i) := Complex.ext hre him
  rw [hceq]

/-- Bundled `FDRep ℝ W` object for `hermitianRepresentation ρ`. -/
noncomputable def hermitianFDRep {W : Type*} [Group W] (Vfd : FDRep ℂ W) : FDRep ℝ W :=
  FDRep.of (hermitianRepresentation Vfd.ρ)

/-- Character of `symBilinRep σ` evaluated at `w`:
$\chi_{\mathrm{Sym}^2(U)}(w) = \frac{1}{2}\bigl(\chi_U(w^{-1})^2 + \chi_U(w^{-2})\bigr)$. -/
theorem char_symBilinRep_inv {W : Type*} [Group W] (σ : Representation ℝ W U) (w : W) :
    (symBilinRep σ).character w =
      (1 / 2 : ℝ) * (σ.character w⁻¹ ^ 2 + σ.character ((w⁻¹) ^ 2)) := by
  classical
  let d := Module.finrank ℝ U
  let b : Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let symIdx := {p : Fin d × Fin d // p.1 ≤ p.2}
  let symCoeff (p : symIdx) (i j : Fin d) : ℝ :=
    if p.1.1 = p.1.2 then (if i = p.1.1 ∧ j = p.1.1 then 1 else 0)
    else (if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then 1 else 0)
  have hsymCoeff_symm : ∀ (p : symIdx) (i j : Fin d), symCoeff p i j = symCoeff p j i := by
    intro p i j
    simp only [symCoeff]
    split_ifs <;> tauto
  have hsymCoeff_basis_pair : ∀ (q : symIdx) (a c : Fin d) (hac : a ≤ c),
      symCoeff q a c = if q = ⟨(a, c), hac⟩ then 1 else 0 := by
    intro q a c hac
    by_cases hq : q = ⟨(a, c), hac⟩
    · subst hq
      dsimp only [symCoeff]
      split_ifs <;> simp_all
    · rw [ite_eq_right hq]
      have hne_pair : ¬ (a = q.1.1 ∧ c = q.1.2) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext rfl)
      have hne_swap : ¬ (a = q.1.2 ∧ c = q.1.1) := by
        rintro ⟨rfl, rfl⟩
        have heq : q.1.1 = q.1.2 := le_antisymm q.2 hac
        exact hne_pair ⟨heq.symm, heq⟩
      dsimp only [symCoeff]
      split_ifs with hq12 h1 h2
      · exact absurd ⟨h1.1, h1.2.trans hq12⟩ hne_pair
      · rfl
      · rcases h2 with h2 | h2
        · exact absurd h2 hne_pair
        · exact absurd h2 hne_swap
      · rfl
  let symForm (p : symIdx) : symBilinSubmodule U :=
    ⟨b.constr ℝ fun i ↦ b.constr ℝ fun j ↦ symCoeff p i j, by
      rw [mem_symBilinSubmodule_iff, LinearMap.isSymm_def]
      intro u v
      rw [← b.sum_repr u, ← b.sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Basis.constr_basis, RingHom.id_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsymCoeff_symm p i j]
      ring⟩
  have hsymForm_basis : ∀ (p : symIdx) (i j : Fin d),
      (symForm p).1 (b i) (b j) = symCoeff p i j := by
    intro p i j
    simp [symForm]
  have hsymForm_diag : ∀ (p q : symIdx),
      (symForm q).1 (b p.1.1) (b p.1.2) = if q = p then 1 else 0 := by
    intro p q
    rw [hsymForm_basis, hsymCoeff_basis_pair q p.1.1 p.1.2 p.2]
  have hli : LinearIndependent ℝ symForm := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hval := congrArg (fun S : symBilinSubmodule U ↦ S.1 (b p.1.1) (b p.1.2)) hc
    simp only [Finset.sum_apply, LinearMap.coe_sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Submodule.coe_zero, hsymForm_diag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hval
    exact hval
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range symForm) := by
    intro S _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun p ↦ S.1 (b p.1.1) (b p.1.2), ?_⟩
    ext u v
    rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, hsymForm_basis]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases hij : i ≤ j
    · simp_rw [hsymCoeff_basis_pair _ i j hij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · have hji : j ≤ i := le_of_not_ge hij
      have hS : S.1 (b j) (b i) = S.1 (b i) (b j) := S.2.eq (b j) (b i)
      simp_rw [hsymCoeff_symm _ i j, hsymCoeff_basis_pair _ j i hji, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hS]
  let bSym : Basis symIdx ℝ (symBilinSubmodule U) := Basis.mk hli hsp
  have hbSym : ∀ q : symIdx, bSym q = symForm q := fun q ↦ Basis.mk_apply hli hsp q
  have htr : (symBilinRep σ).character w =
      ∑ p : symIdx, bSym.repr (symBilinRep σ w (bSym p)) p := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℝ bSym, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [LinearMap.toMatrix_apply]
  have hdiag : ∀ p : symIdx,
      bSym.repr (symBilinRep σ w (bSym p)) p =
        (symForm p).1 (σ w⁻¹ (b p.1.1)) (σ w⁻¹ (b p.1.2)) := by
    intro p
    have hexp := bSym.sum_repr (symBilinRep σ w (bSym p))
    have hval := congrArg (fun S : symBilinSubmodule U ↦ S.1 (b p.1.1) (b p.1.2)) hexp
    conv_lhs at hval => simp only [hbSym]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hsymForm_diag, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hval
    rw [hbSym p, symBilinRep_apply] at hval
    rw [hbSym p]
    exact hval
  rw [htr]
  simp_rw [hdiag]
  generalize hMdef : (fun i j ↦ LinearMap.toMatrix b b (σ w⁻¹) i j) = M
  have hMentry : ∀ i : Fin d, σ w⁻¹ (b i) = ∑ k : Fin d, M k i • b k := by
    intro i
    rw [← b.sum_repr (σ w⁻¹ (b i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hMdef]
    simp [LinearMap.toMatrix_apply]
  have heval : ∀ p : symIdx,
      (symForm p).1 (σ w⁻¹ (b p.1.1)) (σ w⁻¹ (b p.1.2)) =
        if p.1.1 = p.1.2 then M p.1.1 p.1.1 * M p.1.1 p.1.1
        else M p.1.1 p.1.1 * M p.1.2 p.1.2 + M p.1.2 p.1.1 * M p.1.1 p.1.2 := by
    intro p
    rw [hMentry p.1.1, hMentry p.1.2]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymForm_basis, symCoeff]
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with heq
    · subst heq
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [mul_ite, mul_one, mul_zero]
      have hsplit : ∀ k : Fin d,
          (∑ l : Fin d, M l j * if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0) =
            if k = i then M j j else if k = j then M i j else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj, heq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hkj : k = j
          · subst hkj
            rw [Finset.sum_eq_single i]
            · simp [Ne.symm heq]
            · intro l _ hli; simp [hli, Ne.symm heq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hki, hkj]
      have hmul : ∀ x x_1 : Fin d,
          M x j * (if (x_1 = i ∧ x = j) ∨ (x_1 = j ∧ x = i) then M x_1 i else 0) =
            M x_1 i * (M x j * if (x_1 = i ∧ x = j) ∨ (x_1 = j ∧ x = i) then 1 else 0) := by
        intro x x_1; split_ifs <;> ring
      simp_rw [Finset.mul_sum, hmul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine (Finset.sum_congr rfl fun k _ ↦ by rw [hsplit k]).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          M k i * (if k = i then M j j else if k = j then M i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_erase] at hk
        simp only [hk.2.1, hk.1, ↓reduceIte, mul_zero]
      rw [hrest]
      simp only [ite_true, Ne.symm heq, ite_false, add_zero]
  simp_rw [heval]
  have hchar1 : σ.character w⁻¹ = ∑ i : Fin d, M i i := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, ← hMdef]
    rfl
  have hchar2 : σ.character ((w⁻¹) ^ 2) = ∑ i : Fin d, ∑ j : Fin d, M i j * M j i := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, sq,
      map_mul, LinearMap.toMatrix_mul]
    simp only [Matrix.diag, Matrix.mul_apply, ← hMdef]
  rw [hchar1, hchar2]
  have hdouble :
      (∑ i : Fin d, M i i) ^ 2 + ∑ i : Fin d, ∑ j : Fin d, M i j * M j i =
        2 * ∑ p : symIdx,
          if p.1.1 = p.1.2 then M p.1.1 p.1.1 * M p.1.1 p.1.1
          else M p.1.1 p.1.1 * M p.1.2 p.1.2 + M p.1.2 p.1.1 * M p.1.1 p.1.2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ i : Fin d,
        ∑ j : Fin d, (M i i * M j j + M i j * M j i) =
          (2 * (M i i * M i i)) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (M i i * M j j + M j i * M i j)) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (M i i * M j j + M i j * M j i)) := by
      intro i
      have huniv : (Finset.univ : Finset (Fin d)) =
          insert i (Finset.univ.filter (fun j ↦ i < j) ∪
            Finset.univ.filter (fun j ↦ j < i)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy i j with h1 | rfl | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)
      have hdisj1 : i ∉ Finset.univ.filter (fun j ↦ i < j) ∪
          Finset.univ.filter (fun j ↦ j < i) := by simp
      have hdisj2 : Disjoint (Finset.univ.filter (fun j ↦ i < j))
          (Finset.univ.filter (fun j ↦ j < i)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      conv_lhs => rw [huniv]
      rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      have hcomm : ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (M i i * M j j + M i j * M j i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (M i i * M j j + M j i * M i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm]
      ring
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i]
    simp only [Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), (M i i * M j j + M i j * M j i) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
            (M i i * M j j + M j i * M i j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    simp only [Finset.sum_add_distrib] at hswap
    rw [hswap]
    have hsub :
        (∑ p : symIdx,
          if p.1.1 = p.1.2 then M p.1.1 p.1.1 * M p.1.1 p.1.1
          else M p.1.1 p.1.1 * M p.1.2 p.1.2 + M p.1.2 p.1.1 * M p.1.1 p.1.2) =
        (∑ i : Fin d, M i i * M i i) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
            (M i i * M j j + M j i * M i j) := by
      let e : symIdx ≃ Σ i : Fin d, {j : Fin d // i < j} ⊕ Unit :=
        { toFun := fun p ↦
            if h : p.1.1 = p.1.2 then ⟨p.1.1, Sum.inr ()⟩
            else ⟨p.1.1, Sum.inl ⟨p.1.2, lt_of_le_of_ne p.2 h⟩⟩
          invFun := fun s ↦ by
            rcases s with ⟨i, ⟨j, hij⟩ | ⟨⟩⟩
            · exact ⟨(i, j), le_of_lt hij⟩
            · exact ⟨(i, i), le_rfl⟩
          left_inv := fun p ↦ by
            rcases p with ⟨⟨i, j⟩, hij⟩
            dsimp only
            by_cases h : i = j
            · subst h
              rw [dite_eq_left]
              rfl
            · rw [dite_eq_right]
              intro heq; exact absurd heq h
          right_inv := fun s ↦ by
            rcases s with ⟨i, ⟨j, hij⟩ | ⟨⟩⟩
            · simp [ne_of_lt hij]
            · simp }
      rw [Fintype.sum_equiv e _ (fun s ↦ by
        rcases s with ⟨i, ⟨j, _⟩ | ⟨⟩⟩
        · exact M i i * M j j + M j i * M i j
        · exact M i i * M i i)]
      · simp only [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_unique,
          Finset.sum_add_distrib]
        have hsub1 : ∀ x : Fin d, (∑ x_1 : {a : Fin d // x < a}, M x x * M x_1.1 x_1.1) =
            ∑ a ∈ Finset.univ.filter (fun a ↦ x < a), M x x * M a a :=
          fun x ↦ (Finset.sum_subtype (Finset.univ.filter (fun a ↦ x < a))
            (p := fun a ↦ x < a) (fun _ ↦ by simp) (fun a ↦ M x x * M a a)).symm
        have hsub2 : ∀ x : Fin d, (∑ x_1 : {a : Fin d // x < a}, M x_1.1 x * M x x_1.1) =
            ∑ a ∈ Finset.univ.filter (fun a ↦ x < a), M a x * M x a :=
          fun x ↦ (Finset.sum_subtype (Finset.univ.filter (fun a ↦ x < a))
            (p := fun a ↦ x < a) (fun _ ↦ by simp) (fun a ↦ M a x * M x a)).symm
        simp_rw [hsub1, hsub2]
        ring
      · intro p
        rcases p with ⟨⟨i, j⟩, hij⟩
        simp only [e, Equiv.coe_fn_mk]
        by_cases h : i = j
        · subst h
          rw [dite_eq_left]
          · simp
          · rfl
        · rw [dite_eq_right]
          · simp [h]
          · intro heq; exact absurd heq h
    simp only [Finset.sum_add_distrib] at hsub
    conv_rhs => rw [← Finset.mul_sum, hsub]
    simp_rw [← Finset.mul_sum] at *
    ring
  linarith

/-- For a finite group `W`, every real representation `σ` satisfies
$\chi_U(w^{-1}) = \chi_U(w)$ (via Maschke-averaged $W$-invariant inner product). -/
theorem char_inv_eq_self_of_finite {W : Type*} [Group W] [Finite W]
    (σ : Representation ℝ W U) (w : W) :
    σ.character w⁻¹ = σ.character w := by
  cases nonempty_fintype W
  let d := Module.finrank ℝ U
  let b : Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let G0 : Matrix (Fin d) (Fin d) ℝ :=
    ∑ g : W, (LinearMap.toMatrix b b (σ g)).transpose * LinearMap.toMatrix b b (σ g)
  have hpos : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (G0 *ᵥ v) := by
    intro v hv
    have hterm : ∀ g : W,
        dotProduct v (((LinearMap.toMatrix b b (σ g)).transpose *
          LinearMap.toMatrix b b (σ g)) *ᵥ v) =
          ∑ i : Fin d, ((LinearMap.toMatrix b b (σ g)) *ᵥ v) i ^ 2 := by
      intro g
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum : dotProduct v (G0 *ᵥ v) =
        ∑ g : W, ∑ i : Fin d, ((LinearMap.toMatrix b b (σ g)) *ᵥ v) i ^ 2 := by
      simp only [G0, Matrix.sum_mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ hterm g
    rw [hsum]
    refine Finset.sum_pos' (fun g _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      ⟨1, ⟨Finset.mem_univ 1, ?_⟩⟩
    have hv1 : (LinearMap.toMatrix b b (σ 1)) *ᵥ v = v := by simp
    rw [hv1]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, ⟨Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩⟩
  have hG0_inv : IsUnit G0.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hp := hpos v hv
    rw [hv0, dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (σ w)
  let Ainv : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (σ w⁻¹)
  have hAAinv : A * Ainv = 1 := by
    rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  have hG0_orth : A.transpose * G0 * A = G0 := by
    simp only [G0, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun g ↦ ?_
    have hgw : LinearMap.toMatrix b b (σ (g * w)) = LinearMap.toMatrix b b (σ g) * A := by
      rw [map_mul, LinearMap.toMatrix_mul]
    simp only [Equiv.coe_mulRight, hgw, Matrix.transpose_mul, Matrix.mul_assoc]
  have hG0_conj : G0 * Ainv = A.transpose * G0 := by
    calc
      G0 * Ainv = (A.transpose * G0 * A) * Ainv := by rw [hG0_orth]
      _ = A.transpose * G0 * (A * Ainv) := by simp [Matrix.mul_assoc]
      _ = A.transpose * G0 := by rw [hAAinv, Matrix.mul_one]
  have htrace : Ainv.trace = A.trace := by
    have h1 := congrArg Matrix.trace (congrArg (fun M ↦ G0⁻¹ * M) hG0_conj)
    have hG0_mul : G0⁻¹ * G0 = 1 := Matrix.nonsing_inv_mul G0 hG0_inv
    have hG0_mul' : G0 * G0⁻¹ = 1 := Matrix.mul_nonsing_inv G0 hG0_inv
    rw [← Matrix.mul_assoc, hG0_mul, Matrix.one_mul] at h1
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hG0_mul', Matrix.mul_one,
      Matrix.trace_transpose]
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℝ b,
    Representation.character, LinearMap.trace_eq_matrix_trace ℝ b]
  exact htrace

/-- Symmetric-square character formula for finite groups:
$\chi_{\mathrm{Sym}^2(U)}(w) = \frac{1}{2}\bigl(\chi_U(w)^2 + \chi_U(w^2)\bigr)$. -/
theorem char_symBilinRep {W : Type*} [Group W] [Finite W] (σ : Representation ℝ W U) (w : W) :
    (symBilinRep σ).character w = (1 / 2 : ℝ) * (σ.character w ^ 2 + σ.character (w ^ 2)) := by
  rw [char_symBilinRep_inv, char_inv_eq_self_of_finite σ w, inv_pow,
    char_inv_eq_self_of_finite σ (w ^ 2)]

/-- Character of `bilinFormRep σ` on `U →ₗ[ℝ] U →ₗ[ℝ] ℝ`:
$\chi_{\mathrm{Bilin}(U)}(w) = \chi_U(w)^2$. -/
private theorem char_bilinFormRep {W : Type*} [Group W] [Finite W]
    (σ : Representation ℝ W U) (w : W) :
    (bilinFormRep σ).character w = σ.character w ^ 2 := by
  classical
  let d := Module.finrank ℝ U
  let b : Basis (Fin d) ℝ U := Module.finBasis ℝ U
  let bilinForm : Fin d × Fin d → (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) :=
    fun p ↦ b.constr ℝ fun i ↦ b.constr ℝ fun j ↦ if i = p.1 ∧ j = p.2 then 1 else 0
  have hbasis : ∀ (p : Fin d × Fin d) (i j : Fin d),
      bilinForm p (b i) (b j) = if i = p.1 ∧ j = p.2 then 1 else 0 := fun p i j ↦ by
    dsimp only [bilinForm]
    rw [Basis.constr_basis, Basis.constr_basis]
  have hli : LinearIndependent ℝ bilinForm := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hval := congrArg (fun B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ ↦ B (b p.1) (b p.2)) hc
    simp only [Finset.sum_apply, LinearMap.coe_sum, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, hbasis, mul_ite, mul_one, mul_zero] at hval
    have hsimp : ∑ q : Fin d × Fin d, (if p.1 = q.1 ∧ p.2 = q.2 then c q else 0) = c p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hnot : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1.symm h2.symm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hsimp] at hval
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range bilinForm) := by
    intro B _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun p ↦ B (b p.1) (b p.2), ?_⟩
    ext u v
    rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hsimp : ∑ p : Fin d × Fin d,
        B (b p.1) (b p.2) * (if i = p.1 ∧ j = p.2 then 1 else 0) = B (b i) (b j) := by
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp
        have hnot : ¬(i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsimp
  let bBilin : Basis (Fin d × Fin d) ℝ (U →ₗ[ℝ] U →ₗ[ℝ] ℝ) := Basis.mk hli hsp
  have hbBilin : ∀ p, bBilin p = bilinForm p := fun p ↦ Basis.mk_apply hli hsp p
  generalize hMdef : (fun i j ↦ LinearMap.toMatrix b b (σ w⁻¹) i j) = M
  have hMentry : ∀ i : Fin d, σ w⁻¹ (b i) = ∑ k : Fin d, M k i • b k := fun i ↦ by
    rw [← b.sum_repr (σ w⁻¹ (b i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hMdef]
    simp [LinearMap.toMatrix_apply]
  have hdiag : ∀ p : Fin d × Fin d,
      bBilin.repr (bilinFormRep σ w (bBilin p)) p = M p.1 p.1 * M p.2 p.2 := by
    intro p
    have hexp := bBilin.sum_repr (bilinFormRep σ w (bBilin p))
    have hval := congrArg (fun B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ ↦ B (b p.1) (b p.2)) hexp
    simp only [Finset.sum_apply, LinearMap.coe_sum, LinearMap.smul_apply, smul_eq_mul,
      hbBilin, hbasis, mul_ite, mul_one, mul_zero] at hval
    have hsimp : ∑ q : Fin d × Fin d,
        (if p.1 = q.1 ∧ p.2 = q.2 then bBilin.repr (bilinFormRep σ w (bilinForm p)) q else 0) =
        bBilin.repr (bilinFormRep σ w (bilinForm p)) p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hnot : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1.symm h2.symm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsimp, bilinFormRep_apply, hMentry p.1, hMentry p.2] at hval
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hbasis, mul_ite, mul_one, mul_zero] at hval
    rw [Finset.sum_eq_single p.2] at hval
    · rw [Finset.sum_eq_single p.1] at hval
      · rw [hbBilin p]
        simpa [mul_comm] using hval
      · intro k _ hkp; simp [hkp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hlp
      simp [hlp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℝ bBilin, Matrix.trace]
  simp_rw [Matrix.diag, LinearMap.toMatrix_apply, hdiag]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, ← sq, ← char_inv_eq_self_of_finite σ w,
    Representation.character, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, ← hMdef]
  rfl

/-- Exterior-square character formula for finite groups:
$\chi_{\Lambda^2(U)}(w) = \frac{1}{2}\bigl(\chi_U(w)^2 - \chi_U(w^2)\bigr)$. -/
theorem char_altBilinRep {W : Type*} [Group W] [Finite W] (σ : Representation ℝ W U) (w : W) :
    (altBilinRep σ).character w = (1 / 2 : ℝ) * (σ.character w ^ 2 - σ.character (w ^ 2)) := by
  let b1 := Module.finBasis ℝ (symBilinSubmodule U)
  let b2 := Module.finBasis ℝ (altBilinSubmodule U)
  have hprod : ((symBilinRep σ).prod (altBilinRep σ)).character w =
      (symBilinRep σ).character w + (altBilinRep σ).character w := by
    rw [Representation.character, Representation.character, Representation.character,
      LinearMap.trace_eq_matrix_trace ℝ (b1.prod b2),
      LinearMap.trace_eq_matrix_trace ℝ b1,
      LinearMap.trace_eq_matrix_trace ℝ b2,
      Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.diag, LinearMap.toMatrix_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.diag, LinearMap.toMatrix_apply]
  have hbilin : ((symBilinRep σ).prod (altBilinRep σ)).character w =
      (bilinFormRep σ).character w :=
    congrFun (Representation.char_iso (symProdAltRepEquivBilin σ)) w
  rw [char_bilinFormRep] at hbilin
  have hsym := char_symBilinRep σ w
  linarith

/-- Character of $\mathrm{Herm}(V)$ when `V` has real form `U`:
$\chi_{\mathrm{Herm}(V)}(w) = \chi_U(w)^2 = \chi_{U \otimes_{\mathbb{R}} U}(w)$. -/
theorem char_hermitianRepresentation_of_isRealForm {W : Type*} [Group W] [Finite W]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {σ : Representation ℝ W U} (hReal : ρ.IsRealForm σ) (w : W) :
    (hermitianRepresentation ρ).character w = σ.character w ^ 2 := by
  rcases nonempty_equiv_bilin_of_isRealForm hReal with ⟨e⟩
  have h1 := congrFun (Representation.char_iso e) w
  rw [h1, char_bilinFormRep]

end CharacterFormulas

end RealImaginarySplit

/-! ### Standard Representation of $S_n$ and its Real Form -/

section StandardCarriers

/-- The $(n - 1)$-dimensional complex hyperplane
$V = \{(z_1, \ldots, z_n) \in \mathbb{C}^n \mid z_1 + \cdots + z_n = 0\}$. -/
def stdComplexSubmodule (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {z : Fin n → ℂ | ∑ i : Fin n, z i = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Finset.sum_add_distrib, ha, hb]
  smul_mem' c {z} hz := by
    rw [Set.mem_ofPred_eq] at hz ⊢
    simp [← Finset.mul_sum, hz]

/-- Membership in `stdComplexSubmodule n`. -/
@[simp]
theorem mem_stdComplexSubmodule_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ stdComplexSubmodule n ↔ ∑ i : Fin n, z i = 0 :=
  Iff.rfl

/-- The $(n - 1)$-dimensional real hyperplane
$V_{\mathbb{R}} = \{(x_1, \ldots, x_n) \in \mathbb{R}^n \mid x_1 + \cdots + x_n = 0\}$. -/
def stdRealSubmodule (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∑ i : Fin n, x i = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Finset.sum_add_distrib, ha, hb]
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp [← Finset.mul_sum, hx]

/-- Membership in `stdRealSubmodule n`. -/
@[simp]
theorem mem_stdRealSubmodule_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stdRealSubmodule n ↔ ∑ i : Fin n, x i = 0 :=
  Iff.rfl

/-- Coordinate permutation action of $S_n$ on `stdComplexSubmodule n` given by
$(g \cdot z)_i = z_{g^{-1}(i)}$. -/
def stdComplexRep (n : ℕ) : Representation ℂ (Equiv.Perm (Fin n)) (stdComplexSubmodule n) where
  toFun g :=
    { toFun := fun z ↦
        ⟨fun i ↦ z.1 (g⁻¹ i), by
          rw [mem_stdComplexSubmodule_iff]
          exact (Equiv.sum_comp g⁻¹ z.1).trans z.2⟩
      map_add' := fun z₁ z₂ ↦ by ext i; rfl
      map_smul' := fun μ z ↦ by ext i; rfl }
  map_one' := by ext z i; rfl
  map_mul' g₁ g₂ := by ext z i; simp [mul_inv_rev]

/-- Coordinate evaluation of `stdComplexRep n`. -/
@[simp]
theorem stdComplexRep_apply_coe {n : ℕ} (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) (i : Fin n) :
    (stdComplexRep n g z).1 i = z.1 (g⁻¹ i) := by
  simp [stdComplexRep]

/-- Coordinate permutation action of $S_n$ on `stdRealSubmodule n` given by
$(g \cdot x)_i = x_{g^{-1}(i)}$. -/
def stdRealRep (n : ℕ) : Representation ℝ (Equiv.Perm (Fin n)) (stdRealSubmodule n) where
  toFun g :=
    { toFun := fun x ↦
        ⟨fun i ↦ x.1 (g⁻¹ i), by
          rw [mem_stdRealSubmodule_iff]
          exact (Equiv.sum_comp g⁻¹ x.1).trans x.2⟩
      map_add' := fun x₁ x₂ ↦ by ext i; rfl
      map_smul' := fun r x ↦ by ext i; rfl }
  map_one' := by ext x i; rfl
  map_mul' g₁ g₂ := by ext x i; simp [mul_inv_rev]

/-- Coordinate evaluation of `stdRealRep n`. -/
@[simp]
theorem stdRealRep_apply_coe {n : ℕ} (g : Equiv.Perm (Fin n))
    (x : stdRealSubmodule n) (i : Fin n) :
    (stdRealRep n g x).1 i = x.1 (g⁻¹ i) := by
  simp [stdRealRep]

end StandardCarriers

end Papers.arxiv_1805_06890
