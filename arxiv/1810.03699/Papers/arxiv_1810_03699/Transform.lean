module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_1810_03699.FramedSeed

import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# $C$-Matrix Transformations and Formal Power Series Stabilization

This module formalizes the $C$-matrix monomial and polynomial transformation of Section 2.3 of
Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`), together with the formal power
series coefficientwise stabilization and infinite partition generating series infrastructure used
across Sections 3–5.

1. **$C$-matrix monomial, polynomial, and Laurent transformations**: linear exponent maps `U *ᵥ a`
   on `K →₀ ℕ` and `K →₀ ℤ`, nonnegative-cone bijections under mutually inverse integer matrices,
   and Laurent/polynomial $C$-matrix transformations with additivity, inverse-matrix coefficient
   extraction, and `zpow` evaluation in `Papers.arxiv_1810_03699.CoeffField`.
2. **Coefficientwise formal power series stabilization and infinite partition generating series**:
   convergence in `MvPowerSeries K R` under discrete product topology (eventual stabilization of
   each coefficient), Hausdorff uniqueness, algebraic/renaming/`eval₂Hom` closure, even-odd parity
   divergence, and topological infinite sums of monomials for finite-fiber partition families.

## Main declarations

- `Papers.arxiv_1810_03699.transformExp`, `Papers.arxiv_1810_03699.transformIntExp`,
  `Papers.arxiv_1810_03699.transformIntExpEquiv`,
  `Papers.arxiv_1810_03699.transformExpNonnegEquiv`
- `Papers.arxiv_1810_03699.polyToLaurent`, `Papers.arxiv_1810_03699.laurentMatrixTransform`,
  `Papers.arxiv_1810_03699.NonnegTransformedSupport`,
  `Papers.arxiv_1810_03699.polyMatrixTransform`,
  `Papers.arxiv_1810_03699.polyToLaurent_polyMatrixTransform`,
  `Papers.arxiv_1810_03699.polyMatrixTransform_add`,
  `Papers.arxiv_1810_03699.polyMatrixTransform_sum`,
  `Papers.arxiv_1810_03699.coeff_polyMatrixTransform`,
  `Papers.arxiv_1810_03699.algebraMap_polyMatrixTransform`
- `Papers.arxiv_1810_03699.TendstoCoeffwise`,
  `Papers.arxiv_1810_03699.tendstoCoeffwise_iff_eventually_eq`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.unique`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.add`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.smul`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.mul`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.map`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.rename`,
  `Papers.arxiv_1810_03699.TendstoCoeffwise.eval₂Hom`,
  `Papers.arxiv_1810_03699.not_tendstoCoeffwise_of_even_odd_ne`
- `Papers.arxiv_1810_03699.partitionGenSeries`,
  `Papers.arxiv_1810_03699.hasSum_monomial_of_finite_fibers`,
  `Papers.arxiv_1810_03699.hasSum_partitionGenSeries`,
  `Papers.arxiv_1810_03699.tsum_monomial_of_finite_fibers`,
  `Papers.arxiv_1810_03699.tsum_monomial_eq_partitionGenSeries`,
  `Papers.arxiv_1810_03699.rename_partitionGenSeries_of_equiv`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 2.3 (`lines 116–127`, $C$-matrix transformation and formal power series stabilization):
    `Papers.arxiv_1810_03699.transformExp`, `Papers.arxiv_1810_03699.transformIntExp`,
    `Papers.arxiv_1810_03699.laurentMatrixTransform`,
    `Papers.arxiv_1810_03699.NonnegTransformedSupport`,
    `Papers.arxiv_1810_03699.polyMatrixTransform`,
    `Papers.arxiv_1810_03699.coeff_polyMatrixTransform`,
    `Papers.arxiv_1810_03699.algebraMap_polyMatrixTransform`,
    `Papers.arxiv_1810_03699.TendstoCoeffwise`,
    `Papers.arxiv_1810_03699.tendstoCoeffwise_iff_eventually_eq`,
    `Papers.arxiv_1810_03699.not_tendstoCoeffwise_of_even_odd_ne`,
    `Papers.arxiv_1810_03699.partitionGenSeries`,
    `Papers.arxiv_1810_03699.hasSum_monomial_of_finite_fibers`,
    `Papers.arxiv_1810_03699.tsum_monomial_eq_partitionGenSeries`.
-/

public section

namespace Papers.arxiv_1810_03699

open Matrix TauCeti

/-! ### 1. $C$-Matrix Monomial Transformation on Polynomials and Laurent Algebras -/

private lemma mapRange_ofNat_toNat {K : Type*} {v : K →₀ ℤ} (hv : ∀ i : K, 0 ≤ v i) :
    (v.mapRange Int.toNat rfl).mapRange Int.ofNat rfl = v := by
  ext j
  rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, Int.ofNat_eq_natCast,
    Int.toNat_of_nonneg (hv j)]

section ExponentMaps

variable {K : Type*} [Fintype K]

/-- Exponent transformation `transformExp U a : K →₀ ℤ` sending `a : K →₀ ℕ` to
`i ↦ ∑ j, U i j * (a j : ℤ)` (`U *ᵥ a`). -/
noncomputable def transformExp (U : Matrix K K ℤ) (a : K →₀ ℕ) : K →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (U *ᵥ fun j ↦ (a j : ℤ))

theorem transformExp_def (U : Matrix K K ℤ) (a : K →₀ ℕ) :
    transformExp U a = Finsupp.equivFunOnFinite.symm (U *ᵥ fun j ↦ (a j : ℤ)) := by rfl

/-- Coordinate formula `(transformExp U a) i = ∑ j, U i j * (a j : ℤ)`. -/
@[grind =] theorem transformExp_apply (U : Matrix K K ℤ) (a : K →₀ ℕ) (i : K) :
    transformExp U a i = ∑ j : K, U i j * (a j : ℤ) := by rfl

@[simp, grind =] theorem transformExp_zero (U : Matrix K K ℤ) : transformExp U 0 = 0 := by
  ext i; simp [transformExp_apply]

@[simp, grind =] theorem transformExp_add (U : Matrix K K ℤ) (a b : K →₀ ℕ) :
    transformExp U (a + b) = transformExp U a + transformExp U b := by
  ext i; simp [transformExp_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem transformExp_single (U : Matrix K K ℤ) (j : K) (n : ℕ) (i : K) :
    transformExp U (Finsupp.single j n) i = U i j * (n : ℤ) := by
  classical
  rw [transformExp_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; rw [Finsupp.single_eq_of_ne hbj]; simp
  · simp

/-- Full `ℤ`-linear exponent lattice transformation `v ↦ U *ᵥ v` on `K →₀ ℤ`. -/
noncomputable def transformIntExp (U : Matrix K K ℤ) : (K →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ) where
  toFun v := Finsupp.equivFunOnFinite.symm (U *ᵥ fun j ↦ v j)
  map_add' v w := by ext i; exact congr_fun (Matrix.mulVec_add U v w) i
  map_smul' c v := by ext i; exact congr_fun (Matrix.mulVec_smul U c v) i

theorem transformIntExp_def (U : Matrix K K ℤ) (v : K →₀ ℤ) :
    transformIntExp U v = Finsupp.equivFunOnFinite.symm (U *ᵥ fun j ↦ v j) := by rfl

@[simp, grind =] theorem transformIntExp_apply (U : Matrix K K ℤ) (v : K →₀ ℤ) (i : K) :
    transformIntExp U v i = ∑ j : K, U i j * v j := by rfl

/-- `transformExp U a` agrees with `transformIntExp U (a.mapRange Int.ofNat rfl)`. -/
theorem transformExp_eq_transformIntExp (U : Matrix K K ℤ) (a : K →₀ ℕ) :
    transformExp U a = transformIntExp U (a.mapRange Int.ofNat rfl) := by
  ext i; simp [transformExp_apply]

@[simp, grind =] theorem transformIntExp_transformIntExp (V U : Matrix K K ℤ) (v : K →₀ ℤ) :
    transformIntExp V (transformIntExp U v) = transformIntExp (V * U) v := by
  ext i
  change (V *ᵥ (U *ᵥ fun j ↦ v j)) i = ((V * U) *ᵥ fun j ↦ v j) i
  rw [Matrix.mulVec_mulVec]

@[simp, grind =] theorem transformIntExp_one [DecidableEq K] (v : K →₀ ℤ) :
    transformIntExp 1 v = v := by
  ext i; change ((1 : Matrix K K ℤ) *ᵥ fun j ↦ v j) i = v i; rw [Matrix.one_mulVec]

/-- Bundled `ℤ`-linear equivalence on `K →₀ ℤ` when `U * V = 1` and `V * U = 1`. -/
noncomputable def transformIntExpEquiv [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) : (K →₀ ℤ) ≃ₗ[ℤ] (K →₀ ℤ) :=
  LinearEquiv.ofLinearMap (transformIntExp U) (transformIntExp V)
    (LinearMap.ext fun v ↦ by simp [hUV]) (LinearMap.ext fun v ↦ by simp [hVU])

@[simp, grind =] theorem transformIntExpEquiv_apply [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (v : K →₀ ℤ) :
    transformIntExpEquiv hUV hVU v = transformIntExp U v := by rfl

@[simp, grind =] theorem transformIntExpEquiv_symm_apply [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (v : K →₀ ℤ) :
    (transformIntExpEquiv hUV hVU).symm v = transformIntExp V v := by rfl

/-- Left-inverse property of `transformIntExp V` on `transformExp U` when `V * U = 1`. -/
theorem transformIntExp_transformExp [DecidableEq K] {U V : Matrix K K ℤ} (hVU : V * U = 1)
    (a : K →₀ ℕ) :
    transformIntExp V (transformExp U a) = a.mapRange Int.ofNat rfl := by
  rw [transformExp_eq_transformIntExp, transformIntExp_transformIntExp, hVU, transformIntExp_one]

/-- When `V * U = 1`, `transformExp U : (K →₀ ℕ) → (K →₀ ℤ)` is injective. -/
theorem transformExp_injective [DecidableEq K] {U V : Matrix K K ℤ} (hVU : V * U = 1) :
    Function.Injective (transformExp U) := by
  intro a b hab
  have h := congr_arg (transformIntExp V) hab
  rw [transformIntExp_transformExp hVU, transformIntExp_transformExp hVU] at h
  ext i; exact Int.ofNat.inj (DFunLike.congr_fun h i)

/-- Bijection between the nonnegative-image cones of `transformExp U` and `transformExp V` when
`U * V = 1` and `V * U = 1`. -/
noncomputable def transformExpNonnegEquiv [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) :
    { a : K →₀ ℕ // ∀ i : K, 0 ≤ transformExp U a i } ≃
      { d : K →₀ ℕ // ∀ i : K, 0 ≤ transformExp V d i } where
  toFun a := ⟨(transformExp U a.1).mapRange Int.toNat rfl, fun i ↦ by
    rw [transformExp_eq_transformIntExp, mapRange_ofNat_toNat a.2, transformIntExp_transformExp hVU,
      Finsupp.mapRange_apply]
    exact Int.natCast_nonneg (a.1 i)⟩
  invFun d := ⟨(transformExp V d.1).mapRange Int.toNat rfl, fun i ↦ by
    rw [transformExp_eq_transformIntExp, mapRange_ofNat_toNat d.2, transformIntExp_transformExp hUV,
      Finsupp.mapRange_apply]
    exact Int.natCast_nonneg (d.1 i)⟩
  left_inv a := by
    ext i
    rw [Finsupp.mapRange_apply, transformExp_eq_transformIntExp, mapRange_ofNat_toNat a.2,
      transformIntExp_transformExp hVU, Finsupp.mapRange_apply, Int.ofNat_eq_natCast,
      Int.toNat_natCast]
  right_inv d := by
    ext i
    rw [Finsupp.mapRange_apply, transformExp_eq_transformIntExp, mapRange_ofNat_toNat d.2,
      transformIntExp_transformExp hUV, Finsupp.mapRange_apply, Int.ofNat_eq_natCast,
      Int.toNat_natCast]

@[simp, grind =] theorem transformExpNonnegEquiv_apply [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1)
    (a : { a : K →₀ ℕ // ∀ i : K, 0 ≤ transformExp U a i }) :
    (transformExpNonnegEquiv hUV hVU a).1 = (transformExp U a.1).mapRange Int.toNat rfl := by rfl

@[simp, grind =] theorem transformExpNonnegEquiv_symm_apply [DecidableEq K] {U V : Matrix K K ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1)
    (d : { d : K →₀ ℕ // ∀ i : K, 0 ≤ transformExp V d i }) :
    ((transformExpNonnegEquiv hUV hVU).symm d).1 =
      (transformExp V d.1).mapRange Int.toNat rfl := by rfl

end ExponentMaps

section PolyToLaurent

variable {K R : Type*} [CommSemiring R]

/-- Canonical `R`-linear inclusion `MvPolynomial K R →ₗ[R] AddMonoidAlgebra R (K →₀ ℤ)` embedding
nonnegative exponent vectors via `Int.ofNat`. -/
noncomputable def polyToLaurent : MvPolynomial K R →ₗ[R] AddMonoidAlgebra R (K →₀ ℤ) where
  toFun := AddMonoidAlgebra.mapDomain (Finsupp.mapRange (Int.ofNat : ℕ → ℤ) rfl)
  map_add' := AddMonoidAlgebra.mapDomain_add _
  map_smul' _ _ := by simp

theorem polyToLaurent_def (p : MvPolynomial K R) :
    polyToLaurent p =
      AddMonoidAlgebra.mapDomain (Finsupp.mapRange (Int.ofNat : ℕ → ℤ) rfl) p := by rfl

@[simp, grind =] theorem polyToLaurent_monomial (a : K →₀ ℕ) (c : R) :
    polyToLaurent (MvPolynomial.monomial a c) =
      AddMonoidAlgebra.single (a.mapRange Int.ofNat rfl) c :=
  AddMonoidAlgebra.mapDomain_single

/-- `polyToLaurent` is injective. -/
theorem polyToLaurent_injective : Function.Injective (polyToLaurent (K := K) (R := R)) :=
  AddMonoidAlgebra.mapDomain_injective
    (Finsupp.mapRange_injective Int.ofNat rfl fun _ _ h ↦ Int.ofNat.inj h)

end PolyToLaurent

section LaurentAndPolyTransform

variable {K R : Type*} [Fintype K] [CommSemiring R]

/-- `R`-linear Laurent polynomial matrix transformation
`MvPolynomial K R →ₗ[R] AddMonoidAlgebra R (K →₀ ℤ)` sending `monomial a c` to
`AddMonoidAlgebra.single (transformExp U a) c`. -/
noncomputable def laurentMatrixTransform (U : Matrix K K ℤ) :
    MvPolynomial K R →ₗ[R] AddMonoidAlgebra R (K →₀ ℤ) where
  toFun := AddMonoidAlgebra.mapDomain (transformExp U)
  map_add' := AddMonoidAlgebra.mapDomain_add _
  map_smul' _ _ := by simp

theorem laurentMatrixTransform_def (U : Matrix K K ℤ) (p : MvPolynomial K R) :
    laurentMatrixTransform U p = AddMonoidAlgebra.mapDomain (transformExp U) p := by rfl

@[simp, grind =] theorem laurentMatrixTransform_monomial (U : Matrix K K ℤ) (a : K →₀ ℕ) (c : R) :
    laurentMatrixTransform U (MvPolynomial.monomial a c) =
      AddMonoidAlgebra.single (transformExp U a) c :=
  AddMonoidAlgebra.mapDomain_single

@[simp, grind =] theorem laurentMatrixTransform_C (U : Matrix K K ℤ) (r : R) :
    laurentMatrixTransform U (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
  rw [MvPolynomial.C_apply, laurentMatrixTransform_monomial, transformExp_zero]

@[simp, grind =] theorem laurentMatrixTransform_one (U : Matrix K K ℤ) :
    laurentMatrixTransform U (1 : MvPolynomial K R) = 1 := by
  rw [MvPolynomial.one_def, laurentMatrixTransform_monomial, transformExp_zero]; rfl

/-- `laurentMatrixTransform U` preserves multiplication. -/
theorem laurentMatrixTransform_mul (U : Matrix K K ℤ) (p q : MvPolynomial K R) :
    laurentMatrixTransform U (p * q) =
      laurentMatrixTransform U p * laurentMatrixTransform U q := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b d =>
      rw [MvPolynomial.monomial_mul_monomial, laurentMatrixTransform_monomial,
        laurentMatrixTransform_monomial, laurentMatrixTransform_monomial, transformExp_add,
        AddMonoidAlgebra.single_mul_single]
    | add q₁ q₂ hq₁ hq₂ => simp [mul_add, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ => simp [add_mul, hp₁, hp₂]

/-- Predicate stating that every monomial in `p.support` transforms under `U` to a coordinatewise
nonnegative exponent vector. -/
def NonnegTransformedSupport (U : Matrix K K ℤ) (p : MvPolynomial K R) : Prop :=
  ∀ a ∈ p.support, ∀ i : K, 0 ≤ transformExp U a i

theorem nonnegTransformedSupport_def (U : Matrix K K ℤ) (p : MvPolynomial K R) :
    NonnegTransformedSupport U p = (∀ a ∈ p.support, ∀ i : K, 0 ≤ transformExp U a i) := by rfl

/-- Unfolded characterization of `NonnegTransformedSupport U p` over all `a ∈ p.support` and
`i : K`. -/
@[grind =] theorem nonnegTransformedSupport_iff {U : Matrix K K ℤ} {p : MvPolynomial K R} :
    NonnegTransformedSupport U p ↔ ∀ a ∈ p.support, ∀ i : K, 0 ≤ transformExp U a i := Iff.rfl

@[simp] theorem nonnegTransformedSupport_zero (U : Matrix K K ℤ) :
    NonnegTransformedSupport U (0 : MvPolynomial K R) := by simp [nonnegTransformedSupport_iff]

@[simp] theorem nonnegTransformedSupport_C (U : Matrix K K ℤ) (r : R) :
    NonnegTransformedSupport U (MvPolynomial.C r) := by
  intro a ha i
  rw [MvPolynomial.C_apply] at ha
  have ha0 : a = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
  subst ha0; simp

@[simp] theorem nonnegTransformedSupport_one (U : Matrix K K ℤ) :
    NonnegTransformedSupport U (1 : MvPolynomial K R) := by
  rw [← MvPolynomial.C_1]; exact nonnegTransformedSupport_C U 1

/-- `NonnegTransformedSupport U` is closed under addition. -/
theorem NonnegTransformedSupport.add {U : Matrix K K ℤ} {p q : MvPolynomial K R}
    (hp : NonnegTransformedSupport U p) (hq : NonnegTransformedSupport U q) :
    NonnegTransformedSupport U (p + q) := by
  classical
  intro a ha i
  rcases Finset.mem_union.mp (MvPolynomial.support_add ha) with hap | haq
  · exact hp a hap i
  · exact hq a haq i

/-- `NonnegTransformedSupport U` is closed under finite sums. -/
theorem nonnegTransformedSupport_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial K R}
    {U : Matrix K K ℤ} (hf : ∀ x ∈ s, NonnegTransformedSupport U (f x)) :
    NonnegTransformedSupport U (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- Polynomial $C$-matrix transformation `polyMatrixTransform U p : MvPolynomial K R`. -/
noncomputable def polyMatrixTransform (U : Matrix K K ℤ) (p : MvPolynomial K R) :
    MvPolynomial K R :=
  ∑ a ∈ p.support, MvPolynomial.monomial ((transformExp U a).mapRange Int.toNat rfl) (p.coeff a)

theorem polyMatrixTransform_def (U : Matrix K K ℤ) (p : MvPolynomial K R) :
    polyMatrixTransform U p =
      ∑ a ∈ p.support,
        MvPolynomial.monomial ((transformExp U a).mapRange Int.toNat rfl) (p.coeff a) := by rfl

@[simp, grind =] theorem polyMatrixTransform_zero (U : Matrix K K ℤ) :
    polyMatrixTransform U (0 : MvPolynomial K R) = 0 := by simp [polyMatrixTransform_def]

/-- `polyMatrixTransform U` shifts the exponent of any single monomial. -/
@[simp, grind =] theorem polyMatrixTransform_monomial (U : Matrix K K ℤ) (a : K →₀ ℕ) (c : R) :
    polyMatrixTransform U (MvPolynomial.monomial a c) =
      MvPolynomial.monomial ((transformExp U a).mapRange Int.toNat rfl) c := by
  classical
  rw [polyMatrixTransform_def, MvPolynomial.support_monomial]
  split_ifs with hc <;> simp [hc, MvPolynomial.coeff_monomial]

@[simp, grind =] theorem polyMatrixTransform_C (U : Matrix K K ℤ) (r : R) :
    polyMatrixTransform U (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [MvPolynomial.C_apply, polyMatrixTransform_monomial, transformExp_zero, Finsupp.mapRange_zero]

@[simp, grind =] theorem polyMatrixTransform_one (U : Matrix K K ℤ) :
    polyMatrixTransform U (1 : MvPolynomial K R) = 1 := by
  rw [← MvPolynomial.C_1, polyMatrixTransform_C]

/-- Embedding `polyMatrixTransform U p` into `AddMonoidAlgebra R (K →₀ ℤ)` via `polyToLaurent`
recovers `laurentMatrixTransform U p` whenever `NonnegTransformedSupport U p`. -/
theorem polyToLaurent_polyMatrixTransform {U : Matrix K K ℤ} {p : MvPolynomial K R}
    (hp : NonnegTransformedSupport U p) :
    polyToLaurent (polyMatrixTransform U p) = laurentMatrixTransform U p := by
  conv_rhs => rw [p.as_sum]
  rw [polyMatrixTransform_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [polyToLaurent_monomial, laurentMatrixTransform_monomial, mapRange_ofNat_toNat (hp a ha)]

/-- Additivity of `polyMatrixTransform U` under `NonnegTransformedSupport U`. -/
theorem polyMatrixTransform_add {U : Matrix K K ℤ} {p q : MvPolynomial K R}
    (hp : NonnegTransformedSupport U p) (hq : NonnegTransformedSupport U q) :
    polyMatrixTransform U (p + q) = polyMatrixTransform U p + polyMatrixTransform U q := by
  apply polyToLaurent_injective
  rw [polyToLaurent_polyMatrixTransform (hp.add hq), map_add, map_add,
    polyToLaurent_polyMatrixTransform hp, polyToLaurent_polyMatrixTransform hq]

/-- Finite-sum linearity of `polyMatrixTransform U` under `NonnegTransformedSupport U`. -/
theorem polyMatrixTransform_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial K R}
    {U : Matrix K K ℤ} (hf : ∀ x ∈ s, NonnegTransformedSupport U (f x)) :
    polyMatrixTransform U (∑ x ∈ s, f x) = ∑ x ∈ s, polyMatrixTransform U (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs,
      polyMatrixTransform_add (hf x (Finset.mem_insert_self x s))
        (nonnegTransformedSupport_sum s fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

/-- Exact coefficient extraction formula for `polyMatrixTransform U p` when `V * U = 1` and
`NonnegTransformedSupport U p`. -/
theorem coeff_polyMatrixTransform [DecidableEq K] {U V : Matrix K K ℤ} {p : MvPolynomial K R}
    (hVU : V * U = 1) (hp : NonnegTransformedSupport U p) (d : K →₀ ℕ) :
    (polyMatrixTransform U p).coeff d =
      if ∀ i : K, 0 ≤ (V *ᵥ fun j ↦ (d j : ℤ)) i then
        p.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ((V *ᵥ fun j ↦ (d j : ℤ)) i).toNat)
      else 0 := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  rw [polyMatrixTransform_def, MvPolynomial.coeff_sum]
  have hkey : ∀ a ∈ p.support, (transformExp U a).mapRange Int.toNat rfl = d →
      (∀ i : K, 0 ≤ (V *ᵥ fun j ↦ (d j : ℤ)) i) ∧
        a = Finsupp.equivFunOnFinite.symm fun i ↦ ((V *ᵥ fun j ↦ (d j : ℤ)) i).toNat := by
    intro a ha had
    have hd_eq : (fun j ↦ (d j : ℤ)) = U *ᵥ fun j ↦ (a j : ℤ) := by
      ext j
      rw [← had, Finsupp.mapRange_apply, Int.toNat_of_nonneg (hp a ha j)]
      rfl
    have hva : V *ᵥ (fun j ↦ (d j : ℤ)) = fun i ↦ (a i : ℤ) := by
      rw [hd_eq, Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
    refine ⟨fun i ↦ by rw [hva]; exact Int.natCast_nonneg (a i), ?_⟩
    ext i; simp [hva]
  split_ifs with hnonneg
  · let a₀ : K →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i ↦ ((V *ᵥ fun j ↦ (d j : ℤ)) i).toNat
    by_cases ha₀ : a₀ ∈ p.support
    · rw [Finset.sum_eq_single a₀]
      · have hba₀ : (transformExp U a₀).mapRange Int.toNat rfl = d := by
          have ha₀_cast : (fun j ↦ (a₀ j : ℤ)) = V *ᵥ fun j ↦ (d j : ℤ) := by
            ext j
            change (((V *ᵥ fun k ↦ (d k : ℤ)) j).toNat : ℤ) = _
            exact Int.toNat_of_nonneg (hnonneg j)
          ext i
          rw [Finsupp.mapRange_apply]
          change ((U *ᵥ fun j ↦ (a₀ j : ℤ)) i).toNat = d i
          rw [ha₀_cast, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec, Int.toNat_natCast]
        rw [MvPolynomial.coeff_monomial, ite_eq_left hba₀]
      · intro a ha hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        exact fun hbd ↦ hne (hkey a ha hbd).2
      · intro hnot; exact absurd ha₀ hnot
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp ha₀).symm
      · intro a ha
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro hbd
        obtain rfl := (hkey a ha hbd).2
        exact ha₀ ha
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun hbd ↦ hnonneg (hkey a ha hbd).1

end LaurentAndPolyTransform

/-- Evaluation of `polyMatrixTransform U p` inside `CoeffField K R` as a sum of `zpow` products
of the frozen variables `frozenY i` whenever `NonnegTransformedSupport U p`. -/
theorem algebraMap_polyMatrixTransform {K R : Type*} [Fintype K] [CommRing R] [IsDomain R]
    {U : Matrix K K ℤ} {p : MvPolynomial K R} (hp : NonnegTransformedSupport U p) :
    algebraMap (MvPolynomial K R) (CoeffField K R) (polyMatrixTransform U p) =
      ∑ a ∈ p.support,
        algebraMap R (CoeffField K R) (p.coeff a) *
          ∏ i : K, (frozenY i) ^ (transformExp U a i) := by
  rw [polyMatrixTransform_def, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← polyToCoeffField_def, polyToCoeffField_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ pow_zero _), map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, polyToCoeffField_X, Finsupp.mapRange_apply, ← zpow_natCast,
    Int.toNat_of_nonneg (hp a ha i)]

/-! ### 2. Formal Power Series Stabilization and Infinite Partition Generating Series -/

section PowerSeriesStabilization

/-- Coefficientwise convergence of `f : ℕ → MvPowerSeries K R` to `g : MvPowerSeries K R` along
`Filter.atTop` under `@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥`. -/
def TendstoCoeffwise {K R : Type*} (f : ℕ → MvPowerSeries K R)
    (g : MvPowerSeries K R) : Prop :=
  Filter.Tendsto f Filter.atTop
    (@nhds (MvPowerSeries K R) (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥) g)

theorem tendstoCoeffwise_def {K R : Type*} (f : ℕ → MvPowerSeries K R)
    (g : MvPowerSeries K R) :
    TendstoCoeffwise f g =
      Filter.Tendsto f Filter.atTop
        (@nhds (MvPowerSeries K R)
          (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥) g) := by rfl

/-- Eventual coefficient-stabilization characterization of `TendstoCoeffwise`. -/
theorem tendstoCoeffwise_iff_eventually_eq {K R : Type*} [Semiring R]
    {f : ℕ → MvPowerSeries K R} {g : MvPowerSeries K R} :
    TendstoCoeffwise f g ↔
      ∀ d : K →₀ ℕ, ∃ N : ℕ, ∀ k ≥ N, MvPowerSeries.coeff d (f k) = MvPowerSeries.coeff d g := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (MvPowerSeries K R) :=
    MvPowerSeries.WithPiTopology.instTopologicalSpace R
  change Filter.Tendsto f Filter.atTop (nhds g) ↔ _
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine forall_congr' fun d ↦ ?_
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]

@[simp] theorem tendstoCoeffwise_const {K R : Type*} (g : MvPowerSeries K R) :
    TendstoCoeffwise (fun _ ↦ g) g := by
  let _ : TopologicalSpace (MvPowerSeries K R) :=
    @MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥
  exact tendsto_const_nhds

/-- Hausdorff uniqueness of `TendstoCoeffwise` limits. -/
theorem TendstoCoeffwise.unique {K R : Type*} {f : ℕ → MvPowerSeries K R}
    {g₁ g₂ : MvPowerSeries K R} (h₁ : TendstoCoeffwise f g₁) (h₂ : TendstoCoeffwise f g₂) :
    g₁ = g₂ := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (MvPowerSeries K R) :=
    MvPowerSeries.WithPiTopology.instTopologicalSpace R
  have : T2Space (MvPowerSeries K R) := MvPowerSeries.WithPiTopology.instT2Space
  exact tendsto_nhds_unique h₁ h₂

/-- If at some degree `d` the even-indexed series eventually have coefficient `c₀` and the
odd-indexed series eventually have coefficient `c₁` with `c₀ ≠ c₁`, then `f` cannot converge
coefficientwise to any formal power series `g`. -/
theorem not_tendstoCoeffwise_of_even_odd_ne {K R : Type*} [Semiring R]
    {f : ℕ → MvPowerSeries K R} {d : K →₀ ℕ} {c₀ c₁ : R} {M : ℕ}
    (heven : ∀ m ≥ M, MvPowerSeries.coeff d (f (2 * m)) = c₀)
    (hodd : ∀ m ≥ M, MvPowerSeries.coeff d (f (2 * m + 1)) = c₁)
    (hne : c₀ ≠ c₁) (g : MvPowerSeries K R) :
    ¬ TendstoCoeffwise f g := by
  intro hg
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp hg d
  let m := max M N
  have hmM : M ≤ m := le_max_left M N
  have hmN : N ≤ 2 * m := le_trans (le_max_right M N) (Nat.le_mul_of_pos_left m two_pos)
  have h0 : c₀ = MvPowerSeries.coeff d g := (heven m hmM).symm.trans (hN (2 * m) hmN)
  have h1 : c₁ = MvPowerSeries.coeff d g :=
    (hodd m hmM).symm.trans (hN (2 * m + 1) (Nat.le_succ_of_le hmN))
  exact hne (h0.trans h1.symm)

/-- `TendstoCoeffwise` is closed under addition. -/
theorem TendstoCoeffwise.add {K R : Type*} [Semiring R] {f₁ f₂ : ℕ → MvPowerSeries K R}
    {g₁ g₂ : MvPowerSeries K R} (h₁ : TendstoCoeffwise f₁ g₁) (h₂ : TendstoCoeffwise f₂ g₂) :
    TendstoCoeffwise (fun k ↦ f₁ k + f₂ k) (g₁ + g₂) := by
  rw [tendstoCoeffwise_iff_eventually_eq] at h₁ h₂ ⊢
  intro d
  obtain ⟨N₁, hN₁⟩ := h₁ d
  obtain ⟨N₂, hN₂⟩ := h₂ d
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [map_add, map_add, hN₁ k (le_of_max_le_left hk), hN₂ k (le_of_max_le_right hk)]

/-- `TendstoCoeffwise` is closed under scalar multiplication. -/
theorem TendstoCoeffwise.smul {K R : Type*} [Semiring R] (c : R) {f : ℕ → MvPowerSeries K R}
    {g : MvPowerSeries K R} (hf : TendstoCoeffwise f g) :
    TendstoCoeffwise (fun k ↦ c • f k) (c • g) := by
  rw [tendstoCoeffwise_iff_eventually_eq] at hf ⊢
  intro d
  obtain ⟨N, hN⟩ := hf d
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, hN k hk]

/-- `TendstoCoeffwise` is closed under Cauchy multiplication of formal power series. -/
theorem TendstoCoeffwise.mul {K R : Type*} [Semiring R] {f₁ f₂ : ℕ → MvPowerSeries K R}
    {g₁ g₂ : MvPowerSeries K R} (h₁ : TendstoCoeffwise f₁ g₁) (h₂ : TendstoCoeffwise f₂ g₂) :
    TendstoCoeffwise (fun k ↦ f₁ k * f₂ k) (g₁ * g₂) := by
  classical
  rw [tendstoCoeffwise_iff_eventually_eq] at h₁ h₂ ⊢
  intro d
  choose N₁ hN₁ using h₁
  choose N₂ hN₂ using h₂
  refine ⟨(Finset.antidiagonal d).sup (fun p ↦ max (N₁ p.1) (N₂ p.2)), fun k hk ↦ ?_⟩
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hkp : max (N₁ p.1) (N₂ p.2) ≤ k :=
    le_trans (Finset.le_sup (f := fun q : (K →₀ ℕ) × (K →₀ ℕ) ↦ max (N₁ q.1) (N₂ q.2)) hp) hk
  rw [hN₁ p.1 k (le_of_max_le_left hkp), hN₂ p.2 k (le_of_max_le_right hkp)]

/-- `TendstoCoeffwise` is preserved by `MvPowerSeries.map` along any ring homomorphism. -/
theorem TendstoCoeffwise.map {K R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {f : ℕ → MvPowerSeries K R} {g : MvPowerSeries K R} (hf : TendstoCoeffwise f g) :
    TendstoCoeffwise (fun k ↦ MvPowerSeries.map φ (f k)) (MvPowerSeries.map φ g) := by
  rw [tendstoCoeffwise_iff_eventually_eq] at hf ⊢
  intro d
  obtain ⟨N, hN⟩ := hf d
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, hN k hk]

/-- `TendstoCoeffwise` is preserved by variable renaming `MvPowerSeries.rename σ` whenever `σ` has
finite fibers (`[Filter.TendstoCofinite σ]`). -/
theorem TendstoCoeffwise.rename {K K' R : Type*} [CommSemiring R] (σ : K → K')
    [Filter.TendstoCofinite σ] {f : ℕ → MvPowerSeries K R} {g : MvPowerSeries K R}
    (hf : TendstoCoeffwise f g) :
    TendstoCoeffwise (fun k ↦ MvPowerSeries.rename σ (f k)) (MvPowerSeries.rename σ g) := by
  rw [tendstoCoeffwise_iff_eventually_eq] at hf ⊢
  intro x
  choose N hN using hf
  let S := (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain σ) x).toFinset
  refine ⟨S.sup N, fun k hk ↦ ?_⟩
  rw [MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
  exact Finset.sum_congr rfl fun d hd ↦ hN d k (le_trans (Finset.le_sup hd) hk)

/-- `TendstoCoeffwise` implies convergence of `MvPowerSeries.eval₂Hom` into any complete separated
linearly topologized target ring `S` over discrete `R`. -/
theorem TendstoCoeffwise.eval₂Hom {K R S : Type*} [CommRing R] [UniformSpace R]
    [DiscreteUniformity R] [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] {φ : R →+* S} (hφ : Continuous φ)
    {a : K → S} (ha : MvPowerSeries.HasEval a) {f : ℕ → MvPowerSeries K R}
    {g : MvPowerSeries K R} (hf : TendstoCoeffwise f g) :
    Filter.Tendsto (fun k ↦ MvPowerSeries.eval₂Hom hφ ha (f k)) Filter.atTop
      (nhds (MvPowerSeries.eval₂Hom hφ ha g)) := by
  let _ : UniformSpace (MvPowerSeries K R) := MvPowerSeries.WithPiTopology.instUniformSpace
  have ht : @UniformSpace.toTopologicalSpace (MvPowerSeries K R)
      MvPowerSeries.WithPiTopology.instUniformSpace =
    @MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥ := by
    change @MvPowerSeries.WithPiTopology.instTopologicalSpace K R UniformSpace.toTopologicalSpace =
      @MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥
    rw [DiscreteTopology.eq_bot (α := R)]
  have hf' : Filter.Tendsto f Filter.atTop (nhds g) := by
    rw [tendstoCoeffwise_def, ← ht] at hf
    exact hf
  have hcont : Continuous (MvPowerSeries.eval₂Hom hφ ha) := by
    rw [MvPowerSeries.coe_eval₂Hom]
    exact MvPowerSeries.continuous_eval₂ hφ ha
  exact (hcont.tendsto g).comp hf'

/-- Formal power series generating function of a family `deg : α → (K →₀ ℕ)` with finite fibers,
having coefficient `((hfin d).toFinset.card : R)` at `d`. -/
noncomputable def partitionGenSeries (R : Type*) [Semiring R] {α K : Type*}
    (deg : α → (K →₀ ℕ)) (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) : MvPowerSeries K R :=
  fun d ↦ ((hfin d).toFinset.card : R)

theorem partitionGenSeries_def (R : Type*) [Semiring R] {α K : Type*}
    (deg : α → (K →₀ ℕ)) (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) :
    partitionGenSeries R deg hfin = fun d ↦ ((hfin d).toFinset.card : R) := by rfl

@[simp, grind =] theorem coeff_partitionGenSeries (R : Type*) [Semiring R] {α K : Type*}
    (deg : α → (K →₀ ℕ)) (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) (d : K →₀ ℕ) :
    MvPowerSeries.coeff d (partitionGenSeries R deg hfin) = ((hfin d).toFinset.card : R) := by rfl

/-- Topological infinite-sum representation: if `deg : α → (K →₀ ℕ)` has finite fibers `hfin` and
`g : MvPowerSeries K R` has coefficients `((hfin d).toFinset.card : R)`, then
`fun x ↦ MvPowerSeries.monomial (deg x) 1` has sum `g` in `MvPowerSeries.WithPiTopology`. -/
theorem hasSum_monomial_of_finite_fibers {α K R : Type*} [Semiring R]
    {deg : α → (K →₀ ℕ)} (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) {g : MvPowerSeries K R}
    (hg : ∀ d : K →₀ ℕ, MvPowerSeries.coeff d g = ((hfin d).toFinset.card : R)) :
    @HasSum (MvPowerSeries K R) α _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥)
      (fun x ↦ MvPowerSeries.monomial (deg x) (1 : R)) g (SummationFilter.unconditional α) := by
  let _ : TopologicalSpace R := ⊥
  let _ : TopologicalSpace (MvPowerSeries K R) :=
    MvPowerSeries.WithPiTopology.instTopologicalSpace R
  change HasSum (fun x ↦ MvPowerSeries.monomial (deg x) (1 : R)) g
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  classical
  have hzero : ∀ x ∉ (hfin d).toFinset,
      MvPowerSeries.coeff d (MvPowerSeries.monomial (deg x) (1 : R)) = 0 := by
    intro x hx
    have hne : deg x ≠ d := by simpa using hx
    exact MvPowerSeries.coeff_monomial_ne hne.symm 1
  have hsum : ∑ x ∈ (hfin d).toFinset,
      MvPowerSeries.coeff d (MvPowerSeries.monomial (deg x) (1 : R)) = MvPowerSeries.coeff d g := by
    have h1 : ∀ x ∈ (hfin d).toFinset,
        MvPowerSeries.coeff d (MvPowerSeries.monomial (deg x) (1 : R)) = 1 := by
      intro x hx
      have heq : deg x = d := by simpa using hx
      rw [heq, MvPowerSeries.coeff_monomial_same]
    rw [hg d, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `HasSum` specialization directly to `partitionGenSeries R deg hfin`. -/
theorem hasSum_partitionGenSeries (R : Type*) [Semiring R] {α K : Type*}
    (deg : α → (K →₀ ℕ)) (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) :
    @HasSum (MvPowerSeries K R) α _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥)
      (fun x ↦ MvPowerSeries.monomial (deg x) (1 : R)) (partitionGenSeries R deg hfin)
      (SummationFilter.unconditional α) :=
  hasSum_monomial_of_finite_fibers hfin (fun _ ↦ rfl)

/-- Topological `tsum` identity `@tsum ... (fun x ↦ monomial (deg x) 1) = g` for any series `g`
matching the fiber cardinalities of `deg`. -/
theorem tsum_monomial_of_finite_fibers {α K R : Type*} [Semiring R]
    {deg : α → (K →₀ ℕ)} (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) {g : MvPowerSeries K R}
    (hg : ∀ d : K →₀ ℕ, MvPowerSeries.coeff d g = ((hfin d).toFinset.card : R)) :
    @tsum (MvPowerSeries K R) α _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥)
      (fun x ↦ MvPowerSeries.monomial (deg x) (1 : R)) (SummationFilter.unconditional α) = g := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (MvPowerSeries K R) :=
    MvPowerSeries.WithPiTopology.instTopologicalSpace R
  have : T2Space (MvPowerSeries K R) := MvPowerSeries.WithPiTopology.instT2Space
  exact (hasSum_monomial_of_finite_fibers hfin hg).tsum_eq

/-- Topological `tsum` identity equating `@tsum ... (fun x ↦ monomial (deg x) 1)` to
`partitionGenSeries R deg hfin`. -/
theorem tsum_monomial_eq_partitionGenSeries (R : Type*) [Semiring R] {α K : Type*}
    (deg : α → (K →₀ ℕ)) (hfin : ∀ d : K →₀ ℕ, (deg ⁻¹' {d}).Finite) :
    @tsum (MvPowerSeries K R) α _
      (@MvPowerSeries.WithPiTopology.instTopologicalSpace K R ⊥)
      (fun x ↦ MvPowerSeries.monomial (deg x) (1 : R)) (SummationFilter.unconditional α) =
      partitionGenSeries R deg hfin :=
  tsum_monomial_of_finite_fibers hfin (fun _ ↦ rfl)

/-- Renaming variables of `partitionGenSeries` along a finite-fiber map `σ : K → K'` under a
bijection `e : α ≃ β` compatible with `Finsupp.mapDomain σ`. -/
theorem rename_partitionGenSeries_of_equiv {α β K K' R : Type*} [CommSemiring R] (σ : K → K')
    [Filter.TendstoCofinite σ] {deg₁ : α → (K →₀ ℕ)} {deg₂ : β → (K' →₀ ℕ)}
    (hfin₁ : ∀ d : K →₀ ℕ, (deg₁ ⁻¹' {d}).Finite)
    (hfin₂ : ∀ d' : K' →₀ ℕ, (deg₂ ⁻¹' {d'}).Finite)
    (e : α ≃ β) (he : ∀ x : α, Finsupp.mapDomain σ (deg₁ x) = deg₂ (e x)) :
    MvPowerSeries.rename σ (partitionGenSeries R deg₁ hfin₁) = partitionGenSeries R deg₂ hfin₂ := by
  classical
  ext d'
  rw [MvPowerSeries.coeff_rename, coeff_partitionGenSeries]
  simp_rw [coeff_partitionGenSeries]
  let S := (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain σ) d').toFinset
  have hcard : (∑ d ∈ S, ((hfin₁ d).toFinset.card : R)) =
      (((S.biUnion fun d ↦ (hfin₁ d).toFinset).card : ℕ) : R) := by
    rw [Finset.card_biUnion]
    · simp
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      have h1 : deg₁ x = d₁ := by simpa using hx₁
      have h2 : deg₁ x = d₂ := by simpa using hx₂
      exact h1.symm.trans h2
  change (∑ d ∈ S, ((hfin₁ d).toFinset.card : R)) = _
  rw [hcard]
  congr 1
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ?_)
  · obtain ⟨d, hdS, hxd⟩ := Finset.mem_biUnion.mp hx
    have hd' : Finsupp.mapDomain σ d = d' := by simpa [S] using hdS
    have hdeg : deg₁ x = d := by simpa using hxd
    have hy : deg₂ (e x) = d' := by rw [← he x, hdeg, hd']
    simpa using hy
  · have hyd' : deg₂ y = d' := by simpa using hy
    refine ⟨e.symm y, Finset.mem_biUnion.mpr ⟨deg₁ (e.symm y), ?_, by simp⟩, e.apply_symm_apply y⟩
    have hm : Finsupp.mapDomain σ (deg₁ (e.symm y)) = d' := by
      rw [he (e.symm y), e.apply_symm_apply, hyd']
    simpa [S] using hm

end PowerSeriesStabilization

end Papers.arxiv_1810_03699

end
