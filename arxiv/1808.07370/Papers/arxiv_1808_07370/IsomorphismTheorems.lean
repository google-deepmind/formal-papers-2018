module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiyared Iampan, "The UP-Isomorphism
   Theorems for UP-algebras", arXiv:1808.07370 (v1), https://arxiv.org/abs/1808.07370. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic
public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal
public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Set.Image

/-!
# The Fundamental Theorem of UP-Homomorphisms and the Four UP-Isomorphism Theorems

This module formalizes Section 2 (Main Results) of Aiyared Iampan, *The UP-Isomorphism Theorems
for UP-algebras* (`arXiv:1808.07370v1`), on top of the canonical `PaperLib.Logic.UPAlgebra`
carrier and foundational ideal/congruence/homomorphism API in
`PaperLib.Logic.NonClassical.UPAlgebra`:

- The Fundamental Theorem of UP-homomorphisms (`fundamentalHom`,
  `fundamental_theorem_of_up_homomorphisms`, `fundamentalEquivOfSurjective`), factoring every
  UP-homomorphism `f : A → B` uniquely through `π_{Ker(f)} : A → A / ~_{Ker(f)}` via a
  UP-monomorphism `φ : A / ~_{Ker(f)} → B`, which is a UP-isomorphism iff `f` is surjective.
- The First UP-isomorphism Theorem (`firstIsomorphismEquiv`, `first_up_isomorphism_theorem`):
  `A / ~_{Ker(f)} ≅ Im(f)`.
- Saturation of a UP-subalgebra by a UP-ideal (`satCarrier`, `satSubalgebra`):
  `HK = ⋃_{h ∈ H} (h)_{~_K}` is a UP-subalgebra of `A`.
- The Second UP-isomorphism Theorem (`quotSatSubalgebra`, `secondIsoHom`,
  `secondIsomorphismEquiv`, `second_up_isomorphism_theorem`): `H / ~_{H ∩ K} ≅ HK / ~_K`.
- The Third UP-isomorphism Theorem (`quotIdeal`, `thirdIsoHom`, `thirdIsomorphismEquiv`,
  `third_up_isomorphism_theorem`): for UP-ideals `H ⊆ K`, `(A / ~_H) / ~_{(K / ~_H)} ≅ A / ~_K`.
- The Fourth UP-isomorphism Theorem (`fourthIsomorphismOrderIso`, `fourthIsomorphismQuotEquiv`,
  `fourth_up_isomorphism_theorem`): for a UP-epimorphism `f : A → B`, an inclusion-preserving
  bijection `{X : Ideal A // Ker(f) ≤ X} ≃o Ideal B` given by `X ↦ f(X)` with inverse
  `Y ↦ f⁻¹(Y)`, together with `A / ~_X ≅ B / ~_{f(X)}` for all `X ≥ Ker(f)`.

## Main declarations

- `Papers.arxiv_1808_07370.fundamentalHom`,
  `Papers.arxiv_1808_07370.fundamentalHom_unique_fun`,
  `Papers.arxiv_1808_07370.fundamental_theorem_of_up_homomorphisms`,
  `Papers.arxiv_1808_07370.fundamentalEquivOfSurjective`.
- `Papers.arxiv_1808_07370.firstIsomorphismEquiv`,
  `Papers.arxiv_1808_07370.first_up_isomorphism_theorem`.
- `Papers.arxiv_1808_07370.satCarrier`, `Papers.arxiv_1808_07370.satSubalgebra`.
- `Papers.arxiv_1808_07370.quotSatSubalgebra`, `Papers.arxiv_1808_07370.secondIsoHom`,
  `Papers.arxiv_1808_07370.secondIsomorphismEquiv`,
  `Papers.arxiv_1808_07370.second_up_isomorphism_theorem`.
- `Papers.arxiv_1808_07370.quotIdeal`, `Papers.arxiv_1808_07370.thirdIsoHom`,
  `Papers.arxiv_1808_07370.thirdIsomorphismEquiv`,
  `Papers.arxiv_1808_07370.third_up_isomorphism_theorem`.
- `Papers.arxiv_1808_07370.comap_mapOfSurjective_eq`,
  `Papers.arxiv_1808_07370.mapOfSurjective_comap_eq`,
  `Papers.arxiv_1808_07370.fourthIsomorphismOrderIso`,
  `Papers.arxiv_1808_07370.fourthIsomorphismQuotEquiv`,
  `Papers.arxiv_1808_07370.fourth_up_isomorphism_theorem`.

## Source correspondence

- `main.tex` (`arXiv:1808.07370v1`, Section 2):
  - Theorem 2.1 (Eq. (2.1)): `fundamentalHom`, `fundamentalHom_unique_fun`,
    `fundamental_theorem_of_up_homomorphisms`, `fundamentalEquivOfSurjective`.
  - Theorem 2.2: `firstIsomorphismEquiv`, `first_up_isomorphism_theorem`.
  - Lemma 2.3: `satCarrier`, `satSubalgebra`.
  - Theorem 2.4 (Eq. (2.2)): `quotSatSubalgebra`, `secondIsoHom`,
    `secondIsomorphismEquiv`, `second_up_isomorphism_theorem`.
  - Theorem 2.5 (Eq. (2.3)): `quotIdeal`, `thirdIsoHom`, `thirdIsomorphismEquiv`,
    `third_up_isomorphism_theorem`.
  - Theorem 2.6 (Eq. (2.4)): `fourthIsomorphismOrderIso`, `fourthIsomorphismQuotEquiv`,
    `fourth_up_isomorphism_theorem`.
-/

public section

universe u v

namespace Papers.arxiv_1808_07370

open PaperLib.Logic PaperLib.Logic.UPAlgebra

/-! ### Helper Transport Across Equal Ideals -/

section QuotientTransport

/-- Canonical UP-isomorphism `I.Quotient ≃ J.Quotient` induced by an equality of UP-ideals
`I = J`. -/
private def quotientEquivOfEq {A : Type u} [UPAlgebra A] {I J : Ideal A} (h : I = J) :
    UPAlgebra.Equiv I.Quotient J.Quotient where
  toFun := Ideal.Quotient.lift (Ideal.Quotient.mk J) fun _ _ hxy ↦
    Ideal.Quotient.mk_eq_iff.mpr (h ▸ I.toCon_apply.mp hxy)
  invFun := Ideal.Quotient.lift (Ideal.Quotient.mk I) fun _ _ hxy ↦
    Ideal.Quotient.mk_eq_iff.mpr (h.symm ▸ J.toCon_apply.mp hxy)
  left_inv q := by
    rcases Ideal.Quotient.mk_surjective I q with ⟨x, rfl⟩
    simp
  right_inv q := by
    rcases Ideal.Quotient.mk_surjective J q with ⟨x, rfl⟩
    simp
  map_upOp' q₁ q₂ := by
    rcases Ideal.Quotient.mk_surjective I q₁ with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective I q₂ with ⟨y, rfl⟩
    simp only [← Ideal.Quotient.mk_upOp, Ideal.Quotient.lift_mk]

private theorem quotientEquivOfEq_mk {A : Type u} [UPAlgebra A] {I J : Ideal A} (h : I = J)
    (x : A) : quotientEquivOfEq h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  exact Ideal.Quotient.lift_mk (Ideal.Quotient.mk J) _ x

/-- Canonical UP-isomorphism `g.range ≃ B` for a surjective UP-homomorphism `g : A → B`. -/
private noncomputable def rangeEquivOfSurjective {A : Type u} {B : Type v}
    [UPAlgebra A] [UPAlgebra B] (g : Hom A B) (hg : Function.Surjective g) :
    UPAlgebra.Equiv g.range B :=
  UPAlgebra.Equiv.ofBijective g.range.subtypeHom
    ⟨Subalgebra.subtypeHom_injective _, fun y ↦ by
      rcases hg y with ⟨x, rfl⟩
      exact ⟨⟨g x, Hom.mem_range.mpr ⟨x, rfl⟩⟩, Subalgebra.subtypeHom_apply _ _⟩⟩

end QuotientTransport

/-! ### Fundamental Theorem of UP-Homomorphisms -/

section FundamentalTheorem

variable {A : Type u} {B : Type v} [UPAlgebra A] [UPAlgebra B]

/-- The induced UP-homomorphism `φ : A / ~_{Ker(f)} → B`, `(x)_{~_{Ker(f)}} ↦ f(x)`, factoring
`f` through `π_{Ker(f)}`. -/
def fundamentalHom (f : Hom A B) : Hom f.ker.Quotient B where
  toFun := Ideal.Quotient.lift f fun x y hxy ↦ by
    rcases f.ker.toCon_apply.mp hxy with ⟨h1, h2⟩
    rw [Hom.mem_ker, f.map_upOp] at h1 h2
    exact eq_of_upOp_eq_zero h1 h2
  map_upOp' q₁ q₂ := by
    rcases Ideal.Quotient.mk_surjective f.ker q₁ with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective f.ker q₂ with ⟨y, rfl⟩
    rw [← Ideal.Quotient.mk_upOp, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk, f.map_upOp]

@[simp]
theorem fundamentalHom_mk (f : Hom A B) (x : A) :
    fundamentalHom f (Ideal.Quotient.mk f.ker x) = f x := by
  simp [fundamentalHom]

/-- Commutativity of the factorization triangle: `φ ∘ π_{Ker(f)} = f`. -/
@[simp]
theorem fundamentalHom_comp_mkHom (f : Hom A B) :
    (fundamentalHom f).comp f.ker.mkHom = f := by
  ext x
  simp

/-- Uniqueness of the factorization map even among arbitrary functions `A / ~_{Ker(f)} → B`. -/
theorem fundamentalHom_unique_fun (f : Hom A B) (φ' : f.ker.Quotient → B)
    (h : φ' ∘ f.ker.mkHom = f) : φ' = fundamentalHom f := by
  funext q
  rcases Ideal.Quotient.mk_surjective f.ker q with ⟨x, rfl⟩
  have hx := congrFun h x
  simpa [Function.comp_apply] using hx

/-- The induced map `φ : A / ~_{Ker(f)} → B` is a UP-monomorphism (injective). -/
theorem fundamentalHom_injective (f : Hom A B) : Function.Injective (fundamentalHom f) := by
  intro q₁ q₂ hxy
  rcases Ideal.Quotient.mk_surjective f.ker q₁ with ⟨x, rfl⟩
  rcases Ideal.Quotient.mk_surjective f.ker q₂ with ⟨y, rfl⟩
  simp only [fundamentalHom_mk] at hxy
  refine Ideal.Quotient.mk_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Hom.mem_ker, f.map_upOp, hxy, upOp_self]
  · rw [Hom.mem_ker, f.map_upOp, hxy, upOp_self]

/-- A UP-homomorphism `f : A → B` is a UP-epimorphism if and only if the induced map
`φ : A / ~_{Ker(f)} → B` is a UP-isomorphism (bijective). -/
theorem surjective_iff_bijective_fundamentalHom (f : Hom A B) :
    Function.Surjective f ↔ Function.Bijective (fundamentalHom f) := by
  constructor
  · intro hsurj
    refine ⟨fundamentalHom_injective f, fun y ↦ ?_⟩
    rcases hsurj y with ⟨x, rfl⟩
    exact ⟨Ideal.Quotient.mk f.ker x, fundamentalHom_mk f x⟩
  · intro hbij y
    rcases hbij.2 y with ⟨q, rfl⟩
    rcases Ideal.Quotient.mk_surjective f.ker q with ⟨x, rfl⟩
    exact ⟨x, (fundamentalHom_mk f x).symm⟩

/-- Fundamental Theorem of UP-homomorphisms: for any UP-homomorphism `f : A → B`, there exists a
unique UP-homomorphism `φ : A / ~_{Ker(f)} → B` such that `φ ∘ π_{Ker(f)} = f`; moreover,
`π_{Ker(f)}` is a UP-epimorphism, `φ` is a UP-monomorphism, and `f` is a UP-epimorphism if and
only if `φ` is a UP-isomorphism (bijective). -/
theorem fundamental_theorem_of_up_homomorphisms (f : Hom A B) :
    (∃! φ : Hom f.ker.Quotient B, φ.comp f.ker.mkHom = f) ∧
    ∀ φ : Hom f.ker.Quotient B, φ.comp f.ker.mkHom = f →
      (Function.Surjective f.ker.mkHom ∧ Function.Injective φ) ∧
      (Function.Surjective f ↔ Function.Bijective φ) := by
  refine ⟨⟨fundamentalHom f, fundamentalHom_comp_mkHom f, ?_⟩, ?_⟩
  · intro φ' hφ'
    have hcomp : (φ' : f.ker.Quotient → B) ∘ f.ker.mkHom = f := by
      rw [← Hom.coe_comp, hφ']
    exact Hom.ext (congrFun (fundamentalHom_unique_fun f φ' hcomp))
  · intro φ hφ
    have hcomp : (φ : f.ker.Quotient → B) ∘ f.ker.mkHom = f := by
      rw [← Hom.coe_comp, hφ]
    have hEq : φ = fundamentalHom f := Hom.ext (congrFun (fundamentalHom_unique_fun f φ hcomp))
    subst hEq
    exact ⟨⟨f.ker.mkHom_surjective, fundamentalHom_injective f⟩,
      surjective_iff_bijective_fundamentalHom f⟩

/-- The UP-isomorphism `A / ~_{Ker(f)} ≅ B` induced by a UP-epimorphism `f : A → B`. -/
noncomputable def fundamentalEquivOfSurjective (f : Hom A B) (hf : Function.Surjective f) :
    UPAlgebra.Equiv f.ker.Quotient B :=
  UPAlgebra.Equiv.ofBijective (fundamentalHom f)
    ((surjective_iff_bijective_fundamentalHom f).mp hf)

@[simp]
theorem fundamentalEquivOfSurjective_mk (f : Hom A B) (hf : Function.Surjective f) (x : A) :
    fundamentalEquivOfSurjective f hf (Ideal.Quotient.mk f.ker x) = f x := by
  simp [fundamentalEquivOfSurjective]

end FundamentalTheorem

/-! ### First UP-Isomorphism Theorem -/

section FirstIsomorphism

variable {A : Type u} {B : Type v} [UPAlgebra A] [UPAlgebra B]

/-- The bundled UP-isomorphism `A / ~_{Ker(f)} ≅ Im(f)` for any UP-homomorphism `f : A → B`,
constructed by applying the Fundamental Theorem to the corestriction `f.rangeRestrict`. -/
noncomputable def firstIsomorphismEquiv (f : Hom A B) :
    UPAlgebra.Equiv f.ker.Quotient f.range :=
  (quotientEquivOfEq f.ker_rangeRestrict.symm).trans
    (fundamentalEquivOfSurjective f.rangeRestrict f.rangeRestrict_surjective)

@[simp]
theorem coe_firstIsomorphismEquiv_mk (f : Hom A B) (x : A) :
    (firstIsomorphismEquiv f (Ideal.Quotient.mk f.ker x) : B) = f x := by
  simp [firstIsomorphismEquiv, quotientEquivOfEq_mk]

/-- First UP-isomorphism Theorem: for any UP-homomorphism `f : A → B`,
`A / ~_{Ker(f)} ≅ Im(f)`. -/
theorem first_up_isomorphism_theorem (f : Hom A B) :
    Nonempty (UPAlgebra.Equiv f.ker.Quotient f.range) :=
  ⟨firstIsomorphismEquiv f⟩

end FirstIsomorphism

/-! ### Saturation Lemma and Second UP-Isomorphism Theorem -/

section SecondIsomorphism

variable {A : Type u} [UPAlgebra A]

/-- The `~_K`-saturation `HK = ⋃_{h ∈ H} (h)_{~_K}` of a UP-subalgebra `H` by a UP-ideal `K`. -/
def satCarrier (H : Subalgebra A) (K : Ideal A) : Set A :=
  ⋃ h ∈ (H : Set A), K.toCon.classOf h

/-- Definitional expansion of `satCarrier`. -/
theorem satCarrier_def (H : Subalgebra A) (K : Ideal A) :
    satCarrier H K = ⋃ h ∈ (H : Set A), K.toCon.classOf h := by
  rfl

/-- Membership in `satCarrier H K` holds iff there is `h ∈ H` with `a ~_K h`. -/
@[simp]
theorem mem_satCarrier {H : Subalgebra A} {K : Ideal A} {a : A} :
    a ∈ satCarrier H K ↔ ∃ h ∈ H, K.toCon a h := by
  simp only [satCarrier_def, Set.mem_iUnion, SetLike.mem_coe, Con.mem_classOf, exists_prop]

private theorem satCarrier_nonempty (H : Subalgebra A) (K : Ideal A) :
    (satCarrier H K).Nonempty :=
  ⟨upZero, mem_satCarrier.mpr ⟨upZero, H.upZero_mem, K.toCon.refl upZero⟩⟩

private theorem satCarrier_upOp_mem (H : Subalgebra A) (K : Ideal A) {a b : A}
    (ha : a ∈ satCarrier H K) (hb : b ∈ satCarrier H K) : upOp a b ∈ satCarrier H K := by
  rcases mem_satCarrier.mp ha with ⟨x, hxH, hax⟩
  rcases mem_satCarrier.mp hb with ⟨y, hyH, hby⟩
  exact mem_satCarrier.mpr ⟨upOp x y, H.upOp_mem hxH hyH, K.toCon.upOp_congr hax hby⟩

/-- Saturation lemma: for a UP-subalgebra `H` and a UP-ideal `K` of `A`, the saturation
`HK = ⋃_{h ∈ H} (h)_{~_K}` is a UP-subalgebra of `A`. -/
def satSubalgebra (H : Subalgebra A) (K : Ideal A) : Subalgebra A :=
  Subalgebra.ofNonemptyClosed (satCarrier H K) (satCarrier_nonempty H K)
    (satCarrier_upOp_mem H K)

@[simp]
theorem coe_satSubalgebra (H : Subalgebra A) (K : Ideal A) :
    (satSubalgebra H K : Set A) = satCarrier H K :=
  Subalgebra.coe_ofNonemptyClosed (satCarrier H K) (hne := satCarrier_nonempty H K)
    (hclosed := satCarrier_upOp_mem H K)

@[simp]
theorem mem_satSubalgebra {H : Subalgebra A} {K : Ideal A} {a : A} :
    a ∈ satSubalgebra H K ↔ ∃ h ∈ H, K.toCon a h :=
  (Subalgebra.mem_ofNonemptyClosed (hne := satCarrier_nonempty H K)
    (hclosed := satCarrier_upOp_mem H K)).trans mem_satCarrier

/-- Every UP-subalgebra `H` is contained in its saturation `HK`. -/
theorem subset_satSubalgebra (H : Subalgebra A) (K : Ideal A) :
    (H : Set A) ⊆ (satSubalgebra H K : Set A) := by
  intro h hh
  exact mem_satSubalgebra.mpr ⟨h, hh, K.toCon.refl h⟩

/-- The UP-subalgebra `HK / ~_K = {(x)_{~_K} | x ∈ HK}` of `A / ~_K`. -/
def quotSatSubalgebra (H : Subalgebra A) (K : Ideal A) : Subalgebra K.Quotient :=
  (satSubalgebra H K).map K.mkHom

@[simp]
theorem coe_quotSatSubalgebra (H : Subalgebra A) (K : Ideal A) :
    (quotSatSubalgebra H K : Set K.Quotient) = K.mkHom '' (satSubalgebra H K : Set A) := by
  simp [quotSatSubalgebra]

@[simp]
theorem mem_quotSatSubalgebra {H : Subalgebra A} {K : Ideal A} {q : K.Quotient} :
    q ∈ quotSatSubalgebra H K ↔ ∃ x ∈ satSubalgebra H K, Ideal.Quotient.mk K x = q := by
  simp [quotSatSubalgebra]

/-- The canonical UP-homomorphism `f : H → HK / ~_K`, `x ↦ (x)_{~_K}`. -/
def secondIsoHom (H : Subalgebra A) (K : Ideal A) : Hom H (quotSatSubalgebra H K) where
  toFun x := ⟨Ideal.Quotient.mk K x.1, mem_quotSatSubalgebra.mpr
    ⟨x.1, subset_satSubalgebra H K x.2, rfl⟩⟩
  map_upOp' x y := Subtype.ext (Ideal.Quotient.mk_upOp K x.1 y.1)

@[simp]
theorem coe_secondIsoHom_apply (H : Subalgebra A) (K : Ideal A) (x : H) :
    (secondIsoHom H K x : K.Quotient) = Ideal.Quotient.mk K x.1 := by
  rfl

/-- The homomorphism `f : H → HK / ~_K` is a UP-epimorphism. -/
theorem secondIsoHom_surjective (H : Subalgebra A) (K : Ideal A) :
    Function.Surjective (secondIsoHom H K) := by
  rintro ⟨q, hq⟩
  rcases mem_quotSatSubalgebra.mp hq with ⟨x, hxHK, rfl⟩
  rcases mem_satSubalgebra.mp hxHK with ⟨h, hhH, hxh⟩
  refine ⟨⟨h, hhH⟩, Subtype.ext ?_⟩
  exact Ideal.Quotient.mk_eq_iff.mpr (K.toCon_apply.mp (K.toCon.symm hxh))

/-- The kernel of `f : H → HK / ~_K` equals `H ∩ K` (viewed as the UP-ideal `K.restrict H` of
`H`). -/
theorem ker_secondIsoHom (H : Subalgebra A) (K : Ideal A) :
    (secondIsoHom H K).ker = K.restrict H := by
  ext ⟨h, hh⟩
  simp only [Hom.mem_ker, Ideal.mem_restrict, Subtype.ext_iff, Subalgebra.coe_upZero,
    coe_secondIsoHom_apply, Ideal.Quotient.mk_eq_zero_iff]

/-- The bundled UP-isomorphism `H / ~_{H ∩ K} ≅ HK / ~_K` for a UP-subalgebra `H` and a UP-ideal
`K` of `A`, obtained from the First UP-isomorphism Theorem applied to `secondIsoHom H K`. -/
noncomputable def secondIsomorphismEquiv (H : Subalgebra A) (K : Ideal A) :
    UPAlgebra.Equiv (K.restrict H).Quotient (quotSatSubalgebra H K) :=
  (quotientEquivOfEq (ker_secondIsoHom H K).symm).trans
    ((firstIsomorphismEquiv (secondIsoHom H K)).trans
      (rangeEquivOfSurjective (secondIsoHom H K) (secondIsoHom_surjective H K)))

/-- Second UP-isomorphism Theorem: for a UP-subalgebra `H` and a UP-ideal `K` of `A`,
`H / ~_{H ∩ K} ≅ HK / ~_K`. -/
theorem second_up_isomorphism_theorem (H : Subalgebra A) (K : Ideal A) :
    Nonempty (UPAlgebra.Equiv (K.restrict H).Quotient (quotSatSubalgebra H K)) :=
  ⟨secondIsomorphismEquiv H K⟩

end SecondIsomorphism

/-! ### Third UP-Isomorphism Theorem -/

section ThirdIsomorphism

variable {A : Type u} [UPAlgebra A]

/-- For UP-ideals `H ≤ K` of `A`, the quotient UP-ideal `K / ~_H = {(x)_{~_H} | x ∈ K}` of
`A / ~_H`. -/
def quotIdeal (H K : Ideal A) (hHK : H ≤ K) : Ideal H.Quotient :=
  K.mapOfSurjective H.mkHom H.mkHom_surjective (by simpa [Ideal.ker_mkHom] using hHK)

@[simp]
theorem coe_quotIdeal (H K : Ideal A) (hHK : H ≤ K) :
    (quotIdeal H K hHK : Set H.Quotient) = H.mkHom '' (K : Set A) := by
  simp [quotIdeal]

@[simp]
theorem mem_quotIdeal {H K : Ideal A} {hHK : H ≤ K} {q : H.Quotient} :
    q ∈ quotIdeal H K hHK ↔ ∃ x ∈ K, Ideal.Quotient.mk H x = q := by
  simp [quotIdeal]

/-- The canonical UP-homomorphism `f : A / ~_H → A / ~_K`, `(x)_{~_H} ↦ (x)_{~_K}`, for
UP-ideals `H ≤ K`. -/
def thirdIsoHom (H K : Ideal A) (hHK : H ≤ K) : Hom H.Quotient K.Quotient where
  toFun := Ideal.Quotient.lift (Ideal.Quotient.mk K) fun _ _ hxy ↦ by
    rcases H.toCon_apply.mp hxy with ⟨h1, h2⟩
    exact Ideal.Quotient.mk_eq_iff.mpr ⟨hHK h1, hHK h2⟩
  map_upOp' q₁ q₂ := by
    rcases Ideal.Quotient.mk_surjective H q₁ with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective H q₂ with ⟨y, rfl⟩
    simp only [← Ideal.Quotient.mk_upOp, Ideal.Quotient.lift_mk]

@[simp]
theorem thirdIsoHom_mk (H K : Ideal A) (hHK : H ≤ K) (x : A) :
    thirdIsoHom H K hHK (Ideal.Quotient.mk H x) = Ideal.Quotient.mk K x := by
  simp [thirdIsoHom]

/-- The homomorphism `f : A / ~_H → A / ~_K` is a UP-epimorphism. -/
theorem thirdIsoHom_surjective (H K : Ideal A) (hHK : H ≤ K) :
    Function.Surjective (thirdIsoHom H K hHK) := by
  intro q
  rcases Ideal.Quotient.mk_surjective K q with ⟨x, rfl⟩
  exact ⟨Ideal.Quotient.mk H x, thirdIsoHom_mk H K hHK x⟩

/-- The kernel of `f : A / ~_H → A / ~_K` is `K / ~_H`. -/
theorem ker_thirdIsoHom (H K : Ideal A) (hHK : H ≤ K) :
    (thirdIsoHom H K hHK).ker = quotIdeal H K hHK := by
  ext q
  rcases Ideal.Quotient.mk_surjective H q with ⟨x, rfl⟩
  rw [Hom.mem_ker, thirdIsoHom_mk, Ideal.Quotient.mk_eq_zero_iff, mem_quotIdeal]
  constructor
  · intro hxK
    exact ⟨x, hxK, rfl⟩
  · rintro ⟨y, hyK, hyx⟩
    have hH := Ideal.Quotient.mk_eq_iff.mp hyx
    exact K.mem_of_upOp_mem (hHK hH.1) hyK

/-- The bundled UP-isomorphism `(A / ~_H) / ~_{(K / ~_H)} ≅ A / ~_K` for UP-ideals `H ≤ K`,
obtained from the First UP-isomorphism Theorem applied to `thirdIsoHom H K hHK`. -/
noncomputable def thirdIsomorphismEquiv (H K : Ideal A) (hHK : H ≤ K) :
    UPAlgebra.Equiv (quotIdeal H K hHK).Quotient K.Quotient :=
  (quotientEquivOfEq (ker_thirdIsoHom H K hHK).symm).trans
    ((firstIsomorphismEquiv (thirdIsoHom H K hHK)).trans
      (rangeEquivOfSurjective (thirdIsoHom H K hHK) (thirdIsoHom_surjective H K hHK)))

/-- Third UP-isomorphism Theorem: for UP-ideals `H` and `K` of `A` with `H ≤ K`,
`(A / ~_H) / ~_{(K / ~_H)} ≅ A / ~_K`. -/
theorem third_up_isomorphism_theorem (H K : Ideal A) (hHK : H ≤ K) :
    Nonempty (UPAlgebra.Equiv (quotIdeal H K hHK).Quotient K.Quotient) :=
  ⟨thirdIsomorphismEquiv H K hHK⟩

end ThirdIsomorphism

/-! ### Fourth UP-Isomorphism Theorem -/

section FourthIsomorphism

variable {A : Type u} {B : Type v} [UPAlgebra A] [UPAlgebra B]

/-- For every UP-ideal `Y` of `B`, its preimage `f⁻¹(Y)` contains `Ker(f)`. -/
theorem ker_le_comap (f : Hom A B) (Y : Ideal B) : f.ker ≤ Y.comap f := by
  intro x hx
  change x ∈ f.ker at hx
  change x ∈ Y.comap f
  rw [Ideal.mem_comap, Hom.mem_ker.mp hx]
  exact Y.upZero_mem

/-- For any UP-epimorphism `f : A → B` and UP-ideal `X` of `A` containing `Ker(f)`,
`f⁻¹(f(X)) = X`. -/
theorem comap_mapOfSurjective_eq (f : Hom A B) (hf : Function.Surjective f) (X : Ideal A)
    (hker : f.ker ≤ X) : (X.mapOfSurjective f hf hker).comap f = X := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_mapOfSurjective]
  constructor
  · rintro ⟨x₁, hx₁X, hx₁eq⟩
    have hkerMem : upOp x₁ x ∈ f.ker := by
      rw [Hom.mem_ker, f.map_upOp, hx₁eq, upOp_self]
    exact X.mem_of_upOp_mem (hker hkerMem) hx₁X
  · intro hxX
    exact ⟨x, hxX, rfl⟩

/-- For any UP-epimorphism `f : A → B` and UP-ideal `Y` of `B`, `f(f⁻¹(Y)) = Y`. -/
theorem mapOfSurjective_comap_eq (f : Hom A B) (hf : Function.Surjective f) (Y : Ideal B) :
    (Y.comap f).mapOfSurjective f hf (ker_le_comap f Y) = Y := by
  ext y
  rw [Ideal.mem_mapOfSurjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Ideal.mem_comap.mp hx
  · intro hy
    rcases hf y with ⟨x, rfl⟩
    exact ⟨x, Ideal.mem_comap.mpr hy, rfl⟩

/-- The inclusion-preserving bijection `{X : Ideal A // Ker(f) ≤ X} ≃o Ideal B` induced by a
UP-epimorphism `f : A → B`, sending `X ↦ f(X)` with inverse `Y ↦ f⁻¹(Y)`. -/
def fourthIsomorphismOrderIso (f : Hom A B) (hf : Function.Surjective f) :
    {X : Ideal A // f.ker ≤ X} ≃o Ideal B where
  toFun X := X.1.mapOfSurjective f hf X.2
  invFun Y := ⟨Y.comap f, ker_le_comap f Y⟩
  left_inv X := Subtype.ext (comap_mapOfSurjective_eq f hf X.1 X.2)
  right_inv Y := mapOfSurjective_comap_eq f hf Y
  map_rel_iff' := by
    intro X₁ X₂
    constructor
    · intro h x hx₁
      have hx : x ∈ (X₂.1.mapOfSurjective f hf X₂.2).comap f := by
        rw [Ideal.mem_comap]
        exact h (Ideal.mem_mapOfSurjective.mpr ⟨x, hx₁, rfl⟩)
      rwa [comap_mapOfSurjective_eq f hf X₂.1 X₂.2] at hx
    · intro h y hy
      rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx₁, rfl⟩
      exact Ideal.mem_mapOfSurjective.mpr ⟨x, h hx₁, rfl⟩

@[simp]
theorem fourthIsomorphismOrderIso_apply (f : Hom A B) (hf : Function.Surjective f)
    (X : {X : Ideal A // f.ker ≤ X}) :
    fourthIsomorphismOrderIso f hf X = X.1.mapOfSurjective f hf X.2 := by
  rfl

theorem coe_fourthIsomorphismOrderIso_apply (f : Hom A B) (hf : Function.Surjective f)
    (X : {X : Ideal A // f.ker ≤ X}) :
    (fourthIsomorphismOrderIso f hf X : Set B) = f '' (X.1 : Set A) := by
  simp [fourthIsomorphismOrderIso]

@[simp]
theorem fourthIsomorphismOrderIso_symm_apply (f : Hom A B) (hf : Function.Surjective f)
    (Y : Ideal B) : ((fourthIsomorphismOrderIso f hf).symm Y : Ideal A) = Y.comap f := by
  rfl

theorem coe_fourthIsomorphismOrderIso_symm_apply (f : Hom A B) (hf : Function.Surjective f)
    (Y : Ideal B) : (((fourthIsomorphismOrderIso f hf).symm Y : Ideal A) : Set A) =
      f ⁻¹' (Y : Set B) := by
  simp [fourthIsomorphismOrderIso]

/-- For a UP-epimorphism `f : A → B` and UP-ideal `X` of `A` containing `Ker(f)`, the composite
epimorphism `π_{f(X)} ∘ f : A → B / ~_{f(X)}` has kernel `X`. -/
theorem ker_mkHom_comp_eq (f : Hom A B) (hf : Function.Surjective f) (X : Ideal A)
    (hker : f.ker ≤ X) :
    ((X.mapOfSurjective f hf hker).mkHom.comp f).ker = X := by
  ext a
  rw [Hom.mem_ker, Hom.comp_apply, Ideal.mkHom_apply, Ideal.Quotient.mk_eq_zero_iff,
    ← Ideal.mem_comap, comap_mapOfSurjective_eq f hf X hker]

/-- The bundled UP-isomorphism `A / ~_X ≅ B / ~_{f(X)}` for a UP-epimorphism `f : A → B` and any
UP-ideal `X` of `A` with `Ker(f) ≤ X`, obtained via the First UP-isomorphism Theorem applied to
`π_{f(X)} ∘ f`. -/
noncomputable def fourthIsomorphismQuotEquiv (f : Hom A B) (hf : Function.Surjective f)
    (X : Ideal A) (hker : f.ker ≤ X) :
    UPAlgebra.Equiv X.Quotient (X.mapOfSurjective f hf hker).Quotient :=
  let g := (X.mapOfSurjective f hf hker).mkHom.comp f
  have hgSurj : Function.Surjective g := by
    rw [Hom.coe_comp]
    exact (X.mapOfSurjective f hf hker).mkHom_surjective.comp hf
  (quotientEquivOfEq (ker_mkHom_comp_eq f hf X hker).symm).trans
    ((firstIsomorphismEquiv g).trans (rangeEquivOfSurjective g hgSurj))

/-- Fourth UP-isomorphism Theorem: for any UP-epimorphism `f : A → B`,
(1) `X ↦ f(X)` defines an inclusion-preserving bijection from `{X : Ideal A // Ker(f) ≤ X}` onto
`Ideal B` with inverse `Y ↦ f⁻¹(Y)`, and
(2) for every UP-ideal `X` of `A` containing `Ker(f)`, `A / ~_X ≅ B / ~_{f(X)}`. -/
theorem fourth_up_isomorphism_theorem (f : Hom A B) (hf : Function.Surjective f) :
    (∃ φ : {X : Ideal A // f.ker ≤ X} ≃o Ideal B,
      (∀ X, (φ X : Set B) = f '' (X.1 : Set A)) ∧
      (∀ Y, ((φ.symm Y : Ideal A) : Set A) = f ⁻¹' (Y : Set B))) ∧
    ∀ X : {X : Ideal A // f.ker ≤ X},
      Nonempty (UPAlgebra.Equiv X.1.Quotient (X.1.mapOfSurjective f hf X.2).Quotient) :=
  ⟨⟨fourthIsomorphismOrderIso f hf,
    coe_fourthIsomorphismOrderIso_apply f hf,
    coe_fourthIsomorphismOrderIso_symm_apply f hf⟩,
   fun X ↦ ⟨fourthIsomorphismQuotEquiv f hf X.1 X.2⟩⟩

end FourthIsomorphism

end Papers.arxiv_1808_07370
