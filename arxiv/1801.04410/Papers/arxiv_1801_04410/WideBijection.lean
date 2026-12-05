module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Zhang, "Reduction of wide
   subcategories and recollements", arXiv:1801.04410 (v3), https://arxiv.org/abs/1801.04410v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04410.Preliminaries

/-!
# Wide Subcategory Correspondence in Recollements (arXiv:1801.04410v3, Section 3 & Theorem 1.1)

This module formalizes Lemma 3.1, Proposition 3.2, Proposition 3.3, Theorem 3.4, Theorem 3.5, and
Theorem 1.1 of Yingying Zhang's *Reduction of wide subcategories and recollements*
(`arXiv:1801.04410v3`).

## Main declarations

* `iLowerStar_iStar_mem_of_wide`, `iLowerStar_iShriek_mem_of_wide`,
  `jLowerStar_jStar_mem_of_wide`, `jShriek_jStar_mem_of_wide`, `map_iLowerStar_map_iStar_le`,
  `map_iLowerStar_map_iShriek_le`, `map_jLowerStar_map_jStar_le`, `map_jShriek_map_jStar_le`,
  `mem_of_jStar_mem_map_jStar`, `lemma31`: Lemma 3.1(1)–(2) (`i_* i^*(𝒞) ⊂ 𝒞`,
  `i_* i^!(𝒞) ⊂ 𝒞`, `j_* j^*(𝒞) ⊂ 𝒞`, `j_! j^*(𝒞) ⊂ 𝒞`, and `j^*(C) ∈ j^*(𝒞) → C ∈ 𝒞`).
* `isWeakSerreClass_map_jStar`: Proposition 3.2 (`𝒞.map j^*` is wide).
* `isWeakSerreClass_inverseImage_jStar`, `map_iLowerStar_le_inverseImage_jStar`,
  `proposition33`: Proposition 3.3 (`𝒲.inverseImage j^*` is wide and contains `i_*(A)`).
* `wideSubcategoryContainingEquiv`: Theorem 3.4 and Theorem 1.1(1) bijection.
* `isWeakSerreClass_map_iStar`, `isWeakSerreClass_map_iShriek`: Theorem 3.5 and Theorem 1.1(2).
* `theorem11`: Combined Theorem 1.1.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Theorem 1.1 (`273-280`),
  Lemma 3.1 (`347-365`), Proposition 3.2 (`369-399`), Proposition 3.3 (`401-412`),
  Theorem 3.4 (`414-423`), Theorem 3.5 (`424-443`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v₁ v₂ v₃ u₁ u₂ u₃

section Helpers

private lemma prop_X₂_of_exact_four {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (P : ObjectProperty B) [P.IsWeakSerreClass] {X₁ X₂ X₃ X₄ : B}
    {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄}
    (hf₁₂ : f₁ ≫ f₂ = 0) (hf₂₃ : f₂ ≫ f₃ = 0)
    (hMono : Mono f₁) (hex₂ : (ShortComplex.mk f₁ f₂ hf₁₂).Exact)
    (hex₃ : (ShortComplex.mk f₂ f₃ hf₂₃).Exact)
    (h₁ : P X₁) (h₃ : P X₃) (h₄ : P X₄) : P X₂ := by
  have hex₁ : (ShortComplex.mk (0 : (0 : B) ⟶ X₁) f₁ zero_comp).Exact :=
    (ShortComplex.exact_iff_mono _ rfl).mpr hMono
  exact P.prop_X₃_of_exact_five zero_comp hf₁₂ hf₂₃ hex₁ hex₂ hex₃ P.prop_zero h₁ h₃ h₄

private lemma prop_X₃_of_exact_four {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (P : ObjectProperty B) [P.IsWeakSerreClass] {X₁ X₂ X₃ X₄ : B}
    {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄}
    (hf₁₂ : f₁ ≫ f₂ = 0) (hf₂₃ : f₂ ≫ f₃ = 0)
    (hex₂ : (ShortComplex.mk f₁ f₂ hf₁₂).Exact)
    (hex₃ : (ShortComplex.mk f₂ f₃ hf₂₃).Exact) (hEpi : Epi f₃)
    (h₁ : P X₁) (h₂ : P X₂) (h₄ : P X₄) : P X₃ := by
  have hex₄ : (ShortComplex.mk f₃ (0 : X₄ ⟶ (0 : B)) comp_zero).Exact :=
    (ShortComplex.exact_iff_epi _ rfl).mpr hEpi
  exact P.prop_X₃_of_exact_five hf₁₂ hf₂₃ comp_zero hex₂ hex₃ hex₄ h₁ h₂ h₄ P.prop_zero

/-- Membership of `F.obj A₀` in any property `P` containing `(⊤ : ObjectProperty A).map F`. -/
theorem prop_of_map_top_le {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {F : A ⥤ B} {P : ObjectProperty B} (h : (⊤ : ObjectProperty A).map F ≤ P) (A₀ : A) :
    P (F.obj A₀) :=
  h _ ((⊤ : ObjectProperty A).prop_map_obj F trivial)

private lemma kernelFork_comp_iso_cond {C : Type u₃} [Category.{v₃} C] [HasZeroMorphisms C]
    {X₁ X₂ X₁' X₂' K : C} {f : X₁ ⟶ X₂} {f' : X₁' ⟶ X₂'}
    {ι : K ⟶ X₁} (hι : ι ≫ f = 0)
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (hComm : f ≫ e₂.hom = e₁.hom ≫ f') :
    (ι ≫ e₁.hom) ≫ f' = 0 := by
  rw [Category.assoc, ← hComm, ← Category.assoc, hι, zero_comp]

private noncomputable def isLimit_kernelFork_comp_iso {C : Type u₃} [Category.{v₃} C]
    [HasZeroMorphisms C] {X₁ X₂ X₁' X₂' K : C} {f : X₁ ⟶ X₂} {f' : X₁' ⟶ X₂'}
    {ι : K ⟶ X₁} {hι : ι ≫ f = 0} (hk : IsLimit (KernelFork.ofι ι hι))
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (hComm : f ≫ e₂.hom = e₁.hom ≫ f') :
    IsLimit (KernelFork.ofι (ι ≫ e₁.hom) (kernelFork_comp_iso_cond hι e₁ e₂ hComm)) :=
  have hInv : ∀ {W : C} (s : W ⟶ X₁'), s ≫ f' = 0 → (s ≫ e₁.inv) ≫ f = 0 := fun s hs ↦ by
    rw [← cancel_mono e₂.hom]
    simp only [Category.assoc, hComm, e₁.inv_hom_id_assoc, hs, zero_comp]
  KernelFork.IsLimit.ofι _ _
    (fun s hs ↦ hk.lift (KernelFork.ofι (s ≫ e₁.inv) (hInv s hs)))
    (fun s hs ↦ by
      let kf : KernelFork f := KernelFork.ofι (s ≫ e₁.inv) (hInv s hs)
      have hLift : hk.lift kf ≫ ι = kf.ι := Fork.IsLimit.lift_ι hk
      change hk.lift kf ≫ ι ≫ e₁.hom = s
      rw [← Category.assoc, hLift]
      change (s ≫ e₁.inv) ≫ e₁.hom = s
      rw [Category.assoc, e₁.inv_hom_id, Category.comp_id])
    (fun s hs m hm ↦ Fork.IsLimit.hom_ext hk (by
      let kf : KernelFork f := KernelFork.ofι (s ≫ e₁.inv) (hInv s hs)
      have hLift : hk.lift kf ≫ ι = kf.ι := Fork.IsLimit.lift_ι hk
      have hm' : m ≫ ι ≫ e₁.hom = s := hm
      change m ≫ ι = hk.lift kf ≫ ι
      rw [hLift]
      change m ≫ ι = s ≫ e₁.inv
      rw [← cancel_mono e₁.hom, Category.assoc, hm', Category.assoc,
        e₁.inv_hom_id, Category.comp_id]))

private lemma cokernelCofork_iso_comp_cond {C : Type u₃} [Category.{v₃} C] [HasZeroMorphisms C]
    {X₁ X₂ X₁' X₂' Q : C} {f : X₁ ⟶ X₂} {f' : X₁' ⟶ X₂'}
    {π : X₂ ⟶ Q} (hπ : f ≫ π = 0)
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (hComm : f ≫ e₂.hom = e₁.hom ≫ f') :
    f' ≫ (e₂.inv ≫ π) = 0 := by
  rw [← cancel_epi e₁.hom, ← Category.assoc, ← hComm,
    Category.assoc, e₂.hom_inv_id_assoc, hπ, comp_zero]

private noncomputable def isColimit_cokernelCofork_iso_comp {C : Type u₃} [Category.{v₃} C]
    [HasZeroMorphisms C] {X₁ X₂ X₁' X₂' Q : C} {f : X₁ ⟶ X₂} {f' : X₁' ⟶ X₂'}
    {π : X₂ ⟶ Q} {hπ : f ≫ π = 0} (hk : IsColimit (CokernelCofork.ofπ π hπ))
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (hComm : f ≫ e₂.hom = e₁.hom ≫ f') :
    IsColimit (CokernelCofork.ofπ (e₂.inv ≫ π) (cokernelCofork_iso_comp_cond hπ e₁ e₂ hComm)) :=
  have hHom : ∀ {W : C} (s : X₂' ⟶ W), f' ≫ s = 0 → f ≫ (e₂.hom ≫ s) = 0 := fun s hs ↦ by
    rw [← Category.assoc, hComm, Category.assoc, hs, comp_zero]
  CokernelCofork.IsColimit.ofπ _ _
    (fun s hs ↦ hk.desc (CokernelCofork.ofπ (e₂.hom ≫ s) (hHom s hs)))
    (fun s hs ↦ by
      let cf : CokernelCofork f := CokernelCofork.ofπ (e₂.hom ≫ s) (hHom s hs)
      have hDesc : π ≫ hk.desc cf = cf.π := Cofork.IsColimit.π_desc hk
      change (e₂.inv ≫ π) ≫ hk.desc cf = s
      rw [Category.assoc, hDesc]
      change e₂.inv ≫ (e₂.hom ≫ s) = s
      rw [← Category.assoc, e₂.inv_hom_id, Category.id_comp])
    (fun s hs m hm ↦ Cofork.IsColimit.hom_ext hk (by
      let cf : CokernelCofork f := CokernelCofork.ofπ (e₂.hom ≫ s) (hHom s hs)
      have hDesc : π ≫ hk.desc cf = cf.π := Cofork.IsColimit.π_desc hk
      have hm' : (e₂.inv ≫ π) ≫ m = s := hm
      change π ≫ m = π ≫ hk.desc cf
      rw [hDesc]
      change π ≫ m = e₂.hom ≫ s
      rw [← cancel_epi e₂.inv, ← Category.assoc, hm', ← Category.assoc,
        e₂.inv_hom_id, Category.id_comp]))

end Helpers

section Section3Main

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : CategoryTheory.Abelian.Recollement A B C)

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1(1) (`i_* i^*(𝒞) ⊂ 𝒞`)**: if `𝒞` is a subcategory of `B` containing `i_*(A)`,
then `i_* (i^* C₀) ∈ 𝒞` for every `C₀ : B`. -/
theorem iLowerStar_iStar_mem_of_wide (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) (C₀ : B) :
    𝒞 (R.iLowerStar.obj (R.iStar.obj C₀)) :=
  prop_of_map_top_le h𝒜' (R.iStar.obj C₀)

/-- **Lemma 3.1(1) (`i_* i^!(𝒞) ⊂ 𝒞`)**: if `𝒞` is a subcategory of `B` containing `i_*(A)`,
then `i_* (i^! C₀) ∈ 𝒞` for every `C₀ : B`. -/
theorem iLowerStar_iShriek_mem_of_wide (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) (C₀ : B) :
    𝒞 (R.iLowerStar.obj (R.iShriek.obj C₀)) :=
  prop_of_map_top_le h𝒜' (R.iShriek.obj C₀)

/-- **Lemma 3.1(1) (`j_* j^*(𝒞) ⊂ 𝒞`)**: if `𝒞` is a wide subcategory of `B` containing
`i_*(A)`, then `j_* (j^* C₀) ∈ 𝒞` for every `C₀ ∈ 𝒞`. -/
theorem jLowerStar_jStar_mem_of_wide (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) {C₀ : B} (hC₀ : 𝒞 C₀) :
    𝒞 (R.jLowerStar.obj (R.jStar.obj C₀)) := by
  obtain ⟨N', π, hπ, _, hEx1, hEx2, hEpi⟩ := R.exists_exact_iShriek_jStar_jLowerStar C₀
  exact prop_X₃_of_exact_four 𝒞 (R.iShriekCounit_comp_jStarUnit C₀) hπ hEx1 hEx2 hEpi
    (prop_of_map_top_le h𝒜' _) hC₀ (prop_of_map_top_le h𝒜' N')

/-- **Lemma 3.1(1) (`j_! j^*(𝒞) ⊂ 𝒞`)**: if `𝒞` is a wide subcategory of `B` containing
`i_*(A)`, then `j_! (j^* C₀) ∈ 𝒞` for every `C₀ ∈ 𝒞`. -/
theorem jShriek_jStar_mem_of_wide (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) {C₀ : B} (hC₀ : 𝒞 C₀) :
    𝒞 (R.jShriek.obj (R.jStar.obj C₀)) := by
  obtain ⟨M', ι, hι, hMono, hEx1, hEx2, _⟩ := R.exists_exact_jShriek_jStar_iStar C₀
  exact prop_X₂_of_exact_four 𝒞 hι (R.jShriekCounit_comp_iStarUnit C₀) hMono hEx1 hEx2
    (prop_of_map_top_le h𝒜' M') hC₀ (prop_of_map_top_le h𝒜' _)

/-- Object-property inclusion form of Lemma 3.1(1): `(𝒞.map i^*).map i_* ≤ 𝒞`. -/
theorem map_iLowerStar_map_iStar_le (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    ((𝒞.map R.iStar).map R.iLowerStar) ≤ 𝒞 := by
  rintro Y ⟨Z, _, ⟨eZY⟩⟩
  exact h𝒜' Y ⟨Z, trivial, ⟨eZY⟩⟩

/-- Object-property inclusion form of Lemma 3.1(1): `(𝒞.map i^!).map i_* ≤ 𝒞`. -/
theorem map_iLowerStar_map_iShriek_le (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    ((𝒞.map R.iShriek).map R.iLowerStar) ≤ 𝒞 := by
  rintro Y ⟨Z, _, ⟨eZY⟩⟩
  exact h𝒜' Y ⟨Z, trivial, ⟨eZY⟩⟩

/-- Object-property inclusion form of Lemma 3.1(1): `(𝒞.map j^*).map j_* ≤ 𝒞`. -/
theorem map_jLowerStar_map_jStar_le (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    ((𝒞.map R.jStar).map R.jLowerStar) ≤ 𝒞 := by
  rintro Y ⟨Z, ⟨X, hX, ⟨eXZ⟩⟩, ⟨eZY⟩⟩
  have he : R.jLowerStar.obj (R.jStar.obj X) ≅ Y := R.jLowerStar.mapIso eXZ ≪≫ eZY
  exact 𝒞.prop_of_iso he (jLowerStar_jStar_mem_of_wide R 𝒞 h𝒜' hX)

/-- Object-property inclusion form of Lemma 3.1(1): `(𝒞.map j^*).map j_! ≤ 𝒞`. -/
theorem map_jShriek_map_jStar_le (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    ((𝒞.map R.jStar).map R.jShriek) ≤ 𝒞 := by
  rintro Y ⟨Z, ⟨X, hX, ⟨eXZ⟩⟩, ⟨eZY⟩⟩
  have he : R.jShriek.obj (R.jStar.obj X) ≅ Y := R.jShriek.mapIso eXZ ≪≫ eZY
  exact 𝒞.prop_of_iso he (jShriek_jStar_mem_of_wide R 𝒞 h𝒜' hX)

/-- **Lemma 3.1(2)**: if `𝒞` is a wide subcategory of `B` containing `i_*(A)` and
`j^* C₀ ∈ 𝒞.map j^*` for some `C₀ : B`, then `C₀ ∈ 𝒞`. -/
theorem mem_of_jStar_mem_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) {C₀ : B}
    (hC₀ : (𝒞.map R.jStar) (R.jStar.obj C₀)) : 𝒞 C₀ := by
  rcases hC₀ with ⟨X, hX, ⟨e⟩⟩
  have hjC₀ : 𝒞 (R.jShriek.obj (R.jStar.obj C₀)) :=
    𝒞.prop_of_iso (R.jShriek.mapIso e) (jShriek_jStar_mem_of_wide R 𝒞 h𝒜' hX)
  obtain ⟨M', ι, hι, _, hEx1, hEx2, hEpi⟩ := R.exists_exact_jShriek_jStar_iStar C₀
  exact prop_X₃_of_exact_four 𝒞 hι (R.jShriekCounit_comp_iStarUnit C₀) hEx1 hEx2 hEpi
    (prop_of_map_top_le h𝒜' M') hjC₀ (prop_of_map_top_le h𝒜' _)

/-- **Lemma 3.1**: If `𝒞 ∈ wide_{i_*(A')} A`, then
(1) `i_* i^*(𝒞) ⊂ 𝒞`, `i_* i^!(𝒞) ⊂ 𝒞`, `j_* j^*(𝒞) ⊂ 𝒞`, and `j_! j^*(𝒞) ⊂ 𝒞`, and
(2) `j^*(C₀) ∈ j^*(𝒞) → C₀ ∈ 𝒞` for every `C₀ ∈ A`. -/
theorem lemma31 (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (((𝒞.map R.iStar).map R.iLowerStar) ≤ 𝒞 ∧
      ((𝒞.map R.iShriek).map R.iLowerStar) ≤ 𝒞 ∧
      ((𝒞.map R.jStar).map R.jLowerStar) ≤ 𝒞 ∧
      ((𝒞.map R.jStar).map R.jShriek) ≤ 𝒞) ∧
    (∀ C₀ : B, (𝒞.map R.jStar) (R.jStar.obj C₀) → 𝒞 C₀) :=
  ⟨⟨map_iLowerStar_map_iStar_le R 𝒞 h𝒜', map_iLowerStar_map_iShriek_le R 𝒞 h𝒜',
      map_jLowerStar_map_jStar_le R 𝒞 h𝒜', map_jShriek_map_jStar_le R 𝒞 h𝒜'⟩,
    fun _ hC₀ ↦ mem_of_jStar_mem_map_jStar R 𝒞 h𝒜' hC₀⟩

/-! ### Proposition 3.2 -/

private lemma jLowerStar_mem_of_mem_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) {Z : C}
    (hZ : (𝒞.map R.jStar) Z) : 𝒞 (R.jLowerStar.obj Z) :=
  map_jLowerStar_map_jStar_le R 𝒞 h𝒜' _ ((𝒞.map R.jStar).prop_map_obj R.jLowerStar hZ)

private lemma isClosedUnderKernels_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).IsClosedUnderKernels := by
  refine ⟨fun _ ⟨f'', k, hk, hM'', hN''⟩ ↦ ?_⟩
  have hjM : 𝒞 (R.jLowerStar.obj _) := jLowerStar_mem_of_mem_map_jStar R 𝒞 h𝒜' hM''
  have hjN : 𝒞 (R.jLowerStar.obj _) := jLowerStar_mem_of_mem_map_jStar R 𝒞 h𝒜' hN''
  have hKerC : 𝒞 (kernel (R.jLowerStar.map f'')) := 𝒞.prop_kernel _ hjM hjN
  let e := R.jStarCompJLowerStarIso
  have hNatHom : R.jStar.map (R.jLowerStar.map f'') ≫ e.hom.app _ = e.hom.app _ ≫ f'' :=
    e.hom.naturality f''
  have hLimMap : IsLimit (KernelFork.ofι (R.jStar.map (kernel.ι (R.jLowerStar.map f'')))
      (by rw [← R.jStar.map_comp, kernel.condition, R.jStar.map_zero])) :=
    KernelFork.mapIsLimit (KernelFork.ofι (kernel.ι (R.jLowerStar.map f''))
      (kernel.condition _)) (kernelIsKernel _) R.jStar
  let hLim' := isLimit_kernelFork_comp_iso hLimMap (e.app _) (e.app _) hNatHom
  have eIso : R.jStar.obj (kernel (R.jLowerStar.map f'')) ≅ k.pt :=
    IsLimit.conePointUniqueUpToIso hLim' hk
  exact ⟨kernel (R.jLowerStar.map f''), hKerC, ⟨eIso⟩⟩

private lemma isClosedUnderCokernels_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).IsClosedUnderCokernels := by
  refine ⟨fun _ ⟨f'', k, hk, hM'', hN''⟩ ↦ ?_⟩
  have hjM : 𝒞 (R.jLowerStar.obj _) := jLowerStar_mem_of_mem_map_jStar R 𝒞 h𝒜' hM''
  have hjN : 𝒞 (R.jLowerStar.obj _) := jLowerStar_mem_of_mem_map_jStar R 𝒞 h𝒜' hN''
  have hCokC : 𝒞 (cokernel (R.jLowerStar.map f'')) := 𝒞.prop_cokernel _ hjM hjN
  let e := R.jStarCompJLowerStarIso
  have hNatHom : R.jStar.map (R.jLowerStar.map f'') ≫ e.hom.app _ = e.hom.app _ ≫ f'' :=
    e.hom.naturality f''
  have hColimMap : IsColimit (CokernelCofork.ofπ (R.jStar.map (cokernel.π (R.jLowerStar.map f'')))
      (by rw [← R.jStar.map_comp, cokernel.condition, R.jStar.map_zero])) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ (cokernel.π (R.jLowerStar.map f''))
      (cokernel.condition _)) (cokernelIsCokernel _) R.jStar
  let hColim' := isColimit_cokernelCofork_iso_comp hColimMap (e.app _) (e.app _) hNatHom
  have eIso : R.jStar.obj (cokernel (R.jLowerStar.map f'')) ≅ k.pt :=
    IsColimit.coconePointUniqueUpToIso hColim' hk
  exact ⟨cokernel (R.jLowerStar.map f''), hCokC, ⟨eIso⟩⟩

private lemma isClosedUnderExtensions_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).IsClosedUnderExtensions := by
  refine ⟨fun {S} hS h₁ h₃ ↦ ?_⟩
  let f' := R.jLowerStar.map S.f
  have hMonoF : Mono S.f := hS.mono_f
  have hMonoF' : Mono f' := R.jLowerStar.map_mono S.f
  let Q := cokernel f'
  let SQ : ShortComplex B := ShortComplex.mk f' (cokernel.π f') (cokernel.condition f')
  have hSQ : SQ.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f')) hMonoF' inferInstance
  have hSQ' : (SQ.map R.jStar).ShortExact := hSQ.map_of_exact R.jStar
  let e := R.jStarCompJLowerStarIso
  have hNatHom : R.jStar.map f' ≫ e.hom.app S.X₂ = e.hom.app S.X₁ ≫ S.f :=
    e.hom.naturality S.f
  let hColimCok := isColimit_cokernelCofork_iso_comp hSQ'.gIsCokernel
    (e.app S.X₁) (e.app S.X₂) hNatHom
  have eQ : R.jStar.obj Q ≅ S.X₃ := IsColimit.coconePointUniqueUpToIso hColimCok hS.gIsCokernel
  have hjQ : (𝒞.map R.jStar) (R.jStar.obj Q) := (𝒞.map R.jStar).prop_of_iso eQ.symm h₃
  have hQ : 𝒞 Q := mem_of_jStar_mem_map_jStar R 𝒞 h𝒜' hjQ
  have hj₁ : 𝒞 (R.jLowerStar.obj S.X₁) := jLowerStar_mem_of_mem_map_jStar R 𝒞 h𝒜' h₁
  have hj₂ : 𝒞 (R.jLowerStar.obj S.X₂) := 𝒞.prop_X₂_of_shortExact hSQ hj₁ hQ
  exact ⟨R.jLowerStar.obj S.X₂, hj₂, ⟨e.app S.X₂⟩⟩

/-- **Proposition 3.2**: If `𝒞 ∈ wide_{i_*(A')} A`, then `j^*(𝒞) ∈ wide A''`. -/
theorem isWeakSerreClass_map_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).IsWeakSerreClass :=
  { toIsClosedUnderIsomorphisms := inferInstance
    toContainsZero :=
      ⟨0, isZero_zero _, ⟨0, 𝒞.prop_zero, ⟨(R.jStar.map_isZero (isZero_zero _)).isoZero⟩⟩⟩
    toIsClosedUnderKernels := isClosedUnderKernels_map_jStar R 𝒞 h𝒜'
    toIsClosedUnderCokernels := isClosedUnderCokernels_map_jStar R 𝒞 h𝒜'
    toIsClosedUnderExtensions := isClosedUnderExtensions_map_jStar R 𝒞 h𝒜' }

/-! ### Proposition 3.3 -/

/-- **Proposition 3.3(1)**: If `𝒲` is a wide subcategory of `C`, then `𝒲.inverseImage j^*` is
a wide subcategory of `B`. -/
theorem isWeakSerreClass_inverseImage_jStar (𝒲 : ObjectProperty C) [𝒲.IsWeakSerreClass] :
    (𝒲.inverseImage R.jStar).IsWeakSerreClass :=
  inferInstance

/-- **Proposition 3.3(2)**: For any wide subcategory `𝒲` of `C`, `i_*(A) ≤ 𝒲.inverseImage j^*`. -/
theorem map_iLowerStar_le_inverseImage_jStar (𝒲 : ObjectProperty C) [𝒲.IsWeakSerreClass] :
    (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒲.inverseImage R.jStar := by
  rintro X ⟨A₀, _, ⟨e⟩⟩
  exact 𝒲.prop_of_isZero ((R.isZero_jStar_iLowerStar A₀).of_iso (R.jStar.mapIso e.symm))

/-- **Proposition 3.3**: If `𝒲 ∈ wide A''`, then `𝒲.inverseImage j^* ∈ wide_{i_*(A')} A`. -/
theorem proposition33 (𝒲 : ObjectProperty C) [𝒲.IsWeakSerreClass] :
    (𝒲.inverseImage R.jStar).IsWeakSerreClass ∧
      (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒲.inverseImage R.jStar :=
  ⟨isWeakSerreClass_inverseImage_jStar R 𝒲, map_iLowerStar_le_inverseImage_jStar R 𝒲⟩

/-! ### Theorem 3.4 & Theorem 1.1(1) -/

/-- Left inverse identity for Theorem 3.4: `(𝒞.map j^*).inverseImage j^* = 𝒞` whenever `𝒞`
is wide and contains `i_*(A)`. -/
theorem inverseImage_jStar_map_jStar_eq (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).inverseImage R.jStar = 𝒞 := by
  ext M
  exact ⟨fun hM ↦ mem_of_jStar_mem_map_jStar R 𝒞 h𝒜' hM, fun hM ↦ 𝒞.prop_map_obj R.jStar hM⟩

/-- Right inverse identity for Theorem 3.4: `(𝒲.inverseImage j^*).map j^* = 𝒲` for every wide
subcategory `𝒲` of `C`. -/
theorem map_jStar_inverseImage_jStar_eq (𝒲 : ObjectProperty C) [𝒲.IsWeakSerreClass] :
    (𝒲.inverseImage R.jStar).map R.jStar = 𝒲 := by
  ext N
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    exact 𝒲.prop_of_iso e hM
  · intro hN
    have hjN : 𝒲 (R.jStar.obj (R.jLowerStar.obj N)) :=
      𝒲.prop_of_iso (R.jStarCompJLowerStarIso.app N).symm hN
    exact ⟨R.jLowerStar.obj N, hjN, ⟨R.jStarCompJLowerStarIso.app N⟩⟩

/-- **Theorem 3.4 & Theorem 1.1(1)**: Bijection between wide subcategories of `B` containing
`i_*(A)` and wide subcategories of `C`, given by `𝒞 ↦ 𝒞.map j^*` and `𝒲 ↦ 𝒲.inverseImage j^*`.
-/
@[expose]
noncomputable def wideSubcategoryContainingEquiv :
    WideSubcategoryContaining B ((⊤ : ObjectProperty A).map R.iLowerStar) ≃ WideSubcategory C where
  toFun 𝒞 :=
    let _ : 𝒞.1.IsWeakSerreClass := 𝒞.2.1
    ⟨𝒞.1.map R.jStar, isWeakSerreClass_map_jStar R 𝒞.1 𝒞.2.2⟩
  invFun 𝒲 :=
    let _ : 𝒲.1.IsWeakSerreClass := 𝒲.2
    ⟨𝒲.1.inverseImage R.jStar,
      ⟨isWeakSerreClass_inverseImage_jStar R 𝒲.1, map_iLowerStar_le_inverseImage_jStar R 𝒲.1⟩⟩
  left_inv 𝒞 := by
    let _ : 𝒞.1.IsWeakSerreClass := 𝒞.2.1
    exact Subtype.ext (inverseImage_jStar_map_jStar_eq R 𝒞.1 𝒞.2.2)
  right_inv 𝒲 := by
    let _ : 𝒲.1.IsWeakSerreClass := 𝒲.2
    exact Subtype.ext (map_jStar_inverseImage_jStar_eq R 𝒲.1)

@[simp]
theorem wideSubcategoryContainingEquiv_apply
    (𝒞 : WideSubcategoryContaining B ((⊤ : ObjectProperty A).map R.iLowerStar)) :
    (wideSubcategoryContainingEquiv R 𝒞).1 = 𝒞.1.map R.jStar := rfl

@[simp]
theorem wideSubcategoryContainingEquiv_symm_apply (𝒲 : WideSubcategory C) :
    ((wideSubcategoryContainingEquiv R).symm 𝒲).1 = 𝒲.1.inverseImage R.jStar := rfl

/-! ### Theorem 3.5 & Theorem 1.1(2) -/

private lemma iLowerStar_mem_of_mem_map_iStar (𝒞 : ObjectProperty B)
    (hClosed : (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞) {Z : A}
    (hZ : (𝒞.map R.iStar) Z) : 𝒞 (R.iLowerStar.obj Z) :=
  hClosed _ ((𝒞.map R.iStar).prop_map_obj R.iLowerStar hZ)

private lemma isClosedUnderKernels_map_iStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (hClosed : (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.iStar).IsClosedUnderKernels := by
  refine ⟨fun _ ⟨f', k, hk, hM', hN'⟩ ↦ ?_⟩
  have hiM : 𝒞 (R.iLowerStar.obj _) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed hM'
  have hiN : 𝒞 (R.iLowerStar.obj _) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed hN'
  have hkLim := KernelFork.mapIsLimit k hk R.iLowerStar
  have hKerC : 𝒞 (R.iLowerStar.obj k.pt) := 𝒞.prop_of_isLimit_kernelFork hkLim hiM hiN
  exact ⟨R.iLowerStar.obj k.pt, hKerC, ⟨R.iStarCompILowerStarIso.app k.pt⟩⟩

private lemma isClosedUnderCokernels_map_iStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (hClosed : (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.iStar).IsClosedUnderCokernels := by
  refine ⟨fun _ ⟨f', k, hk, hM', hN'⟩ ↦ ?_⟩
  have hiM : 𝒞 (R.iLowerStar.obj _) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed hM'
  have hiN : 𝒞 (R.iLowerStar.obj _) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed hN'
  have hkColim := CokernelCofork.mapIsColimit k hk R.iLowerStar
  have hCokC : 𝒞 (R.iLowerStar.obj k.pt) := 𝒞.prop_of_isColimit_cokernelCofork hkColim hiM hiN
  exact ⟨R.iLowerStar.obj k.pt, hCokC, ⟨R.iStarCompILowerStarIso.app k.pt⟩⟩

private lemma isClosedUnderExtensions_map_iStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (hClosed : (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.iStar).IsClosedUnderExtensions := by
  refine ⟨fun {S} hS h₁ h₃ ↦ ?_⟩
  have hi₁ : 𝒞 (R.iLowerStar.obj S.X₁) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed h₁
  have hi₃ : 𝒞 (R.iLowerStar.obj S.X₃) := iLowerStar_mem_of_mem_map_iStar R 𝒞 hClosed h₃
  have hSE : (S.map R.iLowerStar).ShortExact := hS.map_of_exact R.iLowerStar
  have hi₂ : 𝒞 (R.iLowerStar.obj S.X₂) := 𝒞.prop_X₂_of_shortExact hSE hi₁ hi₃
  exact ⟨R.iLowerStar.obj S.X₂, hi₂, ⟨R.iStarCompILowerStarIso.app S.X₂⟩⟩

/-- **Theorem 3.5 (`i^*` case)**: If `𝒞` is a wide subcategory of `B` satisfying `i_* i^*(𝒞) ≤ 𝒞`,
then `𝒞.map i^*` is a wide subcategory of `A`. -/
theorem isWeakSerreClass_map_iStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (hClosed : (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.iStar).IsWeakSerreClass :=
  { toIsClosedUnderIsomorphisms := inferInstance
    toContainsZero :=
      ⟨0, isZero_zero _, ⟨0, 𝒞.prop_zero, ⟨(R.iStar.map_isZero (isZero_zero _)).isoZero⟩⟩⟩
    toIsClosedUnderKernels := isClosedUnderKernels_map_iStar R 𝒞 hClosed
    toIsClosedUnderCokernels := isClosedUnderCokernels_map_iStar R 𝒞 hClosed
    toIsClosedUnderExtensions := isClosedUnderExtensions_map_iStar R 𝒞 hClosed }

/-- **Theorem 3.5 (`i^!` case)**: If `𝒞` is a wide subcategory of `B` satisfying `i_* i^!(𝒞) ≤ 𝒞`,
then `𝒞.map i^!` is a wide subcategory of `A`. -/
theorem isWeakSerreClass_map_iShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (hClosed : (𝒞.map R.iShriek).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.iShriek).IsWeakSerreClass := by
  have _ : 𝒞.op.IsWeakSerreClass := isWeakSerreClass_op 𝒞
  have hClosedOp : (𝒞.op.map R.op.iStar).map R.op.iLowerStar ≤ 𝒞.op := by
    rintro ⟨Y⟩ ⟨⟨Z⟩, ⟨⟨X⟩, hX, ⟨eXZ⟩⟩, ⟨eZY⟩⟩
    exact hClosed Y ⟨Z, ⟨X, hX, ⟨eXZ.unop.symm⟩⟩, ⟨eZY.unop.symm⟩⟩
  have _ : (𝒞.op.map R.op.iStar).IsWeakSerreClass :=
    isWeakSerreClass_map_iStar R.op 𝒞.op hClosedOp
  have hEq : (𝒞.op.map R.op.iStar).unop = 𝒞.map R.iShriek := by
    ext A₀
    constructor
    · rintro ⟨⟨X⟩, hX, ⟨e⟩⟩
      exact ⟨X, hX, ⟨e.unop.symm⟩⟩
    · rintro ⟨X, hX, ⟨e⟩⟩
      exact ⟨Opposite.op X, hX, ⟨e.op.symm⟩⟩
  rw [← hEq]
  exact isWeakSerreClass_unop (𝒞.op.map R.op.iStar)

/-- **Theorem 1.1**: Summary combining Theorem 3.4 (bijection `wide_{i_*(A')} A ≃ wide A''`)
and Theorem 3.5 (wideness of `i^*(𝒞)` and `i^!(𝒞)` under closure under `i_*`). -/
theorem theorem11 :
    Nonempty (WideSubcategoryContaining B ((⊤ : ObjectProperty A).map R.iLowerStar) ≃
      WideSubcategory C) ∧
    (∀ (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass],
      (𝒞.map R.iStar).map R.iLowerStar ≤ 𝒞 → (𝒞.map R.iStar).IsWeakSerreClass) ∧
    (∀ (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass],
      (𝒞.map R.iShriek).map R.iLowerStar ≤ 𝒞 → (𝒞.map R.iShriek).IsWeakSerreClass) :=
  ⟨⟨wideSubcategoryContainingEquiv R⟩,
    fun 𝒞 _ h ↦ isWeakSerreClass_map_iStar R 𝒞 h,
    fun 𝒞 _ h ↦ isWeakSerreClass_map_iShriek R 𝒞 h⟩

end Section3Main

end Papers.arxiv_1801_04410
