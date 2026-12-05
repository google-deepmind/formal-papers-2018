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

public import Papers.arxiv_1801_04410.QuiverA3Indecomposables

import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Exhaustive Classification of Indecomposables of `Q₃` (arXiv:1801.04410v3, Example 3.9)

This module proves that every indecomposable representation of `Q₃` (`1 ←α 2 →β 3`) over a field
`K` is isomorphic to one of the six representations `S₁, S₃, P₂, M₂₃, M₂₁, S₂`.

## Main declarations

* `exists_q3Indec_iso_of_indecomposable`: every indecomposable representation of `Q₃` is
  isomorphic to `q3Indec K i` for some `i : Fin 6`.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`494-499`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe u

/-! ### Exhaustive Classification of Indecomposable Representations of `Q₃` -/

section Classification

variable (K : Type u) [Field K]

private theorem isZero_q3_of_isZero_obj {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (h1 : IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex)))
    (h2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex)))
    (h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))) : IsZero X :=
  Functor.isZero X fun v ↦ by cases v <;> [exact h1; exact h2; exact h3]

private theorem eq_zero_or_eq_id_of_indecomposable_q3 {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    {p₁ : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v1 : Paths Q3Vertex)}
    {p₂ : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v2 : Paths Q3Vertex)}
    {p₃ : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v3 : Paths Q3Vertex)}
    (wα : X.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ X.map Q3Arrow.alphaPath)
    (wβ : X.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ X.map Q3Arrow.betaPath)
    (hp₁ : p₁ ≫ p₁ = p₁) (hp₂ : p₂ ≫ p₂ = p₂) (hp₃ : p₃ ≫ p₃ = p₃) :
    (p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) ∨ (p₁ = 𝟙 _ ∧ p₂ = 𝟙 _ ∧ p₃ = 𝟙 _) := by
  have hidem : q3Hom p₁ p₂ p₃ wα wβ ≫ q3Hom p₁ p₂ p₃ wα wβ = q3Hom p₁ p₂ p₃ wα wβ :=
    q3Rep_hom_ext
      ((NatTrans.comp_app _ _ _).trans (by rw [q3Hom_app_v1]; exact hp₁))
      ((NatTrans.comp_app _ _ _).trans (by rw [q3Hom_app_v2]; exact hp₂))
      ((NatTrans.comp_app _ _ _).trans (by rw [q3Hom_app_v3]; exact hp₃))
  rcases idempotent_eq_zero_or_id_of_indecomposable hind hidem with h | h
  · exact Or.inl
      ⟨(q3Hom_app_v1 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v1 : Paths Q3Vertex)) h).trans
            (NatTrans.app_zero _)),
        (q3Hom_app_v2 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v2 : Paths Q3Vertex)) h).trans
            (NatTrans.app_zero _)),
        (q3Hom_app_v3 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v3 : Paths Q3Vertex)) h).trans
            (NatTrans.app_zero _))⟩
  · exact Or.inr
      ⟨(q3Hom_app_v1 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v1 : Paths Q3Vertex)) h).trans
            (NatTrans.id_app _ _)),
        (q3Hom_app_v2 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v2 : Paths Q3Vertex)) h).trans
            (NatTrans.id_app _ _)),
        (q3Hom_app_v3 p₁ p₂ p₃ wα wβ).symm.trans
          ((congrArg (fun e : X ⟶ X ↦ e.app (Q3Vertex.v3 : Paths Q3Vertex)) h).trans
            (NatTrans.id_app _ _))⟩

private theorem finrank_eq_one_of_trivial_idem (M : ModuleCat.{u} K) (hM : ¬ IsZero M)
    (h : ∀ pr : ↥M →ₗ[K] ↥M, pr ∘ₗ pr = pr → pr = 0 ∨ pr = LinearMap.id) :
    Module.finrank K M = 1 := by
  have hnt : Nontrivial ↥M :=
    not_subsingleton_iff_nontrivial.mp fun hs ↦ hM (ModuleCat.isZero_iff_subsingleton.mpr hs)
  rw [← isSimpleModule_iff_finrank_eq_one, isSimpleModule_iff]
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨C, hC⟩ := W.exists_isCompl
  rcases h (W.projection C hC) (Submodule.isIdempotentElem_projection hC) with h0 | h1
  · exact Or.inl (by rw [← Submodule.range_projection hC, h0, LinearMap.range_zero])
  · exact Or.inr (by rw [← Submodule.range_projection hC, h1, LinearMap.range_id])

private noncomputable def isoOfFinrankEqOneQ3 {M N : ModuleCat.{u} K}
    (hM : Module.finrank K M = 1) (hN : Module.finrank K N = 1) : M ≅ N :=
  have : Module.Finite K (M : Type u) := Module.finite_of_finrank_eq_succ hM
  have : Module.Finite K (N : Type u) := Module.finite_of_finrank_eq_succ hN
  (LinearEquiv.ofFinrankEq (M : Type u) (N : Type u) (hM.trans hN.symm)).toModuleIso

private theorem isIso_alpha_of_not_isZero {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    (h1 : ¬ IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex)))
    (h2 : ¬ IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) :
    IsIso (X.map Q3Arrow.alphaPath) := by
  have hSurj : LinearMap.range (X.map Q3Arrow.alphaPath).hom = ⊤ := by
    obtain ⟨D, hD⟩ := (LinearMap.range (X.map Q3Arrow.alphaPath).hom).exists_isCompl
    let pr := ModuleCat.ofHom
      (D.projection (LinearMap.range (X.map Q3Arrow.alphaPath).hom) hD.symm)
    have hwα : X.map Q3Arrow.alphaPath ≫ pr =
        (0 : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v2 : Paths Q3Vertex)) ≫
          X.map Q3Arrow.alphaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp [pr, Submodule.projection_apply_of_mem_right hD.symm (LinearMap.mem_range_self _ x)]
    have hwβ : X.map Q3Arrow.betaPath ≫
        (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v3 : Paths Q3Vertex)) =
        0 ≫ X.map Q3Arrow.betaPath := by simp
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hD.symm))
        zero_comp zero_comp with ⟨h0, -⟩ | ⟨-, h0, -⟩
    · have hpr : D.projection (LinearMap.range (X.map Q3Arrow.alphaPath).hom) hD.symm = 0 := by
        simpa [pr] using congrArg ModuleCat.Hom.hom h0
      have hk := Submodule.ker_projection hD.symm
      rw [hpr, LinearMap.ker_zero] at hk
      exact hk.symm
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h0.symm) h2
  have hKerInt : LinearMap.ker (X.map Q3Arrow.alphaPath).hom ⊓
      LinearMap.ker (X.map Q3Arrow.betaPath).hom = ⊥ := by
    let L := LinearMap.ker (X.map Q3Arrow.alphaPath).hom ⊓
      LinearMap.ker (X.map Q3Arrow.betaPath).hom
    obtain ⟨C, hC⟩ := L.exists_isCompl
    let pr := ModuleCat.ofHom (L.projection C hC)
    have hwα : X.map Q3Arrow.alphaPath ≫ (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶
          X.obj (Q3Vertex.v1 : Paths Q3Vertex)) = pr ≫ X.map Q3Arrow.alphaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : L.projection C hC x ∈ LinearMap.ker (X.map Q3Arrow.alphaPath).hom :=
        (Submodule.projection_apply_mem hC x).1
      simpa [pr] using (LinearMap.mem_ker.mp hmem).symm
    have hwβ : X.map Q3Arrow.betaPath ≫ (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶
          X.obj (Q3Vertex.v3 : Paths Q3Vertex)) = pr ≫ X.map Q3Arrow.betaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : L.projection C hC x ∈ LinearMap.ker (X.map Q3Arrow.betaPath).hom :=
        (Submodule.projection_apply_mem hC x).2
      simpa [pr] using (LinearMap.mem_ker.mp hmem).symm
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hC)) zero_comp with
      ⟨-, h0, -⟩ | ⟨h1id, -⟩
    · have hpr : L.projection C hC = 0 := by simpa [pr] using congrArg ModuleCat.Hom.hom h0
      change L = ⊥
      rw [← Submodule.range_projection hC, hpr, LinearMap.range_zero]
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h1id.symm) h1
  have hKer : LinearMap.ker (X.map Q3Arrow.alphaPath).hom = ⊥ := by
    let M := LinearMap.ker (X.map Q3Arrow.alphaPath).hom
    let Kβ := LinearMap.ker (X.map Q3Arrow.betaPath).hom
    obtain ⟨C₀, hC₀⟩ := (M ⊔ Kβ).exists_isCompl
    let C := Kβ ⊔ C₀
    have hMC : IsCompl M C := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rw [eq_bot_iff]
        intro x ⟨hxM, hxC⟩
        obtain ⟨k, hk, c₀, hc₀, rfl⟩ := Submodule.mem_sup.mp hxC
        have hc0_in : c₀ ∈ (M ⊔ Kβ) ⊓ C₀ := by
          refine ⟨?_, hc₀⟩
          have hsub : k + c₀ - k ∈ M ⊔ Kβ :=
            Submodule.sub_mem _ (Submodule.mem_sup_left hxM) (Submodule.mem_sup_right hk)
          simpa using hsub
        rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hc0_in
        subst hc0_in
        have hkM : k ∈ M ⊓ Kβ := ⟨by simpa using hxM, hk⟩
        rw [hKerInt, Submodule.mem_bot] at hkM
        rw [hkM, add_zero]
        exact Submodule.zero_mem _
      · calc M ⊔ C = (M ⊔ Kβ) ⊔ C₀ := (sup_assoc _ _ _).symm
          _ = ⊤ := hC₀.sup_eq_top
    let βL := (X.map Q3Arrow.betaPath).hom
    let Mβ := M.map βL
    let Cβ := C.map βL
    obtain ⟨D₃, hD₃⟩ := (Mβ ⊔ Cβ).exists_isCompl
    let E₃ := Cβ ⊔ D₃
    have hME : IsCompl Mβ E₃ := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rw [eq_bot_iff]
        intro y ⟨hyM, hyE⟩
        obtain ⟨c₁, hc₁, d, hd, rfl⟩ := Submodule.mem_sup.mp hyE
        have hd_in : d ∈ (Mβ ⊔ Cβ) ⊓ D₃ := by
          refine ⟨?_, hd⟩
          have hsub : c₁ + d - c₁ ∈ Mβ ⊔ Cβ :=
            Submodule.sub_mem _ (Submodule.mem_sup_left hyM) (Submodule.mem_sup_right hc₁)
          simpa using hsub
        rw [hD₃.inf_eq_bot, Submodule.mem_bot] at hd_in
        subst hd_in
        rw [add_zero] at hyM
        obtain ⟨m, hm, hm_eq⟩ := Submodule.mem_map.mp hyM
        obtain ⟨c, hc, hc_eq⟩ := Submodule.mem_map.mp hc₁
        have hmKβ : m - c ∈ Kβ := by
          change βL (m - c) = 0
          rw [map_sub, hm_eq, hc_eq, sub_self]
        have hmC : m ∈ C := by
          have : m = (m - c) + c := (sub_add_cancel m c).symm
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hmKβ) hc
        have hmbot : m ∈ M ⊓ C := ⟨hm, hmC⟩
        rw [hMC.inf_eq_bot, Submodule.mem_bot] at hmbot
        rw [add_zero, ← hm_eq, hmbot, map_zero]
        exact Submodule.zero_mem _
      · calc Mβ ⊔ E₃ = (Mβ ⊔ Cβ) ⊔ D₃ := (sup_assoc _ _ _).symm
          _ = ⊤ := hD₃.sup_eq_top
    let p₂ := ModuleCat.ofHom (M.projection C hMC)
    let p₃ := ModuleCat.ofHom (Mβ.projection E₃ hME)
    have hwα : X.map Q3Arrow.alphaPath ≫
        (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v1 : Paths Q3Vertex)) =
        p₂ ≫ X.map Q3Arrow.alphaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : M.projection C hMC x ∈ M := Submodule.projection_apply_mem hMC x
      simpa [p₂] using (LinearMap.mem_ker.mp hmem).symm
    have hwβ : X.map Q3Arrow.betaPath ≫ p₃ = p₂ ≫ X.map Q3Arrow.betaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hx : x ∈ M ⊔ C := hMC.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨m, hm, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      have hp₂_m : M.projection C hMC m = m :=
        Submodule.projection_apply_of_mem_left hMC hm
      have hp₂_c : M.projection C hMC c = 0 :=
        Submodule.projection_apply_of_mem_right hMC hc
      have hmβ : βL m ∈ Mβ := Submodule.mem_map_of_mem hm
      have hcβ : βL c ∈ E₃ := Submodule.mem_sup_left (Submodule.mem_map_of_mem hc)
      change Mβ.projection E₃ hME (βL (m + c)) = βL (M.projection C hMC (m + c))
      rw [map_add, map_add, map_add, hp₂_m, hp₂_c, add_zero,
        Submodule.projection_apply_of_mem_left hME hmβ,
        Submodule.projection_apply_of_mem_right hME hcβ, add_zero]
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hMC))
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hME)) with
      ⟨-, h0, -⟩ | ⟨h1id, -⟩
    · have hpr : M.projection C hMC = 0 := by simpa [p₂] using congrArg ModuleCat.Hom.hom h0
      change M = ⊥
      rw [← Submodule.range_projection hMC, hpr, LinearMap.range_zero]
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h1id.symm) h1
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨LinearMap.ker_eq_bot.mp hKer, LinearMap.range_eq_top.mp hSurj⟩

private theorem isIso_beta_of_not_isZero {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    (h2 : ¬ IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex)))
    (h3 : ¬ IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))) :
    IsIso (X.map Q3Arrow.betaPath) := by
  have hSurj : LinearMap.range (X.map Q3Arrow.betaPath).hom = ⊤ := by
    obtain ⟨D, hD⟩ := (LinearMap.range (X.map Q3Arrow.betaPath).hom).exists_isCompl
    let pr := ModuleCat.ofHom
      (D.projection (LinearMap.range (X.map Q3Arrow.betaPath).hom) hD.symm)
    have hwα : X.map Q3Arrow.alphaPath ≫
        (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v1 : Paths Q3Vertex)) =
        0 ≫ X.map Q3Arrow.alphaPath := by simp
    have hwβ : X.map Q3Arrow.betaPath ≫ pr =
        (0 : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v2 : Paths Q3Vertex)) ≫
          X.map Q3Arrow.betaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp [pr, Submodule.projection_apply_of_mem_right hD.symm (LinearMap.mem_range_self _ x)]
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp zero_comp
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hD.symm)) with
      ⟨-, -, h0⟩ | ⟨-, h0, -⟩
    · have hpr : D.projection (LinearMap.range (X.map Q3Arrow.betaPath).hom) hD.symm = 0 := by
        simpa [pr] using congrArg ModuleCat.Hom.hom h0
      have hk := Submodule.ker_projection hD.symm
      rw [hpr, LinearMap.ker_zero] at hk
      exact hk.symm
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h0.symm) h2
  have hKerInt : LinearMap.ker (X.map Q3Arrow.alphaPath).hom ⊓
      LinearMap.ker (X.map Q3Arrow.betaPath).hom = ⊥ := by
    let L := LinearMap.ker (X.map Q3Arrow.alphaPath).hom ⊓
      LinearMap.ker (X.map Q3Arrow.betaPath).hom
    obtain ⟨C, hC⟩ := L.exists_isCompl
    let pr := ModuleCat.ofHom (L.projection C hC)
    have hwα : X.map Q3Arrow.alphaPath ≫ (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶
          X.obj (Q3Vertex.v1 : Paths Q3Vertex)) = pr ≫ X.map Q3Arrow.alphaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : L.projection C hC x ∈ LinearMap.ker (X.map Q3Arrow.alphaPath).hom :=
        (Submodule.projection_apply_mem hC x).1
      simpa [pr] using (LinearMap.mem_ker.mp hmem).symm
    have hwβ : X.map Q3Arrow.betaPath ≫ (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶
          X.obj (Q3Vertex.v3 : Paths Q3Vertex)) = pr ≫ X.map Q3Arrow.betaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : L.projection C hC x ∈ LinearMap.ker (X.map Q3Arrow.betaPath).hom :=
        (Submodule.projection_apply_mem hC x).2
      simpa [pr] using (LinearMap.mem_ker.mp hmem).symm
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hC)) zero_comp with
      ⟨-, h0, -⟩ | ⟨-, -, h3id⟩
    · have hpr : L.projection C hC = 0 := by simpa [pr] using congrArg ModuleCat.Hom.hom h0
      change L = ⊥
      rw [← Submodule.range_projection hC, hpr, LinearMap.range_zero]
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h3id.symm) h3
  have hKer : LinearMap.ker (X.map Q3Arrow.betaPath).hom = ⊥ := by
    let M := LinearMap.ker (X.map Q3Arrow.betaPath).hom
    let Kα := LinearMap.ker (X.map Q3Arrow.alphaPath).hom
    obtain ⟨C₀, hC₀⟩ := (M ⊔ Kα).exists_isCompl
    let C := Kα ⊔ C₀
    have hMC : IsCompl M C := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rw [eq_bot_iff]
        intro x ⟨hxM, hxC⟩
        obtain ⟨k, hk, c₀, hc₀, rfl⟩ := Submodule.mem_sup.mp hxC
        have hc0_in : c₀ ∈ (M ⊔ Kα) ⊓ C₀ := by
          refine ⟨?_, hc₀⟩
          have hsub : k + c₀ - k ∈ M ⊔ Kα :=
            Submodule.sub_mem _ (Submodule.mem_sup_left hxM) (Submodule.mem_sup_right hk)
          simpa using hsub
        rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hc0_in
        subst hc0_in
        have hkM : k ∈ Kα ⊓ M := ⟨hk, by simpa using hxM⟩
        rw [hKerInt, Submodule.mem_bot] at hkM
        rw [hkM, add_zero]
        exact Submodule.zero_mem _
      · calc M ⊔ C = (M ⊔ Kα) ⊔ C₀ := (sup_assoc _ _ _).symm
          _ = ⊤ := hC₀.sup_eq_top
    let αL := (X.map Q3Arrow.alphaPath).hom
    let Mα := M.map αL
    let Cα := C.map αL
    obtain ⟨D₁, hD₁⟩ := (Mα ⊔ Cα).exists_isCompl
    let E₁ := Cα ⊔ D₁
    have hME : IsCompl Mα E₁ := by
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rw [eq_bot_iff]
        intro y ⟨hyM, hyE⟩
        obtain ⟨c₁, hc₁, d, hd, rfl⟩ := Submodule.mem_sup.mp hyE
        have hd_in : d ∈ (Mα ⊔ Cα) ⊓ D₁ := by
          refine ⟨?_, hd⟩
          have hsub : c₁ + d - c₁ ∈ Mα ⊔ Cα :=
            Submodule.sub_mem _ (Submodule.mem_sup_left hyM) (Submodule.mem_sup_right hc₁)
          simpa using hsub
        rw [hD₁.inf_eq_bot, Submodule.mem_bot] at hd_in
        subst hd_in
        rw [add_zero] at hyM
        obtain ⟨m, hm, hm_eq⟩ := Submodule.mem_map.mp hyM
        obtain ⟨c, hc, hc_eq⟩ := Submodule.mem_map.mp hc₁
        have hmKα : m - c ∈ Kα := by
          change αL (m - c) = 0
          rw [map_sub, hm_eq, hc_eq, sub_self]
        have hmC : m ∈ C := by
          have : m = (m - c) + c := (sub_add_cancel m c).symm
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hmKα) hc
        have hmbot : m ∈ M ⊓ C := ⟨hm, hmC⟩
        rw [hMC.inf_eq_bot, Submodule.mem_bot] at hmbot
        rw [add_zero, ← hm_eq, hmbot, map_zero]
        exact Submodule.zero_mem _
      · calc Mα ⊔ E₁ = (Mα ⊔ Cα) ⊔ D₁ := (sup_assoc _ _ _).symm
          _ = ⊤ := hD₁.sup_eq_top
    let p₂ := ModuleCat.ofHom (M.projection C hMC)
    let p₁ := ModuleCat.ofHom (Mα.projection E₁ hME)
    have hwα : X.map Q3Arrow.alphaPath ≫ p₁ = p₂ ≫ X.map Q3Arrow.alphaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hx : x ∈ M ⊔ C := hMC.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨m, hm, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      have hp₂_m : M.projection C hMC m = m :=
        Submodule.projection_apply_of_mem_left hMC hm
      have hp₂_c : M.projection C hMC c = 0 :=
        Submodule.projection_apply_of_mem_right hMC hc
      have hmα : αL m ∈ Mα := Submodule.mem_map_of_mem hm
      have hcα : αL c ∈ E₁ := Submodule.mem_sup_left (Submodule.mem_map_of_mem hc)
      change Mα.projection E₁ hME (αL (m + c)) = αL (M.projection C hMC (m + c))
      rw [map_add, map_add, map_add, hp₂_m, hp₂_c, add_zero,
        Submodule.projection_apply_of_mem_left hME hmα,
        Submodule.projection_apply_of_mem_right hME hcα, add_zero]
    have hwβ : X.map Q3Arrow.betaPath ≫
        (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v3 : Paths Q3Vertex)) =
        p₂ ≫ X.map Q3Arrow.betaPath := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : M.projection C hMC x ∈ M := Submodule.projection_apply_mem hMC x
      simpa [p₂] using (LinearMap.mem_ker.mp hmem).symm
    rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hME))
        (ModuleCat.hom_ext (Submodule.isIdempotentElem_projection hMC)) zero_comp with
      ⟨-, h0, -⟩ | ⟨-, -, h3id⟩
    · have hpr : M.projection C hMC = 0 := by simpa [p₂] using congrArg ModuleCat.Hom.hom h0
      change M = ⊥
      rw [← Submodule.range_projection hMC, hpr, LinearMap.range_zero]
    · exact absurd ((IsZero.iff_id_eq_zero _).mpr h3id.symm) h3
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨LinearMap.ker_eq_bot.mp hKer, LinearMap.range_eq_top.mp hSurj⟩

private theorem finrank_v1_eq_one_of_isZero_v2 {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    (h1 : ¬ IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex)))
    (h2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) :
    Module.finrank K (X.obj (Q3Vertex.v1 : Paths Q3Vertex)) = 1 := by
  refine finrank_eq_one_of_trivial_idem K _ h1 fun pr hpr ↦ ?_
  have hwα : X.map Q3Arrow.alphaPath ≫ ModuleCat.ofHom pr =
      (0 : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v2 : Paths Q3Vertex)) ≫
        X.map Q3Arrow.alphaPath := h2.eq_of_src _ _
  have hwβ : X.map Q3Arrow.betaPath ≫
      (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v3 : Paths Q3Vertex)) =
      0 ≫ X.map Q3Arrow.betaPath := h2.eq_of_src _ _
  rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ
      (ModuleCat.hom_ext hpr) zero_comp zero_comp with ⟨h0, -⟩ | ⟨h1id, -⟩
  · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
  · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h1id)

private theorem finrank_v3_eq_one_of_isZero_v2 {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    (h3 : ¬ IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex)))
    (h2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) :
    Module.finrank K (X.obj (Q3Vertex.v3 : Paths Q3Vertex)) = 1 := by
  refine finrank_eq_one_of_trivial_idem K _ h3 fun pr hpr ↦ ?_
  have hwα : X.map Q3Arrow.alphaPath ≫
      (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v1 : Paths Q3Vertex)) =
      0 ≫ X.map Q3Arrow.alphaPath := h2.eq_of_src _ _
  have hwβ : X.map Q3Arrow.betaPath ≫ ModuleCat.ofHom pr =
      (0 : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ⟶ X.obj (Q3Vertex.v2 : Paths Q3Vertex)) ≫
        X.map Q3Arrow.betaPath := h2.eq_of_src _ _
  rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ
      zero_comp zero_comp (ModuleCat.hom_ext hpr) with ⟨-, -, h0⟩ | ⟨-, -, h3id⟩
  · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
  · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h3id)

private theorem finrank_v2_eq_one_of_not_isZero {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hind : Indecomposable X)
    (h2 : ¬ IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) :
    Module.finrank K (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) = 1 := by
  refine finrank_eq_one_of_trivial_idem K _ h2 fun pr hpr ↦ ?_
  have hpr2 : ModuleCat.ofHom pr ≫ ModuleCat.ofHom pr = ModuleCat.ofHom pr := ModuleCat.hom_ext hpr
  by_cases h1 : IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex))
  · by_cases h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
    · have hwα : X.map Q3Arrow.alphaPath ≫ (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶
            X.obj (Q3Vertex.v1 : Paths Q3Vertex)) = ModuleCat.ofHom pr ≫ X.map Q3Arrow.alphaPath :=
        h1.eq_of_tgt _ _
      have hwβ : X.map Q3Arrow.betaPath ≫ (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶
            X.obj (Q3Vertex.v3 : Paths Q3Vertex)) = ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath :=
        h3.eq_of_tgt _ _
      rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp hpr2 zero_comp with
        ⟨-, h0, -⟩ | ⟨-, h1id, -⟩
      · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
      · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h1id)
    · have : IsIso (X.map Q3Arrow.betaPath) := isIso_beta_of_not_isZero K hind h2 h3
      let p₃ := inv (X.map Q3Arrow.betaPath) ≫ ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath
      have hwα : X.map Q3Arrow.alphaPath ≫ (0 : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ⟶
            X.obj (Q3Vertex.v1 : Paths Q3Vertex)) = ModuleCat.ofHom pr ≫ X.map Q3Arrow.alphaPath :=
        h1.eq_of_tgt _ _
      have hwβ : X.map Q3Arrow.betaPath ≫ p₃ = ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath := by
        simp [p₃]
      have hp₃ : p₃ ≫ p₃ = p₃ := by
        calc p₃ ≫ p₃ = inv (X.map Q3Arrow.betaPath) ≫ ModuleCat.ofHom pr ≫
              (X.map Q3Arrow.betaPath ≫ inv (X.map Q3Arrow.betaPath)) ≫
              ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath := by simp only [p₃, Category.assoc]
          _ = inv (X.map Q3Arrow.betaPath) ≫
              (ModuleCat.ofHom pr ≫ ModuleCat.ofHom pr) ≫ X.map Q3Arrow.betaPath := by
            simp only [IsIso.hom_inv_id, Category.id_comp, Category.assoc]
          _ = p₃ := by rw [hpr2]
      rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ zero_comp hpr2 hp₃ with
        ⟨-, h0, -⟩ | ⟨-, h1id, -⟩
      · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
      · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h1id)
  · have : IsIso (X.map Q3Arrow.alphaPath) := isIso_alpha_of_not_isZero K hind h1 h2
    let p₁ := inv (X.map Q3Arrow.alphaPath) ≫ ModuleCat.ofHom pr ≫ X.map Q3Arrow.alphaPath
    have hwα : X.map Q3Arrow.alphaPath ≫ p₁ = ModuleCat.ofHom pr ≫ X.map Q3Arrow.alphaPath := by
      simp [p₁]
    have hp₁ : p₁ ≫ p₁ = p₁ := by
      calc p₁ ≫ p₁ = inv (X.map Q3Arrow.alphaPath) ≫ ModuleCat.ofHom pr ≫
            (X.map Q3Arrow.alphaPath ≫ inv (X.map Q3Arrow.alphaPath)) ≫
            ModuleCat.ofHom pr ≫ X.map Q3Arrow.alphaPath := by simp only [p₁, Category.assoc]
        _ = inv (X.map Q3Arrow.alphaPath) ≫
            (ModuleCat.ofHom pr ≫ ModuleCat.ofHom pr) ≫ X.map Q3Arrow.alphaPath := by
          simp only [IsIso.hom_inv_id, Category.id_comp, Category.assoc]
        _ = p₁ := by rw [hpr2]
    by_cases h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
    · have hwβ : X.map Q3Arrow.betaPath ≫ (0 : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ⟶
            X.obj (Q3Vertex.v3 : Paths Q3Vertex)) = ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath :=
        h3.eq_of_tgt _ _
      rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ hp₁ hpr2 zero_comp with
        ⟨-, h0, -⟩ | ⟨-, h1id, -⟩
      · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
      · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h1id)
    · have : IsIso (X.map Q3Arrow.betaPath) := isIso_beta_of_not_isZero K hind h2 h3
      let p₃ := inv (X.map Q3Arrow.betaPath) ≫ ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath
      have hwβ : X.map Q3Arrow.betaPath ≫ p₃ = ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath := by
        simp [p₃]
      have hp₃ : p₃ ≫ p₃ = p₃ := by
        calc p₃ ≫ p₃ = inv (X.map Q3Arrow.betaPath) ≫ ModuleCat.ofHom pr ≫
              (X.map Q3Arrow.betaPath ≫ inv (X.map Q3Arrow.betaPath)) ≫
              ModuleCat.ofHom pr ≫ X.map Q3Arrow.betaPath := by simp only [p₃, Category.assoc]
          _ = inv (X.map Q3Arrow.betaPath) ≫
              (ModuleCat.ofHom pr ≫ ModuleCat.ofHom pr) ≫ X.map Q3Arrow.betaPath := by
            simp only [IsIso.hom_inv_id, Category.id_comp, Category.assoc]
          _ = p₃ := by rw [hpr2]
      rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind hwα hwβ hp₁ hpr2 hp₃ with
        ⟨-, h0, -⟩ | ⟨-, h1id, -⟩
      · exact Or.inl (by simpa using congrArg ModuleCat.Hom.hom h0)
      · exact Or.inr (by simpa using congrArg ModuleCat.Hom.hom h1id)

/-- **Exhaustive classification of indecomposables of `Q₃`**: every indecomposable representation
of `1 ← 2 → 3` is isomorphic to one of `S₁, S₃, P₂, M₂₃, M₂₁, S₂` (`main.tex:494-499`). -/
theorem exists_q3Indec_iso_of_indecomposable (X : QuiverRep.{u, 0, 0, u} K Q3Vertex)
    (hind : Indecomposable X) : ∃ i : Fin 6, Nonempty (X ≅ q3Indec K i) := by
  by_cases h2 : IsZero (X.obj (Q3Vertex.v2 : Paths Q3Vertex))
  · by_cases h1 : IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex))
    · by_cases h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
      · exact absurd (isZero_q3_of_isZero_obj K h1 h2 h3) hind.1
      · have e₃ : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ≅
            (q3S3 K).obj (Q3Vertex.v3 : Paths Q3Vertex) :=
          isoOfFinrankEqOneQ3 K (finrank_v3_eq_one_of_isZero_v2 K hind h3 h2)
            (by change Module.finrank K ((simpleRep K Q3Vertex .v3).obj .v3) = 1
                rw [simpleRep_obj_self]; exact Module.finrank_self K)
        have iso : X ≅ q3S3 K :=
          q3Iso (h1.iso (isZero_simpleRep_obj (by decide)))
            (h2.iso (isZero_simpleRep_obj (by decide))) e₃
            (h2.eq_of_src _ _) (h2.eq_of_src _ _)
        exact ⟨1, ⟨iso⟩⟩
    · have h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex)) := by
        by_contra h3
        rcases eq_zero_or_eq_id_of_indecomposable_q3 K hind
            (h2.eq_of_src _ _) (h2.eq_of_src _ _) (Category.id_comp _) zero_comp zero_comp with
          ⟨h1z, -⟩ | ⟨_, _, h3id⟩
        · exact h1 ((IsZero.iff_id_eq_zero _).mpr h1z)
        · exact h3 ((IsZero.iff_id_eq_zero _).mpr h3id.symm)
      have e₁ : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ≅
            (q3S1 K).obj (Q3Vertex.v1 : Paths Q3Vertex) :=
          isoOfFinrankEqOneQ3 K (finrank_v1_eq_one_of_isZero_v2 K hind h1 h2)
            (by change Module.finrank K ((simpleRep K Q3Vertex .v1).obj .v1) = 1
                rw [simpleRep_obj_self]; exact Module.finrank_self K)
      have iso : X ≅ q3S1 K :=
        q3Iso e₁ (h2.iso (isZero_simpleRep_obj (by decide)))
          (h3.iso (isZero_simpleRep_obj (by decide)))
          (h2.eq_of_src _ _) (h2.eq_of_src _ _)
      exact ⟨0, ⟨iso⟩⟩
  · have hf2 : Module.finrank K (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) = 1 :=
      finrank_v2_eq_one_of_not_isZero K hind h2
    let e₂ : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ≅ K0 K :=
      isoOfFinrankEqOneQ3 K hf2 (Module.finrank_self K)
    by_cases h1 : IsZero (X.obj (Q3Vertex.v1 : Paths Q3Vertex))
    · by_cases h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
      · have e₂' : X.obj (Q3Vertex.v2 : Paths Q3Vertex) ≅
            (q3S2 K).obj (Q3Vertex.v2 : Paths Q3Vertex) :=
          isoOfFinrankEqOneQ3 K hf2
            (by change Module.finrank K ((simpleRep K Q3Vertex .v2).obj .v2) = 1
                rw [simpleRep_obj_self]; exact Module.finrank_self K)
        have iso : X ≅ q3S2 K :=
          q3Iso (h1.iso (isZero_simpleRep_obj (by decide))) e₂'
            (h3.iso (isZero_simpleRep_obj (by decide)))
            ((isZero_simpleRep_obj (by decide)).eq_of_tgt _ _)
            ((isZero_simpleRep_obj (by decide)).eq_of_tgt _ _)
        exact ⟨5, ⟨iso⟩⟩
      · have : IsIso (X.map Q3Arrow.betaPath) := isIso_beta_of_not_isZero K hind h2 h3
        let e₃ : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ≅ K0 K :=
          (asIso (X.map Q3Arrow.betaPath)).symm ≪≫ e₂
        have iso : X ≅ q3M23 K := q3Iso (h1.iso (isZero_zero _)) e₂ e₃
          ((isZero_zero _).eq_of_tgt _ _) (by simp [e₃])
        exact ⟨3, ⟨iso⟩⟩
    · have : IsIso (X.map Q3Arrow.alphaPath) := isIso_alpha_of_not_isZero K hind h1 h2
      let e₁ : X.obj (Q3Vertex.v1 : Paths Q3Vertex) ≅ K0 K :=
        (asIso (X.map Q3Arrow.alphaPath)).symm ≪≫ e₂
      by_cases h3 : IsZero (X.obj (Q3Vertex.v3 : Paths Q3Vertex))
      · have iso : X ≅ q3M21 K := q3Iso e₁ e₂ (h3.iso (isZero_zero _))
          (by simp [e₁]) ((isZero_zero _).eq_of_tgt _ _)
        exact ⟨4, ⟨iso⟩⟩
      · have : IsIso (X.map Q3Arrow.betaPath) := isIso_beta_of_not_isZero K hind h2 h3
        let e₃ : X.obj (Q3Vertex.v3 : Paths Q3Vertex) ≅ K0 K :=
          (asIso (X.map Q3Arrow.betaPath)).symm ≪≫ e₂
        have iso : X ≅ q3P2 K := q3Iso e₁ e₂ e₃ (by simp [e₁]) (by simp [e₃])
        exact ⟨2, ⟨iso⟩⟩

end Classification

end Papers.arxiv_1801_04410
