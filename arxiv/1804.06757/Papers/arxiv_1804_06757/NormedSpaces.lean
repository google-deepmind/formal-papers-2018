module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "McShane-Whitney extensions
   in constructive analysis", arXiv:1804.06757 (v5), https://arxiv.org/abs/1804.06757, DOI:
   https://doi.org/10.23638/LMCS-16(1:18)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_1804_06757.ExtensionProperties

/-!
# McShane-Whitney Pairs, Convexity, and Sublinear Extensions in Normed Spaces

Formalization of Subsection 3.1 (`\label{S:norm}`, `\label{s:normpairs}`, lines 1315--1545) of
Iosif Petrakis, *"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`),
proved under standard Lean axioms: open-interval and unit-interval characterizations of convex
sets, subtype convexity and concavity with exact equivalences to `ConvexOn` and `ConcaveOn`,
sublinear and superlinear functionals and their equivalence with `IsSublinear`, preservation of
convexity and concavity under upper and lower McShane--Whitney extensions, subadditivity,
superadditivity, positive homogeneity, and negative-scalar duality of McShane--Whitney extensions
of Lipschitz linear functionals on subspaces, optimal Lipschitz constant `1` of the norm and of
the canonical linear coordinate functional on `[-1, 1] • x₀` and on `ℝ ∙ x₀`, and the Lipschitz
Hahn--Banach corollary with a concrete multi-dimensional non-vacuity check on
`EuclideanSpace ℝ (Fin 2)`.

## Source correspondence (`Papers.arxiv_1804_06757`)

* `\label{def: convex}` (Def. 3.1, lines 1327--1340) — `convex_iff_openInterval`,
  `convex_iff_unitInterval`, `IsSubtypeConvex`, `IsSubtypeConcave`, `isSubtypeConcave_iff_neg`,
  `isSubtypeConvex_iff_neg`, `convexOn_iff_isSubtypeConvex_domRestrict`,
  `concaveOn_iff_isSubtypeConcave_domRestrict`, `isSubtypeConvex_iff_exists_convexOn`,
  `isSubtypeConcave_iff_exists_concaveOn`, `IsSublinearMap`, `IsSuperlinearMap`,
  `isSuperlinearMap_iff_neg`, `isSublinearMap_iff_isSublinear`.
* `\label{prp: convex}` (Prop. 3.2, lines 1344--1372) — `mwUpperExt_convexOn_univ`,
  `mwLowerExt_concaveOn_univ`, `mwExt_convex_and_concave`,
  `mwUpperExt_domRestrict_convexOn_univ`, `mwLowerExt_domRestrict_concaveOn_univ`.
* `\label{prp: sublinear}` (Prop. 3.3 & line 1382, lines 1382--1469) —
  `mwUpperExt_linear_add_le`, `mwLowerExt_linear_add_ge`, `mwUpperExt_linear_smul_of_pos`,
  `mwLowerExt_linear_smul_of_pos`, `mwUpperExt_linear_smul_of_neg`,
  `mwLowerExt_linear_smul_of_neg`, `mwExt_linear_properties`, `mwUpperExt_isSublinearMap`,
  `mwUpperExt_isSublinear`, `mwLowerExt_isSuperlinearMap`.
* Norm & compact unit-segment remark (lines 1485--1503) — `isRealLipschitzWith_one_norm`,
  `hasLipschitzConst_norm_of_exists_pos_norm`, `hasLipschitzConst_norm_and_eq_one`,
  `spanNormFunctional`, `unitSegmentSpan`, `isCompact_unitSegmentSpan`,
  `isBishopCompact_unitSegmentSpan`, `isMcShaneWhitneyPair_unitSegmentSpan`,
  `unitSegmentFunctional`, `slopeSet_unitSegmentFunctional_eq_singleton_one`,
  `hasLipschitzConst_unitSegmentFunctional`, `unitSegmentFunctional_mwExt_properties`.
* `\label{thm: corhb2}` (Thm. 3.4, lines 1527--1545) & non-vacuity —
  `slopeSet_spanNormFunctional_eq_singleton_one`, `hasLipschitzConst_spanNormFunctional`,
  `spanNormFunctional_mwExt_hahnBanach`, `exists_sublinear_superlinear_mwExt_of_span_mwPair`,
  `euclideanPlaneUnitVec`, `euclideanPlane_span_mwExt_witness`.
-/

public section
namespace Papers.arxiv_1804_06757

open Metric Set
open scoped Pointwise

/-! ### Convexity, concavity, sublinearity, and superlinearity -/

section ConvexAndSublinearDefs

section ModuleDefs
variable {X : Type*} [AddCommMonoid X] [Module ℝ X]
/-- Open-interval characterization of convexity of `C ⊆ X`: `C` is convex over `ℝ` iff
`t • x + (1 - t) • y ∈ C` for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
theorem convex_iff_openInterval {C : Set X} :
    Convex ℝ C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 < t → t < 1 → t • x + (1 - t) • y ∈ C := by
  rw [convex_iff_forall_pos]
  refine ⟨fun h x hx y hy t ht0 ht1 ↦ h hx hy ht0 (sub_pos.mpr ht1) (add_sub_cancel t 1),
    fun h x hx y hy a b ha hb hab ↦ ?_⟩
  rw [show b = 1 - a by linarith]; exact h x hx y hy a ha (by linarith)
/-- Closed unit-interval characterization of convexity of `C ⊆ X`: `C` is convex over `ℝ` iff
`t • x + (1 - t) • y ∈ C` for all `x, y ∈ C` and `t ∈ [0, 1]`. -/
theorem convex_iff_unitInterval {C : Set X} :
    Convex ℝ C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t) • y ∈ C :=
  ⟨fun hC _ hx _ hy t ht ↦ hC hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1),
    fun h ↦ convex_iff_openInterval.mpr fun x hx y hy t ht0 ht1 ↦ h x hx y hy t ⟨ht0.le, ht1.le⟩⟩
/-- Convexity of a real-valued function `g : C → ℝ` on the subtype of a convex set `C ⊆ X`. -/
def IsSubtypeConvex {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) : Prop :=
  ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
    g ⟨t • x.1 + (1 - t) • y.1, hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ ≤
      t * g x + (1 - t) * g y
/-- Concavity of a real-valued function `g : C → ℝ` on the subtype of a convex set `C ⊆ X`. -/
def IsSubtypeConcave {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) : Prop :=
  ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
    t * g x + (1 - t) * g y ≤
      g ⟨t • x.1 + (1 - t) • y.1, hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩

lemma isSubtypeConvex_def {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) :
    IsSubtypeConvex hC g = ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      g ⟨t • x.1 + (1 - t) • y.1, hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ ≤
        t * g x + (1 - t) * g y := by rfl
@[simp, grind =] lemma isSubtypeConvex_iff {C : Set X} {hC : Convex ℝ C} {g : C → ℝ} :
    IsSubtypeConvex hC g ↔ ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      g ⟨t • x.1 + (1 - t) • y.1, hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ ≤
        t * g x + (1 - t) * g y := Iff.rfl
lemma isSubtypeConcave_def {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) :
    IsSubtypeConcave hC g = ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      t * g x + (1 - t) * g y ≤
        g ⟨t • x.1 + (1 - t) • y.1,
          hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ := by rfl
@[simp, grind =] lemma isSubtypeConcave_iff {C : Set X} {hC : Convex ℝ C} {g : C → ℝ} :
    IsSubtypeConcave hC g ↔ ∀ x y : C, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      t * g x + (1 - t) * g y ≤
        g ⟨t • x.1 + (1 - t) • y.1,
          hC x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ := Iff.rfl
/-- Duality between subtype concavity and subtype convexity under negation. -/
theorem isSubtypeConcave_iff_neg {C : Set X} {hC : Convex ℝ C} {g : C → ℝ} :
    IsSubtypeConcave hC g ↔ IsSubtypeConvex hC (-g) := by
  simp only [isSubtypeConcave_iff, isSubtypeConvex_iff, Pi.neg_apply]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Duality between subtype convexity and subtype concavity under negation. -/
theorem isSubtypeConvex_iff_neg {C : Set X} {hC : Convex ℝ C} {g : C → ℝ} :
    IsSubtypeConvex hC g ↔ IsSubtypeConcave hC (-g) := by rw [isSubtypeConcave_iff_neg, neg_neg]
/-- `ConvexOn ℝ C f` holds iff `C.domRestrict f` satisfies `IsSubtypeConvex hC`. -/
theorem convexOn_iff_isSubtypeConvex_domRestrict {C : Set X} (hC : Convex ℝ C) (f : X → ℝ) :
    ConvexOn ℝ C f ↔ IsSubtypeConvex hC (C.domRestrict f) := by
  refine ⟨fun hf x y t ht ↦ ?_, fun hg ↦ ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [Set.domRestrict_apply, smul_eq_mul] using
      hf.2 x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  · have hb_eq : b = 1 - a := by linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    subst hb_eq
    simpa only [Set.domRestrict_apply, smul_eq_mul] using hg ⟨x, hx⟩ ⟨y, hy⟩ a ha_mem
/-- `ConcaveOn ℝ C f` holds iff `C.domRestrict f` satisfies `IsSubtypeConcave hC`. -/
theorem concaveOn_iff_isSubtypeConcave_domRestrict {C : Set X} (hC : Convex ℝ C) (f : X → ℝ) :
    ConcaveOn ℝ C f ↔ IsSubtypeConcave hC (C.domRestrict f) := by
  refine ⟨fun hf x y t ht ↦ ?_, fun hg ↦ ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [Set.domRestrict_apply, smul_eq_mul] using
      hf.2 x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  · have hb_eq : b = 1 - a := by linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    subst hb_eq
    simpa only [Set.domRestrict_apply, smul_eq_mul] using hg ⟨x, hx⟩ ⟨y, hy⟩ a ha_mem
/-- `IsSubtypeConvex hC g` holds iff `g` extends to some `f : X → ℝ` with `ConvexOn ℝ C f`. -/
theorem isSubtypeConvex_iff_exists_convexOn {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) :
    IsSubtypeConvex hC g ↔ ∃ f : X → ℝ, ConvexOn ℝ C f ∧ C.domRestrict f = g := by
  refine ⟨fun hg ↦ ?_,
    fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (convexOn_iff_isSubtypeConvex_domRestrict hC f).mp hf⟩
  classical
  let f : X → ℝ := Function.extend Subtype.val g 0
  have hdom : C.domRestrict f = g := funext fun x ↦ Subtype.val_injective.extend_apply g 0 x
  exact ⟨f, (convexOn_iff_isSubtypeConvex_domRestrict hC f).mpr (hdom.symm ▸ hg), hdom⟩
/-- `IsSubtypeConcave hC g` holds iff `g` extends to some `f : X → ℝ` with `ConcaveOn ℝ C f`. -/
theorem isSubtypeConcave_iff_exists_concaveOn {C : Set X} (hC : Convex ℝ C) (g : C → ℝ) :
    IsSubtypeConcave hC g ↔ ∃ f : X → ℝ, ConcaveOn ℝ C f ∧ C.domRestrict f = g := by
  refine ⟨fun hg ↦ ?_,
    fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (concaveOn_iff_isSubtypeConcave_domRestrict hC f).mp hf⟩
  classical
  let f : X → ℝ := Function.extend Subtype.val g 0
  have hdom : C.domRestrict f = g := funext fun x ↦ Subtype.val_injective.extend_apply g 0 x
  exact ⟨f, (concaveOn_iff_isSubtypeConcave_domRestrict hC f).mpr (hdom.symm ▸ hg), hdom⟩
/-- Sublinear functional predicate on a real module `X`: subadditive and positively homogeneous
for `0 < c`. -/
def IsSublinearMap (f : X → ℝ) : Prop :=
  Subadditive f ∧ ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x
/-- Superlinear functional predicate on a real module `X`: superadditive (`f x + f y ≤ f (x + y)`)
and positively homogeneous for `0 < c`. -/
def IsSuperlinearMap (f : X → ℝ) : Prop :=
  (∀ x y : X, f x + f y ≤ f (x + y)) ∧ ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x

lemma isSublinearMap_def (f : X → ℝ) :
    IsSublinearMap f = (Subadditive f ∧ ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x) := by rfl
@[simp, grind =] lemma isSublinearMap_iff {f : X → ℝ} :
    IsSublinearMap f ↔ Subadditive f ∧ ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x := Iff.rfl
lemma isSuperlinearMap_def (f : X → ℝ) :
    IsSuperlinearMap f =
      ((∀ x y : X, f x + f y ≤ f (x + y)) ∧ ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x) := by
  rfl
@[simp, grind =] lemma isSuperlinearMap_iff {f : X → ℝ} :
    IsSuperlinearMap f ↔ (∀ x y : X, f x + f y ≤ f (x + y)) ∧
      ∀ c : ℝ, 0 < c → ∀ x : X, f (c • x) = c * f x := Iff.rfl
lemma IsSublinearMap.subadditive {f : X → ℝ} (hf : IsSublinearMap f) : Subadditive f := hf.1
lemma IsSublinearMap.map_smul_of_pos {f : X → ℝ} (hf : IsSublinearMap f) {c : ℝ} (hc : 0 < c)
    (x : X) : f (c • x) = c * f x := hf.2 c hc x
lemma IsSuperlinearMap.superadditive {f : X → ℝ} (hf : IsSuperlinearMap f) (x y : X) :
    f x + f y ≤ f (x + y) := hf.1 x y
lemma IsSuperlinearMap.map_smul_of_pos {f : X → ℝ} (hf : IsSuperlinearMap f) {c : ℝ} (hc : 0 < c)
    (x : X) : f (c • x) = c * f x := hf.2 c hc x
/-- Positive homogeneity for `c > 0` forces `f 0 = 0` (at `c = 2`, `x = 0`). -/
theorem IsSublinearMap.map_zero {f : X → ℝ} (hf : IsSublinearMap f) : f 0 = 0 := by
  have h2 := hf.2 2 zero_lt_two 0; rw [smul_zero] at h2; linarith
/-- Every superlinear functional vanishes at `0`. -/
theorem IsSuperlinearMap.map_zero {f : X → ℝ} (hf : IsSuperlinearMap f) : f 0 = 0 := by
  have h2 := hf.2 2 zero_lt_two 0; rw [smul_zero] at h2; linarith
/-- Nonnegative-homogeneous sublinear functional predicate on a real module `X`: subadditive and
positively homogeneous for `0 ≤ c`. -/
def IsSublinear (f : X → ℝ) : Prop :=
  Subadditive f ∧ ∀ c : ℝ, 0 ≤ c → ∀ x : X, f (c • x) = c * f x
lemma isSublinear_def (f : X → ℝ) :
    IsSublinear f = (Subadditive f ∧ ∀ c : ℝ, 0 ≤ c → ∀ x : X, f (c • x) = c * f x) := by rfl
lemma isSublinear_iff {f : X → ℝ} :
    IsSublinear f ↔ Subadditive f ∧ ∀ c : ℝ, 0 ≤ c → ∀ x : X, f (c • x) = c * f x := Iff.rfl
lemma IsSublinear.map_smul_of_nonneg {f : X → ℝ} (hf : IsSublinear f) {c : ℝ} (hc : 0 ≤ c)
    (x : X) : f (c • x) = c * f x := hf.2 c hc x

/-- Duality between superlinear and sublinear maps: `IsSuperlinearMap f ↔ IsSublinearMap (-f)`. -/
theorem isSuperlinearMap_iff_neg {f : X → ℝ} :
    IsSuperlinearMap f ↔ IsSublinearMap (-f) := by
  simp only [isSuperlinearMap_iff, isSublinearMap_iff, Subadditive, Pi.neg_apply]
  exact and_congr ⟨fun h x y ↦ by linarith [h x y], fun h x y ↦ by linarith [h x y]⟩
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
/-- Duality between sublinear and superlinear maps: `IsSublinearMap f ↔ IsSuperlinearMap (-f)`. -/
theorem isSublinearMap_iff_neg {f : X → ℝ} :
    IsSublinearMap f ↔ IsSuperlinearMap (-f) := by rw [isSuperlinearMap_iff_neg, neg_neg]
/-- Equivalence between `IsSublinearMap` (`c > 0` homogeneity) and `IsSublinear`
(`c ≥ 0` homogeneity), since `2 • (0 : X) = 0` forces `f 0 = 0`. -/
theorem isSublinearMap_iff_isSublinear {f : X → ℝ} :
    IsSublinearMap f ↔ IsSublinear f := by
  rw [isSublinearMap_iff, isSublinear_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpos c hc x ↦ ?_, fun hnonneg c hc x ↦ hnonneg c hc.le x⟩
  rcases eq_or_lt_of_le hc with rfl | hpos_c
  · have h2 := hpos 2 zero_lt_two 0; rw [smul_zero] at h2
    rw [zero_smul, zero_mul, show f 0 = 0 by linarith]
  · exact hpos c hpos_c x
/-- Every sublinear functional on `X` is convex on `Set.univ`. -/
theorem IsSublinearMap.convexOn_univ {f : X → ℝ} (hf : IsSublinearMap f) :
    ConvexOn ℝ Set.univ f := by
  have hsub := isSublinearMap_iff_isSublinear.mp hf
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc f (a • x + b • y) ≤ f (a • x) + f (b • y) := hf.subadditive (a • x) (b • y)
    _ = a • f x + b • f y := by
      simp only [smul_eq_mul, hsub.map_smul_of_nonneg ha x, hsub.map_smul_of_nonneg hb y]
/-- Every superlinear functional on `X` is concave on `Set.univ`. -/
theorem IsSuperlinearMap.concaveOn_univ {f : X → ℝ} (hf : IsSuperlinearMap f) :
    ConcaveOn ℝ Set.univ f := by
  have hconv := (isSuperlinearMap_iff_neg.mp hf).convexOn_univ
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hconv.2 hx hy ha hb hab
  simp only [Pi.neg_apply, smul_eq_mul] at hle ⊢; linarith

end ModuleDefs
/-- Every linear functional `g : A →ₗ[ℝ] ℝ` on a submodule `A` is both subtype-convex and
subtype-concave. -/
theorem isSubtypeConvex_and_isSubtypeConcave_linearMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : Submodule ℝ X) (g : A →ₗ[ℝ] ℝ) :
    IsSubtypeConvex A.convex g ∧ IsSubtypeConcave A.convex g := by
  have heq : ∀ x y : A, ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      g ⟨t • x.1 + (1 - t) • y.1,
        A.convex x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ =
        t * g x + (1 - t) * g y := fun x y t ht ↦ by
    have hsub : (⟨t • x.1 + (1 - t) • y.1,
        A.convex x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ : A) =
        t • x + (1 - t) • y := Subtype.ext rfl
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨fun x y t ht ↦ (heq x y t ht).le, fun x y t ht ↦ (heq x y t ht).ge⟩

end ConvexAndSublinearDefs

/-! ### Preservation of convexity and concavity under McShane-Whitney extensions -/

section ConvexExtensions
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- If `C ⊆ X` is convex, `(X, C)` is a McShane--Whitney pair, and `g : C → ℝ` is `σ`-Lipschitz
and convex on `C`, then `mwUpperExt C σ g` is convex on `X`. -/
theorem mwUpperExt_convexOn_univ {C : Set X} (hC : Convex ℝ C) (hMW : IsMcShaneWhitneyPair C)
    {σ : ℝ} {g : C → ℝ} (hg : IsRealLipschitzWith σ g) (hconv : IsSubtypeConvex hC g) :
    ConvexOn ℝ Set.univ (mwUpperExt C σ g) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hinf_xy := hMW.isConstructiveInf_mwUpperExt hg (a • x + b • y)
  have hinf_x := hMW.isConstructiveInf_mwUpperExt hg x
  have hinf_y := hMW.isConstructiveInf_mwUpperExt hg y
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hinf_x.exists_lt_add (half_pos hε)
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hinf_y.exists_lt_add (half_pos hε)
  dsimp only at hc hd
  let c' : C := ⟨a • c.1 + (1 - a) • d.1,
    hC c.2 d.2 ha_mem.1 (sub_nonneg.mpr ha_mem.2) (add_sub_cancel a 1)⟩
  have hgc' : g c' ≤ a * g c + b * g d := hb_eq ▸ hconv c d a ha_mem
  have hdist : dist (a • x + b • y) c'.1 ≤ a * dist x c.1 + b * dist y d.1 := by
    simp only [c', dist_eq_norm, ← hb_eq]
    rw [show (a • x + b • y) - (a • c.1 + b • d.1) = a • (x - c.1) + b • (y - d.1) by module]
    calc ‖a • (x - c.1) + b • (y - d.1)‖ ≤ ‖a • (x - c.1)‖ + ‖b • (y - d.1)‖ := norm_add_le _ _
      _ = a * ‖x - c.1‖ + b * ‖y - d.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmem := hinf_xy.le_of_mem ⟨c', rfl⟩
  have hstep : g c' + σ * dist (a • x + b • y) c'.1 ≤
      a * (g c + σ * dist x c.1) + b * (g d + σ * dist y d.1) := by
    linarith [mul_le_mul_of_nonneg_left hdist hg.nonneg]
  have hac := mul_le_mul_of_nonneg_left hc.le ha
  have hbd := mul_le_mul_of_nonneg_left hd.le hb
  have hsum : a * (mwUpperExt C σ g x + ε / 2) + b * (mwUpperExt C σ g y + ε / 2) =
      a * mwUpperExt C σ g x + b * mwUpperExt C σ g y + ε / 2 := by
    calc a * (mwUpperExt C σ g x + ε / 2) + b * (mwUpperExt C σ g y + ε / 2)
      _ = a * mwUpperExt C σ g x + b * mwUpperExt C σ g y + (a + b) * (ε / 2) := by ring
      _ = a * mwUpperExt C σ g x + b * mwUpperExt C σ g y + ε / 2 := by rw [hab, one_mul]
  linarith [half_lt_self hε]
/-- If `C ⊆ X` is convex, `(X, C)` is a McShane--Whitney pair, and `g : C → ℝ` is `σ`-Lipschitz
and concave on `C`, then `mwLowerExt C σ g` is concave on `X`. -/
theorem mwLowerExt_concaveOn_univ {C : Set X} (hC : Convex ℝ C) (hMW : IsMcShaneWhitneyPair C)
    {σ : ℝ} {g : C → ℝ} (hg : IsRealLipschitzWith σ g) (hconc : IsSubtypeConcave hC g) :
    ConcaveOn ℝ Set.univ (mwLowerExt C σ g) := by
  have hconv := mwUpperExt_convexOn_univ hC hMW hg.neg (isSubtypeConcave_iff_neg.mp hconc)
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hconv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hle ⊢
  rw [mwLowerExt_eq_neg_mwUpperExt_neg C σ g (a • x + b • y),
    mwLowerExt_eq_neg_mwUpperExt_neg C σ g x, mwLowerExt_eq_neg_mwUpperExt_neg C σ g y]
  linarith
/-- Combined convexity and concavity preservation for McShane--Whitney extensions on `(X, C)`. -/
theorem mwExt_convex_and_concave {C : Set X} (hC : Convex ℝ C) (hMW : IsMcShaneWhitneyPair C)
    {σ : ℝ} {g : C → ℝ} (hg : IsRealLipschitzWith σ g) :
    (IsSubtypeConvex hC g → ConvexOn ℝ Set.univ (mwUpperExt C σ g)) ∧
      (IsSubtypeConcave hC g → ConcaveOn ℝ Set.univ (mwLowerExt C σ g)) :=
  ⟨mwUpperExt_convexOn_univ hC hMW hg, mwLowerExt_concaveOn_univ hC hMW hg⟩
/-- Ambient `ConvexOn` corollary for `mwUpperExt C σ (C.domRestrict h)`. -/
theorem mwUpperExt_domRestrict_convexOn_univ {C : Set X} (hMW : IsMcShaneWhitneyPair C)
    {σ : ℝ} {h : X → ℝ} (hh_lip : IsRealLipschitzOnWith σ h C) (hh_conv : ConvexOn ℝ C h) :
    ConvexOn ℝ Set.univ (mwUpperExt C σ (C.domRestrict h)) :=
  mwUpperExt_convexOn_univ hh_conv.1 hMW (isRealLipschitzOnWith_iff_restrict.mp hh_lip)
    ((convexOn_iff_isSubtypeConvex_domRestrict hh_conv.1 h).mp hh_conv)
/-- Ambient `ConcaveOn` corollary for `mwLowerExt C σ (C.domRestrict h)`. -/
theorem mwLowerExt_domRestrict_concaveOn_univ {C : Set X} (hMW : IsMcShaneWhitneyPair C)
    {σ : ℝ} {h : X → ℝ} (hh_lip : IsRealLipschitzOnWith σ h C) (hh_conc : ConcaveOn ℝ C h) :
    ConcaveOn ℝ Set.univ (mwLowerExt C σ (C.domRestrict h)) :=
  mwLowerExt_concaveOn_univ hh_conc.1 hMW (isRealLipschitzOnWith_iff_restrict.mp hh_lip)
    ((concaveOn_iff_isSubtypeConcave_domRestrict hh_conc.1 h).mp hh_conc)
end ConvexExtensions

/-! ### Sublinearity and superlinearity of extensions of linear functionals -/
section SublinearExtensions
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- Subadditivity of `mwUpperExt` for a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwUpperExt_linear_add_le (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) (x₁ x₂ : X) :
    mwUpperExt (A : Set X) σ g (x₁ + x₂) ≤
      mwUpperExt (A : Set X) σ g x₁ + mwUpperExt (A : Set X) σ g x₂ := by
  have hinf12 := hMW.isConstructiveInf_mwUpperExt hg (x₁ + x₂)
  have hinf1 := hMW.isConstructiveInf_mwUpperExt hg x₁
  have hinf2 := hMW.isConstructiveInf_mwUpperExt hg x₂
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨a₁, rfl⟩, ha₁⟩ := hinf1.exists_lt_add (half_pos hε)
  obtain ⟨_, ⟨a₂, rfl⟩, ha₂⟩ := hinf2.exists_lt_add (half_pos hε)
  dsimp only at ha₁ ha₂
  have hmem := hinf12.le_of_mem ⟨a₁ + a₂, rfl⟩
  dsimp only at hmem
  have hdist : dist (x₁ + x₂) (a₁ + a₂ : A) ≤ dist x₁ a₁ + dist x₂ a₂ := by
    rw [Submodule.coe_add, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (x₁ + x₂) - (a₁.1 + a₂.1) = (x₁ - a₁.1) + (x₂ - a₂.1) by abel]
    exact norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left hdist hg.nonneg
  rw [map_add] at hmem; linarith
/-- Superadditivity of `mwLowerExt` for a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwLowerExt_linear_add_ge (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) (x₁ x₂ : X) :
    mwLowerExt (A : Set X) σ g x₁ + mwLowerExt (A : Set X) σ g x₂ ≤
      mwLowerExt (A : Set X) σ g (x₁ + x₂) := by
  have hcoe : ((-g : A →ₗ[ℝ] ℝ) : A → ℝ) = -⇑g := rfl
  have hle := mwUpperExt_linear_add_le A hMW (-g) (hcoe ▸ hg.neg) x₁ x₂
  rw [mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g x₁,
    mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g x₂,
    mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g (x₁ + x₂)]
  rw [hcoe] at hle; linarith
/-- Positive homogeneity of `mwUpperExt` for a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwUpperExt_linear_smul_of_pos (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : 0 < c) (x : X) :
    mwUpperExt (A : Set X) σ g (c • x) = c * mwUpperExt (A : Set X) σ g x := by
  have hinf_cx := hMW.isConstructiveInf_mwUpperExt hg (c • x)
  have hinf_x := hMW.isConstructiveInf_mwUpperExt hg x
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hinf_x.exists_lt_add (div_pos hε hc)
    dsimp only at ha
    have hmem := hinf_cx.le_of_mem ⟨c • a, rfl⟩; dsimp only at hmem
    have hdist : dist (c • x) (c • a : A) = c * dist x a := by
      rw [Submodule.coe_smul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hc.le]
    rw [map_smul, smul_eq_mul, hdist] at hmem
    have hmul := mul_lt_mul_of_pos_left ha hc
    have hcancel : c * (mwUpperExt (A : Set X) σ g x + ε / c) =
        c * mwUpperExt (A : Set X) σ g x + ε := by rw [mul_add, mul_div_cancel₀ ε hc.ne']
    linarith
  · refine hinf_cx.ge_iff.mpr ?_; rintro _ ⟨a, rfl⟩
    have hmem := hinf_x.le_of_mem ⟨c⁻¹ • a, rfl⟩; dsimp only at hmem
    have hmul := mul_le_mul_of_nonneg_left hmem hc.le
    have hdist : c * dist x (c⁻¹ • a : A) = dist (c • x) a := by
      calc c * dist x (c⁻¹ • a : A)
        _ = ‖c‖ * ‖x - c⁻¹ • a.1‖ := by
          rw [Submodule.coe_smul, dist_eq_norm, Real.norm_of_nonneg hc.le]
        _ = ‖c • (x - c⁻¹ • a.1)‖ := (norm_smul c _).symm
        _ = dist (c • x) a := by rw [smul_sub, smul_inv_smul₀ hc.ne', dist_eq_norm]
    have hga : c * g (c⁻¹ • a) = g a := by rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']
    calc c * mwUpperExt (A : Set X) σ g x
      _ ≤ c * (g (c⁻¹ • a) + σ * dist x (c⁻¹ • a : A)) := hmul
      _ = c * g (c⁻¹ • a) + σ * (c * dist x (c⁻¹ • a : A)) := by ring
      _ = g a + σ * dist (c • x) a := by rw [hga, hdist]
/-- Positive homogeneity of `mwLowerExt` for a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwLowerExt_linear_smul_of_pos (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : 0 < c) (x : X) :
    mwLowerExt (A : Set X) σ g (c • x) = c * mwLowerExt (A : Set X) σ g x := by
  have hcoe : ((-g : A →ₗ[ℝ] ℝ) : A → ℝ) = -⇑g := rfl
  have heq := mwUpperExt_linear_smul_of_pos A hMW (-g) (hcoe ▸ hg.neg) hc x
  rw [mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g (c • x),
    mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g x]
  rw [hcoe] at heq; linarith
/-- Negative-scalar duality for `mwUpperExt` of a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwUpperExt_linear_smul_of_neg (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : c < 0) (x : X) :
    mwUpperExt (A : Set X) σ g (c • x) = c * mwLowerExt (A : Set X) σ g x := by
  have hnc : 0 < -c := neg_pos.mpr hc
  have hinf_cx := hMW.isConstructiveInf_mwUpperExt hg (c • x)
  have hsup_x := hMW.isConstructiveSup_mwLowerExt hg x
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hsup_x.exists_gt_sub (div_pos hε hnc)
    dsimp only at ha
    have hmem := hinf_cx.le_of_mem ⟨c • a, rfl⟩; dsimp only at hmem
    have hdist : dist (c • x) (c • a : A) = (-c) * dist x a := by
      rw [Submodule.coe_smul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_neg hc]
    rw [map_smul, smul_eq_mul, hdist] at hmem
    have hmul := mul_lt_mul_of_neg_left ha hc
    have hcancel : c * (mwLowerExt (A : Set X) σ g x - ε / (-c)) =
        c * mwLowerExt (A : Set X) σ g x + ε := by
      rw [mul_sub, show c * (ε / -c) = -((-c) * (ε / -c)) by ring, mul_div_cancel₀ ε hnc.ne',
        sub_neg_eq_add]
    linarith
  · refine hinf_cx.ge_iff.mpr ?_; rintro _ ⟨a, rfl⟩
    have hmem := hsup_x.le_of_mem ⟨c⁻¹ • a, rfl⟩; dsimp only at hmem
    have hmul := mul_le_mul_of_nonpos_left hmem hc.le
    have hdist : (-c) * dist x (c⁻¹ • a : A) = dist (c • x) a := by
      calc (-c) * dist x (c⁻¹ • a : A)
        _ = ‖c‖ * ‖x - c⁻¹ • a.1‖ := by
          rw [Submodule.coe_smul, dist_eq_norm, Real.norm_eq_abs, abs_of_neg hc]
        _ = ‖c • (x - c⁻¹ • a.1)‖ := (norm_smul c _).symm
        _ = dist (c • x) a := by rw [smul_sub, smul_inv_smul₀ hc.ne, dist_eq_norm]
    have hga : c * g (c⁻¹ • a) = g a := by rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc.ne]
    calc c * mwLowerExt (A : Set X) σ g x
      _ ≤ c * (g (c⁻¹ • a) - σ * dist x (c⁻¹ • a : A)) := hmul
      _ = c * g (c⁻¹ • a) + σ * ((-c) * dist x (c⁻¹ • a : A)) := by ring
      _ = g a + σ * dist (c • x) a := by rw [hga, hdist]
/-- Negative-scalar duality for `mwLowerExt` of a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwLowerExt_linear_smul_of_neg (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) {c : ℝ} (hc : c < 0) (x : X) :
    mwLowerExt (A : Set X) σ g (c • x) = c * mwUpperExt (A : Set X) σ g x := by
  have hcoe : ((-g : A →ₗ[ℝ] ℝ) : A → ℝ) = -⇑g := rfl
  have heq := mwUpperExt_linear_smul_of_neg A hMW (-g) (hcoe ▸ hg.neg) hc x
  rw [mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) σ g (c • x),
    mwUpperExt_eq_neg_mwLowerExt_neg (A : Set X) σ g x]
  rw [hcoe] at heq; linarith
/-- Bundled subadditivity, superadditivity, positive homogeneity, and negative-scalar duality for
`mwLowerExt` and `mwUpperExt` of a Lipschitz linear functional `g : A →ₗ[ℝ] ℝ`. -/
theorem mwExt_linear_properties (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) :
    (∀ x₁ x₂ : X,
      mwLowerExt (A : Set X) σ g x₁ + mwLowerExt (A : Set X) σ g x₂ ≤
        mwLowerExt (A : Set X) σ g (x₁ + x₂) ∧
      mwUpperExt (A : Set X) σ g (x₁ + x₂) ≤
        mwUpperExt (A : Set X) σ g x₁ + mwUpperExt (A : Set X) σ g x₂) ∧
    (∀ c : ℝ, 0 < c → ∀ x : X,
      mwLowerExt (A : Set X) σ g (c • x) = c * mwLowerExt (A : Set X) σ g x ∧
      mwUpperExt (A : Set X) σ g (c • x) = c * mwUpperExt (A : Set X) σ g x) ∧
    (∀ c : ℝ, c < 0 → ∀ x : X,
      mwLowerExt (A : Set X) σ g (c • x) = c * mwUpperExt (A : Set X) σ g x ∧
      mwUpperExt (A : Set X) σ g (c • x) = c * mwLowerExt (A : Set X) σ g x) :=
  ⟨fun x₁ x₂ ↦ ⟨mwLowerExt_linear_add_ge A hMW g hg x₁ x₂,
      mwUpperExt_linear_add_le A hMW g hg x₁ x₂⟩,
    fun _ hc x ↦ ⟨mwLowerExt_linear_smul_of_pos A hMW g hg hc x,
      mwUpperExt_linear_smul_of_pos A hMW g hg hc x⟩,
    fun _ hc x ↦ ⟨mwLowerExt_linear_smul_of_neg A hMW g hg hc x,
      mwUpperExt_linear_smul_of_neg A hMW g hg hc x⟩⟩
/-- For any subspace `A` forming a McShane--Whitney pair and `σ`-Lipschitz `g : A →ₗ[ℝ] ℝ`,
`mwUpperExt (A : Set X) σ g` is sublinear (`IsSublinearMap`). -/
theorem mwUpperExt_isSublinearMap (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) :
    IsSublinearMap (mwUpperExt (A : Set X) σ g) :=
  ⟨mwUpperExt_linear_add_le A hMW g hg,
    fun _ hc x ↦ mwUpperExt_linear_smul_of_pos A hMW g hg hc x⟩
/-- `mwUpperExt (A : Set X) σ g` satisfies `IsSublinear`. -/
theorem mwUpperExt_isSublinear (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) :
    IsSublinear (mwUpperExt (A : Set X) σ g) :=
  isSublinearMap_iff_isSublinear.mp (mwUpperExt_isSublinearMap A hMW g hg)
/-- `mwLowerExt (A : Set X) σ g` is superlinear (`IsSuperlinearMap`). -/
theorem mwLowerExt_isSuperlinearMap (A : Submodule ℝ X) (hMW : IsMcShaneWhitneyPair (A : Set X))
    {σ : ℝ} (g : A →ₗ[ℝ] ℝ) (hg : IsRealLipschitzWith σ g) :
    IsSuperlinearMap (mwLowerExt (A : Set X) σ g) :=
  ⟨mwLowerExt_linear_add_ge A hMW g hg,
    fun _ hc x ↦ mwLowerExt_linear_smul_of_pos A hMW g hg hc x⟩
end SublinearExtensions

/-! ### Optimal Lipschitz constant of the norm, unit segments, and Hahn-Banach corollary -/
section UnitSegmentAndHahnBanach
/-- On any seminormed additive commutative group `X`, `x ↦ ‖x‖` is `1`-Lipschitz. -/
theorem isRealLipschitzWith_one_norm (X : Type*) [SeminormedAddCommGroup X] :
    IsRealLipschitzWith 1 (fun x : X ↦ ‖x‖) :=
  isRealLipschitzWith_iff.mpr ⟨zero_le_one, fun x y ↦ by
    rw [one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y⟩
/-- On a normed additive commutative group `X` with `∃ x₀, 0 < ‖x₀‖`, `1` is the constructive
supremum of `slopeSet (fun x : X ↦ ‖x‖)`, so `lipschitzConst (fun x : X ↦ ‖x‖) = 1`. -/
theorem hasLipschitzConst_norm_of_exists_pos_norm {X : Type*} [NormedAddCommGroup X]
    (hX : ∃ x₀ : X, 0 < ‖x₀‖) :
    HasLipschitzConst (fun x : X ↦ ‖x‖) ∧ lipschitzConst (fun x : X ↦ ‖x‖) = 1 := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hub : (1 : ℝ) ∈ upperBounds (slopeSet fun x : X ↦ ‖x‖) := by
    intro r hr; obtain ⟨x, y, hpos, rfl⟩ := mem_slopeSet_iff.mp hr
    rw [distSlope_apply, div_le_one hpos]
    simpa only [one_mul] using (isRealLipschitzWith_one_norm X).dist_le_mul x y
  have hmem1 : (1 : ℝ) ∈ slopeSet (fun x : X ↦ ‖x‖) := by
    refine mem_slopeSet_iff.mpr ⟨x₀, 0, by rw [dist_zero_right]; exact hx₀, ?_⟩
    rw [distSlope_apply, Real.dist_eq, norm_zero, sub_zero, abs_norm, dist_zero_right,
      div_self hx₀.ne']
  have hsup : IsConstructiveSup (slopeSet fun x : X ↦ ‖x‖) 1 :=
    isConstructiveSup_iff.mpr ⟨hub, fun _ hε ↦ ⟨1, hmem1, by linarith⟩⟩
  exact ⟨hasLipschitzConst_iff.mpr ⟨1, hsup⟩, lipschitzConst_eq_of_isConstructiveSup hsup⟩
/-- On any nontrivial normed additive commutative group `X`, `x ↦ ‖x‖` is Lipschitz and satisfies
`HasLipschitzConst (fun x : X ↦ ‖x‖)` and `lipschitzConst (fun x : X ↦ ‖x‖) = 1`. -/
theorem hasLipschitzConst_norm_and_eq_one {X : Type*} [NormedAddCommGroup X] [Nontrivial X] :
    IsLipschitz (fun x : X ↦ ‖x‖) ∧ HasLipschitzConst (fun x : X ↦ ‖x‖) ∧
      lipschitzConst (fun x : X ↦ ‖x‖) = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  exact ⟨(isRealLipschitzWith_one_norm X).isLipschitz,
    hasLipschitzConst_norm_of_exists_pos_norm ⟨x₀, norm_pos_iff.mpr hx₀⟩⟩

section SeminormedSpanFunctional
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
private lemma smul_norm_eq_of_smul_eq (x₀ : X) {t₁ t₂ : ℝ} (h : t₁ • x₀ = t₂ • x₀) :
    t₁ * ‖x₀‖ = t₂ * ‖x₀‖ := by
  have hnorm : ‖(t₁ - t₂) • x₀‖ = 0 := by rw [sub_smul, h, sub_self, norm_zero]
  rw [norm_smul, Real.norm_eq_abs] at hnorm
  rcases mul_eq_zero.mp hnorm with habs | hx0
  · rw [sub_eq_zero.mp (abs_eq_zero.mp habs)]
  · rw [hx0, mul_zero, mul_zero]
/-- Canonical real-linear functional on `Submodule.span ℝ {x₀}` sending `t • x₀` to `t * ‖x₀‖`. -/
noncomputable def spanNormFunctional (x₀ : X) : Submodule.span ℝ {x₀} →ₗ[ℝ] ℝ where
  toFun v := (Submodule.mem_span_singleton.mp v.2).choose * ‖x₀‖
  map_add' u v := by
    have htu := (Submodule.mem_span_singleton.mp u.2).choose_spec
    have htv := (Submodule.mem_span_singleton.mp v.2).choose_spec
    have htuv := (Submodule.mem_span_singleton.mp (u + v).2).choose_spec
    have heq : (Submodule.mem_span_singleton.mp (u + v).2).choose • x₀ =
        ((Submodule.mem_span_singleton.mp u.2).choose +
          (Submodule.mem_span_singleton.mp v.2).choose) • x₀ := by
      rw [htuv, Submodule.coe_add, add_smul, htu, htv]
    change _ * ‖x₀‖ = _ * ‖x₀‖ + _ * ‖x₀‖
    rw [smul_norm_eq_of_smul_eq x₀ heq, add_mul]
  map_smul' c v := by
    have htv := (Submodule.mem_span_singleton.mp v.2).choose_spec
    have htcv := (Submodule.mem_span_singleton.mp (c • v).2).choose_spec
    have heq : (Submodule.mem_span_singleton.mp (c • v).2).choose • x₀ =
        (c * (Submodule.mem_span_singleton.mp v.2).choose) • x₀ := by
      rw [htcv, Submodule.coe_smul, mul_smul, htv]
    change _ * ‖x₀‖ = c • (_ * ‖x₀‖)
    rw [smul_norm_eq_of_smul_eq x₀ heq, smul_eq_mul, mul_assoc]
/-- Evaluation of `spanNormFunctional x₀` on `t • x₀` equals `t * ‖x₀‖`. -/
@[simp, grind =] theorem spanNormFunctional_apply_smul (x₀ : X) (t : ℝ) :
    spanNormFunctional x₀
        ⟨t • x₀, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self x₀)⟩ = t * ‖x₀‖ :=
  smul_norm_eq_of_smul_eq x₀ (Submodule.mem_span_singleton.mp
    (Submodule.smul_mem (Submodule.span ℝ {x₀}) t
      (Submodule.mem_span_singleton_self x₀))).choose_spec
/-- Evaluation of `spanNormFunctional x₀` at `x₀` equals `‖x₀‖`. -/
@[simp, grind =] theorem spanNormFunctional_apply_self (x₀ : X) :
    spanNormFunctional x₀ ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ = ‖x₀‖ := by
  simpa only [one_smul, one_mul] using spanNormFunctional_apply_smul x₀ 1
/-- `spanNormFunctional x₀` is distance-preserving on `Submodule.span ℝ {x₀}`. -/
theorem dist_spanNormFunctional_eq (x₀ : X) (u v : Submodule.span ℝ {x₀}) :
    dist (spanNormFunctional x₀ u) (spanNormFunctional x₀ v) = dist u v := by
  obtain ⟨tu, htu⟩ := Submodule.mem_span_singleton.mp u.2
  obtain ⟨tv, htv⟩ := Submodule.mem_span_singleton.mp v.2
  have hu : u = ⟨tu • x₀, Submodule.smul_mem _ tu (Submodule.mem_span_singleton_self x₀)⟩ :=
    Subtype.ext htu.symm
  have hv : v = ⟨tv • x₀, Submodule.smul_mem _ tv (Submodule.mem_span_singleton_self x₀)⟩ :=
    Subtype.ext htv.symm
  rw [hu, hv, spanNormFunctional_apply_smul, spanNormFunctional_apply_smul, Real.dist_eq,
    Subtype.dist_eq, dist_eq_norm, ← sub_mul, abs_mul, abs_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
/-- `spanNormFunctional x₀` is `1`-Lipschitz on `Submodule.span ℝ {x₀}`. -/
theorem isRealLipschitzWith_one_spanNormFunctional (x₀ : X) :
    IsRealLipschitzWith 1 (spanNormFunctional x₀) :=
  isRealLipschitzWith_iff.mpr ⟨zero_le_one, fun u v ↦ by
    rw [one_mul, dist_spanNormFunctional_eq]⟩

end SeminormedSpanFunctional

section NormedHahnBanach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Symmetric compact unit segment `[-1, 1] • x₀ = {t • x₀ | t ∈ [-1, 1]}` spanned by `x₀ : X`. -/
def unitSegmentSpan (x₀ : X) : Set X := (fun t : ℝ ↦ t • x₀) '' Set.Icc (-1 : ℝ) 1

lemma unitSegmentSpan_def (x₀ : X) :
    unitSegmentSpan x₀ = (fun t : ℝ ↦ t • x₀) '' Set.Icc (-1 : ℝ) 1 := by rfl
@[simp, grind =] lemma mem_unitSegmentSpan_iff {x₀ y : X} :
    y ∈ unitSegmentSpan x₀ ↔ ∃ t ∈ Set.Icc (-1 : ℝ) 1, t • x₀ = y := Iff.rfl
lemma zero_mem_unitSegmentSpan (x₀ : X) : (0 : X) ∈ unitSegmentSpan x₀ :=
  mem_unitSegmentSpan_iff.mpr ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ x₀⟩
lemma self_mem_unitSegmentSpan (x₀ : X) : x₀ ∈ unitSegmentSpan x₀ :=
  mem_unitSegmentSpan_iff.mpr ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ x₀⟩
lemma neg_self_mem_unitSegmentSpan (x₀ : X) : -x₀ ∈ unitSegmentSpan x₀ :=
  mem_unitSegmentSpan_iff.mpr ⟨-1, ⟨le_rfl, by norm_num⟩, neg_one_smul ℝ x₀⟩
lemma unitSegmentSpan_nonempty (x₀ : X) : (unitSegmentSpan x₀).Nonempty :=
  ⟨0, zero_mem_unitSegmentSpan x₀⟩
lemma unitSegmentSpan_subset_span (x₀ : X) :
    unitSegmentSpan x₀ ⊆ (Submodule.span ℝ {x₀} : Set X) := by
  rintro _ ⟨t, -, rfl⟩; exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self x₀)
/-- `unitSegmentSpan x₀` is a compact subset of `X`. -/
theorem isCompact_unitSegmentSpan (x₀ : X) : IsCompact (unitSegmentSpan x₀) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)
/-- `unitSegmentSpan x₀` is Bishop-compact (complete and totally bounded). -/
theorem isBishopCompact_unitSegmentSpan (x₀ : X) : IsBishopCompact (unitSegmentSpan x₀) :=
  isBishopCompact_iff_isCompact.mpr (isCompact_unitSegmentSpan x₀)
/-- Every compact unit segment `unitSegmentSpan x₀` forms a McShane--Whitney pair. -/
theorem isMcShaneWhitneyPair_unitSegmentSpan (x₀ : X) :
    IsMcShaneWhitneyPair (unitSegmentSpan x₀) :=
  isMcShaneWhitneyPair_of_totallyBounded (unitSegmentSpan_nonempty x₀)
    (isBishopCompact_unitSegmentSpan x₀).totallyBounded
/-- Coordinate functional `g : unitSegmentSpan x₀ → ℝ` sending `t • x₀` (`t ∈ [-1, 1]`) to
`t * ‖x₀‖`. -/
noncomputable def unitSegmentFunctional (x₀ : X) (u : unitSegmentSpan x₀) : ℝ :=
  spanNormFunctional x₀ ⟨u.1, unitSegmentSpan_subset_span x₀ u.2⟩

lemma unitSegmentFunctional_def (x₀ : X) :
    unitSegmentFunctional x₀ = fun u : unitSegmentSpan x₀ ↦
      spanNormFunctional x₀ ⟨u.1, unitSegmentSpan_subset_span x₀ u.2⟩ := by rfl
@[simp, grind =] lemma unitSegmentFunctional_apply (x₀ : X) (u : unitSegmentSpan x₀) :
    unitSegmentFunctional x₀ u =
      spanNormFunctional x₀ ⟨u.1, unitSegmentSpan_subset_span x₀ u.2⟩ := by rfl
/-- Evaluation of `unitSegmentFunctional x₀` at `t • x₀` (`t ∈ [-1, 1]`) equals `t * ‖x₀‖`. -/
@[grind =] theorem unitSegmentFunctional_apply_smul (x₀ : X) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    unitSegmentFunctional x₀ ⟨t • x₀, mem_unitSegmentSpan_iff.mpr ⟨t, ht, rfl⟩⟩ = t * ‖x₀‖ :=
  spanNormFunctional_apply_smul x₀ t
/-- Evaluation of `unitSegmentFunctional x₀` at `x₀` equals `‖x₀‖`. -/
@[grind =] theorem unitSegmentFunctional_apply_self (x₀ : X) :
    unitSegmentFunctional x₀ ⟨x₀, self_mem_unitSegmentSpan x₀⟩ = ‖x₀‖ :=
  spanNormFunctional_apply_self x₀
/-- When `0 < ‖x₀‖`, the slope set `M₀(g)` of `unitSegmentFunctional x₀` equals `{1}`. -/
theorem slopeSet_unitSegmentFunctional_eq_singleton_one {x₀ : X} (hx₀ : 0 < ‖x₀‖) :
    slopeSet (unitSegmentFunctional x₀) = {1} := by
  ext r; simp only [mem_slopeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hpos, rfl⟩
    have hd := dist_spanNormFunctional_eq x₀ ⟨u.1, unitSegmentSpan_subset_span x₀ u.2⟩
      ⟨v.1, unitSegmentSpan_subset_span x₀ v.2⟩
    rw [Subtype.dist_eq, ← Subtype.dist_eq (x := u) (y := v)] at hd
    rw [distSlope_apply, unitSegmentFunctional_apply, unitSegmentFunctional_apply, hd,
      div_self hpos.ne']
  · rintro rfl
    let u1 : unitSegmentSpan x₀ := ⟨x₀, self_mem_unitSegmentSpan x₀⟩
    let u0 : unitSegmentSpan x₀ := ⟨0, zero_mem_unitSegmentSpan x₀⟩
    have hpos : 0 < dist u1 u0 := by
      rw [Subtype.dist_eq, show (u0 : X) = 0 from rfl, dist_zero_right]; exact hx₀
    have hd := dist_spanNormFunctional_eq x₀ ⟨u1.1, unitSegmentSpan_subset_span x₀ u1.2⟩
      ⟨u0.1, unitSegmentSpan_subset_span x₀ u0.2⟩
    rw [Subtype.dist_eq, ← Subtype.dist_eq (x := u1) (y := u0)] at hd
    refine ⟨u1, u0, hpos, ?_⟩
    rw [distSlope_apply, unitSegmentFunctional_apply, unitSegmentFunctional_apply, hd,
      div_self hpos.ne']
/-- When `0 < ‖x₀‖`, `unitSegmentFunctional x₀` is Lipschitz with `lipschitzConst = 1`. -/
theorem hasLipschitzConst_unitSegmentFunctional {x₀ : X} (hx₀ : 0 < ‖x₀‖) :
    IsLipschitz (unitSegmentFunctional x₀) ∧ HasLipschitzConst (unitSegmentFunctional x₀) ∧
      lipschitzConst (unitSegmentFunctional x₀) = 1 := by
  have hsup : IsConstructiveSup (slopeSet (unitSegmentFunctional x₀)) 1 := by
    rw [slopeSet_unitSegmentFunctional_eq_singleton_one hx₀]; exact isConstructiveSup_singleton 1
  have hL : HasLipschitzConst (unitSegmentFunctional x₀) := hasLipschitzConst_iff.mpr ⟨1, hsup⟩
  exact ⟨hL.isLipschitz, hL, lipschitzConst_eq_of_isConstructiveSup hsup⟩
/-- Unit-segment McShane--Whitney extension construction: for `0 < ‖x₀‖`, extending
`unitSegmentFunctional x₀` from `(X, unitSegmentSpan x₀)` yields Lipschitz extensions on `X`
taking value `‖x₀‖` at `x₀` with strong Lipschitz constant `1`. -/
theorem unitSegmentFunctional_mwExt_properties {x₀ : X} (hx₀ : 0 < ‖x₀‖) :
    let A := unitSegmentSpan x₀
    let g := unitSegmentFunctional x₀
    IsLipschitz (mwUpperExt A 1 g) ∧ mwUpperExt A 1 g x₀ = ‖x₀‖ ∧
      HasLipschitzConst (mwUpperExt A 1 g) ∧ lipschitzConst (mwUpperExt A 1 g) = 1 ∧
      IsLipschitz (mwLowerExt A 1 g) ∧ mwLowerExt A 1 g x₀ = ‖x₀‖ ∧
      HasLipschitzConst (mwLowerExt A 1 g) ∧ lipschitzConst (mwLowerExt A 1 g) = 1 := by
  dsimp only
  have hMW := isMcShaneWhitneyPair_unitSegmentSpan x₀
  obtain ⟨_, hLg, hEq⟩ := hasLipschitzConst_unitSegmentFunctional hx₀
  have hg1 : IsRealLipschitzWith 1 (unitSegmentFunctional x₀) := hEq ▸ hLg.isRealLipschitzWith
  obtain ⟨hL_low, hL_upp, hEq_low, hEq_upp⟩ := hasLipschitzConst_mwExt_eq hMW hLg
  rw [hEq] at hL_low hL_upp hEq_low hEq_upp
  exact ⟨hL_upp.isLipschitz,
    by simpa only [unitSegmentFunctional_apply_self] using
      mwUpperExt_coe hMW hg1 ⟨x₀, self_mem_unitSegmentSpan x₀⟩,
    hL_upp, hEq_upp, hL_low.isLipschitz,
    by simpa only [unitSegmentFunctional_apply_self] using
      mwLowerExt_coe hMW hg1 ⟨x₀, self_mem_unitSegmentSpan x₀⟩,
    hL_low, hEq_low⟩
/-- When `0 < ‖x₀‖`, `slopeSet (spanNormFunctional x₀)` equals `{1}`. -/
theorem slopeSet_spanNormFunctional_eq_singleton_one {x₀ : X} (hx₀ : 0 < ‖x₀‖) :
    slopeSet (spanNormFunctional x₀) = {1} := by
  ext r; simp only [mem_slopeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hpos, rfl⟩
    rw [distSlope_apply, dist_spanNormFunctional_eq, div_self hpos.ne']
  · rintro rfl
    let u1 : Submodule.span ℝ {x₀} := ⟨x₀, Submodule.mem_span_singleton_self x₀⟩
    let u0 : Submodule.span ℝ {x₀} := 0
    have hpos : 0 < dist u1 u0 := by
      rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]; exact hx₀
    exact ⟨u1, u0, hpos, by rw [distSlope_apply, dist_spanNormFunctional_eq, div_self hpos.ne']⟩
/-- When `0 < ‖x₀‖`, `spanNormFunctional x₀` is Lipschitz with `lipschitzConst = 1`. -/
theorem hasLipschitzConst_spanNormFunctional {x₀ : X} (hx₀ : 0 < ‖x₀‖) :
    IsLipschitz (spanNormFunctional x₀) ∧ HasLipschitzConst (spanNormFunctional x₀) ∧
      lipschitzConst (spanNormFunctional x₀) = 1 := by
  have hsup : IsConstructiveSup (slopeSet (spanNormFunctional x₀)) 1 := by
    rw [slopeSet_spanNormFunctional_eq_singleton_one hx₀]; exact isConstructiveSup_singleton 1
  have hL : HasLipschitzConst (spanNormFunctional x₀) := hasLipschitzConst_iff.mpr ⟨1, hsup⟩
  exact ⟨hL.isLipschitz, hL, lipschitzConst_eq_of_isConstructiveSup hsup⟩
/-- Explicit sublinear and superlinear McShane--Whitney Hahn--Banach extensions of
`spanNormFunctional x₀` when `0 < ‖x₀‖` and `(X, ℝ ∙ x₀)` is a McShane--Whitney pair. -/
theorem spanNormFunctional_mwExt_hahnBanach {x₀ : X} (hx₀ : 0 < ‖x₀‖)
    (hMW : IsMcShaneWhitneyPair (Submodule.span ℝ {x₀} : Set X)) :
    let A := (Submodule.span ℝ {x₀} : Set X)
    let g := spanNormFunctional x₀
    IsLipschitz g ∧ HasLipschitzConst g ∧ lipschitzConst g = 1 ∧
      IsSublinearMap (mwUpperExt A 1 g) ∧ IsSublinear (mwUpperExt A 1 g) ∧
      IsLipschitz (mwUpperExt A 1 g) ∧ mwUpperExt A 1 g x₀ = ‖x₀‖ ∧
      HasLipschitzConst (mwUpperExt A 1 g) ∧ lipschitzConst (mwUpperExt A 1 g) = 1 ∧
      IsSuperlinearMap (mwLowerExt A 1 g) ∧ IsLipschitz (mwLowerExt A 1 g) ∧
      mwLowerExt A 1 g x₀ = ‖x₀‖ ∧ HasLipschitzConst (mwLowerExt A 1 g) ∧
      lipschitzConst (mwLowerExt A 1 g) = 1 := by
  dsimp only
  obtain ⟨hg_lip, hLg, hEq⟩ := hasLipschitzConst_spanNormFunctional hx₀
  have hg1 := isRealLipschitzWith_one_spanNormFunctional x₀
  obtain ⟨hL_low, hL_upp, hEq_low, hEq_upp⟩ := hasLipschitzConst_mwExt_eq hMW hLg
  rw [hEq] at hL_low hL_upp hEq_low hEq_upp
  exact ⟨hg_lip, hLg, hEq,
    mwUpperExt_isSublinearMap (Submodule.span ℝ {x₀}) hMW (spanNormFunctional x₀) hg1,
    mwUpperExt_isSublinear (Submodule.span ℝ {x₀}) hMW (spanNormFunctional x₀) hg1,
    hL_upp.isLipschitz,
    by simpa only [spanNormFunctional_apply_self] using
      mwUpperExt_coe hMW hg1 ⟨x₀, Submodule.mem_span_singleton_self x₀⟩,
    hL_upp, hEq_upp,
    mwLowerExt_isSuperlinearMap (Submodule.span ℝ {x₀}) hMW (spanNormFunctional x₀) hg1,
    hL_low.isLipschitz,
    by simpa only [spanNormFunctional_apply_self] using
      mwLowerExt_coe hMW hg1 ⟨x₀, Submodule.mem_span_singleton_self x₀⟩,
    hL_low, hEq_low⟩
/-- McShane--Whitney Hahn--Banach corollary on normed spaces: if `0 < ‖x₀‖` and `(X, ℝ ∙ x₀)` is a
McShane--Whitney pair, there exists a Lipschitz linear functional `g : ℝ ∙ x₀ →ₗ[ℝ] ℝ` with
`lipschitzConst g = 1` whose upper extension `mwUpperExt` is sublinear and Lipschitz with value
`‖x₀‖` at `x₀` and `lipschitzConst = 1`, and whose lower extension `mwLowerExt` is superlinear and
Lipschitz with value `‖x₀‖` at `x₀` and `lipschitzConst = 1`. -/
theorem exists_sublinear_superlinear_mwExt_of_span_mwPair {x₀ : X} (hx₀ : 0 < ‖x₀‖)
    (hMW : IsMcShaneWhitneyPair (Submodule.span ℝ {x₀} : Set X)) :
    ∃ g : Submodule.span ℝ {x₀} →ₗ[ℝ] ℝ,
      IsLipschitz g ∧ HasLipschitzConst g ∧ lipschitzConst g = 1 ∧
      IsSublinearMap (mwUpperExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      IsLipschitz (mwUpperExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      mwUpperExt (Submodule.span ℝ {x₀} : Set X) 1 g x₀ = ‖x₀‖ ∧
      HasLipschitzConst (mwUpperExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      lipschitzConst (mwUpperExt (Submodule.span ℝ {x₀} : Set X) 1 g) = 1 ∧
      IsSuperlinearMap (mwLowerExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      IsLipschitz (mwLowerExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      mwLowerExt (Submodule.span ℝ {x₀} : Set X) 1 g x₀ = ‖x₀‖ ∧
      HasLipschitzConst (mwLowerExt (Submodule.span ℝ {x₀} : Set X) 1 g) ∧
      lipschitzConst (mwLowerExt (Submodule.span ℝ {x₀} : Set X) 1 g) = 1 := by
  obtain ⟨hg_lip, hLg, hEq, hsub, -, hu_lip, hu_val, hLu, hEqu,
    hsup, hl_lip, hl_val, hLl, hEql⟩ := spanNormFunctional_mwExt_hahnBanach hx₀ hMW
  exact ⟨spanNormFunctional x₀, hg_lip, hLg, hEq, hsub, hu_lip, hu_val, hLu, hEqu,
    hsup, hl_lip, hl_val, hLl, hEql⟩
end NormedHahnBanach

/-! ### Multi-dimensional non-vacuity check on `EuclideanSpace ℝ (Fin 2)` -/
/-- First standard basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanPlaneUnitVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
lemma euclideanPlaneUnitVec_def :
    euclideanPlaneUnitVec = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl
@[simp, grind =] lemma norm_euclideanPlaneUnitVec : ‖euclideanPlaneUnitVec‖ = 1 := by
  rw [euclideanPlaneUnitVec_def, PiLp.norm_single, norm_one]
/-- The coordinate axis `ℝ ∙ e₀` in `EuclideanSpace ℝ (Fin 2)` forms a McShane--Whitney pair. -/
theorem isMcShaneWhitneyPair_span_euclideanPlaneUnitVec :
    IsMcShaneWhitneyPair
      (Submodule.span ℝ {euclideanPlaneUnitVec} : Set (EuclideanSpace ℝ (Fin 2))) :=
  isMcShaneWhitneyPair_of_nonempty ⟨0, Submodule.zero_mem _⟩
/-- Concrete multi-dimensional non-vacuity witness instantiating
`exists_sublinear_superlinear_mwExt_of_span_mwPair` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanPlane_span_mwExt_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {euclideanPlaneUnitVec}
    0 < ‖euclideanPlaneUnitVec‖ ∧ IsMcShaneWhitneyPair S ∧
    ∃ g : Submodule.span ℝ {euclideanPlaneUnitVec} →ₗ[ℝ] ℝ,
      IsLipschitz g ∧ HasLipschitzConst g ∧ lipschitzConst g = 1 ∧
      IsSublinearMap (mwUpperExt S 1 g) ∧ mwUpperExt S 1 g euclideanPlaneUnitVec = 1 ∧
      lipschitzConst (mwUpperExt S 1 g) = 1 ∧
      IsSuperlinearMap (mwLowerExt S 1 g) ∧ mwLowerExt S 1 g euclideanPlaneUnitVec = 1 ∧
      lipschitzConst (mwLowerExt S 1 g) = 1 := by
  dsimp only
  have hx0 : 0 < ‖euclideanPlaneUnitVec‖ := by rw [norm_euclideanPlaneUnitVec]; exact zero_lt_one
  have hMW := isMcShaneWhitneyPair_span_euclideanPlaneUnitVec
  obtain ⟨g, hg_lip, hLg, hEq, hsub, -, hu_val, -, hEqu, hsup, -, hl_val, -, hEql⟩ :=
    exists_sublinear_superlinear_mwExt_of_span_mwPair hx0 hMW
  rw [norm_euclideanPlaneUnitVec] at hu_val hl_val
  exact ⟨hx0, hMW, g, hg_lip, hLg, hEq, hsub, hu_val, hEqu, hsup, hl_val, hEql⟩
end UnitSegmentAndHahnBanach
end Papers.arxiv_1804_06757
