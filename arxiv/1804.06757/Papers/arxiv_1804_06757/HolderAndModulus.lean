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
public import Papers.arxiv_1804_06757.ConstructiveExtrema
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Hölder Continuity of Order $\alpha$ and $\nu$-Continuous McShane--Whitney Extensions

Formalization of Subsection 2.3 (`\label{s:hoelder}`, lines 1208--1308) of Iosif Petrakis,
*"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`), proved under
standard Lean axioms: real-parameterized $\alpha$-Hölder maps ($\alpha \in (0, 1]$,
$\sigma \ge 0$), subadditive strictly increasing moduli of continuity
$\nu : [0, +\infty) \to [0, +\infty)$, spaces $S(X, Y, \nu)$ unifying Lipschitz and Hölder maps
via linear and concave power moduli, constructive $\nu$-McShane--Whitney pairs $(X, A)$,
total-boundedness criteria, and the extremal $\nu$-McShane--Whitney extension theorem with its
$\alpha$-Hölder specialization.

## Source correspondence (`Papers.arxiv_1804_06757`)

* `\label{def: hoelder}` (Def. 2.13 & lines 1214--1231) — `IsRealHolderWith`,
  `IsRealHolderOnWith`, `holderWithSet`, `holderSet`, `isRealHolderOnWith_iff_restrict`,
  `isRealHolderWith_iff_holderWith`, `isRealHolderOnWith_iff_holderOnWith`,
  `isRealHolderOnWith_of_holderOnWith`, `isRealHolderWith_of_holderWith`,
  `IsRealHolderWith.uniformContinuous`, `isRealHolderWith_one_iff`,
  `isRealHolderOnWith_one_iff`, `holderWithSet_one_eq_lipWithSet`, `holderSet_one_eq_lipSet`,
  `holderLowerExt`, `holderUpperExt`, `IsHolderMWPair`,
  `isHolderMWPair_iff_forall_isModulusMWPair`, `isHolderMWPair_of_totallyBounded`,
  `holderMcShaneWhitney_extension`, `holderMcShaneWhitney_extension_of_totallyBounded`.
* `\label{def: lambda}` (Def. 2.14 & lines 1244--1262) — `IsModulusOfContinuity`,
  `IsModulusOfContinuity.monotone`, `IsModulusOfContinuity.dist_le`,
  `IsModulusOfContinuity.uniformContinuous`, `uniformContinuous_of_dist_le_modulus`,
  `IsModulusContinuousWith`, `IsModulusContinuousOnWith`, `modulusContinuousSet`,
  `isModulusContinuousWith_iff_of_isModulusOfContinuity`, `linearModulus`,
  `isModulusOfContinuity_linearModulus`, `isModulusOfContinuity_linearModulus_iff`,
  `modulusContinuousSet_linearModulus_eq_lipWithSet`, `add_le_of_concaveOn_Ici_zero`,
  `concaveOn_mul_rpow`, `rpow_add_le_add_rpow_of_mem_Ioc`, `holderModulus`,
  `concaveOn_holderModulus`, `holderModulus_add_le`, `isRealHolderWith_holderModulus`,
  `isModulusOfContinuity_holderModulus`, `isModulusOfContinuity_holderModulus_iff`,
  `modulusContinuousSet_holderModulus_eq_holderWithSet`.
* `\label{def: lMWpairs}` (Def. 2.15 & lines 1270--1287) — `modulusLowerExt`, `modulusUpperExt`,
  `IsModulusMWPair`, `IsModulusMWPair.isConstructiveSup_modulusLowerExt`,
  `IsModulusMWPair.isConstructiveInf_modulusUpperExt`, `isModulusMWPair_of_totallyBounded`,
  `isModulusMWPair_of_totallyBounded_univ`,
  `isModulusMWPair_of_isBounded_of_exists_totallyBounded`.
* `\label{thm: lMW}` (Thm. 2.16, lines 1292--1307) — `modulusLowerExt_isModulusContinuousWith`,
  `modulusUpperExt_isModulusContinuousWith`, `modulusLowerExt_coe`, `modulusUpperExt_coe`,
  `modulusLowerExt_le_and_le_modulusUpperExt_of_extension`, `modulusExt_pair_unique`,
  `modulusMcShaneWhitney_extension`.
-/

public section

namespace Papers.arxiv_1804_06757

open Filter Metric Set Topology
open scoped NNReal

/-! ### Real-parameterized Hölder continuity of order `α ∈ (0, 1]` -/

section RealHolder
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Real-parameterized global Hölder continuity of order `α ∈ (0, 1]` with constant `σ ≥ 0`. -/
def IsRealHolderWith (α σ : ℝ) (f : X → Y) : Prop :=
  α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y ^ α
/-- Real-parameterized subset Hölder continuity of order `α ∈ (0, 1]` with constant `σ ≥ 0`. -/
def IsRealHolderOnWith (α σ : ℝ) (f : X → Y) (A : Set X) : Prop :=
  α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y ^ α
lemma isRealHolderWith_def (α σ : ℝ) (f : X → Y) :
    IsRealHolderWith α σ f =
      (α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y ^ α) := by rfl
@[simp, grind =] lemma isRealHolderWith_iff {α σ : ℝ} {f : X → Y} :
    IsRealHolderWith α σ f ↔
      α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y ^ α := Iff.rfl
lemma isRealHolderOnWith_def (α σ : ℝ) (f : X → Y) (A : Set X) :
    IsRealHolderOnWith α σ f A =
      (α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y ^ α) := by rfl
@[simp, grind =] lemma isRealHolderOnWith_iff {α σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealHolderOnWith α σ f A ↔
      α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y ^ α := Iff.rfl
lemma IsRealHolderWith.mem_Ioc {α σ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f) :
    α ∈ Set.Ioc 0 1 := hf.1
lemma IsRealHolderWith.alpha_pos {α σ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f) :
    0 < α := hf.1.1
lemma IsRealHolderWith.nonneg {α σ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f) :
    0 ≤ σ := hf.2.1
lemma IsRealHolderWith.dist_le_mul {α σ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f)
    (x y : X) : dist (f x) (f y) ≤ σ * dist x y ^ α := hf.2.2 x y
lemma IsRealHolderOnWith.dist_le_mul {α σ : ℝ} {f : X → Y} {A : Set X}
    (hf : IsRealHolderOnWith α σ f A) {x : X} (hx : x ∈ A) {y : X} (hy : y ∈ A) :
    dist (f x) (f y) ≤ σ * dist x y ^ α := hf.2.2 x hx y hy

/-- `f` is `(α, σ)`-Hölder on `A` iff `A.domRestrict f` is globally `(α, σ)`-Hölder on `A`. -/
theorem isRealHolderOnWith_iff_restrict {α σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealHolderOnWith α σ f A ↔ IsRealHolderWith α σ (A.domRestrict f) := by
  simp only [isRealHolderOnWith_iff, isRealHolderWith_iff, Subtype.forall,
    Set.domRestrict_apply, Subtype.dist_eq]
lemma isRealHolderOnWith_univ {α σ : ℝ} {f : X → Y} :
    IsRealHolderOnWith α σ f Set.univ ↔ IsRealHolderWith α σ f := by
  simp only [isRealHolderOnWith_iff, isRealHolderWith_iff, Set.mem_univ, forall_const]
lemma IsRealHolderWith.isRealHolderOnWith {α σ : ℝ} {f : X → Y}
    (hf : IsRealHolderWith α σ f) (A : Set X) : IsRealHolderOnWith α σ f A :=
  ⟨hf.1, hf.2.1, fun x _ y _ ↦ hf.2.2 x y⟩
lemma IsRealHolderWith.mono {α σ τ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f)
    (hστ : σ ≤ τ) : IsRealHolderWith α τ f :=
  ⟨hf.1, hf.2.1.trans hστ, fun x y ↦
    (hf.2.2 x y).trans (mul_le_mul_of_nonneg_right hστ (Real.rpow_nonneg dist_nonneg α))⟩
lemma IsRealHolderOnWith.mono {α σ τ : ℝ} {f : X → Y} {A B : Set X}
    (hf : IsRealHolderOnWith α σ f A) (hστ : σ ≤ τ) (hBA : B ⊆ A) : IsRealHolderOnWith α τ f B :=
  ⟨hf.1, hf.2.1.trans hστ, fun x hx y hy ↦ (hf.2.2 x (hBA hx) y (hBA hy)).trans
    (mul_le_mul_of_nonneg_right hστ (Real.rpow_nonneg dist_nonneg α))⟩
lemma isRealHolderWith_const {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 ≤ σ) (y₀ : Y) :
    IsRealHolderWith α σ (Function.const X y₀) :=
  ⟨hα, hσ, fun _ _ ↦ by simp [mul_nonneg hσ (Real.rpow_nonneg dist_nonneg α)]⟩

/-- Bridge from `IsRealHolderOnWith` to `HolderOnWith` with `ℝ≥0` parameters. -/
theorem IsRealHolderOnWith.holderOnWith {α σ : ℝ} {f : X → Y} {A : Set X}
    (hf : IsRealHolderOnWith α σ f A) : HolderOnWith σ.toNNReal α.toNNReal f A :=
  HolderOnWith.of_dist_le fun _ hx _ hy ↦ by
    rw [Real.coe_toNNReal σ hf.2.1, Real.coe_toNNReal α hf.1.1.le]; exact hf.dist_le_mul hx hy
/-- Equivalence of `IsRealHolderOnWith α σ f A` with `HolderOnWith σ.toNNReal α.toNNReal f A`. -/
theorem isRealHolderOnWith_iff_holderOnWith {α σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealHolderOnWith α σ f A ↔
      α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ HolderOnWith σ.toNNReal α.toNNReal f A := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.1, hf.holderOnWith⟩,
    fun ⟨hα, hσ, hf⟩ ↦ ⟨hα, hσ, fun x hx y hy ↦ ?_⟩⟩
  simpa only [Real.coe_toNNReal σ hσ, Real.coe_toNNReal α hα.1.le] using hf.dist_le hx hy
lemma isRealHolderOnWith_of_holderOnWith {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : HolderOnWith C r f A) :
    IsRealHolderOnWith (r : ℝ) (C : ℝ) f A :=
  ⟨⟨NNReal.coe_pos.mpr hr0, NNReal.coe_le_coe.mpr hr1⟩, C.coe_nonneg,
    fun _ hx _ hy ↦ hf.dist_le hx hy⟩
/-- Bridge from `IsRealHolderWith` to `HolderWith` with `ℝ≥0` parameters. -/
theorem IsRealHolderWith.holderWith {α σ : ℝ} {f : X → Y}
    (hf : IsRealHolderWith α σ f) : HolderWith σ.toNNReal α.toNNReal f :=
  holderOnWith_univ.mp (hf.isRealHolderOnWith Set.univ).holderOnWith
/-- Equivalence of `IsRealHolderWith α σ f` with `HolderWith σ.toNNReal α.toNNReal f`. -/
theorem isRealHolderWith_iff_holderWith {α σ : ℝ} {f : X → Y} :
    IsRealHolderWith α σ f ↔
      α ∈ Set.Ioc 0 1 ∧ 0 ≤ σ ∧ HolderWith σ.toNNReal α.toNNReal f := by
  rw [← isRealHolderOnWith_univ, isRealHolderOnWith_iff_holderOnWith, holderOnWith_univ]
lemma isRealHolderWith_of_holderWith {C r : ℝ≥0} {f : X → Y}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : HolderWith C r f) : IsRealHolderWith (r : ℝ) (C : ℝ) f :=
  ⟨⟨NNReal.coe_pos.mpr hr0, NNReal.coe_le_coe.mpr hr1⟩, C.coe_nonneg, hf.dist_le⟩

/-- Every globally `(α, σ)`-Hölder map (with `α ∈ (0, 1]`) is uniformly continuous. -/
theorem IsRealHolderWith.uniformContinuous {α σ : ℝ} {f : X → Y}
    (hf : IsRealHolderWith α σ f) : UniformContinuous f :=
  hf.holderWith.uniformContinuous (Real.toNNReal_pos.mpr hf.alpha_pos)
lemma IsRealHolderWith.continuous {α σ : ℝ} {f : X → Y} (hf : IsRealHolderWith α σ f) :
    Continuous f := hf.uniformContinuous.continuous
lemma IsRealHolderOnWith.uniformContinuousOn {α σ : ℝ} {f : X → Y} {A : Set X}
    (hf : IsRealHolderOnWith α σ f A) : UniformContinuousOn f A :=
  hf.holderOnWith.uniformContinuousOn (Real.toNNReal_pos.mpr hf.1.1)
/-- Hölder continuity of order `1` with constant `σ` coincides with `σ`-Lipschitz continuity. -/
@[grind =] theorem isRealHolderWith_one_iff {σ : ℝ} {f : X → Y} :
    IsRealHolderWith 1 σ f ↔ IsRealLipschitzWith σ f := by
  simp only [isRealHolderWith_iff, isRealLipschitzWith_iff, Set.mem_Ioc, zero_lt_one, le_refl,
    and_self, true_and, Real.rpow_one]
/-- Subset Hölder continuity of order `1` coincides with subset `σ`-Lipschitz continuity. -/
@[grind =] theorem isRealHolderOnWith_one_iff {σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealHolderOnWith 1 σ f A ↔ IsRealLipschitzOnWith σ f A := by
  simp only [isRealHolderOnWith_iff, isRealLipschitzOnWith_iff, Set.mem_Ioc, zero_lt_one, le_refl,
    and_self, true_and, Real.rpow_one]
end RealHolder

/-- The set $\mathrm{H\ddot{o}l}(X, Y, \alpha, \sigma)$ of `(α, σ)`-Hölder maps `X → Y`. -/
def holderWithSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (α σ : ℝ) : Set (X → Y) := {f : X → Y | IsRealHolderWith α σ f}
/-- The set $\mathrm{H\ddot{o}l}(X, Y, \alpha) = \bigcup_{\sigma \ge 0}
\mathrm{H\ddot{o}l}(X, Y, \alpha, \sigma)$ of `α`-Hölder maps `X → Y`. -/
def holderSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (α : ℝ) : Set (X → Y) :=
  ⋃ σ ≥ (0 : ℝ), holderWithSet X Y α σ
lemma holderWithSet_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (α σ : ℝ) :
    holderWithSet X Y α σ = {f : X → Y | IsRealHolderWith α σ f} := by rfl
lemma holderSet_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (α : ℝ) :
    holderSet X Y α = ⋃ σ ≥ (0 : ℝ), holderWithSet X Y α σ := by rfl
@[simp, grind =] lemma mem_holderWithSet_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α σ : ℝ} {f : X → Y} :
    f ∈ holderWithSet X Y α σ ↔ IsRealHolderWith α σ f := Iff.rfl
/-- A map belongs to `holderSet X Y α` iff it is `(α, σ)`-Hölder for some real constant `σ`. -/
@[simp, grind =] theorem mem_holderSet_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α : ℝ} {f : X → Y} :
    f ∈ holderSet X Y α ↔ ∃ σ : ℝ, IsRealHolderWith α σ f := by
  simp only [holderSet_def, Set.mem_iUnion, mem_holderWithSet_iff, exists_prop]
  exact ⟨fun ⟨σ, _, hf⟩ ↦ ⟨σ, hf⟩, fun ⟨σ, hf⟩ ↦ ⟨σ, hf.2.1, hf⟩⟩
/-- Set identity $\mathrm{H\ddot{o}l}(X, Y, 1, \sigma) = \mathrm{Lip}(X, Y, \sigma)$. -/
theorem holderWithSet_one_eq_lipWithSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (σ : ℝ) : holderWithSet X Y 1 σ = lipWithSet X Y σ := by
  ext f; simp only [mem_holderWithSet_iff, mem_lipWithSet_iff, isRealHolderWith_one_iff]
/-- Set identity $\mathrm{H\ddot{o}l}(X, Y, 1) = \mathrm{Lip}(X, Y)$. -/
theorem holderSet_one_eq_lipSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    holderSet X Y 1 = lipSet X Y := by
  rw [holderSet_def, lipSet_eq_iUnion]; simp_rw [holderWithSet_one_eq_lipWithSet]

/-! ### Moduli of continuity and `ν`-continuous function spaces -/

/-- A constructive modulus of continuity on `ℝ≥0` (`[0, +∞)`): `ν 0 = 0`, subadditivity, strict
monotonicity, and uniform continuity on every bounded subset of `ℝ≥0`. -/
def IsModulusOfContinuity (ν : ℝ≥0 → ℝ≥0) : Prop :=
  ν 0 = 0 ∧ (∀ x y : ℝ≥0, ν (x + y) ≤ ν x + ν y) ∧ StrictMono ν ∧
    ∀ B : Set ℝ≥0, Bornology.IsBounded B → UniformContinuousOn ν B
lemma isModulusOfContinuity_def (ν : ℝ≥0 → ℝ≥0) :
    IsModulusOfContinuity ν = (ν 0 = 0 ∧ (∀ x y : ℝ≥0, ν (x + y) ≤ ν x + ν y) ∧ StrictMono ν ∧
      ∀ B : Set ℝ≥0, Bornology.IsBounded B → UniformContinuousOn ν B) := by rfl
@[simp, grind =] lemma isModulusOfContinuity_iff {ν : ℝ≥0 → ℝ≥0} :
    IsModulusOfContinuity ν ↔ ν 0 = 0 ∧ (∀ x y : ℝ≥0, ν (x + y) ≤ ν x + ν y) ∧ StrictMono ν ∧
      ∀ B : Set ℝ≥0, Bornology.IsBounded B → UniformContinuousOn ν B := Iff.rfl
lemma IsModulusOfContinuity.map_zero {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) : ν 0 = 0 :=
  hν.1
lemma IsModulusOfContinuity.add_le {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) (x y : ℝ≥0) :
    ν (x + y) ≤ ν x + ν y := hν.2.1 x y
lemma IsModulusOfContinuity.strictMono {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) :
    StrictMono ν := hν.2.2.1
lemma IsModulusOfContinuity.uniformContinuousOn_of_isBounded {ν : ℝ≥0 → ℝ≥0}
    (hν : IsModulusOfContinuity ν) {B : Set ℝ≥0} (hB : Bornology.IsBounded B) :
    UniformContinuousOn ν B := hν.2.2.2 B hB
/-- Every modulus of continuity is nondecreasing (`Monotone ν`). -/
theorem IsModulusOfContinuity.monotone {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) :
    Monotone ν := hν.strictMono.monotone
lemma IsModulusOfContinuity.pos_of_pos {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {t : ℝ≥0} (ht : 0 < t) : 0 < ν t := hν.map_zero ▸ hν.strictMono ht
lemma IsModulusOfContinuity.eq_zero_iff {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {t : ℝ≥0} : ν t = 0 ↔ t = 0 :=
  ⟨fun ht ↦ hν.strictMono.injective (ht.trans hν.map_zero.symm), fun ht ↦ ht.symm ▸ hν.map_zero⟩

private lemma dist_le_apply_nndist_of_monotone_of_add_le {ν : ℝ≥0 → ℝ≥0}
    (hmono : Monotone ν) (hadd : ∀ x y : ℝ≥0, ν (x + y) ≤ ν x + ν y) (x y : ℝ≥0) :
    dist (ν x) (ν y) ≤ (ν (nndist x y) : ℝ) := by
  have hle (a b : ℝ≥0) (hab : a ≤ b) : dist (ν a) (ν b) ≤ (ν (nndist a b) : ℝ) := by
    have hdiff : b - a = nndist a b := NNReal.coe_injective <| by
      rw [NNReal.coe_sub hab, coe_nndist, NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
    have hub : ν b ≤ ν a + ν (nndist a b) := by
      have h := hadd a (b - a); rwa [add_tsub_cancel_of_le hab, hdiff] at h
    have hub_r : (ν b : ℝ) ≤ (ν a : ℝ) + (ν (nndist a b) : ℝ) := by exact_mod_cast hub
    rw [NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmono hab)))]; linarith
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy
  · rw [dist_comm, nndist_comm]; exact hle y x hyx

/-- Subadditive-monotone oscillation bound `dist (ν x) (ν y) ≤ ν (nndist x y)`. -/
theorem IsModulusOfContinuity.dist_le {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    (x y : ℝ≥0) : dist (ν x) (ν y) ≤ (ν (nndist x y) : ℝ) :=
  dist_le_apply_nndist_of_monotone_of_add_le hν.monotone hν.add_le x y
/-- Every modulus of continuity `ν : ℝ≥0 → ℝ≥0` is globally uniformly continuous on `ℝ≥0`. -/
theorem IsModulusOfContinuity.uniformContinuous {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) :
    UniformContinuous ν := by
  have hucIcc := Metric.uniformContinuousOn_iff.mp
    (hν.uniformContinuousOn_of_isBounded (isBounded_Icc (0 : ℝ≥0) 1))
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hucIcc ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun {x y} hlt ↦ (hν.dist_le x y).trans_lt ?_⟩
  have ht_mem : nndist x y ∈ Set.Icc (0 : ℝ≥0) 1 :=
    ⟨zero_le, NNReal.coe_le_coe.mp (hlt.trans_le (min_le_right δ₁ 1)).le⟩
  have hd0 : dist (nndist x y) (0 : ℝ≥0) < δ₁ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
      coe_nndist]; exact hlt.trans_le (min_le_left δ₁ 1)
  simpa only [hν.map_zero, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg _)] using hδ₁ (nndist x y) ht_mem 0 ⟨le_rfl, zero_le_one⟩ hd0
/-- Any map satisfying `dist (f x) (f y) ≤ ν (nndist x y)` for a modulus of continuity `ν` is
uniformly continuous. -/
theorem uniformContinuous_of_dist_le_modulus {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) {f : X → Y}
    (hf : ∀ x y : X, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ)) : UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hν.uniformContinuous ε hε
  refine ⟨δ, hδ_pos, fun {x y} hlt ↦ (hf x y).trans_lt ?_⟩
  have hd0 : dist (nndist x y) (0 : ℝ≥0) < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
      coe_nndist]; exact hlt
  simpa only [hν.map_zero, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg _)] using hδ hd0

section ModulusContinuousMaps
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` is `ν`-continuous (`f ∈ S(X, Y, ν)`) if it is uniformly continuous and
satisfies `dist (f x) (f y) ≤ ν (nndist x y)` for all `x, y : X`. -/
def IsModulusContinuousWith (ν : ℝ≥0 → ℝ≥0) (f : X → Y) : Prop :=
  UniformContinuous f ∧ ∀ x y : X, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ)
/-- Subset `ν`-continuity on `A ⊆ X`: uniform continuity on `A` and pairwise `ν`-bound on `A`. -/
def IsModulusContinuousOnWith (ν : ℝ≥0 → ℝ≥0) (f : X → Y) (A : Set X) : Prop :=
  UniformContinuousOn f A ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ)
lemma isModulusContinuousWith_def (ν : ℝ≥0 → ℝ≥0) (f : X → Y) :
    IsModulusContinuousWith ν f =
      (UniformContinuous f ∧ ∀ x y : X, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ)) := by rfl
@[simp, grind =] lemma isModulusContinuousWith_iff {ν : ℝ≥0 → ℝ≥0} {f : X → Y} :
    IsModulusContinuousWith ν f ↔
      UniformContinuous f ∧ ∀ x y : X, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ) := Iff.rfl
lemma isModulusContinuousOnWith_def (ν : ℝ≥0 → ℝ≥0) (f : X → Y) (A : Set X) :
    IsModulusContinuousOnWith ν f A = (UniformContinuousOn f A ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ)) := by rfl
@[simp, grind =] lemma isModulusContinuousOnWith_iff {ν : ℝ≥0 → ℝ≥0} {f : X → Y} {A : Set X} :
    IsModulusContinuousOnWith ν f A ↔ UniformContinuousOn f A ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ) := Iff.rfl
lemma IsModulusContinuousWith.uniformContinuous {ν : ℝ≥0 → ℝ≥0} {f : X → Y}
    (hf : IsModulusContinuousWith ν f) : UniformContinuous f := hf.1
lemma IsModulusContinuousWith.continuous {ν : ℝ≥0 → ℝ≥0} {f : X → Y}
    (hf : IsModulusContinuousWith ν f) : Continuous f := hf.1.continuous
lemma IsModulusContinuousWith.dist_le {ν : ℝ≥0 → ℝ≥0} {f : X → Y}
    (hf : IsModulusContinuousWith ν f) (x y : X) :
    dist (f x) (f y) ≤ (ν (nndist x y) : ℝ) := hf.2 x y
lemma isModulusContinuousWith_const (ν : ℝ≥0 → ℝ≥0) (y₀ : Y) :
    IsModulusContinuousWith ν (Function.const X y₀) :=
  ⟨uniformContinuous_const, fun _ _ ↦ by simp⟩
lemma isModulusContinuousWith_real_iff {ν : ℝ≥0 → ℝ≥0} {f : X → ℝ} :
    IsModulusContinuousWith ν f ↔
      UniformContinuous f ∧ ∀ x y : X, |f x - f y| ≤ (ν (nndist x y) : ℝ) := by
  simp only [isModulusContinuousWith_iff, Real.dist_eq]
/-- Subset restriction equivalence for `IsModulusContinuousOnWith`. -/
theorem isModulusContinuousOnWith_iff_restrict {ν : ℝ≥0 → ℝ≥0} {f : X → Y} {A : Set X} :
    IsModulusContinuousOnWith ν f A ↔ IsModulusContinuousWith ν (A.domRestrict f) := by
  rw [isModulusContinuousOnWith_iff, isModulusContinuousWith_iff,
    uniformContinuousOn_iff_restrict]
  exact and_congr_right' (by simp only [Subtype.forall, Set.domRestrict_apply, Subtype.nndist_eq])
/-- When `ν` is a modulus of continuity, `IsModulusContinuousWith ν f` reduces to the pairwise
bound `dist (f x) (f y) ≤ ν (nndist x y)`. -/
theorem isModulusContinuousWith_iff_of_isModulusOfContinuity {ν : ℝ≥0 → ℝ≥0}
    (hν : IsModulusOfContinuity ν) {f : X → Y} :
    IsModulusContinuousWith ν f ↔ ∀ x y : X, dist (f x) (f y) ≤ (ν (nndist x y) : ℝ) :=
  ⟨fun hf ↦ hf.2, fun hf ↦ ⟨uniformContinuous_of_dist_le_modulus hν hf, hf⟩⟩
end ModulusContinuousMaps

/-- The set $S(X, Y, \nu)$ of `ν`-continuous maps from `X` to `Y`. -/
def modulusContinuousSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ν : ℝ≥0 → ℝ≥0) : Set (X → Y) := {f : X → Y | IsModulusContinuousWith ν f}
lemma modulusContinuousSet_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ν : ℝ≥0 → ℝ≥0) :
    modulusContinuousSet X Y ν = {f : X → Y | IsModulusContinuousWith ν f} := by rfl
@[simp, grind =] lemma mem_modulusContinuousSet_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ν : ℝ≥0 → ℝ≥0} {f : X → Y} :
    f ∈ modulusContinuousSet X Y ν ↔ IsModulusContinuousWith ν f := Iff.rfl

/-! ### Linear and concave power moduli (`linearModulus` and `holderModulus`) -/

/-- Linear modulus `ν₁(t) = σ.toNNReal * t` on `ℝ≥0` (vanishing for `σ ≤ 0` via `toNNReal`). -/
noncomputable def linearModulus (σ : ℝ) : ℝ≥0 → ℝ≥0 := fun t ↦ σ.toNNReal * t
lemma linearModulus_def (σ : ℝ) : linearModulus σ = fun t ↦ σ.toNNReal * t := by rfl
@[simp, grind =] lemma linearModulus_apply (σ : ℝ) (t : ℝ≥0) :
    linearModulus σ t = σ.toNNReal * t := by rfl
lemma coe_linearModulus_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ≥0) :
    (linearModulus σ t : ℝ) = σ * (t : ℝ) := by
  rw [linearModulus_apply, NNReal.coe_mul, Real.coe_toNNReal σ hσ]
/-- For every `σ > 0`, `linearModulus σ` (`t ↦ σ.toNNReal * t`) is a modulus of continuity. -/
theorem isModulusOfContinuity_linearModulus {σ : ℝ} (hσ : 0 < σ) :
    IsModulusOfContinuity (linearModulus σ) := by
  refine ⟨by simp, fun _ _ ↦ by simp [mul_add],
    fun _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (Real.toNNReal_pos.mpr hσ), fun _ _ ↦ ?_⟩
  exact (LipschitzWith.of_dist_le_mul (K := σ.toNNReal) fun _ _ ↦ by
    simp only [linearModulus_apply, NNReal.dist_eq, NNReal.coe_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg _), le_rfl]).uniformContinuous.uniformContinuousOn
/-- Sharp characterization: `linearModulus σ` is a modulus of continuity iff `0 < σ`. -/
@[grind =] theorem isModulusOfContinuity_linearModulus_iff {σ : ℝ} :
    IsModulusOfContinuity (linearModulus σ) ↔ 0 < σ :=
  ⟨fun h ↦ by simpa only [linearModulus_apply, mul_one, Real.toNNReal_pos] using
      h.pos_of_pos zero_lt_one, isModulusOfContinuity_linearModulus⟩
/-- For any `σ ≥ 0`, $S(X, Y, \nu_1) = \mathrm{Lip}(X, Y, \sigma)$ where $\nu_1(t) = \sigma t$. -/
theorem modulusContinuousSet_linearModulus_eq_lipWithSet (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {σ : ℝ} (hσ : 0 ≤ σ) :
    modulusContinuousSet X Y (linearModulus σ) = lipWithSet X Y σ := by
  ext f; simp only [mem_modulusContinuousSet_iff, isModulusContinuousWith_iff, mem_lipWithSet_iff]
  refine ⟨fun hf ↦ isRealLipschitzWith_iff.mpr ⟨hσ, fun x y ↦ ?_⟩,
    fun hf ↦ ⟨hf.uniformContinuous, fun x y ↦ ?_⟩⟩
  · simpa only [coe_linearModulus_of_nonneg hσ, coe_nndist] using hf.2 x y
  · simpa only [coe_linearModulus_of_nonneg hσ, coe_nndist] using hf.dist_le_mul x y

/-- Every concave real function `f` on `[0, +∞)` with `f 0 = 0` is subadditive on `[0, +∞)`. -/
theorem add_le_of_concaveOn_Ici_zero {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x + y) ≤ f x + f y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy0 | hxy_pos
  · rw [show x = 0 by linarith, show y = 0 by linarith, add_zero, hf0, add_zero]
  · have hpart (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = x + y) :
        (u / (x + y)) * f (x + y) ≤ f u := by
      have hab : u / (x + y) + v / (x + y) = 1 := by rw [← add_div, huv, div_self hxy_pos.ne']
      simpa only [smul_eq_mul, hf0, mul_zero, add_zero, div_mul_cancel₀ u hxy_pos.ne'] using
        hf.2 (Set.mem_Ici.mpr hxy_pos.le) (Set.mem_Ici.mpr le_rfl)
          (div_nonneg hu hxy_pos.le) (div_nonneg hv hxy_pos.le) hab
    calc f (x + y)
      _ = ((x + y) / (x + y)) * f (x + y) := by rw [div_self hxy_pos.ne', one_mul]
      _ = (x / (x + y)) * f (x + y) + (y / (x + y)) * f (x + y) := by rw [add_div, add_mul]
      _ ≤ f x + f y := add_le_add (hpart x y hx hy rfl) (hpart y x hy hx (add_comm y x))
/-- For `α ∈ (0, 1]` and `σ ≥ 0`, the power map `t ↦ σ * t ^ α` is concave on `[0, +∞)`. -/
theorem concaveOn_mul_rpow {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 ≤ σ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ σ * t ^ α) := by
  simpa only [smul_eq_mul] using (Real.concaveOn_rpow hα.1.le hα.2).smul hσ
/-- Subadditivity of `t ↦ t ^ α` on `ℝ≥0` for `α ∈ (0, 1]`, deduced from concavity. -/
theorem rpow_add_le_add_rpow_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (x y : ℝ≥0) :
    (x + y) ^ α ≤ x ^ α + y ^ α := by
  rw [← NNReal.coe_le_coe]; push_cast
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) := by
    simpa only [one_mul] using concaveOn_mul_rpow hα zero_le_one
  exact add_le_of_concaveOn_Ici_zero hconc (Real.zero_rpow hα.1.ne') x.coe_nonneg y.coe_nonneg

/-- Hölder power modulus `ν₂(t) = σ.toNNReal * t ^ α` on `ℝ≥0` (vanishing for `σ ≤ 0`). -/
noncomputable def holderModulus (α σ : ℝ) : ℝ≥0 → ℝ≥0 := fun t ↦ σ.toNNReal * t ^ α
lemma holderModulus_def (α σ : ℝ) : holderModulus α σ = fun t ↦ σ.toNNReal * t ^ α := by rfl
@[simp, grind =] lemma holderModulus_apply (α σ : ℝ) (t : ℝ≥0) :
    holderModulus α σ t = σ.toNNReal * t ^ α := by rfl
lemma coe_holderModulus_of_nonneg (α : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ≥0) :
    (holderModulus α σ t : ℝ) = σ * (t : ℝ) ^ α := by
  rw [holderModulus_apply, NNReal.coe_mul, Real.coe_toNNReal σ hσ, NNReal.coe_rpow]
/-- Concavity of `holderModulus α σ` on `ℝ≥0` for `α ∈ (0, 1]`. -/
theorem concaveOn_holderModulus {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (σ : ℝ) :
    ConcaveOn ℝ≥0 Set.univ (holderModulus α σ) := by
  simpa only [holderModulus_def, smul_eq_mul] using
    (NNReal.concaveOn_rpow hα.1.le hα.2).smul (zero_le : 0 ≤ σ.toNNReal)
/-- Subadditivity of `holderModulus α σ` on `ℝ≥0` for `α ∈ (0, 1]`. -/
theorem holderModulus_add_le {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (σ : ℝ) (x y : ℝ≥0) :
    holderModulus α σ (x + y) ≤ holderModulus α σ x + holderModulus α σ y := by
  simp only [holderModulus_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow_of_mem_Ioc hα x y) zero_le
/-- For `α ∈ (0, 1]` and `σ ≥ 0`, `holderModulus α σ` is itself `(α, σ)`-Hölder on `ℝ≥0`. -/
theorem isRealHolderWith_holderModulus {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 ≤ σ) :
    IsRealHolderWith α σ (holderModulus α σ) := by
  have hmono : Monotone (holderModulus α σ) := fun _ _ hxy ↦
    mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hxy hα.1.le) zero_le
  refine ⟨hα, hσ, fun x y ↦ ?_⟩
  simpa only [coe_holderModulus_of_nonneg α hσ, coe_nndist] using
    dist_le_apply_nndist_of_monotone_of_add_le hmono (holderModulus_add_le hα σ) x y
/-- For `α ∈ (0, 1]` and `σ > 0`, `holderModulus α σ` is a modulus of continuity. -/
theorem isModulusOfContinuity_holderModulus {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 < σ) :
    IsModulusOfContinuity (holderModulus α σ) :=
  ⟨by simp [NNReal.zero_rpow hα.1.ne'], holderModulus_add_le hα σ, fun _ _ hxy ↦
    mul_lt_mul_of_pos_left (NNReal.rpow_lt_rpow hxy hα.1) (Real.toNNReal_pos.mpr hσ),
    fun _ _ ↦ (isRealHolderWith_holderModulus hα hσ.le).uniformContinuous.uniformContinuousOn⟩
/-- For `α ∈ (0, 1]`, `holderModulus α σ` is a modulus of continuity iff `0 < σ`. -/
theorem isModulusOfContinuity_holderModulus_iff {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    IsModulusOfContinuity (holderModulus α σ) ↔ 0 < σ :=
  ⟨fun h ↦ by simpa only [holderModulus_apply, NNReal.one_rpow, mul_one, Real.toNNReal_pos] using
      h.pos_of_pos zero_lt_one, isModulusOfContinuity_holderModulus hα⟩
/-- For `α ∈ (0, 1]` and `σ ≥ 0`, $S(X, Y, \nu_2) = \mathrm{H\ddot{o}l}(X, Y, \alpha, \sigma)$
where $\nu_2(t) = \sigma t^\alpha$. -/
theorem modulusContinuousSet_holderModulus_eq_holderWithSet (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 ≤ σ) :
    modulusContinuousSet X Y (holderModulus α σ) = holderWithSet X Y α σ := by
  ext f; simp only [mem_modulusContinuousSet_iff, isModulusContinuousWith_iff,
    mem_holderWithSet_iff]
  refine ⟨fun hf ↦ ⟨hα, hσ, fun x y ↦ ?_⟩, fun hf ↦ ⟨hf.uniformContinuous, fun x y ↦ ?_⟩⟩
  · simpa only [coe_holderModulus_of_nonneg α hσ, coe_nndist] using hf.2 x y
  · simpa only [coe_holderModulus_of_nonneg α hσ, coe_nndist] using hf.dist_le_mul x y
lemma isModulusContinuousWith_holderModulus_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 ≤ σ) {f : X → Y} :
    IsModulusContinuousWith (holderModulus α σ) f ↔ IsRealHolderWith α σ f := by
  simpa only [mem_modulusContinuousSet_iff, mem_holderWithSet_iff] using
    Set.ext_iff.mp (modulusContinuousSet_holderModulus_eq_holderWithSet X Y hα hσ) f

/-! ### Constructive `ν`-McShane--Whitney pairs and extension theorem -/

section ModulusMcShaneWhitney
variable {X : Type*} [PseudoMetricSpace X]

/-- Lower `ν`-McShane--Whitney extension $g^*_\nu : X \to \mathbb{R}$ of `g : A → ℝ` from
`A : Set X` to `X`, defined at `x` as `sSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ))`
(defaulting to `0` if `A` is empty or the range is unbounded above). -/
noncomputable def modulusLowerExt (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) (x : X) : ℝ :=
  sSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ))
/-- Upper `ν`-McShane--Whitney extension ${}^*g_\nu : X \to \mathbb{R}$ of `g : A → ℝ` from
`A : Set X` to `X`, defined at `x` as `sInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ))`
(defaulting to `0` if `A` is empty or the range is unbounded below). -/
noncomputable def modulusUpperExt (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) (x : X) : ℝ :=
  sInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ))
/-- Constructive `ν`-McShane--Whitney pair predicate on `(X, A)`: for every `ν`-continuous
`g : A → ℝ` and `x : X`, `{g a - ν (nndist x a) | a : A}` and `{g a + ν (nndist x a) | a : A}`
admit constructive suprema and infima in `ℝ`, respectively. -/
def IsModulusMWPair (ν : ℝ≥0 → ℝ≥0) (A : Set X) : Prop :=
  ∀ g : A → ℝ, IsModulusContinuousWith ν g → ∀ x : X,
    (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ)) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ)) i)
lemma modulusLowerExt_def (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) :
    modulusLowerExt A ν g =
      fun x : X ↦ sSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ)) := by rfl
lemma modulusLowerExt_apply (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) (x : X) :
    modulusLowerExt A ν g x = sSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ)) := by rfl
lemma modulusUpperExt_def (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) :
    modulusUpperExt A ν g =
      fun x : X ↦ sInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ)) := by rfl
lemma modulusUpperExt_apply (A : Set X) (ν : ℝ≥0 → ℝ≥0) (g : A → ℝ) (x : X) :
    modulusUpperExt A ν g x = sInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ)) := by rfl
lemma isModulusMWPair_def (ν : ℝ≥0 → ℝ≥0) (A : Set X) :
    IsModulusMWPair ν A = (∀ g : A → ℝ, IsModulusContinuousWith ν g → ∀ x : X,
      (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ)) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ)) i)) := by rfl
@[simp, grind =] lemma isModulusMWPair_iff {ν : ℝ≥0 → ℝ≥0} {A : Set X} :
    IsModulusMWPair ν A ↔ ∀ g : A → ℝ, IsModulusContinuousWith ν g → ∀ x : X,
      (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ)) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ)) i) := Iff.rfl

/-- For a `ν`-MW-pair `(X, A)` and `g ∈ S(A, ν)`, `modulusLowerExt A ν g x` is the constructive
supremum of `{g a - ν (nndist x a) | a : A}`. -/
theorem IsModulusMWPair.isConstructiveSup_modulusLowerExt {ν : ℝ≥0 → ℝ≥0} {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) (x : X) :
    IsConstructiveSup (Set.range fun a : A ↦ g a - (ν (nndist x a) : ℝ))
      (modulusLowerExt A ν g x) := by
  obtain ⟨s, hs⟩ := (hMW g hg x).1; rwa [modulusLowerExt_apply, hs.csSup_eq]
/-- For a `ν`-MW-pair `(X, A)` and `g ∈ S(A, ν)`, `modulusUpperExt A ν g x` is the constructive
infimum of `{g a + ν (nndist x a) | a : A}`. -/
theorem IsModulusMWPair.isConstructiveInf_modulusUpperExt {ν : ℝ≥0 → ℝ≥0} {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) (x : X) :
    IsConstructiveInf (Set.range fun a : A ↦ g a + (ν (nndist x a) : ℝ))
      (modulusUpperExt A ν g x) := by
  obtain ⟨i, hi⟩ := (hMW g hg x).2; rwa [modulusUpperExt_apply, hi.csInf_eq]
lemma IsModulusMWPair.nonempty [Nonempty X] {ν : ℝ≥0 → ℝ≥0} {A : Set X}
    (hMW : IsModulusMWPair ν A) : A.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨_, hs⟩ := (hMW (Function.const A 0) (isModulusContinuousWith_const ν 0) x).1
  obtain ⟨_, ⟨a, rfl⟩⟩ := hs.nonempty; exact ⟨a.1, a.2⟩
lemma not_isModulusMWPair_empty [Nonempty X] (ν : ℝ≥0 → ℝ≥0) :
    ¬ IsModulusMWPair ν (∅ : Set X) := fun hMW ↦ Set.not_nonempty_empty hMW.nonempty

/-- Every nonempty totally bounded subset `A ⊆ X` forms a `ν`-McShane--Whitney pair `(X, A)` for
any modulus of continuity `ν` (under standard Lean axioms), proved via boundedness of `d_x(A)` in
`ℝ≥0` and uniform continuity of `ν ∘ d_x`. -/
theorem isModulusMWPair_of_totallyBounded {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {A : Set X} (hAne : A.Nonempty) (hAtb : TotallyBounded A) : IsModulusMWPair ν A := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hAtb_univ : TotallyBounded (Set.univ : Set A) := by
    have hpre := totallyBounded_preimage
      (isUniformEmbedding_subtype_val (p := (· ∈ A))).isUniformInducing hAtb
    rwa [show (Subtype.val : A → X) ⁻¹' A = Set.univ from
      Set.ext fun a ↦ iff_of_true a.2 trivial] at hpre
  intro g hg x; let dx : A → ℝ≥0 := fun a ↦ nndist x a
  have hdx_uc : UniformContinuous dx := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simp only [dx, NNReal.coe_one, one_mul, Subtype.dist_eq, NNReal.dist_eq, coe_nndist,
      dist_comm x]; exact abs_dist_sub_le a.1 b.1 x).uniformContinuous
  have hbdd_dx : Bornology.IsBounded (Set.range dx) := by
    rw [← Set.image_univ]; exact (hAtb_univ.image hdx_uc).isBounded
  have hν_on := Metric.uniformContinuousOn_iff.mp (hν.uniformContinuousOn_of_isBounded hbdd_dx)
  have hνdx_uc : UniformContinuous (fun a : A ↦ (ν (nndist x a) : ℝ)) :=
    NNReal.isometry_coe.uniformContinuous.comp <| Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := hν_on ε hε
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hdx_uc δ hδ_pos
      exact ⟨η, hη_pos, fun {a b} hab ↦ hδ (dx a) ⟨a, rfl⟩ (dx b) ⟨b, rfl⟩ (hη hab)⟩
  exact ⟨exists_isConstructiveSup_of_nonempty_of_bddAbove ⟨_, ⟨⟨a₀, ha₀⟩, rfl⟩⟩
      (isBounded_range_of_totallyBounded_of_uniformContinuous hAtb_univ
        (hg.uniformContinuous.sub hνdx_uc)).bddAbove,
    exists_isConstructiveInf_of_nonempty_of_bddBelow ⟨_, ⟨⟨a₀, ha₀⟩, rfl⟩⟩
      (isBounded_range_of_totallyBounded_of_uniformContinuous hAtb_univ
        (hg.uniformContinuous.add hνdx_uc)).bddBelow⟩
/-- On a totally bounded pseudometric space `X`, every nonempty `A ⊆ X` forms a `ν`-MW-pair
(under standard Lean axioms). -/
theorem isModulusMWPair_of_totallyBounded_univ {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    (hX : TotallyBounded (Set.univ : Set X)) {A : Set X} (hAne : A.Nonempty) :
    IsModulusMWPair ν A :=
  isModulusMWPair_of_totallyBounded hν hAne (hX.subset (Set.subset_univ A))
/-- If every bounded subset of `X` lies in a totally bounded subset of `X`, every nonempty bounded
`A ⊆ X` forms a `ν`-MW-pair (under standard Lean axioms). -/
theorem isModulusMWPair_of_isBounded_of_exists_totallyBounded {ν : ℝ≥0 → ℝ≥0}
    (hν : IsModulusOfContinuity ν)
    (hloc : ∀ B : Set X, Bornology.IsBounded B → ∃ K : Set X, TotallyBounded K ∧ B ⊆ K)
    {A : Set X} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) : IsModulusMWPair ν A :=
  let ⟨_, hKtb, hAK⟩ := hloc A hAbdd
  isModulusMWPair_of_totallyBounded hν hAne (hKtb.subset hAK)

/-- For a `ν`-MW-pair `(X, A)` and `g ∈ S(A, ν)`, `modulusLowerExt A ν g` belongs to `S(X, ν)`. -/
theorem modulusLowerExt_isModulusContinuousWith {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {A : Set X} (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) :
    IsModulusContinuousWith ν (modulusLowerExt A ν g) := by
  have hstep (x₁ x₂ : X) :
      modulusLowerExt A ν g x₁ ≤ modulusLowerExt A ν g x₂ + (ν (nndist x₁ x₂) : ℝ) := by
    rw [(hMW.isConstructiveSup_modulusLowerExt hg x₁).le_iff]; rintro _ ⟨a, rfl⟩
    have htri : nndist x₂ a ≤ nndist x₁ a + nndist x₁ x₂ := by
      simpa only [nndist_comm x₂ x₁, add_comm] using nndist_triangle x₂ x₁ (a : X)
    have hν_tri : (ν (nndist x₂ a) : ℝ) ≤ (ν (nndist x₁ a) : ℝ) + (ν (nndist x₁ x₂) : ℝ) := by
      exact_mod_cast (hν.monotone htri).trans (hν.add_le (nndist x₁ a) (nndist x₁ x₂))
    linarith [(hMW.isConstructiveSup_modulusLowerExt hg x₂).le_of_mem ⟨a, rfl⟩]
  refine (isModulusContinuousWith_iff_of_isModulusOfContinuity hν).mpr fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨by have h := hstep x₂ x₁; rw [nndist_comm] at h; linarith, by linarith [hstep x₁ x₂]⟩
/-- For a `ν`-MW-pair `(X, A)` and `g ∈ S(A, ν)`, `modulusUpperExt A ν g` belongs to `S(X, ν)`. -/
theorem modulusUpperExt_isModulusContinuousWith {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {A : Set X} (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) :
    IsModulusContinuousWith ν (modulusUpperExt A ν g) := by
  have hstep (x₁ x₂ : X) :
      modulusUpperExt A ν g x₁ - (ν (nndist x₁ x₂) : ℝ) ≤ modulusUpperExt A ν g x₂ := by
    rw [(hMW.isConstructiveInf_modulusUpperExt hg x₂).ge_iff]; rintro _ ⟨a, rfl⟩
    have htri : nndist x₁ a ≤ nndist x₂ a + nndist x₁ x₂ := by
      simpa only [add_comm (nndist x₂ a)] using nndist_triangle x₁ x₂ (a : X)
    have hν_tri : (ν (nndist x₁ a) : ℝ) ≤ (ν (nndist x₂ a) : ℝ) + (ν (nndist x₁ x₂) : ℝ) := by
      exact_mod_cast (hν.monotone htri).trans (hν.add_le (nndist x₂ a) (nndist x₁ x₂))
    linarith [(hMW.isConstructiveInf_modulusUpperExt hg x₁).le_of_mem ⟨a, rfl⟩]
  refine (isModulusContinuousWith_iff_of_isModulusOfContinuity hν).mpr fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨by have h := hstep x₂ x₁; rw [nndist_comm] at h; linarith, by linarith [hstep x₁ x₂]⟩

/-- On `A`, `modulusLowerExt A ν g` restricts to `g`. -/
@[grind =] theorem modulusLowerExt_coe {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) (a₀ : A) :
    modulusLowerExt A ν g a₀ = g a₀ := by
  have hsup := hMW.isConstructiveSup_modulusLowerExt hg a₀
  refine le_antisymm (hsup.le_iff.mpr ?_) ?_
  · rintro _ ⟨a, rfl⟩; have hd := hg.dist_le a a₀
    rw [Real.dist_eq, Subtype.nndist_eq, nndist_comm] at hd; linarith [(abs_le.mp hd).2]
  · simpa only [nndist_self, hν.map_zero, NNReal.coe_zero, sub_zero] using
      hsup.le_of_mem ⟨a₀, rfl⟩
/-- On `A`, `modulusUpperExt A ν g` restricts to `g`. -/
@[grind =] theorem modulusUpperExt_coe {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) (a₀ : A) :
    modulusUpperExt A ν g a₀ = g a₀ := by
  have hinf := hMW.isConstructiveInf_modulusUpperExt hg a₀
  refine le_antisymm ?_ (hinf.ge_iff.mpr ?_)
  · simpa only [nndist_self, hν.map_zero, NNReal.coe_zero, add_zero] using
      hinf.le_of_mem ⟨a₀, rfl⟩
  · rintro _ ⟨a, rfl⟩; have hd := hg.dist_le a₀ a
    rw [Real.dist_eq, Subtype.nndist_eq] at hd; linarith [(abs_le.mp hd).2]

/-- Extremality of the `ν`-McShane--Whitney envelopes: every `ν`-continuous extension `f : X → ℝ`
of `g : A → ℝ` satisfies `modulusLowerExt A ν g x ≤ f x ≤ modulusUpperExt A ν g x`. -/
theorem modulusLowerExt_le_and_le_modulusUpperExt_of_extension {ν : ℝ≥0 → ℝ≥0} {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g)
    {f : X → ℝ} (hf : IsModulusContinuousWith ν f) (hext : ∀ a : A, f a = g a) (x : X) :
    modulusLowerExt A ν g x ≤ f x ∧ f x ≤ modulusUpperExt A ν g x := by
  refine ⟨(hMW.isConstructiveSup_modulusLowerExt hg x).le_iff.mpr ?_,
    (hMW.isConstructiveInf_modulusUpperExt hg x).ge_iff.mpr ?_⟩
  · rintro _ ⟨a, rfl⟩; have hd := hf.dist_le a x
    rw [Real.dist_eq, hext a, nndist_comm] at hd; linarith [(abs_le.mp hd).2]
  · rintro _ ⟨a, rfl⟩; have hd := hf.dist_le x a
    rw [Real.dist_eq, hext a] at hd; linarith [(abs_le.mp hd).2]
/-- Uniqueness of the extremal `ν`-MW extension pair `(modulusLowerExt A ν g,
modulusUpperExt A ν g)`. -/
theorem modulusExt_pair_unique {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν) {A : Set X}
    (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g)
    {hLower hUpper : X → ℝ} (hhL : IsModulusContinuousWith ν hLower)
    (hhU : IsModulusContinuousWith ν hUpper) (hhL_ext : ∀ a : A, hLower a = g a)
    (hhU_ext : ∀ a : A, hUpper a = g a) (hh_bounds : ∀ f : X → ℝ, IsModulusContinuousWith ν f →
      (∀ a : A, f a = g a) → ∀ x : X, hLower x ≤ f x ∧ f x ≤ hUpper x) :
    hLower = modulusLowerExt A ν g ∧ hUpper = modulusUpperExt A ν g :=
  ⟨funext fun x ↦ le_antisymm ((hh_bounds _ (modulusLowerExt_isModulusContinuousWith hν hMW hg)
      (modulusLowerExt_coe hν hMW hg) x).1)
      ((modulusLowerExt_le_and_le_modulusUpperExt_of_extension hMW hg hhL hhL_ext x).1),
    funext fun x ↦ le_antisymm
      ((modulusLowerExt_le_and_le_modulusUpperExt_of_extension hMW hg hhU hhU_ext x).2)
      ((hh_bounds _ (modulusUpperExt_isModulusContinuousWith hν hMW hg)
        (modulusUpperExt_coe hν hMW hg) x).2)⟩

/-- McShane--Whitney extension theorem for `ν`-continuous functions: for any modulus of continuity
`ν`, `ν`-MW-pair `(X, A)`, and `g ∈ S(A, ν)`, `modulusLowerExt A ν g` and `modulusUpperExt A ν g`
are the unique extremal extensions of `g` in `S(X, ν)`. -/
theorem modulusMcShaneWhitney_extension {ν : ℝ≥0 → ℝ≥0} (hν : IsModulusOfContinuity ν)
    {A : Set X} (hMW : IsModulusMWPair ν A) {g : A → ℝ} (hg : IsModulusContinuousWith ν g) :
    IsModulusContinuousWith ν (modulusLowerExt A ν g) ∧
      IsModulusContinuousWith ν (modulusUpperExt A ν g) ∧
      (∀ a : A, modulusLowerExt A ν g a = g a) ∧ (∀ a : A, modulusUpperExt A ν g a = g a) ∧
      (∀ f : X → ℝ, IsModulusContinuousWith ν f → (∀ a : A, f a = g a) →
        ∀ x : X, modulusLowerExt A ν g x ≤ f x ∧ f x ≤ modulusUpperExt A ν g x) ∧
      (∀ hLower hUpper : X → ℝ, IsModulusContinuousWith ν hLower →
        IsModulusContinuousWith ν hUpper → (∀ a : A, hLower a = g a) →
        (∀ a : A, hUpper a = g a) → (∀ f : X → ℝ, IsModulusContinuousWith ν f →
          (∀ a : A, f a = g a) → ∀ x : X, hLower x ≤ f x ∧ f x ≤ hUpper x) →
        hLower = modulusLowerExt A ν g ∧ hUpper = modulusUpperExt A ν g) :=
  ⟨modulusLowerExt_isModulusContinuousWith hν hMW hg,
    modulusUpperExt_isModulusContinuousWith hν hMW hg,
    modulusLowerExt_coe hν hMW hg, modulusUpperExt_coe hν hMW hg,
    fun _ hf hext x ↦ modulusLowerExt_le_and_le_modulusUpperExt_of_extension hMW hg hf hext x,
    fun _ _ hhL hhU hhL_ext hhU_ext hh_bounds ↦
      modulusExt_pair_unique hν hMW hg hhL hhU hhL_ext hhU_ext hh_bounds⟩

/-! ### Specialization to Hölder McShane--Whitney extensions -/

/-- Lower `(α, σ)`-Hölder McShane--Whitney envelope `modulusLowerExt A (holderModulus α σ) g`. -/
noncomputable def holderLowerExt (A : Set X) (α σ : ℝ) (g : A → ℝ) : X → ℝ :=
  modulusLowerExt A (holderModulus α σ) g
/-- Upper `(α, σ)`-Hölder McShane--Whitney envelope `modulusUpperExt A (holderModulus α σ) g`. -/
noncomputable def holderUpperExt (A : Set X) (α σ : ℝ) (g : A → ℝ) : X → ℝ :=
  modulusUpperExt A (holderModulus α σ) g
lemma holderLowerExt_def (A : Set X) (α σ : ℝ) (g : A → ℝ) :
    holderLowerExt A α σ g = modulusLowerExt A (holderModulus α σ) g := by rfl
lemma holderLowerExt_apply (A : Set X) (α σ : ℝ) (g : A → ℝ) (x : X) :
    holderLowerExt A α σ g x = modulusLowerExt A (holderModulus α σ) g x := by rfl
lemma holderUpperExt_def (A : Set X) (α σ : ℝ) (g : A → ℝ) :
    holderUpperExt A α σ g = modulusUpperExt A (holderModulus α σ) g := by rfl
lemma holderUpperExt_apply (A : Set X) (α σ : ℝ) (g : A → ℝ) (x : X) :
    holderUpperExt A α σ g x = modulusUpperExt A (holderModulus α σ) g x := by rfl
lemma holderLowerExt_apply_of_nonneg (A : Set X) (α : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (g : A → ℝ)
    (x : X) : holderLowerExt A α σ g x = sSup (Set.range fun a : A ↦ g a - σ * dist x a ^ α) := by
  simp only [holderLowerExt_apply, modulusLowerExt_apply, coe_holderModulus_of_nonneg α hσ,
    coe_nndist]
lemma holderUpperExt_apply_of_nonneg (A : Set X) (α : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (g : A → ℝ)
    (x : X) : holderUpperExt A α σ g x = sInf (Set.range fun a : A ↦ g a + σ * dist x a ^ α) := by
  simp only [holderUpperExt_apply, modulusUpperExt_apply, coe_holderModulus_of_nonneg α hσ,
    coe_nndist]

/-- Constructive `α`-Hölder McShane--Whitney pair predicate on `(X, A)` for `α ∈ (0, 1]`. -/
def IsHolderMWPair (α : ℝ) (A : Set X) : Prop :=
  α ∈ Set.Ioc 0 1 ∧ ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsRealHolderWith α σ g → ∀ x : X,
    (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a ^ α) s) ∧
      (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a ^ α) i)
lemma isHolderMWPair_def (α : ℝ) (A : Set X) :
    IsHolderMWPair α A = (α ∈ Set.Ioc 0 1 ∧ ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ,
      IsRealHolderWith α σ g → ∀ x : X,
        (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a ^ α) s) ∧
        (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a ^ α) i)) := by rfl
@[simp, grind =] lemma isHolderMWPair_iff {α : ℝ} {A : Set X} :
    IsHolderMWPair α A ↔ α ∈ Set.Ioc 0 1 ∧ ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ,
      IsRealHolderWith α σ g → ∀ x : X,
        (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a ^ α) s) ∧
        (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a ^ α) i) := Iff.rfl
/-- `(X, A)` is an `α`-Hölder MW-pair iff `α ∈ (0, 1]` and `(X, A)` is a `holderModulus α σ`-MW
pair for every `σ > 0`. -/
theorem isHolderMWPair_iff_forall_isModulusMWPair {α : ℝ} {A : Set X} :
    IsHolderMWPair α A ↔
      α ∈ Set.Ioc 0 1 ∧ ∀ σ : ℝ, 0 < σ → IsModulusMWPair (holderModulus α σ) A := by
  refine and_congr_right fun hα ↦ forall₂_congr fun σ hσ ↦ ?_
  simp only [isModulusMWPair_iff, isModulusContinuousWith_holderModulus_iff hα hσ.le,
    coe_holderModulus_of_nonneg α hσ.le, coe_nndist]
lemma IsHolderMWPair.isModulusMWPair {α : ℝ} {A : Set X} (hMW : IsHolderMWPair α A) {σ : ℝ}
    (hσ : 0 < σ) : IsModulusMWPair (holderModulus α σ) A :=
  (isHolderMWPair_iff_forall_isModulusMWPair.mp hMW).2 σ hσ
/-- Every nonempty totally bounded `A ⊆ X` forms a `holderModulus α σ`-MW-pair for `α ∈ (0, 1]`
and `σ > 0` (under standard Lean axioms). -/
theorem isModulusMWPair_holderModulus_of_totallyBounded {α σ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hσ : 0 < σ) {A : Set X} (hAne : A.Nonempty) (hAtb : TotallyBounded A) :
    IsModulusMWPair (holderModulus α σ) A :=
  isModulusMWPair_of_totallyBounded (isModulusOfContinuity_holderModulus hα hσ) hAne hAtb
/-- Every nonempty totally bounded `A ⊆ X` forms an `α`-Hölder MW-pair for `α ∈ (0, 1]` (under
standard Lean axioms). -/
theorem isHolderMWPair_of_totallyBounded {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {A : Set X}
    (hAne : A.Nonempty) (hAtb : TotallyBounded A) : IsHolderMWPair α A :=
  isHolderMWPair_iff_forall_isModulusMWPair.mpr
    ⟨hα, fun _ hσ ↦ isModulusMWPair_holderModulus_of_totallyBounded hα hσ hAne hAtb⟩

/-- Hölder McShane--Whitney extension theorem: for `σ > 0`, any `holderModulus α σ`-MW-pair
`(X, A)`, and any `(α, σ)`-Hölder `g : A → ℝ`, `holderLowerExt A α σ g` and
`holderUpperExt A α σ g` are the unique extremal `(α, σ)`-Hölder extensions of `g` to `X`. -/
theorem holderMcShaneWhitney_extension {α σ : ℝ} (hσ : 0 < σ) {A : Set X}
    (hMW : IsModulusMWPair (holderModulus α σ) A) {g : A → ℝ} (hg : IsRealHolderWith α σ g) :
    IsRealHolderWith α σ (holderLowerExt A α σ g) ∧
      IsRealHolderWith α σ (holderUpperExt A α σ g) ∧
      (∀ a : A, holderLowerExt A α σ g a = g a) ∧ (∀ a : A, holderUpperExt A α σ g a = g a) ∧
      (∀ f : X → ℝ, IsRealHolderWith α σ f → (∀ a : A, f a = g a) →
        ∀ x : X, holderLowerExt A α σ g x ≤ f x ∧ f x ≤ holderUpperExt A α σ g x) ∧
      (∀ hLower hUpper : X → ℝ, IsRealHolderWith α σ hLower → IsRealHolderWith α σ hUpper →
        (∀ a : A, hLower a = g a) → (∀ a : A, hUpper a = g a) →
        (∀ f : X → ℝ, IsRealHolderWith α σ f → (∀ a : A, f a = g a) →
          ∀ x : X, hLower x ≤ f x ∧ f x ≤ hUpper x) →
        hLower = holderLowerExt A α σ g ∧ hUpper = holderUpperExt A α σ g) := by
  have hiffA := isModulusContinuousWith_holderModulus_iff hg.mem_Ioc hσ.le (f := g)
  have hiffX {φ : X → ℝ} := isModulusContinuousWith_holderModulus_iff hg.mem_Ioc hσ.le (f := φ)
  obtain ⟨hL_mod, hU_mod, hL_coe, hU_coe, hbounds, huniq⟩ := modulusMcShaneWhitney_extension
    (isModulusOfContinuity_holderModulus hg.mem_Ioc hσ) hMW (hiffA.mpr hg)
  exact ⟨hiffX.mp hL_mod, hiffX.mp hU_mod, hL_coe, hU_coe,
    fun f hf hext x ↦ hbounds f (hiffX.mpr hf) hext x,
    fun hLower hUpper hhL hhU hhL_ext hhU_ext hh_bounds ↦ huniq hLower hUpper (hiffX.mpr hhL)
      (hiffX.mpr hhU) hhL_ext hhU_ext fun f hf ↦ hh_bounds f (hiffX.mp hf)⟩

/-- Hölder McShane--Whitney extension theorem on nonempty totally bounded subsets (under standard
Lean axioms). -/
theorem holderMcShaneWhitney_extension_of_totallyBounded {α σ : ℝ} (hσ : 0 < σ) {A : Set X}
    (hAne : A.Nonempty) (hAtb : TotallyBounded A) {g : A → ℝ} (hg : IsRealHolderWith α σ g) :
    IsRealHolderWith α σ (holderLowerExt A α σ g) ∧
      IsRealHolderWith α σ (holderUpperExt A α σ g) ∧
      (∀ a : A, holderLowerExt A α σ g a = g a) ∧ (∀ a : A, holderUpperExt A α σ g a = g a) ∧
      (∀ f : X → ℝ, IsRealHolderWith α σ f → (∀ a : A, f a = g a) →
        ∀ x : X, holderLowerExt A α σ g x ≤ f x ∧ f x ≤ holderUpperExt A α σ g x) ∧
      (∀ hLower hUpper : X → ℝ, IsRealHolderWith α σ hLower → IsRealHolderWith α σ hUpper →
        (∀ a : A, hLower a = g a) → (∀ a : A, hUpper a = g a) →
        (∀ f : X → ℝ, IsRealHolderWith α σ f → (∀ a : A, f a = g a) →
          ∀ x : X, hLower x ≤ f x ∧ f x ≤ hUpper x) →
        hLower = holderLowerExt A α σ g ∧ hUpper = holderUpperExt A α σ g) :=
  holderMcShaneWhitney_extension hσ
    (isModulusMWPair_holderModulus_of_totallyBounded hg.mem_Ioc hσ hAne hAtb) hg

end ModulusMcShaneWhitney
end Papers.arxiv_1804_06757
