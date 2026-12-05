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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Positivity

/-!
# Constructive Extrema, Real Lipschitz Spaces, and Uniform Density

Formalization of Section 1 (constructive extrema, uniform continuity, Lipschitz spaces, and
uniform density) of Iosif Petrakis, *"McShane-Whitney extensions in constructive analysis"*
(`arXiv:1804.06757v5`), proved under standard Lean axioms: located constructive extrema on `ℝ`,
Mandelkern's duality identities, Brouwerian cotransitivity witnesses, real moduli of uniform
continuity, real-parameterized Lipschitz function spaces, and the Pasch--Hausdorff extremal
Lipschitz sandwich and uniform density theorems on totally bounded pseudometric spaces.

## Source correspondence (`Papers.arxiv_1804_06757`)

* `\label{def: real}` (Def. 1.1, lines 376--420) — `IsConstructiveSup`, `IsConstructiveInf`,
  `isConstructiveSup_lowerBounds_of_isGLB`, `isConstructiveInf_upperBounds_of_isLUB`,
  `pemWitnessSet`, `em_of_isConstructiveSup_pemWitnessSet`, `wpem_of_isLUB_pemWitnessSet`.
* `\label{def: ucont}` (Def. 1.2, lines 423--437) — `constSet`,
  `IsRealModulusOfUniformContinuity`,
  `uniformContinuous_iff_exists_isRealModulusOfUniformContinuity`, `distFrom`, `distFunSet`,
  `distinctPairs`.
* `\label{def: Lip}` (Def. 1.3 & lines 444--459) — `IsRealLipschitzWith`,
  `IsRealLipschitzOnWith`, `lipWithSet`, `lipSet`, `isBounded_image_of_isLipschitz`,
  `DiscreteMetric`, `natCastDiscrete`, `not_isLipschitz_natCastDiscrete`.
* `\label{prp: Lip22}` (Prop. 1.4, lines 464--468) — `distFunSet_subset_lipSet`,
  `constSet_subset_lipSet`, `add_mem_lipSet`, `smul_mem_lipSet`,
  `isLipschitz_mul_of_forall_uniformContinuous_isBounded`.
* `\label{thm: density1}` (Thm. 1.5, lines 488--564) —
  `isBounded_range_of_totallyBounded_of_uniformContinuous`,
  `isConstructiveInf_paschHausdorffLower_of_totallyBounded`,
  `isConstructiveSup_paschHausdorffUpper_of_totallyBounded`,
  `exists_lipschitz_sandwich_of_totallyBounded`.
* `\label{crl: density2}` (Cor. 1.6, lines 569--572) —
  `exists_isLipschitz_uniform_approx_of_totallyBounded`.
-/

public section

namespace Papers.arxiv_1804_06757

open Filter Metric Set Topology
open scoped NNReal Pointwise

/-! ### Section 1: Constructive suprema, infima, and Brouwerian witnesses -/

/-- Constructive supremum of `A ⊆ ℝ`: `l ∈ upperBounds A` and `∀ ε > 0, ∃ a ∈ A, l - ε < a`. -/
def IsConstructiveSup (A : Set ℝ) (l : ℝ) : Prop :=
  l ∈ upperBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, l - ε < a
/-- Constructive infimum of `A ⊆ ℝ`: `m ∈ lowerBounds A` and `∀ ε > 0, ∃ a ∈ A, a < m + ε`. -/
def IsConstructiveInf (A : Set ℝ) (m : ℝ) : Prop :=
  m ∈ lowerBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, a < m + ε
lemma isConstructiveSup_def (A : Set ℝ) (l : ℝ) :
    IsConstructiveSup A l = (l ∈ upperBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, l - ε < a) := by rfl
@[simp, grind =] lemma isConstructiveSup_iff {A : Set ℝ} {l : ℝ} :
    IsConstructiveSup A l ↔ l ∈ upperBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, l - ε < a := Iff.rfl
lemma isConstructiveInf_def (A : Set ℝ) (m : ℝ) :
    IsConstructiveInf A m = (m ∈ lowerBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, a < m + ε) := by rfl
@[simp, grind =] lemma isConstructiveInf_iff {A : Set ℝ} {m : ℝ} :
    IsConstructiveInf A m ↔ m ∈ lowerBounds A ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, a < m + ε := Iff.rfl

lemma IsConstructiveSup.mem_upperBounds {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l) :
    l ∈ upperBounds A := hl.1
lemma IsConstructiveSup.le_of_mem {A : Set ℝ} {l a : ℝ} (hl : IsConstructiveSup A l)
    (ha : a ∈ A) : a ≤ l := hl.1 ha
lemma IsConstructiveSup.exists_gt_sub {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l)
    {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, l - ε < a := hl.2 ε hε
/-- Strict threshold property of a constructive supremum: if `b < l`, some `a ∈ A` has `b < a`. -/
lemma IsConstructiveSup.exists_gt_of_lt {A : Set ℝ} {l b : ℝ} (hl : IsConstructiveSup A l)
    (hb : b < l) : ∃ a ∈ A, b < a := by
  obtain ⟨a, ha, hlt⟩ := hl.exists_gt_sub (sub_pos.mpr hb); exact ⟨a, ha, by linarith⟩
lemma IsConstructiveSup.nonempty {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l) : A.Nonempty :=
  let ⟨a, ha, _⟩ := hl.exists_gt_sub zero_lt_one; ⟨a, ha⟩
lemma IsConstructiveSup.bddAbove {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l) : BddAbove A :=
  ⟨l, hl.1⟩

/-- Every constructive supremum is a least upper bound (`IsLUB`). -/
theorem IsConstructiveSup.isLUB {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l) : IsLUB A l :=
  ⟨hl.1, fun _ hb ↦ le_of_not_gt fun hbl ↦
    let ⟨_, ha, hba⟩ := hl.exists_gt_of_lt hbl; not_le_of_gt hba (hb ha)⟩
lemma IsConstructiveSup.unique {A : Set ℝ} {l₁ l₂ : ℝ} (h₁ : IsConstructiveSup A l₁)
    (h₂ : IsConstructiveSup A l₂) : l₁ = l₂ := h₁.isLUB.unique h₂.isLUB
lemma IsConstructiveSup.csSup_eq {A : Set ℝ} {l : ℝ} (hl : IsConstructiveSup A l) : sSup A = l :=
  hl.isLUB.csSup_eq hl.nonempty
lemma IsConstructiveSup.le_iff {A : Set ℝ} {l b : ℝ} (hl : IsConstructiveSup A l) :
    l ≤ b ↔ b ∈ upperBounds A :=
  ⟨fun hlb _ ha ↦ (hl.le_of_mem ha).trans hlb, fun hb ↦ hl.isLUB.2 hb⟩

/-- Under standard Lean axioms, `IsConstructiveSup A l` holds iff `A.Nonempty` and `IsLUB A l`. -/
theorem isConstructiveSup_iff_nonempty_and_isLUB {A : Set ℝ} {l : ℝ} :
    IsConstructiveSup A l ↔ A.Nonempty ∧ IsLUB A l := by
  refine ⟨fun hl ↦ ⟨hl.nonempty, hl.isLUB⟩, fun ⟨_, hl⟩ ↦ ⟨hl.1, fun ε hε ↦ ?_⟩⟩
  by_contra! hle; linarith [hl.2 (hle : l - ε ∈ upperBounds A)]
/-- Every nonempty bounded-above set in `ℝ` has a constructive supremum under standard axioms. -/
theorem exists_isConstructiveSup_of_nonempty_of_bddAbove {A : Set ℝ} (hne : A.Nonempty)
    (hbdd : BddAbove A) : ∃ l : ℝ, IsConstructiveSup A l :=
  ⟨sSup A, isConstructiveSup_iff_nonempty_and_isLUB.mpr ⟨hne, isLUB_csSup hne hbdd⟩⟩

lemma IsConstructiveInf.mem_lowerBounds {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m) :
    m ∈ lowerBounds A := hm.1
lemma IsConstructiveInf.le_of_mem {A : Set ℝ} {m a : ℝ} (hm : IsConstructiveInf A m)
    (ha : a ∈ A) : m ≤ a := hm.1 ha
lemma IsConstructiveInf.exists_lt_add {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m)
    {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, a < m + ε := hm.2 ε hε
/-- Strict threshold property of a constructive infimum: if `m < b`, some `a ∈ A` has `a < b`. -/
lemma IsConstructiveInf.exists_lt_of_gt {A : Set ℝ} {m b : ℝ} (hm : IsConstructiveInf A m)
    (hb : m < b) : ∃ a ∈ A, a < b := by
  obtain ⟨a, ha, hlt⟩ := hm.exists_lt_add (sub_pos.mpr hb); exact ⟨a, ha, by linarith⟩
lemma IsConstructiveInf.nonempty {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m) : A.Nonempty :=
  let ⟨a, ha, _⟩ := hm.exists_lt_add zero_lt_one; ⟨a, ha⟩
lemma IsConstructiveInf.bddBelow {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m) : BddBelow A :=
  ⟨m, hm.1⟩

/-- Every constructive infimum is a greatest lower bound (`IsGLB`). -/
theorem IsConstructiveInf.isGLB {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m) : IsGLB A m :=
  ⟨hm.1, fun _ hb ↦ le_of_not_gt fun hmb ↦
    let ⟨_, ha, hab⟩ := hm.exists_lt_of_gt hmb; not_le_of_gt hab (hb ha)⟩
lemma IsConstructiveInf.unique {A : Set ℝ} {m₁ m₂ : ℝ} (h₁ : IsConstructiveInf A m₁)
    (h₂ : IsConstructiveInf A m₂) : m₁ = m₂ := h₁.isGLB.unique h₂.isGLB
lemma IsConstructiveInf.csInf_eq {A : Set ℝ} {m : ℝ} (hm : IsConstructiveInf A m) : sInf A = m :=
  hm.isGLB.csInf_eq hm.nonempty
lemma IsConstructiveInf.ge_iff {A : Set ℝ} {m b : ℝ} (hm : IsConstructiveInf A m) :
    b ≤ m ↔ b ∈ lowerBounds A :=
  ⟨fun hbm _ ha ↦ hbm.trans (hm.le_of_mem ha), fun hb ↦ hm.isGLB.2 hb⟩

/-- Under standard Lean axioms, `IsConstructiveInf A m` holds iff `A.Nonempty` and `IsGLB A m`. -/
theorem isConstructiveInf_iff_nonempty_and_isGLB {A : Set ℝ} {m : ℝ} :
    IsConstructiveInf A m ↔ A.Nonempty ∧ IsGLB A m := by
  refine ⟨fun hm ↦ ⟨hm.nonempty, hm.isGLB⟩, fun ⟨_, hm⟩ ↦ ⟨hm.1, fun ε hε ↦ ?_⟩⟩
  by_contra! hge; linarith [hm.2 (hge : m + ε ∈ lowerBounds A)]

/-- Every nonempty bounded-below set in `ℝ` has a constructive infimum under standard axioms. -/
theorem exists_isConstructiveInf_of_nonempty_of_bddBelow {A : Set ℝ} (hne : A.Nonempty)
    (hbdd : BddBelow A) : ∃ m : ℝ, IsConstructiveInf A m :=
  ⟨sInf A, isConstructiveInf_iff_nonempty_and_isGLB.mpr ⟨hne, isGLB_csInf hne hbdd⟩⟩

lemma isConstructiveSup_singleton (a : ℝ) : IsConstructiveSup {a} a :=
  ⟨fun _ hx ↦ hx.le, fun _ hε ↦ ⟨a, rfl, by linarith⟩⟩
lemma isConstructiveInf_singleton (a : ℝ) : IsConstructiveInf {a} a :=
  ⟨fun _ hx ↦ hx.ge, fun _ hε ↦ ⟨a, rfl, by linarith⟩⟩
lemma isConstructiveSup_singleton_iff {a l : ℝ} : IsConstructiveSup {a} l ↔ l = a :=
  ⟨fun hl ↦ hl.unique (isConstructiveSup_singleton a), fun h ↦ h ▸ isConstructiveSup_singleton a⟩
lemma isConstructiveInf_singleton_iff {a m : ℝ} : IsConstructiveInf {a} m ↔ m = a :=
  ⟨fun hm ↦ hm.unique (isConstructiveInf_singleton a), fun h ↦ h ▸ isConstructiveInf_singleton a⟩

lemma isConstructiveSup_neg_iff {A : Set ℝ} {m : ℝ} :
    IsConstructiveSup (-A) (-m) ↔ IsConstructiveInf A m := by
  refine ⟨fun ⟨hub, hex⟩ ↦ ⟨fun a ha ↦ by linarith [hub (Set.neg_mem_neg.mpr ha)], fun ε hε ↦ ?_⟩,
    fun ⟨hlb, hex⟩ ↦ ⟨fun b hb ↦ by linarith [hlb (Set.mem_neg.mp hb)], fun ε hε ↦ ?_⟩⟩
  · obtain ⟨b, hb, hlt⟩ := hex ε hε; exact ⟨-b, Set.mem_neg.mp hb, by linarith⟩
  · obtain ⟨a, ha, hlt⟩ := hex ε hε; exact ⟨-a, Set.neg_mem_neg.mpr ha, by linarith⟩
lemma isConstructiveInf_neg_iff {A : Set ℝ} {l : ℝ} :
    IsConstructiveInf (-A) (-l) ↔ IsConstructiveSup A l := by
  rw [← isConstructiveSup_neg_iff, neg_neg, neg_neg]
private lemma image_neg_eq_neg_image {α : Type*} (S : Set α) (φ : α → ℝ) :
    ((fun x ↦ -φ x) '' S) = -(φ '' S) := by
  ext y; simp only [Set.mem_image, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by linarith⟩⟩
lemma isConstructiveSup_image_neg_iff {α : Type*} {S : Set α} {φ : α → ℝ} {m : ℝ} :
    IsConstructiveSup ((fun x ↦ -φ x) '' S) (-m) ↔ IsConstructiveInf (φ '' S) m := by
  rw [image_neg_eq_neg_image, isConstructiveSup_neg_iff]
lemma isConstructiveInf_image_neg_iff {α : Type*} {S : Set α} {φ : α → ℝ} {l : ℝ} :
    IsConstructiveInf ((fun x ↦ -φ x) '' S) (-l) ↔ IsConstructiveSup (φ '' S) l := by
  rw [image_neg_eq_neg_image, isConstructiveInf_neg_iff]
lemma isConstructiveSup_image_add_const_iff {α : Type*} {S : Set α} {φ : α → ℝ} {l : ℝ} (c : ℝ) :
    IsConstructiveSup ((fun x ↦ φ x + c) '' S) (l + c) ↔ IsConstructiveSup (φ '' S) l := by
  constructor <;> rintro ⟨hub, hex⟩ <;> refine ⟨?_, fun ε hε ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; linarith [hub ⟨x, hx, rfl⟩]
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hex ε hε; exact ⟨φ x, ⟨x, hx, rfl⟩, by linarith⟩
  · rintro _ ⟨x, hx, rfl⟩; linarith [hub ⟨x, hx, rfl⟩]
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hex ε hε; exact ⟨φ x + c, ⟨x, hx, rfl⟩, by linarith⟩
lemma isConstructiveInf_image_add_const_iff {α : Type*} {S : Set α} {φ : α → ℝ} {m : ℝ} (c : ℝ) :
    IsConstructiveInf ((fun x ↦ φ x + c) '' S) (m + c) ↔ IsConstructiveInf (φ '' S) m := by
  rw [← isConstructiveSup_image_neg_iff, ← isConstructiveSup_image_neg_iff (S := S) (φ := φ)]
  have hfun : (fun x ↦ -(φ x + c)) = fun x ↦ -φ x + (-c) := funext fun _ ↦ neg_add _ _
  rw [hfun, show -(m + c) = -m + (-c) from neg_add m c,
    isConstructiveSup_image_add_const_iff (-c)]
lemma isConstructiveSup_image_mul_left_iff_of_pos {α : Type*} {S : Set α} {φ : α → ℝ}
    {l c : ℝ} (hc : 0 < c) :
    IsConstructiveSup ((fun x ↦ c * φ x) '' S) (c * l) ↔ IsConstructiveSup (φ '' S) l := by
  constructor <;> rintro ⟨hub, hex⟩ <;> refine ⟨?_, fun ε hε ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact le_of_mul_le_mul_left (hub ⟨x, hx, rfl⟩) hc
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hex (c * ε) (mul_pos hc hε)
    exact ⟨φ x, ⟨x, hx, rfl⟩, lt_of_mul_lt_mul_left (a := c) (by linarith) hc.le⟩
  · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hub ⟨x, hx, rfl⟩) hc.le
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hex (ε / c) (div_pos hε hc)
    have hmul : c * (l - ε / c) < c * φ x := mul_lt_mul_of_pos_left hlt hc
    have hcancel : c * (l - ε / c) = c * l - ε := by rw [mul_sub, mul_div_cancel₀ ε hc.ne']
    exact ⟨c * φ x, ⟨x, hx, rfl⟩, by linarith⟩
lemma isConstructiveInf_image_mul_left_iff_of_pos {α : Type*} {S : Set α} {φ : α → ℝ}
    {m c : ℝ} (hc : 0 < c) :
    IsConstructiveInf ((fun x ↦ c * φ x) '' S) (c * m) ↔ IsConstructiveInf (φ '' S) m := by
  rw [← isConstructiveSup_image_neg_iff, ← isConstructiveSup_image_neg_iff (S := S) (φ := φ)]
  have hfun : (fun x ↦ -(c * φ x)) = fun x ↦ c * (-φ x) := funext fun _ ↦ (mul_neg c _).symm
  rw [hfun, show -(c * m) = c * (-m) from (mul_neg c m).symm,
    isConstructiveSup_image_mul_left_iff_of_pos hc]
lemma isConstructiveSup_image_mul_left_iff_of_neg {α : Type*} {S : Set α} {φ : α → ℝ}
    {m c : ℝ} (hc : c < 0) :
    IsConstructiveSup ((fun x ↦ c * φ x) '' S) (c * m) ↔ IsConstructiveInf (φ '' S) m := by
  have hfun : (fun x ↦ c * φ x) = fun x ↦ (-c) * (-φ x) := funext fun _ ↦ by ring
  rw [hfun, show c * m = (-c) * (-m) by ring,
    isConstructiveSup_image_mul_left_iff_of_pos (neg_pos.mpr hc), isConstructiveSup_image_neg_iff]
lemma isConstructiveInf_image_mul_left_iff_of_neg {α : Type*} {S : Set α} {φ : α → ℝ}
    {l c : ℝ} (hc : c < 0) :
    IsConstructiveInf ((fun x ↦ c * φ x) '' S) (c * l) ↔ IsConstructiveSup (φ '' S) l := by
  have hfun : (fun x ↦ c * φ x) = fun x ↦ (-c) * (-φ x) := funext fun _ ↦ by ring
  rw [hfun, show c * l = (-c) * (-l) by ring,
    isConstructiveInf_image_mul_left_iff_of_pos (neg_pos.mpr hc), isConstructiveInf_image_neg_iff]

/-- Dense-subset invariance of constructive suprema: if `D ⊆ B ⊆ closure D`, then any constructive
supremum `l` of `D` is also the constructive supremum of `B`. -/
theorem IsConstructiveSup.of_subset_of_subset_closure {D B : Set ℝ} {l : ℝ} (hDB : D ⊆ B)
    (hBcl : B ⊆ closure D) (hl : IsConstructiveSup D l) : IsConstructiveSup B l := by
  refine ⟨fun b hb ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hBcl hb) δ hδ
    rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2, hl.le_of_mem hd]
  · obtain ⟨d, hd, hlt⟩ := hl.exists_gt_sub hε; exact ⟨d, hDB hd, hlt⟩
/-- Dense-subset invariance of constructive infima: if `D ⊆ B ⊆ closure D`, then any constructive
infimum `m` of `D` is also the constructive infimum of `B`. -/
theorem IsConstructiveInf.of_subset_of_subset_closure {D B : Set ℝ} {m : ℝ} (hDB : D ⊆ B)
    (hBcl : B ⊆ closure D) (hm : IsConstructiveInf D m) : IsConstructiveInf B m := by
  refine ⟨fun b hb ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hBcl hb) δ hδ
    rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1, hm.le_of_mem hd]
  · obtain ⟨d, hd, hlt⟩ := hm.exists_lt_add hε; exact ⟨d, hDB hd, hlt⟩
/-- Mandelkern's duality for greatest lower bounds: `IsGLB A m` implies `m` is the constructive
supremum of `lowerBounds A`. -/
theorem isConstructiveSup_lowerBounds_of_isGLB {A : Set ℝ} {m : ℝ} (hm : IsGLB A m) :
    IsConstructiveSup (lowerBounds A) m := ⟨hm.2, fun _ hε ↦ ⟨m, hm.1, by linarith⟩⟩
/-- Mandelkern's duality for least upper bounds: `IsLUB A l` implies `l` is the constructive
infimum of `upperBounds A`. -/
theorem isConstructiveInf_upperBounds_of_isLUB {A : Set ℝ} {l : ℝ} (hl : IsLUB A l) :
    IsConstructiveInf (upperBounds A) l := ⟨hl.2, fun _ hε ↦ ⟨l, hl.1, by linarith⟩⟩

/-- Brouwerian reverse-mathematics witness set `{0} ∪ {x : ℝ | x = 1 ∧ P}` for `P : Prop`. -/
def pemWitnessSet (P : Prop) : Set ℝ := {0} ∪ {x : ℝ | x = 1 ∧ P}
lemma pemWitnessSet_def (P : Prop) : pemWitnessSet P = {0} ∪ {x : ℝ | x = 1 ∧ P} := by rfl
@[simp, grind =] lemma mem_pemWitnessSet_iff {P : Prop} {x : ℝ} :
    x ∈ pemWitnessSet P ↔ x = 0 ∨ x = 1 ∧ P := by simp [pemWitnessSet_def]
lemma zero_mem_pemWitnessSet (P : Prop) : (0 : ℝ) ∈ pemWitnessSet P :=
  mem_pemWitnessSet_iff.mpr (Or.inl rfl)
lemma one_mem_pemWitnessSet_iff {P : Prop} : (1 : ℝ) ∈ pemWitnessSet P ↔ P := by simp
lemma pemWitnessSet_nonempty (P : Prop) : (pemWitnessSet P).Nonempty :=
  ⟨0, zero_mem_pemWitnessSet P⟩
private lemma one_mem_upperBounds_pemWitnessSet (P : Prop) :
    (1 : ℝ) ∈ upperBounds (pemWitnessSet P) := by
  intro x hx; rcases mem_pemWitnessSet_iff.mp hx with rfl | ⟨rfl, -⟩ <;> norm_num
private lemma zero_mem_upperBounds_pemWitnessSet_of_not {P : Prop} (hnp : ¬ P) :
    (0 : ℝ) ∈ upperBounds (pemWitnessSet P) := fun _ hx ↦ by
  rcases mem_pemWitnessSet_iff.mp hx with rfl | ⟨_, hp⟩
  · exact le_rfl
  · exact (hnp hp).elim
lemma bddAbove_pemWitnessSet (P : Prop) : BddAbove (pemWitnessSet P) :=
  ⟨1, one_mem_upperBounds_pemWitnessSet P⟩

/-- `1` is the constructive supremum of `pemWitnessSet P` if and only if `P` holds. -/
theorem isConstructiveSup_pemWitnessSet_one_iff {P : Prop} :
    IsConstructiveSup (pemWitnessSet P) 1 ↔ P := by
  refine ⟨fun hl ↦ ?_, fun hp ↦ ⟨one_mem_upperBounds_pemWitnessSet P,
    fun _ hε ↦ ⟨1, one_mem_pemWitnessSet_iff.mpr hp, by linarith⟩⟩⟩
  obtain ⟨a, ha, hlt⟩ := hl.exists_gt_sub (by norm_num : (0 : ℝ) < 1 / 2)
  rcases mem_pemWitnessSet_iff.mp ha with rfl | ⟨_, hp⟩
  · norm_num at hlt
  · exact hp
/-- `0` is the constructive supremum of `pemWitnessSet P` if and only if `¬ P` holds. -/
theorem isConstructiveSup_pemWitnessSet_zero_iff {P : Prop} :
    IsConstructiveSup (pemWitnessSet P) 0 ↔ ¬ P := by
  refine ⟨fun hl hp ↦ ?_, fun hnp ↦ ⟨zero_mem_upperBounds_pemWitnessSet_of_not hnp,
    fun _ hε ↦ ⟨0, zero_mem_pemWitnessSet P, by linarith⟩⟩⟩
  have hle := hl.le_of_mem (one_mem_pemWitnessSet_iff.mpr hp); norm_num at hle
/-- `1` is the least upper bound of `pemWitnessSet P` if and only if `P` holds. -/
theorem isLUB_pemWitnessSet_one_iff {P : Prop} : IsLUB (pemWitnessSet P) 1 ↔ P :=
  ⟨fun hl ↦ isConstructiveSup_pemWitnessSet_one_iff.mp
      (isConstructiveSup_iff_nonempty_and_isLUB.mpr ⟨pemWitnessSet_nonempty P, hl⟩),
    fun hp ↦ (isConstructiveSup_pemWitnessSet_one_iff.mpr hp).isLUB⟩
/-- `0` is the least upper bound of `pemWitnessSet P` if and only if `¬ P` holds. -/
theorem isLUB_pemWitnessSet_zero_iff {P : Prop} : IsLUB (pemWitnessSet P) 0 ↔ ¬ P := by
  refine ⟨fun hl hp ↦ ?_, fun hnp ↦ (isConstructiveSup_pemWitnessSet_zero_iff.mpr hnp).isLUB⟩
  have hle : (1 : ℝ) ≤ 0 := hl.1 (one_mem_pemWitnessSet_iff.mpr hp); norm_num at hle

/-- Constructive cotransitivity deduction for `IsConstructiveSup` (proved without invoking
`Classical.em`): if `l` is a constructive supremum of `pemWitnessSet P` and satisfies real
cotransitivity `0 < l ∨ l < 1`, then `(l = 1 ∧ P) ∨ (l = 0 ∧ ¬ P)` (hence `P ∨ ¬ P`). -/
theorem em_of_isConstructiveSup_pemWitnessSet {P : Prop} {l : ℝ}
    (hl : IsConstructiveSup (pemWitnessSet P) l) (htri : 0 < l ∨ l < 1) :
    (l = 1 ∧ P) ∨ (l = 0 ∧ ¬ P) := by
  rcases htri with hpos | hlt1
  · obtain ⟨a, ha, hlt⟩ := hl.exists_gt_sub (half_pos hpos)
    rcases mem_pemWitnessSet_iff.mp ha with rfl | ⟨rfl, hp⟩
    · exfalso; linarith
    · exact Or.inl ⟨le_antisymm (hl.isLUB.2 (one_mem_upperBounds_pemWitnessSet P))
        (hl.le_of_mem (one_mem_pemWitnessSet_iff.mpr hp)), hp⟩
  · have hnp : ¬ P := fun hp ↦ by linarith [hl.le_of_mem (one_mem_pemWitnessSet_iff.mpr hp)]
    exact Or.inr ⟨le_antisymm (hl.isLUB.2 (zero_mem_upperBounds_pemWitnessSet_of_not hnp))
      (hl.le_of_mem (zero_mem_pemWitnessSet P)), hnp⟩
/-- Constructive cotransitivity deduction for `IsLUB` (proved without invoking `Classical.em`): if
`l` is a least upper bound of `pemWitnessSet P` and satisfies real cotransitivity
`0 < l ∨ l < 1`, then `(l = 0 ∧ ¬ P) ∨ (0 < l ∧ ¬¬ P)` (hence `¬ P ∨ ¬¬ P`). -/
theorem wpem_of_isLUB_pemWitnessSet {P : Prop} {l : ℝ}
    (hl : IsLUB (pemWitnessSet P) l) (htri : 0 < l ∨ l < 1) :
    (l = 0 ∧ ¬ P) ∨ (0 < l ∧ ¬¬ P) := by
  rcases htri with hpos | hlt1
  · exact Or.inr ⟨hpos, fun hnp ↦ by
      linarith [hl.2 (zero_mem_upperBounds_pemWitnessSet_of_not hnp)]⟩
  · have hnp : ¬ P := fun hp ↦ by linarith [hl.1 (one_mem_pemWitnessSet_iff.mpr hp)]
    exact Or.inl ⟨le_antisymm (hl.2 (zero_mem_upperBounds_pemWitnessSet_of_not hnp))
      (hl.1 (zero_mem_pemWitnessSet P)), hnp⟩

/-! ### Section 1: Uniform continuity, real Lipschitz spaces, and uniform density -/

section LipschitzAndEnvelopeHelpers
section LipschitzPredicate
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Global Lipschitz predicate on pseudometric spaces: `∃ K : ℝ≥0, LipschitzWith K f`. -/
def IsLipschitz (f : X → Y) : Prop := ∃ K : ℝ≥0, LipschitzWith K f

lemma isLipschitz_def (f : X → Y) : IsLipschitz f = ∃ K : ℝ≥0, LipschitzWith K f := by rfl
lemma isLipschitz_iff {f : X → Y} : IsLipschitz f ↔ ∃ K : ℝ≥0, LipschitzWith K f := Iff.rfl

lemma isLipschitz_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    IsLipschitz f := ⟨K, hf⟩

lemma isLipschitz_iff_exists_real {f : X → Y} :
    IsLipschitz f ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨(K : ℝ), K.coe_nonneg, hK.dist_le_mul⟩, fun ⟨L, hL, h⟩ ↦ ?_⟩
  exact ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal L hL]; exact h x y⟩

lemma IsLipschitz.uniformContinuous {f : X → Y} (hf : IsLipschitz f) : UniformContinuous f :=
  let ⟨_, hK⟩ := hf; hK.uniformContinuous

lemma IsLipschitz.continuous {f : X → Y} (hf : IsLipschitz f) : Continuous f :=
  hf.uniformContinuous.continuous

lemma isLipschitz_const (y : Y) : IsLipschitz (Function.const X y) :=
  ⟨0, LipschitzWith.const y⟩

/-- Optimal real-valued Lipschitz seminorm of `f : X → Y` (defined as `sInf` of nonnegative real
Lipschitz constants, evaluating to `0` when `f` is not Lipschitz). -/
noncomputable def lipschitzSeminorm (f : X → Y) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y}

lemma lipschitzSeminorm_def (f : X → Y) :
    lipschitzSeminorm f =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y} := by rfl

end LipschitzPredicate

section LipschitzAlgebraHelpers
variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

lemma IsLipschitz.add {f g : X → E} (hf : IsLipschitz f) (hg : IsLipschitz g) :
    IsLipschitz (f + g) := by
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  exact ⟨Kf + Kg, LipschitzWith.of_dist_le_mul fun x y ↦ by
    push_cast
    exact (dist_add_add_le (f x) (g x) (f y) (g y)).trans
      ((add_le_add (hKf.dist_le_mul x y) (hKg.dist_le_mul x y)).trans_eq (add_mul _ _ _).symm)⟩

lemma IsLipschitz.smul [NormedSpace ℝ E] {f : X → E} (hf : IsLipschitz f) (c : ℝ) :
    IsLipschitz (c • f) := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨|c|.toNNReal * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀ c (f x) (f y), NNReal.coe_mul,
      Real.coe_toNNReal |c| (abs_nonneg c), Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (abs_nonneg c)⟩

end LipschitzAlgebraHelpers

section UniformNormHelpers
variable {α : Type*}

/-- Uniform ($L_\infty$) norm of `f : α → ℝ` restricted to `S`. -/
noncomputable def uniformNormOn (S : Set α) (f : α → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' S)

/-- Global uniform ($L_\infty$) norm of `f : α → ℝ`. -/
noncomputable def uniformNorm (f : α → ℝ) : ℝ := uniformNormOn Set.univ f

lemma uniformNormOn_def (S : Set α) (f : α → ℝ) :
    uniformNormOn S f = sSup ((fun x ↦ |f x|) '' S) := by rfl
lemma uniformNorm_def (f : α → ℝ) : uniformNorm f = uniformNormOn Set.univ f := by rfl

end UniformNormHelpers

section PaschHausdorffHelpers
variable {α : Type*} [PseudoMetricSpace α]

/-- Lower Pasch--Hausdorff `L`-Lipschitz envelope of `f` relative to `S`. -/
noncomputable def paschHausdorffLowerOn (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) : ℝ :=
  sInf ((fun y ↦ f y + L * dist x y) '' S)

/-- Upper Pasch--Hausdorff `L`-Lipschitz envelope of `f` relative to `S`. -/
noncomputable def paschHausdorffUpperOn (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) : ℝ :=
  sSup ((fun y ↦ f y - L * dist x y) '' S)

/-- Global lower Pasch--Hausdorff `L`-Lipschitz envelope of `f`. -/
noncomputable def paschHausdorffLower (L : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  paschHausdorffLowerOn L Set.univ f x

/-- Global upper Pasch--Hausdorff `L`-Lipschitz envelope of `f`. -/
noncomputable def paschHausdorffUpper (L : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  paschHausdorffUpperOn L Set.univ f x

lemma paschHausdorffLowerOn_apply (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) :
    paschHausdorffLowerOn L S f x = sInf ((fun y ↦ f y + L * dist x y) '' S) := by rfl
lemma paschHausdorffUpperOn_apply (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) :
    paschHausdorffUpperOn L S f x = sSup ((fun y ↦ f y - L * dist x y) '' S) := by rfl
lemma paschHausdorffLower_def (L : ℝ) (f : α → ℝ) :
    paschHausdorffLower L f = paschHausdorffLowerOn L Set.univ f := by rfl
lemma paschHausdorffUpper_def (L : ℝ) (f : α → ℝ) :
    paschHausdorffUpper L f = paschHausdorffUpperOn L Set.univ f := by rfl
@[simp, grind =] lemma paschHausdorffLowerOn_univ (L : ℝ) (f : α → ℝ) (x : α) :
    paschHausdorffLowerOn L Set.univ f x = paschHausdorffLower L f x := by rfl
@[simp, grind =] lemma paschHausdorffUpperOn_univ (L : ℝ) (f : α → ℝ) (x : α) :
    paschHausdorffUpperOn L Set.univ f x = paschHausdorffUpper L f x := by rfl

private lemma bddBelow_paschHausdorffLower_image {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (x : α) :
    BddBelow ((fun y ↦ f y + L * dist x y) '' S) :=
  ⟨a, by rintro _ ⟨y, hy, rfl⟩; linarith [ha y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]⟩

private lemma bddAbove_paschHausdorffUpper_image {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) (x : α) :
    BddAbove ((fun y ↦ f y - L * dist x y) '' S) :=
  ⟨b, by rintro _ ⟨y, hy, rfl⟩; linarith [hb y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]⟩

private lemma paschHausdorffLowerOn_le_add_mul_dist {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (x : α) {y : α} (hy : y ∈ S) :
    paschHausdorffLowerOn L S f x ≤ f y + L * dist x y :=
  csInf_le (bddBelow_paschHausdorffLower_image hL ha x) ⟨y, hy, rfl⟩

private lemma paschHausdorffLowerOn_le_self {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) {x : α} (hx : x ∈ S) :
    paschHausdorffLowerOn L S f x ≤ f x := by
  simpa only [dist_self, mul_zero, add_zero] using paschHausdorffLowerOn_le_add_mul_dist hL ha x hx

private lemma sub_mul_dist_le_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) (x : α) {y : α} (hy : y ∈ S) :
    f y - L * dist x y ≤ paschHausdorffUpperOn L S f x :=
  le_csSup (bddAbove_paschHausdorffUpper_image hL hb x) ⟨y, hy, rfl⟩

private lemma self_le_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) {x : α} (hx : x ∈ S) :
    f x ≤ paschHausdorffUpperOn L S f x := by
  simpa only [dist_self, mul_zero, sub_zero] using
    sub_mul_dist_le_paschHausdorffUpperOn hL hb x hx

private lemma lipschitzWith_paschHausdorffLowerOn {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) :
    LipschitzWith L.toNNReal (paschHausdorffLowerOn L S f) :=
  LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ by
    rw [← sub_le_iff_le_add, paschHausdorffLowerOn_apply L S f x₂]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [sub_le_iff_le_add]
    calc paschHausdorffLowerOn L S f x₁ ≤ f y + L * dist x₁ y :=
        paschHausdorffLowerOn_le_add_mul_dist hL ha x₁ hy
      _ ≤ f y + L * (dist x₁ x₂ + dist x₂ y) := by gcongr; exact dist_triangle x₁ x₂ y
      _ = f y + L * dist x₂ y + L * dist x₁ x₂ := by ring

private lemma lipschitzWith_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hb : ∀ y ∈ S, f y ≤ b) :
    LipschitzWith L.toNNReal (paschHausdorffUpperOn L S f) :=
  LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ by
    rw [paschHausdorffUpperOn_apply L S f x₁]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle := sub_mul_dist_le_paschHausdorffUpperOn hL hb x₂ hy
    have hmul : L * dist x₂ y ≤ L * (dist x₁ x₂ + dist x₁ y) := by
      gcongr; rw [dist_comm x₁ x₂]; exact dist_triangle x₂ x₁ y
    linarith

private lemma le_paschHausdorffLowerOn_of_lipschitzOnWith {L : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hg_lip : LipschitzOnWith L.toNNReal g S)
    (hg_le : ∀ y ∈ S, g y ≤ f y) {x : α} (hx : x ∈ S) :
    g x ≤ paschHausdorffLowerOn L S f x :=
  le_csInf (hS.image _) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hle := hg_lip.le_add_mul hx hy
    rw [Real.coe_toNNReal L hL] at hle
    linarith [hg_le y hy]

private lemma paschHausdorffUpperOn_le_of_lipschitzOnWith {L : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hg_lip : LipschitzOnWith L.toNNReal g S)
    (h_le_g : ∀ y ∈ S, f y ≤ g y) {x : α} (hx : x ∈ S) :
    paschHausdorffUpperOn L S f x ≤ g x :=
  csSup_le (hS.image _) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hle := hg_lip.le_add_mul hy hx
    rw [Real.coe_toNNReal L hL, dist_comm] at hle
    linarith [h_le_g y hy]

end PaschHausdorffHelpers
end LipschitzAndEnvelopeHelpers

/-- The set $\mathrm{Const}(X)$ of constant real-valued functions on `X`. -/
def constSet (X : Type*) : Set (X → ℝ) := Set.range (Function.const X)
lemma constSet_def (X : Type*) : constSet X = Set.range (Function.const X) := by rfl
@[simp, grind =] lemma mem_constSet_iff {X : Type*} {f : X → ℝ} :
    f ∈ constSet X ↔ ∃ a : ℝ, Function.const X a = f := Iff.rfl
lemma const_mem_constSet (X : Type*) (a : ℝ) : Function.const X a ∈ constSet X := ⟨a, rfl⟩

section PseudoMetricImplicit
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Real-valued modulus of uniform continuity for `f : X → Y`: for every `ε > 0`, `0 < ω ε` and
`dist x y ≤ ω ε` implies `dist (f x) (f y) ≤ ε`. -/
def IsRealModulusOfUniformContinuity (f : X → Y) (ω : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ω ε ∧ ∀ x y : X, dist x y ≤ ω ε → dist (f x) (f y) ≤ ε
lemma isRealModulusOfUniformContinuity_def (f : X → Y) (ω : ℝ → ℝ) :
    IsRealModulusOfUniformContinuity f ω =
      ∀ ε : ℝ, 0 < ε → 0 < ω ε ∧ ∀ x y : X, dist x y ≤ ω ε → dist (f x) (f y) ≤ ε := by rfl
@[simp, grind =] lemma isRealModulusOfUniformContinuity_iff {f : X → Y} {ω : ℝ → ℝ} :
    IsRealModulusOfUniformContinuity f ω ↔
      ∀ ε : ℝ, 0 < ε → 0 < ω ε ∧ ∀ x y : X, dist x y ≤ ω ε → dist (f x) (f y) ≤ ε := Iff.rfl
lemma IsRealModulusOfUniformContinuity.pos {f : X → Y} {ω : ℝ → ℝ}
    (hω : IsRealModulusOfUniformContinuity f ω) {ε : ℝ} (hε : 0 < ε) : 0 < ω ε := (hω ε hε).1
lemma IsRealModulusOfUniformContinuity.dist_le {f : X → Y} {ω : ℝ → ℝ}
    (hω : IsRealModulusOfUniformContinuity f ω) {ε : ℝ} (hε : 0 < ε) {x y : X}
    (hxy : dist x y ≤ ω ε) : dist (f x) (f y) ≤ ε := (hω ε hε).2 x y hxy

/-- Existence of a real modulus of uniform continuity implies `UniformContinuous f`. -/
theorem IsRealModulusOfUniformContinuity.uniformContinuous {f : X → Y} {ω : ℝ → ℝ}
    (hω : IsRealModulusOfUniformContinuity f ω) : UniformContinuous f :=
  Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ω (ε / 2), hω.pos (half_pos hε), fun {_ _} hlt ↦
      (hω.dist_le (half_pos hε) hlt.le).trans_lt (half_lt_self hε)⟩

/-- A map between pseudometric spaces is uniformly continuous if and only if it admits a
real-valued modulus of uniform continuity. -/
theorem uniformContinuous_iff_exists_isRealModulusOfUniformContinuity {f : X → Y} :
    UniformContinuous f ↔ ∃ ω : ℝ → ℝ, IsRealModulusOfUniformContinuity f ω := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hω⟩ ↦ hω.uniformContinuous⟩
  classical
  have hex := Metric.uniformContinuous_iff.mp hf
  refine ⟨fun ε ↦ if hε : 0 < ε then (hex ε hε).choose / 2 else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]; obtain ⟨hδ_pos, hδ⟩ := (hex ε hε).choose_spec
  exact ⟨half_pos hδ_pos, fun _ _ hxy ↦ (hδ (hxy.trans_lt (half_lt_self hδ_pos))).le⟩

/-- Point-distance map $d_{x_0} : X \to \mathbb{R}$ sending $x \mapsto \mathrm{dist}(x_0, x)$. -/
def distFrom (x₀ : X) : X → ℝ := dist x₀
lemma distFrom_def (x₀ : X) : distFrom x₀ = dist x₀ := by rfl
@[simp, grind =] lemma distFrom_apply (x₀ x : X) : distFrom x₀ x = dist x₀ x := by rfl

/-- Real-parameterized global Lipschitz predicate: `0 ≤ σ` and
`dist (f x) (f y) ≤ σ * dist x y` for all `x, y : X`. -/
def IsRealLipschitzWith (σ : ℝ) (f : X → Y) : Prop :=
  0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y
/-- Real-parameterized subset Lipschitz predicate: `0 ≤ σ` and
`dist (f x) (f y) ≤ σ * dist x y` for all `x, y ∈ A`. -/
def IsRealLipschitzOnWith (σ : ℝ) (f : X → Y) (A : Set X) : Prop :=
  0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y
lemma isRealLipschitzWith_def (σ : ℝ) (f : X → Y) :
    IsRealLipschitzWith σ f = (0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y) := by rfl
@[simp, grind =] lemma isRealLipschitzWith_iff {σ : ℝ} {f : X → Y} :
    IsRealLipschitzWith σ f ↔ 0 ≤ σ ∧ ∀ x y : X, dist (f x) (f y) ≤ σ * dist x y := Iff.rfl
lemma isRealLipschitzOnWith_def (σ : ℝ) (f : X → Y) (A : Set X) :
    IsRealLipschitzOnWith σ f A =
      (0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y) := by rfl
@[simp, grind =] lemma isRealLipschitzOnWith_iff {σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealLipschitzOnWith σ f A ↔
      0 ≤ σ ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ σ * dist x y := Iff.rfl
end PseudoMetricImplicit

/-- The family $U_0(X) = \{d_{x_0} \mid x_0 \in X\}$ of point-distance functions on `X`. -/
def distFunSet (X : Type*) [PseudoMetricSpace X] : Set (X → ℝ) := Set.range (distFrom (X := X))
lemma distFunSet_def (X : Type*) [PseudoMetricSpace X] :
    distFunSet X = Set.range (distFrom (X := X)) := by rfl
@[simp, grind =] lemma mem_distFunSet_iff {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} :
    f ∈ distFunSet X ↔ ∃ x₀ : X, distFrom x₀ = f := Iff.rfl
lemma distFrom_mem_distFunSet {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    distFrom x₀ ∈ distFunSet X := ⟨x₀, rfl⟩

/-- The set $X_0 = \{(x, y) \in X \times X \mid \mathrm{dist}(x, y) > 0\}$ of positive-distance
pairs in `X`. -/
def distinctPairs (X : Type*) [PseudoMetricSpace X] : Set (X × X) :=
  {p : X × X | 0 < dist p.1 p.2}
lemma distinctPairs_def (X : Type*) [PseudoMetricSpace X] :
    distinctPairs X = {p : X × X | 0 < dist p.1 p.2} := by rfl
@[simp, grind =] lemma mem_distinctPairs_iff {X : Type*} [PseudoMetricSpace X] {p : X × X} :
    p ∈ distinctPairs X ↔ 0 < dist p.1 p.2 := Iff.rfl
/-- On a separated metric space, a pair belongs to `distinctPairs X` iff its entries differ. -/
theorem mem_distinctPairs_iff_ne {X : Type*} [MetricSpace X] {p : X × X} :
    p ∈ distinctPairs X ↔ p.1 ≠ p.2 := by rw [mem_distinctPairs_iff, dist_pos]

/-- The set $\mathrm{Lip}(X, Y, \sigma)$ of `σ`-Lipschitz maps from `X` to `Y`. -/
def lipWithSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (σ : ℝ) : Set (X → Y) :=
  {f : X → Y | IsRealLipschitzWith σ f}
/-- The set $\mathrm{Lip}(X, Y) = \bigcup_{\sigma \ge 0} \mathrm{Lip}(X, Y, \sigma)$ of Lipschitz
maps from `X` to `Y`. -/
def lipSet (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Set (X → Y) :=
  {f : X → Y | ∃ σ : ℝ, IsRealLipschitzWith σ f}
lemma lipWithSet_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (σ : ℝ) :
    lipWithSet X Y σ = {f : X → Y | IsRealLipschitzWith σ f} := by rfl
lemma lipSet_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    lipSet X Y = {f : X → Y | ∃ σ : ℝ, IsRealLipschitzWith σ f} := by rfl

section PseudoMetricProperties
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

@[simp, grind =] lemma mem_lipWithSet_iff {σ : ℝ} {f : X → Y} :
    f ∈ lipWithSet X Y σ ↔ IsRealLipschitzWith σ f := Iff.rfl
lemma mem_lipSet_iff_exists {f : X → Y} :
    f ∈ lipSet X Y ↔ ∃ σ : ℝ, IsRealLipschitzWith σ f := Iff.rfl
@[simp, grind =] theorem mem_lipSet_iff {f : X → Y} : f ∈ lipSet X Y ↔ IsLipschitz f := by
  rw [mem_lipSet_iff_exists, isLipschitz_iff_exists_real]; simp only [isRealLipschitzWith_iff]
/-- Representation $\mathrm{Lip}(X, Y) = \bigcup_{\sigma \ge 0} \mathrm{Lip}(X, Y, \sigma)$. -/
theorem lipSet_eq_iUnion : lipSet X Y = ⋃ σ ≥ (0 : ℝ), lipWithSet X Y σ := by
  ext f; simp only [mem_lipSet_iff_exists, Set.mem_iUnion, mem_lipWithSet_iff, exists_prop]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ.1, hσ⟩, fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩⟩
lemma IsRealLipschitzWith.nonneg {σ : ℝ} {f : X → Y} (hf : IsRealLipschitzWith σ f) : 0 ≤ σ :=
  hf.1
lemma IsRealLipschitzWith.dist_le_mul {σ : ℝ} {f : X → Y} (hf : IsRealLipschitzWith σ f)
    (x y : X) : dist (f x) (f y) ≤ σ * dist x y := hf.2 x y
lemma IsRealLipschitzWith.lipschitzWith {σ : ℝ} {f : X → Y} (hf : IsRealLipschitzWith σ f) :
    LipschitzWith σ.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.coe_toNNReal σ hf.1]; exact hf.2 x y
lemma isRealLipschitzWith_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    IsRealLipschitzWith (K : ℝ) f := ⟨K.coe_nonneg, hf.dist_le_mul⟩

/-- Equivalence between `IsRealLipschitzWith σ f` and `0 ≤ σ ∧ LipschitzWith σ.toNNReal f`. -/
theorem isRealLipschitzWith_iff_nonneg_and_lipschitzWith {σ : ℝ} {f : X → Y} :
    IsRealLipschitzWith σ f ↔ 0 ≤ σ ∧ LipschitzWith σ.toNNReal f := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.lipschitzWith⟩, fun ⟨hσ, hf⟩ ↦ ⟨hσ, fun x y ↦ ?_⟩⟩
  simpa only [Real.coe_toNNReal σ hσ] using hf.dist_le_mul x y

lemma IsRealLipschitzWith.isLipschitz {σ : ℝ} {f : X → Y} (hf : IsRealLipschitzWith σ f) :
    IsLipschitz f := isLipschitz_of_lipschitzWith hf.lipschitzWith
lemma isLipschitz_iff_exists_isRealLipschitzWith {f : X → Y} :
    IsLipschitz f ↔ ∃ σ : ℝ, IsRealLipschitzWith σ f := by
  rw [← mem_lipSet_iff, mem_lipSet_iff_exists]
lemma IsRealLipschitzWith.mono {σ τ : ℝ} {f : X → Y} (hf : IsRealLipschitzWith σ f)
    (hστ : σ ≤ τ) : IsRealLipschitzWith τ f :=
  ⟨hf.1.trans hστ, fun x y ↦ (hf.2 x y).trans (mul_le_mul_of_nonneg_right hστ dist_nonneg)⟩
lemma IsRealLipschitzWith.uniformContinuous {σ : ℝ} {f : X → Y}
    (hf : IsRealLipschitzWith σ f) : UniformContinuous f := hf.lipschitzWith.uniformContinuous
lemma isRealLipschitzWith_const {σ : ℝ} (hσ : 0 ≤ σ) (y₀ : Y) :
    IsRealLipschitzWith σ (Function.const X y₀) :=
  ⟨hσ, fun _ _ ↦ by simp [mul_nonneg hσ dist_nonneg]⟩
lemma isRealLipschitzWith_distFrom (x₀ : X) : IsRealLipschitzWith 1 (distFrom x₀) := by
  simpa only [NNReal.coe_one, distFrom_def] using
    isRealLipschitzWith_of_lipschitzWith (LipschitzWith.dist_right x₀)
lemma IsRealLipschitzOnWith.nonneg {σ : ℝ} {f : X → Y} {A : Set X}
    (hf : IsRealLipschitzOnWith σ f A) : 0 ≤ σ := hf.1
lemma IsRealLipschitzOnWith.dist_le_mul {σ : ℝ} {f : X → Y} {A : Set X}
    (hf : IsRealLipschitzOnWith σ f A) {x : X} (hx : x ∈ A) {y : X} (hy : y ∈ A) :
    dist (f x) (f y) ≤ σ * dist x y := hf.2 x hx y hy

/-- Equivalence of `IsRealLipschitzOnWith σ f A` with `0 ≤ σ ∧ LipschitzOnWith σ.toNNReal f A`. -/
theorem isRealLipschitzOnWith_iff_nonneg_and_lipschitzOnWith {σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealLipschitzOnWith σ f A ↔ 0 ≤ σ ∧ LipschitzOnWith σ.toNNReal f A := by
  rw [lipschitzOnWith_iff_dist_le_mul, isRealLipschitzOnWith_iff]
  refine ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, h⟩ ↦ ⟨hσ, ?_⟩⟩ <;>
    simpa only [Real.coe_toNNReal σ hσ] using h
lemma isRealLipschitzOnWith_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith K f A) : IsRealLipschitzOnWith (K : ℝ) f A :=
  ⟨K.coe_nonneg, lipschitzOnWith_iff_dist_le_mul.mp hf⟩

/-- Subset restriction equivalence: `f` is `σ`-Lipschitz on `A` iff `A.domRestrict f` is globally
`σ`-Lipschitz on the subtype `A`. -/
theorem isRealLipschitzOnWith_iff_restrict {σ : ℝ} {f : X → Y} {A : Set X} :
    IsRealLipschitzOnWith σ f A ↔ IsRealLipschitzWith σ (A.domRestrict f) := by
  simp only [isRealLipschitzOnWith_iff, isRealLipschitzWith_iff, Subtype.forall,
    Set.domRestrict_apply, Subtype.dist_eq]
lemma isRealLipschitzOnWith_univ {σ : ℝ} {f : X → Y} :
    IsRealLipschitzOnWith σ f Set.univ ↔ IsRealLipschitzWith σ f := by
  simp only [isRealLipschitzOnWith_iff, isRealLipschitzWith_iff, Set.mem_univ, forall_const]
lemma IsRealLipschitzWith.isRealLipschitzOnWith {σ : ℝ} {f : X → Y}
    (hf : IsRealLipschitzWith σ f) (A : Set X) : IsRealLipschitzOnWith σ f A :=
  ⟨hf.1, fun x _ y _ ↦ hf.2 x y⟩
lemma IsRealLipschitzOnWith.mono {σ τ : ℝ} {f : X → Y} {A B : Set X}
    (hf : IsRealLipschitzOnWith σ f A) (hστ : σ ≤ τ) (hBA : B ⊆ A) :
    IsRealLipschitzOnWith τ f B :=
  ⟨hf.1.trans hστ, fun x hx y hy ↦
    (hf.2 x (hBA hx) y (hBA hy)).trans (mul_le_mul_of_nonneg_right hστ dist_nonneg)⟩

/-- Every Lipschitz map sends bounded subsets to bounded subsets. -/
theorem isBounded_image_of_isLipschitz {f : X → Y} (hf : IsLipschitz f) {s : Set X}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (f '' s) := by
  obtain ⟨_, hL⟩ := isLipschitz_iff.mp hf; exact hL.isBounded_image hs
end PseudoMetricProperties

section SeminormAlgebra
variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Pointwise addition of `σ`-Lipschitz and `τ`-Lipschitz maps is `(σ + τ)`-Lipschitz. -/
theorem IsRealLipschitzWith.add {σ τ : ℝ} {f g : X → E} (hf : IsRealLipschitzWith σ f)
    (hg : IsRealLipschitzWith τ g) : IsRealLipschitzWith (σ + τ) (f + g) :=
  ⟨add_nonneg hf.1 hg.1, fun x y ↦ (dist_add_add_le (f x) (g x) (f y) (g y)).trans
    ((add_le_add (hf.2 x y) (hg.2 x y)).trans_eq (add_mul σ τ (dist x y)).symm)⟩
lemma IsRealLipschitzWith.neg {σ : ℝ} {f : X → E} (hf : IsRealLipschitzWith σ f) :
    IsRealLipschitzWith σ (-f) :=
  ⟨hf.1, fun x y ↦ by simpa only [Pi.neg_apply, dist_neg_neg] using hf.2 x y⟩
lemma IsRealLipschitzWith.sub {σ τ : ℝ} {f g : X → E} (hf : IsRealLipschitzWith σ f)
    (hg : IsRealLipschitzWith τ g) : IsRealLipschitzWith (σ + τ) (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

variable [NormedSpace ℝ E]
/-- Scalar multiplication of a `σ`-Lipschitz map by `c : ℝ` is `(|c| * σ)`-Lipschitz. -/
theorem IsRealLipschitzWith.smul (c : ℝ) {σ : ℝ} {f : X → E} (hf : IsRealLipschitzWith σ f) :
    IsRealLipschitzWith (|c| * σ) (c • f) :=
  ⟨mul_nonneg (abs_nonneg c) hf.1, fun x y ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀ c (f x) (f y), Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 x y) (abs_nonneg c)⟩
end SeminormAlgebra

/-- Type wrapper equipping a carrier `α` with the `{0, 1}`-valued discrete metric. -/
@[expose] def DiscreteMetric (α : Type*) : Type _ := α
/-- Canonical equivalence from `α` to `DiscreteMetric α`. -/
def DiscreteMetric.toDiscrete (α : Type*) : α ≃ DiscreteMetric α := Equiv.refl α
/-- Canonical equivalence from `DiscreteMetric α` back to `α`. -/
def DiscreteMetric.ofDiscrete (α : Type*) : DiscreteMetric α ≃ α := Equiv.refl α
@[simp, grind =] lemma DiscreteMetric.ofDiscrete_toDiscrete {α : Type*} (x : α) :
    DiscreteMetric.ofDiscrete α (DiscreteMetric.toDiscrete α x) = x := by rfl
@[simp, grind =] lemma DiscreteMetric.toDiscrete_ofDiscrete {α : Type*} (x : DiscreteMetric α) :
    DiscreteMetric.toDiscrete α (DiscreteMetric.ofDiscrete α x) = x := by rfl

/-- Classical `{0, 1}`-valued discrete `MetricSpace` structure on `DiscreteMetric α`. -/
noncomputable instance instMetricSpaceDiscreteMetric (α : Type*) :
    MetricSpace (DiscreteMetric α) := by
  classical
  let d : DiscreteMetric α → DiscreteMetric α → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_self : ∀ x : DiscreteMetric α, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y : DiscreteMetric α, d x y = d y x := fun x y ↦ by
    by_cases h : x = y <;> simp [d, h, Ne.symm]
  have hd_tri : ∀ x y z : DiscreteMetric α, d x z ≤ d x y + d y z := fun x y z ↦ by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all [d]
  exact
    { dist := d, dist_self := hd_self, dist_comm := hd_comm, dist_triangle := hd_tri
      edist x y := ENNReal.ofReal (d x y), edist_dist _ _ := rfl
      toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri, uniformity_dist := rfl
      toBornology := Bornology.ofDist d hd_comm hd_tri, cobounded_sets := rfl
      eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [d, hne] at h }

/-- Distance between distinct points in `DiscreteMetric α` equals `1`. -/
theorem dist_discreteMetric_of_ne {α : Type*} {x y : DiscreteMetric α} (hne : x ≠ y) :
    dist x y = 1 := by classical simp [dist, hne]
lemma dist_discreteMetric_le_one {α : Type*} (x y : DiscreteMetric α) : dist x y ≤ 1 := by
  by_cases h : x = y
  · simp [h]
  · rw [dist_discreteMetric_of_ne h]
/-- Every discrete metric space `DiscreteMetric α` is bounded as a subset of itself. -/
theorem isBounded_univ_discreteMetric (α : Type*) :
    Bornology.IsBounded (Set.univ : Set (DiscreteMetric α)) :=
  isBounded_iff.mpr ⟨1, fun x _ y _ ↦ dist_discreteMetric_le_one x y⟩

/-- Natural-number inclusion $\mathrm{id} : \mathbb{N} \to \mathbb{R}$ on `DiscreteMetric ℕ`. -/
def natCastDiscrete : DiscreteMetric ℕ → ℝ := fun n ↦ (DiscreteMetric.ofDiscrete ℕ n : ℝ)
lemma natCastDiscrete_def :
    natCastDiscrete = fun n ↦ (DiscreteMetric.ofDiscrete ℕ n : ℝ) := by rfl
@[simp, grind =] lemma natCastDiscrete_apply (n : DiscreteMetric ℕ) :
    natCastDiscrete n = (DiscreteMetric.ofDiscrete ℕ n : ℝ) := by rfl

/-- `natCastDiscrete` is uniformly continuous on `DiscreteMetric ℕ` (with modulus `1 / 2`). -/
theorem uniformContinuous_natCastDiscrete : UniformContinuous natCastDiscrete := by
  refine IsRealModulusOfUniformContinuity.uniformContinuous (ω := fun _ ↦ 1 / 2) fun ε hε ↦
    ⟨by norm_num, fun x y hxy ↦ ?_⟩
  by_cases h : x = y
  · simp [h, hε.le]
  · rw [dist_discreteMetric_of_ne h] at hxy; norm_num at hxy
/-- The range of `natCastDiscrete` is unbounded in `ℝ`. -/
theorem not_isBounded_range_natCastDiscrete :
    ¬ Bornology.IsBounded (Set.range natCastDiscrete) := fun hbdd ↦ by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle := hC (n : ℝ) ⟨DiscreteMetric.toDiscrete ℕ n, by simp⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle; linarith
/-- Although `natCastDiscrete` is uniformly continuous on the bounded space `DiscreteMetric ℕ`, it
is not Lipschitz. -/
theorem not_isLipschitz_natCastDiscrete : ¬ IsLipschitz natCastDiscrete := fun hlip ↦ by
  have himg := isBounded_image_of_isLipschitz hlip (isBounded_univ_discreteMetric ℕ)
  rw [Set.image_univ] at himg; exact not_isBounded_range_natCastDiscrete himg

/-- Every point-distance function on `X` is Lipschitz: $U_0(X) \subseteq \mathrm{Lip}(X)$. -/
theorem distFunSet_subset_lipSet (X : Type*) [PseudoMetricSpace X] :
    distFunSet X ⊆ lipSet X ℝ := by
  rintro _ ⟨x₀, rfl⟩; exact mem_lipSet_iff.mpr (isRealLipschitzWith_distFrom x₀).isLipschitz
/-- Every constant real-valued function on `X` is Lipschitz:
$\mathrm{Const}(X) \subseteq \mathrm{Lip}(X)$. -/
theorem constSet_subset_lipSet (X : Type*) [PseudoMetricSpace X] : constSet X ⊆ lipSet X ℝ := by
  rintro _ ⟨a, rfl⟩; exact mem_lipSet_iff.mpr (isLipschitz_const a)

section AlgebraAndDensity
variable {X : Type*} [PseudoMetricSpace X]

/-- $\mathrm{Lip}(X)$ is closed under pointwise addition. -/
theorem add_mem_lipSet {f g : X → ℝ} (hf : f ∈ lipSet X ℝ) (hg : g ∈ lipSet X ℝ) :
    f + g ∈ lipSet X ℝ :=
  mem_lipSet_iff.mpr ((mem_lipSet_iff.mp hf).add (mem_lipSet_iff.mp hg))
/-- $\mathrm{Lip}(X)$ is closed under real scalar multiplication. -/
theorem smul_mem_lipSet (c : ℝ) {f : X → ℝ} (hf : f ∈ lipSet X ℝ) : c • f ∈ lipSet X ℝ :=
  mem_lipSet_iff.mpr ((mem_lipSet_iff.mp hf).smul c)

/-- If every uniformly continuous real-valued function on `X` has bounded range, then the product
of any two real-valued Lipschitz functions on `X` is Lipschitz. -/
theorem isLipschitz_mul_of_forall_uniformContinuous_isBounded
    (hbdd : ∀ h : X → ℝ, UniformContinuous h → Bornology.IsBounded (Set.range h))
    {f g : X → ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g) : IsLipschitz (f * g) := by
  obtain ⟨Mf, hMf_pos, hMf⟩ := (hbdd f hf.uniformContinuous).exists_pos_norm_le
  obtain ⟨Mg, _, hMg⟩ := (hbdd g hg.uniformContinuous).exists_pos_norm_le
  obtain ⟨σf, hσf₀, hσf⟩ := isLipschitz_iff_exists_real.mp hf
  obtain ⟨σg, hσg₀, hσg⟩ := isLipschitz_iff_exists_real.mp hg
  refine isLipschitz_iff_exists_real.mpr ⟨Mf * σg + σf * Mg, by positivity, fun x y ↦ ?_⟩
  have hfx : |f x| ≤ Mf := hMf (f x) ⟨x, rfl⟩
  have hgy : |g y| ≤ Mg := hMg (g y) ⟨y, rfl⟩
  have hdf := hσf x y; have hdg := hσg x y; rw [Real.dist_eq] at hdf hdg ⊢
  calc |f x * g x - f y * g y|
    _ = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ Mf * (σg * dist x y) + (σf * dist x y) * Mg :=
      add_le_add (mul_le_mul hfx hdg (abs_nonneg _) hMf_pos.le)
        (mul_le_mul hdf hgy (abs_nonneg _) (mul_nonneg hσf₀ dist_nonneg))
    _ = (Mf * σg + σf * Mg) * dist x y := by ring

lemma mul_mem_lipSet_of_forall_uniformContinuous_isBounded
    (hbdd : ∀ h : X → ℝ, UniformContinuous h → Bornology.IsBounded (Set.range h))
    {f g : X → ℝ} (hf : f ∈ lipSet X ℝ) (hg : g ∈ lipSet X ℝ) : f * g ∈ lipSet X ℝ :=
  mem_lipSet_iff.mpr (isLipschitz_mul_of_forall_uniformContinuous_isBounded hbdd
    (mem_lipSet_iff.mp hf) (mem_lipSet_iff.mp hg))

/-- Every uniformly continuous real-valued function on a totally bounded pseudometric space has
bounded range. -/
theorem isBounded_range_of_totallyBounded_of_uniformContinuous
    (hX : TotallyBounded (Set.univ : Set X)) {f : X → ℝ} (hf : UniformContinuous f) :
    Bornology.IsBounded (Set.range f) := by
  rw [← Set.image_univ]; exact (hX.image hf).isBounded

/-- On a nonempty totally bounded pseudometric space, `paschHausdorffLower σ f x` is the
constructive infimum of `{f y + σ * dist x y | y : X}`. -/
theorem isConstructiveInf_paschHausdorffLower_of_totallyBounded [Nonempty X]
    (hX : TotallyBounded (Set.univ : Set X)) {f : X → ℝ} (hf : UniformContinuous f)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : X) :
    IsConstructiveInf ((fun y ↦ f y + σ * dist x y) '' Set.univ)
      (paschHausdorffLower σ f x) := by
  obtain ⟨M, _, hM⟩ :=
    (isBounded_range_of_totallyBounded_of_uniformContinuous hX hf).exists_pos_norm_le
  have hbdd : BddBelow ((fun y ↦ f y + σ * dist x y) '' (Set.univ : Set X)) :=
    ⟨-M, by rintro _ ⟨y, -, rfl⟩; linarith [neg_le_of_abs_le (hM (f y) ⟨y, rfl⟩),
      mul_nonneg hσ (dist_nonneg (x := x) (y := y))]⟩
  rw [paschHausdorffLower_def, paschHausdorffLowerOn_apply]
  exact isConstructiveInf_iff_nonempty_and_isGLB.mpr
    ⟨Set.univ_nonempty.image _, isGLB_csInf (Set.univ_nonempty.image _) hbdd⟩

/-- On a nonempty totally bounded pseudometric space, `paschHausdorffUpper σ f x` is the
constructive supremum of `{f y - σ * dist x y | y : X}`. -/
theorem isConstructiveSup_paschHausdorffUpper_of_totallyBounded [Nonempty X]
    (hX : TotallyBounded (Set.univ : Set X)) {f : X → ℝ} (hf : UniformContinuous f)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : X) :
    IsConstructiveSup ((fun y ↦ f y - σ * dist x y) '' Set.univ)
      (paschHausdorffUpper σ f x) := by
  obtain ⟨M, _, hM⟩ :=
    (isBounded_range_of_totallyBounded_of_uniformContinuous hX hf).exists_pos_norm_le
  have hbdd : BddAbove ((fun y ↦ f y - σ * dist x y) '' (Set.univ : Set X)) :=
    ⟨M, by rintro _ ⟨y, -, rfl⟩; linarith [le_of_abs_le (hM (f y) ⟨y, rfl⟩),
      mul_nonneg hσ (dist_nonneg (x := x) (y := y))]⟩
  rw [paschHausdorffUpper_def, paschHausdorffUpperOn_apply]
  exact isConstructiveSup_iff_nonempty_and_isLUB.mpr
    ⟨Set.univ_nonempty.image _, isLUB_csSup (Set.univ_nonempty.image _) hbdd⟩

/-- Extremal Lipschitz sandwich theorem on totally bounded pseudometric spaces: for any uniformly
continuous `f : X → ℝ` and `ε > 0`, there exist `σ > 0` and `σ`-Lipschitz functions
`gLower, gUpper : X → ℝ` satisfying (i) `f - ε ≤ gLower ≤ f ≤ gUpper ≤ f + ε`, (ii) `gLower` is
the largest `σ`-Lipschitz minorant of `f`, (iii) `gUpper` is the smallest `σ`-Lipschitz majorant
of `f`, and (iv) `(gLower, gUpper)` is the unique pair in `lipWithSet X ℝ σ` satisfying
(i)--(iii). -/
theorem exists_lipschitz_sandwich_of_totallyBounded
    (hX : TotallyBounded (Set.univ : Set X)) {f : X → ℝ} (hf : UniformContinuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ gLower gUpper : X → ℝ,
      IsRealLipschitzWith σ gLower ∧ IsRealLipschitzWith σ gUpper ∧
      (∀ x : X, f x - ε ≤ gLower x ∧ gLower x ≤ f x ∧ f x ≤ gUpper x ∧ gUpper x ≤ f x + ε) ∧
      (∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, e x ≤ f x) → ∀ x : X, e x ≤ gLower x) ∧
      (∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, f x ≤ e x) → ∀ x : X, gUpper x ≤ e x) ∧
      (∀ hLower hUpper : X → ℝ,
        hLower ∈ lipWithSet X ℝ σ → hUpper ∈ lipWithSet X ℝ σ →
        (∀ x : X, f x - ε ≤ hLower x ∧ hLower x ≤ f x ∧ f x ≤ hUpper x ∧ hUpper x ≤ f x + ε) →
        (∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, e x ≤ f x) → ∀ x : X, e x ≤ hLower x) →
        (∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, f x ≤ e x) → ∀ x : X, hUpper x ≤ e x) →
        hLower = gLower ∧ hUpper = gUpper) := by
  obtain ⟨M, hM_pos, hM⟩ :=
    (isBounded_range_of_totallyBounded_of_uniformContinuous hX hf).exists_pos_norm_le
  obtain ⟨ω, hω⟩ := uniformContinuous_iff_exists_isRealModulusOfUniformContinuity.mp hf
  have hω_pos : 0 < ω ε := hω.pos hε
  let σ : ℝ := 2 * M / ω ε
  have hσ_pos : 0 < σ := div_pos (by linarith) hω_pos
  have hσ_nn : 0 ≤ σ := hσ_pos.le
  have hf_lo : ∀ y ∈ (Set.univ : Set X), -M ≤ f y := fun y _ ↦
    neg_le_of_abs_le (hM (f y) ⟨y, rfl⟩)
  have hf_hi : ∀ y ∈ (Set.univ : Set X), f y ≤ M := fun y _ ↦ le_of_abs_le (hM (f y) ⟨y, rfl⟩)
  let gLower : X → ℝ := paschHausdorffLower σ f
  let gUpper : X → ℝ := paschHausdorffUpper σ f
  have hgL_lip : IsRealLipschitzWith σ gLower := ⟨hσ_nn, fun x₁ x₂ ↦ by
    have hL := (lipschitzWith_paschHausdorffLowerOn hσ_nn ⟨x₁, trivial⟩ hf_lo).dist_le_mul x₁ x₂
    rwa [Real.coe_toNNReal σ hσ_nn, paschHausdorffLowerOn_univ, paschHausdorffLowerOn_univ] at hL⟩
  have hgU_lip : IsRealLipschitzWith σ gUpper := ⟨hσ_nn, fun x₁ x₂ ↦ by
    have hU := (lipschitzWith_paschHausdorffUpperOn hσ_nn ⟨x₁, trivial⟩ hf_hi).dist_le_mul x₁ x₂
    rwa [Real.coe_toNNReal σ hσ_nn, paschHausdorffUpperOn_univ, paschHausdorffUpperOn_univ] at hU⟩
  have hfar : ∀ x y : X, ¬ dist x y ≤ ω ε → 2 * M < σ * dist x y := fun x y hd ↦ by
    have hd_gt : ω ε < dist x y := lt_of_not_ge hd
    dsimp only [σ]; rw [div_mul_eq_mul_div, lt_div_iff₀ hω_pos]; nlinarith
  have hbounds : ∀ x : X,
      f x - ε ≤ gLower x ∧ gLower x ≤ f x ∧ f x ≤ gUpper x ∧ gUpper x ≤ f x + ε := fun x ↦ by
    have hneX : Nonempty X := ⟨x⟩
    have hinf := isConstructiveInf_paschHausdorffLower_of_totallyBounded hX hf hσ_nn x
    have hsup := isConstructiveSup_paschHausdorffUpper_of_totallyBounded hX hf hσ_nn x
    refine ⟨?_, by simpa only [paschHausdorffLowerOn_univ] using
        paschHausdorffLowerOn_le_self hσ_nn hf_lo (Set.mem_univ x),
      by simpa only [paschHausdorffUpperOn_univ] using
        self_le_paschHausdorffUpperOn hσ_nn hf_hi (Set.mem_univ x), ?_⟩
    · by_contra hlt; obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := hinf.exists_lt_of_gt (lt_of_not_ge hlt)
      by_cases hd : dist x y ≤ ω ε
      · have hfy := hω.dist_le hε hd; rw [Real.dist_eq] at hfy
        linarith [(abs_le.mp hfy).2, mul_nonneg hσ_nn (dist_nonneg (x := x) (y := y))]
      · linarith [hfar x y hd, hf_hi x trivial, hf_lo y trivial]
    · by_contra hgt; obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := hsup.exists_gt_of_lt (lt_of_not_ge hgt)
      by_cases hd : dist x y ≤ ω ε
      · have hfy := hω.dist_le hε hd; rw [Real.dist_eq] at hfy
        linarith [(abs_le.mp hfy).1, mul_nonneg hσ_nn (dist_nonneg (x := x) (y := y))]
      · linarith [hfar x y hd, hf_lo x trivial, hf_hi y trivial]
  have hmax : ∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, e x ≤ f x) →
      ∀ x : X, e x ≤ gLower x := fun e he hle x ↦ by
    simpa only [paschHausdorffLowerOn_univ] using
      le_paschHausdorffLowerOn_of_lipschitzOnWith hσ_nn ⟨x, trivial⟩
        he.lipschitzWith.lipschitzOnWith (fun y _ ↦ hle y) (Set.mem_univ x)
  have hmin : ∀ e : X → ℝ, IsRealLipschitzWith σ e → (∀ x : X, f x ≤ e x) →
      ∀ x : X, gUpper x ≤ e x := fun e he hle x ↦ by
    simpa only [paschHausdorffUpperOn_univ] using
      paschHausdorffUpperOn_le_of_lipschitzOnWith hσ_nn ⟨x, trivial⟩
        he.lipschitzWith.lipschitzOnWith (fun y _ ↦ hle y) (Set.mem_univ x)
  refine ⟨σ, hσ_pos, gLower, gUpper, hgL_lip, hgU_lip, hbounds, hmax, hmin, ?_⟩
  intro hLower hUpper hhL_lip hhU_lip hh_bounds hh_max hh_min
  rw [mem_lipWithSet_iff] at hhL_lip hhU_lip
  exact ⟨funext fun x ↦ le_antisymm (hmax hLower hhL_lip (fun y ↦ (hh_bounds y).2.1) x)
      (hh_max gLower hgL_lip (fun y ↦ (hbounds y).2.1) x),
    funext fun x ↦ le_antisymm (hh_min gUpper hgU_lip (fun y ↦ (hbounds y).2.2.1) x)
      (hmin hUpper hhU_lip (fun y ↦ (hh_bounds y).2.2.1) x)⟩

/-- Uniform density of real-valued Lipschitz functions in uniformly continuous functions on
totally bounded pseudometric spaces: for every uniformly continuous `f : X → ℝ` and `ε > 0`, there
exists a Lipschitz function `g : X → ℝ` satisfying `|f x - g x| ≤ ε` for all `x : X` and
`uniformNorm (fun x ↦ f x - g x) ≤ ε`. -/
theorem exists_isLipschitz_uniform_approx_of_totallyBounded
    (hX : TotallyBounded (Set.univ : Set X)) {f : X → ℝ} (hf : UniformContinuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, IsLipschitz g ∧ (∀ x : X, |f x - g x| ≤ ε) ∧
      uniformNorm (fun x ↦ f x - g x) ≤ ε := by
  obtain ⟨_, _, gLower, _, hgL_lip, _, hbounds, _, _, _⟩ :=
    exists_lipschitz_sandwich_of_totallyBounded hX hf hε
  have hpt : ∀ x : X, |f x - gLower x| ≤ ε := fun x ↦ by
    have hb := hbounds x
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2.1], by linarith [hb.1, hb.2.1]⟩
  refine ⟨gLower, hgL_lip.isLipschitz, hpt, ?_⟩
  rw [uniformNorm_def, uniformNormOn_def]
  by_cases hne : (Set.univ : Set X).Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, -, rfl⟩; exact hpt x)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]; exact hε.le

end AlgebraAndDensity

end Papers.arxiv_1804_06757
