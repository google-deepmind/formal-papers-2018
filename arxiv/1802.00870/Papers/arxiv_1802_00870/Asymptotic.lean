module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siniša Miličić, "Box counting dimensions of generalised fractal nests", arXiv:1802.00870 (v1),
https://arxiv.org/abs/1802.00870 (DOI: https://doi.org/10.1016/j.chaos.2018.05.025). Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Equivalence, Cutoff Indices, and Power-Sum Estimates

This module formalizes the mutual-boundedness asymptotic equivalence relation (`AsympEquivOn`,
`AsympEquivSeq`, and the `ℝ≥0∞` counterpart `AsympEquivOnENN`), summation-composition closure,
the cutoff indices `nestCutoffM1` and `nestCutoffM2` separating the isolated tail and core of an
`α`-regular fractal nest on the sharp domain `Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2)`, and the
power-sum and logarithmic asymptotic bounds used to evaluate tail and core Minkowski contents.

## Main declarations

- **Mutual-boundedness equivalence (`AsympEquivOn`, `AsympEquivSeq`, `AsympEquivOnENN`)**:
  - `Papers.arxiv_1802_00870.AsympEquivOn`, `Papers.arxiv_1802_00870.asympEquivOn_def`,
    `Papers.arxiv_1802_00870.asympEquivOn_iff`
  - `Papers.arxiv_1802_00870.AsympEquivSeq`, `Papers.arxiv_1802_00870.asympEquivSeq_def`,
    `Papers.arxiv_1802_00870.asympEquivSeq_iff`
  - `Papers.arxiv_1802_00870.AsympEquivOn.refl`,
    `Papers.arxiv_1802_00870.AsympEquivOn.symm`,
    `Papers.arxiv_1802_00870.AsympEquivOn.trans`,
    `Papers.arxiv_1802_00870.AsympEquivSeq.refl`,
    `Papers.arxiv_1802_00870.AsympEquivSeq.symm`,
    `Papers.arxiv_1802_00870.AsympEquivSeq.trans`
  - `Papers.arxiv_1802_00870.AsympEquivOn.add`,
    `Papers.arxiv_1802_00870.AsympEquivOn.mul`,
    `Papers.arxiv_1802_00870.AsympEquivOn.const_mul`,
    `Papers.arxiv_1802_00870.AsympEquivOn.mul_const`,
    `Papers.arxiv_1802_00870.asympEquivOn_const_mul_self`,
    `Papers.arxiv_1802_00870.asympEquivOn_mul_const_self`,
    `Papers.arxiv_1802_00870.AsympEquivOn.rpow`,
    `Papers.arxiv_1802_00870.AsympEquivOn.inv`,
    `Papers.arxiv_1802_00870.AsympEquivOn.div`,
    `Papers.arxiv_1802_00870.AsympEquivOn.mono`,
    `Papers.arxiv_1802_00870.AsympEquivOn.comp`,
    `Papers.arxiv_1802_00870.AsympEquivOn.congr_left`,
    `Papers.arxiv_1802_00870.AsympEquivOn.congr_right`,
    `Papers.arxiv_1802_00870.AsympEquivOn.congr`,
    `Papers.arxiv_1802_00870.AsympEquivOn.of_bounds`,
    `Papers.arxiv_1802_00870.AsympEquivOn.of_le_of_le`,
    `Papers.arxiv_1802_00870.AsympEquivOn.tendsto_atTop_iff`,
    `Papers.arxiv_1802_00870.AsympEquivOn.tendsto_zero_iff`
  - `Papers.arxiv_1802_00870.AsympEquivOnENN`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_def`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_iff`,
    `Papers.arxiv_1802_00870.AsympEquivOn.toENNReal`,
    `Papers.arxiv_1802_00870.AsympEquivOnENN.toReal`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_iff_toReal`
- **Summation composition**:
  - `Papers.arxiv_1802_00870.asympEquivOn_finset_sum_comp`,
    `Papers.arxiv_1802_00870.asympEquivOn_sum_comp`,
    `Papers.arxiv_1802_00870.asympEquivOn_sum_range_comp`,
    `Papers.arxiv_1802_00870.asympEquivOn_finset_sum_mul_comp`,
    `Papers.arxiv_1802_00870.asympEquivOn_sum_mul_comp`,
    `Papers.arxiv_1802_00870.asympEquivOn_sum_range_mul_comp`,
    `Papers.arxiv_1802_00870.asympEquivSeq_sum_comp`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_finset_sum_comp`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_sum_comp`,
    `Papers.arxiv_1802_00870.asympEquivOnENN_sum_range_comp`
- **Gap bounds and cutoff indices**:
  - `Papers.arxiv_1802_00870.rpow_sub_succ_bounds`,
    `Papers.arxiv_1802_00870.asympEquivSeq_rpow_sub_succ`,
    `Papers.arxiv_1802_00870.not_exists_m1_of_gt_half_gap`
  - `Papers.arxiv_1802_00870.nestCutoffM1`,
    `Papers.arxiv_1802_00870.nestCutoffM2`,
    `Papers.arxiv_1802_00870.nestCutoffM1_pos`,
    `Papers.arxiv_1802_00870.nestCutoffM1_spec`,
    `Papers.arxiv_1802_00870.nestCutoffM2_spec`,
    `Papers.arxiv_1802_00870.nestCutoffM1_asympEquivOn`,
    `Papers.arxiv_1802_00870.nestCutoffM2_asympEquivOn`,
    `Papers.arxiv_1802_00870.nestCutoffM1_tendsto_atTop`,
    `Papers.arxiv_1802_00870.nestCutoffM2_tendsto_atTop`,
    `Papers.arxiv_1802_00870.exists_cutoff_m1_m2`
- **Power-sum asymptotics and logarithmic limit helpers**:
  - `Papers.arxiv_1802_00870.asympEquivSeq_sum_rpow_of_neg_one_lt`,
    `Papers.arxiv_1802_00870.asympEquivSeq_sum_range_rpow_of_neg_one_lt`,
    `Papers.arxiv_1802_00870.asympEquivSeq_sum_rpow_of_lt_neg_one`,
    `Papers.arxiv_1802_00870.asympEquivSeq_harmonic`,
    `Papers.arxiv_1802_00870.asympEquivOn_one_add_log_of_rpow_neg`,
    `Papers.arxiv_1802_00870.nestCutoffM1_one_add_log_asympEquivOn`
  - `Papers.arxiv_1802_00870.tendsto_rpow_mul_one_sub_log_zero`,
    `Papers.arxiv_1802_00870.tendsto_rpow_neg_mul_one_sub_log_atTop`,
    `Papers.arxiv_1802_00870.tendsto_one_sub_log_atTop`

## Source correspondence

Corresponds to `nests1.tex` (`arXiv:1802.00870v1`):
- Section 4.1 (`Asymptotic notation`, Definition 6, lines 650–671): `AsympEquivOn`,
  `AsympEquivSeq`, and equivalence/closure properties.
- Section 4.2, Lemma 1 (lines 674–689): `asympEquivOn_sum_comp`,
  `asympEquivOn_sum_range_comp`.
- Section 4.2, Lemma 6 (lines 787–816): `rpow_sub_succ_bounds`,
  `asympEquivSeq_rpow_sub_succ`, `nestCutoffM1`, `nestCutoffM2`, `exists_cutoff_m1_m2`.
- Section 4.2, power-sum and `αδ = 1` limit estimates in Theorem 1 (lines
  845–890): `asympEquivSeq_sum_rpow_of_neg_one_lt`, `asympEquivSeq_sum_rpow_of_lt_neg_one`,
  `asympEquivSeq_harmonic`, `tendsto_rpow_mul_one_sub_log_zero`,
  `tendsto_rpow_neg_mul_one_sub_log_atTop`, `tendsto_one_sub_log_atTop`.

## Formalization Notes

- In `nests1.tex` (`arXiv:1802.00870v1`), Lemma 1 (line 677)
  prints `g` and `h` in the displayed sum equivalence despite declaring `f, g : I → ℝ` and
  proving the statement for `f` and `g` in lines 680–687.
- In `nests1.tex` (`arXiv:1802.00870v1`), Lemma 6 (lines 787–796)
  quantifies over all `ε > 0`, whereas positive integers `m₁ ≥ 1` satisfying
  `2 * ε ≤ m₁ ^ (-α) - (m₁ + 1) ^ (-α)` exist if and only if `ε ≤ (1 - 2 ^ (-α)) / 2`
  (`not_exists_m1_of_gt_half_gap`), since `k ↦ k ^ (-α) - (k + 1) ^ (-α)` attains its maximum
  `1 - 2 ^ (-α)` at `k = 1`.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_1802_00870

/-! ### Mutual-boundedness equivalence on a domain -/

section AsympEquiv

/-- Two real-valued functions `f` and `g` are mutually bounded (asymptotically equivalent) on a
domain `I : Set α` if there exists `M ≥ 1` such that `M⁻¹ * g x ≤ f x ≤ M * g x` for all
`x ∈ I`. -/
def AsympEquivOn {α : Type*} (I : Set α) (f g : α → ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I, M⁻¹ * g x ≤ f x ∧ f x ≤ M * g x

/-- Definitional equality for `AsympEquivOn`. -/
theorem asympEquivOn_def {α : Type*} (I : Set α) (f g : α → ℝ) :
    AsympEquivOn I f g = (∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I, M⁻¹ * g x ≤ f x ∧ f x ≤ M * g x) :=
  rfl

@[simp, grind =]
theorem asympEquivOn_iff {α : Type*} {I : Set α} {f g : α → ℝ} :
    AsympEquivOn I f g ↔ ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I, M⁻¹ * g x ≤ f x ∧ f x ≤ M * g x :=
  Iff.rfl

/-- Two real sequences `a` and `b` are asymptotically equivalent if they are mutually bounded on
`{k : ℕ | 1 ≤ k}`. -/
def AsympEquivSeq (a b : ℕ → ℝ) : Prop :=
  AsympEquivOn {k : ℕ | 1 ≤ k} a b

/-- Definitional equality for `AsympEquivSeq`. -/
theorem asympEquivSeq_def (a b : ℕ → ℝ) :
    AsympEquivSeq a b = AsympEquivOn {k : ℕ | 1 ≤ k} a b :=
  rfl

@[simp, grind =]
theorem asympEquivSeq_iff {a b : ℕ → ℝ} :
    AsympEquivSeq a b ↔ ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → M⁻¹ * b k ≤ a k ∧ a k ≤ M * b k := by
  simp [asympEquivSeq_def]

/-- Reflexivity of `AsympEquivOn`. -/
@[refl]
theorem AsympEquivOn.refl {α : Type*} (I : Set α) (f : α → ℝ) : AsympEquivOn I f f :=
  ⟨1, le_rfl, fun _ _ ↦ ⟨by simp, by simp⟩⟩

/-- Reflexivity of `AsympEquivOn` with implicit parameters. -/
theorem AsympEquivOn.rfl {α : Type*} {I : Set α} {f : α → ℝ} : AsympEquivOn I f f :=
  AsympEquivOn.refl I f

/-- Symmetry of `AsympEquivOn`. -/
@[symm]
theorem AsympEquivOn.symm {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) : AsympEquivOn I g f := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hMpos.le)
    simpa [inv_mul_cancel_left₀ hMpos.ne'] using hmul
  · have hmul := mul_le_mul_of_nonneg_left hlo hMpos.le
    simpa [mul_inv_cancel_left₀ hMpos.ne'] using hmul

/-- Transitivity of `AsympEquivOn`. -/
@[trans]
theorem AsympEquivOn.trans {α : Type*} {I : Set α} {f g h : α → ℝ}
    (hfg : AsympEquivOn I f g) (hgh : AsympEquivOn I g h) : AsympEquivOn I f h := by
  rcases hfg with ⟨M₁, hM₁, hbound₁⟩
  rcases hgh with ⟨M₂, hM₂, hbound₂⟩
  have hM₁pos : 0 < M₁ := zero_lt_one.trans_le hM₁
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun x hx ↦ ?_⟩
  rcases hbound₁ x hx with ⟨hlo₁, hhi₁⟩
  rcases hbound₂ x hx with ⟨hlo₂, hhi₂⟩
  constructor
  · calc (M₁ * M₂)⁻¹ * h x = M₁⁻¹ * (M₂⁻¹ * h x) := by rw [mul_inv, mul_assoc]
      _ ≤ M₁⁻¹ * g x := mul_le_mul_of_nonneg_left hlo₂ (inv_nonneg.mpr hM₁pos.le)
      _ ≤ f x := hlo₁
  · calc f x ≤ M₁ * g x := hhi₁
      _ ≤ M₁ * (M₂ * h x) := mul_le_mul_of_nonneg_left hhi₂ hM₁pos.le
      _ = (M₁ * M₂) * h x := by ring

/-- `Trans` instance for `AsympEquivOn` enabling `calc` chains. -/
instance instTransAsympEquivOn {α : Type*} {I : Set α} :
    Trans (AsympEquivOn I) (AsympEquivOn I) (AsympEquivOn I) :=
  ⟨AsympEquivOn.trans⟩

/-- Reflexivity of `AsympEquivSeq`. -/
@[refl]
theorem AsympEquivSeq.refl (a : ℕ → ℝ) : AsympEquivSeq a a :=
  AsympEquivOn.refl _ a

/-- Reflexivity of `AsympEquivSeq` with implicit argument. -/
theorem AsympEquivSeq.rfl {a : ℕ → ℝ} : AsympEquivSeq a a :=
  AsympEquivSeq.refl a

/-- Symmetry of `AsympEquivSeq`. -/
@[symm]
theorem AsympEquivSeq.symm {a b : ℕ → ℝ} (h : AsympEquivSeq a b) : AsympEquivSeq b a :=
  AsympEquivOn.symm h

/-- Transitivity of `AsympEquivSeq`. -/
@[trans]
theorem AsympEquivSeq.trans {a b c : ℕ → ℝ}
    (hab : AsympEquivSeq a b) (hbc : AsympEquivSeq b c) : AsympEquivSeq a c :=
  AsympEquivOn.trans hab hbc

/-- `Trans` instance for `AsympEquivSeq` enabling `calc` chains. -/
instance instTransAsympEquivSeq : Trans AsympEquivSeq AsympEquivSeq AsympEquivSeq :=
  ⟨AsympEquivSeq.trans⟩

/-- Mutual boundedness preserves nonnegativity pointwise on the domain. -/
theorem AsympEquivOn.nonneg_left_iff_nonneg_right {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) {x : α} (hx : x ∈ I) : 0 ≤ f x ↔ 0 ≤ g x := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  rcases hbound x hx with ⟨hlo, hhi⟩
  exact ⟨fun hf ↦ nonneg_of_mul_nonneg_right (hf.trans hhi) hMpos,
    fun hg ↦ (mul_nonneg (inv_nonneg.mpr hMpos.le) hg).trans hlo⟩

/-- Mutual boundedness preserves strict positivity pointwise on the domain. -/
theorem AsympEquivOn.pos_left_iff_pos_right {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) {x : α} (hx : x ∈ I) : 0 < f x ↔ 0 < g x := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  rcases hbound x hx with ⟨hlo, hhi⟩
  exact ⟨fun hf ↦ pos_of_mul_pos_right (hf.trans_le hhi) hMpos.le,
    fun hg ↦ (mul_pos (inv_pos.mpr hMpos) hg).trans_le hlo⟩

/-- Extract nonnegativity of the left function from nonnegativity of the right function. -/
theorem AsympEquivOn.nonneg_of_nonneg_right {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (hg : ∀ x ∈ I, 0 ≤ g x) : ∀ x ∈ I, 0 ≤ f x :=
  fun x hx ↦ (h.nonneg_left_iff_nonneg_right hx).mpr (hg x hx)

/-- Extract nonnegativity of the right function from nonnegativity of the left function. -/
theorem AsympEquivOn.nonneg_of_nonneg_left {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (hf : ∀ x ∈ I, 0 ≤ f x) : ∀ x ∈ I, 0 ≤ g x :=
  fun x hx ↦ (h.nonneg_left_iff_nonneg_right hx).mp (hf x hx)

/-- Congruence on the left of `AsympEquivOn` for functions equal on `I`. -/
theorem AsympEquivOn.congr_left {α : Type*} {I : Set α} {f₁ f₂ g : α → ℝ}
    (h : AsympEquivOn I f₁ g) (heq : ∀ x ∈ I, f₁ x = f₂ x) : AsympEquivOn I f₂ g := by
  rcases h with ⟨M, hM, hbound⟩
  exact ⟨M, hM, fun x hx ↦ by rw [← heq x hx]; exact hbound x hx⟩

/-- Congruence on the right of `AsympEquivOn` for functions equal on `I`. -/
theorem AsympEquivOn.congr_right {α : Type*} {I : Set α} {f g₁ g₂ : α → ℝ}
    (h : AsympEquivOn I f g₁) (heq : ∀ x ∈ I, g₁ x = g₂ x) : AsympEquivOn I f g₂ :=
  (h.symm.congr_left heq).symm

/-- Two-sided congruence of `AsympEquivOn` for functions equal on `I`. -/
theorem AsympEquivOn.congr {α : Type*} {I : Set α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h : AsympEquivOn I f₁ g₁) (hf : ∀ x ∈ I, f₁ x = f₂ x) (hg : ∀ x ∈ I, g₁ x = g₂ x) :
    AsympEquivOn I f₂ g₂ :=
  (h.congr_left hf).congr_right hg

/-- Construct `AsympEquivOn I f g` from arbitrary positive lower and real upper constant bounds
`c₁ * g x ≤ f x ≤ c₂ * g x` for nonnegative `g` on `I`. -/
theorem AsympEquivOn.of_bounds {α : Type*} {I : Set α} {f g : α → ℝ} {c₁ : ℝ} (c₂ : ℝ)
    (hc₁ : 0 < c₁) (hg : ∀ x ∈ I, 0 ≤ g x)
    (hbound : ∀ x ∈ I, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x) : AsympEquivOn I f g := by
  let M : ℝ := max 1 (max c₁⁻¹ c₂)
  have hM : 1 ≤ M := le_max_left _ _
  have hc₁_inv_le : c₁⁻¹ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_inv_le : M⁻¹ ≤ c₁ := by
    rw [← inv_inv c₁]
    exact inv_anti₀ (inv_pos.mpr hc₁) hc₁_inv_le
  have hc₂_le : c₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  have hgx := hg x hx
  exact ⟨(mul_le_mul_of_nonneg_right hM_inv_le hgx).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hc₂_le hgx)⟩

/-- Sandwich lemma: if `l ≤ f ≤ u` on `I` and both `l` and `u` are asymptotically equivalent to a
nonnegative function `g` on `I`, then `f` is asymptotically equivalent to `g` on `I`. -/
theorem AsympEquivOn.of_le_of_le {α : Type*} {I : Set α} {l f u g : α → ℝ}
    (hl : AsympEquivOn I l g) (hu : AsympEquivOn I u g) (hg : ∀ x ∈ I, 0 ≤ g x)
    (hle : ∀ x ∈ I, l x ≤ f x ∧ f x ≤ u x) : AsympEquivOn I f g := by
  rcases hl with ⟨M₁, hM₁, hbound₁⟩
  rcases hu with ⟨M₂, hM₂, hbound₂⟩
  let M : ℝ := max M₁ M₂
  have hM_inv_le : M⁻¹ ≤ M₁⁻¹ := inv_anti₀ (zero_lt_one.trans_le hM₁) (le_max_left _ _)
  refine ⟨M, hM₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hgx := hg x hx
  rcases hle x hx with ⟨hlf, hfu⟩
  exact ⟨((mul_le_mul_of_nonneg_right hM_inv_le hgx).trans (hbound₁ x hx).1).trans hlf,
    hfu.trans ((hbound₂ x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hgx))⟩

/-- Restriction of `AsympEquivOn` to a subset `I' ⊆ I`. -/
theorem AsympEquivOn.mono {α : Type*} {I I' : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (hsub : I' ⊆ I) : AsympEquivOn I' f g := by
  rcases h with ⟨M, hM, hbound⟩
  exact ⟨M, hM, fun x hx ↦ hbound x (hsub hx)⟩

/-- Precomposition of `AsympEquivOn` by a map `φ : β → α` sending `J` into `I`. -/
theorem AsympEquivOn.comp {α β : Type*} {I : Set α} {J : Set β} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (φ : β → α) (hφ : ∀ x ∈ J, φ x ∈ I) :
    AsympEquivOn J (f ∘ φ) (g ∘ φ) := by
  rcases h with ⟨M, hM, hbound⟩
  exact ⟨M, hM, fun x hx ↦ hbound (φ x) (hφ x hx)⟩

/-- Addition of nonnegative mutually bounded functions preserves `AsympEquivOn`. -/
theorem AsympEquivOn.add {α : Type*} {I : Set α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : AsympEquivOn I f₁ g₁) (h₂ : AsympEquivOn I f₂ g₂)
    (hg₁ : ∀ x ∈ I, 0 ≤ g₁ x) (hg₂ : ∀ x ∈ I, 0 ≤ g₂ x) :
    AsympEquivOn I (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rcases h₁ with ⟨M₁, hM₁, hbound₁⟩
  rcases h₂ with ⟨M₂, hM₂, hbound₂⟩
  let M : ℝ := max M₁ M₂
  have hinv₁ : M⁻¹ ≤ M₁⁻¹ := inv_anti₀ (zero_lt_one.trans_le hM₁) (le_max_left _ _)
  have hinv₂ : M⁻¹ ≤ M₂⁻¹ := inv_anti₀ (zero_lt_one.trans_le hM₂) (le_max_right _ _)
  refine ⟨M, hM₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx₁ := hg₁ x hx
  have hx₂ := hg₂ x hx
  rcases hbound₁ x hx with ⟨hlo₁, hhi₁⟩
  rcases hbound₂ x hx with ⟨hlo₂, hhi₂⟩
  constructor
  · calc M⁻¹ * (g₁ x + g₂ x) = M⁻¹ * g₁ x + M⁻¹ * g₂ x := by ring
      _ ≤ M₁⁻¹ * g₁ x + M₂⁻¹ * g₂ x :=
        add_le_add (mul_le_mul_of_nonneg_right hinv₁ hx₁) (mul_le_mul_of_nonneg_right hinv₂ hx₂)
      _ ≤ f₁ x + f₂ x := add_le_add hlo₁ hlo₂
  · calc f₁ x + f₂ x ≤ M₁ * g₁ x + M₂ * g₂ x := add_le_add hhi₁ hhi₂
      _ ≤ M * g₁ x + M * g₂ x :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx₁)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx₂)
      _ = M * (g₁ x + g₂ x) := by ring

/-- Multiplication of nonnegative mutually bounded functions preserves `AsympEquivOn`. -/
theorem AsympEquivOn.mul {α : Type*} {I : Set α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : AsympEquivOn I f₁ g₁) (h₂ : AsympEquivOn I f₂ g₂)
    (hg₁ : ∀ x ∈ I, 0 ≤ g₁ x) (hg₂ : ∀ x ∈ I, 0 ≤ g₂ x) :
    AsympEquivOn I (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  have hf₁ := h₁.nonneg_of_nonneg_right hg₁
  have hf₂ := h₂.nonneg_of_nonneg_right hg₂
  rcases h₁ with ⟨M₁, hM₁, hbound₁⟩
  rcases h₂ with ⟨M₂, hM₂, hbound₂⟩
  have hM₁pos : 0 < M₁ := zero_lt_one.trans_le hM₁
  have hM₂pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun x hx ↦ ?_⟩
  rcases hbound₁ x hx with ⟨hlo₁, hhi₁⟩
  rcases hbound₂ x hx with ⟨hlo₂, hhi₂⟩
  constructor
  · calc (M₁ * M₂)⁻¹ * (g₁ x * g₂ x) = (M₁⁻¹ * g₁ x) * (M₂⁻¹ * g₂ x) := by rw [mul_inv]; ring
      _ ≤ f₁ x * f₂ x :=
        mul_le_mul hlo₁ hlo₂ (mul_nonneg (inv_nonneg.mpr hM₂pos.le) (hg₂ x hx)) (hf₁ x hx)
  · calc f₁ x * f₂ x ≤ (M₁ * g₁ x) * (M₂ * g₂ x) :=
        mul_le_mul hhi₁ hhi₂ (hf₂ x hx) (mul_nonneg hM₁pos.le (hg₁ x hx))
      _ = (M₁ * M₂) * (g₁ x * g₂ x) := by ring

/-- Left scaling by a nonnegative constant preserves `AsympEquivOn`. -/
theorem AsympEquivOn.const_mul {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) {c : ℝ} (hc : 0 ≤ c) :
    AsympEquivOn I (fun x ↦ c * f x) (fun x ↦ c * g x) := by
  rcases h with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  exact ⟨by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hlo hc,
    by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hhi hc⟩

/-- Right scaling by a nonnegative constant preserves `AsympEquivOn`. -/
theorem AsympEquivOn.mul_const {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) {c : ℝ} (hc : 0 ≤ c) :
    AsympEquivOn I (fun x ↦ f x * c) (fun x ↦ g x * c) := by
  simpa [mul_comm] using h.const_mul hc

/-- Scaling a nonnegative function by a positive constant yields an `AsympEquivOn`-equivalent
function. -/
theorem asympEquivOn_const_mul_self {α : Type*} {I : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ I, 0 ≤ f x) :
    AsympEquivOn I (fun x ↦ c * f x) f :=
  AsympEquivOn.of_bounds c hc hf fun _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- Scaling a nonnegative function on the right by a positive constant yields an
`AsympEquivOn`-equivalent function. -/
theorem asympEquivOn_mul_const_self {α : Type*} {I : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ I, 0 ≤ f x) :
    AsympEquivOn I (fun x ↦ f x * c) f :=
  (asympEquivOn_const_mul_self hc hf).congr_left fun _ _ ↦ mul_comm _ _

/-- Raising nonnegative mutually bounded functions to any real power `p` preserves
`AsympEquivOn`. -/
theorem AsympEquivOn.rpow {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (hg : ∀ x ∈ I, 0 ≤ g x) (p : ℝ) :
    AsympEquivOn I (fun x ↦ f x ^ p) (fun x ↦ g x ^ p) := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M ^ |p|, Real.one_le_rpow hM (abs_nonneg p), fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  have hgx := hg x hx
  rcases eq_or_lt_of_le hgx with h0 | hpos
  · have hf0 : f x = 0 := by
      rw [← h0, mul_zero] at hlo hhi
      exact le_antisymm hhi hlo
    dsimp only
    rw [← h0, hf0]
    by_cases hp : p = 0
    · simp [hp]
    · simp [Real.zero_rpow hp]
  · have hM_inv_gx_pos : 0 < M⁻¹ * g x := mul_pos (inv_pos.mpr hMpos) hpos
    rcases le_or_gt 0 p with hp | hp
    · rw [abs_of_nonneg hp]
      have hlo_p := Real.rpow_le_rpow hM_inv_gx_pos.le hlo hp
      have hhi_p := Real.rpow_le_rpow (hM_inv_gx_pos.le.trans hlo) hhi hp
      rw [Real.mul_rpow (inv_nonneg.mpr hMpos.le) hgx, Real.inv_rpow hMpos.le] at hlo_p
      rw [Real.mul_rpow hMpos.le hgx] at hhi_p
      exact ⟨hlo_p, hhi_p⟩
    · rw [abs_of_neg hp]
      have hlo_p := Real.rpow_le_rpow_of_nonpos (hM_inv_gx_pos.trans_le hlo) hhi hp.le
      have hhi_p := Real.rpow_le_rpow_of_nonpos hM_inv_gx_pos hlo hp.le
      have hMpow : M ^ p = (M ^ (-p))⁻¹ := by rw [← neg_neg p, Real.rpow_neg hMpos.le, neg_neg]
      rw [Real.mul_rpow hMpos.le hgx, hMpow] at hlo_p
      rw [Real.mul_rpow (inv_nonneg.mpr hMpos.le) hgx, Real.inv_rpow hMpos.le, hMpow, inv_inv]
        at hhi_p
      exact ⟨hlo_p, hhi_p⟩

/-- Reciprocation preserves `AsympEquivOn` for nonnegative functions. -/
theorem AsympEquivOn.inv {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) (hg : ∀ x ∈ I, 0 ≤ g x) :
    AsympEquivOn I (fun x ↦ (f x)⁻¹) (fun x ↦ (g x)⁻¹) := by
  simpa [Real.rpow_neg_one] using h.rpow hg (-1)

/-- Division preserves `AsympEquivOn` for nonnegative functions. -/
theorem AsympEquivOn.div {α : Type*} {I : Set α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : AsympEquivOn I f₁ g₁) (h₂ : AsympEquivOn I f₂ g₂)
    (hg₁ : ∀ x ∈ I, 0 ≤ g₁ x) (hg₂ : ∀ x ∈ I, 0 ≤ g₂ x) :
    AsympEquivOn I (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) := by
  simpa [div_eq_mul_inv] using
    h₁.mul (h₂.inv hg₂) hg₁ (fun x hx ↦ inv_nonneg.mpr (hg₂ x hx))

/-- Mutual boundedness along a filter preserves convergence to `+∞`. -/
theorem AsympEquivOn.tendsto_atTop_iff {α : Type*} {I : Set α} {f g : α → ℝ}
    {l : Filter α} (h : AsympEquivOn I f g) (hI : ∀ᶠ x in l, x ∈ I) :
    Tendsto f l atTop ↔ Tendsto g l atTop := by
  suffices aux : ∀ {u v : α → ℝ}, AsympEquivOn I u v → Tendsto v l atTop → Tendsto u l atTop from
    ⟨fun hf ↦ aux h.symm hf, fun hg ↦ aux h hg⟩
  intro u v huv hv
  rcases huv with ⟨M, hM, hbound⟩
  have hscaled := hv.const_mul_atTop (inv_pos.mpr (zero_lt_one.trans_le hM))
  exact tendsto_atTop_mono' l (hI.mono fun x hx ↦ (hbound x hx).1) hscaled

/-- Mutual boundedness along a filter preserves convergence to `0`. -/
theorem AsympEquivOn.tendsto_zero_iff {α : Type*} {I : Set α} {f g : α → ℝ}
    {l : Filter α} (h : AsympEquivOn I f g) (hI : ∀ᶠ x in l, x ∈ I) :
    Tendsto f l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  suffices aux : ∀ {u v : α → ℝ}, AsympEquivOn I u v →
      Tendsto v l (𝓝 0) → Tendsto u l (𝓝 0) from
    ⟨fun hf ↦ aux h.symm hf, fun hg ↦ aux h hg⟩
  intro u v huv hv
  rcases huv with ⟨M, _, hbound⟩
  have hlo : Tendsto (fun x ↦ M⁻¹ * v x) l (𝓝 0) := by simpa [mul_zero] using hv.const_mul M⁻¹
  have hhi : Tendsto (fun x ↦ M * v x) l (𝓝 0) := by simpa [mul_zero] using hv.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hI.mono fun x hx ↦ (hbound x hx).1) (hI.mono fun x hx ↦ (hbound x hx).2)

/-! ### `ENNReal` mutual-boundedness equivalence -/

/-- Two `ℝ≥0∞`-valued functions `f` and `g` are mutually bounded on a domain `I : Set α` if there
exists `M ≥ 1` in `ℝ` such that `ENNReal.ofReal M⁻¹ * g x ≤ f x ≤ ENNReal.ofReal M * g x` for
all `x ∈ I`. -/
def AsympEquivOnENN {α : Type*} (I : Set α) (f g : α → ℝ≥0∞) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I, ENNReal.ofReal M⁻¹ * g x ≤ f x ∧ f x ≤ ENNReal.ofReal M * g x

/-- Definitional equality for `AsympEquivOnENN`. -/
theorem asympEquivOnENN_def {α : Type*} (I : Set α) (f g : α → ℝ≥0∞) :
    AsympEquivOnENN I f g =
      (∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I,
        ENNReal.ofReal M⁻¹ * g x ≤ f x ∧ f x ≤ ENNReal.ofReal M * g x) :=
  rfl

@[simp, grind =]
theorem asympEquivOnENN_iff {α : Type*} {I : Set α} {f g : α → ℝ≥0∞} :
    AsympEquivOnENN I f g ↔
      ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ I,
        ENNReal.ofReal M⁻¹ * g x ≤ f x ∧ f x ≤ ENNReal.ofReal M * g x :=
  Iff.rfl

/-- Reflexivity of `AsympEquivOnENN`. -/
@[refl]
theorem AsympEquivOnENN.refl {α : Type*} (I : Set α) (f : α → ℝ≥0∞) : AsympEquivOnENN I f f :=
  ⟨1, le_rfl, fun _ _ ↦ ⟨by simp, by simp⟩⟩

/-- Symmetry of `AsympEquivOnENN`. -/
@[symm]
theorem AsympEquivOnENN.symm {α : Type*} {I : Set α} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) : AsympEquivOnENN I g f := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hne_zero : ENNReal.ofReal M ≠ 0 := by simp [hMpos]
  have hne_top : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  have hofReal_inv : ENNReal.ofReal M⁻¹ = (ENNReal.ofReal M)⁻¹ := ENNReal.ofReal_inv_of_pos hMpos
  constructor
  · rw [hofReal_inv]
    calc (ENNReal.ofReal M)⁻¹ * f x
        ≤ (ENNReal.ofReal M)⁻¹ * (ENNReal.ofReal M * g x) := by gcongr
      _ = g x := ENNReal.inv_mul_cancel_left hne_zero hne_top
  · calc g x = ENNReal.ofReal M * ((ENNReal.ofReal M)⁻¹ * g x) :=
          (ENNReal.mul_inv_cancel_left hne_zero hne_top).symm
      _ ≤ ENNReal.ofReal M * f x := by rw [← hofReal_inv]; exact mul_le_mul_right hlo _

/-- Transitivity of `AsympEquivOnENN`. -/
@[trans]
theorem AsympEquivOnENN.trans {α : Type*} {I : Set α} {f g h : α → ℝ≥0∞}
    (hfg : AsympEquivOnENN I f g) (hgh : AsympEquivOnENN I g h) : AsympEquivOnENN I f h := by
  rcases hfg with ⟨M₁, hM₁, hbound₁⟩
  rcases hgh with ⟨M₂, hM₂, hbound₂⟩
  have hM₁pos : 0 < M₁ := zero_lt_one.trans_le hM₁
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun x hx ↦ ?_⟩
  rcases hbound₁ x hx with ⟨hlo₁, hhi₁⟩
  rcases hbound₂ x hx with ⟨hlo₂, hhi₂⟩
  have hmul_ofReal : ENNReal.ofReal (M₁ * M₂) = ENNReal.ofReal M₁ * ENNReal.ofReal M₂ :=
    ENNReal.ofReal_mul hM₁pos.le
  have hinv_ofReal : ENNReal.ofReal (M₁ * M₂)⁻¹ = ENNReal.ofReal M₁⁻¹ * ENNReal.ofReal M₂⁻¹ := by
    rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hM₁pos.le)]
  constructor
  · rw [hinv_ofReal, mul_assoc]
    exact (mul_le_mul_right hlo₂ _).trans hlo₁
  · rw [hmul_ofReal, mul_assoc]
    exact hhi₁.trans (mul_le_mul_right hhi₂ _)

/-- `Trans` instance for `AsympEquivOnENN` enabling `calc` chains. -/
instance instTransAsympEquivOnENN {α : Type*} {I : Set α} :
    Trans (AsympEquivOnENN I) (AsympEquivOnENN I) (AsympEquivOnENN I) :=
  ⟨AsympEquivOnENN.trans⟩

/-- Restriction of `AsympEquivOnENN` to a subset `I' ⊆ I`. -/
theorem AsympEquivOnENN.mono {α : Type*} {I I' : Set α} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) (hsub : I' ⊆ I) : AsympEquivOnENN I' f g := by
  rcases h with ⟨M, hM, hbound⟩
  exact ⟨M, hM, fun x hx ↦ hbound x (hsub hx)⟩

/-- Precomposition of `AsympEquivOnENN` by a map `φ : β → α` sending `J` into `I`. -/
theorem AsympEquivOnENN.comp {α β : Type*} {I : Set α} {J : Set β} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) (φ : β → α) (hφ : ∀ x ∈ J, φ x ∈ I) :
    AsympEquivOnENN J (f ∘ φ) (g ∘ φ) := by
  rcases h with ⟨M, hM, hbound⟩
  exact ⟨M, hM, fun x hx ↦ hbound (φ x) (hφ x hx)⟩

/-- Addition preserves `AsympEquivOnENN`. -/
theorem AsympEquivOnENN.add {α : Type*} {I : Set α} {f₁ f₂ g₁ g₂ : α → ℝ≥0∞}
    (h₁ : AsympEquivOnENN I f₁ g₁) (h₂ : AsympEquivOnENN I f₂ g₂) :
    AsympEquivOnENN I (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rcases h₁ with ⟨M₁, hM₁, hbound₁⟩
  rcases h₂ with ⟨M₂, hM₂, hbound₂⟩
  let M : ℝ := max M₁ M₂
  have hinv₁ : ENNReal.ofReal M⁻¹ ≤ ENNReal.ofReal M₁⁻¹ :=
    ENNReal.ofReal_le_ofReal (inv_anti₀ (zero_lt_one.trans_le hM₁) (le_max_left _ _))
  have hinv₂ : ENNReal.ofReal M⁻¹ ≤ ENNReal.ofReal M₂⁻¹ :=
    ENNReal.ofReal_le_ofReal (inv_anti₀ (zero_lt_one.trans_le hM₂) (le_max_right _ _))
  have hle₁ : ENNReal.ofReal M₁ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hle₂ : ENNReal.ofReal M₂ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨M, hM₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases hbound₁ x hx with ⟨hlo₁, hhi₁⟩
  rcases hbound₂ x hx with ⟨hlo₂, hhi₂⟩
  constructor
  · rw [mul_add]
    exact add_le_add ((mul_le_mul_left hinv₁ _).trans hlo₁) ((mul_le_mul_left hinv₂ _).trans hlo₂)
  · rw [mul_add]
    exact (add_le_add hhi₁ hhi₂).trans
      (add_le_add (mul_le_mul_left hle₁ _) (mul_le_mul_left hle₂ _))

/-- Scaling by a constant preserves `AsympEquivOnENN`. -/
theorem AsympEquivOnENN.const_mul {α : Type*} {I : Set α} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) (c : ℝ≥0∞) :
    AsympEquivOnENN I (fun x ↦ c * f x) (fun x ↦ c * g x) := by
  rcases h with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  exact ⟨by simpa [mul_left_comm] using mul_le_mul_right hlo c,
    by simpa [mul_left_comm] using mul_le_mul_right hhi c⟩

/-- Mutual boundedness in `ℝ≥0∞` preserves finiteness (`≠ ⊤`). -/
theorem AsympEquivOnENN.ne_top_left_iff_ne_top_right {α : Type*} {I : Set α} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) {x : α} (hx : x ∈ I) : f x ≠ ⊤ ↔ g x ≠ ⊤ := by
  suffices aux : ∀ {u v : α → ℝ≥0∞}, AsympEquivOnENN I u v → u x ≠ ⊤ → v x ≠ ⊤ from
    ⟨aux h, aux h.symm⟩
  intro u v huv hu htop
  rcases huv with ⟨M, hM, hbound⟩
  have hinv_ne : ENNReal.ofReal M⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (zero_lt_one.trans_le hM))
  have hle := (hbound x hx).1
  rw [htop, ENNReal.mul_top hinv_ne, top_le_iff] at hle
  exact hu hle

/-- Transfer real mutual boundedness of nonnegative functions to `AsympEquivOnENN` via
`ENNReal.ofReal`. -/
theorem AsympEquivOn.toENNReal {α : Type*} {I : Set α} {f g : α → ℝ}
    (h : AsympEquivOn I f g) :
    AsympEquivOnENN I (fun x ↦ ENNReal.ofReal (f x)) (fun x ↦ ENNReal.ofReal (g x)) := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hlo, hhi⟩
  constructor
  · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le)]
    exact ENNReal.ofReal_le_ofReal hlo
  · rw [← ENNReal.ofReal_mul hMpos.le]
    exact ENNReal.ofReal_le_ofReal hhi

/-- Transfer finite `AsympEquivOnENN` equivalence to real `AsympEquivOn` via `ENNReal.toReal`. -/
theorem AsympEquivOnENN.toReal {α : Type*} {I : Set α} {f g : α → ℝ≥0∞}
    (h : AsympEquivOnENN I f g) (hg : ∀ x ∈ I, g x ≠ ⊤) :
    AsympEquivOn I (fun x ↦ (f x).toReal) (fun x ↦ (g x).toReal) := by
  rcases h with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hgx_ne : g x ≠ ⊤ := hg x hx
  have hfx_ne : f x ≠ ⊤ :=
    (AsympEquivOnENN.ne_top_left_iff_ne_top_right ⟨M, hM, hbound⟩ hx).mpr hgx_ne
  rcases hbound x hx with ⟨hlo, hhi⟩
  have hlo' := ENNReal.toReal_mono hfx_ne hlo
  have hhi' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgx_ne) hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hMpos.le)] at hlo'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMpos.le] at hhi'
  exact ⟨hlo', hhi'⟩

/-- Equivalence between `AsympEquivOnENN` and `AsympEquivOn` via `ENNReal.toReal` when both
functions are finite on `I`. -/
theorem asympEquivOnENN_iff_toReal {α : Type*} {I : Set α} {f g : α → ℝ≥0∞}
    (hf : ∀ x ∈ I, f x ≠ ⊤) (hg : ∀ x ∈ I, g x ≠ ⊤) :
    AsympEquivOnENN I f g ↔ AsympEquivOn I (fun x ↦ (f x).toReal) (fun x ↦ (g x).toReal) := by
  refine ⟨fun h ↦ h.toReal hg, fun h ↦ ?_⟩
  rcases h.toENNReal with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  simpa [ENNReal.ofReal_toReal (hf x hx), ENNReal.ofReal_toReal (hg x hx)] using hbound x hx

end AsympEquiv

/-! ### Summation composition -/

section SumComp

/-- General finite-sum composition: if `f` and `g` are mutually bounded on `I`, and `φ x k ∈ I`
for every `x ∈ J` and `k ∈ s x`, then the sums `∑ k ∈ s x, f (φ x k)` and
`∑ k ∈ s x, g (φ x k)` are mutually bounded on `J`. -/
theorem asympEquivOn_finset_sum_comp {α β γ : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (φ : β → γ → α) (s : β → Finset γ)
    (hφ : ∀ x ∈ J, ∀ k ∈ s x, φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ s x, f (φ x k)) (fun x ↦ ∑ k ∈ s x, g (φ x k)) := by
  rcases hfg with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  exact ⟨by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hbound _ (hφ x hx k hk)).1,
    by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hbound _ (hφ x hx k hk)).2⟩

/-- Sum composition over `Finset.Icc 1 (m x)`: if `f` and `g` are mutually bounded on `I` and
`φ x k ∈ I` for `x ∈ J` and `1 ≤ k ≤ m x`, then `∑ k ∈ Finset.Icc 1 (m x), f (φ x k)` is
mutually bounded with `∑ k ∈ Finset.Icc 1 (m x), g (φ x k)` on `J`. -/
theorem asympEquivOn_sum_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (φ : β → ℕ → α) (m : β → ℕ)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.Icc 1 (m x), φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), g (φ x k)) :=
  asympEquivOn_finset_sum_comp hfg φ (fun x ↦ Finset.Icc 1 (m x)) hφ

/-- Zero-indexed sum composition over `Finset.range (m x + 1)` (`k = 0..m x`). -/
theorem asympEquivOn_sum_range_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (φ : β → ℕ → α) (m : β → ℕ)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.range (m x + 1), φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ Finset.range (m x + 1), f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.range (m x + 1), g (φ x k)) :=
  asympEquivOn_finset_sum_comp hfg φ (fun x ↦ Finset.range (m x + 1)) hφ

/-- Nonnegative-weighted finite-sum composition over `s x`. -/
theorem asympEquivOn_finset_sum_mul_comp {α β γ : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (w : β → γ → ℝ) (φ : β → γ → α)
    (s : β → Finset γ) (hw : ∀ x ∈ J, ∀ k ∈ s x, 0 ≤ w x k)
    (hφ : ∀ x ∈ J, ∀ k ∈ s x, φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ s x, w x k * f (φ x k))
      (fun x ↦ ∑ k ∈ s x, w x k * g (φ x k)) := by
  rcases hfg with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hlo := mul_le_mul_of_nonneg_left (hbound _ (hφ x hx k hk)).1 (hw x hx k hk)
    simpa [mul_left_comm] using hlo
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hhi := mul_le_mul_of_nonneg_left (hbound _ (hφ x hx k hk)).2 (hw x hx k hk)
    simpa [mul_left_comm] using hhi

/-- Nonnegative-weighted sum composition over `Finset.Icc 1 (m x)`. -/
theorem asympEquivOn_sum_mul_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (w : β → ℕ → ℝ) (φ : β → ℕ → α) (m : β → ℕ)
    (hw : ∀ x ∈ J, ∀ k ∈ Finset.Icc 1 (m x), 0 ≤ w x k)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.Icc 1 (m x), φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), w x k * f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), w x k * g (φ x k)) :=
  asympEquivOn_finset_sum_mul_comp hfg w φ (fun x ↦ Finset.Icc 1 (m x)) hw hφ

/-- Nonnegative-weighted zero-indexed sum composition over `Finset.range (m x + 1)`. -/
theorem asympEquivOn_sum_range_mul_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ} (hfg : AsympEquivOn I f g) (w : β → ℕ → ℝ) (φ : β → ℕ → α) (m : β → ℕ)
    (hw : ∀ x ∈ J, ∀ k ∈ Finset.range (m x + 1), 0 ≤ w x k)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.range (m x + 1), φ x k ∈ I) :
    AsympEquivOn J (fun x ↦ ∑ k ∈ Finset.range (m x + 1), w x k * f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.range (m x + 1), w x k * g (φ x k)) :=
  asympEquivOn_finset_sum_mul_comp hfg w φ (fun x ↦ Finset.range (m x + 1)) hw hφ

/-- Sequence partial-sum preservation under `AsympEquivSeq`. -/
theorem asympEquivSeq_sum_comp {a b : ℕ → ℝ} (hab : AsympEquivSeq a b) :
    AsympEquivSeq (fun m ↦ ∑ k ∈ Finset.Icc 1 m, a k) (fun m ↦ ∑ k ∈ Finset.Icc 1 m, b k) :=
  asympEquivOn_sum_comp hab (fun _ k ↦ k) id fun _ _ _ hk ↦ (Finset.mem_Icc.mp hk).1

/-- `ENNReal` finite-sum composition. -/
theorem asympEquivOnENN_finset_sum_comp {α β γ : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ≥0∞} (hfg : AsympEquivOnENN I f g) (φ : β → γ → α) (s : β → Finset γ)
    (hφ : ∀ x ∈ J, ∀ k ∈ s x, φ x k ∈ I) :
    AsympEquivOnENN J (fun x ↦ ∑ k ∈ s x, f (φ x k)) (fun x ↦ ∑ k ∈ s x, g (φ x k)) := by
  rcases hfg with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  exact ⟨by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hbound _ (hφ x hx k hk)).1,
    by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hbound _ (hφ x hx k hk)).2⟩

/-- `ENNReal` sum composition over `Finset.Icc 1 (m x)`. -/
theorem asympEquivOnENN_sum_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ≥0∞} (hfg : AsympEquivOnENN I f g) (φ : β → ℕ → α) (m : β → ℕ)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.Icc 1 (m x), φ x k ∈ I) :
    AsympEquivOnENN J (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.Icc 1 (m x), g (φ x k)) :=
  asympEquivOnENN_finset_sum_comp hfg φ (fun x ↦ Finset.Icc 1 (m x)) hφ

/-- Zero-indexed `ENNReal` sum composition over `Finset.range (m x + 1)`. -/
theorem asympEquivOnENN_sum_range_comp {α β : Type*} {I : Set α} {J : Set β}
    {f g : α → ℝ≥0∞} (hfg : AsympEquivOnENN I f g) (φ : β → ℕ → α) (m : β → ℕ)
    (hφ : ∀ x ∈ J, ∀ k ∈ Finset.range (m x + 1), φ x k ∈ I) :
    AsympEquivOnENN J (fun x ↦ ∑ k ∈ Finset.range (m x + 1), f (φ x k))
      (fun x ↦ ∑ k ∈ Finset.range (m x + 1), g (φ x k)) :=
  asympEquivOnENN_finset_sum_comp hfg φ (fun x ↦ Finset.range (m x + 1)) hφ

end SumComp

/-! ### Gap bounds and cutoff indices -/

section Cutoffs

private lemma exists_rpow_mvt {a b q : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, (b ^ q - a ^ q) / (b - a) = q * c ^ (q - 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t q (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x : ℝ ↦ x ^ q) (q * t ^ (q - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q) (fun t ↦ q * t ^ (q - 1))
    hab hcont hderiv with ⟨c, hc, hslope⟩
  exact ⟨c, hc, hslope.symm⟩

private lemma rpow_neg_sub_succ_strict {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    α * ((k + 1 : ℝ) ^ (-(α + 1))) < (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) ∧
    (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) < α * ((k : ℝ) ^ (-(α + 1))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases exists_rpow_mvt (q := -α) hk_pos (lt_add_one (k : ℝ)) with ⟨c, hc, hslope⟩
  have hdiff : (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) = α * c ^ (-(α + 1)) := by
    rw [add_sub_cancel_left, div_one] at hslope
    have hneg := congrArg Neg.neg hslope
    simpa [sub_eq_add_neg, neg_add_rev, add_comm, add_left_comm] using hneg
  have hexp : -(α + 1) < 0 := neg_lt_zero.mpr (by linarith)
  rw [hdiff]
  exact ⟨mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (hk_pos.trans hc.1) hc.2 hexp) hα,
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hk_pos hc.1 hexp) hα⟩

/-- Mean-value two-sided estimate for consecutive inverse-power gaps: for `α > 0` and `k ≥ 1`,
`α * (k + 1) ^ (-(α + 1)) ≤ k ^ (-α) - (k + 1) ^ (-α) ≤ α * k ^ (-(α + 1))`. -/
theorem rpow_sub_succ_bounds {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    α * ((k + 1 : ℝ) ^ (-(α + 1))) ≤ (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) ∧
    (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) ≤ α * ((k : ℝ) ^ (-(α + 1))) :=
  ⟨(rpow_neg_sub_succ_strict hα hk).1.le, (rpow_neg_sub_succ_strict hα hk).2.le⟩

/-- The gap sequence `k ↦ k ^ (-α) - (k + 1) ^ (-α)` is asymptotically equivalent to
`k ↦ k ^ (-(α + 1))` for `α > 0`. -/
theorem asympEquivSeq_rpow_sub_succ {α : ℝ} (hα : 0 < α) :
    AsympEquivSeq (fun k ↦ (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)))
      (fun k ↦ (k : ℝ) ^ (-(α + 1))) := by
  rw [asympEquivSeq_def]
  have hc₁ : 0 < α * (2 : ℝ) ^ (-(α + 1)) :=
    mul_pos hα (Real.rpow_pos_of_pos zero_lt_two _)
  refine AsympEquivOn.of_bounds α hc₁
    (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) fun k hk ↦ ?_
  change 1 ≤ k at hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases rpow_sub_succ_bounds hα hk with ⟨hlo, hhi⟩
  have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrpow_le : (2 * (k : ℝ)) ^ (-(α + 1)) ≤ (k + 1 : ℝ) ^ (-(α + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hk1_le (neg_nonpos.mpr (by linarith))
  rw [Real.mul_rpow zero_le_two hk_pos.le] at hrpow_le
  exact ⟨(by calc (α * (2 : ℝ) ^ (-(α + 1))) * (k : ℝ) ^ (-(α + 1))
        = α * ((2 : ℝ) ^ (-(α + 1)) * (k : ℝ) ^ (-(α + 1))) := by ring
      _ ≤ α * ((k + 1 : ℝ) ^ (-(α + 1))) := mul_le_mul_of_nonneg_left hrpow_le hα.le
      _ ≤ (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α)) := hlo), hhi⟩

private lemma rpow_neg_sub_succ_strictAnti {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun k : ℕ ↦ (k : ℝ) ^ (-α) - ((k + 1 : ℝ) ^ (-α))) {k : ℕ | 1 ≤ k} := by
  intro a ha b _ hab
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-α) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-α) <
        (k : ℝ) ^ (-α) - ((k : ℝ) + 1) ^ (-α) := by
    intro k hk
    have h1 : ((k + 1 : ℕ) : ℝ) ^ (-α) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-α) <
        α * ((k + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by
      have h := (rpow_neg_sub_succ_strict hα (by omega : 1 ≤ k + 1)).2
      push_cast at h ⊢
      exact h
    have h2 : α * ((k + 1 : ℕ) : ℝ) ^ (-(α + 1)) < (k : ℝ) ^ (-α) - ((k : ℝ) + 1) ^ (-α) := by
      have h := (rpow_neg_sub_succ_strict hα hk).1
      push_cast
      exact h
    exact h1.trans h2
  have hbeq : b = a + (b - a - 1) + 1 := by omega
  rw [hbeq]
  induction (b - a - 1) with
  | zero => simpa using hstep a ha
  | succ n ih => exact (hstep (a + n + 1) (by omega)).trans ih

/-- Sharpness obstruction for the cutoff domain: when `ε > (1 - 2 ^ (-α)) / 2`, no positive
integer `m₁ ≥ 1` satisfies `2 * ε ≤ m₁ ^ (-α) - (m₁ + 1) ^ (-α)`. -/
theorem not_exists_m1_of_gt_half_gap {α ε : ℝ} (hα : 0 < α)
    (hε : (1 - (2 : ℝ) ^ (-α)) / 2 < ε) :
    ¬ ∃ m₁ : ℕ, 1 ≤ m₁ ∧ 2 * ε ≤ (m₁ : ℝ) ^ (-α) - ((m₁ + 1 : ℝ) ^ (-α)) := by
  rintro ⟨m₁, hm₁, hle⟩
  have hanti := rpow_neg_sub_succ_strictAnti hα
  have htop : (m₁ : ℝ) ^ (-α) - ((m₁ + 1 : ℝ) ^ (-α)) ≤ 1 - (2 : ℝ) ^ (-α) := by
    rcases eq_or_lt_of_le hm₁ with rfl | hgt
    · norm_num [Real.one_rpow]
    · have h1m : (1 : ℕ) ∈ {k : ℕ | 1 ≤ k} := by simp
      have hm1m : m₁ ∈ {k : ℕ | 1 ≤ k} := hm₁
      have hlt := (hanti h1m hm1m hgt).le
      norm_num [Real.one_rpow] at hlt
      linarith
  linarith

/-- Explicit positive tail cutoff index `m₁(ε)` for an `α`-regular fractal nest: for `α > 0` and
`ε ∈ Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`, `nestCutoffM1 α ε` is the least positive integer `m₁ ≥ 1`
such that `(m₁ + 1) ^ (-α) - (m₁ + 2) ^ (-α) < 2 * ε`. -/
noncomputable def nestCutoffM1 (α ε : ℝ) : ℕ :=
  if h : 0 < α ∧ 0 < ε then
    Nat.find (show ∃ n : ℕ, ((n : ℝ) + 2) ^ (-α) - ((n : ℝ) + 3) ^ (-α) < 2 * ε from by
      have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop h.1).comp (tendsto_atTop_add_const_right atTop (2 : ℝ) hcast)
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop h.1).comp (tendsto_atTop_add_const_right atTop (3 : ℝ) hcast)
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-α) - ((n : ℝ) + 3) ^ (-α))
          atTop (𝓝 0) := by simpa using h1.sub h2
      exact (hlim.eventually (gt_mem_nhds (by linarith [h.2] : 0 < 2 * ε))).exists) + 1
  else 1

/-- Explicit positive core grid cutoff index `m₂(ε) = ⌈(m₁(ε) + 1) ^ (-α) / (2 * ε)⌉₊` for an
`α`-regular fractal nest. -/
noncomputable def nestCutoffM2 (α ε : ℝ) : ℕ :=
  ⌈((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) / (2 * ε)⌉₊

/-- The cutoff index `nestCutoffM1 α ε` is always at least `1`. -/
theorem nestCutoffM1_pos (α ε : ℝ) : 1 ≤ nestCutoffM1 α ε := by
  dsimp only [nestCutoffM1]
  split_ifs <;> omega

/-- Defining gap inequalities for `nestCutoffM1 α ε` on `Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`. -/
theorem nestCutoffM1_spec {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2)) :
    1 ≤ nestCutoffM1 α ε ∧
    ((nestCutoffM1 α ε + 1 : ℝ) ^ (-α) - (nestCutoffM1 α ε + 2 : ℝ) ^ (-α) < 2 * ε) ∧
    (2 * ε ≤ (nestCutoffM1 α ε : ℝ) ^ (-α) - (nestCutoffM1 α ε + 1 : ℝ) ^ (-α)) := by
  have hcond : 0 < α ∧ 0 < ε := ⟨hα, hε.1⟩
  have hex : ∃ n : ℕ, ((n : ℝ) + 2) ^ (-α) - ((n : ℝ) + 3) ^ (-α) < 2 * ε := by
    have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_atTop_add_const_right atTop (2 : ℝ) hcast)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_atTop_add_const_right atTop (3 : ℝ) hcast)
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-α) - ((n : ℝ) + 3) ^ (-α))
        atTop (𝓝 0) := by simpa using h1.sub h2
    exact (hlim.eventually (gt_mem_nhds (by linarith [hε.1] : 0 < 2 * ε))).exists
  let n₀ : ℕ := Nat.find hex
  have hm1_nat : nestCutoffM1 α ε = n₀ + 1 := by
    dsimp only [nestCutoffM1]
    split_ifs
    rfl
  have hm1_eq : (nestCutoffM1 α ε : ℝ) = (n₀ : ℝ) + 1 := by
    rw [hm1_nat, Nat.cast_add, Nat.cast_one]
  refine ⟨nestCutoffM1_pos α ε, ?_, ?_⟩
  · have hspec := Nat.find_spec hex
    change ((n₀ : ℝ) + 2) ^ (-α) - ((n₀ : ℝ) + 3) ^ (-α) < 2 * ε at hspec
    rw [hm1_eq]
    convert hspec using 2 <;> ring_nf
  · cases hn0 : n₀ with
    | zero =>
      have hm1_one : (nestCutoffM1 α ε : ℝ) = 1 := by simp [hm1_eq, hn0]
      rw [hm1_one]
      have h12 : (1 : ℝ) ^ (-α) - ((1 : ℝ) + 1) ^ (-α) = 1 - (2 : ℝ) ^ (-α) := by
        norm_num [Real.one_rpow]
      rw [h12]
      linarith [hε.2]
    | succ k =>
      have hlt : k < Nat.find hex := by change k < n₀; omega
      have hmin := Nat.find_min hex hlt
      push Not at hmin
      have hm1_k : (nestCutoffM1 α ε : ℝ) = (k : ℝ) + 2 := by
        rw [hm1_eq, hn0, Nat.cast_add, Nat.cast_one]
        ring
      rw [hm1_k]
      convert hmin using 2; ring_nf

/-- Defining interval bounds for `nestCutoffM2 α ε` on `Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`. -/
theorem nestCutoffM2_spec {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2)) :
    1 ≤ nestCutoffM2 α ε ∧
    ((nestCutoffM1 α ε + 1 : ℝ) ^ (-α) ≤ 2 * (nestCutoffM2 α ε : ℝ) * ε) ∧
    (2 * (nestCutoffM2 α ε : ℝ) * ε < (nestCutoffM1 α ε : ℝ) ^ (-α)) := by
  have hm1 := nestCutoffM1_spec hα hε
  have hnum_pos : 0 < ((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden_pos : 0 < 2 * ε := by linarith [hε.1]
  have hq_pos : 0 < ((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) / (2 * ε) := div_pos hnum_pos hden_pos
  have hlt_ceil : (nestCutoffM2 α ε : ℝ) < ((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) / (2 * ε) + 1 :=
    Nat.ceil_lt_add_one hq_pos.le
  refine ⟨Nat.ceil_pos.mpr hq_pos, ?_, ?_⟩
  · have hmul := (div_le_iff₀ hden_pos).mp
      (Nat.le_ceil (((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) / (2 * ε)))
    change ((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) ≤ (nestCutoffM2 α ε : ℝ) * (2 * ε) at hmul
    linarith
  · have hmul := mul_lt_mul_of_pos_right hlt_ceil hden_pos
    rw [add_mul, div_mul_cancel₀ _ hden_pos.ne', one_mul] at hmul
    linarith [hm1.2.2]

/-- Asymptotic equivalence `nestCutoffM1 α ε ~ ε ^ (-(1 / (1 + α)))` on the sharp small-`ε`
domain `Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`. -/
theorem nestCutoffM1_asympEquivOn {α : ℝ} (hα : 0 < α) :
    AsympEquivOn (Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2))
      (fun ε ↦ (nestCutoffM1 α ε : ℝ)) (fun ε ↦ ε ^ (-(1 / (1 + α)))) := by
  have hc₂ : 0 < (α / 2) ^ (1 / (α + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hc₁ : 0 < 3⁻¹ * (α / 2) ^ (1 / (α + 1)) := mul_pos (by norm_num) hc₂
  refine AsympEquivOn.of_bounds ((α / 2) ^ (1 / (α + 1))) hc₁
    (fun ε hε ↦ Real.rpow_nonneg hε.1.le _) fun ε hε ↦ ?_
  rcases nestCutoffM1_spec hα hε with ⟨hm1_ge, hgap_lt, hgap_ge⟩
  have hε_pos : 0 < ε := hε.1
  have hα1_pos : 0 < α + 1 := by linarith
  have hexp_pos : 0 < 1 / (α + 1) := div_pos one_pos hα1_pos
  have hgap_lo := (rpow_sub_succ_bounds hα (Nat.le_trans hm1_ge (Nat.le_succ _))).1
  have hgap_hi := (rpow_sub_succ_bounds hα hm1_ge).2
  push_cast at hgap_lo
  rw [show (nestCutoffM1 α ε : ℝ) + 1 + 1 = (nestCutoffM1 α ε : ℝ) + 2 by ring] at hgap_lo
  have hlo_aux : α * ((nestCutoffM1 α ε : ℝ) + 2) ^ (-(α + 1)) < 2 * ε :=
    hgap_lo.trans_lt hgap_lt
  have hhi_aux : 2 * ε ≤ α * (nestCutoffM1 α ε : ℝ) ^ (-(α + 1)) :=
    hgap_ge.trans hgap_hi
  have hm1_pos : (0 : ℝ) < nestCutoffM1 α ε := Nat.cast_pos.mpr hm1_ge
  have hm12_pos : (0 : ℝ) < (nestCutoffM1 α ε : ℝ) + 2 := by linarith
  have hdiv_lo : α / (2 * ε) < ((nestCutoffM1 α ε : ℝ) + 2) ^ (α + 1) := by
    rw [Real.rpow_neg hm12_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hm12_pos _)] at hlo_aux
    exact (div_lt_iff₀ (by linarith : 0 < 2 * ε)).mpr (by linarith)
  have hdiv_hi : (nestCutoffM1 α ε : ℝ) ^ (α + 1) ≤ α / (2 * ε) := by
    rw [Real.rpow_neg hm1_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hm1_pos _)] at hhi_aux
    exact (le_div_iff₀ (by linarith : 0 < 2 * ε)).mpr (by linarith)
  have hrpow_lo : (α / (2 * ε)) ^ (1 / (α + 1)) < (nestCutoffM1 α ε : ℝ) + 2 := by
    have h := Real.rpow_lt_rpow (div_pos hα (by linarith)).le hdiv_lo hexp_pos
    rwa [← Real.rpow_mul hm12_pos.le, mul_one_div_cancel hα1_pos.ne', Real.rpow_one] at h
  have hrpow_hi : (nestCutoffM1 α ε : ℝ) ≤ (α / (2 * ε)) ^ (1 / (α + 1)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hm1_pos.le _) hdiv_hi hexp_pos.le
    rwa [← Real.rpow_mul hm1_pos.le, mul_one_div_cancel hα1_pos.ne', Real.rpow_one] at h
  have hsplit : (α / (2 * ε)) ^ (1 / (α + 1)) =
      (α / 2) ^ (1 / (α + 1)) * ε ^ (-(1 / (1 + α))) := by
    have hrewrite : α / (2 * ε) = (α / 2) * ε⁻¹ := by ring
    rw [hrewrite, Real.mul_rpow (by linarith) (inv_nonneg.mpr hε_pos.le),
      Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le, add_comm α 1]
  rw [hsplit] at hrpow_lo hrpow_hi
  have hm1_ge1 : (1 : ℝ) ≤ nestCutoffM1 α ε := by exact_mod_cast hm1_ge
  have hthree : (nestCutoffM1 α ε : ℝ) + 2 ≤ 3 * (nestCutoffM1 α ε : ℝ) := by linarith
  constructor
  · have h3 := hrpow_lo.le.trans hthree
    rw [← inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 3)] at h3
    simpa [mul_assoc] using h3
  · exact hrpow_hi

/-- Asymptotic equivalence `nestCutoffM2 α ε ~ ε ^ (-(1 / (1 + α)))` on the sharp small-`ε`
domain `Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`. -/
theorem nestCutoffM2_asympEquivOn {α : ℝ} (hα : 0 < α) :
    AsympEquivOn (Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2))
      (fun ε ↦ (nestCutoffM2 α ε : ℝ)) (fun ε ↦ ε ^ (-(1 / (1 + α)))) := by
  let I := Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2)
  have hm1_eq := nestCutoffM1_asympEquivOn hα
  have hm1_nonneg : ∀ ε ∈ I, 0 ≤ (nestCutoffM1 α ε : ℝ) := fun ε _ ↦ Nat.cast_nonneg _
  have hm1_succ : AsympEquivOn I (fun ε ↦ (nestCutoffM1 α ε : ℝ) + 1)
      (fun ε ↦ (nestCutoffM1 α ε : ℝ)) := by
    refine AsympEquivOn.of_bounds 2 zero_lt_one hm1_nonneg fun ε hε ↦ ?_
    have hm1_ge : (1 : ℝ) ≤ nestCutoffM1 α ε := by
      exact_mod_cast (nestCutoffM1_spec hα hε).1
    exact ⟨by linarith, by linarith⟩
  have hpow_target : ∀ ε ∈ I, (ε ^ (-(1 / (1 + α)))) ^ (-α) / ε = ε ^ (-(1 / (1 + α))) := by
    intro ε hε
    rw [← Real.rpow_mul hε.1.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε.1]
    congr 1
    have hne : 1 + α ≠ 0 := by linarith
    field_simp
    ring
  have htwo_eps : AsympEquivOn I (fun ε ↦ 2 * ε) (fun ε ↦ ε) :=
    asympEquivOn_const_mul_self zero_lt_two fun _ hε ↦ hε.1.le
  have hrpow_nonneg : ∀ ε ∈ I, 0 ≤ ε ^ (-(1 / (1 + α))) :=
    fun _ hε ↦ Real.rpow_nonneg hε.1.le _
  have hu : AsympEquivOn I (fun ε ↦ (nestCutoffM1 α ε : ℝ) ^ (-α) / (2 * ε))
      (fun ε ↦ ε ^ (-(1 / (1 + α)))) :=
    ((hm1_eq.rpow hrpow_nonneg (-α)).div htwo_eps
      (fun _ hε ↦ Real.rpow_nonneg (hrpow_nonneg _ hε) _) (fun _ hε ↦ hε.1.le)).congr_right
      hpow_target
  have hl : AsympEquivOn I (fun ε ↦ ((nestCutoffM1 α ε : ℝ) + 1) ^ (-α) / (2 * ε))
      (fun ε ↦ ε ^ (-(1 / (1 + α)))) :=
    (((hm1_succ.trans hm1_eq).rpow hrpow_nonneg (-α)).div htwo_eps
      (fun _ hε ↦ Real.rpow_nonneg (hrpow_nonneg _ hε) _) (fun _ hε ↦ hε.1.le)).congr_right
      hpow_target
  refine AsympEquivOn.of_le_of_le hl hu hrpow_nonneg fun ε hε ↦ ?_
  rcases nestCutoffM2_spec hα hε with ⟨_, hm2_lo, hm2_hi⟩
  have hden : 0 < 2 * ε := by linarith [hε.1]
  exact ⟨(div_le_iff₀ hden).mpr (by linarith), (le_div_iff₀ hden).mpr (by linarith)⟩

private lemma half_one_sub_two_rpow_neg_pos {α : ℝ} (hα : 0 < α) :
    0 < (1 - (2 : ℝ) ^ (-α)) / 2 := by
  have hlt := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  linarith

/-- As `ε → 0⁺`, `nestCutoffM1 α ε` diverges to `+∞` for `α > 0`. -/
theorem nestCutoffM1_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε ↦ nestCutoffM1 α ε) (𝓝[>] 0) atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hmem := Ioc_mem_nhdsGT (half_one_sub_two_rpow_neg_pos hα)
  rw [(nestCutoffM1_asympEquivOn hα).tendsto_atTop_iff hmem]
  exact tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (div_pos one_pos (by linarith)))

/-- As `ε → 0⁺`, `nestCutoffM2 α ε` diverges to `+∞` for `α > 0`. -/
theorem nestCutoffM2_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε ↦ nestCutoffM2 α ε) (𝓝[>] 0) atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hmem := Ioc_mem_nhdsGT (half_one_sub_two_rpow_neg_pos hα)
  rw [(nestCutoffM2_asympEquivOn hα).tendsto_atTop_iff hmem]
  exact tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (div_pos one_pos (by linarith)))

/-- Existence of positive cutoff indices `m₁, m₂ : ℝ → ℕ` on the sharp small-`ε` domain
`Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)` satisfying the gap bracketing conditions and
`m₁(ε) ~ m₂(ε) ~ ε ^ (-(1 / (1 + α)))`. -/
theorem exists_cutoff_m1_m2 {α : ℝ} (hα : 0 < α) :
    ∃ m₁ m₂ : ℝ → ℕ,
      (∀ ε ∈ Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2),
        1 ≤ m₁ ε ∧ 1 ≤ m₂ ε ∧
        ((m₁ ε + 1 : ℝ) ^ (-α) - (m₁ ε + 2 : ℝ) ^ (-α) < 2 * ε) ∧
        (2 * ε ≤ (m₁ ε : ℝ) ^ (-α) - (m₁ ε + 1 : ℝ) ^ (-α)) ∧
        ((m₁ ε + 1 : ℝ) ^ (-α) ≤ 2 * (m₂ ε : ℝ) * ε) ∧
        (2 * (m₂ ε : ℝ) * ε ≤ (m₁ ε : ℝ) ^ (-α))) ∧
      AsympEquivOn (Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2))
        (fun ε ↦ (m₁ ε : ℝ)) (fun ε ↦ ε ^ (-(1 / (1 + α)))) ∧
      AsympEquivOn (Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2))
        (fun ε ↦ (m₂ ε : ℝ)) (fun ε ↦ ε ^ (-(1 / (1 + α)))) := by
  refine ⟨nestCutoffM1 α, nestCutoffM2 α, fun ε hε ↦ ?_,
    nestCutoffM1_asympEquivOn hα, nestCutoffM2_asympEquivOn hα⟩
  rcases nestCutoffM1_spec hα hε with ⟨hm1, h1, h2⟩
  rcases nestCutoffM2_spec hα hε with ⟨hm2, h3, h4⟩
  exact ⟨hm1, hm2, h1, h2, h3, h4.le⟩

end Cutoffs

/-! ### Power-sum asymptotics and logarithmic limit helpers -/

section PowerSums

private lemma rpow_succ_sub_bounds {p : ℝ} (hp1 : -1 < p) {k : ℕ} (hk : 1 ≤ k) :
    (min ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p)) * (p + 1) ≤
      (k + 1 : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) ∧
    (k + 1 : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) ≤
      (max ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p)) * (p + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases exists_rpow_mvt (q := p + 1) hk_pos (lt_add_one (k : ℝ)) with ⟨c, hc, hslope⟩
  rw [add_sub_cancel_left, div_one, add_sub_cancel_right] at hslope
  rw [hslope, mul_comm (p + 1) (c ^ p)]
  have hp1_nonneg : 0 ≤ p + 1 := by linarith
  rcases le_or_gt 0 p with hp0 | hp0
  · have hlo : (k : ℝ) ^ p ≤ c ^ p := Real.rpow_le_rpow hk_pos.le hc.1.le hp0
    have hhi : c ^ p ≤ (k + 1 : ℝ) ^ p := Real.rpow_le_rpow (hk_pos.trans hc.1).le hc.2.le hp0
    exact ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hlo) hp1_nonneg,
      mul_le_mul_of_nonneg_right (hhi.trans (le_max_right _ _)) hp1_nonneg⟩
  · have hlo : (k + 1 : ℝ) ^ p ≤ c ^ p :=
      Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le hp0.le
    have hhi : c ^ p ≤ (k : ℝ) ^ p := Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le hp0.le
    exact ⟨mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hlo) hp1_nonneg,
      mul_le_mul_of_nonneg_right (hhi.trans (le_max_left _ _)) hp1_nonneg⟩

private lemma sum_Icc_sub_telescope (g : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (g (k + 1) - g k) = g (m + 1) - g 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_trans hn (Nat.le_succ n)), ih]
    ring

private lemma sum_Icc_one_add_shift (f : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, f k = f 1 + ∑ j ∈ Finset.Icc 1 (m - 1), f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)]
  congr 1
  have hsub : m + 1 = (m - 1) + 1 + 1 := by omega
  rw [hsub, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' f 1 (m - 1 + 1) 1]

private lemma sum_rpow_succ_sub_bounds {p : ℝ} (hp1 : -1 < p) {m : ℕ} (hm : 1 ≤ m) :
    (p + 1) * ∑ k ∈ Finset.Icc 1 m, min ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) ≤
      ((m : ℝ) + 1) ^ (p + 1) - 1 ∧
    ((m : ℝ) + 1) ^ (p + 1) - 1 ≤
      (p + 1) * ∑ k ∈ Finset.Icc 1 m, max ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) := by
  have htel : ∑ k ∈ Finset.Icc 1 m, (((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1)) =
      ((m : ℝ) + 1) ^ (p + 1) - 1 := by
    rw [sum_Icc_sub_telescope (fun k ↦ (k : ℝ) ^ (p + 1)) m hm]
    simp [Nat.cast_add, Nat.cast_one, Real.one_rpow]
  rw [← htel, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k hk ↦ ?_, Finset.sum_le_sum fun k hk ↦ ?_⟩
  · have h := (rpow_succ_sub_bounds hp1 (Finset.mem_Icc.mp hk).1).1
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h
  · have h := (rpow_succ_sub_bounds hp1 (Finset.mem_Icc.mp hk).1).2
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h

/-- Power-sum asymptotic equivalence for `p > -1`:
`∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ~ (m : ℝ) ^ (p + 1)` on `{m : ℕ | 1 ≤ m}`. -/
theorem asympEquivSeq_sum_rpow_of_neg_one_lt {p : ℝ} (hp : -1 < p) :
    AsympEquivSeq (fun m ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p) (fun m ↦ (m : ℝ) ^ (p + 1)) := by
  rw [asympEquivSeq_def]
  have hp1_pos : 0 < p + 1 := by linarith
  rcases le_or_gt 0 p with hp0 | hp0
  · have hmin_eq : ∀ k : ℕ, 1 ≤ k → min ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) = (k : ℝ) ^ p :=
      fun k hk ↦ min_eq_left (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hp0)
    have hmax_eq : ∀ k : ℕ, 1 ≤ k → max ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) = ((k + 1 : ℕ) : ℝ) ^ p :=
      fun k hk ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using
          max_eq_right (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hp0)
    refine AsympEquivOn.of_bounds ((p + 1)⁻¹ * (2 : ℝ) ^ (p + 1)) (inv_pos.mpr hp1_pos)
      (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) fun m hm ↦ ?_
    change 1 ≤ m at hm
    have hup_raw := (sum_rpow_succ_sub_bounds hp hm).1
    have hup : (p + 1) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ≤ ((m : ℝ) + 1) ^ (p + 1) - 1 := by
      refine (le_of_eq ?_).trans hup_raw
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ (hmin_eq k (Finset.mem_Icc.mp hk).1).symm
    have hlo_raw : (m : ℝ) ^ (p + 1) - 1 ≤
        (p + 1) * ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p := by
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · simp [Real.one_rpow]
      · have hm1 : 1 ≤ m - 1 := Nat.le_sub_of_add_le (by omega)
        have h := (sum_rpow_succ_sub_bounds hp hm1).2
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
        rw [hm_cast] at h
        refine h.trans (le_of_eq ?_)
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ hmax_eq j (Finset.mem_Icc.mp hj).1
    constructor
    · rw [sum_Icc_one_add_shift (fun k : ℕ ↦ (k : ℝ) ^ p) m hm, Nat.cast_one, Real.one_rpow]
      have hdiv : (p + 1)⁻¹ * ((m : ℝ) ^ (p + 1) - 1) ≤
          ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p :=
        (inv_mul_le_iff₀ hp1_pos).mpr hlo_raw
      have hnonneg_const : 0 ≤ 1 - (p + 1)⁻¹ := by
        have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ p + 1)
        linarith
      linarith
    · have hm2 : ((m : ℝ) + 1) ^ (p + 1) ≤ (2 * (m : ℝ)) ^ (p + 1) :=
        Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by linarith [(show (1 : ℝ) ≤ m by exact_mod_cast hm)]) hp1_pos.le
      rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg m)] at hm2
      have hle : (p + 1) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ≤
          (2 : ℝ) ^ (p + 1) * (m : ℝ) ^ (p + 1) :=
        hup.trans (by linarith)
      rw [← le_inv_mul_iff₀ hp1_pos] at hle
      simpa [mul_assoc] using hle
  · have hc_gap : 0 < 1 - (2 : ℝ) ^ (-(p + 1)) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp1_pos)
      linarith
    have hmin_eq : ∀ k : ℕ, 1 ≤ k →
        min ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) = ((k + 1 : ℕ) : ℝ) ^ p :=
      fun k hk ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using
          min_eq_right (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) (by linarith) hp0.le)
    have hmax_eq : ∀ k : ℕ, 1 ≤ k → max ((k : ℝ) ^ p) ((k + 1 : ℝ) ^ p) = (k : ℝ) ^ p :=
      fun k hk ↦
        max_eq_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) (by linarith) hp0.le)
    refine AsympEquivOn.of_bounds (1 + (p + 1)⁻¹) (div_pos hc_gap hp1_pos)
      (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) fun m hm ↦ ?_
    change 1 ≤ m at hm
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlo_raw : ((m : ℝ) + 1) ^ (p + 1) - 1 ≤ (p + 1) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p := by
      refine (sum_rpow_succ_sub_bounds hp hm).2.trans (le_of_eq ?_)
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ hmax_eq k (Finset.mem_Icc.mp hk).1
    have hup_raw : (p + 1) * ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p ≤
        (m : ℝ) ^ (p + 1) - 1 := by
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · simp [Real.one_rpow]
      · have hm1 : 1 ≤ m - 1 := Nat.le_sub_of_add_le (by omega)
        have h := (sum_rpow_succ_sub_bounds hp hm1).1
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hm
        rw [hm_cast] at h
        refine (le_of_eq ?_).trans h
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ (hmin_eq j (Finset.mem_Icc.mp hj).1).symm
    constructor
    · have h2_le : (2 : ℝ) ^ (p + 1) ≤ ((m : ℝ) + 1) ^ (p + 1) :=
        Real.rpow_le_rpow zero_le_two (by linarith) hp1_pos.le
      have h1_le : 1 ≤ (2 : ℝ) ^ (-(p + 1)) * ((m : ℝ) + 1) ^ (p + 1) := by
        calc (1 : ℝ) = (2 : ℝ) ^ (-(p + 1)) * (2 : ℝ) ^ (p + 1) := by
              rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ (-(p + 1)) * ((m : ℝ) + 1) ^ (p + 1) :=
              mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg zero_le_two _)
      have hm_le := Real.rpow_le_rpow (Nat.cast_nonneg m) (by linarith : (m : ℝ) ≤ m + 1) hp1_pos.le
      have hsub_ge : (1 - (2 : ℝ) ^ (-(p + 1))) * (m : ℝ) ^ (p + 1) ≤
          ((m : ℝ) + 1) ^ (p + 1) - 1 := by
        calc (1 - (2 : ℝ) ^ (-(p + 1))) * (m : ℝ) ^ (p + 1)
            ≤ (1 - (2 : ℝ) ^ (-(p + 1))) * ((m : ℝ) + 1) ^ (p + 1) :=
              mul_le_mul_of_nonneg_left hm_le hc_gap.le
          _ = ((m : ℝ) + 1) ^ (p + 1) - (2 : ℝ) ^ (-(p + 1)) * ((m : ℝ) + 1) ^ (p + 1) := by ring
          _ ≤ ((m : ℝ) + 1) ^ (p + 1) - 1 := by linarith
      have hdiv := (div_le_iff₀ hp1_pos).mpr ((hsub_ge.trans hlo_raw).trans_eq (mul_comm _ _))
      simpa [div_mul_eq_mul_div] using hdiv
    · rw [sum_Icc_one_add_shift (fun k : ℕ ↦ (k : ℝ) ^ p) m hm, Nat.cast_one, Real.one_rpow]
      have hdiv : ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p ≤
          (p + 1)⁻¹ * ((m : ℝ) ^ (p + 1) - 1) := (le_inv_mul_iff₀ hp1_pos).mpr hup_raw
      have hm_pow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (p + 1) := Real.one_le_rpow hm_ge1 hp1_pos.le
      calc 1 + ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p
          ≤ 1 + (p + 1)⁻¹ * ((m : ℝ) ^ (p + 1) - 1) := by linarith
        _ ≤ (m : ℝ) ^ (p + 1) + (p + 1)⁻¹ * (m : ℝ) ^ (p + 1) := by
            linarith [inv_nonneg.mpr hp1_pos.le]
        _ = (1 + (p + 1)⁻¹) * (m : ℝ) ^ (p + 1) := by ring

/-- Zero-indexed power-sum asymptotic equivalence over `Finset.range (m + 1)` for `p > -1`. -/
theorem asympEquivSeq_sum_range_rpow_of_neg_one_lt {p : ℝ} (hp : -1 < p) :
    AsympEquivSeq (fun m ↦ ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ p)
      (fun m ↦ (m : ℝ) ^ (p + 1)) := by
  have hmain := asympEquivSeq_sum_rpow_of_neg_one_lt hp
  have hsplit : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ p =
      (0 : ℝ) ^ p + ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p := by
    intro m
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
      Nat.cast_zero, zero_add, Finset.Ico_add_one_right_eq_Icc]
  by_cases hp0 : p = 0
  · subst hp0
    rw [asympEquivSeq_def]
    refine AsympEquivOn.of_bounds 2 zero_lt_one (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
      fun m hm ↦ ?_
    change 1 ≤ m at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hval : ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ (0 : ℝ) = (m : ℝ) + 1 := by
      simp [Finset.sum_const, Real.rpow_zero]
    rw [hval, zero_add, Real.rpow_one]
    exact ⟨by linarith, by linarith⟩
  · exact hmain.congr_left fun m _ ↦ by rw [hsplit m, Real.zero_rpow hp0, zero_add]

/-- Convergent `p`-series partial-sum asymptotic equivalence for `p < -1`:
`∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ~ 1` on `{m : ℕ | 1 ≤ m}`. -/
theorem asympEquivSeq_sum_rpow_of_lt_neg_one {p : ℝ} (hp : p < -1) :
    AsympEquivSeq (fun m ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p) (fun _ ↦ (1 : ℝ)) := by
  rw [asympEquivSeq_def]
  have hr_pos : 0 < -(p + 1) := by linarith
  refine AsympEquivOn.of_bounds (1 + (-(p + 1))⁻¹) zero_lt_one (fun _ _ ↦ zero_le_one)
    fun m hm ↦ ?_
  change 1 ≤ m at hm
  have hlo : 1 ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p := by
    have h1 := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ p)
      (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) (Finset.left_mem_Icc.mpr hm)
    simpa [Nat.cast_one, Real.one_rpow] using h1
  have hhi : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ p ≤ 1 + (-(p + 1))⁻¹ := by
    rw [sum_Icc_one_add_shift (fun k : ℕ ↦ (k : ℝ) ^ p) m hm, Nat.cast_one, Real.one_rpow]
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · rw [Nat.sub_self, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      linarith [inv_nonneg.mpr hr_pos.le]
    · have hm1 : 1 ≤ m - 1 := Nat.le_sub_of_add_le (by omega)
      have hterm : ∀ j ∈ Finset.Icc 1 (m - 1),
          (-(p + 1)) * ((j + 1 : ℕ) : ℝ) ^ p ≤
            (j : ℝ) ^ (p + 1) - ((j + 1 : ℕ) : ℝ) ^ (p + 1) := by
        intro j hj
        have hbd := (rpow_neg_sub_succ_strict hr_pos (Finset.mem_Icc.mp hj).1).1.le
        have hexp1 : -(-(p + 1)) = p + 1 := by ring
        have hexp2 : -(-(p + 1) + 1) = p := by ring
        simpa [hexp1, hexp2, Nat.cast_add, Nat.cast_one] using hbd
      have hsum_le : (-(p + 1)) * ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p ≤
          1 - (m : ℝ) ^ (p + 1) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Finset.Icc 1 (m - 1), (-(p + 1)) * ((j + 1 : ℕ) : ℝ) ^ p
            ≤ ∑ j ∈ Finset.Icc 1 (m - 1),
                ((j : ℝ) ^ (p + 1) - ((j + 1 : ℕ) : ℝ) ^ (p + 1)) := Finset.sum_le_sum hterm
          _ = -(∑ j ∈ Finset.Icc 1 (m - 1),
                (((j + 1 : ℕ) : ℝ) ^ (p + 1) - (j : ℝ) ^ (p + 1))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -(((m - 1) + 1 : ℕ) ^ (p + 1) - ((1 : ℕ) : ℝ) ^ (p + 1)) := by
              rw [sum_Icc_sub_telescope (fun k ↦ (k : ℝ) ^ (p + 1)) (m - 1) hm1]
          _ = 1 - (m : ℝ) ^ (p + 1) := by rw [Nat.sub_add_cancel hm]; simp [Real.one_rpow]
      have hdiv := (le_inv_mul_iff₀ hr_pos).mpr hsum_le
      have hnonneg_m : 0 ≤ (m : ℝ) ^ (p + 1) := Real.rpow_nonneg (Nat.cast_nonneg m) _
      calc 1 + ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ) ^ p
          ≤ 1 + (-(p + 1))⁻¹ * (1 - (m : ℝ) ^ (p + 1)) := by linarith
        _ ≤ 1 + (-(p + 1))⁻¹ * 1 := by gcongr; linarith [inv_pos.mpr hr_pos]
        _ = 1 + (-(p + 1))⁻¹ := by ring
  exact ⟨by linarith, by linarith⟩

/-- Harmonic-sum asymptotic equivalence:
`∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ ~ 1 + Real.log (m : ℝ)` on `{m : ℕ | 1 ≤ m}`. -/
theorem asympEquivSeq_harmonic :
    AsympEquivSeq (fun m ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹)
      (fun m ↦ 1 + Real.log (m : ℝ)) := by
  rw [asympEquivSeq_def]
  refine ⟨2, by norm_num, fun m hm ↦ ?_⟩
  change 1 ≤ m at hm
  have hk_log_le : ∀ k : ℕ, 1 ≤ k → Real.log ((k + 1 : ℕ) : ℝ) - Real.log k ≤ (k : ℝ)⁻¹ := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [← Real.log_div (by positivity) hk_pos.ne']
    calc Real.log (((k + 1 : ℕ) : ℝ) / k)
        ≤ ((k + 1 : ℕ) : ℝ) / k - 1 := Real.log_le_sub_one_of_pos (div_pos (by positivity) hk_pos)
      _ = (k : ℝ)⁻¹ := by push_cast; field_simp; ring
  have hle_log_diff : ∀ j : ℕ, 1 ≤ j →
      ((j + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
    rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
    have hrhs : (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = -((j + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith
  have hlog_le_sum : Real.log (m : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm) (by push_cast; linarith)
    have h2 : Real.log ((m + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
      simpa [Nat.cast_one, Real.log_one, sub_zero] using
        (sum_Icc_sub_telescope (fun k ↦ Real.log (k : ℝ)) m hm).symm
    exact h1.trans (h2.le.trans (Finset.sum_le_sum fun k hk ↦ hk_log_le k (Finset.mem_Icc.mp hk).1))
  have hone_le_sum : 1 ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by
    have h := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
      (fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.left_mem_Icc.mpr hm)
    simpa [Nat.cast_one, inv_one] using h
  have hsum_le_log : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
    rw [sum_Icc_one_add_shift (fun k : ℕ ↦ (k : ℝ)⁻¹) m hm, Nat.cast_one, inv_one]
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · simp
    · have hm1 : 1 ≤ m - 1 := Nat.le_sub_of_add_le (by omega)
      have hsum1 : ∑ j ∈ Finset.Icc 1 (m - 1), ((j + 1 : ℕ) : ℝ)⁻¹ ≤
          ∑ j ∈ Finset.Icc 1 (m - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) :=
        Finset.sum_le_sum fun j hj ↦ hle_log_diff j (Finset.mem_Icc.mp hj).1
      have htel : ∑ j ∈ Finset.Icc 1 (m - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) =
          Real.log (m : ℝ) := by
        have h := sum_Icc_sub_telescope (fun k ↦ Real.log (k : ℝ)) (m - 1) hm1
        rwa [Nat.sub_add_cancel hm, Nat.cast_one, Real.log_one, sub_zero] at h
      linarith
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  constructor <;> linarith

/-- Transfer `m(ε) ~ ε ^ (-p)` (with `p > 0`, `I ⊆ Set.Ioc 0 1`, `1 ≤ m ε`) to
`1 + Real.log (m ε) ~ 1 - Real.log ε` on `I`. -/
theorem asympEquivOn_one_add_log_of_rpow_neg {I : Set ℝ} {m : ℝ → ℕ} {p : ℝ}
    (hp : 0 < p) (hI : I ⊆ Set.Ioc 0 1) (hm_ge : ∀ ε ∈ I, 1 ≤ m ε)
    (hm_equiv : AsympEquivOn I (fun ε ↦ (m ε : ℝ)) (fun ε ↦ ε ^ (-p))) :
    AsympEquivOn I (fun ε ↦ 1 + Real.log (m ε : ℝ)) (fun ε ↦ 1 - Real.log ε) := by
  rcases hm_equiv with ⟨M, hM, hbound⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM
  let c₁ : ℝ := min (1 + 2 * Real.log M / p)⁻¹ (min 1 (p / 2))
  let c₂ : ℝ := max (1 + Real.log M) p
  have hc₁_pos : 0 < c₁ := by positivity
  refine AsympEquivOn.of_bounds c₂ hc₁_pos (fun ε hε ↦ ?_) fun ε hε ↦ ?_
  · have hε_ioc := hI hε
    linarith [Real.log_nonpos hε_ioc.1.le hε_ioc.2]
  · have hε_ioc := hI hε
    have hε_pos : 0 < ε := hε_ioc.1
    have ha_nonneg : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε_pos.le hε_ioc.2)
    rcases hbound ε hε with ⟨hlo, hhi⟩
    have hm_pos : (0 : ℝ) < m ε := Nat.cast_pos.mpr (hm_ge ε hε)
    have hlog_lo : -Real.log M - p * Real.log ε ≤ Real.log (m ε : ℝ) := by
      have hpos_lhs : 0 < M⁻¹ * ε ^ (-p) :=
        mul_pos (inv_pos.mpr hMpos) (Real.rpow_pos_of_pos hε_pos _)
      have h := Real.log_le_log hpos_lhs hlo
      rw [Real.log_mul (inv_ne_zero hMpos.ne') (Real.rpow_pos_of_pos hε_pos _).ne',
        Real.log_inv, Real.log_rpow hε_pos] at h
      linarith
    have hlog_hi : Real.log (m ε : ℝ) ≤ Real.log M - p * Real.log ε := by
      have h := Real.log_le_log hm_pos hhi
      rw [Real.log_mul hMpos.ne' (Real.rpow_pos_of_pos hε_pos _).ne', Real.log_rpow hε_pos] at h
      linarith
    have h1_le : 1 ≤ 1 + Real.log (m ε : ℝ) := by
      have : (1 : ℝ) ≤ m ε := by exact_mod_cast hm_ge ε hε
      linarith [Real.log_nonneg this]
    constructor
    · by_cases ha_case : -Real.log ε ≤ 2 * Real.log M / p
      · have hdenom_pos : 0 < 1 + 2 * Real.log M / p := by positivity
        calc c₁ * (1 - Real.log ε)
            ≤ (1 + 2 * Real.log M / p)⁻¹ * (1 - Real.log ε) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
          _ ≤ (1 + 2 * Real.log M / p)⁻¹ * (1 + 2 * Real.log M / p) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hdenom_pos.le)
          _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
          _ ≤ 1 + Real.log (m ε : ℝ) := h1_le
      · push Not at ha_case
        have hlogM_lt : Real.log M < (p / 2) * (-Real.log ε) := by
          have := (div_lt_iff₀ hp).mp ha_case
          linarith
        have hc₁_le : c₁ ≤ min 1 (p / 2) := min_le_right _ _
        calc c₁ * (1 - Real.log ε) = c₁ * 1 + c₁ * (-Real.log ε) := by ring
          _ ≤ 1 * 1 + (p / 2) * (-Real.log ε) :=
              add_le_add (mul_le_mul_of_nonneg_right (hc₁_le.trans (min_le_left _ _)) zero_le_one)
                (mul_le_mul_of_nonneg_right (hc₁_le.trans (min_le_right _ _)) ha_nonneg)
          _ ≤ 1 - Real.log M + p * (-Real.log ε) := by linarith
          _ ≤ 1 + Real.log (m ε : ℝ) := by linarith
    · calc 1 + Real.log (m ε : ℝ) ≤ (1 + Real.log M) * 1 + p * (-Real.log ε) := by linarith
        _ ≤ c₂ * 1 + c₂ * (-Real.log ε) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le_one)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nonneg)
        _ = c₂ * (1 - Real.log ε) := by ring

/-- Asymptotic equivalence `1 + Real.log (nestCutoffM1 α ε) ~ 1 - Real.log ε` on the sharp
small-`ε` domain `Set.Ioc 0 ((1 - 2 ^ (-α)) / 2)`. -/
theorem nestCutoffM1_one_add_log_asympEquivOn {α : ℝ} (hα : 0 < α) :
    AsympEquivOn (Set.Ioc 0 ((1 - (2 : ℝ) ^ (-α)) / 2))
      (fun ε ↦ 1 + Real.log (nestCutoffM1 α ε : ℝ)) (fun ε ↦ 1 - Real.log ε) := by
  refine asympEquivOn_one_add_log_of_rpow_neg (div_pos one_pos (by linarith)) ?_
    (fun ε _ ↦ nestCutoffM1_pos α ε) (nestCutoffM1_asympEquivOn hα)
  intro ε hε
  have hpos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two _
  exact ⟨hε.1, hε.2.trans (by linarith)⟩

/-- For any `ζ > 0`, `ε ^ ζ * (1 - Real.log ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_rpow_mul_one_sub_log_zero {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun ε : ℝ ↦ ε ^ ζ * (1 - Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun ε : ℝ ↦ ε ^ ζ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ ζ) 0 :=
      Real.continuousAt_rpow_const 0 ζ (Or.inr hζ.le)
    simpa [Real.zero_rpow hζ.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun ε : ℝ ↦ ε ^ ζ - Real.log ε * ε ^ ζ) (𝓝[>] 0) (𝓝 (0 - 0)) :=
    hpow.sub (tendsto_log_mul_rpow_nhdsGT_zero hζ)
  rw [sub_zero] at hdiff
  exact hdiff.congr fun ε ↦ by ring

/-- As `ε → 0⁺`, `1 - Real.log ε → +∞`. -/
theorem tendsto_one_sub_log_atTop :
    Tendsto (fun ε : ℝ ↦ 1 - Real.log ε) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hlog

/-- For any `ζ > 0`, `ε ^ (-ζ) * (1 - Real.log ε) → +∞` as `ε → 0⁺`. -/
theorem tendsto_rpow_neg_mul_one_sub_log_atTop {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun ε : ℝ ↦ ε ^ (-ζ) * (1 - Real.log ε)) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (-ζ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hζ)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (-ζ) ≤ ε ^ (-ζ) * (1 - Real.log ε) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hlog := Real.log_nonpos hε.1.le hε.2
    have hpow_nonneg := Real.rpow_nonneg hε.1.le (-ζ)
    nlinarith
  exact tendsto_atTop_mono' (𝓝[>] 0) hev hpow

end PowerSums

end Papers.arxiv_1802_00870
