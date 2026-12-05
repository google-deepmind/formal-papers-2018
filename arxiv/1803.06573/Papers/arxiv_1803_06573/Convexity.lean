module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, "On the Fenchel Duality
   between Strong Convexity and Lipschitz Continuous Gradient", arXiv:1803.06573v1,
   https://arxiv.org/abs/1803.06573. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Differentiability

/-!
# Equivalent Conditions for Convexity via Subgradients

This module formalizes Section 3 (Lemma 1, *Equivalence for Convexity*) of Xingyu Zhou,
*On the Fenchel Duality between Strong Convexity and Lipschitz Continuous Gradient*
(`arXiv:1803.06573v1`).

On a real inner product space `H`, for a real-valued function `f : H → ℝ` whose extended-value
coercion `x ↦ (f x : EReal)` has nonempty subdifferential at every point, the following three
conditions are equivalent:

1. **Jensen's inequality**: `ConvexOn ℝ Set.univ f`.
2. **First-order subgradient inequality**: `f x + ⟪s_x, y - x⟫ ≤ f y` for all `x, y : H` and
   every `s_x ∈ ∂f(x)`.
3. **Monotonicity of the subdifferential**: `0 ≤ ⟪s_y - s_x, y - x⟫` for all `x, y : H`,
   `s_x ∈ ∂f(x)`, and `s_y ∈ ∂f(y)`.

## Main declarations

* `Papers.arxiv_1803_06573.ConvexityFirstOrder`: first-order subgradient inequality for `f`.
* `Papers.arxiv_1803_06573.ConvexityMonotoneSubgrad`: monotonicity of `∂f` with respect to the
  inner product.
* `Papers.arxiv_1803_06573.subgrad_inner_le_rightDirDeriv_of_convexOn` and
  `Papers.arxiv_1803_06573.rightDirDeriv_le_sub_of_convexOn`: directional-derivative bridge
  relating difference quotients to subgradients.
* `Papers.arxiv_1803_06573.convexity_first_order_of_convexOn`,
  `Papers.arxiv_1803_06573.convexity_monotone_subgrad_of_first_order`,
  `Papers.arxiv_1803_06573.convexity_first_order_of_monotone_subgrad`,
  `Papers.arxiv_1803_06573.convexOn_of_convexity_first_order`: individual cyclic implications.
* `Papers.arxiv_1803_06573.convexity_conditions_tfae`: equivalence (`List.TFAE`) of Jensen's
  inequality, the first-order subgradient inequality, and monotonicity of the subdifferential.
* `Papers.arxiv_1803_06573.smooth_convexity_conditions_tfae`: smooth specialization when `f` has
  a global gradient field `g : H → H`.
* `Papers.arxiv_1803_06573.not_convexOn_neg_sq`: counterexample showing why nonemptiness of
  `∂f(x)` is necessary for `(ii) → (i)` and `(iii) → (i)`.

## Source correspondence

* `ms.tex`, Section 3 (`Equivalent Conditions for Convexity`),
  Lemma 1 (lines 100–144).

## Formalization notes

* In `ms.tex`, Lemma 1 (lines 100–107) uses the standing
  assumption that `∂f(x)` is nonempty on `ℝ^n` implicitly (e.g., at line 130 via
  `s_α ∈ ∂f(x_α)`). This hypothesis is made explicit in
  `Papers.arxiv_1803.06573.convexity_conditions_tfae`, and
  `Papers.arxiv_1803.06573.not_convexOn_neg_sq` verifies that conditions `(ii)` and `(iii)`
  hold vacuously for `f(x) = -x^2` without it.
-/

public section

namespace Papers.arxiv_1803_06573

open Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order subgradient characterization of convexity: `f y ≥ f x + ⟪s_x, y - x⟫` for
all `x, y : H` and every subgradient `s_x ∈ ∂f(x)`. -/
def ConvexityFirstOrder (f : H → ℝ) : Prop :=
  ∀ (x y : H) (s_x : H),
    s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
    f x + ⟪s_x, y - x⟫ ≤ f y

/-- Monotonicity of the subdifferential of `f`: `⟪s_y - s_x, y - x⟫ ≥ 0` for all `x, y : H`
and all subgradients `s_x ∈ ∂f(x)`, `s_y ∈ ∂f(y)`. -/
def ConvexityMonotoneSubgrad (f : H → ℝ) : Prop :=
  ∀ (x y : H) (s_x s_y : H),
    s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
    s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y →
    0 ≤ ⟪s_y - s_x, y - x⟫

/-- Unfolding characterization of `ConvexityFirstOrder`. -/
@[simp, grind =]
theorem convexityFirstOrder_iff {f : H → ℝ} :
    ConvexityFirstOrder f ↔
      ∀ (x y : H) (s_x : H),
        s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
        f x + ⟪s_x, y - x⟫ ≤ f y :=
  Iff.rfl

/-- Unfolding characterization of `ConvexityMonotoneSubgrad`. -/
@[simp, grind =]
theorem convexityMonotoneSubgrad_iff {f : H → ℝ} :
    ConvexityMonotoneSubgrad f ↔
      ∀ (x y : H) (s_x s_y : H),
        s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
        s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y →
        0 ≤ ⟪s_y - s_x, y - x⟫ :=
  Iff.rfl

end Definitions

section DirectionalBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a globally convex function `f : H → ℝ`, the right directional derivative in direction
`y - x` is bounded above by `f y - f x` (step `(a)` in the proof of Lemma 1). -/
theorem rightDirDeriv_le_sub_of_convexOn {f : H → ℝ} (hf : ConvexOn ℝ univ f) (x y : H) :
    rightDirDeriv f x (y - x) ≤ f y - f x := by
  rw [rightDirDeriv_eq_rightDirDerivOn_univ]
  have hsec := rightDirDerivOn_le_secant hf
    (x := x) (u := y - x) ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _)
  simpa only [one_smul, add_sub_cancel, div_one] using hsec

/-- Every subgradient `s_x ∈ ∂f(x)` of a globally convex function `f : H → ℝ` satisfies
`⟪s_x, y - x⟫ ≤ rightDirDeriv f x (y - x)` (step `(b)` in the proof of Lemma 1). -/
theorem subgrad_inner_le_rightDirDeriv_of_convexOn [CompleteSpace H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) {x s_x : H}
    (hs : s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) (y : H) :
    ⟪s_x, y - x⟫ ≤ rightDirDeriv f x (y - x) := by
  have hmem : (InnerProductSpace.toDual ℝ H s_x) ∈
      subdifferential (topDualPairing ℝ H).flip (fun z ↦ (f z : EReal)) x := by
    rw [mem_subdifferential_coe_iff] at hs ⊢
    intro x'
    simpa [innerₗ_apply_apply, real_inner_comm] using hs x'
  have hdir := (mem_subdifferential_coe_iff_forall_le_rightDirDeriv hf).1 hmem (y - x)
  simpa [InnerProductSpace.toDual_apply_apply] using hdir

end DirectionalBridge

section CyclicImplications

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **(i) → (ii)** in Lemma 1: if `f` is convex on `Set.univ`, then `f` satisfies the first-order
subgradient inequality `f x + ⟪s_x, y - x⟫ ≤ f y`. -/
theorem convexity_first_order_of_convexOn [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f) :
    ConvexityFirstOrder f := by
  intro x y s_x hs
  have h₁ := subgrad_inner_le_rightDirDeriv_of_convexOn hf hs y
  have h₂ := rightDirDeriv_le_sub_of_convexOn hf x y
  linarith

/-- **(ii) → (iii)** in Lemma 1: the first-order subgradient inequality implies monotonicity of
the subdifferential. -/
theorem convexity_monotone_subgrad_of_first_order {f : H → ℝ} (hfo : ConvexityFirstOrder f) :
    ConvexityMonotoneSubgrad f := by
  intro x y s_x s_y hsx hsy
  have h₁ := hfo x y s_x hsx
  have h₂ := hfo y x s_y hsy
  have hneg : ⟪s_y, x - y⟫ = -⟪s_y, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right]
  rw [hneg] at h₂
  rw [inner_sub_left]
  linarith

private lemma line_secant_bounds_of_monotone_subgrad {f : H → ℝ}
    (hmono : ConvexityMonotoneSubgrad f) {S : H → H}
    (hS : ∀ z, S z ∈ subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z) (x y : H) :
    let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
    let m : ℝ → ℝ := fun t ↦ ⟪S (x + t • (y - x)), y - x⟫
    Monotone m ∧
      ∀ {t₁ t₂ : ℝ}, t₁ < t₂ →
        m t₁ ≤ (φ t₂ - φ t₁) / (t₂ - t₁) ∧ (φ t₂ - φ t₁) / (t₂ - t₁) ≤ m t₂ := by
  intro φ m
  have hdiff (t₁ t₂ : ℝ) :
      (x + t₂ • (y - x)) - (x + t₁ • (y - x)) = (t₂ - t₁) • (y - x) := by
    rw [sub_smul]
    abel
  refine ⟨fun t₁ t₂ hle ↦ ?_, fun {t₁ t₂} hlt ↦ ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hm := hmono (x + t₁ • (y - x)) (x + t₂ • (y - x))
      (S (x + t₁ • (y - x))) (S (x + t₂ • (y - x))) (hS _) (hS _)
    rw [hdiff t₁ t₂, inner_sub_left, real_inner_smul_right, real_inner_smul_right] at hm
    have htpos : 0 < t₂ - t₁ := sub_pos.2 hlt
    have : 0 ≤ (t₂ - t₁) * (m t₂ - m t₁) := by
      dsimp only [m]
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this htpos)
  · have htpos : 0 < t₂ - t₁ := sub_pos.2 hlt
    have hs₁ := (mem_subdifferential_coe_iff (innerₗ H) f).1
      (hS (x + t₁ • (y - x))) (x + t₂ • (y - x))
    have hs₂ := (mem_subdifferential_coe_iff (innerₗ H) f).1
      (hS (x + t₂ • (y - x))) (x + t₁ • (y - x))
    rw [hdiff t₁ t₂, innerₗ_apply_apply, real_inner_smul_left] at hs₁
    rw [real_inner_comm] at hs₁
    have hdiff_rev :
        (x + t₁ • (y - x)) - (x + t₂ • (y - x)) = (-(t₂ - t₁)) • (y - x) := by
      rw [neg_smul, ← hdiff t₁ t₂, neg_sub]
    rw [hdiff_rev, innerₗ_apply_apply, real_inner_smul_left] at hs₂
    rw [real_inner_comm] at hs₂
    refine ⟨(le_div_iff₀ htpos).2 ?_, (div_le_iff₀ htpos).2 ?_⟩
    · dsimp only [φ, m]; linarith
    · dsimp only [φ, m]; linarith

/-- Integral lower bound from the proof of `(iii) → (ii)` in Lemma 1: along the segment
`x_α = x + α • (y - x)` (`α ∈ [0, 1]`), for any subgradient selector `S`,
`⟪S x, y - x⟫ ≤ ∫ α in (0 : ℝ)..1, ⟪S (x + α • (y - x)), y - x⟫`. -/
theorem subgrad_inner_le_intervalIntegral_of_monotone {f : H → ℝ}
    (hmono : ConvexityMonotoneSubgrad f) {S : H → H}
    (hS : ∀ z, S z ∈ subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z) (x y : H) :
    ⟪S x, y - x⟫ ≤ ∫ α in (0 : ℝ)..1, ⟪S (x + α • (y - x)), y - x⟫ := by
  obtain ⟨hm_mono, _⟩ := line_secant_bounds_of_monotone_subgrad hmono hS x y
  set m : ℝ → ℝ := fun α ↦ ⟪S (x + α • (y - x)), y - x⟫
  have hint : IntervalIntegrable m volume 0 1 := hm_mono.intervalIntegrable
  have hge_m0 : ∀ α ∈ Icc (0 : ℝ) 1, m 0 ≤ m α := fun _ hα ↦ hm_mono hα.1
  have hint_ge : ∫ _ in (0 : ℝ)..1, m 0 ≤ ∫ α in (0 : ℝ)..1, m α :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hge_m0
  simpa only [m, zero_smul, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    using hint_ge

/-- **(iii) → (ii)** in Lemma 1: when `∂f(z)` is nonempty everywhere, monotonicity of the
subdifferential implies the first-order subgradient inequality. -/
theorem convexity_first_order_of_monotone_subgrad {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty)
    (hmono : ConvexityMonotoneSubgrad f) : ConvexityFirstOrder f := by
  classical
  choose S₀ hS₀ using hsub
  intro x y s_x hsx
  let S : H → H := fun z ↦ if z = x then s_x else S₀ z
  have hS : ∀ z, S z ∈ subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z := by
    intro z
    dsimp only [S]
    split_ifs with hzx
    · exact hzx ▸ hsx
    · exact hS₀ z
  have hsec01 := ((line_secant_bounds_of_monotone_subgrad hmono hS x y).2 zero_lt_one).1
  simp only [S, zero_smul, add_zero, ite_true, one_smul, add_sub_cancel, sub_zero,
    div_one] at hsec01
  linarith

/-- **(ii) → (i)** in Lemma 1: when `∂f(z)` is nonempty everywhere, the first-order subgradient
inequality implies Jensen's inequality (`ConvexOn ℝ Set.univ f`). -/
theorem convexOn_of_convexity_first_order {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty)
    (hfo : ConvexityFirstOrder f) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let xα : H := a • x + b • y
  obtain ⟨sα, hsα⟩ := hsub xα
  have hx := hfo xα x sα hsα
  have hy := hfo xα y sα hsα
  have hcomb : a • (x - xα) + b • (y - xα) = 0 := by
    calc a • (x - xα) + b • (y - xα)
        = (a • x + b • y) - (a + b) • xα := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = xα - (1 : ℝ) • xα := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hinner : a * ⟪sα, x - xα⟫ + b * ⟪sα, y - xα⟫ = 0 := by
    calc a * ⟪sα, x - xα⟫ + b * ⟪sα, y - xα⟫
        = ⟪sα, a • (x - xα) + b • (y - xα)⟫ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hsum : (a + b) * f xα = f xα := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- **Lemma 1 (Equivalence for Convexity)**: on a real inner product space `H`, for a function
`f : H → ℝ` with nonempty subdifferential everywhere, Jensen's inequality, the first-order
subgradient inequality, and monotonicity of the subdifferential are mutually equivalent. -/
theorem convexity_conditions_tfae [CompleteSpace H] {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty) :
    List.TFAE [
      ConvexOn ℝ univ f,
      ConvexityFirstOrder f,
      ConvexityMonotoneSubgrad f
    ] := by
  tfae_have 1 → 2 := convexity_first_order_of_convexOn
  tfae_have 2 → 3 := convexity_monotone_subgrad_of_first_order
  tfae_have 3 → 2 := convexity_first_order_of_monotone_subgrad hsub
  tfae_have 2 → 1 := convexOn_of_convexity_first_order hsub
  tfae_finish

end CyclicImplications

section SmoothSpecialization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Smooth specialization of **Lemma 1 (Equivalence for Convexity)**: when `f : H → ℝ` has
Fréchet derivative `innerSL ℝ (g x)` at every `x : H`, convexity on `Set.univ`, the first-order
gradient inequality, and monotonicity of `g` are equivalent without an external subdifferential
nonemptiness hypothesis. -/
theorem smooth_convexity_conditions_tfae {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    List.TFAE [
      ConvexOn ℝ univ f,
      ∀ x y : H, f x + ⟪g x, y - x⟫ ≤ f y,
      ∀ x y : H, 0 ≤ ⟪g y - g x, y - x⟫
    ] := by
  tfae_have 1 → 2 := fun hf x y ↦ by
    have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hf
    have hmem : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
      mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top _) (by simpa only [EReal.toReal_coe] using hgrad x)
        (fun v ↦ by simp [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm])
    exact convexity_first_order_of_convexOn hf x y (g x) hmem
  tfae_have 2 → 3 := fun hfo x y ↦ by
    have h₁ := hfo x y
    have h₂ := hfo y x
    have hneg : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by
      rw [← neg_sub y x, inner_neg_right]
    rw [hneg] at h₂
    rw [inner_sub_left]
    linarith
  tfae_have 3 → 2 := fun hmono x y ↦ by
    let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
    let m : ℝ → ℝ := fun t ↦ ⟪g (x + t • (y - x)), y - x⟫
    have hderiv (t : ℝ) : HasDerivAt φ (m t) t := by
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simpa [φ, m, Function.comp_def] using (hgrad (x + t • (y - x))).comp_hasDerivAt t hpath
    have hmono_d : Monotone m := by
      intro t₁ t₂ hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      have hm := hmono (x + t₁ • (y - x)) (x + t₂ • (y - x))
      have hdiff : (x + t₂ • (y - x)) - (x + t₁ • (y - x)) = (t₂ - t₁) • (y - x) := by
        rw [sub_smul]; abel
      rw [hdiff, inner_sub_left, real_inner_smul_right, real_inner_smul_right] at hm
      have htpos : 0 < t₂ - t₁ := sub_pos.2 hlt
      have : 0 ≤ (t₂ - t₁) * (m t₂ - m t₁) := by
        dsimp only [m]; linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this htpos)
    have hint_eq : ∫ t in (0 : ℝ)..1, m t = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hmono_d.intervalIntegrable
    have hint_ge : ∫ _ in (0 : ℝ)..1, m 0 ≤ ∫ t in (0 : ℝ)..1, m t :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        hmono_d.intervalIntegrable (fun _ hα ↦ hmono_d hα.1)
    simp only [φ, m, zero_smul, add_zero, one_smul, add_sub_cancel, intervalIntegral.integral_const,
      sub_zero] at hint_eq hint_ge
    linarith
  tfae_have 2 → 1 := fun hfo ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let xα : H := a • x + b • y
    have hx := hfo xα x
    have hy := hfo xα y
    have hcomb : a • (x - xα) + b • (y - xα) = 0 := by
      calc a • (x - xα) + b • (y - xα)
          = (a • x + b • y) - (a + b) • xα := by rw [add_smul, smul_sub, smul_sub]; abel
        _ = xα - (1 : ℝ) • xα := by rw [hab]
        _ = 0 := by rw [one_smul, sub_self]
    have hinner : a * ⟪g xα, x - xα⟫ + b * ⟪g xα, y - xα⟫ = 0 := by
      calc a * ⟪g xα, x - xα⟫ + b * ⟪g xα, y - xα⟫
          = ⟪g xα, a • (x - xα) + b • (y - xα)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = 0 := by rw [hcomb, inner_zero_right]
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    have hsum : (a + b) * f xα = f xα := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith
  tfae_finish

end SmoothSpecialization

section Counterexample

/-- **Counterexample for Lemma 1 without nonempty subdifferentials**: `f(x) = -x^2` on `ℝ` has
empty subdifferential everywhere, so `ConvexityFirstOrder f` and `ConvexityMonotoneSubgrad f`
hold vacuously while `¬ ConvexOn ℝ Set.univ f`. -/
theorem not_convexOn_neg_sq :
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    ConvexityFirstOrder f ∧ ConvexityMonotoneSubgrad f ∧ ¬ ConvexOn ℝ univ f := by
  intro f
  have hempty : ∀ x : ℝ, subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) x = ∅ := by
    intro x
    rw [eq_empty_iff_forall_notMem]
    intro s hs
    set t : ℝ := |s| + 2 * |x| + 1
    have ht : 0 < t := by positivity
    have hle := (mem_subdifferential_coe_iff (innerₗ ℝ) f).1 hs (x + t)
    simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, add_sub_cancel_left] at hle
    have hs_bound : -(t * |s|) ≤ t * s := by
      have h1 : |t * s| = t * |s| := by rw [abs_mul, abs_of_pos ht]
      have h2 := (abs_le.1 h1.le).1
      linarith
    have hx_bound : -(2 * |x| * t) ≤ 2 * x * t := by
      have h1 : |2 * x * t| = 2 * |x| * t := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht]
      have h2 := (abs_le.1 h1.le).1
      linarith
    nlinarith [sq_pos_of_pos ht]
  refine ⟨fun x _ s hs ↦ absurd hs (by simp [hempty x]),
    fun x _ s _ hs _ ↦ absurd hs (by simp [hempty x]), fun hconv ↦ ?_⟩
  have hmid := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num [f] at hmid

end Counterexample

end Papers.arxiv_1803_06573
