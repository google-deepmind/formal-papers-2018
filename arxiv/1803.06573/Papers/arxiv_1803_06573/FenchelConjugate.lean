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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Fenchel Conjugate Reciprocity and Differentiability

This module formalizes Section 6 (Lemma 5 and Lemma 6, *Differentiability*) of Xingyu Zhou,
*On the Fenchel Duality between Strong Convexity and Lipschitz Continuous Gradient*
(`arXiv:1803.06573v1`).

On a real Hilbert space `H`:

1. **Lemma 5**: For an arbitrary extended-real function `f : H → EReal`
   and points `x, s : H`,
   - `[1]` `f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ fenchelConjugate (innerₗ H) f s = (⟪s, x⟫ : EReal) - f x`
   - `[2]` `s ∈ subdifferential (innerₗ H) f x`
   - `[3]` `x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) f) s`
   satisfy `[1] ↔ [2] → [3]`; and when `f` is closed (`LowerSemicontinuous f`), convex
   (`Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}`), and proper (`∀ z, f z ≠ ⊥`), all three conditions
   are equivalent (`[1] ↔ [2] ↔ [3]`).
2. **Lemma 6 (*Differentiability*)**: When `f : H → ℝ` is closed (`LowerSemicontinuous f`) and
   strictly convex (`StrictConvexOn ℝ Set.univ f`), any `x ∈ ∂f*(s)` is the unique global
   maximizer of `z ↦ ⟪s, z⟫ - f z`. Moreover, wherever `z ↦ ⟪s, z⟫ - f z` admits a
   continuous maximizer selector (or at every interior point of `dom(f*)` in finite dimensions),
   `s ↦ (f*(s)).toReal` is Fréchet differentiable at `s` with gradient equal to the unique
   maximizer `argmax_z (⟪s, z⟫ - f z)`.

## Main declarations

* `Papers.arxiv_1803_06573.fenchel_young_eq_iff_mem_subdifferential`: `[1] ↔ [2]` in Lemma 5.
* `Papers.arxiv_1803_06573.mem_subdifferential_fenchelConjugate_of_mem`: `[2] → [3]` in Lemma 5.
* `Papers.arxiv_1803_06573.mem_subdifferential_of_mem_subdifferential_fenchelConjugate`:
  `[3] → [2]` in Lemma 5 for closed proper convex `f`.
* `Papers.arxiv_1803_06573.fenchel_conjugate_reciprocity_tfae` and
  `Papers.arxiv_1803_06573.fenchel_conjugate_coe_reciprocity_tfae`: full equivalence
  `[1] ↔ [2] ↔ [3]` in Lemma 5 for extended-real and real-valued functions.
* `Papers.arxiv_1803_06573.isMaxOn_sub_of_mem_subdifferential_fenchelConjugate`,
  `Papers.arxiv_1803_06573.eq_of_mem_subdifferential_fenchelConjugate_of_strictConvexOn`,
  `Papers.arxiv_1803_06573.hasGradientAt_toReal_fenchelConjugate_of_continuous_argmax`,
  `Papers.arxiv_1803_06573.differentiableAt_toReal_fenchelConjugate_of_mem_interior`: Lemma 6
  (*Differentiability*) and the `argmax` gradient identity.

## Source correspondence

* `ms.tex`, Section 6 (`Useful Results On Fenchel Conjugate`),
  Lemma 5 (lines 285–321) and Lemma 6 (*Differentiability*, lines 323–336).

## Formalization notes

* In Lemma 6 (lines 323–325), `f(x) = exp x` on `ℝ` is closed and strictly convex, yet at
  `s = 0` the supremum `sup_x (0 * x - exp x) = 0` is unattained and `s = 0` lies on the
  boundary of `dom(f*) = [0, ∞)` where `∂f*(0) = ∅`. The formalization states the `argmax`
  characterization at every subdifferentiable point `s` (and differentiability on the interior
  of `dom(f*)` or everywhere when a continuous global maximizer selector exists, such as when `f`
  is closed and strongly convex).
-/

public section

namespace Papers.arxiv_1803_06573

open InnerProductSpace Set TauCeti
open scoped RealInnerProductSpace Topology

section UsefulResults

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma flip_innerₗ_self : (innerₗ H).flip = innerₗ H := by
  ext x y; simp [innerₗ_apply_apply]

/-- **`[1] ↔ [2]` in Lemma 5**: for any `f : H → EReal` and `x, s : H`,
the Fenchel–Young equality `f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ f*(s) = ⟪s, x⟫ - f x` holds if and only if
`s ∈ ∂f(x)`. -/
theorem fenchel_young_eq_iff_mem_subdifferential (f : H → EReal) (x s : H) :
    (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        fenchelConjugate (innerₗ H) f s = (⟪s, x⟫ : EReal) - f x) ↔
      s ∈ subdifferential (innerₗ H) f x := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq]
  constructor
  · rintro ⟨hbot, htop, heq⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    rw [heq, hr, ← EReal.coe_sub, ← EReal.coe_add, add_sub_cancel, innerₗ_apply_apply,
      real_inner_comm]
  · intro hadd
    have hbot : f x ≠ ⊥ := fun hx ↦ by
      rw [hx, EReal.bot_add] at hadd
      exact EReal.coe_ne_bot _ hadd.symm
    have htop : f x ≠ ⊤ := fun hx ↦ by
      rw [hx] at hadd
      rcases eq_or_ne (fenchelConjugate (innerₗ H) f s) ⊥ with hs | hs
      · rw [hs, EReal.add_bot] at hadd
        exact EReal.coe_ne_bot _ hadd.symm
      · rw [EReal.top_add_of_ne_bot hs] at hadd
        exact EReal.coe_ne_top _ hadd.symm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    refine ⟨hbot, htop, ?_⟩
    rw [hr, innerₗ_apply_apply, real_inner_comm] at hadd
    rw [hr, ← EReal.coe_sub, EReal.coe_sub, ← hadd, EReal.add_sub_cancel_left]

/-- **`[2] → [3]` in Lemma 5**: if `s ∈ ∂f(x)`, then `x ∈ ∂f*(s)`. -/
theorem mem_subdifferential_fenchelConjugate_of_mem {f : H → EReal} {x s : H}
    (hs : s ∈ subdifferential (innerₗ H) f x) :
    x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) f) s := by
  have h := mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hs
  rwa [flip_innerₗ_self] at h

/-- **`[3] → [2]` in Lemma 5**: on a real Hilbert space `H`, if `f` is
closed (`LowerSemicontinuous f`), convex (`Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}`), and proper
(`∀ z, f z ≠ ⊥`), then `x ∈ ∂f*(s)` implies `s ∈ ∂f(x)`. -/
theorem mem_subdifferential_of_mem_subdifferential_fenchelConjugate [CompleteSpace H]
    {f : H → EReal} (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {x s : H}
    (hx : x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) f) s) :
    s ∈ subdifferential (innerₗ H) f x := by
  have hbi : fenchelConjugate (innerₗ H).flip (fenchelConjugate (innerₗ H) f) x = f x := by
    rw [flip_innerₗ_self]
    exact congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf_bot) x
  have hrec := mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := s) hbi
  rw [flip_innerₗ_self] at hrec
  exact hrec.1 hx

/-- **Lemma 5**: on a real Hilbert space `H`, for a closed proper convex
function `f : H → EReal`, the Fenchel–Young equality `[1]`, `s ∈ ∂f(x)` `[2]`, and
`x ∈ ∂f*(s)` `[3]` are mutually equivalent. -/
theorem fenchel_conjugate_reciprocity_tfae [CompleteSpace H]
    {f : H → EReal} (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) (x s : H) :
    List.TFAE [
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        fenchelConjugate (innerₗ H) f s = (⟪s, x⟫ : EReal) - f x,
      s ∈ subdifferential (innerₗ H) f x,
      x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) f) s
    ] := by
  tfae_have 1 ↔ 2 := fenchel_young_eq_iff_mem_subdifferential f x s
  tfae_have 2 → 3 := mem_subdifferential_fenchelConjugate_of_mem
  tfae_have 3 → 2 :=
    mem_subdifferential_of_mem_subdifferential_fenchelConjugate hf_conv hf_lsc hf_bot
  tfae_finish

/-- Real-valued specialization of **Lemma 5**: for a closed convex
function `f : H → ℝ` on a real Hilbert space `H`, `f*(s) = ((⟪s, x⟫ - f x : ℝ) : EReal)`,
`s ∈ ∂f(x)`, and `x ∈ ∂f*(s)` are mutually equivalent. -/
theorem fenchel_conjugate_coe_reciprocity_tfae [CompleteSpace H]
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) (hf_lsc : LowerSemicontinuous f) (x s : H) :
    List.TFAE [
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s =
        ((⟪s, x⟫ - f x : ℝ) : EReal),
      s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x,
      x ∈ subdifferential (innerₗ H)
        (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s
    ] := by
  have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hf_conv
  have hlsc : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc
      (fun _ _ h ↦ EReal.coe_le_coe_iff.2 h)
  have htfae := fenchel_conjugate_reciprocity_tfae hepi hlsc
    (fun z ↦ EReal.coe_ne_bot (f z)) x s
  tfae_have 1 ↔ 2 := by
    refine Iff.trans ?_ (htfae.out 1 2)
    simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
      EReal.coe_sub]
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_finish

end UsefulResults

section DifferentiabilityOfConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every subgradient `x ∈ ∂f*(s)` of the conjugate of a closed convex function `f : H → ℝ`
maximizes `z ↦ ⟪s, z⟫ - f z` globally on `H`. -/
theorem isMaxOn_sub_of_mem_subdifferential_fenchelConjugate
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) (hf_lsc : LowerSemicontinuous f)
    {s x : H}
    (hx : x ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s) :
    IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ x := by
  have hs : s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    ((fenchel_conjugate_coe_reciprocity_tfae hf_conv hf_lsc x s).out 3 2).1 hx
  rw [mem_subdifferential_coe_iff] at hs
  intro z _
  have hz := hs z
  simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_left] at hz ⊢
  rw [real_inner_comm s z, real_inner_comm s x] at hz
  linarith

omit [CompleteSpace H] in
/-- Conversely, any global maximizer `x` of `z ↦ ⟪s, z⟫ - f z` belongs to `∂f*(s)`. -/
theorem mem_subdifferential_fenchelConjugate_of_isMaxOn_sub
    {f : H → ℝ} {s x : H} (hmax : IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ x) :
    x ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s := by
  have hs : s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
    rw [mem_subdifferential_coe_iff]
    intro z
    have hz : ⟪s, z⟫ - f z ≤ ⟪s, x⟫ - f x := hmax (mem_univ z)
    simp only [innerₗ_apply_apply, inner_sub_left]
    rw [real_inner_comm s z, real_inner_comm s x]
    linarith
  exact mem_subdifferential_fenchelConjugate_of_mem hs

/-- **Single-valuedness of `∂f*(s)` in Lemma 6 (*Differentiability*)**: for a closed strictly
convex function `f : H → ℝ`, `∂f*(s)` contains at most one point, and any `x ∈ ∂f*(s)` is the
unique global maximizer of `z ↦ ⟪s, z⟫ - f z`. -/
theorem eq_of_mem_subdifferential_fenchelConjugate_of_strictConvexOn
    {f : H → ℝ} (hf_strict : StrictConvexOn ℝ univ f) (hf_lsc : LowerSemicontinuous f)
    {s x₁ x₂ : H}
    (hx₁ : x₁ ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s)
    (hx₂ : x₂ ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s) :
    x₁ = x₂ := by
  have hs₁ : s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₁ :=
    ((fenchel_conjugate_coe_reciprocity_tfae hf_strict.convexOn hf_lsc x₁ s).out 3 2).1 hx₁
  have hs₂ : s ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x₂ :=
    ((fenchel_conjugate_coe_reciprocity_tfae hf_strict.convexOn hf_lsc x₂ s).out 3 2).1 hx₂
  exact hf_strict.eq_of_mem_subdifferential (innerₗ H) (mem_univ x₁) (mem_univ x₂) hs₁ hs₂

/-- **Lemma 6 (*Differentiability*) on a real Hilbert space**: if `f : H → ℝ` is closed and
strictly convex and `xStar : H → H` is a continuous selector of global maximizers of
`z ↦ ⟪s, z⟫ - f z`, then `f*(s)` is finite everywhere, `s ↦ (f*(s)).toReal` is Fréchet
differentiable everywhere on `H`, and `gradient (fun y ↦ (f*(y)).toReal) s = xStar s`
(`= argmax_z (⟪s, z⟫ - f z)`). -/
theorem hasGradientAt_toReal_fenchelConjugate_of_continuous_argmax
    {f : H → ℝ} {xStar : H → H} (hx_cont : Continuous xStar)
    (hx_max : ∀ s : H, IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ (xStar s)) :
    (∀ s : H, fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤ ∧
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊥) ∧
    (∀ s : H, HasGradientAt
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      (xStar s) s) ∧
    (∀ s : H, gradient
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) s =
      xStar s) := by
  have hsub : ∀ s : H, xStar s ∈ subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) s :=
    fun s ↦ mem_subdifferential_fenchelConjugate_of_isMaxOn_sub (hx_max s)
  have hfin : ∀ s : H, fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊤ ∧
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) s ≠ ⊥ := fun s ↦
    ⟨ne_top_of_mem_subdifferential _ (hsub s), ne_bot_of_mem_subdifferential _ (hsub s)⟩
  have hgrad : ∀ s : H, HasGradientAt
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      (xStar s) s := fun s ↦
    hasGradientAt_toReal_of_continuousAt_subgradient hx_cont.continuousAt
      (Filter.Eventually.of_forall hsub)
  exact ⟨hfin, hgrad, fun s ↦ (hgrad s).gradient⟩

/-- **Lemma 6 (*Differentiability*) in finite dimensions**: for a closed strictly convex
function `f : H → ℝ` on a finite-dimensional real inner product space `H`, at every
`s ∈ interior {y | f*(y) ≠ ⊤}`, `y ↦ (f*(y)).toReal` is Fréchet differentiable at `s` and its
gradient `x = gradient (fun y ↦ (f*(y)).toReal) s` is the unique global maximizer of
`z ↦ ⟪s, z⟫ - f z`. -/
theorem differentiableAt_toReal_fenchelConjugate_of_mem_interior [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf_strict : StrictConvexOn ℝ univ f) (hf_lsc : LowerSemicontinuous f)
    {s : H}
    (hs : s ∈ interior {y : H |
      fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤}) :
    DifferentiableAt ℝ
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) s ∧
    IsMaxOn (fun z ↦ ⟪s, z⟫ - f z) univ
      (gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) s) ∧
    ∀ z : H, IsMaxOn (fun w ↦ ⟪s, w⟫ - f w) univ z →
      z = gradient (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) s := by
  let fE : H → EReal := fun z ↦ (f z : EReal)
  let fConj : H → EReal := fenchelConjugate (innerₗ H) fE
  have hconv_conj : Convex ℝ {p : H × ℝ | fConj p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ H) fE
  have hbot_conj : ∀ y : H, fConj y ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ H) (x := 0) (EReal.coe_ne_top (f 0))
  have hsub_single : (subdifferential (innerₗ H) fConj s).Subsingleton :=
    fun x₁ hx₁ x₂ hx₂ ↦
      eq_of_mem_subdifferential_fenchelConjugate_of_strictConvexOn hf_strict hf_lsc hx₁ hx₂
  have hdiff : DifferentiableAt ℝ (fun y ↦ (fConj y).toReal) s :=
    (differentiableAt_toReal_iff_subsingleton_subdifferential hconv_conj hbot_conj hs).mpr
      hsub_single
  have hgrad_mem : gradient (fun y ↦ (fConj y).toReal) s ∈ subdifferential (innerₗ H) fConj s :=
    gradient_toReal_mem_subdifferential hconv_conj hbot_conj (interior_subset hs) hdiff
  refine ⟨hdiff,
    isMaxOn_sub_of_mem_subdifferential_fenchelConjugate hf_strict.convexOn hf_lsc hgrad_mem,
    fun z hz ↦ ?_⟩
  exact eq_of_mem_subdifferential_fenchelConjugate_of_strictConvexOn hf_strict hf_lsc
    (mem_subdifferential_fenchelConjugate_of_isMaxOn_sub hz) hgrad_mem

end DifferentiabilityOfConjugate

end Papers.arxiv_1803_06573
