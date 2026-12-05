module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.Conjugate
import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Primal-Dual Proximal Point Method and Bregman Accelerated Gradient Method

Formalization of Sections 5 and 6 of Aaron Defazio, *On the Curved Geometry of Accelerated
Optimization* (`arXiv:1812.04634`, NeurIPS 2019 camera-ready), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1812_04634.IsPrimalProxPointStep`: primal proximal point subproblem
  `x = argmin_z { f(z) + (η / 2) ‖z - xPrev‖^2 }`.
- `Papers.arxiv_1812_04634.IsDualProxPointStep`: dual proximal point subproblem
  `g = argmin_w { f*(w) + (1 / (2 η)) ‖w - η xPrev‖^2 }`.
- `Papers.arxiv_1812_04634.IsPrimalDualProxPointStep`: primal-dual proximal point update
  expressing `g` via a proximal step from `gPrev` followed by `x = xPrev - (1 / η) g`.
- `Papers.arxiv_1812_04634.isPrimalProxPointStep_iff_grad`,
  `Papers.arxiv_1812_04634.isDualProxPointStep_iff_grad`,
  `Papers.arxiv_1812_04634.isPrimalProxPointStep_iff_isDualProxPointStep`, and
  `Papers.arxiv_1812_04634.isPrimalProxPointStep_iff_isPrimalDualProxPointStep`:
  first-order optimality and Fenchel-Legendre duality equivalences between the primal, dual, and
  primal-dual forms of the proximal point method.
- `Papers.arxiv_1812_04634.IsDualBregmanProxStep` and
  `Papers.arxiv_1812_04634.isDualBregmanProxStep_iff_bregmanAGM`: replacing the Euclidean dual
  penalty by the Bregman divergence `bregmanDivergence f*` yields the Bregman form of Nesterov's
  accelerated gradient method.
- `Papers.arxiv_1812_04634.bregmanAGMStep`, `Papers.arxiv_1812_04634.bregmanAGMIter`,
  `Papers.arxiv_1812_04634.bregmanAGMX`, `Papers.arxiv_1812_04634.bregmanAGMY`,
  `Papers.arxiv_1812_04634.bregmanAGMG`, and parameter definitions `bregmanAGMEta`,
  `bregmanAGMTau`, `bregmanAGMAlpha`, `proxPointEta`, `proxPointTau`, `proxPointAlpha`.
- `Papers.arxiv_1812_04634.unregularizedDualMin_iff_grad`,
  `Papers.arxiv_1812_04634.IsInertialProxPointStep`,
  `Papers.arxiv_1812_04634.isPrimalDualProxPointStep_iff_isInertialProxPointStep`,
  `Papers.arxiv_1812_04634.bregmanAGMY_alpha_zero_eq_heavyBall`,
  `Papers.arxiv_1812_04634.saddlePointAlternatingStep_eq`, and
  `Papers.arxiv_1812_04634.saddlePointDualBregman_eq_bregmanAGM_alpha_zero`:
  interpretations, inertial coordinates `z = x - (α / η) g`, specialization `α = 0` to Polyak's
  heavy ball method (`Optimization.heavyBallIter`), and saddle-point derivation.

## Source correspondence

- `curved_geom2019.tex`, Section 5 (`sec:dual-form`), Eq. (4) (`eq:prox-step`), and Eq. (5)
  (`eq:basic_dual_condition`).
- `curved_geom2019.tex`, Section 6 (`sec:prox-change-geom`), Eq. (6) (`eq:bregman-full-form`),
  Section 6.1, Section 6.2 (Eq. (7), `eq:inertial-prox-point`), and Section 6.3.

## Formalization notes

* Section 6 (lines 538–549): the literal closed-form rate parameter settings printed for Eq. (6)
  (`η = √(μ L), τ = L / η, α = τ / (1 + τ)`) and the primal-dual proximal point method
  (`η = √(μ L), τ = 1 / η, α = 1`) do not achieve the stated discrete geometric rate
  `1 - √(μ / L)` across `0 < μ ≤ L`; formal counterexamples are proved in
  `ErrataCounterexamples.lean` (`erratum_sec6_bregman_agm_rate_unit_cond`,
  `erratum_sec6_bregman_agm_rate_asymptotic`), while the exact Nesterov-equivalent parameter family
  (`η = L θ, τ = (1 - θ) / θ, α = 1 - θ`) is proved in `Reformulations.lean`. See `README.md`
  (`## Formalization Notes`).
* Section 6.3 (line 594): the intermediate display for `α = 0` carries an index shift in
  `f'(y^{k-1})` and `x^k` that cancels in the immediately following elimination, yielding the exact
  heavy ball recurrence formalized in `bregmanAGMY_alpha_zero_eq_heavyBall`.
-/

@[expose] public section

namespace Papers.arxiv_1812_04634

open Set
open scoped InnerProductSpace

/-! ### Private calculus and convex optimization helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_add {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun z ↦ f₁ z + f₂ z) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact h₁.hasFDerivAt.add h₂.hasFDerivAt

private lemma hasGradientAt_sub {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun z ↦ f₁ z - f₂ z) (g₁ - g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact h₁.hasFDerivAt.sub h₂.hasFDerivAt

private lemma hasGradientAt_const_mul (c : ℝ) {f : E → ℝ} {g x : E}
    (h : HasGradientAt f g x) :
    HasGradientAt (fun z ↦ c * f z) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact h.hasFDerivAt.const_mul c

private lemma hasGradientAt_add_const {f : E → ℝ} {g x : E}
    (h : HasGradientAt f g x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z + c) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact h.hasFDerivAt.add_const c

omit [CompleteSpace E] in
private lemma convexOn_half_mul_norm_sq_sub (c : ℝ) (hc : 0 ≤ c) (a : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ c * ‖z - a‖ ^ 2) := by
  have hsc : StrongConvexOn Set.univ 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    Optimization.strongConvexOn_half_norm_sq convex_univ
  have hconv0 : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    hsc.convexOn (fun _ ↦ by positivity)
  have hconv_shift : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    dsimp only
    have hlin : (u • x + v • y) - a = u • (x - a) + v • (y - a) := by
      calc
        (u • x + v • y) - a = (u • x + v • y) - (u + v) • a := by rw [huv, one_smul]
        _ = u • (x - a) + v • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin]
    exact hconv0.2 (mem_univ (x - a)) (mem_univ (y - a)) hu hv huv
  have hmul : ConvexOn ℝ Set.univ (fun z : E ↦ (2 * c) * ((1 / 2 : ℝ) * ‖z - a‖ ^ 2)) :=
    hconv_shift.smul (by positivity)
  convert hmul using 2 with z
  ring

private lemma hasGradientAt_half_mul_norm_sq_sub (c : ℝ) (a x : E) :
    HasGradientAt (fun z : E ↦ c * ‖z - a‖ ^ 2) ((2 * c) • (x - a)) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hnorm_fd : HasFDerivAt (fun z : E ↦ ‖z - a‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hsub.norm_sq
  have hnorm : HasGradientAt (fun z : E ↦ ‖z - a‖ ^ 2) ((2 : ℝ) • (x - a)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hnorm_fd using 1
    ext v
    simp [two_smul]
  convert hasGradientAt_const_mul c hnorm using 1
  rw [smul_smul, mul_comm]

private lemma hasGradientAt_inner_right (v x : E) :
    HasGradientAt (fun z : E ↦ ⟪z, v⟫_ℝ) v x := by
  have h : (fun z : E ↦ ⟪z, v⟫_ℝ) = innerSL ℝ v := by
    ext z
    exact (real_inner_comm z v).symm
  rw [h, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ v).hasFDerivAt

omit [CompleteSpace E] in
private lemma convexOn_sub_inner_right {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (v : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ f z - ⟪z, v⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have hlin : ⟪a • x + b • y, v⟫_ℝ = a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  simp only [smul_eq_mul] at hconv ⊢
  linarith

private lemma isMinOn_univ_iff_hasGradientAt_eq_zero {φ : E → ℝ} {g x : E}
    (hφ : ConvexOn ℝ Set.univ φ) (hg : HasGradientAt φ g x) :
    IsMinOn φ Set.univ x ↔ g = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin φ x := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
    have hf0 : InnerProductSpace.toDual ℝ E g = 0 := hloc.hasFDerivAt_eq_zero hg.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ E).injective (hf0.trans (map_zero _).symm)
  · intro hg0 y _
    change φ x ≤ φ y
    have hbreg : 0 ≤ bregmanDivergence φ y x := by
      have hsc : StrongConvexOn Set.univ 0 φ := strongConvexOn_zero.mpr hφ
      have h := Optimization.bregmanDivergence_ge_half_mul_norm_sq hsc (mem_univ y) (mem_univ x)
        hg.differentiableAt
      simp only [zero_div, zero_mul] at h
      exact h
    rw [hg.hasFDerivAt.bregmanDivergence_eq] at hbreg
    simp only [hg0, map_zero, zero_apply, sub_zero] at hbreg
    linarith

end Helpers

/-! ### Section 5: Primal-Dual Form of the Proximal Point Method -/

section PrimalDualProxPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Primal proximal point step**: `x` minimizes `z ↦ f z + (η / 2) * ‖z - xPrev‖ ^ 2` over `E`
for inverse step size `η > 0`. -/
def IsPrimalProxPointStep (f : E → ℝ) (η : ℝ) (xPrev x : E) : Prop :=
  IsMinOn (fun z ↦ f z + (η / 2) * ‖z - xPrev‖ ^ 2) Set.univ x

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `IsPrimalProxPointStep`. -/
theorem isPrimalProxPointStep_def (f : E → ℝ) (η : ℝ) (xPrev x : E) :
    IsPrimalProxPointStep f η xPrev x =
      IsMinOn (fun z ↦ f z + (η / 2) * ‖z - xPrev‖ ^ 2) Set.univ x :=
  rfl

/-- **Dual proximal point step**: `g` minimizes `w ↦ fStar w + (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2`
over `E`. -/
def IsDualProxPointStep (fStar : E → ℝ) (η : ℝ) (xPrev g : E) : Prop :=
  IsMinOn (fun w ↦ fStar w + (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2) Set.univ g

/-- Definitional unfolding of `IsDualProxPointStep`. -/
theorem isDualProxPointStep_def (fStar : E → ℝ) (η : ℝ) (xPrev g : E) :
    IsDualProxPointStep fStar η xPrev g =
      IsMinOn (fun w ↦ fStar w + (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2) Set.univ g :=
  rfl

/-- **Primal-dual proximal point step**: `g` minimizes
`w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2` and
`x = xPrev - (1 / η) • g`. -/
def IsPrimalDualProxPointStep (fStar : E → ℝ) (η : ℝ) (xPrev gPrev g x : E) : Prop :=
  IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
    (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) Set.univ g ∧
  x = xPrev - (1 / η) • g

/-- Definitional unfolding of `IsPrimalDualProxPointStep`. -/
theorem isPrimalDualProxPointStep_def (fStar : E → ℝ) (η : ℝ) (xPrev gPrev g x : E) :
    IsPrimalDualProxPointStep fStar η xPrev gPrev g x =
      (IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
        (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) Set.univ g ∧
      x = xPrev - (1 / η) • g) :=
  rfl

/-- **Primal proximal point optimality condition**: for convex `f` differentiable at `x` and
`0 < η`, `IsPrimalProxPointStep f η xPrev x` holds if and only if
`x = xPrev - (1 / η) • gradient f x`. -/
theorem isPrimalProxPointStep_iff_grad [CompleteSpace E] {f : E → ℝ} {η : ℝ} {xPrev x : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : DifferentiableAt ℝ f x) (hη : 0 < η) :
    IsPrimalProxPointStep f η xPrev x ↔ x = xPrev - (1 / η) • gradient f x := by
  have hobj_conv : ConvexOn ℝ Set.univ (fun z ↦ f z + (η / 2) * ‖z - xPrev‖ ^ 2) :=
    hf_conv.add (convexOn_half_mul_norm_sq_sub (η / 2) (by positivity) xPrev)
  have hquad : HasGradientAt (fun z ↦ (η / 2) * ‖z - xPrev‖ ^ 2) (η • (x - xPrev)) x := by
    convert hasGradientAt_half_mul_norm_sq_sub (η / 2) xPrev x using 1
    rw [mul_div_cancel₀ _ two_ne_zero]
  have hobj_grad : HasGradientAt (fun z ↦ f z + (η / 2) * ‖z - xPrev‖ ^ 2)
      (gradient f x + η • (x - xPrev)) x :=
    hasGradientAt_add hf_diff.hasGradientAt hquad
  rw [isPrimalProxPointStep_def, isMinOn_univ_iff_hasGradientAt_eq_zero hobj_conv hobj_grad]
  constructor
  · intro h0
    have h1 : η • (x - xPrev) = -gradient f x := eq_neg_of_add_eq_zero_right h0
    have h2 : x - xPrev = -((1 / η) • gradient f x) := by
      calc
        x - xPrev = (1 / η) • (η • (x - xPrev)) := by
          rw [smul_smul, one_div_mul_cancel hη.ne', one_smul]
        _ = (1 / η) • (-gradient f x) := by rw [h1]
        _ = -((1 / η) • gradient f x) := smul_neg _ _
    exact sub_eq_iff_eq_add'.mp h2 |>.trans (sub_eq_add_neg _ _).symm
  · intro hx
    have hsub : x - xPrev = -((1 / η) • gradient f x) := by
      conv_lhs => rw [hx]
      abel
    rw [hsub, smul_neg, smul_smul, mul_one_div_cancel hη.ne', one_smul, add_neg_cancel]

/-- **Dual proximal point optimality condition**: for convex `fStar` differentiable at `g` and
`0 < η`, `IsDualProxPointStep fStar η xPrev g` holds if and only if
`gradient fStar g + (1 / η) • g = xPrev`. -/
theorem isDualProxPointStep_iff_grad [CompleteSpace E] {fStar : E → ℝ} {η : ℝ} {xPrev g : E}
    (hfStar_conv : ConvexOn ℝ Set.univ fStar) (hfStar_diff : DifferentiableAt ℝ fStar g)
    (hη : 0 < η) :
    IsDualProxPointStep fStar η xPrev g ↔ gradient fStar g + (1 / η) • g = xPrev := by
  have hobj_conv : ConvexOn ℝ Set.univ (fun w ↦ fStar w + (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2) :=
    hfStar_conv.add (convexOn_half_mul_norm_sq_sub (1 / (2 * η)) (by positivity) (η • xPrev))
  have hc : 2 * (1 / (2 * η)) = 1 / η := by
    field_simp [hη.ne']
  have hquad : HasGradientAt (fun w ↦ (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2)
      ((1 / η) • (g - η • xPrev)) g := by
    convert hasGradientAt_half_mul_norm_sq_sub (1 / (2 * η)) (η • xPrev) g using 1
    rw [hc]
  have hobj_grad : HasGradientAt (fun w ↦ fStar w + (1 / (2 * η)) * ‖w - η • xPrev‖ ^ 2)
      (gradient fStar g + (1 / η) • (g - η • xPrev)) g :=
    hasGradientAt_add hfStar_diff.hasGradientAt hquad
  rw [isDualProxPointStep_def, isMinOn_univ_iff_hasGradientAt_eq_zero hobj_conv hobj_grad]
  have hlin : gradient fStar g + (1 / η) • (g - η • xPrev) =
      (gradient fStar g + (1 / η) • g) - xPrev := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hη.ne', one_smul]
    abel
  rw [hlin, sub_eq_zero]

/-- **Primal-dual equivalence for the proximal point method**: for a convex potential `f` and its
Fenchel conjugate `fStar` with `g = gradient f x` and `0 < η`, the primal proximal point step at
`x` is equivalent to the dual proximal point step at `g`. -/
theorem isPrimalProxPointStep_iff_isDualProxPointStep [CompleteSpace E] {f fStar : E → ℝ}
    {η : ℝ} {xPrev x g : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : DifferentiableAt ℝ f x) (hfStar_diff : DifferentiableAt ℝ fStar g)
    (hη : 0 < η) (hg : g = gradient f x) :
    IsPrimalProxPointStep f η xPrev x ↔ IsDualProxPointStep fStar η xPrev g := by
  have hinv : gradient fStar g = x := by
    rw [hg]
    exact TauCeti.gradient_fenchelConjugate_comp_gradient hf_conv hfStar hf_diff
      (hg ▸ hfStar_diff)
  rw [isPrimalProxPointStep_iff_grad hf_conv hf_diff hη,
    isDualProxPointStep_iff_grad hfStar_conv hfStar_diff hη, ← hg, hinv]
  constructor
  · intro hx
    rw [hx]
    abel
  · intro hsum
    calc
      x = (x + (1 / η) • g) - (1 / η) • g := by abel
      _ = xPrev - (1 / η) • g := by rw [hsum]

/-- **Three-way equivalence of primal and primal-dual proximal point updates**: for a convex
potential `f` and its Fenchel conjugate `fStar` with `g = gradient f x`, `0 < η`, and any previous
dual iterate `gPrev`, `IsPrimalProxPointStep f η xPrev x` holds if and only if
`IsPrimalDualProxPointStep fStar η xPrev gPrev g x`. -/
theorem isPrimalProxPointStep_iff_isPrimalDualProxPointStep [CompleteSpace E] {f fStar : E → ℝ}
    {η : ℝ} {xPrev gPrev g x : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : DifferentiableAt ℝ f x) (hfStar_diff : DifferentiableAt ℝ fStar g)
    (hη : 0 < η) (hg : g = gradient f x) :
    IsPrimalProxPointStep f η xPrev x ↔ IsPrimalDualProxPointStep fStar η xPrev gPrev g x := by
  have hobj_conv : ConvexOn ℝ Set.univ
      (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) :=
    (convexOn_sub_inner_right hfStar_conv (xPrev - (1 / η) • gPrev)).add
      (convexOn_half_mul_norm_sq_sub (1 / (2 * η)) (by positivity) gPrev)
  have hc : 2 * (1 / (2 * η)) = 1 / η := by
    field_simp [hη.ne']
  have hquad : HasGradientAt (fun w ↦ (1 / (2 * η)) * ‖w - gPrev‖ ^ 2)
      ((1 / η) • (g - gPrev)) g := by
    convert hasGradientAt_half_mul_norm_sq_sub (1 / (2 * η)) gPrev g using 1
    rw [hc]
  have hobj_grad : HasGradientAt
      (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2)
      (gradient fStar g + (1 / η) • g - xPrev) g := by
    have h1 := hasGradientAt_add (hasGradientAt_sub hfStar_diff.hasGradientAt
      (hasGradientAt_inner_right (xPrev - (1 / η) • gPrev) g)) hquad
    convert h1 using 1
    rw [smul_sub]
    abel
  have hmin_iff : IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
      (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) Set.univ g ↔ IsDualProxPointStep fStar η xPrev g := by
    rw [isMinOn_univ_iff_hasGradientAt_eq_zero hobj_conv hobj_grad, sub_eq_zero,
      isDualProxPointStep_iff_grad hfStar_conv hfStar_diff hη]
  rw [isPrimalDualProxPointStep_def, hmin_iff,
    ← isPrimalProxPointStep_iff_isDualProxPointStep hf_conv hfStar_conv hfStar hf_diff hfStar_diff
      hη hg]
  constructor
  · intro hprimal
    refine ⟨hprimal, ?_⟩
    rw [isPrimalProxPointStep_iff_grad hf_conv hf_diff hη, ← hg] at hprimal
    exact hprimal
  · exact fun h ↦ h.1

end PrimalDualProxPoint

/-! ### Section 6: Acceleration as a Change of Geometry & Bregman AGM -/

section BregmanAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Dual Bregman proximal step**: replacing the Euclidean quadratic penalty in the primal-dual
proximal point subproblem by `τ * bregmanDivergence fStar w gPrev`. -/
def IsDualBregmanProxStep (fStar : E → ℝ) (η τ : ℝ) (xPrev gPrev g : E) : Prop :=
  IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
    τ * bregmanDivergence fStar w gPrev) Set.univ g

/-- Definitional unfolding of `IsDualBregmanProxStep`. -/
theorem isDualBregmanProxStep_def (fStar : E → ℝ) (η τ : ℝ) (xPrev gPrev g : E) :
    IsDualBregmanProxStep fStar η τ xPrev gPrev g =
      IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
        τ * bregmanDivergence fStar w gPrev) Set.univ g :=
  rfl

/-- **Dual Bregman proximal step equals Bregman AGM (`α = 1`)**: for a lower semicontinuous convex
potential `f` and its Fenchel conjugate `fStar` with `0 < τ` and `yPrev = gradient fStar gPrev`,
`g` solves `IsDualBregmanProxStep fStar η τ xPrev gPrev g` if and only if `g = gradient f y`
(and equivalently `gradient fStar g = y`) where
`y = (1 / (1 + τ)) • (xPrev - (1 / η) • gPrev + τ • yPrev)`. -/
theorem isDualBregmanProxStep_iff_bregmanAGM [CompleteSpace E] {f fStar : E → ℝ}
    {η τ : ℝ} {xPrev gPrev g : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : Differentiable ℝ f) (hfStar_diff : Differentiable ℝ fStar)
    (hτ : 0 < τ) :
    let yPrev := gradient fStar gPrev
    let y := (1 / (1 + τ)) • (xPrev - (1 / η) • gPrev + τ • yPrev)
    IsDualBregmanProxStep fStar η τ xPrev gPrev g ↔ g = gradient f y ∧ gradient fStar g = y := by
  intro yPrev y
  have h1τ : 0 < 1 + τ := by linarith
  have hbreg_eq : ∀ w : E, bregmanDivergence fStar w gPrev =
      fStar w - fStar gPrev - ⟪w - gPrev, yPrev⟫_ℝ := by
    intro w
    rw [(hfStar_diff gPrev).hasGradientAt.hasFDerivAt.bregmanDivergence_eq]
    simp only [InnerProductSpace.toDual_apply_apply, yPrev]
    rw [real_inner_comm (gradient fStar gPrev) (w - gPrev)]
  have hbreg_conv : ConvexOn ℝ Set.univ (fun w ↦ bregmanDivergence fStar w gPrev) := by
    have hlin : (fun w ↦ bregmanDivergence fStar w gPrev) =
        fun w ↦ (fStar w - ⟪w, yPrev⟫_ℝ) + (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      ext w
      rw [hbreg_eq w, inner_sub_left]
      ring
    rw [hlin]
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    have h2 := (convexOn_sub_inner_right hfStar_conv yPrev).2 (mem_univ x) (mem_univ z) ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    have hc : ⟪gPrev, yPrev⟫_ℝ - fStar gPrev =
        a * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) + b * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      calc
        ⟪gPrev, yPrev⟫_ℝ - fStar gPrev = (a + b) * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
          rw [hab, one_mul]
        _ = a * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) + b * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
          ring
    linarith
  have hobj_conv : ConvexOn ℝ Set.univ (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
      τ * bregmanDivergence fStar w gPrev) :=
    (convexOn_sub_inner_right hfStar_conv (xPrev - (1 / η) • gPrev)).add (hbreg_conv.smul hτ.le)
  have hbreg_grad : HasGradientAt (fun w ↦ bregmanDivergence fStar w gPrev)
      (gradient fStar g - yPrev) g := by
    have hlin : (fun w ↦ bregmanDivergence fStar w gPrev) =
        fun w ↦ (fStar w - ⟪w, yPrev⟫_ℝ) + (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      ext w
      rw [hbreg_eq w, inner_sub_left]
      ring
    rw [hlin]
    exact hasGradientAt_add_const
      (hasGradientAt_sub (hfStar_diff g).hasGradientAt (hasGradientAt_inner_right yPrev g)) _
  have hobj_grad : HasGradientAt (fun w ↦ fStar w - ⟪w, xPrev - (1 / η) • gPrev⟫_ℝ +
      τ * bregmanDivergence fStar w gPrev)
      ((1 + τ) • gradient fStar g - (xPrev - (1 / η) • gPrev + τ • yPrev)) g := by
    have h1 := hasGradientAt_add (hasGradientAt_sub (hfStar_diff g).hasGradientAt
      (hasGradientAt_inner_right (xPrev - (1 / η) • gPrev) g))
      (hasGradientAt_const_mul τ hbreg_grad)
    convert h1 using 1
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [isDualBregmanProxStep_def, isMinOn_univ_iff_hasGradientAt_eq_zero hobj_conv hobj_grad,
    sub_eq_zero]
  have hgrad_iff : (1 + τ) • gradient fStar g = xPrev - (1 / η) • gPrev + τ • yPrev ↔
      gradient fStar g = y := by
    constructor
    · intro h
      calc
        gradient fStar g = (1 / (1 + τ)) • ((1 + τ) • gradient fStar g) := by
          rw [smul_smul, one_div_mul_cancel h1τ.ne', one_smul]
        _ = y := by rw [h]
    · intro h
      rw [h]
      simp only [y]
      rw [smul_smul, mul_one_div_cancel h1τ.ne', one_smul]
  rw [hgrad_iff]
  constructor
  · intro hy
    refine ⟨?_, hy⟩
    rw [← hy]
    exact (TauCeti.gradient_comp_gradient_fenchelConjugate hf_conv hf_lsc hfStar
      (hfStar_diff g) (hf_diff (gradient fStar g))).symm
  · exact fun h ↦ h.2

/-- **Dual strong convexity modulus `1 / L` of `f*`**: when `f` is `L`-smooth with respect to
`norm` (`0 < L`) and `fStar` is its Fenchel conjugate, `fStar` is `(1 / L)`-strongly convex on
`Set.univ`. -/
theorem isStronglyConvexWrt_fenchelConjugate_inv_L {f fStar : E → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : TauCeti.IsSmoothWrt Set.univ norm L f)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ) :
    TauCeti.IsStronglyConvexWrt Set.univ norm (1 / L) fStar :=
  TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt convex_univ
    TauCeti.isDualNormPair_norm hL hf (fun y _ ↦ hfStar y)

/-- **Curvature scaling comparison (`1 / L` vs `1`)**: for `L`-smooth `f` (`0 < L`), its Fenchel
conjugate `fStar` satisfies `StrongConvexOn Set.univ (1 / L) fStar` while the Euclidean generator
`z ↦ (1 / 2) * ‖z‖ ^ 2` satisfies `StrongConvexOn Set.univ 1 _`, matching the `L`-rescaling
`bregmanAGMTau μ L = L * proxPointTau μ L`. -/
theorem strongConvexOn_fenchelConjugate_inv_L {f fStar : E → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : TauCeti.IsSmoothWrt Set.univ norm L f)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ) :
    StrongConvexOn Set.univ (1 / L) fStar ∧
      StrongConvexOn Set.univ 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
  ⟨TauCeti.isStronglyConvexWrt_norm_iff.mp
    (isStronglyConvexWrt_fenchelConjugate_inv_L hL hf hfStar),
    Optimization.strongConvexOn_half_norm_sq convex_univ⟩

end BregmanAcceleration

/-! ### Bregman Form of the Accelerated Gradient Method and Parameter Settings -/

section BregmanAGMIteration

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of the **Bregman form of the accelerated gradient method**, updating
`(xPrev, yPrev)` to `(x, y)` via `gPrev = gradF yPrev`,
`y = (1 / (1 + τ)) • (xPrev - (α / η) • gPrev + τ • yPrev)`, `g = gradF y`, and
`x = xPrev - (1 / η) • g`. -/
noncomputable def bregmanAGMStep (gradF : E → E) (η τ α : ℝ) (s : E × E) : E × E :=
  let xPrev := s.1
  let yPrev := s.2
  let gPrev := gradF yPrev
  let y := (1 / (1 + τ)) • (xPrev - (α / η) • gPrev + τ • yPrev)
  let g := gradF y
  let x := xPrev - (1 / η) • g
  (x, y)

/-- Definitional unfolding of `bregmanAGMStep`. -/
theorem bregmanAGMStep_def (gradF : E → E) (η τ α : ℝ) (xPrev yPrev : E) :
    bregmanAGMStep gradF η τ α (xPrev, yPrev) =
      let gPrev := gradF yPrev
      let y := (1 / (1 + τ)) • (xPrev - (α / η) • gPrev + τ • yPrev)
      let g := gradF y
      (xPrev - (1 / η) • g, y) :=
  rfl

/-- State pair `(x_k, y_k)` generated by `k` steps of `bregmanAGMStep` from `s₀ = (x₀, y₀)`. -/
noncomputable def bregmanAGMIter (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) : E × E :=
  (bregmanAGMStep gradF η τ α)^[k] s₀

/-- Definitional unfolding of `bregmanAGMIter`. -/
theorem bregmanAGMIter_def (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMIter gradF η τ α s₀ k = (bregmanAGMStep gradF η τ α)^[k] s₀ :=
  rfl

/-- Primal sequence `x_k` of the Bregman accelerated gradient method. -/
noncomputable def bregmanAGMX (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (bregmanAGMIter gradF η τ α s₀ k).1

/-- Definitional unfolding of `bregmanAGMX`. -/
theorem bregmanAGMX_def (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMX gradF η τ α s₀ k = (bregmanAGMIter gradF η τ α s₀ k).1 :=
  rfl

/-- Extrapolated sequence `y_k` of the Bregman accelerated gradient method. -/
noncomputable def bregmanAGMY (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (bregmanAGMIter gradF η τ α s₀ k).2

/-- Definitional unfolding of `bregmanAGMY`. -/
theorem bregmanAGMY_def (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMY gradF η τ α s₀ k = (bregmanAGMIter gradF η τ α s₀ k).2 :=
  rfl

/-- Dual gradient sequence `g_k = gradF y_k` of the Bregman accelerated gradient method. -/
noncomputable def bregmanAGMG (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  gradF (bregmanAGMY gradF η τ α s₀ k)

/-- Definitional unfolding of `bregmanAGMG`. -/
theorem bregmanAGMG_def (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMG gradF η τ α s₀ k = gradF (bregmanAGMY gradF η τ α s₀ k) :=
  rfl

/-- Base case `k = 0` of `bregmanAGMIter`. -/
@[simp, grind =]
theorem bregmanAGMIter_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) :
    bregmanAGMIter gradF η τ α s₀ 0 = s₀ :=
  rfl

/-- Inductive step `k + 1` of `bregmanAGMIter`. -/
theorem bregmanAGMIter_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMIter gradF η τ α s₀ (k + 1) =
      bregmanAGMStep gradF η τ α (bregmanAGMIter gradF η τ α s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `bregmanAGMX`. -/
@[simp, grind =]
theorem bregmanAGMX_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) :
    bregmanAGMX gradF η τ α s₀ 0 = s₀.1 :=
  rfl

/-- Base case `k = 0` of `bregmanAGMY`. -/
@[simp, grind =]
theorem bregmanAGMY_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) :
    bregmanAGMY gradF η τ α s₀ 0 = s₀.2 :=
  rfl

/-- Step recurrence for `bregmanAGMY` at `k + 1`. -/
theorem bregmanAGMY_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMY gradF η τ α s₀ (k + 1) =
      (1 / (1 + τ)) • (bregmanAGMX gradF η τ α s₀ k -
        (α / η) • bregmanAGMG gradF η τ α s₀ k + τ • bregmanAGMY gradF η τ α s₀ k) := by
  simp only [bregmanAGMY, bregmanAGMX, bregmanAGMG, bregmanAGMIter_succ, bregmanAGMStep]

/-- Step recurrence for `bregmanAGMG` at `k + 1`. -/
theorem bregmanAGMG_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMG gradF η τ α s₀ (k + 1) = gradF (bregmanAGMY gradF η τ α s₀ (k + 1)) :=
  rfl

/-- Step recurrence for `bregmanAGMX` at `k + 1`. -/
theorem bregmanAGMX_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E) (k : ℕ) :
    bregmanAGMX gradF η τ α s₀ (k + 1) =
      bregmanAGMX gradF η τ α s₀ k - (1 / η) • bregmanAGMG gradF η τ α s₀ (k + 1) := by
  simp only [bregmanAGMX, bregmanAGMG, bregmanAGMY, bregmanAGMIter_succ, bregmanAGMStep]

end BregmanAGMIteration

section BregmanAGMStepBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Step characterization of dual Bregman proximal updates as Bregman AGM (`α = 1`)**: under
Fenchel conjugacy with `0 < τ` and `yPrev = gradient fStar gPrev`, a dual-primal update
`IsDualBregmanProxStep fStar η τ xPrev gPrev g ∧ x = xPrev - (1 / η) • g` holds if and only if
`(x, y) = bregmanAGMStep (gradient f) η τ 1 (xPrev, yPrev)` and `g = gradient f y` for
`y = (1 / (1 + τ)) • (xPrev - (1 / η) • gPrev + τ • yPrev)`. -/
theorem isDualBregmanProxStep_eq_bregmanAGMStep {f fStar : E → ℝ}
    {η τ : ℝ} {xPrev gPrev g x : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : Differentiable ℝ f) (hfStar_diff : Differentiable ℝ fStar)
    (hτ : 0 < τ) :
    let yPrev := gradient fStar gPrev
    let y := (1 / (1 + τ)) • (xPrev - (1 / η) • gPrev + τ • yPrev)
    (IsDualBregmanProxStep fStar η τ xPrev gPrev g ∧ x = xPrev - (1 / η) • g) ↔
      ((x, y) = bregmanAGMStep (gradient f) η τ 1 (xPrev, yPrev) ∧ g = gradient f y) := by
  intro yPrev y
  have hgPrev : gradient f yPrev = gPrev :=
    TauCeti.gradient_comp_gradient_fenchelConjugate hf_conv hf_lsc hfStar
      (hfStar_diff gPrev) (hf_diff yPrev)
  have hstep : bregmanAGMStep (gradient f) η τ 1 (xPrev, yPrev) =
      (xPrev - (1 / η) • gradient f y, y) := by
    simp only [bregmanAGMStep, hgPrev, y]
  have hiff := isDualBregmanProxStep_iff_bregmanAGM (η := η) (xPrev := xPrev)
    (gPrev := gPrev) (g := g) hf_conv hf_lsc hfStar_conv hfStar hf_diff hfStar_diff hτ
  dsimp only at hiff
  rw [hiff, hstep, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hg, _⟩, hx⟩
    exact ⟨⟨by rw [hx, hg], rfl⟩, hg⟩
  · rintro ⟨⟨hx, _⟩, hg⟩
    refine ⟨⟨hg, ?_⟩, by rw [hx, hg]⟩
    rw [hg]
    exact TauCeti.gradient_fenchelConjugate_comp_gradient hf_conv hfStar (hf_diff y)
      (hg ▸ hfStar_diff g)

end BregmanAGMStepBridge

/-! ### Standard Strongly Convex / Smooth Parameter Choices -/

section Parameters

/-- Inverse step size `η = √(μ * L)` for `μ`-strongly convex and `L`-smooth objectives. -/
noncomputable def bregmanAGMEta (μ L : ℝ) : ℝ :=
  Real.sqrt (μ * L)

/-- Bregman penalty parameter `τ = L / √(μ * L)` for the Bregman accelerated gradient method. -/
noncomputable def bregmanAGMTau (μ L : ℝ) : ℝ :=
  L / bregmanAGMEta μ L

/-- Extrapolation weight `α = τ / (1 + τ)` for the Bregman accelerated gradient method. -/
noncomputable def bregmanAGMAlpha (μ L : ℝ) : ℝ :=
  bregmanAGMTau μ L / (1 + bregmanAGMTau μ L)

/-- Inverse step size `η = √(μ * L)` for the primal-dual proximal point method. -/
noncomputable def proxPointEta (μ L : ℝ) : ℝ :=
  Real.sqrt (μ * L)

/-- Penalty parameter `τ = 1 / √(μ * L)` for the primal-dual proximal point method. -/
noncomputable def proxPointTau (μ L : ℝ) : ℝ :=
  1 / proxPointEta μ L

/-- Extrapolation weight `α = 1` for the primal-dual proximal point method. -/
def proxPointAlpha : ℝ :=
  1

/-- Positivity of `bregmanAGMEta μ L` for `0 < μ` and `0 < L`. -/
theorem bregmanAGMEta_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < bregmanAGMEta μ L :=
  Real.sqrt_pos.mpr (mul_pos hμ hL)

/-- Positivity of `bregmanAGMTau μ L` for `0 < μ` and `0 < L`. -/
theorem bregmanAGMTau_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < bregmanAGMTau μ L :=
  div_pos hL (bregmanAGMEta_pos hμ hL)

/-- Positivity of `bregmanAGMAlpha μ L` for `0 < μ` and `0 < L`. -/
theorem bregmanAGMAlpha_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < bregmanAGMAlpha μ L := by
  have hτ : 0 < bregmanAGMTau μ L := bregmanAGMTau_pos hμ hL
  exact div_pos hτ (by linarith)

/-- Strict upper bound `bregmanAGMAlpha μ L < 1` for `0 < μ` and `0 < L`. -/
theorem bregmanAGMAlpha_lt_one {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    bregmanAGMAlpha μ L < 1 := by
  have hτ : 0 < bregmanAGMTau μ L := bregmanAGMTau_pos hμ hL
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Algebraic complement identity `1 - τ / (1 + τ) = 1 / (1 + τ)` whenever `1 + τ ≠ 0`. -/
theorem one_sub_div_one_add {τ : ℝ} (hτ : 1 + τ ≠ 0) :
    1 - τ / (1 + τ) = 1 / (1 + τ) := by
  field_simp [hτ]
  ring

/-- Complement identity `1 - bregmanAGMAlpha μ L = 1 / (1 + bregmanAGMTau μ L)` for `0 < μ`,
`0 < L`. -/
theorem one_sub_bregmanAGMAlpha {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    1 - bregmanAGMAlpha μ L = 1 / (1 + bregmanAGMTau μ L) := by
  have hτ : 0 < bregmanAGMTau μ L := bregmanAGMTau_pos hμ hL
  exact one_sub_div_one_add (by linarith)

/-- Rescaling relation `bregmanAGMTau μ L = L * proxPointTau μ L` reflecting the curvature scaling
`1 / L` of `f*` versus `1` of `(1 / 2) * ‖·‖ ^ 2`. -/
theorem bregmanAGMTau_eq_mul_proxPointTau (μ L : ℝ) :
    bregmanAGMTau μ L = L * proxPointTau μ L := by
  simp only [bregmanAGMTau, proxPointTau, bregmanAGMEta, proxPointEta, mul_one_div]

/-- Closed-form expression `bregmanAGMTau μ L = √(L / μ)` for `0 < μ` and `0 < L`. -/
theorem bregmanAGMTau_eq_sqrt_div {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    bregmanAGMTau μ L = Real.sqrt (L / μ) := by
  simp only [bregmanAGMTau, bregmanAGMEta]
  have h1 : Real.sqrt (μ * L) = Real.sqrt μ * Real.sqrt L := Real.sqrt_mul hμ.le L
  have h2 : Real.sqrt (L / μ) = Real.sqrt L / Real.sqrt μ := Real.sqrt_div hL.le μ
  have hLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have hL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [h1, h2]
  calc
    L / (Real.sqrt μ * Real.sqrt L) =
        (Real.sqrt L * Real.sqrt L) / (Real.sqrt μ * Real.sqrt L) := by rw [hLsq]
    _ = Real.sqrt L / Real.sqrt μ := mul_div_mul_right _ _ hL_ne

end Parameters

/-! ### Sections 6.1–6.3: Interpretations, Inertial Form, Heavy Ball & Saddle-Point Methods -/

section InterpretationsAndHeavyBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Section 6.1 (Unregularized dual minimization)**: for convex `fStar` differentiable at `g`,
`g` minimizes `w ↦ fStar w - ⟪w, xPrev - (α / η) • gPrev⟫_ℝ` if and only if
`gradient fStar g = xPrev - (α / η) • gPrev`. -/
theorem unregularizedDualMin_iff_grad [CompleteSpace E] {fStar : E → ℝ} {η α : ℝ}
    {xPrev gPrev g : E} (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar_diff : DifferentiableAt ℝ fStar g) :
    IsMinOn (fun w ↦ fStar w - ⟪w, xPrev - (α / η) • gPrev⟫_ℝ) Set.univ g ↔
      gradient fStar g = xPrev - (α / η) • gPrev := by
  have hconv := convexOn_sub_inner_right hfStar_conv (xPrev - (α / η) • gPrev)
  have hgrad : HasGradientAt (fun w ↦ fStar w - ⟪w, xPrev - (α / η) • gPrev⟫_ℝ)
      (gradient fStar g - (xPrev - (α / η) • gPrev)) g :=
    hasGradientAt_sub hfStar_diff.hasGradientAt
      (hasGradientAt_inner_right (xPrev - (α / η) • gPrev) g)
  rw [isMinOn_univ_iff_hasGradientAt_eq_zero hconv hgrad, sub_eq_zero]

/-- **Section 6.1 (Fixed-point characterization)**: at `gPrev = g`, the unregularized dual
minimizer satisfies the `α`-weighted dual stationarity equation
`gradient fStar g + (α / η) • g = xPrev`. -/
theorem unregularizedDualFixedPoint_iff [CompleteSpace E] {fStar : E → ℝ} {η α : ℝ} {xPrev g : E} :
    gradient fStar g = xPrev - (α / η) • g ↔ gradient fStar g + (α / η) • g = xPrev := by
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      gradient fStar g = (gradient fStar g + (α / η) • g) - (α / η) • g := by abel
      _ = xPrev - (α / η) • g := by rw [h]

/-- **Section 6.2 (Inertial proximal point step)**: in inertial coordinates
`z = x - (α / η) • g`, `g` minimizes `w ↦ fStar w - ⟪w, zPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2`
and `z = zPrev - (1 / η) • g - (α / η) • (g - gPrev)`. -/
def IsInertialProxPointStep (fStar : E → ℝ) (η α : ℝ) (zPrev gPrev g z : E) : Prop :=
  IsMinOn (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) Set.univ g ∧
  z = zPrev - (1 / η) • g - (α / η) • (g - gPrev)

/-- Definitional unfolding of `IsInertialProxPointStep`. -/
theorem isInertialProxPointStep_def (fStar : E → ℝ) (η α : ℝ) (zPrev gPrev g z : E) :
    IsInertialProxPointStep fStar η α zPrev gPrev g z =
      (IsMinOn (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) Set.univ g ∧
      z = zPrev - (1 / η) • g - (α / η) • (g - gPrev)) :=
  rfl

/-- **Inertial `z`-coordinate update identity**: for arbitrary `α : ℝ`, under the change of
variables `zPrev = xPrev - (α / η) • gPrev` and `z = x - (α / η) • g`, the primal update
`x = xPrev - (1 / η) • g` is equivalent to `z = zPrev - (1 / η) • g - (α / η) • (g - gPrev)`. -/
theorem inertial_z_update_iff (η α : ℝ) (xPrev gPrev g x : E) :
    let zPrev := xPrev - (α / η) • gPrev
    let z := x - (α / η) • g
    x = xPrev - (1 / η) • g ↔ z = zPrev - (1 / η) • g - (α / η) • (g - gPrev) := by
  intro zPrev z
  have hlin : zPrev - (1 / η) • g - (α / η) • (g - gPrev) =
      (xPrev - (1 / η) • g) - (α / η) • g := by
    simp only [zPrev, smul_sub]
    abel
  rw [hlin]
  constructor
  · intro hx
    conv_lhs => simp only [z]
    rw [hx]
  · intro hz
    calc
      x = z + (α / η) • g := by simp only [z]; abel
      _ = ((xPrev - (1 / η) • g) - (α / η) • g) + (α / η) • g := by rw [hz]
      _ = xPrev - (1 / η) • g := by abel

/-- **Section 6.2 equivalence**: for `α = 1` (the proximal point parameter) and
`zPrev = xPrev - (1 / η) • gPrev`, `z = x - (1 / η) • g`, `IsPrimalDualProxPointStep` is
equivalent to `IsInertialProxPointStep fStar η 1 zPrev gPrev g z`. -/
theorem isPrimalDualProxPointStep_iff_isInertialProxPointStep (fStar : E → ℝ) (η : ℝ)
    (xPrev gPrev g x : E) :
    let zPrev := xPrev - (1 / η) • gPrev
    let z := x - (1 / η) • g
    IsPrimalDualProxPointStep fStar η xPrev gPrev g x ↔
      IsInertialProxPointStep fStar η 1 zPrev gPrev g z := by
  intro zPrev z
  rw [isPrimalDualProxPointStep_def, isInertialProxPointStep_def]
  exact and_congr_right fun _ ↦ inertial_z_update_iff η 1 xPrev gPrev g x

/-- **Section 6.3 (`α = 0` two-step heavy ball recurrence)**: when `α = 0`, `1 + τ ≠ 0`, and
`β = τ / (1 + τ)`, the sequence `y_k = bregmanAGMY gradF η τ 0 (x₀, y₀) k` satisfies Polyak's
heavy ball recurrence with step size `(1 - β) / η` and momentum `β`. -/
theorem bregmanAGMY_succ_succ_of_alpha_zero (gradF : E → E) {η τ : ℝ} (hτ : 1 + τ ≠ 0)
    (x₀ y₀ : E) (k : ℕ) :
    let β := τ / (1 + τ)
    let y := bregmanAGMY gradF η τ 0 (x₀, y₀)
    y (k + 2) = y (k + 1) - ((1 - β) / η) • gradF (y (k + 1)) + β • (y (k + 1) - y k) := by
  intro β y
  let x := bregmanAGMX gradF η τ 0 (x₀, y₀)
  have h1β : 1 - β = 1 / (1 + τ) := one_sub_div_one_add hτ
  have hy1 : y (k + 1) = (1 - β) • x k + β • y k := by
    have h := bregmanAGMY_succ gradF η τ 0 (x₀, y₀) k
    simp only [zero_div, zero_smul, sub_zero] at h
    calc
      y (k + 1) = (1 / (1 + τ)) • (x k + τ • y k) := h
      _ = (1 / (1 + τ)) • x k + ((1 / (1 + τ)) * τ) • y k := by rw [smul_add, smul_smul]
      _ = (1 - β) • x k + β • y k := by
        have hmul : (1 / (1 + τ)) * τ = β := by
          simp only [β]
          ring
        rw [h1β, hmul]
  have hy2 : y (k + 2) = (1 - β) • x (k + 1) + β • y (k + 1) := by
    have h := bregmanAGMY_succ gradF η τ 0 (x₀, y₀) (k + 1)
    simp only [zero_div, zero_smul, sub_zero] at h
    calc
      y (k + 2) = (1 / (1 + τ)) • (x (k + 1) + τ • y (k + 1)) := h
      _ = (1 / (1 + τ)) • x (k + 1) + ((1 / (1 + τ)) * τ) • y (k + 1) := by
        rw [smul_add, smul_smul]
      _ = (1 - β) • x (k + 1) + β • y (k + 1) := by
        have hmul : (1 / (1 + τ)) * τ = β := by
          simp only [β]
          ring
        rw [h1β, hmul]
  have hx1 : x (k + 1) = x k - (1 / η) • gradF (y (k + 1)) :=
    bregmanAGMX_succ gradF η τ 0 (x₀, y₀) k
  have hxk : (1 - β) • x k = y (k + 1) - β • y k := by
    rw [hy1]
    abel
  calc
    y (k + 2) = (1 - β) • (x k - (1 / η) • gradF (y (k + 1))) + β • y (k + 1) := by
      rw [hy2, hx1]
    _ = (1 - β) • x k - ((1 - β) * (1 / η)) • gradF (y (k + 1)) + β • y (k + 1) := by
      rw [smul_sub, smul_smul]
    _ = (y (k + 1) - β • y k) - ((1 - β) / η) • gradF (y (k + 1)) + β • y (k + 1) := by
      rw [hxk, mul_one_div]
    _ = y (k + 1) - ((1 - β) / η) • gradF (y (k + 1)) + β • (y (k + 1) - y k) := by
      rw [smul_sub]
      abel

/-- **Section 6.3 (`bregmanAGMY` at `α = 0` equals `Optimization.heavyBallIter`)**: for `1 + τ ≠ 0`
and `β = τ / (1 + τ)`, `bregmanAGMY gradF η τ 0 (x₀, y₀) (k + 1)` coincides for all `k : ℕ` with
`Optimization.heavyBallIter gradF ((1 - β) / η) β y₁ y₀ k` where
`y₁ = bregmanAGMY gradF η τ 0 (x₀, y₀) 1`. -/
theorem bregmanAGMY_alpha_zero_eq_heavyBall (gradF : E → E) {η τ : ℝ} (hτ : 1 + τ ≠ 0)
    (x₀ y₀ : E) (k : ℕ) :
    let β := τ / (1 + τ)
    let y₁ := bregmanAGMY gradF η τ 0 (x₀, y₀) 1
    bregmanAGMY gradF η τ 0 (x₀, y₀) (k + 1) =
      Optimization.heavyBallIter gradF ((1 - β) / η) β y₁ y₀ k := by
  intro β y₁
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [Optimization.heavyBallIter_zero]
  | one =>
    rw [Optimization.heavyBallIter_one]
    exact bregmanAGMY_succ_succ_of_alpha_zero gradF hτ x₀ y₀ 0
  | more k ih0 ih1 =>
    rw [Optimization.heavyBallIter_succ_succ, ← ih0, ← ih1]
    exact bregmanAGMY_succ_succ_of_alpha_zero gradF hτ x₀ y₀ (k + 1)

/-- **Saddle-point Lagrangian**: `L(x, g) = ⟪x, g⟫_ℝ - fStar g` from `min_x max_g {⟪x, g⟫ - f*(g)}`.
-/
def saddlePointObj (fStar : E → ℝ) (x g : E) : ℝ :=
  ⟪x, g⟫_ℝ - fStar g

/-- Definitional unfolding of `saddlePointObj`. -/
theorem saddlePointObj_def (fStar : E → ℝ) (x g : E) :
    saddlePointObj fStar x g = ⟪x, g⟫_ℝ - fStar g :=
  rfl

/-- **Alternating-block gradient ascent/descent step** on `saddlePointObj fStar` with step
size `γ`: `g = gPrev + (1 / γ) • (xPrev - gradient fStar gPrev)` and `x = xPrev - γ • g`. -/
noncomputable def saddlePointAlternatingStep [CompleteSpace E] (fStar : E → ℝ) (γ : ℝ)
    (s : E × E) : E × E :=
  let xPrev := s.1
  let gPrev := s.2
  let g := gPrev + (1 / γ) • (xPrev - gradient fStar gPrev)
  let x := xPrev - γ • g
  (x, g)

/-- Definitional unfolding of `saddlePointAlternatingStep`. -/
theorem saddlePointAlternatingStep_def [CompleteSpace E] (fStar : E → ℝ) (γ : ℝ) (xPrev gPrev : E) :
    saddlePointAlternatingStep fStar γ (xPrev, gPrev) =
      let g := gPrev + (1 / γ) • (xPrev - gradient fStar gPrev)
      (xPrev - γ • g, g) :=
  rfl

/-- Coordinate characterization of `saddlePointAlternatingStep` in terms of the partial gradients
of `saddlePointObj`. -/
theorem saddlePointAlternatingStep_eq [CompleteSpace E] {fStar : E → ℝ} (γ : ℝ)
    {xPrev gPrev : E} (hfStar_diff : DifferentiableAt ℝ fStar gPrev) :
    let g := gPrev + (1 / γ) • gradient (saddlePointObj fStar xPrev) gPrev
    let x := xPrev - γ • gradient (fun z ↦ saddlePointObj fStar z g) xPrev
    saddlePointAlternatingStep fStar γ (xPrev, gPrev) = (x, g) := by
  have hg_grad : HasGradientAt (saddlePointObj fStar xPrev) (xPrev - gradient fStar gPrev) gPrev :=
    hasGradientAt_sub (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ xPrev).hasFDerivAt)
      hfStar_diff.hasGradientAt
  have hx_grad : ∀ g : E, HasGradientAt (fun z ↦ saddlePointObj fStar z g) g xPrev := fun g ↦
    hasGradientAt_add_const (hasGradientAt_inner_right g xPrev) (-fStar g)
  dsimp only
  rw [hg_grad.gradient, (hx_grad _).gradient]
  simp only [saddlePointAlternatingStep]

/-- **Dual Bregman proximal saddle-point step**: replacing the Euclidean dual ascent step in
`saddlePointAlternatingStep` by a dual Bregman proximal update in the `fStar` geometry. -/
def IsSaddleDualBregmanStep (fStar : E → ℝ) (η τ : ℝ) (xPrev gPrev g x : E) : Prop :=
  IsMinOn (fun w ↦ fStar w - ⟪w, xPrev⟫_ℝ +
    τ * bregmanDivergence fStar w gPrev) Set.univ g ∧
  x = xPrev - (1 / η) • g

/-- Definitional unfolding of `IsSaddleDualBregmanStep`. -/
theorem isSaddleDualBregmanStep_def (fStar : E → ℝ) (η τ : ℝ) (xPrev gPrev g x : E) :
    IsSaddleDualBregmanStep fStar η τ xPrev gPrev g x =
      (IsMinOn (fun w ↦ fStar w - ⟪w, xPrev⟫_ℝ +
        τ * bregmanDivergence fStar w gPrev) Set.univ g ∧
      x = xPrev - (1 / η) • g) :=
  rfl

/-- **Saddle-point dual Bregman update equals Bregman AGM with `α = 0`**: replacing the Euclidean
dual step in `saddlePointAlternatingStep` by `IsSaddleDualBregmanStep` produces the exact
`α = 0` Bregman AGM step (`bregmanAGMStep (gradient f) η τ 0`), which reduces to the heavy ball
method by `bregmanAGMY_alpha_zero_eq_heavyBall`. -/
theorem saddlePointDualBregman_eq_bregmanAGM_alpha_zero [CompleteSpace E] {f fStar : E → ℝ}
    {η τ : ℝ} {xPrev gPrev g x : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : Differentiable ℝ f) (hfStar_diff : Differentiable ℝ fStar)
    (hτ : 0 < τ) :
    let yPrev := gradient fStar gPrev
    let y := (1 / (1 + τ)) • (xPrev + τ • yPrev)
    IsSaddleDualBregmanStep fStar η τ xPrev gPrev g x ↔
      (x, y) = bregmanAGMStep (gradient f) η τ 0 (xPrev, yPrev) ∧ g = gradient f y := by
  intro yPrev y
  have h1τ : 0 < 1 + τ := by linarith
  have hbreg_eq : ∀ w : E, bregmanDivergence fStar w gPrev =
      fStar w - fStar gPrev - ⟪w - gPrev, yPrev⟫_ℝ := by
    intro w
    rw [(hfStar_diff gPrev).hasGradientAt.hasFDerivAt.bregmanDivergence_eq]
    simp only [InnerProductSpace.toDual_apply_apply, yPrev]
    rw [real_inner_comm (gradient fStar gPrev) (w - gPrev)]
  have hbreg_conv : ConvexOn ℝ Set.univ (fun w ↦ bregmanDivergence fStar w gPrev) := by
    have hlin : (fun w ↦ bregmanDivergence fStar w gPrev) =
        fun w ↦ (fStar w - ⟪w, yPrev⟫_ℝ) + (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      ext w
      rw [hbreg_eq w, inner_sub_left]
      ring
    rw [hlin]
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have h2 := (convexOn_sub_inner_right hfStar_conv yPrev).2 (mem_univ a) (mem_univ b) hu hv huv
    simp only [smul_eq_mul] at h2 ⊢
    have hc : ⟪gPrev, yPrev⟫_ℝ - fStar gPrev =
        u * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) + v * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      calc
        ⟪gPrev, yPrev⟫_ℝ - fStar gPrev = (u + v) * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
          rw [huv, one_mul]
        _ = u * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) + v * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
          ring
    linarith
  have hobj_conv : ConvexOn ℝ Set.univ (fun w ↦ fStar w - ⟪w, xPrev⟫_ℝ +
      τ * bregmanDivergence fStar w gPrev) :=
    (convexOn_sub_inner_right hfStar_conv xPrev).add (hbreg_conv.smul hτ.le)
  have hbreg_grad : HasGradientAt (fun w ↦ bregmanDivergence fStar w gPrev)
      (gradient fStar g - yPrev) g := by
    have hlin : (fun w ↦ bregmanDivergence fStar w gPrev) =
        fun w ↦ (fStar w - ⟪w, yPrev⟫_ℝ) + (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
      ext w
      rw [hbreg_eq w, inner_sub_left]
      ring
    rw [hlin]
    exact hasGradientAt_add_const
      (hasGradientAt_sub (hfStar_diff g).hasGradientAt (hasGradientAt_inner_right yPrev g)) _
  have hobj_grad : HasGradientAt (fun w ↦ fStar w - ⟪w, xPrev⟫_ℝ +
      τ * bregmanDivergence fStar w gPrev)
      ((1 + τ) • gradient fStar g - (xPrev + τ • yPrev)) g := by
    have h1 := hasGradientAt_add (hasGradientAt_sub (hfStar_diff g).hasGradientAt
      (hasGradientAt_inner_right xPrev g)) (hasGradientAt_const_mul τ hbreg_grad)
    convert h1 using 1
    rw [add_smul, one_smul, smul_sub]
    abel
  have hstep : bregmanAGMStep (gradient f) η τ 0 (xPrev, yPrev) =
      (xPrev - (1 / η) • gradient f y, y) := by
    simp only [bregmanAGMStep, zero_div, zero_smul, sub_zero, y]
  rw [IsSaddleDualBregmanStep, isMinOn_univ_iff_hasGradientAt_eq_zero hobj_conv hobj_grad,
    sub_eq_zero, hstep, Prod.mk.injEq]
  have hgrad_iff : (1 + τ) • gradient fStar g = xPrev + τ • yPrev ↔ g = gradient f y := by
    constructor
    · intro h
      have hy : gradient fStar g = y := by
        calc
          gradient fStar g = (1 / (1 + τ)) • ((1 + τ) • gradient fStar g) := by
            rw [smul_smul, one_div_mul_cancel h1τ.ne', one_smul]
          _ = y := by rw [h]
      rw [← hy]
      exact (TauCeti.gradient_comp_gradient_fenchelConjugate hf_conv hf_lsc hfStar
        (hfStar_diff g) (hf_diff (gradient fStar g))).symm
    · intro hg_eq
      have hy : gradient fStar g = y := by
        rw [hg_eq]
        exact TauCeti.gradient_fenchelConjugate_comp_gradient hf_conv hfStar (hf_diff y)
          (hg_eq ▸ hfStar_diff g)
      rw [hy]
      simp only [y]
      rw [smul_smul, mul_one_div_cancel h1τ.ne', one_smul]
  rw [hgrad_iff]
  constructor
  · rintro ⟨hg_eq, hx_eq⟩
    exact ⟨⟨by rw [hx_eq, hg_eq], rfl⟩, hg_eq⟩
  · rintro ⟨⟨hx_eq, _⟩, hg_eq⟩
    exact ⟨hg_eq, by rw [hx_eq, hg_eq]⟩

end InterpretationsAndHeavyBall

end Papers.arxiv_1812_04634
