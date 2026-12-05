module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1805_07273.Decomposition
public import Papers.arxiv_1805_07273.OptimizationMethod

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linearized Iterative Refinement of Sub-Orthogonal Potentials

This module formalizes Section III.D (Eq. (22)) and Appendix B (Lemma 2, Eq. (B1), and
Remark 2(i)–(iii)) of R. D. Brackston, A. Wynn, and M. P. H. Stumpf, *Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach* (`arXiv:1805.07273v1`,
Phys. Rev. E 98, 022136, 2018):

1. **Iterative feasibility and Schur-complement characterization**: defines `IsIterImproveFeasible`
   over any real Hilbert space `E`, and proves `isIterImproveFeasible_iff_orthMatrix` on
   `EuclideanSpace ℝ (Fin n)` replacing `IsSubOrthogonal` by `∀ x, (orthMatrix f V x).PosSemidef`.
2. **Curl bound, self-feasibility, and magnitude improvement**: proves the linearized curl bound
   `α * ⟪∇ U, f_U⟫ + ‖∇ V - ∇ U‖² ≤ ⟪∇ V, f_V⟫ ≤ 0`, self-feasibility at `α = 1`, and the
   repaired magnitude improvement `α * ⟪∇ U, f_U⟫ ≤ ⟪∇ V, f_V⟫` and
   `|⟪∇ V, f_V⟫| ≤ α * |⟪∇ U, f_U⟫|`, with a concrete counterexample disproving the reversed sign
   printed in Section III.D.
3. **Zero-`α` orthogonality and uniqueness up to normalization**: proves that `α = 0` forces
   `∇ V = ∇ U` and `IsOrthogonal f U`, hence `V = U + c` (and `V = U` under `V 0 = U 0`), with a
   concrete counterexample showing `V ≠ U` can still occur without normalization.

## Main declarations

* `Papers.arxiv_1805_07273.IsIterImproveFeasible`,
  `Papers.arxiv_1805_07273.isIterImproveFeasible_iff`,
  `Papers.arxiv_1805_07273.isIterImproveFeasible_iff_orthMatrix`.
* `Papers.arxiv_1805_07273.iterImprove_curl_bound`,
  `Papers.arxiv_1805_07273.iterImprove_self_feasible`,
  `Papers.arxiv_1805_07273.iterImprove_abs_curl_le`,
  `Papers.arxiv_1805_07273.iterImprove_paper_sign_counterexample`.
* `Papers.arxiv_1805_07273.iterImprove_zero_alpha_eq`,
  `Papers.arxiv_1805_07273.iterImprove_zero_alpha_shift_counterexample`.

## Source correspondence

* Section III.D (Eq. (22)) & Appendix B (Lemma 2, Eq. (B1), Remark 2(i)–(iii)):
  `Papers.arxiv_1805_07273.IsIterImproveFeasible`,
  `Papers.arxiv_1805_07273.isIterImproveFeasible_iff_orthMatrix`,
  `Papers.arxiv_1805_07273.iterImprove_curl_bound`,
  `Papers.arxiv_1805_07273.iterImprove_self_feasible`,
  `Papers.arxiv_1805_07273.iterImprove_abs_curl_le`,
  `Papers.arxiv_1805_07273.iterImprove_zero_alpha_eq`.

## Formalization notes

* Section III.D writes `∇ U₂ · f_{U₂} ≤ ∇ U₁ · f_{U₁}` for `α < 1`; the true inequality matching
  Appendix B, Lemma 2 is `α (∇ U₁ · f_{U₁}) ≤ ∇ U₂ · f_{U₂} ≤ 0`
  (`Papers.arxiv_1805_07273.iterImprove_abs_curl_le`, witness in
  `Papers.arxiv_1805_07273.iterImprove_paper_sign_counterexample`).
* Appendix B, Remark 2(iii) writes `V = U` for `α = 0`; the constraints of Eq. (B1) force
  `∇ V = ∇ U` and `∇ U · f_U = 0`, hence `V = U + c` for a constant `c` (and `V = U` once
  `V 0 = U 0` is imposed) (`Papers.arxiv_1805_07273.iterImprove_zero_alpha_eq`, witness in
  `Papers.arxiv_1805_07273.iterImprove_zero_alpha_shift_counterexample`).
-/

public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_1805_07273

section IterativeImprovement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Feasibility predicate for linearized iterative refinement from `U` to `V` with parameter
`α`: `0 ≤ α`, `∀ x, 0 ≤ V x`, `IsSubOrthogonal f V`, and
`α ⟪f x, ∇ U x⟫ + (1 + α) ‖∇ U x‖² ≤ ⟪∇ V x, f x + 2 ∇ U x⟫` for all `x : E`. -/
def IsIterImproveFeasible (f : E → E) (U V : E → ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ (∀ x : E, 0 ≤ V x) ∧ IsSubOrthogonal f V ∧
    ∀ x : E,
      α * ⟪f x, gradient U x⟫_ℝ + (1 + α) * ‖gradient U x‖ ^ 2 ≤
        ⟪gradient V x, f x + (2 : ℝ) • gradient U x⟫_ℝ

/-- Definitional unfolding of `IsIterImproveFeasible`. -/
theorem isIterImproveFeasible_def (f : E → E) (U V : E → ℝ) (α : ℝ) :
    IsIterImproveFeasible f U V α =
      (0 ≤ α ∧ (∀ x : E, 0 ≤ V x) ∧ IsSubOrthogonal f V ∧
        ∀ x : E,
          α * ⟪f x, gradient U x⟫_ℝ + (1 + α) * ‖gradient U x‖ ^ 2 ≤
            ⟪gradient V x, f x + (2 : ℝ) • gradient U x⟫_ℝ) := by rfl

/-- Characterization of `IsIterImproveFeasible`. -/
@[simp, grind =]
theorem isIterImproveFeasible_iff {f : E → E} {U V : E → ℝ} {α : ℝ} :
    IsIterImproveFeasible f U V α ↔
      0 ≤ α ∧ (∀ x : E, 0 ≤ V x) ∧ IsSubOrthogonal f V ∧
        ∀ x : E,
          α * ⟪f x, gradient U x⟫_ℝ + (1 + α) * ‖gradient U x‖ ^ 2 ≤
            ⟪gradient V x, f x + (2 : ℝ) • gradient U x⟫_ℝ := by rfl

/-- On `EuclideanSpace ℝ (Fin n)`, `IsIterImproveFeasible` is equivalent to the same conditions
with `IsSubOrthogonal f V` expressed as pointwise positive semidefiniteness of `orthMatrix f V x`.
-/
theorem isIterImproveFeasible_iff_orthMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    IsIterImproveFeasible f U V α ↔
      0 ≤ α ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, (orthMatrix f V x).PosSemidef) ∧
        ∀ x,
          α * ⟪f x, gradient U x⟫_ℝ + (1 + α) * ‖gradient U x‖ ^ 2 ≤
            ⟪gradient V x, f x + (2 : ℝ) • gradient U x⟫_ℝ := by
  rw [isIterImproveFeasible_iff, forall_orthMatrix_posSemidef_iff_isSubOrthogonal]

/-- Every feasible pair `(V, α)` satisfying `IsIterImproveFeasible f U V α` satisfies
`α ⟪∇ U x, f_U x⟫ + ‖∇ V x - ∇ U x‖² ≤ ⟪∇ V x, f_V x⟫ ≤ 0`. -/
theorem iterImprove_curl_bound {f : E → E} {U V : E → ℝ} {α : ℝ}
    (h : IsIterImproveFeasible f U V α) (x : E) :
    α * ⟪gradient U x, curlComponent f U x⟫_ℝ + ‖gradient V x - gradient U x‖ ^ 2 ≤
        ⟪gradient V x, curlComponent f V x⟫_ℝ ∧
      ⟪gradient V x, curlComponent f V x⟫_ℝ ≤ 0 := by
  rcases isIterImproveFeasible_iff.mp h with ⟨_, _, hsubV, hlin⟩
  refine ⟨?_, isSubOrthogonal_iff.mp hsubV x⟩
  have hlinx := hlin x
  have hcurlU : ⟪gradient U x, curlComponent f U x⟫_ℝ =
      ⟪f x, gradient U x⟫_ℝ + ‖gradient U x‖ ^ 2 := by
    rw [curlComponent_apply, inner_add_right, real_inner_comm (gradient U x) (f x),
      real_inner_self_eq_norm_sq]
  have hcurlV : ⟪gradient V x, curlComponent f V x⟫_ℝ =
      ⟪gradient V x, f x + (2 : ℝ) • gradient U x⟫_ℝ + ‖gradient V x‖ ^ 2 -
        2 * ⟪gradient V x, gradient U x⟫_ℝ := by
    rw [curlComponent_apply, inner_add_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖gradient V x - gradient U x‖ ^ 2 =
      ‖gradient V x‖ ^ 2 - 2 * ⟪gradient V x, gradient U x⟫_ℝ + ‖gradient U x‖ ^ 2 := by
    rw [norm_sub_sq_real]
  rw [hcurlU, hcurlV, hnorm]
  linarith

/-- If `∀ x, 0 ≤ U x` and `IsSubOrthogonal f U`, then `(U, 1)` satisfies
`IsIterImproveFeasible f U U 1`. -/
theorem iterImprove_self_feasible {f : E → E} {U : E → ℝ}
    (hnonneg : ∀ x : E, 0 ≤ U x) (hsub : IsSubOrthogonal f U) :
    IsIterImproveFeasible f U U 1 := by
  refine isIterImproveFeasible_iff.mpr ⟨zero_le_one, hnonneg, hsub, fun x ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

/-- For any `(V, α)` satisfying `IsIterImproveFeasible f U V α` (in particular `0 ≤ α`),
the curl inner products satisfy `α * ⟪∇ U x, f_U x⟫ ≤ ⟪∇ V x, f_V x⟫` and
`|⟪∇ V x, f_V x⟫| ≤ α * |⟪∇ U x, f_U x⟫|` everywhere on `E`. -/
theorem iterImprove_abs_curl_le {f : E → E} {U V : E → ℝ} {α : ℝ}
    (h : IsIterImproveFeasible f U V α) (x : E) :
    α * ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ ⟪gradient V x, curlComponent f V x⟫_ℝ ∧
      |⟪gradient V x, curlComponent f V x⟫_ℝ| ≤
        α * |⟪gradient U x, curlComponent f U x⟫_ℝ| := by
  have ⟨hlow, hnonposV⟩ := iterImprove_curl_bound h x
  have h1 : α * ⟪gradient U x, curlComponent f U x⟫_ℝ ≤
      ⟪gradient V x, curlComponent f V x⟫_ℝ := by
    linarith [sq_nonneg ‖gradient V x - gradient U x‖]
  refine ⟨h1, ?_⟩
  rw [abs_of_nonpos hnonposV]
  have hα := (isIterImproveFeasible_iff.mp h).1
  by_cases hU : ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0
  · rw [abs_of_nonpos hU]
    linarith
  · push Not at hU
    rw [abs_of_pos hU]
    have hmul : 0 ≤ α * ⟪gradient U x, curlComponent f U x⟫_ℝ := mul_nonneg hα hU.le
    linarith

/-- Counterexample showing `IsIterImproveFeasible f U₁ U₂ α` with `0 < α < 1`,
`IsSubOrthogonal f U₁`, `∀ x, (3 / 8) x² ≤ U₁ x`, and `∀ x, (1 / 4) x² ≤ U₂ x` need not satisfy
`⟪∇ U₂ x, f_{U₂} x⟫ ≤ ⟪∇ U₁ x, f_{U₁} x⟫`: for `f(x) = -x`, `U₁(x) = (3 / 8) x²`,
`U₂(x) = (1 / 2) x²`, and `α = 1 / 2`, we have
`⟪∇ U₁ 1, f_{U₁} 1⟫ < ⟪∇ U₂ 1, f_{U₂} 1⟫`. -/
theorem iterImprove_paper_sign_counterexample :
    let f : ℝ → ℝ := fun x ↦ -x
    let U₁ : ℝ → ℝ := fun x ↦ (3 / 8 : ℝ) * x ^ 2
    let U₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let α : ℝ := 1 / 2
    0 < α ∧ α < 1 ∧
      IsSubOrthogonal f U₁ ∧
      (∀ x : ℝ, (3 / 8 : ℝ) * x ^ 2 ≤ U₁ x) ∧
      IsIterImproveFeasible f U₁ U₂ α ∧
      (∀ x : ℝ, (1 / 4 : ℝ) * x ^ 2 ≤ U₂ x) ∧
      ⟪gradient U₁ 1, curlComponent f U₁ 1⟫_ℝ < ⟪gradient U₂ 1, curlComponent f U₂ 1⟫_ℝ := by
  intro f U₁ U₂ α
  have hg1 : ∀ x : ℝ, gradient U₁ x = (3 / 4 : ℝ) * x := fun x ↦ by
    have hd : HasDerivAt U₁ ((3 / 4 : ℝ) * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (3 / 8 : ℝ)
      refine h.congr_deriv ?_
      ring
    rw [gradient_eq_deriv', hd.deriv]
  have hg2 : ∀ x : ℝ, gradient U₂ x = x := fun x ↦ by
    have hd : HasDerivAt U₂ x x := by
      have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      ring
    rw [gradient_eq_deriv', hd.deriv]
  have hsub1 : IsSubOrthogonal f U₁ := isSubOrthogonal_iff.mpr fun x ↦ by
    rw [curlComponent_apply, hg1, RCLike.inner_apply, conj_trivial]
    dsimp only [f]
    nlinarith [sq_nonneg x]
  have hsub2 : IsSubOrthogonal f U₂ := isSubOrthogonal_iff.mpr fun x ↦ by
    simp [curlComponent_apply, f, hg2]
  refine ⟨by norm_num, by norm_num, hsub1, fun x ↦ le_rfl, ?_,
      fun x ↦ by dsimp [U₂]; nlinarith [sq_nonneg x], ?_⟩
  · refine isIterImproveFeasible_iff.mpr ⟨by norm_num, fun x ↦ by dsimp [U₂]; positivity,
        hsub2, fun x ↦ ?_⟩
    simp only [f, hg1, hg2, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, α]
    nlinarith [sq_nonneg x]
  · simp [curlComponent_apply, f, hg1, hg2, RCLike.inner_apply, conj_trivial]
    norm_num

/-- If `IsIterImproveFeasible f U V 0`, then `∀ x, gradient V x = gradient U x` and
`IsOrthogonal f U`; if moreover `Differentiable ℝ U` and `Differentiable ℝ V`, then `V - U`
is globally constant (`∃ c, ∀ x, V x = U x + c`), and `V 0 = U 0` forces `V = U`. -/
theorem iterImprove_zero_alpha_eq {f : E → E} {U V : E → ℝ}
    (h : IsIterImproveFeasible f U V 0) :
    (∀ x : E, gradient V x = gradient U x) ∧ IsOrthogonal f U ∧
      (Differentiable ℝ U → Differentiable ℝ V → ∃ c : ℝ, ∀ x : E, V x = U x + c) ∧
      (Differentiable ℝ U → Differentiable ℝ V → V 0 = U 0 → V = U) := by
  have hgrad : ∀ x : E, gradient V x = gradient U x := by
    intro x
    have ⟨hlow, _⟩ := iterImprove_curl_bound h x
    rw [zero_mul, zero_add] at hlow
    have hnorm : ‖gradient V x - gradient U x‖ = 0 := by
      nlinarith [sq_nonneg ‖gradient V x - gradient U x‖,
        norm_nonneg (gradient V x - gradient U x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have horthU : IsOrthogonal f U := isOrthogonal_iff.mpr fun x ↦ by
    have ⟨hlow, hnonposV⟩ := iterImprove_curl_bound h x
    rw [zero_mul, zero_add, hgrad x, sub_self, norm_zero, sq, mul_zero] at hlow
    have hcurl_eq : curlComponent f V x = curlComponent f U x := by
      simp [curlComponent_apply, hgrad x]
    rw [hcurl_eq] at hlow hnonposV
    rw [hgrad x] at hnonposV
    exact le_antisymm hnonposV hlow
  have hshift : Differentiable ℝ U → Differentiable ℝ V →
      ∀ x : E, V x = U x + (V 0 - U 0) := by
    intro hU hV x
    have hdiff : Differentiable ℝ (fun y : E ↦ V y - U y) := hV.sub hU
    have hzero : ∀ y : E, fderiv ℝ (fun z : E ↦ V z - U z) y = 0 := by
      intro y
      have hf : HasFDerivAt (fun z : E ↦ V z - U z) (fderiv ℝ V y - fderiv ℝ U y) y :=
        (hV y).hasFDerivAt.sub (hU y).hasFDerivAt
      have hgf :
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z : E ↦ V z - U z) y) = 0 := by
        rw [hf.fderiv]
        have hfgV : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y) = gradient V y := rfl
        have hfgU : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ U y) = gradient U y := rfl
        rw [map_sub, hfgV, hfgU, hgrad y, sub_self]
      exact (InnerProductSpace.toDual ℝ E).symm.injective (by simpa using hgf)
    have hconst := is_const_of_fderiv_eq_zero hdiff hzero x 0
    linarith
  refine ⟨hgrad, horthU, fun hU hV ↦ ⟨V 0 - U 0, hshift hU hV⟩,
    fun hU hV h0 ↦ funext fun x ↦ by linarith [hshift hU hV x]⟩

/-- Counterexample showing `IsIterImproveFeasible f U V 0` does not force `V = U` without a
normalization condition: for `f(x) = -x`, `U(x) = (1 / 2) x²`, and `V(x) = (1 / 2) x² + 1`,
`IsSubOrthogonal f U`, `(1 / 2) x² ≤ U x`, `(1 / 2) x² ≤ V x`, and all refinement constraints
hold at `α = 0`, yet `V ≠ U`. -/
theorem iterImprove_zero_alpha_shift_counterexample :
    let f : ℝ → ℝ := fun x ↦ -x
    let U : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 + 1
    IsSubOrthogonal f U ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * x ^ 2 ≤ U x) ∧
      IsIterImproveFeasible f U V 0 ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * x ^ 2 ≤ V x) ∧
      V ≠ U := by
  intro f U V
  have hgU : ∀ x : ℝ, gradient U x = x := fun x ↦ by
    have hd : HasDerivAt U x x := by
      have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      ring
    rw [gradient_eq_deriv', hd.deriv]
  have hgV : ∀ x : ℝ, gradient V x = x := fun x ↦ by
    have hd : HasDerivAt V x x := by
      have h := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add_const (1 : ℝ)
      refine h.congr_deriv ?_
      ring
    rw [gradient_eq_deriv', hd.deriv]
  have hsubU : IsSubOrthogonal f U := isSubOrthogonal_iff.mpr fun x ↦ by
    simp [curlComponent_apply, f, hgU]
  have hsubV : IsSubOrthogonal f V := isSubOrthogonal_iff.mpr fun x ↦ by
    simp [curlComponent_apply, f, hgV]
  refine ⟨hsubU, fun x ↦ le_rfl, ?_, fun x ↦ by dsimp [V]; linarith, ?_⟩
  · refine isIterImproveFeasible_iff.mpr ⟨le_rfl, fun x ↦ by dsimp [V]; positivity, hsubV,
        fun x ↦ ?_⟩
    simp [f, hgU, hgV, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg x]
  · intro h
    have h0 := congrFun h 0
    simp [U, V] at h0

end IterativeImprovement

end Papers.arxiv_1805_07273
