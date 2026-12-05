module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_1804_09991.MetricSlope

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Alternating Proximal-Linearized Descent for Nonconvex Composite Functionals

This module formalizes Section 4 of Tovey et al. (`arXiv:1804.09991v2`), analyzing alternating
block descent with partial linearization of the smooth coupling map `J`:

`E(x, y) = f(x, y) + g(J(x, y))`

where `f : X × Y → ℝ` is jointly convex and bounded below, `g : Z → ℝ` is a continuous seminorm,
and `J : X × Y → Z` is `C¹` with quadratic Taylor-linearization bounds in each block.

1. **Composite objective and Algorithm 1 (`CompositeObjective`, `IsAlternatingDescentSeq`)**:
   formalizes eqs. (4.1)–(4.5) and the alternating update rules
   eqs. (4.6)–(4.7) in Algorithm 1.
2. **Sufficient decrease and square-summability (`sufficient_decrease`, Lemma 4.3)**:
   when step sizes satisfy `τ_x(n) ≥ L_x + τ_X` and `τ_y(n) ≥ L_y + τ_Y` with `τ_X, τ_Y ≥ 0`,
   the energy sequence `E(x_n, y_n)` is monotonically nonincreasing and
   `∑' n, (τ_X ‖x_{n+1} - x_n‖² + τ_Y ‖y_{n+1} - y_n‖²) ≤ E(x_0, y_0) - f_min`.
3. **General Banach-space convergence (`alternating_descent_convergence_banach`, Theorem 4.1
   items 1–2)**:
   on arbitrary real normed/Banach spaces `X, Y` whose sublevel set `{p | E p ≤ E (seq 0)}` is
   weakly compact, with `τ_X ≥ 0` and `τ_Y ≥ 0`, the energy sequence is nonincreasing and `(seq n)`
   admits a weakly convergent subsequence in `WeakSpace ℝ (X × Y)`.
4. **Finite-dimensional convergence to coordinate-wise critical points
   (`limit_point_isCoordCriticalPoint`, Lemma 4.6, and
   `alternating_descent_convergence_finiteDimensional`, Theorem 4.1 item 3)**:
   in finite dimensions with `τ_X > 0` and `τ_Y ≥ 0` (covering `τ_Y = 0` as in the paper's
   linear-in-`y` coupling `J(x, y) = A_{Rx} ∇y`), every limit point `(x_*, y_*)` of `(x_n, y_n)`
   satisfies the supporting quadratic cone bounds eq. (4.12) and has vanishing
   partial metric slopes `|∂_x E(x_*, y_*)| = |∂_y E(x_*, y_*)| = 0` (Definition 4.4).
5. **Sharpness counterexample (`twoAxisObj`, Example 4.2)**:
   for `E(x, y) = max(x, y) + x² + y²` on `ℝ × ℝ`, the constant trajectory `(0, 0)` is a valid
   output of Algorithm 1 and a coordinate-wise critical point, yet is not a joint critical point;
   the unique joint critical point is `(-1/4, -1/4)` (correcting a typographical `(-1/2, -1/2)`
   in the paper).

## Main declarations

* `Papers.arxiv_1804_09991.CompositeObjective`,
  `Papers.arxiv_1804_09991.CompositeObjective.eval`
* `Papers.arxiv_1804_09991.IsAlternatingDescentSeq`
* `Papers.arxiv_1804_09991.sufficient_decrease`,
  `Papers.arxiv_1804_09991.tendsto_fst_step_norm_zero_of_isAlternatingDescentSeq`,
  `Papers.arxiv_1804_09991.tendsto_step_norm_zero_of_isAlternatingDescentSeq`
* `Papers.arxiv_1804_09991.supporting_quadratic_x_of_tendsto`,
  `Papers.arxiv_1804_09991.supporting_quadratic_y_of_tendsto`,
  `Papers.arxiv_1804_09991.limit_point_isCoordCriticalPoint`
* `Papers.arxiv_1804_09991.alternating_descent_convergence_banach`,
  `Papers.arxiv_1804_09991.alternating_descent_convergence_finiteDimensional`,
  `Papers.arxiv_1804_09991.exists_step_bounds_alternating_descent_finiteDimensional`,
  `Papers.arxiv_1804_09991.exists_weak_subseq_of_bounded_hilbert`
* `Papers.arxiv_1804_09991.twoAxisObj`,
  `Papers.arxiv_1804_09991.twoAxisObj_isAlternatingDescentSeq_zero`,
  `Papers.arxiv_1804_09991.twoAxisObj_isCoordCriticalPoint_zero`,
  `Papers.arxiv_1804_09991.twoAxisObj_not_isCriticalPoint_zero`,
  `Papers.arxiv_1804_09991.twoAxisObj_not_isCriticalPoint_neg_half`,
  `Papers.arxiv_1804_09991.twoAxisObj_isCriticalPoint_iff`

## Source correspondence

* `master.tex` (`arXiv:1804.09991v2`, Section 4):
  * Composite model eqs. (4.1)–(4.5) (lines 256–266):
    `CompositeObjective`.
  * Algorithm 1, eqs. (4.6)–(4.7) (lines 275–297):
    `IsAlternatingDescentSeq`.
  * Theorem 4.1 (lines 299–306, 463–466):
    `alternating_descent_convergence_banach`,
    `alternating_descent_convergence_finiteDimensional`,
    `exists_step_bounds_alternating_descent_finiteDimensional`,
    `exists_weak_subseq_of_bounded_hilbert`.
  * Example 4.2 (lines 318–325): `twoAxisObj` and its criticality
    lemmas.
  * Lemma 4.3 (lines 329–356): `sufficient_decrease`.
  * Definition 4.4 (lines 360–365): imported from `MetricSlope`.
  * Lemma 4.6 (lines 407–441) & eq. (4.12):
    `supporting_quadratic_x_of_tendsto`, `supporting_quadratic_y_of_tendsto`,
    `limit_point_isCoordCriticalPoint`.

## Source notes

* In Example 4.2 (`master.tex`, line 324, `arXiv:1804.09991v2`),
  the unique critical point of `E(x, y) = max(x, y) + x² + y²` is stated as `(-1/2, -1/2)`;
  in fact `E(-1/2, -1/2) = 0` and `(-1/2, -1/2)` is not a critical point
  (`twoAxisObj_not_isCriticalPoint_neg_half`), whereas the unique critical point and global
  minimizer is `(-1/4, -1/4)` (`twoAxisObj_isCriticalPoint_iff`). See
  `Papers/arxiv-1804.09991/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

section CompositeModel

/-- Nonconvex composite energy functional `E(x, y) = f(x, y) + g(J(x, y))` on real normed spaces
`X, Y, Z` satisfying eqs. (4.1)–(4.5) of `arXiv:1804.09991v2`. -/
structure CompositeObjective (X Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  /-- Jointly convex lower-bounded term `f : X × Y → ℝ`. -/
  f : X × Y → ℝ
  /-- Continuous seminorm `g : Z → ℝ`. -/
  g : Z → ℝ
  /-- Smooth coupling operator `J : X × Y → Z`. -/
  J : X × Y → Z
  /-- Joint convexity of `f` on `X × Y`. -/
  f_convex : ConvexOn ℝ Set.univ f
  /-- Lower boundedness of `f` on `X × Y`. -/
  f_bddBelow : ∃ m : ℝ, ∀ p : X × Y, m ≤ f p
  /-- Nonnegativity of the seminorm `g`. -/
  g_nonneg : ∀ z : Z, 0 ≤ g z
  /-- Absolute homogeneity of `g`. -/
  g_smul : ∀ (t : ℝ) (z : Z), g (t • z) = |t| * g z
  /-- Subadditivity of `g`. -/
  g_add_le : ∀ z₁ z₂ : Z, g (z₁ + z₂) ≤ g z₁ + g z₂
  /-- Continuity / boundedness constant of the seminorm `g`. -/
  g_lip : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ z : Z, g z ≤ Cg * ‖z‖
  /-- Continuous Fréchet differentiability (`C¹`) of `J`. -/
  J_contDiff : ContDiff ℝ 1 J
  /-- Local quadratic Taylor-linearization bound in the `x`-block (eq. (4.5)). -/
  quad_bound_x : ∀ K : Set (X × Y), IsCompact K → ∃ Lx : ℝ, 0 ≤ Lx ∧
    ∀ p ∈ K, ∀ dx : X,
      g (J (p.1 + dx, p.2) - J p - fderiv ℝ (fun u ↦ J (u, p.2)) p.1 dx) ≤ Lx * ‖dx‖ ^ 2
  /-- Local quadratic Taylor-linearization bound in the `y`-block (eq. (4.5)). -/
  quad_bound_y : ∀ K : Set (X × Y), IsCompact K → ∃ Ly : ℝ, 0 ≤ Ly ∧
    ∀ p ∈ K, ∀ dy : Y,
      g (J (p.1, p.2 + dy) - J p - fderiv ℝ (fun v ↦ J (p.1, v)) p.2 dy) ≤ Ly * ‖dy‖ ^ 2

namespace CompositeObjective

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Evaluation `E(x, y) = f(x, y) + g(J(x, y))` of a `CompositeObjective`. -/
def eval (obj : CompositeObjective X Y Z) (p : X × Y) : ℝ :=
  obj.f p + obj.g (obj.J p)

theorem eval_def (obj : CompositeObjective X Y Z) (p : X × Y) :
    obj.eval p = obj.f p + obj.g (obj.J p) := rfl

@[simp]
theorem g_zero (obj : CompositeObjective X Y Z) : obj.g 0 = 0 := by
  have h := obj.g_smul 0 0
  simpa using h

@[simp]
theorem g_neg (obj : CompositeObjective X Y Z) (z : Z) : obj.g (-z) = obj.g z := by
  have h := obj.g_smul (-1) z
  simpa using h

theorem g_sub_le (obj : CompositeObjective X Y Z) (z₁ z₂ : Z) :
    obj.g (z₁ - z₂) ≤ obj.g z₁ + obj.g z₂ := by
  rw [sub_eq_add_neg]
  exact (obj.g_add_le z₁ (-z₂)).trans_eq (by rw [obj.g_neg])

theorem abs_g_sub_g_le (obj : CompositeObjective X Y Z) (z₁ z₂ : Z) :
    |obj.g z₁ - obj.g z₂| ≤ obj.g (z₁ - z₂) := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h : z₁ = (z₁ - z₂) + z₂ := (sub_add_cancel z₁ z₂).symm
    have hle := obj.g_add_le (z₁ - z₂) z₂
    rw [← h] at hle
    linarith
  · have h : z₂ = (z₂ - z₁) + z₁ := (sub_add_cancel z₂ z₁).symm
    have hle := obj.g_add_le (z₂ - z₁) z₁
    rw [← h, ← neg_sub z₁ z₂, obj.g_neg] at hle
    linarith

theorem g_continuous (obj : CompositeObjective X Y Z) : Continuous obj.g := by
  obtain ⟨Cg, _, hlip⟩ := obj.g_lip
  refine Metric.continuous_iff.2 fun z ε hε ↦ ?_
  refine ⟨ε / (Cg + 1), div_pos hε (by linarith), fun w hw ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw
  calc
    |obj.g w - obj.g z| ≤ obj.g (w - z) := obj.abs_g_sub_g_le w z
    _ ≤ Cg * ‖w - z‖ := hlip (w - z)
    _ ≤ (Cg + 1) * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (Cg + 1) * (ε / (Cg + 1)) := mul_lt_mul_of_pos_left hw (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- In finite dimensions, `obj.eval` is continuous because a real-valued convex function on
`Set.univ` is continuous and `g ∘ J` is continuous. -/
theorem eval_continuous [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (obj : CompositeObjective X Y Z) : Continuous obj.eval := by
  have hf_cont : Continuous obj.f :=
    continuous_iff_continuousAt.2 fun x ↦
      (obj.f_convex.continuousOn_interior x (by simp)).continuousAt (by simp)
  exact hf_cont.add (obj.g_continuous.comp obj.J_contDiff.continuous)

end CompositeObjective

/-! ### Algorithm 1: Alternating Proximal-Linearized Minimization -/

/-- A sequence `seq : ℕ → X × Y` is generated by Algorithm 1 (eqs. (4.6)–(4.7)) with proximal step
sizes `τx, τy : ℕ → ℝ` iff each block update minimizes the partially linearized surrogate plus
quadratic proximal penalty. -/
def IsAlternatingDescentSeq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (obj : CompositeObjective X Y Z) (τx τy : ℕ → ℝ) (seq : ℕ → X × Y) : Prop :=
  (∀ n : ℕ, 0 ≤ τx n ∧ 0 ≤ τy n) ∧
  (∀ (n : ℕ) (u : X),
    obj.f ((seq (n + 1)).1, (seq n).2) + τx n * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 +
      obj.g (obj.J (seq n) +
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
    obj.f (u, (seq n).2) + τx n * ‖u - (seq n).1‖ ^ 2 +
      obj.g (obj.J (seq n) +
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 (u - (seq n).1))) ∧
  (∀ (n : ℕ) (v : Y),
    obj.f (seq (n + 1)) + τy n * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 +
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) +
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
    obj.f ((seq (n + 1)).1, v) + τy n * ‖v - (seq n).2‖ ^ 2 +
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) +
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 (v - (seq n).2)))

/-! ### Lemma 4.3: Sufficient Decrease and Square-Summability -/

section SufficientDecrease

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem half_step_x_decrease {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx τX : ℝ} {n : ℕ} (hτx : Lx + τX ≤ τx n)
    (hqx : obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2) :
    obj.eval ((seq (n + 1)).1, (seq n).2) +
      τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ≤
    obj.eval (seq n) := by
  obtain ⟨_, hx_opt, _⟩ := halg
  have hx0 := hx_opt n (seq n).1
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero, map_zero] at hx0
  have hgx_diff : obj.g (obj.J ((seq (n + 1)).1, (seq n).2)) -
      obj.g (obj.J (seq n) +
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (obj.abs_g_sub_g_le
      (obj.J ((seq (n + 1)).1, (seq n).2))
      (obj.J (seq n) +
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)))
    have hsub : obj.J ((seq (n + 1)).1, (seq n).2) -
        (obj.J (seq n) +
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) =
        obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1) := by
      abel
    rw [hsub] at h1
    exact h1.trans hqx
  have hnx : 0 ≤ ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := sq_nonneg _
  have hmulx : (Lx + τX) * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ≤
      τx n * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτx hnx
  dsimp [CompositeObjective.eval] at hx0 ⊢
  linarith

private theorem half_step_y_decrease {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Ly τY : ℝ} {n : ℕ} (hτy : Ly + τY ≤ τy n)
    (hqy : obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :
    obj.eval (seq (n + 1)) +
      τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ≤
    obj.eval ((seq (n + 1)).1, (seq n).2) := by
  obtain ⟨_, _, hy_opt⟩ := halg
  have hy0 := hy_opt n (seq n).2
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero, map_zero] at hy0
  have hgy_diff : obj.g (obj.J (seq (n + 1))) -
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) +
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (obj.abs_g_sub_g_le
      (obj.J (seq (n + 1)))
      (obj.J ((seq (n + 1)).1, (seq n).2) +
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)))
    have hsub : obj.J (seq (n + 1)) -
        (obj.J ((seq (n + 1)).1, (seq n).2) +
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) =
        obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2
            ((seq (n + 1)).2 - (seq n).2) := by
      abel
    rw [hsub] at h1
    exact h1.trans hqy
  have hny : 0 ≤ ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := sq_nonneg _
  have hmuly : (Ly + τY) * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ≤
      τy n * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτy hny
  dsimp [CompositeObjective.eval] at hy0 ⊢
  linarith

/-- One-step sufficient decrease for a single alternating update of Algorithm 1 (eqs. (4.8)–(4.11)
of `arXiv:1804.09991v2`). -/
theorem step_sufficient_decrease {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY : ℝ} {n : ℕ}
    (hτx : Lx + τX ≤ τx n) (hτy : Ly + τY ≤ τy n)
    (hqx : obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy : obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :
    obj.eval (seq (n + 1)) +
      τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 +
      τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ≤
    obj.eval (seq n) := by
  have hmid := half_step_x_decrease halg hτx hqx
  have hend := half_step_y_decrease halg hτy hqy
  linarith

/-- **Lemma 4.3 (sufficient decrease & square-summability)**:
if `τx n ≥ Lx + τX` and `τy n ≥ Ly + τY` with `τX, τY ≥ 0` and uniform quadratic bounds
along the iterates, then `E(x_n, y_n)` is monotonically nonincreasing and
`∑' n, (τX ‖x_{n+1} - x_n‖² + τY ‖y_{n+1} - y_n‖²) ≤ E(x_0, y_0) - m` for any lower bound `m` of
`f` (hence `≤ E(x_0, y_0)` when `0 ≤ m`). -/
theorem sufficient_decrease {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY m : ℝ} (hτX : 0 ≤ τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n)
    (hm : ∀ p : X × Y, m ≤ obj.f p)
    (hqx : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :
    Antitone (fun n : ℕ ↦ obj.eval (seq n)) ∧
    Summable (fun n : ℕ ↦
      τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) ∧
    (∑' n : ℕ,
      (τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2)) ≤
      obj.eval (seq 0) - m := by
  have hstep : ∀ n : ℕ,
      obj.eval (seq (n + 1)) +
        (τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) ≤
      obj.eval (seq n) := fun n ↦ by
    have h := step_sufficient_decrease halg (hτx n) (hτy n) (hqx n) (hqy n)
    linarith
  have hantitone : Antitone (fun n : ℕ ↦ obj.eval (seq n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hnonneg : 0 ≤ τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 +
        τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by positivity
    linarith [hstep n]
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
        (τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) ≤
      obj.eval (seq 0) - m := by
    intro N
    have htele : ∑ n ∈ Finset.range N,
        (τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) ≤
        obj.eval (seq 0) - obj.eval (seq N) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep k]
    have hlow : m ≤ obj.eval (seq N) := by
      dsimp [CompositeObjective.eval]
      linarith [hm (seq N), obj.g_nonneg (obj.J (seq N))]
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤
      τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 :=
    fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦
      τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 + τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :=
    summable_of_sum_range_le hnonneg hpartial
  exact ⟨hantitone, hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- When `0 < τX` and `0 ≤ τY`, consecutive `x`-block step norms `‖x_{n+1} - x_n‖` converge to `0`.
This covers the paper's `τ_y = 0` regime (`J(x, y) = A_{Rx} ∇y`, linear in `y`). -/
theorem tendsto_fst_step_norm_zero_of_isAlternatingDescentSeq {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY : ℝ} (hτX : 0 < τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n)
    (hqx : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :
    Tendsto (fun n : ℕ ↦ ‖(seq (n + 1)).1 - (seq n).1‖) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := obj.f_bddBelow
  obtain ⟨_, hsum, _⟩ := sufficient_decrease halg hτX.le hτY hτx hτy hm hqx hqy
  have hlim0 := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim0 (τX * ε ^ 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hle : τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 < τX * ε ^ 2 := by
    have : 0 ≤ τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by positivity
    linarith
  have hsq : ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_of_pos_left hτX).1 hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((seq (n + 1)).1 - (seq n).1)]

/-- When `0 < τX` and `0 < τY`, consecutive step norms `‖x_{n+1} - x_n‖` and `‖y_{n+1} - y_n‖`
converge to `0`. -/
theorem tendsto_step_norm_zero_of_isAlternatingDescentSeq {obj : CompositeObjective X Y Z}
    {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY : ℝ} (hτX : 0 < τX) (hτY : 0 < τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n)
    (hqx : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2) :
    Tendsto (fun n : ℕ ↦ ‖(seq (n + 1)).1 - (seq n).1‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ‖(seq (n + 1)).2 - (seq n).2‖) atTop (𝓝 0) := by
  refine ⟨tendsto_fst_step_norm_zero_of_isAlternatingDescentSeq
    halg hτX hτY.le hτx hτy hqx hqy, ?_⟩
  obtain ⟨m, hm⟩ := obj.f_bddBelow
  obtain ⟨_, hsum, _⟩ := sufficient_decrease halg hτX.le hτY.le hτx hτy hm hqx hqy
  have hlim0 := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim0 (τY * ε ^ 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hle : τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 < τY * ε ^ 2 := by
    have : 0 ≤ τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := by positivity
    linarith
  have hsq : ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_of_pos_left hτY).1 hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((seq (n + 1)).2 - (seq n).2)]

end SufficientDecrease

/-! ### Lemma 4.6 & Theorem 4.1: Limit Points and Coordinate-Wise Criticality -/

section CriticalPointConvergence

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem tendsto_eval_seq_of_subseq [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY : ℝ} (hτX : 0 ≤ τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n)
    (hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p_star : X × Y}
    (hlim : Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star)) :
    Tendsto (fun n : ℕ ↦ obj.eval (seq n)) atTop (𝓝 (obj.eval p_star)) := by
  obtain ⟨m, hm⟩ := obj.f_bddBelow
  obtain ⟨hantitone, _, _⟩ := sufficient_decrease halg hτX hτY hτx hτy hm hqx_traj hqy_traj
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ obj.eval (seq n))) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [CompositeObjective.eval]
    linarith [hm (seq n), obj.g_nonneg (obj.J (seq n))]
  have hconv : Tendsto (fun n : ℕ ↦ obj.eval (seq n)) atTop
      (𝓝 (⨅ n : ℕ, obj.eval (seq n))) :=
    tendsto_atTop_ciInf hantitone hbdd
  have hsub1 : Tendsto (fun k : ℕ ↦ obj.eval (seq (φ k))) atTop
      (𝓝 (⨅ n : ℕ, obj.eval (seq n))) :=
    hconv.comp hφ.tendsto_atTop
  have hsub2 : Tendsto (fun k : ℕ ↦ obj.eval (seq (φ k))) atTop (𝓝 (obj.eval p_star)) :=
    (obj.eval_continuous.tendsto p_star).comp hlim
  have heq : (⨅ n : ℕ, obj.eval (seq n)) = obj.eval p_star :=
    tendsto_nhds_unique hsub1 hsub2
  rwa [heq] at hconv

/-- **Supporting quadratic cone in `x` (eq. (4.12), line 436)**:
in finite dimensions with `0 ≤ τX` and `0 ≤ τY`, any limit point `p_* = (x_*, y_*)` of a
subsequence `seq (φ k)` of Algorithm 1 satisfies
`E(x_*, y_*) ≤ E(u, y_*) + 2 τ_x_hi ‖u - x_*‖²` for all `u ∈ X`. -/
theorem supporting_quadratic_x_of_tendsto [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY τx_hi : ℝ} (hτX : 0 ≤ τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτx_hi : ∀ n : ℕ, τx n ≤ τx_hi)
    (hτy : ∀ n : ℕ, Ly + τY ≤ τy n)
    (hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p_star : X × Y}
    (hlim : Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star))
    (u : X)
    (hqx_u : ∀ k : ℕ, obj.g (obj.J (u, (seq (φ k)).2) - obj.J (seq (φ k)) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq (φ k)).2)) (seq (φ k)).1 (u - (seq (φ k)).1)) ≤
      Lx * ‖u - (seq (φ k)).1‖ ^ 2) :
    obj.eval p_star ≤ obj.eval (u, p_star.2) + 2 * τx_hi * ‖u - p_star.1‖ ^ 2 := by
  have ⟨_, hx_opt, _⟩ := halg
  have hstep_u : ∀ k : ℕ,
      obj.eval ((seq (φ k + 1)).1, (seq (φ k)).2) ≤
        obj.eval (u, (seq (φ k)).2) + 2 * τx_hi * ‖u - (seq (φ k)).1‖ ^ 2 := by
    intro k
    set n := φ k
    have hopt := hx_opt n u
    have h1 : obj.g (obj.J ((seq (n + 1)).1, (seq n).2)) -
        obj.g (obj.J (seq n) +
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
        τx n * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := by
      have habs := (le_abs_self _).trans (obj.abs_g_sub_g_le
        (obj.J ((seq (n + 1)).1, (seq n).2))
        (obj.J (seq n) +
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)))
      have hsub : obj.J ((seq (n + 1)).1, (seq n).2) -
          (obj.J (seq n) +
            fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) =
          obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
            fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1) := by
        abel
      rw [hsub] at habs
      have hmul : Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ≤
          τx n * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hτx n]) (sq_nonneg _)
      exact habs.trans ((hqx_traj n).trans hmul)
    have h2 : obj.g (obj.J (seq n) +
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 (u - (seq n).1)) -
        obj.g (obj.J (u, (seq n).2)) ≤
        τx n * ‖u - (seq n).1‖ ^ 2 := by
      have habs := (le_abs_self _).trans (obj.abs_g_sub_g_le
        (obj.J (seq n) +
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 (u - (seq n).1))
        (obj.J (u, (seq n).2)))
      have hsub : (obj.J (seq n) +
          fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 (u - (seq n).1)) -
          obj.J (u, (seq n).2) =
          -(obj.J (u, (seq n).2) - obj.J (seq n) -
            fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 (u - (seq n).1)) := by
        abel
      rw [hsub, obj.g_neg] at habs
      have hmul : Lx * ‖u - (seq n).1‖ ^ 2 ≤ τx n * ‖u - (seq n).1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hτx n]) (sq_nonneg _)
      exact habs.trans ((hqx_u k).trans hmul)
    have hmul_hi : 2 * τx n * ‖u - (seq n).1‖ ^ 2 ≤ 2 * τx_hi * ‖u - (seq n).1‖ ^ 2 := by
      have hsq : 0 ≤ ‖u - (seq n).1‖ ^ 2 := sq_nonneg _
      nlinarith [hτx_hi n]
    dsimp [CompositeObjective.eval] at hopt ⊢
    linarith
  have heval := tendsto_eval_seq_of_subseq halg hτX hτY hτx hτy hqx_traj hqy_traj hφ hlim
  have heval_k : Tendsto (fun k : ℕ ↦ obj.eval (seq (φ k))) atTop (𝓝 (obj.eval p_star)) :=
    heval.comp hφ.tendsto_atTop
  have heval_k1 : Tendsto (fun k : ℕ ↦ obj.eval (seq (φ k + 1))) atTop (𝓝 (obj.eval p_star)) :=
    heval.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hlhs : Tendsto (fun k : ℕ ↦ obj.eval ((seq (φ k + 1)).1, (seq (φ k)).2)) atTop
      (𝓝 (obj.eval p_star)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le heval_k1 heval_k (fun k ↦ ?_) (fun k ↦ ?_)
    · have hy := half_step_y_decrease halg (hτy (φ k)) (hqy_traj (φ k))
      have hty : 0 ≤ τY * ‖(seq (φ k + 1)).2 - (seq (φ k)).2‖ ^ 2 := by positivity
      linarith
    · have hx := half_step_x_decrease halg (hτx (φ k)) (hqx_traj (φ k))
      have htx : 0 ≤ τX * ‖(seq (φ k + 1)).1 - (seq (φ k)).1‖ ^ 2 := by positivity
      linarith
  have hlim_x : Tendsto (fun k : ℕ ↦ (seq (φ k)).1) atTop (𝓝 p_star.1) :=
    (continuous_fst.tendsto p_star).comp hlim
  have hlim_y : Tendsto (fun k : ℕ ↦ (seq (φ k)).2) atTop (𝓝 p_star.2) :=
    (continuous_snd.tendsto p_star).comp hlim
  have hrhs : Tendsto
      (fun k : ℕ ↦ obj.eval (u, (seq (φ k)).2) + 2 * τx_hi * ‖u - (seq (φ k)).1‖ ^ 2) atTop
      (𝓝 (obj.eval (u, p_star.2) + 2 * τx_hi * ‖u - p_star.1‖ ^ 2)) := by
    have hprod : Tendsto (fun k : ℕ ↦ (u, (seq (φ k)).2)) atTop (𝓝 (u, p_star.2)) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk hlim_y
    refine ((obj.eval_continuous.tendsto (u, p_star.2)).comp hprod).add ?_
    exact ((tendsto_const_nhds.sub hlim_x).norm.pow 2).const_mul (2 * τx_hi)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_u)

/-- **Supporting quadratic cone in `y` (eq. (4.12))**:
in finite dimensions with `0 < τX` and `0 ≤ τY` (covering `τY = 0`), any limit point
`p_* = (x_*, y_*)` of a subsequence `seq (φ k)` of Algorithm 1 satisfies
`E(x_*, y_*) ≤ E(x_*, v) + 2 τ_y_hi ‖v - y_*‖²` for all `v ∈ Y`. -/
theorem supporting_quadratic_y_of_tendsto [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY τy_hi : ℝ} (hτX : 0 < τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n)
    (hτy : ∀ n : ℕ, Ly + τY ≤ τy n) (hτy_hi : ∀ n : ℕ, τy n ≤ τy_hi)
    (hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p_star : X × Y}
    (hlim : Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star))
    (v : Y)
    (hqy_v : ∀ k : ℕ, obj.g (obj.J ((seq (φ k + 1)).1, v) -
      obj.J ((seq (φ k + 1)).1, (seq (φ k)).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (φ k + 1)).1, w)) (seq (φ k)).2 (v - (seq (φ k)).2)) ≤
      Ly * ‖v - (seq (φ k)).2‖ ^ 2) :
    obj.eval p_star ≤ obj.eval (p_star.1, v) + 2 * τy_hi * ‖v - p_star.2‖ ^ 2 := by
  have ⟨_, _, hy_opt⟩ := halg
  have hstep_v : ∀ k : ℕ,
      obj.eval (seq (φ k + 1)) ≤
        obj.eval ((seq (φ k + 1)).1, v) + 2 * τy_hi * ‖v - (seq (φ k)).2‖ ^ 2 := by
    intro k
    set n := φ k
    have hopt := hy_opt n v
    have h1 : obj.g (obj.J (seq (n + 1))) -
        obj.g (obj.J ((seq (n + 1)).1, (seq n).2) +
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
        τy n * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by
      have habs := (le_abs_self _).trans (obj.abs_g_sub_g_le
        (obj.J (seq (n + 1)))
        (obj.J ((seq (n + 1)).1, (seq n).2) +
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)))
      have hsub : obj.J (seq (n + 1)) -
          (obj.J ((seq (n + 1)).1, (seq n).2) +
            fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2
              ((seq (n + 1)).2 - (seq n).2)) =
          obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
            fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2
              ((seq (n + 1)).2 - (seq n).2) := by
        abel
      rw [hsub] at habs
      have hmul : Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ≤
          τy n * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hτy n]) (sq_nonneg _)
      exact habs.trans ((hqy_traj n).trans hmul)
    have h2 : obj.g (obj.J ((seq (n + 1)).1, (seq n).2) +
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 (v - (seq n).2)) -
        obj.g (obj.J ((seq (n + 1)).1, v)) ≤
        τy n * ‖v - (seq n).2‖ ^ 2 := by
      have habs := (le_abs_self _).trans (obj.abs_g_sub_g_le
        (obj.J ((seq (n + 1)).1, (seq n).2) +
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 (v - (seq n).2))
        (obj.J ((seq (n + 1)).1, v)))
      have hsub : (obj.J ((seq (n + 1)).1, (seq n).2) +
          fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 (v - (seq n).2)) -
          obj.J ((seq (n + 1)).1, v) =
          -(obj.J ((seq (n + 1)).1, v) - obj.J ((seq (n + 1)).1, (seq n).2) -
            fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 (v - (seq n).2)) := by
        abel
      rw [hsub, obj.g_neg] at habs
      have hmul : Ly * ‖v - (seq n).2‖ ^ 2 ≤ τy n * ‖v - (seq n).2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hτy n]) (sq_nonneg _)
      exact habs.trans ((hqy_v k).trans hmul)
    have hmul_hi : 2 * τy n * ‖v - (seq n).2‖ ^ 2 ≤ 2 * τy_hi * ‖v - (seq n).2‖ ^ 2 := by
      have hsq : 0 ≤ ‖v - (seq n).2‖ ^ 2 := sq_nonneg _
      nlinarith [hτy_hi n]
    dsimp [CompositeObjective.eval] at hopt ⊢
    linarith
  have hdx0 := tendsto_fst_step_norm_zero_of_isAlternatingDescentSeq
    halg hτX hτY hτx hτy hqx_traj hqy_traj
  have hlim_x : Tendsto (fun k : ℕ ↦ (seq (φ k)).1) atTop (𝓝 p_star.1) :=
    (continuous_fst.tendsto p_star).comp hlim
  have hlim_y : Tendsto (fun k : ℕ ↦ (seq (φ k)).2) atTop (𝓝 p_star.2) :=
    (continuous_snd.tendsto p_star).comp hlim
  have hlim_x1 : Tendsto (fun k : ℕ ↦ (seq (φ k + 1)).1) atTop (𝓝 p_star.1) := by
    rw [Metric.tendsto_atTop] at hlim_x hdx0 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlim_x (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdx0 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have d1 := hN₁ k (le_of_max_le_left hk)
    have d2 := hN₂ (φ k) ((le_of_max_le_right hk).trans (hφ.id_le k))
    rw [dist_eq_norm] at d1 ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at d2
    calc
      ‖(seq (φ k + 1)).1 - p_star.1‖
          ≤ ‖(seq (φ k + 1)).1 - (seq (φ k)).1‖ + ‖(seq (φ k)).1 - p_star.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add d2 d1
      _ = ε := add_halves ε
  have heval := tendsto_eval_seq_of_subseq halg hτX.le hτY hτx hτy hqx_traj hqy_traj hφ hlim
  have hlhs : Tendsto (fun k : ℕ ↦ obj.eval (seq (φ k + 1))) atTop (𝓝 (obj.eval p_star)) :=
    heval.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hrhs : Tendsto
      (fun k : ℕ ↦ obj.eval ((seq (φ k + 1)).1, v) + 2 * τy_hi * ‖v - (seq (φ k)).2‖ ^ 2) atTop
      (𝓝 (obj.eval (p_star.1, v) + 2 * τy_hi * ‖v - p_star.2‖ ^ 2)) := by
    have hprod : Tendsto (fun k : ℕ ↦ ((seq (φ k + 1)).1, v)) atTop (𝓝 (p_star.1, v)) := by
      rw [nhds_prod_eq]
      exact hlim_x1.prodMk tendsto_const_nhds
    refine ((obj.eval_continuous.tendsto (p_star.1, v)).comp hprod).add ?_
    exact ((tendsto_const_nhds.sub hlim_y).norm.pow 2).const_mul (2 * τy_hi)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_v)

/-- **Lemma 4.6 (coordinate-wise criticality of limit points)**:
if `X` and `Y` are finite-dimensional, `τx n ∈ [Lx + τX, τx_hi]`, `τy n ∈ [Ly + τY, τy_hi]` with
`0 < τX` and `0 ≤ τY` (covering `τY = 0`), and quadratic Taylor-linearization bounds hold on a
compact ball around `p_*`, then every subsequence limit point `p_* = (x_*, y_*)` of Algorithm 1 is
a coordinate-wise critical point (`|∂_x E(x_*, y_*)| = |∂_y E(x_*, y_*)| = 0`). -/
theorem limit_point_isCoordCriticalPoint [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY τx_hi τy_hi : ℝ} (hτX : 0 < τX) (hτY : 0 ≤ τY)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτx_hi : ∀ n : ℕ, τx n ≤ τx_hi)
    (hτy : ∀ n : ℕ, Ly + τY ≤ τy n) (hτy_hi : ∀ n : ℕ, τy n ≤ τy_hi)
    (hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2)
    (hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p_star : X × Y}
    (hlim : Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star))
    (hqx_loc : ∀ u : X, ‖u - p_star.1‖ < 1 → ∀ k : ℕ,
      obj.g (obj.J (u, (seq (φ k)).2) - obj.J (seq (φ k)) -
        fderiv ℝ (fun z ↦ obj.J (z, (seq (φ k)).2)) (seq (φ k)).1 (u - (seq (φ k)).1)) ≤
        Lx * ‖u - (seq (φ k)).1‖ ^ 2)
    (hqy_loc : ∀ v : Y, ‖v - p_star.2‖ < 1 → ∀ k : ℕ,
      obj.g (obj.J ((seq (φ k + 1)).1, v) -
        obj.J ((seq (φ k + 1)).1, (seq (φ k)).2) -
        fderiv ℝ (fun w ↦ obj.J ((seq (φ k + 1)).1, w)) (seq (φ k)).2 (v - (seq (φ k)).2)) ≤
        Ly * ‖v - (seq (φ k)).2‖ ^ 2) :
    IsCoordCriticalPoint obj.eval p_star := by
  have hτx_nonneg : 0 ≤ τx_hi := by
    obtain ⟨h0, _⟩ := halg
    linarith [(h0 0).1, hτx_hi 0]
  have hτy_nonneg : 0 ≤ τy_hi := by
    obtain ⟨h0, _⟩ := halg
    linarith [(h0 0).2, hτy_hi 0]
  rw [isCoordCriticalPoint_iff]
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hdenx : 0 < 2 * τx_hi + 1 := by linarith
    refine metricSlope_le_of_eventually (NNReal.coe_nonneg ε) ?_
    have hball : ∀ᶠ dx : X in 𝓝[≠] (0 : X), ‖dx‖ < min 1 (ε / (2 * τx_hi + 1)) := by
      refine nhdsWithin_le_nhds ?_
      have hpos : ‖(0 : X)‖ < min (1 : ℝ) (ε / (2 * τx_hi + 1)) := by
        simpa using lt_min one_pos (div_pos hε' hdenx)
      exact (continuous_norm.tendsto (0 : X)).eventually (gt_mem_nhds hpos)
    filter_upwards [hball] with dx hdx
    have hdx1 : ‖(p_star.1 + dx) - p_star.1‖ < 1 := by
      simpa [add_sub_cancel_left] using hdx.trans_le (min_le_left _ _)
    have hcone := supporting_quadratic_x_of_tendsto halg hτX.le hτY hτx hτx_hi hτy
      hqx_traj hqy_traj hφ hlim (p_star.1 + dx) (hqx_loc _ hdx1)
    rw [add_sub_cancel_left] at hcone
    have hdx2 : ‖dx‖ ≤ ε / (2 * τx_hi + 1) := (hdx.trans_le (min_le_right _ _)).le
    have hquad : 2 * τx_hi * ‖dx‖ ^ 2 ≤ ε * ‖dx‖ := by
      have hmul : ‖dx‖ * (2 * τx_hi + 1) ≤ ε := (le_div_iff₀ hdenx).1 hdx2
      have hsq : ‖dx‖ ^ 2 = ‖dx‖ * ‖dx‖ := sq ‖dx‖
      nlinarith [norm_nonneg dx]
    linarith
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hdeny : 0 < 2 * τy_hi + 1 := by linarith
    refine metricSlope_le_of_eventually (NNReal.coe_nonneg ε) ?_
    have hball : ∀ᶠ dy : Y in 𝓝[≠] (0 : Y), ‖dy‖ < min 1 (ε / (2 * τy_hi + 1)) := by
      refine nhdsWithin_le_nhds ?_
      have hpos : ‖(0 : Y)‖ < min (1 : ℝ) (ε / (2 * τy_hi + 1)) := by
        simpa using lt_min one_pos (div_pos hε' hdeny)
      exact (continuous_norm.tendsto (0 : Y)).eventually (gt_mem_nhds hpos)
    filter_upwards [hball] with dy hdy
    have hdy1 : ‖(p_star.2 + dy) - p_star.2‖ < 1 := by
      simpa [add_sub_cancel_left] using hdy.trans_le (min_le_left _ _)
    have hcone := supporting_quadratic_y_of_tendsto halg hτX hτY hτx hτy hτy_hi
      hqx_traj hqy_traj hφ hlim (p_star.2 + dy) (hqy_loc _ hdy1)
    rw [add_sub_cancel_left] at hcone
    have hdy2 : ‖dy‖ ≤ ε / (2 * τy_hi + 1) := (hdy.trans_le (min_le_right _ _)).le
    have hquad : 2 * τy_hi * ‖dy‖ ^ 2 ≤ ε * ‖dy‖ := by
      have hmul : ‖dy‖ * (2 * τy_hi + 1) ≤ ε := (le_div_iff₀ hdeny).1 hdy2
      have hsq : ‖dy‖ ^ 2 = ‖dy‖ * ‖dy‖ := sq ‖dy‖
      nlinarith [norm_nonneg dy]
    linarith

private theorem sublevel_invariance_of_quad_bounds
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    {Lx Ly τX τY : ℝ} (hτX : 0 ≤ τX) (hτY : 0 ≤ τY)
    (hLx : ∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dx : X,
      obj.g (obj.J (p.1 + dx, p.2) - obj.J p - fderiv ℝ (fun z ↦ obj.J (z, p.2)) p.1 dx) ≤
        Lx * ‖dx‖ ^ 2)
    (hLy : ∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dy : Y,
      obj.g (obj.J (p.1, p.2 + dy) - obj.J p - fderiv ℝ (fun w ↦ obj.J (p.1, w)) p.2 dy) ≤
        Ly * ‖dy‖ ^ 2)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n) :
    ∀ n : ℕ,
      seq n ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} ∧
      ((seq (n + 1)).1, (seq n).2) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} ∧
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
        Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ∧
      obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
        Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by
  have hstep_from : ∀ n : ℕ, seq n ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} →
      ((seq (n + 1)).1, (seq n).2) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} ∧
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
        Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ∧
      obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
        Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ∧
      seq (n + 1) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} := by
    intro n hn
    have hqx := hLx (seq n) hn ((seq (n + 1)).1 - (seq n).1)
    rw [add_sub_cancel] at hqx
    have hmid_dec := half_step_x_decrease halg (hτx n) hqx
    have hmid : ((seq (n + 1)).1, (seq n).2) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} := by
      have hsn : obj.eval (seq n) ≤ obj.eval (seq 0) := hn
      have htx : 0 ≤ τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := by positivity
      change obj.eval ((seq (n + 1)).1, (seq n).2) ≤ obj.eval (seq 0)
      linarith
    have hqy := hLy ((seq (n + 1)).1, (seq n).2) hmid ((seq (n + 1)).2 - (seq n).2)
    rw [add_sub_cancel] at hqy
    have hdec := step_sufficient_decrease halg (hτx n) (hτy n) hqx hqy
    have hn1 : seq (n + 1) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} := by
      have hsn : obj.eval (seq n) ≤ obj.eval (seq 0) := hn
      have htx : 0 ≤ τX * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := by positivity
      have hty : 0 ≤ τY * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := by positivity
      change obj.eval (seq (n + 1)) ≤ obj.eval (seq 0)
      linarith
    exact ⟨hmid, hqx, hqy, hn1⟩
  have haux : ∀ n : ℕ,
      seq n ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} ∧
      ((seq (n + 1)).1, (seq n).2) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} ∧
      obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
        fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
        Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 ∧
      obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
        fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
        Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 ∧
      seq (n + 1) ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} := by
    intro n
    induction n with
    | zero =>
      have h0 : seq 0 ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} := Set.mem_ofPred.2 le_rfl
      exact ⟨h0, hstep_from 0 h0⟩
    | succ n ih =>
      exact ⟨ih.2.2.2.2, hstep_from (n + 1) ih.2.2.2.2⟩
  exact fun n ↦ ⟨(haux n).1, (haux n).2.1, (haux n).2.2.1, (haux n).2.2.2.1⟩

/-- **Theorem 4.1 (items 1–2 in general normed/Banach spaces)**:
when `X, Y, Z` are arbitrary real normed (in particular Banach) spaces and the sublevel set
`S = {p | E p ≤ E (seq 0)}` is weakly compact (`IsCompact (toWeakSpace ℝ (X × Y) '' S)`), any
sequence `seq` generated by Algorithm 1 with quadratic Taylor constants `Lx, Ly` on `S` and step
sizes `τx n ≥ Lx + τX`, `τy n ≥ Ly + τY` (`0 ≤ τX`, `0 ≤ τY`) satisfies:
1. `E(x_{n+1}, y_{n+1}) ≤ E(x_n, y_n)` for all `n`, and
2. `seq` admits a weakly convergent subsequence in `WeakSpace ℝ (X × Y)` whose limit `p_*` lies
   in the sublevel set `S` (by Šmulian's theorem, `TauCeti.isSeqCompact_toWeakSpace_of_isCompact`).
-/
theorem alternating_descent_convergence_banach
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    (hweak : IsCompact
      (toWeakSpace ℝ (X × Y) '' {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}))
    {Lx Ly τX τY : ℝ} (hτX : 0 ≤ τX) (hτY : 0 ≤ τY)
    (hLx : ∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dx : X,
      obj.g (obj.J (p.1 + dx, p.2) - obj.J p - fderiv ℝ (fun z ↦ obj.J (z, p.2)) p.1 dx) ≤
        Lx * ‖dx‖ ^ 2)
    (hLy : ∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dy : Y,
      obj.g (obj.J (p.1, p.2 + dy) - obj.J p - fderiv ℝ (fun w ↦ obj.J (p.1, w)) p.2 dy) ≤
        Ly * ‖dy‖ ^ 2)
    (hτx : ∀ n : ℕ, Lx + τX ≤ τx n) (hτy : ∀ n : ℕ, Ly + τY ≤ τy n) :
    Antitone (fun n : ℕ ↦ obj.eval (seq n)) ∧
    (∃ (p_star : X × Y), obj.eval p_star ≤ obj.eval (seq 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (X × Y) (seq (φ k))) atTop
          (𝓝 (toWeakSpace ℝ (X × Y) p_star))) := by
  obtain ⟨m, hm⟩ := obj.f_bddBelow
  have hstep_all := sublevel_invariance_of_quad_bounds halg hτX hτY hLx hLy hτx hτy
  have hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := fun n ↦ (hstep_all n).2.2.1
  have hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := fun n ↦ (hstep_all n).2.2.2
  obtain ⟨hantitone, _, _⟩ :=
    sufficient_decrease halg hτX hτY hτx hτy hm hqx_traj hqy_traj
  have hseqComp := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hweak
  obtain ⟨_, ⟨p_star, hp_star, rfl⟩, φ, hφ, hlim⟩ := hseqComp
    (x := fun n ↦ toWeakSpace ℝ (X × Y) (seq n))
    (fun n ↦ Set.mem_image_of_mem _ (hstep_all n).1)
  exact ⟨hantitone, ⟨p_star, hp_star, φ, hφ, hlim⟩⟩

/-- **Theorem 4.1 (finite-dimensional convergence)**:
when `X` and `Y` are finite-dimensional and the sublevel set `S = {p | E p ≤ E (seq 0)}` is
bounded, any sequence `seq` generated by Algorithm 1 with step sizes `τx n ∈ [Lx + τX, τx_hi]`,
`τy n ∈ [Ly + τY, τy_hi]` (`0 < τX`, `0 ≤ τY`, covering `τY = 0`, where `Lx, Ly` are local
quadratic Taylor constants on `S` guaranteed by `obj.quad_bound_x` / `obj.quad_bound_y`)
satisfies:
1. `E(x_{n+1}, y_{n+1}) ≤ E(x_n, y_n)` for all `n`,
2. `seq` admits a convergent subsequence `(seq (φ k)) → p_*`, and
3. every limit point `p_*` of `seq` is a coordinate-wise critical point of `E`. -/
theorem alternating_descent_convergence_finiteDimensional
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {τx τy : ℕ → ℝ} {seq : ℕ → X × Y}
    (halg : IsAlternatingDescentSeq obj τx τy seq)
    (hbdd : Bornology.IsBounded {p : X × Y | obj.eval p ≤ obj.eval (seq 0)})
    {τX τY τx_hi τy_hi : ℝ} (hτX : 0 < τX) (hτY : 0 ≤ τY)
    (hτx_hi : ∀ n : ℕ, τx n ≤ τx_hi) (hτy_hi : ∀ n : ℕ, τy n ≤ τy_hi)
    (hstep : ∃ Lx Ly : ℝ,
      (∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dx : X,
        obj.g (obj.J (p.1 + dx, p.2) - obj.J p - fderiv ℝ (fun z ↦ obj.J (z, p.2)) p.1 dx) ≤
          Lx * ‖dx‖ ^ 2) ∧
      (∀ p ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)}, ∀ dy : Y,
        obj.g (obj.J (p.1, p.2 + dy) - obj.J p - fderiv ℝ (fun w ↦ obj.J (p.1, w)) p.2 dy) ≤
          Ly * ‖dy‖ ^ 2) ∧
      (∀ n : ℕ, Lx + τX ≤ τx n) ∧ (∀ n : ℕ, Ly + τY ≤ τy n)) :
    Antitone (fun n : ℕ ↦ obj.eval (seq n)) ∧
    (∃ (p_star : X × Y) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star)) ∧
    (∀ (p_star : X × Y) (φ : ℕ → ℕ),
      StrictMono φ → Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star) →
      IsCoordCriticalPoint obj.eval p_star) := by
  obtain ⟨Lx, Ly, hLx, hLy, hτx, hτy⟩ := hstep
  obtain ⟨m, hm⟩ := obj.f_bddBelow
  have hsublevel_compact : IsCompact {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le obj.eval_continuous continuous_const) hbdd
  have hstep_all := sublevel_invariance_of_quad_bounds halg hτX.le hτY hLx hLy hτx hτy
  have hqx_traj : ∀ n : ℕ, obj.g (obj.J ((seq (n + 1)).1, (seq n).2) - obj.J (seq n) -
      fderiv ℝ (fun z ↦ obj.J (z, (seq n).2)) (seq n).1 ((seq (n + 1)).1 - (seq n).1)) ≤
      Lx * ‖(seq (n + 1)).1 - (seq n).1‖ ^ 2 := fun n ↦ (hstep_all n).2.2.1
  have hqy_traj : ∀ n : ℕ, obj.g (obj.J (seq (n + 1)) - obj.J ((seq (n + 1)).1, (seq n).2) -
      fderiv ℝ (fun w ↦ obj.J ((seq (n + 1)).1, w)) (seq n).2 ((seq (n + 1)).2 - (seq n).2)) ≤
      Ly * ‖(seq (n + 1)).2 - (seq n).2‖ ^ 2 := fun n ↦ (hstep_all n).2.2.2
  obtain ⟨hantitone, _, _⟩ :=
    sufficient_decrease halg hτX.le hτY hτx hτy hm hqx_traj hqy_traj
  have hmem : ∀ n : ℕ, seq n ∈ {p : X × Y | obj.eval p ≤ obj.eval (seq 0)} :=
    fun n ↦ (hstep_all n).1
  obtain ⟨p_star, _, φ, hφ, hlim⟩ := hsublevel_compact.tendsto_subseq hmem
  refine ⟨hantitone, ⟨p_star, φ, hφ, hlim⟩, fun q_star ψ hψ hlim' ↦ ?_⟩
  refine limit_point_isCoordCriticalPoint halg hτX hτY hτx hτx_hi hτy hτy_hi
    hqx_traj hqy_traj hψ hlim' (fun u _ k ↦ ?_) (fun v _ k ↦ ?_)
  · simpa [add_sub_cancel] using hLx (seq (ψ k)) (hstep_all (ψ k)).1 (u - (seq (ψ k)).1)
  · simpa [add_sub_cancel] using
      hLy ((seq (ψ k + 1)).1, (seq (ψ k)).2) (hstep_all (ψ k)).2.1 (v - (seq (ψ k)).2)

/-- **Theorem 4.1 (finite-dimensional existence of admissible step-size
thresholds)**: when `X` and `Y` are finite-dimensional and the sublevel set
`S = {p | E p ≤ E p₀}` is bounded, there exist finite local quadratic Taylor constants
`Lx, Ly ≥ 0` on `S` (extracted directly from `obj.quad_bound_x` and `obj.quad_bound_y`) such that
every Algorithm 1 sequence `seq` starting at `seq 0 = p₀` with step sizes
`τx n ∈ [Lx + τX, τx_hi]` and `τy n ∈ [Ly + τY, τy_hi]` (`0 < τX`, `0 ≤ τY`) has nonincreasing
energy, admits a norm-convergent subsequence, and has every limit point coordinate-wise critical. -/
theorem exists_step_bounds_alternating_descent_finiteDimensional
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {obj : CompositeObjective X Y Z} {p₀ : X × Y}
    (hbdd : Bornology.IsBounded {p : X × Y | obj.eval p ≤ obj.eval p₀}) :
    ∃ Lx Ly : ℝ, 0 ≤ Lx ∧ 0 ≤ Ly ∧
      ∀ {τx τy : ℕ → ℝ} {seq : ℕ → X × Y} {τX τY τx_hi τy_hi : ℝ},
        seq 0 = p₀ →
        IsAlternatingDescentSeq obj τx τy seq →
        0 < τX → 0 ≤ τY →
        (∀ n : ℕ, Lx + τX ≤ τx n) → (∀ n : ℕ, τx n ≤ τx_hi) →
        (∀ n : ℕ, Ly + τY ≤ τy n) → (∀ n : ℕ, τy n ≤ τy_hi) →
        Antitone (fun n : ℕ ↦ obj.eval (seq n)) ∧
        (∃ (p_star : X × Y) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star)) ∧
        (∀ (p_star : X × Y) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 p_star) →
          IsCoordCriticalPoint obj.eval p_star) := by
  have hsublevel_compact : IsCompact {p : X × Y | obj.eval p ≤ obj.eval p₀} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le obj.eval_continuous continuous_const) hbdd
  obtain ⟨Lx, hLx_nonneg, hLx⟩ := obj.quad_bound_x _ hsublevel_compact
  obtain ⟨Ly, hLy_nonneg, hLy⟩ := obj.quad_bound_y _ hsublevel_compact
  refine ⟨Lx, Ly, hLx_nonneg, hLy_nonneg, ?_⟩
  intro τx τy seq τX τY τx_hi τy_hi h0 halg hτX hτY hτx hτx_hi hτy hτy_hi
  subst h0
  exact alternating_descent_convergence_finiteDimensional
    halg hbdd hτX hτY hτx_hi hτy_hi ⟨Lx, Ly, hLx, hLy, hτx, hτy⟩

/-- **Theorem 4.1 item 2 (weak subsequence extraction in separable Hilbert spaces)**:
any bounded sequence in a separable real Hilbert space `H` admits a weakly convergent
subsequence (`⟪seq (φ k), w⟫_ℝ → ⟪p_*, w⟫_ℝ` for every `w ∈ H`). -/
theorem exists_weak_subseq_of_bounded_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {u : ℕ → H} {R : ℝ} (hu : ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (u_star : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : H, Tendsto (fun k : ℕ ↦ inner ℝ (u (φ k)) w) atTop (𝓝 (inner ℝ u_star w)) := by
  let toW : H → WeakDual ℝ H := fun x ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)
  have hmem :
      ∀ n : ℕ, toW (u n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    simpa [toW, LinearIsometryEquiv.norm_map] using hu n
  obtain ⟨ℓ, _, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) R hmem
  let u_star : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ℓ)
  refine ⟨u_star, φ, hφ, fun w ↦ ?_⟩
  have hev := ((WeakDual.eval_continuous w).tendsto ℓ).comp hlim
  have hact : ℓ w = inner ℝ u_star w := by
    dsimp [u_star]
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  rwa [hact] at hev

end CriticalPointConvergence

/-! ### Example 4.2: Two-Axis Sharpness Counterexample -/

section TwoAxisExample

/-- Objective function `E_ex(x, y) = max(x, y) + x² + y²` from Example 4.2
(line 318 of `arXiv:1804.09991v2`). -/
def twoAxisFun (p : ℝ × ℝ) : ℝ :=
  max p.1 p.2 + p.1 ^ 2 + p.2 ^ 2

theorem twoAxisFun_convex : ConvexOn ℝ Set.univ twoAxisFun := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, twoAxisFun]
  have hmax : max (a * x₁ + b * x₂) (a * y₁ + b * y₂) ≤
      a * max x₁ y₁ + b * max x₂ y₂ :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hsqx : (a * x₁ + b * x₂) ^ 2 ≤ a * x₁ ^ 2 + b * x₂ ^ 2 := by
    have hdiff : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 =
        a * b * (x₁ - x₂) ^ 2 := by
      calc
        a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2
            = (a + b) * (a * x₁ ^ 2 + b * x₂ ^ 2) - (a * x₁ + b * x₂) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x₁ - x₂) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]
  have hsqy : (a * y₁ + b * y₂) ^ 2 ≤ a * y₁ ^ 2 + b * y₂ ^ 2 := by
    have hdiff : a * y₁ ^ 2 + b * y₂ ^ 2 - (a * y₁ + b * y₂) ^ 2 =
        a * b * (y₁ - y₂) ^ 2 := by
      calc
        a * y₁ ^ 2 + b * y₂ ^ 2 - (a * y₁ + b * y₂) ^ 2
            = (a + b) * (a * y₁ ^ 2 + b * y₂ ^ 2) - (a * y₁ + b * y₂) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (y₁ - y₂) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y₁ - y₂))]
  linarith

theorem twoAxisFun_bddBelow : ∀ p : ℝ × ℝ, -(1 / 2 : ℝ) ≤ twoAxisFun p := by
  intro ⟨x, y⟩
  dsimp [twoAxisFun]
  have hx : -(1 / 4 : ℝ) ≤ x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have hy : -(1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  linarith [le_max_left x y]

/-- Instantiation of `CompositeObjective` on `twoAxisFun` (`f = twoAxisFun`, `g = 0`, `J = 0`). -/
noncomputable def twoAxisObj : CompositeObjective ℝ ℝ ℝ where
  f := twoAxisFun
  g := fun _ ↦ 0
  J := fun _ ↦ 0
  f_convex := twoAxisFun_convex
  f_bddBelow := ⟨-(1 / 2), twoAxisFun_bddBelow⟩
  g_nonneg := fun _ ↦ le_rfl
  g_smul := fun _ _ ↦ by simp
  g_add_le := fun _ _ ↦ by simp
  g_lip := ⟨0, le_rfl, fun _ ↦ by simp⟩
  J_contDiff := contDiff_const
  quad_bound_x := fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  quad_bound_y := fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

@[simp]
theorem twoAxisObj_eval (p : ℝ × ℝ) : twoAxisObj.eval p = max p.1 p.2 + p.1 ^ 2 + p.2 ^ 2 := by
  simp [CompositeObjective.eval, twoAxisObj, twoAxisFun]

/-- The constant sequence `(0, 0)` is a valid output of Algorithm 1 on `twoAxisObj` for every
nonnegative step-size schedule `τx, τy`. -/
theorem twoAxisObj_isAlternatingDescentSeq_zero {τx τy : ℕ → ℝ}
    (hτ : ∀ n : ℕ, 0 ≤ τx n ∧ 0 ≤ τy n) :
    IsAlternatingDescentSeq twoAxisObj τx τy (fun _ : ℕ ↦ ((0 : ℝ), (0 : ℝ))) := by
  refine ⟨hτ, fun n u ↦ ?_, fun n v ↦ ?_⟩
  · dsimp [twoAxisObj, twoAxisFun]
    simp only [max_self, sub_zero, sub_self, sq, mul_zero, add_zero, abs_zero]
    have hmax : 0 ≤ max u 0 := le_max_right u 0
    have h1 : 0 ≤ τx n * (|u| * |u|) := mul_nonneg (hτ n).1 (mul_self_nonneg _)
    nlinarith [mul_self_nonneg u]
  · dsimp [twoAxisObj, twoAxisFun]
    simp only [max_self, sub_zero, sub_self, sq, mul_zero, add_zero, abs_zero]
    have hmax : 0 ≤ max 0 v := le_max_left 0 v
    have h2 : 0 ≤ τy n * (|v| * |v|) := mul_nonneg (hτ n).2 (mul_self_nonneg _)
    nlinarith [mul_self_nonneg v]

/-- `(0, 0)` is a coordinate-wise critical point of `twoAxisObj.eval`. -/
theorem twoAxisObj_isCoordCriticalPoint_zero :
    IsCoordCriticalPoint twoAxisObj.eval (0, 0) := by
  rw [isCoordCriticalPoint_def]
  refine ⟨isCriticalPoint_of_isLocalMin (Eventually.of_forall fun x ↦ ?_),
    isCriticalPoint_of_isLocalMin (Eventually.of_forall fun y ↦ ?_)⟩
  · simp only [twoAxisObj_eval, max_self, sq, mul_zero, add_zero]
    nlinarith [le_max_right x (0 : ℝ), mul_self_nonneg x]
  · simp only [twoAxisObj_eval, max_self, sq, mul_zero, add_zero]
    nlinarith [le_max_left (0 : ℝ) y, mul_self_nonneg y]

/-- **Sharp classification for Example 4.2**: `(-1/4, -1/4)` is the unique joint critical point
(and unique global minimizer) of `E_ex(x, y) = max(x, y) + x² + y²`. -/
theorem twoAxisObj_isCriticalPoint_iff (p : ℝ × ℝ) :
    IsCriticalPoint twoAxisObj.eval p ↔ p = (-(1 / 4 : ℝ), -(1 / 4 : ℝ)) := by
  have heq : twoAxisObj.eval = twoAxisFun := funext twoAxisObj_eval
  rw [heq, ConvexOn.isCriticalPoint_iff_forall_le twoAxisFun_convex p]
  constructor
  · intro hmin
    have h1 := hmin (-(1 / 4), -(1 / 4))
    rcases p with ⟨x, y⟩
    simp only [twoAxisFun, max_self] at h1
    have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
    have hsq : (x + 1 / 4) ^ 2 + (y + 1 / 4) ^ 2 ≤ 0 := by nlinarith
    have hx : x = -(1 / 4) := by nlinarith [sq_nonneg (x + 1 / 4), sq_nonneg (y + 1 / 4)]
    have hy : y = -(1 / 4) := by nlinarith [sq_nonneg (x + 1 / 4), sq_nonneg (y + 1 / 4)]
    exact Prod.ext hx hy
  · rintro rfl ⟨x, y⟩
    simp only [twoAxisFun, max_self]
    have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
    nlinarith [sq_nonneg (x + 1 / 4), sq_nonneg (y + 1 / 4)]

/-- `(0, 0)` is NOT a joint critical point of `twoAxisObj.eval`. -/
theorem twoAxisObj_not_isCriticalPoint_zero :
    ¬ IsCriticalPoint twoAxisObj.eval (0, 0) := by
  rw [twoAxisObj_isCriticalPoint_iff]
  norm_num

/-- **Erratum counterexample (`master.tex:324`)**: `(-1/2, -1/2)` is NOT a critical point of
`twoAxisObj.eval` (`E(-1/2, -1/2) = 0 > -1/8 = E(-1/4, -1/4)`). -/
theorem twoAxisObj_not_isCriticalPoint_neg_half :
    ¬ IsCriticalPoint twoAxisObj.eval (-(1 / 2 : ℝ), -(1 / 2 : ℝ)) := by
  rw [twoAxisObj_isCriticalPoint_iff]
  norm_num

end TwoAxisExample

end CompositeModel

end Papers.arxiv_1804_09991
