module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v1), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05165.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import PaperLib.Analysis.Convex.LogConvex
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convexity Lemmas and Hessian Positivity Proofs for SCP Trajectory Design

Formalizes Lemma 1 (`lem:lem1`), Proposition 1 (`lem:Proposition1`), Appendix B (`subsec:AppendA`)
`2 × 2` Hessian decomposition `∇²h = M₁ + M₂` (eq. (38)–(40)) with exact partial-derivative
identification, Appendix C (`subsec:Apx_Prop1`) `3 × 3` Sylvester positive-definiteness proof for
`∇²c = (1 + q h)^{-2} (P + Q)` (eq. (41)–(49)) instantiated on `f(x) = (1+x)⁻¹`, `g(y) = y⁻¹`,
`h(d) = d^(-λ)`, and convexity, strict convexity, strict monotonicity, and exact first derivatives
of eq. (32c)–(32f), eq. (33), and Section V-C (`subsec:Opt_alt`). Corresponds to
`arXiv:1806.05165v1` (`TrajectoryDesign.tex`). Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real Matrix InnerProductSpace ComplexOrder

/-! ### 1. Composition Helpers, Lemma 1 (`lem:lem1`), and Appendix B (`subsec:AppendA`) -/

private lemma strictMono_log_one_add_exp :
    StrictMono (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := fun _ _ huv ↦
  Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr huv])

private lemma strictConvexOn_log_one_add_exp :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.log (1 + Real.exp u)) :=
    (continuous_const.add Real.continuous_exp).log fun x ↦
      (add_pos zero_lt_one (Real.exp_pos x)).ne'
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  have hderiv : deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u)) =
      fun u ↦ Real.exp u / (1 + Real.exp u) :=
    funext fun u ↦ (((Real.hasDerivAt_exp u).const_add 1).log (by positivity)).deriv
  rw [hderiv]; intro u v huv
  have heu := Real.exp_pos u; have hev := Real.exp_pos v; have helt := Real.exp_lt_exp.mpr huv
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma strictMono_log_add_exp {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictMono (fun u : ℝ ↦ Real.log (τ + Real.exp u)) := fun u _ huv ↦
  Real.log_lt_log (by linarith [Real.exp_pos u]) (by linarith [Real.exp_lt_exp.mpr huv])

private lemma convexOn_log_add_exp {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (τ + Real.exp u)) := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · have hid : (fun u : ℝ ↦ Real.log (0 + Real.exp u)) = id := by ext u; simp
    rw [hid]; exact convexOn_id convex_univ
  · have heq : (fun u : ℝ ↦ Real.log (τ + Real.exp u)) =
        fun u ↦ Real.log τ + Real.log (1 + Real.exp (u - Real.log τ)) := by
      ext u; rw [← Real.log_mul hτpos.ne' (by positivity), mul_add, mul_one, Real.exp_sub,
        Real.exp_log hτpos, mul_div_cancel₀ _ hτpos.ne']
    rw [heq]; refine (convexOn_const _ convex_univ).add ?_
    have haff : (fun u : ℝ ↦ Real.log (1 + Real.exp (u - Real.log τ))) =
        (fun t : ℝ ↦ Real.log (1 + Real.exp t)) ∘
          (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (Real.log τ)) := by ext u; simp
    rw [haff]; exact strictConvexOn_log_one_add_exp.convexOn.comp_affineMap _

private lemma strictConvexOn_congr_set {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s t : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) (h : s = t) : StrictConvexOn ℝ t f :=
  h ▸ hf

private lemma strictConvexOn_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun x ↦ c * f x) :=
  ⟨hf.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    have h2 := hf.2 hx hy hxy ha hb hab; simp only [smul_eq_mul] at h2 ⊢; nlinarith⟩

private lemma strictConvexOn_comp_strictMono_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {u : E → ℝ} {φ : ℝ → ℝ} (hφ_mono : StrictMono φ)
    (hφ_cvx : ConvexOn ℝ Set.univ φ) (hu : StrictConvexOn ℝ s u) :
    StrictConvexOn ℝ s (fun x ↦ φ (u x)) :=
  ⟨hu.1, fun _ hx _ hy hxy _ _ ha hb hab ↦
    (hφ_mono (hu.2 hx hy hxy ha hb hab)).trans_le
      (hφ_cvx.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab)⟩

private lemma strictConvexOn_comp_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s : Set F} {f : F → ℝ} (hf : StrictConvexOn ℝ s f)
    (A : E →ᵃ[ℝ] F) (hA : Function.Injective A) :
    StrictConvexOn ℝ (A ⁻¹' s) (fun x ↦ f (A x)) := by
  refine ⟨hf.1.affine_preimage A, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb : A (a • x + b • y) = a • A x + b • A y := by
    rw [← vsub_eq_zero_iff_eq]
    have h1 : a • x + b • y = b • (y -ᵥ x) +ᵥ x := by
      rw [vsub_eq_sub, vadd_eq_add, smul_sub]
      calc a • x + b • y = (a + b) • x + b • y - b • x := by rw [add_smul]; abel
        _ = b • y - b • x + x := by rw [hab, one_smul]; abel
    rw [h1, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub]
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub]
    calc b • A y - b • A x + A x - (a • A x + b • A y) = (1 - a - b) • A x := by
          rw [sub_smul, sub_smul, one_smul]; abel
      _ = 0 := by rw [show 1 - a - b = 0 by linarith, zero_smul]
  dsimp only; rw [hcomb]; exact hf.2 hx hy (fun h ↦ hxy (hA h)) ha hb hab

private lemma strictConvexOn_prod_add {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {sx : Set E} {sy : Set F} {u : E → ℝ} {v : F → ℝ}
    (hu : StrictConvexOn ℝ sx u) (hv : StrictConvexOn ℝ sy v) :
    StrictConvexOn ℝ (sx ×ˢ sy) (fun p : E × F ↦ u p.1 + v p.2) := by
  refine ⟨hu.1.prod hv.1, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  change u (a • p.1 + b • q.1) + v (a • p.2 + b • q.2) < a * (u p.1 + v p.2) + b * (u q.1 + v q.2)
  rcases eq_or_ne p.1 q.1 with h1 | h1
  · have hu_eq : u (a • p.1 + b • q.1) = a * u p.1 + b * u q.1 := by
      rw [← h1, ← add_smul, hab, one_smul, ← add_mul, hab, one_mul]
    have h2 := hv.2 hp.2 hq.2 (fun h2 ↦ hpq (Prod.ext h1 h2)) ha hb hab
    simp only [smul_eq_mul] at h2; linarith
  · have hv_le : v (a • p.2 + b • q.2) ≤ a * v p.2 + b * v q.2 :=
      hv.convexOn.2 hp.2 hq.2 ha.le hb.le hab
    have h2 := hu.2 hp.1 hq.1 h1 ha hb hab; simp only [smul_eq_mul] at h2; linarith

/-- **Lemma 1 (`lem:lem1`, general form)**: if `φ > 0` on `s` and `log ∘ φ` is convex on `s`,
then `x ↦ log(1 + φ x)` is convex on `s`. -/
theorem convexOn_log_one_add_of_convexOn_log {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {φ : E → ℝ} (hpos : ∀ x ∈ s, 0 < φ x)
    (hlog : ConvexOn ℝ s (fun x ↦ Real.log (φ x))) :
    ConvexOn ℝ s (fun x ↦ Real.log (1 + φ x)) := by
  have hlc := Convex.ConvexOn.logConvexOn_of_log hpos hlog
  exact ((Convex.logConvexOn_const hlc.convex zero_le_one).add hlc).convexOn_log
    fun x hx ↦ by linarith [hpos x hx]

/-- **Lemma 1 (`lem:lem1`)**: if `f(x) > 0` on `sx`, `g(y) > 0` on `sy`, and
`ĥ(x, y) = log(f(x) g(y))` is convex on `sx ×ˢ sy`, then `h(x, y) = log(1 + f(x) g(y))` is
convex on `sx ×ˢ sy`. -/
theorem convexOn_log_one_add_mul {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {sx : Set E} {sy : Set F} {f : E → ℝ} {g : F → ℝ}
    (hf : ∀ x ∈ sx, 0 < f x) (hg : ∀ y ∈ sy, 0 < g y)
    (hhat : ConvexOn ℝ (sx ×ˢ sy) (fun p : E × F ↦ Real.log (f p.1 * g p.2))) :
    ConvexOn ℝ (sx ×ˢ sy) (fun p : E × F ↦ Real.log (1 + f p.1 * g p.2)) :=
  convexOn_log_one_add_of_convexOn_log (fun p hp ↦ mul_pos (hf p.1 hp.1) (hg p.2 hp.2)) hhat

/-- **Strict convexity variant of Lemma 1 (`lem:lem1`)**: if `f(x) > 0`, `g(y) > 0`, and
`log(f(x) g(y))` is strictly convex on `sx ×ˢ sy`, then `log(1 + f(x) g(y))` is strictly convex
on `sx ×ˢ sy`. -/
theorem strictConvexOn_log_one_add_mul {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {sx : Set E} {sy : Set F} {f : E → ℝ} {g : F → ℝ}
    (hf : ∀ x ∈ sx, 0 < f x) (hg : ∀ y ∈ sy, 0 < g y)
    (hhat : StrictConvexOn ℝ (sx ×ˢ sy) (fun p : E × F ↦ Real.log (f p.1 * g p.2))) :
    StrictConvexOn ℝ (sx ×ˢ sy) (fun p : E × F ↦ Real.log (1 + f p.1 * g p.2)) :=
  (strictConvexOn_comp_strictMono_convexOn strictMono_log_one_add_exp
    strictConvexOn_log_one_add_exp.convexOn hhat).congr fun p hp ↦ by
      dsimp only; rw [Real.exp_log (mul_pos (hf p.1 hp.1) (hg p.2 hp.2))]

/-- First summand `M₁` in the Appendix B (`subsec:AppendA`) `2 × 2` Hessian decomposition. -/
@[expose] noncomputable def appendixBM1 (f fx fxx g gy gyy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g ^ 2 * (fxx * f - fx ^ 2) / (1 + f * g) ^ 2, 0;
     0, f ^ 2 * (gyy * g - gy ^ 2) / (1 + f * g) ^ 2]
lemma appendixBM1_def (f fx fxx g gy gyy : ℝ) : appendixBM1 f fx fxx g gy gyy =
    !![g ^ 2 * (fxx * f - fx ^ 2) / (1 + f * g) ^ 2, 0;
       0, f ^ 2 * (gyy * g - gy ^ 2) / (1 + f * g) ^ 2] := rfl

/-- Second summand `M₂` in the Appendix B (`subsec:AppendA`) `2 × 2` Hessian decomposition. -/
@[expose] noncomputable def appendixBM2 (f fx fxx g gy gyy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fxx * g / (1 + f * g) ^ 2, fx * gy / (1 + f * g) ^ 2;
     fx * gy / (1 + f * g) ^ 2, gyy * f / (1 + f * g) ^ 2]
lemma appendixBM2_def (f fx fxx g gy gyy : ℝ) : appendixBM2 f fx fxx g gy gyy =
    !![fxx * g / (1 + f * g) ^ 2, fx * gy / (1 + f * g) ^ 2;
       fx * gy / (1 + f * g) ^ 2, gyy * f / (1 + f * g) ^ 2] := rfl

/-- Hessian matrix `∇²h` of `h(x, y) = log(1 + f(x) g(y))` in Appendix B (`subsec:AppendA`). -/
@[expose] noncomputable def appendixBHessian (f fx fxx g gy gyy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(g ^ 2 * (fxx * f - fx ^ 2) + fxx * g) / (1 + f * g) ^ 2, fx * gy / (1 + f * g) ^ 2;
     fx * gy / (1 + f * g) ^ 2, (f ^ 2 * (gyy * g - gy ^ 2) + gyy * f) / (1 + f * g) ^ 2]
lemma appendixBHessian_def (f fx fxx g gy gyy : ℝ) : appendixBHessian f fx fxx g gy gyy =
    !![(g ^ 2 * (fxx * f - fx ^ 2) + fxx * g) / (1 + f * g) ^ 2, fx * gy / (1 + f * g) ^ 2;
       fx * gy / (1 + f * g) ^ 2, (f ^ 2 * (gyy * g - gy ^ 2) + gyy * f) / (1 + f * g) ^ 2] := rfl

/-- Appendix B decomposition `∇²h = M₁ + M₂`. -/
theorem appendixBHessian_eq_add (f fx fxx g gy gyy : ℝ) :
    appendixBHessian f fx fxx g gy gyy =
      appendixBM1 f fx fxx g gy gyy + appendixBM2 f fx fxx g gy gyy := by
  rw [appendixBHessian_def, appendixBM1_def, appendixBM2_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_div]

/-- `2 × 2` determinant sum formula `det(A + B) = det(A) + det(B) + tr(A† B)` used in
Appendix B (`subsec:AppendA`). -/
theorem det_add_eq_det_add_det_add_trace_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).det = A.det + B.det + (A.adjugate * B).trace := by
  simp only [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private lemma appendixBHessian_isHermitian (f fx fxx g gy gyy : ℝ) :
    (appendixBHessian f fx fxx g gy gyy).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [appendixBHessian_def]

private lemma posSemidef_fin_two_of_diag_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M.IsHermitian) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : 0 ≤ M.det) :
    M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v ↦ ?_⟩
  rw [Matrix.det_fin_two] at hdet
  have hsym10 : M 1 0 = M 0 1 := by simpa using (congrFun (congrFun hsymm 1) 0).symm
  have hquad : star v ⬝ᵥ M *ᵥ v = M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym10]; ring
  rw [hsym10] at hdet; rw [hquad]
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · have hb : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1)]
    rw [← h0, hb]; nlinarith [sq_nonneg (v 1)]
  · have hid : M 0 0 * (M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2) =
        (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * v 1 ^ 2 := by ring
    exact nonneg_of_mul_nonneg_right (hid ▸ add_nonneg (sq_nonneg _)
      (mul_nonneg hdet (sq_nonneg _))) hpos

/-- Appendix B (`subsec:AppendA`): `∇²h` is symmetric, has `0 ≤ det(M₁)`, `0 ≤ det(M₂)`,
`0 ≤ tr(M₁† M₂)`, `0 ≤ det(∇²h)`, `0 ≤ tr(∇²h)`, and is positive semidefinite. -/
theorem appendixBHessian_posSemidef {f fx fxx g gy gyy : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hfx : fx ^ 2 ≤ fxx * f) (hgy : gy ^ 2 ≤ gyy * g) :
    0 ≤ (appendixBM1 f fx fxx g gy gyy).det ∧ 0 ≤ (appendixBM2 f fx fxx g gy gyy).det ∧
    0 ≤ ((appendixBM1 f fx fxx g gy gyy).adjugate * appendixBM2 f fx fxx g gy gyy).trace ∧
    0 ≤ (appendixBHessian f fx fxx g gy gyy).det ∧
    0 ≤ (appendixBHessian f fx fxx g gy gyy).trace ∧
    (appendixBHessian f fx fxx g gy gyy).PosSemidef := by
  have hfxx : 0 ≤ fxx := by nlinarith [sq_nonneg fx]
  have hgyy : 0 ≤ gyy := by nlinarith [sq_nonneg gy]
  have hden : 0 < (1 + f * g) ^ 2 := by positivity
  have hm1 : 0 ≤ (appendixBM1 f fx fxx g gy gyy).det := by
    simp only [appendixBM1_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := div_nonneg (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hfx)) hden.le
    have h2 := div_nonneg (mul_nonneg (sq_nonneg f) (sub_nonneg.mpr hgy)) hden.le
    exact sub_nonneg.mpr (by nlinarith)
  have hm2 : 0 ≤ (appendixBM2 f fx fxx g gy gyy).det := by
    simp only [appendixBM2_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sq]
    refine div_nonneg ?_ (mul_nonneg hden.le hden.le)
    have hmul : (fxx * g) * (gyy * f) = (fxx * f) * (gyy * g) := by ring
    have hsq : (fx * gy) ^ 2 = fx ^ 2 * gy ^ 2 := by ring
    nlinarith [sq_nonneg fx, sq_nonneg gy]
  have htr_adj :
      0 ≤ ((appendixBM1 f fx fxx g gy gyy).adjugate * appendixBM2 f fx fxx g gy gyy).trace := by
    simp only [appendixBM1_def, appendixBM2_def, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg f) (sub_nonneg.mpr hgy)) hden.le)
      (div_nonneg (mul_nonneg hfxx hg.le) hden.le)
    have h2 := mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hfx)) hden.le)
      (div_nonneg (mul_nonneg hgyy hf.le) hden.le)
    linarith
  have hdet : 0 ≤ (appendixBHessian f fx fxx g gy gyy).det := by
    rw [appendixBHessian_eq_add, det_add_eq_det_add_det_add_trace_adjugate_mul]; linarith
  have h00 : 0 ≤ appendixBHessian f fx fxx g gy gyy 0 0 := by
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_zero]
    exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hfx))
      (mul_nonneg hfxx hg.le)) hden.le
  have h11 : 0 ≤ appendixBHessian f fx fxx g gy gyy 1 1 := by
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg f) (sub_nonneg.mpr hgy))
      (mul_nonneg hgyy hf.le)) hden.le
  have htr : 0 ≤ (appendixBHessian f fx fxx g gy gyy).trace := by
    rw [Matrix.trace_fin_two]; linarith
  exact ⟨hm1, hm2, htr_adj, hdet, htr,
    posSemidef_fin_two_of_diag_det (appendixBHessian_isHermitian _ _ _ _ _ _) h00 h11 hdet⟩

/-- Strict positive-definiteness criterion for the Appendix B `2 × 2` Hessian when `log f` and
`log g` are strictly convex (`fx² < fxx f` and `gy² < gyy g`). -/
theorem appendixBHessian_posDef {f fx fxx g gy gyy : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hfx : fx ^ 2 < fxx * f) (hgy : gy ^ 2 < gyy * g) :
    (appendixBHessian f fx fxx g gy gyy).PosDef := by
  rw [(appendixBHessian_isHermitian f fx fxx g gy gyy).posDef_fin_two_iff_trace_pos_and_det_pos]
  have hfxx : 0 < fxx := by nlinarith [sq_nonneg fx]
  have hgyy : 0 < gyy := by nlinarith [sq_nonneg gy]
  have hden : 0 < (1 + f * g) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · simp only [appendixBHessian_def, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact add_pos (div_pos (by positivity) hden) (div_pos (by positivity) hden)
  · rw [appendixBHessian_eq_add, det_add_eq_det_add_det_add_trace_adjugate_mul]
    have hpsd := appendixBHessian_posSemidef hf hg hfx.le hgy.le
    have hm1 : 0 < (appendixBM1 f fx fxx g gy gyy).det := by
      simp only [appendixBM1_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 := div_pos (mul_pos (sq_pos_of_pos hg) (sub_pos.mpr hfx)) hden
      have h2 := div_pos (mul_pos (sq_pos_of_pos hf) (sub_pos.mpr hgy)) hden
      exact sub_pos.mpr (by nlinarith)
    linarith [hpsd.2.1, hpsd.2.2.1]

/-- Exact second partial derivatives of `h(x, y) = log(1 + f(x) g(y))` match the four entries of
`appendixBHessian (f x) (f' x) (f'' x) (g y) (g' y) (g'' y)` (Appendix B, `subsec:AppendA`). -/
theorem appendixBHessian_of_hasDerivAt {f f' f'' g g' g'' : ℝ → ℝ} {x y : ℝ}
    (hf : 0 < f x) (hg : 0 < g y)
    (hf1 : HasDerivAt f (f' x) x) (hf2 : HasDerivAt f' (f'' x) x)
    (hg1 : HasDerivAt g (g' y) y) (hg2 : HasDerivAt g' (g'' y) y) :
    HasDerivAt (fun t ↦ f' t * g y / (1 + f t * g y))
      (appendixBHessian (f x) (f' x) (f'' x) (g y) (g' y) (g'' y) 0 0) x ∧
    HasDerivAt (fun s ↦ f' x * g s / (1 + f x * g s))
      (appendixBHessian (f x) (f' x) (f'' x) (g y) (g' y) (g'' y) 0 1) y ∧
    HasDerivAt (fun t ↦ f t * g' y / (1 + f t * g y))
      (appendixBHessian (f x) (f' x) (f'' x) (g y) (g' y) (g'' y) 1 0) x ∧
    HasDerivAt (fun s ↦ f x * g' s / (1 + f x * g s))
      (appendixBHessian (f x) (f' x) (f'' x) (g y) (g' y) (g'' y) 1 1) y := by
  have hden : 1 + f x * g y ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (hf2.mul_const (g y)).div ((hf1.mul_const (g y)).const_add 1) hden
    refine h.congr_deriv ?_
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [hden]; ring
  · have h := (hg1.const_mul (f' x)).div ((hg1.const_mul (f x)).const_add 1) hden
    refine h.congr_deriv ?_
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden]; ring
  · have h := (hf1.mul_const (g' y)).div ((hf1.mul_const (g y)).const_add 1) hden
    refine h.congr_deriv ?_
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden]; ring
  · have h := (hg2.const_mul (f x)).div ((hg1.const_mul (f x)).const_add 1) hden
    refine h.congr_deriv ?_
    simp only [appendixBHessian_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hden]; ring

/-- Exact determinant formula for the Appendix B (`subsec:AppendA`) matrix `M₂`:
`det(M₂) = ((1 + f g)⁴)⁻¹ ((f'' f)(g'' g) - (f' g')²)`. -/
theorem appendixBM2_det_eq (f fx fxx g gy gyy : ℝ) :
    (appendixBM2 f fx fxx g gy gyy).det =
      ((1 + f * g) ^ 4)⁻¹ * ((fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2) := by
  simp only [appendixBM2_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
    show (1 + f * g) ^ 2 * (1 + f * g) ^ 2 = (1 + f * g) ^ 4 by ring, div_eq_inv_mul]
  ring

/-- **Counterexample to the printed exponent in `det(M₂)` (`TrajectoryDesign.tex`, line 1495)**:
for the genuine strictly log-convex functions `f(x) = (1 + x)⁻¹` and `g(y) = y⁻¹` at
`(x, y) = (0, 1)`, `det(M₂) = 3/16` whereas the printed formula
`(1 + f g)⁻² ((f'' f)(g'' g) - f'² g'²)` evaluates to `3/4 ≠ 3/16`. -/
theorem exists_counterexample_appendixB_detM2_exponent :
    ∃ (x y f fx fxx g gy gyy : ℝ),
      -1 < x ∧ 0 < y ∧ f = (1 + x)⁻¹ ∧ g = y⁻¹ ∧
      0 < f ∧ 0 < g ∧ fx ^ 2 < fxx * f ∧ gy ^ 2 < gyy * g ∧
      HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) fx x ∧
      HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) fxx x ∧
      HasDerivAt (fun s : ℝ ↦ s⁻¹) gy y ∧
      HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) gyy y ∧
      (appendixBM2 f fx fxx g gy gyy).det =
        ((1 + f * g) ^ 4)⁻¹ * ((fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2) ∧
      (appendixBM2 f fx fxx g gy gyy).det ≠
        ((1 + f * g) ^ 2)⁻¹ * ((fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2) := by
  refine ⟨0, 1, 1, -1, 2, 1, -1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, appendixBM2_det_eq 1 (-1) 2 1 (-1) 2, ?_⟩
  · have h := ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).inv (by norm_num)
    exact h.congr_deriv (by norm_num)
  · have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).pow 2).inv (by norm_num)).neg
    exact h.congr_deriv (by norm_num)
  · have h := (hasDerivAt_id' (1 : ℝ)).inv (by norm_num)
    exact h.congr_deriv (by norm_num)
  · have h := (((hasDerivAt_id' (1 : ℝ)).pow 2).inv (by norm_num)).neg
    exact h.congr_deriv (by norm_num)
  · rw [appendixBM2_det_eq]; norm_num

/-! ### 2. Proposition 1 (`lem:Proposition1`) and Appendix C (`subsec:Apx_Prop1`) -/

/-- Function `c(x, y, d) = log(1 + ((1/(1+x))(1/y) + τ) / d^λ)` of Proposition 1
(`lem:Proposition1`). -/
@[expose] noncomputable def propC (τ lam x y d : ℝ) : ℝ :=
  Real.log (1 + ((1 / (1 + x)) * (1 / y) + τ) / d ^ lam)
lemma propC_def (τ lam x y d : ℝ) :
    propC τ lam x y d = Real.log (1 + ((1 / (1 + x)) * (1 / y) + τ) / d ^ lam) := rfl

/-- Open domain `{ (x, y, d) | -1 < x ∧ 0 < y ∧ 0 < d }` of `propC`. -/
@[expose] def propCDomain : Set (ℝ × ℝ × ℝ) := {p | -1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}
lemma propCDomain_def : propCDomain = {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} := rfl

private lemma strictConvexOn_neg_log_one_add :
    StrictConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun x : ℝ ↦ -Real.log (1 + x)) := by
  refine ⟨convex_Ioi (-1 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconc := strictConcaveOn_log_Ioi.2 (x := 1 + x) (y := 1 + y)
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy])) (fun h ↦ hxy (add_left_cancel h)) ha hb hab
  have haff : a • (1 + x) + b • (1 + y) = 1 + (a * x + b * y) := by
    simp only [smul_eq_mul]; linear_combination hab
  change -Real.log (1 + (a • x + b • y)) < a • (-Real.log (1 + x)) + b • (-Real.log (1 + y))
  rw [haff] at hconc; simp only [smul_eq_mul] at hconc ⊢; linarith

/-- **Proposition 1 (`lem:Proposition1`, strict convexity)**: for any `τ ≥ 0` and `λ > 0`,
`c(x, y, d) = log(1 + ((1/(1+x))(1/y) + τ) / d^λ)` is strictly convex on
`(-1, ∞) × (0, ∞) × (0, ∞)`. -/
theorem strictConvexOn_propC {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam) :
    StrictConvexOn ℝ propCDomain (fun p : ℝ × ℝ × ℝ ↦ propC τ lam p.1 p.2.1 p.2.2) := by
  have hdom : propCDomain = (Set.Ioi (-1 : ℝ)) ×ˢ ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))) := by
    ext p; simp [propCDomain_def]
  rw [hdom]
  have huv : StrictConvexOn ℝ ((Set.Ioi (-1 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)))
      (fun q : ℝ × ℝ ↦ -Real.log (1 + q.1) - Real.log q.2) := by
    simpa [sub_eq_add_neg] using
      strictConvexOn_prod_add strictConvexOn_neg_log_one_add strictConcaveOn_log_Ioi.neg
  have hq : StrictConvexOn ℝ ((Set.Ioi (-1 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)))
      (fun q : ℝ × ℝ ↦ Real.log ((1 / (1 + q.1)) * (1 / q.2) + τ)) :=
    (strictConvexOn_comp_strictMono_convexOn (strictMono_log_add_exp hτ)
      (convexOn_log_add_exp hτ) huv).congr fun q hq ↦ by
        dsimp only; rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (by linarith [Set.mem_Ioi.mp hq.1]),
          Real.exp_log (Set.mem_Ioi.mp hq.2), one_div, one_div, add_comm]
  have hlam_log : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun d : ℝ ↦ -lam * Real.log d) :=
    (strictConvexOn_smul hlam strictConcaveOn_log_Ioi.neg).congr fun _ _ ↦ by
      dsimp only; simp [neg_mul]
  have hcomp3 := strictConvexOn_comp_strictMono_convexOn strictMono_log_one_add_exp
    strictConvexOn_log_one_add_exp.convexOn (strictConvexOn_prod_add hq hlam_log)
  let φ : (ℝ × ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
    ((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ).toAffineMap
  have hpre : φ ⁻¹' (((Set.Ioi (-1 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))) ×ˢ (Set.Ioi (0 : ℝ))) =
      (Set.Ioi (-1 : ℝ)) ×ˢ ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))) := by
    ext p; simp [φ, LinearEquiv.prodAssoc]
  refine (strictConvexOn_congr_set
    (strictConvexOn_comp_affineMap hcomp3 φ (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.injective)
      hpre).congr fun p hp ↦ ?_
  have hd : 0 < p.2.2 := Set.mem_Ioi.mp hp.2.2
  have hqpos : 0 < (1 / (1 + p.1)) * (1 / p.2.1) + τ := by
    have : 0 < 1 + p.1 := by linarith [Set.mem_Ioi.mp hp.1]
    have : 0 < p.2.1 := Set.mem_Ioi.mp hp.2.1; positivity
  change Real.log (1 + Real.exp (Real.log ((1 / (1 + p.1)) * (1 / p.2.1) + τ) +
    (-lam * Real.log p.2.2))) = propC τ lam p.1 p.2.1 p.2.2
  rw [propC_def, Real.exp_add, Real.exp_log hqpos, mul_comm (-lam), Real.exp_mul,
    Real.exp_log hd, Real.rpow_neg hd.le, ← div_eq_mul_inv]

/-- **Proposition 1 (`lem:Proposition1`)**: for any `τ > 0` and `λ > 0` (in fact `τ ≥ 0`),
`c(x, y, d) = log(1 + ((1/(1+x))(1/y) + τ) / d^λ)` is convex on
`(-1, ∞) × (0, ∞) × (0, ∞)`. -/
theorem convexOn_propC {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam) :
    ConvexOn ℝ propCDomain (fun p : ℝ × ℝ × ℝ ↦ propC τ lam p.1 p.2.1 p.2.2) :=
  (strictConvexOn_propC hτ hlam).convexOn

/-- Euclidean-space formulation of Proposition 1 (`lem:Proposition1`) on `EuclideanSpace ℝ (Fin 3)`.
-/
theorem strictConvexOn_propC_euclidean {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam) :
    StrictConvexOn ℝ {p : EuclideanSpace ℝ (Fin 3) | -1 < p 0 ∧ 0 < p 1 ∧ 0 < p 2}
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ propC τ lam (p 0) (p 1) (p 2)) := by
  let L : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun p ↦ (p 0, p 1, p 2)
      linear :=
        { toFun := fun p ↦ (p 0, p 1, p 2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_vadd' := fun _ _ ↦ rfl }
  have hlinj : Function.Injective L := fun p q h ↦ by
    ext i; fin_cases i
    · exact congrArg (fun r : ℝ × ℝ × ℝ ↦ r.1) h
    · exact congrArg (fun r : ℝ × ℝ × ℝ ↦ r.2.1) h
    · exact congrArg (fun r : ℝ × ℝ × ℝ ↦ r.2.2) h
  refine strictConvexOn_congr_set
    (strictConvexOn_comp_affineMap (strictConvexOn_propC hτ hlam) L hlinj) ?_
  ext p; simp only [L, Set.mem_preimage, propCDomain_def, Set.mem_ofPred_eq]; rfl

/-- Hessian `∇²ĉ` of `ĉ(x, y, d) = log(q(x, y) h(d))` in Appendix C (`subsec:Apx_Prop1`,
eq. (41)). -/
@[expose] noncomputable def appendixCHessChat (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(qxx * q - qx ^ 2) / q ^ 2, (qxy * q - qx * qy) / q ^ 2, 0;
     (qxy * q - qx * qy) / q ^ 2, (qyy * q - qy ^ 2) / q ^ 2, 0;
     0, 0, (hdd * h - hd ^ 2) / h ^ 2]
lemma appendixCHessChat_def (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    appendixCHessChat q qx qy qxx qxy qyy h hd hdd =
      !![(qxx * q - qx ^ 2) / q ^ 2, (qxy * q - qx * qy) / q ^ 2, 0;
         (qxy * q - qx * qy) / q ^ 2, (qyy * q - qy ^ 2) / q ^ 2, 0;
         0, 0, (hdd * h - hd ^ 2) / h ^ 2] := rfl

/-- Matrix `P = (q h)² ∇²ĉ` in Appendix C (`subsec:Apx_Prop1`). -/
@[expose] noncomputable def appendixCP (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := (q * h) ^ 2 • appendixCHessChat q qx qy qxx qxy qyy h hd hdd
lemma appendixCP_def (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    appendixCP q qx qy qxx qxy qyy h hd hdd =
      (q * h) ^ 2 • appendixCHessChat q qx qy qxx qxy qyy h hd hdd := rfl

/-- Symmetric `3 × 3` matrix `Q` in Appendix C (`subsec:Apx_Prop1`). -/
@[expose] noncomputable def appendixCQ (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![qxx * h, qxy * h, qx * hd; qxy * h, qyy * h, qy * hd; qx * hd, qy * hd, q * hdd]
lemma appendixCQ_def (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    appendixCQ q qx qy qxx qxy qyy h hd hdd =
      !![qxx * h, qxy * h, qx * hd; qxy * h, qyy * h, qy * hd; qx * hd, qy * hd, q * hdd] := rfl

/-- Hessian `∇²c = (1 + q h)^{-2} (P + Q)` in Appendix C (`subsec:Apx_Prop1`). -/
@[expose] noncomputable def appendixCHessC (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 + q * h) ^ 2)⁻¹ •
    (appendixCP q qx qy qxx qxy qyy h hd hdd + appendixCQ q qx qy qxx qxy qyy h hd hdd)
lemma appendixCHessC_def (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    appendixCHessC q qx qy qxx qxy qyy h hd hdd =
      ((1 + q * h) ^ 2)⁻¹ •
        (appendixCP q qx qy qxx qxy qyy h hd hdd + appendixCQ q qx qy qxx qxy qyy h hd hdd) := rfl

/-- Symmetry (`IsHermitian`) of the Appendix C matrix `Q`. -/
theorem appendixCQ_isHermitian (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    (appendixCQ q qx qy qxx qxy qyy h hd hdd).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [appendixCQ_def]

/-- Exact Appendix C (`subsec:Apx_Prop1`) determinant expansion
`det(Q) = h_d² (h m) + h_dd h (h q p)`. -/
theorem appendixCQ_det_eq (q qx qy qxx qxy qyy h hd hdd : ℝ) :
    (appendixCQ q qx qy qxx qxy qyy h hd hdd).det =
      hd ^ 2 * (h * (2 * qxy * qx * qy - qxx * qy ^ 2 - qyy * qx ^ 2)) +
        hdd * h * (h * q * (qxx * qyy - qxy ^ 2)) := by
  simp [appendixCQ_def, Matrix.det_fin_three]; ring

private lemma posDef_fin_three_of_leading {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian)
    (h1 : 0 < M 0 0) (h2 : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) (h3 : 0 < M.det) : M.PosDef := by
  rw [hM.posDef_iff_leadingPrincipalMinor_pos]; intro p hp; interval_cases p
  · simp [Matrix.leadingPrincipalMinor_zero]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]; exact h1
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]; exact h2
  · rw [Matrix.leadingPrincipalMinor_self]; exact h3

private lemma appendixC_twoByTwo_pos {f fx fxx g gy gyy τ : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hτ : 0 ≤ τ) (hfx : fx ^ 2 < fxx * f) (hgy : gy ^ 2 < gyy * g) :
    0 < ((fxx * g) * (f * g + τ) - (fx * g) ^ 2) * ((f * gyy) * (f * g + τ) - (f * gy) ^ 2) -
      ((fx * gy) * (f * g + τ) - (fx * g) * (f * gy)) ^ 2 := by
  have hfxx : 0 < fxx := by nlinarith [sq_nonneg fx]
  have hgyy : 0 < gyy := by nlinarith [sq_nonneg gy]
  have h1 := sub_pos.mpr hfx; have h2 := sub_pos.mpr hgy
  have h3 : 0 < (fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2 := by nlinarith [sq_nonneg fx, sq_nonneg gy]
  have hid : ((fxx * g) * (f * g + τ) - (fx * g) ^ 2) * ((f * gyy) * (f * g + τ) - (f * gy) ^ 2) -
      ((fx * gy) * (f * g + τ) - (fx * g) * (f * gy)) ^ 2 =
      f * g * (fxx * f - fx ^ 2) * (gyy * g - gy ^ 2) * f * g +
      τ * f * g * ((fxx * f - fx ^ 2) * g * gyy + (gyy * g - gy ^ 2) * f * fxx) +
      τ ^ 2 * ((fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2) := by ring
  rw [hid]
  have t1 : 0 < f * g * (fxx * f - fx ^ 2) * (gyy * g - gy ^ 2) * f * g := by positivity
  have t2 : 0 ≤ τ * f * g * ((fxx * f - fx ^ 2) * g * gyy + (gyy * g - gy ^ 2) * f * fxx) := by
    positivity
  have t3 : 0 ≤ τ ^ 2 * ((fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2) := by positivity
  linarith

/-- **Appendix C (`subsec:Apx_Prop1`) Sylvester positive-definiteness of `Q`**: when `q(x, y) =
f(x) g(y) + τ` (`τ ≥ 0`) with strictly log-convex positive `f, g, h`, all leading principal
minors of `Q` are strictly positive and `Q.PosDef`. -/
theorem appendixCQ_posDef {f fx fxx g gy gyy h hd hdd τ : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hh : 0 < h) (hτ : 0 ≤ τ) (hfx : fx ^ 2 < fxx * f) (hgy : gy ^ 2 < gyy * g)
    (hhd : hd ^ 2 < hdd * h) :
    (appendixCQ (f * g + τ) (fx * g) (f * gy) (fxx * g) (fx * gy) (f * gyy) h hd hdd).PosDef := by
  set q := f * g + τ; set qx := fx * g; set qy := f * gy
  set qxx := fxx * g; set qxy := fx * gy; set qyy := f * gyy
  have hfxx : 0 < fxx := by nlinarith [sq_nonneg fx]
  have hgyy : 0 < gyy := by nlinarith [sq_nonneg gy]
  have hq : 0 < q := by dsimp [q]; positivity
  have hp_pos : 0 < qxx * qyy - qxy ^ 2 := by
    have hid : qxx * qyy - qxy ^ 2 = (fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2 := by
      dsimp [qxx, qyy, qxy]; ring
    rw [hid]; nlinarith [sq_nonneg fx, sq_nonneg gy]
  have hmp_pos : 0 < (2 * qxy * qx * qy - qxx * qy ^ 2 - qyy * qx ^ 2) +
      q * (qxx * qyy - qxy ^ 2) := by
    have hid : q * ((2 * qxy * qx * qy - qxx * qy ^ 2 - qyy * qx ^ 2) +
        q * (qxx * qyy - qxy ^ 2)) =
        (qxx * q - qx ^ 2) * (qyy * q - qy ^ 2) - (qxy * q - qx * qy) ^ 2 := by
      dsimp [q, qx, qy, qxx, qxy, qyy]; ring
    exact pos_of_mul_pos_right (hid ▸ appendixC_twoByTwo_pos hf hg hτ hfx hgy) hq.le
  refine posDef_fin_three_of_leading (appendixCQ_isHermitian q qx qy qxx qxy qyy h hd hdd) ?_ ?_ ?_
  · simp only [appendixCQ_def, Matrix.of_apply, Matrix.cons_val_zero]; dsimp [qxx]; positivity
  · simp only [appendixCQ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hid : qxx * h * (qyy * h) - qxy * h * (qxy * h) = h ^ 2 * (qxx * qyy - qxy ^ 2) := by ring
    rw [hid]; positivity
  · rw [appendixCQ_det_eq]
    have hpos_coef : 0 < h * q * (qxx * qyy - qxy ^ 2) := by positivity
    have hstrict := mul_lt_mul_of_pos_right hhd hpos_coef
    have hsum : 0 ≤ hd ^ 2 * h * ((2 * qxy * qx * qy - qxx * qy ^ 2 - qyy * qx ^ 2) +
        q * (qxx * qyy - qxy ^ 2)) :=
      mul_nonneg (mul_nonneg (sq_nonneg hd) hh.le) hmp_pos.le
    linarith

/-- **Appendix C (`subsec:Apx_Prop1`) Sylvester positive-definiteness of `∇²ĉ` (`eq. (41)`)**:
when `q(x, y) = f(x) g(y) + τ` (`τ ≥ 0`) with strictly log-convex positive `f, g, h`,
`(appendixCHessChat ...).PosDef`. -/
theorem appendixCHessChat_posDef {f fx fxx g gy gyy h hd hdd τ : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hh : 0 < h) (hτ : 0 ≤ τ) (hfx : fx ^ 2 < fxx * f) (hgy : gy ^ 2 < gyy * g)
    (hhd : hd ^ 2 < hdd * h) :
    (appendixCHessChat (f * g + τ) (fx * g) (f * gy)
      (fxx * g) (fx * gy) (f * gyy) h hd hdd).PosDef := by
  set q := f * g + τ; set qx := fx * g; set qy := f * gy
  set qxx := fxx * g; set qxy := fx * gy; set qyy := f * gyy
  have hfxx : 0 < fxx := by nlinarith [sq_nonneg fx]
  have hgyy : 0 < gyy := by nlinarith [sq_nonneg gy]
  have hq : 0 < q := by dsimp [q]; positivity
  have h2x2 := appendixC_twoByTwo_pos hf hg hτ hfx hgy
  have hchat_herm : (appendixCHessChat q qx qy qxx qxy qyy h hd hdd).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [appendixCHessChat_def]
  refine posDef_fin_three_of_leading hchat_herm ?_ ?_ ?_
  · simp only [appendixCHessChat_def, Matrix.of_apply, Matrix.cons_val_zero]
    have hnum : 0 < qxx * q - qx ^ 2 := by
      have hid : qxx * q - qx ^ 2 = g * ((fxx * f - fx ^ 2) * g + τ * fxx) := by
        dsimp [q, qx, qxx]; ring
      rw [hid]; have := sub_pos.mpr hfx; positivity
    exact div_pos hnum (sq_pos_of_pos hq)
  · simp only [appendixCHessChat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsub : (qxx * q - qx ^ 2) / q ^ 2 * ((qyy * q - qy ^ 2) / q ^ 2) -
        (qxy * q - qx * qy) / q ^ 2 * ((qxy * q - qx * qy) / q ^ 2) =
        ((qxx * q - qx ^ 2) * (qyy * q - qy ^ 2) - (qxy * q - qx * qy) ^ 2) / (q ^ 2) ^ 2 := by
      ring
    rw [hsub]; exact div_pos h2x2 (sq_pos_of_pos (sq_pos_of_pos hq))
  · simp only [appendixCHessChat_def, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero]
    have h3x3 := sub_pos.mpr hhd
    have hid3 : (qxx * q - qx ^ 2) / q ^ 2 * ((qyy * q - qy ^ 2) / q ^ 2) *
        ((hdd * h - hd ^ 2) / h ^ 2) -
        (qxy * q - qx * qy) / q ^ 2 * ((qxy * q - qx * qy) / q ^ 2) *
          ((hdd * h - hd ^ 2) / h ^ 2) =
        (((qxx * q - qx ^ 2) * (qyy * q - qy ^ 2) - (qxy * q - qx * qy) ^ 2) *
          (hdd * h - hd ^ 2)) / ((q ^ 2) ^ 2 * h ^ 2) := by ring
    rw [hid3]; positivity

/-- **Appendix C (`subsec:Apx_Prop1`) positive definiteness of `∇²c = (1 + q h)^{-2} (P + Q)`**. -/
theorem appendixCHessC_posDef {f fx fxx g gy gyy h hd hdd τ : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hh : 0 < h) (hτ : 0 ≤ τ) (hfx : fx ^ 2 < fxx * f) (hgy : gy ^ 2 < gyy * g)
    (hhd : hd ^ 2 < hdd * h) :
    (appendixCHessC (f * g + τ) (fx * g) (f * gy)
      (fxx * g) (fx * gy) (f * gyy) h hd hdd).PosDef := by
  rw [appendixCHessC_def]
  exact (((appendixCHessChat_posDef hf hg hh hτ hfx hgy hhd).smul (by positivity)).add
    (appendixCQ_posDef hf hg hh hτ hfx hgy hhd)).smul (by positivity)

/-- Concrete Appendix C instantiation on `f(x) = (1 + x)⁻¹`, `g(y) = y⁻¹`, `h(d) = d ^ (-λ)`:
verifies all six first/second derivatives via `HasDerivAt` and proves positive definiteness of
the Appendix C Hessian `∇²c` at every `(x, y, d) ∈ propCDomain` for `τ ≥ 0`, `λ > 0`. -/
theorem appendixCHessC_propC_posDef {τ lam x y d : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam)
    (hx : -1 < x) (hy : 0 < y) (hd : 0 < d) :
    let f := (1 + x)⁻¹
    let fx := -((1 + x) ^ 2)⁻¹
    let fxx := 2 * ((1 + x) ^ 3)⁻¹
    let g := y⁻¹
    let gy := -(y ^ 2)⁻¹
    let gyy := 2 * (y ^ 3)⁻¹
    let h := d ^ (-lam)
    let h' := -lam * d ^ (-lam - 1)
    let h'' := lam * (lam + 1) * d ^ (-lam - 2)
    HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) fx x ∧
    HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) fxx x ∧
    HasDerivAt (fun s : ℝ ↦ s⁻¹) gy y ∧
    HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) gyy y ∧
    HasDerivAt (fun r : ℝ ↦ r ^ (-lam)) h' d ∧
    HasDerivAt (fun r : ℝ ↦ -lam * r ^ (-lam - 1)) h'' d ∧
    (appendixCHessC (f * g + τ) (fx * g) (f * gy) (fxx * g) (fx * gy) (f * gyy)
      h h' h'').PosDef := by
  intro f fx fxx g gy gyy h h' h''
  have h1x : 0 < 1 + x := by linarith
  have hf1 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) fx x := by
    have h0 := ((hasDerivAt_id' x).const_add (1 : ℝ)).inv h1x.ne'
    exact h0.congr_deriv (by dsimp [fx]; field_simp [h1x.ne'])
  have hf2 : HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) fxx x := by
    have h0 := ((((hasDerivAt_id' x).const_add (1 : ℝ)).pow 2).inv (pow_ne_zero 2 h1x.ne')).neg
    exact h0.congr_deriv (by dsimp [fxx]; field_simp [h1x.ne'])
  have hg1 : HasDerivAt (fun s : ℝ ↦ s⁻¹) gy y := by
    have h0 := (hasDerivAt_id' y).inv hy.ne'
    exact h0.congr_deriv (by dsimp [gy]; field_simp [hy.ne'])
  have hg2 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) gyy y := by
    have h0 := (((hasDerivAt_id' y).pow 2).inv (pow_ne_zero 2 hy.ne')).neg
    exact h0.congr_deriv (by dsimp [gyy]; field_simp [hy.ne'])
  have hh1 : HasDerivAt (fun r : ℝ ↦ r ^ (-lam)) h' d := by
    have h0 := (hasDerivAt_id' d).rpow_const (p := -lam) (Or.inl hd.ne')
    exact h0.congr_deriv (by dsimp [h']; ring)
  have hh2 : HasDerivAt (fun r : ℝ ↦ -lam * r ^ (-lam - 1)) h'' d := by
    have h0 := ((hasDerivAt_id' d).rpow_const (p := -lam - 1) (Or.inl hd.ne')).const_mul (-lam)
    refine h0.congr_deriv ?_
    dsimp [h'']; rw [show -lam - 1 - 1 = -lam - 2 by ring]; ring
  refine ⟨hf1, hf2, hg1, hg2, hh1, hh2, ?_⟩
  refine appendixCHessC_posDef (inv_pos.mpr h1x) (inv_pos.mpr hy)
    (Real.rpow_pos_of_pos hd (-lam)) hτ ?_ ?_ ?_
  · dsimp [f, fx, fxx]
    have h1 : (-((1 + x) ^ 2)⁻¹) ^ 2 = ((1 + x) ^ 4)⁻¹ := by field_simp [h1x.ne']
    have h2 : 2 * ((1 + x) ^ 3)⁻¹ * (1 + x)⁻¹ = 2 * ((1 + x) ^ 4)⁻¹ := by field_simp [h1x.ne']
    rw [h1, h2]; linarith [inv_pos.mpr (pow_pos h1x 4)]
  · dsimp [g, gy, gyy]
    have h1 : (-(y ^ 2)⁻¹) ^ 2 = (y ^ 4)⁻¹ := by field_simp [hy.ne']
    have h2 : 2 * (y ^ 3)⁻¹ * y⁻¹ = 2 * (y ^ 4)⁻¹ := by field_simp [hy.ne']
    rw [h1, h2]; linarith [inv_pos.mpr (pow_pos hy 4)]
  · dsimp [h, h', h'']
    have hpow : (d ^ (-lam - 1)) ^ 2 = d ^ (-lam - 2) * d ^ (-lam) := by
      rw [sq, ← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
    have hpos : 0 < d ^ (-lam - 2) * d ^ (-lam) :=
      mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hd _)
    calc (-lam * d ^ (-lam - 1)) ^ 2 = lam ^ 2 * (d ^ (-lam - 1)) ^ 2 := by ring
      _ = lam ^ 2 * (d ^ (-lam - 2) * d ^ (-lam)) := by rw [hpow]
      _ < lam * (lam + 1) * (d ^ (-lam - 2) * d ^ (-lam)) :=
          mul_lt_mul_of_pos_right (by nlinarith) hpos
      _ = lam * (lam + 1) * d ^ (-lam - 2) * d ^ (-lam) := by ring

/-- **Counterexample to the printed `g_{xx}` typo in Appendix C (`TrajectoryDesign.tex`,
line 1603, `eq. (46)`)**: for the Proposition 1 functions `f(x) = (1 + x)⁻¹` and `g(y) = y⁻¹`
at `(x, y) = (0, 1)` (where `g` does not depend on `x`, so `g_{xx} = 0`), substituting `g_{xx}`
into `(f_{xx} f)(g_{xx} g) - f_x² g_y²` yields `-1 < 0` (contradicting `eq. (47)`), whereas the
repaired `g_{yy}` formula equals `3 > 0`. -/
theorem exists_counterexample_appendixC_det_gxx_typo :
    ∃ (x y f fx fxx g gy gyy gxx : ℝ),
      -1 < x ∧ 0 < y ∧ f = (1 + x)⁻¹ ∧ g = y⁻¹ ∧
      0 < f ∧ 0 < g ∧ fx ^ 2 < fxx * f ∧ gy ^ 2 < gyy * g ∧
      HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) fx x ∧
      HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) fxx x ∧
      HasDerivAt (fun s : ℝ ↦ s⁻¹) gy y ∧
      HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) gyy y ∧
      HasDerivAt (fun _ : ℝ ↦ y⁻¹) 0 x ∧
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) gxx x ∧
      (fxx * f) * (gxx * g) - fx ^ 2 * gy ^ 2 < 0 ∧
      0 < (fxx * f) * (gyy * g) - fx ^ 2 * gy ^ 2 := by
  refine ⟨0, 1, 1, -1, 2, 1, -1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    hasDerivAt_const 0 ((1 : ℝ)⁻¹), hasDerivAt_const 0 (0 : ℝ), by norm_num, by norm_num⟩
  · have h := ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).inv (by norm_num)
    exact h.congr_deriv (by norm_num)
  · have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).pow 2).inv (by norm_num)).neg
    exact h.congr_deriv (by norm_num)
  · have h := (hasDerivAt_id' (1 : ℝ)).inv (by norm_num)
    exact h.congr_deriv (by norm_num)
  · have h := (((hasDerivAt_id' (1 : ℝ)).pow 2).inv (by norm_num)).neg
    exact h.congr_deriv (by norm_num)

/-! ### 3. Convexity, Monotonicity, and Derivatives of eq. (32c)–(32f), (33), and Sec V-C -/

private lemma auxThroughput_eq_propC {p : ChannelModelParams} {P noiseVar z f w l : ℝ}
    (hnoise : 0 < noiseVar) (hz : 0 < z) (hf : -1 < f) (hw : 0 < w) (hl : 0 ≤ l) :
    auxThroughput p P noiseVar z f w l =
      (Real.log 2)⁻¹ * propC (p.betaRatio * (P * p.los.beta / noiseVar)) (p.nlos.alpha / 2)
        f (w / (P * p.los.beta / noiseVar)) (z ^ 2 + l) := by
  have hbeta := p.los.beta_pos; have hd : 0 < z ^ 2 + l := by positivity
  have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
  rw [auxThroughput_def, propC_def, Real.logb, div_eq_inv_mul]; congr 2
  have h1 : 1 + f ≠ 0 := by linarith
  field_simp [h1, hnoise.ne', hpow.ne', hw.ne', hbeta.ne']

/-- Joint strict convexity of `auxThroughput p P noiseVar z` in `(f, w, l)` (eq. (33)) on
`{ (f, w, l) | 0 ≤ f ∧ 0 < w ∧ 0 ≤ l }`. -/
theorem strictConvexOn_auxThroughput (p : ChannelModelParams) {P noiseVar z : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) :
    StrictConvexOn ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2}
      (fun q : ℝ × ℝ × ℝ ↦ auxThroughput p P noiseVar z q.1 q.2.1 q.2.2) := by
  set C := P * p.los.beta / noiseVar
  have hbeta := p.los.beta_pos; have hC : 0 < C := by dsimp [C]; positivity
  let A : (ℝ × ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2.1 / C, z ^ 2 + q.2.2)
      linear :=
        { toFun := fun q ↦ (q.1, q.2.1 / C, q.2.2)
          map_add' := fun a b ↦ Prod.ext rfl (Prod.ext (add_div a.2.1 b.2.1 C) rfl)
          map_smul' := fun r a ↦ Prod.ext rfl (Prod.ext (mul_div_assoc r a.2.1 C) rfl) }
      map_vadd' := fun a b ↦ Prod.ext rfl (Prod.ext (add_div b.2.1 a.2.1 C) (by dsimp; ring)) }
  have hA_inj : Function.Injective A := by
    intro q r h
    rcases Prod.mk.inj (show (q.1, q.2.1 / C, z ^ 2 + q.2.2) =
      (r.1, r.2.1 / C, z ^ 2 + r.2.2) from h) with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext h1 (Prod.ext ((div_left_inj₀ hC.ne').mp h2) (add_left_cancel h3))
  have hcomp := strictConvexOn_comp_affineMap
    (strictConvexOn_propC (mul_nonneg p.betaRatio_pos.le hC.le) (half_pos p.nlos.alpha_pos))
    A hA_inj
  have hsmul := strictConvexOn_smul (inv_pos.mpr (Real.log_pos one_lt_two)) hcomp
  have hs_sub : {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2} ⊆ A ⁻¹' propCDomain := by
    intro q hq; have := hq.2.2; simp only [Set.mem_preimage, propCDomain_def, A, AffineMap.coe_mk]
    exact ⟨by linarith [hq.1], div_pos hq.2.1 hC, by positivity⟩
  have hs_cvx : Convex ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2} := by
    have heq : {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2} =
        (Set.Ici (0 : ℝ)) ×ˢ ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ici (0 : ℝ))) := by ext q; simp
    rw [heq]; exact (convex_Ici (0 : ℝ)).prod ((convex_Ioi (0 : ℝ)).prod (convex_Ici (0 : ℝ)))
  refine (hsmul.subset hs_sub hs_cvx).congr fun q hq ↦ ?_
  simp only [A, AffineMap.coe_mk]
  exact (auxThroughput_eq_propC hnoise hz (by linarith [hq.1]) hq.2.1 hq.2.2).symm

/-- Joint convexity of `auxThroughput p P noiseVar z` in `(f, w, l)` (eq. (33)). -/
theorem convexOn_auxThroughput (p : ChannelModelParams) {P noiseVar z : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) :
    ConvexOn ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2}
      (fun q : ℝ × ℝ × ℝ ↦ auxThroughput p P noiseVar z q.1 q.2.1 q.2.2) :=
  (strictConvexOn_auxThroughput p hP hnoise hz).convexOn

/-- Exact partial derivative of `auxThroughput p P noiseVar z · w l` with respect to `f`. -/
theorem hasDerivAt_auxThroughput_f (p : ChannelModelParams) {P noiseVar z f w l : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) (hf : -1 < f) (hw : 0 < w)
    (hl : 0 ≤ l) :
    HasDerivAt (fun f' ↦ auxThroughput p P noiseVar z f' w l)
      (-(P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2))) /
        (w * (1 + f) ^ 2 * Real.log 2 *
          (1 + (1 / (w * (1 + f)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)))))) f := by
  have hbeta := p.los.beta_pos; have hbr := p.betaRatio_pos.le
  have hd : 0 < z ^ 2 + l := by positivity
  have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
  have h1f : 0 < 1 + f := by linarith
  have hf1 : 0 < f + 1 := by linarith
  set K := P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hinv : HasDerivAt (fun f' : ℝ ↦ (w * (f' + 1))⁻¹) (-(w * 1) / (w * (f + 1)) ^ 2) f :=
    (((hasDerivAt_id' f).add_const 1).const_mul w).inv (mul_pos hw hf1).ne'
  have hpos_arg : 0 < ((w * (f + 1))⁻¹ + p.betaRatio) * K + 1 :=
    add_pos (mul_pos (add_pos_of_pos_of_nonneg (inv_pos.mpr (mul_pos hw hf1)) hbr) hK) zero_lt_one
  have hlog :=
    (((hinv.add_const p.betaRatio).mul_const K).add_const 1 |>.log hpos_arg.ne').div_const
      (Real.log 2)
  have hfn : (fun f' ↦ auxThroughput p P noiseVar z f' w l) =
      fun f' ↦ Real.log (((w * (f' + 1))⁻¹ + p.betaRatio) * K + 1) / Real.log 2 := by
    ext f'; rw [auxThroughput_def, Real.logb]; congr 2; dsimp [K]; ring
  rw [hfn]; refine hlog.congr_deriv ?_
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show f + 1 = 1 + f by ring] at hpos_arg ⊢
  field_simp [hw.ne', h1f.ne', hlog2, hpos_arg.ne']; ring

/-- Exact partial derivative of `auxThroughput p P noiseVar z f · l` with respect to `w`. -/
theorem hasDerivAt_auxThroughput_w (p : ChannelModelParams) {P noiseVar z f w l : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) (hf : -1 < f) (hw : 0 < w)
    (hl : 0 ≤ l) :
    HasDerivAt (fun w' ↦ auxThroughput p P noiseVar z f w' l)
      (-(P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2))) /
        (w ^ 2 * (1 + f) * Real.log 2 *
          (1 + (1 / (w * (1 + f)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)))))) w := by
  have hbeta := p.los.beta_pos; have hbr := p.betaRatio_pos.le
  have hd : 0 < z ^ 2 + l := by positivity
  have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
  have h1f : 0 < 1 + f := by linarith
  set K := P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hinv : HasDerivAt (fun w' : ℝ ↦ (w' * (1 + f))⁻¹) (-(1 * (1 + f)) / (w * (1 + f)) ^ 2) w :=
    ((hasDerivAt_id' w).mul_const (1 + f)).inv (by positivity)
  have hpos_arg : 0 < ((w * (1 + f))⁻¹ + p.betaRatio) * K + 1 := by positivity
  have hlog :=
    (((hinv.add_const p.betaRatio).mul_const K).add_const 1 |>.log hpos_arg.ne').div_const
      (Real.log 2)
  have hfn : (fun w' ↦ auxThroughput p P noiseVar z f w' l) =
      fun w' ↦ Real.log (((w' * (1 + f))⁻¹ + p.betaRatio) * K + 1) / Real.log 2 := by
    ext w'; rw [auxThroughput_def, Real.logb]; congr 2; dsimp [K]; ring
  rw [hfn]; refine hlog.congr_deriv ?_
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hw.ne', h1f.ne', hlog2, hpos_arg.ne']; ring

/-- Exact partial derivative of `auxThroughput p P noiseVar z f w ·` with respect to `l`. -/
theorem hasDerivAt_auxThroughput_l (p : ChannelModelParams) {P noiseVar z f w l : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) (hf : -1 < f) (hw : 0 < w)
    (hl : 0 ≤ l) :
    HasDerivAt (fun l' ↦ auxThroughput p P noiseVar z f w l')
      (-((1 / (w * (1 + f)) + p.betaRatio) * P * p.los.beta * (p.nlos.alpha / 2)) /
        (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2 + 1) * Real.log 2 *
          (1 + (1 / (w * (1 + f)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)))))) l := by
  have hbeta := p.los.beta_pos; have hbr := p.betaRatio_pos.le
  have hd : 0 < z ^ 2 + l := by positivity
  have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
  have h1f : 0 < 1 + f := by linarith
  set A := (1 / (w * (1 + f)) + p.betaRatio) * (P * p.los.beta / noiseVar)
  have hA : 0 < A := by dsimp [A]; positivity
  let α := p.nlos.alpha / 2; have hpowα : 0 < (z ^ 2 + l) ^ α := Real.rpow_pos_of_pos hd α
  have hbase : HasDerivAt (fun l' : ℝ ↦ z ^ 2 + l') 1 l :=
    ((hasDerivAt_id' l).const_add (z ^ 2)).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun l' : ℝ ↦ (z ^ 2 + l') ^ α) (1 * α * (z ^ 2 + l) ^ (α - 1)) l :=
    hbase.rpow_const (Or.inl hd.ne')
  have hinv : HasDerivAt (fun l' : ℝ ↦ ((z ^ 2 + l') ^ α)⁻¹)
      (-(1 * α * (z ^ 2 + l) ^ (α - 1)) / ((z ^ 2 + l) ^ α) ^ 2) l := hrpow.inv hpowα.ne'
  have hpos_arg : 0 < A * ((z ^ 2 + l) ^ α)⁻¹ + 1 :=
    add_pos (mul_pos hA (inv_pos.mpr hpowα)) zero_lt_one
  have hlog := ((hinv.const_mul A).add_const 1 |>.log hpos_arg.ne').div_const (Real.log 2)
  have hfn : (fun l' ↦ auxThroughput p P noiseVar z f w l') =
      fun l' ↦ Real.log (A * ((z ^ 2 + l') ^ α)⁻¹ + 1) / Real.log 2 := by
    ext l'; rw [auxThroughput_def, Real.logb]; congr 2; dsimp [A, α]; ring
  rw [hfn]; refine hlog.congr_deriv ?_
  have hrpow_sq : ((z ^ 2 + l) ^ α) ^ 2 = (z ^ 2 + l) ^ (α - 1) * (z ^ 2 + l) ^ (α + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]; congr 1; ring
  have hsub1 : (z ^ 2 + l) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
  have hsub2 : (z ^ 2 + l) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hrpow_sq]; dsimp [A, α] at hpos_arg ⊢
  field_simp [hnoise.ne', hpow.ne', hsub1, hsub2, hlog2, hpos_arg.ne']; ring

/-- Strict antitonicity of `auxThroughput p P noiseVar z` in `f`, `w`, and `l`. -/
theorem strictAntiOn_auxThroughput (p : ChannelModelParams) {P noiseVar z : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z) :
    (∀ {w l : ℝ}, 0 < w → 0 ≤ l →
      StrictAntiOn (fun f ↦ auxThroughput p P noiseVar z f w l) (Set.Ici 0)) ∧
    (∀ {f l : ℝ}, 0 ≤ f → 0 ≤ l →
      StrictAntiOn (fun w ↦ auxThroughput p P noiseVar z f w l) (Set.Ioi 0)) ∧
    (∀ {f w : ℝ}, 0 ≤ f → 0 < w →
      StrictAntiOn (fun l ↦ auxThroughput p P noiseVar z f w l) (Set.Ici 0)) := by
  have hbeta := p.los.beta_pos; have hbr := p.betaRatio_pos.le
  have halpha := half_pos p.nlos.alpha_pos
  refine ⟨?_, ?_, ?_⟩
  · intro w l hw hl f₁ hf₁ f₂ hf₂ hlt
    have hf1' : 0 ≤ f₁ := Set.mem_Ici.mp hf₁; have hf2' : 0 ≤ f₂ := Set.mem_Ici.mp hf₂
    have hd : 0 < z ^ 2 + l := by positivity
    have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
    have hC : 0 < P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)) := by positivity
    have hinv : 1 / (w * (1 + f₂)) < 1 / (w * (1 + f₁)) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    dsimp only; rw [auxThroughput_def, auxThroughput_def]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)
  · intro f l hf hl w₁ hw₁ w₂ hw₂ hlt
    have hf' : 0 ≤ f := Set.mem_Ici.mp hf
    have hw1' : 0 < w₁ := Set.mem_Ioi.mp hw₁; have hw2' : 0 < w₂ := Set.mem_Ioi.mp hw₂
    have hd : 0 < z ^ 2 + l := by positivity
    have hpow : 0 < (z ^ 2 + l) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd _
    have hC : 0 < P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)) := by positivity
    have h1f : 0 < 1 + f := by linarith
    have hinv : 1 / (w₂ * (1 + f)) < 1 / (w₁ * (1 + f)) :=
      one_div_lt_one_div_of_lt (mul_pos hw1' h1f) (mul_lt_mul_of_pos_right hlt h1f)
    dsimp only; rw [auxThroughput_def, auxThroughput_def]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)
  · intro f w hf hw l₁ hl₁ l₂ hl₂ hlt
    have hf' : 0 ≤ f := Set.mem_Ici.mp hf
    have hl1' : 0 ≤ l₁ := Set.mem_Ici.mp hl₁; have hl2' : 0 ≤ l₂ := Set.mem_Ici.mp hl₂
    have hd1 : 0 < z ^ 2 + l₁ := by positivity
    have hd2 : 0 < z ^ 2 + l₂ := by positivity
    have hpow1 : 0 < (z ^ 2 + l₁) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd1 _
    have hpow2 : 0 < (z ^ 2 + l₂) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos hd2 _
    have hpow_lt : (z ^ 2 + l₁) ^ (p.nlos.alpha / 2) < (z ^ 2 + l₂) ^ (p.nlos.alpha / 2) :=
      Real.rpow_lt_rpow hd1.le (by linarith) halpha
    have hdiv : P * p.los.beta / (noiseVar * (z ^ 2 + l₂) ^ (p.nlos.alpha / 2)) <
        P * p.los.beta / (noiseVar * (z ^ 2 + l₁) ^ (p.nlos.alpha / 2)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left hpow_lt hnoise)
    have hcoeff : 0 < 1 / (w * (1 + f)) + p.betaRatio := by positivity
    dsimp only; rw [auxThroughput_def, auxThroughput_def]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)

/-- Auxiliary function `w(l) = ((z² + l)^γ - B)^{-1}` of eq. (32c). -/
@[expose] noncomputable def phiW (z gamma B l : ℝ) : ℝ := ((z ^ 2 + l) ^ gamma - B)⁻¹
lemma phiW_def (z gamma B l : ℝ) : phiW z gamma B l = ((z ^ 2 + l) ^ gamma - B)⁻¹ := rfl

/-- Exact first derivative of `phiW z gamma B` at `l`. -/
theorem hasDerivAt_phiW {z gamma B l : ℝ} (hd : 0 < z ^ 2 + l)
    (hu : (z ^ 2 + l) ^ gamma - B ≠ 0) :
    HasDerivAt (phiW z gamma B)
      (-gamma * (z ^ 2 + l) ^ (gamma - 1) / ((z ^ 2 + l) ^ gamma - B) ^ 2) l := by
  have hbase : HasDerivAt (fun t : ℝ ↦ z ^ 2 + t) 1 l := (hasDerivAt_id' l).const_add (z ^ 2)
  exact ((hbase.rpow_const (Or.inl hd.ne')).sub_const B |>.inv hu).congr_deriv (by ring)

/-- Strict antitonicity of `phiW z gamma B` on `{l | 0 ≤ l ∧ B < (z² + l)^γ}` for `0 < γ`. -/
theorem strictAntiOn_phiW {z gamma B : ℝ} (hz : 0 < z) (hgamma : 0 < gamma) :
    StrictAntiOn (phiW z gamma B) {l : ℝ | 0 ≤ l ∧ B < (z ^ 2 + l) ^ gamma} := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have hd1 : 0 < z ^ 2 + l₁ := by linarith [hl₁.1, sq_pos_of_pos hz]
  have hpow : (z ^ 2 + l₁) ^ gamma < (z ^ 2 + l₂) ^ gamma :=
    Real.rpow_lt_rpow hd1.le (by linarith) hgamma
  rw [phiW_def, phiW_def, ← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hl₁.2) (by linarith)

/-- Convexity of `phiW z gamma B` on `{l | 0 ≤ l ∧ B < (z² + l)^γ}` for all `z > 0`, `γ ≥ 0`,
and `B ≥ 0` (eq. (32c)). -/
theorem convexOn_phiW {z gamma B : ℝ} (hz : 0 < z) (hgamma : 0 ≤ gamma) (hB : 0 ≤ B) :
    ConvexOn ℝ {l : ℝ | 0 ≤ l ∧ B < (z ^ 2 + l) ^ gamma} (phiW z gamma B) := by
  set s := {l : ℝ | 0 ≤ l ∧ B < (z ^ 2 + l) ^ gamma}
  have hs_cvx : Convex ℝ s := by
    intro l₁ hl₁ l₂ hl₂ a b ha hb hab
    simp only [s, Set.mem_ofPred_eq, smul_eq_mul] at hl₁ hl₂ ⊢
    refine ⟨by nlinarith [hl₁.1, hl₂.1], ?_⟩
    rcases le_total l₁ l₂ with hle | hle
    · exact hl₁.2.trans_le (Real.rpow_le_rpow (by linarith [hl₁.1, sq_pos_of_pos hz])
        (by nlinarith) hgamma)
    · exact hl₂.2.trans_le (Real.rpow_le_rpow (by linarith [hl₂.1, sq_pos_of_pos hz])
        (by nlinarith) hgamma)
  rcases eq_or_lt_of_le hgamma with rfl | hgpos
  · have hconst : phiW z 0 B = fun _ ↦ (1 - B)⁻¹ := by ext l; simp [phiW_def]
    rw [hconst]; exact convexOn_const _ hs_cvx
  · have hcont : ContinuousOn (phiW z gamma B) s := fun l hl ↦
      (hasDerivAt_phiW (by linarith [hl.1, sq_pos_of_pos hz])
        (sub_pos.mpr hl.2).ne').continuousAt.continuousWithinAt
    let f' : ℝ → ℝ := fun l ↦ -gamma * (z ^ 2 + l) ^ (gamma - 1) / ((z ^ 2 + l) ^ gamma - B) ^ 2
    let f'' : ℝ → ℝ := fun l ↦ gamma * (z ^ 2 + l) ^ (gamma - 2) *
      ((gamma + 1) * (z ^ 2 + l) ^ gamma + (gamma - 1) * B) / ((z ^ 2 + l) ^ gamma - B) ^ 3
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') hs_cvx hcont ?_ ?_ ?_
    · intro l hl; have hls : l ∈ s := interior_subset hl
      exact (hasDerivAt_phiW (by linarith [hls.1, sq_pos_of_pos hz])
        (sub_pos.mpr hls.2).ne').hasDerivWithinAt
    · intro l hl; have hls : l ∈ s := interior_subset hl
      have hd : 0 < z ^ 2 + l := by linarith [hls.1, sq_pos_of_pos hz]
      have hu : 0 < (z ^ 2 + l) ^ gamma - B := sub_pos.mpr hls.2
      have hbase : HasDerivAt (fun t : ℝ ↦ z ^ 2 + t) 1 l := (hasDerivAt_id' l).const_add (z ^ 2)
      have hrpow1 : HasDerivAt (fun t : ℝ ↦ (z ^ 2 + t) ^ (gamma - 1))
          (1 * (gamma - 1) * (z ^ 2 + l) ^ (gamma - 1 - 1)) l := hbase.rpow_const (Or.inl hd.ne')
      have hrpow : HasDerivAt (fun t : ℝ ↦ (z ^ 2 + t) ^ gamma)
          (1 * gamma * (z ^ 2 + l) ^ (gamma - 1)) l := hbase.rpow_const (Or.inl hd.ne')
      refine (((hrpow1.const_mul (-gamma)).div ((hrpow.sub_const B).pow 2)
        (pow_ne_zero 2 hu.ne')).congr_deriv ?_).hasDerivWithinAt
      have hrpow_id1 : (z ^ 2 + l) ^ (gamma - 1) * (z ^ 2 + l) ^ (gamma - 1) =
          (z ^ 2 + l) ^ (gamma - 2) * (z ^ 2 + l) ^ gamma := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
      have hsub2 : gamma - 1 - 1 = gamma - 2 := by ring
      dsimp [f'']
      have hstep : -gamma * (1 * (gamma - 1) * (z ^ 2 + l) ^ (gamma - 1 - 1)) *
          ((z ^ 2 + l) ^ gamma - B) ^ 2 - -gamma * (z ^ 2 + l) ^ (gamma - 1) *
            (2 * ((z ^ 2 + l) ^ gamma - B) ^ 1 * (1 * gamma * (z ^ 2 + l) ^ (gamma - 1))) =
          ((z ^ 2 + l) ^ gamma - B) *
            (-gamma * (gamma - 1) * (z ^ 2 + l) ^ (gamma - 2) * ((z ^ 2 + l) ^ gamma - B) +
              2 * gamma ^ 2 * ((z ^ 2 + l) ^ (gamma - 1) * (z ^ 2 + l) ^ (gamma - 1))) := by
        rw [hsub2]; simp only [pow_one]; ring
      rw [hstep, hrpow_id1]; field_simp [hu.ne']; ring
    · intro l hl; have hls : l ∈ s := interior_subset hl
      have hd : 0 < z ^ 2 + l := by linarith [hls.1, sq_pos_of_pos hz]
      have hu : 0 < (z ^ 2 + l) ^ gamma - B := sub_pos.mpr hls.2
      have hlin : 0 ≤ (gamma + 1) * (z ^ 2 + l) ^ gamma + (gamma - 1) * B := by nlinarith [hls.2]
      dsimp [f'']
      exact div_nonneg (mul_nonneg (mul_nonneg hgpos.le (Real.rpow_nonneg hd.le _)) hlin)
        (pow_nonneg hu.le 3)

/-- Auxiliary function `f(θ) = exp(-a θ + b)` of eq. (32d). -/
@[expose] noncomputable def phiF (a b theta : ℝ) : ℝ := Real.exp (-a * theta + b)
lemma phiF_def (a b theta : ℝ) : phiF a b theta = Real.exp (-a * theta + b) := rfl

/-- Exact first derivative of `phiF a b` at `θ`. -/
theorem hasDerivAt_phiF (a b theta : ℝ) :
    HasDerivAt (phiF a b) (-a * Real.exp (-a * theta + b)) theta :=
  (((hasDerivAt_id' theta).const_mul (-a)).add_const b).exp.congr_deriv (by ring)

/-- Strict antitonicity of `phiF a b` for `a > 0`. -/
theorem strictAnti_phiF {a : ℝ} (ha : 0 < a) (b : ℝ) : StrictAnti (phiF a b) := fun _ _ hlt ↦ by
  rw [phiF_def, phiF_def, Real.exp_lt_exp]; nlinarith

/-- Convexity of `phiF a b` on `ℝ` (eq. (32d)). -/
theorem convexOn_phiF (a b : ℝ) : ConvexOn ℝ Set.univ (phiF a b) := by
  let A : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun t ↦ -a * t + b, linear := -a • LinearMap.id,
      map_vadd' := fun _ _ ↦ by simp; ring }
  have h := convexOn_exp.comp_affineMap A; rwa [Set.preimage_univ] at h

/-- Strict convexity of `phiF a b` on `ℝ` when `a ≠ 0`. -/
theorem strictConvexOn_phiF {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    StrictConvexOn ℝ Set.univ (phiF a b) := by
  let A : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun t ↦ -a * t + b, linear := -a • LinearMap.id,
      map_vadd' := fun _ _ ↦ by simp; ring }
  have hA_inj : Function.Injective A := fun t₁ t₂ h ↦
    neg_inj.mp (mul_left_cancel₀ ha (by linarith [show -a * t₁ + b = -a * t₂ + b from h]))
  have h := strictConvexOn_comp_affineMap strictConvexOn_exp A hA_inj
  rwa [Set.preimage_univ] at h

/-- Auxiliary horizontal squared distance `l(x) = ‖x - u‖²` of eq. (32e). -/
@[expose] noncomputable def phiL (u x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x - u‖ ^ 2
lemma phiL_def (u x : EuclideanSpace ℝ (Fin 2)) : phiL u x = ‖x - u‖ ^ 2 := rfl

/-- Exact Fréchet derivative `D(phiL u)(x)(h) = 2 ⟪x - u, h⟫` for Taylor lower bounds. -/
theorem hasFDerivAt_phiL (u x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (phiL u) ((2 : ℝ) • innerSL ℝ (x - u)) x :=
  ((hasFDerivAt_id x).sub_const u).norm_sq.congr_fderiv (by ext v; simp [innerSL_apply_apply])

private lemma norm_sq_convex_comb (u x y : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 - ‖(a • x + b • y) - u‖ ^ 2 =
      a * b * (‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 - 2 * inner ℝ (x - u) (y - u)) := by
  have hvec : (a • x + b • y) - u = a • (x - u) + b • (y - u) := by
    calc (a • x + b • y) - u = (a • x + b • y) - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  calc a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 -
        ((a * ‖x - u‖) ^ 2 + 2 * (a * (b * inner ℝ (x - u) (y - u))) + (b * ‖y - u‖) ^ 2)
      = a * (a + b) * ‖x - u‖ ^ 2 + b * (a + b) * ‖y - u‖ ^ 2 -
        ((a * ‖x - u‖) ^ 2 + 2 * (a * (b * inner ℝ (x - u) (y - u))) + (b * ‖y - u‖) ^ 2) := by
        rw [hab, mul_one, mul_one]
    _ = a * b * (‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 - 2 * inner ℝ (x - u) (y - u)) := by ring

/-- Joint convexity of `phiL u` on `EuclideanSpace ℝ (Fin 2)` (eq. (32e)). -/
theorem convexOn_phiL (u : EuclideanSpace ℝ (Fin 2)) : ConvexOn ℝ Set.univ (phiL u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [phiL_def, smul_eq_mul]
  have hid := norm_sq_convex_comb u x y ha hb hab
  have hcs : 2 * inner ℝ (x - u) (y - u) ≤ ‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 := by
    have h1 := real_inner_le_norm (x - u) (y - u); nlinarith [sq_nonneg (‖x - u‖ - ‖y - u‖)]
  nlinarith [mul_nonneg ha hb]

/-- Strict convexity of `phiL u` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictConvexOn_phiL (u : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (phiL u) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩; simp only [phiL_def, smul_eq_mul]
  have hid := norm_sq_convex_comb u x y ha.le hb.le hab
  have hcs : 2 * inner ℝ (x - u) (y - u) < ‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 := by
    have hne : (x - u) - (y - u) ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (by simpa using h0))
    have hpos : 0 < ‖(x - u) - (y - u)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real] at hpos; linarith
  have hab_pos : 0 < a * b := mul_pos ha hb; nlinarith

/-- Auxiliary elevation angle `θ(l) = arctan(z / √l)` of eq. (32f). -/
@[expose] noncomputable def phiTheta (z l : ℝ) : ℝ := Real.arctan (z / Real.sqrt l)
lemma phiTheta_def (z l : ℝ) : phiTheta z l = Real.arctan (z / Real.sqrt l) := rfl

/-- Exact first derivative of `phiTheta z` on `(0, ∞)`. -/
theorem hasDerivAt_phiTheta (z : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (phiTheta z) (-z / (2 * Real.sqrt l * (z ^ 2 + l))) l := by
  have hinv := (Real.hasDerivAt_sqrt hl.ne').inv (Real.sqrt_pos.mpr hl).ne'
  have hfn : phiTheta z = fun t : ℝ ↦ Real.arctan (z * (Real.sqrt t)⁻¹) := by
    ext t; simp [phiTheta_def, div_eq_mul_inv]
  rw [hfn]; refine (hinv.const_mul z).arctan.congr_deriv ?_
  have hs : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  have hzl : z ^ 2 + l ≠ 0 := by positivity
  rw [mul_pow, Pi.inv_apply, inv_pow, Real.sq_sqrt hl.le]; field_simp [hs, hl.ne', hzl]; ring

/-- Strict antitonicity of `phiTheta z` on `(0, ∞)` for `z > 0`. -/
theorem strictAntiOn_phiTheta {z : ℝ} (hz : 0 < z) :
    StrictAntiOn (phiTheta z) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt; rw [phiTheta_def, phiTheta_def]
  exact Real.arctan_strictMono (div_lt_div_of_pos_left hz
    (Real.sqrt_pos.mpr (Set.mem_Ioi.mp hl₁)) (Real.sqrt_lt_sqrt (Set.mem_Ioi.mp hl₁).le hlt))

/-- Strict convexity of `phiTheta z` on `(0, ∞)` for `z > 0` (eq. (32f)). -/
theorem strictConvexOn_phiTheta {z : ℝ} (hz : 0 < z) :
    StrictConvexOn ℝ (Set.Ioi 0) (phiTheta z) := by
  have hcont : ContinuousOn (phiTheta z) (Set.Ioi 0) := fun l hl ↦
    (hasDerivAt_phiTheta z (Set.mem_Ioi.mp hl)).continuousAt.continuousWithinAt
  have hderiv : Set.EqOn (deriv (phiTheta z))
      (fun l ↦ -z / (2 * Real.sqrt l * (z ^ 2 + l))) (Set.Ioi (0 : ℝ)) := fun l hl ↦
    (hasDerivAt_phiTheta z (Set.mem_Ioi.mp hl)).deriv
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  have hmono : StrictMonoOn (fun l ↦ -z / (2 * Real.sqrt l * (z ^ 2 + l))) (Set.Ioi 0) := by
    intro l₁ hl₁ l₂ hl₂ hlt
    have hl1 := Set.mem_Ioi.mp hl₁; have hl2 := Set.mem_Ioi.mp hl₂
    have hs1 := Real.sqrt_pos.mpr hl1; have hs2 := Real.sqrt_pos.mpr hl2
    have hs_lt := Real.sqrt_lt_sqrt hl1.le hlt
    have hden1 : 0 < 2 * Real.sqrt l₁ * (z ^ 2 + l₁) := by positivity
    have hden_lt : 2 * Real.sqrt l₁ * (z ^ 2 + l₁) < 2 * Real.sqrt l₂ * (z ^ 2 + l₂) := by
      nlinarith
    simpa only [neg_div] using neg_lt_neg (div_lt_div_of_pos_left hz hden1 hden_lt)
  exact hmono.congr hderiv.symm

/-- Convexity of `phiTheta z` on `(0, ∞)` for `z > 0` (eq. (32f)). -/
theorem convexOn_phiTheta {z : ℝ} (hz : 0 < z) : ConvexOn ℝ (Set.Ioi 0) (phiTheta z) :=
  (strictConvexOn_phiTheta hz).convexOn

/-- Auxiliary altitude function `m(z) = exp(-a arctan(z / r) + b)` of Section V-C. -/
@[expose] noncomputable def phiM (a b r z : ℝ) : ℝ := Real.exp (-a * Real.arctan (z / r) + b)
lemma phiM_def (a b r z : ℝ) : phiM a b r z = Real.exp (-a * Real.arctan (z / r) + b) := rfl

private lemma hasDerivAt_neg_mul_arctan_div (a b : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -a * Real.arctan (t / r) + b) (-a * r / (r ^ 2 + z ^ 2)) z := by
  have hfn : (fun t : ℝ ↦ -a * Real.arctan (t / r) + b) =
      fun t : ℝ ↦ -a * Real.arctan (t * r⁻¹) + b := by ext t; simp [div_eq_mul_inv]
  rw [hfn]
  refine (((((hasDerivAt_id' z).mul_const r⁻¹).arctan).const_mul (-a)).add_const b).congr_deriv ?_
  have hrz : r ^ 2 + z ^ 2 ≠ 0 := by positivity
  rw [mul_pow, inv_pow]; field_simp [hr, hrz]

/-- Exact first derivative of `phiM a b r` at `z`. -/
theorem hasDerivAt_phiM (a b : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    HasDerivAt (phiM a b r)
      ((-a * r / (r ^ 2 + z ^ 2)) * Real.exp (-a * Real.arctan (z / r) + b)) z :=
  (hasDerivAt_neg_mul_arctan_div a b hr z).exp.congr_deriv (by ring)

/-- Strict antitonicity of `phiM a b r` for `a > 0` and `r > 0`. -/
theorem strictAnti_phiM {a : ℝ} (ha : 0 < a) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    StrictAnti (phiM a b r) := by
  intro z₁ z₂ hlt; rw [phiM_def, phiM_def, Real.exp_lt_exp]
  have hat := Real.arctan_strictMono (div_lt_div_of_pos_right hlt hr); nlinarith

/-- Strict convexity of `phiM a b r` on `[0, ∞)` for `a > 0` and `r > 0` (Section V-C). -/
theorem strictConvexOn_phiM {a : ℝ} (ha : 0 < a) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    StrictConvexOn ℝ (Set.Ici 0) (phiM a b r) := by
  let g : ℝ → ℝ := fun z ↦ -a * Real.arctan (z / r) + b
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const r))).add
      continuous_const).continuousOn
  have hg_scvx : StrictConvexOn ℝ (Set.Ici 0) g := by
    have heq : Set.EqOn (deriv g) (fun z ↦ -a * r / (r ^ 2 + z ^ 2)) (Set.Ioi (0 : ℝ)) :=
      fun z _ ↦ (hasDerivAt_neg_mul_arctan_div a b hr.ne' z).deriv
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hg_cont ?_; rw [interior_Ici]
    have hmono : StrictMonoOn (fun z ↦ -a * r / (r ^ 2 + z ^ 2)) (Set.Ioi 0) := by
      intro z₁ hz₁ z₂ hz₂ hlt; have hz1 : 0 < z₁ := Set.mem_Ioi.mp hz₁
      have hden1 : 0 < r ^ 2 + z₁ ^ 2 := by positivity
      have hden_lt : r ^ 2 + z₁ ^ 2 < r ^ 2 + z₂ ^ 2 := by nlinarith
      have hneg := neg_lt_neg (div_lt_div_of_pos_left (mul_pos ha hr) hden1 hden_lt)
      simpa only [neg_mul, neg_div] using hneg
    exact hmono.congr heq.symm
  have hexp_mono : StrictMono Real.exp := fun _ _ h ↦ Real.exp_lt_exp.mpr h
  change StrictConvexOn ℝ (Set.Ici 0) (fun z ↦ Real.exp (g z))
  exact strictConvexOn_comp_strictMono_convexOn hexp_mono convexOn_exp hg_scvx

/-- Convexity of `phiM a b r` on `[0, ∞)` for `a ≥ 0` and `r > 0` (Section V-C). -/
theorem convexOn_phiM {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ (Set.Ici 0) (phiM a b r) := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hconst : phiM 0 b r = fun _ ↦ Real.exp b := by ext z; simp [phiM_def]
    rw [hconst]; exact convexOn_const _ (convex_Ici 0)
  · exact (strictConvexOn_phiM hapos b hr).convexOn

/-- Auxiliary altitude function `o(h) = ((h + r²)^γ - B)^{-1}` of Section V-C. -/
@[expose] noncomputable def phiO (r gamma B h : ℝ) : ℝ := ((h + r ^ 2) ^ gamma - B)⁻¹
lemma phiO_def (r gamma B h : ℝ) : phiO r gamma B h = ((h + r ^ 2) ^ gamma - B)⁻¹ := rfl

private lemma phiO_eq_phiW (r gamma B : ℝ) : phiO r gamma B = phiW |r| gamma B := by
  ext t; simp only [phiO_def, phiW_def, sq_abs, add_comm]

private lemma phiO_set_eq (r gamma B : ℝ) :
    {h : ℝ | 0 ≤ h ∧ B < (h + r ^ 2) ^ gamma} = {h : ℝ | 0 ≤ h ∧ B < (|r| ^ 2 + h) ^ gamma} := by
  ext h; simp [sq_abs, add_comm]

/-- Exact first derivative of `phiO r gamma B` at `h`. -/
theorem hasDerivAt_phiO {r gamma B h : ℝ} (hd : 0 < h + r ^ 2)
    (hu : (h + r ^ 2) ^ gamma - B ≠ 0) :
    HasDerivAt (phiO r gamma B)
      (-gamma * (h + r ^ 2) ^ (gamma - 1) / ((h + r ^ 2) ^ gamma - B) ^ 2) h := by
  have heq : phiO r gamma B = phiW r gamma B := by ext t; simp only [phiO_def, phiW_def, add_comm]
  rw [heq, add_comm h (r ^ 2)]; exact hasDerivAt_phiW (by linarith) (by rwa [add_comm])

/-- Strict antitonicity of `phiO r gamma B` on `{h | 0 ≤ h ∧ B < (h + r²)^γ}` for `r ≠ 0`, `γ > 0`.
-/
theorem strictAntiOn_phiO {r gamma B : ℝ} (hr : r ≠ 0) (hgamma : 0 < gamma) :
    StrictAntiOn (phiO r gamma B) {h : ℝ | 0 ≤ h ∧ B < (h + r ^ 2) ^ gamma} := by
  rw [phiO_eq_phiW, phiO_set_eq]; exact strictAntiOn_phiW (abs_pos.mpr hr) hgamma

/-- Convexity of `phiO r gamma B` on `{h | 0 ≤ h ∧ B < (h + r²)^γ}` for `r ≠ 0`, `γ ≥ 0`,
`B ≥ 0` (Section V-C). -/
theorem convexOn_phiO {r gamma B : ℝ} (hr : r ≠ 0) (hgamma : 0 ≤ gamma) (hB : 0 ≤ B) :
    ConvexOn ℝ {h : ℝ | 0 ≤ h ∧ B < (h + r ^ 2) ^ gamma} (phiO r gamma B) := by
  rw [phiO_eq_phiW, phiO_set_eq]; exact convexOn_phiW (abs_pos.mpr hr) hgamma hB

/-- Auxiliary squared-altitude function `h(z) = z²` of Section V-C. -/
@[expose] def phiH (z : ℝ) : ℝ := z ^ 2
lemma phiH_def (z : ℝ) : phiH z = z ^ 2 := rfl

/-- Exact first derivative of `phiH` at `z`. -/
theorem hasDerivAt_phiH (z : ℝ) : HasDerivAt phiH (2 * z) z :=
  ((hasDerivAt_id' z).pow 2).congr_deriv (by simp)

/-- Strict monotonicity of `phiH` on `[0, ∞)`. -/
theorem strictMonoOn_phiH : StrictMonoOn phiH (Set.Ici 0) := fun _ hz₁ _ _ hlt ↦ by
  rw [phiH_def, phiH_def]; nlinarith [Set.mem_Ici.mp hz₁]

/-- Strict convexity of `phiH` on `ℝ` (Section V-C). -/
theorem strictConvexOn_phiH : StrictConvexOn ℝ Set.univ phiH := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_pow 2) ?_
  have hderiv : deriv phiH = fun z : ℝ ↦ 2 * z := funext fun z ↦ (hasDerivAt_phiH z).deriv
  rw [hderiv]; intro x y hxy; linarith

/-- Convexity of `phiH` on `ℝ` (Section V-C). -/
theorem convexOn_phiH : ConvexOn ℝ Set.univ phiH := strictConvexOn_phiH.convexOn

end Papers.arxiv_1806_05165
