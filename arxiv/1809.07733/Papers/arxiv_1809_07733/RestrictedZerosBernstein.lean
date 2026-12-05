module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Reverse Markov- and
   Bernstein-type inequalities for incomplete polynomials", arXiv:1809.07733 (v1),
   https://arxiv.org/abs/1809.07733. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1809_07733.Defs

import PaperLib.Analysis.Polynomial.Bernstein
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_1809_07733.BernsteinHarnack
import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# Restricted-Zeros Bernstein Inequality on $(0, 1)$

Pointwise Bernstein-type derivative inequality on $(0, 1)$ for real algebraic polynomials of degree
at most $\nu + \kappa$ having at most $\kappa$ complex zeros (counted with multiplicity) in the open
disk with diameter $(0, 1)$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1809_07733.restrictedZerosBernsteinConst`: explicit positive absolute constant
  $10^6 \cdot 2696 e^{86}$ in the restricted-zeros Bernstein bound.
- `Papers.arxiv_1809_07733.restrictedZerosBernsteinConst_def`: definitional unfolding of
  `restrictedZerosBernsteinConst`.
- `Papers.arxiv_1809_07733.restrictedZerosBernsteinConst_pos`: strict positivity
  `0 < restrictedZerosBernsteinConst`.
- `Papers.arxiv_1809_07733.restricted_zeros_bernstein_bound`: if $\kappa \ge 1$,
  $P \in \mathbb{R}[X]$ has $\deg P \le \nu + \kappa$, at most $\kappa$ complex roots in
  `openUnitDiameterDisk`, and $|P(u)| \le M$ on $[0, 1]$, then
  $|P'(x)| \le c_3 \sqrt{\frac{(\nu + \kappa)\kappa}{x(1 - x)}} M$ for all $x \in (0, 1)$.
- `Papers.arxiv_1809_07733.lemma_3_6`: exact statement of Lemma 3.6 of Erdélyi
  (`arXiv:1809.07733v1`).

## Source correspondence

- Lemma 3.6 of Tamás Erdélyi, *Reverse Markov- and Bernstein-type inequalities for incomplete
  polynomials*, `arXiv:1809.07733v1` (lines 148–152, citing P. B. Borwein, *Markov's inequality for
  polynomials with real zeros*, Proc. Amer. Math. Soc. 93 (1985), 43–48):
  `restrictedZerosBernsteinConst`, `restrictedZerosBernsteinConst_def`,
  `restrictedZerosBernsteinConst_pos`, `restricted_zeros_bernstein_bound`, `lemma_3_6`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_1809_07733

attribute [local instance 10] Classical.propDecidable

open Complex Polynomial Set
open scoped Topology

/-- Explicit absolute constant $10^6 \cdot 2696 e^{86}$ for the restricted-zeros Bernstein
inequality on $(0, 1)$. -/
@[expose] noncomputable def restrictedZerosBernsteinConst : ℝ :=
  1000000 * (2696 * Real.exp 86)

/-- Definitional unfolding of `restrictedZerosBernsteinConst`. -/
theorem restrictedZerosBernsteinConst_def :
    restrictedZerosBernsteinConst = 1000000 * (2696 * Real.exp 86) :=
  rfl

/-- The constant `restrictedZerosBernsteinConst` is strictly positive. -/
theorem restrictedZerosBernsteinConst_pos : 0 < restrictedZerosBernsteinConst := by
  rw [restrictedZerosBernsteinConst_def]
  positivity

/-! ### Step 1: Shifted cosine surjectivity and full-angle Bernstein–Harnack comparison -/

private lemma abs_le_abs_sinh (t : ℝ) : |t| ≤ |Real.sinh t| := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := by
    intro u hu
    have hmono : MonotoneOn (fun x : ℝ ↦ Real.sinh x - x) (Set.Ici 0) := by
      have hdiff : Differentiable ℝ (fun x : ℝ ↦ Real.sinh x - x) := by
        simp only [Real.sinh_eq]
        exact ((Real.differentiable_exp.sub
          (Real.differentiable_exp.comp differentiable_neg)).div_const 2).sub differentiable_id
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun x _ ↦ ?_)
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh y - y)
          ((Real.exp x + Real.exp (-x)) / 2 - 1) x := by
        rw [show (fun y : ℝ ↦ Real.sinh y - y) =
            fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / 2 - y from
          funext fun y ↦ by rw [Real.sinh_eq]]
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - Real.exp (-y))
            (Real.exp x - Real.exp (-x) * (-1)) x :=
          (Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
        exact ((h1.div_const 2).sub (hasDerivAt_id x)).congr_deriv (by ring)
      rw [hd.deriv]
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 := sq_nonneg _
      have he1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [← Real.exp_nat_mul]; ring_nf
      have he2 : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by rw [← Real.exp_nat_mul]; ring_nf
      have he3 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simpa only [Real.sinh_zero, sub_zero, sub_nonneg] using h0
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [hpos t ht])]
    exact hpos t ht
  · rw [abs_of_neg ht]
    have hs := hpos (-t) (by linarith)
    rw [Real.sinh_neg] at hs
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma exists_cosHalfMap_eq (w : ℂ) :
    ∃ θ₀ ∈ Icc (0 : ℝ) Real.pi, ∃ s : ℝ,
      w = cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) ∧
      Real.sinh (s / 2) ^ 2 = (‖w‖ + ‖1 - w‖ - 1) / 2 ∧
      s ^ 2 ≤ 2 * (‖w‖ + ‖1 - w‖ - 1) := by
  set y : ℝ := (‖w‖ + ‖1 - w‖ - 1) / 2
  have hy_nn : 0 ≤ y := by
    have htri : (1 : ℝ) ≤ ‖w‖ + ‖1 - w‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖w + (1 - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖1 - w‖ := norm_add_le _ _
    dsimp [y]
    linarith
  set a : ℝ := Real.sqrt y + Real.sqrt (y + 1)
  have ha_ge1 : 1 ≤ a := by
    have h1 : 1 ≤ Real.sqrt (y + 1) := Real.one_le_sqrt.mpr (by linarith)
    have h2 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    dsimp [a]
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  set r : ℝ := 2 * Real.log a
  have hr_nn : 0 ≤ r := mul_nonneg zero_le_two (Real.log_nonneg ha_ge1)
  have hsinh_half : Real.sinh (r / 2) = Real.sqrt y := by
    rw [show r / 2 = Real.log a by dsimp [r]; ring, Real.sinh_eq, Real.exp_log ha_pos,
      Real.exp_neg, Real.exp_log ha_pos]
    have hinv : a⁻¹ = Real.sqrt (y + 1) - Real.sqrt y := by
      refine inv_eq_of_mul_eq_one_right ?_
      dsimp [a]
      have hsq1 : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
      have hsq2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_nn
      nlinarith
    rw [hinv]
    dsimp [a]
    ring
  have hsinh_sq : Real.sinh (r / 2) ^ 2 = y := by
    rw [hsinh_half, Real.sq_sqrt hy_nn]
  have hr_sq : r ^ 2 ≤ 2 * (‖w‖ + ‖1 - w‖ - 1) := by
    have h2 : (r / 2) ^ 2 ≤ Real.sinh (r / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_sinh (r / 2)) 2
    dsimp [y] at hsinh_sq
    linarith
  set c : ℝ := ‖w‖ - ‖1 - w‖
  have hc_ge : -1 ≤ c := by
    have htri : ‖1 - w‖ ≤ 1 + ‖w‖ := by
      calc
        ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [norm_one]
    dsimp [c]
    linarith
  have hc_le : c ≤ 1 := by
    have htri : ‖w‖ ≤ 1 + ‖1 - w‖ := by
      calc
        ‖w‖ = ‖(1 : ℂ) - (1 - w)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖1 - w‖ := norm_sub_le _ _
        _ = 1 + ‖1 - w‖ := by rw [norm_one]
    dsimp [c]
    linarith
  set θ₀ : ℝ := Real.arccos c
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos_θ₀ : Real.cos θ₀ = c := Real.cos_arccos hc_ge hc_le
  have hsin_θ₀_nn : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_mem_Icc hθ₀_mem
  let s : ℝ := if 0 ≤ w.im then -r else r
  have hs_sinh_sq : Real.sinh (s / 2) ^ 2 = y := by
    dsimp [s]
    split_ifs
    · rw [show -r / 2 = -(r / 2) by ring, Real.sinh_neg, neg_sq]
      exact hsinh_sq
    · exact hsinh_sq
  have hs_sq : s ^ 2 ≤ 2 * (‖w‖ + ‖1 - w‖ - 1) := by
    dsimp [s]
    split_ifs
    · rw [neg_sq]; exact hr_sq
    · exact hr_sq
  set z : ℂ := cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)
  have hz_norm : ‖z‖ = ‖w‖ := by
    dsimp [z]
    rw [norm_cosHalfMap_add_mul_I, hcos_θ₀, hs_sinh_sq]
    dsimp [c, y]
    ring
  have h1z_norm : ‖1 - z‖ = ‖1 - w‖ := by
    dsimp [z]
    rw [norm_one_sub_cosHalfMap_add_mul_I, hcos_θ₀, hs_sinh_sq]
    dsimp [c, y]
    ring
  have hz_re : z.re = w.re := by
    have hns1 : Complex.normSq z = Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz_norm]
    have hns2 : Complex.normSq (1 - z) = Complex.normSq (1 - w) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1z_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im] at hns1 hns2
    linarith
  have hz_im_sq : z.im ^ 2 = w.im ^ 2 := by
    have hns1 : Complex.normSq z = Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz_norm]
    simp only [Complex.normSq_apply, hz_re] at hns1
    linarith
  have hz_im_formula : z.im = -Real.sin θ₀ * Real.sinh s / 2 := by
    simp only [z, cosHalfMap_def, Complex.cos_add_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh,
      Complex.add_im, Complex.one_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_im]
    ring
  have hsinh_r_nn : 0 ≤ Real.sinh r := by
    rw [Real.sinh_eq, le_div_iff₀ zero_lt_two]
    have : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hz_im : z.im = w.im := by
    dsimp [s] at hz_im_formula
    split_ifs at hz_im_formula with hw_im
    · rw [Real.sinh_neg] at hz_im_formula
      have hz_nn : 0 ≤ z.im := by
        rw [hz_im_formula]
        have : 0 ≤ Real.sin θ₀ * Real.sinh r := mul_nonneg hsin_θ₀_nn hsinh_r_nn
        linarith
      nlinarith
    · push Not at hw_im
      have hz_np : z.im ≤ 0 := by
        rw [hz_im_formula]
        have : 0 ≤ Real.sin θ₀ * Real.sinh r := mul_nonneg hsin_θ₀_nn hsinh_r_nn
        linarith
      nlinarith
  refine ⟨θ₀, hθ₀_mem, s, ?_, hs_sinh_sq, hs_sq⟩
  exact Complex.ext hz_re.symm hz_im.symm

private lemma hasNonnegBernstein_comp_one_sub {d : ℕ} {B : ℝ[X]}
    (hbern : HasNonnegBernstein d B) :
    HasNonnegBernstein d (B.comp (1 - X)) := by
  obtain ⟨a, ha, rfl⟩ := (hasNonnegBernstein_def d B).mp hbern
  refine (hasNonnegBernstein_def d _).mpr
    ⟨fun j ↦ a (d - j), fun j hj ↦ ha (d - j) (Nat.sub_le d j), ?_⟩
  rw [Polynomial.sum_comp]
  refine Polynomial.funext fun u ↦ ?_
  rw [eval_finsetSum, eval_finsetSum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ((C (a j) * bernsteinPolynomial ℝ d j).comp (1 - X)).eval u =
      (C (a j) * bernsteinPolynomial ℝ d (d - j)).eval u := by
    intro j hj
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_comp, eval_sub, eval_one, eval_X, eval_mul, eval_C, bernsteinPolynomial,
      eval_natCast, eval_pow]
    have hch : (d.choose (d - j) : ℝ) = (d.choose j : ℝ) := by exact_mod_cast Nat.choose_symm hj_le
    rw [show 1 - (1 - u) = u by ring, hch, Nat.sub_sub_self hj_le]
    ring
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_range_reflect (fun j ↦ (C (a j) * bernsteinPolynomial ℝ d (d - j)).eval u) (d + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, Nat.sub_sub_self hj_le]

private lemma exists_harnack_interval_pi {d κ : ℕ} {B : ℝ[X]}
    (hbern : HasNonnegBernstein d B) {H : ℝ} (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) Real.pi) {s : ℝ} (hs : s = H ∨ s = -H) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      (∀ u ∈ Icc a b, ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (u : ℂ)‖ ≤ 337 * (b - a)) ∧
      (∀ u ∈ Icc a b,
        ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
          2 * Real.exp (85 * (κ : ℝ)) * B.eval u) := by
  by_cases hhalf : θ₀ ≤ Real.pi / 2
  · obtain ⟨a, b, ha0, hab, hb1, hdist, hbound⟩ :=
      exists_harnack_interval hbern hH_pos hH_le hdH ⟨hθ₀.1, hhalf⟩ hs
    refine ⟨a, b, ha0, hab, hb1, fun u hu ↦ ?_, hbound⟩
    have hbu : ‖(b : ℂ) - (u : ℂ)‖ ≤ b - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
      linarith [hu.1]
    calc
      ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (u : ℂ)‖
          ≤ ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ + ‖(b : ℂ) - (u : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 336 * (b - a) + (b - a) := add_le_add hdist hbu
      _ = 337 * (b - a) := by ring
  · push Not at hhalf
    let θ₁ := Real.pi - θ₀
    have hθ₁ : θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by dsimp [θ₁]; linarith [hθ₀.2],
      by dsimp [θ₁]; linarith⟩
    have hs₁ : -s = H ∨ -s = -H :=
      hs.elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hdist₁, hbound₁⟩ :=
      exists_harnack_interval (hasNonnegBernstein_comp_one_sub hbern) hH_pos hH_le hdH hθ₁ hs₁
    have hz_eq : cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) =
        1 - cosHalfMap ((θ₁ : ℂ) + ((-s : ℝ) : ℂ) * I) := by
      rw [← cosHalfMap_pi_sub]; congr 1; dsimp [θ₁]; push_cast; ring
    have heval_c : (B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)) =
        ((B.comp (1 - X)).map (algebraMap ℝ ℂ)).eval
          (cosHalfMap ((θ₁ : ℂ) + ((-s : ℝ) : ℂ) * I)) := by
      rw [hz_eq, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
        eval_comp, eval_sub, eval_one, eval_X]
    refine ⟨1 - b₁, 1 - a₁, by linarith, by linarith, by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hsub_eq : cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (u : ℂ) =
          -(cosHalfMap ((θ₁ : ℂ) + ((-s : ℝ) : ℂ) * I) - (b₁ : ℂ)) +
            (((1 - b₁) - u : ℝ) : ℂ) := by
        rw [hz_eq]; push_cast; ring
      have hu_dist : ‖(((1 - b₁) - u : ℝ) : ℂ)‖ ≤ (1 - a₁) - (1 - b₁) := by
        rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [hu.1])]
        linarith [hu.2]
      calc
        ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (u : ℂ)‖
            ≤ ‖-(cosHalfMap ((θ₁ : ℂ) + ((-s : ℝ) : ℂ) * I) - (b₁ : ℂ))‖ +
              ‖(((1 - b₁) - u : ℝ) : ℂ)‖ := by
              rw [hsub_eq]; exact norm_add_le _ _
        _ ≤ 336 * (b₁ - a₁) + ((1 - a₁) - (1 - b₁)) := by
              rw [norm_neg]; exact add_le_add hdist₁ hu_dist
        _ = 337 * ((1 - a₁) - (1 - b₁)) := by ring
    · rw [heval_c]
      have hu₁ : 1 - u ∈ Icc a₁ b₁ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa [eval_comp] using hbound₁ (1 - u) hu₁

/-! ### Step 2: Lagrange extrapolation bound on subintervals -/

private lemma exists_point_norm_eval_le_of_interval {κ : ℕ} (hκ : 1 ≤ κ) {A : ℝ[X]}
    (hA : A.natDegree ≤ κ) {a b : ℝ} (hab : a < b) {w : ℂ}
    (hw : ∀ u ∈ Icc a b, ‖w - (u : ℂ)‖ ≤ 337 * (b - a)) :
    ∃ u₀ ∈ Icc a b,
      ‖(A.map (algebraMap ℝ ℂ)).eval w‖ ≤ (1348 * Real.exp 1) ^ κ * |A.eval u₀| := by
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let u (j : ℕ) : ℝ := a + (b - a) * ((j : ℝ) / (κ : ℝ))
  have hu_mem : ∀ j ∈ Finset.range (κ + 1), u j ∈ Icc a b := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp [u]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (b - a) * ((j : ℝ) / (κ : ℝ)) := by positivity
      linarith
    · have hdiv : (j : ℝ) / (κ : ℝ) ≤ 1 := (div_le_one hκ_pos).mpr hj_le
      nlinarith
  have hu_inj : Set.InjOn u (Finset.range (κ + 1)) := by
    intro i _ j _ hij
    dsimp [u] at hij
    have hdiv : (i : ℝ) / (κ : ℝ) = (j : ℝ) / (κ : ℝ) :=
      mul_left_cancel₀ hba_pos.ne' (by linarith)
    exact Nat.cast_injective (div_left_inj₀ hκ_pos.ne' |>.mp hdiv)
  let L (j : ℕ) : ℝ[X] :=
    ∏ i ∈ (Finset.range (κ + 1)).erase j, C ((u j - u i)⁻¹) * (X - C (u i))
  have hL_deg : ∀ j ∈ Finset.range (κ + 1), (L j).natDegree ≤ κ := by
    intro j hj
    refine (natDegree_prod_le _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.range (κ + 1)).erase j,
        (C ((u j - u i)⁻¹) * (X - C (u i))).natDegree ≤ 1 := fun i _ ↦
      natDegree_mul_le.trans (by simp)
    calc
      ∑ i ∈ (Finset.range (κ + 1)).erase j,
          (C ((u j - u i)⁻¹) * (X - C (u i))).natDegree
        ≤ ∑ _i ∈ (Finset.range (κ + 1)).erase j, (1 : ℕ) :=
          Finset.sum_le_sum (f := fun i ↦ (C ((u j - u i)⁻¹) * (X - C (u i))).natDegree) hterm
      _ = ((Finset.range (κ + 1)).erase j).card := by simp
      _ = κ := by rw [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel]
  have hL_eval : ∀ j ∈ Finset.range (κ + 1), ∀ k ∈ Finset.range (κ + 1),
      (L j).eval (u k) = if k = j then 1 else 0 := by
    intro j hj k hk
    dsimp [L]
    rw [eval_prod]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : u k - u i ≠ 0 := sub_ne_zero.mpr fun h ↦
        (Finset.ne_of_mem_erase hi).symm (hu_inj hk (Finset.mem_of_mem_erase hi) h)
      simp [hij]
    · simp only [hkj, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, hk⟩) ?_
      simp
  have hA_interp : A = ∑ j ∈ Finset.range (κ + 1), C (A.eval (u j)) * L j := by
    let D : ℝ[X] := A - ∑ j ∈ Finset.range (κ + 1), C (A.eval (u j)) * L j
    have hD_deg : D.natDegree ≤ κ := by
      refine (natDegree_sub_le _ _).trans (max_le hA ((natDegree_sum_le _ _).trans ?_))
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le κ, fun j hj ↦ ?_⟩
      dsimp only [Function.comp_apply]
      exact natDegree_mul_le.trans (by simpa using hL_deg j hj)
    have hD_zeros : ∀ x ∈ (Finset.range (κ + 1)).image u, D.eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [D, eval_sub, eval_finsetSum, eval_mul, eval_C]
      rw [Finset.sum_eq_single k]
      · rw [hL_eval k hk k hk]; simp
      · intro j hj hjk; rw [hL_eval j hj k hk]; simp [Ne.symm hjk]
      · intro hnk; exact absurd hk hnk
    have hcard : D.natDegree < ((Finset.range (κ + 1)).image u).card := by
      rw [Finset.card_image_of_injOn hu_inj, Finset.card_range]
      omega
    have hD_zero : D = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D
      ((Finset.range (κ + 1)).image u) hD_zeros hcard
    exact sub_eq_zero.mp hD_zero
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.range (κ + 1)) (fun j ↦ |A.eval (u j)|)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ κ)⟩
  refine ⟨u j₀, hu_mem j₀ hj₀_mem, ?_⟩
  set M_nodes := |A.eval (u j₀)|
  have hM_nn : 0 ≤ M_nodes := abs_nonneg _
  have hL_norm : ∀ j ∈ Finset.range (κ + 1),
      ‖((L j).map (algebraMap ℝ ℂ)).eval w‖ ≤ (674 * Real.exp 1) ^ κ := by
    intro j hj
    have hj_le : j ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp [L]
    rw [Polynomial.map_prod, eval_prod, norm_prod]
    have hnum : ∏ i ∈ (Finset.range (κ + 1)).erase j,
        ‖((C ((u j - u i)⁻¹) * (X - C (u i))).map (algebraMap ℝ ℂ)).eval w‖ =
        (∏ i ∈ (Finset.range (κ + 1)).erase j, ‖w - (u i : ℂ)‖) /
          (∏ i ∈ (Finset.range (κ + 1)).erase j, |u j - u i|) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        eval_mul, eval_C, eval_sub, eval_X, norm_mul]
      change ‖(((u j - u i)⁻¹ : ℝ) : ℂ)‖ * ‖w - (u i : ℂ)‖ = ‖w - (u i : ℂ)‖ / |u j - u i|
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
    rw [hnum]
    have hprod_bound : ∀ s : Finset ℕ, (∀ i ∈ s, ‖w - (u i : ℂ)‖ ≤ 337 * (b - a)) →
        ∏ i ∈ s, ‖w - (u i : ℂ)‖ ≤ ∏ _i ∈ s, (337 * (b - a)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert i s hi ih =>
        intro hs
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hs i (Finset.mem_insert_self i s))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have htop : ∏ i ∈ (Finset.range (κ + 1)).erase j, ‖w - (u i : ℂ)‖ ≤
        (337 * (b - a)) ^ κ := by
      calc
        ∏ i ∈ (Finset.range (κ + 1)).erase j, ‖w - (u i : ℂ)‖
            ≤ ∏ _i ∈ (Finset.range (κ + 1)).erase j, (337 * (b - a)) :=
          hprod_bound _ (fun i hi ↦ hw (u i) (hu_mem i (Finset.mem_of_mem_erase hi)))
        _ = (337 * (b - a)) ^ ((Finset.range (κ + 1)).erase j).card := Finset.prod_const _
        _ = (337 * (b - a)) ^ κ := by
          rw [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel]
    have hbot_eq : ∏ i ∈ (Finset.range (κ + 1)).erase j, |u j - u i| =
        ((b - a) / (κ : ℝ)) ^ κ * ((j.factorial : ℝ) * ((κ - j).factorial : ℝ)) := by
      have hfactor : ∀ i ∈ (Finset.range (κ + 1)).erase j,
          |u j - u i| = ((b - a) / (κ : ℝ)) * |(j : ℝ) - (i : ℝ)| := by
        intro i _
        have heq : u j - u i = ((b - a) / (κ : ℝ)) * ((j : ℝ) - (i : ℝ)) := by
          dsimp [u]; ring
        rw [heq, abs_mul, abs_of_pos (div_pos hba_pos hκ_pos)]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel]
      congr 1
      have hsplit : (Finset.range (κ + 1)).erase j =
          Finset.range j ∪ Finset.Ico (j + 1) (κ + 1) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (κ + 1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_range] at hi1
        rw [Finset.mem_Ico] at hi2
        omega
      rw [hsplit, Finset.prod_union hdisj]
      congr 1
      · have hleft : ∏ i ∈ Finset.range j, |(j : ℝ) - (i : ℝ)| =
            ∏ m ∈ Finset.range j, ((m + 1 : ℕ) : ℝ) := by
          rw [← Finset.prod_range_reflect]
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hm_lt : m < j := Finset.mem_range.mp hm
          have hcast : (((j - 1 - m) + (m + 1) : ℕ) : ℝ) = (j : ℝ) := by
            exact_mod_cast (show (j - 1 - m) + (m + 1) = j by omega)
          rw [Nat.cast_add] at hcast
          have hsub_eq : (j : ℝ) - ((j - 1 - m : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by linarith
          rw [hsub_eq, abs_of_pos (by positivity)]
        rw [hleft, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
      · have hright : ∏ i ∈ Finset.Ico (j + 1) (κ + 1), |(j : ℝ) - (i : ℝ)| =
            ∏ m ∈ Finset.range (κ - j), ((m + 1 : ℕ) : ℝ) := by
          rw [Finset.prod_Ico_eq_prod_range]
          refine Finset.prod_congr (by congr 1; omega) fun m _ ↦ ?_
          have hsub_eq : (j : ℝ) - ((j + 1 + m : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub_eq, abs_neg, abs_of_pos (by positivity)]
        rw [hright, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    have hfact_ge : (κ.factorial : ℝ) / (2 : ℝ) ^ κ ≤
        (j.factorial : ℝ) * ((κ - j).factorial : ℝ) := by
      have hch_le : (κ.choose j : ℝ) ≤ (2 : ℝ) ^ κ := by exact_mod_cast Nat.choose_le_two_pow κ j
      have hch_mul : (κ.choose j : ℝ) * (j.factorial : ℝ) * ((κ - j).factorial : ℝ) =
          (κ.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
      rw [div_le_iff₀ (by positivity), mul_comm]
      nlinarith [show (0 : ℝ) < (j.factorial : ℝ) * ((κ - j).factorial : ℝ) by positivity]
    have hbot_ge : (((b - a) / (κ : ℝ)) ^ κ) * ((κ.factorial : ℝ) / (2 : ℝ) ^ κ) ≤
        ∏ i ∈ (Finset.range (κ + 1)).erase j, |u j - u i| := by
      rw [hbot_eq]
      exact mul_le_mul_of_nonneg_left hfact_ge (by positivity)
    have hexp_ge : ((κ : ℝ) ^ κ) / (κ.factorial : ℝ) ≤ (Real.exp 1) ^ κ := by
      have hterm := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg κ) (κ + 1)
      have hmem : κ ∈ Finset.range (κ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self κ)
      have hsingle : (κ : ℝ) ^ κ / (κ.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (κ + 1), (κ : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (κ : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) hmem
      rw [← Real.exp_nat_mul, mul_one]
      exact hsingle.trans hterm
    calc
      (∏ i ∈ (Finset.range (κ + 1)).erase j, ‖w - (u i : ℂ)‖) /
          (∏ i ∈ (Finset.range (κ + 1)).erase j, |u j - u i|)
        ≤ (337 * (b - a)) ^ κ /
            ((((b - a) / (κ : ℝ)) ^ κ) * ((κ.factorial : ℝ) / (2 : ℝ) ^ κ)) :=
          div_le_div₀ (by positivity) htop (by positivity) hbot_ge
      _ = ((337 : ℝ) ^ κ * (2 : ℝ) ^ κ) * (((κ : ℝ) ^ κ) / (κ.factorial : ℝ)) := by
          have hba_ne : (b - a) ^ κ ≠ 0 := pow_ne_zero κ hba_pos.ne'
          have hκ_ne : (κ : ℝ) ^ κ ≠ 0 := pow_ne_zero κ hκ_pos.ne'
          have hfact_ne : (κ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)
          rw [div_pow, mul_pow]
          field_simp [hba_ne, hκ_ne, hfact_ne]
      _ = (674 : ℝ) ^ κ * (((κ : ℝ) ^ κ) / (κ.factorial : ℝ)) := by
          rw [← mul_pow]; norm_num
      _ ≤ (674 : ℝ) ^ κ * (Real.exp 1) ^ κ :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = (674 * Real.exp 1) ^ κ := (mul_pow _ _ _).symm
  rw [hA_interp, Polynomial.map_sum, eval_finsetSum]
  have hκ1_le : ((κ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ κ := by
    have h1 : κ + 1 ≤ 2 ^ κ := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact_mod_cast h1
  calc
    ‖∑ j ∈ Finset.range (κ + 1),
        ((C (A.eval (u j)) * L j).map (algebraMap ℝ ℂ)).eval w‖
      ≤ ∑ j ∈ Finset.range (κ + 1),
          ‖((C (A.eval (u j)) * L j).map (algebraMap ℝ ℂ)).eval w‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (κ + 1), M_nodes * (674 * Real.exp 1) ^ κ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, norm_mul]
        change ‖((A.eval (u j) : ℝ) : ℂ)‖ *
            ‖((L j).map (algebraMap ℝ ℂ)).eval w‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hj₀_max j hj) (hL_norm j hj) (norm_nonneg _) hM_nn
    _ = ((κ + 1 : ℕ) : ℝ) * (M_nodes * (674 * Real.exp 1) ^ κ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ κ * (M_nodes * (674 * Real.exp 1) ^ κ) :=
        mul_le_mul_of_nonneg_right hκ1_le (by positivity)
    _ = (1348 * Real.exp 1) ^ κ * M_nodes := by
        have h1348 : 2 * (674 * Real.exp 1) = 1348 * Real.exp 1 := by ring
        calc
          (2 : ℝ) ^ κ * (M_nodes * (674 * Real.exp 1) ^ κ)
              = ((2 : ℝ) ^ κ * (674 * Real.exp 1) ^ κ) * M_nodes := by ring
          _ = (1348 * Real.exp 1) ^ κ * M_nodes := by rw [← mul_pow, h1348]

/-! ### Step 3: Upper half-disk harmonic barrier for entire conjugate-symmetric functions -/

private noncomputable def mobiusUpper (z : ℂ) : ℂ :=
  (1 + z) / (1 - z)

private noncomputable def upperHalfDiskBarrier (z : ℂ) : ℝ :=
  (2 / Real.pi) * (Complex.log (mobiusUpper z)).im

private lemma mobiusUpper_re_im {z : ℂ} (hz : z ≠ 1) :
    (mobiusUpper z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) ∧
    (mobiusUpper z).im = 2 * z.im / Complex.normSq (1 - z) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hns : Complex.normSq (1 - z) ≠ 0 := (Complex.normSq_pos.mpr h1z).ne'
  dsimp [mobiusUpper]
  rw [Complex.div_re, Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  constructor
  · field_simp [hns]; simp only [Complex.normSq_apply]; ring
  · field_simp [hns]; ring

private lemma mobiusUpper_mem_slitPlane_of_mem_halfDisk {z : ℂ} (hz_im : 0 < z.im) :
    mobiusUpper z ∈ Complex.slitPlane := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz_im
  have him : 0 < (mobiusUpper z).im := by
    rw [(mobiusUpper_re_im hz1).2]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm))
  exact Complex.mem_slitPlane_iff.mpr (Or.inr him.ne')

private lemma mobiusUpper_mem_slitPlane_of_real_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    mobiusUpper (t : ℂ) ∈ Complex.slitPlane := by
  have heq : mobiusUpper (t : ℂ) = (((1 + t) / (1 - t) : ℝ) : ℂ) := by
    dsimp [mobiusUpper]
    push_cast
    rfl
  rw [heq]
  exact Complex.ofReal_mem_slitPlane.mpr (div_pos (by linarith [ht.1]) (by linarith [ht.2]))

private lemma upperHalfDiskBarrier_harmonicOnNhd :
    InnerProductSpace.HarmonicOnNhd upperHalfDiskBarrier {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
  intro z hz
  have hmob : AnalyticAt ℂ mobiusUpper z := by
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hz)
    exact (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) h1z
  have hlog : AnalyticAt ℂ (fun w ↦ Complex.log (mobiusUpper w)) z :=
    hmob.clog (mobiusUpper_mem_slitPlane_of_mem_halfDisk hz.2)
  exact hlog.harmonicAt_im.const_smul

private lemma upperHalfDiskBarrier_continuousAt_of_slitPlane {z : ℂ} (hz1 : z ≠ 1)
    (hslit : mobiusUpper z ∈ Complex.slitPlane) :
    ContinuousAt upperHalfDiskBarrier z := by
  have hmob : ContinuousAt mobiusUpper z :=
    (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (sub_ne_zero.mpr hz1.symm)
  have hlog : ContinuousAt (fun w ↦ Complex.log (mobiusUpper w)) z :=
    hmob.clog hslit
  exact continuous_const.continuousAt.mul (Complex.continuous_im.continuousAt.comp hlog)

private lemma upperHalfDiskBarrier_nonneg_of_im_pos {z : ℂ} (hz_im : 0 < z.im) :
    0 ≤ upperHalfDiskBarrier z := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz_im
  have him : 0 < (mobiusUpper z).im := by
    rw [(mobiusUpper_re_im hz1).2]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm))
  dsimp [upperHalfDiskBarrier]
  rw [Complex.log_im]
  exact mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr him.le)

private lemma upperHalfDiskBarrier_ofReal_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    upperHalfDiskBarrier (t : ℂ) = 0 := by
  have heq : mobiusUpper (t : ℂ) = (((1 + t) / (1 - t) : ℝ) : ℂ) := by
    dsimp [mobiusUpper]; push_cast; rfl
  dsimp [upperHalfDiskBarrier]
  rw [heq, ← Complex.ofReal_log (div_nonneg (by linarith [ht.1]) (by linarith [ht.2])),
    Complex.ofReal_im, mul_zero]

private lemma upperHalfDiskBarrier_sphere_im_pos {z : ℂ} (hnorm : ‖z‖ = 1) (hz_im : 0 < z.im) :
    upperHalfDiskBarrier z = 1 := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz_im
  obtain ⟨hre, him⟩ := mobiusUpper_re_im hz1
  rw [hnorm, one_pow, sub_self, zero_div] at hre
  have him_pos : 0 < (mobiusUpper z).im := by
    rw [him]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm))
  have harg : (mobiusUpper z).arg = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him_pos⟩
  dsimp [upperHalfDiskBarrier]
  rw [Complex.log_im, harg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma upperHalfDiskBarrier_le_near_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 100) :
    |upperHalfDiskBarrier z| ≤ (14 / Real.pi) * ‖z‖ := by
  have h1z_ge : 99 / 100 ≤ ‖(1 : ℂ) - z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - z‖ + ‖z‖ := by
      calc
        ‖(1 : ℂ)‖ = ‖((1 : ℂ) - z) + z‖ := by ring_nf
        _ ≤ ‖(1 : ℂ) - z‖ + ‖z‖ := norm_add_le _ _
    rw [norm_one] at htri
    linarith
  have hw_sub : ‖mobiusUpper z - 1‖ ≤ 3 * ‖z‖ := by
    have heq : mobiusUpper z - 1 = 2 * z / (1 - z) := by
      have h1z : (1 : ℂ) - z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1z_ge; linarith
      dsimp [mobiusUpper]
      field_simp [h1z]
      ring
    rw [heq, norm_div, norm_mul, Complex.norm_ofNat]
    calc
      2 * ‖z‖ / ‖(1 : ℂ) - z‖ ≤ 2 * ‖z‖ / (99 / 100) := by gcongr
      _ ≤ 3 * ‖z‖ := by linarith [norm_nonneg z]
  set w := mobiusUpper z
  have hw_re : 97 / 100 ≤ w.re := by
    have hre_diff : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_le.mp hre_diff).1]
  have hw_im : |w.im| ≤ 3 * ‖z‖ := by
    have him_diff : |w.im| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_im_le_norm (w - 1)
    exact him_diff.trans hw_sub
  have hw_pos : 0 < w.re := by linarith
  have hw_norm_ge : 97 / 100 ≤ ‖w‖ :=
    hw_re.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hy_le : |w.im / ‖w‖| ≤ (7 / 2) * ‖z‖ := by
    rw [abs_div, abs_norm]
    calc
      |w.im| / ‖w‖ ≤ (3 * ‖z‖) / (97 / 100) := by gcongr
      _ ≤ (7 / 2) * ‖z‖ := by linarith [norm_nonneg z]
  have harg_le : |w.arg| ≤ 7 * ‖z‖ := by
    rw [Complex.arg_of_re_nonneg hw_pos.le]
    set t := |w.im / ‖w‖|
    have ht0 : 0 ≤ t := abs_nonneg _
    have h2t : 2 * t ≤ Real.pi / 2 := by
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      linarith [norm_nonneg z]
    have hsin : t ≤ Real.sin (2 * t) := by
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · simp [← h0]
      · have hcube := Real.sin_gt_sub_cube (show 0 < 2 * t by linarith)
        have hsmall : t ≤ 1 / 20 := by dsimp [t]; linarith [norm_nonneg z]
        have ht3 : (2 * t) ^ 3 / 6 ≤ t := by nlinarith [sq_nonneg t]
        linarith
    have harcsin_t : Real.arcsin t ≤ 2 * t :=
      (Real.arcsin_le_iff_le_sin
        ⟨by linarith, by have : t ≤ 7 / 2 * ‖z‖ := hy_le; linarith [norm_nonneg z]⟩
        ⟨by linarith [show (0 : ℝ) ≤ Real.pi / 2 by positivity], h2t⟩).mpr hsin
    have habs_arcsin : |Real.arcsin (w.im / ‖w‖)| ≤ Real.arcsin t := by
      refine abs_le.mpr ⟨?_, Real.arcsin_le_arcsin (le_abs_self _)⟩
      rw [← Real.arcsin_neg]
      exact Real.arcsin_le_arcsin (neg_le_of_abs_le le_rfl)
    simp only [t] at hy_le harcsin_t habs_arcsin
    linarith
  dsimp [upperHalfDiskBarrier]
  rw [Complex.log_im, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  calc
    2 / Real.pi * |w.arg| ≤ 2 / Real.pi * (7 * ‖z‖) := by gcongr
    _ = (14 / Real.pi) * ‖z‖ := by ring

private noncomputable def cornerBarrier (z : ℂ) : ℝ :=
  Real.log (2 / ‖z - 1‖) + Real.log (2 / ‖z + 1‖)

private lemma cornerBarrier_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    0 ≤ cornerBarrier z := by
  have hd1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hd2_pos : 0 < ‖z + 1‖ :=
    norm_pos_iff.mpr (fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h))
  have hd1_le : ‖z - 1‖ ≤ 2 := (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
  have hd2_le : ‖z + 1‖ ≤ 2 := (norm_add_le z 1).trans (by rw [norm_one]; linarith)
  dsimp [cornerBarrier]
  exact add_nonneg (Real.log_nonneg ((one_le_div hd1_pos).mpr hd1_le))
    (Real.log_nonneg ((one_le_div hd2_pos).mpr hd2_le))

private lemma cornerBarrier_harmonicOnNhd :
    InnerProductSpace.HarmonicOnNhd cornerBarrier {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
  intro z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hz)
  have hzm1 : z + 1 ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_left h] at hz
  have h1 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w - 1‖) z :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hz1
  have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w + 1‖) z :=
    (analyticAt_id.add analyticAt_const).harmonicAt_log_norm hzm1
  have heq_nhds : cornerBarrier =ᶠ[𝓝 z]
      ((fun _ : ℂ ↦ 2 * Real.log 2) -
        ((fun w : ℂ ↦ Real.log ‖w - 1‖) + (fun w : ℂ ↦ Real.log ‖w + 1‖))) := by
    have ho1 : ∀ᶠ w : ℂ in 𝓝 z, w - 1 ≠ 0 :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz1)
    have ho2 : ∀ᶠ w : ℂ in 𝓝 z, w + 1 ≠ 0 :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hzm1)
    filter_upwards [ho1, ho2] with w hw1 hw2
    dsimp [cornerBarrier]
    rw [Real.log_div (by norm_num) (norm_ne_zero_iff.mpr hw1),
      Real.log_div (by norm_num) (norm_ne_zero_iff.mpr hw2)]
    ring
  rw [InnerProductSpace.harmonicAt_congr_nhds heq_nhds]
  exact (InnerProductSpace.harmonicOnNhd_const _ z (Set.mem_univ z)).sub (h1.add h2)

private lemma half_disk_subharmonic_bound {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G)
    (hG_conj : ∀ z : ℂ, G (star z) = star (G z)) {κ : ℕ} (hκ : 1 ≤ κ)
    {M C_P : ℝ} (hM_pos : 0 < M) (hCP_ge : 2 ≤ C_P)
    (hG_real : ∀ t ∈ Icc (-1 : ℝ) 1, ‖G (t : ℂ)‖ ≤ M)
    (hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖G z‖ ≤ C_P ^ κ * M)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / (100 * (κ : ℝ))) :
    ‖G z‖ ≤ C_P * M := by
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hz_le_one : ‖z‖ ≤ 1 := hz.trans (by
    rw [div_le_one (by positivity)]; nlinarith)
  by_cases hz_im_zero : z.im = 0
  · have hz_re : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hz_im_zero.symm
    have hre_mem : z.re ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
      have := Complex.abs_re_le_norm z; linarith)
    rw [← hz_re]
    exact (hG_real z.re hre_mem).trans (le_mul_of_one_le_left hM_pos.le (by linarith))
  by_cases hGz : G z = 0
  · rw [hGz, norm_zero]; positivity
  suffices hupper : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 < w.im → G w ≠ 0 →
      Real.log ‖G w‖ ≤ Real.log M + (κ : ℝ) * Real.log C_P * upperHalfDiskBarrier w by
    have hz_100 : ‖z‖ ≤ 1 / 100 :=
      hz.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    have hCP_log_nn : 0 ≤ Real.log C_P := Real.log_nonneg (by linarith)
    have hbar_bound : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / (100 * (κ : ℝ)) → ‖ζ‖ ≤ 1 / 100 →
        upperHalfDiskBarrier ζ ≤ 1 / (10 * (κ : ℝ)) := by
      intro ζ hζ hζ100
      calc
        upperHalfDiskBarrier ζ ≤ |upperHalfDiskBarrier ζ| := le_abs_self _
        _ ≤ (14 / Real.pi) * ‖ζ‖ := upperHalfDiskBarrier_le_near_zero hζ100
        _ ≤ (14 / Real.pi) * (1 / (100 * (κ : ℝ))) := by gcongr
        _ ≤ 1 / (10 * (κ : ℝ)) := by
            have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hlog_z : Real.log ‖G z‖ ≤ Real.log M + (κ : ℝ) * Real.log C_P * (1 / (10 * (κ : ℝ))) := by
      rcases lt_or_gt_of_ne hz_im_zero with hneg | hpos
      · have hstar_norm1 : ‖star z‖ ≤ 1 := by simpa using hz_le_one
        have hstar_im : 0 < (star z).im := by simp [hneg]
        have hGstar_ne : G (star z) ≠ 0 := by
          intro h0
          have hcz := hG_conj z
          rw [h0, eq_comm, star_eq_zero] at hcz
          exact hGz hcz
        have hs := hupper (star z) hstar_norm1 hstar_im hGstar_ne
        rw [hG_conj, norm_star] at hs
        have hbar_s := hbar_bound (star z) (by simpa using hz) (by simpa using hz_100)
        calc
          Real.log ‖G z‖ ≤ Real.log M + (κ : ℝ) * Real.log C_P * upperHalfDiskBarrier (star z) := hs
          _ ≤ Real.log M + (κ : ℝ) * Real.log C_P * (1 / (10 * (κ : ℝ))) := by gcongr
      · have hbar_z := hbar_bound z hz hz_100
        calc
          Real.log ‖G z‖ ≤ Real.log M + (κ : ℝ) * Real.log C_P * upperHalfDiskBarrier z :=
            hupper z hz_le_one hpos hGz
          _ ≤ Real.log M + (κ : ℝ) * Real.log C_P * (1 / (10 * (κ : ℝ))) := by gcongr
    have hlog_le : Real.log ‖G z‖ ≤ Real.log (C_P * M) := by
      rw [Real.log_mul (by linarith) hM_pos.ne']
      calc
        Real.log ‖G z‖ ≤ Real.log M + (κ : ℝ) * Real.log C_P * (1 / (10 * (κ : ℝ))) := hlog_z
        _ = Real.log M + (1 / 10) * Real.log C_P := by field_simp [hκ_pos.ne']
        _ ≤ Real.log C_P + Real.log M := by linarith
    exact (Real.log_le_log_iff (norm_pos_iff.mpr hGz) (by positivity)).mp hlog_le
  intro w hw_norm hw_im hGw
  let D_cl : Set ℂ := {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im}
  have hD_compact : IsCompact D_cl := by
    rw [show D_cl = Metric.closedBall (0 : ℂ) 1 ∩ {ζ : ℂ | 0 ≤ ζ.im} by
      ext ζ; simp [D_cl, Metric.mem_closedBall, dist_zero_right]]
    exact (isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨ζ_max, _, hG_max_spec⟩ := hD_compact.exists_isMaxOn ⟨0, by simp [D_cl]⟩
    (hG_diff.continuous.norm.continuousOn)
  set M_top : ℝ := max (C_P ^ κ * M) (‖G ζ_max‖ + 1)
  have hM_top_pos : 0 < M_top := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hG_le_top : ∀ ζ ∈ D_cl, ‖G ζ‖ ≤ M_top := fun ζ hζ ↦
    (hG_max_spec hζ).trans (le_trans (by linarith) (le_max_right _ _))
  have hCP_nn : 0 ≤ (κ : ℝ) * Real.log C_P :=
    mul_nonneg hκ_pos.le (Real.log_nonneg (by linarith))
  have hbar_nn_of_cl : ∀ η ∈ D_cl, η ≠ 1 → η ≠ -1 → 0 ≤ upperHalfDiskBarrier η := by
    intro η hη hη1 hηm1
    rcases eq_or_lt_of_le hη.2 with him0 | him_pos
    · have hre_mem : η.re ∈ Ioo (-1 : ℝ) 1 := by
        rcases abs_le.mp ((Complex.abs_re_le_norm η).trans hη.1) with ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
        · intro heq; exact hηm1 (Complex.ext heq.symm (by simpa using him0.symm))
        · intro heq; exact hη1 (Complex.ext heq him0.symm)
      rw [← (Complex.ext rfl him0 : ((η.re : ℝ) : ℂ) = η), upperHalfDiskBarrier_ofReal_Ioo hre_mem]
    · exact upperHalfDiskBarrier_nonneg_of_im_pos him_pos
  have h_eps : ∀ ε > 0, Real.log ‖G w‖ ≤
      Real.log M + (κ : ℝ) * Real.log C_P * upperHalfDiskBarrier w + ε * cornerBarrier w := by
    intro ε hε
    let expo (ζ : ℂ) : ℝ :=
      -Real.log M - (κ : ℝ) * Real.log C_P * upperHalfDiskBarrier ζ - ε * cornerBarrier ζ
    let Φ (ζ : ℂ) : ℝ := if ζ = 1 ∨ ζ = -1 then 0 else ‖G ζ‖ * Real.exp (expo ζ)
    have hΦ_nonneg : ∀ ζ ∈ D_cl, 0 ≤ Φ ζ := fun ζ _ ↦ by
      by_cases h : ζ = 1 ∨ ζ = -1
      · simp [Φ, h]
      · simp only [Φ, h, ↓reduceIte]; positivity
    have hΦ_cont : ContinuousOn Φ D_cl := by
      intro ζ hζ
      by_cases hcorner : ζ = 1 ∨ ζ = -1
      · have hΦζ : Φ ζ = 0 := by dsimp [Φ]; split_ifs; rfl
        rw [ContinuousWithinAt, hΦζ]
        refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        let B_cut : ℝ := (Real.log (M_top / (δ / 2)) - Real.log M) / ε
        let r_cut : ℝ := min (1 / 2) (2 * Real.exp (-max 0 B_cut))
        have hr_cut_pos : 0 < r_cut := lt_min (by norm_num) (by positivity)
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨D_cl ∩ Metric.ball ζ r_cut,
          inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hr_cut_pos), fun η hη ↦ ?_⟩
        by_cases hη_c : η = 1 ∨ η = -1
        · simp [Φ, hη_c, hδ]
        · push Not at hη_c
          have hdist_c : ‖η - 1‖ < 2 * Real.exp (-max 0 B_cut) ∨
              ‖η + 1‖ < 2 * Real.exp (-max 0 B_cut) := by
            have hball : ‖η - ζ‖ < r_cut := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hη.2
            rcases hcorner with rfl | rfl
            · exact Or.inl (hball.trans_le (min_le_right _ _))
            · right; simpa [sub_neg_eq_add] using hball.trans_le (min_le_right _ _)
          have hcb_big : B_cut ≤ cornerBarrier η := by
            have hd1_pos : 0 < ‖η - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hη_c.1)
            have hd2_pos : 0 < ‖η + 1‖ :=
              norm_pos_iff.mpr (fun h ↦ hη_c.2 (eq_neg_of_add_eq_zero_left h))
            have hd1_le : ‖η - 1‖ ≤ 2 :=
              (norm_sub_le η 1).trans (by rw [norm_one]; linarith [hη.1.1])
            have hd2_le : ‖η + 1‖ ≤ 2 :=
              (norm_add_le η 1).trans (by rw [norm_one]; linarith [hη.1.1])
            dsimp [cornerBarrier]
            have hexp_inv : Real.exp (max 0 B_cut) * Real.exp (-max 0 B_cut) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rcases hdist_c with h1 | h2
            · have hlog1 : max 0 B_cut ≤ Real.log (2 / ‖η - 1‖) := by
                rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd1_pos]
                nlinarith [Real.exp_pos (max 0 B_cut)]
              have hlog2 : 0 ≤ Real.log (2 / ‖η + 1‖) :=
                Real.log_nonneg ((one_le_div hd2_pos).mpr hd2_le)
              linarith [le_max_right (0 : ℝ) B_cut]
            · have hlog2 : max 0 B_cut ≤ Real.log (2 / ‖η + 1‖) := by
                rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd2_pos]
                nlinarith [Real.exp_pos (max 0 B_cut)]
              have hlog1 : 0 ≤ Real.log (2 / ‖η - 1‖) :=
                Real.log_nonneg ((one_le_div hd1_pos).mpr hd1_le)
              linarith [le_max_right (0 : ℝ) B_cut]
          have hbar_nn := hbar_nn_of_cl η hη.1 hη_c.1 hη_c.2
          have hexpo_le : expo η ≤ -Real.log (M_top / (δ / 2)) := by
            have hmul_cb : ε * B_cut ≤ ε * cornerBarrier η :=
              mul_le_mul_of_nonneg_left hcb_big hε.le
            have hε_B : ε * B_cut = Real.log (M_top / (δ / 2)) - Real.log M := by
              dsimp [B_cut]; field_simp [hε.ne']
            dsimp [expo]; nlinarith [mul_nonneg hCP_nn hbar_nn]
          have hexp_bound : Real.exp (expo η) ≤ (δ / 2) / M_top := by
            have h1 : Real.exp (-Real.log (M_top / (δ / 2))) = (δ / 2) / M_top := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            exact (Real.exp_le_exp.mpr hexpo_le).trans_eq h1
          have hΦη_le : Φ η ≤ δ / 2 := by
            simp only [Φ, hη_c, or_self, ↓reduceIte]
            calc
              ‖G η‖ * Real.exp (expo η) ≤ M_top * ((δ / 2) / M_top) :=
                mul_le_mul (hG_le_top η hη.1) hexp_bound (Real.exp_nonneg _) hM_top_pos.le
              _ = δ / 2 := mul_div_cancel₀ _ hM_top_pos.ne'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nonneg η hη.1)]; linarith
      · push Not at hcorner
        have hslit : mobiusUpper ζ ∈ Complex.slitPlane := by
          rcases eq_or_lt_of_le hζ.2 with him0 | him_pos
          · have hre_mem : ζ.re ∈ Ioo (-1 : ℝ) 1 := by
              rcases abs_le.mp ((Complex.abs_re_le_norm ζ).trans hζ.1) with ⟨h1, h2⟩
              refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
              · intro heq; exact hcorner.2 (Complex.ext heq.symm (by simpa using him0.symm))
              · intro heq; exact hcorner.1 (Complex.ext heq him0.symm)
            rw [← (Complex.ext rfl him0 : ((ζ.re : ℝ) : ℂ) = ζ)]
            exact mobiusUpper_mem_slitPlane_of_real_Ioo hre_mem
          · exact mobiusUpper_mem_slitPlane_of_mem_halfDisk him_pos
        have hbar_cont : ContinuousAt upperHalfDiskBarrier ζ :=
          upperHalfDiskBarrier_continuousAt_of_slitPlane hcorner.1 hslit
        have hzm1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hcorner.1
        have hzp1 : ζ + 1 ≠ 0 := fun h ↦ hcorner.2 (eq_neg_of_add_eq_zero_left h)
        have hcb_cont : ContinuousAt cornerBarrier ζ := by
          have hd1 : ContinuousAt (fun η : ℂ ↦ (2 : ℝ) / ‖η - 1‖) ζ :=
            (continuousAt_const (x := ζ) (y := (2 : ℝ))).div
              ((continuous_id.sub continuous_const).norm.continuousAt) (norm_ne_zero_iff.mpr hzm1)
          have hd2 : ContinuousAt (fun η : ℂ ↦ (2 : ℝ) / ‖η + 1‖) ζ :=
            (continuousAt_const (x := ζ) (y := (2 : ℝ))).div
              ((continuous_id.add continuous_const).norm.continuousAt) (norm_ne_zero_iff.mpr hzp1)
          have hl1 : ContinuousAt (fun η : ℂ ↦ Real.log ((2 : ℝ) / ‖η - 1‖)) ζ :=
            ContinuousAt.comp (g := Real.log) (f := fun η : ℂ ↦ (2 : ℝ) / ‖η - 1‖)
              (Real.continuousAt_log (div_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hzm1))) hd1
          have hl2 : ContinuousAt (fun η : ℂ ↦ Real.log ((2 : ℝ) / ‖η + 1‖)) ζ :=
            ContinuousAt.comp (g := Real.log) (f := fun η : ℂ ↦ (2 : ℝ) / ‖η + 1‖)
              (Real.continuousAt_log (div_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hzp1))) hd2
          exact hl1.add hl2
        have hexpo_cont : ContinuousAt expo ζ :=
          ((continuousAt_const.sub (continuousAt_const.mul hbar_cont)).sub
            (continuousAt_const.mul hcb_cont))
        have hprod_cont : ContinuousAt (fun η : ℂ ↦ ‖G η‖ * Real.exp (expo η)) ζ :=
          (hG_diff.continuous.norm.continuousAt).mul
            (Real.continuous_exp.continuousAt.comp hexpo_cont)
        have hne_nhds : ∀ᶠ η in 𝓝 ζ, ¬(η = 1 ∨ η = -1) := by
          filter_upwards [isOpen_ne.mem_nhds hcorner.1, isOpen_ne.mem_nhds hcorner.2] with
            η hη1 hη2 h
          rcases h with rfl | rfl <;> contradiction
        refine (hprod_cont.continuousWithinAt).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds hne_nhds] with η hη
              dsimp [Φ]; rw [ite_eq_right]; exact fun h ↦ absurd h hη)
          (by dsimp [Φ]; rw [ite_eq_right]; exact fun h ↦ absurd h (by tauto))
    have hΦ_bdry : ∀ η ∈ D_cl, ¬(‖η‖ < 1 ∧ 0 < η.im) → Φ η ≤ 1 := by
      intro η hη hnot_int
      by_cases hcorner : η = 1 ∨ η = -1
      · simp [Φ, hcorner]
      · push Not at hcorner
        have hbar_nn := hbar_nn_of_cl η hη hcorner.1 hcorner.2
        have hcb_nn := cornerBarrier_nonneg hη.1 hcorner.1 hcorner.2
        simp only [Φ, hcorner, or_self, ↓reduceIte]
        rcases eq_or_lt_of_le hη.2 with him0 | him_pos
        · have hre_mem : η.re ∈ Icc (-1 : ℝ) 1 :=
            abs_le.mp ((Complex.abs_re_le_norm η).trans hη.1)
          have hG_le : ‖G η‖ ≤ M := by
            rw [← (Complex.ext rfl him0 : ((η.re : ℝ) : ℂ) = η)]; exact hG_real η.re hre_mem
          have hexpo_le : expo η ≤ -Real.log M := by
            dsimp [expo]; nlinarith [mul_nonneg hCP_nn hbar_nn, mul_nonneg hε.le hcb_nn]
          calc
            ‖G η‖ * Real.exp (expo η) ≤ M * Real.exp (-Real.log M) :=
              mul_le_mul hG_le (Real.exp_le_exp.mpr hexpo_le) (Real.exp_nonneg _) hM_pos.le
            _ = M * M⁻¹ := by rw [Real.exp_neg, Real.exp_log hM_pos]
            _ = 1 := mul_inv_cancel₀ hM_pos.ne'
        · have hnorm1 : ‖η‖ = 1 := le_antisymm hη.1 (not_lt.mp fun hlt ↦ hnot_int ⟨hlt, him_pos⟩)
          have hbar1 : upperHalfDiskBarrier η = 1 :=
            upperHalfDiskBarrier_sphere_im_pos hnorm1 him_pos
          have hG_le : ‖G η‖ ≤ C_P ^ κ * M :=
            hG_sphere η (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hnorm1))
          have hexpo_le : expo η ≤ -(Real.log M + (κ : ℝ) * Real.log C_P) := by
            dsimp [expo]; rw [hbar1]; nlinarith [mul_nonneg hε.le hcb_nn]
          have hexp_eq : Real.exp (-(Real.log M + (κ : ℝ) * Real.log C_P)) = (C_P ^ κ * M)⁻¹ := by
            rw [Real.exp_neg, Real.exp_add, Real.exp_log hM_pos,
              show (κ : ℝ) * Real.log C_P = Real.log (C_P ^ κ) by rw [Real.log_pow],
              Real.exp_log (by positivity), mul_comm]
          calc
            ‖G η‖ * Real.exp (expo η) ≤ (C_P ^ κ * M) * (C_P ^ κ * M)⁻¹ := by
              rw [← hexp_eq]
              exact mul_le_mul hG_le (Real.exp_le_exp.mpr hexpo_le)
                (Real.exp_nonneg _) (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
    obtain ⟨z₀, hz₀_cl, hz₀_max⟩ := hD_compact.exists_isMaxOn ⟨0, by simp [D_cl]⟩ hΦ_cont
    have hΦ_le_one : Φ w ≤ 1 := by
      refine (hz₀_max ⟨hw_norm, hw_im.le⟩).trans ?_
      by_contra! hgt
      have hz₀_int : ‖z₀‖ < 1 ∧ 0 < z₀.im := by
        by_contra! hnot
        exact not_lt.mpr (hΦ_bdry z₀ hz₀_cl (fun ⟨h1, h2⟩ ↦ not_le.mpr h2 (hnot h1))) hgt
      have hz₀_c : ¬(z₀ = 1 ∨ z₀ = -1) := by rintro (rfl | rfl) <;> simp at hz₀_int
      have hGz₀_ne : G z₀ ≠ 0 := fun h0 ↦ by
        have : Φ z₀ = 0 := by simp [Φ, hz₀_c, h0]
        linarith
      let U_pos : Set ℂ := {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} ∩ {ζ : ℂ | 1 < Φ ζ}
      have hU_open : IsOpen U_pos := by
        have h1 : IsOpen {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} :=
          (isOpen_lt continuous_norm continuous_const).inter
            (isOpen_lt continuous_const Complex.continuous_im)
        rw [isOpen_iff_mem_nhds]
        intro ζ hζ
        have hD_nhds : D_cl ∈ 𝓝 ζ := Filter.mem_of_superset (h1.mem_nhds hζ.1)
          (fun η hη ↦ ⟨hη.1.le, hη.2.le⟩)
        have hΦ_ca : ContinuousAt Φ ζ :=
          (hΦ_cont ζ ⟨hζ.1.1.le, hζ.1.2.le⟩).continuousAt hD_nhds
        exact Filter.inter_mem (h1.mem_nhds hζ.1)
          (hΦ_ca.preimage_mem_nhds (isOpen_Ioi.mem_nhds hζ.2))
      have hG_ne_of_U : ∀ η ∈ U_pos, G η ≠ 0 := by
        intro η hη h0
        have h1 := hη.1; have hη_c : ¬(η = 1 ∨ η = -1) := by rintro (rfl | rfl) <;> simp at h1
        have hΦ0 : Φ η = 0 := by dsimp [Φ]; split_ifs; rw [h0, norm_zero, zero_mul]
        have hgtη : 1 < Φ η := hη.2; linarith
      have hlogΦ_harm : InnerProductSpace.HarmonicOnNhd (fun ζ ↦ Real.log (Φ ζ)) U_pos := by
        intro ζ hζ
        have heq_nhds : (fun η ↦ Real.log (Φ η)) =ᶠ[𝓝 ζ]
            (fun η ↦ Real.log ‖G η‖ + expo η) := by
          filter_upwards [hU_open.mem_nhds hζ] with η hη
          have h1 := hη.1; have hη_c : ¬(η = 1 ∨ η = -1) := by rintro (rfl | rfl) <;> simp at h1
          have hΦη_eq : Φ η = ‖G η‖ * Real.exp (expo η) := by dsimp [Φ]; split_ifs; rfl
          rw [hΦη_eq, Real.log_mul (norm_ne_zero_iff.mpr (hG_ne_of_U η hη)) (Real.exp_ne_zero _),
            Real.log_exp]
        rw [InnerProductSpace.harmonicAt_congr_nhds heq_nhds]
        exact ((hG_diff.analyticAt ζ).harmonicAt_log_norm (hG_ne_of_U ζ hζ)).add
          (((InnerProductSpace.harmonicOnNhd_const _ ζ (Set.mem_univ ζ)).sub
            (upperHalfDiskBarrier_harmonicOnNhd ζ hζ.1).const_smul).sub
            (cornerBarrier_harmonicOnNhd ζ hζ.1).const_smul)
      let seg (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * z₀
      have hseg_cl : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ D_cl := by
        intro t ht
        refine ⟨?_, ?_⟩
        · dsimp [seg]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
          nlinarith [hz₀_int.1, norm_nonneg z₀, ht.1]
        · dsimp [seg]; simp only [mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_nonneg (by linarith [ht.2]) hz₀_int.2.le
      have hseg_cont : ContinuousOn (fun t ↦ Φ (seg t)) (Icc (0 : ℝ) 1) :=
        hΦ_cont.comp (by fun_prop) hseg_cl
      let S_eq : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | Φ (seg t) = Φ z₀}
      have h0_mem : (0 : ℝ) ∈ S_eq := ⟨⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
      have hS_bdd : BddAbove S_eq := ⟨1, fun _ ht ↦ ht.1.2⟩
      set t_star := sSup S_eq
      have ht_star_mem_Icc : t_star ∈ Icc (0 : ℝ) 1 :=
        ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
      have ht_star_eq : Φ (seg t_star) = Φ z₀ :=
        ((hseg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
          ⟨0, h0_mem⟩ hS_bdd).2
      have ht_star_lt1 : t_star < 1 := by
        refine lt_of_le_of_ne ht_star_mem_Icc.2 fun h1 ↦ ?_
        have h0_val : Φ 0 ≤ 1 := hΦ_bdry 0 ⟨by norm_num, le_rfl⟩ (by norm_num)
        have hseg1 : seg 1 = 0 := by simp [seg]
        rw [h1, hseg1] at ht_star_eq; linarith
      have hseg_star_U : seg t_star ∈ U_pos := by
        refine ⟨?_, ?_⟩
        · by_contra hnot
          exact not_lt.mpr (hΦ_bdry (seg t_star) (hseg_cl t_star ht_star_mem_Icc)
            (fun ⟨h1, h2⟩ ↦ hnot ⟨h1, h2⟩)) (by linarith)
        · change 1 < Φ (seg t_star); linarith
      obtain ⟨ρ, hρ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open (seg t_star) hseg_star_U
      have hharm_ball : InnerProductSpace.HarmonicOnNhd
          (fun ζ ↦ Real.log (Φ z₀) - Real.log (Φ ζ)) (Metric.ball (seg t_star) ρ) := by
        intro ζ hζ
        exact (InnerProductSpace.harmonicOnNhd_const _ ζ (Set.mem_univ ζ)).sub
          (hlogΦ_harm ζ (hball_U hζ))
      have hnonneg_ball : ∀ ζ ∈ Metric.ball (seg t_star) ρ,
          0 ≤ Real.log (Φ z₀) - Real.log (Φ ζ) := by
        intro ζ hζ
        have hζ_U := hball_U hζ
        have hle := hz₀_max ⟨hζ_U.1.1.le, hζ_U.1.2.le⟩
        linarith [(Real.log_le_log_iff (lt_trans zero_lt_one hζ_U.2) (by linarith)).mpr hle]
      have hconst_ball := InnerProductSpace.HarmonicOnNhd.eqOn_zero_of_nonneg_of_eq_zero
        hharm_ball hnonneg_ball (Metric.mem_ball_self hρ_pos) (by rw [ht_star_eq, sub_self])
      let δ_t := min ((1 - t_star) / 2) (ρ / (2 * (‖z₀‖ + 1)))
      have hδ_t_pos : 0 < δ_t := lt_min (by linarith) (by positivity)
      have ht_next_mem : t_star + δ_t ∈ S_eq := by
        refine ⟨⟨by linarith [ht_star_mem_Icc.1],
          by linarith [min_le_left ((1 - t_star) / 2) (ρ / (2 * (‖z₀‖ + 1)))]⟩, ?_⟩
        have hdist_seg : dist (seg (t_star + δ_t)) (seg t_star) < ρ := by
          rw [dist_eq_norm]
          have hdiff : seg (t_star + δ_t) - seg t_star = ((-δ_t : ℝ) : ℂ) * z₀ := by
            dsimp [seg]; push_cast; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg]
          have hδ_le : δ_t ≤ ρ / (2 * (‖z₀‖ + 1)) := min_le_right _ _
          calc
            δ_t * ‖z₀‖ ≤ (ρ / (2 * (‖z₀‖ + 1))) * (‖z₀‖ + 1) :=
              mul_le_mul hδ_le (by linarith) (norm_nonneg z₀) (by positivity)
            _ = ρ / 2 := by field_simp [show ‖z₀‖ + 1 ≠ 0 by positivity]
            _ < ρ := by linarith
        have hzero := hconst_ball hdist_seg
        simp only [Pi.zero_apply, sub_eq_zero] at hzero
        exact (Real.log_injOn_pos (lt_trans zero_lt_one hgt)
          (lt_trans zero_lt_one (hball_U hdist_seg).2) hzero).symm
      linarith [le_csSup hS_bdd ht_next_mem]
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw_im
    have hwm1 : w ≠ -1 := fun h ↦ by simp [h] at hw_im
    have hw_c : ¬(w = 1 ∨ w = -1) := by tauto
    have hΦw : Φ w = ‖G w‖ * Real.exp (expo w) := by dsimp [Φ]; split_ifs; rfl
    rw [hΦw] at hΦ_le_one
    have hlog_le : Real.log (‖G w‖ * Real.exp (expo w)) ≤ Real.log 1 :=
      (Real.log_le_log_iff (mul_pos (norm_pos_iff.mpr hGw) (Real.exp_pos _)) zero_lt_one).mpr
        hΦ_le_one
    rw [Real.log_mul (norm_ne_zero_iff.mpr hGw) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_one] at hlog_le
    dsimp [expo] at hlog_le
    linarith
  have hcb_nn := cornerBarrier_nonneg hw_norm
    (fun h ↦ by simp [h] at hw_im) (fun h ↦ by simp [h] at hw_im)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases eq_or_lt_of_le hcb_nn with hcb0 | hcb_pos
  · have h1 := h_eps 1 zero_lt_one
    rw [← hcb0, mul_zero, add_zero] at h1
    linarith
  · let ε := δ / cornerBarrier w
    have hε_pos : 0 < ε := div_pos hδ hcb_pos
    have h1 := h_eps ε hε_pos
    have hmul : ε * cornerBarrier w = δ := div_mul_cancel₀ δ hcb_pos.ne'
    linarith

/-! ### Step 4: Main restricted-zeros Bernstein inequality and Lemma 3.6 -/

/-- **Restricted-zeros Bernstein inequality on $(0, 1)$** (Erdélyi 1991 / Borwein 1985; Lemma 3.6
of `arXiv:1809.07733v1`): if $\kappa \ge 1$, $P \in \mathbb{R}[X]$ has degree at most
$\nu + \kappa$ and at most $\kappa$ complex roots (counted with multiplicity) in
`openUnitDiameterDisk`, then for every $x \in (0, 1)$,
$$|P'(x)| \le c_3 \left(\frac{(\nu + \kappa)\kappa}{x(1 - x)}\right)^{1/2} \|P\|_{[0, 1]}.$$ -/
theorem restricted_zeros_bernstein_bound {ν κ : ℕ} (hκ : 1 ≤ κ) {P : ℝ[X]}
    (hP_deg : P ∈ polyDegLe (ν + κ)) [DecidablePred (· ∈ openUnitDiameterDisk)]
    (hP_roots : ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |P.derivative.eval x| ≤
      restrictedZerosBernsteinConst *
        (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
        supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u) := by
  set n : ℕ := ν + κ
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hx_den_pos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  set W_x : ℝ := (((n : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)
  have hWx_eq_sqrt : W_x = Real.sqrt (((n : ℝ) * (κ : ℝ)) / (x * (1 - x))) :=
    (Real.sqrt_eq_rpow _).symm
  have hWx_pos : 0 < W_x := by
    rw [hWx_eq_sqrt]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hn_real_pos hκ_pos) hx_den_pos)
  set M : ℝ := supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u)
  have hM_nn : 0 ≤ M := supNormOn_nonneg _ _
  by_cases hP0 : P = 0
  · rw [hP0]; simp only [derivative_zero, eval_zero, abs_zero]
    exact mul_nonneg (mul_nonneg restrictedZerosBernsteinConst_pos.le hWx_pos.le) hM_nn
  have hM_pos : 0 < M := supNormOn_poly_pos_of_ne_zero zero_lt_one hP0
  by_cases hν_le : ν ≤ κ
  · -- Case 1: `ν ≤ κ`, direct Szegő–Bernstein inequality on `[0, 1]`
    have hsb := Polynomial.szego_bernstein_interval
      (mem_polyDegLe_iff_coeff_eq_zero.mp hP_deg) zero_lt_one
      (fun u hu ↦ le_supNormOn_of_continuousOn isCompact_Icc P.continuous.continuousOn hu)
      ⟨hx.1.le, hx.2.le⟩
    have hsq1 : (x - 0) * (1 - x) * (P.derivative.eval x) ^ 2 ≤ (n : ℝ) ^ 2 * M ^ 2 := by
      linarith [sq_nonneg ((n : ℝ) * P.eval x)]
    have hn_le_2κ : (n : ℝ) ≤ 2 * (κ : ℝ) := by
      have : n ≤ 2 * κ := by omega
      exact_mod_cast this
    have hsq2 : (P.derivative.eval x) ^ 2 ≤
        (restrictedZerosBernsteinConst * W_x * M) ^ 2 := by
      have hdiv : (P.derivative.eval x) ^ 2 ≤ (n : ℝ) ^ 2 * M ^ 2 / (x * (1 - x)) := by
        rw [le_div_iff₀ hx_den_pos]
        linarith
      have hWx_sq : W_x ^ 2 = ((n : ℝ) * (κ : ℝ)) / (x * (1 - x)) := by
        rw [hWx_eq_sqrt, Real.sq_sqrt (div_pos (mul_pos hn_real_pos hκ_pos) hx_den_pos).le]
      have hC_ge2 : (2 : ℝ) ≤ restrictedZerosBernsteinConst ^ 2 := by
        rw [restrictedZerosBernsteinConst_def]
        have hexp1 : (1 : ℝ) ≤ Real.exp 86 := Real.one_le_exp (by norm_num)
        nlinarith
      calc
        (P.derivative.eval x) ^ 2 ≤ (n : ℝ) ^ 2 * M ^ 2 / (x * (1 - x)) := hdiv
        _ ≤ (2 * ((n : ℝ) * (κ : ℝ)) / (x * (1 - x))) * M ^ 2 := by
            rw [div_mul_eq_mul_div]
            have hnum : (n : ℝ) ^ 2 * M ^ 2 ≤ 2 * ((n : ℝ) * (κ : ℝ)) * M ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg M)
            exact div_le_div_of_nonneg_right hnum hx_den_pos.le
        _ ≤ (restrictedZerosBernsteinConst ^ 2 * W_x ^ 2) * M ^ 2 := by
            rw [hWx_sq, ← mul_div_assoc]
            have h1 : 2 * ((n : ℝ) * (κ : ℝ)) / (x * (1 - x)) ≤
                restrictedZerosBernsteinConst ^ 2 * ((n : ℝ) * (κ : ℝ)) / (x * (1 - x)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge2 (by positivity))
                hx_den_pos.le
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
        _ = (restrictedZerosBernsteinConst * W_x * M) ^ 2 := by ring
    rw [← sq_abs] at hsq2
    exact le_of_sq_le_sq hsq2
      (mul_nonneg (mul_nonneg restrictedZerosBernsteinConst_pos.le hWx_pos.le) hM_nn)
  · -- Case 2: `κ < ν`, trigonometric lift `F(ζ) = P((1 + cos ζ) / 2)`
    push Not at hν_le
    obtain ⟨A, B, hP_eq, hA_deg, hB_deg, hB_bern⟩ :=
      exists_factor_nonnegBernstein hP0 (mem_polyDegLe_iff.mp hP_deg) (by convert hP_roots)
    set d : ℕ := B.natDegree
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_deg
    set C_P : ℝ := 2696 * Real.exp 86
    have hCP_ge : 2 ≤ C_P := by
      dsimp [C_P]
      have : (1 : ℝ) ≤ Real.exp 86 := Real.one_le_exp (by norm_num)
      linarith
    let F : ℂ → ℂ := fun ζ ↦ (P.map (algebraMap ℝ ℂ)).eval (cosHalfMap ζ)
    have hF_diff : Differentiable ℂ F := by
      simp only [F, cosHalfMap_def]
      fun_prop
    have hF_conj : ∀ ζ : ℂ, F (star ζ) = star (F ζ) := by
      intro ζ
      have hcos_star : cosHalfMap (star ζ) = star (cosHalfMap ζ) := by
        rw [cosHalfMap_def, cosHalfMap_def]
        change (1 + Complex.cos ((starRingEnd ℂ) ζ)) / 2 = (starRingEnd ℂ) ((1 + Complex.cos ζ) / 2)
        rw [Complex.cos_conj]
        simp only [map_div₀, map_add, map_one, map_ofNat]
      change (P.map (algebraMap ℝ ℂ)).eval (cosHalfMap (star ζ)) =
        star ((P.map (algebraMap ℝ ℂ)).eval (cosHalfMap ζ))
      rw [hcos_star]
      have heval_conj : ∀ Q : ℝ[X],
          (Q.map (algebraMap ℝ ℂ)).eval (star (cosHalfMap ζ)) =
            star ((Q.map (algebraMap ℝ ℂ)).eval (cosHalfMap ζ)) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp only [Polynomial.map_add, eval_add, star_add, hp, hq]
        | monomial m a => simp
      exact heval_conj P
    have hF_real : ∀ t : ℝ, ‖F (t : ℂ)‖ ≤ M := by
      intro t
      dsimp [F]
      rw [cosHalfMap_ofReal, eval_map_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]
      refine le_supNormOn_of_continuousOn isCompact_Icc P.continuous.continuousOn ⟨?_, ?_⟩
      · linarith [Real.neg_one_le_cos t]
      · linarith [Real.cos_le_one t]
    set Δ : ℝ := (1 / 16 : ℝ) * Real.sqrt ((κ : ℝ) / (n : ℝ))
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    have hΔ_sq : Δ ^ 2 = (1 / 256 : ℝ) * ((κ : ℝ) / (n : ℝ)) := by
      dsimp [Δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hΔ_le_16 : Δ ≤ 1 / 16 := by
      have hkn_le1 : (κ : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_real_pos).mpr (by exact_mod_cast (show κ ≤ n by omega))
      have hsqrt_le1 : Real.sqrt ((κ : ℝ) / (n : ℝ)) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
      dsimp [Δ]; linarith
    set θ_x : ℝ := Real.arccos (2 * x - 1)
    have hθ_x_mem : θ_x ∈ Ioo (0 : ℝ) Real.pi := by
      refine ⟨Real.arccos_pos.mpr (by linarith [hx.2]), Real.arccos_lt_pi.mpr (by linarith [hx.1])⟩
    have hcos_θx : Real.cos θ_x = 2 * x - 1 :=
      Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
    have hsin_θx : Real.sin θ_x = 2 * Real.sqrt (x * (1 - x)) := by
      have hsin_pos : 0 < Real.sin θ_x := Real.sin_pos_of_mem_Ioo hθ_x_mem
      have hsq : Real.sin θ_x ^ 2 = (2 * Real.sqrt (x * (1 - x))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx_den_pos.le]
        have h1 := Real.sin_sq_add_cos_sq θ_x; rw [hcos_θx] at h1; linarith
      exact (sq_eq_sq₀ hsin_pos.le (by positivity)).mp hsq
    have hF_sphere : ∀ ζ ∈ Metric.sphere (θ_x : ℂ) Δ, ‖F ζ‖ ≤ C_P ^ κ * M := by
      intro ζ hζ
      have hζ_im_abs : |ζ.im| ≤ Δ := by
        have him : |(ζ - (θ_x : ℂ)).im| ≤ ‖ζ - (θ_x : ℂ)‖ := Complex.abs_im_le_norm _
        rw [← dist_eq_norm, Metric.mem_sphere.mp hζ] at him; simpa using him
      by_cases him0 : ζ.im = 0
      · rw [← (Complex.ext rfl him0.symm : ((ζ.re : ℝ) : ℂ) = ζ)]
        exact (hF_real ζ.re).trans (le_mul_of_one_le_left hM_nn (one_le_pow₀ (by linarith)))
      · set H : ℝ := |ζ.im|
        have hH_pos : 0 < H := abs_pos.mpr him0
        have hH_le : H ≤ 1 / 16 := hζ_im_abs.trans hΔ_le_16
        have hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16 := by
          calc
            (d : ℝ) * H ^ 2 ≤ (n : ℝ) * Δ ^ 2 :=
              mul_le_mul hd_le_n (pow_le_pow_left₀ hH_pos.le hζ_im_abs 2)
                (sq_nonneg H) hn_real_pos.le
            _ = (1 / 256 : ℝ) * (κ : ℝ) := by rw [hΔ_sq]; field_simp [hn_real_pos.ne']
            _ ≤ (κ : ℝ) / 16 := by linarith
        -- Reduce `ζ.re` modulo `2π` into `[0, 2π)` and reflect across `π` into `[0, π]`
        let q : ℤ := ⌊ζ.re / (2 * Real.pi)⌋
        let φ : ℝ := ζ.re - (q : ℝ) * (2 * Real.pi)
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        have hφ_nn : 0 ≤ φ := by
          have hfl := Int.floor_le (ζ.re / (2 * Real.pi))
          rw [le_div_iff₀ h2pi_pos] at hfl; dsimp [φ, q]; linarith
        have hφ_lt : φ < 2 * Real.pi := by
          have hlt := Int.lt_floor_add_one (ζ.re / (2 * Real.pi))
          rw [div_lt_iff₀ h2pi_pos] at hlt; dsimp [φ, q]; linarith
        have hcos_shift : cosHalfMap ζ = cosHalfMap ((φ : ℂ) + (ζ.im : ℂ) * I) := by
          have hζ_eq : ζ = ((φ : ℂ) + (ζ.im : ℂ) * I) + (q : ℂ) * (2 * (Real.pi : ℂ)) := by
            apply Complex.ext <;> simp [φ]
          have hper_int : ∀ m : ℤ,
              cosHalfMap (((φ : ℂ) + (ζ.im : ℂ) * I) + (m : ℂ) * (2 * (Real.pi : ℂ))) =
                cosHalfMap ((φ : ℂ) + (ζ.im : ℂ) * I) := by
            intro m
            induction m using Int.induction_on with
            | zero => simp
            | succ k ih =>
              have h1 : ((φ : ℂ) + (ζ.im : ℂ) * I) + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) =
                  (((φ : ℂ) + (ζ.im : ℂ) * I) + ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ))) +
                    2 * (Real.pi : ℂ) := by push_cast; ring
              rw [h1, cosHalfMap_add_two_pi, ih]
            | pred k ih =>
              have h1 : ((φ : ℂ) + (ζ.im : ℂ) * I) + (((-k - 1 : ℤ) : ℂ)) * (2 * (Real.pi : ℂ)) =
                  (((φ : ℂ) + (ζ.im : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ))) -
                    2 * (Real.pi : ℂ) := by push_cast; ring
              have hstep := cosHalfMap_add_two_pi
                (((φ : ℂ) + (ζ.im : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) -
                  2 * (Real.pi : ℂ))
              rw [sub_add_cancel] at hstep; rw [h1, ← hstep, ih]
          conv_lhs => rw [hζ_eq]
          exact hper_int q
        obtain ⟨θ₀, hθ₀_mem, s, hs_cases, hcos_θ₀⟩ :
            ∃ θ₀ ∈ Icc (0 : ℝ) Real.pi, ∃ s : ℝ, (s = H ∨ s = -H) ∧
              cosHalfMap ((φ : ℂ) + (ζ.im : ℂ) * I) = cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) := by
          rcases le_or_gt φ Real.pi with hφ_le | hφ_gt
          · refine ⟨φ, ⟨hφ_nn, hφ_le⟩, ζ.im, ?_, rfl⟩
            rcases abs_cases ζ.im with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1.symm
            · exact Or.inr (by dsimp [H]; linarith)
          · refine ⟨2 * Real.pi - φ, ⟨by linarith, by linarith⟩, -ζ.im, ?_, ?_⟩
            · rcases abs_cases ζ.im with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inr (by dsimp [H]; linarith)
              · exact Or.inl (by dsimp [H]; linarith)
            · have hneg := cosHalfMap_neg ((φ : ℂ) + (ζ.im : ℂ) * I)
              have hper := cosHalfMap_add_two_pi (-((φ : ℂ) + (ζ.im : ℂ) * I))
              rw [← hneg, ← hper]
              congr 1; push_cast; ring
        obtain ⟨a, b, ha0, hab, hb1, hdist_ab, hB_ab⟩ :=
          exists_harnack_interval_pi hB_bern hH_pos hH_le hdH hθ₀_mem hs_cases
        set w : ℂ := cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)
        obtain ⟨u₀, hu₀_mem, hA_u₀⟩ :=
          exists_point_norm_eval_le_of_interval hκ hA_deg hab hdist_ab
        have hB_nn_u₀ : 0 ≤ B.eval u₀ := by
          obtain ⟨coeff, hcoeff, hB_eq⟩ := (hasNonnegBernstein_def d B).mp hB_bern
          rw [hB_eq, eval_finsetSum]
          refine Finset.sum_nonneg fun j hj ↦ ?_
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [bernsteinPolynomial, eval_mul, eval_C, eval_natCast, eval_pow, eval_sub,
            eval_one, eval_X]
          have hc : 0 ≤ coeff j := hcoeff j hj_le
          have hu1 : 0 ≤ u₀ := ha0.trans hu₀_mem.1
          have hu2 : 0 ≤ 1 - u₀ := sub_nonneg.mpr (hu₀_mem.2.trans hb1)
          positivity
        have hP_u₀ : |P.eval u₀| ≤ M :=
          le_supNormOn_of_continuousOn isCompact_Icc P.continuous.continuousOn
            ⟨ha0.trans hu₀_mem.1, hu₀_mem.2.trans hb1⟩
        have hFw_eq : F ζ =
            (A.map (algebraMap ℝ ℂ)).eval w * (B.map (algebraMap ℝ ℂ)).eval w := by
          dsimp [F, w]
          rw [hcos_shift, hcos_θ₀, hP_eq, Polynomial.map_mul, eval_mul]
        rw [hFw_eq, norm_mul]
        calc
          ‖(A.map (algebraMap ℝ ℂ)).eval w‖ * ‖(B.map (algebraMap ℝ ℂ)).eval w‖
              ≤ ((1348 * Real.exp 1) ^ κ * |A.eval u₀|) *
                  (2 * Real.exp (85 * (κ : ℝ)) * B.eval u₀) :=
                mul_le_mul hA_u₀ (hB_ab u₀ hu₀_mem) (norm_nonneg _) (by positivity)
          _ = (2 * ((1348 * Real.exp 1) ^ κ * Real.exp (85 * (κ : ℝ)))) *
                (|A.eval u₀| * |B.eval u₀|) := by
              rw [abs_of_nonneg hB_nn_u₀]; ring
          _ ≤ (C_P ^ κ) * |P.eval u₀| := by
              rw [← abs_mul, ← eval_mul, ← hP_eq]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hexp85 : Real.exp (85 * (κ : ℝ)) = (Real.exp 85) ^ κ := by
                rw [← Real.exp_nat_mul]; ring_nf
              have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ κ := by
                exact_mod_cast (show 2 ≤ 2 ^ κ from le_self_pow₀ (by norm_num) (by omega))
              have hbase : 2 * (1348 * Real.exp 1 * Real.exp 85) = 2696 * Real.exp 86 := by
                rw [mul_assoc (1348 : ℝ), ← Real.exp_add]; norm_num; ring
              rw [hexp85]
              calc
                2 * ((1348 * Real.exp 1) ^ κ * (Real.exp 85) ^ κ)
                    ≤ (2 : ℝ) ^ κ * ((1348 * Real.exp 1) ^ κ * (Real.exp 85) ^ κ) :=
                  mul_le_mul_of_nonneg_right h2_le (by positivity)
                _ = (2 * (1348 * Real.exp 1 * Real.exp 85)) ^ κ := by
                  rw [mul_pow, mul_pow]; ring
                _ = C_P ^ κ := by dsimp [C_P]; rw [hbase]
          _ ≤ C_P ^ κ * M := mul_le_mul_of_nonneg_left hP_u₀ (by positivity)
    set r : ℝ := Δ / (100 * (κ : ℝ))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let G : ℂ → ℂ := fun z ↦ F ((θ_x : ℂ) + (Δ : ℂ) * z)
    have hG_diff : Differentiable ℂ G := hF_diff.comp (by fun_prop)
    have hG_conj : ∀ z : ℂ, G (star z) = star (G z) := by
      intro z
      change F ((θ_x : ℂ) + (Δ : ℂ) * star z) = star (F ((θ_x : ℂ) + (Δ : ℂ) * z))
      have harg : (θ_x : ℂ) + (Δ : ℂ) * star z = star ((θ_x : ℂ) + (Δ : ℂ) * z) := by
        simp [star_add, star_mul, Complex.conj_ofReal, mul_comm]
      rw [harg, hF_conj]
    have hF_ball_r : ∀ ζ ∈ Metric.closedBall (θ_x : ℂ) r, ‖F ζ‖ ≤ C_P * M := by
      intro ζ hζ
      set z : ℂ := (ζ - (θ_x : ℂ)) / (Δ : ℂ)
      have hz_norm : ‖z‖ ≤ 1 / (100 * (κ : ℝ)) := by
        have hdist : ‖ζ - (θ_x : ℂ)‖ ≤ r := by
          rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hζ
        dsimp [z]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le, div_le_iff₀ hΔ_pos]
        calc
          ‖ζ - (θ_x : ℂ)‖ ≤ r := hdist
          _ = 1 / (100 * (κ : ℝ)) * Δ := by dsimp [r]; ring
      have hGz : G z = F ζ := by
        dsimp [G, z]
        have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
        rw [mul_div_cancel₀ _ hΔ_ne, add_sub_cancel]
      rw [← hGz]
      exact half_disk_subharmonic_bound hG_diff hG_conj hκ hM_pos hCP_ge
        (fun t _ ↦ by
          have hreal : G (t : ℂ) = F ((θ_x + Δ * t : ℝ) : ℂ) := by dsimp [G]; push_cast; rfl
          rw [hreal]; exact hF_real (θ_x + Δ * t))
        (fun u hu ↦ by
          refine hF_sphere ((θ_x : ℂ) + (Δ : ℂ) * u) ?_
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
          have hu1 : ‖u‖ = 1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp hu
          rw [hu1, mul_one])
        hz_norm
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
      hF_diff.diffContOnCl (fun ζ hζ ↦ hF_ball_r ζ (Metric.sphere_subset_closedBall hζ))
    have hF_deriv : deriv F (θ_x : ℂ) =
        (((P.derivative.eval x) * (-Real.sin θ_x / 2) : ℝ) : ℂ) := by
      have hcos_eq : cosHalfMap (θ_x : ℂ) = (x : ℂ) := by
        rw [cosHalfMap_ofReal, hcos_θx]; congr 1; ring
      have hd_cos : HasDerivAt cosHalfMap (-Complex.sin (θ_x : ℂ) / 2) (θ_x : ℂ) := by
        have hfn : cosHalfMap = fun ζ : ℂ ↦ (1 + Complex.cos ζ) / 2 := funext cosHalfMap_def
        rw [hfn]
        simpa using ((hasDerivAt_const (θ_x : ℂ) (1 : ℂ)).add
          (Complex.hasDerivAt_cos (θ_x : ℂ))).div_const 2
      have hd_P : HasDerivAt (fun w : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval w)
          ((P.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)) (x : ℂ) :=
        (P.map (algebraMap ℝ ℂ)).hasDerivAt (x : ℂ)
      rw [← hcos_eq] at hd_P
      have hd_F : HasDerivAt F
          ((P.map (algebraMap ℝ ℂ)).derivative.eval (cosHalfMap (θ_x : ℂ)) *
            (-Complex.sin (θ_x : ℂ) / 2)) (θ_x : ℂ) :=
        hd_P.comp (θ_x : ℂ) hd_cos
      rw [hd_F.deriv, hcos_eq, Polynomial.derivative_map, eval_map_ofReal_eq, ← Complex.ofReal_sin]
      push_cast; ring
    have hderiv_norm : ‖deriv F (θ_x : ℂ)‖ = |P.derivative.eval x| * Real.sqrt (x * (1 - x)) := by
      rw [hF_deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
        abs_of_pos (Real.sin_pos_of_mem_Ioo hθ_x_mem), show |(2 : ℝ)| = 2 by norm_num, hsin_θx]
      ring
    rw [hderiv_norm] at hcauchy
    have hr_inv : C_P * M / r = 1600 * C_P * W_x * Real.sqrt (x * (1 - x)) * M := by
      dsimp [r, Δ]
      rw [hWx_eq_sqrt]
      have hsqrt_split : Real.sqrt (((n : ℝ) * (κ : ℝ)) / (x * (1 - x))) *
          Real.sqrt (x * (1 - x)) = Real.sqrt ((n : ℝ) * (κ : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hx_den_pos.ne']
      have hsqrt_inv : Real.sqrt ((κ : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * (κ : ℝ)) = (κ : ℝ) := by
        rw [← Real.sqrt_mul (by positivity),
          show ((κ : ℝ) / (n : ℝ)) * ((n : ℝ) * (κ : ℝ)) = (κ : ℝ) ^ 2 by
            field_simp [hn_real_pos.ne'],
          Real.sqrt_sq hκ_pos.le]
      rw [mul_assoc (1600 * C_P), hsqrt_split]
      have hΔ_ne : Real.sqrt ((κ : ℝ) / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hΔ_ne, hκ_pos.ne']
      rw [mul_comm (κ : ℝ) (n : ℝ)]
      nlinarith [hsqrt_inv]
    rw [hr_inv] at hcauchy
    have hstep : 1600 * C_P * W_x * Real.sqrt (x * (1 - x)) * M ≤
        restrictedZerosBernsteinConst * W_x * M * Real.sqrt (x * (1 - x)) := by
      rw [restrictedZerosBernsteinConst_def]; dsimp [C_P]
      have hpos_prod : 0 < W_x * Real.sqrt (x * (1 - x)) * M := by positivity
      have hexp_pos : 0 < Real.exp 86 := Real.exp_pos 86
      nlinarith
    exact le_of_mul_le_mul_right (hcauchy.trans hstep) (Real.sqrt_pos.mpr hx_den_pos)

/-- **Lemma 3.6 of Erdélyi (`arXiv:1809.07733v1`, lines 148–152)**: for integers $\nu \ge 0$ and
$\kappa \ge 1$, every polynomial $P \in \mathcal{P}_{\nu+\kappa}$ having at most $\kappa$ zeros in
the open disk with diameter $(0, 1)$ satisfies
$$|P'(x)| \le c_3 \left(\frac{(\nu + \kappa)\kappa}{x(1 - x)}\right)^{1/2} \|P\|_{[0, 1]},
\qquad x \in (0, 1).$$ -/
theorem lemma_3_6 {ν κ : ℕ} (hκ : 1 ≤ κ) {P : ℝ[X]}
    (hP_deg : P ∈ polyDegLe (ν + κ)) [DecidablePred (· ∈ openUnitDiameterDisk)]
    (hP_roots : ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |P.derivative.eval x| ≤
      restrictedZerosBernsteinConst *
        (((((ν + κ : ℕ) : ℝ) * (κ : ℝ)) / (x * (1 - x))) ^ ((1 : ℝ) / 2)) *
        supNormOn (Set.Icc 0 1) (fun u ↦ P.eval u) :=
  restricted_zeros_bernstein_bound hκ hP_deg hP_roots hx

end Papers.arxiv_1809_07733
