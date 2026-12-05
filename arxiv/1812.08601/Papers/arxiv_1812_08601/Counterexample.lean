module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_08601.MainTheorem

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sufficiency Counterexample to Unrepaired Five-Condition Criterion

This module constructs an explicit counterexample showing that the five conditions (a)–(e)
stated in Theorem 5 of `arXiv:1812.08601` are not sufficient on their own when
$\deg Q_2 \ge 2 \deg Q_1 + 2$: for $Q_1(x) = 4 x$ and $Q_2(x) = -4 x^6 + 9 x^4 - 2 x^2 + 1$,
the polynomials are coprime, $f = Q_1^2 / Q_2$ is non-constant, all five conditions (a)–(e) hold
(including both the Jordan-curve form and the stronger connected-component form of (b), and the
absence of both real and non-real critical values in $(0, 4)$, including at $\infty$), yet
$P_2(x) = 4 x^6 - 9 x^4 + 18 x^2 - 1$ has non-real zeros.

## Main declarations

* `Papers.arxiv_1812_08601.theorem5_sufficiency_counterexample`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set Topology

public section

section Counterexample

private theorem cx_mem_tildeGammaQ_of_curve {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    {z : ℂ} (hz0 : z ≠ 0)
    (hcur : (9 - 8 * (z ^ 2).re) * ((z ^ 2).re ^ 2 + (z ^ 2).im ^ 2) = 1) :
    (z : CP1) ∈ tildeGammaQ Q₁ Q₂ := by
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  rw [mem_tildeGammaQ_iff, ratMapReal_def]
  by_cases hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z = 0
  · rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ₂z]
    exact infty_mem_RP1
  · rw [ratMap_coe_of_eval_ne_zero _ _ hQ₂z, coe_mem_RP1_iff]
    set w : ℂ := z ^ 2
    have hw0 : w ≠ 0 := pow_ne_zero 2 hz0
    have hnorm_pos : 0 < w.re ^ 2 + w.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hw0
    have hQ₂_eq : (Q₂.map (algebraMap ℝ ℂ)).eval z = -4 * w ^ 3 + 9 * w ^ 2 - 2 * w + 1 := by
      simp only [hQ₂, w, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
        Polynomial.map_X, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat, eval_one,
        eval_X]
      ring
    have hQ₁_eq : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval z = 16 * w := by
      simp only [hQ₁, w, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, eval_pow, eval_mul, eval_ofNat, eval_X]
      ring
    have hquot_im : ((Q₂.map (algebraMap ℝ ℂ)).eval z / w).im = 0 := by
      have hdecomp : (Q₂.map (algebraMap ℝ ℂ)).eval z / w = -4 * w ^ 2 + 9 * w - 2 + w⁻¹ := by
        rw [hQ₂_eq]
        field_simp [hw0]
      rw [hdecomp]
      have hns : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have him_expr : (-4 * w ^ 2 + 9 * w - 2 + w⁻¹).im =
          w.im * (9 - 8 * w.re - 1 / (w.re ^ 2 + w.im ^ 2)) := by
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
          Complex.inv_im, hns, sq, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [him_expr]
      have hsub0 : 9 - 8 * w.re - 1 / (w.re ^ 2 + w.im ^ 2) = 0 := by
        have hne : w.re ^ 2 + w.im ^ 2 ≠ 0 := hnorm_pos.ne'
        have h1 : 9 - 8 * w.re = 1 / (w.re ^ 2 + w.im ^ 2) := (eq_one_div_of_mul_eq_one_left hcur)
        linarith
      rw [hsub0, mul_zero]
    have hinv_eq : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval z / (Q₂.map (algebraMap ℝ ℂ)).eval z =
        (16 : ℝ) * ((Q₂.map (algebraMap ℝ ℂ)).eval z / w)⁻¹ := by
      rw [hQ₁_eq, inv_div]
      push_cast
      field_simp [hw0, hQ₂z]
    rw [hinv_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im, hquot_im,
      neg_zero, zero_div, mul_zero, zero_mul, add_zero]

private theorem eval_poly_cx_im_zero_eq {Q₁ Q₂ : ℝ[X]} {z : ℂ} (hz0 : z ≠ 0)
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    (hmem : (z : CP1) ∈ tildeGammaQ Q₁ Q₂) :
    let w : ℂ := z ^ 2
    w.im = 0 ∨ (9 - 8 * w.re) * (w.re ^ 2 + w.im ^ 2) = 1 := by
  intro w
  have hw0 : w ≠ 0 := pow_ne_zero 2 hz0
  have hnorm_pos : 0 < w.re ^ 2 + w.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hw0
  have hQ₂_eq : (Q₂.map (algebraMap ℝ ℂ)).eval z = -4 * w ^ 3 + 9 * w ^ 2 - 2 * w + 1 := by
    simp only [hQ₂, w, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
      Polynomial.map_X, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat, eval_one,
      eval_X]
    ring
  have hquot_im : ((Q₂.map (algebraMap ℝ ℂ)).eval z / w).im = 0 := by
    by_cases hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z = 0
    · simp [hQ₂z]
    · have hRP := (mem_tildeGammaQ_iff Q₁ Q₂ (z : CP1)).mp hmem
      rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂z, coe_mem_RP1_iff,
        Polynomial.map_pow, Polynomial.eval_pow] at hRP
      have hQ₁z : (Q₁.map (algebraMap ℝ ℂ)).eval z ^ 2 = 16 * w := by
        simp only [hQ₁, w, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, eval_mul,
          eval_ofNat, eval_X]
        ring
      rw [hQ₁z] at hRP
      have hinv_im : ((Q₂.map (algebraMap ℝ ℂ)).eval z / (16 * w)).im = 0 := by
        have h1 : (Q₂.map (algebraMap ℝ ℂ)).eval z / (16 * w) =
            (16 * w / (Q₂.map (algebraMap ℝ ℂ)).eval z)⁻¹ := by
          rw [inv_div]
        rw [h1, Complex.inv_im, hRP, neg_zero, zero_div]
      have hmul : (Q₂.map (algebraMap ℝ ℂ)).eval z / w =
          (16 : ℝ) * ((Q₂.map (algebraMap ℝ ℂ)).eval z / (16 * w)) := by
        push_cast
        field_simp [hw0]
      rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hinv_im, mul_zero,
        zero_mul, add_zero]
  have hdecomp : (Q₂.map (algebraMap ℝ ℂ)).eval z / w = -4 * w ^ 2 + 9 * w - 2 + w⁻¹ := by
    rw [hQ₂_eq]
    field_simp [hw0]
  rw [hdecomp] at hquot_im
  have him_expr : (-4 * w ^ 2 + 9 * w - 2 + w⁻¹).im =
      w.im * (9 - 8 * w.re - 1 / (w.re ^ 2 + w.im ^ 2)) := by
    have hns : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.inv_im, hns, sq, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [him_expr] at hquot_im
  rcases mul_eq_zero.mp hquot_im with hy0 | hfac
  · exact Or.inl hy0
  · right
    have h1 : 9 - 8 * w.re = 1 / (w.re ^ 2 + w.im ^ 2) := sub_eq_zero.mp hfac
    have hne : w.re ^ 2 + w.im ^ 2 ≠ 0 := hnorm_pos.ne'
    calc (9 - 8 * w.re) * (w.re ^ 2 + w.im ^ 2)
        = (1 / (w.re ^ 2 + w.im ^ 2)) * (w.re ^ 2 + w.im ^ 2) := by rw [h1]
      _ = 1 := one_div_mul_cancel hne

/-- Explicit algebraic proof that `4 u^3 - 9 u^2 + 18 u - 1` is injective on `ℝ` and therefore
cannot have all complex roots real; hence `P₂(x) = 4 x^6 - 9 x^4 + 18 x^2 - 1` has a non-real
complex zero. -/
private theorem exists_nonreal_root_P2_counterexample :
    let Q₁ : ℝ[X] := 4 * X
    let Q₂ : ℝ[X] := -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1
    ∃ z : ℂ, ((threeTermPoly Q₁ Q₂ 2).map (algebraMap ℝ ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  intro Q₁ Q₂
  let g : ℂ[X] := 4 * X ^ 3 - 9 * X ^ 2 + 18 * X - 1
  have hP2_eq : (threeTermPoly Q₁ Q₂ 2).map (algebraMap ℝ ℂ) = g.comp (X ^ 2) := by
    have hrec := threeTermPoly_add_two Q₁ Q₂ 0
    have h2 : threeTermPoly Q₁ Q₂ 2 = Q₁ ^ 2 - Q₂ := by
      simp only [zero_add, threeTermPoly_one, threeTermPoly_zero, mul_one] at hrec
      linear_combination hrec
    rw [h2]
    simp only [Q₁, Q₂, g, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
      Polynomial.map_X, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  by_contra hno
  push Not at hno
  -- Every complex root `u` of `g` has a square root `z` solving `P₂(z) = 0`, hence `z` is real
  -- and `u = z^2` is real.
  have hg_roots_real : ∀ u ∈ g.roots, u.im = 0 := by
    intro u hu
    have hgu : g.eval u = 0 := (Polynomial.mem_roots (by
      intro h0
      have he := congrArg (Polynomial.eval (0 : ℂ)) h0
      simp [g] at he)).mp hu
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
    have hP2z : ((threeTermPoly Q₁ Q₂ 2).map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot.def, hP2_eq, Polynomial.eval_comp, eval_pow, eval_X, hz, hgu]
    have hzim : z.im = 0 := hno z hP2z
    rw [← hz, sq, Complex.mul_im, hzim, mul_zero, zero_mul, add_zero]
  have hg_deg : g.natDegree = 3 := by
    have hc3 : g.coeff 3 = 4 := by
      simp [g, Polynomial.coeff_X, Polynomial.coeff_one]
    have hle : g.natDegree ≤ 3 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      have h1 : n ≠ 3 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : (1 : ℕ) ≠ n := by omega
      have h4 : n ≠ 0 := by omega
      simp [g, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, h1, h2, h3, h4]
    have hge : 3 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc3]; norm_num)
    omega
  have hg_lc : g.leadingCoeff = 4 := by
    rw [Polynomial.leadingCoeff, hg_deg]
    simp [g, Polynomial.coeff_X, Polynomial.coeff_one]
  have hg_card : g.roots.card = 3 := by
    rw [← hg_deg]
    exact (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  -- Real evaluation of `g` is strictly increasing hence injective.
  have hg_inj : ∀ a b : ℝ,
      4 * a ^ 3 - 9 * a ^ 2 + 18 * a - 1 = 0 →
      4 * b ^ 3 - 9 * b ^ 2 + 18 * b - 1 = 0 → a = b := by
    intro a b ha hb
    have hdiff : (a - b) *
        (2 * (a + b - 3 / 2) ^ 2 + 2 * (a - 3 / 4) ^ 2 + 2 * (b - 3 / 4) ^ 2 + 45 / 4) = 0 := by
      linarith [show (a - b) * (2 * (a + b - 3 / 2) ^ 2 + 2 * (a - 3 / 4) ^ 2 +
          2 * (b - 3 / 4) ^ 2 + 45 / 4) =
          (4 * a ^ 3 - 9 * a ^ 2 + 18 * a - 1) - (4 * b ^ 3 - 9 * b ^ 2 + 18 * b - 1) by ring]
    have hpos : 0 < 2 * (a + b - 3 / 2) ^ 2 + 2 * (a - 3 / 4) ^ 2 +
        2 * (b - 3 / 4) ^ 2 + 45 / 4 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  have hg_ne : g ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [g] at he
  obtain ⟨r₁, r₂, r₃, hroots⟩ : ∃ r₁ r₂ r₃ : ℂ, g.roots = {r₁, r₂, r₃} := by
    obtain ⟨r₁, hs⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < g.roots.card)
    have hcard_s : (g.roots.erase r₁).card = 2 := by
      rw [Multiset.card_erase_of_mem hs, hg_card]
      norm_num
    obtain ⟨r₂, r₃, hrs⟩ := Multiset.card_eq_two.mp hcard_s
    refine ⟨r₁, r₂, r₃, ?_⟩
    rw [← Multiset.cons_erase hs, hrs]
    rfl
  have hmem1 : r₁ ∈ g.roots := hroots ▸ by simp
  have hmem2 : r₂ ∈ g.roots := hroots ▸ by simp
  have hmem3 : r₃ ∈ g.roots := hroots ▸ by simp
  have heq_real : ∀ u ∈ g.roots, 4 * u.re ^ 3 - 9 * u.re ^ 2 + 18 * u.re - 1 = 0 := by
    intro u hu
    have huim := hg_roots_real u hu
    have hueq : u = (u.re : ℂ) := Complex.ext rfl (by simp [huim])
    have hev : g.eval (u.re : ℂ) = 0 := hueq ▸ (Polynomial.mem_roots hg_ne).mp hu
    have hre := congrArg Complex.re hev
    simp only [g, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_add, ← Complex.ofReal_one, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hr2_eq : r₂ = r₁ := Complex.ext
    (hg_inj r₂.re r₁.re (heq_real r₂ hmem2) (heq_real r₁ hmem1))
    ((hg_roots_real r₂ hmem2).trans (hg_roots_real r₁ hmem1).symm)
  have hr3_eq : r₃ = r₁ := Complex.ext
    (hg_inj r₃.re r₁.re (heq_real r₃ hmem3) (heq_real r₁ hmem1))
    ((hg_roots_real r₃ hmem3).trans (hg_roots_real r₁ hmem1).symm)
  have hg_fact : g = C (4 : ℂ) * (X - C r₁) ^ 3 := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g)
      (hg_card.trans hg_deg.symm)
    rw [hg_lc, hroots, hr2_eq, hr3_eq] at h
    have hprod : (Multiset.map (fun a : ℂ ↦ X - C a) {r₁, r₁, r₁}).prod = (X - C r₁) ^ 3 := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
      ring
    rw [hprod] at h
    exact h.symm
  have hc2 : (-9 : ℂ) = -12 * r₁ := by
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hg_fact
    have hrhs : (C (4 : ℂ) * (X - C r₁) ^ 3).coeff 2 = -12 * r₁ := by
      have hexp : C (4 : ℂ) * (X - C r₁) ^ 3 =
          C (4 : ℂ) * X ^ 3 + C (-12 * r₁) * X ^ 2 + C (12 * r₁ ^ 2) * X + C (-4 * r₁ ^ 3) := by
        simp only [map_neg, map_mul, map_ofNat, map_pow]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    have hlhs : g.coeff 2 = -9 := by
      simp [g, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hlhs, hrhs] at h
    exact h
  have hc1 : (18 : ℂ) = 12 * r₁ ^ 2 := by
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hg_fact
    have hrhs : (C (4 : ℂ) * (X - C r₁) ^ 3).coeff 1 = 12 * r₁ ^ 2 := by
      have hexp : C (4 : ℂ) * (X - C r₁) ^ 3 =
          C (4 : ℂ) * X ^ 3 + C (-12 * r₁) * X ^ 2 + C (12 * r₁ ^ 2) * X + C (-4 * r₁ ^ 3) := by
        simp only [map_neg, map_mul, map_ofNat, map_pow]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    have hlhs : g.coeff 1 = 18 := by
      simp [g, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hlhs, hrhs] at h
    exact h
  have hr1_val : r₁ = 3 / 4 := by linear_combination hc2 / 12
  rw [hr1_val] at hc1
  norm_num at hc1

private lemma cx_basic_props {Q₁ Q₂ : ℝ[X]}
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1) :
    Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ IsCoprime Q₁ Q₂ ∧
    ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 2 ∧
    (Q₂.map (algebraMap ℝ ℂ)).natDegree = 6 ∧
    (∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) := by
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (1 : ℝ)) h0
    simp only [hQ₁, eval_mul, eval_ofNat, eval_X, eval_zero] at he
    norm_num at he
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp only [hQ₂, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat, eval_one,
      eval_X, eval_zero] at he
    norm_num at he
  have hcop : IsCoprime Q₁ Q₂ := by
    refine ⟨C (1 / 4 : ℝ) * (4 * X ^ 5 - 9 * X ^ 3 + 2 * X), 1, ?_⟩
    have h4 : C (1 / 4 : ℝ) * (4 : ℝ[X]) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]
      norm_num
    rw [hQ₁, hQ₂]
    linear_combination (4 * X ^ 6 - 9 * X ^ 4 + 2 * X ^ 2) * h4
  have hQ₁ℂ_deg : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 2 := by
    have h1 : (Q₁ ^ 2).map (algebraMap ℝ ℂ) = C (16 : ℂ) * X ^ 2 := by
      simp only [hQ₁, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, map_ofNat]
      ring
    rw [h1, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  have hQ₂ℂ_deg : (Q₂.map (algebraMap ℝ ℂ)).natDegree = 6 := by
    have hcoeff6 : (Q₂.map (algebraMap ℝ ℂ)).coeff 6 = -4 := by
      simp [hQ₂, Polynomial.coeff_one]
    have hle : (Q₂.map (algebraMap ℝ ℂ)).natDegree ≤ 6 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      have h1 : n ≠ 6 := by omega
      have h2 : n ≠ 4 := by omega
      have h3 : n ≠ 2 := by omega
      have h4 : n ≠ 0 := by omega
      simp [hQ₂, Polynomial.coeff_X_pow, Polynomial.coeff_one, h1, h2, h3, h4]
    have hge : 6 ≤ (Q₂.map (algebraMap ℝ ℂ)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff6]; norm_num)
    omega
  have hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, zero_mul] at hc
      have he := congrArg (Polynomial.eval (1 : ℂ)) hc
      simp only [hQ₁, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, eval_pow, eval_mul, eval_ofNat, eval_X, eval_zero] at he
      norm_num at he
    · have hdeg := congrArg Polynomial.natDegree hc
      rw [hQ₁ℂ_deg, Polynomial.natDegree_C_mul hc0, hQ₂ℂ_deg] at hdeg
      omega
  exact ⟨hQ₁_ne, hQ₂_ne, hcop, hQ₁ℂ_deg, hQ₂ℂ_deg, hnc⟩

private lemma cx_part_a {Q₁ : ℝ[X]} (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₁_ne : Q₁ ≠ 0) :
    Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1 := by
  refine ⟨hQ₁_ne, fun z hz ↦ ?_⟩
  have hmap : Q₁.map (algebraMap ℝ ℂ) = C (4 : ℂ) * (X - C (0 : ℂ)) ^ 1 := by
    simp only [hQ₁, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, map_zero,
      sub_zero, pow_one, Polynomial.C_ofNat]
  have hz0 : z = 0 := by
    rw [Polynomial.IsRoot.def, hmap] at hz
    simp only [eval_mul, eval_C, eval_sub, eval_X, sub_zero, pow_one] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  subst hz0
  refine ⟨Complex.zero_im, ?_⟩
  rw [hmap, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
    (by simp)), Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C_pow]

private lemma cx_part_b2_imag_axis {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    {z : ℂ} (hzim : z.im ≠ 0) (hy0 : (z ^ 2).im = 0) :
    (closure (connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (z : CP1)) ∩ RP1).Nonempty := by
  set C := connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (z : CP1)
  have hzre : z.re = 0 := by
    have h1 : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at hy0; linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hzim)).resolve_left two_ne_zero
  let γ : ℝ → CP1 := fun t ↦ (((t : ℂ) * z : ℂ) : CP1)
  have hγ_sub : γ '' Set.Ioc 0 1 ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
    rintro q ⟨t, ⟨ht0, _⟩, rfl⟩
    have htz_ne_RP : γ t ∉ RP1 := by
      rw [coe_mem_RP1_iff]
      simpa using mul_ne_zero ht0.ne' hzim
    refine ⟨?_, htz_ne_RP⟩
    rw [mem_tildeGammaQ_iff, ratMapReal_def]
    by_cases hQ0 : (Q₂.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * z) = 0
    · have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
        (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
      rw [ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ0]
      exact infty_mem_RP1
    · rw [ratMap_coe_of_eval_ne_zero _ _ hQ0, coe_mem_RP1_iff]
      have hsq : ((t : ℂ) * z) ^ 2 = ((-(t ^ 2 * z.im ^ 2) : ℝ) : ℂ) := by
        have hz_eq : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hzre]) (by simp)
        conv_lhs => rw [hz_eq]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      set s : ℝ := -(t ^ 2 * z.im ^ 2)
      have hPval : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval ((t : ℂ) * z) = ((16 * s : ℝ) : ℂ) := by
        simp only [hQ₁, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
          Polynomial.map_X, eval_pow, eval_mul, eval_ofNat, eval_X]
        have h1 : (4 * ((t : ℂ) * z)) ^ 2 = 16 * ((t : ℂ) * z) ^ 2 := by ring
        rw [h1, hsq]; push_cast; rfl
      have hQval : (Q₂.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * z) =
          ((-4 * s ^ 3 + 9 * s ^ 2 - 2 * s + 1 : ℝ) : ℂ) := by
        simp only [hQ₂, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
          Polynomial.map_X, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat,
          eval_one, eval_X]
        have h6 : ((t : ℂ) * z) ^ 6 = (((t : ℂ) * z) ^ 2) ^ 3 := by ring
        have h4 : ((t : ℂ) * z) ^ 4 = (((t : ℂ) * z) ^ 2) ^ 2 := by ring
        rw [h6, h4, hsq]; push_cast; rfl
      rw [hPval, hQval, ← Complex.ofReal_div, Complex.ofReal_im]
  have hγ_conn : IsPreconnected (γ '' Set.Ioc 0 1) :=
    isPreconnected_Ioc.image γ
      (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hγ_sub_C : γ '' Set.Ioc 0 1 ⊆ C :=
    hγ_conn.subset_connectedComponentIn ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [γ]⟩ hγ_sub
  refine ⟨((0 : ℂ) : CP1), closure_mono hγ_sub_C ?_, by simp⟩
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) : CP1)) := by
    have hc : Continuous γ :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
    have h0 : γ 0 = ((0 : ℂ) : CP1) := by simp [γ]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
  exact ⟨t, ⟨ht0, le_of_lt ht1⟩, rfl⟩

private noncomputable def cxZeta (σ₁ σ₂ t : ℝ) : ℂ :=
  let R : ℝ := 1 / (9 - 8 * t)
  ((σ₁ * Real.sqrt ((Real.sqrt R + t) / 2) : ℝ) : ℂ) +
    ((σ₂ * Real.sqrt ((Real.sqrt R - t) / 2) : ℝ) : ℂ) * Complex.I

private lemma continuousOn_cxZeta (σ₁ σ₂ : ℝ) :
    ContinuousOn (cxZeta σ₁ σ₂) (Set.Iio (9 / 8 : ℝ)) := by
  have hR_cont : ContinuousOn (fun t : ℝ ↦ 1 / (9 - 8 * t)) (Set.Iio (9 / 8 : ℝ)) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ by have : t < 9 / 8 := ht; linarith
  have hc1 : ContinuousOn (fun t ↦ σ₁ * Real.sqrt ((Real.sqrt (1 / (9 - 8 * t)) + t) / 2))
      (Set.Iio (9 / 8 : ℝ)) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (((Real.continuous_sqrt.comp_continuousOn hR_cont).add continuousOn_id).div_const 2))
  have hc2 : ContinuousOn (fun t ↦ σ₂ * Real.sqrt ((Real.sqrt (1 / (9 - 8 * t)) - t) / 2))
      (Set.Iio (9 / 8 : ℝ)) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (((Real.continuous_sqrt.comp_continuousOn hR_cont).sub continuousOn_id).div_const 2))
  exact (Complex.continuous_ofReal.comp_continuousOn hc1).add
    ((Complex.continuous_ofReal.comp_continuousOn hc2).mul continuousOn_const)

private lemma cxZeta_eval_eq {z : ℂ} (hzre_ne : z.re ≠ 0) (hzim : z.im ≠ 0)
    (hcurve : (9 - 8 * (z ^ 2).re) * ((z ^ 2).re ^ 2 + (z ^ 2).im ^ 2) = 1) :
    cxZeta (if 0 < z.re then 1 else -1) (if 0 < z.im then 1 else -1) (z ^ 2).re = z := by
  set x₀ : ℝ := (z ^ 2).re
  set y₀ : ℝ := (z ^ 2).im
  have hRx0 : 1 / (9 - 8 * x₀) = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    have h1 : x₀ ^ 2 + y₀ ^ 2 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
      simp only [x₀, y₀, sq, Complex.mul_re, Complex.mul_im]
      ring
    have h2 : 1 / (9 - 8 * x₀) = x₀ ^ 2 + y₀ ^ 2 := (eq_one_div_of_mul_eq_one_right hcurve).symm
    rw [h2, h1]
  have hsqrtR : Real.sqrt (1 / (9 - 8 * x₀)) = z.re ^ 2 + z.im ^ 2 := by
    rw [hRx0, Real.sqrt_sq (by positivity)]
  have hre_part : (Real.sqrt (1 / (9 - 8 * x₀)) + x₀) / 2 = z.re ^ 2 := by
    rw [hsqrtR]; simp only [x₀, sq, Complex.mul_re]; ring
  have him_part : (Real.sqrt (1 / (9 - 8 * x₀)) - x₀) / 2 = z.im ^ 2 := by
    rw [hsqrtR]; simp only [x₀, sq, Complex.mul_re]; ring
  apply Complex.ext
  · simp only [cxZeta, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, hre_part,
      Real.sqrt_sq_eq_abs]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hzre_ne), neg_neg]
  · simp only [cxZeta, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero, him_part,
      Real.sqrt_sq_eq_abs]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hzim), neg_neg]

private lemma cx_zeta_mem_tildeGammaQ_diff_RP1 {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    {σ₁ σ₂ t : ℝ} (hσ₁_sq : σ₁ ^ 2 = 1) (hσ₂_sq : σ₂ ^ 2 = 1)
    (ht9 : t < 9 / 8) (htR : t ^ 2 < 1 / (9 - 8 * t)) :
    (cxZeta σ₁ σ₂ t : CP1) ∈ tildeGammaQ Q₁ Q₂ \ RP1 := by
  set R : ℝ := 1 / (9 - 8 * t)
  set ζ : ℂ := cxZeta σ₁ σ₂ t
  have hRpos : 0 < R := div_pos one_pos (by linarith)
  have htsqrt : |t| < Real.sqrt R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) htR
  have hplus_pos : 0 < (Real.sqrt R + t) / 2 := by linarith [(abs_lt.mp htsqrt).1]
  have hminus_pos : 0 < (Real.sqrt R - t) / 2 := by linarith [(abs_lt.mp htsqrt).2]
  have hzim_t : ζ.im ≠ 0 := by
    simp only [ζ, cxZeta, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero]
    have hσ₂_ne : σ₂ ≠ 0 := by intro h0; rw [h0] at hσ₂_sq; norm_num at hσ₂_sq
    exact mul_ne_zero hσ₂_ne (Real.sqrt_pos.mpr hminus_pos).ne'
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ hzim_t (by rw [h0, Complex.zero_im])
  have hw_re : (ζ ^ 2).re = t := by
    simp only [sq, Complex.mul_re, ζ, cxZeta, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : σ₁ * Real.sqrt ((Real.sqrt R + t) / 2) *
        (σ₁ * Real.sqrt ((Real.sqrt R + t) / 2)) = (Real.sqrt R + t) / 2 := by
      calc _ = σ₁ ^ 2 * (Real.sqrt ((Real.sqrt R + t) / 2)) ^ 2 := by ring
        _ = (Real.sqrt R + t) / 2 := by rw [hσ₁_sq, one_mul, Real.sq_sqrt hplus_pos.le]
    have h2 : σ₂ * Real.sqrt ((Real.sqrt R - t) / 2) *
        (σ₂ * Real.sqrt ((Real.sqrt R - t) / 2)) = (Real.sqrt R - t) / 2 := by
      calc _ = σ₂ ^ 2 * (Real.sqrt ((Real.sqrt R - t) / 2)) ^ 2 := by ring
        _ = (Real.sqrt R - t) / 2 := by rw [hσ₂_sq, one_mul, Real.sq_sqrt hminus_pos.le]
    rw [h1, h2]; ring
  have hw_im_sq : (ζ ^ 2).im ^ 2 = R - t ^ 2 := by
    simp only [sq, Complex.mul_im, ζ, cxZeta, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, zero_add]
    have h1 : (σ₁ * Real.sqrt ((Real.sqrt R + t) / 2) *
          (σ₂ * Real.sqrt ((Real.sqrt R - t) / 2)) +
        σ₂ * Real.sqrt ((Real.sqrt R - t) / 2) *
          (σ₁ * Real.sqrt ((Real.sqrt R + t) / 2))) ^ 2 =
        4 * σ₁ ^ 2 * σ₂ ^ 2 *
          ((Real.sqrt ((Real.sqrt R + t) / 2)) ^ 2 *
            (Real.sqrt ((Real.sqrt R - t) / 2)) ^ 2) := by ring
    rw [← sq, h1, hσ₁_sq, hσ₂_sq, Real.sq_sqrt hplus_pos.le, Real.sq_sqrt hminus_pos.le]
    have h2 : 4 * 1 * 1 * (((Real.sqrt R + t) / 2) * ((Real.sqrt R - t) / 2)) =
        (Real.sqrt R) ^ 2 - t ^ 2 := by ring
    rw [h2, Real.sq_sqrt hRpos.le]; ring
  have hcur_t : (9 - 8 * (ζ ^ 2).re) * ((ζ ^ 2).re ^ 2 + (ζ ^ 2).im ^ 2) = 1 := by
    rw [hw_re, hw_im_sq]
    simp only [R, add_sub_cancel]
    have hne : 9 - 8 * t ≠ 0 := by linarith
    field_simp [hne]
  exact ⟨cx_mem_tildeGammaQ_of_curve hcop hQ₁ hQ₂ hζ_ne0 hcur_t,
    fun hRP ↦ hzim_t ((coe_mem_RP1_iff ζ).mp hRP)⟩

private lemma cx_part_b2_curve {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    {z : ℂ} (hp : (z : CP1) ∈ tildeGammaQ Q₁ Q₂ \ RP1)
    (hzim : z.im ≠ 0) (hz0 : z ≠ 0) (hy0 : (z ^ 2).im ≠ 0) :
    (closure (connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (z : CP1)) ∩ RP1).Nonempty := by
  set C := connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) (z : CP1)
  have hcurve : (9 - 8 * (z ^ 2).re) * ((z ^ 2).re ^ 2 + (z ^ 2).im ^ 2) = 1 :=
    (eval_poly_cx_im_zero_eq hz0 hQ₁ hQ₂ hp.1).resolve_left hy0
  set x₀ : ℝ := (z ^ 2).re
  set y₀ : ℝ := (z ^ 2).im
  have h9x0 : 0 < 9 - 8 * x₀ := by
    have hpos : 0 < x₀ ^ 2 + y₀ ^ 2 := by nlinarith [sq_pos_of_ne_zero hy0]
    nlinarith
  have hx0_lt : x₀ < 9 / 8 := by linarith
  have hpoly_pos : 0 < (x₀ - 1) * (8 * x₀ ^ 2 - x₀ - 1) := by
    have hy2 : y₀ ^ 2 * (9 - 8 * x₀) = (x₀ - 1) * (8 * x₀ ^ 2 - x₀ - 1) := by nlinarith [hcurve]
    nlinarith [sq_pos_of_ne_zero hy0]
  set s33 : ℝ := Real.sqrt 33
  have hs33_sq : s33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs33_gt5 : 5 < s33 := by
    have h1 : (5 : ℝ) ^ 2 < s33 ^ 2 := by rw [hs33_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 33]
  have hs33_lt6 : s33 < 6 := by
    have h1 : s33 ^ 2 < (6 : ℝ) ^ 2 := by rw [hs33_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 33]
  set uMin : ℝ := (1 - s33) / 16
  set uMax : ℝ := (1 + s33) / 16
  have hquad_fac : ∀ t : ℝ, 8 * t ^ 2 - t - 1 = 8 * (t - uMin) * (t - uMax) := fun t ↦ by
    simp only [uMin, uMax]
    have h1 : 8 * ((t - (1 - s33) / 16) * (t - (1 + s33) / 16)) =
        8 * t ^ 2 - t + (1 - s33 ^ 2) / 32 := by ring
    rw [mul_assoc, h1, hs33_sq]
    ring
  have hcases : (uMin < x₀ ∧ x₀ < uMax) ∨ (1 < x₀ ∧ x₀ < 9 / 8) := by
    have hp' : 0 < 8 * (x₀ - 1) * (x₀ - uMin) * (x₀ - uMax) := by
      have := hquad_fac x₀
      nlinarith
    have hu_ord1 : uMin < uMax := by simp only [uMin, uMax]; linarith
    have hu_ord2 : uMax < 1 := by simp only [uMax]; linarith
    by_cases h1 : 1 < x₀
    · exact Or.inr ⟨h1, hx0_lt⟩
    · push Not at h1
      have h1' : x₀ < 1 := lt_of_le_of_ne h1 fun heq ↦ by rw [heq] at hp'; norm_num at hp'
      have hprod_neg : (x₀ - uMin) * (x₀ - uMax) < 0 := by nlinarith
      left
      constructor <;> nlinarith
  set σ₁ : ℝ := if 0 < z.re then 1 else -1
  set σ₂ : ℝ := if 0 < z.im then 1 else -1
  have hσ₁_sq : σ₁ ^ 2 = 1 := by simp only [σ₁]; split_ifs <;> norm_num
  have hσ₂_sq : σ₂ ^ 2 = 1 := by simp only [σ₂]; split_ifs <;> norm_num
  have hzre_ne : z.re ≠ 0 := fun h0 ↦ hy0 (by simp [y₀, sq, Complex.mul_im, h0])
  have hζ_x0 : cxZeta σ₁ σ₂ x₀ = z := cxZeta_eval_eq hzre_ne hzim hcurve
  have hcont_Iio : ContinuousOn (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) (Set.Iio (9 / 8 : ℝ)) :=
    OnePoint.continuous_coe.comp_continuousOn (continuousOn_cxZeta σ₁ σ₂)
  rcases hcases with ⟨hx_gt, hx_lt⟩ | ⟨hx_gt, hx_lt⟩
  · -- Subcase B1: `uMin < x₀ < uMax`, connect along `[x₀, uMax)` to `cxZeta σ₁ σ₂ uMax ∈ RP1`.
    have huMax_pos : 0 < uMax := by simp only [uMax]; linarith
    have huMax_lt9 : uMax < 9 / 8 := by simp only [uMax]; linarith
    have huMax_R : 1 / (9 - 8 * uMax) = uMax ^ 2 := by
      have hq : 8 * uMax ^ 2 - uMax - 1 = 0 := by rw [hquad_fac uMax, sub_self, mul_zero]
      have hne : 9 - 8 * uMax ≠ 0 := by linarith
      field_simp [hne]
      nlinarith [hq]
    have hsub : (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) '' Set.Ico x₀ uMax ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
      rintro q ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht9 : t < 9 / 8 := lt_trans ht2 huMax_lt9
      have htR : t ^ 2 < 1 / (9 - 8 * t) := by
        rw [lt_div_iff₀ (by linarith : 0 < 9 - 8 * t)]
        have hfac : 1 - t ^ 2 * (9 - 8 * t) = 8 * (t - 1) * (t - uMin) * (t - uMax) := by
          have h1 := hquad_fac t
          have h2 : 1 - t ^ 2 * (9 - 8 * t) = (t - 1) * (8 * t ^ 2 - t - 1) := by ring
          rw [h2, h1]; ring
        have ht1' : t < 1 := lt_trans ht2 (by simp only [uMax]; linarith)
        have ht_gt : uMin < t := lt_of_lt_of_le hx_gt ht1
        have hpos : 0 < 8 * (t - 1) * (t - uMin) * (t - uMax) := by
          have hA : (t - 1) * (t - uMax) > 0 :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          nlinarith
        linarith
      exact cx_zeta_mem_tildeGammaQ_diff_RP1 hcop hQ₁ hQ₂ hσ₁_sq hσ₂_sq ht9 htR
    have hsub_C : (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) '' Set.Ico x₀ uMax ⊆ C :=
      (isPreconnected_Ico.image _
        (hcont_Iio.mono fun t ht ↦ lt_trans ht.2 huMax_lt9)).subset_connectedComponentIn
        ⟨x₀, ⟨le_rfl, hx_lt⟩, by simp [hζ_x0]⟩ hsub
    refine ⟨(cxZeta σ₁ σ₂ uMax : CP1), closure_mono hsub_C ?_, ?_⟩
    · have htend : Tendsto (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) (𝓝[<] uMax)
          (𝓝 (cxZeta σ₁ σ₂ uMax : CP1)) :=
        ((hcont_Iio.continuousAt (Iio_mem_nhds huMax_lt9)).tendsto).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds hx_lt)] with t ht2 ht1
      exact ⟨t, ⟨le_of_lt ht1, ht2⟩, rfl⟩
    · rw [coe_mem_RP1_iff]
      simp only [cxZeta, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, huMax_R,
        Real.sqrt_sq huMax_pos.le, sub_self, zero_div, Real.sqrt_zero, mul_zero]
  · -- Subcase B2: `1 < x₀ < 9/8`, connect along `(1, x₀]` to `cxZeta σ₁ σ₂ 1 ∈ RP1`.
    have hR1 : (1 : ℝ) / (9 - 8) = 1 := by norm_num
    have hsub : (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) '' Set.Ioc 1 x₀ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
      rintro q ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht9 : t < 9 / 8 := lt_of_le_of_lt ht2 hx_lt
      have htR : t ^ 2 < 1 / (9 - 8 * t) := by
        rw [lt_div_iff₀ (by linarith : 0 < 9 - 8 * t)]
        have hfac : 1 - t ^ 2 * (9 - 8 * t) = (t - 1) * (8 * (t - 1) ^ 2 + 15 * (t - 1) + 6) := by
          ring
        have hq_pos : 0 < 8 * (t - 1) ^ 2 + 15 * (t - 1) + 6 := by
          have : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
          linarith
        have hprod : 0 < (t - 1) * (8 * (t - 1) ^ 2 + 15 * (t - 1) + 6) :=
          mul_pos (by linarith) hq_pos
        linarith
      exact cx_zeta_mem_tildeGammaQ_diff_RP1 hcop hQ₁ hQ₂ hσ₁_sq hσ₂_sq ht9 htR
    have hsub_C : (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) '' Set.Ioc 1 x₀ ⊆ C :=
      (isPreconnected_Ioc.image _
        (hcont_Iio.mono fun t ht ↦ lt_of_le_of_lt ht.2 hx_lt)).subset_connectedComponentIn
        ⟨x₀, ⟨hx_gt, le_rfl⟩, by simp [hζ_x0]⟩ hsub
    refine ⟨(cxZeta σ₁ σ₂ 1 : CP1), closure_mono hsub_C ?_, ?_⟩
    · have htend : Tendsto (fun t ↦ (cxZeta σ₁ σ₂ t : CP1)) (𝓝[>] 1)
          (𝓝 (cxZeta σ₁ σ₂ 1 : CP1)) :=
        ((hcont_Iio.continuousAt
          (Iio_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))).tendsto).mono_left
          nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hx_gt)] with t ht1 ht2
      exact ⟨t, ⟨ht1, le_of_lt ht2⟩, rfl⟩
    · rw [coe_mem_RP1_iff]
      simp only [cxZeta, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, hR1, Real.sqrt_one,
        sub_self, zero_div, Real.sqrt_zero]

private lemma cx_part_c {Q₁ Q₂ : ℝ[X]}
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1) :
    ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
  intro z hz
  have hD_fac : (discriminant Q₁ Q₂).map (algebraMap ℝ ℂ) =
      4 * (X - 1) ^ 2 * (X + 1) ^ 2 * (2 * X - 1) * (2 * X + 1) := by
    rw [discriminant_def]
    simp only [hQ₁, hQ₂, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
      Polynomial.map_X, map_ofNat]
    ring
  rw [Polynomial.IsRoot.def, hD_fac] at hz
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_ofNat, eval_X, eval_one,
    mul_eq_zero, sq_eq_zero_iff] at hz
  rcases hz with ((((h4 | h1) | h2) | h3) | h5)
  · norm_num at h4
  · have : z = 1 := sub_eq_zero.mp h1; rw [this, Complex.one_im]
  · have : z = -1 := eq_neg_of_add_eq_zero_left h2
    rw [this, Complex.neg_im, Complex.one_im, neg_zero]
  · have : z = 1 / 2 := by linear_combination h3 / 2
    rw [this]; norm_num
  · have : z = -(1 / 2) := by linear_combination h5 / 2
    rw [this]; norm_num

private lemma cx_part_d {Q₁ Q₂ : ℝ[X]}
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1)
    (hcop : IsCoprime Q₁ Q₂) (hQ₂_ne : Q₂ ≠ 0)
    (hQ₁ℂ_deg : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 2)
    (hQ₂ℂ_deg : (Q₂.map (algebraMap ℝ ℂ)).natDegree = 6)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) :
    ∀ p : CP1,
      IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
        ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4 := by
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂_ne
  intro p hcrit hval
  induction p using OnePoint.rec with
  | infty =>
    have hinf := ratMap_infty_of_natDegree_le hQ₂ℂ (by omega :
      ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree ≤ (Q₂.map (algebraMap ℝ ℂ)).natDegree)
    rw [ite_eq_right (by omega : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree ≠
      (Q₂.map (algebraMap ℝ ℂ)).natDegree)] at hinf
    rw [ratMapReal_def, hinf, coe_mem_IooCP1_iff] at hval
    norm_num at hval
  | coe z =>
    rw [isCriticalPoint_coe_iff_isRoot_wronskian _ _ hcopℂ hQ₂ℂ hnc z] at hcrit
    have hW_fac : Polynomial.wronskian ((Q₁ ^ 2).map (algebraMap ℝ ℂ))
        (Q₂.map (algebraMap ℝ ℂ)) = -32 * X * (X ^ 2 - 1) * (8 * X ^ 4 - X ^ 2 - 1) := by
      simp only [Polynomial.wronskian, hQ₁, hQ₂, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat,
        Polynomial.map_one, Polynomial.map_X, derivative_pow, derivative_add, derivative_sub,
        derivative_mul, derivative_neg, derivative_ofNat, derivative_one, derivative_X,
        Polynomial.C_eq_natCast]
      ring
    rw [Polynomial.IsRoot.def, hW_fac] at hcrit
    simp only [eval_neg, eval_mul, eval_pow, eval_sub, eval_ofNat, eval_X, eval_one,
      neg_eq_zero, mul_eq_zero] at hcrit
    by_cases hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z = 0
    · rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ hQ₂z] at hval
      exact infty_notMem_IooCP1 0 4 hval
    · rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂z, coe_mem_IooCP1_iff] at hval
      set u : ℂ := z ^ 2
      have hPval : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).eval z = 16 * u := by
        simp only [hQ₁, u, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
          Polynomial.map_X, eval_pow, eval_mul, eval_ofNat, eval_X]; ring
      have hQval : (Q₂.map (algebraMap ℝ ℂ)).eval z = -4 * u ^ 3 + 9 * u ^ 2 - 2 * u + 1 := by
        simp only [hQ₂, u, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
          Polynomial.map_X, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat,
          eval_one, eval_X]; ring
      rw [hPval, hQval] at hval
      rcases hcrit with ((h32 | hz0) | hu1) | hquad
      · norm_num at h32
      · subst hz0
        simp only [u, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Complex.zero_re] at hval
        linarith [hval.2.1]
      · have hu_eq : u = 1 := sub_eq_zero.mp hu1
        rw [hu_eq] at hval
        norm_num at hval
      · -- `8 u^2 - u - 1 = 0`: `u = (1 ± √33) / 16` is real, giving `f(z) > 4` or `f(z) < 0`.
        have hq : 8 * u ^ 2 - u - 1 = 0 := by
          have h4 : z ^ 4 = u ^ 2 := by simp only [u]; ring
          simpa only [h4] using hquad
        have hQ_lin : -4 * u ^ 3 + 9 * u ^ 2 - 2 * u + 1 = (33 - 23 * u) / 16 := by
          linear_combination (-u / 2 + 17 / 16) * hq
        rw [hQ_lin] at hval
        set s33 : ℝ := Real.sqrt 33
        have hs33_sq : s33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
        have hu_sq : (16 * u - 1) ^ 2 = (s33 : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, hs33_sq]
          push_cast
          linear_combination 32 * hq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hplus | hminus
        · have hu_real : u = (((1 + s33) / 16 : ℝ) : ℂ) := by
            push_cast
            linear_combination hplus / 16
          set t : ℝ := (1 + s33) / 16
          have hquot : 16 * u / ((33 - 23 * u) / 16) =
              (((16 * t / ((33 - 23 * t) / 16) : ℝ) : ℂ)) := by
            rw [hu_real]; push_cast; rfl
          rw [hquot, Complex.ofReal_re] at hval
          have hs33_gt : 5 < s33 := by
            have : (5 : ℝ) ^ 2 < s33 ^ 2 := by rw [hs33_sq]; norm_num
            nlinarith [Real.sqrt_nonneg 33]
          have hs33_lt : s33 < 6 := by
            have : s33 ^ 2 < (6 : ℝ) ^ 2 := by rw [hs33_sq]; norm_num
            nlinarith [Real.sqrt_nonneg 33]
          have hden_pos : 0 < (33 - 23 * t) / 16 := by simp only [t]; linarith
          have hgt4 : 4 < 16 * t / ((33 - 23 * t) / 16) := by
            rw [lt_div_iff₀ hden_pos]
            have h33 : 33 < 87 * t := by
              simp only [t]
              have h2 : 441 < 87 * s33 := by
                have h3 : (441 : ℝ) ^ 2 < (87 * s33) ^ 2 := by
                  rw [mul_pow, hs33_sq]; norm_num
                nlinarith [Real.sqrt_nonneg 33]
              linarith
            linarith
          linarith [hval.2.2]
        · have hu_real : u = (((1 - s33) / 16 : ℝ) : ℂ) := by
            push_cast
            linear_combination hminus / 16
          set t : ℝ := (1 - s33) / 16
          have hquot : 16 * u / ((33 - 23 * u) / 16) =
              (((16 * t / ((33 - 23 * t) / 16) : ℝ) : ℂ)) := by
            rw [hu_real]; push_cast; rfl
          rw [hquot, Complex.ofReal_re] at hval
          have hs33_gt : 1 < s33 := by
            have : (1 : ℝ) ^ 2 < s33 ^ 2 := by rw [hs33_sq]; norm_num
            nlinarith [Real.sqrt_nonneg 33]
          have ht_neg : t < 0 := by simp only [t]; linarith
          have hden_pos : 0 < (33 - 23 * t) / 16 := by linarith
          have hlt0 : 16 * t / ((33 - 23 * t) / 16) < 0 :=
            div_neg_of_neg_of_pos (by linarith) hden_pos
          linarith [hval.2.1]

private lemma cx_part_e {Q₁ Q₂ : ℝ[X]}
    (hQ₁ : Q₁ = (4 : ℝ[X]) * X) (hQ₂ : Q₂ = -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1) :
    ∀ x : ℝ, Q₁.IsRoot x → 0 < Q₂.eval x := by
  intro x hx
  have hx0 : x = 0 := by
    simp only [Polynomial.IsRoot.def, hQ₁, eval_mul, eval_ofNat, eval_X] at hx
    linarith
  subst hx0
  simp only [hQ₂, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_ofNat, eval_one, eval_X]
  norm_num

/-- Counterexample showing that the five conditions (a)–(e) without the degree/leading-coefficient
condition at `∞` do not imply reality of all zeros of `{P_i}`: for `Q₁ = 4 X` and
`Q₂ = -4 X^6 + 9 X^4 - 2 X^2 + 1`, all five conditions (a)–(e) hold (including both the
Jordan-curve and connected-component forms of (b), and no critical values in `(0, 4)` at any
point of `CP1`), yet `P₂` has a non-real zero. -/
theorem theorem5_sufficiency_counterexample :
    let Q₁ : ℝ[X] := 4 * X
    let Q₂ : ℝ[X] := -4 * X ^ 6 + 9 * X ^ 4 - 2 * X ^ 2 + 1
    IsCoprime Q₁ Q₂ ∧
    Q₂ ≠ 0 ∧
    (∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) ∧
    (Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) ∧
    (∀ p ∈ tildeGammaQ Q₁ Q₂ \ RP1,
      (closure (connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) p) ∩ RP1).Nonempty) ∧
    (∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ∧
    (∀ p : CP1, IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
      ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4) ∧
    (∀ x : ℝ, Q₁.IsRoot x → 0 < Q₂.eval x) ∧
    (∃ z : ℂ, ((threeTermPoly Q₁ Q₂ 2).map (algebraMap ℝ ℂ)).IsRoot z ∧ z.im ≠ 0) ∧
    ¬ AllZerosReal Q₁ Q₂ := by
  intro Q₁ Q₂
  obtain ⟨hQ₁_ne, hQ₂_ne, hcop, hQ₁ℂ_deg, hQ₂ℂ_deg, hnc⟩ := cx_basic_props rfl rfl
  have ha := cx_part_a (Q₁ := Q₁) rfl hQ₁_ne
  have hb1 : ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 :=
    not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real hcop hQ₂_ne hnc
      fun z hz ↦ (ha.2 z hz).1
  have hb2 : ∀ p ∈ tildeGammaQ Q₁ Q₂ \ RP1,
      (closure (connectedComponentIn (tildeGammaQ Q₁ Q₂ \ RP1) p) ∩ RP1).Nonempty := by
    intro p hp
    have hne_inf : p ≠ ∞ := fun h ↦ hp.2 (h ▸ infty_mem_RP1)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
    have hzim : z.im ≠ 0 := fun h0 ↦ hp.2 ((coe_mem_RP1_iff z).mpr h0)
    have hz0 : z ≠ 0 := fun h0 ↦ hzim (by rw [h0, Complex.zero_im])
    by_cases hy0 : (z ^ 2).im = 0
    · exact cx_part_b2_imag_axis hcop rfl rfl hzim hy0
    · exact cx_part_b2_curve hcop rfl rfl hp hzim hz0 hy0
  have hc := cx_part_c (Q₁ := Q₁) (Q₂ := Q₂) rfl rfl
  have hd := cx_part_d (Q₁ := Q₁) (Q₂ := Q₂) rfl rfl hcop hQ₂_ne hQ₁ℂ_deg hQ₂ℂ_deg hnc
  have he := cx_part_e (Q₁ := Q₁) (Q₂ := Q₂) rfl rfl
  have hP2_nonreal := exists_nonreal_root_P2_counterexample
  have hnot_real : ¬ AllZerosReal Q₁ Q₂ := by
    intro hall
    obtain ⟨z, hroot, hzim⟩ := hP2_nonreal
    exact hzim (hall 2 (by norm_num) z hroot)
  exact ⟨hcop, hQ₂_ne, hnc, ha, hb1, hb2, hc, hd, he, hP2_nonreal, hnot_real⟩

end Counterexample

end

end Papers.arxiv_1812_08601
