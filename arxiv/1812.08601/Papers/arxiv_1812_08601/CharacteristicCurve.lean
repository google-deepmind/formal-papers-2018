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

public import Papers.arxiv_1812_08601.RealCurve

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Characteristic Curve, Discriminant, Reality Equivalence, and Boundary Normal Forms

This module formalizes the characteristic equation `(1.3)`, the Beraha–Kahane–Weiss equimodular
curve $\Gamma_Q$ and its equivalence with Tran's curve for $k = 2$, the discriminant
$D = Q_1^2 - 4 Q_2$, the Tran equivalence between reality of all zeros of $\{P_i\}_{i \ge 1}$
and $\Gamma_Q \subset \mathbb{R}$, and real-symmetric normal forms of $Q_1^2 / Q_2$ at real
zeros of $Q_1$ and at $\infty$ (from `arXiv:1812.08601`).

## Main declarations

* `Papers.arxiv_1812_08601.charPoly`, `Papers.arxiv_1812_08601.charCurveGammaQ`,
  `Papers.arxiv_1812_08601.mem_charCurveGammaQ_two_iff_mem_gammaQ`
* `Papers.arxiv_1812_08601.discriminant`,
  `Papers.arxiv_1812_08601.discriminant_isRoot_iff_charPoly_double_root`
* `Papers.arxiv_1812_08601.AllZerosReal`,
  `Papers.arxiv_1812_08601.allZerosReal_iff_gammaQReal_subset_real`,
  `Papers.arxiv_1812_08601.allZerosReal_iff_preimage_Icc_subset_RP1`
* `Papers.arxiv_1812_08601.exists_real_local_pow_normalForm_at_Q1_root`,
  `Papers.arxiv_1812_08601.exists_real_local_pow_normalForm_at_infty`,
  `Papers.arxiv_1812_08601.analyticAt_eval_poly`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set Topology
open scoped BigOperators

public section

section CharacteristicCurve

/-- The characteristic polynomial $1 + \sum_{j=1}^k Q_j(x) t^j \in \mathbb{C}[t]$ at a fixed
parameter $x \in \mathbb{C}$. -/
noncomputable def charPoly (k : ℕ) (Q : Fin k → ℂ[X]) (x : ℂ) : ℂ[X] :=
  1 + ∑ j : Fin k, C ((Q j).eval x) * X ^ (j.1 + 1)

/-- The Beraha–Kahane–Weiss equimodular curve: points $x \in \mathbb{C}$ where `charPoly k Q x`
has at least two roots (counted with multiplicity) of equal minimal modulus. -/
noncomputable def charCurveGammaQ (k : ℕ) (Q : Fin k → ℂ[X]) : Set ℂ :=
  {x : ℂ | ∃ t₁ t₂ : ℂ, ({t₁, t₂} : Multiset ℂ) ≤ (charPoly k Q x).roots ∧
    ‖t₁‖ = ‖t₂‖ ∧ ∀ t ∈ (charPoly k Q x).roots, ‖t₁‖ ≤ ‖t‖}

/-- The quadratic characteristic polynomial for a three-term recurrence. -/
theorem charPoly_two (Q₁ Q₂ : ℂ[X]) (x : ℂ) :
    charPoly 2 ![Q₁, Q₂] x = C (Q₂.eval x) * X ^ 2 + C (Q₁.eval x) * X + 1 := by
  simp only [charPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem charPoly_two_roots_card {Q₁ Q₂ : ℂ[X]} {x : ℂ} (hQ₂ : Q₂.eval x ≠ 0) :
    (charPoly 2 ![Q₁, Q₂] x).natDegree = 2 ∧
    (charPoly 2 ![Q₁, Q₂] x).leadingCoeff = Q₂.eval x ∧
    (charPoly 2 ![Q₁, Q₂] x).roots.card = 2 := by
  set p := charPoly 2 ![Q₁, Q₂] x with hp_def
  have hp_eq : p = C (Q₂.eval x) * X ^ 2 + (C (Q₁.eval x) * X + 1) := by
    rw [hp_def, charPoly_two]
    ring
  have hdeg_lead : (C (Q₂.eval x) * X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul hQ₂, Polynomial.natDegree_X_pow]
  have hdeg_tail : (C (Q₁.eval x) * X + 1).natDegree < 2 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hdeg : p.natDegree = 2 := by
    rw [hp_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg_lead]
  have hlc : p.leadingCoeff = Q₂.eval x := by
    rw [Polynomial.leadingCoeff, hdeg, hp_eq, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_tail, add_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp
  have hcard : p.roots.card = 2 := by
    rw [← hdeg]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  exact ⟨hdeg, hlc, hcard⟩

private theorem charPoly_two_roots_vieta {Q₁ Q₂ : ℂ[X]} {x : ℂ} (hQ₂ : Q₂.eval x ≠ 0) :
    ∃ t₁ t₂ : ℂ, (charPoly 2 ![Q₁, Q₂] x).roots = {t₁, t₂} ∧
      t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ + t₂ = -Q₁.eval x / Q₂.eval x ∧ t₁ * t₂ = 1 / Q₂.eval x := by
  set p := charPoly 2 ![Q₁, Q₂] x
  obtain ⟨hdeg, hlc, hcard⟩ := charPoly_two_roots_card (Q₁ := Q₁) (Q₂ := Q₂) hQ₂
  obtain ⟨t₁, t₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hfact : p = C (Q₂.eval x) * ((X - C t₁) * (X - C t₂)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) (hcard.trans hdeg.symm)
    rw [hlc, hroots] at h
    have hprod_eq : (Multiset.map (fun a : ℂ ↦ X - C a) {t₁, t₂}).prod =
        (X - C t₁) * (X - C t₂) := by
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
    rw [hprod_eq] at h
    exact h.symm
  have hcoeff0 : Q₂.eval x * (t₁ * t₂) = 1 := by
    have h0 := congrArg (Polynomial.eval 0) (hfact.symm.trans (charPoly_two Q₁ Q₂ x))
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_add, eval_pow, eval_one, zero_sub,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h0
    linear_combination h0
  have hcoeff1 : -(Q₂.eval x * (t₁ + t₂)) = Q₁.eval x := by
    have h1 := congrArg (Polynomial.eval 1) (hfact.symm.trans (charPoly_two Q₁ Q₂ x))
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_add, eval_pow, eval_one, one_pow,
      mul_one] at h1
    linear_combination h1 - hcoeff0
  have hprod : t₁ * t₂ = 1 / Q₂.eval x := by
    field_simp [hQ₂]
    linear_combination hcoeff0
  have hsum : t₁ + t₂ = -Q₁.eval x / Q₂.eval x := by
    field_simp [hQ₂]
    linear_combination -hcoeff1
  have ht₁ : t₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod
    exact one_div_ne_zero hQ₂ hprod.symm
  have ht₂ : t₂ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod
    exact one_div_ne_zero hQ₂ hprod.symm
  exact ⟨t₁, t₂, hroots, ht₁, ht₂, hsum, hprod⟩

/-- For $k = 2$ and $Q_2(x) \neq 0$, the equimodular curve `charCurveGammaQ 2 ![Q₁, Q₂]`
coincides with `gammaQ Q₁ Q₂`. -/
theorem mem_charCurveGammaQ_two_iff_mem_gammaQ (Q₁ Q₂ : ℂ[X]) {x : ℂ} (hQ₂ : Q₂.eval x ≠ 0) :
    x ∈ charCurveGammaQ 2 ![Q₁, Q₂] ↔ x ∈ gammaQ Q₁ Q₂ := by
  obtain ⟨t₁, t₂, hroots, ht₁, ht₂, hsum, hprod⟩ := charPoly_two_roots_vieta (Q₁ := Q₁) hQ₂
  have hratio : Q₁.eval x ^ 2 / Q₂.eval x = (t₁ + t₂) ^ 2 / (t₁ * t₂) := by
    rw [hsum, hprod]
    field_simp [hQ₂]
  set w : ℂ := t₁ / t₂
  have hw_ne : w ≠ 0 := div_ne_zero ht₁ ht₂
  have hratio_w : Q₁.eval x ^ 2 / Q₂.eval x = w + w⁻¹ + 2 := by
    rw [hratio]
    simp only [w]
    field_simp [ht₁, ht₂]
    ring
  constructor
  · rintro ⟨s₁, s₂, hle, hnorm_eq, _⟩
    have hcard_le : ({s₁, s₂} : Multiset ℂ).card = (charPoly 2 ![Q₁, Q₂] x).roots.card := by
      rw [hroots]
      simp
    have hms_eq : ({s₁, s₂} : Multiset ℂ) = {t₁, t₂} := by
      rw [← hroots]
      exact Multiset.eq_of_le_of_card_le hle hcard_le.ge
    have hnorm_t : ‖t₁‖ = ‖t₂‖ := by
      have h1 : t₁ ∈ ({s₁, s₂} : Multiset ℂ) := hms_eq ▸ Multiset.mem_cons_self t₁ {t₂}
      have h2 : t₂ ∈ ({s₁, s₂} : Multiset ℂ) :=
        hms_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t₂)
      rw [Multiset.insert_eq_cons] at h1 h2
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [hnorm_eq]
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_div, hnorm_t, div_self (norm_ne_zero_iff.mpr ht₂)]
    have hw_inv : w⁻¹ = starRingEnd ℂ w := by
      have h1 : w * starRingEnd ℂ w = 1 := by
        rw [Complex.mul_conj', hw_norm]
        simp
      exact inv_eq_of_mul_eq_one_right h1
    have hval : Q₁.eval x ^ 2 / Q₂.eval x = (((2 * w.re + 2 : ℝ) : ℂ)) := by
      rw [hratio_w, hw_inv, Complex.add_conj]
      push_cast
      ring
    refine ⟨hQ₂, ?_, ?_, ?_⟩
    · rw [hval, Complex.ofReal_im]
    · rw [hval, Complex.ofReal_re]
      have hre : -1 ≤ w.re := by
        have h := Complex.abs_re_le_norm w
        rw [hw_norm] at h
        linarith [(abs_le.mp h).1]
      linarith
    · rw [hval, Complex.ofReal_re]
      have hre : w.re ≤ 1 := by
        have h := Complex.abs_re_le_norm w
        rw [hw_norm] at h
        linarith [(abs_le.mp h).2]
      linarith
  · rintro ⟨_, him, hge, hle⟩
    set r : ℝ := (Q₁.eval x ^ 2 / Q₂.eval x).re
    have hr_eq : Q₁.eval x ^ 2 / Q₂.eval x = (r : ℂ) := Complex.ext rfl (by simp [him])
    have hquad : w ^ 2 - (((r - 2 : ℝ) : ℂ)) * w + 1 = 0 := by
      have h1 : w + w⁻¹ + 2 = (r : ℂ) := hratio_w.symm.trans hr_eq
      have h2 := congrArg (· * w) h1
      have hinv : w⁻¹ * w = 1 := inv_mul_cancel₀ hw_ne
      push_cast
      linear_combination h2 - hinv
    set c : ℝ := (r - 2) / 2
    have hc_sq : c ^ 2 ≤ 1 := by
      have hc1 : -1 ≤ c := by simp only [c]; linarith
      have hc2 : c ≤ 1 := by simp only [c]; linarith
      nlinarith
    set d : ℝ := Real.sqrt (1 - c ^ 2)
    have hd_sq : d ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    have hsq_eq : (w - (c : ℂ)) ^ 2 = ((d : ℂ) * Complex.I) ^ 2 := by
      have h1 : (w - (c : ℂ)) ^ 2 = -((1 - c ^ 2 : ℝ) : ℂ) := by
        have h2 : ((r - 2 : ℝ) : ℂ) = 2 * (c : ℂ) := by
          simp only [c]
          push_cast
          ring
        rw [h2] at hquad
        push_cast
        linear_combination hquad
      rw [h1, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hd_sq]
      ring
    have hcases : w - (c : ℂ) = (d : ℂ) * Complex.I ∨ w - (c : ℂ) = -((d : ℂ) * Complex.I) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    have hw_norm_sq : Complex.normSq w = 1 := by
      rcases hcases with h1 | h2
      · have hw_eq : w = (c : ℂ) + (d : ℂ) * Complex.I := eq_add_of_sub_eq' h1
        rw [hw_eq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        nlinarith [hd_sq]
      · have hw_eq : w = (c : ℂ) - (d : ℂ) * Complex.I := by linear_combination h2
        rw [hw_eq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im, zero_sub]
        nlinarith [hd_sq]
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_def, hw_norm_sq, Real.sqrt_one]
    have hnorm_t : ‖t₁‖ = ‖t₂‖ := by
      have h1 : ‖t₁‖ / ‖t₂‖ = 1 := by simpa only [w, norm_div] using hw_norm
      exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr ht₂)).mp h1
    refine ⟨t₁, t₂, hroots ▸ le_rfl, hnorm_t, ?_⟩
    intro t ht
    rw [hroots, Multiset.insert_eq_cons] at ht
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact le_rfl
    · exact hnorm_t.le

/-- The discriminant $D(x) = Q_1(x)^2 - 4 Q_2(x)$ of the quadratic characteristic equation
$1 + Q_1(x) t + Q_2(x) t^2 = 0$. -/
noncomputable def discriminant (Q₁ Q₂ : ℝ[X]) : ℝ[X] :=
  Q₁ ^ 2 - C 4 * Q₂

/-- Definitional unfolding of `discriminant`. -/
theorem discriminant_def (Q₁ Q₂ : ℝ[X]) : discriminant Q₁ Q₂ = Q₁ ^ 2 - C 4 * Q₂ := by
  rfl

/-- At any $z \in \mathbb{C}$ with $Q_2(z) \neq 0$, $z$ is a root of the discriminant
$D = Q_1^2 - 4 Q_2$ if and only if the characteristic polynomial $1 + Q_1(z) t + Q_2(z) t^2$
has a repeated root. -/
theorem discriminant_isRoot_iff_charPoly_double_root (Q₁ Q₂ : ℝ[X]) {z : ℂ}
    (hQ₂ : (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z ↔
      ∃ t : ℂ, (charPoly 2 ![Q₁.map (algebraMap ℝ ℂ), Q₂.map (algebraMap ℝ ℂ)] z).roots =
        {t, t} := by
  obtain ⟨t₁, t₂, hroots, _, _, hsum, hprod⟩ :=
    charPoly_two_roots_vieta (Q₁ := Q₁.map (algebraMap ℝ ℂ)) hQ₂
  have hdiff_sq : (t₁ - t₂) ^ 2 =
      ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).eval z /
        (Q₂.map (algebraMap ℝ ℂ)).eval z ^ 2 := by
    have h1 : (t₁ - t₂) ^ 2 = (t₁ + t₂) ^ 2 - 4 * (t₁ * t₂) := by ring
    rw [h1, hsum, hprod, discriminant_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      eval_sub, eval_pow, eval_mul, eval_C]
    rw [map_ofNat]
    field_simp [hQ₂]
  constructor
  · intro hD
    rw [Polynomial.IsRoot.def] at hD
    rw [hD, zero_div, sq_eq_zero_iff, sub_eq_zero] at hdiff_sq
    exact ⟨t₁, hdiff_sq ▸ hroots⟩
  · rintro ⟨t, ht⟩
    rw [hroots] at ht
    have h1 : t₁ ∈ ({t, t} : Multiset ℂ) := ht ▸ Multiset.mem_cons_self t₁ {t₂}
    have h2 : t₂ ∈ ({t, t} : Multiset ℂ) :=
      ht ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self t₂)
    rw [Multiset.insert_eq_cons] at h1 h2
    simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1 h2
    rw [h1, h2, sub_self, zero_pow (by norm_num)] at hdiff_sq
    rw [Polynomial.IsRoot.def]
    exact (div_eq_zero_iff.mp hdiff_sq.symm).resolve_right (pow_ne_zero 2 hQ₂)

end CharacteristicCurve

section AllZerosRealEquivalence

/-- Reality property for the entire three-term recurrence polynomial sequence $\{P_i\}_{i \ge 1}$:
every complex root of every $P_i$ ($i \ge 1$) is real. -/
@[expose] def AllZerosReal (Q₁ Q₂ : ℝ[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ, ((threeTermPoly Q₁ Q₂ i).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0

/-- Definitional characterization of `AllZerosReal`. -/
theorem allZerosReal_iff (Q₁ Q₂ : ℝ[X]) :
    AllZerosReal Q₁ Q₂ ↔
      ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ, ((threeTermPoly Q₁ Q₂ i).map (algebraMap ℝ ℂ)).IsRoot z →
        z.im = 0 := Iff.rfl

/-- For coprime real polynomials `Q₁, Q₂`, if `gammaQReal Q₁ Q₂` is contained in the real axis,
then every complex zero of `threeTermPoly Q₁ Q₂ i` (`i ≥ 1`) is real. -/
theorem allZerosReal_of_gammaQReal_subset_real {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hsub : ∀ z ∈ gammaQReal Q₁ Q₂, z.im = 0) : AllZerosReal Q₁ Q₂ := by
  intro i hi z hroot
  rw [threeTermPoly_map] at hroot
  have hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro h0
    have hcopℂ : IsCoprime (Q₁.map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
      hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
    have hQ₁z : (Q₁.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      intro h1
      obtain ⟨a, b, hab⟩ := hcopℂ
      have he := congrArg (Polynomial.eval z) hab
      simp [h1, h0] at he
    have heval := threeTermPoly_eval_of_eval_eq_zero (Q₁.map (algebraMap ℝ ℂ))
      (Q₂.map (algebraMap ℝ ℂ)) h0 i
    rw [Polynomial.IsRoot.def, heval] at hroot
    exact pow_ne_zero i (neg_ne_zero.mpr hQ₁z) hroot
  exact hsub z (tran_zeros_mem_gammaQ _ _ hi hQ₂z hroot)

/-- For coprime real polynomials `Q₁, Q₂` with non-constant `Q₁^2 / Q₂`, every zero of every
`P_i` (`i ≥ 1`) is real if and only if `gammaQReal Q₁ Q₂` is contained in the real line. -/
theorem allZerosReal_iff_gammaQReal_subset_real {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) :
    AllZerosReal Q₁ Q₂ ↔ ∀ z ∈ gammaQReal Q₁ Q₂, z.im = 0 := by
  refine ⟨fun hreal z₀ hz₀ ↦ ?_, allZerosReal_of_gammaQReal_subset_real hcop⟩
  by_contra him
  have hε : 0 < |z₀.im| := abs_pos.mpr him
  have hnc' : ∀ c : ℂ, (Q₁.map (algebraMap ℝ ℂ)) ^ 2 ≠ C c * Q₂.map (algebraMap ℝ ℂ) := by
    intro c
    simpa only [Polynomial.map_pow] using hnc c
  obtain ⟨N, hN⟩ := tran_eventually_exists_isRoot_ball (Q₁.map (algebraMap ℝ ℂ))
    (Q₂.map (algebraMap ℝ ℂ)) hnc' hz₀ hε
  obtain ⟨z, hz_ball, _, hroot⟩ := hN (max N 1) (le_max_left _ _)
  rw [← threeTermPoly_map] at hroot
  have hz_im : z.im = 0 := hreal (max N 1) (le_max_right _ _) z hroot
  have hlt : ‖z - z₀‖ < |z₀.im| := by simpa [Metric.mem_ball, Complex.dist_eq] using hz_ball
  have him_le : |z₀.im| ≤ ‖z - z₀‖ := by
    have h1 := Complex.abs_im_le_norm (z - z₀)
    simpa [hz_im] using h1
  linarith

/-- For coprime real polynomials `Q₁, Q₂` with non-constant `Q₁^2 / Q₂`, every zero of every
`P_i` (`i ≥ 1`) is real if and only if `(ratMapReal (Q₁ ^ 2) Q₂) ⁻¹' IccCP1 0 4 ⊆ RP1`. -/
theorem allZerosReal_iff_preimage_Icc_subset_RP1 {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) :
    AllZerosReal Q₁ Q₂ ↔ ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' IccCP1 0 4 ⊆ RP1 := by
  rw [allZerosReal_iff_gammaQReal_subset_real hcop hnc]
  constructor
  · intro h p hp
    induction p using OnePoint.rec with
    | infty => exact infty_mem_RP1
    | coe z =>
      rw [coe_mem_RP1_iff]
      exact h z ((mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop z).mpr hp)
  · intro h z hz
    have hmem : (z : CP1) ∈ RP1 :=
      h ((mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop z).mp hz)
    exact (coe_mem_RP1_iff z).mp hmem

end AllZerosRealEquivalence

section BoundaryNormalForms

/-- Evaluating a mapped real polynomial at a real number `x : ℝ` commutes with `ofReal`. -/
theorem eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

/-- Evaluating a mapped real polynomial commutes with complex conjugation. -/
theorem eval_map_conj (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext fun x ↦ Complex.conj_ofReal x
  rw [Polynomial.eval_map, Polynomial.eval_map,
    Polynomial.hom_eval₂ P (algebraMap ℝ ℂ) (starRingEnd ℂ) z, hcomp]

/-- Every complex polynomial evaluation map is analytic at every point `w : ℂ`. -/
theorem analyticAt_eval_poly (P : ℂ[X]) (w : ℂ) : AnalyticAt ℂ (fun z ↦ P.eval z) w :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Filter.Eventually.of_forall fun _ ↦ P.differentiable.differentiableAt)

/-- Membership characterization for `IccCP1 a b` in terms of a real number `t ∈ [a, b]`. -/
theorem mem_IccCP1_iff_exists_real (a b : ℝ) (p : CP1) :
    p ∈ IccCP1 a b ↔ ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ p = ((t : ℂ) : CP1) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [coe_mem_IccCP1_iff]
    constructor
    · rintro ⟨him, ha, hb⟩
      exact ⟨z.re, ha, hb, by rw [OnePoint.coe_eq_coe]; exact Complex.ext rfl (by simp [him])⟩
    · rintro ⟨t, ha, hb, heq⟩
      have hz : z = (t : ℂ) := OnePoint.coe_injective heq
      subst hz
      simp [ha, hb]

/-- Membership characterization for `IooCP1 a b` in terms of a real number `t ∈ (a, b)`. -/
theorem mem_IooCP1_iff_exists_real (a b : ℝ) (p : CP1) :
    p ∈ IooCP1 a b ↔ ∃ t : ℝ, a < t ∧ t < b ∧ p = ((t : ℂ) : CP1) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [coe_mem_IooCP1_iff]
    constructor
    · rintro ⟨him, ha, hb⟩
      exact ⟨z.re, ha, hb, by rw [OnePoint.coe_eq_coe]; exact Complex.ext rfl (by simp [him])⟩
    · rintro ⟨t, ha, hb, heq⟩
      have hz : z = (t : ℂ) := OnePoint.coe_injective heq
      subst hz
      simp [ha, hb]

/-- Root multiplicity of a real polynomial at `x : ℝ` is preserved under mapping into `ℂ[X]`. -/
theorem rootMultiplicity_map_ofReal {Q : ℝ[X]} (hQ : Q ≠ 0) (x : ℝ) :
    Polynomial.rootMultiplicity (x : ℂ) (Q.map (algebraMap ℝ ℂ)) = Q.rootMultiplicity x := by
  obtain ⟨R, hQR, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ x
  have hRx : R.eval x ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hQℂ : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ
  have halg : (algebraMap ℝ ℂ) x = (x : ℂ) := rfl
  have hmap : Q.map (algebraMap ℝ ℂ) =
      (X - C (x : ℂ)) ^ Q.rootMultiplicity x * R.map (algebraMap ℝ ℂ) := by
    have h1 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hQR
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, halg] using h1
  have hRℂx : ¬ (R.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) := by
    rw [Polynomial.IsRoot.def, eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hRx
  rw [hmap, Polynomial.rootMultiplicity_mul (by rwa [← hmap]),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hRℂx, add_zero]

/-- Real-symmetric normal form of `Q₁(z)^2 / Q₂(z)` near a real root `x₀` of `Q₁`. -/
theorem exists_real_local_pow_normalForm_at_Q1_root {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ ≠ 0) {x₀ : ℝ} (hx₀ : Q₁.IsRoot x₀) :
    let k := Q₁.rootMultiplicity x₀
    1 ≤ k ∧ Q₂.eval x₀ ≠ 0 ∧
    ∃ (U : Set ℂ) (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      IsOpen U ∧ (x₀ : ℂ) ∈ U ∧ 0 < r ∧
      (∀ z ∈ U, starRingEnd ℂ z ∈ U) ∧
      e.source = U ∧ e.target = Metric.ball (0 : ℂ) r ∧
      e (x₀ : ℂ) = 0 ∧
      (∀ z ∈ U, e (starRingEnd ℂ z) = starRingEnd ℂ (e z)) ∧
      (∀ z ∈ U, (e z).im = 0 ↔ z.im = 0) ∧
      (∀ z ∈ U, (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
      ∀ z ∈ U, ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z =
        ((if 0 < Q₂.eval x₀ then (1 : ℝ) else -1 : ℝ) : ℂ) * (e z) ^ (2 * k) := by
  intro k
  have hk_pos : 1 ≤ k := by
    have h := (Polynomial.rootMultiplicity_pos hQ₁).mpr hx₀
    omega
  have hQ₂x₀ : Q₂.eval x₀ ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := hcop
    have he := congrArg (Polynomial.eval x₀) hab
    simp [Polynomial.IsRoot.def.mp hx₀, h0] at he
  obtain ⟨R, hQR, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q₁ hQ₁ x₀
  have hRx₀ : R.eval x₀ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let g : ℂ → ℂ := fun z ↦
    ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z
  let h : ℂ → ℂ := fun z ↦
    ((R.map (algebraMap ℝ ℂ)).eval z) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z
  have hQ₂x₀ℂ : (Q₂.map (algebraMap ℝ ℂ)).eval (x₀ : ℂ) ≠ 0 := by
    rw [eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hQ₂x₀
  have hh_ana : AnalyticAt ℂ h (x₀ : ℂ) :=
    ((analyticAt_eval_poly (R.map (algebraMap ℝ ℂ)) (x₀ : ℂ)).pow 2).div
      (analyticAt_eval_poly (Q₂.map (algebraMap ℝ ℂ)) (x₀ : ℂ)) hQ₂x₀ℂ
  set a : ℝ := R.eval x₀ ^ 2 / Q₂.eval x₀
  have ha_ne : a ≠ 0 := div_ne_zero (pow_ne_zero 2 hRx₀) hQ₂x₀
  have hh0 : h (x₀ : ℂ) = (a : ℂ) := by
    simp only [h, a, eval_map_ofReal]
    push_cast
    rfl
  have hfact : ∀ᶠ z in 𝓝 (x₀ : ℂ), g z = (z - (x₀ : ℂ)) ^ (2 * k) * h z := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have halg : (algebraMap ℝ ℂ) x₀ = (x₀ : ℂ) := rfl
    have hQ₁z : (Q₁.map (algebraMap ℝ ℂ)).eval z =
        (z - (x₀ : ℂ)) ^ k * (R.map (algebraMap ℝ ℂ)).eval z := by
      have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hQR
      have he := congrArg (Polynomial.eval z) hmap
      simpa only [k, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, eval_mul, eval_pow, eval_sub, eval_X, eval_C, halg] using he
    simp only [g, h, hQ₁z, mul_pow, ← pow_mul, mul_comm k 2]
    ring
  have hconj : ∀ᶠ z in 𝓝 (x₀ : ℂ), g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    simp only [g, map_div₀, map_pow, eval_map_conj]
  have hm : 1 ≤ 2 * k := by omega
  obtain ⟨U₀, r₀, e₀, hU₀o, hx₀U₀, hr₀, hU₀c, hsrc₀, htgt₀, he₀0, he₀c, he₀im, hg₀⟩ :=
    exists_real_local_pow_normalForm_of_factor hm ha_ne hh_ana hh0 hfact hconj
  have hsign : (if 0 < a then (1 : ℝ) else -1) = if 0 < Q₂.eval x₀ then 1 else -1 := by
    have hRsq : 0 < R.eval x₀ ^ 2 := sq_pos_of_ne_zero hRx₀
    have hiff : 0 < a ↔ 0 < Q₂.eval x₀ := by
      simp only [a, div_pos_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (not_lt_of_ge hRsq.le h2.1).elim),
        fun h ↦ Or.inl ⟨hRsq, h⟩⟩
    simp [hiff]
  have hopenQ₂ : IsOpen {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hdom : U₀ ∩ {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0} ∈ 𝓝 (x₀ : ℂ) :=
    Filter.inter_mem (hU₀o.mem_nhds hx₀U₀) (hopenQ₂.mem_nhds hQ₂x₀ℂ)
  have htgt_nhds : e₀ '' (U₀ ∩ {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0}) ∈ 𝓝 (0 : ℂ) := by
    have h1 := e₀.image_mem_nhds (hsrc₀ ▸ hx₀U₀) hdom
    rwa [he₀0] at h1
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  set r := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restr (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r)
  have hopen_s : IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) :=
    e₀.isOpen_inter_preimage Metric.isOpen_ball
  have he_src : e.source = U₀ ∩ e₀ ⁻¹' Metric.ball 0 r := by
    change e₀.source ∩ interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) = _
    rw [hopen_s.interior_eq, hsrc₀]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have he_tgt : e.target = Metric.ball 0 r := by
    ext y
    change y ∈ e₀.target ∩ e₀.symm ⁻¹' interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) ↔ _
    rw [hopen_s.interior_eq]
    constructor
    · rintro ⟨hy_tgt, _, hy_ball⟩
      simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy_ball
    · intro hy
      have hy0 : y ∈ e₀.target := htgt₀ ▸ Metric.ball_subset_ball (min_le_left _ _) hy
      exact ⟨hy0, e₀.map_target hy0,
        by simpa only [Set.mem_preimage, e₀.right_inv hy0] using hy⟩
  have he_sub : e.source ⊆ U₀ ∩ {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0} := by
    intro z hz
    rw [he_src] at hz
    have hball1 : e₀ z ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _) hz.2
    obtain ⟨w, hw, hwe⟩ := hr₁_sub hball1
    have hzw : z = w := e₀.injOn (hsrc₀ ▸ hz.1) (hsrc₀ ▸ hw.1) hwe.symm
    exact hzw ▸ hw
  have he_conj_src : ∀ z ∈ e.source, starRingEnd ℂ z ∈ e.source := by
    intro z hz
    rw [he_src] at hz ⊢
    refine ⟨hU₀c z hz.1, ?_⟩
    simp only [Set.mem_preimage, he₀c z hz.1, Metric.mem_ball, dist_zero_right, Complex.norm_conj]
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  refine ⟨hk_pos, hQ₂x₀, e.source, r, e, e.open_source, ?_, hr_pos, he_conj_src, rfl, he_tgt, he₀0,
    fun z hz ↦ he₀c z (he_sub hz).1, fun z hz ↦ he₀im z (he_sub hz).1,
    fun z hz ↦ (he_sub hz).2, fun z hz ↦ ?_⟩
  · rw [he_src]
    exact ⟨hx₀U₀, by simp [he₀0, hr_pos]⟩
  · change g z = ((if 0 < Q₂.eval x₀ then (1 : ℝ) else -1 : ℝ) : ℂ) * (e₀ z) ^ (2 * k)
    simpa only [hsign] using hg₀ z (he_sub hz).1

/-- Real-symmetric normal form of `Q₁(w⁻¹)^2 / Q₂(w⁻¹)` near `w = 0` (`∞` on `CP1`) when
`2 * Q₁.natDegree < Q₂.natDegree`. -/
theorem exists_real_local_pow_normalForm_at_infty {Q₁ Q₂ : ℝ[X]} (hQ₁ : Q₁ ≠ 0)
    (hQ₂ : Q₂ ≠ 0) (hdeg : 2 * Q₁.natDegree < Q₂.natDegree) :
    let m := Q₂.natDegree - 2 * Q₁.natDegree
    ∃ (U : Set ℂ) (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      IsOpen U ∧ (0 : ℂ) ∈ U ∧ 0 < r ∧
      (∀ w ∈ U, starRingEnd ℂ w ∈ U) ∧
      e.source = U ∧ e.target = Metric.ball (0 : ℂ) r ∧
      e (0 : ℂ) = 0 ∧
      (∀ w ∈ U, e (starRingEnd ℂ w) = starRingEnd ℂ (e w)) ∧
      (∀ w ∈ U, (e w).im = 0 ↔ w.im = 0) ∧
      (∀ w ∈ U, w ≠ 0 → (Q₂.map (algebraMap ℝ ℂ)).eval w⁻¹ ≠ 0) ∧
      ∀ w ∈ U, w ≠ 0 →
        ((Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval w⁻¹ =
          ((if 0 < Q₂.leadingCoeff then (1 : ℝ) else -1 : ℝ) : ℂ) * (e w) ^ m := by
  intro m
  have hm_pos : 1 ≤ m := by omega
  let P₁ : ℂ[X] := Q₁.map (algebraMap ℝ ℂ)
  let P₂ : ℂ[X] := Q₂.map (algebraMap ℝ ℂ)
  have hd₁ : P₁.natDegree = Q₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective Q₁
  have hd₂ : P₂.natDegree = Q₂.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective Q₂
  have hrev_map :
      ∀ R : ℝ[X], (R.map (algebraMap ℝ ℂ)).reverse = R.reverse.map (algebraMap ℝ ℂ) := by
    intro R
    rw [Polynomial.reverse, Polynomial.reverse, Polynomial.natDegree_map_eq_of_injective
      (algebraMap ℝ ℂ).injective R, Polynomial.reflect_map]
  have hrev_eval0 :
      ∀ R : ℝ[X], (R.map (algebraMap ℝ ℂ)).reverse.eval 0 = (R.leadingCoeff : ℂ) := by
    intro R
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
      Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    rfl
  have hP₁0 : P₁.reverse.eval 0 = (Q₁.leadingCoeff : ℂ) := hrev_eval0 Q₁
  have hP₂0 : P₂.reverse.eval 0 = (Q₂.leadingCoeff : ℂ) := hrev_eval0 Q₂
  have hlc₁ : Q₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₁
  have hlc₂ : Q₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
  have hP₂0_ne : P₂.reverse.eval 0 ≠ 0 := by
    rw [hP₂0]
    exact Complex.ofReal_ne_zero.mpr hlc₂
  let h : ℂ → ℂ := fun w ↦ P₁.reverse.eval w ^ 2 / P₂.reverse.eval w
  let g : ℂ → ℂ := fun w ↦ w ^ m * h w
  have hh_ana : AnalyticAt ℂ h 0 :=
    ((analyticAt_eval_poly P₁.reverse 0).pow 2).div (analyticAt_eval_poly P₂.reverse 0) hP₂0_ne
  set a : ℝ := Q₁.leadingCoeff ^ 2 / Q₂.leadingCoeff
  have ha_ne : a ≠ 0 := div_ne_zero (pow_ne_zero 2 hlc₁) hlc₂
  have hh0 : h 0 = (a : ℂ) := by
    simp only [h, a, hP₁0, hP₂0]
    push_cast
    rfl
  have hfact : ∀ᶠ w in 𝓝 ((0 : ℝ) : ℂ), g w = (w - ((0 : ℝ) : ℂ)) ^ m * h w :=
    Filter.Eventually.of_forall fun w ↦ by simp [g]
  have hconj : ∀ᶠ w in 𝓝 ((0 : ℝ) : ℂ), g (starRingEnd ℂ w) = starRingEnd ℂ (g w) := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    simp only [g, h, map_mul, map_pow, map_div₀, P₁, P₂, hrev_map, eval_map_conj]
  obtain ⟨U₀, r₀, e₀, hU₀o, h0U₀, hr₀, hU₀c, hsrc₀, htgt₀, he₀0, he₀c, he₀im, hg₀⟩ :=
    exists_real_local_pow_normalForm_of_factor (x₀ := 0) hm_pos ha_ne hh_ana hh0 hfact hconj
  have h0U₀' : (0 : ℂ) ∈ U₀ := by simpa using h0U₀
  have he₀0' : e₀ 0 = 0 := by simpa using he₀0
  have hsign : (if 0 < a then (1 : ℝ) else -1) = if 0 < Q₂.leadingCoeff then 1 else -1 := by
    have hsq : 0 < Q₁.leadingCoeff ^ 2 := sq_pos_of_ne_zero hlc₁
    have hiff : 0 < a ↔ 0 < Q₂.leadingCoeff := by
      simp only [a, div_pos_iff]
      exact ⟨fun h1 ↦ h1.elim (fun h2 ↦ h2.2) (fun h2 ↦ (not_lt_of_ge hsq.le h2.1).elim),
        fun h1 ↦ Or.inl ⟨hsq, h1⟩⟩
    simp [hiff]
  have hopenP₂ : IsOpen {w : ℂ | P₂.reverse.eval w ≠ 0} :=
    (Polynomial.continuous _).isOpen_preimage _ isOpen_compl_singleton
  have hdom : U₀ ∩ {w : ℂ | P₂.reverse.eval w ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (hU₀o.mem_nhds h0U₀') (hopenP₂.mem_nhds hP₂0_ne)
  have htgt_nhds : e₀ '' (U₀ ∩ {w : ℂ | P₂.reverse.eval w ≠ 0}) ∈ 𝓝 (0 : ℂ) := by
    have h1 := e₀.image_mem_nhds (hsrc₀ ▸ h0U₀') hdom
    rwa [he₀0'] at h1
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  set r := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restr (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r)
  have hopen_s : IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) :=
    e₀.isOpen_inter_preimage Metric.isOpen_ball
  have he_src : e.source = U₀ ∩ e₀ ⁻¹' Metric.ball 0 r := by
    change e₀.source ∩ interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) = _
    rw [hopen_s.interior_eq, hsrc₀]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  have he_tgt : e.target = Metric.ball 0 r := by
    ext y
    change y ∈ e₀.target ∩ e₀.symm ⁻¹' interior (e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r) ↔ _
    rw [hopen_s.interior_eq]
    constructor
    · rintro ⟨hy_tgt, _, hy_ball⟩
      simpa only [Set.mem_preimage, e₀.right_inv hy_tgt] using hy_ball
    · intro hy
      have hy0 : y ∈ e₀.target := htgt₀ ▸ Metric.ball_subset_ball (min_le_left _ _) hy
      exact ⟨hy0, e₀.map_target hy0,
        by simpa only [Set.mem_preimage, e₀.right_inv hy0] using hy⟩
  have he_sub : e.source ⊆ U₀ ∩ {w : ℂ | P₂.reverse.eval w ≠ 0} := by
    intro w hw
    rw [he_src] at hw
    have hball1 : e₀ w ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _) hw.2
    obtain ⟨u, hu, hue⟩ := hr₁_sub hball1
    have hwu : w = u := e₀.injOn (hsrc₀ ▸ hw.1) (hsrc₀ ▸ hu.1) hue.symm
    exact hwu ▸ hu
  have he_conj_src : ∀ w ∈ e.source, starRingEnd ℂ w ∈ e.source := by
    intro w hw
    rw [he_src] at hw ⊢
    refine ⟨hU₀c w hw.1, ?_⟩
    simp only [Set.mem_preimage, he₀c w hw.1, Metric.mem_ball, dist_zero_right, Complex.norm_conj]
    simpa [Metric.mem_ball, dist_zero_right] using hw.2
  refine ⟨e.source, r, e, e.open_source, ?_, hr_pos, he_conj_src, rfl, he_tgt, he₀0',
    fun w hw ↦ he₀c w (he_sub hw).1, fun w hw ↦ he₀im w (he_sub hw).1, ?_, ?_⟩
  · rw [he_src]
    exact ⟨h0U₀', by simp [he₀0', hr_pos]⟩
  · intro w hw hw0
    have hrev := Polynomial.eval_reverse_of_ne_zero P₂ hw0
    intro h0
    have hrev0 : P₂.reverse.eval w = 0 := by rw [hrev, h0, mul_zero]
    exact (he_sub hw).2 hrev0
  · intro w hw hw0
    have h1 : P₁.reverse.eval w = w ^ Q₁.natDegree * P₁.eval w⁻¹ := by
      simpa only [hd₁] using Polynomial.eval_reverse_of_ne_zero P₁ hw0
    have h2 : P₂.reverse.eval w = w ^ Q₂.natDegree * P₂.eval w⁻¹ := by
      simpa only [hd₂] using Polynomial.eval_reverse_of_ne_zero P₂ hw0
    have hpow_eq : w ^ m * (w ^ Q₁.natDegree) ^ 2 = w ^ Q₂.natDegree := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hgw : g w = P₁.eval w⁻¹ ^ 2 / P₂.eval w⁻¹ := by
      simp only [g, h, h1, h2, mul_pow]
      have hne1 : w ^ Q₂.natDegree ≠ 0 := pow_ne_zero _ hw0
      calc w ^ m * ((w ^ Q₁.natDegree) ^ 2 * P₁.eval w⁻¹ ^ 2 /
              (w ^ Q₂.natDegree * P₂.eval w⁻¹))
          = (w ^ m * (w ^ Q₁.natDegree) ^ 2) * P₁.eval w⁻¹ ^ 2 /
              (w ^ Q₂.natDegree * P₂.eval w⁻¹) := by ring
        _ = w ^ Q₂.natDegree * P₁.eval w⁻¹ ^ 2 / (w ^ Q₂.natDegree * P₂.eval w⁻¹) := by
              rw [hpow_eq]
        _ = P₁.eval w⁻¹ ^ 2 / P₂.eval w⁻¹ := mul_div_mul_left _ _ hne1
    change P₁.eval w⁻¹ ^ 2 / P₂.eval w⁻¹ =
      ((if 0 < Q₂.leadingCoeff then (1 : ℝ) else -1 : ℝ) : ℂ) * (e₀ w) ^ m
    rw [← hgw]
    simpa only [hsign] using hg₀ w (he_sub hw).1

end BoundaryNormalForms

end

end Papers.arxiv_1812_08601
