module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Polynomial

/-!
# Vincent's Theorem on Real Polynomial Sign Variations

Formalizes the polynomial homogenization transform and repaired Vincent theorem from
Lemma 1.3 (lines 155--159) of B. K. Chinhara, P. Gochhayat, and S. Maharana,
*"A subclass of harmonic univalent mappings with a restricted analytic part"*,
`arXiv:1809.05251v1`.

## Main declarations

* `Papers.arxiv_1809_05251.vincentTransform`,
  `Papers.arxiv_1809_05251.vincentTransform_def`,
  `Papers.arxiv_1809_05251.vincentTransform_apply`,
  `Papers.arxiv_1809_05251.vincentTransform_eval`: degree-`p.natDegree` homogenized Möbius
  transform and its rational evaluation identity `(1 + x) ^ p.natDegree * p.eval ((a + b * x) /
  (1 + x))` for `1 + x ≠ 0`.
* `Papers.arxiv_1809_05251.vincent_exists_delta`,
  `Papers.arxiv_1809_05251.vincent_signVariations_eq_countP_roots`,
  `Papers.arxiv_1809_05251.vincent_exists_delta_of_squarefree`,
  `Papers.arxiv_1809_05251.vincent_exists_delta_rat`: repaired Vincent theorem on real and
  rational endpoints `0 < a < b` with `b - a < δ` for nonzero `p : Polynomial ℝ` whose positive
  roots are simple.
* `Papers.arxiv_1809_05251.not_vincent_without_squarefree`,
  `Papers.arxiv_1809_05251.not_vincent_without_lt`: counterexamples showing necessity of simple
  positive roots and endpoint ordering `a < b`.

## Source correspondence

* Lemma 1.3 (lines 155--159): `vincentTransform`, `vincentTransform_eval`,
  `vincent_exists_delta`, `vincent_signVariations_eq_countP_roots`,
  `vincent_exists_delta_of_squarefree`, `vincent_exists_delta_rat`.

## Formalization Notes

* Lemma 1.3 (lines 155--159) omits two hypotheses needed for the stated conclusion:
  1. `p` must be nonzero with simple positive roots (e.g. `Squarefree p`): `p = (X - C 1) ^ 2`
     yields `signVariations = 2` on `(1 - ε, 1 + ε)` for arbitrarily small `ε > 0`
     (`not_vincent_without_squarefree`).
  2. Endpoints must satisfy `a < b`: `p = X - C 1` with `0 < b < a` and `|b - a| < δ` yields
     `signVariations = 1` while `Set.Ioo (a : ℝ) b = ∅` (`not_vincent_without_lt`).
-/

@[expose] public section

namespace Papers.arxiv_1809_05251

open Polynomial Filter Set

/-! ### 1. Vincent Homogenization Transform -/

section Transform

/-- The homogenized Möbius transform `(1 + x) ^ n * p ((a + b * x) / (1 + x))` of a real
polynomial `p` of degree `n = p.natDegree` on endpoints `a, b : ℝ`. -/
noncomputable def vincentTransform (p : Polynomial ℝ) (a b : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k) * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
      (1 + Polynomial.X) ^ (p.natDegree - k)

/-- Unfolding identity for `vincentTransform`. -/
theorem vincentTransform_def (p : Polynomial ℝ) (a b : ℝ) :
    vincentTransform p a b =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff k) * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
          (1 + Polynomial.X) ^ (p.natDegree - k) := rfl

/-- Pointwise evaluation of `vincentTransform`. -/
@[simp, grind =]
theorem vincentTransform_apply (p : Polynomial ℝ) (a b : ℝ) :
    vincentTransform p a b =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff k) * (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
          (1 + Polynomial.X) ^ (p.natDegree - k) := rfl

/-- Homogenization evaluation formula: for `1 + x ≠ 0`, evaluating `vincentTransform p a b` at
`x` equals `(1 + x) ^ p.natDegree * p.eval ((a + b * x) / (1 + x))`. -/
theorem vincentTransform_eval (p : Polynomial ℝ) (a b : ℝ) {x : ℝ} (hx : 1 + x ≠ 0) :
    (vincentTransform p a b).eval x =
      (1 + x) ^ p.natDegree * p.eval ((a + b * x) / (1 + x)) := by
  rw [vincentTransform_apply, eval_finsetSum, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 + x) ^ p.natDegree = (1 + x) ^ k * (1 + x) ^ (p.natDegree - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  simp only [eval_mul, eval_pow, eval_C, eval_add, eval_one, eval_X]
  rw [hpow, div_pow]
  field_simp [hx]

private lemma eq_of_eval_eq_of_one_add_ne_zero {P Q : Polynomial ℝ}
    (h : ∀ x : ℝ, 1 + x ≠ 0 → P.eval x = Q.eval x) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q <|
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
      (by rintro x ⟨n, rfl⟩; exact h n (by positivity))

/-- Vincent transform commutes with negation. -/
theorem vincentTransform_neg (p : Polynomial ℝ) (a b : ℝ) :
    vincentTransform (-p) a b = -vincentTransform p a b :=
  eq_of_eval_eq_of_one_add_ne_zero fun x hx ↦ by
    simp only [vincentTransform_eval _ _ _ hx, eval_neg, natDegree_neg]; ring

/-- Vincent transform is multiplicative on nonzero polynomials. -/
theorem vincentTransform_mul {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (a b : ℝ) :
    vincentTransform (p * q) a b = vincentTransform p a b * vincentTransform q a b :=
  eq_of_eval_eq_of_one_add_ne_zero fun x hx ↦ by
    simp only [vincentTransform_eval _ _ _ hx, eval_mul, natDegree_mul hp hq, pow_add]; ring

/-- Vincent transform of a linear factor `X - C r`. -/
theorem vincentTransform_X_sub_C (r a b : ℝ) :
    vincentTransform (X - C r) a b = C (a - r) + C (b - r) * X :=
  eq_of_eval_eq_of_one_add_ne_zero fun x hx ↦ by
    rw [vincentTransform_eval (X - C r) a b hx, natDegree_X_sub_C, pow_one]
    simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul]; field_simp [hx]; ring

/-- Vincent transform of `X ^ m`. -/
theorem vincentTransform_X_pow (m : ℕ) (a b : ℝ) :
    vincentTransform (X ^ m) a b = (C a + C b * X) ^ m :=
  eq_of_eval_eq_of_one_add_ne_zero fun x hx ↦ by
    rw [vincentTransform_eval (X ^ m) a b hx, natDegree_X_pow]
    simp only [eval_pow, eval_X, eval_add, eval_mul, eval_C]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hx)]

/-- Taylor expansion of `vincentTransform p a b` centered at `a` in powers of `b - a`. -/
theorem vincentTransform_taylor (p : Polynomial ℝ) (a b : ℝ) :
    vincentTransform p a b =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        C ((p.taylor a).coeff k * (b - a) ^ k) * X ^ k * (1 + X) ^ (p.natDegree - k) := by
  refine eq_of_eval_eq_of_one_add_ne_zero fun x hx ↦ ?_
  rw [vincentTransform_eval p a b hx, eval_finsetSum]
  have htay :
      p.eval ((a + b * x) / (1 + x)) = (p.taylor a).eval ((b - a) * x / (1 + x)) := by
    rw [taylor_eval]; congr 1; field_simp [hx]; ring
  rw [htay, eval_eq_sum_range, natDegree_taylor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 + x) ^ p.natDegree = (1 + x) ^ k * (1 + x) ^ (p.natDegree - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  simp only [eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_one]
  rw [hpow, div_pow, mul_pow]
  field_simp [hx]

/-- Degree upper bound for `vincentTransform`. -/
theorem natDegree_vincentTransform_le (p : Polynomial ℝ) (a b : ℝ) :
    (vincentTransform p a b).natDegree ≤ p.natDegree := by
  rw [vincentTransform_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hca : (C a + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_le b X))
  have h1x : (1 + X : Polynomial ℝ).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hd1 : ((C a + C b * X) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hca)
  have hd2 : ((1 + X : Polynomial ℝ) ^ (p.natDegree - k)).natDegree ≤ p.natDegree - k :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left (p.natDegree - k) h1x).trans_eq (mul_one _))
  exact natDegree_mul_le.trans
    ((add_le_add ((natDegree_C_mul_le _ _).trans hd1) hd2).trans (by omega))

/-- Explicit coefficient formula for `vincentTransform p a b` in terms of Taylor coefficients at
`a` and step `b - a`. -/
theorem coeff_vincentTransform (p : Polynomial ℝ) (a b : ℝ) {m : ℕ} (hm : m ≤ p.natDegree) :
    (vincentTransform p a b).coeff m =
      ∑ k ∈ Finset.range (m + 1),
        (p.taylor a).coeff k * (b - a) ^ k * ((p.natDegree - k).choose (m - k) : ℝ) := by
  rw [vincentTransform_taylor, finsetSum_coeff]
  trans ∑ k ∈ Finset.range (p.natDegree + 1), if k ≤ m then
      (p.taylor a).coeff k * (b - a) ^ k * ((p.natDegree - k).choose (m - k) : ℝ) else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show C ((p.taylor a).coeff k * (b - a) ^ k) * X ^ k * (1 + X) ^ (p.natDegree - k) =
        X ^ k * (C ((p.taylor a).coeff k * (b - a) ^ k) * (X + 1) ^ (p.natDegree - k)) by ring,
      coeff_X_pow_mul']
    split_ifs with hkm
    · rw [coeff_C_mul, coeff_X_add_one_pow ℝ (p.natDegree - k) (m - k)]
    · rfl
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl

end Transform

/-! ### 2. Coefficient Sign-Variation Helpers -/

section SignHelpers

private lemma list_signVariations_eq_zero_of_pos :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 < x) → l.signVariations = 0
  | [], _ => rfl
  | [a], _ => List.signVariations_singleton a
  | a :: b :: t, h => by
    have ha : 0 < a := h a (by simp)
    have hb : 0 < b := h b (by simp)
    rw [List.signVariations_cons_cons_of_ne_zero t ha.ne' hb.ne',
      list_signVariations_eq_zero_of_pos fun x hx ↦ h x (by simp [hx])]
    simp [sign_pos ha, sign_pos hb]

private lemma list_signVariations_eq_zero_of_neg {l : List ℝ} (hl : ∀ x ∈ l, x < 0) :
    l.signVariations = 0 := by
  rw [← List.signVariations_map_of_sign_eq_neg Left.sign_neg l]
  refine list_signVariations_eq_zero_of_pos fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact neg_pos.mpr (hl x hx)

/-- A polynomial with all coefficients nonnegative has zero sign variations. -/
lemma signVariations_eq_zero_of_forall_coeff_nonneg {P : Polynomial ℝ}
    (hP : ∀ i, 0 ≤ P.coeff i) : P.signVariations = 0 := by
  by_cases hpz : P = 0
  · simp [hpz]
  · rw [signVariations, ← List.signVariations_filter_ne_zero]
    refine list_signVariations_eq_zero_of_pos fun x hx ↦ ?_
    have hx_mem : x ∈ P.coeffList := (List.mem_filter.mp hx).1
    have hx_ne : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
    rw [coeffList_of_ne_zero hpz] at hx_mem
    rcases List.mem_map.mp hx_mem with ⟨i, _, rfl⟩
    exact lt_of_le_of_ne (hP i) hx_ne.symm

private lemma forall_coeff_nonneg_mul {A B : Polynomial ℝ}
    (hA : ∀ i, 0 ≤ A.coeff i) (hB : ∀ i, 0 ≤ B.coeff i) :
    ∀ i, 0 ≤ (A * B).coeff i := fun i ↦ by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hA _) (hB _)

private lemma forall_coeff_nonneg_pow {A : Polynomial ℝ} (hA : ∀ i, 0 ≤ A.coeff i) :
    ∀ m i, 0 ≤ (A ^ m).coeff i
  | 0, i => by rw [pow_zero]; rcases i with _ | i <;> simp [coeff_one]
  | m + 1, i => by
    rw [pow_succ]
    exact forall_coeff_nonneg_mul (forall_coeff_nonneg_pow hA m) hA i

private lemma forall_coeff_nonneg_C_add_C_mul_X {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ i, 0 ≤ (C u + C v * X).coeff i
  | 0 => by simp [hu]
  | 1 => by simp [hv]
  | _ + 2 => by simp

private lemma signVariations_C_add_C_mul_X_mul_eq_zero {u v : ℝ} {W : Polynomial ℝ}
    (huv : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0)) (hW : ∀ i, 0 ≤ W.coeff i) :
    ((C u + C v * X) * W).signVariations = 0 := by
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact signVariations_eq_zero_of_forall_coeff_nonneg
      (forall_coeff_nonneg_mul (forall_coeff_nonneg_C_add_C_mul_X hu hv) hW)
  · rw [← signVariations_neg,
      show -((C u + C v * X) * W) = (C (-u) + C (-v) * X) * W by simp only [map_neg]; ring]
    exact signVariations_eq_zero_of_forall_coeff_nonneg
      (forall_coeff_nonneg_mul
        (forall_coeff_nonneg_C_add_C_mul_X (neg_nonneg.mpr hu) (neg_nonneg.mpr hv)) hW)

private lemma list_signVariations_eq_one_of_filtered :
    ∀ {m : List ℝ}, (∀ x ∈ m, x ≠ 0) → m.Pairwise (fun x y ↦ x < 0 → y < 0) →
      (∃ x ∈ m, 0 < x) → (∃ y ∈ m, y < 0) → m.signVariations = 1
  | [], _, _, ⟨_, hx, _⟩, _ => by simp at hx
  | a :: t, hne, hpw, hpos, hneg => by
    have ha0 : a ≠ 0 := hne a (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have ha_pos : 0 < a := by
      rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · rcases hpos with ⟨x, hx, hx_pos⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · linarith
        · exact absurd (hpw_cons.1 x hxt ha_neg) (not_lt.mpr hx_pos.le)
      · exact ha_pos
    rcases hneg with ⟨y, hy, hy_neg⟩
    have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left (by linarith)
    rcases t with _ | ⟨b, t'⟩
    · simp at hyt
    · have hb0 : b ≠ 0 := hne b (by simp)
      rw [List.signVariations_cons_cons_of_ne_zero t' ha0 hb0]
      rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
      · have hall_neg : ∀ z ∈ b :: t', z < 0 := fun z hz ↦
          (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hb_neg)
            (fun h ↦ (List.pairwise_cons.mp hpw_cons.2).1 z h hb_neg)
        rw [list_signVariations_eq_zero_of_neg hall_neg]
        simp [sign_pos ha_pos, sign_neg hb_neg]
      · rw [list_signVariations_eq_one_of_filtered (fun x hx ↦ hne x (by simp [hx])) hpw_cons.2
          ⟨b, by simp, hb_pos⟩ ⟨y, hyt, hy_neg⟩]
        simp [sign_pos ha_pos, sign_pos hb_pos]

private lemma list_signVariations_eq_one {l : List ℝ}
    (hpw : l.Pairwise (fun x y ↦ x ≤ 0 → y < 0))
    (hpos : ∃ x ∈ l, 0 < x) (hneg : ∃ y ∈ l, y < 0) :
    l.signVariations = 1 := by
  rw [← List.signVariations_filter_ne_zero]
  refine list_signVariations_eq_one_of_filtered
    (fun x hx ↦ by simpa using (List.mem_filter.mp hx).2)
    ((List.Pairwise.filter _ hpw).imp fun {x y} hxy hx ↦ hxy hx.le) ?_ ?_
  · rcases hpos with ⟨x, hx, hx_pos⟩
    exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [hx_pos.ne']⟩, hx_pos⟩
  · rcases hneg with ⟨y, hy, hy_neg⟩
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simp [hy_neg.ne]⟩, hy_neg⟩

private lemma signVariations_C_add_C_mul_X_mul_eq_one {W : Polynomial ℝ} {d : ℕ}
    {u v : ℝ} (hu : u < 0) (hv : 0 < v)
    (hW_pos : ∀ m ≤ d, 0 < W.coeff m) (hW_zero : ∀ m, d < m → W.coeff m = 0)
    (hW_lc : ∀ m, 1 ≤ m → m + 1 ≤ d → W.coeff (m - 1) * W.coeff (m + 1) < (W.coeff m) ^ 2) :
    ((C u + C v * X) * W).signVariations = 1 := by
  set V : Polynomial ℝ := (C u + C v * X) * W
  have hc0 : V.coeff 0 = u * W.coeff 0 := by simp [V, add_mul, mul_assoc]
  have hcs : ∀ m : ℕ, V.coeff (m + 1) = u * W.coeff (m + 1) + v * W.coeff m := fun m ↦ by
    simp only [V, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  have hV0 : V.coeff 0 < 0 := hc0 ▸ mul_neg_of_neg_of_pos hu (hW_pos 0 (Nat.zero_le d))
  have hVd1 : 0 < V.coeff (d + 1) := by
    rw [hcs d, hW_zero (d + 1) (Nat.lt_succ_self d), mul_zero, zero_add]
    exact mul_pos hv (hW_pos d le_rfl)
  have hVne : V ≠ 0 := fun h ↦ by have : V.coeff (d + 1) = 0 := (by simp [h]); linarith
  have hV_above : ∀ m, d + 1 < m → V.coeff m = 0 := fun m hm ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [hcs k, hW_zero (k + 1) (by omega), hW_zero k (by omega)]; ring
  have hV_deg : V.natDegree = d + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hV_above) hVd1.ne'
  have hstep : ∀ m, 1 ≤ m → m ≤ d + 1 → V.coeff m ≤ 0 → V.coeff (m - 1) < 0 := by
    intro m hm1 hm2 hVm
    rcases eq_or_lt_of_le hm2 with rfl | hm_le
    · linarith
    · rcases eq_or_lt_of_le hm1 with rfl | hm2_ge
      · simpa using hV0
      · have hW_m1 : 0 < W.coeff (m - 1) := hW_pos (m - 1) (by omega)
        have hlc' : W.coeff (m - 2) * W.coeff m < (W.coeff (m - 1)) ^ 2 := by
          simpa [show (m - 1) + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] using
            hW_lc (m - 1) (by omega) (by omega)
        have h1 : V.coeff m = u * W.coeff m + v * W.coeff (m - 1) := by
          simpa [show (m - 1) + 1 = m by omega] using hcs (m - 1)
        have h2 : V.coeff (m - 1) = u * W.coeff (m - 1) + v * W.coeff (m - 2) := by
          simpa [show (m - 2) + 1 = m - 1 by omega] using hcs (m - 2)
        have hprod : V.coeff (m - 1) * W.coeff m < V.coeff m * W.coeff (m - 1) := by
          rw [h1, h2]; nlinarith [hlc', hv]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hVm hW_m1.le,
          hW_pos m (Nat.lt_succ_iff.mp hm_le)]
  have hmon : ∀ b a, a < b → b ≤ d + 1 → V.coeff b ≤ 0 → V.coeff a < 0 := by
    intro b; induction b with
    | zero => intro a ha; omega
    | succ k ih =>
      intro a ha hk hVk1
      have hVk : V.coeff k < 0 := hstep (k + 1) (by omega) hk hVk1
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha_lt | rfl
      · exact ih a ha_lt (by omega) hVk.le
      · exact hVk
  rw [signVariations, coeffList_of_ne_zero hVne, hV_deg]
  refine list_signVariations_eq_one ?_
    ⟨V.coeff (d + 1), List.mem_map.mpr ⟨d + 1, by simp, rfl⟩, hVd1⟩
    ⟨V.coeff 0, List.mem_map.mpr ⟨0, by simp, rfl⟩, hV0⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hVi
  simp only [List.length_map, List.length_reverse, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    at hVi ⊢
  exact hmon (d + 1 - i) (d + 1 - j) (by omega) (by omega)
    (by simpa [Nat.add_sub_cancel] using hVi)

end SignHelpers

/-! ### 3. Perturbation Bounds for `vincentTransform` -/

section Perturbation

private lemma choose_sub_le_choose (d m : ℕ) :
    ∀ k : ℕ, k ≤ m → m ≤ d → (d - k).choose (m - k) ≤ d.choose m
  | 0, _, _ => by simp
  | k + 1, hkm, hmd => by
    have ih := choose_sub_le_choose d m k (by omega) hmd
    have hstep : (d - (k + 1)).choose (m - (k + 1)) ≤ (d - k).choose (m - k) := by
      rw [show d - k = (d - (k + 1)) + 1 by omega,
        show m - k = (m - (k + 1)) + 1 by omega, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    exact hstep.trans ih

private lemma binomial_log_concavity_bound {d m : ℕ} {ε : ℝ}
    (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (8 * ((d : ℝ) + 1))⁻¹) :
    (1 + ε) ^ 2 * ((d.choose (m - 1) : ℝ) * (d.choose (m + 1) : ℝ)) <
      (1 - ε) ^ 2 * (d.choose m : ℝ) ^ 2 := by
  have hm_le : m ≤ d := by omega
  have h1 : d.choose m * m = d.choose (m - 1) * (d + 1 - m) := by
    simpa [show (m - 1) + 1 = m by omega, show d - (m - 1) = d + 1 - m by omega] using
      Nat.choose_succ_right_eq d (m - 1)
  have h2 : d.choose (m + 1) * (m + 1) = d.choose m * (d - m) := Nat.choose_succ_right_eq d m
  set A : ℝ := (m : ℝ) * ((d - m : ℕ) : ℝ)
  set den : ℝ := ((d + 1 - m : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
  have hcast : den * ((d.choose (m - 1) : ℝ) * (d.choose (m + 1) : ℝ)) =
      A * (d.choose m : ℝ) ^ 2 := by
    dsimp only [A, den]
    exact_mod_cast (show ((d + 1 - m) * (m + 1)) * (d.choose (m - 1) * d.choose (m + 1)) =
        (m * (d - m)) * (d.choose m) ^ 2 by
      calc ((d + 1 - m) * (m + 1)) * (d.choose (m - 1) * d.choose (m + 1))
          = (d.choose (m - 1) * (d + 1 - m)) * (d.choose (m + 1) * (m + 1)) := by ring
        _ = (d.choose m * m) * (d.choose m * (d - m)) := by rw [h1, h2]
        _ = (m * (d - m)) * (d.choose m) ^ 2 := by ring)
  have hdiff : A + ((d : ℝ) + 1) = den := by
    dsimp only [A, den]
    exact_mod_cast (show m * (d - m) + (d + 1) = (d + 1 - m) * (m + 1) by
      zify [hm_le, show m ≤ d + 1 by omega]; ring)
  have hden_pos : 0 < den := by dsimp only [den]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hdm_pos : (0 : ℝ) < (d.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le
  have hε_bound : ε * ((d : ℝ) + 1) ≤ 1 / 8 := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc ε * ((d : ℝ) + 1) ≤ (8 * ((d : ℝ) + 1))⁻¹ * ((d : ℝ) + 1) := by gcongr
      _ = 1 / 8 := by field_simp [hd1.ne']
  have hε_le_eighth : ε ≤ 1 / 8 := by nlinarith [show (0 : ℝ) ≤ d by positivity]
  have hprod_le : A ≤ (d : ℝ) ^ 2 := by
    have hm_r : (m : ℝ) ≤ d := by exact_mod_cast hm_le
    have hdm_r : ((d - m : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d m
    nlinarith [show (0 : ℝ) ≤ m by positivity, show (0 : ℝ) ≤ (d - m : ℕ) by positivity]
  have hcore : (1 + ε) ^ 2 * A < (1 - ε) ^ 2 * den := by
    rw [← hdiff]
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have h4ε : 4 * ε * A ≤ 4 * ε * (d : ℝ) ^ 2 := by nlinarith [hprod_le]
    have h4εd : 4 * ε * (d : ℝ) ^ 2 ≤ (d : ℝ) / 2 := by
      have : ε * (d : ℝ) ≤ 1 / 8 := by nlinarith
      nlinarith
    have h1mε : (3 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
    nlinarith
  refine lt_of_mul_lt_mul_left (a := den) ?_ hden_pos.le
  calc den * ((1 + ε) ^ 2 * ((d.choose (m - 1) : ℝ) * (d.choose (m + 1) : ℝ)))
      = (1 + ε) ^ 2 * (den * ((d.choose (m - 1) : ℝ) * (d.choose (m + 1) : ℝ))) := by ring
    _ = (1 + ε) ^ 2 * A * (d.choose m : ℝ) ^ 2 := by rw [hcast]; ring
    _ < (1 - ε) ^ 2 * den * (d.choose m : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hcore (sq_pos_of_pos hdm_pos)
    _ = den * ((1 - ε) ^ 2 * (d.choose m : ℝ) ^ 2) := by ring

private lemma vincentTransform_coeff_bounds {Q : Polynomial ℝ} {B : ℝ} (hB : 0 ≤ B)
    {a b : ℝ} (ha : Q.eval a ≠ 0)
    (hbound : ∀ k ∈ Finset.Icc 1 Q.natDegree, |(Q.taylor a).coeff k| ≤ B * |Q.eval a|)
    (hab : a < b)
    (hδ : b - a < (8 * ((Q.natDegree : ℝ) + 1) * ((Q.natDegree : ℝ) * B + 1))⁻¹) :
    let d := Q.natDegree
    let W := if 0 < Q.eval a then vincentTransform Q a b else -vincentTransform Q a b
    (∀ m ≤ d, 0 < W.coeff m) ∧
      (∀ m, d < m → W.coeff m = 0) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ d → W.coeff (m - 1) * W.coeff (m + 1) < (W.coeff m) ^ 2) := by
  intro d W
  set ε : ℝ := (8 * ((d : ℝ) + 1))⁻¹
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hh0 : 0 < b - a := sub_pos.mpr hab
  have hh1 : b - a < 1 := hδ.trans_le (inv_le_one_of_one_le₀ (by
    have hqn : (0 : ℝ) ≤ (Q.natDegree : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hqn hB]))
  have hdb_lt : (d : ℝ) * B * (b - a) < ε := by
    have h1 : (d : ℝ) * B * (b - a) ≤ ((d : ℝ) * B + 1) * (b - a) := by nlinarith
    have h2 : ((d : ℝ) * B + 1) * (b - a) <
        ((d : ℝ) * B + 1) * (8 * ((d : ℝ) + 1) * ((d : ℝ) * B + 1))⁻¹ := by gcongr
    have h3 : ((d : ℝ) * B + 1) * (8 * ((d : ℝ) + 1) * ((d : ℝ) * B + 1))⁻¹ = ε := by
      dsimp only [ε]; field_simp [show (d : ℝ) * B + 1 ≠ 0 by positivity,
        show (d : ℝ) + 1 ≠ 0 by positivity]
    linarith
  have herr : ∀ m ≤ d,
      |W.coeff m - |Q.eval a| * (d.choose m : ℝ)| ≤ ε * (d.choose m : ℝ) * |Q.eval a| := by
    intro m hm
    have hcoeff_m : (vincentTransform Q a b).coeff m - Q.eval a * (d.choose m : ℝ) =
        ∑ k ∈ Finset.range m, (Q.taylor a).coeff (k + 1) * (b - a) ^ (k + 1) *
          ((d - (k + 1)).choose (m - (k + 1)) : ℝ) := by
      rw [coeff_vincentTransform Q a b hm, Finset.sum_range_succ']; simp [taylor_coeff_zero, d]
    have habs_diff : |W.coeff m - |Q.eval a| * (d.choose m : ℝ)| =
        |(vincentTransform Q a b).coeff m - Q.eval a * (d.choose m : ℝ)| := by
      dsimp only [W]; split_ifs with hpos
      · rw [abs_of_pos hpos]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) ha), coeff_neg, ← abs_neg]; congr 1; ring
    rw [habs_diff, hcoeff_m]
    calc |∑ k ∈ Finset.range m, (Q.taylor a).coeff (k + 1) * (b - a) ^ (k + 1) *
            ((d - (k + 1)).choose (m - (k + 1)) : ℝ)|
        ≤ ∑ k ∈ Finset.range m, |(Q.taylor a).coeff (k + 1) * (b - a) ^ (k + 1) *
            ((d - (k + 1)).choose (m - (k + 1)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, B * |Q.eval a| * (b - a) * (d.choose m : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          have hb2 : |(b - a) ^ (k + 1)| ≤ b - a := by
            rw [abs_of_pos (pow_pos hh0 _), pow_succ']
            nlinarith [pow_le_one₀ hh0.le hh1.le (n := k)]
          have hb3 : |((d - (k + 1)).choose (m - (k + 1)) : ℝ)| ≤ (d.choose m : ℝ) := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast choose_sub_le_choose d m (k + 1) (by omega) hm
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hbound (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            hb2 (abs_nonneg _) (by positivity)) hb3 (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * (B * |Q.eval a| * (b - a) * (d.choose m : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε * (d.choose m : ℝ) * |Q.eval a| := by
          have hm_le_d : (m : ℝ) ≤ d := by exact_mod_cast hm
          have h0 : 0 ≤ B * |Q.eval a| * (b - a) * (d.choose m : ℝ) := by positivity
          have h1 : 0 ≤ (d.choose m : ℝ) * |Q.eval a| := by positivity
          nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hε_lt1 : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hW_pos : ∀ m ≤ d, 0 < W.coeff m := fun m hm ↦ by
    have hch : (0 : ℝ) < (d.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
    have hQa : 0 < |Q.eval a| := abs_pos.mpr ha
    have : 0 < 1 - ε := by linarith
    linarith [(abs_le.mp (herr m hm)).1,
      show 0 < (1 - ε) * (d.choose m : ℝ) * |Q.eval a| by positivity]
  refine ⟨hW_pos, fun m hm ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
  · have hdeg := lt_of_le_of_lt (natDegree_vincentTransform_le Q a b) hm
    dsimp only [W]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hdeg
    · rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hdeg, neg_zero]
  · have hw_m : (1 - ε) * (d.choose m : ℝ) * |Q.eval a| ≤ W.coeff m := by
      linarith [(abs_le.mp (herr m (by omega))).1]
    have hw_m1 : W.coeff (m - 1) ≤ (1 + ε) * (d.choose (m - 1) : ℝ) * |Q.eval a| := by
      linarith [(abs_le.mp (herr (m - 1) (by omega))).2]
    have hw_m2 : W.coeff (m + 1) ≤ (1 + ε) * (d.choose (m + 1) : ℝ) * |Q.eval a| := by
      linarith [(abs_le.mp (herr (m + 1) hm2)).2]
    have hstep1 : W.coeff (m - 1) * W.coeff (m + 1) ≤
        (1 + ε) ^ 2 * ((d.choose (m - 1) : ℝ) * (d.choose (m + 1) : ℝ)) * |Q.eval a| ^ 2 := by
      nlinarith [mul_le_mul hw_m1 hw_m2 (hW_pos (m + 1) hm2).le (by positivity)]
    have hstep2 := mul_lt_mul_of_pos_right (binomial_log_concavity_bound hm1 hm2 hε0 le_rfl)
      (sq_pos_of_pos (abs_pos.mpr ha))
    have hstep3 : (1 - ε) ^ 2 * (d.choose m : ℝ) ^ 2 * |Q.eval a| ^ 2 ≤ (W.coeff m) ^ 2 := by
      have h1ε : 0 ≤ 1 - ε := by linarith
      have hw_nn : 0 ≤ W.coeff m := (hW_pos m (by omega)).le
      nlinarith [sq_le_sq' (by nlinarith [show 0 ≤ (d.choose m : ℝ) * |Q.eval a| by positivity])
        hw_m]
    linarith

private lemma exists_taylor_bound_on_compact {Q : Polynomial ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hQ : ∀ x ∈ K, Q.eval x ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, ∀ k ∈ Finset.Icc 1 Q.natDegree, |(Q.taylor x).coeff k| ≤ B * |Q.eval x| := by
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne Q.continuous.abs.continuousOn
    have hc_pos : 0 < |Q.eval x₀| := abs_pos.mpr (hQ x₀ hx₀)
    have hmax : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |(Q.hasseDeriv k).eval x| ≤ M := fun k ↦ by
      obtain ⟨xk, _, hxk⟩ := hK.exists_isMaxOn hKne (Q.hasseDeriv k).continuous.abs.continuousOn
      exact ⟨|(Q.hasseDeriv k).eval xk|, abs_nonneg _, fun x hx ↦ hxk hx⟩
    choose M hM0 hM using hmax
    set S_sum : ℝ := ∑ k ∈ Finset.Icc 1 Q.natDegree, M k
    have hS0 : 0 ≤ S_sum := Finset.sum_nonneg fun k _ ↦ hM0 k
    refine ⟨S_sum / |Q.eval x₀|, div_nonneg hS0 hc_pos.le, fun x hx k hk ↦ ?_⟩
    rw [taylor_coeff]
    have hBc : (S_sum / |Q.eval x₀|) * |Q.eval x₀| = S_sum := by field_simp [hc_pos.ne']
    exact (((hM k x hx).trans (Finset.single_le_sum (fun j _ ↦ hM0 j) hk)).trans_eq
      hBc.symm).trans (mul_le_mul_of_nonneg_left (hmin hx) (div_nonneg hS0 hc_pos.le))
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx ↦ by simp [hKne] at hx⟩

private lemma exists_local_delta_near_root {p : Polynomial ℝ} (hp : p ≠ 0)
    (S : Finset ℝ) {r : ℝ} (_hrS : r ∈ S) (hr : p.IsRoot r) (hdr : ¬ p.derivative.IsRoot r) :
    ∃ η > 0, ∃ δ > 0, (∀ r' ∈ S, r' ≠ r → η ≤ |r' - r|) ∧
      ∀ a b : ℝ, a ∈ Set.Ioo (r - η / 2) (r + η / 2) → a < b → b - a < δ →
        (vincentTransform p a b).signVariations = (if a < r ∧ r < b then 1 else 0) ∧
        ∀ r' ∈ S, r' ≠ r → ¬ (a < r' ∧ r' < b) := by
  obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hr
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hp)
  have hqr : q.eval r ≠ 0 := by
    have hd : p.derivative.eval r = q.eval r := by
      simpa [derivative_mul] using
        congr_arg (fun f : Polynomial ℝ ↦ f.eval r) (congr_arg derivative hpq)
    rwa [← hd]
  obtain ⟨ε₁, hε₁, hne1⟩ := Metric.eventually_nhds_iff.mp (q.continuousAt.eventually_ne hqr)
  obtain ⟨ε₂, hε₂, hsep⟩ : ∃ ε₂ > 0, ∀ r' ∈ S, r' ≠ r → ε₂ ≤ |r' - r| := by
    by_cases hne : (S.erase r).Nonempty
    · refine ⟨(S.erase r).inf' hne (fun r' ↦ |r' - r|), (Finset.lt_inf'_iff hne).mpr fun r' hr' ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr')), fun r' hr' hne' ↦
        Finset.inf'_le (fun r' ↦ |r' - r|) (Finset.mem_erase.mpr ⟨hne', hr'⟩)⟩
    · exact ⟨1, one_pos, fun r' hr' hne' ↦ absurd ⟨r', Finset.mem_erase.mpr ⟨hne', hr'⟩⟩ hne⟩
  set η : ℝ := min (ε₁ / 2) ε₂
  have hη : 0 < η := lt_min (half_pos hε₁) hε₂
  have hK : ∀ x ∈ Set.Icc (r - η) (r + η), q.eval x ≠ 0 := fun x hx ↦ hne1 (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, min_le_left (ε₁ / 2) ε₂, hε₁],
      by linarith [hx.2, min_le_left (ε₁ / 2) ε₂, hε₁]⟩)
  obtain ⟨B, hB, hbound⟩ := exists_taylor_bound_on_compact isCompact_Icc hK
  set δ : ℝ := min (η / 2) (8 * ((q.natDegree : ℝ) + 1) * ((q.natDegree : ℝ) * B + 1))⁻¹
  refine ⟨η, hη, δ, lt_min (half_pos hη) (by positivity),
    fun r' hr' hne' ↦ (min_le_right _ _).trans (hsep r' hr' hne'), fun a b ha hab hba ↦ ?_⟩
  have haK : a ∈ Set.Icc (r - η) (r + η) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hW := vincentTransform_coeff_bounds hB (hK a haK) (hbound a haK) hab
    (hba.trans_le (min_le_right _ _))
  set W := if 0 < q.eval a then vincentTransform q a b else -vincentTransform q a b
  have hV_eq : vincentTransform p a b = (C (a - r) + C (b - r) * X) * vincentTransform q a b := by
    rw [hpq, vincentTransform_mul (X_sub_C_ne_zero r) hq0, vincentTransform_X_sub_C]
  have hW_nn : ∀ i, 0 ≤ W.coeff i := fun i ↦
    (le_or_gt i q.natDegree).elim (fun hi ↦ (hW.1 i hi).le) (fun hi ↦ (hW.2.1 i hi).symm.le)
  have hsign : (vincentTransform p a b).signVariations = if a < r ∧ r < b then 1 else 0 := by
    rw [show (vincentTransform p a b).signVariations =
        ((C (a - r) + C (b - r) * X) * W).signVariations by
      dsimp only [W]; split_ifs
      · rw [hV_eq]
      · rw [hV_eq, ← signVariations_neg]; congr 1; ring]
    split_ifs with hr_mem
    · exact signVariations_C_add_C_mul_X_mul_eq_one (sub_neg.mpr hr_mem.1)
        (sub_pos.mpr hr_mem.2) hW.1 hW.2.1 hW.2.2
    · refine signVariations_C_add_C_mul_X_mul_eq_zero ?_ hW_nn
      rcases not_and_or.mp hr_mem with hle | hge
      · exact Or.inl ⟨sub_nonneg.mpr (not_lt.mp hle), by linarith [not_lt.mp hle]⟩
      · exact Or.inr ⟨by linarith [not_lt.mp hge], sub_nonpos.mpr (not_lt.mp hge)⟩
  refine ⟨hsign, fun r' hr' hne' hr'_mem ↦ ?_⟩
  have hsep' : η ≤ |r' - r| := (min_le_right _ _).trans (hsep r' hr' hne')
  have hba_η : b - a < η / 2 := hba.trans_le (min_le_left _ _)
  have hdist : |r' - r| ≤ |r' - a| + |a - r| := by
    simpa [sub_add_sub_cancel] using abs_add_le (r' - a) (a - r)
  have hr'a : |r' - a| < η / 2 := by
    rw [abs_of_pos (sub_pos.mpr hr'_mem.1)]; linarith [hr'_mem.2, hba_η]
  have har : |a - r| < η / 2 := abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  linarith

private lemma exists_taylor_bound_outside {R : Polynomial ℝ} (hR : R ≠ 0) (hR0 : R.eval 0 ≠ 0)
    (S : Finset ℝ) (hS : ∀ r : ℝ, 0 < r → R.IsRoot r → r ∈ S) (η : ℝ → ℝ)
    (hη : ∀ r ∈ S, 0 < η r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → (∀ r ∈ S, η r / 2 ≤ |x - r|) →
      R.eval x ≠ 0 ∧ ∀ k ∈ Finset.Icc 1 R.natDegree, |(R.taylor x).coeff k| ≤ B * |R.eval x| := by
  set K₀ : Set ℝ := Set.Ici (0 : ℝ) ∩ ⋂ r ∈ S, {x : ℝ | η r / 2 ≤ |x - r|}
  have hmem_K₀ : ∀ x, x ∈ K₀ ↔ 0 ≤ x ∧ ∀ r ∈ S, η r / 2 ≤ |x - r| := fun x ↦ by simp [K₀]
  have hK₀_nz : ∀ x ∈ K₀, R.eval x ≠ 0 := fun x hx hxR ↦ by
    rcases (hmem_K₀ x).mp hx with ⟨hx0, hxd⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact hR0 hxR
    · have hxS := hS x hx_pos hxR
      have := hxd x hxS; simp only [sub_self, abs_zero] at this; linarith [hη x hxS]
  have hK₀_closed : IsClosed K₀ :=
    isClosed_Ici.inter (isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  by_cases hdeg : R.natDegree = 0
  · exact ⟨0, le_rfl, fun x hx0 hxd ↦ ⟨hK₀_nz x ((hmem_K₀ x).mpr ⟨hx0, hxd⟩),
      fun k hk ↦ by simp [hdeg] at hk⟩⟩
  · have hev1 : ∀ᶠ x in atTop, R.eval x ≠ 0 := eventually_atTop_not_isRoot hR
    have hev2 : ∀ᶠ x in atTop,
        ∀ k ∈ Finset.Icc 1 R.natDegree, |(R.hasseDeriv k).eval x / R.eval x| ≤ 1 := by
      refine (Filter.eventually_all_finset _).mpr fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hdeg_lt : (R.hasseDeriv k).degree < R.degree := by
        by_cases hzk : R.hasseDeriv k = 0
        · rw [hzk, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hR)
        · rw [degree_eq_natDegree hzk, degree_eq_natDegree hR]
          exact_mod_cast lt_of_le_of_lt (natDegree_hasseDeriv_le R k) (by omega)
      have hlim := (div_tendsto_atTop_zero_of_degree_lt hdeg_lt).abs
      rw [abs_zero] at hlim
      exact hlim.eventually (ge_mem_nhds one_pos)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    set M : ℝ := max 0 M₀
    obtain ⟨B₁, _, hbound_K⟩ := exists_taylor_bound_on_compact
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hK₀_closed) Set.inter_subset_left)
      fun x hx ↦ hK₀_nz x hx.2
    refine ⟨max 1 B₁, by positivity, fun x hx0 hxd ↦ ⟨hK₀_nz x ((hmem_K₀ x).mpr ⟨hx0, hxd⟩),
      fun k hk ↦ ?_⟩⟩
    rcases le_or_gt x M with hxM | hMx
    · exact (hbound_K x ⟨⟨hx0, hxM⟩, (hmem_K₀ x).mpr ⟨hx0, hxd⟩⟩ k hk).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 B₁) (abs_nonneg _))
    · obtain ⟨hRx, hdiv⟩ := hM₀ x ((le_max_right 0 M₀).trans hMx.le)
      rw [taylor_coeff]
      have h1 : |(R.hasseDeriv k).eval x| ≤ 1 * |R.eval x| := by
        rw [one_mul]; exact (div_le_one (abs_pos.mpr hRx)).mp (by simpa [abs_div] using hdiv k hk)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left 1 B₁) (abs_nonneg _))

private lemma exists_forall_finset_pos {α : Type*} (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ x ∈ S, ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → P x d₂ → P x d₁)
    (hex : ∀ x ∈ S, ∃ δ > 0, P x δ) : ∃ Δ > 0, ∀ x ∈ S, P x Δ := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x s _ ih =>
    obtain ⟨Δ₁, hΔ₁, hs⟩ := ih (fun y hy ↦ hmono y (Finset.mem_insert_of_mem hy))
      (fun y hy ↦ hex y (Finset.mem_insert_of_mem hy))
    obtain ⟨δ₂, hδ₂, haP⟩ := hex x (Finset.mem_insert_self x s)
    refine ⟨min Δ₁ δ₂, lt_min hΔ₁ hδ₂, fun y hy ↦ (Finset.mem_insert.mp hy).elim
      (fun heq ↦ heq ▸ hmono x (Finset.mem_insert_self x s) _ δ₂ (lt_min hΔ₁ hδ₂)
        (min_le_right _ _) haP)
      (fun hys ↦ hmono y (Finset.mem_insert_of_mem hys) _ Δ₁ (lt_min hΔ₁ hδ₂)
        (min_le_left _ _) (hs y hys))⟩

end Perturbation

/-! ### 4. Repaired Vincent's Theorem -/

section MainTheorem

/-- **Repaired Vincent's theorem**: for any nonzero real polynomial `p` whose positive roots are
simple (`∀ r > 0, p.IsRoot r → p.derivative.IsRoot r → False`), there exists `δ > 0` such that
for every `0 < a < b` with `b - a < δ`, `(vincentTransform p a b).signVariations` is `0` or `1`,
equals `1` if and only if `p` has a root in `Set.Ioo a b`, and equals the number of roots of `p`
in `Set.Ioo a b`. -/
theorem vincent_exists_delta {p : Polynomial ℝ} (hp : p ≠ 0)
    (hsimple : ∀ r : ℝ, 0 < r → p.IsRoot r → p.derivative.IsRoot r → False) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, 0 < a → a < b → b - a < δ →
        ((vincentTransform p a b).signVariations = 0 ∨
            (vincentTransform p a b).signVariations = 1) ∧
          ((vincentTransform p a b).signVariations = 1 ↔ ∃ r ∈ Set.Ioo a b, p.IsRoot r) ∧
          (vincentTransform p a b).signVariations = p.roots.countP (fun r ↦ a < r ∧ r < b) := by
  classical
  set m : ℕ := p.rootMultiplicity 0
  obtain ⟨R, hpR, hnot_dvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hpR' : p = X ^ m * R := by simpa [m, C_0, sub_zero] using hpR
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hpR' ▸ hp)
  have hReval0 : R.eval 0 ≠ 0 := fun h0 ↦ hnot_dvd (by
    simpa [C_0, sub_zero] using dvd_iff_isRoot.mpr h0)
  set S : Finset ℝ := R.roots.toFinset.filter (0 < ·)
  have hS_iff : ∀ r : ℝ, r ∈ S ↔ 0 < r ∧ p.IsRoot r := fun r ↦ by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hR0]
    rw [and_comm]
    refine and_congr_right fun hr ↦ ?_
    rw [IsRoot.def, IsRoot.def, hpR', eval_mul, eval_pow, eval_X]
    simp [hr.ne']
  have hloc : ∀ r : ℝ, ∃ η > 0, ∃ δ > 0, r ∈ S →
      (∀ r' ∈ S, r' ≠ r → η ≤ |r' - r|) ∧
      ∀ a b : ℝ, a ∈ Set.Ioo (r - η / 2) (r + η / 2) → a < b → b - a < δ →
        (vincentTransform p a b).signVariations = (if a < r ∧ r < b then 1 else 0) ∧
        ∀ r' ∈ S, r' ≠ r → ¬ (a < r' ∧ r' < b) := fun r ↦ by
    by_cases hrS : r ∈ S
    · obtain ⟨hr0, hrp⟩ := (hS_iff r).mp hrS
      obtain ⟨η, hη, δ, hδ, hsep, hwin⟩ :=
        exists_local_delta_near_root hp S hrS hrp (hsimple r hr0 hrp)
      exact ⟨η, hη, δ, hδ, fun _ ↦ ⟨hsep, hwin⟩⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h ↦ absurd h hrS⟩
  choose η hη_pos δ_loc hδ_loc hloc_prop using hloc
  obtain ⟨Δ_roots, hΔ_roots, hΔ_prop⟩ :=
    exists_forall_finset_pos S (fun r d ↦ d ≤ η r / 2 ∧ d ≤ δ_loc r)
      (fun _ _ _ _ _ h12 ⟨h1, h2⟩ ↦ ⟨h12.trans h1, h12.trans h2⟩)
      (fun r _ ↦ ⟨min (η r / 2) (δ_loc r), lt_min (half_pos (hη_pos r)) (hδ_loc r),
        min_le_left _ _, min_le_right _ _⟩)
  obtain ⟨B, hB, hbound_out⟩ := exists_taylor_bound_outside hR0 hReval0 S
    (fun r hr hrR ↦ (hS_iff r).mpr ⟨hr, by rw [hpR', IsRoot.def, eval_mul, hrR, mul_zero]⟩)
    η (fun r _ ↦ hη_pos r)
  set δ_out : ℝ := (8 * ((R.natDegree : ℝ) + 1) * ((R.natDegree : ℝ) * B + 1))⁻¹
  refine ⟨min δ_out Δ_roots, lt_min (by positivity) hΔ_roots, fun a b ha hab hba ↦ ?_⟩
  have hba_out : b - a < δ_out := hba.trans_le (min_le_left _ _)
  have hba_roots : b - a < Δ_roots := hba.trans_le (min_le_right _ _)
  by_cases hnear : ∃ r ∈ S, a ∈ Set.Ioo (r - η r / 2) (r + η r / 2)
  · obtain ⟨r, hrS, ha_win⟩ := hnear
    obtain ⟨hr0, hr_root⟩ := (hS_iff r).mp hrS
    obtain ⟨hsv, hno_other⟩ :=
      (hloc_prop r hrS).2 a b ha_win hab (hba_roots.trans_le (hΔ_prop r hrS).2)
    have hcount1 : p.roots.count r = 1 := by
      obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hr_root
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hp)
      have hqr : ¬ q.IsRoot r := by
        have hd : p.derivative.eval r = q.eval r := by
          simpa [derivative_mul] using
            congr_arg (fun f : Polynomial ℝ ↦ f.eval r) (congr_arg derivative hpq)
        rw [IsRoot.def, ← hd]; exact hsimple r hr0 hr_root
      rw [hpq, roots_mul (hpq ▸ hp), Multiset.count_add, roots_X_sub_C,
        Multiset.count_singleton_self, Multiset.count_eq_zero.mpr ((mem_roots hq0).not.mpr hqr)]
    have hcount : p.roots.countP (fun x ↦ a < x ∧ x < b) =
        if a < r ∧ r < b then 1 else 0 := by
      split_ifs with hrmem
      · rw [← hcount1, Multiset.countP_eq_card_filter, Multiset.count_eq_card_filter_eq]
        congr 1; refine Multiset.filter_congr fun x hxmem ↦ ⟨fun hax ↦ by_contra fun hne ↦
          hno_other x ((hS_iff x).mpr ⟨ha.trans hax.1, isRoot_of_mem_roots hxmem⟩) (Ne.symm hne)
            hax, fun h ↦ h ▸ hrmem⟩
      · rw [Multiset.countP_eq_zero]
        exact fun x hxmem hax ↦ by_cases (fun hxr : x = r ↦ hrmem (hxr ▸ hax))
          (fun hne ↦ hno_other x ((hS_iff x).mpr ⟨ha.trans hax.1, isRoot_of_mem_roots hxmem⟩)
            hne hax)
    rw [hsv, hcount]
    split_ifs with hrmem
    · exact ⟨Or.inr rfl, ⟨fun _ ↦ ⟨r, hrmem, hr_root⟩, fun _ ↦ rfl⟩, rfl⟩
    · refine ⟨Or.inl rfl, ⟨fun h ↦ by simp at h, fun ⟨x, hx_mem, hx_root⟩ ↦ ?_⟩, rfl⟩
      exact by_cases (fun hxr : x = r ↦ hrmem (hxr ▸ hx_mem))
        (fun hne ↦ hno_other x ((hS_iff x).mpr ⟨ha.trans hx_mem.1, hx_root⟩) hne hx_mem)
  · push Not at hnear
    have hxd : ∀ r ∈ S, η r / 2 ≤ |a - r| := fun r hrS ↦ by
      have hnot := hnear r hrS
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hge
      · rw [abs_of_nonpos (by linarith [hη_pos r])]; linarith [hη_pos r]
      · rw [abs_of_nonneg (by linarith [hη_pos r])]; linarith [hη_pos r]
    obtain ⟨hRa, hbound_a⟩ := hbound_out a ha.le hxd
    have hW := vincentTransform_coeff_bounds hB hRa hbound_a hab hba_out
    set W := if 0 < R.eval a then vincentTransform R a b else -vincentTransform R a b
    have hp_trans : vincentTransform p a b = (C a + C b * X) ^ m * vincentTransform R a b := by
      rw [hpR', vincentTransform_mul (pow_ne_zero m X_ne_zero) hR0, vincentTransform_X_pow]
    have hW_nn : ∀ i, 0 ≤ W.coeff i := fun i ↦
      (le_or_gt i R.natDegree).elim (fun hi ↦ (hW.1 i hi).le) (fun hi ↦ (hW.2.1 i hi).symm.le)
    have hC_nn := forall_coeff_nonneg_pow
      (forall_coeff_nonneg_C_add_C_mul_X ha.le (ha.trans hab).le) m
    have hsv0 : (vincentTransform p a b).signVariations = 0 := by
      dsimp only [W] at hW_nn; split_ifs at hW_nn with hpos
      · rw [hp_trans]; exact signVariations_eq_zero_of_forall_coeff_nonneg
          (forall_coeff_nonneg_mul hC_nn hW_nn)
      · rw [hp_trans, ← signVariations_neg, show -((C a + C b * X) ^ m * vincentTransform R a b) =
            (C a + C b * X) ^ m * (-vincentTransform R a b) by ring]
        exact signVariations_eq_zero_of_forall_coeff_nonneg (forall_coeff_nonneg_mul hC_nn hW_nn)
    have hno_root : ∀ r ∈ Set.Ioo a b, ¬ p.IsRoot r := fun r hrIoo hr_root ↦ by
      have hrS : r ∈ S := (hS_iff r).mpr ⟨ha.trans hrIoo.1, hr_root⟩
      have hba_η : b - a < η r / 2 := hba_roots.trans_le (hΔ_prop r hrS).1
      exact not_lt.mpr (hxd r hrS)
        (by rw [abs_of_neg (sub_neg.mpr hrIoo.1)]; linarith [hrIoo.2, hba_η])
    have hcount0 : p.roots.countP (fun r ↦ a < r ∧ r < b) = 0 :=
      Multiset.countP_eq_zero.mpr fun r hr_mem hrIoo ↦
        hno_root r hrIoo (isRoot_of_mem_roots hr_mem)
    rw [hsv0, hcount0]
    exact ⟨Or.inl rfl,
      ⟨fun h ↦ by simp at h, fun ⟨r, hIoo, hroot⟩ ↦ False.elim (hno_root r hIoo hroot)⟩, rfl⟩

/-- Root-counting form of Vincent's theorem: for small positive intervals `(a, b)`, the sign
variations of `vincentTransform p a b` equal the exact number of roots of `p` in `(a, b)`. -/
theorem vincent_signVariations_eq_countP_roots {p : Polynomial ℝ} (hp : p ≠ 0)
    (hsimple : ∀ r : ℝ, 0 < r → p.IsRoot r → p.derivative.IsRoot r → False) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, 0 < a → a < b → b - a < δ →
        (vincentTransform p a b).signVariations = p.roots.countP (fun r ↦ a < r ∧ r < b) :=
  let ⟨δ, hδ, hmain⟩ := vincent_exists_delta hp hsimple
  ⟨δ, hδ, fun a b ha hab hba ↦ (hmain a b ha hab hba).2.2⟩

/-- Specialization of Vincent's theorem to `Squarefree` real polynomials. -/
theorem vincent_exists_delta_of_squarefree {p : Polynomial ℝ} (hsq : Squarefree p) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, 0 < a → a < b → b - a < δ →
        ((vincentTransform p a b).signVariations = 0 ∨
            (vincentTransform p a b).signVariations = 1) ∧
          ((vincentTransform p a b).signVariations = 1 ↔ ∃ r ∈ Set.Ioo a b, p.IsRoot r) ∧
          (vincentTransform p a b).signVariations = p.roots.countP (fun r ↦ a < r ∧ r < b) := by
  refine vincent_exists_delta hsq.ne_zero fun r _ hr hdr ↦ ?_
  obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hr
  have hq_root : q.IsRoot r := by
    have hd : p.derivative.eval r = q.eval r := by
      simpa [derivative_mul] using
        congr_arg (fun f : Polynomial ℝ ↦ f.eval r) (congr_arg derivative hpq)
    rwa [IsRoot.def, ← hd]
  obtain ⟨u, hqu⟩ := dvd_iff_isRoot.mpr hq_root
  exact (irreducible_X_sub_C r).not_isUnit (hsq (X - C r) ⟨u, by rw [hpq, hqu]; ring⟩)

/-- Rational-endpoint specialization of Vincent's theorem, matching the rational bisection
endpoints `a, b : ℚ` with `0 < a`, `a < b`, and `(b : ℝ) - a < δ`. -/
theorem vincent_exists_delta_rat {p : Polynomial ℝ} (hp : p ≠ 0)
    (hsimple : ∀ r : ℝ, 0 < r → p.IsRoot r → p.derivative.IsRoot r → False) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℚ, 0 < a → a < b → (b : ℝ) - a < δ →
        ((vincentTransform p a b).signVariations = 0 ∨
            (vincentTransform p a b).signVariations = 1) ∧
          ((vincentTransform p a b).signVariations = 1 ↔
            ∃ r ∈ Set.Ioo (a : ℝ) b, p.IsRoot r) ∧
          (vincentTransform p a b).signVariations =
            p.roots.countP (fun r ↦ (a : ℝ) < r ∧ r < b) :=
  let ⟨δ, hδ, hmain⟩ := vincent_exists_delta hp hsimple
  ⟨δ, hδ, fun a b ha hab hba ↦
    hmain (a : ℝ) (b : ℝ) (by exact_mod_cast ha) (by exact_mod_cast hab) hba⟩

end MainTheorem

/-! ### 5. Counterexamples to the Unguarded Statement -/

section Counterexamples

private lemma exists_rat_eps_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 * (ε : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / δ)
  refine ⟨1 / ((n : ℚ) + 4), by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℚ) ≤ n by positivity]), ?_⟩
  have hpos_n : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hn4 : (4 : ℝ) / δ < (n : ℝ) + 4 := by linarith
  rw [div_lt_iff₀ hδ] at hn4
  rw [show (2 : ℝ) * ((1 / ((n : ℚ) + 4) : ℚ) : ℝ) = 2 / ((n : ℝ) + 4) by push_cast; ring,
    div_lt_iff₀ hpos_n]
  linarith

/-- Counterexample showing that the simple-root (`Squarefree`) hypothesis cannot be dropped:
for `p = (X - C 1) ^ 2` and any `δ > 0`, choosing rational `0 < a < b` around `1` with
`|b - a| < δ` produces `signVariations = 2`. -/
theorem not_vincent_without_squarefree :
    ∀ δ : ℝ, 0 < δ →
      ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a < b ∧ |(b : ℝ) - a| < δ ∧
        (vincentTransform ((X - C 1) ^ 2) a b).signVariations = 2 := by
  intro δ hδ
  obtain ⟨ε, hε_pos, _, h2ε⟩ := exists_rat_eps_lt hδ
  refine ⟨1 - ε, 1 + ε, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [show ((1 + ε : ℚ) : ℝ) - ((1 - ε : ℚ) : ℝ) = 2 * (ε : ℝ) by push_cast; ring,
      abs_of_pos (by exact_mod_cast (by linarith : (0 : ℚ) < 2 * ε))]
    exact h2ε
  · have hvt : vincentTransform ((X - C 1) ^ 2) ((1 - ε : ℚ) : ℝ) ((1 + ε : ℚ) : ℝ) =
        C ((ε : ℝ) ^ 2) * (X ^ 2 - C 2 * X + 1) := by
      rw [sq, vincentTransform_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 1),
        vincentTransform_X_sub_C]
      push_cast; simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, map_pow, map_ofNat]
      ring
    rw [hvt, signVariations_C_mul _ (pow_ne_zero 2 (by exact_mod_cast hε_pos.ne'))]
    set Q : Polynomial ℝ := X ^ 2 - C 2 * X + 1
    have hQ : Q.coeff 2 = 1 ∧ Q.coeff 1 = -2 ∧ Q.coeff 0 = 1 ∧
        ∀ k, 2 < k → Q.coeff k = 0 := by
      simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_one]
      refine ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
      simp [show k ≠ 2 by omega, show k ≠ 1 by omega, show k ≠ 0 by omega]
    have hQ_ne : Q ≠ 0 := fun h ↦ by have : Q.coeff 2 = 0 := (by simp [h]); linarith [hQ.1]
    have hQ_deg : Q.natDegree = 2 :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hQ.2.2.2)
        (by linarith [hQ.1])
    rw [signVariations, coeffList_of_ne_zero hQ_ne, hQ_deg,
      show ((List.range 3).reverse.map Q.coeff) = [1, -2, 1] by
        simp [List.range_succ, hQ.1, hQ.2.1, hQ.2.2.1],
      List.signVariations_cons_cons_of_ne_zero [1] one_ne_zero (by norm_num),
      List.signVariations_cons_cons_of_ne_zero [] (by norm_num) one_ne_zero,
      List.signVariations_singleton]
    norm_num [sign_pos, sign_neg]

/-- Counterexample showing that the endpoint ordering `a < b` cannot be omitted: for
`p = X - C 1` and any `δ > 0`, choosing rational `0 < b < a` around `1` with `|b - a| < δ`
gives `signVariations = 1` while `Set.Ioo (a : ℝ) b` contains no root of `p`. -/
theorem not_vincent_without_lt :
    ∀ δ : ℝ, 0 < δ →
      ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ b < a ∧ |(b : ℝ) - a| < δ ∧
        (vincentTransform (X - C 1) a b).signVariations = 1 ∧
        ∀ r ∈ Set.Ioo (a : ℝ) b, ¬ (X - C (1 : ℝ)).IsRoot r := by
  intro δ hδ
  obtain ⟨ε, hε_pos, _, h2ε⟩ := exists_rat_eps_lt hδ
  refine ⟨1 + ε, 1 - ε, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [show ((1 - ε : ℚ) : ℝ) - ((1 + ε : ℚ) : ℝ) = -(2 * (ε : ℝ)) by push_cast; ring,
      abs_neg, abs_of_pos (by exact_mod_cast (by linarith : (0 : ℚ) < 2 * ε))]
    exact h2ε
  · rw [vincentTransform_X_sub_C]; push_cast
    simp only [add_sub_cancel_left, sub_sub_cancel_left]
    rw [← signVariations_neg]
    have hε_r : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
    simpa [map_neg, add_comm] using signVariations_C_add_C_mul_X_mul_eq_one (W := 1) (d := 0)
      (neg_neg_of_pos hε_r) hε_r (by simp) (fun m hm ↦ by simp [coeff_one, hm.ne'])
      (fun m hm1 hm2 ↦ by omega)
  · intro r hr _
    have hba_r : ((1 - ε : ℚ) : ℝ) < ((1 + ε : ℚ) : ℝ) := by
      exact_mod_cast (by linarith : 1 - ε < 1 + ε)
    linarith [hr.1, hr.2]

end Counterexamples

end Papers.arxiv_1809_05251
