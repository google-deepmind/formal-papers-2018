module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.Defs

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcript and Information Inequalities (Lemmas 5, 6, 7, 8)

This module proves the core transcript-level inequalities of Section 2.3 and Section 2.4 of
Thomas Watson's *Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- `infoContrib`: the per-transcript information contribution
  $\mathcal{I}(u, v, w) := u (v - w)^2 / (v + w)$ (with $0 / 0 = 0$).
- `lemma_7`: the four-variable transcript inequality (Lemma 7).
- `lemma_8`: the six-variable transcript inequality (Lemma 8).
- Rectangle factorization for `PrivateCoinProtocol`: `aliceLeafProb_nonneg`, `aliceLeafProb_le_one`,
  `bobLeafProb_nonneg`, `bobLeafProb_le_one`, `transcriptDist_apply_toReal`,
  `acceptProb_eq_sum_accepting`, and `one_sub_acceptProb_eq_sum_rejecting`.
- Binary Pinsker's inequality and `lemma_6_row` / `lemma_6_col` (Lemma 6).
- `lemma_5`: the $3 \times 3$ acceptance-probability bound in terms of $1 \times 2$ and $2 \times 1$
  rectangle mutual informations (Lemma 5).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Information contribution (§2.3) -/

/-- Per-transcript information contribution $\mathcal{I}(u, v, w) := u (v - w)^2 / (v + w)$,
using the convention $0 / 0 = 0$. -/
def infoContrib (u v w : ℝ) : ℝ :=
  u * (v - w) ^ 2 / (v + w)

lemma infoContrib_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ infoContrib u v w := by
  change 0 ≤ u * (v - w) ^ 2 / (v + w)
  positivity

lemma infoContrib_symm (u v w : ℝ) : infoContrib u v w = infoContrib u w v := by
  change u * (v - w) ^ 2 / (v + w) = u * (w - v) ^ 2 / (w + v)
  ring

@[simp]
lemma infoContrib_zero_left (v w : ℝ) : infoContrib 0 v w = 0 := by
  change 0 * (v - w) ^ 2 / (v + w) = 0
  simp

@[simp]
lemma infoContrib_self (u v : ℝ) : infoContrib u v v = 0 := by
  change u * (v - v) ^ 2 / (v + v) = 0
  simp

/-! ### Lemma 7 (§2.3–2.4) -/

private lemma lemma_7_main_small {q r s t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hqr : r < q) (hst : s < t) (hts : t ≤ 3 * s) :
    (q - r) * (t - s) ≤ 2 * (infoContrib q s t + infoContrib s q r) := by
  have hqr_pos : 0 < q + r := by linarith
  have hst_pos : 0 < s + t := by linarith
  set A : ℝ := infoContrib q s t
  set B : ℝ := infoContrib s q r
  have hA_nonneg : 0 ≤ A := infoContrib_nonneg hq hs ht
  have hB_nonneg : 0 ≤ B := infoContrib_nonneg hs hq hr
  have hA_eq : A * (s + t) = q * (t - s) ^ 2 := by
    change q * (s - t) ^ 2 / (s + t) * (s + t) = q * (t - s) ^ 2
    rw [div_mul_cancel₀ _ hst_pos.ne']
    ring
  have hB_eq : B * (q + r) = s * (q - r) ^ 2 := by
    change s * (q - r) ^ 2 / (q + r) * (q + r) = s * (q - r) ^ 2
    rw [div_mul_cancel₀ _ hqr_pos.ne']
  have hprod_mul : 16 * A * B * ((s + t) * (q + r)) =
      16 * q * s * (q - r) ^ 2 * (t - s) ^ 2 := by
    calc 16 * A * B * ((s + t) * (q + r))
        = 16 * (A * (s + t)) * (B * (q + r)) := by ring
      _ = 16 * (q * (t - s) ^ 2) * (s * (q - r) ^ 2) := by rw [hA_eq, hB_eq]
      _ = 16 * q * s * (q - r) ^ 2 * (t - s) ^ 2 := by ring
  have hcoef : (s + t) * (q + r) ≤ 16 * q * s := by
    have h1 : s + t ≤ 4 * s := by linarith
    have h2 : q + r ≤ 2 * q := by linarith
    calc (s + t) * (q + r)
        ≤ (4 * s) * (2 * q) := mul_le_mul h1 h2 hqr_pos.le (by linarith)
      _ = 8 * q * s := by ring
      _ ≤ 16 * q * s := by nlinarith [mul_nonneg hq hs]
  have hprod_ge : ((q - r) * (t - s)) ^ 2 ≤ 16 * A * B := by
    have hmul : ((q - r) * (t - s)) ^ 2 * ((s + t) * (q + r)) ≤
        16 * A * B * ((s + t) * (q + r)) := by
      rw [hprod_mul]
      calc ((q - r) * (t - s)) ^ 2 * ((s + t) * (q + r))
          ≤ ((q - r) * (t - s)) ^ 2 * (16 * q * s) :=
            mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
        _ = 16 * q * s * (q - r) ^ 2 * (t - s) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos hst_pos hqr_pos)
  have hsq : ((q - r) * (t - s)) ^ 2 ≤ (2 * (A + B)) ^ 2 := by
    have h1 : 16 * A * B ≤ (2 * (A + B)) ^ 2 := by
      have : (2 * (A + B)) ^ 2 - 16 * A * B = 4 * (A - B) ^ 2 := by ring
      linarith [sq_nonneg (A - B)]
    linarith
  have hpos1 : 0 ≤ (q - r) * (t - s) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 ≤ 2 * (A + B) := by linarith
  nlinarith [hpos1, hpos2]

private lemma lemma_7_main_large {q r s t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hst : s < t) (hts : 3 * s < t) :
    (q - r) * (t - s) ≤ 2 * (infoContrib q s t + infoContrib s q r) := by
  have hst_pos : 0 < s + t := by linarith
  have hB_nonneg : 0 ≤ infoContrib s q r := infoContrib_nonneg hs hq hr
  have hA_eq : 2 * infoContrib q s t * (s + t) = 2 * q * (t - s) ^ 2 := by
    change 2 * (q * (s - t) ^ 2 / (s + t)) * (s + t) = 2 * q * (t - s) ^ 2
    rw [mul_assoc, div_mul_cancel₀ _ hst_pos.ne']
    ring
  have hA_ge : (q - r) * (t - s) ≤ 2 * infoContrib q s t := by
    have h1 : s + t ≤ 2 * (t - s) := by linarith
    have h2 : (q - r) * (t - s) ≤ q * (t - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hmul : (q - r) * (t - s) * (s + t) ≤ 2 * infoContrib q s t * (s + t) := by
      rw [hA_eq]
      calc (q - r) * (t - s) * (s + t)
          ≤ (q * (t - s)) * (2 * (t - s)) :=
            mul_le_mul h2 h1 hst_pos.le (mul_nonneg hq (by linarith))
        _ = 2 * q * (t - s) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul hst_pos
  linarith

private lemma lemma_7_main {q r s t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hqr : r ≤ q) (hst : s ≤ t) :
    -q * s + q * t + r * s - r * t ≤ 2 * (infoContrib q s t + infoContrib s q r) := by
  have hlhs : -q * s + q * t + r * s - r * t = (q - r) * (t - s) := by ring
  rw [hlhs]
  by_cases hzero : q = r ∨ s = t
  · rcases hzero with rfl | rfl
    · simp only [sub_self, zero_mul]
      linarith [infoContrib_nonneg hq hs ht, infoContrib_nonneg hs hq hr]
    · simp only [sub_self, mul_zero]
      linarith [infoContrib_nonneg hq hs ht, infoContrib_nonneg hs hq hr]
  · push Not at hzero
    have hqr_lt : r < q := lt_of_le_of_ne hqr (Ne.symm hzero.1)
    have hst_lt : s < t := lt_of_le_of_ne hst hzero.2
    rcases le_or_gt t (3 * s) with hts | hts
    · exact lemma_7_main_small hq hr hs ht hqr_lt hst_lt hts
    · exact lemma_7_main_large hq hr hs hst_lt hts

/-- Lemma 7 of Watson (CCC 2018): for any $q, r, s, t \ge 0$,
$-qs + qt + rs - rt \le 2(\mathcal{I}(q, s, t) + \mathcal{I}(s, q, r))$. -/
theorem lemma_7 {q r s t : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    -q * s + q * t + r * s - r * t ≤ 2 * (infoContrib q s t + infoContrib s q r) := by
  rcases le_total r q with hqr | hqr <;> rcases le_total s t with hst | hst
  · exact lemma_7_main hq hr hs ht hqr hst
  · have hlhs : -q * s + q * t + r * s - r * t = (q - r) * (t - s) := by ring
    have hle : (q - r) * (t - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqr) (sub_nonpos.mpr hst)
    linarith [hlhs, hle, infoContrib_nonneg hq hs ht, infoContrib_nonneg hs hq hr]
  · have hlhs : -q * s + q * t + r * s - r * t = (q - r) * (t - s) := by ring
    have hle : (q - r) * (t - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqr) (sub_nonneg.mpr hst)
    linarith [hlhs, hle, infoContrib_nonneg hq hs ht, infoContrib_nonneg hs hq hr]
  · have h := lemma_7_main hs ht hq hr hst hqr
    linarith

/-! ### Lemma 8 (§2.3–2.4) -/

private lemma lemma_8_subcase_large_e {b c d e f : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hde : d < e) (hef : 2 * f ≤ e) :
    (c - b) * (e - d) ≤ 6 * infoContrib c f e := by
  have hfe_pos : 0 < f + e := by linarith
  have hT3_eq : 6 * infoContrib c f e * (f + e) = 6 * c * (e - f) ^ 2 := by
    change 6 * (c * (f - e) ^ 2 / (f + e)) * (f + e) = 6 * c * (e - f) ^ 2
    rw [mul_assoc, div_mul_cancel₀ _ hfe_pos.ne']
    ring
  have h1 : f + e ≤ 3 * (e - f) := by linarith
  have h2 : e - d ≤ 2 * (e - f) := by linarith
  have h3 : (c - b) * (e - d) ≤ c * (2 * (e - f)) :=
    mul_le_mul (by linarith) h2 (by linarith) hc
  have hmul : (c - b) * (e - d) * (f + e) ≤ 6 * infoContrib c f e * (f + e) := by
    rw [hT3_eq]
    calc (c - b) * (e - d) * (f + e)
        ≤ (c * (2 * (e - f))) * (3 * (e - f)) :=
          mul_le_mul h3 h1 hfe_pos.le (mul_nonneg hc (by linarith))
      _ = 6 * c * (e - f) ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul hfe_pos

private lemma lemma_8_subcase_large_c {a b c d e f : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : 2 * b ≤ a + c) (hbc : b < c) (hde : d < e) (hef : e < 2 * f) (hca5 : 5 * a ≤ c) :
    (c - b) * (e - d) ≤ 8 * infoContrib f c b := by
  have hcb_pos : 0 < c + b := by linarith
  have hT4_eq : 8 * infoContrib f c b * (c + b) = 8 * f * (c - b) ^ 2 := by
    change 8 * (f * (c - b) ^ 2 / (c + b)) * (c + b) = 8 * f * (c - b) ^ 2
    rw [mul_assoc, div_mul_cancel₀ _ hcb_pos.ne']
    ring
  have hcb4 : c + b ≤ 4 * (c - b) := by linarith
  have hed2 : e - d ≤ 2 * f := by linarith
  have h3 : (c - b) * (e - d) ≤ (c - b) * (2 * f) :=
    mul_le_mul_of_nonneg_left hed2 (by linarith)
  have hmul : (c - b) * (e - d) * (c + b) ≤ 8 * infoContrib f c b * (c + b) := by
    rw [hT4_eq]
    calc (c - b) * (e - d) * (c + b)
        ≤ ((c - b) * (2 * f)) * (4 * (c - b)) :=
          mul_le_mul h3 hcb4 hcb_pos.le (mul_nonneg (by linarith) (by linarith))
      _ = 8 * f * (c - b) ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul hcb_pos

private lemma lemma_8_subcase_amgm {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hdf : d ≤ f) (hbc : b < c) (hde : d < e) (hef : e < 2 * f) (hca5 : c < 5 * a) :
    (c - b) * (e - d) ≤ 8 * (infoContrib a d e + infoContrib f c b) := by
  have hde_pos : 0 < d + e := by linarith
  have hcb_pos : 0 < c + b := by linarith
  set T1 : ℝ := infoContrib a d e
  set T4 : ℝ := infoContrib f c b
  have hT1 : 0 ≤ T1 := infoContrib_nonneg ha hd he
  have hT4 : 0 ≤ T4 := infoContrib_nonneg hf hc hb
  have hT1_eq : T1 * (d + e) = a * (e - d) ^ 2 := by
    change a * (d - e) ^ 2 / (d + e) * (d + e) = a * (e - d) ^ 2
    rw [div_mul_cancel₀ _ hde_pos.ne']
    ring
  have hT4_eq : T4 * (c + b) = f * (c - b) ^ 2 := by
    change f * (c - b) ^ 2 / (c + b) * (c + b) = f * (c - b) ^ 2
    rw [div_mul_cancel₀ _ hcb_pos.ne']
  have hprod_mul : 30 * T1 * T4 * ((d + e) * (c + b)) =
      30 * a * f * (c - b) ^ 2 * (e - d) ^ 2 := by
    calc 30 * T1 * T4 * ((d + e) * (c + b))
        = 30 * (T1 * (d + e)) * (T4 * (c + b)) := by ring
      _ = 30 * (a * (e - d) ^ 2) * (f * (c - b) ^ 2) := by rw [hT1_eq, hT4_eq]
      _ = 30 * a * f * (c - b) ^ 2 * (e - d) ^ 2 := by ring
  have hcoef : (d + e) * (c + b) ≤ 30 * a * f := by
    have h1 : d + e ≤ 3 * f := by linarith
    have h2 : c + b ≤ 10 * a := by linarith
    calc (d + e) * (c + b)
        ≤ (3 * f) * (10 * a) := mul_le_mul h1 h2 hcb_pos.le (by linarith)
      _ = 30 * a * f := by ring
  have hprod_ge : ((c - b) * (e - d)) ^ 2 ≤ 30 * T1 * T4 := by
    have hmul : ((c - b) * (e - d)) ^ 2 * ((d + e) * (c + b)) ≤
        30 * T1 * T4 * ((d + e) * (c + b)) := by
      rw [hprod_mul]
      calc ((c - b) * (e - d)) ^ 2 * ((d + e) * (c + b))
          ≤ ((c - b) * (e - d)) ^ 2 * (30 * a * f) :=
            mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
        _ = 30 * a * f * (c - b) ^ 2 * (e - d) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos hde_pos hcb_pos)
  have hsq : ((c - b) * (e - d)) ^ 2 ≤ (8 * (T1 + T4)) ^ 2 := by
    have h1 : (8 * (T1 + T4)) ^ 2 - 30 * T1 * T4 = 64 * (T1 - T4) ^ 2 + 226 * (T1 * T4) := by ring
    linarith [h1, sq_nonneg (T1 - T4), mul_nonneg hT1 hT4]
  have hpos1 : 0 ≤ (c - b) * (e - d) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 ≤ 8 * (T1 + T4) := by linarith
  nlinarith [hsq, hpos1, hpos2]

private lemma lemma_8_ordered {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : 2 * b ≤ a + c) (h2 : d + f ≤ 2 * e) (hdf : d ≤ f) :
    -a * d + 2 * a * e - a * f + 2 * b * d - 4 * b * e + 2 * b * f -
        c * d + 2 * c * e - c * f ≤
      32 * (infoContrib a d e + infoContrib d a b + infoContrib c f e + infoContrib f c b) := by
  have hlhs : -a * d + 2 * a * e - a * f + 2 * b * d - 4 * b * e + 2 * b * f -
      c * d + 2 * c * e - c * f = (a - 2 * b + c) * (-d + 2 * e - f) := by ring
  rw [hlhs]
  have hT1 : 0 ≤ infoContrib a d e := infoContrib_nonneg ha hd he
  have hT2 : 0 ≤ infoContrib d a b := infoContrib_nonneg hd ha hb
  have hT3 : 0 ≤ infoContrib c f e := infoContrib_nonneg hc hf he
  have hT4 : 0 ≤ infoContrib f c b := infoContrib_nonneg hf hc hb
  have hfac2 : 0 ≤ -d + 2 * e - f := by linarith
  have hfac2_le : -d + 2 * e - f ≤ 2 * (e - d) := by linarith
  have hde : d ≤ e := by linarith
  rcases le_total c a with hca | hac
  · have hprod_le : (a - 2 * b + c) * (-d + 2 * e - f) ≤ 4 * ((a - b) * (e - d)) := by
      calc (a - 2 * b + c) * (-d + 2 * e - f)
          ≤ (2 * (a - b)) * (2 * (e - d)) :=
            mul_le_mul (by linarith) hfac2_le hfac2 (by linarith)
        _ = 4 * ((a - b) * (e - d)) := by ring
    have h7 := lemma_7 ha hb hd he
    have h7' : (a - b) * (e - d) ≤ 2 * (infoContrib a d e + infoContrib d a b) := by
      have : -a * d + a * e + b * d - b * e = (a - b) * (e - d) := by ring
      linarith
    linarith [h7']
  · have hbc : b ≤ c := by linarith
    have hprod_le : (a - 2 * b + c) * (-d + 2 * e - f) ≤ 4 * ((c - b) * (e - d)) := by
      calc (a - 2 * b + c) * (-d + 2 * e - f)
          ≤ (2 * (c - b)) * (2 * (e - d)) :=
            mul_le_mul (by linarith) hfac2_le hfac2 (by linarith)
        _ = 4 * ((c - b) * (e - d)) := by ring
    by_cases hzero : c = b ∨ d = e
    · rcases hzero with rfl | rfl <;> linarith
    · push Not at hzero
      have hbc_lt : b < c := lt_of_le_of_ne hbc (Ne.symm hzero.1)
      have hde_lt : d < e := lt_of_le_of_ne hde hzero.2
      rcases le_or_gt (2 * f) e with hef | hef
      · have h := lemma_8_subcase_large_e hb hc hd hf hde_lt hef
        linarith
      · rcases le_or_gt (5 * a) c with hca5 | hca5
        · have h := lemma_8_subcase_large_c hb hd h1 hbc_lt hde_lt hef hca5
          linarith
        · have h := lemma_8_subcase_amgm ha hb hc hd he hf hdf hbc_lt hde_lt hef hca5
          linarith

private lemma lemma_8_main {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : 2 * b ≤ a + c) (h2 : d + f ≤ 2 * e) :
    -a * d + 2 * a * e - a * f + 2 * b * d - 4 * b * e + 2 * b * f -
        c * d + 2 * c * e - c * f ≤
      32 * (infoContrib a d e + infoContrib d a b + infoContrib c f e + infoContrib f c b) := by
  rcases le_total d f with hdf | hfd
  · exact lemma_8_ordered ha hb hc hd he hf h1 h2 hdf
  · have h := lemma_8_ordered hc hb ha hf he hd (by linarith) (by linarith) hfd
    linarith

/-- Lemma 8 of Watson (CCC 2018): for any $a, b, c, d, e, f \ge 0$,
$-ad + 2ae - af + 2bd - 4be + 2bf - cd + 2ce - cf \le
32(\mathcal{I}(a, d, e) + \mathcal{I}(d, a, b) + \mathcal{I}(c, f, e) + \mathcal{I}(f, c, b))$. -/
theorem lemma_8 {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    -a * d + 2 * a * e - a * f + 2 * b * d - 4 * b * e + 2 * b * f -
        c * d + 2 * c * e - c * f ≤
      32 * (infoContrib a d e + infoContrib d a b + infoContrib c f e + infoContrib f c b) := by
  have hlhs : -a * d + 2 * a * e - a * f + 2 * b * d - 4 * b * e + 2 * b * f -
      c * d + 2 * c * e - c * f = (a - 2 * b + c) * (-d + 2 * e - f) := by ring
  have hR_nonneg : 0 ≤ infoContrib a d e + infoContrib d a b +
      infoContrib c f e + infoContrib f c b := by
    linarith [infoContrib_nonneg ha hd he, infoContrib_nonneg hd ha hb,
      infoContrib_nonneg hc hf he, infoContrib_nonneg hf hc hb]
  rcases le_total (2 * b) (a + c) with h1 | h1 <;> rcases le_total (d + f) (2 * e) with h2 | h2
  · exact lemma_8_main ha hb hc hd he hf h1 h2
  · have hle : (a - 2 * b + c) * (-d + 2 * e - f) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith [hlhs, hle, hR_nonneg]
  · have hle : (a - 2 * b + c) * (-d + 2 * e - f) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [hlhs, hle, hR_nonneg]
  · have h := lemma_8_main hd he hf ha hb hc h2 h1
    linarith

/-! ### Rectangle factorization for `PrivateCoinProtocol` (§2.3) -/

lemma PrivateCoinProtocol.aliceLeafProb_nonneg {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (x : X) : 0 ≤ P.aliceLeafProb τ x := by
  rw [P.aliceLeafProb_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

lemma PrivateCoinProtocol.aliceLeafProb_le_one {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (x : X) : P.aliceLeafProb τ x ≤ 1 := by
  rw [P.aliceLeafProb_eq_sum]
  calc ∑ rA : Fin P.nAlice,
        Set.indicator (P.tree.leafRegions τ).1 (fun p ↦ (P.aliceDist p.2).toReal) (x, rA)
      ≤ ∑ rA : Fin P.nAlice, (P.aliceDist rA).toReal :=
        Finset.sum_le_sum fun rA _ ↦ Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) _
    _ = 1 := sum_pmf_toReal P.aliceDist

lemma PrivateCoinProtocol.bobLeafProb_nonneg {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (y : Y) : 0 ≤ P.bobLeafProb τ y := by
  rw [P.bobLeafProb_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

lemma PrivateCoinProtocol.bobLeafProb_le_one {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (y : Y) : P.bobLeafProb τ y ≤ 1 := by
  rw [P.bobLeafProb_eq_sum]
  calc ∑ rB : Fin P.nBob,
        Set.indicator (P.tree.leafRegions τ).2.1 (fun p ↦ (P.bobDist p.2).toReal) (y, rB)
      ≤ ∑ rB : Fin P.nBob, (P.bobDist rB).toReal :=
        Finset.sum_le_sum fun rB _ ↦ Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) _
    _ = 1 := sum_pmf_toReal P.bobDist

private lemma leafIndex_eq_iff_mem_leafRegions {X Y Z : Type*} (T : CommTree X Y Z)
    (x : X) (y : Y) (τ : Fin T.numLeaves) :
    T.leafIndex x y = τ ↔ x ∈ (T.leafRegions τ).1 ∧ y ∈ (T.leafRegions τ).2.1 := by
  constructor
  · rintro rfl
    exact T.mem_leafRegions_leafIndex x y
  · intro hmem
    exact (T.existsUnique_leafRegions x y).unique (T.mem_leafRegions_leafIndex x y) hmem

theorem PrivateCoinProtocol.transcriptDist_apply_toReal {X Y Z : Type*}
    (P : PrivateCoinProtocol X Y Z) (x : X) (y : Y) (τ : Fin P.tree.numLeaves) :
    (P.transcriptDist x y τ).toReal = P.aliceLeafProb τ x * P.bobLeafProb τ y := by
  classical
  rw [P.transcriptDist_eq, P.aliceLeafProb_eq_sum, P.bobLeafProb_eq_sum]
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun r hr ↦ absurd (Finset.mem_univ r) hr)]
  rw [ENNReal.toReal_sum (fun r _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top (pmfProd P.aliceDist P.bobDist) r
    · exact ENNReal.zero_ne_top)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ ?_
  have hiff : τ = P.tree.leafIndex (x, rA) (y, rB) ↔
      (x, rA) ∈ (P.tree.leafRegions τ).1 ∧ (y, rB) ∈ (P.tree.leafRegions τ).2.1 := by
    rw [eq_comm, leafIndex_eq_iff_mem_leafRegions]
  by_cases hA : (x, rA) ∈ (P.tree.leafRegions τ).1 <;>
    by_cases hB : (y, rB) ∈ (P.tree.leafRegions τ).2.1
  · have hτ : τ = P.tree.leafIndex (x, rA) (y, rB) := hiff.mpr ⟨hA, hB⟩
    rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB]
    split_ifs with h
    · rw [pmfProd_apply, ENNReal.toReal_mul]
    · exact absurd hτ h
  · have hτ : τ ≠ P.tree.leafIndex (x, rA) (y, rB) := fun h ↦ hB (hiff.mp h).2
    simp [hτ, hA, hB]
  · have hτ : τ ≠ P.tree.leafIndex (x, rA) (y, rB) := fun h ↦ hA (hiff.mp h).1
    simp [hτ, hA, hB]
  · have hτ : τ ≠ P.tree.leafIndex (x, rA) (y, rB) := fun h ↦ hA (hiff.mp h).1
    simp [hτ, hA, hB]

theorem PrivateCoinProtocol.acceptProb_eq_sum_accepting {X Y : Type*}
    (P : PrivateCoinProtocol X Y Bool) (x : X) (y : Y) :
    P.acceptProb x y =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ (P.tree.leafRegions τ).2.2 = true),
        P.aliceLeafProb τ x * P.bobLeafProb τ y := by
  have hcomp :
      ((pmfProd P.aliceDist P.bobDist).map fun r ↦ P.tree.reachLabel (x, r.1) (y, r.2)) =
      (P.transcriptDist x y).map (fun τ ↦ (P.tree.leafRegions τ).2.2) := by
    rw [P.transcriptDist_eq, PMF.map_comp]
    congr 1
    ext r
    have hmem := P.tree.mem_leafRegions_leafIndex (x, r.1) (y, r.2)
    exact P.tree.reachLabel_eq_of_mem_leafRegions hmem.1 hmem.2
  have hacc : P.acceptProb x y =
      (((P.transcriptDist x y).map fun τ ↦ (P.tree.leafRegions τ).2.2) true).toReal := by
    rw [P.acceptProb_eq, hcomp]
  rw [hacc, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) (fun τ hτ ↦ absurd (Finset.mem_univ τ) hτ)]
  rw [ENNReal.toReal_sum (fun τ _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top (P.transcriptDist x y) τ
    · exact ENNReal.zero_ne_top)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases h : (P.tree.leafRegions τ).2.2 = true
  · simp [h, P.transcriptDist_apply_toReal x y τ]
  · simp [h]

theorem PrivateCoinProtocol.one_sub_acceptProb_eq_sum_rejecting {X Y : Type*}
    (P : PrivateCoinProtocol X Y Bool) (x : X) (y : Y) :
    1 - P.acceptProb x y =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ (P.tree.leafRegions τ).2.2 = false),
        P.aliceLeafProb τ x * P.bobLeafProb τ y := by
  have hsum : ∑ τ : Fin P.tree.numLeaves, P.aliceLeafProb τ x * P.bobLeafProb τ y = 1 := by
    have h := sum_pmf_toReal (P.transcriptDist x y)
    simpa [P.transcriptDist_apply_toReal x y] using h
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun τ : Fin P.tree.numLeaves ↦ (P.tree.leafRegions τ).2.2 = true)
    (f := fun τ ↦ P.aliceLeafProb τ x * P.bobLeafProb τ y)
  have hfilt : Finset.univ.filter (fun τ : Fin P.tree.numLeaves ↦
      ¬((P.tree.leafRegions τ).2.2 = true)) =
      Finset.univ.filter (fun τ : Fin P.tree.numLeaves ↦ (P.tree.leafRegions τ).2.2 = false) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases (P.tree.leafRegions τ).2.2 <;> simp
  rw [hfilt, hsum, ← P.acceptProb_eq_sum_accepting x y] at hsplit
  linarith

/-! ### Binary Pinsker's inequality and Lemma 6 (§2.3) -/

private lemma binary_pinsker_nats {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  by_cases hp0' : p = 0
  · subst hp0'
    norm_num
    linarith
  · by_cases hp1' : p = 1
    · subst hp1'
      norm_num
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp0')
      have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp1'
      let f : ℝ → ℝ := fun x ↦
        x * Real.log (2 * x) + (1 - x) * Real.log (2 * (1 - x)) - 2 * (x - 1 / 2) ^ 2
      let g : ℝ → ℝ := fun x ↦
        Real.log (2 * x) - Real.log (2 * (1 - x)) - 4 * (x - 1 / 2)
      have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g x) x := by
        intro x hx
        have hx0 : 2 * x ≠ 0 := by linarith [hx.1]
        have hx1 : 2 * (1 - x) ≠ 0 := by linarith [hx.2]
        have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
          (hasDerivAt_id x).const_sub (1 : ℝ)
        have h1 : HasDerivAt (fun t ↦ t * Real.log (2 * t))
            (1 * Real.log (2 * x) + x * (2 / (2 * x))) x := by
          have hlog : HasDerivAt (fun t ↦ Real.log (2 * t)) (2 / (2 * x)) x := by
            simpa [mul_comm] using
              ((hasDerivAt_id x).const_mul (2 : ℝ)).log hx0
          exact (hasDerivAt_id x).mul hlog
        have h2 : HasDerivAt (fun t ↦ (1 - t) * Real.log (2 * (1 - t)))
            ((-1) * Real.log (2 * (1 - x)) + (1 - x) * (-2 / (2 * (1 - x)))) x := by
          have hlog : HasDerivAt (fun t ↦ Real.log (2 * (1 - t))) (-2 / (2 * (1 - x))) x := by
            have := (h1sub.const_mul (2 : ℝ)).log hx1
            convert this using 1
            ring
          exact h1sub.mul hlog
        have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1 / 2) ^ 2) (4 * (x - 1 / 2)) x := by
          have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x :=
            (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          have := (hsub.pow 2).const_mul (2 : ℝ)
          convert this using 1
          ring
        have hsum := (h1.add h2).sub h3
        convert hsum using 1
        have hxpos : x ≠ 0 := hx.1.ne'
        have h1xpos : 1 - x ≠ 0 := by linarith [hx.2]
        dsimp only [g]
        field_simp
        ring
      have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt g (1 / x + 1 / (1 - x) - 4) x := by
        intro x hx
        have hx0 : 2 * x ≠ 0 := by linarith [hx.1]
        have hx1 : 2 * (1 - x) ≠ 0 := by linarith [hx.2]
        have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
          (hasDerivAt_id x).const_sub (1 : ℝ)
        have h1 : HasDerivAt (fun t ↦ Real.log (2 * t)) (2 / (2 * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).log hx0
        have h2 : HasDerivAt (fun t ↦ Real.log (2 * (1 - t))) (-2 / (2 * (1 - x))) x := by
          have := (h1sub.const_mul (2 : ℝ)).log hx1
          convert this using 1
          ring
        have h3 : HasDerivAt (fun t : ℝ ↦ 4 * (t - 1 / 2)) 4 x := by
          have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x :=
            (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
          simpa using hsub.const_mul (4 : ℝ)
        have htot := (h1.sub h2).sub h3
        convert htot using 1
        have hxpos : x ≠ 0 := hx.1.ne'
        have h1xpos : 1 - x ≠ 0 := by linarith [hx.2]
        field_simp
        ring
      have hg_mono : MonotoneOn g (Set.Ioo (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
        · exact DifferentiableOn.continuousOn fun x hx ↦
            (hg_deriv x hx).differentiableAt.differentiableWithinAt
        · intro x hx
          exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
          rw [(hg_deriv x hx').deriv]
          have hden : 0 < x * (1 - x) := mul_pos hx'.1 (by linarith [hx'.2])
          have heq : 1 / x + 1 / (1 - x) - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
            have hxne : x ≠ 0 := hx'.1.ne'
            have h1xne : 1 - x ≠ 0 := by linarith [hx'.2]
            field_simp
            ring
          rw [heq]
          positivity
      have hg_half : g (1 / 2) = 0 := by
        dsimp only [g]
        norm_num
      have hf_half : f (1 / 2) = 0 := by
        dsimp only [f]
        norm_num
      have hf_nonneg : 0 ≤ f p := by
        rcases le_total p (1 / 2) with hple | hple
        · have hsub : Set.Icc p (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
            ⟨lt_of_lt_of_le hp_pos hx.1, by linarith [hx.2]⟩
          have hanti : AntitoneOn f (Set.Icc p (1 / 2)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc p (1 / 2)) ?_ ?_ ?_
            · exact DifferentiableOn.continuousOn fun x hx ↦
                (hf_deriv x (hsub hx)).differentiableAt.differentiableWithinAt
            · intro x hx
              exact (hf_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
            · intro x hx
              have hxIcc : x ∈ Set.Icc p (1 / 2) := interior_subset hx
              have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hxIcc
              rw [(hf_deriv x hxIoo).deriv, ← hg_half]
              exact hg_mono hxIoo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hxIcc.2
          have := hanti (Set.left_mem_Icc.mpr hple) (Set.right_mem_Icc.mpr hple) hple
          linarith
        · have hsub : Set.Icc (1 / 2) p ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
            ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hp_lt⟩
          have hmono : MonotoneOn f (Set.Icc (1 / 2) p) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) p) ?_ ?_ ?_
            · exact DifferentiableOn.continuousOn fun x hx ↦
                (hf_deriv x (hsub hx)).differentiableAt.differentiableWithinAt
            · intro x hx
              exact (hf_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
            · intro x hx
              have hxIcc : x ∈ Set.Icc (1 / 2) p := interior_subset hx
              have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hxIcc
              rw [(hf_deriv x hxIoo).deriv, ← hg_half]
              exact hg_mono (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hxIoo hxIcc.1
          have := hmono (Set.left_mem_Icc.mpr hple) (Set.right_mem_Icc.mpr hple) hple
          linarith
      dsimp only [f] at hf_nonneg
      linarith

private lemma pmfShannonEntropyReal_unifBool :
    pmfShannonEntropyReal pmfUnifBool = Real.log 2 := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
  simp only [pmfUnifBool_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.negMulLog_def, Real.log_inv]
  ring

private lemma mutualInfo_ge_infoContrib {Ω ι : Type*} [Fintype ι] (μ : PMF Ω)
    (T : Ω → ι) (B : Ω → Bool) (a b₀ b₁ : ι → ℝ)
    (hB : μ.map B = pmfUnifBool)
    (ha : ∀ τ, 0 ≤ a τ) (hb₀ : ∀ τ, 0 ≤ b₀ τ) (hb₁ : ∀ τ, 0 ≤ b₁ τ)
    (hfalse : ∀ τ, ((μ.map fun ω ↦ (B ω, T ω)) (false, τ)).toReal = (1 / 2) * (a τ * b₀ τ))
    (htrue : ∀ τ, ((μ.map fun ω ↦ (B ω, T ω)) (true, τ)).toReal = (1 / 2) * (a τ * b₁ τ)) :
    (1 / 4 : ℝ) * ∑ τ : ι, infoContrib (a τ) (b₀ τ) (b₁ τ) ≤
      condMutualInfoRVBits μ T B (fun _ ↦ ()) := by
  classical
  set q : PMF (Bool × ι) := μ.map fun ω ↦ (B ω, T ω)
  have hmi : condMutualInfoRVBits μ T B (fun _ ↦ ()) =
      (Real.log 2 - pmfCondEntropyReal q) / Real.log 2 := by
    rw [condMutualInfoRVBits_of_subsingleton_cond, entropyRVBits_prod_eq_left]
    have hsub : entropyRVBits μ T + entropyRVBits μ B -
        (entropyRVBits μ T + condEntropyRVBits μ B T) =
        entropyRVBits μ B - condEntropyRVBits μ B T := by ring
    rw [hsub, entropyRVBits_def, hB, pmfShannonEntropyReal_unifBool, condEntropyRVBits_def]
    ring
  rw [hmi]
  have hmarg : ∀ τ : ι, (q.map Prod.snd τ).toReal =
      (1 / 2) * (a τ * b₀ τ) + (1 / 2) * (a τ * b₁ τ) := by
    intro τ
    have h1 : q.map Prod.snd τ = q (false, τ) + q (true, τ) := by
      rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hs : ∀ b : Bool, (∑ τ' : ι, if τ = τ' then q (b, τ') else 0) = q (b, τ) := by
        intro b
        rw [Finset.sum_eq_single τ]
        · simp
        · intro τ' _ hne
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ τ) h
      rw [hs true, hs false, add_comm]
    rw [h1, ENNReal.toReal_add (PMF.apply_ne_top q _) (PMF.apply_ne_top q _), hfalse τ, htrue τ]
  have hsum_marg : ∑ τ : ι, (q.map Prod.snd τ).toReal = 1 := sum_pmf_toReal (q.map Prod.snd)
  have hdiff : Real.log 2 - pmfCondEntropyReal q =
      ∑ τ : ι, ((q.map Prod.snd τ).toReal * Real.log 2 -
        ((q (false, τ)).toReal * Real.log ((q.map Prod.snd τ).toReal / (q (false, τ)).toReal) +
         (q (true, τ)).toReal * Real.log ((q.map Prod.snd τ).toReal / (q (true, τ)).toReal))) := by
    rw [pmfCondEntropyReal_def, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_marg, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
  have hterm : ∀ τ : ι, (1 / 4 : ℝ) * infoContrib (a τ) (b₀ τ) (b₁ τ) ≤
      (q.map Prod.snd τ).toReal * Real.log 2 -
        ((q (false, τ)).toReal * Real.log ((q.map Prod.snd τ).toReal / (q (false, τ)).toReal) +
         (q (true, τ)).toReal * Real.log ((q.map Prod.snd τ).toReal / (q (true, τ)).toReal)) := by
    intro τ
    set x₀ : ℝ := (q (false, τ)).toReal
    set x₁ : ℝ := (q (true, τ)).toReal
    set m : ℝ := (q.map Prod.snd τ).toReal
    have hx₀_eq : x₀ = (1 / 2) * (a τ * b₀ τ) := hfalse τ
    have hx₁_eq : x₁ = (1 / 2) * (a τ * b₁ τ) := htrue τ
    have hm_eq : m = x₀ + x₁ := by rw [hx₀_eq, hx₁_eq]; exact hmarg τ
    have hx₀_nn : 0 ≤ x₀ := ENNReal.toReal_nonneg
    have hx₁_nn : 0 ≤ x₁ := ENNReal.toReal_nonneg
    by_cases hm0 : m = 0
    · have hx₀0 : x₀ = 0 := by linarith
      have hx₁0 : x₁ = 0 := by linarith
      have hprod : a τ * (b₀ τ + b₁ τ) = 0 := by linarith
      have hic0 : infoContrib (a τ) (b₀ τ) (b₁ τ) = 0 := by
        rcases mul_eq_zero.mp hprod with ha0 | hb0
        · rw [ha0, infoContrib_zero_left]
        · have h0 : b₀ τ = 0 := by linarith [hb₀ τ, hb₁ τ]
          have h1 : b₁ τ = 0 := by linarith [hb₀ τ, hb₁ τ]
          rw [h0, h1, infoContrib_self]
      rw [hm0, hx₀0, hx₁0, hic0]
      simp
    · have hm_pos : 0 < m := lt_of_le_of_ne (by linarith) (Ne.symm hm0)
      have ha_pos : 0 < a τ := by
        by_contra h
        have ha0 : a τ = 0 := le_antisymm (not_lt.mp h) (ha τ)
        have : m = 0 := by rw [hm_eq, hx₀_eq, hx₁_eq, ha0]; ring
        exact hm0 this
      have hb_pos : 0 < b₀ τ + b₁ τ := by
        have hm_fac : m = (1 / 2) * a τ * (b₀ τ + b₁ τ) := by rw [hm_eq, hx₀_eq, hx₁_eq]; ring
        nlinarith [hm_fac]
      set p : ℝ := x₀ / m
      have hp0 : 0 ≤ p := div_nonneg hx₀_nn hm_pos.le
      have hp1 : p ≤ 1 := by
        rw [div_le_one hm_pos]
        linarith
      have h1sub : 1 - p = x₁ / m := by
        dsimp only [p]
        field_simp [hm_pos.ne']
        linarith
      have hterm0 : x₀ * Real.log 2 - x₀ * Real.log (m / x₀) = m * (p * Real.log (2 * p)) := by
        by_cases hx0 : x₀ = 0
        · simp [hx0, p]
        · have hx0_pos : 0 < x₀ := lt_of_le_of_ne hx₀_nn (Ne.symm hx0)
          have hmp : m * p = x₀ := mul_div_cancel₀ x₀ hm_pos.ne'
          rw [← mul_assoc, hmp, ← mul_sub, ← Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
            (div_ne_zero hm_pos.ne' hx0_pos.ne')]
          congr 2
          dsimp only [p]
          field_simp [hm_pos.ne', hx0_pos.ne']
      have hterm1 : x₁ * Real.log 2 - x₁ * Real.log (m / x₁) =
          m * ((1 - p) * Real.log (2 * (1 - p))) := by
        by_cases hx1 : x₁ = 0
        · have hp1' : 1 - p = 0 := by rw [h1sub, hx1, zero_div]
          simp [hx1, hp1']
        · have hx1_pos : 0 < x₁ := lt_of_le_of_ne hx₁_nn (Ne.symm hx1)
          have hmp : m * (1 - p) = x₁ := by rw [h1sub]; exact mul_div_cancel₀ x₁ hm_pos.ne'
          rw [← mul_assoc, hmp, ← mul_sub, ← Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
            (div_ne_zero hm_pos.ne' hx1_pos.ne')]
          congr 2
          rw [h1sub]
          field_simp [hm_pos.ne', hx1_pos.ne']
      have hrew : m * Real.log 2 - (x₀ * Real.log (m / x₀) + x₁ * Real.log (m / x₁)) =
          m * (p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))) := by
        calc m * Real.log 2 - (x₀ * Real.log (m / x₀) + x₁ * Real.log (m / x₁))
            = (x₀ * Real.log 2 - x₀ * Real.log (m / x₀)) +
              (x₁ * Real.log 2 - x₁ * Real.log (m / x₁)) := by rw [hm_eq]; ring
          _ = m * (p * Real.log (2 * p)) + m * ((1 - p) * Real.log (2 * (1 - p))) := by
              rw [hterm0, hterm1]
          _ = m * (p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))) := by ring
      rw [hrew]
      have hp_eq : p = b₀ τ / (b₀ τ + b₁ τ) := by
        dsimp only [p]
        rw [hm_eq, hx₀_eq, hx₁_eq]
        field_simp [ha_pos.ne', hb_pos.ne']
      have hquad : (1 / 4 : ℝ) * infoContrib (a τ) (b₀ τ) (b₁ τ) = m * (2 * (p - 1 / 2) ^ 2) := by
        change (1 / 4 : ℝ) * (a τ * (b₀ τ - b₁ τ) ^ 2 / (b₀ τ + b₁ τ)) = _
        rw [hp_eq, hm_eq, hx₀_eq, hx₁_eq]
        field_simp [hb_pos.ne']
        ring
      rw [hquad]
      exact mul_le_mul_of_nonneg_left (binary_pinsker_nats hp0 hp1) hm_pos.le
  have hsum_le : (1 / 4 : ℝ) * ∑ τ : ι, infoContrib (a τ) (b₀ τ) (b₁ τ) ≤
      Real.log 2 - pmfCondEntropyReal q := by
    rw [Finset.mul_sum, hdiff]
    exact Finset.sum_le_sum fun τ _ ↦ hterm τ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ τ : ι, infoContrib (a τ) (b₀ τ) (b₁ τ) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ _ ↦ infoContrib_nonneg (ha τ) (hb₀ τ) (hb₁ τ))
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

/-- Lemma 6 (row case) of Watson (CCC 2018): for any $1 \times 2$ rectangle $\{u\} \times \{v, w\}$,
$\frac{1}{4} \sum_\tau \mathcal{I}(\tau_u, \tau_v, \tau_w) \le \iota_{u, vw}$. -/
theorem lemma_6_row {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (u : X) (v w : Y) :
    (1 / 4 : ℝ) * ∑ τ : Fin P.tree.numLeaves,
      infoContrib (P.aliceLeafProb τ u) (P.bobLeafProb τ v) (P.bobLeafProb τ w) ≤
    P.rowMutualInfo u v w := by
  rw [P.rowMutualInfo_eq]
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  let T : Bool × Fin P.nAlice × Fin P.nBob → Fin P.tree.numLeaves :=
    fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then w else v, ω.2.2)
  have hjoint : ∀ (b : Bool) (τ : Fin P.tree.numLeaves),
      ((μ.map fun ω ↦ (ω.1, T ω)) (b, τ)).toReal =
        (1 / 2) * (P.aliceLeafProb τ u * P.bobLeafProb τ (if b then w else v)) := by
    intro b τ
    have heq : (μ.map fun ω ↦ (ω.1, T ω)) (b, τ) =
        (2 : ℝ≥0∞)⁻¹ * P.transcriptDist u (if b then w else v) τ := by
      have htd : P.transcriptDist u (if b then w else v) τ =
          ∑ r : Fin P.nAlice × Fin P.nBob,
            if τ = P.tree.leafIndex (u, r.1) (if b then w else v, r.2) then
              pmfProd P.aliceDist P.bobDist r
            else 0 := by
        rw [P.transcriptDist_eq, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun r hr ↦ absurd (Finset.mem_univ r) hr)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
      rw [htd, Finset.mul_sum, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun ω hω ↦ absurd (Finset.mem_univ ω) hω),
        Fintype.sum_prod_type, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [μ, T]
        rw [pmfProd_apply, pmfUnifBool_apply]
        by_cases h : τ = P.tree.leafIndex (u, r.1) (if b then w else v, r.2)
        · simp [h]
        · simp [h]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      P.transcriptDist_apply_toReal u (if b then w else v) τ]
    ring
  exact mutualInfo_ge_infoContrib μ T Prod.fst
    (fun τ ↦ P.aliceLeafProb τ u) (fun τ ↦ P.bobLeafProb τ v) (fun τ ↦ P.bobLeafProb τ w)
    (pmfProd_map_fst _ _)
    (fun τ ↦ P.aliceLeafProb_nonneg τ u)
    (fun τ ↦ P.bobLeafProb_nonneg τ v)
    (fun τ ↦ P.bobLeafProb_nonneg τ w)
    (fun τ ↦ by simpa using hjoint false τ)
    (fun τ ↦ by simpa using hjoint true τ)

/-- Lemma 6 (column case) of Watson (CCC 2018): for any $2 \times 1$ rectangle
$\{v, w\} \times \{u\}$,
$\frac{1}{4} \sum_\tau \mathcal{I}(\tau_u, \tau_v, \tau_w) \le \iota_{vw, u}$. -/
theorem lemma_6_col {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (v w : X) (u : Y) :
    (1 / 4 : ℝ) * ∑ τ : Fin P.tree.numLeaves,
      infoContrib (P.bobLeafProb τ u) (P.aliceLeafProb τ v) (P.aliceLeafProb τ w) ≤
    P.colMutualInfo v w u := by
  rw [P.colMutualInfo_eq]
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  let T : Bool × Fin P.nAlice × Fin P.nBob → Fin P.tree.numLeaves :=
    fun ω ↦ P.tree.leafIndex (if ω.1 then w else v, ω.2.1) (u, ω.2.2)
  have hjoint : ∀ (b : Bool) (τ : Fin P.tree.numLeaves),
      ((μ.map fun ω ↦ (ω.1, T ω)) (b, τ)).toReal =
        (1 / 2) * (P.bobLeafProb τ u * P.aliceLeafProb τ (if b then w else v)) := by
    intro b τ
    have heq : (μ.map fun ω ↦ (ω.1, T ω)) (b, τ) =
        (2 : ℝ≥0∞)⁻¹ * P.transcriptDist (if b then w else v) u τ := by
      have htd : P.transcriptDist (if b then w else v) u τ =
          ∑ r : Fin P.nAlice × Fin P.nBob,
            if τ = P.tree.leafIndex (if b then w else v, r.1) (u, r.2) then
              pmfProd P.aliceDist P.bobDist r
            else 0 := by
        rw [P.transcriptDist_eq, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun r hr ↦ absurd (Finset.mem_univ r) hr)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
      rw [htd, Finset.mul_sum, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun ω hω ↦ absurd (Finset.mem_univ ω) hω),
        Fintype.sum_prod_type, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [μ, T]
        rw [pmfProd_apply, pmfUnifBool_apply]
        by_cases h : τ = P.tree.leafIndex (if b then w else v, r.1) (u, r.2)
        · simp [h]
        · simp [h]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      P.transcriptDist_apply_toReal (if b then w else v) u τ]
    ring
  exact mutualInfo_ge_infoContrib μ T Prod.fst
    (fun τ ↦ P.bobLeafProb τ u) (fun τ ↦ P.aliceLeafProb τ v) (fun τ ↦ P.aliceLeafProb τ w)
    (pmfProd_map_fst _ _)
    (fun τ ↦ P.bobLeafProb_nonneg τ u)
    (fun τ ↦ P.aliceLeafProb_nonneg τ v)
    (fun τ ↦ P.aliceLeafProb_nonneg τ w)
    (fun τ ↦ by simpa using hjoint false τ)
    (fun τ ↦ by simpa using hjoint true τ)

/-! ### Lemma 5 (§2.2–2.3) -/

/-- Lemma 5 of Watson (CCC 2018): for any Alice inputs $A, B, C$ and Bob inputs $D, E, F$,
$\pi_{A,D} - \pi_{A,F} - \pi_{C,D} + \pi_{C,F} \le
128 (\iota_{A,DE} + \iota_{AB,D} + \iota_{C,FE} + \iota_{CB,F})$. -/
theorem lemma_5 {X Y : Type*} (P : PrivateCoinProtocol X Y Bool)
    (A B C : X) (D E F : Y) :
    P.acceptProb A D - P.acceptProb A F - P.acceptProb C D + P.acceptProb C F ≤
      128 * (P.rowMutualInfo A D E + P.colMutualInfo A B D +
             P.rowMutualInfo C F E + P.colMutualInfo C B F) := by
  let acc : Finset (Fin P.tree.numLeaves) :=
    Finset.univ.filter fun τ ↦ (P.tree.leafRegions τ).2.2 = true
  let rej : Finset (Fin P.tree.numLeaves) :=
    Finset.univ.filter fun τ ↦ (P.tree.leafRegions τ).2.2 = false
  let I : Fin P.tree.numLeaves → ℝ := fun τ ↦
    infoContrib (P.aliceLeafProb τ A) (P.bobLeafProb τ D) (P.bobLeafProb τ E) +
    infoContrib (P.bobLeafProb τ D) (P.aliceLeafProb τ A) (P.aliceLeafProb τ B) +
    infoContrib (P.aliceLeafProb τ C) (P.bobLeafProb τ F) (P.bobLeafProb τ E) +
    infoContrib (P.bobLeafProb τ F) (P.aliceLeafProb τ C) (P.aliceLeafProb τ B)
  have hI_nonneg : ∀ τ, 0 ≤ I τ := fun τ ↦ by
    dsimp only [I]
    linarith [infoContrib_nonneg (P.aliceLeafProb_nonneg τ A) (P.bobLeafProb_nonneg τ D)
        (P.bobLeafProb_nonneg τ E),
      infoContrib_nonneg (P.bobLeafProb_nonneg τ D) (P.aliceLeafProb_nonneg τ A)
        (P.aliceLeafProb_nonneg τ B),
      infoContrib_nonneg (P.aliceLeafProb_nonneg τ C) (P.bobLeafProb_nonneg τ F)
        (P.bobLeafProb_nonneg τ E),
      infoContrib_nonneg (P.bobLeafProb_nonneg τ F) (P.aliceLeafProb_nonneg τ C)
        (P.aliceLeafProb_nonneg τ B)]
  have h4 : -P.acceptProb A D + 2 * P.acceptProb A E - P.acceptProb A F +
      2 * P.acceptProb B D - 4 * P.acceptProb B E + 2 * P.acceptProb B F -
      P.acceptProb C D + 2 * P.acceptProb C E - P.acceptProb C F ≤
      32 * ∑ τ ∈ acc, I τ := by
    have hsum_eq :
        -P.acceptProb A D + 2 * P.acceptProb A E - P.acceptProb A F +
        2 * P.acceptProb B D - 4 * P.acceptProb B E + 2 * P.acceptProb B F -
        P.acceptProb C D + 2 * P.acceptProb C E - P.acceptProb C F =
        ∑ τ ∈ acc,
          (-P.aliceLeafProb τ A * P.bobLeafProb τ D +
           2 * P.aliceLeafProb τ A * P.bobLeafProb τ E -
           P.aliceLeafProb τ A * P.bobLeafProb τ F +
           2 * P.aliceLeafProb τ B * P.bobLeafProb τ D -
           4 * P.aliceLeafProb τ B * P.bobLeafProb τ E +
           2 * P.aliceLeafProb τ B * P.bobLeafProb τ F -
           P.aliceLeafProb τ C * P.bobLeafProb τ D +
           2 * P.aliceLeafProb τ C * P.bobLeafProb τ E -
           P.aliceLeafProb τ C * P.bobLeafProb τ F) := by
      simp only [P.acceptProb_eq_sum_accepting, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    exact lemma_8 (P.aliceLeafProb_nonneg τ A) (P.aliceLeafProb_nonneg τ B)
      (P.aliceLeafProb_nonneg τ C) (P.bobLeafProb_nonneg τ D)
      (P.bobLeafProb_nonneg τ E) (P.bobLeafProb_nonneg τ F)
  have h5 : 2 * (P.acceptProb A D - P.acceptProb A E - P.acceptProb B D + P.acceptProb B E) ≤
      4 * ∑ τ ∈ rej,
        (infoContrib (P.aliceLeafProb τ A) (P.bobLeafProb τ D) (P.bobLeafProb τ E) +
         infoContrib (P.bobLeafProb τ D) (P.aliceLeafProb τ A) (P.aliceLeafProb τ B)) := by
    have hrew :
        2 * (P.acceptProb A D - P.acceptProb A E - P.acceptProb B D + P.acceptProb B E) =
        2 * (-(1 - P.acceptProb A D) + (1 - P.acceptProb A E) +
             (1 - P.acceptProb B D) - (1 - P.acceptProb B E)) := by ring
    rw [hrew]
    have hsum_eq :
        -(1 - P.acceptProb A D) + (1 - P.acceptProb A E) +
        (1 - P.acceptProb B D) - (1 - P.acceptProb B E) =
        ∑ τ ∈ rej,
          (-P.aliceLeafProb τ A * P.bobLeafProb τ D +
           P.aliceLeafProb τ A * P.bobLeafProb τ E +
           P.aliceLeafProb τ B * P.bobLeafProb τ D -
           P.aliceLeafProb τ B * P.bobLeafProb τ E) := by
      simp only [P.one_sub_acceptProb_eq_sum_rejecting, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [hsum_eq]
    have hle : ∑ τ ∈ rej,
        (-P.aliceLeafProb τ A * P.bobLeafProb τ D +
         P.aliceLeafProb τ A * P.bobLeafProb τ E +
         P.aliceLeafProb τ B * P.bobLeafProb τ D -
         P.aliceLeafProb τ B * P.bobLeafProb τ E) ≤
        ∑ τ ∈ rej, 2 *
          (infoContrib (P.aliceLeafProb τ A) (P.bobLeafProb τ D) (P.bobLeafProb τ E) +
           infoContrib (P.bobLeafProb τ D) (P.aliceLeafProb τ A) (P.aliceLeafProb τ B)) :=
      Finset.sum_le_sum fun τ _ ↦ lemma_7 (P.aliceLeafProb_nonneg τ A)
        (P.aliceLeafProb_nonneg τ B) (P.bobLeafProb_nonneg τ D) (P.bobLeafProb_nonneg τ E)
    rw [← Finset.mul_sum] at hle
    linarith
  have h6 : 2 * (P.acceptProb C F - P.acceptProb C E - P.acceptProb B F + P.acceptProb B E) ≤
      4 * ∑ τ ∈ rej,
        (infoContrib (P.aliceLeafProb τ C) (P.bobLeafProb τ F) (P.bobLeafProb τ E) +
         infoContrib (P.bobLeafProb τ F) (P.aliceLeafProb τ C) (P.aliceLeafProb τ B)) := by
    have hrew :
        2 * (P.acceptProb C F - P.acceptProb C E - P.acceptProb B F + P.acceptProb B E) =
        2 * (-(1 - P.acceptProb C F) + (1 - P.acceptProb C E) +
             (1 - P.acceptProb B F) - (1 - P.acceptProb B E)) := by ring
    rw [hrew]
    have hsum_eq :
        -(1 - P.acceptProb C F) + (1 - P.acceptProb C E) +
        (1 - P.acceptProb B F) - (1 - P.acceptProb B E) =
        ∑ τ ∈ rej,
          (-P.aliceLeafProb τ C * P.bobLeafProb τ F +
           P.aliceLeafProb τ C * P.bobLeafProb τ E +
           P.aliceLeafProb τ B * P.bobLeafProb τ F -
           P.aliceLeafProb τ B * P.bobLeafProb τ E) := by
      simp only [P.one_sub_acceptProb_eq_sum_rejecting, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [hsum_eq]
    have hle : ∑ τ ∈ rej,
        (-P.aliceLeafProb τ C * P.bobLeafProb τ F +
         P.aliceLeafProb τ C * P.bobLeafProb τ E +
         P.aliceLeafProb τ B * P.bobLeafProb τ F -
         P.aliceLeafProb τ B * P.bobLeafProb τ E) ≤
        ∑ τ ∈ rej, 2 *
          (infoContrib (P.aliceLeafProb τ C) (P.bobLeafProb τ F) (P.bobLeafProb τ E) +
           infoContrib (P.bobLeafProb τ F) (P.aliceLeafProb τ C) (P.aliceLeafProb τ B)) :=
      Finset.sum_le_sum fun τ _ ↦ lemma_7 (P.aliceLeafProb_nonneg τ C)
        (P.aliceLeafProb_nonneg τ B) (P.bobLeafProb_nonneg τ F) (P.bobLeafProb_nonneg τ E)
    rw [← Finset.mul_sum] at hle
    linarith
  have hrej_sum : (∑ τ ∈ rej,
      (infoContrib (P.aliceLeafProb τ A) (P.bobLeafProb τ D) (P.bobLeafProb τ E) +
       infoContrib (P.bobLeafProb τ D) (P.aliceLeafProb τ A) (P.aliceLeafProb τ B))) +
      (∑ τ ∈ rej,
      (infoContrib (P.aliceLeafProb τ C) (P.bobLeafProb τ F) (P.bobLeafProb τ E) +
       infoContrib (P.bobLeafProb τ F) (P.aliceLeafProb τ C) (P.aliceLeafProb τ B))) =
      ∑ τ ∈ rej, I τ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp only [I]
    ring
  have hrej_nn : 0 ≤ ∑ τ ∈ rej, I τ := Finset.sum_nonneg fun τ _ ↦ hI_nonneg τ
  have hsplit : ∑ τ ∈ acc, I τ + ∑ τ ∈ rej, I τ = ∑ τ : Fin P.tree.numLeaves, I τ := by
    have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun τ : Fin P.tree.numLeaves ↦ (P.tree.leafRegions τ).2.2 = true) (f := I)
    have hfilt : Finset.univ.filter (fun τ : Fin P.tree.numLeaves ↦
        ¬((P.tree.leafRegions τ).2.2 = true)) = rej := by
      ext τ
      simp only [rej, Finset.mem_filter, Finset.mem_univ, true_and]
      cases (P.tree.leafRegions τ).2.2 <;> simp
    rw [hfilt] at h
    exact h
  have hcomb : P.acceptProb A D - P.acceptProb A F - P.acceptProb C D + P.acceptProb C F ≤
      32 * ∑ τ : Fin P.tree.numLeaves, I τ := by
    linarith
  have hsum_I : ∑ τ : Fin P.tree.numLeaves, I τ =
      (∑ τ, infoContrib (P.aliceLeafProb τ A) (P.bobLeafProb τ D) (P.bobLeafProb τ E)) +
      (∑ τ, infoContrib (P.bobLeafProb τ D) (P.aliceLeafProb τ A) (P.aliceLeafProb τ B)) +
      (∑ τ, infoContrib (P.aliceLeafProb τ C) (P.bobLeafProb τ F) (P.bobLeafProb τ E)) +
      (∑ τ, infoContrib (P.bobLeafProb τ F) (P.aliceLeafProb τ C) (P.aliceLeafProb τ B)) := by
    simp only [I, Finset.sum_add_distrib]
  have h6_1 := lemma_6_row P A D E
  have h6_2 := lemma_6_col P A B D
  have h6_3 := lemma_6_row P C F E
  have h6_4 := lemma_6_col P C B F
  linarith [hcomb]

end Papers.lipics_ccc_2018_9

end
end
