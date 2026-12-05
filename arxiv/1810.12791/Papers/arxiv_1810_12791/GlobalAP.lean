module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.Defs
public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.Fourier.ChangSpectrum
public import PaperLib.Combinatorics.Additive.AdditiveDimension

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global $L^p$-Almost-Periodicity and Chang's Large-Spectrum Bound

Formalizes Appendix A (Theorem A.1) and Section 3 (Chang's large-spectrum bound) of Thomas F.
Bloom and Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"*
(`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Global $L^p$-almost-periodicity (`almostPeriodicity_Lp_global`)**: for all real $p \ge 2$,
  $\varepsilon \in (0, 1)$, and subsets $A, L$ of a finite abelian group $G$ with
  $|A| \ge \alpha |G|$, there exists $T \subseteq G$ with
  $|T| \ge 0.99 (\alpha / 2)^{C p / \varepsilon^2} |G|$ such that for every $t \in T - T$,
  $\|\mu_A * 1_L(\cdot + t) - \mu_A * 1_L\|_{L^p(G)} \le
  \varepsilon \|\mu_A * 1_L\|_{L^{p/2}(G)}^{1/2} + \varepsilon^2$.
- **Chang's large-spectrum bound (`chang_dissociated_card_le`)**: any additively dissociated
  subset $D \subseteq \mathrm{Spec}_\delta(X)$ satisfies $|D| \le 4 \delta^{-2} \log(|G| / |X|)$.

## Main declarations

- `Papers.arxiv_1810_12791.almostPeriodicity_Lp_global`
- `Papers.arxiv_1810_12791.chang_dissociated_card_le`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Appendix A, Theorem A.1 (`\label{thm:Lp-ap}`, lines 681–684): `almostPeriodicity_Lp_global`.
- Section 3 (`thm:Lp`, lines 215–221): `chang_dissociated_card_le`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Global $L^p$-Almost-Periodicity (`thm:Lp-ap`, Theorem A.1) -/

private lemma khintchineUpperConst_sq_le_two_mul {p : ℝ} (hp : 2 ≤ p) :
    Real.sqrt p ^ 2 ≤ 2 * p := by
  rw [Real.sq_sqrt (by linarith)]
  linarith

private lemma half_exp_add_exp_neg_le_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hsum (y : ℝ) :
      ∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    rw [show Finset.range 4 = Finset.range (3 + 1) from rfl, Finset.sum_range_succ,
      show Finset.range 3 = Finset.range (2 + 1) from rfl, Finset.sum_range_succ,
      show Finset.range 2 = Finset.range (1 + 1) from rfl, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [show Nat.factorial 0 = 1 from rfl, show Nat.factorial 1 = 1 from rfl,
      show Nat.factorial 2 = 2 from rfl, show Nat.factorial 3 = 6 from rfl]
    push_cast
    ring
  have hax : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have hanx : |-x| ≤ 1 := by rwa [abs_neg]
  have hb1 := Real.exp_bound hax (by norm_num : 0 < 4)
  have hb2 := Real.exp_bound hanx (by norm_num : 0 < 4)
  rw [abs_of_nonneg hx0] at hb1
  rw [abs_neg, abs_of_nonneg hx0] at hb2
  have h1 : Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ≤ x ^ 4 * (5 / 96) := by
    rw [hsum x, show Nat.factorial 4 = 24 from rfl] at hb1
    have h := (le_abs_self _).trans hb1
    norm_num [Nat.succ_eq_add_one] at h
    linarith
  have h2 : Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ≤ x ^ 4 * (5 / 96) := by
    have hpoly : 1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 =
        1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by ring
    rw [hsum (-x), hpoly, show Nat.factorial 4 = 24 from rfl] at hb2
    have h := (le_abs_self _).trans hb2
    norm_num [Nat.succ_eq_add_one] at h
    linarith
  have havg : (Real.exp x + Real.exp (-x)) / 2 ≤ 1 + x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
    linarith
  have hexp : 1 + x ^ 2 / 2 + x ^ 4 / 16 ≤ Real.exp (x ^ 2 / 2) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x ^ 2 / 4)
      (by linarith [Real.add_one_le_exp (x ^ 2 / 4)] : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4)) 2
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have harg : x ^ 2 / 4 + x ^ 2 / 4 = x ^ 2 / 2 := by ring
    rw [harg] at hsq
    linarith [show (1 + x ^ 2 / 4) ^ 2 = 1 + x ^ 2 / 2 + x ^ 4 / 16 by ring]
  have hx4 : 0 ≤ x ^ 4 := by positivity
  linarith

private lemma half_exp_add_exp_neg_le (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x →
      (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have h := hnonneg (-u) (neg_nonneg.2 hu)
      rw [neg_neg, neg_sq, add_comm] at h
      exact h
  intro x hx
  have hstep : ∀ y : ℝ,
      (Real.exp (y / 2) + Real.exp (-(y / 2))) / 2 ≤ Real.exp ((y / 2) ^ 2 / 2) →
      (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    have hsq := pow_le_pow_left₀ (by positivity) hy 2
    have hlhs : ((Real.exp (y / 2) + Real.exp (-(y / 2))) / 2) ^ 2 =
        ((Real.exp y + Real.exp (-y)) / 2 + 1) / 2 := by
      have h1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ((Real.exp (y / 2) + Real.exp (-(y / 2))) / 2) ^ 2
          = (Real.exp (y / 2) * Real.exp (y / 2) +
              2 * (Real.exp (y / 2) * Real.exp (-(y / 2))) +
              Real.exp (-(y / 2)) * Real.exp (-(y / 2))) / 4 := by ring
        _ = ((Real.exp y + Real.exp (-y)) / 2 + 1) / 2 := by rw [h1, h2, h3]; ring
    rw [hlhs] at hsq
    set A : ℝ := Real.exp ((y / 2) ^ 2 / 2)
    have hA4 : A ^ 4 = Real.exp (y ^ 2 / 2) := by
      dsimp [A]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hpoly : 2 * A ^ 2 - 1 ≤ A ^ 4 := by nlinarith [sq_nonneg (A ^ 2 - 1)]
    linarith
  rcases le_total x 1 with hx1 | hx1
  · exact half_exp_add_exp_neg_le_of_le_one hx hx1
  · rcases le_total x 2 with hx2 | hx2
    · exact hstep x (half_exp_add_exp_neg_le_of_le_one (by linarith) (by linarith))
    · have hneg : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
      have hquad : x ≤ x ^ 2 / 2 := by nlinarith
      exact (by linarith : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp x).trans
        (Real.exp_le_exp.2 hquad)

private lemma expect_exp_rademacher_le {k : ℕ} (t : ℝ) (d : Fin k → ℝ) :
    (𝔼 σ : Fin k → ℤˣ, Real.exp (t * ∑ j : Fin k, (σ j : ℝ) * d j)) ≤
      Real.exp (t ^ 2 * (∑ j : Fin k, d j ^ 2) / 2) := by
  have hprod_exp (σ : Fin k → ℤˣ) :
      Real.exp (t * ∑ j : Fin k, (σ j : ℝ) * d j) =
        ∏ j : Fin k, Real.exp (t * (σ j : ℝ) * d j) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  simp_rw [hprod_exp]
  rw [Fintype.expect_eq_sum_div_card,
    ← Fintype.prod_sum (fun j (s : ℤˣ) ↦ Real.exp (t * (s : ℝ) * d j))]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or s
  have hcard_z : Fintype.card ℤˣ = 2 := by
    rw [← Finset.card_univ, huniv, Finset.card_pair (by decide : (1 : ℤˣ) ≠ -1)]
  have hcard : (Fintype.card (Fin k → ℤˣ) : ℝ) = ∏ _j : Fin k, (2 : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_z]
    simp
  rw [hcard, ← Finset.prod_div_distrib]
  have hsum_z (j : Fin k) :
      (∑ s : ℤˣ, Real.exp (t * (s : ℝ) * d j)) / 2 =
        (Real.exp (t * d j) + Real.exp (-(t * d j))) / 2 := by
    rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      neg_mul]
  have hprod_le : ∀ s : Finset (Fin k),
      0 ≤ ∏ j ∈ s, (Real.exp (t * d j) + Real.exp (-(t * d j))) / 2 ∧
      ∏ j ∈ s, (Real.exp (t * d j) + Real.exp (-(t * d j))) / 2 ≤
        ∏ j ∈ s, Real.exp ((t * d j) ^ 2 / 2) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ⟨mul_nonneg (by positivity) ih.1,
        mul_le_mul (half_exp_add_exp_neg_le _) ih.2 ih.1 (Real.exp_nonneg _)⟩
  calc ∏ j : Fin k, (∑ s : ℤˣ, Real.exp (t * (s : ℝ) * d j)) / 2
      = ∏ j : Fin k, (Real.exp (t * d j) + Real.exp (-(t * d j))) / 2 :=
        Finset.prod_congr rfl fun j _ ↦ hsum_z j
    _ ≤ ∏ j : Fin k, Real.exp ((t * d j) ^ 2 / 2) := (hprod_le Finset.univ).2
    _ = Real.exp (∑ j : Fin k, (t * d j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ j : Fin k, d j ^ 2) / 2) := by
        congr 1
        rw [← Finset.sum_div, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rpow_le_rpow_div_exp_mul_exp {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    u ^ p ≤ p ^ p * Real.exp (-p) * Real.exp u := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [Real.zero_rpow hp.ne']; positivity
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hupos hp)
    have hmul : p * Real.log (u / p) ≤ u - p := by
      have h1 := mul_le_mul_of_nonneg_left hlog hp.le
      rwa [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at h1
    have hlog_u : p * Real.log u ≤ p * Real.log p + (-p) + u := by
      rw [Real.log_div hupos.ne' hp.ne', mul_sub] at hmul
      linarith
    have hexp := Real.exp_le_exp.2 hlog_u
    rw [Real.exp_add, Real.exp_add, mul_comm p (Real.log u), ← Real.rpow_def_of_pos hupos,
      mul_comm p (Real.log p), ← Real.rpow_def_of_pos hp] at hexp
    exact hexp

private lemma khintchine_upper_rpow {k : ℕ} {p : ℝ} (hp : 2 ≤ p) (d : Fin k → ℝ) :
    (𝔼 σ : Fin k → ℤˣ, |∑ j : Fin k, (σ j : ℝ) * d j| ^ p) ≤
      (Real.sqrt p) ^ p * (∑ j : Fin k, d j ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  set σ2 : ℝ := ∑ j : Fin k, d j ^ 2
  have hσ2_nn : 0 ≤ σ2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hσ2_nn with hσ2_0 | hσ2_pos
  · have hd0 : ∀ j : Fin k, d j = 0 := fun j ↦ by
      have hsq0 : d j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (d i)).1
          hσ2_0.symm j (mem_univ j)
      exact sq_eq_zero_iff.1 hsq0
    have h0 : (𝔼 σ : Fin k → ℤˣ, |∑ j : Fin k, (σ j : ℝ) * d j| ^ p) = 0 := by
      simp [hd0, Real.zero_rpow hp0.ne']
    rw [h0]; positivity
  · set t : ℝ := Real.sqrt (p / σ2)
    have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hp0 hσ2_pos)
    have ht_sq : t ^ 2 = p / σ2 := Real.sq_sqrt (div_nonneg hp0.le hσ2_pos.le)
    have hpt (σ : Fin k → ℤˣ) :
        t ^ p * |∑ j : Fin k, (σ j : ℝ) * d j| ^ p ≤
          p ^ p * Real.exp (-p) *
            (Real.exp (t * ∑ j : Fin k, (σ j : ℝ) * d j) +
              Real.exp ((-t) * ∑ j : Fin k, (σ j : ℝ) * d j)) := by
      rw [← Real.mul_rpow ht_pos.le (abs_nonneg _)]
      refine (rpow_le_rpow_div_exp_mul_exp hp0 (mul_nonneg ht_pos.le (abs_nonneg _))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total 0 (∑ j : Fin k, (σ j : ℝ) * d j) with hs | hs
      · rw [abs_of_nonneg hs]
        linarith [Real.exp_pos ((-t) * ∑ j : Fin k, (σ j : ℝ) * d j)]
      · rw [abs_of_nonpos hs, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (t * ∑ j : Fin k, (σ j : ℝ) * d j)]
    have hexp_avg :
        t ^ p * (𝔼 σ : Fin k → ℤˣ, |∑ j : Fin k, (σ j : ℝ) * d j| ^ p) ≤
          2 * p ^ p * Real.exp (-p) * Real.exp (p / 2) := by
      have h1 := Finset.expect_le_expect (s := univ) fun σ _ ↦ hpt σ
      rw [← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_add_distrib] at h1
      have hpos_t := expect_exp_rademacher_le t d
      have hneg_t := expect_exp_rademacher_le (-t) d
      have harg : t ^ 2 * (∑ j : Fin k, d j ^ 2) / 2 = p / 2 := by
        change t ^ 2 * σ2 / 2 = p / 2
        rw [ht_sq, div_mul_cancel₀ _ hσ2_pos.ne']
      rw [harg] at hpos_t
      rw [neg_sq, harg] at hneg_t
      calc t ^ p * (𝔼 σ : Fin k → ℤˣ, |∑ j : Fin k, (σ j : ℝ) * d j| ^ p)
          ≤ p ^ p * Real.exp (-p) * (Real.exp (p / 2) + Real.exp (p / 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add hpos_t hneg_t) (by positivity))
        _ = 2 * p ^ p * Real.exp (-p) * Real.exp (p / 2) := by ring
    have htp_eq : t ^ p = p ^ (p / 2) / σ2 ^ (p / 2) := by
      rw [show t ^ p = (t ^ 2) ^ (p / 2) by
        rw [← Real.rpow_two t, ← Real.rpow_mul ht_pos.le]; congr 1; ring]
      rw [ht_sq, Real.div_rpow hp0.le hσ2_pos.le]
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have h2e : 2 * Real.exp (-p) * Real.exp (p / 2) ≤ 1 := by
      rw [mul_assoc, ← Real.exp_add, show -p + p / 2 = -(p / 2) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ Real.exp 1 := Real.add_one_le_exp 1
        _ ≤ Real.exp (p / 2) := Real.exp_le_exp.2 (by linarith)
    have hpp : p ^ p = (Real.sqrt p) ^ p * p ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      congr 1; ring
    refine le_of_mul_le_mul_left (hexp_avg.trans ?_) htp_pos
    rw [htp_eq, hpp]
    have hcancel :
        p ^ (p / 2) / σ2 ^ (p / 2) * ((Real.sqrt p) ^ p * σ2 ^ (p / 2)) =
          (Real.sqrt p) ^ p * p ^ (p / 2) := by
      have hσp : σ2 ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hσ2_pos _).ne'
      calc p ^ (p / 2) / σ2 ^ (p / 2) * ((Real.sqrt p) ^ p * σ2 ^ (p / 2))
          = (Real.sqrt p) ^ p * (p ^ (p / 2) * (σ2 ^ (p / 2) / σ2 ^ (p / 2))) := by ring
        _ = (Real.sqrt p) ^ p * p ^ (p / 2) := by rw [div_self hσp, mul_one]
    rw [hcancel]
    have hrew : 2 * ((Real.sqrt p) ^ p * p ^ (p / 2)) * Real.exp (-p) * Real.exp (p / 2) =
        (2 * Real.exp (-p) * Real.exp (p / 2)) * ((Real.sqrt p) ^ p * p ^ (p / 2)) := by ring
    rw [hrew]
    exact mul_le_of_le_one_left (by positivity) h2e

private lemma rpow_expect_abs_le_expect_rpow {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |𝔼 a, f a| ^ p ≤ 𝔼 a, |f a| ^ p := by
  have h1 : |𝔼 a, f a| ≤ 𝔼 a, |f a| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have h2 : (𝔼 a, |f a|) ^ p ≤ 𝔼 a, |f a| ^ p := by
    have hm := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹)
      (fun a ↦ |f a|) (fun _ _ ↦ inv_nonneg.2 hcard.le)
      (by simp) (fun _ _ ↦ abs_nonneg _) hp
    simpa only [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hm
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (zero_le_one.trans hp)).trans h2

private lemma expect_add_rpow_le {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ} (hr : 1 ≤ r)
    (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, (f i + g i) ^ r) ^ (1 / r) ≤
      (𝔼 i, f i ^ r) ^ (1 / r) + (𝔼 i, g i ^ r) ^ (1 / r) := by
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) ^ (1 / r) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _
  have h := Real.Lp_add_le_of_nonneg (s := univ) hr (fun i _ ↦ hf i) (fun i _ ↦ hg i)
  have hdiv (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
      (∑ i : ι, u i ^ r) ^ (1 / r) / (Fintype.card ι : ℝ) ^ (1 / r) =
        (𝔼 i : ι, u i ^ r) ^ (1 / r) := by
    rw [← Real.div_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) _) (Nat.cast_nonneg _),
      Fintype.expect_eq_sum_div_card]
  rw [← hdiv (fun i ↦ f i + g i) (fun i ↦ add_nonneg (hf i) (hg i)), ← hdiv f hf, ← hdiv g hg,
    ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

private lemma rademacher_symmetrization_rpow {k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (X : Fin k → A → ℝ) (hX : ∀ j, 𝔼 y : A, X j y = 0) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 a : Fin k → A, |∑ j, X j (a j)| ^ p) ≤
      𝔼 a : Fin k → A, 𝔼 b : Fin k → A, 𝔼 σ : Fin k → ℤˣ,
        |∑ j, (σ j : ℝ) * (X j (a j) - X j (b j))| ^ p := by
  have hzero_b : (𝔼 b : Fin k → A, ∑ j, X j (b j)) = 0 := by
    rw [Finset.expect_sum_comm]
    refine sum_eq_zero fun j _ ↦ ?_
    let e := Equiv.piSplitAt j (fun _ : Fin k ↦ A)
    rw [Fintype.expect_equiv e (fun b ↦ X j (b j)) (fun q ↦ X j q.1) (fun _ ↦ rfl),
      ← univ_product_univ, Finset.expect_product]
    dsimp only
    simp only [hX j, Finset.expect_const univ_nonempty]
  have hstep1 (a : Fin k → A) :
      |∑ j, X j (a j)| ^ p ≤ 𝔼 b : Fin k → A, |∑ j, (X j (a j) - X j (b j))| ^ p := by
    have heq : (∑ j, X j (a j)) = 𝔼 b : Fin k → A, ∑ j, (X j (a j) - X j (b j)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.expect_sub_distrib,
        Finset.expect_const univ_nonempty, hzero_b, sub_zero]
    rw [heq]; exact rpow_expect_abs_le_expect_rpow _ hp
  let swap (σ : Fin k → ℤˣ) : (Fin k → A) × (Fin k → A) ≃ (Fin k → A) × (Fin k → A) :=
    { toFun := fun q ↦ (fun j ↦ if σ j = 1 then q.1 j else q.2 j,
        fun j ↦ if σ j = 1 then q.2 j else q.1 j)
      invFun := fun q ↦ (fun j ↦ if σ j = 1 then q.1 j else q.2 j,
        fun j ↦ if σ j = 1 then q.2 j else q.1 j)
      left_inv := fun ⟨a, b⟩ ↦ by ext j <;> dsimp <;> split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by ext j <;> dsimp <;> split_ifs <;> rfl }
  have hsign (σ : Fin k → ℤˣ) :
      (𝔼 a : Fin k → A, 𝔼 b : Fin k → A, |∑ j, (X j (a j) - X j (b j))| ^ p) =
        𝔼 a : Fin k → A, 𝔼 b : Fin k → A, |∑ j, (σ j : ℝ) * (X j (a j) - X j (b j))| ^ p := by
    have hprod := Fintype.expect_equiv (swap σ)
      (fun q : (Fin k → A) × (Fin k → A) ↦ |∑ j, (X j (q.1 j) - X j (q.2 j))| ^ p)
      (fun q : (Fin k → A) × (Fin k → A) ↦
        |∑ j, (σ j : ℝ) * (X j (q.1 j) - X j (q.2 j))| ^ p) (fun ⟨a, b⟩ ↦ by
        congr 2; refine sum_congr rfl fun j _ ↦ ?_
        rcases Int.units_eq_one_or (σ j) with hσ | hσ
        · simp [swap, hσ]
        · have h1 : (swap σ (a, b)).1 j = b j := by
            change (if σ j = 1 then a j else b j) = b j
            rw [hσ]; exact ite_eq_right_iff.2 fun h ↦ absurd h (by decide)
          have h2 : (swap σ (a, b)).2 j = a j := by
            change (if σ j = 1 then b j else a j) = a j
            rw [hσ]; exact ite_eq_right_iff.2 fun h ↦ absurd h (by decide)
          rw [h1, h2, hσ]
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          ring)
    simpa only [← univ_product_univ, Finset.expect_product] using hprod
  calc (𝔼 a : Fin k → A, |∑ j, X j (a j)| ^ p)
      ≤ 𝔼 a : Fin k → A, 𝔼 b : Fin k → A, |∑ j, (X j (a j) - X j (b j))| ^ p :=
        Finset.expect_le_expect fun a _ ↦ hstep1 a
    _ = 𝔼 σ : Fin k → ℤˣ, 𝔼 a : Fin k → A, 𝔼 b : Fin k → A,
          |∑ j, (σ j : ℝ) * (X j (a j) - X j (b j))| ^ p := by
        simp_rw [← hsign]; rw [Finset.expect_const univ_nonempty]
    _ = 𝔼 a : Fin k → A, 𝔼 b : Fin k → A, 𝔼 σ : Fin k → ℤˣ,
          |∑ j, (σ j : ℝ) * (X j (a j) - X j (b j))| ^ p := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun _ _ ↦ ?_
        rw [Finset.expect_comm]

private lemma quad_bootstrap_le {M A B : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (h : M ≤ A + B * Real.sqrt M) : M ≤ 2 * A + 4 * B ^ 2 := by
  rcases le_total M (2 * A) with hle | hgt
  · linarith [sq_nonneg B]
  · have hsq : (M / 2) ^ 2 ≤ (B * Real.sqrt M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt hM] at hsq
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · positivity
    · nlinarith

private lemma empirical_conv_rpow_bootstrap {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (A L : Finset G) (hA : A.Nonempty) {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p) :
    (𝔼 a : Fin k → A, normLP (fun x ↦
        (1 / (k : ℝ)) * ∑ j : Fin k, indFn L (x - (a j).1) -
          addConv (normMeasFn A) (indFn L) x) univ p ^ p) ^ (1 / p) ≤
      (2 * Real.sqrt 8 * Real.sqrt p / Real.sqrt k) *
        (normLP (addConv (normMeasFn A) (indFn L)) univ (p / 2)) ^ (1 / 2 : ℝ) +
      16 * Real.sqrt p ^ 2 / k := by
  have : Nonempty A := hA.to_subtype
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hr : 1 ≤ p / 2 := by linarith
  have hr0 : 0 < p / 2 := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set g : G → ℝ := addConv (normMeasFn A) (indFn L)
  set gEmp : (Fin k → A) → G → ℝ := fun a x ↦
    (1 / (k : ℝ)) * ∑ j : Fin k, indFn L (x - (a j).1)
  have hg_eq (x : G) : g x = 𝔼 y : A, indFn L (x - y.1) := by
    calc g x = addConv (indFn L) (normMeasFn A) x := by
          dsimp [g]; rw [addConv_comm]
      _ = 𝔼 t ∈ A, indFn L (x - t) := addConv_indFn_normMeasFn_eq_expect L A x
      _ = (∑ t ∈ A, indFn L (x - t)) / (#A : ℝ) :=
          Finset.expect_eq_sum_div_card A (fun t ↦ indFn L (x - t))
      _ = (∑ y : A, indFn L (x - y.1)) / (Fintype.card A : ℝ) := by
          rw [Finset.sum_coe_sort A (fun t ↦ indFn L (x - t)), Fintype.card_coe]
      _ = 𝔼 y : A, indFn L (x - y.1) :=
          (Fintype.expect_eq_sum_div_card (fun y : A ↦ indFn L (x - y.1))).symm
  have hg0 (x : G) : 0 ≤ g x := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg L) x
  have hg1 (x : G) : g x ≤ 1 := addConv_normMeasFn_le_one A L x
  set Bp : ℝ := Real.sqrt p
  have hBp_nn : 0 ≤ Bp := Real.sqrt_nonneg p
  set M : ℝ := (𝔼 a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p) ^ (1 / p)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (expect_nonneg fun _ _ ↦
    Real.rpow_nonneg (normLP_nonneg _ _ _) _) _
  have hM_rpow : M ^ p = 𝔼 x : G, 𝔼 a : Fin k → A, |gEmp a x - g x| ^ p := by
    dsimp [M]
    rw [← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (normLP_nonneg _ _ _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one, Finset.expect_comm]
    exact Finset.expect_congr rfl fun a _ ↦ normLP_rpow _ _ hp0
  have hpt_x (x : G) :
      (𝔼 a : Fin k → A, |gEmp a x - g x| ^ p) ≤
        Bp ^ p * 𝔼 a : Fin k → A, 𝔼 b : Fin k → A,
          ((8 * g x + 2 * |gEmp a x - g x| + 2 * |gEmp b x - g x|) / k) ^ (p / 2) := by
    let X : Fin k → A → ℝ := fun _ y ↦ (1 / (k : ℝ)) * (indFn L (x - y.1) - g x)
    have hX_mean (j : Fin k) : (𝔼 y : A, X j y) = 0 := by
      simp only [X, ← Finset.mul_expect, Finset.expect_sub_distrib,
        Finset.expect_const univ_nonempty, hg_eq x, sub_self, mul_zero]
    have hsum_X (a : Fin k → A) : ∑ j, X j (a j) = gEmp a x - g x := by
      simp only [X, gEmp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']
    have hsym := rademacher_symmetrization_rpow X hX_mean hp1
    simp_rw [hsum_X] at hsym
    refine hsym.trans ?_
    rw [Finset.mul_expect]; refine Finset.expect_le_expect fun a _ ↦ ?_
    rw [Finset.mul_expect]; refine Finset.expect_le_expect fun b _ ↦ ?_
    let d : Fin k → ℝ := fun j ↦ X j (a j) - X j (b j)
    have hkh_p := khintchine_upper_rpow hp d
    have hsq_y (y : Fin k → A) :
        ∑ j : Fin k, X j (y j) ^ 2 ≤ (2 * g x + |gEmp y x - g x|) / k := by
      have hterm (j : Fin k) :
          X j (y j) ^ 2 ≤ (1 / (k : ℝ) ^ 2) * (indFn L (x - (y j).1) + g x) := by
        dsimp [X]
        have hu0 : 0 ≤ indFn L (x - (y j).1) := indFn_nonneg L _
        have hu1 : indFn L (x - (y j).1) ≤ 1 := indFn_le_one L _
        have hsq1 : (indFn L (x - (y j).1) - g x) ^ 2 ≤ indFn L (x - (y j).1) + g x := by
          nlinarith [hg0 x, hg1 x]
        calc ((1 / (k : ℝ)) * (indFn L (x - (y j).1) - g x)) ^ 2
            = (1 / (k : ℝ) ^ 2) * (indFn L (x - (y j).1) - g x) ^ 2 := by ring
          _ ≤ (1 / (k : ℝ) ^ 2) * (indFn L (x - (y j).1) + g x) :=
              mul_le_mul_of_nonneg_left hsq1 (by positivity)
      calc ∑ j : Fin k, X j (y j) ^ 2
          ≤ ∑ j : Fin k, (1 / (k : ℝ) ^ 2) * (indFn L (x - (y j).1) + g x) :=
            sum_le_sum fun j _ ↦ hterm j
        _ = (gEmp y x + g x) / k := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gEmp]
            field_simp [hk_pos.ne']
        _ ≤ (2 * g x + |gEmp y x - g x|) / k := by
            exact div_le_div_of_nonneg_right (by linarith [le_abs_self (gEmp y x - g x)]) hk_pos.le
    have hd_sum : ∑ j : Fin k, d j ^ 2 ≤
        (8 * g x + 2 * |gEmp a x - g x| + 2 * |gEmp b x - g x|) / k := by
      have h1 : ∑ j : Fin k, d j ^ 2 ≤ 2 * ∑ j, X j (a j) ^ 2 + 2 * ∑ j, X j (b j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_le_sum fun j _ ↦ by dsimp [d]; nlinarith [sq_nonneg (X j (a j) + X j (b j))]
      linarith [hsq_y a, hsq_y b,
        show 2 * ((2 * g x + |gEmp a x - g x|) / k) + 2 * ((2 * g x + |gEmp b x - g x|) / k) =
          (8 * g x + 2 * |gEmp a x - g x| + 2 * |gEmp b x - g x|) / k by ring]
    refine hkh_p.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) hd_sum hr0.le
  have hM_sq : M ^ 2 ≤ (Bp ^ 2 / k) * (8 * normLP g univ (p / 2) + 4 * M) := by
    let ι := G × (Fin k → A) × (Fin k → A)
    let f₁ : ι → ℝ := fun q ↦ 8 * g q.1
    let f₂ : ι → ℝ := fun q ↦ 2 * |gEmp q.2.1 q.1 - g q.1|
    let f₃ : ι → ℝ := fun q ↦ 2 * |gEmp q.2.2 q.1 - g q.1|
    have hm1 := expect_add_rpow_le hr (fun q ↦ f₁ q + f₂ q) f₃
      (fun q ↦ add_nonneg (mul_nonneg (by norm_num) (hg0 q.1)) (by positivity))
      (fun _ ↦ by positivity)
    have hm2 := expect_add_rpow_le hr f₁ f₂
      (fun q ↦ mul_nonneg (by norm_num) (hg0 q.1)) (fun _ ↦ by positivity)
    have hexp_f1 : (𝔼 q : ι, f₁ q ^ (p / 2)) ^ (1 / (p / 2)) = 8 * normLP g univ (p / 2) := by
      have h1 : ∀ q : ι, f₁ q ^ (p / 2) = (8 : ℝ) ^ (p / 2) * ‖g q.1‖ ^ (p / 2) := fun q ↦ by
        simp only [f₁, Real.norm_eq_abs, abs_of_nonneg (hg0 q.1),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (hg0 q.1)]
      simp only [ι, h1, ← univ_product_univ, Finset.expect_product, ← Finset.mul_expect,
        Finset.expect_const univ_nonempty]
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), mul_one_div_cancel hr0.ne',
        Real.rpow_one, normLP_def, one_div, inv_div]
    have hexp_emp (s : ι → Fin k → A) (hs : ∀ g₀ : G × (Fin k → A) → ℝ,
        (𝔼 q : ι, g₀ (q.1, s q)) = 𝔼 p₀ : G × (Fin k → A), g₀ p₀) :
        (𝔼 q : ι, (2 * |gEmp (s q) q.1 - g q.1|) ^ (p / 2)) ^ (1 / (p / 2)) ≤ 2 * M := by
      have h1 : ∀ q : ι, (2 * |gEmp (s q) q.1 - g q.1|) ^ (p / 2) =
          (2 : ℝ) ^ (p / 2) * |gEmp (s q) q.1 - g q.1| ^ (p / 2) :=
        fun q ↦ Real.mul_rpow zero_le_two (abs_nonneg _)
      simp_rw [h1, ← Finset.mul_expect]
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
        (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hr0.ne', Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [hs fun p₀ ↦ |gEmp p₀.2 p₀.1 - g p₀.1| ^ (p / 2)]
      have hmono := normLP_mono (fun p₀ : G × (Fin k → A) ↦ gEmp p₀.2 p₀.1 - g p₀.1)
        univ hr0 (by linarith : p / 2 ≤ p)
      have hM_eq : (𝔼 x : G, 𝔼 a : Fin k → A, |gEmp a x - g x| ^ p) ^ p⁻¹ = M := by
        rw [← hM_rpow, ← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
      rw [← hM_eq]
      simpa only [normLP_def, Real.norm_eq_abs, one_div, inv_div, ← univ_product_univ,
        Finset.expect_product] using hmono
    have hexp_f2 := hexp_emp (fun q ↦ q.2.1) fun g₀ ↦ by
      simp only [ι, ← univ_product_univ, Finset.expect_product, Finset.expect_const univ_nonempty]
    have hexp_f3 := hexp_emp (fun q ↦ q.2.2) fun g₀ ↦ by
      simp only [ι, ← univ_product_univ, Finset.expect_product, Finset.expect_const univ_nonempty]
    have hsum_nn : 0 ≤ 𝔼 q : ι, (f₁ q + f₂ q + f₃ q) ^ (p / 2) :=
      expect_nonneg fun q _ ↦ Real.rpow_nonneg
        (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hg0 q.1)) (by positivity))
          (by positivity)) _
    have htotal : M ^ p ≤
        (Bp ^ 2 / k) ^ (p / 2) * (8 * normLP g univ (p / 2) + 4 * M) ^ (p / 2) := by
      have hbp_eq : Bp ^ p = (Bp ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_two Bp, ← Real.rpow_mul hBp_nn, two_mul, add_halves]
      have hsum_all : M ^ p ≤
          (Bp ^ 2 / k) ^ (p / 2) * 𝔼 q : ι, (f₁ q + f₂ q + f₃ q) ^ (p / 2) := by
        have hdiv_rpow (x : G) (a b : Fin k → A) :
            ((f₁ (x, a, b) + f₂ (x, a, b) + f₃ (x, a, b)) / k) ^ (p / 2) =
              (f₁ (x, a, b) + f₂ (x, a, b) + f₃ (x, a, b)) ^ (p / 2) / (k : ℝ) ^ (p / 2) := by
          dsimp only [f₁, f₂, f₃]
          exact Real.div_rpow (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hg0 x))
            (by positivity)) (by positivity)) hk_pos.le (p / 2)
        calc M ^ p
            = 𝔼 x : G, 𝔼 a : Fin k → A, |gEmp a x - g x| ^ p := hM_rpow
          _ ≤ 𝔼 x : G, Bp ^ p * 𝔼 a : Fin k → A, 𝔼 b : Fin k → A,
                ((f₁ (x, a, b) + f₂ (x, a, b) + f₃ (x, a, b)) / k) ^ (p / 2) :=
              Finset.expect_le_expect fun x _ ↦ hpt_x x
          _ = (Bp ^ 2 / k) ^ (p / 2) * 𝔼 q : ι, (f₁ q + f₂ q + f₃ q) ^ (p / 2) := by
              dsimp only [ι]
              simp_rw [hdiv_rpow, ← Finset.expect_div, ← Finset.mul_expect,
                ← univ_product_univ, Finset.expect_product, hbp_eq,
                div_eq_mul_inv, Real.mul_rpow (sq_nonneg Bp) (inv_nonneg.2 hk_pos.le)]
              rw [← Finset.expect_mul, Real.inv_rpow hk_pos.le]
              ring
      refine hsum_all.trans (mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (div_nonneg (sq_nonneg Bp) hk_pos.le) _))
      have hmink : (𝔼 q : ι, (f₁ q + f₂ q + f₃ q) ^ (p / 2)) ^ (1 / (p / 2)) ≤
          8 * normLP g univ (p / 2) + 4 * M := by linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmink hr0.le
      rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
    have hcoeff_nn : 0 ≤ Bp ^ 2 / k := div_nonneg (sq_nonneg Bp) hk_pos.le
    have hlin_nn : 0 ≤ 8 * normLP g univ (p / 2) + 4 * M :=
      add_nonneg (mul_nonneg (by norm_num) (normLP_nonneg _ _ _)) (mul_nonneg (by norm_num) hM_nn)
    have hpow2 : (M ^ 2) ^ (p / 2) ≤
        ((Bp ^ 2 / k) * (8 * normLP g univ (p / 2) + 4 * M)) ^ (p / 2) := by
      rwa [← Real.rpow_two M, ← Real.rpow_mul hM_nn, two_mul, add_halves,
        Real.mul_rpow hcoeff_nn hlin_nn]
    exact (Real.rpow_le_rpow_iff (sq_nonneg M) (mul_nonneg hcoeff_nn hlin_nn) hr0).1 hpow2
  have hlin_nn : 0 ≤ 8 * normLP g univ (p / 2) + 4 * M :=
    add_nonneg (mul_nonneg (by norm_num) (normLP_nonneg _ _ _)) (mul_nonneg (by norm_num) hM_nn)
  have hsqrt_M : M ≤ (Real.sqrt 8 * Bp / Real.sqrt k) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) +
      (2 * Bp / Real.sqrt k) * Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM_sq
    rw [Real.sqrt_sq hM_nn, Real.sqrt_mul (div_nonneg (sq_nonneg Bp) hk_pos.le),
      Real.sqrt_div (sq_nonneg Bp), Real.sqrt_sq hBp_nn] at h1
    have h2 : Real.sqrt (8 * normLP g univ (p / 2) + 4 * M) ≤
        Real.sqrt 8 * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + 2 * Real.sqrt M := by
      rw [← Real.sqrt_eq_rpow]
      have hsq_le : Real.sqrt (8 * normLP g univ (p / 2) + 4 * M) ^ 2 ≤
          (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) + 2 * Real.sqrt M) ^ 2 := by
        rw [Real.sq_sqrt hlin_nn]
        have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
        have hsqg : Real.sqrt (normLP g univ (p / 2)) ^ 2 = normLP g univ (p / 2) :=
          Real.sq_sqrt (normLP_nonneg _ _ _)
        have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
        have hexp : (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) + 2 * Real.sqrt M) ^ 2 =
            8 * normLP g univ (p / 2) + 4 * M +
              4 * (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) * Real.sqrt M) := by
          calc (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) + 2 * Real.sqrt M) ^ 2
              = Real.sqrt 8 ^ 2 * Real.sqrt (normLP g univ (p / 2)) ^ 2 + 4 * Real.sqrt M ^ 2 +
                  4 * (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) * Real.sqrt M) := by ring
            _ = 8 * normLP g univ (p / 2) + 4 * M +
                  4 * (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) * Real.sqrt M) := by
                rw [hsq8, hsqg, hsqM]
        have hcross : 0 ≤ 4 * (Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) * Real.sqrt M) :=
          mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _))
        linarith
      have hrhs_nn : 0 ≤ Real.sqrt 8 * Real.sqrt (normLP g univ (p / 2)) + 2 * Real.sqrt M :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs_nn).1 hsq_le
    have hfac_nn : 0 ≤ Bp / Real.sqrt k := div_nonneg hBp_nn (Real.sqrt_nonneg _)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hfac_nn).trans_eq ?_)
    ring
  have hA_nn : 0 ≤ (Real.sqrt 8 * Bp / Real.sqrt k) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBp_nn) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (normLP_nonneg _ _ _) _)
  have hboot := quad_bootstrap_le hM_nn hA_nn hsqrt_M
  refine hboot.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring

private lemma normLP_univ_translate_add {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (s : G) (p : ℝ) :
    normLP (fun x ↦ f (x + s)) univ p = normLP f univ p := by
  simp only [normLP_def]
  congr 1; exact Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl

/-- **Global $L^p$-almost-periodicity** (`\label{thm:Lp-ap}`, Theorem A.1): for all real $p \ge 2$,
$\varepsilon \in (0, 1)$, and subsets $A, L$ of a finite abelian group $G$ with
$|A| \ge \alpha |G|$, there is $T \subseteq G$ with
$|T| \ge 0.99 (\alpha / 2)^{C p / \varepsilon^2} |G|$ such that
$\|\mu_A * 1_L(\cdot + t) - \mu_A * 1_L\|_{L^p(G)} \le
\varepsilon \|\mu_A * 1_L\|_{L^{p/2}(G)}^{1/2} + \varepsilon^2$ for all $t \in T - T$. -/
theorem almostPeriodicity_Lp_global :
    ∃ C > 0, ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {p ε α : ℝ}, 2 ≤ p → ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (A L : Finset G), 0 < α → α * Fintype.card G ≤ #A →
      ∃ T : Finset G,
        0.99 * (α / 2) ^ (C * p / ε ^ 2) * Fintype.card G ≤ #T ∧
        ∀ t ∈ T - T,
          normLP (fun x ↦ addConv (normMeasFn A) (indFn L) (x + t) -
            addConv (normMeasFn A) (indFn L) x) Finset.univ p ≤
            ε * (normLP (addConv (normMeasFn A) (indFn L)) Finset.univ (p / 2)) ^ (1 / 2 : ℝ) +
              ε ^ 2 := by
  refine ⟨102401, by norm_num, ?_⟩
  intro G _ _ _ p ε α hp hε A L hα hA
  rcases isEmpty_or_nonempty G with hempty | hneG
  · refine ⟨∅, by simp, by simp⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hA_pos : (0 : ℝ) < #A := (mul_pos hα hG_pos).trans_le hA
  have hA_ne : A.Nonempty := card_pos.1 (Nat.cast_pos.1 hA_pos)
  have hα_le_one : α ≤ 1 := by
    have hcard : (#A : ℝ) ≤ Fintype.card G := Nat.cast_le.2 (card_le_univ A); nlinarith
  have : Nonempty A := hA_ne.to_subtype
  have hp0 : 0 < p := by linarith
  have hε0 : 0 < ε := hε.1
  set k : ℕ := max 1 ⌈102400 * p / ε ^ 2⌉₊
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hk_ge : 102400 * p / ε ^ 2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  set g : G → ℝ := addConv (normMeasFn A) (indFn L)
  set gEmp : (Fin k → A) → G → ℝ := fun a x ↦
    (1 / (k : ℝ)) * ∑ j : Fin k, indFn L (x - (a j).1)
  have hboot := empirical_conv_rpow_bootstrap A L hA_ne hk1 hp
  set Bp : ℝ := Real.sqrt p
  have hBp_pos : 0 < Bp := Real.sqrt_pos.2 hp0
  have hBp_sq : Bp ^ 2 ≤ 2 * p := khintchineUpperConst_sq_le_two_mul hp
  have hBp_le : Bp ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt (by linarith)
  have hc1 : 2 * Real.sqrt 8 * Bp / Real.sqrt k ≤ ε / 20 := by
    have hsqrt8 : Real.sqrt 8 ≤ 4 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrtk : 320 * Real.sqrt p / ε ≤ Real.sqrt k := by
      have hsq : (320 * Real.sqrt p / ε) ^ 2 ≤ k := by
        rw [div_pow, mul_pow, Real.sq_sqrt hp0.le]
        linarith [show (320 : ℝ) ^ 2 * p / ε ^ 2 = 102400 * p / ε ^ 2 by ring]
      have hnn : 0 ≤ 320 * Real.sqrt p / ε := by positivity
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
    have hnum : 2 * Real.sqrt 8 * Bp ≤ 8 * Real.sqrt (2 * p) := by
      nlinarith [hBp_pos, Real.sqrt_nonneg 8]
    have hsqrt2 : Real.sqrt (2 * p) ≤ 2 * Real.sqrt p := by
      rw [Real.sqrt_mul zero_le_two]
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      nlinarith [Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num), hsqrt4, Real.sqrt_nonneg p]
    rw [div_le_iff₀ (Real.sqrt_pos.2 hk_pos)]
    have h1 := mul_le_mul_of_nonneg_left hsqrtk (show (0 : ℝ) ≤ ε / 20 by positivity)
    have h2 : ε / 20 * (320 * Real.sqrt p / ε) = 16 * Real.sqrt p := by
      field_simp [hε0.ne']; norm_num
    linarith
  have hc2 : 16 * Bp ^ 2 / k ≤ ε ^ 2 / 20 := by
    rw [div_le_iff₀ hk_pos]
    have h1 := mul_le_mul_of_nonneg_left hk_ge (show (0 : ℝ) ≤ ε ^ 2 / 20 by positivity)
    have h2 : ε ^ 2 / 20 * (102400 * p / ε ^ 2) = 5120 * p := by
      field_simp [hε0.ne']; norm_num
    nlinarith [sq_pos_of_pos hε0]
  set η₀ : ℝ := (ε / 20) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε ^ 2 / 20
  have hη₀_pos : 0 < η₀ := by
    have : 0 ≤ (ε / 20) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (normLP_nonneg _ _ _) _)
    have : 0 < ε ^ 2 / 20 := by positivity
    dsimp [η₀]; linarith
  have hexp_le : (𝔼 a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p) ≤ η₀ ^ p := by
    have hM_le : (𝔼 a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p) ^ (1 / p) ≤ η₀ :=
      hboot.trans (add_le_add (mul_le_mul_of_nonneg_right hc1
        (Real.rpow_nonneg (normLP_nonneg _ _ _) _)) hc2)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (normLP_nonneg _ _ _) _) _)
      hM_le hp0.le
    rwa [← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (normLP_nonneg _ _ _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  let Good : Finset (Fin k → A) :=
    univ.filter fun a ↦ normLP (fun x ↦ gEmp a x - g x) univ p ≤ 10 * η₀
  have hGood_card : 0.99 * (#A : ℝ) ^ k ≤ #Good := by
    let Bad : Finset (Fin k → A) := univ \ Good
    have h10p : (100 : ℝ) ≤ (10 : ℝ) ^ p := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hp
      simpa [show (10 : ℝ) ^ (2 : ℝ) = 100 by norm_num] using h
    have hbad_sum : (#Bad : ℝ) * (100 * η₀ ^ p) ≤
        ∑ a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p := by
      calc (#Bad : ℝ) * (100 * η₀ ^ p)
          ≤ (#Bad : ℝ) * (10 * η₀) ^ p := by
            rw [Real.mul_rpow (by norm_num) hη₀_pos.le]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h10p (Real.rpow_nonneg hη₀_pos.le _)) (Nat.cast_nonneg _)
        _ = ∑ _a ∈ Bad, (10 * η₀) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Bad, normLP (fun x ↦ gEmp a x - g x) univ p ^ p := by
            refine sum_le_sum fun a ha ↦ ?_
            have hnot : ¬ normLP (fun x ↦ gEmp a x - g x) univ p ≤ 10 * η₀ := by
              simpa [Bad, Good] using ha
            exact Real.rpow_le_rpow (by positivity) (not_le.1 hnot).le hp0.le
        _ ≤ ∑ a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p :=
            sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (normLP_nonneg _ _ _) _
    have hsum_ub : ∑ a : Fin k → A, normLP (fun x ↦ gEmp a x - g x) univ p ^ p ≤
        (#A : ℝ) ^ k * η₀ ^ p := by
      rw [Fintype.expect_eq_sum_div_card] at hexp_le
      have hcard_eq : (Fintype.card (Fin k → A) : ℝ) = (#A : ℝ) ^ k := by simp
      rw [hcard_eq, div_le_iff₀ (pow_pos hA_pos k)] at hexp_le; linarith
    have hbad_le : (#Bad : ℝ) ≤ 0.01 * (#A : ℝ) ^ k := by
      have hηp : 0 < η₀ ^ p := Real.rpow_pos_of_pos hη₀_pos p; nlinarith
    have hsplit : (#Bad : ℝ) + (#Good : ℝ) = (#A : ℝ) ^ k := by
      have h := card_sdiff_add_card_eq_card (subset_univ Good)
      have h' : (#Bad : ℝ) + (#Good : ℝ) = (Fintype.card (Fin k → A) : ℝ) := by exact_mod_cast h
      simpa using h'
    linarith
  let shift (s : G) (a : Fin k → A) : Fin k → G := fun j ↦ s - (a j).1
  let Tz (z : Fin k → G) : Finset G := univ.filter fun s ↦ ∃ a ∈ Good, shift s a = z
  have hsum_Tz : ∑ z : Fin k → G, (#(Tz z) : ℝ) = (Fintype.card G : ℝ) * (#Good : ℝ) := by
    have hswap : ∑ z : Fin k → G, (#(Tz z) : ℝ) =
        ∑ s : G, ∑ z : Fin k → G, (if ∃ a ∈ Good, shift s a = z then (1 : ℝ) else 0) := by
      simp_rw [Tz, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap]
    have hinner (s : G) :
        (∑ z : Fin k → G, if ∃ a ∈ Good, shift s a = z then (1 : ℝ) else 0) = (#Good : ℝ) := by
      have hinj : Set.InjOn (shift s) (Good : Set (Fin k → A)) := fun a₁ _ a₂ _ heq ↦ by
        ext j; exact sub_right_injective (congrFun heq j)
      have heq_f : (univ.filter fun z : Fin k → G ↦ ∃ a ∈ Good, shift s a = z) =
          Good.image (shift s) := by ext z; simp
      rw [Finset.sum_boole, heq_f, Finset.card_image_of_injOn hinj]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hex_z : ∃ z₀ : Fin k → G,
      0.99 * (#A : ℝ) ^ k / (Fintype.card G : ℝ) ^ (k - 1) ≤ #(Tz z₀) := by
    by_contra hno; push Not at hno
    have hlt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin k → G)).Nonempty)
      fun z _ ↦ hno z
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, hsum_Tz] at hlt
    have hrhs : (Fintype.card G : ℝ) ^ k *
        (0.99 * (#A : ℝ) ^ k / (Fintype.card G : ℝ) ^ (k - 1)) =
        (Fintype.card G : ℝ) * (0.99 * (#A : ℝ) ^ k) := by
      have hpow : (Fintype.card G : ℝ) ^ k =
          (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [hpow]; field_simp [(pow_pos hG_pos (k - 1)).ne']
    nlinarith [mul_le_mul_of_nonneg_left hGood_card hG_pos.le]
  obtain ⟨z₀, hz₀⟩ := hex_z
  refine ⟨Tz z₀, ?_, ?_⟩
  · have hk_lt : (k : ℝ) ≤ 102401 * p / ε ^ 2 := by
      have hceil_lt : (⌈102400 * p / ε ^ 2⌉₊ : ℝ) < 102400 * p / ε ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ p / ε ^ 2 := by
        have : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]; linarith
      have hk_cast : (k : ℝ) = max 1 (⌈102400 * p / ε ^ 2⌉₊ : ℝ) := by exact_mod_cast rfl
      rw [hk_cast, max_le_iff]
      simp only [div_eq_mul_inv] at hceil_lt h1_le ⊢
      exact ⟨by linarith, by linarith⟩
    have hα2_pos : 0 < α / 2 := by linarith
    have hα2_le : α / 2 ≤ 1 := by linarith
    calc 0.99 * (α / 2) ^ (102401 * p / ε ^ 2) * Fintype.card G
        ≤ 0.99 * (α / 2) ^ (k : ℝ) * Fintype.card G := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (Nat.cast_nonneg _)
          exact Real.rpow_le_rpow_of_exponent_ge hα2_pos hα2_le hk_lt
      _ = 0.99 * (α / 2) ^ k * Fintype.card G := by rw [Real.rpow_natCast]
      _ ≤ 0.99 * α ^ k * Fintype.card G := by gcongr; linarith
      _ ≤ 0.99 * (#A / Fintype.card G) ^ k * Fintype.card G := by
          gcongr; rwa [le_div_iff₀ hG_pos]
      _ = 0.99 * (#A : ℝ) ^ k / (Fintype.card G : ℝ) ^ (k - 1) := by
          rw [div_pow]
          have hpow : (Fintype.card G : ℝ) ^ k =
              (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
          rw [hpow]; field_simp [hG_pos.ne', (pow_pos hG_pos (k - 1)).ne']
      _ ≤ #(Tz z₀) := hz₀
  · intro t ht
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := mem_sub.1 ht
    obtain ⟨a₁, ha₁_good, ha₁_eq⟩ := (mem_filter.1 hs₁).2
    obtain ⟨a₂, ha₂_good, ha₂_eq⟩ := (mem_filter.1 hs₂).2
    have hemp_eq (y : G) : gEmp a₂ (y + s₂) = gEmp a₁ (y + s₁) := by
      simp only [gEmp]; congr 2; ext j
      have hj1 : s₁ - (a₁ j).1 = z₀ j := congrFun ha₁_eq j
      have hj2 : s₂ - (a₂ j).1 = z₀ j := congrFun ha₂_eq j
      have harg : y + s₂ - (a₂ j).1 = y + s₁ - (a₁ j).1 := by
        calc y + s₂ - (a₂ j).1 = y + (s₂ - (a₂ j).1) := add_sub_assoc y s₂ (a₂ j).1
          _ = y + (s₁ - (a₁ j).1) := by rw [hj2, hj1]
          _ = y + s₁ - (a₁ j).1 := (add_sub_assoc y s₁ (a₁ j).1).symm
      rw [harg]
    have hshift_eq : normLP (fun x ↦ g (x + (s₁ - s₂)) - g x) univ p =
        normLP (fun y ↦ g (y + s₁) - g (y + s₂)) univ p := by
      simp only [normLP_def]; congr 1
      refine Fintype.expect_equiv (Equiv.subRight s₂) _ _ fun x ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_cancel, show x - s₂ + s₁ = x + (s₁ - s₂) by abel]
    have htri : normLP (fun y ↦ g (y + s₁) - g (y + s₂)) univ p ≤
        normLP (fun y ↦ g (y + s₁) - gEmp a₁ (y + s₁)) univ p +
          normLP (fun y ↦ gEmp a₂ (y + s₂) - g (y + s₂)) univ p := by
      have hsub : normLP (fun y ↦ g (y + s₁) - g (y + s₂)) univ p ≤
          normLP (fun y ↦ g (y + s₁) - gEmp a₁ (y + s₁)) univ p +
            normLP (fun y ↦ gEmp a₁ (y + s₁) - g (y + s₂)) univ p :=
        normLP_sub_le (fun y ↦ g (y + s₁)) (fun y ↦ gEmp a₁ (y + s₁))
          (fun y ↦ g (y + s₂)) univ (by linarith : 1 ≤ p)
      simpa only [hemp_eq] using hsub
    have ht1 : normLP (fun y ↦ g (y + s₁) - gEmp a₁ (y + s₁)) univ p ≤ 10 * η₀ := by
      have h1 : normLP (fun y ↦ g (y + s₁) - gEmp a₁ (y + s₁)) univ p =
          normLP (fun y ↦ gEmp a₁ (y + s₁) - g (y + s₁)) univ p := by
        simp only [normLP_def, Real.norm_eq_abs, abs_sub_comm]
      rw [h1, normLP_univ_translate_add (fun y ↦ gEmp a₁ y - g y) s₁ p]
      exact (mem_filter.1 ha₁_good).2
    have ht2 : normLP (fun y ↦ gEmp a₂ (y + s₂) - g (y + s₂)) univ p ≤ 10 * η₀ := by
      rw [normLP_univ_translate_add (fun y ↦ gEmp a₂ y - g y) s₂ p]
      exact (mem_filter.1 ha₂_good).2
    rw [hshift_eq]
    calc normLP (fun y ↦ g (y + s₁) - g (y + s₂)) univ p
        ≤ 10 * η₀ + 10 * η₀ := htri.trans (add_le_add ht1 ht2)
      _ = ε * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε ^ 2 := by dsimp [η₀]; ring

/-! ### Section 2: Chang's Large-Spectrum Cardinality Bound -/

/-- **Chang's large-spectrum bound**: any additively dissociated subset $D$ of the
$\delta$-large spectrum $\mathrm{Spec}_\delta(X)$ of a nonempty subset $X \subseteq G$ satisfies
$|D| \le 4 \delta^{-2} \log(|G| / |X|)$. -/
theorem chang_dissociated_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    {X : Finset G} (hX : X.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {D : Finset (AddChar G ℂ)} (hDsub : D ⊆ AddChar.largeSpectrum X δ)
    (hD : AddDissociated (D : Set (AddChar G ℂ))) :
    (#D : ℝ) ≤ 4 * δ⁻¹ ^ 2 * Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) := by
  have hsharp := AddChar.card_le_of_subset_largeSpectrum_of_addDissociated hX hδ hDsub hD
  have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
  have hlog : 0 ≤ Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) :=
    Real.log_nonneg ((one_le_div hXpos).2 (Nat.cast_le.2 (card_le_univ X)))
  nlinarith [sq_nonneg (δ⁻¹)]

end Papers.arxiv_1810_12791
