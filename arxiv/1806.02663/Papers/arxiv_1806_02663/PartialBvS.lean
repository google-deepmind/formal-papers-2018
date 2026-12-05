module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ibrahim Karahan, Irfan Isik, "Partial b_{v}(s) and b_{v}({\theta}) metric spaces and related
fixed point theorems", arXiv:1806.02663 (v1), https://arxiv.org/abs/1806.02663v1 (DOI:
10.22190/FUMI2003621K). Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1806_02663.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Fixed Point Theorems in Complete Partial $b_v(s)$ and Partial $v$-Generalized Metric Spaces

This module formalizes the fixed point theory of Subsection 2.1 of Ibrahim Karahan and Irfan Isik,
*Partial $b_v(s)$ and $b_v(\theta)$ metric spaces and related fixed point theorems*
(`arXiv:1806.02663v1`), covering Banach, Kannan, and Ćirić/Reich-type max-contractions in complete
partial $b_v(s)$ metric spaces (`IsPartialBvSMetric`) and their specializations to complete partial
$v$-generalized metric spaces (`IsPartialVGeneralizedMetric`), together with a complete
counterexample and sharp parameter repair for the Kannan contraction theorem and non-degenerate
intended-domain witnesses.

## Main declarations

- **Complete partial $b_v(s)$ fixed point theorems**:
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_banach_partialBvS` (Banach contraction,
    $q \in [0, 1)$).
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_kannan_partialBvS` (Kannan contraction,
    $q \in [0, \min\{1/2, 1/s\})$).
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_max_partialBvS` (max-contraction,
    $q \in [0, 1/s)$).
- **Kannan parameter counterexample ($q \in [0, 1/2)$, $q \ne 1/s$)**:
  - `Papers.arxiv_1806_02663.kannanCounterDist`, `Papers.arxiv_1806_02663.kannanCounterMap`,
    `Papers.arxiv_1806_02663.isPartialBvSMetric_kannanCounterDist`,
    `Papers.arxiv_1806_02663.isMetricLikeComplete_kannanCounterDist`,
    `Papers.arxiv_1806_02663.kannanCounterMap_ineq`,
    `Papers.arxiv_1806_02663.not_exists_fixedPt_kannanCounterMap`,
    `Papers.arxiv_1806_02663.exists_counterexample_kannan_partialBvS`.
- **Complete partial $v$-generalized corollaries ($s = 1$)**:
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_banach_partialVGen`,
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_kannan_partialVGen`,
  - `Papers.arxiv_1806_02663.existsUnique_fixedPt_max_partialVGen`.
- **Non-degenerate intended-domain witnesses**:
  - `Papers.arxiv_1806_02663.isMetricLikeComplete_maxNonneg`,
  - `Papers.arxiv_1806_02663.nonnegMaxSqDist`,
    `Papers.arxiv_1806_02663.isPartialBvSMetric_nonnegMaxSqDist`,
    `Papers.arxiv_1806_02663.not_isBvSMetric_nonnegMaxSqDist`,
    `Papers.arxiv_1806_02663.not_isPartialVGeneralizedMetric_two_nonnegMaxSqDist`,
    `Papers.arxiv_1806_02663.isMetricLikeComplete_nonnegMaxSqDist`,
  - `Papers.arxiv_1806_02663.nonnegScaleMap`,
    `Papers.arxiv_1806_02663.nonvacuity_partialBvS_contractions`,
    `Papers.arxiv_1806_02663.nonvacuity_partialVGen_contractions`.

## Source correspondence

- `arXiv:1806.02663v1` (`main.tex`), Subsection 2.1:
  - Theorem 1 (lines 326–469): `existsUnique_fixedPt_banach_partialBvS`.
  - Theorem 2 (lines 473–576): `existsUnique_fixedPt_kannan_partialBvS` (repaired
    with $q < 1/s$) and `exists_counterexample_kannan_partialBvS` (counterexample to the
    literal condition $q \in [0, 1/2), q \ne 1/s$).
  - Theorem 3 (lines 578–710): `existsUnique_fixedPt_max_partialBvS`.
  - Corollary 1 (lines 740–748): `existsUnique_fixedPt_banach_partialVGen`.
  - Corollary 2 (lines 750–758): `existsUnique_fixedPt_kannan_partialVGen`.
  - Corollary 3 (lines 760–769): `existsUnique_fixedPt_max_partialVGen`.

## Formalization notes

1. In `arXiv:1806.02663v1`, Theorem 2 (lines 473–483) assumes $\lambda \in [0, 1/2)$
   and $\lambda \ne 1/s$ for $\rho(Su, Sw) \le \lambda[\rho(u, Su) + \rho(w, Sw)]$, and divides by
   $1 - s\lambda$ on line 549 without reversing the inequality. When $s > 2$ and
   $1/s < \lambda < 1/2$, one has $1 - s\lambda < 0$ and the conclusion fails: on
   $E = \mathrm{Option}\,\mathbb{N}$ with $s = 5$ and $\lambda = 2/5 \ne 1/5$, `kannanCounterDist`
   is a complete partial $b_v(5)$ metric for every $v \ge 1$ and `kannanCounterMap` satisfies the
   Kannan inequality yet has no fixed point (`exists_counterexample_kannan_partialBvS`). Replacing
   $\lambda \ne 1/s$ by $\lambda < 1/s$ yields `existsUnique_fixedPt_kannan_partialBvS` for all
   $v \ge 1$. Corollary 2 ($s = 1$) holds as stated since $\lambda < 1/2$ implies $\lambda < 1$.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1806_02663

/-! ### Constant-Chain Polygon Bounds and Max-Contraction Engine -/

section Helpers

variable {E : Type*}

private lemma chainSum_const_succ (ρ : E → E → ℝ) :
    ∀ (k : ℕ) (u w c : E),
      chainSum ρ (k + 1) u w (fun _ ↦ c) = ρ u c + (k : ℝ) * ρ c c + ρ c w
  | 0, u, w, c => by
    rw [chainSum_succ, chainSum_zero]
    simp
  | k + 1, u, w, c => by
    rw [chainSum_succ, chainSum_const_succ ρ k c w c]
    push_cast
    ring

private lemma IsPartialBvSMetric.le_const_chain {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (hρ : IsPartialBvSMetric v s ρ) (u w c : E) :
    ρ u w ≤ s * (ρ u c + ((v - 1 : ℕ) : ℝ) * ρ c c + ρ c w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hρ.one_le_v)
  have hle := hρ.polygon_le u w (fun _ ↦ c)
  rw [chainSum_const_succ] at hle
  simpa using hle

private lemma tendsto_prod_zero_of_eventually_lt {g : ℕ → ℕ → ℝ}
    (hnonneg : ∀ m n, 0 ≤ g m n)
    (hlt : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, g m n < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ g p.1 p.2) (atTop ×ˢ atTop) (nhds 0) := by
  rw [_root_.Metric.tendsto_nhds]
  intro ε hε
  rcases hlt ε hε with ⟨N, hN⟩
  refine Filter.mem_prod_iff.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N,
    Set.Ici N, Filter.Ici_mem_atTop N, fun p hp ↦ ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (hnonneg p.1 p.2)] using hN p.1 hp.1 p.2 hp.2

private lemma orbit_pair_le_of_max {v : ℕ} {s q : ℝ} {ρ : E → E → ℝ} {S : E → E}
    (hρ : IsPartialBvSMetric v s ρ) (hq0 : 0 ≤ q) (hqs : q < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * max (ρ u w) (max (ρ u (S u)) (ρ w (S w)))) (u₀ : E) :
    let u : ℕ → E := fun n ↦ S^[n] u₀
    let D : ℝ := ρ (u 0) (u 1)
    (∀ n, ρ (u n) (u (n + 1)) ≤ q ^ n * D) ∧
      (∀ n, ρ (u n) (u n) ≤ q ^ n * D) ∧
      ∃ C ≥ 0, ∀ m n, ρ (u m) (u n) ≤ C * (q ^ m * D) + C * (q ^ n * D) := by
  intro u D
  have hs1 : 1 ≤ s := hρ.one_le_s
  have hs_pos : 0 < s := hρ.s_pos
  have hsq_lt : s * q < 1 := by linarith [(lt_div_iff₀ hs_pos).mp hqs]
  have hden_pos : 0 < 1 - s * q := sub_pos.mpr hsq_lt
  have hq1 : q < 1 := by linarith [le_mul_of_one_le_left hq0 hs1]
  have hu_succ : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  have hD0 : 0 ≤ D := hρ.nonneg _ _
  have hstep_one : ∀ n, ρ (u (n + 1)) (u (n + 2)) ≤ q * ρ (u n) (u (n + 1)) := by
    intro n
    have h1 : ρ (u (n + 1)) (u (n + 2)) ≤
        q * max (ρ (u n) (u (n + 1)))
          (max (ρ (u n) (u (n + 1))) (ρ (u (n + 1)) (u (n + 2)))) := by
      simpa only [hu_succ] using hS (u n) (u (n + 1))
    rw [← max_assoc, max_self] at h1
    rcases le_total (ρ (u (n + 1)) (u (n + 2))) (ρ (u n) (u (n + 1))) with hle | hge
    · rwa [max_eq_left hle] at h1
    · rw [max_eq_right hge] at h1
      have h0 : ρ (u (n + 1)) (u (n + 2)) = 0 := by nlinarith [hρ.nonneg (u (n + 1)) (u (n + 2))]
      rw [h0]; exact mul_nonneg hq0 (hρ.nonneg _ _)
  have hstep_pow : ∀ n, ρ (u n) (u (n + 1)) ≤ q ^ n * D := fun n ↦ by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      calc ρ (u (n + 1)) (u (n + 2)) ≤ q * ρ (u n) (u (n + 1)) := hstep_one n
        _ ≤ q * (q ^ n * D) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * D := by rw [pow_succ']; ring
  have hself_pow : ∀ n, ρ (u n) (u n) ≤ q ^ n * D := fun n ↦
    (hρ.self_le (u n) (u (n + 1))).trans (hstep_pow n)
  let C : ℝ := s * (v : ℝ) / (1 - s * q)
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hρ.one_le_v
  have hC1 : 1 ≤ C := (one_le_div hden_pos).mpr
    (by linarith [one_le_mul_of_one_le_of_one_le hs1 hv1, mul_nonneg hs_pos.le hq0])
  have hC_eq : s * (v : ℝ) + s * q * C = C := by dsimp only [C]; field_simp [hden_pos.ne']; ring
  have hv_cast : (1 : ℝ) + ((v - 1 : ℕ) : ℝ) = (v : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hρ.one_le_v
  have horbit : ∀ k n, ρ (u n) (u (n + k)) ≤ C * (q ^ n * D) := fun k ↦ by
    induction k with
    | zero =>
      exact fun n ↦ (hself_pow n).trans
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hq0 n) hD0) hC1)
    | succ k ih =>
      intro n
      have hpow_le : ∀ j ≥ n, q ^ j * D ≤ q ^ n * D := fun j hj ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1.le hj) hD0
      have h1_le : q ^ n * D ≤ C * (q ^ n * D) :=
        le_mul_of_one_le_left (mul_nonneg (pow_nonneg hq0 n) hD0) hC1
      have hmax : max (ρ (u n) (u (n + k)))
          (max (ρ (u n) (u (n + 1))) (ρ (u (n + k)) (u (n + k + 1)))) ≤ C * (q ^ n * D) :=
        max_le (ih n) (max_le ((hstep_pow n).trans h1_le)
          ((hstep_pow (n + k)).trans ((hpow_le (n + k) (Nat.le_add_right n k)).trans h1_le)))
      have hS_step : ρ (u (n + 1)) (u (n + k + 1)) ≤ q * (C * (q ^ n * D)) := by
        have h := hS (u n) (u (n + k))
        rw [← hu_succ n, ← hu_succ (n + k)] at h
        exact h.trans (mul_le_mul_of_nonneg_left hmax hq0)
      have hself_n1 : ρ (u (n + 1)) (u (n + 1)) ≤ q ^ n * D :=
        (hself_pow (n + 1)).trans (hpow_le (n + 1) (Nat.le_succ n))
      have hcomb : s * (ρ (u n) (u (n + 1)) + ((v - 1 : ℕ) : ℝ) * ρ (u (n + 1)) (u (n + 1)) +
          ρ (u (n + 1)) (u (n + k + 1))) ≤
          s * (q ^ n * D + ((v - 1 : ℕ) : ℝ) * (q ^ n * D) + q * (C * (q ^ n * D))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hstep_pow n)
          (mul_le_mul_of_nonneg_left hself_n1 (Nat.cast_nonneg _))) hS_step) hs_pos.le
      have hsimp : s * (q ^ n * D + ((v - 1 : ℕ) : ℝ) * (q ^ n * D) + q * (C * (q ^ n * D))) =
          C * (q ^ n * D) := by
        calc s * (q ^ n * D + ((v - 1 : ℕ) : ℝ) * (q ^ n * D) + q * (C * (q ^ n * D)))
            = (s * ((1 : ℝ) + ((v - 1 : ℕ) : ℝ)) + s * q * C) * (q ^ n * D) := by ring
          _ = (s * (v : ℝ) + s * q * C) * (q ^ n * D) := by rw [hv_cast]
          _ = C * (q ^ n * D) := by rw [hC_eq]
      exact (hρ.le_const_chain (u n) (u (n + k + 1)) (u (n + 1))).trans (hcomb.trans_eq hsimp)
  refine ⟨hstep_pow, hself_pow, C, zero_le_one.trans hC1, fun m n ↦ ?_⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  rcases le_total m n with hmn | hnm
  · have h := horbit (n - m) m
    rw [Nat.add_sub_of_le hmn] at h
    exact le_add_of_le_of_nonneg h (mul_nonneg hC0 (mul_nonneg (pow_nonneg hq0 n) hD0))
  · rw [hρ.symm (u m) (u n)]
    have h := horbit (m - n) n
    rw [Nat.add_sub_of_le hnm] at h
    exact le_add_of_nonneg_of_le (mul_nonneg hC0 (mul_nonneg (pow_nonneg hq0 m) hD0)) h

private lemma existsUnique_fixedPt_max_aux [Nonempty E] {v : ℕ} {s q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialBvSMetric v s ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hqs : q < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * max (ρ u w) (max (ρ u (S u)) (ρ w (S w)))) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b := by
  have hs_pos : 0 < s := hρ.s_pos
  have hsq_lt : s * q < 1 := by linarith [(lt_div_iff₀ hs_pos).mp hqs]
  have hq1 : q < 1 := by linarith [le_mul_of_one_le_left hq0 hρ.one_le_s]
  obtain ⟨u₀⟩ := ‹Nonempty E›
  let u : ℕ → E := fun n ↦ S^[n] u₀
  have hu_succ : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  let D : ℝ := ρ (u 0) (u 1)
  have hD0 : 0 ≤ D := hρ.nonneg _ _
  rcases orbit_pair_le_of_max hρ hq0 hqs hS u₀ with ⟨hstep_pow, hself_pow, C, hC0, hpair⟩
  have hpow_d0 : Tendsto (fun n ↦ q ^ n * D) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  have ha_tendsto : Tendsto (fun n ↦ C * (q ^ n * D)) atTop (nhds 0) := by
    simpa using hpow_d0.const_mul C
  have hprod0 : Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1) (u p.2)) (atTop ×ˢ atTop) (nhds 0) := by
    refine tendsto_prod_zero_of_eventually_lt (fun m n ↦ hρ.nonneg (u m) (u n)) fun ε hε ↦ ?_
    rcases (_root_.Metric.tendsto_atTop.mp ha_tendsto) (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : C * (q ^ m * D) < ε / 2 := by
      have h := hN m hm
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC0 (mul_nonneg (pow_nonneg hq0 m) hD0))] at h
    have hn' : C * (q ^ n * D) < ε / 2 := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC0 (mul_nonneg (pow_nonneg hq0 n) hD0))] at h
    linarith [hpair m n]
  rcases exists_limit_zero_of_tendsto_prod_zero hc hprod0 with ⟨_, b, _, hbb, hub⟩
  have hb_fix : Function.IsFixedPt S b := by
    have hbound : ∀ n, (1 - s * q) * ρ b (S b) ≤
        s * (ρ (u (n + 1)) b + ((v - 1 : ℕ) : ℝ) * (q ^ (n + 1) * D) +
          q * ρ (u n) b + q * (q ^ n * D)) := by
      intro n
      have hpoly := hρ.le_const_chain b (S b) (u (n + 1))
      rw [hρ.symm b (u (n + 1))] at hpoly
      have hmax_le : max (ρ (u n) b) (max (ρ (u n) (S (u n))) (ρ b (S b))) ≤
          ρ (u n) b + (q ^ n * D) + ρ b (S b) := by
        rw [← hu_succ n]
        have h1 := hρ.nonneg (u n) b
        have h2 := hstep_pow n
        have h3 := hρ.nonneg b (S b)
        have h4 := hρ.nonneg (u n) (u (n + 1))
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
      have hSb : ρ (u (n + 1)) (S b) ≤ q * (ρ (u n) b + (q ^ n * D) + ρ b (S b)) := by
        rw [hu_succ n]
        exact (hS (u n) b).trans (mul_le_mul_of_nonneg_left hmax_le hq0)
      have hmid : ((v - 1 : ℕ) : ℝ) * ρ (u (n + 1)) (u (n + 1)) ≤
          ((v - 1 : ℕ) : ℝ) * (q ^ (n + 1) * D) :=
        mul_le_mul_of_nonneg_left (hself_pow (n + 1)) (Nat.cast_nonneg _)
      have hmul : s * (ρ (u (n + 1)) b + ((v - 1 : ℕ) : ℝ) * ρ (u (n + 1)) (u (n + 1)) +
          ρ (u (n + 1)) (S b)) ≤
          s * (ρ (u (n + 1)) b + ((v - 1 : ℕ) : ℝ) * (q ^ (n + 1) * D) +
            q * (ρ (u n) b + (q ^ n * D) + ρ b (S b))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hmid) hSb) hs_pos.le
      linarith [hpoly, hmul]
    have hrhs0 : Tendsto (fun n ↦ s * (ρ (u (n + 1)) b +
        ((v - 1 : ℕ) : ℝ) * (q ^ (n + 1) * D) + q * ρ (u n) b + q * (q ^ n * D)))
        atTop (nhds 0) := by
      have t1 : Tendsto (fun n ↦ ρ (u (n + 1)) b) atTop (nhds 0) :=
        hub.comp (tendsto_add_atTop_nat 1)
      have t2 : Tendsto (fun n ↦ ((v - 1 : ℕ) : ℝ) * (q ^ (n + 1) * D)) atTop (nhds 0) := by
        simpa using (hpow_d0.comp (tendsto_add_atTop_nat 1)).const_mul ((v - 1 : ℕ) : ℝ)
      have t3 : Tendsto (fun n ↦ q * ρ (u n) b) atTop (nhds 0) := by simpa using hub.const_mul q
      have t4 : Tendsto (fun n ↦ q * (q ^ n * D)) atTop (nhds 0) := by
        simpa using hpow_d0.const_mul q
      simpa using (((t1.add t2).add t3).add t4).const_mul s
    have hle0 : (1 - s * q) * ρ b (S b) ≤ 0 := ge_of_tendsto' hrhs0 hbound
    have hbSb0 : ρ b (S b) = 0 := by nlinarith [hρ.nonneg b (S b)]
    exact (hρ.eq_of_eq_zero hbSb0).symm
  refine ⟨b, hb_fix, hbb, fun a ha ↦ ?_⟩
  have haa : ρ a a = 0 := by
    have h := hS a a
    rw [ha.eq, max_self, max_self] at h
    nlinarith [hρ.nonneg a a]
  have hab := hS a b
  rw [ha.eq, hb_fix.eq, haa, hbb, max_self, max_eq_left (hρ.nonneg a b)] at hab
  exact hρ.eq_of_eq_zero (by nlinarith [hρ.nonneg a b])

end Helpers

/-! ### Fixed Point Theorems in Complete Partial $b_v(s)$ Metric Spaces -/

section PartialBvSContractions

variable {E : Type*}

/-- Banach contraction principle in a nonempty complete partial $b_v(s)$ metric space: if
$q \in [0, 1)$ and $\rho(Su, Sw) \le q \rho(u, w)$ for all $u, w \in E$, then $S$ has a unique
fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_banach_partialBvS [Nonempty E] {v : ℕ} {s q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialBvSMetric v s ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * ρ u w) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b := by
  have hpow0 : Tendsto (fun n : ℕ ↦ q ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  rcases (hpow0.eventually (Iio_mem_nhds (one_div_pos.mpr hρ.s_pos))).exists with ⟨n₀, hn₀⟩
  let G : E → E := S^[n₀]
  have hiter : ∀ (k : ℕ) (u w : E), ρ (S^[k] u) (S^[k] w) ≤ q ^ k * ρ u w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro u w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc ρ (S (S^[k] u)) (S (S^[k] w)) ≤ q * ρ (S^[k] u) (S^[k] w) := hS _ _
        _ ≤ q * (q ^ k * ρ u w) := mul_le_mul_of_nonneg_left (ih u w) hq0
        _ = q * q ^ k * ρ u w := (mul_assoc _ _ _).symm
  have hG_max : ∀ u w, ρ (G u) (G w) ≤
      q ^ n₀ * max (ρ u w) (max (ρ u (G u)) (ρ w (G w))) := fun u w ↦
    (hiter n₀ u w).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hq0 n₀))
  rcases existsUnique_fixedPt_max_aux hρ hc (pow_nonneg hq0 n₀) hn₀ hG_max with
    ⟨b, hbG, hbb, huniqG⟩
  have hbS : Function.IsFixedPt S b := huniqG (S b) (by
    dsimp only [Function.IsFixedPt, G]
    rw [← Function.iterate_succ_apply S n₀ b, Function.iterate_succ_apply' S n₀ b]
    exact congrArg S hbG.eq)
  exact ⟨b, hbS, hbb, fun a ha ↦ huniqG a (ha.iterate n₀)⟩

/-- Kannan fixed point theorem in a nonempty complete partial $b_v(s)$ metric space: if
$q \in [0, 1/2)$, $q < 1/s$, and $\rho(Su, Sw) \le q (\rho(u, Su) + \rho(w, Sw))$ for all
$u, w \in E$, then $S$ has a unique fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_kannan_partialBvS [Nonempty E] {v : ℕ} {s q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialBvSMetric v s ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hq_half : q < 1 / 2)
    (hq_s : q < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * (ρ u (S u) + ρ w (S w))) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b := by
  obtain ⟨u₀⟩ := ‹Nonempty E›
  let u : ℕ → E := fun n ↦ S^[n] u₀
  have hu_succ : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  let σ : ℕ → ℝ := fun n ↦ ρ (u n) (u (n + 1))
  have hσ_nonneg : ∀ n, 0 ≤ σ n := fun n ↦ hρ.nonneg _ _
  have h1mq : 0 < 1 - q := by linarith
  let r : ℝ := q / (1 - q)
  have hr0 : 0 ≤ r := div_nonneg hq0 h1mq.le
  have hr1 : r < 1 := (div_lt_one h1mq).mpr (by linarith)
  have hσ_step : ∀ n, σ (n + 1) ≤ r * σ n := fun n ↦ by
    have h := hS (u n) (u (n + 1))
    rw [← hu_succ n, ← hu_succ (n + 1)] at h
    have hle : σ (n + 1) ≤ q * (σ n + σ (n + 1)) := h
    dsimp only [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mq]
    linarith
  have hσ_pow : ∀ n, σ n ≤ r ^ n * σ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc σ (n + 1) ≤ r * σ n := hσ_step n
        _ ≤ r * (r ^ n * σ 0) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (n + 1) * σ 0 := by rw [pow_succ']; ring
  have hσ0 : Tendsto σ atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (σ 0))
      hσ_nonneg hσ_pow
  have hprod0 : Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1) (u p.2)) (atTop ×ˢ atTop) (nhds 0) := by
    refine tendsto_prod_zero_of_eventually_lt (fun m n ↦ hρ.nonneg (u m) (u n)) fun ε hε ↦ ?_
    rcases (_root_.Metric.tendsto_atTop.mp hσ0) (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm' : σ m' < ε / 2 := by
      have h := hN m' (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nonneg m')] at h
    have hn' : σ n' < ε / 2 := by
      have h := hN n' (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nonneg n')] at h
    have hle : ρ (u (m' + 1)) (u (n' + 1)) ≤ q * (σ m' + σ n') := by
      simpa only [hu_succ, σ] using hS (u m') (u n')
    have hle' : q * (σ m' + σ n') ≤ σ m' + σ n' := by
      nlinarith [add_nonneg (hσ_nonneg m') (hσ_nonneg n')]
    linarith
  rcases exists_limit_zero_of_tendsto_prod_zero hc hprod0 with ⟨_, b, _, hbb, hub⟩
  have hsq_lt : s * q < 1 := by linarith [(lt_div_iff₀ hρ.s_pos).mp hq_s]
  have hb_fix : Function.IsFixedPt S b := by
    have hbound : ∀ n, (1 - s * q) * ρ b (S b) ≤
        s * (ρ (u (n + 1)) b + ((v - 1 : ℕ) : ℝ) * σ (n + 1) + q * σ n) := fun n ↦ by
      have hpoly := hρ.le_const_chain b (S b) (u (n + 1))
      rw [hρ.symm b (u (n + 1))] at hpoly
      have hself_le : ((v - 1 : ℕ) : ℝ) * ρ (u (n + 1)) (u (n + 1)) ≤
          ((v - 1 : ℕ) : ℝ) * σ (n + 1) :=
        mul_le_mul_of_nonneg_left (hρ.self_le (u (n + 1)) (u (n + 2))) (Nat.cast_nonneg _)
      have hSb : ρ (u (n + 1)) (S b) ≤ q * (σ n + ρ b (S b)) := by
        simpa only [hu_succ, σ] using hS (u n) b
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_refl (ρ (u (n + 1)) b)) hself_le) hSb) hρ.s_pos.le
      linarith [hpoly, hmul]
    have hrhs0 : Tendsto (fun n ↦
        s * (ρ (u (n + 1)) b + ((v - 1 : ℕ) : ℝ) * σ (n + 1) + q * σ n)) atTop (nhds 0) := by
      have t1 : Tendsto (fun n ↦ ρ (u (n + 1)) b) atTop (nhds 0) :=
        hub.comp (tendsto_add_atTop_nat 1)
      have t2 : Tendsto (fun n ↦ ((v - 1 : ℕ) : ℝ) * σ (n + 1)) atTop (nhds 0) := by
        simpa using (hσ0.comp (tendsto_add_atTop_nat 1)).const_mul ((v - 1 : ℕ) : ℝ)
      have t3 : Tendsto (fun n ↦ q * σ n) atTop (nhds 0) := by simpa using hσ0.const_mul q
      simpa using ((t1.add t2).add t3).const_mul s
    have hle0 : (1 - s * q) * ρ b (S b) ≤ 0 := ge_of_tendsto' hrhs0 hbound
    exact (hρ.eq_of_eq_zero (by nlinarith [hρ.nonneg b (S b)])).symm
  refine ⟨b, hb_fix, hbb, fun a ha ↦ ?_⟩
  have haa : ρ a a = 0 := by
    have h := hS a a
    rw [ha.eq] at h
    nlinarith [hρ.nonneg a a]
  have hab := hS a b
  rw [ha.eq, hb_fix.eq, haa, hbb] at hab
  exact hρ.eq_of_eq_zero (by linarith [hρ.nonneg a b])

/-- Ćirić/Reich max-contraction fixed point theorem in a nonempty complete partial $b_v(s)$ metric
space: if $q \in [0, 1/s)$ and
$\rho(Su, Sw) \le q \max\{\rho(u, w), \rho(u, Su), \rho(w, Sw)\}$ for all $u, w \in E$, then
$S$ has a unique fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_max_partialBvS [Nonempty E] {v : ℕ} {s q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialBvSMetric v s ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hqs : q < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * max (ρ u w) (max (ρ u (S u)) (ρ w (S w)))) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b :=
  existsUnique_fixedPt_max_aux hρ hc hq0 hqs hS

end PartialBvSContractions

/-! ### Counterexample to Kannan's Theorem Under $q \in [0, 1/2)$ and $q \ne 1/s$ -/

section KannanCounterexample

/-- Complete partial $b_v(5)$ metric on $\mathrm{Option}\,\mathbb{N}$ (for every $v \ge 1$) formed
by rescaling the single edge $\{\mathrm{some}\,0, \mathrm{none}\}$ of the star metric with weights
$w(\mathrm{none}) = 0$ and $w(\mathrm{some}\,n) = 2^{-n}$ by $5$. -/
noncomputable def kannanCounterDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => if n = 0 then 5 else (1 / 2 : ℝ) ^ n
  | some m, none => if m = 0 then 5 else (1 / 2 : ℝ) ^ m
  | some m, some n => if m = n then 0 else (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n

lemma kannanCounterDist_def (x y : Option ℕ) :
    kannanCounterDist x y = match x, y with
      | none, none => 0
      | none, some n => if n = 0 then 5 else (1 / 2 : ℝ) ^ n
      | some m, none => if m = 0 then 5 else (1 / 2 : ℝ) ^ m
      | some m, some n => if m = n then 0 else (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n := rfl

@[simp, grind =] lemma kannanCounterDist_none_none : kannanCounterDist none none = 0 := rfl
@[simp, grind =] lemma kannanCounterDist_none_some (n : ℕ) :
    kannanCounterDist none (some n) = if n = 0 then 5 else (1 / 2 : ℝ) ^ n := rfl
@[simp, grind =] lemma kannanCounterDist_some_none (m : ℕ) :
    kannanCounterDist (some m) none = if m = 0 then 5 else (1 / 2 : ℝ) ^ m := rfl
@[simp, grind =] lemma kannanCounterDist_some_some (m n : ℕ) :
    kannanCounterDist (some m) (some n) =
      if m = n then 0 else (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n := rfl

/-- Fixed-point-free shift-and-reset map on $\mathrm{Option}\,\mathbb{N}$ sending $\mathrm{some}\,n$
to $\mathrm{some}\,(n + 1)$ and $\mathrm{none}$ to $\mathrm{some}\,0$. -/
def kannanCounterMap : Option ℕ → Option ℕ
  | none => some 0
  | some n => some (n + 1)

lemma kannanCounterMap_def (x : Option ℕ) :
    kannanCounterMap x = match x with
      | none => some 0
      | some n => some (n + 1) := rfl

@[simp, grind =] lemma kannanCounterMap_none : kannanCounterMap none = some 0 := rfl
@[simp, grind =] lemma kannanCounterMap_some (n : ℕ) :
    kannanCounterMap (some n) = some (n + 1) := rfl

private noncomputable def kannanCounterWt : Option ℕ → ℝ
  | none => 0
  | some n => (1 / 2 : ℝ) ^ n

private lemma kannanCounterWt_nonneg (x : Option ℕ) : 0 ≤ kannanCounterWt x := by
  cases x with
  | none => exact le_rfl
  | some n => change 0 ≤ (1 / 2 : ℝ) ^ n; positivity

private noncomputable def kannanBaseDist (x y : Option ℕ) : ℝ :=
  if x = y then 0 else kannanCounterWt x + kannanCounterWt y

private lemma kannanBaseDist_nonneg (x y : Option ℕ) : 0 ≤ kannanBaseDist x y := by
  dsimp only [kannanBaseDist]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (kannanCounterWt_nonneg x) (kannanCounterWt_nonneg y)

private lemma kannanBaseDist_triangle (x y z : Option ℕ) :
    kannanBaseDist x z ≤ kannanBaseDist x y + kannanBaseDist y z := by
  by_cases hxz : x = z
  · subst hxz
    have h0 : kannanBaseDist x x = 0 := by simp [kannanBaseDist]
    rw [h0]; exact add_nonneg (kannanBaseDist_nonneg x y) (kannanBaseDist_nonneg y x)
  · by_cases hxy : x = y
    · subst hxy; have h0 : kannanBaseDist x x = 0 := by simp [kannanBaseDist]
      rw [h0, zero_add]
    · by_cases hyz : y = z
      · subst hyz; have h0 : kannanBaseDist y y = 0 := by simp [kannanBaseDist]
        rw [h0, add_zero]
      · simp only [kannanBaseDist, hxz, hxy, hyz, ↓reduceIte]
        linarith [kannanCounterWt_nonneg y]

private lemma kannanBaseDist_chainSum :
    ∀ (v : ℕ) (u w : Option ℕ) (z : Fin v → Option ℕ),
      kannanBaseDist u w ≤ chainSum kannanBaseDist v u w z
  | 0, u, w, _ => by rw [chainSum_zero]
  | v + 1, u, w, z => by
    rw [chainSum_succ]
    linarith [kannanBaseDist_triangle u (z 0) w,
      kannanBaseDist_chainSum v (z 0) w (fun i ↦ z i.succ)]

private lemma kannanCounterDist_self (x : Option ℕ) : kannanCounterDist x x = 0 := by
  cases x <;> simp

private lemma kannanCounterDist_symm (x y : Option ℕ) :
    kannanCounterDist x y = kannanCounterDist y x := by
  cases x with
  | none => cases y <;> rfl
  | some m =>
    cases y with
    | none => rfl
    | some n =>
      simp only [kannanCounterDist_some_some]
      by_cases h : m = n
      · subst h; rfl
      · simp only [h, Ne.symm h, ↓reduceIte, add_comm]

private lemma kannanBaseDist_le (x y : Option ℕ) :
    kannanBaseDist x y ≤ kannanCounterDist x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [kannanBaseDist]
    | some n => cases n <;> [norm_num [kannanBaseDist, kannanCounterWt];
        simp [kannanBaseDist, kannanCounterWt]]
  | some m =>
    cases y with
    | none => cases m <;> [norm_num [kannanBaseDist, kannanCounterWt];
        simp [kannanBaseDist, kannanCounterWt]]
    | some n =>
      simp only [kannanBaseDist, Option.some.injEq, kannanCounterWt, kannanCounterDist_some_some]
      exact le_rfl

private lemma kannanCounterDist_le_five (x y : Option ℕ) :
    kannanCounterDist x y ≤ 5 * kannanBaseDist x y := by
  cases x with
  | none =>
    cases y with
    | none => simp [kannanBaseDist]
    | some n =>
      cases n with
      | zero => norm_num [kannanBaseDist, kannanCounterWt]
      | succ n =>
        simp only [kannanCounterDist_none_some, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, kannanBaseDist, reduceCtorEq, kannanCounterWt, zero_add]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]
  | some m =>
    cases y with
    | none =>
      cases m with
      | zero => norm_num [kannanBaseDist, kannanCounterWt]
      | succ m =>
        simp only [kannanCounterDist_some_none, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, kannanBaseDist, reduceCtorEq, kannanCounterWt, add_zero]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
    | some n =>
      simp only [kannanCounterDist_some_some, kannanBaseDist, Option.some.injEq, kannanCounterWt]
      split_ifs
      · norm_num
      · linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n by positivity]

/-- For every $v \ge 1$, `kannanCounterDist` is a partial $b_v(5)$ metric on
$\mathrm{Option}\,\mathbb{N}$. -/
theorem isPartialBvSMetric_kannanCounterDist {v : ℕ} (hv : 1 ≤ v) :
    IsPartialBvSMetric v 5 kannanCounterDist := by
  refine IsUnrestrictedBvSMetric.isPartialBvSMetric ?_
  rw [isUnrestrictedBvSMetric_iff]
  refine ⟨hv, by norm_num,
    fun u w ↦ (kannanBaseDist_nonneg u w).trans (kannanBaseDist_le u w),
    fun u w ↦ ⟨fun h ↦ ?_, fun h ↦ by subst h; exact kannanCounterDist_self u⟩,
    kannanCounterDist_symm, fun u w z ↦ ?_⟩
  · by_contra hne
    have hbase : 0 < kannanBaseDist u w := by
      simp only [kannanBaseDist, hne, ↓reduceIte]
      cases u with
      | none =>
        cases w with
        | none => exact absurd rfl hne
        | some n => change 0 < 0 + (1 / 2 : ℝ) ^ n; positivity
      | some m =>
        have hm : 0 < kannanCounterWt (some m) := by change 0 < (1 / 2 : ℝ) ^ m; positivity
        linarith [kannanCounterWt_nonneg w]
    linarith [kannanBaseDist_le u w]
  · calc kannanCounterDist u w ≤ 5 * kannanBaseDist u w := kannanCounterDist_le_five u w
      _ ≤ 5 * chainSum kannanBaseDist v u w z :=
          mul_le_mul_of_nonneg_left (kannanBaseDist_chainSum v u w z) (by norm_num)
      _ ≤ 5 * chainSum kannanCounterDist v u w z :=
          mul_le_mul_of_nonneg_left (chainSum_le_chainSum kannanBaseDist_le v u w z) (by norm_num)

/-- `(Option ℕ, kannanCounterDist)` is complete under `Metric.IsMetricLikeComplete`. -/
theorem isMetricLikeComplete_kannanCounterDist :
    Metric.IsMetricLikeComplete kannanCounterDist := by
  rw [Metric.isMetricLikeComplete_iff]
  intro x hx
  rcases Metric.isMetricLikeCauchy_iff.mp hx with ⟨L, hL⟩
  have hdiag : Tendsto (fun n : ℕ ↦ kannanCounterDist (x n) (x n)) atTop (nhds L) :=
    hL.comp (tendsto_id.prodMk tendsto_id)
  have hzero : Tendsto (fun n : ℕ ↦ kannanCounterDist (x n) (x n)) atTop (nhds (0 : ℝ)) := by
    simp [kannanCounterDist_self]
  have hL0 : L = 0 := tendsto_nhds_unique hdiag hzero
  subst hL0
  by_cases hfreq : ∃ n₀ : ℕ, ∀ N : ℕ, ∃ k ≥ N, x k = some n₀
  · rcases hfreq with ⟨n₀, hn₀⟩
    refine ⟨some n₀, ?_, by simpa [kannanCounterDist_self] using hL⟩
    have hr_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ := by positivity
    have hmem : {p : ℕ × ℕ | kannanCounterDist (x p.1) (x p.2) < (1 / 2 : ℝ) ^ n₀} ∈
        atTop ×ˢ atTop := by
      filter_upwards [hL (_root_.Metric.ball_mem_nhds 0 hr_pos)] with p hp
      have hp' : dist (kannanCounterDist (x p.1) (x p.2)) 0 < (1 / 2 : ℝ) ^ n₀ := hp
      have hnn := (kannanBaseDist_nonneg (x p.1) (x p.2)).trans (kannanBaseDist_le _ _)
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hp'
    rcases Filter.mem_prod_iff.mp hmem with ⟨A, hA, B, hB, hAB⟩
    rcases mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    rcases hn₀ (max N₁ N₂) with ⟨k₀, hk₀, hxk₀⟩
    have hev : ∀ n ≥ max N₁ N₂, x n = some n₀ := by
      intro n hn
      have hlt : kannanCounterDist (x k₀) (x n) < (1 / 2 : ℝ) ^ n₀ :=
        hAB (Set.mk_mem_prod (hN₁ k₀ ((le_max_left _ _).trans hk₀))
          (hN₂ n ((le_max_right _ _).trans hn)))
      rw [hxk₀] at hlt
      by_contra hne
      have hne' : some n₀ ≠ x n := Ne.symm hne
      have hge : (1 / 2 : ℝ) ^ n₀ ≤ kannanBaseDist (some n₀) (x n) := by
        simp only [kannanBaseDist, hne', ↓reduceIte]
        have hw0 : kannanCounterWt (some n₀) = (1 / 2 : ℝ) ^ n₀ := rfl
        rw [hw0]; linarith [kannanCounterWt_nonneg (x n)]
      linarith [kannanBaseDist_le (some n₀) (x n)]
    rw [kannanCounterDist_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (max N₁ N₂)] with n hn
    rw [hev n hn, kannanCounterDist_self]
  · push Not at hfreq
    refine ⟨none, ?_, by simpa [kannanCounterDist_self] using hL⟩
    rw [kannanCounterDist_none_none, _root_.Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    rcases ((hpow0.eventually (Iio_mem_nhds hε)).and (Filter.Ici_mem_atTop 1)).exists with
      ⟨K, hKε, hK1⟩
    choose M hM using hfreq
    let N : ℕ := (Finset.range K).sup M
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnn := (kannanBaseDist_nonneg (x n) none).trans (kannanBaseDist_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    cases hxn : x n with
    | none => simpa using hε
    | some m =>
      have hmK : K ≤ m := by
        by_contra hlt
        exact hM m n ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))).trans hn) hxn
      have hm0 : m ≠ 0 := by omega
      simp only [kannanCounterDist_some_none, hm0, ↓reduceIte]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hmK).trans_lt hKε

private lemma kannanCounterMap_none_some (n : ℕ) :
    kannanCounterDist (kannanCounterMap none) (kannanCounterMap (some n)) ≤
      (2 / 5 : ℝ) * (kannanCounterDist none (kannanCounterMap none) +
        kannanCounterDist (some n) (kannanCounterMap (some n))) := by
  have h0n : (0 : ℕ) ≠ n + 1 := by omega
  have hnn1 : n ≠ n + 1 := by omega
  simp only [kannanCounterMap_none, kannanCounterMap_some, kannanCounterDist_some_some,
    h0n, hnn1, ↓reduceIte, pow_zero, kannanCounterDist_none_some]
  have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.succ_pos n)
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

/-- `kannanCounterMap` satisfies the Kannan inequality on `(Option ℕ, kannanCounterDist)` with
constant $q = 2/5 \in [0, 1/2)$ and $q = 2/5 \ne 1/5 = 1/s$. -/
theorem kannanCounterMap_ineq (u w : Option ℕ) :
    kannanCounterDist (kannanCounterMap u) (kannanCounterMap w) ≤
      (2 / 5 : ℝ) * (kannanCounterDist u (kannanCounterMap u) +
        kannanCounterDist w (kannanCounterMap w)) := by
  cases u with
  | none =>
    cases w with
    | none => simp
    | some n => exact kannanCounterMap_none_some n
  | some m =>
    cases w with
    | none =>
      rw [kannanCounterDist_symm, add_comm (kannanCounterDist (some m) _)]
      exact kannanCounterMap_none_some m
    | some n =>
      have hmm1 : m ≠ m + 1 := by omega
      have hnn1 : n ≠ n + 1 := by omega
      simp only [kannanCounterMap_some, kannanCounterDist_some_some, Nat.add_right_cancel_iff,
        hmm1, hnn1, ↓reduceIte]
      split_ifs
      · positivity
      · rw [pow_succ, pow_succ]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity,
          show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

/-- `kannanCounterMap` admits no fixed point on `Option ℕ`. -/
theorem not_exists_fixedPt_kannanCounterMap :
    ¬ ∃ b : Option ℕ, Function.IsFixedPt kannanCounterMap b := by
  rintro ⟨b, hb⟩
  cases b with
  | none => simp [Function.IsFixedPt] at hb
  | some n => have := Option.some.inj hb.eq; omega

/-- For every $v \ge 1$, there exists a complete partial $b_v(s)$ metric space on `Option ℕ`
($s = 5$) and a self-map $S$ satisfying $\rho(Su, Sw) \le q (\rho(u, Su) + \rho(w, Sw))$ for
$q = 2/5 \in [0, 1/2)$ with $q \ne 1/s$ such that $S$ has no fixed point. -/
theorem exists_counterexample_kannan_partialBvS {v : ℕ} (hv : 1 ≤ v) :
    ∃ (ρ : Option ℕ → Option ℕ → ℝ) (S : Option ℕ → Option ℕ) (s q : ℝ),
      IsPartialBvSMetric v s ρ ∧ Metric.IsMetricLikeComplete ρ ∧
        0 ≤ q ∧ q < 1 / 2 ∧ q ≠ 1 / s ∧
        (∀ u w, ρ (S u) (S w) ≤ q * (ρ u (S u) + ρ w (S w))) ∧
        ¬ ∃ b, Function.IsFixedPt S b :=
  ⟨kannanCounterDist, kannanCounterMap, 5, 2 / 5, isPartialBvSMetric_kannanCounterDist hv,
    isMetricLikeComplete_kannanCounterDist, by norm_num, by norm_num, by norm_num,
    kannanCounterMap_ineq, not_exists_fixedPt_kannanCounterMap⟩

end KannanCounterexample

/-! ### Corollaries in Complete Partial $v$-Generalized Metric Spaces -/

section PartialVGenCorollaries

variable {E : Type*}

/-- Banach contraction principle in a nonempty complete partial $v$-generalized metric space: if
$q \in [0, 1)$ and $\rho(Su, Sw) \le q \rho(u, w)$ for all $u, w \in E$, then $S$ has a unique
fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_banach_partialVGen [Nonempty E] {v : ℕ} {q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialVGeneralizedMetric v ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * ρ u w) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b :=
  existsUnique_fixedPt_banach_partialBvS hρ.isPartialBvSMetric hc hq0 hq1 hS

/-- Kannan fixed point theorem in a nonempty complete partial $v$-generalized metric space: if
$q \in [0, 1/2)$ and $\rho(Su, Sw) \le q (\rho(u, Su) + \rho(w, Sw))$ for all $u, w \in E$, then
$S$ has a unique fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_kannan_partialVGen [Nonempty E] {v : ℕ} {q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialVGeneralizedMetric v ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hq_half : q < 1 / 2)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * (ρ u (S u) + ρ w (S w))) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b :=
  existsUnique_fixedPt_kannan_partialBvS hρ.isPartialBvSMetric hc hq0 hq_half (by linarith) hS

/-- Ćirić/Reich max-contraction fixed point theorem in a nonempty complete partial $v$-generalized
metric space: if $q \in [0, 1)$ and
$\rho(Su, Sw) \le q \max\{\rho(u, w), \rho(u, Su), \rho(w, Sw)\}$ for all $u, w \in E$, then
$S$ has a unique fixed point $b \in E$ and $\rho(b, b) = 0$. -/
theorem existsUnique_fixedPt_max_partialVGen [Nonempty E] {v : ℕ} {q : ℝ}
    {ρ : E → E → ℝ} {S : E → E} (hρ : IsPartialVGeneralizedMetric v ρ)
    (hc : Metric.IsMetricLikeComplete ρ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : ∀ u w, ρ (S u) (S w) ≤ q * max (ρ u w) (max (ρ u (S u)) (ρ w (S w)))) :
    ∃ b : E, Function.IsFixedPt S b ∧ ρ b b = 0 ∧ ∀ a : E, Function.IsFixedPt S a → a = b :=
  existsUnique_fixedPt_max_partialBvS hρ.isPartialBvSMetric hc hq0 (by simpa using hq1) hS

end PartialVGenCorollaries

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Matthews' partial metric space $([0, \infty), \max)$ is complete under
`Metric.IsMetricLikeComplete`. -/
theorem isMetricLikeComplete_maxNonneg : Metric.IsMetricLikeComplete Metric.maxNonneg := by
  rw [Metric.isMetricLikeComplete_iff]
  intro x hx
  rcases Metric.isMetricLikeCauchy_iff.mp hx with ⟨L, hL⟩
  have hdiag : Tendsto (fun n : ℕ ↦ (x n : ℝ)) atTop (nhds L) := by
    have h : Tendsto (fun n : ℕ ↦ Metric.maxNonneg (x n) (x n)) atTop (nhds L) :=
      hL.comp (tendsto_id.prodMk tendsto_id)
    simpa only [Metric.maxNonneg_apply, max_self] using h
  have hL0 : 0 ≤ L := ge_of_tendsto' hdiag fun n ↦ (x n).2
  have hconstL : Tendsto (fun _ : ℕ ↦ L) atTop (nhds L) := tendsto_const_nhds
  refine ⟨⟨L, hL0⟩, ?_, ?_⟩
  · simp only [Metric.maxNonneg_apply, max_self]
    simpa only [max_self] using hdiag.max hconstL
  · simpa only [Metric.maxNonneg_apply, max_self] using hL

/-- Non-degenerate partial $b_v(2^v)$ metric $\rho(x, y) = \max\{x, y\} + (x - y)^2$ on
$[0, \infty)$, combining strictly positive self-distances with a quadratic $b$-metric term. -/
def nonnegMaxSqDist (x y : Set.Ici (0 : ℝ)) : ℝ :=
  Metric.maxNonneg x y + BMetric.sqDist (x : ℝ) (y : ℝ)

lemma nonnegMaxSqDist_def (x y : Set.Ici (0 : ℝ)) :
    nonnegMaxSqDist x y = Metric.maxNonneg x y + BMetric.sqDist (x : ℝ) (y : ℝ) := rfl

@[simp, grind =] lemma nonnegMaxSqDist_apply (x y : Set.Ici (0 : ℝ)) :
    nonnegMaxSqDist x y = max (x : ℝ) (y : ℝ) + ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rw [nonnegMaxSqDist_def, Metric.maxNonneg_apply, BMetric.sqDist_apply]

/-- For every $v \ge 1$, `nonnegMaxSqDist` is a partial $b_v(2^v)$ metric on $[0, \infty)$. -/
theorem isPartialBvSMetric_nonnegMaxSqDist {v : ℕ} (hv : 1 ≤ v) :
    IsPartialBvSMetric v (2 ^ v) nonnegMaxSqDist := by
  have hb : BMetric.IsBMetric 2 (fun x y : Set.Ici (0 : ℝ) ↦ BMetric.sqDist (x : ℝ) (y : ℝ)) :=
    BMetric.isBMetric_iff.mpr ⟨BMetric.isBMetric_two_sqDist.one_le,
      fun x y ↦ BMetric.isBMetric_two_sqDist.nonneg x y,
      fun x y ↦ BMetric.isBMetric_two_sqDist.eq_zero_iff.trans Subtype.coe_inj,
      fun x y ↦ BMetric.isBMetric_two_sqDist.symm x y,
      fun x y z ↦ BMetric.isBMetric_two_sqDist.triangle x y z⟩
  exact isPartialBvSMetric_add_of_isPartialMetric_of_isBMetric hv
    Metric.isPartialMetric_maxNonneg hb

/-- `nonnegMaxSqDist` has nonzero self-distances and therefore is not a $b_v(t)$ metric for any
$v \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem not_isBvSMetric_nonnegMaxSqDist (v : ℕ) (t : ℝ) :
    ¬ IsBvSMetric v t nonnegMaxSqDist := by
  intro h
  have h1 := h.self ⟨1, by norm_num⟩
  norm_num [nonnegMaxSqDist_apply] at h1

/-- `nonnegMaxSqDist` fails the partial $2$-generalized metric inequality ($s = 1$), witnessing
that $s > 1$ is genuinely exercised. -/
theorem not_isPartialVGeneralizedMetric_two_nonnegMaxSqDist :
    ¬ IsPartialVGeneralizedMetric 2 nonnegMaxSqDist := by
  intro h
  have hp := h.isPartialBvSMetric.polygon ⟨0, by norm_num⟩ ⟨4, by norm_num⟩
    (fun _ ↦ ⟨2, by norm_num⟩)
  rw [one_mul, chainSum_two, Fin.sum_univ_two] at hp
  norm_num [nonnegMaxSqDist_apply] at hp

/-- `([0, ∞), nonnegMaxSqDist)` is complete under `Metric.IsMetricLikeComplete`. -/
theorem isMetricLikeComplete_nonnegMaxSqDist :
    Metric.IsMetricLikeComplete nonnegMaxSqDist := by
  rw [Metric.isMetricLikeComplete_iff]
  intro x hx
  rcases Metric.isMetricLikeCauchy_iff.mp hx with ⟨L, hL⟩
  have hdiag : Tendsto (fun n : ℕ ↦ (x n : ℝ)) atTop (nhds L) := by
    have h : Tendsto (fun n : ℕ ↦ nonnegMaxSqDist (x n) (x n)) atTop (nhds L) :=
      hL.comp (tendsto_id.prodMk tendsto_id)
    simpa only [nonnegMaxSqDist_apply, max_self, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] using h
  have hL0 : 0 ≤ L := ge_of_tendsto' hdiag fun n ↦ (x n).2
  have hconstL : Tendsto (fun _ : ℕ ↦ L) atTop (nhds L) := tendsto_const_nhds
  refine ⟨⟨L, hL0⟩, ?_, ?_⟩
  · simp only [nonnegMaxSqDist_apply, max_self, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hmax : Tendsto (fun n : ℕ ↦ max (x n : ℝ) L) atTop (nhds L) := by
      simpa only [max_self] using hdiag.max hconstL
    have hsq : Tendsto (fun n : ℕ ↦ ((x n : ℝ) - L) ^ 2) atTop (nhds 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ (x n : ℝ) - L) atTop (nhds 0) := by
        simpa using hdiag.sub hconstL
      simpa using hsub.pow 2
    simpa using hmax.add hsq
  · simpa only [nonnegMaxSqDist_apply, max_self, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] using hL

/-- Contractive scaling $S(x) = x / 10$ on $[0, \infty)$. -/
noncomputable def nonnegScaleMap (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨(x : ℝ) / 10, div_nonneg x.2 (by norm_num)⟩

lemma nonnegScaleMap_def (x : Set.Ici (0 : ℝ)) :
    nonnegScaleMap x = ⟨(x : ℝ) / 10, div_nonneg x.2 (by norm_num)⟩ := rfl

@[simp, grind =] lemma nonnegScaleMap_coe (x : Set.Ici (0 : ℝ)) :
    ((nonnegScaleMap x : Set.Ici (0 : ℝ)) : ℝ) = (x : ℝ) / 10 := rfl

private lemma max_div_ten (a b : ℝ) : max (a / 10) (b / 10) = max a b / 10 := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab (by norm_num))]
  · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba (by norm_num))]

/-- Non-vacuity witness verifying all hypotheses and the unique fixed point $0$ for the Banach,
Kannan, and max-contraction fixed point theorems simultaneously on the non-degenerate complete
partial $b_2(4)$ metric space `([0, ∞), nonnegMaxSqDist)` with `S = nonnegScaleMap` and
$q = 1/5 < 1/4$. -/
theorem nonvacuity_partialBvS_contractions :
    IsPartialBvSMetric 2 4 nonnegMaxSqDist ∧
      Metric.IsMetricLikeComplete nonnegMaxSqDist ∧
      (∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
        (1 / 5 : ℝ) * nonnegMaxSqDist u w) ∧
      (∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
        (1 / 5 : ℝ) * (nonnegMaxSqDist u (nonnegScaleMap u) +
          nonnegMaxSqDist w (nonnegScaleMap w))) ∧
      (∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
        (1 / 5 : ℝ) * max (nonnegMaxSqDist u w)
          (max (nonnegMaxSqDist u (nonnegScaleMap u))
            (nonnegMaxSqDist w (nonnegScaleMap w)))) ∧
      (∃ b, Function.IsFixedPt nonnegScaleMap b ∧ nonnegMaxSqDist b b = 0 ∧
        ∀ a, Function.IsFixedPt nonnegScaleMap a → a = b) ∧
      Function.IsFixedPt nonnegScaleMap ⟨0, le_rfl⟩ := by
  have hρ2 : IsPartialBvSMetric 2 (2 ^ 2) nonnegMaxSqDist :=
    isPartialBvSMetric_nonnegMaxSqDist (by omega)
  have h24 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have hρ : IsPartialBvSMetric 2 4 nonnegMaxSqDist := by rwa [h24] at hρ2
  have hbanach : ∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
      (1 / 5 : ℝ) * nonnegMaxSqDist u w := fun u w ↦ by
    have hu0 : (0 : ℝ) ≤ u := u.2
    simp only [nonnegMaxSqDist_apply, nonnegScaleMap_coe, max_div_ten]
    linarith [le_trans hu0 (le_max_left (u : ℝ) (w : ℝ)), sq_nonneg ((u : ℝ) - (w : ℝ))]
  have hkannan : ∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
      (1 / 5 : ℝ) * (nonnegMaxSqDist u (nonnegScaleMap u) +
        nonnegMaxSqDist w (nonnegScaleMap w)) := fun u w ↦ by
    have hu0 : (0 : ℝ) ≤ u := u.2
    have hw0 : (0 : ℝ) ≤ w := w.2
    simp only [nonnegMaxSqDist_apply, nonnegScaleMap_coe]
    rw [max_eq_left (by linarith : (u : ℝ) / 10 ≤ u),
      max_eq_left (by linarith : (w : ℝ) / 10 ≤ w)]
    have hmax_le : max ((u : ℝ) / 10) ((w : ℝ) / 10) ≤ ((u : ℝ) + (w : ℝ)) / 10 :=
      max_le (by linarith) (by linarith)
    nlinarith [sq_nonneg ((u : ℝ) + (w : ℝ))]
  have hmax_c : ∀ u w, nonnegMaxSqDist (nonnegScaleMap u) (nonnegScaleMap w) ≤
      (1 / 5 : ℝ) * max (nonnegMaxSqDist u w)
        (max (nonnegMaxSqDist u (nonnegScaleMap u)) (nonnegMaxSqDist w (nonnegScaleMap w))) :=
    fun u w ↦ (hbanach u w).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  refine ⟨hρ, isMetricLikeComplete_nonnegMaxSqDist, hbanach, hkannan, hmax_c,
    existsUnique_fixedPt_kannan_partialBvS hρ isMetricLikeComplete_nonnegMaxSqDist
      (by norm_num) (by norm_num) (by norm_num) hkannan, ?_⟩
  ext; norm_num [nonnegScaleMap_coe]

/-- Non-vacuity witness instantiating the partial $v$-generalized fixed point corollaries on
`([0, ∞), Metric.maxNonneg)` for every $v \ge 1$ with `S = nonnegScaleMap` and $q = 1/5$. -/
theorem nonvacuity_partialVGen_contractions {v : ℕ} (hv : 1 ≤ v) :
    IsPartialVGeneralizedMetric v Metric.maxNonneg ∧
      Metric.IsMetricLikeComplete Metric.maxNonneg ∧
      (∀ u w, Metric.maxNonneg (nonnegScaleMap u) (nonnegScaleMap w) ≤
        (1 / 5 : ℝ) * Metric.maxNonneg u w) ∧
      (∀ u w, Metric.maxNonneg (nonnegScaleMap u) (nonnegScaleMap w) ≤
        (1 / 5 : ℝ) * (Metric.maxNonneg u (nonnegScaleMap u) +
          Metric.maxNonneg w (nonnegScaleMap w))) ∧
      ∃ b, Function.IsFixedPt nonnegScaleMap b ∧ Metric.maxNonneg b b = 0 ∧
        ∀ a, Function.IsFixedPt nonnegScaleMap a → a = b := by
  have hρ : IsPartialVGeneralizedMetric v Metric.maxNonneg :=
    isPartialVGeneralizedMetric_iff_isPartialBvSMetric_one.mpr
      (isPartialBvSMetric_of_isPartialMetric hv le_rfl Metric.isPartialMetric_maxNonneg)
  have hbanach : ∀ u w, Metric.maxNonneg (nonnegScaleMap u) (nonnegScaleMap w) ≤
      (1 / 5 : ℝ) * Metric.maxNonneg u w := fun u w ↦ by
    have hu0 : (0 : ℝ) ≤ u := u.2
    simp only [Metric.maxNonneg_apply, nonnegScaleMap_coe, max_div_ten]
    linarith [le_trans hu0 (le_max_left (u : ℝ) (w : ℝ))]
  have hkannan : ∀ u w, Metric.maxNonneg (nonnegScaleMap u) (nonnegScaleMap w) ≤
      (1 / 5 : ℝ) * (Metric.maxNonneg u (nonnegScaleMap u) +
        Metric.maxNonneg w (nonnegScaleMap w)) := fun u w ↦ by
    have hu0 : (0 : ℝ) ≤ u := u.2
    have hw0 : (0 : ℝ) ≤ w := w.2
    simp only [Metric.maxNonneg_apply, nonnegScaleMap_coe]
    rw [max_eq_left (by linarith : (u : ℝ) / 10 ≤ u),
      max_eq_left (by linarith : (w : ℝ) / 10 ≤ w)]
    linarith [max_le (by linarith : (u : ℝ) / 10 ≤ ((u : ℝ) + (w : ℝ)) / 10)
      (by linarith : (w : ℝ) / 10 ≤ ((u : ℝ) + (w : ℝ)) / 10)]
  exact ⟨hρ, isMetricLikeComplete_maxNonneg, hbanach, hkannan,
    existsUnique_fixedPt_kannan_partialVGen hρ isMetricLikeComplete_maxNonneg
      (by norm_num) (by norm_num) hkannan⟩

end NonVacuityWitnesses

end Papers.arxiv_1806_02663
