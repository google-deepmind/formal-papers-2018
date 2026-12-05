module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.Bellman

/-!
# Suboptimality of Pre-Commitment Rules, Proposition 1, and Remark 1

Formalization of Proposition 1 and Remark 1 in Section 8 of Marcos Costa Santos Carreira,
*"The pre-commitment best-choice problem: exact finite-n formulas"* (`arXiv:1805.11556v2`,
`PreCommitment.tex`, lines 379–460), including:

* Exact `n = 1` and `n = 2` pre-commitment values (`optPrecommitValue_one`,
  `optPrecommitValue_two`) and the `n = 2` boundary witness
  `optPrecommitValue_two_eq_optAdaptiveValue_two` (`v_pc(2) = v(2) = 3 / 4`).
* Strict uniqueness of `gmDecisionNumbers n` as maximizer of `gmTotalProb n` on
  `thresholdSimplex n` (`gmTotalProb_lt_gmDecisionNumbers_of_ne`), yielding strict suboptimality
  `v_pc(n) < v(n)` for every `n ≥ 3` (`optPrecommitValue_lt_optAdaptiveValue`).
* Monotonicity of `v(n)` (`antitone_optAdaptiveValue`), existence and certified bounds for the
  limit `optAdaptiveLimit` (`v_∞`), and the asymptotic bound
  `limsup_{n → ∞} v_pc(n) ≤ v_∞` (`limsup_optPrecommitValue_le_optAdaptiveLimit`).
* Combined Proposition 1 statement (`proposition_subopt`).
* Remark 1 (`scalingFunctionalConst_eq_gmSingleKAsymp`): consistency check for a constant profile
  `β(t) ≡ μ` in the Section 8.1 scaling-limit functional.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 8, Proposition 1 (lines 379–411): `optPrecommitValue_two_eq_optAdaptiveValue_two`,
  `gmTotalProb_lt_gmDecisionNumbers_of_ne`, `optPrecommitValue_lt_optAdaptiveValue`,
  `antitone_optAdaptiveValue`, `optAdaptiveLimit`, `tendsto_optAdaptiveValue`,
  `limsup_optPrecommitValue_le_optAdaptiveLimit`, `optAdaptiveLimit_bounds`, `proposition_subopt`.
* Section 8.1, Remark 1 (lines 452–459): `scalingFunctionalConst_eq_gmSingleKAsymp`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Interval

namespace Papers.arxiv_1805_11556

/-! ### Exact `n = 2` boundary equality and strict suboptimality for `n ≥ 3` -/

theorem optPrecommitValue_one : optPrecommitValue 1 = 1 := by
  obtain ⟨kStar, hkStar, hEq, _⟩ := exists_optPrecommitValue_attained 1
  have h0 : kStar 0 = 0 := ((mem_thresholdSimplex_iff).mp hkStar).2.2 one_pos
  rw [hEq, stopWinProb_precommit_eq_pwTotalFormula hkStar, pwTotalFormula_def]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc1, Finset.sum_singleton, pwFormula_def]
  have ht1 : threshOfVec kStar 1 = 0 := by
    simpa [h0] using threshOfVec_apply_succ kStar 0
  simp [ht1]

theorem optPrecommitValue_two : optPrecommitValue 2 = 3 / 4 := by
  obtain ⟨kStar, hkStar, hEq, hle⟩ := exists_optPrecommitValue_attained 2
  have hmax : ∀ k' ∈ thresholdSimplex 2,
      pwTotalFormula 2 (threshOfVec k') ≤ pwTotalFormula 2 (threshOfVec kStar) := fun k' hk' ↦ by
    rw [← stopWinProb_precommit_eq_pwTotalFormula hk',
      ← stopWinProb_precommit_eq_pwTotalFormula hkStar, ← hEq]
    exact hle k' hk'
  have hk_eq := eq_of_max_pwTotalFormula_two hkStar hmax
  rw [hEq, stopWinProb_precommit_eq_pwTotalFormula hkStar, hk_eq, pwTotalFormula_two]
  norm_num

/-- **Boundary witness at `n = 2` (Proposition 1 boundary repair)**: at `n = 2`, the optimal
pre-commitment and general adaptive win probabilities coincide (`v_pc(2) = v(2) = 3 / 4`), so
strict suboptimality `v_pc(n) < v(n)` does not hold at `n = 2`. -/
theorem optPrecommitValue_two_eq_optAdaptiveValue_two :
    optPrecommitValue 2 = optAdaptiveValue 2 ∧
    optPrecommitValue 2 = 3 / 4 ∧
    ¬ optPrecommitValue 2 < optAdaptiveValue 2 := by
  rw [optPrecommitValue_two, optAdaptiveValue_two]
  exact ⟨rfl, rfl, lt_irrefl _⟩

private def gmCoordTerm (n j : ℕ) (t : ℝ) : ℝ :=
  -t ^ n / (n : ℝ) +
    ∑ r ∈ Finset.Ico (j + 1) n,
      (t ^ r / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) - t ^ n / ((n : ℝ) * ((n : ℝ) - (r : ℝ))))

private lemma gmTotalProb_eq_sum_gmCoordTerm {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_last : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0) :
    gmTotalProb n k =
      1 / (n : ℝ) + ∑ j : Fin (n - 1), gmCoordTerm n j.1 (k ⟨j.1, by omega⟩) := by
  rw [gmTotalProb_def]
  have hsplit_r : ∑ r : Fin n, gmProbRound n r.1 k =
      gmProbRound n 0 k + ∑ r ∈ Finset.Ico 1 n, gmProbRound n r k := by
    have hbij : ∑ r : Fin n, gmProbRound n r.1 k = ∑ r ∈ Finset.range n, gmProbRound n r k :=
      Fin.sum_univ_eq_sum_range (fun r ↦ gmProbRound n r k) n
    rw [hbij, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos n)]
  rw [hsplit_r, gmProbRound_zero (NeZero.pos n)]
  let term : ℕ → ℕ → ℝ := fun j r ↦
    if h : j < n then
      k ⟨j, h⟩ ^ r / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) -
        k ⟨j, h⟩ ^ n / ((n : ℝ) * ((n : ℝ) - (r : ℝ)))
    else 0
  have hbody : ∀ r ∈ Finset.Ico 1 n,
      gmProbRound n r k =
        (∑ j ∈ Finset.range r, term j r) -
          (if h : r < n then k ⟨r, h⟩ ^ n / (n : ℝ) else 0) := fun r hr ↦ by
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrn : r < n := (Finset.mem_Ico.mp hr).2
    rw [gmProbRound_apply hr1 hrn]
    simp only [hrn, ↓reduceDIte]
    congr 1
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ term j r) r]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [term, lt_trans j.isLt hrn]
  have hsum_r : ∑ r ∈ Finset.Ico 1 n, gmProbRound n r k =
      (∑ r ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range r, term j r) -
        ∑ r ∈ Finset.Ico 1 n, (if h : r < n then k ⟨r, h⟩ ^ n / (n : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hbody
  have hswap : ∑ r ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range r, term j r =
      ∑ j ∈ Finset.range (n - 1), ∑ r ∈ Finset.Ico (j + 1) n, term j r := by
    have h1 : ∀ r ∈ Finset.Ico 1 n,
        ∑ j ∈ Finset.range r, term j r =
          ∑ j ∈ Finset.range (n - 1), if j < r then term j r else 0 := fun r hr ↦ by
      have hrn : r < n := (Finset.mem_Ico.mp hr).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  have hneg_sum :
      k ⟨0, NeZero.pos n⟩ ^ n / (n : ℝ) +
        ∑ r ∈ Finset.Ico 1 n, (if h : r < n then k ⟨r, h⟩ ^ n / (n : ℝ) else 0) =
      ∑ j ∈ Finset.range (n - 1), (if h : j < n then k ⟨j, h⟩ ^ n / (n : ℝ) else 0) := by
    have h0 : k ⟨0, NeZero.pos n⟩ ^ n / (n : ℝ) =
        (if h : 0 < n then k ⟨0, h⟩ ^ n / (n : ℝ) else 0) := by simp [NeZero.pos n]
    have hsum0 := Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos n)
      (fun r ↦ if h : r < n then k ⟨r, h⟩ ^ n / (n : ℝ) else 0)
    have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      rw [← Finset.range_add_one, show (n - 1) + 1 = n by have := NeZero.pos n; omega]
    rw [h0, ← hsum0, Nat.Ico_zero_eq_range, hrange, Finset.sum_insert Finset.notMem_range_self]
    have hlt : n - 1 < n := Nat.sub_lt (NeZero.pos n) one_pos
    have hlast_zero : (if h : n - 1 < n then k ⟨n - 1, h⟩ ^ n / (n : ℝ) else 0) = 0 := by
      simp only [hlt, ↓reduceDIte, hk_last, zero_pow (NeZero.ne n), zero_div]
    rw [hlast_zero, zero_add]
  have hrhs_range : ∑ j : Fin (n - 1), gmCoordTerm n j.1 (k ⟨j.1, by omega⟩) =
      ∑ j ∈ Finset.range (n - 1),
        if h : j < n - 1 then gmCoordTerm n j (k ⟨j, by omega⟩) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hsum_r, hswap, hrhs_range]
  have hrhs_clean :
      (∑ j ∈ Finset.range (n - 1),
          if h : j < n - 1 then gmCoordTerm n j (k ⟨j, by omega⟩) else 0) =
        ∑ j ∈ Finset.range (n - 1),
          (-(if h : j < n then k ⟨j, h⟩ ^ n / (n : ℝ) else 0) +
            ∑ r ∈ Finset.Ico (j + 1) n, term j r) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n - 1 := Finset.mem_range.mp hj
    have hjn : j < n := by omega
    simp only [hj', hjn, ↓reduceDIte, gmCoordTerm, neg_div, term]
  rw [hrhs_clean, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

private lemma hasDerivAt_gmCoordTerm {n j : ℕ} (hj : j + 1 < n) (t : ℝ) :
    HasDerivAt (gmCoordTerm n j) (t ^ j * gmIndiffDiff (n - 1 - j) t) t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ n / (n : ℝ)) (-t ^ (n - 1)) t := by
    have hd := ((hasDerivAt_pow n t).neg).div_const (n : ℝ)
    convert hd using 1
    field_simp
  have h2 : HasDerivAt (fun s : ℝ ↦ ∑ r ∈ Finset.Ico (j + 1) n,
      (s ^ r / ((r : ℝ) * ((n : ℝ) - (r : ℝ))) - s ^ n / ((n : ℝ) * ((n : ℝ) - (r : ℝ)))))
      (∑ r ∈ Finset.Ico (j + 1) n, (t ^ (r - 1) - t ^ (n - 1)) / ((n : ℝ) - (r : ℝ))) t := by
    refine HasDerivAt.fun_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
    have hrn : r < n := (Finset.mem_Ico.mp hr).2
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrn.ne')
    have hd := ((hasDerivAt_pow r t).div_const ((r : ℝ) * ((n : ℝ) - (r : ℝ)))).sub
      ((hasDerivAt_pow n t).div_const ((n : ℝ) * ((n : ℝ) - (r : ℝ))))
    convert hd using 1
    field_simp
  have hsum : HasDerivAt (gmCoordTerm n j)
      (-t ^ (n - 1) + ∑ r ∈ Finset.Ico (j + 1) n, (t ^ (r - 1) - t ^ (n - 1)) / ((n : ℝ) - (r : ℝ)))
      t := h1.fun_add h2
  convert hsum using 1
  rw [gmIndiffDiff_eq_sum_sub, mul_sub, Finset.mul_sum]
  have hpow_n : t ^ j * t ^ (n - 1 - j) = t ^ (n - 1) := by
    rw [← pow_add, show j + (n - 1 - j) = n - 1 by omega]
  have hbij :
      (∑ l ∈ Finset.Icc 1 (n - 1 - j),
          t ^ j * ((t ^ (n - 1 - j - l) - t ^ (n - 1 - j)) / (l : ℝ))) =
        ∑ r ∈ Finset.Ico (j + 1) n, (t ^ (r - 1) - t ^ (n - 1)) / ((n : ℝ) - (r : ℝ)) := by
    refine Finset.sum_bij (fun l _ ↦ n - l)
      (fun l hl ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hl; omega))
      (fun a ha b hb h ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun r hr ↦ ⟨n - r, Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hr; omega),
        by have := Finset.mem_Ico.mp hr; omega⟩)
      fun l hl ↦ ?_
    have hl' := Finset.mem_Icc.mp hl
    have hden : (n : ℝ) - ((n - l : ℕ) : ℝ) = (l : ℝ) := by
      rw [Nat.cast_sub (by omega : l ≤ n)]; ring
    have hpow_l : t ^ j * t ^ (n - 1 - j - l) = t ^ (n - l - 1) := by
      rw [← pow_add, show j + (n - 1 - j - l) = n - l - 1 by omega]
    rw [hden, mul_div_assoc', mul_sub, hpow_l, hpow_n]
  rw [hbij, hpow_n]
  ring

private lemma gmCoordTerm_lt_of_ne {n j : ℕ} (hj : j + 1 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hne : t ≠ gmIndiffNumber (n - j)) :
    gmCoordTerm n j t < gmCoordTerm n j (gmIndiffNumber (n - j)) := by
  set d := gmIndiffNumber (n - j)
  have hd_mem : d ∈ Set.Ioo (0 : ℝ) 1 := gmIndiffNumber_mem_Ioo (by omega)
  have hsub : n - j - 1 = n - 1 - j := by omega
  have hcont : Continuous (gmCoordTerm n j) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gmCoordTerm hj x).continuousAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (gmCoordTerm n j) (Set.Icc 0 d) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 d) hcont.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gmCoordTerm hj x).deriv]
      have hdiff_pos : 0 < gmIndiffDiff (n - 1 - j) x := by
        rw [← hsub]
        exact gmIndiffDiff_pos_of_lt_gmIndiffNumber (by omega) hx.1.le hx.2
      exact mul_pos (pow_pos hx.1 j) hdiff_pos
    exact hmono ⟨ht.1, hlt.le⟩ ⟨hd_mem.1.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (gmCoordTerm n j) (Set.Icc d 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc d 1) hcont.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gmCoordTerm hj x).deriv]
      have hdiff_neg : gmIndiffDiff (n - 1 - j) x < 0 := by
        rw [← hsub]
        exact gmIndiffDiff_neg_of_gmIndiffNumber_lt (by omega) hx.1
      exact mul_neg_of_pos_of_neg (pow_pos (hd_mem.1.trans hx.1) j) hdiff_neg
    exact hanti ⟨le_rfl, hd_mem.2.le⟩ ⟨hgt.le, ht.2⟩ hgt

/-- Strict uniqueness of `gmDecisionNumbers n` as maximizer of `gmTotalProb n` on
`thresholdSimplex n`. -/
theorem gmTotalProb_lt_gmDecisionNumbers_of_ne {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk : k ∈ thresholdSimplex n) (hne : k ≠ gmDecisionNumbers n) :
    gmTotalProb n k < gmTotalProb n (gmDecisionNumbers n) := by
  obtain ⟨hk_mem, _, hk_last⟩ := (mem_thresholdSimplex_iff).mp hk
  have hgm_mem := gmDecisionNumbers_mem_thresholdSimplex n
  obtain ⟨_, _, hgm_last⟩ := (mem_thresholdSimplex_iff).mp hgm_mem
  rw [gmTotalProb_eq_sum_gmCoordTerm (hk_last (NeZero.pos n)),
    gmTotalProb_eq_sum_gmCoordTerm (hgm_last (NeZero.pos n))]
  have hle_j : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))),
      gmCoordTerm n j.1 (k ⟨j.1, by omega⟩) ≤
        gmCoordTerm n j.1 (gmDecisionNumbers n ⟨j.1, by omega⟩) := fun j _ ↦ by
    by_cases heq : k ⟨j.1, by omega⟩ = gmDecisionNumbers n ⟨j.1, by omega⟩
    · rw [heq]
    · have hj : j.1 + 1 < n := by omega
      rw [gmDecisionNumbers_apply]
      exact (gmCoordTerm_lt_of_ne hj (hk_mem _) (by simpa [gmDecisionNumbers_apply] using heq)).le
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin (n - 1))),
      gmCoordTerm n j.1 (k ⟨j.1, by omega⟩) <
        gmCoordTerm n j.1 (gmDecisionNumbers n ⟨j.1, by omega⟩) := by
    have hex_i : ∃ i : Fin n, k i ≠ gmDecisionNumbers n i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    have hi_lt : (i : ℕ) < n - 1 := by
      by_contra hge
      have hi_eq : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
        Fin.ext (by simp only; have := i.isLt; omega)
      subst hi_eq
      exact hi ((hk_last (NeZero.pos n)).trans (hgm_last (NeZero.pos n)).symm)
    refine ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, ?_⟩
    have hj : i.1 + 1 < n := by omega
    rw [gmDecisionNumbers_apply]
    exact gmCoordTerm_lt_of_ne hj (hk_mem i) (by simpa [gmDecisionNumbers_apply] using hi)
  linarith [Finset.sum_lt_sum hle_j hex]

/-- **Proposition 1 (strict suboptimality for `n ≥ 3`)**: for every `n ≥ 3`, the optimal
pre-commitment win probability is strictly smaller than the optimal adaptive win probability,
`v_pc(n) < v(n)`. -/
theorem optPrecommitValue_lt_optAdaptiveValue {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    optPrecommitValue n < optAdaptiveValue n := by
  obtain ⟨kStar, hkStar, hEq, _⟩ := exists_optPrecommitValue_attained n
  rw [hEq, optAdaptiveValue_eq_gmTotalProb n]
  by_cases hgm : kStar = gmDecisionNumbers n
  · subst hgm
    rw [← stopWinProb_gm_eq_gmTotalProb hkStar]
    have hlt : gmDecisionNumbers n ⟨1, by omega⟩ < gmDecisionNumbers n 0 :=
      strictAnti_gmDecisionNumbers n (by simp [Fin.lt_def])
    exact stopWinProb_precommit_lt_gm_of_lt hkStar (r := ⟨1, by omega⟩) one_pos
      (by dsimp; omega) hlt
  · have hcoupl := (coupling_gmStopIdx_sub_precommitStopIdx kStar).2
    have hgm_lt := gmTotalProb_lt_gmDecisionNumbers_of_ne hkStar hgm
    rw [stopWinProb_gm_eq_gmTotalProb hkStar] at hcoupl
    linarith

/-! ### Monotonicity of `v(n)`, asymptotic limit `v_∞`, Proposition 1, and Remark 1 -/

private lemma uniformMeasure_restrict_Ioc_eq_map_affine {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (TauCeti.Probability.uniformMeasure 0 1).restrict (Set.Ioc m 1) =
      ENNReal.ofReal (1 - m) •
        (TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ m + (1 - m) * t) := by
  let ψ : ℝ → ℝ := fun t ↦ m + (1 - m) * t
  have hψ_meas : Measurable ψ := by fun_prop
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, Measure.map_apply hψ_meas hs,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hsub_ioc : s ∩ Set.Ioc m 1 ∩ Set.Ioc (0 : ℝ) 1 = s ∩ Set.Ioc m 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hm0.trans h.2.1, h.2.2⟩⟩
  have hpre : ψ ⁻¹' s ∩ Set.Ioc (0 : ℝ) 1 = ψ ⁻¹' (s ∩ Set.Ioc m 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, ψ]
    constructor
    · rintro ⟨hs_t, ht0, ht1⟩
      exact ⟨hs_t, by nlinarith, by nlinarith⟩
    · rintro ⟨hs_t, hmt, ht1⟩
      exact ⟨hs_t, by nlinarith, by nlinarith⟩
  rw [hsub_ioc, hpre]
  have hvol : volume (ψ ⁻¹' (s ∩ Set.Ioc m 1)) =
      ENNReal.ofReal ((1 - m)⁻¹) * volume (s ∩ Set.Ioc m 1) := by
    have hcomp : ψ = (fun u ↦ m + u) ∘ (fun t ↦ (1 - m) * t) := rfl
    rw [hcomp, Set.preimage_comp, Real.volume_preimage_mul_left h1m.ne',
      measure_preimage_add, abs_of_pos (inv_pos.mpr h1m)]
  rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul h1m.le, mul_inv_cancel₀ h1m.ne',
    ENNReal.ofReal_one, one_mul]

private lemma stdUniformPi_restrict_Ioc_eq_map_affine (n : ℕ) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (stdUniformPi n).restrict (Set.univ.pi fun _ : Fin n ↦ Set.Ioc m 1) =
      ENNReal.ofReal ((1 - m) ^ n) •
        (stdUniformPi n).map (fun (x : Fin n → ℝ) (i : Fin n) ↦ m + (1 - m) * x i) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let ψ : ℝ → ℝ := fun t ↦ m + (1 - m) * t
  have hψ_meas : Measurable ψ := by fun_prop
  have h1m : 0 ≤ 1 - m := (sub_pos.mpr hm1).le
  have : IsProbabilityMeasure (U.map ψ) :=
    ⟨by rw [Measure.map_apply hψ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - m) • U.map ψ) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [stdUniformPi_def, Measure.restrict_pi_pi]
  simp_rw [uniformMeasure_restrict_Ioc_eq_map_affine hm0 hm1]
  have hpi_smul :
      (Measure.pi fun _ : Fin n ↦ ENNReal.ofReal (1 - m) • U.map ψ) =
        ENNReal.ofReal ((1 - m) ^ n) • Measure.pi fun _ : Fin n ↦ U.map ψ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow h1m]
  have hpi_map :
      (Measure.pi fun _ : Fin n ↦ U.map ψ) =
        (Measure.pi fun _ : Fin n ↦ U).map (fun (x : Fin n → ℝ) (i : Fin n) ↦ ψ (x i)) := by
    have hmeas_aff : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ ψ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hψ_meas.comp (measurable_pi_apply i)
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmeas_aff (MeasurableSet.univ_pi hs)]
    have hpre : (fun (x : Fin n → ℝ) (i : Fin n) ↦ ψ (x i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ ψ ⁻¹' s i := by
      ext x; simp
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hψ_meas (hs i)).symm
  rw [hpi_smul, hpi_map]

private def dropMinStop {n : ℕ} [NeZero n] (τ : (Fin (n + 1) → ℝ) → Fin (n + 1))
    (j : Fin (n + 1)) (m : ℝ) (x : Fin n → ℝ) : Fin n :=
  let y : Fin (n + 1) → ℝ := j.insertNth m (fun i ↦ m + (1 - m) * x i)
  let t : Fin (n + 1) := τ y
  if hlt : (t : ℕ) < (j : ℕ) then ⟨t.1, by omega⟩
  else if hgt : (j : ℕ) < (t : ℕ) then ⟨t.1 - 1, by have := t.isLt; omega⟩
  else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

private lemma isAdaptedStoppingTime_dropMinStop {n : ℕ} [NeZero n]
    {τ : (Fin (n + 1) → ℝ) → Fin (n + 1)} (hτ : IsAdaptedStoppingTime τ)
    (j : Fin (n + 1)) (m : ℝ) :
    IsAdaptedStoppingTime (dropMinStop τ j m) := by
  let ι : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x ↦ j.insertNth m (fun i ↦ m + (1 - m) * x i)
  rw [isAdaptedStoppingTime_iff]
  intro r
  by_cases hr_last : (r : ℕ) + 1 < n
  · by_cases hrj : (r : ℕ) < (j : ℕ)
    · let r' : Fin (n + 1) := ⟨r.1, by omega⟩
      have hset : {x : Fin n → ℝ | dropMinStop τ j m x ≤ r} = ι ⁻¹' {y | τ y ≤ r'} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, dropMinStop, ι]
        split_ifs with hlt hgt
        · simp [Fin.le_def, r']
        · simp only [Fin.le_def, r']
          constructor <;> intro h <;> omega
        · simp only [Fin.le_def, r']
          constructor <;> intro h <;> omega
      rw [hset]
      have hι_meas : Measurable[naturalFiltration n r, naturalFiltration (n + 1) r'] ι := by
        rw [naturalFiltration_def, naturalFiltration_def, Filtration.piLE, Filtration.piLE]
        refine Measurable.of_comap_le ?_
        rw [MeasurableSpace.comap_comp]
        let g : ((i : Set.Iic r) → ℝ) → ((k : Set.Iic r') → ℝ) := fun y k ↦
          m + (1 - m) * y ⟨⟨k.1.1, lt_of_le_of_lt (Fin.le_def.mp k.2) r.isLt⟩,
            Fin.le_def.mpr (Fin.le_def.mp k.2)⟩
        have hcomp : Preorder.restrictLe r' ∘ ι = g ∘ Preorder.restrictLe r := by
          ext x ⟨k, hk⟩
          have hkj : k < j := Fin.lt_def.mpr (lt_of_le_of_lt (Fin.le_def.mp hk) hrj)
          have hkn : (k : ℕ) < n := lt_of_le_of_lt (Fin.le_def.mp hk) r.isLt
          have hcast : k = j.succAbove ⟨k.1, hkn⟩ := by
            rw [Fin.succAbove_of_castSucc_lt j ⟨k.1, hkn⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hkj))]
            rfl
          change j.insertNth (α := fun _ ↦ ℝ) m (fun i ↦ m + (1 - m) * x i) k =
            m + (1 - m) * x ⟨k.1, hkn⟩
          conv_lhs => rw [hcast]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
            (fun i ↦ m + (1 - m) * x i) ⟨k.1, hkn⟩
        have hg : Measurable g := measurable_pi_iff.mpr fun k ↦ by fun_prop
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hg.comap_le
      exact hι_meas (hτ.measurableSet_le r')
    · let r' : Fin (n + 1) := ⟨r.1 + 1, by omega⟩
      have hset : {x : Fin n → ℝ | dropMinStop τ j m x ≤ r} =
          ι ⁻¹' ({y | τ y ≤ r'} \ {y | τ y = j}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, dropMinStop, ι]
        split_ifs with hlt hgt
        · simp only [Fin.le_def, Fin.ext_iff, r']
          exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by omega⟩
        · simp only [Fin.le_def, Fin.ext_iff, r']
          exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
        · have heq : τ (j.insertNth m fun i ↦ m + (1 - m) * x i) = j := Fin.ext (by omega)
          simp only [Fin.le_def, heq, not_true_eq_false, and_false, iff_false]
          omega
      rw [hset]
      have hι_meas : Measurable[naturalFiltration n r, naturalFiltration (n + 1) r'] ι := by
        rw [naturalFiltration_def, naturalFiltration_def, Filtration.piLE, Filtration.piLE]
        refine Measurable.of_comap_le ?_
        rw [MeasurableSpace.comap_comp]
        let g : ((i : Set.Iic r) → ℝ) → ((k : Set.Iic r') → ℝ) := fun y k ↦
          if hkj : k.1 < j then
            m + (1 - m) * y ⟨⟨k.1.1, by have := j.isLt; have := Fin.lt_def.mp hkj; omega⟩,
              Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hkj; omega)⟩
          else if hjk : j < k.1 then
            m + (1 - m) * y ⟨⟨k.1.1 - 1, by have := k.1.isLt; omega⟩,
              Fin.le_def.mpr (by dsimp; have := Fin.le_def.mp k.2; dsimp [r'] at this; omega)⟩
          else m
        have hcomp : Preorder.restrictLe r' ∘ ι = g ∘ Preorder.restrictLe r := by
          ext x ⟨k, hk⟩
          change j.insertNth (α := fun _ ↦ ℝ) m (fun i ↦ m + (1 - m) * x i) k =
            g (Preorder.restrictLe r x) ⟨k, hk⟩
          dsimp only [g]
          split_ifs with hkj hjk
          · have hkn : (k : ℕ) < n := by have := j.isLt; have := Fin.lt_def.mp hkj; omega
            have hcast : k = j.succAbove ⟨k.1, hkn⟩ := by
              rw [Fin.succAbove_of_castSucc_lt j ⟨k.1, hkn⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hkj))]
              rfl
            conv_lhs => rw [hcast]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
              (fun i ↦ m + (1 - m) * x i) ⟨k.1, hkn⟩
          · have hk1 : (k : ℕ) - 1 < n := by have := k.isLt; omega
            have hcast : k = j.succAbove ⟨k.1 - 1, hk1⟩ := by
              rw [Fin.succAbove_of_le_castSucc j ⟨k.1 - 1, hk1⟩
                (Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hjk; omega))]
              ext; dsimp; have := Fin.lt_def.mp hjk; omega
            conv_lhs => rw [hcast]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
              (fun i ↦ m + (1 - m) * x i) ⟨k.1 - 1, hk1⟩
          · have hkeq : k = j := le_antisymm (not_lt.mp hjk) (not_lt.mp hkj)
            subst hkeq
            exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) k m (fun i ↦ m + (1 - m) * x i)
        have hg : Measurable g := by
          refine measurable_pi_iff.mpr fun k ↦ ?_
          dsimp only [g]
          split_ifs <;> fun_prop
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hg.comap_le
      have hjr' : j ≤ r' := Fin.le_def.mpr (by dsimp [r']; omega)
      exact hι_meas ((hτ.measurableSet_le r').diff
        ((naturalFiltration (n + 1)).mono hjr' _ (hτ.measurableSet_eq j)))
  · have huniv : {x : Fin n → ℝ | dropMinStop τ j m x ≤ r} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Fin.le_def.mpr (by have := (dropMinStop τ j m x).isLt; omega)
    rw [huniv]
    exact @MeasurableSet.univ _ (naturalFiltration n r)

/-- **Monotonicity of `v(n)`**: the optimal adaptive win probability is nonincreasing in `n`. -/
theorem antitone_optAdaptiveValue : Antitone (fun k : ℕ ↦ optAdaptiveValue (k + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set n := k + 1
  rw [optAdaptiveValue_def]
  refine csSup_le ⟨_, precommitStopIdx 0, isAdaptedStoppingTime_precommitStopIdx 0, rfl⟩ ?_
  rintro p ⟨τ, hτ, rfl⟩
  let W : Set (Fin (n + 1) → ℝ) := {y | y (τ y) = sampleMax y}
  have hWm : MeasurableSet W := hτ.measurableSet_win
  let B : Fin (n + 1) → Set (Fin (n + 1) → ℝ) :=
    fun j ↦ {y | ∀ i : Fin (n + 1), i ≠ j → y j < y i}
  have hBm : ∀ j : Fin (n + 1), MeasurableSet (B j) := fun j ↦ by
    have hBeq : B j = ⋂ i : Fin (n + 1), ⋂ (_ : i ≠ j), {y : Fin (n + 1) → ℝ | y j < y i} := by
      ext y; simp [B]
    rw [hBeq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  have hdisj : Pairwise fun j₁ j₂ : Fin (n + 1) ↦ Disjoint (W ∩ B j₁) (W ∩ B j₂) :=
    fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      absurd (h₁.2 j₂ hne.symm) (not_lt_of_gt (h₂.2 j₁ hne))
  have hcover : (stdUniformPi (n + 1)).real W =
      ∑ j : Fin (n + 1), (stdUniformPi (n + 1)).real (W ∩ B j) := by
    rw [← measureReal_iUnion_fintype hdisj (fun j ↦ hWm.inter (hBm j))]
    refine measureReal_congr ?_
    filter_upwards [ae_injective_stdUniformPi (n + 1)] with y hinj
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
    refine ⟨j, hy, fun i hij ↦ lt_of_le_of_ne (hj ▸ Finset.inf'_le y (Finset.mem_univ i)) fun hEq ↦
      hij (hinj hEq.symm)⟩
  have hbound_j : ∀ j : Fin (n + 1),
      (stdUniformPi (n + 1)).real (W ∩ B j) ≤ optAdaptiveValue n / ((n + 1 : ℕ) : ℝ) := by
    intro j
    let U := TauCeti.Probability.uniformMeasure 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hmp_symm : MeasurePreserving e.symm (U.prod (stdUniformPi n)) (stdUniformPi (n + 1)) := by
      have hmp : MeasurePreserving e (stdUniformPi (n + 1)) (U.prod (stdUniformPi n)) := by
        rw [stdUniformPi_def, stdUniformPi_def]
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ U) j
      exact hmp.symm e
    let φ : (Fin (n + 1) → ℝ) → ℝ := (W ∩ B j).indicator fun _ ↦ 1
    have hφ_int : Integrable (fun q ↦ φ (e.symm q)) (U.prod (stdUniformPi n)) :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).2
        ((integrable_const (1 : ℝ)).indicator (hWm.inter (hBm j)))
    have hstep1 : (stdUniformPi (n + 1)).real (W ∩ B j) =
        ∫ m, (∫ z, φ (e.symm (m, z)) ∂stdUniformPi n) ∂U := by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator (hWm.inter (hBm j))]
      change ∫ y, φ y ∂stdUniformPi (n + 1) = _
      rw [← hmp_symm.integral_comp' φ, integral_prod _ hφ_int]
    have hinner_le : ∀ᵐ m ∂U,
        (∫ z, φ (e.symm (m, z)) ∂stdUniformPi n) ≤ (1 - m) ^ n * optAdaptiveValue n := by
      have hm_ne1 : ∀ᵐ m ∂U, m ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp only [not_not, Set.ofPred_eq_eq_singleton]
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hsub : ({(1 : ℝ)} ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) ⊆ {1} := Set.inter_subset_left
        rw [measure_mono_null hsub (measure_singleton 1), mul_zero]
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1),
        hm_ne1] with m hm hm1_ne
      have hm0 : 0 < m := hm.1
      have hm1 : m < 1 := lt_of_le_of_ne hm.2 hm1_ne
      have h1m : 0 < 1 - m := sub_pos.mpr hm1
      let box : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc m 1
      let E_m : Set (Fin n → ℝ) := {z | j.insertNth m z ∈ W}
      let S_m : Set (Fin n → ℝ) := (fun z : Fin n → ℝ ↦ e.symm (m, z)) ⁻¹' (W ∩ B j)
      have hmeas_ins : Measurable (fun z : Fin n → ℝ ↦ e.symm (m, z)) :=
        e.symm.measurable.comp (measurable_const.prodMk measurable_id)
      have he_eq : ∀ z : Fin n → ℝ, e.symm (m, z) = j.insertNth m z := fun z ↦ by
        ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hEm_meas : MeasurableSet E_m := by
        have : E_m = (fun z : Fin n → ℝ ↦ e.symm (m, z)) ⁻¹' W := by
          ext z; simp [E_m, he_eq z]
        rw [this]; exact hmeas_ins hWm
      have hSm_meas : MeasurableSet S_m := hmeas_ins (hWm.inter (hBm j))
      have hLHS_real : (∫ z, φ (e.symm (m, z)) ∂stdUniformPi n) = (stdUniformPi n).real S_m := by
        have hφ_eq : (fun z : Fin n → ℝ ↦ φ (e.symm (m, z))) = S_m.indicator fun _ ↦ 1 := by
          classical
          ext z; simp [φ, S_m, Set.indicator_apply]
        rw [hφ_eq, integral_indicator hSm_meas, setIntegral_one_eq_measureReal]
      have hle_box : (stdUniformPi n).real S_m ≤ ((stdUniformPi n).restrict box).real E_m := by
        rw [Measure.real, Measure.real, Measure.restrict_apply hEm_meas]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_mem_Ioc_stdUniformPi n] with z hz hzm
        obtain ⟨hW, hBj⟩ := hzm
        refine ⟨by simpa [E_m, he_eq z] using hW, fun i _ ↦ ?_⟩
        have hgt : m < z i := by
          have hlt := hBj (j.succAbove i) (Fin.succAbove_ne j i)
          simpa [he_eq z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hlt
        exact ⟨hgt, (hz i).2⟩
      have hres_eq : ((stdUniformPi n).restrict box).real E_m =
          (1 - m) ^ n * (stdUniformPi n).real
            {x : Fin n → ℝ | j.insertNth m (fun i ↦ m + (1 - m) * x i) ∈ W} := by
        let aff : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦ m + (1 - m) * x i
        have haff_meas : Measurable aff := measurable_pi_iff.mpr fun i ↦ by fun_prop
        rw [Measure.real, stdUniformPi_restrict_Ioc_eq_map_affine n hm0 hm1,
          smul_apply, smul_eq_mul, Measure.map_apply haff_meas hEm_meas,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1m.le n)]
        rfl
      have hsub_drop : (stdUniformPi n).real
          {x : Fin n → ℝ | j.insertNth m (fun i ↦ m + (1 - m) * x i) ∈ W} ≤
            stopWinProb n (dropMinStop τ j m) := by
        rw [stopWinProb_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_mem_Ioc_stdUniformPi n] with x hx hwin
        let y : Fin (n + 1) → ℝ := j.insertNth m (fun i ↦ m + (1 - m) * x i)
        have hsmax_pos : 0 < sampleMax x := (hx 0).1.trans_le (le_sampleMax x 0)
        have hsmax_y : sampleMax y = m + (1 - m) * sampleMax x := by
          refine le_antisymm ?_ ?_
          · rw [sampleMax_le_iff]
            intro i
            by_cases hij : i = j
            · subst hij
              have hyj : y i = m :=
                Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i m (fun l ↦ m + (1 - m) * x l)
              rw [hyj]
              linarith [mul_pos h1m hsmax_pos]
            · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
              have hyl : y (j.succAbove l) = m + (1 - m) * x l :=
                Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m (fun l ↦ m + (1 - m) * x l) l
              rw [hyl]
              linarith [mul_le_mul_of_nonneg_left (le_sampleMax x l) h1m.le]
          · obtain ⟨i₀, hi₀⟩ := exists_eq_sampleMax x
            have hyi₀ : y (j.succAbove i₀) = m + (1 - m) * sampleMax x := by
              rw [← hi₀]
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
                (fun l ↦ m + (1 - m) * x l) i₀
            rw [← hyi₀]
            exact le_sampleMax y (j.succAbove i₀)
        have hτ_ne : τ y ≠ j := by
          intro hEq
          have h1 : y (τ y) = m := by
            rw [hEq]
            exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j m (fun l ↦ m + (1 - m) * x l)
          have h2 : y (τ y) = sampleMax y := hwin
          linarith [mul_pos h1m hsmax_pos]
        have hy_drop : y (τ y) = m + (1 - m) * x (dropMinStop τ j m x) := by
          dsimp only [dropMinStop]
          change y (τ y) = m + (1 - m) * x
            (if hlt : ((τ y : Fin (n + 1)) : ℕ) < (j : ℕ) then ⟨(τ y).1, by omega⟩
            else if hgt : (j : ℕ) < ((τ y : Fin (n + 1)) : ℕ) then
              ⟨(τ y).1 - 1, by have := (τ y).isLt; omega⟩
            else ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩)
          split_ifs with hlt hgt
          · have hcast : τ y = j.succAbove ⟨(τ y).1, by omega⟩ := by
              rw [Fin.succAbove_of_castSucc_lt j ⟨(τ y).1, by omega⟩ (Fin.lt_def.mpr hlt)]
              rfl
            conv_lhs => rw [hcast]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
              (fun l ↦ m + (1 - m) * x l) _
          · have hcast : τ y = j.succAbove ⟨(τ y).1 - 1, by have := (τ y).isLt; omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc j ⟨(τ y).1 - 1, by have := (τ y).isLt; omega⟩
                (Fin.le_def.mpr (by dsimp; omega))]
              ext; dsimp; omega
            conv_lhs => rw [hcast]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j m
              (fun l ↦ m + (1 - m) * x l) _
          · exact absurd (Fin.ext (by omega)) hτ_ne
        have hwin' : m + (1 - m) * x (dropMinStop τ j m x) = m + (1 - m) * sampleMax x := by
          rw [← hy_drop, ← hsmax_y]; exact hwin
        exact mul_left_cancel₀ h1m.ne' (by linarith)
      have hdrop_le : stopWinProb n (dropMinStop τ j m) ≤ optAdaptiveValue n :=
        stopWinProb_le_optAdaptiveValue (isAdaptedStoppingTime_dropMinStop hτ j m)
      rw [hLHS_real]
      calc (stdUniformPi n).real S_m
          ≤ ((stdUniformPi n).restrict box).real E_m := hle_box
        _ = (1 - m) ^ n * (stdUniformPi n).real
              {x : Fin n → ℝ | j.insertNth m (fun i ↦ m + (1 - m) * x i) ∈ W} := hres_eq
        _ ≤ (1 - m) ^ n * optAdaptiveValue n :=
            mul_le_mul_of_nonneg_left (hsub_drop.trans hdrop_le) (pow_nonneg h1m.le n)
    have hrhs_int : Integrable (fun m : ℝ ↦ (1 - m) ^ n * optAdaptiveValue n) U := by
      refine Integrable.of_bound (by fun_prop : Continuous fun m : ℝ ↦
          (1 - m) ^ n * optAdaptiveValue n).aestronglyMeasurable 1 ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)]
        with m hm
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr hm.2) n) (optAdaptiveValue_nonneg n))]
      have hpow : (1 - m) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hm.2) (by linarith [hm.1])
      nlinarith [optAdaptiveValue_le_one n, optAdaptiveValue_nonneg n]
    have hrhs_eval : (∫ m, (1 - m) ^ n * optAdaptiveValue n ∂U) =
        optAdaptiveValue n / ((n + 1 : ℕ) : ℝ) := by
      rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
      simp only [sub_zero, inv_one, one_smul]
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ)]
      simp [integral_pow, mul_comm, div_eq_mul_inv]
    rw [hstep1, ← hrhs_eval]
    exact integral_mono_ae hφ_int.integral_prod_left hrhs_int hinner_le
  rw [stopWinProb_def, hcover]
  have hsum_le : ∑ j : Fin (n + 1), (stdUniformPi (n + 1)).real (W ∩ B j) ≤
      ∑ _j : Fin (n + 1), optAdaptiveValue n / ((n + 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ hbound_j j
  have hconst : ∑ _j : Fin (n + 1), optAdaptiveValue n / ((n + 1 : ℕ) : ℝ) =
      optAdaptiveValue n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  linarith

/-- The asymptotic optimal adaptive win probability `v_∞ = lim_{n → ∞} v(n)`. -/
def optAdaptiveLimit : ℝ := ⨅ m : ℕ, optAdaptiveValue (m + 1)

theorem optAdaptiveLimit_def : optAdaptiveLimit = ⨅ m : ℕ, optAdaptiveValue (m + 1) := by rfl

theorem optAdaptiveLimit_le (m : ℕ) : optAdaptiveLimit ≤ optAdaptiveValue (m + 1) := by
  rw [optAdaptiveLimit_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ optAdaptiveValue_nonneg (k + 1)⟩ m

/-- `v(n)` decreases to `optAdaptiveLimit` as `n → ∞`. -/
theorem tendsto_optAdaptiveValue :
    Tendsto (fun m : ℕ ↦ optAdaptiveValue (m + 1)) atTop (𝓝 optAdaptiveLimit) :=
  tendsto_atTop_ciInf antitone_optAdaptiveValue
    ⟨0, Set.forall_mem_range.mpr fun k ↦ optAdaptiveValue_nonneg (k + 1)⟩

/-- **Proposition 1 (asymptotic bound)**: `limsup_{n → ∞} v_pc(n) ≤ v_∞`. -/
theorem limsup_optPrecommitValue_le_optAdaptiveLimit :
    Filter.limsup (fun m : ℕ ↦ optPrecommitValue (m + 1)) atTop ≤ optAdaptiveLimit := by
  rw [← tendsto_optAdaptiveValue.limsup_eq]
  refine Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun m ↦ optPrecommitValue_le_optAdaptiveValue (m + 1))
    ⟨0, fun a ha ↦ by
      obtain ⟨m, hm⟩ := (Filter.eventually_map.mp ha).exists
      exact (optPrecommitValue_nonneg (m + 1)).trans hm⟩
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
      optAdaptiveValue_le_one (m + 1))⟩

/-- Certified non-degenerate bounds `0.5172 < v_∞ < 0.6844`. -/
theorem optAdaptiveLimit_bounds : 0.5172 < optAdaptiveLimit ∧ optAdaptiveLimit < 0.6844 := by
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun m : ℕ ↦
        pwIdenticalTotal (m + 1) (1 - 1.503 / ((m + 1 : ℕ) : ℝ)))
        atTop (𝓝 (gmSingleKAsymp 1.503)) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pwIdenticalTotal_one_sub_div (μ := 1.503) (by norm_num))
    have hle : ∀ᶠ m : ℕ in atTop,
        pwIdenticalTotal (m + 1) (1 - 1.503 / ((m + 1 : ℕ) : ℝ)) ≤
          optAdaptiveValue (m + 1) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hge : (1.503 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
        linarith
      have hmem : (1 - 1.503 / ((m + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ((div_le_one hm_pos).mpr hge),
          sub_le_self _ (div_nonneg (by norm_num) hm_pos.le)⟩
      have hsimp : constThreshVec (m + 1) (1 - 1.503 / ((m + 1 : ℕ) : ℝ)) ∈
          thresholdSimplex (m + 1) := by
        rw [mem_thresholdSimplex_iff]
        exact ⟨constThreshVec_mem_Icc (m + 1) hmem, constThreshVec_antitone (m + 1) hmem.1,
          fun _ ↦ constThreshVec_last _⟩
      rw [← measureReal_precommitWin_const_eq_pwIdenticalTotal hmem, ← stopWinProb_def]
      exact (stopWinProb_le_optPrecommitValue hsimp).trans
        (optPrecommitValue_le_optAdaptiveValue (m + 1))
    have hle_lim : gmSingleKAsymp 1.503 ≤ optAdaptiveLimit :=
      le_of_tendsto_of_tendsto hlim tendsto_optAdaptiveValue hle
    have hgm := (abs_sub_lt_iff.mp abs_gmSingleKAsymp_sub_1503).2
    norm_num at hgm hle_lim ⊢
    linarith
  · have hle3 : optAdaptiveLimit ≤ optAdaptiveValue 3 := optAdaptiveLimit_le 2
    have h3 := (abs_sub_lt_iff.mp abs_optAdaptiveValue_three_sub).1
    norm_num at h3 ⊢
    linarith

/-- **Proposition 1 (repaired at the `n = 2` boundary)**:
1. `v_pc(n) ≤ v(n)` for every `n ≥ 1`;
2. `v_pc(n) < v(n)` for every `n ≥ 3` (whereas `v_pc(2) = v(2) = 3 / 4`, see
   `optPrecommitValue_two_eq_optAdaptiveValue_two`);
3. `limsup_{n → ∞} v_pc(n) ≤ v_∞`. -/
theorem proposition_subopt :
    (∀ (n : ℕ) [NeZero n], optPrecommitValue n ≤ optAdaptiveValue n) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → optPrecommitValue n < optAdaptiveValue n) ∧
    Filter.limsup (fun m : ℕ ↦ optPrecommitValue (m + 1)) atTop ≤ optAdaptiveLimit :=
  ⟨fun n _ ↦ optPrecommitValue_le_optAdaptiveValue n,
   fun _ _ hn ↦ optPrecommitValue_lt_optAdaptiveValue hn,
   limsup_optPrecommitValue_le_optAdaptiveLimit⟩

/-! ### Section 8.1, Remark 1: Scaling-limit functional consistency check -/

/-- **Remark 1 (Section 8.1, consistency check)**: for any constant profile `β(t) ≡ μ` with
`μ ≥ 0`, the Section 8.1 scaling-limit functional `V(μ) = ∫_0^1 ∫_0^μ e^{-y} e^{-(μ - y) t} dy dt`
equals the Gilbert–Mosteller single-threshold asymptotic constant `gmSingleKAsymp μ` (Eq. (3)). -/
theorem scalingFunctionalConst_eq_gmSingleKAsymp {μ : ℝ} (hμ : 0 ≤ μ) :
    (∫ t in (0 : ℝ)..1, ∫ y in (0 : ℝ)..μ, Real.exp (-y) * Real.exp (-((μ - y) * t))) =
      gmSingleKAsymp μ := by
  let f : ℝ → ℝ → ℝ := fun t y ↦ Real.exp (-y) * Real.exp (-((μ - y) * t))
  have hf_cont : Continuous (Function.uncurry f) := by
    have : Function.uncurry f =
        fun p : ℝ × ℝ ↦ Real.exp (-p.2) * Real.exp (-((μ - p.2) * p.1)) := rfl
    rw [this]; fun_prop
  have hswap : (∫ t in (0 : ℝ)..1, ∫ y in (0 : ℝ)..μ, f t y) =
      ∫ y in (0 : ℝ)..μ, ∫ t in (0 : ℝ)..1, f t y := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hμ]
    simp_rw [intervalIntegral.integral_of_le hμ, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_integral_swap ?_
    rw [Measure.prod_restrict]
    exact (hf_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := μ)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [hswap, gmSingleKAsymp_eq_integral_sub μ]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton μ)] with y hy _
  have hμy : μ - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  let F : ℝ → ℝ := fun t ↦ Real.exp (-y) * (Real.exp (-((μ - y) * t)) / (-(μ - y)))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f t y) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((μ - y) * s)) (-(μ - y)) t := by
      have := ((hasDerivAt_id' t).const_mul (μ - y)).fun_neg
      simpa [mul_one] using this
    have hd := ((hlin.exp).div_const (-(μ - y))).const_mul (Real.exp (-y))
    convert hd using 1
    dsimp [f]
    field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t ↦ f t y).intervalIntegrable 0 1)
  rw [hftc]
  dsimp [F]
  have hexp_add : Real.exp (-y) * Real.exp (-(μ - y)) = Real.exp (-μ) := by
    rw [← Real.exp_add]; ring_nf
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  linarith [hexp_add]

end Papers.arxiv_1805_11556
