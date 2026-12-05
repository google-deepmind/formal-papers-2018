module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.Defs
public import Papers.arxiv_1805_11556.UniformOrder

/-!
# Pre-Commitment Best-Choice Problem: Exact Finite-$n$ Formulas and Special Cases

Exact finite-$n$ probabilistic formulas for the pre-commitment full-information best-choice problem
with $n$ i.i.d. $\mathrm{Uniform}(0, 1)$ draws and nonincreasing round thresholds
$k_1 \ge \dots \ge k_n$, evaluated both on the canonical product measure `stdUniformPi n` and on
arbitrary probability spaces `(Ω, P)` carrying `iIndepFun` uniform variables (`arXiv:1805.11556v2`,
`PreCommitment.tex`).

## Main declarations

* **Piecewise 1D integral and closed-form continuation probability (Eqs. (7)–(8))**:
  `Papers.arxiv_1805_11556.integral_mul_prod_min_eq_pcFormula`,
  `Papers.arxiv_1805_11556.measureReal_continueBefore_eq_pcFormula`, and
  `Papers.arxiv_1805_11556.measureReal_continueBefore_iid`.
* **Closed-form round probabilities (Eqs. (4)–(6) and (9))**:
  `Papers.arxiv_1805_11556.measureReal_falseNegAt_eq_pfnFormula`,
  `Papers.arxiv_1805_11556.measureReal_falseNegAt_iid`,
  `Papers.arxiv_1805_11556.measureReal_winAt_eq_rec`,
  `Papers.arxiv_1805_11556.measureReal_winAt_eq_pwFormula`,
  `Papers.arxiv_1805_11556.measureReal_winAt_iid`,
  `Papers.arxiv_1805_11556.measureReal_falsePosAt_eq_rec`,
  `Papers.arxiv_1805_11556.measureReal_falsePosAt_eq_pfpFormula`, and
  `Papers.arxiv_1805_11556.measureReal_falsePosAt_iid`.
* **Total win probability (Eq. (10)) and equal first-round error property (Section 6)**:
  `Papers.arxiv_1805_11556.measurableSet_precommitStopIdx_win`,
  `Papers.arxiv_1805_11556.measureReal_precommitStopIdx_win_eq_pwTotalFormula`,
  `Papers.arxiv_1805_11556.measureReal_precommitStopIdx_win_iid`, and
  `Papers.arxiv_1805_11556.measureReal_falsePosAt_zero_eq_falseNegAt_zero`.
* **Identical decision numbers (Eqs. (11)–(13))**:
  `Papers.arxiv_1805_11556.constThreshVec`,
  `Papers.arxiv_1805_11556.measureReal_winAt_const_eq_pwIdentical`,
  `Papers.arxiv_1805_11556.measureReal_winAt_const_eq_pwIdenticalFactor`,
  `Papers.arxiv_1805_11556.measureReal_precommitWin_const_eq_pwIdenticalTotal`, and
  `Papers.arxiv_1805_11556.measureReal_precommitWin_const_eq_digamma`.
* **Explicit small-$n$ specializations ($n = 2..6$)**:
  `Papers.arxiv_1805_11556.probabilities_n2`, `Papers.arxiv_1805_11556.probabilities_n3`,
  `Papers.arxiv_1805_11556.pwTotalFormula_three`,
  `Papers.arxiv_1805_11556.probabilities_n4`, `Papers.arxiv_1805_11556.pcFormula_n5`,
  `Papers.arxiv_1805_11556.pcFormula_n6`,
  `Papers.arxiv_1805_11556.pwIdentical_n2_to_n6`, and
  `Papers.arxiv_1805_11556.measureReal_precommitWin_two_half`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 4, Eqs. (4)–(10) (lines 200–254): `integral_mul_prod_min_eq_pcFormula`,
  `measureReal_continueBefore_eq_pcFormula`, `measureReal_falseNegAt_eq_pfnFormula`,
  `measureReal_winAt_eq_rec`, `measureReal_winAt_eq_pwFormula`, `measureReal_falsePosAt_eq_rec`,
  `measureReal_falsePosAt_eq_pfpFormula`, `measureReal_precommitStopIdx_win_eq_pwTotalFormula`,
  plus explicit closed-form specializations for `n = 2..6`.
* Section 5, Eqs. (11)–(13) (lines 255–277): `constThreshVec`,
  `measureReal_winAt_const_eq_pwIdentical`, `measureReal_winAt_const_eq_pwIdenticalFactor`,
  `measureReal_precommitWin_const_eq_pwIdenticalTotal`,
  `measureReal_precommitWin_const_eq_digamma`, `pwIdentical_n2_to_n6`.
* Section 6 (lines 290–292): `measureReal_falsePosAt_zero_eq_falseNegAt_zero`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1805_11556

/-! ### 1D piecewise integral and closed-form continuation probability -/

/-- Closed-form evaluation of the 1D piecewise integral arising from the remaining-maximum
Fubini decomposition for `1 ≤ r < n` and nonincreasing thresholds in `[0, 1]` (Eq. (7)). -/
theorem integral_mul_prod_min_eq_pcFormula {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    ((n - r : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t =
      pcFormula n r (threshOfVec k) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t
  have hf_cont : Continuous f :=
    (continuous_pow _).mul (continuous_finsetProd Finset.univ fun _ _ ↦
      continuous_const.min continuous_id)
  let b : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if hi : i ≤ r then k ⟨i - 1, by omega⟩ else 0
  have hb0 : b 0 = 1 := by simp [b]
  have hb_last : b (r + 1) = 0 := by simp [b]
  have hb_mem : ∀ {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r), b i = k ⟨i - 1, by omega⟩ :=
    fun {i} hi1 hir ↦ by simp [b, show i ≠ 0 by omega, hir]
  have hb_thresh : ∀ {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r), b i = threshOfVec k i :=
    fun {i} hi1 hir ↦ by rw [hb_mem hi1 hir, threshOfVec_apply_of_mem _ hi1 (hir.trans hrn.le)]
  have hb_anti : ∀ i ≤ r, b (i + 1) ≤ b i := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · rw [hb0, hb_mem le_rfl hr1]
      exact (hk_mem _).2
    · rcases eq_or_lt_of_le hi with rfl | hir
      · rw [hb_last, hb_mem hi0 le_rfl]
        exact (hk_mem _).1
      · rw [hb_mem (Nat.succ_pos i) hir, hb_mem hi0 hi]
        exact hk_anti (Fin.mk_le_mk.mpr (by omega))
  have hsum_int :
      ∫ t in (0 : ℝ)..1, f t = ∑ i ∈ Finset.range (r + 1), ∫ t in b (i + 1)..b i, f t := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals
      (a := b) (n := r + 1) (f := f) (μ := volume)
      fun i _ ↦ hf_cont.intervalIntegrable _ _
    rw [hb0, hb_last] at hsplit
    rw [intervalIntegral.integral_symm 1 0, ← hsplit, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_symm (b i) (b (i + 1))).symm
  let tailProd : ℕ → ℝ := fun i ↦ ∏ j ∈ Finset.Icc (i + 1) r, threshOfVec k j
  have htailProd_succ : ∀ i < r, tailProd i = b (i + 1) * tailProd (i + 1) := by
    intro i hir
    have hIcc : Finset.Icc (i + 1) r = insert (i + 1) (Finset.Icc (i + 2) r) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    dsimp only [tailProd]
    rw [hIcc, Finset.prod_insert (by simp), ← hb_thresh (Nat.succ_pos i) hir]
  let Q : ℕ → ℝ := fun m ↦ b m ^ (n - r + m) * tailProd m
  have hQ0 : Q 0 = ∏ j ∈ Finset.Icc 1 r, threshOfVec k j := by
    simp [Q, hb0, tailProd]
  have hQlast : Q (r + 1) = 0 := by
    simp [Q, hb_last, zero_pow (by omega : n - r + (r + 1) ≠ 0)]
  have hQ_piece : ∀ i ≤ r,
      ∫ t in b (i + 1)..b i, f t = (Q i - Q (i + 1)) / ((n - r + i : ℕ) : ℝ) := by
    intro i hir
    have hcongr : ∀ t ∈ Set.uIcc (b (i + 1)) (b i),
        f t = t ^ (n - r + i - 1) * tailProd i := by
      intro t ht
      rw [Set.uIcc_of_le (hb_anti i hir)] at ht
      have hsplit :
          (∏ j : Fin r, min (k ⟨j.1, by omega⟩) t) =
            (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < i),
                min (k ⟨j.1, by omega⟩) t) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ ((j : ℕ) < i)),
                min (k ⟨j.1, by omega⟩) t) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : Fin r ↦ (j : ℕ) < i) _).symm
      have hleft :
          (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < i),
              min (k ⟨j.1, by omega⟩) t) = t ^ i := by
        have hcon :
            (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < i),
                min (k ⟨j.1, by omega⟩) t) =
              ∏ _ ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < i), t := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : (j : ℕ) < i := (Finset.mem_filter.mp hj).2
          have hi1 : 1 ≤ i := by omega
          have hle_k : t ≤ k ⟨j.1, by omega⟩ := by
            refine ht.2.trans ?_
            rw [hb_mem hi1 hir]
            exact hk_anti (Fin.mk_le_mk.mpr (by omega))
          exact min_eq_right hle_k
        have hcard :
            (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < i)).card = i := by
          trans (Finset.range i).card
          · exact Finset.card_bij (fun j _ ↦ (j : ℕ))
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hir⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          · exact Finset.card_range i
        rw [hcon, Finset.prod_const, hcard]
      have hright :
          (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ ((j : ℕ) < i)),
              min (k ⟨j.1, by omega⟩) t) = tailProd i := by
        have hcon :
            (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ ((j : ℕ) < i)),
                min (k ⟨j.1, by omega⟩) t) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ ((j : ℕ) < i)),
                k ⟨j.1, by omega⟩ := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hij : i ≤ (j : ℕ) := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
          have hil : i + 1 ≤ r := by omega
          have hk_le : k ⟨j.1, by omega⟩ ≤ t := by
            refine le_trans ?_ ht.1
            rw [hb_mem (Nat.succ_pos i) hil]
            exact hk_anti (Fin.mk_le_mk.mpr hij)
          exact min_eq_left hk_le
        rw [hcon]
        refine Finset.prod_bij (fun j _ ↦ (j : ℕ) + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨by have := Nat.not_lt.mp (Finset.mem_filter.mp hj).2; omega, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun m hm ↦ ⟨⟨m - 1, by have := (Finset.mem_Icc.mp hm).2; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_Icc.mp hm).1; dsimp; omega⟩,
            by have := (Finset.mem_Icc.mp hm).1; dsimp; omega⟩)
          (fun j _ ↦ (threshOfVec_apply_of_mem _ (Nat.succ_pos _)
            (j.isLt.trans_le hrn.le)).symm)
      simp only [f]
      rw [hsplit, hleft, hright, ← mul_assoc, ← pow_add,
        show n - r - 1 + i = n - r + i - 1 by omega]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, integral_pow,
      show n - r + i - 1 + 1 = n - r + i by omega,
      show ((n - r + i - 1 : ℕ) : ℝ) + 1 = ((n - r + i : ℕ) : ℝ) by
        exact_mod_cast show n - r + i - 1 + 1 = n - r + i by omega]
    have hQi1 : b (i + 1) ^ (n - r + i) * tailProd i = Q (i + 1) := by
      rcases eq_or_lt_of_le hir with hir_eq | hlt
      · simp [Q, hir_eq, hb_last, zero_pow (by omega : n - r + r ≠ 0),
          zero_pow (by omega : n - r + (r + 1) ≠ 0)]
      · rw [htailProd_succ i hlt]
        simp only [Q]
        rw [show n - r + (i + 1) = n - r + i + 1 by omega, pow_succ']
        ring
    rw [div_mul_eq_mul_div, sub_mul, hQi1]
  let c : ℕ → ℝ := fun i ↦ ((n - r : ℕ) : ℝ) / ((n - r + i : ℕ) : ℝ)
  have hc0 : c 0 = 1 := by
    have hne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [c, div_self hne]
  have hQ_eq : ∀ m ∈ Finset.Icc 1 r,
      Q m = ∏ j ∈ Finset.Icc 1 r, threshOfVec k j ^ expF m j n r := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hsplit :
        Finset.Icc 1 r = (Finset.Icc 1 (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) r := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hsplit,
      Finset.prod_union (Finset.disjoint_left.mpr fun j hj hj' ↦ by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj hj'; omega),
      Finset.prod_union (Finset.disjoint_singleton_right.mpr
        (by simp only [Finset.mem_Icc]; omega)),
      Finset.prod_singleton, expF_self,
      Finset.prod_eq_one fun j hj ↦ by
        rw [expF_of_gt n r (by have := (Finset.mem_Icc.mp hj).2; omega), pow_zero],
      Finset.prod_congr rfl fun j hj ↦ by
        rw [expF_of_lt n r (by have := (Finset.mem_Icc.mp hj).1; omega), pow_one],
      one_mul]
    simp only [Q, tailProd, hb_thresh hm'.1 hm'.2]
  have hsum_eval :
      ((n - r : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, f t =
        Q 0 - ∑ i ∈ Finset.range r, (c i - c (i + 1)) * Q (i + 1) := by
    rw [hsum_int, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        ((n - r : ℕ) : ℝ) * ∫ t in b (i + 1)..b i, f t = c i * Q i - c i * Q (i + 1) := by
      intro i hi
      rw [hQ_piece i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      simp only [c]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_range_succ' (fun i ↦ c i * Q i) r,
      Finset.sum_range_succ (fun i ↦ c i * Q (i + 1)) r, hc0, one_mul, hQlast, mul_zero,
      add_zero]
    rw [show (∑ i ∈ Finset.range r, c (i + 1) * Q (i + 1)) + Q 0 -
        ∑ i ∈ Finset.range r, c i * Q (i + 1) =
        Q 0 - ∑ i ∈ Finset.range r, (c i - c (i + 1)) * Q (i + 1) by
      rw [Finset.sum_congr rfl fun i _ ↦ sub_mul (c i) (c (i + 1)) (Q (i + 1)),
        Finset.sum_sub_distrib]
      ring]
  rw [hsum_eval, hQ0, pcFormula_apply hr1 hrn]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      by have := Finset.mem_Icc.mp hm; omega⟩)
    fun i hi ↦ ?_
  have hi_mem : i + 1 ∈ Finset.Icc 1 r :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
  have hc_diff : c i - c (i + 1) = coeffG (i + 1) n r := by
    simp only [c, coeffG_def]
    rw [show n - r + (i + 1) - 1 = n - r + i by omega,
      show n - r + (i + 1) = n - r + i + 1 by omega]
    have h1 : ((n - r + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n - r + i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((n - r + i + 1 : ℕ) : ℝ) = ((n - r + i : ℕ) : ℝ) + 1 by push_cast; ring]
    field_simp
    ring
  rw [hc_diff, hQ_eq (i + 1) hi_mem]

/-- Closed-form continuation probability `PC(n, r)` under `stdUniformPi n` for all `0 ≤ r ≤ n`
(Eq. (7)). -/
theorem measureReal_continueBefore_eq_pcFormula {n r : ℕ} [NeZero n] (hr : r ≤ n)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} =
      pcFormula n r (threshOfVec k) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr1
  · simp [pcFormula_zero]
  · rcases eq_or_lt_of_le hr with hr_eq | hrn
    · have hempty : {x : Fin n → ℝ | continueBefore k r x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨j, hj⟩ := exists_eq_sampleMax x
        exact ((continueBefore_def _ _ _).mp h j (hr_eq ▸ j.isLt)).2 hj
      rw [hempty, measureReal_empty, hr_eq, pcFormula_of_ge (hr_eq ▸ hr1) le_rfl]
    · rw [measureReal_continueBefore_eq_integral hrn k fun i _ ↦ (hk_mem i).1]
      exact integral_mul_prod_min_eq_pcFormula hr1 hrn hk_anti hk_mem

private lemma measureReal_preimage_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {p : (Fin n → ℝ) → Prop} (hp : MeasurableSet {x : Fin n → ℝ | p x}) :
    P.real {ω | p (fun i ↦ a i ω)} = (stdUniformPi n).real {x : Fin n → ℝ | p x} := by
  have hpi := hasLaw_eval_stdUniformPi ha_indep ha_law
  change P.real ((fun ω i ↦ a i ω) ⁻¹' {x | p x}) = _
  rw [← map_measureReal_apply_of_aemeasurable hpi.aemeasurable hp, hpi.map_eq]

/-- Closed-form continuation probability `PC(n, r)` for `n` i.i.d. `Uniform(0, 1)` draws on an
arbitrary probability space `(Ω, P)` (Eq. (7)). -/
theorem measureReal_continueBefore_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} [NeZero n] (hr : r ≤ n) {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | continueBefore k r (fun i ↦ a i ω)} = pcFormula n r (threshOfVec k) := by
  rw [measureReal_preimage_iid ha_indep ha_law (measurableSet_continueBefore k r)]
  exact measureReal_continueBefore_eq_pcFormula hr hk_anti hk_mem

/-! ### Closed-form round probabilities and total win probability -/

/-- Closed-form round-`r` false-negative probability `PFN(n, r)` under `stdUniformPi n`
(Eq. (4)). -/
theorem measureReal_falseNegAt_eq_pfnFormula {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | falseNegAt k r x} =
      pfnFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  rw [measureReal_falseNegAt_eq hk_anti hk_mem r,
    pfnFormula_apply (Nat.succ_pos _) r.isLt, threshOfVec_apply_succ]

/-- Closed-form round-`r` false-negative probability `PFN(n, r)` for `n` i.i.d. `Uniform(0, 1)`
draws (Eq. (4)). -/
theorem measureReal_falseNegAt_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    P.real {ω | falseNegAt k r (fun i ↦ a i ω)} =
      pfnFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  rw [measureReal_preimage_iid ha_indep ha_law (measurableSet_falseNegAt k r)]
  exact measureReal_falseNegAt_eq_pfnFormula hk_anti hk_mem r

/-- Recurrence relating the round-`r` win probability to `PC(n, r - 1)` and `PFN(n, r)`
(Eq. (5)). -/
theorem measureReal_winAt_eq_rec {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    (stdUniformPi n).real {x | winAt k r x} =
      (stdUniformPi n).real {x | continueBefore k r x} / ((n - (r : ℕ) : ℕ) : ℝ) -
        (stdUniformPi n).real {x | falseNegAt k r x} := by
  linarith [measureReal_winAt_add_falseNegAt_eq k r]

/-- Closed-form round-`r` win probability `PW(n, r)` under `stdUniformPi n` (Eq. (9)). -/
theorem measureReal_winAt_eq_pwFormula {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | winAt k r x} = pwFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  rw [measureReal_winAt_eq_rec, measureReal_continueBefore_eq_pcFormula r.isLt.le hk_anti hk_mem,
    measureReal_falseNegAt_eq_pfnFormula hk_anti hk_mem r,
    pwFormula_eq_rec (by omega : 1 ≤ (r : ℕ) + 1) r.isLt (threshOfVec k)]
  have hden : ((n - (r : ℕ) : ℕ) : ℝ) = (n : ℝ) - (((r : ℕ) + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub r.isLt.le, Nat.cast_add, Nat.cast_one]
    ring
  rw [Nat.add_sub_cancel, hden]

/-- Closed-form round-`r` win probability `PW(n, r)` for `n` i.i.d. `Uniform(0, 1)` draws
(Eq. (9)). -/
theorem measureReal_winAt_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    P.real {ω | winAt k r (fun i ↦ a i ω)} = pwFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  rw [measureReal_preimage_iid ha_indep ha_law (measurableSet_winAt k r)]
  exact measureReal_winAt_eq_pwFormula hk_anti hk_mem r

/-- Recurrence relating the round-`r` false-positive probability to `continueBefore`, `winAt`,
`falseNegAt`, and `continueAfter` (Eq. (6)). -/
theorem measureReal_falsePosAt_eq_rec {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    (stdUniformPi n).real {x | falsePosAt k r x} =
      ((stdUniformPi n).real {x | continueBefore k r x} -
        ((stdUniformPi n).real {x | winAt k r x} +
          (stdUniformPi n).real {x | falseNegAt k r x})) -
        (stdUniformPi n).real {x | continueBefore k ((r : ℕ) + 1) x} := by
  have hunion :
      (stdUniformPi n).real {x | winAt k r x} +
          (stdUniformPi n).real {x | falsePosAt k r x} +
          (stdUniformPi n).real {x | falseNegAt k r x} +
          (stdUniformPi n).real {x | continueAfter k r x} =
        (stdUniformPi n).real {x | continueBefore k r x} := by
    rw [← measureReal_union (disjoint_winAt_falsePosAt k r) (measurableSet_falsePosAt k r),
      ← measureReal_union
        (Disjoint.union_left (disjoint_winAt_falseNegAt k r) (disjoint_falsePosAt_falseNegAt k r))
        (measurableSet_falseNegAt k r),
      ← measureReal_union
        (Disjoint.union_left
          (Disjoint.union_left (disjoint_winAt_continueAfter k r)
            (disjoint_falsePosAt_continueAfter k r))
          (disjoint_falseNegAt_continueAfter k r))
        (measurableSet_continueAfter k r),
      winAt_union_falsePosAt_union_falseNegAt_union_continueAfter]
  have hca : {x : Fin n → ℝ | continueAfter k r x} =
      {x : Fin n → ℝ | continueBefore k ((r : ℕ) + 1) x} := by
    ext x
    simp [continueAfter_def]
  rw [hca] at hunion
  linarith

/-- Closed-form round-`r` false-positive probability `PFP(n, r)` under `stdUniformPi n`
(Eq. (6)). -/
theorem measureReal_falsePosAt_eq_pfpFormula {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | falsePosAt k r x} =
      pfpFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  have hcond : 1 ≤ (r : ℕ) + 1 ∧ (r : ℕ) + 1 ≤ n := ⟨Nat.succ_pos _, r.isLt⟩
  rw [measureReal_falsePosAt_eq_rec,
    measureReal_continueBefore_eq_pcFormula r.isLt.le hk_anti hk_mem,
    measureReal_winAt_eq_pwFormula hk_anti hk_mem r,
    measureReal_falseNegAt_eq_pfnFormula hk_anti hk_mem r,
    measureReal_continueBefore_eq_pcFormula r.isLt hk_anti hk_mem,
    pfpFormula_def]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]

/-- Closed-form round-`r` false-positive probability `PFP(n, r)` for `n` i.i.d. `Uniform(0, 1)`
draws (Eq. (6)). -/
theorem measureReal_falsePosAt_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    P.real {ω | falsePosAt k r (fun i ↦ a i ω)} =
      pfpFormula n ((r : ℕ) + 1) (threshOfVec k) := by
  rw [measureReal_preimage_iid ha_indep ha_law (measurableSet_falsePosAt k r)]
  exact measureReal_falsePosAt_eq_pfpFormula hk_anti hk_mem r

/-- Measurability of the winning event `{x | x (precommitStopIdx k x) = sampleMax x}`. -/
theorem measurableSet_precommitStopIdx_win {n : ℕ} [NeZero n] (k : Fin n → ℝ) :
    MeasurableSet {x : Fin n → ℝ | x (precommitStopIdx k x) = sampleMax x} := by
  have hstop_meas : Measurable (fun x : Fin n → ℝ ↦ x (precommitStopIdx k x)) := by
    have hfun : (fun x : Fin n → ℝ ↦ x (precommitStopIdx k x)) =
        fun x ↦ ∑ r : Fin n, (precommitStopIdx k ⁻¹' {r}).indicator (fun y ↦ y r) x := by
      funext x
      rw [Finset.sum_eq_single (precommitStopIdx k x)]
      · simp
      · intro r _ hr
        simp [Set.indicator_of_notMem (show x ∉ precommitStopIdx k ⁻¹' {r} from Ne.symm hr)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (measurable_pi_apply r).indicator
        ((measurable_precommitStopIdx k) (MeasurableSet.singleton r))
  exact measurableSet_eq_fun hstop_meas measurable_sampleMax

/-- Total closed-form win probability `PW(n)` for the operational stopping rule
`precommitStopIdx k` under `stdUniformPi n` (Eq. (10)), assuming `k_n = 0`. -/
theorem measureReal_precommitStopIdx_win_eq_pwTotalFormula {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (hk_last : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0) :
    (stdUniformPi n).real {x | x (precommitStopIdx k x) = sampleMax x} =
      pwTotalFormula n (threshOfVec k) := by
  have hae :
      ({x : Fin n → ℝ | x (precommitStopIdx k x) = sampleMax x} : Set (Fin n → ℝ)) =ᵐ[
        stdUniformPi n] ⋃ r : Fin n, {x : Fin n → ℝ | winAt k r x} := by
    filter_upwards [ae_injective_stdUniformPi n, ae_mem_Ioc_stdUniformPi n] with x hinj hx
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact apply_precommitStopIdx_eq_sampleMax_iff hinj hk_last
      (hx ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩).1.le
  rw [measureReal_congr hae,
    measureReal_iUnion_fintype (fun _ _ hne ↦ disjoint_winAt_of_ne k hne)
      (measurableSet_winAt k),
    pwTotalFormula_def]
  simp_rw [measureReal_winAt_eq_pwFormula hk_anti hk_mem]
  refine Finset.sum_bij (fun r _ ↦ (r : ℕ) + 1)
    (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by have hm' := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
      by have hm' := Finset.mem_Icc.mp hm; dsimp; omega⟩)
    fun _ _ ↦ rfl

/-- Total closed-form win probability `PW(n)` for `n` i.i.d. `Uniform(0, 1)` draws under the
operational stopping rule `precommitStopIdx k` (Eq. (10)). -/
theorem measureReal_precommitStopIdx_win_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : Fin n → ℝ} (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (hk_last : k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0) :
    P.real {ω | a (precommitStopIdx k (fun i ↦ a i ω)) ω = sampleMax (fun i ↦ a i ω)} =
      pwTotalFormula n (threshOfVec k) := by
  rw [measureReal_preimage_iid ha_indep ha_law (measurableSet_precommitStopIdx_win k)]
  exact measureReal_precommitStopIdx_win_eq_pwTotalFormula hk_anti hk_mem hk_last

/-- Equal first-round error property: when `k 0 = 1 - 1 / (m + 1)`, the round-1 false-positive
and false-negative probabilities are equal (Section 6, lines 290–292). -/
theorem measureReal_falsePosAt_zero_eq_falseNegAt_zero {m : ℕ} {k : Fin (m + 1) → ℝ}
    (hk0 : k 0 = 1 - 1 / ((m + 1 : ℕ) : ℝ)) :
    (stdUniformPi (m + 1)).real {x | falsePosAt k 0 x} =
      (stdUniformPi (m + 1)).real {x | falseNegAt k 0 x} := by
  let k' : Fin (m + 1) → ℝ := fun _ ↦ k 0
  have hk'_anti : Antitone k' := fun _ _ _ ↦ le_rfl
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hk0_mem : k 0 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hk0]
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos m) hm_pos.le),
      sub_le_self _ (one_div_nonneg.mpr hm_pos.le)⟩
  have hk'_mem : ∀ i, k' i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ hk0_mem
  have hfp_eq : {x : Fin (m + 1) → ℝ | falsePosAt k 0 x} = {x | falsePosAt k' 0 x} := by
    ext x
    simp [falsePosAt_def, k']
  have hfn_eq : {x : Fin (m + 1) → ℝ | falseNegAt k 0 x} = {x | falseNegAt k' 0 x} := by
    ext x
    simp [falseNegAt_def, k']
  rw [hfp_eq, hfn_eq, measureReal_falsePosAt_eq_pfpFormula hk'_anti hk'_mem 0,
    measureReal_falseNegAt_eq_pfnFormula hk'_anti hk'_mem 0]
  have h1 : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ m + 1 := ⟨le_rfl, Nat.succ_pos _⟩
  simp only [pfpFormula_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, h1, and_self,
    ↓reduceIte, Nat.sub_self, pcFormula_zero]
  rw [pwFormula_eq_rec le_rfl (by omega : 1 ≤ m + 1) (threshOfVec k'),
    pfnFormula_apply le_rfl (by omega : 1 ≤ m + 1), Nat.sub_self, pcFormula_zero]
  rcases eq_or_ne m 0 with rfl | hm_ne
  · simp [pcFormula_of_ge le_rfl le_rfl, threshOfVec_apply_of_mem _ le_rfl le_rfl, hk0, k']
  · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hlt : 1 < m + 1 := by omega
    rw [pcFormula_apply le_rfl hlt]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.prod_singleton, Finset.sum_singleton, Finset.prod_singleton, expF_self,
      coeffG_def, threshOfVec_apply_of_mem _ le_rfl hm1]
    simp only [k', show m + 1 - 1 + 1 = m + 1 by omega]
    rw [show m + 1 - 1 = m by omega, hk0]
    have hm_ne_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hm1_ne_r : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
    push_cast
    field_simp
    ring

/-! ### Identical decision numbers -/

/-- Constant threshold vector `{k, ..., k, 0}` of length `n` (`0` in the final round). -/
def constThreshVec (n : ℕ) (k : ℝ) : Fin n → ℝ :=
  fun i : Fin n ↦ if (i : ℕ) + 1 = n then 0 else k

theorem constThreshVec_def (n : ℕ) (k : ℝ) :
    constThreshVec n k = fun i : Fin n ↦ if (i : ℕ) + 1 = n then 0 else k := by rfl

@[simp]
theorem constThreshVec_apply (n : ℕ) (k : ℝ) (i : Fin n) :
    constThreshVec n k i = if (i : ℕ) + 1 = n then 0 else k := by rfl

/-- In a nonempty sample of length `n`, `constThreshVec n k` vanishes at the last round. -/
theorem constThreshVec_last {n : ℕ} [NeZero n] (k : ℝ) :
    constThreshVec n k ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ = 0 := by
  simp [constThreshVec_apply, Nat.sub_add_cancel (NeZero.one_le)]

/-- For `0 ≤ k`, `constThreshVec n k` is antitone. -/
theorem constThreshVec_antitone (n : ℕ) {k : ℝ} (hk : 0 ≤ k) : Antitone (constThreshVec n k) := by
  intro i j hij
  simp only [constThreshVec_apply]
  split_ifs with hj hi hi
  · exact le_rfl
  · exact hk
  · have : (j : ℕ) < n := j.isLt
    have : (i : ℕ) ≤ (j : ℕ) := hij
    omega
  · exact le_rfl

/-- For `k ∈ [0, 1]`, every entry of `constThreshVec n k` lies in `[0, 1]`. -/
theorem constThreshVec_mem_Icc (n : ℕ) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, constThreshVec n k i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  simp only [constThreshVec_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hk

private theorem threshOfVec_constThreshVec {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (k : ℝ) :
    threshOfVec (constThreshVec n k) j = if j = n then 0 else k := by
  rw [threshOfVec_apply_of_mem _ hj1 hjn, constThreshVec_apply]
  simp [show j - 1 + 1 = j by omega]

private lemma pwFormula_constThreshVec_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (k : ℝ) :
    pwFormula n r (threshOfVec (constThreshVec n k)) = pwIdentical n r k := by
  have hcond : 1 ≤ r ∧ r ≤ n := ⟨hr1, hrn⟩
  have hcong : pwFormula n r (threshOfVec (constThreshVec n k)) =
      pwFormula n r (fun j ↦ if j = n then 0 else k) := by
    simp only [pwFormula_def, hcond, and_self, ↓reduceIte]
    rw [Finset.prod_congr rfl fun j hj ↦ threshOfVec_constThreshVec
        (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans (by omega)) k,
      threshOfVec_constThreshVec hr1 hrn k]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [threshOfVec_constThreshVec (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans (by omega)) k]
  rw [hcong, pwFormula_const_eq_pwIdentical hr1 hrn k]

/-- Round-`r` win probability for identical thresholds `{k, ..., k, 0}` equals `pwIdentical`
(Eq. (11)). -/
theorem measureReal_winAt_const_eq_pwIdentical {n : ℕ} [NeZero n] {k : ℝ}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | winAt (constThreshVec n k) r x} =
      pwIdentical n ((r : ℕ) + 1) k := by
  rw [measureReal_winAt_eq_pwFormula (constThreshVec_antitone n hk.1)
    (constThreshVec_mem_Icc n hk) r, pwFormula_constThreshVec_eq (Nat.succ_pos _) r.isLt k]

/-- Factored round-`r` win probability `pwIdenticalFactor` for identical thresholds `{k, ..., k, 0}`
with `k ≠ 0` (Eq. (12)). -/
theorem measureReal_winAt_const_eq_pwIdenticalFactor {n : ℕ} [NeZero n] {k : ℝ}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (hk_ne : k ≠ 0) (r : Fin n) :
    (stdUniformPi n).real {x | winAt (constThreshVec n k) r x} =
      pwIdenticalFactor n ((r : ℕ) + 1) k := by
  rw [measureReal_winAt_const_eq_pwIdentical hk r,
    pwIdentical_eq_factor (Nat.succ_pos _) r.isLt hk_ne]

/-- Total win probability for identical thresholds `{k, ..., k, 0}` equals `pwIdenticalTotal`. -/
theorem measureReal_precommitWin_const_eq_pwIdenticalTotal {n : ℕ} [NeZero n] {k : ℝ}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (stdUniformPi n).real
        {x | x (precommitStopIdx (constThreshVec n k) x) = sampleMax x} =
      pwIdenticalTotal n k := by
  rw [measureReal_precommitStopIdx_win_eq_pwTotalFormula (constThreshVec_antitone n hk.1)
    (constThreshVec_mem_Icc n hk) (constThreshVec_last k), pwTotalFormula_def,
    pwIdenticalTotal_def]
  exact Finset.sum_congr rfl fun r hr ↦
    pwFormula_constThreshVec_eq (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 k

/-- Closed-form total win probability for identical thresholds `{k, ..., k, 0}` with `k ≠ 0`
in terms of the digamma function and Euler–Mascheroni constant (Eq. (13)). -/
theorem measureReal_precommitWin_const_eq_digamma {n : ℕ} [NeZero n] {k : ℝ}
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (hk_ne : k ≠ 0) :
    (stdUniformPi n).real
        {x | x (precommitStopIdx (constThreshVec n k) x) = sampleMax x} =
      k ^ n * (∑ r ∈ Finset.Icc 1 n, 1 / ((n - r + 1 : ℝ) * k ^ (n - r + 1)) -
        (Real.digamma n + Real.eulerMascheroniConstant)) := by
  rw [measureReal_precommitWin_const_eq_pwIdenticalTotal hk,
    pwIdenticalTotal_eq_digamma (NeZero.one_le) hk_ne]

/-! ### Explicit table checks and optimal n = 2 sanity check -/

private lemma pcFormula_r1 {n : ℕ} (hn : 2 ≤ n) (k : ℕ → ℝ) :
    pcFormula n 1 k = k 1 - k 1 ^ n / n := by
  rw [pcFormula_apply le_rfl hn]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.prod_singleton, Finset.sum_singleton, Finset.prod_singleton, expF_self,
    coeffG_def, show n - 1 + 1 = n by omega]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma pcFormula_r2 {n : ℕ} (hn : 3 ≤ n) (k : ℕ → ℝ) :
    pcFormula n 2 k =
      k 1 * k 2 - ((n - 2 : ℝ) / ((n - 2) * (n - 1))) * (k 1 ^ (n - 1) * k 2) -
        ((n - 2 : ℝ) / ((n - 1) * n)) * k 2 ^ n := by
  rw [pcFormula_apply (by decide) hn]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide), Finset.sum_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [expF_self, expF_of_lt _ _ (by decide : 1 < 2),
    expF_of_gt _ _ (by decide : 1 < 2), pow_one, pow_zero, one_mul, coeffG_def]
  rw [show n - 2 + 1 - 1 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega,
    show n - 2 + 2 - 1 = n - 1 by omega, show n - 2 + 2 = n by omega,
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

private lemma pcFormula_r3 {n : ℕ} (hn : 4 ≤ n) (k : ℕ → ℝ) :
    pcFormula n 3 k =
      k 1 * k 2 * k 3 -
        ((n - 3 : ℝ) / ((n - 3) * (n - 2))) * (k 1 ^ (n - 2) * k 2 * k 3) -
        ((n - 3 : ℝ) / ((n - 2) * (n - 1))) * (k 2 ^ (n - 1) * k 3) -
        ((n - 3 : ℝ) / ((n - 1) * n)) * k 3 ^ n := by
  rw [pcFormula_apply (by decide) hn]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), expF_self,
    expF_of_lt _ _ (by decide : 1 < 2), expF_of_lt _ _ (by decide : 1 < 3),
    expF_of_lt _ _ (by decide : 2 < 3), expF_of_gt _ _ (by decide : 1 < 2),
    expF_of_gt _ _ (by decide : 1 < 3), expF_of_gt _ _ (by decide : 2 < 3),
    pow_one, pow_zero, one_mul, coeffG_def]
  rw [show n - 3 + 1 - 1 = n - 3 by omega, show n - 3 + 1 = n - 2 by omega,
    show n - 3 + 2 - 1 = n - 2 by omega, show n - 3 + 2 = n - 1 by omega,
    show n - 3 + 3 - 1 = n - 2 + 1 by omega, show n - 3 + 3 = n by omega,
    show n - 2 + 1 = n - 1 by omega,
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

private lemma pcFormula_r4 {n : ℕ} (hn : 5 ≤ n) (k : ℕ → ℝ) :
    pcFormula n 4 k =
      k 1 * k 2 * k 3 * k 4 -
        ((n - 4 : ℝ) / ((n - 4) * (n - 3))) * (k 1 ^ (n - 3) * k 2 * k 3 * k 4) -
        ((n - 4 : ℝ) / ((n - 3) * (n - 2))) * (k 2 ^ (n - 2) * k 3 * k 4) -
        ((n - 4 : ℝ) / ((n - 2) * (n - 1))) * (k 3 ^ (n - 1) * k 4) -
        ((n - 4 : ℝ) / ((n - 1) * n)) * k 4 ^ n := by
  rw [pcFormula_apply (by decide) hn]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 4),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
    expF_def, coeffG_def]
  norm_num
  rw [show n - 4 + 1 = n - 3 by omega, show n - 4 + 2 = n - 2 by omega,
    show n - 4 + 3 = n - 1 by omega, show n - 4 + 4 = n by omega,
    Nat.cast_sub (by omega : 4 ≤ n)]
  push_cast
  ring

/-- Explicit closed-form probabilities for `n = 2` with `k 2 = 0` (Eqs. (4)–(9)). -/
theorem probabilities_n2 (k : ℕ → ℝ) (hk2 : k 2 = 0) :
    pwFormula 2 1 k = 1 / 2 - k 1 ^ 2 / 2 ∧
    pfpFormula 2 1 k = 1 / 2 - k 1 + k 1 ^ 2 / 2 ∧
    pfnFormula 2 1 k = k 1 ^ 2 / 2 ∧
    pcFormula 2 1 k = k 1 - k 1 ^ 2 / 2 ∧
    pwFormula 2 2 k = k 1 - k 1 ^ 2 / 2 ∧
    pfpFormula 2 2 k = 0 ∧
    pfnFormula 2 2 k = 0 ∧
    pcFormula 2 2 k = 0 := by
  have hc1 : pcFormula 2 1 k = k 1 - k 1 ^ 2 / 2 := by
    simpa using pcFormula_r1 (n := 2) le_rfl k
  have hc2 : pcFormula 2 2 k = 0 := pcFormula_of_ge (by decide) le_rfl k
  have hfn1 : pfnFormula 2 1 k = k 1 ^ 2 / 2 := by simp [pfnFormula_apply]
  have hfn2 : pfnFormula 2 2 k = 0 := by simp [pfnFormula_apply, hk2]
  have hw1 : pwFormula 2 1 k = 1 / 2 - k 1 ^ 2 / 2 := by
    rw [pwFormula_eq_rec (by decide) (by decide), pcFormula_zero, hfn1]; norm_num
  have hw2 : pwFormula 2 2 k = k 1 - k 1 ^ 2 / 2 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc1, hfn2]; norm_num
  have hfp1 : pfpFormula 2 1 k = 1 / 2 - k 1 + k 1 ^ 2 / 2 := by
    rw [pfpFormula_def]; simp [pcFormula_zero, hw1, hfn1, hc1]; ring
  have hfp2 : pfpFormula 2 2 k = 0 := by
    rw [pfpFormula_def]; simp [hc1, hw2, hfn2, hc2]
  exact ⟨hw1, hfp1, hfn1, hc1, hw2, hfp2, hfn2, hc2⟩

/-- Explicit closed-form probabilities for `n = 3` with `k 3 = 0` (Eqs. (4)–(9)). -/
theorem probabilities_n3 (k : ℕ → ℝ) (hk3 : k 3 = 0) :
    pwFormula 3 1 k = 1 / 3 - k 1 ^ 3 / 3 ∧
    pfpFormula 3 1 k = 2 / 3 - k 1 + k 1 ^ 3 / 3 ∧
    pfnFormula 3 1 k = k 1 ^ 3 / 3 ∧
    pcFormula 3 1 k = k 1 - k 1 ^ 3 / 3 ∧
    pwFormula 3 2 k = k 1 / 2 - k 1 ^ 3 / 6 - k 2 ^ 3 / 3 ∧
    pfpFormula 3 2 k = k 1 / 2 - k 1 ^ 3 / 6 - k 1 * k 2 + k 1 ^ 2 * k 2 / 2 + k 2 ^ 3 / 6 ∧
    pfnFormula 3 2 k = k 2 ^ 3 / 3 ∧
    pcFormula 3 2 k = k 1 * k 2 - k 1 ^ 2 * k 2 / 2 - k 2 ^ 3 / 6 ∧
    pwFormula 3 3 k = k 1 * k 2 - k 1 ^ 2 * k 2 / 2 - k 2 ^ 3 / 6 ∧
    pfpFormula 3 3 k = 0 ∧
    pfnFormula 3 3 k = 0 ∧
    pcFormula 3 3 k = 0 := by
  have hc1 : pcFormula 3 1 k = k 1 - k 1 ^ 3 / 3 := by
    simpa using pcFormula_r1 (n := 3) (by decide) k
  have hc2 : pcFormula 3 2 k = k 1 * k 2 - k 1 ^ 2 * k 2 / 2 - k 2 ^ 3 / 6 := by
    have h := pcFormula_r2 (n := 3) le_rfl k; norm_num at h; rw [h]; ring
  have hc3 : pcFormula 3 3 k = 0 := pcFormula_of_ge (by decide) le_rfl k
  have hfn1 : pfnFormula 3 1 k = k 1 ^ 3 / 3 := by simp [pfnFormula_apply]
  have hfn2 : pfnFormula 3 2 k = k 2 ^ 3 / 3 := by simp [pfnFormula_apply]
  have hfn3 : pfnFormula 3 3 k = 0 := by simp [pfnFormula_apply, hk3]
  have hw1 : pwFormula 3 1 k = 1 / 3 - k 1 ^ 3 / 3 := by
    rw [pwFormula_eq_rec (by decide) (by decide), pcFormula_zero, hfn1]; norm_num
  have hw2 : pwFormula 3 2 k = k 1 / 2 - k 1 ^ 3 / 6 - k 2 ^ 3 / 3 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc1, hfn2]; norm_num; ring
  have hw3 : pwFormula 3 3 k = k 1 * k 2 - k 1 ^ 2 * k 2 / 2 - k 2 ^ 3 / 6 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc2, hfn3]; norm_num
  have hfp1 : pfpFormula 3 1 k = 2 / 3 - k 1 + k 1 ^ 3 / 3 := by
    rw [pfpFormula_def]; simp [pcFormula_zero, hw1, hfn1, hc1]; ring
  have hfp2 : pfpFormula 3 2 k =
      k 1 / 2 - k 1 ^ 3 / 6 - k 1 * k 2 + k 1 ^ 2 * k 2 / 2 + k 2 ^ 3 / 6 := by
    rw [pfpFormula_def]; simp [hc1, hw2, hfn2, hc2]; ring
  have hfp3 : pfpFormula 3 3 k = 0 := by
    rw [pfpFormula_def]; simp [hc2, hw3, hfn3, hc3]
  exact ⟨hw1, hfp1, hfn1, hc1, hw2, hfp2, hfn2, hc2, hw3, hfp3, hfn3, hc3⟩

/-- Total win probability polynomial for `n = 3` with `k 3 = 0` (Eq. (10)). -/
theorem pwTotalFormula_three (k : ℕ → ℝ) (hk3 : k 3 = 0) :
    pwTotalFormula 3 k =
      1 / 3 + k 1 / 2 - k 1 ^ 3 / 2 + k 1 * k 2 - k 1 ^ 2 * k 2 / 2 - k 2 ^ 3 / 2 := by
  have ht := probabilities_n3 k hk3
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [pwTotalFormula_def, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), ht.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1]
  ring

/-- Explicit closed-form probabilities for `n = 4` with `k 4 = 0` (Eqs. (4)–(9)). -/
theorem probabilities_n4 (k : ℕ → ℝ) (hk4 : k 4 = 0) :
    pwFormula 4 1 k = 1 / 4 - k 1 ^ 4 / 4 ∧
    pfpFormula 4 1 k = 3 / 4 - k 1 + k 1 ^ 4 / 4 ∧
    pfnFormula 4 1 k = k 1 ^ 4 / 4 ∧
    pcFormula 4 1 k = k 1 - k 1 ^ 4 / 4 ∧
    pwFormula 4 2 k = k 1 / 3 - k 1 ^ 4 / 12 - k 2 ^ 4 / 4 ∧
    pfpFormula 4 2 k = 2 * k 1 / 3 - k 1 ^ 4 / 6 - k 1 * k 2 + k 1 ^ 3 * k 2 / 3 + k 2 ^ 4 / 6 ∧
    pfnFormula 4 2 k = k 2 ^ 4 / 4 ∧
    pcFormula 4 2 k = k 1 * k 2 - k 1 ^ 3 * k 2 / 3 - k 2 ^ 4 / 6 ∧
    pwFormula 4 3 k = k 1 * k 2 / 2 - k 1 ^ 3 * k 2 / 6 - k 2 ^ 4 / 12 - k 3 ^ 4 / 4 ∧
    pfpFormula 4 3 k = k 1 * k 2 / 2 - k 1 ^ 3 * k 2 / 6 - k 2 ^ 4 / 12 - k 1 * k 2 * k 3 +
      k 1 ^ 2 * k 2 * k 3 / 2 + k 2 ^ 3 * k 3 / 6 + k 3 ^ 4 / 12 ∧
    pfnFormula 4 3 k = k 3 ^ 4 / 4 ∧
    pcFormula 4 3 k = k 1 * k 2 * k 3 - k 1 ^ 2 * k 2 * k 3 / 2 - k 2 ^ 3 * k 3 / 6 - k 3 ^ 4 / 12 ∧
    pwFormula 4 4 k = k 1 * k 2 * k 3 - k 1 ^ 2 * k 2 * k 3 / 2 - k 2 ^ 3 * k 3 / 6 - k 3 ^ 4 / 12 ∧
    pfpFormula 4 4 k = 0 ∧
    pfnFormula 4 4 k = 0 ∧
    pcFormula 4 4 k = 0 := by
  have hc1 : pcFormula 4 1 k = k 1 - k 1 ^ 4 / 4 := by
    simpa using pcFormula_r1 (n := 4) (by decide) k
  have hc2 : pcFormula 4 2 k = k 1 * k 2 - k 1 ^ 3 * k 2 / 3 - k 2 ^ 4 / 6 := by
    have h := pcFormula_r2 (n := 4) (by decide) k; norm_num at h; rw [h]; ring
  have hc3 : pcFormula 4 3 k =
      k 1 * k 2 * k 3 - k 1 ^ 2 * k 2 * k 3 / 2 - k 2 ^ 3 * k 3 / 6 - k 3 ^ 4 / 12 := by
    have h := pcFormula_r3 (n := 4) le_rfl k; norm_num at h; rw [h]; ring
  have hc4 : pcFormula 4 4 k = 0 := pcFormula_of_ge (by decide) le_rfl k
  have hfn1 : pfnFormula 4 1 k = k 1 ^ 4 / 4 := by simp [pfnFormula_apply]
  have hfn2 : pfnFormula 4 2 k = k 2 ^ 4 / 4 := by simp [pfnFormula_apply]
  have hfn3 : pfnFormula 4 3 k = k 3 ^ 4 / 4 := by simp [pfnFormula_apply]
  have hfn4 : pfnFormula 4 4 k = 0 := by simp [pfnFormula_apply, hk4]
  have hw1 : pwFormula 4 1 k = 1 / 4 - k 1 ^ 4 / 4 := by
    rw [pwFormula_eq_rec (by decide) (by decide), pcFormula_zero, hfn1]; norm_num
  have hw2 : pwFormula 4 2 k = k 1 / 3 - k 1 ^ 4 / 12 - k 2 ^ 4 / 4 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc1, hfn2]; norm_num; ring
  have hw3 : pwFormula 4 3 k = k 1 * k 2 / 2 - k 1 ^ 3 * k 2 / 6 - k 2 ^ 4 / 12 - k 3 ^ 4 / 4 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc2, hfn3]; norm_num; ring
  have hw4 : pwFormula 4 4 k =
      k 1 * k 2 * k 3 - k 1 ^ 2 * k 2 * k 3 / 2 - k 2 ^ 3 * k 3 / 6 - k 3 ^ 4 / 12 := by
    rw [pwFormula_eq_rec (by decide) (by decide), hc3, hfn4]; norm_num
  have hfp1 : pfpFormula 4 1 k = 3 / 4 - k 1 + k 1 ^ 4 / 4 := by
    rw [pfpFormula_def]; simp [pcFormula_zero, hw1, hfn1, hc1]; ring
  have hfp2 : pfpFormula 4 2 k =
      2 * k 1 / 3 - k 1 ^ 4 / 6 - k 1 * k 2 + k 1 ^ 3 * k 2 / 3 + k 2 ^ 4 / 6 := by
    rw [pfpFormula_def]; simp [hc1, hw2, hfn2, hc2]; ring
  have hfp3 : pfpFormula 4 3 k = k 1 * k 2 / 2 - k 1 ^ 3 * k 2 / 6 - k 2 ^ 4 / 12 -
      k 1 * k 2 * k 3 + k 1 ^ 2 * k 2 * k 3 / 2 + k 2 ^ 3 * k 3 / 6 + k 3 ^ 4 / 12 := by
    rw [pfpFormula_def]; simp [hc2, hw3, hfn3, hc3]; ring
  have hfp4 : pfpFormula 4 4 k = 0 := by
    rw [pfpFormula_def]; simp [hc3, hw4, hfn4, hc4]
  exact ⟨hw1, hfp1, hfn1, hc1, hw2, hfp2, hfn2, hc2, hw3, hfp3, hfn3, hc3, hw4, hfp4, hfn4, hc4⟩

/-- Explicit continuation probability specializations for `n = 5` (`r = 0..5`, Eq. (7)). -/
theorem pcFormula_n5 (k : ℕ → ℝ) :
    pcFormula 5 0 k = 1 ∧
    pcFormula 5 1 k = k 1 - k 1 ^ 5 / 5 ∧
    pcFormula 5 2 k = k 1 * k 2 - k 1 ^ 4 * k 2 / 4 - 3 * k 2 ^ 5 / 20 ∧
    pcFormula 5 3 k =
      k 1 * k 2 * k 3 - k 1 ^ 3 * k 2 * k 3 / 3 - k 2 ^ 4 * k 3 / 6 - k 3 ^ 5 / 10 ∧
    pcFormula 5 4 k =
      k 1 * k 2 * k 3 * k 4 - k 1 ^ 2 * k 2 * k 3 * k 4 / 2 -
        k 2 ^ 3 * k 3 * k 4 / 6 - k 3 ^ 4 * k 4 / 12 - k 4 ^ 5 / 20 ∧
    pcFormula 5 5 k = 0 := by
  refine ⟨pcFormula_zero 5 k, ?_, ?_, ?_, ?_, pcFormula_of_ge (by decide) le_rfl k⟩
  · simpa using pcFormula_r1 (n := 5) (by decide) k
  · have h := pcFormula_r2 (n := 5) (by decide) k; norm_num at h; rw [h]; ring
  · have h := pcFormula_r3 (n := 5) (by decide) k; norm_num at h; rw [h]; ring
  · have h := pcFormula_r4 (n := 5) le_rfl k; norm_num at h; rw [h]; ring

/-- Explicit continuation probability specializations for `n = 6` (`r = 0..6`, Eq. (7)). -/
theorem pcFormula_n6 (k : ℕ → ℝ) :
    pcFormula 6 0 k = 1 ∧
    pcFormula 6 1 k = k 1 - k 1 ^ 6 / 6 ∧
    pcFormula 6 2 k = k 1 * k 2 - k 1 ^ 5 * k 2 / 5 - 2 * k 2 ^ 6 / 15 ∧
    pcFormula 6 3 k =
      k 1 * k 2 * k 3 - k 1 ^ 4 * k 2 * k 3 / 4 - 3 * k 2 ^ 5 * k 3 / 20 - k 3 ^ 6 / 10 ∧
    pcFormula 6 4 k =
      k 1 * k 2 * k 3 * k 4 - k 1 ^ 3 * k 2 * k 3 * k 4 / 3 -
        k 2 ^ 4 * k 3 * k 4 / 6 - k 3 ^ 5 * k 4 / 10 - k 4 ^ 6 / 15 ∧
    pcFormula 6 5 k =
      k 1 * k 2 * k 3 * k 4 * k 5 - k 1 ^ 2 * k 2 * k 3 * k 4 * k 5 / 2 -
        k 2 ^ 3 * k 3 * k 4 * k 5 / 6 - k 3 ^ 4 * k 4 * k 5 / 12 -
        k 4 ^ 5 * k 5 / 20 - k 5 ^ 6 / 30 ∧
    pcFormula 6 6 k = 0 := by
  refine ⟨pcFormula_zero 6 k, ?_, ?_, ?_, ?_, ?_, pcFormula_of_ge (by decide) le_rfl k⟩
  · simpa using pcFormula_r1 (n := 6) (by decide) k
  · have h := pcFormula_r2 (n := 6) (by decide) k; norm_num at h; rw [h]; ring
  · have h := pcFormula_r3 (n := 6) (by decide) k; norm_num at h; rw [h]; ring
  · have h := pcFormula_r4 (n := 6) (by decide) k; norm_num at h; rw [h]; ring
  · rw [pcFormula_apply (by decide) (by decide)]
    have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc]
    simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.prod_pair (by decide : (4 : ℕ) ≠ 5),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5),
      expF_def, coeffG_def]
    norm_num
    ring

/-- Explicit checks for identical-threshold win probabilities `pwIdentical n r k` for `n = 2..6`
(Eq. (11)). -/
theorem pwIdentical_n2_to_n6 (k : ℝ) :
    (pwIdentical 2 1 k = 1 / 2 - k ^ 2 / 2 ∧
     pwIdentical 2 2 k = k - k ^ 2 / 2) ∧
    (pwIdentical 3 1 k = 1 / 3 - k ^ 3 / 3 ∧
     pwIdentical 3 2 k = k / 2 - k ^ 3 / 2 ∧
     pwIdentical 3 3 k = k ^ 2 - 2 * k ^ 3 / 3) ∧
    (pwIdentical 4 1 k = 1 / 4 - k ^ 4 / 4 ∧
     pwIdentical 4 2 k = k / 3 - k ^ 4 / 3 ∧
     pwIdentical 4 3 k = k ^ 2 / 2 - k ^ 4 / 2 ∧
     pwIdentical 4 4 k = k ^ 3 - 3 * k ^ 4 / 4) ∧
    (pwIdentical 5 1 k = 1 / 5 - k ^ 5 / 5 ∧
     pwIdentical 5 2 k = k / 4 - k ^ 5 / 4 ∧
     pwIdentical 5 3 k = k ^ 2 / 3 - k ^ 5 / 3 ∧
     pwIdentical 5 4 k = k ^ 3 / 2 - k ^ 5 / 2 ∧
     pwIdentical 5 5 k = k ^ 4 - 4 * k ^ 5 / 5) ∧
    (pwIdentical 6 1 k = 1 / 6 - k ^ 6 / 6 ∧
     pwIdentical 6 2 k = k / 5 - k ^ 6 / 5 ∧
     pwIdentical 6 3 k = k ^ 2 / 4 - k ^ 6 / 4 ∧
     pwIdentical 6 4 k = k ^ 3 / 3 - k ^ 6 / 3 ∧
     pwIdentical 6 5 k = k ^ 4 / 2 - k ^ 6 / 2 ∧
     pwIdentical 6 6 k = k ^ 5 - 5 * k ^ 6 / 6) := by
  simp only [pwIdentical_def]
  norm_num
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact check for `n = 2` at optimal threshold `k_1 = 1 / 2`: the operational win probability
under `stdUniformPi 2` is `3 / 4` (Sections 3–4). -/
theorem measureReal_precommitWin_two_half :
    (stdUniformPi 2).real
        {x | x (precommitStopIdx (constThreshVec 2 (1 / 2)) x) = sampleMax x} = 3 / 4 := by
  rw [measureReal_precommitWin_const_eq_pwIdenticalTotal (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1),
    pwIdenticalTotal_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h := (pwIdentical_n2_to_n6 (1 / 2)).1
  rw [h.1, h.2]
  norm_num

end Papers.arxiv_1805_11556
