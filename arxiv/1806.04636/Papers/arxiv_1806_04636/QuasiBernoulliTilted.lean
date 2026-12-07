module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Function
public import Papers.arxiv_1806_04636.QuasiBernoulliPressure

import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Tilted Shift-Invariant Measures `μ_p` and Ergodicity of `μ_1`

Formalization of the auxiliary shift-invariant probability measures $\mu_p$ on
$\{0, 1\}^{\mathbb{N}}$ associated with a non-degenerate quasi-Bernoulli measure $\mu$, their
two-sided cylinder estimates, and the ergodicity of the left shift with respect to $\mu_1$ from
Bilel Selmi, *Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 985–987), proved under standard Lean axioms.

## Source correspondence

- `main.tex:985-987`: `tiltedShiftProb`, `isProbabilityMeasure_tiltedShiftProb`,
  `measurePreserving_tiltedShiftProb`, `tiltedShiftProb_wordCyl_bounds`, `ergodic_tiltedShiftOne`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Construction, Shift-Invariance, and Cylinder Bounds for `μ_p` -/

section TiltedMeasure

private lemma cantorShift_iterate_wordExtend_mem_iff {j : ℕ} {u w : List Bool}
    (hle : j + u.length ≤ w.length) :
    cantorShift^[j] (wordExtend w) ∈ wordCyl u ↔
      ∃ x ∈ wordsOfLength j, ∃ y ∈ wordsOfLength (w.length - j - u.length),
        w = x ++ u ++ y := by
  have hw := mem_wordCyl_iff.mp (wordExtend_mem_wordCyl w)
  simp only [mem_wordCyl_iff, cantorShift_iterate_toSeq]
  refine ⟨fun h ↦ ⟨w.take j, mem_wordsOfLength.mpr (by simp; omega),
    w.drop (j + u.length), mem_wordsOfLength.mpr (by simp; omega),
    List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_⟩,
    fun ⟨x, hx, y, _, hw_eq⟩ i ↦ ?_⟩
  · have htake : (w.take j).length = j := by simp; omega
    by_cases h1 : i < j
    · have h1' : i < (w.take j).length := by rw [htake]; exact h1
      have h1'' : i < (w.take j ++ (u ++ w.drop (j + u.length))).length := by simp; omega
      calc w[i] = (w.take j)[i]'h1' := by rw [List.getElem_take]
        _ = (w.take j ++ (u ++ w.drop (j + u.length)))[i]'h1'' :=
              (List.getElem_append_left h1').symm
        _ = (w.take j ++ u ++ w.drop (j + u.length))[i] := by simp only [List.append_assoc]
    · by_cases h2 : i < j + u.length
      · have hju : (w.take j).length ≤ i := by rw [htake]; omega
        have hi' : i - (w.take j).length < u.length := by rw [htake]; omega
        have hi_drop : i - (w.take j).length < (u ++ w.drop (j + u.length)).length := by
          simp; omega
        have h1' := h ⟨i - j, by omega⟩
        rw [show j + (i - j) = i by omega, hw ⟨i, hi⟩] at h1'
        simp only [Fin.getElem_fin] at h1'
        calc w[i] = u[i - j]'(by omega) := h1'
          _ = u[i - (w.take j).length]'hi' := by congr 1; omega
          _ = (u ++ w.drop (j + u.length))[i - (w.take j).length]'hi_drop :=
              (List.getElem_append_left hi').symm
          _ = (w.take j ++ (u ++ w.drop (j + u.length)))[i]'(by simp; omega) :=
              (List.getElem_append_right hju).symm
          _ = (w.take j ++ u ++ w.drop (j + u.length))[i] := by simp only [List.append_assoc]
      · have hju : (w.take j).length ≤ i := by rw [htake]; omega
        have hju' : u.length ≤ i - (w.take j).length := by rw [htake]; omega
        have hi_drop : i - (w.take j).length - u.length < (w.drop (j + u.length)).length := by
          simp; omega
        have hi_udrop : i - (w.take j).length < (u ++ w.drop (j + u.length)).length := by
          simp; omega
        calc w[i] = w[j + u.length + (i - (w.take j).length - u.length)]'(by omega) := by
              congr 1; omega
          _ = (w.drop (j + u.length))[i - (w.take j).length - u.length]'hi_drop :=
              (List.getElem_drop).symm
          _ = (u ++ w.drop (j + u.length))[i - (w.take j).length]'hi_udrop :=
              (List.getElem_append_right hju').symm
          _ = (w.take j ++ (u ++ w.drop (j + u.length)))[i]'(by simp; omega) :=
              (List.getElem_append_right hju).symm
          _ = (w.take j ++ u ++ w.drop (j + u.length))[i] := by simp only [List.append_assoc]
  · have hx' : x.length = j := mem_wordsOfLength.mp hx
    have hiw : j + i.1 < w.length := by omega
    rw [hw ⟨j + i.1, hiw⟩]
    simp only [Fin.getElem_fin, hw_eq, List.append_assoc]
    have hge : x.length ≤ j + i.1 := by omega
    have hlt : j + i.1 - x.length < u.length := by omega
    calc (x ++ (u ++ y))[j + i.1]'(by rw [← List.append_assoc, ← hw_eq]; exact hiw)
      _ = (u ++ y)[j + i.1 - x.length]'(by simp; omega) := List.getElem_append_right hge
      _ = (u ++ y)[i.1]'(by simp; omega) := by congr 1; omega
      _ = u[i.1] := List.getElem_append_left i.2

private lemma tauSum_nonneg (μ : Measure CantorSeq) (p : ℝ) (N : ℕ) : 0 ≤ tauSum μ p N := by
  rw [tauSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p

private noncomputable def cesaroCylWeight (μ : Measure CantorSeq) (p : ℝ) (N : ℕ)
    (u : List Bool) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ∑ w ∈ wordsOfLength N,
    (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
      (cantorShift^[j] (wordExtend w))

private lemma cesaroCylWeight_nonneg {μ : Measure CantorSeq} {p : ℝ} (N : ℕ) (u : List Bool) :
    0 ≤ cesaroCylWeight μ p N u :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) (tauSum_nonneg μ p N)) _)

private lemma cesaroCylWeight_nil {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    (p : ℝ) {N : ℕ} (hN : 1 ≤ N) : cesaroCylWeight μ p N [] = 1 := by
  have hts : tauSum μ p N ≠ 0 := (tauSum_pos_of_pos_exp p N).ne'
  simp only [cesaroCylWeight, wordCyl_nil, Set.indicator_univ, ← Finset.sum_div, ← tauSum_def,
    div_self hts, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

private lemma cesaroCylWeight_le_one {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    (p : ℝ) (N : ℕ) (u : List Bool) : cesaroCylWeight μ p N u ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [cesaroCylWeight]
  have hts := tauSum_pos_of_pos_exp (μ := μ) p N
  calc cesaroCylWeight μ p N u ≤ cesaroCylWeight μ p N [] := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun w _ ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg N))
        simp only [wordCyl_nil, Set.indicator_univ]
        by_cases hmem : cantorShift^[j] (wordExtend w) ∈ wordCyl u
        · simp only [Set.indicator_of_mem hmem, le_rfl]
        · simp only [Set.indicator_of_notMem hmem]
          exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) hts.le
    _ = 1 := cesaroCylWeight_nil p (Nat.one_le_iff_ne_zero.mpr hN)

private lemma cesaroCylWeight_add (μ : Measure CantorSeq) (p : ℝ) (N : ℕ) (u : List Bool) :
    cesaroCylWeight μ p N u =
      cesaroCylWeight μ p N (u ++ [false]) + cesaroCylWeight μ p N (u ++ [true]) := by
  simp only [cesaroCylWeight, ← mul_add, ← Finset.sum_add_distrib]
  congr 2 with j; congr 2 with w
  have hu := wordCyl_append_union u
  have hd := wordCyl_append_disjoint u
  by_cases h0 : cantorShift^[j] (wordExtend w) ∈ wordCyl (u ++ [false])
  · have h1 : cantorShift^[j] (wordExtend w) ∉ wordCyl (u ++ [true]) :=
      fun h ↦ (Set.disjoint_left.mp hd h0 h).elim
    have hmem : cantorShift^[j] (wordExtend w) ∈ wordCyl u := hu ▸ Set.mem_union_left _ h0
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
  · by_cases h1 : cantorShift^[j] (wordExtend w) ∈ wordCyl (u ++ [true])
    · have hmem : cantorShift^[j] (wordExtend w) ∈ wordCyl u := hu ▸ Set.mem_union_right _ h1
      simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem h0, Set.indicator_of_mem h1]
    · have hu' : cantorShift^[j] (wordExtend w) ∉ wordCyl u := by
        intro h; rw [← hu] at h; exact h.elim h0 h1
      simp [Set.indicator_of_notMem hu', Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]

private lemma cesaroCylWeight_shift_diff_abs_le {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    (p : ℝ) {N : ℕ} (_hN : 1 ≤ N) (u : List Bool) :
    |(cesaroCylWeight μ p N (false :: u) + cesaroCylWeight μ p N (true :: u)) -
        cesaroCylWeight μ p N u| ≤ (N : ℝ)⁻¹ := by
  classical
  let S : ℕ → ℝ := fun j ↦ ∑ w ∈ wordsOfLength N,
    (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
      (cantorShift^[j] (wordExtend w))
  have hlhs : cesaroCylWeight μ p N (false :: u) + cesaroCylWeight μ p N (true :: u) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, S (j + 1) := by
    dsimp only [S]
    simp only [cesaroCylWeight, ← mul_add, ← Finset.sum_add_distrib]
    congr 2 with j; congr 2 with w
    rw [Function.iterate_succ_apply']
    have hpre := cantorShift_preimage_wordCyl u
    have hd := wordCyl_cons_disjoint u
    by_cases h0 : cantorShift^[j] (wordExtend w) ∈ wordCyl (false :: u)
    · have h1 : cantorShift^[j] (wordExtend w) ∉ wordCyl (true :: u) :=
        fun h ↦ (Set.disjoint_left.mp hd h0 h).elim
      have hs : cantorShift (cantorShift^[j] (wordExtend w)) ∈ wordCyl u := by
        change cantorShift^[j] (wordExtend w) ∈ cantorShift ⁻¹' wordCyl u
        rw [hpre]; exact Set.mem_union_left _ h0
      simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Set.indicator_of_mem hs,
        add_zero]
    · by_cases h1 : cantorShift^[j] (wordExtend w) ∈ wordCyl (true :: u)
      · have hs : cantorShift (cantorShift^[j] (wordExtend w)) ∈ wordCyl u := by
          change cantorShift^[j] (wordExtend w) ∈ cantorShift ⁻¹' wordCyl u
          rw [hpre]; exact Set.mem_union_right _ h1
        simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Set.indicator_of_mem hs,
          zero_add]
      · have hs : cantorShift (cantorShift^[j] (wordExtend w)) ∉ wordCyl u := by
          intro h; change cantorShift^[j] (wordExtend w) ∈ cantorShift ⁻¹' wordCyl u at h
          rw [hpre] at h; exact h.elim h0 h1
        simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem hs, add_zero]
  have hS_bd : ∀ j, 0 ≤ S j ∧ S j ≤ 1 := fun j ↦ by
    have hts := tauSum_pos_of_pos_exp (μ := μ) p N
    refine ⟨Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
        div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) hts.le) _,
      (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_div, ← tauSum_def, div_self hts.ne'])⟩
    by_cases hmem : cantorShift^[j] (wordExtend w) ∈ wordCyl u
    · simp only [Set.indicator_of_mem hmem, le_rfl]
    · simp only [Set.indicator_of_notMem hmem]
      exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) hts.le
  have htel : ∑ j ∈ Finset.range N, S (j + 1) - ∑ j ∈ Finset.range N, S j = S N - S 0 := by
    simpa [add_comm] using Finset.sum_range_sub S N
  rw [hlhs, show cesaroCylWeight μ p N u = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, S j from rfl,
    ← mul_sub, htel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  rw [abs_le]; constructor <;> linarith [(hS_bd N).1, (hS_bd N).2, (hS_bd 0).1, (hS_bd 0).2]

private lemma pos_marginal_bounds {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) (hpos : ∀ b : Bool, 0 < μ (wordCyl [b]))
    (p : ℝ) {N j : ℕ} (u : List Bool) (hj : j + u.length ≤ N) :
    C ^ (-5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) ≤
      (∑ w ∈ wordsOfLength N,
        (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
          (cantorShift^[j] (wordExtend w))) ∧
    (∑ w ∈ wordsOfLength N,
      (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
        (cantorShift^[j] (wordExtend w))) ≤
      C ^ (5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) := by
  classical
  have ⟨hC1, hQB_mul⟩ := (isQuasiBernoulliMeasure_iff μ C).mp hQB
  let m := N - j - u.length
  have hNm : N = j + u.length + m := by omega
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hsum_eq : (∑ w ∈ wordsOfLength N,
      (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
        (cantorShift^[j] (wordExtend w))) =
      (∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m,
        μ.real (wordCyl (x ++ u ++ y)) ^ p) / tauSum μ p N := by
    rw [show (∑ w ∈ wordsOfLength N,
        (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p / tauSum μ p N)
          (cantorShift^[j] (wordExtend w))) =
        (∑ w ∈ wordsOfLength N,
          (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p)
            (cantorShift^[j] (wordExtend w))) / tauSum μ p N by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : cantorShift^[j] (wordExtend w) ∈ wordCyl u <;> simp [h]]
    congr 1
    rw [show (∑ w ∈ wordsOfLength N,
        (wordCyl u).indicator (fun _ ↦ μ.real (wordCyl w) ^ p)
          (cantorShift^[j] (wordExtend w))) =
        ∑ w ∈ (wordsOfLength N).filter (fun w ↦ cantorShift^[j] (wordExtend w) ∈ wordCyl u),
          μ.real (wordCyl w) ^ p by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : cantorShift^[j] (wordExtend w) ∈ wordCyl u <;> simp [h]]
    symm; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun xy _ ↦ xy.1 ++ u ++ xy.2) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro ⟨x, y⟩ hxy; simp only [Finset.mem_product, mem_wordsOfLength] at hxy
      dsimp only
      have hlen : (x ++ u ++ y).length = N := by
        simp only [List.length_append, hxy.1, hxy.2]; linarith [hNm]
      rw [Finset.mem_filter, mem_wordsOfLength]
      refine ⟨hlen, (cantorShift_iterate_wordExtend_mem_iff (by omega)).mpr
        ⟨x, mem_wordsOfLength.mpr hxy.1, y, mem_wordsOfLength.mpr ?_, rfl⟩⟩
      rw [hlen]; exact hxy.2
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_product, mem_wordsOfLength] at h₁ h₂
      have ha := List.append_inj heq (by simp [h₁.1, h₂.1])
      exact Prod.ext (List.append_inj ha.1 (h₁.1.trans h₂.1.symm)).1 ha.2
    · intro w hw; rw [Finset.mem_filter, mem_wordsOfLength] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := (cantorShift_iterate_wordExtend_mem_iff (by omega)).mp hw.2
      rw [hw.1] at hy
      exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have hqb_xy : ∀ x ∈ wordsOfLength j, ∀ y ∈ wordsOfLength m,
      C ^ (-2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
        μ.real (wordCyl y) ^ p ≤ μ.real (wordCyl (x ++ u ++ y)) ^ p ∧
      μ.real (wordCyl (x ++ u ++ y)) ^ p ≤
        C ^ (2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
          μ.real (wordCyl y) ^ p := fun x _ y _ ↦ by
    have h1 := rpow_quasiBernoulli_bounds (p := p) hC1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (hQB_mul (x ++ u) y) (Or.inr ⟨wordCyl_real_pos_of_pos hQB hpos _,
        wordCyl_real_pos_of_pos hQB hpos _, wordCyl_real_pos_of_pos hQB hpos _⟩)
    have h2 := rpow_quasiBernoulli_bounds (p := p) hC1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (hQB_mul x u) (Or.inr ⟨wordCyl_real_pos_of_pos hQB hpos _,
        wordCyl_real_pos_of_pos hQB hpos _, wordCyl_real_pos_of_pos hQB hpos _⟩)
    have hmy : 0 ≤ μ.real (wordCyl y) ^ p := Real.rpow_nonneg ENNReal.toReal_nonneg p
    have hCn : 0 ≤ C ^ (-|p|) := Real.rpow_nonneg hCpos.le _
    have hCp : 0 ≤ C ^ |p| := Real.rpow_nonneg hCpos.le _
    constructor
    · calc C ^ (-2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
            μ.real (wordCyl y) ^ p
        _ = C ^ (-|p|) * (C ^ (-|p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p) *
              μ.real (wordCyl y) ^ p := by
            rw [show -2 * |p| = -|p| + -|p| by ring, Real.rpow_add hCpos]; ring
        _ ≤ C ^ (-|p|) * μ.real (wordCyl (x ++ u)) ^ p * μ.real (wordCyl y) ^ p := by
            gcongr; exact h2.1
        _ ≤ μ.real (wordCyl (x ++ u ++ y)) ^ p := h1.1
    · calc μ.real (wordCyl (x ++ u ++ y)) ^ p
        _ ≤ C ^ |p| * μ.real (wordCyl (x ++ u)) ^ p * μ.real (wordCyl y) ^ p := h1.2
        _ ≤ C ^ |p| * (C ^ |p| * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p) *
              μ.real (wordCyl y) ^ p := by gcongr; exact h2.2
        _ = C ^ (2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
              μ.real (wordCyl y) ^ p := by
            rw [show 2 * |p| = |p| + |p| by ring, Real.rpow_add hCpos]; ring
  have hts_N := tauSum_mul_bounds hQB (p := p) (Or.inr hpos) (j + u.length) m
  have hts_ju := tauSum_mul_bounds hQB (p := p) (Or.inr hpos) j u.length
  have hts_jpos := tauSum_pos_of_pos_exp (μ := μ) p j
  have hts_upos := tauSum_pos_of_pos_exp (μ := μ) p u.length
  have hts_mpos := tauSum_pos_of_pos_exp (μ := μ) p m
  have hts_Npos := tauSum_pos_of_pos_exp (μ := μ) p N
  have hN_lb : C ^ (-2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m ≤
      tauSum μ p N := by
    calc C ^ (-2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m
      _ = C ^ (-|p|) * (C ^ (-|p|) * tauSum μ p j * tauSum μ p u.length) * tauSum μ p m := by
          rw [show -2 * |p| = -|p| + -|p| by ring, Real.rpow_add hCpos]; ring
      _ ≤ C ^ (-|p|) * tauSum μ p (j + u.length) * tauSum μ p m := by gcongr; exact hts_ju.1
      _ ≤ tauSum μ p N := hNm ▸ hts_N.1
  have hN_ub : tauSum μ p N ≤
      C ^ (2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m := by
    calc tauSum μ p N = tauSum μ p (j + u.length + m) := by rw [hNm]
      _ ≤ C ^ |p| * tauSum μ p (j + u.length) * tauSum μ p m := hts_N.2
      _ ≤ C ^ |p| * (C ^ |p| * tauSum μ p j * tauSum μ p u.length) * tauSum μ p m := by
          gcongr; exact hts_ju.2
      _ = C ^ (2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m := by
          rw [show 2 * |p| = |p| + |p| by ring, Real.rpow_add hCpos]; ring
  have htau_cyl : C ^ (-|p|) * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) ≤
      (tauSum μ p u.length)⁻¹ ∧
      (tauSum μ p u.length)⁻¹ ≤ C ^ |p| * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) := by
    rcases eq_or_ne u.length 0 with hk0 | hkne
    · have hw0 : wordsOfLength 0 = {[]} := by
        ext w; simp [mem_wordsOfLength, List.length_eq_zero_iff]
      have hts0 : tauSum μ p 0 = 1 := by
        simp [tauSum_def, hw0, wordCyl_nil, Measure.real]
      rw [hk0, hts0]
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, inv_one]
      exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hC1 (neg_nonpos.mpr (abs_nonneg p)),
        Real.one_le_rpow hC1 (abs_nonneg p)⟩
    · have hkpos : 1 ≤ u.length := Nat.one_le_iff_ne_zero.mpr hkne
      have hbd := abs_tau_sub_tauPre_le_of_pos hQB hpos p hkpos
      rw [tauPre_eq_logb_div, abs_le] at hbd
      have hkpos' : (0 : ℝ) < u.length := Nat.cast_pos.mpr hkpos
      have h2pos : (0 : ℝ) < 2 := zero_lt_two
      have hC_log : |p| * Real.logb 2 C = Real.logb 2 (C ^ |p|) :=
        (Real.logb_rpow_eq_mul_logb_of_pos hCpos).symm
      have hmul1 : Real.logb 2 (tauSum μ p u.length) - |p| * Real.logb 2 C ≤
          (u.length : ℝ) * tau μ p := by
        have hd1 : (Real.logb 2 (tauSum μ p u.length) - |p| * Real.logb 2 C) / u.length ≤
            tau μ p := by
          linarith [hbd.1, sub_div (Real.logb 2 (tauSum μ p u.length)) (|p| * Real.logb 2 C)
            (u.length : ℝ)]
        linarith [(div_le_iff₀ hkpos').mp hd1]
      have hmul2 : (u.length : ℝ) * tau μ p ≤
          Real.logb 2 (tauSum μ p u.length) + |p| * Real.logb 2 C := by
        have hd2 : tau μ p ≤ (Real.logb 2 (tauSum μ p u.length) + |p| * Real.logb 2 C) /
            u.length := by
          linarith [hbd.2, add_div (Real.logb 2 (tauSum μ p u.length)) (|p| * Real.logb 2 C)
            (u.length : ℝ)]
        linarith [(le_div_iff₀ hkpos').mp hd2]
      have hCp := Real.rpow_pos_of_pos hCpos |p|
      have hCn := Real.rpow_pos_of_pos hCpos (-|p|)
      have h2p := Real.rpow_pos_of_pos h2pos ((u.length : ℝ) * tau μ p)
      have hpow_ub : (2 : ℝ) ^ ((u.length : ℝ) * tau μ p) ≤ C ^ |p| * tauSum μ p u.length := by
        rw [← Real.logb_le_logb one_lt_two h2p (mul_pos hCp hts_upos),
          Real.logb_rpow h2pos one_lt_two.ne', Real.logb_mul hCp.ne' hts_upos.ne', ← hC_log]
        linarith
      have hpow_lb : C ^ (-|p|) * tauSum μ p u.length ≤ (2 : ℝ) ^ ((u.length : ℝ) * tau μ p) := by
        rw [← Real.logb_le_logb one_lt_two (mul_pos hCn hts_upos) h2p,
          Real.logb_rpow h2pos one_lt_two.ne', Real.logb_mul hCn.ne' hts_upos.ne',
          Real.logb_rpow_eq_mul_logb_of_pos hCpos]
        linarith
      refine ⟨?_, ?_⟩
      · calc C ^ (-|p|) * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)
          _ = (C ^ |p|)⁻¹ * ((2 : ℝ) ^ ((u.length : ℝ) * tau μ p))⁻¹ := by
              rw [Real.rpow_neg hCpos.le, neg_mul, Real.rpow_neg h2pos.le]
          _ ≤ (C ^ |p|)⁻¹ * (C ^ (-|p|) * tauSum μ p u.length)⁻¹ := by gcongr
          _ = (tauSum μ p u.length)⁻¹ := by
              rw [mul_inv, Real.rpow_neg hCpos.le, inv_inv, ← mul_assoc,
                inv_mul_cancel₀ hCp.ne', one_mul]
      · calc (tauSum μ p u.length)⁻¹
          _ = C ^ |p| * (C ^ |p| * tauSum μ p u.length)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hCp.ne', one_mul]
          _ ≤ C ^ |p| * ((2 : ℝ) ^ ((u.length : ℝ) * tau μ p))⁻¹ := by gcongr
          _ = C ^ |p| * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) := by
              rw [← Real.rpow_neg h2pos.le, neg_mul]
  rw [hsum_eq]
  have hmup : 0 ≤ μ.real (wordCyl u) ^ p := Real.rpow_nonneg ENNReal.toReal_nonneg p
  have hsum_lb : C ^ (-2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m ≤
      ∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m, μ.real (wordCyl (x ++ u ++ y)) ^ p := by
    calc C ^ (-2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m
      _ = ∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m,
            C ^ (-2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
              μ.real (wordCyl y) ^ p := by
          simp only [tauSum_def, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m, μ.real (wordCyl (x ++ u ++ y)) ^ p :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ (hqb_xy x hx y hy).1
  have hsum_ub : (∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m,
        μ.real (wordCyl (x ++ u ++ y)) ^ p) ≤
      C ^ (2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m := by
    calc ∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m, μ.real (wordCyl (x ++ u ++ y)) ^ p
      _ ≤ ∑ x ∈ wordsOfLength j, ∑ y ∈ wordsOfLength m,
            C ^ (2 * |p|) * μ.real (wordCyl x) ^ p * μ.real (wordCyl u) ^ p *
              μ.real (wordCyl y) ^ p :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ (hqb_xy x hx y hy).2
      _ = C ^ (2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m := by
          simp only [tauSum_def, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hC4n : C ^ (-4 * |p|) = C ^ (-2 * |p|) / C ^ (2 * |p|) := by
    rw [← Real.rpow_sub hCpos]; congr 1; ring
  have hC4p : C ^ (4 * |p|) = C ^ (2 * |p|) / C ^ (-2 * |p|) := by
    rw [← Real.rpow_sub hCpos]; congr 1; ring
  constructor
  · calc C ^ (-5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)
      _ = C ^ (-4 * |p|) * μ.real (wordCyl u) ^ p *
            (C ^ (-|p|) * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)) := by
          rw [show -5 * |p| = -4 * |p| + -|p| by ring, Real.rpow_add hCpos]; ring
      _ ≤ C ^ (-4 * |p|) * μ.real (wordCyl u) ^ p * (tauSum μ p u.length)⁻¹ := by
          gcongr; exact htau_cyl.1
      _ = (C ^ (-2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m) /
            (C ^ (2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m) := by
          rw [hC4n]; field_simp [hts_jpos.ne', hts_mpos.ne', hts_upos.ne',
            (Real.rpow_pos_of_pos hCpos _).ne']
      _ ≤ _ := div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg ENNReal.toReal_nonneg p) hsum_lb hts_Npos hN_ub
  · calc _ ≤ (C ^ (2 * |p|) * μ.real (wordCyl u) ^ p * tauSum μ p j * tauSum μ p m) /
            (C ^ (-2 * |p|) * tauSum μ p j * tauSum μ p u.length * tauSum μ p m) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hCpos.le _) hmup)
            hts_jpos.le) hts_mpos.le) hsum_ub (mul_pos (mul_pos (mul_pos
            (Real.rpow_pos_of_pos hCpos _) hts_jpos) hts_upos) hts_mpos) hN_lb
      _ = C ^ (4 * |p|) * μ.real (wordCyl u) ^ p * (tauSum μ p u.length)⁻¹ := by
          rw [hC4p]; field_simp [hts_jpos.ne', hts_mpos.ne', hts_upos.ne',
            (Real.rpow_pos_of_pos hCpos _).ne']
      _ ≤ C ^ (4 * |p|) * μ.real (wordCyl u) ^ p *
            (C ^ |p| * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)) := by
          gcongr; exact htau_cyl.2
      _ = C ^ (5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) := by
          rw [show 5 * |p| = 4 * |p| + |p| by ring, Real.rpow_add hCpos]; ring

private lemma tendsto_hyperfilter_limUnder_Icc {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto f (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) f)) ∧
      limUnder (hyperfilter ℕ) f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨L, hLmem, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f)
    (Filter.mem_map.mpr (Eventually.of_forall hf))
  have ht : Tendsto f (hyperfilter ℕ) (𝓝 L) := hL
  rw [ht.limUnder_eq]; exact ⟨ht, hLmem⟩

private noncomputable def tiltedWeight (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    (p : ℝ) : CylinderWeight where
  weight u := ⟨limUnder (hyperfilter ℕ) (fun N ↦ cesaroCylWeight μ p N u),
    (tendsto_hyperfilter_limUnder_Icc fun N ↦
      ⟨cesaroCylWeight_nonneg N u, cesaroCylWeight_le_one (μ := μ) p N u⟩).2.1⟩
  weight_nil := by
    apply NNReal.eq
    exact (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop
      (eventually_atTop.mpr ⟨1, fun N hN ↦ (cesaroCylWeight_nil (μ := μ) p hN).symm⟩))).limUnder_eq
  weight_add u := by
    apply NNReal.eq
    exact tendsto_nhds_unique
      (((tendsto_hyperfilter_limUnder_Icc fun N ↦
          ⟨cesaroCylWeight_nonneg N u, cesaroCylWeight_le_one (μ := μ) p N u⟩).1).congr
        fun N ↦ cesaroCylWeight_add μ p N u)
      ((tendsto_hyperfilter_limUnder_Icc fun N ↦
        ⟨cesaroCylWeight_nonneg N _, cesaroCylWeight_le_one (μ := μ) p N _⟩).1.add
       (tendsto_hyperfilter_limUnder_Icc fun N ↦
        ⟨cesaroCylWeight_nonneg N _, cesaroCylWeight_le_one (μ := μ) p N _⟩).1)

/-- Auxiliary shift-invariant probability measure $\mu_p$ on `CantorSeq` associated with a
non-degenerate quasi-Bernoulli measure $\mu$. -/
noncomputable def tiltedShiftProb (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    {C : ℝ} (_hQB : IsQuasiBernoulliMeasure μ C)
    (_hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (p : ℝ) : Measure CantorSeq :=
  measureOfCylinderWeight (tiltedWeight μ p)

instance isProbabilityMeasure_tiltedShiftProb (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (p : ℝ) :
    IsProbabilityMeasure (tiltedShiftProb μ hQB hpos p) :=
  isProbabilityMeasure_measureOfCylinderWeight _

/-- Shift-invariance of $\mu_p$. -/
theorem measurePreserving_tiltedShiftProb (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (p : ℝ) :
    MeasurePreserving cantorShift (tiltedShiftProb μ hQB hpos p)
      (tiltedShiftProb μ hQB hpos p) := by
  refine ⟨measurable_cantorShift, ext_of_wordCyl_eq fun u ↦ ?_⟩
  rw [Measure.map_apply measurable_cantorShift (measurableSet_wordCyl u),
    cantorShift_preimage_wordCyl, measure_union (wordCyl_cons_disjoint u) (measurableSet_wordCyl _)]
  have hdiff : Tendsto (fun N : ℕ ↦ (cesaroCylWeight μ p N (false :: u) +
      cesaroCylWeight μ p N (true :: u)) - cesaroCylWeight μ p N u) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun N hN ↦
      by simpa [Real.norm_eq_abs] using cesaroCylWeight_shift_diff_abs_le p hN u⟩)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hsum := sub_eq_zero.mp (tendsto_nhds_unique
    (((tendsto_hyperfilter_limUnder_Icc fun N ↦
        ⟨cesaroCylWeight_nonneg N _, cesaroCylWeight_le_one (μ := μ) p N _⟩).1.add
      (tendsto_hyperfilter_limUnder_Icc fun N ↦
        ⟨cesaroCylWeight_nonneg N _, cesaroCylWeight_le_one (μ := μ) p N _⟩).1).sub
     (tendsto_hyperfilter_limUnder_Icc fun N ↦
        ⟨cesaroCylWeight_nonneg N _, cesaroCylWeight_le_one (μ := μ) p N _⟩).1)
    (hdiff.mono_left Nat.hyperfilter_le_atTop))
  simp only [tiltedShiftProb, measureOfCylinderWeight_wordCyl]
  rw [← ENNReal.coe_add]; congr 1; apply NNReal.eq
  rw [NNReal.coe_add]
  exact hsum

/-- Multiplicative cylinder bounds for $\mu_p$. -/
theorem tiltedShiftProb_wordCyl_bounds (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (p : ℝ) (u : List Bool) :
    C ^ (-5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) ≤
      (tiltedShiftProb μ hQB hpos p).real (wordCyl u) ∧
    (tiltedShiftProb μ hQB hpos p).real (wordCyl u) ≤
      C ^ (5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p) := by
  classical
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  set L := C ^ (-5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)
  set U := C ^ (5 * |p|) * μ.real (wordCyl u) ^ p * (2 : ℝ) ^ (-(u.length : ℝ) * tau μ p)
  let k := u.length
  let S : ℕ → ℕ → ℝ := fun N j ↦ ∑ w ∈ wordsOfLength N,
    if cantorShift^[j] (wordExtend w) ∈ wordCyl u then
      μ.real (wordCyl w) ^ p / tauSum μ p N else 0
  have hS_bd (N j : ℕ) : 0 ≤ S N j ∧ S N j ≤ 1 := by
    have hts := tauSum_pos_of_pos_exp (μ := μ) p N
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) hts.le
      · exact le_rfl,
      (Finset.sum_le_sum fun _ _ ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p) hts.le).trans_eq
        (by rw [← Finset.sum_div, ← tauSum_def, div_self hts.ne'])⟩
  have hsplit (N : ℕ) (hN : k ≤ N) :
      Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N ∧
      Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    ⟨by ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega,
     Finset.disjoint_left.mpr fun j h1 h2 ↦ by
       simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega⟩
  have h_low : ∀ N, k ≤ N → ((N - k : ℕ) : ℝ) / N * L ≤ cesaroCylWeight μ p N u := by
    intro N hN
    have ⟨hs, hd⟩ := hsplit N hN
    have hsum : ((N - k : ℕ) : ℝ) * L ≤ ∑ j ∈ Finset.range N, S N j := by
      rw [hs, Finset.sum_union hd]
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hS_bd N j).1))
      have hsum_range : ∑ _j ∈ Finset.range (N - k), L ≤ ∑ j ∈ Finset.range (N - k), S N j :=
        Finset.sum_le_sum fun j hj ↦ (pos_marginal_bounds hQB hpos' p u
          (by rw [Finset.mem_range] at hj; dsimp [k] at hj; omega)).1
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum_range
    rw [cesaroCylWeight, div_eq_mul_inv, mul_comm ((N - k : ℕ) : ℝ) (N : ℝ)⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  have h_high : ∀ N, k ≤ N →
      cesaroCylWeight μ p N u ≤ ((N - k : ℕ) : ℝ) / N * U + (k : ℝ) / N := by
    intro N hN
    have ⟨hs, hd⟩ := hsplit N hN
    have hsum : ∑ j ∈ Finset.range N, S N j ≤ ((N - k : ℕ) : ℝ) * U + k := by
      rw [hs, Finset.sum_union hd]
      refine add_le_add ?_ ?_
      · have hsum_range : ∑ j ∈ Finset.range (N - k), S N j ≤ ∑ _j ∈ Finset.range (N - k), U :=
          Finset.sum_le_sum fun j hj ↦ (pos_marginal_bounds hQB hpos' p u
            (by rw [Finset.mem_range] at hj; dsimp [k] at hj; omega)).2
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_range
      · calc ∑ j ∈ Finset.Ico (N - k) N, S N j
          _ ≤ ∑ _j ∈ Finset.Ico (N - k) N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hS_bd N j).2
          _ ≤ (k : ℝ) := by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
              Nat.cast_le]; omega
    rw [cesaroCylWeight]
    calc (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, S N j
      _ ≤ (N : ℝ)⁻¹ * (((N - k : ℕ) : ℝ) * U + k) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = ((N - k : ℕ) : ℝ) / N * U + (k : ℝ) / N := by ring
  have hfrac : Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) / N) (hyperfilter ℕ) (𝓝 1) := by
    have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (k : ℝ) / N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine (ht.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)).mono_left
      Nat.hyperfilter_le_atTop
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega)]; field_simp [hN0]
  have hkN : Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) (hyperfilter ℕ) (𝓝 0) :=
    ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mono_left
      Nat.hyperfilter_le_atTop
  have hu := (tendsto_hyperfilter_limUnder_Icc fun N ↦
    ⟨cesaroCylWeight_nonneg N u, cesaroCylWeight_le_one (μ := μ) p N u⟩).1
  rw [show (tiltedShiftProb μ hQB hpos p).real (wordCyl u) =
    limUnder (hyperfilter ℕ) (fun N ↦ cesaroCylWeight μ p N u) by
      simp only [tiltedShiftProb, Measure.real, measureOfCylinderWeight_wordCyl,
        ENNReal.coe_toReal]; rfl]
  exact ⟨le_of_tendsto_of_tendsto (by simpa using hfrac.mul_const L) hu
      (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨k, h_low⟩)),
    le_of_tendsto_of_tendsto hu (by simpa using (hfrac.mul_const U).add hkN)
      (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨k, h_high⟩))⟩

end TiltedMeasure

/-! ### 2. Cylinder Approximation and Ergodicity of `μ_1` -/

section ErgodicTiltedOne

/-- Any measurable set in `CantorSeq` is approximated in symmetric difference by a finite disjoint
union of equal-length cylinders. -/
theorem exists_disjoint_wordCyl_symmDiff_lt (ν : Measure CantorSeq) [IsFiniteMeasure ν]
    {B : Set CantorSeq} (hB : MeasurableSet B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (F : Finset (List Bool)), F ⊆ wordsOfLength N ∧
      ν (symmDiff B (⋃ w ∈ F, wordCyl w)) < ε := by
  obtain ⟨U, hBU, hUo, -, hUdiff⟩ :=
    hB.exists_isOpen_sdiff_lt (measure_ne_top ν B) (ENNReal.half_pos hε.ne').ne'
  obtain ⟨F, hFsub, hFU, hmono, hUnion⟩ := isOpen_eq_iUnion_wordCyl U hUo
  let V : ℕ → Set CantorSeq := fun N ↦ ⋃ w ∈ F N, wordCyl w
  have hlim : Tendsto (fun N ↦ ν (V N)) atTop (𝓝 (ν U)) := by
    rw [← hUnion]; exact tendsto_measure_iUnion_atTop hmono
  have hdiff_lim : Tendsto (fun N ↦ ν (U \ V N)) atTop (𝓝 0) := by
    have heq : ∀ N, ν (U \ V N) = ν U - ν (V N) := fun N ↦
      measure_sdiff (hFU N) (MeasurableSet.biUnion (F N).countable_toSet fun _ _ ↦
        measurableSet_wordCyl _).nullMeasurableSet (measure_ne_top ν _)
    simp_rw [heq]
    simpa [tsub_self] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ν U)) hlim
      (Or.inr (measure_ne_top ν U))
  obtain ⟨N, hN⟩ := (hdiff_lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
  refine ⟨N, F N, hFsub N, ?_⟩
  have hsub : symmDiff B (V N) ⊆ (U \ B) ∪ (U \ V N) := fun x hx ↦
    hx.elim (fun ⟨hxB, hxV⟩ ↦ Or.inr ⟨hBU hxB, hxV⟩) (fun ⟨hxV, hxB⟩ ↦ Or.inl ⟨hFU N hxV, hxB⟩)
  calc ν (symmDiff B (V N)) ≤ ν (U \ B) + ν (U \ V N) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hUdiff hN
    _ = ε := ENNReal.add_halves ε

/-- Ergodicity of `cantorShift` with respect to $\mu_1$. -/
theorem ergodic_tiltedShiftOne {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) :
    Ergodic cantorShift (tiltedShiftProb μ hQB hpos 1) := by
  classical
  have ⟨hC1, hQB_mul⟩ := (isQuasiBernoulliMeasure_iff μ C).mp hQB
  let μ₀ := tiltedShiftProb μ hQB hpos 1
  have hmp := measurePreserving_tiltedShiftProb μ hQB hpos 1
  refine Ergodic.of_preimage_eq hmp fun A hAm hAinv ↦ ?_
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let c₀ : ℝ := C ^ (-16 : ℝ)
  have hc₀pos : 0 < c₀ := Real.rpow_pos_of_pos hCpos _
  have hc₀_le1 : ENNReal.ofReal c₀ ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hC1 (by norm_num))
  have hcyl_qi : ∀ u v : List Bool,
      ENNReal.ofReal c₀ * μ₀ (wordCyl u) * μ₀ (wordCyl v) ≤ μ₀ (wordCyl (u ++ v)) :=
    fun u v ↦ by
    have hμ₀_bd (w : List Bool) := by
      simpa [tau_one] using tiltedShiftProb_wordCyl_bounds μ hQB hpos 1 w
    have hnn_u : 0 ≤ μ₀.real (wordCyl u) := ENNReal.toReal_nonneg
    have hnn_v : 0 ≤ μ₀.real (wordCyl v) := ENNReal.toReal_nonneg
    have hnn_μu : 0 ≤ μ.real (wordCyl u) := ENNReal.toReal_nonneg
    have hC5 : C ^ (5 : ℕ) = C ^ (5 : ℝ) := (Real.rpow_natCast C 5).symm
    have hreal : c₀ * μ₀.real (wordCyl u) * μ₀.real (wordCyl v) ≤ μ₀.real (wordCyl (u ++ v)) :=
      calc c₀ * μ₀.real (wordCyl u) * μ₀.real (wordCyl v)
        _ ≤ c₀ * (C ^ (5 : ℕ) * μ.real (wordCyl u)) * (C ^ (5 : ℕ) * μ.real (wordCyl v)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hμ₀_bd u).2 hc₀pos.le) (hμ₀_bd v).2
              hnn_v (mul_nonneg hc₀pos.le (mul_nonneg (pow_nonneg hCpos.le 5) hnn_μu))
        _ = (C ^ (5 : ℕ))⁻¹ * (C⁻¹ * μ.real (wordCyl u) * μ.real (wordCyl v)) := by
            rw [hC5, ← Real.rpow_neg hCpos.le, show c₀ = C ^ (-16 : ℝ) from rfl,
              ← Real.rpow_neg_one C]
            calc C ^ (-16 : ℝ) * (C ^ (5 : ℝ) * μ.real (wordCyl u)) *
                  (C ^ (5 : ℝ) * μ.real (wordCyl v))
              _ = (C ^ (-16 : ℝ) * C ^ (5 : ℝ) * C ^ (5 : ℝ)) *
                    (μ.real (wordCyl u) * μ.real (wordCyl v)) := by ring
              _ = (C ^ (-5 : ℝ) * C ^ (-1 : ℝ)) *
                    (μ.real (wordCyl u) * μ.real (wordCyl v)) := by
                  rw [← Real.rpow_add hCpos, ← Real.rpow_add hCpos, ← Real.rpow_add hCpos]
                  congr 2; norm_num
              _ = C ^ (-5 : ℝ) * (C ^ (-1 : ℝ) * μ.real (wordCyl u) * μ.real (wordCyl v)) := by
                  ring
        _ ≤ (C ^ (5 : ℕ))⁻¹ * μ.real (wordCyl (u ++ v)) :=
            mul_le_mul_of_nonneg_left (hQB_mul u v).1 (inv_nonneg.mpr (pow_nonneg hCpos.le 5))
        _ ≤ μ₀.real (wordCyl (u ++ v)) := (hμ₀_bd (u ++ v)).1
    have hofReal (w : List Bool) : ENNReal.ofReal (μ₀.real (wordCyl w)) = μ₀ (wordCyl w) :=
      ENNReal.ofReal_toReal (measure_ne_top μ₀ _)
    rw [← hofReal u, ← hofReal v, ← hofReal (u ++ v), ← ENNReal.ofReal_mul hc₀pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hc₀pos.le hnn_u)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hAc_inv : ∀ n : ℕ, cantorShift^[n] ⁻¹' Aᶜ = Aᶜ := fun n ↦ by
    have hinv : cantorShift^[n] ⁻¹' A = A := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ', Set.preimage_comp, hAinv, ih]
    rw [Set.preimage_compl, hinv]
  have hstep1 : ∀ u : List Bool,
      ENNReal.ofReal c₀ * μ₀ (wordCyl u) * μ₀ Aᶜ ≤ μ₀ (wordCyl u ∩ Aᶜ) := by
    intro u
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, F, hFM, hsym⟩ := exists_disjoint_wordCyl_symmDiff_lt μ₀ hAm.compl
      (ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne')
    let V := ⋃ v ∈ F, wordCyl v
    have hFdisj := (pairwiseDisjoint_wordCyl M).subset hFM
    have hV_pre :
        μ₀ (wordCyl u ∩ cantorShift^[u.length] ⁻¹' V) = ∑ v ∈ F, μ₀ (wordCyl (u ++ v)) := by
      have heq : wordCyl u ∩ cantorShift^[u.length] ⁻¹' V = ⋃ v ∈ F, wordCyl (u ++ v) := by
        ext x; simp only [V, wordCyl_append, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
        exact ⟨fun ⟨hx, v, hv, hxv⟩ ↦ ⟨v, hv, hx, hxv⟩, fun ⟨v, hv, hx, hxv⟩ ↦ ⟨hx, v, hv, hxv⟩⟩
      rw [heq, measure_biUnion_finset]
      · intro v₁ hv₁ v₂ hv₂ hne
        refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
        simp only [wordCyl_append, mem_inter_iff, mem_preimage] at h1 h2
        exact (hFdisj hv₁ hv₂ hne).le_bot ⟨h1.2, h2.2⟩
      · intro _ _; exact measurableSet_wordCyl _
    have hV_sum : μ₀ V = ∑ v ∈ F, μ₀ (wordCyl v) :=
      measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _
    have hAc_sub : Aᶜ ⊆ V ∪ symmDiff Aᶜ V := fun x hx ↦ by
      by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · exact Or.inr (Or.inl ⟨hx, hxV⟩)
    have hAc_le : μ₀ Aᶜ ≤ μ₀ V + (ε : ℝ≥0∞) / 2 :=
      ((measure_mono hAc_sub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hsym.le)
    have hdiff_pre : μ₀ (wordCyl u ∩ cantorShift^[u.length] ⁻¹' V) ≤
        μ₀ (wordCyl u ∩ Aᶜ) + (ε : ℝ≥0∞) / 2 := by
      have hsub : wordCyl u ∩ cantorShift^[u.length] ⁻¹' V ⊆
          (wordCyl u ∩ Aᶜ) ∪ cantorShift^[u.length] ⁻¹' (V \ Aᶜ) := fun x ⟨hx1, hx2⟩ ↦ by
        by_cases hxA : x ∈ Aᶜ
        · exact Or.inl ⟨hx1, hxA⟩
        · exact Or.inr ⟨hx2, fun hc ↦ hxA (hAc_inv u.length ▸ hc)⟩
      have hVm : MeasurableSet V :=
        MeasurableSet.biUnion F.countable_toSet fun _ _ ↦ measurableSet_wordCyl _
      calc μ₀ (wordCyl u ∩ cantorShift^[u.length] ⁻¹' V)
        _ ≤ μ₀ (wordCyl u ∩ Aᶜ) + μ₀ (cantorShift^[u.length] ⁻¹' (V \ Aᶜ)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = μ₀ (wordCyl u ∩ Aᶜ) + μ₀ (V \ Aᶜ) := by
            rw [(hmp.iterate u.length).measure_preimage (hVm.diff hAm.compl).nullMeasurableSet]
        _ ≤ μ₀ (wordCyl u ∩ Aᶜ) + (ε : ℝ≥0∞) / 2 :=
            add_le_add le_rfl ((measure_mono fun _ hx ↦ Or.inr hx).trans hsym.le)
    calc ENNReal.ofReal c₀ * μ₀ (wordCyl u) * μ₀ Aᶜ
      _ ≤ ENNReal.ofReal c₀ * μ₀ (wordCyl u) * (μ₀ V + (ε : ℝ≥0∞) / 2) := by gcongr
      _ = (∑ v ∈ F, ENNReal.ofReal c₀ * μ₀ (wordCyl u) * μ₀ (wordCyl v)) +
            ENNReal.ofReal c₀ * μ₀ (wordCyl u) * ((ε : ℝ≥0∞) / 2) := by
          rw [mul_add, hV_sum, Finset.mul_sum]
      _ ≤ (∑ v ∈ F, μ₀ (wordCyl (u ++ v))) + 1 * ((ε : ℝ≥0∞) / 2) := by
          refine add_le_add (Finset.sum_le_sum fun v _ ↦ hcyl_qi u v) ?_
          gcongr; exact mul_le_one' hc₀_le1 prob_le_one
      _ ≤ μ₀ (wordCyl u ∩ Aᶜ) + (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by
          rw [one_mul, ← hV_pre]; exact add_le_add hdiff_pre le_rfl
      _ = μ₀ (wordCyl u ∩ Aᶜ) + ε := by rw [add_assoc, ENNReal.add_halves]
  have hprod0 : ENNReal.ofReal c₀ * μ₀ A * μ₀ Aᶜ = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, F, hFM, hsym⟩ := exists_disjoint_wordCyl_symmDiff_lt μ₀ hAm
      (ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne')
    let U := ⋃ u ∈ F, wordCyl u
    have hFdisj := (pairwiseDisjoint_wordCyl M).subset hFM
    have hU_sum : μ₀ U = ∑ u ∈ F, μ₀ (wordCyl u) :=
      measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _
    have hUA_sum : μ₀ (U ∩ Aᶜ) = ∑ u ∈ F, μ₀ (wordCyl u ∩ Aᶜ) := by
      rw [Set.iUnion₂_inter, measure_biUnion_finset]
      · exact fun u₁ hu₁ u₂ hu₂ hne ↦
          (hFdisj hu₁ hu₂ hne).mono Set.inter_subset_left Set.inter_subset_left
      · intro _ _; exact (measurableSet_wordCyl _).inter hAm.compl
    have hA_sub : A ⊆ U ∪ symmDiff A U := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr (Or.inl ⟨hx, hxU⟩)
    have hA_le : μ₀ A ≤ μ₀ U + (ε : ℝ≥0∞) / 2 :=
      ((measure_mono hA_sub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hsym.le)
    have hsub_UA : U ∩ Aᶜ ⊆ symmDiff A U := fun _ ⟨hx1, hx2⟩ ↦ Or.inr ⟨hx1, hx2⟩
    calc ENNReal.ofReal c₀ * μ₀ A * μ₀ Aᶜ
      _ = ENNReal.ofReal c₀ * μ₀ Aᶜ * μ₀ A := by ring
      _ ≤ ENNReal.ofReal c₀ * μ₀ Aᶜ * (μ₀ U + (ε : ℝ≥0∞) / 2) := by gcongr
      _ = (∑ u ∈ F, ENNReal.ofReal c₀ * μ₀ (wordCyl u) * μ₀ Aᶜ) +
            ENNReal.ofReal c₀ * μ₀ Aᶜ * ((ε : ℝ≥0∞) / 2) := by
          rw [mul_add, hU_sum, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ μ₀ (U ∩ Aᶜ) + 1 * ((ε : ℝ≥0∞) / 2) := by
          rw [hUA_sum]
          refine add_le_add (Finset.sum_le_sum fun u _ ↦ hstep1 u) ?_
          gcongr; exact mul_le_one' hc₀_le1 prob_le_one
      _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by
          rw [one_mul]; exact add_le_add ((measure_mono hsub_UA).trans hsym.le) le_rfl
      _ = 0 + ε := by rw [zero_add, ENNReal.add_halves]
  rw [mul_assoc, mul_eq_zero, mul_eq_zero] at hprod0
  rw [eventuallyEmptyOrUniv_iff']
  rcases hprod0 with h | hA0 | hAc0
  · exact ((ENNReal.ofReal_pos.mpr hc₀pos).ne' h).elim
  · exact Or.inl (ae_eq_empty.mpr hA0)
  · exact Or.inr (ae_eq_univ.mpr hAc0)

end ErgodicTiltedOne

end Papers.arxiv_1806_04636

end
