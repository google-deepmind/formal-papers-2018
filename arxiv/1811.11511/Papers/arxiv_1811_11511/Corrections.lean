module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang and Shiqing Zhang,
   "A note on an Counter Example of Dacorogna", arXiv:1811.11511 (v1),
   https://arxiv.org/abs/1811.11511. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_11511.DacorognaExample
public import Papers.arxiv_1811_11511.DirectMethod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tang–Zhang Revised Minimizing Sequence and Non-Reflexivity Counterexample

This module formalizes Section 2 ("Corrections") of Yan Tang and Shiqing Zhang, *"A note on an
Counter Example of Dacorogna"* (`arXiv:1811.11511v1`), constructing the corrected piecewise-linear
minimizing sequence `tangZhangSeq n` ($n \ge 3$) in $X \subseteq C([0,1], \mathbb{R})$ and
establishing that the variational problem $\inf \{ \|u\|_{L^\infty} : u \in X \} = 1$ satisfies
every hypothesis of the direct method except reflexivity of the ambient Banach space.

## Main declarations

* Tang–Zhang revised minimizing sequence (in `namespace Papers.arxiv_1811_11511`):
  `tangZhangBump`, `tangZhangBump_def`, `continuous_tangZhangBump`,
  `tangZhangSeq`, `tangZhangSeq_def`, `tangZhangSeq_apply`, `tangZhangSeq_symm`,
  `tangZhangSeq_piece_one`, `tangZhangSeq_piece_two`, `tangZhangSeq_piece_three`,
  `tangZhangSeq_piece_four`, `tangZhangSeq_piece_five`.
* Admissibility, norm evaluation, and infimum:
  `dacorognaFunctional_tangZhangSeq`, `tangZhangSeq_mem_dacorognaSet`,
  `norm_tangZhangSeq`, `tendsto_norm_tangZhangSeq`,
  `sInf_norm_dacorognaSet_eq_one`, `iInf_norm_dacorognaSet_eq_one`.
* Direct-method hypotheses, non-reflexivity of `C(unitInterval, ℝ)`, and non-attainment:
  `convex_dacorognaSet`, `isClosed_dacorognaSet`, `isWeakClosed_dacorognaSet`,
  `isCoerciveOn_norm_dacorognaSet`, `isWeakLowerSemicontinuous_norm_dacorognaSet`,
  `completeSpace_and_not_surjective_continuousMap_unitInterval`,
  `not_exists_isMinOn_dacorognaSet`, `not_exists_eq_iInf_norm_dacorognaSet`,
  `not_exists_norm_eq_integral_abs_eq_one`, `dacorogna_tang_zhang_counterexample`.

## Source correspondence

Reference: `Tang-Zhang.tex` (`arXiv:1811.11511v1`), Section 2:

* Section 2, lines 123–133 (five-piece continuous sequence $u_n(x)$):
  `tangZhangBump`, `tangZhangSeq`, `tangZhangSeq_piece_one`, `tangZhangSeq_piece_two`,
  `tangZhangSeq_piece_three`, `tangZhangSeq_piece_four`, `tangZhangSeq_piece_five`.
* Section 2, lines 145–150 ($u_n \in X$ and $\|u_n\|_{L^\infty} = 1 + 2/(n-2) \to 1$):
  `dacorognaFunctional_tangZhangSeq`, `tangZhangSeq_mem_dacorognaSet`, `norm_tangZhangSeq`,
  `tendsto_norm_tangZhangSeq`.
* Section 2, lines 151–155 ($\inf(P) = 1$, $X$ convex, strongly closed, and weakly closed,
  $\|u\|_{L^\infty}$ coercive and weakly LSC, and $C[0,1]$ not reflexive):
  `sInf_norm_dacorognaSet_eq_one`, `iInf_norm_dacorognaSet_eq_one`, `convex_dacorognaSet`,
  `isClosed_dacorognaSet`, `isWeakClosed_dacorognaSet`, `isCoerciveOn_norm_dacorognaSet`,
  `isWeakLowerSemicontinuous_norm_dacorognaSet`,
  `completeSpace_and_not_surjective_continuousMap_unitInterval`.
* Section 2, lines 157–160 (no continuous function $\tilde{u}$ attains equality, and bundled
  direct-method counterexample):
  `not_exists_isMinOn_dacorognaSet`, `not_exists_eq_iInf_norm_dacorognaSet`,
  `not_exists_norm_eq_integral_abs_eq_one`, `dacorogna_tang_zhang_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval unitInterval

namespace Papers.arxiv_1811_11511

section RevisedSequence

/-- Auxiliary piecewise-linear tent bump on `ℝ` of height `2 / (n - 2)` supported on
`[0, 1/2 - 1/n]` (for `n ≥ 3`), used to construct `tangZhangSeq`. -/
noncomputable def tangZhangBump (n : ℕ) (t : ℝ) : ℝ :=
  max (0 : ℝ) (min (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
    (4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t))

/-- Definitional unfolding of `tangZhangBump n t`. -/
theorem tangZhangBump_def (n : ℕ) (t : ℝ) :
    tangZhangBump n t = max (0 : ℝ) (min (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
      (4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)) := by
  rw [tangZhangBump]

/-- `tangZhangBump n` is continuous on `ℝ` for every `n : ℕ`. -/
theorem continuous_tangZhangBump (n : ℕ) : Continuous (tangZhangBump n) := by
  unfold tangZhangBump
  fun_prop

private lemma tangZhangBump_nonneg (n : ℕ) (t : ℝ) : 0 ≤ tangZhangBump n t :=
  le_max_left _ _

private lemma tangZhangBump_le {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    tangZhangBump n t ≤ 2 / ((n : ℝ) - 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hmid : min (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
      (4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t) ≤ 2 / ((n : ℝ) - 2) := by
    have h1 := min_le_left (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
      (4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
    have h2 := min_le_right (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
      (4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t)
    have h4 : 4 / ((n : ℝ) - 2) = 2 * (2 / ((n : ℝ) - 2)) := by ring
    linarith
  exact max_le (div_nonneg (by norm_num) hn2.le) hmid

private lemma tangZhangBump_eq_left {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4 - 1 / (2 * (n : ℝ))) :
    tangZhangBump n t = 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnn : 0 ≤ 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by positivity
  have hle : 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤
      4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by
    have h2 : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤ 4 / ((n : ℝ) - 2) := by
      have hmul : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤
          16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 4 - 1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left ht1 (by positivity)
      have heq : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 4 - 1 / (2 * (n : ℝ))) =
          4 / ((n : ℝ) - 2) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
        field_simp
        ring
      linarith
    have h16 : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t =
        2 * (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t) := by ring
    linarith
  rw [tangZhangBump, min_eq_left hle, max_eq_right hnn]

private lemma tangZhangBump_eq_right {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht1 : 1 / 4 - 1 / (2 * (n : ℝ)) ≤ t) (ht2 : t ≤ 1 / 2 - 1 / (n : ℝ)) :
    tangZhangBump n t = 4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hle : 4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤
      8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by
    have hmul : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 4 - 1 / (2 * (n : ℝ))) ≤
        16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have heq : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 4 - 1 / (2 * (n : ℝ))) =
        4 / ((n : ℝ) - 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
      field_simp
      ring
    have h16 : 16 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t =
        2 * (8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t) := by ring
    linarith
  have hnn : 0 ≤ 4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t := by
    have hmul : 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤
        8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 2 - 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    have heq : 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 2 - 1 / (n : ℝ)) =
        4 / ((n : ℝ) - 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
      field_simp
      ring
    linarith
  rw [tangZhangBump, min_eq_right hle, max_eq_right hnn]

private lemma tangZhangBump_eq_zero {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht : 1 / 2 - 1 / (n : ℝ) ≤ t) : tangZhangBump n t = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnonpos : 4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t ≤ 0 := by
    have hmul : 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 2 - 1 / (n : ℝ)) ≤
        8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have heq : 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (1 / 2 - 1 / (n : ℝ)) =
        4 / ((n : ℝ) - 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
      field_simp
      ring
    linarith
  rw [tangZhangBump, max_eq_left (min_le_right _ _ |>.trans hnonpos)]

/-- Tang–Zhang's corrected minimizing sequence `u_n ∈ C(unitInterval, ℝ)`, obtained by adding an
antisymmetric pair of piecewise-linear bumps `tangZhangBump n x - tangZhangBump n (1 - x)` to
`dacorognaCandidateSeq n`. For `n ≥ 3`, it is piecewise affine across the five subintervals
determined by `1/4 - 1/(2n)`, `1/2 - 1/n`, `1/2 + 1/n`, and `3/4 + 1/(2n)`. -/
noncomputable def tangZhangSeq (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun x ↦ dacorognaCandidateSeq n x + tangZhangBump n x - tangZhangBump n (1 - x),
    (dacorognaCandidateSeq n).continuous.add ((continuous_tangZhangBump n).comp
      continuous_subtype_val) |>.sub ((continuous_tangZhangBump n).comp
      (continuous_const.sub continuous_subtype_val))⟩

/-- Definitional unfolding of `tangZhangSeq n`. -/
theorem tangZhangSeq_def (n : ℕ) :
    tangZhangSeq n = ⟨fun x ↦ dacorognaCandidateSeq n x + tangZhangBump n x -
      tangZhangBump n (1 - x), (dacorognaCandidateSeq n).continuous.add
      ((continuous_tangZhangBump n).comp continuous_subtype_val) |>.sub
      ((continuous_tangZhangBump n).comp (continuous_const.sub continuous_subtype_val))⟩ := by
  rw [tangZhangSeq]

@[simp, grind =]
theorem tangZhangSeq_apply (n : ℕ) (x : unitInterval) :
    tangZhangSeq n x = dacorognaCandidateSeq n x + tangZhangBump n x - tangZhangBump n (1 - x) := by
  rw [tangZhangSeq]
  rfl

/-- Symmetry `u_n(1 - x) = -u_n(x)` of Tang–Zhang's sequence. -/
theorem tangZhangSeq_symm (n : ℕ) (x : unitInterval) :
    tangZhangSeq n (unitInterval.symm x) = -tangZhangSeq n x := by
  rw [tangZhangSeq_apply, tangZhangSeq_apply, dacorognaCandidateSeq_symm,
    unitInterval.coe_symm_eq, sub_sub_cancel]
  ring

/-- First piece of `tangZhangSeq n` (`n ≥ 3`): on `[0, 1/4 - 1/(2n)]`,
`u_n(x) = 1 + 8n / (n - 2)^2 * x`. -/
theorem tangZhangSeq_piece_one {n : ℕ} (hn : 3 ≤ n) {x : unitInterval}
    (hx : (x : ℝ) ≤ 1 / 4 - 1 / (2 * (n : ℝ))) :
    tangZhangSeq n x = 1 + 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (x : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_le_b : (x : ℝ) ≤ 1 / 2 - 1 / (n : ℝ) := by
    have h2 : 1 / 4 ≤ 1 / 2 - 1 / (2 * (n : ℝ)) := by
      have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith [show 1 / 2 - 1 / (n : ℝ) = (1 / 2 - 1 / (2 * (n : ℝ))) - 1 / (2 * (n : ℝ)) by ring]
  have h1x : 1 / 2 - 1 / (n : ℝ) ≤ 1 - (x : ℝ) := by
    have : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by ring
    linarith [hx, show 0 < 1 / (2 * (n : ℝ)) by positivity]
  rw [tangZhangSeq_apply, dacorognaCandidateSeq_eq_one (by omega) hx_le_b,
    tangZhangBump_eq_left hn x.2.1 hx, tangZhangBump_eq_zero hn h1x, sub_zero]

/-- Second piece of `tangZhangSeq n` (`n ≥ 3`): on `[1/4 - 1/(2n), 1/2 - 1/n]`,
`u_n(x) = 1 + 4/(n - 2) - 8n / (n - 2)^2 * x`. -/
theorem tangZhangSeq_piece_two {n : ℕ} (hn : 3 ≤ n) {x : unitInterval}
    (hx1 : 1 / 4 - 1 / (2 * (n : ℝ)) ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 1 / 2 - 1 / (n : ℝ)) :
    tangZhangSeq n x = 1 + 4 / ((n : ℝ) - 2) - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (x : ℝ) := by
  have h1x : 1 / 2 - 1 / (n : ℝ) ≤ 1 - (x : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (Nat.ofNat_le_cast.mpr hn)
    linarith [one_div_pos.mpr hn_pos]
  rw [tangZhangSeq_apply, dacorognaCandidateSeq_eq_one (by omega) hx2,
    tangZhangBump_eq_right hn hx1 hx2, tangZhangBump_eq_zero hn h1x, sub_zero]
  ring

/-- Third piece of `tangZhangSeq n` (`n ≥ 3`): on `[1/2 - 1/n, 1/2 + 1/n]`,
`u_n(x) = -n * x + n / 2`. -/
theorem tangZhangSeq_piece_three {n : ℕ} (hn : 3 ≤ n) {x : unitInterval}
    (hx1 : 1 / 2 - 1 / (n : ℝ) ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 1 / 2 + 1 / (n : ℝ)) :
    tangZhangSeq n x = -(n : ℝ) * (x : ℝ) + (n : ℝ) / 2 := by
  have h1x : 1 / 2 - 1 / (n : ℝ) ≤ 1 - (x : ℝ) := by linarith
  rw [tangZhangSeq_apply, dacorognaCandidateSeq_eq_linear (by omega) hx1 hx2,
    tangZhangBump_eq_zero hn hx1, tangZhangBump_eq_zero hn h1x, add_zero, sub_zero]

/-- Fourth piece of `tangZhangSeq n` (`n ≥ 3`): on `[1/2 + 1/n, 3/4 + 1/(2n)]`,
`u_n(x) = -1 + 4(n + 2) / (n - 2)^2 - 8n / (n - 2)^2 * x`. -/
theorem tangZhangSeq_piece_four {n : ℕ} (hn : 3 ≤ n) {x : unitInterval}
    (hx1 : 1 / 2 + 1 / (n : ℝ) ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 3 / 4 + 1 / (2 * (n : ℝ))) :
    tangZhangSeq n x =
      -1 + 4 * ((n : ℝ) + 2) / ((n : ℝ) - 2) ^ 2 - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (x : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hxb : 1 / 2 - 1 / (n : ℝ) ≤ (x : ℝ) := by
    linarith [one_div_nonneg.mpr hn_pos.le]
  have h1x_1 : 1 / 4 - 1 / (2 * (n : ℝ)) ≤ 1 - (x : ℝ) := by linarith
  have h1x_2 : 1 - (x : ℝ) ≤ 1 / 2 - 1 / (n : ℝ) := by linarith
  rw [tangZhangSeq_apply, dacorognaCandidateSeq_eq_neg_one (by omega) hx1,
    tangZhangBump_eq_zero hn hxb, tangZhangBump_eq_right hn h1x_1 h1x_2, add_zero]
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
  field_simp
  ring

/-- Fifth piece of `tangZhangSeq n` (`n ≥ 3`): on `[3/4 + 1/(2n), 1]`,
`u_n(x) = -1 - 8n / (n - 2)^2 + 8n / (n - 2)^2 * x`. -/
theorem tangZhangSeq_piece_five {n : ℕ} (hn : 3 ≤ n) {x : unitInterval}
    (hx : 3 / 4 + 1 / (2 * (n : ℝ)) ≤ (x : ℝ)) :
    tangZhangSeq n x =
      -1 - 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 + 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * (x : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n : 1 / 2 + 1 / (n : ℝ) ≤ (x : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by ring
    linarith
  have hxb : 1 / 2 - 1 / (n : ℝ) ≤ (x : ℝ) := by
    linarith [one_div_nonneg.mpr hn_pos.le]
  have h1x_0 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
  have h1x_a : 1 - (x : ℝ) ≤ 1 / 4 - 1 / (2 * (n : ℝ)) := by linarith
  rw [tangZhangSeq_apply, dacorognaCandidateSeq_eq_neg_one (by omega) h2n,
    tangZhangBump_eq_zero hn hxb, tangZhangBump_eq_left hn h1x_0 h1x_a, add_zero]
  ring

private lemma integral_affine_tang (m c a b : ℝ) :
    ∫ x in a..b, (m * x + c) = m * (b ^ 2 - a ^ 2) / 2 + c * (b - a) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- Integral of `tangZhangBump n` over `[0, 1/2]` equals `1 / (2n)` for `n ≥ 3`. -/
private lemma integral_zero_half_tangZhangBump {n : ℕ} (hn : 3 ≤ n) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), tangZhangBump n t = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
  let a : ℝ := 1 / 4 - 1 / (2 * (n : ℝ))
  let b : ℝ := 1 / 2 - 1 / (n : ℝ)
  have ha0 : 0 ≤ a := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [a]; linarith
  have hab : a ≤ b := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
      have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by ring
    dsimp [a, b]; linarith
  have hb_half : b ≤ 1 / 2 := by
    dsimp [b]; linarith [one_div_nonneg.mpr hn_pos.le]
  have hint : ∀ u v : ℝ, IntervalIntegrable (tangZhangBump n) volume u v :=
    fun u v ↦ (continuous_tangZhangBump n).intervalIntegrable u v
  have hsplit1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), tangZhangBump n t =
      (∫ t in (0 : ℝ)..a, tangZhangBump n t) +
        (∫ t in a..(1 / 2 : ℝ), tangZhangBump n t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a (1 / 2))).symm
  have hsplit2 : ∫ t in a..(1 / 2 : ℝ), tangZhangBump n t =
      (∫ t in a..b, tangZhangBump n t) + (∫ t in b..(1 / 2 : ℝ), tangZhangBump n t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b (1 / 2))).symm
  have hI1 : ∫ t in (0 : ℝ)..a, tangZhangBump n t = 1 / (4 * (n : ℝ)) := by
    have heq : EqOn (tangZhangBump n)
        (fun t : ℝ ↦ 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * t + 0) [[(0 : ℝ), a]] := fun t ht ↦ by
      rw [uIcc_of_le ha0] at ht
      dsimp only
      rw [tangZhangBump_eq_left hn ht.1 ht.2, add_zero]
    rw [intervalIntegral.integral_congr heq, integral_affine_tang]
    dsimp [a]
    field_simp
    ring
  have hI2 : ∫ t in a..b, tangZhangBump n t = 1 / (4 * (n : ℝ)) := by
    have heq : EqOn (tangZhangBump n)
        (fun t : ℝ ↦ -(8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2) * t + 4 / ((n : ℝ) - 2)) [[a, b]] :=
      fun t ht ↦ by
        rw [uIcc_of_le hab] at ht
        rw [tangZhangBump_eq_right hn ht.1 ht.2]
        ring
    rw [intervalIntegral.integral_congr heq, integral_affine_tang]
    dsimp [a, b]
    field_simp
    ring
  have hI3 : ∫ t in b..(1 / 2 : ℝ), tangZhangBump n t = 0 := by
    have heq : EqOn (tangZhangBump n) (fun _ ↦ (0 : ℝ)) [[b, (1 / 2 : ℝ)]] := fun t ht ↦ by
      rw [uIcc_of_le hb_half] at ht
      exact tangZhangBump_eq_zero hn ht.1
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_zero]
  rw [hsplit1, hsplit2, hI1, hI2, hI3]
  field_simp
  ring

/-- **Admissibility of Tang–Zhang's sequence**: for every `n ≥ 3`,
`∫_0^{1/2} u_n(t) dt - ∫_{1/2}^1 u_n(t) dt = 1`. -/
theorem dacorognaFunctional_tangZhangSeq {n : ℕ} (hn : 3 ≤ n) :
    dacorognaFunctional (tangZhangSeq n) = 1 := by
  rw [dacorognaFunctional_symm (tangZhangSeq_symm n)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpt : EqOn (fun t : ℝ ↦ tangZhangSeq n (Set.projIcc 0 1 zero_le_one t))
      (fun t : ℝ ↦ dacorognaCandidateSeq n (Set.projIcc 0 1 zero_le_one t) + tangZhangBump n t)
      [[(0 : ℝ), 1 / 2]] := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one htI, tangZhangSeq_apply]
    have h1t : 1 / 2 - 1 / (n : ℝ) ≤ 1 - t := by linarith [ht.2, one_div_nonneg.mpr hn_pos.le]
    rw [tangZhangBump_eq_zero hn h1t, sub_zero]
  have hdac_int : IntervalIntegrable
      (fun t : ℝ ↦ dacorognaCandidateSeq n (Set.projIcc 0 1 zero_le_one t)) volume 0 (1 / 2) :=
    ((dacorognaCandidateSeq n).continuous.comp continuous_projIcc).intervalIntegrable 0 (1 / 2)
  have hbump_int : IntervalIntegrable (tangZhangBump n) volume 0 (1 / 2) :=
    (continuous_tangZhangBump n).intervalIntegrable 0 (1 / 2)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hdac_int hbump_int,
    integral_zero_half_dacorognaCandidateSeq (by omega), integral_zero_half_tangZhangBump hn]
  ring

/-- For every `n ≥ 3`, `tangZhangSeq n ∈ dacorognaSet`. -/
theorem tangZhangSeq_mem_dacorognaSet {n : ℕ} (hn : 3 ≤ n) :
    tangZhangSeq n ∈ dacorognaSet :=
  mem_dacorognaSet_iff.mpr (dacorognaFunctional_tangZhangSeq hn)

/-- **Supremum norm of Tang–Zhang's sequence**: for every `n ≥ 3`,
`‖tangZhangSeq n‖ = 1 + 2 / (n - 2)`. -/
theorem norm_tangZhangSeq {n : ℕ} (hn : 3 ≤ n) :
    ‖tangZhangSeq n‖ = 1 + 2 / ((n : ℝ) - 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hupper : ‖tangZhangSeq n‖ ≤ 1 + 2 / ((n : ℝ) - 2) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, tangZhangSeq_apply]
    have hdac : |dacorognaCandidateSeq n x| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (dacorognaCandidateSeq n).norm_coe_le_norm x |>.trans
          (norm_dacorognaCandidateSeq_le_one n)
    have hdisj : tangZhangBump n x = 0 ∨ tangZhangBump n (1 - (x : ℝ)) = 0 := by
      have hb : 1 / 2 - 1 / (n : ℝ) ≤ 1 / 2 := by linarith [one_div_nonneg.mpr hn_pos.le]
      rcases le_total (x : ℝ) (1 / 2) with hx | hx
      · exact Or.inr (tangZhangBump_eq_zero hn (hb.trans (by linarith)))
      · exact Or.inl (tangZhangBump_eq_zero hn (hb.trans hx))
    rcases abs_le.mp hdac with ⟨hd1, hd2⟩
    rcases hdisj with h0 | h0
    · rw [h0, add_zero, sub_eq_add_neg, abs_le]
      have hb0 := tangZhangBump_nonneg n (1 - (x : ℝ))
      have hb1 := tangZhangBump_le hn (1 - (x : ℝ))
      constructor <;> linarith
    · rw [h0, sub_zero, abs_le]
      have hb0 := tangZhangBump_nonneg n (x : ℝ)
      have hb1 := tangZhangBump_le hn (x : ℝ)
      constructor <;> linarith
  have hlower : 1 + 2 / ((n : ℝ) - 2) ≤ ‖tangZhangSeq n‖ := by
    let a : ℝ := 1 / 4 - 1 / (2 * (n : ℝ))
    have ha_mem : a ∈ unitInterval := by
      have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have h16 : 1 / (2 * (n : ℝ)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hp : 0 < 1 / (2 * (n : ℝ)) := by positivity
      exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hval := tangZhangSeq_piece_one hn (x := ⟨a, ha_mem⟩) le_rfl
    have heq : 1 + 8 * (n : ℝ) / ((n : ℝ) - 2) ^ 2 * a = 1 + 2 / ((n : ℝ) - 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
      dsimp [a]
      field_simp
      ring
    have hnorm := (tangZhangSeq n).norm_coe_le_norm ⟨a, ha_mem⟩
    rw [Real.norm_eq_abs, hval, heq, abs_of_nonneg (by positivity)] at hnorm
    exact hnorm
  exact le_antisymm hupper hlower

/-- The norm sequence `‖tangZhangSeq n‖` converges to `1` as `n → ∞`. -/
theorem tendsto_norm_tangZhangSeq :
    Tendsto (fun n : ℕ ↦ ‖tangZhangSeq n‖) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2) hnat
  have hdiv : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  have hadd : Tendsto (fun n : ℕ ↦ 1 + 2 / ((n : ℝ) - 2)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  exact hadd.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ (norm_tangZhangSeq hn).symm)

end RevisedSequence

/-! ### Infimum evaluation, direct-method properties, and non-attainment -/

section Counterexample

/-- **Infimum identity on `dacorognaSet`**: `inf { ‖u‖ | u ∈ dacorognaSet } = 1`. -/
theorem sInf_norm_dacorognaSet_eq_one :
    sInf ((norm : C(unitInterval, ℝ) → ℝ) '' dacorognaSet) = 1 := by
  refine le_antisymm ?_ one_le_sInf_norm_dacorognaSet
  have hbdd : BddBelow ((norm : C(unitInterval, ℝ) → ℝ) '' dacorognaSet) :=
    ⟨1, fun _ ⟨_, hu, h⟩ ↦ h ▸ one_le_norm_of_mem_dacorognaSet hu⟩
  refine ge_of_tendsto tendsto_norm_tangZhangSeq ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact csInf_le hbdd ⟨tangZhangSeq n, tangZhangSeq_mem_dacorognaSet hn, rfl⟩

/-- Extended-real infimum identity
`⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal) = 1`. -/
theorem iInf_norm_dacorognaSet_eq_one :
    (⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal)) = 1 := by
  refine le_antisymm ?_ (le_iInf fun u ↦ EReal.coe_le_coe_iff.mpr
    (one_le_norm_of_mem_dacorognaSet u.2))
  have hlim : Tendsto (fun n : ℕ ↦ (‖tangZhangSeq n‖ : EReal)) atTop (𝓝 (1 : EReal)) := by
    simpa only [Function.comp_def, EReal.coe_one] using
      (continuous_coe_real_ereal.tendsto 1).comp tendsto_norm_tangZhangSeq
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact iInf_le (fun u : dacorognaSet ↦ (‖(u : C(unitInterval, ℝ))‖ : EReal))
    ⟨tangZhangSeq n, tangZhangSeq_mem_dacorognaSet hn⟩

/-- `dacorognaSet` is a convex subset of `C(unitInterval, ℝ)`. -/
theorem convex_dacorognaSet : Convex ℝ dacorognaSet := by
  intro u hu v hv a b _ _ hab
  rw [mem_dacorognaSet_iff] at hu hv ⊢
  rw [map_add, map_smul, map_smul, hu, hv, smul_eq_mul, smul_eq_mul]
  linarith

/-- `dacorognaSet` is norm-closed in `C(unitInterval, ℝ)`. -/
theorem isClosed_dacorognaSet : IsClosed dacorognaSet := by
  rw [dacorognaSet_def]
  exact isClosed_eq dacorognaFunctional.continuous continuous_const

/-- `dacorognaSet` is weakly closed in `C(unitInterval, ℝ)`. -/
theorem isWeakClosed_dacorognaSet : IsWeakClosed dacorognaSet := by
  rw [dacorognaSet_def]
  exact isWeakClosed_hyperplane dacorognaFunctional 1

/-- The restricted norm functional `u ↦ (‖u‖ : EReal)` is coercive on `dacorognaSet`. -/
theorem isCoerciveOn_norm_dacorognaSet :
    IsCoerciveOn (fun u : dacorognaSet ↦ (‖(u : C(unitInterval, ℝ))‖ : EReal)) :=
  isCoerciveOn_norm dacorognaSet

/-- The restricted norm functional `u ↦ (‖u‖ : EReal)` is weakly lower semicontinuous on
`dacorognaSet`. -/
theorem isWeakLowerSemicontinuous_norm_dacorognaSet :
    IsWeakLowerSemicontinuous
      (fun u : dacorognaSet ↦ (‖(u : C(unitInterval, ℝ))‖ : EReal)) :=
  isWeakLowerSemicontinuous_norm dacorognaSet

/-- The ambient space `C(unitInterval, ℝ)` is a complete (Banach) space that is not reflexive. -/
theorem completeSpace_and_not_surjective_continuousMap_unitInterval :
    CompleteSpace C(unitInterval, ℝ) ∧
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C(unitInterval, ℝ)) := by
  have : Infinite unitInterval := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  exact completeSpace_and_not_surjective_inclusionInDoubleDual_continuousMap

/-- The functional `u ↦ ‖u‖` attains no minimum on `dacorognaSet`. -/
theorem not_exists_isMinOn_dacorognaSet :
    ¬ ∃ u ∈ dacorognaSet, IsMinOn (norm : C(unitInterval, ℝ) → ℝ) dacorognaSet u := by
  rintro ⟨u, hu, hmin⟩
  have hle_inf : ‖u‖ ≤ sInf ((norm : C(unitInterval, ℝ) → ℝ) '' dacorognaSet) :=
    le_csInf (dacorognaSet_nonempty.image norm) fun _ ⟨v, hv, h⟩ ↦
      h ▸ isMinOn_iff.mp hmin v hv
  have hle : ‖u‖ ≤ 1 := by rwa [sInf_norm_dacorognaSet_eq_one] at hle_inf
  have hge : 1 ≤ ‖u‖ := one_le_norm_of_mem_dacorognaSet hu
  exact not_exists_mem_dacorognaSet_norm_eq_one ⟨u, hu, le_antisymm hle hge⟩

/-- No element `u₀ : dacorognaSet` attains the extended-real infimum
`⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal)`. -/
theorem not_exists_eq_iInf_norm_dacorognaSet :
    ¬ ∃ u₀ : dacorognaSet,
      (‖(u₀ : C(unitInterval, ℝ))‖ : EReal) =
        ⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal) := by
  rintro ⟨u₀, hu₀⟩
  rw [iInf_norm_dacorognaSet_eq_one, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hu₀
  exact not_exists_mem_dacorognaSet_norm_eq_one ⟨u₀.1, u₀.2, hu₀⟩

/-- No continuous function `u ∈ C(unitInterval, ℝ)` satisfies
`‖u‖ = ∫_0^1 |u(t)| dt = ∫_0^{1/2} u(t) dt - ∫_{1/2}^1 u(t) dt = 1`. -/
theorem not_exists_norm_eq_integral_abs_eq_one :
    ¬ ∃ u : C(unitInterval, ℝ),
      ‖u‖ = (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ∧
        (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) = dacorognaFunctional u ∧
        dacorognaFunctional u = 1 := by
  rintro ⟨u, h1, -, h3⟩
  exact not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one ⟨u, h1, h3⟩

/-- **Joint direct-method counterexample theorem**: on the Banach space `C(unitInterval, ℝ)` with
admissible set `dacorognaSet` and norm functional `u ↦ ‖u‖`, every hypothesis of the direct method
except reflexivity holds (`dacorognaSet` is nonempty, convex, norm-closed, and weakly closed; the
extended-real norm functional never takes `⊥`, is not identically `⊤`, is coercive, and is weakly
lower semicontinuous; `tangZhangSeq n ∈ dacorognaSet` has `‖tangZhangSeq n‖ = 1 + 2 / (n - 2) → 1`,
giving infimum `1`), yet `C(unitInterval, ℝ)` is not reflexive and no minimizer exists in
`dacorognaSet`. -/
theorem dacorogna_tang_zhang_counterexample :
    CompleteSpace C(unitInterval, ℝ) ∧
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C(unitInterval, ℝ)) ∧
      dacorognaSet.Nonempty ∧
      Convex ℝ dacorognaSet ∧
      IsClosed dacorognaSet ∧
      IsWeakClosed dacorognaSet ∧
      (∀ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal) ≠ ⊥) ∧
      (∃ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal) ≠ ⊤) ∧
      IsCoerciveOn (fun u : dacorognaSet ↦ (‖(u : C(unitInterval, ℝ))‖ : EReal)) ∧
      IsWeakLowerSemicontinuous
        (fun u : dacorognaSet ↦ (‖(u : C(unitInterval, ℝ))‖ : EReal)) ∧
      (∀ n : ℕ, 3 ≤ n →
        tangZhangSeq n ∈ dacorognaSet ∧ ‖tangZhangSeq n‖ = 1 + 2 / ((n : ℝ) - 2)) ∧
      Tendsto (fun n : ℕ ↦ ‖tangZhangSeq n‖) atTop (𝓝 1) ∧
      sInf ((norm : C(unitInterval, ℝ) → ℝ) '' dacorognaSet) = 1 ∧
      (⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal)) = 1 ∧
      (¬ ∃ u ∈ dacorognaSet, IsMinOn (norm : C(unitInterval, ℝ) → ℝ) dacorognaSet u) ∧
      ¬ ∃ u₀ : dacorognaSet,
        (‖(u₀ : C(unitInterval, ℝ))‖ : EReal) =
          ⨅ u : dacorognaSet, (‖(u : C(unitInterval, ℝ))‖ : EReal) :=
  ⟨completeSpace_and_not_surjective_continuousMap_unitInterval.1,
    completeSpace_and_not_surjective_continuousMap_unitInterval.2,
    dacorognaSet_nonempty,
    convex_dacorognaSet,
    isClosed_dacorognaSet,
    isWeakClosed_dacorognaSet,
    fun _ ↦ EReal.coe_ne_bot _,
    ⟨⟨dacorognaWitnessLinear, dacorognaWitnessLinear_mem_dacorognaSet⟩, EReal.coe_ne_top _⟩,
    isCoerciveOn_norm_dacorognaSet,
    isWeakLowerSemicontinuous_norm_dacorognaSet,
    fun _ hn ↦ ⟨tangZhangSeq_mem_dacorognaSet hn, norm_tangZhangSeq hn⟩,
    tendsto_norm_tangZhangSeq,
    sInf_norm_dacorognaSet_eq_one,
    iInf_norm_dacorognaSet_eq_one,
    not_exists_isMinOn_dacorognaSet,
    not_exists_eq_iInf_norm_dacorognaSet⟩

end Counterexample

end Papers.arxiv_1811_11511
