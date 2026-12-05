module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_1812_00954.PhaseMux
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Diagonal Trace Distance, Walker's Alias Table, and Quantum Comparator

This module provides the classical and quantum building blocks for Appendix A of Low, Kliuchnikov,
and Schaeffer (`arXiv:1812.00954`, `main.tex:409-439`, `eq:comparator`):

## Main definitions

* `roundWeights`: rounds nonnegative weights `a : Fin N → ℝ` to integer masses summing to
  `N * 2^b` with `L¹` error `≤ 2^{-b}`.
* `CompWires`, `comparatorCircuit`: `16(b + 1)`-T quantum comparator (`eq:comparator`).

## Main results

* `diagonal_traceNorm_eq`, `traceDistance_diagonal`: exact `L¹` formula for
  `Cslib.Quantum.traceDistance` on real-valued diagonal matrices.
* `spNatToBits_bitsToNat`: left-inverse identity `spNatToBits k (bitsToNat u) = u`.
* `roundWeights_spec`: exact sum and `L¹` error bound for `roundWeights`.
* `exists_alias_table`: Walker's alias table decomposition `a'_x = keep_x + ∑_{f(y)=x} (M-keep_y)`.
* `comparatorCircuit_tCount_le`, `comparatorCircuit_eval_ket`: T-count `≤ 16(b + 1)` and exact
  computational-basis action `|keep, j, 0⟩ ↦ |keep, j, [keep ≤ j]⟩`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Bit-encoding inverse and exact trace distance on diagonal matrices -/

/-- Left-inverse identity `spNatToBits k (bitsToNat u) = u`. -/
theorem spNatToBits_bitsToNat {k : ℕ} (u : Fin k → Bool) :
    spNatToBits k (bitsToNat u) = u := by
  have htb : ∀ m (w : Fin m → Bool) (j : Fin m), Nat.testBit (bitsToNat w) j.1 = w j := by
    intro m; induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro w j; rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
      have hrest : (∑ t : Fin m, if w t.succ then 2 ^ (t.succ : ℕ) else 0) =
          2 * bitsToNat (fun t : Fin m ↦ w t.succ) := by
        rw [bitsToNat_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
      rw [hrest]; refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases w 0 <;> simp
      · intro t; simp only [Fin.val_succ, Fin.val_zero, pow_zero, Nat.testBit_succ]
        have hdiv : ((if w 0 then 1 else 0) +
            2 * bitsToNat (fun s : Fin m ↦ w s.succ)) / 2 =
            bitsToNat (fun s : Fin m ↦ w s.succ) := by
          cases w 0 <;> simp [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        rw [hdiv]; exact ih _ t
  funext j; exact htb k u j

/-- Exact trace norm of a real-valued diagonal matrix: `‖diag(d)‖₁ = ∑ i, |d i|`. -/
theorem diagonal_traceNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).traceNorm = ∑ i : ι, |d i| := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hle : D.traceNorm ≤ ∑ i : ι, |d i| := by
    obtain ⟨U, hU, htr, _⟩ := Matrix.traceNorm_eq_max_re_trace D
    rw [← htr]
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hdiag_le : ∀ i : ι, ‖U i i‖ ≤ 1 := fun i ↦ by
      have hi : (Uᴴ * U) i i = 1 := by rw [hUU, Matrix.one_apply_eq]
      have hsum : ∑ j : ι, ‖U j i‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re hi
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
          Complex.one_re] at hre
        have hterm : ∀ j : ι, (star (U j i) * U j i).re = ‖U j i‖ ^ 2 := fun j ↦ by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      have hsq : ‖U i i‖ ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j ↦ ‖U j i‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (U i i)]
    have htrace : (Uᴴ * D).trace.re = ∑ i : ι, (U i i).re * d i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, D,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.re_sum, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [htrace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (U i i).re * d i ≤ |(U i i).re| * |d i| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |(U i i).re| ≤ 1 := le_trans (Complex.abs_re_le_norm (U i i)) (hdiag_le i)
    calc (U i i).re * d i ≤ |(U i i).re| * |d i| := h1
      _ ≤ 1 * |d i| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = |d i| := one_mul _
  have hge : ∑ i : ι, |d i| ≤ D.traceNorm := by
    let V : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ if 0 ≤ d i then (1 : ℂ) else -1)
    have hV : V ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      simp only [V, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases hdi : 0 ≤ d i <;> simp [hdi]
      · simp [hij]
    have htr := Matrix.re_trace_conjTranspose_mul_le_traceNorm D V hV
    have hcalc : (Vᴴ * D).trace.re = ∑ i : ι, |d i| := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, V, D,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    rwa [hcalc] at htr
  exact le_antisymm hle hge

/-- Exact trace distance between two real-valued diagonal matrices:
`traceDistance (diag p) (diag q) = (1 / 2) * ∑ i, |p i - q i|`. -/
theorem traceDistance_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    Cslib.Quantum.traceDistance (Matrix.diagonal (fun i ↦ (p i : ℂ)))
        (Matrix.diagonal (fun i ↦ (q i : ℂ))) =
      (1 / 2 : ℝ) * ∑ i : ι, |p i - q i| := by
  have hsub : Matrix.diagonal (fun i ↦ (p i : ℂ)) - Matrix.diagonal (fun i ↦ (q i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((p i - q i : ℝ) : ℂ)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [Cslib.Quantum.traceDistance, hsub, diagonal_traceNorm_eq]
  ring

/-! ### Integer weight rounding and Walker's alias table (`main.tex:423-427`) -/

/-- Rounds nonnegative weights `a : Fin N → ℝ` (with positive sum) to integer masses summing to
`N * 2^b` with total `L¹` error `≤ 2^{-b}`. -/
noncomputable def roundWeights {N : ℕ} (b : ℕ) (a : Fin N → ℝ) : Fin N → ℕ :=
  let S : ℝ := ∑ x : Fin N, a x
  let base : Fin N → ℕ := fun x ↦ Nat.floor ((a x / S) * ((N * 2 ^ b : ℕ) : ℝ))
  let R : ℕ := N * 2 ^ b - ∑ x : Fin N, base x
  fun x ↦ base x + if x.1 < R then 1 else 0

theorem roundWeights_spec {N : ℕ} (hN : 1 ≤ N) (b : ℕ) (a : Fin N → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hsum : 0 < ∑ x : Fin N, a x) :
    ∑ x : Fin N, roundWeights b a x = N * 2 ^ b ∧
    ∑ x : Fin N, |((roundWeights b a x : ℝ) / ((N * 2 ^ b : ℕ) : ℝ)) -
        a x / ∑ y : Fin N, a y| ≤ 1 / (2 : ℝ) ^ b := by
  set S : ℝ := ∑ x : Fin N, a x
  set M : ℕ := N * 2 ^ b
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set base : Fin N → ℕ := fun x ↦ Nat.floor ((a x / S) * (M : ℝ))
  have hp_nonneg : ∀ x, 0 ≤ (a x / S) * (M : ℝ) := fun x ↦
    mul_nonneg (div_nonneg (ha x) hsum.le) hMpos.le
  have hsum_p : ∑ x : Fin N, (a x / S) * (M : ℝ) = (M : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsum.ne', one_mul]
  have hsum_base_le : ∑ x : Fin N, base x ≤ M := by
    have hreal : ((∑ x : Fin N, base x : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [Nat.cast_sum, ← hsum_p]
      exact Finset.sum_le_sum fun x _ ↦ Nat.floor_le (hp_nonneg x)
    exact_mod_cast hreal
  have hsum_base_gt : M < (∑ x : Fin N, base x) + N := by
    have hreal : (M : ℝ) < ((∑ x : Fin N, base x + N : ℕ) : ℝ) := by
      rw [← hsum_p, Nat.cast_add, Nat.cast_sum]
      have hNcard : (N : ℝ) = ∑ _ : Fin N, (1 : ℝ) := by simp
      rw [hNcard, ← Finset.sum_add_distrib]
      have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun x _ ↦ Nat.lt_floor_add_one _
    exact_mod_cast hreal
  set R : ℕ := M - ∑ x : Fin N, base x
  have hR_lt : R < N := by omega
  have hsum_ind : ∑ x : Fin N, (if x.1 < R then (1 : ℕ) else 0) = R := by
    have hfilt : ∑ x : Fin N, (if x.1 < R then (1 : ℕ) else 0) =
        (Finset.univ.filter fun x : Fin N ↦ x.1 < R).card := by simp
    rw [hfilt]
    have hcard : (Finset.univ.filter fun x : Fin N ↦ x.1 < R).card =
        (Finset.univ : Finset (Fin R)).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 hR_lt⟩, by simp [i.2], Fin.ext rfl⟩)
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · change ∑ x : Fin N, (base x + if x.1 < R then 1 else 0) = M
    rw [Finset.sum_add_distrib, hsum_ind]
    omega
  · have hterm : ∀ x : Fin N,
        |((roundWeights b a x : ℝ) / (M : ℝ)) - a x / S| ≤ 1 / (M : ℝ) := fun x ↦ by
      have hfl : (base x : ℝ) ≤ (a x / S) * (M : ℝ) := Nat.floor_le (hp_nonneg x)
      have hlt : (a x / S) * (M : ℝ) < (base x : ℝ) + 1 := Nat.lt_floor_add_one _
      have habs : |(roundWeights b a x : ℝ) - (a x / S) * (M : ℝ)| ≤ 1 := by
        change |((base x + if x.1 < R then 1 else 0 : ℕ) : ℝ) - (a x / S) * (M : ℝ)| ≤ 1
        split_ifs
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
      have heq : (roundWeights b a x : ℝ) / (M : ℝ) - a x / S =
          ((roundWeights b a x : ℝ) - (a x / S) * (M : ℝ)) / (M : ℝ) := by
        field_simp [hMpos.ne']
      rw [heq, abs_div, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right habs hMpos.le
    calc ∑ x : Fin N, |((roundWeights b a x : ℝ) / (M : ℝ)) - a x / S|
        ≤ ∑ _ : Fin N, (1 / (M : ℝ)) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (N : ℝ) * (1 / (M : ℝ)) := by simp
      _ = 1 / (2 : ℝ) ^ b := by
          simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hNpos : (N : ℝ) ≠ 0 := by positivity
          field_simp [hNpos]

/-- **Walker's alias table decomposition (`main.tex:423`)**: for any `N`, `M : ℕ`, and integer
weights `a' : Fin N → ℕ` summing to `N * M`, there exist `keep : Fin N → ℕ` (`keep x ≤ M`) and
`alt : Fin N → Fin N` such that `a' x = keep x + ∑_{alt y = x} (M - keep y)` for all `x`. -/
theorem exists_alias_table {N : ℕ} (M : ℕ) (a' : Fin N → ℕ)
    (hsum : ∑ x : Fin N, a' x = N * M) :
    ∃ (keep : Fin N → ℕ) (alt : Fin N → Fin N),
      (∀ x, keep x ≤ M) ∧
      ∀ x, a' x = keep x + ∑ y : Fin N, if alt y = x then M - keep y else 0 := by
  have hgen : ∀ (k : ℕ) (S : Finset (Fin N)) (w : Fin N → ℕ),
      S.card = k → ∑ x ∈ S, w x = k * M →
      ∃ (keep : Fin N → ℕ) (alt : Fin N → Fin N),
        (∀ x ∈ S, keep x ≤ M) ∧ (∀ x ∈ S, alt x ∈ S) ∧
        ∀ x ∈ S, w x = keep x + ∑ y ∈ S, if alt y = x then M - keep y else 0 := by
    intro k
    induction k with
    | zero =>
      intro S w hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨fun _ ↦ 0, id, by simp, by simp, by simp⟩
    | succ k ih =>
      intro S w hcard hsumS
      by_cases hall : ∀ x ∈ S, w x = M
      · refine ⟨fun _ ↦ M, id, fun _ _ ↦ le_rfl, fun x hx ↦ hx, fun x hx ↦ ?_⟩
        simp [hall x hx]
      · push Not at hall
        obtain ⟨z, hzS, hzne⟩ := hall
        have hex_lt : ∃ u ∈ S, w u < M := by
          by_contra h
          push Not at h
          have hge : ∀ x ∈ S, M ≤ w x := h
          have hsum_gt : (k + 1) * M < ∑ x ∈ S, w x := by
            have hlt_z : M < w z := lt_of_le_of_ne (hge z hzS) (Ne.symm hzne)
            calc (k + 1) * M = ∑ _ ∈ S, M := by rw [Finset.sum_const, hcard, smul_eq_mul]
              _ < ∑ x ∈ S, w x := Finset.sum_lt_sum hge ⟨z, hzS, hlt_z⟩
          omega
        have hex_gt : ∃ v ∈ S, M < w v := by
          by_contra h
          push Not at h
          have hle : ∀ x ∈ S, w x ≤ M := h
          have hsum_lt : ∑ x ∈ S, w x < (k + 1) * M := by
            have hlt_z : w z < M := lt_of_le_of_ne (hle z hzS) hzne
            calc ∑ x ∈ S, w x < ∑ _ ∈ S, M := Finset.sum_lt_sum hle ⟨z, hzS, hlt_z⟩
              _ = (k + 1) * M := by rw [Finset.sum_const, hcard, smul_eq_mul]
          omega
        obtain ⟨u, huS, hu_lt⟩ := hex_lt
        obtain ⟨v, hvS, hv_gt⟩ := hex_gt
        have huv : u ≠ v := fun h ↦ by subst h; omega
        set S' : Finset (Fin N) := S.erase u
        have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem huS, hcard]; omega
        have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
        set w' : Fin N → ℕ := Function.update w v (w v - (M - w u))
        have hsumS' : ∑ x ∈ S', w' x = k * M := by
          have hsplit : ∑ x ∈ S', w' x = w' v + ∑ x ∈ S'.erase v, w' x :=
            (Finset.add_sum_erase S' w' hvS').symm
          have hrest : ∑ x ∈ S'.erase v, w' x = ∑ x ∈ S'.erase v, w x :=
            Finset.sum_congr rfl fun x hx ↦
              Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
          have hS_split : ∑ x ∈ S, w x = w u + (w v + ∑ x ∈ S'.erase v, w x) := by
            rw [← Finset.add_sum_erase S w huS, ← Finset.add_sum_erase S' w hvS']
          rw [hsplit, hrest]
          simp only [w', Function.update_self]
          have hmul : (k + 1) * M = k * M + M := by ring
          omega
        obtain ⟨keep', alt', hk', ha', hspec'⟩ := ih S' w' hS'_card hsumS'
        set keep : Fin N → ℕ := Function.update keep' u (w u)
        set alt : Fin N → Fin N := Function.update alt' u v
        refine ⟨keep, alt, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxu : x = u
          · subst hxu; simp only [keep, Function.update_self]; omega
          · simp only [keep, Function.update_of_ne hxu]
            exact hk' x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        · intro x hx
          by_cases hxu : x = u
          · subst hxu; simpa [alt] using hvS
          · simp only [alt, Function.update_of_ne hxu]
            exact Finset.erase_subset u S (ha' x (Finset.mem_erase.mpr ⟨hxu, hx⟩))
        · intro x hx
          have hsum_er : (∑ y ∈ S, if alt y = x then M - keep y else 0) =
              (if v = x then M - w u else 0) +
                ∑ y ∈ S', if alt' y = x then M - keep' y else 0 := by
            rw [← Finset.add_sum_erase S _ huS]
            congr 1
            · simp [alt, keep]
            · refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
              simp [alt, keep, Function.update_of_ne hyu]
          rw [hsum_er]
          by_cases hxu : x = u
          · rw [hxu]
            have h0 : ∑ y ∈ S', (if alt' y = u then M - keep' y else 0) = 0 :=
              Finset.sum_eq_zero fun y hy ↦ by
                have hne : alt' y ≠ u := fun heq ↦ by
                  have hmem := ha' y hy
                  rw [heq] at hmem
                  exact Finset.notMem_erase u S hmem
                simp [hne]
            simp [keep, h0, huv.symm]
          · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxu, hx⟩
            have hkx : keep x = keep' x := Function.update_of_ne hxu _ _
            have hsp := hspec' x hxS'
            rw [hkx]
            by_cases hxv : x = v
            · subst hxv
              simp only [↓reduceIte]
              simp only [w', Function.update_self] at hsp
              omega
            · have hvx : v ≠ x := fun h ↦ hxv h.symm
              simp only [hvx, ↓reduceIte, zero_add]
              simp only [w', Function.update_of_ne hxv] at hsp
              exact hsp
  obtain ⟨keep, alt, hk, _, hspec⟩ :=
    hgen N Finset.univ a' (by simp) hsum
  exact ⟨keep, alt, fun x ↦ hk x (Finset.mem_univ _), fun x ↦ hspec x (Finset.mem_univ _)⟩

/-! ### Quantum comparator via Cuccaro addition (`eq:comparator`, `main.tex:414-421`) -/

/-- Disjoint wire bundle for the `(b + 1)`-vs-`b`-bit quantum comparator (`eq:comparator`). -/
structure CompWires (m b : ℕ) where
  /-- `(b + 1)`-bit register holding `keep ∈ [0, 2^b]`. -/
  aReg : Fin (b + 1) → Fin m
  /-- Clean zero top bit padding `aReg` to `b + 2` bits. -/
  aTop : Fin m
  /-- `b`-bit register holding `j ∈ [0, 2^b - 1]`. -/
  jReg : Fin b → Fin m
  /-- Clean zero bit `b` of `yReg` (flipped to `1` during two's-complement comparison). -/
  jTop0 : Fin m
  /-- Clean zero overflow bit `b + 1` of `yReg`. -/
  jTop1 : Fin m
  /-- `b + 2` clean carry ancillas for `(b + 2)`-bit Cuccaro addition. -/
  carry : Fin (b + 2) → Fin m
  /-- Clean output flag wire set to `decide (keep ≤ j)`. -/
  flag : Fin m
  injA : Function.Injective aReg
  injJ : Function.Injective jReg
  injC : Function.Injective carry
  aTopNeA : ∀ i, aTop ≠ aReg i
  aTopNeJ : ∀ i, aTop ≠ jReg i
  aTopNeJ0 : aTop ≠ jTop0
  aTopNeJ1 : aTop ≠ jTop1
  aTopNeC : ∀ i, aTop ≠ carry i
  aTopNeF : aTop ≠ flag
  disjAJ : ∀ i j, aReg i ≠ jReg j
  jTop0NeA : ∀ i, jTop0 ≠ aReg i
  jTop0NeJ : ∀ i, jTop0 ≠ jReg i
  jTop0NeJ1 : jTop0 ≠ jTop1
  jTop0NeC : ∀ i, jTop0 ≠ carry i
  jTop0NeF : jTop0 ≠ flag
  jTop1NeA : ∀ i, jTop1 ≠ aReg i
  jTop1NeJ : ∀ i, jTop1 ≠ jReg i
  jTop1NeC : ∀ i, jTop1 ≠ carry i
  jTop1NeF : jTop1 ≠ flag
  disjAC : ∀ i j, aReg i ≠ carry j
  disjJC : ∀ i j, jReg i ≠ carry j
  flagNeA : ∀ i, flag ≠ aReg i
  flagNeJ : ∀ i, flag ≠ jReg i
  flagNeC : ∀ i, flag ≠ carry i

/-- `(b + 2)`-bit `AddWires` extracted from `CompWires m b`. -/
@[expose] def CompWires.addWires {m b : ℕ} (W : CompWires m b) : AddWires m (b + 2) where
  xReg := fun i ↦ if h : i.1 < b + 1 then W.aReg ⟨i.1, h⟩ else W.aTop
  yReg := fun i ↦
    if h1 : i.1 < b then W.jReg ⟨i.1, h1⟩
    else if i.1 = b then W.jTop0
    else W.jTop1
  carry := W.carry
  injX := fun i₁ i₂ h ↦ by
    dsimp only at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (W.injA h))
    · exact absurd h.symm (W.aTopNeA _)
    · exact absurd h (W.aTopNeA _)
    · exact Fin.ext (by omega)
  injY := fun i₁ i₂ h ↦ by
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · exact Fin.ext (by simpa using congrArg Fin.val (W.injJ h))
    · exact absurd h.symm (W.jTop0NeJ _)
    · exact absurd h.symm (W.jTop1NeJ _)
    · exact absurd h (W.jTop0NeJ _)
    · exact Fin.ext (by omega)
    · exact absurd h W.jTop0NeJ1
    · exact absurd h (W.jTop1NeJ _)
    · exact absurd h.symm W.jTop0NeJ1
    · exact Fin.ext (by omega)
  injC := W.injC
  disjXY := fun i₁ i₂ h ↦ by
    split_ifs at h
    · exact W.disjAJ _ _ h
    · exact W.jTop0NeA _ h.symm
    · exact W.jTop1NeA _ h.symm
    · exact W.aTopNeJ _ h
    · exact W.aTopNeJ0 h
    · exact W.aTopNeJ1 h
  disjXC := fun i₁ i₂ h ↦ by
    split_ifs at h
    · exact W.disjAC _ _ h
    · exact W.aTopNeC _ h
  disjYC := fun i₁ i₂ h ↦ by
    split_ifs at h
    · exact W.disjJC _ _ h
    · exact W.jTop0NeC _ h
    · exact W.jTop1NeC _ h

private def compFlipJ {m b : ℕ} (W : CompWires m b) : LayeredCircuit m :=
  (LayeredCircuit.appendList ((List.finRange b).map fun i ↦
    LayeredCircuit.single (CliffordTGate.x (W.jReg i)))).append
    (LayeredCircuit.single (CliffordTGate.x W.jTop0))

private theorem compFlipJ_tCount {m b : ℕ} (W : CompWires m b) :
    (compFlipJ W).tCount = 0 := by
  simp [compFlipJ, LayeredCircuit.tCount_append, LayeredCircuit.tCount_appendList,
    List.map_map, Function.comp_def, LayeredCircuit.tCount_single]

private theorem compFlipJ_eval_ket {m b : ℕ} (W : CompWires m b) (x : Fin m → Bool) :
    (compFlipJ W).eval (ket x) =
      ket (fun q ↦ if (∃ i : Fin b, W.jReg i = q) ∨ q = W.jTop0 then !(x q) else x q) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ b),
      (LayeredCircuit.appendList ((List.finRange k).map fun i ↦
        LayeredCircuit.single (CliffordTGate.x (W.jReg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)))).eval
          (ket x) =
        ket (fun q ↦ if ∃ i : Fin b, i.1 < k ∧ W.jReg i = q then !(x q) else x q) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, LayeredCircuit.eval_appendList,
        List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap : ((List.finRange k).map Fin.castSucc).map (fun i : Fin (k + 1) ↦
          LayeredCircuit.single (CliffordTGate.x (W.jReg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))) =
          (List.finRange k).map fun i : Fin k ↦
            LayeredCircuit.single (CliffordTGate.x
              (W.jReg ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap, ← LayeredCircuit.eval_appendList, ih (Nat.le_of_succ_le hk),
        LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
      congr 1; funext q
      simp only [Fin.val_last]
      by_cases hqk : q = W.jReg ⟨k, hk⟩
      · subst hqk
        rw [Function.update_self]
        have hn : ¬∃ i : Fin b, i.1 < k ∧ W.jReg i = W.jReg ⟨k, hk⟩ := by
          rintro ⟨i, hik, heq⟩; have := congrArg Fin.val (W.injJ heq); dsimp only at this; omega
        have hy : ∃ i : Fin b, i.1 ≤ k ∧ W.jReg i = W.jReg ⟨k, hk⟩ :=
          ⟨⟨k, hk⟩, le_rfl, rfl⟩
        simp [hn, hy]
      · rw [Function.update_of_ne hqk]
        have hiff : (∃ i : Fin b, i.1 < k ∧ W.jReg i = q) ↔
            (∃ i : Fin b, i.1 < k + 1 ∧ W.jReg i = q) := by
          constructor
          · rintro ⟨i, hik, rfl⟩; exact ⟨i, Nat.lt_succ_of_lt hik, rfl⟩
          · rintro ⟨i, hik, rfl⟩
            by_cases hlt : i.1 < k
            · exact ⟨i, hlt, rfl⟩
            · exact absurd (congrArg W.jReg (Fin.ext (by dsimp only; omega))) hqk
        rw [if_congr hiff rfl rfl]
  simp only [compFlipJ, LayeredCircuit.eval_append]
  have hfull := hpref b le_rfl
  have hmap_id : (List.finRange b).map (fun i : Fin b ↦
      LayeredCircuit.single (CliffordTGate.x (W.jReg ⟨i.1, i.2⟩))) =
      (List.finRange b).map (fun i : Fin b ↦ LayeredCircuit.single (CliffordTGate.x (W.jReg i))) :=
    rfl
  rw [← hmap_id, hfull, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
  congr 1; funext q
  by_cases hq0 : q = W.jTop0
  · subst hq0
    rw [Function.update_self]
    have hn : ∀ i : Fin b, W.jReg i ≠ W.jTop0 := fun i h ↦ W.jTop0NeJ i h.symm
    simp [hn]
  · rw [Function.update_of_ne hq0]
    have hiff : (∃ i : Fin b, i.1 < b ∧ W.jReg i = q) ↔
        ((∃ i : Fin b, W.jReg i = q) ∨ q = W.jTop0) := by
      simp [hq0, Fin.is_lt]
    rw [if_congr hiff rfl rfl]

/-- Quantum comparator circuit (`eq:comparator`, `main.tex:414-421`): computes
`flag := decide (keep ≤ j)` using two `(b + 2)`-bit Cuccaro adders (`≤ 16 * (b + 2)` T-gates) and
restores all registers except `flag` identically. -/
def comparatorCircuit {m b : ℕ} (W : CompWires m b) : LayeredCircuit m :=
  let addC := addCircuit W.addWires
  LayeredCircuit.appendList
    [compFlipJ W, addC,
     LayeredCircuit.single (CliffordTGate.cnot W.jTop1 W.flag W.jTop1NeF),
     LayeredCircuit.single (CliffordTGate.x W.flag),
     addC.dagger, compFlipJ W]

theorem comparatorCircuit_tCount_le {m b : ℕ} (W : CompWires m b) :
    (comparatorCircuit W).tCount ≤ 16 * (b + 2) := by
  simp only [comparatorCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, compFlipJ_tCount, LayeredCircuit.tCount_dagger,
    LayeredCircuit.tCount_single, CliffordTGate.isT_cnot, CliffordTGate.isT_x,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  have ha := addCircuit_tCount_le W.addWires
  omega

private theorem bitsToNat_not_add {b : ℕ} (u : Fin b → Bool) :
    bitsToNat (fun i : Fin b ↦ !(u i)) + bitsToNat u = 2 ^ b - 1 := by
  have hsum : ∀ k : ℕ, ∑ i : Fin k, (2 : ℕ) ^ i.1 = 2 ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  rw [bitsToNat_eq_sum, bitsToNat_eq_sum, ← Finset.sum_add_distrib, ← hsum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases u i <;> simp

private theorem bitsToNat_top_bit {k : ℕ} (v : Fin (k + 1) → Bool) :
    v (Fin.last k) = true ↔ 2 ^ k ≤ bitsToNat v := by
  rw [bitsToNat_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlow : (∑ i : Fin k, if v i.castSucc then 2 ^ i.1 else 0) < 2 ^ k :=
    bitsToNat_lt (fun i : Fin k ↦ v i.castSucc)
  cases hv : v (Fin.last k)
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, false_iff, not_le]; exact hlow
  · simp only [↓reduceIte, true_iff]; omega

theorem comparatorCircuit_eval_ket {m b : ℕ} (W : CompWires m b) (x : Fin m → Bool)
    (haTop : x W.aTop = false) (hjTop0 : x W.jTop0 = false) (hjTop1 : x W.jTop1 = false)
    (hcarry : ∀ i : Fin (b + 2), x (W.carry i) = false) (hflag : x W.flag = false)
    (ha_le : bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) ≤ 2 ^ b) :
    (comparatorCircuit W).eval (ket x) =
      ket (Function.update x W.flag
        (decide (bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) ≤
          bitsToNat (fun i : Fin b ↦ x (W.jReg i))))) := by
  set x1 : Fin m → Bool :=
    fun q ↦ if (∃ i : Fin b, W.jReg i = q) ∨ q = W.jTop0 then !(x q) else x q
  have hx1_carry : ∀ i : Fin (b + 2), x1 (W.addWires.carry i) = false := fun i ↦ by
    have h1 : ¬∃ j : Fin b, W.jReg j = W.carry i := fun ⟨j, h⟩ ↦ W.disjJC j i h
    have h2 : W.carry i ≠ W.jTop0 := fun h ↦ W.jTop0NeC i h.symm
    simp [x1, CompWires.addWires, h1, h2, hcarry i]
  set xv : Fin (b + 2) → Bool := fun i ↦ x1 (W.addWires.xReg i)
  set yv : Fin (b + 2) → Bool := fun i ↦ x1 (W.addWires.yReg i)
  set sumVec : Fin (b + 2) → Bool := fun i ↦ xv i ^^ yv i ^^ addCarry xv yv i.1
  set x2 : Fin m → Bool := fun q ↦
    if h : ∃ j : Fin (b + 2), W.addWires.yReg j = q then sumVec h.choose else x1 q
  -- Compute `bitsToNat xv` and `bitsToNat yv = 2^(b+1) - 1 - bitsToNat (x ∘ jReg)`.
  have hxv_nat : bitsToNat xv = bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) := by
    rw [bitsToNat_eq_sum, Fin.sum_univ_castSucc]
    have hlast : xv (Fin.last (b + 1)) = false := by
      have h1 : ¬∃ j : Fin b, W.jReg j = W.aTop := fun ⟨j, h⟩ ↦ W.aTopNeJ j h.symm
      simp [xv, x1, CompWires.addWires, h1, W.aTopNeJ0, haTop]
    rw [hlast]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bitsToNat_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ¬∃ j : Fin b, W.jReg j = W.aReg i := fun ⟨j, h⟩ ↦ W.disjAJ i j h.symm
    have h2 : W.aReg i ≠ W.jTop0 := fun h ↦ W.jTop0NeA i h.symm
    have hxvi : xv i.castSucc = x (W.aReg i) := by
      simp only [xv, x1, CompWires.addWires, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta,
        h1, h2, or_self, ↓reduceIte]
    simp only [hxvi, Fin.val_castSucc]
  have hyv_nat : bitsToNat yv = 2 ^ (b + 1) - 1 - bitsToNat (fun i : Fin b ↦ x (W.jReg i)) := by
    rw [bitsToNat_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast1 : yv (Fin.last (b + 1)) = false := by
      have h1 : ¬∃ j : Fin b, W.jReg j = W.jTop1 := fun ⟨j, h⟩ ↦ W.jTop1NeJ j h.symm
      simp [yv, x1, CompWires.addWires, h1, W.jTop0NeJ1.symm, hjTop1]
    have hlast0 : yv (Fin.last b).castSucc = true := by
      simp [yv, x1, CompWires.addWires, hjTop0]
    have hlow : (∑ i : Fin b, if yv i.castSucc.castSucc then 2 ^ i.1 else 0) =
        bitsToNat (fun i : Fin b ↦ !(x (W.jReg i))) := by
      rw [bitsToNat_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < b := i.2
      simp [yv, x1, CompWires.addWires, hi, show ∃ j : Fin b, W.jReg j = W.jReg i from ⟨i, rfl⟩]
    rw [hlast1, hlast0]; simp only [Fin.val_castSucc, Fin.val_last, Bool.false_eq_true, ↓reduceIte,
      add_zero, hlow]
    have hnot := bitsToNat_not_add (fun i : Fin b ↦ x (W.jReg i))
    have hjlt := bitsToNat_lt (fun i : Fin b ↦ x (W.jReg i))
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    omega
  have hsum_top : sumVec (Fin.last (b + 1)) = true ↔
      bitsToNat (fun i : Fin b ↦ x (W.jReg i)) <
        bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) := by
    rw [bitsToNat_top_bit, bitsToNat_add_carry, hxv_nat, hyv_nat]
    have hjlt := bitsToNat_lt (fun i : Fin b ↦ x (W.jReg i))
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have h4 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
    have hmod : (bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) +
        (2 ^ (b + 1) - 1 - bitsToNat (fun i : Fin b ↦ x (W.jReg i)))) % 2 ^ (b + 2) =
        bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) +
          (2 ^ (b + 1) - 1 - bitsToNat (fun i : Fin b ↦ x (W.jReg i))) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  have hflag_disj : ∀ j : Fin (b + 2), W.addWires.yReg j ≠ W.flag := fun j ↦ by
    dsimp only [CompWires.addWires]; split_ifs
    · exact (W.flagNeJ _).symm
    · exact W.jTop0NeF
    · exact W.jTop1NeF
  have hx2_jTop1 : x2 W.jTop1 = sumVec (Fin.last (b + 1)) := by
    have hex : ∃ j : Fin (b + 2), W.addWires.yReg j = W.jTop1 :=
      ⟨Fin.last (b + 1), by simp [CompWires.addWires]⟩
    have hch : hex.choose = Fin.last (b + 1) :=
      W.addWires.injY (hex.choose_spec.trans (by simp [CompWires.addWires]))
    simp only [x2, hex, ↓reduceDIte, hch]
  have hx2_flag : x2 W.flag = false := by
    have h1 : ¬∃ j : Fin (b + 2), W.addWires.yReg j = W.flag := fun ⟨j, h⟩ ↦ hflag_disj j h
    have h2 : ¬∃ i : Fin b, W.jReg i = W.flag := fun ⟨i, h⟩ ↦ W.flagNeJ i h.symm
    simp [x2, h1, x1, h2, W.jTop0NeF.symm, hflag]
  set fbit : Bool := decide (bitsToNat (fun i : Fin (b + 1) ↦ x (W.aReg i)) ≤
    bitsToNat (fun i : Fin b ↦ x (W.jReg i)))
  have hfbit_eq : (!(false ^^ sumVec (Fin.last (b + 1)))) = fbit := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_xor, Bool.not_eq_true', fbit, decide_eq_true_eq]
    rw [← Bool.not_eq_true, hsum_top]; omega
  have hadd_upd : (addCircuit W.addWires).eval (ket (Function.update x1 W.flag fbit)) =
      ket (Function.update x2 W.flag fbit) := by
    have hc_upd : ∀ i : Fin (b + 2), Function.update x1 W.flag fbit (W.addWires.carry i) = false :=
      fun i ↦ by
        change Function.update x1 W.flag fbit (W.carry i) = false
        rw [Function.update_of_ne (W.flagNeC i).symm]; exact hx1_carry i
    rw [addCircuit_eval_ket W.addWires _ hc_upd]
    congr 1; funext q
    by_cases hqf : q = W.flag
    · subst hqf
      have hn : ¬∃ j : Fin (b + 2), W.addWires.yReg j = W.flag := fun ⟨j, h⟩ ↦ hflag_disj j h
      simp [hn]
    · have hxu : (fun i : Fin (b + 2) ↦
          Function.update x1 W.flag fbit (W.addWires.xReg i)) = xv := by
        funext i
        have hne : W.addWires.xReg i ≠ W.flag := by
          dsimp only [CompWires.addWires]; split_ifs
          · exact (W.flagNeA _).symm
          · exact W.aTopNeF
        exact Function.update_of_ne hne _ _
      have hyu : (fun i : Fin (b + 2) ↦
          Function.update x1 W.flag fbit (W.addWires.yReg i)) = yv := by
        funext i; exact Function.update_of_ne (hflag_disj i) _ _
      simp only [Function.update_of_ne hqf, hxu, hyu, x2]
      split_ifs with h
      · simp only [sumVec, congrFun hxu h.choose, congrFun hyu h.choose]
      · rfl
  simp only [comparatorCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  rw [compFlipJ_eval_ket W x, addCircuit_eval_ket W.addWires x1 hx1_carry]
  change (compFlipJ W).eval ((addCircuit W.addWires).dagger.eval
    ((LayeredCircuit.single (CliffordTGate.x W.flag)).eval
      ((LayeredCircuit.single (CliffordTGate.cnot W.jTop1 W.flag W.jTop1NeF)).eval (ket x2)))) = _
  rw [LayeredCircuit.eval_single, LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket,
    CliffordTGate.eval_x_ket, Function.update_idem,
    Function.update_self, hx2_flag, hx2_jTop1, hfbit_eq, ← hadd_upd,
    LayeredCircuit.eval_dagger_eval, compFlipJ_eval_ket]
  congr 1; funext q
  by_cases hqf : q = W.flag
  · subst hqf
    have h1 : ¬∃ i : Fin b, W.jReg i = W.flag := fun ⟨i, h⟩ ↦ W.flagNeJ i h.symm
    simp [h1, W.jTop0NeF.symm]
  · rw [Function.update_of_ne hqf, Function.update_of_ne hqf]
    simp only [x1]; split_ifs <;> simp


end Papers.arxiv_1812_00954
