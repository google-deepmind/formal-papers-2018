module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.MakingChange
public import Papers.arxiv_1804_07396.SlidingSimulation

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Algorithm (Table 1), One-Shot Test, and Closed-Form Sequences

This module formalizes Table 1, the Magazine--Nemhauser--Trotter one-shot test, and five
closed-form sequences from Section 5 of David Eppstein, *"Making Change in 2048"*
(`arXiv:1804.07396`):

* Table 1 (`main.tex:344-356`): constant-space streaming generator (`streamTotalWhile`,
  `streamTotalStep`, `streamTotalGo`, `streamTotalPrefix`) and its correctness proof
  (`streamTotalPrefix_correct`).
* Magazine--Nemhauser--Trotter one-shot test (`main.tex:302-304`):
  `isGreedyOptimal_insert_oneShot` and `isTotallyGreedy_range_of_oneShot`.
* `A000079` (`powersOfTwo`, `main.tex:373-375`): `single_powersOfTwo`, `total_powersOfTwo`,
  `isTotallyGreedy_powersOfTwo`, and `powersOfTwo_literal_formula_counterexample` (off-by-one
  exponent typo `$2^{n-1}-1$` vs. `$2^n - 1$`).
* `A000045` (`fibSet`, `main.tex:368-370`): `single_fibSet`, `total_fibSet`,
  `isTotallyGreedy_fibSet`.
* `A000225` (`mersenneSet`, `main.tex:378-380`): `single_mersenneSet`, `total_mersenneSet`,
  `mersenne_one_shot_identity`, `isTotallyGreedy_mersenneSet`, and `a000325_not_greedyOptimal`.
* `A029744` (`threesSet`, `main.tex:394-395, 416`): `single_threesSet`, `total_threesSet`,
  `isTotallyGreedy_threesSet`, and `threesSet_literal_formula_counterexample` (off-by-one
  exponent typo `$(4^{n+1}-1)/3$` vs. `$(4^n - 1)/3$`).
* Fives (`fivesSet`, `main.tex:407`): `total_fivesSet`, `total_fivesSet_ge_two`.
-/

public section

namespace Papers.arxiv_1804_07396

/-! ### Monotonicity of `total` and basic gap helpers -/

/-- `Total(n, A)` is monotonically non-decreasing in `n`. -/
theorem total_mono {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) {m n : ℕ} (hmn : m ≤ n) :
    total m A ≤ total n A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, total_recurrence (m + k) h1 hpos]
    exact le_trans ih le_add_self

/-- If `y ∈ A` and `x < y`, then `gap A x ≤ y - x`. -/
theorem gap_le_of_lt_mem {A : Set ℕ} {x y : ℕ} (hy : y ∈ A) (hxy : x < y) :
    gap A x ≤ ((y - x : ℕ) : ℕ∞) := by
  have hne : ({z ∈ A | x < z} : Set ℕ).Nonempty := ⟨y, hy, hxy⟩
  classical
  let z₀ := Nat.find hne
  have hz₀_least : IsLeast {z ∈ A | x < z} z₀ :=
    ⟨Nat.find_spec hne, fun z hz ↦ Nat.find_min' hne hz⟩
  rw [gap_eq_of_isLeast hz₀_least]
  have hz₀y : z₀ ≤ y := Nat.find_min' hne ⟨hy, hxy⟩
  exact_mod_cast Nat.sub_le_sub_right hz₀y x

private theorem two_pow_strictMono : StrictMono (fun k : ℕ ↦ (2 : ℕ) ^ k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

private theorem three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have h2 : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    rw [h2]
    rcases ih with ⟨q, hq⟩
    exact ⟨4 * q + 1, by omega⟩

/-! ### Table 1 (`main.tex:344-356`): Constant-space streaming algorithm -/

/-- The inner `while tile > single + total` loop of Table 1 (`main.tex:349-351`): repeatedly
adds `s` to `tot` and emits the updated total while `0 < s` and `s + tot < tile`. -/
def streamTotalWhile (tile s tot : ℕ) : ℕ × List ℕ :=
  if 0 < s ∧ s + tot < tile then
    let tot' := tot + s
    let res := streamTotalWhile tile s tot'
    (res.1, tot' :: res.2)
  else
    (tot, [])
termination_by tile - tot
decreasing_by omega

/-- One iteration of the `for tile in A` loop of Table 1 (`main.tex:348-352`), returning the new
`(single, total)` state and the list of newly emitted values of `Total(n, A)`. -/
def streamTotalStep (s tot tile : ℕ) : (ℕ × ℕ) × List ℕ :=
  let res := streamTotalWhile tile s tot
  ((tile, res.1), res.2)

/-- Helper running the `for`-loop state machine of Table 1 (`main.tex:347-352`) from state
`(s, tot)` across a list `tiles`. -/
def streamTotalGo (s tot : ℕ) : List ℕ → List ℕ
  | [] => []
  | tile :: rest =>
    let step := streamTotalStep s tot tile
    step.2 ++ streamTotalGo step.1.1 step.1.2 rest

/-- Table 1 (`main.tex:346-352`): streaming generator computing the prefix of `Total(1, A),
Total(2, A), ...` determined by a sorted prefix `tiles` of `A`. -/
def streamTotalPrefix (tiles : List ℕ) : List ℕ :=
  streamTotalGo 1 0 tiles

theorem streamTotalWhile_eq (tile s tot : ℕ) :
    streamTotalWhile tile s tot =
      if 0 < s ∧ s + tot < tile then
        let tot' := tot + s
        let res := streamTotalWhile tile s tot'
        (res.1, tot' :: res.2)
      else (tot, []) := by
  rw [streamTotalWhile]

theorem streamTotalStep_eq (s tot tile : ℕ) :
    streamTotalStep s tot tile =
      ((tile, (streamTotalWhile tile s tot).1), (streamTotalWhile tile s tot).2) := by rfl

@[simp]
theorem streamTotalGo_nil (s tot : ℕ) : streamTotalGo s tot [] = [] := by rfl

@[simp]
theorem streamTotalGo_cons (s tot tile : ℕ) (rest : List ℕ) :
    streamTotalGo s tot (tile :: rest) =
      let step := streamTotalStep s tot tile
      step.2 ++ streamTotalGo step.1.1 step.1.2 rest := by rfl

theorem streamTotalPrefix_eq (tiles : List ℕ) :
    streamTotalPrefix tiles = streamTotalGo 1 0 tiles := by rfl

private theorem streamTotalWhile_spec {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    {s tile : ℕ} (hsA : s ∈ A) (hnext : IsLeast {z ∈ A | s < z} tile) :
    ∀ (tot k : ℕ),
      (tot : ℕ∞) = total k A →
      (∀ x ∈ A, x < s → gap A x ≤ (tot : ℕ∞)) →
      let res := streamTotalWhile tile s tot
      (res.1 : ℕ∞) = total (k + res.2.length) A ∧
      (∀ (i : ℕ) (hi : i < res.2.length), (res.2[i] : ℕ∞) = total (k + i + 1) A) ∧
      gap A s ≤ (res.1 : ℕ∞) := by
  intro tot
  induction hfuel : tile - tot using Nat.strong_induction_on generalizing tot with
  | ind fuel ih =>
    intro k htot hprev
    have hspos : 0 < s := hpos s hsA
    have hgap_s : gap A s = ((tile - s : ℕ) : ℕ∞) := gap_eq_of_isLeast hnext
    have hst : s < tile := hnext.1.2
    rw [streamTotalWhile]
    by_cases hcond : 0 < s ∧ s + tot < tile
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have htot_lt_gap : (tot : ℕ∞) < gap A s := by
        rw [hgap_s]
        exact_mod_cast (show tot < tile - s by omega)
      have hsing_k1 : single (k + 1) A = (s : ℕ∞) := by
        rw [single_recurrence k h1 hpos, ← htot]
        refine minGapExceeding_eq_of_isLeast ⟨⟨hsA, htot_lt_gap⟩, fun x hx ↦ ?_⟩
        by_contra hlt
        exact absurd hx.2 (not_lt_of_ge (hprev x hx.1 (Nat.lt_of_not_ge hlt)))
      have htot_k1 : ((tot + s : ℕ) : ℕ∞) = total (k + 1) A := by
        rw [total_recurrence k h1 hpos, hsing_k1, ← htot, Nat.cast_add, add_comm]
      have hprev' : ∀ x ∈ A, x < s → gap A x ≤ ((tot + s : ℕ) : ℕ∞) := fun x hxA hxs ↦
        le_trans (hprev x hxA hxs) (by exact_mod_cast Nat.le_add_right tot s)
      have hsub := ih (tile - (tot + s)) (by omega) (tot + s) rfl (k + 1) htot_k1 hprev'
      rcases hsub with ⟨hres1, hres_idx, hres_gap⟩
      refine ⟨?_, ?_, hres_gap⟩
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres1
      · intro i hi
        cases i with
        | zero => simpa using htot_k1
        | succ i =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres_idx i hi
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      simp only [List.length_nil, Nat.add_zero]
      refine ⟨htot, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
      rw [hgap_s]
      exact_mod_cast (show tile - s ≤ tot by omega)

private theorem streamTotalGo_spec {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    ∀ (tiles : List ℕ) (s tot k : ℕ),
      s ∈ A →
      (tot : ℕ∞) = total k A →
      (∀ x ∈ A, x < s → gap A x ≤ (tot : ℕ∞)) →
      (∀ hne : tiles ≠ [],
        (∀ x ∈ tiles, x ∈ A) ∧
        tiles.Pairwise (· < ·) ∧
        s < tiles.head hne ∧
        (∀ x ∈ A, s < x → x ≤ tiles.getLast hne → x ∈ tiles)) →
      ∀ (i : ℕ) (hi : i < (streamTotalGo s tot tiles).length),
        ((streamTotalGo s tot tiles)[i] : ℕ∞) = total (k + i + 1) A
  | [], _, _, _, _, _, _, _, i, hi => by simp [streamTotalGo] at hi
  | tile :: rest, s, tot, k, hsA, htot, hprev, hspec, i, hi => by
    have hne : tile :: rest ≠ [] := List.cons_ne_nil tile rest
    rcases hspec hne with ⟨hmem, hpw, hs_lt, hcomp⟩
    simp only [List.head_cons] at hs_lt
    have htileA : tile ∈ A := hmem tile (by simp)
    have htile_le_last : tile ≤ (tile :: rest).getLast hne := by
      cases rest with
      | nil => simp
      | cons t₂ r₂ =>
        have hrel := List.pairwise_cons.mp hpw
        have hmem_last : (tile :: t₂ :: r₂).getLast hne ∈ t₂ :: r₂ := by
          rw [List.getLast_cons (List.cons_ne_nil t₂ r₂)]
          exact List.getLast_mem (List.cons_ne_nil t₂ r₂)
        exact le_of_lt (hrel.1 _ hmem_last)
    have hnext : IsLeast {z ∈ A | s < z} tile := by
      refine ⟨⟨htileA, hs_lt⟩, fun z hz ↦ ?_⟩
      by_cases hzl : z ≤ (tile :: rest).getLast hne
      · have hzin := hcomp z hz.1 hz.2 hzl
        rcases List.mem_cons.mp hzin with rfl | hzr
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 z hzr)
      · omega
    have hwhile := streamTotalWhile_spec h1 hpos hsA hnext tot k htot hprev
    rcases hwhile with ⟨hres1, hres_idx, hres_gap⟩
    have hprev_next : ∀ x ∈ A, x < tile → gap A x ≤ ((streamTotalWhile tile s tot).1 : ℕ∞) := by
      intro x hxA hxt
      rcases lt_trichotomy x s with hxs | rfl | hsx
      · have hle_tot : (tot : ℕ∞) ≤ ((streamTotalWhile tile s tot).1 : ℕ∞) := by
          rw [htot, hres1]
          exact total_mono h1 hpos (Nat.le_add_right k _)
        exact le_trans (hprev x hxA hxs) hle_tot
      · exact hres_gap
      · exact absurd (hnext.2 ⟨hxA, hsx⟩) (not_le_of_gt hxt)
    have hspec_rest : ∀ hne' : rest ≠ [],
        (∀ x ∈ rest, x ∈ A) ∧
        rest.Pairwise (· < ·) ∧
        tile < rest.head hne' ∧
        (∀ x ∈ A, tile < x → x ≤ rest.getLast hne' → x ∈ rest) := by
      intro hne'
      have hpw' := List.pairwise_cons.mp hpw
      refine ⟨fun x hx ↦ hmem x (List.mem_cons_of_mem tile hx), hpw'.2,
        hpw'.1 _ (List.head_mem hne'), fun x hxA htx hxl ↦ ?_⟩
      have hlast_eq : (tile :: rest).getLast hne = rest.getLast hne' := List.getLast_cons hne'
      have hxin := hcomp x hxA (lt_trans hs_lt htx) (hlast_eq ▸ hxl)
      rcases List.mem_cons.mp hxin with rfl | hxr
      · exact absurd htx (lt_irrefl _)
      · exact hxr
    have hih := streamTotalGo_spec h1 hpos rest tile (streamTotalWhile tile s tot).1
      (k + (streamTotalWhile tile s tot).2.length) htileA hres1 hprev_next hspec_rest
    simp only [streamTotalGo, streamTotalStep] at hi ⊢
    by_cases hilt : i < (streamTotalWhile tile s tot).2.length
    · rw [List.getElem_append_left hilt]
      exact hres_idx i hilt
    · have hge : (streamTotalWhile tile s tot).2.length ≤ i := Nat.le_of_not_lt hilt
      rw [List.getElem_append_right hge]
      simp only [List.length_append] at hi
      have hi' : i - (streamTotalWhile tile s tot).2.length <
          (streamTotalGo tile (streamTotalWhile tile s tot).1 rest).length := by omega
      have hres := hih (i - (streamTotalWhile tile s tot).2.length) hi'
      have hidx : k + (streamTotalWhile tile s tot).2.length +
          (i - (streamTotalWhile tile s tot).2.length) + 1 = k + i + 1 := by omega
      rwa [hidx] at hres

/-- Correctness of the Table 1 streaming algorithm (`main.tex:344-356`): given any complete
strictly increasing prefix `tiles` of `A` starting with `1`, the `i`-th emitted element of
`streamTotalPrefix tiles` equals `Total(i + 1, A)`. -/
theorem streamTotalPrefix_correct {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    (tiles : List ℕ) (hne : tiles ≠ []) (hhead : tiles.head hne = 1)
    (hpw : tiles.Pairwise (· < ·))
    (hcomp : ∀ x : ℕ, x ∈ tiles ↔ x ∈ A ∧ x ≤ tiles.getLast hne) :
    ∀ (i : ℕ) (hi : i < (streamTotalPrefix tiles).length),
      (((streamTotalPrefix tiles)[i]) : ℕ∞) = total (i + 1) A := by
  cases tiles with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [List.head_cons] at hhead
    subst hhead
    have hstep1 : streamTotalPrefix (1 :: rest) = streamTotalGo 1 0 rest := by
      simp [streamTotalPrefix, streamTotalGo, streamTotalStep, streamTotalWhile]
    rw [hstep1]
    have hprev0 : ∀ x ∈ A, x < 1 → gap A x ≤ (0 : ℕ∞) := fun x hxA hx1 ↦ by
      have := hpos x hxA; omega
    have hspec_rest : ∀ hne' : rest ≠ [],
        (∀ x ∈ rest, x ∈ A) ∧
        rest.Pairwise (· < ·) ∧
        1 < rest.head hne' ∧
        (∀ x ∈ A, 1 < x → x ≤ rest.getLast hne' → x ∈ rest) := by
      intro hne'
      have hpw' := List.pairwise_cons.mp hpw
      refine ⟨fun x hx ↦ ((hcomp x).mp (List.mem_cons_of_mem 1 hx)).1, hpw'.2,
        hpw'.1 _ (List.head_mem hne'), fun x hxA hx1 hxl ↦ ?_⟩
      have hlast_eq : (1 :: rest).getLast hne = rest.getLast hne' := List.getLast_cons hne'
      have hxin := (hcomp x).mpr ⟨hxA, hlast_eq ▸ hxl⟩
      rcases List.mem_cons.mp hxin with rfl | hxr
      · omega
      · exact hxr
    intro i hi
    simpa using streamTotalGo_spec h1 hpos rest 1 0 0 h1 (by simp) hprev0 hspec_rest i hi

/-! ### Magazine--Nemhauser--Trotter one-shot test (`main.tex:302-304`) -/

private theorem le_list_sum_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp
    · have := ih ha'
      simp only [List.sum_cons]
      omega

private theorem greedyCount_sub_mul_max {C : Set ℕ} (h1 : 1 ∈ C) {y : ℕ}
    (hyC : y ∈ C) (hymax : ∀ w ∈ C, w ≤ y) :
    ∀ (q t : ℕ), q * y ≤ t →
      greedyCount C t = q + greedyCount C (t - q * y) := by
  intro q
  induction q with
  | zero => intro t _; simp
  | succ q ih =>
    intro t ht
    have hypos : 0 < y := by
      have := hymax 1 h1
      omega
    have htpos : 0 < t := by
      have : y ≤ (q + 1) * y := by nlinarith
      omega
    have hlc : largestCoin C t = y := largestCoin_eq_of_isGreatest
      ⟨⟨hyC, by nlinarith⟩, fun z hz ↦ hymax z hz.1⟩
    have hrem : q * y ≤ t - y := by
      have : (q + 1) * y = q * y + y := by ring
      omega
    rw [greedyCount_of_pos h1 htpos, hlc, ih (t - y) hrem]
    have hsub : t - y - q * y = t - (q + 1) * y := by
      rw [Nat.sub_sub, Nat.succ_mul, Nat.add_comm (q * y) y]
    rw [hsub]
    omega

/-- Magazine--Nemhauser--Trotter (1975) one-shot step (`main.tex:302-304`): if `C'` is
greedy-optimal with largest coin `y`, `x > y`, and `q * y - x` admits a `C'`-representation of
at most `q - 1` coins for some `q` with `(q - 1) * y < x ≤ q * y`, then `insert x C'` is
greedy-optimal. -/
theorem isGreedyOptimal_insert_oneShot {C' : Set ℕ} (h1 : 1 ∈ C') (hpos : ∀ w ∈ C', 0 < w)
    (hgo' : IsGreedyOptimal C') {y x q : ℕ} (hyC : y ∈ C') (hymax : ∀ w ∈ C', w ≤ y)
    (hyx : y < x) (hq1 : (q - 1) * y < x) (hq2 : x ≤ q * y)
    (hrep : ∃ l : List ℕ, (∀ c ∈ l, c ∈ C') ∧ l.sum = q * y - x ∧ l.length + 1 ≤ q) :
    IsGreedyOptimal (insert x C') := by
  rw [isGreedyOptimal_iff] at hgo' ⊢
  set C : Set ℕ := insert x C'
  have h1C : 1 ∈ C := Set.mem_insert_of_mem x h1
  have hxmax : ∀ w ∈ C, w ≤ x := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact le_rfl
    · exact le_of_lt (lt_of_le_of_lt (hymax w hw') hyx)
  have hlt_eq : ∀ u < x, greedyCoinList C u = greedyCoinList C' u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hux
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · simp
      · have hlc : largestCoin C u = largestCoin C' u := by
          have hgr := largestCoin_isGreatest h1 hupos
          refine largestCoin_eq_of_isGreatest
            ⟨⟨Set.mem_insert_of_mem x hgr.1.1, hgr.1.2⟩, fun z hz ↦ ?_⟩
          rcases Set.mem_insert_iff.mp hz.1 with rfl | hz'
          · exact absurd hz.2 (not_le_of_gt hux)
          · exact hgr.2 ⟨hz', hz.2⟩
        rw [greedyCoinList_of_pos h1C hupos, greedyCoinList_of_pos h1 hupos, hlc]
        congr 1
        have hpos' : 0 < largestCoin C' u := largestCoin_pos h1 hupos
        have hle' : largestCoin C' u ≤ u := largestCoin_le C' u
        exact ih (u - largestCoin C' u) (by omega) (by omega)
  have hlt_count : ∀ u < x, greedyCount C u = greedyCount C' u := fun u hux ↦ by
    rw [greedyCount_eq_length, greedyCount_eq_length, hlt_eq u hux]
  have hr_lt_y : q * y - x < y := by
    have hqpos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0
      simp at hq2
      have := hpos y hyC; omega
    have hmul : q * y = (q - 1) * y + y := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hr_count : greedyCount C' (q * y - x) + 1 ≤ q := by
    rcases hrep with ⟨l, hlmem, hlsum, hllen⟩
    have hopt := optimalCount_le_of_rep hlmem hlsum
    rw [hgo' (q * y - x)] at hopt
    have hle : greedyCount C' (q * y - x) ≤ l.length := by exact_mod_cast hopt
    omega
  have hmain : ∀ t : ℕ, ∀ l : List ℕ, (∀ c ∈ l, c ∈ C) → l.sum = t →
      greedyCount C t ≤ l.length := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro l hlmem hlsum
      by_cases htx : t < x
      · have hl' : ∀ c ∈ l, c ∈ C' := fun c hc ↦ by
          rcases Set.mem_insert_iff.mp (hlmem c hc) with rfl | hc'
          · have : c ≤ l.sum := le_list_sum_of_mem hc
            omega
          · exact hc'
        have hopt := optimalCount_le_of_rep hl' hlsum
        rw [hgo' t, ← hlt_count t htx] at hopt
        exact_mod_cast hopt
      · have hxt : x ≤ t := Nat.le_of_not_lt htx
        have hxpos : 0 < x := lt_trans (hpos y hyC) hyx
        have htpos : 0 < t := lt_of_lt_of_le hxpos hxt
        have hlc_t : largestCoin C t = x := largestCoin_eq_of_isGreatest
          ⟨⟨Set.mem_insert x C', hxt⟩, fun z hz ↦ hxmax z hz.1⟩
        have hgc_t : greedyCount C t = 1 + greedyCount C (t - x) := by
          rw [greedyCount_of_pos h1C htpos, hlc_t]
        by_cases hxin : x ∈ l
        · rcases List.append_of_mem hxin with ⟨l₁, l₂, rfl⟩
          have hl'_mem : ∀ c ∈ l₁ ++ l₂, c ∈ C := fun c hc ↦
            hlmem c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto)
          have hl'_sum : (l₁ ++ l₂).sum = t - x := by
            simp only [List.sum_append, List.sum_cons] at hlsum ⊢
            omega
          have hsub := ih (t - x) (by omega) (l₁ ++ l₂) hl'_mem hl'_sum
          simp only [List.length_append, List.length_cons] at hsub ⊢
          omega
        · have hl' : ∀ c ∈ l, c ∈ C' := fun c hc ↦ by
            rcases Set.mem_insert_iff.mp (hlmem c hc) with rfl | hc'
            · exact absurd hc hxin
            · exact hc'
          have hopt_t := optimalCount_le_of_rep hl' hlsum
          rw [hgo' t] at hopt_t
          have hgc'_le : greedyCount C' t ≤ l.length := by exact_mod_cast hopt_t
          by_cases hqy_le : q * y ≤ t
          · let l₁ := greedyCoinList C (q * y - x) ++ greedyCoinList C' (t - q * y)
            have hl₁_mem : ∀ c ∈ l₁, c ∈ C := by
              intro c hc
              rcases List.mem_append.mp hc with h1' | h2'
              · exact greedyCoinList_mem h1'
              · exact Set.mem_insert_of_mem x (greedyCoinList_mem h2')
            have hl₁_sum : l₁.sum = t - x := by
              simp only [l₁, List.sum_append, greedyCoinList_sum h1C, greedyCoinList_sum h1]
              omega
            have hsub := ih (t - x) (by omega) l₁ hl₁_mem hl₁_sum
            have hsplit := greedyCount_sub_mul_max h1 hyC hymax q t hqy_le
            have hl₁_len : l₁.length =
                greedyCount C (q * y - x) + greedyCount C' (t - q * y) := by
              simp [l₁, greedyCount_eq_length]
            rw [hlt_count (q * y - x) (lt_trans hr_lt_y hyx)] at hl₁_len
            omega
          · have ht_lt : t < q * y := Nat.lt_of_not_ge hqy_le
            have htx_lt : t - x < x := by omega
            rw [hlt_count (t - x) htx_lt] at hgc_t
            have hsplit := greedyCount_sub_mul_max h1 hyC hymax (q - 1) t (by omega)
            set s := t - (q - 1) * y
            set r := q * y - x
            have hsr : s + r = y + (t - x) := by
              have hqpos : 1 ≤ q := by
                by_contra h0
                have hq0 : q = 0 := by omega
                rw [hq0, zero_mul] at hq2
                omega
              have hmul : q * y = (q - 1) * y + y := by
                conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
              omega
            have hsr_pos : 0 < s + r := by have := hpos y hyC; omega
            have hlc_sr : largestCoin C' (s + r) = y := largestCoin_eq_of_isGreatest
              ⟨⟨hyC, by omega⟩, fun z hz ↦ hymax z hz.1⟩
            have hgc'_sr : greedyCount C' (s + r) = 1 + greedyCount C' (t - x) := by
              rw [greedyCount_of_pos h1 hsr_pos, hlc_sr, hsr, Nat.add_sub_cancel_left]
            let l_sr := greedyCoinList C' s ++ greedyCoinList C' r
            have hopt_sr := optimalCount_le_of_rep (A := C') (x := s + r) (l := l_sr)
              (fun c hc ↦ by
                rcases List.mem_append.mp hc with h1' | h2'
                · exact greedyCoinList_mem h1'
                · exact greedyCoinList_mem h2')
              (by simp [l_sr, greedyCoinList_sum h1])
            rw [hgo' (s + r), hgc'_sr] at hopt_sr
            have hle_sr : 1 + greedyCount C' (t - x) ≤ l_sr.length := by exact_mod_cast hopt_sr
            have hlen_sr : l_sr.length = greedyCount C' s + greedyCount C' r := by
              simp [l_sr, greedyCount_eq_length]
            omega
  intro t
  apply le_antisymm (optimalCount_le_greedyCount h1C t)
  rw [le_optimalCount_iff]
  intro l hl hsum
  exact_mod_cast hmain t l hl hsum

/-- Prefix-induction form of the Magazine--Nemhauser--Trotter one-shot test for any strictly
increasing sequence `f : ℕ → ℕ` with `f 0 = 1`: if every consecutive pair `(f m, f (m + 1))`
passes the one-shot test, then `Set.range f` is totally greedy (`main.tex:302-304`). -/
theorem isTotallyGreedy_range_of_oneShot {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 1)
    (hstep : ∀ m : ℕ, ∃ q : ℕ, (q - 1) * f m < f (m + 1) ∧ f (m + 1) ≤ q * f m ∧
      ∃ l : List ℕ, (∀ c ∈ l, ∃ k ≤ m, c = f k) ∧ l.sum = q * f m - f (m + 1) ∧
        l.length + 1 ≤ q) :
    IsTotallyGreedy (Set.range f) := by
  have hprefix : ∀ m : ℕ, IsGreedyOptimal {c | ∃ k ≤ m, c = f k} := by
    intro m
    induction m with
    | zero =>
      rw [isGreedyOptimal_iff]
      intro x
      have hset : ({c | ∃ k ≤ 0, c = f k} : Set ℕ) = {1} := by
        ext c
        simp only [Set.mem_ofPred_eq, Nat.le_zero, exists_eq_left, hf0, Set.mem_singleton_iff]
      rw [hset]
      have hgc1 : ∀ u : ℕ, greedyCount ({1} : Set ℕ) u = u := by
        intro u
        induction u with
        | zero => simp
        | succ u ih =>
          have hlc : largestCoin ({1} : Set ℕ) (u + 1) = 1 := largestCoin_eq_of_isGreatest
            ⟨⟨Set.mem_singleton 1, by omega⟩, fun z hz ↦ by
              rw [Set.mem_singleton_iff.mp hz.1]⟩
          rw [greedyCount_of_pos (Set.mem_singleton 1) (Nat.succ_pos u), hlc,
              show u + 1 - 1 = u by omega, ih]
          omega
      rw [hgc1 x]
      apply le_antisymm
      · simpa [List.length_replicate] using
          optimalCount_le_of_rep (A := {1}) (x := x) (l := List.replicate x 1)
            (fun c hc ↦ by simp [List.eq_of_mem_replicate hc]) (by simp)
      · rw [le_optimalCount_iff]
        intro l hl hsum
        have hlen : l.length = l.sum := by
          clear hsum
          induction l with
          | nil => simp
          | cons a t ih' =>
            have ha1 : a = 1 := Set.mem_singleton_iff.mp (hl a (by simp))
            have ht1 := ih' (fun c hc ↦ hl c (by simp [hc]))
            simp only [List.length_cons, List.sum_cons, ha1]
            omega
        rw [hlen, hsum]
    | succ m ih =>
      have hset_eq : ({c | ∃ k ≤ m + 1, c = f k} : Set ℕ) =
          insert (f (m + 1)) {c | ∃ k ≤ m, c = f k} := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨k, by omega, rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact ⟨m + 1, le_rfl, rfl⟩
          · exact ⟨k, by omega, rfl⟩
      rw [hset_eq]
      rcases hstep m with ⟨q, hq1, hq2, l, hlmem, hlsum, hllen⟩
      have h1m : (1 : ℕ) ∈ ({c | ∃ k ≤ m, c = f k} : Set ℕ) := ⟨0, Nat.zero_le m, hf0.symm⟩
      have hym : f m ∈ ({c | ∃ k ≤ m, c = f k} : Set ℕ) := ⟨m, le_rfl, rfl⟩
      refine isGreedyOptimal_insert_oneShot h1m ?_ ih hym ?_ (hf (Nat.lt_succ_self m)) hq1 hq2
        ⟨l, hlmem, hlsum, hllen⟩
      · rintro w ⟨k, _, rfl⟩
        have := hf.monotone (Nat.zero_le k)
        omega
      · rintro w ⟨k, hk, rfl⟩
        exact hf.monotone hk
  rw [isTotallyGreedy_iff]
  intro N hN
  have hex : ∃ m : ℕ, N < f m := ⟨N + 1, by
    have hge : ∀ k : ℕ, k + 1 ≤ f k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        have hlt : f k < f (k + 1) := hf (Nat.lt_succ_self k)
        omega
    have := hge (N + 1)
    omega⟩
  classical
  set m₁ := Nat.find hex
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    have hlt : N < f m₁ := Nat.find_spec hex
    rw [hm0, hf0] at hlt
    omega
  let m := m₁ - 1
  have hfm_le : f m ≤ N := by
    by_contra hgt
    have := Nat.find_min hex (show m < m₁ by omega)
    exact this (Nat.lt_of_not_ge hgt)
  have hfm1_gt : N < f (m + 1) := by
    have : m + 1 = m₁ := by omega
    rw [this]
    exact Nat.find_spec hex
  have hset : {c ∈ Set.range f | c ≤ N} = {c | ∃ k ≤ m, c = f k} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨k, rfl⟩, hkN⟩
      refine ⟨k, ?_, rfl⟩
      by_contra hgt
      have hle := hf.monotone (show m + 1 ≤ k by omega)
      omega
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, le_trans (hf.monotone hk) hfm_le⟩
  rw [hset]
  exact hprefix m

/-! ### Generic `StrictMono` range gap helpers -/

theorem nextElem_range_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    nextElem (Set.range f) (f k) = (f (k + 1) : ℕ∞) := by
  refine nextElem_eq_of_isLeast ⟨⟨⟨k + 1, rfl⟩, hf (Nat.lt_succ_self k)⟩, ?_⟩
  rintro z ⟨⟨j, rfl⟩, hkj⟩
  exact hf.monotone (Nat.succ_le_of_lt (hf.lt_iff_lt.mp hkj))

theorem gap_range_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    gap (Set.range f) (f k) = ((f (k + 1) - f k : ℕ) : ℕ∞) := by
  refine gap_eq_of_isLeast ⟨⟨⟨k + 1, rfl⟩, hf (Nat.lt_succ_self k)⟩, ?_⟩
  rintro z ⟨⟨j, rfl⟩, hkj⟩
  exact hf.monotone (Nat.succ_le_of_lt (hf.lt_iff_lt.mp hkj))

theorem minGapExceeding_range_strictMono {f : ℕ → ℕ} (hf : StrictMono f) {t k : ℕ}
    (hgt : t < f (k + 1) - f k) (hprev : ∀ j < k, f (j + 1) - f j ≤ t) :
    minGapExceeding (Set.range f) (t : ℕ∞) = (f k : ℕ∞) := by
  refine minGapExceeding_eq_of_isLeast ⟨⟨⟨k, rfl⟩, ?_⟩, ?_⟩
  · rw [gap_range_strictMono hf k]
    exact_mod_cast hgt
  · rintro z ⟨⟨j, rfl⟩, hgap⟩
    rw [gap_range_strictMono hf j] at hgap
    have hgj : t < f (j + 1) - f j := by exact_mod_cast hgap
    have hkj : k ≤ j := by
      by_contra hlt
      exact absurd hgj (not_lt_of_ge (hprev j (Nat.lt_of_not_ge hlt)))
    exact hf.monotone hkj

/-! ### `A000079`: Powers of two (`main.tex:373-375`) -/

theorem powersOfTwo_eq_range : powersOfTwo = Set.range (fun k : ℕ ↦ 2 ^ k) := by
  ext x
  rw [mem_powersOfTwo]
  simp [eq_comm]

theorem one_mem_powersOfTwo : 1 ∈ powersOfTwo :=
  mem_powersOfTwo.mpr ⟨0, by simp⟩

theorem powersOfTwo_pos : ∀ w ∈ powersOfTwo, 0 < w := by
  intro w hw
  rcases mem_powersOfTwo.mp hw with ⟨k, rfl⟩
  positivity

/-- Total-value formula for `A000079` (powers of two, `main.tex:373-375`):
`Total(n, powersOfTwo) = 2 ^ n - 1` (`1, 3, 7, 15, ...` for `n = 1, 2, 3, 4`). -/
theorem total_powersOfTwo (n : ℕ) : total n powersOfTwo = ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_recurrence n one_mem_powersOfTwo powersOfTwo_pos,
        single_recurrence n one_mem_powersOfTwo powersOfTwo_pos, ih, powersOfTwo_eq_range]
    have hmin : minGapExceeding (Set.range (fun k : ℕ ↦ 2 ^ k)) ((2 ^ n - 1 : ℕ) : ℕ∞) =
        ((2 ^ n : ℕ) : ℕ∞) := by
      refine minGapExceeding_range_strictMono two_pow_strictMono ?_ ?_
      · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      · intro j hj
        have h2 : (2 : ℕ) ^ (j + 1) - 2 ^ j = 2 ^ j := by
          rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Nat.add_sub_cancel]
        have hle : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        rw [h2]
        omega
    rw [hmin, ← Nat.cast_add]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    congr 1
    omega

theorem single_powersOfTwo (n : ℕ) : single (n + 1) powersOfTwo = ((2 ^ n : ℕ) : ℕ∞) := by
  have htot := total_recurrence n one_mem_powersOfTwo powersOfTwo_pos
  rw [total_powersOfTwo (n + 1), total_powersOfTwo n] at htot
  cases hs : single (n + 1) powersOfTwo with
  | top =>
    rw [hs, top_add] at htot
    exact absurd htot.symm WithTop.top_ne_coe
  | coe s =>
    rw [hs, ← Nat.cast_add] at htot
    have heq : 2 ^ (n + 1) - 1 = s + (2 ^ n - 1) := Nat.cast_injective htot
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    exact_mod_cast (show s = 2 ^ n by omega)

/-- Powers of two (`A000079`) are totally greedy (`main.tex:304, 374`). -/
theorem isTotallyGreedy_powersOfTwo : IsTotallyGreedy powersOfTwo := by
  rw [powersOfTwo_eq_range]
  refine isTotallyGreedy_range_of_oneShot two_pow_strictMono (by simp) ?_
  intro m
  refine ⟨2, ?_, ?_, [], by simp, ?_, by simp⟩
  · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  · have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  · have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    simp [this]

/-- Counterexample to the literal formula `$2^{n-1}-1$` printed in Section 5 (`main.tex:375`) for
`A000079`: at `n = 1`, `Total(1, powersOfTwo) = 1`, whereas `2 ^ (1 - 1) - 1 = 0`. The intended
sequence `1, 3, 7, 15, ...` is `2 ^ n - 1` (`total_powersOfTwo`). -/
theorem powersOfTwo_literal_formula_counterexample :
    total 1 powersOfTwo = (1 : ℕ∞) ∧
    2 ^ (1 - 1) - 1 = 0 ∧
    total 1 powersOfTwo ≠ (((2 ^ (1 - 1) - 1 : ℕ) : ℕ∞)) := by
  have h1 : total 1 powersOfTwo = (1 : ℕ∞) := by simpa using total_powersOfTwo 1
  refine ⟨h1, rfl, ?_⟩
  rw [h1]
  decide

/-! ### `A000045`: Fibonacci numbers (`main.tex:368-370`) -/

/-- The `k`-th distinct positive Fibonacci number: `1, 2, 3, 5, 8, 13, ...` (`Nat.fib (k + 2)`). -/
def fibSeq (k : ℕ) : ℕ := Nat.fib (k + 2)

theorem fibSeq_strictMono : StrictMono fibSeq := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  simp only [fibSeq, Nat.fib_add_two]
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
  omega

theorem fibSet_eq_range : fibSet = Set.range fibSeq := by
  ext x
  rw [mem_fibSet]
  simp only [Set.mem_range, fibSeq]
  constructor
  · rintro ⟨hxpos, k, rfl⟩
    cases k with
    | zero => simp at hxpos
    | succ k =>
      cases k with
      | zero => exact ⟨0, by decide⟩
      | succ k => exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.fib_pos.mpr (by omega), k + 2, rfl⟩

theorem one_mem_fibSet : 1 ∈ fibSet :=
  mem_fibSet.mpr ⟨by omega, 2, by decide⟩

theorem fibSet_pos : ∀ w ∈ fibSet, 0 < w := fun _ hw ↦ (mem_fibSet.mp hw).1

/-- Total-value formula for `A000045` (Fibonacci numbers, `main.tex:368-370`):
`Total(n, fibSet) = Nat.fib (2 * n + 1) - 1` (`1, 4, 12, 33, 88, ...`, OEIS `A027941`). -/
theorem total_fibSet (n : ℕ) : total n fibSet = ((Nat.fib (2 * n + 1) - 1 : ℕ) : ℕ∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_recurrence n one_mem_fibSet fibSet_pos,
        single_recurrence n one_mem_fibSet fibSet_pos, ih, fibSet_eq_range]
    have hgap_eq : ∀ j : ℕ, fibSeq (j + 1) - fibSeq j = Nat.fib (j + 1) := by
      intro j
      simp only [fibSeq, Nat.fib_add_two]
      omega
    have hmin : minGapExceeding (Set.range fibSeq) ((Nat.fib (2 * n + 1) - 1 : ℕ) : ℕ∞) =
        ((fibSeq (2 * n) : ℕ) : ℕ∞) := by
      refine minGapExceeding_range_strictMono fibSeq_strictMono ?_ ?_
      · rw [hgap_eq]
        have hpos : 0 < Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
        omega
      · intro j hj
        rw [hgap_eq]
        have hle : Nat.fib (j + 1) ≤ Nat.fib (2 * n) := Nat.fib_mono (by omega)
        have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) := by
          cases n with
          | zero => omega
          | succ m =>
            have hrec : Nat.fib (2 * (m + 1) + 1) =
                Nat.fib (2 * m + 1) + Nat.fib (2 * (m + 1)) := by
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two,
                  show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
            have h2 : 0 < Nat.fib (2 * m + 1) := Nat.fib_pos.mpr (by omega)
            omega
        omega
    rw [hmin, ← Nat.cast_add]
    have hrec : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two]
    have hpos : 0 < Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
    simp only [fibSeq]
    congr 1
    omega

theorem single_fibSet (n : ℕ) : single (n + 1) fibSet = ((Nat.fib (2 * n + 2) : ℕ) : ℕ∞) := by
  have htot := total_recurrence n one_mem_fibSet fibSet_pos
  rw [total_fibSet (n + 1), total_fibSet n] at htot
  cases hs : single (n + 1) fibSet with
  | top =>
    rw [hs, top_add] at htot
    exact absurd htot.symm WithTop.top_ne_coe
  | coe s =>
    rw [hs, ← Nat.cast_add] at htot
    have heq : Nat.fib (2 * (n + 1) + 1) - 1 = s + (Nat.fib (2 * n + 1) - 1) :=
      Nat.cast_injective htot
    have hrec : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two]
    have hpos : 0 < Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast (show s = Nat.fib (2 * n + 2) by omega)

/-- Fibonacci numbers (`A000045`) are totally greedy (`main.tex:304, 369`). -/
theorem isTotallyGreedy_fibSet : IsTotallyGreedy fibSet := by
  rw [fibSet_eq_range]
  refine isTotallyGreedy_range_of_oneShot fibSeq_strictMono (by decide) ?_
  intro m
  cases m with
  | zero =>
    refine ⟨2, by decide, by decide, [], by simp, by decide, by simp⟩
  | succ m =>
    cases m with
    | zero =>
      refine ⟨2, by decide, by decide, [1], ?_, by decide, by simp⟩
      intro c hc; simp only [List.mem_singleton] at hc; exact ⟨0, by omega, by simp [fibSeq, hc]⟩
    | succ m =>
      have h1 : fibSeq (m + 2) = Nat.fib (m + 4) := rfl
      have h2 : fibSeq (m + 3) = Nat.fib (m + 5) := rfl
      have hrec1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      have hrec2 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
      have hpos1 : 0 < Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
      have hpos2 : 0 < Nat.fib (m + 3) := Nat.fib_pos.mpr (by omega)
      refine ⟨2, ?_, ?_, [fibSeq m], ?_, ?_, by simp⟩
      · rw [h1, h2]; omega
      · rw [h1, h2]; omega
      · intro c hc; simp only [List.mem_singleton] at hc; exact ⟨m, by omega, hc⟩
      · simp only [List.sum_cons, List.sum_nil, add_zero, fibSeq]
        rw [show m + 1 + 1 + 2 = m + 4 by omega, show m + 1 + 1 + 1 + 2 = m + 5 by omega]
        omega

/-! ### `A000225`: Mersenne numbers (`main.tex:378-380`) -/

/-- The `i`-th Mersenne number `M_i = 2 ^ (i + 1) - 1 = 1, 3, 7, 15, ...` (`A000225`). -/
def mersenneSeq (i : ℕ) : ℕ := 2 ^ (i + 1) - 1

/-- The set of Mersenne numbers `1, 3, 7, 15, ...` (OEIS `A000225`). -/
def mersenneSet : Set ℕ := Set.range mersenneSeq

theorem mersenneSeq_strictMono : StrictMono mersenneSeq := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  simp only [mersenneSeq]
  have h1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  omega

theorem one_mem_mersenneSet : 1 ∈ mersenneSet := ⟨0, by decide⟩

theorem mersenneSet_pos : ∀ w ∈ mersenneSet, 0 < w := by
  rintro w ⟨i, rfl⟩
  simp only [mersenneSeq]
  have : 2 ≤ 2 ^ (i + 1) := by
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    omega
  omega

/-- Identity used in the one-shot test for Mersenne numbers (`main.tex:380`):
`3 * M_i = M_{i+1} + 2 * M_{i-1}` for all `i ≥ 1`. -/
theorem mersenne_one_shot_identity (i : ℕ) :
    3 * mersenneSeq (i + 1) = mersenneSeq (i + 2) + 2 * mersenneSeq i := by
  simp only [mersenneSeq]
  have h0 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have h1 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  have h2 : 2 ^ (i + 3) = 4 * 2 ^ (i + 1) := by ring
  omega

/-- Mersenne numbers (`A000225`) are totally greedy (`main.tex:379-380`). -/
theorem isTotallyGreedy_mersenneSet : IsTotallyGreedy mersenneSet := by
  refine isTotallyGreedy_range_of_oneShot mersenneSeq_strictMono (by decide) ?_
  intro m
  cases m with
  | zero =>
    refine ⟨3, by decide, by decide, [], by simp, by decide, by simp⟩
  | succ m =>
    have hid := mersenne_one_shot_identity m
    have h0 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have h1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have h2 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
    refine ⟨3, ?_, ?_, [mersenneSeq m, mersenneSeq m], ?_, ?_, by simp⟩
    · simp only [mersenneSeq]; omega
    · simp only [mersenneSeq]; omega
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨m, by omega, rfl⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [show m + 1 + 1 = m + 2 by omega]
      omega

/-- Total-value formula for `A000225` (Mersenne numbers, `main.tex:378-380`):
`Total(n, mersenneSet) = 2 ^ n - n` for all `n ≥ 1` (`1, 2, 5, 12, 27, ...`, OEIS `A000325`). -/
theorem total_mersenneSet {n : ℕ} (hn : 1 ≤ n) :
    total n mersenneSet = ((2 ^ n - n : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    rw [total_recurrence 0 one_mem_mersenneSet mersenneSet_pos,
        single_recurrence 0 one_mem_mersenneSet mersenneSet_pos, total_zero, add_zero]
    have hmin : minGapExceeding (Set.range mersenneSeq) (0 : ℕ∞) = ((mersenneSeq 0 : ℕ) : ℕ∞) :=
      minGapExceeding_range_strictMono mersenneSeq_strictMono (by decide) (fun j hj ↦ by omega)
    simpa [mersenneSet, mersenneSeq] using hmin
  | succ m ih =>
    rw [total_recurrence (m + 1) one_mem_mersenneSet mersenneSet_pos,
        single_recurrence (m + 1) one_mem_mersenneSet mersenneSet_pos, ih]
    have hgap_eq : ∀ j : ℕ, mersenneSeq (j + 1) - mersenneSeq j = 2 ^ (j + 1) := by
      intro j
      simp only [mersenneSeq]
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      omega
    have hmin : minGapExceeding (Set.range mersenneSeq) ((2 ^ (m + 1) - (m + 1) : ℕ) : ℕ∞) =
        ((mersenneSeq m : ℕ) : ℕ∞) := by
      refine minGapExceeding_range_strictMono mersenneSeq_strictMono ?_ ?_
      · rw [hgap_eq]
        have hle : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        omega
      · intro j hj
        rw [hgap_eq]
        have hpow_le : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hdouble : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hlt : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
        omega
    change minGapExceeding (Set.range mersenneSeq) ((2 ^ (m + 1) - (m + 1) : ℕ) : ℕ∞) +
        ((2 ^ (m + 1) - (m + 1) : ℕ) : ℕ∞) = _
    rw [hmin, ← Nat.cast_add]
    simp only [mersenneSeq]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hle : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    congr 1
    omega

theorem single_mersenneSet_one : single 1 mersenneSet = 1 := by
  have htot := total_recurrence 0 one_mem_mersenneSet mersenneSet_pos
  rw [total_mersenneSet le_rfl, total_zero, add_zero] at htot
  simpa using htot.symm

theorem single_mersenneSet {n : ℕ} (hn : 2 ≤ n) :
    single n mersenneSet = ((2 ^ (n - 1) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htot := total_recurrence (m + 1) one_mem_mersenneSet mersenneSet_pos
  rw [total_mersenneSet (by omega), total_mersenneSet (by omega)] at htot
  cases hs : single (m + 2) mersenneSet with
  | top =>
    rw [hs, top_add] at htot
    exact absurd htot.symm WithTop.top_ne_coe
  | coe s =>
    rw [hs, ← Nat.cast_add] at htot
    have heq : 2 ^ (m + 2) - (m + 2) = s + (2 ^ (m + 1) - (m + 1)) := Nat.cast_injective htot
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hle : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    exact_mod_cast (show s = 2 ^ (m + 1) - 1 by omega)

/-- The sequence `A000325` (`2 ^ n - n` for `n ≥ 1`, i.e., `1, 2, 5, 12, 27, 58, ...`) is not
greedy-optimal and hence not totally greedy (`main.tex:380`): `3 * 12 = 36 = 27 + 5 + 2 + 2` uses
4 greedy coins, while `[12, 12, 12]` uses 3 coins. -/
theorem a000325_not_greedyOptimal :
    let A : Set ℕ := {x | ∃ n ≥ 1, x = 2 ^ n - n}
    greedyCoinList A 36 = [27, 5, 2, 2] ∧
    greedyCount A 36 = 4 ∧
    optimalCount A 36 ≤ 3 ∧
    ¬ IsGreedyOptimal A ∧
    ¬ IsTotallyGreedy A := by
  intro A
  have h1 : 1 ∈ A := ⟨1, le_rfl, by decide⟩
  have h2 : 2 ∈ A := ⟨2, by omega, by decide⟩
  have h5 : 5 ∈ A := ⟨3, by omega, by decide⟩
  have h12 : 12 ∈ A := ⟨4, by omega, by decide⟩
  have h27 : 27 ∈ A := ⟨5, by omega, by decide⟩
  have hbig : ∀ n ≥ 6, 58 ≤ 2 ^ n - n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => decide
    | succ k ih =>
      have hle : k + 6 ≤ 2 ^ (k + 6) := Nat.le_of_lt Nat.lt_two_pow_self
      have h2' : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by
        rw [show k + 1 + 6 = (k + 6) + 1 by omega]; ring
      omega
  have hsmall : ∀ z ∈ A, z ≤ 36 → z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 12 ∨ z = 27 := by
    rintro z ⟨n, hn, rfl⟩ hz36
    have hn6 : n < 6 := by
      by_contra hge
      have := hbig n (Nat.le_of_not_lt hge)
      omega
    interval_cases n <;> decide
  have hlc36 : largestCoin A 36 = 27 := largestCoin_eq_of_isGreatest
    ⟨⟨h27, by omega⟩, fun z hz ↦ by
      have := hsmall z hz.1 hz.2; omega⟩
  have hlc9 : largestCoin A 9 = 5 := largestCoin_eq_of_isGreatest
    ⟨⟨h5, by omega⟩, fun z hz ↦ by
      have := hsmall z hz.1 (by have := hz.2; omega); have := hz.2; omega⟩
  have hlc4 : largestCoin A 4 = 2 := largestCoin_eq_of_isGreatest
    ⟨⟨h2, by omega⟩, fun z hz ↦ by
      have := hsmall z hz.1 (by have := hz.2; omega); have := hz.2; omega⟩
  have hlc2 : largestCoin A 2 = 2 := largestCoin_eq_self h2
  have hlist : greedyCoinList A 36 = [27, 5, 2, 2] := by
    rw [greedyCoinList_of_pos h1 (by omega), hlc36,
        show 36 - 27 = 9 from rfl, greedyCoinList_of_pos h1 (by omega), hlc9,
        show 9 - 5 = 4 from rfl, greedyCoinList_of_pos h1 (by omega), hlc4,
        show 4 - 2 = 2 from rfl, greedyCoinList_of_pos h1 (by omega), hlc2,
        Nat.sub_self, greedyCoinList_zero]
  have hgc : greedyCount A 36 = 4 := by simp [greedyCount_eq_length, hlist]
  have hopt : optimalCount A 36 ≤ 3 :=
    optimalCount_le_of_rep (l := [12, 12, 12])
      (by intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> exact h12)
      (by decide)
  have hnot_go : ¬ IsGreedyOptimal A := by
    intro hgo
    rw [isGreedyOptimal_iff] at hgo
    have h36 := hgo 36
    rw [hgc] at h36
    rw [h36] at hopt
    have : 4 ≤ 3 := by exact_mod_cast hopt
    omega
  exact ⟨hlist, hgc, hopt, hnot_go, fun htg ↦ hnot_go (isGreedyOptimal_of_isTotallyGreedy htg)⟩

/-! ### `A029744`: Threes tile values (`main.tex:394-395, 416`) -/

/-- The `m`-th element of `A029744` (`1, 2, 3, 4, 6, 8, 12, 16, 24, ...`):
`0 ↦ 1`, `2k + 1 ↦ 2 ^ (k + 1)`, `2k + 2 ↦ 3 * 2 ^ k`. -/
def threesSeq : ℕ → ℕ
  | 0 => 1
  | m + 1 => if m % 2 = 0 then 2 ^ (m / 2 + 1) else 3 * 2 ^ (m / 2)

theorem threesSeq_even_succ (k : ℕ) : threesSeq (2 * k + 1) = 2 ^ (k + 1) := by
  simp [threesSeq]

theorem threesSeq_odd_succ (k : ℕ) : threesSeq (2 * k + 2) = 3 * 2 ^ k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [threesSeq, h1, h2]

theorem threesSeq_strictMono : StrictMono threesSeq := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  cases m with
  | zero => decide
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [threesSeq_even_succ, threesSeq_odd_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, threesSeq_odd_succ,
          show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega, threesSeq_even_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      omega

theorem threesSet_eq_range : threesSet = Set.range threesSeq := by
  ext x
  rw [mem_threesSet]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · cases k with
      | zero => exact ⟨0, by decide⟩
      | succ k => exact ⟨2 * k + 1, threesSeq_even_succ k⟩
    · exact ⟨2 * k + 2, threesSeq_odd_succ k⟩
  · rintro ⟨m, rfl⟩
    cases m with
    | zero => exact ⟨0, Or.inl (by decide)⟩
    | succ m =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · exact ⟨k + 1, Or.inl (threesSeq_even_succ k)⟩
      · exact ⟨k, Or.inr (threesSeq_odd_succ k)⟩

theorem one_mem_threesSet : 1 ∈ threesSet :=
  mem_threesSet.mpr ⟨0, Or.inl (by simp)⟩

theorem threesSet_pos : ∀ w ∈ threesSet, 0 < w := by
  intro w hw
  rcases mem_threesSet.mp hw with ⟨k, rfl | rfl⟩ <;> positivity

/-- Threes tile values (`A029744`) are totally greedy (`main.tex:395`). -/
theorem isTotallyGreedy_threesSet : IsTotallyGreedy threesSet := by
  rw [threesSet_eq_range]
  refine isTotallyGreedy_range_of_oneShot threesSeq_strictMono (by decide) ?_
  intro m
  cases m with
  | zero =>
    refine ⟨2, by decide, by decide, [], by simp, by decide, by simp⟩
  | succ m =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [threesSeq_even_succ, threesSeq_odd_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmem_pow : ∃ j ≤ 2 * k + 1, 2 ^ k = threesSeq j := by
        cases k with
        | zero => exact ⟨0, by omega, by decide⟩
        | succ k' => exact ⟨2 * k' + 1, by omega, (threesSeq_even_succ k').symm⟩
      refine ⟨2, by omega, by omega, [2 ^ k], ?_, ?_, by simp⟩
      · intro c hc; simp only [List.mem_singleton] at hc; rwa [hc]
      · simp; omega
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, threesSeq_odd_succ,
          show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega, threesSeq_even_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      refine ⟨2, by omega, by omega, [2 ^ (k + 1)], ?_, ?_, by simp⟩
      · intro c hc
        simp only [List.mem_singleton] at hc
        exact ⟨2 * k + 1, by omega, hc.trans (threesSeq_even_succ k).symm⟩
      · simp; omega

/-- Total-value formula for `A029744` (Threes, `main.tex:394-395`):
`Total(n, threesSet) = (4 ^ n - 1) / 3` (`1, 5, 21, 85, 341, ...`, OEIS `A002450`). -/
theorem total_threesSet (n : ℕ) : total n threesSet = (((4 ^ n - 1) / 3 : ℕ) : ℕ∞) := by
  have hgap_threes : ∀ j : ℕ, threesSeq (j + 1) - threesSeq j =
      if j = 0 then 1 else 2 ^ ((j - 1) / 2) := by
    intro j
    cases j with
    | zero => decide
    | succ j =>
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · rw [threesSeq_even_succ, threesSeq_odd_succ]
        have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show (2 * k + 1 - 1) / 2 = k by omega]
        omega
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, threesSeq_odd_succ,
            show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega, threesSeq_even_succ]
        have h1 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show (2 * k + 2 - 1) / 2 = k by omega]
        omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_recurrence n one_mem_threesSet threesSet_pos,
        single_recurrence n one_mem_threesSet threesSet_pos, ih, threesSet_eq_range]
    have hmin : minGapExceeding (Set.range threesSeq) (((4 ^ n - 1) / 3 : ℕ) : ℕ∞) =
        ((4 ^ n : ℕ) : ℕ∞) := by
      cases n with
      | zero =>
        simpa [threesSeq] using minGapExceeding_range_strictMono threesSeq_strictMono
          (t := 0) (k := 0) (by decide) (fun j hj ↦ by omega)
      | succ m =>
        have hk : threesSeq (4 * m + 3) = 4 ^ (m + 1) := by
          rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega, threesSeq_even_succ,
              show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
          rfl
        rw [← hk]
        refine minGapExceeding_range_strictMono threesSeq_strictMono ?_ ?_
        · rw [hgap_threes]
          have hdiv : (4 * m + 3 - 1) / 2 = 2 * m + 1 := by omega
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hdiv]
          have hpow : 2 * 2 ^ (2 * m + 1) = 4 ^ (m + 1) := by
            rw [show 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * (m + 1)) by ring, pow_mul]
            rfl
          have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ 4 (by omega)
          omega
        · intro j hj
          rw [hgap_threes]
          split_ifs with hj0
          · have h4 : 4 ≤ 4 ^ (m + 1) := by
              have : 1 ≤ 4 ^ m := Nat.one_le_pow _ 4 (by omega)
              have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
              omega
            omega
          · have hle : (j - 1) / 2 ≤ 2 * m := by omega
            have hpow_le : 2 ^ ((j - 1) / 2) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) hle
            have h2m : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; rfl
            have h4m : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
            have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow _ 4 (by omega)
            omega
    rw [hmin, ← Nat.cast_add]
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    rcases three_dvd_four_pow_sub_one n with ⟨q, hq⟩
    congr 1
    omega

theorem single_threesSet (n : ℕ) : single (n + 1) threesSet = ((4 ^ n : ℕ) : ℕ∞) := by
  have htot := total_recurrence n one_mem_threesSet threesSet_pos
  rw [total_threesSet (n + 1), total_threesSet n] at htot
  cases hs : single (n + 1) threesSet with
  | top =>
    rw [hs, top_add] at htot
    exact absurd htot.symm WithTop.top_ne_coe
  | coe s =>
    rw [hs, ← Nat.cast_add] at htot
    have heq : (4 ^ (n + 1) - 1) / 3 = s + (4 ^ n - 1) / 3 := Nat.cast_injective htot
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    rcases three_dvd_four_pow_sub_one n with ⟨q, hq⟩
    exact_mod_cast (show s = 4 ^ n by omega)

/-- Counterexample to the literal formula `$(4^{n+1}-1)/3$` printed in Section 5 (`main.tex:395`)
and Section 6 (`main.tex:416`) for `A029744` (Threes): at `n = 1`, `Total(1, threesSet) = 1`,
whereas `(4 ^ (1 + 1) - 1) / 3 = 5`. The intended sequence `1, 5, 21, 85, 341, ...` is
`(4 ^ n - 1) / 3` (`total_threesSet`). -/
theorem threesSet_literal_formula_counterexample :
    total 1 threesSet = (1 : ℕ∞) ∧
    (4 ^ (1 + 1) - 1) / 3 = 5 ∧
    total 1 threesSet ≠ ((((4 ^ (1 + 1) - 1) / 3 : ℕ) : ℕ∞)) := by
  have h1 : total 1 threesSet = (1 : ℕ∞) := by simpa using total_threesSet 1
  refine ⟨h1, rfl, ?_⟩
  rw [h1]
  decide

/-! ### Fives tile values (`main.tex:407`, OEIS `A052549`) -/

/-- The `m`-th element of the Fives tile set (`1, 2, 3, 5, 10, 20, 40, ...`). -/
def fivesSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | m + 3 => 5 * 2 ^ m

theorem fivesSeq_strictMono : StrictMono fivesSeq := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    simp only [fivesSeq]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

theorem fivesSet_eq_range : fivesSet = Set.range fivesSeq := by
  ext x
  rw [mem_fivesSet]
  simp only [Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨k + 3, rfl⟩
  · rintro ⟨m, rfl⟩
    match m with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | k + 3 => exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))

theorem one_mem_fivesSet : 1 ∈ fivesSet :=
  mem_fivesSet.mpr (Or.inl rfl)

theorem fivesSet_pos : ∀ w ∈ fivesSet, 0 < w := by
  intro w hw
  rcases mem_fivesSet.mp hw with rfl | rfl | rfl | ⟨k, rfl⟩ <;> positivity

/-- Total-value formula for Fives (`main.tex:407`, OEIS `A052549`):
`Total(n, fivesSet) = (5 * 2 ^ n) / 4 - 1` (`1, 4, 9, 19, 39, 79, ...`), which equals
`5 * 2 ^ (n - 2) - 1` for all `n ≥ 2`. -/
theorem total_fivesSet (n : ℕ) : total n fivesSet = (((5 * 2 ^ n) / 4 - 1 : ℕ) : ℕ∞) := by
  have hgap : ∀ j : ℕ, fivesSeq (j + 1) - fivesSeq j =
      match j with | 0 => 1 | 1 => 1 | 2 => 2 | k + 3 => 5 * 2 ^ k := by
    intro j
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      simp only [fivesSeq]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have h1 : total 1 fivesSet = (1 : ℕ∞) := by
    rw [total_recurrence 0 one_mem_fivesSet fivesSet_pos,
        single_recurrence 0 one_mem_fivesSet fivesSet_pos, total_zero, add_zero, fivesSet_eq_range]
    simpa [fivesSeq] using minGapExceeding_range_strictMono fivesSeq_strictMono (t := 0) (k := 0)
      (by decide) (fun j hj ↦ by omega)
  have h2 : total 2 fivesSet = (4 : ℕ∞) := by
    rw [total_recurrence 1 one_mem_fivesSet fivesSet_pos,
        single_recurrence 1 one_mem_fivesSet fivesSet_pos, h1, fivesSet_eq_range]
    have hmin : minGapExceeding (Set.range fivesSeq) (1 : ℕ∞) = ((fivesSeq 2 : ℕ) : ℕ∞) :=
      minGapExceeding_range_strictMono fivesSeq_strictMono (by decide) fun j hj ↦ by
        interval_cases j <;> decide
    rw [hmin]
    rfl
  match n with
  | 0 => simp
  | 1 => simpa using h1
  | 2 => simpa using h2
  | m + 3 =>
    have hge2 : ∀ k : ℕ, total (k + 2) fivesSet = ((5 * 2 ^ k - 1 : ℕ) : ℕ∞) := by
      intro k
      induction k with
      | zero => simpa using h2
      | succ k ih =>
        rw [total_recurrence (k + 2) one_mem_fivesSet fivesSet_pos,
            single_recurrence (k + 2) one_mem_fivesSet fivesSet_pos, ih, fivesSet_eq_range]
        have hmin : minGapExceeding (Set.range fivesSeq) ((5 * 2 ^ k - 1 : ℕ) : ℕ∞) =
            ((fivesSeq (k + 3) : ℕ) : ℕ∞) := by
          refine minGapExceeding_range_strictMono fivesSeq_strictMono ?_ ?_
          · rw [hgap]
            dsimp only
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          · intro j hj
            rw [hgap]
            match j with
            | 0 => dsimp only; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
            | 1 => dsimp only; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
            | 2 => dsimp only; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
            | r + 3 =>
              dsimp only
              have hrk : r ≤ k - 1 := by omega
              have hle : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hrk
              have hkpos : 1 ≤ k := by omega
              have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
              have h1' : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
              omega
        rw [hmin, ← Nat.cast_add]
        simp only [fivesSeq]
        have h1' : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2' : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        congr 1
        omega
    have heq := hge2 (m + 1)
    rw [heq]
    congr 1
    have hpow : 5 * 2 ^ (m + 3) = 4 * (5 * 2 ^ (m + 1)) := by ring
    rw [hpow, Nat.mul_div_right _ (by omega)]

theorem total_fivesSet_ge_two {n : ℕ} (hn : 2 ≤ n) :
    total n fivesSet = ((5 * 2 ^ (n - 2) - 1 : ℕ) : ℕ∞) := by
  rw [total_fivesSet n]
  congr 1
  have hpow : 5 * 2 ^ n = 4 * (5 * 2 ^ (n - 2)) := by
    have : 2 ^ n = 4 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    omega
  rw [hpow, Nat.mul_div_right _ (by omega)]

/-- Fives (`1, 2, 3, 5, 10, 20, ...`) is totally greedy (`main.tex:96`), hence greedy
change-making is optimal on Fives and all its prefixes. -/
theorem isTotallyGreedy_fivesSet : IsTotallyGreedy fivesSet := by
  rw [fivesSet_eq_range]
  refine isTotallyGreedy_range_of_oneShot fivesSeq_strictMono rfl ?_
  intro m
  match m with
  | 0 => exact ⟨2, by decide, by decide, [], by simp, by decide, by decide⟩
  | 1 =>
    refine ⟨2, by decide, by decide, [1], ?_, by decide, by decide⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    exact ⟨0, by omega, hc⟩
  | 2 =>
    refine ⟨2, by decide, by decide, [1], ?_, by decide, by decide⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    exact ⟨0, by omega, hc⟩
  | k + 3 =>
    refine ⟨2, ?_, ?_, [], by simp, ?_, by decide⟩
    · simp only [fivesSeq]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · simp only [fivesSeq]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · simp only [fivesSeq, List.sum_nil]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

end Papers.arxiv_1804_07396
