module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.SuccinctBitVectorDense
public import Papers.arxiv_1811_01248.PerfectHashing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Table 2-Level FKS Minimal Perfect Hash Structure for Sparse Bitvectors

This module constructs a reusable multi-table 2-level FKS minimal perfect hash structure
(`SingleMphfData`, `MultiMphfData`) backed by `encodeDense` bitvectors (`offBits`, `occBits`,
`hasPair`, `isHeavy`) and packed seed/value arrays (`smallSeeds`, `heavySeeds`, `deltaAll`),
supporting `O(1)` Word-RAM lookups (`mphfLookupExpr`) with `O(d log₂ L + d + m / L)` bits of
space. It powers both small and large colliding buckets uniformly in Regime 2 of Lemma 2
(`lemma:rrr`, `main.tex:171-174`).

## Main definitions

* `Papers.arxiv_1811_01248.listToFinBoolNE`: non-empty `Fin (max 1 bs.length) → Bool` bridge
  for encoding arbitrary `List Bool` arrays with `encodeDense`.
* `Papers.arxiv_1811_01248.callDense`: compositional Word-RAM call wrapper invoking
  `denseRankExpr`, `densePartialRankExpr`, or `denseSelectExpr`.
* `Papers.arxiv_1811_01248.MphfSpec`: specification of one key-value table over `[0, U)`.
* `Papers.arxiv_1811_01248.SingleMphfData`, `MultiMphfData`: 2-level FKS MPHF data for one
  table and concatenated multi-table collections.

## Main results

* `Papers.arxiv_1811_01248.encodeDense_aux_bitvec_le`: uniform `N + O(m (log L)² / √L) + O(1)`
  bit bound for any auxiliary `encodeDense` bitvector of length `1 ≤ N ≤ 16 * m`.
* `Papers.arxiv_1811_01248.exists_singleMphfData`: existence of a valid 2-level FKS MPHF table
  for any `MphfSpec U`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Nonempty `List Bool` bridge to `Fin N → Bool` -/

/-- Convert `bs : List Bool` into a nonempty `Fin (max 1 bs.length) → Bool` (padding `[]` with
a single `false` bit so `encodeDense` always receives `1 ≤ N`). -/
def listToFinBoolNE (bs : List Bool) : Fin (max 1 bs.length) → Bool :=
  fun i => bs.getD i.1 false

theorem listToFinBoolNE_apply {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    listToFinBoolNE bs ⟨i, lt_of_lt_of_le hi (le_max_right _ _)⟩ = bs[i] := by
  simp [listToFinBoolNE, List.getD_eq_getElem?_getD, hi]

theorem listToFinBoolNE_nil : listToFinBoolNE [] = fun _ => false := by
  funext i; simp [listToFinBoolNE]

private theorem count_true_eq_card_filter (bs : List Bool) (k : ℕ) (hk : k ≤ bs.length) :
    (bs.take k).count true =
      ((Finset.univ : Finset (Fin (max 1 bs.length))).filter fun i =>
        i.1 < k ∧ listToFinBoolNE bs i = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < bs.length := by omega
    have htake : bs.take (k + 1) = bs.take k ++ [bs[k]] := List.take_succ_eq_append_getElem hlt
    rw [htake, List.count_append, List.count_singleton]
    have hsplit : ((Finset.univ : Finset (Fin (max 1 bs.length))).filter fun i =>
          i.1 < k + 1 ∧ listToFinBoolNE bs i = true) =
        ((Finset.univ : Finset (Fin (max 1 bs.length))).filter fun i =>
          i.1 < k ∧ listToFinBoolNE bs i = true) ∪
        (if bs[k] = true then {⟨k, lt_of_lt_of_le hlt (le_max_right _ _)⟩} else ∅) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hb
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hi1, hi2⟩
          by_cases hkeq : i.1 = k
          · right; exact Fin.ext hkeq
          · left; exact ⟨by omega, hi2⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨Nat.lt_succ_self k, by rw [listToFinBoolNE_apply hlt]; exact hb⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hi1, hi2⟩
          refine ⟨?_, hi2⟩
          by_contra hge
          have hkeq : i.1 = k := by omega
          have heq : i = ⟨k, lt_of_lt_of_le hlt (le_max_right _ _)⟩ := Fin.ext hkeq
          rw [heq, listToFinBoolNE_apply hlt] at hi2
          exact hb hi2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hsplit]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin (max 1 bs.length))).filter fun i =>
          i.1 < k ∧ listToFinBoolNE bs i = true)
        (if bs[k] = true then {⟨k, lt_of_lt_of_le hlt (le_max_right _ _)⟩} else ∅) := by
      split_ifs with hb
      · rw [Finset.disjoint_singleton_right]; simp
      · exact Finset.disjoint_empty_right _
    rw [Finset.card_union_of_disjoint hdisj, ih (by omega)]
    cases hbk : bs[k] <;> simp

theorem popcount_listToFinBoolNE (bs : List Bool) :
    popcount (listToFinBoolNE bs) = bs.count true := by
  by_cases h0 : bs = []
  · subst h0; simp [popcount_eq_card_filter, listToFinBoolNE_nil]
  · have hpos : 1 ≤ bs.length := List.length_pos_iff.mpr h0
    have h := count_true_eq_card_filter bs bs.length le_rfl
    rw [List.take_length] at h
    rw [h, popcount_eq_card_filter]
    congr 1; ext i
    have hmax : max 1 bs.length = bs.length := max_eq_right hpos
    simp [i.2.trans_eq hmax]

theorem rank1_listToFinBoolNE (bs : List Bool) {i : ℕ} (hi : i < bs.length) :
    rank1 (listToFinBoolNE bs) i = (bs.take (i + 1)).count true := by
  rw [count_true_eq_card_filter bs (i + 1) hi, rank1_eq_card_filter]
  congr 1

theorem partialRankVal_listToFinBoolNE (bs : List Bool) {i : ℕ} (hi : i < bs.length) :
    partialRankVal (listToFinBoolNE bs) ⟨i, lt_of_lt_of_le hi (le_max_right _ _)⟩ =
      if bs[i] = true then (bs.take i).count true + 1 else 0 := by
  have hlt : i < max 1 bs.length := lt_of_lt_of_le hi (le_max_right _ _)
  have htake : (bs.take (i + 1)).count true =
      (bs.take i).count true + if bs[i] = true then 1 else 0 := by
    rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]
    cases h : bs[i] <;> simp
  split_ifs with hb
  · have hpr : partialRank1 (listToFinBoolNE bs) ⟨i, hlt⟩ =
        some ((bs.take i).count true + 1) := by
      rw [partialRank1_apply, listToFinBoolNE_apply hi, hb, rank1_listToFinBoolNE bs hi, htake]
      simp [hb]
    exact (((partialRankVal_eq_iff (listToFinBoolNE bs) ⟨i, hlt⟩ _).1).mp hpr).2
  · have hbf : listToFinBoolNE bs ⟨i, hlt⟩ = false := by
      rw [listToFinBoolNE_apply hi]; cases h : bs[i] <;> simp_all
    have hpr : partialRank1 (listToFinBoolNE bs) ⟨i, hlt⟩ = none := by
      rw [partialRank1_apply, hbf]; simp
    exact ((partialRankVal_eq_iff (listToFinBoolNE bs) ⟨i, hlt⟩ 0).2).mp hpr

theorem selPos_listToFinBoolNE (bs : List Bool) {k pos : ℕ} (hpos : pos < bs.length)
    (hbit : bs[pos] = true) (hcnt : (bs.take pos).count true + 1 = k) :
    selPos (listToFinBoolNE bs) k = pos := by
  have hlt : pos < max 1 bs.length := lt_of_lt_of_le hpos (le_max_right _ _)
  have hbit' : listToFinBoolNE bs ⟨pos, hlt⟩ = true := by
    rw [listToFinBoolNE_apply hpos]; exact hbit
  have hrk : rank1 (listToFinBoolNE bs) pos = k := by
    rw [rank1_listToFinBoolNE bs hpos, List.take_succ_eq_append_getElem hpos, List.count_append,
      List.count_singleton, hbit]
    simp only [beq_self_eq_true, ↓reduceIte]; exact hcnt
  have hsel : select1 (listToFinBoolNE bs) k = some ⟨pos, hlt⟩ :=
    (select1_eq_some_iff (listToFinBoolNE bs) k ⟨pos, hlt⟩).mpr ⟨hbit', hrk⟩
  have hk1 : 1 ≤ k := by omega
  have hle : k ≤ popcount (listToFinBoolNE bs) := by
    rw [popcount_listToFinBoolNE]
    have htake : bs = bs.take pos ++ bs[pos] :: bs.drop (pos + 1) := by
      have h1 := List.take_append_getElem hpos
      have h2 := List.take_append_drop (pos + 1) bs
      rw [← h1, List.append_assoc, List.singleton_append] at h2
      exact h2.symm
    conv_rhs => rw [htake]
    rw [List.count_append, List.count_cons, hbit]
    simp only [beq_self_eq_true, ↓reduceIte]; omega
  have hsel2 := select1_eq_some_selPos (listToFinBoolNE bs) hk1 hle
  have hfin : (⟨selPos (listToFinBoolNE bs) k, selPos_lt _ hk1 hle⟩ : Fin (max 1 bs.length)) =
      ⟨pos, hlt⟩ := Option.some.inj (hsel2.symm.trans hsel)
  exact congrArg Fin.val hfin

/-! ## Compositional `callDense` wrapper and auxiliary `encodeDense` space bound -/

/-- Compositional wrapper calling a Regime-1 query expression (`denseRankExpr`,
`densePartialRankExpr`, or `denseSelectExpr`) by binding registers `regDenseBase`, `regDenseHb`,
and `regDenseArg`. -/
def callDense (fn : RamExpr) (eBase eHb eArg : RamExpr) : RamExpr :=
  RamExpr.letIn regDenseBase eBase
    (RamExpr.letIn regDenseHb eHb
      (RamExpr.letIn regDenseArg eArg fn))

theorem evalExpr_callDense {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {fn eBase eHb eArg : RamExpr} {base hb arg res t₁ t₂ t₃ t₄ : ℕ}
    (h1 : evalExpr w enc S_work scratch text env eBase = some (base, t₁))
    (h2 : evalExpr w enc S_work scratch text (Function.update env regDenseBase base) eHb =
      some (hb, t₂))
    (h3 : evalExpr w enc S_work scratch text
      (Function.update (Function.update env regDenseBase base) regDenseHb hb) eArg =
      some (arg, t₃))
    (h4 : evalExpr w enc S_work scratch text
      (Function.update (Function.update (Function.update env regDenseBase base) regDenseHb hb)
        regDenseArg arg) fn = some (res, t₄)) :
    ∃ t, evalExpr w enc S_work scratch text env (callDense fn eBase eHb eArg) = some (res, t) :=
  ⟨_, evalExpr_letIn h1 (evalExpr_letIn h2 (evalExpr_letIn h3 h4))⟩

private theorem logb_two_choose_le_n (N k : ℕ) :
    Real.logb 2 (Nat.choose N k : ℝ) ≤ (N : ℝ) := by
  by_cases h0 : Nat.choose N k = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose N k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : (Nat.choose N k : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.choose_le_two_pow N k
    calc Real.logb 2 (Nat.choose N k : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ N) := Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = (N : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem logb_sq_div_sqrt_le_16 {x : ℝ} (hx : 4 ≤ x) :
    (Real.logb 2 x) ^ 2 / Real.sqrt x ≤ 16 := by
  have hxp : 0 < x := by linarith
  have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have hlt := logb_two_exp_one_lt
    rw [Real.logb, Real.log_exp] at hlt
    have h1 : (1 : ℝ) < 1.443 * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt
    linarith
  have hq_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsp
  have hlog_x : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hxp.le
    have h2 : Real.log (Real.sqrt (Real.sqrt x)) = Real.log (Real.sqrt x) / 2 :=
      Real.log_sqrt hsp.le
    linarith
  have hlogb_nn : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlog_e : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) / Real.exp 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos he)
    rw [Real.log_div hq_pos.ne' he.ne', Real.log_exp] at h1
    linarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogb_sharp : Real.logb 2 x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    rw [Real.logb]
    have h1 : Real.log x ≤ 4 * (Real.sqrt (Real.sqrt x) / Real.exp 1) := by linarith
    have h2 : 4 * (Real.sqrt (Real.sqrt x) / Real.exp 1) ≤
        4 * Real.sqrt (Real.sqrt x) * Real.log 2 := by
      have h3 : (1 : ℝ) ≤ Real.exp 1 * Real.log 2 := by nlinarith
      have h4 : 1 / Real.exp 1 ≤ Real.log 2 :=
        (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)
      have h5 : Real.sqrt (Real.sqrt x) / Real.exp 1 =
          Real.sqrt (Real.sqrt x) * (1 / Real.exp 1) := by ring
      rw [h5]
      nlinarith
    exact (div_le_iff₀ hlog2_pos).mpr (h1.trans h2)
  have hsq16 : (Real.logb 2 x) ^ 2 ≤ 16 * Real.sqrt x := by
    calc (Real.logb 2 x) ^ 2
        ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 := sq_le_sq' (by linarith) hlogb_sharp
      _ = 16 * (Real.sqrt (Real.sqrt x)) ^ 2 := by ring
      _ = 16 * Real.sqrt x := by rw [Real.sq_sqrt hsp.le]
  exact (div_le_iff₀ hsp).mpr hsq16

/-- Uniform space bound for any auxiliary `encodeDense N g` bitvector of length `1 ≤ N ≤ 16 * m`
at large scale `L = Nat.log 2 m ≥ denseThresholdL`. -/
theorem encodeDense_aux_bitvec_le {N m : ℕ} (g : Fin N → Bool)
    (hN1 : 1 ≤ N) (hNm : N ≤ 16 * m) (hL : denseThresholdL ≤ Nat.log 2 m) :
    ((encodeDense N g).length : ℝ) ≤
      (N : ℝ) +
        100000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
  set L := Nat.log 2 m
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hpop : popcount g ≤ N := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hN_le : N ≤ N * (Nat.log 2 N + 2) ^ 18 :=
    Nat.le_mul_of_pos_right N (by positivity)
  have hbase := length_encodeDense_le g hpop hN_le
  have hch : Real.logb 2 (Nat.choose N (popcount g) : ℝ) ≤ (N : ℝ) :=
    logb_two_choose_le_n N (popcount g)
  have hL4_pos : (0 : ℝ) < (L : ℝ) + 4 := by positivity
  have hsqrtL_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := Real.sqrt_pos.mpr hL4_pos
  have hlogL4_ge1 : (1 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
    have : (2 : ℝ) ≤ (L : ℝ) + 4 := by exact_mod_cast (by omega : 2 ≤ L + 4)
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((L : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) this
  have hoverhead :
      1000000 * (N : ℝ) * (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 N : ℝ) + 4) ≤
      100000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) := by
    by_cases hsmall : N ≤ Nat.sqrt m
    · have h16 := logb_sq_div_sqrt_le_16 (x := (Nat.log 2 N : ℝ) + 4)
        (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)])
      have hterm1 : 1000000 * (N : ℝ) * (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 N : ℝ) + 4) ≤ 16000000 * (N : ℝ) := by
        rw [mul_div_assoc]
        have := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ 1000000 * (N : ℝ))
        linarith
      have hm_pos : 0 < m := by
        cases m with
        | zero => simp [L] at hLge
        | succ _ => omega
      have h2L : 2 ^ L ≤ m := two_pow_log_le hm_pos
      have hL2 : 2 ^ (L / 2) ≤ Nat.sqrt m := by
        refine Nat.le_sqrt.mpr ?_
        calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ m := h2L
      have hlin : 200 * (L + 4) ≤ 2 ^ (L / 2) := by
        have h1 := linear200_le_two_pow_half (k := L) (by omega)
        have h2 : 2 ^ (L / 2) ≥ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 200 * 4 = 800 := by norm_num
        -- Wait: `200 * L ≤ 2 ^ (L / 2)` and `L ≥ 2^26`, so `200 * (L + 4) ≤ 200 * (L + L / 2)`?
        -- Simpler: `L + 4 ≤ 2 * (L / 2 + 4)`? Use `linear200_le_two_pow_half` on `L - 1`:
        have h3 := linear200_le_two_pow_half (k := L - 2) (by omega)
        have h4 : 2 ^ ((L - 2) / 2) * 2 = 2 ^ (L / 2) := by
          rw [← Nat.pow_succ]; congr 1; omega
        omega
      have hsqrt_le_R : (N : ℝ) * Real.sqrt ((L : ℝ) + 4) ≤ (m : ℝ) := by
        have hsq : ((N : ℝ) * Real.sqrt ((L : ℝ) + 4)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL4_pos.le]
          have hNsq : N * N ≤ m := by
            calc N * N ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hsmall hsmall
              _ ≤ m := Nat.sqrt_le m
          have hL4_le_m : L + 4 ≤ m := by
            calc L + 4 ≤ 200 * (L + 4) := by omega
              _ ≤ 2 ^ (L / 2) := hlin
              _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
              _ ≤ m := h2L
          have hnat : N * N * (L + 4) ≤ m * m := Nat.mul_le_mul hNsq hL4_le_m
          have hcast : (N : ℝ) ^ 2 * ((L : ℝ) + 4) ≤ (m : ℝ) ^ 2 := by
            have : ((N * N * (L + 4) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at this; linarith
          exact hcast
        have hsqrt_le_m := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_le_m
        exact hsqrt_le_m
      have hbound2 : 16000000 * (N : ℝ) ≤
          100000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
        rw [le_div_iff₀ hsqrtL_pos]
        have hsq1 : (1 : ℝ) ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
          rw [sq]; exact one_le_mul_of_one_le_of_one_le hlogL4_ge1 hlogL4_ge1
        calc 16000000 * (N : ℝ) * Real.sqrt ((L : ℝ) + 4)
            = 16000000 * ((N : ℝ) * Real.sqrt ((L : ℝ) + 4)) := by ring
          _ ≤ 16000000 * (m : ℝ) := by linarith
          _ ≤ 100000000 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
          _ ≤ 100000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 :=
              le_mul_of_one_le_right (by positivity) hsq1
      exact hterm1.trans hbound2
    · push Not at hsmall
      have hm_pos : 0 < m := by
        cases m with
        | zero => simp [L] at hLge
        | succ _ => omega
      have h2L : 2 ^ L ≤ m := two_pow_log_le hm_pos
      have hlogN_ge : L / 2 ≤ Nat.log 2 N := by
        refine (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr ?_
        have h1 : 2 ^ (L / 2) ≤ Nat.sqrt m := by
          refine Nat.le_sqrt.mpr ?_
          calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (Nat.pow_add _ _ _).symm
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ m := h2L
        omega
      have hlogN_le : Nat.log 2 N ≤ L + 4 := by
        have hlt : N < 2 ^ (L + 5) := by
          have hm_lt : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
          calc N ≤ 16 * m := hNm
            _ < 16 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hm_lt (by norm_num)
            _ = 2 ^ (L + 5) := by
              rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
        exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
      have hden_ge : ((L : ℝ) + 4) / 2 ≤ (Nat.log 2 N : ℝ) + 4 := by
        have : L ≤ 2 * Nat.log 2 N + 1 := by omega
        have hR : (L : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hsqrt_ge : Real.sqrt ((L : ℝ) + 4) / Real.sqrt 2 ≤
          Real.sqrt ((Nat.log 2 N : ℝ) + 4) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt hden_ge
      have hlog_num_le : Real.logb 2 ((Nat.log 2 N : ℝ) + 4) ≤ 2 * Real.logb 2 ((L : ℝ) + 4) := by
        have harg : (Nat.log 2 N : ℝ) + 4 ≤ 2 * ((L : ℝ) + 4) := by
          have : (Nat.log 2 N : ℝ) ≤ (L : ℝ) + 4 := by exact_mod_cast hlogN_le
          linarith
        calc Real.logb 2 ((Nat.log 2 N : ℝ) + 4)
            ≤ Real.logb 2 (2 * ((L : ℝ) + 4)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) harg
          _ = 1 + Real.logb 2 ((L : ℝ) + 4) := by
              rw [Real.logb_mul (by norm_num) hL4_pos.ne', Real.logb_self_eq_one (by norm_num)]
          _ ≤ 2 * Real.logb 2 ((L : ℝ) + 4) := by linarith
      have hlog_nn : 0 ≤ Real.logb 2 ((Nat.log 2 N : ℝ) + 4) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)])
      have hsq_le : (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2 ≤
          4 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
        calc (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2
            ≤ (2 * Real.logb 2 ((L : ℝ) + 4)) ^ 2 := sq_le_sq' (by linarith) hlog_num_le
          _ = 4 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by ring
      have hN_R : (N : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hNm
      have hsqrt2_le : Real.sqrt 2 ≤ 1.5 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsqrtN_pos : 0 < Real.sqrt ((Nat.log 2 N : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ hsqrtN_pos hsqrtL_pos]
      have hprod1 : 1000000 * (N : ℝ) * (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2 ≤
          64000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
        have h1 : 1000000 * (N : ℝ) ≤ 16000000 * (m : ℝ) := by linarith
        have h2 := mul_le_mul h1 hsq_le (sq_nonneg _) (by positivity)
        linarith
      have hsqrt_rel : Real.sqrt ((L : ℝ) + 4) ≤ 1.5 * Real.sqrt ((Nat.log 2 N : ℝ) + 4) := by
        have h1 : Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((Nat.log 2 N : ℝ) + 4) * Real.sqrt 2 :=
          (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hsqrt_ge
        calc Real.sqrt ((L : ℝ) + 4)
            ≤ Real.sqrt ((Nat.log 2 N : ℝ) + 4) * Real.sqrt 2 := h1
          _ ≤ Real.sqrt ((Nat.log 2 N : ℝ) + 4) * 1.5 :=
              mul_le_mul_of_nonneg_left hsqrt2_le hsqrtN_pos.le
          _ = 1.5 * Real.sqrt ((Nat.log 2 N : ℝ) + 4) := by ring
      have hprod2 := mul_le_mul hprod1 hsqrt_rel hsqrtL_pos.le (by positivity)
      have hnn : 0 ≤ (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
          Real.sqrt ((Nat.log 2 N : ℝ) + 4) := by positivity
      calc 1000000 * (N : ℝ) * (Real.logb 2 ((Nat.log 2 N : ℝ) + 4)) ^ 2 *
              Real.sqrt ((L : ℝ) + 4)
          ≤ 64000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
              (1.5 * Real.sqrt ((Nat.log 2 N : ℝ) + 4)) := hprod2
        _ = 96000000 * ((m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
              Real.sqrt ((Nat.log 2 N : ℝ) + 4)) := by ring
        _ ≤ 100000000 * ((m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
              Real.sqrt ((Nat.log 2 N : ℝ) + 4)) := by linarith
        _ = 100000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
              Real.sqrt ((Nat.log 2 N : ℝ) + 4) := by ring
  linarith

/-! ## Single-table 2-level FKS minimal perfect hash (`SingleMphfData`) -/

/-- Bit-width of each half of a small-bucket Level-2 seed `(q_u, b_u)` at scale `L`. -/
@[expose] def mphfSeedW (L : ℕ) : ℕ :=
  3 * (Nat.log 2 L + 1) + 3

theorem mphfSeedW_eq (L : ℕ) : mphfSeedW L = 3 * (Nat.log 2 L + 1) + 3 := rfl

/-- Input specification for one key-value table inside `MultiMphfData`: distinct keys `< U`
paired with values `< 2 ^ valW`. -/
@[ext]
structure MphfSpec (U : ℕ) where
  /-- Key-value pairs `(z, v)` stored in the table. -/
  pairs : List (ℕ × ℕ)
  /-- Fixed bit-width of every stored value. -/
  valW : ℕ
  /-- Keys are pairwise distinct. -/
  keys_nodup : (pairs.map Prod.fst).Nodup
  /-- Every key lies in `[0, U)`. -/
  keys_lt : ∀ kv ∈ pairs, kv.1 < U
  /-- Every value fits in `valW` bits. -/
  vals_lt : ∀ kv ∈ pairs, kv.2 < 2 ^ valW

/-- Constructed 2-level FKS minimal perfect hash arrays for a single table. -/
@[ext]
structure SingleMphfData where
  /-- Number of key-value pairs `s = pairs.length`. -/
  size : ℕ
  /-- Value bit-width `valW`. -/
  valW : ℕ
  /-- Level-1 universal hash multiplier `a₁ ∈ [1, p₂)` (or `1` when `size = 0`). -/
  mult : ℕ
  /-- Unary bucket-slot-count bitmap (`4 * size + 1` ones when `size ≥ 1`, else `[]`). -/
  offBits : List Bool
  /-- Occupancy bitmap across all `∑ s_u ^ 2` Level-2 slots (`size` ones). -/
  occBits : List Bool
  /-- Indicator of small colliding Level-1 buckets `2 ≤ s_u ≤ L` (`4 * size` bits). -/
  hasPair : List Bool
  /-- Indicator of heavy Level-1 buckets `L < s_u` (`4 * size` bits). -/
  isHeavy : List Bool
  /-- Packed Level-2 seeds `q_u * 2 ^ seedW + b_u` for small colliding buckets. -/
  smallSeeds : List ℕ
  /-- Level-2 multipliers `b_u ∈ [1, p₂)` for heavy buckets. -/
  heavySeeds : List ℕ
  /-- Packed value array `encodeArray valW vals_in_occ_order` (`size * valW` bits). -/
  deltaBits : List Bool

private theorem list_count_flatMap_eq_sum {α : Type*} [BEq α] (l : List ℕ) (f : ℕ → List α)
    (a : α) :
    (l.flatMap f).count a = (l.map fun x => (f x).count a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem list_length_flatMap_eq_sum {α : Type*} (l : List ℕ) (f : ℕ → List α) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem list_range_split (n u : ℕ) (hu : u < n) :
    List.range n = List.range u ++ u :: (List.range (n - u - 1)).map (· + (u + 1)) := by
  have h1 : List.range n = (List.range n).take u ++ (List.range n).drop u :=
    (List.take_append_drop u (List.range n)).symm
  have h2 : (List.range n).take u = List.range u := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; simp
  have h3 : (List.range n).drop u = u :: (List.range (n - u - 1)).map (· + (u + 1)) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    cases i with
    | zero => simp
    | succ k => simp; omega
  rw [h1, h2, h3]

private theorem take_flatMap_prefix {α : Type*} (n u : ℕ) (hu : u < n) (f : ℕ → List α)
    (j : ℕ) (hj : j ≤ (f u).length) :
    ((List.range n).flatMap f).take (((List.range u).map fun v => (f v).length).sum + j) =
      ((List.range u).flatMap f) ++ (f u).take j := by
  have hsplit := list_range_split n u hu
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hlen : ((List.range u).flatMap f).length =
      ((List.range u).map fun v => (f v).length).sum := list_length_flatMap_eq_sum _ _
  rw [← hlen, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.take_append_of_le_length hj]

private theorem getElem_flatMap_prefix {α : Type*} (n u : ℕ) (hu : u < n) (f : ℕ → List α)
    (j : ℕ) (hj : j < (f u).length)
    (hidx : ((List.range u).map fun v => (f v).length).sum + j <
      ((List.range n).flatMap f).length) :
    ((List.range n).flatMap f)[((List.range u).map fun v => (f v).length).sum + j]'hidx =
      (f u)[j]'hj := by
  have hsplit := list_range_split n u hu
  have hlen : ((List.range u).flatMap f).length =
      ((List.range u).map fun v => (f v).length).sum := list_length_flatMap_eq_sum _ _
  have hget : ((List.range u).flatMap f ++ (f u ++
      ((List.range (n - u - 1)).map (· + (u + 1))).flatMap f))[
      ((List.range u).flatMap f).length + j]'(by
        rw [List.length_append, List.length_append]; omega) = (f u)[j]'hj := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem_append_left hj]
  simpa only [hsplit, List.flatMap_append, List.flatMap_cons, hlen] using hget

private theorem sum_range_eq_finset_sum (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ u ∈ Finset.range n, g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, ih, Finset.sum_range_succ]

private theorem count_true_map_range (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).map P).count true = ((Finset.range n).filter fun u => P u = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, List.map_cons, List.map_nil,
      List.count_singleton, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : P n
    · simp
    · simp [Finset.card_insert_of_notMem]

private theorem length_filter_range (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).length = ((List.range n).map P).count true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.map_append,
      List.count_append, ih]
    cases h : P n <;> simp [h]

private theorem getElem_filter_range_at_count (n u : ℕ) (hu : u < n) (P : ℕ → Bool)
    (hPu : P u = true)
    (hi : (((List.range n).map P).take u).count true < ((List.range n).filter P).length) :
    ((List.range n).filter P)[(((List.range n).map P).take u).count true]'hi = u := by
  have hsplit := list_range_split n u hu
  have htake : ((List.range n).map P).take u = (List.range u).map P := by
    rw [← List.map_take]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; simp
  have hlen : ((List.range u).filter P).length = (((List.range n).map P).take u).count true := by
    rw [htake, length_filter_range]
  have hfilt : (List.range n).filter P =
      (List.range u).filter P ++ u :: ((List.range (n - u - 1)).map (· + (u + 1))).filter P := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons, hPu]; simp
  have hget : ((List.range u).filter P ++
      u :: ((List.range (n - u - 1)).map (· + (u + 1))).filter P)[
      ((List.range u).filter P).length]'(by simp) = u := by
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  simpa only [hfilt, ← hlen] using hget

/-- Validity predicate capturing all structural, size, and lookup invariants of a
`SingleMphfData` constructed for `spec : MphfSpec U`. -/
@[expose] def SingleMphfValid (U p₂ L : ℕ) (spec : MphfSpec U) (d : SingleMphfData) : Prop :=
  d.size = spec.pairs.length ∧
  d.valW = spec.valW ∧
  1 ≤ d.mult ∧ d.mult < p₂ ∧
  d.offBits.length = d.offBits.count true + d.occBits.length ∧
  d.offBits.length ≤ 5 * d.size + d.size / 2 + (if d.size = 0 then 0 else 1) ∧
  d.offBits.count true = (if d.size = 0 then 0 else 4 * d.size + 1) ∧
  d.occBits.length ≤ d.size + d.size / 2 ∧
  d.occBits.count true = d.size ∧
  d.hasPair.length = 4 * d.size ∧
  d.hasPair.count true ≤ d.size / 4 ∧
  d.isHeavy.length = 4 * d.size ∧
  d.isHeavy.count true ≤ d.size / (2 * L ^ 2) ∧
  d.smallSeeds.length = d.hasPair.count true ∧
  (∀ x ∈ d.smallSeeds, x < 2 ^ (2 * mphfSeedW L)) ∧
  d.heavySeeds.length = d.isHeavy.count true ∧
  (∀ x ∈ d.heavySeeds, x < p₂) ∧
  d.deltaBits.length = d.size * d.valW ∧
  (1 ≤ d.size → ∀ z < U,
    let u := ((d.mult * z) % p₂) % (4 * d.size)
    ∃ slotOff sz,
      slotOff + sz ≤ d.occBits.length ∧
      (∃ h1 : u + slotOff < d.offBits.length,
        d.offBits[u + slotOff]'h1 = true ∧
        (d.offBits.take (u + slotOff)).count true = u) ∧
      (∃ h2 : u + slotOff + 1 + sz < d.offBits.length,
        d.offBits[u + slotOff + 1 + sz]'h2 = true ∧
        (d.offBits.take (u + slotOff + 1 + sz)).count true = u + 1) ∧
      (1 ≤ sz →
        ∃ j < sz,
          (sz = 1 → j = 0) ∧
          (2 ≤ sz →
            (∃ hu : u < d.hasPair.length, d.hasPair[u]'hu = true ∧
              let rp := (d.hasPair.take u).count true
              ∃ hlt : rp < d.smallSeeds.length,
                let packed := d.smallSeeds[rp]'hlt
                let q := packed / 2 ^ mphfSeedW L
                let b := packed % 2 ^ mphfSeedW L
                2 ≤ q ∧ q < 2 ^ mphfSeedW L ∧ 1 ≤ b ∧ b < q ∧
                j = ((b * (z % q)) % q) % sz) ∨
            (∃ hu1 : u < d.hasPair.length, ∃ hu2 : u < d.isHeavy.length,
              d.hasPair[u]'hu1 = false ∧ d.isHeavy[u]'hu2 = true ∧
              let rh := (d.isHeavy.take u).count true
              ∃ hlt : rh < d.heavySeeds.length,
                let b := d.heavySeeds[rh]'hlt
                1 ≤ b ∧ b < p₂ ∧ j = ((b * z) % p₂) % sz)) ∧
          (∃ hocc_lt : slotOff + j < d.occBits.length,
            (d.occBits[slotOff + j]'hocc_lt = true →
              (d.occBits.take (slotOff + j)).count true < d.size) ∧
            (∀ v, (z, v) ∈ spec.pairs →
              d.occBits[slotOff + j]'hocc_lt = true ∧
              readBits d.deltaBits
                (((d.occBits.take (slotOff + j)).count true) * d.valW) d.valW = v))) ∧
      (∀ v, (z, v) ∈ spec.pairs → 1 ≤ sz))

theorem SingleMphfValid.offBits_length_le {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) :
    d.offBits.length ≤ 5 * d.size + d.size / 2 + (if d.size = 0 then 0 else 1) :=
  h.2.2.2.2.2.1

theorem SingleMphfValid.offBits_count_eq {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) :
    d.offBits.count true = (if d.size = 0 then 0 else 4 * d.size + 1) :=
  h.2.2.2.2.2.2.1

theorem SingleMphfValid.occBits_length_le {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.occBits.length ≤ d.size + d.size / 2 :=
  h.2.2.2.2.2.2.2.1

theorem SingleMphfValid.hasPair_length {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.hasPair.length = 4 * d.size :=
  h.2.2.2.2.2.2.2.2.2.1

theorem SingleMphfValid.hasPair_count_le {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.hasPair.count true ≤ d.size / 4 :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem SingleMphfValid.isHeavy_length {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.isHeavy.length = 4 * d.size :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem SingleMphfValid.isHeavy_count_le {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.isHeavy.count true ≤ d.size / (2 * L ^ 2) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SingleMphfValid.smallSeeds_length {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.smallSeeds.length = d.hasPair.count true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SingleMphfValid.heavySeeds_length {U p₂ L : ℕ} {spec : MphfSpec U} {d : SingleMphfData}
    (h : SingleMphfValid U p₂ L spec d) : d.heavySeeds.length = d.isHeavy.count true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Existence of a `SingleMphfData` for any `MphfSpec U` satisfying `SingleMphfValid`. -/
theorem exists_singleMphfData {U p₂ L : ℕ} (hp₂ : Nat.Prime p₂) (hUp₂ : U < p₂)
    (hL : denseThresholdL ≤ L) (hlogU : Nat.log 2 U + 1 ≤ 2 * L + 3) (spec : MphfSpec U) :
    ∃ d : SingleMphfData, SingleMphfValid U p₂ L spec d := by
  classical
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  by_cases hs0 : spec.pairs.length = 0
  · refine ⟨⟨0, spec.valW, 1, [], [], [], [], [], [], []⟩, ?_⟩
    have hnil : spec.pairs = [] := List.eq_nil_of_length_eq_zero hs0
    refine ⟨hs0.symm, rfl, le_rfl, hp₂.one_lt, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro h1; dsimp only at h1; omega
  have hs1 : 1 ≤ spec.pairs.length := Nat.pos_of_ne_zero hs0
  set s := spec.pairs.length
  set keys : Finset ℕ := (spec.pairs.map Prod.fst).toFinset
  have hkeys_card : keys.card = s := by
    rw [List.toFinset_card_of_nodup spec.keys_nodup, List.length_map]
  have hkeys_lt_U : ∀ x ∈ keys, x < U := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨kv, hkv, rfl⟩ := hx
    exact spec.keys_lt kv hkv
  have hkeys_lt_p₂ : ∀ x ∈ keys, x < p₂ := fun x hx => lt_trans (hkeys_lt_U x hx) hUp₂
  obtain ⟨a₁, ha1_ge, ha1_lt, hsum_sq, hcnt2, hcntH⟩ :=
    exists_fks_bucket_mult_four keys hp₂ hkeys_lt_p₂ (by omega)
  rw [hkeys_card] at hsum_sq hcnt2 hcntH
  set bkt : ℕ → Finset ℕ := fun u => keys.filter fun x => ((a₁ * x) % p₂) % (4 * s) = u
  set su : ℕ → ℕ := fun u => (bkt u).card
  -- Choose Level-2 hash parameters for each bucket `u < 4 * s`
  have hsmall_ex : ∀ u, 2 ≤ su u → su u ≤ L →
      ∃ q b, Nat.Prime q ∧ q < 2 ^ mphfSeedW L ∧ 1 ≤ b ∧ b < q ∧
        Set.InjOn (fun x => ((b * (x % q)) % q) % (su u ^ 2)) (bkt u : Set ℕ) := by
    intro u h2 hL_u
    obtain ⟨q, hqp, hq_le, hq_inj⟩ := exists_injective_prime (bkt u) (U := U)
      (fun x hx => hkeys_lt_U x (Finset.mem_filter.mp hx).1)
    have hq_lt_W : q < 2 ^ mphfSeedW L := by
      have h1 : 2 * (su u ^ 2 * (Nat.log 2 U + 1) + 2) < 2 ^ mphfSeedW L := by
        have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
        have hsu_le : su u ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hL_u 2
        have hprod : su u ^ 2 * (Nat.log 2 U + 1) ≤ L ^ 2 * (2 * L + 3) :=
          Nat.mul_le_mul hsu_le hlogU
        have h5 : 2 * (L ^ 2 * (2 * L + 3) + 2) ≤ 5 * L ^ 3 := by
          have : 1 ≤ L := by omega
          have hL2 : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
          have h6 : 6 * L ^ 2 + 4 ≤ L ^ 3 := by
            have : 7 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
            have : 4 ≤ L ^ 2 := by nlinarith
            rw [show L * L ^ 2 = L ^ 3 by ring] at *
            omega
          have : 2 * (L ^ 2 * (2 * L + 3) + 2) = 4 * L ^ 3 + (6 * L ^ 2 + 4) := by ring
          omega
        have hpow : 5 * L ^ 3 < 2 ^ mphfSeedW L := by
          have h3 : L ^ 3 < (2 ^ (Nat.log 2 L + 1)) ^ 3 := Nat.pow_lt_pow_left hL_lt (by norm_num)
          rw [← Nat.pow_mul, Nat.mul_comm] at h3
          have h8 : 2 ^ mphfSeedW L = 8 * 2 ^ (3 * (Nat.log 2 L + 1)) := by
            rw [mphfSeedW, Nat.pow_add, Nat.mul_comm]
          omega
        omega
      have hlogL : 26 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hLge
      have h20 : 2 ^ 20 < 2 ^ mphfSeedW L :=
        Nat.pow_lt_pow_right (by norm_num) (by dsimp [mphfSeedW]; omega)
      exact lt_of_le_of_lt hq_le (max_lt h20 h1)
    set img := (bkt u).image (· % q)
    have himg_card : img.card = su u := Finset.card_image_of_injOn hq_inj
    have himg_lt : ∀ y ∈ img, y < q := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact Nat.mod_lt x hqp.pos
    have hsu_sq_pos : 1 ≤ su u ^ 2 := Nat.one_le_pow 2 _ (by omega)
    obtain ⟨b, hb1, hbq, hb_inj⟩ := exists_fks_level1_inj img hqp himg_lt
      hsu_sq_pos (by rw [himg_card])
    refine ⟨q, b, hqp, hq_lt_W, hb1, hbq, ?_⟩
    intro x hx y hy heq
    have hxy := hb_inj (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) heq
    exact hq_inj hx hy hxy
  have hheavy_ex : ∀ u, L < su u →
      ∃ b, 1 ≤ b ∧ b < p₂ ∧
        Set.InjOn (fun x => ((b * x) % p₂) % (su u ^ 2)) (bkt u : Set ℕ) := by
    intro u hLu
    have hsu_sq_pos : 1 ≤ su u ^ 2 := Nat.one_le_pow 2 _ (by omega)
    exact exists_fks_level1_inj (bkt u) hp₂
      (fun x hx => hkeys_lt_p₂ x (Finset.mem_filter.mp hx).1) hsu_sq_pos le_rfl
  let qOf : ℕ → ℕ := fun u =>
    if h : 2 ≤ su u ∧ su u ≤ L then (hsmall_ex u h.1 h.2).choose else 2
  let bSmallOf : ℕ → ℕ := fun u =>
    if h : 2 ≤ su u ∧ su u ≤ L then (hsmall_ex u h.1 h.2).choose_spec.choose else 1
  let bHeavyOf : ℕ → ℕ := fun u =>
    if h : L < su u then (hheavy_ex u h).choose else 1
  let slotOf : ℕ → ℕ → ℕ := fun u x =>
    if su u ≤ 1 then 0
    else if su u ≤ L then ((bSmallOf u * (x % qOf u)) % qOf u) % (su u ^ 2)
    else ((bHeavyOf u * x) % p₂) % (su u ^ 2)
  have hslot_lt : ∀ u x, 1 ≤ su u → slotOf u x < su u ^ 2 := by
    intro u x hsu1
    have hsq_pos : 0 < su u ^ 2 := Nat.one_le_pow 2 _ hsu1
    dsimp only [slotOf]
    split_ifs with h1 h2
    · exact hsq_pos
    · exact Nat.mod_lt _ hsq_pos
    · exact Nat.mod_lt _ hsq_pos
  have hslot_inj : ∀ u, Set.InjOn (slotOf u) (bkt u : Set ℕ) := by
    intro u x hx y hy heq
    by_cases h1 : su u ≤ 1
    · exact Finset.card_le_one.mp h1 x hx y hy
    · by_cases h2 : su u ≤ L
      · have hs_spec := (hsmall_ex u (by omega) h2).choose_spec.choose_spec
        have hq_eq : qOf u = (hsmall_ex u (by omega) h2).choose := by
          simp [qOf, show 2 ≤ su u ∧ su u ≤ L from ⟨by omega, h2⟩]
        have hb_eq : bSmallOf u = (hsmall_ex u (by omega) h2).choose_spec.choose := by
          simp [bSmallOf, show 2 ≤ su u ∧ su u ≤ L from ⟨by omega, h2⟩]
        dsimp only [slotOf] at heq
        simp only [h1, ↓reduceIte, h2, hq_eq, hb_eq] at heq
        exact hs_spec.2.2.2.2 hx hy heq
      · have hh_spec := (hheavy_ex u (by omega)).choose_spec
        have hb_eq : bHeavyOf u = (hheavy_ex u (by omega)).choose := by
          simp [bHeavyOf, show L < su u by omega]
        dsimp only [slotOf] at heq
        simp only [h1, ↓reduceIte, h2, hb_eq] at heq
        exact hh_spec.2.2 hx hy heq
  -- Construct the 7 concrete lists
  let offChunk : ℕ → List Bool := fun u => true :: List.replicate (su u ^ 2) false
  let offBits : List Bool := (List.range (4 * s)).flatMap offChunk ++ [true]
  let occChunk : ℕ → List Bool := fun u =>
    (List.range (su u ^ 2)).map fun j => decide (∃ x ∈ bkt u, slotOf u x = j)
  let occBits : List Bool := (List.range (4 * s)).flatMap occChunk
  let hasPair : List Bool := (List.range (4 * s)).map fun u => decide (2 ≤ su u ∧ su u ≤ L)
  let isHeavy : List Bool := (List.range (4 * s)).map fun u => decide (L < su u)
  let smallSeeds : List ℕ :=
    ((List.range (4 * s)).filter fun u => decide (2 ≤ su u ∧ su u ≤ L)).map fun u =>
      qOf u * 2 ^ mphfSeedW L + bSmallOf u
  let heavySeeds : List ℕ :=
    ((List.range (4 * s)).filter fun u => decide (L < su u)).map bHeavyOf
  let offAt : ℕ → ℕ := fun u => ((List.range u).map fun v => su v ^ 2).sum
  let gPos : ℕ → ℕ := fun x =>
    let u := ((a₁ * x) % p₂) % (4 * s)
    offAt u + slotOf u x
  -- Length & count proofs
  have hoccChunk_len : ∀ u, (occChunk u).length = su u ^ 2 := fun u => by simp [occChunk]
  have hoffChunk_len : ∀ u, (offChunk u).length = 1 + su u ^ 2 := fun u => by simp [offChunk]; omega
  have hoccBits_len : occBits.length = ∑ u ∈ Finset.range (4 * s), su u ^ 2 := by
    rw [list_length_flatMap_eq_sum]
    simp only [hoccChunk_len]
    exact sum_range_eq_finset_sum (4 * s) (fun u => su u ^ 2)
  have hoffBits_len : offBits.length = 4 * s + 1 + ∑ u ∈ Finset.range (4 * s), su u ^ 2 := by
    rw [List.length_append, List.length_singleton, list_length_flatMap_eq_sum]
    simp only [hoffChunk_len]
    rw [sum_range_eq_finset_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    omega
  have hoffBits_cnt : offBits.count true = 4 * s + 1 := by
    rw [List.count_append, List.count_singleton, list_count_flatMap_eq_sum]
    have hc : ∀ u, (offChunk u).count true = 1 := fun u => by
      simp [offChunk, List.count_replicate]
    simp only [hc, sum_range_eq_finset_sum, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, beq_self_eq_true, ↓reduceIte]
  have hoccChunk_cnt : ∀ u, (occChunk u).count true = su u := by
    intro u
    rw [count_true_map_range]
    have heq_img : ((Finset.range (su u ^ 2)).filter fun j =>
        decide (∃ x ∈ bkt u, slotOf u x = j) = true) = (bkt u).image (slotOf u) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_image]
      constructor
      · rintro ⟨_, x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hpos : 1 ≤ su u := Finset.card_pos.mpr ⟨x, hx⟩
        exact ⟨hslot_lt u x hpos, x, hx, rfl⟩
    rw [heq_img, Finset.card_image_of_injOn (hslot_inj u)]
  have hoccBits_cnt : occBits.count true = s := by
    rw [list_count_flatMap_eq_sum]
    simp only [hoccChunk_cnt, sum_range_eq_finset_sum]
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (f := fun x => ((a₁ * x) % p₂) % (4 * s)) (s := keys) (t := Finset.range (4 * s))
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))).symm
    rwa [hkeys_card] at hfib
  -- Every occupied slot in `occBits` corresponds to a unique `(z, v) ∈ spec.pairs`
  have hgPos_lt : ∀ x ∈ keys, gPos x < occBits.length := by
    intro x hx
    set u := ((a₁ * x) % p₂) % (4 * s)
    have hu : u < 4 * s := Nat.mod_lt _ (by omega)
    have hxb : x ∈ bkt u := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hsu1 : 1 ≤ su u := Finset.card_pos.mpr ⟨x, hxb⟩
    have hsl : slotOf u x < su u ^ 2 := hslot_lt u x hsu1
    have hsum_le : offAt u + su u ^ 2 ≤ occBits.length := by
      rw [hoccBits_len]
      dsimp only [offAt]
      rw [sum_range_eq_finset_sum, ← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hg_eq : gPos x = offAt u + slotOf u x := rfl
    omega
  have hgPos_inj : Set.InjOn gPos (keys : Set ℕ) := by
    intro x hx y hy heq
    set ux := ((a₁ * x) % p₂) % (4 * s)
    set uy := ((a₁ * y) % p₂) % (4 * s)
    have hgx : gPos x = offAt ux + slotOf ux x := rfl
    have hgy : gPos y = offAt uy + slotOf uy y := rfl
    rw [hgx, hgy] at heq
    have hxb : x ∈ bkt ux := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hyb : y ∈ bkt uy := Finset.mem_filter.mpr ⟨hy, rfl⟩
    have hslx : slotOf ux x < su ux ^ 2 := hslot_lt ux x (Finset.card_pos.mpr ⟨x, hxb⟩)
    have hsly : slotOf uy y < su uy ^ 2 := hslot_lt uy y (Finset.card_pos.mpr ⟨y, hyb⟩)
    have hux_eq : ux = uy := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : offAt ux + su ux ^ 2 ≤ offAt uy := by
          dsimp only [offAt]
          rw [sum_range_eq_finset_sum, sum_range_eq_finset_sum, ← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        omega
      · have hle : offAt uy + su uy ^ 2 ≤ offAt ux := by
          dsimp only [offAt]
          rw [sum_range_eq_finset_sum, sum_range_eq_finset_sum, ← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        omega
    have hslot_eq : slotOf ux x = slotOf ux y := by
      rw [← hux_eq] at heq; omega
    exact hslot_inj ux hxb (hux_eq ▸ hyb) hslot_eq
  -- Build `valList` in occupied-position order (`length = s`)
  let valAtPos : ℕ → ℕ := fun pos =>
    if h : ∃ kv ∈ spec.pairs, gPos kv.1 = pos then h.choose.2 else 0
  let valList : List ℕ :=
    ((List.range occBits.length).filter fun pos => occBits.getD pos false).map valAtPos
  let deltaBits : List Bool := encodeArray spec.valW valList
  have hvalList_len : valList.length = s := by
    rw [List.length_map]
    have h1 : ((List.range occBits.length).filter fun pos => occBits.getD pos false).length =
        ((List.range occBits.length).map fun pos => occBits.getD pos false).count true :=
      length_filter_range occBits.length _
    have hmap : (List.range occBits.length).map (fun pos => occBits.getD pos false) = occBits := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD, hi2]
    rw [h1, hmap, hoccBits_cnt]
  have hdelta_len : deltaBits.length = s * spec.valW := by
    rw [length_encodeArray, hvalList_len]
  have hvalAtPos_lt : ∀ pos, valAtPos pos < 2 ^ spec.valW := by
    intro pos
    dsimp only [valAtPos]
    split_ifs with h
    · exact spec.vals_lt h.choose h.choose_spec.1
    · exact Nat.two_pow_pos _
  have hvalAtPos_eq : ∀ z v, (z, v) ∈ spec.pairs → valAtPos (gPos z) = v := by
    intro z v hzv
    have hex : ∃ kv ∈ spec.pairs, gPos kv.1 = gPos z := ⟨(z, v), hzv, rfl⟩
    dsimp only [valAtPos]
    simp only [hex, ↓reduceDIte]
    have hkv := hex.choose_spec.1
    have hgk := hex.choose_spec.2
    have hkz_in : hex.choose.1 ∈ keys := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hkv, rfl⟩)
    have hz_in : z ∈ keys := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z, v), hzv, rfl⟩)
    have hfst : hex.choose.1 = z := hgPos_inj hkz_in hz_in hgk
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hkv
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hzv
    have hij : i = j := by
      have hnd := spec.keys_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have hmi : (spec.pairs.map Prod.fst)[i]'(by simpa) =
          (spec.pairs.map Prod.fst)[j]'(by simpa) := by
        simp only [List.getElem_map, hi_eq, hj_eq]; exact hfst
      exact Fin.mk.inj (@hnd ⟨i, by simpa⟩ ⟨j, by simpa⟩ hmi)
    subst hij
    have hpair_eq : hex.choose = (z, v) := hi_eq.symm.trans hj_eq
    exact congrArg Prod.snd hpair_eq
  have hsum_su : ∑ u ∈ Finset.range (4 * s), su u ^ 2 ≤ s + s / 2 := hsum_sq
  -- Package `SingleMphfData`
  refine ⟨⟨s, spec.valW, a₁, offBits, occBits, hasPair, isHeavy, smallSeeds, heavySeeds, deltaBits⟩,
    rfl, rfl, ha1_ge, ha1_lt, ?_, ?_, ?_, ?_, hoccBits_cnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hdelta_len, ?_⟩
  · dsimp only; omega
  · dsimp only; simp only [show s ≠ 0 by omega, ↓reduceIte]; omega
  · dsimp only; simp only [show s ≠ 0 by omega, ↓reduceIte]; exact hoffBits_cnt
  · dsimp only; omega
  · simp [hasPair]
  · rw [count_true_map_range]
    refine (Finset.card_le_card ?_).trans hcnt2
    intro u hu; simp only [Finset.mem_filter, decide_eq_true_eq] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
  · simp [isHeavy]
  · rw [count_true_map_range]
    simpa only [decide_eq_true_eq] using hcntH L (by omega)
  · simp [smallSeeds, hasPair, length_filter_range]
  · intro x hx
    simp only [smallSeeds, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    obtain ⟨u, ⟨_, h2, hLu⟩, rfl⟩ := hx
    have hs_spec := (hsmall_ex u h2 hLu).choose_spec.choose_spec
    have hq_eq : qOf u = (hsmall_ex u h2 hLu).choose := by simp [qOf, h2, hLu]
    have hb_eq : bSmallOf u = (hsmall_ex u h2 hLu).choose_spec.choose := by
      simp [bSmallOf, h2, hLu]
    rw [hq_eq, hb_eq]
    have hq_lt : (hsmall_ex u h2 hLu).choose < 2 ^ mphfSeedW L := hs_spec.2.1
    have hb_lt : (hsmall_ex u h2 hLu).choose_spec.choose < 2 ^ mphfSeedW L :=
      lt_trans hs_spec.2.2.2.1 hq_lt
    have hpow : 2 ^ (2 * mphfSeedW L) = 2 ^ mphfSeedW L * 2 ^ mphfSeedW L := by
      rw [two_mul, Nat.pow_add]
    rw [hpow]
    have hmul : ((hsmall_ex u h2 hLu).choose + 1) * 2 ^ mphfSeedW L ≤
        2 ^ mphfSeedW L * 2 ^ mphfSeedW L := Nat.mul_le_mul_right _ hq_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · simp [heavySeeds, isHeavy, length_filter_range]
  · intro x hx
    simp only [heavySeeds, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    obtain ⟨u, ⟨_, hLu⟩, rfl⟩ := hx
    have hh_spec := (hheavy_ex u hLu).choose_spec
    have hb_eq : bHeavyOf u = (hheavy_ex u hLu).choose := by simp [bHeavyOf, hLu]
    rw [hb_eq]; exact hh_spec.2.1
  · -- Exact lookup specification for EVERY `z < U`
    intro _ z hz
    set u := ((a₁ * z) % p₂) % (4 * s)
    have hu : u < 4 * s := Nat.mod_lt _ (by omega)
    have hsum_le : offAt u + su u ^ 2 ≤ occBits.length := by
      rw [hoccBits_len]; dsimp only [offAt]
      rw [sum_range_eq_finset_sum, ← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h1_lt : u + offAt u < offBits.length := by rw [hoffBits_len, ← hoccBits_len]; omega
    have h2_lt : u + offAt u + 1 + su u ^ 2 < offBits.length := by
      rw [hoffBits_len, ← hoccBits_len]; omega
    refine ⟨offAt u, su u ^ 2, hsum_le, ⟨h1_lt, ?_, ?_⟩, ⟨h2_lt, ?_, ?_⟩, ?_, ?_⟩
    · -- `offBits[u + offAt u] = true`
      have hpre : ((List.range u).map fun v => (offChunk v).length).sum = u + offAt u := by
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, offAt]
      have hlt_main : u + offAt u < ((List.range (4 * s)).flatMap offChunk).length := by
        rw [list_length_flatMap_eq_sum]
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        omega
      dsimp only [offBits]
      rw [List.getElem_append_left hlt_main]
      have hg := getElem_flatMap_prefix (4 * s) u hu offChunk 0 (by simp [offChunk])
        (by rw [hpre, Nat.add_zero]; exact hlt_main)
      simpa only [hpre, Nat.add_zero, offChunk, List.getElem_cons_zero] using hg
    · -- `(offBits.take (u + offAt u)).count true = u`
      have hpre : ((List.range u).map fun v => (offChunk v).length).sum = u + offAt u := by
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, offAt]
      have hle_main : u + offAt u ≤ ((List.range (4 * s)).flatMap offChunk).length := by
        rw [list_length_flatMap_eq_sum]
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        omega
      dsimp only [offBits]
      rw [List.take_append_of_le_length hle_main]
      have htk := take_flatMap_prefix (4 * s) u hu offChunk 0 (Nat.zero_le _)
      rw [hpre, Nat.add_zero, List.take_zero, List.append_nil] at htk
      rw [htk, list_count_flatMap_eq_sum]
      have hc : ∀ v, (offChunk v).count true = 1 := fun v => by
        simp [offChunk, List.count_replicate]
      simp only [hc, sum_range_eq_finset_sum, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    · -- `offBits[u + offAt u + 1 + su u ^ 2] = true`
      have hpre1 : ((List.range (u + 1)).map fun v => (offChunk v).length).sum =
          u + offAt u + 1 + su u ^ 2 := by
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, offAt, Finset.sum_range_succ]
        omega
      by_cases hu1 : u + 1 < 4 * s
      · have hlt_main : u + offAt u + 1 + su u ^ 2 <
            ((List.range (4 * s)).flatMap offChunk).length := by
          rw [list_length_flatMap_eq_sum]
          simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          omega
        dsimp only [offBits]
        rw [List.getElem_append_left hlt_main]
        have hg := getElem_flatMap_prefix (4 * s) (u + 1) hu1 offChunk 0 (by simp [offChunk])
          (by rw [hpre1, Nat.add_zero]; exact hlt_main)
        simpa only [hpre1, Nat.add_zero, offChunk, List.getElem_cons_zero] using hg
      · have hu_eq : u + 1 = 4 * s := by omega
        have hlen_main : ((List.range (4 * s)).flatMap offChunk).length =
            u + offAt u + 1 + su u ^ 2 := by
          rw [list_length_flatMap_eq_sum, ← hu_eq]; exact hpre1
        dsimp only [offBits]
        simp only [List.getElem_append_right hlen_main.le, hlen_main, Nat.sub_self,
          List.getElem_cons_zero]
    · -- `(offBits.take (u + offAt u + 1 + su u ^ 2)).count true = u + 1`
      have hpre1 : ((List.range (u + 1)).map fun v => (offChunk v).length).sum =
          u + offAt u + 1 + su u ^ 2 := by
        simp only [hoffChunk_len, sum_range_eq_finset_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, offAt, Finset.sum_range_succ]
        omega
      have hle_main : u + offAt u + 1 + su u ^ 2 ≤
          ((List.range (4 * s)).flatMap offChunk).length := by
        rw [list_length_flatMap_eq_sum, ← hpre1]
        simp only [sum_range_eq_finset_sum]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      dsimp only [offBits]
      rw [List.take_append_of_le_length hle_main]
      have htk : ((List.range (4 * s)).flatMap offChunk).take (u + offAt u + 1 + su u ^ 2) =
          (List.range (u + 1)).flatMap offChunk := by
        by_cases hu1 : u + 1 < 4 * s
        · have h := take_flatMap_prefix (4 * s) (u + 1) hu1 offChunk 0 (Nat.zero_le _)
          rwa [hpre1, Nat.add_zero, List.take_zero, List.append_nil] at h
        · have hu_eq : u + 1 = 4 * s := by omega
          rw [← hpre1, hu_eq, ← list_length_flatMap_eq_sum, List.take_length]
      rw [htk, list_count_flatMap_eq_sum]
      have hc : ∀ v, (offChunk v).count true = 1 := fun v => by
        simp [offChunk, List.count_replicate]
      simp only [hc, sum_range_eq_finset_sum, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    · -- `1 ≤ su u ^ 2 → ...`
      intro hsz1
      have hsu1 : 1 ≤ su u := by
        cases h0 : su u with
        | zero => simp [h0] at hsz1
        | succ _ => omega
      have hpos_occ : offAt u + slotOf u z < occBits.length := by
        have := hslot_lt u z hsu1; omega
      refine ⟨slotOf u z, hslot_lt u z hsu1, ?_, ?_, ⟨hpos_occ, ?_, ?_⟩⟩
      · intro hsq1
        have hsu_le1 : su u ≤ 1 := by nlinarith
        simp [slotOf, hsu_le1]
      · intro hsq2
        have hsu2 : 2 ≤ su u := by
          by_contra hlt; push Not at hlt
          have : su u = 1 := by omega
          rw [this] at hsq2; norm_num at hsq2
        by_cases hLu : su u ≤ L
        · left
          have hu_hp : u < hasPair.length := by simp [hasPair, hu]
          have hhp : hasPair[u]'hu_hp = true := by
            simp [hasPair, hsu2, hLu]
          refine ⟨hu_hp, hhp, ?_⟩
          have hrp_lt : (hasPair.take u).count true < smallSeeds.length := by
            have h1 : hasPair = hasPair.take u ++ hasPair[u]'(by simp [hasPair, hu]) ::
                hasPair.drop (u + 1) := by
              have ha := List.take_append_getElem (by simp [hasPair, hu] : u < hasPair.length)
              have hb := List.take_append_drop (u + 1) hasPair
              rw [← ha, List.append_assoc, List.singleton_append] at hb
              exact hb.symm
            have h2 : hasPair.count true = (hasPair.take u).count true + 1 +
                (hasPair.drop (u + 1)).count true := by
              conv_lhs => rw [h1]
              rw [List.count_append, List.count_cons, hhp]; simp; omega
            have hlen : smallSeeds.length = hasPair.count true := by
              simp [smallSeeds, hasPair, length_filter_range]
            omega
          refine ⟨hrp_lt, ?_⟩
          have hget_u : ((List.range (4 * s)).filter fun v => decide (2 ≤ su v ∧ su v ≤ L))[
              (hasPair.take u).count true]'(by
                simpa only [smallSeeds, List.length_map] using hrp_lt) = u :=
            getElem_filter_range_at_count (4 * s) u hu (fun v => decide (2 ≤ su v ∧ su v ≤ L))
              (by simp [hsu2, hLu]) (by simpa only [smallSeeds, List.length_map] using hrp_lt)
          have hpack : smallSeeds[(hasPair.take u).count true]'hrp_lt =
              qOf u * 2 ^ mphfSeedW L + bSmallOf u := by
            dsimp only [smallSeeds]
            rw [List.getElem_map, hget_u]
          have hs_spec := (hsmall_ex u hsu2 hLu).choose_spec.choose_spec
          have hq_eq : qOf u = (hsmall_ex u hsu2 hLu).choose := by simp [qOf, hsu2, hLu]
          have hb_eq : bSmallOf u = (hsmall_ex u hsu2 hLu).choose_spec.choose := by
            simp [bSmallOf, hsu2, hLu]
          have hq2 : 2 ≤ qOf u := hq_eq ▸ hs_spec.1.two_le
          have hqW : qOf u < 2 ^ mphfSeedW L := hq_eq ▸ hs_spec.2.1
          have hb1 : 1 ≤ bSmallOf u := hb_eq ▸ hs_spec.2.2.1
          have hbq : bSmallOf u < qOf u := by rw [hb_eq, hq_eq]; exact hs_spec.2.2.2.1
          have hbW : bSmallOf u < 2 ^ mphfSeedW L := lt_trans hbq hqW
          have hdiv : (qOf u * 2 ^ mphfSeedW L + bSmallOf u) / 2 ^ mphfSeedW L = qOf u := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hbW, Nat.zero_add]
          have hmod : (qOf u * 2 ^ mphfSeedW L + bSmallOf u) % 2 ^ mphfSeedW L = bSmallOf u := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbW]
          dsimp only
          rw [hpack, hdiv, hmod]
          refine ⟨hq2, hqW, hb1, hbq, ?_⟩
          dsimp only [slotOf]
          simp [show ¬ su u ≤ 1 by omega, hLu]
        · right
          have hu_hp : u < hasPair.length := by simp [hasPair, hu]
          have hu_ih : u < isHeavy.length := by simp [isHeavy, hu]
          have hhp : hasPair[u]'hu_hp = false := by simp [hasPair, hLu]
          have hih : isHeavy[u]'hu_ih = true := by
            simp [isHeavy, show L < su u by omega]
          refine ⟨hu_hp, hu_ih, hhp, hih, ?_⟩
          have hrh_lt : (isHeavy.take u).count true < heavySeeds.length := by
            have h1 : isHeavy = isHeavy.take u ++ isHeavy[u]'(by simp [isHeavy, hu]) ::
                isHeavy.drop (u + 1) := by
              have ha := List.take_append_getElem (by simp [isHeavy, hu] : u < isHeavy.length)
              have hb := List.take_append_drop (u + 1) isHeavy
              rw [← ha, List.append_assoc, List.singleton_append] at hb
              exact hb.symm
            have h2 : isHeavy.count true = (isHeavy.take u).count true + 1 +
                (isHeavy.drop (u + 1)).count true := by
              conv_lhs => rw [h1]
              rw [List.count_append, List.count_cons, hih]; simp; omega
            have hlen : heavySeeds.length = isHeavy.count true := by
              simp [heavySeeds, isHeavy, length_filter_range]
            omega
          refine ⟨hrh_lt, ?_⟩
          have hget_u : ((List.range (4 * s)).filter fun v => decide (L < su v))[
              (isHeavy.take u).count true]'(by
                simpa only [heavySeeds, List.length_map] using hrh_lt) = u :=
            getElem_filter_range_at_count (4 * s) u hu (fun v => decide (L < su v))
              (by simp [show L < su u by omega])
              (by simpa only [heavySeeds, List.length_map] using hrh_lt)
          have hget_b : heavySeeds[(isHeavy.take u).count true]'hrh_lt = bHeavyOf u := by
            dsimp only [heavySeeds]; rw [List.getElem_map, hget_u]
          have hh_spec := (hheavy_ex u (by omega)).choose_spec
          have hb_eq : bHeavyOf u = (hheavy_ex u (by omega)).choose := by
            simp [bHeavyOf, show L < su u by omega]
          rw [hget_b, hb_eq]
          refine ⟨hh_spec.1, hh_spec.2.1, ?_⟩
          dsimp only [slotOf]
          simp [show ¬ su u ≤ 1 by omega, hLu, hb_eq]
      · -- `occBits[offAt u + slotOf u z] = true → (occBits.take ...).count true < s`
        intro hocc
        have hpos_lt : offAt u + slotOf u z < occBits.length := by
          have h1 : offAt u + su u ^ 2 ≤ occBits.length := by
            rw [hoccBits_len]; dsimp only [offAt]
            rw [sum_range_eq_finset_sum, ← Finset.sum_range_succ]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          have := hslot_lt u z hsu1; omega
        have h1 : occBits = occBits.take (offAt u + slotOf u z) ++
            occBits[offAt u + slotOf u z]'hpos_lt ::
            occBits.drop (offAt u + slotOf u z + 1) := by
          have ha := List.take_append_getElem hpos_lt
          have hb := List.take_append_drop (offAt u + slotOf u z + 1) occBits
          rw [← ha, List.append_assoc, List.singleton_append] at hb
          exact hb.symm
        have h2 : occBits.count true = (occBits.take (offAt u + slotOf u z)).count true + 1 +
            (occBits.drop (offAt u + slotOf u z + 1)).count true := by
          conv_lhs => rw [h1]
          rw [List.count_append, List.count_cons, hocc]; simp; omega
        dsimp only; omega
      · -- `(z, v) ∈ spec.pairs → occBits[offAt u + slotOf u z] = true ∧ readBits deltaBits ... = v`
        intro v hzv
        have hz_in : z ∈ keys := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z, v), hzv, rfl⟩)
        have hzb : z ∈ bkt u := Finset.mem_filter.mpr ⟨hz_in, rfl⟩
        have hsl_lt : slotOf u z < su u ^ 2 := hslot_lt u z hsu1
        have hpos_lt : offAt u + slotOf u z < occBits.length := hgPos_lt z hz_in
        have hpre : ((List.range u).map fun v => (occChunk v).length).sum = offAt u := by
          simp only [hoccChunk_len, offAt]
        have hocc_t : occBits[offAt u + slotOf u z]'hpos_lt = true := by
          have hg := getElem_flatMap_prefix (4 * s) u hu occChunk (slotOf u z)
            (by simpa only [hoccChunk_len] using hsl_lt) (by rwa [hpre])
          simp only [hpre] at hg
          rw [hg]
          simp only [occChunk, List.getElem_map, List.getElem_range, decide_eq_true_eq]
          exact ⟨z, hzb, rfl⟩
        refine ⟨hocc_t, ?_⟩
        set pos := offAt u + slotOf u z
        set idx := (occBits.take pos).count true
        have hidx_lt : idx < valList.length := by
          rw [hvalList_len]
          have h1 : occBits = occBits.take pos ++
              occBits[pos]'hpos_lt :: occBits.drop (pos + 1) := by
            have ha := List.take_append_getElem hpos_lt
            have hb := List.take_append_drop (pos + 1) occBits
            rw [← ha, List.append_assoc, List.singleton_append] at hb
            exact hb.symm
          have h2 : occBits.count true = idx + 1 + (occBits.drop (pos + 1)).count true := by
            conv_lhs => rw [h1]
            rw [List.count_append, List.count_cons, hocc_t]
            simp [idx]; omega
          omega
        have hmap_occ :
            (List.range occBits.length).map (fun p => occBits.getD p false) = occBits := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, hi2]
        have hfilt_pos : ((List.range occBits.length).filter fun p => occBits.getD p false)[idx]'(by
            simpa only [valList, List.length_map] using hidx_lt) = pos := by
          have h := getElem_filter_range_at_count occBits.length pos hpos_lt
            (fun p => occBits.getD p false)
            (by simpa only [List.getD_eq_getElem?_getD, hpos_lt, getElem?_pos,
              Option.getD_some] using hocc_t)
            (by rw [hmap_occ]; simpa only [valList, List.length_map] using hidx_lt)
          simpa only [hmap_occ] using h
        have hval_idx : valList[idx]'hidx_lt = v := by
          dsimp only [valList]
          rw [List.getElem_map, hfilt_pos]
          exact hvalAtPos_eq z v hzv
        have hread := readBits_encodeArray (k := spec.valW) (vals := valList) hidx_lt
          (by rw [hval_idx]; exact spec.vals_lt (z, v) hzv)
        rw [hval_idx] at hread
        exact hread
    · intro v hzv
      have hz_in : z ∈ keys := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z, v), hzv, rfl⟩)
      have hzb : z ∈ bkt u := Finset.mem_filter.mpr ⟨hz_in, rfl⟩
      have hsu1 : 1 ≤ su u := Finset.card_pos.mpr ⟨z, hzb⟩
      exact Nat.one_le_pow 2 _ hsu1

/-! ## Multi-table concatenated MPHF (`MultiMphfData`) and `O(1)` Word-RAM lookup -/

/-- Concatenated multi-table 2-level FKS MPHF data built from a list of `SingleMphfData` tables. -/
@[ext]
structure MultiMphfData where
  /-- Individual table structures. -/
  tables : List SingleMphfData
  /-- Concatenated unary bucket-slot-count bitmap across all tables. -/
  offBits : List Bool
  /-- Concatenated occupancy bitmap across all tables. -/
  occBits : List Bool
  /-- Concatenated small-colliding-bucket indicator across all tables. -/
  hasPair : List Bool
  /-- Concatenated heavy-bucket indicator across all tables. -/
  isHeavy : List Bool
  /-- Concatenated packed small-bucket Level-2 seeds across all tables. -/
  smallSeeds : List ℕ
  /-- Concatenated heavy-bucket Level-2 multipliers across all tables. -/
  heavySeeds : List ℕ
  /-- Concatenated value bit-slices across all tables. -/
  deltaAll : List Bool
  /-- Per-table element count `s_t`. -/
  dirSize : List ℕ
  /-- Per-table Level-1 multiplier `a₁`. -/
  dirMult : List ℕ
  /-- Per-table starting 1-count offset in `offBits`. -/
  dirOffOneBase : List ℕ
  /-- Per-table starting 1-count offset in `occBits`. -/
  dirOccRankBase : List ℕ
  /-- Per-table starting bucket offset in `hasPair` / `isHeavy`. -/
  dirBucketBase : List ℕ
  /-- Per-table starting bit-offset in `deltaAll`. -/
  dirDeltaOff : List ℕ
  /-- Per-table value bit-width `valW`. -/
  dirDeltaW : List ℕ

/-- Build `MultiMphfData` by concatenating a list of `SingleMphfData` tables. -/
@[expose, simps] def mkMultiMphfData (ts : List SingleMphfData) : MultiMphfData where
  tables := ts
  offBits := (ts.map SingleMphfData.offBits).flatten
  occBits := (ts.map SingleMphfData.occBits).flatten
  hasPair := (ts.map SingleMphfData.hasPair).flatten
  isHeavy := (ts.map SingleMphfData.isHeavy).flatten
  smallSeeds := (ts.map SingleMphfData.smallSeeds).flatten
  heavySeeds := (ts.map SingleMphfData.heavySeeds).flatten
  deltaAll := (ts.map SingleMphfData.deltaBits).flatten
  dirSize := ts.map SingleMphfData.size
  dirMult := ts.map SingleMphfData.mult
  dirOffOneBase := (List.range ts.length).map fun t =>
    ((ts.take t).map fun d => d.offBits.count true).sum
  dirOccRankBase := (List.range ts.length).map fun t =>
    ((ts.take t).map fun d => d.occBits.count true).sum
  dirBucketBase := (List.range ts.length).map fun t =>
    ((ts.take t).map fun d => d.hasPair.length).sum
  dirDeltaOff := (List.range ts.length).map fun t =>
    ((ts.take t).map fun d => d.deltaBits.length).sum
  dirDeltaW := ts.map SingleMphfData.valW

/-! ## Multi-table slice and concatenation helpers -/

theorem flatten_take_at {α : Type*} (ls : List (List α)) {t pos : ℕ}
    (ht : t < ls.length) (hpos : pos ≤ ls[t].length) :
    ls.flatten.take (((ls.take t).map List.length).sum + pos) =
      (ls.take t).flatten ++ ls[t].take pos := by
  have hsplit : ls = ls.take t ++ ls[t] :: ls.drop (t + 1) := by
    have h1 := List.take_append_getElem ht
    have h2 := List.take_append_drop (t + 1) ls
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    exact h2.symm
  have hlen : (ls.take t).flatten.length = ((ls.take t).map List.length).sum := List.length_flatten
  have hflat : ls.flatten = (ls.take t).flatten ++ (ls[t] ++ (ls.drop (t + 1)).flatten) := by
    have := congrArg List.flatten hsplit
    simpa only [List.flatten_append, List.flatten_cons] using this
  rw [hflat, ← hlen, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.take_append_of_le_length hpos]

theorem flatten_getElem_at {α : Type*} (ls : List (List α)) {t pos : ℕ}
    (ht : t < ls.length) (hpos : pos < ls[t].length)
    (hi : ((ls.take t).map List.length).sum + pos < ls.flatten.length) :
    ls.flatten[((ls.take t).map List.length).sum + pos]'hi = ls[t][pos]'hpos := by
  have hsplit : ls = ls.take t ++ ls[t] :: ls.drop (t + 1) := by
    have h1 := List.take_append_getElem ht
    have h2 := List.take_append_drop (t + 1) ls
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    exact h2.symm
  have hlen : (ls.take t).flatten.length = ((ls.take t).map List.length).sum := List.length_flatten
  have hflat : ls.flatten = (ls.take t).flatten ++ (ls[t] ++ (ls.drop (t + 1)).flatten) := by
    have := congrArg List.flatten hsplit
    simpa only [List.flatten_append, List.flatten_cons] using this
  have hget : ((ls.take t).flatten ++ (ls[t] ++ (ls.drop (t + 1)).flatten))[
      (ls.take t).flatten.length + pos]'(by simp; omega) = ls[t][pos]'hpos := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem_append_left hpos]
  have hsome : some (ls.flatten[((ls.take t).map List.length).sum + pos]'hi) =
      some (ls[t][pos]'hpos) := by
    rw [← List.getElem?_eq_getElem hi, hflat, ← hlen,
      List.getElem?_eq_getElem (by simp; omega), hget]
  exact Option.some.inj hsome

theorem count_flatten_eq_sum {α : Type*} [BEq α] (ls : List (List α)) (a : α) :
    ls.flatten.count a = (ls.map fun l => l.count a).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [List.flatten_cons, List.count_append, ih]

/-- Bundle of bit-arena slices for a serialized `MultiMphfData`. -/
structure MultiMphfLayout (enc : List Bool) (M : MultiMphfData) (L B_p2 B_dir : ℕ) where
  /-- Bit offset of encoded `offBits`. -/
  offOff : ℕ
  /-- Bit offset of encoded `occBits`. -/
  offOcc : ℕ
  /-- Bit offset of encoded `hasPair`. -/
  offHp : ℕ
  /-- Bit offset of encoded `isHeavy`. -/
  offIh : ℕ
  /-- Bit offset of packed `smallSeeds`. -/
  offSs : ℕ
  /-- Bit offset of packed `heavySeeds`. -/
  offHs : ℕ
  /-- Bit offset of `deltaAll`. -/
  offDelta : ℕ
  /-- Bit offset of packed `dirSize`. -/
  offDirSize : ℕ
  /-- Bit offset of packed `dirMult`. -/
  offDirMult : ℕ
  /-- Bit offset of packed `dirOffOneBase`. -/
  offDirOffOne : ℕ
  /-- Bit offset of packed `dirOccRankBase`. -/
  offDirOccRk : ℕ
  /-- Bit offset of packed `dirBucketBase`. -/
  offDirBkt : ℕ
  /-- Bit offset of packed `dirDeltaOff`. -/
  offDirDOff : ℕ
  /-- Bit offset of packed `dirDeltaW`. -/
  offDirDW : ℕ
  hoff : HasSlice enc offOff (encodeDense (max 1 M.offBits.length) (listToFinBoolNE M.offBits))
  hocc : HasSlice enc offOcc (encodeDense (max 1 M.occBits.length) (listToFinBoolNE M.occBits))
  hhp : HasSlice enc offHp (encodeDense (max 1 M.hasPair.length) (listToFinBoolNE M.hasPair))
  hih : HasSlice enc offIh (encodeDense (max 1 M.isHeavy.length) (listToFinBoolNE M.isHeavy))
  hss : HasSlice enc offSs (encodeArray (2 * mphfSeedW L) M.smallSeeds)
  hhs : HasSlice enc offHs (encodeArray B_p2 M.heavySeeds)
  hdelta : HasSlice enc offDelta M.deltaAll
  hdirSize : HasSlice enc offDirSize (encodeArray B_dir M.dirSize)
  hdirMult : HasSlice enc offDirMult (encodeArray B_dir M.dirMult)
  hdirOffOne : HasSlice enc offDirOffOne (encodeArray B_dir M.dirOffOneBase)
  hdirOccRk : HasSlice enc offDirOccRk (encodeArray B_dir M.dirOccRankBase)
  hdirBkt : HasSlice enc offDirBkt (encodeArray B_dir M.dirBucketBase)
  hdirDOff : HasSlice enc offDirDOff (encodeArray B_dir M.dirDeltaOff)
  hdirDW : HasSlice enc offDirDW (encodeArray B_dir M.dirDeltaW)

theorem evalDenseCall {w S_work N : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {fn eBase eHb eArg : RamExpr} {base arg res : ℕ}
    (h1 : evalExpr w enc S_work scratch text env eBase = some (base, 1))
    (h2 : evalExpr w enc S_work scratch text (Function.update env regDenseBase base) eHb =
      some (denseHb N, 1))
    (h3 : ∃ t3, evalExpr w enc S_work scratch text
      (Function.update (Function.update env regDenseBase base) regDenseHb (denseHb N)) eArg =
      some (arg, t3))
    (hFn : ∀ env' : ℕ → ℕ,
      env' regDenseBase = base → env' regDenseHb = denseHb N → env' regDenseArg = arg →
      ∃ t ≤ fn.stepBound, evalExpr w enc S_work scratch text env' fn = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (callDense fn eBase eHb eArg) = some (res, t) := by
  obtain ⟨t3, ht3⟩ := h3
  set env3 := Function.update (Function.update (Function.update env regDenseBase base)
    regDenseHb (denseHb N)) regDenseArg arg
  obtain ⟨t4, _, ht4⟩ := hFn env3
    (by dsimp only [env3]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_self])
    (by dsimp only [env3]; rw [Function.update_of_ne (by decide), Function.update_self])
    (by dsimp only [env3]; rw [Function.update_self])
  exact evalExpr_callDense h1 h2 ht3 ht4

end Papers.arxiv_1811_01248
