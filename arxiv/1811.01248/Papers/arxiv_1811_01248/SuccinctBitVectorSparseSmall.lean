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

public import Papers.arxiv_1811_01248.SuccinctBitVectorMphfQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Popcount Sparse Regime for Succinct Bitvectors (Lemma 2)

This module formalizes the small-popcount sparse branch (`1 ≤ popcount f < 2 ^ denseThresholdL`,
`popcount f < n`) of Lemma 2 (`lemma:rrr`, `main.tex:171-174`) in Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), storing sorted 1-positions
in width `Nat.log 2 n + 1` together with a 1-level FKS perfect hash table indexed via a Chebyshev
injective prime.

## Main definitions

* `Papers.arxiv_1811_01248.sparseSmallConst`: fixed constant absorbing all `m < 2^denseThresholdL`
  overhead terms.
* `Papers.arxiv_1811_01248.sparseSmallSelectExpr`: fixed Word-RAM `select` expression.
* `Papers.arxiv_1811_01248.sparseSmallPartialRankExpr`: fixed Word-RAM `partialRank` expression.

## Main results

* `Papers.arxiv_1811_01248.exists_sparseSmall_encoding`: encoding occupying at most
  `log₂ C(n, m) + 20 * log₂(log₂(n + 16) + 4) + sparseSmallConst` bits with exact `O(1)` Word-RAM
  `select` and `partialRank`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Word-RAM expressions for the small-popcount sparse branch -/

/-- Fixed additive constant absorbing all `m < 2 ^ denseThresholdL` terms in the small-`m` sparse
regime. -/
def sparseSmallConst : ℕ :=
  2 ^ (3 * denseThresholdL)

private def regS0 : ℕ := 10
private def regS1 : ℕ := 11
private def regS2 : ℕ := 12
private def regS3 : ℕ := 13
private def regS4 : ℕ := 14
private def regS5 : ℕ := 15
private def regS6 : ℕ := 16
private def regS7 : ℕ := 17
private def regS8 : ℕ := 18
private def regS9 : ℕ := 19
private def regS10 : ℕ := 20

/-- Fixed Word-RAM expression computing `selPos f k` (`1 ≤ k ≤ m`) on the small-`m` sparse
encoding (`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = k`). -/
def sparseSmallSelectExpr : RamExpr :=
  -- S0 = B_hdr, S1 = hdrBase = base + hb, S2 = B_pos = hdr[0], S3 = base + offPos = base + hdr[5]
  RamExpr.letIn regS0 (.readBits (.var regDenseBase) (.var regDenseHb))
    (RamExpr.letIn regS1 (eAdd (.var regDenseBase) (.var regDenseHb))
      (RamExpr.letIn regS2 (eReadArr (.var regS1) (.const 0) (.var regS0))
        (RamExpr.letIn regS3
          (eAdd (.var regDenseBase) (eReadArr (.var regS1) (.const 5) (.var regS0)))
          (eReadArr (.var regS3) (eSub (.var regDenseArg) (.const 1)) (.var regS2)))))

/-- Fixed Word-RAM expression computing `partialRankVal f pos` (`pos < n`) on the small-`m` sparse
encoding (`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = pos`). -/
def sparseSmallPartialRankExpr : RamExpr :=
  -- Header words: [0: B_pos, 1: B_rank, 2: p, 3: a, 4: tbl, 5: offPos, 6: offHt]
  RamExpr.letIn regS0 (.readBits (.var regDenseBase) (.var regDenseHb))
    (RamExpr.letIn regS1 (eAdd (.var regDenseBase) (.var regDenseHb))
      (RamExpr.letIn regS2 (eReadArr (.var regS1) (.const 0) (.var regS0))
        (RamExpr.letIn regS3 (eReadArr (.var regS1) (.const 1) (.var regS0))
          (RamExpr.letIn regS4 (eReadArr (.var regS1) (.const 2) (.var regS0))
            (RamExpr.letIn regS5 (eReadArr (.var regS1) (.const 3) (.var regS0))
              (RamExpr.letIn regS6 (eReadArr (.var regS1) (.const 4) (.var regS0))
                (RamExpr.letIn regS7
                  (eAdd (.var regDenseBase) (eReadArr (.var regS1) (.const 5) (.var regS0)))
                  (RamExpr.letIn regS8
                    (eAdd (.var regDenseBase) (eReadArr (.var regS1) (.const 6) (.var regS0)))
                    (RamExpr.letIn regS9
                      (eMod (eMod (eMul (.var regS5) (eMod (.var regDenseArg) (.var regS4)))
                        (.var regS4)) (.var regS6))
                      (RamExpr.letIn regS10 (eReadArr (.var regS8) (.var regS9) (.var regS3))
                        (.ite (.eq (.var regS10) (.const 0)) (.const 0)
                          (.ite (.eq (eReadArr (.var regS7) (eSub (.var regS10) (.const 1))
                              (.var regS2)) (.var regDenseArg))
                            (.var regS10) (.const 0)))))))))))))

/-! ## Small-`m` sparse encoding existence, space bound, and `O(1)` Word-RAM queries -/

private theorem selPos_inj {n : ℕ} (f : Fin n → Bool) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ popcount f) (hj1 : 1 ≤ j) (hj2 : j ≤ popcount f)
    (heq : selPos f i = selPos f j) : i = j := by
  have h1 := select1_eq_some_selPos f hi1 hi2
  have h2 := select1_eq_some_selPos f hj1 hj2
  have hs1 := (select1_eq_some_iff f i ⟨selPos f i, selPos_lt f hi1 hi2⟩).mp h1
  have hs2 := (select1_eq_some_iff f j ⟨selPos f j, selPos_lt f hj1 hj2⟩).mp h2
  have hfin : (⟨selPos f i, selPos_lt f hi1 hi2⟩ : Fin n) = ⟨selPos f j, selPos_lt f hj1 hj2⟩ :=
    Fin.ext heq
  rw [← hs1.2, ← hs2.2, hfin]

private theorem partialRankVal_eq_of_selPos {n : ℕ} (f : Fin n → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) :
    partialRankVal f ⟨selPos f k, selPos_lt f hk1 hk2⟩ = k := by
  have h1 := select1_eq_some_selPos f hk1 hk2
  have hs := (select1_eq_some_iff f k ⟨selPos f k, selPos_lt f hk1 hk2⟩).mp h1
  have hpr : partialRank1 f ⟨selPos f k, selPos_lt f hk1 hk2⟩ = some k := by
    rw [partialRank1_apply, hs.1, hs.2]; simp
  exact (((partialRankVal_eq_iff f ⟨selPos f k, selPos_lt f hk1 hk2⟩ k).1).mp hpr).2

private theorem exists_selPos_of_true {n : ℕ} (f : Fin n → Bool) (pos : Fin n)
    (hpos : f pos = true) :
    ∃ k, 1 ≤ k ∧ k ≤ popcount f ∧ selPos f k = pos.1 ∧ partialRankVal f pos = k := by
  set k := rank1 f pos.1
  have hk1 : 1 ≤ k := rank1_pos_of_true f hpos
  have hk2 : k ≤ popcount f := rank1_le_popcount f pos.1
  have hsel1 : select1 f k = some pos := (select1_eq_some_iff f k pos).mpr ⟨hpos, rfl⟩
  have hsel2 : select1 f k = some ⟨selPos f k, selPos_lt f hk1 hk2⟩ :=
    select1_eq_some_selPos f hk1 hk2
  have hfin : (⟨selPos f k, selPos_lt f hk1 hk2⟩ : Fin n) = pos :=
    Option.some.inj (hsel2.symm.trans hsel1)
  have hpr : partialRank1 f pos = some k := by rw [partialRank1_apply, hpos]; simp [k]
  exact ⟨k, hk1, hk2, congrArg Fin.val hfin,
    (((partialRankVal_eq_iff f pos k).1).mp hpr).2⟩

private theorem pow_add_le_pow_three_dense {m : ℕ} (hm_lt : m < 2 ^ denseThresholdL) :
    1000 * m ^ 2 * (Nat.log 2 m + 20) + 1000 ≤ sparseSmallConst := by
  have hL : denseThresholdL = 2 ^ 26 := denseThresholdL_eq
  have hlog : Nat.log 2 m ≤ denseThresholdL := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) hm0).mpr hm_lt)
  have h1 : 1000 * (Nat.log 2 m + 20) + 1000 ≤ 2 ^ denseThresholdL := by
    have h2 : 1000 * (denseThresholdL + 20) + 1000 ≤ 2 ^ 40 := by rw [hL]; norm_num
    have h3 : 2 ^ 40 ≤ 2 ^ denseThresholdL :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hL]; norm_num)
    omega
  have hm2 : m ^ 2 ≤ (2 ^ denseThresholdL) ^ 2 := Nat.pow_le_pow_left hm_lt.le 2
  have h3pow : sparseSmallConst = (2 ^ denseThresholdL) ^ 2 * 2 ^ denseThresholdL := by
    rw [sparseSmallConst, show 3 * denseThresholdL = denseThresholdL * 2 + denseThresholdL by ring,
      Nat.pow_add, Nat.pow_mul]
  rw [h3pow]
  have hpos : 1 ≤ (2 ^ denseThresholdL) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
  calc 1000 * m ^ 2 * (Nat.log 2 m + 20) + 1000
      = m ^ 2 * (1000 * (Nat.log 2 m + 20)) + 1000 := by ring
    _ ≤ (2 ^ denseThresholdL) ^ 2 * (1000 * (Nat.log 2 m + 20)) +
          (2 ^ denseThresholdL) ^ 2 * 1000 := by
        have ha := Nat.mul_le_mul_right (1000 * (Nat.log 2 m + 20)) hm2
        have hb : 1000 ≤ (2 ^ denseThresholdL) ^ 2 * 1000 := Nat.le_mul_of_pos_left _ hpos
        exact Nat.add_le_add ha hb
    _ = (2 ^ denseThresholdL) ^ 2 * (1000 * (Nat.log 2 m + 20) + 1000) := by ring
    _ ≤ (2 ^ denseThresholdL) ^ 2 * 2 ^ denseThresholdL := Nat.mul_le_mul_left _ h1

/-- Small-popcount sparse succinct bitvector structure (`1 ≤ popcount f < 2 ^ denseThresholdL`,
`popcount f < n`): occupies at most `log₂ C(n, popcount f) + 20 * log₂(log₂(n + 16) + 4) +
sparseSmallConst` bits and supports `select` and `partialRank` in universal constant Word-RAM
steps. -/
theorem exists_sparseSmall_encoding {n : ℕ} (f : Fin n → Bool)
    (hm1 : 1 ≤ popcount f) (hmn : popcount f < n)
    (hm_small : Nat.log 2 (popcount f) < denseThresholdL) :
    ∃ payload : List Bool,
      ((payload.length : ℝ) ≤
        Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
          20 * Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) +
          (sparseSmallConst : ℝ)) ∧
      (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
        {env : ℕ → ℕ},
        2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w → enc.length + 16 < 2 ^ w →
        HasSlice enc base payload →
        env regDenseBase = base → env regDenseHb = denseHb n →
        (∀ k, 1 ≤ k → k ≤ popcount f → env regDenseArg = k →
          ∃ t ≤ sparseSmallSelectExpr.stepBound,
            evalExpr w enc S_work scratch text env sparseSmallSelectExpr =
              some (selPos f k, t)) ∧
        (∀ pos (hpos : pos < n), env regDenseArg = pos →
          ∃ t ≤ sparseSmallPartialRankExpr.stepBound,
            evalExpr w enc S_work scratch text env sparseSmallPartialRankExpr =
              some (partialRankVal f ⟨pos, hpos⟩, t))) := by
  classical
  set m := popcount f
  have hm_lt_pow : m < 2 ^ denseThresholdL :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mp hm_small
  set B_pos := Nat.log 2 n + 1
  set B_rank := Nat.log 2 m + 1
  set tbl := m ^ 2 + 1
  set S : Finset ℕ := (Finset.range m).image fun i => selPos f (i + 1)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have := selPos_inj f (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hS_lt : ∀ x ∈ S, x < n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact selPos_lt f (by omega) (by have := Finset.mem_range.mp hi; omega)
  obtain ⟨p, hp_prime, hp_le, hp_inj⟩ := exists_injective_prime S (U := n) hS_lt
  rw [hS_card] at hp_le
  set Smod : Finset ℕ := S.image (· % p)
  have hSmod_card : Smod.card = m := by
    rw [Finset.card_image_of_injOn hp_inj, hS_card]
  have hSmod_lt : ∀ y ∈ Smod, y < p := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mod_lt x hp_prime.pos
  obtain ⟨a, ha1, hap, ha_inj⟩ := exists_fks_level1_inj Smod hp_prime hSmod_lt
    (by omega : 1 ≤ tbl) (by rw [hSmod_card]; omega)
  have hhash_inj : Set.InjOn (fun x => ((a * (x % p)) % p) % tbl) (S : Set ℕ) := by
    intro x hx y hy heq
    have hxy := ha_inj (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) heq
    exact hp_inj hx hy hxy
  -- Header bit-width `B_hdr`
  set B_hdr := max (Nat.log 2 p + 1) (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 12)
  have hp_lt_Bhdr : p < 2 ^ B_hdr :=
    lt_of_lt_of_le (lt_two_pow_log_succ p) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hBhdr_le_bound : B_hdr ≤ 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 22 := by
    have hlogp : Nat.log 2 p + 1 ≤ 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 22 := by
      have h1 : 2 ^ 20 < 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 21) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 : 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2) <
          2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 21) := by
        have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := lt_two_pow_log_succ m
        have hln_lt : Nat.log 2 n + 1 < 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 1) :=
          lt_two_pow_log_succ _
        have hm2_lt : m ^ 2 < 2 ^ (2 * Nat.log 2 m + 2) := by
          have := Nat.pow_lt_pow_left hm_lt (by norm_num : 2 ≠ 0)
          rwa [← Nat.pow_mul, show (Nat.log 2 m + 1) * 2 = 2 * Nat.log 2 m + 2 by ring] at this
        have hmul : m ^ 2 * (Nat.log 2 n + 1) <
            2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 3) := by
          have h := Nat.mul_lt_mul'' hm2_lt hln_lt
          rwa [← Nat.pow_add, show 2 * Nat.log 2 m + 2 + (Nat.log 2 (Nat.log 2 n + 1) + 1) =
            2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 3 by ring] at h
        have hpow_ge : 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 3) * 2 ^ 18 =
            2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 21) := by
          rw [← Nat.pow_add]
        have hpos : 1 ≤ 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 3) :=
          Nat.one_le_two_pow
        have : 2 ^ 18 = 262144 := by norm_num
        omega
      have hplt : p < 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 21) :=
        lt_of_le_of_lt hp_le (max_lt h1 h2)
      have := (Nat.log_lt_iff_lt_pow (by norm_num) hp_prime.ne_zero).mpr hplt
      omega
    exact max_le hlogp (by omega)
  -- Concrete arrays
  set posArr : List ℕ := (List.range m).map fun i => selPos f (i + 1)
  set htArr : List ℕ := (List.range tbl).map fun slot =>
    if h : ∃ i < m, ((a * (selPos f (i + 1) % p)) % p) % tbl = slot then h.choose + 1 else 0
  set offPos := denseHb n + 7 * B_hdr
  set offHt := offPos + m * B_pos
  set hdr : List ℕ := [B_pos, B_rank, p, a, tbl, offPos, offHt]
  set payload : List Bool :=
    encodeNat (denseHb n) B_hdr ++ encodeArray B_hdr hdr ++
      encodeArray B_pos posArr ++ encodeArray B_rank htArr
  have hlen_payload : payload.length =
      denseHb n + 7 * B_hdr + m * B_pos + tbl * B_rank := by
    simp [payload, length_encodeNat, length_encodeArray, hdr, posArr, htArr, Nat.add_assoc]
  -- Space bound
  refine ⟨payload, ?_, ?_⟩
  · have hch_ge := logb_two_choose_ge hm1 hmn
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_div : Real.logb 2 ((n : ℝ) / (m : ℝ)) = Real.logb 2 (n : ℝ) - Real.logb 2 (m : ℝ) :=
      Real.logb_div hn_posR.ne' hm_posR.ne'
    have hnat_log_n : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast two_pow_log_le (by omega : 0 < n)
      calc (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
    have hlog_m_le : Real.logb 2 (m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by
        exact_mod_cast (lt_two_pow_log_succ m).le
      calc Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 m + 1)) :=
              Real.logb_le_logb_of_le (by norm_num) hm_posR h2
        _ = (Nat.log 2 m : ℝ) + 1 := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
    have hlog_m1_le : Real.logb 2 ((m : ℝ) + 1) ≤ (m : ℝ) := by
      have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
        have hnat : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
        exact_mod_cast hnat
      calc Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
        _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hle_exp : (m : ℝ) ^ 2 / (n : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hn_posR]
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn.le
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq _
        _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hmnR hm_posR.le
    have hexp_pos : (0 : ℝ) < Real.logb 2 (Real.exp 1) := logb_two_exp_one_pos
    have hexp_lt : Real.logb 2 (Real.exp 1) < 1.443 := logb_two_exp_one_lt
    have hmBpos_le : (m : ℝ) * (B_pos : ℝ) ≤
        Real.logb 2 (Nat.choose n m : ℝ) + (m : ℝ) * ((Nat.log 2 m : ℝ) + 3) + 2 := by
      rw [hlog_div] at hch_ge
      have h1 : (m : ℝ) * (Nat.log 2 n : ℝ) ≤ (m : ℝ) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hnat_log_n hm_posR.le
      have h2 : (m : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog_m_le hm_posR.le
      have h3 : ((m : ℝ) ^ 2 / (n : ℝ)) * Real.logb 2 (Real.exp 1) ≤
          (m : ℝ) * Real.logb 2 (Real.exp 1) :=
        mul_le_mul_of_nonneg_right hle_exp hexp_pos.le
      have hBpos_cast : (B_pos : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [B_pos]
      rw [hBpos_cast]
      linarith
    -- Bound `denseHb n + 7 * log₂(log₂ n + 1)` by `20 * logb 2 (log 2 (n + 16) + 4) + 20`
    have hloglog : ((denseHb n + 7 * Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
        20 * Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) + 20 := by
      have hln_le : Nat.log 2 n ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
      have hhb_le : denseHb n ≤ Nat.log 2 (Nat.log 2 (n + 16) + 4) + 7 := by
        rw [denseHb_eq]
        have harg : 4 * Nat.log 2 (n + 16) + 64 ≤ 16 * (Nat.log 2 (n + 16) + 4) := by omega
        have h1 : Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) ≤
            Nat.log 2 (16 * (Nat.log 2 (n + 16) + 4)) := Nat.log_mono_right harg
        have h2 : Nat.log 2 (16 * (Nat.log 2 (n + 16) + 4)) ≤
            4 + Nat.log 2 (Nat.log 2 (n + 16) + 4) := by
          have hlt : 16 * (Nat.log 2 (n + 16) + 4) <
              2 ^ (4 + Nat.log 2 (Nat.log 2 (n + 16) + 4) + 1) := by
            have h1' := lt_two_pow_log_succ (Nat.log 2 (n + 16) + 4)
            have hpow : 2 ^ (4 + Nat.log 2 (Nat.log 2 (n + 16) + 4) + 1) =
                16 * 2 ^ (Nat.log 2 (Nat.log 2 (n + 16) + 4) + 1) := by
              rw [show 4 + Nat.log 2 (Nat.log 2 (n + 16) + 4) + 1 =
                4 + (Nat.log 2 (Nat.log 2 (n + 16) + 4) + 1) by omega, Nat.pow_add]
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_left h1' (by norm_num)
          exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
        omega
      have hll_le : Nat.log 2 (Nat.log 2 n + 1) ≤ Nat.log 2 (Nat.log 2 (n + 16) + 4) :=
        Nat.log_mono_right (by omega)
      have hnat_log_ll : (Nat.log 2 (Nat.log 2 (n + 16) + 4) : ℝ) ≤
          Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) := by
        have h2 : (2 : ℝ) ^ Nat.log 2 (Nat.log 2 (n + 16) + 4) ≤
            ((Nat.log 2 (n + 16) + 4 : ℕ) : ℝ) := by
          exact_mod_cast two_pow_log_le (by omega : 0 < Nat.log 2 (n + 16) + 4)
        push_cast at h2
        calc (Nat.log 2 (Nat.log 2 (n + 16) + 4) : ℝ)
            = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (Nat.log 2 (n + 16) + 4)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          _ ≤ Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      have hnn : 0 ≤ Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 16))])
      have hnat_sum : denseHb n + 7 * Nat.log 2 (Nat.log 2 n + 1) ≤
          8 * Nat.log 2 (Nat.log 2 (n + 16) + 4) + 7 := by omega
      have hR : ((denseHb n + 7 * Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
          8 * (Nat.log 2 (Nat.log 2 (n + 16) + 4) : ℝ) + 7 := by exact_mod_cast hnat_sum
      linarith
    have hconst_nat : 7 * (2 * Nat.log 2 m + 22) + tbl * B_rank + m * (Nat.log 2 m + 3) + 30 ≤
        sparseSmallConst := by
      have h1 := pow_add_le_pow_three_dense hm_lt_pow
      have htbl_le : tbl * B_rank ≤ 2 * m ^ 2 * (Nat.log 2 m + 20) := by
        have : tbl ≤ 2 * m ^ 2 := by dsimp [tbl]; nlinarith
        exact Nat.mul_le_mul this (by dsimp [B_rank]; omega)
      have hm_le_m2 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      have hmlog : m * (Nat.log 2 m + 3) ≤ m ^ 2 * (Nat.log 2 m + 20) :=
        Nat.mul_le_mul hm_le_m2 (by omega)
      have h14 : 14 * Nat.log 2 m ≤ 14 * (m ^ 2 * (Nat.log 2 m + 20)) := by
        have hpos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
        have hle : Nat.log 2 m ≤ m ^ 2 * (Nat.log 2 m + 20) :=
          (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hpos)
        exact Nat.mul_le_mul_left 14 hle
      have htot : 7 * (2 * Nat.log 2 m + 22) + tbl * B_rank + m * (Nat.log 2 m + 3) + 30 ≤
          1000 * m ^ 2 * (Nat.log 2 m + 20) + 1000 := by
        calc 7 * (2 * Nat.log 2 m + 22) + tbl * B_rank + m * (Nat.log 2 m + 3) + 30
            = 14 * Nat.log 2 m + tbl * B_rank + m * (Nat.log 2 m + 3) + 184 := by ring
          _ ≤ 14 * (m ^ 2 * (Nat.log 2 m + 20)) + 2 * m ^ 2 * (Nat.log 2 m + 20) +
                m ^ 2 * (Nat.log 2 m + 20) + 184 := by omega
          _ = 17 * (m ^ 2 * (Nat.log 2 m + 20)) + 184 := by ring
          _ ≤ 1000 * (m ^ 2 * (Nat.log 2 m + 20)) + 1000 := by omega
          _ = 1000 * m ^ 2 * (Nat.log 2 m + 20) + 1000 := by ring
      exact htot.trans h1
    have hlen_split : payload.length ≤
        m * B_pos + (denseHb n + 7 * Nat.log 2 (Nat.log 2 n + 1)) +
          (7 * (2 * Nat.log 2 m + 22) + tbl * B_rank) := by
      rw [hlen_payload]; omega
    have hlenR : (payload.length : ℝ) ≤
        (m : ℝ) * (B_pos : ℝ) + ((denseHb n + 7 * Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) +
          ((7 * (2 * Nat.log 2 m + 22) + tbl * B_rank : ℕ) : ℝ) := by exact_mod_cast hlen_split
    have hconstR : ((7 * (2 * Nat.log 2 m + 22) + tbl * B_rank : ℕ) : ℝ) +
        (m : ℝ) * ((Nat.log 2 m : ℝ) + 3) + 22 ≤ (sparseSmallConst : ℝ) := by
      have hcast :
          ((7 * (2 * Nat.log 2 m + 22) + tbl * B_rank : ℕ) : ℝ) +
            ((m * (Nat.log 2 m + 3) : ℕ) : ℝ) + 30 ≤ (sparseSmallConst : ℝ) := by
        exact_mod_cast hconst_nat
      have hm_eq : ((m * (Nat.log 2 m + 3) : ℕ) : ℝ) = (m : ℝ) * ((Nat.log 2 m : ℝ) + 3) := by
        push_cast; ring
      linarith
    linarith
  · -- `O(1)` Word-RAM queries
    intro w S_work base enc scratch text env hw henc hs eBase eHb
    let evV := @evalDenseVar w S_work enc scratch text
    let evC := @evalDenseConst w S_work enc scratch text
    have hw4 : 64 * (n + 16) ^ 4 ≤ 2 ^ w := by
      have h1 : 64 ≤ 2 ^ 44 := by norm_num
      have h2 : (n + 16) ^ 4 ≤ (n + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact (Nat.mul_le_mul h1 h2).trans hw
    have hw1 : 1 ≤ w := by
      have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
        (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw4)
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
    have hhb_w : denseHb n ≤ w := denseHb_le_w hw4
    have hhb_lt : denseHb n < 2 ^ w := lt_of_le_of_lt hhb_w Nat.lt_two_pow_self
    have henc_w : enc.length < 2 ^ w := by omega
    have hbase_w : base < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hs.le_length henc_w)
    have h10_w : 10 < 2 ^ w := by
      have : 64 * 16 ^ 4 ≤ 2 ^ w := le_trans (Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw4
      omega
    -- Header width bounds: `B_hdr < 2 ^ denseHb n` and `B_hdr ≤ w`
    have hBhdr_lt_hb : B_hdr < 2 ^ denseHb n := by
      have h1 : 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 22 <
          4 * Nat.log 2 (n + 16) + 64 := by
        have hlm : Nat.log 2 m ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
        have hll : Nat.log 2 (Nat.log 2 n + 1) ≤ Nat.log 2 (n + 16) + 1 := by
          have ha : Nat.log 2 (Nat.log 2 n + 1) ≤ Nat.log 2 n + 1 := Nat.log_le_self _ _
          have hb : Nat.log 2 n ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
          omega
        omega
      have h2 : 4 * Nat.log 2 (n + 16) + 64 < 2 ^ denseHb n := by
        rw [denseHb_eq]
        calc 4 * Nat.log 2 (n + 16) + 64
            < 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) := lt_two_pow_log_succ _
          _ ≤ 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hBhdr_le_w : B_hdr ≤ w := by
      have hlogn : 6 * Nat.log 2 (n + 16) + 44 ≤ w := by
        have hpow : 2 ^ (6 * Nat.log 2 (n + 16) + 44) ≤ 2 ^ w := by
          have h1 : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
          have h2 : 2 ^ (6 * Nat.log 2 (n + 16)) ≤ (n + 16) ^ 6 := by
            rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left h1 6
          calc 2 ^ (6 * Nat.log 2 (n + 16) + 44)
              = 2 ^ 44 * 2 ^ (6 * Nat.log 2 (n + 16)) := by rw [Nat.pow_add, Nat.mul_comm]
            _ ≤ 2 ^ 44 * (n + 16) ^ 6 := Nat.mul_le_mul_left _ h2
            _ ≤ 2 ^ w := hw
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      have hlm : Nat.log 2 m ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
      have hll : Nat.log 2 (Nat.log 2 n + 1) ≤ Nat.log 2 (n + 16) + 1 := by
        have := Nat.log_le_self 2 (Nat.log 2 n + 1)
        have := Nat.log_mono_right (b := 2) (show n ≤ n + 16 by omega)
        omega
      omega
    have hBhdr_w : B_hdr < 2 ^ w := lt_of_le_of_lt hBhdr_le_w Nat.lt_two_pow_self
    have hBpos_le_w : B_pos ≤ w := by
      have h1 : Nat.log 2 n ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
      have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 16) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 ((two_pow_log_le (by omega : 0 < n)).trans (by omega))
      have h3 : 2 * (n + 16) ≤ 2 ^ w := by
        have := Nat.le_self_pow (by norm_num : 4 ≠ 0) (n + 16); omega
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h2.trans h3)
    have hBpos_w : B_pos < 2 ^ w := lt_of_le_of_lt hBpos_le_w Nat.lt_two_pow_self
    have hBrank_le_w : B_rank ≤ w := by
      have : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn.le
      omega
    have hBrank_w : B_rank < 2 ^ w := lt_of_le_of_lt hBrank_le_w Nat.lt_two_pow_self
    -- Every header entry `< 2 ^ B_hdr`
    have hBpos_lt : B_pos < 2 ^ B_hdr := by
      have h1 : B_pos < 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 1) := lt_two_pow_log_succ _
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
        (le_trans (by omega) (le_max_right _ _)))
    have hBrank_lt : B_rank < 2 ^ B_hdr := by
      have : B_rank ≤ B_pos := by
        have := Nat.log_mono_right (b := 2) hmn.le; omega
      omega
    have htbl_lt : tbl < 2 ^ B_hdr := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := lt_two_pow_log_succ m
      have hm2_lt : m ^ 2 < 2 ^ (2 * Nat.log 2 m + 2) := by
        have := Nat.pow_lt_pow_left hm_lt (by norm_num : 2 ≠ 0)
        rwa [← Nat.pow_mul, show (Nat.log 2 m + 1) * 2 = 2 * Nat.log 2 m + 2 by ring] at this
      have h1 : tbl < 2 ^ (2 * Nat.log 2 m + 3) := by
        dsimp only [tbl]
        have hpow : 2 ^ (2 * Nat.log 2 m + 3) = 2 * 2 ^ (2 * Nat.log 2 m + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have : 1 ≤ 2 ^ (2 * Nat.log 2 m + 2) := Nat.one_le_two_pow
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
        (le_trans (by omega) (le_max_right _ _)))
    have hoffHt_lt : offHt < 2 ^ B_hdr := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := lt_two_pow_log_succ m
      have hbp_lt : B_pos < 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 1) := lt_two_pow_log_succ _
      have hmB_lt : m * B_pos < 2 ^ (Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 2) := by
        have := Nat.mul_lt_mul'' hm_lt hbp_lt
        rwa [← Nat.pow_add, show Nat.log 2 m + 1 + (Nat.log 2 (Nat.log 2 n + 1) + 1) =
          Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 2 by ring] at this
      have hhb_lt_B : denseHb n ≤ 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 6) := by
        have htight : denseHb n ≤ Nat.log 2 (Nat.log 2 n + 1) + 12 := by
          rw [denseHb_eq]
          have h16 : Nat.log 2 (n + 16) ≤ Nat.log 2 n + 5 := by
            have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := lt_two_pow_log_succ n
            have hn1 : 1 ≤ n := by omega
            have h2pow : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_two_pow
            have hlt : n + 16 < 2 ^ (Nat.log 2 n + 6) := by
              have : 2 ^ (Nat.log 2 n + 6) = 32 * 2 ^ (Nat.log 2 n + 1) := by
                rw [show Nat.log 2 n + 6 = 5 + (Nat.log 2 n + 1) by omega, Nat.pow_add]
              omega
            exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
          have harg : 4 * Nat.log 2 (n + 16) + 64 ≤ 128 * (Nat.log 2 n + 1) := by omega
          have hmono : Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) ≤
              Nat.log 2 (128 * (Nat.log 2 n + 1)) := Nat.log_mono_right harg
          have hmul : Nat.log 2 (128 * (Nat.log 2 n + 1)) ≤ 7 + Nat.log 2 (Nat.log 2 n + 1) := by
            have hlt : 128 * (Nat.log 2 n + 1) < 2 ^ (7 + Nat.log 2 (Nat.log 2 n + 1) + 1) := by
              have h1' := lt_two_pow_log_succ (Nat.log 2 n + 1)
              have hpow : 2 ^ (7 + Nat.log 2 (Nat.log 2 n + 1) + 1) =
                  128 * 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 1) := by
                rw [show 7 + Nat.log 2 (Nat.log 2 n + 1) + 1 =
                  7 + (Nat.log 2 (Nat.log 2 n + 1) + 1) by omega, Nat.pow_add]
              rw [hpow]; exact Nat.mul_lt_mul_of_pos_left h1' (by norm_num)
            exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
          omega
        have hlin : Nat.log 2 (Nat.log 2 n + 1) + 12 ≤ 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 6) := by
          have h6 : 64 ≤ 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 6) :=
            le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hhalf : 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 6) =
              2 * 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 5) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hlt5 : Nat.log 2 (Nat.log 2 n + 1) + 5 < 2 ^ (Nat.log 2 (Nat.log 2 n + 1) + 5) :=
            Nat.lt_two_pow_self
          omega
        exact htight.trans hlin
      have h7B : 7 * B_hdr < 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 10) := by
        have h1 : 7 * (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 22) ≤
            14 * (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 11) := by omega
        have h2 : 14 * (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 11) <
            2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 10) := by
          set k := 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1)
          have hpow : 2 ^ (k + 10) = 1024 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
          have hk : k < 2 ^ k := Nat.lt_two_pow_self
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        omega
      have hsum : offHt < 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1) + 12) := by
        set k := 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 n + 1)
        have h1 : denseHb n ≤ 2 ^ (k + 6) :=
          hhb_lt_B.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : m * B_pos < 2 ^ (k + 2) :=
          lt_of_lt_of_le hmB_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h3 : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by rw [Nat.pow_add]; ring
        have h4 : 2 ^ (k + 6) ≤ 2 ^ (k + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : 2 ^ (k + 2) ≤ 2 ^ (k + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
        dsimp only [offHt, offPos]; omega
      exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    -- Extract the 4 slices of `payload`
    have hs123 : HasSlice enc base (encodeNat (denseHb n) B_hdr ++ encodeArray B_hdr hdr ++
        encodeArray B_pos posArr) := hasSlice_left hs
    have hs12 : HasSlice enc base (encodeNat (denseHb n) B_hdr ++ encodeArray B_hdr hdr) :=
      hasSlice_left hs123
    have hs_bhdr : HasSlice enc base (encodeNat (denseHb n) B_hdr) := hasSlice_left hs12
    have hs_hdr : HasSlice enc (base + denseHb n) (encodeArray B_hdr hdr) := by
      have h := hasSlice_right hs12; rwa [length_encodeNat] at h
    have hs_pos : HasSlice enc (base + offPos) (encodeArray B_pos posArr) := by
      have h := hasSlice_right hs123
      rwa [List.length_append, length_encodeNat, length_encodeArray] at h
    have hs_ht : HasSlice enc (base + offHt) (encodeArray B_rank htArr) := by
      have h := hasSlice_right hs
      rw [List.length_append, List.length_append, length_encodeNat, length_encodeArray,
        length_encodeArray] at h
      simpa only [hdr, posArr, List.length_cons, List.length_nil, List.length_map,
        List.length_range, offHt, offPos] using h
    have hhdr_base_w : base + denseHb n < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hs_hdr.le_length henc_w)
    have hpos_base_w : base + offPos < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hs_pos.le_length henc_w)
    have hht_base_w : base + offHt < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hs_ht.le_length henc_w)
    -- Shared prefix evaluation: load `B_hdr` into `S0`, `base + hb` into `S1`, `B_pos` into `S2`
    have evS0 : evalExpr w enc S_work scratch text env
        (.readBits (.var regDenseBase) (.var regDenseHb)) = some (B_hdr, 1 + 1 + 1) := by
      have h := evalExpr_readBits (evV eBase hbase_w) (evV eHb hhb_lt) hhb_w
        (by have := hs_bhdr.le_length; rw [length_encodeNat] at this; exact this)
      rwa [hasSlice_readBits_encodeNat hs_bhdr hBhdr_lt_hb] at h
    set e0 := Function.update env regS0 B_hdr
    have evS1 := evalExpr_eAdd
      (evV (env := e0) (v := regDenseBase)
        (by dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eBase) hbase_w)
      (evV (env := e0) (v := regDenseHb)
        (by dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eHb) hhb_lt)
      hhdr_base_w
    set e1 := Function.update e0 regS1 (base + denseHb n)
    have hp1 : ∀ v < 10, e1 v = env v := fun v hv => by
      dsimp only [e1, e0]
      rw [Function.update_of_ne (by dsimp [regS1]; omega),
        Function.update_of_ne (by dsimp [regS0]; omega)]
    have evHdr : ∀ {e : ℕ → ℕ} {idx : ℕ} (hi : idx < hdr.length),
        e regS1 = base + denseHb n → e regS0 = B_hdr → hdr[idx] < 2 ^ B_hdr →
        ∃ t, evalExpr w enc S_work scratch text e
          (eReadArr (.var regS1) (.const idx) (.var regS0)) = some (hdr[idx], t) := by
      intro e idx hi eS1 eS0 hlt
      exact evalReadArrSlice (evV eS1 hhdr_base_w)
        (evC e idx (lt_trans (by dsimp [hdr] at hi; omega) h10_w))
        (evV eS0 hBhdr_w) hs_hdr hi hlt hBhdr_le_w henc
    obtain ⟨_, evS2⟩ := evHdr (e := e1) (idx := 0) (by simp [hdr]) (by simp [e1])
      (by dsimp only [e1]; rw [Function.update_of_ne (by decide)]; simp [e0]) hBpos_lt
    set e2 := Function.update e1 regS2 B_pos
    have hp2 : ∀ v < 10, e2 v = env v := fun v hv => by
      dsimp only [e2]; rw [Function.update_of_ne (by dsimp [regS2]; omega)]; exact hp1 v hv
    refine ⟨?_, ?_⟩
    · -- `sparseSmallSelectExpr`
      intro k hk1 hk2 eArg
      have hk_w : k < 2 ^ w := by
        have h1 : k < 64 * (n + 16) ^ 4 := by
          have h4 : n + 16 ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
          have h64 : (n + 16) ^ 4 ≤ 64 * (n + 16) ^ 4 := Nat.le_mul_of_pos_left _ (by norm_num)
          exact lt_of_le_of_lt hk2 (lt_of_lt_of_le hmn
            ((Nat.le_add_right n 16).trans (h4.trans h64)))
        exact lt_of_lt_of_le h1 hw4
      obtain ⟨_, evOffPos⟩ := evHdr (e := e2) (idx := 5) (by simp [hdr])
        (by dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1])
        (by dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e0])
        (by dsimp [hdr, offHt, offPos] at hoffHt_lt ⊢; omega)
      have evS3 := evalExpr_eAdd
        (evV (env := e2) (v := regDenseBase) (by rw [hp2 _ (by decide)]; exact eBase) hbase_w)
        evOffPos hpos_base_w
      set e3 := Function.update e2 regS3 (base + offPos)
      have hp3 : ∀ v < 10, e3 v = env v := fun v hv => by
        dsimp only [e3]; rw [Function.update_of_ne (by dsimp [regS3]; omega)]; exact hp2 v hv
      have evIdx := evalExpr_eSub
        (evV (env := e3) (v := regDenseArg) (by rw [hp3 _ (by decide)]; exact eArg) hk_w)
        (evC e3 1 (Nat.one_lt_two_pow (by omega)))
      obtain ⟨_, evRes⟩ := evalReadArrSlice (env := e3)
        (evV (v := regS3) (by simp [e3]) hpos_base_w) evIdx
        (evV (v := regS2) (by dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2])
          hBpos_w)
        hs_pos (by simp [posArr]; omega)
        (by simp only [posArr, List.getElem_map, List.getElem_range]
            have h1 : k - 1 + 1 = k := by omega
            rw [h1]
            exact lt_trans (selPos_lt f hk1 hk2) (lt_two_pow_log_succ n))
        hBpos_le_w henc
      simp only [posArr, List.getElem_map, List.getElem_range,
        show k - 1 + 1 = k by omega] at evRes
      have hfull := evalExpr_letIn evS0 (evalExpr_letIn evS1 (evalExpr_letIn evS2
        (evalExpr_letIn evS3 evRes)))
      exact ⟨_, evalExpr_steps_le hfull, hfull⟩
    · -- `sparseSmallPartialRankExpr`
      intro pos hpos eArg
      have hp_w : p < 2 ^ w := by
        have h1 : 2 ^ 20 < 2 ^ 44 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        have h2 : 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2) < 2 ^ 44 * (n + 16) ^ 6 := by
          have hm_le : m ≤ n + 16 := by omega
          have hln_le : Nat.log 2 n + 1 ≤ n + 16 := by have := Nat.log_le_self 2 n; omega
          have hm2 : m ^ 2 ≤ (n + 16) ^ 2 := Nat.pow_le_pow_left hm_le 2
          have hprod : m ^ 2 * (Nat.log 2 n + 1) ≤ (n + 16) ^ 3 := by
            rw [pow_succ]; exact Nat.mul_le_mul hm2 hln_le
          have hpow : (n + 16) ^ 3 ≤ (n + 16) ^ 6 :=
            Nat.pow_le_pow_right (by omega) (by norm_num)
          have h16 : 1 ≤ (n + 16) ^ 6 := Nat.one_le_pow 6 _ (by omega)
          calc 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)
              ≤ 2 * ((n + 16) ^ 3 + 2) := by omega
            _ ≤ 6 * (n + 16) ^ 6 := by omega
            _ < 2 ^ 44 * (n + 16) ^ 6 :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        have h20 : 2 ^ 20 < 2 ^ 44 * (n + 16) ^ 6 :=
          lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by positivity))
        exact lt_of_le_of_lt hp_le (lt_of_lt_of_le (max_lt h20 h2) hw)
      have hp2_w : p * p < 2 ^ w := by
        have h20 : (2 ^ 20) * (2 ^ 20) < 2 ^ 44 * (n + 16) ^ 6 := by
          have h1 : 2 ^ 20 * 2 ^ 20 = 2 ^ 40 := by norm_num
          have h2 : 2 ^ 40 < 2 ^ 44 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
          have h3 : 1 ≤ (n + 16) ^ 6 := Nat.one_le_pow 6 _ (by omega)
          rw [h1]
          exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ h3)
        have hbig : (2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)) *
            (2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)) < 2 ^ 44 * (n + 16) ^ 6 := by
          have hm_le : m ≤ n + 16 := by omega
          have hln_le : Nat.log 2 n + 1 ≤ n + 16 := by have := Nat.log_le_self 2 n; omega
          have hm2 : m ^ 2 ≤ (n + 16) ^ 2 := Nat.pow_le_pow_left hm_le 2
          have hprod : m ^ 2 * (Nat.log 2 n + 1) ≤ (n + 16) ^ 3 := by
            rw [pow_succ]; exact Nat.mul_le_mul hm2 hln_le
          have hlin6 : 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2) ≤ 6 * (n + 16) ^ 3 := by
            have h3p : 1 ≤ (n + 16) ^ 3 := Nat.one_le_pow 3 _ (by omega)
            calc 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)
                ≤ 2 * ((n + 16) ^ 3 + 2 * (n + 16) ^ 3) :=
                    Nat.mul_le_mul_left 2 (Nat.add_le_add hprod (by omega))
              _ = 6 * (n + 16) ^ 3 := by ring
          calc (2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)) *
                (2 * (m ^ 2 * (Nat.log 2 n + 1) + 2))
              ≤ (6 * (n + 16) ^ 3) * (6 * (n + 16) ^ 3) := Nat.mul_le_mul hlin6 hlin6
            _ = 36 * (n + 16) ^ 6 := by ring
            _ < 2 ^ 44 * (n + 16) ^ 6 :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        rcases le_total (2 ^ 20) (2 * (m ^ 2 * (Nat.log 2 n + 1) + 2)) with hle | hle
        · rw [max_eq_right hle] at hp_le
          exact lt_of_le_of_lt (Nat.mul_le_mul hp_le hp_le) (hbig.trans_le hw)
        · rw [max_eq_left hle] at hp_le
          exact lt_of_le_of_lt (Nat.mul_le_mul hp_le hp_le) (h20.trans_le hw)
      have hpos_w : pos < 2 ^ w := by
        have h1 : pos < 64 * (n + 16) ^ 4 := by
          have h4 : n + 16 ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
          have h64 : (n + 16) ^ 4 ≤ 64 * (n + 16) ^ 4 := Nat.le_mul_of_pos_left _ (by norm_num)
          exact lt_of_lt_of_le (lt_of_lt_of_le hpos (by omega)) (h4.trans h64)
        exact lt_of_lt_of_le h1 hw4
      have htbl_w : tbl < 2 ^ w := by
        have hm_le : m ≤ n + 16 := by omega
        have hm2 : m ^ 2 ≤ (n + 16) ^ 4 :=
          (Nat.pow_le_pow_left hm_le 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        have h1 : tbl < 64 * (n + 16) ^ 4 := by
          have h16 : 1 ≤ (n + 16) ^ 4 := Nat.one_le_pow 4 _ (by omega)
          calc tbl = m ^ 2 + 1 := rfl
            _ ≤ (n + 16) ^ 4 + (n + 16) ^ 4 := Nat.add_le_add hm2 h16
            _ = 2 * (n + 16) ^ 4 := by ring
            _ < 64 * (n + 16) ^ 4 := Nat.mul_lt_mul_of_pos_right (by norm_num) h16
        exact lt_of_lt_of_le h1 hw4
      obtain ⟨_, evS3⟩ := evHdr (e := e2) (idx := 1) (by simp [hdr])
        (by dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1])
        (by dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e0]) hBrank_lt
      set e3 := Function.update e2 regS3 B_rank
      have hp3 : ∀ v < 13, e3 v = e2 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS3]; omega) _ _
      obtain ⟨_, evS4⟩ := evHdr (e := e3) (idx := 2) (by simp [hdr])
        (by rw [hp3 _ (by decide)]; dsimp only [e2]
            rw [Function.update_of_ne (by decide)]; simp [e1])
        (by rw [hp3 _ (by decide)]; dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e0]) hp_lt_Bhdr
      set e4 := Function.update e3 regS4 p
      have hp4 : ∀ v < 14, e4 v = e3 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS4]; omega) _ _
      obtain ⟨_, evS5⟩ := evHdr (e := e4) (idx := 3) (by simp [hdr])
        (by rw [hp4 _ (by decide), hp3 _ (by decide)]; dsimp only [e2]
            rw [Function.update_of_ne (by decide)]; simp [e1])
        (by rw [hp4 _ (by decide), hp3 _ (by decide)]; dsimp only [e2, e1]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e0])
        (lt_trans hap hp_lt_Bhdr)
      set e5 := Function.update e4 regS5 a
      have hp5 : ∀ v < 15, e5 v = e4 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS5]; omega) _ _
      obtain ⟨_, evS6⟩ := evHdr (e := e5) (idx := 4) (by simp [hdr])
        (by rw [hp5 _ (by decide), hp4 _ (by decide), hp3 _ (by decide)]; dsimp only [e2]
            rw [Function.update_of_ne (by decide)]; simp [e1])
        (by rw [hp5 _ (by decide), hp4 _ (by decide), hp3 _ (by decide)]; dsimp only [e2, e1]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e0])
        htbl_lt
      set e6 := Function.update e5 regS6 tbl
      have hp6 : ∀ v < 16, e6 v = e5 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS6]; omega) _ _
      have hp6_0 : ∀ v < 10, e6 v = env v := fun v hv => by
        rw [hp6 _ (by omega), hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega)]; exact hp2 v hv
      obtain ⟨_, evOffPos⟩ := evHdr (e := e6) (idx := 5) (by simp [hdr])
        (by rw [hp6 _ (by decide), hp5 _ (by decide), hp4 _ (by decide), hp3 _ (by decide)]
            dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1])
        (by rw [hp6 _ (by decide), hp5 _ (by decide), hp4 _ (by decide), hp3 _ (by decide)]
            dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp [e0])
        (by dsimp [hdr, offHt, offPos] at hoffHt_lt ⊢; omega)
      have evS7 := evalExpr_eAdd
        (evV (env := e6) (v := regDenseBase) (by rw [hp6_0 _ (by decide)]; exact eBase) hbase_w)
        evOffPos hpos_base_w
      set e7 := Function.update e6 regS7 (base + offPos)
      have hp7 : ∀ v < 17, e7 v = e6 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS7]; omega) _ _
      obtain ⟨_, evOffHt⟩ := evHdr (e := e7) (idx := 6) (by simp [hdr])
        (by rw [hp7 _ (by decide), hp6 _ (by decide), hp5 _ (by decide), hp4 _ (by decide),
            hp3 _ (by decide)]; dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1])
        (by rw [hp7 _ (by decide), hp6 _ (by decide), hp5 _ (by decide), hp4 _ (by decide),
            hp3 _ (by decide)]; dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp [e0])
        hoffHt_lt
      have evS8 := evalExpr_eAdd
        (evV (env := e7) (v := regDenseBase)
          (by rw [hp7 _ (by decide), hp6_0 _ (by decide)]; exact eBase) hbase_w)
        evOffHt hht_base_w
      set e8 := Function.update e7 regS8 (base + offHt)
      have hp8 : ∀ v < 18, e8 v = e7 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS8]; omega) _ _
      set slot := ((a * (pos % p)) % p) % tbl
      have hslot_lt : slot < tbl := Nat.mod_lt _ (by omega)
      have hslot_w : slot < 2 ^ w := lt_trans hslot_lt htbl_w
      have hamod_w : a * (pos % p) < 2 ^ w :=
        lt_trans (Nat.mul_lt_mul'' hap (Nat.mod_lt pos hp_prime.pos)) hp2_w
      have evS9 :=
        evalExpr_eMod
          (evalExpr_eMod
            (evalExpr_eMul
              (evV (env := e8) (v := regS5)
                (by rw [hp8 _ (by decide), hp7 _ (by decide), hp6 _ (by decide)]; simp [e5])
                (lt_trans hap hp_w))
              (evalExpr_eMod
                (evV (env := e8) (v := regDenseArg)
                  (by rw [hp8 _ (by decide), hp7 _ (by decide), hp6_0 _ (by decide)]; exact eArg)
                  hpos_w)
                (evV (env := e8) (v := regS4)
                  (by rw [hp8 _ (by decide), hp7 _ (by decide), hp6 _ (by decide),
                      hp5 _ (by decide)]; simp [e4]) hp_w)) hamod_w)
            (evV (env := e8) (v := regS4)
              (by rw [hp8 _ (by decide), hp7 _ (by decide), hp6 _ (by decide),
                  hp5 _ (by decide)]; simp [e4]) hp_w))
          (evV (env := e8) (v := regS6)
            (by rw [hp8 _ (by decide), hp7 _ (by decide)]; simp [e6]) htbl_w)
      set e9 := Function.update e8 regS9 slot
      have hp9 : ∀ v < 19, e9 v = e8 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS9]; omega) _ _
      set r := htArr[slot]'(by simp [htArr, hslot_lt])
      have hr_le_m : r ≤ m := by
        dsimp only [r, htArr]
        simp only [List.getElem_map, List.getElem_range]
        split_ifs with h
        · have := h.choose_spec.1; omega
        · omega
      have hr_lt_Br : r < 2 ^ B_rank :=
        lt_of_le_of_lt hr_le_m (lt_two_pow_log_succ m)
      have hr_w : r < 2 ^ w := by
        have h1 : r < n := lt_of_le_of_lt hr_le_m hmn
        have h2 : n + 16 ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
        omega
      obtain ⟨_, evS10⟩ := evalReadArrSlice (env := e9)
        (evV (v := regS8) (by rw [hp9 _ (by decide)]; simp [e8]) hht_base_w)
        (evV (v := regS9) (by simp [e9]) hslot_w)
        (evV (v := regS3)
          (by rw [hp9 _ (by decide), hp8 _ (by decide), hp7 _ (by decide), hp6 _ (by decide),
              hp5 _ (by decide), hp4 _ (by decide)]; simp [e3]) hBrank_w)
        hs_ht (by simp [htArr, hslot_lt]) hr_lt_Br hBrank_le_w henc
      set e10 := Function.update e9 regS10 r
      have hp10 : ∀ v < 20, e10 v = e9 v := fun v hv =>
        Function.update_of_ne (by dsimp [regS10]; omega) _ _
      have evCond0 := evalExpr_eq hw1 (evV (env := e10) (v := regS10) (by simp [e10]) hr_w)
        (evC e10 0 (Nat.two_pow_pos _))
      have hbody : ∃ t, evalExpr w enc S_work scratch text e10
          (.ite (.eq (.var regS10) (.const 0)) (.const 0)
            (.ite (.eq (eReadArr (.var regS7) (eSub (.var regS10) (.const 1)) (.var regS2))
              (.var regDenseArg)) (.var regS10) (.const 0))) =
          some (partialRankVal f ⟨pos, hpos⟩, t) := by
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte] at evCond0
          have hpr0 : partialRankVal f ⟨pos, hpos⟩ = 0 := by
            by_cases hf : f ⟨pos, hpos⟩ = true
            · obtain ⟨k, hk1, hk2, hsel, _⟩ := exists_selPos_of_true f ⟨pos, hpos⟩ hf
              exfalso
              have hex : ∃ i < m, ((a * (selPos f (i + 1) % p)) % p) % tbl = slot := by
                refine ⟨k - 1, by omega, ?_⟩
                rw [show k - 1 + 1 = k by omega, hsel]
              dsimp only [r, htArr] at hr0
              simp only [List.getElem_map, List.getElem_range, hex, ↓reduceDIte] at hr0
              omega
            · have hbf : f ⟨pos, hpos⟩ = false := by cases h : f ⟨pos, hpos⟩ <;> simp_all
              have hpr : partialRank1 f ⟨pos, hpos⟩ = none := by rw [partialRank1_apply, hbf]; simp
              exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp hpr
          rw [hpr0]
          exact ⟨_, evalExpr_ite_true evCond0 (by norm_num) (evC e10 0 (Nat.two_pow_pos _))⟩
        · simp only [hr0, ↓reduceIte] at evCond0
          have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have evRsub := evalExpr_eSub (evV (env := e10) (v := regS10) (by simp [e10]) hr_w)
            (evC e10 1 (Nat.one_lt_two_pow (by omega)))
          obtain ⟨_, evPosR⟩ := evalReadArrSlice (env := e10)
            (evV (v := regS7)
              (by rw [hp10 _ (by decide), hp9 _ (by decide), hp8 _ (by decide)]; simp [e7])
              hpos_base_w)
            evRsub
            (evV (v := regS2)
              (by rw [hp10 _ (by decide), hp9 _ (by decide), hp8 _ (by decide),
                  hp7 _ (by decide), hp6 _ (by decide), hp5 _ (by decide),
                  hp4 _ (by decide), hp3 _ (by decide)]; simp [e2]) hBpos_w)
            hs_pos (by simp [posArr]; omega)
            (by simp only [posArr, List.getElem_map, List.getElem_range]
                rw [show r - 1 + 1 = r by omega]
                exact lt_trans (selPos_lt f hr1 hr_le_m) (lt_two_pow_log_succ n))
            hBpos_le_w henc
          simp only [posArr, List.getElem_map, List.getElem_range,
            show r - 1 + 1 = r by omega] at evPosR
          have evEqPos := evalExpr_eq hw1 evPosR
            (evV (env := e10) (v := regDenseArg)
              (by rw [hp10 _ (by decide), hp9 _ (by decide), hp8 _ (by decide),
                  hp7 _ (by decide), hp6_0 _ (by decide)]; exact eArg) hpos_w)
          by_cases hmatch : selPos f r = pos
          · simp only [hmatch, ↓reduceIte] at evEqPos
            have hpr : partialRankVal f ⟨pos, hpos⟩ = r := by
              have h1 := partialRankVal_eq_of_selPos f hr1 hr_le_m
              have hfin : (⟨selPos f r, selPos_lt f hr1 hr_le_m⟩ : Fin n) = ⟨pos, hpos⟩ :=
                Fin.ext hmatch
              rwa [hfin] at h1
            rw [hpr]
            exact ⟨_, evalExpr_ite_false evCond0
              (evalExpr_ite_true evEqPos (by norm_num)
                (evV (env := e10) (v := regS10) (by simp [e10]) hr_w))⟩
          · simp only [hmatch, ↓reduceIte] at evEqPos
            have hpr0 : partialRankVal f ⟨pos, hpos⟩ = 0 := by
              by_cases hf : f ⟨pos, hpos⟩ = true
              · obtain ⟨k, hk1, hk2, hsel, _⟩ := exists_selPos_of_true f ⟨pos, hpos⟩ hf
                exfalso
                have hex : ∃ i < m, ((a * (selPos f (i + 1) % p)) % p) % tbl = slot := by
                  refine ⟨k - 1, by omega, ?_⟩
                  rw [show k - 1 + 1 = k by omega, hsel]
                have hr_def : r = hex.choose + 1 := by
                  dsimp only [r, htArr]
                  simp only [List.getElem_map, List.getElem_range, hex, ↓reduceDIte]
                have hslot_r : ((a * (selPos f r % p)) % p) % tbl = slot := by
                  rw [hr_def]; exact hex.choose_spec.2
                have hr_in : selPos f r ∈ S :=
                  Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega),
                    by rw [show r - 1 + 1 = r by omega]⟩
                have hpos_in : pos ∈ S :=
                  Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega),
                    by rw [show k - 1 + 1 = k by omega, hsel]⟩
                exact hmatch (hhash_inj hr_in hpos_in hslot_r)
              · have hbf : f ⟨pos, hpos⟩ = false := by cases h : f ⟨pos, hpos⟩ <;> simp_all
                have hpr : partialRank1 f ⟨pos, hpos⟩ = none := by
                  rw [partialRank1_apply, hbf]; simp
                exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp hpr
            rw [hpr0]
            exact ⟨_, evalExpr_ite_false evCond0
              (evalExpr_ite_false evEqPos (evC e10 0 (Nat.two_pow_pos _)))⟩
      obtain ⟨_, hres⟩ := hbody
      have hfull := evalExpr_letIn evS0 (evalExpr_letIn evS1 (evalExpr_letIn evS2
        (evalExpr_letIn evS3 (evalExpr_letIn evS4 (evalExpr_letIn evS5
          (evalExpr_letIn evS6 (evalExpr_letIn evS7 (evalExpr_letIn evS8
            (evalExpr_letIn evS9 (evalExpr_letIn evS10 hres))))))))))
      exact ⟨_, evalExpr_steps_le hfull, hfull⟩

end Papers.arxiv_1811_01248
