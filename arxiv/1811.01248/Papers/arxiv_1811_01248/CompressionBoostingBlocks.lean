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

public import Papers.arxiv_1811_01248.TrieEntropyAndTrees
public import Papers.arxiv_1811_01248.SuccinctBitVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Block Decomposition and Unary Selector for Compression Boosting (Lemma 6)

This module defines the fixed-block decomposition of the transition bit arrays `B_c` and
concatenated bit array `B = bitArrayB D`, together with the unary block-count selector bitvector
`cbUnaryS` (`S`) and exact `select` / `partialRank` reduction identities (`main.tex:226, 240`)
for Lemma 6 (`lemma:compression_boosting`, `main.tex:219-241`) of Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.cbBlockSize`, `cbNumBlocksPerChar`, `cbTotalBlocks`, `cbBlkLen`:
  block length `b = σ · (⌊log₂(m + 1)⌋ + 1)²`, per-character block count `t = ⌈(m + 1) / b⌉`,
  total block count `N_blk = σ · t`, and per-block length `b_i`.
* `Papers.arxiv_1811_01248.cbBlockFn`, `cbCount`, `cbBlockCount`, `cbPref`: per-block bit
  arrays `B_c[i · b .. i · b + b_i)`, per-block one counts `n_{c,i}`, and cumulative prefix sums.
* `Papers.arxiv_1811_01248.cbUnaryS`: unary block-count selector bitvector `S` of length
  `m + σ · t` with `m` ones (`main.tex:240`).

## Main results

* `Papers.arxiv_1811_01248.cbTotalBlocks_le`: `σ · t ≤ (m + 1) / (⌊log₂(m + 1)⌋ + 1)² + σ`.
* `Papers.arxiv_1811_01248.cb_partialRankVal_bitArrayB_eq`: exact `partialRank` reduction via
  `cbPref` and `cbBlockFn`.
* `Papers.arxiv_1811_01248.cb_selPos_bitArrayB_eq`: exact `select` reduction via `cbUnaryS`,
  `cbPref`, and `cbBlockFn`.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset

/-! ## Fixed-block decomposition parameters (`main.tex:226`) -/

/-- Block length `b = σ · (⌊log₂(m + 1)⌋ + 1)²` (`main.tex:226`). -/
def cbBlockSize (m σ : ℕ) : ℕ :=
  σ * (Nat.log 2 (m + 1) + 1) ^ 2

theorem cbBlockSize_eq (m σ : ℕ) :
    cbBlockSize m σ = σ * (Nat.log 2 (m + 1) + 1) ^ 2 := by rfl

/-- Number of blocks per character `t = ⌈(m + 1) / b⌉` (`main.tex:226`). -/
def cbNumBlocksPerChar (m σ : ℕ) : ℕ :=
  (m + 1 + cbBlockSize m σ - 1) / cbBlockSize m σ

/-- Total number of blocks `N_blk = σ · t` across all characters (`main.tex:240`). -/
def cbTotalBlocks (m σ : ℕ) : ℕ :=
  σ * cbNumBlocksPerChar m σ

theorem cbTotalBlocks_eq (m σ : ℕ) :
    cbTotalBlocks m σ = σ * cbNumBlocksPerChar m σ := by rfl

/-- Length `b_i` of block `i < t` within `[0 .. m]` (`main.tex:226`). -/
def cbBlkLen (m σ i : ℕ) : ℕ :=
  min (cbBlockSize m σ) (m + 1 - i * cbBlockSize m σ)

theorem cbBlkLen_eq (m σ i : ℕ) :
    cbBlkLen m σ i = min (cbBlockSize m σ) (m + 1 - i * cbBlockSize m σ) := by rfl

theorem cbBlockSize_pos {m σ : ℕ} (hσ : 0 < σ) : 0 < cbBlockSize m σ := by
  unfold cbBlockSize; positivity

theorem cbBlockSize_ge {m σ : ℕ} (hσ : 2 ≤ σ) : 2 ≤ cbBlockSize m σ := by
  unfold cbBlockSize
  have h1 : 1 ≤ (Nat.log 2 (m + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

theorem cbNumBlocksPerChar_pos {m σ : ℕ} (hσ : 0 < σ) : 0 < cbNumBlocksPerChar m σ := by
  unfold cbNumBlocksPerChar
  have hb := cbBlockSize_pos (m := m) hσ
  exact Nat.div_pos (by omega) hb

theorem cbTotalBlocks_pos {m σ : ℕ} (hσ : 0 < σ) : 0 < cbTotalBlocks m σ :=
  Nat.mul_pos hσ (cbNumBlocksPerChar_pos hσ)

theorem mul_cbBlockSize_lt_of_lt_numBlocks {m σ i : ℕ} (hσ : 0 < σ)
    (hi : i < cbNumBlocksPerChar m σ) :
    i * cbBlockSize m σ < m + 1 := by
  have hb := cbBlockSize_pos (m := m) hσ
  unfold cbNumBlocksPerChar at hi
  have h1 := Nat.mul_le_mul_right (cbBlockSize m σ) hi
  rw [Nat.succ_mul] at h1
  have hdm := Nat.div_mul_le_self (m + 1 + cbBlockSize m σ - 1) (cbBlockSize m σ)
  omega

theorem le_numBlocks_mul_cbBlockSize {m σ : ℕ} (hσ : 0 < σ) :
    m + 1 ≤ cbNumBlocksPerChar m σ * cbBlockSize m σ := by
  have hb := cbBlockSize_pos (m := m) hσ
  unfold cbNumBlocksPerChar
  have hdm := Nat.div_add_mod (m + 1 + cbBlockSize m σ - 1) (cbBlockSize m σ)
  have hmd := Nat.mod_lt (m + 1 + cbBlockSize m σ - 1) hb
  rw [Nat.mul_comm] at hdm; omega

theorem cbNumBlocksPerChar_le {m σ : ℕ} (hσ : 0 < σ) :
    cbNumBlocksPerChar m σ ≤ (m + 1) / cbBlockSize m σ + 1 := by
  have hb := cbBlockSize_pos (m := m) hσ
  unfold cbNumBlocksPerChar
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  have hdm := Nat.div_add_mod (m + 1) (cbBlockSize m σ)
  have hmd := Nat.mod_lt (m + 1) hb
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Key block-count bound `σ · t ≤ (m + 1) / (⌊log₂(m + 1)⌋ + 1)² + σ` (`main.tex:240`). -/
theorem cbTotalBlocks_le {m σ : ℕ} (hσ : 0 < σ) :
    cbTotalBlocks m σ ≤ (m + 1) / (Nat.log 2 (m + 1) + 1) ^ 2 + σ := by
  unfold cbTotalBlocks
  have h1 : σ * cbNumBlocksPerChar m σ ≤ σ * ((m + 1) / cbBlockSize m σ) + σ := by
    have ht := cbNumBlocksPerChar_le (m := m) hσ
    calc σ * cbNumBlocksPerChar m σ ≤ σ * ((m + 1) / cbBlockSize m σ + 1) :=
          Nat.mul_le_mul_left σ ht
      _ = σ * ((m + 1) / cbBlockSize m σ) + σ := by ring
  have h2 : σ * ((m + 1) / cbBlockSize m σ) ≤ (m + 1) / (Nat.log 2 (m + 1) + 1) ^ 2 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hmul : σ * ((m + 1) / cbBlockSize m σ) * (Nat.log 2 (m + 1) + 1) ^ 2 =
        ((m + 1) / cbBlockSize m σ) * cbBlockSize m σ := by
      unfold cbBlockSize; ring
    rw [hmul]
    exact Nat.div_mul_le_self _ _
  omega

theorem cbBlkLen_pos {m σ i : ℕ} (hσ : 0 < σ) (hi : i < cbNumBlocksPerChar m σ) :
    0 < cbBlkLen m σ i := by
  unfold cbBlkLen
  have hb := cbBlockSize_pos (m := m) hσ
  have hlt := mul_cbBlockSize_lt_of_lt_numBlocks hσ hi
  omega

theorem cbBlkLen_le {m σ i : ℕ} : cbBlkLen m σ i ≤ cbBlockSize m σ :=
  min_le_left _ _

theorem cbBlkLen_eq_blockSize {m σ i : ℕ} (hσ : 0 < σ) (hi : i + 1 < cbNumBlocksPerChar m σ) :
    cbBlkLen m σ i = cbBlockSize m σ := by
  unfold cbBlkLen
  have hlt := mul_cbBlockSize_lt_of_lt_numBlocks hσ hi
  rw [Nat.add_mul, Nat.one_mul] at hlt
  exact min_eq_left (by omega)

theorem cbBlkLen_add_mul_le {m σ i : ℕ} (hσ : 0 < σ) (hi : i < cbNumBlocksPerChar m σ) :
    i * cbBlockSize m σ + cbBlkLen m σ i ≤ m + 1 := by
  unfold cbBlkLen
  have hlt := mul_cbBlockSize_lt_of_lt_numBlocks hσ hi
  omega

theorem sum_cbBlkLen_range {m σ : ℕ} (k : ℕ) :
    ∑ i ∈ Finset.range k, cbBlkLen m σ i = min (k * cbBlockSize m σ) (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cbBlkLen
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem sum_cbBlkLen {m σ : ℕ} (hσ : 0 < σ) :
    ∑ i : Fin (cbNumBlocksPerChar m σ), cbBlkLen m σ i.val = m + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => cbBlkLen m σ i), sum_cbBlkLen_range]
  exact min_eq_right (le_numBlocks_mul_cbBlockSize hσ)

/-! ## Per-block bit arrays, one counts, and prefix sums -/

/-- The `i`-th block of `bitArrayChar D c`, of length `cbBlkLen (trieEdgeCount D) σ i`. -/
def cbBlockFn {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) :
    Fin (cbBlkLen (trieEdgeCount D) σ i.val) → Bool :=
  fun off =>
    bitArrayChar D c ⟨i.val * cbBlockSize (trieEdgeCount D) σ + off.val,
      lt_of_lt_of_le (Nat.add_lt_add_left off.isLt _)
        (cbBlkLen_add_mul_le hσ i.isLt)⟩

theorem cbBlockFn_apply {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ))
    (off : Fin (cbBlkLen (trieEdgeCount D) σ i.val)) :
    cbBlockFn D hσ c i off =
      bitArrayChar D c ⟨i.val * cbBlockSize (trieEdgeCount D) σ + off.val,
        lt_of_lt_of_le (Nat.add_lt_add_left off.isLt _)
          (cbBlkLen_add_mul_le hσ i.isLt)⟩ := by rfl

/-- Number of ones `n_{c,i}` in block `(c, i)` (`main.tex:226`). -/
def cbCount {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) : ℕ :=
  popcount (cbBlockFn D hσ c i)

theorem cbCount_eq {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) :
    cbCount D hσ c i = popcount (cbBlockFn D hσ c i) := by rfl

theorem cbCount_le_blkLen {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) :
    cbCount D hσ c i ≤ cbBlkLen (trieEdgeCount D) σ i.val := by
  unfold cbCount
  rw [popcount_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Linear-index block one count `cbBlockCount D hσ blk` for `blk = c * t + i`. -/
def cbBlockCount {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (blk : ℕ) : ℕ :=
  let m := trieEdgeCount D
  let t := cbNumBlocksPerChar m σ
  if h : blk < cbTotalBlocks m σ then
    have ht : 0 < t := cbNumBlocksPerChar_pos hσ
    have hc : blk / t < σ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))
    cbCount D hσ ⟨blk / t, hc⟩ ⟨blk % t, Nat.mod_lt blk ht⟩
  else 0

/-- Cumulative number of ones strictly before linear block `blk`. -/
def cbPref {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (blk : ℕ) : ℕ :=
  ((List.range blk).map (cbBlockCount D hσ)).sum

theorem cbPref_zero {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    cbPref D hσ 0 = 0 := by
  simp [cbPref]

theorem cbPref_succ {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (blk : ℕ) :
    cbPref D hσ (blk + 1) = cbPref D hσ blk + cbBlockCount D hσ blk := by
  simp [cbPref, List.range_succ]

theorem cbPref_mono {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) {a b : ℕ} (hab : a ≤ b) :
    cbPref D hσ a ≤ cbPref D hσ b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [cbPref_succ]; omega

theorem cbBlockCount_mul_add {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ)
    (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) :
    cbBlockCount D hσ (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) =
      cbCount D hσ c i := by
  let m := trieEdgeCount D
  let t := cbNumBlocksPerChar m σ
  have ht : 0 < t := cbNumBlocksPerChar_pos hσ
  have hi_lt : i.val < t := i.isLt
  have hlt : c.val * t + i.val < cbTotalBlocks m σ := by
    change c.val * t + i.val < σ * t
    have h1 := Nat.mul_le_mul_right t c.isLt
    rw [Nat.succ_mul] at h1; omega
  unfold cbBlockCount; dsimp only
  split_ifs with h
  · have hdiv : (c.val * t + i.val) / t = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
    have hmod : (c.val * t + i.val) % t = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
    have hc_eq : (⟨(c.val * t + i.val) / t,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩ : Fin σ) = c :=
      Fin.ext hdiv
    have hi_eq : (⟨(c.val * t + i.val) % t, Nat.mod_lt _ ht⟩ : Fin t) = i :=
      Fin.ext hmod
    exact congrArg₂ (cbCount D hσ) hc_eq hi_eq
  · exact absurd hlt h

theorem sum_cbCount_per_char {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (c : Fin σ) :
    ∑ i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ), cbCount D hσ c i =
      popcount (bitArrayChar D c) := by
  set m := trieEdgeCount D
  set b := cbBlockSize m σ
  set t := cbNumBlocksPerChar m σ
  have hb : 0 < b := cbBlockSize_pos hσ
  simp only [cbCount, popcount_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun (p : Σ i : Fin t, Fin (cbBlkLen m σ i.val)) _ =>
      ⟨p.1.val * b + p.2.val,
        lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (cbBlkLen_add_mul_le hσ p.1.isLt)⟩)
    ?_ ?_ ?_
  · intro ⟨i, off⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact hp
  · intro ⟨i₁, o₁⟩ _ ⟨i₂, o₂⟩ _ heq
    have hval : i₁.val * b + o₁.val = i₂.val * b + o₂.val := congrArg Fin.val heq
    have ho1 : o₁.val < b := lt_of_lt_of_le o₁.isLt cbBlkLen_le
    have ho2 : o₂.val < b := lt_of_lt_of_le o₂.isLt cbBlkLen_le
    have hi : i₁.val = i₂.val := by
      have h1 : (i₁.val * b + o₁.val) / b = i₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ho1, Nat.add_zero]
      have h2 : (i₂.val * b + o₂.val) / b = i₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ho2, Nat.add_zero]
      rw [← h1, ← h2, hval]
    have hie : i₁ = i₂ := Fin.ext hi
    subst hie
    have hoe : o₁ = o₂ := Fin.ext (by omega)
    subst hoe; rfl
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hi_lt : u.val / b < t := by
      rw [Nat.div_lt_iff_lt_mul hb]
      exact lt_of_lt_of_le u.isLt (le_numBlocks_mul_cbBlockSize hσ)
    have hdm : u.val / b * b + u.val % b = u.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod u.val b
    have ho_lt : u.val % b < cbBlkLen m σ (u.val / b) := by
      unfold cbBlkLen
      have hdm' : u.val / b * cbBlockSize m σ + u.val % b = u.val := hdm
      have := u.isLt
      exact lt_min (Nat.mod_lt u.val hb) (by omega)
    refine ⟨⟨⟨u.val / b, hi_lt⟩, ⟨u.val % b, ho_lt⟩⟩, ?_, Fin.ext hdm⟩
    rw [Finset.mem_sigma]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    unfold cbBlockFn; dsimp only
    have hfin : (⟨u.val / b * cbBlockSize (trieEdgeCount D) σ + u.val % b,
        lt_of_lt_of_le (Nat.add_lt_add_left ho_lt _) (cbBlkLen_add_mul_le hσ hi_lt)⟩ :
        Fin (trieEdgeCount D + 1)) = u := Fin.ext hdm
    exact (congrArg (bitArrayChar D c) hfin).trans hu

theorem sum_cbCount_all {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    ∑ c : Fin σ, ∑ i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ), cbCount D hσ c i =
      trieEdgeCount D := by
  simp_rw [sum_cbCount_per_char, popcount_eq_card_filter]
  exact sum_card_bitArrayChar_eq_trieEdgeCount D

theorem cbPref_total {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    cbPref D hσ (cbTotalBlocks (trieEdgeCount D) σ) = trieEdgeCount D := by
  set m := trieEdgeCount D
  set t := cbNumBlocksPerChar m σ
  have ht : 0 < t := cbNumBlocksPerChar_pos hσ
  have hsum : cbPref D hσ (σ * t) =
      ∑ c : Fin σ, ∑ i : Fin t, cbBlockCount D hσ (c.val * t + i.val) := by
    unfold cbPref
    have h1 : ((List.range (σ * t)).map (cbBlockCount D hσ)).sum =
        ∑ blk ∈ Finset.range (σ * t), cbBlockCount D hσ blk := by
      rw [← List.sum_toFinset _ List.nodup_range]
      simp only [List.toFinset_range]
    rw [h1, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_product']
    refine (Finset.sum_bij
      (fun (p : Fin σ × Fin t) _ =>
        (⟨p.1.val * t + p.2.val, by
          have hmul := Nat.mul_le_mul_right t p.1.isLt
          rw [Nat.succ_mul] at hmul; have := p.2.isLt; omega⟩ : Fin (σ * t)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)).symm
    · intro ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ heq
      have hval : c₁.val * t + i₁.val = c₂.val * t + i₂.val := congrArg Fin.val heq
      have hc : c₁.val = c₂.val := by
        have h1 : (c₁.val * t + i₁.val) / t = c₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i₁.isLt, Nat.add_zero]
        have h2 : (c₂.val * t + i₂.val) / t = c₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero]
        rw [← h1, ← h2, hval]
      have hi : i₁.val = i₂.val := by rw [hc] at hval; omega
      exact Prod.ext (Fin.ext hc) (Fin.ext hi)
    · intro blk _
      have hc : blk.val / t < σ :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq blk.isLt (Nat.mul_comm _ _))
      refine ⟨(⟨blk.val / t, hc⟩, ⟨blk.val % t, Nat.mod_lt blk.val ht⟩), Finset.mem_univ _,
        Fin.ext ?_⟩
      change (blk.val / t) * t + blk.val % t = blk.val
      rw [Nat.mul_comm]; exact Nat.div_add_mod blk.val t
  calc cbPref D hσ (cbTotalBlocks m σ)
      = ∑ c : Fin σ, ∑ i : Fin t, cbBlockCount D hσ (c.val * t + i.val) := hsum
    _ = ∑ c : Fin σ, ∑ i : Fin t, cbCount D hσ c i := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
          cbBlockCount_mul_add D hσ c i
    _ = m := sum_cbCount_all D hσ

theorem cbPref_le_m {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) {blk : ℕ}
    (hblk : blk ≤ cbTotalBlocks (trieEdgeCount D) σ) :
    cbPref D hσ blk ≤ trieEdgeCount D :=
  (cbPref_mono D hσ hblk).trans_eq (cbPref_total D hσ)

/-! ## Exact `partialRank` and `select` identities across blocks and `cbUnaryS` -/

/-- Exact prefix rank identity for `bitArrayB D` at position `c * (m + 1) + i * b + off`. -/
theorem rank1_bitArrayB_block {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    (c : Fin σ) (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ))
    (off : Fin (cbBlkLen (trieEdgeCount D) σ i.val)) :
    rank1 (bitArrayB D)
        (c.val * (trieEdgeCount D + 1) + (i.val * cbBlockSize (trieEdgeCount D) σ + off.val)) =
      cbPref D hσ (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) +
        rank1 (cbBlockFn D hσ c i) off.val := by
  let m := trieEdgeCount D
  let m1 := m + 1
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  have hb : 0 < b := cbBlockSize_pos hσ
  have ht : 0 < t := cbNumBlocksPerChar_pos hσ
  have hm1 : 0 < m1 := Nat.succ_pos m
  have hi_lt : i.val < t := i.isLt
  let pos := c.val * m1 + (i.val * b + off.val)
  have hcti_le : c.val * t + i.val < σ * t := by
    have h1 := Nat.mul_le_mul_right t c.isLt
    rw [Nat.succ_mul] at h1; omega
  -- Express `cbPref D hσ (c * t + i)` as the cardinality of earlier `1`s in `bitArrayB D`
  have hpref_eq : cbPref D hσ (c.val * t + i.val) =
      (Finset.univ.filter fun j : Fin (σ * m1) =>
        j.val < c.val * m1 + i.val * b ∧ bitArrayB D j = true).card := by
    have hsum : cbPref D hσ (c.val * t + i.val) =
        ∑ blk ∈ Finset.range (c.val * t + i.val), cbBlockCount D hσ blk := by
      unfold cbPref
      rw [← List.sum_toFinset _ List.nodup_range]
      simp only [List.toFinset_range]
    rw [hsum]
    have hfin : ∑ blk ∈ Finset.range (c.val * t + i.val), cbBlockCount D hσ blk =
        ∑ blk : Fin (c.val * t + i.val),
          (Finset.univ.filter fun o : Fin (cbBlkLen m σ (blk.val % t)) =>
            cbBlockFn D hσ
              ⟨blk.val / t, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_trans blk.isLt hcti_le)
                (Nat.mul_comm _ _))⟩
              ⟨blk.val % t, Nat.mod_lt blk.val ht⟩ o = true).card := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun blk _ => ?_
      have hlt_tot : blk.val < cbTotalBlocks m σ := lt_trans blk.isLt hcti_le
      simp only [cbBlockCount, cbCount, show cbTotalBlocks (trieEdgeCount D) σ =
        cbTotalBlocks m σ from rfl, hlt_tot, ↓reduceDIte, popcount_eq_card_filter]
      rfl
    rw [hfin, ← Finset.card_sigma]
    refine Finset.card_bij
      (fun (p : Σ blk : Fin (c.val * t + i.val), Fin (cbBlkLen m σ (blk.val % t))) _ =>
        have hc' : p.1.val / t < σ :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_trans p.1.isLt hcti_le) (Nat.mul_comm _ _))
        have hx' : p.1.val % t * b + p.2.val < m1 :=
          lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _)
            (cbBlkLen_add_mul_le hσ (Nat.mod_lt p.1.val ht))
        ⟨p.1.val / t * m1 + (p.1.val % t * b + p.2.val), by
          have h1 := Nat.mul_le_mul_right m1 hc'
          rw [Nat.succ_mul] at h1; omega⟩) ?_ ?_ ?_
    · intro ⟨blk, o⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      have hc' : blk.val / t < σ :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_trans blk.isLt hcti_le) (Nat.mul_comm _ _))
      have hx' : blk.val % t * b + o.val < m1 :=
        lt_of_lt_of_le (Nat.add_lt_add_left o.isLt _)
          (cbBlkLen_add_mul_le hσ (Nat.mod_lt blk.val ht))
      have hdm := Nat.div_add_mod blk.val t
      rw [Nat.mul_comm] at hdm
      refine ⟨?_, ?_⟩
      · by_cases hcd : blk.val / t < c.val
        · have h1 := Nat.mul_le_mul_right m1 hcd
          rw [Nat.succ_mul] at h1; omega
        · have hce : blk.val / t = c.val := by
            have hlt_blk : blk.val < c.val * t + i.val := blk.isLt
            by_contra hne
            have hgt : c.val + 1 ≤ blk.val / t := by omega
            have h1 := Nat.mul_le_mul_right t hgt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hmod_lt : blk.val % t < i.val := by
            rw [hce] at hdm; have := blk.isLt; omega
          have ho_lt : o.val < b := lt_of_lt_of_le o.isLt cbBlkLen_le
          have h1 := Nat.mul_le_mul_right b hmod_lt
          rw [Nat.succ_mul] at h1; rw [hce]; omega
      · have hbt := bitArrayB_apply D ⟨blk.val / t, hc'⟩ ⟨blk.val % t * b + o.val, hx'⟩
        simpa only [cbBlockFn] using hbt.trans hp
    · intro ⟨b₁, o₁⟩ _ ⟨b₂, o₂⟩ _ heq
      have hval : b₁.val / t * m1 + (b₁.val % t * b + o₁.val) =
          b₂.val / t * m1 + (b₂.val % t * b + o₂.val) := congrArg Fin.val heq
      have hx1 : b₁.val % t * b + o₁.val < m1 :=
        lt_of_lt_of_le (Nat.add_lt_add_left o₁.isLt _)
          (cbBlkLen_add_mul_le hσ (Nat.mod_lt b₁.val ht))
      have hx2 : b₂.val % t * b + o₂.val < m1 :=
        lt_of_lt_of_le (Nat.add_lt_add_left o₂.isLt _)
          (cbBlkLen_add_mul_le hσ (Nat.mod_lt b₂.val ht))
      have hc_eq : b₁.val / t = b₂.val / t := by
        have h1 : (b₁.val / t * m1 + (b₁.val % t * b + o₁.val)) / m1 = b₁.val / t := by
          rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt hx1, Nat.add_zero]
        have h2 : (b₂.val / t * m1 + (b₂.val % t * b + o₂.val)) / m1 = b₂.val / t := by
          rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt hx2, Nat.add_zero]
        rw [← h1, ← h2, hval]
      have hx_eq : b₁.val % t * b + o₁.val = b₂.val % t * b + o₂.val := by rw [hc_eq] at hval; omega
      have ho1 : o₁.val < b := lt_of_lt_of_le o₁.isLt cbBlkLen_le
      have ho2 : o₂.val < b := lt_of_lt_of_le o₂.isLt cbBlkLen_le
      have hi_eq : b₁.val % t = b₂.val % t := by
        have h1 : (b₁.val % t * b + o₁.val) / b = b₁.val % t := by
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ho1, Nat.add_zero]
        have h2 : (b₂.val % t * b + o₂.val) / b = b₂.val % t := by
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ho2, Nat.add_zero]
        rw [← h1, ← h2, hx_eq]
      have hb_eq : b₁ = b₂ := Fin.ext (by
        have h1 := Nat.div_add_mod b₁.val t; have h2 := Nat.div_add_mod b₂.val t
        rw [Nat.mul_comm] at h1 h2; rw [hc_eq, hi_eq] at h1; omega)
      subst hb_eq
      have ho_eq : o₁ = o₂ := Fin.ext (by omega)
      subst ho_eq; rfl
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      set cj := j.val / m1
      set xj := j.val % m1
      have hcj_lt : cj < σ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))
      have hxj_lt : xj < m1 := Nat.mod_lt j.val hm1
      have hdmj : cj * m1 + xj = j.val := by
        dsimp [cj, xj]; rw [Nat.mul_comm]; exact Nat.div_add_mod j.val m1
      set ij := xj / b
      set oj := xj % b
      have hij_lt : ij < t := by
        dsimp [ij]; rw [Nat.div_lt_iff_lt_mul hb]
        exact lt_of_lt_of_le hxj_lt (le_numBlocks_mul_cbBlockSize hσ)
      have hdm_x : ij * b + oj = xj := by
        dsimp [ij, oj]; rw [Nat.mul_comm]; exact Nat.div_add_mod xj b
      have hoj_lt : oj < cbBlkLen m σ ij := by
        unfold cbBlkLen
        have hdm_x' : ij * cbBlockSize m σ + oj = xj := hdm_x
        exact lt_min (Nat.mod_lt xj hb) (by omega)
      have hblk_lt : cj * t + ij < c.val * t + i.val := by
        by_cases hcc : cj < c.val
        · have h1 := Nat.mul_le_mul_right t hcc
          rw [Nat.succ_mul] at h1; omega
        · have hce : cj = c.val := by
            by_contra hne
            have h1 := Nat.mul_le_mul_right m1 (by omega : c.val + 1 ≤ cj)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hib : i.val * b < m1 := mul_cbBlockSize_lt_of_lt_numBlocks hσ i.isLt
            omega
          have hxi : xj < i.val * b := by rw [hce] at hdmj; omega
          have hij_lt_i : ij < i.val := by
            dsimp [ij]; rw [Nat.div_lt_iff_lt_mul hb]; exact hxi
          rw [hce]; omega
      have hdiv_blk : (cj * t + ij) / t = cj := by
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hij_lt, Nat.add_zero]
      have hmod_blk : (cj * t + ij) % t = ij := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hij_lt]
      refine ⟨⟨⟨cj * t + ij, hblk_lt⟩, ⟨oj, by simpa [hmod_blk] using hoj_lt⟩⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        unfold cbBlockFn; dsimp only
        have hbt := (bitArrayB_eq_true_iff D j).mp hj.2
        have hc_eq : (⟨(cj * t + ij) / t,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_trans hblk_lt hcti_le) (Nat.mul_comm _ _))⟩ :
            Fin σ) = ⟨j.val / m1, hcj_lt⟩ := Fin.ext hdiv_blk
        have hx_eq : (⟨(cj * t + ij) % t * cbBlockSize (trieEdgeCount D) σ + oj,
            lt_of_lt_of_le (Nat.add_lt_add_left (by simpa [hmod_blk] using hoj_lt) _)
              (cbBlkLen_add_mul_le hσ (Nat.mod_lt (cj * t + ij) ht))⟩ : Fin m1) =
            ⟨j.val % m1, hxj_lt⟩ := Fin.ext (by dsimp [xj]; rw [hmod_blk]; exact hdm_x)
        exact (congrArg₂ (bitArrayChar D) hc_eq hx_eq).trans hbt
      · apply Fin.ext
        change (cj * t + ij) / t * m1 + ((cj * t + ij) % t * b + oj) = j.val
        rw [hdiv_blk, hmod_blk, hdm_x, hdmj]
  -- Now split `rank1 (bitArrayB D) pos` into `< c * m1 + i * b` and `[c * m1 + i * b, pos]`
  change rank1 (bitArrayB D) pos =
    cbPref D hσ (c.val * t + i.val) + rank1 (cbBlockFn D hσ c i) off.val
  rw [rank1_eq_card_filter, hpref_eq, rank1_eq_card_filter]
  have hsplit : (Finset.univ.filter fun j : Fin (σ * m1) => j.val ≤ pos ∧ bitArrayB D j = true) =
      (Finset.univ.filter fun j : Fin (σ * m1) =>
          j.val < c.val * m1 + i.val * b ∧ bitArrayB D j = true) ∪
      (Finset.univ.filter fun j : Fin (σ * m1) =>
          c.val * m1 + i.val * b ≤ j.val ∧ j.val ≤ pos ∧ bitArrayB D j = true) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, ht⟩
      by_cases hlt : j.val < c.val * m1 + i.val * b
      · exact Or.inl ⟨hlt, ht⟩
      · exact Or.inr ⟨by omega, hle, ht⟩
    · rintro (⟨hlt, ht⟩ | ⟨_, hle, ht⟩)
      · exact ⟨by omega, ht⟩
      · exact ⟨hle, ht⟩
  rw [hsplit, Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)]
  congr 1
  refine (Finset.card_bij
    (fun (o : Fin (cbBlkLen m σ i.val)) _ =>
      have hx : i.val * b + o.val < m1 :=
        lt_of_lt_of_le (Nat.add_lt_add_left o.isLt _) (cbBlkLen_add_mul_le hσ i.isLt)
      (⟨c.val * m1 + (i.val * b + o.val), by
        have h1 := Nat.mul_le_mul_right m1 c.isLt
        rw [Nat.succ_mul] at h1; omega⟩ : Fin (σ * m1))) ?_ ?_ ?_).symm
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    have hx : i.val * b + o.val < m1 :=
      lt_of_lt_of_le (Nat.add_lt_add_left o.isLt _) (cbBlkLen_add_mul_le hσ i.isLt)
    refine ⟨by omega, by dsimp [pos]; omega, ?_⟩
    have hbt := bitArrayB_apply D c ⟨i.val * b + o.val, hx⟩
    simpa only [cbBlockFn] using hbt.trans ho.2
  · intro o₁ _ o₂ _ heq
    have hval : c.val * m1 + (i.val * b + o₁.val) = c.val * m1 + (i.val * b + o₂.val) :=
      congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    set o := j.val - (c.val * m1 + i.val * b)
    have ho_le : o ≤ off.val := by dsimp [o, pos]; omega
    have ho_lt : o < cbBlkLen m σ i.val := lt_of_le_of_lt ho_le off.isLt
    have hj_eq : c.val * m1 + (i.val * b + o) = j.val := by dsimp [o]; omega
    have hx : i.val * b + o < m1 :=
      lt_of_lt_of_le (Nat.add_lt_add_left ho_lt _) (cbBlkLen_add_mul_le hσ i.isLt)
    refine ⟨⟨o, ho_lt⟩, ?_, Fin.ext hj_eq⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ho_le, ?_⟩
    unfold cbBlockFn; dsimp only
    have hbt := bitArrayB_apply D c ⟨i.val * b + o, hx⟩
    have hje : (⟨c.val * m1 + (i.val * b + o), by
        have h1 := Nat.mul_le_mul_right m1 c.isLt
        rw [Nat.succ_mul] at h1; omega⟩ : Fin (σ * m1)) = j := Fin.ext hj_eq
    rw [hje] at hbt; exact hbt.symm.trans hj.2.2

/-- Exact `partialRankVal` identity for `bitArrayB D` via `cbPref` and `cbBlockFn`. -/
theorem cb_partialRankVal_bitArrayB_eq {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    (pos : Fin (σ * (trieEdgeCount D + 1))) :
    let m := trieEdgeCount D
    let m1 := m + 1
    let b := cbBlockSize m σ
    let t := cbNumBlocksPerChar m σ
    let c : Fin σ := ⟨pos.val / m1,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq pos.isLt (Nat.mul_comm _ _))⟩
    let x := pos.val % m1
    let i : Fin t := ⟨x / b, by
      rw [Nat.div_lt_iff_lt_mul (cbBlockSize_pos hσ)]
      exact lt_of_lt_of_le (Nat.mod_lt pos.val (Nat.succ_pos m))
        (le_numBlocks_mul_cbBlockSize hσ)⟩
    let off : Fin (cbBlkLen m σ i.val) := ⟨x % b, by
      unfold cbBlkLen
      have hdm : x / b * cbBlockSize m σ + x % b = x := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod x b
      have hxlt : x < m + 1 := Nat.mod_lt pos.val (Nat.succ_pos m)
      exact lt_min (Nat.mod_lt x (cbBlockSize_pos hσ)) (by dsimp [i]; omega)⟩
    let r := partialRankVal (cbBlockFn D hσ c i) off
    partialRankVal (bitArrayB D) pos =
      if r = 0 then 0 else cbPref D hσ (c.val * t + i.val) + r := by
  intro m m1 b t c x i off r
  have hdm_p : c.val * m1 + x = pos.val := by
    dsimp [c, x]; rw [Nat.mul_comm]; exact Nat.div_add_mod pos.val m1
  have hdm_x : i.val * b + off.val = x := by
    dsimp [i, off]; rw [Nat.mul_comm]; exact Nat.div_add_mod x b
  have hpos_eq : c.val * m1 + (i.val * b + off.val) = pos.val := by rw [hdm_x, hdm_p]
  have hbit_eq : cbBlockFn D hσ c i off = bitArrayB D pos := by
    have hxlt : i.val * b + off.val < m1 := by
      rw [hdm_x]; exact Nat.mod_lt pos.val (Nat.succ_pos m)
    have hbt := bitArrayB_apply D c ⟨i.val * b + off.val, hxlt⟩
    have hfin : (⟨c.val * m1 + (i.val * b + off.val), by
        have h1 := Nat.mul_le_mul_right m1 c.isLt
        rw [Nat.succ_mul] at h1; omega⟩ : Fin (σ * m1)) = pos :=
      Fin.ext hpos_eq
    rw [hfin] at hbt
    simpa only [cbBlockFn] using hbt.symm
  cases hbval : bitArrayB D pos
  · have hblk_f : cbBlockFn D hσ c i off = false := hbit_eq.trans hbval
    have hr0 : r = 0 := (partialRankVal_eq_iff (cbBlockFn D hσ c i) off 0).2.mp
      (by rw [partialRank1_apply]; simp [hblk_f])
    have hp0 : partialRankVal (bitArrayB D) pos = 0 :=
      (partialRankVal_eq_iff (bitArrayB D) pos 0).2.mp
        (by rw [partialRank1_apply]; simp [hbval])
    simp only [hp0, hr0, ↓reduceIte]
  · have hblk_t : cbBlockFn D hσ c i off = true := hbit_eq.trans hbval
    have hr_spec := (partialRankVal_eq_iff (cbBlockFn D hσ c i) off
        (rank1 (cbBlockFn D hσ c i) off.val)).1.mp
      (by rw [partialRank1_apply]; simp [hblk_t])
    have hp_spec := (partialRankVal_eq_iff (bitArrayB D) pos
        (rank1 (bitArrayB D) pos.val)).1.mp
      (by rw [partialRank1_apply]; simp [hbval])
    have hr_ne : r ≠ 0 := by dsimp [r]; rw [hr_spec.2]; exact hr_spec.1
    simp only [hr_ne, ↓reduceIte]
    rw [hp_spec.2, show r = rank1 (cbBlockFn D hσ c i) off.val from hr_spec.2, ← hpos_eq]
    exact rank1_bitArrayB_block D hσ c i off

/-! ## Unary block-count selector bitvector `cbUnaryS` (`main.tex:240`) -/

/-- Unary bit list `1^{n_0} 0 1^{n_1} 0 ⋯ 1^{n_{N_blk - 1}} 0` (`main.tex:240`). -/
def cbUnarySList {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List Bool :=
  ((List.range (cbTotalBlocks (trieEdgeCount D) σ)).map fun blk =>
    List.replicate (cbBlockCount D hσ blk) true ++ [false]).flatten

theorem length_cbUnarySList_prefix {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (k : ℕ) :
    (((List.range k).map fun blk =>
      List.replicate (cbBlockCount D hσ blk) true ++ [false]).flatten).length =
      cbPref D hσ k + k := by
  induction k with
  | zero => simp [cbPref_zero]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, ih, List.length_append, List.length_replicate,
      List.length_singleton, cbPref_succ]
    omega

theorem count_true_cbUnarySList_prefix {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (k : ℕ) :
    (((List.range k).map fun blk =>
      List.replicate (cbBlockCount D hσ blk) true ++ [false]).flatten).count true =
      cbPref D hσ k := by
  induction k with
  | zero => simp [cbPref_zero]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.count_append, ih, List.count_append, List.count_replicate,
      cbPref_succ]
    simp

theorem length_cbUnarySList {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    (cbUnarySList D hσ).length = trieEdgeCount D + cbTotalBlocks (trieEdgeCount D) σ := by
  unfold cbUnarySList
  rw [length_cbUnarySList_prefix, cbPref_total]

/-- Unary selector bitvector `S : Fin (m + N_blk) → Bool` (`main.tex:240`). -/
def cbUnaryS {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    Fin (trieEdgeCount D + cbTotalBlocks (trieEdgeCount D) σ) → Bool :=
  fun j => (cbUnarySList D hσ)[j.val]'(by rw [length_cbUnarySList]; exact j.isLt)

theorem popcount_cbUnaryS {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    popcount (cbUnaryS D hσ) = trieEdgeCount D := by
  have h1 : popcount (cbUnaryS D hσ) = (cbUnarySList D hσ).count true := by
    rw [popcount_eq_card_filter]
    have hofFn : List.ofFn (cbUnaryS D hσ) = cbUnarySList D hσ := by
      apply List.ext_getElem (by rw [List.length_ofFn, length_cbUnarySList])
      intro i hi _; simp [cbUnaryS]
    rw [← hofFn, List.count_eq_length_filter]
    have hfin : (List.ofFn (cbUnaryS D hσ)).filter (· == true) =
        ((List.finRange (trieEdgeCount D + cbTotalBlocks (trieEdgeCount D) σ)).filter fun j =>
          cbUnaryS D hσ j).map (cbUnaryS D hσ) := by
      rw [List.ofFn_eq_map, List.filter_map]; congr 1
    rw [hfin, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j; simp
  rw [h1]
  unfold cbUnarySList
  rw [count_true_cbUnarySList_prefix, cbPref_total]

/-- Exact `select` decomposition for `cbUnaryS` and `bitArrayB D` (`main.tex:240`):
for `1 ≤ k ≤ m`, `p := selPos (cbUnaryS D hσ) k` yields `blk = p + 1 - k < N_blk`,
`1 ≤ k - cbPref blk ≤ cbBlockCount blk`, and `selPos (bitArrayB D) k` equals the shifted
in-block `selPos`. -/
theorem cb_selPos_bitArrayB_eq {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ trieEdgeCount D) :
    let m := trieEdgeCount D
    let t := cbNumBlocksPerChar m σ
    let b := cbBlockSize m σ
    let p := selPos (cbUnaryS D hσ) k
    let blk := p + 1 - k
    ∃ (hblk : blk < cbTotalBlocks m σ),
      have ht : 0 < t := cbNumBlocksPerChar_pos hσ
      have hc : blk / t < σ :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hblk (by unfold cbTotalBlocks; exact Nat.mul_comm _ _))
      cbPref D hσ blk < k ∧
      k ≤ cbPref D hσ blk + cbBlockCount D hσ blk ∧
      selPos (bitArrayB D) k =
        (blk / t) * (m + 1) + (blk % t) * b +
          selPos (cbBlockFn D hσ ⟨blk / t, hc⟩ ⟨blk % t, Nat.mod_lt blk ht⟩)
            (k - cbPref D hσ blk) := by
  intro m t b p blk
  set N := cbTotalBlocks m σ
  have ht : 0 < t := cbNumBlocksPerChar_pos hσ
  have hb : 0 < b := cbBlockSize_pos hσ
  have hex : ∃ blk₀ < N, cbPref D hσ blk₀ < k ∧ k ≤ cbPref D hσ (blk₀ + 1) := by
    have hN : k ≤ cbPref D hσ N := by rw [cbPref_total]; exact hkm
    suffices ∀ n, k ≤ cbPref D hσ n → ∃ blk₀ < n, cbPref D hσ blk₀ < k ∧
        k ≤ cbPref D hσ (blk₀ + 1) from this N hN
    intro n
    induction n with
    | zero => intro h; rw [cbPref_zero] at h; omega
    | succ n ih =>
      intro hn
      by_cases hprev : k ≤ cbPref D hσ n
      · obtain ⟨blk₀, hlt, h1, h2⟩ := ih hprev
        exact ⟨blk₀, by omega, h1, h2⟩
      · exact ⟨n, Nat.lt_succ_self n, by omega, hn⟩
  obtain ⟨blk₀, hblk₀_lt, hlt_pref, hle_next⟩ := hex
  rw [cbPref_succ] at hle_next
  set pos₀ := k + blk₀ - 1
  have hpos₀_lt : pos₀ < m + N := by
    have hleN : cbPref D hσ (blk₀ + 1) ≤ m :=
      cbPref_le_m D hσ (show blk₀ + 1 ≤ cbTotalBlocks (trieEdgeCount D) σ from hblk₀_lt)
    rw [cbPref_succ] at hleN; dsimp [pos₀]; omega
  have hlist_split : cbUnarySList D hσ =
      (((List.range blk₀).map fun j =>
          List.replicate (cbBlockCount D hσ j) true ++ [false]).flatten) ++
      (List.replicate (cbBlockCount D hσ blk₀) true ++ [false]) ++
      (((List.range (N - blk₀ - 1)).map fun j =>
          List.replicate (cbBlockCount D hσ (blk₀ + 1 + j)) true ++ [false]).flatten) := by
    unfold cbUnarySList
    have hr : List.range N = List.range blk₀ ++ [blk₀] ++
        (List.range (N - blk₀ - 1)).map (blk₀ + 1 + ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        rw [List.getElem_range]
        by_cases ha : idx < blk₀
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_range]
        · by_cases hb' : idx = blk₀
          · subst hb'
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_range, List.length_singleton,
              List.getElem_map, List.getElem_range]
            omega
    rw [show cbTotalBlocks (trieEdgeCount D) σ = N from rfl, hr, List.map_append,
      List.map_append, List.map_singleton, List.map_map, List.flatten_append, List.flatten_append,
      List.flatten_singleton]
    rfl
  set prefList := ((List.range blk₀).map fun j =>
    List.replicate (cbBlockCount D hσ j) true ++ [false]).flatten
  have hprefList_len : prefList.length = cbPref D hσ blk₀ + blk₀ :=
    length_cbUnarySList_prefix D hσ blk₀
  have hprefList_cnt : prefList.count true = cbPref D hσ blk₀ :=
    count_true_cbUnarySList_prefix D hσ blk₀
  have hS_true : cbUnaryS D hσ ⟨pos₀, hpos₀_lt⟩ = true := by
    unfold cbUnaryS
    have haux : ∀ (l : List Bool) (hl : pos₀ < l.length),
        l = prefList ++ (List.replicate (cbBlockCount D hσ blk₀) true ++ [false]) ++
          (((List.range (N - blk₀ - 1)).map fun j =>
            List.replicate (cbBlockCount D hσ (blk₀ + 1 + j)) true ++ [false]).flatten) →
        l[pos₀]'hl = true := by
      rintro _ hl rfl
      have hmid_lt : pos₀ - prefList.length < cbBlockCount D hσ blk₀ := by omega
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact haux _ _ hlist_split
  have hS_rank : rank1 (cbUnaryS D hσ) pos₀ = k := by
    have hrank_cnt : rank1 (cbUnaryS D hσ) pos₀ =
        ((cbUnarySList D hσ).take (pos₀ + 1)).count true := by
      rw [rank1_eq_card_filter]
      have htake_eq : (cbUnarySList D hσ).take (pos₀ + 1) =
          ((List.finRange (m + N)).take (pos₀ + 1)).map (cbUnaryS D hσ) := by
        apply List.ext_getElem
        · rw [List.length_take, length_cbUnarySList, List.length_map, List.length_take,
            List.length_finRange]
        · intro idx hi1 hi2
          rw [List.getElem_take, List.getElem_map, List.getElem_take, List.getElem_finRange]
          rfl
      rw [htake_eq, List.count_eq_length_filter, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup (((List.nodup_finRange _).take).filter _)]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, beq_iff_eq]
      constructor
      · rintro ⟨hle, ht'⟩
        refine ⟨?_, ht'⟩
        have hj_lt : j.val < m + N := j.isLt
        have hidx : j.val < ((List.finRange (m + N)).take (pos₀ + 1)).length := by
          rw [List.length_take, List.length_finRange]; omega
        have hget : ((List.finRange (m + N)).take (pos₀ + 1))[j.val]'hidx = j := by
          rw [List.getElem_take, List.getElem_finRange]; rfl
        rw [← hget]; exact List.getElem_mem hidx
      · rintro ⟨hmem, ht'⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_take, List.length_finRange] at hidx
        rw [List.getElem_take, List.getElem_finRange] at hget
        have hjv : j.val = idx := by rw [← hget]; rfl
        exact ⟨by omega, ht'⟩
    rw [hrank_cnt, hlist_split, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega), List.count_append, hprefList_cnt]
    have hrem : pos₀ + 1 - prefList.length = k - cbPref D hσ blk₀ := by omega
    rw [hrem, List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by rw [List.length_replicate]; omega),
      List.take_replicate, min_eq_left (by omega), List.count_replicate]
    simp; omega
  have hp_eq : p = pos₀ := by
    have h1 := select1_eq_some_selPos (cbUnaryS D hσ) hk1 (by rw [popcount_cbUnaryS]; exact hkm)
    have h2 := select1_rank1 (cbUnaryS D hσ) hS_true
    rw [hS_rank] at h2
    exact congrArg Fin.val (Option.some.inj (h1.symm.trans h2))
  have hblk_eq : blk = blk₀ := by dsimp [blk]; omega
  have hblk_lt' : blk < cbTotalBlocks m σ := hblk_eq ▸ hblk₀_lt
  refine ⟨hblk_lt', hblk_eq ▸ hlt_pref, hblk_eq ▸ hle_next, ?_⟩
  set c : Fin σ := ⟨blk / t,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hblk_lt'
      (by unfold cbTotalBlocks; exact Nat.mul_comm _ _))⟩
  set i : Fin t := ⟨blk % t, Nat.mod_lt blk ht⟩
  have hcb_cnt : cbCount D hσ c i = cbBlockCount D hσ blk := by
    have h1 := cbBlockCount_mul_add D hσ c i
    have hdm : c.val * t + i.val = blk := by
      dsimp [c, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod blk t
    rw [hdm] at h1; exact h1.symm
  set k' := k - cbPref D hσ blk
  have hk'1 : 1 ≤ k' := by
    have : cbPref D hσ blk < k := hblk_eq ▸ hlt_pref
    omega
  have hk'2 : k' ≤ popcount (cbBlockFn D hσ c i) := by
    change k' ≤ cbCount D hσ c i
    have : k ≤ cbPref D hσ blk + cbBlockCount D hσ blk := hblk_eq ▸ hle_next
    rw [hcb_cnt]; omega
  obtain ⟨off, hoff_sel⟩ := select1_exists_of_le (cbBlockFn D hσ c i) hk'1 hk'2
  have hoff_spec := (select1_eq_some_iff (cbBlockFn D hσ c i) k' off).mp hoff_sel
  have hsel_blk : selPos (cbBlockFn D hσ c i) k' = off.val := by
    have h1 := select1_eq_some_selPos (cbBlockFn D hσ c i) hk'1 hk'2
    exact congrArg Fin.val (Option.some.inj (h1.symm.trans hoff_sel))
  rw [hsel_blk]
  have hx_lt : i.val * b + off.val < m + 1 :=
    lt_of_lt_of_le (Nat.add_lt_add_left off.isLt _) (cbBlkLen_add_mul_le hσ i.isLt)
  let gpos : Fin (σ * (m + 1)) := ⟨c.val * (m + 1) + (i.val * b + off.val), by
    have h1 := Nat.mul_le_mul_right (m + 1) c.isLt
    rw [Nat.succ_mul] at h1; omega⟩
  have hgpos_true : bitArrayB D gpos = true := by
    have hbt := bitArrayB_apply D c ⟨i.val * b + off.val, hx_lt⟩
    simpa only [gpos, cbBlockFn] using hbt.trans hoff_spec.1
  have hgpos_rank : rank1 (bitArrayB D) gpos.val = k := by
    have hr := rank1_bitArrayB_block D hσ c i off
    have hdm : c.val * t + i.val = blk := by
      dsimp [c, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod blk t
    rw [hdm, hoff_spec.2] at hr
    dsimp [gpos]
    rw [hr]; have : cbPref D hσ blk < k := hblk_eq ▸ hlt_pref; omega
  have hsel_gpos : selPos (bitArrayB D) k = gpos.val := by
    have h1 := select1_eq_some_selPos (bitArrayB D) hk1 (by rw [popcount_bitArrayB]; exact hkm)
    have h2 := select1_rank1 (bitArrayB D) hgpos_true
    rw [hgpos_rank] at h2
    exact congrArg Fin.val (Option.some.inj (h1.symm.trans h2))
  rw [hsel_gpos]; dsimp [gpos, c, i]; omega

end Papers.arxiv_1811_01248
