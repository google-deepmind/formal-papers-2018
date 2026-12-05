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

public import Papers.arxiv_1811_01248.SuccinctBitVectorDenseEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Space and Addressability Bounds for Dense Succinct Bitvectors

This module proves the explicit bit-length bound for `encodeDense` and the Word-RAM
pointer/addressability bounds needed by `SuccinctBitVectorDense.lean`.

## Main results

* `Papers.arxiv_1811_01248.length_encodeDenseLarge_le`: quantitative space bound on the large
  Regime-1 branch (`log₂ C(n, m) + 1000000 * M_ref * (log₂ (L + 4))² / √(L + 4)`).
* `Papers.arxiv_1811_01248.length_encodeDense_le`: unified Regime-1 space bound.
* `Papers.arxiv_1811_01248.largeBptr_le_w`, `length_encodeDenseLarge_lt_two_pow_B_ptr`,
  `two_pow_largeBptr_lt_two_pow_w`, `length_encodeDense_lt_two_pow_w`: Word-RAM addressability.
-/

public section

namespace Papers.arxiv_1811_01248

private theorem add_two_pow18_le {L : ℕ} (hL : denseThresholdL ≤ L) :
    (L + 2) ^ 18 ≤ 2 * L ^ 18 := by
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have h100 : 100 * (L + 2) ≤ 101 * L := by omega
  have hp : (100 * (L + 2)) ^ 18 ≤ (101 * L) ^ 18 := Nat.pow_le_pow_left h100 18
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  have hnum : 101 ^ 18 ≤ 2 * 100 ^ 18 := by norm_num
  have h2 : 100 ^ 18 * (L + 2) ^ 18 ≤ 100 ^ 18 * (2 * L ^ 18) :=
    calc 100 ^ 18 * (L + 2) ^ 18 ≤ 101 ^ 18 * L ^ 18 := hp
      _ ≤ (2 * 100 ^ 18) * L ^ 18 := Nat.mul_le_mul_right _ hnum
      _ = 100 ^ 18 * (2 * L ^ 18) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

private theorem pow3_le_M {L M_ref : ℕ} (hL : denseThresholdL ≤ L) (hML : 2 ^ L ≤ M_ref) :
    L ^ 3 ≤ M_ref := by
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hlog := lt_two_pow_log_succ L
  have h3 : L ^ 3 ≤ 2 ^ (3 * (Nat.log 2 L + 1)) := by
    calc L ^ 3 ≤ (2 ^ (Nat.log 2 L + 1)) ^ 3 := Nat.pow_le_pow_left hlog.le 3
      _ = 2 ^ (3 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hexp : 3 * (Nat.log 2 L + 1) ≤ L := by have := linear1000_log_le_div20 hLge; omega
  exact h3.trans ((Nat.pow_le_pow_right (by norm_num) hexp).trans hML)

private theorem div_S_top_le {n M_ref : ℕ}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    n / (mkDenseParams (Nat.log 2 M_ref)).S_top ≤ 2 * M_ref / (Nat.log 2 M_ref) ^ 3 := by
  set L := Nat.log 2 M_ref
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hSge : L ^ 21 ≤ (mkDenseParams L).S_top := denseParams_S_top_ge hL
  have h18 : (L + 2) ^ 18 ≤ 2 * L ^ 18 := add_two_pow18_le hL
  have h1 : n / (mkDenseParams L).S_top ≤ n / L ^ 21 := Nat.div_le_div_left hSge (by positivity)
  have h2 : n / L ^ 21 ≤ (2 * M_ref * L ^ 18) / L ^ 21 := Nat.div_le_div_right (by
    calc n ≤ M_ref * (L + 2) ^ 18 := hn_le
      _ ≤ M_ref * (2 * L ^ 18) := Nat.mul_le_mul_left _ h18
      _ = 2 * M_ref * L ^ 18 := by ring)
  have hpow : L ^ 21 = L ^ 3 * L ^ 18 := by rw [← Nat.pow_add]
  rw [hpow, Nat.mul_div_mul_right _ _ (by positivity)] at h2
  rw [← hpow] at h2
  exact h1.trans h2

private theorem denseNumQ_le {n M_ref : ℕ}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    denseNumQ (mkDenseParams (Nat.log 2 M_ref)) n ≤ 3 * M_ref / (Nat.log 2 M_ref) ^ 3 := by
  set L := Nat.log 2 M_ref
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hdiv : n / (mkDenseParams L).S_top ≤ 2 * M_ref / L ^ 3 := div_S_top_le hL hn_le
  have hL3_le : L ^ 3 ≤ M_ref := pow3_le_M hL (two_pow_log_le hMpos)
  have h1_le : 1 ≤ M_ref / L ^ 3 :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hL3_le)
  have hadd : 2 * M_ref / L ^ 3 + M_ref / L ^ 3 ≤ 3 * M_ref / L ^ 3 := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    rw [Nat.add_mul]
    have h1 := Nat.div_mul_le_self (2 * M_ref) (L ^ 3)
    have h2 := Nat.div_mul_le_self M_ref (L ^ 3)
    omega
  rw [denseNumQ_eq]
  change n / (mkDenseParams L).S_top + 1 ≤ 3 * M_ref / L ^ 3
  omega

private theorem denseNumSelBlocks_le {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref) (hm_le : popcount f ≤ M_ref) :
    denseNumSelBlocks (mkDenseParams (Nat.log 2 M_ref)) f ≤
      2 * M_ref / (Nat.log 2 M_ref) ^ 3 := by
  set L := Nat.log 2 M_ref
  have hL3_le : L ^ 3 ≤ M_ref := pow3_le_M hL (two_pow_log_le hMpos)
  rw [denseNumSelBlocks_eq, mkDenseParams_G]
  exact Nat.div_le_div_right (by omega)

private theorem denseLarge_nonblock_le {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    let L := Nat.log 2 M_ref
    let p := mkDenseParams L
    let Q := denseNumQ p n
    let numSB := denseNumSelBlocks p f
    (denseHb n + denseHeaderLen * p.B_ptr) +
      ((tablePred p).length + (tableRank p).length + (tableSel p).length) +
      (Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr +
      (denseSelBlocks p f).length * denseSelTreeBits p + Q ≤ 208 * (M_ref / L) := by
  dsimp only
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  set Q := denseNumQ p n
  set numSB := denseNumSelBlocks p f
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hML : 2 ^ L ≤ M_ref := two_pow_log_le hMpos
  have hBptr_le : p.B_ptr ≤ 2 * L := B_ptr_le_two_L hL
  have hQ_le : Q ≤ 3 * M_ref / L ^ 3 := denseNumQ_le hL hMpos hn_le
  have hnumSB_le : numSB ≤ 2 * M_ref / L ^ 3 := denseNumSelBlocks_le f hL hMpos hm_le
  have hL3_le : L ^ 3 ≤ M_ref := pow3_le_M hL hML
  have hL_le_MdivL : L ≤ M_ref / L := by
    have hsq : L * L ≤ M_ref := by
      have h1 : L * L ≤ L ^ 3 := by
        have : L ^ 3 = L * L * L := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact h1.trans hL3_le
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hsq
  -- 1. Header (`hb + 24 * B_ptr ≤ 100 * L`)
  have hhdr_le : denseHb n + denseHeaderLen * p.B_ptr ≤ 100 * L := by
    have hhb : denseHb n ≤ 2 * L := by
      have h18 := add_two_pow18_le hL
      have hL18 : 2 * L ^ 18 < 2 ^ (L / 2) := by
        have hlt := lt_two_pow_log_succ L
        have hp : L ^ 18 ≤ 2 ^ (18 * (Nat.log 2 L + 1)) := by
          calc L ^ 18 ≤ (2 ^ (Nat.log 2 L + 1)) ^ 18 := Nat.pow_le_pow_left hlt.le 18
            _ = 2 ^ (18 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        have hexp : 18 * (Nat.log 2 L + 1) + 1 < L / 2 := by
          have := linear1000_log_le_div20 hLge; omega
        calc 2 * L ^ 18 ≤ 2 * 2 ^ (18 * (Nat.log 2 L + 1)) := Nat.mul_le_mul_left 2 hp
          _ = 2 ^ (18 * (Nat.log 2 L + 1) + 1) := by rw [Nat.pow_succ']
          _ < 2 ^ (L / 2) := Nat.pow_lt_pow_right (by norm_num) hexp
      have hM_lt : M_ref < 2 ^ (L + 1) := lt_two_pow_log_succ M_ref
      have hn16 : n + 16 < 2 ^ (2 * L) := by
        have hn_lt : n < 2 ^ (L + 1) * 2 ^ (L / 2) := by
          calc n ≤ M_ref * (L + 2) ^ 18 := hn_le
            _ ≤ M_ref * (2 * L ^ 18) := Nat.mul_le_mul_left _ h18
            _ < 2 ^ (L + 1) * 2 ^ (L / 2) := Nat.mul_lt_mul'' hM_lt hL18
        have hexp : L + 1 + L / 2 + 1 ≤ 2 * L := by omega
        have h16 : 16 ≤ 2 ^ (L + 1 + L / 2) :=
          le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc n + 16 < 2 ^ (L + 1 + L / 2) + 2 ^ (L + 1 + L / 2) := by
              rw [Nat.pow_add] at h16 ⊢; omega
          _ = 2 ^ (L + 1 + L / 2 + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) hexp
      have hlogn : Nat.log 2 (n + 16) < 2 * L :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hn16
      rw [denseHb_eq]
      have hlog2 : Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) < L := by
        have h26 : 8 * L + 64 < 2 ^ (L / 2) := by
          have := linear200_le_two_pow_half (k := L) (by omega); omega
        have hlt1 : 4 * Nat.log 2 (n + 16) + 64 < 2 ^ L :=
          lt_of_lt_of_le (by omega)
            (le_trans h26.le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        exact (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt1
      omega
    rw [denseHeaderLen_eq]; omega
  -- 2. Four-Russians tables (`≤ 3 * (M_ref / L)`)
  have htables_le : (tablePred p).length + (tableRank p).length + (tableSel p).length ≤
      3 * (M_ref / L) := by
    have hBcnt_L : p.B_cnt ≤ L ^ 4 := by
      have := linear1000_log_le_div20 hLge
      have hB : p.B_cnt ≤ L := by rw [mkDenseParams_B_cnt]; omega
      exact hB.trans (Nat.le_self_pow (by norm_num) L)
    have hq := poly_mul_quarter_pow_le hLge hML
    have hp1 : (tablePred p).length ≤ M_ref / L := by
      rw [length_tablePred]
      have h1 : 2 ^ ((p.r + 1) * p.B_cnt) ≤ 2 ^ (L / 4) :=
        Nat.pow_le_pow_right (by norm_num) (denseParams_pred_bits_le hL)
      exact (Nat.mul_le_mul h1 hBcnt_L).trans (by rw [Nat.mul_comm]; exact hq)
    have hp2 : (tableRank p).length ≤ M_ref / L := by
      rw [length_tableRank]
      have hpL : p.L = L := mkDenseParams_L L
      rw [hpL]
      have h1 : (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) * (p.S_top + 1) ≤ 2 ^ (L / 4) :=
        denseParams_leaf_table_entries_le hL
      exact (Nat.mul_le_mul h1 hBcnt_L).trans (by rw [Nat.mul_comm]; exact hq)
    have hp3 : (tableSel p).length ≤ (tableRank p).length := by
      rw [length_tableSel, length_tableRank]
      have hbS : p.b_max + 1 ≤ p.S_top + 1 := by
        have h1 : p.b_max ≤ L := by rw [mkDenseParams_b_max]; omega
        have h2 : L ≤ L ^ 21 := Nat.le_self_pow (by norm_num) L
        have h3 : L ^ 21 ≤ p.S_top := denseParams_S_top_ge hL
        omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbS)
    omega
  -- 3. Superblock & select-block directories (`≤ 100 * (M_ref / L)`)
  have hdir_le : (Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr ≤ 100 * (M_ref / L) := by
    have hQ' : Q ≤ 3 * (M_ref / L ^ 3) + 2 := by
      have h1 : 3 * M_ref / L ^ 3 ≤ 3 * (M_ref / L ^ 3) + 2 := by
        have := Nat.div_add_mod M_ref (L ^ 3)
        have hmod := Nat.mod_lt M_ref (by positivity : 0 < L ^ 3)
        have hlt : 3 * M_ref < (3 * (M_ref / L ^ 3) + 3) * L ^ 3 := by nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt)
      omega
    have hS' : numSB ≤ 2 * (M_ref / L ^ 3) + 1 := by
      have h1 : 2 * M_ref / L ^ 3 ≤ 2 * (M_ref / L ^ 3) + 1 := by
        have := Nat.div_add_mod M_ref (L ^ 3)
        have hmod := Nat.mod_lt M_ref (by positivity : 0 < L ^ 3)
        have hlt : 2 * M_ref < (2 * (M_ref / L ^ 3) + 2) * L ^ 3 := by nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt)
      omega
    have h1_le : 1 ≤ M_ref / L ^ 3 :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hL3_le)
    have hdiv_step : (M_ref / L ^ 3) * L ≤ M_ref / L := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : (M_ref / L ^ 3) * L ^ 3 ≤ M_ref := Nat.div_mul_le_self _ _
      have h2 : L * L ≤ L ^ 3 := by
        have : L ^ 3 = L * L * L := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    calc (Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr
        ≤ (25 * (M_ref / L ^ 3)) * (2 * L) := Nat.mul_le_mul (by omega) hBptr_le
      _ = 50 * ((M_ref / L ^ 3) * L) := by ring
      _ ≤ 100 * (M_ref / L) := by omega
  -- 4. Dense select-block trees (`≤ M_ref / L`)
  have hdense_le : (denseSelBlocks p f).length * denseSelTreeBits p ≤ M_ref / L := by
    have hd_card : (denseSelBlocks p f).length ≤ numSB := length_denseSelBlocks_le p f
    have htree_half : 2 * denseSelTreeBits p ≤ L ^ 2 := by
      rw [denseSelTreeBits_eq]
      have hr2 : p.r ^ 2 ≤ L := denseParams_r_sq_le L
      have hr_ge : 2 ^ 13 ≤ p.r := denseParams_r_ge hL
      have h1 : 1 + p.r + p.r ^ 2 ≤ 2 * L := by nlinarith
      have h2 : p.r * p.B_cnt ≤ L / 4 :=
        (Nat.mul_le_mul_right _ (Nat.le_succ p.r)).trans (denseParams_pred_bits_le hL)
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      nlinarith
    have hmul2 : (denseSelBlocks p f).length * denseSelTreeBits p * L ≤ M_ref := by
      have hstep : 2 * ((denseSelBlocks p f).length * denseSelTreeBits p * L) ≤ 2 * M_ref :=
        calc 2 * ((denseSelBlocks p f).length * denseSelTreeBits p * L)
            = (denseSelBlocks p f).length * (2 * denseSelTreeBits p) * L := by ring
          _ ≤ (2 * M_ref / L ^ 3) * L ^ 2 * L :=
              Nat.mul_le_mul_right L (Nat.mul_le_mul (hd_card.trans hnumSB_le) htree_half)
          _ = (2 * M_ref / L ^ 3) * L ^ 3 := by ring
          _ ≤ 2 * M_ref := Nat.div_mul_le_self _ _
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul2
  -- 5. `Q ≤ M_ref / L`
  have hQ_le_MdivL : Q ≤ M_ref / L := by
    have h3L : (3 * M_ref / L ^ 3) * L ≤ M_ref := by
      have h3 : 3 ≤ L ^ 2 := by nlinarith
      have hstep : 3 * ((3 * M_ref / L ^ 3) * L) ≤ 3 * M_ref :=
        calc 3 * ((3 * M_ref / L ^ 3) * L)
            ≤ L ^ 2 * ((3 * M_ref / L ^ 3) * L) := Nat.mul_le_mul_right _ h3
          _ = (3 * M_ref / L ^ 3) * L ^ 3 := by ring
          _ ≤ 3 * M_ref := Nat.div_mul_le_self _ _
      omega
    exact hQ_le.trans ((Nat.le_div_iff_mul_le (by omega)).mpr h3L)
  omega

private theorem denseLarge_sparse_mul_r_le {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    let p := mkDenseParams (Nat.log 2 M_ref)
    (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r ≤ 12 * M_ref := by
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hG_pos : 0 < p.G := by rw [mkDenseParams_G]; positivity
  have hsp := sparseSelBlocks_length_mul_le p f hG_pos
  have hdiv := div_S_top_le hL hn_le
  have hBptr_le : p.B_ptr ≤ 2 * L := B_ptr_le_two_L hL
  have hmul : (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r ^ 3 ≤ 4 * M_ref * L :=
    calc (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r ^ 3
        = ((sparseSelBlocks p f).length * p.r ^ 3) * (p.G * p.B_ptr) := by ring
      _ ≤ (2 * M_ref / L ^ 3) * (L ^ 3 * (2 * L)) := by
          rw [mkDenseParams_G]
          exact Nat.mul_le_mul (hsp.trans hdiv) (Nat.mul_le_mul_left _ hBptr_le)
      _ = ((2 * M_ref / L ^ 3) * L ^ 3) * (2 * L) := by ring
      _ ≤ (2 * M_ref) * (2 * L) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = 4 * M_ref * L := by ring
  have hr2_ge : L ≤ 3 * p.r ^ 2 := by
    have hhalf : L / 2 ≤ p.r ^ 2 := denseParams_half_le_r_sq hL; omega
  have h1 : (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r * L ≤ 12 * M_ref * L :=
    calc (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r * L
        ≤ (sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r * (3 * p.r ^ 2) :=
          Nat.mul_le_mul_left _ hr2_ge
      _ = 3 * ((sparseSelBlocks p f).length * (p.G * p.B_ptr) * p.r ^ 3) := by ring
      _ ≤ 3 * (4 * M_ref * L) := Nat.mul_le_mul_left 3 hmul
      _ = 12 * M_ref * L := by ring
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

private theorem denseLarge_blocks_le {n L : ℕ} (hL : denseThresholdL ≤ L) (f : Fin n → Bool) :
    let p := mkDenseParams L
    let Q := denseNumQ p n
    let sbTrees := (List.range Q).map fun sb => encodeSubtree p f denseDepth (sb * p.S_top)
    (sbTrees.flatten.length : ℝ) ≤
      Real.logb 2 (Nat.choose n (popcount f) : ℝ) + (Q : ℝ) +
        ((∑ sb ∈ Finset.range Q, countInternal p f denseDepth (sb * p.S_top) : ℕ) : ℝ) *
          ((p.r + p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) := by
  dsimp only
  set p := mkDenseParams L
  set Q := denseNumQ p n
  set sbTrees := (List.range Q).map fun sb => encodeSubtree p f denseDepth (sb * p.S_top)
  have hSp : p.S_top = p.r ^ denseDepth := mkDenseParams_S_top L
  have hr_pos : 0 < p.r := denseParams_r_pos hL
  have hS_pos : 0 < p.S_top := by rw [mkDenseParams_S_top]; exact Nat.pow_pos hr_pos
  have hQn : n ≤ Q * p.S_top := by
    dsimp only [Q]; rw [denseNumQ_eq]; have := Nat.lt_div_mul_add (a := n) hS_pos
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hflat : (sbTrees.flatten.length : ℝ) =
      ∑ sb ∈ Finset.range Q, ((encodeSubtree p f denseDepth (sb * p.S_top)).length : ℝ) := by
    dsimp only [sbTrees]; rw [List.length_flatten, List.map_map]
    have hsum_range : ∀ k (g : ℕ → ℕ), ((List.range k).map g).sum =
        ∑ j ∈ Finset.range k, g j := by
      intro k g; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ihk]
    exact_mod_cast hsum_range Q (fun sb => (encodeSubtree p f denseDepth (sb * p.S_top)).length)
  have hsum_len : ∑ sb ∈ Finset.range Q, min p.S_top (n - sb * p.S_top) = n := by
    have haux : ∀ k, ∑ sb ∈ Finset.range k, min p.S_top (n - sb * p.S_top) =
        min (k * p.S_top) n := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk, Nat.succ_mul]; omega
    rw [haux Q]; exact min_eq_right hQn
  have hsum_c : ∑ sb ∈ Finset.range Q, slicePopcount f (sb * p.S_top) p.S_top = popcount f := by
    have hmul := slicePopcount_mul f 0 Q p.S_top
    simp only [Nat.zero_add] at hmul
    rw [← hmul]; exact slicePopcount_zero_full f hQn
  have hlog_sum : ∑ sb ∈ Finset.range Q,
        Real.logb 2 (Nat.choose (min p.S_top (n - sb * p.S_top))
          (slicePopcount f (sb * p.S_top) p.S_top) : ℝ) ≤
      Real.logb 2 (Nat.choose n (popcount f) : ℝ) := by
    have hle := sum_logb_two_choose_le (Finset.range Q)
      (fun sb => min p.S_top (n - sb * p.S_top))
      (fun sb => slicePopcount f (sb * p.S_top) p.S_top)
      (fun sb _ => slicePopcount_le_min f _ _)
    rwa [hsum_len, hsum_c] at hle
  have hleaf_sum : ∑ sb ∈ Finset.range Q, (countLeaves p f denseDepth (sb * p.S_top) : ℝ) ≤
      (Q : ℝ) + ((∑ sb ∈ Finset.range Q,
        countInternal p f denseDepth (sb * p.S_top) : ℕ) : ℝ) * (p.r : ℝ) := by
    calc ∑ sb ∈ Finset.range Q, (countLeaves p f denseDepth (sb * p.S_top) : ℝ)
        ≤ ∑ sb ∈ Finset.range Q,
            ((1 : ℝ) + (p.r : ℝ) * (countInternal p f denseDepth (sb * p.S_top) : ℝ)) :=
          Finset.sum_le_sum fun sb _ => by
            exact_mod_cast countLeaves_le_one_add_r_mul_internal p f denseDepth (sb * p.S_top)
      _ = (Q : ℝ) + ((∑ sb ∈ Finset.range Q,
            countInternal p f denseDepth (sb * p.S_top) : ℕ) : ℝ) * (p.r : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, Nat.cast_sum, mul_comm]
  rw [hflat]
  have hstep : ∑ sb ∈ Finset.range Q,
        ((encodeSubtree p f denseDepth (sb * p.S_top)).length : ℝ) ≤
      (∑ sb ∈ Finset.range Q,
        Real.logb 2 (Nat.choose (min p.S_top (n - sb * p.S_top))
          (slicePopcount f (sb * p.S_top) p.S_top) : ℝ)) +
      (∑ sb ∈ Finset.range Q, (countLeaves p f denseDepth (sb * p.S_top) : ℝ)) +
      ((∑ sb ∈ Finset.range Q, countInternal p f denseDepth (sb * p.S_top) : ℕ) : ℝ) *
        ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) := by
    calc ∑ sb ∈ Finset.range Q, ((encodeSubtree p f denseDepth (sb * p.S_top)).length : ℝ)
        ≤ ∑ sb ∈ Finset.range Q,
            (Real.logb 2 (Nat.choose (min p.S_top (n - sb * p.S_top))
                (slicePopcount f (sb * p.S_top) p.S_top) : ℝ) +
              (countLeaves p f denseDepth (sb * p.S_top) : ℝ) +
              (countInternal p f denseDepth (sb * p.S_top) : ℝ) *
                ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun sb _ => by
            simpa only [hSp] using length_encodeSubtree_le p f denseDepth (sb * p.S_top)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_sum]
  push_cast at hleaf_sum hstep ⊢
  linarith

/-- Main quantitative space bound for `encodeDenseLarge`. -/
theorem length_encodeDenseLarge_le {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    ((encodeDenseLarge (Nat.log 2 M_ref) f).length : ℝ) ≤
      Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
        1000000 * (M_ref : ℝ) * (Real.logb 2 ((Nat.log 2 M_ref : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 M_ref : ℝ) + 4) := by
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  set Q := denseNumQ p n
  set numSB := denseNumSelBlocks p f
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hr_pos : 0 < p.r := denseParams_r_pos hL
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL4_posR : (0 : ℝ) < (L : ℝ) + 4 := by linarith
  have hsqrtL4_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := Real.sqrt_pos.mpr hL4_posR
  have hL_ge_100 : (100 : ℝ) ≤ (L : ℝ) := by
    have : 100 ≤ L := by omega
    exact_mod_cast this
  have hlogL_ge26 : 26 ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hLge
  have hlogL_le_logb : (Nat.log 2 L : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ) + 4 := by
      have hR : ((2 : ℝ) ^ Nat.log 2 L) ≤ (L : ℝ) := by
        exact_mod_cast two_pow_log_le (by omega)
      linarith
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hlogb_ge26 : (26 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) :=
    le_trans (by exact_mod_cast hlogL_ge26) hlogL_le_logb
  have hllog_le : ((Nat.log 2 L + 2 : ℕ) : ℝ) ≤
      (5 / 4 : ℝ) * Real.logb 2 ((L : ℝ) + 4) := by
    push_cast; linarith
  have hr_le_sqrtL : (p.r : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have hsq : (p.r : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast denseParams_r_sq_le L
    calc (p.r : ℝ) = Real.sqrt ((p.r : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt hsq
  have hsqrtL4_le : Real.sqrt ((L : ℝ) + 4) ≤ (5 / 4 : ℝ) * Real.sqrt (L : ℝ) := by
    calc Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((5 / 4 : ℝ) ^ 2 * (L : ℝ)) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = (5 / 4 : ℝ) * Real.sqrt (L : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hr_div_L : (p.r : ℝ) / (L : ℝ) ≤ (5 / 4 : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    rw [div_le_div_iff₀ hL_posR hsqrtL4_pos]
    calc (p.r : ℝ) * Real.sqrt ((L : ℝ) + 4)
        ≤ Real.sqrt (L : ℝ) * ((5 / 4 : ℝ) * Real.sqrt (L : ℝ)) :=
          mul_le_mul hr_le_sqrtL hsqrtL4_le hsqrtL4_pos.le (Real.sqrt_nonneg _)
      _ = (5 / 4 : ℝ) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
      _ = (5 / 4 : ℝ) * (L : ℝ) := by rw [Real.mul_self_sqrt hL_posR.le]
  have hinv_r : (1 : ℝ) / (p.r : ℝ) ≤ (2 : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    have hr_posR : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hr_pos
    rw [div_le_div_iff₀ hr_posR hsqrtL4_pos, one_mul]
    have hhalf : L / 2 ≤ p.r ^ 2 := denseParams_half_le_r_sq hL
    have h3 : L ≤ 2 * p.r ^ 2 + 1 := by omega
    have h3R : (L : ℝ) ≤ 2 * (p.r : ℝ) ^ 2 + 1 := by exact_mod_cast h3
    have hsq4 : (2 * (p.r : ℝ)) ^ 2 = 4 * (p.r : ℝ) ^ 2 := by ring
    calc Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((2 * (p.r : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * (p.r : ℝ) := Real.sqrt_sq (by positivity)
  set totInt := ∑ sb ∈ Finset.range Q, countInternal p f denseDepth (sb * p.S_top)
  have htotInt_L : totInt * L ≤ 6160 * M_ref * (Nat.log 2 L + 2) := by
    have hS_pos : 0 < p.S_top := by rw [mkDenseParams_S_top]; exact Nat.pow_pos hr_pos
    have hQn : n ≤ Q * p.S_top := by
      dsimp only [Q]; rw [denseNumQ_eq]; have := Nat.lt_div_mul_add (a := n) hS_pos
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hsum_ci : totInt * (p.c_max + 1) ≤ denseDepth * popcount f := by
      dsimp [totInt]; rw [Finset.sum_mul]
      have hSp : p.S_top = p.r ^ denseDepth := mkDenseParams_S_top L
      calc ∑ sb ∈ Finset.range Q, countInternal p f denseDepth (sb * p.S_top) * (p.c_max + 1)
          ≤ ∑ sb ∈ Finset.range Q, denseDepth * slicePopcount f (sb * p.S_top) p.S_top :=
            Finset.sum_le_sum fun sb _ => by
              simpa only [hSp] using countInternal_mul_le p f denseDepth (sb * p.S_top)
        _ = denseDepth * ∑ sb ∈ Finset.range Q, slicePopcount f (sb * p.S_top) p.S_top :=
            (Finset.mul_sum _ _ _).symm
        _ = denseDepth * popcount f := by
            congr 1; have hmul := slicePopcount_mul f 0 Q p.S_top
            simp only [Nat.zero_add] at hmul; rw [← hmul]; exact slicePopcount_zero_full f hQn
    have hL_le : L ≤ (p.c_max + 1) * (140 * (Nat.log 2 L + 2)) := by
      rw [mkDenseParams_c_max]
      have := Nat.lt_div_mul_add (a := L) (by positivity : 0 < 140 * (Nat.log 2 L + 2))
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc totInt * L
        ≤ totInt * ((p.c_max + 1) * (140 * (Nat.log 2 L + 2))) := Nat.mul_le_mul_left _ hL_le
      _ = (totInt * (p.c_max + 1)) * (140 * (Nat.log 2 L + 2)) := by ring
      _ ≤ (44 * M_ref) * (140 * (Nat.log 2 L + 2)) := by
          rw [denseDepth_eq] at hsum_ci
          exact Nat.mul_le_mul_right _ (hsum_ci.trans (Nat.mul_le_mul_left 44 hm_le))
      _ = 6160 * M_ref * (Nat.log 2 L + 2) := by ring
  have hmeta_le : p.r + p.r * p.B_cnt + (p.r + 1) * p.B_off ≤ 75 * p.r * (Nat.log 2 L + 2) := by
    rw [mkDenseParams_B_cnt, mkDenseParams_B_off]
    have h1 : p.r ≤ p.r * (Nat.log 2 L + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : p.r + 1 ≤ 2 * p.r := by omega
    have h3 : (p.r + 1) * (25 * (Nat.log 2 L + 2)) ≤ 50 * (p.r * (Nat.log 2 L + 2)) := by
      calc (p.r + 1) * (25 * (Nat.log 2 L + 2))
          ≤ (2 * p.r) * (25 * (Nat.log 2 L + 2)) := Nat.mul_le_mul_right _ h2
        _ = 50 * (p.r * (Nat.log 2 L + 2)) := by ring
    have h4 : p.r * (23 * (Nat.log 2 L + 2)) = 23 * (p.r * (Nat.log 2 L + 2)) := by ring
    have h5 : 75 * p.r * (Nat.log 2 L + 2) = 75 * (p.r * (Nat.log 2 L + 2)) := by ring
    omega
  have htotInt_costR : (totInt : ℝ) *
      ((p.r + p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) ≤
      950000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    have h1 : (totInt : ℝ) ≤
        6160 * (M_ref : ℝ) * ((Nat.log 2 L + 2 : ℕ) : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_posR]; exact_mod_cast htotInt_L
    have h2 : ((p.r + p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) ≤
        75 * (p.r : ℝ) * ((Nat.log 2 L + 2 : ℕ) : ℝ) := by exact_mod_cast hmeta_le
    have h3 : (totInt : ℝ) * ((p.r + p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) ≤
        462000 * (M_ref : ℝ) * (((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2) *
          ((p.r : ℝ) / (L : ℝ)) := by
      calc _ ≤ (6160 * (M_ref : ℝ) * ((Nat.log 2 L + 2 : ℕ) : ℝ) / (L : ℝ)) *
              (75 * (p.r : ℝ) * ((Nat.log 2 L + 2 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    have hsq : ((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2 ≤
        (25 / 16 : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hllog_le 2
      linarith [show ((5 / 4 : ℝ) * Real.logb 2 ((L : ℝ) + 4)) ^ 2 =
        (25 / 16 : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 by ring]
    have hprod : 462000 * (M_ref : ℝ) * (((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2) *
          ((p.r : ℝ) / (L : ℝ)) ≤
        462000 * (M_ref : ℝ) * ((25 / 16 : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2) *
          ((5 / 4 : ℝ) / Real.sqrt ((L : ℝ) + 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hr_div_L
        (by positivity) (by positivity)
    have hcoef : (462000 : ℝ) * (25 / 16) * (5 / 4) ≤ 950000 := by norm_num
    have htail : (0 : ℝ) ≤ (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) := by positivity
    calc _ ≤ _ := h3.trans hprod
      _ = ((462000 : ℝ) * (25 / 16) * (5 / 4)) *
            ((M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
              Real.sqrt ((L : ℝ) + 4)) := by ring
      _ ≤ 950000 * ((M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
            Real.sqrt ((L : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_right hcoef htail
      _ = _ := by ring
  have hMdivL_R : ((M_ref / L : ℕ) : ℝ) ≤ (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    have h1 : ((M_ref / L : ℕ) : ℝ) ≤ (M_ref : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_posR]; exact_mod_cast Nat.div_mul_le_self M_ref L
    have h2 : Real.sqrt ((L : ℝ) + 4) ≤ (L : ℝ) := by
      have hsqL : (L : ℝ) + 4 ≤ (L : ℝ) ^ 2 := by
        have hmul : 2 * (L : ℝ) ≤ (L : ℝ) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hL_posR.le
        rw [sq]; linarith
      calc Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt hsqL
        _ = (L : ℝ) := Real.sqrt_sq hL_posR.le
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hsqrtL4_pos h2)
  have hsparse_R : ((sparseSelBlocks p f).length * (p.G * p.B_ptr) : ℝ) ≤
      24 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    have hr_posR : (0 : ℝ) < (p.r : ℝ) := by exact_mod_cast hr_pos
    have h1 : ((sparseSelBlocks p f).length * (p.G * p.B_ptr) : ℝ) ≤
        12 * (M_ref : ℝ) / (p.r : ℝ) := by
      rw [le_div_iff₀ hr_posR]; exact_mod_cast denseLarge_sparse_mul_r_le f hL hn_le
    calc ((sparseSelBlocks p f).length * (p.G * p.B_ptr) : ℝ)
        ≤ 12 * (M_ref : ℝ) / (p.r : ℝ) := h1
      _ = 12 * (M_ref : ℝ) * (1 / (p.r : ℝ)) := by ring
      _ ≤ 12 * (M_ref : ℝ) * (2 / Real.sqrt ((L : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left hinv_r (by positivity)
      _ = 24 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by ring
  have hlogb_sq_ge1 : (1 : ℝ) ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by linarith
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
  have hminor_R : (250 : ℝ) * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) ≤
      50000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    have hnum : 250 * (M_ref : ℝ) ≤ 50000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 :=
      (by linarith [show (0 : ℝ) ≤ (M_ref : ℝ) by positivity] :
        250 * (M_ref : ℝ) ≤ 50000 * (M_ref : ℝ)).trans
        (le_mul_of_one_le_right (by positivity) hlogb_sq_ge1)
    exact div_le_div_of_nonneg_right hnum hsqrtL4_pos.le
  have hnonblkR : ((denseHb n + denseHeaderLen * p.B_ptr : ℕ) : ℝ) +
      (((tablePred p).length + (tableRank p).length + (tableSel p).length : ℕ) : ℝ) +
      (((Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr : ℕ) : ℝ) +
      (((denseSelBlocks p f).length * denseSelTreeBits p : ℕ) : ℝ) + (Q : ℝ) ≤
      208 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    have h1 : ((denseHb n + denseHeaderLen * p.B_ptr : ℕ) : ℝ) +
        (((tablePred p).length + (tableRank p).length + (tableSel p).length : ℕ) : ℝ) +
        (((Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr : ℕ) : ℝ) +
        (((denseSelBlocks p f).length * denseSelTreeBits p : ℕ) : ℝ) + (Q : ℝ) ≤
        208 * ((M_ref / L : ℕ) : ℝ) := by
      exact_mod_cast denseLarge_nonblock_le f hL hMpos hm_le hn_le
    linarith [mul_le_mul_of_nonneg_left hMdivL_R (by norm_num : (0 : ℝ) ≤ 208),
      show 208 * ((M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4)) =
        208 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) by ring]
  have hblocks_R := denseLarge_blocks_le hL f
  have h232 : 208 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) +
      24 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) ≤
      250 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
    have hnn : (0 : ℝ) ≤ (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) := by positivity
    linarith [show 208 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) =
        208 * ((M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4)) by ring,
      show 24 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) =
        24 * ((M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4)) by ring,
      show 250 * (M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4) =
        250 * ((M_ref : ℝ) / Real.sqrt ((L : ℝ) + 4)) by ring]
  have hsum_big :
      950000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) +
      50000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) =
      1000000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    ring
  rw [length_encodeDenseLarge_eq L f]
  dsimp only [p, Q, numSB, totInt] at hnonblkR hsparse_R htotInt_costR
  push_cast at hblocks_R hsparse_R hnonblkR htotInt_costR ⊢
  linarith

/-- Unified Regime-1 quantitative space bound covering both small and large branches. -/
theorem length_encodeDense_le {n M_ref : ℕ} (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    ((encodeDense M_ref f).length : ℝ) ≤
      Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
        1000000 * (M_ref : ℝ) * (Real.logb 2 ((Nat.log 2 M_ref : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 M_ref : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
  by_cases hsm : denseIsSmall n M_ref = true
  · rw [encodeDense_of_small f hsm]
    have h1 : ((encodeDenseSmall f).length : ℝ) ≤ (denseSmallConst : ℝ) := by
      exact_mod_cast length_encodeDenseSmall_le_const f hsm hn_le
    have hch : 1 ≤ Nat.choose n (popcount f) := Nat.choose_pos (by
      rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hlog0 : 0 ≤ Real.logb 2 (Nat.choose n (popcount f) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hch)
    have hterm0 : 0 ≤ 1000000 * (M_ref : ℝ) * (Real.logb 2 ((Nat.log 2 M_ref : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 M_ref : ℝ) + 4) := by positivity
    linarith
  · have hsmF : denseIsSmall n M_ref = false := by cases h : denseIsSmall n M_ref <;> simp_all
    rw [encodeDense_of_large f hsmF]
    have hnot : ¬ (n = 0 ∨ M_ref = 0 ∨ Nat.log 2 M_ref < denseThresholdL) := by
      intro h; exact hsm ((denseIsSmall_eq_true_iff n M_ref).mpr h)
    push Not at hnot
    have hMpos : 0 < M_ref := Nat.pos_of_ne_zero hnot.2.1
    have hL : denseThresholdL ≤ Nat.log 2 M_ref := hnot.2.2
    have hbig := length_encodeDenseLarge_le f hL hMpos hm_le hn_le
    have hc0 : (0 : ℝ) ≤ denseSmallConst := by positivity
    linarith

/-! ## Word-RAM pointer and addressability bounds -/

theorem largeBptr_le_w {n M_ref w : ℕ}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref) (hMn : M_ref ≤ n)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    (mkDenseParams (Nat.log 2 M_ref)).B_ptr ≤ w := by
  set L := Nat.log 2 M_ref
  have hML : 2 ^ L ≤ M_ref := two_pow_log_le hMpos
  have hL_logn : L ≤ Nat.log 2 (n + 16) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hpow : 2 ^ (4 * Nat.log 2 (n + 16) + 6) ≤ 2 ^ w := by
    have hle : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
    have h4 : (2 ^ Nat.log 2 (n + 16)) ^ 4 ≤ (n + 16) ^ 4 := Nat.pow_le_pow_left hle 4
    have heq : 2 ^ (4 * Nat.log 2 (n + 16) + 6) = 64 * (2 ^ Nat.log 2 (n + 16)) ^ 4 := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 4 _]; ring
    rw [heq]; exact (Nat.mul_le_mul_left 64 h4).trans hw
  have h4w : 4 * Nat.log 2 (n + 16) + 6 ≤ w :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hB : (mkDenseParams L).B_ptr ≤ 2 * L := B_ptr_le_two_L hL
  omega

theorem two_pow_largeBptr_lt_two_pow_w {n M_ref w : ℕ}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref) (hMn : M_ref ≤ n)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    2 ^ (mkDenseParams (Nat.log 2 M_ref)).B_ptr < 2 ^ w := by
  set L := Nat.log 2 M_ref
  have hML : 2 ^ L ≤ M_ref := two_pow_log_le hMpos
  have hL_logn : L ≤ Nat.log 2 (n + 16) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hpow : 2 ^ (4 * Nat.log 2 (n + 16) + 6) ≤ 2 ^ w := by
    have hle : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
    have h4 : (2 ^ Nat.log 2 (n + 16)) ^ 4 ≤ (n + 16) ^ 4 := Nat.pow_le_pow_left hle 4
    have heq : 2 ^ (4 * Nat.log 2 (n + 16) + 6) = 64 * (2 ^ Nat.log 2 (n + 16)) ^ 4 := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 4 _]; ring
    rw [heq]; exact (Nat.mul_le_mul_left 64 h4).trans hw
  have h4w : 4 * Nat.log 2 (n + 16) + 6 ≤ w :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hB : (mkDenseParams L).B_ptr ≤ 2 * L := B_ptr_le_two_L hL
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem length_encodeDenseLarge_lt_two_pow_B_ptr {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    (encodeDenseLarge (Nat.log 2 M_ref) f).length + 16 <
      2 ^ (mkDenseParams (Nat.log 2 M_ref)).B_ptr := by
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hlenR := length_encodeDenseLarge_le f hL hMpos hm_le hn_le
  have hch_le : Real.logb 2 (Nat.choose n (popcount f) : ℝ) ≤ (n : ℝ) := by
    have hsum : Nat.choose n (popcount f) ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          rw [popcount_eq_card_filter]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))))
    have hpos : (0 : ℝ) < Nat.choose n (popcount f) := by
      exact_mod_cast Nat.choose_pos (by
        rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hsumR : (Nat.choose n (popcount f) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hsum
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hsumR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hlog_sq_le_sqrt : (Real.logb 2 ((L : ℝ) + 4)) ^ 2 ≤ Real.sqrt ((L : ℝ) + 4) := by
    have h1 : Real.logb 2 ((L : ℝ) + 4) ≤ ((Nat.log 2 L + 2 : ℕ) : ℝ) := by
      have hpow : (L : ℝ) + 4 ≤ (2 : ℝ) ^ (Nat.log 2 L + 2) := by
        have hlt := lt_two_pow_log_succ L
        have hlt2 : L + 4 ≤ 2 ^ (Nat.log 2 L + 2) := by rw [Nat.pow_succ]; omega
        exact_mod_cast hlt2
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have hlog26 : 26 ≤ Nat.log 2 L :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hLge
    have haux : ∀ k, 26 ≤ k → (k + 2) ^ 4 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk26 : k = 25
        · subst hk26; norm_num
        · have hih := ih (by omega)
          have h10 : 10 * (k + 3) ≤ 11 * (k + 2) := by omega
          have hp : (10 * (k + 3)) ^ 4 ≤ (11 * (k + 2)) ^ 4 := Nat.pow_le_pow_left h10 4
          rw [Nat.mul_pow, Nat.mul_pow] at hp
          have hstep : (k + 3) ^ 4 ≤ 2 * (k + 2) ^ 4 := by
            have hnum : 11 ^ 4 ≤ 2 * 10 ^ 4 := by norm_num
            have hmul : 10 ^ 4 * (k + 3) ^ 4 ≤ 10 ^ 4 * (2 * (k + 2) ^ 4) :=
              calc 10 ^ 4 * (k + 3) ^ 4 ≤ 11 ^ 4 * (k + 2) ^ 4 := hp
                _ ≤ (2 * 10 ^ 4) * (k + 2) ^ 4 := Nat.mul_le_mul_right _ hnum
                _ = 10 ^ 4 * (2 * (k + 2) ^ 4) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
          have hkeq : k + 1 + 2 = k + 3 := by omega
          rw [hkeq, Nat.pow_succ 2 k]; omega
    have h4 : (Nat.log 2 L + 2) ^ 4 ≤ L :=
      (haux (Nat.log 2 L) hlog26).trans (two_pow_log_le (by omega))
    have h4R : (((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2) ^ 2 ≤ (L : ℝ) + 4 := by
      have : ((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 4 ≤ (L : ℝ) := by exact_mod_cast h4
      linarith [show (((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2) ^ 2 =
        ((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 4 by ring]
    have hlog_nonneg : 0 ≤ Real.logb 2 ((L : ℝ) + 4) :=
      Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity])
    calc (Real.logb 2 ((L : ℝ) + 4)) ^ 2
        ≤ ((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nonneg h1 2
      _ = Real.sqrt ((((Nat.log 2 L + 2 : ℕ) : ℝ) ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((L : ℝ) + 4) := Real.sqrt_le_sqrt h4R
  have hlenN : (encodeDenseLarge L f).length ≤ n + 1000000 * M_ref := by
    have hR : ((encodeDenseLarge L f).length : ℝ) ≤ (n : ℝ) + 1000000 * (M_ref : ℝ) := by
      have hdiv : 1000000 * (M_ref : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) ≤ 1000000 * (M_ref : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        exact mul_le_mul_of_nonneg_left hlog_sq_le_sqrt (by positivity)
      linarith
    exact_mod_cast hR
  have hM_lt : M_ref < 2 ^ (L + 1) := lt_two_pow_log_succ M_ref
  have h18 : (L + 2) ^ 18 ≤ 2 ^ (18 * (Nat.log 2 L + 2)) := by
    have hlt := lt_two_pow_log_succ L
    have hle : L + 2 ≤ 2 ^ (Nat.log 2 L + 2) := by rw [Nat.pow_succ]; omega
    calc (L + 2) ^ 18 ≤ (2 ^ (Nat.log 2 L + 2)) ^ 18 := Nat.pow_le_pow_left hle 18
      _ = 2 ^ (18 * (Nat.log 2 L + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have htot : (encodeDenseLarge L f).length + 16 < 2 ^ (L + 22 + 18 * (Nat.log 2 L + 2)) := by
    have h1 : (encodeDenseLarge L f).length + 16 ≤ 2 ^ 20 * n := by omega
    have h2 : 2 ^ 20 * n < 2 ^ 20 * (2 ^ (L + 1) * 2 ^ (18 * (Nat.log 2 L + 2))) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by norm_num)
      calc n ≤ M_ref * (L + 2) ^ 18 := hn_le
        _ < 2 ^ (L + 1) * 2 ^ (18 * (Nat.log 2 L + 2)) :=
            Nat.mul_lt_mul_of_lt_of_le' hM_lt h18 (by positivity)
    have hpow : 2 ^ 20 * (2 ^ (L + 1) * 2 ^ (18 * (Nat.log 2 L + 2))) ≤
        2 ^ (L + 22 + 18 * (Nat.log 2 L + 2)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hpow)
  have hexp : L + 22 + 18 * (Nat.log 2 L + 2) ≤ p.B_ptr := by
    rw [mkDenseParams_B_ptr]
    have hlog26 : 26 ≤ Nat.log 2 L :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hLge
    omega
  exact lt_of_lt_of_le htot (Nat.pow_le_pow_right (by norm_num) hexp)

theorem length_encodeDense_lt_two_pow_w {n M_ref w : ℕ} (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    (encodeDense M_ref f).length + 16 < 2 ^ w := by
  by_cases hsm : denseIsSmall n M_ref = true
  · rw [encodeDense_of_small f hsm]
    exact lt_trans (length_encodeDenseSmall_lt_two_pow_smallBptr f)
      (two_pow_smallBptr_lt_two_pow_w hw)
  · have hsmF : denseIsSmall n M_ref = false := by cases h : denseIsSmall n M_ref <;> simp_all
    rw [encodeDense_of_large f hsmF]
    have hnot : ¬ (n = 0 ∨ M_ref = 0 ∨ Nat.log 2 M_ref < denseThresholdL) := by
      intro h; exact hsm ((denseIsSmall_eq_true_iff n M_ref).mpr h)
    push Not at hnot
    have hMpos : 0 < M_ref := Nat.pos_of_ne_zero hnot.2.1
    have hL : denseThresholdL ≤ Nat.log 2 M_ref := hnot.2.2
    exact lt_trans (length_encodeDenseLarge_lt_two_pow_B_ptr f hL hMpos hm_le hMn hn_le)
      (two_pow_largeBptr_lt_two_pow_w hL hMpos hMn hw)

end Papers.arxiv_1811_01248
