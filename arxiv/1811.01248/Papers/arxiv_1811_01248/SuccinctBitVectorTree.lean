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

public import Papers.arxiv_1811_01248.RamBitArena
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth `r`-ary Four-Russians Superblock Tree for Dense Succinct Bitvectors

This module builds the superblock `r`-ary tree and Four-Russians lookup tables (`tablePred`,
`tableRank`, `tableSel`) used in Regime 1 of the succinct bitvector construction
(`lemma:rrr`, `main.tex:171-174`) and in all `o(m)`-overhead full-rank/select structures
across Dmitry Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching*
(`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.DenseParams`: parameter bundle for scale `L = Nat.log 2 M_ref ≥ 2^26`
  (`r = Nat.sqrt L`, depth `H = 44`, `S_top = r ^ 44`, `B_cnt`, `B_off`, `b_max`, `c_max`).
* `Papers.arxiv_1811_01248.tablePred`, `tableRank`, `tableSel`: serialized Four-Russians
  lookup tables of size `O(L · 2^(L/4)) = o(M_ref)` bits each.
* `Papers.arxiv_1811_01248.encodeSubtree`: recursive `r`-ary combinatorial tree encoder for a
  slice `[start, min(start + r^d, n))` of `f : Fin n → Bool`.

## Main results

* `Papers.arxiv_1811_01248.length_encodeSubtree_le`: bit-length bound decomposing into
  `∑_{leaves} log₂ C(len_ℓ, c_ℓ)` plus internal-node and leaf-count overheads.
* `Papers.arxiv_1811_01248.length_encodeSubtree_lt_two_pow_B_off`: uniform `B_off`-bit upper
  bound on any superblock subtree encoding.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Dense-regime parameters and inequalities -/

/-- Threshold `L₀ = 2^26` above which the `r`-ary Four-Russians tree regime activates. -/
def denseThresholdL : ℕ := 2 ^ 26

/-- Fixed height `H = 44` of each superblock `r`-ary tree. -/
def denseDepth : ℕ := 44

/-- Self-delimiting header-width bit budget `hb(n)` depending solely on `n`. -/
def denseHb (n : ℕ) : ℕ :=
  Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2

/-- Parameter bundle for a Regime-1 succinct bitvector at scale `L = Nat.log 2 M_ref`. -/
@[ext]
structure DenseParams where
  /-- Scale `L = Nat.log 2 M_ref`. -/
  L : ℕ
  /-- Branching factor `r = Nat.sqrt L`. -/
  r : ℕ
  /-- Counter bit-width holding values up to `S_top`. -/
  B_cnt : ℕ
  /-- Relative bit-offset width inside a superblock. -/
  B_off : ℕ
  /-- Leaf span threshold `b_max = L / 8`. -/
  b_max : ℕ
  /-- Leaf popcount threshold `c_max = L / (140 * (log₂ L + 2))`. -/
  c_max : ℕ
  /-- Superblock span `S_top = r ^ 44`. -/
  S_top : ℕ
  /-- Top-level select-block size `G = L ^ 3`. -/
  G : ℕ
  /-- Global pointer width `B_ptr = L + 30 * (log₂ L + 2)`. -/
  B_ptr : ℕ

/-- Canonical Regime-1 parameters for scale `L`. -/
def mkDenseParams (L : ℕ) : DenseParams :=
  let r := Nat.sqrt L
  let llog := Nat.log 2 L + 2
  { L := L
    r := r
    B_cnt := 23 * llog
    B_off := 25 * llog
    b_max := L / 8
    c_max := L / (140 * llog)
    S_top := r ^ denseDepth
    G := L ^ 3
    B_ptr := L + 30 * llog }

theorem denseParams_r_ge {L : ℕ} (hL : denseThresholdL ≤ L) :
    2 ^ 13 ≤ (mkDenseParams L).r := by
  dsimp [mkDenseParams, denseThresholdL] at hL ⊢
  rw [Nat.le_sqrt]
  exact le_trans (by norm_num) hL

theorem denseParams_r_pos {L : ℕ} (hL : denseThresholdL ≤ L) :
    0 < (mkDenseParams L).r :=
  lt_of_lt_of_le (by norm_num) (denseParams_r_ge hL)

theorem denseParams_r_sq_le (L : ℕ) : (mkDenseParams L).r ^ 2 ≤ L := by
  dsimp [mkDenseParams]; rw [sq]; exact Nat.sqrt_le L

theorem denseParams_half_le_r_sq {L : ℕ} (hL : denseThresholdL ≤ L) :
    L / 2 ≤ (mkDenseParams L).r ^ 2 :=
  half_le_sqrt_sq (le_trans (by dsimp [denseThresholdL]; norm_num) hL)

theorem denseParams_S_top_le (L : ℕ) : (mkDenseParams L).S_top ≤ L ^ 22 := by
  dsimp [mkDenseParams, denseDepth]
  have h1 : Nat.sqrt L ^ 44 = (Nat.sqrt L ^ 2) ^ 22 := by rw [← Nat.pow_mul]
  rw [h1]
  exact Nat.pow_le_pow_left (denseParams_r_sq_le L) 22

theorem denseParams_S_top_ge {L : ℕ} (hL : denseThresholdL ≤ L) :
    L ^ 21 ≤ (mkDenseParams L).S_top := by
  dsimp [mkDenseParams, denseDepth]
  have h1 : Nat.sqrt L ^ 44 = (Nat.sqrt L ^ 2) ^ 22 := by rw [← Nat.pow_mul]
  rw [h1]
  have hhalf : L / 2 ≤ Nat.sqrt L ^ 2 := denseParams_half_le_r_sq hL
  have hge : 2 ^ 24 ≤ L / 2 := by dsimp [denseThresholdL] at hL; omega
  have h2 : L ^ 21 * 2 ^ 22 ≤ L ^ 22 := by
    have hL22 : 2 ^ 22 ≤ L := le_trans (by dsimp [denseThresholdL]; norm_num) hL
    have : L ^ 21 * 2 ^ 22 ≤ L ^ 21 * L := Nat.mul_le_mul_left _ hL22
    simpa [Nat.pow_succ] using this
  have h3 : L ≤ 2 * (L / 2) + 1 := by omega
  have h4 : 3 * L ≤ 4 * (2 * (L / 2)) := by dsimp [denseThresholdL] at hL; omega
  -- Simpler: `L / 2 * 2 ≥ L - 1`, and for `L ≥ 2^26`, `(L / 2)^22 ≥ L^21` because
  -- `L^21 * 2^22 ≤ L^22` and `(L / 2)^22 * 2^22 ≥ (L - 1)^22`, wait: even simpler,
  -- `2 * (L / 2) ≥ L - 1` and `4 * (L / 2) ≥ L`? Better: `L / 2 ≥ L / 2`, check
  -- `2^23 * L^21 ≤ (2 * (L / 2))^22 = 2^22 * (L / 2)^22`!
  have hle_two : L ≤ 2 * (L / 2) + 1 := by omega
  have hpow_cmp : L ^ 21 * 2 ^ 23 ≤ (2 * (L / 2)) ^ 22 := by
    have hL1 : 2 ^ 23 ≤ 2 * (L / 2) := by dsimp [denseThresholdL] at hL; omega
    have h2l : L / 2 * 2 ≤ 2 * (L / 2) := by omega
    -- `(2 * (L / 2)) = L` or `L - 1`. In either case `L ≤ 2 * (L / 2) + 1` and `L ≥ 2^26`,
    -- so `2 * L ≤ 3 * (2 * (L / 2))`, hence `L^21 ≤ (3/2)^21 * (2*(L/2))^21`...
    -- Even cleaner: `3 * (L / 2) ≥ L`! Wait: `(3/2)^22 < 2^22`!
    -- Even better: `2^22 * L^21 ≤ (L - 1)^22` because `(L - 1)^22 ≥ L^22 / 2`!
    have hsub : L - 1 ≤ 2 * (L / 2) := by omega
    have hhalf_pow : L ^ 22 ≤ 2 * (L - 1) ^ 22 := by
      -- Bernoulli: `((L - 1) + 1)^22 ≤ ...` or simply `100 * (L - 1) ≥ 99 * L`,
      -- `(100 / 99)^22 < 2` since `100^22 < 2 * 99^22`!
      have h99 : 99 * L ≤ 100 * (L - 1) := by dsimp [denseThresholdL] at hL; omega
      have h99p : (99 * L) ^ 22 ≤ (100 * (L - 1)) ^ 22 := Nat.pow_le_pow_left h99 22
      rw [Nat.mul_pow, Nat.mul_pow] at h99p
      have hnum : 100 ^ 22 ≤ 2 * 99 ^ 22 := by norm_num
      have h1' : 100 ^ 22 * (L - 1) ^ 22 ≤ (2 * 99 ^ 22) * (L - 1) ^ 22 :=
        Nat.mul_le_mul_right _ hnum
      have h2' : 99 ^ 22 * L ^ 22 ≤ 99 ^ 22 * (2 * (L - 1) ^ 22) := by
        calc 99 ^ 22 * L ^ 22 ≤ 100 ^ 22 * (L - 1) ^ 22 := h99p
          _ ≤ (2 * 99 ^ 22) * (L - 1) ^ 22 := h1'
          _ = 99 ^ 22 * (2 * (L - 1) ^ 22) := by ring
      exact Nat.le_of_mul_le_mul_left h2' (by norm_num)
    have hL23 : L ^ 21 * 2 ^ 24 ≤ L ^ 22 := by
      have : 2 ^ 24 ≤ L := le_trans (by dsimp [denseThresholdL]; norm_num) hL
      calc L ^ 21 * 2 ^ 24 ≤ L ^ 21 * L := Nat.mul_le_mul_left _ this
        _ = L ^ 22 := (Nat.pow_succ L 21).symm
    have hsubp : (L - 1) ^ 22 ≤ (2 * (L / 2)) ^ 22 := Nat.pow_le_pow_left hsub 22
    have hmul2 : L ^ 21 * 2 ^ 23 * 2 ≤ (2 * (L / 2)) ^ 22 * 2 :=
      calc L ^ 21 * 2 ^ 23 * 2 = L ^ 21 * 2 ^ 24 := by ring
        _ ≤ L ^ 22 := hL23
        _ ≤ 2 * (L - 1) ^ 22 := hhalf_pow
        _ ≤ 2 * (2 * (L / 2)) ^ 22 := Nat.mul_le_mul_left 2 hsubp
        _ = (2 * (L / 2)) ^ 22 * 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul2 (by norm_num)
  have hpow_cmp' : L ^ 21 * 2 ^ 22 ≤ (L / 2) ^ 22 * 2 ^ 22 := by
    have : (2 * (L / 2)) ^ 22 = (L / 2) ^ 22 * 2 ^ 22 := by
      rw [Nat.mul_pow, Nat.mul_comm]
    rw [← this]
    exact le_trans (Nat.mul_le_mul_left _ (by norm_num : 2 ^ 22 ≤ 2 ^ 23)) hpow_cmp
  have hbase : L ^ 21 ≤ (L / 2) ^ 22 :=
    Nat.le_of_mul_le_mul_right hpow_cmp' (by norm_num)
  exact hbase.trans (Nat.pow_le_pow_left hhalf 22)

theorem denseParams_S_top_lt_two_pow_B_cnt {L : ℕ} (_hL : denseThresholdL ≤ L) :
    (mkDenseParams L).S_top + 1 < 2 ^ (mkDenseParams L).B_cnt := by
  have hS := denseParams_S_top_le L
  have hLlt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have h22 : L ^ 22 < 2 ^ (22 * (Nat.log 2 L + 1)) := by
    calc L ^ 22 < (2 ^ (Nat.log 2 L + 1)) ^ 22 := Nat.pow_lt_pow_left hLlt (by norm_num)
      _ = 2 ^ (22 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hlt : 22 * (Nat.log 2 L + 1) + 1 ≤ (mkDenseParams L).B_cnt := by
    dsimp [mkDenseParams]; omega
  have hpow : 2 ^ (22 * (Nat.log 2 L + 1)) * 2 ≤ 2 ^ (mkDenseParams L).B_cnt := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hlt
  omega

theorem denseParams_pred_bits_le {L : ℕ} (hL : denseThresholdL ≤ L) :
    ((mkDenseParams L).r + 1) * (mkDenseParams L).B_cnt ≤ L / 4 := by
  dsimp [mkDenseParams]
  have hlin := linear200_log_le_sqrt hL
  have hr_ge := denseParams_r_ge hL
  have hsq : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
  have h1 : (Nat.sqrt L + 1) * (23 * (Nat.log 2 L + 2)) ≤
      2 * Nat.sqrt L * (23 * (Nat.log 2 L + 2)) := by
    apply Nat.mul_le_mul_right
    dsimp [mkDenseParams] at hr_ge; omega
  have h2 : 4 * (2 * Nat.sqrt L * (23 * (Nat.log 2 L + 2))) ≤
      Nat.sqrt L * (200 * (Nat.log 2 L + 2)) := by
    have : 4 * (2 * Nat.sqrt L * (23 * (Nat.log 2 L + 2))) =
        Nat.sqrt L * (184 * (Nat.log 2 L + 2)) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 : Nat.sqrt L * (200 * (Nat.log 2 L + 2)) ≤ Nat.sqrt L * Nat.sqrt L :=
    Nat.mul_le_mul_left _ hlin
  omega

theorem denseParams_leaf_choose_lt {L len c : ℕ} (hL : denseThresholdL ≤ L)
    (hlen : len ≤ (mkDenseParams L).S_top)
    (hleaf : c ≤ (mkDenseParams L).c_max ∨ len ≤ (mkDenseParams L).b_max) :
    Nat.choose len c < 2 ^ (L / 5) := by
  rcases hleaf with hc | hlen_small
  · have hS := denseParams_S_top_le L
    have hLlt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have hlen_pow : len ≤ 2 ^ (22 * (Nat.log 2 L + 1)) := by
      calc len ≤ L ^ 22 := hlen.trans hS
        _ ≤ (2 ^ (Nat.log 2 L + 1)) ^ 22 := Nat.pow_le_pow_left hLlt.le 22
        _ = 2 ^ (22 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hexp : 22 * (Nat.log 2 L + 1) * c < L / 5 := by
      dsimp [mkDenseParams] at hc
      have hmul : c * (140 * (Nat.log 2 L + 2)) ≤ L :=
        le_trans (Nat.mul_le_mul_right _ hc) (Nat.div_mul_le_self L _)
      have h1 : 22 * (Nat.log 2 L + 1) * c * 6 ≤ c * (140 * (Nat.log 2 L + 2)) := by
        nlinarith
      have hLge : 2 ^ 26 ≤ L := hL
      omega
    calc Nat.choose len c ≤ len ^ c := choose_le_pow len c
      _ ≤ (2 ^ (22 * (Nat.log 2 L + 1))) ^ c := Nat.pow_le_pow_left hlen_pow c
      _ = 2 ^ (22 * (Nat.log 2 L + 1) * c) := (Nat.pow_mul _ _ _).symm
      _ < 2 ^ (L / 5) := Nat.pow_lt_pow_right (by norm_num) hexp
  · dsimp [mkDenseParams] at hlen_small
    have hsum : Nat.choose len c ≤ 2 ^ len := by
      rw [← Nat.sum_range_choose len]
      by_cases hcle : c ≤ len
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hcle))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    have hlt : L / 8 < L / 5 := by dsimp [denseThresholdL] at hL; omega
    exact lt_of_le_of_lt (hsum.trans (Nat.pow_le_pow_right (by norm_num) hlen_small))
      (Nat.pow_lt_pow_right (by norm_num) hlt)

theorem denseParams_leaf_table_entries_le {L : ℕ} (hL : denseThresholdL ≤ L) :
    ((mkDenseParams L).S_top + 1) * ((mkDenseParams L).b_max + 1) *
      2 ^ (L / 5) * ((mkDenseParams L).S_top + 1) ≤ 2 ^ (L / 4) := by
  have hS := denseParams_S_top_lt_two_pow_B_cnt hL
  have hb : (mkDenseParams L).b_max + 1 ≤ 2 ^ (Nat.log 2 L + 1) := by
    dsimp [mkDenseParams]
    have := lt_two_pow_log_succ L
    omega
  have hprod : ((mkDenseParams L).S_top + 1) * ((mkDenseParams L).b_max + 1) *
      2 ^ (L / 5) * ((mkDenseParams L).S_top + 1) ≤
      2 ^ (2 * (mkDenseParams L).B_cnt + (Nat.log 2 L + 1) + L / 5) := by
    have h1 : ((mkDenseParams L).S_top + 1) * ((mkDenseParams L).b_max + 1) *
        2 ^ (L / 5) * ((mkDenseParams L).S_top + 1) ≤
        2 ^ (mkDenseParams L).B_cnt * 2 ^ (Nat.log 2 L + 1) *
          2 ^ (L / 5) * 2 ^ (mkDenseParams L).B_cnt := by
      apply Nat.mul_le_mul _ hS.le
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul hS.le hb
    calc _ ≤ _ := h1
      _ = 2 ^ (2 * (mkDenseParams L).B_cnt + (Nat.log 2 L + 1) + L / 5) := by
          simp only [Nat.pow_add, two_mul]; ring
  refine hprod.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  dsimp [mkDenseParams]
  have h1000 := linear1000_log_le_div20 hL
  have hLge : 2 ^ 26 ≤ L := hL
  omega

theorem denseParams_c_max_pos {L : ℕ} (hL : denseThresholdL ≤ L) :
    0 < (mkDenseParams L).c_max := by
  dsimp [mkDenseParams]
  have := linear1000_log_le_div20 hL
  have : 0 < 140 * (Nat.log 2 L + 2) := by positivity
  exact Nat.div_pos (by omega) this

theorem denseParams_c_max_le_b_max {L : ℕ} (_hL : denseThresholdL ≤ L) :
    (mkDenseParams L).c_max ≤ (mkDenseParams L).b_max := by
  dsimp [mkDenseParams]
  exact Nat.div_le_div_left (by omega) (by norm_num)

/-! ## Four-Russians lookup tables (`tablePred`, `tableRank`, `tableSel`) -/

/-- Exact mathematical predecessor search on a packed `r`-element `B_cnt`-bit prefix-sum word:
returns the smallest `idx < r` such that `k ≤ pref[idx]`, or `0` if none. -/
def predSearch (r B_cnt P k : ℕ) : ℕ :=
  ((List.range r).find? fun idx =>
    decide (k ≤ (P / 2 ^ (idx * B_cnt)) % 2 ^ B_cnt)).getD 0

theorem predSearch_lt {r B_cnt P k : ℕ} (hr : 0 < r) :
    predSearch r B_cnt P k < r := by
  unfold predSearch
  cases h : (List.range r).find? (fun idx =>
      decide (k ≤ (P / 2 ^ (idx * B_cnt)) % 2 ^ B_cnt)) with
  | none => exact hr
  | some idx =>
    have hmem := List.mem_of_find?_eq_some h
    exact List.mem_range.mp hmem

theorem predSearch_packArray {r B_cnt k : ℕ} {prefs : List ℕ}
    (hlen : prefs.length = r) (hb : ∀ v ∈ prefs, v < 2 ^ B_cnt)
    (_hmono : ∀ i j, (hi : i < r) → (hj : j < r) → i ≤ j →
      prefs[i]'(by omega) ≤ prefs[j]'(by omega))
    {idx : ℕ} (hidx : idx < r)
    (hgt : ∀ j, (hj : j < idx) → prefs[j]'(by omega) < k)
    (hle : k ≤ prefs[idx]'(by omega)) :
    predSearch r B_cnt (packArray B_cnt prefs) k = idx := by
  unfold predSearch
  have hfind : (List.range r).find? (fun j =>
      decide (k ≤ (packArray B_cnt prefs / 2 ^ (j * B_cnt)) % 2 ^ B_cnt)) = some idx := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range idx, (List.range (r - (idx + 1))).map (· + (idx + 1)), ?_, ?_⟩
    · rw [unpack_packArray hb (by omega)]
      exact decide_eq_true hle
    · apply List.ext_getElem
      · simp; omega
      · intro t ht1 ht2
        simp only [List.getElem_range]
        by_cases h1 : t < idx
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range]
          by_cases h2 : t = idx
          · subst h2; simp
          · have hgt' : 0 < t - idx := by omega
            have hne0 : t - idx ≠ 0 := by omega
            simp only [List.getElem_cons, hne0, ↓reduceDIte, List.getElem_map, List.getElem_range]
            omega
    · intro b hb_mem
      have hblt : b < idx := List.mem_range.mp hb_mem
      rw [unpack_packArray hb (by omega)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      exact hgt b hblt
  rw [hfind]; rfl

/-- Serialized Four-Russians predecessor table `T_pred` (`2^((r+1)*B_cnt)` entries of width
`B_cnt` bits), indexed by `P * 2^B_cnt + k`. -/
def tablePred (p : DenseParams) : List Bool :=
  let powB := 2 ^ p.B_cnt
  let total := 2 ^ ((p.r + 1) * p.B_cnt)
  encodeArray p.B_cnt ((List.range total).map fun key =>
    predSearch p.r p.B_cnt (key / powB) (key % powB))

theorem length_tablePred (p : DenseParams) :
    (tablePred p).length = 2 ^ ((p.r + 1) * p.B_cnt) * p.B_cnt := by
  simp [tablePred, length_encodeArray]

theorem readBits_tablePred {L : ℕ} (hL : denseThresholdL ≤ L)
    {P k : ℕ} (hP : P < 2 ^ ((mkDenseParams L).r * (mkDenseParams L).B_cnt))
    (hk : k < 2 ^ (mkDenseParams L).B_cnt) :
    let p := mkDenseParams L
    readBits (tablePred p) ((P * 2 ^ p.B_cnt + k) * p.B_cnt) p.B_cnt =
      predSearch p.r p.B_cnt P k := by
  set p := mkDenseParams L
  have hpow : 2 ^ ((p.r + 1) * p.B_cnt) = 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
  have hkey_lt : P * 2 ^ p.B_cnt + k < 2 ^ ((p.r + 1) * p.B_cnt) := by
    rw [hpow]
    have h1 : (P + 1) * 2 ^ p.B_cnt ≤ 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt :=
      Nat.mul_le_mul_right _ hP
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hr_pos : 0 < p.r := denseParams_r_pos hL
  have hval_lt : predSearch p.r p.B_cnt P k < 2 ^ p.B_cnt := by
    have hlt := predSearch_lt (B_cnt := p.B_cnt) (P := P) (k := k) hr_pos
    have hr_le : p.r ≤ p.S_top := by
      dsimp [p, mkDenseParams, denseDepth]
      exact Nat.le_self_pow (by norm_num) _
    exact lt_trans (lt_of_lt_of_le hlt hr_le)
      (lt_trans (Nat.lt_succ_self _) (denseParams_S_top_lt_two_pow_B_cnt hL))
  have hdiv : (P * 2 ^ p.B_cnt + k) / 2 ^ p.B_cnt = P := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (P * 2 ^ p.B_cnt + k) % 2 ^ p.B_cnt = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  dsimp only [tablePred]
  have hread := readBits_encodeArray
    (k := p.B_cnt)
    (vals := (List.range (2 ^ ((p.r + 1) * p.B_cnt))).map fun key =>
      predSearch p.r p.B_cnt (key / 2 ^ p.B_cnt) (key % 2 ^ p.B_cnt))
    (i := P * 2 ^ p.B_cnt + k)
    (by simp [hkey_lt])
    (by simp [hdiv, hmod, hval_lt])
  simpa [hdiv, hmod] using hread

/-- Leaf `rank1` table entry for `(len, c, code, pos)`. -/
noncomputable def leafRankEntry (len c code pos : ℕ) : ℕ :=
  if h : code < Nat.choose len c then
    rank1 (combDecode len c ⟨code, h⟩) pos
  else 0

/-- Leaf `select1` table entry for `(len, c, code, k)`. -/
noncomputable def leafSelEntry (len c code k : ℕ) : ℕ :=
  if h : code < Nat.choose len c then
    ((select1 (combDecode len c ⟨code, h⟩) k).map Fin.val).getD 0
  else 0

/-- 4D rectangular index into `tableRank`. -/
def leafRankKey (p : DenseParams) (len c code pos : ℕ) : ℕ :=
  (((len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code) * (p.S_top + 1) + pos)

/-- 4D rectangular index into `tableSel`. -/
def leafSelKey (p : DenseParams) (len c code k : ℕ) : ℕ :=
  (((len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code) * (p.b_max + 1) + k)

/-- Serialized Four-Russians leaf `rank1` table `T_rank`. -/
noncomputable def tableRank (p : DenseParams) : List Bool :=
  let s1 := p.S_top + 1
  let s2 := p.b_max + 1
  let s3 := 2 ^ (p.L / 5)
  let total := s1 * s2 * s3 * s1
  encodeArray p.B_cnt ((List.range total).map fun key =>
    let pos := key % s1
    let r1 := key / s1
    let code := r1 % s3
    let r2 := r1 / s3
    let c := r2 % s2
    let len := r2 / s2
    leafRankEntry len c code pos)

/-- Serialized Four-Russians leaf `select1` table `T_sel`. -/
noncomputable def tableSel (p : DenseParams) : List Bool :=
  let s1 := p.S_top + 1
  let s2 := p.b_max + 1
  let s3 := 2 ^ (p.L / 5)
  let total := s1 * s2 * s3 * s2
  encodeArray p.B_cnt ((List.range total).map fun key =>
    let k := key % s2
    let r1 := key / s2
    let code := r1 % s3
    let r2 := r1 / s3
    let c := r2 % s2
    let len := r2 / s2
    leafSelEntry len c code k)

theorem length_tableRank (p : DenseParams) :
    (tableRank p).length =
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) * (p.S_top + 1) * p.B_cnt := by
  simp [tableRank, length_encodeArray]

theorem length_tableSel (p : DenseParams) :
    (tableSel p).length =
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) * (p.b_max + 1) * p.B_cnt := by
  simp [tableSel, length_encodeArray]

theorem leafRankKey_lt (p : DenseParams) {len c code pos : ℕ}
    (hlen : len ≤ p.S_top) (hc : c ≤ p.b_max)
    (hcode : code < 2 ^ (p.L / 5)) (hpos : pos ≤ p.S_top) :
    leafRankKey p len c code pos <
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) * (p.S_top + 1) := by
  unfold leafRankKey
  have h1 : len * (p.b_max + 1) + c < (p.S_top + 1) * (p.b_max + 1) := by nlinarith
  have h2 : (len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code <
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) := by nlinarith
  nlinarith

theorem leafSelKey_lt (p : DenseParams) {len c code k : ℕ}
    (hlen : len ≤ p.S_top) (hc : c ≤ p.b_max)
    (hcode : code < 2 ^ (p.L / 5)) (hk : k ≤ p.b_max) :
    leafSelKey p len c code k <
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) * (p.b_max + 1) := by
  unfold leafSelKey
  have h1 : len * (p.b_max + 1) + c < (p.S_top + 1) * (p.b_max + 1) := by nlinarith
  have h2 : (len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code <
      (p.S_top + 1) * (p.b_max + 1) * 2 ^ (p.L / 5) := by nlinarith
  nlinarith

theorem readBits_tableRank {L len : ℕ} (hL : denseThresholdL ≤ L)
    (g : Fin len → Bool) (hlen : len ≤ (mkDenseParams L).S_top)
    (hc : popcount g ≤ (mkDenseParams L).b_max)
    (hcode : (combCode g).val < 2 ^ (L / 5))
    {pos : ℕ} (hpos : pos ≤ (mkDenseParams L).S_top) :
    let p := mkDenseParams L
    readBits (tableRank p) (leafRankKey p len (popcount g) (combCode g).val pos * p.B_cnt) p.B_cnt =
      rank1 g pos := by
  set p := mkDenseParams L
  have hpL : p.L = L := rfl
  set s1 := p.S_top + 1
  set s2 := p.b_max + 1
  set s3 := 2 ^ (p.L / 5)
  have hs1 : 0 < s1 := Nat.succ_pos _
  have hs2 : 0 < s2 := Nat.succ_pos _
  have hs3 : 0 < s3 := Nat.two_pow_pos _
  have hcode' : (combCode g).val < s3 := hcode
  set key := leafRankKey p len (popcount g) (combCode g).val pos
  have hkey_lt : key < s1 * s2 * s3 * s1 := leafRankKey_lt p hlen hc hcode' hpos
  have hpos_lt : pos < s1 := by omega
  have hpos_m : key % s1 = pos := by
    dsimp [key, leafRankKey]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hpos_lt]
  have hr1 : key / s1 = (len * s2 + popcount g) * s3 + (combCode g).val := by
    dsimp [key, leafRankKey]
    rw [Nat.add_comm _ pos, Nat.add_mul_div_right _ _ hs1, Nat.div_eq_of_lt hpos_lt, Nat.zero_add]
  have hcode_m : (key / s1) % s3 = (combCode g).val := by
    rw [hr1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcode']
  have hr2 : (key / s1) / s3 = len * s2 + popcount g := by
    rw [hr1, Nat.add_comm _ (combCode g).val, Nat.add_mul_div_right _ _ hs3,
      Nat.div_eq_of_lt hcode', Nat.zero_add]
  have hc_lt : popcount g < s2 := by omega
  have hc_m : ((key / s1) / s3) % s2 = popcount g := by
    rw [hr2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  have hlen_d : ((key / s1) / s3) / s2 = len := by
    rw [hr2, Nat.add_comm _ (popcount g), Nat.add_mul_div_right _ _ hs2,
      Nat.div_eq_of_lt hc_lt, Nat.zero_add]
  have hentry : leafRankEntry len (popcount g) (combCode g).val pos = rank1 g pos := by
    unfold leafRankEntry
    rw [dite_eq_left (combCode g).isLt]
    have heq : (⟨(combCode g).val, (combCode g).isLt⟩ : Fin (Nat.choose len (popcount g))) =
        combCode g := Fin.ext rfl
    rw [heq, combDecode_combCode]
  have hval_lt : rank1 g pos < 2 ^ p.B_cnt := by
    have hle : rank1 g pos ≤ len := by
      rw [rank1_eq_card_filter]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin len)
    exact lt_of_le_of_lt (hle.trans hlen)
      (lt_trans (Nat.lt_succ_self _) (denseParams_S_top_lt_two_pow_B_cnt hL))
  dsimp only [tableRank]
  have hread := readBits_encodeArray
    (k := p.B_cnt)
    (vals := (List.range (s1 * s2 * s3 * s1)).map fun k0 =>
      leafRankEntry (((k0 / s1) / s3) / s2) (((k0 / s1) / s3) % s2) ((k0 / s1) % s3) (k0 % s1))
    (i := key)
    (by simp [hkey_lt])
    (by simp [hpos_m, hcode_m, hc_m, hlen_d, hentry, hval_lt])
  simpa [hpos_m, hcode_m, hc_m, hlen_d, hentry] using hread

theorem readBits_tableSel {L len : ℕ} (hL : denseThresholdL ≤ L)
    (g : Fin len → Bool) (hlen : len ≤ (mkDenseParams L).S_top)
    (hc : popcount g ≤ (mkDenseParams L).b_max)
    (hcode : (combCode g).val < 2 ^ (L / 5))
    {k : ℕ} (hk : k ≤ (mkDenseParams L).b_max)
    {x : Fin len} (hsel : select1 g k = some x) :
    let p := mkDenseParams L
    readBits (tableSel p) (leafSelKey p len (popcount g) (combCode g).val k * p.B_cnt) p.B_cnt =
      x.val := by
  set p := mkDenseParams L
  have hpL : p.L = L := rfl
  set s1 := p.S_top + 1
  set s2 := p.b_max + 1
  set s3 := 2 ^ (p.L / 5)
  have hs2 : 0 < s2 := Nat.succ_pos _
  have hs3 : 0 < s3 := Nat.two_pow_pos _
  have hcode' : (combCode g).val < s3 := hcode
  set key := leafSelKey p len (popcount g) (combCode g).val k
  have hkey_lt : key < s1 * s2 * s3 * s2 := leafSelKey_lt p hlen hc hcode' hk
  have hk_lt : k < s2 := by omega
  have hk_m : key % s2 = k := by
    dsimp [key, leafSelKey]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
  have hr1 : key / s2 = (len * s2 + popcount g) * s3 + (combCode g).val := by
    dsimp [key, leafSelKey]
    rw [Nat.add_comm _ k, Nat.add_mul_div_right _ _ hs2, Nat.div_eq_of_lt hk_lt, Nat.zero_add]
  have hcode_m : (key / s2) % s3 = (combCode g).val := by
    rw [hr1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcode']
  have hr2 : (key / s2) / s3 = len * s2 + popcount g := by
    rw [hr1, Nat.add_comm _ (combCode g).val, Nat.add_mul_div_right _ _ hs3,
      Nat.div_eq_of_lt hcode', Nat.zero_add]
  have hc_lt : popcount g < s2 := by omega
  have hc_m : ((key / s2) / s3) % s2 = popcount g := by
    rw [hr2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  have hlen_d : ((key / s2) / s3) / s2 = len := by
    rw [hr2, Nat.add_comm _ (popcount g), Nat.add_mul_div_right _ _ hs2,
      Nat.div_eq_of_lt hc_lt, Nat.zero_add]
  have hentry : leafSelEntry len (popcount g) (combCode g).val k = x.val := by
    unfold leafSelEntry
    rw [dite_eq_left (combCode g).isLt]
    have heq : (⟨(combCode g).val, (combCode g).isLt⟩ : Fin (Nat.choose len (popcount g))) =
        combCode g := Fin.ext rfl
    rw [heq, combDecode_combCode, hsel]
    rfl
  have hval_lt : x.val < 2 ^ p.B_cnt :=
    lt_trans (lt_of_lt_of_le x.isLt hlen)
      (lt_trans (Nat.lt_succ_self _) (denseParams_S_top_lt_two_pow_B_cnt hL))
  dsimp only [tableSel]
  have hread := readBits_encodeArray
    (k := p.B_cnt)
    (vals := (List.range (s1 * s2 * s3 * s2)).map fun k0 =>
      leafSelEntry (((k0 / s2) / s3) / s2) (((k0 / s2) / s3) % s2) ((k0 / s2) % s3) (k0 % s2))
    (i := key)
    (by simp [hkey_lt])
    (by simp [hk_m, hcode_m, hc_m, hlen_d, hentry, hval_lt])
  simpa [hk_m, hcode_m, hc_m, hlen_d, hentry] using hread

/-! ## Slice helpers for `f : Fin n → Bool` -/

/-- The sub-bitvector of `f : Fin n → Bool` on `[start, min(start + span, n))`. -/
def bitSlice {n : ℕ} (f : Fin n → Bool) (start span : ℕ) :
    Fin (min span (n - start)) → Bool :=
  fun i => f ⟨start + i.val, by have := i.isLt; omega⟩

/-- Popcount of `f` on `[start, min(start + span, n))`. -/
def slicePopcount {n : ℕ} (f : Fin n → Bool) (start span : ℕ) : ℕ :=
  popcount (bitSlice f start span)

theorem slicePopcount_eq_card {n : ℕ} (f : Fin n → Bool) (start span : ℕ) :
    slicePopcount f start span =
      (Finset.univ.filter fun i : Fin n =>
        start ≤ i.val ∧ i.val < start + span ∧ f i = true).card := by
  unfold slicePopcount
  rw [popcount_eq_card_filter]
  refine Finset.card_bij
    (fun (j : Fin (min span (n - start))) _ => ⟨start + j.val, by have := j.isLt; omega⟩)
    ?_ ?_ ?_
  · intro j hj
    have hj' : bitSlice f start span j = true := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Nat.le_add_right start j.val, by dsimp; have := j.isLt; omega, hj'⟩
  · intro j₁ _ j₂ _ h
    have hv : start + j₁.val = start + j₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_lt : i.val - start < min span (n - start) := by have := i.isLt; omega
    refine ⟨⟨i.val - start, hi_lt⟩, ?_, Fin.ext (by dsimp; omega)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [bitSlice]
    have heq : (⟨start + (i.val - start), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    rw [heq]; exact hi.2.2

theorem slicePopcount_split {n : ℕ} (f : Fin n → Bool) (start a b : ℕ) :
    slicePopcount f start (a + b) =
      slicePopcount f start a + slicePopcount f (start + a) b := by
  rw [slicePopcount_eq_card, slicePopcount_eq_card, slicePopcount_eq_card]
  rw [← Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hlt : i.val < start + a
    · exact Or.inl ⟨h1, hlt, h3⟩
    · exact Or.inr ⟨by omega, by omega, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩

theorem slicePopcount_mul {n : ℕ} (f : Fin n → Bool) (start r step : ℕ) :
    slicePopcount f start (r * step) =
      ∑ j ∈ Finset.range r, slicePopcount f (start + j * step) step := by
  induction r with
  | zero =>
    rw [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, slicePopcount_eq_card]
    have h0 : Finset.univ.filter (fun i : Fin n =>
        start ≤ i.val ∧ i.val < start + 0 ∧ f i = true) = ∅ := by
      ext i; simp; omega
    rw [h0, Finset.card_empty]
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, slicePopcount_split, ih]

theorem rank1_bitSlice {n : ℕ} (f : Fin n → Bool) (start span pos : ℕ)
    (hpos : pos < min span (n - start)) :
    rank1 f (start + pos) =
      slicePopcount f 0 start + rank1 (bitSlice f start span) pos := by
  rw [slicePopcount_eq_card, rank1_eq_card_filter, rank1_eq_card_filter]
  have h1 : (Finset.univ.filter fun j : Fin (min span (n - start)) =>
        j.val ≤ pos ∧ bitSlice f start span j = true).card =
      (Finset.univ.filter fun i : Fin n =>
        start ≤ i.val ∧ i.val ≤ start + pos ∧ f i = true).card := by
    refine Finset.card_bij
      (fun j _ => ⟨start + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_
    · intro j hj
      have hj' : j.val ≤ pos ∧ bitSlice f start span j = true := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Nat.le_add_right start j.val, by dsimp; omega, hj'.2⟩
    · intro j₁ _ j₂ _ h
      have hv : start + j₁.val = start + j₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_lt : i.val - start < min span (n - start) := by have := i.isLt; omega
      refine ⟨⟨i.val - start, hi_lt⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
      dsimp [bitSlice]
      have heq : (⟨start + (i.val - start), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact hi.2.2
  rw [h1, ← Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    omega)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨hle, hf⟩
    by_cases hlt : i.val < start
    · exact Or.inl ⟨Nat.zero_le _, by omega, hf⟩
    · exact Or.inr ⟨by omega, hle, hf⟩
  · rintro (⟨_, hlt, hf⟩ | ⟨_, hle, hf⟩)
    · exact ⟨by omega, hf⟩
    · exact ⟨hle, hf⟩

theorem select1_bitSlice {n : ℕ} (f : Fin n → Bool) (start span k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ slicePopcount f start span) :
    ∃ x : Fin (min span (n - start)),
      select1 (bitSlice f start span) k = some x ∧
      select1 f (slicePopcount f 0 start + k) =
        some ⟨start + x.val, by have := x.isLt; omega⟩ := by
  have hk_le : k ≤ popcount (bitSlice f start span) := hk2
  -- Existence of `x` with `select1 (bitSlice f start span) k = some x`
  have hex : ∃ x : Fin (min span (n - start)),
      bitSlice f start span x = true ∧ rank1 (bitSlice f start span) x.val = k := by
    -- Pick the `k`-th `true` element in order inside `bitSlice f start span`
    set S := Finset.univ.filter fun j : Fin (min span (n - start)) =>
      bitSlice f start span j = true
    have hcard : k ≤ S.card := by simpa [S, popcount_eq_card_filter] using hk_le
    let e := S.orderIsoOfFin rfl
    let x : Fin (min span (n - start)) := (e ⟨k - 1, by omega⟩).val
    have hx_mem : x ∈ S := (e ⟨k - 1, by omega⟩).2
    have hx_true : bitSlice f start span x = true := (Finset.mem_filter.mp hx_mem).2
    refine ⟨x, hx_true, ?_⟩
    rw [rank1_eq_card_filter]
    have hset : (Finset.univ.filter fun j : Fin (min span (n - start)) =>
        j.val ≤ x.val ∧ bitSlice f start span j = true) =
        (Finset.range k).attach.image fun t => (e ⟨t.val, by
          have := Finset.mem_range.mp t.2; omega⟩).val := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨hle, hj⟩
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        let idx := e.symm ⟨j, hjS⟩
        have hidx_le : idx.val ≤ k - 1 := by
          have hord : e idx ≤ e ⟨k - 1, by omega⟩ := by
            have heval : (e idx).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
            change (e idx).val ≤ x
            rw [heval]; exact hle
          exact e.le_iff_le.mp hord
        refine ⟨⟨idx.val, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        have heq : (⟨idx.val, by omega⟩ : Fin S.card) = idx := Fin.ext rfl
        rw [heq]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
      · rintro ⟨⟨t, ht⟩, rfl⟩
        have htlt : t < k := Finset.mem_range.mp ht
        have hmem := (e ⟨t, by omega⟩).2
        refine ⟨?_, (Finset.mem_filter.mp hmem).2⟩
        have hord : e ⟨t, by omega⟩ ≤ e ⟨k - 1, by omega⟩ :=
          e.monotone (by change t ≤ k - 1; omega)
        exact hord
    rw [hset, Finset.card_image_of_injective _ (fun a b h => by
      have heq := e.injective (Subtype.ext h)
      exact Subtype.ext (congrArg Fin.val heq)), Finset.card_attach, Finset.card_range]
  rcases hex with ⟨x, hx_true, hx_rank⟩
  refine ⟨x, (select1_eq_some_iff _ _ _).mpr ⟨hx_true, hx_rank⟩, ?_⟩
  rw [select1_eq_some_iff]
  refine ⟨hx_true, ?_⟩
  rw [rank1_bitSlice f start span x.val x.isLt, hx_rank]

/-! ## Recursive `r`-ary superblock tree encoder and exact size bound -/

/-- Whether a node at depth `d` covering `[start, min(start + r^d, n))` is encoded as a leaf. -/
def isTreeLeaf {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ) : Bool :=
  let c := slicePopcount f start (p.r ^ d)
  decide (d = 0 ∨ c ≤ p.c_max ∨ p.r ^ d ≤ p.b_max)

/-- Recursive `r`-ary combinatorial tree encoder for a slice `[start, min(start + r^d, n))`.
- If `c = 0`: emits `[]` (`0` bits).
- If leaf (`c > 0`): emits `encodeNat (Nat.clog 2 (len.choose c)) (combCode g)`.
- If internal: emits `r` child popcount prefix sums (`r * B_cnt` bits), `r + 1` relative child
  payload offsets (`(r + 1) * B_off` bits), followed by the concatenated child encodings. -/
noncomputable def encodeSubtree {n : ℕ} (p : DenseParams) (f : Fin n → Bool) :
    ℕ → ℕ → List Bool
  | 0, start =>
    let g := bitSlice f start 1
    let c := popcount g
    if c = 0 then []
    else encodeNat (Nat.clog 2 (Nat.choose (min 1 (n - start)) c)) (combCode g).val
  | d + 1, start =>
    let span := p.r ^ (d + 1)
    let c := slicePopcount f start span
    if c = 0 then []
    else if isTreeLeaf p f (d + 1) start then
      let g := bitSlice f start span
      encodeNat (Nat.clog 2 (Nat.choose (min span (n - start)) (popcount g))) (combCode g).val
    else
      let cspan := p.r ^ d
      let children := (List.range p.r).map fun j => encodeSubtree p f d (start + j * cspan)
      let prefs := (List.range p.r).map fun j => slicePopcount f start ((j + 1) * cspan)
      let offs := (List.range (p.r + 1)).map fun j =>
        ((children.take j).map List.length).sum
      encodeArray p.B_cnt prefs ++ encodeArray p.B_off offs ++ children.flatten

/-- Number of internal nodes in the subtree rooted at `(d, start)`. -/
def countInternal {n : ℕ} (p : DenseParams) (f : Fin n → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, start =>
    let c := slicePopcount f start (p.r ^ (d + 1))
    if c = 0 ∨ isTreeLeaf p f (d + 1) start = true then 0
    else 1 + ∑ j ∈ Finset.range p.r, countInternal p f d (start + j * p.r ^ d)

/-- Number of leaves (including zero-popcount leaves) in the subtree rooted at `(d, start)`. -/
def countLeaves {n : ℕ} (p : DenseParams) (f : Fin n → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, start =>
    let c := slicePopcount f start (p.r ^ (d + 1))
    if c = 0 ∨ isTreeLeaf p f (d + 1) start = true then 1
    else ∑ j ∈ Finset.range p.r, countLeaves p f d (start + j * p.r ^ d)

/-- Exact leaf-count bound: `countLeaves ≤ 1 + r * countInternal`. -/
theorem countLeaves_le_one_add_r_mul_internal {n : ℕ} (p : DenseParams) (f : Fin n → Bool)
    (d start : ℕ) :
    countLeaves p f d start ≤ 1 + p.r * countInternal p f d start := by
  induction d generalizing start with
  | zero => simp [countLeaves, countInternal]
  | succ d ih =>
    simp only [countLeaves, countInternal]
    split_ifs
    · omega
    · have hsum : ∑ j ∈ Finset.range p.r, countLeaves p f d (start + j * p.r ^ d) ≤
          ∑ j ∈ Finset.range p.r, (1 + p.r * countInternal p f d (start + j * p.r ^ d)) :=
        Finset.sum_le_sum fun j _ => ih _
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.mul_sum] at hsum
      nlinarith

/-- Number of internal nodes at a single depth is bounded by `slicePopcount / (c_max + 1)`,
so across all `d` levels `countInternal ≤ d * slicePopcount / (c_max + 1)`. -/
theorem countInternal_mul_le {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ) :
    countInternal p f d start * (p.c_max + 1) ≤ d * slicePopcount f start (p.r ^ d) := by
  induction d generalizing start with
  | zero => simp [countInternal]
  | succ d ih =>
    simp only [countInternal]
    split_ifs with h
    · simp
    · push Not at h
      have hnot_leaf : ¬ (d + 1 = 0 ∨ slicePopcount f start (p.r ^ (d + 1)) ≤ p.c_max ∨
          p.r ^ (d + 1) ≤ p.b_max) := by
        simpa [isTreeLeaf] using h.2
      have hc_gt : p.c_max + 1 ≤ slicePopcount f start (p.r ^ (d + 1)) := by omega
      have hsum : (∑ j ∈ Finset.range p.r, countInternal p f d (start + j * p.r ^ d)) *
          (p.c_max + 1) ≤ d * slicePopcount f start (p.r ^ (d + 1)) := by
        rw [Finset.sum_mul]
        calc ∑ j ∈ Finset.range p.r, countInternal p f d (start + j * p.r ^ d) * (p.c_max + 1)
            ≤ ∑ j ∈ Finset.range p.r, d * slicePopcount f (start + j * p.r ^ d) (p.r ^ d) :=
              Finset.sum_le_sum fun j _ => ih _
          _ = d * ∑ j ∈ Finset.range p.r, slicePopcount f (start + j * p.r ^ d) (p.r ^ d) :=
              (Finset.mul_sum _ _ _).symm
          _ = d * slicePopcount f start (p.r ^ (d + 1)) := by
              rw [Nat.pow_succ', slicePopcount_mul]
      rw [Nat.add_mul, Nat.one_mul, Nat.succ_mul]
      omega

/-- Sum of `log₂ C(len_ℓ, c_ℓ)` over all leaves is at most `log₂ C(min (r^d) (n - start), c)`. -/
theorem length_encodeSubtree_le {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ) :
    ((encodeSubtree p f d start).length : ℝ) ≤
      Real.logb 2 (Nat.choose (min (p.r ^ d) (n - start)) (slicePopcount f start (p.r ^ d)) : ℝ) +
        (countLeaves p f d start : ℝ) +
        (countInternal p f d start : ℝ) * ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) := by
  induction d generalizing start with
  | zero =>
    simp only [encodeSubtree, countLeaves, countInternal, Nat.pow_zero, Nat.cast_one, Nat.cast_zero,
      zero_mul, add_zero]
    split_ifs with hc
    · simp only [List.length_nil, Nat.cast_zero]
      have hch : 1 ≤ Nat.choose (min 1 (n - start)) (slicePopcount f start 1) :=
        Nat.choose_pos (by
          unfold slicePopcount; rw [popcount_eq_card_filter]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      have hlog : 0 ≤ Real.logb 2 (Nat.choose (min 1 (n - start)) (slicePopcount f start 1) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hch)
      linarith
    · rw [length_encodeNat]
      have hpos : 0 < Nat.choose (min 1 (n - start)) (popcount (bitSlice f start 1)) :=
        Nat.choose_pos (by
          rw [popcount_eq_card_filter]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      exact clog_two_le_logb_add_one hpos
  | succ d ih =>
    simp only [encodeSubtree, countLeaves, countInternal]
    set span := p.r ^ (d + 1)
    set c := slicePopcount f start span
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte, true_or, List.length_nil, Nat.cast_zero, Nat.cast_one, zero_mul,
        add_zero]
      have hch : Nat.choose (min span (n - start)) 0 = 1 := Nat.choose_zero_right _
      rw [hch]; simp
    · by_cases hleaf : isTreeLeaf p f (d + 1) start = true
      · simp only [hc, hleaf, ↓reduceIte, or_true, length_encodeNat, Nat.cast_one, Nat.cast_zero,
          zero_mul, add_zero]
        have hpos : 0 < Nat.choose (min span (n - start)) c :=
          Nat.choose_pos (by
            unfold c slicePopcount; rw [popcount_eq_card_filter]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
        exact clog_two_le_logb_add_one hpos
      · have hlf : isTreeLeaf p f (d + 1) start = false := by
          cases h : isTreeLeaf p f (d + 1) start <;> simp_all
        simp only [hc, hlf, Bool.false_eq_true, or_self, ↓reduceIte, List.length_append,
          length_encodeArray, List.length_map, List.length_range]
        set cspan := p.r ^ d
        -- Flatten length = sum over `j ∈ range r` of child lengths
        have hflat : (((List.range p.r).map fun j =>
              encodeSubtree p f d (start + j * cspan)).flatten.length : ℝ) =
            ∑ j ∈ Finset.range p.r,
              ((encodeSubtree p f d (start + j * cspan)).length : ℝ) := by
          rw [List.length_flatten, List.map_map]
          have hsum_range : ∀ k (g : ℕ → ℕ), ((List.range k).map g).sum =
              ∑ j ∈ Finset.range k, g j := by
            intro k g
            induction k with
            | zero => simp
            | succ k ihk => rw [List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ihk]
          exact_mod_cast hsum_range p.r (fun j => (encodeSubtree p f d (start + j * cspan)).length)
        -- Sum of child `min (r^d) (n - (start + j * r^d))` equals `min (r^(d+1)) (n - start)`
        have hsum_len : ∑ j ∈ Finset.range p.r, min cspan (n - (start + j * cspan)) =
            min span (n - start) := by
          have haux : ∀ k, ∑ j ∈ Finset.range k, min cspan (n - (start + j * cspan)) =
              min (k * cspan) (n - start) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [Finset.sum_range_succ, ihk, Nat.succ_mul]
              omega
          have hsp : p.r * cspan = span := by dsimp [span, cspan]; rw [Nat.pow_succ']
          rw [haux p.r, hsp]
        -- Sum of child popcounts equals `c`
        have hsum_c : ∑ j ∈ Finset.range p.r, slicePopcount f (start + j * cspan) cspan = c := by
          dsimp [c, span]; rw [Nat.pow_succ', slicePopcount_mul]
        -- Apply `sum_logb_two_choose_le`!
        have hch_sum : ∑ j ∈ Finset.range p.r,
              Real.logb 2 (Nat.choose (min cspan (n - (start + j * cspan)))
                (slicePopcount f (start + j * cspan) cspan) : ℝ) ≤
            Real.logb 2 (Nat.choose (min span (n - start)) c : ℝ) := by
          have hle := sum_logb_two_choose_le (Finset.range p.r)
            (fun j => min cspan (n - (start + j * cspan)))
            (fun j => slicePopcount f (start + j * cspan) cspan)
            (fun j _ => by
              rw [slicePopcount, popcount_eq_card_filter]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
          rwa [hsum_len, hsum_c] at hle
        -- Combine IH over all `r` children
        have hchild_le : ∑ j ∈ Finset.range p.r,
              ((encodeSubtree p f d (start + j * cspan)).length : ℝ) ≤
            (∑ j ∈ Finset.range p.r,
              Real.logb 2 (Nat.choose (min cspan (n - (start + j * cspan)))
                (slicePopcount f (start + j * cspan) cspan) : ℝ)) +
            (∑ j ∈ Finset.range p.r, (countLeaves p f d (start + j * cspan) : ℝ)) +
            (∑ j ∈ Finset.range p.r, (countInternal p f d (start + j * cspan) : ℝ)) *
              ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) := by
          calc ∑ j ∈ Finset.range p.r, ((encodeSubtree p f d (start + j * cspan)).length : ℝ)
              ≤ ∑ j ∈ Finset.range p.r,
                  (Real.logb 2 (Nat.choose (min cspan (n - (start + j * cspan)))
                      (slicePopcount f (start + j * cspan) cspan) : ℝ) +
                    (countLeaves p f d (start + j * cspan) : ℝ) +
                    (countInternal p f d (start + j * cspan) : ℝ) *
                      ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun j _ => ih _
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Nat.cast_add, Nat.cast_add, hflat]
        push_cast at hchild_le ⊢
        linarith

/-- Crude natural-number upper bound on `encodeSubtree` length inside a superblock (`< 2 ^ B_off`):
for `L ≥ 2^26` and `d ≤ 44`, `(encodeSubtree p f d start).length < 2 ^ p.B_off`. -/
theorem length_encodeSubtree_lt_two_pow_B_off {n L : ℕ} (hL : denseThresholdL ≤ L)
    (f : Fin n → Bool) {d : ℕ} (hd : d ≤ denseDepth) (start : ℕ) :
    (encodeSubtree (mkDenseParams L) f d start).length < 2 ^ (mkDenseParams L).B_off := by
  set p := mkDenseParams L
  have hlenR := length_encodeSubtree_le p f d start
  have hr_pos := denseParams_r_pos hL
  have hspan_le : p.r ^ d ≤ p.S_top :=
    Nat.pow_le_pow_right hr_pos hd
  have hc_le : slicePopcount f start (p.r ^ d) ≤ p.S_top := by
    have h1 : slicePopcount f start (p.r ^ d) ≤ min (p.r ^ d) (n - start) := by
      unfold slicePopcount; rw [popcount_eq_card_filter]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    exact h1.trans ((min_le_left _ _).trans hspan_le)
  have hlog_le : Real.logb 2 (Nat.choose (min (p.r ^ d) (n - start))
      (slicePopcount f start (p.r ^ d)) : ℝ) ≤ (p.S_top : ℝ) := by
    have hch : Nat.choose (min (p.r ^ d) (n - start)) (slicePopcount f start (p.r ^ d)) ≤
        2 ^ p.S_top := by
      have hsum : Nat.choose (min (p.r ^ d) (n - start)) (slicePopcount f start (p.r ^ d)) ≤
          2 ^ (min (p.r ^ d) (n - start)) := by
        rw [← Nat.sum_range_choose]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            unfold slicePopcount; rw [popcount_eq_card_filter]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
      exact hsum.trans (Nat.pow_le_pow_right (by norm_num) ((min_le_left _ _).trans hspan_le))
    have hpos : (0 : ℝ) < Nat.choose (min (p.r ^ d) (n - start))
        (slicePopcount f start (p.r ^ d)) := by
      exact_mod_cast Nat.choose_pos (by
        unfold slicePopcount; rw [popcount_eq_card_filter]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    have hchR : (Nat.choose (min (p.r ^ d) (n - start)) (slicePopcount f start (p.r ^ d)) : ℝ) ≤
        (2 : ℝ) ^ p.S_top := by exact_mod_cast hch
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hchR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hint_le : countInternal p f d start ≤ d * p.S_top := by
    have h1 := countInternal_mul_le p f d start
    have h2 : countInternal p f d start ≤ countInternal p f d start * (p.c_max + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact h2.trans (h1.trans (Nat.mul_le_mul_left d hc_le))
  have hleaf_le : countLeaves p f d start ≤ 1 + p.r * (d * p.S_top) :=
    (countLeaves_le_one_add_r_mul_internal p f d start).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hint_le) 1)
  have hmeta_le : p.r * p.B_cnt + (p.r + 1) * p.B_off ≤ L := by
    have hpred : (p.r + 1) * p.B_cnt ≤ L / 4 := denseParams_pred_bits_le hL
    have hB : p.B_off ≤ 2 * p.B_cnt := by dsimp [p, mkDenseParams]; omega
    have h1 : p.r * p.B_cnt ≤ (p.r + 1) * p.B_cnt := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : (p.r + 1) * p.B_off ≤ 2 * ((p.r + 1) * p.B_cnt) := by
      calc (p.r + 1) * p.B_off ≤ (p.r + 1) * (2 * p.B_cnt) := Nat.mul_le_mul_left _ hB
        _ = 2 * ((p.r + 1) * p.B_cnt) := by ring
    omega
  have hboundR : ((encodeSubtree p f d start).length : ℝ) ≤
      (p.S_top : ℝ) + ((1 + p.r * (d * p.S_top) : ℕ) : ℝ) +
        ((d * p.S_top : ℕ) : ℝ) * (L : ℝ) := by
    have hleafR : (countLeaves p f d start : ℝ) ≤ ((1 + p.r * (d * p.S_top) : ℕ) : ℝ) := by
      exact_mod_cast hleaf_le
    have hintR : (countInternal p f d start : ℝ) ≤ ((d * p.S_top : ℕ) : ℝ) := by
      exact_mod_cast hint_le
    have hmetaR : ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hmeta_le
    have hmul : (countInternal p f d start : ℝ) *
        ((p.r * p.B_cnt + (p.r + 1) * p.B_off : ℕ) : ℝ) ≤ ((d * p.S_top : ℕ) : ℝ) * (L : ℝ) :=
      mul_le_mul hintR hmetaR (by positivity) (by positivity)
    linarith
  have hboundN : (encodeSubtree p f d start).length ≤
      p.S_top + 1 + p.r * (d * p.S_top) + d * p.S_top * L := by
    have : ((encodeSubtree p f d start).length : ℝ) ≤
        ((p.S_top + 1 + p.r * (d * p.S_top) + d * p.S_top * L : ℕ) : ℝ) := by
      push_cast at hboundR ⊢; linarith
    exact_mod_cast this
  have hSL : p.S_top + 1 + p.r * (d * p.S_top) + d * p.S_top * L < 2 ^ p.B_off := by
    have hS22 : p.S_top ≤ L ^ 22 := denseParams_S_top_le L
    have hrL : p.r ≤ L := by
      have hsq : p.r ^ 2 ≤ L := denseParams_r_sq_le L
      nlinarith
    have hd44 : d ≤ 44 := hd
    have hsum : p.S_top + 1 + p.r * (d * p.S_top) + d * p.S_top * L ≤ 100 * L ^ 23 := by
      have h1 : p.r * (d * p.S_top) ≤ 44 * L ^ 23 := by
        calc p.r * (d * p.S_top) ≤ L * (44 * L ^ 22) :=
              Nat.mul_le_mul hrL (Nat.mul_le_mul hd44 hS22)
          _ = 44 * L ^ 23 := by rw [Nat.pow_succ]; ring
      have h2 : d * p.S_top * L ≤ 44 * L ^ 23 := by
        calc d * p.S_top * L ≤ 44 * L ^ 22 * L :=
              Nat.mul_le_mul_right L (Nat.mul_le_mul hd44 hS22)
          _ = 44 * L ^ 23 := by rw [Nat.pow_succ]; ring
      have hL23 : L ^ 22 ≤ L ^ 23 :=
        Nat.pow_le_pow_right (by dsimp [denseThresholdL] at hL; omega) (by omega)
      have h1L : 1 ≤ L ^ 23 := Nat.one_le_pow _ _ (by dsimp [denseThresholdL] at hL; omega)
      have hS23 : p.S_top ≤ L ^ 23 := hS22.trans hL23
      omega
    have hLlt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h23 : 100 * L ^ 23 < 2 ^ p.B_off := by
      have hp1 : L ^ 23 < 2 ^ (23 * (Nat.log 2 L + 1)) := by
        calc L ^ 23 < (2 ^ (Nat.log 2 L + 1)) ^ 23 := Nat.pow_lt_pow_left hLlt (by norm_num)
          _ = 2 ^ (23 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h100 : 100 < 2 ^ 7 := by norm_num
      have hexp : 7 + 23 * (Nat.log 2 L + 1) ≤ p.B_off := by
        dsimp [p, mkDenseParams]
        have hlog26 : 26 ≤ Nat.log 2 L :=
          (Nat.le_log_iff_pow_le (by norm_num) (by dsimp [denseThresholdL] at hL; omega)).mpr hL
        omega
      calc 100 * L ^ 23 < 2 ^ 7 * 2 ^ (23 * (Nat.log 2 L + 1)) :=
            Nat.mul_lt_mul'' h100 hp1
        _ = 2 ^ (7 + 23 * (Nat.log 2 L + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ p.B_off := Nat.pow_le_pow_right (by norm_num) hexp
    exact lt_of_le_of_lt hsum h23
  exact lt_of_le_of_lt hboundN hSL

/-! ## Semantic API lemmas for cross-module consumers -/

theorem denseThresholdL_eq : denseThresholdL = 2 ^ 26 := by rfl
theorem denseDepth_eq : denseDepth = 44 := by rfl
theorem denseHb_eq (n : ℕ) : denseHb n = Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2 := by rfl
theorem mkDenseParams_L (L : ℕ) : (mkDenseParams L).L = L := by rfl
theorem mkDenseParams_r (L : ℕ) : (mkDenseParams L).r = Nat.sqrt L := by rfl
theorem mkDenseParams_B_cnt (L : ℕ) : (mkDenseParams L).B_cnt = 23 * (Nat.log 2 L + 2) := by rfl
theorem mkDenseParams_B_off (L : ℕ) : (mkDenseParams L).B_off = 25 * (Nat.log 2 L + 2) := by rfl
theorem mkDenseParams_b_max (L : ℕ) : (mkDenseParams L).b_max = L / 8 := by rfl
theorem mkDenseParams_c_max (L : ℕ) :
    (mkDenseParams L).c_max = L / (140 * (Nat.log 2 L + 2)) := by rfl
theorem mkDenseParams_S_top (L : ℕ) :
    (mkDenseParams L).S_top = (mkDenseParams L).r ^ denseDepth := by rfl
theorem mkDenseParams_G (L : ℕ) : (mkDenseParams L).G = L ^ 3 := by rfl
theorem mkDenseParams_B_ptr (L : ℕ) :
    (mkDenseParams L).B_ptr = L + 30 * (Nat.log 2 L + 2) := by rfl

theorem leafRankKey_eq (p : DenseParams) (len c code pos : ℕ) :
    leafRankKey p len c code pos =
      (((len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code) * (p.S_top + 1) + pos) := by rfl

theorem leafSelKey_eq (p : DenseParams) (len c code k : ℕ) :
    leafSelKey p len c code k =
      (((len * (p.b_max + 1) + c) * 2 ^ (p.L / 5) + code) * (p.b_max + 1) + k) := by rfl

theorem isTreeLeaf_eq_true_iff {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ) :
    isTreeLeaf p f d start = true ↔
      (d = 0 ∨ slicePopcount f start (p.r ^ d) ≤ p.c_max ∨ p.r ^ d ≤ p.b_max) := by
  simp [isTreeLeaf]

theorem bitSlice_apply {n : ℕ} (f : Fin n → Bool) (start span : ℕ)
    (i : Fin (min span (n - start))) :
    bitSlice f start span i = f ⟨start + i.val, by have := i.isLt; omega⟩ := by rfl

theorem slicePopcount_eq_popcount {n : ℕ} (f : Fin n → Bool) (start span : ℕ) :
    slicePopcount f start span = popcount (bitSlice f start span) := by rfl

theorem slicePopcount_le_min {n : ℕ} (f : Fin n → Bool) (start span : ℕ) :
    slicePopcount f start span ≤ min span (n - start) := by
  rw [slicePopcount_eq_popcount, popcount_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem slicePopcount_zero_full {n : ℕ} (f : Fin n → Bool) {M : ℕ} (hM : n ≤ M) :
    slicePopcount f 0 M = popcount f := by
  rw [slicePopcount_eq_card, popcount_eq_card_filter]
  congr 1; ext i
  have := i.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Nat.zero_add]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem slicePopcount_zero_rank1 {n : ℕ} (f : Fin n → Bool) (start span pos : ℕ)
    (hz : slicePopcount f start span = 0) :
    rank1 (bitSlice f start span) pos = 0 := by
  have hle : rank1 (bitSlice f start span) pos ≤ popcount (bitSlice f start span) := by
    rw [rank1_eq_card_filter, popcount_eq_card_filter]
    exact Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
  rw [← slicePopcount_eq_popcount] at hle
  omega

theorem encodeSubtree_zero_of_pos {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (start : ℕ)
    (hc : slicePopcount f start 1 ≠ 0) :
    encodeSubtree p f 0 start =
      encodeNat (Nat.clog 2 (Nat.choose (min 1 (n - start)) (popcount (bitSlice f start 1))))
        (combCode (bitSlice f start 1)).val := by
  rw [encodeSubtree]
  have hc' : popcount (bitSlice f start 1) ≠ 0 := by
    simpa [slicePopcount_eq_popcount] using hc
  simp [hc']

theorem encodeSubtree_succ_of_leaf {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ)
    (hc : slicePopcount f start (p.r ^ (d + 1)) ≠ 0)
    (hleaf : isTreeLeaf p f (d + 1) start = true) :
    encodeSubtree p f (d + 1) start =
      encodeNat (Nat.clog 2 (Nat.choose (min (p.r ^ (d + 1)) (n - start))
        (popcount (bitSlice f start (p.r ^ (d + 1))))))
        (combCode (bitSlice f start (p.r ^ (d + 1)))).val := by
  rw [encodeSubtree]
  simp [hc, hleaf]

theorem encodeSubtree_succ_of_internal {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (d start : ℕ)
    (hc : slicePopcount f start (p.r ^ (d + 1)) ≠ 0)
    (hleaf : isTreeLeaf p f (d + 1) start = false) :
    encodeSubtree p f (d + 1) start =
      let cspan := p.r ^ d
      let children := (List.range p.r).map fun j => encodeSubtree p f d (start + j * cspan)
      let prefs := (List.range p.r).map fun j => slicePopcount f start ((j + 1) * cspan)
      let offs := (List.range (p.r + 1)).map fun j =>
        ((children.take j).map List.length).sum
      encodeArray p.B_cnt prefs ++ encodeArray p.B_off offs ++ children.flatten := by
  rw [encodeSubtree]
  simp only [hc, hleaf, ↓reduceIte, Bool.false_eq_true]

end Papers.arxiv_1811_01248
