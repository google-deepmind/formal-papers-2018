module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Periodic
public import Papers.arxiv_1810_02099.WordRAM.PalDP
public import Papers.arxiv_1810_02099.WordRAM.RMQ

import Mathlib.Data.Nat.GCD.Basic

/-!
# Combinatorial Bridges for Linear-Time Word-RAM Runs Extraction (`Bannai et al. 2017`)

Proves the pure combinatorial theorems powering the linear-time Word-RAM runs algorithm
(`WordRAM/Runs.lean`):

1. **Fine–Wilf periodicity theorem** (`isPeriod_gcd_of_add_le`): if `p` and `q` are periods of `w`
   with `p + q ≤ w.length`, then `Nat.gcd p q` is a period of `w`.
2. **Bannai et al. zero-false-positives theorem** (`isRun_of_nsvLt`, `isRun_of_nsvGt`): every
   candidate `(l, r, j - i)` obtained by extending `(i, nsvLt x i)` or `(i, nsvGt x i)` via forward
   and backward LCE that satisfies `2 * (j - i) ≤ r - l + 1` is a genuine run `IsRun x ⟨l, r, p⟩`.
3. **100% run-coverage bridge** (`lce_eq_of_isRun`): for any run `run` and any Lyndon root `i`
   with `run.l < i ≤ run.l + run.p`, forward and backward LCE from `(i, i + run.p)` recover
   `run.l` and `run.r` exactly.
4. **Dual-alphabet order isomorphism** (`nsvLt_dualList_eq_nsvGt`, `isRun_dualList_iff`):
   complementing `a ↦ K - a` on `{1, …, K - 1}` turns `nsvGt` into `nsvLt` while preserving runs.
5. **LCE-via-RMQ bridge** (`lcpLen_drop_eq_lcpArray_rmq`, `length_reverse_drop`): reduces
   forward/backward LCE queries to a single `O(1)` RMQ query over `lcpArray[1..n-1]`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Fine–Wilf Theorem -/

/-- **Fine–Wilf theorem**: if `p` and `q` are periods of `w` with `p + q ≤ w.length`, then
`Nat.gcd p q` is also a period of `w`. -/
theorem isPeriod_gcd_of_add_le {α : Type*} {w : List α} {p q : ℕ}
    (hp : IsPeriod w p) (hq : IsPeriod w q) (hsum : p + q ≤ w.length) :
    IsPeriod w (Nat.gcd p q) := by
  have hgo : ∀ s p q, p + q = s → IsPeriod w p → IsPeriod w q → p + q ≤ w.length →
      IsPeriod w (Nat.gcd p q) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro p q hs hp hq hsum
      have hp0 : 0 < p := hp.pos
      have hq0 : 0 < q := hq.pos
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · have hsub : IsPeriod w (q - p) := by
          refine ⟨by omega, fun i hi => ?_⟩
          by_cases h1 : i + q < w.length
          · have e1 := hq.eq_shift i h1
            have e2 := hp.eq_shift (i + (q - p)) (by omega)
            rw [show i + (q - p) + p = i + q by omega] at e2
            exact e1.trans e2.symm
          · have e1 := hp.eq_shift (i - p) (by omega)
            have e2 := hq.eq_shift (i - p) (by omega)
            rw [show i - p + p = i by omega] at e1
            rw [show i - p + q = i + (q - p) by omega] at e2
            exact e1.symm.trans e2
        have hrec := ih (p + (q - p)) (by omega) p (q - p) rfl hp hsub (by omega)
        rwa [Nat.gcd_sub_self_right (le_of_lt hlt)] at hrec
      · simpa only [Nat.gcd_self] using hp
      · have hsub : IsPeriod w (p - q) := by
          refine ⟨by omega, fun i hi => ?_⟩
          by_cases h1 : i + p < w.length
          · have e1 := hp.eq_shift i h1
            have e2 := hq.eq_shift (i + (p - q)) (by omega)
            rw [show i + (p - q) + q = i + p by omega] at e2
            exact e1.trans e2.symm
          · have e1 := hq.eq_shift (i - q) (by omega)
            have e2 := hp.eq_shift (i - q) (by omega)
            rw [show i - q + q = i by omega] at e1
            rw [show i - q + p = i + (p - q) by omega] at e2
            exact e1.symm.trans e2
        have hrec := ih ((p - q) + q) (by omega) (p - q) q rfl hsub hq (by omega)
        rwa [Nat.gcd_sub_self_left (le_of_lt hgt)] at hrec
  exact hgo (p + q) p q rfl hp hq hsum

/-! ## Forward and Backward LCE Characterizations -/

/-- Reverse-drop indexing identity: `(x.reverse.drop (x.length - k))[t]? = x[k - 1 - t]?` for
`t < k ≤ x.length`. -/
theorem getElem?_reverse_drop {α : Type*} {x : List α} {k t : ℕ}
    (hk : k ≤ x.length) (ht : t < k) :
    (x.reverse.drop (x.length - k))[t]? = x[k - 1 - t]? := by
  rw [List.getElem?_drop, List.getElem?_reverse (by omega)]
  congr 1; omega

/-- Length of `x.reverse.drop (x.length - k)` is `k` when `k ≤ x.length`. -/
theorem length_reverse_drop {α : Type*} {x : List α} {k : ℕ} (hk : k ≤ x.length) :
    (x.reverse.drop (x.length - k)).length = k := by
  simp; omega

/-- Forward LCE `fwd = List.lcpLen (x.drop i) (x.drop j)` matches for `t < fwd` and mismatches
at `fwd` when `j + fwd < x.length`. -/
theorem fwd_lce_spec {α : Type*} [DecidableEq α] {x : List α} {i j : ℕ}
    (hij : i < j) (hj : j < x.length) :
    let fwd := List.lcpLen (x.drop i) (x.drop j)
    j + fwd ≤ x.length ∧
    (∀ t < fwd, x[i + t]? = x[j + t]?) ∧
    (j + fwd < x.length → x[i + fwd]? ≠ x[j + fwd]?) := by
  intro fwd
  have hlen_j : (x.drop j).length = x.length - j := by simp
  have hle_j : fwd ≤ x.length - j := by
    have := List.lcpLen_le_length_right (x.drop i) (x.drop j); omega
  refine ⟨by omega, fun t ht => ?_, fun hlt heq => ?_⟩
  · have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt ht)).2.2
    have hc := congrArg (·[t]?) h
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
      List.getElem?_take_of_lt (Nat.lt_succ_self t),
      List.getElem?_drop, List.getElem?_drop] at hc
    exact hc
  · have hsucc : fwd + 1 ≤ fwd := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      apply List.ext_getElem?
      intro t
      by_cases ht : t < fwd + 1
      · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          List.getElem?_drop, List.getElem?_drop]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
        · exact heq
        · have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt hlt')).2.2
          have hc := congrArg (·[t]?) h
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
            List.getElem?_take_of_lt (Nat.lt_succ_self t),
            List.getElem?_drop, List.getElem?_drop] at hc
          exact hc
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    omega

/-- Backward LCE `bwd = List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))`
matches `x[i - 1 - t]? = x[j - 1 - t]?` for `t < bwd` and mismatches at `bwd` when `bwd < i`. -/
theorem bwd_lce_spec {α : Type*} [DecidableEq α] {x : List α} {i j : ℕ}
    (hij : i < j) (hj : j ≤ x.length) :
    let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
    bwd ≤ i ∧
    (∀ t < bwd, x[i - 1 - t]? = x[j - 1 - t]?) ∧
    (bwd < i → x[i - 1 - bwd]? ≠ x[j - 1 - bwd]?) := by
  intro bwd
  have hle_i : bwd ≤ i := by
    have := List.lcpLen_le_length_left (x.reverse.drop (x.length - i))
      (x.reverse.drop (x.length - j))
    rw [length_reverse_drop (by omega)] at this; exact this
  refine ⟨hle_i, fun t ht => ?_, fun hlt heq => ?_⟩
  · have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt ht)).2.2
    have hc := congrArg (·[t]?) h
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
      List.getElem?_take_of_lt (Nat.lt_succ_self t),
      getElem?_reverse_drop (by omega) (by omega),
      getElem?_reverse_drop (by omega) (by omega)] at hc
    exact hc
  · have hsucc : bwd + 1 ≤ bwd := by
      rw [List.le_lcpLen_iff]
      refine ⟨by rw [length_reverse_drop (by omega)]; omega,
        by rw [length_reverse_drop (by omega)]; omega, ?_⟩
      apply List.ext_getElem?
      intro t
      by_cases ht : t < bwd + 1
      · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          getElem?_reverse_drop (by omega) (by omega),
          getElem?_reverse_drop (by omega) (by omega)]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
        · exact heq
        · have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt hlt')).2.2
          have hc := congrArg (·[t]?) h
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
            List.getElem?_take_of_lt (Nat.lt_succ_self t),
            getElem?_reverse_drop (by omega) (by omega),
            getElem?_reverse_drop (by omega) (by omega)] at hc
          exact hc
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    omega

/-! ## Bannai et al. Zero-False-Positives & Completeness Theorems -/

/-- **Bannai et al. zero-false-positives theorem (`<` order)**: if `j = nsvLt x i < x.length`,
and extending `(i, j)` by backward and forward LCE produces `[l, r]` of length at least
`2 * (j - i)`, then `⟨l, r, j - i⟩` is a genuine run of `x` (in particular `j - i` is the
*smallest* period of `x[l..r]`). -/
theorem isRun_of_nsvLt {α : Type*} [LinearOrder α] {x : List α} {i : ℕ}
    (hi : i < x.length) (hj : nsvLt x i < x.length) :
    let j := nsvLt x i
    let p := j - i
    let fwd := List.lcpLen (x.drop i) (x.drop j)
    let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
    let l := i - bwd
    let r := j + fwd - 1
    2 * p ≤ r - l + 1 → IsRun x ⟨l, r, p⟩ := by
  intro j p fwd bwd l r h2p
  have hij : i < j := nsvLt_gt hi
  have hnsv := (nsvLt_eq_iff hij (le_of_lt hj)).mp rfl
  have hdrop_lt : x.drop j < x.drop i := by
    rcases hnsv.1 with heq | hlt
    · omega
    · exact hlt
  have hmid : ∀ t, i < t → t < j → ¬ (x.drop t < x.drop i) := hnsv.2
  obtain ⟨hfwd_le, hfwd_eq, hfwd_max⟩ := fwd_lce_spec hij hj
  obtain ⟨hbwd_le, hbwd_eq, hbwd_max⟩ := bwd_lce_spec hij (le_of_lt hj)
  have hp_pos : 0 < p := by omega
  have hl_le_r : l ≤ r := by omega
  have hr_lt : r < x.length := by omega
  have hr1_eq : r + 1 = j + fwd := by omega
  have hper_p : IsPeriod (x.extract l (r + 1)) p := by
    refine ⟨hp_pos, fun k hk => ?_⟩
    rw [length_extract_of_le x (by omega)] at hk
    rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)]
    by_cases hki : l + k < i
    · have h1 := hbwd_eq (i - 1 - (l + k)) (by omega)
      convert h1 using 2 <;> omega
    · have h1 := hfwd_eq (l + k - i) (by omega)
      convert h1 using 2 <;> omega
  have hleft : l = 0 ∨ x[l - 1]? ≠ x[l + p - 1]? := by
    by_cases hl0 : l = 0
    · exact Or.inl hl0
    · right
      have h1 := hbwd_max (by omega)
      convert h1 using 2 <;> omega
  have hright : r + 1 = x.length ∨ x[r + 1 - p]? ≠ x[r + 1]? := by
    by_cases hrn : r + 1 = x.length
    · exact Or.inl hrn
    · right
      have h1 := hfwd_max (by omega)
      convert h1 using 2; omega
  have hmin_p : p = minPeriod (x.extract l (r + 1)) := by
    symm
    rw [minPeriod_eq_iff]
    refine ⟨hper_p, fun q hq hper_q => ?_⟩
    have hg_per : IsPeriod (x.extract l (r + 1)) (Nat.gcd p q) :=
      isPeriod_gcd_of_add_le hper_p hper_q (by rw [length_extract_of_le x (by omega)]; omega)
    set g := Nat.gcd p q
    have hg_pos : 0 < g := hg_per.pos
    have hg_le_q : g ≤ q := Nat.gcd_le_right p hper_q.pos
    have hg_lt_p : g < p := lt_of_le_of_lt hg_le_q hq
    obtain ⟨m, hm_eq⟩ := Nat.gcd_dvd_left p q
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with rfl | rfl <;> omega
    have hcontra : x.drop (i + g) < x.drop i := by
      rw [list_lt_iff_exists_diff]
      by_cases hrn : r + 1 = x.length
      · left
        refine ⟨by simp; omega, ?_⟩
        apply List.ext_getElem?
        intro s
        by_cases hs : s < (x.drop (i + g)).length
        · simp only [List.length_drop] at hs
          rw [List.getElem?_drop, List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop]
          have h1 := hg_per.eq_shift (i + s - l) (by rw [length_extract_of_le x (by omega)]; omega)
          rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
          have h2 : x[i + s]? = x[i + g + s]? := by convert h1 using 2 <;> omega
          exact h2.symm
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none
              (by simp only [List.length_take, List.length_drop] at hs ⊢; omega)]
      · right
        have hlt_char : x[j + fwd]'(by omega) < x[i + fwd]'(by omega) := by
          rcases list_lt_iff_exists_diff.mp hdrop_lt with ⟨hlen, hpref⟩ |
              ⟨t, ht, hagree, a, b, ha, hb, hab⟩
          · exfalso
            have hc := congrArg (·[fwd]?) hpref
            rw [List.getElem?_drop, List.getElem?_take_of_lt (by simp; omega),
              List.getElem?_drop] at hc
            exact hfwd_max (by omega) hc.symm
          · simp only [List.getElem?_drop] at ha hb
            have ht_eq : t = fwd := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have heq := hfwd_eq t hlt'
                rw [ha, hb] at heq
                exact lt_irrefl _ (Option.some.inj heq ▸ hab)
              · have hag := hagree fwd hgt'
                rw [List.getElem?_drop, List.getElem?_drop] at hag
                exact hfwd_max (by omega) hag.symm
            subst ht_eq
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ha
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb
            subst ha; subst hb; exact hab
        have hmul_eq : x[i + fwd]? = x[r + 1 - g]? := by
          have hm1g : (m - 1) * g + g = p := by
            rw [← Nat.succ_mul, show (m - 1).succ = m by omega, Nat.mul_comm]; exact hm_eq.symm
          have hstep := hg_per.getElem?_add_mul (i := r + 1 - p - l) (m := m - 1) (by
            rw [length_extract_of_le x (by omega)]; omega)
          rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at hstep
          convert hstep using 2 <;> omega
        set t₀ := r + 1 - (i + g)
        refine ⟨t₀, by simp; omega, fun s hs => ?_, x[j + fwd]'(by omega), x[i + fwd]'(by omega),
          ?_, ?_, hlt_char⟩
        · rw [List.getElem?_drop, List.getElem?_drop]
          have h1 := hg_per.eq_shift (i + s - l) (by rw [length_extract_of_le x (by omega)]; omega)
          rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
          have h2 : x[i + s]? = x[i + g + s]? := by convert h1 using 2 <;> omega
          exact h2.symm
        · rw [List.getElem?_drop, show i + g + t₀ = j + fwd by omega,
            List.getElem?_eq_getElem (by omega)]
        · rw [List.getElem?_drop, show i + t₀ = r + 1 - g by omega, ← hmul_eq,
            List.getElem?_eq_getElem (by omega)]
    exact hmid (i + g) (by omega) (by omega) hcontra
  exact ⟨hl_le_r, hr_lt, hmin_p, h2p, hleft, hright⟩

/-- **100% run-coverage LCE bridge**: if `run` is a run of `x` and `i ∈ [run.l, run.l + run.p]`
with `j = i + run.p ≤ run.r + 1`, then forward LCE from `(i, j)` equals `run.r + 1 - j` and
backward LCE equals `i - run.l`. -/
theorem lce_eq_of_isRun {α : Type*} [DecidableEq α] {x : List α} {run : Run} (hrun : IsRun x run)
    {i : ℕ} (hil : run.l ≤ i) (hir : i + run.p ≤ run.r + 1) :
    let j := i + run.p
    List.lcpLen (x.drop i) (x.drop j) = run.r + 1 - j ∧
    List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j)) = i - run.l := by
  intro j
  have hp_pos : 0 < run.p := hrun.p_pos
  have hr_lt : run.r < x.length := hrun.r_lt_length
  have hper := hrun.isPeriod
  have hlen := hrun.length_factor
  constructor
  · apply le_antisymm
    · by_contra hgt
      have hle_j : List.lcpLen (x.drop i) (x.drop j) ≤ x.length - j := by
        have := List.lcpLen_le_length_right (x.drop i) (x.drop j); simp at this; omega
      rcases hrun.right_max with hrn | hneq
      · omega
      · obtain ⟨_, hfeq, _⟩ := fwd_lce_spec (x := x) (i := i) (j := j) (by omega) (by omega)
        have h1 := hfeq (run.r + 1 - j) (by omega)
        apply hneq
        convert h1 using 2 <;> omega
    · rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      apply List.ext_getElem?
      intro t
      by_cases ht : t < run.r + 1 - j
      · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          List.getElem?_drop, List.getElem?_drop]
        have h1 := hper.eq_shift (i - run.l + t) (by omega)
        rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
        convert h1 using 2 <;> omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · apply le_antisymm
    · by_contra hgt
      rcases hrun.left_max with hl0 | hneq
      · have := List.lcpLen_le_length_left
          (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
        rw [length_reverse_drop (by omega)] at this; omega
      · obtain ⟨_, hbeq, _⟩ := bwd_lce_spec (x := x) (i := i) (j := j) (by omega) (by omega)
        have h1 := hbeq (i - run.l) (by omega)
        apply hneq
        convert h1 using 2 <;> omega
    · rw [List.le_lcpLen_iff]
      refine ⟨by rw [length_reverse_drop (by omega)]; omega,
        by rw [length_reverse_drop (by omega)]; omega, ?_⟩
      apply List.ext_getElem?
      intro t
      by_cases ht : t < i - run.l
      · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          getElem?_reverse_drop (by omega) (by omega),
          getElem?_reverse_drop (by omega) (by omega)]
        have h1 := hper.eq_shift (i - 1 - t - run.l) (by omega)
        rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
        convert h1 using 2 <;> omega
      · rw [List.getElem?_eq_none (by rw [List.length_take, length_reverse_drop (by omega)]; omega),
          List.getElem?_eq_none (by rw [List.length_take, length_reverse_drop (by omega)]; omega)]

/-! ## Dual-Alphabet Order Isomorphism (`a ↦ K - a` on `{1, …, K - 1}`) -/

/-- Order-reversing integer complement `x.map (K - ·)` for strings over `{1, …, K - 1}`. -/
@[expose] def dualList (K : ℕ) (x : List ℕ) : List ℕ :=
  x.map (K - ·)

/-- Length of `dualList K x` equals `x.length`. -/
theorem length_dualList (K : ℕ) (x : List ℕ) : (dualList K x).length = x.length :=
  List.length_map _

/-- Entry `i` of `dualList K x` equals `K - x[i]`. -/
theorem getElem_dualList (K : ℕ) (x : List ℕ) {i : ℕ} (hi : i < (dualList K x).length) :
    (dualList K x)[i] = K - x[i]'(by rwa [length_dualList] at hi) := by
  simp [dualList]

/-- Suffix comparison on `dualList K x` matches `OrderDual` suffix comparison on `x`. -/
theorem dualList_drop_lt_iff {K : ℕ} {x : List ℕ}
    (hx : ∀ a ∈ x, 1 ≤ a ∧ a < K) {i j : ℕ} :
    (dualList K x).drop j < (dualList K x).drop i ↔
      (x.map OrderDual.toDual).drop j < (x.map OrderDual.toDual).drop i := by
  have hiff : ∀ u v : List ℕ,
      (∀ a ∈ u, a < K) → (∀ b ∈ v, b < K) →
      (u.map (K - ·) < v.map (K - ·) ↔ u.map OrderDual.toDual < v.map OrderDual.toDual) := by
    intro u v hu hv
    rw [list_lt_iff_exists_diff, list_lt_iff_exists_diff]
    constructor
    · rintro (⟨hlen, hpref⟩ | ⟨t, ht, hagree, a, b, ha, hb, hab⟩)
      · left
        refine ⟨by simpa using hlen, ?_⟩
        apply List.ext_getElem?
        intro s
        by_cases hs : s < u.length
        · have hc := congrArg (·[s]?) hpref
          rw [List.getElem?_map, List.getElem?_take_of_lt (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simp at hlen; omega)] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          have hau : u[s] < K := hu _ (List.getElem_mem _)
          have hbv : v[s]'(by simp at hlen; omega) < K := hv _ (List.getElem_mem _)
          rw [List.getElem?_map, List.getElem?_take_of_lt (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simp at hlen; omega)]
          simp only [Option.map_some, Option.some.injEq]
          congr 1; omega
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · right
        simp only [List.length_map] at ht
        rw [List.getElem?_map, Option.map_eq_some_iff] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        have ht_u : t < u.length := by omega
        have ht_v : t < v.length := by omega
        have ha'_lt : a' < K := hu _ (List.mem_of_getElem? ha')
        have hb'_lt : b' < K := hv _ (List.mem_of_getElem? hb')
        refine ⟨t, by simp; omega, fun s hs => ?_, OrderDual.toDual a', OrderDual.toDual b',
          by rw [List.getElem?_map, ha']; rfl, by rw [List.getElem?_map, hb']; rfl,
          OrderDual.toDual_lt_toDual.mpr (by omega)⟩
        have hag := hagree s hs
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at hag
        simp only [Option.map_some, Option.some.injEq] at hag
        have hus : u[s]'(by omega) < K := hu _ (List.getElem_mem _)
        have hvs : v[s]'(by omega) < K := hv _ (List.getElem_mem _)
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        congr 1; omega
    · rintro (⟨hlen, hpref⟩ | ⟨t, ht, hagree, a, b, ha, hb, hab⟩)
      · left
        refine ⟨by simpa using hlen, ?_⟩
        apply List.ext_getElem?
        intro s
        by_cases hs : s < u.length
        · have hc := congrArg (·[s]?) hpref
          rw [List.getElem?_map, List.getElem?_take_of_lt (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simp at hlen; omega)] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          have heq : u[s] = v[s]'(by simp at hlen; omega) := OrderDual.toDual_inj.mp hc
          rw [List.getElem?_map, List.getElem?_take_of_lt (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simp at hlen; omega)]
          simp only [Option.map_some, heq]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · right
        simp only [List.length_map] at ht
        rw [List.getElem?_map, Option.map_eq_some_iff] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        have ha'_lt : a' < K := hu _ (List.mem_of_getElem? ha')
        have hb'_lt : b' < K := hv _ (List.mem_of_getElem? hb')
        have hlt_ab : b' < a' := OrderDual.toDual_lt_toDual.mp hab
        refine ⟨t, by simp; omega, fun s hs => ?_, K - a', K - b',
          by rw [List.getElem?_map, ha']; rfl, by rw [List.getElem?_map, hb']; rfl, by omega⟩
        have hag := hagree s hs
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at hag
        simp only [Option.map_some, Option.some.injEq] at hag
        have heq : u[s]'(by omega) = v[s]'(by omega) := OrderDual.toDual_inj.mp hag
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, heq]
  unfold dualList
  rw [← List.map_drop, ← List.map_drop, ← List.map_drop, ← List.map_drop]
  exact hiff (x.drop j) (x.drop i)
    (fun a ha => (hx a (List.mem_of_mem_drop ha)).2)
    (fun b hb => (hx b (List.mem_of_mem_drop hb)).2)

/-- `nsvLt (dualList K x) i = nsvGt x i` whenever every symbol of `x` satisfies `1 ≤ a < K`. -/
theorem nsvLt_dualList_eq_nsvGt {K : ℕ} {x : List ℕ} (hx : ∀ a ∈ x, 1 ≤ a ∧ a < K) (i : ℕ) :
    nsvLt (dualList K x) i = nsvGt x i := by
  rw [nsvGt_eq_nsvLt_toDual]
  by_cases hi : i < x.length
  · have hgt : i < nsvLt (x.map OrderDual.toDual) i := nsvLt_gt (by simpa using hi)
    have hle : nsvLt (x.map OrderDual.toDual) i ≤ x.length := by
      simpa using nsvLt_le_length (x.map OrderDual.toDual) i
    rw [nsvLt_eq_iff hgt (by simpa [dualList] using hle)]
    have hspec := (nsvLt_eq_iff hgt (by simpa using hle)).mp rfl
    refine ⟨?_, fun t hit htj hlt => hspec.2 t hit htj ((dualList_drop_lt_iff hx).mp hlt)⟩
    rcases hspec.1 with heq | hlt
    · exact Or.inl (by simpa [dualList] using heq)
    · exact Or.inr ((dualList_drop_lt_iff hx).mpr hlt)
  · rw [nsvLt_eq_length_of_le (by simp [dualList]; omega),
      nsvLt_eq_length_of_le (by simp; omega)]
    simp [dualList]

/-- Runs of `x` and `dualList K x` coincide whenever every symbol of `x` lies in `{1, …, K - 1}`. -/
theorem isRun_dualList_iff {K : ℕ} {x : List ℕ} (hx : ∀ a ∈ x, 1 ≤ a ∧ a < K) {run : Run} :
    IsRun (dualList K x) run ↔ IsRun x run := by
  have hchar_iff : ∀ a b, a < x.length → b < x.length →
      ((dualList K x)[a]? = (dualList K x)[b]? ↔ x[a]? = x[b]?) := by
    intro a b ha hb
    rw [dualList, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb]
    simp only [Option.map_some, Option.some.injEq]
    have hxa := (hx _ (List.getElem_mem ha)).2
    have hxb := (hx _ (List.getElem_mem hb)).2
    omega
  have hper_iff : ∀ a b q, b ≤ x.length →
      (IsPeriod ((dualList K x).extract a b) q ↔ IsPeriod (x.extract a b) q) := by
    intro a b q hb
    constructor <;> intro h <;> refine ⟨h.pos, fun t ht => ?_⟩
    · rw [length_extract_of_le x hb] at ht
      have h1 := h.eq_shift t
        (by rw [length_extract_of_le (dualList K x) (by simp [dualList]; omega)]; omega)
      rw [List.getElem?_extract (dualList K x) (by omega),
        List.getElem?_extract (dualList K x) (by omega)] at h1
      rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)]
      exact (hchar_iff (a + t) (a + (t + q)) (by omega) (by omega)).mp h1
    · rw [length_extract_of_le (dualList K x) (by simp [dualList]; omega)] at ht
      have h1 := h.eq_shift t (by rw [length_extract_of_le x hb]; omega)
      rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
      rw [List.getElem?_extract (dualList K x) (by omega),
        List.getElem?_extract (dualList K x) (by omega)]
      exact (hchar_iff (a + t) (a + (t + q)) (by omega) (by omega)).mpr h1
  have hmin : ∀ a b, b ≤ x.length →
      minPeriod ((dualList K x).extract a b) = minPeriod (x.extract a b) := by
    intro a b hb
    rw [minPeriod_eq_iff]
    exact ⟨(hper_iff a b _ hb).mpr (isPeriod_minPeriod _),
      fun q hq hqp => Nat.not_lt_of_ge (minPeriod_le ((hper_iff a b q hb).mp hqp)) hq⟩
  constructor <;> intro h
  · have hr_lt : run.r < x.length := by simpa [dualList] using h.r_lt_length
    have hl_le : run.l ≤ run.r := h.l_le_r
    have hp_pos : 0 < run.p := h.p_pos
    have h2p : 2 * run.p ≤ run.r - run.l + 1 := h.two_mul_p_le
    refine ⟨hl_le, hr_lt, by rw [← hmin _ _ (by omega)]; exact h.p_eq_minPeriod, h2p, ?_, ?_⟩
    · rcases h.left_max with h0 | hneq
      · exact Or.inl h0
      · right; intro heq; exact hneq ((hchar_iff _ _ (by omega) (by omega)).mpr heq)
    · by_cases hr1 : run.r + 1 = x.length
      · exact Or.inl hr1
      · have hr1_lt : run.r + 1 < x.length := by omega
        rcases h.right_max with hn | hneq
        · simp [dualList] at hn; omega
        · right; intro heq; exact hneq ((hchar_iff _ _ (by omega) hr1_lt).mpr heq)
  · have hr_lt : run.r < x.length := h.r_lt_length
    have hl_le : run.l ≤ run.r := h.l_le_r
    have hp_pos : 0 < run.p := h.p_pos
    have h2p : 2 * run.p ≤ run.r - run.l + 1 := h.two_mul_p_le
    refine ⟨hl_le, by simpa [dualList] using hr_lt,
      by rw [hmin _ _ (by omega)]; exact h.p_eq_minPeriod, h2p, ?_, ?_⟩
    · rcases h.left_max with h0 | hneq
      · exact Or.inl h0
      · right; intro heq; exact hneq ((hchar_iff _ _ (by omega) (by omega)).mp heq)
    · by_cases hr1 : run.r + 1 = x.length
      · exact Or.inl (by simpa [dualList] using hr1)
      · have hr1_lt : run.r + 1 < x.length := by omega
        rcases h.right_max with hn | hneq
        · omega
        · right; intro heq; exact hneq ((hchar_iff _ _ (by omega) hr1_lt).mp heq)

/-- **Bannai et al. zero-false-positives theorem (`>` order / `dualList`)**: extending
`(i, nsvGt x i)` via forward and backward LCE yields a genuine run of `x` whenever
`2 * (j - i) ≤ r - l + 1`. -/
theorem isRun_of_nsvGt {K : ℕ} {x : List ℕ} (hx : ∀ a ∈ x, 1 ≤ a ∧ a < K) {i : ℕ}
    (hi : i < x.length) (hj : nsvGt x i < x.length) :
    let j := nsvGt x i
    let p := j - i
    let fwd := List.lcpLen (x.drop i) (x.drop j)
    let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
    let l := i - bwd
    let r := j + fwd - 1
    2 * p ≤ r - l + 1 → IsRun x ⟨l, r, p⟩ := by
  intro j p fwd bwd l r h2p
  have hj_dual : nsvLt (dualList K x) i = j := nsvLt_dualList_eq_nsvGt hx i
  have hlcp_map : ∀ u v : List ℕ, (∀ a ∈ u, a < K) → (∀ b ∈ v, b < K) →
      List.lcpLen (u.map (K - ·)) (v.map (K - ·)) = List.lcpLen u v := by
    intro u v hu hv
    have htake : ∀ t, t ≤ u.length → t ≤ v.length →
        ((u.map (K - ·)).take t = (v.map (K - ·)).take t ↔ u.take t = v.take t) := by
      intro t htu htv
      constructor <;> intro heq <;> apply List.ext_getElem? <;> intro s
      · by_cases hs : s < t
        · have hc := congrArg (·[s]?) heq
          rw [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs,
            List.getElem?_map, List.getElem?_map,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          have hus : u[s]'(by omega) < K := hu _ (List.getElem_mem _)
          have hvs : v[s]'(by omega) < K := hv _ (List.getElem_mem _)
          rw [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          congr 1; omega
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · rw [← List.map_take, ← List.map_take, heq]
    apply le_antisymm
    · set t := List.lcpLen (u.map (K - ·)) (v.map (K - ·))
      have htu : t ≤ u.length := by
        have := List.lcpLen_le_length_left (u.map (K - ·)) (v.map (K - ·)); simpa using this
      have htv : t ≤ v.length := by
        have := List.lcpLen_le_length_right (u.map (K - ·)) (v.map (K - ·)); simpa using this
      rw [List.le_lcpLen_iff]
      exact ⟨htu, htv, (htake t htu htv).mp (List.le_lcpLen_iff.mp (le_refl t)).2.2⟩
    · set t := List.lcpLen u v
      have htu : t ≤ u.length := List.lcpLen_le_length_left u v
      have htv : t ≤ v.length := List.lcpLen_le_length_right u v
      rw [List.le_lcpLen_iff]
      exact ⟨by simpa using htu, by simpa using htv,
        (htake t htu htv).mpr (List.le_lcpLen_iff.mp (le_refl t)).2.2⟩
  have hfwd_eq : List.lcpLen ((dualList K x).drop i) ((dualList K x).drop j) = fwd := by
    unfold dualList
    rw [← List.map_drop, ← List.map_drop]
    exact hlcp_map _ _ (fun a ha => (hx a (List.mem_of_mem_drop ha)).2)
      (fun b hb => (hx b (List.mem_of_mem_drop hb)).2)
  have hbwd_eq : List.lcpLen ((dualList K x).reverse.drop ((dualList K x).length - i))
      ((dualList K x).reverse.drop ((dualList K x).length - j)) = bwd := by
    unfold dualList
    rw [List.length_map, ← List.map_reverse, ← List.map_drop, ← List.map_drop]
    exact hlcp_map _ _
      (fun a ha => (hx a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).2)
      (fun b hb => (hx b (List.mem_reverse.mp (List.mem_of_mem_drop hb))).2)
  have hrun_dual := isRun_of_nsvLt (x := dualList K x) (i := i)
    (by simpa [dualList] using hi) (by rw [hj_dual]; simpa [dualList] using hj)
  dsimp only at hrun_dual
  rw [hj_dual, hfwd_eq, hbwd_eq] at hrun_dual
  exact (isRun_dualList_iff hx).mp (hrun_dual h2p)

/-! ## LCE-via-RMQ and NSV-via-ISA Bridges -/

/-- LCE of two distinct suffixes `i ≠ j` equals the LCP-array value at any RMQ minimizer
`k` of `lcpArray T sa` over the interval `[min (rank i) (rank j) + 1, max (rank i) (rank j)]`. -/
theorem lcpLen_drop_eq_lcpArray_rmq {T sa : List ℕ} (hsa : IsSuffixArray T sa)
    {ri rj k : ℕ} (hri : ri < sa.length) (hrj : rj < sa.length) (hlt : ri < rj)
    (hk1 : ri ≤ k) (hk2 : k < rj)
    (hmin : ∀ u, ri ≤ u → ∀ (hu : u < rj),
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; omega) ≤
        (lcpArray T sa)[u + 1]'(by rw [length_lcpArray]; omega)) :
    List.lcpLen (T.drop sa[ri]) (T.drop sa[rj]) =
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; omega) := by
  apply le_antisymm
  · exact lcpLen_le_getElem_lcpArray hsa hk1 hk2 hrj
  · exact le_lcpLen_of_forall_le_lcpArray hlt hrj (fun u hu1 hu2 => hmin u hu1 hu2)

/-- Comparing suffixes `x.drop j < x.drop i` is equivalent to comparing their inverse suffix-array
ranks `rank j < rank i`. -/
theorem drop_lt_iff_rank_lt {x sa : List ℕ} (hsa : IsSuffixArray x sa)
    {i j ri rj : ℕ} (hri : ri < sa.length) (hrj : rj < sa.length)
    (hsi : sa[ri] = i) (hsj : sa[rj] = j) :
    x.drop j < x.drop i ↔ rj < ri := by
  constructor
  · intro hlt
    rcases lt_trichotomy rj ri with h | rfl | h
    · exact h
    · rw [← hsi, hsj] at hlt; exact False.elim (lt_irrefl _ hlt)
    · have := hsa.drop_lt_drop h hrj
      rw [hsi, hsj] at this
      exact False.elim (lt_asymm hlt this)
  · intro hlt
    have := hsa.drop_lt_drop hlt hri
    rwa [hsi, hsj] at this

/-- **Interior NSV root theorem**: every run `run` of `x` has a position `i` with `run.l ≤ i`,
`i + run.p ≤ run.r + 1`, and `i + run.p < x.length` such that either `nsvLt x i = i + run.p` or
`nsvGt x i = i + run.p`. -/
theorem exists_nsv_root_lt_length_of_isRun {α : Type*} [LinearOrder α] {x : List α} {run : Run}
    (hrun : IsRun x run) :
    ∃ i, run.l ≤ i ∧ i + run.p ≤ run.r + 1 ∧ i + run.p < x.length ∧
      (nsvLt x i = i + run.p ∨ nsvGt x i = i + run.p) := by
  have hp_pos : 0 < run.p := hrun.p_pos
  have h2p : 2 * run.p ≤ run.r - run.l + 1 := hrun.two_mul_p_le
  have hr_lt : run.r < x.length := hrun.r_lt_length
  by_cases hrn : run.r + 1 = x.length
  · obtain ⟨i, hil, hi_hi, _, hnsv, _⟩ := exists_lyndon_root_lt hrun
      (fun _ _ _ hb => by rw [hrn, List.getElem?_eq_none (le_refl _)] at hb; cases hb)
    by_cases hlt : i + run.p < x.length
    · exact ⟨i, by omega, by omega, hlt, Or.inl hnsv⟩
    · have hi_eq : i = run.l + run.p := by omega
      refine ⟨run.l, le_rfl, by omega, by omega, Or.inl ?_⟩
      rw [nsvLt_eq_iff (by omega) (by omega)]
      refine ⟨Or.inr ?_, fun t ht1 ht2 hlt_t => ?_⟩
      · rw [list_lt_iff_exists_diff]
        left
        refine ⟨by simp; omega, ?_⟩
        apply List.ext_getElem?
        intro s
        by_cases hs : s < (x.drop (run.l + run.p)).length
        · simp only [List.length_drop] at hs
          rw [List.getElem?_drop, List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop]
          exact hrun.getElem?_eq_of_mod_eq (by omega) (by omega) (by omega) (by omega)
            (by rw [show run.l + run.p + s = (run.l + s) + run.p by omega, Nat.add_mod_right])
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none
              (by simp only [List.length_take, List.length_drop] at hs ⊢; omega)]
      · have hnsv_spec := (nsvLt_eq_iff (x := x) (i := i) (j := x.length)
          (by omega) le_rfl).mp (by omega)
        have hnot_u : ¬ (x.drop (t + run.p) < x.drop i) :=
          hnsv_spec.2 (t + run.p) (by omega) (by omega)
        have hne_u : x.drop i ≠ x.drop (t + run.p) := fun heq => by
          have := congrArg List.length heq; simp at this; omega
        have hi_lt_u : x.drop i < x.drop (t + run.p) :=
          lt_of_le_of_ne (not_lt.mp hnot_u) hne_u
        rcases list_lt_iff_exists_diff.mp hi_lt_u with ⟨hlen, _⟩ |
            ⟨s, hs, hagree, a, b, ha, hb, hab⟩
        · simp at hlen; omega
        · have hs_lt : s < x.length - (t + run.p) := by simp at hs; omega
          have hlt_rev : x.drop run.l < x.drop t := by
            rw [list_lt_iff_exists_diff]
            right
            refine ⟨s, by simp; omega, fun q hq => ?_, a, b, ?_, ?_, hab⟩
            · have hag := hagree q hq
              rw [List.getElem?_drop, List.getElem?_drop] at hag ⊢
              have e1 : x[run.l + q]? = x[i + q]? :=
                hrun.getElem?_eq_of_mod_eq (by omega) (by omega) (by omega) (by omega)
                  (by rw [show i + q = (run.l + q) + run.p by omega, Nat.add_mod_right])
              have e2 : x[t + q]? = x[t + run.p + q]? :=
                hrun.getElem?_eq_of_mod_eq (by omega) (by omega) (by omega) (by omega)
                  (by rw [show t + run.p + q = (t + q) + run.p by omega, Nat.add_mod_right])
              exact e1.trans (hag.trans e2.symm)
            · rw [List.getElem?_drop] at ha ⊢
              exact (hrun.getElem?_eq_of_mod_eq (by omega) (by omega) (by omega) (by omega)
                (by rw [show i + s = (run.l + s) + run.p by omega, Nat.add_mod_right])).trans ha
            · rw [List.getElem?_drop] at hb ⊢
              exact (hrun.getElem?_eq_of_mod_eq (by omega) (by omega) (by omega) (by omega)
                (by rw [show t + run.p + s = (t + s) + run.p by omega, Nat.add_mod_right])).trans hb
          exact lt_asymm hlt_t hlt_rev
  · obtain ⟨i, hil, hi_hi, _, hcases⟩ := exists_lyndon_root_of_isRun hrun
    refine ⟨i, by omega, by omega, by omega, ?_⟩
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

end Papers.arxiv_1810_02099
