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

public import Papers.arxiv_1810_02099.WordRAM.RMQTables
public import Papers.arxiv_1810_02099.WordRAM.DC3Up

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Strict Linear-Time Word-RAM Interval Painting (`DSUPaint`)

Implements deterministic worst-case `O(n)` Word-RAM interval minimum painting on `[0, n)` for
`cnt ≤ 2 * n` intervals `(l_j, r_j, v_j)` processed in nondecreasing order of `v_j`:

1. Partition `[0, n)` into `M = rmqNumBlocks n` micro-blocks of size `b = rmqBlockSize n`, each
   storing a `b`-bit bitmask `micro[blk]` of unpainted positions (`1` = unpainted).
2. Precompute `pow2[0..b]` and `nextBit[mask * b + off]` (`mask < 2 ^ b`, `off < b`) in
   `O(2 ^ b * b) = O(n)` time (`rmqNumSigs_mul_sq_le`).
3. Maintain a union-by-rank, path-halving DSU on `M + 1` macro-blocks (`0..M`) tracking the
   rightmost block `rm[root]` of each merged full-block run.
4. Potential `Φ = ∑ u < M + 1, (K - rank[parent[u]])` (`K = rmqLevels n`, `Φ₀ ≤ 25 * n + 2`)
   strictly decreases by `≥ 1` on every non-final path-halving step and never increases on unions,
   yielding strict deterministic `O(n)` total memory cost and control work across all `cnt ≤ 2 * n`
   intervals.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Bitmask Helpers and `nextBitVal` -/

/-- Smallest bit index `r ∈ [off, b)` set in `mask` (`(mask / 2 ^ r) % 2 = 1`), or `b` if none. -/
noncomputable def nextBitVal (b mask off : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1 then Nat.find h else b

/-- `nextBitVal b mask off ≤ b`. -/
theorem nextBitVal_le (b mask off : ℕ) : nextBitVal b mask off ≤ b := by
  classical
  unfold nextBitVal; split_ifs with h
  · exact le_of_lt (Nat.find_spec h).2.1
  · exact le_rfl

/-- If `nextBitVal b mask off < b`, it is the smallest set bit at or above `off`. -/
theorem nextBitVal_lt_spec {b mask off : ℕ} (hlt : nextBitVal b mask off < b) :
    off ≤ nextBitVal b mask off ∧
    (mask / 2 ^ nextBitVal b mask off) % 2 = 1 ∧
    ∀ t, off ≤ t → t < nextBitVal b mask off → (mask / 2 ^ t) % 2 = 0 := by
  classical
  unfold nextBitVal at hlt ⊢
  split_ifs at hlt ⊢ with h
  · have hs := Nat.find_spec h
    refine ⟨hs.1, hs.2.2, fun t ht1 ht2 => ?_⟩
    have hne := Nat.find_min h ht2
    have hlt2 : (mask / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_contra hnz
    exact hne ⟨ht1, by omega, by omega⟩
  · omega

/-- If `nextBitVal b mask off = b`, no bit in `[off, b)` is set in `mask`. -/
theorem nextBitVal_eq_b_spec {b mask off : ℕ} (heq : nextBitVal b mask off = b) :
    ∀ t, off ≤ t → t < b → (mask / 2 ^ t) % 2 = 0 := by
  classical
  unfold nextBitVal at heq
  split_ifs at heq with h
  · exfalso; have := (Nat.find_spec h).2.1; omega
  · intro t ht1 ht2
    have hlt2 : (mask / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_contra hnz
    exact h ⟨t, ht1, ht2, by omega⟩

/-- Recurrence for `nextBitVal` scanning `off` downward from `b - 1` to `0`. -/
theorem nextBitVal_rec {b mask off : ℕ} (hoff : off < b) :
    nextBitVal b mask off =
      if (mask / 2 ^ off) % 2 = 1 then off
      else if off + 1 = b then b
      else nextBitVal b mask (off + 1) := by
  classical
  by_cases hbit : (mask / 2 ^ off) % 2 = 1
  · rw [ite_eq_left hbit]
    unfold nextBitVal
    have hex : ∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1 := ⟨off, le_rfl, hoff, hbit⟩
    rw [dite_eq_left hex]
    exact le_antisymm (Nat.find_min' hex ⟨le_rfl, hoff, hbit⟩) (Nat.find_spec hex).1
  · rw [ite_eq_right hbit]
    by_cases hend : off + 1 = b
    · rw [ite_eq_left hend]
      unfold nextBitVal
      have hno : ¬ ∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1 := by
        rintro ⟨r, hr1, hr2, hr3⟩
        have : r = off := by omega
        subst this; exact hbit hr3
      rw [dite_eq_right hno]
    · rw [ite_eq_right hend]
      unfold nextBitVal
      have hiff : (∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1) ↔
          (∃ r, off + 1 ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1) := by
        constructor
        · rintro ⟨r, hr1, hr2, hr3⟩
          have hne : r ≠ off := fun heq => by subst heq; exact hbit hr3
          exact ⟨r, by omega, hr2, hr3⟩
        · rintro ⟨r, hr1, hr2, hr3⟩; exact ⟨r, by omega, hr2, hr3⟩
      by_cases hex1 : ∃ r, off + 1 ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1
      · have hex0 : ∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1 := hiff.mpr hex1
        rw [dite_eq_left hex0, dite_eq_left hex1]
        apply le_antisymm
        · obtain ⟨hr1, hr2, hr3⟩ := Nat.find_spec hex1
          exact Nat.find_min' hex0 ⟨by omega, hr2, hr3⟩
        · obtain ⟨hr1, hr2, hr3⟩ := Nat.find_spec hex0
          have hne : Nat.find hex0 ≠ off := fun heq => by rw [heq] at hr3; exact hbit hr3
          exact Nat.find_min' hex1 ⟨by omega, hr2, hr3⟩
      · have hno0 : ¬ ∃ r, off ≤ r ∧ r < b ∧ (mask / 2 ^ r) % 2 = 1 := mt hiff.mp hex1
        rw [dite_eq_right hno0, dite_eq_right hex1]

/-- All bits `< b` of `2 ^ b - 1` are `1`. -/
theorem bit_two_pow_sub_one {b r : ℕ} (hr : r < b) :
    ((2 ^ b - 1) / 2 ^ r) % 2 = 1 := by
  have h1 : 2 ^ r ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (le_of_lt hr)
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdiv : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hr)]
  have hge2 : 2 ≤ 2 ^ (b - r) := by
    have : 2 ^ 1 ≤ 2 ^ (b - r) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hq : (2 ^ b - 1) / 2 ^ r = 2 ^ (b - r) - 1 := by
    have hmul : 2 ^ b - 1 = 2 ^ r * (2 ^ (b - r) - 1) + (2 ^ r - 1) := by
      rw [hdiv, Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 ^ r ≤ 2 ^ r * 2 ^ (b - r) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hmul, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hq]
  have heven : 2 ∣ 2 ^ (b - r) := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := heven
  have hk1 : 1 ≤ k := by omega
  omega

/-- A number `< 2 ^ b` is zero iff all its bits `< b` are `0`. -/
theorem eq_zero_of_bits_zero {b mask : ℕ} (hmask : mask < 2 ^ b)
    (hbits : ∀ r < b, (mask / 2 ^ r) % 2 = 0) : mask = 0 := by
  induction b generalizing mask with
  | zero => simp only [Nat.pow_zero, Nat.lt_one_iff] at hmask; exact hmask
  | succ b ih =>
    have h0 : mask % 2 = 0 := by simpa using hbits 0 (Nat.succ_pos b)
    have hdiv : mask / 2 = 0 := by
      apply ih (by rw [Nat.pow_succ] at hmask; omega)
      intro r hr
      have h := hbits (r + 1) (Nat.succ_lt_succ hr)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h
      exact h
    omega

/-- Clearing a set bit `r < b` in `mask < 2 ^ b` by subtracting `2 ^ r`. -/
theorem bit_sub_two_pow {b mask r : ℕ} (hmask : mask < 2 ^ b) (_hr : r < b)
    (hset : (mask / 2 ^ r) % 2 = 1) :
    2 ^ r ≤ mask ∧ mask - 2 ^ r < 2 ^ b ∧
    ((mask - 2 ^ r) / 2 ^ r) % 2 = 0 ∧
    ∀ t, t ≠ r → ((mask - 2 ^ r) / 2 ^ t) % 2 = (mask / 2 ^ t) % 2 := by
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hle : 2 ^ r ≤ mask := by
    by_contra hlt
    have : mask / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
    omega
  refine ⟨hle, by omega, ?_, fun t htr => ?_⟩
  · have hq : mask / 2 ^ r = (mask - 2 ^ r) / 2 ^ r + 1 := by
      have h2 := Nat.add_div_right (mask - 2 ^ r) hpos_r
      rwa [Nat.sub_add_cancel hle] at h2
    omega
  · have hpos_t : 0 < 2 ^ t := Nat.two_pow_pos t
    rcases lt_or_gt_of_ne htr with hlt | hgt
    · -- `t < r`: `2 ^ t ∣ 2 ^ r` and in fact `2 ^ (t + 1) ∣ 2 ^ r`
      have hdvd : 2 * 2 ^ t ∣ 2 ^ r := by
        refine ⟨2 ^ (r - t - 1), ?_⟩
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
        congr 1; omega
      obtain ⟨k, hk⟩ := hdvd
      have hsub : mask = (mask - 2 ^ r) + 2 ^ t * (2 * k) := by
        have h1 := Nat.sub_add_cancel hle
        conv_lhs => rw [← h1]
        rw [hk, Nat.mul_comm 2 (2 ^ t), Nat.mul_assoc]
      have hq : mask / 2 ^ t = (mask - 2 ^ r) / 2 ^ t + 2 * k := by
        conv_lhs => rw [hsub]
        rw [Nat.add_mul_div_left _ _ hpos_t]
      omega
    · -- `r < t`: `mask % 2 ^ t ≥ 2 ^ r` (because bit `r` is set!)
      have hdiv_r : mask / 2 ^ r = (mask / 2 ^ t) * 2 ^ (t - r) + (mask % 2 ^ t) / 2 ^ r := by
        have hdecomp : mask = 2 ^ t * (mask / 2 ^ t) + mask % 2 ^ t := (Nat.div_add_mod mask _).symm
        have hpow : 2 ^ t = 2 ^ r * 2 ^ (t - r) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        conv_lhs => rw [hdecomp]
        rw [show 2 ^ t * (mask / 2 ^ t) = 2 ^ r * (2 ^ (t - r) * (mask / 2 ^ t)) by
          rw [hpow, Nat.mul_assoc], Nat.mul_add_div hpos_r, Nat.mul_comm]
      have heven : 2 ∣ 2 ^ (t - r) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := heven
      have hmod_odd : ((mask % 2 ^ t) / 2 ^ r) % 2 = 1 := by
        rw [hdiv_r, hc] at hset
        have : ((mask / 2 ^ t) * (2 * c) + (mask % 2 ^ t) / 2 ^ r) % 2 =
            ((mask % 2 ^ t) / 2 ^ r) % 2 := by
          have he : (mask / 2 ^ t) * (2 * c) = 2 * ((mask / 2 ^ t) * c) := by ring
          rw [he]; omega
        omega
      have hrem_ge : 2 ^ r ≤ mask % 2 ^ t := by
        by_contra hlt'
        have : (mask % 2 ^ t) / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hq : (mask - 2 ^ r) / 2 ^ t = mask / 2 ^ t := by
        have h1 : mask - 2 ^ r = 2 ^ t * (mask / 2 ^ t) + (mask % 2 ^ t - 2 ^ r) := by
          have := Nat.div_add_mod mask (2 ^ t); omega
        have hlt_rem : mask % 2 ^ t - 2 ^ r < 2 ^ t := by
          have := Nat.mod_lt mask hpos_t; omega
        rw [h1, Nat.mul_add_div hpos_t, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
      rw [hq]

/-- `2 ^ rmqBlockSize n * rmqBlockSize n ≤ n + 4` for `1 ≤ n`. -/
theorem two_pow_blk_mul_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ rmqBlockSize n * rmqBlockSize n ≤ n + 4 := by
  have hS := rmqNumSigs_mul_sq_le hn
  have hb : 1 ≤ rmqBlockSize n := rmqBlockSize_pos n
  have h1 : 2 ^ rmqBlockSize n ≤ rmqNumSigs n := two_pow_rmqBlockSize_le_rmqNumSigs n
  have h2 : rmqBlockSize n ≤ rmqBlockSize n * rmqBlockSize n := Nat.le_mul_of_pos_right _ hb
  exact le_trans (Nat.mul_le_mul h1 h2) hS

/-! ## Macro-Block DSU Mathematical Invariant and Potential -/

/-- Iterative parent pointer chasing for `fuel` steps. -/
def chasePar (par : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | fuel + 1, u => chasePar par fuel (par u)

private theorem chasePar_of_fixed {par : ℕ → ℕ} {r : ℕ} (hr : par r = r) :
    ∀ fuel, chasePar par fuel r = r := by
  intro fuel; induction fuel with
  | zero => rfl
  | succ fuel ih => simp [chasePar, hr, ih]

private theorem chasePar_fixed_of_rank_lt {M K : ℕ} {par rk : ℕ → ℕ}
    (hpar : ∀ u ≤ M, par u ≤ M)
    (hrk_inc : ∀ u ≤ M, par u ≠ u → rk u < rk (par u))
    (hrk_le : ∀ u ≤ M, rk u ≤ K) :
    ∀ fuel u, u ≤ M → K - rk u ≤ fuel →
      chasePar par fuel u ≤ M ∧ par (chasePar par fuel u) = chasePar par fuel u := by
  intro fuel; induction fuel with
  | zero =>
    intro u hu hle
    have hfix : par u = u := by
      by_contra hne
      have := hrk_inc u hu hne
      have := hrk_le (par u) (hpar u hu)
      omega
    exact ⟨hu, hfix⟩
  | succ fuel ih =>
    intro u hu hle
    by_cases hfix : par u = u
    · rw [chasePar_of_fixed hfix]; exact ⟨hu, hfix⟩
    · have hinc := hrk_inc u hu hfix
      simp only [chasePar]
      exact ih (par u) (hpar u hu) (by omega)

private theorem chasePar_eq_of_ge {M K : ℕ} {par rk : ℕ → ℕ}
    (hpar : ∀ u ≤ M, par u ≤ M)
    (hrk_inc : ∀ u ≤ M, par u ≠ u → rk u < rk (par u))
    (hrk_le : ∀ u ≤ M, rk u ≤ K)
    {u fuel₁ fuel₂ : ℕ} (hu : u ≤ M) (h1 : K - rk u ≤ fuel₁) (h2 : K - rk u ≤ fuel₂) :
    chasePar par fuel₁ u = chasePar par fuel₂ u := by
  induction fuel₁ generalizing fuel₂ u with
  | zero =>
    have hfix := (chasePar_fixed_of_rank_lt hpar hrk_inc hrk_le 0 u hu h1).2
    simpa [chasePar] using (chasePar_of_fixed hfix fuel₂).symm
  | succ f1 ih =>
    cases fuel₂ with
    | zero =>
      have hfix := (chasePar_fixed_of_rank_lt hpar hrk_inc hrk_le 0 u hu h2).2
      simpa [chasePar] using chasePar_of_fixed hfix (f1 + 1)
    | succ f2 =>
      by_cases hfix : par u = u
      · simp [chasePar, hfix, chasePar_of_fixed hfix]
      · have hinc := hrk_inc u hu hfix
        simp only [chasePar]
        exact ih (hpar u hu) (by omega) (by omega)

/-- Canonical DSU root of `u` (valid whenever `rk ≤ K`). -/
def dsuRoot (par : ℕ → ℕ) (K u : ℕ) : ℕ :=
  chasePar par (K + 1) u

/-- Path-halving potential `Φ = ∑ u ∈ Finset.range (M + 1), (K - rk (par u))`. -/
def dsuPot (M K : ℕ) (par rk : ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range (M + 1), (K - rk (par u))

/-- Initial DSU potential when `par j = j` and `rk j = 0` for all `j ≤ M`. -/
theorem dsuPot_init {M K : ℕ} {par rk : ℕ → ℕ}
    (hpar : ∀ j ≤ M, par j = j) (hrk : ∀ j ≤ M, rk j = 0) :
    dsuPot M K par rk = (M + 1) * K := by
  unfold dsuPot
  have hsum : ∑ u ∈ Finset.range (M + 1), (K - rk (par u)) =
      ∑ _u ∈ Finset.range (M + 1), K := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huM : u ≤ M := by have := Finset.mem_range.mp hu; omega
    rw [hpar u huM, hrk u huM]; omega
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Full structural and semantic DSU invariant on macro-blocks `0..M`. -/
structure DSUInv (M K : ℕ) (micro par rk rm : ℕ → ℕ) : Prop where
  par_le : ∀ u ≤ M, par u ≤ M
  rk_inc : ∀ u ≤ M, par u ≠ u → rk u < rk (par u)
  rk_le : ∀ u ≤ M, rk u ≤ K
  size_bound : ∃ sz : ℕ → ℕ,
    (∀ r ≤ M, par r = r → 2 ^ rk r ≤ sz r) ∧
    (∑ r ∈ (Finset.range (M + 1)).filter (fun r => par r = r), sz r ≤ M + 1)
  rm_ge : ∀ u ≤ M, u ≤ rm (dsuRoot par K u)
  rm_le : ∀ u ≤ M, rm (dsuRoot par K u) ≤ M
  rm_zero : ∀ u ≤ M, ∀ j, u ≤ j → j < rm (dsuRoot par K u) → micro j = 0
  rm_nz : ∀ u ≤ M, rm (dsuRoot par K u) < M → micro (rm (dsuRoot par K u)) ≠ 0
  zero_link : ∀ j < M, micro j = 0 → dsuRoot par K j = dsuRoot par K (j + 1)

/-- Canonical DSU root stays within `[0, M]`. -/
theorem dsuRoot_le {M K : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) {u : ℕ} (hu : u ≤ M) :
    dsuRoot par K u ≤ M :=
  (chasePar_fixed_of_rank_lt h.par_le h.rk_inc h.rk_le (K + 1) u hu (by omega)).1

/-- Canonical DSU root is a fixed point of `par`. -/
theorem dsuRoot_fixed {M K : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) {u : ℕ} (hu : u ≤ M) :
    par (dsuRoot par K u) = dsuRoot par K u :=
  (chasePar_fixed_of_rank_lt h.par_le h.rk_inc h.rk_le (K + 1) u hu (by omega)).2

/-- Any fixed point of `par` is its own canonical DSU root. -/
theorem dsuRoot_of_fixed {par : ℕ → ℕ} {K r : ℕ} (hr : par r = r) :
    dsuRoot par K r = r :=
  chasePar_of_fixed hr (K + 1)

/-- Parent and child share the same canonical DSU root. -/
theorem dsuRoot_par {M K : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) {u : ℕ} (hu : u ≤ M) :
    dsuRoot par K (par u) = dsuRoot par K u := by
  unfold dsuRoot
  have h1 : chasePar par (K + 1) u = chasePar par K (par u) := rfl
  rw [h1]
  exact chasePar_eq_of_ge h.par_le h.rk_inc h.rk_le (h.par_le u hu) (by omega) (by omega)

/-- Upper bound `dsuPot M K par rk ≤ (M + 1) * K`. -/
theorem dsuPot_le (M K : ℕ) (par rk : ℕ → ℕ) :
    dsuPot M K par rk ≤ (M + 1) * K := by
  unfold dsuPot
  have h := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun u => K - rk (par u)) K
    (fun _ _ => Nat.sub_le _ _)
  simpa [Finset.card_range] using h

/-- Initial identity DSU satisfies `DSUInv`. -/
theorem dsuInv_init (M K : ℕ) (micro : ℕ → ℕ) (hnz : ∀ j < M, micro j ≠ 0) :
    DSUInv M K micro (fun u => u) (fun _ => 0) (fun u => u) := by
  refine ⟨fun _ hu => hu, fun _ _ h => absurd rfl h, fun _ _ => Nat.zero_le _,
    ⟨fun _ => 1, fun _ _ _ => le_rfl, by
      have : (Finset.range (M + 1)).filter (fun r => r = r) = Finset.range (M + 1) := by
        ext r; simp
      rw [this]; simp⟩,
    fun u _ => by rw [dsuRoot_of_fixed rfl],
    fun u hu => by rw [dsuRoot_of_fixed rfl]; exact hu,
    fun u _ j h1 h2 => by rw [dsuRoot_of_fixed rfl] at h2; omega,
    fun u _ hlt => by rw [dsuRoot_of_fixed rfl] at hlt ⊢; exact hnz u hlt,
    fun j hj h0 => absurd h0 (hnz j hj)⟩

/-- Path halving preserves `DSUInv` and all roots while strictly decreasing `dsuPot`. -/
theorem dsuInv_pathHalve {M K : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) {u : ℕ} (hu : u ≤ M)
    (hp_ne : par u ≠ u) (hgp_ne : par (par u) ≠ par u) :
    let par' := Function.update par u (par (par u))
    DSUInv M K micro par' rk rm ∧
    (∀ v ≤ M, dsuRoot par' K v = dsuRoot par K v) ∧
    dsuPot M K par' rk + 1 ≤ dsuPot M K par rk := by
  set p := par u
  set gp := par p
  set par' := Function.update par u gp
  have hp_le : p ≤ M := h.par_le u hu
  have hgp_le : gp ≤ M := h.par_le p hp_le
  have hrk1 : rk u < rk p := h.rk_inc u hu hp_ne
  have hrk2 : rk p < rk gp := h.rk_inc p hp_le hgp_ne
  have hrk_gp : rk gp ≤ K := h.rk_le gp hgp_le
  have hpar'_le : ∀ v ≤ M, par' v ≤ M := fun v hv => by
    dsimp only [par']; by_cases hvu : v = u
    · subst hvu; rw [Function.update_self]; exact hgp_le
    · rw [Function.update_of_ne hvu]; exact h.par_le v hv
  have hrk'_inc : ∀ v ≤ M, par' v ≠ v → rk v < rk (par' v) := fun v hv hne => by
    dsimp only [par'] at hne ⊢; by_cases hvu : v = u
    · subst hvu; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hvu] at hne ⊢; exact h.rk_inc v hv hne
  have hfixed_iff : ∀ v ≤ M, par' v = v ↔ par v = v := fun v hv => by
    dsimp only [par']; by_cases hvu : v = u
    · subst hvu; rw [Function.update_self]
      constructor
      · intro hgu; rw [hgu] at hrk2; omega
      · intro hpu; exact False.elim (hp_ne hpu)
    · rw [Function.update_of_ne hvu]
  have hroot_eq : ∀ v ≤ M, dsuRoot par' K v = dsuRoot par K v := by
    suffices haux : ∀ d v, v ≤ M → K - rk v ≤ d → dsuRoot par' K v = dsuRoot par K v from
      fun v hv => haux (K + 1) v hv (by omega)
    intro d; induction d with
    | zero =>
      intro v hv hle
      have hfix : par v = v := by
        by_contra hne; have := h.rk_inc v hv hne; have := h.rk_le (par v) (h.par_le v hv); omega
      rw [dsuRoot_of_fixed ((hfixed_iff v hv).mpr hfix), dsuRoot_of_fixed hfix]
    | succ d ih =>
      intro v hv hle
      by_cases hfix : par v = v
      · rw [dsuRoot_of_fixed ((hfixed_iff v hv).mpr hfix), dsuRoot_of_fixed hfix]
      · have hfix' : par' v ≠ v := fun h1 => hfix ((hfixed_iff v hv).mp h1)
        have hinc' := hrk'_inc v hv hfix'
        have hstep' : dsuRoot par' K v = dsuRoot par' K (par' v) := by
          unfold dsuRoot
          have h1 : chasePar par' (K + 1) v = chasePar par' K (par' v) := rfl
          rw [h1]
          exact chasePar_eq_of_ge hpar'_le hrk'_inc h.rk_le (hpar'_le v hv) (by omega) (by omega)
        rw [hstep', ih (par' v) (hpar'_le v hv) (by omega)]
        dsimp only [par']; by_cases hvu : v = u
        · subst hvu; rw [Function.update_self]
          exact (dsuRoot_par h hp_le).trans (dsuRoot_par h hu)
        · rw [Function.update_of_ne hvu]; exact dsuRoot_par h hv
  have hsz' : ∃ sz : ℕ → ℕ,
      (∀ r ≤ M, par' r = r → 2 ^ rk r ≤ sz r) ∧
      (∑ r ∈ (Finset.range (M + 1)).filter (fun r => par' r = r), sz r ≤ M + 1) := by
    obtain ⟨sz, hsz1, hsz2⟩ := h.size_bound
    refine ⟨sz, fun r hr hfix => hsz1 r hr ((hfixed_iff r hr).mp hfix), ?_⟩
    have hfilt : (Finset.range (M + 1)).filter (fun r => par' r = r) =
        (Finset.range (M + 1)).filter (fun r => par r = r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hr => hfixed_iff r (by omega)
    rw [hfilt]; exact hsz2
  have hpot : dsuPot M K par' rk + 1 ≤ dsuPot M K par rk := by
    unfold dsuPot
    have hu_mem : u ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hu_mem]
    have hrest : ∑ x ∈ (Finset.range (M + 1)).erase u, (K - rk (par' x)) =
        ∑ x ∈ (Finset.range (M + 1)).erase u, (K - rk (par x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      dsimp only [par']; rw [Function.update_of_ne hne]
    rw [hrest]
    have hu_term : par' u = gp := Function.update_self u gp par
    have hp_eq : par u = p := rfl
    rw [hu_term, hp_eq]; omega
  refine ⟨⟨hpar'_le, hrk'_inc, h.rk_le, hsz',
    fun v hv => by rw [hroot_eq v hv]; exact h.rm_ge v hv,
    fun v hv => by rw [hroot_eq v hv]; exact h.rm_le v hv,
    fun v hv => by rw [hroot_eq v hv]; exact h.rm_zero v hv,
    fun v hv => by rw [hroot_eq v hv]; exact h.rm_nz v hv,
    fun j hj h0 => by
      rw [hroot_eq j (by omega), hroot_eq (j + 1) (by omega)]; exact h.zero_link j hj h0⟩,
    hroot_eq, hpot⟩

/-- Clearing `micro[blk]` and unioning `blk` with `blk + 1` preserves `DSUInv` and never
increases `dsuPot`. -/
theorem dsuInv_clear_and_union {M K : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) (hK : Nat.log 2 (M + 1) ≤ K)
    {blk : ℕ} (hblk : blk < M) (hnz_blk : micro blk ≠ 0) :
    let r1 := dsuRoot par K blk
    let r2 := dsuRoot par K (blk + 1)
    let micro' := Function.update micro blk 0
    let newRoot := if rk r1 < rk r2 then r2 else if rk r2 < rk r1 then r1 else r2
    let par' := if rk r1 < rk r2 then Function.update par r1 r2
                else if rk r2 < rk r1 then Function.update par r2 r1
                else Function.update par r1 r2
    let rk' := if rk r1 < rk r2 then rk
               else if rk r2 < rk r1 then rk
               else Function.update rk r2 (rk r2 + 1)
    let rm' := Function.update rm newRoot (rm r2)
    r1 ≠ r2 ∧
    DSUInv M K micro' par' rk' rm' ∧
    dsuPot M K par' rk' ≤ dsuPot M K par rk := by
  set r1 := dsuRoot par K blk
  set r2 := dsuRoot par K (blk + 1)
  have hr1_le : r1 ≤ M := dsuRoot_le h (by omega)
  have hr2_le : r2 ≤ M := dsuRoot_le h (by omega)
  have hr1_fix : par r1 = r1 := dsuRoot_fixed h (by omega)
  have hr2_fix : par r2 = r2 := dsuRoot_fixed h (by omega)
  have hrm1_eq : rm r1 = blk := by
    have hge : blk ≤ rm r1 := h.rm_ge blk (by omega)
    by_contra hne
    exact hnz_blk (h.rm_zero blk (by omega) blk le_rfl (by change blk < rm r1; omega))
  have hrm2_ge : blk + 1 ≤ rm r2 := h.rm_ge (blk + 1) (by omega)
  have hrm2_le : rm r2 ≤ M := h.rm_le (blk + 1) (by omega)
  have hr12_ne : r1 ≠ r2 := fun heq => by rw [heq] at hrm1_eq; omega
  -- Helper: any node `v ≤ M` with `rm (dsuRoot v) = blk` actually has `dsuRoot v = r1`.
  have hrm_blk_eq_r1 : ∀ v ≤ M, rm (dsuRoot par K v) = blk → dsuRoot par K v = r1 := by
    intro v hv hrmv
    have hv_le : v ≤ blk := by have := h.rm_ge v hv; omega
    have hstep : ∀ d, v + d ≤ blk → dsuRoot par K v = dsuRoot par K (v + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [ih (by omega)]
        exact h.zero_link (v + d) (by omega) (h.rm_zero v hv (v + d) (by omega) (by omega))
    have := hstep (blk - v) (by omega)
    rwa [Nat.add_sub_of_le hv_le] at this
  -- Uniform union construction (winner `w`, loser `l`, `bump` flag)
  have hunion : ∀ (w l : ℕ) (bump : Bool),
      (w = r2 ∧ l = r1 ∧ (if bump then rk r1 = rk r2 else rk r1 < rk r2)) ∨
      (w = r1 ∧ l = r2 ∧ bump = false ∧ rk r2 < rk r1) →
      let par' := Function.update par l w
      let rk' := if bump then Function.update rk w (rk w + 1) else rk
      let rm' := Function.update rm w (rm r2)
      let micro' := Function.update micro blk 0
      DSUInv M K micro' par' rk' rm' ∧ dsuPot M K par' rk' ≤ dsuPot M K par rk := by
    intro w l bump hwl
    have hw_le : w ≤ M := by rcases hwl with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
    have hl_le : l ≤ M := by rcases hwl with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> omega
    have hwl_ne : w ≠ l := by rcases hwl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega
    have hw_fix : par w = w := by rcases hwl with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ <;> assumption
    have hl_fix : par l = l := by rcases hwl with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> assumption
    set par' := Function.update par l w
    set rk' := if bump then Function.update rk w (rk w + 1) else rk
    set rm' := Function.update rm w (rm r2)
    set micro' := Function.update micro blk 0
    have hrk_mono : ∀ x, rk x ≤ rk' x := fun x => by
      dsimp only [rk']; cases bump
      · exact le_rfl
      · by_cases hxw : x = w
        · subst hxw; simp [Function.update_self]
        · simp [Function.update_of_ne hxw]
    have hrk'_l_lt_w : rk' l < rk' w := by
      dsimp only [rk']
      rcases hwl with ⟨rfl, rfl, hcmp⟩ | ⟨rfl, rfl, rfl, hcmp⟩
      · cases bump
        · exact hcmp
        · change rk r1 = rk r2 at hcmp
          simp only [↓reduceIte, Function.update_of_ne hr12_ne, Function.update_self]; omega
      · exact hcmp
    have hpar'_le : ∀ u ≤ M, par' u ≤ M := fun u hu => by
      dsimp only [par']; by_cases hul : u = l
      · subst hul; rw [Function.update_self]; exact hw_le
      · rw [Function.update_of_ne hul]; exact h.par_le u hu
    have hrk'_inc : ∀ u ≤ M, par' u ≠ u → rk' u < rk' (par' u) := fun u hu hne => by
      dsimp only [par'] at hne ⊢
      by_cases hul : u = l
      · subst hul; rw [Function.update_self]; exact hrk'_l_lt_w
      · rw [Function.update_of_ne hul] at hne ⊢
        have hlt := h.rk_inc u hu hne
        have hu_ne_w : u ≠ w := fun heq => by subst heq; exact hne hw_fix
        have hrk_u : rk' u = rk u := by
          dsimp only [rk']; cases bump
          · rfl
          · exact Function.update_of_ne hu_ne_w _ _
        rw [hrk_u]; exact lt_of_lt_of_le hlt (hrk_mono _)
    -- Size bound + `rk' ≤ K`
    have hsz_and_K : (∀ u ≤ M, rk' u ≤ K) ∧ ∃ sz' : ℕ → ℕ,
        (∀ r ≤ M, par' r = r → 2 ^ rk' r ≤ sz' r) ∧
        (∑ r ∈ (Finset.range (M + 1)).filter (fun r => par' r = r), sz' r ≤ M + 1) := by
      obtain ⟨sz, hsz1, hsz2⟩ := h.size_bound
      set sz' := Function.update sz w (sz w + sz l)
      have hroots_eq : (Finset.range (M + 1)).filter (fun r => par' r = r) =
          ((Finset.range (M + 1)).filter (fun r => par r = r)).erase l := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hr, hfix'⟩
          have hrl : r ≠ l := fun heq => by
            subst heq; dsimp only [par'] at hfix'; rw [Function.update_self] at hfix'
            exact hwl_ne hfix'
          dsimp only [par'] at hfix'; rw [Function.update_of_ne hrl] at hfix'
          exact ⟨hrl, hr, hfix'⟩
        · rintro ⟨hrl, hr, hfix⟩
          refine ⟨hr, ?_⟩
          dsimp only [par']; rw [Function.update_of_ne hrl]; exact hfix
      set R := (Finset.range (M + 1)).filter (fun r => par r = r)
      have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw_fix⟩
      have hlR : l ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl_fix⟩
      have hwE : w ∈ R.erase l := Finset.mem_erase.mpr ⟨hwl_ne, hwR⟩
      have hsum_sz' : ∑ r ∈ R.erase l, sz' r = ∑ r ∈ R, sz r := by
        rw [← Finset.add_sum_erase _ _ hwE]
        have hrest : ∑ r ∈ (R.erase l).erase w, sz' r = ∑ r ∈ (R.erase l).erase w, sz r :=
          Finset.sum_congr rfl fun r hr =>
            Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
        rw [hrest, show sz' w = sz w + sz l from Function.update_self _ _ _]
        have hR1 := Finset.add_sum_erase R sz hlR
        have hR2 := Finset.add_sum_erase (R.erase l) sz hwE
        omega
      have hsz'_ge : ∀ r ≤ M, par' r = r → 2 ^ rk' r ≤ sz' r := by
        intro r hr hfix'
        have hrl : r ≠ l := fun heq => by
          subst heq; dsimp only [par'] at hfix'; rw [Function.update_self] at hfix'
          exact hwl_ne hfix'
        have hfix : par r = r := by
          dsimp only [par'] at hfix'; rwa [Function.update_of_ne hrl] at hfix'
        by_cases hrw : r = w
        · rw [hrw]; dsimp only [sz', rk']; rw [Function.update_self]
          have h1 := hsz1 w hw_le hw_fix
          have h2 := hsz1 l hl_le hl_fix
          cases bump
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, Function.update_self, Nat.pow_succ]
            rcases hwl with ⟨rfl, rfl, hcmp⟩ | ⟨_, _, hfalse, _⟩
            · change rk r1 = rk r2 at hcmp; rw [hcmp] at h2; omega
            · exact Bool.noConfusion hfalse
        · dsimp only [sz']; rw [Function.update_of_ne hrw]
          have hrk_r : rk' r = rk r := by
            dsimp only [rk']; cases bump
            · rfl
            · exact Function.update_of_ne hrw _ _
          rw [hrk_r]; exact hsz1 r hr hfix
      have hsz'_sum_le :
          ∑ r ∈ (Finset.range (M + 1)).filter (fun r => par' r = r), sz' r ≤ M + 1 := by
        rw [hroots_eq, hsum_sz']; exact hsz2
      have hrk'_le : ∀ u ≤ M, rk' u ≤ K := fun u hu => by
        by_cases huw : u = w
        · rw [huw]
          have hpow : 2 ^ rk' w ≤ sz' w := hsz'_ge w hw_le (by
            dsimp only [par']; rw [Function.update_of_ne hwl_ne]; exact hw_fix)
          have hle_sum : sz' w ≤ ∑ r ∈ (Finset.range (M + 1)).filter (fun r => par' r = r), sz' r :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hroots_eq ▸ hwE)
          have hpow_M : 2 ^ rk' w ≤ M + 1 := le_trans hpow (le_trans hle_sum hsz'_sum_le)
          exact le_trans (Nat.le_log_of_pow_le (by omega) hpow_M) hK
        · have : rk' u = rk u := by
            dsimp only [rk']; cases bump
            · rfl
            · exact Function.update_of_ne huw _ _
          rw [this]; exact h.rk_le u hu
      exact ⟨hrk'_le, sz', hsz'_ge, hsz'_sum_le⟩
    have hrk'_le := hsz_and_K.1
    -- Exact characterization of `dsuRoot par' K v`
    have hroot' : ∀ v ≤ M, dsuRoot par' K v =
        if dsuRoot par K v = l then w else dsuRoot par K v := by
      suffices haux : ∀ d v, v ≤ M → K - rk v ≤ d →
          dsuRoot par' K v = if dsuRoot par K v = l then w else dsuRoot par K v from
        fun v hv => haux (K + 1) v hv (by omega)
      intro d; induction d with
      | zero =>
        intro v hv hle
        have hfix : par v = v := by
          by_contra hne; have := h.rk_inc v hv hne; have := h.rk_le (par v) (h.par_le v hv); omega
        rw [dsuRoot_of_fixed hfix]
        by_cases hvl : v = l
        · rw [hvl]; simp only [↓reduceIte]
          have hstep : dsuRoot par' K l = dsuRoot par' K (par' l) := by
            unfold dsuRoot
            have h1 : chasePar par' (K + 1) l = chasePar par' K (par' l) := rfl
            rw [h1]
            exact chasePar_eq_of_ge hpar'_le hrk'_inc hrk'_le (hpar'_le l hl_le)
              (by omega) (by omega)
          rw [hstep, show par' l = w from Function.update_self _ _ _]
          exact dsuRoot_of_fixed
            (by dsimp only [par']; rw [Function.update_of_ne hwl_ne]; exact hw_fix)
        · simp only [hvl, ↓reduceIte]
          exact dsuRoot_of_fixed
            (by dsimp only [par']; rw [Function.update_of_ne hvl]; exact hfix)
      | succ d ih =>
        intro v hv hle
        by_cases hfix : par v = v
        · rw [dsuRoot_of_fixed hfix]
          by_cases hvl : v = l
          · rw [hvl]; simp only [↓reduceIte]
            have hstep : dsuRoot par' K l = dsuRoot par' K (par' l) := by
              unfold dsuRoot
              have h1 : chasePar par' (K + 1) l = chasePar par' K (par' l) := rfl
              rw [h1]
              exact chasePar_eq_of_ge hpar'_le hrk'_inc hrk'_le (hpar'_le l hl_le)
                (by omega) (by omega)
            rw [hstep, show par' l = w from Function.update_self _ _ _]
            exact dsuRoot_of_fixed
              (by dsimp only [par']; rw [Function.update_of_ne hwl_ne]; exact hw_fix)
          · simp only [hvl, ↓reduceIte]
            exact dsuRoot_of_fixed
              (by dsimp only [par']; rw [Function.update_of_ne hvl]; exact hfix)
        · have hvl : v ≠ l := fun heq => by subst heq; exact hfix hl_fix
          have hpar'_v : par' v = par v := Function.update_of_ne hvl _ _
          have hinc := h.rk_inc v hv hfix
          have hstep : dsuRoot par' K v = dsuRoot par' K (par v) := by
            unfold dsuRoot
            have h1 : chasePar par' (K + 1) v = chasePar par' K (par' v) := rfl
            rw [h1, hpar'_v]
            exact chasePar_eq_of_ge hpar'_le hrk'_inc hrk'_le (h.par_le v hv)
              (by omega) (by omega)
          rw [hstep, ih (par v) (h.par_le v hv) (by omega), dsuRoot_par h hv]
    have hrm'_eq : ∀ v ≤ M, rm' (dsuRoot par' K v) =
        if dsuRoot par K v = r1 ∨ dsuRoot par K v = r2 then rm r2 else rm (dsuRoot par K v) := by
      intro v hv
      rw [hroot' v hv]
      rcases hwl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _⟩
      · by_cases h1 : dsuRoot par K v = r1
        · simp [h1, rm']
        · by_cases h2 : dsuRoot par K v = r2
          · simp [h2, rm']
          · simp [h1, h2, rm']
      · by_cases h2 : dsuRoot par K v = r2
        · simp [h2, rm']
        · by_cases h1 : dsuRoot par K v = r1
          · simp [h1, rm']
          · simp [h1, h2, rm']
    have hpot_le : dsuPot M K par' rk' ≤ dsuPot M K par rk := by
      unfold dsuPot
      refine Finset.sum_le_sum fun u hu => ?_
      have huM : u ≤ M := by have := Finset.mem_range.mp hu; omega
      by_cases hul : u = l
      · rw [hul]; dsimp only [par']; rw [Function.update_self, hl_fix]
        have : rk l ≤ rk' w := le_of_lt (lt_of_le_of_lt (hrk_mono l) hrk'_l_lt_w)
        omega
      · dsimp only [par']; rw [Function.update_of_ne hul]
        have := hrk_mono (par u); omega
    refine ⟨⟨hpar'_le, hrk'_inc, hrk'_le, hsz_and_K.2,
      fun v hv => ?_, fun v hv => ?_, fun v hv j hj1 hj2 => ?_,
      fun v hv hlt => ?_, fun j hj h0 => ?_⟩, hpot_le⟩
    · rw [hrm'_eq v hv]; split_ifs with h12
      · rcases h12 with h1 | h2
        · have := h.rm_ge v hv; rw [h1, hrm1_eq] at this; omega
        · have := h.rm_ge v hv; rw [h2] at this; exact this
      · exact h.rm_ge v hv
    · rw [hrm'_eq v hv]; split_ifs
      · exact hrm2_le
      · exact h.rm_le v hv
    · rw [hrm'_eq v hv] at hj2; split_ifs at hj2 with h12
      · by_cases hjb : j = blk
        · subst hjb; exact Function.update_self _ _ _
        · dsimp only [micro']; rw [Function.update_of_ne hjb]
          by_cases hlt_b : j < blk
          · rcases h12 with h1 | h2
            · exact h.rm_zero v hv j hj1 (by rw [h1, hrm1_eq]; exact hlt_b)
            · exfalso
              have hvb : v ≤ blk := by omega
              exact hnz_blk (h.rm_zero v hv blk hvb (by rw [h2]; omega))
          · exact h.rm_zero (blk + 1) (by omega) j (by omega) hj2
      · by_cases hjb : j = blk
        · subst hjb; exact Function.update_self _ _ _
        · dsimp only [micro']; rw [Function.update_of_ne hjb]
          exact h.rm_zero v hv j hj1 hj2
    · rw [hrm'_eq v hv] at hlt ⊢; split_ifs at hlt ⊢ with h12
      · dsimp only [micro']; rw [Function.update_of_ne (by omega)]
        exact h.rm_nz (blk + 1) (by omega) hlt
      · push Not at h12
        have hne_blk : rm (dsuRoot par K v) ≠ blk := fun heq => h12.1 (hrm_blk_eq_r1 v hv heq)
        dsimp only [micro']; rw [Function.update_of_ne hne_blk]
        exact h.rm_nz v hv hlt
    · rw [hroot' j (by omega), hroot' (j + 1) (by omega)]
      by_cases hjb : j = blk
      · subst hjb
        rcases hwl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _⟩
        · simp [r1, r2, hr12_ne.symm]
        · simp [r1, r2, hr12_ne]
      · dsimp only [micro'] at h0; rw [Function.update_of_ne hjb] at h0
        rw [h.zero_link j hj h0]
  dsimp only
  refine ⟨hr12_ne, ?_⟩
  split_ifs with h1 h2
  · exact hunion r2 r1 false (Or.inl ⟨rfl, rfl, h1⟩)
  · exact hunion r1 r2 false (Or.inr ⟨rfl, rfl, rfl, h2⟩)
  · exact hunion r2 r1 true
      (Or.inl ⟨rfl, rfl, Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)⟩)

/-! ## Word-RAM Subroutines for `dsuPaintProg` -/

/-- Workspace layout for micro-macro DSU interval painting. -/
@[ext] structure DSUPaintArgs where
  /-- Length `n` of target array `S[0..n)` (`1 ≤ n`). -/
  n : ℕ
  /-- Number of intervals `cnt` (`cnt ≤ 2 * n`). -/
  cnt : ℕ
  /-- Base address of run left endpoints `outL[0..cnt)`. -/
  outLBase : ℕ
  /-- Base address of run right endpoints `outR[0..cnt)`. -/
  outRBase : ℕ
  /-- Base address of run periods `outP[0..cnt)`. -/
  outPBase : ℕ
  /-- Base address of sorted run indices `ord[0..cnt)` (sorted by nondecreasing `outP`). -/
  ordBase : ℕ
  /-- Base address of output array `S[0..n)`. -/
  sBase : ℕ
  /-- Base address of scratch workspace (`8 * n + 32` words). -/
  wsBase : ℕ

/-- Tuple encoding of `DSUPaintArgs` for `WordEncoding`. -/
@[expose] def DSUPaintArgs.equiv :
    DSUPaintArgs ≃ (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) where
  toFun a := ((a.n, a.cnt, a.outLBase, a.outRBase), (a.outPBase, a.ordBase, a.sBase, a.wsBase))
  invFun := fun ((n, c, l, r), (p, o, s, w)) => ⟨n, c, l, r, p, o, s, w⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DSUPaintArgs := .ofEquiv DSUPaintArgs.equiv

/-- Micro-block layout metadata packed for inner loops. -/
@[ext] structure DSUPaintMeta where
  /-- Length of the target array `S[0..n)`. -/
  n : ℕ
  /-- Micro-block width `b = max 1 (⌊log₂ n⌋ / 6)`. -/
  b : ℕ
  /-- Number of micro-blocks `M = ⌈n / b⌉`. -/
  M : ℕ
  /-- Rank ceiling `K = ⌊log₂ M⌋ + 1`. -/
  K : ℕ
  /-- Number of micro-block bitmasks `P = 2 ^ b`. -/
  P : ℕ
  /-- Base address of powers-of-two table `pow[0..b]`. -/
  powBase : ℕ
  /-- Base address of `nextBit[0..P * b)` lookup table. -/
  tblBase : ℕ
  /-- Base address of micro-block bitmasks `micro[0..M)`. -/
  microBase : ℕ
  /-- Base address of macro-DSU parent array `par[0..M]`. -/
  parBase : ℕ
  /-- Base address of macro-DSU rank array `rk[0..M]`. -/
  rkBase : ℕ
  /-- Base address of macro-DSU rightmost-block array `rm[0..M]`. -/
  rmBase : ℕ

/-- Tuple encoding of `DSUPaintMeta` for `WordEncoding`. -/
@[expose] def DSUPaintMeta.equiv :
    DSUPaintMeta ≃ (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun m := ((m.n, m.b, m.M, m.K, m.P),
    (m.powBase, m.tblBase, m.microBase, m.parBase, m.rkBase, m.rmBase))
  invFun := fun ((n, b, M, K, P), (pw, tb, mi, pa, rk, rm)) =>
    ⟨n, b, M, K, P, pw, tb, mi, pa, rk, rm⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DSUPaintMeta := .ofEquiv DSUPaintMeta.equiv

/-- Memory disjointness and table validity bundle for `DSUPaintMeta` + `sBase`. -/
structure PaintStateInv (m : DSUPaintMeta) (sBase : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Target length is positive. -/
  hn : 1 ≤ m.n
  /-- Micro-block width is positive. -/
  hb : 1 ≤ m.b
  /-- Micro-block width does not exceed `n`. -/
  hbn : m.b ≤ m.n
  /-- Number of micro-blocks is positive. -/
  hM1 : 1 ≤ m.M
  /-- Number of micro-blocks does not exceed `n`. -/
  hMn : m.M ≤ m.n
  /-- Exact ceiling-division formula for `M`. -/
  hM_def : m.M = (m.n - 1) / m.b + 1
  /-- Rank ceiling upper-bounds `⌊log₂(M + 1)⌋`. -/
  hK_ge : Nat.log 2 (m.M + 1) ≤ m.K
  /-- Exact bitmask table cardinality `P = 2 ^ b`. -/
  hP_eq : m.P = 2 ^ m.b
  /-- `pow` array disjointness from all other arrays. -/
  hpow_disj : Disj m.powBase (m.b + 1) sBase m.n ∧
    Disj m.powBase (m.b + 1) m.tblBase (m.P * m.b) ∧
    Disj m.powBase (m.b + 1) m.microBase m.M ∧
    Disj m.powBase (m.b + 1) m.parBase (m.M + 1) ∧
    Disj m.powBase (m.b + 1) m.rkBase (m.M + 1) ∧
    Disj m.powBase (m.b + 1) m.rmBase (m.M + 1)
  /-- `tbl` array disjointness from remaining arrays. -/
  htbl_disj : Disj m.tblBase (m.P * m.b) sBase m.n ∧
    Disj m.tblBase (m.P * m.b) m.microBase m.M ∧
    Disj m.tblBase (m.P * m.b) m.parBase (m.M + 1) ∧
    Disj m.tblBase (m.P * m.b) m.rkBase (m.M + 1) ∧
    Disj m.tblBase (m.P * m.b) m.rmBase (m.M + 1)
  /-- `micro` array disjointness from remaining arrays. -/
  hmic_disj : Disj m.microBase m.M sBase m.n ∧
    Disj m.microBase m.M m.parBase (m.M + 1) ∧
    Disj m.microBase m.M m.rkBase (m.M + 1) ∧
    Disj m.microBase m.M m.rmBase (m.M + 1)
  /-- `par` array disjointness from remaining arrays. -/
  hpar_disj : Disj m.parBase (m.M + 1) sBase m.n ∧
    Disj m.parBase (m.M + 1) m.rkBase (m.M + 1) ∧
    Disj m.parBase (m.M + 1) m.rmBase (m.M + 1)
  /-- `rk` array disjointness from remaining arrays. -/
  hrk_disj : Disj m.rkBase (m.M + 1) sBase m.n ∧
    Disj m.rkBase (m.M + 1) m.rmBase (m.M + 1)
  /-- `rm` array disjointness from `S`. -/
  hrm_disj : Disj m.rmBase (m.M + 1) sBase m.n
  /-- Powers-of-two table values. -/
  hpow : ∀ r ≤ m.b, mem (m.powBase + r) = 2 ^ r
  /-- Precomputed `nextBit` lookup table values. -/
  htbl : ∀ mask < m.P, ∀ off < m.b, mem (m.tblBase + mask * m.b + off) = nextBitVal m.b mask off
  /-- All micro-block bitmasks are strictly below `2 ^ b`. -/
  hmicro_lt : ∀ blk < m.M, mem (m.microBase + blk) < m.P
  /-- Synchronization between micro-block bits and unpainted cells in `S`. -/
  hmicro_sync : ∀ i < m.n,
    ((mem (m.microBase + i / m.b)) / 2 ^ (i % m.b)) % 2 = 1 ↔ mem (sBase + i) = m.n + 1
  /-- Macro-block DSU invariant. -/
  hdsu : DSUInv m.M m.K (fun j => mem (m.microBase + j)) (fun j => mem (m.parBase + j))
    (fun j => mem (m.rkBase + j)) (fun j => mem (m.rmBase + j))

/-- Remaining unpainted positions in `[0, m.n)`. -/
def unpaintedCount (m : DSUPaintMeta) (sBase : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ((Finset.range m.n).filter (fun i => mem (sBase + i) = m.n + 1)).card

/-- Painting an unpainted cell strictly decreases `unpaintedCount` by `1`. -/
theorem unpaintedCount_update_paint {m : DSUPaintMeta} {sBase cell val : ℕ}
    {mem : ℕ → ℕ} (hcell : cell < m.n) (hcur : mem (sBase + cell) = m.n + 1)
    (hval : val ≠ m.n + 1) :
    unpaintedCount m sBase (Function.update mem (sBase + cell) val) + 1 =
      unpaintedCount m sBase mem := by
  unfold unpaintedCount
  set S0 := (Finset.range m.n).filter (fun i => mem (sBase + i) = m.n + 1)
  set S1 := (Finset.range m.n).filter
    (fun i => Function.update mem (sBase + cell) val (sBase + i) = m.n + 1)
  have hmem : cell ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcell, hcur⟩
  have heq : S1 = S0.erase cell := by
    ext i
    simp only [S1, S0, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hi, hup⟩
      by_cases hic : i = cell
      · subst hic; rw [Function.update_self] at hup; exact absurd hup hval
      · rw [Function.update_of_ne (by omega)] at hup; exact ⟨hic, hi, hup⟩
    · rintro ⟨hic, hi, h0⟩
      exact ⟨hi, by rw [Function.update_of_ne (by omega)]; exact h0⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < S0.card := Finset.card_pos.mpr ⟨cell, hmem⟩
  omega

/-- `unpaintedCount` depends only on `mem` at `[sBase, sBase + m.n)`. -/
theorem unpaintedCount_congr {m : DSUPaintMeta} {sBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ i < m.n, mem₁ (sBase + i) = mem₂ (sBase + i)) :
    unpaintedCount m sBase mem₁ = unpaintedCount m sBase mem₂ := by
  unfold unpaintedCount
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hi, heq⟩ <;> exact ⟨hi, by rw [h i hi] at *; exact heq⟩

/-- At most `m.n` positions can be unpainted. -/
theorem unpaintedCount_le {m : DSUPaintMeta} {sBase : ℕ} {mem : ℕ → ℕ} :
    unpaintedCount m sBase mem ≤ m.n := by
  unfold unpaintedCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Total macro-DSU potential of a memory state. -/
@[expose] def memDsuPot (m : DSUPaintMeta) (s : Memory.State) : ℕ :=
  dsuPot m.M m.K (fun j => s.mem (m.parBase + j)) (fun j => s.mem (m.rkBase + j))

/-- `chasePar` depends only on `par` at indices `≤ M` when `par` preserves `≤ M`. -/
theorem chasePar_congr {M : ℕ} {par₁ par₂ : ℕ → ℕ}
    (hle : ∀ u ≤ M, par₁ u ≤ M) (heq : ∀ u ≤ M, par₂ u = par₁ u) :
    ∀ k u, u ≤ M → chasePar par₂ k u = chasePar par₁ k u := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro u hu
    change chasePar par₂ k (par₂ u) = chasePar par₁ k (par₁ u)
    rw [heq u hu]
    exact ih (par₁ u) (hle u hu)

/-- `DSUInv` depends only on `micro` at `< M` and `par`/`rk`/`rm` at `≤ M`. -/
theorem dsuInv_congr {M K : ℕ} {micro₁ micro₂ par₁ par₂ rk₁ rk₂ rm₁ rm₂ : ℕ → ℕ}
    (h : DSUInv M K micro₁ par₁ rk₁ rm₁)
    (hmic : ∀ j < M, micro₂ j = micro₁ j)
    (hpar : ∀ j ≤ M, par₂ j = par₁ j)
    (hrk : ∀ j ≤ M, rk₂ j = rk₁ j)
    (hrm : ∀ j ≤ M, rm₂ j = rm₁ j) :
    DSUInv M K micro₂ par₂ rk₂ rm₂ := by
  have hrt : ∀ u ≤ M, dsuRoot par₂ K u = dsuRoot par₁ K u := fun u hu =>
    chasePar_congr h.par_le hpar (K + 1) u hu
  have hrt_le : ∀ u ≤ M, dsuRoot par₁ K u ≤ M := fun u hu => dsuRoot_le h hu
  refine ⟨fun u hu => by rw [hpar u hu]; exact h.par_le u hu,
    fun u hu hne => by
      rw [hpar u hu] at hne ⊢
      rw [hrk u hu, hrk _ (h.par_le u hu)]
      exact h.rk_inc u hu hne,
    fun u hu => by rw [hrk u hu]; exact h.rk_le u hu,
    by obtain ⟨sz, hsz1, hsz2⟩ := h.size_bound
       refine ⟨sz, fun r hr hfix => ?_, ?_⟩
       · rw [hpar r hr] at hfix; rw [hrk r hr]; exact hsz1 r hr hfix
       · have hf : (Finset.range (M + 1)).filter (fun r => par₂ r = r) =
             (Finset.range (M + 1)).filter (fun r => par₁ r = r) := by
           ext r; simp only [Finset.mem_filter, Finset.mem_range]
           exact ⟨fun ⟨hr, hfix⟩ => ⟨hr, by rw [← hpar r (by omega)]; exact hfix⟩,
             fun ⟨hr, hfix⟩ => ⟨hr, by rw [hpar r (by omega)]; exact hfix⟩⟩
         rw [hf]; exact hsz2,
    fun u hu => by rw [hrt u hu, hrm _ (hrt_le u hu)]; exact h.rm_ge u hu,
    fun u hu => by rw [hrt u hu, hrm _ (hrt_le u hu)]; exact h.rm_le u hu,
    fun u hu j hj1 hj2 => by
      rw [hrt u hu, hrm _ (hrt_le u hu)] at hj2
      have := h.rm_le u hu
      rw [hmic j (by omega)]; exact h.rm_zero u hu j hj1 hj2,
    fun u hu hlt => by
      rw [hrt u hu, hrm _ (hrt_le u hu)] at hlt ⊢
      rw [hmic _ hlt]; exact h.rm_nz u hu hlt,
    fun j hj h0 => by
      rw [hmic j hj] at h0
      rw [hrt j (by omega), hrt (j + 1) (by omega)]
      exact h.zero_link j hj h0⟩

/-- `dsuPot` depends only on `par` and `rk` at indices `≤ M`. -/
theorem dsuPot_congr {M K : ℕ} {par₁ par₂ rk₁ rk₂ : ℕ → ℕ}
    (hle : ∀ u ≤ M, par₁ u ≤ M)
    (hpar : ∀ u ≤ M, par₂ u = par₁ u) (hrk : ∀ u ≤ M, rk₂ u = rk₁ u) :
    dsuPot M K par₂ rk₂ = dsuPot M K par₁ rk₁ := by
  unfold dsuPot
  refine Finset.sum_congr rfl fun u hu => ?_
  have huM : u ≤ M := by have := Finset.mem_range.mp hu; omega
  rw [hpar u huM, hrk _ (hle u huM)]

/-- Congruence relating `dsuPot` of any agreeing `par`/`rk` arrays to `memDsuPot m s`. -/
theorem dsuPot_eq_memDsuPot {m : DSUPaintMeta} {s : Memory.State} {par rk : ℕ → ℕ}
    (hle : ∀ u ≤ m.M, s.mem (m.parBase + u) ≤ m.M)
    (hpar : ∀ j ≤ m.M, par j = s.mem (m.parBase + j))
    (hrk : ∀ j ≤ m.M, rk j = s.mem (m.rkBase + j)) :
    dsuPot m.M m.K par rk = memDsuPot m s :=
  dsuPot_congr hle hpar hrk

end Papers.arxiv_1810_02099
