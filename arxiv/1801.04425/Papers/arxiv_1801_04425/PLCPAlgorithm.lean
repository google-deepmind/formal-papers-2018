module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.PackedIndex

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Hamming-Distance Algorithm for `PLCP with k-Errors`

This module constructs and verifies the concrete Hamming-distance algorithm `solvePlcpHamming`
(`main.tex:343-391`), proving:

- `solvePlcpHamming_spec`: deterministic exactness (`IsPlcpHammingSolution`) for every input
  string and every multiply-shift hash seed.
- `theorem_plcp_new_hamming`: Theorem `the:PLCP_new` (`main.tex:250-252, 389-391`) under Hamming
  distance in average-case time `O(n * (c^k / k!) * log^k n * log log n)` and `O(n)` extra space.
- `theorem_plcp_old_of_new`: Theorem `the:PLCP_old` (`main.tex:244-246`) in average-case time
  `O(n * (σ * R)^k * (log log n)^2)` and `O(n)` extra space where `R = ⌈(k + 2)(log_σ n + 1)⌉`.
-/

public section

namespace Papers.arxiv_1801_04425

/-- Output record of a `PLCP with k-Errors` algorithm run, tracking output arrays, total RAM steps,
and worst-case extra word space. -/
structure PlcpRunResult where
  /-- Computed `PLCP_k` array. -/
  plcpArr : List ℕ
  /-- Computed witnessing position array `P_k`. -/
  posArr : List ℕ
  /-- Exact RAM step count of the run. -/
  steps : ℕ
  /-- Worst-case extra word space of the run. -/
  extraSpace : ℕ

section HammingAlgorithm

/-- Fallback exact Hamming scan for position `i` when `plcpHamming k x i ≥ lam`: scans all
`j < |x|`, `j ≠ i` in `O(n^2)` worst-case time and `O(1)` extra space. -/
def fallbackHammingPos {σ : ℕ} (k : ℕ) (x : List (Fin σ)) (i : ℕ) : (ℕ × ℕ) × ℕ :=
  let best := (List.range x.length).foldl
    (fun acc j =>
      if j = i then acc
      else bestOptCand acc (some (lcpHamming k (x.drop i) (x.drop j), j)))
    none
  (best.getD (0, 0), x.length * (x.length + 1) + 1)

private theorem fallbackHammingPos_spec {σ : ℕ} (k : ℕ) (x : List (Fin σ)) {i : ℕ} :
    let res := (fallbackHammingPos k x i).1
    res.1 = plcpHamming k x i ∧
      (2 ≤ x.length → res.2 < x.length ∧ res.2 ≠ i ∧
        res.1 ≤ lcpHamming k (x.drop i) (x.drop res.2)) := by
  dsimp only [fallbackHammingPos]
  let step : Option (ℕ × ℕ) → ℕ → Option (ℕ × ℕ) := fun acc j =>
    if j = i then acc
    else bestOptCand acc (some (lcpHamming k (x.drop i) (x.drop j), j))
  have hfold : ∀ (js : List ℕ) (init : Option (ℕ × ℕ)),
      (∀ p, init = some p → p.2 < x.length ∧ p.2 ≠ i ∧
        p.1 = lcpHamming k (x.drop i) (x.drop p.2)) →
      (∀ j ∈ js, j < x.length) →
      let out := js.foldl step init
      (∀ p, out = some p → p.2 < x.length ∧ p.2 ≠ i ∧
        p.1 = lcpHamming k (x.drop i) (x.drop p.2)) ∧
      (∀ p, init = some p → ∃ q, out = some q ∧ p.1 ≤ q.1) ∧
      (∀ j ∈ js, j ≠ i → ∃ q, out = some q ∧ lcpHamming k (x.drop i) (x.drop j) ≤ q.1) := by
    intro js
    induction js with
    | nil =>
      intro init hinit _
      exact ⟨hinit, fun p hp => ⟨p, hp, le_rfl⟩, fun _ hj => by simp at hj⟩
    | cons j js ih =>
      intro init hinit hjs
      have hj_lt : j < x.length := hjs j List.mem_cons_self
      have hnext_sound : ∀ p, step init j = some p →
          p.2 < x.length ∧ p.2 ≠ i ∧ p.1 = lcpHamming k (x.drop i) (x.drop p.2) := by
        intro p hp
        dsimp only [step] at hp
        split_ifs at hp with hji
        · exact hinit p hp
        · rcases bestOptCand_mem hp with h1 | h2
          · exact hinit p h1
          · injection h2 with h2; subst h2; exact ⟨hj_lt, hji, rfl⟩
      have hih := ih (step init j) hnext_sound (fun y hy => hjs y (List.mem_cons_of_mem _ hy))
      refine ⟨hih.1, ?_, ?_⟩
      · intro p hp
        have hstep_ge : ∃ p', step init j = some p' ∧ p.1 ≤ p'.1 := by
          dsimp only [step]
          split_ifs
          · exact ⟨p, hp, le_rfl⟩
          · exact bestOptCand_ge_left hp
        obtain ⟨p', hp', hle1⟩ := hstep_ge
        obtain ⟨q, hq, hle2⟩ := hih.2.1 p' hp'
        exact ⟨q, hq, le_trans hle1 hle2⟩
      · intro j' hj' hj'ne
        rcases List.mem_cons.mp hj' with rfl | hj''
        · have hstep_j : ∃ p', step init j' = some p' ∧
              lcpHamming k (x.drop i) (x.drop j') ≤ p'.1 := by
            dsimp only [step]
            simp only [hj'ne, ↓reduceIte]
            exact bestOptCand_ge_right rfl
          obtain ⟨p', hp', hle1⟩ := hstep_j
          obtain ⟨q, hq, hle2⟩ := hih.2.1 p' hp'
          exact ⟨q, hq, le_trans hle1 hle2⟩
        · exact hih.2.2 j' hj'' hj'ne
  have hres := hfold (List.range x.length) none (fun _ h => by simp at h)
    (fun _ h => List.mem_range.mp h)
  set out := (List.range x.length).foldl step none
  constructor
  · apply le_antisymm
    · cases hout : out with
      | none => simp
      | some p =>
        obtain ⟨hp_lt, hp_ne, hp_eq⟩ := hres.1 p hout
        simp only [Option.getD_some, hp_eq]
        exact le_plcpHamming_of_ne hp_lt hp_ne
    · rw [plcpHamming_le_iff]
      intro j hj hne
      obtain ⟨q, hq, hle⟩ := hres.2.2 j (List.mem_range.mpr hj) hne
      simpa [hq] using hle
  · intro hlen2
    have hex : ∃ j ∈ List.range x.length, j ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨1, List.mem_range.mpr (by omega), by omega⟩
      · exact ⟨0, List.mem_range.mpr (by omega), by omega⟩
    obtain ⟨j0, hj0, hj0_ne⟩ := hex
    obtain ⟨q, hq, _⟩ := hres.2.2 j0 hj0 hj0_ne
    obtain ⟨hq1, hq2, hq3⟩ := hres.1 q hq
    simp only [hq, Option.getD_some]
    exact ⟨hq1, hq2, le_of_eq hq3⟩

/-- Per-position Hamming $y$-fast trie search over `hammingBall k ((x.drop i).take lam)`. -/
def queryHammingPos (σ k lam : ℕ) (x : List (Fin σ))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (i : ℕ) : (ℕ × ℕ) × ℕ :=
  let excl : Finset ℕ :=
    if hi : i < rankOf.size then {rankOf[i]'hi} else ∅
  let redir := buildRedirectTable x.length excl
  let ball := hammingBall k ((x.drop i).take lam)
  let init : Option (ℕ × ℕ) × ℕ := (none, redir.buildSteps)
  let fast := ball.foldl
    (fun acc z =>
      let qres := queryBestOutside σ lam sorted trie seed redir z
      (bestOptCand acc.1 qres.1, acc.2 + qres.2))
    init
  let fastPair := fast.1.getD (0, 0)
  if fastPair.1 ≥ lam then
    let fb := fallbackHammingPos k x i
    (fb.1, fast.2 + fb.2)
  else
    (fastPair, fast.2)

/-- Complete concrete Hamming `PLCP with k-Errors` algorithm (`main.tex:343-391`). -/
def solvePlcpHamming (σ k lam : ℕ) (x : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) : PlcpRunResult :=
  let n := x.length
  let W := Nat.clog 2 (σ + 1) * lam
  let words := (List.range n).map fun j => x.drop j
  let sorted := buildSortedPacked σ lam words
  let rankOf := buildRankOf n sorted
  let trie := buildYFastTrie W sorted seed
  let base := max n 2
  let buildSteps := radixSortSteps base (radixPasses n W) n + (2 * n + 1) + trie.buildSteps
  let perPos := (List.range n).map fun i =>
    queryHammingPos σ k lam x sorted rankOf trie seed i
  let plcpArr := perPos.map fun r => r.1.1
  let posArr := perPos.map fun r => r.1.2
  let querySteps := (perPos.map Prod.snd).sum
  let extraSpace := max (radixSortSpace base n) (trie.wordSpace + 2 * n + 4)
  ⟨plcpArr, posArr, buildSteps + querySteps, extraSpace⟩

/-- Deterministic exactness and step bound of `queryHammingPos` for every string and seed. -/
private theorem queryHammingPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1)))
    {i : ℕ} (hi : i < x.length) :
    let words := (List.range x.length).map fun j => x.drop j
    let sorted := buildSortedPacked σ lam words
    let rankOf := buildRankOf x.length sorted
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
    let res := queryHammingPos σ k lam x sorted rankOf trie seed i
    res.1.1 = plcpHamming k x i ∧
      (2 ≤ x.length → res.1.2 < x.length ∧ res.1.2 ≠ i ∧
        res.1.1 ≤ lcpHamming k (x.drop i) (x.drop res.1.2)) ∧
      res.2 ≤ 8 + ((hammingBall k ((x.drop i).take lam)).map fun z =>
          (queryBestOutside σ lam sorted trie seed
            (buildRedirectTable x.length
              (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).sum +
        if lam ≤ plcpHamming k x i then x.length * (x.length + 1) + 1 else 0 := by
  dsimp only
  set words := (List.range x.length).map fun j => x.drop j
  have hwords_len : words.length = x.length := by simp [words]
  have hwords_getD : ∀ j, j < x.length → words.getD j [] = x.drop j := by
    intro j hj
    have hj' : j < words.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simp [words]
  set sorted := buildSortedPacked σ lam words
  set rankOf := buildRankOf x.length sorted
  have hrank_sz : rankOf.size = x.length := buildRankOf_size x.length sorted
  have hrank_eq : rankOf = buildRankOf words.length sorted := by rw [hwords_len]
  set trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
  set excl : Finset ℕ := if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅
  set redir := buildRedirectTable x.length excl
  have hredir_eq : redir = buildRedirectTable words.length excl := by rw [hwords_len]
  have hbij := buildRankOf_bijective σ lam words
  have hrank_ne_iff : ∀ j (hj : j < x.length),
      (rankOf[j]'(by omega)) ∉ excl ↔ j ≠ i := by
    intro j hj
    have hi_sz : i < rankOf.size := by omega
    simp only [excl, hi_sz, ↓reduceDIte, Finset.mem_singleton]
    constructor
    · intro hne heq; subst heq; exact hne rfl
    · intro hne heq
      obtain ⟨ri, hri, hsndi, hri_eq⟩ := hbij.2 i (by omega)
      obtain ⟨rj, hrj, hsndj, hrj_eq⟩ := hbij.2 j (by omega)
      have hr_eq : rj = ri := by
        have h1 : rankOf[j]'(by omega) = rj := by simpa [hrank_eq] using hrj_eq
        have h2 : rankOf[i]'(by omega) = ri := by simpa [hrank_eq] using hri_eq
        omega
      subst hr_eq
      exact hne (hsndj.symm.trans hsndi)
  set ball := hammingBall k ((x.drop i).take lam)
  let eval : List (Fin σ) → Option (ℕ × ℕ) × ℕ :=
    fun z => queryBestOutside σ lam sorted trie seed redir z
  let P : ℕ × ℕ → Prop := fun p =>
    p.2 < x.length ∧ p.2 ≠ i ∧ p.1 ≤ lcpHamming k (x.drop i) (x.drop p.2)
  have hball_sound : ∀ z ∈ ball, ∀ p, (eval z).1 = some p → P p := by
    intro z hz p hp
    have hqsp := queryBestOutside_spec hσ hlam words seed excl z
    obtain ⟨hj_w, hj_excl, hp_eq⟩ := hqsp.1 p.1 p.2 (by simpa [eval, hredir_eq] using hp)
    have hj_lt : p.2 < x.length := by omega
    have hj_excl' : rankOf[p.2]'(by omega) ∉ excl := by simpa [hrank_eq] using hj_excl
    have hj_ne : p.2 ≠ i := (hrank_ne_iff p.2 hj_lt).mp hj_excl'
    have hzm := (mem_hammingBall_iff k ((x.drop i).take lam) z).mp hz
    have hp_le_lcp : p.1 ≤ lcpHamming k (x.drop i) (x.drop p.2) := by
      rw [hp_eq, hwords_getD p.2 hj_lt]
      set m := min (List.lcpLen z (x.drop p.2)) lam
      have hm_lcp : m ≤ List.lcpLen z (x.drop p.2) := min_le_left _ _
      have hm_lam : m ≤ lam := min_le_right _ _
      have hzw := List.le_lcpLen_iff.mp hm_lcp
      rw [le_lcpHamming_iff]
      have hm_xi : m ≤ (x.drop i).length := by
        have : m ≤ ((x.drop i).take lam).length := by omega
        simp only [List.length_take] at this; omega
      refine ⟨hm_xi, hzw.2.1, ?_⟩
      rw [← hzw.2.2]
      have htk : (x.drop i).take m = ((x.drop i).take lam).take m := by
        rw [List.take_take, Nat.min_eq_left hm_lam]
      rw [htk]
      exact (hammingPrefixCount_take_le _ _ m).trans hzm.2
    exact ⟨hj_lt, hj_ne, hp_le_lcp⟩
  have hfold := foldl_bestOptCand_spec eval P ball (none, redir.buildSteps)
    (fun _ h => by simp at h) hball_sound
  set fast := ball.foldl (fun acc z =>
    let qres := eval z; (bestOptCand acc.1 qres.1, acc.2 + qres.2)) (none, redir.buildSteps)
  have hfast_le : (fast.1.getD (0, 0)).1 ≤ plcpHamming k x i := by
    cases hf : fast.1 with
    | none => simp
    | some p =>
      obtain ⟨h1, h2, h3⟩ := hfold.1 p hf
      simp only [Option.getD_some]
      exact h3.trans (Finset.le_sup (f := fun j => lcpHamming k (x.drop i) (x.drop j))
        (Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr h1⟩))
  have hfast_ge : min (plcpHamming k x i) lam ≤ (fast.1.getD (0, 0)).1 := by
    set m := min (plcpHamming k x i) lam
    by_cases hm0 : m = 0
    · rw [hm0]; exact Nat.zero_le _
    · obtain ⟨j, hj_lt, hj_ne, hm_le⟩ :=
        (le_plcpHamming_iff (by omega : 1 ≤ m)).mp (min_le_left _ _)
      have hm_lam : m ≤ lam := min_le_right _ _
      have hlcp := le_lcpHamming_iff.mp hm_le
      have hlen_xi : m ≤ x.length - i := by simpa [List.length_drop] using hlcp.1
      have hlen_xj : m ≤ x.length - j := by simpa [List.length_drop] using hlcp.2.1
      set u₀ := (x.drop i).take lam
      set z := (x.drop j).take m ++ u₀.drop m
      have hz_len : z.length = u₀.length := by
        simp only [z, u₀, List.length_append, List.length_take, List.length_drop]
        omega
      have hz_ham : hammingPrefixCount u₀ z ≤ k := by
        have hu_split : u₀ = u₀.take m ++ u₀.drop m := (List.take_append_drop m u₀).symm
        have hlen_eq : (u₀.take m).length = ((x.drop j).take m).length := by
          simp only [u₀, List.length_take, List.length_drop]; omega
        rw [hu_split]
        dsimp only [z]
        rw [hammingPrefixCount_append_of_length_eq hlen_eq, hammingPrefixCount_self, Nat.add_zero]
        have hu_tk : u₀.take m = (x.drop i).take m := by
          simp only [u₀, List.take_take, Nat.min_eq_left hm_lam]
        rw [hu_tk]
        exact hlcp.2.2
      have hz_mem : z ∈ ball := (mem_hammingBall_iff k u₀ z).mpr ⟨hz_len, hz_ham⟩
      have hqsp := queryBestOutside_spec hσ hlam words seed excl z
      have hj_out_w : (buildRankOf words.length sorted)[j]'(by
          rw [buildRankOf_size]; omega) ∉ excl := by
        have := (hrank_ne_iff j hj_lt).mpr hj_ne
        simpa [hrank_eq] using this
      obtain ⟨p, bestJ, hqeq, hple⟩ := hqsp.2 j (by omega) hj_out_w
      rw [hwords_getD j hj_lt] at hple
      have hm_lcpz : m ≤ List.lcpLen z (x.drop j) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp only [z, List.length_append, List.length_take]; omega, hlcp.2.1, ?_⟩
        dsimp only [z]
        rw [List.take_append_of_le_length (by simp only [List.length_take]; omega),
          List.take_take, Nat.min_self]
      have hm_p : m ≤ p := (le_min hm_lcpz hm_lam).trans hple
      have heval_eq : (eval z).1 = some (p, bestJ) := by simpa [eval, hredir_eq] using hqeq
      obtain ⟨q, hq, hpq⟩ := hfold.2.2.1 z hz_mem (p, bestJ) heval_eq
      simp only [hq, Option.getD_some]
      exact hm_p.trans hpq
  have hge_iff : (fast.1.getD (0, 0)).1 ≥ lam ↔ lam ≤ plcpHamming k x i := by omega
  have hredir_le : redir.buildSteps ≤ 8 := by
    have hcard : excl.card ≤ 1 := by
      dsimp only [excl]; split_ifs <;> simp
    have hst : redir.buildSteps ≤ 6 * excl.card + 2 := buildRedirectTable_steps_le x.length excl
    omega
  have hfast_steps : fast.2 = redir.buildSteps + (ball.map fun z => (eval z).2).sum := hfold.2.2.2
  have hqpos_eq : queryHammingPos σ k lam x sorted rankOf trie seed i =
      if (fast.1.getD (0, 0)).1 ≥ lam then
        ((fallbackHammingPos k x i).1, fast.2 + (fallbackHammingPos k x i).2)
      else (fast.1.getD (0, 0), fast.2) := rfl
  rw [hqpos_eq]
  by_cases hbig : (fast.1.getD (0, 0)).1 ≥ lam
  · have hfb := fallbackHammingPos_spec k x (i := i)
    have hplcp_big : lam ≤ plcpHamming k x i := hge_iff.mp hbig
    simp only [hbig, hplcp_big, ↓reduceIte]
    refine ⟨hfb.1, hfb.2, ?_⟩
    have hfb_st : (fallbackHammingPos k x i).2 = x.length * (x.length + 1) + 1 := rfl
    rw [hfb_st, hfast_steps]
    dsimp only [ball, eval, redir, excl] at hredir_le ⊢
    omega
  · have hplcp_lt : ¬ lam ≤ plcpHamming k x i := fun h => hbig (hge_iff.mpr h)
    simp only [hbig, hplcp_lt, ↓reduceIte, Nat.add_zero]
    refine ⟨by omega, ?_, ?_⟩
    · intro hlen2
      have hz0 : (x.drop i).take lam ∈ ball :=
        (mem_hammingBall_iff k _ _).mpr ⟨rfl, by simp⟩
      have hex : ∃ j < x.length, j ≠ i := by
        by_cases hi0 : i = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, by omega⟩
      obtain ⟨j0, hj0, hj0_ne⟩ := hex
      have hqsp := queryBestOutside_spec hσ hlam words seed excl ((x.drop i).take lam)
      have hj0_out_w : (buildRankOf words.length sorted)[j0]'(by
          rw [buildRankOf_size]; omega) ∉ excl := by
        have := (hrank_ne_iff j0 hj0).mpr hj0_ne
        simpa [hrank_eq] using this
      obtain ⟨p0, bj0, hq0, _⟩ := hqsp.2 j0 (by omega) hj0_out_w
      have heval0 : (eval ((x.drop i).take lam)).1 = some (p0, bj0) := by
        simpa [eval, hredir_eq] using hq0
      obtain ⟨q, hq, _⟩ := hfold.2.2.1 _ hz0 (p0, bj0) heval0
      obtain ⟨h1, h2, h3⟩ := hfold.1 q hq
      have hfst : (fast.1.getD (0, 0)).1 = q.1 := by rw [hq]; rfl
      have hsnd : (fast.1.getD (0, 0)).2 = q.2 := by rw [hq]; rfl
      rw [hfst, hsnd]
      exact ⟨h1, h2, h3⟩
    · rw [hfast_steps]
      dsimp only [ball, eval, redir, excl] at hredir_le ⊢
      omega

/-- Deterministic exactness of `solvePlcpHamming` for every input string `x` and hash seed `seed`
(`main.tex:343-391`). -/
theorem solvePlcpHamming_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    IsPlcpHammingSolution k x (solvePlcpHamming σ k lam x seed).plcpArr
      (solvePlcpHamming σ k lam x seed).posArr where
  len_plcp := by simp [solvePlcpHamming]
  len_pos := by simp [solvePlcpHamming]
  plcp_eq := by
    intro i hi
    simp only [solvePlcpHamming, List.getElem_map, List.getElem_range]
    exact (queryHammingPos_spec (k := k) hσ hlam x seed hi).1
  pos_valid := by
    intro i hi hlen2
    simp only [solvePlcpHamming, List.getElem_map, List.getElem_range]
    have hsp := (queryHammingPos_spec (k := k) hσ hlam x seed hi).2.1 hlen2
    have hle := le_lcpHamming_iff.mp hsp.2.2
    have hlen1 := hle.1; simp only [List.length_drop] at hlen1
    have hlen2' := hle.2.1; simp only [List.length_drop] at hlen2'
    refine ⟨hsp.1, hsp.2.1, hlen1, hlen2', ?_⟩
    rw [hammingListDist_eq_prefixCount (by simp [List.length_take, List.length_drop]; omega)]
    exact WithTop.coe_le_coe.mpr hle.2.2

private theorem solvePlcpHamming_steps_eq {σ k lam n : ℕ} (x : Fin n → Fin σ)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let W := Nat.clog 2 (σ + 1) * lam
    let words := (List.range n).map fun j => (toWord x).drop j
    let sorted := buildSortedPacked σ lam words
    let rankOf := buildRankOf n sorted
    let trie := buildYFastTrie W sorted seed
    (solvePlcpHamming σ k lam (toWord x) seed).steps =
      radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) + trie.buildSteps +
      ((List.range n).map fun i =>
        (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum := by
  dsimp only [solvePlcpHamming]
  rw [length_toWord, List.map_map]
  rfl

private theorem solvePlcpHamming_space_eq {σ k lam n : ℕ} (x : Fin n → Fin σ)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let W := Nat.clog 2 (σ + 1) * lam
    let words := (List.range n).map fun j => (toWord x).drop j
    let sorted := buildSortedPacked σ lam words
    let trie := buildYFastTrie W sorted seed
    (solvePlcpHamming σ k lam (toWord x) seed).extraSpace =
      max (radixSortSpace (max n 2) n) (trie.wordSpace + 2 * n + 4) := by
  dsimp only [solvePlcpHamming]
  rw [length_toWord]

/-- Number of positions `i < n` with `lam ≤ plcpHamming k x i` (`1 ≤ lam`) is at most
`2 * longPairsHamming k lam x`. -/
private theorem card_long_pos_hamming_le {σ n : ℕ} {k lam : ℕ} (hlam : 1 ≤ lam)
    (x : Fin n → Fin σ) :
    ((Finset.range n).filter fun i => lam ≤ plcpHamming k (toWord x) i).card ≤
      2 * longPairsHamming k lam x := by
  let S := (Finset.range n).filter fun i => lam ≤ plcpHamming k (toWord x) i
  let P := ((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2).filter fun p =>
    lam ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)
  have hsub : S ⊆ P.image Prod.fst ∪ P.image Prod.snd := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlam_le : lam ≤ plcpHamming k (toWord x) i := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj_lt_w, hj_ne, hij_ge⟩ := (le_plcpHamming_iff hlam).mp hlam_le
    have hj_lt : j < n := by simpa [length_toWord] using hj_lt_w
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt, Finset.mem_range.mpr hi_lt⟩,
          hlt⟩, ?_⟩
      rwa [lcpHamming_comm]
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩,
          hgt⟩, hij_ge⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (P.image Prod.fst) (P.image Prod.snd)
  have h3 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
  have h4 : (P.image Prod.snd).card ≤ P.card := Finset.card_image_le
  change S.card ≤ 2 * P.card
  omega

/-- Theorem `the:PLCP_new` under Hamming distance (`main.tex:250-252, 343-391`):
for any alphabet size `σ ≥ 2`, `solvePlcpHamming` solves `PLCP with k-Errors` deterministically
for every string `x` and hash seed `seed` in `O(n)` worst-case extra space and
`O(n * (c^k / k!) * log^k n * log log n)` average-case time over uniform random `x` and seed. -/
theorem theorem_plcp_new_hamming {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * lam
        (∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          IsPlcpHammingSolution k (toWord x)
            (solvePlcpHamming σ k lam (toWord x) seed).plcpArr
            (solvePlcpHamming σ k lam (toWord x) seed).posArr ∧
          ((solvePlcpHamming σ k lam (toWord x) seed).extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W
            (fun x seed => ((solvePlcpHamming σ k lam (toWord x) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longPairs_hamming_decay (σ := σ) hσ 3
  set b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  set CW : ℝ := (b : ℝ) * (α + 1)
  have hCW : 1 ≤ CW := by
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  set P0 : ℕ := Nat.ceil CW + 1
  set CQ : ℝ := 5 * Real.logb 2 (CW + 1) + 20
  have hCQ_pos : 0 < CQ := by
    have : 0 ≤ Real.logb 2 (CW + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set c : ℝ := 2 * (σ : ℝ) * (α + 2)
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
    nlinarith
  set Cbuild : ℝ := 6 * (P0 : ℝ) + 40 * CW + 55
  set Cs : ℝ := 25 * CW + 40
  set Ct : ℝ := Cbuild + CQ + 20
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n k hn hk hk_le
  dsimp only
  set lam := Nat.ceil (α * Real.logb σ n)
  set W := b * lam
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hlogσ_pos : 0 < Real.logb σ n := by
    have hσ_gt1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
    exact Real.logb_pos hσ_gt1 (by exact_mod_cast (by omega : 1 < n))
  have hlam_pos : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : α * Real.logb σ n ≤ 0 := by
      have := Nat.le_ceil (α * Real.logb σ n)
      simpa [lam, h0] using this
    nlinarith)
  have hlam_le : (lam : ℝ) ≤ (α + 1) * Real.logb 2 n := by
    have h1 := (Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by positivity)).le
    have h2 : Real.logb σ n ≤ Real.logb 2 n := logb_sigma_le_logb_two hσ hn
    nlinarith
  have hW_le : (W : ℝ) ≤ CW * Real.logb 2 n := by
    have : (W : ℝ) = (b : ℝ) * (lam : ℝ) := by simp [W]
    rw [this]; dsimp only [CW]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam_le (by positivity)
  have hW_pos : 1 ≤ W := Nat.mul_pos hb hlam_pos
  have hpasses : radixPasses n W ≤ P0 := radixPasses_le_const hn hW_le
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  have hreg := regime_factorial_domination hn hk hk_le
  have hbase_eq : max n 2 = n := by omega
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ c ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      have : (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
          c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) := by ring
      rw [this]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  constructor
  · intro x seed
    refine ⟨solvePlcpHamming_spec (by omega) hlam_pos (toWord x) seed, ?_⟩
    set words := (List.range n).map fun j => (toWord x).drop j
    set sorted := buildSortedPacked σ lam words
    have hsorted_sz : sorted.size = n := by rw [buildSortedPacked_size]; simp [words]
    have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
      (buildSortedPacked_sorted σ lam words) seed
    have hsp_trie : (buildYFastTrie W sorted seed).wordSpace ≤ 20 * n + 25 * W + 28 := by
      simpa [hsorted_sz] using htrie.2
    have hsp_radix : radixSortSpace (max n 2) n = 3 * n := radixSortSpace_max_self (by omega)
    have hsp_eq := solvePlcpHamming_space_eq (σ := σ) (k := k) (lam := lam) x seed
    have hextra : (solvePlcpHamming σ k lam (toWord x) seed).extraSpace ≤
        22 * n + 25 * W + 32 := by
      rw [hsp_eq, hsp_radix]
      dsimp only [W, b, sorted, words] at hsp_trie ⊢
      exact max_le (by omega) (by omega)
    have hextraR : ((solvePlcpHamming σ k lam (toWord x) seed).extraSpace : ℝ) ≤
        22 * (n : ℝ) + 25 * (W : ℝ) + 32 := by exact_mod_cast hextra
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [Cs]
    nlinarith
  · let qlist (x : Fin n → Fin σ) : List (ℕ × List (Fin σ)) :=
      (List.range n).flatMap fun i =>
        (hammingBall k (((toWord x).drop i).take lam)).map fun z => (i, z)
    let qcost (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))) (iz : ℕ × List (Fin σ)) : ℝ :=
      let words := (List.range n).map fun j => (toWord x).drop j
      let sorted := buildSortedPacked σ lam words
      let rankOf := buildRankOf n sorted
      let trie := buildYFastTrie W sorted seed
      let excl : Finset ℕ := if hi' : iz.1 < rankOf.size then {rankOf[iz.1]'hi'} else ∅
      ((queryBestOutside σ lam sorted trie seed (buildRedirectTable n excl) iz.2).2 : ℝ)
    have hstep_le : ∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solvePlcpHamming σ k lam (toWord x) seed).steps : ℝ) ≤
          Cbuild * (n : ℝ) + ((qlist x).map (qcost x seed)).sum +
            (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1) := by
      intro x seed
      set words := (List.range n).map fun j => (toWord x).drop j
      set sorted := buildSortedPacked σ lam words
      set rankOf := buildRankOf n sorted
      set trie := buildYFastTrie W sorted seed
      have hsorted_sz : sorted.size = n := by rw [buildSortedPacked_size]; simp [words]
      have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
        (buildSortedPacked_sorted σ lam words) seed
      have hbuild_nat : radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) +
          trie.buildSteps ≤ P0 * (5 * n + 1) + 1 + (2 * n + 1) + (28 * n + 40 * W + 40) := by
        have hr : radixSortSteps (max n 2) (radixPasses n W) n ≤ P0 * (5 * n + 1) + 1 := by
          rw [hbase_eq]
          exact radixSortSteps_le_of_le le_rfl hpasses
        have ht : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by simpa [hsorted_sz] using htrie.1
        omega
      have hper_le :
          (((List.range n).map fun i =>
              (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) ≤
            8 * (n : ℝ) + ((qlist x).map (qcost x seed)).sum +
              (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1) := by
        have hlist_sum_le : ∀ (is : List ℕ), (∀ i ∈ is, i < n) →
            ((is.map fun i =>
              (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℕ) ≤
            8 * is.length +
            ((is.flatMap fun i => (hammingBall k (((toWord x).drop i).take lam)).map fun z =>
              (queryBestOutside σ lam sorted trie seed
                (buildRedirectTable n
                  (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).sum) +
            ((is.filter fun i => decide (lam ≤ plcpHamming k (toWord x) i)).length) *
              (n * (n + 1) + 1) := by
          intro is
          induction is with
          | nil => intro _; simp
          | cons i is ih =>
            intro his
            have hi : i < n := his i List.mem_cons_self
            have hq := (queryHammingPos_spec (k := k) (by omega) hlam_pos (toWord x) seed
              (by simpa [length_toWord] using hi)).2.2
            simp only [length_toWord] at hq
            have hih := ih fun j hj => his j (List.mem_cons_of_mem _ hj)
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
              List.sum_append, List.filter_cons]
            by_cases hlong : lam ≤ plcpHamming k (toWord x) i
            · simp only [hlong, ↓reduceIte, decide_true, List.length_cons] at hq ⊢
              dsimp only [words, sorted, rankOf, trie, W, b] at hih ⊢
              nlinarith
            · simp only [hlong, ↓reduceIte, decide_false, Bool.false_eq_true] at hq ⊢
              dsimp only [words, sorted, rankOf, trie, W, b] at hih ⊢
              omega
        have hnat := hlist_sum_le (List.range n) (fun _ h => List.mem_range.mp h)
        have hfilt_card : ((List.range n).filter fun i =>
            decide (lam ≤ plcpHamming k (toWord x) i)).length ≤
            2 * longPairsHamming k lam x := by
          have h1 : ((List.range n).filter fun i =>
              decide (lam ≤ plcpHamming k (toWord x) i)).length =
              ((Finset.range n).filter fun i => lam ≤ plcpHamming k (toWord x) i).card := by
            rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
            congr 1; ext a; simp
          rw [h1]
          exact card_long_pos_hamming_le hlam_pos x
        have hqeq : (((List.range n).flatMap fun i =>
            (hammingBall k (((toWord x).drop i).take lam)).map fun z =>
              (queryBestOutside σ lam sorted trie seed
                (buildRedirectTable n
                  (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).sum : ℝ) =
            ((qlist x).map (qcost x seed)).sum := by
          have hmap : (qlist x).map (qcost x seed) =
              ((List.range n).flatMap fun i =>
                (hammingBall k (((toWord x).drop i).take lam)).map fun z =>
                  (queryBestOutside σ lam sorted trie seed
                    (buildRedirectTable n
                      (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).map
                (fun t : ℕ => (t : ℝ)) := by
            simp [qlist, qcost, List.map_flatMap, List.map_map, Function.comp_def, words, sorted,
              rankOf, trie]
          rw [hmap, ← Nat.cast_list_sum]
        have hnat' : ((List.range n).map fun i =>
            (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum ≤
            8 * n +
            ((List.range n).flatMap fun i =>
              (hammingBall k (((toWord x).drop i).take lam)).map fun z =>
                (queryBestOutside σ lam sorted trie seed
                  (buildRedirectTable n
                    (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).sum +
            2 * longPairsHamming k lam x * (n * (n + 1) + 1) := by
          simp only [List.length_range] at hnat
          exact hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hfilt_card) _)
        have hR : (((List.range n).map fun i =>
            (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) ≤
            ((8 * n : ℕ) : ℝ) +
            (((List.range n).flatMap fun i =>
              (hammingBall k (((toWord x).drop i).take lam)).map fun z =>
                (queryBestOutside σ lam sorted trie seed
                  (buildRedirectTable n
                    (if hi' : i < rankOf.size then {rankOf[i]'hi'} else ∅)) z).2).sum : ℝ) +
            ((2 * longPairsHamming k lam x * (n * (n + 1) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat'
        rw [hqeq] at hR
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hR
        linarith
      have hsolve_nat := solvePlcpHamming_steps_eq (σ := σ) (k := k) (lam := lam) x seed
      have hsolve : ((solvePlcpHamming σ k lam (toWord x) seed).steps : ℝ) =
          ((radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) + trie.buildSteps : ℕ) : ℝ) +
          (((List.range n).map fun i =>
            (queryHammingPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) := by
        rw [hsolve_nat, Nat.cast_add]
      rw [hsolve]
      have hbuildR : ((radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) +
          trie.buildSteps : ℕ) : ℝ) ≤
          (P0 : ℝ) * (5 * (n : ℝ) + 1) + 1 + (2 * (n : ℝ) + 1) +
            (28 * (n : ℝ) + 40 * (W : ℝ) + 40) := by exact_mod_cast hbuild_nat
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hP0_nn : (0 : ℝ) ≤ P0 := by positivity
      dsimp only [Cbuild]
      nlinarith
    have hqlist_len : ∀ x : Fin n → Fin σ,
        ((qlist x).length : ℝ) ≤ (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro x
      have hlen_each : ∀ i ∈ List.range n,
          (hammingBall k (((toWord x).drop i).take lam)).length * k.factorial ≤
            (2 * σ * (lam + k)) ^ k := by
        intro i _
        have h1 := hammingBall_length_factorial_le (by omega : 1 ≤ σ) k
          (((toWord x).drop i).take lam)
        have htk : (((toWord x).drop i).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hsum_nat : (qlist x).length * k.factorial ≤ n * (2 * σ * (lam + k)) ^ k := by
        have hflat : (qlist x).length =
            ((List.range n).map fun i =>
              (hammingBall k (((toWord x).drop i).take lam)).length).sum := by
          simp [qlist, List.length_flatMap]
        rw [hflat]
        have hmul : ∀ (ls : List ℕ) (f : ℕ → ℕ) (B : ℕ),
            (∀ i ∈ ls, f i * k.factorial ≤ B) → (ls.map f).sum * k.factorial ≤ ls.length * B := by
          intro ls f B hB
          induction ls with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := hB a List.mem_cons_self
            have h2 := ih fun j hj => hB j (List.mem_cons_of_mem _ hj)
            omega
        simpa using hmul (List.range n)
          (fun i => (hammingBall k (((toWord x).drop i).take lam)).length)
          ((2 * σ * (lam + k)) ^ k) hlen_each
      have hbase_le : (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        dsimp only [c]
        have : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by linarith [hlam_le, hreg.1]
        have h2σ : (0 : ℝ) ≤ 2 * (σ : ℝ) := by positivity
        nlinarith
      have hsumR : ((qlist x).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : ((qlist x).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity))
      rw [mul_pow] at hsumR
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      calc
        ((qlist x).length : ℝ)
            ≤ (n : ℝ) * (c ^ k * (Real.logb 2 n) ^ k) / (k.factorial : ℝ) :=
          (le_div_iff₀ hfac_pos).mpr hsumR
        _ = (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    have hq_exp : jointExpect σ n W (fun x seed => ((qlist x).map (qcost x seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ n W qlist qcost (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun x iz _ => (expected_queryBestOutside_cost_le (by omega) hlam_pos _ _ iz.2).trans
          (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ n (fun x =>
            ((qlist x).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ n (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun x => ?_
        have hmul := mul_le_mul_of_nonneg_right (hqlist_len x)
          (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by positivity)
        linarith
      simpa [stringExpect_const] using hconst
    have hfb_exp : jointExpect σ n W (fun x _ =>
        (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1)) ≤ 20 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hfac : (2 : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) + 1) ≤ 5 * (n : ℝ) ^ 2 := by
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have h1 : stringExpect σ n (fun x =>
            (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1)) ≤
          (5 * (n : ℝ) ^ 2) * stringExpect σ n (fun x => (longPairsHamming k lam x : ℝ)) := by
        rw [← stringExpect_const_mul]
        refine stringExpect_mono fun x => ?_
        have hnn : (0 : ℝ) ≤ (longPairsHamming k lam x : ℝ) := by positivity
        nlinarith
      have h2 := hdecay hn hk hk_le
      have h3 : (5 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 3) ≤ 20 * (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hpow : (5 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 3) = 20 / (n : ℝ) := by field_simp; ring
        rw [hpow]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hdiv : 20 / (n : ℝ) ≤ 20 := div_le_self (by norm_num) hn1
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
    have hdom_mul : (Cbuild + 20) * (n : ℝ) ≤ (Cbuild + 20) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ n W (fun x seed => ((solvePlcpHamming σ k lam (toWord x) seed).steps : ℝ))
          ≤ jointExpect σ n W (fun x seed =>
              (Cbuild * (n : ℝ) + ((qlist x).map (qcost x seed)).sum) +
                (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1)) :=
        jointExpect_le σ n W hstep_le
      _ = Cbuild * (n : ℝ) +
            jointExpect σ n W (fun x seed => ((qlist x).map (qcost x seed)).sum) +
            jointExpect σ n W (fun x _ =>
              (2 * (longPairsHamming k lam x : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) + 1)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_const]
      _ ≤ (Cbuild + 20) * (n : ℝ) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (Cbuild + 20) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

/-- Theorem `the:PLCP_old` (`main.tex:244-246`): `PLCP with k-Errors` for
`1 ≤ k ≤ log_2 n / log_2(log_2 n)` can be solved in average-case time
`O(n * (σ * R)^k * (log log n)^2)`, where `R = ⌈(k + 2) * (log_σ n + 1)⌉`, using `O(n)` extra
space. -/
theorem theorem_plcp_old_of_new {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let R := Nat.ceil (((k + 2 : ℕ) : ℝ) * (Real.logb σ n + 1))
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * lam
        (∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          IsPlcpHammingSolution k (toWord x)
            (solvePlcpHamming σ k lam (toWord x) seed).plcpArr
            (solvePlcpHamming σ k lam (toWord x) seed).posArr ∧
          ((solvePlcpHamming σ k lam (toWord x) seed).extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W
            (fun x seed => ((solvePlcpHamming σ k lam (toWord x) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * ((σ : ℝ) * (R : ℝ)) ^ k * (Real.logb 2 (Real.logb 2 n)) ^ 2 := by
  obtain ⟨c, hc, Ct, hCt, Cs, hCs, α, hα, hmain⟩ := theorem_plcp_new_hamming (σ := σ) hσ
  set c' := max c 1
  have hc' : 1 ≤ c' := le_max_right c 1
  refine ⟨Ct * c' ^ c', mul_pos hCt (Real.rpow_pos_of_pos (by linarith) _), Cs, hCs, α, hα, ?_⟩
  intro n k hn hk hk_le
  dsimp only
  obtain ⟨hdet, hexp⟩ := hmain hn hk hk_le
  refine ⟨hdet, ?_⟩
  set R := Nat.ceil (((k + 2 : ℕ) : ℝ) * (Real.logb σ n + 1))
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hfac : c ^ k / (k.factorial : ℝ) ≤ c' ^ c' := by
    have h1 : c ^ k / (k.factorial : ℝ) ≤ c' ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left c 1) k) (by positivity)
    exact h1.trans (remark_factorial_bound hc' k)
  have hlogσ_le_σ : Real.logb 2 σ ≤ (σ : ℝ) := by
    have hlt : σ < 2 ^ σ := Nat.lt_two_pow_self
    have hltR : (σ : ℝ) < (2 : ℝ) ^ σ := by exact_mod_cast hlt
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity : (0 : ℝ) < σ) hltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact h.le
  have hlog2_le_σR : Real.logb 2 n ≤ (σ : ℝ) * (R : ℝ) := by
    have hσ_gt1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
    have hlogσ_pos : 0 < Real.logb σ n :=
      Real.logb_pos hσ_gt1 (by exact_mod_cast (by omega : 1 < n))
    have hchange : Real.logb 2 n = Real.logb 2 σ * Real.logb σ n := by
      simp only [Real.logb]
      have hne : Real.log σ ≠ 0 := (Real.log_pos hσ_gt1).ne'
      field_simp
    have hR_ge : Real.logb σ n ≤ (R : ℝ) := by
      have h1 : Real.logb σ n ≤ ((k + 2 : ℕ) : ℝ) * (Real.logb σ n + 1) := by
        have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        nlinarith
      exact h1.trans (Nat.le_ceil _)
    calc
      Real.logb 2 n = Real.logb 2 σ * Real.logb σ n := hchange
      _ ≤ (σ : ℝ) * (R : ℝ) := mul_le_mul hlogσ_le_σ hR_ge hlogσ_pos.le (by positivity)
  have hll_sq : Real.logb 2 (Real.logb 2 n) ≤ (Real.logb 2 (Real.logb 2 n)) ^ 2 := by nlinarith
  have hlogn_nn : 0 ≤ Real.logb 2 n := by linarith
  have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 n) := by linarith
  calc
    jointExpect σ n _ _
        ≤ Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := hexp
    _ ≤ Ct * (n : ℝ) * (c' ^ c') * ((σ : ℝ) * (R : ℝ)) ^ k *
            (Real.logb 2 (Real.logb 2 n)) ^ 2 := by gcongr
    _ = (Ct * c' ^ c') * (n : ℝ) * ((σ : ℝ) * (R : ℝ)) ^ k *
            (Real.logb 2 (Real.logb 2 n)) ^ 2 := by ring

end HammingAlgorithm

end Papers.arxiv_1801_04425
