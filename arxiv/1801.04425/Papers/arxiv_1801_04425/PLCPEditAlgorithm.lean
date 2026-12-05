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

public import Papers.arxiv_1801_04425.PLCPAlgorithm

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Edit-Distance Algorithm for `PLCP with k-Errors` and Remark Bound

This module constructs and verifies the concrete Levenshtein edit-distance algorithm
`solvePlcpEdit` (`main.tex:405-417`), combining:

- `editBall` neighborhood queries with `p + del - ins` recovery (`main.tex:413`),
- `O(k)` run-skipping exclusion-window redirection (`main.tex:414-415`), and
- `landauVishkinLcpEdit` fallback (`main.tex:416`, Fig. 2).

Main results:

- `solvePlcpEdit_spec`: deterministic exactness (`IsPlcpEditSolution`) for every input string and
  every hash seed.
- `theorem_plcp_new_edit`: Theorem `the:PLCP_new` (`main.tex:250-252, 405-417`) under edit
  distance in average-case time `O(n * (c^k / k!) * log^k n * log log n)` and `O(n)` extra space.
- `theorem_plcp_new_remark_bound`: Remark (`main.tex:393-395`) bound
  `O(n * log^k n * log log n)` for both Hamming and Edit distance.
-/

public section

namespace Papers.arxiv_1801_04425

section EditAlgorithm

/-- Fallback exact Landau–Vishkin scan for position `i` when `plcpEdit k x i ≥ lam`: scans all
`j < |x|` with `¬ exclWindow i k j` using `landauVishkinLcpEdit`, costing
`≤ n * (1 + k * (2k + 1)) * (n + 1)` steps and `2k + 1` extra space (`main.tex:416`). -/
def fallbackEditPos {σ : ℕ} (k : ℕ) (x : List (Fin σ)) (i : ℕ) : (ℕ × ℕ) × ℕ :=
  let best := (List.range x.length).foldl
    (fun acc j =>
      if exclWindow i k j then acc
      else bestOptCand acc (some (landauVishkinLcpEdit k (x.drop i) (x.drop j), j)))
    none
  (best.getD (0, 0), x.length * (landauVishkinLceQueries k * (x.length + 1)) + 1)

private theorem fallbackEditPos_spec {σ : ℕ} (k : ℕ) (x : List (Fin σ)) {i : ℕ} :
    let res := (fallbackEditPos k x i).1
    res.1 = plcpEdit k x i ∧
      ((∃ j < x.length, ¬ exclWindow i k j) →
        res.2 < x.length ∧ ¬ exclWindow i k res.2 ∧
        res.1 ≤ lcpEdit k (x.drop i) (x.drop res.2)) := by
  dsimp only [fallbackEditPos]
  let step : Option (ℕ × ℕ) → ℕ → Option (ℕ × ℕ) := fun acc j =>
    if exclWindow i k j then acc
    else bestOptCand acc (some (landauVishkinLcpEdit k (x.drop i) (x.drop j), j))
  have hfold : ∀ (js : List ℕ) (init : Option (ℕ × ℕ)),
      (∀ p, init = some p → p.2 < x.length ∧ ¬ exclWindow i k p.2 ∧
        p.1 = lcpEdit k (x.drop i) (x.drop p.2)) →
      (∀ j ∈ js, j < x.length) →
      let out := js.foldl step init
      (∀ p, out = some p → p.2 < x.length ∧ ¬ exclWindow i k p.2 ∧
        p.1 = lcpEdit k (x.drop i) (x.drop p.2)) ∧
      (∀ p, init = some p → ∃ q, out = some q ∧ p.1 ≤ q.1) ∧
      (∀ j ∈ js, ¬ exclWindow i k j →
        ∃ q, out = some q ∧ lcpEdit k (x.drop i) (x.drop j) ≤ q.1) := by
    intro js
    induction js with
    | nil =>
      intro init hinit _
      exact ⟨hinit, fun p hp => ⟨p, hp, le_rfl⟩, fun _ hj => by simp at hj⟩
    | cons j js ih =>
      intro init hinit hjs
      have hj_lt : j < x.length := hjs j List.mem_cons_self
      have hlv : landauVishkinLcpEdit k (x.drop i) (x.drop j) =
          lcpEdit k (x.drop i) (x.drop j) := landauVishkinLcpEdit_eq k _ _
      have hnext_sound : ∀ p, step init j = some p →
          p.2 < x.length ∧ ¬ exclWindow i k p.2 ∧ p.1 = lcpEdit k (x.drop i) (x.drop p.2) := by
        intro p hp
        dsimp only [step] at hp
        split_ifs at hp with hex
        · exact hinit p hp
        · rcases bestOptCand_mem hp with h1 | h2
          · exact hinit p h1
          · injection h2 with h2; subst h2; exact ⟨hj_lt, hex, hlv⟩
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
              lcpEdit k (x.drop i) (x.drop j') ≤ p'.1 := by
            dsimp only [step]
            simp only [hj'ne, ↓reduceIte, hlv]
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
        exact le_plcpEdit_of_not_excl hp_lt hp_ne
    · rw [plcpEdit_le_iff]
      intro j hj hne
      obtain ⟨q, hq, hle⟩ := hres.2.2 j (List.mem_range.mpr hj) hne
      simpa [hq] using hle
  · rintro ⟨j0, hj0, hj0_ne⟩
    obtain ⟨q, hq, _⟩ := hres.2.2 j0 (List.mem_range.mpr hj0) hj0_ne
    obtain ⟨hq1, hq2, hq3⟩ := hres.1 q hq
    simp only [hq, Option.getD_some]
    exact ⟨hq1, hq2, le_of_eq hq3⟩

/-- Per-position Edit $y$-fast trie search over `editBall k ((x.drop i).take lam)` with
`p + del - ins` recovery (`main.tex:413`) and `O(k)` window redirection (`main.tex:414-415`). -/
def queryEditPos (σ k lam : ℕ) (x : List (Fin σ))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (i : ℕ) : (ℕ × ℕ) × ℕ :=
  let excl : Finset ℕ :=
    ((Finset.range x.length).filter (exclWindow i k)).image fun j => rankOf.getD j 0
  let redir := buildRedirectTable x.length excl
  let ball := editBall k ((x.drop i).take lam)
  let init : Option (ℕ × ℕ) × ℕ := (none, redir.buildSteps)
  let fast := ball.foldl
    (fun acc nb =>
      let qres := queryBestOutside σ (lam + k) sorted trie seed redir nb.word
      let cand := qres.1.map fun p => (p.1 + nb.del - nb.ins, p.2)
      (bestOptCand acc.1 cand, acc.2 + qres.2))
    init
  let fastPair := fast.1.getD (0, 0)
  if fastPair.1 ≥ lam then
    let fb := fallbackEditPos k x i
    (fb.1, fast.2 + fb.2)
  else
    (fastPair, fast.2)

/-- Complete concrete Edit-distance `PLCP with k-Errors` algorithm (`main.tex:405-417`). -/
def solvePlcpEdit (σ k lam : ℕ) (x : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) : PlcpRunResult :=
  let n := x.length
  let lam' := lam + k
  let W := Nat.clog 2 (σ + 1) * lam'
  let words := (List.range n).map fun j => x.drop j
  let sorted := buildSortedPacked σ lam' words
  let rankOf := buildRankOf n sorted
  let trie := buildYFastTrie W sorted seed
  let base := max n 2
  let buildSteps := radixSortSteps base (radixPasses n W) n + (2 * n + 1) + trie.buildSteps
  let perPos := (List.range n).map fun i =>
    queryEditPos σ k lam x sorted rankOf trie seed i
  let plcpArr := perPos.map fun r => r.1.1
  let posArr := perPos.map fun r => r.1.2
  let querySteps := (perPos.map Prod.snd).sum
  let extraSpace := max (radixSortSpace base n)
    (trie.wordSpace + 2 * n + landauVishkinSpace k + 4)
  ⟨plcpArr, posArr, buildSteps + querySteps, extraSpace⟩

private theorem card_exclWindow_le (n i k : ℕ) :
    ((Finset.range n).filter (exclWindow i k)).card ≤ 2 * k + 1 := by
  have hsub : (Finset.range n).filter (exclWindow i k) ⊆ Finset.Icc (i - k) (i + k) := by
    intro j hj
    exact exclWindow_mem_Icc (Finset.mem_filter.mp hj).2
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  omega

/-- Deterministic exactness and step bound of `queryEditPos` for every string and seed. -/
private theorem queryEditPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1)))
    {i : ℕ} (_hi : i < x.length) :
    let lam' := lam + k
    let words := (List.range x.length).map fun j => x.drop j
    let sorted := buildSortedPacked σ lam' words
    let rankOf := buildRankOf x.length sorted
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
    let res := queryEditPos σ k lam x sorted rankOf trie seed i
    res.1.1 = plcpEdit k x i ∧
      ((∃ j < x.length, ¬ exclWindow i k j) →
        res.1.2 < x.length ∧ ¬ exclWindow i k res.1.2 ∧
        res.1.1 ≤ lcpEdit k (x.drop i) (x.drop res.1.2)) ∧
      res.2 ≤ (12 * k + 8) + ((editBall k ((x.drop i).take lam)).map fun nb =>
          (queryBestOutside σ lam' sorted trie seed
            (buildRedirectTable x.length
              (((Finset.range x.length).filter (exclWindow i k)).image
                fun j => rankOf.getD j 0)) nb.word).2).sum +
        if lam ≤ plcpEdit k x i then
          x.length * (landauVishkinLceQueries k * (x.length + 1)) + 1
        else 0 := by
  dsimp only
  let lam' := lam + k
  have hlam' : 1 ≤ lam' := by omega
  let words := (List.range x.length).map fun j => x.drop j
  have hwords_len : words.length = x.length := by simp [words]
  have hwords_getD : ∀ j, j < x.length → words.getD j [] = x.drop j := by
    intro j hj
    have hj' : j < words.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simp [words]
  let sorted := buildSortedPacked σ lam' words
  let rankOf := buildRankOf x.length sorted
  have hrank_sz : rankOf.size = x.length := buildRankOf_size x.length sorted
  have hrank_eq : rankOf = buildRankOf words.length sorted := by rw [hwords_len]
  let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
  set excl : Finset ℕ :=
    ((Finset.range x.length).filter (exclWindow i k)).image fun j => rankOf.getD j 0
  set redir := buildRedirectTable x.length excl
  have hredir_eq : redir = buildRedirectTable words.length excl := by rw [hwords_len]
  have hbij := buildRankOf_bijective σ lam' words
  have hrank_inj : ∀ j₁ j₂ (h1 : j₁ < x.length) (h2 : j₂ < x.length),
      rankOf[j₁]'(by omega) = rankOf[j₂]'(by omega) → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    obtain ⟨r1, hr1, hs1, hq1⟩ := hbij.2 j₁ (by omega)
    obtain ⟨r2, hr2, hs2, hq2⟩ := hbij.2 j₂ (by omega)
    have hr1' : rankOf[j₁]'(by omega) = r1 := by simpa [hrank_eq] using hq1
    have hr2' : rankOf[j₂]'(by omega) = r2 := by simpa [hrank_eq] using hq2
    have hrr : r1 = r2 := by omega
    subst hrr; exact hs1.symm.trans hs2
  have hrank_getD : ∀ j (hj : j < x.length), rankOf.getD j 0 = rankOf[j]'(by omega) := by
    intro j hj
    have hj' : j < rankOf.size := by omega
    simp [Array.getD, hj']
  have hrank_ne_iff : ∀ j (hj : j < x.length),
      (rankOf[j]'(by omega)) ∉ excl ↔ ¬ exclWindow i k j := by
    intro j hj
    simp only [excl, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hnot hex
      apply hnot
      exact ⟨j, ⟨hj, hex⟩, hrank_getD j hj⟩
    · rintro hnot ⟨j', ⟨hj'_lt, hj'_ex⟩, hj'_eq⟩
      rw [hrank_getD j' hj'_lt] at hj'_eq
      have hjeq := hrank_inj j' j hj'_lt hj hj'_eq
      subst hjeq
      exact hnot hj'_ex
  set ball := editBall k ((x.drop i).take lam)
  let eval : EditNeighbor σ → Option (ℕ × ℕ) × ℕ := fun nb =>
    let qres := queryBestOutside σ lam' sorted trie seed redir nb.word
    (qres.1.map fun p => (p.1 + nb.del - nb.ins, p.2), qres.2)
  let P : ℕ × ℕ → Prop := fun p =>
    p.2 < x.length ∧ ¬ exclWindow i k p.2 ∧ p.1 ≤ lcpEdit k (x.drop i) (x.drop p.2)
  have hball_sound : ∀ nb ∈ ball, ∀ p, (eval nb).1 = some p → P p := by
    intro nb hnb p hp
    dsimp only [eval] at hp
    cases hq : (queryBestOutside σ lam' sorted trie seed redir nb.word).1 with
    | none => rw [hq] at hp; simp at hp
    | some q0 =>
      rw [hq] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      subst hp
      have hqsp := queryBestOutside_spec hσ hlam' words seed excl nb.word
      obtain ⟨hj_w, hj_excl, hq0_eq⟩ := hqsp.1 q0.1 q0.2 (by simpa [hredir_eq] using hq)
      have hj_lt : q0.2 < x.length := by omega
      have hj_excl' : rankOf[q0.2]'(by omega) ∉ excl := by simpa [hrank_eq] using hj_excl
      have hj_out : ¬ exclWindow i k q0.2 := (hrank_ne_iff q0.2 hj_lt).mp hj_excl'
      have hq0_lcp : q0.1 ≤ List.lcpLen nb.word (x.drop q0.2) := by
        rw [hq0_eq, hwords_getD q0.2 hj_lt]; exact min_le_left _ _
      have hpre := List.le_lcpLen_iff.mp hq0_lcp
      have htk_eq : (x.drop i).take lam = (x.drop i).take (min lam (x.drop i).length) := by
        by_cases hle : lam ≤ (x.drop i).length
        · rw [Nat.min_eq_left hle]
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_length]
      have hnb' : nb ∈ editBall k ((x.drop i).take (min lam (x.drop i).length)) := by
        rwa [← htk_eq]
      have hrec := editBall_recovery_sound (min_le_right lam (x.drop i).length) hnb'
        hpre.1 hpre.2.1 hpre.2.2
      exact ⟨hj_lt, hj_out, hrec⟩
  have hfold := foldl_bestOptCand_spec eval P ball (none, redir.buildSteps)
    (fun _ h => by simp at h) hball_sound
  set fast := ball.foldl (fun acc nb =>
    let qres := queryBestOutside σ lam' sorted trie seed redir nb.word
    let cand := qres.1.map fun p => (p.1 + nb.del - nb.ins, p.2)
    (bestOptCand acc.1 cand, acc.2 + qres.2)) (none, redir.buildSteps)
  have hfast_le : (fast.1.getD (0, 0)).1 ≤ plcpEdit k x i := by
    cases hf : fast.1 with
    | none => simp
    | some p =>
      obtain ⟨h1, h2, h3⟩ := hfold.1 p hf
      simp only [Option.getD_some]
      exact h3.trans (Finset.le_sup (f := fun j => lcpEdit k (x.drop i) (x.drop j))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩))
  have hfast_ge : min (plcpEdit k x i) lam ≤ (fast.1.getD (0, 0)).1 := by
    set m := min (plcpEdit k x i) lam
    by_cases hm0 : m = 0
    · rw [hm0]; exact Nat.zero_le _
    · obtain ⟨j, hj_lt, hj_out, hm_le⟩ :=
        (le_plcpEdit_iff (by omega : 1 ≤ m)).mp (min_le_left _ _)
      have hm_lam : m ≤ lam := min_le_right _ _
      obtain ⟨nb, hnb, hrec_ge⟩ := editBall_complete hm_lam hm_le
      have hlen_nb : nb.word.length ≤ lam' := by
        have h1 := editBall_word_length_le hnb
        simp only [List.length_take] at h1; omega
      have hqsp := queryBestOutside_spec hσ hlam' words seed excl nb.word
      have hj_out_w : (buildRankOf words.length sorted)[j]'(by
          rw [buildRankOf_size]; omega) ∉ excl := by
        have := (hrank_ne_iff j hj_lt).mpr hj_out
        simpa [hrank_eq] using this
      obtain ⟨p, bestJ, hqeq, hple⟩ := hqsp.2 j (by omega) hj_out_w
      rw [hwords_getD j hj_lt] at hple
      have hmin_le_p : min (List.lcpLen nb.word (x.drop j)) nb.word.length ≤ p :=
        (min_le_min_left _ hlen_nb).trans hple
      have hqeq' : (queryBestOutside σ lam' sorted trie seed redir nb.word).1 =
          some (p, bestJ) := by simpa [hredir_eq] using hqeq
      have heval_eq : (eval nb).1 = some (p + nb.del - nb.ins, bestJ) := by
        simp [eval, hqeq']
      obtain ⟨q, hq, hle⟩ := hfold.2.2.1 nb hnb _ heval_eq
      simp only [hq, Option.getD_some]
      omega
  have hge_iff : (fast.1.getD (0, 0)).1 ≥ lam ↔ lam ≤ plcpEdit k x i := by omega
  have hredir_le : redir.buildSteps ≤ 12 * k + 8 := by
    have hcard : excl.card ≤ 2 * k + 1 :=
      Finset.card_image_le.trans (card_exclWindow_le x.length i k)
    have hst : redir.buildSteps ≤ 6 * excl.card + 2 := buildRedirectTable_steps_le x.length excl
    omega
  have hfast_steps : fast.2 = redir.buildSteps + (ball.map fun nb => (eval nb).2).sum := hfold.2.2.2
  have hqpos_eq : queryEditPos σ k lam x sorted rankOf trie seed i =
      if (fast.1.getD (0, 0)).1 ≥ lam then
        ((fallbackEditPos k x i).1, fast.2 + (fallbackEditPos k x i).2)
      else (fast.1.getD (0, 0), fast.2) := rfl
  rw [hqpos_eq]
  by_cases hbig : (fast.1.getD (0, 0)).1 ≥ lam
  · have hfb := fallbackEditPos_spec k x (i := i)
    have hplcp_big : lam ≤ plcpEdit k x i := hge_iff.mp hbig
    simp only [hbig, hplcp_big, ↓reduceIte]
    refine ⟨hfb.1, hfb.2, ?_⟩
    have hfb_st : (fallbackEditPos k x i).2 =
        x.length * (landauVishkinLceQueries k * (x.length + 1)) + 1 := rfl
    rw [hfb_st, hfast_steps]
    dsimp only [ball, eval, redir, excl, lam', words, sorted, rankOf, trie] at hredir_le ⊢
    omega
  · have hplcp_lt : ¬ lam ≤ plcpEdit k x i := fun h => hbig (hge_iff.mpr h)
    simp only [hbig, hplcp_lt, ↓reduceIte, Nat.add_zero]
    refine ⟨by omega, ?_, ?_⟩
    · rintro ⟨j0, hj0, hj0_out⟩
      have hnb0 : (⟨(x.drop i).take lam, 0, 0⟩ : EditNeighbor σ) ∈ ball :=
        self_mem_editBall k ((x.drop i).take lam)
      have hqsp := queryBestOutside_spec hσ hlam' words seed excl ((x.drop i).take lam)
      have hj0_out_w : (buildRankOf words.length sorted)[j0]'(by
          rw [buildRankOf_size]; omega) ∉ excl := by
        have := (hrank_ne_iff j0 hj0).mpr hj0_out
        simpa [hrank_eq] using this
      obtain ⟨p0, bj0, hq0, _⟩ := hqsp.2 j0 (by omega) hj0_out_w
      have hq0' : (queryBestOutside σ lam' sorted trie seed redir
          ((x.drop i).take lam)).1 = some (p0, bj0) := by simpa [hredir_eq] using hq0
      have heval0 : (eval ⟨(x.drop i).take lam, 0, 0⟩).1 = some (p0 + 0 - 0, bj0) := by
        simp [eval, hq0']
      obtain ⟨q, hq, _⟩ := hfold.2.2.1 _ hnb0 _ heval0
      obtain ⟨h1, h2, h3⟩ := hfold.1 q hq
      have hfst : (fast.1.getD (0, 0)).1 = q.1 := by rw [hq]; rfl
      have hsnd : (fast.1.getD (0, 0)).2 = q.2 := by rw [hq]; rfl
      rw [hfst, hsnd]
      exact ⟨h1, h2, h3⟩
    · rw [hfast_steps]
      dsimp only [ball, eval, redir, excl, lam', words, sorted, rankOf, trie] at hredir_le ⊢
      omega

/-- Deterministic exactness of `solvePlcpEdit` for every input string `x` and hash seed `seed`
(`main.tex:405-417`). -/
theorem solvePlcpEdit_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    IsPlcpEditSolution k x (solvePlcpEdit σ k lam x seed).plcpArr
      (solvePlcpEdit σ k lam x seed).posArr where
  len_plcp := by simp [solvePlcpEdit]
  len_pos := by simp [solvePlcpEdit]
  plcp_eq := by
    intro i hi
    simp only [solvePlcpEdit, List.getElem_map, List.getElem_range]
    exact (queryEditPos_spec (k := k) hσ hlam x seed hi).1
  pos_valid := by
    intro i hi hex
    simp only [solvePlcpEdit, List.getElem_map, List.getElem_range]
    have hsp := (queryEditPos_spec (k := k) hσ hlam x seed hi).2.1 hex
    have hle := le_lcpEdit_iff.mp hsp.2.2
    refine ⟨hsp.1, hsp.2.1, ?_, ?_⟩
    · simpa [List.length_drop] using hle.1
    · simpa [List.length_drop] using hle.2

private theorem solvePlcpEdit_steps_eq {σ k lam n : ℕ} (x : Fin n → Fin σ)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let W := Nat.clog 2 (σ + 1) * (lam + k)
    let words := (List.range n).map fun j => (toWord x).drop j
    let sorted := buildSortedPacked σ (lam + k) words
    let rankOf := buildRankOf n sorted
    let trie := buildYFastTrie W sorted seed
    (solvePlcpEdit σ k lam (toWord x) seed).steps =
      radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) + trie.buildSteps +
      ((List.range n).map fun i =>
        (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum := by
  dsimp only [solvePlcpEdit]
  rw [length_toWord, List.map_map]
  rfl

private theorem solvePlcpEdit_space_eq {σ k lam n : ℕ} (x : Fin n → Fin σ)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let W := Nat.clog 2 (σ + 1) * (lam + k)
    let words := (List.range n).map fun j => (toWord x).drop j
    let sorted := buildSortedPacked σ (lam + k) words
    let trie := buildYFastTrie W sorted seed
    (solvePlcpEdit σ k lam (toWord x) seed).extraSpace =
      max (radixSortSpace (max n 2) n) (trie.wordSpace + 2 * n + landauVishkinSpace k + 4) := by
  dsimp only [solvePlcpEdit]
  rw [length_toWord]

/-- Number of positions `i < n` with `lam ≤ plcpEdit k x i` (`1 ≤ lam`) is at most
`longPairsEdit k lam x`. -/
private theorem card_long_pos_edit_le {σ n : ℕ} {k lam : ℕ} (hlam : 1 ≤ lam)
    (x : Fin n → Fin σ) :
    ((Finset.range n).filter fun i => lam ≤ plcpEdit k (toWord x) i).card ≤
      longPairsEdit k lam x := by
  let S := (Finset.range n).filter fun i => lam ≤ plcpEdit k (toWord x) i
  let P := ((Finset.range n ×ˢ Finset.range n).filter fun p => ¬ exclWindow p.1 k p.2).filter
    fun p => lam ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)
  have hsub : S ⊆ P.image Prod.fst := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlam_le : lam ≤ plcpEdit k (toWord x) i := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj_lt_w, hj_out, hij_ge⟩ := (le_plcpEdit_iff hlam).mp hlam_le
    have hj_lt : j < n := by simpa [length_toWord] using hj_lt_w
    refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩,
        hj_out⟩, hij_ge⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Theorem `the:PLCP_new` under Levenshtein edit distance (`main.tex:250-252, 405-417`):
for any alphabet size `σ ≥ 2`, `solvePlcpEdit` solves `PLCP with k-Errors` deterministically
for every string `x` and hash seed `seed` in `O(n)` worst-case extra space and
`O(n * (c^k / k!) * log^k n * log log n)` average-case time over uniform random `x` and seed. -/
theorem theorem_plcp_new_edit {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * (lam + k)
        (∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          IsPlcpEditSolution k (toWord x)
            (solvePlcpEdit σ k lam (toWord x) seed).plcpArr
            (solvePlcpEdit σ k lam (toWord x) seed).posArr ∧
          ((solvePlcpEdit σ k lam (toWord x) seed).extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W
            (fun x seed => ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longPairs_edit_decay (σ := σ) hσ 4
  set b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  set CW : ℝ := (b : ℝ) * (α + 2)
  have hCW : 1 ≤ CW := by
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  set P0 : ℕ := Nat.ceil CW + 1
  set CQ : ℝ := 5 * Real.logb 2 (CW + 1) + 20
  have hCQ_pos : 0 < CQ := by
    have : 0 ≤ Real.logb 2 (CW + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set c : ℝ := 3 * (σ : ℝ) * (α + 2)
  have hc_ge2 : (2 : ℝ) ≤ c := by
    have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
    nlinarith
  set Cbuild : ℝ := 6 * (P0 : ℝ) + 40 * CW + 60
  set Cs : ℝ := 25 * CW + 45
  set Ct : ℝ := Cbuild + CQ + 40
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n k hn hk hk_le
  dsimp only
  set lam := Nat.ceil (α * Real.logb σ n)
  set lam' := lam + k
  set W := b * lam'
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
  have hlam'_pos : 1 ≤ lam' := by omega
  have hreg := regime_factorial_domination hn hk hk_le
  have hlam_le : (lam : ℝ) ≤ (α + 1) * Real.logb 2 n := by
    have h1 := (Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by positivity)).le
    have h2 : Real.logb σ n ≤ Real.logb 2 n := logb_sigma_le_logb_two hσ hn
    nlinarith
  have hlam'_le : (lam' : ℝ) ≤ (α + 2) * Real.logb 2 n := by
    have : (lam' : ℝ) = (lam : ℝ) + (k : ℝ) := by simp [lam']
    linarith [hreg.1]
  have hW_le : (W : ℝ) ≤ CW * Real.logb 2 n := by
    have : (W : ℝ) = (b : ℝ) * (lam' : ℝ) := by simp [W]
    rw [this]; dsimp only [CW]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam'_le (by positivity)
  have hW_pos : 1 ≤ W := Nat.mul_pos hb hlam'_pos
  have hpasses : radixPasses n W ≤ P0 := radixPasses_le_const hn hW_le
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := hreg.1.trans (logb_two_le_self hn)
  have hk_le_n_nat : k ≤ n := by exact_mod_cast hk_le_n
  have hbase_eq : max n 2 = n := by omega
  have hk_le_pow : (k : ℝ) ≤ c ^ k := by
    have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
    have h1R : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
    exact h1R.trans (pow_le_pow_left₀ (by norm_num) hc_ge2 k)
  have hk_dom : (k : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have h1 : (k : ℝ) ≤ c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) :=
      hk_le_pow.trans (le_mul_of_one_le_right (by positivity) hreg.2)
    have h2 : c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) =
        (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    rw [h2] at h1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hloglog)
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact hk1.trans hk_dom
  constructor
  · intro x seed
    refine ⟨solvePlcpEdit_spec (by omega) hlam_pos (toWord x) seed, ?_⟩
    set words := (List.range n).map fun j => (toWord x).drop j
    set sorted := buildSortedPacked σ lam' words
    have hsorted_sz : sorted.size = n := by rw [buildSortedPacked_size]; simp [words]
    have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
      (buildSortedPacked_sorted σ lam' words) seed
    have hsp_trie : (buildYFastTrie W sorted seed).wordSpace ≤ 20 * n + 25 * W + 28 := by
      simpa [hsorted_sz] using htrie.2
    have hsp_radix : radixSortSpace (max n 2) n = 3 * n := radixSortSpace_max_self (by omega)
    have hlv_sp : landauVishkinSpace k ≤ 2 * n + 1 := landauVishkinSpace_le_of_le hk_le_n_nat
    have hsp_eq := solvePlcpEdit_space_eq (σ := σ) (k := k) (lam := lam) x seed
    have hextra : (solvePlcpEdit σ k lam (toWord x) seed).extraSpace ≤
        24 * n + 25 * W + 33 := by
      rw [hsp_eq, hsp_radix]
      dsimp only [W, b, lam', sorted, words] at hsp_trie ⊢
      exact max_le (by omega) (by omega)
    have hextraR : ((solvePlcpEdit σ k lam (toWord x) seed).extraSpace : ℝ) ≤
        24 * (n : ℝ) + 25 * (W : ℝ) + 33 := by exact_mod_cast hextra
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [Cs]
    nlinarith
  · let qlist (x : Fin n → Fin σ) : List (ℕ × EditNeighbor σ) :=
      (List.range n).flatMap fun i =>
        (editBall k (((toWord x).drop i).take lam)).map fun nb => (i, nb)
    let qcost (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))) (inb : ℕ × EditNeighbor σ) : ℝ :=
      let words := (List.range n).map fun j => (toWord x).drop j
      let sorted := buildSortedPacked σ lam' words
      let rankOf := buildRankOf n sorted
      let trie := buildYFastTrie W sorted seed
      let excl : Finset ℕ :=
        ((Finset.range n).filter (exclWindow inb.1 k)).image fun j => rankOf.getD j 0
      ((queryBestOutside σ lam' sorted trie seed (buildRedirectTable n excl) inb.2.word).2 : ℝ)
    have hstep_le : ∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ) ≤
          Cbuild * (n : ℝ) + 12 * (n : ℝ) * (k : ℝ) +
            ((qlist x).map (qcost x seed)).sum +
            (longPairsEdit k lam x : ℝ) *
              ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1) := by
      intro x seed
      set words := (List.range n).map fun j => (toWord x).drop j
      set sorted := buildSortedPacked σ lam' words
      set rankOf := buildRankOf n sorted
      set trie := buildYFastTrie W sorted seed
      have hsorted_sz : sorted.size = n := by rw [buildSortedPacked_size]; simp [words]
      have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
        (buildSortedPacked_sorted σ lam' words) seed
      have hbuild_nat : radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) +
          trie.buildSteps ≤ P0 * (5 * n + 1) + 1 + (2 * n + 1) + (28 * n + 40 * W + 40) := by
        have hr : radixSortSteps (max n 2) (radixPasses n W) n ≤ P0 * (5 * n + 1) + 1 := by
          rw [hbase_eq]
          exact radixSortSteps_le_of_le le_rfl hpasses
        have ht : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by simpa [hsorted_sz] using htrie.1
        omega
      have hper_le :
          (((List.range n).map fun i =>
              (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) ≤
            (12 * (k : ℝ) + 8) * (n : ℝ) + ((qlist x).map (qcost x seed)).sum +
              (longPairsEdit k lam x : ℝ) *
                ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1) := by
        have hlist_sum_le : ∀ (is : List ℕ), (∀ i ∈ is, i < n) →
            ((is.map fun i =>
              (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℕ) ≤
            (12 * k + 8) * is.length +
            ((is.flatMap fun i => (editBall k (((toWord x).drop i).take lam)).map fun nb =>
              (queryBestOutside σ lam' sorted trie seed
                (buildRedirectTable n
                  (((Finset.range n).filter (exclWindow i k)).image
                    fun j => rankOf.getD j 0)) nb.word).2).sum) +
            ((is.filter fun i => decide (lam ≤ plcpEdit k (toWord x) i)).length) *
              (n * (landauVishkinLceQueries k * (n + 1)) + 1) := by
          intro is
          induction is with
          | nil => intro _; simp
          | cons i is ih =>
            intro his
            have hi : i < n := his i List.mem_cons_self
            have hq := (queryEditPos_spec (k := k) (by omega) hlam_pos (toWord x) seed
              (by simpa [length_toWord] using hi)).2.2
            simp only [length_toWord] at hq
            have hih := ih fun j hj => his j (List.mem_cons_of_mem _ hj)
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
              List.sum_append, List.filter_cons]
            by_cases hlong : lam ≤ plcpEdit k (toWord x) i
            · simp only [hlong, ↓reduceIte, decide_true, List.length_cons] at hq ⊢
              dsimp only [words, sorted, rankOf, trie, W, lam', b] at hih ⊢
              exact (Nat.add_le_add hq hih).trans_eq (by ring)
            · simp only [hlong, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero] at hq ⊢
              dsimp only [words, sorted, rankOf, trie, W, lam', b] at hih ⊢
              exact (Nat.add_le_add hq hih).trans_eq (by ring)
        have hnat := hlist_sum_le (List.range n) (fun _ h => List.mem_range.mp h)
        have hfilt_card : ((List.range n).filter fun i =>
            decide (lam ≤ plcpEdit k (toWord x) i)).length ≤ longPairsEdit k lam x := by
          have h1 : ((List.range n).filter fun i =>
              decide (lam ≤ plcpEdit k (toWord x) i)).length =
              ((Finset.range n).filter fun i => lam ≤ plcpEdit k (toWord x) i).card := by
            rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
            congr 1; ext a; simp
          rw [h1]
          exact card_long_pos_edit_le hlam_pos x
        have hqeq : (((List.range n).flatMap fun i =>
            (editBall k (((toWord x).drop i).take lam)).map fun nb =>
              (queryBestOutside σ lam' sorted trie seed
                (buildRedirectTable n
                  (((Finset.range n).filter (exclWindow i k)).image
                    fun j => rankOf.getD j 0)) nb.word).2).sum : ℝ) =
            ((qlist x).map (qcost x seed)).sum := by
          have hmap : (qlist x).map (qcost x seed) =
              ((List.range n).flatMap fun i =>
                (editBall k (((toWord x).drop i).take lam)).map fun nb =>
                  (queryBestOutside σ lam' sorted trie seed
                    (buildRedirectTable n
                      (((Finset.range n).filter (exclWindow i k)).image
                        fun j => rankOf.getD j 0)) nb.word).2).map
                (fun t : ℕ => (t : ℝ)) := by
            simp [qlist, qcost, List.map_flatMap, List.map_map, Function.comp_def, words, sorted,
              rankOf, trie]
          rw [hmap, ← Nat.cast_list_sum]
        have hnat' : ((List.range n).map fun i =>
            (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum ≤
            (12 * k + 8) * n +
            ((List.range n).flatMap fun i =>
              (editBall k (((toWord x).drop i).take lam)).map fun nb =>
                (queryBestOutside σ lam' sorted trie seed
                  (buildRedirectTable n
                    (((Finset.range n).filter (exclWindow i k)).image
                      fun j => rankOf.getD j 0)) nb.word).2).sum +
            longPairsEdit k lam x * (n * (landauVishkinLceQueries k * (n + 1)) + 1) := by
          simp only [List.length_range] at hnat
          exact hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hfilt_card) _)
        have hR : (((List.range n).map fun i =>
            (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) ≤
            ((12 * k + 8) * n : ℕ) +
            (((List.range n).flatMap fun i =>
              (editBall k (((toWord x).drop i).take lam)).map fun nb =>
                (queryBestOutside σ lam' sorted trie seed
                  (buildRedirectTable n
                    (((Finset.range n).filter (exclWindow i k)).image
                      fun j => rankOf.getD j 0)) nb.word).2).sum : ℝ) +
            ((longPairsEdit k lam x *
              (n * (landauVishkinLceQueries k * (n + 1)) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat'
        rw [hqeq] at hR
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hR
        linarith
      have hsolve_nat := solvePlcpEdit_steps_eq (σ := σ) (k := k) (lam := lam) x seed
      have hsolve : ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ) =
          ((radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) + trie.buildSteps : ℕ) : ℝ) +
          (((List.range n).map fun i =>
            (queryEditPos σ k lam (toWord x) sorted rankOf trie seed i).2).sum : ℝ) := by
        rw [hsolve_nat, Nat.cast_add]
      rw [hsolve]
      have hbuildR : ((radixSortSteps (max n 2) (radixPasses n W) n + (2 * n + 1) +
          trie.buildSteps : ℕ) : ℝ) ≤
          (P0 : ℝ) * (5 * (n : ℝ) + 1) + 1 + (2 * (n : ℝ) + 1) +
            (28 * (n : ℝ) + 40 * (W : ℝ) + 40) := by exact_mod_cast hbuild_nat
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hP0_nn : (0 : ℝ) ≤ P0 := by positivity
      have hP0_1 : (P0 : ℝ) * 1 ≤ (P0 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hP0_nn
      have hW_n : (W : ℝ) ≤ CW * (n : ℝ) :=
        hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self (by omega)) (by positivity))
      dsimp only [Cbuild]
      linarith
    have hqlist_len : ∀ x : Fin n → Fin σ,
        ((qlist x).length : ℝ) ≤ (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro x
      have hlen_each : ∀ i ∈ List.range n,
          (editBall k (((toWord x).drop i).take lam)).length * k.factorial ≤
            (3 * σ * (lam + k)) ^ k := by
        intro i _
        have h1 := editBall_length_factorial_le (by omega : 1 ≤ σ) k
          (((toWord x).drop i).take lam)
        have htk : (((toWord x).drop i).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hsum_nat : (qlist x).length * k.factorial ≤ n * (3 * σ * (lam + k)) ^ k := by
        have hflat : (qlist x).length =
            ((List.range n).map fun i =>
              (editBall k (((toWord x).drop i).take lam)).length).sum := by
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
          (fun i => (editBall k (((toWord x).drop i).take lam)).length)
          ((3 * σ * (lam + k)) ^ k) hlen_each
      have hbase_le : (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        have hsum_lk : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by
          linarith [hlam_le, hreg.1]
        have h3σ : (0 : ℝ) ≤ 3 * (σ : ℝ) := by positivity
        calc
          3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))
              ≤ 3 * (σ : ℝ) * ((α + 2) * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hsum_lk h3σ
          _ = c * Real.logb 2 n := by dsimp only [c]; ring
      have hsumR : ((qlist x).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : ((qlist x).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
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
        (fun x inb _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam'_pos _ _ inb.2.word).trans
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
        (longPairsEdit k lam x : ℝ) *
          ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1)) ≤ 28 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hlv_le : (landauVishkinLceQueries k : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        have hnat := landauVishkinLceQueries_le_four_sq hk_le_n_nat hn
        exact_mod_cast hnat
      have hfac : (n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1 ≤
          7 * (n : ℝ) ^ 4 := by
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : (landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1) ≤
            (4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hlv_le (by linarith)
        have h2 : (n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) ≤
            (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 4 := by
          have : (4 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
            rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
            exact mul_le_mul_of_nonneg_right hn4 (by positivity)
          linarith
        have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (4 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn4 4
          linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
        have h5 : (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) =
            4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 := by ring
        linarith
      have h1 : stringExpect σ n (fun x =>
            (longPairsEdit k lam x : ℝ) *
              ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1)) ≤
          (7 * (n : ℝ) ^ 4) * stringExpect σ n (fun x => (longPairsEdit k lam x : ℝ)) := by
        rw [← stringExpect_const_mul]
        refine stringExpect_mono fun x => ?_
        have hnn : (0 : ℝ) ≤ (longPairsEdit k lam x : ℝ) := by positivity
        rw [mul_comm (7 * (n : ℝ) ^ 4)]
        exact mul_le_mul_of_nonneg_left hfac hnn
      have h2 := hdecay hn hk hk_le
      have h3 : (7 * (n : ℝ) ^ 4) * (4 / (n : ℝ) ^ 4) ≤ 28 * (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hpow : (7 * (n : ℝ) ^ 4) * (4 / (n : ℝ) ^ 4) = 28 := by field_simp; ring
        rw [hpow]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
    have h1_dom : (Cbuild + 28) * (n : ℝ) ≤ (Cbuild + 28) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    have h2_dom : 12 * (n : ℝ) * (k : ℝ) ≤ 12 * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      mul_le_mul_of_nonneg_left hk_dom (by positivity)
    calc
      jointExpect σ n W (fun x seed => ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ))
          ≤ jointExpect σ n W (fun x seed =>
              ((Cbuild * (n : ℝ) + 12 * (n : ℝ) * (k : ℝ)) + ((qlist x).map (qcost x seed)).sum) +
                (longPairsEdit k lam x : ℝ) *
                  ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1)) :=
        jointExpect_le σ n W hstep_le
      _ = (Cbuild * (n : ℝ) + 12 * (n : ℝ) * (k : ℝ)) +
            jointExpect σ n W (fun x seed => ((qlist x).map (qcost x seed)).sum) +
            jointExpect σ n W (fun x _ =>
              (longPairsEdit k lam x : ℝ) *
                ((n : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_const]
      _ ≤ (Cbuild + 28) * (n : ℝ) + 12 * (n : ℝ) * (k : ℝ) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (Cbuild + 28) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            12 * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

/-- Remark (`main.tex:393-395`): because `c^k / k! ≤ c^c = O(1)` (`remark_factorial_bound`),
the average-case time of `solvePlcpHamming` and `solvePlcpEdit` is `O(n * log^k n * log log n)`. -/
theorem theorem_plcp_new_remark_bound {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    (∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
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
          Ct * (n : ℝ) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) ∧
    (∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * (lam + k)
        (∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          IsPlcpEditSolution k (toWord x)
            (solvePlcpEdit σ k lam (toWord x) seed).plcpArr
            (solvePlcpEdit σ k lam (toWord x) seed).posArr ∧
          ((solvePlcpEdit σ k lam (toWord x) seed).extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W
            (fun x seed => ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) := by
  constructor
  · obtain ⟨c, hc, Ct, hCt, Cs, hCs, α, hα, hmain⟩ := theorem_plcp_new_hamming (σ := σ) hσ
    set c' := max c 1
    have hc' : 1 ≤ c' := le_max_right c 1
    refine ⟨Ct * c' ^ c', mul_pos hCt (Real.rpow_pos_of_pos (by linarith) _), Cs, hCs, α, hα, ?_⟩
    intro n k hn hk hk_le
    obtain ⟨hdet, hexp⟩ := hmain hn hk hk_le
    refine ⟨hdet, ?_⟩
    have hfac : c ^ k / (k.factorial : ℝ) ≤ c' ^ c' := by
      have h1 : c ^ k / (k.factorial : ℝ) ≤ c' ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left c 1) k) (by positivity)
      exact h1.trans (remark_factorial_bound hc' k)
    have hlogn : 0 ≤ Real.logb 2 n := by linarith [two_le_logb_two hn]
    have hloglog : 0 ≤ Real.logb 2 (Real.logb 2 n) := by linarith [one_le_loglog_two hn]
    calc
      jointExpect σ n _ _
          ≤ Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
              (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := hexp
      _ ≤ Ct * (n : ℝ) * (c' ^ c') * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
          gcongr
      _ = (Ct * c' ^ c') * (n : ℝ) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by ring
  · obtain ⟨c, hc, Ct, hCt, Cs, hCs, α, hα, hmain⟩ := theorem_plcp_new_edit (σ := σ) hσ
    set c' := max c 1
    have hc' : 1 ≤ c' := le_max_right c 1
    refine ⟨Ct * c' ^ c', mul_pos hCt (Real.rpow_pos_of_pos (by linarith) _), Cs, hCs, α, hα, ?_⟩
    intro n k hn hk hk_le
    obtain ⟨hdet, hexp⟩ := hmain hn hk hk_le
    refine ⟨hdet, ?_⟩
    have hfac : c ^ k / (k.factorial : ℝ) ≤ c' ^ c' := by
      have h1 : c ^ k / (k.factorial : ℝ) ≤ c' ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left c 1) k) (by positivity)
      exact h1.trans (remark_factorial_bound hc' k)
    have hlogn : 0 ≤ Real.logb 2 n := by linarith [two_le_logb_two hn]
    have hloglog : 0 ≤ Real.logb 2 (Real.logb 2 n) := by linarith [one_le_loglog_two hn]
    calc
      jointExpect σ n _ _
          ≤ Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
              (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := hexp
      _ ≤ Ct * (n : ℝ) * (c' ^ c') * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
          gcongr
      _ = (Ct * c' ^ c') * (n : ℝ) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by ring

end EditAlgorithm

end Papers.arxiv_1801_04425
